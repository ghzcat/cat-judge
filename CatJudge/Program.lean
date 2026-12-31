import CatJudge.Rule
import LeanSVM.Runtime
import LeanSVM.Input

/-!
# The cat judge, as a Solana program

Written in Lean and compiled to sBPF by lean-svm. One account, the *box*, holds the two runs of one life:

| bytes | what |
|---|---|
| 0 | state: 0 new, 1 loading, 2 judged |
| 8 | the loader's address |
| 40, 48 | shots that read all 0, all 1 (Z run) |
| 56 | shots with an even number of 1s (X run) |
| 64 | verdict: 0 none, 1 alive, 2 dead |
| 72 | 1 if the cat passes the test |
| 80 | SHA-256 of every shot, as stored |
| 128 | the Z run then the X run, 2 bytes a shot, little-endian |

Accounts: 0 the box (writable, owned by this program), 1 the loader (signer).

* `0` Open: a new box gets its loader.
* `1` + offset u64 + bytes: Load shots. Only the loader, only until it is judged.
* `2` Judge: work out everything and close the box for good. Only the loader, so nobody can judge a
  half-loaded box.

The program can't know that the shots came from a quantum computer. It says what they mean under the rule,
and its SHA-256 says which shots it judged.
-/
open LeanSVM

namespace CatJudge.Program

abbrev HEADER : UInt64 := 128

/-- Shot number `i` counted from `ptr`. -/
@[inline] def shotAt (ptr : Ptr) (s : SvmState) : UInt64 :=
  (s.readU8 ptr).toUInt64 + (s.readU8 (ptr + 1)).toUInt64 * 256

@[inline] def loadShot (ptr : Ptr) : SolanaM UInt64 := do
  let lo ← rawLoadU8 ptr
  let hi ← rawLoadU8 (ptr + 1)
  return lo.toUInt64 + hi.toUInt64 * 256

theorem sub_one_lt {n : UInt64} (h : ¬ n = 0) : (n - 1).toNat < n.toNat := by
  have hne : n.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
  omega

/-- 1 if two values below 2^63 are equal, else 0, without a branch. -/
@[inline] def eqBit (a b : UInt64) : UInt64 := ((a ^^^ b) - 1) >>> 63

/-! The loops below read the `n` shots that end at `stop`. Only `n` changes from turn to turn: lean-svm's stack
check never settles on a pointer that moves through an account. -/

/-- How many of the `n` shots before `stop` equal `target`, plus `count`. -/
def countShots (stop : Ptr) (n target count : UInt64) : SolanaM UInt64 := do
  if _h : n = 0 then return count
  else
    let shot ← loadShot (stop - n * 2)
    countShots stop (n - 1) target (count + eqBit shot target)
termination_by n.toNat
decreasing_by all_goals exact sub_one_lt _h

/-- 1 if a 12-bit shot has an even number of 1s, else 0. -/
@[inline] def evenBit (shot : UInt64) : UInt64 :=
  let a := shot ^^^ (shot >>> 8)
  let b := a ^^^ (a >>> 4)
  let c := b ^^^ (b >>> 2)
  let d := c ^^^ (c >>> 1)
  (d &&& 1) ^^^ 1

/-- How many of the `n` shots before `stop` have an even number of 1s, plus `count`. -/
def countEven (stop : Ptr) (n count : UInt64) : SolanaM UInt64 := do
  if _h : n = 0 then return count
  else
    let shot ← loadShot (stop - n * 2)
    countEven stop (n - 1) (count + evenBit shot)
termination_by n.toNat
decreasing_by all_goals exact sub_one_lt _h

/-- The verdict on the `n` shots before `stop`, first shot first. `held` is the first shot of an unfinished pair: 0 none, 1 alive, 2 dead. -/
def findVerdict (stop : Ptr) (n held : UInt64) : SolanaM UInt64 := do
  if _h : n = 0 then return 0
  else
    let shot ← loadShot (stop - n * 2)
    if shot == 0 then
      if held == 0 then findVerdict stop (n - 1) 1
      else if held == 1 then findVerdict stop (n - 1) 0
      else return held
    else if shot == 4095 then
      if held == 0 then findVerdict stop (n - 1) 2
      else if held == 2 then findVerdict stop (n - 1) 0
      else return held
    else findVerdict stop (n - 1) held
termination_by n.toNat
decreasing_by all_goals exact sub_one_lt _h

/-- Copy `n` bytes, last one first. (Solana's own memcpy call is not covered by `lean-svm --certify`.) -/
def copyBytes (dst src : Ptr) (n : UInt64) : SolanaM Unit := do
  if _h : n = 0 then return ()
  else
    let i := n - 1
    let byte ← rawLoadU8 (src + i)
    rawStoreU8 (dst + i) byte
    copyBytes dst src i
termination_by n.toNat
decreasing_by all_goals exact sub_one_lt _h

/-- `CatJudge.passes` on machine words. `n` is at most 5,000, so nothing overflows. -/
@[inline] def passesWord (p e n : UInt64) : UInt64 :=
  let twice := 2 * (p + e)
  let line := 3 * n
  if twice > line then
    let d := twice - line
    if d * d * n > 36 * (p * (n - p) + e * (n - e)) then 1 else 0
  else 0

/-- The box is ours and the loader signed. -/
@[inline] def checkAccounts (box loader : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup loader
  SolanaM.require (← AccountView.isWritable box) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr box) progId) Err.illegalOwner
  SolanaM.require (← AccountView.isSigner loader) Err.missingRequiredSignature

/-- Shots per run: 1 to 5,000, both runs the same length. -/
@[inline] def shotsPerRun (box : AccountView) : SolanaM UInt64 := do
  let len ← AccountView.dataLen box
  SolanaM.require (len > HEADER) Err.invalidAccountData
  let body := len - HEADER
  SolanaM.require (body <= 20000) Err.invalidAccountData
  SolanaM.require (body % 4 == 0) Err.invalidAccountData
  return body / 4

@[inline] def openBox (box loader : AccountView) : SolanaM Unit := do
  let _ ← shotsPerRun box
  SolanaM.require ((← AccountView.readDataU64 box 0) == 0) Err.accountAlreadyInitialized
  pubkeyCopy (AccountView.dataPtr box + 8) (AccountView.keyPtr loader)
  AccountView.writeDataU64 box 0 1

/-- The box is loading and this is its loader. -/
@[inline] def checkLoading (box loader : AccountView) : SolanaM Unit := do
  SolanaM.require ((← AccountView.readDataU64 box 0) == 1) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr box + 8) (AccountView.keyPtr loader)) Err.illegalOwner

@[inline] def loadShots (box loader : AccountView) (ix : ByteSlice) : SolanaM Unit := do
  let n ← shotsPerRun box
  checkLoading box loader
  SolanaM.require (ix.len > 9) Err.invalidInstructionData
  let offset ← loadU64 ix.ptr 1
  let len := ix.len - 9
  let body := n * 4
  -- With both at most 20,000 the sum can't wrap.
  SolanaM.require (offset <= 20000) Err.accountDataTooSmall
  SolanaM.require (len <= 20000) Err.accountDataTooSmall
  SolanaM.require (offset + len <= body) Err.accountDataTooSmall
  copyBytes (AccountView.dataPtr box + HEADER + offset) (ix.ptr + 9) len

@[inline] def judge (box loader : AccountView) : SolanaM Unit := do
  let n ← shotsPerRun box
  checkLoading box loader
  let z := AccountView.dataPtr box + HEADER
  let zStop := z + n * 2
  let xStop := zStop + n * 2
  let alive ← countShots zStop n 0 0
  let dead ← countShots zStop n 4095 0
  let even ← countEven xStop n 0
  let verdict ← findVerdict zStop n 0
  let slice ← stackAlloc 16
  storeU64 slice 0 z
  storeU64 slice 8 (n * 4)
  let rc ← sha256 slice 1 (AccountView.dataPtr box + 80)
  SolanaM.require (rc == 0) Err.invalidArgument
  AccountView.writeDataU64 box 40 alive
  AccountView.writeDataU64 box 48 dead
  AccountView.writeDataU64 box 56 even
  AccountView.writeDataU64 box 64 verdict
  AccountView.writeDataU64 box 72 (passesWord (alive + dead) even n)
  AccountView.writeDataU64 box 0 2

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (box, loader, ix, progId) ← Input.parse2 input
  checkAccounts box loader progId
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then openBox box loader
  else if op == 1 then loadShots box loader ix
  else if op == 2 then judge box loader
  else SolanaM.fail Err.invalidInstructionData

end CatJudge.Program
