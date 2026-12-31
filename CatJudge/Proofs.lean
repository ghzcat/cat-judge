import CatJudge.Program

/-!
# The program follows the rule

For every memory `s`, every place `ptr` and every number of shots `n`, each loop of the program leaves
memory alone, never fails, and returns what the plain rule in `CatJudge.Rule` says about the shots stored
there. The accounts, the hash and the order of the writes are tested (tests/), not proven here.
-/
open LeanSVM

namespace CatJudge.Program

/-- The `k` shots stored from `ptr`, in order. -/
def stored (s : SvmState) (ptr : Ptr) : Nat → List UInt64
  | 0 => []
  | k + 1 => shotAt ptr s :: stored s (ptr + 2) k

theorem loadShot_eq (ptr : Ptr) (s : SvmState) : loadShot ptr s = .ok (shotAt ptr s) s := rfl

/-- Reading `n` shots back from the end starts at the first shot, and the next turn starts at the second. -/
theorem next_shot {stop ptr : Ptr} {n : UInt64} (at_ : stop - n * 2 = ptr) : stop - (n - 1) * 2 = ptr + 2 := by
  subst at_; grind

theorem first_shot (ptr : Ptr) (n : UInt64) : ptr + n * 2 - n * 2 = ptr := by grind

theorem toNat_pred {n : UInt64} (h : ¬ n = 0) : n.toNat = (n - 1).toNat + 1 := by
  have hne : n.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
  omega

/-- A stored shot is below 65,536, whatever its two bytes are. -/
theorem shotAt_lt (ptr : Ptr) (s : SvmState) : (shotAt ptr s).toNat < 2 ^ 16 := by
  have a := (s.readU8 ptr).toNat_lt
  have b := (s.readU8 (ptr + 1)).toNat_lt
  have c : (256 : UInt64).toNat = 256 := rfl
  simp only [shotAt, UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, c]
  omega

theorem eqBit_spec (a b : UInt64) (ha : a.toNat < 2 ^ 16) (hb : b.toNat < 2 ^ 16) :
    eqBit a b = if a == b then 1 else 0 := by
  by_cases h : a = b
  · subst h
    simp only [eqBit, UInt64.xor_self, beq_self_eq_true, ↓reduceIte]
    decide
  · have hd : ¬ a ^^^ b = 0 := fun e => h (UInt64.xor_eq_zero_iff.mp e)
    have small : (a ^^^ b).toNat < 2 ^ 16 := by
      rw [UInt64.toNat_xor]
      exact Nat.xor_lt_two_pow ha hb
    have pred := toNat_pred hd
    have : (a == b) = false := by simpa using h
    simp only [eqBit, this, Bool.false_eq_true, ↓reduceIte]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight]
    have s63 : (63 : UInt64).toNat % 64 = 63 := rfl
    rw [s63, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (by omega)

/-- **Counting is right**: the loop returns `count` plus how many stored shots equal `target`. -/
theorem countShots_spec (s : SvmState) (target : UInt64) (small : target.toNat < 2 ^ 16) : ∀ (k : Nat) (stop ptr : Ptr) (n count : UInt64), stop - n * 2 = ptr → n.toNat = k →
    countShots stop n target count s =
      .ok (count + UInt64.ofNat ((stored s ptr k).countP (· == target))) s := by
  intro k
  induction k with
  | zero =>
    intro stop ptr n count at_ hn
    have : n = 0 := UInt64.toNat_inj.mp hn
    subst this
    rw [countShots]
    simp [stored, Pure.pure, SolanaM.pure]
  | succ k ih =>
    intro stop ptr n count at_ hn
    have h : ¬ n = 0 := by intro hz; subst hz; exact absurd hn (by simp)
    have hk : (n - 1).toNat = k := by have := toNat_pred h; omega
    rw [countShots]
    simp only [h, ↓reduceDIte, Bind.bind, SolanaM.bind, at_, loadShot_eq]
    rw [ih _ _ _ _ (next_shot at_) hk, eqBit_spec _ _ (shotAt_lt ptr s) small]
    simp only [stored, List.countP_cons, SvmStep.ok.injEq, and_true]
    by_cases ht : (shotAt ptr s == target) = true
    · simp only [ht, ↓reduceIte]
      rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm 1]
      rfl
    · simp [ht]

/-- **Parity is right**: for every 12-bit shot, `evenBit` says whether the number of 1s is even. -/
theorem evenBit_spec (shot : UInt64) (h : shot.toNat < 4096) :
    evenBit shot = if evenOnes shot.toNat then 1 else 0 := by
  have all : ∀ a b : Fin 64, evenBit (UInt64.ofNat (64 * a.val + b.val)) =
      if evenOnes (64 * a.val + b.val) then 1 else 0 := by decide +kernel
  have := all ⟨shot.toNat / 64, by omega⟩ ⟨shot.toNat % 64, by omega⟩
  simpa [Nat.div_add_mod] using this

/-- **Counting even shots is right**, when every stored shot is a 12-bit one. -/
theorem countEven_spec (s : SvmState) : ∀ (k : Nat) (stop ptr : Ptr) (n count : UInt64), stop - n * 2 = ptr → n.toNat = k →
    (∀ v ∈ stored s ptr k, v.toNat < 4096) →
    countEven stop n count s =
      .ok (count + UInt64.ofNat ((stored s ptr k).countP (fun v => evenOnes v.toNat))) s := by
  intro k
  induction k with
  | zero =>
    intro stop ptr n count at_ hn _
    have : n = 0 := UInt64.toNat_inj.mp hn
    subst this
    rw [countEven]
    simp [stored, Pure.pure, SolanaM.pure]
  | succ k ih =>
    intro stop ptr n count at_ hn small
    have h : ¬ n = 0 := by intro hz; subst hz; exact absurd hn (by simp)
    have hk : (n - 1).toNat = k := by have := toNat_pred h; omega
    have here := small _ (List.Mem.head _)
    rw [countEven]
    simp only [h, ↓reduceDIte, Bind.bind, SolanaM.bind, at_, loadShot_eq]
    rw [ih _ _ _ _ (next_shot at_) hk (fun v hv => small v (List.Mem.tail _ hv)), evenBit_spec _ here]
    simp only [stored, List.countP_cons, SvmStep.ok.injEq, and_true]
    by_cases he : evenOnes (shotAt ptr s).toNat = true
    · simp only [he, ↓reduceIte]
      rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm 1]
      rfl
    · simp [he]

/-- How the program writes a verdict down. -/
def code : Option Cat → UInt64
  | none => 0
  | some .alive => 1
  | some .dead => 2

/-- The shot being held, as the start of the list that is still to be read. -/
def heldList : Option Cat → List Cat
  | none => []
  | some c => [c]

/-- **The verdict loop follows the rule**, with any shot in hand. -/
theorem findVerdict_spec (s : SvmState) : ∀ (k : Nat) (stop ptr : Ptr) (n : UInt64) (held : Option Cat),
    stop - n * 2 = ptr → n.toNat = k →
    findVerdict stop n (code held) s =
      .ok (code (firstDiffering (heldList held ++ ((stored s ptr k).map UInt64.toNat).filterMap reads))) s := by
  intro k
  induction k with
  | zero =>
    intro stop ptr n held at_ hn
    have : n = 0 := UInt64.toNat_inj.mp hn
    subst this
    rw [findVerdict]
    cases held <;> simp [stored, heldList, firstDiffering, code, Pure.pure, SolanaM.pure]
  | succ k ih =>
    intro stop ptr n held at_ hn
    have h : ¬ n = 0 := by intro hz; subst hz; exact absurd hn (by simp)
    have hk : (n - 1).toNat = k := by have := toNat_pred h; omega
    have none_ := ih stop (ptr + 2) (n - 1) none (next_shot at_) hk
    have alive := ih stop (ptr + 2) (n - 1) (some .alive) (next_shot at_) hk
    have dead := ih stop (ptr + 2) (n - 1) (some .dead) (next_shot at_) hk
    have same := ih stop (ptr + 2) (n - 1) held (next_shot at_) hk
    rw [findVerdict]
    simp only [h, ↓reduceDIte, Bind.bind, SolanaM.bind, at_, loadShot_eq, stored, List.map_cons, List.filterMap_cons]
    by_cases h0 : shotAt ptr s = 0
    · rcases held with _ | _ | _ <;>
        simp_all [reads, code, heldList, firstDiffering, Pure.pure, SolanaM.pure]
    · by_cases h1 : shotAt ptr s = 4095
      · rcases held with _ | _ | _ <;>
          simp_all [reads, code, heldList, firstDiffering, Pure.pure, SolanaM.pure]
      · have n0 : ¬ (shotAt ptr s).toNat = 0 := fun e => h0 (UInt64.toNat_inj.mp e)
        have n1 : ¬ (shotAt ptr s).toNat = 4095 := fun e => h1 (UInt64.toNat_inj.mp e)
        simp [h0, h1, reads, n0, n1, same]

/-! What `judge` gets, for `n` shots that start at `ptr`. -/

/-- **The program's verdict is the rule's verdict** on the shots stored in the box. -/
theorem program_verdict (s : SvmState) (ptr : Ptr) (n : UInt64) :
    findVerdict (ptr + n * 2) n 0 s = .ok (code (verdict ((stored s ptr n.toNat).map UInt64.toNat))) s :=
  findVerdict_spec s n.toNat _ ptr n none (first_shot ptr n) rfl

theorem program_count (s : SvmState) (ptr : Ptr) (n target : UInt64) (small : target.toNat < 2 ^ 16) :
    countShots (ptr + n * 2) n target 0 s =
      .ok (UInt64.ofNat ((stored s ptr n.toNat).countP (· == target))) s := by
  rw [countShots_spec s target small n.toNat _ ptr n 0 (first_shot ptr n) rfl, UInt64.zero_add]

theorem program_even (s : SvmState) (ptr : Ptr) (n : UInt64)
    (small : ∀ v ∈ stored s ptr n.toNat, v.toNat < 4096) :
    countEven (ptr + n * 2) n 0 s =
      .ok (UInt64.ofNat ((stored s ptr n.toNat).countP (fun v => evenOnes v.toNat))) s := by
  rw [countEven_spec s n.toNat _ ptr n 0 (first_shot ptr n) rfl small, UInt64.zero_add]

/-! What the theorems rest on: only Lean's own three axioms. -/
#print axioms program_verdict
#print axioms program_count
#print axioms program_even
#print axioms CatJudge.verdict_swap
#print axioms CatJudge.weight_swap

end CatJudge.Program
