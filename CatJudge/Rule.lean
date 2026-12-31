/-!
# The cat's rule

The rule fixed in the public plan (site/public/run/plan.json) before the first IBM run, as plain Lean:

* a shot of the Z run that reads all 0 says "alive", all 1 says "dead", anything else is skipped;
* the shots that are left are read in pairs, in order, and pairs that match are skipped;
* the first shot of the first pair that differs is the verdict.

`verdict_swap` and `weight_swap` are why the rule is fair: swapping the two shots of every pair flips
the verdict and leaves the chance of the whole sequence as it was, whatever the chance of "alive" is,
as long as it is the same for every shot and the shots are independent.
-/
namespace CatJudge

inductive Cat where
  | alive
  | dead
  deriving DecidableEq, Repr

def Cat.other : Cat → Cat
  | .alive => .dead
  | .dead => .alive

/-- What one 12-qubit shot says: all 0, all 1, or neither. -/
def reads (shot : Nat) : Option Cat :=
  if shot = 0 then some .alive else if shot = 4095 then some .dead else none

/-- The first shot of the first pair that differs. -/
def firstDiffering : List Cat → Option Cat
  | a :: b :: rest => if a = b then firstDiffering rest else some a
  | _ => none

/-- The verdict of a Z run, from its shots in order. -/
def verdict (shots : List Nat) : Option Cat := firstDiffering (shots.filterMap reads)

/-! ## The rule is fair -/

/-- The same shots with the two of every pair swapped. -/
def swapPairs : List Cat → List Cat
  | a :: b :: rest => b :: a :: swapPairs rest
  | rest => rest

/-- Swapping every pair flips the verdict. -/
theorem verdict_swap : ∀ l : List Cat, firstDiffering (swapPairs l) = (firstDiffering l).map Cat.other
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := verdict_swap rest
    cases a <;> cases b <;> simp [swapPairs, firstDiffering, Cat.other, ih]

/-- Swapping twice changes nothing, so it matches up the "alive" sequences and the "dead" ones one to one. -/
theorem swap_swap : ∀ l : List Cat, swapPairs (swapPairs l) = l
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by simp [swapPairs, swap_swap rest]

/-- The weight of a sequence when every shot weighs `a` if alive and `d` if dead: its chance, up to one
common factor, when shots are independent and all have the same odds `a : d`. -/
def weight (a d : Nat) : List Cat → Nat
  | [] => 1
  | .alive :: rest => a * weight a d rest
  | .dead :: rest => d * weight a d rest

/-- A sequence and its swapped twin are equally likely, whatever the odds `a : d` are. -/
theorem weight_swap (a d : Nat) : ∀ l : List Cat, weight a d (swapPairs l) = weight a d l
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    have ih := weight_swap a d rest
    cases x <;> cases y <;> simp [swapPairs, weight, ih, Nat.mul_left_comm]

/-! ## The score

`p` shots of the Z run read all 0 or all 1, `e` shots of the X run have an even number of 1s, and each
run has `n` shots. With `P = p/n` and `X = (2e - n)/n` the plan's bound is `P + (X - 1)/2 = (p + e - n)/n`
and its error is `sigma^2 = P(1-P)/n + (1-X^2)/(4n) = (p(n-p) + e(n-e)) / n^3`. Multiplying
`bound - 3 sigma > 1/2` out gives whole numbers only (this step is by hand, and tested against the
fractions; it is not a Lean theorem). -/
def passes (p e n : Nat) : Bool :=
  let d := 2 * (p + e) - 3 * n
  3 * n < 2 * (p + e) && 36 * (p * (n - p) + e * (n - e)) < d * d * n

/-- Is the number of 1s in a 12-qubit shot even? -/
def evenOnes (shot : Nat) : Bool :=
  (List.range 12).foldl (fun even i => even != shot.testBit i) true

end CatJudge
