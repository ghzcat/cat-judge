# The cat judge

The on-chain judge of Schrödinger Cat State ($GHZ).

The rule that decided the $GHZ cat, written and proven in Lean 4, and compiled to a Solana program with
[lean-svm](https://github.com/aeyakovenko/lean-svm) (commit d9168d5).

**Research only.** lean-svm says it is not for production use, and nobody has audited this program.

Live on Solana mainnet since 31 December 2026:

- Program `C67VtbJQnJ1ZXShY254wk1hzXQmuZ6m8TZGtwdM8XqP4` (SHA-256 `cf3bba6c85fc7ce9177ebe3bfa454733622aaca9982f0886088d885ed943dfd3`).
  It can still be upgraded by `AazGL8GsregxAJQQaLcXJsVoT9rF5JnkV2LCtcEC78oX`, an ordinary wallet.
- Life 1 `CMTioxjVuCKUri4QrgD5PS3Y3zi1AijnyX2epoK1w5Ua`, judged in
  `2NcMK3oi9D3uHuD2ByXe718SpomFCxEKA5YLeXsxe2L7XTabFkF929gNzv4TCe9iZwBHcCQD2JvPvY58AwJaxZQG`.

## What it does

A *box* account holds the two runs of one life, 12 bits a shot. The program counts the shots, applies the test
fixed in the plan (lowest score minus 3 sigma above 0.5), finds the verdict (the first pair of shots, all 0 and
all 1, that differ) and writes both next to a SHA-256 of the shots. After that this program refuses every
change to the box.

Life 1, the real IBM Kingston shots: 1,679 alive, 1,424 dead, 3,310 even, test passed, verdict **dead**.

## What is proven, checked and tested

Proven in Lean, with no `sorry` and only Lean's standard axioms:

- The rule is fair: swapping every pair of shots turns each verdict into its opposite, whatever the
  shots are, and a biased machine gives both orders the same weight (`Rule.lean`).
- Life 1: its counts, that it passes the test, that the 24-qubit run fails it, and that its verdict is dead
  (`Life1.lean`, on the published shots).
- The program's counting, parity and verdict loops return what the rule says, for any shots
  (`Proofs.lean`). For parity, each shot must be a 12-bit value.

Checked by the compiler (`--certify`): its own steps from Lean to machine code, for this program. This is a run of
its checkers, not a theorem. Its optional read-bounds check finds no certificate for this program.

Tested only (`tests/`, in LiteSVM): the account checks, the copying, the hash, the pass/fail arithmetic on machine
words, and the writes. 400 random runs agree with a separate Rust version of the rule, and misuse is rejected.

**Not shown by any of this:** that the shots came from a quantum computer. The program says what the shots mean, and
its hash says which shots it judged. Where they came from rests on the IBM job records.

## Limits

- Judging costs about 256,600 CU for 4,000 shots a run, so a transaction must ask for a higher compute limit.
- Loading life 1 takes 18 transactions.
- There is no way to close a box, so its rent stays locked.
- Create and open a box in the same transaction, or someone else could open it first.

## Run it

Needs [elan](https://github.com/leanprover/elan) for Lean, and Rust for the tests.

    lake build CatJudge                     # checks every proof
    lake build lean-svm/lean-svm            # the compiler, about 15 minutes
    lake env .lake/packages/lean-svm/.lake/build/bin/lean-svm build CatJudge.Program CatJudge.Program.entrypoint \
      -o build/cat_judge.so --certify
    (cd tests && cargo run --release)       # in LiteSVM, on the shots in shots/
    python3 verify.py                       # compares mainnet with this repo
