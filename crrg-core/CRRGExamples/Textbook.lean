import CRRGCore
import CRRGExamples.Basic

/-!
# A worked example from textbook mathematics: Gauss's sum by induction

This is the first real (non-synthetic) reduction chain in the package. It uses only Lean core.

The root is the classical identity for the sum of the first `n` natural numbers, in the form without
division: `2 * (0 + 1 + ⋯ + n) = n * (n + 1)`. The chain is the textbook proof by induction, read
as a CRRG reduction:

1. **Reduce** the root by the induction principle: a `Split` into the base case and the inductive
   step. The split's `discharge` is `Nat.rec`, so the cover is a kernel proof, not prose.
2. **Close** the base case by computation (rung 2, `Move.closeByComputation`, settled by `rfl`).
3. **Close** the inductive step by a proof.

When the frontier is empty, `State.closeRoot` gives the root claim (`gauss_from_state`).

The runner reads committed states as Lean terms named by its manifest, so this module records the
states `T0`–`T3`. The worked example in `examples/gauss_induction/` submits each move to the runner
against these states (one submission per step) and records the runner's expected verdicts.
-/

namespace CRRGExamples.Textbook

open CRRGCore CRRGExamples

/-- `sumTo n = 0 + 1 + ⋯ + n`. -/
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

/-- The claim at one `n`. -/
def GaussAt (n : Nat) : Prop := 2 * sumTo n = n * (n + 1)

/-- The root: Gauss's identity for every `n`. -/
def gaussRoot : Goal := ⟨∀ n, GaussAt n⟩

/-- The base case. -/
def BaseCase : Prop := GaussAt 0

/-- The inductive step. -/
def StepCase : Prop := ∀ n, GaussAt n → GaussAt (n + 1)

/-- The initial state: the root alone, unmeasured. -/
def T0 : State gaussRoot := State.initial gaussRoot []

/-- Step 1: the induction principle as an exhaustive split. -/
def inductionSplit : Split (T0.leafGoal ⟨0, Nat.zero_lt_one⟩) where
  children := [⟨BaseCase⟩, ⟨StepCase⟩]
  discharge h := fun n =>
    Nat.rec (motive := fun n => GaussAt n) (h ⟨BaseCase⟩ (by simp))
      (fun k ih => h ⟨StepCase⟩ (by simp) k ih) n

def move1 : Move T0 := Move.ofSplit T0 ⟨0, Nat.zero_lt_one⟩ inductionSplit

/-- The split is accepted. Unmeasured children of an unmeasured leaf: sound, not certified easier. -/
example : tagOf? (State.commit T0 move1) = some .notCertifiedEasier := rfl

def T1 : State gaussRoot := stateOr (State.commit T0 move1) T0

example : T1.leaves.length = 2 := rfl

/-- A decision procedure for the base case: evaluate both sides. -/
def baseCert : MechCert ⟨BaseCase⟩ where
  decide _ := decide (2 * sumTo 0 = 0 * (0 + 1))
  sound_true := of_decide_eq_true
  sound_false := of_decide_eq_false

/-- Step 2: close the base case (leaf 0) by computation; the kernel evaluates `baseCert`. -/
def move2 : Move T1 := Move.closeByComputation T1 ⟨0, by decide⟩ baseCert rfl

/-- Accepted, but **not credited**: credit needs the new frontier's labels to be Dershowitz–Manna
below the record. The record is still `[top]` (the root), and the frontier `[top]` (the open step
case) is not below it. Closure without credit is normal (example L-01 in `Negatives`). -/
example : tagOf? (State.commit T1 move2) = some .notCertifiedEasier := rfl

def T2 : State gaussRoot := stateOr (State.commit T1 move2) T1

example : T2.leaves.length = 1 := rfl

/-- The inductive step, proved: `2 * sumTo (n+1) = 2 * sumTo n + 2 * (n+1) = n*(n+1) + 2*(n+1)`. -/
theorem step_holds : StepCase := by
  intro n ih
  unfold GaussAt at *
  simp only [sumTo, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at *
  omega

/-- Step 3: close the inductive step (now leaf 0). -/
def move3 : Move T2 := Move.close T2 ⟨0, by decide⟩ step_holds

example : tagOf? (State.commit T2 move3) = some .certifiedEasier := rfl

def T3 : State gaussRoot := stateOr (State.commit T2 move3) T2

/-- The frontier is empty. -/
theorem T3_leaves : T3.leaves = [] := rfl

/-- **The root follows from the committed state.** The proof is the state's own `closeRoot`
invariant: no leaf is open, so the root claim holds. -/
theorem gauss_from_state : ∀ n, 2 * sumTo n = n * (n + 1) :=
  T3.closeRoot (by rw [T3_leaves]; intro k hk; cases hk)

#print axioms gauss_from_state

end CRRGExamples.Textbook
