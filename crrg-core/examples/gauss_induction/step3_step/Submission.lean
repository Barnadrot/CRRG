import CRRGExamples.Textbook
open CRRGCore CRRGExamples.Textbook
namespace Sub

/-- The inductive step: `2 * sumTo (n+1) = 2 * sumTo n + 2 * (n+1) = n*(n+1) + 2*(n+1)`. -/
theorem step : StepCase := by
  intro n ih
  unfold GaussAt at *
  simp only [sumTo, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at *
  omega

/-- Close leaf 0 (now the inductive step) by a proof. -/
def move : Move T2 := Move.close T2 ⟨0, by decide⟩ step

end Sub
