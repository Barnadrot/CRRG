import CRRGExamples.Textbook
open CRRGCore CRRGExamples.Textbook
namespace Sub

/-- A two-way decision procedure for the base case `2 * sumTo 0 = 0 * (0 + 1)`. -/
def cert : MechCert ⟨BaseCase⟩ where
  decide _ := decide (2 * sumTo 0 = 0 * (0 + 1))
  sound_true := of_decide_eq_true
  sound_false := of_decide_eq_false

/-- Close leaf 0 (the base case) by computation: `rfl` makes the kernel run `cert`. -/
def move : Move T1 := Move.closeByComputation T1 ⟨0, by decide⟩ cert rfl

end Sub
