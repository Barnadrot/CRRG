import CRRGExamples.Textbook
open CRRGCore CRRGExamples.Textbook
namespace Sub

/-- Reduce the root by the induction principle: base case and inductive step. -/
def split : Split (T0.leafGoal ⟨0, Nat.zero_lt_one⟩) where
  children := [⟨BaseCase⟩, ⟨StepCase⟩]
  discharge h := fun n =>
    Nat.rec (motive := fun n => GaussAt n) (h ⟨BaseCase⟩ (by simp))
      (fun k ih => h ⟨StepCase⟩ (by simp) k ih) n

def move : Move T0 := Move.ofSplit T0 ⟨0, Nat.zero_lt_one⟩ split

end Sub
