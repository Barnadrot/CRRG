import «CRRGExamples».Negatives
open CRRGCore CRRGExamples
namespace Sub
def quoteChar : Char := '"'
def tick : Char := '\''
def escapes : List Char := ['\\', '\x22', '\u0022', '\n']
/- nested /- comment -/ with a quote " and the word #eval -/
def raw1 : String := r"C:\dir\"
def raw2 : String := r#"say "elab" here"#
def interp : String := s!"{"#eval"} and {quoteChar}"
def «weird"name» : Nat := 1
def move : Move (E1 8) :=
  Move.closeByComputation (E1 8) ⟨0, Nat.zero_lt_one⟩ (evenCert 8) rfl
end Sub
