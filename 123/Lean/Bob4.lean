import Lean.Control
namespace Zhu.Control
def data4 := include_str "../exact4.txt"
theorem cert4 : verify 4 data4 = true := by native_decide
theorem control4 : ∀ s ∈ replies (start 4), Forces s := sound 4 _ cert4
#print axioms control4
end Zhu.Control
