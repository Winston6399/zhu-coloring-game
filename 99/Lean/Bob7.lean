import Lean.Control
namespace Zhu.Control
def data7 := include_str "../exact7.txt"
theorem cert7 : verify 7 data7 = true := by native_decide
theorem control7 : ∀ s ∈ replies (start 7), Forces s := sound 7 _ cert7
#print axioms control7
end Zhu.Control
