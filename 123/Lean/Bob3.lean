import Lean.Control
namespace Zhu.Control
def data3 := include_str "../exact3.txt"
theorem cert3 : verify 3 data3 = true := by native_decide
theorem control3 : ∀ s ∈ replies (start 3), Forces s := sound 3 _ cert3
#print axioms control3
end Zhu.Control
