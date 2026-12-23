import Five.Control
namespace Zhu.Control
def data6 := include_str "../pol.txt"
theorem cert6 : verify 6 data6 = true := by native_decide
theorem control6 : ∀ s ∈ replies (start 6), Forces s := sound 6 _ cert6
#print axioms control6
end Zhu.Control
