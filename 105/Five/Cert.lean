import Five.Control
namespace Zhu.Control
def data3 := include_str "../s3.txt"
theorem cert3 : verify 3 data3 = true := by native_decide
theorem control3 : ∀ s ∈ replies (start 3), Forces s := sound 3 _ cert3
#print axioms control3
def data4 := include_str "../s4.txt"
theorem cert4 : verify 4 data4 = true := by native_decide
theorem control4 : ∀ s ∈ replies (start 4), Forces s := sound 4 _ cert4
#print axioms control4
def data6 := include_str "../s6.txt"
theorem cert6 : verify 6 data6 = true := by native_decide
theorem control6 : ∀ s ∈ replies (start 6), Forces s := sound 6 _ cert6
#print axioms control6
end Zhu.Control
