import NinetyNine.Control
namespace Small.Control
def data5 := include_str "../lean5.txt"
theorem cert5 : verify 5 data5 = true := by native_decide
theorem control5 : ∀ s ∈ replies (start 5), Forces s := sound 5 _ cert5
#print axioms control5
end Small.Control
