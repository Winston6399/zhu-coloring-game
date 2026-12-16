import Five.Bob
import Five.Basic
namespace Zhu.Control
def data3 := include_str "../search3.txt"
theorem cert3 : verify 3 data3 = true := by native_decide
theorem smallLoss (k : Nat) (h : k < 4) : ¬Alice k := by
  by_cases e : k = 3
  · subst k; exact negative 3 (by decide) (sound 3 _ cert3)
  exact small k (by omega)
#print axioms smallLoss
end Zhu.Control
