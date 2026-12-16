import Limit.Broad
import Limit.Pairs
namespace Limit
def edges : List Edge :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),
   (4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)]
def omissions : List Mask :=
  [1,2,4,8,16,32,64,128,256,3,12,48,192,384]
theorem sharp : Pairs edges ∧ edges.length = 16 ∧ Broad omissions ∧ omissions.length = 14 := by
  unfold Pairs Broad
  native_decide

def order (p : List Edge) (b : List Mask) := 11 + 9*7 + p.length + b.length + 3
theorem optimal :
    (Pairs edges ∧ Broad omissions ∧ order edges omissions = 107) ∧
    ∀ p b, Pairs p → Broad b → 16 ≤ p.length ∧ 14 ≤ b.length ∧ 107 ≤ order p b := by
  refine ⟨⟨sharp.1,sharp.2.2.1,by decide⟩,?_⟩
  intro p b hp hb
  have a := pair_minimum hp
  have c := broad_minimum hb
  exact ⟨a,c,by unfold order;omega⟩
#print axioms optimal
end Limit
