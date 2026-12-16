import Wide.Main
import Lean.Descent
namespace Wide
-- Non-vacuity. The 137-vertex member also has its own direct proof.
def example137 : Layout where
  n := 137
  kind := Zhu.kind
  adj := Zhu.adj
  symmetric := Zhu.symmetric
  loopless := Zhu.loopless
  kind_cases := Zhu.kind_cases
  ctl_adj := by native_decide
  hub := by native_decide
  hb := by native_decide
  inT := Zhu.inT
  inL := Zhu.inL
  outsideT := Zhu.outsideT
  onlyT := Zhu.onlyT
  uniq := by native_decide
  subset := by native_decide
  ringV := Zhu.ringV
  satV := Zhu.satV
  leaf_kind := Zhu.leaf_kind
  sat_adj := Zhu.sat_adj
  ring_adj := Zhu.ring_adj
  adj01 := by native_decide

section
local instance : Layout := example137
def choose (a : Fin 7) (z : Zhu.V) : Fin 2 :=
  if Zhu.inL a 0 z then 1 else 0
theorem zones : Forest := by
  intro a
  refine Route.fork (Zhu.root a) (Zhu.satV a 0)
    (fun z => Zhu.inL a (choose a z)) (Zhu.root_ok a).1
    (Layout.subset a 0 _ (Zhu.leaf_kind a 0 0).2.2.2) ?_ (Zhu.root_ok a).2.1 ?_ ?_
  · exact (show ∀ a, Zhu.root a ≠ Zhu.satV a 0 by native_decide) a
  · exact (show ∀ a y, Zhu.inL a (choose a y) (Zhu.root a) = false ∧
      Zhu.inL a (choose a y) y = false ∧ ∀ x, Zhu.inL a (choose a y) x → Zhu.inT a x
        by native_decide) a
  intro y
  let l := choose a y
  apply Route.leaf
  refine ⟨Zhu.ringV a l,Zhu.satV a l,Zhu.leaf_kind a l,Zhu.sat_adj a l,?_⟩
  intro i
  have att := Zhu.attach a l i
  refine ⟨⟨Zhu.root a,Or.inl rfl,att.1⟩,att.2.1,att.2.2.1,att.2.2.2.1,?_⟩
  intro z h
  rcases att.2.2.2.2 z h with g|g|g|g|g
  · exact .inl g
  · exact .inr (.inl g)
  · exact .inr (.inr (.inl (.inl g)))
  · exact .inr (.inr (.inr (.inl g)))
  · exact .inr (.inr (.inr (.inr g)))

theorem tested : Bob 5 := obstruction zones
#print axioms tested
end
end Wide
