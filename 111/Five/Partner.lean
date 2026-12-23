import Five.Playable
import Five.Table
import Five.View
set_option maxRecDepth 6000
namespace Zhu.Small
open Zhu.Cycle
variable {s t : Board5} {c p : C} {x : V} {a : Group} {l : Leaf} {i : Fin 6}
def mate (r : Nat) (i : Fin 6) : Fin 6 :=
  if (r = 2 ∧ i = 0) ∨ (r = 4 ∧ i = 2) then i+4 else i+2
theorem geometry (r : Nat) (hr : r = 1 ∨ r = 2 ∨ r = 4) :
    ∀ a l i, dist i (mate r i) ∧
    ∀ y, adj (ringV a l (mate r i)) y → (∀ j, ringV a l j ≠ y) →
      adj (ringV a l i) y ∨ access r (kind y) := by
  rcases hr with rfl|rfl|rfl <;> native_decide
def External (s : Board5) (a : Group) (l : Leaf) (i : Fin 6) (v : C) :=
  ∀ t, Ext s t → Proper t → ∀ y, adj (ringV a l i) y → (∀ j, ringV a l j ≠ y) → t y ≠ some v
theorem partner (sp : Proper s) (g : Guard s) (h : s (ringV a l i) = some c) :
    ∃ j, dist i j ∧ External s a l j c := by
  obtain ⟨w,u,b⟩ := guardClean g h (leaf_kind a l i).1
  have hr : kind w = 1 ∨ kind w = 2 ∨ kind w = 4 := by
    have hc := kind_cases w
    simp [types] at hc
    have no : kind w ≠ 8 ∧ kind w ≠ 16 := by
      constructor <;> intro eq <;>
        exact sp _ _ _ ((ctl_adj w _ u).mpr (by rw [eq,(leaf_kind a l i).1];decide)) b h
    omega
  obtain ⟨d,e⟩ := geometry _ hr a l i
  refine ⟨_,d,?_⟩
  intro t et pt y ad out eq
  rcases e y ad out with aa|aa
  · exact pt _ _ _ aa (et _ _ h) eq
  exact pt _ _ _ ((ctl_adj w y u).mpr aa) (et _ _ b) eq
end Zhu.Small
