import Lean.Arrival
namespace Zhu.Six
open Zhu.Control
variable {s t : Board6} {c : C} {x : V} {a : Fin 7} {l : Fin 4} {i : Fin 6}
variable {z : Opening} {f : C → Nat}

theorem defend {b} (d : Defence b z) (h : Live s z) : Wins (!b) s := by
  induction d generalizing s with
  | done g =>
    obtain ⟨r,_,o⟩ := h
    rcases Bool.or_eq_true_iff.mp g with u|v
    · exact useTwo o r u
    exact useThree o r v _
  | already g =>
    obtain ⟨r,_,o⟩ := h
    exact useThree o r g _
  | pair a _ _ _ ih =>
    obtain ⟨r,_,o⟩ := h
    apply Wins.bob
    · rw [o.u,o.a] at a
      have e : 0 < room s 1 ∨ 0 < room s 2 := by omega
      rcases e with g|g
      · obtain ⟨x,j,e⟩ := (room_pos _ _).mp g
        exact ⟨_,_,_,zeroPlay o.ok r e (.inl j),rfl⟩
      · obtain ⟨x,j,e⟩ := (room_pos _ _).mp g
        exact ⟨_,_,_,zeroPlay o.ok r e (.inr j),rfl⟩
    rintro t ⟨x,c,lg,rfl⟩
    have m : Move s (put s x c) := ⟨_,_,lg,rfl⟩
    exact ih _ (projected o lg) ⟨occ_ext (extends_move m) r,advanceReal o lg⟩
  | reply g _ ih =>
    obtain ⟨r,_,o⟩ := h
    obtain ⟨t,m,q⟩ := realize o g
    exact Wins.alice m (ih ⟨occ_ext (extends_move m) r,q⟩)

def start6 : Opening := ⟨4,3,3,1,[0,0,0,0,0,0]⟩
theorem blank : Exact (fun _ => none) start6 (fun _ => 0) := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · native_decide
  · native_decide
  · native_decide
  · native_decide
  · simp [Proper]
  simp [has]

theorem six : Alice 6 := by
  let s : Board6 := fun _ => none
  have act : Legal s 0 0 := by simp [Legal,s]
  have m : Move s (put s 0 0) := ⟨_,_,act,rfl⟩
  exact Wins.alice m (defend entry ⟨⟨0,rfl,by simp [put]⟩,advanceReal blank act⟩)

#print axioms six
end Zhu.Six
