import Five.Play
set_option maxRecDepth 6000
namespace Zhu.Small
open Zhu.OpenCtl
variable {s t : Board5} {c : C} {x : V}
variable {z : Opening} {f : C → Nat}

theorem arrived (o : Exact s z f) (r : occurs s 1 0) (h : z.h = 0) : Base s := by
  have g : kind 8 = 16 := by decide
  rw [o.h] at h
  cases e : s 8 with
  | none => have := (room_pos s 16).mpr ⟨8,g,e⟩;omega
  | some c => exact ⟨o.ok,r,c,8,g,e⟩

def picks (f : C → Nat) := palette.filter (fun c => has (f c) 1)
theorem sizeP (o : Exact s z f) : protect z = (picks f).length := by
  rw [protect,o.cs,List.countP_map,List.countP_eq_length_filter];rfl
theorem distinctP (f) : (picks f).Nodup :=
  List.Pairwise.filter _ (show palette.Nodup by decide)
theorem memberP (o : Exact s z f) (i) (e : i < (picks f).length) :
    occurs s 1 (picks f)[i] :=
  (flagAt o _ 1 (by decide)).mp (List.mem_filter.mp (List.getElem_mem e)).2

theorem armedAt (o : Exact s z f) (q : dormant z) : Armed s := by
  unfold dormant at q
  rcases Bool.or_eq_true_iff.mp q with h|h
  · left
    have no : room s 2048 = 0 := o.gate ▸ (beq_iff_eq.mp h)
    exact fun eq => Nat.ne_of_gt ((room_pos s 2048).mpr ⟨99,rfl,eq⟩) no
  let ls := palette.filter fun c => !has (f c) 4096
  have sz : 3 ≤ ls.length := by
    rw [o.cs,List.countP_map] at h
    simpa [ls,List.countP_eq_length_filter] using h
  have free (i : Nat) (hi : i < ls.length) : ¬occurs s 4096 ls[i] := by
    intro g
    have m := (List.mem_filter.mp (show ls[i] ∈ ls from List.getElem_mem hi)).2
    simp [(flagAt o _ 4096 (by decide)).mpr g] at m
  have nd : ls.Nodup := List.Pairwise.filter _ (show palette.Nodup by decide)
  refine .inr ⟨_,_,_,free 0 (by omega),free 1 (by omega),free 2 (by omega),?_,?_,?_⟩
  all_goals intro e;have := injIdx nd _ _ e;omega

theorem gateAt (o : Exact s z f) (q : simple z) : OpenGate s := by
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp q).2 with h|h
  · left
    have no : room s 2048 = 0 := o.gate ▸ (beq_iff_eq.mp h)
    exact fun eq => Nat.ne_of_gt ((room_pos s 2048).mpr ⟨99,rfl,eq⟩) no
  by_cases e : s 99 ≠ none
  · exact .inl e
  simp only [o.cs,List.any_eq_true,List.mem_map,Bool.not_eq_true'] at h
  obtain ⟨_,⟨c,_,rfl⟩,lo⟩ := h
  refine .inr ⟨c,Classical.byContradiction e,?_⟩
  intro y ad u
  exact Bool.false_ne_true (lo.symm.trans ((o.flags _ _).mpr ⟨y, (show ∀ y, adj 99 y →
    has (kind y) 12288 by native_decide) y ad,u⟩))

theorem useThree (o : Exact s z f) (h : three z)  : Three s := by
  simp only [three,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,sizeP o] at h
  have l : 2 < (picks f).length := h.1
  refine ⟨_,_,_,memberP o 0 (by omega),memberP o 1 (by omega),memberP o 2 l,?_,?_,?_⟩
  all_goals intro e;have := injIdx (distinctP f) _ _ e;omega

end Zhu.Small
