import Five.Playable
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

theorem useThree (o : Exact s z f) (r : occurs s 1 0) (h : three z) (b) : Wins b s := by
  simp only [three,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,sizeP o] at h
  have l : 2 < (picks f).length := h.1
  apply thrWin (arrived o r h.2)
  refine ⟨_,_,_,memberP o 0 (by omega),memberP o 1 (by omega),memberP o 2 l,?_,?_,?_⟩
  all_goals intro e;have := injIdx (distinctP f) _ _ e;omega

end Zhu.Small
