import Lean.OpenModel
namespace Zhu.Six
open Zhu.Control
variable {s t : Board6} {c : C} {x : V} {a : Fin 7} {l : Fin 2} {i : Fin 6}
variable {z : Opening} {f : C → Nat}

theorem arrived (o : Exact s z f) (r : occurs s 1 0) (h : z.h = 0) : Base s := by
  have g : kind 10 = 8 := by decide
  rw [o.h] at h
  cases e : s 10 with
  | none => have := (room_pos s 8).mpr ⟨10,g,e⟩;omega
  | some c => exact ⟨o.ok,r,c,10,g,e⟩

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

theorem useTwo (o : Exact s z f) (r : occurs s 1 0) (h : two z) : Wins true s := by
  simp only [two,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.all_eq_true,sizeP o] at h
  obtain ⟨⟨⟨⟨⟨u,b⟩,p⟩,all⟩,_⟩,num⟩ := h
  have base := arrived o r b
  rw [o.u] at u;rw [o.h] at b
  have pair : PairU s := by
    have w := memberP o 0 (by omega)
    have v := memberP o 1 (by omega)
    by_cases g : (picks f)[0]'(by omega) = 0
    · refine ⟨_,v,?_⟩
      intro eq
      have := injIdx (distinctP f) _ _ (g.trans eq.symm);omega
    exact ⟨_,w,g⟩
  have flags (c) : (f c = 0 ∨ f c = 1) ∨ f c = 8 :=
    all _ (by rw [o.cs];exact List.mem_map.mpr ⟨c,range_mem _,rfl⟩)
  have absent (j) (m : j ∈ types) (a : j ≠ 1) (d : j ≠ 8) (c) : ¬occurs s j c := by
    rw [←flagAt o c j m]
    simp [types] at m
    rcases flags c with (q|q)|q <;> rw [q] <;>
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide
  have other (x) (a : kind x ≠ 1) (d : kind x ≠ 8) : s x = none := by
    cases e : s x with
    | none => rfl
    | some c =>
      have m : kind x ∈ types := by simp [types];exact kind_cases x
      exact False.elim (absent _ m a d c ⟨x,rfl,e⟩)
  have lc : left s = 3 := by
    rw [o.cs,List.countP_map] at num
    refine Eq.trans (List.countP_congr ?_) num
    intro c _
    simp only [un_iff,Unused,Function.comp_apply,beq_iff_eq,
      ←flagAt o c 1 (by decide),←flagAt o c 8 (by decide),
      ←flagAt o c 2 (by decide),←flagAt o c 4 (by decide)]
    rcases flags c with (q|q)|q <;> rw [q] <;> decide
  have count (j) (a : j ≠ 1) (d : j ≠ 8) :
      room s j = vertices.countP (fun x => decide (kind x = j)) := by
    apply List.countP_congr
    intro x _
    by_cases t : kind x = j
    · subst j;simp [other x a d]
    simp [t]
  have aa : room s 2 = 3 := (count 2 (by decide) (by decide)).trans (by native_decide)
  have dd : room s 4 = 3 := (count 4 (by decide) (by decide)).trans (by native_decide)
  have slot : Slots s := ⟨⟨base,pair,u,b⟩,by omega,by omega,fun c _ =>
    ⟨absent 16 (by decide) (by decide) (by decide) c,absent 32 (by decide) (by decide) (by decide) c⟩⟩
  apply twoWin slot
  · intro a l;left;intro i
    have := (leaf_kind a l i).1
    exact other _ (by omega) (by omega)
  have e : blanks s = vertices.countP (fun x => kind x != 1 && kind x != 8) := by
    apply List.countP_congr
    intro x _
    by_cases a : kind x = 1
    · have n : s x ≠ none := fun g => (show ¬0 < room s 1 by omega) ((room_pos s 1).mpr ⟨x,a,g⟩)
      simp [a,n]
    by_cases d : kind x = 8
    · have n : s x ≠ none := fun g => (show ¬0 < room s 8 by omega) ((room_pos s 8).mpr ⟨x,d,g⟩)
      simp [d,n]
    simp [other x a d,a,d]
  rw [e];native_decide
end Zhu.Six
