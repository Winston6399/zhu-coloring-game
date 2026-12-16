import Lean.Legal
namespace Zhu.Control
variable {k : Nat} {s t : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

theorem alice_move (o : Sim s z) (h : Move s t) : ∃ q ∈ replies z, Sim t q := by
  obtain ⟨f,l,o⟩ := o
  obtain ⟨x,c,h,rfl⟩ := h
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (o.cover c)
  let r := if kind x = 64 ∨ (kind x = 32 ∧ z.u ≠ 4) then 0 else kind x
  have hx := kind_cases x
  have u := o.u
  have rep : represents s x r := by unfold represents r; split <;> grind
  have sr : r = 32 → z.u = 4 := by unfold r;split <;> grind
  have hh := abstract_move o h i hi rfl r rep sr
  have ri : i < z.cs.length := by simpa [o.cs] using hi
  by_cases sh : shared x = true
  · have kx := (sharer x sh).1
    refine ⟨play false z (r,i) true,List.mem_append.mpr (.inr ?_),
      advance_sim true o false r i hi x rep h ?_ ?_⟩
    · apply List.mem_map.mpr
      by_cases cond : z.u = 4
      · have rr : r = 32 := by simp [r,kx,cond]
        refine ⟨(r,i),List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_,hh⟩,by simp [rr]⟩,rfl⟩
        exact List.mem_cons.mpr (.inr
          (List.mem_flatMap.mpr ⟨r,by simp [rr],List.mem_map.mpr ⟨i,List.mem_range.mpr ri,rfl⟩⟩))
      · have rr : r = 0 := by simp [r,kx,cond]
        exact ⟨(0,0),List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨by simp [choices],
          by simp [legal]; omega⟩,by simp [cond]⟩,by rw [rr];rfl⟩
    · have bound := busy_more (s:=s) x l[i]
      have lo := o.load
      simp only [play,if_true]
      omega
    · simpa [play] using stay_shared o.space sh l[i]
  refine ⟨play false z (r,i),List.mem_append.mpr (.inl ?_),
    advance_sim false o false r i hi x rep h ?_ ?_⟩
  · apply List.mem_map.mpr
    by_cases a : r = 0
    · exact ⟨(0,0),List.mem_filter.mpr ⟨by simp [choices],by simp [legal]; omega⟩,by rw [a];rfl⟩
    have rr : r ∈ [1,2,4,8,16,32] := by simp;unfold represents at rep;grind
    exact ⟨(r,i),List.mem_filter.mpr ⟨List.mem_cons.mpr (.inr
      (List.mem_flatMap.mpr ⟨r,rr,List.mem_map.mpr ⟨i,List.mem_range.mpr ri,rfl⟩⟩)),hh⟩,rfl⟩
  · rw [busy_same (Bool.eq_false_iff.mpr sh)];exact o.load
  · have hc := ctl_step o.space x l[i]
    have hn := any_step o.space x l[i]
    rcases hx with a|a|a|a|a|a|a <;> simp [r,a,play] at * <;> first | exact hn | exact hc | split <;> exact hn

theorem pickCore (o : Model s z f l) (a : Fin 7) (e : hit s (inT a) ≠ true)
    {c} (b : has (f c) 12 = false) (j : Fin 2) :
    Legal s (ringV a j 0) c := by
  have hl := (leaf_kind a j 0).2.2.1
  simp only [inL,Bool.and_eq_true] at hl
  refine ⟨untouched e hl.1.1,?_⟩
  intro y adjy h
  rw [has12] at b
  rcases ring_adj a j y adjy with v|v|v
  · have := (o.exacts c 4 (by decide)).mpr ⟨y,v,h⟩;grind
  · have := (o.exacts c 8 (by decide)).mpr ⟨y,v,h⟩;grind
  · rw [untouched e v] at h; contradiction

theorem pickSat (o : Model s z f l) {c} (b : has (f c) 3 = false)
    (a : Fin 7) (j : Fin 2) (e : hit s (inL a j) ≠ true) :
    Legal s (satV a j) c := by
  refine ⟨untouched e (leaf_kind a j 0).2.2.2,?_⟩
  intro y adjy h
  rw [has3] at b
  rcases sat_adj a j y adjy with v|v|v
  · have := (o.exacts c 1 (by decide)).mpr ⟨y,v,h⟩;grind
  · have := (o.exacts c 2 (by decide)).mpr ⟨y,v,h⟩;grind
  · rw [untouched e v] at h; contradiction

theorem bob_move (sim : Sim s z) {m} (ok : legal true z m = true) :
    ∃ t, Move s t ∧ Sim t (play true z m) := by
  obtain ⟨f,l,o⟩ := sim
  obtain ⟨r,i⟩ := m
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨lt,h⟩ := ok
  have hi : i < l.length := by simpa [o.cs] using lt
  rw [index o i hi] at h
  have low {x : V} (u : shared x = false) : busy (put s x l[i]) ≤ z.w := by
    rw [busy_same u];exact o.load
  have low' {x : V} (v : kind x ≠ 32) : busy (put s x l[i]) ≤ z.w :=
    low (Bool.eq_false_iff.mpr (fun e => v (sharer x e).1))
  have ctr (r : Nat) (hr : r ∈ [1,2,4,8]) (vac : 0 < room s r)
      (able : ∀ x, kind x = r → s x = none → Legal s x l[i]) :
      ∃ t, Move s t ∧ Sim t (play true z (r,i)) := by
    obtain ⟨x,j,e⟩ := (room_pos _ _).mp vac
    have act := able x j e
    simp at hr
    refine ⟨_,⟨_,_,act,rfl⟩,advance_sim false o true r i hi x (.inl ⟨j.symm,by omega⟩) act (low' (by omega)) ?_⟩
    have hs := ctl_step o.space x l[i] (by omega)
    rcases hr with rfl|rfl|rfl|rfl <;> exact hs
  split at h <;> simp at h
  · exact ctr 1 (by decide) (o.u ▸ h.1.1) (fun x j e => u_move o h.2 j e)
  · exact ctr 2 (by decide) (o.a ▸ h.1.1) (fun x j e => a_move o h.1.2 h.2 j e)
  · exact ctr 4 (by decide) (o.d ▸ h.1) (fun x j e =>
      (db_move o x (.inl j) e _).mpr (by simpa [j] using h.2))
  · exact ctr 8 (by decide) (o.h ▸ h.1) (fun x j e =>
      (db_move o x (.inr j) e _).mpr (by simpa [j] using h.2))
  · obtain ⟨a,e⟩ := freshT o.space h.2
    have act := pickCore o a e h.1 0
    exact ⟨_,⟨_,_,act,rfl⟩,advance_sim false o true 16 i hi _
      (.inl ⟨(leaf_kind a 0 0).1.symm,by decide⟩) act (low' (by have := (leaf_kind a 0 0).1;omega)) (any_step o.space _ _)⟩
  · by_cases cap : z.t+z.g < 2 * max 1 z.t
    · obtain ⟨a,j,e,he⟩ := freshL o.space (by omega) cap
      have act := pickSat o h.1 a j e
      refine ⟨_,⟨_,_,act,rfl⟩,advance_sim false o true 32 i hi _
        (.inl ⟨(leaf_kind a j 0).2.1.symm,by decide⟩) act (low (ordinary a j)) ?_⟩
      have hs := sat_step o.space a j l[i] he
      by_cases u : 0 < z.t
      · rw [Nat.max_eq_right u] at cap
        simpa [play,cap,u,Nat.max_eq_right u] using hs
      · have zz : z.t = 0 := by omega
        simpa [play,zz] using hs
    · obtain ⟨a,e⟩ := freshT o.space h.2
      have act := pickSat o h.1 a 0 (fun z => e (subT z))
      refine ⟨_,⟨_,_,act,rfl⟩,advance_sim false o true 32 i hi _
        (.inl ⟨(leaf_kind a 0 0).2.1.symm,by decide⟩) act (low (ordinary a 0)) ?_⟩
      simpa [play,cap] using any_step o.space (satV a 0) l[i]
end Zhu.Control
