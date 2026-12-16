import Lean.Legal
import Lean.Design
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
  let ms := (choices z).filter (legal false z)
  let es := ms.filter (fun m => m.1 == 32 || (m.1 == 0 && z.u != 4))
  have specialMem (kx : kind x = 32) (n : Nat) :
      play false z (r,i) n ∈ es.map (fun m => play false z m n) := by
    apply List.mem_map.mpr
    by_cases cond : z.u = 4
    · have rr : r = 32 := by simp [r,kx,cond]
      refine ⟨(r,i),List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_,hh⟩,by simp [rr]⟩,rfl⟩
      exact List.mem_cons.mpr (.inr
        (List.mem_flatMap.mpr ⟨r,by simp [rr],List.mem_map.mpr ⟨i,List.mem_range.mpr ri,rfl⟩⟩))
    · have rr : r = 0 := by simp [r,kx,cond]
      exact ⟨(0,0),List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨by simp [choices],
        by simp [legal]; omega⟩,by simp [cond]⟩,by rw [rr];rfl⟩
  have lo := o.load
  by_cases sh : broad x = true
  · have kx := ((clues x).1 sh).1
    obtain ⟨sp,eq⟩ := special o.space l[i] h.1 sh
    refine ⟨play false z (r,i) 2,List.mem_append.mpr (.inr (List.mem_append.mpr
      (.inl (specialMem kx 2)))),advance_sim 2 o false r i hi x rep h ?_ ?_⟩
    · change min 2 _ ≤ min 2 (z.w+1)
      omega
    · by_cases cond : z.u = 4 <;> simpa [play,r,kx,cond] using sp
  by_cases du : reservePoint x = true
  · have kx := ((clues x).2.1 du).1
    obtain ⟨sp,eq,lg⟩ := extra o.space l[i] h.1 du
    refine ⟨play false z (r,i) 1,List.mem_append.mpr (.inr (List.mem_append.mpr
      (.inr ?_))),advance_sim 1 o false r i hi x rep h ?_ ?_⟩
    · simp only [if_pos lg]
      exact specialMem kx 1
    · rw [eq];exact lo
    · simpa [play] using sp
  obtain ⟨sp,eq⟩ := ordinary o.space l[i] h.1 (Bool.eq_false_iff.mpr sh) (Bool.eq_false_iff.mpr du)
  refine ⟨play false z (r,i),List.mem_append.mpr (.inl ?_),
    advance_sim 0 o false r i hi x rep h ?_ ?_⟩
  · apply List.mem_map.mpr
    by_cases a : r = 0
    · exact ⟨(0,0),List.mem_filter.mpr ⟨by simp [choices],by simp [legal]; omega⟩,by rw [a];rfl⟩
    have rr : r ∈ [1,2,4,8,16,32] := by simp;unfold represents at rep;grind
    exact ⟨(r,i),List.mem_filter.mpr ⟨List.mem_cons.mpr (.inr
      (List.mem_flatMap.mpr ⟨r,rr,List.mem_map.mpr ⟨i,List.mem_range.mpr ri,rfl⟩⟩)),hh⟩,rfl⟩
  · rw [eq];exact lo
  · have hc := fun a => (ctl_step o.space l[i] h.1 a).1
    rcases hx with a|a|a|a|a|a|a <;> simp [r,a,play] at * <;> first | exact sp | exact hc | split <;> exact sp

theorem pickCore (o : Model s z f l) (a : Fin 9) (e : hit s (inT a) ≠ true)
    {c} (b : has (f c) 12 = false) (j : Fin 1) :
    Legal s (ringV a j 0) c := by
  have hl := (leaf_kind a j 0).2
  refine ⟨untouched e hl,?_⟩
  intro y adjy h
  rw [has12] at b
  rcases ring_adj a j y adjy with v|v|v
  · have := (o.exacts c 4 (by decide)).mpr ⟨y,v,h⟩;grind
  · have := (o.exacts c 8 (by decide)).mpr ⟨y,v,h⟩;grind
  · rw [untouched e v] at h; contradiction

theorem satLegal (o : Model s z f l) {c} (b : has (f c) 3 = false) {x}
    (e : s x = none) (adjx : ∀ y, adj x y → kind y = 1 ∨ kind y = 2 ∨ s y = none) :
    Legal s x c := by
  refine ⟨e,?_⟩
  intro y adjy h
  rw [has3] at b
  rcases adjx y adjy with v|v|v
  · have := (o.exacts c 1 (by decide)).mpr ⟨y,v,h⟩;grind
  · have := (o.exacts c 2 (by decide)).mpr ⟨y,v,h⟩;grind
  · rw [v] at h; contradiction

theorem bob_move (sim : Sim s z) {m} (ok : legal true z m = true) :
    ∃ t, Move s t ∧ Sim t (play true z m) := by
  obtain ⟨f,l,o⟩ := sim
  obtain ⟨r,i⟩ := m
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨lt,h⟩ := ok
  have hi : i < l.length := by simpa [o.cs] using lt
  rw [index o i hi] at h
  have ctr (r : Nat) (hr : r ∈ [1,2,4,8]) (vac : 0 < room s r)
      (able : ∀ x, kind x = r → s x = none → Legal s x l[i]) :
      ∃ t, Move s t ∧ Sim t (play true z (r,i)) := by
    obtain ⟨x,j,e⟩ := (room_pos _ _).mp vac
    have act := able x j e
    simp at hr
    obtain ⟨hs,eq⟩ := ctl_step o.space l[i] e (by omega)
    refine ⟨_,⟨_,_,act,rfl⟩,advance_sim 0 o true r i hi x (.inl ⟨j.symm,by omega⟩) act ?_ ?_⟩
    · rw [eq];exact o.load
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
    have kx := (leaf_kind a 0 0).1
    have cf := clues (ringV a 0 0)
    obtain ⟨sp,eq⟩ := ordinary o.space l[i] act.1 (by grind) (by grind)
    refine ⟨_,⟨_,_,act,rfl⟩,advance_sim 0 o true 16 i hi _
      (.inl ⟨kx.symm,by decide⟩) act ?_ sp⟩
    rw [eq];exact o.load
  · by_cases vac : z.g < 3
    · obtain ⟨x,r,e⟩ := available o.space vac
      have kx := ((clues x).2.1 r).1
      have act := satLegal o h.1 e (fun y a => (extra_adj x r y a).imp_right Or.inl)
      obtain ⟨sp,eq,_⟩ := extra o.space l[i] e r
      refine ⟨_,⟨_,_,act,rfl⟩,advance_sim 0 o true 32 i hi _
        (.inl ⟨kx.symm,by decide⟩) act ?_ ?_⟩
      · rw [eq];exact o.load
      simpa [play,vac] using sp
    · have lt := h.2.resolve_left vac
      have le : Trees.countP (mark s) ≤ 6 := by
        change used s ≤ 6
        have := o.space.1
        omega
      obtain ⟨a,b,m,ea,eb⟩ := (design _).1 le
      obtain ⟨x,kx,u,r,out,ad,_⟩ := pair_exists _ _ m
      have e : s x = none := out.elim (untouched (unmarked ea)) (untouched (unmarked eb))
      have act : Legal s x l[i] := by
        apply satLegal o h.1 e
        intro y aj
        rcases ad y aj with j|j|j|j
        · exact .inl j
        · exact .inr (.inl j)
        · exact .inr (.inr (untouched (unmarked ea) j))
        · exact .inr (.inr (untouched (unmarked eb) j))
      obtain ⟨sp,eq⟩ := ordinary o.space l[i] e u r
      refine ⟨_,⟨_,_,act,rfl⟩,advance_sim 0 o true 32 i hi _
        (.inl ⟨kx.symm,by decide⟩) act ?_ ?_⟩
      · rw [eq];exact o.load
      simpa [play,vac] using sp
end Zhu.Control
