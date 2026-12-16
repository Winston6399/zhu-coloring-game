import Pair.Model
namespace Pair.Control
variable [G : Layout]
variable {k : Nat} {s t : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

theorem alice_move (o : Sim s z) (h : Move s t) : ∃ q ∈ replies z, Sim t q := by
  obtain ⟨f,l,o⟩ := o
  obtain ⟨x,c,h,rfl⟩ := h
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (o.cover c)
  let r := if kind x = 64 then 0 else kind x
  have hx := kind_cases x
  have rep : represents s x r := by unfold represents r; split <;> grind
  have hh := abstract_move o h i hi rfl r rep
  have ri : i < z.cs.length := by simpa [o.cs] using hi
  refine ⟨play false z (r,i),?_,advance_sim o false r i hi x rep h ?_⟩
  · apply List.mem_map.mpr
    by_cases a : r = 0
    · exact ⟨(0,0),List.mem_filter.mpr ⟨by simp [choices],by simp [legal]; omega⟩,by rw [a];rfl⟩
    have rr : r ∈ [1,2,4,8,16,32] := by simp;unfold represents at rep;grind
    exact ⟨(r,i),List.mem_filter.mpr ⟨List.mem_cons.mpr (.inr
      (List.mem_flatMap.mpr ⟨r,rr,List.mem_map.mpr ⟨i,List.mem_range.mpr ri,rfl⟩⟩)),hh⟩,rfl⟩
  · have hc := ctl_step o.space x l[i]
    have hn := any_step o.space x l[i]
    rcases hx with a|a|a|a|a|a|a <;> simp [r,a,play] at * <;> first | exact hn | exact hc | split <;> exact hn

theorem pickCore (o : Model s z f l) (a : Fin 9) (e : hit s (inT a) ≠ true)
    {c} (b : has (f c) 12 = false) :
    Legal s (ringV a 0) c := by
  have hs := (leaf_kind a 0).2
  refine ⟨untouched e hs,?_⟩
  intro y adjy h
  rw [has12] at b
  rcases ring_adj a y adjy with v|v|v
  · have := (o.exacts c 4 (by decide)).mpr ⟨y,v,h⟩;grind
  · have := (o.exacts c 8 (by decide)).mpr ⟨y,v,h⟩;grind
  · rw [untouched e v] at h; contradiction

theorem satellite_step (o : Model s z f l) {c} (b : has (f c) 3 = false)
    (lt : z.t < 7) :
    ∃ x, kind x = 32 ∧ Legal s x c ∧
      (z.g < 2 → (∀ i, inT i x = false) ∨ used s < z.t) := by
  rw [has3] at b
  have out (y) (h : s y = some c) (a : kind y = 1 ∨ kind y = 2) : False := by
    rcases a with a|a
    · have := (o.exacts c 1 (by decide)).mpr ⟨y,a,h⟩;grind
    · have := (o.exacts c 2 (by decide)).mpr ⟨y,a,h⟩;grind
  by_cases r : z.g < 2 ∧ ∃ i, s (stock i) = none
  · obtain ⟨_,i,e⟩ := r
    exact ⟨stock i,(G.spare i).1,⟨e,fun y a h => out y h ((G.spare i).2 y a)⟩,
      fun _ => .inl (G.outside i)⟩
  obtain ⟨i,j,m,a,d⟩ := freshPair o.space lt
  obtain ⟨_,u,v,w⟩ := G.pair_adj i j m
  refine ⟨pairV i j,u,⟨untouched a v,?_⟩,fun g =>
    .inr ((spare_or_slack o.space g).resolve_left (fun e => r ⟨g,e⟩))⟩
  intro y ay hy
  rcases w y ay with e|e|e|e
  · exact out y hy (.inl e)
  · exact out y hy (.inr e)
  · rw [untouched a e] at hy; contradiction
  · rw [untouched d e] at hy; contradiction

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
    refine ⟨_,⟨_,_,act,rfl⟩,advance_sim o true r i hi x (.inl ⟨j.symm,by omega⟩) act ?_⟩
    have hs := ctl_step o.space x l[i] (by omega)
    rcases hr with rfl|rfl|rfl|rfl <;> exact hs
  split at h <;> simp at h
  · exact ctr 8 (by decide) (o.h ▸ h.1) (fun x j e =>
      (db_move o x j e _).mpr h.2)
  · obtain ⟨a,e⟩ := freshT o.space h.2
    have act := pickCore o a e h.1
    exact ⟨_,⟨_,_,act,rfl⟩,advance_sim o true 16 i hi _
      (.inl ⟨(leaf_kind a 0).1.symm,by decide⟩) act (any_step o.space _ _)⟩
  · obtain ⟨x,j,act,extra⟩ := satellite_step o h.1 h.2
    refine ⟨_,⟨_,_,act,rfl⟩,advance_sim o true 32 i hi _
      (.inl ⟨j.symm,by decide⟩) act ?_⟩
    by_cases g : z.g < 2
    · simpa [play,g] using hold_step o.space x l[i] (extra g)
    · simpa [play,g] using any_step o.space x l[i]
end Pair.Control
