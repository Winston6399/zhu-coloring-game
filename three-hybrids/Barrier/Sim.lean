import Barrier.Model
namespace Zhu.Control
variable {g : Layout} {s t : B g} {z : S} {f : C → Nat} {l : List C}
theorem notSeen (o : Model s z f l) {c m} (n : has (f c) m = false)
    {y} (a : has (tag y) m) (lo : low m := by rfl) : s y ≠ some c := fun e =>
  Bool.false_ne_true (n.symm.trans ((o.flags _ _ lo).mpr ⟨_,a,e⟩))
theorem project (o : Model s z f l) {x : V g} {c} (h : Legal s x c) :
    has (f c) (avoid (kind x)) = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  by_cases u : kind x = 1
  · have a : avoid (kind x) = (472 ||| 4096) := by rw [u];rfl
    rw [a,has_join,Bool.or_eq_true] at e
    rcases e with e|e
    · obtain ⟨y,p,q⟩ := (o.flags _ _ (by rfl : low 472)).mp e
      exact h.2 y (denied x y (by rw [a,has_join,p];rfl)) q
    · obtain ⟨y,p,q⟩ := o.root c e
      exact h.2 y (u_root x y u p) q
  have lo : low (avoid (kind x)) := by
    cases x with
    | out x => simp [low,kind,avoid]
    | core x => exact (show ∀ x, role x ≠ 1 → 511 &&& avoid (role x) = avoid (role x) by native_decide) x u
  obtain ⟨y,a,b⟩ := (o.flags _ _ lo).mp e
  exact h.2 y (denied x y a) b

theorem alice_move (sim : Sim s z) (m : Move s t) : ∃ q ∈ replies z, Sim t q := by
  obtain ⟨f,l,o⟩ := sim
  obtain ⟨x,c,h,rfl⟩ := m
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (o.cover c)
  obtain ⟨mem,ma,eq,one⟩ := label_ok x
  have ri : i < z.cs.length := by simpa [o.cs] using hi
  refine ⟨play false z (label x,i),?_,advance o false _ i hi x (.inl ⟨rfl,rfl⟩) h⟩
  have vac (r) (a : r ∈ [1,2,4,8,16]) (e : label x = r) : 0 < room s r := by
    have q := (eq r a).mp e
    cases x with
    | core y => exact (room_pos s r).mpr ⟨y,q,h.1⟩
    | out y => simp [kind] at q; simp [←q] at a
  have mh (r) (a : r ∈ mlist) (e : label x = r) : (z.cs.any fun y => has y r) = false := by
    have lo : low r := by simp [mlist] at a;rcases a with rfl|rfl|rfl <;> rfl
    rw [o.cs,List.any_map,Bool.eq_false_iff]
    intro w
    revert w
    rw [List.any_eq_true]
    rintro ⟨d,_,q⟩
    obtain ⟨y,b,u⟩ := (o.flags d r lo).mp q
    rw [one r a e y b,h.1] at u;contradiction
  have allowx : allow z (label x) := by
    have v := mem
    simp [kinds] at v
    rcases v with a|a|a|a|a|a|a|a|a|a|a|a <;> rw [a] <;>
      first | rfl | simpa only [allow,o.u,o.a,o.e,o.d,o.h,decide_eq_true_eq] using vac _ (by decide) a
            | simp [allow,mh _ (by decide) a]
  apply List.mem_map.mpr
  refine ⟨(label x,i),List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
  · exact List.mem_flatMap.mpr ⟨label x,mem,List.mem_map.mpr ⟨i,List.mem_range.mpr ri,rfl⟩⟩
  simp [legal,ri,allowx,index o i hi,ma,project o h]

def Clean (s : B g) (a : Group) := ∀ y, unit y = some a → s y = none
theorem Model.clean (o : Model s z f l) (h : z.t < 8) : ∃ a, Clean s a := by
  obtain ⟨a,_,e⟩ := o.space.fresh (List.finRange 8) (by native_decide) (by simpa using h)
  exact ⟨a,e⟩
theorem rLegal (o : Model s z f l) {a} (q : Clean s a) {c} (h : has (f c) 1 = false) :
    Legal s (root g a) c := by
  refine ⟨q _ (location g a).1,fun y e => ?_⟩
  rcases (core_or g a y).1 e with p|p
  · exact notSeen o h p
  · simp [q y p]
theorem cLegal (o : Model s z f l) {a} (q : Clean s a) {c} (h : has (f c) 24 = false) :
    Legal s (ringV g a 0) c := by
  refine ⟨q _ ((location g a).2 0),fun y e => ?_⟩
  rcases (core_or g a y).2 e with p|p
  · exact notSeen o h p
  · simp [q y p]
theorem mLegal (o : Model s z f l) {r c} (u : allow z r) (m : r ∈ mlist)
    (p : has (f c) 7 = false) (q : has (f c) (8*r) = false) :
    ∃ j, r = bit j ∧ Legal s (site g j) c := by
  have er : ∃ j, r = bit j := by
    simp [mlist] at m;rcases m with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  have ub : (z.cs.any fun y => has y r) = false := by
    simp [mlist] at m;rcases m with rfl|rfl|rfl <;> simpa [allow,mlist] using u
  obtain ⟨j,rfl⟩ := er
  refine ⟨j,rfl,?_,?_⟩
  · cases e : s (site g j) with
    | none => rfl
    | some d =>
      have lo : low (bit j) := (show ∀ j, 511 &&& bit j = bit j by native_decide) j
      have seen := (o.flags d _ lo).mpr ⟨site g j,by rw [site_tag];exact (show ∀ j, has (bit j) (bit j) by native_decide) j,e⟩
      rw [o.cs,List.any_map] at ub
      exact False.elim (Bool.false_ne_true (ub.symm.trans (List.any_eq_true.mpr ⟨d,o.cover d,seen⟩)))
  · intro y e a
    rcases site_adj g j y e with h|h
    · exact (notSeen o p h (by rfl)) a
    exact Bool.false_ne_true (q.symm.trans (o.spoil c j y h e a))

theorem bob_move (sim : Sim s z) {m} (ok : legal true z m) :
    ∃ t, Move s t ∧ Sim t (play true z m) := by
  obtain ⟨f,l,o⟩ := sim
  obtain ⟨r,i⟩ := m
  simp only [legal,if_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.contains_iff_mem] at ok
  obtain ⟨⟨hi,u⟩,a⟩ := ok
  have e : i < l.length := by simpa [o.cs] using hi
  rw [index o i e] at a
  suffices ∃ x : V g, fits true r x ∧ Legal s x l[i] by
    obtain ⟨x,h,k⟩ := this
    exact ⟨_,⟨_,_,k,rfl⟩,advance o true r i e x h k⟩
  rcases a with ((⟨rfl,q⟩|⟨⟨rfl,p⟩,q⟩)|⟨⟨rfl,p⟩,q⟩)|⟨⟨j,p⟩,q⟩
  · have pos : 0 < room s 8 := by simpa [allow,o.d] using u
    obtain ⟨x,h,k⟩ := (room_pos s 8).mp pos
    exact ⟨.core x,.inr ⟨rfl,.inl ⟨rfl,h⟩⟩,k,fun y v => notSeen o q (ctrl (.core x) y h v)⟩
  · obtain ⟨a,w⟩ := o.clean p
    exact ⟨_,.inr ⟨rfl,.inr (.inr (.inl ⟨rfl,a,rfl⟩))⟩,cLegal o w q⟩
  · obtain ⟨a,w⟩ := o.clean p
    exact ⟨_,.inr ⟨rfl,.inr (.inr (.inr ⟨rfl,a,rfl⟩))⟩,rLegal o w q⟩
  · obtain ⟨j,h,k⟩ := mLegal o u j p q
    exact ⟨_,.inr ⟨rfl,.inr (.inl ⟨j,h,rfl⟩)⟩,k⟩
end Zhu.Control
