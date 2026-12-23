import Join.Model
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
namespace Join.Control
variable {k : Nat} {s t : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

theorem av0 (s : S) : allow s 0 = true := rfl
theorem av1 (s : S) : allow s 1 = decide (0 < s.u) := rfl
theorem av2 (s : S) : allow s 2 = decide (0 < s.a) := rfl
theorem av4 (s : S) : allow s 4 = decide (0 < s.e) := rfl
theorem av8 (s : S) : allow s 8 = decide (0 < s.d) := rfl
theorem av16 (s : S) : allow s 16 = decide (0 < s.h) := rfl
theorem av32 (s : S) : allow s 32 = true := rfl
theorem av64 (s : S) : allow s 64 = true := rfl
theorem av128 (s : S) : allow s 128 = true := rfl
theorem av512 (s : S) : allow s 512 = decide (0 < s.w) := rfl
theorem ex0 : ex 0 = 0 := rfl
theorem tag_mem : ∀ x, tag x = 0 ∨ tag x ∈ 512 :: kinds := by native_decide
theorem denied : ∀ x y, x ≠ y → has (tag y) (ex (tag x)) → adj x y := by native_decide
theorem allowCtl : ∀ x y, kind x ≤ 16 → kind x ≠ 1 → adj x y → has (tag y) (ex (kind x)) := by native_decide
theorem sameCtl : ∀ x, kind x ≤ 16 → tag x = kind x := by native_decide
theorem per : ∀ x j, j ∈ kinds → (has (tag x) j = true ↔ kind x = j) := by
  intro x j h
  simp [kinds] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert x <;> native_decide
theorem Model.exacts (o : Model s z f l) (c j) (h : j ∈ kinds) :
    has (f c) j = true ↔ occurs s j c := by
  rw [o.flags];simp only [occurs,per _ _ h]

theorem notSeen (o : Model s z f l) {c m} (n : has (f c) m = false)
    {y} (a : has (tag y) m) : s y ≠ some c := fun e =>
  Bool.false_ne_true (n.symm.trans ((o.flags _ _).mpr ⟨_,a,e⟩))

theorem project (o : Model s z f l) {x : V} {c} (h : Legal s x c) :
    has (f c) (ex (tag x)) = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨y,a,b⟩ := (o.flags _ _).mp e
  exact h.2 _ (denied x y (by intro he;subst y;rw [h.1] at b;contradiction) a) b

theorem alice_move (sim : Sim s z) (h : Move s t) : ∃ q ∈ replies z, Sim t q := by
  obtain ⟨f,l,o⟩ := sim
  obtain ⟨x,c,h,rfl⟩ := h
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (o.cover c)
  have ri : i < z.cs.length := by simpa [o.cs] using hi
  refine ⟨play false z (tag x,i),?_,advance_sim o false _ i hi x rfl h (by simp)⟩
  apply List.mem_map.mpr
  rcases tag_mem x with e|e
  · exact ⟨(0,0),List.mem_filter.mpr ⟨by simp [choices],by simp [legal,av0,has,ex0]; omega⟩,by rw [e];rfl⟩
  have vac : allow z (tag x) = true := by
    have a := (room_pos s (kind x)).mpr ⟨x,rfl,h.1⟩
    have kx := kind_cases x
    simp [types] at kx
    rcases kx with j|j|j|j|j|j|j|j|j|j <;> rw [j] at a <;>
      simp [av0,av1,av2,av4,av8,av16,av32,av64,av128,av512,tag,j,o.u,o.a,o.e,o.d,o.h,o.w] <;> exact a
  have good : legal false z (tag x,i) := by simp [legal,ri,vac,index o i hi,project o h]
  exact ⟨(tag x,i),List.mem_filter.mpr ⟨List.mem_cons.mpr (.inr
      (List.mem_flatMap.mpr ⟨_,e,List.mem_map.mpr ⟨i,List.mem_range.mpr ri,rfl⟩⟩)),good⟩,rfl⟩

theorem pickCore (o : Model s z f l) (a : Group) (e : hit s (inT a) ≠ true)
    {c} (n : has (f c) 24 = false) (j : Leaf) :
    Legal s (ringV a j 0) c := by
  refine ⟨untouched e (leaf_kind a j 0).2,?_⟩
  intro y ad eq
  have aux : ∀ y, kind y = 8 ∨ kind y = 16 → has (tag y) 24 := by native_decide
  rcases ring_adj a j y ad with h|h|h
  · exact notSeen o n (aux _ (.inl h)) eq
  · exact notSeen o n (aux _ (.inr h)) eq
  exact Option.noConfusion ((untouched e h).symm.trans eq)

theorem db_move (o : Model s z f l) (x : V) (j : kind x = 8 ∨ kind x = 16) (e : s x = none) (c) :
    Legal s x c ↔ has (f c) (if kind x = 8 then 33 else 39) = false := by
  have eq : (if kind x = 8 then 33 else 39) = ex (tag x) := by
    rw [sameCtl x (by omega)]
    rcases j with j|j <;> rw [j] <;> rfl
  rw [eq]
  refine ⟨project o,fun n => ⟨e,fun y a => notSeen o n ?_⟩⟩
  rw [sameCtl x (by omega)]
  exact allowCtl x y (by omega) (by omega) a

theorem bob_move (sim : Sim s z) {m} (ok : legal true z m = true) :
    ∃ t, Move s t ∧ Sim t (play true z m) := by
  obtain ⟨f,l,o⟩ := sim
  obtain ⟨r,i⟩ := m
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne,
    if_true,List.contains_iff_mem,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨lt,vac⟩,n⟩,⟨mem,rep⟩,cap⟩ := ok
  have hi : i < l.length := by simpa [o.cs] using lt
  rw [index o i hi] at n rep
  suffices ∃ x, r = tag x ∧ (r = 128 → hit s wide ∨ wide x) ∧ Legal s x l[i] by
    obtain ⟨x,j,pay,a⟩ := this
    exact ⟨_,⟨_,_,a,rfl⟩,advance_sim o true _ i hi x j a (fun _ => pay)⟩
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at mem
  by_cases le : r ≤ 16
  · have av : 0 < room s r := by
      have m : r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 8 ∨ r = 16 := by omega
      rcases m with rfl|rfl|rfl|rfl|rfl <;> simpa [av1,av2,av4,av8,av16,o.u,o.a,o.e,o.d,o.h] using vac
    obtain ⟨x,j,e⟩ := (room_pos _ _).mp av
    refine ⟨x,by rw [sameCtl _ (by omega),j],by omega,e,?_⟩
    intro y a h
    by_cases q : r = 1
    · obtain ⟨u,ku,eu⟩ := (o.exacts _ 1 (by decide)).mp (rep.resolve_left (by omega)).1
      have rule : ∀ u x y, kind u = 1 → kind x = 1 → adj x y →
          adj u y ∨ has (tag y) 512 := by native_decide
      rcases rule u x y ku (by omega) a with ed|ed
      · exact o.ok u y _ ed eu h
      exact notSeen o (rep.resolve_left (by omega)).2 ed h
    exact notSeen o n (by rw [← j];exact allowCtl _ _ (by omega) (by omega) a) h
  obtain ⟨a,b,c,ne,fr,fb,fc⟩ := freshPair (few o.space (cap.resolve_left le))
  by_cases cr : r = 32
  · subst r
    exact ⟨ringV a 0 0,by simp [tag,(leaf_kind a 0 0).1],by simp,pickCore o a fr n 0⟩
  have rr : r = 64 ∨ r = 128 := by omega
  by_cases pay : r = 128 ∧ hit s wide ≠ true
  · obtain ⟨rfl,empty⟩ := pay
    refine ⟨50,by decide,fun _ => .inr (by decide),untouched empty (by decide),?_⟩
    intro y edge
    exact notSeen o n ((show ∀ y, adj 50 y → has (tag y) (ex 128) by native_decide) y edge)
  have keep : r = 128 → hit s wide ∨ ∀ x, wide x := fun eq => .inl
    (Classical.byContradiction fun h => pay ⟨eq,h⟩)
  obtain ⟨x,j,t,g⟩ := ctl_sat a b c ne r rr
  refine ⟨x,by simp [tag,j,show r ≠ 256 by omega],fun eq => (keep eq).imp_right (fun all => all x),(t.elim (untouched fr) (fun h => h.elim (untouched fb) (untouched fc))),?_⟩
  intro y ad e
  rcases g y ad with p|p
  · have law : ∀ y, (access 64 (kind y) → has (tag y) (ex 64)) ∧
        (access 128 (kind y) → has (tag y) (ex 128)) := by native_decide
    refine notSeen o n ?_ e
    rcases rr with rfl|rfl
    · exact (law y).1 p
    exact (law y).2 p
  exact Option.noConfusion ((p.elim (untouched fr) (fun h => h.elim (untouched fb) (untouched fc))).symm.trans e)
end Join.Control
