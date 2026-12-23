import Five.Model
import Five.Split
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000
namespace Zhu.Control
variable {k : Nat} {s t : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

instance lowDec (m) : Decidable (low m) := inferInstanceAs (Decidable (1279 &&& m = m))
theorem tag_mem : ∀ x, tag x = 0 ∨ tag x ∈ 1216 :: kinds := by native_decide
theorem denied : ∀ x y, has (tag y) (ex (tag x)) → adj x y := by native_decide
theorem allowCtl : ∀ x y, kind x ≤ 16 → kind x ≠ 1 → adj x y → has (tag y) (ex (kind x)) := by native_decide
theorem sameCtl : ∀ x, kind x ≤ 16 → tag x = kind x := by native_decide
theorem per : ∀ x j, j ∈ [1,2,4,8,16] → (has (tag x) j = true ↔ kind x = j) := by
  intro x j h
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> revert x <;> native_decide
theorem Model.exacts (o : Model s z f l) (c j) (h : j ∈ [1,2,4,8,16]) :
    has (f c) j = true ↔ occurs s j c := by
  have low : low j := by
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide
  rw [o.flags c j low];simp only [occurs,per _ _ h]

theorem notSeen (o : Model s z f l) {c m} (n : has (f c) m = false)
    {y} (a : has (tag y) m) (low : low m := by decide) : s y ≠ some c := fun e =>
  Bool.false_ne_true (n.symm.trans ((o.flags _ _ low).mpr ⟨_,a,e⟩))

theorem project (o : Model s z f l) {x : V} {c} (h : Legal s x c) :
    has (f c) (ex (tag x)) = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨y,a,b⟩ := (o.flags _ _ ((show ∀ x, low (ex (tag x)) by native_decide) x)).mp e
  exact h.2 _ (denied x y a) b

theorem alice_move (sim : Sim s z) (h : Move s t) : ∃ q ∈ replies z, Sim t q := by
  obtain ⟨f,l,o⟩ := sim
  obtain ⟨x,c,h,rfl⟩ := h
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (o.cover c)
  have ri : i < z.cs.length := by simpa [o.cs] using hi
  refine ⟨play false z (tag x,i),?_,advance_sim o false _ i hi x (.inl rfl) h (by simp) (by simp)
    (fun e => False.elim ((show ∀ x, tag x ≠ 16384 by native_decide) x e))⟩
  apply List.mem_map.mpr
  rcases tag_mem x with e|e
  · exact ⟨(0,0),List.mem_filter.mpr ⟨by simp [choices],by simp [legal,allow,has,ex]; omega⟩,by rw [e];rfl⟩
  have vac : allow z (tag x) = true := by
    by_cases hh : x = 35
    · subst x
      change allow z 1216 = true
      have zh : z.hy = 0 := by simp [o.hy,h.1]
      simp [allow,zh]
    have a := (room_pos s (kind x)).mpr ⟨x,rfl,h.1⟩
    have kx := kind_cases x
    simp [types] at kx
    have no : kind x ≠ 1024 := fun h => hh ((show ∀ x, kind x = 1024 → x = 35 by native_decide) x h)
    rcases kx with j|j|j|j|j|j|j|j|j|j|j|j|j <;> rw [j] at a <;>
      simp [allow,tag,j,o.u,o.a,o.e,o.d,o.h] <;> first | exact a | contradiction
  have safe : (z.bonus && tag x == 1 && has (f l[i]) 4) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    simp only [Bool.and_eq_true,beq_iff_eq] at hh
    obtain ⟨⟨b,u⟩,p⟩ := hh
    have e := (o.exacts _ _ (by decide : 4 ∈ [1,2,4,8,16])).mp p
    have ext := extends_move (show Move s (put s x l[i]) from ⟨_,_,h,rfl⟩)
    exact (o.extra b).1.noU e ext (proper_move o.ok ⟨_,_,h,rfl⟩)
      ⟨x,(show ∀ x, tag x = 1 → kind x = 1 by native_decide) x u,by simp [put]⟩
  have good : legal false z (tag x,i) := by
    simp only [legal,ri,vac,index o i hi,project o h,safe];rfl
  exact ⟨(tag x,i),List.mem_filter.mpr ⟨List.mem_cons.mpr (.inr
      (List.mem_flatMap.mpr ⟨_,e,List.mem_map.mpr ⟨i,List.mem_range.mpr ri,rfl⟩⟩)),good⟩,rfl⟩

theorem pickCore (o : Model s z f l) (a : Group) (e : hit s (inT a) ≠ true)
    {c} (n : has (f c) 24 = false) (j : Leaf) :
    Legal s (ringV a j 0) c := by
  refine ⟨untouched e (leaf_kind a j 0).2,?_⟩
  intro y ad eq
  have aux : ∀ y, kind y = 8 ∨ kind y = 16 → has (tag y) 24 := by native_decide
  rcases ring_adj a j y ad with h|h|h
  · exact notSeen o n (aux _ (.inl h)) (by decide) eq
  · exact notSeen o n (aux _ (.inr h)) (by decide) eq
  exact Option.noConfusion ((untouched e h).symm.trans eq)

theorem db_move (o : Model s z f l) (x : V) (j : kind x = 8 ∨ kind x = 16) (e : s x = none) (c) :
    Legal s x c ↔ has (f c) (if kind x = 8 then 33 else 39) = false := by
  have eq : (if kind x = 8 then 33 else 39) = ex (tag x) := by
    rw [sameCtl x (by omega)]
    rcases j with j|j <;> rw [j] <;> rfl
  rw [eq]
  refine ⟨project o,fun n => ⟨e,fun y a => notSeen o n ?_ ((show ∀ x, low (ex (tag x)) by native_decide) x)⟩⟩
  rw [sameCtl x (by omega)]
  exact allowCtl x y (by omega) (by omega) a

theorem stockSite (o : Model s z f l) (i) (hi : i < l.length) (extra : Bool)
    (g : stock z i extra) : usable s l[i] ∨ (extra && z.hy == 0) ∧ alt s l[i] := by
  unfold stock at g
  rw [index o i hi] at g
  apply locate o.budget _ (o.danger _) g
  rw [o.sn]
  cases e : (has (f l[i]) 64 && !has (f l[i]) 1024)
  · exact paidLoss
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at e
  obtain ⟨x,m,b⟩ := (o.flags _ _ (by decide : low 64)).mp e.1
  have r := (show ∀ x, has (tag x) 64 → kind x = 64 ∨ has (tag x) 1024 by native_decide) x m
  have a : kind x = 64 := r.resolve_right fun d =>
    Bool.false_ne_true (e.2.symm.trans ((o.flags _ _ (by decide)).mpr ⟨_,d,b⟩))
  have := lossSaving (s:=s) (c:=l[i]) ⟨x,a,b⟩
  simp;omega

theorem rootPlay (o : Model s z f l) (i) (hi : i < l.length) (g : corner z i) :
    ∃ t, Move s t ∧ Sim t (play true z (16384,i)) := by
  simp only [corner,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',index o i hi,o.cs,List.any_eq_true,List.mem_map] at g
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨b,t⟩,_⟩,sn⟩,hy⟩,e⟩,_⟩,_⟩,n⟩,_,⟨v,_,rfl⟩,p,q⟩ := g
  have ee := (o.exacts _ 4 (by decide)).mp e
  have a := o.space
  have u := (o.score b).2.2
  rw [sn,hy,t] at a u
  obtain ⟨y,vtag,ve⟩ := (o.flags _ _ (by decide)).mp p
  obtain ⟨j,lg,h⟩ := freeRoot (v:=l[i]) a u
    (fun y => Bool.false_ne_true (n.symm.trans ((o.exacts _ _ (by decide)).mpr y)))
    ⟨v,fun eq => Bool.false_ne_true (q.symm.trans (eq.symm ▸ e)),y,(show ∀ y, has (tag y) 32 → kind y = 32 ∨ kind y = 8192 by native_decide) y vtag,ve⟩
  refine ⟨_,⟨_,_,lg,rfl⟩,advance_sim o true _ i hi _ (.inr ⟨rfl,(safeguards j).2.2.1⟩) lg
    (by simp) (by simp) (fun _ => ⟨sn,?_,markRoot j ee,_,occ_ext (extends_move ⟨_,_,lg,rfl⟩) ee⟩)⟩
  rw [sn,hy,t];exact h

theorem bob_move (sim : Sim s z) {m} (ok : legal true z m = true) :
    ∃ t, Move s t ∧ Sim t (play true z m) := by
  obtain ⟨f,l,o⟩ := sim
  obtain ⟨r,i⟩ := m
  by_cases cornerCase : r = 16384
  · subst r
    have b : i < z.cs.length ∧ corner z i := by simpa [legal,allow,ex,has] using ok
    exact rootPlay o i (by simpa [o.cs] using b.1) b.2
  simp only [legal,show (r == 16384) = false by simp [cornerCase],Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne,
    List.contains_iff_mem,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨lt,vac⟩,n⟩,⟨⟨mem,rep⟩,cap⟩,init⟩ := ok
  have hi : i < l.length := by simpa [o.cs] using lt
  rw [index o i hi] at n rep
  by_cases special : r = 64
  · subst r
    obtain ⟨⟨_,old⟩,g⟩ := init.resolve_left (by decide)
    rw [index o i hi] at old
    have guard (j : Nat) (m : ∀ x, kind x = j → has (tag x) (ex 64)) : ¬occurs s j l[i] := by
      rintro ⟨x,h,e⟩
      exact notSeen o n (m x h) (by decide) e
    have nu := guard 1 (by native_decide)
    have na := guard 2 (by native_decide)
    have avail : supply s l[i] (seedAge z) := by
      unfold seedAge
      split
      next h =>
        simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
        exact fourReady (Nat.le_trans o.budget h.1) (o.sn.symm.trans h.2) nu na
      have us := stockSite o i hi false g
      exact stockReady (by simpa using us) nu na
    have outside : ¬occurs s 64 l[i] := by
      rintro ⟨x,h,b⟩
      exact notSeen o old (by rw [tag,h];decide) (by decide) b
    obtain ⟨x,j,a,bk⟩ := stockToSeed avail outside
    exact ⟨_,⟨_,_,a,rfl⟩,advance_sim o true _ i hi x (.inl (by simp [tag,j])) a (by simp)
      (fun _ _ => ⟨old,bk⟩) (by simp)⟩
  suffices ∃ x, r = tag x ∧ (r = 128 → hit s wide ∨ wide x) ∧ Legal s x l[i] by
    obtain ⟨x,j,pay,a⟩ := this
    exact ⟨_,⟨_,_,a,rfl⟩,advance_sim o true _ i hi x (.inl j) a (fun _ => pay) (by simp [special]) (by simp [cornerCase])⟩
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at mem
  by_cases le : r ≤ 16
  · have av : 0 < room s r := by
      have m : r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 8 ∨ r = 16 := by omega
      rcases m with rfl|rfl|rfl|rfl|rfl <;> simpa [allow,o.u,o.a,o.e,o.d,o.h] using vac
    obtain ⟨x,j,e⟩ := (room_pos _ _).mp av
    refine ⟨x,by rw [sameCtl _ (by omega),j],by omega,e,?_⟩
    intro y a h
    by_cases q : r = 1
    · obtain ⟨u,ku,eu⟩ := (o.exacts _ 1 (by decide)).mp (rep.resolve_left (by omega))
      have ad := (ctl_adj _ _ (by omega)).mp a
      exact o.ok u y _ ((ctl_adj _ _ (by omega)).mpr (by rwa [show kind u = kind x by omega])) eu h
    exact notSeen o n (by rw [← j];exact allowCtl _ _ (by omega) (by omega) a)
      (by rw [← j,← sameCtl x (by omega)];exact (show ∀ x, low (ex (tag x)) by native_decide) x) h
  have lt6 := cap.resolve_left le
  by_cases cr : r = 32
  · subst r
    obtain ⟨a,fr⟩ := freshT o.space (by omega)
    exact ⟨ringV a 0 0,by simp [tag,(leaf_kind a 0 0).1],by simp,pickCore o a fr n 0⟩
  have eq : r = 128 := by omega
  subst r
  by_cases empty : hit s wide ≠ true
  · refine ⟨34,by decide,fun _ => .inr (by decide),untouched empty (by decide),?_⟩
    intro y edge
    exact notSeen o n ((show ∀ y, adj 34 y → has (tag y) (ex 128) by native_decide) y edge)
  have lim := o.budget
  unfold paid at lim
  obtain ⟨a,b,ab,fa,fb⟩ := chooseTwo (fun i => hit s (inT i)) (show used s ≤ 6 by omega)
  obtain ⟨j,u,adjacent,_⟩ := pair_ok a b ab
  refine ⟨pairSat a b,by simp [tag,j],fun _ => .inl (Classical.byContradiction empty),
    u.elim (fun h => untouched fa (sub h)) (fun h => untouched fb (sub h)),?_⟩
  intro y ad e
  rcases adjacent y ad with p|p|p
  · exact notSeen o n ((show ∀ y, access 128 (kind y) → has (tag y) (ex 128) by native_decide) y p) (by decide) e
  · exact Option.noConfusion ((untouched fa (sub p)).symm.trans e)
  exact Option.noConfusion ((untouched fb (sub p)).symm.trans e)
end Zhu.Control
