import Join.End
namespace Join
variable {k : Nat} {s t : Board k} {p q v x y : Fin k}

theorem survive {u z : V → Bool} {i j : V} {c d : Fin k}
    (e : hit s u ≠ true) (sub : ∀ w, z w → u w)
    (a : z i = false) (b : z j ≠ true) : hit (put (put s i c) j d) z ≠ true := by
  rw [Ne,hitPut,hitPut]
  rintro ((g|g)|g)
  · obtain ⟨w,h,n⟩ := hit_iff.mp g
    exact e (hit_iff.mpr ⟨_,sub w h,n⟩)
  · exact Bool.false_ne_true (a.symm.trans g)
  exact b g

theorem safeguards : ∀ a, inT a (root a 0) ∧ sector a (root a 0) ∧ kind (root a 0) = 256 ∧
    (∀ w, piece a 0 w → sector a w) ∧ (∀ w, kind w = 128 → piece a 0 w = false) := by native_decide
theorem separate {a b : Group} (e : same a b) {j} (ka : sector a j) (kb : sector b j) : False := by
  have ab := onlyT j a b (sub ka) (sub kb)
  simp [same,ab] at e

theorem takePair (h : Plan s p v v x y) (sp : Proper s)
    (a b : Group) (ab : same a b) (fa : hit s (sector a) ≠ true) (fb : hit s (sector b) ≠ true)
    (nu : ¬occurs s 1 v) (ne : ¬occurs s 4 v)
    (z : V) (cz : s z = some v) (sa : served a z) (sb : served b z) : ¬Wins true s := by
  intro w
  obtain ⟨k,u,adjacent,ha,hb⟩ := pair_ok a b ab
  have leg : Legal s (pairSat a b) v := by
    refine ⟨u.elim (untouched fa) (untouched fb),?_⟩
    intro i ed eq
    rcases adjacent i ed with m|m|m
    · have law := (show ∀ y, access 128 (kind y) → kind y = 1 ∨ kind y = 4 by native_decide) i m
      rcases law with r|r
      · exact nu ⟨_,r,eq⟩
      exact ne ⟨_,r,eq⟩
    · exact Option.noConfusion ((untouched fa m).symm.trans eq)
    exact Option.noConfusion ((untouched fb m).symm.trans eq)
  have diff : pairSat a b ≠ root a 0 := by
    intro e; rw [e,(safeguards a).2.2.1] at k; contradiction
  obtain ⟨t,m,e,pt,rt,wt⟩ := pair_move w _ _ leg sp _ (untouched fa (safeguards a).2.1) diff
  have ch : ∃ l, hit t (piece l 0) ≠ true ∧ served l z ∧ adj (ringV l 0 2) (pairSat a b) := by
    obtain ⟨j,d,_,rfl⟩ := m
    have protect (l) (f : hit s (sector l) ≠ true) (q : sector l j ≠ true) :
        hit (put (put s (pairSat a b) v) j d) (piece l 0) ≠ true :=
      survive f (safeguards l).2.2.2.1 ((safeguards l).2.2.2.2 _ k)
        (fun eq => q ((safeguards l).2.2.2.1 j eq))
    by_cases test : sector a j = true
    · exact ⟨b,protect b fb (separate ab test),sb,hb⟩
    exact ⟨a,protect a fa test,sa,ha⟩
  obtain ⟨l,l0,sz,ad⟩ := ch
  have cut : Cut t l 0 v := by
    intro i n
    by_cases test : i = 2
    · subst i;exact ⟨_,rt,ad⟩
    exact ⟨_,e _ _ cz,sz i n test⟩
  exact finalLeaf (h.ext e) pt l 0 cut cut l0 wt

theorem descend (h : Plan s p q v x y) (sp : Proper s) (eq : q = v)
    (na : ¬occurs s 2 v) (ge : ∀ t, Ext s t → Proper t → ¬occurs t 4 v)
    (nu : ¬occurs s 1 v) (fresh : Fresh s) : ¬Wins true s := by
  subst q
  intro w
  obtain ⟨a,b,c,n,fa,fb,fc⟩ := fresh
  obtain ⟨r,u,ad,out,sa,sb,sc⟩ := bridge_ok a b c n
  let z := bridge a b c
  have leg : Legal s z v := by
    refine ⟨u.elim (untouched fa) (fun g => g.elim (untouched fb) (untouched fc)),?_⟩
    intro i ed o
    rcases ad i ed with m|m|m|m
    · have law := (show ∀ y, access 64 (kind y) → kind y = 1 ∨ kind y = 2 by native_decide) i m
      rcases law with j|j
      · exact nu ⟨_,j,o⟩
      exact na ⟨_,j,o⟩
    · exact Option.noConfusion ((untouched fa m).symm.trans o)
    · exact Option.noConfusion ((untouched fb m).symm.trans o)
    exact Option.noConfusion ((untouched fc m).symm.trans o)
  have diff : bridge a b c ≠ root a 0 := by
    intro e; rw [e,(safeguards a).2.2.1] at r; contradiction
  obtain ⟨t,m,e,pt,rt,wt⟩ := pair_move w _ _ leg sp _ (untouched fa (safeguards a).1) diff
  have uv : ¬occurs t 1 v := fun g =>
    no_seen pt g (by decide) (j:=64) (by decide) ⟨_,r,rt⟩
  have et := ge t e pt
  simp only [trio,Bool.and_eq_true] at n
  obtain ⟨j,d,_,rfl⟩ := m
  have safe (l) (f : hit s (inT l) ≠ true) (m : sector l j ≠ true) :=
    survive (i:=z) (c:=v) (d:=d) f (fun _ hz => sub hz) (out l) m
  by_cases ka : sector a j = true
  · exact takePair (h.ext e) pt b c n.2 (safe b fb (separate n.1.1 ka))
      (safe c fc (separate n.1.2 ka)) uv et z rt sb sc wt
  by_cases kb : sector b j = true
  · exact takePair (h.ext e) pt a c n.1.2 (safe a fa ka)
      (safe c fc (separate n.2 kb)) uv et z rt sa sc wt
  exact takePair (h.ext e) pt a b n.1.1 (safe a fa ka) (safe b fb kb) uv et z rt sa sb wt

def skipOne (g : Group) : V := ⟨29 + g.val,by omega⟩
theorem wideSpec : ∀ g, let z := skipOne g
    wide z ∧ kind z = 64 ∧ (∀ a, sector a z = false) ∧
    (∀ a, a ≠ g → served a z) ∧
    ∀ j, adj z j → kind j = 1 ∨ kind j = 2 ∨ (kind j = 32 ∧ inT g j = false) := by
  unfold served;native_decide
def Rare (s : Board k) (v : Fin k) :=
  ∀ i j, kind i = 32 → kind j = 32 → s i = some v → s j = some v → i=j

theorem omitGroup (r : Rare s v) (many : 5 < used s) :
    ∃ g, hit s (inT g) ∧ ∀ i, kind i = 32 → s i = some v → inT g i := by
  by_cases test : ∃ i, kind i = 32 ∧ s i = some v
  · obtain ⟨i,ki,hi⟩ := test
    obtain ⟨g,gi⟩ := (show ∀ i, kind i = 32 → ∃ g, inT g i by native_decide) i ki
    exact ⟨g,hit_iff.mpr ⟨i,gi,by simp [hi]⟩,fun j kj hj => (r i j ki kj hi hj) ▸ gi⟩
  have occ : ∃ g, hit s (inT g) := by
    apply Classical.byContradiction
    intro h
    have eq : used s = 0 := List.countP_eq_zero.mpr (fun g _ e => h ⟨g,e⟩)
    omega
  obtain ⟨g,hg⟩ := occ
  exact ⟨g,hg,fun i ki hi => False.elim (test ⟨i,ki,hi⟩)⟩

theorem broad (h : Plan s p v v x y) (sp : Proper s)
    (na : ¬occurs s 2 v) (ge : ∀ t, Ext s t → Proper t → ¬occurs t 4 v)
    (nu : ¬occurs s 1 v) (r : Rare s v) (many : 5 < used s) (bound : used s ≤ 6)
    (free : hit s wide ≠ true) : ¬Wins true s := by
  intro w
  obtain ⟨g,hg,ban⟩ := omitGroup r many
  obtain ⟨wz,kz,out,serv,adjz⟩ := wideSpec g
  let z := skipOne g
  have leg : Legal s z v := by
    refine ⟨untouched free wz,?_⟩
    intro i ed ci
    rcases adjz _ ed with j|j|⟨j,off⟩
    · exact nu ⟨_,j,ci⟩
    · exact na ⟨_,j,ci⟩
    exact Bool.false_ne_true (off.symm.trans (ban _ j ci))
  obtain ⟨a,_,_,fa,_⟩ := chooseTwo (fun a => hit s (inT a)) (Nat.le_trans bound (by decide))
  have diff : z ≠ root a 0 := by
    intro e;change kind z = 64 at kz;rw [e,(safeguards a).2.2.1] at kz;contradiction
  obtain ⟨t,m,e,pt,rt,wt⟩ := pair_move w _ _ leg sp _ (untouched fa (safeguards a).1) diff
  have uv : ¬occurs t 1 v := fun u =>
    no_seen pt u (by decide) (j:=64) (by decide) ⟨_,kz,rt⟩
  have ev := ge t e pt
  obtain ⟨j,d,_,rfl⟩ := m
  have lim : used (put s j d) ≤ 7 :=
    Nat.le_trans (oneMore Trees (by native_decide) s inT onlyT j d) (by change used s + 1 ≤ 7;omega)
  obtain ⟨b,c,bc,fb,fc⟩ := chooseTwo (fun i => hit (put s j d) (inT i)) lim
  have safe (l) (f : hit (put s j d) (inT l) ≠ true) :
      hit (put (put s z v) j d) (sector l) ≠ true ∧ served l z := by
    rw [Ne,hitPut,not_or] at f
    exact ⟨survive f.1 (fun _ hz => sub hz) (out l) (fun u => f.2 (sub u)),
      serv l (fun eq => f.1 (eq.symm ▸ hg))⟩
  exact takePair (h.ext e) pt b c bc (safe b fb).1 (safe c fc).1 uv ev z rt
    (safe b fb).2 (safe c fc).2 wt

theorem route (h : Plan s p q v x y) (sp : Proper s) (eq : q = v)
    (na : ¬occurs s 2 v) (ge : ∀ t, Ext s t → Proper t → ¬occurs t 4 v)
    (nu : ¬occurs s 1 v) {n} (hs : Space s n) (lt : n < 7) (r : n < 6 ∨ Rare s v) :
    ¬Wins true s := by
  by_cases small : used s ≤ 5
  · exact descend h sp eq na ge nu (freshPair small)
  subst q
  unfold Space at hs
  apply broad h sp na ge nu (r.resolve_left (by omega)) (by omega) (by omega)
  intro e
  rw [e] at hs
  simp at hs
  omega

end Join
