import Pair.Trap
namespace Pair
variable [G : Layout]
variable {k : Nat} {s : Board k} {p v x y : Fin k}


def Clear (s : Board k) (i : Fin 9) :=
  ∀ z, inT i z → (kind z = 16 ∨ kind z = 64) → s z = none

theorem finalLeaf (h : Plan s p v x y) (sp : Proper s) {a moon}
    (L : Tip a moon) (paint : s moon = some v)
    (und : Clear s a) : ¬Wins true s := by
  intro w
  have leg : Legal s L.root p := by
    refine ⟨und _ (L.inside 0).2.2.2 (.inr (L.inside 0).2.1),?_⟩
    intro j e g
    rcases L.near j e with u|⟨u,r⟩
    · exact (h.ban _ (selfExt s) sp).1 ⟨j,u,g⟩
    · rw [und j u (.inl r)] at g; contradiction
  let t := put s L.root p
  have mv : Move s t := ⟨_,_,leg,rfl⟩
  have wt : Wins false t := by
    cases w with
    | finish f => exact False.elim (f _ leg.1)
    | bob _ f => exact f t mv
  have ext := extends_move mv
  have sv : t moon = some v := ext _ _ paint
  have pr : t L.root = some p := by simp [t,put]
  have pt := proper_move sp mv
  have blank : ∀ i, t (L.rim i) = none := by
    intro i
    have ne : L.root ≠ L.rim i := by
      have g := L.inside i
      grind
    simp [t,put,ne,und _ (L.inside i).2.2.1 (.inl (L.inside i).1)]
  have lim (i d) (ld : Legal t (L.rim i) d) :
      d = x ∨ d = y ∨ i = 0 ∧ d = v := by
    have ct := (L.inside i).1
    have no (n) (u : n = 4 ∨ n = 8) : ¬occurs s n d := by
      rintro ⟨z,j,e⟩
      apply ld.2 z _ (ext _ _ e)
      rw [symmetric]
      apply ctl_adj z _ (by omega)
      rw [ct,j]
      rcases u with rfl|rfl <;> decide
    rcases h.cover d with g|g|g|g|g|g
    · exact False.elim (no 4 (.inl rfl) g)
    · exact False.elim (no 8 (.inr rfl) g)
    · subst d
      exact .inr (.inr ⟨Classical.byContradiction fun ne =>
        ld.2 _ ((L.attached i).2.2.1.mpr ne) sv,rfl⟩)
    · exact .inl g
    · exact .inr (.inl g)
    · subst d
      exact False.elim (ld.2 _ (L.attached i).1 pr)
  have both (u : Board k) (et : Ext t u) (pu : Proper u) (fu : Full u) :
      (u (L.rim 1) = some x ∧ u (L.rim 2) = some y ∨
       u (L.rim 1) = some y ∧ u (L.rim 2) = some x) ∧ x ≠ y := by
    have pair (i : Fin 6) (ni : i ≠ 0) : u (L.rim i) = some x ∨ u (L.rim i) = some y := by
      obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp (fu (L.rim i))
      have := lim i c ⟨blank i,fun z ad e => pu _ _ c ad hc (et z c e)⟩
      grind
    have a1 := pair 1 (by decide)
    have a2 := pair 2 (by decide)
    have edge := ((L.attached 1).2.2.2.1 2).2.mpr (by decide)
    have nx := pu _ _ x edge
    have ny := pu _ _ y edge
    grind
  obtain ⟨u0,e0,f0,p0⟩ := completion wt pt
  have xy := (both u0 e0 p0 f0).2
  let m := 3
  let cols : Fin 7 → Fin k := fun j =>
    if j.val = 1 then x else if j.val = 2 then y else v
  have sz : m = 3 ∨ m = 4 := by decide
  have v1 := h.vx
  have v2 := h.vy
  suffices Nonempty (Trap t m) from this.elim fun T => Trap.wins pt sz T wt
  refine ⟨⟨L.rim,cols,fun i j => ((L.attached i).2.2.2.1 j).1,?_,
    fun i j => ((L.attached i).2.2.2.1 j).2,blank,by omega,?_,?_⟩⟩
  · intro i j ni nj le lj eq
    unfold m at le lj
    unfold cols at eq
    grind
  · intro u et pu fu i j hj z aa out e
    have eu := trans ext et
    have mem : cols j = x ∨ cols j = y ∨ cols j = v := by unfold cols;grind
    rcases (L.attached i).2.2.2.2 z aa with g|g|g|g|⟨d,g⟩
    · have alt : cols j ≠ v := fun ev => (h.keep _ eu pu).1 ⟨_,g,ev ▸ e⟩
      have aa' (i) : adj z (L.rim i) := by
        apply ctl_adj _ _ (by omega)
        rw [g,(L.inside i).1];decide
      have e1 := pu _ _ _ (aa' 1) e
      have e2 := pu _ _ _ (aa' 2) e
      have := (both u et pu fu).1
      grind
    · have alt : cols j ≠ v := fun ev => (h.keep _ eu pu).2 ⟨_,g,ev ▸ e⟩
      have aa' (i) : adj z (L.rim i) := by
        apply ctl_adj _ _ (by omega)
        rw [g,(L.inside i).1];decide
      have e1 := pu _ _ _ (aa' 1) e
      have e2 := pu _ _ _ (aa' 2) e
      have := (both u et pu fu).1
      grind
    · have ne := (h.ban _ eu pu).2
      subst z
      have := et _ _ pr
      grind
    · obtain ⟨ne,ad1,ad2⟩ := (L.attached i).2.1 z g aa
      have lt := hj.2.resolve_right (fun r => ne r.1)
      have nz := hj.1
      have avoid1 : u (L.rim 1) ≠ some (cols j) := fun e1 => pu _ _ _ ad1 e1 e
      have avoid2 : u (L.rim 2) ≠ some (cols j) := fun e2 => pu _ _ _ ad2 e2 e
      have := (both u et pu fu).1
      have alt : cols j = x ∨ cols j = y := by unfold cols;grind
      grind
    · exact out d g
  · intro i d ld
    rcases lim i d ld with g|g|⟨rfl,g⟩
    · exact ⟨1,⟨by decide,.inl (by decide)⟩,by simpa [cols] using g.symm⟩
    · exact ⟨2,⟨by decide,.inl (by decide)⟩,by simpa [cols] using g.symm⟩
    · exact ⟨3,⟨by decide,.inr ⟨rfl,by change 3 ≤ m;omega⟩⟩,by simpa [cols] using g.symm⟩

theorem descend (forest : Forest) (h : Plan s p v x y) (sp : Proper s)
    (fresh : ∃ a b, bond a b ∧ hit s (inT a) ≠ true ∧ hit s (inT b) ≠ true) :
    ¬Wins true s := by
  intro w
  obtain ⟨a,b,m,i,j⟩ := fresh
  obtain ⟨ab,sm,bel,near⟩ := G.pair_adj a b m
  obtain ⟨⟨A⟩,⟨B⟩⟩ := forest a b m
  have leg : Legal s (pairV a b) v := by
    refine ⟨untouched i bel,?_⟩
    intro u e eq
    rcases near u e with g|g|g|g
    · exact (h.sat s (selfExt _) sp).1 ⟨u,g,eq⟩
    · exact (h.sat s (selfExt _) sp).2 ⟨u,g,eq⟩
    · rw [untouched i g] at eq; contradiction
    · rw [untouched j g] at eq; contradiction
  have ne : pairV a b ≠ A.root := by have := (A.inside 0).2.1;grind
  obtain ⟨_,⟨z,d,_,rfl⟩,e,pt,rt,wt⟩ := pair_move w _ _ leg sp A.root
    (untouched i (A.inside 0).2.2.2) ne
  have cl (r) (a1 : hit s (inT r) ≠ true) (a2 : inT r z ≠ true) :
      Clear (put (put s (pairV a b) v) z d) r := by
    intro u hu ku
    have ne1 : z ≠ u := by grind
    have ne2 : pairV a b ≠ u := by grind
    simp [put,ne1,ne2,untouched a1 hu]
  by_cases a1 : inT a z
  · exact finalLeaf (h.ext e) pt B rt (cl b j (fun g => ab (onlyT _ _ _ a1 g))) wt
  · exact finalLeaf (h.ext e) pt A rt (cl a i a1) wt
end Pair
