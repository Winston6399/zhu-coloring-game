import Wide.Trap
namespace Wide
variable [G : Layout]
variable {k : Nat} {s : Board k} {p v x y : Fin k}

theorem finalLeaf (h : Plan s p v x y) (sp : Proper s) {P : V → Bool} {An : V → Prop}
    (L : Tip P An) (paint : ∀ z, An z → s z = some p)
    (und : hit s P ≠ true) : ¬Wins true s := by
  intro w
  let sat := L.moon
  have leg : Legal s sat v := by
    refine ⟨untouched und (L.inside 0).2.2.2,?_⟩
    intro j e g
    rcases L.near j e with u|u|u
    · exact (h.sat _ (selfExt s) sp).1 ⟨j,u,g⟩
    · exact (h.sat _ (selfExt s) sp).2 ⟨j,u,g⟩
    · rw [untouched und u] at g; contradiction
  let t := put s sat v
  have mv : Move s t := ⟨_,_,leg,rfl⟩
  have wt : Wins false t := by
    cases w with
    | finish f => exact False.elim (f _ leg.1)
    | bob _ f => exact f t mv
  have ext := extends_move mv
  have sv : t (L.moon) = some v := by simp [t,put,sat]
  have pt := proper_move sp mv
  have blank : ∀ i, t (L.rim i) = none := by
    intro i
    have ne : sat ≠ L.rim i := by
      have g := L.inside i
      unfold sat;grind
    simp [t,put,ne,untouched und (L.inside i).2.2.1]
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
    · obtain ⟨z,u,edge⟩ := (L.attached i).1
      subst d
      exact False.elim (ld.2 _ edge (ext _ _ (paint z u)))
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
      have := eu _ _ (paint z g)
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
end Wide
namespace Wide
variable [G : Layout]
variable {k : Nat} {s : Board k} {p v x y : Fin k}

theorem afterTwo {P Q : V → Bool} (h : hit s P ≠ true) (sub : ∀ z, Q z → P z)
    {i j c d} (a : Q i = false) (b : Q j = false) :
    hit (put (put s i c) j d) Q ≠ true := by
  unfold Ne
  rw [hitPut,hitPut,a,b]
  rintro ((g|g)|g)
  · obtain ⟨z,u,w⟩ := hit_iff.mp g
    exact h (hit_iff.mpr ⟨z,sub z u,w⟩)
  all_goals contradiction

theorem follow {P An} (route : Route P An)
    (h : Plan s p v x y) (sp : Proper s) (paint : ∀ z, An z → s z = some p)
    (fresh : hit s P ≠ true) : ¬Wins true s := by
  induction route generalizing s with
  | leaf L => exact finalLeaf h sp L paint fresh
  | fork z r Q a b ne ad kids _ ih =>
    intro w
    have leg : Legal s z p := by
      refine ⟨untouched fresh a,?_⟩
      intro j edge eq
      rcases ad j edge with u|u
      · exact (h.ban _ (selfExt s) sp).1 ⟨_,u,eq⟩
      rw [untouched fresh u] at eq
      contradiction
    obtain ⟨t,⟨j,d,_,rfl⟩,e,pt,rt,wt⟩ := pair_move w z p leg sp r (untouched fresh b) ne
    have step := kids j
    have nt := afterTwo (c:=p) (d:=d) fresh step.2.2 step.1 step.2.1
    refine ih j (h.ext e) pt ?_ nt wt
    rintro b (rfl|m)
    · exact rt
    exact e _ _ (paint b m)

theorem descend (forest : Forest) (h : Plan s p v x y) (sp : Proper s)
    (fresh : ∃ a, hit s (inT a) ≠ true) : ¬Wins true s := by
  obtain ⟨a,na⟩ := fresh
  exact follow (forest a) h sp (fun _ q => False.elim q) na
end Wide
