import Lean.Descent
namespace Zhu
variable {k : Nat} {s : Board k} {p q v x y : Fin k}

def piece (a : Fin 9) (x : V) := inT a x && kind x != 32
theorem coreSub : ∀ a y, piece a y → inT a y := by native_decide
theorem localKind : ∀ a y, piece a y → kind y ≠ 32 := by native_decide
theorem pieces : ∀ a, piece a (root a) ∧ ∀ i, piece a (ringV a 0 i) ∧
    ∀ y, adj (root a) y → kind y = 1 ∨ piece a y := by native_decide

theorem finalLeaf (h : Plan s p q v x y) (sp : Proper s) (a : Fin 9)
    (r : ∃ z, s z = some v ∧ ∀ i, i ≠ 0 → adj (ringV a 0 i) z)
    (b : ∃ z, s z = some q ∧ ∀ i, i ≠ 0 → adj (ringV a 0 i) z)
    (und : hit s (piece a) ≠ true) : ¬ Wins true s := by
  intro w
  let sat := root a
  have leg : Legal s sat p := by
    refine ⟨untouched und (pieces a).1,?_⟩
    intro j edge eq
    rcases ((pieces a).2 0).2 j edge with a1|a1
    · exact (h.ban _ (selfExt s) sp).1 ⟨_,a1,eq⟩
    rw [untouched und a1] at eq;contradiction
  let t := put s sat p
  have mv : Move s t := ⟨_,_,leg,rfl⟩
  have wt : Wins false t := by
    cases w with
    | finish f => exact False.elim (f _ leg.1)
    | bob _ f => exact f t mv
  have ext := extends_move mv
  have rp : t (root a) = some p := by simp [t,put,sat]
  obtain ⟨rv,sv,av⟩ := r
  obtain ⟨rq,sq,aq⟩ := b
  have pt := proper_move sp mv
  have blank : ∀ i, t (ringV a 0 i) = none := by
    intro i
    have ne : sat ≠ ringV a 0 i := by
      exact (show ∀ a i, root a ≠ ringV a 0 i by native_decide) a i
    simp [t,put,ne,untouched und ((pieces a).2 i).1]
  have lim (i d) (ld : Legal t (ringV a 0 i) d) :
      d = x ∨ d = y ∨ i = 0 ∧ (d = v ∨ d = q) := by
    have ct := (leaf_kind a 0 i).1
    have no (n) (u : n = 4 ∨ n = 8) : ¬occurs s n d := by
      rintro ⟨z,j,e⟩
      apply ld.2 z _ (ext _ _ e)
      rw [symmetric,ctl_adj z _ (by omega),ct,j]
      rcases u with rfl|rfl <;> decide
    rcases h.cover d with g|g|g|g|g|g|g
    · exact False.elim (no 4 (.inl rfl) g)
    · exact False.elim (no 8 (.inr rfl) g)
    · subst d
      exact .inr (.inr ⟨Classical.byContradiction fun ne =>
        ld.2 _ (av i ne) (ext _ _ sv),.inl rfl⟩)
    · exact .inl g
    · exact .inr (.inl g)
    · subst d; exact False.elim (ld.2 _ (attach a 0 i).1 rp)
    · subst d
      exact .inr (.inr ⟨Classical.byContradiction fun ne =>
        ld.2 _ (aq i ne) (ext _ _ sq),.inr rfl⟩)
  have both (u : Board k) (et : Ext t u) (pu : Proper u) (fu : Full u) :
      (u (ringV a 0 1) = some x ∧ u (ringV a 0 2) = some y ∨
       u (ringV a 0 1) = some y ∧ u (ringV a 0 2) = some x) ∧ x ≠ y := by
    have pair (i : Fin 6) (ni : i ≠ 0) : u (ringV a 0 i) = some x ∨ u (ringV a 0 i) = some y := by
      obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp (fu (ringV a 0 i))
      have := lim i c ⟨blank i,fun z ad e => pu _ _ c ad hc (et z c e)⟩
      grind
    have a1 := pair 1 (by decide)
    have a2 := pair 2 (by decide)
    have edge := ((attach a 0 1).2.2.2.1 2).2.mpr (by decide)
    have nx := pu _ _ x edge
    have ny := pu _ _ y edge
    grind
  obtain ⟨u0,e0,f0,p0⟩ := completion wt pt
  have xy := (both u0 e0 p0 f0).2
  let m := if q = v then 3 else 4
  let cols : Fin 7 → Fin k := fun j =>
    if j.val = 1 then x else if j.val = 2 then y else if j.val = 3 then v else q
  have sz : m = 3 ∨ m = 4 := by unfold m;split <;> simp
  have v1 := h.vx
  have v2 := h.vy
  have q1 := h.qx
  have q2 := h.qy
  suffices Nonempty (Trap t m) from this.elim fun T => Trap.wins pt sz T wt
  refine ⟨⟨ringV a 0,cols,fun i j => ((attach a 0 i).2.2.2.1 j).1,?_,
    fun i j => ((attach a 0 i).2.2.2.1 j).2,blank,by omega,?_,?_⟩⟩
  · intro i j ni nj le lj eq
    have small : m = 4 → q ≠ v := by unfold m;split <;> grind
    unfold cols at eq
    grind
  · intro u et pu fu i j hj lj z aa out e
    have eu := trans ext et
    have mem : cols j = x ∨ cols j = y ∨ cols j = v := by have := hj.1;unfold cols;grind
    rcases (attach a 0 i).2.2.2.2 z aa with g|g|g|g|⟨d,g⟩
    · by_cases mv : cols j = v
      · exact (h.keep _ eu pu).1 ⟨_,g,by rwa [←mv]⟩
      have avoid (l) : u (ringV a 0 l) ≠ some (cols j) := fun e1 =>
        pu _ _ _ (by rw [symmetric,ctl_adj _ _ (by omega),g,(leaf_kind a 0 l).1]; decide) e1 e
      have := (both u et pu fu).1
      have a1 := avoid 1
      have a2 := avoid 2
      grind
    · by_cases mv : cols j = v
      · exact (h.keep _ eu pu).2 ⟨_,g,by rwa [←mv]⟩
      have avoid (l) : u (ringV a 0 l) ≠ some (cols j) := fun e1 =>
        pu _ _ _ (by rw [symmetric,ctl_adj _ _ (by omega),g,(leaf_kind a 0 l).1]; decide) e1 e
      have := (both u et pu fu).1
      have a1 := avoid 1
      have a2 := avoid 2
      grind
    · subst z
      have ne := (h.ban _ eu pu).2
      have := et _ _ rp
      grind
    · obtain ⟨ne,ad1,ad2⟩ := (attach a 0 i).2.1 z g aa
      have lt := hj.2.resolve_right (fun r => ne r.1)
      have nz := hj.1
      have avoid1 : u (ringV a 0 1) ≠ some (cols j) := fun e1 => pu _ _ _ ad1 e1 e
      have avoid2 : u (ringV a 0 2) ≠ some (cols j) := fun e2 => pu _ _ _ ad2 e2 e
      have := (both u et pu fu).1
      have alt : cols j = x ∨ cols j = y := by unfold cols;grind
      grind
    · exact out d g
  · intro i d ld
    rcases lim i d ld with g|g|⟨rfl,g|g⟩
    · exact ⟨1,⟨by decide,.inl (by decide)⟩,by simpa [cols] using g.symm⟩
    · exact ⟨2,⟨by decide,.inl (by decide)⟩,by simpa [cols] using g.symm⟩
    · exact ⟨3,⟨by decide,.inr ⟨rfl,by change 3 ≤ m;omega⟩⟩,by simpa [cols] using g.symm⟩
    · by_cases eq : q = v
      · exact ⟨3,⟨by decide,.inr ⟨rfl,by change 3 ≤ m;omega⟩⟩,by simpa [cols,eq] using g.symm⟩
      · exact ⟨4,⟨by decide,.inr ⟨rfl,by change 4 ≤ m;simp [m,eq]⟩⟩,by simpa [cols] using g.symm⟩
end Zhu
