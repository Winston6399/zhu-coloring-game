import Five.Trap
import Five.Space
set_option maxRecDepth 10000
namespace Zhu
variable {k : Nat} {s t : Board k}
structure Plan (s : Board k) (p q v x y : Fin k) : Prop where
  vx : v ≠ x
  vy : v ≠ y
  qx : q ≠ x
  qy : q ≠ y
  ban : ∀ t, Ext s t → Proper t → (¬occurs t 1 p) ∧ p ≠ v ∧ p ≠ x ∧ p ≠ y ∧ p ≠ q
  keep : ∀ t, Ext s t → Proper t → ∀ c, c = v ∨ c = q →
    ¬occurs t 8 c ∧ ¬occurs t 16 c
  cover : ∀ c, occurs s 8 c ∨ occurs s 16 c ∨ c = v ∨ c = x ∨ c = y ∨ c = p ∨ c = q

structure Instant (s : Board k) (p q v x y : Fin k) : Prop where
  vx : v ≠ x
  vy : v ≠ y
  qx : q ≠ x
  qy : q ≠ y
  ban : (¬occurs s 1 p) ∧ p ≠ v ∧ p ≠ x ∧ p ≠ y ∧ p ≠ q
  keep : ∀ t, Ext s t → Proper t → ∀ c, c = v ∨ c = q →
    ¬occurs t 8 c ∧ ¬occurs t 16 c
  cover : ∀ c, occurs s 8 c ∨ occurs s 16 c ∨ c = v ∨ c = x ∨ c = y ∨ c = p ∨ c = q

theorem Plan.ext {p q v x y} (h : Plan s p q v x y) (e : Ext s t) : Plan t p q v x y := by
  refine ⟨h.vx,h.vy,h.qx,h.qy,fun u f => h.ban u (trans e f),
    fun u f => h.keep u (trans e f),?_⟩
  intro c
  rcases h.cover c with a|a|a
  · exact .inl (occ_ext e a)
  · exact .inr (.inl (occ_ext e a))
  · exact .inr (.inr a)

theorem pair_move (w : Wins true s) (x : V) (c : Fin k) (h : Legal s x c)
    (sp : Proper s) (z : V) (e : s z = none) (ne : x ≠ z) :
    ∃ t, Move (put s x c) t ∧ Ext s t ∧ Proper t ∧ t x = some c ∧ Wins true t := by
  have m : Move s (put s x c) := ⟨x,c,h,rfl⟩
  cases w with
  | finish f => exact False.elim (f x h.1)
  | bob _ reply =>
    have rr := reply _ m
    cases rr with
    | finish f => exact False.elim (f z (by simp [put,ne,e]))
    | alice g a => exact ⟨_,g,trans (extends_move m) (extends_move g),
        proper_move (proper_move sp m) g,extends_move g _ _ (by simp [put]),a⟩

variable {p q v x y : Fin k}
def piece (a : Group) (l : Leaf) (z : V) :=
  inT a z && z.val ≥ 36 && z.val < 99 && l.val == 0
theorem pieces : ∀ a l, piece a l (root a l) ∧ ∀ i, piece a l (ringV a l i) ∧
    ∀ y, adj (root a l) y → kind y = 1 ∨ piece a l y := by native_decide

def Cut (s : Board k) (a : Group) (l : Leaf) (v : Fin k) :=
  ∀ i, i ≠ 0 → ∃ z, s z = some v ∧ adj (ringV a l i) z

theorem nowLeaf (h : Instant s p q v x y) (sp : Proper s) (a : Group) (l : Leaf)
    (r : Cut s a l v) (b : Cut s a l q)
    (und : hit s (piece a l) ≠ true) : ¬ Wins true s := by
  intro w
  let sat := root a l
  have leg : Legal s sat p := by
    refine ⟨untouched und (pieces a l).1,?_⟩
    intro j edge eq
    rcases ((pieces a l).2 0).2 j edge with a1|a1
    · exact h.ban.1 ⟨_,a1,eq⟩
    exact Option.noConfusion ((untouched und a1).symm.trans eq)
  let t := put s sat p
  have mv : Move s t := ⟨_,_,leg,rfl⟩
  have wt : Wins false t := by
    cases w with
    | finish f => exact False.elim (f _ leg.1)
    | bob _ f => exact f t mv
  have ext := extends_move mv
  have rp : t (root a l) = some p := by simp [t,put,sat]
  have pt := proper_move sp mv
  have blank : ∀ i, t (ringV a l i) = none := by
    intro i
    have ne : sat ≠ ringV a l i := by
      exact (show ∀ a l i, root a l ≠ ringV a l i by native_decide) a l i
    simp [t,put,ne,untouched und ((pieces a l).2 i).1]
  have lim (i d) (ld : Legal t (ringV a l i) d) :
      d = x ∨ d = y ∨ i = 0 ∧ (d = v ∨ d = q) := by
    have ct := (leaf_kind a l i).1
    have no (n) (u : n = 8 ∨ n = 16) : ¬occurs s n d := by
      rintro ⟨z,j,e⟩
      apply ld.2 z _ (ext _ _ e)
      rw [symmetric,ctl_adj z _ (by omega),ct,j]
      rcases u with rfl|rfl <;> decide
    rcases h.cover d with g|g|g|g|g|g|g
    · exact False.elim (no 8 (.inl rfl) g)
    · exact False.elim (no 16 (.inr rfl) g)
    · subst d
      exact .inr (.inr ⟨Classical.byContradiction (fun ne => by
        obtain ⟨z,e,g⟩ := r i ne
        exact ld.2 _ g (ext _ _ e)),.inl rfl⟩)
    · exact .inl g
    · exact .inr (.inl g)
    · subst d; exact False.elim (ld.2 _ (attach a l i).1 rp)
    · subst d
      exact .inr (.inr ⟨Classical.byContradiction (fun ne => by
        obtain ⟨z,e,g⟩ := b i ne
        exact ld.2 _ g (ext _ _ e)),.inr rfl⟩)
  have both (u : Board k) (et : Ext t u) (pu : Proper u) (fu : Full u) :
      ∀ i j, i ≠ 0 → j ≠ 0 → adj (ringV a l i) (ringV a l j) →
      (u (ringV a l i) = some x ∧ u (ringV a l j) = some y ∨
       u (ringV a l i) = some y ∧ u (ringV a l j) = some x) ∧ x ≠ y := by
    intro i j ni nj edge
    have pair (i : Fin 6) (ni : i ≠ 0) : u (ringV a l i) = some x ∨ u (ringV a l i) = some y := by
      obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp (fu (ringV a l i))
      have := lim i c ⟨blank i,fun z ad e => pu _ _ c ad hc (et z c e)⟩
      grind
    have a1 := pair i ni
    have a2 := pair j nj
    have nx := pu _ _ x edge
    have ny := pu _ _ y edge
    grind
  obtain ⟨u0,e0,f0,p0⟩ := completion wt pt
  have e12 := ((attach a l 1).2.2.2.1 2).2.mpr (by decide)
  have e34 := ((attach a l 3).2.2.2.1 4).2.mpr (by decide)
  have xy := (both u0 e0 p0 f0 1 2 (by decide) (by decide) e12).2
  let m := if q = v then 3 else 4
  let cols : Fin 7 → Fin k := fun j =>
    if j.val = 1 then x else if j.val = 2 then y else if j.val = 3 then v else q
  have sz : m = 3 ∨ m = 4 := by unfold m;split <;> simp
  have v1 := h.vx
  have v2 := h.vy
  have q1 := h.qx
  have q2 := h.qy
  suffices Nonempty (Trap t m) from this.elim fun T => Trap.wins pt sz T wt
  refine ⟨⟨ringV a l,cols,fun i j => ((attach a l i).2.2.2.1 j).1,?_,
    fun i j => ((attach a l i).2.2.2.1 j).2,blank,by omega,?_,?_⟩⟩
  · intro i j ni nj le lj eq
    have small : m = 4 → q ≠ v := by unfold m;split <;> grind
    unfold cols at eq
    grind
  · intro u et pu fu i j hj z aa out e
    have eu := trans ext et
    have mem : cols j = x ∨ cols j = y ∨ cols j = v ∨ cols j = q := by unfold cols;grind
    have avoid (i k' : Fin 6) (ni : i ≠ 0) (nj : k' ≠ 0)
        (edge : adj (ringV a l i) (ringV a l k'))
        (ad1 : adj (ringV a l i) z) (ad2 : adj (ringV a l k') z) :
        cols j ≠ x ∧ cols j ≠ y := by
      have r := (both u et pu fu i k' ni nj edge).1
      have a1 : u (ringV a l i) ≠ some (cols j) := fun e1 => pu _ _ _ ad1 e1 e
      have a2 : u (ringV a l k') ≠ some (cols j) := fun e2 => pu _ _ _ ad2 e2 e
      grind
    rcases (attach a l i).2.2.2.2 z aa with g|g|g|g|⟨d,g⟩
    · have no := avoid 1 2 (by decide) (by decide) e12
        (by rw [symmetric,ctl_adj _ _ (by omega),g,(leaf_kind a l 1).1];decide)
        (by rw [symmetric,ctl_adj _ _ (by omega),g,(leaf_kind a l 2).1];decide)
      exact (h.keep _ eu pu (cols j) (by grind)).1 ⟨_,g,e⟩
    · have no := avoid 1 2 (by decide) (by decide) e12
        (by rw [symmetric,ctl_adj _ _ (by omega),g,(leaf_kind a l 1).1];decide)
        (by rw [symmetric,ctl_adj _ _ (by omega),g,(leaf_kind a l 2).1];decide)
      exact (h.keep _ eu pu (cols j) (by grind)).2 ⟨_,g,e⟩
    · subst z
      have ne := h.ban.2
      have := et _ _ rp
      grind
    · obtain ⟨ne,edges⟩ := (attach a l i).2.1 z g aa
      have lt := hj.2.resolve_right (fun r => ne r.1)
      have nz := hj.1
      have alt : cols j = x ∨ cols j = y := by unfold cols;grind
      rcases edges with ⟨a,b⟩|⟨a,b⟩
      · have := avoid 1 2 (by decide) (by decide) e12 a b;grind
      · have := avoid 3 4 (by decide) (by decide) e34 a b;grind
    · exact out d g
  · intro i d ld
    rcases lim i d ld with g|g|⟨rfl,g|g⟩
    · exact ⟨1,⟨by decide,.inl (by decide)⟩,by simpa [cols] using g.symm⟩
    · exact ⟨2,⟨by decide,.inl (by decide)⟩,by simpa [cols] using g.symm⟩
    · exact ⟨3,⟨by decide,.inr ⟨rfl,by change 3 ≤ m;omega⟩⟩,by simpa [cols] using g.symm⟩
    · by_cases eq : q = v
      · exact ⟨3,⟨by decide,.inr ⟨rfl,by change 3 ≤ m;omega⟩⟩,by simpa [cols,eq] using g.symm⟩
      · exact ⟨4,⟨by decide,.inr ⟨rfl,by change 4 ≤ m;simp [m,eq]⟩⟩,by simpa [cols] using g.symm⟩
theorem Plan.instant (h : Plan s p q v x y) (sp : Proper s) : Instant s p q v x y :=
  ⟨h.vx,h.vy,h.qx,h.qy,h.ban _ (selfExt s) sp,h.keep,h.cover⟩

def After (s : Board k) (v : Fin k) := ∀ z t, kind z ≠ 1 →
  Move (put s z v) t → Ext s t → Proper t → ∃ p x y, Instant t p v v x y

theorem Plan.after (h : Plan s p v v x y) : After s v :=
  fun _ _ _ _ e pt => ⟨p,x,y,(h.ext e).instant pt⟩

theorem finalLeaf (h : Plan s p q v x y) (sp : Proper s) (a : Group) (l : Leaf)
    (r : Cut s a l v) (b : Cut s a l q)
    (und : hit s (piece a l) ≠ true) : ¬ Wins true s :=
  nowLeaf (h.instant sp) sp a l r b und
end Zhu
