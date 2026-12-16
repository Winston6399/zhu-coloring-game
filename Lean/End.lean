import Lean.Descent
namespace Zhu
variable {k : Nat} {s : Board k} {p q v x y : Fin k}

theorem finalLeaf (h : Plan s p q v x y) (sp : Proper s) (a : Fin 7) (l : Fin 4)
    (r : s (root a) = some p) (b : s (branch a ⟨l.val/2,by omega⟩) = some q)
    (und : hit s (inL a l) ≠ true) : ¬ Wins true s := by
  intro w
  let sat := satV a l
  have leg : Legal s sat v := by
    refine ⟨untouched und (leaf_kind a l 0).2.2.2,?_⟩
    intro j e g
    rcases sat_adj a l j e with u|u|u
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
  have sv : t (satV a l) = some v := by simp [t,put,sat]
  let m := if x = y then 2 else 3
  let cols : Fin 7 → Fin k := fun j => if j.val = m then v else if j.val = 1 then x else y
  have sz : m = 2 ∨ m = 3 := by unfold m;split <;> simp
  have v1 := h.vx
  have v2 := h.vy
  suffices Nonempty (Trap t m) from this.elim fun T => Trap.wins (proper_move sp mv) sz T wt
  refine ⟨⟨ringV a l,cols,fun i j => ((attach a l i).2.2.2.1 j).1,?_,
    fun i j => ((attach a l i).2.2.2.1 j).2,?_,?_,?_⟩⟩
  · intro i j ni nj le lj eq
    unfold cols at eq
    unfold m at eq le lj
    split at eq <;> split at eq <;> grind
  · intro i
    have ne : sat ≠ ringV a l i := by
      have g := leaf_kind a l i
      unfold sat;grind
    simp [t,put,ne,untouched und (leaf_kind a l i).2.2.1]
  · intro u et pu i j hj z aa out e
    have eu := trans ext et
    have mem : cols j = x ∨ cols j = y ∨ cols j = v := by unfold cols;split <;> grind
    rcases (attach a l i).2.2.2.2 z aa with g|g|g|g|g|⟨d,g⟩
    · exact (h.keep _ eu pu _ mem).1 ⟨_,g,e⟩
    · exact (h.keep _ eu pu _ mem).2 ⟨_,g,e⟩
    · subst z
      have ne := (h.ban _ eu pu p (.inl rfl)).2
      have := eu _ _ r
      grind
    · subst z
      have ne := (h.ban _ eu pu q (.inr rfl)).2
      have := eu _ _ b
      grind
    · subst z
      have ne := (attach a l i).2.2.1.mp aa
      have lt : j.val < m := hj.2.resolve_right (fun t => ne t.1)
      have := et _ _ sv
      simp [cols,Nat.ne_of_lt lt] at e
      split at e <;> grind
    · exact out d g
  · intro i d ld
    have ct := (leaf_kind a l i).1
    have no (n) (u : n = 4 ∨ n = 8) : ¬occurs s n d := by
      rintro ⟨z,j,e⟩
      apply ld.2 z _ (ext _ _ e)
      rw [symmetric,ctl_adj z _ (by omega),ct,j]
      rcases u with rfl|rfl <;> decide
    rcases h.cover d with g|g|g|g|g|g|g
    · exact False.elim (no 4 (.inl rfl) g)
    · exact False.elim (no 8 (.inr rfl) g)
    · subst d
      have hi : i = 0 := Classical.byContradiction fun ne =>
        ld.2 _ ((attach a l i).2.2.1.mpr ne) sv
      exact ⟨⟨m,by omega⟩,⟨show (⟨m,by omega⟩ : Fin 7) ≠ 0 from fun e => by have := congrArg Fin.val e; simp at this; omega,Or.inr ⟨hi,rfl⟩⟩,by simp [cols]⟩
    · exact ⟨1,⟨by decide,.inl (by omega)⟩,by simp [cols,show 1 ≠ m by omega,g]⟩
    · by_cases eq : x = y
      · exact ⟨1,⟨by decide,.inl (by omega)⟩,by simp [cols,show 1 ≠ m by omega,g,eq]⟩
      · exact ⟨2,⟨by decide,.inl (by simp [m,eq])⟩,by simp [cols,m,eq,g]⟩
    · subst d; exact False.elim (ld.2 _ (attach a l i).1 (ext _ _ r))
    · subst d; exact False.elim (ld.2 _ (attach a l i).2.1 (ext _ _ b))
end Zhu
