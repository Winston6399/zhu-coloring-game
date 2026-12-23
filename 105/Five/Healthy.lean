import Five.Row
import Five.Guard
set_option maxRecDepth 6000
namespace Zhu.Small
open Zhu.Cycle
variable {s t : Board5} {c p : C} {x : V} {a : Group} {l : Leaf} {i : Fin 6}

def Healthy (s : Board5) (p : C) := ∀ a l, Stable s a l ∨ Quiet s p a l
theorem otherRow (s : Board5) (p c : C) {x a l}
    (away : ∀ i, x ≠ ringV a l i) : row (Zhu.put s x c) p a l = row s p a l := by
  funext i;simp [row,Zhu.put,away i]
theorem otherHealthy (g : Healthy s p) (leg : Legal s x c)
    (away : ∀ i, x ≠ ringV a l i) :
    Stable (Zhu.put s x c) a l ∨ Quiet (Zhu.put s x c) p a l := by
  rcases g a l with h|h
  · exact .inl (stable_ext h (extends_move ⟨_,_,leg,rfl⟩))
  right;unfold Quiet;rw [otherRow _ _ _ away];exact h
theorem outsideHealthy (g : Healthy s p) (leg : Legal s x c) (n : kind x ≠ 32) :
    Healthy (Zhu.put s x c) p := by
  intro a l
  exact otherHealthy g leg fun i eq => n (eq.symm ▸ (leaf_kind a l i).1)
theorem localHealthy (g : Healthy s p) (leg : Legal s (ringV a l i) c)
    (loc : Stable (Zhu.put s (ringV a l i) c) a l ∨ Quiet (Zhu.put s (ringV a l i) c) p a l) :
    Healthy (Zhu.put s (ringV a l i) c) p := by
  intro b k
  by_cases eq : ∃ j, ringV a l i = ringV b k j
  · obtain ⟨j,e⟩ := eq
    obtain ⟨rfl,rfl,_⟩ := uniqueRing _ _ _ _ _ _ e
    exact loc
  exact otherHealthy g leg fun j h => eq ⟨j,h⟩
theorem quietPlay (u : Duo s p) (q : Quiet s p a l) (blank : s (ringV a l i) = none) :
    Legal s (ringV a l i) 0 := by
  apply rim (protectedU u.ok u.zero) blank
  intro j _ e
  have h := q j
  rw [someRow e] at h
  simp [tone] at h

def PlayAt (s : Board5) (p : C) (a : Group) (l : Leaf) :=
  ∃ i c, Legal s (ringV a l i) c ∧ Held s c ∧
    (Stable (Zhu.put s (ringV a l i) c) a l ∨ Quiet (Zhu.put s (ringV a l i) c) p a l)
theorem holdB (u : Duo s p) {b} (h : prim b) : Held s (back p b) := by
  obtain ⟨x,j,e⟩ := u.seen h
  exact ⟨_,by omega,e⟩

theorem normalPlay (u : Duo s p) (h : normal (row s p a l)) : PlayAt s p a l := by
  obtain ⟨i,b,g,ok⟩ := h
  have lg := playB u g
  let t := Zhu.put s (ringV a l i) (back p b)
  have m : Move s t := ⟨_,_,lg,rfl⟩
  have ut := u.ext (extends_move m) (proper_move u.ok m)
  refine ⟨_,_,lg,holdB u g.2.1,.inl ?_⟩
  intro w e pt j blank
  apply playableGood ut e pt _ blank
  unfold t
  rw [rowPut,toneBack p u.ne b g.2.1]
  exact ok j

theorem waitExists (s : Board5) (odd : blanks s % 2 = 1) (p : C) :
    (∃ x, s x = none ∧ kind x ≠ 32) ∨ ∃ a l, zeros (row s p a l) % 2 = 1 := by
  let ls := (List.finRange 9).flatMap fun a => (List.finRange 1).map fun l => (a,l)
  let cells := fun w : Group × Leaf => (List.finRange 6).map (ringV w.1 w.2)
  have parts : vertices.Perm ((vertices.filter (fun x => kind x != 32)) ++ ls.flatMap cells) :=
    List.isPerm_iff.mp (by native_decide)
  apply Classical.byContradiction
  intro bad
  let f := fun x => (s x).isNone
  have nz : (vertices.filter (fun x => kind x != 32)).countP f = 0 := by
    apply List.countP_eq_zero.mpr
    intro x m e
    exact bad (.inl ⟨x,Option.isNone_iff_eq_none.mp e,bne_iff_ne.mp (List.mem_filter.mp m).2⟩)
  have even (us : List (Group × Leaf)) : (us.flatMap cells).countP f % 2 = 0 := by
    induction us with
    | nil => rfl
    | cons w us ih =>
      rw [List.flatMap_cons,List.countP_append]
      have eq : (cells w).countP f = zeros (row s p w.1 w.2) := by
        unfold cells zeros
        rw [List.countP_map]
        apply List.countP_congr
        intro i _
        simp only [Function.comp_apply,f,Option.isNone_iff_eq_none,beq_iff_eq,zeroRow]
      have no : zeros (row s p w.1 w.2) % 2 ≠ 1 := fun h => bad (.inr ⟨_,_,h⟩)
      omega
  change vertices.countP f % 2 = 1 at odd
  rw [parts.countP_eq f,List.countP_append,nz,Nat.zero_add,even] at odd
  exact Nat.zero_ne_one odd
end Zhu.Small
