import Barrier.Examples
namespace Zhu
variable {g : Layout} {k : Nat}
-- With a nonfull board, zero legal moves are a loss for Alice on either turn.
-- The universal case includes a vacuous reply when Alice has no move.
inductive BobWins : Bool → Board g k → Prop
  | defend {s} : ¬ Full s → (∀ t, Move s t → BobWins true t) → BobWins false s
  | attack {s t} : Move s t → BobWins false t → BobWins true s
  | stuck {s} : ¬ Full s → (∀ t, ¬ Move s t) → BobWins true s

theorem determinacy (b : Bool) (s : Board g k) (h : ¬Wins b s) : BobWins b s := by
  suffices aux : ∀ (n : Nat) (l : List (V g)), l.length ≤ n →
      ∀ (b : Bool) (s : Board g k), (∀ x, s x = none → x ∈ l) → ¬ Wins b s → BobWins b s from
    aux _ (Examples.vs g) (Nat.le_refl _) b s (fun x _ => Examples.complete g x) h
  intro n
  induction n with
  | zero =>
    intro l len b s cover h
    apply False.elim;apply h;apply Wins.finish
    intro x e
    have := List.length_pos_of_mem (cover x e);omega
  | succ n ih =>
    intro l len b s cover h
    have nf : ¬ Full s := fun a => h (.finish a)
    have next (t) (m : Move s t) (d) (z : ¬Wins d t) : BobWins d t := by
      obtain ⟨x,c,lg,rfl⟩ := m
      refine ih (l.erase x) ?_ d _ ?_ z
      · rw [List.length_erase_of_mem (cover x lg.1)];omega
      · intro y e
        have ne : y ≠ x := by intro r;subst y;simp [put] at e
        rw [List.mem_erase_of_ne ne]
        exact cover y (by simpa [put,Ne.symm ne] using e)
    cases b
    · exact .defend nf fun t m => next t m true (fun q => h (.alice m q))
    · by_cases hm : ∃ t, Move s t
      · have ex : ∃ t, Move s t ∧ ¬Wins false t := by
          apply Classical.byContradiction;intro no
          exact h (.bob hm fun t m => Classical.byContradiction fun u => no ⟨t,m,u⟩)
        obtain ⟨t,m,z⟩ := ex
        exact .attack m (next _ m false z)
      exact .stuck nf (fun t m => hm ⟨t,m⟩)

theorem exclusive {b} {s : Board g k} (u : BobWins b s) : ¬Wins b s := by
  induction u with
  | defend nf _ ih =>
    intro w;cases w with
    | finish a => exact nf a
    | alice m k => exact ih _ m k
  | attack m _ ih =>
    intro w;cases w with
    | finish a => obtain ⟨x,_,p,_⟩ := m; exact a x p.1
    | bob _ f => exact ih (f _ m)
  | stuck nf no =>
    intro w;cases w with
    | finish a => exact nf a
    | bob e _ => obtain ⟨t,m⟩ := e;exact no t m

theorem bobFive (g : Layout) : BobWins (g:=g) (k:=5) false (fun _ => none) :=
  determinacy _ _ (Control.obstruction g)
#print axioms bobFive
end Zhu
