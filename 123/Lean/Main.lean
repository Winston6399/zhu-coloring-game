import Lean.Alice
import Lean.Bob
namespace Zhu

-- Natural stopping rule for Bob, independent of the negated Alice predicate.
variable {k : Nat}
def Blocked (s : Board k) := ∃ x, s x = none ∧ ∀ c, ¬Legal s x c
inductive BobWins : Bool → Board k → Prop
  | blocked {s b} : Blocked s → BobWins b s
  | bob {s t} : ¬Blocked s → Move s t → BobWins false t → BobWins true s
  | alice {s} : ¬Blocked s → (∃ t, Move s t) →
      (∀ t, Move s t → BobWins true t) → BobWins false s

theorem determinacy {s : Board k} {b} (w : ¬Wins b s) : BobWins b s := by
  suffices ∀ n (s : Board k), blanks s < n → ∀ b, ¬Wins b s → BobWins b s from
    this _ _ (Nat.lt_succ_self _) _ w
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro u le d g
    by_cases z : Blocked u
    · exact .blocked z
    have nonfull : ¬Full u := fun h => g (.finish h)
    obtain ⟨x,e⟩ := Classical.not_forall.mp nonfull
    have mv : ∃ t, Move u t := by
      apply Classical.byContradiction
      intro no
      exact z ⟨x,Classical.byContradiction e,fun c a => no ⟨_,_,_,a,rfl⟩⟩
    have step (t) (m : Move u t) : blanks t < n := by
      obtain ⟨i,c,l,rfl⟩ := m
      have := blanks_update u i c l.1;omega
    cases d
    · exact .alice z mv (fun t m => ih _ (step t m) _ (fun w => g (.alice m w)))
    · have choice : ∃ t, Move u t ∧ ¬Wins false t := by
        apply Classical.byContradiction
        intro bad
        exact g (.bob mv fun t m => Classical.byContradiction fun h => bad ⟨t,m,h⟩)
      obtain ⟨t,m,a⟩ := choice
      exact .bob z m (ih _ (step t m) _ a)

def Bob (k : Nat) := @BobWins k false (fun _ => none)

theorem reversal : Target := ⟨Six.six,Control.losses⟩

theorem witness :
    (∀ x y, adj x y = adj y x) ∧ (∀ x, adj x x = false) ∧
    (∀ x, Path x 0) ∧ (edges = fileEdges ∧ edges.length = 1048) ∧
    (∃ f, proper 3 f) ∧ (∀ k, k < 3 → ∀ f, ¬proper k f) ∧
    Alice 6 ∧ (∀ k, k < 6 → Bob k) ∧ Bob 7 :=
  ⟨symmetric,loopless,connected,edge_check,⟨col,upper⟩,lower,reversal.1,
    fun k h => determinacy (reversal.2.1 k h),determinacy reversal.2.2⟩

#print axioms reversal
#print axioms witness
end Zhu
