import Wide.Dead
namespace Wide.Control
variable [G : Layout]
variable {k : Nat} {s t : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

theorem ending (forest : Forest) (sim : Sim s z) (g : blocked z || exitOK z) : ¬Wins true s := by
  obtain ⟨_,_,o⟩ := sim
  rcases Bool.or_eq_true_iff.mp g with h|h
  · exact noRoom o h _
  simp only [exitOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨lt,g⟩ := h
  rcases g with a|a
  · exact oneCore o lt a
  · exact useTree forest o lt a

theorem lifting (forest : Forest) (fr : Forces z) (sim : Sim s z) : ¬Wins true s := by
  induction fr generalizing s with
  | immediate g => exact ending forest sim g
  | kill leg bl =>
    obtain ⟨t,m,_,_,o⟩ := bob_move sim leg
    intro w
    cases w with
    | finish h => obtain ⟨_,_,a,_⟩ := m;exact h _ a.1
    | bob _ rep => exact noRoom o bl _ (rep t m)
  | step leg lt _ ih =>
    obtain ⟨t,m,ot⟩ := bob_move sim leg
    intro w
    cases w with
    | finish h => obtain ⟨_,_,a,_⟩ := m;exact h _ a.1
    | bob _ rep =>
      cases rep t m with
      | finish ft =>
        obtain ⟨_,_,o⟩ := ot
        obtain ⟨a,fr⟩ := freshT o.space lt
        exact ft _ (untouched fr (G.subset _ _ _ (leaf_kind a 0 0).2.2.1))
      | alice mv r =>
        obtain ⟨q,hq,u⟩ := alice_move ot mv
        exact ih q hq u r

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem init (k) (nd : (List.finRange k).Nodup) : Sim (k:=k) (fun _ => none) (start k) := by
  refine ⟨fun _ => 0,List.finRange k,⟨⟨?_,?_,?_⟩,nd,range_mem,?_,?_,?_,?_⟩⟩
  · simp [occurs,has]
  · simp [has]
  · simp [occurs]
  · simp [start,List.map_const']
  · simp only [start,room,Option.isNone_none,Bool.and_true,vertices];exact G.hb.symm
  · simp [Space,used,touched,hit,start]
  · simp [Proper]

theorem negative (forest : Forest) (k) (nd : (List.finRange k).Nodup)
    (book : ∀ u ∈ replies (start k), Forces u) : ¬Alice k := by
  intro w
  cases w with
  | finish f => exact f (satV 0 0) rfl
  | alice m wt =>
    obtain ⟨z,h,u⟩ := alice_move (init k nd) m
    exact lifting forest (book _ h) u wt

end Wide.Control
namespace Wide
variable [G : Layout]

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

def Bob (k : Nat) := @BobWins G k false (fun _ => none)

theorem obstruction (forest : Forest) : Bob 5 :=
  determinacy (Control.negative forest 5 (by decide) Control.control5)
#print axioms obstruction
end Wide
