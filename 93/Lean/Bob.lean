import Lean.Reserve
import Lean.Dead
import Lean.Bob3
import Lean.Bob4
import Lean.Bob5
import Lean.Bob7
namespace Zhu.Control
variable {k : Nat} {s t : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

theorem ending (sim : Sim s z) (g : blocked z || exitOK z) : ¬Wins true s := by
  obtain ⟨_,_,o⟩ := sim
  rcases Bool.or_eq_true_iff.mp g with h|h
  · exact noRoom o h _
  simp only [exitOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨lt,g⟩ := h
  rcases g with ((a|⟨a,b⟩)|⟨a,b⟩)|a
  · exact oneCore o lt a
  · rw [o.d] at a
    obtain ⟨x,j,e⟩ := (room_pos _ _).mp a
    exact lastDB o lt (.inl j) e (by simpa [j] using b)
  · rw [o.h] at a
    obtain ⟨x,j,e⟩ := (room_pos _ _).mp a
    exact lastDB o lt (.inr j) e (by simpa [j] using b)
  · exact useTree o lt a

theorem lifting (fr : Forces z) (sim : Sim s z) : ¬Wins true s := by
  induction fr generalizing s with
  | immediate g => exact ending sim g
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
        exact ft _ (untouched fr (root_ok a).1)
      | alice mv r =>
        obtain ⟨q,hq,u⟩ := alice_move ot mv
        exact ih q hq u r

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem init (k) (nd : (List.finRange k).Nodup) : Sim (k:=k) (fun _ => none) (start k) := by
  refine ⟨fun _ => 0,List.finRange k,⟨⟨?_,?_,?_,?_⟩,nd,range_mem,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simp [occurs,has]
  · simp [has]
  · simp
  · simp [occurs]
  · simp [start,List.map_const']
  · simp only [start,room,Option.isNone_none,Bool.and_true]; native_decide
  · simp only [start,room,Option.isNone_none,Bool.and_true]; native_decide
  · simp only [start,room,Option.isNone_none,Bool.and_true]; native_decide
  · simp only [start,room,Option.isNone_none,Bool.and_true]; native_decide
  · simp [Space,used,busy,total,hit,start]
  · simp [busy,total,start]
  · simp [has]
  · simp [Proper]

theorem negative (k) (nd : (List.finRange k).Nodup)
    (book : ∀ u ∈ replies (start k), Forces u) : ¬Alice k := by
  intro w
  cases w with
  | finish f => exact f 0 rfl
  | alice m wt =>
    obtain ⟨z,h,u⟩ := alice_move (init k nd) m
    exact lifting (book _ h) u wt

theorem losses : (∀ k, k < 6 → ¬Alice k) ∧ ¬Alice 7 := by
  refine ⟨?_,negative 7 (by decide) control7⟩
  intro k h
  have : k < 3 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with a|rfl|rfl|rfl
  · exact small _ a
  · exact negative 3 (by decide) control3
  · exact negative 4 (by decide) control4
  · exact negative 5 (by decide) control5
#print axioms losses
end Zhu.Control
