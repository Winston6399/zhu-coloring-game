import Std

namespace Zhu.Cycle
-- 0 is blank. 1,2 are the permanent colours, 3 and 4 are extra colours at position zero.
abbrev Ring := Fin 6 → Fin 7
def tuple (a b c d e f : Fin 7) : Ring := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f
def next (i : Fin 6) : Fin 6 := i+1
def prev (i : Fin 6) : Fin 6 := i+5
def free (r : Ring) (i : Fin 6) (c : Fin 7) : Bool :=
  r i == 0 && c != 0 && r (next i) != c && r (prev i) != c

def put (r : Ring) (i : Fin 6) (c : Fin 7) : Ring := fun j => if j == i then c else r j
def empty : Ring := fun _ => 0
def legal (m : Nat) (r : Ring) (i : Fin 6) (c : Fin 7) : Bool :=
  free r i c && (c.val < 3 || (i == 0 && c.val ≤ m))
def moves (m : Nat) (r : Ring) : List Ring :=
  (List.finRange 6).flatMap fun i =>
    ((List.finRange 7).filter (legal m r i)).map (put r i)
def blocked (m : Nat) (r : Ring) : Bool :=
  (List.finRange 6).any fun i => r i == 0 &&
    !((List.finRange 7).any (legal m r i))

-- Alice may spend any turn off the cycle. Bob only plays on the cycle.
inductive Forced (m : Nat) : Bool → Ring → Prop
  | block {b r} : blocked m r → Forced m b r
  | attack {r q} : q ∈ moves m r → Forced m false q → Forced m true r
  | defend {r} : Forced m true r →
      (∀ q ∈ moves m r, Forced m true q) → Forced m false r

def win (m : Nat) : Nat → Bool → Ring → Bool
  | 0, _, r => blocked m r
  | n+1, b, r => blocked m r ||
      if b then (moves m r).any (win m n false)
      else win m n true r && (moves m r).all (win m n true)

theorem check (m n : Nat) (b : Bool) (r : Ring) (h : win m n b r = true) :
    Forced m b r := by
  induction n generalizing r b with
  | zero => exact .block h
  | succ n ih =>
    rw [win,Bool.or_eq_true] at h
    rcases h with h|h
    · exact .block h
    cases b
    · simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, List.all_eq_true] at h
      exact .defend (ih _ _ h.1) fun q hq => ih _ _ (h.2 q hq)
    · simp only [if_true,List.any_eq_true] at h
      obtain ⟨q,hq,hw⟩ := h
      exact .attack hq (ih _ _ hw)


theorem three : Forced 3 false empty := check 3 6 false empty (by native_decide)
theorem path : Forced 3 false (put empty 0 3) := check 3 4 false _ (by native_decide)
end Zhu.Cycle
