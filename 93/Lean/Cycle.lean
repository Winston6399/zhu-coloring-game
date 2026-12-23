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
def sound (r : Ring) : Bool := (List.finRange 6).all fun i =>
  r i == 0 || r (next i) != r i

def parity (i : Fin 6) : Fin 7 := if i.val % 2 == 0 then 1 else 2

-- The choice for a blank is unaffected by all exterior moves preserving colours 1,2.
theorem antipodes (r : Ring) (h : sound r = true) (i : Fin 6)
    (h1 : r i = 1) (h2 : r (i+3) = 2) (j : Fin 6) (hj : r j = 0) :
    free r j (parity (j-i)) = true := by
  have hh : ∀ a b c d e f : Fin 7, let s : Ring := tuple a b c d e f
        ∀ x : Fin 6, s x = 1 → s (x+3) = 2 → sound s = true →
        ∀ y : Fin 6, s y = 0 → free s y (parity (y-x)) = true := by native_decide
  have eq : r = (tuple (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) : Ring) := by
    funext x
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
    rcases this with e|e|e|e|e|e <;> rw [e] <;> rfl
  specialize hh (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)
  dsimp only at hh
  rw [← eq] at hh
  exact hh i h1 h2 h j hj

theorem third (x y a b c : Fin 7) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (a ≠ x ∧ a ≠ y) ∨ (b ≠ x ∧ b ≠ y) ∨ (c ≠ x ∧ c ≠ y) := by grind

def empty : Ring := fun _ => 0
def legal (m : Nat) (r : Ring) (i : Fin 6) (c : Fin 7) : Bool :=
  free r i c && (c.val < 3 || (i == 0 && c.val ≤ m))
def moves (m : Nat) (r : Ring) : List Ring :=
  (List.finRange 6).flatMap fun i =>
    ((List.finRange 7).filter (legal m r i)).map (put r i)
def attacks (m : Nat) (r : Ring) : List Ring :=
  (List.finRange 6).flatMap fun i =>
    ((List.finRange 7).filter (fun x => legal m r i x && x.val ≤ 3)).map (put r i)
def blocked (m : Nat) (r : Ring) : Bool :=
  (List.finRange 6).any fun i => r i == 0 &&
    !((List.finRange 7).any (legal m r i))

-- Alice may spend any turn off the cycle. Bob only plays on the cycle.
inductive Forced (m : Nat) : Bool → Ring → Prop
  | block {b r} : blocked m r → Forced m b r
  | attack {r q} : q ∈ attacks m r → Forced m false q → Forced m true r
  | defend {r} : Forced m true r →
      (∀ q ∈ moves m r, Forced m true q) → Forced m false r

def win (m : Nat) : Nat → Bool → Ring → Bool
  | 0, _, r => blocked m r
  | n+1, b, r => blocked m r ||
      if b then (attacks m r).any (win m n false)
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

theorem four : Forced 4 false empty := check 4 6 false empty (by native_decide)
theorem three : Forced 3 false empty := check 3 6 false empty (by native_decide)
end Zhu.Cycle
