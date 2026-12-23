import Std

/- Counting bound for the two specified families of modules.
   true = all triples and pairs on individual units
   false = all pairs on groups with two units -/
namespace Blocks
abbrev ModuleSpec := Bool × Nat

def pairs (a : Nat) := a * (a-1) / 2
def triples (a : Nat) := a * (a-1) * (a-2) / 6
def price (b : ModuleSpec) :=
  (if b.1 then 7 * b.2 else 15 * b.2) + pairs b.2 + (if b.1 then triples b.2 else 0)
def resistance (b : ModuleSpec) := b.2 - (if b.1 then 2 else 1)

def floorCost (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 25
  | 2 => 38
  | 3 => 55
  | 4 => 76
  | 5 => 93
  | 6 => 110
  | _ => 131

theorem cap (n : Nat) : floorCost n = floorCost (min n 7) := by
  by_cases h : n ≤ 7
  · rw [Nat.min_eq_left h]
  rw [Nat.min_eq_right (by omega)]
  unfold floorCost
  split <;> first | omega | rfl

theorem step (n : Nat) (b : ModuleSpec) :
    floorCost (resistance b + n) ≤ price b + floorCost n := by
  have test : ∀ u : Fin 8, ∀ a : Fin 19, ∀ r : Bool,
      floorCost (resistance (r,a.val) + u.val) ≤ price (r,a.val) + floorCost u.val := by native_decide
  obtain ⟨r,a⟩ := b
  by_cases h : a < 19
  · have e := test ⟨min n 7,by omega⟩ ⟨a,h⟩ r
    change floorCost (resistance (r,a) + min n 7) ≤ price (r,a) + floorCost (min n 7) at e
    rw [cap (resistance (r,a) + min n 7)] at e
    rw [cap (resistance (r,a) + n),cap n]
    rw [show min (resistance (r,a) + n) 7 = min (resistance (r,a) + min n 7) 7 by omega]
    exact e
  have g : 131 ≤ price (r,a) := by
    cases r <;> simp [price] <;> omega
  have bound : ∀ i : Fin 8, floorCost i.val ≤ 131 := by decide
  rw [cap]
  exact Nat.le_trans (bound ⟨_,by omega⟩) (by omega)

def cost (l : List ModuleSpec) := (l.map price).sum
def hits (l : List ModuleSpec) := (l.map resistance).sum
theorem bound (l : List ModuleSpec) : floorCost (hits l) ≤ cost l := by
  induction l with
  | nil => decide
  | cons b l ih =>
    change floorCost (resistance b + hits l) ≤ price b + cost l
    exact Nat.le_trans (step _ _) (Nat.add_le_add_left ih _)

def order (l : List ModuleSpec) (extra : Nat) := 9 + cost l + extra
theorem minOdd (l : List ModuleSpec) (extra) (h : 7 ≤ hits l)
    (parity : order l extra % 2 = 1) : 141 ≤ order l extra := by
  have a := bound l
  rw [cap, Nat.min_eq_right h] at a
  change 131 ≤ cost l at a
  unfold order at *
  omega

def design : List ModuleSpec := [(true,6),(true,5)]
theorem sharp : (hits design = 7 ∧ order design 0 = 141) ∧
    ∀ l e, 7 ≤ hits l → order l e % 2 = 1 → 141 ≤ order l e :=
  ⟨by decide,minOdd⟩

#print axioms sharp
end Blocks
