import Std
namespace Zhu
abbrev Core := Fin 68
abbrev Group := Fin 8
abbrev Hy := Fin 3
abbrev Foot := Fin 8
def bit (j : Hy) := 64 * 2^j.val
def covers (p : Foot) (j : Hy) := p.val.testBit j.val
def span (i j : Hy) : Nat := if i ≠ j ∧ (i = 0 ∨ j = 0) then 6 else 4
def spread (f : Group → Foot) : Prop :=
  ∀ i j : Hy, span i j ≤
    ((List.finRange 8).filter fun a => covers (f a) i || covers (f a) j).length
instance (f : Group → Foot) : Decidable (spread f) := by unfold spread; infer_instance

-- Each auxiliary satellite can be charged to at most one unit. Charges
-- do not add graph edges. Stock is needed only in the second certificate.
def same (a b : Group) := a ≠ b ∧ (a.val < 4 ↔ b.val < 4)
instance (a b) : Decidable (same a b) := by unfold same;infer_instance
structure Data where
  n : Nat
  foot : Group → Foot
  armed : Bool
  links : Fin n → Nat
  path : Fin n → Group → Fin 4
  other : Fin n → Fin n → Bool
  charge : Fin n → Option Group
def alone (d : Data) (i : Fin d.n) :=
  ∀ j, d.other i j = false ∧ d.other j i = false
instance (d i) : Decidable (alone d i) := by unfold alone;infer_instance
def sSlot (d : Data) (a j : Group) (i : Fin d.n) : Prop :=
  d.charge i = some j ∧ d.links i = 3 ∧ alone d i ∧
    ∀ b, d.path i b = if b = a ∨ b = j then 0 else 1
def tSlot (d : Data) (a b : Group) (i : Fin d.n) : Prop :=
  (d.charge i = some a ∨ d.charge i = some b) ∧ d.links i = 5 ∧ alone d i ∧
    ∀ j, d.path i j = if j = a ∨ j = b then 2 else 0
instance (d a j i) : Decidable (sSlot d a j i) := by unfold sSlot;infer_instance
instance (d a b i) : Decidable (tSlot d a b i) := by unfold tSlot;infer_instance
def indices (d : Data) (a : Group) :=
  (List.finRange 8).filter fun j => decide (∃ i, sSlot d a j i)
def accepted (d : Data) :=
  spread d.foot ∧ (∀ a, d.foot a = 7 → d.armed = true ∧ 4 ≤ (indices d a).length) ∧
    (d.armed = true → ∀ a b, same a b → ∃ i, tSlot d a b i)
instance (d) : Decidable (accepted d) := by unfold accepted;infer_instance
structure Layout extends Data where
  checked : accepted toData
theorem Layout.wide (g : Layout) : spread g.foot := g.checked.1

inductive V (g : Layout)
  | core (x : Core)
  | out (x : Fin g.n)
  deriving DecidableEq
variable {g : Layout}
def gp (x : Core) : Group := ⟨(x.val-12)/7,by omega⟩
def pos (x : Core) := (x.val-12)%7
def mid (j : Hy) : Core := ⟨9+j.val,by omega⟩
def base (a : Group) : Core := ⟨12+7*a.val,by omega⟩
def pt (a : Group) (i : Fin 6) : Core := ⟨13+7*a.val+i.val,by omega⟩
def role (x : Core) : Nat :=
  if x.val < 4 then 1 else if x.val == 4 then 2 else if x.val == 5 then 4 else
  if x.val < 8 then 8 else if x.val == 8 then 16 else
  if x.val < 12 then 64 * 2^(x.val-9) else if pos x == 0 then 4096 else 32
def kind : V g → Nat
  | .core x => role x
  | .out _ => 0
def tag (y : V g) := if kind y == 4096 then 0 else kind y
def has (x m : Nat) : Bool := x &&& m != 0
def avoid (r : Nat) : Nat :=
  match r with
  | 1 => 4568
  | 2 | 4 => 464
  | 8 => 33
  | 16 => 39
  | 32 => 24
  | 64 | 128 | 256 => 7
  | _ => 0
def half (p : Foot) (x y : Core) : Bool :=
  if x.val < 9 then has (role y) (avoid (role x))
  else if role y != 32 then false
  else if x.val < 12 then pos y > 1 && p.val.testBit (x.val-9)
  else gp x == gp y && (pos x == 0 || pos y == pos x + 1 || (pos x == 1 && pos y == 6))
def edge (p : Foot) (x y : Core) :=
  (x < y && half p x y) || (y < x && half p y x)
def pass (w : Fin 4) (i : Nat) : Bool :=
  i > 1 && (w == 3 || (w == 1 && i != 3) || (w == 2 && i != 5))
def cross (g : Layout) (y : Fin g.n) (x : Core) : Bool :=
  if role x == 32 then pass (g.path y (gp x)) (pos x)
  else has (role x) 23 && has (g.links y) (role x)
def bigger (x y : Core) := if x < y then y else x
theorem bigcomm (x y : Core) : bigger x y = bigger y x := by
  have h : ∀ i j : Core, bigger i j = bigger j i := by native_decide

  exact h x y
def adj : V g → V g → Bool
  | .core x, .core y => edge (g.foot (gp (bigger x y))) x y
  | .out y, .core x | .core x, .out y => cross g y x
  | .out x, .out y => (x < y && g.other x y) || (y < x && g.other y x)
theorem symmetric (x y : V g) : adj x y = adj y x := by
  cases x <;> cases y <;> simp only [adj,edge] <;> try rw [Bool.or_comm]
  rw [bigcomm]
theorem loopless (x : V g) : adj x x = false := by cases x <;> simp [adj,edge]
def root (g : Layout) (a : Group) : V g := .core (base a)
def ringV (g : Layout) (a : Group) (i : Fin 6) : V g := .core (pt a i)
def unit : V g → Option Group
  | .out x => g.charge x
  | .core x => if x.val < 12 then none else some (gp x)
def site (g : Layout) (j : Hy) : V g := .core (mid j)
end Zhu
