import Std
namespace Join
abbrev V := Fin 161
abbrev Group := Fin 8
abbrev Leaf := Fin 2
def pairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
def ends (x : Nat) := pairs[x-9]?.getD (8,8)
def grp (i : Nat) := if i < 37 then (ends i).1 else (i-37)/15
def pos (i : Nat) := (i-37)%15
def leaf (i : Nat) := (pos i-1)/7
def spot (i : Nat) := (pos i-1)%7
def slot (i : Nat) := spot i-1
def pass (r i : Nat) := i != 0 && i != (if r == 64 then 2 else 4)
def role (i : Nat) : Nat :=
  if i ≥ 157 then 512 else if i < 4 then 1 else if i == 4 then 2 else if i == 5 then 4 else if i < 8 then 8
  else if i == 8 then 16 else if i < 37 then 64 else if pos i == 0 then 128
  else if spot i == 0 then 256 else 32
def kind (x : V) := role x.val
def mask (r : Nat) : Nat :=
  match r with
  | 1 => 472
  | 2 => 80
  | 4 => 144
  | 8 => 33
  | 16 => 39
  | 32 => 24
  | 64 => 3
  | 128 => 5
  | _ => 1
def access (j r : Nat) : Bool := mask j &&& r != 0
def half (i j : Nat) : Bool :=
  if j ≥ 157 then i == 0 || i ≥ 157
  else if i < 9 then access (role i) (role j)
  else if role j != 32 then false
  else if i < 37 then ((ends i).1 == grp j || (ends i).2 == grp j) && pass 64 (slot j)
  else if grp i != grp j then false
  else if pos i == 0 then pass 128 (slot j)
  else leaf i == leaf j && (spot i == 0 || slot j == slot i + 1 || (slot i == 0 && slot j == 5))
def adj (x y : V) : Bool :=
  (x.val < y.val && half x.val y.val) || (y.val < x.val && half y.val x.val)
theorem symmetric (x y : V) : adj x y = adj y x := by unfold adj;rw [Bool.or_comm]
theorem loopless (x : V) : adj x x = false := by simp [adj]
def vertices := List.finRange 161
def edges := vertices.flatMap fun i =>
  (vertices.filter fun j => i.val < j.val && adj i j).map fun j => (i.val,j.val)
def fileEdges : List (Nat × Nat) :=
  ((include_str "../161.edges").trim.splitOn "\n").map fun s =>
    match s.trim.splitOn " " with
    | [x,y] => (x.toNat!,y.toNat!)
    | _ => (0,0)
theorem edge_check : edges = fileEdges ∧ edges.length = 1260 := by native_decide
def root (a : Group) (l : Leaf) : V := ⟨38+15*a.val+7*l.val,by omega⟩
def ringV (a : Group) (l : Leaf) (i : Fin 6) : V := ⟨39+15*a.val+7*l.val+i.val,by omega⟩
def inT (a : Group) (x : V) : Bool := x.val >= 9 && grp x.val == a.val
def types := [1,2,4,8,16,32,64,128,256,512]
theorem kind_cases : ∀ x, kind x ∈ types := by native_decide
theorem ctl_adj : ∀ x y, kind x ≤ 16 → kind x ≠ 1 → (adj x y = true ↔ access (kind x) (kind y) = true) := by native_decide
theorem ctl_forward : ∀ x y, kind x ≤ 16 → access (kind x) (kind y) → adj x y := by native_decide
theorem outsideT : ∀ x, kind x ≤ 16 ∨ kind x = 512 → ∀ a, inT a x = false := by native_decide
theorem leaf_kind : ∀ a l i, kind (ringV a l i) = 32 ∧ inT a (ringV a l i) := by native_decide
theorem ring_adj : ∀ a l y, adj (ringV a l 0) y → kind y = 8 ∨ kind y = 16 ∨ inT a y := by native_decide
end Join
