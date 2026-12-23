import Std
namespace Zhu
abbrev V := Fin 111
abbrev Group := Fin 9
abbrev Leaf := Fin 1
def blocks : List Nat := [7, 11, 13, 14, 112, 176, 304, 208, 336, 400, 224, 352, 416, 448, 0, 3, 5, 9, 6, 10, 12, 48, 80, 144, 272, 96, 160, 288, 192, 320, 384, 0, 15]
def charge : List Nat := [0, 0, 0, 1, 4, 4, 4, 4, 4, 4, 5, 5, 5, 6, 9, 0, 0, 0, 1, 1, 2, 4, 4, 4, 4, 5, 5, 5, 6, 6, 7, 9, 9]
def grp (i : Nat) := if i < 42 then charge[i-9]?.getD 11 else (i-42)/7
def spot (i : Nat) := (i-42)%7
def slot (i : Nat) := spot i-1
def pass (r i : Nat) := i != 0 && (r == 1024 || i != (if r == 64 then 2 else 4))
def role (i : Nat) : Nat :=
  if i == 110 then 256 else if i == 109 then 8192 else if i >= 105 then 4096 else if i == 23 then 2048 else if i < 4 then 1 else if i == 4 then 2 else if i == 5 then 4 else if i < 8 then 8
  else if i == 8 then 16 else if i < 24 then 64 else if i < 41 then 128 else if i == 41 then 1024
  else if spot i == 0 then 256 else 32
def kind (x : V) := role x.val
def mask (r : Nat) : Nat :=
  match r with
  | 1 => 1496
  | 2 => 1104
  | 4 => 1168
  | 8 => 8225
  | 16 => 8231
  | 32 => 24
  | 64 => 3
  | 128 => 5
  | 1024 => 7
  | _ => if r == 2048 then 12288 else if r == 4096 then 2048 else if r == 8192 then 2072 else 1
def access (j r : Nat) : Bool := mask j &&& r != 0
def half (i j : Nat) : Bool :=
  if j == 110 then i < 4
  else if j == 109 then i == 23 || (i >= 6 && i <= 8)
  else if j >= 105 then i == 23 || i >= 105
  else if i < 9 then access (role i) (role j)
  else if role j != 32 then false
  else if i < 42 then ((blocks[i-9]?.getD 0).testBit (grp j)) && pass (role i) (slot j)
  else grp i == grp j && (spot i == 0 || slot j == slot i + 1 || (slot i == 0 && slot j == 5))
def adj (x y : V) : Bool :=
  (x.val < y.val && half x.val y.val) || (y.val < x.val && half y.val x.val)
theorem symmetric (x y : V) : adj x y = adj y x := by unfold adj;rw [Bool.or_comm]
theorem loopless (x : V) : adj x x = false := by simp [adj]
def vertices := List.finRange 111
def edges := vertices.flatMap fun i =>
  (vertices.filter fun j => i.val < j.val && adj i j).map fun j => (i.val,j.val)
def fileEdges : List (Nat × Nat) :=
  ((include_str "../111.edges").trim.splitOn "\n").map fun s =>
    match s.trim.splitOn " " with
    | [x,y] => (x.toNat!,y.toNat!)
    | _ => (0,0)
theorem edge_check : edges = fileEdges ∧ edges.length = 815 := by native_decide
def root (a : Group) (l : Leaf) : V := ⟨42+7*a.val+7*l.val,by omega⟩
def ringV (a : Group) (l : Leaf) (i : Fin 6) : V := ⟨43+7*a.val+7*l.val+i.val,by omega⟩
def inT (a : Group) (x : V) : Bool := x.val >= 9 && grp x.val == a.val
def types := [1,2,4,8,16,32,64,128,256,1024,2048,4096,8192]
theorem kind_cases : ∀ x, kind x ∈ types := by native_decide
theorem ctl_adj : ∀ x y, kind x ≤ 16 → (adj x y = true ↔ access (kind x) (kind y) = true) := by native_decide
theorem outsideT : ∀ x, kind x ≤ 16 → ∀ a, inT a x = false := by native_decide
theorem leaf_kind : ∀ a l i, kind (ringV a l i) = 32 ∧ inT a (ringV a l i) := by native_decide
theorem ring_adj : ∀ a l y, adj (ringV a l 0) y → kind y = 8 ∨ kind y = 16 ∨ inT a y := by native_decide
end Zhu
