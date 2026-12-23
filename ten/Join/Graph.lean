import Std
namespace Join
abbrev V := Fin 133
abbrev Group := Fin 10
abbrev Leaf := Fin 1
def blocks : List Nat := [7, 11, 19, 13, 21, 25, 14, 22, 26, 28, 224, 352, 608, 416, 672, 800, 448, 704, 832, 896, 1022, 1021, 1019, 1015, 1007, 991, 959, 895, 767, 511, 3, 5, 9, 17, 6, 10, 18, 12, 20, 24, 96, 160, 288, 544, 192, 320, 576, 384, 640, 768]
def charge : List Nat := [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 5, 5, 5, 5, 6, 6, 6, 7, 7, 8]
def grp (i : Nat) := if i < 59 then charge[i-9]?.getD 11 else (i-59)/7
def spot (i : Nat) := (i-59)%7
def slot (i : Nat) := spot i-1
def pass (r i : Nat) := i != 0 && i != (if r == 64 then 2 else 4)
def role (i : Nat) : Nat :=
  if i ≥ 129 then 512 else if i < 4 then 1 else if i == 4 then 2 else if i == 5 then 4 else if i < 8 then 8
  else if i == 8 then 16 else if i < 39 then 64 else if i < 59 then 128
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
  if j ≥ 129 then i == 0 || i ≥ 129
  else if i < 9 then access (role i) (role j)
  else if role j != 32 then false
  else if i < 59 then ((blocks[i-9]?.getD 0).testBit (grp j)) && pass (role i) (slot j)
  else grp i == grp j && (spot i == 0 || slot j == slot i + 1 || (slot i == 0 && slot j == 5))
def adj (x y : V) : Bool :=
  (x.val < y.val && half x.val y.val) || (y.val < x.val && half y.val x.val)
theorem symmetric (x y : V) : adj x y = adj y x := by unfold adj;rw [Bool.or_comm]
theorem loopless (x : V) : adj x x = false := by simp [adj]
def vertices := List.finRange 133
def edges := vertices.flatMap fun i =>
  (vertices.filter fun j => i.val < j.val && adj i j).map fun j => (i.val,j.val)
def fileEdges : List (Nat × Nat) :=
  ((include_str "../133.edges").trim.splitOn "\n").map fun s =>
    match s.trim.splitOn " " with
    | [x,y] => (x.toNat!,y.toNat!)
    | _ => (0,0)
theorem edge_check : edges = fileEdges ∧ edges.length = 1374 := by native_decide
def root (a : Group) (l : Leaf) : V := ⟨59+7*a.val+7*l.val,by omega⟩
def ringV (a : Group) (l : Leaf) (i : Fin 6) : V := ⟨60+7*a.val+7*l.val+i.val,by omega⟩
def inT (a : Group) (x : V) : Bool := x.val >= 9 && grp x.val == a.val
def types := [1,2,4,8,16,32,64,128,256,512]
theorem kind_cases : ∀ x, kind x ∈ types := by native_decide
theorem ctl_adj : ∀ x y, kind x ≤ 16 → kind x ≠ 1 → (adj x y = true ↔ access (kind x) (kind y) = true) := by native_decide
theorem ctl_forward : ∀ x y, kind x ≤ 16 → access (kind x) (kind y) → adj x y := by native_decide
theorem outsideT : ∀ x, kind x ≤ 16 ∨ kind x = 512 → ∀ a, inT a x = false := by native_decide
theorem leaf_kind : ∀ a l i, kind (ringV a l i) = 32 ∧ inT a (ringV a l i) := by native_decide
theorem ring_adj : ∀ a l y, adj (ringV a l 0) y → kind y = 8 ∨ kind y = 16 ∨ inT a y := by native_decide
end Join
