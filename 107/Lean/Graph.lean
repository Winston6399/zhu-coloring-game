import Std

namespace Zhu
abbrev V := Fin 107
def tree (i : Nat) := (i-11)/7
def pos (i : Nat) := (i-11)%7
def slot (i : Nat) := pos i-1
def core (i : Nat) : Bool := i >= 11 && i < 74 && pos i > 0
def satellite (i : Nat) : Bool := i >= 74
def W (i : Nat) : Bool := i >= 7 && !core i
def listPair : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)]
def pairOf (i : Nat) := listPair[i-74]?.getD (9,9)
def omits (j : Nat) (a : Nat) : Bool :=
  if j < 9 then a == j else if j < 13 then a < 8 && a / 2 == j-9 else a >= 7
def covers (z a : Nat) : Bool :=
  if z < 90 then (pairOf z).1 == a || (pairOf z).2 == a
  else z < 104 && !omits (z-90) a

def half (i j : Nat) : Bool :=
  if i < 4 then W j
  else if i < 7 then j == 10 || satellite j
  else if i < 11 then core j
  else if j >= 74 then core i && slot i != 0 && covers j (tree i)
  else if tree i != tree j then false
  else if pos i == 0 then core j
  else slot j == slot i + 1 || (slot i == 0 && slot j == 5)

def adj (x y : V) : Bool :=
  (x.val < y.val && half x.val y.val) || (y.val < x.val && half y.val x.val)

theorem symmetric (x y : V) : adj x y = adj y x := by
  unfold adj
  rw [Bool.or_comm]

theorem loopless (x : V) : adj x x = false := by simp [adj]

def vertices := List.finRange 107
def edges := vertices.flatMap fun i =>
  (vertices.filter fun j => i.val < j.val && adj i j).map fun j => (i.val,j.val)
def fileEdges : List (Nat × Nat) :=
  ((include_str "../107.edges").trim.splitOn "\n").map fun s =>
    match s.trim.splitOn " " with
    | [x,y] => (x.toNat!,y.toNat!)
    | _ => (0,0)

theorem edge_check : edges = fileEdges ∧ edges.length = 1305 := by native_decide

def proper (k : Nat) (c : V → Fin k) : Prop := ∀ i j, adj i j = true → c i ≠ c j
def col (x : V) : Fin 3 :=
  if W x.val then 1 else if core x.val && slot x.val % 2 == 1 then 2 else 0

theorem upper : proper 3 col := by
  unfold proper
  native_decide

theorem lower (k : Nat) (h : k < 3) (c : V → Fin k) : ¬proper k c := by
  intro hc
  have a := hc 7 12 (by decide)
  have b := hc 7 13 (by decide)
  have d := hc 12 13 (by decide)
  omega

inductive Path : V → V → Prop
  | refl (i) : Path i i
  | cons {i j k} (a : adj i j = true) (b : Path j k) : Path i k

def hub (i : V) : V := if i.val < 4 then 7 else if i.val < 7 then 10 else if W i.val then 0 else 7
theorem connected (i : V) : Path i 0 := by
  have h : ∀ x : V, adj x (hub x) = true ∧ (hub x = 0 ∨ adj (hub x) 0 = true) := by native_decide
  apply Path.cons (h i).1
  rcases (h i).2 with e|e
  · rw [e]; exact .refl _
  · exact .cons e (.refl _)
end Zhu
