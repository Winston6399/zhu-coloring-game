import Barrier.Main
namespace Zhu.Examples
-- Extras consist of 11 ordinary S vertices, k further empty S,
-- 12 pairs and one empty T, and four neighbours of b inducing K4.
def supports : List Nat := [190,126,189,125,219,231,215,183,119,159,95]
def pairs : List Nat := [3,5,9,6,10,12,48,80,144,96,160,192,0]
def footprint (a : Group) : Foot := [4,4,2,6,1,5,3,3][a.val]?.getD 0
def graphData (M : Group → Foot) (S : List Nat) (k : Nat) (on : Bool) : Data where
  n := S.length+k+17
  foot := M
  armed := on
  links := fun i => if i.val < S.length+k then 3 else if i.val < S.length+k+13 then 5 else 16
  path := fun i a =>
    if i.val < S.length+k then
      if (S[i.val]?.getD 0).testBit a.val then 1 else 0
    else if (pairs[i.val-(S.length+k)]?.getD 0).testBit a.val then 2 else 0
  other := fun i j => i.val >= S.length+k+13 && j.val >= S.length+k+13
  charge := fun i =>
    if i.val < S.length+k then
      (List.finRange 8).find? fun a => M a != 7 && !(S[i.val]?.getD 0).testBit a.val
    else (List.finRange 8).find? fun a => (pairs[i.val-(S.length+k)]?.getD 0).testBit a.val
def sample (k : Nat) : Layout where
  toData := graphData footprint supports k false
  checked := by
    refine ⟨by change spread footprint;native_decide,?_,by simp [graphData]⟩
    intro a h
    exact False.elim ((show ∀ a, footprint a ≠ 7 by native_decide) a h)
def once : Layout where
  toData := graphData (fun a => [7,3,5,1,2,2,4,4][a.val]?.getD 0)
    [252,250,249,246,238,235,222,219,190,189,126,125] 0 true
  checked := by native_decide
def twice : Layout where
  toData := graphData (fun a => [7,7,1,1,2,2,4,4][a.val]?.getD 0)
    [252,250,249,246,245,238,237,222,221,190,189,126,125] 1 true
  checked := by native_decide
def encode {g : Layout} : V g → Nat
  | .core x => x.val
  | .out y => 68+y.val
def vs (g : Layout) : List (V g) :=
  ((List.finRange 68).map V.core) ++ ((List.finRange g.n).map V.out)
theorem complete (g : Layout) (x : V g) : x ∈ vs g := by
  cases x <;> simp [vs,memfin]
theorem injective {g : Layout} (x y : V g) (h : encode x = encode y) : x = y := by
  cases x <;> cases y <;> simp only [encode] at h
  · exact congrArg V.core (Fin.ext h)
  · omega
  · omega
  · exact congrArg V.out (Fin.ext (Nat.add_left_cancel h))
def edges (g : Layout) := (vs g).flatMap fun i =>
  ((vs g).filter fun j => encode i < encode j && adj i j).map fun j => (encode i,encode j)
def readEdges (s : String) : List (Nat × Nat) :=
  (s.trim.splitOn "\n").map fun l => match l.trim.splitOn " " with
    | [x,y] => (x.toNat!, y.toNat!)
    | _ => (0,0)
def ed97 := readEdges (include_str "../97.edges")
def ed99 := readEdges (include_str "../99.edges")
def once97 := readEdges (include_str "../shared1-97.edges")
def twice99 := readEdges (include_str "../shared2-99.edges")
theorem sharedFiles :
    edges once = once97 ∧ once97.length = 883 ∧
    edges twice = twice99 ∧ twice99.length = 917 := by native_decide
theorem files :
    edges (sample 1) = ed97 ∧ ed97.length = 859 ∧
    edges (sample 3) = ed99 ∧ ed99.length = 869 := by native_decide

def hub (g : Layout) : V g := .core 8
def connected (g : Layout) :=
  ∀ x : V g, x = hub g ∨ adj x (hub g) ∨ ∃ y, adj x y ∧ adj y (hub g)
def near (g : Layout) := (vs g).all fun x => x == hub g || adj x (hub g) ||
  (vs g).any fun y => adj x y && adj y (hub g)
theorem near_connected {g} (e : near g) : connected g := by
  intro x
  have h := List.all_eq_true.mp e x (complete g x)
  simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true] at h
  rcases h with (v|v)|⟨y,_,v⟩
  · exact .inl v
  · exact .inr (.inl v)
  · exact .inr (.inr ⟨y,v⟩)
def col (g : Layout) (x : V g) : Fin 5 :=
  if encode x ≥ 68+g.n-4 then
    ([0,2,3,4] : List (Fin 5))[encode x-(68+g.n-4)]?.getD 0
  else if encode x < 6 then 0 else if encode x < 9 then 1 else
  if kind x == 32 then (if (encode x-13)%7%2 == 0 then 3 else 4) else 2
def colouring (g : Layout) (k : Nat) := ∃ f : V g → Fin k, ∀ x y, adj x y → f x ≠ f y
def proper (g : Layout) := (vs g).all fun x =>
  (vs g).all fun y => !adj x y || col g x != col g y
theorem upper {g} (e : proper g) : colouring g 5 := by
  refine ⟨col g,fun x y h => ?_⟩
  have z := List.all_eq_true.mp (List.all_eq_true.mp e x (complete g x)) y (complete g y)
  simpa [h] using z
def cl (g : Layout) (h : 5 ≤ g.n) (i : Fin 5) : V g :=
  if i = 0 then .core 8 else .out ⟨g.n-5+i.val,by omega⟩
theorem lower (g : Layout) (k : 5 ≤ g.n) (q : ∀ i j, i ≠ j → adj (cl g k i) (cl g k j)) :
    ¬colouring g 4 := by
  rintro ⟨f,h⟩
  have ne (i j) (e : i ≠ j) := h _ _ (q i j e)
  set_option synthInstance.maxSize 2000 in
  have bad : ∀ a b c d e : Fin 4, a ≠ b → a ≠ c → a ≠ d → a ≠ e →
      b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e → False := by native_decide
  exact bad _ _ _ _ _ (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 0 3 (by decide))
    (ne 0 4 (by decide)) (ne 1 2 (by decide)) (ne 1 3 (by decide)) (ne 1 4 (by decide))
    (ne 2 3 (by decide)) (ne 2 4 (by decide)) (ne 3 4 (by decide))
def rejected (n : Nat) (g : Layout) :=
  (vs g).map encode = List.range n ∧ connected g ∧ colouring g 5 ∧ ¬colouring g 4 ∧ ¬Alice g 5
theorem rejected97 : rejected 97 (sample 1) :=
  ⟨by native_decide,near_connected (by native_decide),upper (by native_decide),
    lower _ (by decide) (by native_decide),Control.obstruction _⟩
theorem rejected99 : rejected 99 (sample 3) :=
  ⟨by native_decide,near_connected (by native_decide),upper (by native_decide),
    lower _ (by decide) (by native_decide),Control.obstruction _⟩
theorem rejectedOnce : rejected 97 once :=
  ⟨by native_decide,near_connected (by native_decide),upper (by native_decide),
    lower _ (by decide) (by native_decide),Control.obstruction _⟩
theorem rejectedTwice : rejected 99 twice :=
  ⟨by native_decide,near_connected (by native_decide),upper (by native_decide),
    lower _ (by decide) (by native_decide),Control.obstruction _⟩
#print axioms rejectedOnce
#print axioms rejectedTwice
#print axioms rejected97
#print axioms rejected99
end Zhu.Examples
