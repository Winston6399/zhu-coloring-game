import Std
namespace Ring
abbrev I := Fin 6
abbrev Board := I → Nat
abbrev Offers := Nat → I → Prop
def near (i j : I) := j = i+1 ∨ j = i+5
def far (i j : I) := i ≠ j ∧ j ≠ i+1 ∧ j ≠ i+5
def Paired (L : Offers) :=
  ∀ c, 3 ≤ c → ∀ i, L c i → ∃ j, far i j ∧ L c j

def empty : Board := fun _ => 0
def put (s : Board) (i : I) (c : Nat) : Board := fun j => if i = j then c else s j
def Full (s : Board) := ∀ i, s i ≠ 0
def Free (s : Board) (i : I) (c : Nat) :=
  s i = 0 ∧ c ≠ 0 ∧ s (i+1) ≠ c ∧ s (i+5) ≠ c
def Legal (L : Offers) (s : Board) (i : I) (c : Nat) :=
  Free s i c ∧ (c ≤ 2 ∨ L c i)

-- An inductive certificate has finite depth on every play. A stuck
-- nonfull position is losing for Alice. The blank marker is 0.
inductive Win (L : Offers) : Bool → Board → Prop
  | full {b s} : Full s → Win L b s
  | alice {s i c} : Legal L s i c → Win L true (put s i c) → Win L false s
  | bob {s} : (∃ i c, Legal L s i c) →
      (∀ i c, Legal L s i c → Win L false (put s i c)) → Win L true s

def keep (L : Offers) (P : Nat → Prop) : Offers := fun c i => L c i ∧ P c
def Robust (L : Offers) := ∀ P, Win (keep L P) true empty

-- Once Alice has replied, this relation admits every positive colour
-- on every Bob turn and allows him to pass. Alice uses only 1 and 2.
inductive Hold : Bool → Board → Prop
  | full {b s} : Full s → Hold b s
  | alice {s i c} : Free s i c → c ≤ 2 → Hold true (put s i c) → Hold false s
  | bob {s} : (∃ i c, Free s i c ∧ c ≤ 2) → Hold false s →
      (∀ i c, Free s i c → Hold false (put s i c)) → Hold true s

theorem Hold.win {s b} (h : Hold b s) (L) : Win L b s := by
  induction h with
  | full f => exact .full f
  | alice g t _ ih => exact .alice ⟨g,.inl t⟩ ih
  | bob ex _ _ _ ih =>
    obtain ⟨i,c,g,p⟩ := ex
    exact .bob ⟨i,c,g,.inl p⟩ fun j x a => ih j x a.1

def shrink (s : Board) : Board := fun i => min (s i) 3
def test (s : Board) (i : I) (x : Nat) :=
  s i == 0 && x != 0 && (x == 3 || (s (i+1) != x && s (i+5) != x))
def moves (s : Board) (b : Bool) : List (I × Nat) :=
  (List.finRange 6).flatMap fun i =>
    ((if b then [1,2,3] else [1,2]).filter (test s i)).map fun x => (i,x)
def done (s : Board) := (List.finRange 6).all fun i => s i != 0
def safe : Nat → Bool → Board → Bool
  | 0, _, s => done s
  | n+1, b, s => done s ||
      if b then !(moves s false).isEmpty && safe n false s &&
        (moves s true).all (fun a => safe n false (put s a.1 a.2))
      else (moves s false).any (fun a => safe n true (put s a.1 a.2))

theorem mem (i : I) : i ∈ List.finRange 6 := List.mem_ofFn.mpr ⟨i,rfl⟩
theorem forward {s i c} (h : Free s i c) :
    (i,min c 3) ∈ moves (shrink s) true := by
  simp [moves,List.mem_flatMap,List.mem_map,List.mem_filter,mem,test,shrink]
  unfold Free at h
  omega

theorem back {s i c} (h : (i,c) ∈ moves (shrink s) false) :
    Free s i c ∧ c ≤ 2 := by
  simp [moves,List.mem_flatMap,List.mem_map,List.mem_filter,mem,test,shrink] at h
  unfold Free
  omega

theorem project (s i c) :
    shrink (put s i c) = put (shrink s) i (min c 3) := by
  funext j
  simp [shrink,put];split <;> rfl

theorem full {s} (h : done (shrink s)) : Full s := by
  intro i
  have := List.all_eq_true.mp h i (mem i)
  simp [shrink] at this
  omega

theorem checked {s n b} (h : safe n b (shrink s)) : Hold b s := by
  induction n generalizing b s with
  | zero => exact .full (full h)
  | succ n ih =>
    rw [safe,Bool.or_eq_true] at h
    rcases h with g|h
    · exact .full (full g)
    cases b
    · simp only [Bool.false_eq_true, if_false, List.any_eq_true] at h
      obtain ⟨⟨i,c⟩,m,g⟩ := h
      obtain ⟨l,p⟩ := back m
      apply Hold.alice l p
      apply ih
      rw [project,Nat.min_eq_left (show c ≤ 3 by omega)]
      exact g
    · simp only [if_true,Bool.and_eq_true,List.all_eq_true] at h
      obtain ⟨⟨ex,pass⟩,all⟩ := h
      refine .bob ?_ (ih pass) ?_
      · cases e : moves (shrink s) false with
        | nil => simp [e] at ex
        | cons a l =>
          obtain ⟨i,c⟩ := a
          exact ⟨i,c,back (by rw [e];simp)⟩
      intro i c l
      apply ih
      rw [project]
      exact all _ (forward l)
end Ring
