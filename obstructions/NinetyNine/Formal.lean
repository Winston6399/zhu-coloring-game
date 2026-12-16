import NinetyNine.Control
import NinetyNine.Bob5
import NinetyNine.Bob6

-- Graph

namespace Small
abbrev V := Fin 99
def tree (i : Nat) := (i-9)/15
def pos (i : Nat) := (i-9)%15
def leaf (i : Nat) := (pos i-1)/7
def slot (i : Nat) := (pos i-1)%7
def core (i : Nat) : Bool := i >= 9 && pos i >= 1 && slot i < 6
def satellite (i : Nat) : Bool := i >= 9 && pos i >= 1 && slot i == 6
def W (i : Nat) : Bool := i >= 6 && !core i
def half (i j : Nat) : Bool :=
  if i < 4 then W j
  else if i < 6 then j == 8 || satellite j
  else if i < 9 then core j
  else if tree i != tree j then false
  else if pos i == 0 then core j
  else if leaf i != leaf j then false
  else if satellite j then slot i != 0
  else slot j == slot i + 1 || (slot i == 0 && slot j == 5)

def adj (x y : V) : Bool :=
  (x.val < y.val && half x.val y.val) || (y.val < x.val && half y.val x.val)

theorem symmetric (x y : V) : adj x y = adj y x := by
  unfold adj
  rw [Bool.or_comm]

theorem loopless (x : V) : adj x x = false := by simp [adj]

def vertices := List.finRange 99
def edges := vertices.flatMap fun i =>
  (vertices.filter fun j => i.val < j.val && adj i j).map fun j => (i.val,j.val)
def fileEdges : List (Nat × Nat) :=
  ((include_str "../99.edges").trim.splitOn "\n").map fun s =>
    match s.trim.splitOn " " with
    | [x,y] => (x.toNat!,y.toNat!)
    | _ => (0,0)

theorem edge_check : edges = fileEdges ∧ edges.length = 530 := by native_decide

end Small

-- Cycle

namespace Small.Cycle
-- 0 is blank. 1,2 are the permanent colours, 3 is the optional third colour.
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
  free r i c && (c.val < m || (i == 0 && c.val == m))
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

theorem two : Forced 2 false empty := check 2 6 false empty (by native_decide)
theorem three : Forced 3 false empty := check 3 6 false empty (by native_decide)
end Small.Cycle

-- Game

namespace Small
abbrev Board (k : Nat) := V → Option (Fin k)
variable {k : Nat}

def put (s : Board k) (x : V) (c : Fin k) : Board k :=
  fun y => if x = y then some c else s y
def Legal (s : Board k) (x : V) (c : Fin k) : Prop :=
  s x = none ∧ ∀ y, adj x y = true → s y ≠ some c
def Full (s : Board k) : Prop := ∀ x, s x ≠ none
def Move (s t : Board k) : Prop := ∃ x c, Legal s x c ∧ t = put s x c

-- true denotes Bob to move. Blocks may be left until no move remains.
inductive Wins : Bool → Board k → Prop
  | finish {b s} : Full s → Wins b s
  | alice {s t} : Move s t → Wins true t → Wins false s
  | bob {s} : (∃ t, Move s t) → (∀ t, Move s t → Wins false t) → Wins true s

def Alice (k : Nat) := @Wins k false (fun _ => none)
def Ext (s t : Board k) := ∀ i c, s i = some c → t i = some c
def Proper (s : Board k) := ∀ i j c, adj i j = true → s i = some c → s j ≠ some c

theorem extends_move {s t : Board k} (m : Move s t) : Ext s t := by
  obtain ⟨x,c,⟨z,_⟩,rfl⟩ := m
  intro i a h
  simp [put, show x ≠ i by intro e; rw [← e,z] at h; contradiction,h]

theorem proper_move {s t : Board k} (p : Proper s) (m : Move s t) : Proper t := by
  obtain ⟨x,c,⟨z,l⟩,rfl⟩ := m
  intro i j a ij hi hj
  by_cases u : x = i
  · subst i
    have ne : x ≠ j := by intro e; subst j; simp [loopless] at ij
    simp [put] at hi
    subst a
    exact l j ij (by simpa [put,ne] using hj)
  by_cases v : x = j
  · subst j
    simp [put] at hj
    subst a
    exact l i (by rw [symmetric]; exact ij) (by simpa [put,u] using hi)
  exact p i j a ij (by simpa [put,u] using hi) (by simpa [put,v] using hj)

theorem completion {s : Board k} {b} (win : Wins b s) (p : Proper s) :
    ∃ t, Ext s t ∧ Full t ∧ Proper t := by
  induction win with
  | finish h => exact ⟨_, fun _ _ e => e,h,p⟩
  | alice m _ ih =>
    obtain ⟨q,e,z⟩ := ih (proper_move p m)
    exact ⟨q,fun i c h => e i c (extends_move m i c h),z⟩
  | bob m _ ih =>
    obtain ⟨t,h⟩ := m
    obtain ⟨q,e,z⟩ := ih t h (proper_move p h)
    exact ⟨q,fun i c g => e i c (extends_move h i c g),z⟩

theorem noColour {s : Board k} (p : Proper s) (x : V) (h : ∀ c, ¬Legal s x c)
    (z : s x = none) (b) : ¬ Wins b s := by
  intro w
  obtain ⟨t,e,f,q⟩ := completion w p
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp (f x)
  exact h c ⟨z,fun y a g => q x y c a hc (e y c g)⟩

end Small

-- Geometry
namespace Small
def kind (x : V) : Nat :=
  if x.val < 4 then 1 else if x.val < 6 then 2 else if x.val < 8 then 4
  else if x.val == 8 then 8 else if core x.val then 16
  else if satellite x.val then 32 else 64
def control (x : V) := kind x ≤ 8
def inside (x : V) : Bool := x.val ≥ 9
def root (a : Fin 6) : V := ⟨9+15*a.val,by omega⟩
def ringV (a : Fin 6) (l : Fin 2) (i : Fin 6) : V :=
  ⟨10+15*a.val+7*l.val+i.val,by omega⟩
def satV (a : Fin 6) (l : Fin 2) : V :=
  ⟨16+15*a.val+7*l.val,by omega⟩
def inT (a : Fin 6) (x : V) : Bool := inside x && tree x.val == a.val
def inL (a : Fin 6) (l : Fin 2) (x : V) : Bool :=
  inT a x && pos x.val >= 1 && leaf x.val == l.val
def access (j r : Nat) : Bool :=
  match j with
  | 1 => [4,8,32,64].contains r
  | 2 => r == 8 || r == 32
  | 4 => r == 1 || r == 16
  | 8 => r == 1 || r == 2 || r == 16
  | _ => false

theorem kind_cases : ∀ x : V, kind x = 1 ∨ kind x = 2 ∨ kind x = 4 ∨ kind x = 8 ∨
    kind x = 16 ∨ kind x = 32 ∨ kind x = 64 := by native_decide
theorem ctl_adj : ∀ x y : V, kind x ≤ 8 → (adj x y = true ↔ access (kind x) (kind y) = true) := by native_decide
theorem outsideT : ∀ x : V, kind x ≤ 8 → ∀ a, inT a x = false := by native_decide
theorem leaf_kind : ∀ a l i, kind (ringV a l i) = 16 ∧ kind (satV a l) = 32 ∧
    inL a l (ringV a l i) = true ∧ inL a l (satV a l) = true := by native_decide
theorem sat_adj : ∀ a l y, adj (satV a l) y = true →
    kind y = 1 ∨ kind y = 2 ∨ inL a l y = true := by native_decide
theorem ring_adj : ∀ a l i y, adj (ringV a l i) y = true →
    kind y = 4 ∨ kind y = 8 ∨ inT a y = true := by native_decide

variable {k : Nat}
def occurs (s : Board k) (j : Nat) (c : Fin k) := ∃ x, kind x = j ∧ s x = some c
def room (s : Board k) (j : Nat) :=
  vertices.countP (fun x => decide (kind x = j) && (s x).isNone)
def blanks (s : Board k) := vertices.countP (fun x => (s x).isNone)
theorem memV (x : V) : x ∈ vertices := by
  unfold vertices List.finRange
  exact List.mem_ofFn.mpr ⟨x,rfl⟩
theorem nv : vertices.Nodup := by native_decide

theorem occ_put (s : Board k) (x : V) (c : Fin k) (z : s x = none) (j : Nat) (d : Fin k) :
    occurs (put s x c) j d ↔ occurs s j d ∨ (kind x = j ∧ c = d) := by
  unfold occurs put
  constructor
  · rintro ⟨y,hy,he⟩
    split at he
    · grind
    · exact .inl ⟨y,hy,he⟩
  · rintro (⟨y,hy,he⟩|⟨e,rfl⟩)
    · exact ⟨y,hy,by grind⟩
    · exact ⟨x,e,by simp⟩

theorem room_pos (s : Board k) (j : Nat) :
    0 < room s j ↔ ∃ x, kind x = j ∧ s x = none := by
  simp [room,List.countP_pos_iff,memV]

theorem count_change (l : List V) (x : V) (h : l.Nodup) (m : x ∈ l)
    (p q : V → Bool) (e : ∀ y, x ≠ y → p y = q y) :
    l.countP p + (q x).toNat = l.countP q + (p x).toNat := by
  induction l with
  | nil => simp at m
  | cons y l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    rw [List.countP_cons,List.countP_cons]
    rcases List.mem_cons.mp m with rfl|m
    · have ce : l.countP p = l.countP q := List.countP_congr (fun z hz => by rw [e z (by grind)])
      rw [ce]
      cases h1 : p x <;> cases h2 : q x <;> simp <;> omega
    · rw [e y (by grind)]
      have := ih b m
      omega

theorem room_update (s : Board k) (x : V) (c : Fin k) (z : s x = none) (j : Nat) :
    room (put s x c) j + (kind x == j).toNat = room s j := by
  have := count_change vertices x nv (memV x)
    (fun y => decide (kind y = j) && (s y).isNone)
    (fun y => decide (kind y = j) && (put s x c y).isNone)
    (by intro y ne; simp [put,ne])
  simpa [room,put,z] using this.symm

theorem blanks_update (s : Board k) (x : V) (c : Fin k) (z : s x = none) :
    blanks (put s x c) + 1 = blanks s := by
  have := count_change vertices x nv (memV x) (fun y => (s y).isNone)
    (fun y => (put s x c y).isNone) (by intro y ne; simp [put,ne])
  simpa [blanks,put,z] using this.symm
end Small

-- Space
namespace Small

theorem range_mem {n} (i : Fin n) : i ∈ List.finRange n := List.mem_ofFn.mpr ⟨i,rfl⟩
abbrev Trees := List.finRange 6
abbrev Leaf := Fin 6 × Fin 2
def nodes (a : Fin 6) := (List.finRange 2).map fun l => (a,l)
def leaves := Trees.flatMap nodes
def Here (w : Leaf) := inL w.1 w.2
theorem count2 (p : Fin 6 → Bool) :
    leaves.countP (fun w => p w.1) = 2 * Trees.countP p := by
  suffices ∀ l : List (Fin 6), (l.flatMap nodes).countP (fun w => p w.1) = 2 * l.countP p from this _
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.countP_append,ih,List.countP_cons]
    by_cases h : p a <;> simp [nodes,List.finRange,h] <;> omega

theorem onlyT : ∀ x i j, inT i x → inT j x → i=j := by native_decide
theorem onlyL : ∀ x i j, Here i x → Here j x → i=j := by
  intro x i j a b
  simp only [Here,inL,Bool.and_eq_true,beq_iff_eq] at a b
  exact Prod.ext (onlyT x _ _ a.1.1 b.1.1) (Fin.ext (a.2.symm.trans b.2))
variable {k : Nat}

def hit (s : Board k) (p : V → Bool) := vertices.any fun x => p x && (s x).isSome
theorem hit_iff {s : Board k} {p} : hit s p = true ↔ ∃ x, p x ∧ s x ≠ none := by
  simp [hit,List.any_eq_true,memV,Option.isSome_iff_ne_none]
theorem untouched {s : Board k} {p} (h : hit s p ≠ true) {x} (a : p x = true) : s x = none :=
  Classical.byContradiction fun e => h (hit_iff.mpr ⟨_,a,e⟩)
theorem hitPut {s : Board k} {p} {x c} :
    hit (put s x c) p = true ↔ hit s p = true ∨ p x = true := by
  rw [hit_iff,hit_iff]
  simp only [put]
  constructor
  · rintro ⟨y,a,b⟩
    split at b <;> grind
  · rintro (⟨y,a,b⟩|a)
    · exact ⟨y,a,by split <;> simp_all⟩
    · exact ⟨x,a,by simp⟩

theorem oneMore {α : Type} (l : List α) (nd : l.Nodup) (s : Board k)
    (f : α → V → Bool) (unique : ∀ x i j, f i x → f j x → i=j) (x : V) (c : Fin k) :
    l.countP (fun i => hit (put s x c) (f i)) ≤ l.countP (fun i => hit s (f i)) + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h,n⟩ := List.nodup_cons.mp nd
    rw [List.countP_cons,List.countP_cons]
    by_cases e : f a x = true
    · have eq : l.countP (fun i => hit (put s x c) (f i)) = l.countP (fun i => hit s (f i)) := by
        apply List.countP_congr
        intro j hj
        have ne : ¬f j x = true := fun g => h ((unique x j a g e) ▸ hj)
        simp [hitPut,ne]
      split <;> split <;> omega
    · simp only [hitPut,e,Bool.false_eq_true,or_false]
      have := ih n
      omega

def used (s : Board k) := Trees.countP (fun a => hit s (inT a))
def touched (s : Board k) := leaves.countP (fun w => hit s (Here w))
def Space (s : Board k) (t g : Nat) := used s ≤ t ∧ touched s ≤ t+g
theorem freshT {s : Board k} {t g} (h : Space s t g) (lt : t < 6) : ∃ a, hit s (inT a) ≠ true := by
  apply Classical.byContradiction
  intro e
  have he : used s = Trees.length := List.countP_eq_length.mpr fun i _ => Classical.byContradiction fun a => e ⟨i,a⟩
  have : Trees.length = 6 := by decide
  have := h.1
  omega

theorem subT {s : Board k} {a l} (h : hit s (inL a l)) : hit s (inT a) := by
  obtain ⟨x,a,b⟩ := hit_iff.mp h
  simp only [inL, Bool.and_eq_true] at a
  exact hit_iff.mpr ⟨x,a.1.1,b⟩

theorem freshL {s : Board k} {t g} (h : Space s t g) (lt : t ≤ 6)
    (cap : t+g < 2*max 1 t) :
    ∃ a l, hit s (inL a l) ≠ true ∧ (hit s (inT a) = true ∨ used s < max 1 t) := by
  by_cases le : used s < max 1 t
  · have m : used s < 6 := by omega
    obtain ⟨a,f⟩ := freshT (show Space s (used s) (t+g) from ⟨Nat.le_refl _,by have := h.2;omega⟩) m
    exact ⟨a,0,fun z => f (subT z),Or.inr le⟩
  apply Classical.byContradiction
  intro e
  have eq : touched s = 2*used s := by
    unfold used
    rw [← count2]
    apply List.countP_congr
    intro j _
    exact ⟨fun z => subT z,fun g => Classical.byContradiction fun v => e ⟨_,_,v,.inl g⟩⟩
  have := h.2
  omega
end Small

-- Bounds
namespace Small
variable {k : Nat} {s : Board k} {t g : Nat}
theorem any_step (h : Space s t g) (x : V) (c : Fin k) : Space (put s x c) (t+1) g := by
  have u : used (put s x c) ≤ used s + 1 := oneMore Trees (by native_decide) s inT onlyT x c
  have d : touched (put s x c) ≤ touched s + 1 := oneMore leaves (by native_decide) s Here onlyL x c
  unfold Space at *
  omega

theorem ctl_step (h : Space s t g) (x : V) (c : Fin k) (hx : kind x ≤ 8) :
    Space (put s x c) t g := by
  have u : used (put s x c) = used s := by
    apply List.countP_congr
    intro i _
    simp [hitPut,outsideT x hx]
  have d : touched (put s x c) = touched s := by
    apply List.countP_congr
    intro i _
    simp [hitPut,Here,inL,outsideT x hx]
  simpa [Space,u,d] using (show used (put s x c) ≤ t ∧ touched (put s x c) ≤ t+g from by rw [u,d];exact h)

theorem sat_step (h : Space s t g) (a : Fin 6) (l : Fin 2) (c : Fin k)
    (he : hit s (inT a) = true ∨ used s < max 1 t) :
    Space (put s (satV a l) c) (max 1 t) (g + (if 0 < t then 1 else 0)) := by
  have more := any_step h (satV a l) c
  have u : used (put s (satV a l) c) ≤ max 1 t := by
    rcases he with h1|h1
    · have eq : used (put s (satV a l) c) = used s := by
        apply List.countP_congr
        intro i _
        rw [hitPut]
        have z := (leaf_kind a l 0).2.2.2
        simp only [inL,Bool.and_eq_true] at z
        exact ⟨fun e => e.elim id (fun ei => (onlyT _ _ _ z.1.1 ei) ▸ h1), Or.inl⟩
      rw [eq]
      exact Nat.le_trans h.1 (Nat.le_max_right _ _)
    · have q : used (put s (satV a l) c) ≤ used s + 1 :=
        oneMore Trees (by native_decide) s inT onlyT _ _
      omega
  refine ⟨u,?_⟩
  have := more.2
  split <;> omega
end Small

-- Trap

namespace Small
open Cycle
variable {k m : Nat}
def admitted (m : Nat) (i : Fin 6) (c : Fin 7) : Prop :=
  c ≠ 0 ∧ (c.val < m ∨ (i = 0 ∧ c.val = m))

structure Trap (s : Board k) (m : Nat) where
  v : Fin 6 → V
  c : Fin 7 → Fin k
  vi : ∀ i j, v i = v j → i = j
  ci : ∀ x y, x ≠ 0 → y ≠ 0 → x.val ≤ m → y.val ≤ m → c x = c y → x = y
  ring : ∀ i j, adj (v i) (v j) = true ↔ j = Cycle.next i ∨ j = prev i
  blank : ∀ i, s (v i) = none
  allowed : ∀ t, Ext s t → Proper t → ∀ i x, admitted m i x →
    ∀ y, adj (v i) y = true → (∀ j, v j ≠ y) → t y ≠ some (c x)
  limited : ∀ i d, Legal s (v i) d → ∃ x, admitted m i x ∧ c x = d

namespace Trap
variable {s t : Board k} (T : Trap s m)
def Match (r : Ring) (t : Board k) : Prop :=
  Ext s t ∧ Proper t ∧ ∀ i, (r i = 0 → t (T.v i) = none) ∧
    (r i ≠ 0 → (r i).val ≤ m ∧ t (T.v i) = some (T.c (r i)))

theorem available {r} (h : T.Match r t) (i : Fin 6) (d : Fin k) :
    Legal t (T.v i) d ↔ ∃ x, Cycle.legal m r i x = true ∧ T.c x = d := by
  constructor
  · rintro ⟨z,l⟩
    obtain ⟨x,⟨nz,ax⟩,rfl⟩ := T.limited i d ⟨T.blank i,fun y a e => l y a (h.1 y _ e)⟩
    have ri : r i = 0 := by
      apply Classical.byContradiction
      intro e
      exact Option.noConfusion (z.symm.trans ((h.2.2 i).2 e).2)
    have safe : ∀ j, adj (T.v i) (T.v j) = true → r j ≠ x := by
      intro j a e
      apply l _ a
      rw [← e]
      exact ((h.2.2 j).2 (e ▸ nz)).2
    exact ⟨x,by
      have n := safe _ ((T.ring i _).mpr (Or.inl rfl))
      have p := safe _ ((T.ring i _).mpr (Or.inr rfl))
      simp [Cycle.legal,free,n,p,nz,ri,ax],rfl⟩
  · rintro ⟨x,hx,rfl⟩
    simp only [Cycle.legal,free,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
      decide_eq_true_eq] at hx
    obtain ⟨⟨⟨⟨ri,nz⟩,n⟩,p⟩,ax⟩ := hx
    refine ⟨(h.2.2 i).1 ri,?_⟩
    intro y a e
    by_cases ex : ∃ j, T.v j = y
    · obtain ⟨j,rfl⟩ := ex
      have ne : r j ≠ 0 := fun z => by
        have := (h.2.2 j).1 z
        simp [e] at this
      obtain ⟨le,eq⟩ := (h.2.2 j).2 ne
      have rj := T.ci _ _ ne nz le (by omega) (Option.some.inj (eq.symm.trans e))
      rcases (T.ring i j).mp a with rfl|rfl
      · exact n rj
      · exact p rj
    · exact T.allowed t h.1 h.2.1 i x ⟨nz,ax⟩ y a (by simpa using ex) e

theorem moved {r} (h : T.Match r t) {i x} (l : Cycle.legal m r i x = true) :
    T.Match (Cycle.put r i x) (Small.put t (T.v i) (T.c x)) := by
  have a := (T.available h i _).mpr ⟨x,l,rfl⟩
  have z : Move t (Small.put t (T.v i) (T.c x)) := ⟨_,_,a,rfl⟩
  refine ⟨fun y d e => extends_move z y d (h.1 y d e),proper_move h.2.1 z,?_⟩
  intro j
  by_cases e : j = i
  · subst j
    simp only [Cycle.legal,free,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
      decide_eq_true_eq] at l
    have ne := l.1.1.1.2
    have le : x.val ≤ m := by omega
    simp [Small.put,Cycle.put,ne,le]
  · have vn : T.v i ≠ T.v j := fun b => e (T.vi _ _ b).symm
    simpa [Cycle.put,Small.put,e,vn] using h.2.2 j

theorem outside {r} (h : T.Match r t) {y d} (l : Legal t y d) (e : ∀ j, T.v j ≠ y) :
    T.Match r (Small.put t y d) := by
  have z : Move t (Small.put t y d) := ⟨_,_,l,rfl⟩
  refine ⟨fun u a g => extends_move z u a (h.1 u a g),proper_move h.2.1 z,?_⟩
  intro j
  simpa [Small.put,Ne.symm (e j)] using h.2.2 j

theorem lift {r b} (f : Forced m b r) (h : T.Match r t) : ¬ Wins b t := by
  induction f generalizing t with
  | block bl =>
    simp only [blocked,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at bl
    obtain ⟨i,_,ri,imp⟩ := bl
    refine noColour h.2.1 (T.v i) ?_ ((h.2.2 i).1 ri) _
    intro d a
    obtain ⟨x,l,_⟩ := (T.available h i d).mp a
    exact Bool.false_ne_true (imp.symm.trans (List.any_eq_true.mpr ⟨x, by simp [List.finRange]; omega, l⟩))
  | attack q _ ih =>
    simp only [moves,List.mem_flatMap,List.mem_map,List.mem_filter] at q
    obtain ⟨i,_,x,⟨_,l⟩,rfl⟩ := q
    intro w
    cases w with
    | finish full =>
      exact full _ ((T.available h i _).mpr ⟨x,l,rfl⟩).1
    | bob _ reply =>
      exact ih (T.moved h l) (reply _ ⟨_,_,(T.available h i _).mpr ⟨x,l,rfl⟩,rfl⟩)
  | defend _ _ pass ih =>
    intro w
    cases w with
    | finish full => exact pass h (.finish full)
    | alice z wt =>
      obtain ⟨y,d,l,rfl⟩ := z
      by_cases ex : ∃ j, T.v j = y
      · obtain ⟨i,rfl⟩ := ex
        obtain ⟨x,hx,rfl⟩ := (T.available h i d).mp l
        exact ih _ (List.mem_flatMap.mpr ⟨i,by simp [List.finRange]; omega,
          List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨by simp [List.finRange]; omega,hx⟩,rfl⟩⟩) (T.moved h hx) wt
      · exact pass (T.outside h l (by simpa using ex)) wt

theorem wins (p : Proper s) (n : m = 2 ∨ m = 3) (T : Trap s m) : ¬Wins false s := by
  have f : Forced m false Cycle.empty := by rcases n with rfl|rfl; exact two; exact three
  exact T.lift f ⟨fun _ _ h => h,p,fun i => by simp [Cycle.empty,T.blank]⟩
end Trap
end Small

-- Descent
namespace Small
variable {k : Nat} {s t : Board k}
theorem trans {u : Board k} (a : Ext s t) (b : Ext t u) : Ext s u :=
  fun i c h => b i c (a i c h)
theorem selfExt (s : Board k) : Ext s s := fun _ _ h => h

theorem root_ok : ∀ a, inT a (root a) ∧
    (∀ y, adj (root a) y → kind y = 1 ∨ inT a y) ∧
    ∀ l, inL a l (root a) = false := by native_decide
theorem forkL : ∀ a y, ∃ l, inL a l y = false ∧
    (∀ x, inL a l x → inT a x) := by native_decide
theorem attach : ∀ a l i,
    adj (ringV a l i) (root a) ∧ adj (ringV a l i) (root a) ∧
    (adj (ringV a l i) (satV a l) = true ↔ i ≠ 0) ∧
    (∀ j, (ringV a l i = ringV a l j → i = j) ∧
      (adj (ringV a l i) (ringV a l j) = true ↔ j = Cycle.next i ∨ j = Cycle.prev i)) ∧
    (∀ y, adj (ringV a l i) y →
     kind y = 4 ∨ kind y = 8 ∨ y = root a ∨ y = root a ∨
     y = satV a l ∨ ∃ j, ringV a l j = y) := by native_decide

structure Plan (s : Board k) (p q v x y : Fin k) : Prop where
  vx : v ≠ x
  vy : v ≠ y
  ban : ∀ t, Ext s t → Proper t → ∀ c, c = p ∨ c = q →
    (¬occurs t 1 c) ∧ c ≠ v ∧ c ≠ x ∧ c ≠ y
  sat : ∀ t, Ext s t → Proper t → ¬occurs t 1 v ∧ ¬occurs t 2 v
  keep : ∀ t, Ext s t → Proper t → ∀ c, c = x ∨ c = y ∨ c = v →
    ¬occurs t 4 c ∧ ¬occurs t 8 c
  cover : ∀ c, occurs s 4 c ∨ occurs s 8 c ∨ c = v ∨ c = x ∨ c = y ∨ c = p ∨ c = q

theorem occ_ext {r c} (e : Ext s t) (h : occurs s r c) : occurs t r c := by
  obtain ⟨i,a,b⟩ := h
  exact ⟨i,a,e i c b⟩

theorem Plan.ext {p q v x y} (h : Plan s p q v x y) (e : Ext s t) : Plan t p q v x y := by
  refine ⟨h.vx,h.vy,fun u f => h.ban u (trans e f),fun u f => h.sat u (trans e f),
    fun u f => h.keep u (trans e f),?_⟩
  intro c
  rcases h.cover c with a|a|a
  · exact .inl (occ_ext e a)
  · exact .inr (.inl (occ_ext e a))
  · exact .inr (.inr a)

theorem pair_move (w : Wins true s) (x : V) (c : Fin k) (h : Legal s x c)
    (sp : Proper s) (z : V) (e : s z = none) (ne : x ≠ z) :
    ∃ t, Move (put s x c) t ∧ Ext s t ∧ Proper t ∧ t x = some c ∧ Wins true t := by
  have m : Move s (put s x c) := ⟨x,c,h,rfl⟩
  cases w with
  | finish f => exact False.elim (f x h.1)
  | bob _ reply =>
    have rr := reply _ m
    cases rr with
    | finish f => exact False.elim (f z (by simp [put,ne,e]))
    | alice g a => exact ⟨_,g,trans (extends_move m) (extends_move g),
        proper_move (proper_move sp m) g,extends_move g _ _ (by simp [put]),a⟩
end Small

-- End
namespace Small
variable {k : Nat} {s : Board k} {p q v x y : Fin k}

theorem finalLeaf (h : Plan s p q v x y) (sp : Proper s) (a : Fin 6) (l : Fin 2)
    (r : s (root a) = some p) (b : s (root a) = some q)
    (und : hit s (inL a l) ≠ true) : ¬ Wins true s := by
  intro w
  let sat := satV a l
  have leg : Legal s sat v := by
    refine ⟨untouched und (leaf_kind a l 0).2.2.2,?_⟩
    intro j e g
    rcases sat_adj a l j e with u|u|u
    · exact (h.sat _ (selfExt s) sp).1 ⟨j,u,g⟩
    · exact (h.sat _ (selfExt s) sp).2 ⟨j,u,g⟩
    · rw [untouched und u] at g; contradiction
  let t := put s sat v
  have mv : Move s t := ⟨_,_,leg,rfl⟩
  have wt : Wins false t := by
    cases w with
    | finish f => exact False.elim (f _ leg.1)
    | bob _ f => exact f t mv
  have ext := extends_move mv
  have sv : t (satV a l) = some v := by simp [t,put,sat]
  let m := if x = y then 2 else 3
  let cols : Fin 7 → Fin k := fun j => if j.val = m then v else if j.val = 1 then x else y
  have sz : m = 2 ∨ m = 3 := by unfold m;split <;> simp
  have v1 := h.vx
  have v2 := h.vy
  suffices Nonempty (Trap t m) from this.elim fun T => Trap.wins (proper_move sp mv) sz T wt
  refine ⟨⟨ringV a l,cols,fun i j => ((attach a l i).2.2.2.1 j).1,?_,
    fun i j => ((attach a l i).2.2.2.1 j).2,?_,?_,?_⟩⟩
  · intro i j ni nj le lj eq
    unfold cols at eq
    unfold m at eq le lj
    split at eq <;> split at eq <;> grind
  · intro i
    have ne : sat ≠ ringV a l i := by
      have g := leaf_kind a l i
      unfold sat;grind
    simp [t,put,ne,untouched und (leaf_kind a l i).2.2.1]
  · intro u et pu i j hj z aa out e
    have eu := trans ext et
    have mem : cols j = x ∨ cols j = y ∨ cols j = v := by unfold cols;split <;> grind
    rcases (attach a l i).2.2.2.2 z aa with g|g|g|g|g|⟨d,g⟩
    · exact (h.keep _ eu pu _ mem).1 ⟨_,g,e⟩
    · exact (h.keep _ eu pu _ mem).2 ⟨_,g,e⟩
    · subst z
      have ne := (h.ban _ eu pu p (.inl rfl)).2
      have := eu _ _ r
      grind
    · subst z
      have ne := (h.ban _ eu pu q (.inr rfl)).2
      have := eu _ _ b
      grind
    · subst z
      have ne := (attach a l i).2.2.1.mp aa
      have lt : j.val < m := hj.2.resolve_right (fun t => ne t.1)
      have := et _ _ sv
      simp [cols,Nat.ne_of_lt lt] at e
      split at e <;> grind
    · exact out d g
  · intro i d ld
    have ct := (leaf_kind a l i).1
    have no (n) (u : n = 4 ∨ n = 8) : ¬occurs s n d := by
      rintro ⟨z,j,e⟩
      apply ld.2 z _ (ext _ _ e)
      rw [symmetric,ctl_adj z _ (by omega),ct,j]
      rcases u with rfl|rfl <;> decide
    rcases h.cover d with g|g|g|g|g|g|g
    · exact False.elim (no 4 (.inl rfl) g)
    · exact False.elim (no 8 (.inr rfl) g)
    · subst d
      have hi : i = 0 := Classical.byContradiction fun ne =>
        ld.2 _ ((attach a l i).2.2.1.mpr ne) sv
      exact ⟨⟨m,by omega⟩,⟨show (⟨m,by omega⟩ : Fin 7) ≠ 0 from fun e => by have := congrArg Fin.val e; simp at this; omega,Or.inr ⟨hi,rfl⟩⟩,by simp [cols]⟩
    · exact ⟨1,⟨by decide,.inl (by omega)⟩,by simp [cols,show 1 ≠ m by omega,g]⟩
    · by_cases eq : x = y
      · exact ⟨1,⟨by decide,.inl (by omega)⟩,by simp [cols,show 1 ≠ m by omega,g,eq]⟩
      · exact ⟨2,⟨by decide,.inl (by simp [m,eq])⟩,by simp [cols,m,eq,g]⟩
    · subst d; exact False.elim (ld.2 _ (attach a l i).1 (ext _ _ r))
    · subst d; exact False.elim (ld.2 _ (attach a l i).2.1 (ext _ _ b))
end Small

-- Tree
namespace Small
variable {k : Nat} {s : Board k} {p q v x y : Fin k}

theorem afterTwo {P Q : V → Bool} (h : hit s P ≠ true) (sub : ∀ z, Q z → P z)
    {i j c d} (a : Q i = false) (b : Q j = false) :
    hit (put (put s i c) j d) Q ≠ true := by
  unfold Ne
  rw [hitPut,hitPut,a,b]
  rintro ((g|g)|g)
  · obtain ⟨z,u,w⟩ := hit_iff.mp g
    exact h (hit_iff.mpr ⟨z,sub z u,w⟩)
  all_goals contradiction

theorem innerMove (h : Plan s p q v x y) (sp : Proper s)
    {P : V → Bool} {i c} (fresh : hit s P ≠ true) (a : P i = true)
    (ad : ∀ z, adj i z → kind z = 1 ∨ P z) (d : c = p ∨ c = q) : Legal s i c := by
  refine ⟨untouched fresh a,?_⟩
  intro z g e
  rcases ad z g with u|u
  · exact (h.ban _ (selfExt s) sp c d).1 ⟨_,u,e⟩
  rw [untouched fresh u] at e;contradiction

theorem descend (h : Plan s p p v x y) (sp : Proper s)
    (fresh : ∃ a, hit s (inT a) ≠ true) : ¬Wins true s := by
  intro w
  obtain ⟨a,na⟩ := fresh
  have r := root_ok a
  have leg := innerMove h sp na r.1 r.2.1 (.inl rfl)
  have ab := (leaf_kind a 0 0).2.2.2
  obtain ⟨t,⟨j,d,_,rfl⟩,e,pt,rt,wt⟩ := pair_move w _ _ leg sp (satV a 0)
    (untouched (fun z => na (subT z)) ab) (fun eq => by rw [←eq,r.2.2] at ab;contradiction)
  obtain ⟨i,gi,sub⟩ := forkL a j
  have nt := afterTwo (c:=p) (d:=d) na sub (r.2.2 i) gi
  exact finalLeaf (h.ext e) pt a i rt rt nt wt
end Small

-- Order
namespace Small.Control

def upd {k} (f : Fin k → Nat) (c : Fin k) (r : Nat) (y : Fin k) :=
  if y = c then f y ||| r else f y

theorem injIdx {α} {l : List α} (h : l.Nodup) {i j} (a : i < l.length) (b : j < l.length)
    (e : l[i] = l[j]) : i = j := by
  have h' := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_trichotomy i j with u|u|u
  · exact False.elim (h' i j a b u e)
  · exact u
  · exact False.elim (h' j i b a u e.symm)

theorem change_map {k} {l : List (Fin k)} (h : l.Nodup) (f : Fin k → Nat) (r i : Nat)
    (a : i < l.length) :
    l.map (upd f l[i] r) =
      (l.map f).set i (f l[i] ||| r) := by
  apply List.ext_getElem
  · simp
  · intro j p q
    have b : j < l.length := by simpa using p
    rw [List.getElem_map,List.getElem_set,List.getElem_map]
    by_cases ij : i=j
    · subst j; simp [upd]
    · have ne : l[j] ≠ l[i] := fun e => ij (injIdx h a b e.symm)
      simp [upd,ij,ne]

theorem orZero (x y : Nat) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
      have g := congrArg (fun z => Nat.testBit z i) h <;> simp at g ⊢ <;> grind
  · rintro ⟨rfl,rfl⟩; rfl
theorem has_or (x y m : Nat) : has (x ||| y) m = (has x m || has y m) := by
  apply Bool.eq_iff_iff.mpr
  simp [has,Nat.and_comm _ m,Nat.and_or_distrib_left,orZero]
  grind
theorem has_join (x a b : Nat) : has x (a ||| b) = (has x a || has x b) := by
  apply Bool.eq_iff_iff.mpr
  simp [has,Nat.and_or_distrib_left,orZero]
  grind

theorem has3 (x) : has x 3 = (has x 1 || has x 2) := has_join x 1 2
theorem has12 (x) : has x 12 = (has x 4 || has x 8) := has_join x 4 8
theorem has17 (x) : has x 17 = (has x 1 || has x 16) := has_join x 1 16
theorem has19 (x) : has x 19 = (has x 3 || has x 16) := has_join x 3 16
theorem has40 (x) : has x 40 = (has x 8 || has x 32) := has_join x 8 32
theorem has108 (x) : has x 108 = (has x 12 || (has x 32 || has x 64)) := by
  rw [←has_join];exact has_join x 12 96
end Small.Control

-- Model
namespace Small.Control
variable {k : Nat} {s : Board k} {z : S}

structure Tags (s : Board k) (f : Fin k → Nat) : Prop where
  exacts : ∀ d j, j ∈ [1,2,4,8,16,32,64] → (has (f d) j = true ↔ occurs s j d)

theorem Tags.sat {s : Board k} {f} (o : Tags s f) (d) : has (f d) 32 → occurs s 32 d :=
  (o.exacts d 32 (by decide)).mp

structure Model (s : Board k) (z : S) (f : Fin k → Nat) (l : List (Fin k)) : Prop extends Tags s f where
  cols : l.Nodup
  cover : ∀ c, c ∈ l
  cs : z.cs = l.map f
  u : z.u = room s 1
  a : z.a = room s 2
  d : z.d = room s 4
  h : z.h = room s 8
  space : Space s z.t z.g
  ok : Proper s
def Sim (s : Board k) (z : S) := ∃ f l, Model s z f l

def represents (_ : Board k) (x : V) (r : Nat) : Prop := r = kind x

theorem bits : ∀ r j : Fin 65,
    r.val ∈ [1,2,4,8,16,32,64] → j.val ∈ [1,2,4,8,16,32,64] →
    (has r.val j.val = true ↔ r.val = j.val) := by native_decide
variable {f : Fin k → Nat} {l : List (Fin k)}
theorem tag_step (h : Tags s f) (x : V) (c : Fin k) (z0 : s x = none) (r)
    (hr : represents s x r) : Tags (Small.put s x c) (upd f c r) := by
  change r = kind x at hr
  have rr : r ∈ [1,2,4,8,16,32,64] := by rw [hr];simp;exact kind_cases x
  have less : r < 65 := by simp at rr; omega
  constructor
  intro d j hj
  have jl : j < 65 := by simp at hj;omega
  have bit : has r j = true ↔ r = j := bits ⟨r,less⟩ ⟨j,jl⟩ rr hj
  have e := h.exacts d j hj
  rw [occ_put _ _ _ z0]
  unfold upd
  split <;> simp only [has_or,Bool.or_eq_true,bit,e] <;> grind

theorem advance_sim (o : Model s z f l) (b : Bool) (r i : Nat) (hi : i < l.length)
    (x : V) (hr : represents s x r) (act : Legal s x l[i])
    (sp : Space (Small.put s x l[i]) (play b z (r,i)).t (play b z (r,i)).g) :
    Sim (Small.put s x l[i]) (play b z (r,i)) := by
  let fn := upd f l[i] r
  let rel := fun c d => decide (fn c ≤ fn d)
  let ls := if r = 0 then l else l.mergeSort rel
  have pm : ls.Perm l := by unfold ls; split; exact List.Perm.refl _; exact List.mergeSort_perm _ _
  have ru (j : Nat) (m : j ∈ [1,2,4,8]) :
      room s j - (r == j).toNat = room (Small.put s x l[i]) j := by
    have e : (r == j) = (kind x == j) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      unfold represents at hr
      simp at m
      grind
    rw [e,← room_update s x l[i] act.1 j]
    omega
  refine ⟨fn,ls,tag_step o.toTags x l[i] act.1 r hr,pm.nodup_iff.mpr o.cols,
    fun c => pm.symm.subset (o.cover c),?_,?_,?_,?_,?_,sp,
    proper_move o.ok ⟨_,_,act,rfl⟩⟩
  · simp only [play,o.cs,List.getElem?_eq_getElem (show i < (l.map f).length by simpa using hi),
      Option.getD_some,List.getElem_map,ls]
    by_cases a : r = 0
    · simp [a,fn,upd]
    · have eq : (l.mergeSort rel).map fn = (l.map fn).mergeSort :=
        List.map_mergeSort (fun _ _ _ _ => rfl)
      rw [if_neg a,eq]
      simp [a,fn,change_map o.cols f r i hi]
  · simp only [play,o.u]; exact ru 1 (by decide)
  · simp only [play,o.a]; exact ru 2 (by decide)
  · simp only [play,o.d]; exact ru 4 (by decide)
  · simp only [play,o.h]; exact ru 8 (by decide)
end Small.Control

-- Legal
namespace Small.Control
variable {k : Nat} {s : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

theorem forb (p : Proper s) {x y c} (hx : s x = some c) (hy : s y = some c)
    (e : adj x y = true) : False := p _ _ _ e hx hy

theorem CT {x : V} (hx : kind x ≤ 8) (c : Fin k) :
    Legal s x c ↔ s x = none ∧ ∀ r, access (kind x) r = true → ¬occurs s r c := by
  unfold Legal occurs
  constructor
  · rintro ⟨z0,g⟩
    refine ⟨z0,?_⟩
    rintro j a ⟨y,rfl,h⟩
    exact g y ((ctl_adj x y hx).mpr a) h
  · rintro ⟨z0,g⟩
    exact ⟨z0,fun y a h => g _ ((ctl_adj x y hx).mp a) ⟨y,rfl,h⟩⟩

theorem ext_mask (o : Model s z f l) (c : Fin k) :
    (has (f c) 1 = true ↔ occurs s 1 c) ∧
    (has (f c) 2 = true ↔ occurs s 2 c) ∧
    (has (f c) 4 = true ↔ occurs s 4 c) ∧
    (has (f c) 8 = true ↔ occurs s 8 c) ∧
    (has (f c) 16 = true ↔ occurs s 16 c) :=
  ⟨o.exacts c 1 (by decide),o.exacts c 2 (by decide),o.exacts c 4 (by decide),
   o.exacts c 8 (by decide),o.exacts c 16 (by decide)⟩

theorem no_seen {r} (p : Proper s) {c} (h : occurs s r c) (hr : r ≤ 8) {j}
    (a : access r j) : ¬occurs s j c := by
  obtain ⟨x,e,g⟩ := h
  rintro ⟨y,u,v⟩
  exact forb p g v ((ctl_adj x y (by omega)).mpr (by rwa [e,u]))

theorem index (o : Model s z f l) (i) (hi : i < l.length) :
    z.cs[i]?.getD 0 = f l[i] := by
  rw [o.cs,List.getElem?_eq_getElem (by simpa using hi),List.getElem_map];rfl

theorem u_move (o : Model s z f l) {c} (h : has (f c) 108 = false)
    {x} (j : kind x = 1) (e : s x = none) : Legal s x c := by
  apply (CT (by omega) c).mpr
  refine ⟨e,?_⟩
  intro r a
  simp [access,j] at a
  rw [has108,has12] at h
  rcases a with rfl|rfl|rfl|rfl <;>
    rw [←o.exacts c _ (by decide)] <;> grind

theorem a_move (o : Model s z f l) {c} (h : has (f c) 40 = false)
    {x} (j : kind x = 2) (e : s x = none) : Legal s x c := by
  apply (CT (by omega) c).mpr
  refine ⟨e,?_⟩
  intro r a
  simp [access,j] at a
  rw [has40] at h
  rcases a with rfl|rfl <;> rw [←o.exacts c _ (by decide)] <;> grind

theorem db_move (o : Model s z f l) (x : V) (j : kind x = 4 ∨ kind x = 8) (e : s x = none) (c) :
    Legal s x c ↔ has (f c) (if kind x = 4 then 17 else 19) = false := by
  obtain ⟨a,b,_,_,d⟩ := ext_mask o c
  rw [CT (by omega),and_iff_right e]
  rcases j with j|j
  · simp [j,access,has17]; grind
  · simp [j,access,has19,has3]; grind

theorem Ucount {x : V} (e : s x = none) : 0 < room s (kind x) :=
  (room_pos _ _).mpr ⟨x,rfl,e⟩

theorem abstract_move (o : Model s z f l) {x : V} {c} (h : Legal s x c)
    (i) (hi : i < l.length) (hc : l[i] = c)
    (r : Nat) (hr : represents s x r) :
    legal false z (r,i) = true := by
  have zc : i < z.cs.length := by simpa [o.cs] using hi
  have size := Ucount h.1
  have jf := index o i hi
  rw [hc,List.getElem?_eq_getElem zc,Option.getD_some] at jf
  have no (j) (g : j ≤ 8) (a : access j (kind x)) : ¬occurs s j c := by
    rintro ⟨y,e,v⟩
    exact h.2 y (by rw [symmetric];exact (ctl_adj y x (by omega)).mpr (by rwa [e])) v
  have nh (j) (e : kind x ≤ 8) (a : access (kind x) j) := ((CT e c).mp h).2 j a
  obtain ⟨a,b,d,f8,t⟩ := ext_mask o c
  have ss := o.exacts c 32 (by decide)
  have ii := o.exacts c 64 (by decide)
  change r = kind x at hr
  subst r
  rcases kind_cases x with j|j|j|j|j|j|j <;> rw [j] at size ⊢
  · have e4 := nh 4 (by omega) (by rw [j];decide)
    have e8 := nh 8 (by omega) (by rw [j];decide)
    have e32 := nh 32 (by omega) (by rw [j];decide)
    have e64 := nh 64 (by omega) (by rw [j];decide)
    simp [legal,zc,jf,has108,has12,o.u,size]; grind
  · have e8 := nh 8 (by omega) (by rw [j];decide)
    have e32 := nh 32 (by omega) (by rw [j];decide)
    simp [legal,zc,jf,has40,o.a,size]; grind
  · have hh := (db_move o x (.inl j) h.1 c).mp h
    simpa [legal,zc,jf,j,o.d,size] using hh
  · have hh := (db_move o x (.inr j) h.1 c).mp h
    simpa [legal,zc,jf,j,o.h,size] using hh
  · have e4 := no 4 (by decide) (by rw [j];decide)
    have e8 := no 8 (by decide) (by rw [j];decide)
    simp [legal,zc,jf,has12]; grind
  · have e1 := no 1 (by decide) (by rw [j];decide)
    have e2 := no 2 (by decide) (by rw [j];decide)
    simp [legal,zc,jf,has3]; grind
  · have e1 := no 1 (by decide) (by rw [j];decide)
    simp [legal,zc,jf];grind
end Small.Control

-- Sim
namespace Small.Control
variable {k : Nat} {s t : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

theorem alice_move (o : Sim s z) (h : Move s t) : ∃ q ∈ replies z, Sim t q := by
  obtain ⟨f,l,o⟩ := o
  obtain ⟨x,c,h,rfl⟩ := h
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (o.cover c)
  have hx := kind_cases x
  have hh := abstract_move o h i hi rfl (kind x) rfl
  have ri : i < z.cs.length := by simpa [o.cs] using hi
  refine ⟨play false z (kind x,i),?_,advance_sim o false _ i hi x rfl h ?_⟩
  · apply List.mem_map.mpr
    have rr : kind x ∈ [1,2,4,8,16,32,64] := by simp;exact hx
    exact ⟨(kind x,i),List.mem_filter.mpr ⟨List.mem_cons.mpr (.inr
      (List.mem_flatMap.mpr ⟨_,rr,List.mem_map.mpr ⟨i,List.mem_range.mpr ri,rfl⟩⟩)),hh⟩,rfl⟩
  · have hc := ctl_step o.space x l[i]
    have hn := any_step o.space x l[i]
    rcases hx with a|a|a|a|a|a|a <;> simp [a,play] at * <;> first | exact hn | exact hc

theorem pickCore (o : Model s z f l) (a : Fin 6) (e : hit s (inT a) ≠ true)
    {c} (b : has (f c) 12 = false) (j : Fin 2) (i : Fin 6) :
    Legal s (ringV a j i) c := by
  have hl := (leaf_kind a j i).2.2.1
  simp only [inL,Bool.and_eq_true] at hl
  refine ⟨untouched e hl.1.1,?_⟩
  intro y adjy h
  rw [has12] at b
  rcases ring_adj a j i y adjy with v|v|v
  · have := (o.exacts c 4 (by decide)).mpr ⟨y,v,h⟩;grind
  · have := (o.exacts c 8 (by decide)).mpr ⟨y,v,h⟩;grind
  · rw [untouched e v] at h; contradiction

theorem pickSat (o : Model s z f l) {c} (b : has (f c) 3 = false)
    (a : Fin 6) (j : Fin 2) (e : hit s (inL a j) ≠ true) :
    Legal s (satV a j) c := by
  refine ⟨untouched e (leaf_kind a j 0).2.2.2,?_⟩
  intro y adjy h
  rw [has3] at b
  rcases sat_adj a j y adjy with v|v|v
  · have := (o.exacts c 1 (by decide)).mpr ⟨y,v,h⟩;grind
  · have := (o.exacts c 2 (by decide)).mpr ⟨y,v,h⟩;grind
  · rw [untouched e v] at h; contradiction

theorem bob_move (sim : Sim s z) {m} (ok : legal true z m = true) :
    ∃ t, Move s t ∧ Sim t (play true z m) := by
  obtain ⟨f,l,o⟩ := sim
  obtain ⟨r,i⟩ := m
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨lt,h⟩ := ok
  have hi : i < l.length := by simpa [o.cs] using lt
  rw [index o i hi] at h
  have ctr (r : Nat) (hr : r ∈ [1,2,4,8]) (vac : 0 < room s r)
      (able : ∀ x, kind x = r → s x = none → Legal s x l[i]) :
      ∃ t, Move s t ∧ Sim t (play true z (r,i)) := by
    obtain ⟨x,j,e⟩ := (room_pos _ _).mp vac
    have act := able x j e
    simp at hr
    refine ⟨_,⟨_,_,act,rfl⟩,advance_sim o true r i hi x j.symm act ?_⟩
    have hs := ctl_step o.space x l[i] (by omega)
    rcases hr with rfl|rfl|rfl|rfl <;> exact hs
  split at h <;> simp at h
  · exact ctr 1 (by decide) (o.u ▸ h.1) (fun x j e => u_move o h.2 j e)
  · exact ctr 2 (by decide) (o.a ▸ h.1) (fun x j e => a_move o h.2 j e)
  · exact ctr 4 (by decide) (o.d ▸ h.1) (fun x j e =>
      (db_move o x (.inl j) e _).mpr (by simpa [j] using h.2))
  · exact ctr 8 (by decide) (o.h ▸ h.1) (fun x j e =>
      (db_move o x (.inr j) e _).mpr (by simpa [j] using h.2))
  · obtain ⟨a,e⟩ := freshT o.space h.2
    have act := pickCore o a e h.1 0 0
    exact ⟨_,⟨_,_,act,rfl⟩,advance_sim o true 16 i hi _
      (leaf_kind a 0 0).1.symm act (any_step o.space _ _)⟩
  · by_cases cap : z.t+z.g < 2*max 1 z.t
    · obtain ⟨a,j,e,he⟩ := freshL o.space (by omega) cap
      have act := pickSat o h.1 a j e
      refine ⟨_,⟨_,_,act,rfl⟩,advance_sim o true 32 i hi _ (leaf_kind a j 0).2.1.symm act ?_⟩
      have hs := sat_step o.space a j l[i] he
      by_cases u : 0 < z.t
      · rw [Nat.max_eq_right u] at cap
        simpa [play,u,Nat.max_eq_right u,cap] using hs
      have zz : z.t = 0 := by omega
      simpa [play,zz] using hs
    obtain ⟨a,fr⟩ := freshT o.space h.2
    have e : hit s (inL a 0) ≠ true := fun q => fr (subT q)
    have act := pickSat o h.1 a 0 e
    have bad : ¬ z.t+z.g < 2*z.t := by omega
    refine ⟨_,⟨_,_,act,rfl⟩,advance_sim o true 32 i hi _ (leaf_kind a 0 0).2.1.symm act ?_⟩
    simpa [play,bad] using any_step o.space (satV a 0) l[i]
end Small.Control

-- Masks
namespace Small.Control
variable {k : Nat} {s t : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}
theorem frozen {j c} (a : room s j = 0) (e : Ext s t) (h : occurs t j c) : occurs s j c := by
  obtain ⟨x,b,d⟩ := h
  cases g : s x with
  | none => have := (room_pos s j).mpr ⟨x,b,g⟩;omega
  | some u =>
    have := e _ _ g
    rw [d] at this
    exact ⟨x,b,by rw [g,Option.some.inj this]⟩

theorem sealU (o : Model s z f l) {c} (a : has (f c) 108 = true) (e : Ext s t)
    (pt : Proper t) : ¬occurs t 1 c := by
  intro u
  have n := fun {j : Nat} => @no_seen _ _ 1 pt c u (by decide) j
  rw [has108,has12,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true] at a
  rcases a with (a|a)|a|a
  · exact n (j:=4) (by decide) (occ_ext e ((o.exacts c 4 (by decide)).mp a))
  · exact n (j:=8) (by decide) (occ_ext e ((o.exacts c 8 (by decide)).mp a))
  · exact n (j:=32) (by decide) (occ_ext e (o.sat c a))

  · exact n (j:=64) (by decide) (occ_ext e ((o.exacts c 64 (by decide)).mp a))

theorem sealSat {c} (a : occurs s 32 c) (e : Ext s t) (pt : Proper t) :
    ¬occurs t 1 c ∧ ¬occurs t 2 c :=
  ⟨fun u => no_seen pt u (by decide) (j:=32) (by decide) (occ_ext e a),
   fun u => no_seen pt u (by decide) (j:=32) (by decide) (occ_ext e a)⟩

def idx (o : Model s z f l) (i : Nat) (hi : i < z.cs.length) : Fin k :=
  l[i]'(by simpa [o.cs] using hi)

theorem atIdx (o : Model s z f l) (i : Nat) (hi : i < z.cs.length) :
    code z i = f (idx o i hi) := index o i (by simpa [o.cs] using hi)

theorem apart (o : Model s z f l) {i j} {a : i < z.cs.length} {b : j < z.cs.length}
    (ne : i ≠ j) : idx o i a ≠ idx o j b :=
  fun e => ne (injIdx o.cols (by simpa [o.cs] using a) (by simpa [o.cs] using b) e)

theorem protectK (o : Model s z f l) (h : z.h = 0) (i) (hi : i < z.cs.length)
    (g : keep z i = true) (e : Ext s t) (pt : Proper t) :
    ¬occurs t 4 (idx o i hi) ∧ ¬occurs t 8 (idx o i hi) := by
  simp only [keep,atIdx o i hi,has12,has17,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',Bool.or_eq_false_iff,beq_iff_eq] at g
  obtain ⟨a,b,d,h8,r⟩ := ext_mask o (idx o i hi)
  rw [o.h] at h
  refine ⟨fun u => ?_,fun w => Bool.false_ne_true (g.1.2.symm.trans (h8.mpr (frozen h e w)))⟩
  rcases g.2 with g'|g'|g'
  · rw [o.d] at g'
    exact Bool.false_ne_true (g.1.1.symm.trans (d.mpr (frozen g' e u)))
  · exact no_seen pt u (by decide) (j:=1) (by decide) (occ_ext e (a.mp g'))
  · exact no_seen pt u (by decide) (j:=16) (by decide) (occ_ext e (r.mp g'))

theorem protectR (o : Model s z f l) (i) (hi : i < z.cs.length)
    (g : removable z i = true) (e : Ext s t) (pt : Proper t) : ¬occurs t 1 (idx o i hi) := by
  simp only [removable,atIdx o i hi,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',beq_iff_eq] at g
  rcases g.2 with a|a
  · rw [o.u] at a
    intro w
    have := (o.exacts _ 1 (by decide)).mpr (frozen a e w)
    grind
  exact sealU o a e pt
end Small.Control

-- Dead
namespace Small.Control
variable {k : Nat} {s t : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

theorem noRoom (o : Model s z f l) (g : blocked z = true) (b) : ¬ Wins b s := by
  simp only [blocked,empty,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,o.u,o.d,o.h] at g
  have mem (c) : f c ∈ z.cs := by rw [o.cs];exact List.mem_map.mpr ⟨_,o.cover c,rfl⟩
  rcases g with (⟨a,h⟩|⟨a,h⟩)|⟨a,h⟩
  · obtain ⟨x,j,e⟩ := (room_pos _ _).mp a
    refine noColour o.ok x (fun c leg => ?_) e b
    have m : Move s (put s x c) := ⟨_,_,leg,rfl⟩
    exact sealU o (h _ (mem c)) (extends_move m) (proper_move o.ok m) ⟨_,j,by simp [put]⟩
  · obtain ⟨x,j,e⟩ := (room_pos _ _).mp a
    refine noColour o.ok x (fun c leg => ?_) e b
    have := (db_move o x (.inl j) e c).mp leg
    simp [j,h _ (mem c)] at this
  · obtain ⟨x,j,e⟩ := (room_pos _ _).mp a
    refine noColour o.ok x (fun c leg => ?_) e b
    have := (db_move o x (.inr j) e c).mp leg
    simp [j,h _ (mem c)] at this

theorem single (o : Model s z f l) (m : Nat)
    (g : (z.cs.filter (fun x => !has x m)).length ≤ 1) {c d}
    (a : has (f c) m = false) (b : has (f d) m = false) : c = d := by
  let u := l.filter (fun i => !has (f i) m)
  have mc : c ∈ u := List.mem_filter.mpr ⟨o.cover c,by simp [a]⟩
  have md : d ∈ u := List.mem_filter.mpr ⟨o.cover d,by simp [b]⟩
  have len : u.length ≤ 1 := by simpa [o.cs,List.filter_map,u,Function.comp_def] using g
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mc
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem md
  have : i = j := by omega
  subst j; rfl

theorem oneCore (o : Model s z f l) (lt : z.t < 6)
    (g : (z.cs.filter (fun x => !has x 12)).length ≤ 1) : ¬ Wins true s := by
  intro w
  obtain ⟨a,fr⟩ := freshT o.space lt
  obtain ⟨t,e,ft,pt⟩ := completion w o.ok
  have get (i) : ∃ c, t (ringV a 0 i) = some c ∧ has (f c) 12 = false := by
    let x := ringV a 0 i
    have j : kind x = 16 := (leaf_kind a 0 i).1
    obtain ⟨c,h⟩ := Option.ne_none_iff_exists'.mp (ft x)
    refine ⟨c,h,?_⟩
    rw [has12,Bool.or_eq_false_iff]
    constructor <;> apply Bool.eq_false_iff.mpr <;> intro u
    · exact no_seen pt (occ_ext e ((o.exacts c 4 (by decide)).mp u)) (by decide)
        (j:=16) (by decide) ⟨x,j,h⟩
    · exact no_seen pt (occ_ext e ((o.exacts c 8 (by decide)).mp u)) (by decide)
        (j:=16) (by decide) ⟨x,j,h⟩
  obtain ⟨c,h,fc⟩ := get 0
  obtain ⟨d,i,fd⟩ := get 1
  have : c = d := single o _ g fc fd
  subst d
  have adj01 : ∀ a, adj (ringV a 0 0) (ringV a 0 1) := by native_decide
  exact pt _ _ _ (adj01 a) h i

theorem lastDB (o : Model s z f l) (lt : z.t < 6) {x}
    (j : kind x = 4 ∨ kind x = 8) (e : s x = none)
    (g : finish z (if kind x = 4 then 17 else 19)) : ¬ Wins true s := by
  let m := if kind x = 4 then 17 else 19
  obtain ⟨a,fr⟩ := freshT o.space lt
  unfold finish at g
  split at g
  next u eq =>
    have mem : u ∈ z.cs.filter (fun x => !has x m) := by rw [show z.cs.filter (fun x => !has x m) = [u] from eq];simp
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp (o.cs ▸ (List.mem_filter.mp mem).1 : u ∈ l.map f)
    have ok := (show has (f c) 12 = false by simpa using g)
    have act := pickCore o a fr ok 0 0
    let y := ringV a 0 0
    have yk : kind y = 16 := (leaf_kind a 0 0).1
    have edge : adj x y := (ctl_adj x y (by omega)).mpr (by rw [yk];rcases j with h|h <;> rw [h] <;> decide)
    have mv : Move s (put s y c) := ⟨_,_,act,rfl⟩
    intro w
    cases w with
    | finish h => exact h x e
    | bob _ h =>
      refine noColour (proper_move o.ok mv) x (fun d ld => ?_) (by simp [put,show y ≠ x by intro q;rw [q] at yk;omega,e]) false (h _ mv)
      have ld0 : Legal s x d := ⟨e,fun i a b => ld.2 i a (extends_move mv _ _ b)⟩
      have fc : has (f c) m = false := by simpa using (List.mem_filter.mp mem).2
      have cd := single o m (by change (List.filter _ _).length ≤ _;simp [m,eq]) fc ((db_move o x j e d).mp ld0)
      subst d
      exact ld.2 _ edge (by simp [put])
  next => contradiction
end Small.Control

-- Reserve
namespace Small.Control
variable {k : Nat} {s t : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

theorem reserve (o : Model s z f l) (lt : z.t < 6) {c}
    (g : has (f c) 3 = false)
    (cond : (z.u = 0 ∧ z.a = 0) ∨ has (f c) 32 = true ∨
      z.t+z.g < 2 * max 1 z.t ∧ max 1 z.t + 1 < 6 ∨ z.t+2 < 6)
    (w : Wins true s) :
    ∃ t, Ext s t ∧ Proper t ∧ Wins true t ∧ (∃ a, hit t (inT a) ≠ true) ∧
      ∀ u, Ext t u → Proper u → ¬occurs u 1 c ∧ ¬occurs u 2 c := by
  rcases cond with ⟨a,b⟩|h|caseL
  · refine ⟨s,selfExt s,o.ok,w,freshT o.space lt,?_⟩
    rw [o.u] at a; rw [o.a] at b
    rw [has3,Bool.or_eq_false_iff] at g
    intro u e _
    constructor
    · intro q
      exact Bool.false_ne_true (g.1.symm.trans ((o.exacts _ 1 (by decide)).mpr (frozen a e q)))
    · intro q
      exact Bool.false_ne_true (g.2.symm.trans ((o.exacts _ 2 (by decide)).mpr (frozen b e q)))
  · exact ⟨s,selfExt s,o.ok,w,freshT o.space lt,fun _ => sealSat (o.sat c h)⟩
  rcases caseL with ⟨a,b⟩|small
  case inr =>
    obtain ⟨i,fr⟩ := freshT o.space lt
    have act := pickSat o g i 0 (fun q => fr (subT q))
    have v := leaf_kind i 0 0
    have ne : satV i 0 ≠ ringV i 0 0 := by grind
    obtain ⟨_,⟨u,d,_,rfl⟩,e,pt,r,wt⟩ := pair_move w _ _ act o.ok (ringV i 0 0)
      (untouched (fun q => fr (subT q)) v.2.2.1) ne
    exact ⟨_,e,pt,wt,freshT (any_step (any_step o.space _ _) u d) small,
      fun _ => sealSat ⟨_,v.2.1,r⟩⟩
  obtain ⟨i,j,fr,lo⟩ := freshL o.space (by omega) a
  have act := pickSat o g i j fr
  have v := leaf_kind i j 0
  have ne : satV i j ≠ ringV i j 0 := by grind
  obtain ⟨_,⟨u,d,_,rfl⟩,e,pt,r,wt⟩ := pair_move w _ _ act o.ok (ringV i j 0)
    (untouched fr v.2.2.1) ne
  exact ⟨_,e,pt,wt,freshT (any_step (sat_step o.space i j c lo) u d) b,
    fun _ => sealSat ⟨_,v.2.1,r⟩⟩

theorem planned (o : Model s z f l) (lt : z.t < 6) {v x y p}
    (h : checkPlan z v x y p p = true) : ¬Wins true s := by
  simp only [checkPlan,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
    Bool.not_eq_true',decide_eq_true_eq,List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hv,hx⟩,hy⟩,hp⟩,hq⟩,⟨⟨⟨hh,vx⟩,vy⟩,w3⟩⟩,cond⟩,
    ⟨⟨kv,kx⟩,ky⟩⟩,⟨⟨⟨⟨⟨⟨⟨rp,rq⟩,px⟩,py⟩,pv⟩,qx⟩,qy⟩,qv⟩⟩,cov⟩
  rw [atIdx o v hv] at w3 cond
  intro w
  obtain ⟨t,e,pt,wt,fr,sv⟩ := reserve o lt w3 (or_assoc.mp cond) w
  suffices Plan t (idx o p hp) (idx o p hq) (idx o v hv) (idx o x hx) (idx o y hy) from
    descend this pt fr wt
  refine ⟨apart o vx,apart o vy,?_,sv,?_,?_⟩
  · rintro u et pu d (rfl|rfl)
    · exact ⟨protectR o p hp rp (trans e et) pu,apart o pv,apart o px,apart o py⟩
    · exact ⟨protectR o p hq rq (trans e et) pu,apart o qv,apart o qx,apart o qy⟩
  · rintro u et pu d (rfl|rfl|rfl)
    · exact protectK o hh x hx kx (trans e et) pu
    · exact protectK o hh y hy ky (trans e et) pu
    · exact protectK o hh v hv kv (trans e et) pu
  intro c
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (o.cover c)
  have le : i < z.cs.length := by simpa [o.cs] using hi
  have g := cov i (List.mem_range.mpr le)
  rw [atIdx o i le,has12,Bool.or_eq_true] at g
  rcases g with (((((u|u)|rfl)|rfl)|rfl)|rfl)|rfl
  · exact .inl (occ_ext e ((o.exacts _ 4 (by decide)).mp u))
  · exact .inr (.inl (occ_ext e ((o.exacts _ 8 (by decide)).mp u)))
  all_goals simp [idx]

theorem useTree (o : Model s z f l) (lt : z.t < 6) (g : treeExit z) : ¬ Wins true s := by
  simp only [treeExit,List.any_eq_true] at g
  obtain ⟨_,_,r⟩ := g
  exact planned o lt r
end Small.Control

-- Bob
namespace Small.Control
variable {k : Nat} {s t : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

theorem ending (sim : Sim s z) (g : blocked z || exitOK z) : ¬Wins true s := by
  obtain ⟨_,_,o⟩ := sim
  rcases Bool.or_eq_true_iff.mp g with h|h
  · exact noRoom o h _
  simp only [exitOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨lt,g⟩ := h
  rcases g with ((a|⟨a,b⟩)|⟨a,b⟩)|a
  · exact oneCore o lt a
  · rw [o.d] at a
    obtain ⟨x,j,e⟩ := (room_pos _ _).mp a
    exact lastDB o lt (.inl j) e (by simpa [j] using b)
  · rw [o.h] at a
    obtain ⟨x,j,e⟩ := (room_pos _ _).mp a
    exact lastDB o lt (.inr j) e (by simpa [j] using b)
  · exact useTree o lt a

theorem lifting (fr : Forces z) (sim : Sim s z) : ¬Wins true s := by
  induction fr generalizing s with
  | immediate g => exact ending sim g
  | kill leg bl =>
    obtain ⟨t,m,_,_,o⟩ := bob_move sim leg
    intro w
    cases w with
    | finish h => obtain ⟨_,_,a,_⟩ := m;exact h _ a.1
    | bob _ rep => exact noRoom o bl _ (rep t m)
  | step leg lt _ ih =>
    obtain ⟨t,m,ot⟩ := bob_move sim leg
    intro w
    cases w with
    | finish h => obtain ⟨_,_,a,_⟩ := m;exact h _ a.1
    | bob _ rep =>
      cases rep t m with
      | finish ft =>
        obtain ⟨_,_,o⟩ := ot
        obtain ⟨a,fr⟩ := freshT o.space lt
        exact ft _ (untouched fr (root_ok a).1)
      | alice mv r =>
        obtain ⟨q,hq,u⟩ := alice_move ot mv
        exact ih q hq u r

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem init (k) (nd : (List.finRange k).Nodup) : Sim (k:=k) (fun _ => none) (start k) := by
  refine ⟨fun _ => 0,List.finRange k,⟨⟨?_⟩,nd,range_mem,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simp [occurs,has]
  · simp [start,List.map_const']
  · simp only [start,room,Option.isNone_none,Bool.and_true]; native_decide
  · simp only [start,room,Option.isNone_none,Bool.and_true]; native_decide
  · simp only [start,room,Option.isNone_none,Bool.and_true]; native_decide
  · simp only [start,room,Option.isNone_none,Bool.and_true]; native_decide
  · simp [Space,used,touched,hit,start]
  · simp [Proper]

theorem negative (k) (nd : (List.finRange k).Nodup)
    (book : ∀ u ∈ replies (start k), Forces u) : ¬Alice k := by
  intro w
  cases w with
  | finish f => exact f 0 rfl
  | alice m wt =>
    obtain ⟨z,h,u⟩ := alice_move (init k nd) m
    exact lifting (book _ h) u wt

theorem losses : (¬Alice 5) ∧ (¬Alice 6) :=
  ⟨negative 5 (by decide) control5,negative 6 (by decide) control6⟩
#print axioms losses
end Small.Control

-- Main
namespace Small

-- Natural stopping rule for Bob, independent of the negated Alice predicate.
variable {k : Nat}
def Blocked (s : Board k) := ∃ x, s x = none ∧ ∀ c, ¬Legal s x c
inductive BobWins : Bool → Board k → Prop
  | blocked {s b} : Blocked s → BobWins b s
  | bob {s t} : ¬Blocked s → Move s t → BobWins false t → BobWins true s
  | alice {s} : ¬Blocked s → (∃ t, Move s t) →
      (∀ t, Move s t → BobWins true t) → BobWins false s

theorem determinacy {s : Board k} {b} (w : ¬Wins b s) : BobWins b s := by
  suffices ∀ n (s : Board k), blanks s < n → ∀ b, ¬Wins b s → BobWins b s from
    this _ _ (Nat.lt_succ_self _) _ w
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro u le d g
    by_cases z : Blocked u
    · exact .blocked z
    have nonfull : ¬Full u := fun h => g (.finish h)
    obtain ⟨x,e⟩ := Classical.not_forall.mp nonfull
    have mv : ∃ t, Move u t := by
      apply Classical.byContradiction
      intro no
      exact z ⟨x,Classical.byContradiction e,fun c a => no ⟨_,_,_,a,rfl⟩⟩
    have step (t) (m : Move u t) : blanks t < n := by
      obtain ⟨i,c,l,rfl⟩ := m
      have := blanks_update u i c l.1;omega
    cases d
    · exact .alice z mv (fun t m => ih _ (step t m) _ (fun w => g (.alice m w)))
    · have choice : ∃ t, Move u t ∧ ¬Wins false t := by
        apply Classical.byContradiction
        intro bad
        exact g (.bob mv fun t m => Classical.byContradiction fun h => bad ⟨t,m,h⟩)
      obtain ⟨t,m,a⟩ := choice
      exact .bob z m (ih _ (step t m) _ a)

def Bob (k : Nat) := @BobWins k false (fun _ => none)

theorem obstruction : (edges = fileEdges ∧ edges.length = 530) ∧ Bob 5 ∧ Bob 6 :=
  ⟨edge_check,determinacy Control.losses.1,determinacy Control.losses.2⟩
#print axioms obstruction
end Small
