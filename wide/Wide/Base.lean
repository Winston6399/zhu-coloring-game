import Std

namespace Wide.Cycle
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

theorem four : Forced 4 false empty := check 4 6 false empty (by native_decide)
theorem three : Forced 3 false empty := check 3 6 false empty (by native_decide)
end Wide.Cycle

namespace Wide
def access (j r : Nat) : Bool :=
  match j with
  | 1 => r == 8 || r == 32
  | 2 => r == 8 || r == 32
  | 4 => r == 16
  | 8 => r == 1 || r == 2 || r == 16
  | _ => false
-- The first seven trees and two sampled leaves of each tree are named.
-- No upper bound is assumed for the total order of the graph.
class Layout where
  n : Nat
  kind : Fin n → Nat
  adj : Fin n → Fin n → Bool
  symmetric : ∀ x y, adj x y = adj y x
  loopless : ∀ x, adj x x = false
  kind_cases : ∀ x, kind x = 1 ∨ kind x = 2 ∨ kind x = 4 ∨ kind x = 8 ∨
    kind x = 16 ∨ kind x = 32 ∨ kind x = 64
  ctl_adj : ∀ x y, kind x ≤ 8 → access (kind x) (kind y) = true → adj x y = true
  hub : ∀ x y, kind x = 8 → adj x y = true → access (kind x) (kind y) = true
  hb : (List.finRange n).countP (fun x => decide (kind x = 8)) = 1
  inT : Fin 7 → Fin n → Bool
  inL : Fin 7 → Fin 2 → Fin n → Bool
  outsideT : ∀ x, kind x ≤ 8 → ∀ a, inT a x = false
  onlyT : ∀ x i j, inT i x → inT j x → i=j
  uniq : ∀ x a b l m, inL a l x → inL b m x → a=b ∧ l=m
  subset : ∀ a l x, inL a l x → inT a x
  ringV : Fin 7 → Fin 2 → Fin 6 → Fin n
  satV : Fin 7 → Fin 2 → Fin n
  leaf_kind : ∀ a l i, kind (ringV a l i) = 16 ∧ kind (satV a l) = 32 ∧
    inL a l (ringV a l i) = true ∧ inL a l (satV a l) = true
  sat_adj : ∀ a l y, adj (satV a l) y = true →
    kind y = 1 ∨ kind y = 2 ∨ inL a l y = true
  ring_adj : ∀ a l y, adj (ringV a l 0) y = true →
    kind y = 4 ∨ kind y = 8 ∨ inT a y = true
  adj01 : ∀ a, adj (ringV a 0 0) (ringV a 0 1)
export Layout (kind adj symmetric loopless kind_cases ctl_adj inT inL outsideT onlyT ringV satV leaf_kind sat_adj ring_adj adj01)
variable [G : Layout]
abbrev V := Fin G.n
def vertices := List.finRange G.n
-- An extra satellite seeing any slot must see both adjacent slots 1 and 2.
structure Tip (P : V → Bool) (An : V → Prop) where
  rim : Fin 6 → V
  moon : V
  inside : ∀ i, kind (rim i) = 16 ∧ kind moon = 32 ∧ P (rim i) ∧ P moon
  near : ∀ y, adj moon y → kind y = 1 ∨ kind y = 2 ∨ P y
  attached : ∀ i, (∃ z, An z ∧ adj (rim i) z) ∧
    (∀ z, kind z = 32 → adj (rim i) z → i ≠ 0 ∧
      adj (rim 1) z ∧ adj (rim 2) z) ∧
    (adj (rim i) moon = true ↔ i ≠ 0) ∧
    (∀ j, (rim i = rim j → i = j) ∧
      (adj (rim i) (rim j) = true ↔ j = Cycle.next i ∨ j = Cycle.prev i)) ∧
    (∀ y, adj (rim i) y →
     kind y = 4 ∨ kind y = 8 ∨ An y ∨ kind y = 32 ∨ ∃ j, rim j = y)

inductive Route : (V → Bool) → (V → Prop) → Prop
  | leaf {P An} : Tip P An → Route P An
  | fork {P An} (z r : V) (Q : V → V → Bool) :
      P z → P r → z ≠ r → (∀ y, adj z y → kind y = 1 ∨ P y) →
      (∀ y, Q y z = false ∧ Q y y = false ∧ ∀ x, Q y x → P x) →
      (∀ y, Route (Q y) (fun u => u = z ∨ An u)) → Route P An

def Forest := ∀ a, Route (inT a) (fun _ => False)
end Wide

namespace Wide
variable [G : Layout]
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

def Alice (k : Nat) := @Wins G k false (fun _ => none)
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

variable {k : Nat}
def occurs (s : Board k) (j : Nat) (c : Fin k) := ∃ x, kind x = j ∧ s x = some c
def room (s : Board k) (j : Nat) :=
  vertices.countP (fun x => decide (kind x = j) && (s x).isNone)
def blanks (s : Board k) := vertices.countP (fun x => (s x).isNone)
theorem memV (x : V) : x ∈ vertices := by
  unfold vertices List.finRange
  exact List.mem_ofFn.mpr ⟨x,rfl⟩
theorem nv : vertices.Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj h e
  simp [vertices,List.getElem_finRange] at e
  omega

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
end Wide
