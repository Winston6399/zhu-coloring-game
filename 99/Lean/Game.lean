import Lean.Graph
import Lean.Cycle

namespace Zhu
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

theorem small (k : Nat) (h : k < 3) : ¬ Alice k := by
  intro w
  obtain ⟨t,_,f,p⟩ := completion w (by intro i j c _ e; contradiction)
  let c := fun i => (t i).get (Option.isSome_iff_ne_none.mpr (f i))
  have eq : ∀ i, t i = some (c i) := fun i => (Option.some_get _).symm
  apply lower k h c
  intro i j a e
  exact p i j _ a (eq i) (by rw [e]; exact eq j)

-- An exact semantic target. The graph is fixed at Zhu.adj.
def Target := Alice 6 ∧ (∀ k, k < 6 → ¬ Alice k) ∧ ¬ Alice 7
end Zhu
