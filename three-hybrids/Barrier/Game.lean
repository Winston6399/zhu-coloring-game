import Barrier.Graph
import Barrier.Cycle

namespace Zhu
abbrev Board (g : Layout) (k : Nat) := V g → Option (Fin k)
variable {g : Layout} {k : Nat}

def put (s : Board g k) (x : V g) (c : Fin k) : Board g k :=
  fun y => if x = y then some c else s y
def Legal (s : Board g k) (x : V g) (c : Fin k) : Prop :=
  s x = none ∧ ∀ y, adj x y = true → s y ≠ some c
def Full (s : Board g k) : Prop := ∀ x, s x ≠ none
def Move (s t : Board g k) : Prop := ∃ x c, Legal s x c ∧ t = put s x c

-- true denotes Bob to move. Blocks may be left until no move remains.
inductive Wins : Bool → Board g k → Prop
  | finish {b s} : Full s → Wins b s
  | alice {s t} : Move s t → Wins true t → Wins false s
  | bob {s} : (∃ t, Move s t) → (∀ t, Move s t → Wins false t) → Wins true s

def Alice (g : Layout) (k : Nat) := @Wins g k false (fun _ => none)
def Ext (s t : Board g k) := ∀ i c, s i = some c → t i = some c
def Proper (s : Board g k) := ∀ i j c, adj i j = true → s i = some c → s j ≠ some c

theorem extends_move {s t : Board g k} (m : Move s t) : Ext s t := by
  obtain ⟨x,c,⟨z,_⟩,rfl⟩ := m
  intro i a h
  simp [put, show x ≠ i by intro e; rw [← e,z] at h; contradiction,h]

theorem proper_move {s t : Board g k} (p : Proper s) (m : Move s t) : Proper t := by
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

theorem completion {s : Board g k} {b} (win : Wins b s) (p : Proper s) :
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

theorem noColour {s : Board g k} (p : Proper s) (x : V g) (h : ∀ c, ¬Legal s x c)
    (z : s x = none) (b) : ¬ Wins b s := by
  intro w
  obtain ⟨t,e,f,q⟩ := completion w p
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp (f x)
  exact h c ⟨z,fun y a g => q x y c a hc (e y c g)⟩

def room (s : Board g k) (j : Nat) :=
  (List.finRange 68).countP (fun x => decide (role x = j) && (s (.core x)).isNone)

theorem memfin {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  unfold List.finRange
  exact List.mem_ofFn.mpr ⟨i,rfl⟩
theorem room_pos (s : Board g k) (j : Nat) :
    0 < room s j ↔ ∃ x : Core, role x = j ∧ s (.core x) = none := by
  simp [room,List.countP_pos_iff,memfin]

theorem count_change (l : List Core) (x : Core) (h : l.Nodup) (m : x ∈ l)
    (p q : Core → Bool) (e : ∀ y, x ≠ y → p y = q y) :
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


theorem room_update (s : Board g k) (x : V g) (c : Fin k) (z : s x = none) (j : Nat) (hj : 0 < j) :
    room (put s x c) j + (kind x == j).toNat = room s j := by
  cases x with
  | out x => simp [room,put,kind,show 0 ≠ j by omega]
  | core x =>
    have := count_change (List.finRange 68) x (by native_decide) (memfin x)
      (fun y => decide (role y = j) && (s (.core y)).isNone)
      (fun y => decide (role y = j) && (put s (.core x) c (.core y)).isNone)
      (by intro y ne; simp [put,ne])
    simpa [room,put,z,kind] using this.symm

theorem trans {s t u : Board g k} (a : Ext s t) (b : Ext t u) : Ext s u :=
  fun i c h => b i c (a i c h)
theorem selfExt (s : Board g k) : Ext s s := fun _ _ h => h
end Zhu
