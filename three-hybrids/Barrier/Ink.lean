import Barrier.Geometry
import Barrier.Masks
namespace Zhu.Control
variable {g : Layout}
def add (b : Bool) (r : Nat) (d : Bool) := if !b && has r 32 && d then 11808 else r
def valid (x : Core) (p : Foot) (b : Bool) (r : Nat) (d : Bool) :=
  (add b r d &&& 511 = bare x &&& 511) ∧
  (has (add b r d) 4096 → role x = 4096) ∧
  (∀ j : Hy, role x = 32 → edge p (mid j) x → has (add b r d) (8*bit j)) ∧
  (12 ≤ x.val → cost r = 1) ∧
  (∀ j ∈ [1,2,4,8,16], (r == j) = (role x == j))
instance (x p b r d) : Decidable (valid x p b r d) := by unfold valid; infer_instance
def Valid (x : V g) (b : Bool) (r y : Nat) :=
  (ink b r y &&& 511 = tag x &&& 511) ∧
  (has (ink b r y) 4096 → kind x = 4096) ∧
  (∀ j : Hy, kind x = 32 → adj (site g j) x → has (ink b r y) (8*bit j)) ∧
  (∀ a, unit x = some a → cost r = 1) ∧
  (∀ j ∈ [1,2,4,8,16], (r == j) = (kind x == j))
theorem validCore {x : Core} {b r y} (h : valid x (g.foot (gp x)) b r (has y 32)) :
    Valid (V.core (g:=g) x) b r y := by
  refine ⟨h.1,h.2.1,?_,?_,h.2.2.2.2⟩
  · intro j a e; rw [core_site] at e; exact h.2.2.1 j a e
  · intro a l; simp [unit] at l; exact h.2.2.2.1 l.1
theorem good {x : V g} {b r} (fit : fits b r x) (y) : Valid x b r y := by
  rcases fit with ⟨rfl,rfl⟩|⟨rfl,⟨rfl,e⟩|⟨j,rfl,rfl⟩|⟨rfl,a,rfl⟩|⟨rfl,a,rfl⟩|⟨rfl,h,k⟩⟩
  · cases x with
    | out x => simp [Valid,label,ink,kind,tag,cost,has]
    | core x =>
      exact validCore ((show ∀ x p d, valid x p false (if role x == 32 then pick p else bare x) d by
        native_decide) _ _ _)
  · cases x with
    | out x => contradiction
    | core x => exact validCore ((show ∀ x p d, role x = 8 → valid x p true 8 d by native_decide) _ _ _ e)
  · exact validCore ((show ∀ j p d, valid (mid j) p true (bit j) d by native_decide) _ _ _)
  · exact validCore ((show ∀ a p d, valid (pt a 0) p true 8224 d by native_decide) _ _ _)
  · exact validCore ((show ∀ a p d, valid (base a) p true 4096 d by native_decide) _ _ _)

  · simp [Valid,ink,h,tag,cost,has]

theorem specialLabel {x : V g} (a : label x = 3616) :
    (∃ i, unit x = some i ∧ g.foot i = 7) ∧ g.armed := by
  cases x with
  | out x => contradiction
  | core x =>
    have h : ∀ x p, (if role x == 32 then pick p else bare x) = 3616 →
        12 ≤ x.val ∧ p = 7 := by native_decide
    obtain ⟨u,t⟩ := h x (g.foot (gp x)) a
    exact ⟨⟨_,by simp [unit,Nat.not_lt.mpr u],t⟩,(g.checked.2.1 _ t).1⟩

def Special (x : V g) := ∃ i, unit x = some i ∧ g.foot i = 7
theorem bonusFacts {x : V g} {b r} (fit : fits b r x) (y) :
    (has (ink b r y) 16384 → b = true ∧ r = 16384 ∧ IsS x) ∧
    (r = 3616 → Special x) ∧
    (kind x = 32 → has (ink b r y) 8192 = false → Special x ∧ has y 32 = false) := by
  rcases fit with ⟨rfl,rfl⟩|⟨rfl,⟨rfl,e⟩|⟨j,rfl,rfl⟩|⟨rfl,a,rfl⟩|⟨rfl,a,rfl⟩|⟨rfl,h⟩⟩
  · have e := (label_ok x).1
    refine ⟨?_,fun q => (specialLabel q).1,?_⟩
    · exact (fun k => False.elim ((show ∀ a ∈ kinds, ∀ d, ¬ has (add false a d) 16384
          by native_decide) (label x) e (has y 32) k))
    · intro k ne
      have m : ∀ r ∈ kinds, ∀ d, has r 32 → has (add false r d) 8192 = false →
            r = 3616 ∧ d = false := by native_decide
      have ht : has (label x) 32 := by
        cases x with
        | out x => contradiction
        | core x =>
          simp only [kind] at k
          simp [label,k,show ∀ p, has (pick p) 32 by native_decide]
      obtain ⟨q,t⟩ := m _ e (has y 32) ht ne
      exact ⟨(specialLabel q).1,t⟩
  · simp [ink,has,e]
  · have t : ∀ j, has (bit j) 16384 = false ∧ bit j ≠ 3616 ∧ role (mid j) ≠ 32 := by native_decide
    simp [ink,(t j).1,(t j).2.1,site,kind,(t j).2.2]
  · simp [ink,has]
  · have t : ∀ a, role (base a) ≠ 32 := by native_decide
    simp [ink,has,root,kind,t a]
  · simp [ink,has,h.1,h]

def low (m : Nat) := 511 &&& m = m
theorem clip {x y m : Nat} (q : low m) (e : x &&& 511 = y &&& 511) : has x m = has y m := by
  unfold low at q
  simp only [has]
  rw [←q,←Nat.and_assoc,e,Nat.and_assoc]
abbrev C := Fin 5
abbrev B (g : Layout) := Board g 5
def Space (s : B g) (n : Nat) := ∃ l : List Group, l.length ≤ n ∧
  ∀ a, a ∉ l → ∀ y, unit y = some a → s y = none
theorem Space.step {s : B g} {n x b r c} (h : Space s n) (fit : fits b r x) :
    Space (put s x c) (n+cost r) := by
  obtain ⟨l,z,w⟩ := h
  cases u : unit x with
  | none =>
    refine ⟨l,by omega,fun a v y e => ?_⟩
    simp [put, show x ≠ y by grind,w a v y e]
  | some i =>
    have := (good fit 0).2.2.2.1 i u
    refine ⟨i::l,by simp;omega,fun a v y e => ?_⟩
    simp only [List.mem_cons,not_or] at v
    simp [put,show x ≠ y by grind,w a v.2 y e]
theorem len_le {l m : List Group} (nd : l.Nodup) (sub : l ⊆ m) : l.length ≤ m.length := by
  induction l generalizing m with
  | nil => simp
  | cons i l ih =>
    obtain ⟨e,k⟩ := List.nodup_cons.mp nd
    have a := sub (by simp : i ∈ i::l)
    have b : l ⊆ m.erase i := by
      intro j hj
      have ne : j ≠ i := by grind
      rw [List.mem_erase_of_ne ne]
      exact sub (List.mem_cons_of_mem _ hj)
    have c := ih k b
    rw [List.length_erase_of_mem a] at c
    have := List.length_pos_of_mem a
    simp;omega

theorem Space.fresh {s : B g} {n} (h : Space s n) (l : List Group) (nd : l.Nodup) (z : n < l.length) :
    ∃ a ∈ l, ∀ y, unit y = some a → s y = none := by
  obtain ⟨m,k,w⟩ := h
  by_cases sub : l ⊆ m
  · have t := len_le nd sub
    omega
  · apply Classical.byContradiction
    intro e
    apply sub
    intro i hi
    exact Classical.byContradiction (fun u => e ⟨i,hi,w i u⟩)
end Zhu.Control
