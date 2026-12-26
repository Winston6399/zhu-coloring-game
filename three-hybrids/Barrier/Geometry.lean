import Barrier.Game
import Barrier.Control
namespace Zhu.Control
variable {g : Layout}
def bare (x : Core) := if role x == 4096 then 0 else role x
def pick (p : Foot) : Nat := if p = 7 then 3616 else
  if covers p 2 = false then 9760 else if covers p 1 = false then 10784 else 11296
def label : V g → Nat
  | .out _ => 0
  | .core x => if role x == 32 then pick (g.foot (gp x)) else bare x
def IsS (x : V g) := kind x = 0 ∧ ∀ y, kind y = 1 ∨ kind y = 2 → adj y x
def fits (b : Bool) (r : Nat) (x : V g) : Prop :=
  (b = false ∧ r = label x) ∨
  (b = true ∧ ((r = 8 ∧ kind x = 8) ∨ (∃ j, r = bit j ∧ x = site g j) ∨
    (r = 8224 ∧ ∃ a, x = ringV g a 0) ∨ (r = 4096 ∧ ∃ a, x = root g a) ∨ (r = 16384 ∧ IsS x)))

theorem label_ok (x : V g) : label x ∈ kinds ∧ aliceMask (label x) = avoid (kind x) ∧
    (∀ j, j ∈ [1,2,4,8,16] → (label x = j ↔ kind x = j)) ∧
    (∀ j, j ∈ mlist → label x = j → ∀ y : V g, has (tag y) j → y = x) := by
  cases x with
  | out x => simp [label,kinds,aliceMask,kind,avoid,has,mlist]
  | core x =>
    have h : ∀ x : Core, ∀ p, let r := if role x == 32 then pick p else bare x
        r ∈ kinds ∧ aliceMask r = avoid (role x) ∧
        (∀ j ∈ [1,2,4,8,16], r = j ↔ role x = j) ∧
        (∀ j ∈ mlist, r = j → ∀ y : Core, has (bare y) j → y = x) := by native_decide
    obtain ⟨m,n,t,u⟩ := h x (g.foot (gp x))
    refine ⟨m,n,t,?_⟩
    intro j hj e y a
    cases y with
    | core y => exact congrArg V.core (u j hj e y a)
    | out y => simp [tag,kind,has] at a

theorem core_site (g : Layout) (j : Hy) (x : Core) :
    adj (site g j) (.core x) = edge (g.foot (gp x)) (mid j) x := by
  change edge (g.foot (gp (bigger (mid j) x))) (mid j) x = _
  rw [(show ∀ j x, gp (bigger (mid j) x) = gp x by native_decide) j x]
theorem denied (x y : V g) (h : has (tag y) (avoid (kind x))) : adj x y := by
  cases x <;> cases y
  · exact (show ∀ x y p, has (bare y) (avoid (role x)) → edge p x y by native_decide) _ _ _ h
  all_goals simp [tag,kind,avoid,has] at h

theorem ctrl (x y : V g) (h : kind x = 8) (e : adj x y) : has (tag y) 33 := by
  cases x <;> cases y
  · exact (show ∀ x y p, role x = 8 → edge p x y → has (bare y) 33 by native_decide) _ _ _ h e
  · simp [adj,cross,show role _ = 8 from h,has] at e
  all_goals simp [kind] at h
theorem u_root (x y : V g) (h : kind x = 1) (e : kind y = 4096) : adj x y := by
  cases x <;> cases y
  · exact (show ∀ x y p, role x = 1 → role y = 4096 → edge p x y by native_decide) _ _ _ h e
  all_goals simp [kind] at h e
theorem site_adj (g : Layout) (j : Hy) (x : V g) (e : adj (site g j) x) :
    has (tag x) 7 ∨ kind x = 32 := by
  cases x with
  | core x =>
    rw [core_site] at e
    exact (show ∀ j x p, edge p (mid j) x → has (bare x) 7 ∨ role x = 32 by native_decide) _ _ _ e
  | out x =>
    have z : ∀ j, role (mid j) ≠ 32 ∧ has (role (mid j)) 23 = false := by native_decide
    simp [site,adj,cross,(z j).1,(z j).2] at e
theorem site_tag (g : Layout) (j : Hy) : tag (site g j) = bit j :=
  (show ∀ j, bare (mid j) = bit j by native_decide) j
theorem core_or (g : Layout) (a : Group) (x : V g) :
    (adj (root g a) x → has (tag x) 1 ∨ unit x = some a) ∧
    (adj (ringV g a 0) x → has (tag x) 24 ∨ unit x = some a) := by
  cases x with
  | core x =>
    have h : ∀ a x p q, (edge p (base a) x → has (bare x) 1 ∨ (12 ≤ x.val ∧ gp x = a)) ∧
        (edge q (pt a 0) x → has (bare x) 24 ∨ (12 ≤ x.val ∧ gp x = a)) := by native_decide
    have u := h a x (g.foot (gp (bigger (base a) x))) (g.foot (gp (bigger (pt a 0) x)))
    have v : 12 ≤ x.val ∧ gp x = a → unit (V.core (g:=g) x) = some a := by
      rintro ⟨k,t⟩; simp [unit,Nat.not_lt.mpr k,t]
    exact ⟨fun e => (u.1 e).imp_right v,fun e => (u.2 e).imp_right v⟩
  | out x =>
    have z : ∀ a, role (base a) = 4096 ∧ role (pt a 0) = 32 ∧ pos (pt a 0) = 1 := by native_decide
    simp [root,ringV,adj,cross,(z a).1,(z a).2.1,(z a).2.2,pass,has]
theorem location (g : Layout) (a : Group) : unit (root g a) = some a ∧
    ∀ i, unit (ringV g a i) = some a := by
  have h : ∀ a, (12 ≤ (base a).val ∧ gp (base a) = a) ∧
      ∀ i, 12 ≤ (pt a i).val ∧ gp (pt a i) = a := by native_decide
  constructor
  · simp [root,unit,Nat.not_lt.mpr (h a).1.1,(h a).1.2]
  intro i
  simp [ringV,unit,Nat.not_lt.mpr ((h a).2 i).1,((h a).2 i).2]
end Zhu.Control
