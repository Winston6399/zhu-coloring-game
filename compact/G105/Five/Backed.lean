import Five.Tree
set_option maxHeartbeats 1000000
namespace Zhu
variable {k : Nat} {s : Board k} {v : Fin k}

theorem monotoneCount {α : Type} (l : List α) {p q : α → Bool}
    (h : ∀ i ∈ l, p i → q i) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih (fun i hi => h i (by simp [hi]))
    have := h a (by simp)
    rw [List.countP_cons,List.countP_cons]
    split <;> split <;> first | omega | grind

theorem countPlus {α : Type} (l : List α) {p q r : α → Bool}
    (h : ∀ i ∈ l, p i → q i ∨ r i) :
    l.countP p ≤ l.countP q + l.countP r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih (fun i hi => h i (by simp [hi]))
    have := h a (by simp)
    rw [List.countP_cons,List.countP_cons,List.countP_cons]
    split <;> split <;> split <;> first | omega | grind

theorem twoOfCount {α : Type} (l : List α) (n : l.Nodup) (p : α → Bool)
    (h : 2 ≤ l.countP p) : ∃ a b, a ≠ b ∧ p a ∧ p b := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp n
    rw [List.countP_cons] at h
    split at h
    next e =>
      obtain ⟨b,m,v⟩ := List.countP_pos_iff.mp (show 0 < l.countP p by omega)
      exact ⟨a,b,fun eq => na (eq.symm ▸ m),e,v⟩
    exact ih nd (by omega)

def link (z : V) (a : Group) := adj z (ringV a 0 1)
def lives (s : Board k) (z : V) := Trees.countP fun a => link z a && !hit s (inT a)
def Backed (s : Board k) (v : Fin k) (n : Nat) : Prop :=
  0 < n → ∃ z, kind z = 64 ∧ s z = some v ∧ n+1 ≤ lives s z

theorem cheap {x : V} (h : kind x ≤ 16 ∨ kind x = 64 ∨ kind x = 1024) :
    ∀ a, inT a x = false :=
  (show ∀ x, kind x ≤ 16 ∨ kind x = 64 ∨ kind x = 1024 → ∀ a, inT a x = false by native_decide) x h

theorem unspent (x : V) (d : Fin k) (h : ∀ a, inT a x = false) (z) :
    lives (put s x d) z = lives s z := by
  apply List.countP_congr
  intro i _
  have eq : hit (put s x d) (inT i) = hit s (inT i) := by apply Bool.eq_iff_iff.mpr; simp [hitPut,h]
  rw [eq]

theorem Backed.move {n} (g : Backed s v n) (x : V) (d : Fin k)
    (l : Legal s x d) (cost : Nat) (paid : cost = 0 → ∀ a, inT a x = false) :
    Backed (put s x d) v (n-cost) := by
  intro nz
  obtain ⟨z,r,e,full⟩ := g (by omega)
  refine ⟨z,r,extends_move (show Move s (put s x d) from ⟨_,_,l,rfl⟩) _ _ e,?_⟩
  by_cases h : cost = 0
  · rw [unspent _ _ (paid h)];omega
  have loss : lives s z ≤ lives (put s x d) z + Trees.countP (fun a => inT a x) := by
    apply countPlus
    intro i _ hr
    simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff] at hr ⊢
    by_cases p : inT i x = true
    · exact .inr p
    exact .inl ⟨hr.1,fun f => not_or_intro hr.2 p (hitPut.mp f)⟩
  have := (show ∀ x, Trees.countP (fun a => inT a x) ≤ 1 by native_decide) x
  omega

def Supports (s : Board k) (z : V) (a : Group) := served a z ∧ hit s (sector a) ≠ true
theorem peel {n} (g : Backed s v n) (pos : 0 < n) :
    ∃ z, s z = some v ∧ ∃ a b, same a b ∧ Supports s z a ∧ Supports s z b := by
  obtain ⟨z,r,e,f⟩ := g pos
  obtain ⟨a,b,t,ha,hb⟩ := twoOfCount Trees (by decide)
    (fun a => link z a && !hit s (inT a)) (show 2 ≤ lives s z by omega)
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at ha hb
  have geo : ∀ z a b, kind z = 64 → link z a → link z b → a ≠ b →
      same a b ∧ served a z ∧ served b z := by unfold served; native_decide
  obtain ⟨ab,ga,gb⟩ := geo z a b r ha.1 hb.1 t
  have keep (i) (f : hit s (inT i) = false) : hit s (sector i) ≠ true := by
    intro hh
    obtain ⟨x,c,u⟩ := hit_iff.mp hh
    exact Bool.false_ne_true (f.symm.trans (hit_iff.mpr ⟨x,sub c,u⟩))
  exact ⟨_,e,_,_,ab,⟨ga,keep a ha.2⟩,⟨gb,keep b hb.2⟩⟩
end Zhu
