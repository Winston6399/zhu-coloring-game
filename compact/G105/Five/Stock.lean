import Five.Hybrid
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
namespace Zhu
variable {k : Nat} {s : Board k} {v : Fin k}
def X : List Group := [0,1,2,3]
def Y : List Group := [4,5,6,7,8]
def SX : List V := [9,10,11,12]
def SY : List V := [13,14,15,16,17]
def Sats := SX ++ SY
def dirty (s : Board k) (a : Group) := hit s (inT a)
def tox (s : Board k) (v : Fin k) (a : Group) :=
  vertices.any fun x => kind x == 32 && inT a x && s x == some v
theorem toxin {a} : tox s v a = true ↔ ∃ x, kind x = 32 ∧ inT a x ∧ s x = some v := by
  simp [tox,List.any_eq_true,memV,and_assoc]
theorem dirtyTox (a) (h : tox s v a = true) : dirty s a = true := by
  obtain ⟨x,_,p,c⟩ := toxin.mp h
  exact hit_iff.mpr ⟨x,p,by simp [c]⟩
def nx (s : Board k) := X.countP (dirty s)
def ny (s : Board k) := Y.countP (dirty s)
def px (s : Board k) (v : Fin k) := X.countP (tox s v)
def py (s : Board k) (v : Fin k) := Y.countP (tox s v)
theorem totalUsed (s : Board k) : used s = nx s + ny s := by
  unfold used
  rw [show Trees = X ++ Y by decide,List.countP_append]
  rfl

def eligible (d p : Group → Bool) (n : Nat) (z : V) :=
  !(Trees.any fun i => link z i && p i) &&
  n+1 ≤ Trees.countP (fun i => link z i && !d i)
def supply (s : Board k) (v : Fin k) (n : Nat) :=
  ∃ z, kind z = 64 ∧ n+1 ≤ lives s z ∧ (s z = some v ∨ Legal s z v)
def spoiled (s : Board k) (v : Fin k) (z : V) := (s z).isSome && s z != some v
def loss (s : Board k) (v : Fin k) := Sats.countP (spoiled s v)
def occupied (s : Board k) := Sats.countP fun z => (s z).isSome
theorem paidLoss : loss s v ≤ occupied s :=
  monotoneCount Sats (fun _ _ h => (Bool.and_eq_true_iff.mp h).1)

theorem winsStock (n : Nat) (nu : ¬occurs s 1 v) (na : ¬occurs s 2 v)
    (lt : loss s v < Sats.countP (eligible (dirty s) (tox s v) n)) :
    supply s v n := by
  have pick : ∃ z ∈ Sats, eligible (dirty s) (tox s v) n z ∧ spoiled s v z ≠ true := by
    apply Classical.byContradiction
    intro h
    exact Nat.not_le.mpr lt (monotoneCount Sats (fun z m a => Classical.byContradiction fun n => h ⟨z,m,a,n⟩))
  obtain ⟨z,m,g,f⟩ := pick
  have r : kind z = 64 := (show ∀ z, z ∈ Sats → kind z = 64 by native_decide) z m
  simp only [eligible,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at g
  refine ⟨z,r,g.2,?_⟩
  by_cases e : s z = some v
  · exact .inl e
  have blank : s z = none := by
    cases u : s z with
    | none => rfl
    | some c => simp [spoiled,u] at f;grind
  refine .inr ⟨blank,?_⟩
  intro x ed eq
  have geom : ∀ z x, kind z = 64 → adj z x → kind x = 1 ∨ kind x = 2 ∨
     (kind x = 32 ∧ ∃ a, link z a ∧ inT a x) := by native_decide
  rcases geom z x r ed with h|h|⟨h,a,w,i⟩
  · exact nu ⟨_,h,eq⟩
  · exact na ⟨_,h,eq⟩
  exact Bool.false_ne_true (g.1.symm.trans (List.any_eq_true.mpr
    ⟨a,range_mem _,Bool.and_eq_true_iff.mpr ⟨w,toxin.mpr ⟨x,h,i,eq⟩⟩⟩))

def lowerX (x : Nat) := if x = 0 then 4 else if x = 1 then 1 else 0
def lowerY (y q : Nat) :=
  if y ≥ 3 then 0 else if q ≥ 2 then 0 else if q = 1 then 1 else if y = 2 then 2 else 5

theorem maskExt (m : Group → Bool) :
    flags (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) (m 8) = m := by
  funext x
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by revert x; native_decide
  rcases hx with h|h|h|h|h|h|h|h|h <;> rw [h] <;> rfl


def restrictTo (l : List Group) (p : Group → Bool) (a : Group) := l.contains a && p a

theorem part (l : List Group) (b : List V)
    (support : ∀ z ∈ b, ∀ a, link z a → a ∈ l) (d p : Group → Bool) (n : Nat) :
    b.countP (eligible (restrictTo l d) (restrictTo l p) n) =
    b.countP (eligible d p n) := by
  apply List.countP_congr
  intro z m
  have e (a) : (link z a && restrictTo l p a) = (link z a && p a) := by
    by_cases h : link z a = true
    · simp [restrictTo,h,support z m a h]
    simp [h]
  have u (a) : (link z a && !restrictTo l d a) = (link z a && !d a) := by
    by_cases h : link z a = true
    · simp [restrictTo,h,support z m a h]
    simp [h]
  simp only [eligible,e,u]

theorem restriction (l : List Group) (d : Group → Bool) :
    l.countP (restrictTo l d) = l.countP d := by
  apply List.countP_congr
  intro i m
  simp [restrictTo,m]

theorem budgetX :
    lowerX (nx s) ≤ SX.countP (eligible (dirty s) (tox s v) 2) := by
  have test : ∀ a b c d e f g h : Bool,
      let m := flags a b c d false false false false false
      let p := flags e f g h false false false false false
      (∀ i, p i → m i) → lowerX (X.countP m) ≤ SX.countP (eligible m p 2) := by native_decide
  specialize test (dirty s 0) (dirty s 1) (dirty s 2) (dirty s 3)
    (tox s v 0) (tox s v 1) (tox s v 2) (tox s v 3)
  dsimp only at test
  rw [show flags (dirty s 0) (dirty s 1) (dirty s 2) (dirty s 3) false false false false false = restrictTo X (dirty s)
        by simpa [restrictTo,X] using maskExt (restrictTo X (dirty s)),
      show flags (tox s v 0) (tox s v 1) (tox s v 2) (tox s v 3) false false false false false = restrictTo X (tox s v)
        by simpa [restrictTo,X] using maskExt (restrictTo X (tox s v)),
      restriction,part X SX (by native_decide)] at test
  apply test
  intro i
  simp only [restrictTo,Bool.and_eq_true]
  exact fun h => ⟨h.1,dirtyTox i h.2⟩

theorem budgetY :
    lowerY (ny s) (py s v) ≤ SY.countP (eligible (dirty s) (tox s v) 2) ∧
    (ny s ≤ 1 → 0 < SY.countP (eligible (dirty s) (tox s v) 3)) := by
  have test : ∀ a b c d e f g h i j : Bool,
      let m := flags false false false false a b c d e
      let p := flags false false false false f g h i j
      (∀ u, p u → m u) →
      lowerY (Y.countP m) (Y.countP p) ≤ SY.countP (eligible m p 2) ∧
      (Y.countP m ≤ 1 → 0 < SY.countP (eligible m p 3)) := by native_decide
  specialize test (dirty s 4) (dirty s 5) (dirty s 6) (dirty s 7) (dirty s 8)
    (tox s v 4) (tox s v 5) (tox s v 6) (tox s v 7) (tox s v 8)
  dsimp only at test
  have eq (p : Group → Bool) : flags false false false false (p 4) (p 5) (p 6) (p 7) (p 8) = restrictTo Y p := by
    simpa [restrictTo,Y] using maskExt (restrictTo Y p)
  rw [eq,eq,restriction,restriction,part Y SY (by native_decide),part Y SY (by native_decide)] at test
  apply test
  intro i
  simp only [restrictTo,Bool.and_eq_true]
  exact fun h => ⟨h.1,dirtyTox i h.2⟩
end Zhu
