import Five.Locate
set_option maxHeartbeats 900000
namespace Zhu
variable {k : Nat} {s : Board k} {v : Fin k}
def side (l : List Group) (x : V) := (l.any (fun a => inT a x)).toNat
def cost (x : V) := side X x + side Y x + (wide x).toNat
theorem costBound : ∀ x, cost x ≤ 1 := by native_decide
theorem costFree : ∀ x, kind x ≤ 16 ∨ kind x = 64 ∨ kind x = 1024 → cost x = 0 := by native_decide
theorem delta (l : List Group) (hl : l = X ∨ l = Y) (x : V) :
    l.countP (fun a => inT a x) = side l x := by
  rcases hl with rfl|rfl <;> revert x <;> native_decide

theorem regionStep (l : List Group) (hl : l = X ∨ l = Y) (x : V) (c : Fin k) :
    l.countP (dirty (put s x c)) ≤ l.countP (dirty s) + side l x := by
  rw [←delta l hl]
  apply countPlus
  intro i _ h
  exact hitPut.mp h

theorem toxStep (l : List Group) (hl : l = X ∨ l = Y) (x : V) (c : Fin k) :
    l.countP (tox (put s x c) v) ≤ l.countP (tox s v) +
    (if kind x = 32 ∧ c = v then side l x else 0) := by
  have any (i) (h : tox (put s x c) v i) :
      tox s v i ∨ (kind x = 32 ∧ c = v ∧ inT i x) := by
    obtain ⟨y,r,a,u⟩ := toxin.mp h
    unfold put at u
    split at u
    next e => subst y;exact .inr ⟨r,Option.some.inj u,a⟩
    exact .inl (toxin.mpr ⟨_,r,a,u⟩)
  split
  · rw [←delta l hl]
    apply countPlus
    exact fun i _ h => (any i h).imp_right fun r => r.2.2
  next h =>
    rw [Nat.add_zero]
    exact monotoneCount l (fun i _ t => (any i t).resolve_right fun r => h ⟨r.1,r.2.1⟩)

theorem toxTotal (x : V) (c : Fin k) :
    px (put s x c) v + py (put s x c) v ≤ px s v + py s v +
      (if kind x = 32 ∧ c = v then 1 else 0) := by
  have e := toxStep (s:=s) (v:=v) X (.inl rfl) x c
  have f := toxStep (s:=s) (v:=v) Y (.inr rfl) x c
  have b := costBound x
  unfold cost at b
  unfold px py
  grind

def Score (s : Board k) (l r : List Group) (t : Nat) :=
  (∀ a b : Fin k, a ≠ b →
    l.countP (dirty s) + r.countP (tox s a) + r.countP (tox s b) + (hit s wide).toNat ≤ t) ∧
  (∀ a b c : Fin k, a ≠ b → a ≠ c → b ≠ c →
    l.countP (dirty s) + r.countP (tox s a) + r.countP (tox s b) + r.countP (tox s c) +
    (hit s wide).toNat ≤ t)

theorem wideStep (x : V) (d : Fin k) :
    (hit (put s x d) wide).toNat ≤ (hit s wide).toNat + (wide x).toNat := by
  have e : hit (put s x d) wide = (hit s wide || wide x) := by
    apply Bool.eq_iff_iff.mpr; simp [hitPut]
  rw [e]
  cases hit s wide <;> cases wide x <;> decide

theorem Score.step {l r t} (g : Score s l r t) (h : l = X ∧ r = Y ∨ l = Y ∧ r = X)
    (x : V) (d : Fin k) (w : Nat) (bound : cost x ≤ w) :
    Score (put s x d) l r (t+w) := by
  have hl : l = X ∨ l = Y := by grind
  have hr : r = X ∨ r = Y := by grind
  have sum : side l x + side r x + (wide x).toNat ≤ w := by unfold cost at bound;grind
  have e := regionStep (s:=s) l hl x d
  have p := wideStep (s:=s) x d
  constructor
  · intro a b ab
    have f := g.1 a b ab
    have m := toxStep (s:=s) (v:=a) r hr x d
    have n := toxStep (s:=s) (v:=b) r hr x d
    grind
  intro a b c ab ac bc
  have f := g.2 a b c ab ac bc
  have m := toxStep (s:=s) (v:=a) r hr x d
  have n := toxStep (s:=s) (v:=b) r hr x d
  have o := toxStep (s:=s) (v:=c) r hr x d
  grind

def Rigid (s : Board k) := ∀ a x y, inT a x → inT a y → s x ≠ none → s y ≠ none → x = y

theorem Rigid.step {t w} (g : used s + (hit s wide).toNat = t → Rigid s) (cap : Space s t)
    (x : V) (c : Fin k) (h : cost x ≤ w) (e : used (put s x c) + (hit (put s x c) wide).toNat = t+w) : Rigid (put s x c) := by
  unfold Space at cap
  have eq : used s + (hit s wide).toNat = t := by
    have := wideStep (s:=s) x c
    have f := regionStep (s:=s) X (.inl rfl) x c
    have q := regionStep (s:=s) Y (.inr rfl) x c
    rw [totalUsed] at cap e ⊢
    unfold nx ny at cap e ⊢
    unfold cost at h
    omega
  have fresh (a) (i : inT a x) (y) (m : inT a y) (n : s y ≠ none) : False := by
    have mark := hit_iff.mpr (show ∃ z, inT a z ∧ s z ≠ none from ⟨_,m,n⟩)
    have no : used (put s x c) = used s := by
      apply List.countP_congr
      intro b _
      rw [hitPut]
      exact or_iff_left_of_imp fun u => (onlyT x a b i u) ▸ mark
    have pos := (show ∀ a x, inT a x → 0 < cost x by native_decide) a x i
    have wh : wide x = false := (show ∀ a x, inT a x → wide x = false by native_decide) a x i
    have := wideStep (s:=s) x c
    rw [wh] at this
    simp only [Bool.toNat_false] at this
    omega
  intro a y z j l m n
  by_cases b : x=y
  · subst y
    by_cases p : x=z
    · exact p
    exact (fresh a j z l (by simpa [put,p] using n)).elim
  by_cases p : x=z
  · subst z;exact (fresh a l y j (by simpa [put,b] using m)).elim
  exact g eq a y z j l (by simpa [put,b] using m) (by simpa [put,p] using n)
end Zhu
