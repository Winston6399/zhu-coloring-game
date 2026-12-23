import Five.Backed
namespace Zhu
variable {k : Nat} {s : Board k} {v : Fin k}
def firstPair (m : Group → Bool) (w : Group × Group) :=
  good2 m w && w.1.val < 4 && w.2.val < 4

def Reserve (s : Board k) := ∃ a b, same a b ∧ a.val < 4 ∧ b.val < 4 ∧
  hit s (inT a) ≠ true ∧ hit s (inT b) ≠ true

theorem reserve (h : used s ≤ 2 ∨ (used s ≤ 5 ∧ ¬Fresh s)) : Reserve s := by
  let m := fun a => hit s (inT a)
  have test : ∀ a b c d e f g h i : Bool, let n := flags a b c d e f g h i
      (Trees.countP n ≤ 2 ∨ (Trees.countP n ≤ 5 ∧ triples.any (good n) = false)) →
        pairs.any (firstPair n) = true := by native_decide
  specialize test (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) (m 8)
  have eq : flags (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) (m 8) = m := by
    funext x
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by revert x; native_decide
    rcases hx with h|h|h|h|h|h|h|h|h <;> rw [h] <;> rfl
  dsimp only at test
  rw [eq] at test
  have ok : pairs.any (firstPair m) = true := by
    apply test
    rcases h with a|⟨b,no⟩
    · exact .inl a
    refine .inr ⟨b,?_⟩
    cases hc : triples.any (good m) with
    | false => rfl
    | true =>
      obtain ⟨⟨a,b,c⟩,_,z⟩ := List.any_eq_true.mp hc
      simp only [good,Bool.and_eq_true,Bool.not_eq_true'] at z
      exact False.elim (no ⟨a,b,c,z.1.1.1,fun e => Bool.false_ne_true (z.1.1.2.symm.trans e),
        fun e => Bool.false_ne_true (z.1.2.symm.trans e),fun e => Bool.false_ne_true (z.2.symm.trans e)⟩)
  obtain ⟨⟨a,b⟩,_,z⟩ := List.any_eq_true.mp ok
  simp only [firstPair,good2,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at z
  exact ⟨a,b,z.1.1.1.1,z.1.2,z.2,fun e => Bool.false_ne_true (z.1.1.1.2.symm.trans e),
    fun e => Bool.false_ne_true (z.1.1.2.symm.trans e)⟩

theorem hybrid (sp : Proper s) (h : After s v) (g : Reserve s) (leg : Legal s 35 v) :
    ¬ Wins true s := by
  intro w
  obtain ⟨a,b,ab,xa,xb,fa,fb⟩ := g
  have diff : ∀ a, (35 : V) ≠ root a 0 := by native_decide
  obtain ⟨t,m,e,pt,rt,wt⟩ := pair_move w _ _ leg sp _ (untouched fa (safeguards a).1) (diff a)
  obtain ⟨_,_,_,plan⟩ := h 35 t (by decide) m e pt
  have pick : ∃ i : Group, i.val < 4 ∧ hit t (piece i 0) ≠ true := by
    obtain ⟨j,d,_,rfl⟩ := m
    have clean (i) (f : hit s (inT i) ≠ true) (u : sector i j ≠ true) :
        hit (put (put s 35 v) j d) (piece i 0) ≠ true :=
      survive f (fun _ hz => sub ((safeguards i).2.2.2.1 _ hz))
        ((show ∀ i, piece i 0 35 = false by native_decide) i)
        (fun p => u ((safeguards i).2.2.2.1 j p))
    by_cases qa : sector a j = true
    · exact ⟨b,xb,clean b fb (separate ab qa)⟩
    exact ⟨a,xa,clean a fa qa⟩
  obtain ⟨i,xi,good⟩ := pick
  have geom : ∀ a : Group, a.val < 4 → ∀ j, j ≠ 0 → adj (ringV a 0 j) 35 := by native_decide
  have cut : Cut t i 0 v := fun j nj => ⟨_,rt,geom i xi j nj⟩
  exact nowLeaf plan pt i 0 cut cut good wt

theorem assisted {n} (sp : Proper s) (h : After s v) (g : Backed s v n) (pos : 0 < n)
    (nu : ¬occurs s 1 v) (ne : ¬occurs s 4 v) : ¬ Wins true s := by
  obtain ⟨z,e,a,b,ab,ga,gb⟩ := peel g pos
  exact takePair h sp a b ab ga.2 gb.2 nu ne z e ga.1 gb.1
end Zhu
