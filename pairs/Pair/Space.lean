import Pair.Base
namespace Pair
variable [G : Layout]

omit G in
theorem range_mem {n} (i : Fin n) : i ∈ List.finRange n := List.mem_ofFn.mpr ⟨i,rfl⟩
abbrev Trees := List.finRange 9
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

def spent (s : Board k) : Nat := (s (stock 0)).isSome.toNat + (s (stock 1)).isSome.toNat
def Space (s : Board k) (t g : Nat) := used s ≤ t ∧ used s + spent s ≤ t+g
variable {s : Board k} {t g : Nat}
theorem freshPair (h : Space s t g) (lt : t < 7) :
    ∃ a b, bond a b ∧ hit s (inT a) ≠ true ∧ hit s (inT b) ≠ true :=
  G.dense _ (Nat.lt_of_le_of_lt h.1 lt)

theorem freshT (h : Space s t g) (lt : t < 7) : ∃ a, hit s (inT a) ≠ true := by
  obtain ⟨a,_,_,e,_⟩ := freshPair h lt
  exact ⟨a,e⟩

theorem used_eq (s : Board k) (x : V) (c : Fin k) (hx : ∀ a, inT a x = false) :
    used (put s x c) = used s := by
  apply List.countP_congr
  intro a _
  simp [hitPut,hx]

theorem any_step (h : Space s t g) (x : V) (c : Fin k) : Space (put s x c) (t+1) g := by
  have u : used (put s x c) ≤ used s + 1 := oneMore Trees (by native_decide) s inT onlyT x c
  have ne := G.distinct
  unfold Space spent at *
  by_cases a : x = stock 0
  · subst x
    rw [used_eq _ _ _ (G.outside 0)]
    simp [put,ne]
    omega
  by_cases b : x = stock 1
  · subst x
    rw [used_eq _ _ _ (G.outside 1)]
    simp [put,Ne.symm ne]
    omega
  simp only [put, if_neg a, if_neg b] at u ⊢
  omega

theorem ctl_step (h : Space s t g) (x : V) (c : Fin k) (hx : kind x ≤ 8) :
    Space (put s x c) t g := by
  have ne (i) : x ≠ stock i := by
    intro e
    rw [e,(G.spare i).1] at hx
    omega
  unfold Space spent
  rw [used_eq _ _ _ (outsideT x hx)]
  simpa [put,ne,spent,Space] using h

theorem hold_step (h : Space s t g) (x : V) (c : Fin k)
    (hx : (∀ a, inT a x = false) ∨ used s < t) : Space (put s x c) t (g+1) := by
  obtain ⟨_,tot⟩ := any_step h x c
  refine ⟨?_,by omega⟩
  rcases hx with e|e
  · rw [used_eq _ _ _ e]; exact h.1
  have u : used (put s x c) ≤ used s + 1 := oneMore Trees (by native_decide) s inT onlyT x c
  omega

theorem spare_or_slack (h : Space s t g) (lt : g < 2) :
    (∃ i, s (stock i) = none) ∨ used s < t := by
  by_cases z : s (stock 0) = none
  · exact .inl ⟨0,z⟩
  by_cases y : s (stock 1) = none
  · exact .inl ⟨1,y⟩
  have a := h.2
  have sz : spent s = 2 := by simp [spent,Option.isSome_iff_ne_none.mpr z,Option.isSome_iff_ne_none.mpr y]
  omega
end Pair
