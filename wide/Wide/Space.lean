import Wide.Base
namespace Wide
variable [G : Layout]

omit G in
theorem range_mem {n} (i : Fin n) : i ∈ List.finRange n := List.mem_ofFn.mpr ⟨i,rfl⟩
abbrev Trees := List.finRange 7
abbrev Leaf := Fin 7 × Fin 2
def nodes (a : Fin 7) := (List.finRange 2).map fun l => (a,l)
def leaves := Trees.flatMap nodes
def Here (w : Leaf) := inL w.1 w.2
omit G in
theorem count4 (p : Fin 7 → Bool) :
    leaves.countP (fun w => p w.1) = 2 * Trees.countP p := by
  suffices ∀ l : List (Fin 7), (l.flatMap nodes).countP (fun w => p w.1) = 2 * l.countP p from this _
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.countP_append,ih,List.countP_cons]
    by_cases h : p a <;> simp [nodes,List.finRange,h] <;> omega

theorem onlyL : ∀ x i j, Here i x → Here j x → i=j := by
  intro x i j a b
  obtain ⟨g,h⟩ := G.uniq _ _ _ _ _ a b
  exact Prod.ext g h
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
def touched (s : Board k) := leaves.countP (fun w => hit s (Here w))
def Space (s : Board k) (t g : Nat) := used s ≤ t ∧ touched s ≤ t+g
theorem freshT {s : Board k} {t g} (h : Space s t g) (lt : t < 7) : ∃ a, hit s (inT a) ≠ true := by
  apply Classical.byContradiction
  intro e
  have he : used s = Trees.length := List.countP_eq_length.mpr fun i _ => Classical.byContradiction fun a => e ⟨i,a⟩
  have : Trees.length = 7 := by decide
  have := h.1
  omega

theorem subT {s : Board k} {a l} (h : hit s (inL a l)) : hit s (inT a) := by
  obtain ⟨x,a,b⟩ := hit_iff.mp h
  exact hit_iff.mpr ⟨x,G.subset _ _ _ a,b⟩

theorem freshL {s : Board k} {t g} (h : Space s t g) (lt : t ≤ 7)
    (cap : t+g < 2*max 1 t) :
    ∃ a l, hit s (inL a l) ≠ true ∧ (hit s (inT a) = true ∨ used s < max 1 t) := by
  by_cases le : used s < max 1 t
  · have m : used s < 7 := by omega
    obtain ⟨a,f⟩ := freshT (show Space s (used s) (t+g) from ⟨Nat.le_refl _,by have := h.2;omega⟩) m
    exact ⟨a,0,fun z => f (subT z),Or.inr le⟩
  apply Classical.byContradiction
  intro e
  have eq : touched s = 2*used s := by
    unfold used
    rw [← count4]
    apply List.countP_congr
    intro j _
    exact ⟨fun z => subT z,fun g => Classical.byContradiction fun v => e ⟨_,_,v,.inl g⟩⟩
  have := h.2
  omega
end Wide

namespace Wide
variable [G : Layout]
variable {k : Nat} {s : Board k} {t g : Nat}
theorem any_step (h : Space s t g) (x : V) (c : Fin k) : Space (put s x c) (t+1) g := by
  have u : used (put s x c) ≤ used s + 1 := oneMore Trees (by native_decide) s inT onlyT x c
  have d : touched (put s x c) ≤ touched s + 1 := oneMore leaves (by native_decide) s Here onlyL x c
  unfold Space at *
  omega

theorem ctl_step (h : Space s t g) (x : V) (c : Fin k) (hx : kind x ≤ 8) :
    Space (put s x c) t g := by
  have u : used (put s x c) = used s := by
    apply List.countP_congr
    intro i _
    simp [hitPut,outsideT x hx]
  have d : touched (put s x c) = touched s := by
    apply List.countP_congr
    intro i _
    have ne : Here i x ≠ true := fun g => Bool.false_ne_true
      ((outsideT x hx i.1).symm.trans (G.subset _ _ _ g))
    simp [hitPut,ne]
  simpa [Space,u,d] using (show used (put s x c) ≤ t ∧ touched (put s x c) ≤ t+g from by rw [u,d];exact h)

theorem sat_step (h : Space s t g) (a : Fin 7) (l : Fin 2) (c : Fin k)
    (he : hit s (inT a) = true ∨ used s < max 1 t) :
    Space (put s (satV a l) c) (max 1 t) (g + (if 0 < t then 1 else 0)) := by
  have more := any_step h (satV a l) c
  have u : used (put s (satV a l) c) ≤ max 1 t := by
    rcases he with h1|h1
    · have eq : used (put s (satV a l) c) = used s := by
        apply List.countP_congr
        intro i _
        rw [hitPut]
        have z := (leaf_kind a l 0).2.2.2
        have zi := G.subset _ _ _ z
        exact ⟨fun e => e.elim id (fun ei => (onlyT _ _ _ zi ei) ▸ h1), Or.inl⟩
      rw [eq]
      exact Nat.le_trans h.1 (Nat.le_max_right _ _)
    · have q : used (put s (satV a l) c) ≤ used s + 1 :=
        oneMore Trees (by native_decide) s inT onlyT _ _
      omega
  refine ⟨u,?_⟩
  have := more.2
  split <;> omega
end Wide
