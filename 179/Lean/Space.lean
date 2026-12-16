import Lean.Geometry
namespace Zhu

theorem range_mem {n} (i : Fin n) : i ∈ List.finRange n := List.mem_ofFn.mpr ⟨i,rfl⟩
abbrev Trees := List.finRange 7
abbrev Leaf := Fin 7 × Fin 3
def nodes (a : Fin 7) := (List.finRange 3).map fun l => (a,l)
def leaves := Trees.flatMap nodes
def Here (w : Leaf) := inL w.1 w.2
theorem count4 (p : Fin 7 → Bool) :
    leaves.countP (fun w => p w.1) = 3 * Trees.countP p := by
  suffices ∀ l : List (Fin 7), (l.flatMap nodes).countP (fun w => p w.1) = 3 * l.countP p from this _
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.countP_append,ih,List.countP_cons]
    by_cases h : p a <;> simp [nodes,List.finRange,h] <;> omega

theorem onlyT : ∀ x i j, inT i x → inT j x → i=j := by native_decide
theorem onlyL : ∀ x i j, Here i x → Here j x → i=j := by
  intro x i j a b
  simp only [Here,inL,Bool.and_eq_true,beq_iff_eq] at a b
  exact Prod.ext (onlyT x _ _ a.1.1 b.1.1) (Fin.ext (a.2.symm.trans b.2))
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
  simp only [inL, Bool.and_eq_true] at a
  exact hit_iff.mpr ⟨x,a.1.1,b⟩

theorem freshL {s : Board k} {t g} (h : Space s t g) (lt : t ≤ 7)
    (cap : t+g < 3*max 1 t) :
    ∃ a l, hit s (inL a l) ≠ true ∧ (hit s (inT a) = true ∨ used s < max 1 t) := by
  by_cases le : used s < max 1 t
  · have m : used s < 7 := by omega
    obtain ⟨a,f⟩ := freshT (show Space s (used s) (t+g) from ⟨Nat.le_refl _,by have := h.2;omega⟩) m
    exact ⟨a,0,fun z => f (subT z),Or.inr le⟩
  apply Classical.byContradiction
  intro e
  have eq : touched s = 3*used s := by
    unfold used
    rw [← count4]
    apply List.countP_congr
    intro j _
    exact ⟨fun z => subT z,fun g => Classical.byContradiction fun v => e ⟨_,_,v,.inl g⟩⟩
  have := h.2
  omega
end Zhu
