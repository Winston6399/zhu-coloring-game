import Lean.Geometry
namespace Zhu

theorem range_mem {n} (i : Fin n) : i ∈ List.finRange n := List.mem_ofFn.mpr ⟨i,rfl⟩
abbrev Trees := List.finRange 9
abbrev Leaf := Fin 9 × Fin 1
def leaves : List Leaf := Trees.map fun i => (i,0)
theorem onlyT : ∀ x i j, inT i x → inT j x → i=j := by native_decide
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
def total (s : Board k) (p : V → Bool) :=
  vertices.countP (fun x => p x && (s x).isSome)
def busy (s : Board k) := total s broad
def Space (s : Board k) (t g : Nat) :=
  used s ≤ t ∧ used s + busy s ≤ t + (g != 0).toNat
theorem freshT {s : Board k} {t g} (h : Space s t g) (lt : t < 7) : ∃ a, hit s (inT a) ≠ true := by
  apply Classical.byContradiction
  intro e
  have he : used s = Trees.length := List.countP_eq_length.mpr fun i _ => Classical.byContradiction fun a => e ⟨i,a⟩
  have : Trees.length = 9 := by decide
  have := h.1
  omega
theorem root_ok : ∀ a, inT a (root a) ∧
    (∀ y, adj (root a) y → kind y = 1 ∨ inT a y) := by native_decide
end Zhu
