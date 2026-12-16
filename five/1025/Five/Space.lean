import Five.Game
set_option synthInstance.maxSize 4096
set_option maxRecDepth 10000
namespace Zhu

theorem range_mem {n} (i : Fin n) : i ∈ List.finRange n := List.mem_ofFn.mpr ⟨i,rfl⟩
abbrev Trees := List.finRange 8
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

def Space (s : Board k) (t : Nat) := used s ≤ t
variable {s : Board k} {t : Nat}
theorem onlyT : ∀ x i j, inT i x → inT j x → i=j := by native_decide
theorem freshT (h : Space s t) (lt : t < 8) : ∃ a, hit s (inT a) ≠ true := by
  apply Classical.byContradiction
  intro e
  have he : used s = Trees.length := List.countP_eq_length.mpr fun i _ => Classical.byContradiction fun a => e ⟨i,a⟩
  have : Trees.length = 8 := by decide
  unfold Space at h
  omega

theorem any_step (h : Space s t) (x : V) (c : Fin k) : Space (put s x c) (t+1) := by
  have u : used (put s x c) ≤ used s + 1 := oneMore Trees (by native_decide) s inT onlyT x c
  unfold Space at *
  omega
theorem ctl_step (h : Space s t) (x : V) (c : Fin k) (hx : kind x ≤ 16) :
    Space (put s x c) t := by
  have u : used (put s x c) = used s := by
    apply List.countP_congr
    intro i _
    simp [hitPut,outsideT x hx]
  unfold Space at *
  exact Nat.le_trans (Nat.le_of_eq u) h
theorem attach : ∀ a l i,
    adj (ringV a l i) (root a l) ∧
    (∀ z, (kind z = 64 ∨ kind z = 128) → adj (ringV a l i) z → i ≠ 0 ∧
      ((adj (ringV a l 1) z ∧ adj (ringV a l 2) z) ∨
       (adj (ringV a l 3) z ∧ adj (ringV a l 4) z))) ∧
    (inT a (ringV a l i)) ∧
    (∀ j, (ringV a l i = ringV a l j → i = j) ∧
      (adj (ringV a l i) (ringV a l j) = true ↔ j = Cycle.next i ∨ j = Cycle.prev i)) ∧
    (∀ y, adj (ringV a l i) y →
     kind y = 8 ∨ kind y = 16 ∨ y = root a l ∨ (kind y = 64 ∨ kind y = 128) ∨
     ∃ j, ringV a l j = y) := by native_decide

theorem ctl_sat : ∀ a (r : Nat), (r = 64 ∨ r = 128) →
    ∃ x, kind x = r ∧ inT a x ∧
    ∀ y, adj x y → access r (kind y) ∨ inT a y := by
  have m : ∀ a r, r ∈ [64,128] →
      ∃ x, kind x = r ∧ inT a x ∧ ∀ y, adj x y → access r (kind y) ∨ inT a y := by
    intro a r h
    simp at h
    rcases h with rfl|rfl <;> revert a <;> native_decide
  exact fun a r e => m a r (by simpa using e)
end Zhu
