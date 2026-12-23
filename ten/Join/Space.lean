import Join.Game
set_option synthInstance.maxSize 4096
set_option maxRecDepth 10000
namespace Join

theorem range_mem {n} (i : Fin n) : i ∈ List.finRange n := List.mem_ofFn.mpr ⟨i,rfl⟩
abbrev Trees := List.finRange 10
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

def wide (i : V) : Bool := i.val ≥ 29 && i.val < 39
theorem isolated : ∀ x, wide x → ∀ g, inT g x = false := by native_decide
def Space (s : Board k) (t : Nat) := used s + (hit s wide).toNat ≤ t
variable {s : Board k} {t : Nat}
theorem onlyT : ∀ x i j, inT i x → inT j x → i=j := by native_decide
theorem freshT (h : Space s t) (lt : t < 7) : ∃ a, hit s (inT a) ≠ true := by
  apply Classical.byContradiction
  intro e
  have he : used s = Trees.length := List.countP_eq_length.mpr fun i _ => Classical.byContradiction fun a => e ⟨i,a⟩
  have : Trees.length = 10 := by decide
  unfold Space at h
  omega

theorem any_step (h : Space s t) (x : V) (c : Fin k) : Space (put s x c) (t+1) := by
  have u : used (put s x c) ≤ used s + 1 := oneMore Trees (by native_decide) s inT onlyT x c
  unfold Space at *
  by_cases e : wide x = true
  · have keep : used (put s x c) = used s := by
      apply List.countP_congr
      intro i _
      simp [hitPut,isolated x e]
    have : (hit (put s x c) wide).toNat ≤ 1 := by cases hit (put s x c) wide <;> decide
    omega
  have eq : hit (put s x c) wide = hit s wide := Bool.eq_iff_iff.mpr (by simp [hitPut,e])
  rw [eq]; omega
theorem ctl_step (h : Space s t) (x : V) (c : Fin k) (hx : kind x ≤ 16 ∨ kind x = 512) :
    Space (put s x c) t := by
  have u : used (put s x c) = used s := by
    apply List.countP_congr
    intro i _
    simp [hitPut,outsideT x hx]
  unfold Space at *
  have q := (show ∀ x, kind x ≤ 16 ∨ kind x = 512 → wide x = false by native_decide) x hx
  have eq : hit (put s x c) wide = hit s wide := Bool.eq_iff_iff.mpr (by simp [hitPut,q])
  rw [eq,u];exact h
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


def same (a b : Group) : Bool := a != b && (decide (a.val < 5) == decide (b.val < 5))
def trio (a b c : Group) : Bool := same a b && same a c && same b c
def triples : List (Group × Group × Group) := [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (0, 3, 4), (1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4), (5, 6, 7), (5, 6, 8), (5, 6, 9), (5, 7, 8), (5, 7, 9), (5, 8, 9), (6, 7, 8), (6, 7, 9), (6, 8, 9), (7, 8, 9)]
def flags (a b c d e f g h i j : Bool) (x : Group) :=
  [a,b,c,d,e,f,g,h,i,j][x.val]?.getD false
def good (m : Group → Bool) (w : Group × Group × Group) :=
  trio w.1 w.2.1 w.2.2 && !m w.1 && !m w.2.1 && !m w.2.2
def pairs : List (Group × Group) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9)]
def good2 (m : Group → Bool) (w : Group × Group) :=
  same w.1 w.2 && !m w.1 && !m w.2
theorem chooseTwo (m : Group → Bool) (l : Trees.countP m ≤ 7) :
    ∃ a b, same a b ∧ m a ≠ true ∧ m b ≠ true := by
  have test : ∀ a b c d e f g h i j : Bool, let n := flags a b c d e f g h i j
      Trees.countP n ≤ 7 → pairs.any (good2 n) = true := by native_decide
  specialize test (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) (m 8) (m 9)
  have eq : flags (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) (m 8) (m 9) = m := by
    funext x
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by revert x; native_decide
    rcases hx with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> rfl
  dsimp only at test
  rw [eq] at test
  obtain ⟨⟨a,b⟩,_,z⟩ := List.any_eq_true.mp (test l)
  simp only [good2,Bool.and_eq_true,Bool.not_eq_true'] at z
  exact ⟨a,b,z.1.1,by simp [z.1.2],by simp [z.2]⟩

theorem choose (m : Group → Bool) (l : Trees.countP m ≤ 5) :
    ∃ a b c, trio a b c ∧ m a ≠ true ∧ m b ≠ true ∧ m c ≠ true := by
  have test : ∀ a b c d e f g h i j : Bool, let n := flags a b c d e f g h i j
      Trees.countP n ≤ 5 → triples.any (good n) = true := by native_decide
  specialize test (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) (m 8) (m 9)
  have eq : flags (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) (m 8) (m 9) = m := by
    funext x
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by revert x; native_decide
    rcases hx with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> rfl
  dsimp only at test
  rw [eq] at test
  obtain ⟨⟨a,b,c⟩,_,z⟩ := List.any_eq_true.mp (test l)
  simp only [good,Bool.and_eq_true,Bool.not_eq_true'] at z
  exact ⟨a,b,c,z.1.1.1,by simp [z.1.1.2],by simp [z.1.2],by simp [z.2]⟩

def Fresh (s : Board k) := ∃ a b c, trio a b c ∧ hit s (inT a) ≠ true ∧
    hit s (inT b) ≠ true ∧ hit s (inT c) ≠ true
theorem freshPair (h : used s ≤ 5) : Fresh s :=
  choose (fun a => hit s (inT a)) h
theorem few (h : Space s t) (lt : t < 6) : used s ≤ 5 := by unfold Space at h; omega

def sector (a : Group) (x : V) := inT a x && x.val ≥ 39
def served (a : Group) (x : V) := ∀ i, i ≠ 0 → i ≠ 2 → adj (ringV a 0 i) x
def active3 (a b c : Group) (x : V) :=
  kind x == 64 && (inT a x || inT b x || inT c x) &&
  ((blocks[x.val-9]?.getD 0) == 2^a.val + 2^b.val + 2^c.val)
def bridge (a b c : Group) := (vertices.find? (active3 a b c)).getD 9
def pairSat (a b : Group) := (vertices.find? fun x => kind x == 128 &&
  blocks[x.val-9]?.getD 0 == 2^a.val + 2^b.val).getD 39
theorem bridge_ok : ∀ a b c, trio a b c → let z := bridge a b c
    kind z = 64 ∧ (inT a z ∨ inT b z ∨ inT c z) ∧
    (∀ y, adj z y → access 64 (kind y) ∨ inT a y ∨ inT b y ∨ inT c y) ∧
    (∀ g, sector g z = false) ∧ served a z ∧ served b z ∧ served c z := by
  unfold served
  native_decide
theorem pair_ok : ∀ a b, same a b → let z := pairSat a b
    kind z = 128 ∧ (sector a z ∨ sector b z) ∧
    (∀ y, adj z y → access 128 (kind y) ∨ sector a y ∨ sector b y) ∧
    adj (ringV a 0 2) z ∧ adj (ringV b 0 2) z := by native_decide
theorem sub {a i} (h : sector a i) : inT a i := (Bool.and_eq_true_iff.mp h).1
theorem ctl_sat (a b c) (ne : trio a b c) (r : Nat) (rr : r = 64 ∨ r = 128) :
    ∃ x, kind x = r ∧ (inT a x ∨ inT b x ∨ inT c x) ∧
      ∀ y, adj x y → access r (kind y) ∨ inT a y ∨ inT b y ∨ inT c y := by
  rcases rr with rfl|rfl
  · obtain ⟨k,f,g,_⟩ := bridge_ok a b c ne
    exact ⟨_,k,f,g⟩
  have nn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ne).1).1
  obtain ⟨k,f,g,_⟩ := pair_ok a b nn
  refine ⟨_,k,f.elim (fun e => .inl (sub e)) (fun e => .inr (.inl (sub e))),?_⟩
  intro y h
  rcases g y h with q|q|q
  · exact .inl q
  · exact .inr (.inl (sub q))
  exact .inr (.inr (.inl (sub q)))

end Join
