import Join.Graph
import Join.Cycle

namespace Join
abbrev Board (k : Nat) := V → Option (Fin k)
variable {k : Nat}

def put (s : Board k) (x : V) (c : Fin k) : Board k :=
  fun y => if x = y then some c else s y
def Legal (s : Board k) (x : V) (c : Fin k) : Prop :=
  s x = none ∧ ∀ y, adj x y = true → s y ≠ some c
def Full (s : Board k) : Prop := ∀ x, s x ≠ none
def Move (s t : Board k) : Prop := ∃ x c, Legal s x c ∧ t = put s x c

-- true denotes Bob to move. Blocks may be left until no move remains.
inductive Wins : Bool → Board k → Prop
  | finish {b s} : Full s → Wins b s
  | alice {s t} : Move s t → Wins true t → Wins false s
  | bob {s} : (∃ t, Move s t) → (∀ t, Move s t → Wins false t) → Wins true s

def Alice (k : Nat) := @Wins k false (fun _ => none)
def Ext (s t : Board k) := ∀ i c, s i = some c → t i = some c
def Proper (s : Board k) := ∀ i j c, adj i j = true → s i = some c → s j ≠ some c

theorem extends_move {s t : Board k} (m : Move s t) : Ext s t := by
  obtain ⟨x,c,⟨z,_⟩,rfl⟩ := m
  intro i a h
  simp [put, show x ≠ i by intro e; rw [← e,z] at h; contradiction,h]

theorem proper_move {s t : Board k} (p : Proper s) (m : Move s t) : Proper t := by
  obtain ⟨x,c,⟨z,l⟩,rfl⟩ := m
  intro i j a ij hi hj
  by_cases u : x = i
  · subst i
    have ne : x ≠ j := by intro e; subst j; simp [loopless] at ij
    simp [put] at hi
    subst a
    exact l j ij (by simpa [put,ne] using hj)
  by_cases v : x = j
  · subst j
    simp [put] at hj
    subst a
    exact l i (by rw [symmetric]; exact ij) (by simpa [put,u] using hi)
  exact p i j a ij (by simpa [put,u] using hi) (by simpa [put,v] using hj)

theorem completion {s : Board k} {b} (win : Wins b s) (p : Proper s) :
    ∃ t, Ext s t ∧ Full t ∧ Proper t := by
  induction win with
  | finish h => exact ⟨_, fun _ _ e => e,h,p⟩
  | alice m _ ih =>
    obtain ⟨q,e,z⟩ := ih (proper_move p m)
    exact ⟨q,fun i c h => e i c (extends_move m i c h),z⟩
  | bob m _ ih =>
    obtain ⟨t,h⟩ := m
    obtain ⟨q,e,z⟩ := ih t h (proper_move p h)
    exact ⟨q,fun i c g => e i c (extends_move h i c g),z⟩

theorem noColour {s : Board k} (p : Proper s) (x : V) (h : ∀ c, ¬Legal s x c)
    (z : s x = none) (b) : ¬ Wins b s := by
  intro w
  obtain ⟨t,e,f,q⟩ := completion w p
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp (f x)
  exact h c ⟨z,fun y a g => q x y c a hc (e y c g)⟩

def occurs (s : Board k) (j : Nat) (c : Fin k) := ∃ x, kind x = j ∧ s x = some c
def room (s : Board k) (j : Nat) :=
  vertices.countP (fun x => decide (kind x = j) && (s x).isNone)
def blanks (s : Board k) := vertices.countP (fun x => (s x).isNone)
theorem memV (x : V) : x ∈ vertices := by
  unfold vertices List.finRange
  exact List.mem_ofFn.mpr ⟨x,rfl⟩
theorem nv : vertices.Nodup := by native_decide

theorem occ_put (s : Board k) (x : V) (c : Fin k) (z : s x = none) (j : Nat) (d : Fin k) :
    occurs (put s x c) j d ↔ occurs s j d ∨ (kind x = j ∧ c = d) := by
  unfold occurs put
  constructor
  · rintro ⟨y,hy,he⟩
    split at he
    · grind
    · exact .inl ⟨y,hy,he⟩
  · rintro (⟨y,hy,he⟩|⟨e,rfl⟩)
    · exact ⟨y,hy,by grind⟩
    · exact ⟨x,e,by simp⟩

theorem room_pos (s : Board k) (j : Nat) :
    0 < room s j ↔ ∃ x, kind x = j ∧ s x = none := by
  simp [room,List.countP_pos_iff,memV]

theorem count_change (l : List V) (x : V) (h : l.Nodup) (m : x ∈ l)
    (p q : V → Bool) (e : ∀ y, x ≠ y → p y = q y) :
    l.countP p + (q x).toNat = l.countP q + (p x).toNat := by
  induction l with
  | nil => simp at m
  | cons y l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    rw [List.countP_cons,List.countP_cons]
    rcases List.mem_cons.mp m with rfl|m
    · have ce : l.countP p = l.countP q := List.countP_congr (fun z hz => by rw [e z (by grind)])
      rw [ce]
      cases h1 : p x <;> cases h2 : q x <;> simp <;> omega
    · rw [e y (by grind)]
      have := ih b m
      omega

theorem room_update (s : Board k) (x : V) (c : Fin k) (z : s x = none) (j : Nat) :
    room (put s x c) j + (kind x == j).toNat = room s j := by
  have := count_change vertices x nv (memV x)
    (fun y => decide (kind y = j) && (s y).isNone)
    (fun y => decide (kind y = j) && (put s x c y).isNone)
    (by intro y ne; simp [put,ne])
  simpa [room,put,z] using this.symm

theorem blanks_update (s : Board k) (x : V) (c : Fin k) (z : s x = none) :
    blanks (put s x c) + 1 = blanks s := by
  have := count_change vertices x nv (memV x) (fun y => (s y).isNone)
    (fun y => (put s x c y).isNone) (by intro y ne; simp [put,ne])
  simpa [blanks,put,z] using this.symm

theorem trans {s t u : Board k} (a : Ext s t) (b : Ext t u) : Ext s u :=
  fun i c h => b i c (a i c h)
theorem selfExt (s : Board k) : Ext s s := fun _ _ h => h
theorem occ_ext {s t : Board k} {r c} (e : Ext s t) (h : occurs s r c) : occurs t r c := by
  obtain ⟨i,a,b⟩ := h
  exact ⟨i,a,e i c b⟩
theorem no_seen {s : Board k} {r} (p : Proper s) {c} (h : occurs s r c) (hr : r ≤ 16) {j}
    (a : access r j) : ¬occurs s j c := by
  obtain ⟨x,e,g⟩ := h
  rintro ⟨y,u,v⟩
  exact p _ _ _ (ctl_forward x y (by omega) (by rwa [e,u])) g v
end Join
