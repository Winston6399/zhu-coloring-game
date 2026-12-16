import Lean.Game
namespace Zhu
def kind (x : V) : Nat :=
  if x.val < 4 then 1 else if x.val < 7 then 2 else if x.val < 10 then 4
  else if x.val == 10 then 8 else if core x.val then 16
  else if satellite x.val then 32 else 64
def control (x : V) := kind x ≤ 8
def inside (x : V) : Bool := x.val ≥ 12
def T := Fin 7
def L := Fin 4
abbrev I := Fin 6
def root (a : Fin 7) : V := ⟨12+31*a.val, by omega⟩
def branch (a : Fin 7) (i : Fin 2) : V := ⟨13+31*a.val+i.val, by omega⟩
def ringV (a : Fin 7) (l : Fin 4) (i : Fin 6) : V :=
  ⟨15+31*a.val+7*l.val+i.val,by omega⟩
def satV (a : Fin 7) (l : Fin 4) : V := ⟨21+31*a.val+7*l.val,by omega⟩
def inT (a : Fin 7) (x : V) : Bool := inside x && tree x.val == a.val
def inL (a : Fin 7) (l : Fin 4) (x : V) : Bool :=
  inT a x && pos x.val >= 3 && leaf x.val == l.val
def inB (a : Fin 7) (p : Fin 2) (x : V) : Bool :=
  inT a x && pos x.val != 0 && (pos x.val == p.val+1 || (pos x.val >= 3 && leaf x.val / 2 == p.val))

def access (j r : Nat) : Bool :=
  match j with
  | 1 => [4,8,32,64].contains r
  | 2 => r == 8 || r == 32
  | 4 => r == 1 || r == 16
  | 8 => r == 1 || r == 2 || r == 16
  | _ => false

theorem kind_cases : ∀ x : V, kind x = 1 ∨ kind x = 2 ∨ kind x = 4 ∨ kind x = 8 ∨
    kind x = 16 ∨ kind x = 32 ∨ kind x = 64 := by native_decide
theorem ctl_adj : ∀ x y : V, kind x ≤ 8 → (adj x y = true ↔ access (kind x) (kind y) = true) := by native_decide
theorem outsideT : ∀ x : V, kind x ≤ 8 → ∀ a, inT a x = false := by native_decide
theorem leaf_kind : ∀ a l i, kind (ringV a l i) = 16 ∧ kind (satV a l) = 32 ∧
    inL a l (ringV a l i) = true ∧ inL a l (satV a l) = true := by native_decide
theorem sat_adj : ∀ a l y, adj (satV a l) y = true →
    kind y = 1 ∨ kind y = 2 ∨ inL a l y = true := by native_decide
theorem ring_adj : ∀ a l i y, adj (ringV a l i) y = true →
    kind y = 4 ∨ kind y = 8 ∨ inT a y = true := by native_decide

variable {k : Nat}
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
end Zhu
