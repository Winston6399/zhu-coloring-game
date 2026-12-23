import Std
/- Local covering problem for two classes of four units. A pattern is
   (mask of intact units, mask of units carrying v). The other two units
   are dirty without v. A block wins this test if it avoids every v and
   retains an intact same-class pair after any one further unit is lost. -/
namespace Eight
abbrev Block := Fin 256
abbrev Pattern := Nat × Nat

def count (mask : Nat) := (List.range 8).countP (fun i => mask.testBit i)
def halves (mask : Nat) (n : Nat) : Bool :=
  count (mask &&& 15) == n && count (mask &&& 240) == n
def patterns : List Pattern :=
  ((List.range 256).filter (fun a => halves a 2)).flatMap fun a =>
    ((List.range 256).filter (fun b => halves b 1 && (b &&& a == 0))).map (fun b => (a,b))
def pair (s : Nat) : Bool :=
  count (s &&& 15) >= 2 || count (s &&& 240) >= 2
def good (s : Block) (p : Pattern) : Bool :=
  s.val &&& p.2 == 0 && (List.range 8).all (fun i =>
    pair ((s.val &&& p.1) &&& (255 - 2^i)))
def Covers (ss : List Block) : Prop := ∀ p ∈ patterns, ss.any (fun s => good s p)
theorem patternCount : patterns.length = 144 ∧ patterns.Nodup := by native_decide
theorem capacity : ∀ s : Block, patterns.countP (good s) ≤ 9 := by native_decide
theorem unionBound {α : Type} (l : List α) (f g : α → Bool) :
    l.countP (fun x => f x || g x) ≤ l.countP f + l.countP g := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    cases f a <;> cases g a <;> simp <;> omega
theorem total (ss : List Block) :
    patterns.countP (fun p => ss.any (fun s => good s p)) ≤ ss.length * 9 := by
  induction ss with
  | nil => simp
  | cons a l ih =>
    simp only [List.any_cons,List.length_cons]
    have h := unionBound patterns (good a) (fun p => l.any (fun s => good s p))
    have e := capacity a
    omega
theorem full {α : Type} (l : List α) (f : α → Bool) (h : ∀ a ∈ l, f a) :
    l.countP f = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons,h a (by simp),ih (fun x m => h x (by simp [m])),List.length_cons]
    simp
theorem lower (ss : List Block) (h : Covers ss) : 16 ≤ ss.length := by
  have g := total ss
  rw [full patterns _ h,patternCount.1] at g
  omega
def optimum : List Block := (List.range 256).filterMap fun i =>
  if e : i < 256 then if halves i 3 then some ⟨i,e⟩ else none else none
theorem sharp : optimum.length = 16 ∧ Covers optimum := by
  unfold Covers
  native_decide
theorem saturated (s : Block) : 9 ≤ patterns.countP (good s) → s ∈ optimum := by
  exact (show ∀ t : Block, 9 ≤ patterns.countP (good t) → t ∈ optimum by native_decide) s

theorem tight (ss : List Block)
    (h : ss.length * 9 ≤ patterns.countP (fun p => ss.any (fun s => good s p))) :
    ∀ s ∈ ss, s ∈ optimum := by
  induction ss with
  | nil => simp
  | cons a l ih =>
    simp only [List.any_cons,List.length_cons] at h
    have e := unionBound patterns (good a) (fun p => l.any (fun s => good s p))
    have u := capacity a
    have v := total l
    intro s m
    rcases List.mem_cons.mp m with rfl | m
    · apply saturated;omega
    · exact ih (by omega) s m

theorem privatePattern : ∀ s ∈ optimum, ∃ p ∈ patterns, ∀ t ∈ optimum, good t p → t = s := by
  native_decide
theorem uniqueSupport (ss : List Block) (h : Covers ss) (n : ss.length = 16) :
    ∀ s, s ∈ ss ↔ s ∈ optimum := by
  have sub : ∀ s ∈ ss, s ∈ optimum := by
    apply tight
    rw [full patterns _ h,patternCount.1,n]
    decide
  intro s
  refine ⟨sub s,fun m => ?_⟩
  obtain ⟨p,e,r⟩ := privatePattern s m
  obtain ⟨t,u,v⟩ := List.any_eq_true.mp (h p e)
  exact r t (sub t u) v ▸ u
#print axioms uniqueSupport
#print axioms lower
#print axioms sharp
end Eight
namespace Eight
set_option maxHeartbeats 1500000
def X2 : List Nat := [3,5,6,9,10,12]
def Y2 : List Nat := [48,80,96,144,160,192]
def xx (x y : Nat) : Pattern := (x ||| y, 15-x)
def pure (ss : List Block) : Prop :=
  ∀ x ∈ X2, ∀ y ∈ Y2, ss.any (fun s => good s (xx x y))
def part (x : Nat) (s : Block) := s.val &&& 15 == x
def whole (s : Block) := s.val &&& 240 == 240
def weight (s : Block) : Nat := if whole s then 3 else 1
def cost (x : Nat) (ss : List Block) := ((ss.filter (part x)).map weight).sum

theorem forced : ∀ x ∈ X2, ∀ y ∈ Y2, ∀ s, good s (xx x y) → part x s := by native_decide
theorem twoMiss : ∀ a b : Block, whole a = false → whole b = false →
    ∃ y ∈ Y2, ∀ x ∈ X2, good a (xx x y) = false ∧ good b (xx x y) = false := by
  native_decide
theorem cheapTwo (l : List Block) (h : (l.map weight).sum < 3) :
    ∃ a b : Block, whole a = false ∧ whole b = false ∧ ∀ s ∈ l, s = a ∨ s = b := by
  have pos (s : Block) : 1 ≤ weight s := by unfold weight;split <;> decide
  have no (s : Block) (g : weight s < 3) : whole s = false := by
    cases u : whole s <;> simp [weight,u] at *
  cases l with
  | nil => exact ⟨0,0,rfl,rfl,by simp⟩
  | cons a l =>
    simp only [List.map_cons,List.sum_cons] at h
    have a0 := no a (by omega)
    have pa := pos a
    cases l with
    | nil => exact ⟨a,a,a0,a0,by simp⟩
    | cons b l =>
      simp only [List.map_cons,List.sum_cons] at h
      have b0 := no b (by omega)
      have pb := pos b
      cases l with
      | nil => exact ⟨a,b,a0,b0,by simp⟩
      | cons c l =>
        have pc := pos c
        simp only [List.map_cons,List.sum_cons] at h
        omega

theorem floorCost (ss : List Block) (h : pure ss) (x) (m : x ∈ X2) : 3 ≤ cost x ss := by
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨a,b,ha,hb,f⟩ := cheapTwo (ss.filter (part x)) bad
  obtain ⟨y,hy,g⟩ := twoMiss a b ha hb
  obtain ⟨s,u,v⟩ := List.any_eq_true.mp (h x m y hy)
  rcases f s (List.mem_filter.mpr ⟨u,forced _ m _ hy s v⟩) with rfl|rfl
  · exact Bool.false_ne_true ((g x m).1.symm.trans v)
  · exact Bool.false_ne_true ((g x m).2.symm.trans v)

def deficit (ss : List Block) :=
  cost 3 ss + cost 5 ss + cost 6 ss + cost 9 ss + cost 10 ss + cost 12 ss
theorem charge (x : Nat) (s : Block) (ss : List Block) :
    cost x (s::ss) = cost x [s] + cost x ss := by
  unfold cost
  cases e : part x s <;> simp [e]
theorem addDef (s : Block) (ss : List Block) :
    deficit (s::ss) = deficit [s] + deficit ss := by
  unfold deficit
  rw [charge 3 s ss,charge 5 s ss,charge 6 s ss,charge 9 s ss,charge 10 s ss,charge 12 s ss]
  omega
theorem singleCap : ∀ s, patterns.countP (good s) + 3 * deficit [s] ≤ 9 := by native_decide
theorem capPlus (ss : List Block) :
    patterns.countP (fun p => ss.any (fun s => good s p)) + 3 * deficit ss ≤ ss.length * 9 := by
  induction ss with
  | nil => native_decide
  | cons a l ih =>
    rw [addDef a l]
    simp only [List.any_cons,List.length_cons]
    have h := unionBound patterns (good a) (fun p => l.any (fun s => good s p))
    have e := singleCap a
    omega
theorem lower22 (ss : List Block) (h : Covers ss) (e : pure ss) : 22 ≤ ss.length := by
  have g := capPlus ss
  rw [full patterns _ h,patternCount.1] at g
  have h3 := floorCost ss e 3 (by decide)
  have h5 := floorCost ss e 5 (by decide)
  have h6 := floorCost ss e 6 (by decide)
  have h9 := floorCost ss e 9 (by decide)
  have h10 := floorCost ss e 10 (by decide)
  have h12 := floorCost ss e 12 (by decide)
  unfold deficit at g
  omega
def optimum22 : List Block := optimum ++ [243,245,246,249,250,252]
theorem sharp22 : optimum22.length = 22 ∧ Covers optimum22 ∧ pure optimum22 := by
  unfold Covers pure
  native_decide
#print axioms lower22
#print axioms sharp22
end Eight
