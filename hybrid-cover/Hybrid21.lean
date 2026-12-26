import Std

/- A stand-alone local extremal problem for two classes of four units.
   One arbitrary direct block and a multiset of ordinary blocks.
   This file does not assume reachability of the configurations in a game.
   The table is untrusted. All 256 direct blocks are checked individually. -/
namespace Hybrid21
set_option maxHeartbeats 3500000
abbrev Block := Fin 256
abbrev Pat := Nat × Nat
def pop (x : Nat) : Nat := (List.range 8).countP (fun i => x.testBit i)
def patterns : List Pat :=
  ((List.range 256).filter (fun i => pop (i &&& 15) == 2 && pop (i &&& 240) == 2)).flatMap
    fun i => ((List.range 256).filter (fun p => pop p == 2 && p &&& i == 0)).map (i,·)
def samePair (i : Nat) : Bool := 2 ≤ pop (i &&& 15) || 2 ≤ pop (i &&& 240)
def robust (s : Block) (r : Pat) : Bool :=
  s.val &&& r.2 == 0 && (List.range 8).all fun i =>
    samePair ((s.val &&& r.1) &&& (255 - 2^i))
def good (s : Block) (r : Pat) : Bool :=
  s.val &&& r.2 == 0 && s.val &&& r.1 == r.1
def direct (m : Block) (r : Pat) : Bool := m.val &&& r.2 == 0 && 2 ≤ pop (m.val &&& r.1)
def Covers (m : Block) (ss : List Block) : Prop :=
  ∀ r ∈ patterns, direct m r || ss.any (fun s => robust s r)
theorem patternsSize : patterns.length = 216 ∧ patterns.Nodup := by native_decide
theorem equiv : ∀ s, ∀ r ∈ patterns, robust s r = good s r := by native_decide

-- Twelve pure pairs yield valid integer inequalities of right side three.
def pureP : List Nat := [3,5,6,9,10,12,48,80,96,144,160,192]
def group (p : Nat) := patterns.filter (fun r => r.2 == p)
def side (p : Nat) : Nat := if p < 16 then 15 else 240
def other (p : Nat) : Nat := 255 - side p
def useful (p : Nat) (s : Block) : Bool :=
  s.val &&& side p == side p - p && 2 ≤ pop (s.val &&& other p)
def whole (p : Nat) (s : Block) : Bool := s.val &&& other p == other p
def wt (p : Nat) (s : Block) : Nat := if whole p s then 3 else 1
def fee (p : Nat) (s : Block) : Nat := if useful p s then wt p s else 0

theorem forced : ∀ p ∈ pureP, ∀ r ∈ group p, ∀ s, good s r → useful p s := by
  native_decide
theorem twoMiss : ∀ p ∈ pureP, ∀ a b : Block, whole p a = false → whole p b = false →
    ∃ r ∈ group p, good a r = false ∧ good b r = false := by
  native_decide
theorem cheapTwo (p : Nat) (hp : p ∈ pureP) (l : List Block) (h : (l.map (wt p)).sum < 3) :
    ∃ a b : Block, whole p a = false ∧ whole p b = false ∧ ∀ s ∈ l, s = a ∨ s = b := by
  have pos (s : Block) : 1 ≤ wt p s := by unfold wt; split <;> decide
  have no (s : Block) (g : wt p s < 3) : whole p s = false := by
    cases u : whole p s <;> simp [wt,u] at *
  cases l with
  | nil =>
    have e : whole p 0 = false := (show ∀ q ∈ pureP, whole q 0 = false by native_decide) p hp
    exact ⟨0,0,e,e,by simp⟩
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

theorem floorFee (p : Nat) (hp : p ∈ pureP) (ss : List Block)
    (h : ∀ r ∈ group p, ss.any (fun s => good s r)) : 3 ≤ (ss.map (fee p)).sum := by
  have eq : (ss.map (fee p)).sum = ((ss.filter (useful p)).map (wt p)).sum := by
    clear h
    induction ss with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      cases e : useful p a <;> simp [fee,e]
  rw [eq]
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨a,b,ha,hb,f⟩ := cheapTwo p hp (ss.filter (useful p)) bad
  obtain ⟨r,hr,g⟩ := twoMiss p hp a b ha hb
  obtain ⟨s,u,v⟩ := List.any_eq_true.mp (h r hr)
  rcases f s (List.mem_filter.mpr ⟨u,forced p hp r hr s v⟩) with rfl|rfl
  · exact Bool.false_ne_true (g.1.symm.trans v)
  · exact Bool.false_ne_true (g.2.symm.trans v)

-- The indicator i = 0 encodes a pure-pair inequality, never a game pattern.
def rows (m : Block) : List Pat :=
  (patterns.filter (fun r => !(direct m r))) ++
  ((pureP.filter (fun p => (group p).all fun r => !(direct m r))).map (0,·))
def price (r : Pat) (s : Block) : Nat :=
  if r.1 == 0 then fee r.2 s else if good s r then 1 else 0
def rhs (r : Pat) : Nat := if r.1 == 0 then 3 else 1

theorem single (r : Pat) (ss : List Block) (h : ss.any (fun s => good s r)) :
    1 ≤ (ss.map (fun s => if good s r then 1 else 0)).sum := by
  induction ss with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    cases e : good a r
    · simp only [List.any_cons,e,Bool.false_or] at h
      simpa using ih h
    · simp
theorem rowBound (m : Block) (ss : List Block) (h : Covers m ss)
    (r : Pat) (hr : r ∈ rows m) : rhs r ≤ (ss.map (price r)).sum := by
  have H (q : Pat) (hq : q ∈ patterns) (d : !(direct m q)) :
      ss.any (fun s => good s q) := by
    have hd : direct m q = false := by simpa using d
    obtain ⟨s,u,v⟩ := List.any_eq_true.mp ((Bool.or_eq_true _ _).mp (h q hq) |>.resolve_left (by simp [hd]))
    exact List.any_eq_true.mpr ⟨s,u,(equiv s q hq).symm.trans v⟩
  rcases List.mem_append.mp hr with x|x
  · obtain ⟨a,b⟩ := List.mem_filter.mp x
    have ne := (show ∀ q ∈ patterns, (q.1 == 0) = false by native_decide) r a
    have ep : price r = (fun s => if good s r then 1 else 0) := by
      funext s
      unfold price
      rw [ne]
      rfl
    rw [ep]
    unfold rhs
    rw [ne]
    exact single r ss (H r a b)
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp x
    obtain ⟨a,b⟩ := List.mem_filter.mp hp
    simp only [rhs,beq_self_eq_true,↓reduceIte]
    apply floorFee p a
    intro q hq
    exact H q (List.mem_filter.mp hq).1 (List.all_eq_true.mp b q hq)

def recipes : Nat → Nat × List (Nat × Nat)
  | 0 => (12,[(6510,2),(81510,1),(156510,2)])
  | 5 => (36,[(4010,6),(6506,6),(79010,4),(81506,3),(81510,2),(156506,8),(156510,4)])
  | 6 => (36,[(3910,10),(4010,2),(6506,12),(16510,4),(19010,6),(81410,7),(81506,11),(94010,8),(156410,12)])
  | 10 => (24,[(1510,4),(4006,3),(79006,1),(79010,2),(81506,4),(156506,4),(156510,8)])
  | 11 => (120,[(1250,24),(1510,16),(3750,39),(4006,1),(16506,16),(16510,8),(19002,20),(19006,10),(78906,13),(78910,14),(79006,14),(79010,12),(81506,40),(94010,40),(156410,40)])
  | 12 => (16,[(1310,16),(3806,8),(4006,8),(16406,2),(16410,2),(16510,4),(18902,4),(18906,1),(19006,2),(31506,4),(78806,4),(78906,2),(93902,8),(93906,1),(93910,4)])
  | 15 => (12,[(1506,2),(4002,2),(79002,2),(79006,1),(156506,2)])
  | 16 => (36,[(1406,12),(3902,2),(4002,8),(16506,6),(19002,4),(78902,12),(78906,3),(94006,12)])
  | 17 => (24,[(1406,2),(1506,16),(3802,20),(16402,6),(16406,1),(16502,4),(18902,2),(19002,4),(31506,8),(78806,6),(78902,2),(78906,2),(93902,6),(93906,2)])
  | 18 => (12,[(1406,4),(3802,4),(16302,4),(16406,1),(18902,2),(31406,4),(78806,2),(93802,4)])
  | 20 => (9,[(1250,3),(79002,1)])
  | 21 => (36,[(1402,4),(1502,4),(16502,4),(78902,5),(79002,2),(94002,6)])
  | 22 => (12,[(1302,4),(1502,4),(16402,1),(16502,2),(78802,2),(78902,1),(93902,2)])
  | 23 => (12,[(1302,4),(16302,2),(16402,1),(31402,2),(93802,2)])
  | 24 => (12,[(1302,2),(16302,1),(31302,2)])
  | _ => (1,[])

def sizeX (m : Block) := pop (m.val &&& 15)
def sizeY (m : Block) := pop (m.val &&& 240)
def kind (m : Block) := 5 * max (sizeX m) (sizeY m) + min (sizeX m) (sizeY m)
def code (m : Block) (z : Nat) :=
  let u := if sizeX m ≥ sizeY m then 15 else 240
  let v := 255-u
  pop (z &&& u &&& m.val) + 5 * pop (z &&& u &&& (255-m.val)) +
    25 * pop (z &&& v &&& m.val) + 125 * pop (z &&& v &&& (255-m.val))
def cap (m : Block) := (recipes (kind m)).1
def rate (m : Block) (r : Pat) :=
  let k := code m r.1 + 625 * code m r.2
  ((recipes (kind m)).2.lookup k).getD 0
abbrev Ticket := Pat × Nat
def tickets (m : Block) : List Ticket :=
  ((rows m).map (fun r => (r,rate m r))).filter (fun t => 0 < t.2)
def claim (t : Ticket) : Nat := t.2 * rhs t.1
def debit (t : Ticket) (s : Block) : Nat := t.2 * price t.1 s
def total (ts : List Ticket) (s : Block) : Nat := (ts.map (fun t => debit t s)).sum
def Valid (m : Block) : Prop :=
  let ts := tickets m
  20 * cap m < (ts.map claim).sum ∧ ∀ s : Block, total ts s ≤ cap m
@[noinline] def passes (ts : List Ticket) (k : Nat) : Bool :=
  decide (20 * k < (ts.map claim).sum ∧ ∀ s : Block, total ts s ≤ k)
theorem certificate : ∀ m : Block, passes (tickets m) (cap m) := by native_decide
theorem checked (m : Block) : Valid m := by
  unfold Valid
  exact of_decide_eq_true (certificate m)

theorem addTotal (t : Ticket) (ts : List Ticket) (ss : List Block) :
    (ss.map (total (t::ts))).sum = (ss.map (debit t)).sum + (ss.map (total ts)).sum := by
  induction ss with
  | nil => rfl
  | cons s l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    have e : total (t::ts) s = debit t s + total ts s := by simp [total]
    omega
theorem scaleSum (k : Nat) (f : Block → Nat) (ss : List Block) :
    k * (ss.map f).sum = (ss.map (fun s => k * f s)).sum := by
  induction ss with
  | nil => simp
  | cons s l ih => simp only [List.map_cons,List.sum_cons, Nat.mul_add,ih]
theorem allRows (m : Block) (ss : List Block) (h : Covers m ss) (ts : List Ticket)
    (sub : ∀ t ∈ ts, t.1 ∈ rows m) : (ts.map claim).sum ≤ (ss.map (total ts)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,addTotal]
    apply Nat.add_le_add _ (ih (fun q hq => sub q (by simp [hq])))
    have hb := Nat.mul_le_mul_left t.2 (rowBound m ss h t.1 (sub t (by simp)))
    rw [scaleSum] at hb
    exact hb

theorem lower21 (m : Block) (ss : List Block) (h : Covers m ss) : 21 ≤ ss.length := by
  obtain ⟨lo,hi⟩ := checked m
  have sub : ∀ t ∈ tickets m, t.1 ∈ rows m := by
    intro t ht
    obtain ⟨r,h1,rfl⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
    exact h1
  have a := allRows m ss h (tickets m) sub
  have b : (ss.map (total (tickets m))).sum ≤ ss.length * cap m := by
    clear h a
    induction ss with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have b1 := hi s
      omega
  apply Nat.le_of_not_gt
  intro g
  have hle := Nat.mul_le_mul_right (cap m) (show ss.length ≤ 20 by omega)
  omega

def witness : List Block :=
  [250,199,249,103,238,61,173,107,109,245,167,157,252,190,126,222,93,171,205,203,246]
theorem sharp21 : witness.Nodup ∧ witness.length = 21 ∧ Covers 19 witness := by
  unfold Covers
  native_decide
#print axioms lower21
#print axioms sharp21
end Hybrid21
