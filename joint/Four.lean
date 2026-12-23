/- The ten-unit two-class covering problem. The score combines 1000 first-stage
   tests (five undamaged units, four forbidden units) with 600 second-stage
   tests (two undamaged units per class, one forbidden unit).
   This is a conditional bound on the satellite family, not on graph order
   across all strategies. See the accompanying note for the interpretation. -/
import Std
namespace FourBound

abbrev UnitId := Fin 10
abbrev Support := Fin 1024
def points := List.finRange 10
def bit (m : Support) (p : UnitId) := m.val.testBit p.val
def pairs : List Nat := [3,5,9,17,6,10,18,12,20,24]
def demands (p : UnitId) : List Nat :=
  ((pairs.flatMap fun a => pairs.map fun b => a + 32*b).filter fun f => !f.testBit p.val)
def serves (p : UnitId) (m : Support) (f : Nat) :=
  !bit m p && (m.val &&& f == f)
def Covers (L : List Support) : Prop :=
  ∀ p, ∀ f ∈ demands p, ∃ m ∈ L, serves p m f

def single (p : UnitId) (m : Support) :=
  !bit m p && points.all (fun q => q == p || bit m q)
def active (p : UnitId) (m : Support) := (demands p).any (serves p m)
def total {α} (l : List α) (f : α → Nat) := (l.map f).sum
def hits (p : UnitId) (m : Support) := total (demands p) fun f => (serves p m f).toNat
def large (p : UnitId) (m : Support) := active p m && decide (hits p m ≥ 6) && !(hits p m == 9)
def tiny (p : UnitId) (m : Support) := active p m && !(large p m)
def bonus (p : UnitId) (m : Support) :=
  if large p m then 15 else if hits p m == 9 then 12 else 5 * (active p m).toNat
def gain (p : UnitId) (m : Support) :=
  if single p m then 105 else hits p m + bonus p m
def triples := pairs.map fun i => 31 - i
def clean := (pairs.flatMap fun a => triples.map fun b => a + 32*b) ++
  (triples.flatMap fun a => pairs.map fun b => a + 32*b)
def five := clean.flatMap fun f => (points.filter fun p => !(f.testBit p.val)).map fun p => (f, f + 2^p.val)
def viable (m : Nat) :=
  (triples.any fun a => (m &&& a == a) || (m &&& (32*a) == 32*a)) ||
  ((pairs.any fun a => m &&& a == a) && (pairs.any fun a => m &&& (32*a) == 32*a))
def fits (m : Support) (f : Nat × Nat) := (m.val &&& f.2 == m.val) && viable (m.val &&& f.1)
def Robust (L : List Support) : Prop := Covers L ∧ ∀ f ∈ five, ∃ m ∈ L, fits m f
def profit (m : Support) := 10 * total points (fun p => gain p m) + 21 * total five (fun f => (fits m f).toNat)
def family : List Support := ([1022,1021,1019,1015,1007,991,959,895,767,511] : List Support) ++
  [28,26,22,14,25,21,13,19,11,7,896,832,704,448,800,672,416,608,352,224]
theorem card : ∀ p, (demands p).length = 60 := by native_decide
theorem price : ∀ m, profit m ≤ 1050 := by native_decide
theorem tight : ∀ m, profit m = 1050 → m ∈ family := by native_decide
theorem witness : Robust family ∧ family.length = 30 := by
  unfold Robust Covers
  native_decide
def omitted (m : Support) : UnitId := (points.find? (fun p => !(bit m p))).getD 0
def demo (m : Support) := (demands (omitted m)).headD 0
def padded (m : Support) := if m.val < 32 then m.val + 96 else m.val + 3
def pad (m : Support) := (padded m, padded m + 2^((points.find? fun p => !(Nat.testBit (padded m) p.val)).getD 0).val)
theorem indispensable : ∀ m ∈ family,
    (demo m ∈ demands (omitted m) ∧ ∀ n ∈ family, serves (omitted m) n (demo m) → n = m) ∨
    (pad m ∈ five ∧ ∀ n ∈ family, fits n (pad m) → n = m) := by native_decide
theorem excludes : ∀ p m, large p m → single p m ≠ true →
    ∃ q, q ≠ p ∧ ∀ f ∈ demands p, f.testBit q.val → serves p m f = false := by
  native_decide
def side (q : UnitId) := decide (q.val < 5)
theorem hole : ∀ p m, tiny p m → ∀ s : Bool, ∃ x, x ≠ p ∧ side x = s ∧
    ∀ f ∈ demands p, f.testBit x.val → serves p m f = false := by native_decide
theorem four : ∀ p a b x y : UnitId, a ≠ p → b ≠ p → x ≠ p → y ≠ p →
    side x = (!side a) → side y = (!side b) →
    ∃ f ∈ demands p, f.testBit a.val ∧ f.testBit b.val ∧ f.testBit x.val ∧ f.testBit y.val := by native_decide
theorem rate : ∀ p m, single p m ≠ true →
    4 * hits p m ≤ 3 * bonus p m + 99 * (large p m).toNat ∧
    15 * (large p m).toNat + 5 * (tiny p m).toNat ≤ bonus p m := by native_decide

theorem interchange {α β} (l : List α) (r : List β) (f : α → β → Nat) :
    total l (fun a => total r (f a)) = total r (fun b => total l (fun a => f a b)) := by
  induction l with
  | nil =>
    induction r with
    | nil => rfl
    | cons b r h =>
      simp only [total,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Nat.zero_add] at *
      exact h
  | cons a l ih =>
    have dist : total r (fun b => f a b + total l (fun x => f x b)) =
        total r (f a) + total r (fun b => total l (fun x => f x b)) := by
      clear ih
      induction r with
      | nil => rfl
      | cons b r h => simp only [total,List.map_cons,List.sum_cons] at *;omega
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem lower {α} {l : List α} {f : α → Nat} {n : Nat} (h : ∀ x ∈ l, n ≤ f x) :
    l.length*n ≤ total l f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have t := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have u := h a (by simp)
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul] at *
    omega

theorem contains {α} {l : List α} {f : α → Nat} {x : α} (hx : x ∈ l) :
    f x ≤ total l f := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    exact Nat.le_trans (ih h) (by omega)


theorem count {α} {l : List Support} {d : List α} {fn : Support → α → Bool}
    (c : ∀ f ∈ d, ∃ m ∈ l, fn m f) :
    d.length ≤ total l (fun m => total d (fun f => (fn m f).toNat)) := by
  rw [interchange,← Nat.mul_one d.length]
  apply lower
  intro f hf
  obtain ⟨m,hm,s⟩ := c f hf
  exact Nat.le_trans (show 1 ≤ (fn m f).toNat by simp [s]) (contains (f:=fun a => (fn a f).toNat) hm)

theorem distribute {α} (l : List α) (f g : α → Nat) (x y : Nat) :
    total l (fun a => x*f a + y*g a) = x*total l f + y*total l g := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

theorem cost {L} (c : Covers L) (p) : 105 ≤ total L (gain p) := by
  by_cases found : ∃ m ∈ L, single p m
  · obtain ⟨m,h,s⟩ := found
    exact Nat.le_trans (show 105 ≤ gain p m by simp [gain,s]) (contains h)
  have ns : ∀ m ∈ L, single p m ≠ true := fun m h e => found ⟨m,h,e⟩
  let big := L.filter (large p)
  let small := L.filter (tiny p)
  have eq (l : List Support) (n : ∀ m ∈ l, single p m ≠ true) :
      total l (gain p) = total l (hits p) + total l (bonus p) ∧
      4*total l (hits p) ≤ 3*total l (bonus p) + 99*(l.filter (large p)).length ∧
      15*(l.filter (large p)).length + 5*(l.filter (tiny p)).length ≤ total l (bonus p) := by
    induction l with
    | nil => exact ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
    | cons a l ih =>
      have h := ih fun x hx => n x (List.mem_cons_of_mem _ hx)
      have k := n a (by simp)
      have r := rate p a k
      simp only [total,List.map_cons,List.sum_cons,gain,k,List.filter_cons] at h ⊢
      cases g : large p a <;> cases t : tiny p a <;> simp [g,t] at r ⊢ <;> omega
  have base : 60 ≤ total L (hits p) := by
    rw [← card p]
    exact count (fn:=serves p) (c p)
  obtain ⟨e0,e1,e2⟩ := eq L ns
  change 4*total L (hits p) ≤ 3*total L (bonus p) + 99*big.length at e1
  change 15*big.length + 5*small.length ≤ total L (bonus p) at e2
  suffices h : big.length = 2 → 3 ≤ small.length by omega
  have cov (f) (hf : f ∈ demands p) : ∃ m, (m ∈ big ∨ m ∈ small) ∧ serves p m f := by
    obtain ⟨m,hm,w⟩ := c p f hf
    have z : active p m := List.any_eq_true.mpr ⟨_,hf,w⟩
    by_cases g : large p m
    · exact ⟨m,Or.inl (List.mem_filter.mpr ⟨hm,g⟩),w⟩
    exact ⟨m,Or.inr (List.mem_filter.mpr ⟨hm,by simp [tiny,z,g]⟩),w⟩
  have e (m) (hm : m ∈ big) := excludes p m (List.mem_filter.mp hm).2 (ns m (List.mem_filter.mp hm).1)
  generalize big = z at cov e ⊢
  intro size
  obtain ⟨i,j,rfl⟩ : ∃ i j, z = [i,j] := by
    match z with
    | [] | [_] | _::_::_::_ => simp at size
    | [i,j] => exact ⟨i,j,rfl⟩
  obtain ⟨a,n,u⟩ := e i (by simp)
  obtain ⟨b,o,v⟩ := e j (by simp)
  have d (x y : UnitId) (nx : x ≠ p) (ny : y ≠ p) (sx : side x = (!side a)) (sy : side y = (!side b)) :
      ∃ f ∈ demands p, f.testBit x.val ∧ f.testBit y.val ∧ ∃ m ∈ small, serves p m f := by
    obtain ⟨f,hf,fa,fb,fx,fy⟩ := four p a b x y n o nx ny sx sy
    obtain ⟨m,hm,w⟩ := cov f hf
    refine ⟨f,hf,fx,fy,m,?_,w⟩
    simp at hm
    rcases hm with (rfl|rfl)|ok
    · simp [u f hf fa] at w
    · simp [v f hf fb] at w
    exact ok
  have t (m) (hm : m ∈ small) := hole p m (List.mem_filter.mp hm).2
  generalize small = l at d t ⊢
  match l with
  | [] =>
    obtain ⟨x,nx,hx⟩ := show ∃ x : UnitId, x ≠ p ∧ side x = (!side a) from
      (by exact (show ∀ r q : UnitId, ∃ x : UnitId, x ≠ r ∧ side x = (!side q) by native_decide) p a)
    obtain ⟨y,ny,hy⟩ := (show ∀ r q : UnitId, ∃ x : UnitId, x ≠ r ∧ side x = (!side q) by native_decide) p b
    simpa using d x y nx ny hx hy
  | [r] =>
    obtain ⟨x,nx,hx,h⟩ := t r (by simp) (!side a)
    obtain ⟨y,ny,hy,_⟩ := t r (by simp) (!side b)
    obtain ⟨f,hf,fx,_,m,hm,w⟩ := d x y nx ny hx hy
    simp at hm
    subst m
    simp [h f hf fx] at w
  | [r,s] =>
    obtain ⟨x,nx,hx,h⟩ := t r (by simp) (!side a)
    obtain ⟨y,ny,hy,k⟩ := t s (by simp) (!side b)
    obtain ⟨f,hf,fx,fy,m,hm,w⟩ := d x y nx ny hx hy
    simp at hm
    rcases hm with rfl|rfl
    · simp [h f hf fx] at w
    simp [k f hf fy] at w
  | _::_::_::_ => simp

theorem value {L} (c : Robust L) : 31500 ≤ total L profit := by
  have h : points.length * 105 ≤ total points (fun p => total L (gain p)) :=
    lower (fun x _ => cost c.1 x)
  rw [interchange,show points.length = 10 by decide] at h
  have k := count (fn:=fits) c.2
  rw [show five.length = 1000 by native_decide] at k
  unfold profit
  rw [distribute]
  omega

theorem balance (l : List Support) : total l profit +
    total l (fun m => 1050 - profit m) = 1050*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have bound := price a
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem minimum {L} (c : Robust L) : 30 ≤ L.length := by
  have h := value c
  have k := balance L
  omega

theorem unique {L} (c : Robust L) (size : L.length = 30) : ∀ m, m ∈ L ↔ m ∈ family := by
  have inFamily (m) (hm : m ∈ L) : m ∈ family := by
    have gap := contains (f:=fun x => 1050 - profit x) hm
    change 1050 - profit m ≤ total L (fun x => 1050 - profit x) at gap
    have h := value c
    have k := balance L
    have u := price m
    apply tight
    omega
  intro m
  refine ⟨inFamily m,?_⟩
  intro hm
  rcases indispensable m hm with ⟨hf,one⟩|⟨hf,one⟩
  · obtain ⟨n,hn,w⟩ := c.1 (omitted m) (demo m) hf
    exact (one n (inFamily n hn) w) ▸ hn
  obtain ⟨n,hn,w⟩ := c.2 (pad m) hf
  exact (one n (inFamily n hn) w) ▸ hn
theorem perm_of_inclusion {xs ys : List Support} (nd : xs.Nodup)
    (sub : ∀ m ∈ xs, m ∈ ys) (eq : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons a l => simp at eq
  | cons a xs ih =>
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (sub a (by simp))
    have nd' := List.nodup_cons.mp nd
    have small (m) (hm : m ∈ xs) : m ∈ l ++ r := by
      have h := sub m (by simp [hm])
      have ne : m ≠ a := by intro e; subst m; exact nd'.1 hm
      simpa [ne] using h
    have size : xs.length = (l ++ r).length := by
      simp only [List.length_cons,List.length_append] at eq ⊢
      omega
    exact ((ih nd'.2 small size).cons a).trans List.perm_middle.symm

theorem classification {L} (c : Robust L) (size : L.length = 30) : L.Perm family := by
  have nd : family.Nodup := by native_decide
  exact (perm_of_inclusion nd (fun m => (unique c size m).mpr) (witness.2.trans size.symm)).symm

theorem order_bound {L} (c : Robust L) : 129 ≤ 9 + 7 * 10 + 20 + L.length := by
  have := minimum c
  omega

#print axioms classification
#print axioms order_bound
#print axioms unique
#print axioms minimum
#print axioms witness
end FourBound
