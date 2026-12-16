import Std
namespace Limit

def total {α} (l : List α) (f : α → Nat) : Nat := (l.map f).sum
section
variable {α β : Type} (l : List α) (r : List β) (f g : α → Nat)
@[simp] theorem nil : total [] f = 0 := by simp [total]
@[simp] theorem cons (x : α) : total (x::l) f = f x + total l f := by simp [total]
theorem bound {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a ≤ g a) :
    total l f ≤ total l g := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [cons]
    exact Nat.add_le_add (h _ (by simp)) (ih (fun b u => h b (by simp [u])))
theorem both : total l (fun a => f a + g a) = total l f + total l g := by
  induction l <;> simp_all <;> omega
theorem times (k) : total l (fun a => k * f a) = k * total l f := by
  induction l <;> simp_all [Nat.mul_add]
theorem timesR (k) : total l (fun a => f a * k) = total l f * k := by
  induction l <;> simp_all [Nat.add_mul]
theorem constant (k) : total l (fun _ => k) = l.length * k := by
  induction l <;> simp_all [Nat.add_mul] <;> omega
theorem commute (h : α → β → Nat) :
    total l (fun a => total r (h a)) = total r (fun b => total l (fun a => h a b)) := by
  induction l with
  | nil => simp [constant]
  | cons a l ih => simp only [cons,ih,both]
theorem congrT {f g : α → Nat} (h : ∀ a, f a = g a) : total l f = total l g := by
  rw [funext h]
end

abbrev Point := Fin 9
abbrev I := List.finRange 9
abbrev Mask := Fin 512
abbrev masks := List.finRange 512
def has (m : Mask) (d : Point) := m.val.testBit d.val
def size (m : Mask) := I.countP (has m)
def meet (m n : Mask) := I.countP (fun i => has m i && has n i)
def tests (k : Nat) (d : Point) := masks.filter fun m => !has m d && size m == k
def serves (k : Nat) (d : Point) (m x : Mask) :=
  (has x d && decide (meet m x ≤ k-4)).toNat
def hits (k : Nat) (d : Point) (x : Mask) :=
  total (tests k d) (fun m => serves k d m x)
def active (d : Point) (x : Mask) :=
  (has x d && decide (2 ≤ size x) && decide (size x ≤ 5)).toNat
def single (d : Point) (x : Mask) := (has x d && size x == 1).toNat
def cost (d : Point) (x : Mask) :=
  if size x == 1 then 560 * single d x else 105 * active d x + 5 * hits 4 d x

def Broad (l : List Mask) :=
  ∀ d, (∀ m ∈ tests 4 d, 1 ≤ total l (serves 4 d m)) ∧
        (∀ m ∈ tests 5 d, 2 ≤ total l (serves 5 d m))

theorem lengths : ∀ d, (tests 4 d).length = 70 ∧ (tests 5 d).length = 56 := by native_decide
theorem scores : ∀ d x,
    5 * hits 5 d x + 280 * single d x ≤ cost d x ∧
    105 * active d x + 5 * hits 4 d x ≤ cost d x + 70 * single d x := by native_decide
theorem budget : ∀ x, total I (fun d => cost d x) ≤ 560 := by native_decide
def extend (m : Mask) (i : Point) : Mask := ⟨(m.val ||| (1 <<< i.val)) % 512,by omega⟩
def Sub (m n : Mask) := ∀ i, has m i → has n i
theorem grow : ∀ m i, size (extend m i) ≤ size m + 1 ∧
    ∀ j, has (extend m i) j = (has m j || j == i) := by native_decide
theorem enlarge : ∀ d m, has m d = false → size m ≤ 4 →
    ∃ y, has y d = false ∧ size y = 4 ∧ Sub m y := by
  unfold Sub
  native_decide
theorem partner : ∀ d x, active d x = 1 → ∃ i, i ≠ d ∧ has x i := by native_decide
theorem inactive : ∀ d x, active d x = 0 → single d x = 0 → hits 4 d x = 0 := by native_decide
theorem intersect : ∀ m x, meet m x = 0 → ∀ i, has m i → has x i = false := by native_decide
theorem zero : size 0 = 0 ∧ ∀ i, has 0 i = false := by native_decide
end Limit
