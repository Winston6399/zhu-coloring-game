import Barrier.Tally
namespace Zhu.Local
def q (m : Nat) : Nat := if m ≤ 1 then 54 else if m ≤ 3 then 72 else 100
def strict (n m : Nat) (v : List Nat) :=
  m == 0 || (14 + m - n) * q m + (v.map (fun x => x - q m)).sum < 174*m

def examine (n : Nat) : List (List Nat) → Nat → List Nat → Bool
  | [], m, v => strict n m v
  | a::l, m, v =>
    examine n l m v && examine n l (m+1) (List.zipWith Nat.add a v)
def prepare (r : Family) := r.map fun p => shortList.map (price p)
def rigid (r : Family) :=
  examine r.length (prepare r) 0 (shortList.map fun _ => 0)

theorem merge (s : Mask) (m l : Family) :
    List.zipWith Nat.add (l.map (price s)) (l.map (cap m)) = l.map (cap (s::m)) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons,List.map_cons,List.zipWith_cons_cons,ih,List.map_cons]
    rfl
theorem every {n : Nat} {r m : Family}
    (e : examine n (prepare r) m.length (shortList.map (cap m))) (xs : Family) :
    strict n (lost r xs ++ m).length (shortList.map (cap (lost r xs ++ m))) := by
  induction r generalizing m with
  | nil => exact e
  | cons p r ih =>
    rw [show prepare (p::r) = (shortList.map (price p)) :: prepare r by rfl,examine,
      Bool.and_eq_true,merge] at e
    by_cases h : opp p ∈ xs
    · simpa [lost,h] using ih e.1
    simpa [lost,h] using ih (m:=p::m) e.2

theorem clipped (m l : Family) (d : Nat) (nd : l.Nodup) (sub : l ⊆ shortList) :
    sum (cap m) l ≤ l.length * d + sum (fun s => cap m s - d) shortList := by
  have h : sum (cap m) l ≤ l.length*d + sum (fun s => cap m s - d) l := by
    clear nd sub
    induction l with
    | nil => simp [sum]
    | cons s l ih =>
      simp only [sum] at ih
      simp only [sum,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  exact Nat.le_trans h (Nat.add_le_add_left (subsetSum nd sub _) _)

theorem forceAll {r xs : Family} (nd : r.Nodup) (sub : r ⊆ pairs) (h : Covers r xs)
    (k : xs.length ≤ 14) (ok : rigid r) : ∀ p ∈ r, opp p ∈ xs := by
  let u := unique xs
  let m := lost r u
  let a := u.filter short
  have low : 174*m.length ≤ sum (cap m) a := demand sub (coversUniq h)
  have bn : a.length + r.length ≤ 14 + m.length :=
    Nat.le_trans (tally nd sub u) (Nat.add_le_add_right (Nat.le_trans (uniq xs).2 k) _)
  have av : a ⊆ shortList := fun s v =>
    List.mem_filter.mpr ⟨geometry.2.2.2.2.2.2.2 s,(List.mem_filter.mp v).2⟩
  have high := clipped m a (q m.length) ((uniq xs).1.sublist List.filter_sublist) av
  have checked : strict r.length m.length (shortList.map (cap m)) := by
    have b := every (r:=r) (m:=[]) (n:=r.length) ok u
    rwa [List.append_nil] at b
  intro p e
  apply Classical.byContradiction; intro ne
  have pos : 0 < m.length := List.length_pos_of_mem
    (lost_mem.mpr ⟨e,fun h => ne ((memUniq _ _).mp h)⟩)
  have mult := Nat.mul_le_mul_right (q m.length) (show a.length ≤ 14 + m.length - r.length by omega)
  simp only [strict,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,List.map_map,Function.comp_def] at checked
  unfold sum at high low
  omega
end Zhu.Local
