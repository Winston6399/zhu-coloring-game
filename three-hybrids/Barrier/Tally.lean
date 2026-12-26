import Barrier.Local
namespace Zhu.Local
def cap (m : Family) (s : Mask) := sum (fun p => price p s) m
def lost (r xs : Family) := (r.filter (fun p => !(xs.contains (opp p)))).reverse
def kept (r xs : Family) := r.filter (fun p => xs.contains (opp p))
def Covers (r xs : Family) := ∀ p ∈ r, row p xs
def unique : Family → Family
  | [] => []
  | x::l => if x ∈ l then unique l else x :: unique l
theorem memUniq (l : Family) (x : Mask) : x ∈ unique l ↔ x ∈ l := by
  induction l with
  | nil => simp [unique]
  | cons y l ih => rw [unique];split <;> simp [ih] <;> grind
theorem uniq (l : Family) : (unique l).Nodup ∧ (unique l).length ≤ l.length := by
  induction l with
  | nil => simp [unique]
  | cons x l ih =>
    rw [unique];split <;> simp [memUniq,ih.1] <;> grind
theorem coversUniq {r l} (h : Covers r l) : Covers r (unique l) := by
  intro p hp i hi
  obtain ⟨s,e,u⟩ := h p hp i hi
  exact ⟨s,(memUniq _ _).mpr e,u⟩
theorem lost_mem {r xs : Family} {p} :
    p ∈ lost r xs ↔ p ∈ r ∧ opp p ∉ xs := by simp [lost]
theorem lost_nd {r xs : Family} (h : r.Nodup) : (lost r xs).Nodup :=
  (List.reverse_perm _).nodup_iff.mpr (h.sublist List.filter_sublist)
theorem tally {r : Family} (nd : r.Nodup) (subR : r ⊆ pairs) (xs : Family) :
    (xs.filter short).length + r.length ≤ xs.length + (lost r xs).length := by
  have a : (kept r xs).length + (lost r xs).length = r.length := by
    simpa only [List.length_append,lost,kept,List.length_reverse] using
      (List.filter_append_perm (fun p => xs.contains (opp p)) r).length_eq
  have u : ((kept r xs).map opp).Nodup := by
    have h : (kept r xs).Nodup := nd.sublist List.filter_sublist
    exact h.map opp (fun _ _ ne e => ne (geometry.2.2.2.2.2.1 _ _ e))
  have sub : ((kept r xs).map opp) ⊆ xs := by
    intro s e
    obtain ⟨p,b,rfl⟩ := List.mem_map.mp e
    exact List.contains_iff_mem.mp (List.mem_filter.mp b).2
  have count (s : Family) (m : s ⊆ pairs) : (s.map opp).filter short = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y e
    obtain ⟨p,q,rfl⟩ := List.mem_map.mp e
    simp [geometry.2.2.2.2.2.2.1 p (m q)]
  have ss : (xs.filter short).length + (kept r xs).length ≤ xs.length := by
    have j := subsetSum u sub (fun s => if short s then 0 else 1)
    have split (l : Family) :
        sum (fun s => if short s then 0 else 1) l + (l.filter short).length = l.length := by
      induction l with
      | nil => rfl
      | cons s l ih =>
        simp only [sum] at ih
        cases h : short s <;> simp [sum,h] <;> omega
    have t := split xs
    have z := split ((kept r xs).map opp)
    rw [count (kept r xs) (fun _ v => subR (List.mem_filter.mp v).1),List.length_map,List.length_nil] at z
    omega
  omega

theorem exchange (m ss : Family) : sum (cap m) ss = sum (fun p => sum (price p) ss) m := by
  have dist (f g : Mask → Nat) (l : Family) :
      sum (fun p => f p + g p) l = sum f l + sum g l := by
    induction l with
    | nil => rfl
    | cons x l ih => simp only [sum] at ih;simp [sum];omega
  induction m with
  | nil =>
    change sum (fun _ => 0) ss = 0
    induction ss with
    | nil => rfl
    | cons x l ih => simp [sum] at ih ⊢;exact ih
  | cons p m ih =>
    change sum (fun s => price p s + cap m s) ss =
      sum (price p) ss + sum (fun i => sum (price i) ss) m
    rw [dist,ih]

theorem demand {r xs : Family} (sub : r ⊆ pairs) (h : Covers r xs) :
    174 * (lost r xs).length ≤ sum (cap (lost r xs)) (xs.filter short) := by
  rw [exchange]
  suffices aux : ∀ m : Family, m ⊆ lost r xs →
      174*m.length ≤ sum (fun p => sum (price p) (xs.filter short)) m from aux _ (fun _ e => e)
  intro m
  induction m with
  | nil => intro;exact Nat.le_refl _
  | cons p m ih =>
    intro s
    obtain ⟨e,n⟩ := lost_mem.mp (s (by simp : p ∈ p::m))
    have a := rowBound (sub e) (h p e) n
    have b := ih (fun _ v => s (List.mem_cons_of_mem _ v))
    rw [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm]
    exact Nat.add_le_add a b

theorem totalUpper (m ss : Family) (h : m.Nodup) (v : m ⊆ pairs) :
    sum (cap m) ss ≤ 156 * ss.length := by
  induction ss with
  | nil => exact Nat.le_refl _
  | cons s ss ih =>
    have b := Nat.le_trans (subsetSum h v (fun p => price p s)) (prices.1 s)
    rw [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm]
    exact Nat.add_le_add b ih

theorem optimum {r xs : Family} (nd : r.Nodup) (sub : r ⊆ pairs) (h : Covers r xs) :
    r.length ≤ xs.length ∧ (xs.length ≤ r.length → ∀ p ∈ r, opp p ∈ xs) := by
  have u := demand sub h
  have v := totalUpper (lost r xs) (xs.filter short) (lost_nd nd) (fun _ e => sub (lost_mem.mp e).1)
  have b := tally nd sub xs
  refine ⟨by omega,fun k p hp => ?_⟩
  apply Classical.byContradiction;intro q
  have := List.length_pos_of_mem (lost_mem.mpr ⟨hp,q⟩)
  omega
end Zhu.Local
