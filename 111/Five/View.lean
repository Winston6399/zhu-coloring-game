import Five.OpenModel
import Five.Space
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
namespace Zhu.Small
open Zhu.OpenCtl
variable {s t : Board5} {c : C} {x : V} {z : Opening} {f : C → Nat}
theorem realizeCtl (o : Exact s z f) {q} (g : q ∈ nexts z [8,2,4]) :
    ∃ x c, (kind x ≤ 16 ∧ kind x ≠ 1) ∧ Legal s x c ∧ ∃ f, Exact (put s x c) q f := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp g
  split at h
  next av =>
    obtain ⟨i,b,rfl⟩ := List.mem_map.mp h
    obtain ⟨hi,b⟩ := List.mem_filter.mp b
    let d : C := ⟨i,List.mem_range.mp hi⟩
    have ar : r = 1 ∨ r = 16 ∨ r = 8 ∨ r = 2 ∨ r = 4 := by simp at hr;omega
    have u : 0 < room s r := by rcases ar with rfl|rfl|rfl|rfl|rfl <;> simpa [vacant,o.u,o.h,o.d,o.a,o.e] using av
    obtain ⟨x,j,e⟩ := (room_pos _ _).mp u
    subst r
    have lg : Legal s x d := by
      refine ⟨e,?_⟩
      intro y a p
      have eq : has (f d) (mask (kind x)) = true :=
        (o.flags d _).mpr ⟨y,allow x y (by omega) a,p⟩
      rw [←atC o d] at eq
      exact Bool.false_ne_true (by change has (z.cs[i]?.getD 0) (mask (kind x)) = true at eq;rw [eq] at b;exact b)
    exact ⟨_,_,by simp at hr;constructor <;> omega,lg,advanceReal o lg⟩
  next => simp at h

theorem tag543 : ∀ x, has (kind x) 543 = true ↔ kind x ≤ 16 := by native_decide
def Held (s : Board5) (c : C) := ∃ y, kind y ≤ 16 ∧ s y = some c
theorem distr (a b c : Nat) : (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  rw [Nat.and_comm,Nat.and_or_distrib_left,Nat.and_comm c a,Nat.and_comm c b]
theorem clipped (x r : Nat) (a : 10239 &&& r = r) : has (x &&& 10239) r = has x r := by
  simp only [has,Nat.and_assoc,a]

theorem marked (o : Exact s z f) (d) : mark (f d) = 512 ↔ Held s d := by
  have eq : mark (f d) = 512 ↔ has (f d) 543 = true := by
    unfold mark
    split
    · simp_all
    next n =>
      have ne : f d &&& 10239 ≠ 512 := fun g => n (by rw [←clipped _ 543 (by decide),g];decide)
      simp [ne,n]
  rw [eq,o.flags]
  simp only [Held,tag543]

theorem markJoin (x r : Nat) : mark (mark x ||| r) = mark (x ||| r) := by
  by_cases h : has x 543
  · simp [mark,has_or,h,show has 512 543 = true by decide]
  rw [show mark x = x &&& 10239 by simp [mark,h]]
  simp only [mark,has_or,clipped _ 543 (by decide),distr,
    Nat.and_assoc,show 10239 &&& 10239 = (10239 : Nat) by decide]

theorem readV (z : Opening) (i : Nat) :
    (view z).cs[i]?.getD 0 = mark (z.cs[i]?.getD 0) := by
  simp only [view,List.getElem?_map]
  cases z.cs[i]? <;> rfl

theorem viewAdvance (z : Opening) (r i) :
    view (advance (view z) r i) = view (advance z r i) := by
  simp only [advance,readV]
  simp only [view,List.map_set,List.map_map,markJoin]
  have eq : mark ∘ mark = mark := by
    funext x
    simpa using markJoin x 0
  rw [eq]

theorem nextView {q} (h : q ∈ nexts z types) :
    ∃ t ∈ nexts (view z) types, view t = view q := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp h
  split at h
  next av =>
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    obtain ⟨it,ok⟩ := List.mem_filter.mp hi
    have good : has 512 (mask r) = false := by
      simp [types] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    refine ⟨_,List.mem_flatMap.mpr ⟨r,hr,?_⟩,viewAdvance z r i⟩
    have openR : vacant (view z) r := by
      simp [types] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [vacant,view] at av ⊢ <;> assumption
    rw [if_pos openR]
    refine List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨it,?_⟩,rfl⟩
    rw [readV,mark]
    split
    · simp [good]
    simp only [Bool.not_eq_true'] at ok ⊢
    apply Bool.eq_false_iff.mpr
    intro yes
    unfold has at ok yes
    simp only [bne_iff_ne] at yes
    simp at ok
    apply yes
    rw [Nat.and_assoc,Nat.and_comm 10239,← Nat.and_assoc,ok,Nat.zero_and]
  next => simp at h

theorem assigned {q} (h : q ∈ assign (view z)) :
    ∃ t ∈ nexts z [8,2,4], view t = view q := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp h
  split at h
  next av =>
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    obtain ⟨it,ok⟩ := List.mem_filter.mp hi
    have rc : r ∈ [8,2,4] := hr
    refine ⟨_,List.mem_flatMap.mpr ⟨r,rc,?_⟩,(viewAdvance z r i).symm⟩
    rw [if_pos (show vacant z r by simp at hr;rcases hr with rfl|rfl|rfl <;> exact av)]
    refine List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨it,?_⟩,rfl⟩
    rw [readV,mark] at ok
    split at ok
    · simp at ok
    have q := (Bool.and_eq_true_iff.mp ok).2
    have a : 10239 &&& mask r = mask r := by
      simp at hr
      rcases hr with rfl|rfl|rfl <;> decide
    rwa [clipped _ _ a] at q
  next => simp at h

theorem staticView (o : Exact s z f) (h : Held s c) (j : kind x = 32) :
    view (advance z (kind x) c.val) = view z := by
  have g := (marked o c).mpr h
  have e : mark (f c ||| 32) = mark (f c) := by
    rw [←markJoin,g];rfl
  simp only [advance,atC o c,j,view,List.map_set,e]
  have set : (z.cs.map mark).set c.val (mark (f c)) = z.cs.map mark := by
    apply List.ext_getElem
    · simp
    intro i a b
    rw [List.getElem_set]
    split
    next hi =>
      subst i
      rw [List.getElem_map]
      have := atC o c
      rw [List.getElem?_eq_getElem (by simpa using b)] at this
      exact congrArg mark this.symm
    rfl
  simp [set]

theorem idleView (o : Exact s z f) (c : C) (j : kind x = 2048 ∨ kind x = 4096) :
    view (advance z (kind x) c.val) = view z := by
  have e : mark (f c ||| kind x) = mark (f c) := by
    rcases j with h|h <;> simp [mark,h,distr,has]
  simp only [advance,atC o c,view,List.map_set,e]
  have set : (z.cs.map mark).set c.val (mark (f c)) = z.cs.map mark := by
    apply List.ext_getElem
    · simp
    intro i a b
    rw [List.getElem_set]
    split
    next hi =>
      subst i
      rw [List.getElem_map]
      have := atC o c
      rw [List.getElem?_eq_getElem (by simpa using b)] at this
      exact congrArg mark this.symm
    rfl
  rcases j with h|h <;> simp [set,h]

theorem allHeld (o : Exact s z f) : done (view z) = true ↔ ∀ c, Held s c := by
  simp only [done,view,o.cs,List.all_eq_true,beq_iff_eq,List.mem_map]
  constructor
  · intro h c
    exact (marked o c).mp (h _ ⟨_,⟨_,range_mem c,rfl⟩,rfl⟩)
  rintro h _ ⟨_,⟨c,_,rfl⟩,rfl⟩
  exact (marked o c).mpr (h c)

def Guard (s : Board5) := ∃ z f n, Exact s z f ∧ defend n (view z)
theorem guardClean (g : Guard s) (e : s x = some c) (j : kind x = 32) : Held s c := by
  obtain ⟨z,f,n,o,h⟩ := g
  by_cases d : done (view z)
  · exact (allHeld o).mp d c
  have cl : clean (view z) := by
    cases n with
    | zero => exact False.elim (d h)
    | succ n => exact (Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp h).resolve_left d)).1
  have no := List.all_eq_true.mp cl (mark (f c)) (by
    rw [view,o.cs];exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,range_mem c,rfl⟩,rfl⟩)
  have yes := (flagAt o c 32 (by decide)).mpr ⟨_,j,e⟩
  apply (marked o c).mp
  unfold mark at no ⊢
  split <;> simp_all [clipped _ 32 (by decide)]
end Zhu.Small
