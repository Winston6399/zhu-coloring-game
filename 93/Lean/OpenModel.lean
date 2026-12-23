import Lean.Two
namespace Zhu.Six
open Zhu.Control
variable {s t : Board6} {c : C} {x : V} {a : Fin 9} {l : Fin 1} {i : Fin 6}
variable {z : Opening} {f : C → Nat}

structure Exact (s : Board6) (z : Opening) (f : C → Nat) : Prop where
  cs : z.cs = palette.map f
  u : z.u = room s 1
  a : z.a = room s 2
  d : z.d = room s 4
  h : z.h = room s 8
  ok : Proper s
  flags : ∀ c m, has (f c) m = true ↔ ∃ y, has (kind y) m ∧ s y = some c

def Live (s : Board6) (z : Opening) := occurs s 1 0 ∧ ∃ f, Exact s z f
theorem atC (o : Exact s z f) (c : C) : z.cs[c.val]?.getD 0 = f c := by
  rw [o.cs,List.getElem?_eq_getElem (by simp [palette]),List.getElem_map]
  simp [palette,List.getElem_finRange]

theorem eqKind : ∀ x j, j ∈ types → (has (kind x) j = true ↔ kind x = j) := by
  intro x j h
  simp [types] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases kind_cases x with u|u|u|u|u|u|u <;> rw [u] <;> decide

theorem flagAt (o : Exact s z f) (c) (j) (hj : j ∈ types) :
    has (f c) j = true ↔ occurs s j c := by
  rw [o.flags];simp only [occurs,eqKind _ _ hj]

theorem advanceReal (o : Exact s z f) (lg : Legal s x c) :
    ∃ g, Exact (put s x c) (advance z (kind x) c.val) g := by
  let fn (d) := if d = c then f d ||| kind x else f d
  have step (j) : room s j - (kind x == j).toNat = room (put s x c) j := by
    rw [←room_update s x c lg.1 j,Nat.add_sub_cancel]
  refine ⟨fn,?_,?_,?_,?_,?_,proper_move o.ok ⟨_,_,lg,rfl⟩,?_⟩
  · simp only [advance,atC o c]
    rw [o.cs]
    apply List.ext_getElem
    · simp
    intro i a b
    rw [List.getElem_set,List.getElem_map,List.getElem_map]
    have eq : palette[i]'(by simpa using b) = c ↔ c.val = i := by
      rw [Fin.ext_iff];simp [palette,List.getElem_finRange,eq_comm]
    by_cases h : c.val = i
    · simp [fn,h,eq.mpr h]
    simp only [fn,if_neg h,if_neg (mt eq.mp h)]
  · simp only [advance,o.u]; exact step _
  · simp only [advance,o.a]; exact step _
  · simp only [advance,o.d]; exact step _
  · simp only [advance,o.h]; exact step _
  intro d m
  by_cases e : d = c
  · subst d
    simp only [fn,if_true]
    change Control.has (f c ||| kind x) m = true ↔ _
    rw [has_or,Bool.or_eq_true]
    change has (f c) m = true ∨ has (kind x) m = true ↔ _
    rw [o.flags]
    constructor
    · rintro (⟨y,a,b⟩|r)
      · exact ⟨y,a,by simp [put,b]⟩
      exact ⟨x,r,by simp [put]⟩
    rintro ⟨y,a,b⟩
    unfold put at b;split at b
    next h => subst y;exact .inr a
    exact .inl ⟨y,a,b⟩
  simp only [fn,if_neg e,o.flags]
  constructor
  · rintro ⟨y,a,b⟩
    have n : x ≠ y := by intro q;subst y;rw [lg.1] at b;contradiction
    exact ⟨y,a,by simp [put,n,b]⟩
  rintro ⟨y,a,b⟩
  unfold put at b;split at b
  · exact False.elim (e (Option.some.inj b).symm)
  exact ⟨y,a,b⟩

theorem denied : ∀ x y, has (kind y) (forbid (kind x)) → adj x y := by native_decide
theorem allow : ∀ x y, (kind x = 1 ∨ kind x = 8) → adj x y → has (kind y) (forbid (kind x)) :=
  by native_decide

theorem projected (o : Exact s z f) (lg : Legal s x c) :
    advance z (kind x) c.val ∈ nexts z types := by
  have mem : kind x ∈ types := by simp [types];exact kind_cases x
  have a : vacant z (kind x) = true := by
    have r := Ucount lg.1
    rcases kind_cases x with j|j|j|j|j|j|j <;> rw [j] at r ⊢ <;> simp [vacant,o.u,o.a,o.d,o.h,r]
  have n : has (f c) (forbid (kind x)) ≠ true := by
    intro g;obtain ⟨y,q,h⟩ := (o.flags c _).mp g;exact lg.2 y (denied x y q) h
  refine List.mem_flatMap.mpr ⟨_,mem,?_⟩
  rw [if_pos a]
  exact List.mem_map.mpr ⟨c.val,List.mem_filter.mpr ⟨List.mem_range.mpr c.isLt,
    by rw [atC o];simp [n]⟩,rfl⟩

theorem realize (o : Exact s z f) {q} (g : q ∈ nexts z [1,8]) :
    ∃ t, Move s t ∧ ∃ f, Exact t q f := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp g
  split at h
  next av =>
    obtain ⟨i,b,rfl⟩ := List.mem_map.mp h
    obtain ⟨hi,b⟩ := List.mem_filter.mp b
    let d : C := ⟨i,List.mem_range.mp hi⟩
    have ar : r = 1 ∨ r = 8 := by simpa using hr
    have u : 0 < room s r := by rcases ar with rfl|rfl <;> simpa [vacant,o.u,o.h] using av
    obtain ⟨x,j,e⟩ := (room_pos _ _).mp u
    subst r
    have lg : Legal s x d := by
      refine ⟨e,?_⟩
      intro y a p
      have eq : has (f d) (forbid (kind x)) = true :=
        (o.flags d _).mpr ⟨y,allow x y ar a,p⟩
      rw [←atC o d] at eq
      exact Bool.false_ne_true (by change has (z.cs[i]?.getD 0) (forbid (kind x)) = true at eq;rw [eq] at b;exact b)
    exact ⟨_,⟨_,_,lg,rfl⟩,advanceReal o lg⟩
  next => simp at h
end Zhu.Six
