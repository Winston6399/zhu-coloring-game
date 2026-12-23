import Five.Game
import Five.Opening
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
namespace Zhu.Small
open Zhu.OpenCtl
abbrev C := Fin 5
abbrev Board5 := Board 5
abbrev palette := List.finRange 5
variable {s t : Board5} {c : C} {x : V}
variable {z : Opening} {f : C → Nat}

structure Exact (s : Board5) (z : Opening) (f : C → Nat) : Prop where
  cs : z.cs = palette.map f
  u : z.u = room s 1
  a : z.a = room s 2
  e : z.e = room s 4
  d : z.d = room s 8
  h : z.h = room s 16
  hy : z.hy = room s 1024
  gate : z.gate = room s 2048
  ok : Proper s
  flags : ∀ c m, has (f c) m = true ↔ ∃ y, has (kind y) m ∧ s y = some c

def Live (s : Board5) (z : Opening) := occurs s 1 0 ∧ ∃ f, Exact s z f
theorem atC (o : Exact s z f) (c : C) : z.cs[c.val]?.getD 0 = f c := by
  rw [o.cs,List.getElem?_eq_getElem (by simp [palette]),List.getElem_map]
  simp [palette,List.getElem_finRange]

theorem eqKind : ∀ x j, j ∈ types → (has (kind x) j = true ↔ kind x = j) := by
  intro x j h
  simp [types] at h
  have m := kind_cases x
  simp [types] at m
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases m with u|u|u|u|u|u|u|u|u|u|u|u|u <;> rw [u] <;> decide

theorem flagAt (o : Exact s z f) (c) (j) (hj : j ∈ types) :
    has (f c) j = true ↔ occurs s j c := by
  rw [o.flags];simp only [occurs,eqKind _ _ hj]

theorem advanceReal (o : Exact s z f) (lg : Legal s x c) :
    ∃ g, Exact (put s x c) (advance z (kind x) c.val) g := by
  let fn (d) := if d = c then f d ||| kind x else f d
  have step (j) : room s j - (kind x == j).toNat = room (put s x c) j := by
    rw [←room_update s x c lg.1 j,Nat.add_sub_cancel]
  refine ⟨fn,?_,?_,?_,?_,?_,?_,?_,?_,proper_move o.ok ⟨_,_,lg,rfl⟩,?_⟩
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
  · simp only [advance,o.e]; exact step _
  · simp only [advance,o.d]; exact step _
  · simp only [advance,o.h]; exact step _
  · simp only [advance,o.hy]; exact step _
  · simp only [advance,o.gate]; exact step _
  intro d m
  by_cases e : d = c
  · subst d
    simp only [fn,if_true]
    change OpenCtl.has (f c ||| kind x) m = true ↔ _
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

theorem denied : ∀ x y, has (kind y) (mask (kind x)) → adj x y := by native_decide
theorem allow : ∀ x y, kind x ≤ 16 → adj x y → has (kind y) (mask (kind x)) :=
  by native_decide

theorem projected (o : Exact s z f) (lg : Legal s x c) :
    advance z (kind x) c.val ∈ nexts z types := by
  have mem : kind x ∈ types := kind_cases x
  have a : vacant z (kind x) = true := by
    have r := (room_pos s (kind x)).mpr ⟨x,rfl,lg.1⟩
    have m := mem
    simp [types] at m
    rcases m with j|j|j|j|j|j|j|j|j|j|j|j|j <;> rw [j] at r ⊢ <;> simp [vacant,o.u,o.a,o.e,o.d,o.h,o.hy,o.gate,r]
  have n : has (f c) (mask (kind x)) ≠ true := by
    intro g;obtain ⟨y,q,h⟩ := (o.flags c _).mp g;exact lg.2 y (denied x y q) h
  refine List.mem_flatMap.mpr ⟨_,mem,?_⟩
  rw [if_pos a]
  exact List.mem_map.mpr ⟨c.val,List.mem_filter.mpr ⟨List.mem_range.mpr c.isLt,
    by rw [atC o];simp [n]⟩,rfl⟩

theorem realize (o : Exact s z f) {q} (g : q ∈ nexts z active) :
    ∃ t, Move s t ∧ ∃ f, Exact t q f := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp g
  split at h
  next av =>
    obtain ⟨i,b,rfl⟩ := List.mem_map.mp h
    obtain ⟨hi,b⟩ := List.mem_filter.mp b
    let d : C := ⟨i,List.mem_range.mp hi⟩
    have ar : r = 1 ∨ r = 16 ∨ r = 8 ∨ r = 2 ∨ r = 4 ∨ r = 2048 := by simp [active] at hr;omega
    have u : 0 < room s r := by rcases ar with rfl|rfl|rfl|rfl|rfl|rfl <;> simpa [vacant,o.u,o.h,o.d,o.a,o.e,o.gate] using av
    obtain ⟨x,j,e⟩ := (room_pos _ _).mp u
    subst r
    have lg : Legal s x d := by
      refine ⟨e,?_⟩
      intro y a p
      have eq : has (f d) (mask (kind x)) = true :=
        (o.flags d _).mpr ⟨y,(show ∀ x y, (kind x ≤ 16 ∨ kind x = 2048) → adj x y → has (kind y) (mask (kind x)) by native_decide) x y (by omega) a,p⟩
      rw [←atC o d] at eq
      exact Bool.false_ne_true (by change has (z.cs[i]?.getD 0) (mask (kind x)) = true at eq;rw [eq] at b;exact b)
    exact ⟨_,⟨_,_,lg,rfl⟩,advanceReal o lg⟩
  next => simp at h
end Zhu.Small
