import Five.Masks
import Five.Adaptive
set_option maxHeartbeats 1200000
namespace Zhu.Control
variable {k : Nat} {s : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}
def tag (x : V) := if kind x = 256 ∨ kind x = 2048 ∨ kind x = 4096 then 0 else if kind x = 1024 then 1216 else if kind x = 8192 then 32 else kind x
structure Model (s : Board k) (z : S) (f : Fin k → Nat) (l : List (Fin k)) : Prop where
  cols : l.Nodup
  cover : ∀ c, c ∈ l
  cs : z.cs = l.map f
  u : z.u = room s 1
  a : z.a = room s 2
  e : z.e = room s 4
  d : z.d = room s 8
  h : z.h = room s 16
  hy : z.hy = (s 41).isSome.toNat
  bound : z.hy ≤ z.t
  limit : z.o ≤ 1
  timer : z.age ≤ 2
  backed : ∀ c, has (f c) 256 → Backed s c z.age
  space : Space s (z.t - z.hy)
  held : z.o = 1 → hit s wide
  ok : Proper s
  flags : ∀ c m, has 256 m = false → (has (f c) m = true ↔ ∃ y, has (tag y) m ∧ s y = some c)
def Sim (s : Board k) (z : S) := ∃ f l, Model s z f l

theorem index (o : Model s z f l) (i) (hi : i < l.length) :
    code z i = f l[i] := by
  rw [code,o.cs,List.getElem?_eq_getElem (by simpa using hi),List.getElem_map];rfl

theorem Model.budget (o : Model s z f l) : used s ≤ paid z := by
  have h := o.space
  unfold Space at h
  unfold paid
  have q := o.limit
  by_cases e : z.o = 1
  · rw [o.held e] at h
    simp at h
    omega
  omega

theorem ink_low (b r m) (lo : has 256 m = false) : has (ink b r) m = has r m := by
  unfold ink
  split
  next h =>
    have e : r = 64 := by simpa using (Bool.and_eq_true_iff.mp h).2
    rw [e,show 320 = (64 ||| 256 : Nat) by decide,has_or,lo,Bool.or_false]
  rfl

theorem isHy : ∀ x, tag x = 1216 ↔ x = 41 := by native_decide

theorem advance_sim (o : Model s z f l) (b : Bool) (r i : Nat) (hi : i < l.length)
    (x : V) (hr : r = tag x) (act : Legal s x l[i])
    (paid : b = true → r = 128 → hit s wide ∨ wide x)
    (seed : b = true → r = 64 → (∀ c, has (f c) 256 = false) ∧ Backed (put s x l[i]) l[i] 2) :
    Sim (put s x l[i]) (play b z (r,i)) := by
  let fn := upd f l[i] (ink b r)
  let rel := fun c d => decide (fn c ≤ fn d)
  let ls := if r = 0 then l else l.mergeSort rel
  have pm : ls.Perm l := by unfold ls; split; exact List.Perm.refl _; exact List.mergeSort_perm _ _
  have ru (j : Nat) (m : j ≤ 16) (n : j > 0) :
      room s j - (r == j).toNat = room (put s x l[i]) j := by
    have e : (r == j) = (kind x == j) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,hr,tag]
      split <;> first | omega | split <;> first | omega | split <;> omega
    rw [e,← room_update s x l[i] act.1 j]
    omega
  have hx : (r = 1216 ↔ x = 41) := hr ▸ isHy x
  have cap := o.bound
  have age := o.timer
  refine ⟨fn,ls,pm.nodup_iff.mpr o.cols,fun c => pm.symm.subset (o.cover c),?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,proper_move o.ok ⟨_,_,act,rfl⟩,?_⟩
  · simp only [play,index o i hi,o.cs,ls]
    by_cases a : r = 0
    · simp [a,fn,upd,ink]
    · have eq : (l.mergeSort rel).map fn = (l.map fn).mergeSort :=
        List.map_mergeSort (fun _ _ _ _ => rfl)
      rw [if_neg a,eq]
      simp [a,fn,change_map o.cols f (ink b r) i hi]
  · simp only [play,o.u]; exact ru 1 (by decide) (by decide)
  · simp only [play,o.a]; exact ru 2 (by decide) (by decide)
  · simp only [play,o.e]; exact ru 4 (by decide) (by decide)
  · simp only [play,o.d]; exact ru 8 (by decide) (by decide)
  · simp only [play,o.h]; exact ru 16 (by decide) (by decide)
  · by_cases h : x = 41
    · subst x
      simp [play,hx.mpr rfl,o.hy,act.1,put]
    simp [play,mt hx.mp h,put,h,o.hy]
  · by_cases e : r = 1216
    · simp [play,e,cap]
    simp [play,show (r == 1216) = false by simp [e]];omega
  · simp only [play]
    split
    · exact Nat.le_refl _
    exact o.limit
  · simp only [play]
    split <;> omega
  · intro c mark
    simp only [play]
    split
    next h =>
      obtain ⟨hb,h64⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨old,bk⟩ := seed hb (by simpa using h64)
      by_cases eq : c = l[i]
      · subst c;exact bk
      simp [fn,upd,eq,old] at mark
    next h =>
      have old : has (f c) 256 := by
        have nr : has r 256 = false := by rw [hr];exact (show ∀ x, has (tag x) 256 = false by native_decide) x
        by_cases eq : c = l[i]
        · simpa [fn,upd,eq,ink,h,has_or,nr] using mark
        simpa [fn,upd,eq] using mark
      exact Backed.move age (o.backed c old) x _ act _ (by
        rw [hr];exact (show ∀ x, fee (tag x) = 0 → ∀ a, sector a x ≠ true by native_decide) x)
  · by_cases hh : r = 1216
    · have kh := (show ∀ x, tag x = 1216 → kind x = 1024 by native_decide) x (hr ▸ hh)
      simpa [play,hh] using hybrid_space o.space x l[i] kh
    have ne : (r == 1216) = false := by simp [hh]
    by_cases e : (r == 0 || decide (r > 16)) = true
    · have f1 : z.t + 1 - z.hy = z.t - z.hy + 1 := by omega
      simpa [play,e,ne,f1] using any_step o.space x l[i]
    · have kx : kind x ≤ 16 := by
        rw [hr] at e
        exact (show ∀ x, ¬(tag x == 0 || decide (tag x > 16)) = true → kind x ≤ 16 by native_decide) x e
      simpa [play,e,ne] using ctl_step o.space x l[i] kx
  · intro q
    rw [hitPut]
    simp only [play] at q
    split at q
    next test =>
      have g := Bool.and_eq_true_iff.mp test
      exact paid g.1 (by simpa using g.2)
    exact .inl (o.held q)
  intro d m lo
  by_cases e : d = l[i]
  · subst d
    simp only [fn,upd,if_true,has_or,Bool.or_eq_true,o.flags _ _ lo,ink_low _ _ _ lo,hr]
    constructor
    · rintro (⟨y,a,b⟩|u)
      · have n : x ≠ y := by intro q;subst y;rw [act.1] at b;contradiction
        exact ⟨y,a,by simp [put,n,b]⟩
      exact ⟨x,u,by simp [put]⟩
    rintro ⟨y,a,b⟩
    unfold put at b;split at b
    next h => subst y;exact .inr a
    exact .inl ⟨y,a,b⟩
  simp only [fn,upd,if_neg e,o.flags _ _ lo]
  constructor
  · rintro ⟨y,a,b⟩
    have n : x ≠ y := by intro q;subst y;rw [act.1] at b;contradiction
    exact ⟨y,a,by simp [put,n,b]⟩
  rintro ⟨y,a,b⟩
  unfold put at b;split at b
  · exact False.elim (e (Option.some.inj b).symm)
  exact ⟨y,a,b⟩
end Zhu.Control
