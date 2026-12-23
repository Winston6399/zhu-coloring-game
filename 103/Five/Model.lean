import Five.Ink
import Five.Adaptive
set_option maxHeartbeats 2400000
namespace Zhu.Control
variable {k : Nat} {s : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

def Bonus (s : Board k) := Marked s ∧ ∃ v, occurs s 4 v
structure Model (s : Board k) (z : S) (f : Fin k → Nat) (l : List (Fin k)) : Prop where
  cols : l.Nodup
  cover : ∀ c, c ∈ l
  cs : z.cs = l.map f
  u : z.u = room s 1
  a : z.a = room s 2
  e : z.e = room s 4
  d : z.d = room s 8
  h : z.h = room s 16
  hy : z.hy = (s 35).isSome.toNat
  sn : z.sn = occupied s
  bound : z.hy + z.sn ≤ z.t
  limit : z.o ≤ 1
  danger : ∀ c, poison (f c) ≥ 3 ∨ px s c + py s c ≤ poison (f c)
  backed : ∀ c, Backed s c (age (f c))
  space : Space s (z.t - z.hy - z.sn)
  held : z.o = 1 → hit s wide
  extra : z.bonus → Bonus s
  score : z.bonus = false → Score s X Y (z.t-z.hy-z.sn) ∧ Score s Y X (z.t-z.hy-z.sn) ∧
    (used s + (hit s wide).toNat = z.t-z.hy-z.sn → Rigid s)
  ok : Proper s
  flags : ∀ c m, low m → (has (f c) m = true ↔ ∃ y, has (tag y) m ∧ s y = some c)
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


theorem Model.fresh (o : Model s z f l) (c) (e : has (f c) 64 = false) : age (f c) = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro p
  obtain ⟨x,a,b,_⟩ := o.backed c p
  exact Bool.false_ne_true (e.symm.trans ((o.flags c 64 (by rfl)).mpr ⟨x,by rw [tag,a];decide,b⟩))

theorem specialNo (o : Model s z f l) (sn : z.sn = 0) (c) : age (f c) = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro p
  obtain ⟨x,a,b,_⟩ := o.backed c p
  have := lossSaving (s:=s) (c:=c) ⟨x,a,b⟩
  rw [←o.sn,sn] at this;omega

def Rare (s : Board k) (z : S) (x : V) (c : Fin k) :=
  z.sn = 0 ∧ Space (put s x c) (z.t-z.hy-z.sn) ∧ Bonus (put s x c)

theorem advance_sim (o : Model s z f l) (b : Bool) (r i : Nat) (hi : i < l.length)
    (x : V) (hr : fits r x) (act : Legal s x l[i])
    (paid : b = true → r = 128 → hit s wide ∨ wide x)
    (seed : b = true → r = 64 → has (f l[i]) 64 = false ∧ Backed (put s x l[i]) l[i] (seedAge z))
    (rare : r = 16384 → Rare s z x l[i]) :
    Sim (put s x l[i]) (play b z (r,i)) := by
  let df := fun c => fade r (f c)
  let add := ink z b r (f l[i])
  let fn := upd df l[i] add
  let rel := fun c d => decide (fn c ≤ fn d)
  let ls := l.mergeSort rel
  have pm : ls.Perm l := List.mergeSort_perm _ _
  obtain ⟨tg,cnt,hx,sx,rx⟩ := fitsFacts hr
  have ru (j : Nat) (m : j ≤ 16) (n : j > 0) :
      room s j - (r == j).toNat = room (put s x l[i]) j := by
    rw [cnt j n m,←room_update s x l[i] act.1 j]
    omega
  have cap := o.bound
  have ar : r ≠ 16384 → r = tag x := fun q => by simpa [q] using tg
  have new : (play b z (r,i)).t - (play b z (r,i)).hy - (play b z (r,i)).sn =
      z.t-z.hy-z.sn + fee r := by simp only [play];omega
  refine ⟨fn,ls,pm.nodup_iff.mpr o.cols,fun c => pm.symm.subset (o.cover c),?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,proper_move o.ok ⟨_,_,act,rfl⟩,?_⟩
  · have sort : (l.mergeSort rel).map fn = (l.map fn).mergeSort :=
      List.map_mergeSort (fun _ _ _ _ => rfl)
    rw [sort]
    simp only [play,index o i hi,o.cs,List.map_map]
    split
    next h =>
      have zero : add = 0 := by
        rcases Bool.or_eq_true_iff.mp h with e|e
        · have u := beq_iff_eq.mp e;subst r;simp [add,ink]
        have u := beq_iff_eq.mp e;subst r;simp [add,ink]
      have e : fn = df := by funext c; simp [fn,upd,zero]
      rw [e];rfl
    rw [show fn = upd df l[i] add from rfl, change_map o.cols df add i hi]
    rfl
  · simp only [play,o.u]; exact ru 1 (by decide) (by decide)
  · simp only [play,o.a]; exact ru 2 (by decide) (by decide)
  · simp only [play,o.e]; exact ru 4 (by decide) (by decide)
  · simp only [play,o.d]; exact ru 8 (by decide) (by decide)
  · simp only [play,o.h]; exact ru 16 (by decide) (by decide)
  · by_cases h : x = 35
    · subst x
      simp [play,hx.mpr rfl,o.hy,act.1,put]
    simp [play,mt hx.mp h,put,h,o.hy]
  · simp only [play,o.sn,occupy act]
    rw [show (r == 64) = (kind x == 64) by exact Bool.eq_iff_iff.mpr (by simpa using sx)]
  · simp only [play];omega
  · simp only [play];split
    · exact Nat.le_refl _
    exact o.limit
  · intro c
    have a := toxTotal (s:=s) (v:=c) x l[i]
    have g := o.danger c
    by_cases e : c = l[i]
    · subst c
      simp only [fn,upd,df,add,if_true]
      have d := inkPoison z b r (f l[i]) hr
      dsimp only at d
      by_cases u : kind x = 32 <;> simp [u] at d a <;> omega
    simp only [fn,upd,if_neg e,df,fadePoison]
    rw [if_neg (fun h => e h.2.symm)] at a
    omega
  · have aux (c) : Backed (put s x l[i]) c (age (f c) - fee r) := by
      by_cases j : r = 16384
      · rw [specialNo o (rare j).1]
        intro bad;omega
      exact Backed.move (o.backed _) _ _ act (fee r) (by rw [ar j];exact tagFree _)
    intro c
    by_cases e : c = l[i]
    · subst c
      simp only [fn,upd,df,add,if_true]
      by_cases u : b = true ∧ r = 64
      · obtain ⟨f0,bk⟩ := seed u.1 u.2
        rw [u.1,u.2,ageInk _ _ (o.fresh _ f0)];exact bk
      rw [inkAge _ _ _ _ _ hr u]
      exact aux _
    · simp only [fn,upd,if_neg e,df,fadeAge]
      exact aux _
  · rw [new]
    by_cases j : r = 16384
    · rw [j];exact (rare j).2.1
    have le : cost x ≤ fee r := by rw [ar j];exact tagCost x
    have a := regionStep (s:=s) X (.inl rfl) x l[i]
    have g := regionStep (s:=s) Y (.inr rfl) x l[i]
    have u := wideStep (s:=s) x l[i]
    have old := o.space
    unfold Space at old ⊢
    rw [totalUsed] at old ⊢
    unfold nx ny at old ⊢
    unfold cost at le;omega
  · intro q
    rw [hitPut]
    simp only [play] at q
    split at q
    next test =>
      have g := Bool.and_eq_true_iff.mp test
      exact paid g.1 (by simpa using g.2)
    exact .inl (o.held q)
  · simp only [play,Bool.or_eq_true,beq_iff_eq]
    rintro (e|e)
    · obtain ⟨mk,u,q⟩ := o.extra e
      have ext := extends_move (show Move s (put s x l[i]) from ⟨_,_,act,rfl⟩)
      exact ⟨mk.extend q ext,u,occ_ext ext q⟩
    exact (rare e).2.2
  · intro u
    rw [new]
    have no : z.bonus = false ∧ r ≠ 16384 := by simpa [play] using u
    have le : cost x ≤ fee r := by rw [ar no.2];exact tagCost x
    obtain ⟨p,q,t⟩ := o.score no.1
    exact ⟨p.step (.inl ⟨rfl,rfl⟩) x _ _ le,q.step (.inr ⟨rfl,rfl⟩) x _ _ le,
      Rigid.step t o.space x _ le⟩
  intro d m lo
  by_cases e : d = l[i]
  · subst d
    simp only [fn,upd,if_true,df,add,has_or,Bool.or_eq_true,fadeLow _ _ _ lo,o.flags _ _ lo,inkLow _ _ _ _ _ lo hr]
    constructor
    · rintro (⟨y,a,b⟩|u)
      · have n : x ≠ y := by intro q;subst y;rw [act.1] at b;contradiction
        exact ⟨y,a,by simp [put,n,b]⟩
      exact ⟨x,u,by simp [put]⟩
    rintro ⟨y,a,b⟩
    unfold put at b;split at b
    next h => subst y;exact .inr a
    exact .inl ⟨y,a,b⟩
  simp only [fn,upd,if_neg e,df,fadeLow _ _ _ lo,o.flags _ _ lo]
  constructor
  · rintro ⟨y,a,b⟩
    have n : x ≠ y := by intro q;subst y;rw [act.1] at b;contradiction
    exact ⟨y,a,by simp [put,n,b]⟩
  rintro ⟨y,a,b⟩
  unfold put at b;split at b
  · exact False.elim (e (Option.some.inj b).symm)
  exact ⟨y,a,b⟩
end Zhu.Control
