import Barrier.Ink
namespace Zhu.Control
variable {g : Layout} {s : B g} {z : S} {f : C → Nat} {l : List C}
structure Model (s : B g) (z : S) (f : C → Nat) (l : List C) : Prop where
  cols : l.Nodup
  cover : ∀ c, c ∈ l
  cs : z.cs = l.map f
  u : z.u = room s 1
  a : z.a = room s 2
  e : z.e = room s 4
  d : z.d = room s 8
  h : z.h = room s 16
  space : Space s z.t
  ok : Proper s
  root : ∀ c, has (f c) 4096 → ∃ y, kind y = 4096 ∧ s y = some c
  spoil : ∀ c j y, kind y = 32 → adj (site g j) y → s y = some c → has (f c) (8*bit j)
  flags : ∀ c m, low m → (has (f c) m = true ↔ ∃ y, has (tag y) m ∧ s y = some c)
def Sim (s : B g) (z : S) := ∃ f l, Model s z f l
theorem index (o : Model s z f l) (i) (hi : i < l.length) : code z i = f l[i] := by
  rw [code,o.cs,List.getElem?_eq_getElem (by simpa using hi),List.getElem_map];rfl
theorem advance (o : Model s z f l) (b : Bool) (r i : Nat) (hi : i < l.length)
    (x : V g) (hr : fits b r x) (act : Legal s x l[i]) :
    Sim (put s x l[i]) (play b z (r,i)) := by
  let v := ink b r (f l[i])
  let fn := upd f l[i] v
  let rel := fun c d => decide (fn c ≤ fn d)
  let ls := l.mergeSort rel
  have pm : ls.Perm l := List.mergeSort_perm _ _
  obtain ⟨tg,rt,sp,_,cnt⟩ := good hr (f l[i])
  have ru (j : Nat) (m : j ∈ [1,2,4,8,16]) :
      room s j - (r == j).toNat = room (put s x l[i]) j := by
    rw [cnt j m,←room_update s x l[i] act.1 j (by simp at m;omega)]
    omega
  have keep := extends_move (show Move s (put s x l[i]) from ⟨_,_,act,rfl⟩)
  refine ⟨fn,ls,pm.nodup_iff.mpr o.cols,fun c => pm.symm.subset (o.cover c),?_,?_,?_,?_,?_,?_,
    o.space.step hr,proper_move o.ok ⟨_,_,act,rfl⟩,?_,?_,?_⟩
  · have sort : (l.mergeSort rel).map fn = (l.map fn).mergeSort :=
      List.map_mergeSort (fun _ _ _ _ => rfl)
    rw [sort, show fn = upd f l[i] v from rfl, change_map o.cols f v i hi]
    simp only [play,index o i hi,o.cs];rfl
  · simp only [play,o.u,ru 1 (by decide)]
  · simp only [play,o.a,ru 2 (by decide)]
  · simp only [play,o.e,ru 4 (by decide)]
  · simp only [play,o.d,ru 8 (by decide)]
  · simp only [play,o.h,ru 16 (by decide)]
  · intro d h
    have old : has (f d) 4096 → ∃ y, kind y = 4096 ∧ put s x l[i] y = some d := by
      intro u; obtain ⟨y,k,p⟩ := o.root d u; exact ⟨y,k,keep _ _ p⟩
    by_cases e : d = l[i]
    · subst d
      simp only [fn,upd,if_true,has_or,Bool.or_eq_true] at h
      exact h.elim old (fun u => ⟨x,rt u,by simp [put]⟩)
    exact old (by simpa [fn,upd,e] using h)
  · intro d j y k a h
    by_cases e : x = y
    · subst y
      have de : l[i] = d := by simpa [put] using h
      subst d
      simp only [fn,upd,if_true,has_or,Bool.or_eq_true]
      exact .inr (sp j k a)
    have old := o.spoil d j y k a (by simpa [put,e] using h)
    by_cases m : d = l[i]
    · subst d; simp [fn,upd,has_or,old]
    · simpa [fn,upd,m] using old
  intro d m lo
  by_cases e : d = l[i]
  · subst d
    simp only [fn,upd,if_true,v,has_or,Bool.or_eq_true,o.flags _ _ lo,clip lo tg]
    constructor
    · rintro (⟨y,a,q⟩|u)
      · exact ⟨y,a,keep _ _ q⟩
      exact ⟨x,u,by simp [put]⟩
    rintro ⟨y,a,q⟩
    unfold put at q;split at q
    next h => subst y;exact .inr a
    exact .inl ⟨y,a,q⟩
  simp only [fn,upd,if_neg e,o.flags _ _ lo]
  constructor
  · rintro ⟨y,a,q⟩;exact ⟨y,a,keep _ _ q⟩
  rintro ⟨y,a,q⟩
  unfold put at q;split at q
  · exact False.elim (e (Option.some.inj q).symm)
  exact ⟨y,a,q⟩
end Zhu.Control
