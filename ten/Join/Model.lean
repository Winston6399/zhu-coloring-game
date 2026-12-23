import Join.Masks
import Join.Space
namespace Join.Control
variable {k : Nat} {s : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}
def tag (x : V) := if kind x = 256 then 0 else kind x
structure Model (s : Board k) (z : S) (f : Fin k → Nat) (l : List (Fin k)) : Prop where
  cols : l.Nodup
  cover : ∀ c, c ∈ l
  cs : z.cs = l.map f
  u : z.u = room s 1
  a : z.a = room s 2
  e : z.e = room s 4
  d : z.d = room s 8
  h : z.h = room s 16
  w : z.w = room s 512
  space : Space s z.t
  ok : Proper s
  solo : ∀ c, has (f c) 31 = false → multi (f c) = false →
    ∀ y w, kind y = 32 → kind w = 32 → s y = some c → s w = some c → y = w
  flags : ∀ c m, has (f c) m = true ↔ ∃ y, has (tag y) m ∧ s y = some c
def Sim (s : Board k) (z : S) := ∃ f l, Model s z f l

theorem index (o : Model s z f l) (i) (hi : i < l.length) :
    code z i = f l[i] := by
  rw [code,o.cs,List.getElem?_eq_getElem (by simpa using hi),List.getElem_map];rfl

theorem advance_sim (o : Model s z f l) (b : Bool) (r i : Nat) (hi : i < l.length)
    (x : V) (hr : r = tag x) (act : Legal s x l[i]) :
    Sim (put s x l[i]) (play b z (r,i)) := by
  let fn := upd f l[i] r
  let rel := fun c d => decide (fn c ≤ fn d)
  let ls := if r = 0 then l else l.mergeSort rel
  have pm : ls.Perm l := by unfold ls; split; exact List.Perm.refl _; exact List.mergeSort_perm _ _
  have ru (j : Nat) (m : j ≤ 16 ∨ j = 512) (n : j > 0) :
      room s j - (r == j).toNat = room (put s x l[i]) j := by
    have e : (r == j) = (kind x == j) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,hr,tag]
      split <;> omega
    rw [e,← room_update s x l[i] act.1 j]
    omega
  refine ⟨fn,ls,pm.nodup_iff.mpr o.cols,fun c => pm.symm.subset (o.cover c),?_,?_,?_,?_,?_,?_,?_,?_,
    proper_move o.ok ⟨_,_,act,rfl⟩,?_,?_⟩
  · simp only [play,index o i hi,o.cs,ls]
    by_cases a : r = 0
    · simp [a,fn,upd]
    · have eq : (l.mergeSort rel).map fn = (l.map fn).mergeSort :=
        List.map_mergeSort (fun _ _ _ _ => rfl)
      rw [if_neg a,eq]
      simp [a,fn,change_map o.cols f r i hi]
  · simp only [play,o.u]; exact ru 1 (by decide) (by decide)
  · simp only [play,o.a]; exact ru 2 (by decide) (by decide)
  · simp only [play,o.e]; exact ru 4 (by decide) (by decide)
  · simp only [play,o.d]; exact ru 8 (by decide) (by decide)
  · simp only [play,o.h]; exact ru 16 (by decide) (by decide)
  · simp only [play,o.w]; exact ru 512 (by decide) (by decide)
  · by_cases e : (r == 0 || (decide (r > 16) && r != 512)) = true
    · simpa [play,e] using any_step o.space x l[i]
    · have kx : kind x ≤ 16 ∨ kind x = 512 := by simp [hr,tag] at e;split at e <;> grind
      simpa [play,e] using ctl_step o.space x l[i] kx
  · intro d n q y w ky kw sy sw
    by_cases eq : d = l[i]
    · subst d
      simp only [fn,upd] at n q
      obtain ⟨n0,q0,avoid⟩ := old_single n q
      have noneBefore (kx : kind x = 32) (z) (kz : kind z = 32) (hz : s z = some l[i]) : False := by
        have miss := avoid (by simp [hr,tag,kx])
        exact Bool.false_ne_true (miss.symm.trans ((o.flags _ _).mpr ⟨z,by simp [tag,kz];decide,hz⟩))
      unfold put at sy sw
      split at sy <;> split at sw
      · rename_i a b;exact a.symm.trans b
      · rename_i a _;exact (noneBefore (a.symm ▸ ky) w kw sw).elim
      · rename_i _ b;exact (noneBefore (b.symm ▸ kw) y ky sy).elim
      exact o.solo _ n0 q0 y w ky kw sy sw
    simp only [fn,upd,if_neg eq] at n q
    apply o.solo _ n q _ _ ky kw
    · unfold put at sy; split at sy <;> grind
    · unfold put at sw; split at sw <;> grind
  intro d m
  by_cases e : d = l[i]
  · subst d
    simp only [fn,upd,if_true,has_bump,Bool.or_eq_true,o.flags,hr]
    constructor
    · rintro (⟨y,a,b⟩|u)
      · have n : x ≠ y := by intro q;subst y;rw [act.1] at b;contradiction
        exact ⟨y,a,by simp [put,n,b]⟩
      exact ⟨x,u,by simp [put]⟩
    rintro ⟨y,a,b⟩
    unfold put at b;split at b
    next h => subst y;exact .inr a
    exact .inl ⟨y,a,b⟩
  simp only [fn,upd,if_neg e,o.flags]
  constructor
  · rintro ⟨y,a,b⟩
    have n : x ≠ y := by intro q;subst y;rw [act.1] at b;contradiction
    exact ⟨y,a,by simp [put,n,b]⟩
  rintro ⟨y,a,b⟩
  unfold put at b;split at b
  · exact False.elim (e (Option.some.inj b).symm)
  exact ⟨y,a,b⟩
end Join.Control
