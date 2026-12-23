import Lean.Order
import Lean.Design
namespace Zhu.Control
variable {k : Nat} {s : Board k} {z : S}

structure Tags (s : Board k) (f : Fin k → Nat) : Prop where
  exacts : ∀ d j, j ∈ [1,2,4,8,16] → (has (f d) j = true ↔ occurs s j d)
  sat : ∀ d, has (f d) 64 → occurs s 32 d
  once : ∀ d, has (f d) 128 = false → ∀ a b, kind a = 16 → kind b = 16 →
    s a = some d → s b = some d → a = b
  allS : ∀ d, occurs s 32 d → has (f d) 64

structure Model (s : Board k) (z : S) (f : Fin k → Nat) (l : List (Fin k)) : Prop extends Tags s f where
  cols : l.Nodup
  cover : ∀ c, c ∈ l
  cs : z.cs = l.map f
  u : z.u = room s 1
  a : z.a = room s 2
  d : z.d = room s 4
  h : z.h = room s 8
  space : Space s z.t z.g
  load : busy s = z.w + (z.g != 0).toNat
  badge : ∀ c, has (f c) 256 → z.g ≠ 0 ∧ ∃ y, broad y ∧ s y = some c ∧
    Trees.countP (restrictBy (mark s) y) + z.w ≤ z.t + (if z.g = 1 then 2 else 3)
  ok : Proper s
def Sim (s : Board k) (z : S) := ∃ f l, Model s z f l

def represents (_s : Board k) (x : V) (r : Nat) : Prop :=
  (r = kind x ∧ r ≠ 64) ∨
  (r = 0 ∧ kind x = 64)

def tag (r : Nat) (seen : Bool) :=
  if r = 128 then 320 else if r = 32 then 64 else if r = 16 ∧ seen then 144 else r
theorem bits : ∀ seen : Bool, ∀ r : Fin 129, ∀ j : Fin 17,
    r.val ∈ [0,1,2,4,8,16,32,128] → j.val ∈ [1,2,4,8,16] →
    (has (tag r.val seen) j.val = true ↔ r.val = j.val) := by native_decide
variable {f : Fin k → Nat} {l : List (Fin k)}
theorem tag_step (h : Tags s f) (x : V) (c : Fin k) (z0 : s x = none) (r)
    (hr : represents s x r ∨ r = 128 ∧ kind x = 32) : Tags (Zhu.put s x c) (upd f c r) := by
  have kindx := kind_cases x
  have rr : r ∈ [0,1,2,4,8,16,32,128] := by unfold represents at hr; simp; grind
  have less : r < 129 := by simp at rr; omega
  have b64 (x) : has (addTag r x) 64 = true ↔ r = 32 ∨ r = 128 := by
    have hh : ∀ seen : Bool, ∀ j : Fin 129, j.val ∈ [0,1,2,4,8,16,32,128] →
      (has (tag j.val seen) 64 = true ↔ j.val = 32 ∨ j.val = 128) := by native_decide
    exact hh (has x 16) ⟨r,less⟩ rr
  constructor
  · intro d j hj
    have jl : j < 17 := by simp at hj; omega
    have bit (x) : has (addTag r x) j = true ↔ r = j := bits (has x 16) ⟨r,less⟩ ⟨j,jl⟩ rr hj
    have e := h.exacts d j hj
    rw [occ_put _ _ _ z0]
    unfold upd
    split <;> simp only [has_or,Bool.or_eq_true,bit,e] <;> unfold represents at hr <;> simp at hj <;> grind
  · intro d
    rw [occ_put _ _ _ z0]
    have e := h.sat d
    unfold upd
    split <;> (try simp only [has_or,Bool.or_eq_true,b64]) <;> unfold represents at hr <;> grind
  · intro d ok a b ka kb sa sb
    have old : has (f d) 128 = false := by
      unfold upd at ok
      split at ok
      · exact (Bool.or_eq_false_iff.mp ((has_or _ _ _).symm.trans ok)).1
      exact ok
    have prev := h.once d old a b ka kb
    have ban (kx : kind x = 16) (ce : c = d) : ¬occurs s 16 d := by
      intro occ
      have hv := (h.exacts d 16 (by decide)).mpr occ
      have rr : r = 16 := by unfold represents at hr;grind
      subst r
      subst c
      have hh : has 144 128 = true := by decide
      simp [upd,addTag,hv,has_or,hh] at ok
    by_cases ax : x = a
    · by_cases bx : x = b
      · exact ax.symm.trans bx
      simp [put,ax] at sa
      rw [put,if_neg bx] at sb
      exact False.elim (ban (ax.symm ▸ ka) sa ⟨_,kb,sb⟩)
    rw [put,if_neg ax] at sa
    by_cases bx : x = b
    · simp [put,bx] at sb
      exact False.elim (ban (bx.symm ▸ kb) sb ⟨_,ka,sa⟩)
    exact prev sa (by simpa [put,bx] using sb)
  · intro d
    have e := h.allS d
    rw [occ_put _ _ _ z0]
    unfold upd
    split <;> (try simp only [has_or,Bool.or_eq_true,b64]) <;> unfold represents at hr <;> grind

theorem advance_sim (cross : Nat) (o : Model s z f l) (b : Bool) (r i : Nat) (hi : i < l.length)
    (x : V) (hr : represents s x r ∨ r = 128 ∧ kind x = 32) (act : Legal s x l[i])
    (load : busy (Zhu.put s x l[i]) = (play b z (r,i) cross).w + ((play b z (r,i) cross).g != 0).toNat)
    (badge : ∀ c, has (upd f l[i] r c) 256 → (play b z (r,i) cross).g ≠ 0 ∧
      ∃ y, broad y ∧ Zhu.put s x l[i] y = some c ∧
        Trees.countP (restrictBy (mark (Zhu.put s x l[i])) y) + (play b z (r,i) cross).w ≤
        (play b z (r,i) cross).t + (if (play b z (r,i) cross).g = 1 then 2 else 3))
    (sp : Space (Zhu.put s x l[i]) (play b z (r,i) cross).t (play b z (r,i) cross).g) :
    Sim (Zhu.put s x l[i]) (play b z (r,i) cross) := by
  let fn := upd f l[i] r
  let rel := fun c d => decide (fn c ≤ fn d)
  let ls := if r = 0 then l else l.mergeSort rel
  have pm : ls.Perm l := by unfold ls; split; exact List.Perm.refl _; exact List.mergeSort_perm _ _
  have ru (j : Nat) (m : j ∈ [1,2,4,8]) :
      room s j - (r == j).toNat = room (Zhu.put s x l[i]) j := by
    have e : (r == j) = (kind x == j) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      unfold represents at hr
      simp at m
      grind
    rw [e,← room_update s x l[i] act.1 j]
    omega
  refine ⟨fn,ls,tag_step o.toTags x l[i] act.1 r hr,pm.nodup_iff.mpr o.cols,
    fun c => pm.symm.subset (o.cover c),?_,?_,?_,?_,?_,sp,load,badge,
    proper_move o.ok ⟨_,_,act,rfl⟩⟩
  · simp only [play,o.cs,List.getElem?_eq_getElem (show i < (l.map f).length by simpa using hi),
      Option.getD_some,List.getElem_map,ls]
    by_cases a : r = 0
    · simp [a,fn,upd,addTag]
    · have eq : (l.mergeSort rel).map fn = (l.map fn).mergeSort :=
        List.map_mergeSort (fun _ _ _ _ => rfl)
      rw [if_neg a,eq]
      simp [a,fn,change_map o.cols f r i hi]
  · simp only [play,o.u]; exact ru 1 (by decide)
  · simp only [play,o.a]; exact ru 2 (by decide)
  · simp only [play,o.d]; exact ru 4 (by decide)
  · simp only [play,o.h]; exact ru 8 (by decide)
end Zhu.Control
