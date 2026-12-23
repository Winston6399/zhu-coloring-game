import Lean.Legal
namespace Zhu.Control
variable {k : Nat} {s : Board k} {z : S} {f : Fin k → Nat} {l : List (Fin k)}

theorem sameMarks {x : V} {c : Fin k} (out : ∀ a, inT a x = false) :
    mark (put s x c) = mark s := by
  funext a
  apply Bool.eq_iff_iff.mpr
  simp [mark,hitPut,out]

theorem marksBound (x y : V) (c : Fin k) :
    Trees.countP (restrictBy (mark (put s x c)) y) ≤
    Trees.countP (restrictBy (mark s) y) + 1 := by
  have eq : restrictBy (mark (put s x c)) y = fun i => restrictBy (mark s) y i || inT i x := by
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [restrictBy,mark,Bool.or_eq_true,hitPut]
    grind
  rw [eq]
  exact afterReply x

theorem normalSim (cross : Nat) (o : Model s z f l) (b : Bool) (r i : Nat) (hi : i < l.length)
    (x : V) (hr : represents s x r) (act : Legal s x l[i])
    (cr : cross = 2 → broad x)
    (load : busy (Zhu.put s x l[i]) = (play b z (r,i) cross).w + (z.g != 0).toNat)
    (sp : Space (Zhu.put s x l[i]) (play b z (r,i) cross).t z.g) :
    Sim (Zhu.put s x l[i]) (play b z (r,i) cross) := by
  have kx := kind_cases x
  have hr' : r ∈ [0,1,2,4,8,16,32] := by unfold represents at hr; simp;grind
  have ne : r ≠ 128 := by simp at hr';omega
  have eg : (play b z (r,i) cross).g = z.g := by simp [play,ne]
  apply advance_sim cross o b r i hi x (.inl hr) act
  · rwa [eg]
  · intro c a
    have no : has (addTag r (f c)) 256 = false := by
      simp at hr'
      rcases hr' with h|h|h|h|h|h|h <;> rw [h] <;> simp [addTag,has] <;> split <;> decide
    have old : has (f c) 256 := by unfold upd at a;split at a <;> first | exact a | simpa only [has_or,no,Bool.or_false] using a
    obtain ⟨nz,y,br,sy,le⟩ := o.badge c old
    refine ⟨by rwa [eg],y,br,?_,?_⟩
    · have e : x ≠ y := by intro e;subst y;rw [act.1] at sy;contradiction
      simp [put,e,sy]
    rw [eg]
    by_cases ctl : kind x ≤ 8
    · have cn : cross ≠ 2 := fun h => by have := ((clues x).1 (cr h)).1;omega
      rw [sameMarks (outsideT x ctl)]
      have w : (play b z (r,i) cross).w = z.w := by simp [play,cn]
      have t : z.t ≤ (play b z (r,i) cross).t := by simp [play]
      rw [w];omega
    have inc : (play b z (r,i) cross).t = z.t + 1 := by
      have rr : r = 0 ∨ r = 16 ∨ r = 32 := by unfold represents at hr;grind
      rcases rr with a|a|a <;> simp [play,a]
    rw [inc]
    by_cases ce : cross = 2
    · rw [sameMarks ((clues x).2.2 (.inl (cr ce)))]
      have w : (play b z (r,i) cross).w = z.w + 1 := by simp [play,ce]
      rw [w];omega
    have w : (play b z (r,i) cross).w = z.w := by simp [play,ce]
    rw [w]
    have := marksBound (s:=s) x y l[i]
    omega
  · rwa [eg]

end Zhu.Control
