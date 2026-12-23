import Five.Play
import Five.Arrival
import Five.Entry
set_option maxRecDepth 6000
namespace Zhu.Small
open Zhu.OpenCtl
variable {s t : Board5} {z : Opening} {f : C → Nat}

theorem useTwo (o : Exact s z f) (r : occurs s 1 0) (gate : Armed s) (h : two z) (even : blanks s % 2 = 0) :
    Wins true s := by
  simp only [two,Bool.and_eq_true,beq_iff_eq,sizeP o] at h
  obtain ⟨⟨⟨b,sz⟩,clean⟩,d⟩ := h
  have sec : ∃ p : C, occurs s 1 p ∧ p ≠ 0 := by
    have i : 0 < (picks f).length := by omega
    have j : 1 < (picks f).length := by omega
    by_cases n : (picks f)[0] ≠ 0
    · exact ⟨_,memberP o _ i,n⟩
    refine ⟨_,memberP o _ j,?_⟩
    intro e
    exact Nat.zero_ne_one (injIdx (distinctP f) i j ((Classical.byContradiction n).trans e.symm))
  obtain ⟨p,seen,ne⟩ := sec
  apply endgame ⟨arrived o r b,seen,ne⟩ _ ⟨_,_,2,o,d⟩ gate even
  intro a l
  right
  intro i
  cases e : s (ringV a l i) with
  | none => exact .inl (zeroRow.mpr e)
  | some c =>
    have no : ¬occurs s 1 c := by
      intro g
      have h1 := (flagAt o c 1 (by decide)).mpr g
      have h2 := (flagAt o c 32 (by decide)).mpr ⟨_,(leaf_kind a l i).1,e⟩
      have q := List.all_eq_true.mp clean (f c) (by rw [o.cs];exact List.mem_map.mpr ⟨_,range_mem c,rfl⟩)
      simp [h1,h2] at q
    have n1 : c ≠ 0 := by intro eq;subst c;exact no r
    have n2 : c ≠ p := by intro eq;subst c;exact no seen
    right;rw [someRow e];simp [tone,n1,n2]

theorem openingWin {b} (d : Defence b z) (h : Live s z)
    (par : blanks s % 2 = b.toNat) : Wins (!b) s := by
  induction d generalizing s with
  | done g =>
    obtain ⟨r,_,o⟩ := h
    obtain ⟨v,d⟩ := Bool.and_eq_true_iff.mp g
    have gate := armedAt o d
    rcases Bool.or_eq_true_iff.mp v with u|v
    · exact threeReady (arrived o r (beq_iff_eq.mp (Bool.and_eq_true_iff.mp u).2)) (useThree o u) gate.ready
    exact useTwo o r gate v par
  | already g =>
    obtain ⟨r,_,o⟩ := h
    have u := (Bool.and_eq_true_iff.mp g).1
    exact threeOpen (arrived o r (beq_iff_eq.mp (Bool.and_eq_true_iff.mp u).2)) (useThree o u) (gateAt o g)
  | @pair z a _ ih =>
    obtain ⟨r,_,o⟩ := h
    apply Wins.bob
    · obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil (nexts z controls) (show nexts z controls ≠ [] from
        fun eq => by rw [eq] at a;exact Bool.false_ne_true a.symm)
      have ha : q ∈ nexts z active := by
        obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hq
        exact List.mem_flatMap.mpr ⟨r,by simp [controls] at hr; simp [active];omega,h⟩
      obtain ⟨t,m,_⟩ := realize o ha
      exact ⟨t,m⟩
    rintro t ⟨x,c,lg,rfl⟩
    have m : Move s (put s x c) := ⟨_,_,lg,rfl⟩
    have := dropMove m
    apply ih _ (projected o lg) ⟨occ_ext (extends_move m) r,advanceReal o lg⟩
    change blanks s % 2 = 0 at par
    change _ = 1;omega
  | reply g _ ih =>
    obtain ⟨r,_,o⟩ := h
    obtain ⟨t,m,q⟩ := realize o g
    have := dropMove m
    refine Wins.alice m (ih ⟨occ_ext (extends_move m) r,q⟩ ?_)
    change blanks s % 2 = 1 at par
    change _ = 0;omega

def start5 : Opening := ⟨4,1,1,2,1,1,1,[0,0,0,0,0]⟩
theorem blank : Exact (fun _ => none) start5 (fun _ => 0) := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · native_decide
  · native_decide
  · native_decide
  · native_decide
  · native_decide
  · native_decide
  · native_decide
  · simp [Proper]
  simp [has]

theorem five : Alice 5 := by
  let s : Board5 := fun _ => none
  have act : Legal s 0 0 := by simp [Legal,s]
  have m : Move s (put s 0 0) := ⟨_,_,act,rfl⟩
  exact Wins.alice m (openingWin entry ⟨⟨0,rfl,by simp [put]⟩,advanceReal blank act⟩
    (by native_decide))
#print axioms five
end Zhu.Small
