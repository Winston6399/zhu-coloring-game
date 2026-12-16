import Lean.End
namespace Zhu
variable {k : Nat} {s : Board k} {p q v x y : Fin k}

theorem afterTwo {P Q : V → Bool} (h : hit s P ≠ true) (sub : ∀ z, Q z → P z)
    {i j c d} (a : Q i = false) (b : Q j = false) :
    hit (put (put s i c) j d) Q ≠ true := by
  unfold Ne
  rw [hitPut,hitPut,a,b]
  rintro ((g|g)|g)
  · obtain ⟨z,u,w⟩ := hit_iff.mp g
    exact h (hit_iff.mpr ⟨z,sub z u,w⟩)
  all_goals contradiction

-- Each cross-group satellite is charged only to its owner in the counts.
def body (a : Fin 7) (x : V) : Bool := inT a x && pos x.val < 15

theorem inner_ok : ∀ a, body a (root a) ∧
    (∀ y, adj (root a) y → kind y = 1 ∨ body a y) ∧
    root a ≠ satV a 0 ∧ body a (satV a 0) := by native_decide
theorem part : ∀ a l x, inL a l x → body a x := by native_decide
theorem forkL : ∀ a j, ∃ l, inL a l j = false := by native_decide

def Pocket (s : Board k) (v q : Fin k) :=
  ∃ a, hit s (body a) ≠ true ∧ (v ≠ q →
    ∃ z, s z = some v ∧ ∀ l i, i ≠ 0 → adj (ringV a l i) z)

theorem subBody {a x} (h : body a x) : inT a x :=
  by simp only [body,Bool.and_eq_true] at h; exact h.1

theorem pocketOne (h : ∃ a, hit s (inT a) ≠ true) (eq : v = q) : Pocket s v q := by
  obtain ⟨a,e⟩ := h
  refine ⟨a,?_,fun n => False.elim (n eq)⟩
  intro he
  obtain ⟨x,u,w⟩ := hit_iff.mp he
  exact e (hit_iff.mpr ⟨x,subBody u,w⟩)

theorem Plan.swap (h : Plan s p q v x y) : Plan s p v q x y := by
  refine ⟨h.qx,h.qy,h.vx,h.vy,?_,?_,?_,?_⟩
  · intro t e pt
    obtain ⟨a,b,c,d,f⟩ := h.ban t e pt
    exact ⟨a,f,c,d,b⟩
  · intro t e pt c d
    exact h.sat t e pt c d.symm
  · intro t e pt c d
    exact h.keep t e pt c (by grind)
  · intro c
    have := h.cover c
    grind

theorem descend (h : Plan s p q v x y) (sp : Proper s)
    (fresh : Pocket s v q) : ¬Wins true s := by
  intro w
  obtain ⟨a,na,guard⟩ := fresh
  have r := inner_ok a
  have leg : Legal s (root a) p := by
    refine ⟨untouched na r.1,?_⟩
    intro z g eq
    rcases r.2.1 z g with u|u
    · exact (h.ban _ (selfExt s) sp).1 ⟨_,u,eq⟩
    rw [untouched na u] at eq;contradiction
  obtain ⟨t,⟨j,d,_,rfl⟩,e,pt,rt,wt⟩ := pair_move w _ _ leg sp (satV a 0)
    (untouched na r.2.2.2) r.2.2.1
  obtain ⟨l,fj⟩ := forkL a j
  have nu := afterTwo (c:=p) (d:=d) na (part a l) ((root_ok a).2.2 l) fj
  refine finalLeaf (h.swap.ext e) pt a l rt ?_ nu wt
  intro n
  obtain ⟨z,u,ad⟩ := guard n
  exact ⟨_,e z _ u,ad l⟩
end Zhu
