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

-- A pair satellite indexed by i serves the two leaves different from i.
def inB (a : Fin 7) (i : Fin 3) (z : V) :=
  (z == dual a i) || (inT a z && pos z.val >= 4 && leaf z.val != i.val)

theorem dual_ok : ∀ a i, inB a i (dual a i) ∧
    (∀ z, adj (dual a i) z → kind z = 1 ∨ kind z = 2 ∨ inB a i z) ∧
    (∀ l, inL a l (dual a i) = false) ∧
    (∀ l, l ≠ i → ∀ j, j ≠ 0 → adj (ringV a l j) (dual a i)) := by native_decide
theorem subB : ∀ a i y, inB a i y → inT a y := by native_decide
theorem forkB : ∀ a y, ∃ i, inB a i y = false ∧ inB a i (root a) = false := by native_decide
theorem forkL : ∀ a i y, ∃ l, l ≠ i ∧ inL a l y = false ∧
    (∀ x, inL a l x → inB a i x) := by native_decide

theorem descend (h : Plan s p q v x y) (sp : Proper s)
    (fresh : ∃ a, hit s (inT a) ≠ true) : ¬Wins true s := by
  intro w
  obtain ⟨a,na⟩ := fresh
  have r := root_ok a
  have leg : Legal s (root a) p := by
    refine ⟨untouched na r.1,?_⟩
    intro z g eq
    rcases r.2.1 z g with u|u
    · exact (h.ban _ (selfExt s) sp).1 ⟨_,u,eq⟩
    rw [untouched na u] at eq;contradiction
  have ab := (dual_ok a 0).1
  obtain ⟨t,⟨j,d,_,rfl⟩,e,pt,rt,wt⟩ := pair_move w _ _ leg sp (dual a 0)
    (untouched na (subB _ _ _ ab)) (r.2.2.2 0)
  obtain ⟨i,gi,hi⟩ := forkB a j
  have nt := afterTwo (c:=p) (d:=d) na (subB a i) hi gi
  have b := dual_ok a i
  have lg : Legal (put (put s (root a) p) j d) (dual a i) q := by
    refine ⟨untouched nt b.1,?_⟩
    intro z g eq
    have ok := h.sat _ e pt q (.inr rfl)
    rcases b.2.1 z g with u|u|u
    · exact ok.1 ⟨_,u,eq⟩
    · exact ok.2 ⟨_,u,eq⟩
    rw [untouched nt u] at eq;contradiction
  obtain ⟨l,_,_,sub⟩ := forkL a i j
  have la := (leaf_kind a l 0).2.2.2
  obtain ⟨u,⟨j',d',_,rfl⟩,e',pu,bu,wu⟩ := pair_move wt _ _ lg pt (satV a l)
    (untouched nt (sub _ la)) (fun eq => by rw [←eq,b.2.2.1] at la;contradiction)
  obtain ⟨l',ne,nl,sub'⟩ := forkL a i j'
  have nu := afterTwo (c:=q) (d:=d') nt sub' (b.2.2.1 l') nl
  exact finalLeaf ((h.ext e).ext e') pu a l' (e' _ _ rt) ⟨_,bu,b.2.2.2 l' ne⟩ nu wu
end Zhu
