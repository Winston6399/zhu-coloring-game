import Ring.Cycles
namespace Cycles
variable {n : Nat}
def Two (L : Offers n) := ∀ c i, ¬L c i
def Good (s : Board n) :=
  (∀ i, s i ≤ 2) ∧ (∀ i j, adj i j → s i ≠ 0 → s i ≠ s j)

theorem nextGood {L : Offers n} {s i c} (n3 : 3 ≤ n)
    (off : Two L) (p : Good s) (l : Legal L s i c) : Good (put s i c) := by
  obtain ⟨h,_,a,f⟩ := l
  have le := a.resolve_right (off c i)
  constructor
  · intro j
    unfold put;split
    · exact le
    exact p.1 j
  intro u v e k
  have ne : u ≠ v := by unfold adj at e;omega
  unfold put at k ⊢
  by_cases z : i = u
  · subst i
    simpa [ne] using Ne.symm (f v e)
  by_cases w : i = v
  · subst i
    simpa [Ne.symm ne] using f u (sym e)
  rw [if_neg z] at k
  simpa [z,w] using p.2 u v e k

def Consistent (s : Board n) := ∃ t : Board n,
    (∀ i, s i ≠ 0 → t i = s i) ∧ ∀ i j, adj i j → t i + t j = 3
theorem completion {L : Offers n} {s b} (n3 : 3 ≤ n) (off : Two L) (p : Good s)
    (w : Win L b s) : Consistent s := by
  have back {s i c} (l : Legal L s i c) (g : Consistent (put s i c)) : Consistent s := by
    obtain ⟨t,e,f⟩ := g
    refine ⟨t,?_,f⟩
    intro u k
    have ne : i ≠ u := by have := l.1;grind
    simpa [put,ne] using e u (by simp [put,ne,k])
  induction w with
  | @full _ s f =>
    refine ⟨s,fun _ _ => rfl,?_⟩
    intro i j h
    have a := f i
    have b := f j
    have c := p.2 i j h a
    have d := p.1 i
    have e := p.1 j
    omega
  | alice l _ ih => exact back l (ih (nextGood n3 off p l))
  | bob x _ ih =>
    obtain ⟨i,c,l⟩ := x
    exact back l (ih i c l (nextGood n3 off p l))

theorem initGood : Good (empty : Board n) := by simp [Good,empty]
theorem small {L : Offers n} (off : Two L) (w : Win L true empty)
    (h : n = 3 ∨ n = 5) : False := by
  obtain ⟨t,_,e⟩ := completion (by omega) off initGood w
  rcases h with rfl|rfl
  · have a := e 0 1 (by unfold adj;decide)
    have b := e 1 2 (by unfold adj;decide)
    have c := e 2 0 (by unfold adj;decide)
    omega
  · have a := e 0 1 (by unfold adj;decide)
    have b := e 1 2 (by unfold adj;decide)
    have c := e 2 3 (by unfold adj;decide)
    have d := e 3 4 (by unfold adj;decide)
    have f := e 4 0 (by unfold adj;decide)
    omega

theorem large {L : Offers n} (off : Two L) (w : Win L true empty)
    (h : 7 ≤ n) : False := by
  let i : Fin n := ⟨0,by omega⟩
  have n3 : 3 ≤ n := by omega
  have g : Legal L empty i 1 := by simp [Legal,empty]
  have p := nextGood n3 off initGood g
  have one : Win L false (put empty i 1) := by
    cases w with
    | full f => exact False.elim (f i rfl)
    | bob _ r => exact r i 1 g
  cases one with
  | full f =>
    let j : Fin n := ⟨1,by omega⟩
    have ne : i ≠ j := by simp [i,j]
    exact f j (by simp [put,empty,ne])
  | @alice _ j d l two =>
    have ji : j ≠ i := by have v := l.1;intro e;simp [put,e] at v
    obtain ⟨k,m,ki,kj,u,v,a,b⟩ :
        ∃ k m : Fin n, k ≠ i ∧ k ≠ j ∧ ¬adj k i ∧ ¬adj k j ∧ adj i m ∧ adj m k := by
      have oi : i.val = 0 := rfl
      by_cases z : j.val ≤ 3
      · refine ⟨⟨n-2,by omega⟩,⟨n-1,by omega⟩,?_⟩
        simp [adj,Fin.ext_iff,oi];omega
      · refine ⟨⟨2,by omega⟩,⟨1,by omega⟩,?_⟩
        simp [adj,Fin.ext_iff,oi];omega
    have legal : Legal L (put (put empty i 1) j d) k 2 := by
      refine ⟨by simp [put,Ne.symm ki,Ne.symm kj,empty],by decide,.inl (by decide),?_⟩
      intro z e
      have jz : j ≠ z := by grind
      simp [put,jz,empty];split <;> decide
    have last : Win L false (put (put (put empty i 1) j d) k 2) := by
      cases two with
      | full f => exact False.elim (f k legal.1)
      | bob _ r => exact r k 2 legal
    obtain ⟨t,ext,r⟩ := completion n3 off
      (nextGood n3 off (nextGood n3 off p l) legal) last
    have x := ext i (by simp [put,ki,ji])
    have y := ext k (by simp [put])
    simp [put,ki,ji] at x y
    have := r i m a
    have := r m k b
    omega

theorem all_cycles {n} (hn : 3 ≤ n) (L : Offers n) :
    Robust L ↔ (n = 4 ∨ (n = 6 ∧ Paired L)) := by
  constructor
  · intro w
    have x := w (fun _ => False)
    have f : Two (fun c i => L c i ∧ False) := by simp [Two]
    by_cases a : n = 4
    · exact .inl a
    by_cases b : n = 6
    · subst n; exact .inr ⟨rfl,(six L).mp w⟩
    by_cases z : 7 ≤ n
    · exact False.elim (large f x z)
    exact False.elim (small f x (by omega))
  · rintro (rfl|⟨rfl,p⟩)
    · exact fun _ => square _
    exact (six L).mpr p
#print axioms all_cycles
end Cycles
