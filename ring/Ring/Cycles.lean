import Ring.Main
namespace Cycles
abbrev Board (n : Nat) := Fin n → Nat
abbrev Offers (n : Nat) := Nat → Fin n → Prop
variable {n : Nat}
def adj (i j : Fin n) := i.val+1 = j.val ∨ j.val+1 = i.val ∨
  (i.val+1 = n ∧ j.val = 0) ∨ (j.val+1 = n ∧ i.val = 0)
theorem sym {i j : Fin n} (e : adj i j) : adj j i := by unfold adj at *;omega
def empty : Board n := fun _ => 0
def put (s : Board n) (i : Fin n) (c : Nat) : Board n := fun j => if i = j then c else s j
def Full (s : Board n) := ∀ i, s i ≠ 0
def Legal (L : Offers n) (s : Board n) (i : Fin n) (c : Nat) :=
  s i = 0 ∧ c ≠ 0 ∧ (c ≤ 2 ∨ L c i) ∧ ∀ j, adj i j → s j ≠ c
inductive Win (L : Offers n) : Bool → Board n → Prop
  | full {b s} : Full s → Win L b s
  | alice {s i c} : Legal L s i c → Win L true (put s i c) → Win L false s
  | bob {s} : (∃ i c, Legal L s i c) →
      (∀ i c, Legal L s i c → Win L false (put s i c)) → Win L true s
def Robust (L : Offers n) := ∀ P : Nat → Prop, Win (fun c i => L c i ∧ P c) true empty
def Paired (L : Offers n) :=
  ∀ c, 3 ≤ c → ∀ i, L c i → ∃ j, i ≠ j ∧ ¬adj i j ∧ L c j

theorem edge6 : ∀ i j : Fin 6, adj i j ↔ j = i+1 ∨ j = i+5 := by
  unfold adj
  decide
theorem leg6 {L : Offers 6} {s i c} : Legal L s i c ↔ Ring.Legal L s i c := by
  simp only [Legal,Ring.Legal,Ring.Free,edge6]
  grind

theorem game6 {L : Offers 6} {s b} : Win L b s ↔ Ring.Win L b s := by
  constructor
  · intro w
    induction w with
    | full f => exact .full f
    | alice g _ ih => exact .alice (leg6.mp g) ih
    | bob x _ ih =>
      obtain ⟨i,c,g⟩ := x
      exact .bob ⟨i,c,leg6.mp g⟩ fun j d l => ih j d (leg6.mpr l)
  · intro w
    induction w with
    | full f => exact .full f
    | alice g _ ih => exact .alice (leg6.mpr g) ih
    | bob x _ ih =>
      obtain ⟨i,c,g⟩ := x
      exact .bob ⟨i,c,leg6.mpr g⟩ fun j d l => ih j d (leg6.mp l)

theorem six (L : Offers 6) : Robust L ↔ Paired L := by
  have e : Robust L ↔ Ring.Robust L := by
    exact ⟨fun h P => game6.mp (h P),fun h P => game6.mpr (h P)⟩
  rw [e,Ring.classification]
  simp only [Ring.Paired,Ring.far,Paired,edge6,not_or,and_assoc]

-- On C4, after two opposite vertices are coloured the two blanks
-- are nonadjacent and share at least one base colour.
theorem square (L : Offers 4) : Win L true empty := by
  refine .bob ⟨0,1,by simp [Legal,empty]⟩ ?_
  intro i c h
  have pos := h.2.1
  obtain ⟨j,a,b,ij,ia,ib,ja,jb,ab,e,f,cover⟩ :
      ∃ j a b : Fin 4, i ≠ j ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b ∧ a ≠ b ∧
        ¬adj j i ∧ ¬adj a b ∧ ∀ z, z = i ∨ z = j ∨ z = a ∨ z = b := by
    clear pos h
    revert i
    unfold adj
    native_decide
  let d := if c = 2 then 2 else 1
  let x := 3-d
  have hd : d ≠ 0 ∧ d ≤ 2 ∧ x ≠ 0 ∧ x ≤ 2 ∧ x ≠ d ∧ x ≠ c := by
    unfold x d;split <;> omega
  let s := put (put empty i c) j d
  have ii : s i = c := by simp [s,put,Ne.symm ij]
  have jj : s j = d := by simp [s,put]
  have aa : s a = 0 := by simp [s,put,ia,ja,empty]
  have bb : s b = 0 := by simp [s,put,ib,jb,empty]
  have avoid (z) : s z ≠ x := by
    rcases cover z with rfl|rfl|rfl|rfl <;> grind
  have leg : Legal L (put empty i c) j d := by
    refine ⟨by simp [put,ij,empty],hd.1,.inl hd.2.1,?_⟩
    intro u r
    have u1 : i ≠ u := by grind
    simp [put,empty,u1,Ne.symm hd.1]
  apply Win.alice leg
  refine Win.bob ⟨a,x,aa,hd.2.2.1,.inl hd.2.2.2.1,fun z _ => avoid z⟩ ?_
  intro u y l
  have blank : s u = 0 := l.1
  have ny := l.2.1
  have side : u = a ∨ u = b := by have := cover u;grind
  obtain ⟨v,v0,vu,nbr,all⟩ :
      ∃ v, s v = 0 ∧ v ≠ u ∧ ¬adj v u ∧ (∀ z, z = i ∨ z = j ∨ z = u ∨ z = v) := by
    rcases side with rfl|rfl
    · exact ⟨b,bb,Ne.symm ab,fun h => f (sym h),fun z => cover z⟩
    · exact ⟨a,aa,ab,f,fun z => by have := cover z;grind⟩
  have leg2 : Legal L (put s u y) v x := by
    refine ⟨by simp [put,Ne.symm vu,v0],hd.2.2.1,.inl hd.2.2.2.1,?_⟩
    intro z r
    have ne : u ≠ z := by grind
    simpa [put,ne] using avoid z
  apply Win.alice leg2
  apply Win.full
  intro z
  have := all z
  unfold put
  split <;> try omega
  split <;> grind
end Cycles
