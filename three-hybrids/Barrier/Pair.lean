import Barrier.Fresh
namespace Zhu.Control
variable {g : Layout} {s t : B g} {z : S} {f : C → Nat} {l : List C}
theorem outside (l : List Group) (k : l.length ≤ 7) : ∃ a : Group, a ∉ l := by
  apply Classical.byContradiction;intro h
  have sub : (List.finRange 8) ⊆ l := fun a _ => Classical.byContradiction fun w => h ⟨a,w⟩
  have a := len_le (by native_decide : (List.finRange 8).Nodup) sub
  simp at a;omega
theorem freePair (o : Model s z f l) (k : z.t ≤ 4 + z.tagged.toNat) :
    ∃ a b, same a b ∧ Clean s a ∧ Clean s b := by
  obtain ⟨m,n,w⟩ := o.space
  have h : m.length ≤ 5 := by cases e : z.tagged <;> simp [e] at k <;> omega
  obtain ⟨a,ea⟩ := outside m (by omega)
  obtain ⟨b,eb⟩ := outside (a::m) (by simp;omega)
  obtain ⟨c,ec⟩ := outside (b::a::m) (by simp;omega)
  simp only [List.mem_cons,not_or] at eb ec
  have test : ∀ i j k : Group, j ≠ i → k ≠ j → k ≠ i →
      same i j ∨ same i k ∨ same j k := by native_decide
  rcases test a b c eb.1 ec.1 ec.2.1 with p|p|p
  · exact ⟨a,b,p,w _ ea,w _ eb.2⟩
  · exact ⟨a,c,p,w _ ea,w _ ec.2.2⟩
  exact ⟨b,c,p,w _ eb.2,w _ ec.2.2⟩

def Clear (s : B g) (a : Group) := ∀ x : Core, unit (.core (g:=g) x) = some a → s (.core x) = none
def Deny (s : B g) (a : Group) (v : C) :=
  ∀ i, i ≠ 0 → ∃ y, adj (R g a i) y ∧ s y = some v
def NoU (s : B g) (p : C) := ∀ y, has (tag y) 1 → s y ≠ some p
def NoD (s : B g) (v : C) := ∀ y, has (tag y) 24 → s y ≠ some v
theorem NoU.root {a p} (n : NoU s p) (k : Clear s a) : Legal s (root g a) p := by
  refine ⟨k _ (location g a).1,fun y h => ?_⟩
  cases y with
  | core y =>
    rcases (core_or _ a _).1 h with e|e
    · exact n _ e
    · simp [k y e]
  | out y =>
    have e := (show ∀ i, role (base i) = 4096 by native_decide) a
    simp [Zhu.root,adj,cross,e,has] at h
theorem NoD.tip {a v} (n : NoD s v) (k : Clear s a) : Legal s (R g a 0) v := by
  refine ⟨k _ ((location g a).2 0),fun y h => ?_⟩
  cases y with
  | core y =>
    rcases (core_or _ a _).2 h with e|e
    · exact n _ e
    · simp [k y e]
  | out y =>
    have e : ∀ i, role (pt i 0) = 32 ∧ pos (pt i 0) = 1 := by native_decide
    simp [R,ringV,adj,cross,(e a).1,(e a).2,pass] at h

theorem saved (o : Model s z f l) {p}
    (h : has (f p) 20928) (e : Ext s t) (pt : Proper t) : NoU t p := by
  intro x a b
  have u : kind x = 1 := by
    cases x with
    | core x => exact (show ∀ x, has (bare x) 1 → role x = 1 by native_decide) x a
    | out x => simp [tag,kind,has] at a
  change has (f p) (448 ||| 4096 ||| 16384) = true at h
  simp only [has_join,Bool.or_eq_true] at h
  rcases h with (q|q)|q
  · obtain ⟨y,k,v⟩ := (o.flags p _ (by rfl : low 448)).mp q
    have d : has (tag y) (avoid (kind x)) := by
      rw [u,show avoid 1 = (448 ||| 4120) by decide,has_join,k];rfl
    exact pt _ _ _ (denied x y d) b (e _ _ v)
  · obtain ⟨y,k,v⟩ := o.root p q
    exact pt _ _ _ (u_root x y u k) b (e _ _ v)
  · obtain ⟨y,k,v,_⟩ := o.sat p q
    exact pt _ _ _ (k.2 x (.inl u)) b (e _ _ v)
theorem bridge (o : Model s z f l) {v} (h : pairT z (f v))
    (w : Wins true s) :
    ∃ t a, Ext s t ∧ Proper t ∧ Wins true t ∧ Clear t a ∧ Deny t a v := by
  simp only [pairT,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨a,k⟩,sat⟩,ne⟩,_⟩ := h
  obtain ⟨x,sx,sv,safe⟩ := o.sat v sat
  have n : has (f v) 1 = false := by
    apply Bool.eq_false_iff.mpr
    intro p
    obtain ⟨y,u,q⟩ := (o.flags _ _ (by rfl : low 1)).mp p
    have uy : kind y = 1 := by
      cases y with
      | core y => exact (show ∀ y, has (bare y) 1 → role y = 1 by native_decide) _ u
      | out y => simp [tag,kind,has] at u
    exact o.ok _ _ _ (sx.2 y (.inl uy)) q sv
  have un : has (f v) 5 = false := by
    change has _ (1 ||| 4) = false;rw [has_join,n,ne];rfl
  obtain ⟨i,j,ij,ci,cj⟩ := freePair o k
  obtain ⟨y,uy,gy,ey,out⟩ := tAccess (o.armed ▸ a) ij
  have lg : Legal s y v := by
    refine ⟨uy.elim (ci y) (cj y),?_⟩
    intro b e
    rcases gy b e with u|u|u
    · exact notSeen o un u
    · simp [ci b u]
    · simp [cj b u]
  have m : Move s (put s y v) := ⟨_,_,lg,rfl⟩
  cases BobStep w lg with
  | finish full =>
    exfalso
    exact full (.core (base i)) (by rw [put,if_neg (out (base i))];exact ci _ (location g i).1)
  | alice m2 w2 =>
    obtain ⟨b,d,lb,rfl⟩ := m2
    let t := put (put s y v) b d
    have m' : Move (put s y v) t := ⟨_,_,lb,rfl⟩
    have ext := trans (extends_move m) (extends_move m')
    have pick : ∃ a, (a = i ∨ a = j) ∧ unit b ≠ some a := by
      by_cases e : unit b = some i
      · exact ⟨j,.inr rfl,fun u => ij.1 (Option.some.inj (e.symm.trans u))⟩
      exact ⟨i,.inl rfl,e⟩
    obtain ⟨a,p,ba⟩ := pick
    have ca : Clean s a := p.elim (fun h => h.symm ▸ ci) (fun h => h.symm ▸ cj)
    refine ⟨t,a,ext,proper_move (proper_move o.ok m) m',w2,?_,?_⟩
    · intro r u
      have nb : b ≠ .core r := fun e => ba (e.symm ▸ u)
      simp [t,put,nb,out r,ca _ u]
    · intro r rz
      by_cases u : r = 2
      · have e : put s y v y = some v := by simp [put]
        exact ⟨y,ey a p r rz (by rw [u];decide),extends_move m' _ _ e⟩
      exact ⟨x,safe a ca r rz u,ext _ _ sv⟩
end Zhu.Control
