import Five.End
import Five.Zone
namespace Zhu
variable {k : Nat} {s : Board k} {p q v x y : Fin k}
def paint (v q : Fin k) (d : Depth) := if d.val < 2 then v else q
theorem descend {s : Board k} (a : Group) (l : Leaf) (m : Nat) (le : m ≤ 4)
    (h : Plan s p q v x y) (sp : Proper s)
    (guards : ∀ t, Ext s t → Proper t → ∀ c, c = v ∨ c = q → ¬occurs t 2 c ∧ ¬occurs t 4 c)
    (lock : q = v ∨ ∀ t, Ext s t → Proper t → ¬occurs t 1 q)
    (nu : ¬occurs s 1 v ∧ ¬occurs s 1 q)
    (fr : hit s (zone a l m) ≠ true)
    (past : ∀ i : Depth, i.val < m → s (branch a l i) = some (paint v q i)) :
    ¬Wins true s := by
  intro w
  by_cases endp : m = 4
  · subst m
    apply finalLeaf h sp a l _ _ _ w
    · intro i ni
      rcases (conflict a l i ni).1 with g|g
      · exact ⟨_,past 0 (by decide),g⟩
      · exact ⟨_,past 1 (by decide),g⟩
    · intro i ni
      rcases (conflict a l i ni).2 with g|g
      · exact ⟨_,past 2 (by decide),g⟩
      · exact ⟨_,past 3 (by decide),g⟩
    · rwa [show piece a l = zone a l 4 from (funext (lastZone a l)).symm]
  let d : Depth := ⟨m,by omega⟩
  let c := paint v q d
  let z := branch a l d
  have alt : c = v ∨ c = q := by unfold c paint; split <;> simp
  obtain ⟨f,r,n,b,near⟩ := inside a l d
  have leg : Legal s z c := by
    refine ⟨untouched fr f,?_⟩
    intro j edge eq
    rcases near j edge with a1|a1|a1
    · have no : ¬occurs s 1 c := by grind
      exact no ⟨_,a1,eq⟩
    · have no := guards s (selfExt s) sp c alt
      split at a1
      · exact no.1 ⟨_,a1,eq⟩
      · exact no.2 ⟨_,a1,eq⟩
    · exact Option.noConfusion ((untouched fr a1).symm.trans eq)
  obtain ⟨t,mv,e,pt,rt,wt⟩ := pair_move w z c leg sp _ (untouched fr r) n
  have vt : t (branch a l 0) = some v := by
    by_cases zero : m = 0
    · subst m; exact rt
    exact e _ _ (past 0 (by change 0 < m;omega))
  have nv : ¬occurs t 1 v := fun u =>
    no_seen pt u (by decide) (j:=64) (by decide) ⟨_,(inside a l 0).2.2.2.1,vt⟩
  have nq : ¬occurs t 1 q := by
    rcases lock with eq|g
    · rwa [eq]
    exact g t e pt
  have ch : ∃ j, hit t (zone a j (m+1)) ≠ true ∧
      ∀ i : Depth, i.val ≤ m → branch a j i = branch a l i := by
    obtain ⟨j,u,_,rfl⟩ := mv
    obtain ⟨h1,h2,h3,h4⟩ := child a l d
    have go (l' : Leaf) (a1 : zone a l' (m+1) z = false)
        (a2 : zone a l' (m+1) j ≠ true)
        (a3 : ∀ w, zone a l' (m+1) w → zone a l m w) :
        hit (put (put s z c) j u) (zone a l' (m+1)) ≠ true := by
      rw [Ne,hitPut,hitPut]
      rintro ((g|g)|g)
      · obtain ⟨w,a,b⟩ := hit_iff.mp g
        exact fr (hit_iff.mpr ⟨_,a3 w a,b⟩)
      · exact Bool.false_ne_true (a1.symm.trans g)
      · exact a2 g
    by_cases test : zone a l (m+1) j = true
    · exact ⟨_,go (flip l d) h2 (by rw [(h4 j).1 test];decide) (fun w => (h4 w).2.2),h3⟩
    exact ⟨_,go l h1 test (fun w => (h4 w).2.1),fun _ _ => rfl⟩
  obtain ⟨j,fj,same⟩ := ch
  apply descend (s:=t) a j (m+1) (by omega) (h.ext e) pt
    (fun u g => guards u (trans e g))
    (lock.imp_right fun a1 u g => a1 u (trans e g)) ⟨nv,nq⟩ fj _ wt
  intro i hi
  rw [same i (by omega)]
  by_cases eq : i = d
  · subst i;exact rt
  exact e _ _ (past i (by have : i.val ≠ m := fun he => eq (Fin.ext he); omega))
termination_by 4-m
end Zhu
