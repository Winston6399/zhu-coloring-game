import Barrier.Finish
import Barrier.Cert
namespace Zhu.Control
variable {g : Layout} {s : B g} {z : S}

theorem lifting (fr : Forces z) (sim : Sim s z) : ¬Wins true s := by
  induction fr generalizing s with
  | immediate h => exact exits sim h
  | kill leg bl =>
    obtain ⟨t,m,ot⟩ := bob_move sim leg
    intro w
    cases w with
    | finish h => obtain ⟨_,_,a,_⟩ := m;exact h _ a.1
    | bob _ rep => exact block ot bl _ (rep t m)
  | step leg lt _ ih =>
    obtain ⟨t,m,ot⟩ := bob_move sim leg
    intro w
    cases w with
    | finish h => obtain ⟨_,_,a,_⟩ := m;exact h _ a.1
    | bob _ rep =>
      cases rep t m with
      | finish ft =>
        obtain ⟨_,_,o⟩ := ot
        obtain ⟨a,fr⟩ := o.clean lt
        exact ft _ (fr _ (location g a).1)
      | alice mv r =>
        obtain ⟨q,hq,u⟩ := alice_move ot mv
        exact ih q hq u r

theorem init (g : Layout) : Sim (g:=g) (fun _ => none) (start 5 g.armed) := by
  refine ⟨fun _ => 0,List.finRange 5,by native_decide,memfin,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl,?_,?_,?_,?_⟩
  · rfl
  · simp only [start,room,Option.isNone_none,Bool.and_true];native_decide
  · simp only [start,room,Option.isNone_none,Bool.and_true];native_decide
  · simp only [start,room,Option.isNone_none,Bool.and_true];native_decide
  · simp only [start,room,Option.isNone_none,Bool.and_true];native_decide
  · simp only [start,room,Option.isNone_none,Bool.and_true];native_decide
  · exact ⟨[],Nat.le_refl _,fun _ _ _ _ => rfl⟩
  · simp [Proper]
  · simp [has]
  · simp
  · simp [start]
  · simp [has]
  · simp
  · simp [has]

theorem obstruction (g : Layout) : ¬Alice g 5 := by
  intro w
  cases w with
  | finish f => exact f (.core 0) rfl
  | alice m wt =>
    obtain ⟨z,h,u⟩ := alice_move (init g) m
    exact lifting (initial _ _ h) u wt

#print axioms obstruction
end Zhu.Control
