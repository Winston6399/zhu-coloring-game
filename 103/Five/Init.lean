import Five.Dead
namespace Zhu.Control
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem init (k) (nd : (List.finRange k).Nodup) : Sim (k:=k) (fun _ => none) (start k) := by
  refine ⟨fun _ => 0,List.finRange k,nd,range_mem,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [start,List.map_const']
  · simp only [start,room,Option.isNone_none,Bool.and_true]; native_decide
  · simp only [start,room,Option.isNone_none,Bool.and_true]; native_decide
  · simp only [start,room,Option.isNone_none,Bool.and_true]; native_decide
  · simp only [start,room,Option.isNone_none,Bool.and_true]; native_decide
  · simp only [start,room,Option.isNone_none,Bool.and_true]; native_decide
  · rfl
  · rfl
  · exact Nat.le_refl _
  · simp [start]
  · intro c; right
    have eq : tox (fun _ => none) c = fun _ => false := by funext i;simp [tox]
    simp [px,py,eq]
  · intro c p
    change 0 < 0 at p;omega
  · simp [Space,used,hit,start]
  · simp [start]
  · simp [start]
  · intro _
    simp [Score,dirty,hit,tox,Rigid,start]
  · simp [Proper]
  · simp [has]
end Zhu.Control
