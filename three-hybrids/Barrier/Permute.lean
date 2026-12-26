import Barrier.Cases
namespace Zhu.Local

-- Swaps are encoded by 8*i+j. Code 64 exchanges the two classes.
def network : List Nat := [1,2,3,10,11,19,37,38,39,46,47,55]
def moves := 64 :: network
def flip (g : Nat) (s : Mask) : Mask :=
  let x := s.val
  let i := g/8
  let j := g%8
  let y := if g == 64 then 16*(x%16)+x/16 else
      if x.testBit i == x.testBit j then x else x ^^^ (2^i + 2^j)
  ⟨y%256,by omega⟩
def act (g : Nat) (h : H) := (flip g h.1,flip g h.2.1,flip g h.2.2)

theorem invariant : ∀ g ∈ moves,
    (∀ s : Mask, flip g (flip g s) = s ∧ opp (flip g s) = flip g (opp s)) ∧
    (∀ p ∈ pairs, flip g p ∈ pairs ∧ (∀ i ∈ tests (flip g p), flip g i ∈ tests p) ∧
      (∀ s : Mask, dis p (flip g s) = dis (flip g p) s)) ∧
    (∀ i ∈ four, ∀ s : Mask, hit (flip g s) i = hit s (flip g i)) := by native_decide
theorem back {g} (a : g ∈ moves) {p : Mask} {h : H} (u : p ∈ residual (act g h)) :
    flip g p ∈ residual h := by
  obtain ⟨e,v⟩ := List.mem_filter.mp u
  obtain ⟨k,_,t⟩ := (invariant g a).2.1 p e
  exact List.mem_filter.mpr ⟨k,by simpa only [act,t] using v⟩

theorem Bad.rename {h : H} (b : Bad h) (g : Nat) (a : g ∈ moves) : Bad (act g h) := by
  obtain ⟨ss,k,w,p,e,m⟩ := b
  obtain ⟨u,t,v⟩ := invariant g a
  refine ⟨ss.map (flip g),by simpa,?_,flip g p,?_,?_⟩
  · intro q z i hi
    have z1 := (List.mem_filter.mp z).1
    have vv := (t q z1).2.2
    have inT : flip g i ∈ tests (flip g q) := by
      have y := (t _ (t _ z1).1).2.1 i
      rw [(u q).1] at y
      exact y hi
    obtain ⟨s,zs,d,f⟩ := w _ (back a z) _ inT
    exact ⟨_,List.mem_map.mpr ⟨s,zs,rfl⟩,by rw [vv,d],by rw [v i (List.mem_filter.mp hi).1 s,f]⟩
  · have q : p ∈ residual (act g (act g h)) := by simpa [act,(u _).1] using e
    exact back a q
  · rw [(u p).2]; intro mem
    obtain ⟨s,vv,r⟩ := List.mem_map.mp mem
    have q := congrArg (flip g) r
    rw [(u s).1,(u _).1] at q;exact m (q ▸ vv)

def key (h : H) := (h.1.val * 256 + h.2.1.val)*256 + h.2.2.val
def better (a b : H) := if key a ≤ key b then a else b
def order (h : H) := network.foldl (fun x g => Local.better x (act g x)) h
def shuffles (h : H) : List H :=
  let (x,y,z) := h
  [(x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)]
def normal (h : H) :=
  (shuffles h).foldl (fun b i => better b (better (order i) (order (act 64 i)))) h
theorem Bad.better {a b : H} (v : Bad a) (w : Bad b) : Bad (better a b) := by
  unfold Local.better;split <;> assumption
theorem Bad.order {h} (b : Bad h) : Bad (order h) := by
  suffices aux : ∀ l : List Nat, l ⊆ moves → ∀ i, Bad i →
      Bad (l.foldl (fun x g => Local.better x (act g x)) i) from
    aux _ (fun _ e => List.mem_cons_of_mem 64 e) _ b
  intro l;induction l with
  | nil => exact fun _ _ e => e
  | cons x l ih =>
    intro z i bad
    exact ih (fun _ e => z (List.mem_cons_of_mem x e)) _ (bad.better (bad.rename x (z (by simp))))
theorem Bad.normal {h} (b : Bad h) : Bad (normal h) := by
  have each : ∀ i ∈ shuffles h, Bad i := by
    intro i e
    obtain ⟨x,y,z⟩ := h
    simp only [shuffles,List.mem_cons,List.not_mem_nil,or_false] at e
    have eq : residual i = residual (x,y,z) := by
      rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [residual,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]
    simpa only [Bad,eq] using b
  suffices aux : ∀ l : List H, (∀ i ∈ l, Bad i) → ∀ x, Bad x →
      Bad (l.foldl (fun y i => Local.better y (Local.better (Local.order i) (Local.order (act 64 i)))) x) from
    aux _ each _ b
  intro l;induction l with
  | nil => exact fun _ _ e => e
  | cons i l ih =>
    intro z x e
    have a := z i (by simp)
    exact ih (fun _ m => z _ (List.mem_cons_of_mem _ m)) _ (e.better (a.order.better (a.rename 64 (by decide)).order))
end Zhu.Local
