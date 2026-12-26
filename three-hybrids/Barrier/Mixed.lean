import Barrier.Permute
namespace Zhu.Local
def reduced (x : Mask) := 2 ≤ pop x.val ∧ pop x.val ≤ 4
instance (x) : Decidable (reduced x) := by unfold reduced;infer_instance
def light (h : H) := reduced h.1 ∧ reduced h.2.1 ∧ reduced h.2.2 ∧
    (pop h.1.val < 4 ∨ pop h.2.1.val < 4 ∨ pop h.2.2.val < 4)
instance (h) : Decidable (light h) := by unfold light;infer_instance
def Violation (h : H) : Prop := light h ∧ ∃ ss : Family, ss.length ≤ 12 ∧ localTest h ss
theorem dirFlip : ∀ g ∈ moves, (∀ m : Mask, pop (flip g m).val = pop m.val) ∧
   ∀ i ∈ four, ∀ m : Mask, pop (i.val &&& (flip g m).val) = pop ((flip g i).val &&& m.val) := by
  native_decide

theorem Violation.rename {h} (v : Violation h) (g : Nat) (a : g ∈ moves) :
    Violation (act g h) := by
  obtain ⟨x,ss,k,w⟩ := v
  obtain ⟨u,t,z⟩ := invariant g a
  obtain ⟨r,d⟩ := dirFlip g a
  refine ⟨by simpa only [light,reduced,act,r] using x,ss.map (flip g),by simpa,?_⟩
  intro p m i e
  have i4 := (List.mem_filter.mp e).1
  have c := (t _ m).2.2
  have b : flip g i ∈ tests (flip g p) := by
    have y := (t _ (t _ m).1).2.1 i
    rw [(u p).1] at y;exact y e
  have f := w _ (t _ m).1 _ b
  simpa only [act,direct,c,d _ i4,List.any_map,Function.comp_def,z _ i4] using f

theorem Violation.shuffle {h i} (b : Violation h) (e : i ∈ shuffles h) : Violation i := by
  obtain ⟨x,y,z⟩ := h
  obtain ⟨p,ss,k,t⟩ := b
  simp only [shuffles,List.mem_cons,List.not_mem_nil,or_false] at e
  refine ⟨?_,ss,k,?_⟩
  · rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [light] at p ⊢ <;> grind
  intro q m i s
  have b := t q m i s
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Bool.or_eq_true] at b ⊢ <;> grind

theorem Violation.better {a b : H} (v : Violation a) (w : Violation b) : Violation (better a b) := by
  unfold Local.better;split <;> assumption
theorem Violation.order {h} (b : Violation h) : Violation (order h) := by
  suffices aux : ∀ l : List Nat, l ⊆ moves → ∀ i, Violation i →
      Violation (l.foldl (fun x g => Local.better x (act g x)) i) from
    aux _ (fun _ e => List.mem_cons_of_mem 64 e) _ b
  intro l;induction l with
  | nil => exact fun _ _ e => e
  | cons x l ih =>
    intro z i bad
    exact ih (fun _ e => z (List.mem_cons_of_mem x e)) _ (bad.better (bad.rename x (z (by simp))))
theorem Violation.norm {h} (b : Violation h) : Violation (normal h) := by
  suffices aux : ∀ l : List H, (∀ i ∈ l, Violation i) → ∀ x, Violation x →
      Violation (l.foldl (fun y i => Local.better y (Local.better (Local.order i) (Local.order (act 64 i)))) x) from
    aux _ (fun _ e => b.shuffle e) _ b
  intro l;induction l with
  | nil => exact fun _ _ e => e
  | cons i l ih =>
    intro z x e
    have a := z i (by simp)
    exact ih (fun _ m => z _ (List.mem_cons_of_mem _ m)) _ (e.better (a.order.better (a.rename 64 (by decide)).order))

def sm := masks.filter fun s => decide (reduced s)
def heads := sm.filter fun x => moves.all fun g => x.val ≤ (flip g x).val
def nextList (x : Mask) := sm.filter fun y => x.val ≤ y.val && moves.all fun g =>
  (flip g x).val != x.val || y.val ≤ (flip g y).val
def last (x y : Mask) := sm.filter fun z => y.val ≤ z.val && moves.all fun g =>
  (flip g x).val != x.val || (flip g y).val != y.val || z.val ≤ (flip g z).val
theorem smMem {x} (a : reduced x) : x ∈ sm :=
  List.mem_filter.mpr ⟨geometry.2.2.2.2.2.2.2 x,decide_eq_true a⟩
theorem least {h} (b : Violation h) : ∃ i, Violation i ∧ ∀ j, Violation j → key i ≤ key j := by
  suffices aux : ∀ n i, key i < n → Violation i →
      ∃ q, Violation q ∧ ∀ j, Violation j → key q ≤ key j from aux _ h (Nat.lt_succ_self _) b
  intro n;induction n with
  | zero => intro i v;omega
  | succ n ih =>
    intro i e v
    by_cases u : ∃ j, Violation j ∧ key j < key i
    · obtain ⟨j,z,t⟩ := u;exact ih _ (by omega) z
    exact ⟨i,v,fun j a => Nat.le_of_not_gt fun w => u ⟨j,a,w⟩⟩

theorem candidates {x y z} (a : Violation (x,y,z)) (m : ∀ j, Violation j →
    key (x,y,z) ≤ key j) : x ∈ heads ∧ y ∈ nextList x ∧ z ∈ last x y := by
  have sw (g) (e : g ∈ moves) := m _ (a.rename g e)
  have xy := m (y,x,z) (a.shuffle (by simp [shuffles]))
  have yz := m (x,z,y) (a.shuffle (by simp [shuffles]))
  simp only [key,act] at sw xy yz
  refine ⟨List.mem_filter.mpr ⟨smMem a.1.1,?_⟩,
    List.mem_filter.mpr ⟨smMem a.1.2.1,?_⟩,List.mem_filter.mpr ⟨smMem a.1.2.2.1,?_⟩⟩
  · apply List.all_eq_true.mpr;intro g u;have := sw g u;apply decide_eq_true;omega
  · simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,bne_iff_ne]
    refine ⟨by omega,fun g u => ?_⟩
    have := sw g u;omega
  · simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,bne_iff_ne]
    refine ⟨by omega,fun g u => ?_⟩
    have := sw g u;omega
end Zhu.Local
