import Five.Alice
import Join.Game
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
namespace Join

def inc (i : Zhu.V) : V := ⟨i.val,by omega⟩
def cut (s : Board 5) : Zhu.Board 5 := fun i => s (inc i)
def extra (s : Board 5) := room s 512
theorem internal : ∀ i j, adj (inc i) (inc j) = Zhu.adj i j := by native_decide
theorem inside : ∀ i, kind (inc i) ≠ 512 := by native_decide
theorem parts : ∀ i, kind i = 512 ∨ ∃ j, inc j = i := by native_decide
theorem onlyZero : ∀ i y, adj (inc i) y → kind y = 512 → i = 0 := by native_decide

variable {s t : Board 5}
theorem update (s : Board 5) (i : Zhu.V) (c : Fin 5) :
    cut (put s (inc i) c) = Zhu.put (cut s) i c := by
  funext j
  have inj : inc i = inc j ↔ i = j := by simp [inc,Fin.ext_iff]
  simp [cut,put,Zhu.put,inj]

theorem push (z : s 0 ≠ none) {u} (m : Zhu.Move (cut s) u) :
    ∃ t, Move s t ∧ cut t = u ∧ extra t = extra s := by
  obtain ⟨i,c,⟨e,a⟩,rfl⟩ := m
  change s (inc i) = none at e
  have ne : i ≠ 0 := by intro h;subst i;exact z e
  refine ⟨_,⟨inc i,c,⟨e,?_⟩,rfl⟩,update _ _ _,?_⟩
  · intro y ed
    rcases parts y with h|⟨j,rfl⟩
    · exact False.elim (ne (onlyZero i y ed h))
    exact a j (by rwa [← internal])
  simpa [extra,show (kind (inc i) == 512) = false by simp [inside]] using room_update s (inc i) c e 512

theorem splitMove (m : Move s t) :
    (Zhu.Move (cut s) (cut t) ∧ extra t = extra s) ∨
    (cut t = cut s ∧ extra t + 1 = extra s) := by
  obtain ⟨i,c,⟨e,a⟩,rfl⟩ := m
  rcases parts i with h|⟨j,rfl⟩
  · right
    constructor
    · funext j
      have ne : i ≠ inc j := by intro q;subst i;exact inside j h
      simp [cut,put,ne]
    simpa [extra,h] using room_update s i c e 512
  refine .inl ⟨⟨j,c,⟨e,?_⟩,update _ _ _⟩,?_⟩
  · intro y ed
    exact a (inc y) (by rwa [internal])
  simpa [extra,show (kind (inc j) == 512) = false by simp [inside]] using room_update s (inc j) c e 512

set_option synthInstance.maxSize 4096 in
theorem side (h : 0 < extra s) : ∃ t, Move s t ∧ cut t = cut s ∧ extra t + 1 = extra s := by
  obtain ⟨i,ki,e⟩ := (room_pos _ _).mp h
  have small : ∀ i, kind i = 512 → ∀ j, adj i j → j = 0 ∨
      (kind j = 512 ∧ i ≠ j) := by native_decide
  have four : ∀ i, kind i = 512 → ∃ a b c : Fin 4, ∀ j, kind j = 512 → i ≠ j →
      j.val = 121 + a.val ∨ j.val = 121 + b.val ∨ j.val = 121 + c.val := by native_decide
  obtain ⟨a,b,c,g⟩ := four i ki
  let f (m : Fin 4) : V := ⟨121+m.val,by omega⟩
  let r (j) := (s j).getD 0
  have exist : ∀ a b c d : Fin 5, ∃ x : Fin 5, x ∉ [a,b,c,d] := by native_decide
  obtain ⟨x,hx⟩ := exist (r 0) (r (f a)) (r (f b)) (r (f c))
  refine ⟨_,⟨i,x,⟨e,?_⟩,rfl⟩,?_,?_⟩
  · intro j ed eq
    have eqs : j = 0 ∨ j = f a ∨ j = f b ∨ j = f c := by
      rcases small i ki j ed with t|⟨t,n⟩
      · exact .inl t
      rcases g j t n with v|v|v
      · exact .inr (.inl (Fin.ext v))
      · exact .inr (.inr (.inl (Fin.ext v)))
      exact .inr (.inr (.inr (Fin.ext v)))
    apply hx
    rcases eqs with rfl|rfl|rfl|rfl <;> simp [r,eq]
  · funext j
    have ne : i ≠ inc j := by intro q;subst i;exact inside j ki
    simp [cut,put,ne]
  simpa [extra,ki] using room_update s i x e 512

theorem decrease (m : Move s t) : blanks t + 1 = blanks s := by
  obtain ⟨x,c,l,rfl⟩ := m
  exact blanks_update _ _ _ l.1
theorem keepZero (m : Move s t) (z : s 0 ≠ none) : t 0 ≠ none := by
  obtain ⟨c,h⟩ := Option.ne_none_iff_exists'.mp z
  rw [extends_move m _ _ h];simp

theorem allFull (h : Zhu.Full (cut s)) (e : extra s = 0) : Full s := by
  intro i hi
  rcases parts i with ki|⟨j,rfl⟩
  · have p : 0 < extra s := (room_pos _ _).mpr ⟨_,ki,hi⟩
    omega
  exact h j hi

theorem done (h : Zhu.Full (cut s)) (b) : Wins b s := by
  suffices ∀ n t, blanks t < n → Zhu.Full (cut t) → ∀ p, Wins p t from
    this _ _ (Nat.lt_succ_self _) h b
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro u le hu p
    by_cases e : extra u = 0
    · exact .finish (allFull hu e)
    obtain ⟨t,m,eq,_⟩ := side (s:=u) (by omega)
    cases p
    · exact .alice m (ih _ (by have := decrease m;omega) (by rwa [eq]) _)
    apply Wins.bob ⟨_,m⟩
    intro v mv
    rcases splitMove mv with ⟨⟨i,c,l,_⟩,_⟩|⟨q,_⟩
    · exact False.elim (hu _ l.1)
    exact ih _ (by have := decrease mv;omega) (by rwa [q]) _

theorem transport {b} (z : s 0 ≠ none) (ev : extra s % 2 = 0) (w : Zhu.Wins b (cut s)) :
    Wins b s := by
  suffices ∀ n t, blanks t < n → t 0 ≠ none → extra t % 2 = 0 →
      ∀ p, Zhu.Wins p (cut t) → Wins p t from this _ _ (Nat.lt_succ_self _) z ev _ w
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro u le zu eu p hp
    generalize hs : cut u = r at hp
    cases hp with
    | finish h => exact done (by rwa [hs]) _
    | alice m hw =>
      rw [← hs] at m
      obtain ⟨t,mv,q,e⟩ := push zu m
      exact .alice mv (ih _ (by have := decrease mv;omega) (keepZero mv zu)
        (by rwa [e]) _ (by rwa [q]))
    | bob ok rep =>
      rw [← hs] at ok rep
      obtain ⟨v,m⟩ := ok
      obtain ⟨_,mv,_⟩ := push zu m
      apply Wins.bob ⟨_,mv⟩
      intro t a
      have d := decrease a
      have tz := keepZero a zu
      rcases splitMove a with ⟨q,e⟩|⟨q,e⟩
      · exact ih _ (by omega) tz (by omega) _ (rep _ q)
      obtain ⟨x,b,r,g⟩ := side (s:=t) (by omega)
      exact .alice b (ih _ (by have := decrease b;omega) (keepZero b tz)
        (by omega) _ (by rw [r,q];exact .bob ⟨v,m⟩ rep))

theorem five : Alice 5 := by
  let a : Board 5 := fun _ => none
  have m : Legal a 0 0 := by simp [Legal,a]
  apply Wins.alice (t:=put a 0 0) ⟨_,_,m,rfl⟩
  apply transport (by simp [put]) (by native_decide)
  rw [show (0 : V) = inc 0 from rfl,update]
  have act : Zhu.Legal (cut a) 0 0 := by simp [Zhu.Legal,a,cut]
  exact Zhu.Small.openingWin Zhu.Small.entry
    ⟨⟨0,rfl,by simp [Zhu.put]⟩,Zhu.Small.advanceReal Zhu.Small.blank act⟩
    (by native_decide)
#print axioms five
end Join
