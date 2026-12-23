import Five.Masks
import Five.Corner
set_option maxHeartbeats 1500000
namespace Zhu.Control
def tag (x : V) := if kind x = 256 ∨ kind x = 2048 ∨ kind x = 4096 then 0 else if kind x = 1024 then 1216 else if kind x = 8192 then 32 else kind x
def low (m : Nat) := 1279 &&& m = m
theorem clip {k m x y : Nat} (h : k &&& m = m) (g : x &&& k = y &&& k) :
    has x m = has y m := by
  simp only [has]
  rw [←h,←Nat.and_assoc,g,Nat.and_assoc]
theorem clipLow {x y} (g : x &&& 1279 = y &&& 1279) (m) (h : low m) : has x m = has y m :=
  clip h g

theorem ageCap (x : Nat) : age x = 0 ∨ age x = 1 ∨ age x = 2 ∨ age x = 3 := by
  unfold age
  cases has x 2048 <;> cases has x 4096 <;> decide
theorem fadeBits (x r : Nat) : fade r x &&& 2047 = x &&& 2047 := by
  unfold fade cool
  split
  · rfl
  rw [Nat.and_comm _ 2047,Nat.and_or_distrib_left,Nat.and_comm 2047 (x &&& 2047),Nat.and_assoc]
  rcases ageCap x with a|a|a|a <;> rw [a] <;> simp
theorem fadeLow (x r m) (h : low m) : has (fade r x) m = has x m := by
  apply clipLow _ _ h
  rw [show 1279 = (2047 &&& 1279 : Nat) by decide,←Nat.and_assoc,fadeBits,Nat.and_assoc]

theorem fadeAge (x r) : age (fade r x) = age x - fee r := by
  unfold fade
  split
  next e => simp [e]
  next e =>
    have one : fee r = 1 := by unfold fee at *;cases h : (r == 0 || r > 16 && r != 64 && r != 1216 && r != 16384) <;> simp_all
    rw [one]
    have a : has (x &&& 2047) 2048 = false := by simp [has,Nat.and_assoc]
    have b : has (x &&& 2047) 4096 = false := by simp [has,Nat.and_assoc]
    unfold cool
    rcases ageCap x with p|p|p|p <;> rw [p] <;> simp only [age,has_or,a,b] <;> decide
theorem fadePoison (x r) : poison (fade r x) = poison x := by
  unfold poison
  rw [clip (m:=512) (by decide) (fadeBits x r),clip (m:=256) (by decide) (fadeBits x r),
      clip (m:=32) (by decide) (fadeBits x r)]
def fits (r : Nat) (x : V) := r = tag x ∨ (r = 16384 ∧ kind x = 256)
theorem fitsFacts {r x} (h : fits r x) :
    (if r = 16384 then 0 else r) = tag x ∧
    (∀ i : Nat, 0 < i → i ≤ 16 → (r == i) = (kind x == i)) ∧
    (r = 1216 ↔ x = 35) ∧ (r = 64 ↔ kind x = 64) ∧ (kind x = 32 → r = 32) := by
  have a : ∀ x, kind x = 1024 ↔ x = 35 := by native_decide
  have b : ∀ x, kind x ≠ 16384 ∧ kind x ≠ 1216 := by native_decide
  specialize a x
  specialize b x
  unfold fits tag at *
  grind (splits := 25)

theorem inkLow (s : S) (b r c m) (h : low m) {x} (fit : fits r x) :
    has (ink s b r c) m = has (tag x) m := by
  have e := (fitsFacts fit).1
  apply clipLow _ _ h
  rw [←e]
  unfold ink
  split
  next z =>
    have : r = 32 := by simpa using z
    subst r;split <;> first | rfl | split <;> rfl
  split
  next z =>
    have : r = 64 := by simpa using (Bool.and_eq_true_iff.mp z).2
    subst r;split <;> rfl
  simp

theorem inkAge (s : S) (b r c y) {x} (fit : fits r x) (no : ¬(b = true ∧ r = 64)) :
    age (fade r y ||| ink s b r c) = age y - fee r := by
  have zero : ink s b r c &&& 6144 = 0 := by
    have e := (fitsFacts fit).1
    have z : (b && r == 64) = false := by simp;grind
    unfold ink
    rw [z]
    split
    · split <;> first | rfl | split <;> rfl
    simp only [Bool.false_eq_true,↓reduceIte,beq_iff_eq,e]
    exact (show ∀ x, tag x &&& 6144 = 0 by native_decide) x
  rw [←fadeAge]
  have eq : (fade r y ||| ink s b r c) &&& 6144 = fade r y &&& 6144 := by
    rw [Nat.and_comm _ 6144,Nat.and_or_distrib_left,Nat.and_comm 6144 (ink s b r c),zero,Nat.or_zero,Nat.and_comm]
  unfold age
  rw [clip (m:=2048) (by decide) eq,clip (m:=4096) (by decide) eq]

theorem inkPoison (s : S) (b r c) {x} (fit : fits r x) :
    let n := poison (fade r c ||| ink s b r c)
    3 ≤ n ∨ poison c + (kind x == 32).toNat ≤ n := by
  have base := fadePoison c r
  have small (m : Nat) (e : 2047 &&& m = m) : has (fade r c) m = has c m := clip e (fadeBits c r)
  by_cases h : r = 32
  · subst r
    cases (kind x == 32)
    all_goals simp only [poison,ink,beq_self_eq_true,↓reduceIte,has_or,small 512 (by decide),
      small 256 (by decide),small 32 (by decide)]
    all_goals cases has c 512 <;> cases has c 256 <;> cases has c 32 <;> decide
  have ne := mt (fitsFacts fit).2.2.2.2 h
  have monotone (u w : Nat) : poison u ≤ poison (u ||| w) := by
    simp only [poison,has_or];grind
  exact .inr (by simp only [show (kind x == 32) = false by simp [ne],Bool.toNat_false,Nat.add_zero]
                 rw [←base];apply monotone)

theorem ageInk (s : S) (x : Nat) (e : age x = 0) :
    age (fade 64 x ||| ink s true 64 x) = seedAge s := by
  have a : has x 2048 = false := by unfold age at e;cases h : has x 2048 <;> simp_all
  have b : has x 4096 = false := by unfold age at e;cases h : has x 4096 <;> simp_all
  have g : seedAge s = 3 ∨ seedAge s = 2 := by unfold seedAge;split <;> simp
  rw [show fade 64 x = x by rfl]
  rcases g with h|h <;> simp only [ink,h,show (64 == (32 : Nat)) = false by decide,Bool.false_eq_true,age,beq_self_eq_true,↓reduceIte,Bool.and_self] <;>
    simp only [has_or,a,b] <;> decide

theorem tagCost : ∀ x, cost x ≤ fee (tag x) := by native_decide
theorem tagFree : ∀ x, fee (tag x) = 0 → ∀ a, inT a x = false := by native_decide
theorem isHy : ∀ x, tag x = 1216 ↔ x = 35 := by native_decide

variable {k : Nat} {s : Board k} {x : V} {c : Fin k}
theorem occupy (lg : Legal s x c) :
    occupied (put s x c) = occupied s + (kind x == 64).toNat := by
  have change (l : List V) (nd : l.Nodup) :
      l.countP (fun i => (put s x c i).isSome) =
      l.countP (fun i => (s i).isSome) + (l.contains x).toNat := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨m,n⟩ := List.nodup_cons.mp nd
      rw [List.countP_cons,List.countP_cons,ih n]
      by_cases e : x=a
      · subst a; simp [put,lg.1,m]
      simp only [List.contains_cons,put,if_neg e,beq_eq_false_iff_ne.mpr e,Bool.false_or]
      omega
  have h := change Sats (by decide)
  rw [(show ∀ i, Sats.contains i = (kind i == 64) by native_decide) x] at h
  exact h
theorem lossSaving (e : occurs s 64 c) : loss s c + 1 ≤ occupied s := by
  obtain ⟨i,r,p⟩ := e
  have hi : i ∈ Sats := (show ∀ i, kind i = 64 → i ∈ Sats by native_decide) i r
  have test (l : List V) (m : i ∈ l) :
      l.countP (spoiled s c) + 1 ≤ l.countP (fun j => (s j).isSome) := by
    induction l with
    | nil => simp at m
    | cons a l ih =>
      rw [List.countP_cons,List.countP_cons]
      rcases List.mem_cons.mp m with u|u
      · subst a
        have bound : l.countP (spoiled s c) ≤ l.countP (fun j => (s j).isSome) :=
          monotoneCount l (fun _ _ h => (Bool.and_eq_true_iff.mp h).1)
        simp [spoiled,p] at *
        omega
      have := ih u
      have good : spoiled s c a → (s a).isSome := fun h => (Bool.and_eq_true_iff.mp h).1
      grind
  exact test Sats hi
end Zhu.Control
