import Std

/-!
三方对称指数模板，标签为 0 到 N，共 N+1 个。
Safe 表示非对角指数小于等于 -l 或大于等于 q。
Denominator 表示所有指数都大于等于 -b。
-/
namespace ATG.Three

def Sorted (N : Nat) (a : Nat → Nat) : Prop :=
  ∀ i j, i ≤ j → j ≤ N → a i ≤ a j

def Safe (N q l : Nat) (a : Nat → Nat) : Prop :=
  ∀ i j k, i ≤ N → j ≤ N → k ≤ N → (i ≠ k ∨ j ≠ k) →
    a i + a j + l ≤ 2 * a k ∨ 2 * a k + q ≤ a i + a j

def Denominator (N b : Nat) (a : Nat → Nat) : Prop :=
  ∀ i j k, i ≤ N → j ≤ N → k ≤ N → 2 * a k ≤ b + a i + a j

def NoProgression (N : Nat) (a : Nat → Nat) : Prop :=
  ∀ i j k, i ≤ N → j ≤ N → k ≤ N → (i ≠ k ∨ j ≠ k) → a i + a j ≠ 2 * a k

theorem denominator_iff (N b : Nat) (a : Nat → Nat) (hs : Sorted N a) :
    Denominator N b a ↔ 2 * (a N - a 0) ≤ b := by
  constructor
  · intro h
    have := h 0 0 N (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _)
    omega
  · intro h i j k hi hj hk
    have := hs 0 i (Nat.zero_le _) hi
    have := hs 0 j (Nat.zero_le _) hj
    have := hs k N hk (Nat.le_refl _)
    omega

theorem lower_bound (N q l b : Nat) (a : Nat → Nat) (hl : 0 < l)
    (hs : Sorted N a) (ha : Safe N q l a) (hb : Denominator N b a) :
    2 * N * q ≤ b := by
  have gap (i : Nat) (hi : i ≤ N) : a 0 + i*q ≤ a i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := ih (by omega)
      have := hs i (i+1) (by omega) hi
      have := ha (i+1) i i hi (by omega) (by omega) (Or.inl (by omega))
      rw [Nat.succ_mul]
      omega
  have := gap N (Nat.le_refl _)
  have := (denominator_iff N b a hs).mp hb
  rw [Nat.mul_assoc]
  omega

def scale (q : Nat) (a : Nat → Nat) := fun i => q * a i

theorem scaled_iff (N q l : Nat) (a : Nat → Nat) (hl : 0 < l) (hlq : l ≤ q) :
    Safe N q l (scale q a) ↔ NoProgression N a := by
  constructor
  · intro h i j k hi hj hk hn he
    have hp := h i j k hi hj hk hn
    unfold scale at hp
    rw [← Nat.mul_add, he, Nat.mul_left_comm q 2] at hp
    omega
  · intro h i j k hi hj hk hn
    have he := h i j k hi hj hk hn
    unfold scale
    rw [← Nat.mul_add, Nat.mul_left_comm 2 q]
    rcases Nat.lt_or_gt_of_ne he with hlt | hgt
    · have := Nat.mul_le_mul_left q (show a i + a j + 1 ≤ 2*a k by omega)
      rw [Nat.mul_succ] at this
      left; omega
    · have := Nat.mul_le_mul_left q (show 2*a k + 1 ≤ a i + a j by omega)
      rw [Nat.mul_succ] at this
      right; omega

def HasSpan (N L : Nat) : Prop :=
  ∃ a, Sorted N a ∧ NoProgression N a ∧ a N - a 0 ≤ L

def ScaledFits (N q l b : Nat) : Prop :=
  ∃ a, Sorted N a ∧ Safe N q l (scale q a) ∧ Denominator N b (scale q a)

theorem scaled_threshold (N q l b L : Nat) (hl : 0 < l) (hlq : l ≤ q)
    (hL : HasSpan N L) (hmin : ∀ t, HasSpan N t → L ≤ t) :
    ScaledFits N q l b ↔ 2*q*L ≤ b := by
  have hd (a : Nat → Nat) (hs : Sorted N a) :
      Denominator N b (scale q a) ↔ 2*q*(a N - a 0) ≤ b := by
    have hss : Sorted N (scale q a) := fun i j hij hj => Nat.mul_le_mul_left _ (hs i j hij hj)
    rw [denominator_iff _ _ _ hss, Nat.mul_assoc, Nat.mul_sub q]
    rfl
  constructor
  · rintro ⟨a,hs,ha,hb⟩
    have lt := hmin (a N - a 0) ⟨a,hs,(scaled_iff _ _ _ a hl hlq).mp ha,Nat.le_refl _⟩
    exact Nat.le_trans (Nat.mul_le_mul_left _ lt) ((hd a hs).mp hb)
  · intro hb
    obtain ⟨a,hs,hn,lt⟩ := hL
    exact ⟨a,hs,(scaled_iff _ _ _ a hl hlq).mpr hn,
      (hd a hs).mpr (Nat.le_trans (Nat.mul_le_mul_left _ lt) hb)⟩

private theorem midpoint (i j k : Nat) (he : i+j=2*k) (hn : i ≠ k ∨ j ≠ k) :
    2 * (k*k) < i*i + j*j := by
  have aux (a b : Nat) (h : a < b) (hm : a+b=2*k) : 2*(k*k) < a*a+b*b := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
    have hpos : 0 < t*t := Nat.mul_pos (by omega) (by omega)
    have hsq : 2*(a*a+b*b) = (a+b)*(a+b)+t*t := by rw [ht]; grind
    rw [hm, show 2*k*(2*k) = 4*(k*k) by grind] at hsq
    omega
  by_cases h : i < j
  · exact aux i j h he
  · rw [Nat.add_comm]
    exact aux j i (by omega) (by omega)

def slope (N q l : Nat) := q + 2*(l*(N*N))
def curve (N q l i : Nat) := slope N q l * i - l*(i*i)

private theorem curve_eq (N q l i : Nat) (hi : i ≤ N) :
    curve N q l i + l*(i*i) = slope N q l * i := by
  unfold curve
  apply Nat.sub_add_cancel
  by_cases h : i = 0
  · simp [h]
  · have := Nat.mul_le_mul_left l (Nat.mul_self_le_mul_self hi)
    have := Nat.le_mul_of_pos_right (slope N q l) (show 0 < i by omega)
    unfold slope at *
    omega

theorem curve_sorted (N q l : Nat) : Sorted N (curve N q l) := by
  intro i j hij hj
  by_cases h : i = j
  · rw [h]; exact Nat.le_refl _
  · have := curve_eq N q l i (by omega)
    have := curve_eq N q l j hj
    have := Nat.mul_le_mul_left l (Nat.mul_self_le_mul_self hj)
    have hs := Nat.mul_le_mul_left (slope N q l) (show i+1 ≤ j by omega)
    rw [Nat.mul_succ] at hs
    unfold slope at *
    omega

theorem curve_safe (N q l : Nat) (hlq : l ≤ q) : Safe N q l (curve N q l) := by
  intro i j k hi hj hk hn
  have ei := curve_eq N q l i hi
  have ej := curve_eq N q l j hj
  have ek := curve_eq N q l k hk
  have h1 := Nat.mul_le_mul_left l (Nat.mul_self_le_mul_self hi)
  have h2 := Nat.mul_le_mul_left l (Nat.mul_self_le_mul_self hj)
  have h3 := Nat.mul_le_mul_left l (Nat.mul_self_le_mul_self hk)
  have hs : slope N q l = q + 2*(l*(N*N)) := rfl
  by_cases he : i+j = 2*k
  · have ht := Nat.mul_le_mul_left l (show 2*(k*k)+1 ≤ i*i+j*j from midpoint i j k he hn)
    rw [Nat.mul_succ, Nat.mul_left_comm l 2, Nat.mul_add] at ht
    have hm := congrArg (fun z => slope N q l * z) he
    change slope N q l * (i+j) = slope N q l * (2*k) at hm
    rw [Nat.mul_add, Nat.mul_left_comm _ 2] at hm
    left; omega
  · rcases Nat.lt_or_gt_of_ne he with hlt | hgt
    · have ht := Nat.mul_le_mul_left (slope N q l) (show i+j+1 ≤ 2*k by omega)
      rw [Nat.mul_succ, Nat.mul_add, Nat.mul_left_comm _ 2] at ht
      left; omega
    · have ht := Nat.mul_le_mul_left (slope N q l) (show 2*k+1 ≤ i+j by omega)
      rw [Nat.mul_succ, Nat.mul_add, Nat.mul_left_comm _ 2] at ht
      right; omega

theorem curve_bound (N q l : Nat) :
    Denominator N (2*N*slope N q l) (curve N q l) := by
  rw [denominator_iff _ _ _ (curve_sorted N q l), Nat.mul_assoc, Nat.mul_comm N]
  have := curve_eq N q l N (Nat.le_refl N)
  omega

private theorem exists_min (P : Nat → Prop) (m : Nat) (h : P m) :
    ∃ L, P L ∧ ∀ t, P t → L ≤ t := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases he : ∃ t, t < m ∧ P t
    · obtain ⟨t,ht,hh⟩ := he
      exact ih t ht hh
    · exact ⟨m,h,fun t ht => Nat.le_of_not_lt (fun hlt => he ⟨t,hlt,ht⟩)⟩

theorem shortest_span (N : Nat) :
    ∃ L, HasSpan N L ∧ ∀ t, HasSpan N t → L ≤ t := by
  let a := curve N 1 1
  have hn : NoProgression N a := by
    intro i j k hi hj hk hne h
    have hs : a i+a j+1 ≤ 2*a k ∨ 2*a k+1 ≤ a i+a j :=
      curve_safe N 1 1 (by decide) i j k hi hj hk hne
    omega
  exact exists_min _ (a N - a 0) ⟨a,curve_sorted N 1 1,hn,Nat.le_refl _⟩

private theorem pow_le (a b : Nat) (h : 2^a ≤ 2^b) : a ≤ b := by
  exact Nat.le_of_not_lt fun hlt => Nat.not_le_of_gt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt) h

private theorem pow_dvd_iff (a b : Nat) : (2^a : Nat) ∣ 2^b ↔ a ≤ b := by
  exact ⟨fun h => pow_le a b (Nat.le_of_dvd (Nat.pow_pos (by decide)) h), Nat.pow_dvd_pow _⟩

/-- 非对角条目 2^u / 2^v 到 2^q 的整数倍的距离至多 2^(-l)。 -/
def Small (u v q l : Nat) : Prop :=
  ∃ t : Int, 2^l * (Int.ofNat (2^u) + Int.ofNat (2^v * 2^q) * t).natAbs ≤ 2^v

theorem small_iff (u v q l : Nat) (hq : 0 < q) (hl : 0 < l) :
    Small u v q l ↔ u+l ≤ v ∨ v+q ≤ u := by
  let D : Nat := 2^v
  let M : Nat := 2^q
  let Z : Nat := 2^u
  have hD : 0 < D := Nat.pow_pos (by decide)
  constructor
  · rintro ⟨t,ht⟩
    let w : Int := Int.ofNat Z + Int.ofNat (D*M) * t
    change 2^l * w.natAbs ≤ D at ht
    have hw : w.natAbs < D := by
      have h2 : 2 ≤ (2:Nat)^l := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hl
      have := Nat.le_trans (Nat.mul_le_mul_right w.natAbs h2) ht
      omega
    by_cases h : v ≤ u
    · obtain ⟨a,ha⟩ := (pow_dvd_iff v u).mpr h
      have hdw : Int.ofNat D ∣ w := by
        apply Int.dvd_add
        · exact Int.natCast_dvd_natCast.mpr ⟨a,ha⟩
        · apply Int.dvd_mul_of_dvd_left
          exact Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_right _ _)
      have hz : w = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdw hw
      have hdz : D*M ∣ Z := by
        apply Int.natCast_dvd_natCast.mp
        refine ⟨-t, ?_⟩
        change Int.ofNat Z = Int.ofNat (D*M) * (-t)
        rw [Int.mul_neg]
        unfold w at hz
        omega
      right
      apply (pow_dvd_iff (v+q) u).mp
      rw [Nat.pow_add]
      exact hdz
    · have hz : Z < D := Nat.pow_lt_pow_right (by decide) (by omega)
      have ht0 : t = 0 := by
        by_cases e : t = 0
        · exact e
        · have h2 : 2 ≤ M := by
            simpa [M] using Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hq
          have hpos : 0 < t.natAbs := by omega
          have hlo := Nat.le_trans (Nat.mul_le_mul_left D h2)
            (Nat.le_mul_of_pos_right (D*M) hpos)
          have hhi := Int.natAbs_sub_le w (Int.ofNat Z)
          rw [show w - Int.ofNat Z = Int.ofNat (D*M) * t by unfold w; omega,
            Int.natAbs_mul] at hhi
          change D*M*t.natAbs ≤ w.natAbs + Z at hhi
          omega
      left
      apply pow_le
      rw [Nat.pow_add, Nat.mul_comm]
      unfold w at ht
      rw [ht0, Int.mul_zero, Int.add_zero] at ht
      exact ht
  · rintro (h | h)
    · refine ⟨0, ?_⟩
      rw [Int.mul_zero, Int.add_zero]
      have hh := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) h
      rw [Nat.pow_add, Nat.mul_comm] at hh
      exact hh
    · obtain ⟨t,ht⟩ := (pow_dvd_iff (v+q) u).mpr h
      rw [Nat.pow_add] at ht
      refine ⟨-Int.ofNat t, ?_⟩
      rw [ht, Int.mul_neg]
      have cancel (z : Int) : z + -z = 0 := by omega
      simp [Int.ofNat_eq_natCast, Int.natCast_mul, cancel]

/-- 公共分母整除 2^b，非对角元素满足逐项误差，所有对角元素按定义都是 1。 -/
def Fits (N q l b : Nat) (a : Nat → Nat) : Prop :=
  (∀ i j k, i ≤ N → j ≤ N → k ≤ N → (2^(2*a k) : Nat) ∣ 2^b * 2^(a i+a j)) ∧
  ∀ i j k, i ≤ N → j ≤ N → k ≤ N → (i ≠ k ∨ j ≠ k) →
    Small (a i + a j) (2*a k) q l

theorem fits_iff (N q l b : Nat) (a : Nat → Nat) (hq : 0 < q) (hl : 0 < l) :
    Fits N q l b a ↔ Denominator N b a ∧ Safe N q l a := by
  unfold Fits Denominator Safe
  simp only [← Nat.pow_add, pow_dvd_iff, small_iff _ _ q l hq hl, Nat.add_assoc]

theorem bound_and_construction (N q l : Nat) (hl : 0 < l) (hlq : l ≤ q) :
    (∀ a b, Sorted N a → Fits N q l b a → 2*N*q ≤ b) ∧
    Fits N q l (2*N*slope N q l) (curve N q l) := by
  constructor
  · intro a b hs hf
    obtain ⟨hd,ha⟩ := (fits_iff N q l b a (by omega) hl).mp hf
    exact lower_bound N q l b a hl hs ha hd
  · exact (fits_iff _ _ _ _ _ (by omega) hl).mpr ⟨curve_bound N q l,curve_safe N q l hlq⟩

theorem exact_scaled_threshold (N q l : Nat) (hl : 0 < l) (hlq : l ≤ q) :
    ∃ L, HasSpan N L ∧ (∀ t, HasSpan N t → L ≤ t) ∧
      ∀ b, (∃ a, Sorted N a ∧ Fits N q l b (scale q a)) ↔ 2*q*L ≤ b := by
  obtain ⟨L,hL,hmin⟩ := shortest_span N
  refine ⟨L,hL,hmin,?_⟩
  intro b
  rw [← scaled_threshold N q l b L hl hlq hL hmin]
  unfold ScaledFits
  simp only [fits_iff N q l b _ (by omega) hl, and_comm]

#print axioms small_iff
#print axioms bound_and_construction
#print axioms exact_scaled_threshold

end ATG.Three
