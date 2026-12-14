module

public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
三人各选 0 或 1，模 7。将两个大于 1 的单人比值写成 3^a/2^k、3^c/2^k，
即它们的约分后分母都取允许的最小整数。计算这一限制下的最优公共分母指数。
-/

@[expose] public section

namespace GreatWave.SmallDenominators

private theorem seven (n : ℕ) : 3^n ≡ 1 [MOD 7] ↔ 6 ∣ n := by
  have h : 3^n ≡ 3^(n%6) [MOD 7] := by
    calc
      3^n = 3^(n%6) * (3^6)^(n/6) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ 3^(n%6) * 1^(n/6) [MOD 7] :=
        ((by decide : 3^6 ≡ 1 [MOD 7]).pow (n/6)).mul_left _
      _ = _ := by simp
  constructor
  · intro he
    have hres : ∀ i : Fin 6, 3^i.val ≡ 1 [MOD 7] → i.val = 0 := by decide
    exact Nat.dvd_of_mod_eq_zero (hres ⟨n%6,Nat.mod_lt _ (by decide)⟩ (h.symm.trans he))
  · intro hd
    simpa [Nat.mod_eq_zero_of_dvd hd] using h

private theorem two (n m : ℕ) (hn : 0 < n) (he : Even n) (hm : 2 ≤ m) :
    3^n ≡ 1 [MOD 2^m] ↔ 2^(m-2) ∣ n := by
  have h1 : 1 < 3^n := Nat.one_lt_pow hn.ne' (by decide)
  have ht := Nat.multiplicity_pow_two_sub_one (by decide : 1 < 3) (by decide) hn.ne' he
  have h4 : multiplicity 2 (3+1 : ℕ) = 2 :=
    multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have h2 : multiplicity 2 (3-1 : ℕ) = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  rw [h4, h2] at ht
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' h1.le, Nat.pow_dvd_iff_le_multiplicity (by decide)
    (show 3^n - 1 ≠ 0 by omega), Nat.pow_dvd_iff_le_multiplicity (by decide) hn.ne']
  omega

theorem order (m n : ℕ) (hm : 3 ≤ m) (hn : 0 < n) :
    3^n ≡ 1 [MOD 7*2^m] ↔ 3*2^(m-2) ∣ n := by
  rw [← Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 7 2).pow_right m), seven]
  constructor
  · rintro ⟨h6,ho⟩
    have he : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 6) h6)
    exact ((by decide : Nat.Coprime 3 2).pow_right _).mul_dvd_of_dvd_of_dvd
      (dvd_trans (by decide : 3 ∣ 6) h6) ((two n m hn he (by omega)).mp ho)
  · intro hd
    have h6 : 6 ∣ n := dvd_trans (show 3*2^1 ∣ 3*2^(m-2) from
      Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))) hd
    have he : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 6) h6)
    exact ⟨h6,(two n m hn he (by omega)).mpr (dvd_trans (dvd_mul_left _ _) hd)⟩

/-- 3 的任意非负整数次幂，模 8 只能余 1 或 3。 -/
theorem no_minus (n : ℕ) : ¬ (3:ℤ)^n ≡ -1 [ZMOD 8] := by
  have h : (3:ℤ)^n % 8 = 1 ∨ (3:ℤ)^n % 8 = 3 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ, Int.mul_emod]
      rcases ih with h|h <;> rw [h] <;> decide
  intro hm
  have hh := hm.eq
  omega

/-- 允许的有符号整数余差。实际误差等于余差的绝对值除以 2^s。 -/
def Residue (a s t : ℕ) : Prop :=
  ∃ r : ℤ, (3:ℤ)^a ≡ r [ZMOD (7:ℤ)*2^s] ∧ r.natAbs ≤ t

def Fits (k a c : ℕ) : Prop :=
  2^(k+k) ≤ 3^a ∧ 2^(k+k) ≤ 3^c ∧
  Residue a k 1 ∧ Residue c k 1 ∧ Residue (a+c) (k+k) (2^k)

def cost (k a c : ℕ) := max (k+k) (a+c)

private theorem signed_one (a k : ℕ) (hk : 2 ≤ k) (hr : Residue a k 1) :
    ∃ r : ℤ, (3:ℤ)^a ≡ r [ZMOD (7:ℤ)*2^k] ∧ (r = 1 ∨ r = -1) := by
  obtain ⟨r,h,ht⟩ := hr
  refine ⟨r,h,?_⟩
  have hn : r ≠ 0 := by
    intro he
    subst r
    have h2 : (2:ℤ)^1 ∣ (7:ℤ)*2^k :=
      dvd_trans (pow_dvd_pow _ (by omega)) (dvd_mul_left _ _)
    have hv := (h.of_dvd h2).dvd_iff.mpr (dvd_zero _)
    have hcop := (by decide : Nat.Coprime 2 3).pow_right a
    have : 2 ∣ (3:ℕ)^a := by exact_mod_cast hv
    exact (by decide : (2:ℕ) ≠ 1) (hcop.eq_one_of_dvd this)
  omega

theorem product_congruence (k a c : ℕ) (hk : 2 ≤ k) (h : Fits k a c) :
    3^(a+c) ≡ 1 [MOD 7*2^(k+k)] := by
  obtain ⟨_,_,ha,hc,t,ht,hsmall⟩ := h
  obtain ⟨r,hr,er⟩ := signed_one a k hk ha
  obtain ⟨s,hs,es⟩ := signed_one c k hk hc
  have hmul := hr.mul hs
  rw [← pow_add] at hmul
  have he : (7:ℤ)*2^k ∣ (7:ℤ)*2^(k+k) := mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))
  have hdiff := ((ht.of_dvd he).symm.trans hmul).dvd
  have hrs : r*s = 1 ∨ r*s = -1 := by
    rcases er with rfl|rfl <;> rcases es with rfl|rfl <;> decide
  have hbound : (r*s - t).natAbs < ((7:ℤ)*2^k).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    change (r*s - t).natAbs < 7*2^k
    have := Nat.two_pow_pos k
    omega
  have hst : r*s = t := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiff hbound)
  rw [← hst] at ht
  rcases hrs with hp|hn
  · rw [hp] at ht
    exact_mod_cast ht
  · rw [hn] at ht
    have h8 : (2:ℤ)^3 ∣ (7:ℤ)*2^(k+k) :=
      dvd_trans (pow_dvd_pow _ (by omega)) (dvd_mul_left _ _)
    exact False.elim (no_minus _ (ht.of_dvd h8))

def threshold (k : ℕ) := 3 * 2^(k+k-2)

def half (k : ℕ) := 3 * 2^(k+k-3)

theorem forced_multiple (k a c : ℕ) (hk : 2 ≤ k) (h : Fits k a c) :
    threshold k ∣ (a+c) := by
  have hp : 0 < a+c := by
    have ha := h.1
    have hq : 1 < 2^(k+k) := Nat.one_lt_pow (by omega) (by decide)
    by_contra hn
    rw [show a = 0 by omega,pow_zero] at ha
    omega
  exact (order _ _ (by omega) hp).mp (product_congruence k a c hk h)

private theorem one_residue {a s t : ℕ} (ht : 0 < t) (h : 3^a ≡ 1 [MOD 7*2^s]) :
    Residue a s t :=
  ⟨1, by exact_mod_cast h, ht⟩

private theorem twice_half (k : ℕ) (hk : 2 ≤ k) : half k + half k = threshold k := by
  unfold half threshold
  rw [show k+k-2 = (k+k-3)+1 by omega, pow_succ]
  omega

private theorem half_large (k : ℕ) (hk : 2 ≤ k) : k+k ≤ half k := by
  have h : k+k-3 < 2^(k+k-3) := Nat.lt_two_pow_self
  unfold half
  omega

theorem sharp (k : ℕ) (hk : 2 ≤ k) :
    Fits k (half k) (half k) ∧ cost k (half k) (half k) = threshold k ∧
      ∀ a c, Fits k a c → threshold k ≤ cost k a c := by
  have hb := half_large k hk
  have h2 := twice_half k hk
  have hl : 2^(k+k) ≤ 3^(half k) :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans (Nat.pow_le_pow_right (by decide) hb)
  have hr : Residue (half k) k 1 := by
    apply one_residue (by decide)
    have he : 3^(half k) ≡ 1 [MOD 7*2^(k+k-1)] := by
      apply (order _ _ (by omega) (by omega)).mpr
      rw [show k+k-1-2 = k+k-3 by omega]
      exact dvd_refl _
    exact he.of_dvd (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega)))
  have ht : Residue (half k + half k) (k+k) (2^k) := by
    apply one_residue (Nat.two_pow_pos _)
    apply (order _ _ (by omega) (by omega)).mpr
    rw [h2]
    exact dvd_refl _
  refine ⟨⟨hl,hl,hr,hr,ht⟩,?_,fun a c h ↦ ?_⟩
  · unfold cost
    omega
  · have hq : 1 < 2^(k+k) := Nat.one_lt_pow (by omega) (by decide)
    have hp : 0 < a+c := by
      have ha := h.1
      by_contra hn
      rw [show a = 0 by omega,pow_zero] at ha
      omega
    exact (Nat.le_of_dvd hp (forced_multiple k a c hk h)).trans (le_max_right ..)

#print axioms forced_multiple
#print axioms sharp

end GreatWave.SmallDenominators
