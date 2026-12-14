import TauCeti.NumberTheory.DiophantineApproximation.Subspace.SIntegral
import HeightGap
import BoundedRank

/-!
给定精度 k，要求非对角线离模数的倍数至多 2^(-k)。
对任意固定底数 C，证明哪些模数允许一项表示且分母指数至多线性增长。
-/

open Finset Height IsDedekindDomain Module NumberField
open TauCeti.NumberField (affineProd exists_finset_submodule_of_integer_of_affineProd_le)

namespace GreatWave

private theorem point_integral (S : Finset PrimePlace) (x y : ℤ) :
    ∀ i, point x y i ∈ (S : Set PrimePlace).integer ℚ := by
  rw [Fin.forall_fin_two]
  constructor <;> apply (Set.mem_integer_iff_finitePlace _ _).mpr
  · exact fun v _ ↦ finite_int_le (FinitePlace.mk v) x
  · exact fun v _ ↦ finite_int_le (FinitePlace.mk v) y

private theorem height_bound {x y : ℤ} {B : ℝ} (hx : x ≠ 0)
    (h : ∀ i, |((point x y i : ℚ) : ℝ)| ≤ B) :
    mulHeight (point x y) ≤ B := by
  have h' := NumberField.mulHeight_le_prod ∅ (point_ne hx) (point_integral ∅ x y)
  rw [prod_empty, mul_one, Fintype.prod_unique, one_at_infinity, pow_one] at h'
  apply h'.trans
  exact ciSup_le fun i ↦ by rw [Rat.infinitePlace_apply, Rat.cast_abs]; exact h i

private theorem affine_bound {C b k D : ℕ} {x z : ℤ} {S : Finset PrimePlace}
    (hs : ∀ v ∉ S, FinitePlace.mk v (C : ℚ) = 1)
    (hd : D ∣ C^b) (hD : 0 < D) (hx : x ≠ 0) (hxd : x.natAbs ∣ D*D)
    (herr : 2^k * (x + ↑D*z).natAbs ≤ D) :
    affineProd S id forms (point x (↑D*z)) ≤ ((2:ℝ)^k)⁻¹ := by
  rw [affineProd, Fintype.prod_unique, one_at_infinity, pow_one]
  have r := product_small hs hd hD hx hxd herr
  rw [← forms_inf x (↑D*z) default] at r
  exact r

private def small (S : Finset PrimePlace) (ε : ℝ) (x y : ℤ) : Prop :=
  affineProd S id forms (point x y) ≤ mulHeight (point x y) ^ (-ε)

private theorem separated (S : Finset PrimePlace) (ε : ℝ) (he : 0 < ε) :
    ∃ R : ℕ, ∀ x y : ℤ, x ≠ 0 → x+y ≠ 0 →
      small S ε x y → x.natAbs ≤ R * (x+y).natAbs := by
  have hid (v : AbsoluteValue ℚ ℝ) : (id v).LiesOver v := ⟨by ext; simp⟩
  obtain ⟨T,hT,hcover⟩ :=
    exists_finset_submodule_of_integer_of_affineProd_le S id
      (fun _ ↦ hid _) (fun _ _ ↦ hid _)
      forms (fun _ ↦ forms_independent _) (fun _ _ ↦ forms_independent _) he
  obtain ⟨R,hR⟩ := line_gap T hT
  refine ⟨R, fun x y hx hn hprod ↦ ?_⟩
  obtain ⟨W,hw,hm⟩ := hcover (point x y) (point_ne hx) (point_integral S x y) hprod
  exact hR W hw x y hm hn

private theorem small_height_product {C b k D L : ℕ} {x z : ℤ} {S : Finset PrimePlace}
    (hc : 2 ≤ C) (hs : ∀ v ∉ S, FinitePlace.mk v (C : ℚ) = 1)
    (hk : 0 < k) (hb : b ≤ L*k) (hd : D ∣ C^b) (hD : 0 < D)
    (hx : x ≠ 0) (hxd : x.natAbs ∣ D*D) (herr : 2^k * (x + ↑D*z).natAbs ≤ D) :
    small S (((C*L+C*L+1 : ℕ) : ℝ)⁻¹) x (↑D*z) := by
  unfold small
  have hheight := height_bound hx (coord_bound hc hk hb hd hD hxd herr)
  exact (affine_bound hs hd hD hx hxd herr).trans
    (height_exponent (mulHeight_pos (point x (↑D*z))) (Nat.succ_pos _) hheight)

private theorem cutoff (C L : ℕ) (P : ℤ → ℤ → Prop)
    (hsep : ∃ R : ℕ, ∀ x y : ℤ, x ≠ 0 → x+y ≠ 0 → P x y → x.natAbs ≤ R * (x+y).natAbs)
    (hit : ∀ {b k D : ℕ} {x z : ℤ}, 0 < k → b ≤ L*k → D ∣ C^b → 0 < D →
      x ≠ 0 → x.natAbs ∣ D*D → 2^k * (x + ↑D*z).natAbs ≤ D → P x (↑D*z)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ b ≤ L*k, ∀ D : ℕ, 0 < D → D ∣ C^b →
    ∀ x z : ℤ, D ≤ x.natAbs → x.natAbs ∣ D*D →
      2^k * (x + ↑D*z).natAbs ≤ D → x + ↑D*z = 0 := by
  obtain ⟨R,hR⟩ := hsep
  use R+1
  intro k hk b hb D hD hd x z hx hxd herr
  have hx0 : x ≠ 0 := Int.natAbs_pos.mp (Nat.lt_of_lt_of_le hD hx)
  have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.succ_pos R) hk
  have hprod := hit hk0 hb hd hD hx0 hxd herr
  apply Classical.byContradiction
  intro hne
  have hratio := hR x (↑D*z) hx0 hne hprod
  have hle := Nat.le_trans herr (Nat.le_trans hx hratio)
  have hlt : R < 2^k := Nat.lt_trans (show R < k from hk) Nat.lt_two_pow_self
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right hlt (Int.natAbs_pos.mpr hne))) hle

/-- 如果 D 整除 C^b，x 非零且整除 D²，那么在 b ≤ Lk 的预算下，
|x| ≥ D 时，x/D 与整数距离至多 2^(-k) 就迫使这个距离等于零。
阈值只依赖 C 和 L。 -/
theorem integer_gap (C L : ℕ) (hc : 2 ≤ C) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ b ≤ L*k, ∀ D : ℕ, 0 < D → D ∣ C^b →
    ∀ x z : ℤ, D ≤ x.natAbs → x.natAbs ∣ D*D →
      2^k * (x + ↑D*z).natAbs ≤ D → x + ↑D*z = 0 := by
  obtain ⟨S,hs⟩ := support_base C (by omega)
  refine cutoff C L (small S (((C*L+C*L+1 : ℕ) : ℝ)⁻¹)) (separated S _ (by positivity)) ?_
  intro b k D x z
  exact small_height_product hc hs

end GreatWave

namespace ATG.Tensor

/-- 无论给多少倍的线性预算，足够高精度时，一项表示都必须超过它。
允许人数、标签数和模数同时变化。 -/
theorem superlinear (C L : ℕ) (hc : 2 ≤ C) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n d M b : ℕ, 0 < n → 2 ≤ d →
      (¬ ∃ e : ℕ, M ∣ C^e) → Within n d C M k b 1 → L*k < b := by
  obtain ⟨k₀,h⟩ := GreatWave.integer_gap C L hc
  refine ⟨k₀, fun k hk n d M b hn hd hbad hrep ↦ ?_⟩
  obtain ⟨D,x,z,hD,hdiv,hx,hxd,hne,herr⟩ := extract_large hn hd hbad hrep
  exact lt_of_not_ge fun hb ↦ hne (h k hk b hb D hD hdiv x z hx hxd herr)

def LinearBudget (n d C M r : ℕ) : Prop :=
  ∃ L : ℕ, ∀ k : ℕ, 0 < k → Within n d C M k (L*k) r

/-- 所有底数的分类。第二项总能实现线性预算，一项时的充要条件是 M 整除 C 的某个幂。 -/
theorem linear_budget_iff (n d C M : ℕ) (hn : 0 < n) (hd : 2 ≤ d)
    (hc : 2 ≤ C) (hm : 2 ≤ M) :
    LinearBudget n d C M 2 ∧ (LinearBudget n d C M 1 ↔ ∃ e : ℕ, M ∣ C^e) := by
  have bound (a t k : ℕ) (hk : 0 < k) : (a+k)*t ≤ ((a+1)*t)*k := by
    rw [Nat.mul_right_comm (a+1), Nat.add_mul a 1 k, Nat.one_mul]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hk) _)
  constructor
  · refine ⟨(M+1)*(cap n d+1),fun k hk ↦ ?_⟩
    exact within_mono (two_linear n d C M k M hc hm (Nat.le_of_lt (Nat.lt_pow_self hc)))
      (bound M _ k hk)
  constructor
  · rintro ⟨L,hL⟩
    by_contra hbad
    obtain ⟨k₀,h⟩ := superlinear C L hc
    exact (lt_irrefl _) (h (k₀+1) (by omega) n d M _ hn hd hbad (hL _ (by omega)))
  · rintro ⟨e,he⟩
    refine ⟨(e+1+1)*(cap n d+1),fun k hk ↦ ?_⟩
    apply within_mono (one_linear n d C M k e hc he)
    rw [show e+(k+1) = e+1+k by omega]
    exact bound _ _ _ hk

/-- 模七、分母为六的幂。每个精度都能用一项，但最终超出任意给定的线性预算。 -/
theorem six_seven (n d : ℕ) (hn : 0 < n) (hd : 2 ≤ d) :
    (∀ k : ℕ, 0 < k → ∃ b, Within n d 6 7 k b 1) ∧
    (∀ L : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ b, Within n d 6 7 k b 1 → L*k < b) ∧
    (∀ k, Within n d 6 7 k ((2+k)*(cap n d+1)) 2) := by
  refine ⟨fun k hk ↦ ?_,fun L ↦ ?_,fun k ↦ two_linear n d 6 7 k 2 (by decide) (by decide) (by decide)⟩
  · apply (exists_within_iff ..).mpr
    exact sufficient n d 6 7 1 (2^k) (by decide) (by decide) (by decide)
      (one_lt_pow₀ (by decide) hk.ne')
      (Or.inr ⟨2,3,by decide,by decide,by decide,by decide,by decide⟩)
  · obtain ⟨k₀,h⟩ := superlinear 6 L (by decide)
    refine ⟨k₀,fun k hk b ↦ h k hk n d 7 b hn hd ?_⟩
    rintro ⟨e,he⟩
    have h1 := ((by decide : Nat.Coprime 7 6).pow_right e).eq_one_of_dvd he
    omega

#print axioms GreatWave.integer_gap
#print axioms superlinear
#print axioms linear_budget_iff
#print axioms six_seven

end ATG.Tensor
