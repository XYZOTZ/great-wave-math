module

public import PlaceBounds

@[expose] public section

open Finset Height IsDedekindDomain Module NumberField

namespace GreatWave

abbrev axis (i : Fin 2) : Dual ℚ Plane := LinearMap.proj i

open scoped Classical in
noncomputable def forms (v : AbsoluteValue ℚ ℝ) : Fin 2 → Dual ℚ Plane :=
  if IsNonarchimedean v then LinearMap.proj
  else ![axis 0, axis 0 + axis 1]

theorem forms_independent (v : AbsoluteValue ℚ ℝ) : LinearIndependent ℚ (forms v) := by
  classical
  unfold forms
  split
  · rw [Fintype.linearIndependent_iff]
    intro g h
    rw [Fin.sum_univ_two] at h
    have h₁ := congrArg (fun f : Dual ℚ Plane ↦ f ![0,1]) h
    have h₀ := congrArg (fun f : Dual ℚ Plane ↦ f ![1,0]) h
    simp at h₁ h₀
    exact Fin.forall_fin_two.mpr ⟨h₀,h₁⟩
  rw [Fintype.linearIndependent_iff]
  intro g h
  rw [Fin.sum_univ_two] at h
  have h₁ := congrArg (fun f : Dual ℚ Plane ↦ f ![0,1]) h
  have h₀ := congrArg (fun f : Dual ℚ Plane ↦ f ![1,0]) h
  simp [axis] at h₁
  simp [axis,h₁] at h₀
  exact Fin.forall_fin_two.mpr ⟨h₀,h₁⟩

theorem forms_inf (x y : ℤ) (v : InfinitePlace ℚ) :
    (∏ i, v.val (forms v.val i (point x y))) = |(x : ℝ)| * |((x+y : ℤ) : ℝ)| := by
  have ha : ¬ IsNonarchimedean v.val := by
    intro h
    have h' : v (1+1) ≤ max (v 1) (v 1) := h 1 1
    norm_num [Rat.infinitePlace_apply] at h'
  rw [Fin.prod_univ_two, forms, ite_eq_right ha]
  change v (x : ℚ) * v ((x : ℚ) + (y : ℚ)) = _
  rw [← Int.cast_add, Rat.infinitePlace_apply, Rat.infinitePlace_apply,
    Rat.cast_abs, Rat.cast_abs, Rat.cast_intCast, Rat.cast_intCast]

theorem forms_fin (x z : ℤ) (D : ℕ) (v : FinitePlace ℚ) :
    (∏ i, v.val (forms v.val i (point x (↑D*z)))) ≤ v (x : ℚ) * v (D : ℚ) := by
  have ha : IsNonarchimedean v.val := FinitePlace.add_le v
  rw [Fin.prod_univ_two, forms, ite_eq_left ha]
  change v (x : ℚ) * v (((D : ℤ) * z : ℤ) : ℚ) ≤ _
  rw [Int.cast_mul, Int.cast_natCast, map_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (apply_nonneg v _) (finite_int_le v z)) (apply_nonneg v _)

theorem abs_real (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

/-- 在 b ≤ Lk 的假设下，点的高度不超过 (2^k)^(2CL+1)。 -/
theorem coord_bound {C L k b D : ℕ} {x z : ℤ} (hc : 2 ≤ C) (hk : 0 < k)
    (hb : b ≤ L*k) (hd : D ∣ C^b) (hD : 0 < D) (hxd : x.natAbs ∣ D*D)
    (herr : 2^k * (x + ↑D*z).natAbs ≤ D) :
    ∀ i, |((point x (↑D*z) i : ℚ) : ℝ)| ≤ ((2:ℝ)^k)^(C*L+C*L+1) := by
  have hdq : D ≤ (2^k)^(C*L) := by
    calc
      D ≤ C^b := Nat.le_of_dvd (Nat.pow_pos (by omega)) hd
      _ ≤ (2^C)^(L*k) := Nat.le_trans
        (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2))) b)
        (Nat.pow_le_pow_right (by positivity) hb)
      _ = (2^k)^(C*L) := by rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ac_rfl
  have h2 : 2 ≤ 2^k := Nat.le_self_pow (by omega) _
  have hx : x.natAbs ≤ D*D := Nat.le_of_dvd (by positivity) hxd
  have hy : (↑D*z : ℤ).natAbs ≤ D*D+D*D := by
    have hsmall := (Nat.le_mul_of_pos_left _ (by omega : 0 < 2^k)).trans herr
    have hle := Nat.le_mul_of_pos_right D hD
    omega
  have hb' : D*D+D*D ≤ (2^k)^(C*L+C*L+1) := by
    rw [Nat.pow_succ, Nat.pow_add, ← Nat.mul_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul hdq hdq) h2
  rw [Fin.forall_fin_two]
  change |((x : ℚ) : ℝ)| ≤ _ ∧ |(((↑D*z : ℤ) : ℚ) : ℝ)| ≤ _
  rw [Rat.cast_intCast, Rat.cast_intCast, abs_real, abs_real]
  constructor
  · exact_mod_cast hx.trans ((Nat.le_add_right ..).trans hb')
  · exact_mod_cast hy.trans hb'

theorem height_exponent {H : ℝ} {k s : ℕ} (hH : 0 < H) (hs : 0 < s)
    (h : H ≤ ((2 : ℝ)^k)^s) : ((2 : ℝ)^k)⁻¹ ≤ H ^ (-((s : ℝ)⁻¹)) := by
  calc
    ((2 : ℝ)^k)⁻¹ = (((2 : ℝ)^k)^s) ^ (-((s : ℝ)⁻¹)) := by
      rw [← Real.rpow_natCast_mul (by positivity), mul_neg,
        mul_inv_cancel₀ (by positivity : (s : ℝ) ≠ 0), Real.rpow_neg_one]
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hH h (by simp)

/-- 有限处的乘积消去普通绝对值里多出的 |x| 和分母 D。 -/
theorem product_small {C b k D : ℕ} {x z : ℤ} {S : Finset PrimePlace}
    (hs : ∀ v ∉ S, FinitePlace.mk v (C : ℚ) = 1)
    (hd : D ∣ C^b) (hD : 0 < D) (hx : x ≠ 0) (hxd : x.natAbs ∣ D*D)
    (herr : 2^k * (x + ↑D*z).natAbs ≤ D) :
    (|(x : ℝ)| * |((x + ↑D*z : ℤ) : ℝ)|) *
      (∏ v ∈ S, ∏ i, (FinitePlace.mk v).val
        (forms (FinitePlace.mk v).val i (point x (↑D*z)))) ≤ ((2:ℝ)^k)⁻¹ := by
  have hdI : (D : ℤ) ∣ (C : ℤ)^b := by exact_mod_cast hd
  have hxI : x ∣ (C : ℤ)^(b+b) := by
    rw [pow_add]
    apply dvd_trans _ (mul_dvd_mul hdI hdI)
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul]
    exact hxd
  have hpx := product_factor hs x hx (b+b) hxI
  have hpd := product_factor hs D (by positivity) b hdI
  rw [Int.cast_natCast, abs_of_pos (by positivity : 0 < (D : ℝ)), Int.cast_natCast] at hpd
  have her : (2:ℝ)^k * |((x + ↑D*z : ℤ) : ℝ)| ≤ (D:ℝ) := by
    rw [abs_real]
    exact_mod_cast herr
  refine le_trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun v _ ↦ prod_nonneg fun i _ ↦ apply_nonneg _ _)
      (fun v _ ↦ forms_fin x z D (FinitePlace.mk v))) (by positivity)) ?_
  rw [prod_mul_distrib]
  have hp : 0 ≤ ∏ v ∈ S, FinitePlace.mk v (D : ℚ) := prod_nonneg fun v _ ↦ apply_nonneg _ _
  rw [← one_div]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^k)).mpr
  calc
    _ = (|(x:ℝ)| * ∏ v ∈ S, FinitePlace.mk v (x:ℚ)) *
        (((2:ℝ)^k * |((x + ↑D*z : ℤ) : ℝ)|) * ∏ v ∈ S, FinitePlace.mk v (D:ℚ)) := by ac_rfl
    _ ≤ 1 := by rw [hpx,one_mul]; exact (mul_le_mul_of_nonneg_right her hp).trans_eq hpd

end GreatWave
