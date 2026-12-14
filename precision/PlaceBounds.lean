module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
将分母的素因子限制换成有限处的乘积估计，并量化有限条直线与对角线的间隔。
-/

@[expose] public section

open Finset Height IsDedekindDomain Module NumberField

namespace GreatWave

abbrev PrimePlace := HeightOneSpectrum (𝓞 ℚ)
abbrev Plane := Fin 2 → ℚ

def point (x y : ℤ) : Plane := ![(x : ℚ), (y : ℚ)]

theorem point_ne {x y : ℤ} (h : x ≠ 0) : point x y ≠ 0 := by
  intro e
  have : (x : ℚ) = 0 := congrFun e 0
  exact h (by exact_mod_cast this)

theorem finite_int_le (v : FinitePlace ℚ) (x : ℤ) : v x ≤ 1 := by
  have h : IsNonarchimedean (v ·) := FinitePlace.add_le v
  exact h.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)

theorem one_at_infinity : (default : InfinitePlace ℚ).mult = 1 :=
  Rat.isReal_infinitePlace.mult_eq_one

/-- 一个固定的有限集合对 C 的所有幂以及它们的所有非零整数因子同时有效。 -/
theorem support_base (C : ℕ) (hC : 0 < C) :
    ∃ S : Finset PrimePlace, ∀ v ∉ S, FinitePlace.mk v (C : ℚ) = 1 := by
  classical
  have hs : (Function.mulSupport (fun v : FinitePlace ℚ ↦ v (C : ℚ))).Finite :=
    FinitePlace.hasFiniteMulSupport (by positivity)
  refine ⟨hs.toFinset.image FinitePlace.maximalIdeal, fun v hv ↦ ?_⟩
  by_contra hn
  exact hv (mem_image.mpr ⟨FinitePlace.mk v, hs.mem_toFinset.mpr hn,
    FinitePlace.maximalIdeal_mk _⟩)

theorem product_factor {C : ℕ} {S : Finset PrimePlace}
    (hs : ∀ v ∉ S, FinitePlace.mk v (C : ℚ) = 1)
    (z : ℤ) (hz : z ≠ 0) (e : ℕ) (hdiv : z ∣ (C : ℤ)^e) :
    |(z : ℝ)| * ∏ v ∈ S, FinitePlace.mk v (z : ℚ) = 1 := by
  classical
  have h := NumberField.prod_abs_eq_one (show (z : ℚ) ≠ 0 by exact_mod_cast hz)
  rw [Fintype.prod_unique, one_at_infinity, pow_one, Rat.infinitePlace_apply,
    Rat.cast_abs, Rat.cast_intCast, ← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm] at h
  have he : (∏ᶠ v : PrimePlace, FinitePlace.mk v (z : ℚ)) =
      ∏ v ∈ S, FinitePlace.mk v (z : ℚ) := by
    refine finprod_eq_finsetProd_of_mulSupport_subset _ fun v hv ↦ ?_
    by_contra hnot
    apply hv
    obtain ⟨t, ht⟩ := hdiv
    have heq : (C : ℚ)^e = (z : ℚ) * t := by exact_mod_cast ht
    have hm : 1 = FinitePlace.mk v (z : ℚ) * FinitePlace.mk v (t : ℚ) := by
      rw [← map_mul, ← heq, map_pow, hs v hnot, one_pow]
    exact le_antisymm (finite_int_le _ _)
      (hm.trans_le (mul_le_of_le_one_right (apply_nonneg _ _) (finite_int_le _ _)))
  rw [← he]
  exact h

private theorem determinant {W : Submodule ℚ Plane} (hw : W ≠ ⊤) (x y u v : ℤ)
    (h : point x y ∈ W) (g : point u v ∈ W) : x*v = y*u := by
  by_contra hne
  have hn : (x : ℚ)*v - y*u ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  apply hw
  apply Submodule.eq_top_iff'.mpr
  intro z
  let a := (z 0 * v - z 1 * u) / ((x : ℚ)*v - y*u)
  let b := (z 1 * x - z 0 * y) / ((x : ℚ)*v - y*u)
  have hz : z = a • point x y + b • point u v := by
    apply funext
    rw [Fin.forall_fin_two]
    constructor
    · change z 0 = a * x + b * u
      unfold a b
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      exact (eq_div_iff hn).mpr (by ring)
    · change z 1 = a * y + b * v
      unfold a b
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      exact (eq_div_iff hn).mpr (by ring)
  rw [hz]
  exact W.add_mem (W.smul_mem _ h) (W.smul_mem _ g)

/-- 每条真子空间给出一个固定常数。对有限个常数取最大值。 -/
theorem line_gap (T : Finset (Submodule ℚ Plane)) (ht : ∀ W ∈ T, W ≠ ⊤) :
    ∃ R : ℕ, ∀ W ∈ T, ∀ x y : ℤ, point x y ∈ W → x+y ≠ 0 →
      x.natAbs ≤ R * (x+y).natAbs := by
  classical
  have each (W : Submodule ℚ Plane) (hw : W ≠ ⊤) :
      ∃ R : ℕ, ∀ x y : ℤ, point x y ∈ W → x+y ≠ 0 → x.natAbs ≤ R * (x+y).natAbs := by
    by_cases h : ∃ a b, point a b ∈ W ∧ a+b ≠ 0
    · obtain ⟨a,b,ha,hb⟩ := h
      refine ⟨a.natAbs, fun x y hxy _ ↦ ?_⟩
      have e : x*(a+b) = a*(x+y) := by
        rw [mul_add, mul_add, determinant hw _ _ _ _ hxy ha, mul_comm x a, mul_comm y a]
      have he := congrArg Int.natAbs e
      rw [Int.natAbs_mul, Int.natAbs_mul] at he
      exact (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hb)).trans_eq he
    · exact ⟨0, fun x y hxy hn ↦ (h ⟨x,y,hxy,hn⟩).elim⟩
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert W T _ ih =>
    obtain ⟨R,hR⟩ := each W (ht W (mem_insert_self ..))
    obtain ⟨U,hU⟩ := ih (fun w hw ↦ ht w (mem_insert_of_mem hw))
    refine ⟨max R U, fun w hw x y hxy hn ↦ ?_⟩
    rcases mem_insert.mp hw with rfl|hm
    · exact (hR x y hxy hn).trans (Nat.mul_le_mul_right _ (le_max_left ..))
    · exact (hU w hm x y hxy hn).trans (Nat.mul_le_mul_right _ (le_max_right ..))

end GreatWave
