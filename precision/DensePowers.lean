module

public import ShortSteps
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Rat.Floor

/-!
用抽屉原理在任意正有理区间内找到 p^a/q^b，且两个指数可同时任意大。
-/

@[expose] public section
namespace GreatWave.ShortSteps

variable {p q a b N : ℕ} {L H : ℚ}

private theorem rising (hp : 1 < p) (hq : 1 < q) (hl : 0 < L)
    (hs : 1 < (p:ℚ)^a/q^b) (he : L*((p:ℚ)^a/q^b) < H) (N : ℕ) :
    ∃ i j : ℕ, N ≤ i ∧ N ≤ j ∧ L < (p:ℚ)^i/q^j ∧ (p:ℚ)^i/q^j < H := by
  have hp' : 1 < (p:ℚ) := by exact_mod_cast hp
  have hq' : 1 < (q:ℚ) := by exact_mod_cast hq
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt ((p:ℚ)^N/L) hq'
  let z := (p:ℚ)^N/q^(N+t)
  let s := (p:ℚ)^a/q^b
  have hz : 0 < z := by unfold z; positivity
  have hs' : 1 < s := hs
  have hz' : z ≤ L := by
    apply (div_le_iff₀ (by positivity : 0 < (q:ℚ)^(N+t))).mpr
    have ht' := (div_lt_iff₀ hl).mp ht
    have hu : (q:ℚ)^t ≤ (q:ℚ)^(N+t) := pow_le_pow_right₀ hq'.le (by omega)
    rw [mul_comm L]
    exact ht'.le.trans (mul_le_mul_of_nonneg_right hu hl.le)
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near ((one_le_div hz).mpr hz') hs'
  let n := m+1
  have hn : L < z*s^n := by rw [mul_comm]; exact (div_lt_iff₀ hz).mp hm'
  have hhi : z*s^n < H := by
    have hlow : z*s^m ≤ L := by rw [mul_comm]; exact (le_div_iff₀ hz).mp hm
    rw [show n = m+1 by rfl,pow_succ,← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hlow (by linarith : 0 ≤ s)) he
  refine ⟨N+a*n,N+t+b*n,by omega,by omega,?_⟩
  rw [pow_add,pow_add _ (N+t),pow_mul,pow_mul (q:ℚ) b,mul_div_mul_comm,← div_pow]
  exact ⟨hn,hhi⟩

private theorem same_cell (z : ℕ → ℚ) (hz : ∀ n, 1 ≤ z n ∧ z n < q)
    (hl : 0 < L) (h : L < H) : ∃ i j : ℕ, i < j ∧ L*z i < H*z j ∧ L*z j < H*z i := by
  obtain ⟨c,hc⟩ := exists_nat_gt (L/(H-L))
  have hc1 : L < (c:ℚ)*(H-L) := (div_lt_iff₀ (by linarith : 0 < H-L)).mp hc
  have hc2 : 0 < (c:ℚ) := (div_pos hl (by linarith : 0 < H-L)).trans hc
  have hp (n : ℕ) : 0 ≤ (c:ℚ)*z n := mul_nonneg hc2.le (by linarith [(hz n).1])
  let f : ℕ → Fin (c*q) := fun n =>
    ⟨⌊(c:ℚ)*z n⌋₊,(Nat.floor_lt (hp n)).mpr (by
      rw [Nat.cast_mul]; exact mul_lt_mul_of_pos_left (hz n).2 hc2)⟩
  have cmp (i j : ℕ) (e : f i = f j) : L*z i < H*z j := by
    have he : ⌊(c:ℚ)*z i⌋₊ = ⌊(c:ℚ)*z j⌋₊ := congrArg Fin.val e
    have hi := Nat.lt_floor_add_one ((c:ℚ)*z i)
    rw [he] at hi
    have hd : (c:ℚ)*z i < c*z j + 1 := by linarith [Nat.floor_le (hp j)]
    have hq := mul_lt_mul_of_pos_left hd hl
    have ht : L < c*(H-L)*z j := hc1.trans_le
      (le_mul_of_one_le_right (by linarith) (hz j).1)
    apply lt_of_mul_lt_mul_left _ hc2.le
    linarith
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨i,j,h,cmp _ _ he,cmp _ _ he.symm⟩
  · exact ⟨j,i,h,cmp _ _ he.symm,cmp _ _ he⟩

/-- 任给正区间和指数下界。只要两个底数大于 1 且互素，就能在其中找到幂的比值。 -/
theorem dense_powers (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q)
    (hl : 0 < L) (h : L < H) (N : ℕ) :
    ∃ i j : ℕ, N ≤ i ∧ N ≤ j ∧ L < (p:ℚ)^i/q^j ∧ (p:ℚ)^i/q^j < H := by
  let t := fun n : ℕ => Nat.log q (p^n)
  let z := fun n : ℕ => (p:ℚ)^n/q^(t n)
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hz (n : ℕ) : 1 ≤ z n ∧ z n < q := by
    unfold z
    rw [one_le_div (by positivity),div_lt_iff₀ (by positivity),← pow_succ']
    exact ⟨by exact_mod_cast (Nat.pow_log_le_self q (show p^n ≠ 0 by positivity)),
      by exact_mod_cast (Nat.lt_pow_succ_log_self hq (p^n))⟩
  obtain ⟨i,j,hij,hij',hji⟩ := same_cell z hz hl h
  have ht : t i ≤ t j := Nat.log_mono_right (Nat.pow_le_pow_right hp0 hij.le)
  let a := j-i
  let b := t j-t i
  have he : z j = z i * ((p:ℚ)^a/q^b) := by
    unfold z a b
    rw [← mul_div_mul_comm,← pow_add,← pow_add,Nat.add_sub_of_le hij.le,Nat.add_sub_of_le ht]
  have hn : (p:ℚ)^a/q^b ≠ 1 := by
    intro eq
    have hh : p^a = q^b := by exact_mod_cast (div_eq_one_iff_eq (by positivity)).mp eq
    have hn1 := (hc.pow a b).eq_one_of_dvd (dvd_of_eq hh)
    exact (one_lt_pow₀ hp (show a ≠ 0 by unfold a; omega)).ne hn1.symm
  have hz0 : 0 < z i := by linarith [(hz i).1]
  have ht0 := hl.trans h
  rw [he] at hij' hji
  rcases lt_or_gt_of_ne hn with hs|hs
  · have hs' : 1 < (q:ℚ)^b/p^a := by
      rw [one_lt_div (by positivity)]
      exact (div_lt_one (by positivity)).mp hs
    have he' : H⁻¹*((q:ℚ)^b/p^a) < L⁻¹ := by
      have hh := lt_of_mul_lt_mul_right
        (show L*z i < H*((p:ℚ)^a/q^b)*z i by simpa only [mul_assoc,mul_comm (z i)] using hij')
        hz0.le
      rw [← mul_div_assoc] at hh
      rw [lt_div_iff₀ (by positivity)] at hh
      field_simp
      linarith
    obtain ⟨u,v,hu,hv,h1,h2⟩ := rising hq hp (inv_pos.mpr ht0) hs' he' N
    have hpos' : 0 < (p:ℚ)^v/q^u := by positivity
    have i1 := (inv_lt_inv₀ hpos' hl).mp (by rw [inv_div]; exact h2)
    have i2 := (inv_lt_inv₀ ht0 hpos').mp (by rw [inv_div]; exact h1)
    exact ⟨v,u,hv,hu,i1,i2⟩
  · have e : L*((p:ℚ)^a/q^b) < H := by
      apply lt_of_mul_lt_mul_left _ hz0.le
      linarith
    exact rising hp hq hl hs e N

#print axioms dense_powers

end GreatWave.ShortSteps
