module

public import SmallDenominators
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring

/-!
两个大于 1 的比值分别为 A/B、C/D。精度为 1/Q，两个约分分母都至多为 4Q。
先排除不同的分母素因子，再把三个误差条件化为一道乘法阶问题。
-/

@[expose] public section

namespace GreatWave.NearMinimum

/-- 与某个 7 的倍数相差至多 1/Q。分子整除 6 的幂，所以余差必非零。 -/
def Near (Q A B : ℕ) : Prop :=
  ∃ r : ℤ, (A : ℤ) ≡ r [ZMOD 7 * (B : ℤ)] ∧ 0 < r.natAbs ∧ Q * r.natAbs ≤ B

structure Ratio (Q b A B : ℕ) : Prop where
  reduced : A.Coprime B
  num : A ∣ 6^b
  den : B ∣ 6^b
  large : Q*B ≤ A
  small : B ≤ 4*Q
  close : Near Q A B

/-- 最后两条整除条件分别检查乘积的倒数与乘积的分母。 -/
structure Works (Q b A B C D : ℕ) : Prop where
  first : Ratio Q b A B
  second : Ratio Q b C D
  prod : Near Q (A*C) (B*D)
  invDen : A*C ∣ 6^b * (B*D)
  prodDen : B*D ∣ 6^b * (A*C)

variable {Q b A B C D p q a c u v : ℕ}

theorem Near.lower (h : Near Q A B) : Q ≤ B := by
  obtain ⟨r,_,hp,hr⟩ := h
  exact (Nat.le_mul_of_pos_right _ hp).trans hr

theorem Near.not_dvd (h : Near Q A B) (hQ : 4 ≤ Q) : ¬ B ∣ A := by
  intro hba
  obtain ⟨r,hr,hp,hb⟩ := h
  have hd := hr.of_dvd (dvd_mul_left (B : ℤ) 7)
  have hv : (B : ℤ) ∣ r := hd.dvd_iff.mp (by exact_mod_cast hba)
  have he : B ∣ r.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hv
  have := Nat.le_of_dvd hp he
  have := Nat.mul_le_mul_right r.natAbs hQ
  omega

theorem Works.swap (h : Works Q b A B C D) : Works Q b C D A B := by
  refine ⟨h.second,h.first,?_,?_,?_⟩
  · simpa only [Nat.mul_comm C A, Nat.mul_comm D B] using h.prod
  · simpa only [Nat.mul_comm C A, Nat.mul_comm D B] using h.invDen
  · simpa only [Nat.mul_comm C A, Nat.mul_comm D B] using h.prodDen

private theorem single_power (h : A ∣ 6^b) (h6 : 6 = p*q) (hp : p.Prime)
    (hc : A.Coprime q) : ∃ a : ℕ, A = p^a := by
  rw [h6,mul_pow] at h
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow hp).mp ((hc.pow_right b).dvd_of_dvd_mul_right h)
  exact ⟨a,ha⟩

private theorem pos_factor (h : A = p^a) (ha : 1 < A) : p ∣ A := by
  have : a ≠ 0 := by rintro rfl; simp_all
  rw [h]
  exact dvd_pow_self _ this

/-- 大于 1 且互素的两个 6 的幂的因子，分别是两种素数的幂。 -/
theorem reduced_powers (hc : A.Coprime B) (hna : A ∣ 6^b) (hnb : B ∣ 6^b)
    (hA : 1 < A) (hB : 1 < B) :
    (∃ a u : ℕ, A = 3^a ∧ B = 2^u) ∨ (∃ a u : ℕ, A = 2^a ∧ B = 3^u) := by
  by_cases he : 2 ∣ B
  · have h2 := Nat.Coprime.coprime_dvd_right he hc
    obtain ⟨a,ha⟩ := single_power hna (by decide : 6 = 3*2) (by decide) h2
    have h3 := Nat.Coprime.coprime_dvd_right (pos_factor ha (by omega)) hc.symm
    obtain ⟨u,hu⟩ := single_power hnb (by decide : 6 = 2*3) (by decide) h3
    exact Or.inl ⟨a,u,ha,hu⟩
  · have h2 := (Nat.prime_two.coprime_iff_not_dvd.mpr he).symm
    obtain ⟨u,hu⟩ := single_power hnb (by decide : 6 = 3*2) (by decide) h2
    have h3 := Nat.Coprime.coprime_dvd_right (pos_factor hu (by omega)) hc
    obtain ⟨a,ha⟩ := single_power hna (by decide : 6 = 2*3) (by decide) h3
    exact Or.inr ⟨a,u,ha,hu⟩

/-- 分子和分母都是大于 1 的数，且是两个不同素数的幂。 -/
theorem Ratio.powers (h : Ratio Q b A B) (hQ : 4 ≤ Q) :
    (∃ a u : ℕ, A = 3^a ∧ B = 2^u) ∨ (∃ a u : ℕ, A = 2^a ∧ B = 3^u) := by
  have hB := h.close.lower
  have hA := (Nat.le_mul_of_pos_right Q (by omega : 0 < B)).trans h.large
  exact reduced_powers h.reduced h.num h.den (by omega) (by omega)

private theorem cross_dvd (hp : 1 < p) (h : Ratio Q b (p^a) B)
    (hd : D ≤ 4*Q) (e : D = p^v) (hQ : 4 ≤ Q) : D ∣ p^a := by
  have h1 := h.close.lower
  have h2 := Nat.mul_le_mul_right Q (show 4 ≤ B by omega)
  rw [Nat.mul_comm B Q] at h2
  have he := hd.trans (h2.trans h.large)
  rw [e] at he ⊢
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp).mp he)

theorem no_mixed (hp : 1 < p) (hq : 1 < q) (hQ : 4 ≤ Q)
    (h : Works Q b (p^a) (q^u) (q^c) (p^v)) : False := by
  have h1 := cross_dvd hp h.first h.second.small rfl hQ
  have h2 := cross_dvd hq h.second h.first.small rfl hQ
  exact h.prod.not_dvd hQ (by rw [Nat.mul_comm (q^u)]; exact Nat.mul_dvd_mul h1 h2)

/-- 三个有符号余差的乘法关系是精确等式。 -/
private theorem equal_product (h : Works Q b A B C D) (hQ : 4 ≤ Q) (hd : B ∣ D)
    {r s t : ℤ} (hr : (A : ℤ) ≡ r [ZMOD 7 * (B : ℤ)])
    (hs : (C : ℤ) ≡ s [ZMOD 7 * (D : ℤ)])
    (ht : ((A*C : ℕ) : ℤ) ≡ t [ZMOD 7 * ((B*D : ℕ) : ℤ)])
    (h1 : Q*r.natAbs ≤ B) (h2 : Q*s.natAbs ≤ D) (h3 : Q*t.natAbs ≤ B*D) :
    r*s = t := by
  have hB := h.first.close.lower
  have hD := h.second.small
  have hs' := hs.of_dvd (mul_dvd_mul_left (7 : ℤ) (by exact_mod_cast hd : (B : ℤ) ∣ D))
  have hm := hr.mul hs'
  push_cast at ht
  have hdiff := ((ht.of_dvd (mul_dvd_mul_left 7 (dvd_mul_right (B : ℤ) D))).symm.trans hm).dvd
  have h4 := Nat.le_of_mul_le_mul_left
    (show Q*s.natAbs ≤ Q*4 from h2.trans (by rw [Nat.mul_comm Q]; exact hD))
    (by omega : 0 < Q)
  have hrs : (r*s).natAbs ≤ B := by
    rw [Int.natAbs_mul, Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ (show s.natAbs ≤ Q by omega)).trans h1
  have ht' : t.natAbs ≤ 4*B := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < Q)
    exact h3.trans ((Nat.mul_le_mul_left B hD).trans (by apply le_of_eq; ac_rfl))
  have hbound : (r*s-t).natAbs < ((7:ℤ)*B).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    change (r*s-t).natAbs < 7*B
    omega
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiff hbound)

theorem product_exact (h : Works Q b A B C D) (hQ : 4 ≤ Q) (hd : B ∣ D ∨ D ∣ B)
    {r s : ℤ} (hr : (A : ℤ) ≡ r [ZMOD 7 * (B : ℤ)])
    (hs : (C : ℤ) ≡ s [ZMOD 7 * (D : ℤ)])
    (h1 : Q*r.natAbs ≤ B) (h2 : Q*s.natAbs ≤ D) :
    ((A*C : ℕ) : ℤ) ≡ r*s [ZMOD 7 * ((B*D : ℕ) : ℤ)] := by
  obtain ⟨t,ht,_,h3⟩ := h.prod
  rcases hd with hd|hd
  · rwa [equal_product h hQ hd hr hs ht h1 h2 h3]
  · rw [mul_comm r s, Nat.mul_comm A C, Nat.mul_comm B D] at *
    rwa [equal_product h.swap hQ hd hs hr ht h2 h1 h3]

abbrev Factors (p q : ℕ) : Prop := (p = 3 ∧ q = 2) ∨ (p = 2 ∧ q = 3)

private theorem small_residue {r : ℤ} (hpq : Factors p q) (hQ : 4 ≤ Q)
    (h : Ratio Q b (p^a) (q^u)) (hr : ((p^a : ℕ) : ℤ) ≡ r [ZMOD 7 * ((q^u : ℕ) : ℤ)])
    (ht : Q*r.natAbs ≤ q^u) : ∃ e : ℕ, r.natAbs = p^e := by
  have hB := h.close.lower
  have hu : u ≠ 0 := by rintro rfl; simp at hB; omega
  have h1 : q ∣ q^u := dvd_pow_self _ hu
  have h2 : ¬q ∣ p^a := by
    rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact fun hh ↦ (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hh)
    · exact fun hh ↦ (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hh)
  have h3 : ¬q ∣ r.natAbs := by
    intro hd
    have hd' : (q : ℤ) ∣ r := Int.natAbs_dvd_natAbs.mp (by simpa)
    have hq : (q : ℤ) ∣ 7 * ((q^u : ℕ) : ℤ) :=
      dvd_mul_of_dvd_right (by exact_mod_cast h1) _
    exact h2 (Int.natCast_dvd_natCast.mp ((hr.of_dvd hq).dvd_iff.mpr hd'))
  have h4 : r.natAbs ≤ 4 := Nat.le_of_mul_le_mul_left
    (ht.trans (by rw [Nat.mul_comm Q]; exact h.small)) (by omega)
  rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases (show r.natAbs = 1 ∨ r.natAbs = 3 by omega) with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  · rcases (show r.natAbs = 1 ∨ r.natAbs = 2 ∨ r.natAbs = 4 by omega) with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

private theorem exclude_negative {j m N e n : ℕ}
    (hperiod : (p : ℤ)^(j+1) ≡ 1 [ZMOD (m : ℤ)])
    (hno : ∀ i : ℕ, ¬ (p : ℤ)^i ≡ -1 [ZMOD (m : ℤ)])
    (hd : m ∣ N) (he : (p : ℤ)^n ≡ -(p : ℤ)^e [ZMOD (N : ℤ)]) : False := by
  have h := (he.of_dvd (Int.natCast_dvd_natCast.mpr hd)).mul_right ((p : ℤ)^(j*e))
  rw [← pow_add, neg_mul, ← pow_add, show e + j*e = (j+1)*e by ring, pow_mul] at h
  have hp := (hperiod.pow e).neg
  rw [one_pow] at hp
  exact hno _ (h.trans hp)

private theorem no_minus_seven (n : ℕ) : ¬ (2:ℤ)^n ≡ -1 [ZMOD 7] := by
  have h : (2:ℤ)^n % 7 = 1 ∨ (2:ℤ)^n % 7 = 2 ∨ (2:ℤ)^n % 7 = 4 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ, Int.mul_emod]
      rcases ih with h|h|h <;> rw [h] <;> decide
  intro hm
  have hh := hm.eq
  omega

private theorem positive_residue {t : ℤ} {e m n : ℕ} (hpq : Factors p q) (hm : 3 ≤ m)
    (he : t.natAbs = p^e) (h : ((p^n : ℕ) : ℤ) ≡ t [ZMOD ((7*q^m : ℕ) : ℤ)]) :
    p^n ≡ p^e [MOD 7*q^m] := by
  rcases Int.natAbs_eq_iff.mp he with hpos|hneg
  · rw [hpos] at h
    exact_mod_cast h
  rw [hneg, Nat.cast_pow, Nat.cast_pow] at h
  exfalso
  rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact exclude_negative (j := 1) (m := 8) (by decide) SmallDenominators.no_minus
      (dvd_mul_of_dvd_right (show 2^3 ∣ 2^m from pow_dvd_pow _ hm) _) h
  · exact exclude_negative (j := 2) (m := 7) (by decide) no_minus_seven (dvd_mul_right _ _) h

/-- 在相同的分母素因子下，某个不超过 b 的正指数给出余数 1。 -/
theorem order_bound (hpq : Factors p q) (hQ : 4 ≤ Q)
    (h : Works Q b (p^a) (q^u) (p^c) (q^v)) :
    ∃ n : ℕ, 0 < n ∧ n ≤ b ∧ p^n ≡ 1 [MOD 7*q^(u+v)] := by
  have hp : 1 < p := by rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hq : 1 < q ∧ q < 4 := by rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hpq' : p.Coprime q := by rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have h7 : Nat.Coprime 7 p := by rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have h6 : 6 = p*q := by rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hu := h.first.close.lower
  have hv := h.second.close.lower
  have hu' : 1 < u := by
    by_contra! hh
    have := Nat.pow_le_pow_right (show 0 < q by omega) hh
    rw [pow_one] at this
    omega
  have hv' : 0 < v := by
    by_contra! hh
    have := Nat.pow_le_pow_right (show 0 < q by omega) hh
    rw [pow_zero] at this
    omega
  have hab : a+c ≤ b := by
    have hinv := h.invDen
    rw [← pow_add, ← pow_add] at hinv
    have hd := ((hpq'.pow_left (a+c)).pow_right (u+v)).dvd_of_dvd_mul_right hinv
    rw [h6,mul_pow] at hd
    have hd' := ((hpq'.pow_left (a+c)).pow_right b).dvd_of_dvd_mul_right hd
    exact (Nat.pow_le_pow_iff_right hp).mp (Nat.le_of_dvd (by positivity) hd')
  obtain ⟨r,hr,_,h1⟩ := h.first.close
  obtain ⟨s,hs,_,h2⟩ := h.second.close
  obtain ⟨i,hi⟩ := small_residue hpq hQ h.first hr h1
  obtain ⟨j,hj⟩ := small_residue hpq hQ h.second hs h2
  have ht := product_exact h hQ ((Nat.le_total u v).imp (pow_dvd_pow _) (pow_dvd_pow _)) hr hs h1 h2
  rw [← pow_add, ← pow_add] at ht
  have he : (r*s).natAbs = p^(i+j) := by rw [Int.natAbs_mul,hi,hj,pow_add]
  have hc := positive_residue (n := a+c) (m := u+v) hpq (by omega) he (by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact ht)
  have hlt : i+j < a+c := by
    have hs4 : s.natAbs ≤ 4 := Nat.le_of_mul_le_mul_left
      (h2.trans (by rw [Nat.mul_comm Q]; exact h.second.small)) (by omega)
    have hle : p^(i+j) ≤ q^u := by
      rw [← he,Int.natAbs_mul, Nat.mul_comm]
      exact (Nat.mul_le_mul_right _ (show s.natAbs ≤ Q by omega)).trans h1
    have ha := (Nat.mul_le_mul_right (q^u) hQ).trans h.first.large
    by_contra! hh
    have hh' := Nat.pow_le_pow_right (show 0 < p by omega) (show a ≤ i+j by omega)
    omega
  refine ⟨a+c-(i+j),by omega,by omega,?_⟩
  have hcop := (h7.mul_left (hpq'.symm.pow_left (u+v))).pow_right (i+j)
  apply Nat.ModEq.cancel_left_of_coprime hcop
  rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one]
  exact hc

end GreatWave.NearMinimum
