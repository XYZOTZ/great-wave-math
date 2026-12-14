module

public import RatioBounds

/-!
精度 2^(-k)，允许两个较大比值的分母至多为 4·2^k。
分别处理分母为 2 的幂和 3 的幂的情形，并给出达到最小值的两组构造。
-/

@[expose] public section

namespace GreatWave.NearMinimum

private theorem four_order (n m : ℕ) (hn : 0 < n) :
    4^n ≡ 1 [MOD 3^m] ↔ 3^(m-1) ∣ n := by
  have h1 : 1 < 4^n := Nat.one_lt_pow hn.ne' (by decide)
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ht := Nat.multiplicity_pow_sub_pow (by decide : Odd 3)
    (by decide : 1 < 4) (by decide) (by decide) hn.ne'
  have h3 : multiplicity 3 (4-1 : ℕ) = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  rw [one_pow,h3] at ht
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' h1.le, Nat.pow_dvd_iff_le_multiplicity (by decide)
    (show 4^n - 1 ≠ 0 by omega), Nat.pow_dvd_iff_le_multiplicity (by decide) hn.ne']
  omega

/-- 2 在模 7·3^m 下的乘法阶。 -/
theorem order_three (m n : ℕ) (hm : 2 ≤ m) (hn : 0 < n) :
    2^n ≡ 1 [MOD 7*3^m] ↔ 2*3^(m-1) ∣ n := by
  rw [← Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 7 3).pow_right m)]
  constructor
  · rintro ⟨_,h⟩
    have h3 := h.of_dvd (show 3^1 ∣ 3^m from pow_dvd_pow _ (by omega))
    have he : 2 ∣ n := by
      have hres : 2^n ≡ 2^(n%2) [MOD 3] := by
        calc
          2^n = 2^(n%2) * (2^2)^(n/2) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
          _ ≡ 2^(n%2) * 1^(n/2) [MOD 3] :=
            ((by decide : 2^2 ≡ 1 [MOD 3]).pow (n/2)).mul_left _
          _ = _ := by simp
      have hh : ∀ i : Fin 2, 2^i.val ≡ 1 [MOD 3] → i.val = 0 := by decide
      exact Nat.dvd_of_mod_eq_zero (hh ⟨n%2,Nat.mod_lt _ (by decide)⟩ (hres.symm.trans h3))
    obtain ⟨t,rfl⟩ := he
    rw [pow_mul] at h
    exact Nat.mul_dvd_mul_left _ ((four_order t m (by omega)).mp h)
  · intro hd
    have h3 : 3 ∣ n := dvd_trans (dvd_mul_of_dvd_right
      (dvd_pow_self 3 (show m-1 ≠ 0 by omega)) 2) hd
    constructor
    · obtain ⟨i,rfl⟩ := h3
      rw [pow_mul]
      simpa using (show 2^3 ≡ 1 [MOD 7] by decide).pow i
    · obtain ⟨t,rfl⟩ := hd
      rw [Nat.mul_assoc] at hn
      rw [Nat.mul_assoc, pow_mul]
      exact (four_order (3^(m-1)*t) m (by omega)).mpr (dvd_mul_right _ _)

def thirdExp (k : ℕ) := Nat.clog 3 (2^k)

def thirdCost (d : ℕ) := 2 * 3^(d+d-1)

def best (k : ℕ) := min (SmallDenominators.threshold k) (thirdCost (thirdExp k))

private theorem third_size (k : ℕ) (hk : 2 ≤ k) :
    2 ≤ thirdExp k ∧ 2^k ≤ 3^(thirdExp k) ∧ 3^(thirdExp k) ≤ 4*2^k := by
  have h4 : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hl : 2^k ≤ 3^(thirdExp k) := Nat.le_pow_clog (by decide) _
  have hg : 2 ≤ thirdExp k := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show thirdExp k ≤ 1 by omega)
    rw [pow_one] at this
    omega
  refine ⟨hg,hl,?_⟩
  have hm : 3^(thirdExp k).pred < 2^k := Nat.pow_pred_clog_lt_self 3 (by omega)
  rw [← Nat.succ_pred_eq_of_pos (show 0 < thirdExp k by omega), pow_succ]
  omega

/-- 每一对可行分数至少满足一条下界。第二条还要求两个分母都达到不小于 2^k 的最小的 3 的幂。 -/
theorem lower (k b A B C D : ℕ) (hk : 2 ≤ k) (h : Works (2^k) b A B C D) :
    SmallDenominators.threshold k ≤ b ∨
    (3^(thirdExp k) ≤ B ∧ 3^(thirdExp k) ≤ D ∧ thirdCost (thirdExp k) ≤ b) := by
  have h4 : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hB := h.first.close.lower
  have hD := h.second.close.lower
  rcases h.first.powers h4 with ⟨a,u,rfl,rfl⟩|⟨a,u,rfl,rfl⟩ <;>
    rcases h.second.powers h4 with ⟨c,v,rfl,rfl⟩|⟨c,v,rfl,rfl⟩
  · obtain ⟨n,hn,hb,hr⟩ := order_bound (by decide) h4 h
    have hu := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hB
    have hv := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hD
    have he := hr.of_dvd (Nat.mul_dvd_mul_left 7
      (show 2^(k+k) ∣ 2^(u+v) from pow_dvd_pow _ (by omega)))
    have hd := (SmallDenominators.order _ n (by omega) hn).mp he
    exact Or.inl ((Nat.le_of_dvd hn hd).trans hb)
  · exact (no_mixed (by decide) (by decide) h4 h).elim
  · exact (no_mixed (by decide) (by decide) h4 h).elim
  · obtain ⟨n,hn,hb,hr⟩ := order_bound (by decide) h4 h
    have hu : thirdExp k ≤ u := Nat.clog_le_of_le_pow hB
    have hv : thirdExp k ≤ v := Nat.clog_le_of_le_pow hD
    have hd := (third_size k hk).1
    have he := hr.of_dvd (Nat.mul_dvd_mul_left 7
      (show 3^(thirdExp k+thirdExp k) ∣ 3^(u+v) from pow_dvd_pow _ (by omega)))
    have ht := (order_three _ n (by omega) hn).mp he
    exact Or.inr ⟨Nat.pow_le_pow_right (by decide) hu,Nat.pow_le_pow_right (by decide) hv,
      (Nat.le_of_dvd hn ht).trans hb⟩

private theorem unit_error {Q A B : ℕ} (hQ : Q ≤ B) (h : A ≡ 1 [MOD 7*B]) :
    Near Q A B := by
  exact ⟨1,by exact_mod_cast h,by decide,by simpa using hQ⟩

private theorem realize {p q Q a c u : ℕ} (hpq : Factors p q)
    (hq : Q ≤ q^u) (hu : q^u ≤ 4*Q) (hb : u+u ≤ a+c)
    (ha : Q*q^u ≤ p^a) (hc : Q*q^u ≤ p^c)
    (ra : p^a ≡ 1 [MOD 7*q^u]) (rc : p^c ≡ 1 [MOD 7*q^u])
    (rt : p^(a+c) ≡ 1 [MOD 7*q^(u+u)]) :
    Works Q (a+c) (p^a) (q^u) (p^c) (q^u) := by
  have h6 : 6 = p*q := by rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have he : p.Coprime q := by rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hp : p^(a+c) ∣ 6^(a+c) := by rw [h6,mul_pow]; exact dvd_mul_right _ _
  have hd : q^(u+u) ∣ 6^(a+c) := by
    rw [h6,mul_pow]
    exact dvd_mul_of_dvd_right (pow_dvd_pow q hb) _
  have hdu := dvd_trans (pow_dvd_pow q (Nat.le_add_right u u)) hd
  have h1 : p^a ∣ 6^(a+c) := dvd_trans (pow_dvd_pow _ (by omega)) hp
  have h2 : p^c ∣ 6^(a+c) := dvd_trans (pow_dvd_pow _ (by omega)) hp
  refine ⟨⟨(he.pow_left _).pow_right _,h1,hdu,ha,hu,unit_error hq ra⟩,
    ⟨(he.pow_left _).pow_right _,h2,hdu,hc,hu,unit_error hq rc⟩,?_,?_,?_⟩
  · rw [← pow_add,← pow_add]
    exact unit_error (hq.trans (Nat.pow_le_pow_right
      (show 0 < q by rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) (by omega))) rt
  · rw [← pow_add]
    exact dvd_mul_of_dvd_left hp _
  · rw [← pow_add]
    exact dvd_mul_of_dvd_left hd _

def Can (k S T b : ℕ) : Prop :=
  ∃ A B C D : ℕ, Works (2^k) b A B C D ∧ B ≤ S ∧ D ≤ T

def price (k S T : ℕ) :=
  if 3^(thirdExp k) ≤ min S T then best k else SmallDenominators.threshold k

theorem binary (k : ℕ) (hk : 2 ≤ k) :
    ∃ A C : ℕ, Works (2^k) (SmallDenominators.threshold k) A (2^k) C (2^k) := by
  let a := SmallDenominators.half k
  have he : a+a = SmallDenominators.threshold k :=
    (show 3*2^(k+k-3)+3*2^(k+k-3) = 3*2^(k+k-2) by
      rw [show k+k-2 = k+k-3+1 by omega,pow_succ]; omega)
  have h1 := (SmallDenominators.sharp k hk).1.1
  have ha : 2^k*2^k ≤ 3^a := by rw [← pow_add]; exact h1
  have hb : k+k ≤ a := by
    have ht : k+k-3 < 2^(k+k-3) := Nat.lt_two_pow_self
    unfold a SmallDenominators.half
    omega
  have hr : 3^a ≡ 1 [MOD 7*2^k] := by
    have h := (SmallDenominators.order (k+k-1) a (by omega) (by omega)).mpr
      (show 3*2^(k+k-1-2) ∣ a by rw [show k+k-1-2 = k+k-3 by omega]; exact dvd_refl _)
    exact h.of_dvd (Nat.mul_dvd_mul_left 7 (pow_dvd_pow _ (by omega)))
  have ht := SmallDenominators.product_congruence _ _ _ hk (SmallDenominators.sharp k hk).1
  rw [← he]
  exact ⟨3^a,3^a,realize (by decide) le_rfl (by omega) (by omega) ha ha hr hr ht⟩

theorem ternary (k : ℕ) (hk : 2 ≤ k) :
    ∃ A C : ℕ, Works (2^k) (thirdCost (thirdExp k)) A (3^(thirdExp k)) C (3^(thirdExp k)) := by
  let d := thirdExp k
  obtain ⟨hd,hlo,hhi⟩ := third_size k hk
  change 2 ≤ d at hd
  let m := 2 * 3^(d-1)
  let a := 2*m
  let c := (3^d-2)*m
  have h9 : 9 ≤ 3^d := Nat.pow_le_pow_right (by decide : 0 < 3) hd
  have he : a+c = thirdCost d := by
    unfold a c m thirdCost
    rw [← Nat.add_mul,show 2+(3^d-2) = 3^d by omega,show d+d-1 = d+(d-1) by omega,pow_add]
    ring
  have hc : a ≤ c := Nat.mul_le_mul_right m (by omega)
  have ha : 4*d ≤ a := by
    have : d-1 < 3^(d-1) := Nat.lt_pow_self (by decide)
    unfold a m
    omega
  have hsize : 2^k*3^d ≤ 2^a := by
    calc
      _ ≤ 3^d*3^d := Nat.mul_le_mul_right _ hlo
      _ = (3*3)^d := (mul_pow _ _ _).symm
      _ ≤ (2^4)^d := Nat.pow_le_pow_left (by decide) _
      _ = 2^(4*d) := (pow_mul _ _ _).symm
      _ ≤ 2^a := Nat.pow_le_pow_right (by decide) ha
  have hcsize := hsize.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hc)
  have hr := (order_three d a hd (by omega)).mpr (dvd_mul_left m 2)
  have hs := (order_three d c hd (by omega)).mpr (dvd_mul_left m (3^d-2))
  have ht := (order_three (d+d) (a+c) (by omega) (by omega)).mpr
    (show thirdCost d ∣ a+c by rw [he])
  change ∃ A C : ℕ, Works (2^k) (thirdCost d) A (3^d) C (3^d)
  rw [← he]
  exact ⟨2^a,2^c,realize (by decide) hlo hhi (by omega) hsize hcsize hr hs ht⟩

/-- 在两个分母各自的上限 S、T 下，给出最小公共分母指数。
Works 已包含两个分母不超过 4·2^k 的限制。 -/
theorem sharp (k S T : ℕ) (hk : 2 ≤ k) (hs : 2^k ≤ S) (ht : 2^k ≤ T) :
    Can k S T (price k S T) ∧ ∀ b : ℕ, Can k S T b → price k S T ≤ b := by
  have hb : Can k S T (SmallDenominators.threshold k) := by
    obtain ⟨A,C,h⟩ := binary k hk
    exact ⟨A,_,C,_,h,hs,ht⟩
  constructor
  · unfold price
    split
    · rename_i hd
      unfold best
      rcases Nat.le_total (SmallDenominators.threshold k) (thirdCost (thirdExp k)) with h|h
      · rwa [min_eq_left h]
      · rw [min_eq_right h]
        obtain ⟨A,C,hr⟩ := ternary k hk
        exact ⟨A,_,C,_,hr,(le_min_iff.mp hd).1,(le_min_iff.mp hd).2⟩
    · exact hb
  · rintro b ⟨A,B,C,D,h,hB,hD⟩
    rcases lower _ _ _ _ _ _ hk h with h2|⟨h3,h4,h5⟩
    · unfold price best
      split
      · exact (min_le_left _ _).trans h2
      · exact h2
    · rw [price, ite_eq_left (le_min (h3.trans hB) (h4.trans hD))]
      exact (min_le_right _ _).trans h5

#print axioms sharp

end GreatWave.NearMinimum
