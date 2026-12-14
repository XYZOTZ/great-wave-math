module

public import Powers
public import NearMinimum

/-!
原数分子为 p^a，原数与平方分别在模 7D 和模 7D² 下取余。
下面给出这对余数有公共指数的充要条件。r、s 可用任意非负代表元。
-/

@[expose] public section

namespace GreatWave.SquareLift

def Pair (p D start r s : ℕ) : Prop :=
  ∃ a, start ≤ a ∧ p^a ≡ r [MOD 7*D] ∧ (p^a)^2 ≡ s [MOD 7*D^2]

def First (p m r : ℕ) : Prop :=
  ∃ j : ℕ, j < 6 ∧ p^j ≡ r [MOD m]

private theorem join {a b m d : ℕ} (h : a ≡ b [MOD m])
    (hd : a/m ≡ b/m [MOD d]) : a ≡ b [MOD m*d] := by
  have he := (hd.mul_left' m).add_left (a % m)
  rw [Nat.mod_add_div, show a % m = b % m from h, Nat.mod_add_div] at he
  exact he

-- d 个不同的提升恰好覆盖一个给定余数在模 md 下的所有可能值。
private theorem cover {m d r : ℕ} (f : ℕ → ℕ) (hd : 0 < d)
    (h : ∀ t, f t ≡ r [MOD m])
    (hc : ∀ t u, f t ≡ f u [MOD m*d] → t ≡ u [MOD d]) :
    ∃ t, f t ≡ r [MOD m*d] := by
  let g : Fin d → Fin d := fun t => ⟨f t.val / m % d, Nat.mod_lt _ hd⟩
  have hinj : Function.Injective g := by
    intro t u e
    have he : f t.val / m ≡ f u.val / m [MOD d] := congrArg Fin.val e
    exact Fin.ext ((hc _ _ (join ((h t).trans (h u).symm) he)).eq_of_lt_of_lt t.isLt u.isLt)
  obtain ⟨t,ht⟩ := Finite.surjective_of_injective hinj ⟨r/m % d, Nat.mod_lt _ hd⟩
  exact ⟨t, join (h t) (congrArg Fin.val ht)⟩

def period3 (i : ℕ) := 2*3^(i-1)

private theorem cycle_le {i a b : ℕ} (hi : 2 ≤ i) (hle : a ≤ b) :
    2^a ≡ 2^b [MOD 7*3^i] ↔ a ≡ b [MOD period3 i] := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hle
  by_cases hc : c = 0
  · simp [hc, Nat.ModEq]
  rw [Nat.modEq_iff_dvd' (Nat.le_add_right a c), Nat.add_sub_cancel_left,
    period3, ← NearMinimum.order_three i c hi (by omega), pow_add]
  have hcop : Nat.Coprime (7*3^i) (2^a) :=
    ((by decide : Nat.Coprime 7 2).mul_left
      ((by decide : Nat.Coprime 3 2).pow_left i)).pow_right a
  constructor
  · intro h
    exact (Nat.ModEq.cancel_left_of_coprime hcop
      (show 2^a * 1 ≡ 2^a * 2^c [MOD 7*3^i] by simpa using h)).symm
  · intro h
    simpa using h.symm.mul_left (2^a)

theorem cycle_three {i a b : ℕ} (hi : 2 ≤ i) :
    2^a ≡ 2^b [MOD 7*3^i] ↔ a ≡ b [MOD period3 i] := by
  rcases le_total a b with h|h
  · exact cycle_le hi h
  · rw [Nat.ModEq.comm, cycle_le hi h, Nat.ModEq.comm]

/-- j 与 3 互素时，可改变高位指数，取到第 j 次幂的任意相容余数。 -/
theorem lift_three {a b i j r : ℕ} (hb : 2 ≤ b) (hi : b ≤ i)
    (hj : Nat.Coprime 3 j) (hr : 2^(a*j) ≡ r [MOD 7*3^b]) :
    ∃ A, A ≡ a [MOD period3 b] ∧ 2^(A*j) ≡ r [MOD 7*3^i] := by
  have hm : 7*3^b * 3^(i-b) = 7*3^i := by
    rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
  have hp : period3 i = period3 b * 3^(i-b) := by
    unfold period3
    rw [Nat.mul_assoc, ← pow_add, show b-1+(i-b) = i-1 by omega]
  let f (x : ℕ) := 2^((a + period3 b*x)*j)
  have ha (x : ℕ) : a + period3 b*x ≡ a [MOD period3 b] := by
    rw [Nat.add_comm]
    exact Nat.ModEq.modulus_mul_add
  have h (x : ℕ) : f x ≡ r [MOD 7*3^b] :=
    ((cycle_three hb).mpr ((ha x).mul_right j)).trans hr
  have hc (t u : ℕ) (he : f t ≡ f u [MOD 7*3^b * 3^(i-b)]) :
      t ≡ u [MOD 3^(i-b)] := by
    unfold f at he
    rw [hm, cycle_three (by omega), hp] at he
    have cop : Nat.Coprime (3^(i-b)) j := hj.pow_left _
    rw [Nat.add_mul, Nat.add_mul] at he
    have hp0 : period3 b ≠ 0 := by unfold period3; positivity
    have ht := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he
    rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm t j, Nat.mul_comm u j] at ht
    exact Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.mul_left_cancel' hp0 ht)
  obtain ⟨t,ht⟩ := cover f (by positivity) h hc
  rw [hm] at ht
  exact ⟨_, ha t, ht⟩

private theorem move {p D T a r s : ℕ} (start : ℕ) (hT : 0 < T)
    (cycle : ∀ b, b ≡ a [MOD T] → p^b ≡ p^a [MOD 7*D^2])
    (hr : p^a ≡ r [MOD 7*D]) (hs : (p^a)^2 ≡ s [MOD 7*D^2]) :
    Pair p D start r s := by
  have he := cycle (T*start+a) Nat.ModEq.modulus_mul_add
  refine ⟨_, le_trans (Nat.le_mul_of_pos_left start hT) (Nat.le_add_right _ _),
    ?_, (he.pow 2).trans hs⟩
  exact (he.of_dvd (Nat.mul_dvd_mul_left _ (dvd_pow_self _ (by decide)))).trans hr

private theorem square {z r m : ℕ} (hm : 2 ∣ m) (h : z ≡ r [MOD m]) :
    z^2 ≡ r^2 [MOD 2*m] := by
  have he : (2:ℤ) ∣ (r:ℤ) - z := dvd_trans (by exact_mod_cast hm : (2:ℤ) ∣ (m:ℤ)) h.dvd
  have ha : (2:ℤ) ∣ (r:ℤ) + z := by
    rw [show (r:ℤ) + z = (r - z : ℤ) + 2*z by ring]
    exact dvd_add he (dvd_mul_right _ _)
  rw [Nat.modEq_iff_dvd]
  push_cast
  rw [sq_sub_sq]
  exact mul_dvd_mul ha h.dvd

/-- 分母为 2 的幂，平方比线性条件多保留一个二进制位。 -/
theorem pair_two {i start r s : ℕ} (hi : 3 ≤ i) :
    Pair 3 (2^i) start r s ↔ First 3 56 r ∧ r^2 ≡ s [MOD 14*2^i] := by
  have hsmall : 56 ∣ 7*2^i := Nat.mul_dvd_mul_left 7 (pow_dvd_pow 2 hi)
  have he : 2 ∣ 7*2^i := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) 7
  have hb : 14*2^i = 2*(7*2^i) := by ring
  have hm : 14*2^i = 7*2^(i+1) := by rw [pow_succ]; ring
  have ht : (2^i)^2 = 2^(i*2) := (pow_mul _ _ _).symm
  constructor
  · rintro ⟨a,_,hr,hs⟩
    have ha : 3^(a%6) ≡ 3^a [MOD 56] :=
      (Powers.cycle (n := 3) (by decide)).mpr (Nat.mod_modEq _ _)
    refine ⟨⟨_, Nat.mod_lt a (by decide : 0 < 6), ha.trans (hr.of_dvd hsmall)⟩, ?_⟩
    rw [ht] at hs
    rw [hb]
    refine (square he hr).symm.trans (hs.of_dvd ?_)
    rw [← hb, hm]
    exact Nat.mul_dvd_mul_left 7 (pow_dvd_pow _ (by omega))
  · rintro ⟨⟨a,_,ha⟩,hs⟩
    have h1 : multiplicity 2 (1:ℕ) = 0 :=
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    have h2 : multiplicity 2 (2:ℕ) = 1 :=
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    obtain ⟨A,_,hr⟩ := Powers.lift_residue (a := a) (b := 3) (c := i) (j := 1)
      (r := r) (by decide) (by decide) (by omega) (by rw [h1, Nat.mul_one]; exact ha)
    rw [Nat.mul_one] at hr
    have hsq : 3^(A*2) ≡ s [MOD 7*2^(i + multiplicity 2 2)] := by
      rw [h2, ← hm, hb, pow_mul]
      rw [hb] at hs
      exact (square he hr).trans hs
    obtain ⟨B,hba,hb2⟩ := Powers.lift_residue (b := i) (c := i*2) (j := 2)
      (by decide) hi (by omega) hsq
    rw [pow_mul 3 B 2, ← ht] at hb2
    apply move start (T := Powers.period (i*2)) (by unfold Powers.period; positivity)
      _ (((Powers.cycle hi).mpr hba).trans hr) hb2
    intro c hc
    rw [ht]
    exact (Powers.cycle (by omega)).mpr hc

/-- 分母为 3 的幂时，平方余差可以是满足模 7D 同余的任意值。 -/
theorem pair_three {i start r s : ℕ} (hi : 2 ≤ i) :
    Pair 2 (3^i) start r s ↔ First 2 63 r ∧ r^2 ≡ s [MOD 7*3^i] := by
  have hsmall : 63 ∣ 7*3^i := Nat.mul_dvd_mul_left 7 (pow_dvd_pow 3 hi)
  have ht : (3^i)^2 = 3^(i*2) := (pow_mul _ _ _).symm
  constructor
  · rintro ⟨a,_,hr,hs⟩
    have ha : 2^(a%6) ≡ 2^a [MOD 63] :=
      (cycle_three (i := 2) (by decide)).mpr (Nat.mod_modEq _ _)
    exact ⟨⟨_, Nat.mod_lt a (by decide : 0 < 6), ha.trans (hr.of_dvd hsmall)⟩,
      (hr.pow 2).symm.trans (hs.of_dvd (Nat.mul_dvd_mul_left _ (dvd_pow_self _ (by decide))))⟩
  · rintro ⟨⟨a,_,ha⟩,hs⟩
    obtain ⟨A,_,hr⟩ := lift_three (a := a) (b := 2) (i := i) (j := 1) (r := r)
      (by decide) hi (by decide) (by rw [Nat.mul_one]; exact ha)
    rw [Nat.mul_one] at hr
    have hsq : 2^(A*2) ≡ s [MOD 7*3^i] := by
      rw [pow_mul]
      exact (hr.pow 2).trans hs
    obtain ⟨B,hba,hb2⟩ := lift_three (b := i) (i := i*2) (j := 2) hi
      (by omega) (by decide) hsq
    rw [pow_mul 2 B 2, ← ht] at hb2
    apply move start (T := period3 (i*2)) (by unfold period3; positivity)
      _ (((cycle_three hi).mpr hba).trans hr) hb2
    intro c hc
    rw [ht]
    exact (cycle_three (by omega)).mpr hc

#print axioms pair_two
#print axioms pair_three

end GreatWave.SquareLift
