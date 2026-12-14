module

public import SmallDenominators

/-!
固定模数 7。令 x = 3^a / 2^i。在足够细的公共分母下，可以分别指定
x、x²、…、x^d 除以 7 余下的实数落入哪个给定的二进制区间。
选择第 j 个区间只需改变指数 a 的较高位，先前的条件全部保留。
-/

@[expose] public section

namespace GreatWave.Powers

def period (n : ℕ) := 3 * 2^(n-2)

theorem period_dvd {m n : ℕ} (h : m ≤ n) : period m ∣ period n :=
  Nat.mul_dvd_mul_left 3 (pow_dvd_pow _ (by omega))

theorem period_add {m e : ℕ} (h : 3 ≤ m) :
    period (m+e) = period m * 2^e := by
  unfold period
  rw [show m+e-2 = m-2+e by omega, pow_add, Nat.mul_assoc]

private theorem cycle_le {n a b : ℕ} (hn : 3 ≤ n) (hle : a ≤ b) :
    3^a ≡ 3^b [MOD 7*2^n] ↔ a ≡ b [MOD period n] := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hle
  by_cases hc : c = 0
  · simp [hc, Nat.ModEq]
  rw [Nat.modEq_iff_dvd' (Nat.le_add_right a c), Nat.add_sub_cancel_left,
    period, ← SmallDenominators.order n c hn (by omega), pow_add]
  have hcop : Nat.Coprime (7*2^n) (3^a) :=
    ((by decide : Nat.Coprime 7 3).mul_left
      ((by decide : Nat.Coprime 2 3).pow_left n)).pow_right a
  constructor
  · intro h
    exact (Nat.ModEq.cancel_left_of_coprime hcop
      (show 3^a * 1 ≡ 3^a * 3^c [MOD 7*2^n] by simpa using h)).symm
  · intro h
    simpa using h.symm.mul_left (3^a)

theorem cycle {n a b : ℕ} (hn : 3 ≤ n) :
    3^a ≡ 3^b [MOD 7*2^n] ↔ a ≡ b [MOD period n] := by
  rcases le_total a b with h|h
  · exact cycle_le hn h
  · rw [Nat.ModEq.comm, cycle_le hn h, Nat.ModEq.comm]

private theorem halves (x m : ℕ) (hm : 0 < m) :
    x % (m*2) = x % m ∨ x % (m*2) = x % m + m := by
  have hlt := Nat.mod_lt x (show 0 < m*2 by omega)
  have he := Nat.mod_mod_of_dvd x (show m ∣ m*2 from dvd_mul_right _ _)
  by_cases h : x % (m*2) < m
  · left
    rwa [Nat.mod_eq_of_lt h] at he
  · right
    rw [Nat.mod_eq_sub_mod (by omega : x % (m*2) ≥ m), Nat.mod_eq_of_lt (by omega)] at he
    omega

private theorem other_half {m x y z : ℕ} (hm : 0 < m)
    (hx : x ≡ z [MOD m]) (hy : y ≡ z [MOD m])
    (hxy : ¬ x ≡ y [MOD m*2]) (hxz : ¬ x ≡ z [MOD m*2]) :
    y ≡ z [MOD m*2] := by
  have a := halves x m hm
  have b := halves y m hm
  have c := halves z m hm
  unfold Nat.ModEq at *
  omega

/-- 在第 j 次幂中，从第 n 位到第 n+1 位所需的指数变化。 -/
theorem change_bit (j n : ℕ) (hj : 1 ≤ j) (hn : 3 + multiplicity 2 j ≤ n) :
    period n ∣ period (n-multiplicity 2 j) * j ∧
    ¬ period (n+1) ∣ period (n-multiplicity 2 j) * j := by
  let e := multiplicity 2 j
  have h1 : period n = period (n-e) * 2^e := by
    simpa [Nat.sub_add_cancel (show e ≤ n by omega)] using
      (period_add (m := n-e) (e := e) (by omega))
  have h2 : period (n+1) = period (n-e) * 2^(e+1) := by
    rw [← period_add (by omega), show n-e+(e+1) = n+1 by omega]
  have hp : 0 < period (n-e) := by unfold period; positivity
  rw [h1,h2,Nat.mul_dvd_mul_iff_left hp,Nat.mul_dvd_mul_iff_left hp,
      Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega),
      Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)]
  exact ⟨le_rfl, Nat.not_succ_le_self _⟩

/-- 指数保持原来的同余类时，第 j 次幂能到达每个相容的余数。 -/
theorem lift_residue {a b c j r : ℕ} (hj : 1 ≤ j) (hb : 3 ≤ b)
    (hbc : b + multiplicity 2 j ≤ c)
    (hr : 3^(a*j) ≡ r [MOD 7*2^(b + multiplicity 2 j)]) :
    ∃ A, A ≡ a [MOD period b] ∧ 3^(A*j) ≡ r [MOD 7*2^c] := by
  induction c, hbc using Nat.le_induction with
  | base => exact ⟨a, Nat.ModEq.refl _, hr⟩
  | succ n hn ih =>
    obtain ⟨A,ha,hit⟩ := ih
    by_cases h : 3^(A*j) ≡ r [MOD 7*2^(n+1)]
    · exact ⟨A,ha,h⟩
    let d := period (n-multiplicity 2 j)
    obtain ⟨hd,hnd⟩ := change_bit j n hj (by omega)
    have hA : A ≡ A+d [MOD period b] := by
      rw [Nat.modEq_iff_dvd' (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact period_dvd (by omega)
    have he : 3^(A*j) ≡ 3^((A+d)*j) [MOD 7*2^n] := by
      rw [cycle (by omega), Nat.add_mul, Nat.modEq_iff_dvd' (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact hd
    have hne : ¬ 3^(A*j) ≡ 3^((A+d)*j) [MOD 7*2^(n+1)] := by
      rw [cycle (by omega), Nat.add_mul, Nat.modEq_iff_dvd' (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact hnd
    refine ⟨A+d, hA.symm.trans ha, ?_⟩
    rw [pow_succ, ← Nat.mul_assoc] at h hne ⊢
    exact other_half (by positivity) hit (he.symm.trans hit) hne h

/-- 给定旧指数的同余类，能到达的余数恰好构成一个完整的同余类。 -/
theorem reachable_iff {a b c j r : ℕ} (hj : 1 ≤ j) (hb : 3 ≤ b)
    (hbc : b + multiplicity 2 j ≤ c) :
    (∃ A, A ≡ a [MOD period b] ∧ 3^(A*j) ≡ r [MOD 7*2^c]) ↔
      3^(a*j) ≡ r [MOD 7*2^(b + multiplicity 2 j)] := by
  refine ⟨?_, lift_residue hj hb hbc⟩
  rintro ⟨A,hA,hr⟩
  have he : 2^(multiplicity 2 j) ∣ j :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr le_rfl
  have hmul : a*j ≡ A*j [MOD period (b + multiplicity 2 j)] := by
    rw [period_add hb, Nat.modEq_iff_dvd, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, ← sub_mul]
    exact mul_dvd_mul hA.symm.dvd (by exact_mod_cast he)
  exact ((cycle (by omega)).mpr hmul).trans
    (hr.of_dvd (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hbc)))

private theorem in_block (x start n : ℕ) (hn : 0 < n) :
    ∃ a, start ≤ a ∧ a < start+n ∧ a ≡ x [MOD n] := by
  let y := x + start*n
  have hle : start ≤ y :=
    le_trans (Nat.le_mul_of_pos_right start hn) (Nat.le_add_left _ _)
  refine ⟨start+(y-start)%n, Nat.le_add_right _ _,
    Nat.add_lt_add_left (Nat.mod_lt _ hn) _, ?_⟩
  unfold Nat.ModEq
  rw [Nat.add_mod_mod, Nat.add_sub_of_le hle]
  exact Nat.add_mul_mod_self_right _ _ _

/-- 第 j 个实数余数处在第 q 格，每格宽度为 2^(-m)。 -/
def Cell (a i j m q : ℕ) : Prop :=
  let z := 3^(a*j) % (7*2^(i*j))
  let w := 2^(i*j-m)
  q*w ≤ z ∧ z < (q+1)*w

private theorem carry_cell {a A i j m q b : ℕ} (hj : 3 ≤ i*j) (hb : i*j ≤ b)
    (ha : A ≡ a [MOD period b]) (hc : Cell a i j m q) : Cell A i j m q := by
  have h : 3^(A*j) ≡ 3^(a*j) [MOD 7*2^(i*j)] :=
    (cycle hj).mpr ((ha.of_dvd (period_dvd hb)).mul_right j)
  unfold Cell at *
  unfold Nat.ModEq at h
  rw [h]
  exact hc

/-- 给定原指数同余类，选择第 j 个区间。 -/
theorem choose_cell {a i j m q b : ℕ} (hj : 1 ≤ j) (hb : 3 ≤ b)
    (hsize : b + multiplicity 2 j + 3 + m ≤ i*j)
    (hq : q < 7*2^m) :
    ∃ A, A ≡ a [MOD period b] ∧ Cell A i j m q := by
  let w := 2^(i*j-m)
  let M := 7*2^(b+multiplicity 2 j)
  have hw : M ≤ w := by
    have he := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show b + multiplicity 2 j + 3 ≤ i*j-m by omega)
    rw [pow_add, show 2^3 = 8 by decide] at he
    unfold M w
    omega
  obtain ⟨r,hlo,hhi,hr⟩ := in_block (3^(a*j)) (q*w) M (by unfold M; positivity)
  have hrw : r < (q+1)*w := by rw [Nat.add_mul,one_mul]; omega
  have hrlt : r < 7*2^(i*j) := by
    apply lt_of_lt_of_le hrw
    calc
      _ ≤ (7*2^m)*w := Nat.mul_le_mul_right _ hq
      _ = 7*2^(i*j) := by
        unfold w
        rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
  obtain ⟨A,ha,hA⟩ := lift_residue (c := i*j) hj hb (by omega) hr.symm
  refine ⟨A,ha,?_⟩
  unfold Nat.ModEq at hA
  rw [Nat.mod_eq_of_lt hrlt] at hA
  unfold Cell
  rw [hA]
  exact ⟨hlo,hrw⟩

def Space (i d : ℕ) (m : ℕ → ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ d → max 3 (i*(j-1)) + multiplicity 2 j + 3 + m j ≤ i*j

private theorem cells {i d : ℕ} {m q : ℕ → ℕ} (h : Space i d m)
    (hq : ∀ j, 1 ≤ j → j ≤ d → q j < 7*2^(m j)) :
    ∃ a, ∀ j, 1 ≤ j → j ≤ d → Cell a i j (m j) (q j) := by
  induction d with
  | zero => exact ⟨0, by intros; omega⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih (fun j hj hjn ↦ h j hj (by omega))
      (fun j hj hjn ↦ hq j hj (by omega))
    obtain ⟨A,hA,hnew⟩ := choose_cell (a := a) (b := max 3 (i*n))
      (show 1 ≤ n+1 by omega) (le_max_left _ _) (h (n+1) (by omega) le_rfl)
      (hq (n+1) (by omega) le_rfl)
    refine ⟨A,fun j hj hjn ↦ ?_⟩
    by_cases he : j = n+1
    · subst j; exact hnew
    have hs := h j hj hjn
    exact carry_cell (by omega) (le_trans (Nat.mul_le_mul_left i (show j ≤ n by omega))
      (le_max_right _ _)) hA (ha j hj (by omega))

/-- 可从任意起点出发，在一个完整周期内，同时满足全部区间限制。 -/
theorem prescribe {i d : ℕ} {m q : ℕ → ℕ} (start : ℕ) (h : Space i d m)
    (hq : ∀ j, 1 ≤ j → j ≤ d → q j < 7*2^(m j)) :
    ∃ a, start ≤ a ∧ a < start + period (i*d) ∧
      ∀ j, 1 ≤ j → j ≤ d → Cell a i j (m j) (q j) := by
  obtain ⟨a,ha⟩ := cells h hq
  obtain ⟨A,hlo,hhi,hA⟩ := in_block a start (period (i*d)) (by unfold period; positivity)
  refine ⟨A,hlo,hhi,fun j hj hjd ↦ ?_⟩
  have hs := h j hj hjd
  exact carry_cell (by omega) (Nat.mul_le_mul_left i hjd) hA (ha j hj hjd)

/-- 正号取靠近 0 的第二格，负号取靠近 7 的倒数第二格。 -/
def bin (k : ℕ) (negative : Bool) :=
  if negative then 7*2^(k+1)-2 else 1

/-- 有符号误差的大小严格介于 2^(-k-1) 与 2^(-k) 之间。 -/
def Exact (a i j k : ℕ) (negative : Bool) : Prop :=
  let M := 7*2^(i*j)
  let r := 3^(a*j) % M
  let e := if negative then M-r else r
  2^(i*j-(k+1)) < e ∧ e < 2^(i*j-k)

private theorem bin_lt (k : ℕ) (negative : Bool) : bin k negative < 7*2^(k+1) := by
  have := Nat.two_pow_pos (k+1)
  cases negative <;> simp [bin]; omega

theorem exact_of_cell {a i j k : ℕ} {negative : Bool} (hs : k+2 ≤ i*j)
    (hc : Cell a i j (k+1) (bin k negative)) : Exact a i j k negative := by
  let w := 2^(i*j-(k+1))
  let M := 7*2^(i*j)
  let r := 3^(a*j) % M
  let q := bin k negative
  obtain ⟨hlo,hhi⟩ : q*w ≤ r ∧ r < (q+1)*w := hc
  have he : q*w ≠ r := by
    have h2 : 2 ∣ w := pow_dvd_pow 2 (show 1 ≤ i*j-(k+1) by omega)
    have hm : 2 ∣ M := dvd_trans
      (show 2^1 ∣ 2^(i*j) from pow_dvd_pow _ (by omega)) (dvd_mul_left _ _)
    intro heq
    have hrr : 2 ∣ r := heq ▸ (dvd_mul_of_dvd_right h2 q)
    have hpow : 2 ∣ 3^(a*j) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [← Nat.mod_mod_of_dvd (3^(a*j)) hm]
      exact Nat.mod_eq_zero_of_dvd hrr
    exact (by decide : (2 : ℕ) ≠ 1) (((by decide : Nat.Coprime 2 3).pow_right _).eq_one_of_dvd hpow)
  have hlo' : q*w < r := lt_of_le_of_ne hlo he
  rw [Nat.add_mul,one_mul] at hhi
  have hup : 2^(i*j-k) = w*2 := by
    unfold w
    rw [← pow_succ, show i*j-(k+1)+1 = i*j-k by omega]
  change w < (if negative then M-r else r) ∧ (if negative then M-r else r) < 2^(i*j-k)
  rw [hup]
  cases hn : negative with
  | false =>
    have hq : q = 1 := by simp [q,bin,hn]
    rw [hq,one_mul] at hlo' hhi
    simp only [Bool.false_eq_true,ite_false]
    omega
  | true =>
    have hq : q+2 = 7*2^(k+1) := by
      have := Nat.two_pow_pos (k+1)
      simp only [q,bin,hn,ite_true]
      omega
    have hm : q*w + 2*w = M := by
      rw [← Nat.add_mul,hq,Nat.mul_assoc]
      unfold w M
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    simp only [ite_true]
    omega

/-- 原数与每次幂的最后合格档位及误差方向可独立指定。 -/
theorem prescribe_errors {i d : ℕ} {k : ℕ → ℕ} (start : ℕ) (negative : ℕ → Bool)
    (h : Space i d (fun j ↦ k j + 1)) :
    ∃ a, start ≤ a ∧ a < start + period (i*d) ∧
      ∀ j, 1 ≤ j → j ≤ d → Exact a i j (k j) (negative j) := by
  obtain ⟨a,hl,hu,ha⟩ := prescribe (q := fun j ↦ bin (k j) (negative j)) start h
    (fun _ _ _ ↦ bin_lt _ _)
  refine ⟨a,hl,hu,fun j hj hjd ↦ ?_⟩
  have hs := h j hj hjd
  exact exact_of_cell (by dsimp at hs; omega) (ha j hj hjd)

#print axioms reachable_iff
#print axioms prescribe
#print axioms prescribe_errors

end GreatWave.Powers
