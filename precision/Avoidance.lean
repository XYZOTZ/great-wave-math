module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
相邻的事件所用的数字可以重叠。事件 j 读到第 j+2 层才能确定，
它的概率上界 p j 却只需要第 j 层的信息。以下在有限样本空间证明
全部避开的概率下界。可以直接取有限二进制前缀为样本。
-/

@[expose] public section
namespace GreatWave.Avoidance

variable {Ω : Type} [Fintype Ω]

/-- 已读信息相同的两个样本在函数 f 上也相同。 -/
def Known (hist : ℕ → Ω → Ω → Prop) (k : ℕ) (f : Ω → ℚ) : Prop :=
  ∀ x y, hist k x y → f x = f y

structure Process (Ω : Type) [Fintype Ω] where
  mass : Ω → ℚ
  hist : ℕ → Ω → Ω → Prop
  hit : ℕ → Ω → ℚ
  p : ℕ → Ω → ℚ
  nonneg : ∀ x, 0 ≤ mass x
  nested : ∀ i j, i ≤ j → ∀ x y, hist j x y → hist i x y
  indicator : ∀ j x, hit j x = 0 ∨ hit j x = 1
  early : ∀ j, Known hist j (p j)
  late : ∀ j, Known hist (j+2) (hit j)
  range : ∀ j x, 0 ≤ p j x ∧ p j x ≤ 1/8
  /-- 条件概率上界的加权求和形式。权重只依赖第 j 层的信息。 -/
  risk : ∀ j (f : Ω → ℚ), Known hist j f → (∀ x, 0 ≤ f x) →
    ∑ x, mass x * (f x * hit j x) ≤ ∑ x, mass x * (f x * p j x)

namespace Process

variable (s : Process Ω)

/-- 前 n 个事件一个都未发生的示性函数。 -/
def safe : ℕ → Ω → ℚ
  | 0, _ => 1
  | n+1, x => safe n x * (1-s.hit n x)

def weight : ℕ → Ω → ℚ
  | 0, _ => 1
  | n+1, x => weight n x * (1+2*s.p n x)

private def value (j : ℕ) (x : Ω) : ℚ :=
  s.weight j x * (5*s.safe j x-s.safe (j-1) x)

private theorem safe_nonneg (n : ℕ) (x : Ω) : 0 ≤ s.safe n x := by
  induction n with
  | zero => simp [safe]
  | succ n ih =>
    rw [safe]
    exact mul_nonneg ih (by rcases s.indicator n x with h|h <;> rw [h] <;> norm_num)

private theorem safe_le (n : ℕ) (x : Ω) : s.safe n x ≤ s.safe (n-1) x := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [safe,Nat.add_sub_cancel]
    rcases s.indicator n x with h|h <;> simp [h,s.safe_nonneg]

theorem safe_iff (n : ℕ) (x : Ω) : s.safe n x = 1 ↔ ∀ j < n, s.hit j x = 0 := by
  induction n with
  | zero => simp [safe]
  | succ n ih =>
    rw [safe, Nat.forall_lt_succ_right]
    rcases s.indicator n x with h|h <;> simp [h,ih]

private theorem weight_nonneg (n : ℕ) (x : Ω) : 0 ≤ s.weight n x := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight]
    exact mul_nonneg ih (by linarith [(s.range n x).1])

private theorem known_safe (n j : ℕ) (h : n = 0 ∨ n+1 ≤ j) :
    Known s.hist j (s.safe n) := by
  intro x y he
  induction n with
  | zero => simp [safe]
  | succ n ih =>
    rw [safe,safe,ih (by omega),s.late n x y (s.nested _ _ (by omega) x y he)]

private theorem known_weight (n j : ℕ) (h : n ≤ j) :
    Known s.hist j (s.weight n) := by
  intro x y he
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight,weight,ih (by omega),s.early n x y (s.nested _ _ (by omega) x y he)]

private theorem step (j : ℕ) (x : Ω) :
    s.value j x + (8*s.weight j x*s.safe (j-1) x)*s.p j x ≤
    s.value (j+1) x + (8*s.weight j x*s.safe (j-1) x)*s.hit j x := by
  have h0 := s.safe_nonneg j x
  have h1 := s.safe_le j x
  have h2 := s.weight_nonneg j x
  have h3 := (s.range j x).2
  have h4 : 0 ≤ s.hit j x := by rcases s.indicator j x with h|h <;> linarith
  have ha := mul_nonneg (sub_nonneg.mpr h1)
    (show 0 ≤ 1-8*s.p j x by linarith)
  have hb := mul_nonneg h4 (show 0 ≤ 8*s.safe (j-1) x - 5*(1+2*s.p j x)*s.safe j x by
    linarith [mul_le_mul_of_nonneg_right h3 h0])
  unfold value
  rw [Nat.add_sub_cancel,weight,safe]
  linarith [mul_nonneg h2 (add_nonneg ha hb)]

private theorem grow (j : ℕ) :
    ∑ x, s.mass x * s.value j x ≤ ∑ x, s.mass x * s.value (j+1) x := by
  let f x := 8*s.weight j x*s.safe (j-1) x
  have hf : Known s.hist j f := by
    intro x y he
    unfold f
    rw [s.known_weight j j le_rfl x y he,s.known_safe (j-1) j (by omega) x y he]
  have risk := s.risk j f hf fun x =>
    mul_nonneg (mul_nonneg (by norm_num) (s.weight_nonneg j x)) (s.safe_nonneg _ x)
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (fun x _ => mul_le_mul_of_nonneg_left (s.step j x) (s.nonneg x))
  simp only [mul_add,Finset.sum_add_distrib] at h
  unfold f at risk
  linarith

/-- 在每条路径上控制权重，就有一个显式的避开概率下界。 -/
theorem avoidance (n : ℕ) {M : ℚ} (bound : ∀ x, s.weight n x ≤ M) :
    ∑ x, s.mass x ≤ M * ∑ x, s.mass x * s.safe n x := by
  have h : 4*∑ x, s.mass x ≤ ∑ x, s.mass x * s.value n x := by
    induction n with
    | zero =>
      simp [value,weight,safe,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      linarith
    | succ j ih =>
      apply le_trans _ (s.grow j)
      apply ih
      intro x
      apply le_trans _ (bound x)
      rw [weight]
      exact le_mul_of_one_le_right (s.weight_nonneg j x) (by linarith [(s.range j x).1])
  have hf : ∑ x, s.mass x * s.value n x ≤ 4 * (M * ∑ x, s.mass x * s.safe n x) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have h1 := mul_le_mul_of_nonneg_left (s.safe_le n x) (s.weight_nonneg n x)
    have h2 := mul_le_mul_of_nonneg_right (bound x) (s.safe_nonneg n x)
    have h3 : s.value n x ≤ 4*M*s.safe n x := by unfold value; linarith
    linarith [mul_le_mul_of_nonneg_left h3 (s.nonneg x)]
  linarith

#print axioms avoidance

end Process
end GreatWave.Avoidance
