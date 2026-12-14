module

public import SmallDenominators

/-!
模 7 的平方问题。把任意大的分子指数缩成模 6 的余数，再从平方余差的一小段
区间中恢复所有可能的原数余数。数值检查使用 Lean 内核，候选根的算法无需信任。
-/

@[expose] public section

namespace GreatWave.Square

def gap (D z : ℕ) :=
  let r := z % (7*D)
  min r (7*D-r)

def Last (k D z : ℕ) : Prop :=
  2^k * gap D z ≤ D ∧ D < 2^(k+1) * gap D z

instance (k D z : ℕ) : Decidable (Last k D z) := by unfold Last; infer_instance

def Fits (D z : ℕ) : Prop := Last 8 D z ∧ 2^2027 * gap (D^2) (z^2) ≤ D^2

/-- s 是 z² 在模 7D² 下的非负余数。 -/
def Listed (D s : ℕ) : Prop :=
  (D = 2^1020 ∧ (s = 2361 ∨ s = 3417)) ∨
  (D = 3^644 ∧ (s + 8564 = 7*D^2 ∨ s + 13040 = 7*D^2 ∨ s + 17246 = 7*D^2))

instance (D s : ℕ) : Decidable (Listed D s) := by unfold Listed; infer_instance

def tiny (q : ℕ) : ℕ := if q = 2 then 4 else 3
def stage (q : ℕ) : ℕ := if q = 2 then 112 else 63
def modulus (q D : ℕ) : ℕ := if q = 2 then 2*D else D

-- 通过平方根倒数的迭代计算一个候选，随后在 checkOne 中直接核对。
def ivStep (q D s v : ℕ) : ℕ :=
  if q = 2 then (v * (3 + 2*D - (s*v^2)%(2*D))/2)%D
  else v * (3+D-(s*v^2)%D) * ((D+1)/2) % D

def invSqrt (q D s : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => ivStep q D s (invSqrt q D s k)

def root (q D t s : ℕ) : ℕ :=
  let u := (s * invSqrt q D s 10) % D
  let v := if u % tiny q = t % tiny q then u else D-u
  v + D * (((t%7+7-v%7)*(D%7)^5)%7)

def checkOne (q D t s : ℕ) : Bool :=
  let r := root q D t s
  decide (r % tiny q = t % tiny q ∧ r%7 = t%7 ∧
    r^2 % modulus q D = s % modulus q D ∧ (¬Last 8 D r ∨ Listed D s))

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

theorem allBelow_spec {f : ℕ → Bool} {n : ℕ} (h : allBelow f n = true) :
    ∀ k, k < n → f k = true := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    intro k hk
    by_cases he : k = n
    · exact he.symm ▸ h.1
    · exact ih h.2 k (by omega)

/-- 枚举区间 [y,y+H] 内与 t² 模 stage q 同余的数。 -/
def interval (q D t y H : ℕ) : Bool :=
  let L := stage q
  let start := y + (t^2+y*L-y)%L
  allBelow (fun k ↦
    let s := start + L*k
    decide (y+H < s) || checkOne q D t s) (H/L+1)

def verify (p q i : ℕ) : Bool :=
  let D := q^i
  let H := D^2 / 2^2027
  allBelow (fun j ↦ interval q D (p^j) 0 H && interval q D (p^j) (7*D^2-H) H) 6

theorem interval_spec {q D t y H s : ℕ} (ht : interval q D t y H = true)
    (hs : t^2 ≡ s [MOD stage q]) (hl : y ≤ s) (hu : s ≤ y+H) :
    checkOne q D t s = true := by
  let L := stage q
  have hp : 0 < L := by unfold L stage; split <;> decide
  have hy : y ≤ t^2+y*L := le_trans (Nat.le_mul_of_pos_right y hp) (Nat.le_add_left _ _)
  have hx : (t^2+y*L-y) % L = (s-y) % L := by
    apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (n := L) y)
    rw [Nat.add_sub_of_le hy, Nat.add_sub_of_le hl]
    exact (show t^2+y*L ≡ t^2 [MOD L] from Nat.add_mul_mod_self_right _ _ _).trans hs
  have he : y+(t^2+y*L-y)%L + L*((s-y)/L) = s := by
    rw [hx, Nat.add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hl]
  have hb : (s-y)/L < H/L+1 := Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  unfold interval at ht
  have hv := allBelow_spec ht ((s-y)/L) hb
  change (decide (y+H < y+(t^2+y*L-y)%L+L*((s-y)/L)) ||
    checkOne q D t (y+(t^2+y*L-y)%L+L*((s-y)/L))) = true at hv
  simpa [he, Nat.not_lt.mpr hu] using hv

private theorem select_other {z w L : ℕ} (h : z^2 ≡ w^2 [MOD L]) :
    (z+w)*z ≡ (z+w)*w [MOD L] := by
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm w z, Nat.add_comm (z*w), ← sq, ← sq]
  exact h.add_right _

/-- 同一符号分支的平方根在指定模数下唯一。 -/
theorem unique_root {q i z w : ℕ} (hq : q = 2 ∨ q = 3)
    (hz : ¬q ∣ z) (h7 : z ≡ w [MOD 7]) (h0 : z ≡ w [MOD tiny q])
    (h : z^2 ≡ w^2 [MOD modulus q (q^i)]) : z ≡ w [MOD 7*q^i] := by
  have hp : Nat.Coprime 7 q := by rcases hq with rfl|rfl <;> decide
  apply (Nat.modEq_and_modEq_iff_modEq_mul (hp.pow_right i)).mp
  refine ⟨h7, ?_⟩
  have he := select_other h
  rcases hq with rfl|rfl
  · change z%4 = w%4 at h0
    change (z+w)*z ≡ (z+w)*w [MOD 2*2^i] at he
    have hd : z+w = 2*((z+w)/2) := by omega
    have ho : Nat.Coprime 2 ((z+w)/2) := by
      rw [Nat.prime_two.coprime_iff_not_dvd]
      omega
    rw [hd, Nat.mul_assoc, Nat.mul_assoc] at he
    exact Nat.ModEq.cancel_left_of_coprime (ho.pow_left i)
      (Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) he)
  · change z%3 = w%3 at h0
    have ho : Nat.Coprime 3 (z+w) := by
      rw [Nat.prime_three.coprime_iff_not_dvd]
      omega
    exact Nat.ModEq.cancel_left_of_coprime (ho.pow_left i) he

private theorem reduce_six {a p L : ℕ} (h : p^6 ≡ 1 [MOD L]) :
    p^a ≡ p^(a%6) [MOD L] := by
  calc
    p^a = p^(a%6) * (p^6)^(a/6) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ p^(a%6) * 1^(a/6) [MOD L] := (h.pow _).mul_left _
    _ = _ := by simp

/-- 只要 verify 的有限检查成功，任意大的分子指数都服从表中的限制。 -/
theorem sound {p q i a : ℕ} (hpq : (p = 3 ∧ q = 2) ∨ (p = 2 ∧ q = 3))
    (hi : 2 ≤ i) (hv : verify p q i = true) (hf : Fits (q^i) (p^a)) :
    Listed (q^i) ((p^a)^2 % (7*(q^i)^2)) := by
  let D := q^i
  let z := p^a
  let t := p^(a%6)
  let s := z^2 % (7*D^2)
  let H := D^2 / 2^2027
  have hq : q = 2 ∨ q = 3 := by omega
  have hp : 0 < q := by omega
  have hd : 0 < D := pow_pos hp _
  have h7 : z ≡ t [MOD 7] := reduce_six (by rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
  have ht : z ≡ t [MOD tiny q] :=
    reduce_six (by rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
  have hs0 : z^2 ≡ t^2 [MOD stage q] := by
    have h := reduce_six (a := a) (p := p^2) (L := stage q)
      (by rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
    unfold z t
    rw [← pow_mul, ← pow_mul, Nat.mul_comm a 2, Nat.mul_comm (a%6) 2, pow_mul, pow_mul]
    exact h
  have hst : stage q ∣ 7*D^2 := by
    unfold D
    rw [← pow_mul]
    rcases hq with rfl|rfl
    · exact Nat.mul_dvd_mul_left 7 (show 2^4 ∣ 2^(i*2) from pow_dvd_pow _ (by omega))
    · exact Nat.mul_dvd_mul_left 7 (show 3^2 ∣ 3^(i*2) from pow_dvd_pow _ (by omega))
  have hm : modulus q D ∣ 7*D^2 := by
    apply dvd_trans _ (dvd_mul_left _ _)
    rw [sq]
    rcases hq with rfl|rfl
    · exact Nat.mul_dvd_mul_right (show 2^1 ∣ 2^i from pow_dvd_pow _ (by omega)) D
    · exact dvd_mul_right D D
  have hz : z^2 ≡ s [MOD 7*D^2] := (Nat.mod_modEq _ _).symm
  have hts : t^2 ≡ s [MOD stage q] := hs0.symm.trans (hz.of_dvd hst)
  have hb : min s (7*D^2-s) ≤ H := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^2027)).mpr
    rw [Nat.mul_comm]
    exact hf.2
  have hx : interval q D t 0 H = true ∧ interval q D t (7*D^2-H) H = true := by
    unfold verify at hv
    exact Bool.and_eq_true _ _ |>.mp (allBelow_spec hv (a%6) (Nat.mod_lt _ (by decide)))
  have hl : s < 7*D^2 := Nat.mod_lt _ (by positivity)
  have hw : checkOne q D t s = true := by
    rcases le_total s (7*D^2-s) with h|h
    · exact interval_spec hx.1 hts (by omega) (by omega)
    · exact interval_spec hx.2 hts (by omega) (by omega)
  let w := root q D t s
  obtain ⟨h0,h7',hs,htest⟩ :
      w ≡ t [MOD tiny q] ∧ w ≡ t [MOD 7] ∧
        w^2 ≡ s [MOD modulus q D] ∧ (¬ Last 8 D w ∨ Listed D s) :=
    of_decide_eq_true hw
  have hcop : ¬q ∣ z := by
    have hc : Nat.Coprime q p := by rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    exact fun h ↦ (show q ≠ 1 by omega) ((hc.pow_right _).eq_one_of_dvd h)
  have he : z % (7*D) = w % (7*D) := unique_root (i := i) hq hcop (h7.trans h7'.symm)
    (ht.trans h0.symm) ((hz.of_dvd hm).trans hs.symm)
  have hh : Last 8 D z := hf.1
  have hg : gap D z = gap D w := by unfold gap; rw [he]
  exact htest.resolve_left (not_not.mpr (by unfold Last at hh ⊢; rw [hg] at hh; exact hh))

#print axioms sound

end GreatWave.Square
