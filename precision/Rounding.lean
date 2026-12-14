module

public import DensePowers

/-!
将两个有理数换成只含素因子 2 和 3 的正整数，并让它们的乘积被指定的数整除。
按 d 的奇偶性与两个下限的大小，分别给出取整时的损失。
-/

@[expose] public section
namespace GreatWave.ShortSteps

def Smooth (d : ℕ) : Prop := ∃ b : ℕ, d ∣ 6^b

variable {d a b : ℕ} {r s : ℚ}

theorem Smooth.pos (hd : Smooth d) : 0 < d := by
  obtain ⟨k,hk⟩ := hd
  exact Nat.pos_of_dvd_of_pos hk (by positivity)

theorem Smooth.of_dvd (hd : Smooth d) (ha : a ∣ d) : Smooth a := by
  obtain ⟨k,hk⟩ := hd
  exact ⟨k,dvd_trans ha hk⟩

theorem Smooth.mul (ha : Smooth a) (hb : Smooth b) : Smooth (a*b) := by
  obtain ⟨j,hj⟩ := ha
  obtain ⟨k,hk⟩ := hb
  exact ⟨j+k,by rw [pow_add]; exact Nat.mul_dvd_mul hj hk⟩

private theorem Smooth.factor (hd : Smooth d) (ht : 1 < d) :
    ∃ p : ℕ, 2 ≤ p ∧ p ≤ 3 ∧ p ∣ d := by
  by_cases h : 2 ∣ d
  · exact ⟨2,le_rfl,by decide,h⟩
  by_cases h' : 3 ∣ d
  · exact ⟨3,by decide,le_rfl,h'⟩
  obtain ⟨k,hk⟩ := hd
  have hc := ((Nat.prime_two.coprime_iff_not_dvd.mpr h).symm.mul_right
    (Nat.prime_three.coprime_iff_not_dvd.mpr h').symm).pow_right k
  have he := hc.eq_one_of_dvd hk
  omega

variable {C Q X Y : ℚ}

/-- d 为偶数时，若 a 在 d 中是奇因子，可以用 2a/3 代替 a。 -/
private theorem smaller (hd : Smooth d) (ha : a ∣ d) (ht : 1 < a)
    (hc : 2 ≤ C^2) (hp : 2 ∣ d ∨ 3 ≤ C^2) :
    ∃ b : ℕ, b ∣ d ∧ b < a ∧ (a:ℚ) ≤ C^2*b := by
  obtain ⟨p,hp1,hp2,b,rfl⟩ := (hd.of_dvd ha).factor ht
  have hb : 0 < b := Nat.pos_of_mul_pos_left (hd.of_dvd ha).pos
  by_cases h : (p:ℚ) ≤ C^2
  · exact ⟨b,dvd_trans (dvd_mul_left ..) ha,by nlinarith,
      by push_cast; exact mul_le_mul_of_nonneg_right h (by positivity)⟩
  have hneq : p ≠ 2 := by intro he; subst p; norm_num at h; linarith
  have he : p = 3 := by omega
  subst p
  have hd2 := hp.resolve_right (by norm_num at h; exact h.not_ge)
  by_cases hb2 : 2 ∣ b
  · obtain ⟨u,rfl⟩ := hb2
    refine ⟨3*u,dvd_trans (Nat.mul_dvd_mul_left _ (dvd_mul_left ..)) ha,by omega,?_⟩
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : (0:ℚ) ≤ u)]
  · obtain ⟨z,hz⟩ := ha
    rw [hz] at hd2
    have hz2 := (Nat.prime_two.dvd_mul.mp hd2).resolve_left (by
      intro he
      exact hb2 ((Nat.prime_two.dvd_mul.mp he).resolve_left (by decide)))
    refine ⟨2*b,?_,by omega,?_⟩
    · rw [hz,mul_comm 2,mul_comm 3,mul_assoc]
      exact Nat.mul_dvd_mul_left b (dvd_mul_of_dvd_right hz2 _)
    · push_cast
      nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : (0:ℚ) ≤ b)]

private theorem split_left (hd : Smooth d) (hr : 1 ≤ r)
    (hc1 : 1 ≤ C) (hc : 2 ≤ C^2) (hp : 2 ∣ d ∨ 3 ≤ C^2) :
    ∃ a : ℕ, a ∣ d ∧ (a:ℚ) ≤ C*r ∧ (a = d ∨ r ≤ C*a) := by
  have aux : ∀ a : ℕ, a ∣ d → (a = d ∨ r ≤ C*a) →
      ∃ b : ℕ, b ∣ d ∧ (b:ℚ) ≤ C*r ∧ (b = d ∨ r ≤ C*b) := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro ha he
      by_cases h : (a:ℚ) ≤ C*r
      · exact ⟨a,ha,h,he⟩
      have ht : 1 < a := by exact_mod_cast (show 1 < (a:ℚ) by nlinarith)
      obtain ⟨b,hb,hlt,hq⟩ := smaller hd ha ht hc hp
      apply ih b hlt hb
      right
      apply le_of_mul_le_mul_left _ (by linarith : 0 < C)
      rw [← mul_assoc,← sq]
      exact (lt_of_not_ge h).le.trans hq
  exact aux d (dvd_refl _) (Or.inl rfl)

private theorem fill (ha : Smooth a) (hr : (a:ℚ) ≤ 2*r) :
    ∃ i : ℕ, Smooth i ∧ a ∣ i ∧ r ≤ 2*i ∧ (i:ℚ) ≤ 2*r ∧ ((i:ℚ) ≤ r ∨ i = a) := by
  by_cases ht : r ≤ 2*a
  · exact ⟨a,ha,dvd_refl _,ht,hr,Or.inr rfl⟩
  have hp : 0 < (a:ℚ) := by exact_mod_cast ha.pos
  obtain ⟨j,h1,h2⟩ := exists_nat_pow_near
    ((one_le_div hp).mpr (show (a:ℚ) ≤ r by linarith)) (by norm_num : (1:ℚ) < 2)
  have h3 := (le_div_iff₀ hp).mp h1
  have h4 := (div_lt_iff₀ hp).mp h2
  rw [pow_succ] at h4
  refine ⟨2^j*a,Smooth.mul ⟨j,pow_dvd_pow_of_dvd (by decide : 2 ∣ 6) j⟩ ha,
    dvd_mul_left ..,?_,?_,Or.inl ?_⟩ <;> push_cast <;> linarith

private theorem dyadic (hr : 1 ≤ r) (h1 : 1 ≤ C) (h2 : C ≤ 2) :
    ∃ i : ℕ, Smooth i ∧ r ≤ C*i ∧ C*i ≤ 2*r := by
  have hp : 0 < C := by linarith
  have ht : 1 ≤ 2*r/C := (one_le_div hp).mpr (by linarith)
  obtain ⟨i,hi,_,he,_,hd⟩ := fill (a:=1) (r:=2*r/C) ⟨0,by decide⟩ (by push_cast; linarith)
  refine ⟨i,hi,?_,?_⟩
  · have := (div_le_iff₀ hp).mp he
    linarith
  · have : (i:ℚ) ≤ 2*r/C := hd.elim id (by intro h; rw [h,Nat.cast_one]; exact ht)
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp this

private theorem near_cap (hr : 0 ≤ r) (hc1 : 1 ≤ C) (hc : 2 ≤ C^2)
    (h : C*(a:ℚ) ≤ 2*r) : (a:ℚ) ≤ C*r := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < C)
  rw [← mul_assoc,← sq]
  exact h.trans (mul_le_mul_of_nonneg_right hc hr)

/-- 一对整数满足精度 Q/C 的大小条件，误差项的增幅都不超过 C。 -/
def Rounded (d : ℕ) (r s X Y Q C : ℚ) : Prop :=
  ∃ i j : ℕ, Smooth i ∧ Smooth j ∧ d ∣ i*j ∧
    Q ≤ C*(i*X) ∧ Q ≤ C*(j*Y) ∧ (i:ℚ) ≤ C*r ∧ (j:ℚ) ≤ C*s ∧ (i:ℚ)*j ≤ C*(r*s)

theorem Rounded.swap (h : Rounded d s r Y X Q C) : Rounded d r s X Y Q C := by
  obtain ⟨i,j,hi,hj,hd,h1,h2,h3,h4,h5⟩ := h
  exact ⟨j,i,hj,hi,by rwa [mul_comm],h2,h1,h4,h3,by rwa [mul_comm r,mul_comm (j:ℚ)]⟩

theorem round_free (hr : 1 ≤ r) (hs : 1 ≤ s) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hx' : Q ≤ r*X) (hy' : Q ≤ s*Y) (h1 : 1 ≤ C) (h2 : C ≤ 2) (h3 : 4 ≤ C^3) :
    Rounded 1 r s X Y Q C := by
  have hp : 0 < C := by linarith
  have hsq : 2 ≤ C^2 := by nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg C)]
  obtain ⟨i,hi,hx1,hx2⟩ := dyadic hr h1 h2
  obtain ⟨j,hj,hy1,hy2⟩ := dyadic hs h1 h2
  refine ⟨i,j,hi,hj,one_dvd _,?_,?_,near_cap (by linarith) h1 hsq hx2,
    near_cap (by linarith) h1 hsq hy2,?_⟩
  · rw [← mul_assoc]
    exact hx'.trans (mul_le_mul_of_nonneg_right hx1 hx)
  · rw [← mul_assoc]
    exact hy'.trans (mul_le_mul_of_nonneg_right hy1 hy)
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < C^2)
    have h := mul_le_mul hx2 hy2 (by positivity) (by linarith)
    have h' := mul_le_mul_of_nonneg_right h3 (show 0 ≤ r*s from mul_nonneg (by linarith) (by linarith))
    linarith

theorem round_constrained (hd : Smooth d) (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : (d:ℚ) ≤ r*s)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hx' : Q ≤ r*X) (hy' : 2*Q ≤ s*Y)
    (h1 : 1 ≤ C) (h2 : C ≤ 2) (hc : 2 ≤ C^2) (hp : 2 ∣ d ∨ 3 ≤ C^2) :
    Rounded d r s X Y Q C := by
  have hp' : 0 < C := by linarith
  obtain ⟨a,⟨b,rfl⟩,ha,he⟩ := split_left hd hr h1 hc hp
  have ha' := hd.of_dvd (dvd_mul_right a b)
  have hb' := hd.of_dvd (dvd_mul_left b a)
  have hap := ha'.pos
  push_cast at ht
  have aux : (r ≤ C*a ∧ (b:ℚ) ≤ C*s) ∨ b = 1 := by
    rcases he with he|he
    · exact Or.inr (Nat.eq_of_mul_eq_mul_left hap (by simpa using he.symm))
    · refine Or.inl ⟨he,?_⟩
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (a:ℚ))
      rw [mul_left_comm (a:ℚ),← mul_assoc]
      exact ht.trans (mul_le_mul_of_nonneg_right he (by linarith))
  have hb : (b:ℚ) ≤ C*s := aux.elim And.right (by intro e; rw [e,Nat.cast_one]; nlinarith)
  obtain ⟨j,hj,hbj,h4,_,h6⟩ := fill (r:=s) hb' (hb.trans (by nlinarith))
  have hb2 : (j:ℚ) ≤ C*s := h6.elim (fun h => h.trans (by nlinarith)) (by intro e; rwa [e])
  have hy2 : Q ≤ C*(j*Y) := by
    have h := hy'.trans (mul_le_mul_of_nonneg_right h4 hy)
    have h' : 0 ≤ (j:ℚ)*Y := mul_nonneg (by positivity) hy
    nlinarith [mul_le_mul_of_nonneg_right h1 h']
  by_cases h : r ≤ C*a
  · refine ⟨a,j,ha',hj,Nat.mul_dvd_mul (dvd_refl _) hbj,?_,hy2,ha,hb2,?_⟩
    · rw [← mul_assoc]
      exact hx'.trans (mul_le_mul_of_nonneg_right h hx)
    · rcases h6 with hj'|e
      · rw [← mul_assoc]
        exact mul_le_mul ha hj' (by positivity) (by nlinarith)
      · rw [e]
        exact ht.trans (le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith)) h1)
  · have hb1 := aux.resolve_left (fun h' => h h'.1)
    have hj' : (j:ℚ) ≤ s := h6.elim id (by intro e; rwa [e,hb1,Nat.cast_one])
    have ht' : (a:ℚ) ≤ 2*r/C := (le_div_iff₀ hp').mpr (by linarith)
    obtain ⟨i,hi,hai,hx1,_,hx2⟩ := fill (r:=2*r/C) ha' (ht'.trans (by linarith))
    have hu : (i:ℚ) ≤ 2*r/C := hx2.elim id (by intro e; rwa [e])
    have hi' := near_cap (by linarith : 0 ≤ r) h1 hc (by rw [mul_comm]; exact (le_div_iff₀ hp').mp hu)
      (a:=i)
    refine ⟨i,j,hi,hj,Nat.mul_dvd_mul hai hbj,?_,hy2,hi',hb2,?_⟩
    · rw [← mul_assoc]
      exact hx'.trans (mul_le_mul_of_nonneg_right (by linarith [(div_le_iff₀ hp').mp hx1]) hx)
    · rw [← mul_assoc]
      exact mul_le_mul hi' hj' (by positivity) (by nlinarith)

#print axioms round_free
#print axioms round_constrained

end GreatWave.ShortSteps
