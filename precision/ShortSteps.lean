module

public import RatioBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
从同一组倍数能达到的两档精度中，构造中间精度的解。
本文件证明纯算术部分。所有不等式均为精确有理数比较。
-/

@[expose] public section
namespace GreatWave.ShortSteps

/-- d 是正数 g 的既约分母，且它仅含有 2 和 3 两种素因子。 -/
structure Den (g : ℚ) (d : ℕ) : Prop where
  reduced : ∃ a : ℕ, 0 < a ∧ a.Coprime d ∧ g*d = a
  smooth : ∃ b : ℕ, d ∣ 6^b

/-- 乘数 u 的分子、分母都只需要至多三个 2 和两个 3，且分母整除 d。 -/
def Allowed (d : ℕ) (u : ℚ) : Prop :=
  ∃ a b c e : ℕ, a ≤ 3 ∧ b ≤ 2 ∧ c ≤ 3 ∧ e ≤ 2 ∧
    2^c * 3^e ∣ d ∧ u * (2^c * 3^e) = 2^a * 3^b

def Enough (g u : ℚ) : Prop := 2 ≤ u ∨ g ≤ 2*u

def Small (g u : ℚ) : Prop := 2*u ≤ 1 ∨ u ≤ 2*g

def Plan (g h : ℚ) (d e f : ℕ) : Prop :=
  ∃ u v : ℚ, Allowed d u ∧ Allowed e v ∧ Allowed f (u*v) ∧
    Enough g u ∧ Small g u ∧ Enough h v ∧ Small h v ∧ Small (g*h) (u*v)

variable {g h u v : ℚ} {d e f p t : ℕ}

theorem Den.pos (x : Den g d) : 0 < d := by
  obtain ⟨n,hn⟩ := x.smooth
  exact Nat.pos_of_dvd_of_pos hn (by positivity)

theorem Den.positive (x : Den g d) : 0 < g := by
  obtain ⟨a,ha,_,he⟩ := x.reduced
  have hd := x.pos
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℚ) ≤ d)
  rw [zero_mul,he]
  exact_mod_cast ha

private theorem Den.gt (x : Den g d) (ht : (t:ℚ)*g < 1) : t < d := by
  obtain ⟨a,ha,_,he⟩ := x.reduced
  have he' : 1 ≤ (a:ℚ) := by exact_mod_cast ha
  by_contra! h
  have := mul_le_mul_of_nonneg_left (by exact_mod_cast h : (d:ℚ) ≤ t) x.positive.le
  rw [he,mul_comm g] at this
  linarith

private theorem Den.base (x : Den g d) (hx : 1 < d) : 2 ∣ d ∨ 3 ∣ d := by
  obtain ⟨b,hb⟩ := x.smooth
  by_contra! h
  have hc := ((Nat.prime_two.coprime_iff_not_dvd.mpr h.1).symm.mul_right
    (Nat.prime_three.coprime_iff_not_dvd.mpr h.2).symm).pow_right b
  have := hc.eq_one_of_dvd hb
  omega

private theorem Den.high {q n : ℕ} (x : Den g d) (hp : p.Prime) (hq : q.Prime)
    (h6 : 6 = p*q) (hn : ¬ q ∣ d) (hs : p^n < d) : p^(n+1) ∣ d := by
  obtain ⟨b,hb⟩ := x.smooth
  rw [h6,mul_pow] at hb
  have hc := (hq.coprime_iff_not_dvd.mpr hn).symm.pow_right b
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow hp).mp (hc.dvd_of_dvd_mul_right hb)
  rw [ha] at hs ⊢
  exact pow_dvd_pow _ ((Nat.pow_lt_pow_iff_right hp.one_lt).mp hs)

private theorem Den.two (x : Den g d) (h : ¬ 3 ∣ d) (ht : 2*g < 1) : 4 ∣ d :=
  x.high (n:=1) Nat.prime_two Nat.prime_three rfl h (x.gt (t:=2) (by norm_num; exact ht))

private theorem Den.four (x : Den g d) (h : ¬ 3 ∣ d) (ht : 4*g < 1) : 8 ∣ d :=
  x.high (n:=2) Nat.prime_two Nat.prime_three rfl h (x.gt (t:=4) (by norm_num; exact ht))

private theorem Den.three (x : Den g d) (h : ¬ 2 ∣ d) (ht : 3*g < 1) : 9 ∣ d :=
  x.high (n:=1) Nat.prime_three Nat.prime_two rfl h (x.gt (t:=3) (by norm_num; exact ht))

theorem Den.prime (x : Den g d) (ht : g < 1) : 2 ∣ d ∨ 3 ∣ d :=
  x.base (x.gt (t:=1) (by simpa))

/-- 乘积分母的素因子来自至少一个分母。两个分母共有的素因子不会被约掉。 -/
structure Related (d e f : ℕ) : Prop where
  divides : f ∣ d*e
  shared : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ e → p^2 ∣ f

theorem related (x : Den g d) (y : Den h e) (z : Den (g*h) f) : Related d e f := by
  obtain ⟨a,_,ha,ea⟩ := x.reduced
  obtain ⟨b,_,hb,eb⟩ := y.reduced
  obtain ⟨c,_,hc,ec⟩ := z.reduced
  have he : a*b*f = c*(d*e) := by
    have : (a:ℚ)*b*f = (c:ℚ)*(d*e:ℚ) := by rw [← ea,← eb,← ec]; ring
    exact_mod_cast this
  constructor
  · apply hc.symm.dvd_of_dvd_mul_left
    rw [← he]
    exact dvd_mul_left _ _
  · intro p _ h1 h2
    have hca : p.Coprime a := (Nat.Coprime.coprime_dvd_right h1 ha).symm
    have hcb : p.Coprime b := (Nat.Coprime.coprime_dvd_right h2 hb).symm
    apply ((hca.mul_right hcb).pow_left 2).dvd_of_dvd_mul_left
    rw [he,pow_two]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul h1 h2) _

private theorem Related.symm (r : Related d e f) : Related e d f :=
  ⟨by rw [mul_comm]; exact r.divides,fun p hp he hd => r.shared p hp hd he⟩

private theorem Related.take {n : ℕ} (r : Related d e f) (hp : p.Prime)
    (hf : p^n ∣ f) (hd : ¬ p ∣ d) : p^n ∣ e :=
  ((hp.coprime_iff_not_dvd.mpr hd).pow_left n).dvd_of_dvd_mul_left (dvd_trans hf r.divides)

private theorem Related.right (r : Related d e f) (hp : p.Prime)
    (hf : p ∣ f) (hd : ¬ p ∣ d) : p ∣ e :=
  (hp.coprime_iff_not_dvd.mpr hd).dvd_of_dvd_mul_left (dvd_trans hf r.divides)

theorem Plan.swap (s : Plan g h d e f) : Plan h g e d f := by
  obtain ⟨u,v,au,av,aw,gu,ug,hv,vh,e⟩ := s
  exact ⟨v,u,av,au,by rwa [mul_comm],hv,vh,gu,ug,by rwa [mul_comm h,mul_comm v]⟩

private theorem a11 : Allowed d 1 :=
  ⟨0,0,0,0,by decide,by decide,by decide,by decide,one_dvd _,by norm_num⟩

private theorem a21 : Allowed d 2 :=
  ⟨1,0,0,0,by decide,by decide,by decide,by decide,one_dvd _,by norm_num⟩

private theorem a31 : Allowed d 3 :=
  ⟨0,1,0,0,by decide,by decide,by decide,by decide,one_dvd _,by norm_num⟩

private theorem a41 : Allowed d 4 :=
  ⟨2,0,0,0,by decide,by decide,by decide,by decide,one_dvd _,by norm_num⟩

private theorem a12 (h : 2 ∣ d) : Allowed d (1/2) :=
  ⟨0,0,1,0,by decide,by decide,by decide,by decide,h,by norm_num⟩

private theorem a13 (h : 3 ∣ d) : Allowed d (1/3) :=
  ⟨0,0,0,1,by decide,by decide,by decide,by decide,h,by norm_num⟩

private theorem a14 (h : 4 ∣ d) : Allowed d (1/4) :=
  ⟨0,0,2,0,by decide,by decide,by decide,by decide,h,by norm_num⟩

private theorem a16 (h : 6 ∣ d) : Allowed d (1/6) :=
  ⟨0,0,1,1,by decide,by decide,by decide,by decide,h,by norm_num⟩

private theorem a18 (h : 8 ∣ d) : Allowed d (1/8) :=
  ⟨0,0,3,0,by decide,by decide,by decide,by decide,h,by norm_num⟩

private theorem a19 (h : 9 ∣ d) : Allowed d (1/9) :=
  ⟨0,0,0,2,by decide,by decide,by decide,by decide,h,by norm_num⟩

private theorem a23 (h : 3 ∣ d) : Allowed d (2/3) :=
  ⟨1,0,0,1,by decide,by decide,by decide,by decide,h,by norm_num⟩

private theorem a32 (h : 2 ∣ d) : Allowed d (3/2) :=
  ⟨0,1,1,0,by decide,by decide,by decide,by decide,h,by norm_num⟩

private theorem a34 (h : 4 ∣ d) : Allowed d (3/4) :=
  ⟨0,1,2,0,by decide,by decide,by decide,by decide,h,by norm_num⟩

private theorem a38 (h : 8 ∣ d) : Allowed d (3/8) :=
  ⟨0,1,3,0,by decide,by decide,by decide,by decide,h,by norm_num⟩

private theorem a43 (h : 3 ∣ d) : Allowed d (4/3) :=
  ⟨2,0,0,1,by decide,by decide,by decide,by decide,h,by norm_num⟩

private theorem a49 (h : 9 ∣ d) : Allowed d (4/9) :=
  ⟨2,0,0,2,by decide,by decide,by decide,by decide,h,by norm_num⟩

private theorem a83 (h : 3 ∣ d) : Allowed d (8/3) :=
  ⟨3,0,0,1,by decide,by decide,by decide,by decide,h,by norm_num⟩

private theorem a92 (h : 2 ∣ d) : Allowed d (9/2) :=
  ⟨0,2,1,0,by decide,by decide,by decide,by decide,h,by norm_num⟩

private theorem combine {w : ℚ} (uok : Allowed d u) (vok : Allowed e v) (wok : Allowed f w)
    (euv : u*v=w) (e1 : Enough g u) (e2 : Small g u)
    (e3 : Enough h v) (e4 : Small h v) (e5 : Small (g*h) w) : Plan g h d e f :=
  ⟨u,v,uok,vok,by rwa [euv],e1,e2,e3,e4,by rwa [euv]⟩

-- 每行只指定三个乘数。核对乘法等式，再分别检查五条线性不等式。
local macro "choose_step " a:term:max b:term:max c:term:max : tactic =>
  `(tactic| (refine combine $a $b $c (by norm_num) ?_ ?_ ?_ ?_ ?_
             all_goals (simp only [Enough,Small]; first | left; linarith | right; linarith)))

private theorem large_product (hg : 1 ≤ 2*g) (hh : 1 ≤ 2*h) (hp : 1 ≤ 2*(g*h)) :
    Plan g h d e f := by
  by_cases x : g ≤ 2
  · by_cases y : h ≤ 2
    · choose_step a11 a11 a11
    · have : 1 ≤ g*h := by nlinarith
      choose_step a11 a21 a21
  · by_cases y : h ≤ 2
    · have : 1 ≤ g*h := by nlinarith
      choose_step a21 a11 a21
    · have : 4 ≤ g*h := by nlinarith
      choose_step a21 a21 a41

private theorem take_third (hd : 3 ∣ d) (hg : 1 ≤ 2*g) (hh : 1 ≤ 2*h)
    (hp : 2*(g*h) < 1) (hf : 3 ∣ f) : Plan g h d e f := by
  have h1 : g < 1 := by nlinarith
  have h2 : h < 1 := by nlinarith
  rcases le_or_gt (3*g) 2 with hg3|hg3
  · choose_step (a13 hd) a11 (a13 hf)
  · have : 1 < 3*(g*h) := by nlinarith
    choose_step (a23 hd) a11 (a23 hf)

private theorem both_large (z : Den (g*h) f) (r : Related d e f)
    (hg : 1 ≤ 2*g) (hh : 1 ≤ 2*h) : Plan g h d e f := by
  rcases le_or_gt 1 (2*(g*h)) with hp|hp
  · exact large_product hg hh hp
  have h1 : g < 1 := by nlinarith
  have h2 : h < 1 := by nlinarith
  rcases z.prime (by linarith) with hf|hf
  · rcases Nat.prime_two.dvd_mul.mp (dvd_trans hf r.divides) with hd|he
    · choose_step (a12 hd) a11 (a12 hf)
    · choose_step a11 (a12 he) (a12 hf)
  · rcases Nat.prime_three.dvd_mul.mp (dvd_trans hf r.divides) with hd|he
    · exact take_third hd hg hh hp hf
    · exact (take_third he hh hg (by rw [mul_comm h g]; exact hp) hf).swap

private theorem mixed_denominators (x : Den g d) (z : Den (g*h) f) (r : Related d e f)
    (hg : 2*g < 1) (hh : 2*h < 1) (hgp : 0 < g) (hhp : 0 < h)
    (hd : 2 ∣ d) (he : 3 ∣ e) (nd : ¬ 3 ∣ d) (ne : ¬ 2 ∣ e) :
    Plan g h d e f := by
  have hp : 4*(g*h) < 1 := by nlinarith
  by_cases hf : 2 ∣ f
  · by_cases hf' : 3 ∣ f
    · have h6 : 6 ∣ f := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hf hf'
      choose_step (a12 hd) (a13 he) (a16 h6)
    · have h8 := z.four hf' hp
      have hd8 : 8 ∣ d := r.symm.take (n:=3) Nat.prime_two h8 ne
      choose_step (a38 hd8) (a13 he) (a18 h8)
  · have h9 := z.three hf (by linarith)
    have he9 : 9 ∣ e := r.take (n:=2) Nat.prime_three h9 nd
    choose_step (a14 (x.two nd hg)) (a49 he9) (a19 h9)

private theorem both_small (x : Den g d) (y : Den h e) (z : Den (g*h) f)
    (r : Related d e f) (hg : 2*g < 1) (hh : 2*h < 1) : Plan g h d e f := by
  by_cases hc : 2 ∣ d ∧ 2 ∣ e
  · have hf : 4 ∣ f := r.shared 2 Nat.prime_two hc.1 hc.2
    choose_step (a12 hc.1) (a12 hc.2) (a14 hf)
  by_cases hs : 3 ∣ d ∧ 3 ∣ e
  · have hf : 9 ∣ f := r.shared 3 Nat.prime_three hs.1 hs.2
    choose_step (a13 hs.1) (a13 hs.2) (a19 hf)
  rcases x.prime (by linarith) with hd|hd
  · have ne : ¬ 2 ∣ e := fun he => hc ⟨hd,he⟩
    have he := (y.prime (by linarith)).resolve_left ne
    exact mixed_denominators x z r hg hh x.positive y.positive hd he (fun h3 => hs ⟨h3,he⟩) ne
  · have ne : ¬ 3 ∣ e := fun he => hs ⟨hd,he⟩
    have he := (y.prime (by linarith)).resolve_right ne
    exact (mixed_denominators y (by rw [mul_comm h g]; exact z) r.symm hh hg
      y.positive x.positive he hd ne (fun h2 => hc ⟨h2,he⟩)).swap

private theorem middle (x : Den g d) (z : Den (g*h) f) (r : Related d e f)
    (hg : 2*g < 1) (hh : 1 ≤ 2*h) (ht : h ≤ 2) : Plan g h d e f := by
  have hp := x.positive
  have hw : g*h < 1 := by nlinarith
  rcases z.prime hw with hf|hf
  · by_cases hd : 2 ∣ d
    · choose_step (a12 hd) a11 (a12 hf)
    have hd3 := (x.prime (by linarith)).resolve_left hd
    by_cases hf3 : 3 ∣ f
    · choose_step (a13 hd3) a11 (a13 hf3)
    rcases le_or_gt 3 (4*h) with ht'|ht'
    · have he := r.right Nat.prime_two hf hd
      choose_step (a13 hd3) (a32 he) (a12 hf)
    · have h4 := z.two hf3 (by nlinarith)
      have he4 : 4 ∣ e := r.take (n:=2) Nat.prime_two h4 hd
      choose_step (a13 hd3) (a34 he4) (a14 h4)
  · by_cases hd : 3 ∣ d
    · choose_step (a13 hd) a11 (a13 hf)
    have hd2 := (x.prime (by linarith)).resolve_right hd
    have he := r.right Nat.prime_three hf hd
    rcases le_or_gt h 1 with ht'|ht'
    · choose_step (a12 hd2) (a23 he) (a13 hf)
    · choose_step (a14 (x.two hd hg)) (a43 he) (a13 hf)

private theorem opposite (x : Den g d) (z : Den (g*h) f) (r : Related d e f)
    (hg : 2*g < 1) (hh : 2 < h) : Plan g h d e f := by
  have hgp := x.positive
  rcases le_or_gt 1 (2*(g*h)) with hp|hp
  · rcases x.prime (by linarith) with hd|hd
    · choose_step (a12 hd) a21 a11
    · choose_step (a13 hd) a31 a11
  have hg4 : 4*g < 1 := by nlinarith
  have hf := z.prime (by linarith)
  by_cases hd2 : 2 ∣ d
  · by_cases hd3 : 3 ∣ d
    · have hd6 : 6 ∣ d := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hd2 hd3
      rcases hf with hf2|hf3
      · choose_step (a16 hd6) a31 (a12 hf2)
      · choose_step (a16 hd6) a21 (a13 hf3)
    · rcases hf with hf2|hf3
      · choose_step (a14 (x.two hd3 hg)) a21 (a12 hf2)
      · have he := r.right Nat.prime_three hf3 hd3
        choose_step (a18 (x.four hd3 hg4)) (a83 he) (a13 hf3)
  · have hd3 := (x.prime (by linarith)).resolve_left hd2
    have hd9 := x.three hd2 (by linarith)
    rcases hf with hf2|hf3
    · have he := r.right Nat.prime_two hf2 hd2
      rcases le_or_gt 9 (4*h) with ht|ht
      · have : 9*g ≤ 2 := by nlinarith
        choose_step (a19 hd9) (a92 he) (a12 hf2)
      · choose_step (a13 hd3) (a32 he) (a12 hf2)
    · rcases le_or_gt (9*g) 2 with ht|ht
      · choose_step (a19 hd9) a31 (a13 hf3)
      · have : 1 ≤ 3*(g*h) := by nlinarith
        choose_step (a13 hd3) a21 (a23 hf3)

/-- 从 g,h,gh 三个倍数中选出一组指数改动很小的中间倍数。 -/
theorem short_steps (x : Den g d) (y : Den h e) (z : Den (g*h) f) : Plan g h d e f := by
  have r := related x y z
  rcases le_or_gt 1 (2*g) with hg|hg
  · rcases le_or_gt 1 (2*h) with hh|hh
    · exact both_large z r hg hh
    have z' : Den (h*g) f := by rwa [mul_comm]
    rcases le_or_gt g 2 with ht|ht
    · exact (middle y z' r.symm hh hg ht).swap
    · exact (opposite y z' r.symm hh ht).swap
  rcases le_or_gt 1 (2*h) with hh|hh
  · rcases le_or_gt h 2 with ht|ht
    · exact middle x z r hg hh ht
    · exact opposite x z r hg ht
  exact both_small x y z r hg hh

#print axioms short_steps

end GreatWave.ShortSteps
