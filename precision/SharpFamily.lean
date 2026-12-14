import Profile

/-!
同一族中的 3 不能改小。下面这个族在前三档的最小预算分别为 143、146、147，
从第四档起无解。这些数值只对指定的族取最小值。
-/

namespace GreatWave.ShortSteps.Sharp

def X : ℚ := 3^122 / 2^143
def Y : ℚ := 2^77 / 3^33
def NX : ℕ := 207207588231440
def NY : ℕ := 3883383
def NZ : ℕ := 5632664917794662327872

def Family := Profile.Has ⟨X,Y,NX,NY,NZ⟩

variable {a b c d k m n l r : ℕ} {g h : ℚ}

private theorem base (hb : 143 ≤ b) : Triple 1 b X Y NX NY NZ := by
  have z : X*Y = (3:ℚ)^89/2^66 := by norm_num [X,Y]
  constructor
  · exact ⟨budget_powers (p:=3) (q:=2) (a:=122) (c:=143) (by decide) (by decide) (by omega) hb,
      by norm_num [X],by norm_num [X,NX]⟩
  · exact ⟨budget_powers (p:=2) (q:=3) (a:=77) (c:=33) (by decide) (by decide) (by omega) (by omega),
      by norm_num [Y],by norm_num [Y,NY]⟩
  · rw [z]
    exact ⟨budget_powers (p:=3) (q:=2) (a:=89) (c:=66) (by decide) (by decide) (by omega) (by omega),
      by norm_num,by norm_num [NZ]⟩

private theorem first (hb : 143 ≤ b) : Family 1 b := by
  exact ⟨1,1,NX,NY,NZ,by simp,by simp,by simp,by simpa using base hb⟩

private theorem second (hb : 146 ≤ b) : Family 2 b := by
  refine ⟨3/8,1/3,NX/8*3,NY/3,NZ/8,by norm_num [NX],by norm_num [NY],by norm_num [NZ],?_⟩
  rw [show 3/8*X = (3:ℚ)^123/2^146 by norm_num [X],
    show 1/3*Y = (2:ℚ)^77/3^34 by norm_num [Y]]
  constructor
  · exact ⟨budget_powers (p:=3) (q:=2) (a:=123) (c:=146) (by decide) (by decide) (by omega) hb,
      by norm_num,by norm_num [NX]⟩
  · exact ⟨budget_powers (p:=2) (q:=3) (a:=77) (c:=34) (by decide) (by decide) (by omega) (by omega),
      by norm_num,by norm_num [NY]⟩
  · rw [show (3:ℚ)^123/2^146*(2^77/3^34) = 3^89/2^69 by norm_num]
    exact ⟨budget_powers (p:=3) (q:=2) (a:=89) (c:=69) (by decide) (by decide) (by omega) (by omega),
      by norm_num,by norm_num [NZ]⟩

private theorem third (hb : 147 ≤ b) : Family 3 b := by
  refine ⟨3/16,1/3,NX/16*3,NY/3,NZ/16,by norm_num [NX],by norm_num [NY],by norm_num [NZ],?_⟩
  rw [show 3/16*X = (3:ℚ)^123/2^147 by norm_num [X],
    show 1/3*Y = (2:ℚ)^77/3^34 by norm_num [Y]]
  constructor
  · exact ⟨budget_powers (p:=3) (q:=2) (a:=123) (c:=147) (by decide) (by decide) (by omega) hb,
      by norm_num,by norm_num [NX]⟩
  · exact ⟨budget_powers (p:=2) (q:=3) (a:=77) (c:=34) (by decide) (by decide) (by omega) (by omega),
      by norm_num,by norm_num [NY]⟩
  · rw [show (3:ℚ)^123/2^147*(2^77/3^34) = 3^89/2^70 by norm_num]
    exact ⟨budget_powers (p:=3) (q:=2) (a:=89) (c:=70) (by decide) (by decide) (by omega) (by omega),
      by norm_num,by norm_num [NZ]⟩

/-- NX 的最大 2、3 光滑因子为 16。 -/
private theorem integer_scale (x : Den g d) (em : g*NX=m) :
    ∃ r : ℕ, 0 < r ∧ g*16 = r := by
  have h := x.dvd em
  obtain ⟨a,ha⟩ := x.smooth
  have hc : d.Coprime 12950474264465 := Nat.Coprime.coprime_dvd_left ha
    ((by decide : Nat.Coprime 6 12950474264465).pow_left a)
  have hd : d ∣ 16 := hc.dvd_of_dvd_mul_right h
  obtain ⟨A,hA,_,eq⟩ := x.reduced
  obtain ⟨u,hu⟩ := hd
  have hp : 0 < u := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hu; omega)
  refine ⟨A*u,by positivity,?_⟩
  have hn : (16:ℚ) = d*u := by exact_mod_cast hu
  rw [hn,← mul_assoc,eq,Nat.cast_mul]

private theorem small_scale (x : Entry k b (g*X) m) (hg : 0 < g)
    (em : g*NX=m) (hr : g*16=r) : 2^k*r < 48 := by
  have he : 1/3 < |X-7*NX| := by norm_num [X,NX]
  have h := x.close
  rw [scaled_error hg em,← mul_assoc] at h
  have hh := lt_of_lt_of_le (mul_lt_mul_of_pos_left he (by positivity : 0 < (2:ℚ)^k*g)) h
  have : (2:ℚ)^k*r < 48 := by rw [← hr]; linarith
  exact_mod_cast this

/-- 第二档起，Y 的乘数小于 1。它的分母有 3，乘积的倍数 NZ 没有 3。 -/
private theorem three_dvd (hk : 2 ≤ k) (y : Entry k b (h*Y) n) (hy : Den h d)
    (en : h*NY=n) (el : (g*h)*NZ=l) (hr : g*16=r) : 3 ∣ r := by
  have ht : h < 1 := by
    have he : 1/4 < |Y-7*NY| := by norm_num [Y,NY]
    have hh := y.close
    rw [scaled_error hy.positive en,← mul_assoc] at hh
    have h2 : 4 ≤ (2:ℚ)^k := by
      exact_mod_cast (show 4 ≤ 2^k from Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    have hp := hy.positive
    have h3 := lt_of_lt_of_le (mul_lt_mul_of_pos_left he (by positivity : 0 < (2:ℚ)^k*h)) hh
    linarith [mul_le_mul_of_nonneg_right h2 hp.le]
  have hnd : ¬ 2 ∣ d := fun hd => (by decide : ¬ 2 ∣ NY) (dvd_trans hd (hy.dvd en))
  have hd := (hy.prime ht).resolve_left hnd
  obtain ⟨A,_,hc,eq⟩ := hy.reduced
  have h1 : r*A*NZ = d*(16*l) := by
    have : (r:ℚ)*A*NZ = (d:ℚ)*(16*l) := by rw [← hr,← eq,← el]; ring
    exact_mod_cast this
  have h2 : 3 ∣ r*A*NZ := by rw [h1]; exact dvd_mul_of_dvd_left hd _
  have h3 := (Nat.prime_three.dvd_mul.mp h2).resolve_right (by decide : ¬ 3 ∣ NZ)
  have ha := (Nat.Coprime.coprime_dvd_right hd hc).symm
  exact ha.dvd_of_dvd_mul_right h3

private theorem two_dvd {s : ℕ} (x : Budget b (g*X)) (hr : g*16=r)
    (hb : s+b ≤ 147) : 2^s ∣ r := by
  obtain ⟨A,D,_,_,_,hd,eq⟩ := x
  have h1 : r*3^122*D = A*2^147 := by
    have : (r:ℚ)*3^122*D = (A:ℚ)*2^147 := by
      rw [← hr,← eq]
      unfold X
      ring
    exact_mod_cast this
  have h2 : 2^147 ∣ r*3^122*6^b := by
    apply dvd_trans _ (Nat.mul_dvd_mul_left (r*3^122) hd)
    rw [h1]
    exact dvd_mul_left _ _
  rw [show 6 = 2*3 by decide,mul_pow,
    show r*3^122*(2^b*3^b) = (2^b*r)*3^(122+b) by rw [pow_add]; ring] at h2
  have hc := (by decide : Nat.Coprime 2 3).pow 147 (122+b)
  have h3 : 2^(b+s) ∣ 2^b*r :=
    dvd_trans (pow_dvd_pow _ (by omega : b+s ≤ 147)) (hc.dvd_of_dvd_mul_right h2)
  rw [pow_add] at h3
  exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h3

theorem family_exact (k b : ℕ) (hk : 0 < k) :
    Family k b ↔ (k=1 ∧ 143 ≤ b) ∨ (k=2 ∧ 146 ≤ b) ∨ (k=3 ∧ 147 ≤ b) := by
  constructor
  · rintro ⟨g,h,m,n,l,em,en,el,fam⟩
    have h0 := base (b:=143) (by decide)
    obtain ⟨d,hd⟩ := h0.first.budget.quotient fam.first.budget
    obtain ⟨e,he⟩ := h0.second.budget.quotient fam.second.budget
    obtain ⟨r,hp,hr⟩ := integer_scale hd em
    have h1 := small_scale fam.first hd.positive em hr
    by_cases ha : k=1
    · subst k
      left
      refine ⟨rfl,?_⟩
      by_contra! hno
      have : 32 ∣ r := two_dvd (s:=5) fam.first.budget hr (by omega)
      norm_num at h1
      omega
    have h3 := three_dvd (by omega) fam.second he en el hr
    right
    by_cases hb : k=2
    · subst k
      left
      refine ⟨rfl,?_⟩
      by_contra! hno
      have : 4 ∣ r := two_dvd (s:=2) fam.first.budget hr (by omega)
      norm_num at h1
      omega
    right
    have hc : k=3 := by
      by_contra! hno
      have hh : 16 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ k by omega)
      have := Nat.mul_le_mul_right r hh
      omega
    subst k
    refine ⟨rfl,?_⟩
    by_contra! hno
    have : 2 ∣ r := two_dvd (s:=1) fam.first.budget hr (by omega)
    norm_num at h1
    omega
  · rintro (⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩)
    · exact first hb
    · exact second hb
    · exact third hb

#print axioms family_exact

end GreatWave.ShortSteps.Sharp
