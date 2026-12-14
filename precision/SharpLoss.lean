import Lifetime
import Terminal

/-!
对每个小于界值的有理常数 C，构造放宽后能达到 C·2^k 而在原解族中达不到
2^k 的例子。分别处理 D 的最小素因子为 2 和 3 的情形，以及 D=1 的情形。
-/

open GreatWave.ShortSteps.Terminal

namespace GreatWave.ShortSteps

def Miss (d : ℕ) (C : ℚ) (k : ℕ) : Prop :=
  ∃ p, Basis p d ∧ RoomAt p d (C*2^k) ∧ ∀ b, ¬ p.Has k b

variable {d p k b i j a n m l : ℕ} {C r s x y z u T : ℚ}

private structure Band (T C r : ℚ) (a : ℕ) (x : ℚ) (n : ℕ) : Prop where
  size : C*T ≤ r*x
  fine : C*T * (r*|x-7*n|) ≤ 1
  edge : 1 < T * (a*|x-7*n|)

private theorem band_open (hT : 0 < T) (hC : 1 ≤ C) (hr : 1 ≤ r) (ht : C*r < a)
    (n : ℕ) (hn : C*T < 7*n) :
    ∃ L H : ℚ, 7*n < L ∧ L < H ∧ ∀ z : ℚ, L < z → z < H → Band T C r a z n := by
  have hp : 0 < C := by linarith
  have hr' : 0 < r := by linarith
  have he : C*T*r < T*a := by linarith [mul_lt_mul_of_pos_left ht hT]
  have hp' : 0 < T*a := lt_trans (by positivity) he
  refine ⟨7*n+1/(T*a),7*n+1/(C*T*r),by linarith [one_div_pos.mpr hp'],?_,?_⟩
  · linarith [one_div_lt_one_div_of_lt (by positivity) he]
  intro z hz hz'
  have htt : 0 < z-7*n := by linarith [one_div_pos.mpr hp']
  have hz0 : 0 < z := by linarith
  constructor
  · linarith [le_mul_of_one_le_left hz0.le hr]
  · rw [abs_of_pos htt,← mul_assoc,mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < C*T*r)).mp (by linarith)).le
  · rw [abs_of_pos htt,← mul_assoc,mul_comm]
    exact (div_lt_iff₀ hp').mp (by linarith)

private theorem below (h : Band T C r a x n) (hT : 0 < T)
    (hi : T * (i*|x-7*n|) ≤ 1) : i < a := by
  by_contra! hg
  have he := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hg : (a:ℚ) ≤ i) (abs_nonneg (x-7*n))) hT.le
  exact h.edge.not_ge (he.trans hi)

private theorem basis_pair (hd : Smooth d) (cn : Nat.Coprime 6 n) (cm : Nat.Coprime 6 m)
    (cl : Nat.Coprime 6 l) (i j a b : ℕ) : Basis ⟨X i j,Y a b,n,m,(l:ℚ)/d⟩ d := by
  obtain ⟨k,hk⟩ := hd
  have hdp := Nat.pos_of_dvd_of_pos hk (by positivity)
  refine ⟨⟨i+j,?_⟩,⟨a+b,?_⟩,cn,cm,⟨k,hk⟩,l,mul_div_cancel₀ _ (by positivity),
    Nat.Coprime.coprime_dvd_left hk (cl.pow_left k)⟩
  · exact budget_powers (p:=2) (q:=3) (a:=i) (c:=j) (by decide) (by decide) (by omega) (by omega)
  · exact budget_powers (p:=3) (q:=2) (a:=a) (c:=b) (by decide) (by decide) (by omega) (by omega)

/-- 当 D 有最小素因子 p，任何严格小于 √p 的有理数都不能保证达到原精度。 -/
private theorem miss_prime (hd : Smooth d) (hp : p ≤ d)
    (factor : ∀ i, 0 < i → i < p → Nat.Coprime d i)
    (hC : 1 ≤ C) (hc : C^2 < p) (k : ℕ) : Miss d C k := by
  have hc' : 0 < C := by linarith
  obtain ⟨r,hr,hR⟩ := exists_between (show C < (p:ℚ)/C by
    rw [lt_div_iff₀ hc',← sq]; exact hc)
  have hr' := hC.trans hr.le
  have hrp := hc'.trans hr
  have hc1 : C*r < p := by linarith [(lt_div_iff₀ hc').mp hR]
  have hdp := hd.pos
  let s : ℚ := d/r
  have eq : r*s = d := mul_div_cancel₀ _ hrp.ne'
  have hs : 1 ≤ s := (one_le_div hrp).mpr
    ((le_mul_of_one_le_left hrp.le hC).trans (hc1.le.trans (by exact_mod_cast hp)))
  have hc2 : C*s < d := (mul_lt_mul_of_pos_right hr (show 0 < s by linarith)).trans_eq eq
  have ht : 0 < (2:ℚ)^k := by positivity
  have hK : 1 ≤ C*2^k := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num))
  have hF : 1 ≤ (d:ℚ) := by exact_mod_cast hdp
  obtain ⟨i,j,a,b,n,m,l,_,_,_,_,cn,cm,cl,hx,hy,hz⟩ :=
    choose_pair 0 0 hK hF (band_open ht hC hr' hc1) (band_open ht hC hs hc2)
  have h := basis_pair hd cn cm cl i j a b
  refine ⟨_,h,⟨r,s,hr',hs,eq.ge,hx.size,hy.size,hx.fine,hy.fine,?_⟩,?_⟩
  · change C*2^k * (r*s*|X i j*Y a b-7*(l/(d:ℚ))|) ≤ 1
    rw [eq,← abs_of_pos (by positivity : 0 < (d:ℚ)),← abs_mul]
    convert hz using 3
    rw [abs_of_pos (by positivity : 0 < (d:ℚ))]
    field_simp
  · intro t sol
    obtain ⟨u,v,hu,hv,hdv,_,_,ex,ey,_⟩ := h.scales sol
    have h1 := factor u hu (below hx ht ex)
    exact (below hy ht ey).not_ge (Nat.le_of_dvd hv (h1.dvd_of_dvd_mul_left hdv))

theorem miss_even (hd : Smooth d) (he : 2 ∣ d)
    (hC : 1 ≤ C) (hc : C^2 < 2) (k : ℕ) : Miss d C k := by
  refine miss_prime hd (Nat.le_of_dvd hd.pos he) ?_ hC (by norm_num; exact hc) k
  intro i hi h
  rw [show i = 1 by omega]
  simp

theorem miss_odd (hd : Smooth d) (h1 : 1 < d) (he : ¬ 2 ∣ d)
    (hC : 1 ≤ C) (hc : C^2 < 3) (k : ℕ) : Miss d C k := by
  refine miss_prime hd (p:=3) (by omega) ?_ hC (by norm_num; exact hc) k
  intro i hi h
  rcases show i = 1 ∨ i = 2 by omega with rfl|rfl
  · simp
  · exact (Nat.prime_two.coprime_iff_not_dvd.mpr he).symm

#print axioms miss_even
#print axioms miss_odd

private theorem small_increase (hC : 1 ≤ C) (hc : C^3 < 4) :
    ∃ r : ℚ, C < r ∧ C*(r*r) < 4 := by
  have hC2 : C < 2 := by
    by_contra! h
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 2) h 3]
  obtain ⟨r,h1,h2⟩ := exists_between
    (lt_min hC2 (show C < C+(4-C^3)/8 by linarith))
  have h3 := h2.trans_le (min_le_left ..)
  have h4 := h2.trans_le (min_le_right ..)
  have h5 : C*(r+C) < 8 := by nlinarith
  exact ⟨r,h1,by linarith [mul_lt_mul_of_pos_right h5 (sub_pos.mpr h1)]⟩

private theorem place_mark (hC : 1 ≤ C) (hr : C < r) (hc : C*(r*r) < 4) (N : ℕ) :
    ∃ k n : ℕ, N ≤ k ∧ Nat.Coprime 6 n ∧ C*2^k < r*(7*n) ∧ 7*(n:ℚ)+1 < 2^k ∧
      C*(r*r)*(14*n+1) < 56*n := by
  have hp : 0 < C := by linarith
  have hr' := hp.trans hr
  have hgap : 0 < 4-C*(r*r) := by linarith
  let A := 4/(4-C*(r*r))
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt
    ((A+51)*r/(r-C)) (by norm_num : (1:ℚ)<2)
  let k := N+t
  have ht' := ht.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show t ≤ k by unfold k; omega))
  have h : C*2^k/r + A + 50 < 2^k-1 := by
    have := (div_lt_iff₀ (sub_pos.mpr hr)).mp ht'
    have hh := (div_lt_iff₀ hr').mpr (show C*2^k < (2^k-1-A-50)*r by linarith)
    linarith
  obtain ⟨n,hn,hl,hu⟩ := contains_multiple (by positivity) h
  have he : A < 7*n := by linarith [show 0 < C*2^k/r by positivity]
  have he' := (div_lt_iff₀ hgap).mp he
  refine ⟨k,n,by unfold k; omega,hn,?_,by linarith,by linarith⟩
  linarith [(div_lt_iff₀ hr').mp (show C*2^k/r < 7*n by linarith)]

private theorem place_ratio (hT : 1 ≤ T) (hC : 1 ≤ C) (hr : C < r)
    (ht : C*T < r*(7*n)) (hn : 7*(n:ℚ)+1 < T) (hc : C*(r*r)*(14*n+1) < 56*n) :
    ∃ i j : ℕ, X i j < T ∧ C*T ≤ r*X i j ∧ C*T*(r*|X i j-7*n|) ≤ 1 ∧
      C*T*((r*r)*|X i j*X i j-7*↑(7*n*n:ℕ)|) ≤ 1 ∧
      1 < T*(4*|X i j*X i j-7*↑(7*n*n:ℕ)|) := by
  have hp : 0 < C := by linarith
  have hr' : 0 < r := by linarith
  have ht' : 0 < T := by linarith
  have hn0 : (0:ℚ) < n := by
    by_contra! hx
    linarith [mul_nonpos_of_nonneg_of_nonpos hr'.le hx, mul_pos hp ht']
  let D := C*T*(r*r)*(14*n+1)
  have hd : 0 < D := by unfold D; positivity
  have hd1 : C*T*r ≤ D := by
    have h1 : 1 ≤ r*(14*(n:ℚ)+1) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    unfold D
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ C*T*r) h1]
  have hd2 : 1 ≤ D :=
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hT)
      (by linarith : 1 ≤ r)).trans hd1
  have hd3 : D < 56*T*n := by unfold D; linarith [mul_lt_mul_of_pos_right hc ht']
  have hl : 7*n + 1/(56*T*n) < 7*n + 1/D :=
    add_lt_add_right (one_div_lt_one_div_of_lt hd hd3) _
  obtain ⟨i,j,_,_,h1,h2⟩ := dense_powers (by decide : 1 < 2) (by decide : 1 < 3)
    (by decide) (by positivity) hl 0
  let z := X i j
  change 7*n+1/(56*T*n) < z at h1
  change z < 7*n+1/D at h2
  have hz0 : 0 < z-7*n := by linarith [show 0 < 1/(56*T*n) by positivity]
  have hz1 : z-7*n < 1 := by linarith [(div_le_one hd).mpr hd2]
  have h3 := (div_lt_iff₀ (by positivity : 0 < 56*T*n)).mp
    (show 1/(56*T*n) < z-7*n by linarith)
  have h4 := (lt_div_iff₀ hd).mp (show z-7*n < 1/D by linarith)
  have he : X i j*X i j - 7*↑(7*n*n:ℕ) = (z-7*n)*(z+7*n) := by
    unfold z
    push_cast
    ring
  have hpos : 0 < z+7*n := by linarith
  refine ⟨i,j,show z < T by linarith,?_,?_,?_⟩
  · change C*T ≤ r*z
    linarith [mul_pos hr' hz0]
  · rw [abs_of_pos (show 0 < X i j-7*n from hz0)]
    change C*T*(r*(z-7*n)) ≤ 1
    linarith [mul_le_mul_of_nonneg_right hd1 hz0.le]
  · rw [he,abs_of_pos (mul_pos hz0 hpos)]
    unfold D at h4
    have h5 := mul_le_mul_of_nonneg_left
      (show z+7*n ≤ 14*n+1 by linarith) (show 0 ≤ C*T*(r*r)*(z-7*n) by positivity)
    have h6 := mul_le_mul_of_nonneg_left
      (show 14*n ≤ z+7*n by linarith) (show 0 ≤ T*(z-7*n) by positivity)
    constructor <;> linarith

theorem miss_free (hC : 1 ≤ C) (hc : C^3 < 4) (N : ℕ) :
    ∃ k ≥ N, Miss 1 C k := by
  obtain ⟨r,hr,hc⟩ := small_increase hC hc
  obtain ⟨k,n,hN,cn,h1,h2,h3⟩ := place_mark hC hr hc N
  have ht : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
  obtain ⟨i,j,hx,hl,he,hu,hv⟩ := place_ratio ht hC hr h1 h2 h3
  let p : Profile := ⟨X i j,X i j,n,n,↑(7*n*n:ℕ)⟩
  have hb : ∃ b, Budget b (X i j) :=
    ⟨i+j,budget_powers (p:=2) (q:=3) (a:=i) (c:=j) (by decide) (by decide) (by omega) (by omega)⟩
  have h : Basis p 1 := ⟨hb,hb,cn,cn,⟨0,by decide⟩,7*n*n,by simp [p],by simp⟩
  have hr' := hC.trans hr.le
  refine ⟨k,hN,p,h,⟨r,r,hr',hr',by simpa using one_le_mul_of_one_le_of_one_le hr' hr',
    hl,hl,he,he,hu⟩,?_⟩
  intro b sol
  obtain ⟨a,c,ha,hc,_,xa,xc,_,_,hz⟩ := h.scales sol
  have hmin (m : ℕ) (hm : 0 < m) (hmx : (2:ℚ)^k ≤ m*p.X) : 2 ≤ m := by
    by_contra! h'
    rw [show m = 1 by omega,Nat.cast_one,one_mul] at hmx
    exact hx.not_ge hmx
  have h4 : (4:ℚ) ≤ a*c := by exact_mod_cast Nat.mul_le_mul (hmin _ ha xa) (hmin _ hc xc)
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4
    (abs_nonneg (p.X*p.Y-7*p.NZ))) (by positivity : (0:ℚ) ≤ 2^k)
  exact hv.not_ge (h5.trans hz)

#print axioms miss_free

end GreatWave.ShortSteps
