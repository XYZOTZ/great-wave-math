import Lifetime
import Lattice

/-!
从三张表取出两个大比值，约去两个编号的所有 2 和 3。由此把解族的精度判据
与原题联系起来。Estimate 只要求第一档的预算，再用有理数不等式估计最高精度。
-/

open ATG.Tensor
open GreatWave.Lattice

namespace GreatWave.ShortSteps

variable {k b A B i j m n l : ℕ} {x y z : ℚ}

private theorem large_entry (ha : 0 < A) (hb : 0 < B) (ha' : A ∣ 6^b) (hb' : B ∣ 6^b)
    (ht : 2^k*B ≤ A) (h : Pass (2^k) A B) :
    ∃ n : ℕ, Entry k b ((A:ℚ)/B) n := by
  obtain ⟨w,hw⟩ := h
  have hw' : w ≤ 0 := by
    by_contra! he
    have h1 := Nat.le_mul_of_pos_left ((A:ℤ)+B*(7*w)).natAbs (by positivity : 0 < 2^k)
    have h2 : (B:ℤ)*7 ≤ B*(7*w) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have he : w = -(w.natAbs:ℤ) := by omega
  have hp : 0 < (B:ℚ) := by positivity
  refine ⟨w.natAbs,⟨A,B,ha,hb,ha',hb',div_mul_cancel₀ _ hp.ne'⟩,?_,?_⟩
  · exact (le_div_iff₀ hp).mpr (by exact_mod_cast ht)
  · have hq : (2:ℚ)^k * |(A:ℚ)-7*w.natAbs*B| ≤ B := by
      have h' : (2:ℚ)^k * (((A:ℤ)+B*(7*w)).natAbs:ℚ) ≤ B := by exact_mod_cast hw
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,he] at h'
      push_cast at h'
      convert h' using 3
      rw [← Int.cast_natCast w.natAbs,Int.natCast_natAbs,Int.cast_abs]
      ring
    rw [div_sub' hp.ne',abs_div,abs_of_pos hp,← mul_div_assoc,div_le_iff₀ hp,one_mul]
    convert hq using 3
    ring

def Either (k b : ℕ) (x : ℚ) : Prop :=
  (∃ n, Entry k b x n) ∨ (∃ n, Entry k b x⁻¹ n)

private theorem hit_either (hk : 0 < k) (h : Hit k i j) (hi : i ≤ b) (hj : j ≤ b) :
    Either k b ((2:ℚ)^i/3^j) := by
  have h2 : 2^i ∣ 6^b := dvd_trans (pow_dvd_pow 2 hi) (pow_dvd_pow_of_dvd (by decide) b)
  have h3 : 3^j ∣ 6^b := dvd_trans (pow_dvd_pow 3 hj) (pow_dvd_pow_of_dvd (by decide) b)
  have ht := (hit_test hk h.1 h.2.1).mp h
  rcases Nat.le_total (2^i) (3^j) with hle|hle
  · rw [min_eq_left hle,max_eq_right hle] at ht
    right
    rw [inv_div]
    simpa using large_entry (by positivity) (by positivity) h3 h2 ht.1 ht.2
  · rw [min_eq_right hle,max_eq_left hle] at ht
    left
    simpa using large_entry (by positivity) (by positivity) h2 h3 ht.1 ht.2

def Three (k b : ℕ) := ∃ x y m n l, Triple k b x y m n l

private theorem compose (hx : Entry k b x m) (hy : Entry k b y n) (hz : Entry k b z⁻¹ l)
    (he : x*y*z = 1) : Three k b := by
  have h : x*y = z⁻¹ := eq_inv_of_mul_eq_one_left he
  exact ⟨x,y,m,n,l,hx,hy,by rwa [h]⟩

private theorem floor_three (hk : 0 < k) (hx : Entry k b x m) (hy : Entry k b y n)
    (hz : Entry k b z l) (he : x*y*z = 1) : False := by
  have ht : (1:ℚ) < 2^k := one_lt_pow₀ (by norm_num) hk.ne'
  have h1 := ht.trans_le hx.large
  have h2 := ht.trans_le hy.large
  have h3 := ht.trans_le hz.large
  exact (ne_of_gt (one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le h1 h2.le) h3.le)) he

private theorem assemble (hk : 0 < k) (hx : Either k b x) (hy : Either k b y)
    (hz : Either k b z) (he : x*y*z = 1) : Three k b := by
  have he' : x⁻¹*y⁻¹*z⁻¹ = 1 := by rw [← mul_inv,← mul_inv,he,inv_one]
  rcases hx with ⟨m,hx⟩|⟨m,hx⟩ <;> rcases hy with ⟨n,hy⟩|⟨n,hy⟩ <;>
    rcases hz with ⟨l,hz⟩|⟨l,hz⟩
  · exact (floor_three hk hx hy hz he).elim
  · exact compose hx hy hz he
  · exact compose hx hz hy (by rwa [mul_right_comm])
  · exact compose hy hz (by rwa [inv_inv] : Entry k b x⁻¹⁻¹ m) (by rw [mul_comm _ (x⁻¹),← mul_assoc]; exact he')
  · exact compose hy hz hx (by rw [mul_comm _ x,← mul_assoc]; exact he)
  · exact compose hx hz (by rwa [inv_inv] : Entry k b y⁻¹⁻¹ n) (by rwa [mul_right_comm])
  · exact compose hx hy (by rwa [inv_inv] : Entry k b z⁻¹⁻¹ l) he'
  · exact (floor_three hk hx hy hz he').elim

theorem three_iff (hk : 0 < k) : Within 2 2 6 7 k b 1 ↔ Three k b := by
  constructor
  · intro h
    obtain ⟨i,j,s,t,h1,h2,hu,hv,hw⟩ := within_triangle hk h
    have hw' := hit_either hk hw h1 h2
    have hi := hit_either (b:=b) hk hu (by omega) (by omega)
    have hj := hit_either (b:=b) hk hv (by omega) (by omega)
    have he : ((2:ℚ)^i/3^j)*((2:ℚ)^s/3^t) = 2^(i+s)/3^(j+t) := by
      rw [div_mul_div_comm,← pow_add,← pow_add]
    rw [← he] at hw'
    refine assemble hk hi hj (z:=(((2:ℚ)^i/3^j)*((2:ℚ)^s/3^t))⁻¹) ?_
      (mul_inv_cancel₀ (by positivity))
    unfold Either at hw' ⊢
    rw [inv_inv]
    exact hw'.symm
  · rintro ⟨_,_,_,_,_,h⟩
    exact h.within

#print axioms three_iff

private theorem strip (hm : 0 < m) :
    ∃ a n : ℕ, m = a*n ∧ Smooth a ∧ Nat.Coprime 6 n := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have aux (p : ℕ) (hp : 2 ≤ p) (hp' : p ∣ 6) (he : p ∣ m) :
        ∃ a n : ℕ, m = a*n ∧ Smooth a ∧ Nat.Coprime 6 n := by
      obtain ⟨c,hc⟩ := he
      have hcp : 0 < c := Nat.pos_of_mul_pos_left (hc ▸ hm : 0 < p*c)
      obtain ⟨a,n,h1,h2,h3⟩ := ih c (by rw [hc]; nlinarith) hcp
      exact ⟨p*a,n,by rw [hc,h1,mul_assoc],Smooth.mul ⟨1,by simpa using hp'⟩ h2,h3⟩
    by_cases h : 2 ∣ m
    · exact aux 2 le_rfl (by decide) h
    by_cases h' : 3 ∣ m
    · exact aux 3 (by decide) (by decide) h'
    exact ⟨1,m,by simp,⟨0,by decide⟩,(Nat.prime_two.coprime_iff_not_dvd.mpr h).mul_left
      (Nat.prime_three.coprime_iff_not_dvd.mpr h')⟩

private theorem Entry.mark (e : Entry k b x m) (hk : 0 < k) : 0 < m := by
  by_contra! hm
  have h : m = 0 := by omega
  have h1 := e.close
  rw [h,Nat.cast_zero,mul_zero,sub_zero,abs_of_pos e.budget.pos] at h1
  have ht : (1:ℚ) < 2^k := one_lt_pow₀ (by norm_num) hk.ne'
  exact (one_lt_mul_of_lt_of_le ht (ht.le.trans e.large)).not_ge h1

private theorem Budget.divide (h : Budget b x) (hi : Smooth i) :
    ∃ c, Budget c (x/i) := by
  have hip := hi.pos
  obtain ⟨a,ha⟩ := hi
  have he : Budget a ((i:ℚ)⁻¹) := ⟨1,i,by decide,hip,one_dvd _,ha,inv_mul_cancel₀ (by positivity)⟩
  exact ⟨b+a,by rw [div_eq_mul_inv]; exact h.mul he⟩

theorem Triple.normalize (h : Triple k b x y m n l) (hk : 0 < k) :
    ∃ p d, Basis p d ∧ p.Has k b := by
  obtain ⟨i,r,rfl,hi,hr⟩ := strip (h.first.mark hk)
  obtain ⟨j,s,rfl,hj,hs⟩ := strip (h.second.mark hk)
  have hip := hi.pos
  have hjp := hj.pos
  obtain ⟨w,d,t,hw,hc,h1,h2⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left l (Nat.mul_pos hip hjp))
  have hd : Smooth d := (hi.mul hj).of_dvd (by rw [h1]; exact dvd_mul_right ..)
  let p : Profile := ⟨x/i,y/j,r,s,(l:ℚ)/(i*j)⟩
  refine ⟨p,d,⟨h.first.budget.divide hi,h.second.budget.divide hj,hr,hs,hd,t,?_,hc⟩,
    i,j,i*r,j*s,l,by simp [p],by simp [p],?_,?_⟩
  · have hp := hd.pos
    change (d:ℚ)*(l/(i*j)) = t
    rw [← Nat.cast_mul,h1,h2]
    push_cast
    field_simp
  · exact mul_div_cancel₀ _ (by positivity)
  · change Triple k b (i*(x/i)) (j*(y/j)) _ _ _
    rwa [mul_div_cancel₀ _ (by positivity),mul_div_cancel₀ _ (by positivity)]

theorem normalized_iff (hk : 0 < k) :
    Within 2 2 6 7 k b 1 ↔ ∃ p d, Basis p d ∧ p.Has k b := by
  rw [three_iff hk]
  constructor
  · rintro ⟨_,_,_,_,_,h⟩
    exact h.normalize hk
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,h⟩
    exact ⟨_,_,_,_,_,h⟩

def Estimate (k b : ℕ) : Prop :=
  ∃ p d, Basis p d ∧ p.Has 1 b ∧ Room p d k

theorem estimate_of_within (hk : 0 < k) (sol : Within 2 2 6 7 k b 1) : Estimate k b := by
  obtain ⟨p,d,hp,h⟩ := (normalized_iff hk).mp sol
  exact ⟨p,d,hp,h.mono hk le_rfl,hp.necessary h⟩

theorem within_of_estimate (est : Estimate (k+3) b) :
    Within 2 2 6 7 (k+1) (b+3*k) 1 := by
  obtain ⟨p,d,hp,h1,h2⟩ := est
  exact (hp.budget h1 h2).within

#print axioms normalized_iff
#print axioms estimate_of_within
#print axioms within_of_estimate

end GreatWave.ShortSteps
