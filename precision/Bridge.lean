import Tables
import ShortSteps

/-!
模数 7 的三人问题。一个解若沿同一组倍数的比例还能多满足两位精度，
则多满足一位精度时，公共分母指数至多增加 3。
-/

open ATG.Tensor
open GreatWave.NearMinimum (Valid scaled_table)

namespace GreatWave.ShortSteps

/-- 比值和倒数都能用 6^b 作分母。 -/
def Budget (b : ℕ) (x : ℚ) : Prop :=
  ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a ∣ 6^b ∧ d ∣ 6^b ∧ x*d = a

structure Entry (k b : ℕ) (x : ℚ) (n : ℕ) : Prop where
  budget : Budget b x
  large : (2:ℚ)^k ≤ x
  close : (2:ℚ)^k * |x - 7*n| ≤ 1

structure Triple (k b : ℕ) (x y : ℚ) (m n l : ℕ) : Prop where
  first : Entry k b x m
  second : Entry k b y n
  product : Entry k b (x*y) l

variable {k b c d m n l a : ℕ} {x y g h u v : ℚ}

theorem Budget.mul (hx : Budget b x) (hy : Budget c y) : Budget (b+c) (x*y) := by
  obtain ⟨a,d,ha,hd,ha',hd',e⟩ := hx
  obtain ⟨r,s,hr,hs,hr',hs',f⟩ := hy
  refine ⟨a*r,d*s,by positivity,by positivity,?_,?_,?_⟩
  · rw [pow_add]
    exact Nat.mul_dvd_mul ha' hr'
  · rw [pow_add]
    exact Nat.mul_dvd_mul hd' hs'
  · push_cast
    rw [mul_mul_mul_comm,e,f]

theorem Budget.pos (p : Budget b x) : 0 < x := by
  obtain ⟨a,d,ha,hd,_,_,he⟩ := p
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℚ) ≤ d)
  rw [zero_mul,he]
  exact_mod_cast ha

/-- 两个预算内的正比值之商，分母仍只含有 2 和 3。 -/
theorem Budget.quotient (p : Budget b x) (q : Budget c (g*x)) : ∃ d, Den g d := by
  obtain ⟨a,d,ha,hd,ha',_,ex⟩ := p
  obtain ⟨r,s,hr,hs,_,hs',ey⟩ := q
  obtain ⟨w,A,D,hw,hc,hm,hn⟩ := Nat.exists_coprime'
    (Nat.gcd_pos_of_pos_right (r*d) (Nat.mul_pos ha hs))
  have hA : 0 < A := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,zero_mul] at hm
    exact (Nat.mul_pos hr hd).ne' hm)
  refine ⟨D,⟨A,hA,hc,?_⟩,b+c,?_⟩
  · apply mul_right_cancel₀ (by positivity : (w:ℚ) ≠ 0)
    have hc1 : (r:ℚ)*d = (A:ℚ)*w := by exact_mod_cast hm
    have hc2 : (a:ℚ)*s = (D:ℚ)*w := by exact_mod_cast hn
    rw [mul_assoc,← hc2,← hc1,← ex,← ey]
    ring
  · rw [pow_add]
    exact dvd_trans (show D ∣ a*s by rw [hn]; exact dvd_mul_right _ _) (Nat.mul_dvd_mul ha' hs')

theorem Den.dvd (x : Den g d) (eq : g*m = n) : d ∣ m := by
  obtain ⟨a,_,ha,hea⟩ := x.reduced
  have h1 : a*m = d*n := by
    have : (a:ℚ)*m = (d:ℚ)*n := by rw [← hea,← eq]; ring
    exact_mod_cast this
  apply ha.symm.dvd_of_dvd_mul_left
  rw [h1]
  exact dvd_mul_right _ _

theorem Allowed.budget (x : Allowed d u) : Budget 3 u := by
  obtain ⟨a,b,c,e,ha,hb,hc,he,_,eq⟩ := x
  refine ⟨2^a*3^b,2^c*3^e,by positivity,by positivity,?_,?_,by push_cast; exact eq⟩
  · rw [show 6 = 2*3 by decide,mul_pow]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ ha) (pow_dvd_pow _ (by omega))
  · rw [show 6 = 2*3 by decide,mul_pow]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hc) (pow_dvd_pow _ (by omega))

private theorem Allowed.label (x : Allowed d u) (hd : d ∣ m) : ∃ r : ℕ, u*m = r := by
  obtain ⟨a,b,c,e,_,_,_,_,hf,eq⟩ := x
  obtain ⟨w,hw⟩ := dvd_trans hf hd
  refine ⟨2^a*3^b*w,?_⟩
  rw [hw]
  push_cast
  rw [← mul_assoc,eq]

private theorem Entry.enough (early : Entry k b x m) (late : Entry (k+2) c (g*x) n)
    (hu : Enough g u) : (2:ℚ)^(k+1) ≤ u*x := by
  have h := early.large
  have h' := late.large
  rw [pow_succ]
  rw [pow_add] at h'
  rcases hu with h1|h1
  · linarith [mul_le_mul_of_nonneg_right h1 early.budget.pos.le]
  · linarith [mul_le_mul_of_nonneg_right h1 early.budget.pos.le]

theorem scaled_error (hg : 0 < g) (he : g*m = n) :
    |g*x - 7*n| = g * |x - 7*m| := by
  rw [show g*x - 7*n = g*(x-7*m) by rw [← he]; ring,abs_mul,abs_of_pos hg]

private theorem Entry.between (early : Entry k b x m) (late : Entry (k+2) c (g*x) n)
    (den : Den g d) (he : g*m = n) (hu : Allowed d u) (hs : Small g u)
    (hl : (2:ℚ)^(k+1) ≤ u*x) :
    ∃ a : ℕ, u*m = a ∧ Entry (k+1) (b+3) (u*x) a := by
  obtain ⟨a,ha⟩ := hu.label (den.dvd he)
  have hb := early.budget.mul hu.budget
  rw [mul_comm x] at hb
  refine ⟨a,ha,hb,hl,?_⟩
  rw [scaled_error hu.budget.pos ha,pow_succ]
  have hx := early.close
  have hy := late.close
  rw [scaled_error den.positive he,pow_add] at hy
  have h0 : 0 ≤ (2:ℚ)^k * |x - 7*m| := by positivity
  rcases hs with h1|h1
  · linarith [mul_le_mul_of_nonneg_right h1 h0]
  · linarith [mul_le_mul_of_nonneg_right h1 h0]

/-- 保留三个比值与各自最近倍数的比例。新解仍在同一族中。 -/
theorem interpolate {m' n' l' : ℕ} (early : Triple k b x y m n l)
    (late : Triple (k+2) c (g*x) (h*y) m' n' l')
    (ex : g*m = m') (ey : h*n = n') (ez : (g*h)*l = l') :
    ∃ (u v : ℚ) (i j s : ℕ), u*m = i ∧ v*n = j ∧ (u*v)*l = s ∧
      Triple (k+1) (b+3) (u*x) (v*y) i j s := by
  have z := late.product
  rw [mul_mul_mul_comm g x h y] at z
  obtain ⟨d,hd⟩ := early.first.budget.quotient late.first.budget
  obtain ⟨e,he⟩ := early.second.budget.quotient late.second.budget
  obtain ⟨f,hf⟩ := early.product.budget.quotient z.budget
  obtain ⟨u,v,au,av,aw,x1,x2,y1,y2,w⟩ := short_steps hd he hf
  have hx := early.first.enough late.first x1
  have hy := early.second.enough late.second y1
  have hz : (2:ℚ)^(k+1) ≤ (u*v)*(x*y) := by
    rw [mul_mul_mul_comm u v x y]
    have ht : (1:ℚ) ≤ 2^(k+1) := one_le_pow₀ (by norm_num)
    exact hx.trans (le_mul_of_one_le_right (by linarith) (ht.trans hy))
  obtain ⟨i,hi,hu⟩ := early.first.between late.first hd ex au x2 hx
  obtain ⟨j,hj,hv⟩ := early.second.between late.second he ey av y2 hy
  obtain ⟨s,hs,hw⟩ := early.product.between z hf ez aw w hz
  rw [mul_mul_mul_comm u v x y] at hw
  exact ⟨u,v,i,j,s,hi,hj,hs,hu,hv,hw⟩

#print axioms interpolate

private theorem Budget.scaled (r : Budget b x) :
    ∃ X I : ℕ, (X:ℚ) = ((6^b:ℕ):ℚ)*x ∧ (I:ℚ)*x = ((6^b:ℕ):ℚ) := by
  obtain ⟨a,d,_,_,⟨i,hi⟩,⟨j,hj⟩,e⟩ := r
  refine ⟨a*j,d*i,?_,?_⟩
  · rw [hj,Nat.cast_mul,Nat.cast_mul,← e]
    ring
  · rw [hi,Nat.cast_mul,Nat.cast_mul,← e]
    ring

private theorem Entry.scaled (r : Entry k b x m) :
    ∃ X I : ℕ, 0 < X ∧ (X:ℚ) = ((6^b:ℕ):ℚ)*x ∧ I*X = 6^b * 6^b ∧
      Valid (2^k) (6^b) X ∧ Valid (2^k) (6^b) I := by
  obtain ⟨X,I,hx,hi⟩ := r.budget.scaled
  have hp := r.budget.pos
  refine ⟨X,I,?_,hx,?_,?_,?_⟩
  · have : (0:ℚ) < X := by rw [hx]; positivity
    exact_mod_cast this
  · have : (I:ℚ)*X = ((6^b:ℕ):ℚ)*((6^b:ℕ):ℚ) := by
      rw [hx,mul_left_comm,hi]
    exact_mod_cast this
  · refine ⟨-(m:ℤ),?_⟩
    let z : ℤ := (X:ℤ) + (6^b:ℕ)*(7 * -(m:ℤ))
    have h : (z:ℚ) = ((6^b:ℕ):ℚ)*(x - 7*m) := by
      unfold z
      rw [Int.cast_add,Int.cast_natCast,hx]
      push_cast
      ring
    have he : (2:ℚ)^k * (z.natAbs:ℚ) ≤ ((6^b:ℕ):ℚ) := by
      rw [Nat.cast_natAbs,Int.cast_abs,h,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((6^b:ℕ):ℚ)),
        mul_left_comm]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left r.close
        (by positivity : 0 ≤ ((6^b:ℕ):ℚ))
    change 2^k*z.natAbs ≤ 6^b
    exact_mod_cast he
  · refine ⟨0,?_⟩
    simp only [mul_zero,add_zero,Int.natAbs_natCast]
    have e := mul_le_mul_of_nonneg_left r.large (by positivity : 0 ≤ (I:ℚ))
    rw [hi,mul_comm] at e
    exact_mod_cast e

theorem Triple.within (r : Triple k b x y m n l) : Within 2 2 6 7 k b 1 := by
  obtain ⟨X,I,px,hx,hi,vx,vi⟩ := r.first.scaled
  obtain ⟨Y,J,py,hy,hj,vy,vj⟩ := r.second.scaled
  obtain ⟨Z,L,_,hz,hl,vz,vl⟩ := r.product.scaled
  refine scaled_table px py vx vy vz vi vj vl ?_ hi hj hl
  have : (X:ℚ)*Y = ((6^b:ℕ):ℚ)*Z := by rw [hx,hy,hz]; ring
  exact_mod_cast this

/-- 若同一族在两档后仍有解，则下一档的原始三张表至多多用三个分母指数。 -/
theorem budget_step {m' n' l' : ℕ} (early : Triple k b x y m n l)
    (late : Triple (k+2) c (g*x) (h*y) m' n' l')
    (ex : g*m = m') (ey : h*n = n') (ez : (g*h)*l = l') :
    Within 2 2 6 7 (k+1) (b+3) 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,r⟩ := interpolate early late ex ey ez
  exact r.within

#print axioms budget_step

theorem budget_powers {a c p q : ℕ} (hp : p ∣ 6) (hq : q ∣ 6)
    (ha : a ≤ b) (hc : c ≤ b) : Budget b ((p:ℚ)^a/q^c) := by
  have h1 := Nat.pos_of_dvd_of_pos hp (by decide : 0 < 6)
  have h2 := Nat.pos_of_dvd_of_pos hq (by decide : 0 < 6)
  refine ⟨p^a,q^c,by positivity,by positivity,
    dvd_trans (pow_dvd_pow p ha) (pow_dvd_pow_of_dvd hp b),
    dvd_trans (pow_dvd_pow q hc) (pow_dvd_pow_of_dvd hq b),?_⟩
  push_cast
  rw [div_mul_cancel₀ _ (by positivity)]

theorem integral_ratio {i : ℕ} (old : Budget i x) (new : Budget b (g*x))
    (hn : Nat.Coprime 6 n) (he : g*n = m) : ∃ a : ℕ, 0 < a ∧ g = a := by
  obtain ⟨d,den⟩ := old.quotient new
  have hd := den.dvd he
  obtain ⟨c,hc⟩ := den.smooth
  have hdn : d.Coprime n := Nat.Coprime.coprime_dvd_left hc (hn.pow_left c)
  obtain ⟨a,ha,_,h⟩ := den.reduced
  rw [hdn.eq_one_of_dvd hd,Nat.cast_one,mul_one] at h
  exact ⟨a,ha,h⟩

end GreatWave.ShortSteps
