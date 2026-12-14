import Tables

/-!
三人各选 0 或 1，模 7。原题的一项表示等价于正整数格点中三个合格点
(i,j)、(s,t)、(i+s,j+t) 的存在，所需预算就是最后一点的最大坐标。
-/

open ATG.Tensor
open GreatWave.NearMinimum (Near reduced_powers six_entries)

namespace GreatWave.Lattice

/-- 有理数 A/B 离 7 的整数倍至多 1/Q。 -/
def Pass (Q A B : ℕ) : Prop :=
  ∃ n : ℤ, Q * ((A:ℤ) + (B:ℤ)*(7*n)).natAbs ≤ B

/-- 两个方向都要合格，避免预先指定 2^i 与 3^j 谁更大。 -/
def Hit (k i j : ℕ) : Prop :=
  0 < i ∧ 0 < j ∧ Pass (2^k) (2^i) (3^j) ∧ Pass (2^k) (3^j) (2^i)

def Triangle (k b : ℕ) : Prop :=
  ∃ i j s t : ℕ, i+s ≤ b ∧ j+t ≤ b ∧ Hit k i j ∧ Hit k s t ∧ Hit k (i+s) (j+t)

variable {Q D A B C X Y b k i j : ℕ}

theorem Pass.scale (h : Pass Q A D) (hd : 0 < D) (hxy : A*Y = X*D) : Pass Q X Y := by
  obtain ⟨n,hn⟩ := h
  have eq : ((X:ℤ)+Y*(7*n))*D = ((A:ℤ)+D*(7*n))*Y := by
    have h' : (A:ℤ)*Y = (X:ℤ)*D := by exact_mod_cast hxy
    rw [add_mul,add_mul,h']
    ring
  refine ⟨n,?_⟩
  apply Nat.le_of_mul_le_mul_right _ hd
  rw [Nat.mul_assoc,← Int.natAbs_natCast D,← Int.natAbs_mul,eq,Int.natAbs_mul,
    Int.natAbs_natCast,Int.natAbs_natCast,← Nat.mul_assoc,Nat.mul_comm Y D]
  exact Nat.mul_le_mul_right Y hn

theorem Pass.near (h : Pass Q A D) (hd : A ∣ 6^b) : Near Q A D := by
  obtain ⟨n,hn⟩ := h
  refine ⟨(A:ℤ)+D*(7*n),?_,Int.natAbs_pos.mpr ?_,hn⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨n,by ring⟩
  · intro hz
    have h7 : (7:ℤ) ∣ A := by
      refine ⟨-((D:ℤ)*n),?_⟩
      rw [show (A:ℤ) = -((D:ℤ)*(7*n)) by omega]
      ring
    have hd7 : 7 ∣ 6^b := dvd_trans (by exact_mod_cast h7 : 7 ∣ A) hd
    exact (by decide : (7:ℕ) ≠ 1)
      (((by decide : Nat.Coprime 7 6).pow_right b).eq_one_of_dvd hd7)

/-- 小于等于 1 的一侧必须靠近零。 -/
theorem pass_small (hQ : 2 ≤ Q) (hab : A ≤ B) (hb : 0 < B) : Pass Q A B ↔ Q*A ≤ B := by
  constructor
  · rintro ⟨n,hn⟩
    have h0 := Nat.mul_le_mul_right ((A:ℤ)+B*(7*n)).natAbs hQ
    have hn0 : n = 0 := by
      rcases lt_trichotomy n 0 with h|h|h
      · have : (B:ℤ)*(7*n) ≤ (B:ℤ)*(-7) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · exact h
      · have : (B:ℤ)*7 ≤ (B:ℤ)*(7*n) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    simpa [hn0] using hn
  · exact fun h ↦ ⟨0,by simpa⟩

theorem hit_test (hk : 0 < k) (hi : 0 < i) (hj : 0 < j) :
    Hit k i j ↔
    2^k * min (2^i) (3^j) ≤ max (2^i) (3^j) ∧
    Pass (2^k) (max (2^i) (3^j)) (min (2^i) (3^j)) := by
  have hq : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  rcases Nat.le_total (2^i) (3^j) with h|h
  · rw [Hit,min_eq_left h,max_eq_right h,pass_small hq h (by positivity)]
    simp [hi,hj]
  · rw [Hit,min_eq_right h,max_eq_left h,pass_small hq h (by positivity)]
    simp [hi,hj,and_comm]

private theorem two_dvd_six (h : i ≤ b) : 2^i ∣ 6^b :=
  dvd_trans (pow_dvd_pow _ h) (pow_dvd_pow_of_dvd (by decide) _)

private theorem three_dvd_six (h : j ≤ b) : 3^j ∣ 6^b :=
  dvd_trans (pow_dvd_pow _ h) (pow_dvd_pow_of_dvd (by decide) _)

theorem Triangle.within (h : Triangle k b) : Within 2 2 6 7 k b 1 := by
  obtain ⟨i,j,s,t,h1,h2,⟨_,_,hx,hx'⟩,⟨_,_,hy,hy'⟩,⟨_,_,hz,hz'⟩⟩ := h
  have ha := two_dvd_six h1
  have hb := three_dvd_six h2
  refine six_entries (A:=2^i) (B:=3^j) (C:=2^s) (D:=3^t)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by rwa [← pow_add]) (by rwa [← pow_add])
    (hx.near (two_dvd_six (b:=b) (by omega))) (hy.near (two_dvd_six (b:=b) (by omega))) ?_
    (hx'.near (three_dvd_six (b:=b) (by omega))) (hy'.near (three_dvd_six (b:=b) (by omega))) ?_
  · rw [← pow_add,← pow_add]
    exact hz.near ha
  · rw [← pow_add,← pow_add]
    exact hz'.near hb

/-- A/D 与 B/D 互为倒数，且均满足误差要求。 -/
structure Edge (Q D A B : ℕ) : Prop where
  prod : A*B = D*D
  left : Pass Q A D
  right : Pass Q B D

theorem Edge.symm (h : Edge Q D A B) : Edge Q D B A :=
  ⟨(Nat.mul_comm ..).trans h.prod,h.right,h.left⟩

private def Side (D A : ℕ) : Prop :=
  ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ A * 3^j = 2^i * D

private theorem other_side (h : Edge Q D A B) (hd : 0 < D) (eq : A*Y = X*D) :
    B*X = Y*D := by
  apply Nat.mul_right_cancel hd
  calc
    B*X*D = B*(X*D) := by ring
    _ = B*(A*Y) := by rw [eq]
    _ = A*B*Y := by ring
    _ = Y*D*D := by rw [h.prod]; ring

private theorem edge_hit (h : Edge (2^k) D A B) (hd : 0 < D) (hi : 0 < i) (hj : 0 < j)
    (he : A*3^j = 2^i*D) : Hit k i j :=
  ⟨hi,hj,h.left.scale hd he,h.right.scale hd (other_side h hd he)⟩


private theorem side_of_pow {p : ℕ} (h : 1 < p^i) : 0 < i := by
  by_contra! he
  simp [show i = 0 by omega] at h

private theorem divides_both (h : Edge Q D A B) (hd : 0 < D)
    (eq : A*Y = X*D) (hc : X.Coprime Y) : X ∣ D ∧ Y ∣ D := by
  constructor
  · apply hc.dvd_of_dvd_mul_left
    rw [← other_side h hd eq]
    exact dvd_mul_left _ _
  · apply hc.symm.dvd_of_dvd_mul_left
    rw [← eq]
    exact dvd_mul_left _ _

private theorem edge_direction (h : Edge (2^k) D A B) (hk : 0 < k)
    (hd : 0 < D) (hd6 : D ∣ 6^b) : Side D A ∨ Side D B := by
  obtain ⟨g,X,Y,_,hc,ha,hy⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right A hd)
  have eq : A*Y = X*D := by rw [ha,hy]; ring
  have eq' := other_side h hd eq
  obtain ⟨hx',hy'⟩ := divides_both h hd eq hc
  have hx6 := dvd_trans hx' hd6
  have hy6 := dvd_trans hy' hd6
  have hq : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have lx : 1 < X := hq.trans ((h.right.scale hd eq').near hy6).lower
  have ly : 1 < Y := hq.trans ((h.left.scale hd eq).near hx6).lower
  rcases reduced_powers hc hx6 hy6 lx ly with ⟨j,i,rfl,rfl⟩|⟨i,j,rfl,rfl⟩
  · exact Or.inr ⟨i,j,side_of_pow ly,side_of_pow lx,eq'⟩
  · exact Or.inl ⟨i,j,side_of_pow lx,side_of_pow ly,eq⟩

private theorem budget {p q : ℕ} (hp : 1 < p) (hc : p.Coprime q) (h6 : 6 = p*q)
    (hv : p^i ∣ 6^b) : i ≤ b := by
  rw [h6,mul_pow] at hv
  have h := (hc.pow i b).dvd_of_dvd_mul_right hv
  exact (Nat.pow_le_pow_iff_right hp).mp (Nat.le_of_dvd (by positivity) h)

private theorem join {E F G : ℕ} (hd : 0 < D) (hd6 : D ∣ 6^b)
    (x : Edge (2^k) D A B) (y : Edge (2^k) D C E) (z : Edge (2^k) D G F)
    (he : A*C = D*G) (sx : Side D A) (sy : Side D C) : Triangle k b := by
  obtain ⟨i,j,hi,hj,hx⟩ := sx
  obtain ⟨s,t,hs,ht,hy⟩ := sy
  have hz : G*3^(j+t) = 2^(i+s)*D := by
    apply Nat.mul_left_cancel hd
    calc
      D*(G*3^(j+t)) = (A*3^j)*(C*3^t) := by rw [← mul_assoc,← he,pow_add]; ring
      _ = D*(2^(i+s)*D) := by rw [hx,hy,pow_add]; ring
  obtain ⟨h2,h3⟩ := divides_both z hd hz ((by decide : Nat.Coprime 2 3).pow _ _)
  exact ⟨i,j,s,t,
    budget (by decide) (by decide : Nat.Coprime 2 3) rfl (dvd_trans h2 hd6),
    budget (by decide) (by decide : Nat.Coprime 3 2) rfl (dvd_trans h3 hd6),
    edge_hit x hd hi hj hx,edge_hit y hd hs ht hy,edge_hit z hd (by omega) (by omega) hz⟩

private theorem triangle_of_edges {E F G : ℕ} (hk : 0 < k) (hd : 0 < D) (hd6 : D ∣ 6^b)
    (x : Edge (2^k) D A B) (y : Edge (2^k) D C E) (z : Edge (2^k) D F G)
    (hac : A*C = D*G) (hcf : C*F = D*B) (hfa : F*A = D*E)
    (hbe : B*E = D*F) (heg : E*G = D*A) (hgb : G*B = D*C) : Triangle k b := by
  have ex := edge_direction x hk hd hd6
  have ey := edge_direction y hk hd hd6
  have ez := edge_direction z hk hd hd6
  rcases ex with ha|hb
  · rcases ey with hc|he
    · exact join hd hd6 x y z.symm hac ha hc
    rcases ez with hf|hg
    · exact join hd hd6 z x y.symm hfa hf ha
    · exact join hd hd6 y.symm z.symm x heg he hg
  · rcases ey with hc|he
    · rcases ez with hf|hg
      · exact join hd hd6 y z x.symm hcf hc hf
      · exact join hd hd6 z.symm x.symm y hgb hg hb
    · exact join hd hd6 x.symm y.symm z hbe hb he

private theorem good_pass {R : Table 2} {i j l : Fin 2} (h : Good 2 7 1 Q D R)
    (hne : [i,j] ≠ List.replicate 2 l) : Pass Q (R [i,j] l).natAbs D := by
  obtain ⟨n,hn⟩ := h.2 [i,j] l rfl hne
  change Q * (R [i,j] l + (D:ℤ)*(7*n)).natAbs ≤ 1 * D at hn
  rw [one_mul] at hn
  rcases Int.natAbs_eq_iff.mp (show (R [i,j] l).natAbs = (R [i,j] l).natAbs from rfl)
    with hpos|hneg
  · exact ⟨n,by rwa [← hpos]⟩
  · refine ⟨-n,?_⟩
    rw [show ((R [i,j] l).natAbs : ℤ) = -R [i,j] l by omega,
      mul_neg,mul_neg,← neg_add,Int.natAbs_neg]
    exact hn

/-- 一项有理数乘积给出的八个数，逐坐标交换任意因子不改变成对乘积。 -/
theorem within_triangle (hk : 0 < k) (h : Within 2 2 6 7 k b 1) : Triangle k b := by
  obtain ⟨D,hd,hd6,R,good,terms,len,ev⟩ := h
  obtain ⟨f,rfl⟩ := List.length_eq_one_iff.mp len
  let r := fun i j l : Fin 2 => (R [i,j] l).natAbs
  have d0 : r 0 0 0 = D := by
    change (R (List.replicate 2 0) 0).natAbs = D
    rw [good.1]
    rfl
  have d1 : r 1 1 1 = D := by
    change (R (List.replicate 2 1) 1).natAbs = D
    rw [good.1]
    rfl
  have ex {i j l x y z a c e u v w : Fin 2}
      (he : evaluate [f] [i,j] l * evaluate [f] [x,y] z =
        evaluate [f] [a,c] e * evaluate [f] [u,v] w) :
      r i j l * r x y z = r a c e * r u v w := by
    have h' : R [i,j] l * R [x,y] z = R [a,c] e * R [u,v] w := by
      apply Rat.intCast_inj.mp
      rwa [Rat.intCast_mul,Rat.intCast_mul,ev _ _ rfl,ev _ _ rfl,ev _ _ rfl,ev _ _ rfl]
    simpa only [r,Int.natAbs_mul] using congrArg Int.natAbs h'
  refine triangle_of_edges (A:=r 1 0 0) (B:=r 0 1 1) (C:=r 0 1 0)
    (E:=r 1 0 1) (F:=r 0 0 1) (G:=r 1 1 0) hk hd hd6
    ⟨?_,good_pass good (by decide),good_pass good (by decide)⟩
    ⟨?_,good_pass good (by decide),good_pass good (by decide)⟩
    ⟨?_,good_pass good (by decide),good_pass good (by decide)⟩ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    first
    | rw [show D*D = r 0 0 0 * r 1 1 1 by rw [d0,d1]]
    | solve | rw [← d0]; apply ex; simp [evaluate,productRows]; ring
    | rw [← d1]
  all_goals
    apply ex
    simp [evaluate,productRows]
    ring

theorem triangle_iff (k b : ℕ) (hk : 0 < k) :
    Within 2 2 6 7 k b 1 ↔ Triangle k b :=
  ⟨within_triangle hk,Triangle.within⟩

#print axioms hit_test
#print axioms triangle_iff

/-- 取普通余数，靠近 0 和靠近下一个倍数两种情形都算在内。 -/
theorem pass_remainder (Q A B : ℕ) (hb : 0 < B) : Pass Q A B ↔
    Q * min (A % (7*B)) (7*B - A % (7*B)) ≤ B := by
  let d := 7*B
  let r := A%d
  let m := A/d
  have hlt : r < d := Nat.mod_lt _ (by unfold d; omega)
  have he : (A:ℤ) = r + (d:ℤ)*m := by exact_mod_cast (Nat.mod_add_div A d).symm
  have form (n : ℤ) : (A:ℤ) + B*(7*n) = (r:ℤ) + d*((m:ℤ)+n) := by
    rw [he]
    unfold d
    push_cast
    ring
  change Pass Q A B ↔ Q * min r (d-r) ≤ B
  constructor
  · rintro ⟨n,hn⟩
    rw [form] at hn
    apply le_trans _ hn
    apply Nat.mul_le_mul_left
    rcases le_or_gt 0 ((m:ℤ)+n) with h|h
    · have := mul_nonneg (by omega : 0 ≤ (d:ℤ)) h
      omega
    · have := mul_le_mul_of_nonneg_left (by omega : (m:ℤ)+n ≤ -1) (by omega : 0 ≤ (d:ℤ))
      omega
  · intro h
    rcases Nat.le_total r (d-r) with h'|h'
    · refine ⟨-(m:ℤ),?_⟩
      rwa [form,add_neg_cancel,mul_zero,add_zero,Int.natAbs_natCast,← min_eq_left h']
    · refine ⟨-(m:ℤ)-1,?_⟩
      rw [form,show (m:ℤ)+(-(m:ℤ)-1) = -1 by ring,mul_neg_one,
        show ((r:ℤ) + -(d:ℤ)).natAbs = d-r by omega]
      rwa [min_eq_right h'] at h

/-- 枚举程序所用的两个整数不等式。 -/
theorem scan_iff (hk : 0 < k) (hi : 0 < i) (hj : 0 < j) :
    Hit k i j ↔
    let L := max (2^i) (3^j)
    let S := min (2^i) (3^j)
    2^k * S ≤ L ∧ 2^k * min (L % (7*S)) (7*S - L % (7*S)) ≤ S := by
  rw [hit_test hk hi hj, pass_remainder _ _ _ (by positivity)]

#print axioms scan_iff

/-- 两个合格的较大比值相差一个小分数倍时，最近的倍数也按相同比例变化。 -/
theorem rigid_multiples {Q a b c d h l : ℕ} {n m : ℤ}
    (hb : 0 < b) (hd : 0 < d)
    (e : l*c*b = h*a*d) (gap : h+l < 7*Q)
    (hx : Q*((a:ℤ)-7*n*b).natAbs ≤ b) (hy : Q*((c:ℤ)-7*m*d).natAbs ≤ d) :
    (l:ℤ)*m = (h:ℤ)*n := by
  by_contra hne
  have hp : 0 < ((l:ℤ)*m-(h:ℤ)*n).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have nz : 7*Q*(b*d) ≤ (h+l)*(b*d) := by
    have ez : (7:ℤ)*b*d*((l:ℤ)*m-(h:ℤ)*n) =
        (h:ℤ)*d*((a:ℤ)-7*n*b) - (l:ℤ)*b*((c:ℤ)-7*m*d) := by
      have e' : (l:ℤ)*c*b = (h:ℤ)*a*d := by exact_mod_cast e
      calc
        _ = (h:ℤ)*d*((a:ℤ)-7*n*b) - (l:ℤ)*b*((c:ℤ)-7*m*d) +
            ((l:ℤ)*c*b - (h:ℤ)*a*d) := by ring
        _ = _ := by rw [e',sub_self,add_zero]
    calc
      7*Q*(b*d) ≤ Q * ((7:ℤ)*b*d*((l:ℤ)*m-(h:ℤ)*n)).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
          Int.natAbs_natCast, show (7:ℤ).natAbs = 7 by rfl]
        have hh := Nat.le_mul_of_pos_right (Q*(7*b*d)) hp
        rw [← mul_assoc Q, show 7*Q*(b*d) = Q*(7*b*d) by ring]
        exact hh
      _ ≤ Q * (((h:ℤ)*d*((a:ℤ)-7*n*b)).natAbs + ((l:ℤ)*b*((c:ℤ)-7*m*d)).natAbs) := by
        rw [ez]
        apply Nat.mul_le_mul_left
        omega
      _ = h*d*(Q*((a:ℤ)-7*n*b).natAbs) + l*b*(Q*((c:ℤ)-7*m*d).natAbs) := by
        simp only [Int.natAbs_mul,Int.natAbs_natCast]
        ring
      _ ≤ h*d*b + l*b*d := Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy)
      _ = (h+l)*(b*d) := by ring
  exact (not_le.mpr gap) (Nat.le_of_mul_le_mul_right nz (Nat.mul_pos hb hd))

#print axioms rigid_multiples

/-- 3^j / 2^i 至少为 4Q，且所靠近的 7 的倍数为 7 乘以偶数。 -/
def Halfable (k i j : ℕ) : Prop :=
  2^k * 4 * 2^i ≤ 3^j ∧
    ∃ n : ℤ, 2^k * (((3^j:ℕ):ℤ) - 7*(2*n)*(2^i:ℕ)).natAbs ≤ 2^i

theorem Halfable.hit (h : Halfable k i j) (hj : 0 < j) : Hit (k+1) (i+1) j := by
  obtain ⟨hl,n,hn⟩ := h
  refine ⟨by omega,hj,⟨0,?_⟩,⟨-n,?_⟩⟩
  · simp only [mul_zero,add_zero,Int.natAbs_natCast]
    rwa [show 2^(k+1)*2^(i+1) = 2^k * 4 * 2^i by rw [pow_succ,pow_succ]; ring]
  · rw [show ((3^j:ℕ):ℤ) + (2^(i+1):ℕ)*(7 * -n) =
        ((3^j:ℕ):ℤ) - 7*(2*n)*(2^i:ℕ) by rw [pow_succ]; push_cast; ring]
    rw [pow_succ,pow_succ, Nat.mul_right_comm]
    exact Nat.mul_le_mul_right 2 hn

/-- 两个点的比值一起减半，第三个点已达到下一档。预算至多多用一格。 -/
theorem halve_pair {s t : ℕ} (hi : i+s ≤ b) (hj : j+t ≤ b) (h : Hit k i j)
    (hy : Hit (k+1) s t) (hx : Halfable k i j) (hz : Halfable k (i+s) (j+t)) :
    Triangle (k+1) (b+1) := by
  have hj' := h.2.1
  refine ⟨i+1,j,s,t,by omega,by omega,hx.hit hj',hy,?_⟩
  rw [show i+1+s=i+s+1 by omega]
  exact hz.hit (by omega)

#print axioms halve_pair

end GreatWave.Lattice
