import NearMinimum
import BoundedRank

/-!
将整数模型给出的两个分数放回三张表。
由此把受限问题的精确答案转化为原问题的统一上界。
-/

open ATG.Tensor

namespace GreatWave.NearMinimum

def Valid (Q K W : ℕ) : Prop :=
  ∃ t : ℤ, Q * ((W:ℤ) + (K:ℤ) * (7*t)).natAbs ≤ K

private theorem scale {Q A B K : ℕ} (h : Near Q A B) (hB : 0 < B) (hd : B ∣ K*A) :
    ∃ W : ℕ, W*B = K*A ∧ Valid Q K W := by
  obtain ⟨r,hr,_,he⟩ := h
  obtain ⟨W,hw⟩ := hd
  have hw' : W*B = K*A := by rw [hw, Nat.mul_comm]
  refine ⟨W,hw',?_⟩
  obtain ⟨t,ht⟩ := hr.dvd
  have hmul : ((W:ℤ) + (K:ℤ) * (7*t)) * B = (K:ℤ)*r := by
    have hc : (W:ℤ)*B = (K:ℤ)*A := by exact_mod_cast hw'
    rw [add_mul,hc,show r = A + 7*(B:ℤ)*t by omega]
    ring
  refine ⟨t,?_⟩
  apply Nat.le_of_mul_le_mul_right _ hB
  rw [Nat.mul_assoc, ← Int.natAbs_natCast B, ← Int.natAbs_mul, hmul,
    Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, Nat.mul_left_comm]
  exact Nat.mul_le_mul_left K he

private theorem invert {Q A B K : ℕ} (ha : Q*B ≤ A) (hA : 0 < A) (hd : A ∣ K*B) :
    ∃ W : ℕ, W*A = K*B ∧ Valid Q K W := by
  obtain ⟨W,hw⟩ := hd
  have hw' : W*A = K*B := by rw [hw, Nat.mul_comm]
  refine ⟨W,hw',0,?_⟩
  simp only [mul_zero, add_zero, Int.natAbs_natCast]
  apply Nat.le_of_mul_le_mul_right _ hA
  rw [Nat.mul_assoc, hw', Nat.mul_left_comm]
  exact Nat.mul_le_mul_left K ha

private def entries (K X Y Z I J L : ℕ) : Table 2
  | [i,j], l =>
    if l = 0 then
      if i = 0 then (if j = 0 then K else Y) else (if j = 0 then X else Z)
    else
      if i = 0 then (if j = 0 then L else I) else (if j = 0 then J else K)
  | _, _ => 0

private theorem pair {xs : List (Fin 2)} (h : xs.length = 2) : ∃ i j, xs = [i,j] := by
  match xs with
  | [i,j] => exact ⟨i,j,rfl⟩
  | [] | [_] | _::_::_::_ => simp at h

private theorem cases_two (i : Fin 2) : i = 0 ∨ i = 1 := by
  exact (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i

private theorem entries_good {Q K X Y Z I J L : ℕ}
    (hx : Valid Q K X) (hy : Valid Q K Y) (hz : Valid Q K Z)
    (hi : Valid Q K I) (hj : Valid Q K J) (hl : Valid Q K L) :
    Good 2 7 1 Q K (entries K X Y Z I J L) := by
  constructor
  · intro i
    rcases cases_two i with rfl|rfl <;> simp [List.replicate_succ, entries]
  · intro xs l hlen hne
    obtain ⟨i,j,rfl⟩ := pair hlen
    unfold Valid at *
    rcases cases_two i with rfl|rfl <;> rcases cases_two j with rfl|rfl <;>
      rcases cases_two l with rfl|rfl <;>
      simp [entries, List.replicate_succ] at hne ⊢ <;> assumption

private def term (K A B C D : ℕ) : Factor 2 where
  rows index i :=
    if i = 0 then 1 else if index = 1 then (A:ℚ)/B else (C:ℚ)/D
  last l :=
    if l = 0 then K else (K:ℚ)*B*D/(A*C : ℚ)

private theorem entries_eq {K A B C D X Y Z I J L : ℕ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D)
    (hx : X*B = K*A) (hy : Y*D = K*C) (hz : Z*(B*D) = K*(A*C))
    (hi : I*A = K*B) (hj : J*C = K*D) (hl : L*(A*C) = K*(B*D)) :
    ∀ xs l, xs.length = 2 → (entries K X Y Z I J L xs l : ℚ) =
      evaluate [term K A B C D] xs l := by
  intro xs l hlen
  obtain ⟨i,j,rfl⟩ := pair hlen
  have eX : (X:ℚ)*B = (K:ℚ)*A := by exact_mod_cast hx
  have eY : (Y:ℚ)*D = (K:ℚ)*C := by exact_mod_cast hy
  have eZ : (Z:ℚ)*(B*D : ℚ) = (K:ℚ)*(A*C : ℚ) := by exact_mod_cast hz
  have eI : (I:ℚ)*A = (K:ℚ)*B := by exact_mod_cast hi
  have eJ : (J:ℚ)*C = (K:ℚ)*D := by exact_mod_cast hj
  have eL : (L:ℚ)*(A*C : ℚ) = (K:ℚ)*(B*D : ℚ) := by exact_mod_cast hl
  rcases cases_two i with rfl|rfl <;> rcases cases_two j with rfl|rfl <;>
      rcases cases_two l with rfl|rfl <;>
    simp [entries,evaluate,productRows,term]
  all_goals
    repeat rw [div_mul_div_comm]
    try rw [div_mul_eq_mul_div]
    rw [eq_div_iff (by positivity)]
    grind

/-- 六个非对角条目已经乘上公共分母。只需检查三个倒数关系和一个乘法关系。 -/
theorem scaled_table {k b X Y Z I J L : ℕ}
    (hX : 0 < X) (hY : 0 < Y)
    (hx : Valid (2^k) (6^b) X) (hy : Valid (2^k) (6^b) Y) (hz : Valid (2^k) (6^b) Z)
    (hi : Valid (2^k) (6^b) I) (hj : Valid (2^k) (6^b) J) (hl : Valid (2^k) (6^b) L)
    (hxy : X*Y = 6^b*Z) (hxi : I*X = 6^b*6^b)
    (hyj : J*Y = 6^b*6^b) (hzl : L*Z = 6^b*6^b) : Within 2 2 6 7 k b 1 := by
  have hK : 0 < 6^b := by positivity
  refine ⟨6^b,hK,dvd_refl _,_,entries_good hx hy hz hi hj hl,
    [term (6^b) X (6^b) Y (6^b)],rfl,entries_eq hX hK hY hK (mul_comm ..) (mul_comm ..)
    ?_ hxi hyj ?_⟩
  · rw [hxy]
    ring
  · rw [hxy,mul_left_comm,hzl]

/-- 接受未规定大小顺序的两个比值，六个非对角线误差分别给出。 -/
theorem six_entries {k b A B C D : ℕ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D)
    (h1 : A*C ∣ 6^b) (h2 : B*D ∣ 6^b)
    (x : Near (2^k) A B) (y : Near (2^k) C D) (z : Near (2^k) (A*C) (B*D))
    (i : Near (2^k) B A) (j : Near (2^k) D C) (l : Near (2^k) (B*D) (A*C)) :
    Within 2 2 6 7 k b 1 := by
  obtain ⟨X,hx,ex⟩ := scale x hb (dvd_mul_of_dvd_left (dvd_trans (dvd_mul_right _ _) h2) A)
  obtain ⟨Y,hy,ey⟩ := scale y hd (dvd_mul_of_dvd_left (dvd_trans (dvd_mul_left _ _) h2) C)
  obtain ⟨Z,hz,ez⟩ := scale z (Nat.mul_pos hb hd) (dvd_mul_of_dvd_left h2 (A*C))
  obtain ⟨I,hi,ei⟩ := scale i ha (dvd_mul_of_dvd_left (dvd_trans (dvd_mul_right _ _) h1) B)
  obtain ⟨J,hj,ej⟩ := scale j hc (dvd_mul_of_dvd_left (dvd_trans (dvd_mul_left _ _) h1) D)
  obtain ⟨L,hl,el⟩ := scale l (Nat.mul_pos ha hc) (dvd_mul_of_dvd_left h1 (B*D))
  exact ⟨6^b,by positivity,dvd_refl _,_,entries_good ex ey ez ei ej el,
    [term (6^b) A B C D], rfl, entries_eq ha hb hc hd hx hy hz hi hj hl⟩

theorem Works.within {k b A B C D : ℕ} (h : Works (2^k) b A B C D) :
    Within 2 2 6 7 k b 1 := by
  have hq := Nat.two_pow_pos k
  have hb := hq.trans_le h.first.close.lower
  have hd := hq.trans_le h.second.close.lower
  have ha := (Nat.mul_pos hq hb).trans_le h.first.large
  have hc := (Nat.mul_pos hq hd).trans_le h.second.large
  obtain ⟨X,hx,ex⟩ := scale h.first.close hb (dvd_mul_of_dvd_left h.first.den A)
  obtain ⟨Y,hy,ey⟩ := scale h.second.close hd (dvd_mul_of_dvd_left h.second.den C)
  obtain ⟨Z,hz,ez⟩ := scale h.prod (Nat.mul_pos hb hd) h.prodDen
  obtain ⟨I,hi,ei⟩ := invert h.first.large ha (dvd_mul_of_dvd_left h.first.num B)
  obtain ⟨J,hj,ej⟩ := invert h.second.large hc (dvd_mul_of_dvd_left h.second.num D)
  have hlarge : 2^k * (B*D) ≤ A*C := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul h.first.large ((Nat.le_mul_of_pos_left _ hq).trans h.second.large)
  obtain ⟨L,hl,el⟩ := invert hlarge (Nat.mul_pos ha hc) h.invDen
  exact ⟨6^b,by positivity,dvd_refl _,_,entries_good ex ey ez ei ej el,
    [term (6^b) A B C D], rfl, entries_eq ha hb hc hd hx hy hz hi hj hl⟩

/-- 两个受限构造给出自由选择分母时的上界。 -/
theorem three_upper (k : ℕ) (hk : 2 ≤ k) : Within 2 2 6 7 k (best k) 1 := by
  unfold best
  rcases Nat.le_total (SmallDenominators.threshold k) (thirdCost (thirdExp k)) with h|h
  · rw [min_eq_left h]
    obtain ⟨_,_,hw⟩ := binary k hk
    exact hw.within
  · rw [min_eq_right h]
    obtain ⟨_,_,hw⟩ := ternary k hk
    exact hw.within

#print axioms three_upper

end GreatWave.NearMinimum
