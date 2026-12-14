import Profile
import DensePowers

/-!
非末档至多多付 3，末档却可以跳过任意指定的正整数。
在任意给定的第 k 档与第 k+1 档之间，都能找到这种解族。
-/

namespace GreatWave.ShortSteps.Terminal

variable {k r s A B i j c d n m l a b t : ℕ} {x y g : ℚ}

def X (i j : ℕ) : ℚ := (2:ℚ)^i/3^j
def Y (c d : ℕ) : ℚ := (3:ℚ)^c/2^d
def Q (k : ℕ) : ℚ := (2:ℚ)^(k+1)

/-- 在第 k+1 档，误差允许的最大整数倍恰好为 A。 -/
structure Window (k A : ℕ) (x : ℚ) (n : ℕ) : Prop where
  large : Q k ≤ x
  ok : Q k * A * |x-7*n| ≤ 1
  edge : 1 < Q k * ((A:ℚ)+1) * |x-7*n|

structure Data (k r : ℕ) where
  s : ℕ
  i : ℕ
  j : ℕ
  c : ℕ
  d : ℕ
  n : ℕ
  m : ℕ
  l : ℕ
  hi : j ≤ i
  hd : r ≤ d
  hd' : d ≤ i
  hj : c+s ≤ j
  hA : 2^r ≤ 2*3^s
  hB : 3^s ≤ 2*2^r
  cn : Nat.Coprime 6 n
  cm : Nat.Coprime 6 m
  cl : Nat.Coprime 6 l
  hx : Window k (2^r) (X i j) n
  hy : Window k (3^s) (Y c d) m
  hz : Q k * |(2:ℚ)^r*3^s * (X i j * Y c d) - 7*l| ≤ 1

def Data.family (f : Data k r) : Profile :=
  ⟨X f.i f.j,Y f.c f.d,f.n,f.m,(f.l:ℚ) / (2^r*3^f.s)⟩

private theorem qpos (k : ℕ) : 0 < Q k := by unfold Q; positivity

private theorem Window.entry (w : Window k A x n) (ht : t ≤ k+1)
    (ha : 0 < a) (hc : (2:ℚ)^t*a ≤ Q k*A) (hb : Budget b (a*x)) :
    Entry t b (a*x) (a*n) := by
  have hq : (2:ℚ)^t ≤ Q k := pow_le_pow_right₀ (by norm_num) ht
  have hp : (1:ℚ) ≤ a := by exact_mod_cast ha
  have hx := (qpos k).trans_le w.large
  refine ⟨hb,(hq.trans w.large).trans (le_mul_of_one_le_left hx.le hp),?_⟩
  rw [scaled_error (m:=n) (g:=(a:ℚ)) (by positivity) (by simp : (a:ℚ)*n = (↑(a*n:ℕ):ℚ)),
    ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans w.ok

private theorem product_eq (hd : d ≤ i) (hj : c+s ≤ j) :
    (2:ℚ)^r*3^s*(X i j*Y c d) = X (i+r-d) (j-(c+s)) := by
  have hdi : d ≤ i+r := by omega
  unfold X Y
  rw [pow_sub₀ _ (by norm_num) hdi,pow_sub₀ _ (by norm_num) hj, pow_add, pow_add]
  field_simp

private theorem Data.assemble (f : Data k r) (ht : t ≤ k+1) (hb : f.i ≤ b)
    (eq : a*m=2^r*3^f.s)
    (hx : Entry t b (a*X f.i f.j) (a*f.n)) (hy : Entry t b (m*Y f.c f.d) (m*f.m)) :
    f.family.Has t b := by
  have h : (a:ℚ)*m = 2^r*3^f.s := by exact_mod_cast eq
  refine ⟨a,m,a*f.n,m*f.m,f.l,by simp [Data.family],by simp [Data.family],?_,hx,hy,?_⟩
  · change (a:ℚ)*m*(f.l/(2^r*3^f.s)) = f.l
    rw [h]
    exact mul_div_cancel₀ _ (by positivity)
  · change Entry t b ((a*X f.i f.j)*(m*Y f.c f.d)) f.l
    have hi := f.hi
    have hr := f.hd
    rw [mul_mul_mul_comm,h]
    constructor
    · rw [product_eq f.hd' f.hj]
      exact budget_powers (p:=2) (q:=3) (a:=f.i+r-f.d) (c:=f.j-(f.c+f.s))
        (by decide) (by decide) (by omega) (by omega)
    · rw [← h,mul_mul_mul_comm]
      have h1 : (1:ℚ) ≤ 2^t := one_le_pow₀ (by norm_num)
      exact hx.large.trans (le_mul_of_one_le_right (le_trans (by norm_num : (0:ℚ) ≤ 1) (h1.trans hx.large))
        (h1.trans hy.large))
    · have hq : (2:ℚ)^t ≤ Q k := pow_le_pow_right₀ (by norm_num) ht
      exact (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans f.hz

theorem Data.early (f : Data k r) : f.family.Has k f.i := by
  have hi := f.hi
  have hd := f.hd
  have hd' := f.hd'
  have hj := f.hj
  apply f.assemble (a:=3^f.s) (m:=2^r) (by omega) le_rfl (Nat.mul_comm ..)
  · apply f.hx.entry (by omega) (by positivity)
    · have hB : (3:ℚ)^f.s ≤ 2*2^r := by exact_mod_cast f.hB
      unfold Q
      push_cast
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left hB (by positivity)
    · have hs : f.s ≤ f.j := by omega
      unfold X
      push_cast
      rw [show (3:ℚ)^f.s*(2^f.i/3^f.j) = 2^f.i/3^(f.j-f.s) by
        rw [pow_sub₀ _ (by norm_num) hs]; field_simp]
      exact budget_powers (by decide) (by decide) le_rfl (by omega)
  · apply f.hy.entry (by omega) (by positivity)
    · have hA : (2:ℚ)^r ≤ 2*3^f.s := by exact_mod_cast f.hA
      unfold Q
      push_cast
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left hA (by positivity)
    · unfold Y
      push_cast
      rw [show (2:ℚ)^r*(3^f.c/2^f.d) = 3^f.c/2^(f.d-r) by
        rw [pow_sub₀ _ (by norm_num) hd]; field_simp]
      exact budget_powers (by decide) (by decide) (by omega) (by omega)

theorem Data.late (f : Data k r) : f.family.Has (k+1) (f.i+r) := by
  have hi := f.hi
  have hd := f.hd'
  have hj := f.hj
  apply f.assemble (a:=2^r) (m:=3^f.s) le_rfl (by omega) rfl
  · apply f.hx.entry le_rfl (by positivity) le_rfl
    unfold X
    push_cast
    rw [← mul_div_assoc,mul_comm (2^r:ℚ),← pow_add]
    exact budget_powers (by decide) (by decide) le_rfl (by omega)
  · apply f.hy.entry le_rfl (by positivity) le_rfl
    unfold Y
    push_cast
    rw [← mul_div_assoc,mul_comm (3^f.s:ℚ),← pow_add]
    exact budget_powers (by decide) (by decide) (by omega) (by omega)

private theorem exponent_lower (e : Budget b (a*X i j)) : i ≤ b := by
  obtain ⟨u,v,_,_,hn,_,h⟩ := e
  have he : a*2^i*v = u*3^j := by
    have : (a:ℚ)*2^i*v = u*3^j := by
      unfold X at h
      rw [← h]
      field_simp
    exact_mod_cast this
  have hc := (by decide : Nat.Coprime 2 3).pow i j
  have hd : 2^i ∣ u*3^j := by rw [← he]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have h6 := dvd_trans (hc.dvd_of_dvd_mul_right hd) hn
  rw [show 6=2*3 by rfl,mul_pow] at h6
  have h2 := ((by decide : Nat.Coprime 2 3).pow i b).dvd_of_dvd_mul_right h6
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (by positivity) h2)

private theorem Window.limit (w : Window k A x n) (ht : k+1 ≤ t) (ha : 0 < a)
    (e : Entry t b (a*x) m) (em : (a:ℚ)*n=m) :
    a ≤ A ∧ (k+2 ≤ t → a < A) := by
  have h := e.close
  rw [scaled_error (by positivity : 0 < (a:ℚ)) em,← mul_assoc] at h
  have he : (2:ℚ)^t * a < Q k * (A+1:ℚ) := by
    apply lt_of_mul_lt_mul_right _ (abs_nonneg (x-7*n))
    exact h.trans_lt w.edge
  constructor
  · have hq : Q k ≤ (2:ℚ)^t := pow_le_pow_right₀ (by norm_num) ht
    have hc := (mul_le_mul_of_nonneg_right hq (by positivity : (0:ℚ) ≤ a)).trans_lt he
    have hl : a < A+1 := by exact_mod_cast (lt_of_mul_lt_mul_left hc (qpos k).le)
    omega
  · intro ht'
    have hq : Q k * 2 ≤ (2:ℚ)^t := by
      unfold Q
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) ht'
    have hc := (mul_le_mul_of_nonneg_right hq (by positivity : (0:ℚ) ≤ a)).trans_lt he
    rw [mul_assoc] at hc
    have hl : 2*a < A+1 := by exact_mod_cast (lt_of_mul_lt_mul_left hc (qpos k).le)
    omega

private theorem Data.forced (f : Data k r) (ht : k+1 ≤ t) (e : f.family.Has t b) :
    t = k+1 ∧ f.i+r ≤ b := by
  obtain ⟨g,h,L,M,U,em,en,el,e⟩ := e
  simp only [Data.family] at em en el e
  have hj := f.hj
  obtain ⟨a,ha,rfl⟩ := integral_ratio
    (budget_powers (p:=2) (q:=3) (a:=f.i) (c:=f.j) (by decide) (by decide) le_rfl f.hi)
    e.first.budget f.cn em
  obtain ⟨d,hd,rfl⟩ := integral_ratio
    (budget_powers (p:=3) (q:=2) (a:=f.c) (c:=f.d) (b:=f.j+f.d)
      (by decide) (by decide) (by omega) (by omega))
    e.second.budget f.cm en
  obtain ⟨hA,hs⟩ := f.hx.limit ht ha e.first em
  obtain ⟨hB,_⟩ := f.hy.limit ht hd e.second en
  have he : a*d*f.l = U*(2^r*3^f.s) := by
    rw [← mul_div_assoc,div_eq_iff (by positivity)] at el
    exact_mod_cast el
  have hv : 2^r*3^f.s ∣ a*d*f.l := by rw [he]; exact dvd_mul_left _ _
  have c2 := Nat.Coprime.coprime_dvd_left (show 2 ∣ 6 by decide) f.cl
  have c3 := Nat.Coprime.coprime_dvd_left (show 3 ∣ 6 by decide) f.cl
  have hdiv := ((c2.pow_left r).mul_left (c3.pow_left f.s)).dvd_of_dvd_mul_right hv
  have hle := Nat.le_of_dvd (Nat.mul_pos ha hd) hdiv
  have hA' := Nat.le_of_mul_le_mul_right
    (hle.trans (Nat.mul_le_mul_left a hB)) (by positivity : 0 < 3^f.s)
  have heq : a = 2^r := by omega
  refine ⟨by by_contra! hno; have := hs (by omega); omega,?_⟩
  have hb := e.first.budget
  rw [heq,Nat.cast_pow,Nat.cast_ofNat] at hb
  have hh : Budget b (1*X (f.i+r) f.j) := by
    rw [one_mul]
    unfold X at hb ⊢
    rwa [← mul_div_assoc,mul_comm (2^r:ℚ),← pow_add] at hb
  exact exponent_lower (a:=1) (by simpa using hh)

theorem Data.exact (f : Data k r) :
    (∀ b, f.family.Has k b ↔ f.i ≤ b) ∧
    (∀ b, f.family.Has (k+1) b ↔ f.i+r ≤ b) ∧
    (∀ t b, k+2 ≤ t → ¬ f.family.Has t b) := by
  refine ⟨fun b => ⟨?_,fun h => f.early.mono le_rfl h⟩,
    fun b => ⟨fun h => (f.forced le_rfl h).2,fun h => f.late.mono le_rfl h⟩,?_⟩
  · rintro ⟨g,h,L,M,U,em,_,_,e⟩
    simp only [Data.family] at em e
    obtain ⟨a,_,rfl⟩ := integral_ratio
      (budget_powers (p:=2) (q:=3) (a:=f.i) (c:=f.j) (by decide) (by decide) le_rfl f.hi)
      e.first.budget f.cn em
    exact exponent_lower e.first.budget
  · intro t b ht h
    have := (f.forced (by omega) h).1
    omega

#print axioms Data.exact

private theorem coprime_six (a : ℕ) : Nat.Coprime 6 (6*a+1) := by
  unfold Nat.Coprime
  rw [Nat.gcd_rec]
  have : (6*a+1)%6=1 := by omega
  rw [this]
  decide

private theorem large_mark (w : ℚ) : ∃ n : ℕ, Nat.Coprime 6 n ∧ w < 7*n := by
  obtain ⟨a,ha⟩ := exists_nat_gt w
  refine ⟨6*a+1,coprime_six a,?_⟩
  push_cast
  linarith [show (0:ℚ) ≤ a by positivity]

private theorem band (k A n : ℕ) (ha : 0 < A) (hn : Q k < 7*n) :
    ∃ L H : ℚ, 7*n < L ∧ L < H ∧ ∀ z : ℚ, L < z → z < H → Window k A z n := by
  have hq := qpos k
  refine ⟨7*n+1/(Q k*(A+1:ℚ)),7*n+1/(Q k*A),?_,?_,?_⟩
  · exact lt_add_of_pos_right _ (by positivity)
  · have he : Q k*A < Q k*(A+1:ℚ) := by linarith
    exact add_lt_add_right (one_div_lt_one_div_of_lt (by positivity) he) _
  intro z hl hh
  have hu : 0 < 1/(Q k*(A+1:ℚ)) := by positivity
  have hp : 0 < z-7*n := by linarith
  refine ⟨by linarith,?_,?_⟩
  · rw [abs_of_pos hp, mul_comm]
    apply le_of_lt
    apply (lt_div_iff₀ (by positivity : 0 < Q k*A)).mp
    linarith
  · rw [abs_of_pos hp,mul_comm]
    apply (div_lt_iff₀ (by positivity : 0 < Q k*(A+1:ℚ))).mp
    linarith

theorem contains_multiple {L H : ℚ} (hL : 0 < L) (gap : L+50 < H) :
    ∃ l : ℕ, Nat.Coprime 6 l ∧ L < 7*l ∧ 7*l < H := by
  let a := ⌊L/42⌋₊
  have he : (a:ℚ) ≤ L/42 := Nat.floor_le (by positivity)
  have he' : L/42 < (a:ℚ)+1 := Nat.lt_floor_add_one _
  refine ⟨6*(a+1)+1,coprime_six _,?_⟩
  push_cast
  constructor <;> linarith

private theorem balanced (r : ℕ) : ∃ s : ℕ, 2^r ≤ 2*3^s ∧ 3^s ≤ 2*2^r := by
  let s := Nat.log 3 (2^r)
  have hl : 3^s ≤ 2^r := Nat.pow_log_le_self _ (by positivity)
  have hh : 2^r < 3^(s+1) := Nat.lt_pow_succ_log_self (by decide) _
  rcases Nat.le_total (2^r) (2*3^s) with h|h
  · exact ⟨s,h,by omega⟩
  · rw [pow_succ] at hh
    exact ⟨s+1,by rw [pow_succ]; omega,by rw [pow_succ]; omega⟩

/-- 在两组开区间中同时选择两个幂比，使放大后的乘积靠近指定类型的 7 的倍数。 -/
theorem choose_pair {P R : ℚ → ℕ → Prop} {K F : ℚ} (r s : ℕ)
    (hK : 1 ≤ K) (hF : 1 ≤ F)
    (hP : ∀ n : ℕ, K < 7*n → ∃ L H : ℚ, 7*n < L ∧ L < H ∧
      ∀ z : ℚ, L < z → z < H → P z n)
    (hR : ∀ m : ℕ, K < 7*m → ∃ U V : ℚ, 7*m < U ∧ U < V ∧
      ∀ z : ℚ, U < z → z < V → R z m) :
    ∃ i j c d n m l : ℕ, j ≤ i ∧ r ≤ d ∧ d ≤ i ∧ c+s ≤ j ∧
      Nat.Coprime 6 n ∧ Nat.Coprime 6 m ∧ Nat.Coprime 6 l ∧
      P (X i j) n ∧ R (Y c d) m ∧ K * |F*(X i j*Y c d)-7*l| ≤ 1 := by
  have hq : 0 < K := by linarith
  have hf : 0 < F := by linarith
  obtain ⟨n,cn,hn⟩ := large_mark K
  obtain ⟨L,H,hL,hH,hx⟩ := hP n hn
  have hL' : 0 < L := by linarith
  obtain ⟨m,cm,hm⟩ := large_mark (max K (50/(H-L)))
  have hm1 := (le_max_left _ _).trans_lt hm
  have hm2 := (le_max_right _ _).trans_lt hm
  obtain ⟨U,V,hU,hV,hy⟩ := hR m hm1
  obtain ⟨c,d,_,hd,hY,hY'⟩ := dense_powers (by decide : 1 < 3) (by decide : 1 < 2)
    (by decide) (by linarith : 0 < U) hV r
  let C := F * Y c d
  have hy0 : U < Y c d := hY
  have hp : 0 < Y c d := by linarith
  have hC : 0 < C := by unfold C; positivity
  have h2 : 50/(H-L) < C := (hm2.trans (hU.trans hy0)).trans_le
    (le_mul_of_one_le_left hp.le hF)
  have gap : C*L+50 < C*H := by
    have := (div_lt_iff₀ (by linarith : 0 < H-L)).mp h2
    linarith
  obtain ⟨l,cl,hlo,hhi⟩ := contains_multiple (mul_pos hC hL') gap
  have hl1 := (lt_div_iff₀ hC).mpr (show L*C < 7*l by rwa [mul_comm])
  have hl2 := (div_lt_iff₀ hC).mpr (show (7:ℚ)*l < H*C by rwa [mul_comm H])
  let T : ℚ := 7*l/C
  have hT : T < min H (T+1/(K*C)) := lt_min hl2 (lt_add_of_pos_right _ (by positivity))
  obtain ⟨i,j,hi,hj,hX,hX'⟩ := dense_powers (by decide : 1 < 2) (by decide : 1 < 3)
    (by decide) (hL'.trans hl1) hT (max d (c+s))
  have hX0 : T < X i j := hX
  have hX1 : X i j < H := hX'.trans_le (min_le_left _ _)
  have hX2 : X i j < T+1/(K*C) := hX'.trans_le (min_le_right _ _)
  have hji : j ≤ i := by
    have hh := hK.trans_lt (hn.trans (hL.trans (hl1.trans hX0)))
    have h3 : (3:ℚ)^j < 2^i := (one_lt_div (by positivity : 0 < (3:ℚ)^j)).mp hh
    have h4 : 2^j < 2^i := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) j).trans_lt
      (by exact_mod_cast h3)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h4.le
  refine ⟨i,j,c,d,n,m,l,hji,hd,by omega,by omega,cn,cm,cl,
    hx _ (hl1.trans hX0) hX1,hy _ hY hY',?_⟩
  have ht : T*C = 7*l := div_mul_cancel₀ _ hC.ne'
  have hgap := (lt_div_iff₀ (by positivity : 0 < K*C)).mp
    (show X i j - T < 1/(K*C) by linarith)
  rw [show F*(X i j*Y c d)-7*l = (X i j-T)*C by rw [sub_mul,ht]; unfold C; ring,
    abs_of_pos (mul_pos (sub_pos.mpr hX0) hC)]
  linarith

private theorem construct (k r : ℕ) : Nonempty (Data k r) := by
  obtain ⟨s,hA,hB⟩ := balanced r
  have h1 : (1:ℚ) ≤ 2^r*3^s :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have hq : 1 ≤ Q k := one_le_pow₀ (by norm_num)
  obtain ⟨i,j,c,d,n,m,l,hji,hd,hdi,hcj,cn,cm,cl,hx,hy,hz⟩ :=
    choose_pair (P:=Window k (2^r)) (R:=Window k (3^s)) r s hq h1
      (fun n => band k _ n (by positivity)) (fun m => band k _ m (by positivity))
  exact ⟨s,i,j,c,d,n,m,l,hji,hd,hdi,hcj,hA,hB,cn,cm,cl,hx,hy,hz⟩

/-- 在指定的两档之间，存在一个解族，其最后一次涨幅恰好是 r。 -/
theorem any_last_jump (k r : ℕ) :
    ∃ (p : Profile) (i : ℕ),
      (∀ b, p.Has k b ↔ i ≤ b) ∧
      (∀ b, p.Has (k+1) b ↔ i+r ≤ b) ∧
      (∀ t b, k+2 ≤ t → ¬ p.Has t b) := by
  obtain ⟨f⟩ := construct k r
  exact ⟨f.family,f.i,f.exact⟩

#print axioms any_last_jump

end GreatWave.ShortSteps.Terminal
