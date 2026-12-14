import Profile
import Rounding

/-!
给定一族，把两个倍数放宽为有理数，再恢复整数与整除条件。
最高可达精度只可能相差一档。以第 1 档为起点，可得到原题预算的显式界。
-/

namespace GreatWave.ShortSteps

structure Basis (p : Profile) (d : ℕ) : Prop where
  bx : ∃ a, Budget a p.X
  by' : ∃ a, Budget a p.Y
  nx : Nat.Coprime 6 p.NX
  ny : Nat.Coprime 6 p.NY
  smooth : Smooth d
  reduced : ∃ l : ℕ, (d:ℚ)*p.NZ = l ∧ d.Coprime l

def RoomAt (p : Profile) (d : ℕ) (Q : ℚ) : Prop :=
  ∃ r s : ℚ, 1 ≤ r ∧ 1 ≤ s ∧ (d:ℚ) ≤ r*s ∧
    Q ≤ r*p.X ∧ Q ≤ s*p.Y ∧
    Q * (r*|p.X-7*p.NX|) ≤ 1 ∧ Q * (s*|p.Y-7*p.NY|) ≤ 1 ∧
    Q * ((r*s)*|p.X*p.Y-7*p.NZ|) ≤ 1

def Room (p : Profile) (d k : ℕ) := RoomAt p d (2^k)

/-- 允许的损失倍数。1、偶数、大于 1 的奇数分别使用三个界。 -/
structure Loss (d : ℕ) (C : ℚ) : Prop where
  one : 1 ≤ C
  two : C ≤ 2
  free : d = 1 → 4 ≤ C^3
  constrained : d ≠ 1 → 2 ≤ C^2
  odd : d ≠ 1 → 2 ∣ d ∨ 3 ≤ C^2

variable {p : Profile} {d k b i j n m a c : ℕ} {x y z r s Q C u v : ℚ}

theorem Basis.scales (h : Basis p d) (sol : p.Has k b) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ d ∣ i*j ∧ (2:ℚ)^k ≤ i*p.X ∧ (2:ℚ)^k ≤ j*p.Y ∧
      (2:ℚ)^k * (i*|p.X-7*p.NX|) ≤ 1 ∧ (2:ℚ)^k * (j*|p.Y-7*p.NY|) ≤ 1 ∧
      (2:ℚ)^k * (((i:ℚ)*j)*|p.X*p.Y-7*p.NZ|) ≤ 1 := by
  obtain ⟨a,ha⟩ := h.bx
  obtain ⟨c,hc⟩ := h.by'
  obtain ⟨l,hl,hred⟩ := h.reduced
  obtain ⟨g,u,m,n,v,em,en,ev,sol⟩ := sol
  obtain ⟨i,hi,rfl⟩ := integral_ratio ha sol.first.budget h.nx em
  obtain ⟨j,hj,rfl⟩ := integral_ratio hc sol.second.budget h.ny en
  have eq : i*j*l = d*v := by
    have : (i:ℚ)*j*l = d*v := by rw [← hl,← ev]; ring
    exact_mod_cast this
  have hd := hred.dvd_of_dvd_mul_right (show d ∣ i*j*l by rw [eq]; exact dvd_mul_right ..)
  have hu := sol.first.close
  have hv := sol.second.close
  have hw := sol.product.close
  rw [scaled_error (by positivity) em] at hu
  rw [scaled_error (by positivity) en] at hv
  rw [mul_mul_mul_comm, show (i:ℚ)*j*(p.X*p.Y)-7*v = i*j*(p.X*p.Y-7*p.NZ) by rw [← ev]; ring,
    abs_mul,abs_of_pos (by positivity : 0 < (i:ℚ)*j)] at hw
  exact ⟨i,j,hi,hj,hd,sol.first.large,sol.second.large,hu,hv,hw⟩

theorem Basis.necessary (h : Basis p d) (sol : p.Has k b) : Room p d k := by
  obtain ⟨i,j,hi,hj,hd,hx,hy,hu,hv,hw⟩ := h.scales sol
  exact ⟨i,j,by exact_mod_cast hi,by exact_mod_cast hj,
    by exact_mod_cast Nat.le_of_dvd (by positivity) hd,hx,hy,hu,hv,hw⟩

private theorem Smooth.budget (h : Smooth i) (hx : Budget a x) :
    ∃ b, Budget b ((i:ℚ)*x) := by
  have hi := h.pos
  obtain ⟨u,hu⟩ := h
  have hz : Budget u (i:ℚ) := ⟨i,1,hi,by decide,hu,one_dvd _,by simp⟩
  exact ⟨u+a,hz.mul hx⟩

private theorem minor_error {t : ℚ} (hq : 1 ≤ Q) (he : Q * |t| ≤ 1) : |t| ≤ 1 :=
  (le_mul_of_one_le_left (abs_nonneg t) hq).trans he

private theorem tiny_product {t : ℚ} (hq : 1 ≤ Q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x ≤ 2*Q) (h2 : y ≤ 2*Q)
    (ex : Q * |x-u| ≤ 1) (ey : Q * |y-v| ≤ 1) (ez : Q * |x*y-t| ≤ 1) :
    |t-u*v| ≤ 6 := by
  have hu : |u| ≤ 3*Q := by
    have he := abs_sub_le u x 0
    rw [sub_zero,sub_zero,abs_of_nonneg hx,abs_sub_comm u] at he
    linarith [minor_error hq ex]
  have ha : |(x-u)*y| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg hy]
    linarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (x-u))]
  have hb : |u*(y-v)| ≤ 3 := by
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right hu (abs_nonneg (y-v))]
  have hw := abs_add_le ((x-u)*y) (u*(y-v))
  rw [show (x-u)*y + u*(y-v) = x*y-u*v by ring] at hw
  have ht := abs_sub_le t (x*y) (u*v)
  rw [abs_sub_comm t (x*y)] at ht
  linarith [minor_error hq ez]

/-- 分母 d 大于 1 时，两个大小条件中至少一个有两倍余量。 -/
private theorem slack (h : Basis p d) (hq : 1 ≤ Q) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (ht : (d:ℚ) ≤ r*s) (hx : Q ≤ r*p.X) (hy : Q ≤ s*p.Y)
    (ex : Q * (r*|p.X-7*p.NX|) ≤ 1) (ey : Q * (s*|p.Y-7*p.NY|) ≤ 1)
    (ez : Q * ((r*s)*|p.X*p.Y-7*p.NZ|) ≤ 1) (hd : d ≠ 1) :
    2*Q ≤ r*p.X ∨ 2*Q ≤ s*p.Y := by
  by_contra! hw
  have hr' : 0 < r := by linarith
  have hs' : 0 < s := by linarith
  rw [← abs_of_pos hr',← abs_mul,mul_sub] at ex
  rw [← abs_of_pos hs',← abs_mul,mul_sub] at ey
  rw [← abs_of_pos (mul_pos hr' hs'),← abs_mul,mul_sub,mul_mul_mul_comm r s p.X] at ez
  have ht' := tiny_product hq (by linarith) (by linarith) hw.1.le hw.2.le ex ey ez
  let w := 7*(p.NZ-7*p.NX*p.NY)
  have h6 : (r*s)*|w| ≤ 6 := by
    rw [← abs_of_pos (mul_pos hr' hs'),← abs_mul]
    convert ht' using 2
    unfold w
    ring
  obtain ⟨l,hl,hred⟩ := h.reduced
  have h6' := (mul_le_mul_of_nonneg_right ht (abs_nonneg w)).trans h6
  have hdp := h.smooth.pos
  rw [← abs_of_pos (by positivity : 0 < (d:ℚ)),← abs_mul,
    show (d:ℚ)*w = 7*l-7*↑(7*d*p.NX*p.NY:ℕ) by unfold w; push_cast; rw [← hl]; ring] at h6'
  obtain ⟨hlo,hhi⟩ := abs_le.mp h6'
  have hs1 : l < 7*d*p.NX*p.NY + 1 := by
    exact_mod_cast (show (l:ℚ) < ↑(7*d*p.NX*p.NY:ℕ)+1 by linarith)
  have hs2 : 7*d*p.NX*p.NY < l + 1 := by
    exact_mod_cast (show (↑(7*d*p.NX*p.NY:ℕ):ℚ) < l+1 by linarith)
  have he : l = 7*d*p.NX*p.NY := by omega
  apply hd
  apply hred.eq_one_of_dvd
  rw [he]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _

private theorem enlarged (hq : C*Q ≤ u)
    (hn : 0 ≤ z) (hs : x ≤ C*r) (hr : 0 ≤ r) (hQ : 0 ≤ Q)
    (hx : u*(r*z) ≤ 1) : Q*(x*z) ≤ 1 := by
  calc
    _ ≤ Q*(C*r*z) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hn) hQ
    _ = C*Q*(r*z) := by ring
    _ ≤ u*(r*z) := mul_le_mul_of_nonneg_right hq (mul_nonneg hr hn)
    _ ≤ 1 := hx

private theorem scaled_entry (hx : Budget b x) (hi : Smooth i)
    (hp : 0 < C) (hq : C*2^k ≤ Q) (hr : 1 ≤ r)
    (h1 : Q ≤ C*(i*x)) (h2 : (i:ℚ) ≤ C*r)
    (h4 : Q * (r*|x-7*n|) ≤ 1) :
    ∃ a, Entry k a ((i:ℚ)*x) (i*n) := by
  obtain ⟨a,ha⟩ := hi.budget hx
  have hi' := hi.pos
  refine ⟨a,ha,le_of_mul_le_mul_left (hq.trans h1) hp,?_⟩
  rw [scaled_error (g:=(i:ℚ)) (m:=n) (by positivity) (by simp : (i:ℚ)*n = (↑(i*n:ℕ):ℚ))]
  exact enlarged hq (abs_nonneg _) h2 (by linarith) (by positivity) h4

theorem Basis.recover (h : Basis p d) (room : RoomAt p d Q) (hc : Loss d C)
    (hq : C*2^k ≤ Q) : ∃ b, p.Has k b := by
  obtain ⟨a,ha⟩ := h.bx
  obtain ⟨c,hc'⟩ := h.by'
  obtain ⟨l,hl,_⟩ := h.reduced
  obtain ⟨r,s,hr,hs,ht,hx,hy,ex,ey,ez⟩ := room
  have hp : 0 < C := lt_of_lt_of_le zero_lt_one hc.one
  have hq' : 1 ≤ Q := (one_le_mul_of_one_le_of_one_le hc.one (one_le_pow₀ (by norm_num))).trans hq
  have hrnd : Rounded d r s p.X p.Y Q C := by
    by_cases hd : d = 1
    · rw [hd]
      exact round_free hr hs ha.pos.le hc'.pos.le hx hy hc.one hc.two (hc.free hd)
    rcases slack h hq' hr hs ht hx hy ex ey ez hd with h1|h2
    · exact (round_constrained h.smooth hs hr (by rwa [mul_comm s]) hc'.pos.le ha.pos.le hy h1
        hc.one hc.two (hc.constrained hd) (hc.odd hd)).swap
    · exact round_constrained h.smooth hr hs ht ha.pos.le hc'.pos.le hx h2
        hc.one hc.two (hc.constrained hd) (hc.odd hd)
  obtain ⟨i,j,hi,hj,⟨u,hu⟩,h1,h2,h3,h4,h5⟩ := hrnd
  obtain ⟨b,hb⟩ := scaled_entry ha hi hp hq hr h1 h3 ex
  obtain ⟨e,he⟩ := scaled_entry hc' hj hp hq hs h2 h4 ey
  have ep : (i:ℚ)*j*p.NZ = ↑(u*l:ℕ) := by
    rw [← Nat.cast_mul,hu,Nat.cast_mul,mul_comm (d:ℚ),mul_assoc,hl,Nat.cast_mul]
  refine ⟨b+e,i,j,i*p.NX,j*p.NY,u*l,by simp,by simp,ep,
    hb.mono le_rfl (by omega),he.mono le_rfl (by omega),hb.budget.mul he.budget,?_,?_⟩
  · have hq : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
    exact hb.large.trans (le_mul_of_one_le_right hb.budget.pos.le (hq.trans he.large))
  · have hpos := hi.pos
    have hpos' := hj.pos
    rw [mul_mul_mul_comm,show (i:ℚ)*j*(p.X*p.Y)-7*↑(u*l:ℕ) = i*j*(p.X*p.Y-7*p.NZ) by
      rw [← ep]; ring,abs_mul,abs_of_pos (by positivity : 0 < (i:ℚ)*j)]
    exact enlarged hq (abs_nonneg _) h5 (mul_nonneg (by linarith) (by linarith)) (by positivity) ez

theorem Basis.sufficient (h : Basis p d) (room : Room p d (k+1)) : ∃ b, p.Has k b := by
  apply h.recover room (C:=2)
  · exact ⟨by norm_num,le_rfl,by intros; norm_num,by intros; norm_num,by intros; right; norm_num⟩
  · rw [pow_succ,mul_comm]

#print axioms Basis.recover
#print axioms Basis.necessary
#print axioms Basis.sufficient

theorem Profile.Has.climb (start : p.Has 1 b) (finish : p.Has (k+2) c) :
    p.Has (k+1) (b+3*k) := by
  induction k with
  | zero => simpa using start
  | succ k ih =>
    exact (ih (finish.mono (by omega) le_rfl)).step finish

theorem Basis.budget (h : Basis p d) (start : p.Has 1 b) (room : Room p d (k+3)) :
    p.Has (k+1) (b+3*k) := by
  obtain ⟨_,last⟩ := h.sufficient room
  exact start.climb last

#print axioms Basis.budget

end GreatWave.ShortSteps
