import Lattice

/-!
模数 7。每档精度任选一个合格点，指数不可能始终只作小幅调整。
更精确地，前后两点的指数差给出的乘积 2^|Δi| · 3^|Δj| 无穷多次超过 6·2^k。
-/

namespace GreatWave.Lattice

def stepWeight (i j u v : ℕ) : ℕ :=
  2^(i-u+(u-i)) * 3^(j-v+(v-j))

private def Large (i j : ℕ) := max (2^i) (3^j)
private def Small (i j : ℕ) := min (2^i) (3^j)

variable {Q a b c d h l k i j u v : ℕ}

private theorem orient (ha : 0 < a) (hd : 0 < d) (hl : 0 < l)
    (hlow : Q * a ≤ b) (hhigh : Q * d ≤ c)
    (gap : h < Q * Q) (e : l*c*b = h*a*d) : False := by
  have hh : Q*Q*(a*d) ≤ h*(a*d) := calc
    Q*Q*(a*d) = Q*d*(Q*a) := by ring
    _ ≤ c*b := Nat.mul_le_mul hhigh hlow
    _ ≤ l*(c*b) := Nat.le_mul_of_pos_left _ hl
    _ = h*(a*d) := by rw [← mul_assoc,e,mul_assoc]
  exact (not_le.mpr gap) (Nat.le_of_mul_le_mul_right hh (Nat.mul_pos ha hd))

private theorem sum_bound (x y : ℕ) (hx : 0 < x) (hy : 0 < y) : x+y ≤ x*y+1 := by
  have h := Nat.mul_le_mul_right (y-1) (show 1 ≤ x by omega)
  rw [one_mul,Nat.mul_sub,Nat.mul_one] at h
  have hxy := Nat.le_mul_of_pos_right x hy
  omega

private theorem step_factors (hk : 3 ≤ k) (hx : Hit k i j) (hy : Hit (k+1) u v)
    (hb : stepWeight i j u v ≤ 6 * 2^k) :
    ∃ h l : ℕ, 0 < l ∧ h+l < 7*2^k ∧ l * Large u v * Small i j = h * Large i j * Small u v := by
  let h := 2^(u-i)*3^(j-v)
  let l := 2^(i-u)*3^(v-j)
  have hp : 0 < h := by unfold h; positivity
  have lp : 0 < l := by unfold l; positivity
  have hl : h*l = stepWeight i j u v := by
    unfold stepWeight h l
    rw [pow_add,pow_add]
    ring
  have e : l * 2^u * 3^j = h * 2^i * 3^v := by
    unfold h l
    have e2 : 2^(i-u)*2^u = 2^(u-i)*2^i := by
      rw [← pow_add,← pow_add,show i-u+u=u-i+i by omega]
    have e3 : 3^(v-j)*3^j = 3^(j-v)*3^v := by
      rw [← pow_add,← pow_add,show v-j+j=j-v+v by omega]
    calc
      _ = (2^(i-u)*2^u)*(3^(v-j)*3^j) := by ring
      _ = _ := by rw [e2,e3]; ring
  have eh : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hlt : h+l < 7*2^k := by
    apply lt_of_le_of_lt (sum_bound h l hp lp)
    rw [hl]
    omega
  have hq : 7*2^k < 2^k*2^k :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have h1 := ((hit_test (by omega) hx.1 hx.2.1).mp hx).1
  have h2 := ((hit_test (by omega) hy.1 hy.2.1).mp hy).1
  have h3 : 2^k * min (2^u) (3^v) ≤ max (2^u) (3^v) :=
    le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))) h2
  unfold Large Small
  rcases Nat.le_total (2^i) (3^j) with h4|h4 <;>
    rcases Nat.le_total (2^u) (3^v) with h5|h5
  · rw [min_eq_left h4,max_eq_right h4,min_eq_left h5,max_eq_right h5]
    exact ⟨l,h,hp,by omega,by rw [mul_right_comm, mul_right_comm l]; exact e.symm⟩
  · rw [min_eq_left h4,max_eq_right h4] at h1
    rw [min_eq_right h5,max_eq_left h5] at h3
    exact (orient (by positivity) (by positivity) lp h1 h3 (by omega) e).elim
  · rw [min_eq_right h4,max_eq_left h4] at h1
    rw [min_eq_left h5,max_eq_right h5] at h3
    have e' : h*3^v*2^i = l*3^j*2^u := by rw [mul_right_comm, mul_right_comm l]; exact e.symm
    exact (orient (by positivity) (by positivity) hp h1 h3 (by omega) e').elim
  · rw [min_eq_right h4,max_eq_left h4,min_eq_right h5,max_eq_left h5]
    exact ⟨h,l,lp,hlt,e⟩

private def errorNum (a b : ℕ) (n : ℤ) : ℕ := ((a:ℤ) - 7*n*b).natAbs

private theorem mark (hk : 0 < k) (x : Hit k i j) :
    ∃ n : ℤ, 2^k * errorNum (Large i j) (Small i j) n ≤ Small i j := by
  obtain ⟨n,hn⟩ := ((hit_test hk x.1 x.2.1).mp x).2
  refine ⟨-n,?_⟩
  unfold errorNum Large Small
  rwa [show 7 * -n * (min (2^i) (3^j) : ℕ) =
      -((min (2^i) (3^j) : ℕ)*(7*n)) by ring, sub_neg_eq_add]

private theorem positive_error (i j : ℕ) (n : ℤ) :
    0 < errorNum (Large i j) (Small i j) n := by
  apply Int.natAbs_pos.mpr
  intro he
  have h7 : (7:ℤ) ∣ (Large i j : ℤ) :=
    ⟨n*Small i j,by rw [← mul_assoc]; exact sub_eq_zero.mp he⟩
  have hn : 7 ∣ Large i j := by exact_mod_cast h7
  have hc : Nat.Coprime 7 (Large i j) := by
    unfold Large
    rcases Nat.le_total (2^i) (3^j) with h|h
    · rw [max_eq_right h]
      exact (by decide : Nat.Coprime 7 3).pow_right j
    · rw [max_eq_left h]
      exact (by decide : Nat.Coprime 7 2).pow_right i
  exact (by decide : (7:ℕ) ≠ 1) (hc.eq_one_of_dvd hn)

private theorem relative_error {m n : ℤ} (hl : 0 < l)
    (e : l*c*b = h*a*d) (hm : (l:ℤ)*m = (h:ℤ)*n) :
    errorNum c d m * a = errorNum a b n * c := by
  have e' : (l:ℤ)*c*b = (h:ℤ)*a*d := by exact_mod_cast e
  have h1 : m*d*(a:ℤ) = n*b*(c:ℤ) := by
    apply mul_left_cancel₀ (by exact_mod_cast (show l ≠ 0 by omega) : (l:ℤ) ≠ 0)
    calc
      _ = (l:ℤ)*m*d*a := by ring
      _ = n*((h:ℤ)*a*d) := by rw [hm]; ring
      _ = _ := by rw [← e']; ring
  have eq : ((c:ℤ) - 7*m*d)*a = ((a:ℤ) - 7*n*b)*c := calc
    _ = (c:ℤ)*a - 7*(m*d*a) := by ring
    _ = _ := by rw [h1]; ring
  simpa only [errorNum,Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs eq

private theorem same_error {n m : ℤ} (hk : 3 ≤ k)
    (hx : Hit k i j) (hy : Hit (k+1) u v) (hb : stepWeight i j u v ≤ 6 * 2^k)
    (hn : 2^k * errorNum (Large i j) (Small i j) n ≤ Small i j)
    (hm : 2^(k+1) * errorNum (Large u v) (Small u v) m ≤ Small u v) :
    errorNum (Large u v) (Small u v) m * Large i j =
    errorNum (Large i j) (Small i j) n * Large u v := by
  obtain ⟨h,l,hl,hgap,e⟩ := step_factors hk hx hy hb
  have hm' := le_trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k))) hm
  apply relative_error hl e
  exact rigid_multiples (by unfold Small; positivity) (by unfold Small; positivity)
    e hgap hn hm'

private theorem next_step (I J : ℕ → ℕ) (hit : ∀ k, 0 < k → Hit k (I k) (J k))
    {n t : ℕ} (hn : 3 ≤ n) (hnt : n ≤ t)
    (ht : Large (I n) (J n) < 2^t * 2^t) :
    ∃ k, n ≤ k ∧ k < t ∧ 6 * 2^k < stepWeight (I k) (J k) (I (k+1)) (J (k+1)) := by
  by_contra! h
  let A := fun k => Large (I k) (J k)
  let B := fun k => Small (I k) (J k)
  obtain ⟨z,hz⟩ := mark (k:=n) (by omega) (hit n (by omega))
  have path (w : ℕ) (hw : n+w ≤ t) :
      ∃ m : ℤ, 2^(n+w) * errorNum (A (n+w)) (B (n+w)) m ≤ B (n+w) ∧
        errorNum (A (n+w)) (B (n+w)) m * A n = errorNum (A n) (B n) z * A (n+w) := by
    induction w with
    | zero => exact ⟨z,hz,rfl⟩
    | succ w ih =>
      obtain ⟨p,hp,ep⟩ := ih (by omega)
      have x := hit (n+w) (by omega)
      have y := hit (n+w+1) (by omega)
      obtain ⟨m,hm⟩ := mark (by omega) y
      have eq := same_error (by omega) x y (h (n+w) (by omega) (by omega)) hp hm
      refine ⟨m,hm,?_⟩
      apply Nat.mul_right_cancel (show 0 < A (n+w) by unfold A Large; positivity)
      change errorNum (A (n+w+1)) (B (n+w+1)) m * A (n+w) =
          errorNum (A (n+w)) (B (n+w)) p * A (n+w+1) at eq
      rw [← Nat.add_assoc, mul_right_comm,eq,mul_right_comm,ep,mul_right_comm]
  obtain ⟨m,hm,em⟩ := path (t-n) (by omega)
  rw [Nat.add_sub_of_le hnt] at hm em
  have xt := hit t (by omega)
  have h1 : 2^t * B t ≤ A t := ((hit_test (by omega) xt.1 xt.2.1).mp xt).1
  have h2 : 2^t * 2^t * errorNum (A t) (B t) m ≤ A t := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ hm).trans h1
  have h3 : A t ≤ errorNum (A t) (B t) m * A n := by
    rw [em]
    exact Nat.le_mul_of_pos_left _ (positive_error _ _ _)
  rw [mul_comm] at h3
  exact (not_le.mpr ht) (Nat.le_of_mul_le_mul_right (h2.trans h3) (positive_error _ _ _))

/-- 已知起点的指数，就能给出最迟必须发生大改动的档位。 -/
theorem jump_before (I J : ℕ → ℕ) (hit : ∀ k, 0 < k → Hit k (I k) (J k))
    {n t : ℕ} (hn : 3 ≤ n) (hnt : n ≤ t)
    (ht : max (2^(I n)) (3^(J n)) < 4^t) :
    ∃ k, n ≤ k ∧ k < t ∧ 6 * 2^k < stepWeight (I k) (J k) (I (k+1)) (J (k+1)) := by
  rw [show 4=2*2 by decide,mul_pow] at ht
  exact next_step I J hit hn hnt ht

/-- 每档任取一个合格点，也必然无穷多次发生大改动。 -/
theorem infinitely_many_jumps (I J : ℕ → ℕ) (hit : ∀ k, 0 < k → Hit k (I k) (J k))
    (n : ℕ) :
    ∃ k, n ≤ k ∧ 6 * 2^k < stepWeight (I k) (J k) (I (k+1)) (J (k+1)) := by
  let s := n+3
  let t := s + max (I s) (J s) + 1
  have h : max (2^(I s)) (3^(J s)) < 4^t := by
    apply max_lt
    · exact lt_of_le_of_lt (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
        ((Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mpr (by unfold t; omega))
    · exact lt_of_le_of_lt (Nat.pow_le_pow_left (by decide : 3 ≤ 4) _)
        ((Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mpr (by unfold t; omega))
  obtain ⟨k,hk,_,hj⟩ := jump_before I J hit (n:=s) (by unfold s; omega) (by unfold t; omega) h
  exact ⟨k,by unfold s at hk; omega,hj⟩

#print axioms jump_before
#print axioms infinitely_many_jumps

end GreatWave.Lattice
