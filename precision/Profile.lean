import Bridge

/-!
一个解族保留 x、y、xy 各自与最近的 7 的倍数的比例。
X 和 Y 是参考值。乘积的参考编号允许为有理数，实际解中的三个编号全为自然数。
-/

open ATG.Tensor

namespace GreatWave.ShortSteps

structure Profile where
  X : ℚ
  Y : ℚ
  NX : ℕ
  NY : ℕ
  NZ : ℚ

def Profile.Has (p : Profile) (k b : ℕ) : Prop :=
  ∃ (g h : ℚ) (m n l : ℕ), g*p.NX = m ∧ h*p.NY = n ∧ (g*h)*p.NZ = l ∧
    Triple k b (g*p.X) (h*p.Y) m n l

variable {p : Profile} {b c k j m : ℕ} {x : ℚ}

theorem Profile.Has.within (h : p.Has k b) : Within 2 2 6 7 k b 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,r⟩ := h
  exact r.within

theorem Entry.mono (xok : Entry k b x m) (hj : j ≤ k) (hc : b ≤ c) : Entry j c x m := by
  have hq : (2:ℚ)^j ≤ 2^k := pow_le_pow_right₀ (by norm_num) hj
  refine ⟨?_,hq.trans xok.large,le_trans (mul_le_mul_of_nonneg_right hq (abs_nonneg _)) xok.close⟩
  obtain ⟨a,d,ha,hd,h1,h2,e⟩ := xok.budget
  exact ⟨a,d,ha,hd,dvd_trans h1 (pow_dvd_pow _ hc),dvd_trans h2 (pow_dvd_pow _ hc),e⟩

theorem Profile.Has.mono (h : p.Has k b) (hj : j ≤ k) (hc : b ≤ c) : p.Has j c := by
  obtain ⟨u,v,r,s,t,x,y,z,h1⟩ := h
  exact ⟨u,v,r,s,t,x,y,z,h1.first.mono hj hc,h1.second.mono hj hc,h1.product.mono hj hc⟩

/-- 同一族在两位后仍有解，下一位就能在原预算加 3 内做到，且不必换族。 -/
theorem Profile.Has.step (early : p.Has k b) (late : p.Has (k+2) c) :
    p.Has (k+1) (b+3) := by
  obtain ⟨a,d,m,n,l,ex,ey,ez,r⟩ := early
  obtain ⟨a',d',m',n',l',ex',ey',ez',r'⟩ := late
  have ha : a ≠ 0 := by
    intro h
    have h1 := r.first.budget.pos
    rw [h,zero_mul] at h1
    exact lt_irrefl _ h1
  have hd : d ≠ 0 := by
    intro h
    have h1 := r.second.budget.pos
    rw [h,zero_mul] at h1
    exact lt_irrefl _ h1
  let g := a'/a
  let h := d'/d
  have ga : g*a = a' := div_mul_cancel₀ _ ha
  have hb : h*d = d' := div_mul_cancel₀ _ hd
  have hr' : Triple (k+2) c (g*(a*p.X)) (h*(d*p.Y)) m' n' l' := by
    rwa [← mul_assoc,ga,← mul_assoc,hb]
  have hm : g*m = m' := by rw [← ex,← mul_assoc,ga,ex']
  have hn : h*n = n' := by rw [← ey,← mul_assoc,hb,ey']
  have hl : g*h*l = l' := by
    rw [← ez,← mul_assoc,mul_mul_mul_comm g h a d,ga,hb,ez']
  obtain ⟨u,v,i,j,s,e1,e2,e3,r0⟩ := interpolate r hr' hm hn hl
  refine ⟨u*a,v*d,i,j,s,?_,?_,?_,?_⟩
  · rw [mul_assoc,ex,e1]
  · rw [mul_assoc,ey,e2]
  · rw [mul_mul_mul_comm u a v d,mul_assoc,ez,e3]
  · rwa [mul_assoc,mul_assoc v]

#print axioms Profile.Has.step

end GreatWave.ShortSteps
