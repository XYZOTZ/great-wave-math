import Init

/-!
A standalone Lean 4 proof of the odd-factor obstruction in the two-error
Reproduction: Lean 4.34.1; run `lean -t 0 ATG_OddModulus.lean`.
shared-diagonal experiment. The denominators have been cleared. No Mathlib,
OpenAI theorem, or external mathematical assumption is imported.
-/

namespace ATG

private theorem factor_two_power (n x y : Nat) (h : x * y = 2 ^ n) :
    ∃ i : Nat, x = 2 ^ i := by
  induction n generalizing x y with
  | zero =>
    have hx : x ∣ 1 := ⟨y, by simpa using h.symm⟩
    exact ⟨0, Nat.dvd_one.mp hx⟩
  | succ n ih =>
    by_cases he : 2 ∣ x
    · obtain ⟨z, rfl⟩ := he
      have hz : z * y = 2 ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc] at h
        exact Nat.eq_of_mul_eq_mul_left (by decide) h
      obtain ⟨i, hi⟩ := ih z y hz
      exact ⟨i + 1, by rw [hi, Nat.pow_succ, Nat.mul_comm]⟩
    · have hm : x % 2 = 1 := by omega
      have hc : x.Coprime 2 := by
        unfold Nat.Coprime
        rw [Nat.gcd_comm x 2, Nat.gcd_rec, hm]
        decide
      have hx : x ∣ 2 ^ (n+1) := ⟨y, h.symm⟩
      exact ⟨0, (hc.pow_right _).eq_one_of_dvd hx⟩

private theorem denominator_dvd_one_of_pair (b : Nat) (x y : Int)
    (h : x * y = (Int.ofNat (2 ^ b)) * (Int.ofNat (2 ^ b))) :
    Int.ofNat (2 ^ b) ∣ x ∨ Int.ofNat (2 ^ b) ∣ y := by
  have hNat : x.natAbs * y.natAbs = 2 ^ (b + b) := by
    simpa [Int.natAbs_mul, Nat.pow_add] using congrArg Int.natAbs h
  obtain ⟨i, hi⟩ := factor_two_power (b+b) x.natAbs y.natAbs hNat
  obtain ⟨j, hj⟩ := factor_two_power (b+b) y.natAbs x.natAbs
    (by simpa [Nat.mul_comm] using hNat)
  have hij : 2 ^ (i+j) = (2 : Nat) ^ (b+b) := by
    simpa [hi, hj, Nat.pow_add] using hNat
  have hsum : i+j = b+b := (Nat.pow_right_inj (by decide : 1 < (2 : Nat))).mp hij
  have th (k : Nat) (z : Int) (hk : b ≤ k) (hz : z.natAbs = 2^k) :
      Int.ofNat (2 ^ b) ∣ z := by
    apply Int.dvd_natAbs.mp
    apply Int.natCast_dvd_natCast.mpr
    rw [hz]
    exact Nat.pow_dvd_pow 2 hk
  by_cases hb : b ≤ i
  · exact Or.inl (th i x hb hi)
  · exact Or.inr (th j y (by omega) hj)

private theorem near_dvd_becomes_exact (D x M t : Int)
    (hx : D ∣ x) (he : (x + D * (M * t)).natAbs < D.natAbs) :
    x = -(D * (M * t)) := by
  have hd : D ∣ x + D * (M * t) := Int.dvd_add hx ⟨M*t, rfl⟩
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd he
  omega

/-- The cleared two-by-two minor obstruction, for every denominator exponent
and every modulus M having a divisor q > 1 coprime with 2. The off-diagonal
numerators are x and y; the diagonal numerators are both D = 2^b. -/
theorem oddFactorObstruction (b M q : Nat) (hq : 1 < q)
    (hcop : q.Coprime 2) (hqM : q ∣ M)
    (x y u v : Int)
    (hprod : x * y = Int.ofNat (2 ^ b) * Int.ofNat (2 ^ b))
    (hx : (x + Int.ofNat (2 ^ b) * (Int.ofNat M * u)).natAbs < 2 ^ b)
    (hy : (y + Int.ofNat (2 ^ b) * (Int.ofNat M * v)).natAbs < 2 ^ b) :
    False := by
  let D : Int := Int.ofNat (2 ^ b)
  have hD : D.natAbs = 2 ^ b := rfl
  have hqInt : Int.ofNat q ∣ Int.ofNat M :=
    Int.natCast_dvd_natCast.mpr hqM
  have hforce (z t : Int) (hz : D ∣ z)
      (he : (z + D * (Int.ofNat M * t)).natAbs < 2 ^ b) :
      Int.ofNat q ∣ z := by
    have hf := near_dvd_becomes_exact D z (Int.ofNat M) t hz (by simpa [hD] using he)
    rw [hf]
    obtain ⟨c, hc⟩ := hqInt
    rw [hc]
    exact ⟨-(D*c*t), by rw [Int.mul_neg]; congr 1; ac_rfl⟩
  have hdvd : Int.ofNat q ∣ x * y := by
    rcases denominator_dvd_one_of_pair b x y hprod with h | h
    · exact Int.dvd_mul_of_dvd_left (hforce x u h hx)
    · exact Int.dvd_mul_of_dvd_right (hforce y v h hy)
  have hqD : q ∣ (2 ^ b : Nat) * 2 ^ b := by
    rw [hprod] at hdvd
    exact Int.natCast_dvd_natCast.mp (by simpa using hdvd)
  have hcopD : q.Coprime ((2 ^ b : Nat) * 2 ^ b) := by
    rw [← Nat.pow_add]
    exact hcop.pow_right _
  have h1 := hcopD.eq_one_of_dvd hqD
  omega

theorem modulusSevenObstruction (b : Nat) (x y u v : Int)
    (hprod : x * y = Int.ofNat (2 ^ b) * Int.ofNat (2 ^ b))
    (hx : (x + Int.ofNat (2 ^ b) * (7 * u)).natAbs < 2 ^ b)
    (hy : (y + Int.ofNat (2 ^ b) * (7 * v)).natAbs < 2 ^ b) : False :=
  oddFactorObstruction b 7 7 (by decide) (by decide) (by decide) x y u v hprod hx hy

end ATG

#print axioms ATG.oddFactorObstruction
#print axioms ATG.modulusSevenObstruction


namespace ATG

/-- A common-numerator two-term construction for every size, every modulus
at least two and every tolerance 1/K. The two terms are P(i)*u(j) and v(j).
The conclusion encodes error at most 1/K after division by the dyadic D. -/
theorem twoTermMatrixConstruction (M K d : Nat) (hM : 2 ≤ M) (hK : 0 < K) :
    ∃ b : Nat, ∃ P u v : Fin d → Nat,
      (∀ i, P i * u i + v i = 2 ^ b) ∧
      (∀ i j : Fin d, i ≠ j → ∃ g : Int, Int.ofNat M ∣ g ∧
        K * (Int.ofNat (P i * u j + v j) + Int.ofNat (2 ^ b) * g).natAbs ≤ 2 ^ b) := by
  let X := M * K
  have hX : 2 * K ≤ X := Nat.mul_le_mul_right K hM
  have hXpos : 0 < X := by omega
  let b := 2 * K * X ^ d
  let D := 2 ^ b
  have hDb : b ≤ D := Nat.le_of_lt Nat.lt_two_pow_self
  have hP (i : Fin d) : 2 * K * X ^ i.val ≤ D := by
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hXpos (Nat.le_of_lt i.isLt))) hDb
  refine ⟨b, (fun i => X ^ i.val), (fun j => D / X ^ j.val), (fun j => D % X ^ j.val), ?_, ?_⟩
  · intro i
    exact Nat.add_comm .. |>.trans (Nat.mod_add_div D (X ^ i.val))
  · intro i j hij
    let p := X ^ i.val
    let q := X ^ j.val
    let u := D / q
    let r := D % q
    have hq : 0 < q := Nat.pow_pos hXpos
    have hr : r < q := Nat.mod_lt _ hq
    have hdiv : r + q * u = D := Nat.mod_add_div D q
    change ∃ g : Int, Int.ofNat M ∣ g ∧
      K * (Int.ofNat (p * u + r) + Int.ofNat D * g).natAbs ≤ D
    have hne : i.val ≠ j.val := fun hh => hij (Fin.ext hh)
    by_cases hlt : i.val < j.val
    · have hijS : i.val + (j.val - i.val) = j.val := by omega
      have hqp : q = p * X ^ (j.val-i.val) := by
        dsimp [p,q]
        rw [← Nat.pow_add, hijS]
      have hexp : 1 ≤ j.val-i.val := by omega
      have hxpow : X ≤ X^(j.val-i.val) := by
        simpa using (Nat.pow_le_pow_right hXpos hexp)
      have hqp' : 2*K*p ≤ q := by
        calc
          2*K*p = p*(2*K) := by ac_rfl
          _ ≤ p*X^(j.val-i.val) := Nat.mul_le_mul_left p (Nat.le_trans hX hxpow)
          _ = q := hqp.symm
      have hpU : (2*K*p)*u ≤ q*u := Nat.mul_le_mul_right u hqp'
      have hqU : q*u ≤ D := by omega
      have hKr : (2*K)*r ≤ D := by
        exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt hr)) (hP j)
      have hresult : K * (p*u+r) ≤ D := by
        have hleft : 2 * (K * (p*u)) ≤ D := by
          rw [← Nat.mul_assoc 2 K, ← Nat.mul_assoc (2*K) p]
          exact Nat.le_trans hpU hqU
        have hright : 2 * (K*r) ≤ D := by simpa [Nat.mul_assoc] using hKr
        rw [Nat.mul_add]
        omega
      exact ⟨0, ⟨0, by simp⟩, by rw [Int.mul_zero, Int.add_zero]; exact hresult⟩
    · have hlt' : j.val < i.val := by omega
      let L := X ^ (i.val-j.val)
      have hjiS : j.val + (i.val-j.val) = i.val := by omega
      have hpq : q * L = p := by
        dsimp [p,q,L]
        rw [← Nat.pow_add, hjiS]
      have hL : 0 < L := Nat.pow_pos hXpos
      have hML : M ∣ L := by
        have h1 : M ∣ X := ⟨K, rfl⟩
        have h2 : X ∣ L := by
          obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (show i.val - j.val ≠ 0 by omega)
          exact ⟨X^e, by simp [L, he, Nat.pow_succ, Nat.mul_comm]⟩
        exact Nat.dvd_trans h1 h2
      have hs : p * u + r + ((L-1)*r) = D*L := by
        calc
          p*u+r+((L-1)*r) = (q*u)*L + L*r := by
            rw [← hpq]
            have hEq : r + (L-1)*r = L*r := by
              calc
                r + (L-1)*r = (1+(L-1))*r := by simp [Nat.add_mul]
                _ = L*r := by congr 1; omega
            rw [Nat.mul_right_comm q L u, Nat.add_assoc, hEq]
          _ = D*L := by rw [Nat.mul_comm L r, ← Nat.add_mul, Nat.add_comm, hdiv]
      have herror : (Int.ofNat (p*u+r)+Int.ofNat D * (-Int.ofNat L)).natAbs = (L-1)*r := by
        have hss : (↑(p*u+r) : Int) + ↑((L-1)*r) = (↑D : Int) * ↑L := by
          rw [← Int.natCast_add, ← Int.natCast_mul, hs]
        have hh : (↑(p*u+r) : Int) + ↑D * (-↑L) = -↑((L-1)*r) := by
          rw [Int.mul_neg]
          omega
        change ((↑(p*u+r) : Int) + ↑D * (-↑L)).natAbs = (L-1)*r
        simpa only [Int.natAbs_neg, Int.natAbs_natCast] using congrArg Int.natAbs hh
      refine ⟨-Int.ofNat L, ?_, ?_⟩
      · obtain ⟨c,hc⟩ := hML
        refine ⟨-Int.ofNat c, ?_⟩
        change -(↑L : Int) = (↑M : Int) * -(↑c)
        rw [Int.mul_neg, ← Int.natCast_mul, hc]
      · rw [herror]
        have hbnd : (L-1)*r ≤ p := by
          calc
            (L-1)*r ≤ L*q := Nat.mul_le_mul (by omega) (Nat.le_of_lt hr)
            _ = p := by rw [Nat.mul_comm, hpq]
        have hKP : K*p ≤ 2*K*p := by
          exact Nat.mul_le_mul_right p (by omega)
        exact Nat.le_trans (Nat.mul_le_mul_left K hbnd) (Nat.le_trans hKP (hP i))

end ATG

#print axioms ATG.twoTermMatrixConstruction

