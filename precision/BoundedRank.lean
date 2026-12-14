import ATG_MixedBase

/-!
将“存在某个分母”细化到指定预算。精度 k 表示每一项的误差至多为 1 / 2^k。
-/

namespace ATG.Tensor

def Within (n d C M k b r : Nat) : Prop :=
  ∃ D : Nat, 0 < D ∧ D ∣ C^b ∧ ∃ A : Table d, Good n M 1 (2^k) D A ∧
    ∃ terms : List (Factor d), terms.length = r ∧
      ∀ xs i, xs.length = n → (A xs i : Rat) = evaluate terms xs i

theorem exists_within_iff (n d C M k r : Nat) :
    (∃ b, Within n d C M k b r) ↔ Realizable n d C M 1 (2^k) r := Iff.rfl

theorem within_mono {n d C M k b b' r : Nat} (h : Within n d C M k b r) (hb : b ≤ b') :
    Within n d C M k b' r := by
  obtain ⟨D,hD,hd,hA⟩ := h
  exact ⟨D,hD,Nat.dvd_trans hd (Nat.pow_dvd_pow _ hb),hA⟩

/-- 取足够大的整数倍 X，沿用商和余数构造。 -/
theorem two_linear (n d C M k m : Nat) (hc : 2 ≤ C) (hm : 2 ≤ M) (hmc : M ≤ C^m) :
    Within n d C M k ((m+k)*(cap n d+1)) 2 := by
  let X := M*2^k
  let D := C^((m+k)*(cap n d+1))
  have hx : 2*2^k ≤ X := Nat.mul_le_mul_right _ hm
  have hd : X^(cap n d+1) ≤ D := by
    unfold D
    rw [Nat.pow_mul, Nat.pow_add C m k]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul hmc (Nat.pow_le_pow_left hc k)) _
  exact ⟨D,Nat.pow_pos (by omega),Nat.dvd_refl _,numerator n X D,
    large_denominator n d M 1 _ D X (by decide) (Nat.pow_pos (by decide))
      (Nat.dvd_mul_right _ _) hx hd,
    [mainFactor n X D, correction n X D],rfl,fun xs i _ => two_terms n X D xs i⟩

/-- 如果 M 整除 C 的某个幂，令 X 也取 C 的幂，第二项恒为零。 -/
theorem one_linear (n d C M k e : Nat) (hc : 2 ≤ C) (he : M ∣ C^e) :
    Within n d C M k ((e+(k+1))*(cap n d+1)) 1 := by
  let X := C^(e+(k+1))
  let D := X^(cap n d+1)
  have hx : 2*2^k ≤ X := by
    rw [Nat.mul_comm, ← Nat.pow_succ]
    exact Nat.le_trans (Nat.pow_le_pow_left hc _)
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
  have hm : M ∣ X := Nat.dvd_trans he (Nat.pow_dvd_pow _ (Nat.le_add_right _ _))
  exact ⟨D,Nat.pow_pos (Nat.pow_pos (by omega)),by rw [Nat.pow_mul]; exact Nat.dvd_refl _,
    numerator n X D,large_denominator n d M 1 _ D X (by decide) (Nat.pow_pos (by decide))
      hm hx (Nat.le_refl _),[mainFactor n X D],rfl,fun xs i _ => exact_power n X xs i⟩

/-- 在二阶子式的两个非对角分子中，选绝对值较大的一个。
它整除 D²，且与 D 的某个整数倍相差很小。模数条件排除了差为零。 -/
theorem extract_large {n d C M k b : Nat} (hn : 0 < n) (hd : 2 ≤ d)
    (hbad : ¬ ∃ e : Nat, M ∣ C^e) (h : Within n d C M k b 1) :
    ∃ (D : Nat) (x z : Int), 0 < D ∧ D ∣ C^b ∧ D ≤ x.natAbs ∧
      x.natAbs ∣ D*D ∧ x + ↑D * z ≠ 0 ∧ 2^k * (x + ↑D * z).natAbs ≤ D := by
  obtain ⟨D,hD,hdiv,A,hA,terms,hlen,ev⟩ := h
  obtain ⟨f,rfl⟩ := List.length_eq_one_iff.mp hlen
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let row := fun a : Fin d => List.replicate n a
  have ne : row i ≠ row j := by
    unfold row
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp [List.replicate_succ, i, j]
  have entry_eq (a c : Fin d) :
      (A (row a) c : Rat) = productRows f.rows (row a) * f.last c := by
    rw [ev _ _ (List.length_replicate)]
    simp [evaluate, Rat.add_zero, row]
  have prod : (A (row i) j).natAbs * (A (row j) i).natAbs = D*D := by
    have h : A (row i) j * A (row j) i = A (row i) i * A (row j) j := by
      apply Rat.intCast_inj.mp
      rw [Rat.intCast_mul, Rat.intCast_mul, entry_eq, entry_eq, entry_eq, entry_eq]
      grind
    unfold row at h ⊢
    rw [hA.1,hA.1] at h
    simpa [Int.natAbs_mul] using congrArg Int.natAbs h
  have take (a c : Fin d) (hne : row a ≠ row c) (hl : D ≤ (A (row a) c).natAbs)
      (hv : (A (row a) c).natAbs ∣ D*D) :
      ∃ x z : Int, D ≤ x.natAbs ∧ x.natAbs ∣ D*D ∧ x + ↑D * z ≠ 0 ∧
        2^k * (x + ↑D * z).natAbs ≤ D := by
    obtain ⟨u,hu⟩ := hA.2 _ _ List.length_replicate hne
    refine ⟨_,↑M*u,hl,hv,?_,by simpa [Int.ofNat_eq_natCast] using hu⟩
    intro he
    have hm : (M : Int) ∣ A (row a) c := by
      have hh : A (row a) c = -(↑D * (↑M * u)) := by omega
      exact ⟨-(↑D*u), by rw [hh,Int.mul_neg]; congr 1; ac_rfl⟩
    have hm' := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hm)
    apply hbad
    refine ⟨b+b, ?_⟩
    rw [Nat.pow_add]
    exact Nat.dvd_trans hm' (Nat.dvd_trans hv (Nat.mul_dvd_mul hdiv hdiv))
  have ex : ∃ x z : Int, D ≤ x.natAbs ∧ x.natAbs ∣ D*D ∧ x + ↑D * z ≠ 0 ∧
      2^k * (x + ↑D * z).natAbs ≤ D := by
    by_cases hi : D ≤ (A (row i) j).natAbs
    · exact take i j ne hi ⟨_,prod.symm⟩
    · have hj : D ≤ (A (row j) i).natAbs := by
        apply Nat.le_of_not_lt
        intro hh
        have hlt := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (A (row j) i).natAbs
          (show (A (row i) j).natAbs ≤ D by omega)) (Nat.mul_lt_mul_of_pos_left hh hD)
        exact (Nat.ne_of_lt hlt) prod
      exact take j i ne.symm hj ⟨_,by rw [Nat.mul_comm (A (row j) i).natAbs]; exact prod.symm⟩
  obtain ⟨x,z,hx⟩ := ex
  exact ⟨D,x,z,hD,hdiv,hx⟩

end ATG.Tensor
