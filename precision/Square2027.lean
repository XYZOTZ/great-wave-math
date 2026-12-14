module

public import SquareCases
public import SquareWitness
public import RatioBounds

/-!
约分后的有理数 z/D > 1，分子、分母都只含素因子 2 和 3。
原数最后通过第 8 档，平方至少通过第 2027 档。这里求最小的 D。
-/

@[expose] public section

namespace GreatWave.Square

set_option exponentiation.threshold 5000
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

structure Eligible (D z : ℕ) : Prop where
  pos : 0 < D
  large : D < z
  reduced : z.Coprime D
  factors : ∃ b : ℕ, z ∣ 6^b ∧ D ∣ 6^b
  fits : Fits D z

private theorem gap_pos {D z : ℕ} (hp : 0 < D) (hc : Nat.Coprime 7 z) :
    0 < gap D z := by
  have hn : z % (7*D) ≠ 0 := by
    intro he
    have hd := dvd_trans (dvd_mul_right 7 D) (Nat.dvd_of_mod_eq_zero he)
    exact (by decide : (7 : ℕ) ≠ 1) (hc.eq_one_of_dvd hd)
  have hlt := Nat.mod_lt z (show 0 < 7*D by positivity)
  exact lt_min (Nat.pos_of_ne_zero hn) (Nat.sub_pos_of_lt hlt)

theorem all_residues {D z : ℕ} (h : Eligible D z) (hu : D ≤ 3^644) :
    Listed D (z^2 % (7*D^2)) := by
  obtain ⟨b,hz,hd⟩ := h.factors
  have hc : Nat.Coprime 7 z := ((by decide : Nat.Coprime 7 6).pow_right b).coprime_dvd_right hz
  have hsq := gap_pos (pow_pos h.pos 2) (hc.pow_right 2)
  have hl : 2^2027 ≤ D^2 :=
    (Nat.le_mul_of_pos_right _ hsq).trans h.fits.2
  have hD : 1 < D := lt_of_lt_of_le (by decide +kernel : 1 < 2^8)
    ((Nat.le_mul_of_pos_right _ (gap_pos h.pos hc)).trans h.fits.1.1)
  rcases NearMinimum.reduced_powers h.reduced hz hd (lt_trans hD h.large) hD with
    ⟨a,i,rfl,rfl⟩ | ⟨a,i,rfl,rfl⟩
  · have hlo : 1014 ≤ i := by
      by_contra! hbad
      exact (by decide +kernel : (2^1013)^2 < 2^2027).not_ge
        (hl.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) 2))
    have hhi : i ≤ 1020 := by
      by_contra! hbad
      exact (by decide +kernel : 3^644 < 2^1021).not_ge
        ((Nat.pow_le_pow_right (by decide) hbad).trans hu)
    exact sound (Or.inl ⟨rfl,rfl⟩) (by omega) (checked_two i hlo hhi) h.fits
  · have hlo : 640 ≤ i := by
      by_contra! hbad
      exact (by decide +kernel : (3^639)^2 < 2^2027).not_ge
        (hl.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) 2))
    have hhi : i ≤ 644 := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hu
    exact sound (Or.inr ⟨rfl,rfl⟩) (by omega) (checked_three i hlo hhi) h.fits

private theorem first_rows {z : ℕ} (h : Eligible (2^1020) z) :
    Last 2028 ((2^1020)^2) (z^2) := by
  have hc := all_residues h (by decide +kernel)
  rcases hc with ⟨_,he|he⟩ | ⟨he,_⟩
  · unfold Last gap
    rw [he]
    decide +kernel
  · unfold Last gap
    rw [he]
    decide +kernel
  · exact False.elim ((by decide +kernel : (2:ℕ)^1020 ≠ 3^644) he)

theorem below_second {D z : ℕ} (h : Eligible D z) (hd : D < 3^644) :
    D = 2^1020 ∧ Last 2028 (D^2) (z^2) := by
  rcases all_residues h hd.le with ⟨he,_⟩|⟨he,_⟩
  · subst D; exact ⟨rfl,first_rows h⟩
  · exact False.elim (hd.ne he)

private theorem of_witness {p q i a s : ℕ}
    (hpq : (p = 3 ∧ q = 2) ∨ (p = 2 ∧ q = 3))
    (hD : q^i ≤ 3^644) (hw : Witness p (q^i) a s)
    (hs : 2^2027 * min s (7*(q^i)^2-s) ≤ (q^i)^2) : Eligible (q^i) (p^a) := by
  obtain ⟨ha,h8,he⟩ := hw
  have hq : 0 < q := by omega
  have hc : Nat.Coprime p q := by rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hp6 : p ∣ 6 := by rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hq6 : q ∣ 6 := by rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  refine ⟨pow_pos hq _, ?_, (hc.pow_left _).pow_right _, ⟨a+i,?_,?_⟩, h8, ?_⟩
  · exact lt_of_le_of_lt hD (lt_of_lt_of_le (by decide +kernel : 3^644 < 2^4096)
      (le_trans (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_left (by omega) a)))
  · exact dvd_trans (pow_dvd_pow_of_dvd hp6 a) (pow_dvd_pow _ (by omega))
  · exact dvd_trans (pow_dvd_pow_of_dvd hq6 i) (pow_dvd_pow _ (by omega))
  · unfold gap
    rwa [he]

/-- 平方至少通过第 2027 档时的最小分母。 -/
theorem minimum :
    (∃ z, Eligible (2^1020) z) ∧ ∀ D z, Eligible D z → 2^1020 ≤ D := by
  constructor
  · exact ⟨_, of_witness (q := 2) (i := 1020) (Or.inl ⟨rfl,rfl⟩)
      (by decide +kernel) row2361 (by decide +kernel)⟩
  · intro D z h
    rcases lt_or_ge D (3^644) with hd|hd
    · exact (below_second h hd).1.ge
    · exact le_trans (by decide +kernel : 2^1020 ≤ 3^644) hd

private theorem second_attained {a : ℕ} (w : Witness 2 (3^644) a (7*(3^644)^2-13040)) :
    ∃ z, Eligible (3^644) z ∧ Last 2027 ((3^644)^2) (z^2) := by
  refine ⟨_, of_witness (q := 3) (i := 644) (Or.inr ⟨rfl,rfl⟩)
    le_rfl w (by decide +kernel), ?_⟩
  have hs : gap ((3^644)^2) ((2^a)^2) = 13040 := by
    unfold gap
    rw [w.2.2]
    decide +kernel
  unfold Last
  rw [hs]
  decide +kernel

/-- 如果平方在第 2028 档也必须失效，最小分母会改变。 -/
theorem exact_minimum :
    (∃ z, Eligible (3^644) z ∧ Last 2027 ((3^644)^2) (z^2)) ∧
    ∀ D z, Eligible D z → Last 2027 (D^2) (z^2) → 3^644 ≤ D := by
  constructor
  · exact second_attained row13040
  · intro D z h he
    exact le_of_not_gt fun hd ↦ he.2.not_ge (below_second h hd).2.1

#print axioms all_residues
#print axioms minimum
#print axioms exact_minimum

end GreatWave.Square
