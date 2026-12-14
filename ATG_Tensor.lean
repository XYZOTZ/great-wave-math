import ATG_OddModulus
import Std

/-!
公共对角线的最小有理外积秩。前 n 个指标组成一个列表，最后一项单列。
分母为 2 的幂，比较误差时全程使用整数。
-/

namespace ATG.Tensor

variable {d : Nat}

def weight (B i : Nat) := i + B * (i*i)

def total (f : Nat → Nat) : List (Fin d) → Nat
  | [] => 0
  | i :: xs => f i.val + total f xs

theorem total_const (f : Nat → Nat) (n : Nat) (i : Fin d) :
    total f (List.replicate n i) = n * f i.val := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [List.replicate_succ, total, ih, Nat.succ_mul, Nat.add_comm]

theorem total_le (f : Nat → Nat) (c : Nat)
    (hf : ∀ i : Fin d, f i.val ≤ c) (xs : List (Fin d)) :
    total f xs ≤ xs.length * c := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    rw [List.length_cons, Nat.succ_mul, total, Nat.add_comm]
    exact Nat.add_le_add ih (hf i)

private theorem convex (i k : Nat) :
    2*k*i ≤ i*i + k*k ∧ (2*k*i = i*i + k*k → i = k) := by
  have aux (a b : Nat) (h : a ≤ b) :
      2*a*b ≤ b*b + a*a ∧ (2*a*b = b*b + a*a → a = b) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : (a+t)*(a+t) + a*a = 2*a*(a+t) + t*t := by grind
    rw [e]
    constructor
    · omega
    · intro he
      by_cases ht : t = 0
      · omega
      · have := Nat.mul_pos (show 0 < t by omega) (show 0 < t by omega)
        omega
  rcases Nat.le_total k i with h|h
  · exact ⟨(aux k i h).1, fun e => ((aux k i h).2 e).symm⟩
  · rw [Nat.mul_right_comm 2 k i, Nat.add_comm]
    exact aux i k h

private theorem variance (xs : List (Fin d)) (k : Fin d) :
    2*k.val*total id xs ≤ total (fun i => i*i) xs + xs.length * (k.val*k.val) ∧
    (2*k.val*total id xs = total (fun i => i*i) xs + xs.length * (k.val*k.val) →
      xs = List.replicate xs.length k) := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    obtain ⟨h,e⟩ := convex i.val k.val
    obtain ⟨h',e'⟩ := ih
    simp only [total, id, List.length_cons, Nat.succ_mul, Nat.mul_add] at *
    constructor
    · omega
    · intro he
      rw [List.replicate_succ, Fin.ext (e (by omega)), e' (by omega)]
      simp

def base (n d : Nat) := n * (d-1) + 1
def cap (n d : Nat) := n * weight (base n d) (d-1)

theorem weight_le (B : Nat) (i : Fin d) : weight B i.val ≤ weight B (d-1) := by
  have hi : i.val ≤ d-1 := by omega
  exact Nat.add_le_add hi (Nat.mul_le_mul_left B (Nat.mul_self_le_mul_self hi))

/-- 低位存编号和，高位存平方和。两者同时相等迫使每个编号都等于 k。 -/
theorem diagonal_code (xs : List (Fin d)) (k : Fin d) (B : Nat)
    (hB : xs.length * (d-1) < B) :
    total (weight B) xs = xs.length * weight B k.val ↔ xs = List.replicate xs.length k := by
  have split (ys : List (Fin d)) :
      total (weight B) ys = total id ys + B * total (fun i => i*i) ys := by
    induction ys with
    | nil => simp [total]
    | cons i ys ih =>
      simp only [total, weight, id, Nat.mul_add] at *
      omega
  constructor
  · intro he
    rw [split, weight, Nat.mul_add, Nat.mul_left_comm xs.length B] at he
    have hl : total id xs < B :=
      Nat.lt_of_le_of_lt (total_le id (d-1) (fun i => by simp; omega) xs) hB
    have hr : xs.length * k.val < B :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hB
    have ht := congrArg (fun x => x % B) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] at ht
    have hu := Nat.eq_of_mul_eq_mul_left (show 0 < B by omega)
      (show B * total (fun i => i*i) xs = B * (xs.length * (k.val*k.val)) by omega)
    apply (variance xs k).2
    rw [ht,hu]
    grind
  · intro he
    exact (congrArg (total (weight B)) he).trans (total_const _ _ _)

abbrev Table (d : Nat) := List (Fin d) → Fin d → Int

/-- 最后一个因子可与前面的不同。位置从列表末端开始编号。 -/
structure Factor (d : Nat) where
  rows : Nat → Fin d → Rat
  last : Fin d → Rat

def productRows (f : Nat → Fin d → Rat) : List (Fin d) → Rat
  | [] => 1
  | i :: xs => f xs.length i * productRows f xs

def evaluate (terms : List (Factor d)) (xs : List (Fin d)) (k : Fin d) : Rat :=
  (terms.map (fun f => productRows f.rows xs * f.last k)).sum

/-- A 是公共分母 D 下的整数分子，p/q 为允许的逐项误差。 -/
def Good (n M p q D : Nat) (A : Table d) : Prop :=
  (∀ k, A (List.replicate n k) k = Int.ofNat D) ∧
  ∀ xs k, xs.length = n → xs ≠ List.replicate n k → ∃ t : Int,
    q * (A xs k + Int.ofNat D * (Int.ofNat M * t)).natAbs ≤ p * D

def Admissible (n M p q b : Nat) (A : Table d) : Prop :=
  Good n M p q (2^b) A

/-- 公共分母可以吸收到最后一项，故按分子张量计算有理外积秩。 -/
def Achievable (n d M p q r : Nat) : Prop :=
  ∃ b : Nat, ∃ A : Table d, Admissible n M p q b A ∧
    ∃ terms : List (Factor d), terms.length = r ∧
      ∀ xs k, xs.length = n → (A xs k : Rat) = evaluate terms xs k

def Minimum (n d M p q r : Nat) : Prop :=
  Achievable n d M p q r ∧ ∀ s, Achievable n d M p q s → r ≤ s

private theorem zero_impossible (n d M p q : Nat) (hd : 2 ≤ d) :
    ¬ Achievable n d M p q 0 := by
  rintro ⟨b,A,hA,terms,hterms,eval⟩
  have ht := List.eq_nil_of_length_eq_zero hterms
  let i : Fin d := ⟨0, by omega⟩
  have eq := eval (List.replicate n i) i (by simp)
  rw [ht, hA.1] at eq
  have h : Int.ofNat (2^b) = 0 := Rat.intCast_inj.mp (by rw [Rat.intCast_zero]; exact eq)
  have := Nat.pow_pos (n := b) (by decide : 0 < 2)
  exact (Nat.ne_of_gt this) (Int.ofNat_inj.mp h)

private theorem odd_divisor (M : Nat) (hM : 0 < M) (hn : ¬ ∃ a : Nat, M = 2^a) :
    ∃ l, 1 < l ∧ Nat.Coprime l 2 ∧ l ∣ M := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases he : 2 ∣ M
    · obtain ⟨m, rfl⟩ := he
      have hm : ¬ ∃ a : Nat, m = 2^a := by
        rintro ⟨a,ha⟩
        exact hn ⟨a+1, by rw [ha, Nat.pow_succ, Nat.mul_comm]⟩
      obtain ⟨l,hl,hc,hd⟩ := ih m (by omega) (by omega) hm
      exact ⟨l,hl,hc,Nat.dvd_trans hd (Nat.dvd_mul_left _ _)⟩
    · have h : M ≠ 1 := fun e => hn ⟨0,e⟩
      refine ⟨M, by omega, ?_, Nat.dvd_refl M⟩
      unfold Nat.Coprime
      rw [Nat.gcd_comm M 2, Nat.gcd_rec, show M % 2 = 1 by omega]
      decide

theorem rank_one_minor (n d M p q D : Nat) (hn : 0 < n) (hd : 2 ≤ d)
    (hD : 0 < D) (hpq : p < q) (A : Table d) (hA : Good n M p q D A)
    (terms : List (Factor d)) (hterms : terms.length = 1)
    (eval : ∀ xs k, xs.length = n → (A xs k : Rat) = evaluate terms xs k) :
    ∃ x y u v : Int, x*y = Int.ofNat D * Int.ofNat D ∧
      (x + Int.ofNat D * (Int.ofNat M * u)).natAbs < D ∧
      (y + Int.ofNat D * (Int.ofNat M * v)).natAbs < D := by
  obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hterms
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have ne : List.replicate n i ≠ List.replicate n j := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp [List.replicate_succ, i, j]
  let row := fun a : Fin d => List.replicate n a
  have ev (a c : Fin d) :
      (A (row a) c : Rat) = productRows f.rows (row a) * f.last c := by
    rw [eval _ _ (List.length_replicate)]
    simp [evaluate, Rat.add_zero, row]
  have prod : A (row i) j * A (row j) i = Int.ofNat D * Int.ofNat D := by
    calc
      _ = A (row i) i * A (row j) j := by
        apply Rat.intCast_inj.mp
        rw [Rat.intCast_mul, Rat.intCast_mul, ev, ev, ev, ev]
        grind
      _ = _ := by unfold row; rw [hA.1, hA.1]
  have small (e : Nat) (he : q * e ≤ p * D) : e < D := by
    have lt := Nat.mul_lt_mul_of_pos_right hpq hD
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt he lt)
  obtain ⟨u,hu⟩ := hA.2 (row i) j List.length_replicate ne
  obtain ⟨v,hv⟩ := hA.2 (row j) i List.length_replicate ne.symm
  exact ⟨_,_,u,v,prod,small _ hu,small _ hv⟩

theorem one_impossible (n d M p q : Nat) (hn : 0 < n) (hd : 2 ≤ d)
    (hM : 2 ≤ M) (hpq : p < q) (hnot : ¬ ∃ a : Nat, M = 2^a) :
    ¬ Achievable n d M p q 1 := by
  rintro ⟨b,A,hA,terms,hterms,eval⟩
  obtain ⟨l,hl,hc,hdiv⟩ := odd_divisor M (by omega) hnot
  obtain ⟨x,y,u,v,hxy,hx,hy⟩ := rank_one_minor n d M p q (2^b) hn hd
    (Nat.pow_pos (by decide)) hpq A hA terms hterms eval
  exact oddFactorObstruction b M l hl hc hdiv x y u v hxy hx hy

/-- 固定 D 后，用商做第一项，余数补齐对角线。 -/
def entry (X D i j : Nat) := X^i * (D / X^j) + D % X^j

private theorem scalar (M q X D i j : Nat) (hq : 0 < q)
    (hm : M ∣ X) (hx : 2*q ≤ X) (hi : X^(i+1) ≤ D) (hj : X^(j+1) ≤ D)
    (hne : i ≠ j) :
    ∃ t : Int, q * (Int.ofNat (entry X D i j) + Int.ofNat D * (Int.ofNat M * t)).natAbs ≤ D := by
  have hpos : 0 < X := by omega
  let a := X^i
  let b := X^j
  let u := D / b
  let r := D % b
  have hr : r < b := Nat.mod_lt _ (Nat.pow_pos hpos)
  have hd : r + b*u = D := Nat.mod_add_div D b
  have hbound (i : Nat) (h : X^(i+1) ≤ D) : 2*q*X^i ≤ D := by
    rw [Nat.pow_succ, Nat.mul_comm] at h
    exact Nat.le_trans (Nat.mul_le_mul_right _ hx) h
  change ∃ t : Int, q * (Int.ofNat (a*u+r) + Int.ofNat D * (Int.ofNat M * t)).natAbs ≤ D
  by_cases h : i < j
  · have hab : 2*q*a ≤ b := by
      calc
        2*q*a ≤ X*a := Nat.mul_le_mul_right _ hx
        _ = X^(i+1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ b := Nat.pow_le_pow_right hpos h
    have hu : 2*q*(a*u) ≤ D := by
      rw [← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hab) (by omega)
    have hv : 2*q*r ≤ D := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt hr)) (hbound j hj)
    refine ⟨0, ?_⟩
    rw [Int.mul_zero, Int.mul_zero, Int.add_zero]
    change q*(a*u+r) ≤ D
    rw [Nat.mul_add]
    rw [Nat.mul_assoc] at hu hv
    omega
  · have hji : j < i := by omega
    let L := X^(i-j)
    have hL : 0 < L := Nat.pow_pos hpos
    have ha : b*L = a := by
      unfold a b L
      rw [← Nat.pow_add, show j+(i-j)=i by omega]
    have hML : M ∣ L := Nat.dvd_trans hm (by
      simpa using Nat.pow_dvd_pow X (show 1 ≤ i-j by omega))
    obtain ⟨c,hc⟩ := hML
    have he : (a*u+r) + (L-1)*r = D*L := by
      have ht : r + (L-1)*r = L*r := by
        calc
          r + (L-1)*r = (1+(L-1))*r := by simp [Nat.add_mul]
          _ = L*r := by rw [show 1+(L-1)=L by omega]
      calc
        _ = b*u*L + r*L := by
          rw [Nat.add_assoc, ht, ← ha, Nat.mul_right_comm b L u, Nat.mul_comm L r]
        _ = _ := by rw [← Nat.add_mul, Nat.add_comm, hd]
    refine ⟨-Int.ofNat c, ?_⟩
    have he' : (↑(a*u+r) : Int) + ↑((L-1)*r) = ↑D * ↑L := by
      rw [← Int.natCast_add, ← Int.natCast_mul, he]
    have herr : (↑(a*u+r) : Int) + ↑D * (↑M * -↑c) = -↑((L-1)*r) := by
      rw [Int.mul_neg, ← Int.natCast_mul, ← hc, Int.mul_neg]
      omega
    change q * ((↑(a*u+r) : Int) + ↑D * (↑M * -↑c)).natAbs ≤ D
    rw [herr, Int.natAbs_neg, Int.natAbs_natCast]
    have hab : (L-1)*r ≤ a := by
      rw [← ha, Nat.mul_comm b L]
      exact Nat.mul_le_mul (by omega) (Nat.le_of_lt hr)
    exact Nat.le_trans (Nat.mul_le_mul (show q ≤ 2*q by omega) hab) (hbound i hi)

def bits (n d L : Nat) := L * (cap n d + 1)

def numerator (n X D : Nat) : Table d :=
  fun xs k => ↑(entry X D (total (weight (base n d)) xs)
    (n * weight (base n d) k.val))

private theorem bounded (n d L X i : Nat) (hX : X ≤ 2^L) (hi : i ≤ cap n d) :
    X^(i+1) ≤ 2^bits n d L := by
  rw [bits, Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left hX _) (Nat.pow_le_pow_right
    (Nat.pow_pos (by decide)) (Nat.succ_le_succ hi))

theorem large_denominator (n d M p q D X : Nat) (hp : 0 < p) (hq : 0 < q)
    (hm : M ∣ X) (hx : 2*q ≤ X) (hD : X^(cap n d+1) ≤ D) :
    Good n M p q D (numerator n X D : Table d) := by
  constructor
  · intro k
    unfold numerator
    rw [total_const, entry, Nat.add_comm, Nat.mod_add_div]
    rfl
  · intro xs k hlen hne
    let B := base n d
    have hc : total (weight B) xs ≠ n * weight B k.val := by
      have hh := diagonal_code xs k B (by unfold B base; rw [hlen]; omega)
      rw [hlen] at hh
      exact fun eq => hne (hh.mp eq)
    have hi : total (weight B) xs ≤ cap n d := by
      have ht := total_le (weight B) _ (weight_le B) xs
      rw [hlen] at ht
      exact ht
    have hj : n * weight B k.val ≤ cap n d := Nat.mul_le_mul_left _ (weight_le B k)
    have h (i : Nat) (he : i ≤ cap n d) : X^(i+1) ≤ D :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ he)) hD
    obtain ⟨t,ht⟩ := scalar M q X _ _ _ hq hm hx (h _ hi) (h _ hj) hc
    exact ⟨t, Nat.le_trans ht (Nat.le_mul_of_pos_left _ hp)⟩

theorem numerator_valid (n d M p q L X : Nat) (hp : 0 < p) (hq : 0 < q)
    (hm : M ∣ X) (hx : 2*q ≤ X) (hX : X ≤ 2^L) :
    Admissible n M p q (bits n d L) (numerator n X (2^bits n d L) : Table d) :=
  large_denominator n d M p q _ X hp hq hm hx (bounded n d L X _ hX (Nat.le_refl _))

def mainFactor (n X D : Nat) : Factor d where
  rows := fun _ i => ↑(X ^ weight (base n d) i.val)
  last := fun k => ↑(D / X^(n * weight (base n d) k.val))

def correction (n X D : Nat) : Factor d where
  rows := fun _ _ => 1
  last := fun k => ↑(D % X^(n * weight (base n d) k.val))

private theorem main_product (n X D : Nat) (xs : List (Fin d)) :
    productRows (mainFactor n X D).rows xs = ↑(X ^ total (weight (base n d)) xs) := by
  induction xs with
  | nil => rw [productRows, total, Nat.pow_zero]; rfl
  | cons i xs ih =>
    rw [productRows, ih, total, Nat.pow_add, Rat.natCast_mul]
    rfl

private theorem unit_product (n X D : Nat) (xs : List (Fin d)) :
    productRows (correction n X D).rows xs = 1 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [productRows, ih, Rat.mul_one]
    rfl

theorem two_terms (n X D : Nat) (xs : List (Fin d)) (k : Fin d) :
    (numerator n X D xs k : Rat) =
      evaluate [mainFactor n X D, correction n X D] xs k := by
  simp only [evaluate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Rat.add_zero, main_product, unit_product, Rat.one_mul]
  unfold numerator entry
  rw [Rat.intCast_natCast, Rat.natCast_add, Rat.natCast_mul]
  rfl

theorem exact_power (n X : Nat) (xs : List (Fin d)) (k : Fin d) :
    (numerator n X (X^(cap n d+1)) xs k : Rat) =
      evaluate [mainFactor n X (X^(cap n d+1))] xs k := by
  have hd : X^(n * weight (base n d) k.val) ∣ X^(cap n d+1) := by
    exact Nat.pow_dvd_pow _ (Nat.le_trans (Nat.mul_le_mul_left n (weight_le (base n d) k))
      (Nat.le_succ _))
  simp only [evaluate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Rat.add_zero, main_product]
  unfold numerator entry
  rw [Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Rat.intCast_natCast, Rat.natCast_mul]
  rfl

theorem one_term (n L : Nat) (xs : List (Fin d)) (k : Fin d) :
    (numerator n (2^L) (2^bits n d L) xs k : Rat) =
      evaluate [mainFactor n (2^L) (2^bits n d L)] xs k := by
  rw [bits, Nat.pow_mul]
  exact exact_power n (2^L) xs k

/-- 对任意阶数 n+1、标签数 d 和正有理容差 p/q < 1，最小秩恰为 1 或 2。 -/
theorem exact_rank (n d M p q : Nat) (hn : 0 < n) (hd : 2 ≤ d)
    (hM : 2 ≤ M) (hp : 0 < p) (hpq : p < q) :
    ((∃ a : Nat, M = 2^a) ∧ Minimum n d M p q 1) ∨
    ((¬ ∃ a : Nat, M = 2^a) ∧ Minimum n d M p q 2) := by
  have hq : 0 < q := by omega
  have hz := zero_impossible n d M p q hd
  by_cases h : ∃ a : Nat, M = 2^a
  · refine Or.inl ⟨h, ?_, ?_⟩
    · obtain ⟨a,ha⟩ := h
      let L := max a ((2*q).log2 + 1)
      have hm : M ∣ 2^L := by rw [ha]; exact Nat.pow_dvd_pow _ (Nat.le_max_left _ _)
      have hx : 2*q ≤ 2^L := Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
        (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
      let D := 2^bits n d L
      exact ⟨bits n d L, numerator n (2^L) D, numerator_valid n d M p q L _ hp hq hm hx
        (Nat.le_refl _), [mainFactor n (2^L) D], rfl, fun xs k _ => one_term n L xs k⟩
    · intro s hs
      cases s with
      | zero => exact False.elim (hz hs)
      | succ => omega
  · refine Or.inr ⟨h, ?_, ?_⟩
    · let X := M*q
      let L := X.log2 + 1
      let D := 2^bits n d L
      have hx : 2*q ≤ X := Nat.mul_le_mul_right q hM
      exact ⟨bits n d L, numerator n X D, numerator_valid n d M p q L X hp hq
        (Nat.dvd_mul_right M q) hx (Nat.le_of_lt Nat.lt_log2_self),
        [mainFactor n X D, correction n X D], rfl, fun xs k _ => two_terms n X D xs k⟩
    · intro s hs
      have hs0 : s ≠ 0 := by rintro rfl; exact hz hs
      have hs1 : s ≠ 1 := by rintro rfl; exact one_impossible n d M p q hn hd hM hpq h hs
      omega

/-- 对角线上也允许误差时，一个外积对任意模数都足够。 -/
theorem approximate_diagonal (n d M p q : Nat) (hM : 2 ≤ M)
    (hp : 0 < p) (hpq : p < q) :
    ∃ b : Nat, ∃ A : Table d, ∃ f : Factor d,
      (∀ xs k, (A xs k : Rat) = evaluate [f] xs k) ∧
      (∀ k, q * (A (List.replicate n k) k - Int.ofNat (2^b)).natAbs ≤ p * 2^b) ∧
      ∀ xs k, xs.length = n → xs ≠ List.replicate n k → ∃ t : Int,
        q * (A xs k + Int.ofNat (2^b) * (Int.ofNat M * t)).natAbs ≤ p * 2^b := by
  let X := M*(2*q)
  let L := X.log2 + 1
  let b := bits n d L
  let D := 2^b
  let e := fun k : Fin d => n * weight (base n d) k.val
  let rem := fun k : Fin d => D % X^(e k)
  let A : Table d := fun xs k => numerator n X D xs k - Int.ofNat (rem k)
  have hX : X ≤ 2^L := Nat.le_of_lt Nat.lt_log2_self
  have hx : 2*(2*q) ≤ X := Nat.mul_le_mul_right _ hM
  have h : Admissible n M 1 (2*q) b (numerator n X D : Table d) :=
    numerator_valid n d M 1 (2*q) L X (by decide) (by omega) (Nat.dvd_mul_right _ _) hx hX
  have hr (k : Fin d) : 2*q * rem k ≤ D := by
    have hv : rem k < X^(e k) := Nat.mod_lt _ (Nat.pow_pos (by omega))
    have he : e k ≤ cap n d := Nat.mul_le_mul_left _ (weight_le (base n d) k)
    have hu := bounded n d L X _ hX he
    rw [Nat.pow_succ, Nat.mul_comm] at hu
    exact Nat.le_trans (Nat.mul_le_mul (by omega) (Nat.le_of_lt hv)) hu
  refine ⟨b, A, mainFactor n X D, ?_, ?_, ?_⟩
  · intro xs k
    have eq : A xs k = ↑(X ^ total (weight (base n d)) xs * (D / X^(e k))) := by
      unfold A numerator entry rem e
      rw [Int.natCast_add, Int.ofNat_eq_natCast, Int.add_sub_cancel]
    rw [eq, Rat.intCast_natCast, Rat.natCast_mul]
    simp only [evaluate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Rat.add_zero, main_product]
    rfl
  · intro k
    have ha : A (List.replicate n k) k - Int.ofNat (2^b) = -Int.ofNat (rem k) := by
      unfold A
      rw [h.1]
      omega
    rw [ha, Int.natAbs_neg]
    exact Nat.le_trans (Nat.mul_le_mul_right (rem k) (show q ≤ 2*q by omega))
      (Nat.le_trans (hr k) (Nat.le_mul_of_pos_left _ hp))
  · intro xs k hlen hne
    obtain ⟨t,ht⟩ := h.2 xs k hlen hne
    refine ⟨t, ?_⟩
    let z := numerator n X D xs k + Int.ofNat D * (Int.ofNat M * t)
    have hz : 2*q*z.natAbs ≤ D := by rw [Nat.one_mul] at ht; exact ht
    have ha : A xs k + Int.ofNat (2^b) * (Int.ofNat M * t) = z - Int.ofNat (rem k) := by
      unfold z A D
      omega
    rw [ha]
    apply Nat.le_trans (Nat.mul_le_mul_left q (Int.natAbs_sub_le _ _))
    change q * (z.natAbs + rem k) ≤ p * D
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left D hp)
    have hk := hr k
    rw [Nat.mul_add]
    rw [Nat.mul_assoc] at hk hz
    omega

#print axioms diagonal_code
#print axioms numerator_valid
#print axioms exact_rank
#print axioms approximate_diagonal

end ATG.Tensor
