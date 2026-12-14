import ATG_Tensor

/-!
分母底数含两个互素因子时的精确对角线构造。
利用幂的同余关系，全程只需整数运算和有理外积。
-/

namespace ATG.Tensor

private theorem repetition (n : Nat) (f : Nat → Nat) (hf : ∀ i, f i < n) :
    ∃ i j, i < j ∧ f i = f j := by
  induction n generalizing f with
  | zero => have := hf 0; omega
  | succ n ih =>
    by_cases h : ∃ j, f 0 = f (j+1)
    · obtain ⟨j,hj⟩ := h
      exact ⟨0,j+1,by omega,hj⟩
    · have hn (i : Nat) : f 0 ≠ f (i+1) := fun e => h ⟨i,e⟩
      let g := fun i => if f (i+1) = n then f 0 else f (i+1)
      have hg (i : Nat) : g i < n := by
        have := hf 0
        have := hf (i+1)
        have := hn i
        unfold g
        split <;> omega
      obtain ⟨i,j,lt,eq⟩ := ih g hg
      refine ⟨i+1,j+1,by omega,?_⟩
      have := hn i
      have := hn j
      unfold g at eq
      split at eq <;> split at eq <;> omega

private theorem period (P N : Nat) (hp : 1 < P) (hn : 0 < N) (hc : P.Coprime N) :
    ∃ e t : Nat, 0 < e ∧ P^e = 1 + N*t := by
  obtain ⟨i,j,hij,he⟩ := repetition N (fun i => P^i % N) (fun i => Nat.mod_lt _ hn)
  change P^i % N = P^j % N at he
  have hdiv : N ∣ P^j - P^i := by
    have ha := Nat.dvd_sub_mod (n := N) (P^j)
    have hb := Nat.dvd_sub_mod (n := N) (P^i)
    have hle := Nat.mod_le (P^i) N
    rw [← he] at ha
    have hm := Nat.dvd_sub ha hb
    rwa [show P^j - P^i % N - (P^i - P^i % N) = P^j - P^i by omega] at hm
  have hh : N ∣ P^i * (P^(j-i)-1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, show i+(j-i)=j by omega]
    exact hdiv
  obtain ⟨t,ht⟩ := (hc.symm.pow_right i).dvd_of_dvd_mul_left hh
  have := Nat.pow_pos (n := j-i) (show 0 < P by omega)
  exact ⟨j-i,t,by omega,by omega⟩

/-- 把 M 分成与 P 互素的 R 和整除 P 某个幂的 S。 -/
private theorem split_modulus (P M : Nat) (hm : 0 < M) :
    ∃ R S u : Nat, M = R*S ∧ P.Coprime R ∧ S ∣ P^u := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases hc : P.Coprime M
    · exact ⟨M,1,0,by simp,hc, Nat.one_dvd _⟩
    · let g := P.gcd M
      have hg : g ≠ 1 := hc
      have hg0 : 0 < g := Nat.gcd_pos_of_pos_right P hm
      obtain ⟨m,he⟩ := Nat.gcd_dvd_right P M
      change M = g*m at he
      have hm0 : 0 < m := Nat.pos_of_mul_pos_left (he ▸ hm : 0 < g*m)
      have hlt : m < M := by
        rw [he]
        simpa using Nat.mul_lt_mul_of_pos_right (show 1 < g by omega) hm0
      obtain ⟨R,S,u,h,hc',hs⟩ := ih m hlt hm0
      refine ⟨R,S*g,u+1,by rw [he,h]; ac_rfl,hc',?_⟩
      rw [Nat.pow_succ]
      exact Nat.mul_dvd_mul hs (Nat.gcd_dvd_left P M)

private theorem pow_dvd {m n : Nat} (h : m ∣ n) (e : Nat) : m^e ∣ n^e := by
  induction e with
  | zero => simp
  | succ e ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_dvd_mul ih h

/-- 对给定的最高指数 T，同时控制 X/Y 的正幂余数和负幂大小。 -/
private theorem parameters (P Q C M K T : Nat) (hp : 1 < P) (hq : 1 < Q)
    (hc : P.Coprime Q) (hpC : P ∣ C) (hqC : Q ∣ C) (hm : 0 < M) (hk : 0 < K) :
    ∃ X Y A b t : Nat, 0 < X ∧ 0 < Y ∧ X*Y ∣ C^b ∧
      K*A ≤ Y ∧ K*Y ≤ X ∧ X = A + (M*Y^T)*t := by
  obtain ⟨R,S,u,hM,hR,hS⟩ := split_modulus P M hm
  have hr : 0 < R := Nat.pos_of_mul_pos_right (hM ▸ hm : 0 < R*S)
  let A := P^u
  let Y := Q^(K*A)
  have ha : 0 < A := Nat.pow_pos (by omega)
  have hy : 0 < Y := Nat.pow_pos (by omega)
  have hKy : K*A ≤ Y := Nat.le_of_lt (Nat.lt_pow_self hq)
  let N := R * Y^T
  have hn : 0 < N := Nat.mul_pos hr (Nat.pow_pos hy)
  have hpn : P.Coprime N := hR.mul_right ((hc.pow_right _).pow_right _)
  let v := K*Y
  have hv : 0 < v := Nat.mul_pos hk hy
  have hvp : 1 < P^v := Nat.lt_of_le_of_lt hv (Nat.lt_pow_self hp)
  obtain ⟨e,t,he,ht⟩ := period (P^v) N hvp hn (hpn.pow_left v)
  let X := A * (P^v)^e
  have hx : 0 < X := Nat.mul_pos ha (Nat.pow_pos (by omega))
  have hKy' : K*Y ≤ X := by
    calc
      v ≤ P^v := Nat.le_of_lt (Nat.lt_pow_self hp)
      _ ≤ (P^v)^e := by simpa using Nat.pow_le_pow_right (show 0 < P^v by omega) he
      _ ≤ X := Nat.le_mul_of_pos_left _ ha
  obtain ⟨z,hz⟩ := hS
  change A = S*z at hz
  refine ⟨X,Y,A,u+v*e+K*A,z*t,hx,hy,?_,hKy,hKy',?_⟩
  · rw [Nat.pow_add, Nat.pow_add, Nat.pow_mul]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd hpC u)
      (pow_dvd (pow_dvd hpC v) e)) (pow_dvd hqC _)
  · change A * (P^v)^e = A + _
    rw [ht, Nat.mul_add, Nat.mul_one, hM]
    congr 1
    unfold N
    rw [hz]
    ac_rfl

private theorem inherit_residue (X A N t h : Nat) (hx : X = A + N*t) :
    ∃ z : Nat, X^h = A^h + N*z := by
  induction h with
  | zero => exact ⟨0, by simp⟩
  | succ h ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z*X + A^h*t, ?_⟩
    rw [Nat.pow_succ, Nat.pow_succ, hz]
    grind

private theorem decay (a b K h : Nat) (hk : 0 < K) (hh : 0 < h) (hab : K*a ≤ b) :
    K * a^h ≤ b^h := by
  have hle : K ≤ K^h := by simpa using Nat.pow_le_pow_right hk hh
  exact Nat.le_trans (Nat.mul_le_mul_right _ hle) (by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hab _)

def side (X Y T i : Nat) := X^i * Y^(T-i)

private theorem forward (X Y T i j : Nat) (h : j ≤ i) (hi : i ≤ T) :
    ∃ c : Nat, side X Y T i * side Y X T j = c * X^(i-j) ∧
      (X*Y)^T = c * Y^(i-j) := by
  refine ⟨X^T * Y^(T-(i-j)), ?_, ?_⟩
  · unfold side
    calc
      _ = (X^i * X^(T-j)) * (Y^(T-i)*Y^j) := by ac_rfl
      _ = X^(T+(i-j)) * Y^(T-(i-j)) := by
        rw [← Nat.pow_add, ← Nat.pow_add, show i+(T-j)=T+(i-j) by omega,
          show T-i+j=T-(i-j) by omega]
      _ = _ := by rw [Nat.pow_add]; ac_rfl
  · rw [Nat.mul_pow, Nat.mul_assoc, ← Nat.pow_add, show T-(i-j)+(i-j)=T by omega]

private theorem away (M K T X Y A t : Nat) (hk : 0 < K) (hA : K*A ≤ Y)
    (hY : K*Y ≤ X) (hx : X = A + M*Y^T*t) (i j : Nat) (hi : i ≤ T) (hj : j ≤ T)
    (hne : i ≠ j) :
    ∃ m r : Nat, side X Y T i * side Y X T j = (X*Y)^T * (M*m) + r ∧
      K*r ≤ (X*Y)^T := by
  by_cases h : i < j
  · obtain ⟨c,he,hd⟩ := forward Y X T j i (Nat.le_of_lt h) hj
    rw [Nat.mul_comm Y X] at hd
    refine ⟨0,c * Y^(j-i),?_,?_⟩
    · rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add, Nat.mul_comm]; exact he
    · rw [hd, Nat.mul_left_comm]
      exact Nat.mul_le_mul_left c (decay Y X K (j-i) hk (by omega) hY)
  · obtain ⟨c,he,hd⟩ := forward X Y T i j (by omega) hi
    obtain ⟨z,hz⟩ := inherit_residue X A (M*Y^T) t (i-j) hx
    obtain ⟨w,hw⟩ := Nat.pow_dvd_pow Y (show i-j ≤ T by omega)
    refine ⟨w*z,c*A^(i-j),?_,?_⟩
    · rw [he,hd,hz,hw,Nat.mul_add,Nat.add_comm]
      congr 1
      ac_rfl
    · rw [hd, Nat.mul_left_comm]
      exact Nat.mul_le_mul_left c (decay A Y K (i-j) hk (by omega) hA)

variable {d : Nat}

def mixedFactor (n X Y : Nat) : Factor d where
  rows := fun _ i => ↑(side X Y (weight (base n d) (d-1)) (weight (base n d) i.val))
  last := fun k => ↑(side Y X (cap n d) (n * weight (base n d) k.val))

private theorem mixed_rows (n X Y : Nat) (xs : List (Fin d)) :
    productRows (mixedFactor n X Y).rows xs =
    ↑(side X Y (xs.length * weight (base n d) (d-1)) (total (weight (base n d)) xs)) := by
  induction xs with
  | nil => simp [productRows, side, total]
  | cons i xs ih =>
    let f := weight (base n d)
    let w := f (d-1)
    have ht : total f xs ≤ xs.length * w := total_le f w (weight_le _) xs
    have hi : f i.val ≤ w := weight_le _ i
    rw [productRows, ih, List.length_cons, Nat.succ_mul, total]
    change (↑(side X Y w (f i.val)) : Rat) * ↑(side X Y (xs.length*w) (total f xs)) =
      ↑(side X Y (xs.length*w+w) (f i.val+total f xs))
    rw [← Rat.natCast_mul]
    congr 1
    unfold side
    rw [show xs.length*w+w-(f i.val+total f xs) = w-f i.val+(xs.length*w-total f xs) by omega,
      Nat.pow_add, Nat.pow_add]
    ac_rfl

/-- 以 D 为公共分母。分子是一个有理外积，所有非对角条目的余差均在 [0,1/K]。 -/
def MixedWitness (n d C M K : Nat) : Prop :=
  ∃ b D : Nat, 0 < D ∧ D ∣ C^b ∧ ∃ f : Factor d,
    ∀ xs k, xs.length = n →
      ∃ a : Nat, evaluate [f] xs k = ↑a ∧
        (xs = List.replicate n k → a = D) ∧
        (xs ≠ List.replicate n k → ∃ m r : Nat, a = D*(M*m) + r ∧ K*r ≤ D)

/-- 只要底数 C 有两个大于 1 的互素因子，就能用一项实现任意精度。 -/
theorem mixed_base (n d C M K P Q : Nat) (hp : 1 < P) (hq : 1 < Q)
    (hc : P.Coprime Q) (hpC : P ∣ C) (hqC : Q ∣ C) (hm : 0 < M) (hk : 0 < K) :
    MixedWitness n d C M K := by
  let T := cap n d
  obtain ⟨X,Y,A,b,t,hx,hy,hd,hA,hY,he⟩ :=
    parameters P Q C M K T hp hq hc hpC hqC hm hk
  refine ⟨b*T,(X*Y)^T,Nat.pow_pos (Nat.mul_pos hx hy),
    by rw [Nat.pow_mul]; exact pow_dvd hd T, mixedFactor n X Y, ?_⟩
  intro xs k hlen
  let f := weight (base n d)
  let i := total f xs
  let j := n * f k.val
  have hi : i ≤ T := by
    have := total_le f _ (weight_le (base n d)) xs
    rw [hlen] at this
    exact this
  have hj : j ≤ T := Nat.mul_le_mul_left _ (weight_le _ k)
  have eq : i = j ↔ xs = List.replicate n k := by
    have := diagonal_code xs k (base n d) (by rw [hlen]; unfold base; omega)
    rw [hlen] at this
    exact this
  refine ⟨side X Y T i * side Y X T j, ?_, ?_, ?_⟩
  · simp only [evaluate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Rat.add_zero, mixed_rows, hlen, Rat.natCast_mul]
    rfl
  · intro h
    obtain ⟨c,hc1,hc2⟩ := forward X Y T i i (Nat.le_refl _) hi
    rw [← eq.mpr h]
    simpa using hc1.trans (by simpa using hc2.symm)
  · intro h
    exact away M K T X Y A t hk hA hY he i j hi hj (fun e => h (eq.mp e))

theorem base_six (n d M K : Nat) (hm : 0 < M) (hk : 0 < K) :
    MixedWitness n d 6 M K :=
  mixed_base n d 6 M K 3 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) hm hk

/-- 两个充分条件分别对应分母直接容纳模数、或提供两个互素的缩放因子。 -/
def OneCriterion (C M : Nat) : Prop :=
  (∃ e : Nat, M ∣ C^e) ∨ (∃ P Q : Nat, 1 < P ∧ 1 < Q ∧ P.Coprime Q ∧ P ∣ C ∧ Q ∣ C)

def Realizable (n d C M p q r : Nat) : Prop :=
  ∃ b D : Nat, 0 < D ∧ D ∣ C^b ∧ ∃ A : Table d, Good n M p q D A ∧
    ∃ terms : List (Factor d), terms.length = r ∧
      ∀ xs k, xs.length = n → (A xs k : Rat) = evaluate terms xs k

def MinimumAtBase (n d C M p q r : Nat) : Prop :=
  Realizable n d C M p q r ∧ ∀ s, Realizable n d C M p q s → r ≤ s

private theorem large_gcd (C D b a : Nat) (hc : 1 < C) (hd : D ∣ C^b)
    (ha : a ∣ D) (hne : a ≠ 1) : 1 < C.gcd a := by
  have hpos := Nat.gcd_pos_of_pos_left a (show 0 < C by omega)
  by_cases h : C.Coprime a
  · exact False.elim (hne ((h.symm.pow_right b).eq_one_of_dvd (Nat.dvd_trans ha hd)))
  · unfold Nat.Coprime at h
    omega

private theorem denominator_or_split (C D b x y : Nat) (hc : 1 < C) (hd : D ∣ C^b)
    (hD : 0 < D) (hxy : x*y = D*D) :
    D ∣ x ∨ D ∣ y ∨ (∃ P Q : Nat, 1 < P ∧ 1 < Q ∧ P.Coprime Q ∧ P ∣ C ∧ Q ∣ C) := by
  obtain ⟨g,a,c,hg,hac,hx,hc'⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right x hD)
  have he : a*y = c*D := by
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [Nat.mul_right_comm a y g, Nat.mul_right_comm c D g, ← hx, ← hc', hxy]
  by_cases h1 : c = 1
  · left
    exact ⟨a, by rw [hc', h1, Nat.one_mul, hx, Nat.mul_comm]⟩
  by_cases h2 : a = 1
  · right; left
    rw [h2, Nat.one_mul] at he
    exact ⟨c, by rw [he, Nat.mul_comm]⟩
  have ha : a ∣ D := hac.dvd_of_dvd_mul_left ⟨y,he.symm⟩
  exact Or.inr (Or.inr ⟨_,_,large_gcd C D b a hc hd ha h2,
    large_gcd C D b c hc hd ⟨g,hc'⟩ h1, hac.gcd_both C C,
    Nat.gcd_dvd_left C a, Nat.gcd_dvd_left C c⟩)

private theorem force_multiple (M D : Nat) (x u : Int)
    (hd : D ∣ x.natAbs) (he : (x + Int.ofNat D * (Int.ofNat M * u)).natAbs < D) :
    M ∣ x.natAbs := by
  have hx : Int.ofNat D ∣ x := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
  have h := Int.dvd_add hx (show Int.ofNat D ∣ Int.ofNat D * (Int.ofNat M * u)
    from ⟨_,rfl⟩)
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h he
  have hm : Int.ofNat M ∣ x := by
    have eq : x = -(Int.ofNat D * (Int.ofNat M * u)) := by omega
    exact ⟨-(Int.ofNat D * u), by rw [eq, Int.mul_neg]; congr 1; ac_rfl⟩
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hm)

theorem necessary (n d C M p q : Nat) (hn : 0 < n) (hd : 2 ≤ d) (hc : 1 < C)
    (hpq : p < q) (h : Realizable n d C M p q 1) : OneCriterion C M := by
  obtain ⟨b,D,hD,hdiv,A,hA,terms,hterms,ev⟩ := h
  obtain ⟨x,y,u,v,hxy,hx,hy⟩ := rank_one_minor n d M p q D hn hd hD hpq A hA terms hterms ev
  have hab : x.natAbs * y.natAbs = D*D := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hxy
  have finish (hm : M ∣ x.natAbs * y.natAbs) : OneCriterion C M := by
    rw [hab] at hm
    exact Or.inl ⟨b+b, by rw [Nat.pow_add]; exact Nat.dvd_trans hm (Nat.mul_dvd_mul hdiv hdiv)⟩
  rcases denominator_or_split C D b _ _ hc hdiv hD hab with h | h | h
  · exact finish (Nat.dvd_mul_right_of_dvd (force_multiple M D x u h hx) _)
  · exact finish (Nat.dvd_mul_left_of_dvd (force_multiple M D y v h hy) _)
  · exact Or.inr h

private theorem from_mixed (n d C M p q : Nat) (hp : 0 < p)
    (h : MixedWitness n d C M q) : Realizable n d C M p q 1 := by
  obtain ⟨b,D,hD,hd,f,hf⟩ := h
  let val := fun (xs : List (Fin d)) (k : Fin d) =>
    if he : xs.length = n then Classical.choose (hf xs k he) else 0
  have spec (xs : List (Fin d)) (k : Fin d) (he : xs.length = n) :
      evaluate [f] xs k = ↑(val xs k) ∧
      (xs = List.replicate n k → val xs k = D) ∧
      (xs ≠ List.replicate n k → ∃ m r : Nat, val xs k = D*(M*m) + r ∧ q*r ≤ D) := by
    simp only [val, dite_eq_left he]
    exact Classical.choose_spec (hf xs k he)
  refine ⟨b,D,hD,hd,(fun xs k => ↑(val xs k)),⟨?_,?_⟩,[f],rfl,?_⟩
  · intro k
    change (↑(val (List.replicate n k) k) : Int) = Int.ofNat D
    rw [(spec (List.replicate n k) k List.length_replicate).2.1 rfl]
    rfl
  · intro xs k he hne
    obtain ⟨m,r,eq,hr⟩ := (spec xs k he).2.2 hne
    refine ⟨-↑m, ?_⟩
    have hr' : (↑(val xs k) : Int) + ↑D * (↑M * -↑m) = ↑r := by
      rw [eq, Int.natCast_add, Int.mul_neg, Int.mul_neg, ← Int.natCast_mul, ← Int.natCast_mul]
      omega
    simp only [Int.ofNat_eq_natCast, hr', Int.natAbs_natCast]
    exact Nat.le_trans hr (Nat.le_mul_of_pos_left D hp)
  · intro xs k he
    rw [Rat.intCast_natCast, (spec xs k he).1]

theorem sufficient (n d C M p q : Nat) (hc : 1 < C)
    (hm : 2 ≤ M) (hp : 0 < p) (hpq : p < q) (h : OneCriterion C M) :
    Realizable n d C M p q 1 := by
  rcases h with ⟨e,he⟩ | ⟨P,Q,hp',hq',hcop,hpc,hqc⟩
  · let L := e + 2*q
    let X := C^L
    let D := X^(cap n d+1)
    have hX : 2*q ≤ X :=
      Nat.le_trans (show 2*q ≤ L by unfold L; omega) (Nat.le_of_lt (Nat.lt_pow_self hc))
    have hmx : M ∣ X := Nat.dvd_trans he (Nat.pow_dvd_pow _ (Nat.le_add_right _ _))
    have hD : 0 < D := Nat.pow_pos (by omega)
    exact ⟨L*(cap n d+1), D, hD, by rw [Nat.pow_mul]; exact Nat.dvd_refl _,
      numerator n X D,large_denominator n d M p q D X hp (by omega) hmx hX (Nat.le_refl _),
      [mainFactor n X D],rfl,fun xs k _ => exact_power n X xs k⟩
  · exact from_mixed n d C M p q hp
      (mixed_base n d C M q P Q hp' hq' hcop hpc hqc (by omega) (by omega))

private theorem always_two (n d C M p q : Nat) (hc : 1 < C)
    (hm : 2 ≤ M) (hp : 0 < p) (hpq : p < q) :
    Realizable n d C M p q 2 := by
  let X := M*q
  let b := X^(cap n d+1)
  let D := C^b
  have hD : 0 < D := Nat.pow_pos (by omega)
  have hX : 2*q ≤ X := Nat.mul_le_mul_right q hm
  exact ⟨b,D,hD,Nat.dvd_refl _,numerator n X D,
    large_denominator n d M p q D X hp (by omega) (Nat.dvd_mul_right _ _) hX
      (Nat.le_of_lt (Nat.lt_pow_self hc)),
    [mainFactor n X D, correction n X D],rfl,fun xs k _ => two_terms n X D xs k⟩

/-- 任意分母底数 C、模数 M、参与方数量 n+1、标签数 d 和有理精度 p/q 的完整分类。 -/
theorem all_bases (n d C M p q : Nat) (hn : 0 < n) (hd : 2 ≤ d)
    (hc : 2 ≤ C) (hm : 2 ≤ M) (hp : 0 < p) (hpq : p < q) :
    (OneCriterion C M ∧ MinimumAtBase n d C M p q 1) ∨
    (¬ OneCriterion C M ∧ MinimumAtBase n d C M p q 2) := by
  have hz : ¬ Realizable n d C M p q 0 := by
    rintro ⟨b,D,hD,_,A,hA,terms,ht,ev⟩
    let i : Fin d := ⟨0,by omega⟩
    have he := ev (List.replicate n i) i List.length_replicate
    rw [List.eq_nil_of_length_eq_zero ht, hA.1] at he
    have eq : Int.ofNat D = 0 := Rat.intCast_inj.mp (by rw [Rat.intCast_zero]; exact he)
    exact Nat.ne_of_gt hD (Int.ofNat_inj.mp eq)
  by_cases h : OneCriterion C M
  · refine Or.inl ⟨h,sufficient n d C M p q hc hm hp hpq h,?_⟩
    intro s hs
    have : s ≠ 0 := by rintro rfl; exact hz hs
    omega
  · refine Or.inr ⟨h,always_two n d C M p q hc hm hp hpq,?_⟩
    intro s hs
    have : s ≠ 0 := by rintro rfl; exact hz hs
    have : s ≠ 1 := by rintro rfl; exact h (necessary n d C M p q hn hd hc hpq hs)
    omega

#print axioms mixed_base
#print axioms base_six
#print axioms all_bases

end ATG.Tensor
