import Std

namespace Ring2027

def p : Nat := 2027
def q : Nat := 1013

/- All numeric checks are exact. Polynomials over F₄=F₂[w]/(w²+w+1)
   are represented by two bitplanes: a + w*b. -/
abbrev Poly := Nat × Nat

def residues : Nat :=
  (List.range q).foldl (fun m i => m ||| (1 <<< (((i+1)*(i+1)) % p))) 0

def doubled : Nat :=
  (List.range q).foldl (fun m i => m ||| (1 <<< ((2*(i+1)*(i+1)) % p))) 0

def phi : Nat := (1 <<< p) - 1

def isPrime (n : Nat) : Bool :=
  (List.range (Nat.sqrt n - 1)).all (fun i => n % (i+2) != 0)

def plus (a b : Poly) : Poly := (a.1 ^^^ b.1, a.2 ^^^ b.2)
def bit (a : Poly) (i : Nat) : Nat :=
  (if a.1.testBit i then 1 else 0) + (if a.2.testBit i then 2 else 0)
def degree (a : Poly) : Nat := Nat.log2 (a.1 ||| a.2)
def scale (c : Nat) (a : Poly) : Poly :=
  match c with
  | 0 => (0, 0)
  | 1 => a
  | 2 => (a.2, a.1 ^^^ a.2)
  | _ => (a.1 ^^^ a.2, a.1)
def shift (a : Poly) (n : Nat) : Poly := (a.1 <<< n, a.2 <<< n)
def inv (c : Nat) : Nat :=
  match c with
  | 2 => 3
  | 3 => 2
  | _ => c
def rem (b : Poly) (db : Nat) (ib : Nat) : Nat → Poly → Poly
  | 0, a => a
  | fuel+1, a =>
    let da := degree a
    if a == (0,0) || da < db then a
    else rem b db ib fuel (plus a (shift (scale (bit a da) (scale ib b)) (da-db)))
def remainder (a b : Poly) : Poly :=
  let db := degree b
  rem b db (inv (bit b db)) (degree a + 1) a
def gcdLoop : Nat → Poly → Poly → Poly
  | 0, a, _ => a
  | fuel+1, a, b =>
    if b == (0,0) then scale (inv (bit a (degree a))) a
    else gcdLoop fuel b (remainder a b)

def trap : Poly := gcdLoop (p+1) (phi, 0) (residues, 1)

def trapLiteral : Poly := (0x2e51fbb8d0c2fddc34a8b15f4ec734da1ca77df17b7986477fe6c80b7dd2c037d34d146c63a0fe1356f0483b40783387c0d9a0fd78ba3819d2596baee53c55ba1911b228d78ac7cd8233c310ca5ab8f67d892913d92b8bf4d47055f8e89d4c5812fd787b2e35f467856340b823d6aed6e55dd4013130bf74458def4ad9b6cf, 0x128a9d6c6d2e95578beb927f44299d00c1fd8cf63bc82e3ef40dd53cfa7d12315fe351ab892374d8a2856ec9655c5c1c078f343f484928752a8d116bf65e73ad739e9bf5a22c552b852484bf0b3c780e0e8ea9a4dda85146cbb1247562b1fea3122f97cf2aec0bdf1d04f71bcc6fe0c02e6508bf9275f47aaa5d2d8dae5452)

def counts (f : Poly) : List Nat :=
  (List.range 4).map (fun c => ((List.range (q+1)).filter
    (fun i => bit f i == c)).length)

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem numericalInputs :
    isPrime p = true ∧ isPrime q = true ∧ 2^q % p = p-1 := by decide +kernel

theorem residuePartition :
    residues ^^^ doubled ^^^ 1 = phi := by decide +kernel

theorem trapCertificate : trap = trapLiteral := by native_decide

theorem trapShape :
    degree trap = 1013 ∧ counts trap = [236, 264, 257, 257] := by
  rw [trapCertificate]
  decide +kernel

theorem trapDivisibility :
    remainder (phi, 0) trap = (0,0) ∧
    remainder (residues, 1) trap = (0,0) := by
  rw [trapCertificate]
  native_decide

#print axioms numericalInputs
#print axioms residuePartition
#print axioms trapShape
#print axioms trapDivisibility
end Ring2027

namespace Ring2027

def iter (f : α → α) : Nat → α → α
  | 0 => id
  | n+1 => fun x => f (iter f n x)

theorem iter_add (f : α → α) (m n : Nat) (x : α) :
    iter f (m+n) x = iter f m (iter f n x) := by
  induction m with
  | zero => simp [iter]
  | succ m ih => rw [Nat.succ_add]; simp only [iter, ih]

theorem returns_mul (f : α → α) (x : α) (m : Nat)
    (h : iter f m x = x) (a : Nat) : iter f (a*m) x = x := by
  induction a with
  | zero => simp [iter]
  | succ a ih => rw [Nat.succ_mul, iter_add, h, ih]

theorem returns_mod (f : α → α) (x : α) (m n : Nat)
    (hm : iter f m x = x) (hn : iter f n x = x) :
    iter f (n%m) x = x := by
  have he := Nat.mod_add_div n m
  rw [Nat.mul_comm m (n/m)] at he
  rw [← he, iter_add, returns_mul f x m hm] at hn
  exact hn

theorem returns_gcd (f : α → α) (x : α) (m n : Nat)
    (hm : iter f m x = x) (hn : iter f n x = x) :
    iter f (Nat.gcd m n) x = x := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    by_cases hz : m = 0
    · simpa [hz] using hn
    · rw [Nat.gcd_rec]
      exact ih (n%m) (Nat.mod_lt _ (by omega)) m (returns_mod f x m n hm hn) hm

set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem small_divisors :
    ∀ d : Fin 79, 6081 % d.val = 0 →
      d.val = 1 ∨ d.val = 3 := by decide +kernel

theorem divisors6081 (d : Nat) (hd : d ∣ 6081) :
    d = 1 ∨ d = 3 ∨ d = 2027 ∨ d = 6081 := by
  by_cases hs : d < 79
  · rcases small_divisors ⟨d,hs⟩ (Nat.mod_eq_zero_of_dvd hd) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨e, he⟩ := hd
    have hlt : e < 79 := by
      by_cases hh : 79 ≤ e
      · have := Nat.mul_le_mul (show 79 ≤ d by omega) hh
        omega
      · omega
    have hde : e ∣ 6081 := ⟨d, by rw [he, Nat.mul_comm]⟩
    rcases small_divisors ⟨e,hlt⟩ (Nat.mod_eq_zero_of_dvd hde) with h | h
    · right; right; right; change e = 1 at h; subst e; simpa using he.symm
    · right; right; left; change e = 3 at h; subst e; rw [Nat.mul_comm] at he; omega

/-- Conditional period transfer: certify three return tests to exclude every smaller one. -/
theorem exactPeriod (f : α → α) (x : α)
    (h : iter f 6081 x = x)
    (h3 : iter f 3 x ≠ x) (hp : iter f 2027 x ≠ x) (n : Nat) :
    iter f n x = x ↔ 6081 ∣ n := by
  constructor
  · intro hn
    let g := Nat.gcd 6081 n
    have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by decide)
    have gd : g ∣ 6081 := Nat.gcd_dvd_left _ _
    have gl := Nat.le_of_dvd (by decide : 0 < 6081) gd
    have gh : iter f g x = x := returns_gcd f x 6081 n h hn
    have hs := divisors6081 g gd
    change g = 1 ∨ g = 3 ∨ g = 2027 ∨ g = 6081 at hs
    rcases hs with h1 | h2 | h4 | he
    · have hh := returns_mul f x g gh 3
      rw [h1] at hh
      exact False.elim (h3 (by simpa using hh))
    · exact False.elim (h3 (h2 ▸ gh))
    · exact False.elim (hp (h4 ▸ gh))
    · exact he ▸ Nat.gcd_dvd_right 6081 n
  · rintro ⟨a, rfl⟩
    rw [Nat.mul_comm]
    exact returns_mul f x 6081 h a

#print axioms exactPeriod
end Ring2027
namespace Ring2027

def width := 2027
def rot (a k : Nat) : Nat :=
  ((a <<< k) % (1 <<< width)) ||| (a >>> (width-k))
def offsets : List Nat :=
  (List.range 1013).map (fun i => ((i+1)*(i+1) % width + 1) % width)
/-- One tick propagates an observation mask by all square offsets plus one. -/
def advance (a : Nat) : Nat :=
  offsets.foldl (fun acc k => acc ^^^ rot a k) 0
def rows : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, m => m :: rows n (advance m)
def measurements : List Nat := rows width 1
def reduce : List Nat → Nat → Nat
  | [], a => a
  | b::bs, a => reduce bs (if a.testBit (Nat.log2 b) then a ^^^ b else a)
def basis : List Nat → List Nat → List Nat
  | [], bs => bs
  | a::as, bs =>
    let t := reduce bs a
    basis as (if t = 0 then bs else bs ++ [t])
def dataBasis : List Nat := basis measurements []
def singletonMasks : List Nat := (List.range width).map (fun i => 1 <<< i)
set_option maxRecDepth 30000
set_option maxHeartbeats 0

/-- Exact finite Boolean Gaussian elimination, evaluated by Lean's native compiler. -/
theorem readoutCertificate :
    singletonMasks.all (fun b => reduce dataBasis b == 0) = true := by native_decide

def parity (x : Nat → Bool) : List Nat → Nat → Bool
  | [], _ => false
  | i::is, a =>
    Bool.xor (x i && a.testBit i) (parity x is a)

theorem parity_zero (x : Nat → Bool) (is : List Nat) :
    parity x is 0 = false := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [parity, ih]

theorem parity_xor (x : Nat → Bool) (is : List Nat) (a b : Nat) :
    parity x is (a ^^^ b) = Bool.xor (parity x is a) (parity x is b) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [parity, Nat.testBit_xor, ih]
    cases x i <;> cases a.testBit i <;> cases b.testBit i <;>
      cases parity x is a <;> cases parity x is b <;> decide

theorem parity_singleton (x : Nat → Bool) (is : List Nat) (i : Nat)
    (h : is.Nodup) :
    parity x is (1 <<< i) = (if i ∈ is then x i else false) := by
  induction is with
  | nil => simp [parity]
  | cons j is ih =>
    have hn := List.nodup_cons.mp h
    simp only [parity, ih hn.2, Nat.testBit_shiftLeft, List.mem_cons]
    by_cases hji : j = i
    · subst j; simp [hn.1]
    · by_cases hj : i ≤ j
      · have hz : j - i ≠ 0 := by omega
        have hb : (1:Nat).testBit (j-i) = false := by
          cases hd : j-i with
          | zero => contradiction
          | succ k => simp [Nat.testBit_succ]
        simp [Ne.symm hji, hj, hb]
      · simp [Ne.symm hji, hj]

theorem reduce_read (r : Nat → Bool)
    (rx : ∀ a b, r (a ^^^ b) = Bool.xor (r a) (r b))
    (bs : List Nat) (a : Nat) (hz : ∀ b ∈ bs, r b = false) :
    r (reduce bs a) = r a := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have hb := hz b (by simp)
    rw [reduce, ih _ (fun c hc => hz c (by simp [hc]))]
    split
    · rw [rx, hb]; cases r a <;> rfl
    · rfl

theorem basis_read (r : Nat → Bool)
    (rx : ∀ a b, r (a ^^^ b) = Bool.xor (r a) (r b))
    (as bs : List Nat) (ha : ∀ a ∈ as, r a = false)
    (hb : ∀ b ∈ bs, r b = false) :
    ∀ b ∈ basis as bs, r b = false := by
  induction as generalizing bs with
  | nil => exact hb
  | cons a as ih =>
    have hz : r (reduce bs a) = false :=
      (reduce_read r rx bs a hb).trans (ha a (by simp))
    simp only [basis]
    apply ih _ (fun c hc => ha c (by simp [hc]))
    intro c hc
    split at hc
    · exact hb c hc
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with h | h
      · exact hb c h
      · simpa [h] using hz

/-- All 2027 bits are observable: a board with zero observations was dark.
    Model: parity x (List.range width) a is evaluation of a mask on board x.
    Applying advance to the mask is one step of backward light propagation. -/
theorem zeroReadout (x : Nat → Bool)
    (h : ∀ a ∈ measurements, parity x (List.range width) a = false)
    (i : Nat) (hi : i < width) : x i = false := by
  let r := parity x (List.range width)
  have hb : ∀ b ∈ dataBasis, r b = false :=
    basis_read r (parity_xor x _) measurements [] h (by simp)
  have hm : 1 <<< i ∈ singletonMasks := by
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hr := (List.all_eq_true.mp readoutCertificate) _ hm
  have hzero : reduce dataBasis (1 <<< i) = 0 := by simpa using hr
  have hv := reduce_read r (parity_xor x _) dataBasis (1 <<< i) hb
  rw [hzero] at hv
  change parity x (List.range width) 0 = parity x (List.range width) (1 <<< i) at hv
  rw [parity_zero, parity_singleton x _ i List.nodup_range,
    ite_eq_left (List.mem_range.mpr hi)] at hv
  exact hv.symm


theorem parity_pointwise_xor (x y : Nat → Bool) (is : List Nat) (a : Nat) :
    parity (fun i => Bool.xor (x i) (y i)) is a =
      Bool.xor (parity x is a) (parity y is a) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [parity, ih]
    cases x i <;> cases y i <;> cases a.testBit i <;>
      cases parity x is a <;> cases parity y is a <;> decide

theorem readoutInjective (x y : Nat → Bool)
    (h : ∀ a ∈ measurements, parity x (List.range width) a = parity y (List.range width) a)
    (i : Nat) (hi : i < width) : x i = y i := by
  have hv := zeroReadout (fun j => Bool.xor (x j) (y j)) (by
    intro a ha
    rw [parity_pointwise_xor, h a ha]
    cases parity y (List.range width) a <;> rfl) i hi
  cases hx : x i <;> cases hy : y i <;> simp_all
#print axioms readoutInjective

end Ring2027
namespace Ring2027
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def readLamp (x : Nat → Bool) (t : Nat) : Bool :=
  parity x (List.range width) (iter advance t 1)

def diffRows : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, a, b => (a ^^^ b) :: diffRows n (advance a) (advance b)

def diffBasis (d : Nat) : List Nat :=
  basis (diffRows width 1 (iter advance d 1)) []

def pairs : List Nat := (List.range width).map (fun i => (1 <<< i) ^^^ 1)

theorem returnsClock : iter advance 6081 1 = 1 := by native_decide
theorem noShortClockCertificate :
    pairs.all (fun a => reduce (diffBasis 3) a == 0) = true ∧
      pairs.all (fun a => reduce (diffBasis 2027) a == 0) = true := by native_decide

theorem diffRowsZero (r : Nat → Bool)
    (rx : ∀ a b, r (a ^^^ b) = Bool.xor (r a) (r b))
    (n a b : Nat) (h : ∀ t, r (iter advance t a) = r (iter advance t b)) :
    ∀ m ∈ diffRows n a b, r m = false := by
  induction n generalizing a b with
  | zero => simp [diffRows]
  | succ n ih =>
    intro m hm
    simp only [diffRows, List.mem_cons] at hm
    rcases hm with h0 | hh
    · rw [h0, rx]
      have ht := h 0
      change r a = r b at ht
      rw [ht]; cases r b <;> rfl
    · apply ih (advance a) (advance b) _ m hh
      intro t
      have ht := h (t+1)
      rw [iter_add, iter_add] at ht
      exact ht

private theorem eq_from_false_xor (a b : Bool) :
    false = Bool.xor a b → a = b := by
  cases a <;> cases b <;> decide

theorem shorterSubperiodForcesConstant (x : Nat → Bool) (d : Nat)
    (cert : pairs.all (fun a => reduce (diffBasis d) a == 0) = true)
    (per : ∀ t, readLamp x (t+d) = readLamp x t)
    (i : Nat) (hi : i < width) : x i = x 0 := by
  let r := parity x (List.range width)
  have hr : ∀ t, r (iter advance t 1) = r (iter advance t (iter advance d 1)) := by
    intro t
    rw [← iter_add]
    exact (per t).symm
  have hbs : ∀ b ∈ diffBasis d, r b = false :=
    basis_read r (parity_xor x _) _ [] (diffRowsZero r (parity_xor x _) _ _ _ hr) (by simp)
  let m := (1 <<< i) ^^^ 1
  have hm : m ∈ pairs := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have hz : reduce (diffBasis d) m = 0 := by
    exact beq_iff_eq.mp ((List.all_eq_true.mp cert) m hm)
  have hp := reduce_read r (parity_xor x _) (diffBasis d) m hbs
  rw [hz] at hp
  change parity x (List.range width) 0 = parity x (List.range width) ((1 <<< i) ^^^ (1 <<< 0)) at hp
  rw [parity_zero, parity_xor, parity_singleton x _ i List.nodup_range,
    parity_singleton x _ 0 List.nodup_range, ite_eq_left (List.mem_range.mpr hi),
    ite_eq_left (List.mem_range.mpr (by decide : 0 < width))] at hp
  exact eq_from_false_xor _ _ hp

def tick (s : Nat → Bool) (i : Nat) : Bool := s (i+1)
theorem iter_tick (s : Nat → Bool) (n i : Nat) : iter tick n s i = s (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change iter tick n s (i+1) = s (i+(n+1))
    rw [ih, show i+1+n = i+(n+1) by omega]

/-- For the literal 2027-lamp mask rule, one lamp has least positive period 6081
    whenever the starting board was nonconstant. -/
theorem leastLampPeriod (x : Nat → Bool) (nonconstant : ∃ i, i < width ∧ x i ≠ x 0)
    (d : Nat) :
    (∀ t, readLamp x (t+d) = readLamp x t) ↔ 6081 ∣ d := by
  have hclock : iter tick 6081 (readLamp x) = readLamp x := by
    funext i
    rw [iter_tick]
    unfold readLamp
    rw [iter_add, returnsClock]
  have h3 : iter tick 3 (readLamp x) ≠ readLamp x := by
    intro he
    obtain ⟨i,hi,hn⟩ := nonconstant
    apply hn
    apply shorterSubperiodForcesConstant x 3 noShortClockCertificate.1 _ i hi
    intro t
    have ht := congrFun he t
    rwa [iter_tick] at ht
  have hp : iter tick 2027 (readLamp x) ≠ readLamp x := by
    intro he
    obtain ⟨i,hi,hn⟩ := nonconstant
    apply hn
    apply shorterSubperiodForcesConstant x 2027 noShortClockCertificate.2 _ i hi
    intro t
    have ht := congrFun he t
    rwa [iter_tick] at ht
  rw [← exactPeriod tick (readLamp x) hclock h3 hp d]
  constructor
  · intro h
    funext i
    simpa only [iter_tick] using h i
  · intro h t
    have ht := congrFun h t
    rwa [iter_tick] at ht

#print axioms leastLampPeriod
end Ring2027
namespace Ring2027
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def sites : List Nat := (List.range 1014).filter (· != 5)
def stillStep (a : Nat) : Nat :=
  (List.range 1013).foldl (fun acc i => acc ^^^ rot a (((i+1)*(i+1)) % width)) 0
def spatialSamples : List Nat :=
  phi :: sites.flatMap (fun i => [1 <<< i, rot residues i, rot doubled i])
def spatialAugmented : List Nat := (1 <<< 5) :: (1 <<< 1014) :: spatialSamples
def invisible1 : Nat := 0x77f869ead4d0000a06792f63ab1db7f3fe4de016dd6090ebfec45050ed0c0964b8cb0133cc5d21aaa06efa617cd74bcf5a73806be0cf3db5b2c433768010bdf086afb68a2e79caced8781fc4a20a9e8714ed776b1864138a728872396f443dfbfe82152471066d5ee72d18eb3126b0ca1b5bff851861a240cdebd7bf82bce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020
def invisible2 : Nat := 0x69199f1a207bd492952c95dbaf32cc37937431b307429df451d441e9d0ae9079e720a8bfd6205c67b70cdc6dd4e839dbe37ae38d002fad491883ea7eff9ea4035fd38011a1900577b8b847b4bc1ae247c613a30dbff66ccf0c670193fa1d1905ad8d811db98dab65dde44a2e8eda69909da53546879148aab3925eaf3ce1ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem stillMaskCertificate :
    stillStep 1 = residues ∧ stillStep residues = doubled := by native_decide

theorem augmentedComplete :
    singletonMasks.all (fun m => reduce (basis spatialAugmented []) m == 0) = true :=
  by native_decide

theorem invisibleCertificate :
    spatialSamples.all (fun m => !parity (Nat.testBit invisible1) (List.range width) m) = true ∧
    spatialSamples.all (fun m => !parity (Nat.testBit invisible2) (List.range width) m) = true ∧
    invisible1.testBit 5 = true ∧ invisible1.testBit 1014 = false ∧
    invisible2.testBit 5 = false ∧ invisible2.testBit 1014 = true := by native_decide

theorem completeZeros (masks : List Nat)
    (cert : singletonMasks.all (fun m => reduce (basis masks []) m == 0) = true)
    (x : Nat → Bool)
    (h : ∀ a ∈ masks, parity x (List.range width) a = false)
    (i : Nat) (hi : i < width) : x i = false := by
  let r := parity x (List.range width)
  have hb : ∀ b ∈ basis masks [], r b = false :=
    basis_read r (parity_xor x _) masks [] h (by simp)
  have hm : 1 <<< i ∈ singletonMasks :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hz : reduce (basis masks []) (1 <<< i) = 0 := by
    exact beq_iff_eq.mp ((List.all_eq_true.mp cert) _ hm)
  have hv := reduce_read r (parity_xor x _) (basis masks []) (1 <<< i) hb
  rw [hz] at hv
  change parity x (List.range width) 0 = parity x (List.range width) (1 <<< i) at hv
  rw [parity_zero, parity_singleton x _ i List.nodup_range,
    ite_eq_left (List.mem_range.mpr hi)] at hv
  exact hv.symm

/-- There is at most one board per pair of extra bits in each feasible record. -/
theorem augmentedUnique (x y : Nat → Bool)
    (h : ∀ m ∈ spatialSamples, parity x (List.range width) m = parity y (List.range width) m)
    (h5 : x 5 = y 5) (h1014 : x 1014 = y 1014)
    (i : Nat) (hi : i < width) : x i = y i := by
  have hv := completeZeros spatialAugmented augmentedComplete
    (fun j => Bool.xor (x j) (y j)) (by
      intro m hm
      rw [parity_pointwise_xor]
      simp only [spatialAugmented, List.mem_cons] at hm
      rcases hm with h1 | h2 | hh
      · rw [h1, parity_singleton x _ 5 List.nodup_range,
          parity_singleton y _ 5 List.nodup_range, ite_eq_left (by decide : 5 ∈ List.range width),
          ite_eq_left (by decide : 5 ∈ List.range width), h5]
        cases y 5 <;> rfl
      · rw [h2, parity_singleton x _ 1014 List.nodup_range,
          parity_singleton y _ 1014 List.nodup_range, ite_eq_left (by decide : 1014 ∈ List.range width),
          ite_eq_left (by decide : 1014 ∈ List.range width), h1014]
        cases y 1014 <;> rfl
      · rw [h m hh]
        cases parity y (List.range width) m <;> rfl) i hi
  cases hx : x i <;> cases hy : y i <;> simp_all

def changeBits (a b : Bool) (i : Nat) : Bool :=
  Bool.xor (a && invisible1.testBit i) (b && invisible2.testBit i)

theorem parity_dark (is : List Nat) (m : Nat) :
    parity (fun _ => false) is m = false := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [parity, ih]

/-- All four choices of the two relative bits are realized in each feasible record.
    Together with augmentedUnique this gives exactly four boards on the 2027 sites. -/
theorem allFour (x : Nat → Bool) (a b : Bool) :
    ∃ y : Nat → Bool,
      (∀ m ∈ spatialSamples, parity y (List.range width) m = parity x (List.range width) m) ∧
      y 5 = Bool.xor (x 5) a ∧ y 1014 = Bool.xor (x 1014) b := by
  refine ⟨fun i => Bool.xor (x i) (changeBits a b i), ?_, ?_, ?_⟩
  · intro m hm
    have h1 := (List.all_eq_true.mp invisibleCertificate.1) m hm
    have h2 := (List.all_eq_true.mp invisibleCertificate.2.1) m hm
    rw [parity_pointwise_xor]
    have hz : parity (changeBits a b) (List.range width) m = false := by
      unfold changeBits
      rw [parity_pointwise_xor]
      have hu : parity (fun i => a && invisible1.testBit i) (List.range width) m = false := by
        cases a
        · exact parity_dark _ _
        · change parity (Nat.testBit invisible1) (List.range width) m = false
          cases ht : parity (Nat.testBit invisible1) (List.range width) m <;> simp [ht] at h1 ⊢
      have hv : parity (fun i => b && invisible2.testBit i) (List.range width) m = false := by
        cases b
        · exact parity_dark _ _
        · change parity (Nat.testBit invisible2) (List.range width) m = false
          cases ht : parity (Nat.testBit invisible2) (List.range width) m <;> simp [ht] at h2 ⊢
      rw [hu,hv]
      rfl
    rw [hz]; cases parity x (List.range width) m <;> rfl
  · simp [changeBits, invisibleCertificate.2.2.1, invisibleCertificate.2.2.2.2.1]
  · simp [changeBits, invisibleCertificate.2.2.2.1, invisibleCertificate.2.2.2.2.2]

#print axioms augmentedUnique
#print axioms allFour
end Ring2027
