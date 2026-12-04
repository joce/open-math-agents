import OMAReductions.R_oeis_a391251_R2

-- Credit: @joce
/-!
An odd exponent preserves the trailing block of ones of a Mersenne number.
If the result is palindromic, the reflected leading block forces at least one
bit of length loss. At odd width the length is odd by reduction modulo 3,
so the loss is at least two bits. Taking logarithms gives the respective
exponent cutoffs. A nontrivial odd power cannot itself be a Mersenne number.
-/
namespace OMA.R_oeis_a391251_R2_H2_R1

open OMA.S_oeis_a391251

private theorem two_dvd_case {K : ℕ} (hpal : Nat.digits 2 K = (Nat.digits 2 K).reverse)
    (heven : Even (Nat.digits 2 K).length) : 3 ∣ K := by
  let digs := (Nat.digits 2 K).map fun x : ℕ ↦ (x : ℤ)
  have hp : (Nat.digits 2 K).Palindrome := List.Palindrome.of_reverse_eq hpal.symm
  have he : Even digs.length := by simpa [digs] using heven
  have h := digs.alternatingSum_reverse
  have hr : digs.reverse = digs := (hp.map _).reverse_eq
  rw [hr, pow_succ', he.neg_one_pow, mul_one, neg_one_zsmul] at h
  have hz := eq_zero_of_neg_eq h.symm
  apply (Nat.dvd_iff_dvd_ofDigits 3 2 (-1 : ℤ) (by decide) K).2
  rw [Nat.ofDigits_neg_one]
  exact ⟨0, by simpa [digs] using hz⟩

private theorem tailOnes (n : ℕ) : Nat.ofDigits 2 (List.replicate n 1) = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, pow_succ]
    have h : 0 < (2 : ℕ)^n := by positivity
    omega

private theorem mersenneMod {n s : ℕ} (hs : Odd s) :
    ((2 ^ n - 1) ^ s) % (2 ^ n) = 2 ^ n - 1 := by
  have hpos : 0 < 2 ^ n := by positivity
  have hcast : ((2 ^ n - 1 : ℕ) : ZMod (2 ^ n)) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  conv_rhs => rw [← Nat.mod_eq_of_lt (show 2 ^ n - 1 < 2 ^ n by omega)]
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [Nat.cast_pow, hcast, hs.neg_one_pow]

private theorem leadingOnes {n s : ℕ} (hn : 0 < n) (hs : Odd s)
    (hpal : Nat.digits 2 ((2 ^ n - 1) ^ s) = (Nat.digits 2 ((2 ^ n - 1) ^ s)).reverse) :
    (2 ^ n - 1) * 2 ^ ((Nat.digits 2 ((2 ^ n - 1) ^ s)).length - n) ≤ (2 ^ n - 1) ^ s := by
  let k : ℕ := (2 ^ n - 1) ^ s
  let l := Nat.digits 2 k
  have hnlen : n ≤ l.length := by
    by_contra! hlt
    have hsmall := (Nat.lt_digits_length_iff (by decide : 1 < 2) k (k := n - 1)).not.mp
      (by show ¬ n - 1 < l.length; omega)
    have hnbase : 2 ^ (n - 1) ≤ 2 ^ n - 1 := by
      have hrewrite : n = n - 1 + 1 := by omega
      conv_rhs => rw [hrewrite, pow_succ]
      have hpos : 0 < 2 ^ (n - 1) := by positivity
      omega
    have hspos : 0 < s := hs.pos
    have hbase : 1 ≤ 2 ^ n - 1 := by
      exact (by positivity : 0 < 2 ^ (n - 1)).trans_le hnbase
    have hkbase : 2 ^ n - 1 ≤ k := by
      change 2 ^ n - 1 ≤ (2 ^ n - 1) ^ s
      simpa using (pow_le_pow_right₀ hbase hspos : (2 ^ n - 1 : ℕ)^1 ≤ (2 ^ n - 1)^s)
    omega
  have hmod : Nat.ofDigits 2 (l.take n) = Nat.ofDigits 2 (List.replicate n 1) := by
    rw [tailOnes, ← Nat.self_mod_pow_eq_ofDigits_take n k (by decide)]
    exact mersenneMod hs
  have htake : l.take n = List.replicate n 1 := by
    apply Nat.ofDigits_inj_of_len_eq (by decide : 1 < 2)
    · simp [List.length_take, min_eq_left hnlen]
    · intro x hx
      exact Nat.digits_lt_base (by decide) (List.mem_of_mem_take hx)
    · intro x hx
      simp only [List.mem_replicate] at hx
      omega
    · exact hmod
  have hsplit : l = (l.drop n).reverse ++ List.replicate n 1 := by
    calc
      l = l.reverse := hpal
      _ = (l.drop n).reverse ++ List.replicate n 1 := by
        conv_lhs => rw [← List.take_append_drop n l]
        rw [List.reverse_append, htake, List.reverse_replicate]
  have heq := congrArg (Nat.ofDigits 2) hsplit
  rw [Nat.ofDigits_append, tailOnes, List.length_reverse, List.length_drop] at heq
  change Nat.ofDigits 2 (Nat.digits 2 k) = _ at heq
  rw [Nat.ofDigits_digits] at heq
  change (2 ^ n - 1) * 2 ^ (l.length - n) ≤ k
  rw [mul_comm (2 ^ n - 1)]
  omega

private theorem strictLengthLoss {n s : ℕ} (hn : 0 < n) (hs : Odd s) (hs1 : 1 < s)
    (hpal : Nat.digits 2 ((2 ^ n - 1) ^ s) = (Nat.digits 2 ((2 ^ n - 1) ^ s)).reverse) :
    (Nat.digits 2 ((2 ^ n - 1) ^ s)).length < n * s := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, s = t + 1 := ⟨s - 1, by omega⟩
  have htpos : 0 < t := by omega
  let b : ℕ := 2 ^ n - 1
  let L := (Nat.digits 2 (b ^ s)).length
  have hnq : 1 < 2 ^ n := one_lt_pow₀ (by decide) hn.ne'
  have hbpos : 0 < b := by dsimp [b]; omega
  have hblt : b < 2 ^ n := by dsimp [b]; omega
  have hlead : b * 2 ^ (L - n) ≤ b ^ s := leadingOnes hn hs hpal
  change L < n * s
  by_contra! hbad
  have hexp : n * t ≤ L - n := by
    rw [ht, Nat.mul_succ] at hbad
    omega
  have hpow : b ^ t < (2 ^ n) ^ t := Nat.pow_lt_pow_left hblt htpos.ne'
  rw [← pow_mul] at hpow
  have hcmp : 2 ^ (n * t) ≤ (2 : ℕ) ^ (L - n) :=
    pow_le_pow_right₀ (by decide) hexp
  have hprod := Nat.mul_lt_mul_of_pos_left (hpow.trans_le hcmp) hbpos
  nth_rw 1 [ht, pow_succ'] at hlead
  omega

private theorem oddWidthLoss {n s : ℕ} (hn : Odd n) (hs : Odd s) (hs1 : 1 < s)
    (hpal : Nat.digits 2 ((2 ^ n - 1) ^ s) = (Nat.digits 2 ((2 ^ n - 1) ^ s)).reverse) :
    (Nat.digits 2 ((2 ^ n - 1) ^ s)).length + 2 ≤ n * s := by
  let b : ℕ := 2 ^ n - 1
  let L := (Nat.digits 2 (b ^ s)).length
  have hcast : (b : ZMod 3) = 1 := by
    have htwo : (2 : ZMod 3) = -1 := by decide
    dsimp [b]
    have hpos : 0 < (2 : ℕ)^n := by positivity
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
    change (2 : ZMod 3)^n - 1 = 1
    rw [htwo, hn.neg_one_pow]
    decide
  have hnot : ¬ 3 ∣ b ^ s := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff (b ^ s) 3).2 h
    rw [Nat.cast_pow, hcast, one_pow] at hz
    exact one_ne_zero hz
  have hodd : Odd L := Nat.not_even_iff_odd.mp fun he ↦ hnot (two_dvd_case hpal he)
  have hlt : L < n * s := strictLengthLoss hn.pos hs hs1 hpal
  have hoddns : Odd (n * s) := hn.mul hs
  obtain ⟨a, ha⟩ := hodd
  obtain ⟨c, hc⟩ := hoddns
  change L + 2 ≤ n * s
  omega

/-- Each lost bit gives the lower bound `(2^n - 1) * log 2` on the exponent. -/
private theorem exponentLoss {n s d : ℕ} (hn : 0 < n)
    (hbits : (Nat.digits 2 ((2 ^ n - 1) ^ s)).length + d ≤ n * s) :
    ((2 ^ n - 1 : ℕ) : ℝ) * (d * Real.log 2) < s := by
  let q : ℕ := 2 ^ n
  let b : ℕ := q - 1
  have hq : 1 < q := one_lt_pow₀ (by decide) hn.ne'
  have hb : 0 < b := by dsimp [b]; omega
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hqR : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqeq : (q : ℝ) = (b : ℝ) + 1 := by
    exact_mod_cast (show q = b + 1 by dsimp [b]; omega)
  let L := (Nat.digits 2 (b ^ s)).length
  have hlim : b ^ s < 2 ^ L := Nat.lt_base_pow_length_digits (by decide)
  have hpow : b ^ s * 2 ^ d < q ^ s := by
    calc
      b^s * 2^d < 2^L * 2^d := Nat.mul_lt_mul_of_pos_right hlim (by positivity)
      _ = 2^(L+d) := (pow_add _ _ _).symm
      _ ≤ 2^(n*s) := pow_le_pow_right₀ (by decide) hbits
      _ = q^s := pow_mul _ _ _
  have hpowR : (b : ℝ)^s * 2^d < (q : ℝ)^s := by exact_mod_cast hpow
  have hlog := Real.log_lt_log (show 0 < (b : ℝ)^s * 2^d by positivity) hpowR
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hratio := Real.log_le_sub_one_of_pos (div_pos hqR hbR)
  rw [Real.log_div hqR.ne' hbR.ne'] at hratio
  have hsub : (q : ℝ) / b - 1 = 1 / b := by
    rw [hqeq]
    field_simp
    ring
  rw [hsub] at hratio
  have hstep : (d : ℝ) * Real.log 2 < (s : ℝ) / b := by
    calc
      (d : ℝ) * Real.log 2 < (s : ℝ) * (Real.log q - Real.log b) := by
        rw [mul_sub]
        linarith
      _ ≤ (s : ℝ) * (1 / b) := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (s : ℝ) / b := by ring
  change (b : ℝ) * ((d : ℝ) * Real.log 2) < s
  rw [mul_comm, ← lt_div_iff₀ hbR]
  exact hstep

private theorem palindromeExponent {n s : ℕ} (hn : 0 < n) (hs : Odd s) (hs1 : 1 < s)
    (hpal : Nat.digits 2 ((2 ^ n - 1) ^ s) = (Nat.digits 2 ((2 ^ n - 1) ^ s)).reverse) :
    ((2 ^ n - 1 : ℕ) : ℝ) * Real.log 2 < s := by
  simpa using exponentLoss hn (d := 1) (strictLengthLoss hn hs hs1 hpal)

private theorem oddWidthExponent {n s : ℕ} (hn : Odd n) (hs : Odd s) (hs1 : 1 < s)
    (hpal : Nat.digits 2 ((2 ^ n - 1) ^ s) = (Nat.digits 2 ((2 ^ n - 1) ^ s)).reverse) :
    ((2 ^ n - 1 : ℕ) : ℝ) * (2 * Real.log 2) < s := by
  simpa using exponentLoss hn.pos (oddWidthLoss hn hs hs1 hpal)

/-- A nontrivial odd power of a Mersenne number of width at least two is never Mersenne. -/
private theorem notMersenne {n s : ℕ} (hn : 2 ≤ n) (hs : Odd s) (hs1 : 1 < s) (d : ℕ) :
    (2 ^ n - 1)^s ≠ 2^(d + 1) - 1 := by
  let q : ℕ := 2^n
  let b : ℕ := q - 1
  have hq4 : 4 ≤ q := by
    change 2^2 ≤ (2 : ℕ)^n
    exact pow_le_pow_right₀ (by decide) hn
  have hqEven : 2 ∣ q := dvd_pow_self 2 (by omega : n ≠ 0)
  obtain ⟨c, hc⟩ := hqEven
  obtain ⟨j, hj⟩ : ∃ j, c = j + 1 := ⟨c - 1, by omega⟩
  have hqj : q = 2 * j + 2 := by omega
  have hbj : b = 2 * j + 1 := by dsimp [b]; omega
  have hbq : b + 1 = q := by dsimp [b]; omega
  have hb1 : 1 < b := by omega
  have hfact : b^2 = 1 + (2 * q) * j := by rw [hbj, hqj]; ring
  have hmod : b^2 ≡ 1 [MOD 2 * q] := by
    rw [hfact]
    exact (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl 1)).symm
  obtain ⟨t, ht⟩ := hs
  have ho : b^s ≡ b [MOD 2*q] := by
    rw [ht, pow_succ, pow_mul]
    simpa using (hmod.pow t).mul_right b
  have hadd : b^s + 1 ≡ q [MOD 2*q] := by simpa only [hbq] using ho.add_right 1
  intro heq
  change b^s = 2^(d+1)-1 at heq
  have hpowerpos : 0 < (2 : ℕ)^(d+1) := by positivity
  have heq' : b^s + 1 = 2^(d+1) := by omega
  have hbpow : b < b^s := by
    simpa using (pow_lt_pow_right₀ hb1 hs1 : b^1 < b^s)
  have hnd : n+1 ≤ d+1 := by
    by_contra! hh
    have hc := pow_le_pow_right₀ (show 1 ≤ (2 : ℕ) by decide)
      (show d+1 ≤ n by omega)
    change 2^(d+1) ≤ q at hc
    omega
  have hd : 2*q ∣ b^s+1 := by
    rw [heq']
    simpa only [pow_succ', q] using (Nat.pow_dvd_pow 2 hnd)
  change (b^s + 1) % (2*q) = q % (2*q) at hadd
  rw [Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_of_lt (show q < 2*q by omega)] at hadd
  omega


private def TwoRuns (k : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ k = 2^c * (2^b * (2^a - 1) + 1) - 1

/-- Even Mersenne widths, beyond the one-bit exponent cutoff. -/
def H1 : Prop := ∀ n e : ℕ, 2 ≤ n → 2 ≤ e → Even n →
  ((2 ^ n - 1 : ℕ) : ℝ) * Real.log 2 < (2 * e - 1 : ℕ) →
  IsBinPal ((2 ^ n - 1) ^ (2 * e - 1)) →
  ¬ TwoRuns ((2 ^ n - 1) ^ (2 * e - 1)) →
  (2 ^ n - 1) ^ (2 * e - 1) = 27

/-- Odd Mersenne widths, beyond the two-bit exponent cutoff. -/
def H2 : Prop := ∀ n e : ℕ, 2 ≤ n → 2 ≤ e → Odd n →
  ((2 ^ n - 1 : ℕ) : ℝ) * (2 * Real.log 2) < (2 * e - 1 : ℕ) →
  IsBinPal ((2 ^ n - 1) ^ (2 * e - 1)) →
  ¬ TwoRuns ((2 ^ n - 1) ^ (2 * e - 1)) →
  (2 ^ n - 1) ^ (2 * e - 1) = 27

theorem main : H1 → H2 → OMA.R_oeis_a391251_R2.H2 := by
  intro hEven hOdd n e hn he _ hpal hRuns
  have hOddExp : Odd (2 * e - 1) := ⟨e - 1, by omega⟩
  have hExp : 1 < 2 * e - 1 := by omega
  apply Or.inl
  rcases Nat.even_or_odd n with h | h
  · exact hEven n e hn he h (palindromeExponent (by omega) hOddExp hExp hpal) hpal hRuns
  · exact hOdd n e hn he h (oddWidthExponent h hOddExp hExp hpal) hpal hRuns

private theorem oldCutoff {n s : ℕ} (hn : 2 ≤ n)
    (h : ((2 ^ n - 1 : ℕ) : ℝ) * Real.log 2 < (s : ℝ)) : 2^n < 2*s := by
  let q : ℕ := 2^n
  let b : ℕ := q-1
  have hq4 : 4 ≤ q := by
    change 2^2 ≤ (2 : ℕ)^n
    exact pow_le_pow_right₀ (by decide) hn
  have hb3 : 3 ≤ b := by dsimp [b]; omega
  have hbR : (3 : ℝ) ≤ b := by exact_mod_cast hb3
  have hbpos : 0 < (b : ℝ) := by linarith
  have hqeq : (q : ℝ) = (b : ℝ) + 1 := by
    exact_mod_cast (show q = b + 1 by dsimp [b]; omega)
  have hlog : (2/3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hproduct := mul_lt_mul_of_pos_left hlog hbpos
  change (b : ℝ) * Real.log 2 < (s : ℝ) at h
  have hcut : (q : ℝ) < 2 * (s : ℝ) := by rw [hqeq]; linarith
  exact_mod_cast hcut

private theorem classifyUnderCutoff (parent : OMA.R_oeis_a391251_R2.H2)
    {n e : ℕ} (hn : 2 ≤ n) (he : 2 ≤ e)
    (h : ((2 ^ n - 1 : ℕ) : ℝ) * Real.log 2 < (2 * e - 1 : ℕ))
    (hpal : IsBinPal ((2 ^ n - 1) ^ (2 * e - 1)))
    (hruns : ¬ TwoRuns ((2 ^ n - 1) ^ (2 * e - 1))) :
    (2 ^ n - 1) ^ (2 * e - 1) = 27 := by
  rcases parent n e hn he (oldCutoff hn h) hpal hruns with heq | ⟨d, hd⟩
  · exact heq
  · exact (notMersenne hn ⟨e - 1, by omega⟩ (by omega) d hd).elim

/-- The two cases together are equivalent to the parent hypothesis. -/
theorem parent_iff : OMA.R_oeis_a391251_R2.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro parent
    constructor
    · intro n e hn he _ h hpal hruns
      exact classifyUnderCutoff parent hn he h hpal hruns
    · intro n e hn he _ h hpal hruns
      apply classifyUnderCutoff parent hn he _ hpal hruns
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
      have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith
  · rintro ⟨h1, h2⟩
    exact main h1 h2

end OMA.R_oeis_a391251_R2_H2_R1
