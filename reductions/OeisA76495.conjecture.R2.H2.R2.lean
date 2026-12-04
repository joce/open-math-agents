import OMAReductions.R_OeisA76495_conjecture_R2

/-!
# Odd nonsquare divisor sums with remainder five

Credit: @joce

Separate the exact eight-prime case from the quotient-three and higher-quotient
cases. The product of the first fifty-three odd-prime abundancy bounds is below
five, so the higher-quotient case requires at least fifty-four primes.
-/

open ArithmeticFunction Finset
open scoped BigOperators

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem sigmaAtLeastFiveCard {n : ℕ} (hn : Odd n) (h : 5 * n ≤ sigma 1 n) :
    54 ≤ n.primeFactors.card := by
  let ideal (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

  let idealProd (s : Finset ℕ) : ℚ := ∏ p ∈ s, ideal p

  have ideal_nonnegative {p : ℕ} (hp : 2 ≤ p) : 0 ≤ ideal p := by
    unfold ideal
    have hpos : (1 : ℚ) < p := by exact_mod_cast (show 1 < p by omega)
    exact div_nonneg (by positivity) (by linarith)

  have ideal_antitone {p q : ℕ} (hq : 2 ≤ q) (hle : q ≤ p) :
      ideal p ≤ ideal q := by
    have hpQ : (1 : ℚ) < p := by exact_mod_cast (show 1 < p by omega)
    have hqQ : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
    have hleQ : (q : ℚ) ≤ p := by exact_mod_cast hle
    change (p : ℚ) / ((p : ℚ) - 1) ≤ (q : ℚ) / ((q : ℚ) - 1)
    rw [div_le_div_iff₀ (by linarith : 0 < (p : ℚ) - 1)
        (by linarith : 0 < (q : ℚ) - 1)]
    nlinarith

  have sigma_ratio_le_ideal {n : ℕ} (hn : n ≠ 0) :
      (sigma 1 n : ℚ) / (n : ℚ) ≤ idealProd n.primeFactors := by
    have hnum : (sigma 1 n : ℚ) =
        ∏ p ∈ n.primeFactors, (sigma 1 (p ^ n.factorization p) : ℚ) := by
      rw [← Nat.cast_prod]
      exact congrArg (fun x : ℕ => (x : ℚ)) (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hn)
    have hden : (n : ℚ) = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) := by
      rw [← Nat.cast_prod]
      exact congrArg (fun x : ℕ => (x : ℚ)) (Nat.prod_primeFactors_pow_factorization hn)
    unfold idealProd
    rw [hnum, hden, ← Finset.prod_div_distrib]
    apply Finset.prod_le_prod
    · intro p hp
      positivity
    · intro p hp
      have hh := SigmaFive.Four.ratio_upper (Nat.prime_of_mem_primeFactors hp) (n.factorization p)
      change (sigma 1 (p ^ n.factorization p) : ℚ) / (p : ℚ) ^ n.factorization p ≤ ideal p at hh
      simpa only [Nat.cast_pow] using hh

  let first53 (i : Fin 53) : ℕ := ![3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] i

  have count_below_first53 : ∀ i : Fin 53,
      ((Finset.range (first53 i)).filter fun p => p.Prime ∧ 3 ≤ p).card = i.val := by
    decide +kernel

  have first53_ge_three : ∀ i : Fin 53, 3 ≤ first53 i := by decide +kernel

  have ideal_prod_first53_lt_five : (∏ i, ideal (first53 i)) < 5 := by
    decide +kernel

  have ideal_ge_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ ideal p := by
    have h : (1 : ℚ) < p := by exact_mod_cast (show 1 < p by omega)
    unfold ideal
    apply (le_div_iff₀ (show 0 < (p : ℚ) - 1 by linarith)).mpr
    linarith

  have ideal_prod_lt_five_of_card_le_53 {s : Finset ℕ} (hs : s.card ≤ 53)
      (hprime : ∀ p ∈ s, p.Prime) (hodd : ∀ p ∈ s, 3 ≤ p) : idealProd s < 5 := by
    let f := s.orderEmbOfFin (k := s.card) rfl
    let embed : Fin s.card ↪ Fin 53 :=
      ⟨Fin.castLE hs, fun _ _ h => Fin.ext (congrArg (fun j : Fin 53 => j.val) h)⟩
    have firstRank (i : Fin s.card) : first53 (embed i) ≤ f i := by
      by_contra! hlt
      have hsub : Finset.image f (Finset.Iic i) ⊆
          (Finset.range (first53 (embed i))).filter (fun p => p.Prime ∧ 3 ≤ p) := by
        apply Finset.image_subset_iff.mpr
        intro j hj
        have hmem : f j ∈ s := Finset.orderEmbOfFin_mem _ _ _
        have hjle : j ≤ i := Finset.mem_Iic.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt (f.monotone hjle) hlt),
          hprime _ hmem, hodd _ hmem⟩
      have hcards := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ f.injective, Fin.card_Iic, count_below_first53] at hcards
      change i.val + 1 ≤ i.val at hcards
      omega
    calc
      idealProd s = ∏ i : Fin s.card, ideal (f i) := by
        unfold idealProd
        calc
          _ = ∏ p ∈ Finset.univ.map f.toEmbedding, ideal p :=
            congrArg (fun t : Finset ℕ => ∏ p ∈ t, ideal p)
              (Finset.map_orderEmbOfFin_univ s (k := s.card) rfl).symm
          _ = _ := by rw [Finset.prod_map]; rfl
      _ ≤ ∏ i : Fin s.card, ideal (first53 (embed i)) := by
        apply Finset.prod_le_prod
        · intro i _
          exact ideal_nonnegative ((by have := first53_ge_three (embed i); omega : 2 ≤
            first53 (embed i)).trans (firstRank i))
        · intro i _
          exact ideal_antitone (by have := first53_ge_three (embed i); omega) (firstRank i)
      _ = ∏ i ∈ Finset.univ.map embed, ideal (first53 i) := by rw [Finset.prod_map]
      _ ≤ ∏ i : Fin 53, ideal (first53 i) := by
        apply Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
        · intro i _
          exact ideal_nonnegative (by have := first53_ge_three i; omega)
        · intro i _ _
          exact ideal_ge_one (by have := first53_ge_three i; omega)
      _ < 5 := ideal_prod_first53_lt_five

  have card_ge_54_of_five_mul_le_sigma {n : ℕ} (hn : Odd n)
      (h : 5 * n ≤ sigma 1 n) : 54 ≤ n.primeFactors.card := by
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    by_contra! hcard
    have hlower (p : ℕ) (hp : p ∈ n.primeFactors) : 3 ≤ p := by
      have hpge := (Nat.prime_of_mem_primeFactors hp).two_le
      have hp2 : p ≠ 2 := fun h => hn.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
      omega
    have hlt := (sigma_ratio_le_ideal hn0).trans_lt
      (ideal_prod_lt_five_of_card_le_53 (by omega) (fun _ => Nat.prime_of_mem_primeFactors) hlower)
    have hnQ : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hQ := (div_lt_iff₀ hnQ).mp hlt
    exact (not_lt_of_ge h) (by exact_mod_cast hQ)
  exact card_ge_54_of_five_mul_le_sigma hn h

open ArithmeticFunction

namespace OMA.R_OeisA76495_conjecture_R2_H2_R2

/-- The exact eight-prime case can be checked with finitely many prime supports. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → n.primeFactors.card = 8 → ¬ IsSquare n → sigma 1 n % n ≠ 5

/-- After the eight-prime certificate, the quotient-three case needs at least nine primes. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 9 ≤ n.primeFactors.card → ¬ IsSquare n →
    sigma 1 n ≠ 3 * n + 5

/-- An odd quotient above three needs at least fifty-four distinct prime factors. -/
def H3 : Prop :=
  ∀ n k : ℕ, Odd n → 54 ≤ n.primeFactors.card → ¬ IsSquare n →
    Odd k → 5 ≤ k → sigma 1 n ≠ k * n + 5

theorem main : H1 → H2 → H3 → OMA.R_OeisA76495_conjecture_R2.H2 := by
  intro h1 h2 h3 n hn hcard hnsq hrem
  by_cases he : n.primeFactors.card = 8
  · exact h1 n hn he hnsq hrem
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  let k := sigma 1 n / n
  have hmod := Nat.mod_add_div (sigma 1 n) n
  rw [hrem] at hmod
  change 5 + n * k = sigma 1 n at hmod
  have hEq : sigma 1 n = k * n + 5 := by
    rw [Nat.mul_comm k n, ← hmod, Nat.add_comm]
  have hOdd : Odd k := SigmaFive.odd_quotient_of_even_sigma hn hrem
    (SigmaFive.even_sigma_of_odd_nonsquare hn0 hn hnsq)
  have hGT := SigmaFive.large_sigma_of_four_odd_factors hn (by omega)
  have hOne : k ≠ 1 := by
    intro hk
    simp [hk] at hmod
    omega
  by_cases hk : k = 3
  · rw [hk] at hEq
    exact h2 n hn (by omega) hnsq hEq
  have hFive : 5 ≤ k := by
    obtain ⟨r, hr⟩ := hOdd
    omega
  have hSigma : 5 * n ≤ sigma 1 n := by
    have hmul := Nat.mul_le_mul_right n hFive
    omega
  exact h3 n k hn (sigmaAtLeastFiveCard hn hSigma) hnsq hOdd hFive hEq

end OMA.R_OeisA76495_conjecture_R2_H2_R2
