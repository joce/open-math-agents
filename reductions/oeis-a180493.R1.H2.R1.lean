import OMAReductions.R_oeis_a180493_R1

/-!
# The factorial-divisibility tail of A180493

Credit: @joce

A prime ell with 6 * ell < p < 35 * ell in the same residue class modulo 60
gives more copies of ell in the remainder product than in p!. A checked
prime ladder covers the finite range. The analytic hypotheses are the two
ranges of the explicit prime interval theorem of Cullinan and Hajir (2012),
Theorem 1, https://emis.de/ft/4915.
-/

open Finset OMA.S_oeis_a180493

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem factorial_tail_of_explicit_intervals
    (hAP : ∀ (x : ℝ), 106706 ≤ x → ∀ a : ℕ, a.Coprime 60 →
      ∃ ell : ℕ, ell.Prime ∧ Nat.ModEq 60 ell a ∧ x < ell ∧
        (ell : ℝ) ≤ (131 / 125 : ℝ) * x) :
    OMA.R_oeis_a180493_R1.H2 := by
  let remainderProduct (p : ℕ) : ℕ := ∏ j ∈ Finset.Ico 2 p, p % j

  let quotientPairs (k : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 17).product (Finset.Icc 1 33)).filter
      fun x => x.2 ∣ 60 ∧ x.2 ∣ x.1 - 1 ∧ (x.2 + 1) * x.1 ≤ k

  have enough_pairs : ∀ k : Fin 35, 6 ≤ k.val → k.val < (quotientPairs k.val).card := by
    decide +kernel

  let modulusIndex (p ell : ℕ) (x : ℕ × ℕ) : ℕ := (p - x.1 * ell) / x.2

  have selected_modulus {p ell : ℕ} (hpos : 0 < ell)
      (hmod : Nat.ModEq 60 p ell) (hrem : 0 < p % ell) {x : ℕ × ℕ}
      (hx : x ∈ quotientPairs (p / ell)) :
      modulusIndex p ell x ∈ Finset.Ico 2 p ∧
        p % modulusIndex p ell x = x.1 * ell ∧
        x.2 * modulusIndex p ell x + x.1 * ell = p := by
    have hsplit := Finset.mem_filter.mp hx
    obtain ⟨hmemT, hmemD⟩ := Finset.mem_product.mp hsplit.1
    obtain ⟨hd60, hdT, hlimit⟩ := hsplit.2
    have ht : 1 ≤ x.1 := (Finset.mem_Icc.mp hmemT).1
    have hd : 1 ≤ x.2 := (Finset.mem_Icc.mp hmemD).1
    have htell : 0 < x.1 * ell := Nat.mul_pos (by omega) hpos
    have hsize : x.2 * (x.1 * ell) + x.1 * ell < p := by
      have hdiv := Nat.mod_add_div p ell
      calc
        _ = (x.2 + 1) * x.1 * ell := by ring
        _ ≤ (p / ell) * ell := Nat.mul_le_mul_right ell hlimit
        _ < p := by
          rw [mul_comm (p / ell) ell]
          omega
    have htP : x.1 * ell ≤ p := by omega
    have hcongP : Nat.ModEq x.2 p ell := Nat.ModEq.of_dvd hd60 hmod
    have hcongT : Nat.ModEq x.2 (x.1 * ell) ell := by
      obtain ⟨w, hw⟩ := hdT
      have htEq : x.1 = x.2 * w + 1 := by omega
      change (x.1 * ell) % x.2 = ell % x.2
      rw [htEq, add_mul, mul_assoc, one_mul]
      simp [Nat.add_mod]
    have hdvd : x.2 ∣ p - x.1 * ell :=
      (Nat.modEq_iff_dvd' htP).mp (hcongT.trans hcongP.symm)
    let j := modulusIndex p ell x
    have hj : x.2 * j = p - x.1 * ell := by
      simpa [j, modulusIndex, Nat.mul_comm] using Nat.div_mul_cancel hdvd
    have hform : x.2 * j + x.1 * ell = p := by omega
    have hjG : x.1 * ell < j := by
      by_contra! h
      have hl := Nat.mul_le_mul_left x.2 h
      omega
    have hjL : j < p := by
      have hl := Nat.mul_le_mul_right j hd
      simp at hl
      omega
    have h2 : 2 ≤ j := by omega
    refine ⟨Finset.mem_Ico.mpr ⟨h2, hjL⟩, ?_, hform⟩
    calc
      p % j = (x.2 * j + x.1 * ell) % j :=
        congrArg (fun n : ℕ => n % j) hform.symm
      _ = x.1 * ell := by simp [Nat.add_mod, Nat.mod_eq_of_lt hjG]

  have index_injective_on {p ell : ℕ} (hpos : 0 < ell)
      (hmod : Nat.ModEq 60 p ell) (hrem : 0 < p % ell) :
      Set.InjOn (modulusIndex p ell) (quotientPairs (p / ell) : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    have hx' := selected_modulus hpos hmod hrem hx
    have hy' := selected_modulus hpos hmod hrem hy
    have ht : x.1 * ell = y.1 * ell := by
      rw [← hx'.2.1, ← hy'.2.1, hxy]
    have he : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right hpos ht
    have hd : x.2 * modulusIndex p ell x = y.2 * modulusIndex p ell x := by
      rw [hxy]
      have h1 := hx'.2.2
      have h2 := hy'.2.2
      rw [hxy, he] at h1
      omega
    have hxpos : 0 < modulusIndex p ell x :=
      lt_of_lt_of_le (by decide) (Finset.mem_Ico.mp hx'.1).1
    exact Prod.ext he (Nat.eq_of_mul_eq_mul_right hxpos hd)

  have nondivisibility_of_witness {p ell : ℕ} (hp : p.Prime) (hell : ell.Prime)
      (hmod : Nat.ModEq 60 p ell) (hl : 6 * ell < p) (hu : p < 35 * ell)
      (hsq : p < ell ^ 2) :
      ¬ remainderProduct p ∣ p.factorial := by
    intro hDvd
    have hE := hell.pos
    have hrem : 0 < p % ell := by
      by_contra! hz
      have hdiv : ell ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      rcases (Nat.dvd_prime hp).mp hdiv with he | he
      · exact hell.ne_one he
      · omega
    have hk6 : 6 ≤ p / ell := (Nat.le_div_iff_mul_le hE).mpr hl.le
    have hk35 : p / ell < 35 := (Nat.div_lt_iff_lt_mul hE).mpr hu
    let T := (quotientPairs (p / ell)).image (modulusIndex p ell)
    have hcard : p / ell < T.card := by
      rw [show T.card = (quotientPairs (p / ell)).card from
        Finset.card_image_of_injOn (index_injective_on hE hmod hrem)]
      exact enough_pairs ⟨p / ell, hk35⟩ hk6
    have hsub : T ⊆ Finset.Ico 2 p := by
      intro j hj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
      exact (selected_modulus hE hmod hrem hx).1
    have hpow : ell ^ T.card ∣ ∏ j ∈ T, p % j := by
      rw [← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro j hj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
      rw [(selected_modulus hE hmod hrem hx).2.1]
      exact dvd_mul_left ell x.1
    have hfd := hpow.trans ((Finset.prod_dvd_prod_of_subset T (Finset.Ico 2 p) (fun j => p % j) hsub).trans hDvd)
    have hval : p.factorial.factorization ell = p / ell := by
      have hl2 : Nat.log ell p < 2 := Nat.log_lt_of_lt_pow' (by decide) hsq
      rw [Nat.factorization_factorial hell hl2]
      simp [show Finset.Ico (1 : ℕ) 2 = {1} by decide]
    have hh := (hell.pow_dvd_iff_le_factorization p.factorial_ne_zero).mp hfd
    rw [hval] at hh
    omega

  let primeLadder : ℕ → List ℕ := fun
    | 1 => [61, 241, 1381, 7741, 45121]
    | 7 => [127, 727, 4027, 23227]
    | 11 => [131, 491, 2711, 15791, 92111]
    | 13 => [73, 373, 2113, 12253, 71473]
    | 17 => [137, 797, 4637, 27017]
    | 19 => [139, 739, 4219, 24499]
    | 23 => [83, 443, 2543, 14783, 86183]
    | 29 => [149, 809, 4649, 26849]
    | 31 => [151, 811, 4651, 27091]
    | 37 => [157, 877, 5077, 29437]
    | 41 => [101, 521, 2861, 16661, 97001]
    | 43 => [163, 883, 5023, 29023]
    | 47 => [107, 587, 3407, 19727, 115067]
    | 49 => [109, 409, 2269, 13009, 75709]
    | 53 => [113, 653, 3593, 20873, 121553]
    | 59 => [59, 239, 1319, 7559, 43499]
    | _ => []

  let checkLadder (r lo : ℕ) (witnesses : List ℕ) : Bool :=
    List.rec (motive := fun _ => ℕ → Bool)
      (fun start => decide (746942 < start))
      (fun ell _ previous start =>
        decide (ell.Prime ∧ ell % 60 = r ∧ 35 ≤ ell ∧
          6 * ell < start ∧ start < 35 * ell) && previous (35 * ell))
      witnesses lo

  have checkLadder_sound {r : ℕ} {witnesses : List ℕ} {lo : ℕ}
      (h : checkLadder r lo witnesses = true) {p : ℕ} (hpR : p % 60 = r)
      (hlo : lo ≤ p) (hhi : p ≤ 746942) :
      ∃ ell : ℕ, ell.Prime ∧ Nat.ModEq 60 p ell ∧
        6 * ell < p ∧ p < 35 * ell ∧ p < ell ^ 2 := by
    induction witnesses generalizing lo with
    | nil =>
      have hlt : 746942 < lo := of_decide_eq_true h
      omega
    | cons ell tail ih =>
      change (decide (ell.Prime ∧ ell % 60 = r ∧ 35 ≤ ell ∧
        6 * ell < lo ∧ lo < 35 * ell) && checkLadder r (35 * ell) tail) = true at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hpr, hR, h35, hlol, _⟩ :
          ell.Prime ∧ ell % 60 = r ∧ 35 ≤ ell ∧ 6 * ell < lo ∧ lo < 35 * ell :=
        of_decide_eq_true h.1
      by_cases hlt : p < 35 * ell
      · have hsq : 35 * ell ≤ ell ^ 2 := by
          rw [pow_two]
          exact Nat.mul_le_mul_right ell h35
        exact ⟨ell, hpr, hpR.trans hR.symm, hlol.trans_le hlo, hlt, hlt.trans_le hsq⟩
      · exact ih h.2 (by omega)

  have prime_ladders_certified :
      ∀ r : Fin 60, r.val.Coprime 60 → checkLadder r.val 1001 (primeLadder r.val) = true := by
    have hclasses : ∀ r : Fin 60, r.val.Coprime 60 →
        r.val ∈ ({1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59} : Finset ℕ) := by
      decide +kernel
    intro r hr
    have hmem := hclasses r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      rw [h]
      norm_num [checkLadder, primeLadder, Bool.and_eq_true]

  have prime_coprime_60 {p : ℕ} (hp : p.Prime) (h : 60 < p) : p.Coprime 60 :=
    (hp.coprime_iff_not_dvd).2 fun hd => (not_le_of_gt h) (Nat.le_of_dvd (by decide) hd)

  have checked_finite_range {p : ℕ} (hp : p.Prime)
      (hlo : 1001 ≤ p) (hhi : p ≤ 746942) :
      ¬ remainderProduct p ∣ p.factorial := by
    let r : Fin 60 := ⟨p % 60, Nat.mod_lt _ (by decide)⟩
    have hcop : r.val.Coprime 60 := by
      change Nat.gcd (p % 60) 60 = 1
      rw [← Nat.gcd_rec 60 p]
      exact (prime_coprime_60 hp (by omega)).symm
    have hcert := prime_ladders_certified r hcop
    obtain ⟨ell, hEll, hm, hl, hu, hsq⟩ := checkLadder_sound hcert rfl hlo hhi
    exact nondivisibility_of_witness hp hEll hm hl hu hsq

  let ExplicitPrimeIntervals60 : Prop :=
    ∀ (x : ℝ), 106706 ≤ x → ∀ a : ℕ, a.Coprime 60 →
      ∃ ell : ℕ, ell.Prime ∧ Nat.ModEq 60 ell a ∧ x < ell ∧
        (ell : ℝ) ≤ (131 / 125 : ℝ) * x

  have analytic_range (hAP : ExplicitPrimeIntervals60) {p : ℕ}
      (hp : p.Prime) (hlarge : 746942 ≤ p) :
      ¬ remainderProduct p ∣ p.factorial := by
    let x : ℝ := (p : ℝ) / 7
    have hpR : (746942 : ℝ) ≤ p := by exact_mod_cast hlarge
    have hx : 106706 ≤ x := by dsimp [x]; linarith
    obtain ⟨ell, hEll, hcong, hlt, hle⟩ := hAP x hx p (prime_coprime_60 hp (by omega))
    have hlt7 : p < 7 * ell := by
      dsimp [x] at hlt
      exact_mod_cast (show (p : ℝ) < 7 * (ell : ℝ) by linarith)
    have hlt6 : 6 * ell < p := by
      dsimp [x] at hle
      exact_mod_cast (show 6 * (ell : ℝ) < p by linarith)
    have hel : 7 ≤ ell := by omega
    have hsq : p < ell ^ 2 := hlt7.trans_le (by rw [pow_two]; exact Nat.mul_le_mul_right ell hel)
    exact nondivisibility_of_witness hp hEll hcong.symm hlt6 (by omega) hsq

  have range_above_1000 (hAP : ExplicitPrimeIntervals60) {p : ℕ}
      (hp : p.Prime) (hmin : 1001 ≤ p) :
      ¬ remainderProduct p ∣ p.factorial := by
    by_cases h : p ≤ 746942
    · exact checked_finite_range hp hmin h
    · exact analytic_range hAP hp (by omega)

  have exact_H2_of_explicit_intervals (hAP : ExplicitPrimeIntervals60) :
      OMA.R_oeis_a180493_R1.H2 := by
    intro n hn
    have hprime : (prime n).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hbound : 1001 ≤ prime n := by
      have h := Nat.add_two_le_nth_prime (n - 1)
      unfold prime
      omega
    have hdiv : ¬ A180491 (prime n) ∣ (prime n).factorial :=
      range_above_1000 hAP hprime hbound
    have hnot : n ∉ listed := by
      intro h
      simp [listed] at h
      omega
    exact iff_of_false hdiv hnot
  exact exact_H2_of_explicit_intervals hAP

namespace OMA.R_oeis_a180493_R1_H2_R1

/-- Explicit primes in a short interval for the bounded part of the analytic estimate. -/
def H1 : Prop :=
  ∀ (x : ℝ), 106706 ≤ x → x < 10000000000 → ∀ a : ℕ, a.Coprime 60 →
    ∃ ell : ℕ, ell.Prime ∧ Nat.ModEq 60 ell a ∧ x < ell ∧
      (ell : ℝ) ≤ (131 / 125 : ℝ) * x

/-- Explicit primes in a short interval above the large-argument cutoff. -/
def H2 : Prop :=
  ∀ (x : ℝ), 10000000000 ≤ x → ∀ a : ℕ, a.Coprime 60 →
    ∃ ell : ℕ, ell.Prime ∧ Nat.ModEq 60 ell a ∧ x < ell ∧
      (ell : ℝ) ≤ (131 / 125 : ℝ) * x

theorem main : H1 → H2 → OMA.R_oeis_a180493_R1.H2 := by
  intro h1 h2
  apply factorial_tail_of_explicit_intervals
  intro x hx a ha
  by_cases hsmall : x < 10000000000
  · exact h1 x hx hsmall a ha
  · exact h2 x (le_of_not_gt hsmall) a ha

end OMA.R_oeis_a180493_R1_H2_R1
