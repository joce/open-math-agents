import OMAReductions.R_arxiv_2509_22035_R1

/-!
It suffices to bound the circle average for polynomials normalized at 1
and for real exponents in the interval [2, 4). The power step is the
classical one used in the introduction of Instanes, arXiv:2509.22035.
Within this branch of the existing reduction, polynomial powers preserve
even degree, conjugate-reciprocal symmetry, and the unit-circle root
condition simultaneously. The normalization uses a real scalar because
the symmetry implies that the value at 1 is real.
-/

namespace OMA.R_arxiv_2509_22035_R1_H1_R1

open OMA.S_arxiv_2509_22035
open Polynomial MeasureTheory

private theorem normalize_bound {d : ℕ} {q : ℝ} {P : Polynomial ℂ}
    (hq : 0 < q) (hdeg : P.natDegree = d)
    (hsym : ∀ z : ℂ, ‖z‖ = 1 → P.eval z = z ^ d * (starRingEnd ℂ) (P.eval z))
    (hroot : ∀ z : ℂ, P.eval z = 0 → ‖z‖ = 1)
    (h : ∀ Q : Polynomial ℂ, Q.natDegree = d → Q.eval 1 = 1 →
      (∀ z : ℂ, ‖z‖ = 1 → Q.eval z = z ^ d * (starRingEnd ℂ) (Q.eval z)) →
      (∀ z : ℂ, Q.eval z = 0 → ‖z‖ = 1) →
      1 ≤ ((d : ℝ) * q / 2 + 1) * lpPow Q q) :
    ‖P.eval 1‖ ^ q ≤ ((d : ℝ) * q / 2 + 1) * lpPow P q := by
  by_cases hz : P.eval 1 = 0
  · rw [hz, norm_zero, Real.zero_rpow hq.ne']
    apply mul_nonneg (by positivity)
    unfold lpPow
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by positivity) fun z _ => Real.rpow_nonneg (norm_nonneg _) q)
  let A := P.eval 1
  let Q := C A⁻¹ * P
  have hA : (starRingEnd ℂ) A = A := by
    simpa [A] using (hsym 1 (by simp)).symm
  have hQeval (z : ℂ) : Q.eval z = A⁻¹ * P.eval z := by simp [Q]
  have hQdeg : Q.natDegree = d := by
    dsimp [Q]
    rw [natDegree_C_mul (inv_ne_zero hz), hdeg]
  have hQ1 : Q.eval 1 = 1 := by
    rw [hQeval]
    exact inv_mul_cancel₀ hz
  have hQsym (z : ℂ) (hz' : ‖z‖ = 1) :
      Q.eval z = z ^ d * (starRingEnd ℂ) (Q.eval z) := by
    rw [hQeval, map_mul, map_inv₀, hA]
    conv_lhs => rw [hsym z hz']
    ring
  have hQroot (z : ℂ) (hz' : Q.eval z = 0) : ‖z‖ = 1 := by
    rw [hQeval, mul_eq_zero] at hz'
    exact hroot z (hz'.resolve_left (inv_ne_zero hz))
  have hLp : lpPow P q = ‖A‖ ^ q * lpPow Q q := by
    have hscale (z : ℂ) : P.eval z = A * Q.eval z := by
      rw [hQeval, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    unfold lpPow
    conv_lhs =>
      enter [2, 1, x]
      rw [hscale, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    rw [intervalIntegral.integral_const_mul]
    ring
  have hbound := h Q hQdeg hQ1 hQsym hQroot
  rw [hLp]
  calc
    ‖P.eval 1‖ ^ q ≤ ‖A‖ ^ q * (((d : ℝ) * q / 2 + 1) * lpPow Q q) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg (norm_nonneg A) q)
    _ = _ := by ring

/-- The lower exponent interval for polynomials normalized at 1. -/
def H1 : Prop := ∀ (d : ℕ) (q : ℝ), Even d → 2 ≤ q → q < 3 → ∀ P : Polynomial ℂ,
  P.natDegree = d → P.eval 1 = 1 →
  (∀ z : ℂ, ‖z‖ = 1 → P.eval z = z ^ d * (starRingEnd ℂ) (P.eval z)) →
  (∀ z : ℂ, P.eval z = 0 → ‖z‖ = 1) →
  1 ≤ ((d : ℝ) * q / 2 + 1) * lpPow P q

/-- The upper exponent interval for polynomials normalized at 1. -/
def H2 : Prop := ∀ (d : ℕ) (q : ℝ), Even d → 3 ≤ q → q < 4 → ∀ P : Polynomial ℂ,
  P.natDegree = d → P.eval 1 = 1 →
  (∀ z : ℂ, ‖z‖ = 1 → P.eval z = z ^ d * (starRingEnd ℂ) (P.eval z)) →
  (∀ z : ℂ, P.eval z = 0 → ‖z‖ = 1) →
  1 ≤ ((d : ℝ) * q / 2 + 1) * lpPow P q

theorem main : H1 → H2 → OMA.R_arxiv_2509_22035_R1.H1 := by
  intro hlo hhi d p hd hp P hdeg hsym hroot
  let m : ℕ := ⌊p / 2⌋₊
  have hm : 1 ≤ m := by
    simpa [m] using Nat.floor_mono (show (1 : ℝ) ≤ p / 2 by linarith)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  let q := p / (m : ℝ)
  have hq2 : 2 ≤ q := by
    apply (le_div_iff₀ hmpos).mpr
    have hf := Nat.floor_le (show 0 ≤ p / 2 by linarith)
    linarith
  have hq4 : q < 4 := by
    apply (div_lt_iff₀ hmpos).mpr
    have hf := Nat.lt_floor_add_one (p / 2)
    linarith
  have hmq : (m : ℝ) * q = p := by
    dsimp [q]
    field_simp
  have hpower (z : ℂ) : ‖(P ^ m).eval z‖ ^ q = ‖P.eval z‖ ^ p := by
    rw [Polynomial.eval_pow, norm_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _), hmq]
  have hQdeg : (P ^ m).natDegree = d * m := by
    rw [Polynomial.natDegree_pow, hdeg, mul_comm]
  have hQsym (z : ℂ) (hz : ‖z‖ = 1) :
      (P ^ m).eval z = z ^ (d * m) * (starRingEnd ℂ) ((P ^ m).eval z) := by
    rw [Polynomial.eval_pow, pow_mul, map_pow, ← mul_pow, ← hsym z hz]
  have hQroot (z : ℂ) (hz : (P ^ m).eval z = 0) : ‖z‖ = 1 := by
    rw [Polynomial.eval_pow] at hz
    exact hroot z (eq_zero_of_pow_eq_zero hz)
  have hL : lpPow (P ^ m) q = lpPow P p := by
    simp only [lpPow, hpower]
  have hqpos : 0 < q := by linarith
  have hbound := normalize_bound hqpos hQdeg hQsym hQroot
    (if hq3 : q < 3 then hlo (d * m) q (hd.mul_right _) hq2 hq3
      else hhi (d * m) q (hd.mul_right _) (le_of_not_gt hq3) hq4)
  have hconst : ((d * m : ℕ) : ℝ) * q / 2 + 1 = (d : ℝ) * p / 2 + 1 := by
    push_cast
    rw [mul_assoc, hmq]
  simpa only [hpower, hL, hconst] using hbound

end OMA.R_arxiv_2509_22035_R1_H1_R1

