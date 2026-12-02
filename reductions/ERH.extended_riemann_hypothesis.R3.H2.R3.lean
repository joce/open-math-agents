import OMAReductions.R_ERH_extended_riemann_hypothesis_R3
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
The radius-one-half Jensen windows follow from zero-freeness on the union
of the open sampling disks. It suffices to check fields Galois over the
rationals if zeros persist in a relative Galois extension, the consequence
of the Aramata–Brauer theorem used here.
-/

open Complex Metric NumberField NumberField.InfinitePlace Set IntermediateField

-- Credit: @joce

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R3

/-- The Taylor series of the completed germ at two is entire. The
analytic continuation needed for this is also supplied by the proof of
the germ-extension step in the Taylor-grid reduction. -/
def H1 : Prop :=
  let T (K : Type) [Field K] [NumberField K] (z : ℂ) : ℂ :=
      let G : ℂ → ℂ := fun s => s * (s - 1) *
        (Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
          Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s
      ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 2 * (z - 2) ^ n
  ∀ (K : Type) [Field K] [NumberField K], Differentiable ℂ (T K)

/-- The completed value in a relative Galois extension is a multiple of
the completed value in the base field, on the open sampling strip. -/
def H2 : Prop :=
  let T (K : Type) [Field K] [NumberField K] (z : ℂ) : ℂ :=
      let G : ℂ → ℂ := fun s => s * (s - 1) *
        (Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
          Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s
      ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 2 * (z - 2) ^ n
  ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] [IsGalois ℚ L], ∀ z, ((1 / 2 : ℝ) < z.re ∧ z.re < 3 / 2) →
      ∃ Q : ℂ, T L z = T K z * Q

/-- The zero exclusion is required only for fields Galois over ℚ. -/
def H3 : Prop :=
  let T (K : Type) [Field K] [NumberField K] (z : ℂ) : ℂ :=
      let G : ℂ → ℂ := fun s => s * (s - 1) *
        (Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
          Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s
      ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 2 * (z - 2) ^ n
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
    ∀ z, ((1 / 2 : ℝ) < z.re ∧ z.re < 3 / 2) → T L z ≠ 0

theorem zero_free_from_galois
    (T : (K : Type) → [Field K] → [NumberField K] → ℂ → ℂ)
    (factor : ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
      [Algebra K L] [IsGalois K L] [IsGalois ℚ L], ∀ z, ((1 / 2 : ℝ) < z.re ∧ z.re < 3 / 2) →
        ∃ Q : ℂ, T L z = T K z * Q)
    (galois_zero_free : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      ∀ z, ((1 / 2 : ℝ) < z.re ∧ z.re < 3 / 2) → T L z ≠ 0)
    (K : Type) [Field K] [NumberField K] :
    ∀ z, ((1 / 2 : ℝ) < z.re ∧ z.re < 3 / 2) → T K z ≠ 0 := by
  let A := AlgebraicClosure ℚ
  let _ : Algebra ℚ A := AlgebraicClosure.instAlgebra ℚ
  let _ : IsGalois ℚ A := IsAlgClosure.isGalois ℚ (AlgebraicClosure ℚ)
  let e : K →ₐ[ℚ] A := IsAlgClosed.lift (R := ℚ)
  let _ : Algebra K A := e.toRingHom.toAlgebra
  let _ : IsScalarTower ℚ K A := IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
  let L := normalClosure ℚ K A
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  let _ : IsGalois ℚ L := IsGalois.normalClosure ℚ K A
  let _ : Algebra K L := inferInstanceAs (Algebra K (normalClosure ℚ K A))
  let _ : IsScalarTower ℚ K L := inferInstanceAs (IsScalarTower ℚ K (normalClosure ℚ K A))
  let _ : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  intro z hz hzero
  obtain ⟨Q, hQ⟩ := factor K L z hz
  exact galois_zero_free L z hz (by rw [hQ, hzero, zero_mul])

/-- A zero on the sampling circle itself has Jensen weight zero. -/
theorem mean_eq_of_open_ball {F : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hF : Differentiable ℂ F) (hR : 0 < R)
    (hn : ∀ z ∈ ball c R, F z ≠ 0) :
    Real.circleAverage (fun z => Real.log ‖F z‖) c R = Real.log ‖F c‖ := by
  have hA : AnalyticOnNhd ℂ F (closedBall c |R|) :=
    (hF.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have hc := hn c (mem_ball_self hR)
  rw [hA.circleAverage_log_norm hR.ne' hc]
  suffices ∀ u : ℂ, MeromorphicOn.divisor F (closedBall c |R|) u *
      Real.log (R * ‖c - u‖⁻¹) = 0 by simp [this]
  intro u
  by_cases hu : u ∈ closedBall c |R|
  · by_cases hui : u ∈ ball c R
    · rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA hu, (hA u hu).analyticOrderAt_eq_zero.mpr (hn u hui)]
      simp
    · have hdist : dist u c = R := by
        rw [mem_closedBall, abs_of_pos hR] at hu
        rw [mem_ball, not_lt] at hui
        exact le_antisymm hu hui
      have hnorm : ‖c - u‖ = R := by rw [← dist_eq_norm, dist_comm, hdist]
      simp [hnorm, hR.ne']
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
    simp

theorem disk_in_strip (t : ℝ) {z : ℂ} (hz : z ∈ ball (1 + I * t) (1 / 2)) :
    ((1 / 2 : ℝ) < z.re ∧ z.re < 3 / 2) := by
  rw [mem_ball, dist_eq_norm] at hz
  have h : |z.re - 1| ≤ ‖z - (1 + I * (t : ℂ))‖ := by
    simpa using Complex.abs_re_le_norm (z - (1 + I * (t : ℂ)))
  obtain ⟨hl, hu⟩ := abs_lt.mp (h.trans_lt hz)
  constructor <;> linarith

theorem main : H1 → H2 → H3 → OMA.R_ERH_extended_riemann_hypothesis_R3.H2 := by
  intro entire factor galois_zero_free K _ _
  dsimp only
  intro a b hab ε hε
  let T (K : Type) [Field K] [NumberField K] (z : ℂ) : ℂ :=
      let G : ℂ → ℂ := fun s => s * (s - 1) *
        (Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
          Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s
      ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 2 * (z - 2) ^ n
  obtain ⟨q, haq, hqb⟩ := exists_between hab
  refine ⟨q, haq, hqb, ?_⟩
  change Real.circleAverage (fun z => Real.log ‖T K z‖)
      (1 + I * (q : ℝ)) (1 / 2) <
    Real.log ‖T K (1 + I * (q : ℝ))‖ + ε
  rw [mean_eq_of_open_ball (entire K) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun z hz => zero_free_from_galois T factor galois_zero_free K z (disk_in_strip (q : ℝ) hz))]
  linarith

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R3
