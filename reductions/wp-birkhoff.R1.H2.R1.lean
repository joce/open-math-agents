import OMAReductions.R_wp_birkhoff_R1
import Mathlib

/-! A covering collar supplies a genuine convex caustic and accumulates at each boundary point. -/

namespace OMA.R_wp_birkhoff_R1_H2_R1

open Set Metric OMA.S_wp_birkhoff

private theorem frontier_in_closure_caustics
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hconv : Convex ℝ Ω) (hinter : (interior Ω).Nonempty)
    {δ : ℝ} (hδ : 0 < δ)
    (hcover : ∀ x ∈ interior Ω, infDist x (frontier Ω) < δ →
      ∃ D, IsCaustic Ω γ D ∧ x ∈ frontier D) :
    frontier Ω ⊆ closure {x | ∃ D, IsCaustic Ω γ D ∧ x ∈ frontier D} := by
  intro p hp
  have hclosure : p ∈ closure (interior Ω) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hinter]
    exact frontier_subset_closure hp
  refine Metric.mem_closure_iff.mpr (fun ε hε => ?_)
  obtain ⟨x, hx, hpx⟩ := Metric.mem_closure_iff.mp hclosure (min ε δ) (lt_min hε hδ)
  have hdist : infDist x (frontier Ω) ≤ dist p x := by
    rw [dist_comm]
    exact infDist_le_dist_of_mem hp
  have hxδ : infDist x (frontier Ω) < δ := hdist.trans_lt (hpx.trans_le (min_le_right _ _))
  exact ⟨x, hcover x hx hxδ, hpx.trans_le (min_le_left _ _)⟩

private theorem exists_caustic_of_cover
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hconv : Convex ℝ Ω) (hinter : (interior Ω).Nonempty)
    (hboundary : SmoothBoundary γ (frontier Ω))
    (hcover : ∃ δ > 0, ∀ x ∈ interior Ω, infDist x (frontier Ω) < δ →
      ∃ D, IsCaustic Ω γ D ∧ x ∈ frontier D) :
    ∃ D, IsCaustic Ω γ D := by
  obtain ⟨δ, hδ, hcover⟩ := hcover
  have hp : γ 0 ∈ frontier Ω := hboundary.2.2.2.2 ▸ mem_range_self 0
  have hclose := frontier_in_closure_caustics hconv hinter hδ hcover hp
  obtain ⟨x, hx, _⟩ := Metric.mem_closure_iff.mp hclose 1 zero_lt_one
  obtain ⟨D, hD, _⟩ := hx
  exact ⟨D, hD⟩

/-- Mather's obstruction for the exact geometric definition of a convex caustic. -/
def H1 : Prop :=
  ∀ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
    IsCompact Ω → StrictConvex ℝ Ω → (interior Ω).Nonempty →
    SmoothBoundary γ (frontier Ω) → (∃ D, IsCaustic Ω γ D) →
    ∀ t : ℝ, cross (deriv γ t) (deriv (deriv γ) t) ≠ 0

/-- The remaining collar rigidity problem for tables of nonzero signed curvature. -/
def H2 : Prop :=
  ∀ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
    IsCompact Ω → StrictConvex ℝ Ω → (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Ω →
    ‖γ 0‖ = 1 → SmoothBoundary γ (frontier Ω) →
    (∀ t : ℝ, cross (deriv γ t) (deriv (deriv γ) t) ≠ 0) →
    (∃ δ > 0, ∀ x ∈ interior Ω, infDist x (frontier Ω) < δ →
      ∃ D, IsCaustic Ω γ D ∧ x ∈ frontier D) →
    ∃ A : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      Ω = A '' closedBall 0 1

theorem main : H1 → H2 → OMA.R_wp_birkhoff_R1.H2 := by
  intro hMather hRigidity Ω γ hcomp hstrict h0 hnorm hboundary hcover
  have hinter : (interior Ω).Nonempty := ⟨0, h0⟩
  have hcaustic := exists_caustic_of_cover hstrict.convex hinter hboundary hcover
  have hcurvature := hMather Ω γ hcomp hstrict hinter hboundary hcaustic
  exact hRigidity Ω γ hcomp hstrict h0 hnorm hboundary hcurvature hcover

end OMA.R_wp_birkhoff_R1_H2_R1
