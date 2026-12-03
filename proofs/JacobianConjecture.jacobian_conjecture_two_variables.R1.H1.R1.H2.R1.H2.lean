import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1
import Mathlib

/-! A finitely generated coefficient field in characteristic zero embeds in the complex numbers. -/

open scoped Cardinal
open Cardinal

private theorem complex_embedding_of_countable {E : Type} [Field E] [CharZero E] [Countable E] :
    Nonempty (E →+* ℂ) := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hC : ℵ₀ < #ℂ := mk_complex.symm ▸ aleph0_lt_continuum
  have htCard : #ℂ = #t :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
      (mk_le_aleph0 (α := ℚ)) hC
  have hst : #s ≤ #t := by
    rw [← htCard]
    exact (mk_le_aleph0_iff.mpr (inferInstance : Countable s)).trans hC.le
  obtain ⟨e⟩ := (le_def s t).mp hst
  let R := Algebra.adjoin ℚ (Set.range (fun x : s => (x : E)))
  let z : s → ℂ := fun x => (e x : ℂ)
  have hz : AlgebraicIndependent ℚ z := ht.1.comp e e.injective
  let f : R →ₐ[ℚ] ℂ := (MvPolynomial.aeval z).comp hs.1.aevalEquiv.symm.toAlgHom
  have hz' : Function.Injective (MvPolynomial.aeval z) := hz
  have hf : Function.Injective f := hz'.comp hs.1.aevalEquiv.symm.injective
  letI : Algebra R ℂ := f.toRingHom.toAlgebra
  letI : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective R ℂ).mpr hf
  letI : Algebra.IsAlgebraic R E := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : E →ₐ[R] ℂ).toRingHom⟩

theorem OMA.solution : OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1.H2 := by
  intro K _ _ s
  have h : #(IntermediateField.adjoin ℚ (s : Set K)) ≤ ℵ₀ := by
    refine (IntermediateField.cardinalMk_adjoin_le ℚ (s : Set K)).trans ?_
    exact sup_le (sup_le (mk_le_aleph0 (α := ℚ)) (lt_aleph0_of_finite _).le) le_rfl
  letI : Countable (IntermediateField.adjoin ℚ (s : Set K)) := mk_le_aleph0_iff.mp h
  exact complex_embedding_of_countable

