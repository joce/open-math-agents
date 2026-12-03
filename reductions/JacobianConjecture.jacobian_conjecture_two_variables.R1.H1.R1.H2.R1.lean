import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1
import Mathlib

/-! The plane Jacobian conjecture over characteristic-zero fields reduces to the complex case
and the embedding of finitely generated coefficient fields. -/

open MvPolynomial

namespace OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {σ τ : Type*}

@[simp] private theorem unmap_monomial (r : L →ₗ[K] K) (u : σ →₀ ℕ) (c : L) :
    AddMonoidAlgebra.map r.toAddMonoidHom (monomial u c) = monomial u (r c) := by
  classical
  apply MvPolynomial.ext
  intro i
  rw [coeff_addMonoidAlgebraMap, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

@[simp] private theorem unmap_C (r : L →ₗ[K] K) (c : L) :
    AddMonoidAlgebra.map r.toAddMonoidHom (C c : MvPolynomial σ L) = C (r c) := by
  simpa only [monomial_zero'] using unmap_monomial r (0 : σ →₀ ℕ) c

@[simp] private theorem unmap_add (r : L →ₗ[K] K) (p q : MvPolynomial σ L) :
    AddMonoidAlgebra.map r.toAddMonoidHom (p+q) = AddMonoidAlgebra.map r.toAddMonoidHom p + AddMonoidAlgebra.map r.toAddMonoidHom q := by
  apply MvPolynomial.ext
  intro i
  simp

private theorem unmap_mul_map (r : L →ₗ[K] K) (p : MvPolynomial σ L) (q : MvPolynomial σ K) :
    AddMonoidAlgebra.map r.toAddMonoidHom (p * map (algebraMap K L) q) = AddMonoidAlgebra.map r.toAddMonoidHom p * q := by
  induction q using MvPolynomial.induction_on' with
  | monomial u a =>
    induction p using MvPolynomial.induction_on' with
    | monomial v b =>
      simp only [map_monomial, monomial_mul, unmap_monomial]
      have h : r (algebraMap K L a * b) = a * r b := by
        simpa [Algebra.smul_def] using r.map_smul a b
      rw [mul_comm b, h, mul_comm a]
    | add p q ihp ihq => simp only [add_mul, unmap_add, ihp, ihq]
  | add q s ihq ihs => simp [mul_add, ihq, ihs]

private theorem unmap_bind (r : L →ₗ[K] K) (F : RegularFunction K σ τ) (p : MvPolynomial τ L) :
    AddMonoidAlgebra.map r.toAddMonoidHom (bind₁ (fun i => map (algebraMap K L) (F i)) p) = bind₁ F (AddMonoidAlgebra.map r.toAddMonoidHom p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [bind₁_C_right, unmap_C]
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih =>
    have hX : AddMonoidAlgebra.map r.toAddMonoidHom (p * X i) = AddMonoidAlgebra.map r.toAddMonoidHom p * X i := by
      simpa only [map_X] using unmap_mul_map r p (X i)
    simp only [map_mul, bind₁_X_right, unmap_mul_map, ih, hX]

private theorem exists_linear_retraction : ∃ r : L →ₗ[K] K, ∀ k, r (algebraMap K L k) = k := by
  obtain ⟨r, hr⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  exact ⟨r, fun k => DFunLike.congr_fun hr k⟩

private theorem extend_injective : Function.Injective (fun F : RegularFunction K σ τ => map (algebraMap K L) ∘ F) := by
  intro F G h
  funext i
  exact map_injective (algebraMap K L) (algebraMap K L).injective (congrFun h i)

@[simp] private theorem extend_id :
    (map (algebraMap K L) ∘ RegularFunction.id K σ) = RegularFunction.id L σ := by
  funext i
  exact map_X (algebraMap K L) i

private theorem extend_comp (F G : RegularFunction K σ σ) :
    (map (algebraMap K L) ∘ (F.comp G)) = RegularFunction.comp (map (algebraMap K L) ∘ F) (map (algebraMap K L) ∘ G) := by
  funext i
  exact map_bind₁ (algebraMap K L) F (G i)

private theorem comp_assoc {k : Type*} [CommRing k] (F G H : RegularFunction k σ σ) :
    (F.comp G).comp H = F.comp (G.comp H) := by
  funext i
  exact (bind₁_bind₁ G F (H i)).symm

@[simp] private theorem comp_id {k : Type*} [CommRing k] (F : RegularFunction k σ σ) :
    F.comp (RegularFunction.id k σ) = F := by
  funext i
  exact bind₁_X_right F i

@[simp] private theorem id_comp {k : Type*} [CommRing k] (F : RegularFunction k σ σ) :
    (RegularFunction.id k σ).comp F = F := by
  funext i
  simp [RegularFunction.comp, RegularFunction.id, bind₁_X_left]

private theorem inverse_descends (F : RegularFunction K σ σ) (G : RegularFunction L σ σ)
    (hFG : RegularFunction.comp (map (algebraMap K L) ∘ F) G = RegularFunction.id L σ)
    (hGF : G.comp ((map (algebraMap K L) ∘ F)) = RegularFunction.id L σ) :
    ∃ H : RegularFunction K σ σ, H.comp F = RegularFunction.id K σ ∧ F.comp H = RegularFunction.id K σ := by
  obtain ⟨r, hr⟩ := exists_linear_retraction (K := K) (L := L)
  let H : RegularFunction K σ σ := fun i => AddMonoidAlgebra.map r.toAddMonoidHom (G i)
  have hFHi (i : σ) : (F.comp H) i = RegularFunction.id K σ i := by
    have h := congrArg (AddMonoidAlgebra.map r.toAddMonoidHom) (congrFun hFG i)
    change AddMonoidAlgebra.map r.toAddMonoidHom (bind₁ (fun j => map (algebraMap K L) (F j)) (G i)) = AddMonoidAlgebra.map r.toAddMonoidHom (X i) at h
    rw [unmap_bind] at h
    change bind₁ F (AddMonoidAlgebra.map r.toAddMonoidHom (G i)) = X i
    rw [h]
    change AddMonoidAlgebra.map r.toAddMonoidHom (monomial (Finsupp.single i 1) (1:L)) = monomial (Finsupp.single i 1) (1:K)
    rw [unmap_monomial, show r (1:L) = 1 by simpa using hr 1]
  have hFH : F.comp H = RegularFunction.id K σ := funext hFHi
  have hEq : (map (algebraMap K L) ∘ H) = G := by
    have he : RegularFunction.comp (map (algebraMap K L) ∘ F) (map (algebraMap K L) ∘ H) = RegularFunction.id L σ := by
      rw [← extend_comp, hFH, extend_id]
    calc
      (map (algebraMap K L) ∘ H) = (G.comp ((map (algebraMap K L) ∘ F))).comp ((map (algebraMap K L) ∘ H)) := by rw [hGF, id_comp]
      _ = G.comp (RegularFunction.comp (map (algebraMap K L) ∘ F) (map (algebraMap K L) ∘ H)) := comp_assoc _ _ _
      _ = G := by rw [he, comp_id]
  refine ⟨H, extend_injective (L := L) ?_, hFH⟩
  change (map (algebraMap K L) ∘ (H.comp F)) = (map (algebraMap K L) ∘ RegularFunction.id K σ)
  rw [extend_comp, hEq, hGF, extend_id]

private theorem extend_constantCoeff_zero (F : RegularFunction K σ τ)
    (hF : ∀ i, constantCoeff (F i) = 0) : ∀ i, constantCoeff ((map (algebraMap K L) ∘ F) i) = 0 := by
  intro i
  change constantCoeff (map (algebraMap K L) (F i)) = 0
  rw [constantCoeff_map, hF i, map_zero]

private theorem extend_Jacobian_det [Fintype σ] [DecidableEq σ]
    (F : RegularFunction K σ σ) :
    (RegularFunction.Jacobian (map (algebraMap K L) ∘ F)).det = map (algebraMap K L) F.Jacobian.det := by
  have he : (RegularFunction.Jacobian (map (algebraMap K L) ∘ F)) = F.Jacobian.map (map (algebraMap K L)) := by
    ext i j
    simp [RegularFunction.Jacobian, pderiv_map]
  rw [he]
  change ((map (algebraMap K L)).mapMatrix F.Jacobian).det = map (algebraMap K L) F.Jacobian.det
  rw [← RingHom.map_det]

private theorem extend_Jacobian_det_one [Fintype σ] [DecidableEq σ]
    (F : RegularFunction K σ σ) (hF : F.Jacobian.det = 1) :
    (RegularFunction.Jacobian (map (algebraMap K L) ∘ F)).det = 1 := by
  rw [extend_Jacobian_det, hF, map_one]

/-- Invertibility of normalized plane maps over the complex numbers. -/
def H1 : Prop :=
  ∀ F : RegularFunction ℂ (Fin 2) (Fin 2),
    (∀ i, constantCoeff (F i) = 0) → F.Jacobian.det = 1 →
    ∃ G : RegularFunction ℂ (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id ℂ (Fin 2) ∧ F.comp G = RegularFunction.id ℂ (Fin 2)

/-- A field of characteristic zero generated over the rationals by finitely many elements
embeds in the complex numbers. -/
def H2 : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] (s : Finset k),
    Nonempty ((IntermediateField.adjoin ℚ (s : Set k)) →+* ℂ)

theorem main : H1 → H2 → OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1.H2 := by
  classical
  intro hC hE k _ _ F h0 hj
  let s : Finset k := Finset.univ.biUnion fun i : Fin 2 => (F i).coeffs
  let E := IntermediateField.adjoin ℚ (s : Set k)
  have hs (i : Fin 2) : F i ∈ Set.range (map (algebraMap E k)) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    have hc' : c ∈ (s : Set k) := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩
    exact ⟨⟨c, IntermediateField.subset_adjoin ℚ _ hc'⟩, rfl⟩
  choose Fe hFe using hs
  have he : (map (algebraMap E k) ∘ Fe) = F := funext hFe
  have h0e (i : Fin 2) : constantCoeff (Fe i) = 0 := by
    apply (algebraMap E k).injective
    rw [← constantCoeff_map, hFe i, h0 i, map_zero]
  have hje : (RegularFunction.Jacobian Fe).det = 1 := by
    apply map_injective (algebraMap E k) (algebraMap E k).injective
    rw [← extend_Jacobian_det, he, hj, map_one]
  obtain ⟨e⟩ := hE s
  letI : Algebra E ℂ := e.toAlgebra
  obtain ⟨Gc, hGcF, hFGc⟩ := hC ((map (algebraMap E ℂ) ∘ Fe))
    (extend_constantCoeff_zero (L := ℂ) Fe h0e) (extend_Jacobian_det_one (L := ℂ) Fe hje)
  obtain ⟨G, hGF, hFG⟩ := inverse_descends Fe Gc hFGc hGcF
  refine ⟨(map (algebraMap E k) ∘ G), ?_, ?_⟩
  · rw [← he, ← extend_comp, hGF, extend_id]
  · rw [← he, ← extend_comp, hFG, extend_id]

end OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1
