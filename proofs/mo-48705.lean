import OMAStatements.S_mo_48705
import Mathlib

/-!
`X ^ 6 + 4 = (X ^ 2) ^ 3 - 3` is irreducible over `𝔽₇`. `X ^ 3 - 3` is irreducible, as 3 is not a
cube. Over the field got by adjoining a root `x` of it, `X ^ 2 - x` is irreducible: if `b ^ 2 = x`
then the norm of `b` squares to the norm of `x`, which is 3, not a square in `𝔽₇`.
-/

open Polynomial IntermediateField in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48705.main) := fun h => h 0 4 <| by
  have h7 : (4 : ZMod 7) = -3 ∧ ∀ b : ZMod 7, b ^ 3 ≠ 3 ∧ b ^ 2 ≠ -((-1) ^ 3 * 3) := by decide
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [show (X ^ 6 + C (0 : ZMod 7) * X + C 4 : (ZMod 7)[X]) = X ^ (2 * 3) - C 3 by
    rw [h7.1]; simp [sub_eq_add_neg]]
  refine X_pow_mul_sub_C_irreducible (X_pow_sub_C_irreducible_of_prime Nat.prime_three
    fun b => (h7.2 b).1) fun E _ _ x hx => X_pow_sub_C_irreducible_of_prime Nat.prime_two
      fun b hb => (h7.2 (Algebra.norm _ b)).2 ?_
  have hi : IsIntegral (ZMod 7) x :=
    minpoly.ne_zero_iff.1 (hx ▸ X_pow_sub_C_ne_zero (by norm_num) _)
  have := congrArg (Algebra.norm (ZMod 7)) hb
  rw [map_pow, ← adjoin.powerBasis_gen hi, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly] at this
  simpa [minpoly_gen, hx] using this
