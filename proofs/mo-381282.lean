import OMAStatements.S_mo_381282
import Mathlib

/-!
Take the logarithmic derivative of the reflection formula `Γ(z) Γ(1 - z) = π / sin (π z)` at
`z = x / π`: the left side gives `ψ(z) - ψ(1 - z)`, the right side `-π cot (π z)`.
-/

open Complex in
open scoped Real in
theorem OMA.solution : type_of% @OMA.S_mo_381282.main := by
  intro x hx
  have hpi : (π : ℂ) ≠ 0 := mod_cast Real.pi_ne_zero
  have hz : (π : ℂ) * (x / π) = x := by field_simp
  have hs : sin (π * (x / π)) ≠ 0 := by rwa [hz]
  have h0 := mul_ne_zero_iff.1 (Gamma_mul_Gamma_one_sub (x / π) ▸ div_ne_zero hpi hs)
  have hd : ∀ s, Gamma s ≠ 0 → DifferentiableAt ℂ Gamma s := fun s h =>
    differentiableAt_Gamma s fun m e => h (e ▸ Gamma_neg_nat_eq_zero m)
  have key := logDeriv_mul (f := Gamma) (g := fun w => Gamma (1 - w)) _ h0.1 h0.2 (hd _ h0.1)
    ((hd _ h0.2).comp _ (by fun_prop))
  simp_rw [Gamma_mul_Gamma_one_sub] at key
  rw [logDeriv_div (f := fun _ => (π : ℂ)) (g := fun w => sin (π * w)) _ hpi hs (by fun_prop)
    (by fun_prop), logDeriv_const] at key
  simp only [logDeriv_apply, deriv_comp_const_sub, deriv_comp_mul_left, Complex.deriv_sin,
    Pi.zero_apply, smul_eq_mul, hz] at key
  rw [digamma_def, logDeriv_apply, logDeriv_apply, cot_eq_cos_div_sin]
  linear_combination (1 / π) * key + (cos x / sin x) * mul_inv_cancel₀ hpi
