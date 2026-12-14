import OMAStatements.S_mo_363373
import Mathlib

/-!
An element `g` of order 5 would give a rational matrix `A` with `A ^ 5 = 1`. The cyclotomic
polynomial `Φ₅` is irreducible of degree 4, so it is coprime to the characteristic polynomial of
`A`, of degree 3. By Cayley-Hamilton `Φ₅(A)` is then invertible, and `Φ₅(A) (A - 1) = A ^ 5 - 1 = 0`
forces `A = 1`, against injectivity.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_363373.main := by
  rintro ⟨f, hf⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let g : alternatingGroup (Fin 5) := ⟨finRotate 5, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩
  let A : Matrix (Fin 3) (Fin 3) ℚ := (Int.castRingHom ℚ).mapMatrix (f g).1
  have h5 : A ^ 5 = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, show g ^ 5 = 1 by decide]
    simp
  obtain ⟨a, b, h⟩ := (cyclotomic.irreducible_rat (n := 5) (by norm_num)).coprime_iff_not_dvd.2
    fun h => absurd (natDegree_le_of_dvd h A.charpoly_monic.ne_zero)
      (by rw [natDegree_cyclotomic, A.charpoly_natDegree_eq_dim]; decide)
  have h1 := congrArg (aeval A) h
  have h2 := congrArg (aeval A a * aeval A ·) (cyclotomic_prime_mul_X_sub_one ℚ 5)
  simp only [map_add, map_mul, map_sub, map_pow, map_one, aeval_X, A.aeval_self_charpoly,
    mul_zero, add_zero, h5, sub_self] at h1 h2
  rw [← mul_assoc, h1, one_mul, sub_eq_zero] at h2
  exact absurd (hf (Units.ext (Matrix.map_injective Int.cast_injective
    (h2.trans (map_one (Int.castRingHom ℚ).mapMatrix).symm)) |>.trans (map_one f).symm))
    (by decide)
