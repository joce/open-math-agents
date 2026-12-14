import OMAStatements.S_mo_508813
import Mathlib

/-!
The degree of `ℚ(μ_m)` is `φ(m)`, and `φ(ℓ ^ (k + 1)) = ℓ ^ k * (ℓ - 1)`. This number is at least
`ℓ - 1` and `ℓ ^ (k + 1)` is at least `ℓ`, so for `ℓ > 4` neither side of the equivalence holds;
for `ℓ = 2, 3` it is linear arithmetic in `ℓ ^ k`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_508813.main := by
  have A : ∀ ℓ n : ℕ, ℓ.Prime → 1 ≤ n →
      (Module.finrank ℚ (CyclotomicField (ℓ ^ n) ℚ) = 2 ↔ (ℓ ^ n = 3 ∨ ℓ ^ n = 4)) := by
    intro ℓ n hp hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hk := pow_pos hp.pos k
    have h1 := pow_pos hp.pos (k + 1)
    have : NeZero (ℓ ^ (k + 1)) := ⟨h1.ne'⟩
    have : IsCyclotomicExtension {ℓ ^ (k + 1)} ℚ (CyclotomicField (ℓ ^ (k + 1)) ℚ) :=
      CyclotomicField.isCyclotomicExtension _ ℚ
    rw [IsCyclotomicExtension.finrank (CyclotomicField (ℓ ^ (k + 1)) ℚ)
      (Polynomial.cyclotomic.irreducible_rat h1), Nat.totient_prime_pow_succ hp, pow_succ]
    have := hp.two_le
    have := Nat.le_mul_of_pos_left ℓ hk
    have := Nat.le_mul_of_pos_left (ℓ - 1) hk
    rcases Nat.lt_or_ge 4 ℓ with h | h
    · omega
    · interval_cases ℓ <;> first | omega | exact absurd hp (by norm_num)
  refine ⟨A, fun ℓ hp => ⟨fun ⟨n, hn, h⟩ => ?_, ?_⟩⟩
  · have := Nat.le_self_pow (Nat.ne_of_gt hn) ℓ
    have := hp.two_le
    have : ℓ ≤ 4 := by have := (A ℓ n hp hn).1 h; omega
    interval_cases ℓ <;> first | omega | exact absurd hp (by norm_num)
  · rintro (rfl | rfl)
    · exact ⟨2, by norm_num, (A 2 2 hp (by norm_num)).2 (by norm_num)⟩
    · exact ⟨1, le_rfl, (A 3 1 hp le_rfl).2 (by norm_num)⟩
