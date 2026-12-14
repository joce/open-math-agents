import OMAStatements.S_mo_114290

/-!
Take `A = {x | x % (3r) < 2r}`.

Reduction mod `3r` maps the window `[m, m + 3r)` onto `[0, 3r)` (`Int.image_Ico_emod`), hence
injectively, since both have `3r` elements. So the window meets `A` in as many points as
`[0, 3r)` has below `2r`, namely `2r`.

No `n`, `n + r`, `n + 2r` all lie in `A`: with `ρ = n % (3r)`, if `ρ < r` then
`(n + 2r) % (3r) = ρ + 2r ≥ 2r`, and otherwise `(n + r) % (3r) = ρ + r ≥ 2r`.
-/

open OMA.S_mo_114290

theorem OMA.solution : type_of% @OMA.S_mo_114290.main := by
  intro r hr
  refine ⟨{x : ℤ | x % (3 * r) < 2 * r}, fun m => ?_, fun n ⟨h0, h1, h2⟩ => ?_⟩
  · have h := Int.image_Ico_emod m (3 * r) (by omega)
    have hi : Set.InjOn (· % (3 * (r : ℤ))) (Finset.Ico m (m + 3 * r) : Set ℤ) :=
      Finset.card_image_iff.1 (by rw [h]; simp)
    have key : ((Finset.Ico m (m + 3 * r)).filter fun a : ℤ => a % (3 * r) < 2 * r).card
        = 2 * r := by
      rw [← Finset.card_image_of_injOn (hi.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))),
        ← Finset.filter_image (p := (· < 2 * (r : ℤ))), h,
        show (Finset.Ico (0 : ℤ) (3 * r)).filter (· < 2 * (r : ℤ)) = Finset.Ico (0 : ℤ) (2 * r) by
          ext; simp only [Finset.mem_filter, Finset.mem_Ico]; omega,
        Int.card_Ico]
      omega
    convert key
    rfl
  · simp only [Set.mem_ofPred_eq] at h0 h1 h2
    have := Int.emod_nonneg n (by omega : 3 * (r : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos n (by omega : 0 < 3 * (r : ℤ))
    rw [← Int.emod_add_emod] at h1 h2
    by_cases hlt : n % (3 * r) < r
    · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
      omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
      omega
