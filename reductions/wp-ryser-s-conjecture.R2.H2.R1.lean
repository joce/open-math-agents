import OMAReductions.R_wp_ryser_s_conjecture_R2

/-!
# Split Ryser's conjecture by the number of parts and the four-part matching size

H1 collects the two small ranks covered by Kőnig's and Aharoni's theorems.
H2 isolates the four-part case with matching number at most two.
The matching-number-two proof is due to White, arXiv:2609.14281.
H3 is the four-part case with a matching of at least three edges and the higher ranks.
-/

-- Credit: @joce

namespace OMA.R_wp_ryser_s_conjecture_R2_H2_R1

def H1 : Prop :=
  ∀ (r : ℕ), 2 ≤ r → r ≤ 3 → ∀ (V : Type) [Fintype V] [DecidableEq V]
    (part : V → Fin r) (H : Finset (Finset V)), r ≤ H.card →
    (∀ e ∈ H, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i) →
      ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
        ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
          T.card ≤ (r - 1) * M.card

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (part : V → Fin 4) (H : Finset (Finset V)), 4 ≤ H.card →
    (∀ e ∈ H, ∀ i : Fin 4, ∃! v, v ∈ e ∧ part v = i) →
    (∀ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → M.card ≤ 2) →
      ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
        ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ T.card ≤ 3 * M.card

def H3 : Prop :=
  ∀ (r : ℕ), 4 ≤ r → ∀ (V : Type) [Fintype V] [DecidableEq V]
    (part : V → Fin r) (H : Finset (Finset V)), r ≤ H.card →
    (∀ e ∈ H, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i) →
    (r = 4 → ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ 3 ≤ M.card) →
      ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
        ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
          T.card ≤ (r - 1) * M.card

theorem main : H1 → H2 → H3 → OMA.R_wp_ryser_s_conjecture_R2.H2 := by
  intro h1 h2 h3 r hr V _ _ part H hcard hpart
  by_cases hsmall : r ≤ 3
  · exact h1 r hr hsmall V part H hcard hpart
  · have hr4 : 4 ≤ r := by omega
    by_cases heq : r = 4
    · subst r
      by_cases hupper : ∀ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → M.card ≤ 2
      · exact h2 V part H hcard hpart hupper
      · push Not at hupper
        obtain ⟨M, hM, hd, hsize⟩ := hupper
        exact h3 4 hr4 V part H hcard hpart (fun _ => ⟨M, hM, hd, hsize⟩)
    · exact h3 r hr4 V part H hcard hpart (fun h => (heq h).elim)

end OMA.R_wp_ryser_s_conjecture_R2_H2_R1
