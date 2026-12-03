import OMAReductions.R_Erdos573_erdos_573_R1
import Mathlib

/-! A split by the number of labelled five-cycles in a triangle- and quadrilateral-free graph. -/

open Filter SimpleGraph
open scoped Topology

namespace OMA.R_Erdos573_erdos_573_R1_H2_R2

/-- The upper bound when the graph has relatively few labelled five-cycles. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (cycleGraph 3).Free G → (cycleGraph 4).Free G →
    (G.labelledCopyCount (cycleGraph 5) : ℝ) < 4*ε*(Real.sqrt ((n : ℝ)/2))^5 →
    (G.edgeFinset.card : ℝ) ≤ (1+ε)*((n : ℝ)/2)^(3/2 : ℝ)

/-- The remaining upper bound for graphs with many labelled five-cycles. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (cycleGraph 3).Free G → (cycleGraph 4).Free G →
    4*ε*(Real.sqrt ((n : ℝ)/2))^5 ≤ (G.labelledCopyCount (cycleGraph 5) : ℝ) →
    (G.edgeFinset.card : ℝ) ≤ (1+ε)*((n : ℝ)/2)^(3/2 : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos573_erdos_573_R1.H2 := by
  classical
  intro hs hd ε hε
  filter_upwards [hs ε hε, hd ε hε] with n hsn hdn
  unfold Erdos573.cycleExtremalNumber
  let S : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun G => ∀ k ∈ ({3,4} : Set ℕ), (cycleGraph k).Free G
  change ((S.sup (fun G => G.edgeFinset.card) : ℕ) : ℝ) ≤ (1+ε)*((n : ℝ)/2)^(3/2 : ℝ)
  by_cases hS : S.Nonempty
  · obtain ⟨G, hG, he⟩ := Finset.exists_mem_eq_sup S hS (fun G => G.edgeFinset.card)
    rw [he]
    have hfree := (Finset.mem_filter.mp hG).2
    have h3 := hfree 3 (by simp)
    have h4 := hfree 4 (by simp)
    rcases lt_or_ge (G.labelledCopyCount (cycleGraph 5) : ℝ) (4*ε*(Real.sqrt ((n : ℝ)/2))^5)
      with hsmall | hlarge
    · exact hsn G h3 h4 hsmall
    · exact hdn G h3 h4 hlarge
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero]
    positivity

end OMA.R_Erdos573_erdos_573_R1_H2_R2