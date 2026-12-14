import OMAStatements.S_mo_242487
import Mathlib

/-!
Let `S = {i | ∃ w, R i w = true}`. If `S` is finite, list its elements. Otherwise Mathlib's
`Nat.orderEmbeddingOfSet S` enumerates `S` in increasing order: it is injective with range `S`.
The statement asks nothing of `D` beyond `f m = i ↔ ∃ t, D m i t = true`, so
`D m i t := decide (f m = i)` will do.
-/

theorem OMA.solution : type_of% @OMA.S_mo_242487.main := by
  intro R
  classical
  let S : Set ℕ := {i | ∃ w, R i w = true}
  by_cases h : S.Finite
  · exact Or.inl ⟨h.toFinset.toList, h.toFinset.nodup_toList, fun i => by simp [S]⟩
  · have := Set.infinite_coe_iff.2 h
    exact Or.inr ⟨Nat.orderEmbeddingOfSet S, (Nat.orderEmbeddingOfSet S).injective,
      fun i => (Set.ext_iff.1 (Nat.orderEmbeddingOfSet_range S) i).symm,
      fun m i _ => decide (Nat.orderEmbeddingOfSet S m = i),
      fun _ _ => ⟨fun e => ⟨0, decide_eq_true e⟩, fun ⟨_, e⟩ => of_decide_eq_true e⟩⟩
