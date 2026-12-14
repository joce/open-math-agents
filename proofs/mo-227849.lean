import OMAStatements.S_mo_227849
import Mathlib

/-!
Mathlib already has this: `Order.embedding_from_countable_to_dense` embeds any countable linear
order in any nontrivial dense linear order (one half of Cantor's back-and-forth argument).
Take the dense order to be `ℚ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_227849.main :=
  fun α _ _ => Order.embedding_from_countable_to_dense α ℚ
