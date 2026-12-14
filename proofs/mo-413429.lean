import OMAStatements.S_mo_413429
import Mathlib

open Subgroup in
theorem OMA.solution : type_of% @OMA.S_mo_413429.main := by
  intro G _ _ hp
  by_contra hne
  classical
  cases nonempty_fintype G
  have hN : Fintype.card G = Nat.card G := Nat.card_eq_fintype_card.symm
  have hZ := (center G).card_mul_index
  have h4 : 4 ≤ (center G).index := by
    by_contra hlt
    have hc : Nat.card (G ⧸ center G) = (center G).index := rfl
    have : IsCyclic (G ⧸ center G) := by
      have h0 : (center G).index ≠ 0 := index_ne_zero_of_finite
      interval_cases h : (center G).index
      · exact absurd rfl h0
      · have := (Nat.card_eq_one_iff_unique.mp hc).1
        exact isCyclic_of_subsingleton
      · have := Fact.mk Nat.prime_two
        exact isCyclic_of_prime_card hc
      · have := Fact.mk Nat.prime_three
        exact isCyclic_of_prime_card hc
    exact hne (commutative_of_cyclic_center_quotient (QuotientGroup.mk' _)
      (QuotientGroup.ker_mk' _).le)
  have hb : ∀ a : G, 2 * Nat.card {b // Commute a b} ≤
      Nat.card G + if a ∈ center G then Nat.card G else 0 := by
    intro a
    have e : Nat.card {b // Commute a b} = Nat.card (centralizer {a}) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun b => by
        rw [mem_centralizer_singleton_iff, commute_iff_eq, eq_comm])
    have hm := (centralizer {a}).card_mul_index
    have h0 : (centralizer {a}).index ≠ 0 := index_ne_zero_of_finite
    rw [e, ← hm]
    split_ifs with ha
    · have := Nat.mul_le_mul_left (Nat.card (centralizer {a})) (Nat.pos_of_ne_zero h0)
      linarith
    · have h1 : (centralizer {a}).index ≠ 1 := fun h => ha (by
        rw [index_eq_one] at h
        rw [mem_center_iff]
        intro g
        have : g ∈ centralizer {a} := h ▸ mem_top g
        rw [mem_centralizer_singleton_iff] at this
        exact this)
      have := Nat.mul_le_mul_left (Nat.card (centralizer {a})) (show 2 ≤ (centralizer {a}).index by omega)
      linarith
  have hs : Nat.card {p : G × G // Commute p.1 p.2} = ∑ a : G, Nat.card {b // Commute a b} := by
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun a b : G => Commute a b),
      Nat.card_sigma]
  have hz : (∑ a : G, if a ∈ center G then Nat.card G else 0) =
      Nat.card (center G) * Nat.card G := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      Nat.card_eq_fintype_card (α := center G), Fintype.card_subtype]
  have h2 : 2 * Nat.card {p : G × G // Commute p.1 p.2} ≤
      Nat.card G * Nat.card G + Nat.card (center G) * Nat.card G := by
    rw [hs, Finset.mul_sum, ← hz]
    calc _ ≤ ∑ a : G, (Nat.card G + if a ∈ center G then Nat.card G else 0) :=
          Finset.sum_le_sum fun a _ => hb a
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, hN]
  have hpos := Nat.card_pos (α := G)
  rw [commProb_def, lt_div_iff₀ (by positivity)] at hp
  have h8 : 8 * Nat.card {p : G × G // Commute p.1 p.2} ≤ 5 * Nat.card G ^ 2 := by nlinarith
  have : (8 : ℚ) * Nat.card {p : G × G // Commute p.1 p.2} ≤ 5 * (Nat.card G : ℚ) ^ 2 := by
    exact_mod_cast h8
  linarith
