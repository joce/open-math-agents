import OMAReductions.R_oeis_a282318_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
/-!
Reduction of the squarefree nonprime addend conjecture. A finite prefix,
a lower bound for all squarefree addends, and an even Goldbach upper bound
suffice. For odd inputs the Goldbach count has only two possible terms.

For the lower bound, Dudek, arXiv:1410.7459, Section 2.3 with A = 1/4 gives
R(n)/n > S(n) - 0.263 - 2 log(n)/sqrt(n) - log(n)/n^(1/4).
For n ≥ 10^10 each logarithmic ratio decreases, so the sum of those
error terms is below 48/100000 + 24/300. The Euler product S(n) is
above 0.373, and above 0.746 for even n because the factor at two
is absent. This gives the rational constants in H2.
-/

-- Credit: @joce

open scoped BigOperators

namespace OMA.R_oeis_a282318_R1_H2_R1

theorem goldbachPrimes_eq_filter (n : ℕ) :
    ((Finset.range n).filter fun p => p.Prime ∧ (n - p).Prime) =
      ((Finset.range n).filter fun p => p.Prime ∧ Squarefree (n - p)).filter fun p => (n - p).Prime := by
  classical
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, hprime, hq⟩
    exact ⟨⟨hp, hprime, hq.prime.squarefree⟩, hq⟩
  · rintro ⟨⟨hp, hprime, _⟩, hq⟩
    exact ⟨hp, hprime, hq⟩

theorem partition_logSum (n : ℕ) :
    (∑ p ∈ ((Finset.range n).filter fun p => p.Prime ∧ (n - p).Prime), Real.log (p : ℝ)) +
      (∑ p ∈ ((Finset.range n).filter fun p => p.Prime ∧ Squarefree (n - p)).filter
        (fun p => ¬ (n - p).Prime), Real.log (p : ℝ)) =
      ∑ p ∈ (Finset.range n).filter (fun p => p.Prime ∧ Squarefree (n - p)), Real.log (p : ℝ) := by
  rw [goldbachPrimes_eq_filter,
    Finset.sum_filter_add_sum_filter_not]

theorem exists_of_goldbach_strictly_smaller (n : ℕ)
    (h : (∑ p ∈ ((Finset.range n).filter fun p => p.Prime ∧ (n - p).Prime), Real.log (p : ℝ)) <
      ∑ p ∈ (Finset.range n).filter (fun p => p.Prime ∧ Squarefree (n - p)), Real.log (p : ℝ)) :
    ∃ p m : ℕ, p.Prime ∧ Squarefree m ∧ ¬ m.Prime ∧ n = p + m := by
  classical
  have hne : (((Finset.range n).filter fun p => p.Prime ∧ Squarefree (n - p)).filter
      (fun p => ¬ (n - p).Prime)).Nonempty := by
    by_contra! hn
    have hpart := partition_logSum n
    rw [hn] at hpart
    simp at hpart
    exact h.ne hpart
  obtain ⟨p, hp⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  exact ⟨p, n - p, hp.1.2.1, hp.1.2.2, hp.2, by omega⟩

theorem goldbachPrimes_subset_pair (n : ℕ) (hn : Odd n) :
    ((Finset.range n).filter fun p => p.Prime ∧ (n - p).Prime) ⊆ {2, n - 2} := by
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hodd := Nat.odd_iff.mp hn
  rcases hp.2.1.eq_two_or_odd with h | h
  · exact Or.inl h
  · rcases hp.2.2.eq_two_or_odd with hq | hq
    · right; omega
    · omega

theorem odd_goldbach_logSum_le (n : ℕ) (hn : Odd n) (hlarge : 2 < n) :
    (∑ p ∈ ((Finset.range n).filter fun p => p.Prime ∧ (n - p).Prime), Real.log (p : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
  have hc : ((Finset.range n).filter fun p => p.Prime ∧ (n - p).Prime).card ≤ 2 := by
    apply (Finset.card_le_card (goldbachPrimes_subset_pair n hn)).trans
    exact (Finset.card_insert_le _ _).trans (by simp)
  calc
    (∑ p ∈ ((Finset.range n).filter fun p => p.Prime ∧ (n - p).Prime), Real.log (p : ℝ)) ≤
        ∑ _ ∈ (Finset.range n).filter (fun p => p.Prime ∧ (n - p).Prime), Real.log (n : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      exact Real.log_le_log (by exact_mod_cast hp.2.1.pos) (by exact_mod_cast hp.1.le)
    _ ≤ 2 * Real.log (n : ℝ) := by
      have hcReal : (((Finset.range n).filter fun p => p.Prime ∧ (n - p).Prime).card : ℝ) ≤ 2 := by
        exact_mod_cast hc
      simpa using mul_le_mul_of_nonneg_right hcReal
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))

theorem odd_has_nonprime_squarefree_addend (n : ℕ) (hn : Odd n) (hlarge : 2 < n)
    (h : 2 * Real.log (n : ℝ) <
      ∑ p ∈ (Finset.range n).filter (fun p => p.Prime ∧ Squarefree (n - p)), Real.log (p : ℝ)) :
    ∃ p m : ℕ, p.Prime ∧ Squarefree m ∧ ¬ m.Prime ∧ n = p + m :=
  exists_of_goldbach_strictly_smaller n ((odd_goldbach_logSum_le n hn hlarge).trans_lt h)

/-- Bounded verification of the nonprime squarefree representation. -/
def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n < 10 ^ 10 →
    ∃ p m : ℕ, p.Prime ∧ Squarefree m ∧ ¬ m.Prime ∧ n = p + m

/-- Dudek's lower bound on the logarithmically weighted squarefree sum. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 10 ≤ n →
    (if Even n then 2 * (n : ℝ) / 5 else (n : ℝ) / 40) <
      ∑ p ∈ (Finset.range n).filter (fun p => p.Prime ∧ Squarefree (n - p)), Real.log (p : ℝ)

/-- A uniform bound on the logarithmically weighted even Goldbach sum. -/
def H3 : Prop :=
  ∀ n : ℕ, 10 ^ 10 ≤ n → Even n →
    (∑ p ∈ (Finset.range n).filter (fun p => p.Prime ∧ (n - p).Prime), Real.log (p : ℝ)) ≤
      2 * (n : ℝ) / 5

private theorem two_log_le (n : ℕ) (hn : 10 ^ 10 ≤ n) :
    2 * Real.log (n : ℝ) ≤ (n : ℝ) / 40 := by
  have hn' : (10000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hs : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn0
  have hroot : 160 ≤ Real.sqrt (n : ℝ) := by
    by_contra! h
    have hs0 := Real.sqrt_nonneg (n : ℝ)
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 160 + Real.sqrt (n : ℝ) by positivity)]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (n : ℝ) by linarith)
  rw [Real.log_sqrt hn0] at hlog
  nlinarith [mul_nonneg (sub_nonneg.mpr hroot) (Real.sqrt_nonneg (n : ℝ))]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a282318_R1.H2 := by
  intro hfinite hsf hgold n hn _
  by_cases hsmall : n < 10 ^ 10
  · exact hfinite n hn hsmall
  have hlarge : 10 ^ 10 ≤ n := Nat.le_of_not_gt hsmall
  by_cases he : Even n
  · exact exists_of_goldbach_strictly_smaller n
      ((hgold n hlarge he).trans_lt (by simpa [he] using hsf n hlarge))
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    exact odd_has_nonprime_squarefree_addend n ho (by omega)
      ((two_log_le n hlarge).trans_lt (by simpa [he] using hsf n hlarge))

end OMA.R_oeis_a282318_R1_H2_R1
