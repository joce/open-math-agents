import OMAReductions.R_Erdos218_erdos_218_variants_le_R1
import Mathlib

-- Reduction Erdos218.erdos_218.variants.le.R1.H2.R1 of step Erdos218.erdos_218.variants.le.R1.H2
-- Credit: @joce

/-!
# Counting near ties between adjacent prime gaps

Discard the index zero. Short two-gap spans inject into positive-offset
prime triples. The total of all two-gap spans is at most twice the last
prime, so the long spans are bounded by a first-moment estimate.

The analytic inputs are a prime-growth estimate and an upper-bound sieve
count for the triples. A cutoff of (log N)^(5/4) works for both.
-/

namespace OMA.R_Erdos218_erdos_218_variants_le_R1_H2_R1

open Finset Filter Topology

private theorem p_mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem gap_add (n : ℕ) :
    Nat.nth Nat.Prime n + primeGap n = Nat.nth Nat.Prime (n + 1) := by
  have h := p_mono.monotone (show n ≤ n + 1 by omega)
  unfold primeGap
  omega

private theorem sum_gap_from (j N : ℕ) :
    (∑ n ∈ range N, primeGap (j + n)) = Nat.nth Nat.Prime (j + N) - Nat.nth Nat.Prime j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, show j + (N + 1) = j + N + 1 by omega]
    have ha := gap_add (j + N)
    have hb := p_mono.monotone (show j ≤ j + N by omega)
    omega

private theorem sum_span_le (N : ℕ) :
    (∑ n ∈ range N, (primeGap n + primeGap (n + 1))) ≤ 2 * Nat.nth Nat.Prime (N + 1) := by
  have h0 := sum_gap_from 0 N
  have h1 := sum_gap_from 1 N
  simp only [zero_add] at h0
  simp only [Nat.add_comm 1] at h1
  rw [sum_add_distrib, h0, h1]
  have hmon := p_mono.monotone (show N ≤ N + 1 by omega)
  omega

private theorem finite_transfer (N D : ℕ) (w : ℝ) :
    D * ((range N).filter fun n => |(primeGap (n + 1) : ℝ) - primeGap n| ≤ w).card ≤
      D + D * (((range (Nat.nth Nat.Prime N + 1) ×ˢ range (D + 1)) ×ˢ range (D + 1)).filter
      (fun t => 0 < t.1.2 ∧ 0 < t.2 ∧ t.1.2 + t.2 ≤ D ∧ |(t.2 : ℝ) - t.1.2| ≤ w ∧
        t.1.1.Prime ∧ (t.1.1 + t.1.2).Prime ∧ (t.1.1 + t.1.2 + t.2).Prime)).card + 2 * Nat.nth Nat.Prime (N + 1) := by
  classical
  let near := ((range N).filter fun n => |(primeGap (n + 1) : ℝ) - primeGap n| ≤ w)
  let short := near.filter (fun n => 0 < n ∧ primeGap n + primeGap (n + 1) ≤ D)
  let long := (range N).filter (fun n => D < primeGap n + primeGap (n + 1))
  let triples := (((range (Nat.nth Nat.Prime N + 1) ×ˢ range (D + 1)) ×ˢ range (D + 1)).filter
      (fun t => 0 < t.1.2 ∧ 0 < t.2 ∧ t.1.2 + t.2 ≤ D ∧ |(t.2 : ℝ) - t.1.2| ≤ w ∧
        t.1.1.Prime ∧ (t.1.1 + t.1.2).Prime ∧ (t.1.1 + t.1.2 + t.2).Prime))
  change D * near.card ≤ D + D * triples.card + 2 * Nat.nth Nat.Prime (N + 1)
  have hshort : short.card ≤ triples.card := by
    let f (n : ℕ) := ((Nat.nth Nat.Prime n, primeGap n), primeGap (n + 1))
    apply Finset.card_le_card_of_injOn f
    · intro n hn
      change n ∈ short at hn
      simp only [short, near, mem_filter, mem_range] at hn
      obtain ⟨⟨hnN, hdiff⟩, hn0, hspan⟩ := hn
      have hleft := p_mono (show n < n + 1 by omega)
      have hright := p_mono (show n + 1 < n + 1 + 1 by omega)
      have hnstep := gap_add n
      have happ : Nat.nth Nat.Prime n + primeGap n + primeGap (n + 1) = Nat.nth Nat.Prime (n + 2) := by
        rw [hnstep, gap_add]
      have hpN := p_mono.monotone (show n ≤ N by omega)
      have ha : 0 < primeGap n := by unfold primeGap; omega
      have hb : 0 < primeGap (n + 1) := by unfold primeGap; omega
      change f n ∈ triples
      simp only [triples, f, mem_filter, mem_product, mem_range]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, ha, hb, hspan, hdiff,
        Nat.prime_nth_prime _, by rw [hnstep]; exact Nat.prime_nth_prime (n + 1),
        by rw [happ]; exact Nat.prime_nth_prime (n + 2)⟩
    · intro a ha b hb he
      change a ∈ short at ha
      change b ∈ short at hb
      simp only [short, mem_filter] at ha hb
      have hp : Nat.nth Nat.Prime a = Nat.nth Nat.Prime b := congrArg (fun t : (ℕ × ℕ) × ℕ => t.1.1) he
      exact p_mono.injective hp
  have hlong : D * long.card ≤ 2 * Nat.nth Nat.Prime (N + 1) := by
    calc
      D * (long).card = ∑ _ ∈ long, D := by simp [mul_comm]
      _ ≤ ∑ n ∈ long, (primeGap n + primeGap (n + 1)) := by
        apply Finset.sum_le_sum
        intro n hn
        exact (mem_filter.mp hn).2.le
      _ ≤ ∑ n ∈ range N, (primeGap n + primeGap (n + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
      _ ≤ 2 * Nat.nth Nat.Prime (N + 1) := sum_span_le N
  have hnear : near.card ≤ 1 + triples.card + long.card := by
    have hs : near ⊆ insert 0 (short ∪ long) := by
      intro n hn
      by_cases hzero : n = 0
      · simp [hzero]
      have hnN : n ∈ range N := (mem_filter.mp hn).1
      by_cases hspan : primeGap n + primeGap (n + 1) ≤ D
      · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hn, by omega, hspan⟩))
      · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hnN, by omega⟩))
    have hcard := card_le_card hs
    have hi := card_insert_le 0 (short ∪ long)
    have hu := card_union_le (s := short) (t := long)
    have htr := hshort
    omega
  have hscaled := Nat.mul_le_mul_left D hnear
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hscaled
  omega

/-- The large two-gap spans have density zero by prime growth. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ =>
    let D := max 1 (Nat.floor (Real.log (N : ℝ) * Real.sqrt (Real.sqrt (Real.log (N : ℝ)))))
    (2 * (Nat.nth Nat.Prime (N + 1) : ℝ) / D) / N) atTop (𝓝 0)

/-- The corresponding short-span prime triples have density zero by upper-bound sieving. -/
def H2 : Prop :=
  Tendsto (fun N : ℕ =>
    let D := max 1 (Nat.floor (Real.log (N : ℝ) * Real.sqrt (Real.sqrt (Real.log (N : ℝ)))))
    let w := Real.sqrt (Real.log (N : ℝ))
    ((((range (Nat.nth Nat.Prime N + 1) ×ˢ range (D + 1)) ×ˢ range (D + 1)).filter
      (fun t => 0 < t.1.2 ∧ 0 < t.2 ∧ t.1.2 + t.2 ≤ D ∧ |(t.2 : ℝ) - t.1.2| ≤ w ∧
        t.1.1.Prime ∧ (t.1.1 + t.1.2).Prime ∧ (t.1.1 + t.1.2 + t.2).Prime)).card : ℝ) / N) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_Erdos218_erdos_218_variants_le_R1.H2 := by
  intro growth sieve
  have hz : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
        Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop))
  unfold H1 at growth
  unfold H2 at sieve
  have hsum := (hz.add sieve).add growth
  have hzero : (0 : ℝ) + 0 + 0 = 0 := by norm_num
  rw [hzero] at hsum
  unfold OMA.R_Erdos218_erdos_218_variants_le_R1.H2
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hsum
  apply Eventually.of_forall
  intro N
  let D := max 1 (Nat.floor (Real.log (N : ℝ) * Real.sqrt (Real.sqrt (Real.log (N : ℝ)))))
  let w := Real.sqrt (Real.log (N : ℝ))
  let near := ((range N).filter fun n => |(primeGap (n + 1) : ℝ) - primeGap n| ≤ w)
  let triples := (((range (Nat.nth Nat.Prime N + 1) ×ˢ range (D + 1)) ×ˢ range (D + 1)).filter
      (fun t => 0 < t.1.2 ∧ 0 < t.2 ∧ t.1.2 + t.2 ≤ D ∧ |(t.2 : ℝ) - t.1.2| ≤ w ∧
        t.1.1.Prime ∧ (t.1.1 + t.1.2).Prime ∧ (t.1.1 + t.1.2 + t.2).Prime))
  have hD : 0 < (D : ℝ) := by
    exact_mod_cast (show 0 < D from (show 0 < 1 by decide).trans_le (le_max_left 1 _))
  have hscaled : (near.card : ℝ) * D ≤ D + D * (triples.card : ℝ) + 2 * (Nat.nth Nat.Prime (N + 1) : ℝ) := by
    have h := finite_transfer N D w
    rw [mul_comm (near.card : ℝ)]
    exact_mod_cast (show D * near.card ≤ D + D * triples.card + 2 * Nat.nth Nat.Prime (N + 1) from h)
  have hb : (near.card : ℝ) ≤ 1 + (triples.card : ℝ) + 2 * (Nat.nth Nat.Prime (N + 1) : ℝ) / D := by
    calc
      _ ≤ (D + D * (triples.card : ℝ) + 2 * (Nat.nth Nat.Prime (N + 1) : ℝ)) / D :=
        (le_div_iff₀ hD).2 hscaled
      _ = _ := by rw [add_div, add_div, div_self hD.ne', mul_div_cancel_left₀ _ hD.ne']
  calc
    _ ≤ (1 + (triples.card : ℝ) + 2 * (Nat.nth Nat.Prime (N + 1) : ℝ) / D) / N :=
      div_le_div_of_nonneg_right hb (by positivity)
    _ = _ := by simp only [add_div, triples, D, w]

end OMA.R_Erdos218_erdos_218_variants_le_R1_H2_R1
