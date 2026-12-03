import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1

/-!
# Known almost-perfect ranges for middle-range Erdős matching

The rank-three theorem and the almost-perfect ranges can be treated separately
from the remaining rank-at-least-four problem. In the references, the paper's
uniformity is r here and its matching number s is k minus one here.

For Frankl's range, the exact integral cutoff for the strict inequality
n < k (r + 1 / (2 r^(2r+1))) is 2 r^(2r+1) (n-rk) < k.
For the Kolupaev–Kupavskii extension the cutoff is 100 r (n-rk) < k,
with r at least five and k minus one greater than 101 r^3.
The first range includes n = rk, the Kleitman endpoint.

Sources:
- Frankl, The Erdős Matching Conjecture for 3-uniform hypergraphs,
  https://www.renyi.hu/~pfrankl/2016-2.pdf, Theorem 1.1.
- Frankl, Proof of the Erdős Matching Conjecture in a New Range,
  https://www.renyi.hu/~pfrankl/2016-4.pdf, Theorem and final remark.
- Kolupaev and Kupavskii, Erdős Matching Conjecture for almost perfect matchings,
  https://arxiv.org/abs/2206.01526, Theorems 1.1 and 1.2.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3

/-- The rank-three upper bound in the requested middle range. -/
def H1 : Prop := ∀ n k : ℕ, 3 ≤ k → 3 * k ≤ n → n < (2 * k - 1) * 3 - k + 1 →
  Erdos1020.f n 3 k ≤ max ((3 * k - 1).choose 3) (n.choose 3 - (n - k + 1).choose 3)

/-- The clique bound at the endpoint and in the published almost-perfect ranges. -/
def H2 : Prop := ∀ r n k : ℕ, 4 ≤ r → 3 ≤ k → r * k ≤ n →
  (2 * r^(2 * r + 1) * (n - r * k) < k ∨
    (5 ≤ r ∧ 101 * r^3 < k - 1 ∧ 100 * r * (n - r * k) < k)) →
  Erdos1020.f n r k ≤ (r * k - 1).choose r

/-- The higher-rank middle range outside both known almost-perfect ranges. -/
def H3 : Prop := ∀ r n k : ℕ, 4 ≤ r → 3 ≤ k → r * k ≤ n →
  n < (2 * k - 1) * r - k + 1 →
  ¬ (2 * r^(2 * r + 1) * (n - r * k) < k ∨
    (5 ≤ r ∧ 101 * r^3 < k - 1 ∧ 100 * r * (n - r * k) < k)) →
  Erdos1020.f n r k ≤ max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1.H2 := by
  intro triples nearPerfect residual r hr n k hk hnear hfar
  by_cases hr3 : r = 3
  · subst r
    exact triples n k hk hnear hfar
  · have hr4 : 4 ≤ r := by omega
    by_cases hknown : 2 * r^(2 * r + 1) * (n - r * k) < k ∨
        (5 ≤ r ∧ 101 * r^3 < k - 1 ∧ 100 * r * (n - r * k) < k)
    · exact (nearPerfect r n k hr4 hk hnear hknown).trans (le_max_left _ _)
    · exact residual r n k hr4 hk hnear hfar hknown

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3
