import OMAReductions.R_oeis_a303429_R1
import Mathlib

/-! Normalize the two odd residue classes by four and the even class by two. -/

namespace OMA.R_oeis_a303429_R1_H2_R1

private theorem power_mod4_one {b : ℕ} (hb : b % 4 = 1) (k : ℕ) :
    b ^ k = 4 * (b ^ k / 4) + 1 := by
  have hbase : b ≡ 1 [MOD 4] := hb
  have hpow : b ^ k % 4 = 1 := by simpa [Nat.ModEq] using hbase.pow k
  have hdiv := Nat.mod_add_div (b ^ k) 4
  omega

private theorem double_sum_of_squares (u v : ℕ) :
    ∃ x y : ℕ, x ^ 2 + y ^ 2 = 2 * (u ^ 2 + v ^ 2) := by
  have ordered {a b : ℕ} (h : b ≤ a) :
      (a + b) ^ 2 + (a - b) ^ 2 = 2 * (a ^ 2 + b ^ 2) := by
    let d := a - b
    have heq : d + b = a := Nat.sub_add_cancel h
    change (a + b) ^ 2 + d ^ 2 = 2 * (a ^ 2 + b ^ 2)
    rw [← heq]
    ring
  rcases le_total v u with h | h
  · exact ⟨u + v, u - v, ordered h⟩
  · exact ⟨v + u, v - u, by simpa only [add_comm (v ^ 2) (u ^ 2)] using ordered h⟩

/-- Odd targets congruent to three modulo four use an even exponent of three. -/
def H1 : Prop :=
  ∀ N : ℕ, 50 ≤ N → ∃ a m u v : ℕ,
    9 ^ a / 4 + 5 ^ m / 4 + u * (u + 1) + v ^ 2 = N

/-- Odd targets congruent to one modulo four use an odd exponent of three. -/
def H2 : Prop :=
  ∀ N : ℕ, 49 ≤ N → ∃ a m u v : ℕ,
    3 * (9 ^ a / 4) + 5 ^ m / 4 + u * (u + 1) + v ^ 2 = N

/-- Even targets use the half-sum of odd powers as the shift. -/
def H3 : Prop :=
  ∀ N : ℕ, 101 ≤ N → ∃ k m u v : ℕ,
    (3 ^ k + 5 ^ m) / 2 + u ^ 2 + v ^ 2 = N

theorem main : H1 → H2 → H3 → OMA.R_oeis_a303429_R1.H2 := by
  intro h3 h1 heven n hn _
  rcases (by omega : n % 2 = 0 ∨ n % 4 = 3 ∨ n % 4 = 1) with hnEven | hn3 | hn1
  · obtain ⟨k, m, u, v, h⟩ := heven (n / 2) (by omega)
    obtain ⟨x, y, hxy⟩ := double_sum_of_squares u v
    have hor : 3 ^ k % 2 = 1 := by
      have hc : 3 ≡ 1 [MOD 2] := by decide
      simpa [Nat.ModEq] using hc.pow k
    have hfi : 5 ^ m % 2 = 1 := by
      have hc : 5 ≡ 1 [MOD 2] := by decide
      simpa [Nat.ModEq] using hc.pow m
    refine ⟨k, m, x, y, ?_⟩
    omega
  · obtain ⟨a, m, u, v, h⟩ := h3 (n / 4) (by omega)
    have h9 := power_mod4_one (b := 9) (by decide) a
    have h5 := power_mod4_one (b := 5) (by decide) m
    have ho : (2 * u + 1) ^ 2 = 4 * (u * (u + 1)) + 1 := by ring
    have hv : (2 * v) ^ 2 = 4 * v ^ 2 := by ring
    have hk : 3 ^ (2 * a) = 9 ^ a := by rw [pow_mul]; rfl
    refine ⟨2 * a, m, 2 * u + 1, 2 * v, ?_⟩
    rw [hk, ho, hv]
    omega
  · obtain ⟨a, m, u, v, h⟩ := h1 ((n - 5) / 4) (by omega)
    have h9 := power_mod4_one (b := 9) (by decide) a
    have h5 := power_mod4_one (b := 5) (by decide) m
    have ho : (2 * u + 1) ^ 2 = 4 * (u * (u + 1)) + 1 := by ring
    have hv : (2 * v) ^ 2 = 4 * v ^ 2 := by ring
    have hk : 3 ^ (2 * a + 1) = 9 ^ a * 3 := by rw [pow_add, pow_mul]; rfl
    refine ⟨2 * a + 1, m, 2 * u + 1, 2 * v, ?_⟩
    rw [hk, ho, hv]
    omega

end OMA.R_oeis_a303429_R1_H2_R1
