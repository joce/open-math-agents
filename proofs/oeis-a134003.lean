import OMAStatements.S_oeis_a134003
import Mathlib

/-!
Put `P = n² + (n+5)²`. If `n(n+5) = a(a+5) + b(b+5)` then
`(a+b+5)(n+5) + (a-b)n = P - b² - (n-a)²`, which lies strictly between `0` and `P` when
`a, b > 0`; by symmetry so does `(a+b+5)(n+5) + (b-a)n`. Their product is
`P((a+b+5)² - n²)`, so the prime `P` would divide one of them: impossible.
-/

theorem OMA.aux134003 (N a b : ℤ) (hN : 0 < N) (ha : 0 < a) (hb : 0 < b)
    (h : N * (N + 5) = a * (a + 5) + b * (b + 5)) :
    ¬ N ^ 2 + (N + 5) ^ 2 ∣ (a + b + 5) * (N + 5) + (a - b) * N := fun hd => by
  nlinarith [Int.le_of_dvd (by nlinarith [mul_pos ha hN]) hd, sq_nonneg (N - a), mul_pos hb hb]

theorem OMA.solution : type_of% @OMA.S_oeis_a134003.main := by
  rintro n hn hp ⟨a, b, ha, hb, h⟩
  have hP := Nat.prime_iff_prime_int.mp hp
  zify at h hn ha hb
  push_cast at hP
  exact (hP.dvd_or_dvd ⟨(a + b + 5) ^ 2 - n ^ 2, by linear_combination 2 * (n : ℤ) ^ 2 * h⟩).elim
    (OMA.aux134003 n a b hn ha hb h) (OMA.aux134003 n b a hn hb ha (by rw [h]; ring))
