import OMAReductions.R_oeis_a069883_R1
import Mathlib.Data.Nat.Digits.Div

/-!
# A069883 by base size and digit parity

It is enough to bound prime exponents at least five. The single-digit
bases form a finite family. Larger bases require a digit length exceeding
the exponent, with another digit required in the odd-length case. In the
even-length case the base is divisible by eleven. No positive palindrome
can have a zero units digit.
-/

namespace OMA.R_oeis_a069883_R1_H1_R1

open OMA.S_oeis_a069883

private theorem ten_not_dvd_palindrome {n : ℕ} (hn : n ≠ 0)
    (hp : (Nat.digits 10 n).Palindrome) : ¬ 10 ∣ n := by
  intro hd
  have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hzero : n % 10 = 0 := Nat.mod_eq_zero_of_dvd hd
  have hhead : (Nat.digits 10 n).head? = some 0 := by
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) hn, hzero]
    rfl
  have hlast : (Nat.digits 10 n).getLast? = some 0 := by
    rw [List.getLast?_eq_head?_reverse, hp.reverse_eq, hhead]
  rw [List.getLast?_eq_some_getLast hne] at hlast
  exact Nat.getLast_digit_ne_zero 10 hn (Option.some.inj hlast)

private theorem length_gt_of_large_base {m p : ℕ} (hm : 10 ≤ m) :
    p < (Nat.digits 10 (m ^ p)).length :=
  (Nat.lt_digits_length_iff (by decide : 1 < (10 : ℕ)) _).mpr (Nat.pow_le_pow_left hm p)

/-- The eight possible single-digit bases. -/
def H1 : Prop := ∃ P : ℕ, ∀ p m : ℕ, p.Prime → 5 ≤ p → 2 ≤ m → m ≤ 9 →
    (Nat.digits 10 (m ^ p)).Palindrome → p ≤ P

/-- Multidigit bases giving odd-length palindromes. -/
def H2 : Prop := ∃ P : ℕ, ∀ p m : ℕ, p.Prime → 5 ≤ p → 10 ≤ m → ¬ 10 ∣ m →
    Odd (Nat.digits 10 (m ^ p)).length → p + 2 ≤ (Nat.digits 10 (m ^ p)).length →
    (Nat.digits 10 (m ^ p)).Palindrome → p ≤ P

/-- Even-length palindromes can only have bases divisible by eleven. -/
def H3 : Prop := ∃ P : ℕ, ∀ p m : ℕ, p.Prime → 5 ≤ p → 11 ≤ m → 11 ∣ m → ¬ 10 ∣ m →
    Even (Nat.digits 10 (m ^ p)).length → p + 1 ≤ (Nat.digits 10 (m ^ p)).length →
    (Nat.digits 10 (m ^ p)).Palindrome → p ≤ P

theorem main : H1 → H2 → H3 → OMA.R_oeis_a069883_R1.H1 := by
  rintro ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ ⟨P₃, h₃⟩
  refine ⟨max 4 (max P₁ (max P₂ P₃)), ?_⟩
  intro p k hp hk hpal
  obtain ⟨hpal, m, rfl⟩ := hpal
  by_cases hsmall : 5 ≤ p
  · have hm : 2 ≤ m := by
      by_contra! he
      have hle := Nat.pow_le_pow_left (show m ≤ 1 by omega) p
      simp at hle
      omega
    by_cases hbase : m ≤ 9
    · have hb := h₁ p m hp hsmall hm hbase hpal
      omega
    · have hm' : 10 ≤ m := by omega
      have hno : ¬ 10 ∣ m := fun h =>
        ten_not_dvd_palindrome (by omega) hpal (h.trans (dvd_pow_self m hp.ne_zero))
      have hlen := length_gt_of_large_base (p := p) hm'
      rcases Nat.even_or_odd (Nat.digits 10 (m ^ p)).length with he | ho
      · have hdiv := (by decide : Nat.Prime 11).dvd_of_dvd_pow
          (Nat.eleven_dvd_of_palindrome hpal he)
        have h11 := Nat.le_of_dvd (by omega : 0 < m) hdiv
        have hb := h₃ p m hp hsmall h11 hdiv hno he (by omega) hpal
        omega
      · have hpo := hp.eq_two_or_odd.resolve_left (by omega)
        have hdo := Nat.odd_iff.mp ho
        have hb := h₂ p m hp hsmall hm' hno ho (by omega) hpal
        omega
  · omega

end OMA.R_oeis_a069883_R1_H1_R1
