import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R2
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.GCDMonoid.Nat

/-!
# Odd exponents in Sun's square equation

Prime valuations restrict the shared factors of the base and exponent.
Coprime square exponents are excluded by factoring a difference of squares.
-/

-- Reduction OeisA232616.conjecture_3.R1.H1.R2.H2.R2 of step OeisA232616.conjecture_3.R1.H1.R2.H2
-- Credit: @joce

namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H2_R2

private theorem valuation_add_pow_eq {p x n : ℕ} (hp : Nat.Prime p) (hpx : p ∣ x)
    (hn : 0 < n) :
    padicValNat p (x ^ n + n) = padicValNat p n := by
  let : Fact p.Prime := ⟨hp⟩
  have hnn : n ≠ 0 := hn.ne'
  have hsum : x ^ n + n ≠ 0 := by omega
  have hsmall : padicValNat p n < n := by
    by_contra! h
    have hdiv : p ^ n ∣ n := (padicValNat_dvd_iff_le hnn).mpr h
    have hpow : 2 ^ n ≤ p ^ n := Nat.pow_le_pow_left hp.two_le n
    exact (n.lt_two_pow_self.not_ge (hpow.trans (Nat.le_of_dvd hn hdiv)))
  have hnext : p ^ (padicValNat p n + 1) ∣ x ^ n :=
    (pow_dvd_pow p (by omega : padicValNat p n + 1 ≤ n)).trans (pow_dvd_pow_of_dvd hpx n)
  have hlast : p ^ padicValNat p n ∣ x ^ n :=
    (pow_dvd_pow p (Nat.le_succ _)).trans hnext
  apply Nat.le_antisymm
  · by_contra! h
    have hd := (padicValNat_dvd_iff_le hsum).mpr (show padicValNat p n + 1 ≤
      padicValNat p (x ^ n + n) by omega)
    exact pow_succ_padicValNat_not_dvd hnn ((Nat.dvd_add_iff_right hnext).mpr hd)
  · exact (padicValNat_dvd_iff_le hsum).mp (dvd_add hlast pow_padicValNat_dvd)

private theorem even_valuation_of_sq {p x n z : ℕ} (hp : Nat.Prime p) (hpx : p ∣ x)
    (hn : 0 < n) (heq : x ^ n + n = z ^ 2) : Even (padicValNat p n) := by
  let : Fact p.Prime := ⟨hp⟩
  have h := valuation_add_pow_eq hp hpx hn
  rw [heq, padicValNat.pow] at h
  exact ⟨padicValNat p z, by omega⟩

private theorem consecutive_pow_gap {a : ℕ} (ha : 0 < a) (n : ℕ) :
    a ^ n + n ≤ (a + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have h1 := Nat.mul_le_mul_right (a + 1) ih
    have h2 : 0 < a ^ n := pow_pos ha n
    have h3 : 0 ≤ n * a := Nat.zero_le _
    nlinarith

/-- Factoring the difference of two squares rules out coprime odd square exponents. -/
private theorem no_coprime_odd_square_exponent {x s z : ℕ} (hx : 1 < x) (hodd : Odd x)
    (hs : 1 < s) (hso : Odd s) (hcop : x.Coprime (s ^ 2)) :
    x ^ (s ^ 2) + s ^ 2 ≠ z ^ 2 := by
  intro h
  have hpos : 0 < x ^ (s ^ 2) := pow_pos (by omega) _
  have hsz : s < z := by
    by_contra! hh
    have hle := Nat.pow_le_pow_left hh 2
    omega
  have hsadd : z - s + s = z := Nat.sub_add_cancel hsz.le
  have hprod : (z - s) * (z + s) = x ^ (s ^ 2) := by
    have hiden : (z - s) * (z + s) + s ^ 2 = (z - s + s) ^ 2 := by
      conv_lhs => arg 1; arg 2; rw [← hsadd]
      ring
    rw [hsadd, ← h] at hiden
    omega
  have hpair : Nat.Coprime (z - s) (z + s) := by
    apply Nat.coprime_of_dvd
    intro p hp ha hb
    have htwo : p ∣ 2 * s := by
      have hd := Nat.dvd_sub hb ha
      rwa [show z + s - (z - s) = 2 * s by omega] at hd
    have hpx : p ∣ x := by
      apply hp.dvd_of_dvd_pow
      rw [← hprod]
      exact dvd_mul_of_dvd_left ha _
    rcases hp.dvd_mul.mp htwo with hp2 | hps
    · have hp_eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
      subst p
      exact hodd.not_two_dvd_nat hpx
    · have hpn := hps.trans (dvd_pow_self s (by decide : 2 ≠ 0))
      have hd := Nat.dvd_gcd hpx hpn
      rw [hcop.gcd_eq_one] at hd
      exact hp.not_dvd_one hd
  have hg : IsUnit (gcd (z - s) (z + s)) := by
    rw [gcd_eq_nat_gcd, hpair.gcd_eq_one]
    exact isUnit_one
  have hgr : IsUnit (gcd (z + s) (z - s)) := by rwa [gcd_comm]
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hg hprod
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow hgr
    (show (z + s) * (z - s) = x ^ (s ^ 2) by rwa [mul_comm])
  have hapos : 0 < a := by
    by_contra! hzero
    have he : a = 0 := by omega
    have hexp : s ^ 2 ≠ 0 := pow_ne_zero _ (by omega)
    rw [he, zero_pow hexp] at ha
    omega
  have hab : a < b := by
    by_contra! hle
    have hup := Nat.pow_le_pow_left hle (s ^ 2)
    omega
  have hl := consecutive_pow_gap hapos (s ^ 2)
  have hpow : (a + 1) ^ (s ^ 2) ≤ b ^ (s ^ 2) :=
    Nat.pow_le_pow_left (by omega) _
  have hs3 : 3 ≤ s := by obtain ⟨k, hk⟩ := hso; omega
  have hgap : 2 * s < s ^ 2 := by nlinarith
  omega

/-- Nonsquare exponents need only be considered when every prime shared with
the base has even valuation in the exponent. -/
def H1 : Prop := ∀ x z n : ℕ, 1 < x → 1 < z → 1 < n → ¬ 2 ∣ n → Odd x →
    (x + n) % 4 = 0 → ¬ IsSquare x → ¬ IsSquare n →
    (∀ p : ℕ, p.Prime → p ∣ x → Even (padicValNat p n)) → x ^ n + n ≠ z ^ 2

/-- The remaining square exponents share a prime factor with the base. -/
def H2 : Prop := ∀ x z s : ℕ, 1 < x → 1 < z → 1 < s → Odd s → Odd x →
    (x + s ^ 2) % 4 = 0 → ¬ IsSquare x → ¬ x.Coprime (s ^ 2) →
    x ^ (s ^ 2) + s ^ 2 ≠ z ^ 2

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R1_H1_R2.H2 := by
  intro h1 h2 x z n hx hz hn hn2 hxo hmod hxsq heq
  by_cases hnsq : IsSquare n
  · obtain ⟨s, hs⟩ := hnsq
    have hsn : n = s ^ 2 := by simpa only [pow_two] using hs
    clear hs
    subst n
    have hs1 : 1 < s := by
      by_contra! h
      have hpow := Nat.pow_le_pow_left h 2
      omega
    have hso : Odd s := by
      refine ⟨s / 2, ?_⟩
      have hnd : ¬ 2 ∣ s := fun hd => hn2 (hd.trans (dvd_pow_self s (by decide : 2 ≠ 0)))
      omega
    by_cases hc : x.Coprime (s ^ 2)
    · exact no_coprime_odd_square_exponent hx hxo hs1 hso hc heq
    · exact h2 x z s hx hz hs1 hso hxo hmod hxsq hc heq
  · have hval : ∀ p : ℕ, p.Prime → p ∣ x → Even (padicValNat p n) :=
      fun _ hp hpx => even_valuation_of_sq hp hpx (by omega) heq
    exact h1 x z n hx hz hn hn2 hxo hmod hxsq hnsq hval heq

end OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H2_R2
