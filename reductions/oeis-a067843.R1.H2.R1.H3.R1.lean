import OMAReductions.R_oeis_a067843_R1_H2_R1
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify

/-!
# Common divisors in the even-exponent totient equation

If the equation holds at exponent two, the argument and its totient have
greatest common divisor dividing both five and the prime base plus three.
At larger even exponents, a corresponding bound uses the power of three.
-/

-- Reduction oeis-a067843.R1.H2.R1.H3.R1 of step oeis-a067843.R1.H2.R1.H3
-- Credit: @joce

namespace OMA.R_oeis_a067843_R1_H2_R1_H3_R1

/-- Every common divisor of the residual integer and its totient divides q+3. -/
private theorem common_divisor_dvd_add_three {q b n d : ℕ} (hq : 1 ≤ q)
    (hn : n + 3 = 2 * q ^ (b + 1))
    (hphi : n.totient + 2 = q ^ b * (q - 1))
    (hdn : d ∣ n) (hdφ : d ∣ n.totient) : d ∣ q + 3 := by
  have hiden : (q - 1) * n = q + 3 + (2 * q) * n.totient := by
    zify [hq] at hn hphi ⊢
    rw [pow_succ'] at hn
    linear_combination ((q : ℤ) - 1) * hn - (2 * (q : ℤ)) * hphi
  have hl : d ∣ (q - 1) * n := dvd_mul_of_dvd_right hdn _
  have hr : d ∣ (2 * q) * n.totient := dvd_mul_of_dvd_right hdφ _
  have had := Nat.dvd_sub hl hr
  rwa [hiden, Nat.add_sub_cancel] at had

/-- Coprime to 3, a common divisor also divides the signed constant for the exponent. -/
private theorem common_divisor_dvd_signed_constant {q b n d : ℕ}
    (hn : n + 3 = 2 * q ^ (b + 1)) (hdn : d ∣ n) (hds : d ∣ q + 3)
    (hc : d.Coprime 3) :
    (d : ℤ) ∣ 2 * (-3 : ℤ) ^ b + 1 := by
  have hdsInt : (d : ℤ) ∣ (q : ℤ) + 3 := by exact_mod_cast hds
  have hmodQ : (q : ℤ) ≡ -3 [ZMOD (d : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show (-3 : ℤ) - q = -((q : ℤ) + 3) by ring, Int.dvd_neg]
    exact hdsInt
  have hN : (n : ℤ) + 3 = 2 * (q : ℤ) ^ (b + 1) := by exact_mod_cast hn
  have hdnInt : (d : ℤ) ∣ (n : ℤ) := by exact_mod_cast hdn
  have hmodN : 0 ≡ 2 * (q : ℤ) ^ (b + 1) - 3 [ZMOD (d : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [sub_zero, ← hN, add_sub_cancel_right]
    exact hdnInt
  have hpow := ((Int.ModEq.refl (2 : ℤ)).mul (hmodQ.pow (b + 1))).sub
    (Int.ModEq.refl (3 : ℤ))
  have hneg := Int.modEq_iff_dvd.mp (hmodN.trans hpow)
  have hpos : (d : ℤ) ∣ 3 * (2 * (-3 : ℤ) ^ b + 1) := by
    have he : 2 * (-3 : ℤ) ^ (b + 1) - 3 - 0 = -(3 * (2 * (-3 : ℤ) ^ b + 1)) := by
      rw [pow_succ]
      ring
    rwa [he, Int.dvd_neg] at hneg
  exact hc.isCoprime.dvd_of_dvd_mul_left hpos

private theorem three_not_dvd {q b n : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (hn : n + 3 = 2 * q ^ (b + 1)) : ¬ 3 ∣ n := by
  intro hd
  have h := dvd_add hd (dvd_refl 3)
  rw [hn] at h
  have hp := (Nat.prime_three.dvd_mul.mp h).resolve_left (by decide : ¬ 3 ∣ 2)
  have hdq := Nat.prime_three.dvd_of_dvd_pow hp
  exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hdq).symm

/-- The stronger bound on the entire gcd of the residual integer and its totient. -/
private theorem gcd_bounds {q b n : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (hn : n + 3 = 2 * q ^ (b + 1)) (hphi : n.totient + 2 = Nat.totient (q ^ (b + 1))) :
    n.gcd n.totient ∣ q + 3 ∧ (n.gcd n.totient : ℤ) ∣ 2 * (-3 : ℤ) ^ b + 1 := by
  have hd := Nat.gcd_dvd_left n n.totient
  have hf := Nat.gcd_dvd_right n n.totient
  have hc : (n.gcd n.totient).Coprime 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr
      (fun h3 => three_not_dvd hq hq3 hn (h3.trans hd))).symm
  rw [Nat.totient_prime_pow_succ hq] at hphi
  have h := common_divisor_dvd_add_three hq.one_lt.le hn hphi hd hf
  exact ⟨h, common_divisor_dvd_signed_constant hn hd h hc⟩

/-- In the even-exponent case, both divisibility bounds can be written in naturals. -/
private theorem even_exponent_gcd {q b n : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (hb : Even b) (hb2 : 2 ≤ b)
    (hn : n + 3 = 2 * q ^ b) (hphi : n.totient + 2 = Nat.totient (q ^ b)) :
    n.gcd n.totient ∣ Nat.gcd (q + 3) (2 * 3 ^ (b - 1) - 1) := by
  have htail : b - 1 + 1 = b := Nat.sub_add_cancel (by omega)
  have hn' : n + 3 = 2 * q ^ (b - 1 + 1) := by simpa only [htail] using hn
  have hphi' : n.totient + 2 = Nat.totient (q ^ (b - 1 + 1)) := by
    simpa only [htail] using hphi
  obtain ⟨hfirst, hsecond⟩ := gcd_bounds hq hq3 hn' hphi'
  have ho : Odd (b - 1) := by
    obtain ⟨m, hm⟩ := hb
    exact ⟨m - 1, by omega⟩
  have hnon : 1 ≤ 2 * 3 ^ (b - 1) := by
    have hp := pow_pos (by decide : 0 < (3 : ℕ)) (b - 1)
    omega
  have hcast : 2 * (-3 : ℤ) ^ (b - 1) + 1 = -((2 * 3 ^ (b - 1) - 1 : ℕ) : ℤ) := by
    rw [ho.neg_pow]
    push_cast [hnon]
    ring
  rw [hcast, Int.dvd_neg] at hsecond
  exact Nat.dvd_gcd hfirst (by exact_mod_cast hsecond)

/-- The square case, where the common divisor divides five and the base plus three. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → q % 4 = 3 → q % 3 = 2 → 7 ≤ q →
  let N := 2 * q ^ 2 - 3
  N.gcd N.totient ∣ Nat.gcd (q + 3) 5 →
  N.totient + 2 ≠ Nat.totient (q ^ 2)

/-- Larger even exponents, with both constraints on the common divisor imposed. -/
def H2 : Prop := ∀ q b : ℕ, q.Prime → q % 4 = 3 → q % 3 = 2 → 7 ≤ q →
  Even b → 4 ≤ b →
  let N := 2 * q ^ b - 3
  N.gcd N.totient ∣ Nat.gcd (q + 3) (2 * 3 ^ (b - 1) - 1) →
  N.totient + 2 ≠ Nat.totient (q ^ b)

theorem main : H1 → H2 → OMA.R_oeis_a067843_R1_H2_R1.H3 := by
  intro h1 h2 q b hq hq4 hqmod3 hq7 hb hb2 heq
  have hqpow : q ≤ q ^ b := Nat.le_self_pow (by omega : b ≠ 0) q
  let N := 2 * q ^ b - 3
  have hN : N + 3 = 2 * q ^ b := Nat.sub_add_cancel (by omega)
  have hd := even_exponent_gcd hq (by omega : q ≠ 3) hb hb2 hN heq
  by_cases hs : b = 2
  · subst b
    exact h1 q hq hq4 hqmod3 hq7 hd heq
  · have hb4 : 4 ≤ b := by
      obtain ⟨m, hm⟩ := hb
      omega
    exact h2 q b hq hq4 hqmod3 hq7 hb hb4 hd heq

end OMA.R_oeis_a067843_R1_H2_R1_H3_R1
