import OMAReductions.R_Erdos364_erdos_364_R2
import Mathlib

/-! Coprime factors and local prime-square constraints for a powerful square-centered triple. -/

namespace OMA.R_Erdos364_erdos_364_R2_H2_R2

open OMA.R_Erdos364_erdos_364_R2

private theorem neighbors_iff_quartic {m : ℕ} (hm : 2 ≤ m) (he : m % 2 = 0) :
    (Nat.Powerful (m ^ 2 - 1) ∧ Nat.Powerful (m ^ 2 + 1)) ↔
      Nat.Powerful (m ^ 4 - 1) := by
  have hsq : 1 ≤ m ^ 2 := by
    exact Nat.one_le_pow _ _ (by omega)
  have hsqAdd : m ^ 2 - 1 + 1 = m ^ 2 := Nat.sub_add_cancel hsq
  have hs : m ^ 2 % 2 = 0 := by rw [Nat.pow_mod, he]
  have ha : (m ^ 2 - 1) % 2 = 1 := by omega
  have hu : m ^ 2 - 1 + 2 = m ^ 2 + 1 := by omega
  have hc : Nat.Coprime (m ^ 2 - 1) (m ^ 2 + 1) := by
    rw [← hu]
    exact coprime_add_two_of_odd ha
  have hprod : (m ^ 2 - 1) * (m ^ 2 + 1) + 1 = m ^ 4 := by
    have hp : ((m ^ 2 - 1) + 1) ^ 2 = (m ^ 2 - 1) * ((m ^ 2 - 1) + 2) + 1 := by ring
    rw [hsqAdd, hu] at hp
    calc
      (m ^ 2 - 1) * (m ^ 2 + 1) + 1 = (m ^ 2) ^ 2 := hp.symm
      _ = m ^ 4 := by ring
  rw [← hprod, Nat.add_sub_cancel]
  exact (full_mul_iff_of_coprime (by omega) (by omega) hc).symm

private theorem predecessor_iff_factors {m : ℕ} (hm : 2 ≤ m) (he : m % 2 = 0) :
    Nat.Powerful (m ^ 2 - 1) ↔ Nat.Powerful (m - 1) ∧ Nat.Powerful (m + 1) := by
  have ha : m - 1 + 1 = m := by omega
  have hb : m - 1 + 2 = m + 1 := by omega
  have hc : Nat.Coprime (m - 1) (m + 1) := by
    rw [← hb]
    exact coprime_add_two_of_odd (by omega)
  have hp : m ^ 2 = (m - 1) * (m + 1) + 1 := by
    calc
      m ^ 2 = (m - 1 + 1) ^ 2 := by rw [ha]
      _ = (m - 1) * (m - 1 + 2) + 1 := by ring
      _ = (m - 1) * (m + 1) + 1 := by rw [hb]
  rw [hp, Nat.add_sub_cancel]
  exact full_mul_iff_of_coprime (by omega) (by omega) hc

private theorem prime_square_sieve {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (hpow : Nat.Powerful (m ^ 4 - 1)) (hmod : m ^ 4 % p = 1) :
    m ^ 4 % p ^ 2 = 1 := by
  have hm4 : 1 < m ^ 4 := one_lt_pow₀ (by omega) (by decide)
  have hle : 1 ≤ m ^ 4 := hm4.le
  have hmodEq : 1 ≡ m ^ 4 [MOD p] := by
    change 1 % p = m ^ 4 % p
    rw [Nat.mod_eq_of_lt hp.one_lt, hmod]
  have hdvd := (Nat.modEq_iff_dvd' hle).mp hmodEq
  have hsq := hpow p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩)
  have hsqEq := (Nat.modEq_iff_dvd' hle).mpr hsq
  have hplt : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
  change 1 % p ^ 2 = m ^ 4 % p ^ 2 at hsqEq
  rw [Nat.mod_eq_of_lt hplt] at hsqEq
  exact hsqEq.symm

private theorem five_sieve {m : ℕ} (hm : 2 ≤ m) (hpow : Nat.Powerful (m ^ 4 - 1)) :
    m % 5 = 0 ∨ m % 25 = 1 ∨ m % 25 = 7 ∨ m % 25 = 18 ∨ m % 25 = 24 := by
  have table : ∀ a : Fin 25, a.val ^ 4 % 5 = 1 → a.val ^ 4 % 25 = 1 →
      a.val = 1 ∨ a.val = 7 ∨ a.val = 18 ∨ a.val = 24 := by decide
  have table5 : ∀ a : Fin 5, a.val ≠ 0 → a.val ^ 4 % 5 = 1 := by decide
  by_cases hzero : m % 5 = 0
  · exact Or.inl hzero
  have h5 : m ^ 4 % 5 = 1 := by
    rw [Nat.pow_mod]
    exact table5 ⟨m % 5, Nat.mod_lt _ (by decide)⟩ hzero
  have h25 := prime_square_sieve hm (by decide : Nat.Prime 5) hpow h5
  have hr5 : (m % 25) ^ 4 % 5 = 1 := by
    rw [Nat.pow_mod, Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 25), ← Nat.pow_mod]
    exact h5
  have hr25 : (m % 25) ^ 4 % 25 = 1 := (Nat.pow_mod m 4 25).symm.trans h25
  exact Or.inr (table ⟨m % 25, Nat.mod_lt _ (by decide)⟩ hr5 hr25)

private theorem prod_pow_mod4_one (e : ℕ → ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p ^ e p % 4 = 1) :
    (∏ p ∈ s, p ^ e p) % 4 = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Nat.mul_mod, hs p (Finset.mem_insert_self p s),
      ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))]

private theorem cube_factor_three_mod4 {a : ℕ} (hpow : Nat.Powerful a) (hmod : a % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ^ 3 ∣ a := by
  classical
  by_contra! hh
  have ha : a ≠ 0 := by omega
  have hall : ∀ p ∈ a.primeFactors, p ^ a.factorization p % 4 = 1 := by
    intro p hp
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    have hpodd : p % 2 = 1 := by
      by_contra h
      have htwo : 2 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have heven := Nat.dvd_iff_mod_eq_zero.mp (htwo.trans hdiv)
      omega
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3
    · rw [Nat.pow_mod, hp1, one_pow]
      decide
    · have hge := (hprime.pow_dvd_iff_le_factorization ha).mp (hpow p hp)
      have hlt : ¬ 3 ≤ a.factorization p := fun h =>
        hh p hprime hp3 ((hprime.pow_dvd_iff_le_factorization ha).mpr h)
      have hval : a.factorization p = 2 := by omega
      rw [hval, Nat.pow_mod, hp3]
  have hexp : (∏ p ∈ a.primeFactors, p ^ a.factorization p) = a := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      (Nat.prod_factorization_pow_eq_self ha)
  have h := prod_pow_mod4_one a.factorization a.primeFactors hall
  rw [hexp] at h
  omega

private theorem forced_adjacent_cubes {m : ℕ} (hm : 2 ≤ m) (he : m % 2 = 0)
    (hpow : Nat.Powerful (m ^ 4 - 1)) :
    (m % 4 = 0 ∧ ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ^ 3 ∣ m - 1) ∨
    (m % 4 = 2 ∧ ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ^ 3 ∣ m + 1) := by
  have hpred := ((neighbors_iff_quartic hm he).mpr hpow).1
  have hfac := (predecessor_iff_factors hm he).mp hpred
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 2) with h | h
  · exact Or.inl ⟨h, cube_factor_three_mod4 hfac.1 (by omega)⟩
  · exact Or.inr ⟨h, cube_factor_three_mod4 hfac.2 (by omega)⟩

/-- If the prime cube on the neighbor congruent to three modulo four is `3^3`,
that neighbor belongs to its matching class modulo 27. -/
def H1 : Prop :=
  ∀ m : ℕ, 26 ≤ m →
    ((m ^ 2 - 1) % 36 = 7 ∨ (m ^ 2 - 1) % 36 = 27 ∨ (m ^ 2 - 1) % 36 = 35) →
    ¬ Nat.Powerful m → Nat.Powerful (m - 1) → Nat.Powerful (m + 1) →
    (m % 5 = 0 ∨ m % 25 = 1 ∨ m % 25 = 7 ∨ m % 25 = 18 ∨ m % 25 = 24) →
    (m ^ 4 % 7 = 1 → m ^ 4 % 49 = 1) →
    (m ^ 4 % 11 = 1 → m ^ 4 % 121 = 1) →
    ((m % 4 = 0 ∧ m % 27 = 1) ∨ (m % 4 = 2 ∧ m % 27 = 26)) →
    ¬ Nat.Powerful (m ^ 2 + 1)

/-- Otherwise a prime congruent to three modulo four and at least seven
has its cube dividing the neighbor congruent to three modulo four. -/
def H2 : Prop :=
  ∀ m : ℕ, 342 ≤ m →
    ((m ^ 2 - 1) % 36 = 7 ∨ (m ^ 2 - 1) % 36 = 27 ∨ (m ^ 2 - 1) % 36 = 35) →
    ¬ Nat.Powerful m → Nat.Powerful (m - 1) → Nat.Powerful (m + 1) →
    (m % 5 = 0 ∨ m % 25 = 1 ∨ m % 25 = 7 ∨ m % 25 = 18 ∨ m % 25 = 24) →
    (m ^ 4 % 7 = 1 → m ^ 4 % 49 = 1) →
    (m ^ 4 % 11 = 1 → m ^ 4 % 121 = 1) →
    ¬ ((m % 4 = 0 ∧ m % 27 = 1) ∨ (m % 4 = 2 ∧ m % 27 = 26)) →
    (∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p % 4 = 3 ∧
      ((m % 4 = 0 ∧ p ^ 3 ∣ m - 1) ∨ (m % 4 = 2 ∧ p ^ 3 ∣ m + 1))) →
    ¬ Nat.Powerful (m ^ 2 + 1)

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_R2.H2 := by
  intro h3 hlarge n m hres hs hn htriple
  obtain ⟨hlo, _, hhi⟩ := htriple
  have he : m % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp
    (Nat.prime_two.dvd_of_dvd_pow (by
      rw [← hs]
      exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)))
  have hm : 2 ≤ m := by
    by_contra! hh
    have hz : m = 0 := by omega
    simp [hz] at hs
  have hmlo : m ^ 2 - 1 = n := by omega
  have hmhi : m ^ 2 + 1 = n + 2 := by omega
  rw [← hmlo] at hlo hres
  rw [← hmhi] at hhi
  have hquartic := (neighbors_iff_quartic hm he).mp ⟨hlo, hhi⟩
  have hfac := (predecessor_iff_factors hm he).mp hlo
  have hs5 := five_sieve hm hquartic
  have hs7 := prime_square_sieve hm (by decide : Nat.Prime 7) hquartic
  have hs11 := prime_square_sieve hm (by decide : Nat.Prime 11) hquartic
  by_cases hlane : (m % 4 = 0 ∧ m % 27 = 1) ∨ (m % 4 = 2 ∧ m % 27 = 26)
  · have h26 : 26 ≤ m := by rcases hlane <;> omega
    exact h3 m h26 hres hn hfac.1 hfac.2 hs5 hs7 hs11 hlane hhi
  rcases forced_adjacent_cubes hm he hquartic with ⟨h4, p, hp, hpm, hd⟩ | ⟨h4, p, hp, hpm, hd⟩
  · have hp3 : p ≠ 3 := by
      rintro rfl
      have hd27 := Nat.dvd_iff_mod_eq_zero.mp hd
      exact hlane (Or.inl ⟨h4, by omega⟩)
    have hpg : 7 ≤ p := by omega
    have hpw := Nat.pow_le_pow_left hpg 3
    have hh := Nat.le_of_dvd (by omega : 0 < m - 1) hd
    exact hlarge m (by omega) hres hn hfac.1 hfac.2 hs5 hs7 hs11 hlane
      ⟨p, hp, hpg, hpm, Or.inl ⟨h4, hd⟩⟩ hhi
  · have hp3 : p ≠ 3 := by
      rintro rfl
      have hd27 := Nat.dvd_iff_mod_eq_zero.mp hd
      exact hlane (Or.inr ⟨h4, by omega⟩)
    have hpg : 7 ≤ p := by omega
    have hpw := Nat.pow_le_pow_left hpg 3
    have hh := Nat.le_of_dvd (by omega : 0 < m + 1) hd
    exact hlarge m (by omega) hres hn hfac.1 hfac.2 hs5 hs7 hs11 hlane
      ⟨p, hp, hpg, hpm, Or.inr ⟨h4, hd⟩⟩ hhi

end OMA.R_Erdos364_erdos_364_R2_H2_R2
