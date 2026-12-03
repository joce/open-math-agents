import OMAStatements.S_oeis_a349931

namespace OMA.R_oeis_a349931_R2

/-- Any zero of the complementary Bell sequence lies in four classes modulo 156. -/
def H1 : Prop :=
  ∀ k : ℕ, (∑ j ∈ Finset.range (k+1), (-1 : ℤ)^j * (Nat.stirlingSecond k j : ℤ)) = 0 →
    k % 156 ∈ ({2, 74, 98, 110} : Finset ℕ)

/-- Ordered parity balance detects integers that are not squarefree. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    ({l : List ℕ | (∀ x ∈ l, 2 ≤ x) ∧ l.prod = n ∧ Even l.length}.ncard =
     {l : List ℕ | (∀ x ∈ l, 2 ≤ x) ∧ l.prod = n ∧ Odd l.length}.ncard ↔ ¬ Squarefree n)

/-- For a squarefree integer, unordered balance forces a complementary Bell zero. -/
def H3 : Prop :=
  ∀ n : ℕ, Squarefree n →
    {s : Multiset ℕ | (∀ x ∈ s, 2 ≤ x) ∧ s.prod = n ∧ Even (Multiset.card s)}.ncard =
    {s : Multiset ℕ | (∀ x ∈ s, 2 ≤ x) ∧ s.prod = n ∧ Odd (Multiset.card s)}.ncard →
    (∑ j ∈ Finset.range (n.primeFactors.card+1),
      (-1 : ℤ)^j * (Nat.stirlingSecond n.primeFactors.card j : ℤ)) = 0

/-- The part of Wilf's conjecture left after the congruence restriction. -/
def H4 : Prop :=
  ∀ k : ℕ, 2 < k → k % 156 ∈ ({2, 74, 98, 110} : Finset ℕ) →
    (∑ j ∈ Finset.range (k+1), (-1 : ℤ)^j * (Nat.stirlingSecond k j : ℤ)) ≠ 0

private theorem squarefree_of_distinct_primes {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) : Squarefree (p*q) := by
  have hcop : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr fun hd =>
      hpq (Nat.dvd_prime_two_le hq hp.two_le |>.mp hd)
  exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hq.squarefree⟩

private theorem distinct_primes_of_card_two {n : ℕ} (h : Squarefree n)
    (hc : n.primeFactors.card = 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p*q := by
  obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.mp hc
  have hp : p ∈ n.primeFactors := by simp [hs]
  have hq : q ∈ n.primeFactors := by simp [hs]
  refine ⟨p, q, Nat.prime_of_mem_primeFactors hp, Nat.prime_of_mem_primeFactors hq, hpq, ?_⟩
  simpa [hs, hpq] using (Nat.prod_primeFactors_of_squarefree h).symm

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a349931.main := by
  intro h1 h2 h3 h4
  let U (n : ℕ) (P : ℕ → Prop) :=
    {s : Multiset ℕ | (∀ x ∈ s, 2 ≤ x) ∧ s.prod = n ∧ P (Multiset.card s)}.ncard
  let O (n : ℕ) (P : ℕ → Prop) :=
    {l : List ℕ | (∀ x ∈ l, 2 ≤ x) ∧ l.prod = n ∧ P l.length}.ncard
  ext n
  change (0 < n ∧ U n Even = U n Odd ∧ O n Even = O n Odd) ↔
    (0 < n ∧ U n Even = U n Odd) ∧ ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p*q)
  constructor
  · rintro ⟨hn, hu, ho⟩
    refine ⟨⟨hn, hu⟩, ?_⟩
    rintro ⟨p, q, hp, hq, hpq, rfl⟩
    exact (h2 (p*q) hn).mp ho (squarefree_of_distinct_primes hp hq hpq)
  · rintro ⟨⟨hn, hu⟩, hnd⟩
    refine ⟨hn, hu, (h2 n hn).mpr ?_⟩
    intro hs
    have hz := h3 n hs hu
    have hr := h1 n.primeFactors.card hz
    have hc : n.primeFactors.card = 2 := by
      by_contra hne
      have hgt : 2 < n.primeFactors.card := by
        by_contra! hle
        rw [Nat.mod_eq_of_lt (show n.primeFactors.card < 156 by omega)] at hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        omega
      exact h4 _ hgt hr hz
    exact hnd (distinct_primes_of_card_two hs hc)

end OMA.R_oeis_a349931_R2

