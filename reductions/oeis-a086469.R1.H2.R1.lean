import OMAReductions.R_oeis_a086469_R1

/-!
Murthy's prime-signature sum above the cofactor's exponent cap has a
forced prime-power representative in each new layer. The resulting
affine identity recovers the last exponent from the truncated and
cofactor sums, leaving separate tied-maximum and single-candidate cases.

Uses the prime-layer and representative lemmas in @Mapika's merged R1,
lefttosolve2/open-math-agents#57642.
-/

open Finset OMA.S_oeis_a086469

namespace OMA.R_oeis_a086469_R1_H2_R1

private theorem representative_le {n d : ℕ} {s : Multiset ℕ}
    (hd : d ∈ n.divisors) (hs : primeSignature d = s) : (sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) ≤ d :=
  Nat.sInf_le ⟨hd,hs⟩

private theorem signature_split {p m b d : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hd : d ∈ (p^b*m).divisors) :
    ∃ j ≤ b, ∃ r ∈ m.divisors, d = p^j*r := by
  obtain ⟨u,r,hu,hr,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
  exact ⟨j,hj,r,Nat.mem_divisors.mpr ⟨hr,hm⟩,rfl⟩

private theorem layered_divisor {p m b j r : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hj : j ≤ b) (hr : r ∈ m.divisors) : p^j*r ∈ (p^b*m).divisors :=
  Nat.mem_divisors.mpr ⟨mul_dvd_mul (pow_dvd_pow p hj) (Nat.mem_divisors.mp hr).1,
    mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm⟩

private theorem layered_signature {p m j r : ℕ} (hp : p.Prime) (hpm : ¬p ∣ m)
    (hr : r ∈ m.divisors) (hj : j ≠ 0) :
    primeSignature (p^j*r) = j ::ₘ primeSignature r :=
  Murthy.sig_primeLayer hp (Nat.pos_of_mem_divisors hr).ne' hj
    (fun hpr => hpm (hpr.trans (Nat.mem_divisors.mp hr).1))

private theorem cofactor_exponent_missing {m b r : ℕ} (hm : m ≠ 0)
    (hcap : ∀ q, m.factorization q ≤ b) (hr : r ∈ m.divisors) :
    b+1 ∉ primeSignature r := by
  intro h
  obtain ⟨q, _, hq⟩ := Multiset.mem_map.mp h
  have hle := (Nat.factorization_le_iff_dvd (Nat.pos_of_mem_divisors hr).ne' hm).mpr
    (Nat.mem_divisors.mp hr).1 q
  have := hcap q
  omega

private theorem previous_exponent_missing {p m b : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hpm : ¬p ∣ m) (hcap : ∀ q, m.factorization q ≤ b)
    {d : ℕ} (hd : d ∈ (p^b*m).divisors) : b+1 ∉ primeSignature d := by
  obtain ⟨j,hj,r,hr,rfl⟩ := signature_split hp hm hd
  by_cases hj0 : j = 0
  · simpa [hj0] using cofactor_exponent_missing hm hcap hr
  rw [layered_signature hp hpm hr hj0, Multiset.mem_cons]
  exact fun h => h.elim (by omega) (cofactor_exponent_missing hm hcap hr)

private theorem high_layer {p m b : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hpm : ¬p ∣ m) :
    ((p^(b+1)*m).divisors.image primeSignature) =
      ((p^b*m).divisors.image primeSignature) ∪ ((m.divisors.image primeSignature)).image (Multiset.cons (b+1)) := by
  ext s
  simp only [mem_union]
  constructor
  · intro hs
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
    obtain ⟨j,hj,r,hr,rfl⟩ := signature_split hp hm hd
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact Or.inl (mem_image_of_mem _ (layered_divisor hp hm (by omega) hr))
    · exact Or.inr (mem_image.mpr ⟨primeSignature r,mem_image_of_mem _ hr,
        (layered_signature hp hpm hr (by omega)).symm⟩)
  · rintro (hs | hs)
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
      obtain ⟨j,hj,r,hr,rfl⟩ := signature_split hp hm hd
      exact mem_image_of_mem _ (layered_divisor hp hm (by omega) hr)
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
      obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨p^(b+1)*r, layered_divisor hp hm le_rfl hr,
        layered_signature hp hpm hr (by omega)⟩

private theorem old_high_layer_disjoint {p m b : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hpm : ¬p ∣ m) (hcap : ∀ q, m.factorization q ≤ b) :
    Disjoint (((p^b*m).divisors.image primeSignature)) (((m.divisors.image primeSignature)).image (Multiset.cons (b+1))) := by
  apply disjoint_left.mpr
  intro s hs ht
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
  obtain ⟨t,_,he⟩ := mem_image.mp ht
  exact previous_exponent_missing hp hm hpm hcap hd (he ▸ Multiset.mem_cons_self _ _)

private theorem rep_old_unchanged {p m b : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hpm : ¬p ∣ m) (hcap : ∀ q, m.factorization q ≤ b)
    {s : Multiset ℕ} (hs : s ∈ ((p^b*m).divisors.image primeSignature)) :
    (sInf {d : ℕ | d ∈ (p^(b+1)*m).divisors ∧ primeSignature d = s}) = (sInf {d : ℕ | d ∈ (p^b*m).divisors ∧ primeSignature d = s}) := by
  have hs' : s ∈ ((p^(b+1)*m).divisors.image primeSignature) := by
    rw [high_layer hp hm hpm]
    exact mem_union_left _ hs
  obtain ⟨hd, he⟩ := Murthy.rep_mem hs
  obtain ⟨hd', he'⟩ := Murthy.rep_mem hs'
  change (sInf {d : ℕ | d ∈ (p^b*m).divisors ∧ primeSignature d = s}) ∈ _ at hd
  change primeSignature ((sInf {d : ℕ | d ∈ (p^b*m).divisors ∧ primeSignature d = s})) = s at he
  change (sInf {d : ℕ | d ∈ (p^(b+1)*m).divisors ∧ primeSignature d = s}) ∈ _ at hd'
  change primeSignature ((sInf {d : ℕ | d ∈ (p^(b+1)*m).divisors ∧ primeSignature d = s})) = s at he'
  apply le_antisymm
  · obtain ⟨j,hj,r,hr,hdr⟩ := signature_split hp hm hd
    have hdiv : (sInf {d : ℕ | d ∈ (p^b*m).divisors ∧ primeSignature d = s}) ∈ (p^(b+1)*m).divisors :=
      hdr ▸ layered_divisor hp hm (by omega) hr
    exact representative_le hdiv he
  · obtain ⟨j,hj,r,hr,hdr⟩ := signature_split hp hm hd'
    have hsmall : j ≤ b := by
      by_contra! h
      have hjb : j = b+1 := by omega
      have hskip : b+1 ∉ s := he ▸ previous_exponent_missing hp hm hpm hcap hd
      rw [← he', hdr, hjb, layered_signature hp hpm hr (by omega)] at hskip
      exact hskip (Multiset.mem_cons_self _ _)
    have hdiv : (sInf {d : ℕ | d ∈ (p^(b+1)*m).divisors ∧ primeSignature d = s}) ∈ (p^b*m).divisors :=
      hdr ▸ layered_divisor hp hm hsmall hr
    exact representative_le hdiv he'

private theorem rep_high_layer {p m b : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hpm : ¬p ∣ m) (hcap : ∀ q, m.factorization q ≤ b)
    {s : Multiset ℕ} (hs : s ∈ (m.divisors.image primeSignature)) :
    (sInf {d : ℕ | d ∈ (p^(b+1)*m).divisors ∧ primeSignature d = (b+1) ::ₘ s}) = p^(b+1)*(sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}) := by
  have hs' : (b+1) ::ₘ s ∈ ((p^(b+1)*m).divisors.image primeSignature) := by
    rw [high_layer hp hm hpm]
    exact mem_union_right _ (mem_image_of_mem _ hs)
  obtain ⟨hd,he⟩ := Murthy.rep_mem hs
  obtain ⟨hd',he'⟩ := Murthy.rep_mem hs'
  change (sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}) ∈ _ at hd
  change primeSignature ((sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s})) = s at he
  change (sInf {d : ℕ | d ∈ (p^(b+1)*m).divisors ∧ primeSignature d = (b+1) ::ₘ s}) ∈ _ at hd'
  change primeSignature ((sInf {d : ℕ | d ∈ (p^(b+1)*m).divisors ∧ primeSignature d = (b+1) ::ₘ s})) = (b+1) ::ₘ s at he'
  apply le_antisymm
  · exact representative_le (layered_divisor hp hm le_rfl hd)
      ((layered_signature hp hpm hd (by omega : b+1 ≠ 0)).trans (congrArg _ he))
  · obtain ⟨j,hj,r,hr,hdr⟩ := signature_split hp hm hd'
    have hjb : j = b+1 := by
      by_contra h
      have hskip := previous_exponent_missing hp hm hpm hcap
        (layered_divisor hp hm (by omega : j ≤ b) hr)
      rw [← hdr, he'] at hskip
      exact hskip (Multiset.mem_cons_self _ _)
    subst j
    rw [hdr, layered_signature hp hpm hr (by omega), Multiset.cons_inj_right] at he'
    rw [hdr]
    exact Nat.mul_le_mul_left _ (representative_le hr he')

/-- Once the exponent exceeds the cofactor's exponent cap, the entire new
layer has the new exponent and every representative is forced to use p. -/
theorem psigma_add_high_exponent {p m b : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hpm : ¬p ∣ m) (hcap : ∀ q, m.factorization q ≤ b) :
    psigma (p^(b+1)*m) = psigma (p^b*m) + p^(b+1)*psigma m := by
  change ∑ s ∈ ((p^(b+1)*m).divisors.image primeSignature), (sInf {d : ℕ | d ∈ (p^(b+1)*m).divisors ∧ primeSignature d = s}) = _
  rw [high_layer hp hm hpm, sum_union (old_high_layer_disjoint hp hm hpm hcap)]
  congr 1
  · exact sum_congr rfl (fun _ hs => rep_old_unchanged hp hm hpm hcap hs)
  rw [sum_image (fun _ _ _ _ h => (Multiset.cons_inj_right _).mp h)]
  change ∑ s ∈ (m.divisors.image primeSignature), (sInf {d : ℕ | d ∈ (p^(b+1)*m).divisors ∧ primeSignature d = (b+1) ::ₘ s}) =
    p^(b+1) * ∑ s ∈ (m.divisors.image primeSignature), (sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s})
  rw [mul_sum]
  exact sum_congr rfl (fun _ hs => rep_high_layer hp hm hpm hcap hs)

/-- The sum above the cap is an affine function of the last prime power. -/
theorem psigma_affine_above_cap {p m a : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hpm : ¬p ∣ m) (hcap : ∀ q, m.factorization q ≤ a) (k : ℕ) :
    ((p : ℤ)-1) * (psigma (p^(a+k)*m) : ℤ) =
      ((p : ℤ)-1) * (psigma (p^a*m) : ℤ) -
        (p : ℤ)^(a+1) * (psigma m : ℤ) + (p : ℤ)^(a+k+1) * (psigma m : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, psigma_add_high_exponent hp hm hpm (fun q => (hcap q).trans (by omega)),
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, mul_add, ih, pow_succ (p : ℤ) (a+k+1)]
    ring

/-- A perfect value must satisfy the resulting one-variable linear equation
in the final prime power. -/
theorem perfect_above_cap_equation {p m a k : ℕ}
    (hp : p.Prime) (hm : m ≠ 0) (hpm : ¬p ∣ m) (hcap : ∀ q, m.factorization q ≤ a)
    (hperfect : psigma (p^(a+k)*m) = 2*(p^(a+k)*m)) :
    (p : ℤ)^(a+k) * (2*((p : ℤ)-1)*(m : ℤ) - (p : ℤ)*(psigma m : ℤ)) =
      ((p : ℤ)-1)*(psigma (p^a*m) : ℤ) - (p : ℤ)^(a+1)*(psigma m : ℤ) := by
  have h := psigma_affine_above_cap hp hm hpm hcap k
  rw [hperfect] at h
  push_cast at h
  rw [pow_succ (p : ℤ) (a+k)] at h
  linear_combination h


private theorem odd_coefficient_not_dvd {p m : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hpm : ¬p ∣ m) :
    ¬(p : ℤ) ∣ 2*((p : ℤ)-1)*(m : ℤ) - (p : ℤ)*(psigma m : ℤ) := by
  intro h
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpm' : ¬ (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hpm
  have hdiv := dvd_add h (dvd_mul_right (p : ℤ) (psigma m : ℤ))
  rw [sub_add_cancel] at hdiv
  have hdiv' : (p : ℤ) ∣ 2*((p : ℤ)-1) := (hpi.dvd_mul.mp hdiv).resolve_right hpm'
  have hskip : ¬ (p : ℤ) ∣ (p : ℤ)-1 := by
    intro hb
    have hone : (p : ℤ) ∣ (1 : ℤ) := by
      simpa only [sub_sub_cancel] using dvd_sub (dvd_refl (p : ℤ)) hb
    exact hpi.not_isUnit (isUnit_of_dvd_one hone)
  have htwo : (p : ℤ) ∣ (2 : ℤ) := (hpi.dvd_mul.mp hdiv').resolve_right hskip
  have htwo' : p ∣ 2 := by exact_mod_cast htwo
  exact hodd (((Nat.dvd_prime Nat.prime_two).mp htwo').resolve_left hp.ne_one)

/-- For an odd prime, the candidate exponent is exactly the p-adic valuation
of the fixed integer from the truncated and cofactor sums. -/
theorem perfect_exponent_certificate {p m a k : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hm : m ≠ 0) (hpm : ¬p ∣ m) (hcap : ∀ q, m.factorization q ≤ a)
    (hperfect : psigma (p^(a+k)*m) = 2*(p^(a+k)*m)) :
    let B := ((p : ℤ)-1)*(psigma (p^a*m) : ℤ) - (p : ℤ)^(a+1)*(psigma m : ℤ)
    (p : ℤ)^(a+k) ∣ B ∧ ¬(p : ℤ)^(a+k+1) ∣ B := by
  dsimp only
  rw [← perfect_above_cap_equation hp hm hpm hcap hperfect]
  refine ⟨dvd_mul_right _ _, ?_⟩
  rw [pow_succ]
  rintro ⟨u, hu⟩
  apply odd_coefficient_not_dvd hp hodd hpm
  refine ⟨u, mul_left_cancel₀ (a := (p : ℤ)^(a+k)) ?_ ?_⟩
  · exact pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  · simpa only [mul_assoc] using hu



/-- The remaining multiplicity patterns with a tied largest prime exponent. -/
def H1 : Prop := ∀ n : ℕ,
    (∀ (q m : ℕ), q.Prime → 0 < m → (∀ p ∈ m.primeFactors, p < q) → q*m = n →
      let full := (m.divisors.image primeSignature).filter (fun s => s.card = m.primeFactors.card)
      let G := ∑ s ∈ full, sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}
      m * (psigma m / (2*m-G)) = n) →
    1 < n → 3 ≤ n.primeFactors.card → 2 ≤ n.factorization n.minFac →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ n.factorization n.minFac < n.factorization r) →
    (¬∃ p ∈ n.primeFactors,
      ∀ q ∈ n.primeFactors, q ≠ p → n.factorization q < n.factorization p) →
    psigma n ≠ 2*n

/-- For an odd prime with a strictly largest exponent, rule out the single
exponent recovered from the truncated and cofactor sums. -/
def H2 : Prop := ∀ p m : ℕ, p.Prime → p ≠ 2 → 0 < m → ¬p ∣ m →
    let a := m.primeFactors.sup m.factorization
    let B := ((p : ℤ)-1)*(psigma (p^a*m) : ℤ) - (p : ℤ)^(a+1)*(psigma m : ℤ)
    let b := B.natAbs.factorization p
    let n := p^b*m
    a < b →
    (∀ (q M : ℕ), q.Prime → 0 < M → (∀ r ∈ M.primeFactors, r < q) → q*M = n →
      let full := (M.divisors.image primeSignature).filter (fun s => s.card = M.primeFactors.card)
      let G := ∑ s ∈ full, sInf {d : ℕ | d ∈ M.divisors ∧ primeSignature d = s}
      M * (psigma M / (2*M-G)) = n) →
    1 < n → 3 ≤ n.primeFactors.card → 2 ≤ n.factorization n.minFac →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ n.factorization n.minFac < n.factorization r) →
    B ≠ (p : ℤ)^b * (2*((p : ℤ)-1)*(m : ℤ) - (p : ℤ)*(psigma m : ℤ))

private theorem factorization_of_exact_dvd {p b : ℕ} (hp : p.Prime) {B : ℤ}
    (h : (p : ℤ)^b ∣ B) (hn : ¬(p : ℤ)^(b+1) ∣ B) :
    B.natAbs.factorization p = b := by
  have hB : B ≠ 0 := fun hz => hn (hz.symm ▸ dvd_zero _)
  have hBabs : B.natAbs ≠ 0 := by simpa using hB
  have habs (i : ℕ) : p^i ∣ B.natAbs ↔ (p : ℤ)^i ∣ B := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
  have hl := (hp.pow_dvd_iff_le_factorization hBabs).mp ((habs b).mpr h)
  have hu : ¬b+1 ≤ B.natAbs.factorization p :=
    fun hle => hn ((habs (b+1)).mp ((hp.pow_dvd_iff_le_factorization hBabs).mpr hle))
  omega

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a086469_R1.H2 := by
  intro hTie hSingle n helig hn hcard hmin hgreater hperfect
  by_cases hUnique : ∃ p ∈ n.primeFactors,
      ∀ q ∈ n.primeFactors, q ≠ p → n.factorization q < n.factorization p
  · obtain ⟨p, hpMem, hpMax⟩ := hUnique
    obtain ⟨hp,hpd,hn0⟩ := Nat.mem_primeFactors.mp hpMem
    have hodd : p ≠ 2 := by
      intro he
      have hminPrime : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hminEq : n.minFac = p := le_antisymm (Nat.minFac_le_of_dvd hp.two_le hpd) (by
        rw [he]; exact hminPrime.two_le)
      obtain ⟨q,hq,hqd,hgt⟩ := hgreater
      have hqp : q ≠ p := by
        intro heq
        rw [hminEq,heq] at hgt
        exact (lt_irrefl _ hgt)
      exact (not_lt_of_ge (hpMax q (Nat.mem_primeFactors.mpr ⟨hq,hqd,hn0⟩) hqp).le)
        (hminEq ▸ hgt)
    obtain ⟨b,m,hpm,hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.ne_one
    have hm : m ≠ 0 := by rintro rfl; simp_all
    have hmfact : n.factorization = Finsupp.single p b + m.factorization := by
      rw [hnm, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm, hp.factorization_pow]
    have hb : n.factorization p = b := by
      simp [hmfact, Nat.factorization_eq_zero_of_not_dvd hpm]
    let a := m.primeFactors.sup m.factorization
    have hbound (q : ℕ) : m.factorization q ≤ a := by
      by_cases hq : q ∈ m.primeFactors
      · exact Finset.le_sup hq
      · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hq
        simp [hq]
    have hab : a < b := by
      have hb0 : 0 < b := hb ▸ hp.factorization_pos_of_dvd hn0 hpd
      apply (Finset.sup_lt_iff hb0).mpr
      intro q hqMem
      obtain ⟨hq,hqd,_⟩ := Nat.mem_primeFactors.mp hqMem
      have hqn : q ∣ n := hqd.trans (hnm.symm ▸ dvd_mul_left m (p^b))
      have hqp : q ≠ p := fun he => hpm (he ▸ hqd)
      have hlt := hpMax q (Nat.mem_primeFactors.mpr ⟨hq,hqn,hn0⟩) hqp
      rw [hb] at hlt
      simpa [hmfact, Finsupp.single_eq_of_ne hqp] using hlt
    have hsum : a+(b-a)=b := Nat.add_sub_of_le hab.le
    have hcur : psigma (p^(a+(b-a))*m) = 2*(p^(a+(b-a))*m) := by
      rw [hsum, ← hnm]
      exact hperfect
    let B := ((p : ℤ)-1)*(psigma (p^a*m) : ℤ) - (p : ℤ)^(a+1)*(psigma m : ℤ)
    have hcert : (p : ℤ)^b ∣ B ∧ ¬(p : ℤ)^(b+1) ∣ B := by
      simpa only [hsum, B] using perfect_exponent_certificate hp hodd hm hpm hbound hcur
    have hRecovered : B.natAbs.factorization p = b :=
      factorization_of_exact_dvd hp hcert.1 hcert.2
    have hSelected : p^B.natAbs.factorization p*m = n := hRecovered ▸ hnm.symm
    have hnonEq := hSingle p m hp hodd (Nat.pos_of_ne_zero hm) hpm
    have hab' : a < B.natAbs.factorization p := by rwa [hRecovered]
    specialize hnonEq hab'
    change (∀ (q M : ℕ), q.Prime → 0 < M → (∀ r ∈ M.primeFactors, r < q) →
        q*M = p^B.natAbs.factorization p*m →
        let full := (M.divisors.image primeSignature).filter (fun s => s.card = M.primeFactors.card)
        let G := ∑ s ∈ full, sInf {d : ℕ | d ∈ M.divisors ∧ primeSignature d = s}
        M * (psigma M / (2*M-G)) = p^B.natAbs.factorization p*m) → _ at hnonEq
    dsimp only at hnonEq
    rw [hSelected] at hnonEq
    apply hnonEq helig hn hcard hmin hgreater
    rw [hRecovered]
    simpa only [hsum, B] using (perfect_above_cap_equation hp hm hpm hbound hcur).symm
  · exact hTie n helig hn hcard hmin hgreater hUnique hperfect


end OMA.R_oeis_a086469_R1_H2_R1