import OMAReductions.R_oeis_a180493_R1

/-!
# The first 1000 prime indices of A180493

Credit: @joce

For primes below 1001, the certificate checks literal factorial divisibility.
For the larger prime values needed here, a prime in the same class modulo 60
gives more copies of that prime in the remainder product than in the factorial.
The rank bound uses an independently checked prime count below 8000.

Earlier finite approaches: @ehsanmok (PR #144756) and @KarimElgazaar (desk note #1031889).
-/

open Finset OMA.S_oeis_a180493

namespace A180493FiniteCertificate

def remainderProduct (p : ℕ) : ℕ := ∏ j ∈ Finset.Ico 2 p, p % j

def quotientPairs (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 17).product (Finset.Icc 1 33)).filter
    fun x => x.2 ∣ 60 ∧ x.2 ∣ x.1 - 1 ∧ (x.2 + 1) * x.1 ≤ k

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem enough_pairs : ∀ k : Fin 35, 6 ≤ k.val → k.val < (quotientPairs k.val).card := by
  decide +kernel

private def modulusIndex (p ell : ℕ) (x : ℕ × ℕ) : ℕ := (p - x.1 * ell) / x.2

private theorem selected_modulus {p ell : ℕ} (hpos : 0 < ell)
    (hmod : Nat.ModEq 60 p ell) (hrem : 0 < p % ell) {x : ℕ × ℕ}
    (hx : x ∈ quotientPairs (p / ell)) :
    modulusIndex p ell x ∈ Finset.Ico 2 p ∧
      p % modulusIndex p ell x = x.1 * ell ∧
      x.2 * modulusIndex p ell x + x.1 * ell = p := by
  have hsplit := Finset.mem_filter.mp hx
  obtain ⟨hmemT, hmemD⟩ := Finset.mem_product.mp hsplit.1
  obtain ⟨hd60, hdT, hlimit⟩ := hsplit.2
  have ht : 1 ≤ x.1 := (Finset.mem_Icc.mp hmemT).1
  have hd : 1 ≤ x.2 := (Finset.mem_Icc.mp hmemD).1
  have htell : 0 < x.1 * ell := Nat.mul_pos (by omega) hpos
  have hsize : x.2 * (x.1 * ell) + x.1 * ell < p := by
    have hdiv := Nat.mod_add_div p ell
    calc
      _ = (x.2 + 1) * x.1 * ell := by ring
      _ ≤ (p / ell) * ell := Nat.mul_le_mul_right ell hlimit
      _ < p := by
        rw [mul_comm (p / ell) ell]
        omega
  have htP : x.1 * ell ≤ p := by omega
  have hcongP : Nat.ModEq x.2 p ell := Nat.ModEq.of_dvd hd60 hmod
  have hcongT : Nat.ModEq x.2 (x.1 * ell) ell := by
    obtain ⟨w, hw⟩ := hdT
    have htEq : x.1 = x.2 * w + 1 := by omega
    change (x.1 * ell) % x.2 = ell % x.2
    rw [htEq, add_mul, mul_assoc, one_mul]
    simp [Nat.add_mod]
  have hdvd : x.2 ∣ p - x.1 * ell :=
    (Nat.modEq_iff_dvd' htP).mp (hcongT.trans hcongP.symm)
  let j := modulusIndex p ell x
  have hj : x.2 * j = p - x.1 * ell := by
    simpa [j, modulusIndex, Nat.mul_comm] using Nat.div_mul_cancel hdvd
  have hform : x.2 * j + x.1 * ell = p := by omega
  have hjG : x.1 * ell < j := by
    by_contra! h
    have hl := Nat.mul_le_mul_left x.2 h
    omega
  have hjL : j < p := by
    have hl := Nat.mul_le_mul_right j hd
    simp at hl
    omega
  have h2 : 2 ≤ j := by omega
  refine ⟨Finset.mem_Ico.mpr ⟨h2, hjL⟩, ?_, hform⟩
  calc
    p % j = (x.2 * j + x.1 * ell) % j :=
      congrArg (fun n : ℕ => n % j) hform.symm
    _ = x.1 * ell := by simp [Nat.add_mod, Nat.mod_eq_of_lt hjG]

private theorem index_injective_on {p ell : ℕ} (hpos : 0 < ell)
    (hmod : Nat.ModEq 60 p ell) (hrem : 0 < p % ell) :
    Set.InjOn (modulusIndex p ell) (quotientPairs (p / ell) : Set (ℕ × ℕ)) := by
  intro x hx y hy hxy
  have hx' := selected_modulus hpos hmod hrem hx
  have hy' := selected_modulus hpos hmod hrem hy
  have ht : x.1 * ell = y.1 * ell := by
    rw [← hx'.2.1, ← hy'.2.1, hxy]
  have he : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right hpos ht
  have hd : x.2 * modulusIndex p ell x = y.2 * modulusIndex p ell x := by
    rw [hxy]
    have h1 := hx'.2.2
    have h2 := hy'.2.2
    rw [hxy, he] at h1
    omega
  have hxpos : 0 < modulusIndex p ell x :=
    lt_of_lt_of_le (by decide) (Finset.mem_Ico.mp hx'.1).1
  exact Prod.ext he (Nat.eq_of_mul_eq_mul_right hxpos hd)

theorem nondivisibility_of_witness {p ell : ℕ} (hp : p.Prime) (hell : ell.Prime)
    (hmod : Nat.ModEq 60 p ell) (hl : 6 * ell < p) (hu : p < 35 * ell)
    (hsq : p < ell ^ 2) :
    ¬ remainderProduct p ∣ p.factorial := by
  intro hDvd
  have hE := hell.pos
  have hrem : 0 < p % ell := by
    by_contra! hz
    have hdiv : ell ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hp).mp hdiv with he | he
    · exact hell.ne_one he
    · omega
  have hk6 : 6 ≤ p / ell := (Nat.le_div_iff_mul_le hE).mpr hl.le
  have hk35 : p / ell < 35 := (Nat.div_lt_iff_lt_mul hE).mpr hu
  let T := (quotientPairs (p / ell)).image (modulusIndex p ell)
  have hcard : p / ell < T.card := by
    rw [show T.card = (quotientPairs (p / ell)).card from
      Finset.card_image_of_injOn (index_injective_on hE hmod hrem)]
    exact enough_pairs ⟨p / ell, hk35⟩ hk6
  have hsub : T ⊆ Finset.Ico 2 p := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    exact (selected_modulus hE hmod hrem hx).1
  have hpow : ell ^ T.card ∣ ∏ j ∈ T, p % j := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    rw [(selected_modulus hE hmod hrem hx).2.1]
    exact dvd_mul_left ell x.1
  have hfd := hpow.trans ((Finset.prod_dvd_prod_of_subset T (Finset.Ico 2 p) (fun j => p % j) hsub).trans hDvd)
  have hval : p.factorial.factorization ell = p / ell := by
    have hl2 : Nat.log ell p < 2 := Nat.log_lt_of_lt_pow' (by decide) hsq
    rw [Nat.factorization_factorial hell hl2]
    simp [show Finset.Ico (1 : ℕ) 2 = {1} by decide]
  have hh := (hell.pow_dvd_iff_le_factorization p.factorial_ne_zero).mp hfd
  rw [hval] at hh
  omega

def primeLadder : ℕ → List ℕ
  | 1 => [61, 241]
  | 7 => [127, 727]
  | 11 => [131, 491]
  | 13 => [73, 373]
  | 17 => [137, 797]
  | 19 => [139, 739]
  | 23 => [83, 443]
  | 29 => [149, 809]
  | 31 => [151, 811]
  | 37 => [157, 877]
  | 41 => [101, 521]
  | 43 => [163, 883]
  | 47 => [107, 587]
  | 49 => [109, 409]
  | 53 => [113, 653]
  | 59 => [59, 239]
  | _ => []

def checkLadder (r : ℕ) : ℕ → List ℕ → Bool
  | lo, [] => decide (8000 < lo)
  | lo, ell :: tail =>
    decide (ell.Prime ∧ ell % 60 = r ∧ 35 ≤ ell ∧ 6 * ell < lo ∧ lo < 35 * ell) &&
      checkLadder r (35 * ell) tail

theorem checkLadder_sound {r : ℕ} {witnesses : List ℕ} {lo : ℕ}
    (h : checkLadder r lo witnesses = true) {p : ℕ} (hpR : p % 60 = r)
    (hlo : lo ≤ p) (hhi : p ≤ 8000) :
    ∃ ell : ℕ, ell.Prime ∧ Nat.ModEq 60 p ell ∧
      6 * ell < p ∧ p < 35 * ell ∧ p < ell ^ 2 := by
  induction witnesses generalizing lo with
  | nil =>
    have hlt : 8000 < lo := of_decide_eq_true h
    omega
  | cons ell tail ih =>
    simp only [checkLadder, Bool.and_eq_true] at h
    obtain ⟨hpr, hR, h35, hlol, _⟩ :
        ell.Prime ∧ ell % 60 = r ∧ 35 ≤ ell ∧ 6 * ell < lo ∧ lo < 35 * ell :=
      of_decide_eq_true h.1
    by_cases hlt : p < 35 * ell
    · have hsq : 35 * ell ≤ ell ^ 2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_right ell h35
      exact ⟨ell, hpr, hpR.trans hR.symm, hlol.trans_le hlo, hlt, hlt.trans_le hsq⟩
    · exact ih h.2 (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem prime_ladders_certified :
    ∀ r : Fin 60, r.val.Coprime 60 → checkLadder r.val 1001 (primeLadder r.val) = true := by
  have hclasses : ∀ r : Fin 60, r.val.Coprime 60 →
      r.val ∈ ({1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59} : Finset ℕ) := by
    decide +kernel
  intro r hr
  have hmem := hclasses r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    rw [h]
    norm_num [checkLadder, primeLadder, Bool.and_eq_true]

theorem prime_coprime_60 {p : ℕ} (hp : p.Prime) (h : 60 < p) : p.Coprime 60 :=
  (hp.coprime_iff_not_dvd).2 fun hd => (not_le_of_gt h) (Nat.le_of_dvd (by decide) hd)

theorem checked_finite_range {p : ℕ} (hp : p.Prime)
    (hlo : 1001 ≤ p) (hhi : p ≤ 8000) :
    ¬ remainderProduct p ∣ p.factorial := by
  let r : Fin 60 := ⟨p % 60, Nat.mod_lt _ (by decide)⟩
  have hcop : r.val.Coprime 60 := by
    change Nat.gcd (p % 60) 60 = 1
    rw [← Nat.gcd_rec 60 p]
    exact (prime_coprime_60 hp (by omega)).symm
  have hcert := prime_ladders_certified r hcop
  obtain ⟨ell, hEll, hm, hl, hu, hsq⟩ := checkLadder_sound hcert rfl hlo hhi
  exact nondivisibility_of_witness hp hEll hm hl hu hsq

def primeFlag (p : ℕ) : Bool :=
  (2 ≤ p) && (List.range' 2 88).all (fun d => p == d || p % d != 0)

theorem primeFlag_spec {p : ℕ} (hp : p < 8100) : primeFlag p = true ↔ p.Prime := by
  simp only [primeFlag, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨h2, hdiv⟩
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have hprime := Nat.minFac_prime (by omega : p ≠ 1)
    have hmem : p.minFac ∈ List.range' 2 88 := by
      rw [List.mem_range'_1]
      have hlow := hprime.two_le
      have hu : p.minFac < 90 := by nlinarith
      omega
    rcases hdiv _ hmem with he | hf
    · exact hn (he ▸ hprime : p.Prime)
    · exact hf (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))
  · intro h
    refine ⟨h.two_le, fun d hd => ?_⟩
    rw [List.mem_range'_1] at hd
    by_cases hmod : p % d = 0
    · left
      have hchoice := (Nat.dvd_prime h).1 (Nat.dvd_of_mod_eq_zero hmod)
      omega
    · exact Or.inr hmod

def fastRemainderProduct (p : ℕ) : ℕ :=
  (List.range' 2 (p - 2)).foldl (fun acc j => acc * (p % j)) 1

theorem fastRemainderProduct_eq (p : ℕ) (hp : 2 ≤ p) :
    fastRemainderProduct p = remainderProduct p := by
  unfold fastRemainderProduct remainderProduct
  rw [← List.foldl_map (f := fun j => p % j), ← List.prod_eq_foldl_nat,
    ← List.prod_toFinset _ List.nodup_range', List.toFinset_range'_1]
  congr 2; omega

def flagCount (a n : ℕ) : ℕ :=
  (List.range n).countP (fun i => primeFlag (a + i))

theorem flagCount_eq (a n : ℕ) (h : a + n ≤ 8100) :
    flagCount a n = Nat.count (fun p => Nat.Prime (a + p)) n := by
  unfold flagCount Nat.count
  apply List.countP_congr
  intro i hi
  rw [List.mem_range] at hi
  change primeFlag (a + i) = true ↔ decide (Nat.Prime (a + i)) = true
  simpa using primeFlag_spec (show a + i < 8100 by omega)

def smallAccepts (p : ℕ) : Bool :=
  p.factorialBinarySplitting % fastRemainderProduct p == 0

theorem smallAccepts_spec {p : ℕ} (hp : 2 ≤ p) :
    smallAccepts p = true ↔ remainderProduct p ∣ p.factorial := by
  simp [smallAccepts, fastRemainderProduct_eq p hp, ← Nat.factorial_eq_factorialBinarySplitting,
    Nat.dvd_iff_mod_eq_zero]

def checkEmptyBlock (a n : ℕ) : Bool :=
  (List.range' a n).all (fun p => !primeFlag p || !smallAccepts p)

def listedIndices : List ℕ :=
  (List.range' 1 19) ++ (List.range' 21 7) ++ [29, 30, 35, 38, 39, 40, 53]

def checkFirstBlock (a n : ℕ) : Bool :=
  (List.range' a n).all (fun p =>
    !primeFlag p || (smallAccepts p == listedIndices.contains (flagCount 0 p + 1)))


def countBlocks : List ℕ := [53, 42, 37, 36, 36, 35, 33, 31, 31, 33, 34, 29, 27, 32, 33, 28, 32, 28, 29, 30, 28, 28, 32, 26, 29, 30, 27, 31, 27, 23, 32, 25]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem countBlocks_certified (i : ℕ) (hi : i < 32) :
    flagCount (250 * i) 250 = countBlocks[i]! := by
  interval_cases i <;> decide +kernel

theorem count_eq_sum (k : ℕ) (hk : k ≤ 32) :
    Nat.count Nat.Prime (250 * k) = ∑ i ∈ Finset.range k, flagCount (250 * i) 250 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.count_add, Finset.sum_range_succ, ih (by omega),
      flagCount_eq _ _ (by omega)]

theorem prime_upper_count : Nat.count Nat.Prime 8000 = 1007 := by
  change Nat.count Nat.Prime (250 * 32) = 1007
  rw [count_eq_sum _ (by decide)]
  have h : (∑ i ∈ Finset.range 32, flagCount (250 * i) 250) =
      ∑ i ∈ Finset.range 32, countBlocks[i]! := by
    refine Finset.sum_congr rfl fun i hi => ?_
    exact countBlocks_certified i (Finset.mem_range.mp hi)
  rw [h]
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem checkFirstBlock_certified (i : ℕ) (hi : i < 10) :
    checkFirstBlock (2 + 24 * i) 24 = true := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem checkEmptyBlock_certified (i : ℕ) (hi : i < 31) :
    checkEmptyBlock (242 + 25 * i) 25 = true := by
  interval_cases i <;> decide +kernel

theorem flagCount_at_242 : Nat.count Nat.Prime 242 = 53 := by
  have h : flagCount 0 242 = 53 := by decide +kernel
  rw [flagCount_eq _ _ (by decide)] at h
  simpa using h

theorem finite_small_yes {p : ℕ} (hp : p.Prime) (hu : p < 242) :
    remainderProduct p ∣ p.factorial ↔
      Nat.count Nat.Prime p + 1 ∈ listedIndices := by
  let i := (p - 2) / 24
  have hmem : p ∈ List.range' (2 + 24 * i) 24 := by
    rw [List.mem_range'_1]
    have h2 := hp.two_le
    dsimp [i]
    omega
  have hi : i < 10 := by dsimp [i]; omega
  have h := List.all_eq_true.mp (checkFirstBlock_certified i hi) p hmem
  change (!primeFlag p || (smallAccepts p == listedIndices.contains (flagCount 0 p + 1))) = true at h
  rw [(primeFlag_spec (by omega)).2 hp] at h
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at h
  rw [flagCount_eq _ _ (by omega)] at h
  simp only [Nat.zero_add] at h
  exact (smallAccepts_spec hp.two_le).symm.trans (by
    rw [h]
    simp)

theorem finite_small_no {p : ℕ} (hp : p.Prime) (hl : 242 ≤ p) (hu : p < 1001) :
    ¬ remainderProduct p ∣ p.factorial := by
  let i := (p - 242) / 25
  have hmem : p ∈ List.range' (242 + 25 * i) 25 := by
    rw [List.mem_range'_1]
    dsimp [i]
    omega
  have hi : i < 31 := by dsimp [i]; omega
  have h := List.all_eq_true.mp (checkEmptyBlock_certified i hi) p hmem
  change (!primeFlag p || !smallAccepts p) = true at h
  rw [(primeFlag_spec (by omega)).2 hp] at h
  simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h
  exact fun hd => Bool.false_ne_true (h.symm.trans ((smallAccepts_spec hp.two_le).2 hd))

theorem listedIndices_eq : listedIndices.toFinset = listed := by
  decide +kernel

end A180493FiniteCertificate

open A180493FiniteCertificate

theorem OMA.solution : OMA.R_oeis_a180493_R1.H1 := by
  intro n hn hnmax
  let p := prime n
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hrank : Nat.count Nat.Prime p + 1 = n := by
    change Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1)) + 1 = n
    rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    omega
  have hpmax : p < 8000 := by
    change Nat.nth Nat.Prime (n - 1) < 8000
    exact Nat.nth_lt_of_lt_count (by rw [prime_upper_count]; omega)
  change remainderProduct p ∣ p.factorial ↔ n ∈ listed
  by_cases hsmall : p < 242
  · have h := finite_small_yes hp hsmall
    rw [hrank, ← List.mem_toFinset, listedIndices_eq] at h
    exact h
  · have hnot : n ∉ listed := by
      have h := Nat.count_monotone Nat.Prime (show 242 ≤ p by omega)
      rw [flagCount_at_242] at h
      intro hm
      simp [listed] at hm
      omega
    have hno : ¬ remainderProduct p ∣ p.factorial := by
      by_cases h : p < 1001
      · exact finite_small_no hp (by omega) h
      · exact checked_finite_range hp (by omega) (by omega)
    exact iff_of_false hno hnot
