import OMAReductions.R_arxiv_2506_00360_R1
import Mathlib.Data.Fintype.CardEmbedding

/-!
Extract the counts of even partners on an ordered tuple. A diagonally
dominant system forces those counts to be uniform, so the number of
ordered tuples divides the number of even partners. This gives a stronger
divisibility requirement by accounting for the parity of the partners.
-/

namespace OMA.R_arxiv_2506_00360_R1_H2_R1

open OMA.S_arxiv_2506_00360

private theorem uniform_of_diagonal_dominance {A J : Type*}
    [Fintype A] [Fintype J] [Nonempty A] (f : J → A → A) (c : A → ℕ)
    (D C : ℕ) (hD : Fintype.card J < D)
    (hrow : ∀ a, D * c a + ∑ j, c (f j a) = C) :
    ∃ r : ℕ, ∀ a, c a = r := by
  obtain ⟨a, _, hmin⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  obtain ⟨b, _, hmax⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  have hlo : ∀ x, c a ≤ c x := fun x => hmin x (Finset.mem_univ _)
  have hhi : ∀ x, c x ≤ c b := fun x => hmax x (Finset.mem_univ _)
  have hLower : Fintype.card J * c a ≤ ∑ j, c (f j b) := by
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset J))
        (fun j _ => hlo (f j b)) : (∑ _j : J, c a) ≤ ∑ j, c (f j b))
  have hUpper : (∑ j, c (f j a)) ≤ Fintype.card J * c b := by
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset J))
        (fun j _ => hhi (f j a)) : (∑ j, c (f j a)) ≤ ∑ _j : J, c b)
  have heq : c a = c b := by
    by_contra hne
    have hdiff : (c a : ℤ) < (c b : ℤ) := by exact_mod_cast (lt_of_le_of_ne (hlo b) hne)
    have hdPos : 0 < (D : ℤ) - (Fintype.card J : ℤ) := by omega
    have hp := mul_pos hdPos (sub_pos.mpr hdiff)
    have ha := hrow a
    have hb := hrow b
    exact (by
      have hh : D * c b + Fintype.card J * c a ≤ D * c a + Fintype.card J * c b := by omega
      have hcast : (D : ℤ) * (c b : ℤ) + (Fintype.card J : ℤ) * (c a : ℤ) ≤
          (D : ℤ) * (c a : ℤ) + (Fintype.card J : ℤ) * (c b : ℤ) := by exact_mod_cast hh
      nlinarith only [hp, hcast])
  refine ⟨c a, fun x => le_antisymm ?_ (hlo x)⟩
  exact heq.symm ▸ hhi x

private theorem factorial_two_steps {n : ℕ} (hn : 2 ≤ n) :
    (n * (n - 1)) * (n - 2).factorial = n.factorial := by
  obtain ⟨a, ha⟩ : ∃ a, n = a + 2 := ⟨n - 2, by omega⟩
  rw [ha, show a + 2 - 1 = a + 1 by omega, show a + 2 - 2 = a by omega]
  simp [Nat.factorial_succ, mul_assoc]

/-- Extract the ordered-tuple equations for even partners at the largest
tuple size permitted by strict diagonal dominance. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Tiles (transpositions n) →
    let k := (n - 2) / 2
    ∃ (counts : (Fin k ↪ Fin n) → ℕ)
      (swapTuple : Fin (k.choose 2) → (Fin k ↪ Fin n) → (Fin k ↪ Fin n)) (C : ℕ),
      (∑ a, counts a) = (n - 2).factorial ∧
      ∀ a, ((n - k).choose 2 - k) * counts a + ∑ j, counts (swapTuple j a) = C

/-- Exclude tilings at the degrees that pass the parity-restricted
factorial divisibility condition. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    n * (n - 1) ∣ (n - (n - 2) / 2).factorial →
    ¬ Tiles (transpositions n)

theorem main : H1 → H2 → OMA.R_arxiv_2506_00360_R1.H2 := by
  intro hcounts hremaining n hn ht
  let k := (n - 2) / 2
  have hk : k ≤ n := by dsimp [k]; omega
  letI : Nonempty (Fin k ↪ Fin n) := ⟨Fin.castLEEmb hk⟩
  obtain ⟨counts, swaps, C, hsum, hrow⟩ := hcounts n hn ht
  change (∑ a : Fin k ↪ Fin n, counts a) = (n - 2).factorial at hsum
  have hLen : k + 2 ≤ n - k := by dsimp [k]; omega
  have hchoose := Nat.choose_le_choose 2 hLen
  have hstep : (k + 2).choose 2 = (k + 1) + (k + k.choose 2) := by
    rw [show k + 2 = (k + 1) + 1 by omega, Nat.choose_succ_succ' (k + 1) 1,
      Nat.choose_succ_succ' k 1, Nat.choose_one_right, Nat.choose_one_right]
  have hD : Fintype.card (Fin (k.choose 2)) < (n - k).choose 2 - k := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨r, hr⟩ := uniform_of_diagonal_dominance swaps counts _ C hD hrow
  have hs : n.descFactorial k * r = (n - 2).factorial := by
    simpa [hr, nsmul_eq_mul] using hsum
  have hcard : 0 < n.descFactorial k := by
    simpa using (Fintype.card_pos : 0 < Fintype.card (Fin k ↪ Fin n))
  have hf : (n - k).factorial * n.descFactorial k = n.factorial :=
    Nat.factorial_mul_descFactorial hk
  have hnFac : (n * (n - 1)) * (n - 2).factorial = n.factorial :=
    factorial_two_steps (by omega)
  have hdiv : n * (n - 1) ∣ (n - k).factorial := by
    refine ⟨r, Nat.eq_of_mul_eq_mul_left hcard ?_⟩
    calc
      n.descFactorial k * (n - k).factorial = n.factorial := by rw [mul_comm, hf]
      _ = (n * (n - 1)) * (n - 2).factorial := hnFac.symm
      _ = n.descFactorial k * ((n * (n - 1)) * r) := by rw [← hs]; ring
  exact hremaining n hn hdiv ht

end OMA.R_arxiv_2506_00360_R1_H2_R1
