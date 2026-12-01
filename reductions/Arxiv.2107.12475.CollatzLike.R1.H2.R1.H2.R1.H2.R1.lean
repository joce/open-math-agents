import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1

/-! A window of v+1 ternary digits immediately above valuation v. -/

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H2_R1

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1

/-- Units whose eight-digit window survives at valuation seven. -/
def H1 : Prop :=
  ∀ w : ℕ, (w % 9 = 4 ∨ w % 9 = 7) →
    (∀ i < 8, (2851 * (w % 6561)) / 3 ^ i % 3 ≠ 2) →
    2 ∈ Nat.digits 3 (4 ^ (2187 * w))

/-- Every higher valuation uses its full linear window. The coefficient
depends only on 4^(3^v) modulo 3^(2*v+2). -/
def H2 : Prop :=
  ∀ v w : ℕ, 8 ≤ v → (w % 9 = 4 ∨ w % 9 = 7) →
    let m := 3 ^ (v + 1)
    let b := 4 ^ (3 ^ v) / m % m
    (∀ i < v + 1, (b * (w % m)) / 3 ^ i % 3 ≠ 2) →
    2 ∈ Nat.digits 3 (4 ^ (3 ^ v * w))
lemma window_digit {v w u b l i : ℕ}
    (hu : 4 ^ (3 ^ v) = 1 + 3 ^ (v + 1) * u)
    (hub : u ≡ b [MOD 3 ^ l]) (hl : l ≤ v + 1) (hi : i < l) :
    4 ^ (3 ^ v * w) / 3 ^ (v + 1 + i) % 3 = (b * (w % (3 ^ l))) / 3 ^ i % 3 := by
  obtain ⟨c, hc⟩ := one_add_pow (3 ^ (v + 1) * u) w
  let x := 3 ^ (v + 1) * (u ^ 2 * c)
  have hN : 4 ^ (3 ^ v * w) = 1 + 3 ^ (v + 1) * (u * w + x) := by
    rw [pow_mul, hu, hc]
    dsimp [x]
    ring
  have hlt : 1 < 3 ^ (v + 1) := Nat.one_lt_pow (Nat.succ_ne_zero v) (by decide)
  rw [pow_add, ← Nat.div_div_eq_div_mul, hN, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hlt, zero_add]
  have hx : 3 ^ l ∣ x := dvd_mul_of_dvd_left (pow_dvd_pow 3 hl) _
  have hwin : u * w + x ≡ b * (w % (3 ^ l)) [MOD 3 ^ l] := by
    simpa only [add_zero] using (hub.mul (Nat.mod_modEq _ _).symm).add hx.modEq_zero_nat
  have hsmall := hwin.of_dvd (pow_dvd_pow 3 (show i + 1 ≤ l by omega))
  calc
    (u * w + x) / 3 ^ i % 3 = (u * w + x) % 3 ^ (i + 1) / 3 ^ i := by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    _ = (b * (w % (3 ^ l))) % 3 ^ (i + 1) / 3 ^ i :=
      congrArg (fun n => n / 3 ^ i) hsmall
    _ = (b * (w % (3 ^ l))) / 3 ^ i % 3 := by
      rw [pow_succ, Nat.mod_mul_right_div_self]

lemma coefficient_residue {v u : ℕ} (hu : 4 ^ (3 ^ v) = 1 + 3 ^ (v + 1) * u) :
    4 ^ (3 ^ v) / 3 ^ (v + 1) % 3 ^ (v + 1) = u % 3 ^ (v + 1) := by
  have hlt : 1 < 3 ^ (v + 1) := Nat.one_lt_pow (Nat.succ_ne_zero v) (by decide)
  rw [hu, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hdeep h7 hW
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j := ⟨n / 2, by omega⟩
  have hj : j ≠ 0 := by omega
  have hhalf : 2 * j / 2 = j := by omega
  have hdiv7 : 3 ^ 7 ∣ j := (by decide : Nat.Coprime (3 ^ 7) 2).dvd_of_dvd_mul_left h7
  let v := padicValNat 3 j
  have hv : 7 ≤ v := (padicValNat_dvd_iff_le_of_ne_one (by decide : 3 ≠ 1) hj).mp hdiv7
  obtain ⟨w, hw⟩ : 3 ^ v ∣ j := pow_padicValNat_dvd
  have hdiv : j / 3 ^ padicValNat 3 j = w := by
    change j / 3 ^ v = w
    rw [hw, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hhalf, hdiv] at hW
  have hpow : 2 ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
  rw [hpow, hw]
  by_cases hv₇ : v = 7
  · rw [hv₇]
    by_cases hb : ∃ i < 8, (2851 * (w % 6561)) / 3 ^ i % 3 = 2
    · obtain ⟨i, hi, hi2⟩ := hb
      obtain ⟨u, hu, _⟩ := four_pow_three_pow 7
      have hc : 4 ^ (3 ^ 7) / 3 ^ 8 % 3 ^ 8 = 2851 := by decide
      have hmod : u ≡ 2851 [MOD 3 ^ 8] := by
        change u % 3 ^ 8 = 2851 % 3 ^ 8
        rw [← coefficient_residue hu, hc]
        rfl
      apply two_mem_digits (7 + 1 + i)
      rw [window_digit hu hmod (by decide) hi]
      exact hi2
    · exact h1 w hW (fun i hi h => hb ⟨i, hi, h⟩)
  · have hv₈ : 8 ≤ v := by omega
    obtain ⟨u, hu, _⟩ := four_pow_three_pow v
    let m := 3 ^ (v + 1)
    let b := 4 ^ (3 ^ v) / m % m
    have hcoef : b = u % m := coefficient_residue hu
    have hm : u ≡ b [MOD m] := by rw [hcoef]; exact (Nat.mod_modEq _ _).symm
    by_cases hb : ∃ i < v + 1, (b * (w % m)) / 3 ^ i % 3 = 2
    · obtain ⟨i, hi, hi2⟩ := hb
      apply two_mem_digits (v + 1 + i)
      rw [window_digit hu hm le_rfl hi]
      exact hi2
    · exact h2 v w hv₈ hW (fun i hi h => hb ⟨i, hi, h⟩)

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H2_R1
