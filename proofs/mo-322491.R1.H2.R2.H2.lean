import OMAReductions.R_mo_322491_R1_H2_R2

open Filter OMA.S_mo_322491

private theorem next_prime_le_twice (n : ℕ) :
    Nat.nth Nat.Prime (n+1) ≤ 2*Nat.nth Nat.Prime n := by
  have hinf := Nat.infinite_setOfPred_prime
  have hnz : Nat.nth Nat.Prime n ≠ 0 := (Nat.nth_mem_of_infinite hinf n).ne_zero
  obtain ⟨r, hr, hnr, hrn⟩ := Nat.exists_prime_lt_and_le_two_mul _ hnz
  apply le_trans ((Nat.isLeast_nth_of_infinite hinf (n+1)).2 ?_) hrn
  refine ⟨hr, fun k hk => ?_⟩
  exact ((Nat.nth_le_nth hinf).2 (show k ≤ n by omega)).trans_lt hnr

theorem OMA.solution : OMA.R_mo_322491_R1_H2_R2.H2 := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
  have hk4 : 4 ≤ Nat.nth Nat.Prime (2*k) := by
    have hg : 2*k ≤ Nat.nth Nat.Prime (2*k) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (2*k)
    exact (by omega : 4 ≤ 2*k).trans hg
  have h₁ := next_prime_le_twice (2*k)
  have h₂ := next_prime_le_twice (2*k+1)
  have hnat : Nat.nth Nat.Prime (2*(k+1)) ≤ 4*Nat.nth Nat.Prime (2*k) := by
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    omega
  have hp : (4:ℝ) ≤ q (2*k) := by unfold q; exact_mod_cast hk4
  have hbound : q (2*(k+1)) ≤ 4*q (2*k) := by unfold q; exact_mod_cast hnat
  have hy : 0 < q (2*(k+1)) := by
    unfold q
    exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (2*(k+1))).pos
  have hsq : 4*q (2*k) ≤ (q (2*k))^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ q (2*k) by linarith)]
  calc
    Real.log (q (2*(k+1))) ≤ Real.log ((q (2*k))^2) := Real.log_le_log hy (hbound.trans hsq)
    _ = _ := by rw [Real.log_pow]; norm_num

