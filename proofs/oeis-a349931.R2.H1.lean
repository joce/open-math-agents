import OMAReductions.R_oeis_a349931_R2
import Mathlib

open Finset

namespace ComplementaryBell

def weighted {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) : R :=
  ∑ k ∈ range (n + 1), (-1 : R)^k * (Nat.stirlingSecond n k : R) * f k

theorem weighted_succ {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    weighted (n+1) f = weighted n (fun k => (k : R) * f k - f (k+1)) := by
  let g (k : ℕ) : R := (-1 : R)^k * (Nat.stirlingSecond n k : R) * ((k : R) * f k)
  have hzero : g 0 = 0 := by simp [g]
  have htop : g (n+1) = 0 := by simp [g, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
  have hshift : (∑ k ∈ range (n+1), g (k+1)) = ∑ k ∈ range (n+1), g k := by
    calc
      _ = ∑ k ∈ range ((n+1)+1), g k := by rw [sum_range_succ' g (n+1), hzero, add_zero]
      _ = _ := by rw [sum_range_succ g (n+1), htop, add_zero]
  unfold weighted
  rw [sum_range_succ']
  simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  calc
    _ = (∑ k ∈ range (n+1), g (k+1)) -
        ∑ k ∈ range (n+1), (-1 : R)^k * (Nat.stirlingSecond n k : R) * f (k+1) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      rw [Nat.stirlingSecond_succ_succ]
      simp only [g, Nat.cast_add, Nat.cast_mul, Nat.cast_one, pow_succ]
      ring
    _ = _ := by
      rw [hshift, ← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      exact (mul_sub _ _ _).symm

def bell (n : ℕ) : ℤ := weighted n (fun _ => 1)

def moment (n : ℕ) : Fin 4 → ZMod 8 :=
  ![weighted n (fun _ => 1),
    weighted n (fun k => k),
    weighted n (fun k => (k : ZMod 8) * ((k : ZMod 8) - 1)),
    weighted n (fun k => (k : ZMod 8) * ((k : ZMod 8) - 1) * ((k : ZMod 8) - 2))]

def move : Matrix (Fin 4) (Fin 4) (ZMod 8) :=
  !![-1, 1, 0, 0;
     -1, 0, 1, 0;
      0, -2, 1, 1;
      0, 0, -3, 2]


private theorem four_factors (x : ZMod 8) : x * (x-1) * (x-2) * (x-3) = 0 := by
  revert x
  decide

theorem moment_succ (n : ℕ) : moment (n+1) = move.mulVec (moment n) := by
  ext i
  fin_cases i
  all_goals
    simp [moment, move, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    rw [weighted_succ]
  all_goals
    simp only [weighted, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro k _
    push_cast
    have h := four_factors (k : ZMod 8)
    first
    | (ring; done)
    | linear_combination ((-1 : ZMod 8)^k * (Nat.stirlingSecond n k : ZMod 8)) * h

private def move3 : Matrix (Fin 4) (Fin 4) (ZMod 8) :=
  !![1,6,0,1; 2,7,3,3; 0,2,1,2; 2,2,2,1]

private def move6 : Matrix (Fin 4) (Fin 4) (ZMod 8) :=
  !![7,2,4,4; 6,1,6,0; 0,4,3,2; 0,0,2,5]

private def move12 : Matrix (Fin 4) (Fin 4) (ZMod 8) :=
  !![5,0,4,0; 0,5,0,4; 0,0,5,0; 0,0,0,5]

set_option maxRecDepth 10000 in
theorem move_pow_24 : move^24 = 1 := by
  have h3 : move^3 = move3 := by decide
  have h6 : move3^2 = move6 := by decide
  have h12 : move6^2 = move12 := by decide
  have h24 : move12^2 = 1 := by decide
  change move^(3*2*2*2) = 1
  rw [pow_mul, pow_mul, pow_mul, h3, h6, h12, h24]

theorem step_add {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (v : ℕ → ι → R) (M : Matrix ι ι R) (h : ∀ n, v (n+1) = M.mulVec (v n))
    (n s : ℕ) : v (n+s) = (M^s).mulVec (v n) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.add_succ, h, ih, Matrix.mulVec_mulVec, pow_succ']

theorem states_mod {α : Type*} (v : ℕ → α) (p : ℕ) (hp : 0 < p)
    (h : ∀ n, v (n+p) = v n) (n : ℕ) : v n = v (n%p) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < p
    · rw [Nat.mod_eq_of_lt hn]
    · calc
        v n = v (n-p+p) := congrArg v (by omega)
        _ = v (n-p) := h _
        _ = v ((n-p)%p) := ih _ (by omega)
        _ = v (n%p) := by
          conv_rhs => rw [← Nat.sub_add_cancel (show p ≤ n by omega)]
          rw [Nat.add_mod_right]

theorem moment_periodic (n : ℕ) : moment (n+24) = moment n := by
  rw [step_add moment move moment_succ, move_pow_24, Matrix.one_mulVec]

theorem bell_cast (n : ℕ) : (bell n : ZMod 8) = moment n 0 := by
  simp [bell, moment, weighted, Int.cast_sum]



theorem moment_mod (n : ℕ) : moment n = moment (n%24) :=
  states_mod moment 24 (by decide) moment_periodic n

private def residues : Fin 24 → Fin 4 → ZMod 8 :=
  ![![1,0,0,0], ![7,7,0,0], ![0,1,2,0], ![1,2,0,2],
    ![1,7,6,4], ![6,5,4,6], ![7,6,0,0], ![7,1,4,0],
    ![2,5,2,4], ![3,0,4,2], ![5,1,6,0], ![4,1,4,6],
    ![5,0,0,0], ![3,3,0,0], ![0,5,2,0], ![5,2,0,2],
    ![5,3,6,4], ![6,1,4,6], ![3,6,0,0], ![3,5,4,0],
    ![2,1,2,4], ![7,0,4,2], ![1,5,6,0], ![4,5,4,6]]

set_option maxRecDepth 10000 in
private theorem residues_succ (i : Fin 23) :
    residues i.succ = move.mulVec (residues i.castSucc) := by
  revert i
  decide

private theorem moment_eq_residues (n : ℕ) (h : n < 24) :
    moment n = residues ⟨n,h⟩ := by
  induction n with
  | zero =>
    change moment 0 = residues 0
    decide
  | succ n ih =>
    rw [moment_succ, ih (by omega)]
    exact (residues_succ ⟨n, by omega⟩).symm

private theorem residues_zero (i : Fin 24) :
    residues i 0 = 0 ↔ i.val = 2 ∨ i.val = 14 := by
  revert i
  decide

theorem cast_bell_eq_zero_iff (n : ℕ) :
    (bell n : ZMod 8) = 0 ↔ n % 24 = 2 ∨ n % 24 = 14 := by
  rw [bell_cast, moment_mod, moment_eq_residues _ (Nat.mod_lt _ (by decide))]
  exact residues_zero _

theorem bell_eq_zero_imp (n : ℕ) (h : bell n = 0) : n % 12 = 2 := by
  have h8 : (bell n : ZMod 8) = 0 := by simp [h]
  rcases (cast_bell_eq_zero_iff n).mp h8 with h | h <;> omega



def momentThree (n : ℕ) : Fin 3 → ZMod 3 :=
  ![weighted n (fun _ => 1),
    weighted n (fun k => k),
    weighted n (fun k => (k : ZMod 3) * ((k : ZMod 3)-1))]

def moveThree : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  !![-1, 1, 0;
     -1, 0, 1;
      0, -2, 1]

private theorem three_factors (x : ZMod 3) : x * (x-1) * (x-2) = 0 := by
  revert x
  decide

theorem momentThree_succ (n : ℕ) :
    momentThree (n+1) = moveThree.mulVec (momentThree n) := by
  ext i
  fin_cases i
  all_goals
    simp [momentThree, moveThree, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    rw [weighted_succ]
  all_goals
    simp only [weighted, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro k _
    push_cast
    have h := three_factors (k : ZMod 3)
    first
    | (ring; done)
    | linear_combination ((-1 : ZMod 3)^k * (Nat.stirlingSecond n k : ZMod 3)) * h

private def mod3Pow2 : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  !![0,2,1; 1,0,1; 2,1,2]

private def mod3Pow4 : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  !![1,1,1; 2,0,0; 2,0,1]

private def mod3Pow8 : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  !![2,1,2; 2,2,2; 1,2,0]

set_option maxRecDepth 10000 in
theorem moveThree_pow_26 : moveThree^26 = 1 := by
  have h2 : moveThree^2 = mod3Pow2 := by decide
  have h4 : mod3Pow2^2 = mod3Pow4 := by decide
  have h8 : mod3Pow4^2 = mod3Pow8 := by decide
  have h13 : mod3Pow8 * mod3Pow4 * moveThree = -1 := by decide
  change moveThree^((2*2*2+2*2+1)*2) = 1
  rw [pow_mul]
  have hp13 : moveThree^(2*2*2+2*2+1) = -1 := by
    rw [pow_add, pow_add, pow_one, pow_mul, pow_mul, h2, h4, h8]
    exact h13
  rw [hp13, neg_sq, one_pow]

theorem momentThree_periodic (n : ℕ) : momentThree (n+26) = momentThree n := by
  rw [step_add momentThree moveThree momentThree_succ, moveThree_pow_26, Matrix.one_mulVec]

theorem bell_cast_three (n : ℕ) : (bell n : ZMod 3) = momentThree n 0 := by
  simp [bell, momentThree, weighted, Int.cast_sum]

private def residuesThree : Fin 26 → Fin 3 → ZMod 3 :=
  ![![1,0,0], ![2,2,0], ![0,1,2], ![1,2,0], ![1,2,2],
    ![1,1,1], ![0,0,2], ![0,2,2], ![2,2,1], ![0,2,0],
    ![2,0,2], ![1,0,2], ![2,1,2], ![2,0,0], ![1,1,0],
    ![0,2,1], ![2,1,0], ![2,1,1], ![2,2,2], ![0,0,1],
    ![0,1,1], ![1,1,2], ![0,1,0], ![1,0,1], ![2,0,1],
    ![1,2,1]]

set_option maxRecDepth 10000 in
private theorem residuesThree_succ (i : Fin 25) :
    residuesThree i.succ = moveThree.mulVec (residuesThree i.castSucc) := by
  revert i
  decide

private theorem momentThree_eq_residues (n : ℕ) (h : n < 26) :
    momentThree n = residuesThree ⟨n,h⟩ := by
  induction n with
  | zero =>
    change momentThree 0 = residuesThree 0
    decide
  | succ n ih =>
    rw [momentThree_succ, ih (by omega)]
    exact (residuesThree_succ ⟨n, by omega⟩).symm

private theorem residuesThree_zero (i : Fin 26) :
    residuesThree i 0 = 0 ↔ i.val ∈ ({2,6,7,9,15,19,20,22} : Finset ℕ) := by
  revert i
  decide

theorem cast_bell_three_eq_zero_iff (n : ℕ) :
    (bell n : ZMod 3) = 0 ↔ n % 26 ∈ ({2,6,7,9,15,19,20,22} : Finset ℕ) := by
  rw [bell_cast_three, states_mod momentThree 26 (by decide) momentThree_periodic n,
    momentThree_eq_residues _ (Nat.mod_lt _ (by decide))]
  exact residuesThree_zero _

set_option maxRecDepth 10000 in
private theorem common_residues (j : Fin 156) (h8 : j.val % 12 = 2)
    (h3 : j.val % 26 ∈ ({2,6,7,9,15,19,20,22} : Finset ℕ)) :
    j.val ∈ ({2,74,98,110} : Finset ℕ) := by
  revert j h8 h3
  decide

theorem bell_zero_residue (n : ℕ) (h : bell n = 0) :
    n % 156 ∈ ({2,74,98,110} : Finset ℕ) := by
  have h8 := bell_eq_zero_imp n h
  have h3 := (cast_bell_three_eq_zero_iff n).mp (by simp [h])
  exact common_residues ⟨n%156, Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd n (by decide : 12 ∣ 156)] using h8)
    (by simpa only [Nat.mod_mod_of_dvd n (by decide : 26 ∣ 156)] using h3)


end ComplementaryBell

theorem OMA.solution : OMA.R_oeis_a349931_R2.H1 := by
  intro k hk
  exact ComplementaryBell.bell_zero_residue k (by
    simpa [ComplementaryBell.bell, ComplementaryBell.weighted] using hk)

