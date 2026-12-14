import OMAStatements.S_mo_60518
import Mathlib

open Finset OMA.S_mo_60518

theorem hp_abs_le {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) (ha : ‖a‖ = 1)
    (c y : EuclideanSpace ℝ (Fin d)) (hy : inner ℝ a y = b) :
    |inner ℝ a c - b| ≤ dist c y := by
  have h : inner ℝ a c - b = inner ℝ a (c - y) := by rw [inner_sub_right, hy]
  rw [h, dist_eq_norm]
  calc |inner ℝ a (c - y)| ≤ ‖a‖ * ‖c - y‖ := abs_real_inner_le_norm _ _
    _ = ‖c - y‖ := by rw [ha, one_mul]

theorem hp_foot {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) (ha : ‖a‖ = 1)
    (c : EuclideanSpace ℝ (Fin d)) :
    inner ℝ a (c - (inner ℝ a c - b) • a) = b ∧
      dist c (c - (inner ℝ a c - b) • a) = |inner ℝ a c - b| := by
  constructor
  · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ha]
    ring
  · rw [dist_eq_norm, sub_sub_cancel, norm_smul, ha, mul_one, Real.norm_eq_abs]

theorem hp_infDist {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) (ha : ‖a‖ = 1)
    (c : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist c (hyperplane a b) = |inner ℝ a c - b| := by
  have hf := hp_foot a b ha c
  have hmem : c - (inner ℝ a c - b) • a ∈ hyperplane a b := hf.1
  apply le_antisymm
  · calc Metric.infDist c (hyperplane a b) ≤ dist c (c - (inner ℝ a c - b) • a) :=
          Metric.infDist_le_dist_of_mem hmem
      _ = |inner ℝ a c - b| := hf.2
  · rw [Metric.le_infDist ⟨_, hmem⟩]
    intro y hy
    exact hp_abs_le a b ha c y hy

theorem hp_ball {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) (ha : ‖a‖ = 1)
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (hyperplane a b ∩ Metric.ball c r).Nonempty ↔ |inner ℝ a c - b| < r := by
  constructor
  · rintro ⟨y, hy, hyb⟩
    have h1 := hp_abs_le a b ha c y hy
    rw [Metric.mem_ball, dist_comm] at hyb
    linarith
  · intro h
    have hf := hp_foot a b ha c
    refine ⟨c - (inner ℝ a c - b) • a, hf.1, ?_⟩
    rw [Metric.mem_ball, dist_comm, hf.2]
    exact h

theorem la_solve {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin n))
    (hS : S.card = d) (hli : LinearIndependent ℝ (fun i : S => a i)) (y : Fin n → ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin d), ∀ i ∈ S, inner ℝ (a i) v = y i := by
  have hcard : Fintype.card S = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [Fintype.card_coe, hS, finrank_euclideanSpace_fin]
  refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    (LinearMap.toContinuousLinearMap
      ((basisOfLinearIndependentOfCardEqFinrank' (fun i : S => a i) hli hcard).constr ℝ
        (fun i : S => y i))), fun i hi => ?_⟩
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have h2 := (basisOfLinearIndependentOfCardEqFinrank' (fun i : S => a i) hli hcard).constr_basis ℝ
    (fun i : S => y i) ⟨i, hi⟩
  simpa using h2

theorem la_zero {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin n))
    (hS : S.card = d) (hli : LinearIndependent ℝ (fun i : S => a i))
    (x : EuclideanSpace ℝ (Fin d)) (hx : ∀ i ∈ S, inner ℝ (a i) x = 0) : x = 0 := by
  have hcard : Fintype.card S = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [Fintype.card_coe, hS, finrank_euclideanSpace_fin]
  have hsum := (basisOfLinearIndependentOfCardEqFinrank' (fun i : S => a i) hli hcard).sum_repr x
  have h0 : inner ℝ (∑ i, (basisOfLinearIndependentOfCardEqFinrank' (fun i : S => a i) hli
      hcard).repr x i • (basisOfLinearIndependentOfCardEqFinrank' (fun i : S => a i) hli hcard) i)
      x = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [real_inner_smul_left, coe_basisOfLinearIndependentOfCardEqFinrank', hx i.1 i.2, mul_zero]
  rw [hsum] at h0
  exact inner_self_eq_zero.mp h0

theorem la_bound {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin n))
    (hS : S.card = d) (hli : LinearIndependent ℝ (fun i : S => a i)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ),
      (∀ i ∈ S, |inner ℝ (a i) x| ≤ R) → ‖x‖ ≤ K * R := by
  classical
  have hw : ∀ j : Fin n, ∃ w : EuclideanSpace ℝ (Fin d),
      ∀ i ∈ S, inner ℝ (a i) w = if i = j then 1 else 0 :=
    fun j => la_solve a S hS hli (fun i => if i = j then 1 else 0)
  choose w hw using hw
  refine ⟨∑ j ∈ S, ‖w j‖, Finset.sum_nonneg (fun j _ => norm_nonneg _), fun x R hR => ?_⟩
  have hz : x - ∑ j ∈ S, inner ℝ (a j) x • w j = 0 := by
    apply la_zero a S hS hli
    intro i hi
    rw [inner_sub_right, inner_sum]
    have h1 : ∑ j ∈ S, inner ℝ (a i) (inner ℝ (a j) x • w j) = inner ℝ (a i) x := by
      rw [Finset.sum_eq_single i]
      · rw [real_inner_smul_right, hw i i hi, if_pos rfl, mul_one]
      · intro j _ hji
        rw [real_inner_smul_right, hw j i hi, if_neg (Ne.symm hji), mul_zero]
      · intro h
        exact absurd hi h
    rw [h1, sub_self]
  have hx : x = ∑ j ∈ S, inner ℝ (a j) x • w j := sub_eq_zero.mp hz
  calc ‖x‖ = ‖∑ j ∈ S, inner ℝ (a j) x • w j‖ := congrArg norm hx
    _ ≤ ∑ j ∈ S, ‖inner ℝ (a j) x • w j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ S, ‖w j‖ * R := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_left (hR j hj) (norm_nonneg _)
    _ = (∑ j ∈ S, ‖w j‖) * R := by rw [Finset.sum_mul]

theorem scalar_dec (G W r : ℝ) (hr : 0 < r) (hle : |G| ≤ r) (hv : |G| = r → G * W < 0) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), |G + t * W| < r := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hc : Continuous (fun t : ℝ => |G + t * W|) := by fun_prop
    have h0 : (fun t : ℝ => |G + t * W|) 0 < r := by simpa using hlt
    have h1 := (hc.tendsto 0).eventually (Iio_mem_nhds h0)
    have h2 := Filter.Eventually.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))) h1
    filter_upwards [h2] with t ht using ht
  · have hGW := hv heq
    have hGne : G ≠ 0 := by
      intro h
      rw [h, abs_zero] at heq
      linarith
    have hG0 : (0 : ℝ) < (fun t : ℝ => G * (2 * G + t * W)) 0 := by
      have h3 := mul_self_pos.mpr hGne
      simp only [zero_mul, add_zero]
      nlinarith
    have hc : Continuous (fun t : ℝ => G * (2 * G + t * W)) := by fun_prop
    have h1 := (hc.tendsto 0).eventually (Ioi_mem_nhds hG0)
    have h2 := Filter.Eventually.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))) h1
    filter_upwards [h2, self_mem_nhdsWithin] with t ht htpos
    have ht' : 0 < G * (2 * G + t * W) := ht
    have htpos' : 0 < t := htpos
    have hneg : W * (2 * G + t * W) < 0 := by
      by_contra hcon
      push Not at hcon
      have h3 := mul_nonneg (mul_self_nonneg G) hcon
      have h4 := mul_neg_of_neg_of_pos hGW ht'
      nlinarith
    have hsq : (G + t * W) ^ 2 < G ^ 2 := by
      have h5 := mul_neg_of_pos_of_neg htpos' hneg
      nlinarith
    rw [← heq]
    exact sq_lt_sq.mp hsq

theorem decrease {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (U : Finset (Fin n)) (x v : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r)
    (hle : ∀ i ∈ U, |inner ℝ (a i) x - b i| ≤ r)
    (hv : ∀ i ∈ U, |inner ℝ (a i) x - b i| = r →
      (inner ℝ (a i) x - b i) * inner ℝ (a i) v < 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ i ∈ U, |inner ℝ (a i) (x + t • v) - b i| < r := by
  have key : ∀ i ∈ U, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |inner ℝ (a i) x - b i + t * inner ℝ (a i) v| < r :=
    fun i hi => scalar_dec _ _ r hr (hle i hi) (hv i hi)
  have hall := (Filter.eventually_all_finset U).mpr key
  obtain ⟨t, ht, htpos⟩ := (hall.and self_mem_nhdsWithin).exists
  refine ⟨t, htpos, fun i hi => ?_⟩
  have e : inner ℝ (a i) (x + t • v) - b i =
      inner ℝ (a i) x - b i + t * inner ℝ (a i) v := by
    rw [inner_add_right, real_inner_smul_right]
    ring
  rw [e]
  exact ht i hi

theorem strict_min {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (T : Finset (Fin n)) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r)
    (htan : ∀ i ∈ T, |inner ℝ (a i) c - b i| = r)
    (hbd : Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) |
      ∀ i ∈ T, 0 < (inner ℝ (a i) x - b i) * (inner ℝ (a i) c - b i)})
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ≠ c) :
    ∃ i ∈ T, r < |inner ℝ (a i) x - b i| := by
  by_contra hcon
  push Not at hcon
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbd
  have hv : 0 < ‖c - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hx))
  have hsq : ∀ i ∈ T, (inner ℝ (a i) c - b i) * (inner ℝ (a i) c - b i) = r * r := by
    intro i hi
    rw [← abs_mul_abs_self, htan i hi]
  have hstep : ∀ i ∈ T, 0 ≤ (inner ℝ (a i) c - b i) * inner ℝ (a i) (c - x) := by
    intro i hi
    have h1 := htan i hi
    have h2 := hcon i hi
    have h3 : (inner ℝ (a i) c - b i) * (inner ℝ (a i) x - b i) ≤ r * r := by
      calc (inner ℝ (a i) c - b i) * (inner ℝ (a i) x - b i)
          ≤ |(inner ℝ (a i) c - b i) * (inner ℝ (a i) x - b i)| := le_abs_self _
        _ = |inner ℝ (a i) c - b i| * |inner ℝ (a i) x - b i| := abs_mul _ _
        _ ≤ r * r := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left h2 hr.le
    have e : (inner ℝ (a i) c - b i) * inner ℝ (a i) (c - x) =
        (inner ℝ (a i) c - b i) * (inner ℝ (a i) c - b i) -
          (inner ℝ (a i) c - b i) * (inner ℝ (a i) x - b i) := by
      rw [inner_sub_right]
      ring
    rw [e, hsq i hi]
    linarith
  have htpos : 0 ≤ (|R| + ‖c‖ + 1) / ‖c - x‖ :=
    div_nonneg (by positivity) hv.le
  have hmem : c + ((|R| + ‖c‖ + 1) / ‖c - x‖) • (c - x) ∈ {x : EuclideanSpace ℝ (Fin d) |
      ∀ i ∈ T, 0 < (inner ℝ (a i) x - b i) * (inner ℝ (a i) c - b i)} := by
    rw [Set.mem_ofPred_eq]
    intro i hi
    have e : (inner ℝ (a i) (c + ((|R| + ‖c‖ + 1) / ‖c - x‖) • (c - x)) - b i) *
        (inner ℝ (a i) c - b i) =
        (inner ℝ (a i) c - b i) * (inner ℝ (a i) c - b i) +
          ((|R| + ‖c‖ + 1) / ‖c - x‖) *
            ((inner ℝ (a i) c - b i) * inner ℝ (a i) (c - x)) := by
      rw [inner_add_right, real_inner_smul_right]
      ring
    rw [e, hsq i hi]
    have h1 := mul_nonneg htpos (hstep i hi)
    have h2 := mul_pos hr hr
    linarith
  have hnorm := hR _ hmem
  have h5 : ‖((|R| + ‖c‖ + 1) / ‖c - x‖) • (c - x)‖ = |R| + ‖c‖ + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htpos, div_mul_cancel₀ _ hv.ne']
  have h6 : ‖((|R| + ‖c‖ + 1) / ‖c - x‖) • (c - x)‖ ≤
      ‖c + ((|R| + ‖c‖ + 1) / ‖c - x‖) • (c - x)‖ + ‖c‖ := by
    calc ‖((|R| + ‖c‖ + 1) / ‖c - x‖) • (c - x)‖
        = ‖(c + ((|R| + ‖c‖ + 1) / ‖c - x‖) • (c - x)) - c‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖c + ((|R| + ‖c‖ + 1) / ‖c - x‖) • (c - x)‖ + ‖c‖ := norm_sub_le _ _
  linarith [le_abs_self R, norm_nonneg c]

theorem cell_bounded {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (gp1 : ∀ S : Finset (Fin n), S.card = d → LinearIndependent ℝ (fun i : S => a i))
    (T : Finset (Fin n)) (hT : T.card = d + 1)
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r)
    (htan : ∀ i ∈ T, |inner ℝ (a i) c - b i| = r)
    (hstar : ∀ v : EuclideanSpace ℝ (Fin d),
      ∃ i ∈ T, 0 ≤ (inner ℝ (a i) c - b i) * inner ℝ (a i) v) :
    Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) |
      ∀ i ∈ T, 0 < (inner ℝ (a i) x - b i) * (inner ℝ (a i) c - b i)} := by
  classical
  have hσ : ∀ i ∈ T, inner ℝ (a i) c - b i ≠ 0 := by
    intro i hi h
    have h1 := htan i hi
    rw [h, abs_zero] at h1
    linarith
  have main : ∀ lam : Fin n → ℝ,
      (∑ i ∈ T, (lam i * (inner ℝ (a i) c - b i)) • a i = 0) → (∃ k ∈ T, 0 < lam k) →
      Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) |
        ∀ i ∈ T, 0 < (inner ℝ (a i) x - b i) * (inner ℝ (a i) c - b i)} := by
    intro lam hrel hk'
    obtain ⟨k, hkT, hk⟩ := hk'
    have hrelv : ∀ v : EuclideanSpace ℝ (Fin d),
        ∑ i ∈ T, lam i * ((inner ℝ (a i) c - b i) * inner ℝ (a i) v) = 0 := by
      intro v
      have h1 : inner ℝ (∑ i ∈ T, (lam i * (inner ℝ (a i) c - b i)) • a i) v = 0 := by
        rw [hrel, inner_zero_left]
      rw [sum_inner] at h1
      rw [← h1]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [real_inner_smul_left]
      ring
    have hpos : ∀ j ∈ T, 0 < lam j := by
      intro j hj
      by_contra hneg
      push Not at hneg
      have hjk : j ≠ k := by
        intro h
        rw [h] at hneg
        linarith
      have hkS : k ∈ T.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, hkT⟩
      have hS : (T.erase j).card = d := by
        rw [Finset.card_erase_of_mem hj, hT]
        rfl
      have hMpos : 0 < (∑ i ∈ (T.erase j).erase k, |lam i| + 1) / lam k :=
        div_pos (add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun i _ => abs_nonneg _))
          one_pos) hk
      obtain ⟨v, hv⟩ := la_solve a (T.erase j) hS (gp1 _ hS)
        (fun i => if i = k then
          -((∑ i ∈ (T.erase j).erase k, |lam i| + 1) / lam k) / (inner ℝ (a i) c - b i)
          else -1 / (inner ℝ (a i) c - b i))
      have hvk : (inner ℝ (a k) c - b k) * inner ℝ (a k) v =
          -((∑ i ∈ (T.erase j).erase k, |lam i| + 1) / lam k) := by
        rw [hv k hkS, if_pos rfl, mul_div_cancel₀ _ (hσ k hkT)]
      have hvi : ∀ i ∈ (T.erase j).erase k,
          (inner ℝ (a i) c - b i) * inner ℝ (a i) v = -1 := by
        intro i hi
        have hi1 := Finset.mem_erase.mp hi
        have hiT := (Finset.mem_erase.mp hi1.2).2
        rw [hv i hi1.2, if_neg hi1.1, mul_div_cancel₀ _ (hσ i hiT)]
      have hsum := hrelv v
      rw [← Finset.add_sum_erase T _ hj, ← Finset.add_sum_erase (T.erase j) _ hkS, hvk] at hsum
      have hrest : ∑ i ∈ (T.erase j).erase k,
          lam i * ((inner ℝ (a i) c - b i) * inner ℝ (a i) v) =
          -∑ i ∈ (T.erase j).erase k, lam i := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [hvi i hi]
        ring
      rw [hrest] at hsum
      have hMk : lam k * ((∑ i ∈ (T.erase j).erase k, |lam i| + 1) / lam k) =
          ∑ i ∈ (T.erase j).erase k, |lam i| + 1 := mul_div_cancel₀ _ hk.ne'
      have habs : -∑ i ∈ (T.erase j).erase k, |lam i| ≤ ∑ i ∈ (T.erase j).erase k, lam i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum (fun i _ => neg_abs_le _)
      have hq : 0 < lam j * ((inner ℝ (a j) c - b j) * inner ℝ (a j) v) := by
        rw [mul_neg, hMk] at hsum
        linarith
      have hqneg : (inner ℝ (a j) c - b j) * inner ℝ (a j) v < 0 := by
        by_contra h
        push Not at h
        have h1 := mul_nonpos_of_nonpos_of_nonneg hneg h
        linarith
      obtain ⟨i, hiT, hi⟩ := hstar v
      by_cases hij : i = j
      · rw [hij] at hi
        linarith
      · by_cases hik : i = k
        · rw [hik, hvk] at hi
          linarith
        · have h1 := hvi i (Finset.mem_erase.mpr ⟨hik, Finset.mem_erase.mpr ⟨hij, hiT⟩⟩)
          linarith
    obtain ⟨j0, hj0⟩ : T.Nonempty := Finset.card_pos.mp (by rw [hT]; exact Nat.succ_pos d)
    have hS : (T.erase j0).card = d := by
      rw [Finset.card_erase_of_mem hj0, hT]
      rfl
    obtain ⟨K, hK0, hK⟩ := la_bound a (T.erase j0) hS (gp1 _ hS)
    refine isBounded_iff_forall_norm_le.mpr
      ⟨K * ∑ i ∈ T, (|∑ i ∈ T, lam i * ((inner ℝ (a i) c - b i) * b i)| / (lam i * r) + |b i|),
        fun x hx => ?_⟩
    rw [Set.mem_ofPred_eq] at hx
    apply hK x
    intro i hi
    have hiT := (Finset.mem_erase.mp hi).2
    have hsumx : ∑ i ∈ T, lam i * ((inner ℝ (a i) c - b i) * (inner ℝ (a i) x - b i)) =
        -∑ i ∈ T, lam i * ((inner ℝ (a i) c - b i) * b i) := by
      have h1 := hrelv x
      have h2 : ∀ i ∈ T, lam i * ((inner ℝ (a i) c - b i) * (inner ℝ (a i) x - b i)) =
          lam i * ((inner ℝ (a i) c - b i) * inner ℝ (a i) x) -
            lam i * ((inner ℝ (a i) c - b i) * b i) := by
        intro i _
        ring
      rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, h1, zero_sub]
    have hterm : ∀ i ∈ T,
        0 ≤ lam i * ((inner ℝ (a i) c - b i) * (inner ℝ (a i) x - b i)) := by
      intro i hi
      have h1 := hx i hi
      rw [mul_comm] at h1
      exact (mul_pos (hpos i hi) h1).le
    have hle1 : lam i * ((inner ℝ (a i) c - b i) * (inner ℝ (a i) x - b i)) ≤
        -∑ i ∈ T, lam i * ((inner ℝ (a i) c - b i) * b i) := by
      rw [← hsumx]
      exact Finset.single_le_sum hterm hiT
    have habs : |inner ℝ (a i) x - b i| * r =
        (inner ℝ (a i) c - b i) * (inner ℝ (a i) x - b i) := by
      have h1 := hx i hiT
      rw [← htan i hiT, ← abs_mul, abs_of_pos h1, mul_comm]
    have hgi : |inner ℝ (a i) x - b i| ≤
        |∑ i ∈ T, lam i * ((inner ℝ (a i) c - b i) * b i)| / (lam i * r) := by
      rw [le_div_iff₀ (mul_pos (hpos i hiT) hr)]
      calc |inner ℝ (a i) x - b i| * (lam i * r)
          = lam i * (|inner ℝ (a i) x - b i| * r) := by ring
        _ = lam i * ((inner ℝ (a i) c - b i) * (inner ℝ (a i) x - b i)) := by rw [habs]
        _ ≤ -∑ i ∈ T, lam i * ((inner ℝ (a i) c - b i) * b i) := hle1
        _ ≤ |∑ i ∈ T, lam i * ((inner ℝ (a i) c - b i) * b i)| := neg_le_abs _
    have h7 : |inner ℝ (a i) x| ≤ |inner ℝ (a i) x - b i| + |b i| := by
      have h1 := abs_add_le (inner ℝ (a i) x - b i) (b i)
      rwa [sub_add_cancel] at h1
    have h8 : |∑ i ∈ T, lam i * ((inner ℝ (a i) c - b i) * b i)| / (lam i * r) + |b i| ≤
        ∑ i ∈ T, (|∑ i ∈ T, lam i * ((inner ℝ (a i) c - b i) * b i)| / (lam i * r) + |b i|) :=
      Finset.single_le_sum
        (f := fun i => |∑ i ∈ T, lam i * ((inner ℝ (a i) c - b i) * b i)| / (lam i * r) + |b i|)
        (fun i hi => add_nonneg (div_nonneg (abs_nonneg _) (mul_pos (hpos i hi) hr).le)
          (abs_nonneg _)) hiT
    linarith
  have hnli : ¬ LinearIndependent ℝ (fun i : T => a i) := by
    intro h
    have h1 := h.fintype_card_le_finrank
    rw [Fintype.card_coe, hT, finrank_euclideanSpace_fin] at h1
    omega
  obtain ⟨μ, hμsum, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hnli
  have hm : ∑ i ∈ T, (if h : i ∈ T then μ ⟨i, h⟩ else 0) • a i = 0 := by
    rw [← Finset.sum_coe_sort T (fun i => (if h : i ∈ T then μ ⟨i, h⟩ else 0) • a i), ← hμsum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [dif_pos i.2]
  have hlamrel : ∑ i ∈ T, ((if h : i ∈ T then μ ⟨i, h⟩ else 0) / (inner ℝ (a i) c - b i) *
      (inner ℝ (a i) c - b i)) • a i = 0 := by
    rw [← hm]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [div_mul_cancel₀ _ (hσ i hi)]
  have hlam0 : (if h : (i0 : Fin n) ∈ T then μ ⟨i0, h⟩ else 0) /
      (inner ℝ (a i0) c - b i0) ≠ 0 := by
    rw [dif_pos i0.2]
    exact div_ne_zero hi0 (hσ i0 i0.2)
  rcases lt_or_gt_of_ne hlam0 with hneg | hpos
  · apply main (fun i => -((if h : i ∈ T then μ ⟨i, h⟩ else 0) / (inner ℝ (a i) c - b i)))
    · calc ∑ i ∈ T, (-((if h : i ∈ T then μ ⟨i, h⟩ else 0) / (inner ℝ (a i) c - b i)) *
            (inner ℝ (a i) c - b i)) • a i
          = -∑ i ∈ T, ((if h : i ∈ T then μ ⟨i, h⟩ else 0) / (inner ℝ (a i) c - b i) *
            (inner ℝ (a i) c - b i)) • a i := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl (fun i _ => by rw [neg_mul, neg_smul])
        _ = 0 := by rw [hlamrel, neg_zero]
    · exact ⟨i0, i0.2, neg_pos.mpr hneg⟩
  · exact main _ hlamrel ⟨i0, i0.2, hpos⟩

theorem kl_exist {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (gp1 : ∀ S : Finset (Fin n), S.card = d → LinearIndependent ℝ (fun i : S => a i))
    (gp2 : ∀ S : Finset (Fin n), S.card = d + 1 →
      ¬ ∃ x : EuclideanSpace ℝ (Fin d), ∀ i ∈ S, inner ℝ (a i) x = b i)
    (gp3 : ∀ S : Finset (Fin n), S.card = d + 2 →
      ¬ ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
        0 < r ∧ ∀ i ∈ S, |inner ℝ (a i) c - b i| = r)
    (U : Finset (Fin n)) (hU : d + 1 ≤ U.card) :
    ∃ T, T ⊆ U ∧ T.card = d + 1 ∧ ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      (0 < r ∧ (∀ i ∈ T, |inner ℝ (a i) c - b i| = r) ∧
        Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) |
          ∀ i ∈ T, 0 < (inner ℝ (a i) x - b i) * (inner ℝ (a i) c - b i)}) ∧
      ∀ i ∈ U \ T, |inner ℝ (a i) c - b i| < r := by
  classical
  have hne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨S, hSU, hS⟩ := Finset.exists_subset_card_eq (show d ≤ U.card by omega)
  obtain ⟨K, hK0, hK⟩ := la_bound a S hS (gp1 S hS)
  have hGc : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
      U.sup' hne (fun i => |inner ℝ (a i) x - b i|)) := by
    apply Continuous.finset_sup'_apply hne
    intro i _
    fun_prop
  have hGle : ∀ (x : EuclideanSpace ℝ (Fin d)), ∀ i ∈ U,
      |inner ℝ (a i) x - b i| ≤ U.sup' hne (fun i => |inner ℝ (a i) x - b i|) :=
    fun x i hi => Finset.le_sup' (fun i => |inner ℝ (a i) x - b i|) hi
  have hcoer : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖x‖ ≤ K * (U.sup' hne (fun i => |inner ℝ (a i) x - b i|) + ∑ i ∈ S, |b i|) := by
    intro x
    apply hK x
    intro i hi
    have h1 := hGle x i (hSU hi)
    have h2 : |b i| ≤ ∑ i ∈ S, |b i| :=
      Finset.single_le_sum (f := fun i => |b i|) (fun i _ => abs_nonneg _) hi
    have h3 : |inner ℝ (a i) x| ≤ |inner ℝ (a i) x - b i| + |b i| := by
      have h4 := abs_add_le (inner ℝ (a i) x - b i) (b i)
      rwa [sub_add_cancel] at h4
    linarith
  obtain ⟨xs, hxs⟩ := hGc.exists_forall_le' (0 : EuclideanSpace ℝ (Fin d)) (by
    have hcpt := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
      (K * (U.sup' hne (fun i => |inner ℝ (a i) (0 : EuclideanSpace ℝ (Fin d)) - b i|) +
        ∑ i ∈ S, |b i|))).compl_mem_cocompact
    refine Filter.mem_of_superset hcpt (fun x hx => ?_)
    rw [Set.mem_ofPred_eq]
    by_contra hlt
    push Not at hlt
    apply hx
    rw [mem_closedBall_zero_iff]
    calc ‖x‖ ≤ K * (U.sup' hne (fun i => |inner ℝ (a i) x - b i|) + ∑ i ∈ S, |b i|) := hcoer x
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hK0)
  have hle : ∀ i ∈ U, |inner ℝ (a i) xs - b i| ≤
      U.sup' hne (fun i => |inner ℝ (a i) xs - b i|) := hGle xs
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = U.sup' hne (fun i => |inner ℝ (a i) xs - b i|) := ⟨_, rfl⟩
  rw [← hrdef] at hle
  have hrpos : 0 < r := by
    by_contra h
    push Not at h
    obtain ⟨S', hS'U, hS'⟩ := Finset.exists_subset_card_eq hU
    apply gp2 S' hS'
    refine ⟨xs, fun i hi => ?_⟩
    have h1 := hle i (hS'U hi)
    have h0 : |inner ℝ (a i) xs - b i| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  have hAmem : ∀ i, i ∈ U.filter (fun i => |inner ℝ (a i) xs - b i| = r) ↔
      i ∈ U ∧ |inner ℝ (a i) xs - b i| = r := fun i => Finset.mem_filter
  have hAU : U.filter (fun i => |inner ℝ (a i) xs - b i| = r) ⊆ U := Finset.filter_subset _ _
  have nodec : ∀ v : EuclideanSpace ℝ (Fin d),
      ∃ i ∈ U.filter (fun i => |inner ℝ (a i) xs - b i| = r),
        0 ≤ (inner ℝ (a i) xs - b i) * inner ℝ (a i) v := by
    intro v
    by_contra hcon
    push Not at hcon
    obtain ⟨t, _, ht⟩ := decrease a b U xs v r hrpos hle
      (fun i hi heq => hcon i ((hAmem i).mpr ⟨hi, heq⟩))
    have h1 : U.sup' hne (fun i => |inner ℝ (a i) (xs + t • v) - b i|) < r :=
      (Finset.sup'_lt_iff hne).mpr ht
    have h2 := hxs (xs + t • v)
    rw [← hrdef] at h2
    linarith
  have hAle : (U.filter (fun i => |inner ℝ (a i) xs - b i| = r)).card ≤ d + 1 := by
    by_contra h
    push Not at h
    obtain ⟨S', hS'A, hS'⟩ := Finset.exists_subset_card_eq
      (show d + 2 ≤ (U.filter (fun i => |inner ℝ (a i) xs - b i| = r)).card by omega)
    exact gp3 S' hS' ⟨xs, r, hrpos, fun i hi => ((hAmem i).mp (hS'A hi)).2⟩
  have hAge : d + 1 ≤ (U.filter (fun i => |inner ℝ (a i) xs - b i| = r)).card := by
    by_contra h
    push Not at h
    obtain ⟨S', hAS', hS'U, hS'⟩ := Finset.exists_subsuperset_card_eq hAU
      (show (U.filter (fun i => |inner ℝ (a i) xs - b i| = r)).card ≤ d by omega)
      (show d ≤ U.card by omega)
    obtain ⟨v, hv⟩ := la_solve a S' hS' (gp1 S' hS') (fun i => -(inner ℝ (a i) xs - b i))
    obtain ⟨i, hiA, hi⟩ := nodec v
    rw [hv i (hAS' hiA)] at hi
    have h1 := ((hAmem i).mp hiA).2
    have h2 : (inner ℝ (a i) xs - b i) * (inner ℝ (a i) xs - b i) = r * r := by
      rw [← abs_mul_abs_self, h1]
    have h3 := mul_pos hrpos hrpos
    nlinarith
  have hAcard : (U.filter (fun i => |inner ℝ (a i) xs - b i| = r)).card = d + 1 :=
    le_antisymm hAle hAge
  refine ⟨U.filter (fun i => |inner ℝ (a i) xs - b i| = r), hAU, hAcard, xs, r,
    ⟨hrpos, fun i hi => ((hAmem i).mp hi).2, ?_⟩, ?_⟩
  · exact cell_bounded a b gp1 _ hAcard xs r hrpos (fun i hi => ((hAmem i).mp hi).2) nodec
  · intro i hi
    rw [Finset.mem_sdiff] at hi
    exact lt_of_le_of_ne (hle i hi.1) (fun h => hi.2 ((hAmem i).mpr ⟨hi.1, h⟩))

theorem kl_uniq {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (U T T' : Finset (Fin n)) (c c' : EuclideanSpace ℝ (Fin d)) (r r' : ℝ)
    (hTU : T ⊆ U) (hT'U : T' ⊆ U) (hne : T.Nonempty) (hne' : T'.Nonempty)
    (hcard : T'.card ≤ T.card)
    (hr : 0 < r) (htan : ∀ i ∈ T, |inner ℝ (a i) c - b i| = r)
    (hbd : Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) |
      ∀ i ∈ T, 0 < (inner ℝ (a i) x - b i) * (inner ℝ (a i) c - b i)})
    (hr' : 0 < r') (htan' : ∀ i ∈ T', |inner ℝ (a i) c' - b i| = r')
    (hbd' : Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) |
      ∀ i ∈ T', 0 < (inner ℝ (a i) x - b i) * (inner ℝ (a i) c' - b i)})
    (hout : ∀ i ∈ U \ T, |inner ℝ (a i) c - b i| < r)
    (hout' : ∀ i ∈ U \ T', |inner ℝ (a i) c' - b i| < r') :
    T = T' ∧ c = c' ∧ r = r' := by
  have hall : ∀ i ∈ U, |inner ℝ (a i) c - b i| ≤ r := by
    intro i hi
    by_cases h : i ∈ T
    · exact (htan i h).le
    · exact (hout i (Finset.mem_sdiff.mpr ⟨hi, h⟩)).le
  have hall' : ∀ i ∈ U, |inner ℝ (a i) c' - b i| ≤ r' := by
    intro i hi
    by_cases h : i ∈ T'
    · exact (htan' i h).le
    · exact (hout' i (Finset.mem_sdiff.mpr ⟨hi, h⟩)).le
  have hc : c = c' := by
    by_contra hcc
    obtain ⟨i, hi, h1⟩ := strict_min a b T c r hr htan hbd c' (Ne.symm hcc)
    obtain ⟨j, hj, h2⟩ := strict_min a b T' c' r' hr' htan' hbd' c hcc
    have h3 := hall' i (hTU hi)
    have h4 := hall j (hT'U hj)
    linarith
  subst hc
  have hrr : r = r' := by
    obtain ⟨i, hi⟩ := hne
    obtain ⟨j, hj⟩ := hne'
    have h1 := hall' i (hTU hi)
    rw [htan i hi] at h1
    have h2 := hall j (hT'U hj)
    rw [htan' j hj] at h2
    linarith
  subst hrr
  refine ⟨?_, rfl, rfl⟩
  apply Finset.eq_of_subset_of_card_le _ hcard
  intro i hi
  by_contra h
  have h1 := hout' i (Finset.mem_sdiff.mpr ⟨hTU hi, h⟩)
  rw [htan i hi] at h1
  exact lt_irrefl _ h1

theorem hockey (m j : ℕ) : ∑ k ∈ range (m + 1), k.choose j = (m + 1).choose (j + 1) := by
  induction m with
  | zero => cases j <;> simp [Nat.choose_succ_succ]
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (m + 1) j, add_comm]

theorem choose_sum_aux (N j : ℕ) : ∀ d : ℕ,
    ∑ k ∈ range (N + 1), k.choose j * (N - k).choose d = (N + 1).choose (j + d + 1) := by
  induction N with
  | zero =>
    intro d
    rw [Finset.sum_range_one]
    cases j with
    | zero =>
      cases d with
      | zero => simp
      | succ d => simp [Nat.choose_succ_succ]
    | succ j =>
      rw [Nat.choose_zero_succ, zero_mul]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | succ N ih =>
    intro d
    cases d with
    | zero =>
      simp only [Nat.choose_zero_right, mul_one, add_zero]
      exact hockey (N + 1) j
    | succ d =>
      rw [Finset.sum_range_succ]
      have hlast : (N + 1 - (N + 1)).choose (d + 1) = 0 := by simp
      rw [hlast, mul_zero, add_zero]
      have hterm : ∀ k ∈ range (N + 1), k.choose j * (N + 1 - k).choose (d + 1) =
          k.choose j * (N - k).choose d + k.choose j * (N - k).choose (d + 1) := by
        intro k hk
        have hk' : N + 1 - k = (N - k) + 1 := by
          have h1 := Finset.mem_range.mp hk
          omega
        rw [hk', Nat.choose_succ_succ, mul_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ih d, ih (d + 1)]
      rw [show j + (d + 1) + 1 = (j + d + 1) + 1 by ring, Nat.choose_succ_succ (N + 1) (j + d + 1)]

theorem choose_sum_identity (n j d : ℕ) :
    ∑ k ∈ range n, (n - k - 1).choose d * k.choose j = n.choose (d + 1 + j) := by
  cases n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | succ N =>
    rw [show d + 1 + j = j + d + 1 by ring, ← choose_sum_aux N j d]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show N + 1 - k - 1 = N - k by omega, mul_comm]

theorem tri_unique (n : ℕ) (z : ℕ → ℤ)
    (h : ∀ j, ∑ k ∈ range n, z k * (k.choose j : ℤ) = 0) : ∀ k, k < n → z k = 0 := by
  have key : ∀ m k, k < n → n ≤ k + m → z k = 0 := by
    intro m
    induction m with
    | zero =>
      intro k hk hn
      omega
    | succ m ih =>
      intro k hk hn
      have hj := h k
      rw [Finset.sum_eq_single k] at hj
      · simpa using hj
      · intro k' hk' hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Nat.choose_eq_zero_of_lt hlt]
          simp
        · rw [ih k' (Finset.mem_range.mp hk') (by omega)]
          simp
      · intro hk'
        exact absurd (Finset.mem_range.mpr hk) hk'
  intro k hk
  exact key n k hk (by omega)

theorem counting (n d : ℕ) (M : Finset (Fin n) → Finset (Fin n))
    (h1 : ∀ T : Finset (Fin n), T.card = d + 1 → Disjoint (M T) T)
    (h2 : ∀ U : Finset (Fin n), d + 1 ≤ U.card → ∃ T, T ⊆ U ∧ T.card = d + 1 ∧ U \ T ⊆ M T)
    (h3 : ∀ U T T' : Finset (Fin n), T ⊆ U → T' ⊆ U → T.card = d + 1 → T'.card = d + 1 →
      U \ T ⊆ M T → U \ T' ⊆ M T' → T = T')
    (k : ℕ) (hk : k < n) :
    ((powersetCard (d + 1) (univ : Finset (Fin n))).filter (fun T => (M T).card = k)).card =
      (n - k - 1).choose d := by
  classical
  have hPmem : ∀ T, T ∈ powersetCard (d + 1) (univ : Finset (Fin n)) ↔ T.card = d + 1 := by
    intro T
    rw [Finset.mem_powersetCard]
    exact ⟨fun h => h.2, fun h => ⟨Finset.subset_univ _, h⟩⟩
  have hcount : ∀ j, ∑ T ∈ powersetCard (d + 1) (univ : Finset (Fin n)),
      ((M T).card).choose j = n.choose (d + 1 + j) := by
    intro j
    have hb : ((powersetCard (d + 1) (univ : Finset (Fin n))).sigma
        (fun T => powersetCard j (M T))).card =
        (powersetCard (d + 1 + j) (univ : Finset (Fin n))).card := by
      apply Finset.card_bij (fun x _ => x.1 ∪ x.2)
      · intro x hx
        rw [Finset.mem_sigma] at hx
        have hx1 := (hPmem x.1).mp hx.1
        have hx2 := Finset.mem_powersetCard.mp hx.2
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_union_of_disjoint
          (Disjoint.symm (Finset.disjoint_of_subset_left hx2.1 (h1 x.1 hx1))), hx1, hx2.2]
      · intro x hx y hy hxy
        rw [Finset.mem_sigma] at hx hy
        have hx1 := (hPmem x.1).mp hx.1
        have hy1 := (hPmem y.1).mp hy.1
        have hx2 := Finset.mem_powersetCard.mp hx.2
        have hy2 := Finset.mem_powersetCard.mp hy.2
        have dx : Disjoint x.2 x.1 := Finset.disjoint_of_subset_left hx2.1 (h1 x.1 hx1)
        have dy : Disjoint y.2 y.1 := Finset.disjoint_of_subset_left hy2.1 (h1 y.1 hy1)
        have ex : (x.1 ∪ x.2) \ x.1 = x.2 := by
          rw [Finset.union_sdiff_left]
          exact Finset.sdiff_eq_self_of_disjoint dx
        have ey : (y.1 ∪ y.2) \ y.1 = y.2 := by
          rw [Finset.union_sdiff_left]
          exact Finset.sdiff_eq_self_of_disjoint dy
        have hxy' : x.1 ∪ x.2 = y.1 ∪ y.2 := hxy
        have e1 : x.1 = y.1 := by
          apply h3 (x.1 ∪ x.2) x.1 y.1 Finset.subset_union_left
            (by rw [hxy']; exact Finset.subset_union_left) hx1 hy1
          · rw [ex]
            exact hx2.1
          · rw [hxy', ey]
            exact hy2.1
        have e2 : x.2 = y.2 := by rw [← ex, ← ey, hxy', e1]
        cases x
        cases y
        simp only at e1 e2
        subst e1
        subst e2
        rfl
      · intro Uu hUu
        have hUc := (Finset.mem_powersetCard.mp hUu).2
        obtain ⟨T, hTU, hTc, hsub⟩ := h2 Uu (by omega)
        refine ⟨⟨T, Uu \ T⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma]
          refine ⟨(hPmem T).mpr hTc, Finset.mem_powersetCard.mpr ⟨hsub, ?_⟩⟩
          rw [Finset.card_sdiff_of_subset hTU, hUc, hTc]
          omega
        · exact Finset.union_sdiff_of_subset hTU
    rw [Finset.card_sigma] at hb
    simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hb
    exact hb
  have hlt : ∀ T ∈ powersetCard (d + 1) (univ : Finset (Fin n)), (M T).card ∈ range n := by
    intro T hT
    have hTc := (hPmem T).mp hT
    have h4 := Finset.card_le_univ (M T ∪ T)
    rw [Finset.card_union_of_disjoint (h1 T hTc), hTc, Fintype.card_fin] at h4
    exact Finset.mem_range.mpr (by omega)
  have hfib : ∀ j, ∑ T ∈ powersetCard (d + 1) (univ : Finset (Fin n)), ((M T).card).choose j =
      ∑ k ∈ range n, ((powersetCard (d + 1) (univ : Finset (Fin n))).filter
        (fun T => (M T).card = k)).card * k.choose j := by
    intro j
    rw [← Finset.sum_fiberwise_of_maps_to hlt (fun T => ((M T).card).choose j)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have h5 : ∀ T ∈ (powersetCard (d + 1) (univ : Finset (Fin n))).filter
        (fun T => (M T).card = k), ((M T).card).choose j = k.choose j := by
      intro T hT
      rw [(Finset.mem_filter.mp hT).2]
    rw [Finset.sum_congr rfl h5, Finset.sum_const, smul_eq_mul]
  have hz := tri_unique n (fun k => (((powersetCard (d + 1) (univ : Finset (Fin n))).filter
      (fun T => (M T).card = k)).card : ℤ) - ((n - k - 1).choose d : ℤ)) (by
    intro j
    have e1 := (hfib j).symm.trans ((hcount j).trans (choose_sum_identity n j d).symm)
    have e2 : ∑ k ∈ range n, (((powersetCard (d + 1) (univ : Finset (Fin n))).filter
        (fun T => (M T).card = k)).card : ℤ) * (k.choose j : ℤ) =
        ∑ k ∈ range n, ((n - k - 1).choose d : ℤ) * (k.choose j : ℤ) := by
      exact_mod_cast e1
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [e2, sub_self]) k hk
  have hz' : (((powersetCard (d + 1) (univ : Finset (Fin n))).filter
      (fun T => (M T).card = k)).card : ℤ) - ((n - k - 1).choose d : ℤ) = 0 := hz
  exact_mod_cast sub_eq_zero.mp hz'

theorem OMA.solution : type_of% @OMA.S_mo_60518.main := by
  intro d n a b ha hgp k hk
  obtain ⟨gp1, gp2, gp3⟩ := hgp
  classical
  have gp3' : ∀ S : Finset (Fin n), S.card = d + 2 →
      ¬ ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
        0 < r ∧ ∀ i ∈ S, |inner ℝ (a i) c - b i| = r := by
    intro S hS hex
    obtain ⟨c, r, hr, h⟩ := hex
    exact gp3 S hS ⟨c, r, hr, fun i hi => by rw [hp_infDist _ _ (ha i)]; exact h i hi⟩
  have hinsc : ∀ (T : Finset (Fin n)) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      IsInscribedBall a b T c r ↔
      (0 < r ∧ (∀ i ∈ T, |inner ℝ (a i) c - b i| = r) ∧
        Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) |
          ∀ i ∈ T, 0 < (inner ℝ (a i) x - b i) * (inner ℝ (a i) c - b i)}) := by
    intro T c r
    constructor
    · intro h
      obtain ⟨hr, h, hb⟩ := h
      refine ⟨hr, fun i hi => ?_, hb⟩
      rw [← hp_infDist _ _ (ha i)]
      exact h i hi
    · intro h
      obtain ⟨hr, h, hb⟩ := h
      refine ⟨hr, fun i hi => ?_, hb⟩
      rw [hp_infDist _ _ (ha i)]
      exact h i hi
  have hex : ∀ T : Finset (Fin n), T.card = d + 1 →
      ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
        0 < r ∧ (∀ i ∈ T, |inner ℝ (a i) c - b i| = r) ∧
        Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) |
          ∀ i ∈ T, 0 < (inner ℝ (a i) x - b i) * (inner ℝ (a i) c - b i)} := by
    intro T hT
    obtain ⟨T', hT'T, hT'c, c, r, h, -⟩ := kl_exist a b gp1 gp2 gp3' T (by omega)
    have hTT : T' = T := Finset.eq_of_subset_of_card_le hT'T (by omega)
    rw [hTT] at h
    exact ⟨c, r, h⟩
  choose! cc rr hcr using hex
  have hMmem : ∀ T i, i ∈ (univ : Finset (Fin n)).filter
      (fun i => |inner ℝ (a i) (cc T) - b i| < rr T) ↔
      |inner ℝ (a i) (cc T) - b i| < rr T := by
    intro T i
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hsetM : ∀ T, {i : Fin n |
      (hyperplane (a i) (b i) ∩ Metric.ball (cc T) (rr T)).Nonempty} =
      ↑((univ : Finset (Fin n)).filter (fun i => |inner ℝ (a i) (cc T) - b i| < rr T)) := by
    intro T
    ext i
    rw [Set.mem_ofPred_eq, hp_ball _ _ (ha i), Finset.mem_coe, hMmem]
  have huniq : ∀ (T : Finset (Fin n)) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      T.card = d + 1 →
      (0 < r ∧ (∀ i ∈ T, |inner ℝ (a i) c - b i| = r) ∧
        Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) |
          ∀ i ∈ T, 0 < (inner ℝ (a i) x - b i) * (inner ℝ (a i) c - b i)}) →
      c = cc T ∧ r = rr T := by
    intro T c r hT h
    obtain ⟨hr, htan, hbd⟩ := h
    obtain ⟨hr', htan', hbd'⟩ := hcr T hT
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := kl_uniq a b T T T c (cc T) r (rr T) (Finset.Subset.refl _) (Finset.Subset.refl _)
      hne hne le_rfl hr htan hbd hr' htan' hbd' (by simp) (by simp)
    exact ⟨h1.2.1, h1.2.2⟩
  have hset : {T : Finset (Fin n) | T.card = d + 1 ∧
      ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ), IsInscribedBall a b T c r ∧
        Set.ncard {i : Fin n | (hyperplane (a i) (b i) ∩ Metric.ball c r).Nonempty} = k} =
      ↑((powersetCard (d + 1) (univ : Finset (Fin n))).filter
        (fun T => ((univ : Finset (Fin n)).filter
          (fun i => |inner ℝ (a i) (cc T) - b i| < rr T)).card = k)) := by
    ext T
    rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · intro h
      obtain ⟨hT, c, r, hI, hn⟩ := h
      obtain ⟨hc, hr⟩ := huniq T c r hT ((hinsc T c r).mp hI)
      rw [hc, hr, hsetM T, Set.ncard_coe_finset] at hn
      exact ⟨⟨Finset.subset_univ _, hT⟩, hn⟩
    · intro h
      obtain ⟨⟨-, hT⟩, hM⟩ := h
      refine ⟨hT, cc T, rr T, (hinsc T _ _).mpr (hcr T hT), ?_⟩
      rw [hsetM T, Set.ncard_coe_finset]
      exact hM
  rw [hset, Set.ncard_coe_finset]
  apply counting n d (fun T => (univ : Finset (Fin n)).filter
    (fun i => |inner ℝ (a i) (cc T) - b i| < rr T))
  · intro T hT
    rw [Finset.disjoint_left]
    intro i hiM hiT
    have h1 := (hMmem T i).mp hiM
    rw [(hcr T hT).2.1 i hiT] at h1
    exact lt_irrefl _ h1
  · intro U hU
    obtain ⟨T, hTU, hTc, c, r, h, hout⟩ := kl_exist a b gp1 gp2 gp3' U hU
    obtain ⟨hc, hr⟩ := huniq T c r hTc h
    rw [hc, hr] at hout
    exact ⟨T, hTU, hTc, fun i hi => (hMmem T i).mpr (hout i hi)⟩
  · intro U T T' hTU hT'U hTc hT'c hsub hsub'
    obtain ⟨hr, htan, hbd⟩ := hcr T hTc
    obtain ⟨hr', htan', hbd'⟩ := hcr T' hT'c
    exact (kl_uniq a b U T T' (cc T) (cc T') (rr T) (rr T') hTU hT'U
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) (by omega)
      hr htan hbd hr' htan' hbd'
      (fun i hi => (hMmem T i).mp (hsub hi)) (fun i hi => (hMmem T' i).mp (hsub' hi))).1
  · omega
