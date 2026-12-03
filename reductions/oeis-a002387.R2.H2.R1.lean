import OMAReductions.R_oeis_a002387_R2

-- Reduction oeis-a002387.R2.H2.R1 of step oeis-a002387.R2.H2
-- Credit: @joce

namespace OMA.R_oeis_a002387_R2_H2_R1

open Finset Filter Real
open scoped Topology

noncomputable section




private def envelope (x : ℝ) : ℝ := x^2+x+1/3-1/(90*(x+1)^2)

private theorem envelope_pos {x : ℝ} (hx : 0 ≤ x) : 0 < envelope x := by
  have h1 : 1 ≤ (x+1)^2 := by nlinarith [sq_nonneg x]
  have hp : 0 < 90*(x+1)^2 := by positivity
  have hb : (1 : ℝ)/(90*(x+1)^2) ≤ 1/90 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  unfold envelope
  nlinarith [sq_nonneg x]

private def taylorSix (m : ℝ) : ℝ :=
  1+2/m+2/m^2+4/(3*m^3)+2/(3*m^4)+4/(15*m^5)+4/(45*m^6)

private theorem taylor_le_exp {m : ℝ} (hm : 0 < m) : taylorSix m ≤ Real.exp (2/m) := by
  have H := Real.sum_le_exp_of_nonneg (x := 2/m) (by positivity) 7
  convert H using 1
  unfold taylorSix
  norm_num [sum_range_succ, Nat.factorial]
  field_simp
  ring

private theorem envelope_step {m : ℝ} (hm : 1 ≤ m) :
    envelope m ≤ envelope (m-1) * Real.exp (2/m) := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m+1 := by positivity
  have hx : 0 ≤ m-1 := by linarith
  have hmul : 0 < 4050*m^8*(m+1)^2 := by positivity
  have hc :
      (4050*m^8*(m+1)^2)*(envelope (m-1)*taylorSix m-envelope m) =
        641+3068*(m-1)+6221*(m-1)^2+6948*(m-1)^3+
          4485*(m-1)^4+1560*(m-1)^5+225*(m-1)^6 := by
    simp only [envelope,taylorSix,sub_add_cancel]
    field_simp
    ring
  have hpos :
      0 ≤ (4050*m^8*(m+1)^2)*(envelope (m-1)*taylorSix m-envelope m) := by
    rw [hc]
    positivity
  have hp : envelope m ≤ envelope (m-1)*taylorSix m :=
    sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hmul).mp hpos)
  exact hp.trans (mul_le_mul_of_nonneg_left (taylor_le_exp hm0) (envelope_pos hx).le)

private theorem harmonic_envelope_step (k : ℕ) :
    (harmonic k : ℝ)-Real.log (envelope k)/2 ≤
      (harmonic (k+1) : ℝ)-Real.log (envelope (k+1 : ℕ))/2 := by
  have hk : (0 : ℝ) ≤ k := by positivity
  have hn : (1 : ℝ) ≤ (k : ℝ)+1 := by linarith
  have H := envelope_step hn
  rw [add_sub_cancel_right] at H
  have hp := envelope_pos hk
  have hq := envelope_pos (show 0 ≤ (k : ℝ)+1 by positivity)
  have hlog := Real.log_le_log hq H
  rw [Real.log_mul hp.ne' (Real.exp_ne_zero _),Real.log_exp] at hlog
  rw [harmonic_succ]
  push_cast
  simp only [div_eq_mul_inv] at hlog
  linarith

private theorem envelope_ratio_limit :
    Tendsto (fun k : ℕ => envelope (k : ℝ)/((k : ℝ)+1)^2) atTop (𝓝 1) := by
  have hN : Tendsto (fun k : ℕ => (k : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have it := tendsto_inv_atTop_zero.comp hN
  have ht : Tendsto (fun k : ℕ =>
      1-((k : ℝ)+1)⁻¹+(((k : ℝ)+1)⁻¹)^2/3-(((k : ℝ)+1)⁻¹)^4/90) atTop (𝓝 1) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    convert (((hone.sub it).add ((it.pow 2).div_const 3)).sub
      ((it.pow 4).div_const 90)) using 1
    all_goals norm_num
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  have hp : 0 < (k : ℝ)+1 := by positivity
  dsimp [envelope]
  field_simp
  ring

private theorem harmonic_envelope_limit :
    Tendsto (fun k : ℕ => (harmonic k : ℝ)-Real.log (envelope k)/2)
      atTop (𝓝 eulerMascheroniConstant) := by
  have hLog := envelope_ratio_limit.log (by norm_num : (1 : ℝ) ≠ 0)
  have hLim := tendsto_harmonic_sub_log_add_one.sub (hLog.div_const 2)
  have h' : Tendsto (fun k : ℕ => ((harmonic k : ℝ)-Real.log ((k : ℝ)+1)) -
      Real.log (envelope k/((k : ℝ)+1)^2)/2) atTop (𝓝 eulerMascheroniConstant) := by
    simpa only [Real.log_one,zero_div,sub_zero] using hLim
  refine h'.congr' (Eventually.of_forall fun k => ?_)
  have hp : 0 < (k : ℝ)+1 := by positivity
  have hq := envelope_pos (show 0 ≤ (k : ℝ) by positivity)
  rw [Real.log_div hq.ne' (pow_ne_zero _ hp.ne'),Real.log_pow]
  ring

private theorem exp_harmonic_upper (k : ℕ) :
    Real.exp (2*((harmonic k : ℝ)-eulerMascheroniConstant)) ≤ envelope k := by
  have hmono : Monotone (fun k : ℕ => (harmonic k : ℝ)-Real.log (envelope k)/2) :=
    monotone_nat_of_le_succ harmonic_envelope_step
  have hl : (harmonic k : ℝ)-Real.log (envelope k)/2 ≤ eulerMascheroniConstant :=
    ge_of_tendsto harmonic_envelope_limit (eventually_ge_atTop k |>.mono fun _ h => hmono h)
  have hh : 2*((harmonic k : ℝ)-eulerMascheroniConstant) ≤ Real.log (envelope k) := by linarith
  exact (Real.le_log_iff_exp_le (envelope_pos (by positivity))).mp hh







private def lowerEnvelope (x : ℝ) : ℝ := x^2+x+1/3-1/(90*x^2)

private theorem lowerEnvelope_pos {x : ℝ} (hx : 1 ≤ x) : 0 < lowerEnvelope x := by
  have hx0 : 0 ≤ x := by linarith
  have hx2 : 1 ≤ x^2 := by nlinarith [sq_nonneg (x-1)]
  have hb : (1 : ℝ)/(90*x^2) ≤ 1/90 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  unfold lowerEnvelope
  nlinarith [sq_nonneg x]

private def taylorUpper (m : ℝ) : ℝ :=
  1+2/m+2/m^2+4/(3*m^3)+2/(3*m^4)+4/(15*m^5)+14/(135*m^6)

private theorem exp_le_taylor {m : ℝ} (hm : 2 ≤ m) :
    Real.exp (2/m) ≤ taylorUpper m := by
  have hm0 : 0 < m := by linarith
  have h1 : (0 : ℝ) ≤ 2/m := by positivity
  have h2 : (2 : ℝ)/m ≤ 1 := (div_le_iff₀ hm0).mpr (by linarith)
  have H := Real.exp_bound' h1 h2 (n := 6) (by decide)
  convert H using 1
  unfold taylorUpper
  norm_num [sum_range_succ, Nat.factorial]
  field_simp
  ring

private theorem lower_envelope_step {m : ℝ} (hm : 2 ≤ m) :
    lowerEnvelope (m-1)*Real.exp (2/m) ≤ lowerEnvelope m := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m-1 := by linarith
  have hx : 0 ≤ m-2 := by linarith
  have hm' : 1 ≤ m-1 := by linarith
  have hmul : 0 < 12150*m^8*(m-1)^2 := by positivity
  have hc :
      (12150*m^8*(m-1)^2)*(lowerEnvelope m-lowerEnvelope (m-1)*taylorUpper m) =
        56264+161768*(m-2)+191690*(m-2)^2+119376*(m-2)^3+
          40890*(m-2)^4+7200*(m-2)^5+495*(m-2)^6 := by
    simp only [lowerEnvelope,taylorUpper]
    field_simp
    ring
  have hpos :
      0 ≤ (12150*m^8*(m-1)^2)*(lowerEnvelope m-lowerEnvelope (m-1)*taylorUpper m) := by
    rw [hc]
    positivity
  have hp : lowerEnvelope (m-1)*taylorUpper m ≤ lowerEnvelope m :=
    sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hmul).mp hpos)
  exact (mul_le_mul_of_nonneg_left (exp_le_taylor hm) (lowerEnvelope_pos hm').le).trans hp

private theorem harmonic_lower_step {k : ℕ} (hk : 1 ≤ k) :
    (harmonic (k+1) : ℝ)-Real.log (lowerEnvelope (k+1 : ℕ))/2 ≤
      (harmonic k : ℝ)-Real.log (lowerEnvelope k)/2 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : (2 : ℝ) ≤ (k : ℝ)+1 := by linarith
  have H := lower_envelope_step hn
  rw [add_sub_cancel_right] at H
  have hp := lowerEnvelope_pos hkR
  have hq := lowerEnvelope_pos (show 1 ≤ (k : ℝ)+1 by linarith)
  have hProd := mul_pos hp (Real.exp_pos (2/((k : ℝ)+1)))
  have hlog := Real.log_le_log hProd H
  rw [Real.log_mul hp.ne' (Real.exp_ne_zero _),Real.log_exp] at hlog
  rw [harmonic_succ]
  push_cast
  simp only [div_eq_mul_inv] at hlog
  linarith

private theorem lower_envelope_ratio_limit :
    Tendsto (fun k : ℕ => lowerEnvelope (k : ℝ)/(k : ℝ)^2) atTop (𝓝 1) := by
  have hN : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have it := tendsto_inv_atTop_zero.comp hN
  have ht : Tendsto (fun k : ℕ =>
      1+(k : ℝ)⁻¹+((k : ℝ)⁻¹)^2/3-((k : ℝ)⁻¹)^4/90) atTop (𝓝 1) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    convert (((hone.add it).add ((it.pow 2).div_const 3)).sub
      ((it.pow 4).div_const 90)) using 1
    all_goals norm_num
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  dsimp [lowerEnvelope]
  field_simp

private theorem harmonic_lower_limit :
    Tendsto (fun k : ℕ => (harmonic k : ℝ)-Real.log (lowerEnvelope k)/2)
      atTop (𝓝 eulerMascheroniConstant) := by
  have hLog := lower_envelope_ratio_limit.log (by norm_num : (1 : ℝ) ≠ 0)
  have hLim := tendsto_harmonic_sub_log.sub (hLog.div_const 2)
  have h' : Tendsto (fun k : ℕ => ((harmonic k : ℝ)-Real.log (k : ℝ)) -
      Real.log (lowerEnvelope k/(k : ℝ)^2)/2) atTop (𝓝 eulerMascheroniConstant) := by
    simpa only [Real.log_one,zero_div,sub_zero] using hLim
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have hq := lowerEnvelope_pos (show (1 : ℝ) ≤ k by exact_mod_cast hk)
  rw [Real.log_div hq.ne' (pow_ne_zero _ hp.ne'),Real.log_pow]
  ring

private theorem exp_harmonic_lower {k : ℕ} (hk : 1 ≤ k) :
    lowerEnvelope k ≤ Real.exp (2*((harmonic k : ℝ)-eulerMascheroniConstant)) := by
  let g (n : ℕ) := (harmonic n : ℝ)-Real.log (lowerEnvelope n)/2
  have anti : Antitone (fun n : ℕ => g (n+1)) :=
    antitone_nat_of_succ_le fun n => harmonic_lower_step (by omega : 1 ≤ n+1)
  have hl : eulerMascheroniConstant ≤ g k := by
    apply le_of_tendsto harmonic_lower_limit
    filter_upwards [eventually_ge_atTop k] with n hn
    have H := anti (show k-1 ≤ n-1 by omega)
    simpa only [Nat.sub_add_cancel hk,Nat.sub_add_cancel (hk.trans hn)] using H
  have hh : Real.log (lowerEnvelope k) ≤ 2*((harmonic k : ℝ)-eulerMascheroniConstant) := by
    dsimp [g] at hl
    linarith
  have hExp := Real.exp_le_exp.mpr hh
  rwa [Real.exp_log (lowerEnvelope_pos (show (1 : ℝ) ≤ k by exact_mod_cast hk))] at hExp







private def taylorRational (z : ℚ) : ℚ :=
  ∑ j ∈ range 23, z^j/j.factorial

private def errorRational (z : ℚ) : ℚ :=
  z^23*24/(Nat.factorial 23*23 : ℕ)

private theorem scaled_exp {z : ℚ} {m : ℕ} (hm : 0 < m) :
    (Real.exp ((z : ℝ)/m))^m = Real.exp (z : ℝ) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.exp_nat_mul]
  congr 1
  field_simp

private theorem exp_cert_lower {z lo : ℚ} {m : ℕ} (hm : 0 < m)
    (hz : 0 ≤ z) (hlo : 0 ≤ lo) (hc : lo ≤ taylorRational (z/m)) :
    (lo : ℝ)^m ≤ Real.exp (z : ℝ) := by
  rw [← scaled_exp hm]
  have hcr := (Rat.cast_le (K := ℝ)).mpr hc
  unfold taylorRational at hcr
  push_cast at hcr
  exact pow_le_pow_left₀ (by exact_mod_cast hlo)
    (hcr.trans (Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (z : ℝ)/m) 23)) _

private theorem exp_cert_upper {z hi : ℚ} {m : ℕ} (hm : 0 < m)
    (hz : 0 ≤ z) (hzm : z ≤ m)
    (hc : taylorRational (z/m)+errorRational (z/m) ≤ hi) :
    Real.exp (z : ℝ) ≤ (hi : ℝ)^m := by
  rw [← scaled_exp hm]
  have hcr := (Rat.cast_le (K := ℝ)).mpr hc
  unfold taylorRational errorRational at hcr
  push_cast at hcr
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hzr : (z : ℝ) ≤ m := by exact_mod_cast hzm
  have hout : (z : ℝ)/m ≤ 1 := (div_le_iff₀ hmr).mpr (by simpa using hzr)
  have hh := Real.exp_bound' (show (0 : ℝ) ≤ (z : ℝ)/m by positivity) hout
      (n := 23) (by decide)
  norm_num [Nat.factorial] at hh hcr
  exact pow_le_pow_left₀ (Real.exp_pos _).le (hh.trans hcr) _

private def gammaLo : ℚ := 57721566490153260/100000000000000000
private def gammaHi : ℚ := 57721566490153310/100000000000000000
private def hLo : ℚ := 681651653454972310901/100000000000000000000
private def hHi : ℚ := 681651653454972310902/100000000000000000000
private def eLo : ℚ := 21812816321441151363697/10000000000000000000000
private def eHi : ℚ := 21812816321441150000425/10000000000000000000000

private theorem gamma_within_certificate :
    (gammaLo : ℝ) ≤ eulerMascheroniConstant ∧
      eulerMascheroniConstant ≤ (gammaHi : ℝ) := by
  have h0 : hLo ≤ harmonic 512 := by decide +kernel
  have h1 : harmonic 512 ≤ hHi := by decide +kernel
  have h0r : (hLo : ℝ) ≤ (harmonic 512 : ℝ) := by exact_mod_cast h0
  have h1r : (harmonic 512 : ℝ) ≤ (hHi : ℝ) := by exact_mod_cast h1
  have hExpL := exp_cert_lower (m := 16) (z := 2*(hLo-gammaLo)) (lo := eLo)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hExpU := exp_cert_upper (m := 16) (z := 2*(hHi-gammaHi)) (hi := eHi)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hA : (512^2+512+1/3-1/(90*(512+1)^2) : ℚ) ≤ eLo^16 := by decide +kernel
  have hB : eHi^16 ≤ (512^2+512+1/3-1/(90*512^2) : ℚ) := by decide +kernel
  have hAr : envelope 512 ≤ (eLo : ℝ)^16 := by
    unfold envelope
    have HH := (Rat.cast_le (K := ℝ)).mpr hA
    push_cast at HH
    exact HH
  have hBr : (eHi : ℝ)^16 ≤ lowerEnvelope 512 := by
    unfold lowerEnvelope
    have HH := (Rat.cast_le (K := ℝ)).mpr hB
    push_cast at HH
    exact HH
  have hU := ((exp_harmonic_upper 512).trans hAr).trans hExpL
  have hL := (hExpU.trans hBr).trans (exp_harmonic_lower (show 1 ≤ (512 : ℕ) by decide))
  have hUl := Real.exp_le_exp.mp hU
  have hLl := Real.exp_le_exp.mp hL
  push_cast at hUl hLl
  constructor <;> linarith






private theorem strip_empty_of_numbers {n j : ℕ} {lo hi : ℚ}
    (hn : 1 < n) (hn' : n ≤ 34) (hl : 0 ≤ lo)
    (hLt : lo ≤ taylorRational (2*((n : ℚ)-gammaHi)/128))
    (hUt : taylorRational (2*((n : ℚ)-gammaLo)/128) +
        errorRational (2*((n : ℚ)-gammaLo)/128) ≤ hi)
    (hQ : (j : ℚ)^2+j+1/3 ≤ lo^128)
    (hL : hi^128 ≤ ((j : ℚ)+1)^2+(j+1:ℕ)+1/3-1/(27*((j : ℚ)+2)^2)) :
    ∀ k : ℕ,
      (k : ℝ)^2+k+1/3-1/(27*((k : ℝ)+1)^2) <
        Real.exp (2*((n : ℝ)-eulerMascheroniConstant)) →
      Real.exp (2*((n : ℝ)-eulerMascheroniConstant)) < (k : ℝ)^2+k+1/3 →
      False := by
  have hnQ : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hnQu : (n : ℚ) ≤ 34 := by exact_mod_cast hn'
  have hg1 : gammaHi < 1 := by decide +kernel
  have hg2 : 0 ≤ gammaLo := by decide +kernel
  have hg3 : gammaLo ≤ 1 := by decide +kernel
  have eL := exp_cert_lower (m := 128) (by decide) (z := 2*((n : ℚ)-gammaHi)) (by linarith) hl hLt
  have eU := exp_cert_upper (m := 128) (by decide) (z := 2*((n : ℚ)-gammaLo)) (by linarith only [hnQ,hg3]) (by push_cast; linarith only [hnQu,hg2]) hUt
  push_cast at eL eU
  obtain ⟨hgL,hgU⟩ := gamma_within_certificate
  have eNLo := eL.trans (Real.exp_le_exp.mpr (by linarith :
    2*((n : ℝ)-(gammaHi : ℝ)) ≤ 2*((n : ℝ)-eulerMascheroniConstant)))
  have eNHi := (Real.exp_le_exp.mpr (by linarith :
    2*((n : ℝ)-eulerMascheroniConstant) ≤ 2*((n : ℝ)-(gammaLo : ℝ)))).trans eU
  have hQr := (Rat.cast_le (K := ℝ)).mpr hQ
  push_cast at hQr
  have hLr := (Rat.cast_le (K := ℝ)).mpr hL
  push_cast at hLr
  intro k hkL hkQ
  have hkj : j < k := by
    by_contra! h
    have hR : (k : ℝ) ≤ j := by exact_mod_cast h
    have hPow := pow_le_pow_left₀ (show (0 : ℝ) ≤ k by positivity) hR 2
    linarith [hQr.trans eNLo]
  have hjk : (j : ℝ)+1 ≤ k := by exact_mod_cast hkj
  have hp := pow_le_pow_left₀ (show (0 : ℝ) ≤ (j : ℝ)+1 by positivity) hjk 2
  have hc := pow_le_pow_left₀ (show (0 : ℝ) ≤ (j : ℝ)+2 by positivity)
    (show (j : ℝ)+2 ≤ (k : ℝ)+1 by linarith) 2
  have hfrac : (1 : ℝ)/(27*((k : ℝ)+1)^2) ≤ 1/(27*((j : ℝ)+2)^2) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith
  linarith [eNHi.trans hLr]


set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem strip_empty_finite {n : ℕ} (hn : 1 < n) (hsmall : n ≤ 34) :
    ∀ k : ℕ,
      (k : ℝ)^2+k+1/3-1/(27*((k : ℝ)+1)^2) <
        Real.exp (2*((n : ℝ)-eulerMascheroniConstant)) →
      Real.exp (2*((n : ℝ)-eulerMascheroniConstant)) < (k : ℝ)^2+k+1/3 →
      False := by
  interval_cases n
  · exact strip_empty_of_numbers (n := 2) (j := 3) (lo := 10224799554143430495605/10000000000000000000000) (hi := 10224799554143430575487/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 3) (j := 10) (lo := 10385816717879355598204/10000000000000000000000) (hi := 10385816717879355679345/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 4) (j := 30) (lo := 10549369532987248713489/10000000000000000000000) (hi := 10549369532987248795907/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 5) (j := 82) (lo := 10715497930165993023630/10000000000000000000000) (hi := 10715497930165993107346/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 6) (j := 226) (lo := 10884242468931481385846/10000000000000000000000) (hi := 10884242468931481470880/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 7) (j := 615) (lo := 11055644347519043355123/10000000000000000000000) (hi := 11055644347519043441496/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 8) (j := 1673) (lo := 11229745412941812741978/10000000000000000000000) (hi := 11229745412941812829712/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 9) (j := 4549) (lo := 11406588171207491411390/10000000000000000000000) (hi := 11406588171207491500505/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 10) (j := 12366) (lo := 11586215797696003700726/10000000000000000000000) (hi := 11586215797696003791244/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 11) (j := 33616) (lo := 11768672147700575115259/10000000000000000000000) (hi := 11768672147700575207203/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 12) (j := 91379) (lo := 11954001767134808859175/10000000000000000000000) (hi := 11954001767134808952566/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 13) (j := 248396) (lo := 12142249903408374287597/10000000000000000000000) (hi := 12142249903408374382459/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 14) (j := 675213) (lo := 12333462516473962531042/10000000000000000000000) (hi := 12333462516473962627398/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 15) (j := 1835420) (lo := 12527686290048206357813/10000000000000000000000) (hi := 12527686290048206455687/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 16) (j := 4989190) (lo := 12724968643009303812463/10000000000000000000000) (hi := 12724968643009303911878/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 17) (j := 13562026) (lo := 12925357740974128309895/10000000000000000000000) (hi := 12925357740974128410875/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 18) (j := 36865411) (lo := 13128902508057651685506/10000000000000000000000) (hi := 13128902508057651788077/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 19) (j := 100210580) (lo := 13335652638817551212665/10000000000000000000000) (hi := 13335652638817551316851/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 20) (j := 272400599) (lo := 13545658610386916810689/10000000000000000000000) (hi := 13545658610386916916516/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 21) (j := 740461600) (lo := 13758971694798020590298/10000000000000000000000) (hi := 13758971694798020697790/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 22) (j := 2012783314) (lo := 13975643971500157530555/10000000000000000000000) (hi := 13975643971500157639741/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 23) (j := 5471312309) (lo := 14195728340074613462934/10000000000000000000000) (hi := 14195728340074613573839/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 24) (j := 14872568830) (lo := 14419278533149864665876/10000000000000000000000) (hi := 14419278533149864778528/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 25) (j := 40427833595) (lo := 14646349129520162258908/10000000000000000000000) (hi := 14646349129520162373333/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 26) (j := 109894245428) (lo := 14876995567470704240865/10000000000000000000000) (hi := 14876995567470704357092/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 27) (j := 298723530400) (lo := 15111274158312648454243/10000000000000000000000) (hi := 15111274158312648572301/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 28) (j := 812014744421) (lo := 15349242100131270989428/10000000000000000000000) (hi := 15349242100131271109345/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 29) (j := 2207284924202) (lo := 15590957491750626581076/10000000000000000000000) (hi := 15590957491750626702881/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 30) (j := 6000022499692) (lo := 15836479346918120406934/10000000000000000000000) (hi := 15836479346918120530657/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 31) (j := 16309752131261) (lo := 16085867608712454389769/10000000000000000000000) (hi := 16085867608712454515441/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 32) (j := 44334502845079) (lo := 16339183164178465638999/10000000000000000000000) (hi := 16339183164178465766650/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 33) (j := 120513673457547) (lo := 16596487859192430063308/10000000000000000000000) (hi := 16596487859192430192969/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact strip_empty_of_numbers (n := 34) (j := 327590128640499) (lo := 16857844513561460452612/10000000000000000000000) (hi := 16857844513561460584315/10000000000000000000000)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)


/-- Exclude the part of the original strip below the lower harmonic envelope. -/
def H1 : Prop :=
  ∀ n k : ℕ, 34 < n → 2 ≤ k →
    (k : ℝ)^2+k+1/3-1/(27*((k : ℝ)+1)^2) <
      exp (2*((n : ℝ)-eulerMascheroniConstant)) →
    (k : ℝ)^2+k+1/3-1/(90*(k : ℝ)^2) ≤
      exp (2*((n : ℝ)-eulerMascheroniConstant))

/-- Compare the rational harmonic number only inside the remaining narrow strip. -/
def H2 : Prop :=
  ∀ n k : ℕ, 34 < n → 2 ≤ k →
    (k : ℝ)^2+k+1/3-1/(90*(k : ℝ)^2) ≤
      exp (2*((n : ℝ)-eulerMascheroniConstant)) →
    exp (2*((n : ℝ)-eulerMascheroniConstant)) <
      (k : ℝ)^2+k+1/3-1/(90*((k : ℝ)+1)^2) →
    harmonic k ≤ (n : ℚ)

theorem main : H1 → H2 → OMA.R_oeis_a002387_R2.H2 := by
  intro hLower hThin n k hn horigL horigU
  by_cases hsmall : n ≤ 34
  · exact (strip_empty_finite hn hsmall k horigL horigU).elim
  have hbig : 34 < n := by omega
  by_cases hk : k ≤ 1
  · have hH : harmonic k ≤ (1 : ℚ) := by
      interval_cases k <;> norm_num [harmonic]
    exact hH.trans (by exact_mod_cast (show 1 ≤ n by omega))
  have hk2 : 2 ≤ k := by omega
  by_cases hE : envelope k ≤ exp (2*((n : ℝ)-eulerMascheroniConstant))
  · have he := Real.exp_le_exp.mp ((exp_harmonic_upper k).trans hE)
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    linarith
  · exact hThin n k hbig hk2 (hLower n k hbig hk2 horigL)
      (by simpa only [envelope] using lt_of_not_ge hE)

end
end OMA.R_oeis_a002387_R2_H2_R1

