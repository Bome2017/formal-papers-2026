module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sun Mao, Lei Liu, Kun Yang, F. Richard Yu, Duist Niyato, and Chau Yuen,
   "Resource Allocation for STAR-RIS-enhanced Metaverse Systems with Augmented Reality",
   arXiv:2602.17123 (v1), https://arxiv.org/abs/2602.17123v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2602_17123.ConvergenceComplexity
public import Papers.arxiv_2602_17123.Defs
public import Papers.arxiv_2602_17123.PowerControl
public import Papers.arxiv_2602_17123.ResourceAllocation
public import Papers.arxiv_2602_17123.StarRisBeamforming

/-!
# Formal Counterexample to Unqualified Finite-Time Global Optimality of Algorithm 2

Explicit, machine-verified counterexample on a genuine `StarRisNetwork` inhabitant (with all
physical and budget parameters strictly positive) to the unqualified finite-time global optimality
claim of Theorem 7 (`arXiv:2602.17123v1`, Section III-F, `main.tex:531-533`).

Even when every block of Algorithm 2 is solved to exact global optimality — transmit power control
(11), passive STAR-RIS beamforming (13) over all `StarRisConfig` configurations as well as its
full SDP relaxation (15) and exact rank-1 Algorithm 1 (18) for every penalty factor `ν > 0`,
closed-form local CPU frequency (21), BS computation allocation (24), and auxiliary update (30) —
the non-separable per-user energy constraint `E_{l,0} + E_{c,0} ≤ E_{0,max}` couples `f_{l,0}` and
`p_0` so a coordinatewise-globally-optimal stationary trajectory can remain strictly suboptimal.

## Main declarations

- `errataNetwork`: Single-user single-element constructively aligned STAR-RIS network with tight
  energy budget `E_{0,max} = 31 / 16`.
- `counterexample_theorem7_suboptimal_stationary`: Coordinatewise-globally-optimal stationary
  `Algorithm2Iterate` counterexample to Theorem 7 (`23 / 10` vs. feasible `9 / 4 < 23 / 10`).

## Source correspondence

- `counterexample_theorem7_suboptimal_stationary`: `arXiv:2602.17123v1`, Section III-F, Theorem 7.
-/

@[expose] public section

open scoped ComplexOrder BigOperators Matrix

namespace Papers.arxiv_2602_17123

/-! ### 2. Counterexample 2: Suboptimal Stationary Schedule for Algorithm 2 -/

/-- Single-user single-element STAR-RIS network with constructively aligned channels
(`h_d = h_r = h_{I,0} = 1`, maximum effective gain `|1 + 1|^2 = 4`) and tight user energy budget
`E_{0,max} = 31 / 16`, coupling local CPU frequency `f_{l,0}` and uplink transmit power `p_0`. -/
noncomputable def errataNetwork : StarRisNetwork 1 1 where
  bandwidth := 1
  noisePsd := 1
  switchedCap := 1
  pixelBits := 1
  bsMaxFreq := 1
  space := ![.reflect]
  directChannel := ![1]
  bsRisChannel := ![1]
  risUserChannel := ![1]
  workload := ![1]
  modelSize := ![1]
  cyclesPerBit := ![1]
  userMaxFreq := ![2]
  userMaxPower := ![4]
  userMaxEnergy := ![31 / 16]
  bandwidth_pos := zero_lt_one
  noisePsd_pos := zero_lt_one
  switchedCap_pos := zero_lt_one
  pixelBits_pos := zero_lt_one
  bsMaxFreq_pos := zero_lt_one
  workload_pos := fun k ↦ by obtain rfl : k = 0 := Subsingleton.elim k 0; exact zero_lt_one
  modelSize_pos := fun k ↦ by obtain rfl : k = 0 := Subsingleton.elim k 0; exact zero_lt_one
  cyclesPerBit_pos := fun k ↦ by obtain rfl : k = 0 := Subsingleton.elim k 0; exact zero_lt_one
  userMaxFreq_pos := fun k ↦ by obtain rfl : k = 0 := Subsingleton.elim k 0; norm_num
  userMaxPower_pos := fun k ↦ by obtain rfl : k = 0 := Subsingleton.elim k 0; norm_num
  userMaxEnergy_pos := fun k ↦ by obtain rfl : k = 0 := Subsingleton.elim k 0; norm_num

private noncomputable def errataStatSchedule : SdmaSchedule 1 1 where
  fL := ![5 / 4]
  p := ![3 / 4]
  cfg := StarRisConfig.reflectingOnly 1
  fS := ![1]

private noncomputable def errataOptSchedule : SdmaSchedule 1 1 where
  fL := ![1]
  p := ![15 / 4]
  cfg := StarRisConfig.reflectingOnly 1
  fS := ![1]

private lemma logb_two_four : Real.logb 2 4 = 2 := by
  have h : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  norm_num

private lemma logb_two_sixteen : Real.logb 2 16 = 4 := by
  have h : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [h, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  norm_num

private lemma errata_int_eq (p' : Fin 1 → ℝ) (cfg' : StarRisConfig 1) :
    sdmaInterference errataNetwork p' cfg' 0 = 1 := by
  rw [sdmaInterference_def]
  have herase : Finset.univ.erase (0 : Fin 1) = ∅ := by decide
  rw [herase, Finset.sum_empty, zero_add]
  norm_num [errataNetwork]

private lemma errata_gain_reflectingOnly :
    effectiveGain errataNetwork (StarRisConfig.reflectingOnly 1) 0 = 4 := by
  rw [effectiveGain_def, effectiveChannel_eq_sum, Fin.sum_univ_one]
  have hcoeff : (StarRisConfig.reflectingOnly 1).coeffVec (errataNetwork.space 0) 0 = 1 := by
    have hsp : errataNetwork.space 0 = .reflect := rfl
    rw [hsp, StarRisConfig.coeffVec_apply, StarRisConfig.amp_reflect, StarRisConfig.phase_reflect]
    have ha : (StarRisConfig.reflectingOnly 1).ampReflect 0 = 1 := rfl
    have hp : (StarRisConfig.reflectingOnly 1).phaseReflect 0 = 0 := rfl
    rw [ha, hp, Real.sqrt_one, Complex.ofReal_one, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one]
  have hd : errataNetwork.directChannel 0 = 1 := rfl
  have hr : errataNetwork.bsRisChannel 0 = 1 := rfl
  have hi : errataNetwork.risUserChannel 0 0 = 1 := rfl
  rw [hcoeff, hd, hr, hi]
  norm_num

private lemma errata_gain_le_four (cfg' : StarRisConfig 1) :
    effectiveGain errataNetwork cfg' 0 ≤ 4 := by
  rw [effectiveGain_def, effectiveChannel_eq_sum, Fin.sum_univ_one]
  have hsp : errataNetwork.space 0 = .reflect := rfl
  have hd : errataNetwork.directChannel 0 = 1 := rfl
  have hr : errataNetwork.bsRisChannel 0 = 1 := rfl
  have hi : errataNetwork.risUserChannel 0 0 = 1 := rfl
  rw [hsp, hd, hr, hi, star_one, one_mul, mul_one]
  have hnorm_c : ‖cfg'.coeffVec .reflect 0‖ ≤ 1 := by
    have hsq : ‖cfg'.coeffVec .reflect 0‖ ^ 2 = cfg'.ampReflect 0 := by
      rw [← Complex.normSq_eq_norm_sq, cfg'.normSq_coeffVec .reflect 0, StarRisConfig.amp_reflect]
    have hamp_le : cfg'.ampReflect 0 ≤ 1 := by
      linarith [cfg'.amp_sum_eq_one 0, cfg'.ampTransmit_nonneg 0]
    nlinarith [norm_nonneg (cfg'.coeffVec .reflect 0)]
  have hnorm : ‖(1 : ℂ) + cfg'.coeffVec .reflect 0‖ ≤ 2 := by
    calc
      ‖(1 : ℂ) + cfg'.coeffVec .reflect 0‖
        ≤ ‖(1 : ℂ)‖ + ‖cfg'.coeffVec .reflect 0‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  nlinarith [norm_nonneg ((1 : ℂ) + cfg'.coeffVec .reflect 0)]

private lemma errata_surr_eq (p' : Fin 1 → ℝ) (cfg' : StarRisConfig 1) :
    sdmaRateSurrogate errataNetwork p' cfg' ![1] 0 =
      Real.logb 2 (1 + p' 0 * effectiveGain errataNetwork cfg' 0) := by
  rw [sdmaRateSurrogate_def, sdmaSignalPlusInterference_def, errata_int_eq p' cfg']
  have hB : errataNetwork.bandwidth = 1 := rfl
  have hBN : errataNetwork.bandwidth * errataNetwork.noisePsd = 1 := by
    norm_num [errataNetwork]
  rw [hBN, hB, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, one_mul, Real.log_one, add_zero]
  rw [add_comm (p' 0 * effectiveGain errataNetwork cfg' 0) 1, Real.logb]
  ring

private lemma errata_power_log_lt {x : ℝ} (hx : 3 / 4 < x) :
    Real.logb 2 (1 + 4 * x) < (8 / 3 : ℝ) * x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  set u : ℝ := (1 + 4 * x) / 4
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
  have h4u : 1 + 4 * x = 4 * u := by
    dsimp only [u]
    ring
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h, Real.log_pow]
    norm_num
  have hlog_le : Real.log (1 + 4 * x) ≤ 2 * Real.log 2 + (x - 3 / 4) := by
    rw [h4u, Real.log_mul (by norm_num) hu_pos.ne', hlog4]
    have hu1 : u - 1 = x - 3 / 4 := by
      dsimp only [u]
      ring
    linarith
  rw [Real.logb, div_lt_iff₀ hlog2_pos]
  nlinarith

private lemma errataStat_loc0 : localLatency errataNetwork errataStatSchedule.fL 0 = 4 / 5 := by
  rw [localLatency_def]
  norm_num [errataStatSchedule, errataNetwork]

private lemma errataStat_edge0 : edgeLatency errataNetwork errataStatSchedule.fS 0 = 1 := by
  rw [edgeLatency_def]
  norm_num [errataStatSchedule, errataNetwork]

private lemma errataStat_locE0 : localEnergy errataNetwork errataStatSchedule.fL 0 = 25 / 16 := by
  rw [localEnergy_def]
  norm_num [errataStatSchedule, errataNetwork]

private lemma errataStat_num0 : errataNetwork.pixelBits * errataNetwork.modelSize 0 ^ 2 = 1 := by
  norm_num [errataNetwork]

private lemma errataStat_surr_val :
    sdmaRateSurrogate errataNetwork errataStatSchedule.p errataStatSchedule.cfg ![1] 0 = 2 := by
  have hcfg : errataStatSchedule.cfg = StarRisConfig.reflectingOnly 1 := rfl
  rw [errata_surr_eq, hcfg, errata_gain_reflectingOnly]
  have hp0 : errataStatSchedule.p 0 = 3 / 4 := rfl
  rw [hp0, show (1 : ℝ) + 3 / 4 * 4 = 4 by norm_num, logb_two_four]

private lemma errataStat_t_ge_of_rate_le_two {t' r : ℝ}
    (hdt : localLatency errataNetwork errataStatSchedule.fL 0 +
      edgeLatency errataNetwork errataStatSchedule.fS 0 < t')
    (hT : errataNetwork.pixelBits * errataNetwork.modelSize 0 ^ 2 /
      (t' - localLatency errataNetwork errataStatSchedule.fL 0 -
        edgeLatency errataNetwork errataStatSchedule.fS 0) ≤ r)
    (hr : r ≤ 2) :
    (23 / 10 : ℝ) ≤ t' := by
  rw [errataStat_loc0, errataStat_edge0] at hdt hT
  rw [errataStat_num0] at hT
  have hdt0 : 0 < t' - 4 / 5 - 1 := by linarith
  have h1 : 1 / (t' - 4 / 5 - 1) ≤ 2 := hT.trans hr
  have h2 : 1 ≤ 2 * (t' - 4 / 5 - 1) := (div_le_iff₀ hdt0).mp h1
  linarith

private lemma errataStat_beam_feasible :
    IsBeamformingConfigFeasible errataNetwork errataStatSchedule.fL errataStatSchedule.p
      errataStatSchedule.fS ![1] errataStatSchedule.cfg (23 / 10) := by
  rw [isBeamformingConfigFeasible_def]
  refine ⟨fun k ↦ by
      obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [errataStat_surr_val]
      norm_num,
    fun k ↦ by
      obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [errataStat_loc0, errataStat_edge0]
      norm_num,
    fun k ↦ by
      obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [errataStat_surr_val, errataStat_loc0, errataStat_edge0]
      norm_num [errataNetwork],
    fun k ↦ by
      obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [errataStat_locE0]
      norm_num [errataNetwork],
    fun k ↦ by
      obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [errataStat_surr_val, errataStat_locE0]
      norm_num [errataStatSchedule, errataNetwork]⟩

private lemma errataStat_power_opt :
    IsOptimalPowerStep errataNetwork errataStatSchedule.fL errataStatSchedule.fS
      errataStatSchedule.cfg ![1] errataStatSchedule.p (23 / 10) := by
  have hbeam := errataStat_beam_feasible
  rw [isOptimalPowerStep_def]
  refine ⟨⟨fun k ↦ by
      obtain rfl : k = 0 := Subsingleton.elim k 0
      norm_num [errataStatSchedule, errataNetwork],
    hbeam.1, hbeam.2.1, hbeam.2.2.1, hbeam.2.2.2.1, hbeam.2.2.2.2⟩,
    fun p' t' hp' ↦ ?_⟩
  rw [isPowerSubproblemFeasible_def] at hp'
  rcases hp' with ⟨hp'_bnd, _, hdt', hT', _, hE'⟩
  have hsurr :
      sdmaRateSurrogate errataNetwork p' errataStatSchedule.cfg ![1] 0 =
        Real.logb 2 (1 + 4 * p' 0) := by
    have hcfg : errataStatSchedule.cfg = StarRisConfig.reflectingOnly 1 := rfl
    rw [errata_surr_eq, hcfg, errata_gain_reflectingOnly]
    ring_nf
  have hE0 := hE' 0
  rw [errataStat_locE0, hsurr] at hE0
  have hE_ineq : (8 / 3 : ℝ) * p' 0 ≤ Real.logb 2 (1 + 4 * p' 0) := by
    have hconst :
        errataNetwork.pixelBits * p' 0 * errataNetwork.modelSize 0 ^ 2 /
            (errataNetwork.userMaxEnergy 0 - 25 / 16) =
          (8 / 3 : ℝ) * p' 0 := by
      have h1 : errataNetwork.pixelBits = 1 := rfl
      have h2 : errataNetwork.modelSize 0 = 1 := rfl
      have h3 : errataNetwork.userMaxEnergy 0 = 31 / 16 := rfl
      rw [h1, h2, h3]
      ring
    rwa [hconst] at hE0
  have hp0_le : p' 0 ≤ 3 / 4 := by
    by_contra hgt
    push Not at hgt
    linarith [errata_power_log_lt hgt]
  have hp0_nn : 0 ≤ p' 0 := (hp'_bnd 0).1
  have hrate_le : sdmaRateSurrogate errataNetwork p' errataStatSchedule.cfg ![1] 0 ≤ 2 := by
    rw [← logb_two_four, hsurr]
    exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  exact errataStat_t_ge_of_rate_le_two (hdt' 0) (hT' 0) hrate_le

private lemma errataStat_beam_global_opt (cfg' : StarRisConfig 1) (t' : ℝ)
    (hfeas : IsBeamformingConfigFeasible errataNetwork errataStatSchedule.fL errataStatSchedule.p
      errataStatSchedule.fS ![1] cfg' t') :
    (23 / 10 : ℝ) ≤ t' := by
  rw [isBeamformingConfigFeasible_def] at hfeas
  rcases hfeas with ⟨_, hdt', hT', _, _⟩
  have hgain_le : effectiveGain errataNetwork cfg' 0 ≤ 4 := errata_gain_le_four cfg'
  have hgain_nn : 0 ≤ effectiveGain errataNetwork cfg' 0 :=
    effectiveGain_nonneg errataNetwork cfg' 0
  have hrate_le :
      sdmaRateSurrogate errataNetwork errataStatSchedule.p cfg' ![1] 0 ≤ 2 := by
    rw [← logb_two_four, errata_surr_eq]
    have hp0 : errataStatSchedule.p 0 = 3 / 4 := rfl
    rw [hp0]
    exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  exact errataStat_t_ge_of_rate_le_two (hdt' 0) (hT' 0) hrate_le

private lemma errataStat_beam_improving :
    IsImprovingBeamformingStep errataNetwork errataStatSchedule.fL errataStatSchedule.p
      errataStatSchedule.fS errataStatSchedule.cfg errataStatSchedule.cfg ![1] (23 / 10) := by
  rw [isImprovingBeamformingStep_def]
  exact ⟨errataStat_beam_feasible, fun tPrev htPrev ↦
    errataStat_beam_global_opt errataStatSchedule.cfg tPrev htPrev⟩

private lemma errata_channel_vec : cascadedChannelVec errataNetwork 0 = ![1, 1] := by
  ext i
  fin_cases i <;> dsimp only
  · change cascadedChannelVec errataNetwork 0 (Fin.castSucc 0) = ![1, 1] 0
    rw [cascadedChannelVec_castSucc]
    simp [errataNetwork]
  · change cascadedChannelVec errataNetwork 0 (Fin.last 1) = ![1, 1] 1
    rw [cascadedChannelVec_last]
    simp [errataNetwork]

private lemma errata_lifted_channel :
    liftedChannelMatrix errataNetwork 0 = Matrix.of (fun _ _ ↦ (1 : ℂ)) := by
  rw [liftedChannelMatrix_def, errata_channel_vec]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]

private lemma errata_psd_quad_re {M : Matrix (Fin 2) (Fin 2) ℂ} (hPSD : M.PosSemidef)
    (v : Fin 2 → ℂ) :
    0 ≤ (star v ⬝ᵥ M *ᵥ v).re := by
  simpa using (Complex.le_def.mp (hPSD.dotProduct_mulVec_nonneg v)).1

private lemma errata_psd_sub_nonneg {M : Matrix (Fin 2) (Fin 2) ℂ} {γ : ℝ}
    (hPSD : M.PosSemidef) (h00 : M 0 0 = (γ : ℂ)) (h11 : M 1 1 = 1) :
    0 ≤ γ + 1 - 2 * (M 0 1).re := by
  have h10 : M 1 0 = star (M 0 1) := (hPSD.isHermitian.apply 1 0).symm
  have hquad := errata_psd_quad_re hPSD ![1, -1]
  have hval : (star (![1, -1] : Fin 2 → ℂ) ⬝ᵥ M *ᵥ ![1, -1]).re = γ + 1 - 2 * (M 0 1).re := by
    have hdot :
        star (![1, -1] : Fin 2 → ℂ) ⬝ᵥ M *ᵥ ![1, -1] = M 0 0 - M 0 1 - M 1 0 + M 1 1 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_one, star_neg, one_mul, neg_mul,
        mul_one, mul_neg]
      ring
    rw [hdot, h00, h11, h10]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
      Complex.star_def, Complex.conj_re]
    ring
  linarith

private lemma errata_trace_mul_channel {M : Matrix (Fin 2) (Fin 2) ℂ} {γ : ℝ}
    (hPSD : M.PosSemidef) (h00 : M 0 0 = (γ : ℂ)) (h11 : M 1 1 = 1) :
    ((M * liftedChannelMatrix errataNetwork 0).trace).re = γ + 1 + 2 * (M 0 1).re ∧
      0 ≤ ((M * liftedChannelMatrix errataNetwork 0).trace).re ∧
      ((M * liftedChannelMatrix errataNetwork 0).trace).re ≤ 2 * (γ + 1) := by
  have h10 : M 1 0 = star (M 0 1) := (hPSD.isHermitian.apply 1 0).symm
  have htr :
      ((M * liftedChannelMatrix errataNetwork 0).trace).re = γ + 1 + 2 * (M 0 1).re := by
    rw [errata_lifted_channel]
    have hc :
        (M * Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℂ))).trace = M 0 0 + M 0 1 + M 1 0 + M 1 1 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
        mul_one]
      ring
    rw [hc, h00, h11, h10]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.star_def,
      Complex.conj_re]
    ring
  have hnn : 0 ≤ ((M * liftedChannelMatrix errataNetwork 0).trace).re := by
    have hquad := errata_psd_quad_re hPSD ![1, 1]
    have hval : (star (![1, 1] : Fin 2 → ℂ) ⬝ᵥ M *ᵥ ![1, 1]).re = γ + 1 + 2 * (M 0 1).re := by
      have hdot :
          star (![1, 1] : Fin 2 → ℂ) ⬝ᵥ M *ᵥ ![1, 1] = M 0 0 + M 0 1 + M 1 0 + M 1 1 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, star_one, one_mul, mul_one]
        ring
      rw [hdot, h00, h11, h10]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.star_def,
        Complex.conj_re]
      ring
    linarith
  have hsub := errata_psd_sub_nonneg hPSD h00 h11
  exact ⟨htr, hnn, by linarith⟩

private lemma errataStat_sdp_global_opt {Vt' Vr' : Matrix (Fin 2) (Fin 2) ℂ}
    {γt' γr' : Fin 1 → ℝ} {t' : ℝ}
    (hfeas' : IsSdpRelaxationFeasible errataNetwork errataStatSchedule.fL errataStatSchedule.p
      errataStatSchedule.fS ![1] Vt' Vr' γt' γr' t') :
    (23 / 10 : ℝ) ≤ t' := by
  rw [isSdpRelaxationFeasible_def] at hfeas'
  rcases hfeas' with ⟨_, hdt', hT', _, _, hdiag', _, hVr1', _, hVr_psd, hsum', hnn'⟩
  have hVr00 : Vr' 0 0 = (γr' 0 : ℂ) := (hdiag' 0).2
  have hVr11 : Vr' 1 1 = 1 := hVr1'
  have htr_bnds := errata_trace_mul_channel hVr_psd hVr00 hVr11
  have hγr_le : γr' 0 ≤ 1 := by linarith [hsum' 0, (hnn' 0).1]
  have htr_le : ((Vr' * liftedChannelMatrix errataNetwork 0).trace).re ≤ 4 := by linarith
  have htr_nn : 0 ≤ ((Vr' * liftedChannelMatrix errataNetwork 0).trace).re := htr_bnds.2.1
  have hrate_eq :
      sdmaRateLifted errataNetwork errataStatSchedule.p Vt' Vr' ![1] 0 =
        Real.logb 2 (1 + (3 / 4 : ℝ) * ((Vr' * liftedChannelMatrix errataNetwork 0).trace).re) := by
    rw [sdmaRateLifted_def]
    have herase : Finset.univ.erase (0 : Fin 1) = ∅ := by decide
    have hsp : errataNetwork.space 0 = .reflect := rfl
    have hB : errataNetwork.bandwidth = 1 := rfl
    have hBN : errataNetwork.bandwidth * errataNetwork.noisePsd = 1 := by
      norm_num [errataNetwork]
    have hp0 : errataStatSchedule.p 0 = 3 / 4 := rfl
    rw [Fin.sum_univ_one, herase, Finset.sum_empty, zero_add, hsp, selectModeMatrix_reflect,
      hBN, hB, hp0]
    simp only [Matrix.cons_val_zero, one_mul, Real.log_one, add_zero]
    rw [add_comm ((3 / 4 : ℝ) * ((Vr' * liftedChannelMatrix errataNetwork 0).trace).re) 1,
      Real.logb]
    ring
  have hrate_le : sdmaRateLifted errataNetwork errataStatSchedule.p Vt' Vr' ![1] 0 ≤ 2 := by
    rw [← logb_two_four, hrate_eq]
    exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  exact errataStat_t_ge_of_rate_le_two (hdt' 0) (hT' 0) hrate_le

private def errataStatUT : Fin 2 → ℂ := ![0, 1]

private lemma errataStatUT_norm_eq_one : ‖WithLp.toLp 2 errataStatUT‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : ‖(WithLp.toLp 2 errataStatUT) 0‖ ^ 2 = 0 := by
    simp [errataStatUT]
  have h1 : ‖(WithLp.toLp 2 errataStatUT) 1‖ ^ 2 = 1 := by
    simp [errataStatUT]
  rw [h0, h1]
  norm_num

private noncomputable def errataStatUR : Fin 2 → ℂ :=
  ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]

private lemma errataStatUR_norm_eq_one : ‖WithLp.toLp 2 errataStatUR‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hterm : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
      Real.sq_sqrt (by norm_num)]
  have h0 : ‖(WithLp.toLp 2 errataStatUR) 0‖ ^ 2 = 1 / 2 := hterm
  have h1 : ‖(WithLp.toLp 2 errataStatUR) 1‖ ^ 2 = 1 / 2 := hterm
  rw [h0, h1]
  norm_num

private lemma errataStat_lifted_vt_entries :
    liftedBeamMatrix errataStatSchedule.cfg .transmit =
      Matrix.vecMulVec (![0, 1] : Fin 2 → ℂ) (star ![0, 1]) := by
  rw [liftedBeamMatrix_def]
  have hvec :
      risSteeringVec 1 (errataStatSchedule.cfg.amp .transmit)
          (errataStatSchedule.cfg.phase .transmit) = ![0, 1] := by
    ext i
    fin_cases i <;> dsimp only
    · change risSteeringVec 1 _ _ (Fin.castSucc 0) = ![0, 1] 0
      rw [risSteeringVec_castSucc]
      have ha : errataStatSchedule.cfg.amp .transmit 0 = 0 := rfl
      rw [ha, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
      rfl
    · change risSteeringVec 1 _ _ (Fin.last 1) = ![0, 1] 1
      rw [risSteeringVec_last]
      rfl
  rw [hvec]

private lemma errataStat_lifted_vr_entries :
    liftedBeamMatrix errataStatSchedule.cfg .reflect =
      Matrix.of (fun _ _ ↦ (1 : ℂ)) := by
  rw [liftedBeamMatrix_def]
  have hvec :
      risSteeringVec 1 (errataStatSchedule.cfg.amp .reflect)
          (errataStatSchedule.cfg.phase .reflect) = ![1, 1] := by
    ext i
    fin_cases i <;> dsimp only
    · change risSteeringVec 1 _ _ (Fin.castSucc 0) = ![1, 1] 0
      rw [risSteeringVec_castSucc]
      have ha : errataStatSchedule.cfg.amp .reflect 0 = 1 := rfl
      have hp : errataStatSchedule.cfg.phase .reflect 0 = 0 := rfl
      rw [ha, hp, Real.sqrt_one, Complex.ofReal_one, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one]
      rfl
    · change risSteeringVec 1 _ _ (Fin.last 1) = ![1, 1] 1
      rw [risSteeringVec_last]
      rfl
  rw [hvec]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]

private lemma errataStat_alg1_exists (ν : ℝ) (hν : 0 < ν) :
    ∃ alg1 : Algorithm1Iterate 1 1 errataNetwork errataStatSchedule.fL errataStatSchedule.p
      errataStatSchedule.fS ![1] ν,
      ∀ j : ℕ,
        alg1.Vt j = liftedBeamMatrix errataStatSchedule.cfg .transmit ∧
        alg1.Vr j = liftedBeamMatrix errataStatSchedule.cfg .reflect ∧
        alg1.t j = 23 / 10 := by
  let VtRef : Matrix (Fin 2) (Fin 2) ℂ := liftedBeamMatrix errataStatSchedule.cfg .transmit
  let VrRef : Matrix (Fin 2) (Fin 2) ℂ := liftedBeamMatrix errataStatSchedule.cfg .reflect
  have hVt_psd : VtRef.PosSemidef := liftedBeamMatrix_posSemidef _ _
  have hVr_psd : VrRef.PosSemidef := liftedBeamMatrix_posSemidef _ _
  have hVt_ne : VtRef ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 (Fin.last 1)) (Fin.last 1)
    dsimp only [VtRef] at h1
    rw [liftedBeamMatrix_diag_last] at h1
    exact one_ne_zero h1
  have hVr_ne : VrRef ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 (Fin.last 1)) (Fin.last 1)
    dsimp only [VrRef] at h1
    rw [liftedBeamMatrix_diag_last] at h1
    exact one_ne_zero h1
  have hVt_tr : (VtRef.trace).re = 1 := by
    dsimp only [VtRef]
    rw [errataStat_lifted_vt_entries]
    simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Fin.sum_univ_two]
  have hVr_tr : (VrRef.trace).re = 2 := by
    dsimp only [VrRef]
    rw [errataStat_lifted_vr_entries]
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fin.sum_univ_succ,
      Complex.add_re, Complex.one_re]
    norm_num
  have hVt_eig : maxEigenvalue VtRef hVt_psd.isHermitian = 1 := by
    have h := (trace_re_eq_maxEigenvalue_iff_rank_one VtRef hVt_psd hVt_ne).mpr
      (liftedBeamMatrix_rank errataStatSchedule.cfg .transmit)
    linarith
  have hVr_eig : maxEigenvalue VrRef hVr_psd.isHermitian = 2 := by
    have h := (trace_re_eq_maxEigenvalue_iff_rank_one VrRef hVr_psd hVr_ne).mpr
      (liftedBeamMatrix_rank errataStatSchedule.cfg .reflect)
    linarith
  have hsdp_feas :
      IsSdpRelaxationFeasible errataNetwork errataStatSchedule.fL errataStatSchedule.p
        errataStatSchedule.fS ![1] VtRef VrRef ![0] ![1] (23 / 10) := by
    have hbeam := errataStat_beam_feasible
    rw [isBeamformingConfigFeasible_def] at hbeam
    rw [isSdpRelaxationFeasible_def]
    refine ⟨fun k ↦ by
        rw [sdmaRateLifted_eq_sdmaRateSurrogate]
        exact hbeam.1 k,
      hbeam.2.1,
      fun k ↦ by
        rw [sdmaRateLifted_eq_sdmaRateSurrogate]
        exact hbeam.2.2.1 k,
      hbeam.2.2.2.1,
      fun k ↦ by
        rw [sdmaRateLifted_eq_sdmaRateSurrogate]
        exact hbeam.2.2.2.2 k,
      fun n ↦ by
        obtain rfl : n = 0 := Subsingleton.elim n 0
        exact ⟨by
            dsimp only [VtRef]
            rw [liftedBeamMatrix_diag_castSucc]
            rfl,
          by
            dsimp only [VrRef]
            rw [liftedBeamMatrix_diag_castSucc]
            rfl⟩,
      liftedBeamMatrix_diag_last _ _, liftedBeamMatrix_diag_last _ _,
      hVt_psd, hVr_psd,
      fun n ↦ by obtain rfl : n = 0 := Subsingleton.elim n 0; norm_num,
      fun n ↦ by obtain rfl : n = 0 := Subsingleton.elim n 0; exact ⟨le_rfl, zero_le_one⟩⟩
  have hVt_mul : VtRef *ᵥ errataStatUT = errataStatUT := by
    dsimp only [VtRef]
    rw [errataStat_lifted_vt_entries]
    ext i
    fin_cases i <;>
      simp [errataStatUT, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_two]
  have hVr_mul : VrRef *ᵥ errataStatUR = (2 : ℂ) • errataStatUR := by
    have hVr_eq : VrRef = Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℂ)) := errataStat_lifted_vr_entries
    have hi : ∀ j : Fin 2, errataStatUR j = ((1 / Real.sqrt 2 : ℝ) : ℂ) := fun j ↦ by
      fin_cases j <;> rfl
    rw [hVr_eq]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, one_mul, hi]
    ring
  have hopt :
      ∀ (Vt' Vr' : Matrix (Fin 2) (Fin 2) ℂ) γt' γr' t',
        IsSdpRelaxationFeasible errataNetwork errataStatSchedule.fL errataStatSchedule.p
          errataStatSchedule.fS ![1] Vt' Vr' γt' γr' t' →
        algorithm1SurrogateObj ν VtRef VrRef VtRef VrRef errataStatUR errataStatUT (23 / 10) ≤
          algorithm1SurrogateObj ν VtRef VrRef Vt' Vr' errataStatUR errataStatUT t' := by
    intro Vt' Vr' γt' γr' t' hfeas'
    have ht'_ge : (23 / 10 : ℝ) ≤ t' := errataStat_sdp_global_opt hfeas'
    rw [isSdpRelaxationFeasible_def] at hfeas'
    rcases hfeas' with ⟨_, _, _, _, _, hdiag', hVt1', hVr1', _, hVr'_psd, _, hnn'⟩
    have hVt'_tr : (Vt'.trace).re = γt' 0 + 1 := by
      have h00 : Vt' 0 0 = (γt' 0 : ℂ) := (hdiag' 0).1
      have h11 : Vt' 1 1 = 1 := hVt1'
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, h00, h11, Complex.add_re,
        Complex.ofReal_re, Complex.one_re]
    have hVt'_ray : (star errataStatUT ⬝ᵥ (Vt' - VtRef) *ᵥ errataStatUT).re = 0 := by
      have h11 : Vt' 1 1 = 1 := hVt1'
      have hRef11 : VtRef 1 1 = 1 := liftedBeamMatrix_diag_last _ _
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, errataStatUT, h11, hRef11]
    have hVr'_tr : (Vr'.trace).re = γr' 0 + 1 := by
      have h00 : Vr' 0 0 = (γr' 0 : ℂ) := (hdiag' 0).2
      have h11 : Vr' 1 1 = 1 := hVr1'
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, h00, h11, Complex.add_re,
        Complex.ofReal_re, Complex.one_re]
    have hVr'_ray :
        (star errataStatUR ⬝ᵥ (Vr' - VrRef) *ᵥ errataStatUR).re =
          (1 / 2 : ℝ) * (γr' 0 + 1 + 2 * (Vr' 0 1).re) - 2 := by
      have h00 : Vr' 0 0 = (γr' 0 : ℂ) := (hdiag' 0).2
      have h11 : Vr' 1 1 = 1 := hVr1'
      have h10 : Vr' 1 0 = star (Vr' 0 1) := (hVr'_psd.isHermitian.apply 1 0).symm
      have hRef : VrRef = Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℂ)) := errataStat_lifted_vr_entries
      have hc :
          star errataStatUR ⬝ᵥ (Vr' - VrRef) *ᵥ errataStatUR =
            ((1 / 2 : ℝ) : ℂ) * (Vr' 0 0 + Vr' 0 1 + Vr' 1 0 + Vr' 1 1 - 4) := by
        have hsq : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
            ((1 / 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1
          rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, errataStatUR,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.sub_apply, hRef, Matrix.of_apply,
          Complex.star_def, Complex.conj_ofReal]
        linear_combination
          (Vr' 0 0 + Vr' 0 1 + Vr' 1 0 + Vr' 1 1 - 4) * hsq
      rw [hc, h00, h11, h10]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re, zero_mul, sub_zero]
      have h4 : (4 : ℂ).re = 4 := by norm_num
      rw [h4]
      ring
    have hsub_nn : 0 ≤ γr' 0 + 1 - 2 * (Vr' 0 1).re :=
      errata_psd_sub_nonneg hVr'_psd (hdiag' 0).2 hVr1'
    have hγt_nn : 0 ≤ γt' 0 := (hnn' 0).1
    rw [algorithm1SurrogateObj_def, algorithm1SurrogateObj_def]
    simp only [sub_self, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re, sub_zero]
    rw [hVt_tr, hVr_tr, hVt'_tr, hVt'_ray, hVr'_tr, hVr'_ray]
    nlinarith
  refine ⟨{
    Vt := fun _ ↦ VtRef
    Vr := fun _ ↦ VrRef
    γt := fun _ ↦ ![0]
    γr := fun _ ↦ ![1]
    t := fun _ ↦ 23 / 10
    uT := fun _ ↦ errataStatUT
    uR := fun _ ↦ errataStatUR
    ν_pos := hν
    feasible := fun _ ↦ hsdp_feas
    u_unit := fun _ ↦ ⟨errataStatUT_norm_eq_one, errataStatUR_norm_eq_one⟩
    u_eig := fun _ ↦ by
      refine ⟨?_, ?_⟩
      · rw [hVt_eig, Complex.ofReal_one, one_smul]
        exact hVt_mul
      · rw [hVr_eig]
        simpa using hVr_mul
    optimal_step := fun _ Vt' Vr' γt' γr' t' hfeas' ↦ hopt Vt' Vr' γt' γr' t' hfeas'
  }, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩

private lemma errataStat_bs_opt :
    IsOptimalBsStep errataNetwork (localLatency errataNetwork errataStatSchedule.fL)
      (fun k ↦ errataNetwork.pixelBits * errataNetwork.modelSize k ^ 2 /
        sdmaRateSurrogate errataNetwork errataStatSchedule.p errataStatSchedule.cfg ![1] k)
      errataStatSchedule.fS (23 / 10) := by
  rw [isOptimalBsStep_def]
  refine ⟨⟨fun k ↦ by
      obtain rfl : k = 0 := Subsingleton.elim k 0
      dsimp only
      rw [errataStat_loc0, errataStat_num0, errataStat_surr_val, errataStat_edge0]
      norm_num,
    by norm_num [errataStatSchedule, errataNetwork],
    fun k ↦ by obtain rfl : k = 0 := Subsingleton.elim k 0; norm_num [errataStatSchedule]⟩,
    fun fS' t' hfS' ↦ ?_⟩
  rw [isBsSubproblemFeasible_def] at hfS'
  rcases hfS' with ⟨ht', hfS'_sum, hfS'_pos⟩
  have hf0 : fS' 0 ≤ 1 := by
    have hs : ∑ k : Fin 1, fS' k ≤ errataNetwork.bsMaxFreq := hfS'_sum
    simpa [errataNetwork] using hs
  have hedge0 : 1 ≤ edgeLatency errataNetwork fS' 0 := by
    rw [edgeLatency_def]
    have hnumE :
        errataNetwork.pixelBits * errataNetwork.modelSize 0 ^ 2 *
          errataNetwork.cyclesPerBit 0 = 1 := by
      norm_num [errataNetwork]
    rw [hnumE]
    exact (one_le_div (hfS'_pos 0)).mpr hf0
  have hk0 := ht' 0
  rw [errataStat_loc0, errataStat_num0, errataStat_surr_val] at hk0
  linarith

private lemma errataOpt_feasible_and_lt :
    IsSdmaFeasible errataNetwork errataOptSchedule ∧
      maxServiceLatency errataNetwork errataOptSchedule < 23 / 10 := by
  have hrate_opt :
      sdmaRate errataNetwork errataOptSchedule.p errataOptSchedule.cfg 0 = 4 := by
    have hcfg : errataOptSchedule.cfg = StarRisConfig.reflectingOnly 1 := rfl
    have hp0 : errataOptSchedule.p 0 = 15 / 4 := rfl
    have hB : errataNetwork.bandwidth = 1 := rfl
    rw [sdmaRate_def, errata_int_eq, hcfg, errata_gain_reflectingOnly, hp0, hB, one_mul,
      show (1 : ℝ) + 15 / 4 * 4 / 1 = 16 by norm_num, logb_two_sixteen]
  have hcomm_opt :
      commLatency errataNetwork errataOptSchedule.p errataOptSchedule.cfg 0 = 1 / 4 := by
    rw [commLatency_def, hrate_opt]
    norm_num [errataNetwork]
  refine ⟨?_, ?_⟩
  · rw [isSdmaFeasible_def]
    refine ⟨fun k ↦ by
        obtain rfl : k = 0 := Subsingleton.elim k 0
        norm_num [errataOptSchedule, errataNetwork],
      fun k ↦ by
        obtain rfl : k = 0 := Subsingleton.elim k 0
        norm_num [errataOptSchedule, errataNetwork],
      fun k ↦ by
        obtain rfl : k = 0 := Subsingleton.elim k 0
        rw [hrate_opt]
        norm_num,
      fun k ↦ by
        obtain rfl : k = 0 := Subsingleton.elim k 0
        rw [totalEnergy_def, commEnergy_eq_div, localEnergy_def, hrate_opt]
        norm_num [errataOptSchedule, errataNetwork],
      by norm_num [errataOptSchedule, errataNetwork],
      fun k ↦ by obtain rfl : k = 0 := Subsingleton.elim k 0; norm_num [errataOptSchedule]⟩
  · simp only [maxServiceLatency_def, Finset.univ_unique, Finset.sup'_singleton, totalLatency_def]
    have hdef0 : (default : Fin 1) = 0 := rfl
    rw [hdef0, hcomm_opt]
    have hloc : localLatency errataNetwork errataOptSchedule.fL 0 = 1 := by
      rw [localLatency_def]
      norm_num [errataOptSchedule, errataNetwork]
    have hedge : edgeLatency errataNetwork errataOptSchedule.fS 0 = 1 := by
      rw [edgeLatency_def]
      norm_num [errataOptSchedule, errataNetwork]
    linarith

/-- Explicit counterexample to unqualified finite-time global optimality of alternating
optimization (`Theorem 7`): there exists a stationary `Algorithm2Iterate` on `errataNetwork` whose
worst-case service latency remains `23 / 10` for every iteration `n : ℕ` — with every block solved
to exact global optimality, including the passive STAR-RIS subproblem over all `StarRisConfig 1`,
over the full SDP relaxation `IsSdpRelaxationFeasible`, and via a stationary rank-1
`Algorithm1Iterate` for every penalty factor `ν > 0` — while an explicit feasible schedule `sOpt`
on the same network achieves strictly lower service latency `9 / 4 < 23 / 10`. -/
theorem counterexample_theorem7_suboptimal_stationary :
    ∃ (alg : Algorithm2Iterate 1 1 errataNetwork) (sOpt : SdmaSchedule 1 1),
      IsSdmaFeasible errataNetwork sOpt ∧
      (∀ n : ℕ, maxServiceLatency errataNetwork (alg.schedule n) = 23 / 10) ∧
      (∀ n : ℕ,
        ∀ cfg' t',
          IsBeamformingConfigFeasible errataNetwork (alg.schedule n).fL (alg.schedule (n + 1)).p
            (alg.schedule n).fS (alg.y n) cfg' t' →
          (23 / 10 : ℝ) ≤ t') ∧
      (∀ n : ℕ,
        ∀ Vt' Vr' γt' γr' t',
          IsSdpRelaxationFeasible errataNetwork (alg.schedule n).fL (alg.schedule (n + 1)).p
            (alg.schedule n).fS (alg.y n) Vt' Vr' γt' γr' t' →
          (23 / 10 : ℝ) ≤ t') ∧
      (∀ n : ℕ, ∀ ν : ℝ, 0 < ν →
        ∃ alg1 : Algorithm1Iterate 1 1 errataNetwork (alg.schedule n).fL (alg.schedule (n + 1)).p
          (alg.schedule n).fS (alg.y n) ν,
          ∀ j : ℕ,
            alg1.Vt j = liftedBeamMatrix (alg.schedule n).cfg .transmit ∧
            alg1.Vr j = liftedBeamMatrix (alg.schedule n).cfg .reflect ∧
            alg1.t j = 23 / 10) ∧
      (∀ n : ℕ,
        maxServiceLatency errataNetwork sOpt <
          maxServiceLatency errataNetwork (alg.schedule n)) := by
  have hrate_stat :
      sdmaRate errataNetwork errataStatSchedule.p errataStatSchedule.cfg 0 = 2 := by
    have hcfg : errataStatSchedule.cfg = StarRisConfig.reflectingOnly 1 := rfl
    have hp0 : errataStatSchedule.p 0 = 3 / 4 := rfl
    have hB : errataNetwork.bandwidth = 1 := rfl
    rw [sdmaRate_def, errata_int_eq, hcfg, errata_gain_reflectingOnly, hp0, hB, one_mul,
      show (1 : ℝ) + 3 / 4 * 4 / 1 = 4 by norm_num, logb_two_four]
  have hfeas_stat : IsSdmaFeasible errataNetwork errataStatSchedule := by
    rw [isSdmaFeasible_def]
    refine ⟨fun k ↦ by
        obtain rfl : k = 0 := Subsingleton.elim k 0
        norm_num [errataStatSchedule, errataNetwork],
      fun k ↦ by
        obtain rfl : k = 0 := Subsingleton.elim k 0
        norm_num [errataStatSchedule, errataNetwork],
      fun k ↦ by
        obtain rfl : k = 0 := Subsingleton.elim k 0
        rw [hrate_stat]
        norm_num,
      fun k ↦ by
        obtain rfl : k = 0 := Subsingleton.elim k 0
        rw [totalEnergy_def, commEnergy_eq_div, localEnergy_def, hrate_stat]
        norm_num [errataStatSchedule, errataNetwork],
      by norm_num [errataStatSchedule, errataNetwork],
      fun k ↦ by obtain rfl : k = 0 := Subsingleton.elim k 0; norm_num [errataStatSchedule]⟩
  have hfreq_step :
      errataStatSchedule.fL =
        optimalLocalFreq errataNetwork errataStatSchedule.p errataStatSchedule.cfg ![1] := by
    ext k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [optimalLocalFreq_def, errataStat_surr_val]
    have hsq : Real.sqrt (25 / 16 : ℝ) = 5 / 4 := by
      rw [show (25 / 16 : ℝ) = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have harg :
        (errataNetwork.userMaxEnergy 0 -
            errataNetwork.pixelBits * errataStatSchedule.p 0 * errataNetwork.modelSize 0 ^ 2 / 2) /
          (errataNetwork.switchedCap * errataNetwork.workload 0) = 25 / 16 := by
      norm_num [errataStatSchedule, errataNetwork]
    rw [harg, hsq]
    norm_num [errataStatSchedule, errataNetwork]
  let alg : Algorithm2Iterate 1 1 errataNetwork := {
    schedule := fun _ ↦ errataStatSchedule
    y := fun _ ↦ ![1]
    init_feasible := hfeas_stat
    y_eq := fun _ k ↦ by
      obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [auxUpdate_def, errata_int_eq]
      norm_num
    power_step := fun _ ↦ ⟨23 / 10, errataStat_power_opt⟩
    beam_step := fun _ ↦ ⟨23 / 10, errataStat_beam_improving⟩
    freq_step := fun _ ↦ hfreq_step
    bs_step := fun _ ↦ ⟨23 / 10, errataStat_bs_opt⟩
  }
  have hstat_max : maxServiceLatency errataNetwork errataStatSchedule = 23 / 10 := by
    simp only [maxServiceLatency_def, Finset.univ_unique, Finset.sup'_singleton, totalLatency_def]
    have hdef0 : (default : Fin 1) = 0 := rfl
    rw [hdef0, errataStat_loc0, errataStat_edge0]
    have hcomm :
        commLatency errataNetwork errataStatSchedule.p errataStatSchedule.cfg 0 = 1 / 2 := by
      rw [commLatency_def, hrate_stat]
      norm_num [errataNetwork]
    linarith
  refine ⟨alg, errataOptSchedule, errataOpt_feasible_and_lt.1, fun _ ↦ hstat_max,
    fun _ cfg' t' h ↦ errataStat_beam_global_opt cfg' t' h,
    fun _ Vt' Vr' γt' γr' t' h ↦ errataStat_sdp_global_opt h,
    fun _ ν hν ↦ errataStat_alg1_exists ν hν, fun _ ↦ ?_⟩
  rw [hstat_max]
  exact errataOpt_feasible_and_lt.2


end Papers.arxiv_2602_17123
