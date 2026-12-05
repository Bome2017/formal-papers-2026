module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmed, Heather Cihak, Gregory Handy,
   "Stability and Wandering of Bumps in Neural Fields with Interneuron Subtypes",
   arXiv:2609.13074, https://arxiv.org/abs/2609.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13074.WanderingDiffusion

/-!
# SST Spatial Footprint Diffusion Reduction and Constructive Wiener Witness

This module formalizes the spatial noise covariance monotonicity, inhibitory spatial-scale
diffusion comparison, and end-to-end Wiener path-space witness for stochastic bump wandering in the
three-population (`exc`, `pv`, `sst`) neural field model, proved under standard Lean axioms.

* **Von Mises spatial covariance monotonicity (`spatialNoiseCovShift_strictAntiOn`,
  `benchmarkHalfwidths_noiseCov_ordering`)**: proves that `spatialNoiseCovShift κ` is strictly
  decreasing on `[0, 180]` for every `\kappa \ne 0`, ordering the interface noise covariance
  differences across PV, SST, and excitatory active half-widths.
* **Diffusion reduction under broader SST spatial footprint (`wanderingSstScaleParams`,
  `wanderingWeakInhibParams`, `effectiveDiffusionCoeff_wanderingWeakInhib_six_lt_two`,
  `effectiveDiffusionCoeff_tableOne_six_lt_two`)**: proves that broadening the outgoing SST spatial
  scales `\sigma_{es} = \sigma_{ps} = \sigma_{ss}` from `2` to `6` strictly decreases the effective
  wandering diffusion coefficient `\mathscr{D}` for all `\kappa \ne 0`, both under weak
  inter-inhibitory coupling (`A_{mn} = 1 / 100`) and in the baseline disinhibitory architecture.
* **End-to-end Wiener realization (`exists_tableOne_wandering_diffusion_witness`)**: constructs a
  genuine probability space carrying mutually independent von Mises spatially filtered Wiener fields
  realizing the adjoint nullspace orthogonality and strictly positive linear-in-time wandering
  variance.

## Main declarations

* `Papers.arxiv_2609_13074.spatialNoiseCovShift_strictAntiOn`
* `Papers.arxiv_2609_13074.benchmarkHalfwidths_noiseCov_ordering`
* `Papers.arxiv_2609_13074.wanderingSstScaleParams`,
  `Papers.arxiv_2609_13074.wanderingWeakInhibParams`
* `Papers.arxiv_2609_13074.effectiveDiffusionCoeff_wanderingWeakInhib_six_lt_two`
* `Papers.arxiv_2609_13074.effectiveDiffusionCoeff_tableOne_six_lt_two`
* `Papers.arxiv_2609_13074.exists_tableOne_wandering_diffusion_witness`

## Source correspondence

* Section 6, lines 454–463, Figure 8 (`\label{fig:diffusion}`, panel C):
  `spatialNoiseCovShift_strictAntiOn`, `benchmarkHalfwidths_noiseCov_ordering`,
  `wanderingSstScaleParams`, `wanderingWeakInhibParams`,
  `effectiveDiffusionCoeff_wanderingWeakInhib_six_lt_two`,
  `effectiveDiffusionCoeff_tableOne_six_lt_two`, `exists_tableOne_wandering_diffusion_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Papers.arxiv_2609_13074

private lemma besselI_zero_abs (x : ℝ) : Real.besselI 0 |x| = Real.besselI 0 x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx]
    have hneg := Real.hasSum_besselI_natCast 0 (-x)
    have hpos := Real.hasSum_besselI_natCast 0 x
    simp only [Nat.cast_zero, add_zero] at hneg hpos
    have hcongr : (fun j : ℕ ↦ (-x / 2) ^ (2 * j) / ((j.factorial : ℝ) * (j.factorial : ℝ))) =
        fun j : ℕ ↦ (x / 2) ^ (2 * j) / ((j.factorial : ℝ) * (j.factorial : ℝ)) := by
      ext j; rw [pow_mul, pow_mul, show (-x / 2) ^ 2 = (x / 2) ^ 2 by ring]
    rw [hcongr] at hneg; exact hneg.unique hpos

private lemma strictMonoOn_besselI_zero : StrictMonoOn (Real.besselI 0) (Ici 0) := by
  intro x hx y _ hxy
  have hx_sum := Real.hasSum_besselI_natCast 0 x
  have hy_sum := Real.hasSum_besselI_natCast 0 y
  simp only [Nat.cast_zero, add_zero] at hx_sum hy_sum
  refine hasSum_lt (i := 1) (fun j ↦ ?_) ?_ hx_sum hy_sum
  · exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by linarith [mem_Ici.mp hx]) (by linarith) (2 * j)) (by positivity)
  · simp only [mul_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact pow_lt_pow_left₀ (by linarith) (by linarith [mem_Ici.mp hx]) two_ne_zero

/-- For any nonzero concentration `\kappa \ne 0`, `spatialNoiseCovShift κ` is strictly decreasing
across angular separations `d \in [0, 180]`. -/
theorem spatialNoiseCovShift_strictAntiOn {κ : ℝ} (hκ : κ ≠ 0) :
    StrictAntiOn (spatialNoiseCovShift κ) (Icc 0 180) := by
  intro d₁ hd₁ d₂ hd₂ hd
  rw [spatialNoiseCovShift_eq_besselI, spatialNoiseCovShift_eq_besselI]
  have hpref_pos : 0 < 90 / (Real.pi ^ 2 * Real.besselI 0 κ ^ 2) :=
    div_pos (by norm_num) (mul_pos (sq_pos_of_pos Real.pi_pos)
      (sq_pos_of_pos (Real.besselI_zero_left_pos κ)))
  refine mul_lt_mul_of_pos_left ?_ hpref_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ₁_nonneg : 0 ≤ d₁ * Real.pi / 360 := by have := hd₁.1; positivity
  have hθ₂_le_half : d₂ * Real.pi / 360 ≤ Real.pi / 2 := by
    calc d₂ * Real.pi / 360 ≤ 180 * Real.pi / 360 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd₂.2 hpi.le) (by norm_num)
      _ = Real.pi / 2 := by ring
  have hθ_lt : d₁ * Real.pi / 360 < d₂ * Real.pi / 360 :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hd hpi) (by norm_num)
  have hcos_lt : Real.cos (d₂ * Real.pi / 360) < Real.cos (d₁ * Real.pi / 360) :=
    Real.strictAntiOn_cos ⟨hθ₁_nonneg, (hθ_lt.le.trans hθ₂_le_half).trans (by linarith)⟩
      ⟨hθ₁_nonneg.trans hθ_lt.le, hθ₂_le_half.trans (by linarith)⟩ hθ_lt
  have hcos₂_nonneg : 0 ≤ Real.cos (d₂ * Real.pi / 360) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ₂_le_half⟩
  have hcos₁_pos : 0 < Real.cos (d₁ * Real.pi / 360) := lt_of_le_of_lt hcos₂_nonneg hcos_lt
  rw [← besselI_zero_abs (2 * κ * Real.cos (d₂ * Real.pi / 360)),
    ← besselI_zero_abs (2 * κ * Real.cos (d₁ * Real.pi / 360)),
    show |2 * κ * Real.cos (d₂ * Real.pi / 360)| = 2 * |κ| * Real.cos (d₂ * Real.pi / 360) by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg hcos₂_nonneg],
    show |2 * κ * Real.cos (d₁ * Real.pi / 360)| = 2 * |κ| * Real.cos (d₁ * Real.pi / 360) by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hcos₁_pos]]
  have hκ_pos : 0 < 2 * |κ| := mul_pos zero_lt_two (abs_pos.mpr hκ)
  exact strictMonoOn_besselI_zero (mul_nonneg hκ_pos.le hcos₂_nonneg)
    (mul_pos hκ_pos hcos₁_pos).le (mul_lt_mul_of_pos_left hcos_lt hκ_pos)

/-- Strict ordering of the interface spatial noise covariance differences at `benchmarkHalfwidths`
for every `\kappa \ne 0`: `0 < C(0) - C(2 a_p) < C(0) - C(2 a_s) < C(0) - C(2 a_e)`. -/
theorem benchmarkHalfwidths_noiseCov_ordering {κ : ℝ} (hκ : κ ≠ 0) :
    0 < spatialNoiseCovShift κ 0 - spatialNoiseCovShift κ (2 * benchmarkHalfwidths .pv) ∧
      spatialNoiseCovShift κ 0 - spatialNoiseCovShift κ (2 * benchmarkHalfwidths .pv) <
        spatialNoiseCovShift κ 0 - spatialNoiseCovShift κ (2 * benchmarkHalfwidths .sst) ∧
      spatialNoiseCovShift κ 0 - spatialNoiseCovShift κ (2 * benchmarkHalfwidths .sst) <
        spatialNoiseCovShift κ 0 - spatialNoiseCovShift κ (2 * benchmarkHalfwidths .exc) := by
  have hanti := spatialNoiseCovShift_strictAntiOn hκ
  have h0p : spatialNoiseCovShift κ (2 * benchmarkHalfwidths .pv) < spatialNoiseCovShift κ 0 :=
    hanti ⟨le_rfl, by norm_num⟩
      ⟨by norm_num [benchmarkHalfwidths_pv], by norm_num [benchmarkHalfwidths_pv]⟩
      (by norm_num [benchmarkHalfwidths_pv])
  have hps : spatialNoiseCovShift κ (2 * benchmarkHalfwidths .sst) <
      spatialNoiseCovShift κ (2 * benchmarkHalfwidths .pv) :=
    hanti ⟨by norm_num [benchmarkHalfwidths_pv], by norm_num [benchmarkHalfwidths_pv]⟩
      ⟨by norm_num [benchmarkHalfwidths_sst], by norm_num [benchmarkHalfwidths_sst]⟩
      (by norm_num [benchmarkHalfwidths_pv, benchmarkHalfwidths_sst])
  have hse : spatialNoiseCovShift κ (2 * benchmarkHalfwidths .exc) <
      spatialNoiseCovShift κ (2 * benchmarkHalfwidths .sst) :=
    hanti ⟨by norm_num [benchmarkHalfwidths_sst], by norm_num [benchmarkHalfwidths_sst]⟩
      ⟨by norm_num [benchmarkHalfwidths_exc], by norm_num [benchmarkHalfwidths_exc]⟩
      (by norm_num [benchmarkHalfwidths_sst, benchmarkHalfwidths_exc])
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Parameter modification setting all outgoing SST projection spatial scales
`\sigma_{es}, \sigma_{ps}, \sigma_{ss}` simultaneously to `\sigma_s`. -/
def wanderingSstScaleParams (P : NeuralFieldParams) (σ_s : ℝ) : NeuralFieldParams where
  amp := P.amp
  scale m
    | .exc => P.scale m .exc
    | .pv => P.scale m .pv
    | .sst => σ_s
  tau := P.tau

/-- Unfolds `wanderingSstScaleParams`. -/
theorem wanderingSstScaleParams_def (P : NeuralFieldParams) (σ_s : ℝ) :
    wanderingSstScaleParams P σ_s =
      { amp := P.amp
        scale := fun m n ↦ match n with
          | .exc => P.scale m .exc | .pv => P.scale m .pv | .sst => σ_s
        tau := P.tau } := by rfl

/-- `wanderingSstScaleParams` preserves all synaptic amplitudes. -/
@[simp, grind =]
theorem wanderingSstScaleParams_amp (P : NeuralFieldParams) (σ_s : ℝ) (m n : SubtypePop) :
    (wanderingSstScaleParams P σ_s).amp m n = P.amp m n := by rfl

/-- `wanderingSstScaleParams` preserves outgoing excitatory spatial scales. -/
@[simp, grind =]
theorem wanderingSstScaleParams_scale_exc (P : NeuralFieldParams) (σ_s : ℝ) (m : SubtypePop) :
    (wanderingSstScaleParams P σ_s).scale m .exc = P.scale m .exc := by rfl

/-- `wanderingSstScaleParams` preserves outgoing PV spatial scales. -/
@[simp, grind =]
theorem wanderingSstScaleParams_scale_pv (P : NeuralFieldParams) (σ_s : ℝ) (m : SubtypePop) :
    (wanderingSstScaleParams P σ_s).scale m .pv = P.scale m .pv := by rfl

/-- `wanderingSstScaleParams` sets all outgoing SST spatial scales to `σ_s`. -/
@[simp, grind =]
theorem wanderingSstScaleParams_scale_sst (P : NeuralFieldParams) (σ_s : ℝ) (m : SubtypePop) :
    (wanderingSstScaleParams P σ_s).scale m .sst = σ_s := by rfl

/-- `wanderingSstScaleParams` preserves all membrane time constants. -/
@[simp, grind =]
theorem wanderingSstScaleParams_tau (P : NeuralFieldParams) (σ_s : ℝ) (m : SubtypePop) :
    (wanderingSstScaleParams P σ_s).tau m = P.tau m := by rfl

/-- `wanderingSstScaleParams` preserves `IsAdmissibleParams` for every positive `\sigma_s > 0`. -/
theorem IsAdmissibleParams.wanderingSstScaleParams {P : NeuralFieldParams}
    (hP : IsAdmissibleParams P) {σ_s : ℝ} (hσ : 0 < σ_s) :
    IsAdmissibleParams (Papers.arxiv_2609_13074.wanderingSstScaleParams P σ_s) := by
  rw [isAdmissibleParams_iff]
  refine ⟨fun m n ↦ hP.amp_nonneg m n, fun m n ↦ ?_, hP.tau_exc, fun m ↦ hP.tau_pos m⟩
  cases n
  · exact hP.scale_pos m .exc
  · exact hP.scale_pos m .pv
  · exact hσ

/-- `wanderingSstScaleParams` preserves `IsBaselineMotif`. -/
theorem IsBaselineMotif.wanderingSstScaleParams {P : NeuralFieldParams} (hP : IsBaselineMotif P)
    (σ_s : ℝ) : IsBaselineMotif (Papers.arxiv_2609_13074.wanderingSstScaleParams P σ_s) := by
  rw [isBaselineMotif_iff]; exact ⟨hP.amp_sst_pv, hP.amp_sst_sst⟩

/-- At `\sigma_s = 2`, `wanderingSstScaleParams tableOneParams 2` coincides with `tableOneParams`.
-/
@[simp, grind =]
theorem wanderingSstScaleParams_tableOneParams_two :
    wanderingSstScaleParams tableOneParams 2 = tableOneParams :=
  NeuralFieldParams.ext (by ext m n; rfl) (by ext m n; cases m <;> cases n <;> simp) (by ext m; rfl)

/-- Neural-field parameter set with weak inter-inhibitory coupling `A_{mn} = 1 / 100` for all
`m, n \in \{\mathrm{pv}, \mathrm{sst}\}` and default spatial scales and time constants. -/
def wanderingWeakInhibParams : NeuralFieldParams where
  amp m n := if m = .sst ∧ (n = .pv ∨ n = .sst) then 1 / 100 else tableOneParams.amp m n
  scale := tableOneParams.scale
  tau := tableOneParams.tau

/-- Unfolds `wanderingWeakInhibParams`. -/
theorem wanderingWeakInhibParams_def :
    wanderingWeakInhibParams =
      { amp := fun m n ↦
          if m = .sst ∧ (n = .pv ∨ n = .sst) then 1 / 100 else tableOneParams.amp m n
        scale := tableOneParams.scale
        tau := tableOneParams.tau } := by rfl

/-- Entrywise amplitudes of `wanderingWeakInhibParams`. -/
@[simp, grind =]
theorem wanderingWeakInhibParams_amp (m n : SubtypePop) :
    wanderingWeakInhibParams.amp m n =
      if m = .sst ∧ (n = .pv ∨ n = .sst) then 1 / 100 else tableOneParams.amp m n := by rfl

/-- Entrywise spatial scales of `wanderingWeakInhibParams`. -/
@[simp, grind =]
theorem wanderingWeakInhibParams_scale (m n : SubtypePop) :
    wanderingWeakInhibParams.scale m n = tableOneParams.scale m n := by rfl

/-- Unit membrane time constants of `wanderingWeakInhibParams`. -/
@[simp, grind =]
theorem wanderingWeakInhibParams_tau (m : SubtypePop) : wanderingWeakInhibParams.tau m = 1 := by
  change tableOneParams.tau m = 1; simp

/-- `wanderingWeakInhibParams` satisfies physical admissibility `IsAdmissibleParams`. -/
theorem isAdmissibleParams_wanderingWeakInhibParams :
    IsAdmissibleParams wanderingWeakInhibParams := by
  rw [isAdmissibleParams_iff]
  refine ⟨fun m n ↦ ?_, fun m n ↦ isAdmissibleParams_tableOneParams.scale_pos m n,
    wanderingWeakInhibParams_tau .exc, fun m ↦ isAdmissibleParams_tableOneParams.tau_pos m⟩
  cases m <;> cases n <;> simp <;> norm_num

/-- At `\sigma_s = 2`, `wanderingSstScaleParams wanderingWeakInhibParams 2` coincides with
`wanderingWeakInhibParams`. -/
@[simp, grind =]
theorem wanderingSstScaleParams_wanderingWeakInhibParams_two :
    wanderingSstScaleParams wanderingWeakInhibParams 2 = wanderingWeakInhibParams :=
  NeuralFieldParams.ext (by ext m n; rfl) (by ext m n; cases m <;> cases n <;> simp) (by ext m; rfl)

private lemma exp_neg_iv {v lo hi : ℝ}
    (hv : 0 ≤ v ∧ v ≤ 4 ∧ 0 < lo ∧
      lo * (1 + (v / 4) + (v / 4) ^ 2 / 2 + (v / 4) ^ 3 / 6 + (v / 4) ^ 4 * 5 / 96) ^ 4 ≤ 1 ∧
      1 ≤ hi * (1 + (v / 4) + (v / 4) ^ 2 / 2 + (v / 4) ^ 3 / 6) ^ 4 := by norm_num) :
    lo ≤ Real.exp (-v) ∧ Real.exp (-v) ≤ hi := by
  rcases hv with ⟨hv0, hv4, hlo, hhi_poly, hlo_poly⟩
  set w := v / 4
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hw1 : w ≤ 1 := by dsimp [w]; linarith
  have hsum4 := Real.sum_le_exp_of_nonneg hw0 4
  have hub4 := Real.exp_bound' hw0 hw1 (n := 4) (by decide)
  have hsum_eq : (∑ m ∈ Finset.range 4, w ^ m / (m.factorial : ℝ)) =
      1 + w + w ^ 2 / 2 + w ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  rw [hsum_eq] at hsum4 hub4
  have hub4' : Real.exp w ≤ 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 * 5 / 96 := by
    norm_num [Nat.factorial] at hub4; linarith
  have hp_pos : 0 < 1 + w + w ^ 2 / 2 + w ^ 3 / 6 := by positivity
  have hexp_pow : Real.exp (-v) = 1 / (Real.exp w) ^ 4 := by
    rw [one_div, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; dsimp [w]; ring
  rw [hexp_pow]
  have hpow_lo := pow_le_pow_left₀ hp_pos.le hsum4 4
  have hpow_hi := pow_le_pow_left₀ (Real.exp_pos w).le hub4' 4
  have hexp4_pos : 0 < (Real.exp w) ^ 4 := pow_pos (Real.exp_pos w) 4
  refine ⟨(le_div_iff₀ hexp4_pos).mpr ((mul_le_mul_of_nonneg_left hpow_hi hlo.le).trans hhi_poly),
    (div_le_iff₀ hexp4_pos).mpr ?_⟩
  have hhi_pos : 0 < hi := by
    by_contra hnp; push Not at hnp
    linarith [mul_nonpos_of_nonpos_of_nonneg hnp (pow_nonneg hp_pos.le 4)]
  exact hlo_poly.trans (mul_le_mul_of_nonneg_left hpow_lo hhi_pos.le)

private lemma kernelDiff_eval (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop) :
    interfaceKernelDiff P a m n = P.amp m n *
      (Real.exp (-|a m - a n| / P.scale m n) - Real.exp (-|a m + a n| / P.scale m n)) := by
  rw [interfaceKernelDiff_def, interfaceKernelMinus_def, interfaceKernelPlus_def,
    expWeightKernel_def, expWeightKernel_def]; ring

private lemma dW_benchmark_fixed_bounds {P : NeuralFieldParams}
    (hamp : P.amp .exc .exc = 3 / 5 ∧ P.amp .exc .pv = 3 / 20 ∧ P.amp .pv .exc = 1 / 5 ∧
      P.amp .pv .pv = 1 / 100 ∧ P.amp .sst .exc = 1 / 10)
    (hsc : P.scale .exc .exc = 1 ∧ P.scale .exc .pv = 3 / 2 ∧ P.scale .pv .exc = 8 / 5 ∧
      P.scale .pv .pv = 1 ∧ P.scale .sst .exc = 2) :
    let a := benchmarkHalfwidths
    (5808 / 10000 ≤ interfaceKernelDiff P a .exc .exc ∧
      interfaceKernelDiff P a .exc .exc ≤ 5820 / 10000) ∧
    (8685 / 100000 ≤ interfaceKernelDiff P a .exc .pv ∧
      interfaceKernelDiff P a .exc .pv ≤ 873 / 10000) ∧
    (1152 / 10000 ≤ interfaceKernelDiff P a .pv .exc ∧
      interfaceKernelDiff P a .pv .exc ≤ 1158 / 10000) ∧
    (916 / 100000 ≤ interfaceKernelDiff P a .pv .pv ∧
      interfaceKernelDiff P a .pv .pv ≤ 919 / 100000) ∧
    (684 / 10000 ≤ interfaceKernelDiff P a .sst .exc ∧
      interfaceKernelDiff P a .sst .exc ≤ 687 / 10000) := by
  intro a
  rcases hamp with ⟨hee_a, hep_a, hpe_a, hpp_a, hse_a⟩
  rcases hsc with ⟨hee_s, hep_s, hpe_s, hpp_s, hse_s⟩
  have hb72 := exp_neg_iv (v := 7 / 2) (lo := 30 / 1000) (hi := 32 / 1000)
  have hb13 := exp_neg_iv (v := 1 / 3) (lo := 716 / 1000) (hi := 717 / 1000)
  have hb2 := exp_neg_iv (v := 2) (lo := 135 / 1000) (hi := 137 / 1000)
  have hb516 := exp_neg_iv (v := 5 / 16) (lo := 731 / 1000) (hi := 732 / 1000)
  have hb158 := exp_neg_iv (v := 15 / 8) (lo := 153 / 1000) (hi := 155 / 1000)
  have hb52 := exp_neg_iv (v := 5 / 2) (lo := 81 / 1000) (hi := 84 / 1000)
  have hb18 := exp_neg_iv (v := 1 / 8) (lo := 882 / 1000) (hi := 883 / 1000)
  have hb138 := exp_neg_iv (v := 13 / 8) (lo := 196 / 1000) (hi := 198 / 1000)
  simp only [kernelDiff_eval, a, benchmarkHalfwidths_exc, benchmarkHalfwidths_pv,
    benchmarkHalfwidths_sst, hee_a, hep_a, hpe_a, hpp_a, hse_a, hee_s, hep_s, hpe_s, hpp_s, hse_s]
  norm_num at hb72 hb13 hb2 hb516 hb158 hb52 hb18 hb138 ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma dW_benchmark_sst_two_bounds {P : NeuralFieldParams}
    (h : P.amp .exc .sst = 3 / 20 ∧ P.amp .pv .sst = 1 / 100 ∧
      P.scale .exc .sst = 2 ∧ P.scale .pv .sst = 2) :
    let a := benchmarkHalfwidths
    (1026 / 10000 ≤ interfaceKernelDiff P a .exc .sst ∧
      interfaceKernelDiff P a .exc .sst ≤ 1031 / 10000) ∧
    (628 / 100000 ≤ interfaceKernelDiff P a .pv .sst ∧
      interfaceKernelDiff P a .pv .sst ≤ 631 / 100000) := by
  intro a; rcases h with ⟨h1, h2, h3, h4⟩
  have hb18 := exp_neg_iv (v := 1 / 8) (lo := 882 / 1000) (hi := 883 / 1000)
  have hb138 := exp_neg_iv (v := 13 / 8) (lo := 196 / 1000) (hi := 198 / 1000)
  have hb118 := exp_neg_iv (v := 11 / 8) (lo := 252 / 1000) (hi := 254 / 1000)
  simp only [kernelDiff_eval, a, benchmarkHalfwidths_exc, benchmarkHalfwidths_pv,
    benchmarkHalfwidths_sst, h1, h2, h3, h4]
  norm_num at hb18 hb138 hb118 ⊢; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma dW_benchmark_sst_six_bounds {P : NeuralFieldParams}
    (h : P.amp .exc .sst = 3 / 20 ∧ P.amp .pv .sst = 1 / 100 ∧
      P.scale .exc .sst = 6 ∧ P.scale .pv .sst = 6) :
    let a := benchmarkHalfwidths
    (565 / 10000 ≤ interfaceKernelDiff P a .exc .sst ∧
      interfaceKernelDiff P a .exc .sst ≤ 569 / 10000) ∧
    (326 / 100000 ≤ interfaceKernelDiff P a .pv .sst ∧
      interfaceKernelDiff P a .pv .sst ≤ 328 / 100000) := by
  intro a; rcases h with ⟨h1, h2, h3, h4⟩
  have hb124 := exp_neg_iv (v := 1 / 24) (lo := 959 / 1000) (hi := 960 / 1000)
  have hb1324 := exp_neg_iv (v := 13 / 24) (lo := 581 / 1000) (hi := 582 / 1000)
  have hb1124 := exp_neg_iv (v := 11 / 24) (lo := 632 / 1000) (hi := 633 / 1000)
  simp only [kernelDiff_eval, a, benchmarkHalfwidths_exc, benchmarkHalfwidths_pv,
    benchmarkHalfwidths_sst, h1, h2, h3, h4]
  norm_num at hb124 hb1324 hb1124 ⊢; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma deriv_neg_and_slope_eq (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m : SubtypePop)
    (hpos : 0 < interfaceKernelDiff P a m .exc - interfaceKernelDiff P a m .pv -
      interfaceKernelDiff P a m .sst) :
    deriv (stationaryBumpProfile P a m) (a m) < 0 ∧
      interfaceSlopeAbs P a m = interfaceKernelDiff P a m .exc -
        interfaceKernelDiff P a m .pv - interfaceKernelDiff P a m .sst := by
  have hd : deriv (stationaryBumpProfile P a m) (a m) =
      -(interfaceKernelDiff P a m .exc - interfaceKernelDiff P a m .pv -
        interfaceKernelDiff P a m .sst) := by
    rw [deriv_stationaryBumpProfile_at_halfwidth_eq_neg_sum, sum_subtypePop]
    simp only [popSign_exc, popSign_pv, popSign_sst]; ring
  have hlt : deriv (stationaryBumpProfile P a m) (a m) < 0 := by linarith
  exact ⟨hlt, by rw [interfaceSlopeAbs_eq_neg_deriv_of_neg hlt, hd, neg_neg]⟩

private lemma benchmark_wandering_interval_prop {P : NeuralFieldParams} (hτ : ∀ m, P.tau m = 1)
    (hfixed : (5808 / 10000 ≤ interfaceKernelDiff P benchmarkHalfwidths .exc .exc ∧
        interfaceKernelDiff P benchmarkHalfwidths .exc .exc ≤ 5820 / 10000) ∧
      (8685 / 100000 ≤ interfaceKernelDiff P benchmarkHalfwidths .exc .pv ∧
        interfaceKernelDiff P benchmarkHalfwidths .exc .pv ≤ 873 / 10000) ∧
      (1152 / 10000 ≤ interfaceKernelDiff P benchmarkHalfwidths .pv .exc ∧
        interfaceKernelDiff P benchmarkHalfwidths .pv .exc ≤ 1158 / 10000) ∧
      (916 / 100000 ≤ interfaceKernelDiff P benchmarkHalfwidths .pv .pv ∧
        interfaceKernelDiff P benchmarkHalfwidths .pv .pv ≤ 919 / 100000) ∧
      (684 / 10000 ≤ interfaceKernelDiff P benchmarkHalfwidths .sst .exc ∧
        interfaceKernelDiff P benchmarkHalfwidths .sst .exc ≤ 687 / 10000))
    {es_lo es_hi ps_lo ps_hi sp_lo sp_hi ss_lo ss_hi bs_lo bs_hi bp_lo bp_hi sd_lo sd_hi : ℝ}
    (hes : es_lo ≤ interfaceKernelDiff P benchmarkHalfwidths .exc .sst ∧
      interfaceKernelDiff P benchmarkHalfwidths .exc .sst ≤ es_hi)
    (hps : ps_lo ≤ interfaceKernelDiff P benchmarkHalfwidths .pv .sst ∧
      interfaceKernelDiff P benchmarkHalfwidths .pv .sst ≤ ps_hi)
    (hsp : sp_lo ≤ interfaceKernelDiff P benchmarkHalfwidths .sst .pv ∧
      interfaceKernelDiff P benchmarkHalfwidths .sst .pv ≤ sp_hi)
    (hss : ss_lo ≤ interfaceKernelDiff P benchmarkHalfwidths .sst .sst ∧
      interfaceKernelDiff P benchmarkHalfwidths .sst .sst ≤ ss_hi)
    (hchk : 0 ≤ es_lo ∧ 0 ≤ sp_lo ∧ 0 < 5808 / 10000 - 873 / 10000 - es_hi ∧
      0 < 1152 / 10000 - 919 / 100000 - ps_hi ∧ 0 < 684 / 10000 - sp_hi - ss_hi ∧
      0 < (1152 / 10000 - 919 / 100000 - ps_hi + 916 / 100000) * (684 / 10000) -
        (1158 / 10000) * sp_hi ∧ bs_lo < 0 ∧ bs_hi < 0 ∧ bp_lo < 0 ∧ bp_hi < 0 ∧
      bs_lo * ((1152 / 10000 - 919 / 100000 - ps_hi + 916 / 100000) * (684 / 10000) -
        (1158 / 10000) * sp_hi) ≤
        -(1158 / 10000 - 916 / 100000 - ps_lo + 919 / 100000) * (873 / 10000 + es_hi) +
          (1152 / 10000) * (8685 / 100000) ∧
      -(1152 / 10000 - 919 / 100000 - ps_hi + 916 / 100000) * (8685 / 100000 + es_lo) +
        (1158 / 10000) * (873 / 10000) ≤
        bs_hi * ((1158 / 10000 - 916 / 100000 - ps_lo + 919 / 100000) * (687 / 10000) -
          (1152 / 10000) * sp_lo) ∧
      bp_lo * (1152 / 10000 - 919 / 100000 - ps_hi + 916 / 100000) ≤
        -(873 / 10000 + bs_hi * sp_lo) ∧
      -(8685 / 100000 + bs_lo * sp_hi) ≤
        bp_hi * (1158 / 10000 - 916 / 100000 - ps_lo + 919 / 100000) ∧
      sd_lo < (5808 / 10000 - 873 / 10000 - es_hi) +
        bp_lo * (1158 / 10000 - 916 / 100000 - ps_lo) + bs_lo * (687 / 10000 - sp_lo - ss_lo) ∧
      (5820 / 10000 - 8685 / 100000 - es_lo) +
        bp_hi * (1152 / 10000 - 919 / 100000 - ps_hi) + bs_hi * (684 / 10000 - sp_hi - ss_hi) <
        sd_hi := by norm_num) :
    let a := benchmarkHalfwidths
    let β := adjointNullCoeffs P a
    (∀ n, deriv (stationaryBumpProfile P a n) (a n) < 0) ∧
    0 < adjointBetaDenom P a ∧
    (sd_lo < adjointSolDenominator P a β ∧ adjointSolDenominator P a β < sd_hi) ∧
    (bp_lo ≤ β .pv ∧ β .pv ≤ bp_hi) ∧ (bs_lo ≤ β .sst ∧ β .sst ≤ bs_hi) := by
  dsimp only
  obtain ⟨hee, hep, hpe, hpp, hse⟩ := hfixed
  rcases hchk with ⟨hes_nn, hsp_nn, hSe_pos, hSp_pos, hSs_pos, hden_pos_num, hbs_lo_neg,
    hbs_hi_neg, hbp_lo_neg, hbp_hi_neg, hbs_lo_chk, hbs_hi_chk, hbp_lo_chk, hbp_hi_chk,
    hsd_lo_chk, hsd_hi_chk⟩
  obtain ⟨hde, hse_eq⟩ := deriv_neg_and_slope_eq P benchmarkHalfwidths .exc
    (by linarith only [hSe_pos, hee.1, hep.2, hes.2])
  obtain ⟨hdp, hsp_eq⟩ := deriv_neg_and_slope_eq P benchmarkHalfwidths .pv
    (by linarith only [hSp_pos, hpe.1, hpp.2, hps.2])
  obtain ⟨hds, hss_eq⟩ := deriv_neg_and_slope_eq P benchmarkHalfwidths .sst
    (by linarith only [hSs_pos, hse.1, hsp.2, hss.2])
  have hderiv : ∀ n, deriv (stationaryBumpProfile P benchmarkHalfwidths n)
      (benchmarkHalfwidths n) < 0 := fun n ↦ by
    cases n <;> assumption
  set M_p := interfaceSlopeAbs P benchmarkHalfwidths .pv +
    interfaceKernelDiff P benchmarkHalfwidths .pv .pv
  set Mp_lo : ℝ := 1152 / 10000 - 919 / 100000 - ps_hi + 916 / 100000
  set Mp_hi : ℝ := 1158 / 10000 - 916 / 100000 - ps_lo + 919 / 100000
  have hMp_lo_pos : 0 < Mp_lo := by dsimp only [Mp_lo]; linarith only [hSp_pos]
  have hMp_lo : Mp_lo ≤ M_p := by
    dsimp only [M_p, Mp_lo]; rw [hsp_eq]; linarith only [hpe.1, hps.2]
  have hMp_hi : M_p ≤ Mp_hi := by
    dsimp only [M_p, Mp_hi]; rw [hsp_eq]; linarith only [hpe.2, hps.1]
  have hMp_pos : 0 < M_p := lt_of_lt_of_le hMp_lo_pos hMp_lo
  have hden_lo : Mp_lo * (684 / 10000) - (1158 / 10000) * sp_hi ≤
      adjointBetaDenom P benchmarkHalfwidths := by
    have h1 := mul_le_mul hMp_lo hse.1 (by norm_num) hMp_pos.le
    have h2 := mul_le_mul hpe.2 hsp.2 (hsp_nn.trans hsp.1) (by norm_num)
    rw [adjointBetaDenom_def]
    dsimp only [M_p] at h1
    linarith only [h1, h2]
  have hden_hi : adjointBetaDenom P benchmarkHalfwidths ≤
      Mp_hi * (687 / 10000) - (1152 / 10000) * sp_lo := by
    have h1 := mul_le_mul hMp_hi hse.2 (by linarith only [hse.1]) (hMp_pos.le.trans hMp_hi)
    have h2 := mul_le_mul hpe.1 hsp.1 hsp_nn (by linarith only [hpe.1])
    rw [adjointBetaDenom_def]
    dsimp only [M_p] at h1
    linarith only [h1, h2]
  have hden_pos : 0 < adjointBetaDenom P benchmarkHalfwidths := by
    linarith only [hden_pos_num, hden_lo]
  have hSe_sub : interfaceSlopeAbs P benchmarkHalfwidths .exc -
      interfaceKernelDiff P benchmarkHalfwidths .exc .exc =
      -(interfaceKernelDiff P benchmarkHalfwidths .exc .pv +
        interfaceKernelDiff P benchmarkHalfwidths .exc .sst) := by
    rw [hse_eq]; ring
  have hbs : bs_lo ≤ adjointNullCoeffs P benchmarkHalfwidths .sst ∧
      adjointNullCoeffs P benchmarkHalfwidths .sst ≤ bs_hi := by
    rw [adjointNullCoeffs_sst, adjointBetaSst_def, hSe_sub,
      show interfaceSlopeAbs P benchmarkHalfwidths .pv +
        interfaceKernelDiff P benchmarkHalfwidths .pv .pv = M_p from rfl, mul_neg]
    rw [neg_mul] at hbs_lo_chk hbs_hi_chk
    have hnum1 := mul_le_mul hMp_hi (add_le_add hep.2 hes.2)
      (by linarith only [hep.1, hes.1, hes_nn]) (hMp_pos.le.trans hMp_hi)
    have hnum2 := mul_le_mul hpe.1 hep.1 (by norm_num) (by linarith only [hpe.1])
    have hnum3 := mul_le_mul hMp_lo (add_le_add hep.1 hes.1)
      (by linarith only [hes_nn]) hMp_pos.le
    have hnum4 := mul_le_mul hpe.2 hep.2 (by linarith only [hep.1]) (by norm_num)
    have hden1 := mul_le_mul_of_nonpos_left hden_lo hbs_lo_neg.le
    have hden2 := mul_le_mul_of_nonpos_left hden_hi hbs_hi_neg.le
    exact ⟨(le_div_iff₀ hden_pos).mpr (by linarith only [hnum1, hnum2, hden1, hbs_lo_chk]),
      (div_le_iff₀ hden_pos).mpr (by linarith only [hnum3, hnum4, hden2, hbs_hi_chk])⟩
  have hbp : bp_lo ≤ adjointNullCoeffs P benchmarkHalfwidths .pv ∧
      adjointNullCoeffs P benchmarkHalfwidths .pv ≤ bp_hi := by
    rw [adjointNullCoeffs_pv, adjointBetaPv_def, ← adjointNullCoeffs_sst,
      show interfaceSlopeAbs P benchmarkHalfwidths .pv +
        interfaceKernelDiff P benchmarkHalfwidths .pv .pv = M_p from rfl]
    have hsp_nn' : 0 ≤ interfaceKernelDiff P benchmarkHalfwidths .sst .pv := hsp_nn.trans hsp.1
    have hp1 := (mul_le_mul_of_nonneg_right hbs.2 hsp_nn').trans
      (mul_le_mul_of_nonpos_left hsp.1 hbs_hi_neg.le)
    have hp2 := (mul_le_mul_of_nonpos_left hsp.2 hbs_lo_neg.le).trans
      (mul_le_mul_of_nonneg_right hbs.1 hsp_nn')
    have hm1 := mul_le_mul_of_nonpos_left hMp_lo hbp_lo_neg.le
    have hm2 := mul_le_mul_of_nonpos_left hMp_hi hbp_hi_neg.le
    exact ⟨(le_div_iff₀ hMp_pos).mpr (by linarith only [hm1, hbp_lo_chk, hep.2, hp1]),
      (div_le_iff₀ hMp_pos).mpr (by linarith only [hm2, hbp_hi_chk, hep.1, hp2])⟩
  have hsd_eq : adjointSolDenominator P benchmarkHalfwidths
      (adjointNullCoeffs P benchmarkHalfwidths) =
      interfaceSlopeAbs P benchmarkHalfwidths .exc +
      adjointNullCoeffs P benchmarkHalfwidths .pv *
        interfaceSlopeAbs P benchmarkHalfwidths .pv +
      adjointNullCoeffs P benchmarkHalfwidths .sst *
        interfaceSlopeAbs P benchmarkHalfwidths .sst := by
    rw [adjointSolDenominator_eq_three_terms, hτ .exc, hτ .pv, hτ .sst, adjointNullCoeffs_exc]; ring
  have hsd : sd_lo < adjointSolDenominator P benchmarkHalfwidths
      (adjointNullCoeffs P benchmarkHalfwidths) ∧
      adjointSolDenominator P benchmarkHalfwidths
        (adjointNullCoeffs P benchmarkHalfwidths) < sd_hi := by
    have hSp_lo : 1152 / 10000 - 919 / 100000 - ps_hi ≤
        interfaceSlopeAbs P benchmarkHalfwidths .pv := by
      rw [hsp_eq]; linarith only [hpe.1, hpp.2, hps.2]
    have hSp_hi : interfaceSlopeAbs P benchmarkHalfwidths .pv ≤
        1158 / 10000 - 916 / 100000 - ps_lo := by
      rw [hsp_eq]; linarith only [hpe.2, hpp.1, hps.1]
    have hSs_lo : 684 / 10000 - sp_hi - ss_hi ≤
        interfaceSlopeAbs P benchmarkHalfwidths .sst := by
      rw [hss_eq]; linarith only [hse.1, hsp.2, hss.2]
    have hSs_hi : interfaceSlopeAbs P benchmarkHalfwidths .sst ≤
        687 / 10000 - sp_lo - ss_lo := by
      rw [hss_eq]; linarith only [hse.2, hsp.1, hss.1]
    have hp_lo := (mul_le_mul_of_nonpos_left hSp_hi hbp_lo_neg.le).trans
      (mul_le_mul_of_nonneg_right hbp.1 (hSp_pos.le.trans hSp_lo))
    have hp_hi := (mul_le_mul_of_nonneg_right hbp.2 (hSp_pos.le.trans hSp_lo)).trans
      (mul_le_mul_of_nonpos_left hSp_lo hbp_hi_neg.le)
    have hs_lo := (mul_le_mul_of_nonpos_left hSs_hi hbs_lo_neg.le).trans
      (mul_le_mul_of_nonneg_right hbs.1 (hSs_pos.le.trans hSs_lo))
    have hs_hi := (mul_le_mul_of_nonneg_right hbs.2 (hSs_pos.le.trans hSs_lo)).trans
      (mul_le_mul_of_nonpos_left hSs_lo hbs_hi_neg.le)
    rw [hsd_eq, hse_eq]
    exact ⟨by linarith only [hsd_lo_chk, hp_lo, hs_lo, hee.1, hep.2, hes.2],
      by linarith only [hsd_hi_chk, hp_hi, hs_hi, hee.2, hep.1, hes.1]⟩
  exact ⟨hderiv, hden_pos, hsd, hbp, hbs⟩

private lemma effectiveDiffusionCoeff_lt_of_norm_sq_lt {P₁ P₂ : NeuralFieldParams} {κ : ℝ}
    (hκ : κ ≠ 0) {a β₁ β₂ : SubtypePop → ℝ} (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 180)
    (hβ₁e : β₁ .exc = 1) (hβ₂e : β₂ .exc = 1)
    (he : 1 / (adjointSolDenominator P₁ a β₁) ^ 2 < 1 / (adjointSolDenominator P₂ a β₂) ^ 2)
    (hp : (β₁ .pv / adjointSolDenominator P₁ a β₁) ^ 2 <
      (β₂ .pv / adjointSolDenominator P₂ a β₂) ^ 2)
    (hs : (β₁ .sst / adjointSolDenominator P₁ a β₁) ^ 2 <
      (β₂ .sst / adjointSolDenominator P₂ a β₂) ^ 2) :
    effectiveDiffusionCoeff P₁ κ a β₁ < effectiveDiffusionCoeff P₂ κ a β₂ := by
  have hrew (P : NeuralFieldParams) (β : SubtypePop → ℝ) (hβe : β .exc = 1) :
      effectiveDiffusionCoeff P κ a β = (1 / 2) *
        ((1 / (adjointSolDenominator P a β) ^ 2) *
          (spatialNoiseCovShift κ 0 - spatialNoiseCovShift κ (2 * a .exc)) +
        ((β .pv / adjointSolDenominator P a β) ^ 2) *
          (spatialNoiseCovShift κ 0 - spatialNoiseCovShift κ (2 * a .pv)) +
        ((β .sst / adjointSolDenominator P a β) ^ 2) *
          (spatialNoiseCovShift κ 0 - spatialNoiseCovShift κ (2 * a .sst))) := by
    rw [effectiveDiffusionCoeff_def, sum_subtypePop]
    simp only [diffusionNoiseComponent_def, hβe, one_pow, one_mul, div_eq_mul_inv,
      mul_inv (2 : ℝ) ((adjointSolDenominator P a β) ^ 2)]; ring
  rw [hrew P₁ β₁ hβ₁e, hrew P₂ β₂ hβ₂e]
  have h1 := mul_lt_mul_of_pos_right he (spatialNoiseCovShift_sub_pos hκ (ha .exc))
  have h2 := mul_lt_mul_of_pos_right hp (spatialNoiseCovShift_sub_pos hκ (ha .pv))
  have h3 := mul_lt_mul_of_pos_right hs (spatialNoiseCovShift_sub_pos hκ (ha .sst))
  linarith

/-- **Theoretical Diffusion Reduction Under Broader SST Spatial Footprint (Weak Coupling)**:
for **every** nonzero spatial noise concentration `\kappa \ne 0` (including `\kappa = 1017`),
tripling `\sigma_{es} = \sigma_{ps} = \sigma_{ss}` from `2` to `6` at `benchmarkHalfwidths` strictly
decreases `effectiveDiffusionCoeff`. -/
theorem effectiveDiffusionCoeff_wanderingWeakInhib_six_lt_two {κ : ℝ} (hκ : κ ≠ 0) :
    let P₂ := wanderingWeakInhibParams
    let P₆ := wanderingSstScaleParams wanderingWeakInhibParams 6
    let a := benchmarkHalfwidths
    effectiveDiffusionCoeff P₆ κ a (adjointNullCoeffs P₆ a) <
      effectiveDiffusionCoeff P₂ κ a (adjointNullCoeffs P₂ a) := by
  intro P₂ P₆ a
  have hb18 := exp_neg_iv (v := 1 / 8) (lo := 882 / 1000) (hi := 883 / 1000)
  have hb118 := exp_neg_iv (v := 11 / 8) (lo := 252 / 1000) (hi := 254 / 1000)
  have hb32 := exp_neg_iv (v := 3 / 2) (lo := 223 / 1000) (hi := 224 / 1000)
  have hb12 := exp_neg_iv (v := 1 / 2) (lo := 606 / 1000) (hi := 607 / 1000)
  have hsp₂ : 628 / 100000 ≤ interfaceKernelDiff P₂ a .sst .pv ∧
      interfaceKernelDiff P₂ a .sst .pv ≤ 631 / 100000 := by
    rw [kernelDiff_eval]; simp only [P₂, a, benchmarkHalfwidths_sst, benchmarkHalfwidths_pv,
      wanderingWeakInhibParams_amp, wanderingWeakInhibParams_scale, tableOneParams_scale_sst_pv]
    norm_num at hb18 hb118 ⊢; exact ⟨by linarith, by linarith⟩
  have hsp₆ : 628 / 100000 ≤ interfaceKernelDiff P₆ a .sst .pv ∧
      interfaceKernelDiff P₆ a .sst .pv ≤ 631 / 100000 := by
    rwa [kernelDiff_eval, wanderingSstScaleParams_amp, wanderingSstScaleParams_scale_pv,
      ← kernelDiff_eval]
  have hss₂ : 776 / 100000 ≤ interfaceKernelDiff P₂ a .sst .sst ∧
      interfaceKernelDiff P₂ a .sst .sst ≤ 777 / 100000 := by
    rw [kernelDiff_eval]; simp only [P₂, a, benchmarkHalfwidths_sst, wanderingWeakInhibParams_amp,
      wanderingWeakInhibParams_scale, tableOneParams_scale_sst_sst]
    norm_num at hb32 ⊢; exact ⟨by linarith, by linarith⟩
  have hss₆ : 393 / 100000 ≤ interfaceKernelDiff P₆ a .sst .sst ∧
      interfaceKernelDiff P₆ a .sst .sst ≤ 394 / 100000 := by
    rw [kernelDiff_eval]; simp only [P₆, a, benchmarkHalfwidths_sst,
      wanderingSstScaleParams_amp, wanderingWeakInhibParams_amp, wanderingSstScaleParams_scale_sst]
    norm_num at hb12 ⊢; exact ⟨by linarith, by linarith⟩
  have hs₂ := dW_benchmark_sst_two_bounds (P := P₂) (by simp [P₂])
  have hs₆ := dW_benchmark_sst_six_bounds (P := P₆) (by simp [P₆])
  obtain ⟨_, _, hsd₂, hbp₂, hbs₂⟩ := benchmark_wandering_interval_prop (P := P₂)
    (fun m ↦ by simp [P₂]) (dW_benchmark_fixed_bounds (by simp [P₂]) (by simp [P₂]))
    hs₂.1 hs₂.2 hsp₂ hss₂ (bs_lo := -162 / 100) (bs_hi := -154 / 100)
    (bp_lo := -715 / 1000) (bp_hi := -698 / 1000) (sd_lo := 230 / 1000) (sd_hi := 240 / 1000)
  obtain ⟨_, _, hsd₆, hbp₆, hbs₆⟩ := benchmark_wandering_interval_prop (P := P₆)
    (fun m ↦ by simp [P₆]) (dW_benchmark_fixed_bounds (by simp [P₆]) (by simp [P₆]))
    hs₆.1 hs₆.2 hsp₆ hss₆ (bs_lo := -90 / 100) (bs_hi := -84 / 100)
    (bp_lo := -735 / 1000) (bp_hi := -720 / 1000) (sd_lo := 307 / 1000) (sd_hi := 316 / 1000)
  set D₂ := adjointSolDenominator P₂ a (adjointNullCoeffs P₂ a)
  set D₆ := adjointSolDenominator P₆ a (adjointNullCoeffs P₆ a)
  have hD₂_pos : 0 < D₂ := by linarith [hsd₂.1]
  have hD₂_sq : 0 < D₂ ^ 2 := sq_pos_of_pos hD₂_pos
  have hD₆_sq : 0 < D₆ ^ 2 := sq_pos_of_pos (by linarith [hsd₆.1])
  refine effectiveDiffusionCoeff_lt_of_norm_sq_lt hκ
    (fun n ↦ ⟨benchmarkHalfwidths_pos n, benchmarkHalfwidths_lt_180 n⟩)
    (adjointNullCoeffs_exc P₆ a) (adjointNullCoeffs_exc P₂ a) ?_ ?_ ?_
  · exact one_div_lt_one_div_of_lt hD₂_sq
      (pow_lt_pow_left₀ (by linarith [hsd₂.2, hsd₆.1]) hD₂_pos.le two_ne_zero)
  · calc (adjointNullCoeffs P₆ a .pv / D₆) ^ 2
        = (adjointNullCoeffs P₆ a .pv) ^ 2 / D₆ ^ 2 := div_pow _ _ 2
      _ < 6 := (div_lt_iff₀ hD₆_sq).mpr (by
          dsimp only [a]; nlinarith only [hsd₆.1, hbp₆.1, hbp₆.2])
      _ < 8 := by norm_num
      _ < (adjointNullCoeffs P₂ a .pv) ^ 2 / D₂ ^ 2 := (lt_div_iff₀ hD₂_sq).mpr (by
          dsimp only [a]; nlinarith only [hD₂_pos, hsd₂.2, hbp₂.2])
      _ = (adjointNullCoeffs P₂ a .pv / D₂) ^ 2 := (div_pow _ _ 2).symm
  · calc (adjointNullCoeffs P₆ a .sst / D₆) ^ 2
        = (adjointNullCoeffs P₆ a .sst) ^ 2 / D₆ ^ 2 := div_pow _ _ 2
      _ < 9 := (div_lt_iff₀ hD₆_sq).mpr (by
          dsimp only [a]; nlinarith only [hsd₆.1, hbs₆.1, hbs₆.2])
      _ < 40 := by norm_num
      _ < (adjointNullCoeffs P₂ a .sst) ^ 2 / D₂ ^ 2 := (lt_div_iff₀ hD₂_sq).mpr (by
          dsimp only [a]; nlinarith only [hD₂_pos, hsd₂.2, hbs₂.2])
      _ = (adjointNullCoeffs P₂ a .sst / D₂) ^ 2 := (div_pow _ _ 2).symm

private lemma tableOne_two_benchmark_props :
    let P := tableOneParams
    let a := benchmarkHalfwidths
    let β := adjointNullCoeffs P a
    (∀ n, deriv (stationaryBumpProfile P a n) (a n) < 0) ∧
    0 < adjointBetaDenom P a ∧
    (209 / 1000 < adjointSolDenominator P a β ∧ adjointSolDenominator P a β < 219 / 1000) ∧
    (-802 / 1000 ≤ β .pv ∧ β .pv ≤ -792 / 1000) ∧
    (-146 / 100 ≤ β .sst ∧ β .sst ≤ -139 / 100) := by
  have hz_sp : (0 : ℝ) ≤ interfaceKernelDiff tableOneParams benchmarkHalfwidths .sst .pv ∧
      interfaceKernelDiff tableOneParams benchmarkHalfwidths .sst .pv ≤ 0 := by
    simp [kernelDiff_eval]
  have hz_ss : (0 : ℝ) ≤ interfaceKernelDiff tableOneParams benchmarkHalfwidths .sst .sst ∧
      interfaceKernelDiff tableOneParams benchmarkHalfwidths .sst .sst ≤ 0 := by
    simp [kernelDiff_eval]
  have hs₂ := dW_benchmark_sst_two_bounds (P := tableOneParams) (by simp)
  exact benchmark_wandering_interval_prop (P := tableOneParams) (fun m ↦ by simp)
    (dW_benchmark_fixed_bounds (by simp) (by simp)) hs₂.1 hs₂.2 hz_sp hz_ss

/-- **Theoretical Diffusion Reduction Under Broader SST Spatial Footprint (Baseline Architecture)**:
for **every** nonzero spatial noise concentration `\kappa \ne 0`, tripling `\sigma_{es} =
\sigma_{ps} = \sigma_{ss}` from `2` to `6` in `tableOneParams` at `benchmarkHalfwidths` strictly
decreases `effectiveDiffusionCoeff`. -/
theorem effectiveDiffusionCoeff_tableOne_six_lt_two {κ : ℝ} (hκ : κ ≠ 0) :
    let P₂ := tableOneParams
    let P₆ := wanderingSstScaleParams tableOneParams 6
    let a := benchmarkHalfwidths
    effectiveDiffusionCoeff P₆ κ a (adjointNullCoeffs P₆ a) <
      effectiveDiffusionCoeff P₂ κ a (adjointNullCoeffs P₂ a) := by
  intro P₂ P₆ a
  obtain ⟨_, _, hsd₂, hbp₂, hbs₂⟩ := tableOne_two_benchmark_props
  have hz_sp : (0 : ℝ) ≤ interfaceKernelDiff P₆ a .sst .pv ∧
      interfaceKernelDiff P₆ a .sst .pv ≤ 0 := by simp [P₆, kernelDiff_eval]
  have hz_ss : (0 : ℝ) ≤ interfaceKernelDiff P₆ a .sst .sst ∧
      interfaceKernelDiff P₆ a .sst .sst ≤ 0 := by simp [P₆, kernelDiff_eval]
  have hs₆ := dW_benchmark_sst_six_bounds (P := P₆) (by simp [P₆])
  obtain ⟨_, _, hsd₆, hbp₆, hbs₆⟩ := benchmark_wandering_interval_prop (P := P₆)
    (fun m ↦ by simp [P₆]) (dW_benchmark_fixed_bounds (by simp [P₆]) (by simp [P₆]))
    hs₆.1 hs₆.2 hz_sp hz_ss (bs_lo := -82 / 100) (bs_hi := -76 / 100)
    (bp_lo := -781 / 1000) (bp_hi := -771 / 1000) (sd_lo := 299 / 1000) (sd_hi := 308 / 1000)
  set D₂ := adjointSolDenominator P₂ a (adjointNullCoeffs P₂ a)
  set D₆ := adjointSolDenominator P₆ a (adjointNullCoeffs P₆ a)
  have hD₂_pos : 0 < D₂ := by linarith [hsd₂.1]
  have hD₂_sq : 0 < D₂ ^ 2 := sq_pos_of_pos hD₂_pos
  have hD₆_sq : 0 < D₆ ^ 2 := sq_pos_of_pos (by linarith [hsd₆.1])
  refine effectiveDiffusionCoeff_lt_of_norm_sq_lt hκ
    (fun n ↦ ⟨benchmarkHalfwidths_pos n, benchmarkHalfwidths_lt_180 n⟩)
    (adjointNullCoeffs_exc P₆ a) (adjointNullCoeffs_exc P₂ a) ?_ ?_ ?_
  · exact one_div_lt_one_div_of_lt hD₂_sq
      (pow_lt_pow_left₀ (by linarith [hsd₂.2, hsd₆.1]) hD₂_pos.le two_ne_zero)
  · calc (adjointNullCoeffs P₆ a .pv / D₆) ^ 2
        = (adjointNullCoeffs P₆ a .pv) ^ 2 / D₆ ^ 2 := div_pow _ _ 2
      _ < 7 := (div_lt_iff₀ hD₆_sq).mpr (by
          dsimp only [a]; nlinarith only [hsd₆.1, hbp₆.1, hbp₆.2])
      _ < 13 := by norm_num
      _ < (adjointNullCoeffs P₂ a .pv) ^ 2 / D₂ ^ 2 := (lt_div_iff₀ hD₂_sq).mpr (by
          dsimp only [P₂, a]; nlinarith only [hD₂_pos, hsd₂.2, hbp₂.2])
      _ = (adjointNullCoeffs P₂ a .pv / D₂) ^ 2 := (div_pow _ _ 2).symm
  · calc (adjointNullCoeffs P₆ a .sst / D₆) ^ 2
        = (adjointNullCoeffs P₆ a .sst) ^ 2 / D₆ ^ 2 := div_pow _ _ 2
      _ < 8 := (div_lt_iff₀ hD₆_sq).mpr (by
          dsimp only [a]; nlinarith only [hsd₆.1, hbs₆.1, hbs₆.2])
      _ < 40 := by norm_num
      _ < (adjointNullCoeffs P₂ a .sst) ^ 2 / D₂ ^ 2 := (lt_div_iff₀ hD₂_sq).mpr (by
          dsimp only [P₂, a]; nlinarith only [hD₂_pos, hsd₂.2, hbs₂.2])
      _ = (adjointNullCoeffs P₂ a .sst / D₂) ^ 2 := (div_pow _ _ 2).symm

/-- **Joint End-to-End Concrete Wandering Diffusion Witness**: for `tableOneParams`,
`tableOneNoiseAmp` (`\epsilon = 10^{-4}`), `tableOneKappa` (`\kappa = 1017`), and
`benchmarkHalfwidths`, there exists a nontrivial probability space carrying mutually independent von
Mises spatially filtered Wiener processes `W` across `(exc, pv, sst)` realizing downward transverse
interface crossings, `adjointNullCoeffs` solving `adjointNullResidual = 0` and annihilating
`linearPerturbOp`, zero mean, and strictly positive linear-in-time variance
`tableOneNoiseAmp * effectiveDiffusionCoeff * t > 0` for all `0 < t`. -/
theorem exists_tableOne_wandering_diffusion_witness {t : ℝ≥0} (ht : 0 < t) :
    let P := tableOneParams
    let a := benchmarkHalfwidths
    let β := adjointNullCoeffs P a
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P_prob : @Measure Ω mΩ) (W : SubtypePop → ℝ → ℝ≥0 → Ω → ℝ),
      (∀ n, deriv (stationaryBumpProfile P a n) (a n) < 0) ∧
      (∀ n, adjointNullResidual P a β n = 0) ∧
      (∀ ψ, adjointInterfacePairing β a (linearPerturbOp P a ψ) = 0) ∧
      (∀ n x ω, W n x 0 ω = 0) ∧
      @IsSpatiallyFilteredWienerField SubtypePop Ω mΩ
        (fun _ ↦ vonMisesFilter tableOneKappa) W P_prob ∧
      (@integral Ω ℝ _ _ mΩ P_prob (wanderingDisplacement P tableOneNoiseAmp W a β t) = 0) ∧
      (@integral Ω ℝ _ _ mΩ P_prob
          (fun ω ↦ (wanderingDisplacement P tableOneNoiseAmp W a β t ω) ^ 2) =
        tableOneNoiseAmp * effectiveDiffusionCoeff P tableOneKappa a β * (t : ℝ)) ∧
      (@ProbabilityTheory.variance Ω mΩ (wanderingDisplacement P tableOneNoiseAmp W a β t) P_prob =
        tableOneNoiseAmp * effectiveDiffusionCoeff P tableOneKappa a β * (t : ℝ)) ∧
      0 < @ProbabilityTheory.variance Ω mΩ
        (wanderingDisplacement P tableOneNoiseAmp W a β t) P_prob := by
  intro P a β
  obtain ⟨hderiv, hden_pos, hsd, _, _⟩ := tableOne_two_benchmark_props
  have hs_ne : ∀ n, interfaceSlopeAbs P a n ≠ 0 :=
    fun n ↦ interfaceSlopeAbs_ne_zero_iff.mpr (hderiv n).ne
  have hpv_ne : interfaceSlopeAbs P a .pv + interfaceKernelDiff P a .pv .pv ≠ 0 :=
    (pvSlopePlusSelfDiff_pos (isAdmissibleParams_tableOneParams.amp_nonneg .pv .pv)
      (isAdmissibleParams_tableOneParams.scale_pos .pv .pv)
      (benchmarkHalfwidths_nonneg .pv) (hs_ne .pv)).ne'
  have hnull : ∀ n, adjointNullResidual P a β n = 0 :=
    adjointNullCoeffs_mem_nullspace (fun m ↦ (hderiv m).le) hpv_ne hden_pos.ne'
  have horth : ∀ ψ, adjointInterfacePairing β a (linearPerturbOp P a ψ) = 0 :=
    adjointNullCoeffs_linearPerturbOp_eq_zero (fun m ↦ (hderiv m).le) hs_ne hpv_ne hden_pos.ne'
  obtain ⟨Ω, mΩ, hΩ, P_prob, W, hW0, hW⟩ :=
    exists_isSpatiallyFilteredWienerField
      (F := fun _ : SubtypePop ↦ vonMisesFilter tableOneKappa)
      (fun _ ↦ continuous_vonMisesFilter tableOneKappa)
  have hsd_pos : 0 < adjointSolDenominator P a β := by linarith [hsd.1]
  have ha_Ioo : ∀ n, a n ∈ Ioo (0 : ℝ) 180 :=
    fun n ↦ ⟨benchmarkHalfwidths_pos n, benchmarkHalfwidths_lt_180 n⟩
  have hβe_ne : β .exc ≠ 0 := by simp [β]
  exact ⟨Ω, mΩ, hΩ, P_prob, W, hderiv, hnull, horth, hW0, hW,
    wanderingDisplacement_mean_zero hW P tableOneNoiseAmp a β t,
    wanderingDisplacement_sq_integral_eq_diffusion hW P tableOneNoiseAmp_pos.le a β t,
    wanderingDisplacement_variance_eq_diffusion hW P tableOneNoiseAmp_pos.le a β t,
    wanderingDisplacement_variance_pos tableOneKappa_ne_zero hW tableOneNoiseAmp_pos ha_Ioo
      hβe_ne hsd_pos.ne' ht⟩

end Papers.arxiv_2609_13074
