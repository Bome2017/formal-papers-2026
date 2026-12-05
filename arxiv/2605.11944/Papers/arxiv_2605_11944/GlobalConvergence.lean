module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Debouchage, Xiaozhen Wang, Zhenjie
   Ren, Francois Buet-Golfouse, "Generative Transfer for Entropic Optimal Transport with Unknown
   Costs", arXiv:2605.11944, https://arxiv.org/abs/2605.11944. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.11944/README.md.
-/

public import Papers.arxiv_2605_11944.PotentialEvolution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global TV, `W₁`, and Pointwise Regression-Field Convergence of Discrete Pathwise Tilting

This module completes the theoretical guarantees of `arXiv:2605.11944` (Section 6 and
Appendix G) under standard Lean axioms:
1. Discrete-time Gibbs tilting sequence `discreteCouplingSeqFrom` / `discreteCouplingSeq` and
   piecewise-constant continuous-time coupling measure `discreteCouplingMeasureFromAt` /
   `discreteCouplingMeasureAt`, with probability and compact-support preservation.
2. Global Total Variation and 1-Wasserstein convergence (`global_tv_convergence_grid`,
   `imperfect_init_tv_and_w1_convergence`, `global_tv_and_w1_convergence`) for all `t ∈ [0, 1]`
   and `δ ∈ (0, 1]`, connecting `exactCouplingMeasure_eq_gibbsTilt`, `error_recursion_iterate`,
   and `wassersteinEDist_one_toReal_le_diam_mul_paperTVDist_of_support`.
3. Ideal and practical Gaussian-bridge regression targets `idealRegressionField` and
   `practicalRegressionField`, Weighted CFM identity `weightedBridgeField_gibbsTilt_eq`, pointwise
   and `L^∞(Ω)` convergence (`main_pointwise_convergence`), Appendix G one-step stability
   (`main_step_weighted_convergence`), and the end-to-end instantiation
   `unitBall_end_to_end_guarantees` on `unitBallTransferAssumptions d hd`.

## Main declarations

- `Papers.«arxiv-2605.11944».discreteCouplingSeqFrom`,
  `Papers.«arxiv-2605.11944».discreteCouplingSeq`,
  `Papers.«arxiv-2605.11944».discreteCouplingMeasureFromAt`,
  `Papers.«arxiv-2605.11944».discreteCouplingMeasureAt`.
- `Papers.«arxiv-2605.11944».global_tv_convergence_grid`,
  `Papers.«arxiv-2605.11944».imperfect_init_tv_and_w1_convergence`,
  `Papers.«arxiv-2605.11944».global_tv_and_w1_convergence`.
- `Papers.«arxiv-2605.11944».idealRegressionField`,
  `Papers.«arxiv-2605.11944».practicalRegressionField`,
  `Papers.«arxiv-2605.11944».main_pointwise_convergence`,
  `Papers.«arxiv-2605.11944».main_step_weighted_convergence`,
  `Papers.«arxiv-2605.11944».unitBall_end_to_end_guarantees`.

## Source correspondence

- `main.tex`: Section 6 (`\label{thm:global_tv_convergence}`,
  `\label{thm:main_convergence}`), Appendix G (`\label{app:error_analysis}`,
  `\label{rmk:imperfect_init}`, `\label{rmk:boundary_singularity}`).

## Formalization notes

- `main.tex`, Section 6 (`\label{thm:global_tv_convergence}`,
  `\label{thm:main_convergence}`) and Appendix G (`\label{app:error_analysis}`): invokes
  `joint_tilting_rate_regularity`, which requires `HasLipschitzDivGrad` beyond `C²` spatial
  regularity of `(u_t, v_t)` (see `Papers/arxiv-2605.11944/README.md` and
  `Papers/arxiv-2605.11944/Counterexamples.lean`).
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_11944

/-! ### 1. Discrete Gibbs tilting sequence and continuous-time interpolation -/

/-- Discrete-time Euler--Gibbs coupling sequence `\tilde{\pi}_k` starting from `π_init`, updated
via `gibbsTilt` with frozen exponent `δ * jointTiltingRate A (k * δ)`. -/
def discreteCouplingSeqFrom {d : ℕ} (A : TransferAssumptions d)
    (π_init : Measure (Euclid d × Euclid d)) (δ : ℝ) :
    ℕ → Measure (Euclid d × Euclid d)
  | 0 => π_init
  | k + 1 =>
      gibbsTilt (discreteCouplingSeqFrom A π_init δ k)
        (fun z ↦ δ * jointTiltingRate A ((k : ℝ) * δ) z)

/-- Base identity `discreteCouplingSeqFrom A π_init δ 0 = π_init`. -/
@[simp] theorem discreteCouplingSeqFrom_zero {d : ℕ} (A : TransferAssumptions d)
    (π_init : Measure (Euclid d × Euclid d)) (δ : ℝ) :
    discreteCouplingSeqFrom A π_init δ 0 = π_init := by rfl

/-- Step identity for `discreteCouplingSeqFrom`. -/
theorem discreteCouplingSeqFrom_succ {d : ℕ} (A : TransferAssumptions d)
    (π_init : Measure (Euclid d × Euclid d)) (δ : ℝ) (k : ℕ) :
    discreteCouplingSeqFrom A π_init δ (k + 1) =
      gibbsTilt (discreteCouplingSeqFrom A π_init δ k)
        (fun z ↦ δ * jointTiltingRate A ((k : ℝ) * δ) z) := by rfl

/-- Discrete-time Euler--Gibbs coupling sequence `\tilde{\pi}_k` starting from
`A.ref.π0Measure`. -/
def discreteCouplingSeq {d : ℕ} (A : TransferAssumptions d) (δ : ℝ) :
    ℕ → Measure (Euclid d × Euclid d) :=
  discreteCouplingSeqFrom A A.ref.π0Measure δ

/-- Unfolding identity for `discreteCouplingSeq`. -/
theorem discreteCouplingSeq_def {d : ℕ} (A : TransferAssumptions d) (δ : ℝ) :
    discreteCouplingSeq A δ = discreteCouplingSeqFrom A A.ref.π0Measure δ := by rfl

/-- Base identity `discreteCouplingSeq A δ 0 = A.ref.π0Measure`. -/
@[simp] theorem discreteCouplingSeq_zero {d : ℕ} (A : TransferAssumptions d) (δ : ℝ) :
    discreteCouplingSeq A δ 0 = A.ref.π0Measure := by rfl

/-- Step identity for `discreteCouplingSeq`. -/
theorem discreteCouplingSeq_succ {d : ℕ} (A : TransferAssumptions d) (δ : ℝ) (k : ℕ) :
    discreteCouplingSeq A δ (k + 1) =
      gibbsTilt (discreteCouplingSeq A δ k)
        (fun z ↦ δ * jointTiltingRate A ((k : ℝ) * δ) z) := by rfl

/-- Continuous-time piecewise-constant interpolation `\tilde{\pi}_t` initialized at `π_init`,
evaluated at `Nat.floor (t / δ)`. -/
def discreteCouplingMeasureFromAt {d : ℕ} (A : TransferAssumptions d)
    (π_init : Measure (Euclid d × Euclid d)) (δ t : ℝ) : Measure (Euclid d × Euclid d) :=
  discreteCouplingSeqFrom A π_init δ (Nat.floor (t / δ))

/-- Unfolding identity for `discreteCouplingMeasureFromAt`. -/
theorem discreteCouplingMeasureFromAt_def {d : ℕ} (A : TransferAssumptions d)
    (π_init : Measure (Euclid d × Euclid d)) (δ t : ℝ) :
    discreteCouplingMeasureFromAt A π_init δ t =
      discreteCouplingSeqFrom A π_init δ (Nat.floor (t / δ)) := by rfl

/-- Continuous-time piecewise-constant interpolation `\tilde{\pi}_t` initialized at
`A.ref.π0Measure`. -/
def discreteCouplingMeasureAt {d : ℕ} (A : TransferAssumptions d) (δ t : ℝ) :
    Measure (Euclid d × Euclid d) :=
  discreteCouplingMeasureFromAt A A.ref.π0Measure δ t

/-- Unfolding identity for `discreteCouplingMeasureAt`. -/
theorem discreteCouplingMeasureAt_def {d : ℕ} (A : TransferAssumptions d) (δ t : ℝ) :
    discreteCouplingMeasureAt A δ t = discreteCouplingMeasureFromAt A A.ref.π0Measure δ t := by
  rfl

/-- Grid identification
`discreteCouplingMeasureFromAt A π_init δ (k * δ) = discreteCouplingSeqFrom A π_init δ k`. -/
theorem discreteCouplingMeasureFromAt_grid {d : ℕ} (A : TransferAssumptions d)
    (π_init : Measure (Euclid d × Euclid d)) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    discreteCouplingMeasureFromAt A π_init δ ((k : ℝ) * δ) =
      discreteCouplingSeqFrom A π_init δ k := by
  rw [discreteCouplingMeasureFromAt_def, mul_div_cancel_right₀ _ hδ.ne', Nat.floor_natCast]

/-- Grid identification `discreteCouplingMeasureAt A δ (k * δ) = discreteCouplingSeq A δ k` for
`0 < δ`. -/
theorem discreteCouplingMeasureAt_grid {d : ℕ} (A : TransferAssumptions d) {δ : ℝ} (hδ : 0 < δ)
    (k : ℕ) : discreteCouplingMeasureAt A δ ((k : ℝ) * δ) = discreteCouplingSeq A δ k :=
  discreteCouplingMeasureFromAt_grid A A.ref.π0Measure hδ k

/-- At `t = 0`, `discreteCouplingMeasureFromAt A π_init δ 0 = π_init`. -/
@[simp] theorem discreteCouplingMeasureFromAt_zero {d : ℕ} (A : TransferAssumptions d)
    (π_init : Measure (Euclid d × Euclid d)) (δ : ℝ) :
    discreteCouplingMeasureFromAt A π_init δ 0 = π_init := by
  simp [discreteCouplingMeasureFromAt_def]

/-- At `t = 0`, `discreteCouplingMeasureAt A δ 0 = A.ref.π0Measure`. -/
@[simp] theorem discreteCouplingMeasureAt_zero {d : ℕ} (A : TransferAssumptions d) (δ : ℝ) :
    discreteCouplingMeasureAt A δ 0 = A.ref.π0Measure := by
  simp [discreteCouplingMeasureAt_def]

/-- Probability-measure preservation along `discreteCouplingSeqFrom`. -/
theorem isProbabilityMeasure_discreteCouplingSeqFrom {d : ℕ} (A : TransferAssumptions d)
    (π_init : Measure (Euclid d × Euclid d)) [IsProbabilityMeasure π_init] (δ : ℝ) (k : ℕ) :
    IsProbabilityMeasure (discreteCouplingSeqFrom A π_init δ k) := by
  induction k with
  | zero => exact ‹IsProbabilityMeasure π_init›
  | succ k ih =>
    rw [discreteCouplingSeqFrom_succ]
    refine isProbabilityMeasure_gibbsTilt _
      (measurable_const.mul (continuous_jointTiltingRate A ((k : ℝ) * δ)).measurable)
      (M := |δ| * relPotTimeLipBound A) fun z ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((tiltingRate_uniform_linfty A ((k : ℝ) * δ)).1 z)
      (abs_nonneg _)

/-- Probability-measure preservation along `discreteCouplingSeq`. -/
theorem isProbabilityMeasure_discreteCouplingSeq {d : ℕ} (A : TransferAssumptions d) (δ : ℝ)
    (k : ℕ) : IsProbabilityMeasure (discreteCouplingSeq A δ k) :=
  isProbabilityMeasure_discreteCouplingSeqFrom A A.ref.π0Measure δ k

/-- Probability-measure preservation for `discreteCouplingMeasureFromAt`. -/
theorem isProbabilityMeasure_discreteCouplingMeasureFromAt {d : ℕ} (A : TransferAssumptions d)
    (π_init : Measure (Euclid d × Euclid d)) [IsProbabilityMeasure π_init] (δ t : ℝ) :
    IsProbabilityMeasure (discreteCouplingMeasureFromAt A π_init δ t) :=
  isProbabilityMeasure_discreteCouplingSeqFrom A π_init δ (Nat.floor (t / δ))

/-- Probability-measure preservation for `discreteCouplingMeasureAt`. -/
theorem isProbabilityMeasure_discreteCouplingMeasureAt {d : ℕ} (A : TransferAssumptions d)
    (δ t : ℝ) : IsProbabilityMeasure (discreteCouplingMeasureAt A δ t) :=
  isProbabilityMeasure_discreteCouplingMeasureFromAt A A.ref.π0Measure δ t

/-- Compact-support preservation along `discreteCouplingSeqFrom`. -/
theorem discreteCouplingSeqFrom_compl_eq_zero {d : ℕ} (A : TransferAssumptions d)
    (π_init : Measure (Euclid d × Euclid d))
    (hπ : π_init (A.Ω.carrier ×ˢ A.Ω.carrier)ᶜ = 0) (δ : ℝ) (k : ℕ) :
    discreteCouplingSeqFrom A π_init δ k (A.Ω.carrier ×ˢ A.Ω.carrier)ᶜ = 0 := by
  induction k with
  | zero => exact hπ
  | succ k ih =>
    rw [discreteCouplingSeqFrom_succ]
    exact gibbsTilt_compl_eq_zero _ _ ih

/-- Compact-support preservation along `discreteCouplingSeq`. -/
theorem discreteCouplingSeq_compl_eq_zero {d : ℕ} (A : TransferAssumptions d) (δ : ℝ) (k : ℕ) :
    discreteCouplingSeq A δ k (A.Ω.carrier ×ˢ A.Ω.carrier)ᶜ = 0 :=
  discreteCouplingSeqFrom_compl_eq_zero A A.ref.π0Measure A.ref.π0Measure_compl_eq_zero δ k

/-- Compact-support preservation for `discreteCouplingMeasureFromAt`. -/
theorem discreteCouplingMeasureFromAt_compl_eq_zero {d : ℕ} (A : TransferAssumptions d)
    (π_init : Measure (Euclid d × Euclid d))
    (hπ : π_init (A.Ω.carrier ×ˢ A.Ω.carrier)ᶜ = 0) (δ t : ℝ) :
    discreteCouplingMeasureFromAt A π_init δ t (A.Ω.carrier ×ˢ A.Ω.carrier)ᶜ = 0 :=
  discreteCouplingSeqFrom_compl_eq_zero A π_init hπ δ (Nat.floor (t / δ))

/-- Compact-support preservation for `discreteCouplingMeasureAt`. -/
theorem discreteCouplingMeasureAt_compl_eq_zero {d : ℕ} (A : TransferAssumptions d)
    (δ t : ℝ) :
    discreteCouplingMeasureAt A δ t (A.Ω.carrier ×ˢ A.Ω.carrier)ᶜ = 0 :=
  discreteCouplingMeasureFromAt_compl_eq_zero A A.ref.π0Measure A.ref.π0Measure_compl_eq_zero δ t

/-! ### 2. Exponent error, continuous-time regularity, and global TV / `W₁` convergence -/

private lemma gibbsTilt_zero_eq {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] : gibbsTilt P (fun _ ↦ 0) = P := by
  simp only [gibbsTilt_def, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
    ENNReal.ofReal_one, inv_one, one_smul]
  change P.withDensity 1 = P
  exact MeasureTheory.withDensity_one

private lemma paperTVDist_gibbsTilt_self_le {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {G : α → ℝ} (hG : Measurable G) {B : ℝ} (hB0 : 0 ≤ B)
    (hGb : ∀ z, |G z| ≤ B) :
    paperTVDist (gibbsTilt P G) P ≤ B * Real.exp (2 * B) := by
  have h := local_truncation_error_tv P hG (measurable_const (a := (0 : ℝ))) hGb
    (fun _ ↦ by simpa using le_rfl) (L_ab := 2 * B) (δ := 1) (mul_nonneg zero_le_two hB0)
    zero_le_one le_rfl (fun z ↦ by simpa using hGb z)
  rw [gibbsTilt_zero_eq P, localErrConst_apply] at h
  linarith

private lemma abs_integral_jointTiltingRate_sub_le {d : ℕ} (A : TransferAssumptions d)
    {L_ab : ℝ} (_ : 0 ≤ L_ab)
    (hLab : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      supNormOn (A.Ω.carrier ×ˢ A.Ω.carrier)
        (fun z ↦ jointTiltingRate A r z - jointTiltingRate A t z) ≤ L_ab * |r - t|)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1) (z : Euclid d × Euclid d) :
    |(∫ r in t₁..t₂, jointTiltingRate A r z) - (t₂ - t₁) * jointTiltingRate A t₁ z| ≤
      (1 / 2 : ℝ) * L_ab * (t₂ - t₁) ^ 2 := by
  have hint1 : IntervalIntegrable (fun r ↦ jointTiltingRate A r z) volume t₁ t₂ :=
    ((continuousOn_jointTiltingRate_time A z).mono
      (Icc_subset_Icc ht₁ ht₂)).intervalIntegrable_of_Icc ht₁₂
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ jointTiltingRate A t₁ z) volume t₁ t₂ :=
    intervalIntegrable_const
  have hsub_eq : (∫ r in t₁..t₂, jointTiltingRate A r z) - (t₂ - t₁) * jointTiltingRate A t₁ z =
      ∫ r in t₁..t₂, (jointTiltingRate A r z - jointTiltingRate A t₁ z) := by
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const, smul_eq_mul]
  have hz_global : ∀ r ∈ Icc t₁ t₂,
      |jointTiltingRate A r z - jointTiltingRate A t₁ z| ≤ L_ab * (r - t₁) := fun r hr ↦ by
    set px := (projCarrier A.Ω z.1 : Euclid d)
    set py := (projCarrier A.Ω z.2 : Euclid d)
    have hp_mem : (px, py) ∈ A.Ω.carrier ×ˢ A.Ω.carrier :=
      ⟨(projCarrier A.Ω z.1).2, (projCarrier A.Ω z.2).2⟩
    have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨ht₁.trans hr.1, hr.2.trans ht₂⟩
    have ht101 : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁, ht₁₂.trans ht₂⟩
    have hcont : ContinuousOn (fun w ↦ jointTiltingRate A r w - jointTiltingRate A t₁ w)
        (A.Ω.carrier ×ˢ A.Ω.carrier) :=
      ((continuous_jointTiltingRate A r).sub (continuous_jointTiltingRate A t₁)).continuousOn
    have hproj_eq : jointTiltingRate A r z - jointTiltingRate A t₁ z =
        jointTiltingRate A r (px, py) - jointTiltingRate A t₁ (px, py) := by
      simp only [jointTiltingRate_apply, px, py, tiltingRateA_projCarrier, tiltingRateB_projCarrier]
    have hnm := norm_le_supNormOn_of_continuousOn (A.Ω.isCompact.prod A.Ω.isCompact) hcont hp_mem
    rw [Real.norm_eq_abs, ← hproj_eq] at hnm
    have hrt := hnm.trans (hLab r hr01 t₁ ht101)
    rwa [abs_of_nonneg (sub_nonneg.mpr hr.1)] at hrt
  have h_abs : |∫ r in t₁..t₂, (jointTiltingRate A r z - jointTiltingRate A t₁ z)| ≤
      ∫ r in t₁..t₂, |jointTiltingRate A r z - jointTiltingRate A t₁ z| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm
        (f := fun r ↦ jointTiltingRate A r z - jointTiltingRate A t₁ z) ht₁₂
  have hint_abs : IntervalIntegrable
      (fun r ↦ |jointTiltingRate A r z - jointTiltingRate A t₁ z|) volume t₁ t₂ :=
    (hint1.sub hint2).abs
  have hint_lin : IntervalIntegrable (fun r ↦ L_ab * (r - t₁)) volume t₁ t₂ :=
    (Continuous.intervalIntegrable (by fun_prop) t₁ t₂)
  have hmono := intervalIntegral.integral_mono_on ht₁₂ hint_abs hint_lin hz_global
  have hftc : ∫ r in t₁..t₂, L_ab * (r - t₁) = (1 / 2 : ℝ) * L_ab * (t₂ - t₁) ^ 2 := by
    have hderiv : ∀ r ∈ uIcc t₁ t₂,
        HasDerivAt (fun s ↦ (1 / 2 : ℝ) * L_ab * (s - t₁) ^ 2) (L_ab * (r - t₁)) r :=
      fun r _ ↦ by
        have h1 := (hasDerivAt_id r).sub (hasDerivAt_const r t₁)
        have h2 := (h1.pow 2).const_mul ((1 / 2 : ℝ) * L_ab)
        refine h2.congr_deriv ?_
        simp only [Pi.sub_apply, id_eq, sub_zero]; ring
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_lin
    simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero] using heq
  rw [hsub_eq]
  exact h_abs.trans (hmono.trans_eq hftc)

private lemma abs_integral_jointTiltingRate_le {d : ℕ} (A : TransferAssumptions d) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1) (z : Euclid d × Euclid d) :
    |∫ r in t₁..t₂, jointTiltingRate A r z| ≤ relPotTimeLipBound A * (t₂ - t₁) := by
  have hint : IntervalIntegrable (fun r ↦ jointTiltingRate A r z) volume t₁ t₂ :=
    ((continuousOn_jointTiltingRate_time A z).mono
      (Icc_subset_Icc ht₁ ht₂)).intervalIntegrable_of_Icc ht₁₂
  have h_abs : |∫ r in t₁..t₂, jointTiltingRate A r z| ≤
      ∫ r in t₁..t₂, |jointTiltingRate A r z| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := fun r ↦ jointTiltingRate A r z) ht₁₂
  have hmono := intervalIntegral.integral_mono_on ht₁₂ hint.abs intervalIntegrable_const
    fun r _ ↦ (tiltingRate_uniform_linfty A r).1 z
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
  exact h_abs.trans hmono

private lemma paperTVDist_exactCouplingMeasure_le {d : ℕ} (A : TransferAssumptions d)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1) :
    paperTVDist (exactCouplingMeasure A t₂) (exactCouplingMeasure A t₁) ≤
      (relPotTimeLipBound A * Real.exp (2 * relPotTimeLipBound A)) * (t₂ - t₁) := by
  have h1_mem : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁, ht₁₂.trans ht₂⟩
  have := isProbabilityMeasure_exactCouplingMeasure A h1_mem
  let G : Euclid d × Euclid d → ℝ := fun z ↦ ∫ r in t₁..t₂, jointTiltingRate A r z
  have hG_eq : G = fun z ↦ (relPotPhi A t₂ z.1 + relPotPsi A t₂ z.2) -
      (relPotPhi A t₁ z.1 + relPotPsi A t₁ z.2) :=
    funext (relPot_sum_eq_intervalIntegral A ht₁ ht₁₂ ht₂)
  have hG_meas : Measurable G := by
    rw [hG_eq]
    exact (((continuous_relPotPhi A t₂).comp continuous_fst).add
      ((continuous_relPotPsi A t₂).comp continuous_snd)).sub
      (((continuous_relPotPhi A t₁).comp continuous_fst).add
      ((continuous_relPotPsi A t₁).comp continuous_snd)) |>.measurable
  have hB0 : 0 ≤ relPotTimeLipBound A * (t₂ - t₁) :=
    mul_nonneg (relPotTimeLipBound_nonneg A) (sub_nonneg.mpr ht₁₂)
  have htv := paperTVDist_gibbsTilt_self_le (exactCouplingMeasure A t₁) hG_meas hB0
    (abs_integral_jointTiltingRate_le A ht₁ ht₁₂ ht₂)
  rw [← exactCouplingMeasure_eq_gibbsTilt A ht₁ ht₁₂ ht₂] at htv
  have hB_le : relPotTimeLipBound A * (t₂ - t₁) ≤ relPotTimeLipBound A :=
    mul_le_of_le_one_right (relPotTimeLipBound_nonneg A) (by linarith)
  have hexp_le : Real.exp (2 * (relPotTimeLipBound A * (t₂ - t₁))) ≤
      Real.exp (2 * relPotTimeLipBound A) :=
    Real.exp_le_exp.mpr (by linarith)
  exact htv.trans ((mul_le_mul_of_nonneg_left hexp_le hB0).trans_eq (by ring))

/-- **Grid-point TV convergence from arbitrary initial coupling** (`thm:global_tv_convergence` /
`rmk:imperfect_init`): under `TransferAssumptions` and `HasLipschitzDivGrad A.vel`, at every grid
time `t_k = k * δ ≤ 1` (`δ ∈ (0, 1]`), the TV error against `discreteCouplingSeqFrom A π_init δ k`
is bounded by `exp C₂ * paperTVDist A.ref.π0Measure π_init + globalTVConst C₁ C₂ * δ`. -/
theorem global_tv_convergence_grid {d : ℕ} (A : TransferAssumptions d)
    (hdiv : HasLipschitzDivGrad A.vel) :
    ∃ C_init C_global : ℝ, 0 ≤ C_init ∧ 0 ≤ C_global ∧
      ∀ (π_init : Measure (Euclid d × Euclid d)) [IsProbabilityMeasure π_init],
      ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ k : ℕ, (k : ℝ) * δ ≤ 1 →
        paperTVDist (exactCouplingMeasure A ((k : ℝ) * δ))
            (discreteCouplingSeqFrom A π_init δ k) ≤
          C_init * paperTVDist A.ref.π0Measure π_init + C_global * δ := by
  obtain ⟨L_ab, hLab0, hLab⟩ := (joint_tilting_rate_regularity A hdiv).1
  set C_ab := relPotTimeLipBound A
  have hCab0 : 0 ≤ C_ab := relPotTimeLipBound_nonneg A
  set C_1 := localErrConst L_ab
  set C_2 := propErrConst C_ab
  have hC10 : 0 ≤ C_1 := localErrConst_nonneg hLab0
  have hC20 : 0 ≤ C_2 := propErrConst_nonneg hCab0
  refine ⟨Real.exp C_2, globalTVConst C_1 C_2, (Real.exp_pos C_2).le,
    globalTVConst_nonneg hC10 hC20, fun π_init hprob δ hδ k hk ↦ ?_⟩
  let ε : ℕ → ℝ := fun j ↦
    if (j : ℝ) * δ ≤ 1 then
      paperTVDist (exactCouplingMeasure A ((j : ℝ) * δ))
        (discreteCouplingSeqFrom A π_init δ j)
    else 0
  have hε0_eq : ε 0 = paperTVDist A.ref.π0Measure π_init := by
    simp [ε]
  have hε0 : 0 ≤ ε 0 := by rw [hε0_eq]; exact paperTVDist_nonneg _ _
  have hstep : ∀ j : ℕ, ε (j + 1) ≤ (1 + C_2 * δ) * ε j + C_1 * δ ^ 2 := fun j ↦ by
    by_cases h1 : ((j + 1 : ℕ) : ℝ) * δ ≤ 1
    · have hj_le : (j : ℝ) * δ ≤ 1 := by
        have hle : (j : ℝ) * δ ≤ ((j + 1 : ℕ) : ℝ) * δ := by
          push_cast; nlinarith [hδ.1]
        exact hle.trans h1
      have hj0 : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg j) hδ.1.le
      have hj1 : (j : ℝ) * δ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; nlinarith [hδ.1]
      have hdiff_t : ((j + 1 : ℕ) : ℝ) * δ - (j : ℝ) * δ = δ := by push_cast; ring
      have := isProbabilityMeasure_exactCouplingMeasure A ⟨hj0, hj_le⟩
      have := isProbabilityMeasure_discreteCouplingSeqFrom A π_init δ j
      let G : Euclid d × Euclid d → ℝ :=
        fun z ↦ ∫ r in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ), jointTiltingRate A r z
      have hG_eq : G = fun z ↦
          (relPotPhi A (((j + 1 : ℕ) : ℝ) * δ) z.1 +
            relPotPsi A (((j + 1 : ℕ) : ℝ) * δ) z.2) -
          (relPotPhi A ((j : ℝ) * δ) z.1 + relPotPsi A ((j : ℝ) * δ) z.2) :=
        funext (relPot_sum_eq_intervalIntegral A hj0 hj1 h1)
      have hG_meas : Measurable G := by
        rw [hG_eq]
        exact (((continuous_relPotPhi A (((j + 1 : ℕ) : ℝ) * δ)).comp continuous_fst).add
          ((continuous_relPotPsi A (((j + 1 : ℕ) : ℝ) * δ)).comp continuous_snd)).sub
          (((continuous_relPotPhi A ((j : ℝ) * δ)).comp continuous_fst).add
          ((continuous_relPotPsi A ((j : ℝ) * δ)).comp continuous_snd)) |>.measurable
      have hGb : ∀ z, |G z| ≤ C_ab * δ := fun z ↦ by
        have hb := abs_integral_jointTiltingRate_le A hj0 hj1 h1 z
        rwa [hdiff_t] at hb
      have hdiff : ∀ z, |G z - δ * jointTiltingRate A ((j : ℝ) * δ) z| ≤
          (1 / 2 : ℝ) * L_ab * δ ^ 2 := fun z ↦ by
        have hd := abs_integral_jointTiltingRate_sub_le A hLab0 hLab hj0 hj1 h1 z
        rwa [hdiff_t] at hd
      have hrec := error_recursion_step (exactCouplingMeasure A ((j : ℝ) * δ))
        (discreteCouplingSeqFrom A π_init δ j) hG_meas
        (continuous_jointTiltingRate A ((j : ℝ) * δ)).measurable hGb hCab0
        (tiltingRate_uniform_linfty A ((j : ℝ) * δ)).1 hLab0 hδ.1.le hδ.2 hdiff
      rw [← exactCouplingMeasure_eq_gibbsTilt A hj0 hj1 h1,
        ← discreteCouplingSeqFrom_succ] at hrec
      simpa only [ε, h1, ↓reduceIte, hj_le] using hrec
    · have hεj_nn : 0 ≤ ε j := by
        dsimp only [ε]; split_ifs
        · exact paperTVDist_nonneg _ _
        · exact le_rfl
      have h1nn : 0 ≤ 1 + C_2 * δ := by nlinarith [hC20, hδ.1]
      have hterm1 : 0 ≤ (1 + C_2 * δ) * ε j := mul_nonneg h1nn hεj_nn
      have hterm2 : 0 ≤ C_1 * δ ^ 2 := mul_nonneg hC10 (sq_nonneg δ)
      simpa only [ε, h1, ↓reduceIte] using add_nonneg hterm1 hterm2
  have hiter := error_recursion_iterate hC10 hC20 hδ.1.le hε0 hstep hk
  have hεk_eq : ε k = paperTVDist (exactCouplingMeasure A ((k : ℝ) * δ))
      (discreteCouplingSeqFrom A π_init δ k) := by
    dsimp only [ε]; exact ite_eq_left_iff.mpr fun h ↦ absurd hk h
  rw [hεk_eq, hε0_eq] at hiter
  exact hiter

/-- **Global TV and `W₁` convergence with imperfect initialization** (`rmk:imperfect_init` /
`thm:global_tv_convergence`): for all `π_init` supported on `A.Ω.carrier ×ˢ A.Ω.carrier`,
`δ ∈ (0, 1]`, and `t ∈ [0, 1]`, both `paperTVDist` and `(wassersteinEDist 1 · ·).toReal`
between `exactCouplingMeasure A t` and `discreteCouplingMeasureFromAt A π_init δ t` satisfy
the bound `C_init * paperTVDist A.ref.π0Measure π_init + C_global * δ` (scaled by `A.Ω.diam`
for `W₁`). -/
theorem imperfect_init_tv_and_w1_convergence {d : ℕ} (A : TransferAssumptions d)
    (hdiv : HasLipschitzDivGrad A.vel) :
    ∃ C_init C_global : ℝ, 0 ≤ C_init ∧ 0 ≤ C_global ∧
      ∀ (π_init : Measure (Euclid d × Euclid d)) [IsProbabilityMeasure π_init],
        π_init (A.Ω.carrier ×ˢ A.Ω.carrier)ᶜ = 0 →
      ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        paperTVDist (exactCouplingMeasure A t) (discreteCouplingMeasureFromAt A π_init δ t) ≤
          C_init * paperTVDist A.ref.π0Measure π_init + C_global * δ ∧
        (TauCeti.wassersteinEDist 1 (exactCouplingMeasure A t)
            (discreteCouplingMeasureFromAt A π_init δ t)).toReal ≤
          A.Ω.diam * (C_init * paperTVDist A.ref.π0Measure π_init + C_global * δ) := by
  obtain ⟨C_init, C_grid, hCi0, hCg0, hgrid⟩ := global_tv_convergence_grid A hdiv
  set C_step := relPotTimeLipBound A * Real.exp (2 * relPotTimeLipBound A)
  have hCs0 : 0 ≤ C_step := mul_nonneg (relPotTimeLipBound_nonneg A) (Real.exp_pos _).le
  refine ⟨C_init, C_grid + C_step, hCi0, add_nonneg hCg0 hCs0,
    fun π_init hprob hπ_supp δ hδ t ht ↦ ?_⟩
  set k := Nat.floor (t / δ)
  have hk_le_div : (k : ℝ) ≤ t / δ := Nat.floor_le (div_nonneg ht.1 hδ.1.le)
  have hlt_succ : t / δ < (k : ℝ) + 1 := Nat.lt_floor_add_one (t / δ)
  have htk_le : (k : ℝ) * δ ≤ t := (le_div_iff₀ hδ.1).mp hk_le_div
  have ht_lt : t < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ.1).mp hlt_succ
  have hk0 : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ.1.le
  have hk1 : (k : ℝ) * δ ≤ 1 := htk_le.trans ht.2
  have := isProbabilityMeasure_exactCouplingMeasure A ht
  have := isProbabilityMeasure_exactCouplingMeasure A ⟨hk0, hk1⟩
  have := isProbabilityMeasure_discreteCouplingMeasureFromAt A π_init δ t
  have htv_step : paperTVDist (exactCouplingMeasure A t)
      (exactCouplingMeasure A ((k : ℝ) * δ)) ≤ C_step * δ :=
    (paperTVDist_exactCouplingMeasure_le A hk0 htk_le ht.2).trans
      (mul_le_mul_of_nonneg_left (by linarith) hCs0)
  have htv_grid := hgrid π_init δ hδ k hk1
  have htv : paperTVDist (exactCouplingMeasure A t)
      (discreteCouplingMeasureFromAt A π_init δ t) ≤
      C_init * paperTVDist A.ref.π0Measure π_init + (C_grid + C_step) * δ := by
    have htri := paperTVDist_triangle (exactCouplingMeasure A t)
      (exactCouplingMeasure A ((k : ℝ) * δ)) (discreteCouplingSeqFrom A π_init δ k)
    change paperTVDist (exactCouplingMeasure A t)
      (discreteCouplingMeasureFromAt A π_init δ t) ≤ _
    rw [discreteCouplingMeasureFromAt_def]
    linarith
  refine ⟨htv, ?_⟩
  have hw := wassersteinEDist_one_toReal_le_diam_mul_paperTVDist_of_support
    (A.Ω.isCompact.prod A.Ω.isCompact) (exactCouplingMeasure A t)
    (discreteCouplingMeasureFromAt A π_init δ t) (exactCouplingMeasure_compl_eq_zero A t)
    (discreteCouplingMeasureFromAt_compl_eq_zero A π_init hπ_supp δ t)
  rw [diam_prod_self A.Ω.isCompact.isBounded] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left htv Metric.diam_nonneg)

/-- **Global TV and `W₁` convergence** (`thm:global_tv_convergence`): under `TransferAssumptions`
and `HasLipschitzDivGrad A.vel`, there exists `C_global ≥ 0` (independent of `δ` and `t`) such that
for all `δ ∈ (0, 1]` and `t ∈ [0, 1]`,
`paperTVDist (exactCouplingMeasure A t) (discreteCouplingMeasureAt A δ t) ≤ C_global * δ` and
`(TauCeti.wassersteinEDist 1 ...).toReal ≤ (C_global * A.Ω.diam) * δ`. -/
theorem global_tv_and_w1_convergence {d : ℕ} (A : TransferAssumptions d)
    (hdiv : HasLipschitzDivGrad A.vel) :
    ∃ C_global : ℝ, 0 ≤ C_global ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        paperTVDist (exactCouplingMeasure A t) (discreteCouplingMeasureAt A δ t) ≤
          C_global * δ ∧
        (TauCeti.wassersteinEDist 1 (exactCouplingMeasure A t)
            (discreteCouplingMeasureAt A δ t)).toReal ≤
          A.Ω.diam * paperTVDist (exactCouplingMeasure A t) (discreteCouplingMeasureAt A δ t) ∧
        (TauCeti.wassersteinEDist 1 (exactCouplingMeasure A t)
            (discreteCouplingMeasureAt A δ t)).toReal ≤
          (C_global * A.Ω.diam) * δ := by
  obtain ⟨_, C_global, _, hCg0, himp⟩ := imperfect_init_tv_and_w1_convergence A hdiv
  refine ⟨C_global, hCg0, fun δ hδ t ht ↦ ?_⟩
  have h0 := himp A.ref.π0Measure A.ref.π0Measure_compl_eq_zero δ hδ t ht
  rw [paperTVDist_self, mul_zero, zero_add] at h0
  have := isProbabilityMeasure_exactCouplingMeasure A ht
  have := isProbabilityMeasure_discreteCouplingMeasureAt A δ t
  have hw := wassersteinEDist_one_toReal_le_diam_mul_paperTVDist_of_support
    (A.Ω.isCompact.prod A.Ω.isCompact) (exactCouplingMeasure A t)
    (discreteCouplingMeasureAt A δ t) (exactCouplingMeasure_compl_eq_zero A t)
    (discreteCouplingMeasureAt_compl_eq_zero A δ t)
  rw [diam_prod_self A.Ω.isCompact.isBounded] at hw
  exact ⟨h0.1, hw, h0.2.trans_eq (by ring)⟩

/-! ### 3. Ideal and practical regression fields, pointwise convergence, and unit-ball wrapper -/

/-- Ideal continuous-time CFM regression target `\beta_s^t := \beta_s[\pi_t]`. -/
def idealRegressionField {d : ℕ} (A : TransferAssumptions d) (σ s t : ℝ) :
    Euclid d → Euclid d :=
  unweightedBridgeField (exactCouplingMeasure A t) (bridgeCondVel s)
    (gaussianBridgeDensity d σ s)

/-- Unfolding identity for `idealRegressionField`. -/
theorem idealRegressionField_def {d : ℕ} (A : TransferAssumptions d) (σ s t : ℝ) :
    idealRegressionField A σ s t =
      unweightedBridgeField (exactCouplingMeasure A t) (bridgeCondVel s)
        (gaussianBridgeDensity d σ s) := by rfl

/-- Practical discrete-time CFM regression target `\tilde{\beta}_s^t := \beta_s[\tilde{\pi}_t]`.
-/
def practicalRegressionField {d : ℕ} (A : TransferAssumptions d) (δ σ s t : ℝ) :
    Euclid d → Euclid d :=
  unweightedBridgeField (discreteCouplingMeasureAt A δ t) (bridgeCondVel s)
    (gaussianBridgeDensity d σ s)

/-- Unfolding identity for `practicalRegressionField`. -/
theorem practicalRegressionField_def {d : ℕ} (A : TransferAssumptions d) (δ σ s t : ℝ) :
    practicalRegressionField A δ σ s t =
      unweightedBridgeField (discreteCouplingMeasureAt A δ t) (bridgeCondVel s)
        (gaussianBridgeDensity d σ s) := by rfl

/-- **Gibbs-tilt Weighted CFM equivalence**: for bounded measurable `G`, evaluating
`weightedBridgeField P (exp ∘ G)` equals evaluating `unweightedBridgeField (gibbsTilt P G)`. -/
theorem weightedBridgeField_gibbsTilt_eq {d : ℕ} (P : Measure (Euclid d × Euclid d))
    [IsProbabilityMeasure P] {G : Euclid d × Euclid d → ℝ} (hG : Measurable G) {M : ℝ}
    (hbG : ∀ z, |G z| ≤ M) (v_s : Euclid d → Euclid d × Euclid d → Euclid d)
    (p_s : Euclid d → Euclid d × Euclid d → ℝ) (z : Euclid d) :
    weightedBridgeField P (fun xy ↦ Real.exp (G xy)) v_s p_s z =
      unweightedBridgeField (gibbsTilt P G) v_s p_s z := by
  set Z := ∫ w, Real.exp (G w) ∂P
  have hZpos : 0 < Z := (Real.exp_pos (-M)).trans_le (exp_neg_le_integral_exp_le P hG hbG).1
  rw [gibbsTilt_eq_withDensity P hG hbG,
    ← weightedBridgeField_eq_unweightedBridgeField_withDensity P
      (fun xy ↦ Z⁻¹ * Real.exp (G xy)) v_s p_s z (measurable_const.mul hG.exp)
      (fun _ ↦ by positivity),
    weightedBridgeField_const_mul P Z⁻¹ (inv_ne_zero hZpos.ne')]

/-- **Pointwise and `L^∞(Ω)` convergence of the CFM regression field** (`thm:main_convergence`):
for any fixed `s ∈ (0, 1)` and `σ > 0`, there exists `C_β ≥ 0` (depending only on `A, hdiv, σ, s`)
such that for all `δ ∈ (0, 1]` and `t ∈ [0, 1]`,
`‖idealRegressionField A σ s t z - practicalRegressionField A δ σ s t z‖ ≤ C_β * δ` for all
`z ∈ A.Ω.carrier`, and `supNormOn A.Ω.carrier (...) ≤ C_β * δ`. -/
theorem main_pointwise_convergence {d : ℕ} (A : TransferAssumptions d)
    (hdiv : HasLipschitzDivGrad A.vel) {σ s : ℝ} (hσ : 0 < σ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C_β : ℝ, 0 ≤ C_β ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∀ z ∈ A.Ω.carrier,
          ‖idealRegressionField A σ s t z - practicalRegressionField A δ σ s t z‖ ≤
            C_β * δ) ∧
        supNormOn A.Ω.carrier
          (fun z ↦ idealRegressionField A σ s t z - practicalRegressionField A δ σ s t z) ≤
          C_β * δ := by
  obtain ⟨C_global, hCg0, hglob⟩ := global_tv_and_w1_convergence A hdiv
  set C_op := 4 * bridgeVelSupBound A.Ω s * gaussianBridgeSup d σ s / gaussianBridgeMin A.Ω σ s
  have hCv : 0 ≤ bridgeVelSupBound A.Ω s := bridgeVelSupBound_nonneg A.Ω (Ioo_subset_Icc_self hs)
  have hp_sup : 0 < gaussianBridgeSup d σ s := gaussianBridgeSup_pos (d := d) hσ hs
  have hp_min : 0 < gaussianBridgeMin A.Ω σ s := gaussianBridgeMin_pos A.Ω hσ hs
  have hCop0 : 0 ≤ C_op := by dsimp only [C_op]; positivity
  refine ⟨C_op * C_global, mul_nonneg hCop0 hCg0, fun δ hδ t ht ↦ ?_⟩
  have hpt : ∀ z ∈ A.Ω.carrier,
      ‖idealRegressionField A σ s t z - practicalRegressionField A δ σ s t z‖ ≤
        (C_op * C_global) * δ := fun z hz ↦ by
    have := isProbabilityMeasure_exactCouplingMeasure A ht
    have := isProbabilityMeasure_discreteCouplingMeasureAt A δ t
    have hpert := weightedBridgeField_perturbation_le A.Ω (exactCouplingMeasure A t)
      (discreteCouplingMeasureAt A δ t) (exactCouplingMeasure_compl_eq_zero A t)
      (discreteCouplingMeasureAt_compl_eq_zero A δ t) (measurable_const (a := (0 : ℝ)))
      (measurable_const (a := (0 : ℝ))) (M := 0) (η_w := 0) (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) hσ hs hz
    simp only [Real.exp_zero, mul_zero, zero_add, mul_one] at hpert
    change ‖idealRegressionField A σ s t z - practicalRegressionField A δ σ s t z‖ ≤ _ at hpert
    have htv := (hglob δ hδ t ht).1
    exact hpert.trans ((mul_le_mul_of_nonneg_left htv hCop0).trans_eq (by ring))
  exact ⟨hpt, supNormOn_le_of_forall_le (mul_nonneg (mul_nonneg hCop0 hCg0) hδ.1.le) hpt⟩

/-- **Appendix G one-step Weighted CFM convergence** (`app:error_analysis` /
`thm:main_convergence`): at any grid step `t_k = k * δ` with `(k + 1) * δ ≤ 1` (`δ ∈ (0, 1]`),
the exact update `idealRegressionField A σ s ((k + 1) * δ)` and practical weighted update
`practicalRegressionField A δ σ s ((k + 1) * δ)` admit the weighted-CFM representations with
exponents `G = ∫_{kδ}^{(k+1)δ} F_r dr` and `Gbar = δ F_{kδ}` and satisfy both `K₁ δ² + K₂ ε_k`
and `‖·‖ ≤ C_β * δ` on `A.Ω.carrier`. -/
theorem main_step_weighted_convergence {d : ℕ} (A : TransferAssumptions d)
    (hdiv : HasLipschitzDivGrad A.vel) {σ s : ℝ} (hσ : 0 < σ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ K₁ K₂ C_β : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ C_β ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * δ ≤ 1 →
        let t_k := (k : ℝ) * δ
        let t_next := ((k + 1 : ℕ) : ℝ) * δ
        let G : Euclid d × Euclid d → ℝ := fun xy ↦ ∫ r in t_k..t_next, jointTiltingRate A r xy
        let Gbar : Euclid d × Euclid d → ℝ := fun xy ↦ δ * jointTiltingRate A t_k xy
        ∀ z ∈ A.Ω.carrier,
          weightedBridgeField (exactCouplingMeasure A t_k) (fun xy ↦ Real.exp (G xy))
              (bridgeCondVel s) (gaussianBridgeDensity d σ s) z =
            idealRegressionField A σ s t_next z ∧
          weightedBridgeField (discreteCouplingSeq A δ k) (fun xy ↦ Real.exp (Gbar xy))
              (bridgeCondVel s) (gaussianBridgeDensity d σ s) z =
            practicalRegressionField A δ σ s t_next z ∧
          ‖idealRegressionField A σ s t_next z - practicalRegressionField A δ σ s t_next z‖ ≤
            K₁ * δ ^ 2 +
              K₂ * paperTVDist (exactCouplingMeasure A t_k) (discreteCouplingSeq A δ k) ∧
          ‖idealRegressionField A σ s t_next z - practicalRegressionField A δ σ s t_next z‖ ≤
            C_β * δ := by
  obtain ⟨L_ab, hLab0, hLab⟩ := (joint_tilting_rate_regularity A hdiv).1
  obtain ⟨C_global, hCg0, hglob⟩ := global_tv_and_w1_convergence A hdiv
  set M := relPotTimeLipBound A
  have hM0 : 0 ≤ M := relPotTimeLipBound_nonneg A
  set base := bridgeVelSupBound A.Ω s * gaussianBridgeSup d σ s * Real.exp (2 * M) /
    gaussianBridgeMin A.Ω σ s
  have hCv : 0 ≤ bridgeVelSupBound A.Ω s := bridgeVelSupBound_nonneg A.Ω (Ioo_subset_Icc_self hs)
  have hp_sup : 0 < gaussianBridgeSup d σ s := gaussianBridgeSup_pos (d := d) hσ hs
  have hp_min : 0 < gaussianBridgeMin A.Ω σ s := gaussianBridgeMin_pos A.Ω hσ hs
  have hbase0 : 0 ≤ base := by dsimp only [base]; positivity
  set K₁ := base * L_ab
  set K₂ := 4 * base
  set C_β := K₁ + K₂ * C_global
  refine ⟨K₁, K₂, C_β, mul_nonneg hbase0 hLab0, by positivity, by positivity, ?_⟩
  intro δ hδ k hnext t_k t_next G Gbar z hz
  have htk0 : 0 ≤ t_k := mul_nonneg (Nat.cast_nonneg k) hδ.1.le
  have htk_next : t_k ≤ t_next := by dsimp only [t_k, t_next]; push_cast; nlinarith [hδ.1]
  have htk1 : t_k ≤ 1 := htk_next.trans hnext
  have hdiff_t : t_next - t_k = δ := by dsimp only [t_k, t_next]; push_cast; ring
  have := isProbabilityMeasure_exactCouplingMeasure A ⟨htk0, htk1⟩
  have := isProbabilityMeasure_discreteCouplingSeq A δ k
  have hG_eq : G = fun w ↦ (relPotPhi A t_next w.1 + relPotPsi A t_next w.2) -
      (relPotPhi A t_k w.1 + relPotPsi A t_k w.2) :=
    funext (relPot_sum_eq_intervalIntegral A htk0 htk_next hnext)
  have hG_meas : Measurable G := by
    rw [hG_eq]
    exact (((continuous_relPotPhi A t_next).comp continuous_fst).add
      ((continuous_relPotPsi A t_next).comp continuous_snd)).sub
      (((continuous_relPotPhi A t_k).comp continuous_fst).add
      ((continuous_relPotPsi A t_k).comp continuous_snd)) |>.measurable
  have hGbar_meas : Measurable Gbar :=
    measurable_const.mul (continuous_jointTiltingRate A t_k).measurable
  have hGb : ∀ xy, |G xy| ≤ M := fun xy ↦ by
    have hb := abs_integral_jointTiltingRate_le A htk0 htk_next hnext xy
    rw [hdiff_t] at hb
    exact hb.trans (mul_le_of_le_one_right hM0 hδ.2)
  have hGbarb : ∀ xy, |Gbar xy| ≤ M := fun xy ↦ by
    dsimp only [Gbar]; rw [abs_mul, abs_of_nonneg hδ.1.le]
    exact (mul_le_mul_of_nonneg_left ((tiltingRate_uniform_linfty A t_k).1 xy) hδ.1.le).trans
      (mul_le_of_le_one_left hM0 hδ.2)
  have hdiff : ∀ xy ∈ A.Ω.carrier ×ˢ A.Ω.carrier, |G xy - Gbar xy| ≤ (1 / 2 : ℝ) * L_ab * δ ^ 2 :=
    fun xy _ ↦ by
      have hd := abs_integral_jointTiltingRate_sub_le A hLab0 hLab htk0 htk_next hnext xy
      rwa [hdiff_t] at hd
  have hid_eq : weightedBridgeField (exactCouplingMeasure A t_k) (fun xy ↦ Real.exp (G xy))
      (bridgeCondVel s) (gaussianBridgeDensity d σ s) z = idealRegressionField A σ s t_next z := by
    rw [weightedBridgeField_gibbsTilt_eq (exactCouplingMeasure A t_k) hG_meas hGb,
      ← exactCouplingMeasure_eq_gibbsTilt A htk0 htk_next hnext, idealRegressionField_def]
  have hpr_eq : weightedBridgeField (discreteCouplingSeq A δ k) (fun xy ↦ Real.exp (Gbar xy))
      (bridgeCondVel s) (gaussianBridgeDensity d σ s) z =
      practicalRegressionField A δ σ s t_next z := by
    rw [weightedBridgeField_gibbsTilt_eq (discreteCouplingSeq A δ k) hGbar_meas hGbarb,
      ← discreteCouplingSeq_succ, ← discreteCouplingMeasureAt_grid A hδ.1 (k + 1),
      practicalRegressionField_def]
  have hpert := weightedBridgeField_perturbation_le A.Ω (exactCouplingMeasure A t_k)
    (discreteCouplingSeq A δ k) (exactCouplingMeasure_compl_eq_zero A t_k)
    (discreteCouplingSeq_compl_eq_zero A δ k) hG_meas hGbar_meas (M := M)
    (η_w := (1 / 2 : ℝ) * L_ab * δ ^ 2) (fun xy _ ↦ hGb xy) (fun xy _ ↦ hGbarb xy)
    hdiff hσ hs hz
  rw [hid_eq, hpr_eq] at hpert
  have hpert_eq : ‖idealRegressionField A σ s t_next z -
      practicalRegressionField A δ σ s t_next z‖ ≤
      K₁ * δ ^ 2 + K₂ * paperTVDist (exactCouplingMeasure A t_k) (discreteCouplingSeq A δ k) := by
    refine hpert.trans_eq ?_
    dsimp only [K₁, K₂, base]; ring
  have htv_k : paperTVDist (exactCouplingMeasure A t_k) (discreteCouplingSeq A δ k) ≤
      C_global * δ := by
    rw [← discreteCouplingMeasureAt_grid A hδ.1 k]
    exact (hglob δ hδ t_k ⟨htk0, htk1⟩).1
  have hδ_sq : δ ^ 2 ≤ δ := by nlinarith [hδ.1, hδ.2]
  have htot :
      K₁ * δ ^ 2 + K₂ * paperTVDist (exactCouplingMeasure A t_k) (discreteCouplingSeq A δ k) ≤
      C_β * δ := by
    calc K₁ * δ ^ 2 + K₂ * paperTVDist (exactCouplingMeasure A t_k) (discreteCouplingSeq A δ k)
        ≤ K₁ * δ + K₂ * (C_global * δ) := by gcongr
      _ = C_β * δ := by dsimp only [C_β]; ring
  exact ⟨hid_eq, hpr_eq, hpert_eq, hpert_eq.trans htot⟩

/-- **End-to-end non-vacuity and convergence bundle on `unitBallTransferAssumptions d hd`**: for
every `0 < d`, `unitBallTransferAssumptions d hd` jointly satisfies non-degeneracy (`diam = 2`,
non-product `π'`, non-stationary `u`), `HasLipschitzDivGrad`, global TV and `W₁` convergence,
pointwise regression convergence for `s ∈ (0, 1)`, and boundary singularity divergence as `s → 0⁺`
and `s → 1⁻`. -/
theorem unitBall_end_to_end_guarantees {d : ℕ} (hd : 0 < d) {σ : ℝ} (hσ : 0 < σ) :
    let A := unitBallTransferAssumptions d hd
    (A.Ω.diam = 2 ∧
      (∃ x ∈ A.Ω.carrier, ∃ y ∈ A.Ω.carrier,
        A.ref.π0Density (x, y) ≠ A.ref.μ0Density x * A.ref.ν0Density y) ∧
      A.vel.u 0 0 = 0 ∧ A.vel.u (1 / 2) 0 ≠ 0) ∧
    (∃ C_global : ℝ, 0 ≤ C_global ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        paperTVDist (exactCouplingMeasure A t) (discreteCouplingMeasureAt A δ t) ≤
          C_global * δ ∧
        (TauCeti.wassersteinEDist 1 (exactCouplingMeasure A t)
            (discreteCouplingMeasureAt A δ t)).toReal ≤
          (C_global * 2) * δ) ∧
    (∀ s ∈ Set.Ioo (0 : ℝ) 1, ∃ C_β : ℝ, 0 ≤ C_β ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        supNormOn A.Ω.carrier
          (fun z ↦ idealRegressionField A σ s t z - practicalRegressionField A δ σ s t z) ≤
          C_β * δ) ∧
    (Tendsto (bridgeVelSupBound A.Ω) (𝓝[>] 0) atTop ∧
      Tendsto (bridgeVelSupBound A.Ω) (𝓝[<] 1) atTop) := by
  intro A
  have hnondeg := unitBallTransferAssumptions_nondegenerate hd
  have hdiv : HasLipschitzDivGrad A.vel := unitBallVelocityFields_hasLipschitzDivGrad hd
  obtain ⟨C_global, hCg0, hglob⟩ := global_tv_and_w1_convergence A hdiv
  have hdiam0 : A.Ω.diam = 2 := hnondeg.1
  refine ⟨hnondeg, ⟨C_global, hCg0, fun δ hδ t ht ↦ ?_⟩, fun s hs ↦ ?_,
    (boundary_singularity_divergence A.Ω (by linarith [hdiam0]) 0 0 0).2.2⟩
  · have h := hglob δ hδ t ht
    rw [hdiam0] at h
    exact ⟨h.1, h.2.2⟩
  · obtain ⟨C_β, hCβ0, hmain⟩ := main_pointwise_convergence A hdiv hσ hs
    exact ⟨C_β, hCβ0, fun δ hδ t ht ↦ (hmain δ hδ t ht).2⟩

end Papers.arxiv_2605_11944
