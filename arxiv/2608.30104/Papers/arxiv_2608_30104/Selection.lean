module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Zayyani, Felipe A. P. de Figueiredo,
   "Fluid Antenna Multiple Access for Noise Modulation", arXiv:2608.30104 (v1),
   https://arxiv.org/abs/2608.30104v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2608_30104.Detector
public import Papers.arxiv_2608_30104.Model

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Basic

/-!
# Exact BEP-Optimal Port Selection for Two-Level NoiseMod-FAMA

This module formalizes Section V of Zayyani and de Figueiredo
(`arXiv:2608.30104v1`): the exact derivative $\frac{dp_e}{d\rho} = -\frac{z f_N(z)}{2\rho} < 0$,
strict antitonicity of the conditional BEP in the variance ratio $\rho = V_1 / V_0$,
Theorem 1 establishing that
$k^\star = \arg\max_k H_k / (\sigma_w^2 + J_k)$ minimizes exact conditional BEP,
Corollary 1 (the interference-limited SIR limit and weak-interference counterexample), and
Corollary 2 (the intrinsic finite-sample floor $p_{e,\infty} = p_e(N_s, 1, \alpha) > 0$).

## Main declarations

* `unitGammaPDF`, `unitGammaPDF_low_eq_mul_high`, `hasDerivAt_bepOfRatio`,
  `strictAntiOn_bepOfRatio`: exact derivative and strict decrease of
  $p_e(N_s, \rho)$ for $\rho > 1$.
* `portVarianceRatio`, `noiseAwareMetric`, `exactCondBEP_le_iff_noiseAwareMetric_ge`,
  `exactCondBEP_lt_iff_noiseAwareMetric_gt`, `isMinOn_exactCondBEP_iff_isMaxOn_noiseAwareMetric`:
  Theorem 1.
* `sirMetric`, `tendsto_noiseAwareMetric_zero_noise`, `sir_suboptimal_weak_interference`:
  Corollary 1 (interference-limited convergence to SIR selection and failure under weak
  interference).
* `intrinsicBEPFloor`, `intrinsicBEPFloor_pos`, `intrinsicBEPFloor_lt_exactCondBEP`,
  `tendsto_bepOfRatio_atTop_intrinsicBEPFloor`: Corollary 2.

## Source correspondence

* `fama_noisemod_fama_journal.tex`:
  - `\label{eq:derivative}`: `unitGammaPDF`, `hasDerivAt_bepOfRatio`, `strictAntiOn_bepOfRatio`.
  - Theorem 1:
    `exactCondBEP_le_iff_noiseAwareMetric_ge`, `isMinOn_exactCondBEP_iff_isMaxOn_noiseAwareMetric`.
  - Corollary 1: `tendsto_noiseAwareMetric_zero_noise`, `sir_suboptimal_weak_interference`.
  - Corollary 2: `intrinsicBEPFloor`, `intrinsicBEPFloor_pos`,
    `intrinsicBEPFloor_lt_exactCondBEP`, `tendsto_bepOfRatio_atTop_intrinsicBEPFloor`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2608_30104

/-! ### Exact derivative and strict antitonicity of conditional BEP in ρ -/

/-- Unit-scale Gamma density `f_N(x) = x ^ (N_s - 1) * exp (-x) / Γ(N_s)` on `(0, ∞)`. -/
def unitGammaPDF (Ns : ℕ) (x : ℝ) : ℝ :=
  x ^ ((Ns : ℝ) - 1) * Real.exp (-x) / Real.Gamma (Ns : ℝ)

/-- Unfolding lemma for `unitGammaPDF`. -/
theorem unitGammaPDF_def (Ns : ℕ) (x : ℝ) :
    unitGammaPDF Ns x = x ^ ((Ns : ℝ) - 1) * Real.exp (-x) / Real.Gamma (Ns : ℝ) := by
  rfl

theorem unitGammaPDF_pos {Ns : ℕ} (hNs : 1 ≤ Ns) {x : ℝ} (hx : 0 < x) :
    0 < unitGammaPDF Ns x := by
  rw [unitGammaPDF_def]
  have hNs_pos : (0 : ℝ) < (Ns : ℝ) := Nat.cast_pos.2 hNs
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _))
    (Real.Gamma_pos_of_pos hNs_pos)

theorem bepThresholdArgLow_pos {Ns : ℕ} (hNs : 1 ≤ Ns) {ρ : ℝ} (hρ : 1 < ρ) :
    0 < bepThresholdArgLow Ns ρ := by
  rw [bepThresholdArgLow_def]
  have hNs_pos : (0 : ℝ) < (Ns : ℝ) := Nat.cast_pos.2 hNs
  exact div_pos (mul_pos hNs_pos (Real.log_pos hρ)) (sub_pos.2 hρ)

theorem bepThresholdArgHigh_pos {Ns : ℕ} (hNs : 1 ≤ Ns) {ρ : ℝ} (hρ : 1 < ρ) :
    0 < bepThresholdArgHigh Ns ρ := by
  rw [bepThresholdArgHigh_def]
  exact mul_pos (zero_lt_one.trans hρ) (bepThresholdArgLow_pos hNs hρ)

/-- Density ratio identity `f_N(a(ρ)) = ρ * f_N(z(ρ))` at the ML threshold arguments. -/
theorem unitGammaPDF_low_eq_mul_high {Ns : ℕ} (hNs : 1 ≤ Ns) {ρ : ℝ} (hρ : 1 < ρ) :
    unitGammaPDF Ns (bepThresholdArgLow Ns ρ) =
      ρ * unitGammaPDF Ns (bepThresholdArgHigh Ns ρ) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have ha_pos : 0 < bepThresholdArgLow Ns ρ := bepThresholdArgLow_pos hNs hρ
  have hz_pos : 0 < bepThresholdArgHigh Ns ρ := bepThresholdArgHigh_pos hNs hρ
  have hsub : ρ - 1 ≠ 0 := (sub_pos.2 hρ).ne'
  rw [unitGammaPDF_def, unitGammaPDF_def, bepThresholdArgHigh_def]
  have hdiff : -(bepThresholdArgLow Ns ρ) =
      (Ns : ℝ) * Real.log ρ + -(ρ * bepThresholdArgLow Ns ρ) := by
    rw [bepThresholdArgLow_def]
    field_simp [hsub]
    ring
  have hexp : Real.exp (-(bepThresholdArgLow Ns ρ)) =
      ρ ^ (Ns : ℝ) * Real.exp (-(ρ * bepThresholdArgLow Ns ρ)) := by
    rw [hdiff, Real.exp_add, mul_comm (Ns : ℝ), Real.exp_mul, Real.exp_log hρ_pos]
  have hrpow : (ρ * bepThresholdArgLow Ns ρ) ^ ((Ns : ℝ) - 1) =
      ρ ^ ((Ns : ℝ) - 1) * bepThresholdArgLow Ns ρ ^ ((Ns : ℝ) - 1) :=
    Real.mul_rpow hρ_pos.le ha_pos.le
  have hρ_pow : ρ ^ (Ns : ℝ) = ρ * ρ ^ ((Ns : ℝ) - 1) := by
    have : (Ns : ℝ) = 1 + ((Ns : ℝ) - 1) := by ring
    conv_lhs => rw [this, Real.rpow_add hρ_pos, Real.rpow_one]
  rw [hexp, hrpow, hρ_pow]
  have hρ_ne : ρ ^ ((Ns : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hρ_pos _).ne'
  field_simp [hρ_ne]

/-- Exact derivative `\frac{dp_e}{d\rho} = -\frac{z(\rho) f_N(z(\rho))}{2\rho}` for `N_s ≥ 1`
and `ρ > 1`. -/
theorem hasDerivAt_bepOfRatio {Ns : ℕ} (hNs : 1 ≤ Ns) {ρ : ℝ} (hρ : 1 < ρ) :
    HasDerivAt (bepOfRatio Ns)
      (-(bepThresholdArgHigh Ns ρ * unitGammaPDF Ns (bepThresholdArgHigh Ns ρ) / (2 * ρ))) ρ := by
  have hNs_pos : (0 : ℝ) < (Ns : ℝ) := Nat.cast_pos.2 hNs
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hsub : ρ - 1 ≠ 0 := (sub_pos.2 hρ).ne'
  have ha_pos : 0 < bepThresholdArgLow Ns ρ := bepThresholdArgLow_pos hNs hρ
  have hz_pos : 0 < bepThresholdArgHigh Ns ρ := bepThresholdArgHigh_pos hNs hρ
  let da : ℝ :=
    ((Ns : ℝ) * ρ⁻¹ * (ρ - 1) - (Ns : ℝ) * Real.log ρ * 1) / (ρ - 1) ^ 2
  have ha_deriv : HasDerivAt (bepThresholdArgLow Ns) da ρ := by
    have hnum : HasDerivAt (fun r : ℝ ↦ (Ns : ℝ) * Real.log r) ((Ns : ℝ) * ρ⁻¹) ρ :=
      (Real.hasDerivAt_log hρ_pos.ne').const_mul (Ns : ℝ)
    have hden : HasDerivAt (fun r : ℝ ↦ r - 1) 1 ρ := (hasDerivAt_id ρ).sub_const 1
    convert hnum.div hden hsub using 1
    ext r
    simp only [Pi.div_apply, bepThresholdArgLow_def]
  have hz_deriv : HasDerivAt (bepThresholdArgHigh Ns) (bepThresholdArgLow Ns ρ + ρ * da) ρ := by
    convert (hasDerivAt_id ρ).mul ha_deriv using 1
    · ext r
      simp only [Pi.mul_apply, id_eq, bepThresholdArgHigh_def]
    · simp
  have hQ_deriv :
      HasDerivAt (fun r : ℝ ↦ Real.regularizedUpperGamma (Ns : ℝ) (bepThresholdArgHigh Ns r))
        (-(unitGammaPDF Ns (bepThresholdArgHigh Ns ρ)) * (bepThresholdArgLow Ns ρ + ρ * da)) ρ := by
    have h1 := (Real.hasDerivAt_regularizedUpperGamma hNs_pos hz_pos).comp ρ hz_deriv
    simpa [Function.comp_def, unitGammaPDF_def] using h1
  have hP_deriv :
      HasDerivAt (fun r : ℝ ↦ TauCeti.regularizedGamma (Ns : ℝ) (bepThresholdArgLow Ns r))
        (unitGammaPDF Ns (bepThresholdArgLow Ns ρ) * da) ρ := by
    have h1 := (TauCeti.hasDerivAt_regularizedGamma hNs_pos ha_pos).comp ρ ha_deriv
    simpa [Function.comp_def, unitGammaPDF_def] using h1
  have hsum_deriv := (hQ_deriv.add hP_deriv).const_mul (1 / 2 : ℝ)
  convert hsum_deriv using 1
  · ext r
    simp only [Pi.add_apply, bepOfRatio_def]
  · rw [unitGammaPDF_low_eq_mul_high hNs hρ, bepThresholdArgHigh_def]
    field_simp [hρ_pos.ne']
    ring

/-- The conditional BEP `bepOfRatio Ns ρ` is strictly decreasing for `ρ > 1`. -/
theorem strictAntiOn_bepOfRatio {Ns : ℕ} (hNs : 1 ≤ Ns) :
    StrictAntiOn (bepOfRatio Ns) (Set.Ioi (1 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (1 : ℝ)) ?_ ?_
  · intro ρ hρ
    exact (hasDerivAt_bepOfRatio hNs hρ).continuousAt.continuousWithinAt
  · intro ρ hρ
    rw [interior_Ioi] at hρ
    rw [(hasDerivAt_bepOfRatio hNs hρ).deriv]
    have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
    have hz_pos : 0 < bepThresholdArgHigh Ns ρ := bepThresholdArgHigh_pos hNs hρ
    have hf_pos : 0 < unitGammaPDF Ns (bepThresholdArgHigh Ns ρ) := unitGammaPDF_pos hNs hz_pos
    exact neg_lt_zero.2 (div_pos (mul_pos hz_pos hf_pos) (by linarith))

/-! ### Theorem 1: Exact NoiseMod-FAMA port selection rule -/

/-- Effective variance ratio `ρ(Z) = (1 + P_{D,1} * Z) / (1 + P_{D,0} * Z)` as a function of
the noise-aware channel-to-interference-plus-noise metric `Z = H / (σ_w^2 + J)`. -/
def portVarianceRatio (PD0 PD1 Z : ℝ) : ℝ :=
  (1 + PD1 * Z) / (1 + PD0 * Z)

/-- Unfolding lemma for `portVarianceRatio`. -/
theorem portVarianceRatio_def (PD0 PD1 Z : ℝ) :
    portVarianceRatio PD0 PD1 Z = (1 + PD1 * Z) / (1 + PD0 * Z) := by
  rfl

/-- Exact noise-aware port selection metric `Z_k = H_k / (σ_w^2 + J_k)`. -/
def noiseAwareMetric (σwSq J H : ℝ) : ℝ :=
  H / (σwSq + J)

/-- Unfolding lemma for `noiseAwareMetric`. -/
theorem noiseAwareMetric_def (σwSq J H : ℝ) :
    noiseAwareMetric σwSq J H = H / (σwSq + J) := by
  rfl

theorem noiseAwareMetric_nonneg {σwSq J H : ℝ} (hσ : 0 < σwSq) (hJ : 0 ≤ J) (hH : 0 ≤ H) :
    0 ≤ noiseAwareMetric σwSq J H :=
  div_nonneg hH (by linarith)

theorem noiseAwareMetric_pos {σwSq J H : ℝ} (hσ : 0 < σwSq) (hJ : 0 ≤ J) (hH : 0 < H) :
    0 < noiseAwareMetric σwSq J H :=
  div_pos hH (by linarith)

/-- Identity `V_{1,k} / V_{0,k} = (1 + P_{D,1} * Z_k) / (1 + P_{D,0} * Z_k)`. -/
theorem receivedVariance_ratio_eq_portVarianceRatio {σwSq J H PD0 PD1 : ℝ}
    (hσ : 0 < σwSq) (hJ : 0 ≤ J) :
    receivedVariance σwSq J H PD1 / receivedVariance σwSq J H PD0 =
      portVarianceRatio PD0 PD1 (noiseAwareMetric σwSq J H) := by
  have hC : σwSq + J ≠ 0 := by linarith
  rw [receivedVariance_def, receivedVariance_def, totalNoiseInterference_def,
    portVarianceRatio_def, noiseAwareMetric_def]
  field_simp [hC]

theorem one_lt_portVarianceRatio {PD0 PD1 Z : ℝ} (hPD0 : 0 ≤ PD0) (hPD : PD0 < PD1) (hZ : 0 < Z) :
    1 < portVarianceRatio PD0 PD1 Z := by
  rw [portVarianceRatio_def, one_lt_div (by nlinarith)]
  nlinarith

theorem strictMonoOn_portVarianceRatio {PD0 PD1 : ℝ} (hPD0 : 0 ≤ PD0) (hPD : PD0 < PD1) :
    StrictMonoOn (portVarianceRatio PD0 PD1) (Set.Ici (0 : ℝ)) := by
  intro Z₁ hZ₁ Z₂ hZ₂ hlt
  have hden1 : 0 < 1 + PD0 * Z₁ := by nlinarith [show (0 : ℝ) ≤ Z₁ from hZ₁]
  have hden2 : 0 < 1 + PD0 * Z₂ := by nlinarith [show (0 : ℝ) ≤ Z₂ from hZ₂]
  rw [portVarianceRatio_def, portVarianceRatio_def, div_lt_div_iff₀ hden1 hden2]
  nlinarith

/-- Pairwise equivalence for Theorem 1: for `0 < P_{D,0} < P_{D,1}` and
strictly positive desired-link gains `H_k, H_l > 0`, port `k` achieves strictly lower exact
conditional BEP than port `l` if and only if `Z_l < Z_k`. -/
theorem exactCondBEP_lt_iff_noiseAwareMetric_gt {Ns : ℕ} (hNs : 1 ≤ Ns)
    {σwSq PD0 PD1 Jk Hk Jl Hl : ℝ} (hσ : 0 < σwSq) (hPD0 : 0 < PD0) (hPD : PD0 < PD1)
    (hJk : 0 ≤ Jk) (hHk : 0 < Hk) (hJl : 0 ≤ Jl) (hHl : 0 < Hl) :
    exactCondBEP Ns (receivedVariance σwSq Jk Hk PD0) (receivedVariance σwSq Jk Hk PD1) <
      exactCondBEP Ns (receivedVariance σwSq Jl Hl PD0) (receivedVariance σwSq Jl Hl PD1) ↔
    noiseAwareMetric σwSq Jl Hl < noiseAwareMetric σwSq Jk Hk := by
  have hVk0 : 0 < receivedVariance σwSq Jk Hk PD0 :=
    receivedVariance_pos hσ hJk hHk.le hPD0.le
  have hVk01 : receivedVariance σwSq Jk Hk PD0 < receivedVariance σwSq Jk Hk PD1 :=
    receivedVariance_zero_lt_one hHk hPD
  have hVl0 : 0 < receivedVariance σwSq Jl Hl PD0 :=
    receivedVariance_pos hσ hJl hHl.le hPD0.le
  have hVl01 : receivedVariance σwSq Jl Hl PD0 < receivedVariance σwSq Jl Hl PD1 :=
    receivedVariance_zero_lt_one hHl hPD
  rw [exactCondBEP_eq_bepOfRatio Ns hVk0 hVk01, exactCondBEP_eq_bepOfRatio Ns hVl0 hVl01,
    receivedVariance_ratio_eq_portVarianceRatio hσ hJk,
    receivedVariance_ratio_eq_portVarianceRatio hσ hJl]
  have hZk_pos : 0 < noiseAwareMetric σwSq Jk Hk := noiseAwareMetric_pos hσ hJk hHk
  have hZl_pos : 0 < noiseAwareMetric σwSq Jl Hl := noiseAwareMetric_pos hσ hJl hHl
  have hρk_gt : 1 < portVarianceRatio PD0 PD1 (noiseAwareMetric σwSq Jk Hk) :=
    one_lt_portVarianceRatio hPD0.le hPD hZk_pos
  have hρl_gt : 1 < portVarianceRatio PD0 PD1 (noiseAwareMetric σwSq Jl Hl) :=
    one_lt_portVarianceRatio hPD0.le hPD hZl_pos
  rw [(strictAntiOn_bepOfRatio hNs).lt_iff_gt hρk_gt hρl_gt,
    (strictMonoOn_portVarianceRatio hPD0.le hPD).lt_iff_lt hZl_pos.le hZk_pos.le]

/-- Pairwise non-strict equivalence for Theorem 1. -/
theorem exactCondBEP_le_iff_noiseAwareMetric_ge {Ns : ℕ} (hNs : 1 ≤ Ns)
    {σwSq PD0 PD1 Jk Hk Jl Hl : ℝ} (hσ : 0 < σwSq) (hPD0 : 0 < PD0) (hPD : PD0 < PD1)
    (hJk : 0 ≤ Jk) (hHk : 0 < Hk) (hJl : 0 ≤ Jl) (hHl : 0 < Hl) :
    exactCondBEP Ns (receivedVariance σwSq Jk Hk PD0) (receivedVariance σwSq Jk Hk PD1) ≤
      exactCondBEP Ns (receivedVariance σwSq Jl Hl PD0) (receivedVariance σwSq Jl Hl PD1) ↔
    noiseAwareMetric σwSq Jl Hl ≤ noiseAwareMetric σwSq Jk Hk := by
  rw [← not_lt, exactCondBEP_lt_iff_noiseAwareMetric_gt hNs hσ hPD0 hPD hJl hHl hJk hHk, not_lt]

/-- **Theorem 1**:
Among any set `S` of simultaneously available ports with `H_k > 0` and `J_k ≥ 0`, a port
`kStar ∈ S` minimizes the exact finite-`N_s` conditional BEP if and only if it maximizes the
instantaneous bit-state-aware metric `Z_k = H_k / (σ_w^2 + J_k)`. -/
theorem isMinOn_exactCondBEP_iff_isMaxOn_noiseAwareMetric {ι : Type*} {Ns : ℕ} (hNs : 1 ≤ Ns)
    {σwSq PD0 PD1 : ℝ} {J H : ι → ℝ} {S : Set ι} {kStar : ι}
    (hσ : 0 < σwSq) (hPD0 : 0 < PD0) (hPD : PD0 < PD1)
    (hJ : ∀ k ∈ S, 0 ≤ J k) (hH : ∀ k ∈ S, 0 < H k) (hkStar : kStar ∈ S) :
    IsMinOn
        (fun k ↦ exactCondBEP Ns (receivedVariance σwSq (J k) (H k) PD0)
          (receivedVariance σwSq (J k) (H k) PD1))
        S kStar ↔
      IsMaxOn (fun k ↦ noiseAwareMetric σwSq (J k) (H k)) S kStar := by
  constructor
  · intro hmin k hk
    exact (exactCondBEP_le_iff_noiseAwareMetric_ge hNs hσ hPD0 hPD
      (hJ kStar hkStar) (hH kStar hkStar) (hJ k hk) (hH k hk)).1 (hmin hk)
  · intro hmax k hk
    exact (exactCondBEP_le_iff_noiseAwareMetric_ge hNs hσ hPD0 hPD
      (hJ kStar hkStar) (hH kStar hkStar) (hJ k hk) (hH k hk)).2 (hmax hk)

/-- **Theorem 1 for two-level NoiseMod**:
specializing `P_{D,0} = noiseModLowLevel PbarD α` and `P_{D,1} = noiseModHighLevel PbarD α` with
`PbarD > 0` and `α > 1`, a candidate port `kStar ∈ S` minimizes the
exact finite-`N_s` conditional BEP if and only if it maximizes `Z_k = H_k / (σ_w^2 + J_k)`. -/
theorem isMinOn_exactCondBEP_noiseMod_iff_isMaxOn_noiseAwareMetric {ι : Type*} {Ns : ℕ}
    (hNs : 1 ≤ Ns) {σwSq PbarD α : ℝ} {J H : ι → ℝ} {S : Set ι} {kStar : ι}
    (hσ : 0 < σwSq) (hPbarD : 0 < PbarD) (hα : 1 < α)
    (hJ : ∀ k ∈ S, 0 ≤ J k) (hH : ∀ k ∈ S, 0 < H k) (hkStar : kStar ∈ S) :
    IsMinOn
        (fun k ↦ exactCondBEP Ns
          (receivedVariance σwSq (J k) (H k) (noiseModLowLevel PbarD α))
          (receivedVariance σwSq (J k) (H k) (noiseModHighLevel PbarD α)))
        S kStar ↔
      IsMaxOn (fun k ↦ noiseAwareMetric σwSq (J k) (H k)) S kStar :=
  isMinOn_exactCondBEP_iff_isMaxOn_noiseAwareMetric hNs hσ
    (noiseModLowLevel_pos hPbarD hα) (noiseModLowLevel_lt_highLevel hPbarD hα)
    hJ hH hkStar

/-! ### Corollary 1: Interference-limited SIR limit and weak-interference failure -/

/-- Classical signal-to-interference ratio (SIR) port metric `H_k / J_k`. -/
def sirMetric (J H : ℝ) : ℝ :=
  H / J

/-- Unfolding lemma for `sirMetric`. -/
theorem sirMetric_def (J H : ℝ) : sirMetric J H = H / J := by
  rfl

/-- **Corollary 1 (Interference-limited limit)**: for fixed positive interference `J > 0`, as
thermal noise `σ_w^2 → 0⁺` (equivalently `J ≫ σ_w^2`), `noiseAwareMetric σwSq J H` converges to
the classical SIR metric `H / J`. -/
theorem tendsto_noiseAwareMetric_zero_noise {J H : ℝ} (hJ : 0 < J) :
    Tendsto (fun σwSq : ℝ ↦ noiseAwareMetric σwSq J H) (𝓝[>] (0 : ℝ)) (𝓝 (sirMetric J H)) := by
  rw [sirMetric_def]
  have hcont : ContinuousAt (fun σwSq : ℝ ↦ H / (σwSq + J)) 0 :=
    continuousAt_const.div (continuousAt_id.add continuousAt_const) (by linarith)
  have hlim : Tendsto (fun σwSq : ℝ ↦ H / (σwSq + J)) (𝓝 (0 : ℝ)) (𝓝 (H / (0 + J))) :=
    hcont.tendsto
  rw [zero_add] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

/-- **Corollary 1 (Weak-interference failure of SIR selection)**: when thermal noise is
non-negligible compared to interference, selecting `arg max_k H_k / J_k` can fail to minimize
exact conditional BEP. Concretely, on two ports with `(H_0, J_0) = (10, 1)`,
`(H_1, J_1) = (2, 1/10)`, `σ_w^2 = 1`, `P_{D,0} = 1`, `P_{D,1} = 10`, and `N_s = 1`, SIR
prefers port `1` (`20 > 10`) while exact conditional BEP strictly prefers port `0`. -/
theorem sir_suboptimal_weak_interference :
    let σwSq : ℝ := 1
    let PD0 : ℝ := 1
    let PD1 : ℝ := 10
    let H : Fin 2 → ℝ := ![10, 2]
    let J : Fin 2 → ℝ := ![1, 1 / 10]
    sirMetric (J 0) (H 0) < sirMetric (J 1) (H 1) ∧
      exactCondBEP 1 (receivedVariance σwSq (J 0) (H 0) PD0)
          (receivedVariance σwSq (J 0) (H 0) PD1) <
        exactCondBEP 1 (receivedVariance σwSq (J 1) (H 1) PD0)
          (receivedVariance σwSq (J 1) (H 1) PD1) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simp [sirMetric_def]
  · rw [exactCondBEP_lt_iff_noiseAwareMetric_gt (le_refl 1) zero_lt_one zero_lt_one (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    simp [noiseAwareMetric_def]
    norm_num

/-! ### Corollary 2: Intrinsic finite-sample detector floor -/

/-- Intrinsic finite-sample BEP floor `p_{e,∞}(N_s, α) = p_e(N_s, 1, α)` for `N_s ≥ 1` and
variance ratio `α = P_{D,1} / P_{D,0} > 1`. -/
def intrinsicBEPFloor (Ns : ℕ) (α : ℝ) : ℝ :=
  exactCondBEP Ns 1 α

/-- Unfolding lemma for `intrinsicBEPFloor`. -/
theorem intrinsicBEPFloor_def (Ns : ℕ) (α : ℝ) :
    intrinsicBEPFloor Ns α = exactCondBEP Ns 1 α := by
  rfl

theorem intrinsicBEPFloor_eq_bepOfRatio (Ns : ℕ) {α : ℝ} (hα : 1 < α) :
    intrinsicBEPFloor Ns α = bepOfRatio Ns α := by
  rw [intrinsicBEPFloor_def, exactCondBEP_eq_bepOfRatio Ns zero_lt_one hα, div_one]

/-- **Corollary 2 (Positivity of intrinsic floor)**: for any finite sample count `N_s ≥ 1` and
finite variance ratio `α > 1`, `p_{e,∞}(N_s, α) > 0`. -/
theorem intrinsicBEPFloor_pos {Ns : ℕ} (hNs : 1 ≤ Ns) {α : ℝ} (hα : 1 < α) :
    0 < intrinsicBEPFloor Ns α :=
  exactCondBEP_pos hNs zero_lt_one hα

/-- **Corollary 2 (Strict lower bound on achievable BEP)**: for any finite desired-link gain
`H > 0`, interference `J ≥ 0`, and thermal noise `σ_w^2 > 0`, the realized conditional BEP is
strictly greater than the intrinsic floor `p_{e,∞}(N_s, P_{D,1} / P_{D,0})`. -/
theorem intrinsicBEPFloor_lt_exactCondBEP {Ns : ℕ} (hNs : 1 ≤ Ns)
    {σwSq J H PD0 PD1 : ℝ} (hσ : 0 < σwSq) (hJ : 0 ≤ J) (hH : 0 < H)
    (hPD0 : 0 < PD0) (hPD : PD0 < PD1) :
    intrinsicBEPFloor Ns (PD1 / PD0) <
      exactCondBEP Ns (receivedVariance σwSq J H PD0) (receivedVariance σwSq J H PD1) := by
  have hα : 1 < PD1 / PD0 := (one_lt_div hPD0).2 hPD
  have hV0 : 0 < receivedVariance σwSq J H PD0 := receivedVariance_pos hσ hJ hH.le hPD0.le
  have hV01 : receivedVariance σwSq J H PD0 < receivedVariance σwSq J H PD1 :=
    receivedVariance_zero_lt_one hH hPD
  have hZ : 0 < noiseAwareMetric σwSq J H := noiseAwareMetric_pos hσ hJ hH
  rw [intrinsicBEPFloor_eq_bepOfRatio Ns hα, exactCondBEP_eq_bepOfRatio Ns hV0 hV01,
    receivedVariance_ratio_eq_portVarianceRatio hσ hJ]
  have hρ_gt : 1 < portVarianceRatio PD0 PD1 (noiseAwareMetric σwSq J H) :=
    one_lt_portVarianceRatio hPD0.le hPD hZ
  have hρ_lt_α : portVarianceRatio PD0 PD1 (noiseAwareMetric σwSq J H) < PD1 / PD0 := by
    rw [portVarianceRatio_def, div_lt_div_iff₀ (by nlinarith) hPD0]
    nlinarith
  exact strictAntiOn_bepOfRatio hNs hρ_gt hα hρ_lt_α

/-- **Corollary 2 (Port diversity cannot remove the intrinsic floor)**: across any nonempty finite
set `S` of ports with finite gains `H k > 0` and nonnegative interference `J k ≥ 0`, even the
minimum conditional BEP across all ports in `S` remains strictly above
`p_{e,∞}(N_s, P_{D,1} / P_{D,0})`. -/
theorem intrinsicBEPFloor_lt_finset_inf_exactCondBEP {ι : Type*} {Ns : ℕ} (hNs : 1 ≤ Ns)
    {σwSq PD0 PD1 : ℝ} {J H : ι → ℝ} {S : Finset ι} (hS : S.Nonempty)
    (hσ : 0 < σwSq) (hPD0 : 0 < PD0) (hPD : PD0 < PD1)
    (hJ : ∀ k ∈ S, 0 ≤ J k) (hH : ∀ k ∈ S, 0 < H k) :
    intrinsicBEPFloor Ns (PD1 / PD0) <
      S.inf' hS (fun k ↦ exactCondBEP Ns (receivedVariance σwSq (J k) (H k) PD0)
        (receivedVariance σwSq (J k) (H k) PD1)) := by
  rw [Finset.lt_inf'_iff]
  intro k hk
  exact intrinsicBEPFloor_lt_exactCondBEP hNs hσ (hJ k hk) (hH k hk) hPD0 hPD

/-- **Corollary 2 (High-SNR convergence to intrinsic floor)**: as `Z = H / (σ_w^2 + J) → ∞`,
`ρ(Z) → α = P_{D,1} / P_{D,0}` and `p_e(N_s, ρ(Z)) → p_{e,∞}(N_s, α)`. -/
theorem tendsto_bepOfRatio_atTop_intrinsicBEPFloor {Ns : ℕ} (hNs : 1 ≤ Ns)
    {PD0 PD1 : ℝ} (hPD0 : 0 < PD0) (hPD : PD0 < PD1) :
    Tendsto (fun Z : ℝ ↦ bepOfRatio Ns (portVarianceRatio PD0 PD1 Z)) atTop
      (𝓝 (intrinsicBEPFloor Ns (PD1 / PD0))) := by
  have hα : 1 < PD1 / PD0 := (one_lt_div hPD0).2 hPD
  rw [intrinsicBEPFloor_eq_bepOfRatio Ns hα]
  have hρ_tendsto : Tendsto (portVarianceRatio PD0 PD1) atTop (𝓝 (PD1 / PD0)) := by
    have hev : (fun Z : ℝ ↦ (Z⁻¹ + PD1) / (Z⁻¹ + PD0)) =ᶠ[atTop] portVarianceRatio PD0 PD1 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Z hZ
      rw [portVarianceRatio_def]
      field_simp [hZ.ne']
    refine Tendsto.congr' hev ?_
    have hnum : Tendsto (fun Z : ℝ ↦ Z⁻¹ + PD1) atTop (𝓝 (0 + PD1)) :=
      tendsto_inv_atTop_zero.add tendsto_const_nhds
    have hden : Tendsto (fun Z : ℝ ↦ Z⁻¹ + PD0) atTop (𝓝 (0 + PD0)) :=
      tendsto_inv_atTop_zero.add tendsto_const_nhds
    have hdiv : Tendsto (fun Z : ℝ ↦ (Z⁻¹ + PD1) / (Z⁻¹ + PD0)) atTop (𝓝 ((0 + PD1) / (0 + PD0))) :=
      hnum.div hden (by linarith : 0 + PD0 ≠ 0)
    simpa [zero_add] using hdiv
  have hcont : ContinuousAt (bepOfRatio Ns) (PD1 / PD0) :=
    (hasDerivAt_bepOfRatio hNs hα).continuousAt
  exact hcont.tendsto.comp hρ_tendsto

end Papers.arxiv_2608_30104

end
