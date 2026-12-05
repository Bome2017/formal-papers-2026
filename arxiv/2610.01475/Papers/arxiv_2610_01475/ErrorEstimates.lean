module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Birken and Niklas Kotarsky, "Dirichlet--Neumann waveform relaxation for heterogeneous heat
equations: fully discrete l^2 analysis", arXiv:2610.01475v1, https://arxiv.org/abs/2610.01475v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_01475/README.md. -/

public import Papers.arxiv_2610_01475.Asymptotics
public import Papers.arxiv_2610_01475.EnergyStability
public import Papers.arxiv_2610_01475.WeightedDTFT

import Mathlib.Topology.Compactness.Compact

/-!
# Fully Discrete Finite-Horizon $\ell^2$ Error Estimates for DNWR

This module transforms the causal fully discrete Dirichlet--Neumann waveform relaxation (DNWR)
error equations via the exponentially weighted discrete-time Fourier transform, solves the
resulting coupled spatial difference system in terms of $\hat{\rho}_{FD}^{IE}(r\Delta t + i\omega)$,
and proves the finite-horizon $\ell^2$ error estimate (Theorem 1), the $T$-independent $r = 0$
bound (Corollary 1), the large-$T$ / small-$T$ weight behavior (Remark 1), the small-CFL Nyquist
lower bound (Remark 3), and joint intended-domain non-vacuity.

## Main declarations

* `Papers.arxiv_2610_01475.hatH`, `Papers.arxiv_2610_01475.hatU1`,
  `Papers.arxiv_2610_01475.hatU2`
* `Papers.arxiv_2610_01475.hatU1_zero`, `Papers.arxiv_2610_01475.hatU1_interface`,
  `Papers.arxiv_2610_01475.hatU1_stencil`, `Papers.arxiv_2610_01475.hatU2_zero`,
  `Papers.arxiv_2610_01475.hatU2_stencil`, `Papers.arxiv_2610_01475.hatU2_flux`,
  `Papers.arxiv_2610_01475.hatH_succ_rec`
* `Papers.arxiv_2610_01475.hatH_succ_eq_dnwrFDConvFactor_mul`,
  `Papers.arxiv_2610_01475.hatH_eq_pow_mul`
* `Papers.arxiv_2610_01475.supConvFactorPow`, `Papers.arxiv_2610_01475.supFreqConvFactor`,
  `Papers.arxiv_2610_01475.norm_dnwrFDErrorIter_le_of_pos`,
  `Papers.arxiv_2610_01475.norm_dnwrFDErrorIter_le_sInf`,
  `Papers.arxiv_2610_01475.norm_dnwrFDErrorIter_le_r_zero`
* `Papers.arxiv_2610_01475.exp_mul_supFreqConvFactor_gt_zero_of_large_T`,
  `Papers.arxiv_2610_01475.eventually_sInf_exp_mul_supConvFactorPow_gt_sub`,
  `Papers.arxiv_2610_01475.joint_intended_domain_nonvacuity`

## Source correspondence

* `fullyDiscreteEstimates.tex`:
  * Transformed fully discrete DNWR system `\eqref{eq:FourierFullyDisc}` (lines 30--40):
    `hatU1_zero`, `hatU1_interface`, `hatU1_stencil`, `hatU2_zero`, `hatU2_stencil`, `hatU2_flux`,
    `hatH_succ_rec`.
  * Modal recurrence $\hat{h}^{k+1} = (\hat{\rho}_{FD}^{IE})^k \hat{h}^0$ (lines 57--79):
    `hatH_succ_eq_dnwrFDConvFactor_mul`, `hatH_eq_pow_mul`.
  * Theorem 1 (`\label{thm:superLinearEstFD}`, `\eqref{eq:fullyDiscEst}`, lines 81--99):
    `norm_dnwrFDErrorIter_le_of_pos`, `norm_dnwrFDErrorIter_le_sInf`.
  * Corollary 1 (`\label{cor:independentTEst}`, `\eqref{eq:independentTEst}`, lines 102--106):
    `norm_dnwrFDErrorIter_le_r_zero`.
  * Remark 1 (`\label{rem:Tintuition}`, `\eqref{def:supWfunc}`, lines 108--112):
    `supFreqConvFactor`, `exp_mul_supFreqConvFactor_gt_zero_of_large_T`.
* `analysisOfFullyDiscEst.tex`:
  * Remark 3 (`\label{rem:large}`, `\eqref{eq:approx}`, lines 71--80):
    `eventually_sInf_exp_mul_supConvFactorPow_gt_sub`.
-/

@[expose] public section

open Complex Filter
open scoped Topology

namespace Papers.arxiv_2610_01475

/-! ### 1. Exponentially Weighted DTFT of the Causal Error Iterates -/

section TransformedSystem

/-- Exponentially weighted DTFT $\hat{h}^k(r\Delta t + i\omega)$ of the causal interface error
sequence `dnwrFDErrorSeq`. -/
noncomputable def hatH (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (r ω : ℝ) : ℂ :=
  expWeightedDTFTReal Δt r (dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k) ω

/-- Definitional unfolding of `hatH`. -/
theorem hatH_def (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (r ω : ℝ) :
    hatH α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r ω =
      expWeightedDTFTReal Δt r (dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k) ω :=
  rfl

/-- Exponentially weighted DTFT $\hat{u}_{1, i}^k(r\Delta t + i\omega)$ of the causal Domain 1
error sequence `dnwrSub1Seq`. -/
noncomputable def hatU1 (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (i : Fin (n₁ + 2)) (r ω : ℝ) : ℂ :=
  expWeightedDTFTReal Δt r
    (fun n ↦ dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n i) ω

/-- Definitional unfolding of `hatU1`. -/
theorem hatU1_def (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (i : Fin (n₁ + 2)) (r ω : ℝ) :
    hatU1 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k i r ω =
      expWeightedDTFTReal Δt r
        (fun n ↦ dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n i) ω :=
  rfl

/-- Exponentially weighted DTFT $\hat{u}_{2, i}^k(r\Delta t + i\omega)$ of the causal Domain 2
error sequence `dnwrSub2Seq`. -/
noncomputable def hatU2 (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (i : Fin (n₂ + 2)) (r ω : ℝ) : ℂ :=
  expWeightedDTFTReal Δt r
    (fun n ↦ dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n i) ω

/-- Definitional unfolding of `hatU2`. -/
theorem hatU2_def (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (i : Fin (n₂ + 2)) (r ω : ℝ) :
    hatU2 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k i r ω =
      expWeightedDTFTReal Δt r
        (fun n ↦ dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n i) ω :=
  rfl

private lemma summable_abs_dnwrFDErrorSeq {α₁ α₂ lam₁ lam₂ a b Δt r : ℝ} {n₁ n₂ : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hr : 0 < r) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (θ : ℝ) (N : ℕ) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    Summable fun n : ℤ ↦
      |dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n| *
        Real.exp (-(n : ℝ) * (r * Δt)) := by
  have hl2 : Summable fun n : ℤ ↦
      ‖(dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n : ℂ)‖ ^ 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      summable_sq_dnwrFDErrorSeq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hn₁ hn₂ θ N h₀ k
  have hneg : ∀ n : ℤ, n < 0 →
      (dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n : ℂ) = 0 := fun n hn ↦ by
    rw [dnwrFDErrorSeq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k hn.le, Complex.ofReal_zero]
  have hs := summable_norm_mul_exp_of_causal_l2 hΔt hr hneg hl2
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hs

private lemma summable_abs_dnwrSub1Seq {α₁ α₂ lam₁ lam₂ a b Δt r : ℝ} {n₁ n₂ : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hr : 0 < r) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (θ : ℝ) (N : ℕ) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (i : Fin (n₁ + 2)) :
    Summable fun n : ℤ ↦
      |dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n i| * Real.exp (-(n : ℝ) * (r * Δt)) := by
  have hl2 : Summable fun n : ℤ ↦
      ‖(dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n i : ℂ)‖ ^ 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      summable_sq_dnwrSub1Seq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hn₁ hn₂ θ N h₀ k i
  have hneg : ∀ n : ℤ, n < 0 →
      (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n i : ℂ) = 0 := fun n hn ↦ by
    rw [dnwrSub1Seq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k hn.le, Pi.zero_apply,
      Complex.ofReal_zero]
  have hs := summable_norm_mul_exp_of_causal_l2 hΔt hr hneg hl2
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hs

private lemma summable_abs_dnwrSub2Seq {α₁ α₂ lam₁ lam₂ a b Δt r : ℝ} {n₁ n₂ : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hr : 0 < r) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (θ : ℝ) (N : ℕ) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (i : Fin (n₂ + 2)) :
    Summable fun n : ℤ ↦
      |dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n i| * Real.exp (-(n : ℝ) * (r * Δt)) := by
  have hl2 : Summable fun n : ℤ ↦
      ‖(dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n i : ℂ)‖ ^ 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      summable_sq_dnwrSub2Seq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hn₁ hn₂ θ N h₀ k i
  have hneg : ∀ n : ℤ, n < 0 →
      (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n i : ℂ) = 0 := fun n hn ↦ by
    rw [dnwrSub2Seq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k hn.le, Pi.zero_apply,
      Complex.ofReal_zero]
  have hs := summable_norm_mul_exp_of_causal_l2 hΔt hr hneg hl2
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hs

/-- Left outer Dirichlet boundary condition $\hat{u}_{1, 0}^k = 0$ in transformed space. -/
@[simp]
theorem hatU1_zero (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (r ω : ℝ) :
    hatU1 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k 0 r ω = 0 := by
  rw [hatU1_def]
  have h0 : (fun n : ℤ ↦ dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n 0) = 0 := by
    ext n; exact dnwrSub1Seq_zero_left α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n
  rw [h0, expWeightedDTFTReal_zero]

/-- Interface Dirichlet condition $\hat{u}_{1, n_1}^k = \hat{h}^k$ in transformed space. -/
theorem hatU1_interface {α₁ lam₁ a Δt : ℝ} {n₁ : ℕ}
    (hα₁ : 0 < α₁) (hlam₁ : 0 < lam₁) (ha : 0 < a) (hΔt : 0 < Δt) (hn₁ : 0 < n₁)
    (α₂ lam₂ b θ : ℝ) (n₂ N : ℕ) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (r ω : ℝ) :
    hatU1 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨n₁, by omega⟩ r ω =
      hatH α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r ω := by
  rw [hatU1_def, hatH_def]
  congr 1
  ext n
  exact dnwrSub1Seq_interface hα₁ hlam₁ ha hΔt hn₁ α₂ lam₂ b θ n₂ N h₀ k n

/-- Transformed Domain 1 spatial finite-difference equation for `1 ≤ i ≤ n₁`. -/
theorem hatU1_stencil {α₁ α₂ lam₁ lam₂ a b Δt r : ℝ} {n₁ n₂ : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hr : 0 < r) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (θ : ℝ) (N : ℕ) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (ω : ℝ)
    (i : ℕ) (hi : 1 ≤ i ∧ i ≤ n₁) :
    let z : ℂ := ((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)
    let σ₁ : ℂ := 2 * spatialFreqParam α₁ lam₁ (a / (n₁ : ℝ)) Δt z
    σ₁ * hatU1 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨i, by omega⟩ r ω -
      (hatU1 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨i + 1, by omega⟩ r ω -
        2 * hatU1 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨i, by omega⟩ r ω +
        hatU1 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨i - 1, by omega⟩ r ω) = 0 := by
  have hs0 := summable_abs_dnwrSub1Seq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k
    ⟨i - 1, by omega⟩
  have hs1 := summable_abs_dnwrSub1Seq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k
    ⟨i, by omega⟩
  have hs2 := summable_abs_dnwrSub1Seq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k
    ⟨i + 1, by omega⟩
  have hs1C : Summable fun n : ℤ ↦
      ‖(dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ : ℂ)‖ *
        Real.exp (-(n : ℝ) * (r * Δt)) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hs1
  have hDiff := expWeightedDTFTReal_backwardDiff hs1C ω
  have hTime :
      expWeightedDTFTReal Δt r
        (fun n ↦ α₁ * (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
          dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) / Δt) ω =
      (α₁ : ℂ) * (((1 - Complex.exp (-(((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)))) / (Δt : ℂ)) *
        hatU1 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨i, by omega⟩ r ω) := by
    have hMul := expWeightedDTFTReal_const_mul Δt r α₁
      (fun n ↦ (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
        dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) / Δt) ω
    have hFun : (fun n : ℤ ↦ α₁ *
        (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
          dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) / Δt) =
        fun n : ℤ ↦ α₁ * ((dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
          dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) / Δt) := by
      ext n; ring
    rw [hFun, hMul, hDiff, hatU1_def]
  have hTwo : Summable fun n : ℤ ↦
      |2 * dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩| *
        Real.exp (-(n : ℝ) * (r * Δt)) := by
    have hEq : (fun n : ℤ ↦
        |2 * dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩| *
          Real.exp (-(n : ℝ) * (r * Δt))) =
        fun n : ℤ ↦ 2 * (|dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩| *
          Real.exp (-(n : ℝ) * (r * Δt))) := by
      ext n; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    rw [hEq]; exact hs1.mul_left 2
  have hSpace :
      expWeightedDTFTReal Δt r
        (fun n ↦ (lam₁ / (a / (n₁ : ℝ)) ^ 2) *
          (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩ -
            2 * dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ +
            dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i - 1, by omega⟩)) ω =
      ((lam₁ / (a / (n₁ : ℝ)) ^ 2 : ℝ) : ℂ) *
        (hatU1 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨i + 1, by omega⟩ r ω -
          2 * hatU1 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨i, by omega⟩ r ω +
          hatU1 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨i - 1, by omega⟩ r ω) := by
    have hsSub : Summable fun n : ℤ ↦
        |dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩ -
          2 * dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩| *
          Real.exp (-(n : ℝ) * (r * Δt)) := by
      refine (hs2.add hTwo).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      calc |dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩ -
              2 * dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩| *
            Real.exp (-(n : ℝ) * (r * Δt))
          ≤ (|dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩| +
              |2 * dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩|) *
            Real.exp (-(n : ℝ) * (r * Δt)) :=
            mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_nonneg _)
        _ = _ := add_mul _ _ _
    rw [expWeightedDTFTReal_const_mul, expWeightedDTFTReal_add hsSub hs0,
      expWeightedDTFTReal_sub hs2 hTwo, expWeightedDTFTReal_const_mul]
    simp [hatU1_def]
  have hZero :
      expWeightedDTFTReal Δt r
        (fun n ↦ α₁ * (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
          dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) / Δt -
          (lam₁ / (a / (n₁ : ℝ)) ^ 2) *
            (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩ -
              2 * dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ +
              dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i - 1, by omega⟩)) ω = 0 := by
    have hPt :
        (fun n : ℤ ↦ α₁ * (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
          dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) / Δt -
          (lam₁ / (a / (n₁ : ℝ)) ^ 2) *
            (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩ -
              2 * dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ +
              dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i - 1, by omega⟩)) = 0 := by
      ext n; exact dnwrSub1Seq_stencil α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n i hi
    rw [hPt, expWeightedDTFTReal_zero]
  have hsTime : Summable fun n : ℤ ↦
      |α₁ * (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
        dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) / Δt| *
        Real.exp (-(n : ℝ) * (r * Δt)) := by
    have hShift : Summable fun n : ℤ ↦
        |dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩| *
          Real.exp (-(n : ℝ) * (r * Δt)) := by
      have h1 := (Equiv.subRight (1 : ℤ)).summable_iff.mpr hs1
      have h2 : (fun n : ℤ ↦
          |dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩| *
            Real.exp (-(n : ℝ) * (r * Δt))) = fun n : ℤ ↦
          Real.exp (-(r * Δt)) *
            (|dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩| *
              Real.exp (-((n - 1 : ℤ) : ℝ) * (r * Δt))) := by
        ext n
        rw [show -(n : ℝ) * (r * Δt) = -(r * Δt) + -((n - 1 : ℤ) : ℝ) * (r * Δt) by
          push_cast; ring, Real.exp_add]; ring
      rw [h2]; exact h1.mul_left _
    refine ((hs1.add hShift).mul_left (α₁ / Δt)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hAbs : |α₁ * (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
          dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) / Δt| ≤
        (α₁ / Δt) * (|dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩| +
          |dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩|) := by
      rw [show α₁ * (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
            dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) / Δt =
          (α₁ / Δt) * (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
            dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) by ring,
        abs_mul, abs_of_pos (div_pos hα₁ hΔt)]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) (div_pos hα₁ hΔt).le
    calc _ ≤ (α₁ / Δt) * (|dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩| +
              |dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩|) *
            Real.exp (-(n : ℝ) * (r * Δt)) :=
          mul_le_mul_of_nonneg_right hAbs (Real.exp_nonneg _)
      _ = _ := by ring
  have hsSpace : Summable fun n : ℤ ↦
      |(lam₁ / (a / (n₁ : ℝ)) ^ 2) *
        (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩ -
          2 * dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ +
          dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i - 1, by omega⟩)| *
        Real.exp (-(n : ℝ) * (r * Δt)) := by
    have hΔx₁ : 0 < a / (n₁ : ℝ) := div_pos ha (Nat.cast_pos.mpr hn₁)
    refine (((hs2.add hTwo).add hs0).mul_left (lam₁ / (a / (n₁ : ℝ)) ^ 2)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    have hAbs : |(lam₁ / (a / (n₁ : ℝ)) ^ 2) *
          (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩ -
            2 * dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ +
            dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i - 1, by omega⟩)| ≤
        (lam₁ / (a / (n₁ : ℝ)) ^ 2) *
          (|dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩| +
            |2 * dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩| +
            |dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i - 1, by omega⟩|) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      gcongr
      exact (abs_add_le _ _).trans (by gcongr; exact abs_sub _ _)
    calc _ ≤ (lam₁ / (a / (n₁ : ℝ)) ^ 2) *
              (|dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩| +
                |2 * dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩| +
                |dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i - 1, by omega⟩|) *
            Real.exp (-(n : ℝ) * (r * Δt)) :=
          mul_le_mul_of_nonneg_right hAbs (Real.exp_nonneg _)
      _ = _ := by ring
  rw [expWeightedDTFTReal_sub hsTime hsSpace, hTime, hSpace] at hZero
  dsimp only
  have hDiv := congr_arg (· / ((lam₁ / (a / (n₁ : ℝ)) ^ 2 : ℝ) : ℂ)) hZero
  have hCoefNe : ((lam₁ / (a / (n₁ : ℝ)) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hSig : (α₁ : ℂ) * (((1 - Complex.exp (-(((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)))) /
        (Δt : ℂ))) / ((lam₁ / (a / (n₁ : ℝ)) ^ 2 : ℝ) : ℂ) =
      2 * spatialFreqParam α₁ lam₁ (a / (n₁ : ℝ)) Δt
        (((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)) := by
    rw [spatialFreqParam_def]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hlam₁.ne', Complex.ofReal_ne_zero.mpr hΔt.ne',
      Complex.ofReal_ne_zero.mpr ha.ne', Nat.cast_ne_zero.mpr (by omega : n₁ ≠ 0)]
  rw [sub_div, ← mul_assoc, mul_div_right_comm, hSig, mul_div_cancel_left₀ _ hCoefNe, zero_div]
    at hDiv
  exact hDiv

/-- Right outer Dirichlet boundary condition $\hat{u}_{2, 0}^k = 0$ in transformed space. -/
@[simp]
theorem hatU2_zero (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (r ω : ℝ) :
    hatU2 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k 0 r ω = 0 := by
  rw [hatU2_def]
  have h0 : (fun n : ℤ ↦ dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n 0) = 0 := by
    ext n; exact dnwrSub2Seq_zero_left α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n
  rw [h0, expWeightedDTFTReal_zero]

/-- Transformed Domain 2 spatial finite-difference equation for `1 ≤ i ≤ n₂`. -/
theorem hatU2_stencil {α₁ α₂ lam₁ lam₂ a b Δt r : ℝ} {n₁ n₂ : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hr : 0 < r) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (θ : ℝ) (N : ℕ) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (ω : ℝ)
    (i : ℕ) (hi : 1 ≤ i ∧ i ≤ n₂) :
    let z : ℂ := ((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)
    let σ₂ : ℂ := 2 * spatialFreqParam α₂ lam₂ (b / (n₂ : ℝ)) Δt z
    σ₂ * hatU2 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨i, by omega⟩ r ω -
      (hatU2 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨i + 1, by omega⟩ r ω -
        2 * hatU2 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨i, by omega⟩ r ω +
        hatU2 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨i - 1, by omega⟩ r ω) = 0 := by
  have hs0 := summable_abs_dnwrSub2Seq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k
    ⟨i - 1, by omega⟩
  have hs1 := summable_abs_dnwrSub2Seq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k
    ⟨i, by omega⟩
  have hs2 := summable_abs_dnwrSub2Seq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k
    ⟨i + 1, by omega⟩
  have hs1C : Summable fun n : ℤ ↦
      ‖(dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ : ℂ)‖ *
        Real.exp (-(n : ℝ) * (r * Δt)) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hs1
  have hDiff := expWeightedDTFTReal_backwardDiff hs1C ω
  have hTime :
      expWeightedDTFTReal Δt r
        (fun n ↦ α₂ * (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
          dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) / Δt) ω =
      (α₂ : ℂ) * (((1 - Complex.exp (-(((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)))) / (Δt : ℂ)) *
        hatU2 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨i, by omega⟩ r ω) := by
    have hMul := expWeightedDTFTReal_const_mul Δt r α₂
      (fun n ↦ (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
        dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) / Δt) ω
    have hFun : (fun n : ℤ ↦ α₂ *
        (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
          dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) / Δt) =
        fun n : ℤ ↦ α₂ * ((dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
          dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) / Δt) := by
      ext n; ring
    rw [hFun, hMul, hDiff, hatU2_def]
  have hTwo : Summable fun n : ℤ ↦
      |2 * dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩| *
        Real.exp (-(n : ℝ) * (r * Δt)) := by
    have hEq : (fun n : ℤ ↦
        |2 * dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩| *
          Real.exp (-(n : ℝ) * (r * Δt))) =
        fun n : ℤ ↦ 2 * (|dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩| *
          Real.exp (-(n : ℝ) * (r * Δt))) := by
      ext n; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    rw [hEq]; exact hs1.mul_left 2
  have hSpace :
      expWeightedDTFTReal Δt r
        (fun n ↦ (lam₂ / (b / (n₂ : ℝ)) ^ 2) *
          (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩ -
            2 * dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ +
            dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i - 1, by omega⟩)) ω =
      ((lam₂ / (b / (n₂ : ℝ)) ^ 2 : ℝ) : ℂ) *
        (hatU2 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨i + 1, by omega⟩ r ω -
          2 * hatU2 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨i, by omega⟩ r ω +
          hatU2 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨i - 1, by omega⟩ r ω) := by
    have hsSub : Summable fun n : ℤ ↦
        |dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩ -
          2 * dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩| *
          Real.exp (-(n : ℝ) * (r * Δt)) := by
      refine (hs2.add hTwo).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      calc |dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩ -
              2 * dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩| *
            Real.exp (-(n : ℝ) * (r * Δt))
          ≤ (|dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩| +
              |2 * dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩|) *
            Real.exp (-(n : ℝ) * (r * Δt)) :=
            mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_nonneg _)
        _ = _ := add_mul _ _ _
    rw [expWeightedDTFTReal_const_mul, expWeightedDTFTReal_add hsSub hs0,
      expWeightedDTFTReal_sub hs2 hTwo, expWeightedDTFTReal_const_mul]
    simp [hatU2_def]
  have hZero :
      expWeightedDTFTReal Δt r
        (fun n ↦ α₂ * (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
          dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) / Δt -
          (lam₂ / (b / (n₂ : ℝ)) ^ 2) *
            (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩ -
              2 * dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ +
              dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i - 1, by omega⟩)) ω = 0 := by
    have hPt :
        (fun n : ℤ ↦ α₂ * (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
          dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) / Δt -
          (lam₂ / (b / (n₂ : ℝ)) ^ 2) *
            (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩ -
              2 * dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ +
              dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i - 1, by omega⟩)) = 0 := by
      ext n; exact dnwrSub2Seq_stencil α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n i hi
    rw [hPt, expWeightedDTFTReal_zero]
  have hsTime : Summable fun n : ℤ ↦
      |α₂ * (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
        dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) / Δt| *
        Real.exp (-(n : ℝ) * (r * Δt)) := by
    have hShift : Summable fun n : ℤ ↦
        |dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩| *
          Real.exp (-(n : ℝ) * (r * Δt)) := by
      have h1 := (Equiv.subRight (1 : ℤ)).summable_iff.mpr hs1
      have h2 : (fun n : ℤ ↦
          |dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩| *
            Real.exp (-(n : ℝ) * (r * Δt))) = fun n : ℤ ↦
          Real.exp (-(r * Δt)) *
            (|dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩| *
              Real.exp (-((n - 1 : ℤ) : ℝ) * (r * Δt))) := by
        ext n
        rw [show -(n : ℝ) * (r * Δt) = -(r * Δt) + -((n - 1 : ℤ) : ℝ) * (r * Δt) by
          push_cast; ring, Real.exp_add]; ring
      rw [h2]; exact h1.mul_left _
    refine ((hs1.add hShift).mul_left (α₂ / Δt)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hAbs : |α₂ * (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
          dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) / Δt| ≤
        (α₂ / Δt) * (|dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩| +
          |dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩|) := by
      rw [show α₂ * (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
            dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) / Δt =
          (α₂ / Δt) * (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ -
            dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩) by ring,
        abs_mul, abs_of_pos (div_pos hα₂ hΔt)]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) (div_pos hα₂ hΔt).le
    calc _ ≤ (α₂ / Δt) * (|dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩| +
              |dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k (n - 1) ⟨i, by omega⟩|) *
            Real.exp (-(n : ℝ) * (r * Δt)) :=
          mul_le_mul_of_nonneg_right hAbs (Real.exp_nonneg _)
      _ = _ := by ring
  have hsSpace : Summable fun n : ℤ ↦
      |(lam₂ / (b / (n₂ : ℝ)) ^ 2) *
        (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩ -
          2 * dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ +
          dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i - 1, by omega⟩)| *
        Real.exp (-(n : ℝ) * (r * Δt)) := by
    have hΔx₂ : 0 < b / (n₂ : ℝ) := div_pos hb (Nat.cast_pos.mpr hn₂)
    refine (((hs2.add hTwo).add hs0).mul_left (lam₂ / (b / (n₂ : ℝ)) ^ 2)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    have hAbs : |(lam₂ / (b / (n₂ : ℝ)) ^ 2) *
          (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩ -
            2 * dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩ +
            dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i - 1, by omega⟩)| ≤
        (lam₂ / (b / (n₂ : ℝ)) ^ 2) *
          (|dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩| +
            |2 * dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩| +
            |dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i - 1, by omega⟩|) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      gcongr
      exact (abs_add_le _ _).trans (by gcongr; exact abs_sub _ _)
    calc _ ≤ (lam₂ / (b / (n₂ : ℝ)) ^ 2) *
              (|dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i + 1, by omega⟩| +
                |2 * dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i, by omega⟩| +
                |dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨i - 1, by omega⟩|) *
            Real.exp (-(n : ℝ) * (r * Δt)) :=
          mul_le_mul_of_nonneg_right hAbs (Real.exp_nonneg _)
      _ = _ := by ring
  rw [expWeightedDTFTReal_sub hsTime hsSpace, hTime, hSpace] at hZero
  dsimp only
  have hDiv := congr_arg (· / ((lam₂ / (b / (n₂ : ℝ)) ^ 2 : ℝ) : ℂ)) hZero
  have hCoefNe : ((lam₂ / (b / (n₂ : ℝ)) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hSig : (α₂ : ℂ) * (((1 - Complex.exp (-(((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)))) /
        (Δt : ℂ))) / ((lam₂ / (b / (n₂ : ℝ)) ^ 2 : ℝ) : ℂ) =
      2 * spatialFreqParam α₂ lam₂ (b / (n₂ : ℝ)) Δt
        (((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)) := by
    rw [spatialFreqParam_def]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hlam₂.ne', Complex.ofReal_ne_zero.mpr hΔt.ne',
      Complex.ofReal_ne_zero.mpr hb.ne', Nat.cast_ne_zero.mpr (by omega : n₂ ≠ 0)]
  rw [sub_div, ← mul_assoc, mul_div_right_comm, hSig, mul_div_cancel_left₀ _ hCoefNe, zero_div]
    at hDiv
  exact hDiv

/-- Transformed interface heat-flux continuity condition in `\eqref{eq:FourierFullyDisc}`. -/
theorem hatU2_flux {α₁ α₂ lam₁ lam₂ a b Δt r : ℝ} {n₁ n₂ : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hr : 0 < r) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (θ : ℝ) (N : ℕ) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (ω : ℝ) :
    (hatU2 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨n₂ + 1, by omega⟩ r ω -
        hatU2 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨n₂ - 1, by omega⟩ r ω) +
      ((lam₁ * (b / (n₂ : ℝ)) / (lam₂ * (a / (n₁ : ℝ))) : ℝ) : ℂ) *
        (hatU1 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨n₁ + 1, by omega⟩ r ω -
          hatU1 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨n₁ - 1, by omega⟩ r ω) = 0 := by
  have hs2p := summable_abs_dnwrSub2Seq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k
    ⟨n₂ + 1, by omega⟩
  have hs2m := summable_abs_dnwrSub2Seq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k
    ⟨n₂ - 1, by omega⟩
  have hs1p := summable_abs_dnwrSub1Seq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k
    ⟨n₁ + 1, by omega⟩
  have hs1m := summable_abs_dnwrSub1Seq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k
    ⟨n₁ - 1, by omega⟩
  let c₂ : ℝ := lam₂ / (2 * (b / (n₂ : ℝ)))
  let c₁ : ℝ := lam₁ / (2 * (a / (n₁ : ℝ)))
  have hc₂ : 0 < c₂ := div_pos hlam₂ (mul_pos two_pos (div_pos hb (Nat.cast_pos.mpr hn₂)))
  have hc₁ : 0 < c₁ := div_pos hlam₁ (mul_pos two_pos (div_pos ha (Nat.cast_pos.mpr hn₁)))
  have hsTerm2 : Summable fun n : ℤ ↦
      |c₂ * (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂ + 1, by omega⟩ -
        dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂ - 1, by omega⟩)| *
        Real.exp (-(n : ℝ) * (r * Δt)) := by
    refine ((hs2p.add hs2m).mul_left c₂).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hAbs : |c₂ * (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂ + 1, by omega⟩ -
          dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂ - 1, by omega⟩)| ≤
        c₂ * (|dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂ + 1, by omega⟩| +
          |dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂ - 1, by omega⟩|) := by
      rw [abs_mul, abs_of_pos hc₂]; gcongr; exact abs_sub _ _
    calc _ ≤ c₂ * (|dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂ + 1, by omega⟩| +
              |dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂ - 1, by omega⟩|) *
            Real.exp (-(n : ℝ) * (r * Δt)) :=
          mul_le_mul_of_nonneg_right hAbs (Real.exp_nonneg _)
      _ = _ := by ring
  have hsTerm1 : Summable fun n : ℤ ↦
      |c₁ * (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ + 1, by omega⟩ -
        dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ - 1, by omega⟩)| *
        Real.exp (-(n : ℝ) * (r * Δt)) := by
    refine ((hs1p.add hs1m).mul_left c₁).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hAbs : |c₁ * (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ + 1, by omega⟩ -
          dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ - 1, by omega⟩)| ≤
        c₁ * (|dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ + 1, by omega⟩| +
          |dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ - 1, by omega⟩|) := by
      rw [abs_mul, abs_of_pos hc₁]; gcongr; exact abs_sub _ _
    calc _ ≤ c₁ * (|dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ + 1, by omega⟩| +
              |dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ - 1, by omega⟩|) *
            Real.exp (-(n : ℝ) * (r * Δt)) :=
          mul_le_mul_of_nonneg_right hAbs (Real.exp_nonneg _)
      _ = _ := by ring
  have hZero :
      expWeightedDTFTReal Δt r
        (fun n ↦ c₂ * (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂ + 1, by omega⟩ -
            dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂ - 1, by omega⟩) +
          c₁ * (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ + 1, by omega⟩ -
            dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ - 1, by omega⟩)) ω = 0 := by
    have hPt : (fun n : ℤ ↦
        c₂ * (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂ + 1, by omega⟩ -
          dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂ - 1, by omega⟩) +
        c₁ * (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ + 1, by omega⟩ -
          dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ - 1, by omega⟩)) = 0 := by
      ext n
      have hFl := dnwrSub2Seq_flux hα₂ hlam₂ hb hΔt hn₂ α₁ lam₁ a θ n₁ N h₀ k n
      have hEq2 :
          c₂ * (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂ + 1, by omega⟩ -
              dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂ - 1, by omega⟩) =
            lam₂ * (dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂ + 1, by omega⟩ -
              dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂ - 1, by omega⟩) /
              (2 * (b / (n₂ : ℝ))) := by
        dsimp [c₂]; ring
      have hEq1 :
          c₁ * (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ + 1, by omega⟩ -
              dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ - 1, by omega⟩) =
            lam₁ * (dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ + 1, by omega⟩ -
              dnwrSub1Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₁ - 1, by omega⟩) /
              (2 * (a / (n₁ : ℝ))) := by
        dsimp [c₁]; ring
      rw [hEq2, hEq1]
      exact hFl
    rw [hPt, expWeightedDTFTReal_zero]
  rw [expWeightedDTFTReal_add hsTerm2 hsTerm1, expWeightedDTFTReal_const_mul,
    expWeightedDTFTReal_const_mul, expWeightedDTFTReal_sub hs2p hs2m,
    expWeightedDTFTReal_sub hs1p hs1m] at hZero
  have hDiv := congr_arg (· / (c₂ : ℂ)) hZero
  have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂.ne'
  have hRatio : (c₁ : ℂ) / (c₂ : ℂ) =
      ((lam₁ * (b / (n₂ : ℝ)) / (lam₂ * (a / (n₁ : ℝ))) : ℝ) : ℂ) := by
    dsimp [c₁, c₂]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hlam₁.ne', Complex.ofReal_ne_zero.mpr hlam₂.ne',
      Complex.ofReal_ne_zero.mpr ha.ne', Complex.ofReal_ne_zero.mpr hb.ne',
      Nat.cast_ne_zero.mpr (by omega : n₁ ≠ 0), Nat.cast_ne_zero.mpr (by omega : n₂ ≠ 0)]
  rw [add_div, mul_div_cancel_left₀ _ hc₂C, mul_div_right_comm, hRatio, zero_div] at hDiv
  simpa only [hatU1_def, hatU2_def] using hDiv

/-- Transformed relaxation recurrence $\hat{h}^{k+1} = (1 - \theta)\hat{h}^k +
\theta\hat{u}_{2, n_2}^k$. -/
theorem hatH_succ_rec {α₁ α₂ lam₁ lam₂ a b Δt r : ℝ} {n₁ n₂ : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hr : 0 < r) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (θ : ℝ) (N : ℕ) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (ω : ℝ) :
    hatH α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ (k + 1) r ω =
      ((1 - θ : ℝ) : ℂ) * hatH α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r ω +
        (θ : ℂ) * hatU2 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨n₂, by omega⟩ r ω := by
  have hsH := summable_abs_dnwrFDErrorSeq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k
  have hsU := summable_abs_dnwrSub2Seq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k
    ⟨n₂, by omega⟩
  have hs1 : Summable fun n : ℤ ↦
      |(1 - θ) * dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n| *
        Real.exp (-(n : ℝ) * (r * Δt)) := by
    have hEq : (fun n : ℤ ↦
        |(1 - θ) * dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n| *
          Real.exp (-(n : ℝ) * (r * Δt))) =
        fun n : ℤ ↦ |1 - θ| * (|dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n| *
          Real.exp (-(n : ℝ) * (r * Δt))) := by
      ext n; rw [abs_mul]; ring
    rw [hEq]; exact hsH.mul_left _
  have hs2 : Summable fun n : ℤ ↦
      |θ * dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂, by omega⟩| *
        Real.exp (-(n : ℝ) * (r * Δt)) := by
    have hEq : (fun n : ℤ ↦
        |θ * dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂, by omega⟩| *
          Real.exp (-(n : ℝ) * (r * Δt))) =
        fun n : ℤ ↦ |θ| * (|dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂, by omega⟩| *
          Real.exp (-(n : ℝ) * (r * Δt))) := by
      ext n; rw [abs_mul]; ring
    rw [hEq]; exact hsU.mul_left _
  rw [hatH_def, hatH_def, hatU2_def]
  have hFun : dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ (k + 1) =
      fun n : ℤ ↦ (1 - θ) * dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n +
        θ * dnwrSub2Seq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ⟨n₂, by omega⟩ := by
    ext n; exact dnwrFDErrorSeq_succ α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n
  rw [hFun, expWeightedDTFTReal_add hs1 hs2, expWeightedDTFTReal_const_mul,
    expWeightedDTFTReal_const_mul]

private lemma re_two_mul_spatialFreqParam_nonneg {αm lamm Δxm Δt r : ℝ}
    (hαm : 0 < αm) (hlamm : 0 < lamm) (hΔt : 0 < Δt) (hr : 0 < r) (ω : ℝ) :
    0 ≤ (2 * spatialFreqParam αm lamm Δxm Δt (((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ))).re := by
  have hexp : (Complex.exp (-(((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)))).re ≤ 1 :=
    (Complex.re_le_norm _).trans (by
      rw [Complex.norm_exp, neg_re, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
        mul_zero, sub_zero, add_zero, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith))
  rw [spatialFreqParam_def, show 2 * (((αm * Δxm ^ 2 : ℝ) : ℂ) *
      (1 - Complex.exp (-(((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)))) /
      ((2 * lamm * Δt : ℝ) : ℂ)) =
      ((αm * Δxm ^ 2 / (lamm * Δt) : ℝ) : ℂ) *
        (1 - Complex.exp (-(((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)))) by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hlamm.ne',
        Complex.ofReal_ne_zero.mpr hΔt.ne'], Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity) (by simp only [sub_re, one_re]; linarith)

/-- One-step modal recurrence $\hat{h}^{k+1}(r\Delta t + i\omega) =
\hat{\rho}_{FD}^{IE}(r\Delta t + i\omega)\,\hat{h}^k(r\Delta t + i\omega)$. -/
theorem hatH_succ_eq_dnwrFDConvFactor_mul {α₁ α₂ lam₁ lam₂ a b Δt r : ℝ} {n₁ n₂ : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hr : 0 < r) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (θ : ℝ) (N : ℕ) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (ω : ℝ) :
    hatH α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ (k + 1) r ω =
      dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂
          (((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)) *
        hatH α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r ω := by
  set z : ℂ := ((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)
  set σ₁ : ℂ := 2 * spatialFreqParam α₁ lam₁ (a / (n₁ : ℝ)) Δt z
  set σ₂ : ℂ := 2 * spatialFreqParam α₂ lam₂ (b / (n₂ : ℝ)) Δt z
  have hσ₁_re : 0 ≤ σ₁.re := re_two_mul_spatialFreqParam_nonneg hα₁ hlam₁ hΔt hr ω
  have hσ₂_re : 0 ≤ σ₂.re := re_two_mul_spatialFreqParam_nonneg hα₂ hlam₂ hΔt hr ω
  have hSub1 := complexSubproblem1_solution hn₁ hσ₁_re
    (fun i ↦ hatU1 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k i r ω)
    (hatU1_zero α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r ω)
    (hatU1_interface hα₁ hlam₁ ha hΔt hn₁ α₂ lam₂ b θ n₂ N h₀ k r ω)
    (hatU1_stencil hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k ω)
  let cFlux : ℂ := ((lam₁ * (b / (n₂ : ℝ)) / (lam₂ * (a / (n₁ : ℝ))) : ℝ) : ℂ) *
    ((subdomainTransferAux n₁ σ₁)⁻¹ * hatH α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r ω)
  have hFlux2 :
      (hatU2 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨n₂ + 1, by omega⟩ r ω -
        hatU2 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k ⟨n₂ - 1, by omega⟩ r ω) + cFlux = 0 := by
    have hFl := hatU2_flux hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k ω
    rw [hSub1.2] at hFl
    simpa only [cFlux, mul_assoc] using hFl
  have hSub2 := complexSubproblem2_solution hn₂ hσ₂_re
    (fun i ↦ hatU2 α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k i r ω)
    (hatU2_zero α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r ω)
    (hatU2_stencil hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k ω)
    hFlux2
  rw [hatH_succ_rec hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k ω, hSub2.2,
    dnwrFDConvFactor_def, subdomainTransfer_def, subdomainTransfer_def]
  change ((1 - θ : ℝ) : ℂ) * hatH α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r ω +
      (θ : ℂ) * (-subdomainTransferAux n₂ σ₂ * cFlux) =
    (((1 - θ : ℝ) : ℂ) - ((θ * (lam₁ * (b / (n₂ : ℝ))) / (lam₂ * (a / (n₁ : ℝ))) : ℝ) : ℂ) *
      (subdomainTransferAux n₂ σ₂ / subdomainTransferAux n₁ σ₁)) *
      hatH α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r ω
  dsimp only [cFlux]
  rw [div_eq_mul_inv]
  push_cast
  ring

/-- Closed-form $k$-step modal recurrence
$\hat{h}^k(r\Delta t + i\omega) = \hat{\rho}_{FD}^{IE}(r\Delta t + i\omega)^k
\hat{h}^0(r\Delta t + i\omega)$. -/
theorem hatH_eq_pow_mul {α₁ α₂ lam₁ lam₂ a b Δt r : ℝ} {n₁ n₂ : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hr : 0 < r) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (θ : ℝ) (N : ℕ) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) (ω : ℝ) :
    hatH α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r ω =
      dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂
          (((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ)) ^ k *
        hatH α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ 0 r ω := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [hatH_succ_eq_dnwrFDConvFactor_mul hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k ω,
        ih, pow_succ']
      ring

end TransformedSystem

/-! ### 2. Finite-Horizon and $T$-Independent $\ell^2$ Error Estimates -/

section ErrorBounds

/-- Supremum over $\omega \in [-\pi, \pi]$ of $|\hat{\rho}_{FD}^{IE}(r\Delta t + i\omega)|^k$. -/
noncomputable def supConvFactorPow (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ k : ℕ) (r : ℝ) : ℝ :=
  sSup ((fun ω : ℝ ↦
      ‖dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂
        (((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ))‖ ^ k) ''
    Set.Icc (-Real.pi) Real.pi)

/-- Definitional unfolding of `supConvFactorPow`. -/
theorem supConvFactorPow_def (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ k : ℕ) (r : ℝ) :
    supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r =
      sSup ((fun ω : ℝ ↦
          ‖dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂
            (((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ))‖ ^ k) ''
        Set.Icc (-Real.pi) Real.pi) :=
  rfl

/-- Frequency-supremum function $F_{FD}^{IE}(r) = \sup_{\omega \in [-\pi, \pi]}
|\hat{\rho}_{FD}^{IE}(r\Delta t + i\omega)|$. -/
noncomputable def supFreqConvFactor (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ : ℕ) (r : ℝ) : ℝ :=
  supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ 1 r

/-- Definitional unfolding of `supFreqConvFactor`. -/
theorem supFreqConvFactor_def (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ : ℕ) (r : ℝ) :
    supFreqConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ r =
      supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ 1 r :=
  rfl

private lemma bddAbove_convFactorPow_image {α₁ α₂ lam₁ lam₂ a b Δt r : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (θ : ℝ) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (k : ℕ) (hr : 0 ≤ r) :
    BddAbove ((fun ω : ℝ ↦
        ‖dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂
          (((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ))‖ ^ k) ''
      Set.Icc (-Real.pi) Real.pi) :=
  (isCompact_Icc.image ((continuous_dnwrFDConvFactor_freq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt θ
    hn₁ hn₂ hr).norm.pow k)).bddAbove

private lemma norm_convFactor_pow_le_supConvFactorPow {α₁ α₂ lam₁ lam₂ a b Δt r : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (θ : ℝ) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (k : ℕ) (hr : 0 ≤ r) {ω : ℝ} (hω : ω ∈ Set.Icc (-Real.pi) Real.pi) :
    ‖dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂
        (((r * Δt : ℝ) : ℂ) + Complex.I * (ω : ℂ))‖ ^ k ≤
      supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r :=
  le_csSup (bddAbove_convFactorPow_image hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt θ hn₁ hn₂ k hr) ⟨ω, hω, rfl⟩

private lemma supConvFactorPow_nonneg {α₁ α₂ lam₁ lam₂ a b Δt r : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (θ : ℝ) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (k : ℕ) (hr : 0 ≤ r) :
    0 ≤ supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r :=
  le_trans (pow_nonneg (norm_nonneg _) k)
    (norm_convFactor_pow_le_supConvFactorPow hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt θ hn₁ hn₂ k hr
      ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩)

private lemma summable_exp_mul_dnwrFDErrorSeq_sq {α₁ α₂ lam₁ lam₂ a b Δt r : ℝ} {n₁ n₂ : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hr : 0 < r) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (θ : ℝ) (N : ℕ) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    Summable fun n : ℤ ↦
      (Real.exp (-(n : ℝ) * (r * Δt)) *
        dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n) ^ 2 := by
  refine (summable_sq_dnwrFDErrorSeq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hn₁ hn₂ θ N h₀ k).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) fun n ↦ ?_
  by_cases hn : n ≤ 0
  · rw [dnwrFDErrorSeq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k hn, mul_zero,
      zero_pow two_ne_zero]
  · have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
    have hrΔt : 0 < r * Δt := mul_pos hr hΔt
    have hexp : Real.exp (-(n : ℝ) * (r * Δt)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    rw [mul_pow]
    calc Real.exp (-(n : ℝ) * (r * Δt)) ^ 2 *
            dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ^ 2
        ≤ 1 * dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (Real.exp_nonneg _) hexp) (sq_nonneg _)
      _ = _ := one_mul _

/-- Fixed-weight error estimate for `r > 0` on `[0, T]` with `N * Δt ≤ T`. -/
theorem norm_dnwrFDErrorIter_le_of_pos {α₁ α₂ lam₁ lam₂ a b Δt T r : ℝ} {n₁ n₂ : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hr : 0 < r) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (θ : ℝ) (N : ℕ) (hT : (N : ℝ) * Δt ≤ T) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    ‖dnwrFDErrorIter α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k‖ ≤
      Real.exp (r * T) * supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r * ‖h₀‖ := by
  have hSup0 := supConvFactorPow_nonneg hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt θ hn₁ hn₂ k hr.le
  have hRhs0 : 0 ≤ Real.exp (r * T) * supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r * ‖h₀‖ :=
    by positivity
  suffices hSq : ‖dnwrFDErrorIter α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k‖ ^ 2 ≤
      (Real.exp (r * T) * supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r * ‖h₀‖) ^ 2 by
    nlinarith [norm_nonneg (dnwrFDErrorIter α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k)]
  have hsK := summable_abs_dnwrFDErrorSeq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k
  have hWsqK := summable_exp_mul_dnwrFDErrorSeq_sq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k
  have hStep1 := norm_sq_le_exp_two_mul_tsum_weighted_sq hr hΔt hT
    (dnwrFDErrorIter α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k)
    (dnwrFDErrorSeq_coe_succ_eq_dnwrFDErrorIter α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k) hWsqK
  have hStep2 := integral_norm_sq_expWeightedDTFTReal_eq hsK
  have hsKC : Summable fun n : ℤ ↦
      ‖(dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n : ℂ)‖ *
        Real.exp (-(n : ℝ) * (r * Δt)) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hsK
  have hs0C : Summable fun n : ℤ ↦
      ‖(dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ 0 n : ℂ)‖ *
        Real.exp (-(n : ℝ) * (r * Δt)) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      summable_abs_dnwrFDErrorSeq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ 0
  have hIntK : IntervalIntegrable (fun ω : ℝ ↦ ‖hatH α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r ω‖ ^ 2)
      MeasureTheory.volume (-Real.pi) Real.pi :=
    ((continuous_expWeightedDTFT hsKC).norm.pow 2).intervalIntegrable _ _
  have hInt0 : IntervalIntegrable
      (fun ω : ℝ ↦ (supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r) ^ 2 *
        ‖hatH α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ 0 r ω‖ ^ 2)
      MeasureTheory.volume (-Real.pi) Real.pi :=
    (continuous_const.mul ((continuous_expWeightedDTFT hs0C).norm.pow 2)).intervalIntegrable _ _
  have hIntLe :
      (∫ ω in -Real.pi..Real.pi, ‖hatH α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r ω‖ ^ 2) ≤
      (supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r) ^ 2 *
        (∫ ω in -Real.pi..Real.pi, ‖hatH α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ 0 r ω‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hIntK hInt0 fun ω hω ↦ ?_
    rw [hatH_eq_pow_mul hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N h₀ k ω,
      norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) k)
      (norm_convFactor_pow_le_supConvFactorPow hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt θ hn₁ hn₂ k hr.le hω)
      2) (sq_nonneg _)
  have hSeq0Eq : dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ 0 = extendZeroFin N h₀ := by
    ext n; rw [dnwrFDErrorSeq_zero_eq, extendZeroFin_def]
  have hStep5 := (integral_norm_sq_expWeightedDTFTReal_le hΔt hr
    (fun n hn ↦ dnwrFDErrorSeq_nonpos α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ 0 hn.le)
    ((summable_sq_dnwrFDErrorSeq hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hn₁ hn₂ θ N h₀ 0).comp_injective
      Int.ofNat_injective)).2
  rw [hSeq0Eq, tsum_sq_extendZeroFin_eq_norm_sq] at hStep5
  have hStep5' :
      (2 * Real.pi)⁻¹ * ∫ ω in -Real.pi..Real.pi,
        ‖hatH α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ 0 r ω‖ ^ 2 ≤ ‖h₀‖ ^ 2 := by
    simpa only [hatH_def, hSeq0Eq] using hStep5
  have hPiPos : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (mul_pos two_pos Real.pi_pos)
  have hMid :
      ∑' n : ℤ, (Real.exp (-(n : ℝ) * (r * Δt)) *
        dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n) ^ 2 ≤
      (supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r) ^ 2 * ‖h₀‖ ^ 2 := by
    rw [← hStep2]
    calc (2 * Real.pi)⁻¹ * ∫ ω in -Real.pi..Real.pi,
            ‖hatH α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k r ω‖ ^ 2
        ≤ (2 * Real.pi)⁻¹ * ((supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r) ^ 2 *
            ∫ ω in -Real.pi..Real.pi, ‖hatH α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ 0 r ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hIntLe hPiPos.le
      _ = (supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r) ^ 2 *
            ((2 * Real.pi)⁻¹ * ∫ ω in -Real.pi..Real.pi,
              ‖hatH α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ 0 r ω‖ ^ 2) := by ring
      _ ≤ (supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r) ^ 2 * ‖h₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hStep5' (sq_nonneg _)
  have hExpSq : Real.exp (2 * r * T) = Real.exp (r * T) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  calc ‖dnwrFDErrorIter α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k‖ ^ 2
      ≤ Real.exp (2 * r * T) * ∑' n : ℤ, (Real.exp (-(n : ℝ) * (r * Δt)) *
          dnwrFDErrorSeq α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k n) ^ 2 := hStep1
    _ ≤ Real.exp (2 * r * T) *
          ((supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r) ^ 2 * ‖h₀‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hMid (Real.exp_pos _).le
    _ = (Real.exp (r * T) * supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r * ‖h₀‖) ^ 2 := by
        rw [hExpSq]; ring

private lemma dnwrFDErrorIter_zero_init (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ N k : ℕ) :
    dnwrFDErrorIter α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N 0 k = 0 := by
  have hSub1 : ∀ m : ℕ, sub1March α₁ lam₁ a Δt n₁ 0 m = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
        rw [sub1March_succ, ih, Pi.zero_apply, dnwrSubproblem1Step_eq_zero_of_zero]
  have hSub2 : ∀ m : ℕ, sub2March α₁ α₂ lam₁ lam₂ a b Δt n₁ n₂ 0 m = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
        rw [sub2March_succ, ih, hSub1 (m + 1)]
        simp [dnwrSubproblem2Step_eq_zero_of_zero]
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [dnwrFDErrorIter_succ, ih]
      ext j
      dsimp only
      have hExt0 : (fun m : ℕ ↦
          if hm : 1 ≤ m ∧ m ≤ N then
            WithLp.ofLp (0 : EuclideanSpace ℝ (Fin N)) ⟨m - 1, by omega⟩
          else 0) = 0 := by
        ext m; simp [PiLp.zero_apply]
      rw [hExt0]
      simp [PiLp.zero_apply, congr_fun (hSub2 (j.1 + 1)) ⟨n₂, by omega⟩]

/-- **Theorem 1** (`\label{thm:superLinearEstFD}`, `\eqref{eq:fullyDiscEst}`):
on $[0, T]$ with $N \Delta t \le T$, the fully discrete DNWR error satisfies
$\|\mathbf{h}^k\|_2 \le \inf_{r > 0} \bigl(e^{rT} \sup_{\omega \in [-\pi, \pi]}
|\hat{\rho}_{FD}^{IE}(r\Delta t + i\omega)|^k\bigr) \|\mathbf{h}^0\|_2$. -/
theorem norm_dnwrFDErrorIter_le_sInf {α₁ α₂ lam₁ lam₂ a b Δt T : ℝ} {n₁ n₂ : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (θ : ℝ) (N : ℕ) (hT : (N : ℝ) * Δt ≤ T) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    ‖dnwrFDErrorIter α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k‖ ≤
      sInf ((fun r : ℝ ↦
          Real.exp (r * T) * supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r) ''
        Set.Ioi 0) * ‖h₀‖ := by
  rcases eq_or_ne h₀ 0 with rfl | hh0
  · simp [dnwrFDErrorIter_zero_init]
  · have hNormPos : 0 < ‖h₀‖ := norm_pos_iff.mpr hh0
    set S : Set ℝ := (fun r : ℝ ↦
        Real.exp (r * T) * supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r) '' Set.Ioi 0
    have hS_ne : S.Nonempty := ⟨_, 1, zero_lt_one, rfl⟩
    have hDivLe : ‖dnwrFDErrorIter α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k‖ / ‖h₀‖ ≤ sInf S := by
      refine le_csInf hS_ne ?_
      rintro _ ⟨r, hr, rfl⟩
      rw [div_le_iff₀ hNormPos]
      exact norm_dnwrFDErrorIter_le_of_pos hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N hT h₀ k
    exact (div_le_iff₀ hNormPos).mp hDivLe

/-- Continuity of `supConvFactorPow ... k` on `[0, ∞)`. -/
theorem continuousOn_supConvFactorPow {α₁ α₂ lam₁ lam₂ a b Δt : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (θ : ℝ) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (k : ℕ) :
    ContinuousOn (supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k) (Set.Ici 0) := by
  intro r₀ hr₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let g : ℝ × ℝ → ℝ := fun p ↦
    ‖dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂
      (((p.1 * Δt : ℝ) : ℂ) + Complex.I * (p.2 : ℂ))‖ ^ k
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (r₀ + 1) ×ˢ Set.Icc (-Real.pi) Real.pi
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hg_cont : ContinuousOn g K := by
    refine ((continuousOn_dnwrFDConvFactor_re_nonneg hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt θ hn₁ hn₂).comp
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        ((p.1 * Δt : ℝ) : ℂ) + Complex.I * (p.2 : ℂ)).continuousOn fun p hp ↦ ?_).norm.pow k
    simp only [ofReal_mul, Set.mem_ofPred_eq, add_re, mul_re, ofReal_re, ofReal_im, mul_zero,
      sub_zero, I_re, zero_mul, I_im, sub_self, add_zero]
    exact mul_nonneg hp.1.1 hΔt.le
  obtain ⟨δ₀, hδ₀, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (hKc.uniformContinuousOn_of_continuous hg_cont) (ε / 2) (half_pos hε)
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun r hr hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  have hr_lt1 : |r - r₀| < 1 := lt_of_lt_of_le hdist (min_le_right _ _)
  have hr_ltδ : |r - r₀| < δ₀ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hr_mem : r ∈ Set.Icc (0 : ℝ) (r₀ + 1) := ⟨hr, by linarith [(abs_lt.mp hr_lt1).2]⟩
  have hr₀_mem : r₀ ∈ Set.Icc (0 : ℝ) (r₀ + 1) := ⟨hr₀, by linarith⟩
  have hPt : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, |g (r, ω) - g (r₀, ω)| < ε / 2 := by
    intro ω hω
    have hd : dist (r, ω) (r₀, ω) < δ₀ := by
      rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
      exact hr_ltδ
    simpa [Real.dist_eq] using hunif (r, ω) ⟨hr_mem, hω⟩ (r₀, ω) ⟨hr₀_mem, hω⟩ hd
  have hIcc_ne : (Set.Icc (-Real.pi) Real.pi).Nonempty :=
    ⟨0, neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩
  have hLe1 : supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r ≤
      supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r₀ + ε / 2 := by
    refine csSup_le (hIcc_ne.image _) ?_
    rintro _ ⟨ω, hω, rfl⟩
    have hp := (abs_lt.mp (hPt ω hω)).2
    have hsup := norm_convFactor_pow_le_supConvFactorPow hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt θ hn₁ hn₂
      k hr₀ hω
    change g (r₀, ω) ≤ _ at hsup
    linarith
  have hLe2 : supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r₀ ≤
      supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r + ε / 2 := by
    refine csSup_le (hIcc_ne.image _) ?_
    rintro _ ⟨ω, hω, rfl⟩
    have hp := (abs_lt.mp (hPt ω hω)).1
    have hsup := norm_convFactor_pow_le_supConvFactorPow hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt θ hn₁ hn₂
      k hr hω
    change g (r, ω) ≤ _ at hsup
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Corollary 1** (`\label{cor:independentTEst}`, `\eqref{eq:independentTEst}`):
setting $r = 0$ yields the $T$-independent linear bound
$\|\mathbf{h}^k\|_2 \le \sup_{\omega \in [-\pi, \pi]} |\hat{\rho}_{FD}^{IE}(i\omega)|^k
\|\mathbf{h}^0\|_2$. -/
theorem norm_dnwrFDErrorIter_le_r_zero {α₁ α₂ lam₁ lam₂ a b Δt : ℝ} {n₁ n₂ : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hΔt : 0 < Δt) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (θ : ℝ) (N : ℕ) (h₀ : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    ‖dnwrFDErrorIter α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ k‖ ≤
      supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k 0 * ‖h₀‖ := by
  let T : ℝ := (N : ℝ) * Δt
  have hCont := (continuousOn_supConvFactorPow hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt θ hn₁ hn₂ k 0
    le_rfl).mono (Set.Ioi_subset_Ici le_rfl)
  have hExpCont : ContinuousWithinAt (fun r : ℝ ↦ Real.exp (r * T)) (Set.Ioi 0) 0 :=
    (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (r * T)).continuousWithinAt
  have hRhsLim : Tendsto (fun r : ℝ ↦
      Real.exp (r * T) * supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r * ‖h₀‖)
      (𝓝[>] 0) (𝓝 (supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k 0 * ‖h₀‖)) := by
    have h1 := (hExpCont.tendsto.mul hCont.tendsto).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ ‖h₀‖) (𝓝[>] 0) (𝓝 ‖h₀‖))
    simpa only [zero_mul, Real.exp_zero, one_mul] using h1
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hRhsLim ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact norm_dnwrFDErrorIter_le_of_pos hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt hr hn₁ hn₂ θ N le_rfl h₀ k

end ErrorBounds

/-! ### 3. Remarks 1 and 3 and Joint Intended-Domain Non-Vacuity -/

section RemarksAndWitness

/-- **Remark 1** (`\label{rem:Tintuition}`, `\eqref{def:supWfunc}`):
if $F_{FD}^{IE}(r) \ge m > 0$ at a weight $r > 0$, then for $T > \log(F_{FD}^{IE}(0) / m) / r$ the
exponential factor $e^{rT} F_{FD}^{IE}(r)$ strictly exceeds the $r = 0$ value $F_{FD}^{IE}(0)$. -/
theorem exp_mul_supFreqConvFactor_gt_zero_of_large_T {α₁ α₂ lam₁ lam₂ a b Δt θ r m T : ℝ}
    {n₁ n₂ : ℕ} (hr : 0 < r) (hm : 0 < m)
    (hLow : m ≤ supFreqConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ r)
    (hT : Real.log (supFreqConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ 0 / m) / r < T) :
    supFreqConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ 0 <
      Real.exp (r * T) * supFreqConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ r := by
  have hLogLt : Real.log (supFreqConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ 0 / m) < r * T := by
    rw [div_lt_iff₀ hr] at hT; linarith
  by_cases h0Pos : 0 < supFreqConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ 0
  · have hDivLt : supFreqConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ 0 / m < Real.exp (r * T) :=
      (Real.log_lt_iff_lt_exp (div_pos h0Pos hm)).mp hLogLt
    have hMulLt : supFreqConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ 0 < Real.exp (r * T) * m := by
      rw [div_lt_iff₀ hm] at hDivLt; linarith
    exact lt_of_lt_of_le hMulLt (mul_le_mul_of_nonneg_left hLow (Real.exp_pos _).le)
  · have h0Le : supFreqConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ 0 ≤ 0 :=
      le_of_not_gt h0Pos
    exact lt_of_le_of_lt h0Le (mul_pos (Real.exp_pos _) (lt_of_lt_of_le hm hLow))

/-- **Remark 3** (`\label{rem:large}`, `\eqref{eq:approx}`):
as $\Delta t \to 0^+$, the Nyquist frequency $\omega = \pi$ forces the finite-horizon minimax
prefactor $\inf_{r > 0} e^{rT} \sup_{\omega \in [-\pi, \pi]}
|\hat{\rho}_{FD}^{IE}(r\Delta t + i\omega)|^k$ to remain arbitrarily close to or above the
small-CFL asymptotic factor
$|1 - \theta - \theta \frac{\alpha_1 \Delta x_1}{\alpha_2 \Delta x_2}|^k$. -/
theorem eventually_sInf_exp_mul_supConvFactorPow_gt_sub {α₁ α₂ lam₁ lam₂ a b T : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T) (θ : ℝ) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Δt : ℝ in 𝓝[>] 0,
      |1 - θ - θ * (α₁ * (a / (n₁ : ℝ))) / (α₂ * (b / (n₂ : ℝ)))| ^ k - ε <
        sInf ((fun r : ℝ ↦
            Real.exp (r * T) * supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r) ''
          Set.Ioi 0) := by
  let cSmall : ℝ := |1 - θ - θ * (α₁ * (a / (n₁ : ℝ))) / (α₂ * (b / (n₂ : ℝ)))|
  have hContPow : Continuous (fun z : ℂ ↦ ‖z‖ ^ k) := continuous_norm.pow k
  have hContAt := hContPow.continuousAt
    (x := ((1 - θ - θ * (α₁ * (a / (n₁ : ℝ))) / (α₂ * (b / (n₂ : ℝ))) : ℝ) : ℂ))
  rw [Metric.continuousAt_iff] at hContAt
  obtain ⟨δ, hδ, hBall⟩ := hContAt (ε / 2) (half_pos hε)
  have hUnif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_dnwrFDConvFactor_pi_dt_nhdsGT_zero θ hα₁ hα₂ hlam₁ hlam₂ ha hb hn₁ hn₂)
    δ hδ
  filter_upwards [self_mem_nhdsWithin, hUnif] with Δt (hΔt : 0 < Δt) hΔt_unif
  set S : Set ℝ := (fun r : ℝ ↦
      Real.exp (r * T) * supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r) '' Set.Ioi 0
  have hS_ne : S.Nonempty := ⟨_, 1, zero_lt_one, rfl⟩
  have hPiMem : Real.pi ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hLower : cSmall ^ k - ε / 2 ≤ sInf S := by
    refine le_csInf hS_ne ?_
    rintro _ ⟨r, hr : 0 < r, rfl⟩
    have hd := hΔt_unif r hr.le
    rw [dist_comm] at hd
    have hp := hBall hd
    rw [Real.dist_eq, Complex.norm_real, Real.norm_eq_abs] at hp
    have hPowGe : cSmall ^ k - ε / 2 ≤
        ‖dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂
          (((r * Δt : ℝ) : ℂ) + Complex.I * (Real.pi : ℂ))‖ ^ k := by
      dsimp [cSmall]; linarith [(abs_lt.mp hp).1]
    have hSupGe := le_trans hPowGe
      (norm_convFactor_pow_le_supConvFactorPow hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt θ hn₁ hn₂ k hr.le
        hPiMem)
    have hExpGe : 1 ≤ Real.exp (r * T) := Real.one_le_exp (mul_nonneg hr.le hT)
    calc cSmall ^ k - ε / 2 ≤
          1 * supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r := by linarith
      _ ≤ Real.exp (r * T) * supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ k r :=
          mul_le_mul_of_nonneg_right hExpGe
            (supConvFactorPow_nonneg hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt θ hn₁ hn₂ k hr.le)
  linarith

/-- Joint intended-domain non-vacuity witness: on a non-degenerate heterogeneous two-domain grid
(`α₁ = 4, α₂ = 1, λ₁ = 1, λ₂ = 2, a = 1, b = 3/2, n₁ = 2, n₂ = 3, N = 2, Δt = 1/2, T = 1`) with
optimal relaxation `θ* ∈ (0, 1)` and nonzero initial error `h₀ ≠ 0`, all hypotheses of Theorem 1
and Corollary 1 hold jointly with strictly positive initial norm. -/
theorem joint_intended_domain_nonvacuity :
    let α₁ : ℝ := 4
    let α₂ : ℝ := 1
    let lam₁ : ℝ := 1
    let lam₂ : ℝ := 2
    let a : ℝ := 1
    let b : ℝ := 3 / 2
    let n₁ : ℕ := 2
    let n₂ : ℕ := 3
    let N : ℕ := 2
    let Δt : ℝ := 1 / 2
    let T : ℝ := 1
    let θ : ℝ := optimalRelaxationParam α₁ α₂ lam₁ lam₂
    let h₀ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 ![1, 1 / 2]
    0 < α₁ ∧ 0 < α₂ ∧ 0 < lam₁ ∧ 0 < lam₂ ∧ 0 < a ∧ 0 < b ∧ 0 < Δt ∧
      1 ≤ n₁ ∧ 1 ≤ n₂ ∧ (N : ℝ) * Δt ≤ T ∧
      α₁ ≠ α₂ ∧ lam₁ ≠ lam₂ ∧ a ≠ b ∧ n₁ ≠ n₂ ∧
      θ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < ‖h₀‖ ∧
      ‖dnwrFDErrorIter α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ 1‖ ≤
        sInf ((fun r : ℝ ↦
            Real.exp (r * T) * supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ 1 r) ''
          Set.Ioi 0) * ‖h₀‖ ∧
      ‖dnwrFDErrorIter α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ N h₀ 1‖ ≤
        supConvFactorPow α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ 1 0 * ‖h₀‖ := by
  intro α₁ α₂ lam₁ lam₂ a b n₁ n₂ N Δt T θ h₀
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 :=
    optimalRelaxationParam_mem_Ioo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hh0_ne : h₀ ≠ 0 := by
    intro h
    have h0 := congr_fun (congrArg WithLp.ofLp h) 0
    simp [h₀] at h0
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num,
    by omega, hθ, norm_pos_iff.mpr hh0_ne, ?_, ?_⟩
  · exact norm_dnwrFDErrorIter_le_sInf (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) θ N (by norm_num) h₀ 1
  · exact norm_dnwrFDErrorIter_le_r_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) θ N h₀ 1

end RemarksAndWitness

end Papers.arxiv_2610_01475

end
