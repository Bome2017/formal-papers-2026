module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Xing, Mengru Wu, Yi Zhang, Guanghui
   Zhang, Jun Gao, Weibing Zhao, Xuhui Zhang, Jinke Ren, Shuguang Cui, "Annotation-Free Indoor
   Radio Mapping via Physics-Informed Trajectory Inference", arXiv:2605.11037 (v1),
   https://arxiv.org/abs/2605.11037. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11037.SpatialContinuity
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Proposition 1: Local PADP Continuity and Pairwise Surrogate Expectation

This module formalizes Proposition 1 (`prop:local-continuity`) and the pairwise PADP surrogate
expectation from Section III-A of `arXiv:2605.11037v1`:
- entrywise and Frobenius-norm Lipschitz continuity of the Equation (2) dominant multipath
  channel matrix `H_q^{\mathrm{dom}}(x)` (`norm_noiselessSubcarrierChannel_sub_le`,
  `frobenius_norm_noiselessChannelMatrix_sub_le`, `dominantChannelMap`);
- oracle-free proofs of Proposition 1 directly on Equation (2) (`local_padp_continuity`), for
  general locally Lipschitz channels (`local_padp_continuity_unconditional`), and with strictly
  positive lower sensitivity slope `c_{1,q} > 0` under first-order differentiability and Jacobian
  coercivity (`local_padp_continuity_nondegenerate`);
- expected affine surrogate distance (`integral_padpSurrogateObservation`) and an explicit
  Equation (2) MIMO-OFDM non-vacuity witness achieving `0 < c_{1,q}`
  (`intended_domain_local_padp_continuity_pos_c1_nonvacuous`).

## Source correspondence

- Section III-A (`main.tex:398-418`):
  - Dominant multipath channel Lipschitz step -> `norm_noiselessSubcarrierChannel_sub_le`,
    `frobenius_norm_noiselessChannelMatrix_sub_le`, `dominantChannelMap`.
  - Proposition 1 (`prop:local-continuity`, lines 398-415) -> `local_padp_continuity`,
    `local_padp_continuity_unconditional`, `local_padp_continuity_nondegenerate`,
    `intended_domain_local_padp_continuity_pos_c1_nonvacuous`.
  - Local affine surrogate (`main.tex:417`) -> `integral_padpSurrogateObservation`.
-/

public section

namespace Papers.arxiv_2605_11037

open Complex MeasureTheory Matrix
open scoped Real InnerProductSpace ComplexOrder Matrix Matrix.Norms.Frobenius

/-! ### Dominant Multipath Channel Variation and Proposition 1 (`prop:local-continuity`) -/

/-- Entrywise Lipschitz continuity of the noiseless multipath subcarrier channel from Equation (2)
with respect to physical displacement when the `L` dominant path gains `κ`, delays `τ`, and unit
directions `u` vary Lipschitz-smoothly with position (`Proof Sketch of Proposition 1`,
`main.tex:413-415`). -/
theorem norm_noiselessSubcarrierChannel_sub_le {d N_ant L : ℕ}
    {wavelength Δf : ℝ} (hw : 0 < wavelength) (hΔf : 0 ≤ Δf)
    (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d))
    {R_ant : ℝ} (hr : ∀ n, ‖Rq (r n)‖ ≤ R_ant) (hR_ant : 0 ≤ R_ant)
    (κ₁ κ₂ : Fin L → ℂ) (τ₁ τ₂ : Fin L → ℝ)
    (u₁ u₂ : Fin L → EuclideanSpace ℝ (Fin d))
    {Kκ Lκ Lτ Lu dist : ℝ}
    (hKκ : 0 ≤ Kκ)
    (hκ_bound : ∀ ℓ, ‖κ₁ ℓ‖ ≤ Kκ)
    (hκ_lip : ∀ ℓ, ‖κ₁ ℓ - κ₂ ℓ‖ ≤ Lκ * dist)
    (hτ_lip : ∀ ℓ, |τ₁ ℓ - τ₂ ℓ| ≤ Lτ * dist)
    (hu_lip : ∀ ℓ, ‖u₁ ℓ - u₂ ℓ‖ ≤ Lu * dist)
    (m : ℕ) (n : Fin N_ant) :
    ‖noiselessSubcarrierChannel wavelength Δf Rq r κ₁ τ₁ u₁ m n -
        noiselessSubcarrierChannel wavelength Δf Rq r κ₂ τ₂ u₂ m n‖ ≤
      (L : ℝ) * (Lκ + Kκ * (2 * Real.pi * (m : ℝ) * Δf * Lτ +
        (2 * Real.pi / wavelength) * R_ant * Lu)) * dist := by
  simp only [noiselessSubcarrierChannel_apply]
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ ℓ : Fin L,
      ‖κ₁ ℓ * Complex.exp (↑(-2 * Real.pi * (m : ℝ) * Δf * τ₁ ℓ) * Complex.I) *
          steeringVector wavelength (u₁ ℓ) Rq r n -
        κ₂ ℓ * Complex.exp (↑(-2 * Real.pi * (m : ℝ) * Δf * τ₂ ℓ) * Complex.I) *
          steeringVector wavelength (u₂ ℓ) Rq r n‖ ≤
        (Lκ + Kκ * (2 * Real.pi * (m : ℝ) * Δf * Lτ +
          (2 * Real.pi / wavelength) * R_ant * Lu)) * dist := by
    intro ℓ
    set e₁ := Complex.exp (↑(-2 * Real.pi * (m : ℝ) * Δf * τ₁ ℓ) * Complex.I)
    set e₂ := Complex.exp (↑(-2 * Real.pi * (m : ℝ) * Δf * τ₂ ℓ) * Complex.I)
    set a₁ := steeringVector wavelength (u₁ ℓ) Rq r n
    set a₂ := steeringVector wavelength (u₂ ℓ) Rq r n
    have he₁ : ‖e₁‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have he₂ : ‖e₂‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have ha₂ : ‖a₂‖ = 1 := norm_steeringVector_apply _ _ _ _ _
    have hsplit :
        κ₁ ℓ * e₁ * a₁ - κ₂ ℓ * e₂ * a₂ =
          (κ₁ ℓ - κ₂ ℓ) * e₂ * a₂ + κ₁ ℓ * (e₁ - e₂) * a₂ + κ₁ ℓ * e₁ * (a₁ - a₂) := by
      ring
    rw [hsplit]
    have h123 :
        ‖(κ₁ ℓ - κ₂ ℓ) * e₂ * a₂ + κ₁ ℓ * (e₁ - e₂) * a₂ + κ₁ ℓ * e₁ * (a₁ - a₂)‖ ≤
          ‖(κ₁ ℓ - κ₂ ℓ) * e₂ * a₂‖ + ‖κ₁ ℓ * (e₁ - e₂) * a₂‖ +
            ‖κ₁ ℓ * e₁ * (a₁ - a₂)‖ := by
      refine (norm_add_le _ _).trans ?_
      gcongr
      exact norm_add_le _ _
    refine h123.trans ?_
    simp only [norm_mul, he₁, he₂, ha₂, mul_one]
    have he_diff : ‖e₁ - e₂‖ ≤ 2 * Real.pi * (m : ℝ) * Δf * Lτ * dist := by
      refine (norm_exp_ofReal_mul_I_sub_le _ _).trans ?_
      have hsub :
          -2 * Real.pi * (m : ℝ) * Δf * τ₁ ℓ - (-2 * Real.pi * (m : ℝ) * Δf * τ₂ ℓ) =
            -(2 * Real.pi * (m : ℝ) * Δf) * (τ₁ ℓ - τ₂ ℓ) := by ring
      rw [hsub, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      calc
        2 * Real.pi * (m : ℝ) * Δf * |τ₁ ℓ - τ₂ ℓ| ≤
            (2 * Real.pi * (m : ℝ) * Δf) * (Lτ * dist) :=
          mul_le_mul_of_nonneg_left (hτ_lip ℓ) (by positivity)
        _ = 2 * Real.pi * (m : ℝ) * Δf * Lτ * dist := by ring
    have ha_diff : ‖a₁ - a₂‖ ≤ (2 * Real.pi / wavelength) * R_ant * Lu * dist := by
      refine (norm_steeringVector_sub_le hw (u₁ ℓ) (u₂ ℓ) Rq r n).trans ?_
      have hpos : 0 ≤ 2 * Real.pi / wavelength := div_nonneg (by positivity) (le_of_lt hw)
      calc
        (2 * Real.pi / wavelength) * ‖Rq (r n)‖ * ‖u₁ ℓ - u₂ ℓ‖ ≤
            (2 * Real.pi / wavelength) * R_ant * (Lu * dist) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hr n) hpos) (hu_lip ℓ)
            (norm_nonneg _) (mul_nonneg hpos hR_ant)
        _ = (2 * Real.pi / wavelength) * R_ant * Lu * dist := by ring
    have hterm2 : ‖κ₁ ℓ‖ * ‖e₁ - e₂‖ ≤ Kκ * (2 * Real.pi * (m : ℝ) * Δf * Lτ * dist) :=
      mul_le_mul (hκ_bound ℓ) he_diff (norm_nonneg _) hKκ
    have hterm3 : ‖κ₁ ℓ‖ * ‖a₁ - a₂‖ ≤ Kκ * ((2 * Real.pi / wavelength) * R_ant * Lu * dist) :=
      mul_le_mul (hκ_bound ℓ) ha_diff (norm_nonneg _) hKκ
    linarith [hκ_lip ℓ]
  calc
    (∑ ℓ : Fin L,
        ‖κ₁ ℓ * Complex.exp (↑(-2 * Real.pi * (m : ℝ) * Δf * τ₁ ℓ) * Complex.I) *
            steeringVector wavelength (u₁ ℓ) Rq r n -
          κ₂ ℓ * Complex.exp (↑(-2 * Real.pi * (m : ℝ) * Δf * τ₂ ℓ) * Complex.I) *
            steeringVector wavelength (u₂ ℓ) Rq r n‖) ≤
        ∑ _ℓ : Fin L, (Lκ + Kκ * (2 * Real.pi * (m : ℝ) * Δf * Lτ +
          (2 * Real.pi / wavelength) * R_ant * Lu)) * dist :=
      Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ
    _ = (L : ℝ) * (Lκ + Kκ * (2 * Real.pi * (m : ℝ) * Δf * Lτ +
          (2 * Real.pi / wavelength) * R_ant * Lu)) * dist := by
      simp [mul_assoc]

/-- Frobenius-norm Lipschitz continuity of the stacked noiseless dominant multipath channel matrix
`H_q^{\mathrm{dom}}` from Equation (2) under smooth multipath parameter variation
(`Proof Sketch of Proposition 1`, `main.tex:413-415`). -/
theorem frobenius_norm_noiselessChannelMatrix_sub_le {d N_ant N_sub L : ℕ}
    {wavelength Δf : ℝ} (hw : 0 < wavelength) (hΔf : 0 ≤ Δf)
    (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d))
    {R_ant : ℝ} (hr : ∀ n, ‖Rq (r n)‖ ≤ R_ant) (hR_ant : 0 ≤ R_ant)
    (κ₁ κ₂ : Fin L → ℂ) (τ₁ τ₂ : Fin L → ℝ)
    (u₁ u₂ : Fin L → EuclideanSpace ℝ (Fin d))
    {Kκ Lκ Lτ Lu dist : ℝ}
    (hKκ : 0 ≤ Kκ) (hLκ : 0 ≤ Lκ) (hLτ : 0 ≤ Lτ) (hLu : 0 ≤ Lu) (hdist : 0 ≤ dist)
    (hκ_bound : ∀ ℓ, ‖κ₁ ℓ‖ ≤ Kκ)
    (hκ_lip : ∀ ℓ, ‖κ₁ ℓ - κ₂ ℓ‖ ≤ Lκ * dist)
    (hτ_lip : ∀ ℓ, |τ₁ ℓ - τ₂ ℓ| ≤ Lτ * dist)
    (hu_lip : ∀ ℓ, ‖u₁ ℓ - u₂ ℓ‖ ≤ Lu * dist) :
    ‖noiselessChannelMatrix (N_sub := N_sub) wavelength Δf Rq r κ₁ τ₁ u₁ -
        noiselessChannelMatrix (N_sub := N_sub) wavelength Δf Rq r κ₂ τ₂ u₂‖ ≤
      Real.sqrt ((N_ant : ℝ) * (N_sub : ℝ)) * (L : ℝ) *
        (Lκ + Kκ * (2 * Real.pi * (N_sub : ℝ) * Δf * Lτ +
          (2 * Real.pi / wavelength) * R_ant * Lu)) * dist := by
  set C := (L : ℝ) * (Lκ + Kκ * (2 * Real.pi * (N_sub : ℝ) * Δf * Lτ +
    (2 * Real.pi / wavelength) * R_ant * Lu))
  have hC : 0 ≤ C := by
    dsimp [C]
    have hpos : 0 ≤ 2 * Real.pi / wavelength := div_nonneg (by positivity) (le_of_lt hw)
    positivity
  have hentry : ∀ (n : Fin N_ant) (m : Fin N_sub),
      ‖(noiselessChannelMatrix (N_sub := N_sub) wavelength Δf Rq r κ₁ τ₁ u₁ -
          noiselessChannelMatrix (N_sub := N_sub) wavelength Δf Rq r κ₂ τ₂ u₂) n m‖ ^ 2 ≤
        (C * dist) ^ 2 := by
    intro n m
    have hle :
        ‖(noiselessChannelMatrix (N_sub := N_sub) wavelength Δf Rq r κ₁ τ₁ u₁ -
            noiselessChannelMatrix (N_sub := N_sub) wavelength Δf Rq r κ₂ τ₂ u₂) n m‖ ≤
          C * dist := by
      refine (norm_noiselessSubcarrierChannel_sub_le hw hΔf Rq r hr hR_ant
        κ₁ κ₂ τ₁ τ₂ u₁ u₂ hKκ hκ_bound hκ_lip hτ_lip hu_lip (m : ℕ) n).trans ?_
      dsimp [C]
      have hm : ((m : ℕ) : ℝ) ≤ (N_sub : ℝ) := Nat.cast_le.mpr (le_of_lt m.isLt)
      gcongr
    have hmul := mul_le_mul hle hle (norm_nonneg _) (mul_nonneg hC hdist)
    linarith
  rw [frobenius_norm_eq_sqrt_sum]
  have hsum :
      (∑ n : Fin N_ant, ∑ m : Fin N_sub,
        ‖(noiselessChannelMatrix (N_sub := N_sub) wavelength Δf Rq r κ₁ τ₁ u₁ -
            noiselessChannelMatrix (N_sub := N_sub) wavelength Δf Rq r κ₂ τ₂ u₂) n m‖ ^ 2) ≤
        ((N_ant : ℝ) * (N_sub : ℝ)) * (C * dist) ^ 2 := by
    calc
      (∑ n : Fin N_ant, ∑ m : Fin N_sub,
          ‖(noiselessChannelMatrix (N_sub := N_sub) wavelength Δf Rq r κ₁ τ₁ u₁ -
              noiselessChannelMatrix (N_sub := N_sub) wavelength Δf Rq r κ₂ τ₂ u₂) n m‖ ^ 2) ≤
          ∑ _n : Fin N_ant, ∑ _m : Fin N_sub, (C * dist) ^ 2 :=
        Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun m _ ↦ hentry n m
      _ = ((N_ant : ℝ) * (N_sub : ℝ)) * (C * dist) ^ 2 := by
        simp [mul_assoc]
  calc
    Real.sqrt (∑ n : Fin N_ant, ∑ m : Fin N_sub,
        ‖(noiselessChannelMatrix (N_sub := N_sub) wavelength Δf Rq r κ₁ τ₁ u₁ -
            noiselessChannelMatrix (N_sub := N_sub) wavelength Δf Rq r κ₂ τ₂ u₂) n m‖ ^ 2) ≤
        Real.sqrt (((N_ant : ℝ) * (N_sub : ℝ)) * (C * dist) ^ 2) :=
      Real.sqrt_le_sqrt hsum
    _ = Real.sqrt ((N_ant : ℝ) * (N_sub : ℝ)) * (L : ℝ) *
          (Lκ + Kκ * (2 * Real.pi * (N_sub : ℝ) * Δf * Lτ +
            (2 * Real.pi / wavelength) * R_ant * Lu)) * dist := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg hC hdist)]
      dsimp [C]
      ring

/-- Position-dependent Equation (2) dominant multipath channel matrix `H_q^{\mathrm{dom}}(x)`
evaluated along locally stable path-gain, delay, and direction functions `κ, τ, u`. -/
@[expose] noncomputable def dominantChannelMap {d N_ant N_sub L : ℕ} (wavelength Δf : ℝ)
    (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d))
    (κ : EuclideanSpace ℝ (Fin 2) → Fin L → ℂ)
    (τ : EuclideanSpace ℝ (Fin 2) → Fin L → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → Fin L → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin N_ant) (Fin N_sub) ℂ :=
  noiselessChannelMatrix wavelength Δf Rq r (κ x) (τ x) (u x)

lemma dominantChannelMap_def {d N_ant N_sub L : ℕ} (wavelength Δf : ℝ)
    (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d))
    (κ : EuclideanSpace ℝ (Fin 2) → Fin L → ℂ)
    (τ : EuclideanSpace ℝ (Fin 2) → Fin L → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → Fin L → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin 2)) :
    dominantChannelMap (N_sub := N_sub) wavelength Δf Rq r κ τ u x =
      noiselessChannelMatrix wavelength Δf Rq r (κ x) (τ x) (u x) :=
  rfl

private lemma integral_padp_sandwich {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N_ant N_a N_sub : ℕ}
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ)
    {εH Ldom νbar : ℝ} (hε : 0 < εH) (hLdom : 0 ≤ Ldom) (hνbar : 0 ≤ νbar)
    (U : Set (EuclideanSpace ℝ (Fin 2))) (ρ : ℝ)
    (Hdom : EuclideanSpace ℝ (Fin 2) → Matrix (Fin N_ant) (Fin N_sub) ℂ)
    (Noise : EuclideanSpace ℝ (Fin 2) → Ω → Matrix (Fin N_ant) (Fin N_sub) ℂ)
    (hLip_dom : ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖x₁ - x₂‖ < ρ →
      ‖Hdom x₁ - Hdom x₂‖ ≤ Ldom * ‖x₁ - x₂‖)
    (hInt_padp : ∀ x₁ ∈ U, ∀ x₂ ∈ U,
      Integrable (fun ω ↦ padpDistance Aq F εH (Hdom x₁ + Noise x₁ ω) (Hdom x₂ + Noise x₂ ω)) μ)
    (hInt_noise : ∀ x ∈ U, Integrable (fun ω ↦ ‖Noise x ω‖) μ)
    (hNoise_bound : ∀ x ∈ U, (∫ ω, ‖Noise x ω‖ ∂μ) ≤ νbar)
    {c₁ c₂ b_dom : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : padpLipschitzConst Aq F εH * Ldom < c₂)
    (hb_dom : 0 ≤ b_dom)
    (hdom_lb : ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖x₁ - x₂‖ < ρ →
      c₁ * ‖x₁ - x₂‖ - b_dom ≤ padpDistance Aq F εH (Hdom x₁) (Hdom x₂)) :
    ∃ (c₁' c₂' b : ℝ), 0 ≤ c₁' ∧ c₁' = c₁ ∧ 0 < c₂' ∧ c₂' = c₂ ∧ 0 ≤ b ∧
      b = b_dom + 2 * padpLipschitzConst Aq F εH * νbar ∧
      ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖x₁ - x₂‖ < ρ →
        c₁' * ‖x₁ - x₂‖ - b ≤
          (∫ ω, padpDistance Aq F εH (Hdom x₁ + Noise x₁ ω) (Hdom x₂ + Noise x₂ ω) ∂μ) ∧
        (∫ ω, padpDistance Aq F εH (Hdom x₁ + Noise x₁ ω) (Hdom x₂ + Noise x₂ ω) ∂μ) ≤
          c₂' * ‖x₁ - x₂‖ + b := by
  let Lpadp := padpLipschitzConst Aq F εH
  have hLpadp : 0 ≤ Lpadp := padpLipschitzConst_nonneg Aq F hε
  have hc2_pos : 0 < c₂ := lt_of_le_of_lt (mul_nonneg hLpadp hLdom) hc₂
  refine ⟨c₁, c₂, b_dom + 2 * Lpadp * νbar, hc₁, rfl, hc2_pos, rfl, by positivity, rfl, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hρ
  have hdom_upper : padpDistance Aq F εH (Hdom x₁) (Hdom x₂) ≤ c₂ * ‖x₁ - x₂‖ := by
    calc
      padpDistance Aq F εH (Hdom x₁) (Hdom x₂) ≤ Lpadp * ‖Hdom x₁ - Hdom x₂‖ :=
        padpDistance_le_lipschitz Aq F hε (Hdom x₁) (Hdom x₂)
      _ ≤ Lpadp * (Ldom * ‖x₁ - x₂‖) :=
        mul_le_mul_of_nonneg_left (hLip_dom x₁ hx₁ x₂ hx₂ hρ) hLpadp
      _ ≤ c₂ * ‖x₁ - x₂‖ := by
        nlinarith [norm_nonneg (x₁ - x₂)]
  have hdom_lower := hdom_lb x₁ hx₁ x₂ hx₂ hρ
  have hpt_upper : ∀ ω,
      padpDistance Aq F εH (Hdom x₁ + Noise x₁ ω) (Hdom x₂ + Noise x₂ ω) ≤
        padpDistance Aq F εH (Hdom x₁) (Hdom x₂) +
          Lpadp * (‖Noise x₁ ω‖ + ‖Noise x₂ ω‖) := fun ω ↦ by
    have habs := abs_padpDistance_add_noise_sub_le Aq F hε
      (Hdom x₁) (Hdom x₂) (Noise x₁ ω) (Noise x₂ ω)
    linarith [(abs_le.mp habs).2]
  have hpt_lower : ∀ ω,
      padpDistance Aq F εH (Hdom x₁) (Hdom x₂) -
          Lpadp * (‖Noise x₁ ω‖ + ‖Noise x₂ ω‖) ≤
        padpDistance Aq F εH (Hdom x₁ + Noise x₁ ω) (Hdom x₂ + Noise x₂ ω) := fun ω ↦ by
    have habs := abs_padpDistance_add_noise_sub_le Aq F hε
      (Hdom x₁) (Hdom x₂) (Noise x₁ ω) (Noise x₂ ω)
    linarith [(abs_le.mp habs).1]
  have hInt_err :
      Integrable (fun ω ↦ Lpadp * (‖Noise x₁ ω‖ + ‖Noise x₂ ω‖)) μ :=
    ((hInt_noise x₁ hx₁).add (hInt_noise x₂ hx₂)).const_mul Lpadp
  have herr_bound :
      (∫ ω, Lpadp * (‖Noise x₁ ω‖ + ‖Noise x₂ ω‖) ∂μ) ≤ 2 * Lpadp * νbar := by
    rw [integral_const_mul, integral_add (hInt_noise x₁ hx₁) (hInt_noise x₂ hx₂)]
    have h1 := hNoise_bound x₁ hx₁
    have h2 := hNoise_bound x₂ hx₂
    nlinarith
  constructor
  · have hInt_sub : Integrable
        (fun ω ↦ padpDistance Aq F εH (Hdom x₁) (Hdom x₂) -
          Lpadp * (‖Noise x₁ ω‖ + ‖Noise x₂ ω‖)) μ :=
      (integrable_const _).sub hInt_err
    have hint_le := integral_mono hInt_sub (hInt_padp x₁ hx₁ x₂ hx₂) hpt_lower
    rw [integral_sub (integrable_const _) hInt_err, integral_const, probReal_univ, one_smul]
      at hint_le
    linarith
  · have hInt_add : Integrable
        (fun ω ↦ padpDistance Aq F εH (Hdom x₁) (Hdom x₂) +
          Lpadp * (‖Noise x₁ ω‖ + ‖Noise x₂ ω‖)) μ :=
      (integrable_const _).add hInt_err
    have hint_le := integral_mono (hInt_padp x₁ hx₁ x₂ hx₂) hInt_add hpt_upper
    rw [integral_add (integrable_const _) hInt_err, integral_const, probReal_univ, one_smul]
      at hint_le
    linarith

/-- **Proposition 1 (`prop:local-continuity`, Local PADP Continuity, Equation (2) form,
`main.tex:398-415`)**:
On a neighborhood `U ⊆ ℝ^2`, suppose the `L` dominant multipath components of Equation (2) vary
Lipschitz-smoothly (`κ, τ, u` bounded/Lipschitz on `U`) and the additive measurement noise plus
unmodeled multipath residual `Noise(x, ω)` has expected Frobenius norm bounded by `ν̄ ≥ 0`.
Then unconditionally (without any oracle lower-bound hypothesis) there exist constants `c₁ ≥ 0`,
`c₂ > 0`, and `b ≥ 0` such that for all `x₁, x₂ ∈ U` with `‖x₁ - x₂‖ < ρ`:
`c₁ ‖x₁ - x₂‖ - b ≤ 𝔼[D(H_q(x₁), H_q(x₂))] ≤ c₂ ‖x₁ - x₂‖ + b`. -/
theorem local_padp_continuity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d N_ant N_a N_sub L : ℕ}
    {wavelength Δf : ℝ} (hw : 0 < wavelength) (hΔf : 0 ≤ Δf)
    (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d))
    {R_ant : ℝ} (hr : ∀ n, ‖Rq (r n)‖ ≤ R_ant) (hR_ant : 0 ≤ R_ant)
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ)
    {εH : ℝ} (hε : 0 < εH)
    (U : Set (EuclideanSpace ℝ (Fin 2))) (ρ : ℝ)
    (κ : EuclideanSpace ℝ (Fin 2) → Fin L → ℂ)
    (τ : EuclideanSpace ℝ (Fin 2) → Fin L → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → Fin L → EuclideanSpace ℝ (Fin d))
    (Noise : EuclideanSpace ℝ (Fin 2) → Ω → Matrix (Fin N_ant) (Fin N_sub) ℂ)
    {Kκ Lκ Lτ Lu νbar : ℝ}
    (hKκ : 0 ≤ Kκ) (hLκ : 0 ≤ Lκ) (hLτ : 0 ≤ Lτ) (hLu : 0 ≤ Lu) (hνbar : 0 ≤ νbar)
    (hκ_bound : ∀ x ∈ U, ∀ ℓ, ‖κ x ℓ‖ ≤ Kκ)
    (hκ_lip : ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖x₁ - x₂‖ < ρ → ∀ ℓ, ‖κ x₁ ℓ - κ x₂ ℓ‖ ≤ Lκ * ‖x₁ - x₂‖)
    (hτ_lip : ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖x₁ - x₂‖ < ρ → ∀ ℓ, |τ x₁ ℓ - τ x₂ ℓ| ≤ Lτ * ‖x₁ - x₂‖)
    (hu_lip : ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖x₁ - x₂‖ < ρ → ∀ ℓ, ‖u x₁ ℓ - u x₂ ℓ‖ ≤ Lu * ‖x₁ - x₂‖)
    (hInt_padp : ∀ x₁ ∈ U, ∀ x₂ ∈ U,
      Integrable (fun ω ↦ padpDistance Aq F εH
        (dominantChannelMap wavelength Δf Rq r κ τ u x₁ + Noise x₁ ω)
        (dominantChannelMap wavelength Δf Rq r κ τ u x₂ + Noise x₂ ω)) μ)
    (hInt_noise : ∀ x ∈ U, Integrable (fun ω ↦ ‖Noise x ω‖) μ)
    (hNoise_bound : ∀ x ∈ U, (∫ ω, ‖Noise x ω‖ ∂μ) ≤ νbar) :
    ∃ (c₁ c₂ b : ℝ), 0 ≤ c₁ ∧ 0 < c₂ ∧ 0 ≤ b ∧
      b ≤ 2 * padpLipschitzConst Aq F εH * νbar ∧
      ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖x₁ - x₂‖ < ρ →
        c₁ * ‖x₁ - x₂‖ - b ≤
          (∫ ω, padpDistance Aq F εH
            (dominantChannelMap wavelength Δf Rq r κ τ u x₁ + Noise x₁ ω)
            (dominantChannelMap wavelength Δf Rq r κ τ u x₂ + Noise x₂ ω) ∂μ) ∧
        (∫ ω, padpDistance Aq F εH
          (dominantChannelMap wavelength Δf Rq r κ τ u x₁ + Noise x₁ ω)
          (dominantChannelMap wavelength Δf Rq r κ τ u x₂ + Noise x₂ ω) ∂μ) ≤
          c₂ * ‖x₁ - x₂‖ + b := by
  let Hdom := dominantChannelMap (N_sub := N_sub) wavelength Δf Rq r κ τ u
  let Ldom : ℝ := Real.sqrt ((N_ant : ℝ) * (N_sub : ℝ)) * (L : ℝ) *
    (Lκ + Kκ * (2 * Real.pi * (N_sub : ℝ) * Δf * Lτ + (2 * Real.pi / wavelength) * R_ant * Lu))
  have hLdom : 0 ≤ Ldom := by
    have hpos : 0 ≤ 2 * Real.pi / wavelength := div_nonneg (by positivity) (le_of_lt hw)
    positivity
  have hLip : ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖x₁ - x₂‖ < ρ → ‖Hdom x₁ - Hdom x₂‖ ≤ Ldom * ‖x₁ - x₂‖ :=
    fun x₁ hx₁ x₂ hx₂ hρ ↦ frobenius_norm_noiselessChannelMatrix_sub_le hw hΔf Rq r hr hR_ant
      (κ x₁) (κ x₂) (τ x₁) (τ x₂) (u x₁) (u x₂) hKκ hLκ hLτ hLu (norm_nonneg _)
      (hκ_bound x₁ hx₁) (hκ_lip x₁ hx₁ x₂ hx₂ hρ) (hτ_lip x₁ hx₁ x₂ hx₂ hρ)
      (hu_lip x₁ hx₁ x₂ hx₂ hρ)
  obtain ⟨c₁, c₂, b, hc₁, _, hc₂, _, hb, hb_eq, hbound⟩ :=
    integral_padp_sandwich μ Aq F hε hLdom hνbar U ρ
      Hdom Noise hLip hInt_padp hInt_noise hNoise_bound
      (c₁ := 0) (c₂ := padpLipschitzConst Aq F εH * Ldom + 1) (b_dom := 0)
      le_rfl (by linarith) le_rfl (fun x₁ _ x₂ _ _ ↦ by
        simpa using padpDistance_nonneg Aq F εH (Hdom x₁) (Hdom x₂))
  exact ⟨c₁, c₂, b, hc₁, hc₂, hb, by simp [hb_eq], hbound⟩

/-- General unconditional form of Proposition 1 (`c_{1,q} = 0`) for any locally Lipschitz channel
map `Hdom` without any lower-bound hypothesis. -/
theorem local_padp_continuity_unconditional {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N_ant N_a N_sub : ℕ}
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ)
    {εH : ℝ} (hε : 0 < εH)
    (U : Set (EuclideanSpace ℝ (Fin 2))) (ρ : ℝ)
    (Hdom : EuclideanSpace ℝ (Fin 2) → Matrix (Fin N_ant) (Fin N_sub) ℂ)
    (Noise : EuclideanSpace ℝ (Fin 2) → Ω → Matrix (Fin N_ant) (Fin N_sub) ℂ)
    {Ldom νbar : ℝ} (hLdom : 0 ≤ Ldom) (hνbar : 0 ≤ νbar)
    (hLip_dom : ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖x₁ - x₂‖ < ρ →
      ‖Hdom x₁ - Hdom x₂‖ ≤ Ldom * ‖x₁ - x₂‖)
    (hInt_padp : ∀ x₁ ∈ U, ∀ x₂ ∈ U,
      Integrable (fun ω ↦ padpDistance Aq F εH (Hdom x₁ + Noise x₁ ω) (Hdom x₂ + Noise x₂ ω)) μ)
    (hInt_noise : ∀ x ∈ U, Integrable (fun ω ↦ ‖Noise x ω‖) μ)
    (hNoise_bound : ∀ x ∈ U, (∫ ω, ‖Noise x ω‖ ∂μ) ≤ νbar) :
    ∃ (c₁ c₂ b : ℝ), 0 ≤ c₁ ∧ 0 < c₂ ∧ 0 ≤ b ∧
      b ≤ 2 * padpLipschitzConst Aq F εH * νbar ∧
      ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖x₁ - x₂‖ < ρ →
        c₁ * ‖x₁ - x₂‖ - b ≤
          (∫ ω, padpDistance Aq F εH (Hdom x₁ + Noise x₁ ω) (Hdom x₂ + Noise x₂ ω) ∂μ) ∧
        (∫ ω, padpDistance Aq F εH (Hdom x₁ + Noise x₁ ω) (Hdom x₂ + Noise x₂ ω) ∂μ) ≤
          c₂ * ‖x₁ - x₂‖ + b := by
  obtain ⟨c₁, c₂, b, hc₁, _, hc₂, _, hb, hb_eq, hbound⟩ :=
    integral_padp_sandwich μ Aq F hε hLdom hνbar U ρ
      Hdom Noise hLip_dom hInt_padp hInt_noise hNoise_bound
      (c₁ := 0) (c₂ := padpLipschitzConst Aq F εH * Ldom + 1) (b_dom := 0)
      le_rfl (by linarith) le_rfl (fun x₁ _ x₂ _ _ ↦ by
        simpa using padpDistance_nonneg Aq F εH (Hdom x₁) (Hdom x₂))
  exact ⟨c₁, c₂, b, hc₁, hc₂, hb, by simp [hb_eq], hbound⟩

private lemma norm_toLp_prod_sub_eq_frobenius {m n : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin n) ℝ) :
    ‖WithLp.toLp 2 (fun ak : Fin m × Fin n ↦ M₁ ak.1 ak.2) -
        WithLp.toLp 2 (fun ak : Fin m × Fin n ↦ M₂ ak.1 ak.2)‖ = ‖M₁ - M₂‖ := by
  rw [EuclideanSpace.norm_eq, frobenius_norm_eq_sqrt_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  rfl

/-- **Proposition 1 (`prop:local-continuity`, Non-Degenerate Lower-Slope Form,
`main.tex:398-415`)**:
On a convex neighborhood `U ⊆ ℝ^2` (`N_a, N_sub > 0`), suppose the flattened PADP map
`x ↦ P_q(H^{\mathrm{dom}}(x)) ∈ ℝ^{N_a × N_sub}` is Fréchet differentiable within `U` with
derivative `DP x` varying within operator-norm distance `C_dev` of a coercive reference Jacobian
`J₀` satisfying `σ_J ‖v‖ ≤ ‖J₀ v‖` (`C_dev < σ_J`). Then by the vector mean-value theorem
(`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'`), Proposition 1 holds with strictly
positive lower sensitivity slope `c₁ > 0`, upper slope `c₂ > 0`, and noise floor `b ≥ 0`. -/
theorem local_padp_continuity_nondegenerate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N_ant N_a N_sub : ℕ} [NeZero N_a] [NeZero N_sub]
    (Aq : Matrix (Fin N_ant) (Fin N_a) ℂ) (F : Matrix (Fin N_sub) (Fin N_sub) ℂ)
    {εH : ℝ} (hε : 0 < εH)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : Convex ℝ U) (ρ : ℝ)
    (Hdom : EuclideanSpace ℝ (Fin 2) → Matrix (Fin N_ant) (Fin N_sub) ℂ)
    (Noise : EuclideanSpace ℝ (Fin 2) → Ω → Matrix (Fin N_ant) (Fin N_sub) ℂ)
    (DP : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin N_a × Fin N_sub))
    (J₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin N_a × Fin N_sub))
    {Ldom σJ Cdev νbar : ℝ} (hLdom : 0 ≤ Ldom) (hCdev : Cdev < σJ) (hνbar : 0 ≤ νbar)
    (hderiv : ∀ x ∈ U,
      HasFDerivWithinAt
        (fun y ↦ WithLp.toLp 2 (fun ak : Fin N_a × Fin N_sub ↦
          padpFeature Aq F εH (Hdom y) ak.1 ak.2))
        (DP x) U x)
    (hdev : ∀ x ∈ U, ‖DP x - J₀‖ ≤ Cdev)
    (hcoer : ∀ v : EuclideanSpace ℝ (Fin 2), σJ * ‖v‖ ≤ ‖J₀ v‖)
    (hLip_dom : ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖x₁ - x₂‖ < ρ →
      ‖Hdom x₁ - Hdom x₂‖ ≤ Ldom * ‖x₁ - x₂‖)
    (hInt_padp : ∀ x₁ ∈ U, ∀ x₂ ∈ U,
      Integrable (fun ω ↦ padpDistance Aq F εH (Hdom x₁ + Noise x₁ ω) (Hdom x₂ + Noise x₂ ω)) μ)
    (hInt_noise : ∀ x ∈ U, Integrable (fun ω ↦ ‖Noise x ω‖) μ)
    (hNoise_bound : ∀ x ∈ U, (∫ ω, ‖Noise x ω‖ ∂μ) ≤ νbar) :
    ∃ (c₁ c₂ b : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ b ∧
      b ≤ 2 * padpLipschitzConst Aq F εH * νbar ∧
      ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖x₁ - x₂‖ < ρ →
        c₁ * ‖x₁ - x₂‖ - b ≤
          (∫ ω, padpDistance Aq F εH (Hdom x₁ + Noise x₁ ω) (Hdom x₂ + Noise x₂ ω) ∂μ) ∧
        (∫ ω, padpDistance Aq F εH (Hdom x₁ + Noise x₁ ω) (Hdom x₂ + Noise x₂ ω) ∂μ) ≤
          c₂ * ‖x₁ - x₂‖ + b := by
  have hsqrt_pos : 0 < Real.sqrt ((N_a : ℝ) * (N_sub : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos N_a))
      (Nat.cast_pos.mpr (NeZero.pos N_sub)))
  let c₁_raw : ℝ := (1 / Real.sqrt ((N_a : ℝ) * (N_sub : ℝ))) * (σJ - Cdev)
  have hc₁_pos : 0 < c₁_raw := mul_pos (one_div_pos.mpr hsqrt_pos) (sub_pos.mpr hCdev)
  let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N_a × Fin N_sub) :=
    fun y ↦ WithLp.toLp 2 (fun ak ↦ padpFeature Aq F εH (Hdom y) ak.1 ak.2)
  have hdom_lb : ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖x₁ - x₂‖ < ρ →
      c₁_raw * ‖x₁ - x₂‖ - 0 ≤ padpDistance Aq F εH (Hdom x₁) (Hdom x₂) := by
    intro x₁ hx₁ x₂ hx₂ _
    have hmvt : ‖Φ x₂ - Φ x₁ - J₀ (x₂ - x₁)‖ ≤ Cdev * ‖x₂ - x₁‖ :=
      Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' hderiv hdev hU hx₁ hx₂
    have htri : ‖J₀ (x₂ - x₁)‖ - ‖Φ x₂ - Φ x₁ - J₀ (x₂ - x₁)‖ ≤ ‖Φ x₂ - Φ x₁‖ := by
      have heq : J₀ (x₂ - x₁) = (Φ x₂ - Φ x₁) - (Φ x₂ - Φ x₁ - J₀ (x₂ - x₁)) := by abel
      have hle : ‖J₀ (x₂ - x₁)‖ ≤ ‖Φ x₂ - Φ x₁‖ + ‖Φ x₂ - Φ x₁ - J₀ (x₂ - x₁)‖ :=
        (congrArg norm heq).trans_le (norm_sub_le _ _)
      linarith
    have hlow : (σJ - Cdev) * ‖x₁ - x₂‖ ≤
        ‖padpFeature Aq F εH (Hdom x₁) - padpFeature Aq F εH (Hdom x₂)‖ := by
      rw [← norm_toLp_prod_sub_eq_frobenius, norm_sub_rev x₁ x₂, norm_sub_rev (Φ x₁) (Φ x₂)]
      nlinarith [hcoer (x₂ - x₁)]
    rw [sub_zero, padpDistance_def, mul_assoc]
    exact mul_le_mul_of_nonneg_left hlow (by positivity)
  obtain ⟨c₁, c₂, b, _, hc1_eq, hc₂, _, hb, hb_eq, hbound⟩ :=
    integral_padp_sandwich μ Aq F hε hLdom hνbar
      U ρ Hdom Noise hLip_dom hInt_padp hInt_noise hNoise_bound
      (c₁ := c₁_raw) (c₂ := padpLipschitzConst Aq F εH * Ldom + 1) (b_dom := 0)
      (le_of_lt hc₁_pos) (by linarith) le_rfl hdom_lb
  exact ⟨c₁, c₂, b, hc1_eq ▸ hc₁_pos, hc₂, hb, by simp [hb_eq], hbound⟩

/-! ### Pairwise Surrogate Observation and Intended-Domain Non-Vacuity -/

/-- Under zero-mean surrogate noise `𝔼[ν_{i,j,q}] = 0`, the expected surrogate PADP distance is
`γ_{1,q} d_{i,j}` (`main.tex:417`). -/
theorem integral_padpSurrogateObservation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (γ1 dij : ℝ) (ν : Ω → ℝ) (hInt : Integrable ν μ)
    (hmean : (∫ ω, ν ω ∂μ) = 0) :
    (∫ ω, padpSurrogateObservation γ1 dij (ν ω) ∂μ) = γ1 * dij := by
  simp_rw [padpSurrogateObservation_def]
  rw [integral_add (integrable_const _) hInt, integral_const, probReal_univ, one_smul,
    hmean, add_zero]

private lemma sin_abs_diff_half_ge {a b : ℝ} (hdist : |a - b| / 2 ≤ Real.pi / 2) :
    (2 / Real.pi) * (|a - b| / 2) ≤ |Real.sin ((a - b) / 2)| := by
  by_cases hsign : 0 ≤ (a - b) / 2
  · have habs : |a - b| / 2 = (a - b) / 2 := by rw [abs_of_nonneg (by linarith)]
    have hle_pi_div : (a - b) / 2 ≤ Real.pi / 2 := by linarith
    have hle := Real.mul_le_sin hsign hle_pi_div
    have hnonneg : 0 ≤ Real.sin ((a - b) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hsign (by linarith [Real.pi_pos])
    rw [abs_of_nonneg hnonneg, habs]
    exact hle
  · push Not at hsign
    have hneg : 0 ≤ -((a - b) / 2) := by linarith
    have habs : |a - b| / 2 = -((a - b) / 2) := by rw [abs_of_neg (by linarith), neg_div]
    have hle_pi_div : -((a - b) / 2) ≤ Real.pi / 2 := by linarith
    have hle := Real.mul_le_sin hneg hle_pi_div
    rw [habs, ← abs_neg, ← Real.sin_neg]
    exact le_trans hle (le_abs_self _)

private lemma abs_cos_sub_cos_ge_of_mem {a b lo hi : ℝ} (hlo0 : 0 ≤ lo)
    (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi) (hhi : hi ≤ Real.pi / 2) :
    2 * ((2 / Real.pi) * lo) * ((2 / Real.pi) * (|a - b| / 2)) ≤ |Real.cos a - Real.cos b| := by
  have hcos : Real.cos a - Real.cos b =
      -2 * Real.sin ((a + b) / 2) * Real.sin ((a - b) / 2) := by
    have h1 := Real.cos_add ((a + b) / 2) ((a - b) / 2)
    have h2 := Real.cos_sub ((a + b) / 2) ((a - b) / 2)
    have hp : (a + b) / 2 + (a - b) / 2 = a := by ring
    have hm : (a + b) / 2 - (a - b) / 2 = b := by ring
    rw [hp] at h1
    rw [hm] at h2
    linarith
  have hm_nonneg : 0 ≤ (a + b) / 2 := by linarith [ha.1, hb.1]
  have hm_le : (a + b) / 2 ≤ Real.pi / 2 := by linarith [ha.2, hb.2]
  have hsin_mid : (2 / Real.pi) * lo ≤ Real.sin ((a + b) / 2) := by
    refine le_trans ?_ (Real.mul_le_sin hm_nonneg hm_le)
    gcongr
    linarith [ha.1, hb.1]
  have hsin_mid_abs : (2 / Real.pi) * lo ≤ |Real.sin ((a + b) / 2)| :=
    le_trans hsin_mid (le_abs_self _)
  have hd_le : |a - b| / 2 ≤ Real.pi / 2 := by
    have hlo_lt_hi : |a - b| ≤ hi - lo := abs_sub_le_iff.mpr ⟨by linarith [ha.2, hb.1],
      by linarith [hb.2, ha.1]⟩
    linarith
  have hsin_diff := sin_abs_diff_half_ge hd_le
  rw [hcos, abs_mul, abs_mul, abs_neg, abs_two]
  have hmid_pos : 0 ≤ (2 / Real.pi) * lo := mul_nonneg (by positivity) hlo0
  have hdiff_pos : 0 ≤ (2 / Real.pi) * (|a - b| / 2) := by positivity
  calc
    2 * ((2 / Real.pi) * lo) * ((2 / Real.pi) * (|a - b| / 2)) ≤
        2 * |Real.sin ((a + b) / 2)| * |Real.sin ((a - b) / 2)| :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsin_mid_abs (by norm_num)) hsin_diff
        hdiff_pos (mul_nonneg (by norm_num) (abs_nonneg _))
    _ = (2 * |Real.sin ((a + b) / 2)|) * |Real.sin ((a - b) / 2)| := by ring

private lemma abs_sin_sub_sin_ge_of_mem {a b : ℝ}
    (ha : a ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    (4 / Real.pi ^ 2) * |a - b| ≤ |Real.sin a - Real.sin b| := by
  have hsin : Real.sin a - Real.sin b =
      2 * Real.cos ((a + b) / 2) * Real.sin ((a - b) / 2) := by
    have h1 := Real.sin_add ((a + b) / 2) ((a - b) / 2)
    have h2 := Real.sin_sub ((a + b) / 2) ((a - b) / 2)
    have hp : (a + b) / 2 + (a - b) / 2 = a := by ring
    have hm : (a + b) / 2 - (a - b) / 2 = b := by ring
    rw [hp] at h1
    rw [hm] at h2
    linarith
  have hm_lo : (1 / 4 : ℝ) ≤ (a + b) / 2 := by linarith [ha.1, hb.1]
  have hm_hi : (a + b) / 2 ≤ 1 / 2 := by linarith [ha.2, hb.2]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have harg_nonneg : 0 ≤ Real.pi / 2 - (a + b) / 2 := by linarith
  have harg_le : Real.pi / 2 - (a + b) / 2 ≤ Real.pi / 2 := by linarith
  have hcos_mid : 2 / Real.pi ≤ Real.cos ((a + b) / 2) := by
    rw [← Real.sin_pi_div_two_sub]
    refine le_trans ?_ (Real.mul_le_sin harg_nonneg harg_le)
    have h1 : (1 : ℝ) ≤ Real.pi / 2 - (a + b) / 2 := by linarith
    nlinarith [show 0 < 2 / Real.pi by positivity]
  have hcos_abs : 2 / Real.pi ≤ |Real.cos ((a + b) / 2)| := le_trans hcos_mid (le_abs_self _)
  have hd_le : |a - b| / 2 ≤ Real.pi / 2 := by
    have hdiff : |a - b| ≤ 1 / 4 := abs_sub_le_iff.mpr ⟨by linarith [ha.2, hb.1],
      by linarith [hb.2, ha.1]⟩
    linarith
  have hsin_diff := sin_abs_diff_half_ge hd_le
  have hcalc : (4 / Real.pi ^ 2) * |a - b| =
      2 * (2 / Real.pi) * ((2 / Real.pi) * (|a - b| / 2)) := by
    ring
  rw [hcalc, hsin, abs_mul, abs_mul, abs_two]
  have hp1 : 0 ≤ 2 / Real.pi := by positivity
  have hp2 : 0 ≤ (2 / Real.pi) * (|a - b| / 2) := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left hcos_abs (by norm_num)) hsin_diff
    hp2 (mul_nonneg (by norm_num) (abs_nonneg _))

private lemma exp_add_exp_neg_eq_two_cos (u : ℝ) :
    Complex.exp (↑u * Complex.I) + Complex.exp (↑(-u) * Complex.I) = ↑(2 * Real.cos u) := by
  have h1 : Complex.exp (↑u * Complex.I) = ↑(Real.cos u) + ↑(Real.sin u) * Complex.I := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (u : ℂ)
  have h2 : Complex.exp (↑(-u) * Complex.I) =
      ↑(Real.cos (-u)) + ↑(Real.sin (-u)) * Complex.I := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (-u : ℂ)
  rw [h1, h2, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma exp_sub_exp_neg_eq_two_sin (u : ℝ) :
    Complex.exp (↑(-u) * Complex.I) - Complex.exp (↑u * Complex.I) =
      -2 * Complex.I * ↑(Real.sin u) := by
  have h1 : Complex.exp (↑u * Complex.I) = ↑(Real.cos u) + ↑(Real.sin u) * Complex.I := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (u : ℂ)
  have h2 : Complex.exp (↑(-u) * Complex.I) =
      ↑(Real.cos (-u)) + ↑(Real.sin (-u)) * Complex.I := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (-u : ℂ)
  rw [h1, h2, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma one_add_exp_norm (u : ℝ) :
    ‖1 + Complex.exp (↑(2 * u) * Complex.I)‖ = 2 * |Real.cos u| := by
  have h1 : Complex.exp (↑u * Complex.I) * Complex.exp (↑u * Complex.I) =
      Complex.exp (↑(2 * u) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hcancel : Complex.exp (↑u * Complex.I) * Complex.exp (↑(-u) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have hz : (↑u * Complex.I + ↑(-u) * Complex.I : ℂ) = 0 := by
      push_cast
      ring
    rw [hz, Complex.exp_zero]
  have heq : 1 + Complex.exp (↑(2 * u) * Complex.I) =
      Complex.exp (↑u * Complex.I) * ↑(2 * Real.cos u) := by
    rw [← exp_add_exp_neg_eq_two_cos u, mul_add, h1, hcancel, add_comm]
  rw [heq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_two]

private lemma one_sub_exp_norm (u : ℝ) :
    ‖1 - Complex.exp (↑(2 * u) * Complex.I)‖ = 2 * |Real.sin u| := by
  have h1 : Complex.exp (↑u * Complex.I) * Complex.exp (↑u * Complex.I) =
      Complex.exp (↑(2 * u) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hcancel : Complex.exp (↑u * Complex.I) * Complex.exp (↑(-u) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have hz : (↑u * Complex.I + ↑(-u) * Complex.I : ℂ) = 0 := by
      push_cast
      ring
    rw [hz, Complex.exp_zero]
  have heq : 1 - Complex.exp (↑(2 * u) * Complex.I) =
      Complex.exp (↑u * Complex.I) * (-2 * Complex.I * ↑(Real.sin u)) := by
    rw [← exp_sub_exp_neg_eq_two_sin u, mul_sub, hcancel, h1]
  rw [heq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Concrete intended-domain non-vacuity check for Proposition 1 (`prop:local-continuity`) with
strictly positive lower bound `0 < c₁` on an actual Equation (2) MIMO-OFDM channel (`N_ant = 2`,
`N_sub = 2`, `N_a = 2`, `L = 1`, orthogonal steering dictionary `Aq`, unitary DFT
`F = Matrix.unitaryDFT1D 2`, and `ε_H = 1`) over the walkable neighborhood
`U = {x ∈ ℝ^2 | x 0 ∈ [1/6, 1/3] ∧ x 1 ∈ [1/4, 1/2]}` with `ρ = 1`. -/
theorem intended_domain_local_padp_continuity_pos_c1_nonvacuous
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    let uGrid : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![azimuthDirection 0, azimuthDirection (Real.pi / 2)]
    let Aq : Matrix (Fin 2) (Fin 2) ℂ :=
      angularDictionary 1 LinearMap.id (ulaElementCoord (1 / 2)) uGrid
    let F : Matrix (Fin 2) (Fin 2) ℂ := Matrix.unitaryDFT1D 2
    let κ : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℂ := fun _ _ ↦ 1
    let τ : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun x _ ↦ x 0
    let u : EuclideanSpace ℝ (Fin 2) → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
      fun x _ ↦ azimuthDirection (x 1)
    let Hdom : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ :=
      dominantChannelMap 1 1 LinearMap.id (ulaElementCoord (1 / 2)) κ τ u
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (1 / 6 : ℝ) (1 / 3) ∧ x 1 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)}
    ∃ (c₁ c₂ b : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ b ∧ b = 0 ∧
      ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖x₁ - x₂‖ < 1 →
        c₁ * ‖x₁ - x₂‖ - b ≤ (∫ _ω, padpDistance Aq F 1 (Hdom x₁) (Hdom x₂) ∂μ) ∧
        (∫ _ω, padpDistance Aq F 1 (Hdom x₁) (Hdom x₂) ∂μ) ≤ c₂ * ‖x₁ - x₂‖ + b := by
  intro uGrid Aq F κ τ u Hdom U
  have hR : ∀ n : Fin 2, ‖(LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)) (ulaElementCoord (1 / 2) n)‖ ≤ 1 := by
    intro n
    fin_cases n
    · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    · rw [LinearMap.id_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp
      norm_num
  have hLip : ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖x₁ - x₂‖ < 1 →
      ‖Hdom x₁ - Hdom x₂‖ ≤
        (Real.sqrt ((2 : ℝ) * (2 : ℝ)) * (1 : ℝ) *
          (0 + 1 * (2 * Real.pi * (2 : ℝ) * 1 * 1 + (2 * Real.pi / 1) * 1 * 1))) *
          ‖x₁ - x₂‖ := by
    intro x₁ _ x₂ _ _
    have hc0 : |x₁ 0 - x₂ 0| ≤ ‖x₁ - x₂‖ := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (p := 2) (x₁ - x₂) 0)
    have hc1 : |x₁ 1 - x₂ 1| ≤ ‖x₁ - x₂‖ := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (p := 2) (x₁ - x₂) 1)
    have hτ : ∀ _ℓ : Fin 1, |τ x₁ 0 - τ x₂ 0| ≤ 1 * ‖x₁ - x₂‖ := fun _ ↦ by
      simpa [τ] using hc0
    have hu : ∀ _ℓ : Fin 1, ‖u x₁ 0 - u x₂ 0‖ ≤ 1 * ‖x₁ - x₂‖ := fun _ ↦ by
      rw [one_mul]
      exact (norm_azimuthDirection_sub_le (x₁ 1) (x₂ 1)).trans hc1
    simpa [Hdom, dominantChannelMap_def, mul_assoc] using
      (frobenius_norm_noiselessChannelMatrix_sub_le (N_ant := 2) (N_sub := 2) (L := 1)
        (wavelength := 1) (Δf := 1) (Kκ := 1) (Lκ := 0) (Lτ := 1) (Lu := 1)
        (R_ant := 1) (dist := ‖x₁ - x₂‖)
        (by norm_num) (by norm_num) LinearMap.id (ulaElementCoord (1 / 2)) hR (by norm_num)
        (κ x₁) (κ x₂) (τ x₁) (τ x₂) (u x₁) (u x₂)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (norm_nonneg _)
        (fun _ ↦ by simp [κ]) (fun _ ↦ by simp [κ]) (fun ℓ ↦ by simpa [τ] using hτ ℓ)
        (fun ℓ ↦ by simpa [u] using hu ℓ))
  let c₁_val : ℝ := 1 / (4 * Real.pi ^ 3)
  have hc₁_pos : 0 < c₁_val := by positivity
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hnorm_Hdom : ∀ x : EuclideanSpace ℝ (Fin 2), ‖Hdom x‖ = 2 := by
    intro x
    rw [frobenius_norm_eq_sqrt_sum]
    have hent : ∀ (n m : Fin 2), ‖Hdom x n m‖ ^ 2 = 1 := fun n m ↦ by
      simp only [Hdom, dominantChannelMap_def, noiselessChannelMatrix_apply,
        noiselessSubcarrierChannel_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, κ, one_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
        norm_steeringVector_apply, mul_one, one_pow]
    simp only [hent, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) * 1)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hAq00 : Aq 0 0 = 1 := by
    rw [show Aq 0 0 = steeringVector 1 (azimuthDirection 0) LinearMap.id
      (ulaElementCoord (1 / 2)) 0 from rfl, steeringVector_eq_ulaSteeringVector,
      ulaSteeringVector_zero]
  have hAq10 : Aq 1 0 = 1 := by
    rw [show Aq 1 0 = steeringVector 1 (azimuthDirection 0) LinearMap.id
      (ulaElementCoord (1 / 2)) 1 from rfl, steeringVector_eq_ulaSteeringVector,
      ulaSteeringVector_apply]
    simp
  have hAq01 : Aq 0 1 = 1 := by
    rw [show Aq 0 1 = steeringVector 1 (azimuthDirection (Real.pi / 2)) LinearMap.id
      (ulaElementCoord (1 / 2)) 0 from rfl, steeringVector_eq_ulaSteeringVector,
      ulaSteeringVector_zero]
  have hAq11 : Aq 1 1 = -1 := by
    rw [show Aq 1 1 = steeringVector 1 (azimuthDirection (Real.pi / 2)) LinearMap.id
      (ulaElementCoord (1 / 2)) 1 from rfl, steeringVector_eq_ulaSteeringVector,
      ulaSteeringVector_apply]
    simp only [Fin.val_one, Nat.cast_one, Real.sin_pi_div_two]
    have harg : (↑(-(2 * Real.pi / 1) * 1 * (1 / 2) * 1) * Complex.I : ℂ) =
        -(↑Real.pi * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
  have hF00 : F 0 0 = (Real.sqrt 2 : ℂ)⁻¹ := by simp [F, Matrix.unitaryDFT1D_apply]
  have hF01 : F 0 1 = (Real.sqrt 2 : ℂ)⁻¹ := by simp [F, Matrix.unitaryDFT1D_apply]
  have hF10 : F 1 0 = (Real.sqrt 2 : ℂ)⁻¹ := by simp [F, Matrix.unitaryDFT1D_apply]
  have hF11 : F 1 1 = -(Real.sqrt 2 : ℂ)⁻¹ := by
    simp only [F, Matrix.unitaryDFT1D_apply, Fin.val_one, Nat.cast_one, Nat.cast_ofNat, mul_one]
    rw [show -(2 * ↑Real.pi * Complex.I / 2) = -(↑Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one, mul_neg_one]
  have hH_vals : ∀ x (n m : Fin 2),
      let a₁ := Complex.exp (↑(-Real.pi * Real.sin (x 1)) * Complex.I)
      let d₁ := Complex.exp (↑(-2 * Real.pi * x 0) * Complex.I)
      Hdom x n m = (if n = 0 then 1 else a₁) * (if m = 0 then 1 else d₁) := by
    intro x n m a₁ d₁
    have hsteer : ∀ k : Fin 2,
        steeringVector 1 (u x 0) LinearMap.id (ulaElementCoord (1 / 2)) k =
          if k = 0 then 1 else a₁ := by
      intro k
      rw [show u x 0 = azimuthDirection (x 1) from rfl, steeringVector_eq_ulaSteeringVector]
      rcases k with ⟨_ | _ | k, hk⟩
      · rw [show (⟨0, hk⟩ : Fin 2) = 0 from rfl]
        simp
      · rw [show (⟨1, hk⟩ : Fin 2) = 1 from rfl]
        simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, ulaSteeringVector_apply,
          Fin.val_one, Nat.cast_one, mul_one, a₁]
        congr 1
        push_cast
        ring
      · omega
    have hexp : ∀ k : Fin 2,
        Complex.exp (↑(-2 * Real.pi * ((k : ℕ) : ℝ) * 1 * x 0) * Complex.I) =
          if k = 0 then 1 else d₁ := by
      intro k
      rcases k with ⟨_ | _ | k, hk⟩
      · rw [show (⟨0, hk⟩ : Fin 2) = 0 from rfl]
        simp
      · rw [show (⟨1, hk⟩ : Fin 2) = 1 from rfl]
        simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, Fin.val_one, Nat.cast_one,
          mul_one, d₁]
      · omega
    simp only [Hdom, dominantChannelMap_def, noiselessChannelMatrix_apply,
      noiselessSubcarrierChannel_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, κ, τ, one_mul]
    rw [hexp m, hsteer n, mul_comm]
  have hP_entry : ∀ x (a k : Fin 2),
      padpFeature Aq F 1 (Hdom x) a k =
        (1 / (3 * Real.sqrt 2)) *
          ‖if a = 0 then 1 + Complex.exp (↑(-Real.pi * Real.sin (x 1)) * Complex.I)
            else 1 - Complex.exp (↑(-Real.pi * Real.sin (x 1)) * Complex.I)‖ *
          ‖if k = 0 then 1 + Complex.exp (↑(-2 * Real.pi * x 0) * Complex.I)
            else 1 - Complex.exp (↑(-2 * Real.pi * x 0) * Complex.I)‖ := by
    intro x a k
    set a₁ := Complex.exp (↑(-Real.pi * Real.sin (x 1)) * Complex.I)
    set d₁ := Complex.exp (↑(-2 * Real.pi * x 0) * Complex.I)
    have h00 : Hdom x 0 0 = 1 := by simpa using hH_vals x 0 0
    have h01 : Hdom x 0 1 = d₁ := by simpa [d₁] using hH_vals x 0 1
    have h10 : Hdom x 1 0 = a₁ := by simpa [a₁] using hH_vals x 1 0
    have h11 : Hdom x 1 1 = a₁ * d₁ := by simpa [a₁, d₁] using hH_vals x 1 1
    have hstar_sqrt : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
    have hmat_entry :
        (Aqᴴ * normalizedCSI 1 (Hdom x) * Fᴴ) a k =
          (((1 / 3 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) *
            ((if a = 0 then 1 + a₁ else 1 - a₁) * (if k = 0 then 1 + d₁ else 1 - d₁)) := by
      rw [Matrix.mul_apply]
      simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply, normalizedCSI_def,
        hnorm_Hdom, Matrix.smul_apply, Complex.real_smul]
      fin_cases a <;> fin_cases k <;>
        · simp [h00, h01, h10, h11, hAq00, hAq01, hAq10, hAq11, hF00, hF01, hF10, hF11,
            show (2 : ℝ) + 1 = 3 by norm_num, hstar_sqrt]
          ring
    rw [padpFeature_apply, hmat_entry, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num),
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    ring
  have hrow0 : ∀ x,
      Real.sqrt (padpFeature Aq F 1 (Hdom x) 0 0 ^ 2 + padpFeature Aq F 1 (Hdom x) 0 1 ^ 2) =
        (2 * Real.sqrt 2 / 3) * |Real.cos ((Real.pi / 2) * Real.sin (x 1))| := by
    intro x
    rw [hP_entry x 0 0, hP_entry x 0 1]
    simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    have ha_norm :
        ‖1 + Complex.exp (↑(-Real.pi * Real.sin (x 1)) * Complex.I)‖ =
          2 * |Real.cos ((Real.pi / 2) * Real.sin (x 1))| := by
      rw [show (↑(-Real.pi * Real.sin (x 1)) : ℂ) * Complex.I =
          ↑(2 * (-(Real.pi / 2 * Real.sin (x 1)))) * Complex.I by push_cast; ring,
        one_add_exp_norm, Real.cos_neg]
    have hd0 : ‖1 + Complex.exp (↑(-2 * Real.pi * x 0) * Complex.I)‖ =
        2 * |Real.cos (Real.pi * x 0)| := by
      rw [show (↑(-2 * Real.pi * x 0) : ℂ) * Complex.I =
          ↑(2 * (-(Real.pi * x 0))) * Complex.I by push_cast; ring,
        one_add_exp_norm, Real.cos_neg]
    have hd1 : ‖1 - Complex.exp (↑(-2 * Real.pi * x 0) * Complex.I)‖ =
        2 * |Real.sin (Real.pi * x 0)| := by
      rw [show (↑(-2 * Real.pi * x 0) : ℂ) * Complex.I =
          ↑(2 * (-(Real.pi * x 0))) * Complex.I by push_cast; ring,
        one_sub_exp_norm, Real.sin_neg, abs_neg]
    rw [ha_norm, hd0, hd1]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq :
        ((1 / (3 * Real.sqrt 2)) * (2 * |Real.cos (Real.pi / 2 * Real.sin (x 1))|) *
            (2 * |Real.cos (Real.pi * x 0)|)) ^ 2 +
          ((1 / (3 * Real.sqrt 2)) * (2 * |Real.cos (Real.pi / 2 * Real.sin (x 1))|) *
            (2 * |Real.sin (Real.pi * x 0)|)) ^ 2 =
          ((2 * Real.sqrt 2 / 3) * |Real.cos (Real.pi / 2 * Real.sin (x 1))|) ^ 2 := by
      calc
        ((1 / (3 * Real.sqrt 2)) * (2 * |Real.cos (Real.pi / 2 * Real.sin (x 1))|) *
              (2 * |Real.cos (Real.pi * x 0)|)) ^ 2 +
            ((1 / (3 * Real.sqrt 2)) * (2 * |Real.cos (Real.pi / 2 * Real.sin (x 1))|) *
              (2 * |Real.sin (Real.pi * x 0)|)) ^ 2 =
            (16 / (9 * Real.sqrt 2 ^ 2)) * |Real.cos (Real.pi / 2 * Real.sin (x 1))| ^ 2 *
              (|Real.cos (Real.pi * x 0)| ^ 2 + |Real.sin (Real.pi * x 0)| ^ 2) := by ring
        _ = (16 / (9 * 2)) * Real.cos (Real.pi / 2 * Real.sin (x 1)) ^ 2 * 1 := by
          rw [hs2, sq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
        _ = ((2 * Real.sqrt 2 / 3) * |Real.cos (Real.pi / 2 * Real.sin (x 1))|) ^ 2 := by
          rw [mul_pow, div_pow, mul_pow, hs2, sq_abs]
          ring
    rw [hsq, Real.sqrt_sq (mul_nonneg (by positivity) (abs_nonneg _))]
  have hcol0 : ∀ x,
      Real.sqrt (padpFeature Aq F 1 (Hdom x) 0 0 ^ 2 + padpFeature Aq F 1 (Hdom x) 1 0 ^ 2) =
        (2 * Real.sqrt 2 / 3) * |Real.cos (Real.pi * x 0)| := by
    intro x
    rw [hP_entry x 0 0, hP_entry x 1 0]
    simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    have ha0 : ‖1 + Complex.exp (↑(-Real.pi * Real.sin (x 1)) * Complex.I)‖ =
        2 * |Real.cos ((Real.pi / 2) * Real.sin (x 1))| := by
      rw [show (↑(-Real.pi * Real.sin (x 1)) : ℂ) * Complex.I =
          ↑(2 * (-(Real.pi / 2 * Real.sin (x 1)))) * Complex.I by push_cast; ring,
        one_add_exp_norm, Real.cos_neg]
    have ha1 : ‖1 - Complex.exp (↑(-Real.pi * Real.sin (x 1)) * Complex.I)‖ =
        2 * |Real.sin ((Real.pi / 2) * Real.sin (x 1))| := by
      rw [show (↑(-Real.pi * Real.sin (x 1)) : ℂ) * Complex.I =
          ↑(2 * (-(Real.pi / 2 * Real.sin (x 1)))) * Complex.I by push_cast; ring,
        one_sub_exp_norm, Real.sin_neg, abs_neg]
    have hd0 : ‖1 + Complex.exp (↑(-2 * Real.pi * x 0) * Complex.I)‖ =
        2 * |Real.cos (Real.pi * x 0)| := by
      rw [show (↑(-2 * Real.pi * x 0) : ℂ) * Complex.I =
          ↑(2 * (-(Real.pi * x 0))) * Complex.I by push_cast; ring,
        one_add_exp_norm, Real.cos_neg]
    rw [ha0, ha1, hd0]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq :
        ((1 / (3 * Real.sqrt 2)) * (2 * |Real.cos (Real.pi / 2 * Real.sin (x 1))|) *
            (2 * |Real.cos (Real.pi * x 0)|)) ^ 2 +
          ((1 / (3 * Real.sqrt 2)) * (2 * |Real.sin (Real.pi / 2 * Real.sin (x 1))|) *
            (2 * |Real.cos (Real.pi * x 0)|)) ^ 2 =
          ((2 * Real.sqrt 2 / 3) * |Real.cos (Real.pi * x 0)|) ^ 2 := by
      calc
        ((1 / (3 * Real.sqrt 2)) * (2 * |Real.cos (Real.pi / 2 * Real.sin (x 1))|) *
              (2 * |Real.cos (Real.pi * x 0)|)) ^ 2 +
            ((1 / (3 * Real.sqrt 2)) * (2 * |Real.sin (Real.pi / 2 * Real.sin (x 1))|) *
              (2 * |Real.cos (Real.pi * x 0)|)) ^ 2 =
            (16 / (9 * Real.sqrt 2 ^ 2)) *
              (|Real.cos (Real.pi / 2 * Real.sin (x 1))| ^ 2 +
                |Real.sin (Real.pi / 2 * Real.sin (x 1))| ^ 2) *
              |Real.cos (Real.pi * x 0)| ^ 2 := by ring
        _ = (16 / (9 * 2)) * 1 * Real.cos (Real.pi * x 0) ^ 2 := by
          rw [hs2, sq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
        _ = ((2 * Real.sqrt 2 / 3) * |Real.cos (Real.pi * x 0)|) ^ 2 := by
          rw [mul_pow, div_pow, mul_pow, hs2, sq_abs]
          ring
    rw [hsq, Real.sqrt_sq (mul_nonneg (by positivity) (abs_nonneg _))]
  have hlower : ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖x₁ - x₂‖ < 1 →
      c₁_val * ‖x₁ - x₂‖ - 0 ≤ padpDistance Aq F 1 (Hdom x₁) (Hdom x₂) := by
    intro x₁ hx₁ x₂ hx₂ _
    rw [sub_zero]
    set P₁ := padpFeature Aq F 1 (Hdom x₁)
    set P₂ := padpFeature Aq F 1 (Hdom x₂)
    let r₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![P₁ 0 0, P₁ 0 1]
    let r₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![P₂ 0 0, P₂ 0 1]
    let c₁v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![P₁ 0 0, P₁ 1 0]
    let c₂v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![P₂ 0 0, P₂ 1 0]
    have hr_le : ‖r₁ - r₂‖ ≤ ‖P₁ - P₂‖ := by
      rw [EuclideanSpace.norm_eq, frobenius_norm_eq_sqrt_sum]
      refine Real.sqrt_le_sqrt ?_
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : ‖(r₁ - r₂) 0‖ ^ 2 = ‖(P₁ - P₂) 0 0‖ ^ 2 := rfl
      have h1 : ‖(r₁ - r₂) 1‖ ^ 2 = ‖(P₁ - P₂) 0 1‖ ^ 2 := rfl
      rw [h0, h1]
      linarith [sq_nonneg ‖(P₁ - P₂) 1 0‖, sq_nonneg ‖(P₁ - P₂) 1 1‖]
    have hc_le : ‖c₁v - c₂v‖ ≤ ‖P₁ - P₂‖ := by
      rw [EuclideanSpace.norm_eq, frobenius_norm_eq_sqrt_sum]
      refine Real.sqrt_le_sqrt ?_
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : ‖(c₁v - c₂v) 0‖ ^ 2 = ‖(P₁ - P₂) 0 0‖ ^ 2 := rfl
      have h1 : ‖(c₁v - c₂v) 1‖ ^ 2 = ‖(P₁ - P₂) 1 0‖ ^ 2 := rfl
      rw [h0, h1]
      linarith [sq_nonneg ‖(P₁ - P₂) 0 1‖, sq_nonneg ‖(P₁ - P₂) 1 1‖]
    have hr₁_norm : ‖r₁‖ =
        (2 * Real.sqrt 2 / 3) * |Real.cos ((Real.pi / 2) * Real.sin (x₁ 1))| := by
      calc
        ‖r₁‖ = Real.sqrt (P₁ 0 0 ^ 2 + P₁ 0 1 ^ 2) := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp [r₁, Real.norm_eq_abs, sq_abs]
        _ = (2 * Real.sqrt 2 / 3) * |Real.cos ((Real.pi / 2) * Real.sin (x₁ 1))| := hrow0 x₁
    have hr₂_norm : ‖r₂‖ =
        (2 * Real.sqrt 2 / 3) * |Real.cos ((Real.pi / 2) * Real.sin (x₂ 1))| := by
      calc
        ‖r₂‖ = Real.sqrt (P₂ 0 0 ^ 2 + P₂ 0 1 ^ 2) := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp [r₂, Real.norm_eq_abs, sq_abs]
        _ = (2 * Real.sqrt 2 / 3) * |Real.cos ((Real.pi / 2) * Real.sin (x₂ 1))| := hrow0 x₂
    have hc₁_norm : ‖c₁v‖ = (2 * Real.sqrt 2 / 3) * |Real.cos (Real.pi * x₁ 0)| := by
      calc
        ‖c₁v‖ = Real.sqrt (P₁ 0 0 ^ 2 + P₁ 1 0 ^ 2) := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp [c₁v, Real.norm_eq_abs, sq_abs]
        _ = (2 * Real.sqrt 2 / 3) * |Real.cos (Real.pi * x₁ 0)| := hcol0 x₁
    have hc₂_norm : ‖c₂v‖ = (2 * Real.sqrt 2 / 3) * |Real.cos (Real.pi * x₂ 0)| := by
      calc
        ‖c₂v‖ = Real.sqrt (P₂ 0 0 ^ 2 + P₂ 1 0 ^ 2) := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp [c₂v, Real.norm_eq_abs, sq_abs]
        _ = (2 * Real.sqrt 2 / 3) * |Real.cos (Real.pi * x₂ 0)| := hcol0 x₂
    have hx₁_0 : Real.pi * x₁ 0 ∈ Set.Icc (Real.pi / 6) (Real.pi / 3) :=
      ⟨by nlinarith [hx₁.1.1, Real.pi_pos], by nlinarith [hx₁.1.2, Real.pi_pos]⟩
    have hx₂_0 : Real.pi * x₂ 0 ∈ Set.Icc (Real.pi / 6) (Real.pi / 3) :=
      ⟨by nlinarith [hx₂.1.1, Real.pi_pos], by nlinarith [hx₂.1.2, Real.pi_pos]⟩
    have hcos0_nonneg₁ : 0 ≤ Real.cos (Real.pi * x₁ 0) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx₁_0.1, Real.pi_pos],
        by linarith [hx₁_0.2, Real.pi_pos]⟩
    have hcos0_nonneg₂ : 0 ≤ Real.cos (Real.pi * x₂ 0) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx₂_0.1, Real.pi_pos],
        by linarith [hx₂_0.2, Real.pi_pos]⟩
    have hdiff_c0 : (2 / 3 : ℝ) * |x₁ 0 - x₂ 0| ≤
        |(|Real.cos (Real.pi * x₁ 0)| - |Real.cos (Real.pi * x₂ 0)|)| := by
      rw [abs_of_nonneg hcos0_nonneg₁, abs_of_nonneg hcos0_nonneg₂]
      have hge := abs_cos_sub_cos_ge_of_mem (by positivity) hx₁_0 hx₂_0 (by linarith [Real.pi_pos])
      have hpi_eq : Real.pi * x₁ 0 - Real.pi * x₂ 0 = Real.pi * (x₁ 0 - x₂ 0) := by ring
      rw [hpi_eq, abs_mul, abs_of_pos Real.pi_pos] at hge
      have hsimp :
          2 * ((2 / Real.pi) * (Real.pi / 6)) *
              ((2 / Real.pi) * (Real.pi * |x₁ 0 - x₂ 0| / 2)) =
            (2 / 3 : ℝ) * |x₁ 0 - x₂ 0| := by
        field_simp
        ring
      linarith
    have hs_mem : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ U →
        (Real.pi / 2) * Real.sin (z 1) ∈ Set.Icc (1 / 4 : ℝ) (Real.pi / 4) := fun z hz ↦ by
      have hz1_0 : 0 ≤ z 1 := by linarith [hz.2.1]
      have hz1_pi : z 1 ≤ Real.pi / 2 := by linarith [hz.2.2, hpi_gt3]
      have hsin_lo : (1 / (2 * Real.pi)) ≤ Real.sin (z 1) := by
        refine le_trans ?_ (Real.mul_le_sin hz1_0 hz1_pi)
        have hmul := mul_le_mul_of_nonneg_left hz.2.1 (by positivity : 0 ≤ 2 / Real.pi)
        have heq : (2 / Real.pi) * (1 / 4 : ℝ) = 1 / (2 * Real.pi) := by
          field_simp
          ring
        linarith
      have hsin_hi : Real.sin (z 1) ≤ 1 / 2 := (Real.sin_le hz1_0).trans hz.2.2
      exact ⟨by
        have hmul := mul_le_mul_of_nonneg_left hsin_lo (by positivity : 0 ≤ Real.pi / 2)
        have heq : (Real.pi / 2) * (1 / (2 * Real.pi)) = 1 / 4 := by
          field_simp
          ring
        linarith,
        by nlinarith [Real.pi_pos]⟩
    have hs₁ := hs_mem x₁ hx₁
    have hs₂ := hs_mem x₂ hx₂
    have hcos1_nonneg₁ : 0 ≤ Real.cos ((Real.pi / 2) * Real.sin (x₁ 1)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs₁.1, Real.pi_pos],
        by linarith [hs₁.2, Real.pi_pos]⟩
    have hcos1_nonneg₂ : 0 ≤ Real.cos ((Real.pi / 2) * Real.sin (x₂ 1)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs₂.1, Real.pi_pos],
        by linarith [hs₂.2, Real.pi_pos]⟩
    have hdiff_r0 : (2 / Real.pi ^ 3) * |x₁ 1 - x₂ 1| ≤
        |(|Real.cos ((Real.pi / 2) * Real.sin (x₁ 1))| -
          |Real.cos ((Real.pi / 2) * Real.sin (x₂ 1))|)| := by
      rw [abs_of_nonneg hcos1_nonneg₁, abs_of_nonneg hcos1_nonneg₂]
      have hge := abs_cos_sub_cos_ge_of_mem (by norm_num) hs₁ hs₂ (by linarith [Real.pi_pos])
      have hsin_ge := abs_sin_sub_sin_ge_of_mem hx₁.2 hx₂.2
      have hdiff_eq :
          |Real.pi / 2 * Real.sin (x₁ 1) - Real.pi / 2 * Real.sin (x₂ 1)| =
            (Real.pi / 2) * |Real.sin (x₁ 1) - Real.sin (x₂ 1)| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
      rw [hdiff_eq] at hge
      have hmult :
          2 * ((2 / Real.pi) * (1 / 4)) *
              ((2 / Real.pi) * ((Real.pi / 2) * ((4 / Real.pi ^ 2) * |x₁ 1 - x₂ 1|) / 2)) ≤
            2 * ((2 / Real.pi) * (1 / 4)) *
              ((2 / Real.pi) * ((Real.pi / 2) * |Real.sin (x₁ 1) - Real.sin (x₂ 1)| / 2)) := by
        gcongr
      have hsimpl :
          2 * ((2 / Real.pi) * (1 / 4)) *
              ((2 / Real.pi) * ((Real.pi / 2) * ((4 / Real.pi ^ 2) * |x₁ 1 - x₂ 1|) / 2)) =
            (2 / Real.pi ^ 3) * |x₁ 1 - x₂ 1| := by
        field_simp
      linarith
    have hP_ge0 : (2 * Real.sqrt 2 / 3) * ((2 / 3 : ℝ) * |x₁ 0 - x₂ 0|) ≤ ‖P₁ - P₂‖ := by
      have habs : |‖c₁v‖ - ‖c₂v‖| ≤ ‖c₁v - c₂v‖ := abs_norm_sub_norm_le c₁v c₂v
      rw [hc₁_norm, hc₂_norm, ← mul_sub, abs_mul, abs_of_pos (by positivity)] at habs
      calc
        (2 * Real.sqrt 2 / 3) * ((2 / 3 : ℝ) * |x₁ 0 - x₂ 0|) ≤
            (2 * Real.sqrt 2 / 3) *
              |(|Real.cos (Real.pi * x₁ 0)| - |Real.cos (Real.pi * x₂ 0)|)| :=
          mul_le_mul_of_nonneg_left hdiff_c0 (by positivity)
        _ ≤ ‖c₁v - c₂v‖ := habs
        _ ≤ ‖P₁ - P₂‖ := hc_le
    have hP_ge1 : (2 * Real.sqrt 2 / 3) * ((2 / Real.pi ^ 3) * |x₁ 1 - x₂ 1|) ≤ ‖P₁ - P₂‖ := by
      have habs : |‖r₁‖ - ‖r₂‖| ≤ ‖r₁ - r₂‖ := abs_norm_sub_norm_le r₁ r₂
      rw [hr₁_norm, hr₂_norm, ← mul_sub, abs_mul, abs_of_pos (by positivity)] at habs
      calc
        (2 * Real.sqrt 2 / 3) * ((2 / Real.pi ^ 3) * |x₁ 1 - x₂ 1|) ≤
            (2 * Real.sqrt 2 / 3) *
              |(|Real.cos ((Real.pi / 2) * Real.sin (x₁ 1))| -
                |Real.cos ((Real.pi / 2) * Real.sin (x₂ 1))|)| :=
          mul_le_mul_of_nonneg_left hdiff_r0 (by positivity)
        _ ≤ ‖r₁ - r₂‖ := habs
        _ ≤ ‖P₁ - P₂‖ := hr_le
    have hpi3_ge : (2 / Real.pi ^ 3) ≤ 2 / 3 := by
      have hpow : (3 : ℝ) ≤ Real.pi ^ 3 := by
        have h3 : (3 : ℝ) ^ 3 ≤ Real.pi ^ 3 := pow_le_pow_left₀ (by norm_num) (le_of_lt hpi_gt3) 3
        linarith
      gcongr
    have hP_sum : (2 * Real.sqrt 2 / 3) * (2 / Real.pi ^ 3) * (|x₁ 0 - x₂ 0| + |x₁ 1 - x₂ 1|) ≤
        2 * ‖P₁ - P₂‖ := by
      have h1 : (2 * Real.sqrt 2 / 3) * ((2 / Real.pi ^ 3) * |x₁ 0 - x₂ 0|) ≤ ‖P₁ - P₂‖ := by
        refine le_trans ?_ hP_ge0
        gcongr
      linarith
    have hx_norm_le : ‖x₁ - x₂‖ ≤ |x₁ 0 - x₂ 0| + |x₁ 1 - x₂ 1| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hsq : ‖(x₁ - x₂) 0‖ ^ 2 + ‖(x₁ - x₂) 1‖ ^ 2 ≤
          (|x₁ 0 - x₂ 0| + |x₁ 1 - x₂ 1|) ^ 2 := by
        have h0 : ‖(x₁ - x₂) 0‖ = |x₁ 0 - x₂ 0| := rfl
        have h1 : ‖(x₁ - x₂) 1‖ = |x₁ 1 - x₂ 1| := rfl
        rw [h0, h1]
        nlinarith [abs_nonneg (x₁ 0 - x₂ 0), abs_nonneg (x₁ 1 - x₂ 1)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hs2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hpadp_sqrt : Real.sqrt (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 2 := by
      rw [show (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hstep1 : c₁_val * 2 ≤ (Real.sqrt 2 / 3) * (2 / Real.pi ^ 3) := by
      calc
        c₁_val * 2 = (1 / 2 : ℝ) * (1 / Real.pi ^ 3) := by
          dsimp [c₁_val]
          ring
        _ ≤ (2 * Real.sqrt 2 / 3) * (1 / Real.pi ^ 3) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (Real.sqrt 2 / 3) * (2 / Real.pi ^ 3) := by ring
    rw [padpDistance_def, hpadp_sqrt]
    calc
      c₁_val * ‖x₁ - x₂‖ = (c₁_val * 2) * (1 / 2) * ‖x₁ - x₂‖ := by ring
      _ ≤ (c₁_val * 2) * (1 / 2) * (|x₁ 0 - x₂ 0| + |x₁ 1 - x₂ 1|) := by gcongr
      _ ≤ ((Real.sqrt 2 / 3) * (2 / Real.pi ^ 3)) * (1 / 2) *
            (|x₁ 0 - x₂ 0| + |x₁ 1 - x₂ 1|) := by gcongr
      _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ((2 * Real.sqrt 2 / 3) * (2 / Real.pi ^ 3) *
            (|x₁ 0 - x₂ 0| + |x₁ 1 - x₂ 1|))) := by ring
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (2 * ‖P₁ - P₂‖)) := by gcongr
      _ = (1 / 2 : ℝ) * ‖P₁ - P₂‖ := by ring
  obtain ⟨c₁, c₂, b, _, hc1_eq, hc₂, _, hb, hb_eq, hbound⟩ :=
    integral_padp_sandwich μ Aq F (εH := 1)
      (by norm_num) (by positivity) le_rfl U 1 Hdom (fun _ _ ↦ 0) hLip
      (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (c₁ := c₁_val)
      (c₂ := padpLipschitzConst Aq F 1 * (Real.sqrt ((2 : ℝ) * (2 : ℝ)) * (1 : ℝ) *
        (0 + 1 * (2 * Real.pi * (2 : ℝ) * 1 * 1 + (2 * Real.pi / 1) * 1 * 1))) + 1)
      (b_dom := 0) (le_of_lt hc₁_pos) (by linarith) le_rfl hlower
  refine ⟨c₁, c₂, b, hc1_eq ▸ hc₁_pos, hc₂, hb, by simp [hb_eq], fun x₁ hx₁ x₂ hx₂ hρ ↦ ?_⟩
  simpa using hbound x₁ hx₁ x₂ hx₂ hρ

end Papers.arxiv_2605_11037
