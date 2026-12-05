module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Liqian Ma, Hongzhe Yu, Yongxin
   Chen, "Concentration of Stochastic System Trajectories with Time-varying Contraction
   Conditions", arXiv:2604.01403, https://arxiv.org/abs/2604.01403. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01403.AmgfSupermartingale

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Time Concentration Bound (Theorem 1)

This module proves Theorem 1 of Zishun Liu, Liqian Ma, Hongzhe Yu,
and Yongxin Chen, *Concentration of Stochastic System Trajectories with Time-varying Contraction
Conditions* (`arXiv:2604.01403v1`):

* Under `HasUniformDiffusionBound` (Assumption 1) and `IsTimeVaryingContracting`
  (Definition 1, Assumption 2), for every `t ≤ T`, `δ ∈ (0, 1)`, and `ε ∈ (0, 1)`,
  `P(‖X_t - x_t‖_{M_t} ≤ r_{δ, t}) ≥ 1 - δ` where
  `r_{δ, t} = √(exp(2 ψ_t) Ψ_t (ε₁ n + ε₂ log(1/δ)))`.

## Main declarations

* `Papers.arxiv_2604_01403.singleTime_concentration_bound`.

## Source correspondence

* `main.tex` (`arXiv:2604.01403v1`):
  Theorem 1, Eq. (7), Eq. (14), Eq. (16).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_01403

/-- Under `HasUniformDiffusionBound` and `IsTimeVaryingContracting`, for any `t ≤ T`,
`δ ∈ (0, 1)`, and `ε ∈ (0, 1)`, the stochastic state `X_t` concentrates around the nominal state
`x_t` with `P(‖X_t - x_t‖_{M_t} ≤ singleTimeRadius M σ c δ ε t) ≥ 1 - δ`. -/
theorem singleTime_concentration_bound {n p m : ℕ} [NeZero n] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {sde : ControlledItoSDE n p m}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {T : ℝ≥0} {X₀ : EuclideanSpace ℝ (Fin n)} {X : Fin n → ℝ≥0 → Ω → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hassoc : AssociatedTrajectories sde ℱ B P T X₀ X x)
    {σ : ℝ} (hg : HasUniformDiffusionBound sde T σ)
    {c : ℝ → ℝ} {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    (hcon : IsTimeVaryingContracting sde T c M Mdot Jf)
    {t : ℝ≥0} (ht : t ≤ T) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsSingleTimeConcentrationBound P M X x t δ
      (singleTimeRadius (n := n) M σ c δ ε (t : ℝ)) := by
  have hB := (hassoc.ito_coord ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).isFilteredIndepPreBrownian
  have hprob := hB.isProbabilityMeasure
  have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  have hpsd : (M (t : ℝ)).PosSemidef := (hcon.metric_posDef (t : ℝ) ht_mem).posSemidef
  have hΨ_nn : 0 ≤ scaledDiffusionEnergy M σ c (t : ℝ) := by
    rw [scaledDiffusionEnergy_def]
    exact intervalIntegral.integral_nonneg t.coe_nonneg fun τ _ ↦
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  let ϑ : ℝ := Real.sqrt (Real.exp (2 * cumulativeContractionRate c (t : ℝ)) *
    scaledDiffusionEnergy M σ c (t : ℝ))
  have hϑ_nn : 0 ≤ ϑ := Real.sqrt_nonneg _
  have hϑ_sq : ϑ ^ 2 =
      Real.exp (2 * cumulativeContractionRate c (t : ℝ)) * scaledDiffusionEnergy M σ c (t : ℝ) :=
    Real.sq_sqrt (mul_nonneg (Real.exp_pos _).le hΨ_nn)
  have hmgf (lam' : ℝ) :
      Integrable (fun ω ↦ weightedSphericalAMGF (M (t : ℝ)) lam' (stateAt X t ω - x (t : ℝ))) P ∧
      (∫ ω, weightedSphericalAMGF (M (t : ℝ)) lam' (stateAt X t ω - x (t : ℝ)) ∂P) ≤
        Real.exp (lam' ^ 2 * ϑ ^ 2 / 2) := by
    let lam : ℝ := lam' * Real.exp (cumulativeContractionRate c (t : ℝ))
    obtain ⟨_, _, _, _, hint_all, hexp_all⟩ :=
      amgfExpMultiplier_stopped_supermartingale hassoc hg hcon lam
    have hmin : min t T = t := min_eq_left ht
    have hlam_eq : lam * Real.exp (-cumulativeContractionRate c (t : ℝ)) = lam' := by
      dsimp only [lam]
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    let c₀ : ℝ := Real.exp (-(1 / 2 : ℝ) * lam ^ 2 * scaledDiffusionEnergy M σ c (t : ℝ))
    have hc₀_pos : 0 < c₀ := Real.exp_pos _
    have hint_t : Integrable (fun ω ↦ c₀ *
        weightedSphericalAMGF (M (t : ℝ)) lam' (stateAt X t ω - x (t : ℝ))) P := by
      simpa only [hmin, amgfExpMultiplier_def, hlam_eq, c₀] using hint_all t
    have hint_w : Integrable
        (fun ω ↦ weightedSphericalAMGF (M (t : ℝ)) lam' (stateAt X t ω - x (t : ℝ))) P := by
      simpa only [inv_mul_cancel_left₀ hc₀_pos.ne'] using hint_t.const_mul c₀⁻¹
    refine ⟨hint_w, ?_⟩
    have hexp_t : c₀ *
        (∫ ω, weightedSphericalAMGF (M (t : ℝ)) lam' (stateAt X t ω - x (t : ℝ)) ∂P) ≤ 1 := by
      rw [← integral_const_mul]
      simpa only [hmin, amgfExpMultiplier_def, hlam_eq, c₀] using hexp_all t
    have hexp_inv :
        (∫ ω, weightedSphericalAMGF (M (t : ℝ)) lam' (stateAt X t ω - x (t : ℝ)) ∂P) ≤ c₀⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_left hexp_t (inv_nonneg.mpr hc₀_pos.le)
      rwa [inv_mul_cancel_left₀ hc₀_pos.ne', mul_one] at h1
    have hc₀_inv : c₀⁻¹ = Real.exp (lam' ^ 2 * ϑ ^ 2 / 2) := by
      dsimp only [c₀, lam]
      rw [← Real.exp_neg, hϑ_sq]
      congr 1
      rw [mul_pow, ← Real.exp_nat_mul]
      simp only [Nat.cast_ofNat]
      ring
    rwa [hc₀_inv] at hexp_inv
  have hconc := amgf_subgaussian_concentration hpsd (fun lam' ↦ (hmgf lam').1)
    hϑ_nn hδ0 hδ1 hε0 hε1 (fun lam' ↦ (hmgf lam').2)
  have hrad : ϑ * Real.sqrt (epsOne ε * (n : ℝ) + epsTwo ε * Real.log (1 / δ)) =
      singleTimeRadius (n := n) M σ c δ ε (t : ℝ) := by
    dsimp only [ϑ]
    rw [← Real.sqrt_mul (mul_nonneg (Real.exp_pos _).le hΨ_nn), singleTimeRadius_def]
  rw [isSingleTimeConcentrationBound_iff, ← hrad]
  exact hconc

end Papers.arxiv_2604_01403
