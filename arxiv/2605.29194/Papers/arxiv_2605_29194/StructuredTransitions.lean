module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Berman, Tobias Blickhan, Benjamin
   Peherstorfer, "Stochastic Lifting for Generating Trajectories of Stochastic Physical
   Systems", arXiv:2605.29194 (v1), https://arxiv.org/abs/2605.29194. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_29194.Defs

import PaperLib.MeasureTheory.Constructions.CaratheodoryJoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2605_29194.WassersteinGluing
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Structured Transition Maps, Empirical `W₂²` Triangle Decomposition, and Rate Condition `(A4)`

Empirical pushforward identity, squared `W₂` triangle decomposition,
pointwise and pushforward `W₂²` contraction bounds for residual (`x + dt • R(x, ξ)`) and
discretized-SDE (`x + dt • b(x) + ε • σ(ξ)`) transition maps, empirical Wasserstein-2
convergence rate condition `(A4)`, and Carathéodory Bochner integrability for `arXiv:2605.29194v1`.

## Main declarations

* `Papers.arxiv_2605_29194.map_empiricalInput_eq_empiricalOutput`,
  `Papers.arxiv_2605_29194.wasserstein2Dist_generated_le_add`,
  `Papers.arxiv_2605_29194.wasserstein2Sq_generated_le_two_mul_add`,
  `Papers.arxiv_2605_29194.wasserstein2Sq_generated_le_two_mul_lip_sq_add`: empirical pushforward
  under interpolation and triangle decomposition `\label{eq:appdx:triangle}`.
* `Papers.arxiv_2605_29194.norm_residualTransition_sub_sq_le`,
  `Papers.arxiv_2605_29194.lipschitzWith_residualTransition`,
  `Papers.arxiv_2605_29194.wasserstein2Sq_map_residualTransition_le`: residual transition
  Lipschitz and `W₂²` pushforward contraction estimates.
* `Papers.arxiv_2605_29194.norm_sdeTransition_sub_sq_le_three_mul`,
  `Papers.arxiv_2605_29194.norm_sdeTransition_sub_sq_le_two_mul`,
  `Papers.arxiv_2605_29194.lipschitzWith_sdeTransition`,
  `Papers.arxiv_2605_29194.wasserstein2Sq_map_sdeTransition_le`,
  `Papers.arxiv_2605_29194.wasserstein2Sq_generated_residualTransition_le`,
  `Papers.arxiv_2605_29194.wasserstein2Sq_generated_sdeTransition_le`: discretized-SDE
  transition estimates and pointwise generated empirical `W₂²` bounds for structured maps.
* `Papers.arxiv_2605_29194.HasEmpiricalW2Rate`,
  `Papers.arxiv_2605_29194.HasEmpiricalW2Rate.integral_wasserstein2Sq_le`,
  `Papers.arxiv_2605_29194.integrableOn_wasserstein2Sq_interpolator`,
  `Papers.arxiv_2605_29194.wasserstein2Sq_le_dim_of_mem_unitCube`,
  `Papers.arxiv_2605_29194.integrable_wasserstein2Sq_interpolator_of_unitCube`,
  `Papers.arxiv_2605_29194.discreteMeasure`,
  `Papers.arxiv_2605_29194.hasEmpiricalW2Rate_discreteMeasure`: empirical Wasserstein-2
  rate condition `(A4)`, event-restricted and `[0, 1]ⁿ` Bochner integrability via Carathéodory
  joint measurability, and explicit `(A4)` rate verification for finitely supported measures.

## Source correspondence

* `main.tex` (`arXiv:2605.29194v1`):
  lines 275–288, lines 678–686 (`(A2)–(A4)`), and lines 711–778
  (`\label{eq:appdx:triangle}` and structured-transition pushforward estimates).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_29194

/-! ### Empirical pushforward and triangle decomposition (`main.tex:711–725`) -/

/-- Under single-step interpolation `F(xCurr i, xi i) = xNext i`, pushing forward the paired
empirical measure `N⁻¹ ∑ δ_{(xCurr i, xi i)}` through `F` yields `sampleEmpiricalMeasure xNext`. -/
theorem map_empiricalInput_eq_empiricalOutput {M n d : ℕ} [NeZero M]
    {F : LiftedSpace n d → StateSpace n} (hF : Measurable F) {xCurr xNext : Fin M → StateSpace n}
    {xi : Fin M → LabelSpace d} (hInt : InterpolatesStep F xCurr xNext xi) :
    (sampleEmpiricalMeasure (fun i ↦ mkLifted (xCurr i) (xi i))).map F =
      sampleEmpiricalMeasure xNext := by
  rw [map_sampleEmpiricalMeasure hF]
  refine congrArg sampleEmpiricalMeasure (funext fun i ↦ ?_)
  exact (interpolatesStep_iff.mp hInt) i

/-- Triangle inequality in `W₂` decomposing the error between generated test samples `F_# η̃_t`
and real next-state test samples `ρ̃_{t+1}` into input mismatch plus empirical next-state
variation. -/
theorem wasserstein2Dist_generated_le_add {M tildeM n d : ℕ} [NeZero M] [NeZero tildeM]
    {F : LiftedSpace n d → StateSpace n} (hF : Measurable F)
    {hatXCurr hatXNext : Fin M → StateSpace n} {hatXi : Fin M → LabelSpace d}
    (hInt : InterpolatesStep F hatXCurr hatXNext hatXi)
    {tildeXCurr tildeXNext : Fin tildeM → StateSpace n} {tildeXi : Fin tildeM → LabelSpace d} :
    let hatEta := sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i) (hatXi i))
    let tildeEta := sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i) (tildeXi i))
    let hatRhoNext := sampleEmpiricalMeasure (fun i ↦ F (mkLifted (tildeXCurr i) (tildeXi i)))
    let tildeRhoNext := sampleEmpiricalMeasure tildeXNext
    let trainRhoNext := sampleEmpiricalMeasure hatXNext
    wasserstein2Dist hatRhoNext tildeRhoNext ≤
      wasserstein2Dist (tildeEta.map F) (hatEta.map F) +
        wasserstein2Dist trainRhoNext tildeRhoNext := by
  intro hatEta tildeEta hatRhoNext tildeRhoNext trainRhoNext
  have h1 : hatRhoNext = tildeEta.map F := by
    rw [map_sampleEmpiricalMeasure hF]; rfl
  have h2 : trainRhoNext = hatEta.map F :=
    (map_empiricalInput_eq_empiricalOutput hF hInt).symm
  rw [h1, h2]
  have hf1 : TauCeti.HasFiniteMoment 2 (tildeEta.map F) := by
    rw [← h1]; exact hasFiniteMoment_sampleEmpiricalMeasure _
  have hf2 : TauCeti.HasFiniteMoment 2 (hatEta.map F) := by
    rw [← h2]; exact hasFiniteMoment_sampleEmpiricalMeasure _
  exact wasserstein2Dist_triangle hf1 hf2 (hasFiniteMoment_sampleEmpiricalMeasure _)

/-- Squared triangle inequality for generated empirical `W₂²`:
`W₂(ρ̂_{t+1}, ρ̃_{t+1})² ≤ 2 W₂(F_# η̃_t, F_# η̂_t)² + 2 W₂(ρ̂_{t+1}^train, ρ̃_{t+1})²`. -/
theorem wasserstein2Sq_generated_le_two_mul_add {M tildeM n d : ℕ} [NeZero M] [NeZero tildeM]
    {F : LiftedSpace n d → StateSpace n} (hF : Measurable F)
    {hatXCurr hatXNext : Fin M → StateSpace n} {hatXi : Fin M → LabelSpace d}
    (hInt : InterpolatesStep F hatXCurr hatXNext hatXi)
    {tildeXCurr tildeXNext : Fin tildeM → StateSpace n} {tildeXi : Fin tildeM → LabelSpace d} :
    let hatEta := sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i) (hatXi i))
    let tildeEta := sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i) (tildeXi i))
    let hatRhoNext := sampleEmpiricalMeasure (fun i ↦ F (mkLifted (tildeXCurr i) (tildeXi i)))
    let tildeRhoNext := sampleEmpiricalMeasure tildeXNext
    let trainRhoNext := sampleEmpiricalMeasure hatXNext
    wasserstein2Sq hatRhoNext tildeRhoNext ≤
      2 * wasserstein2Sq (tildeEta.map F) (hatEta.map F) +
        2 * wasserstein2Sq trainRhoNext tildeRhoNext := by
  intro hatEta tildeEta hatRhoNext tildeRhoNext trainRhoNext
  have htri := wasserstein2Dist_generated_le_add hF hInt
    (tildeXCurr := tildeXCurr) (tildeXNext := tildeXNext) (tildeXi := tildeXi)
  dsimp only at htri
  rw [wasserstein2Sq_def, wasserstein2Sq_def, wasserstein2Sq_def]
  nlinarith [wasserstein2Dist_nonneg
      (sampleEmpiricalMeasure (fun i ↦ F (mkLifted (tildeXCurr i) (tildeXi i))))
      (sampleEmpiricalMeasure tildeXNext),
    sq_nonneg (wasserstein2Dist (tildeEta.map F) (hatEta.map F) -
      wasserstein2Dist (sampleEmpiricalMeasure hatXNext) (sampleEmpiricalMeasure tildeXNext))]

/-- Combined squared triangle and Lipschitz pushforward inequality:
`W₂(ρ̂_{t+1}, ρ̃_{t+1})² ≤ 2 L_F² W₂(η̂_t, η̃_t)² + 2 W₂(ρ̂_{t+1}^train, ρ̃_{t+1})²`. -/
theorem wasserstein2Sq_generated_le_two_mul_lip_sq_add {M tildeM n d : ℕ}
    [NeZero M] [NeZero tildeM] {F : LiftedSpace n d → StateSpace n} {L_F : ℝ≥0}
    (hF_lip : LipschitzWith L_F F) {hatXCurr hatXNext : Fin M → StateSpace n}
    {hatXi : Fin M → LabelSpace d} (hInt : InterpolatesStep F hatXCurr hatXNext hatXi)
    {tildeXCurr tildeXNext : Fin tildeM → StateSpace n}
    {tildeXi : Fin tildeM → LabelSpace d} :
    wasserstein2Sq
      (sampleEmpiricalMeasure (fun i ↦ F (mkLifted (tildeXCurr i) (tildeXi i))))
      (sampleEmpiricalMeasure tildeXNext) ≤
      2 * (L_F : ℝ) ^ 2 * wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i) (hatXi i)))
        (sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i) (tildeXi i))) +
        2 * wasserstein2Sq
          (sampleEmpiricalMeasure hatXNext)
          (sampleEmpiricalMeasure tildeXNext) := by
  have htri := wasserstein2Sq_generated_le_two_mul_add hF_lip.continuous.measurable hInt
    (tildeXCurr := tildeXCurr) (tildeXNext := tildeXNext) (tildeXi := tildeXi)
  dsimp only at htri
  have hpush := wasserstein2Sq_map_le_mul hF_lip
    (hasFiniteMoment_sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i) (tildeXi i)))
    (hasFiniteMoment_sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i) (hatXi i)))
  rw [wasserstein2Sq_symm
    (sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i) (tildeXi i)))
    (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i) (hatXi i)))] at hpush
  nlinarith [wasserstein2Sq_nonneg
    (sampleEmpiricalMeasure hatXNext) (sampleEmpiricalMeasure tildeXNext)]

/-! ### Structured-transition pointwise and `W₂²` pushforward bounds (`main.tex:751–778`) -/

/-- Pointwise squared difference bound for residual transitions `F(x, ξ) = x + dt • R(x, ξ)`. -/
theorem norm_residualTransition_sub_sq_le {n d : ℕ} {dt : ℝ}
    {R : LiftedSpace n d → StateSpace n} {L_R : ℝ≥0} (hR : LipschitzWith L_R R)
    (z₁ z₂ : LiftedSpace n d) :
    ‖residualTransition dt R z₁ - residualTransition dt R z₂‖ ^ 2 ≤
      2 * ‖fstLifted z₁ - fstLifted z₂‖ ^ 2 + 2 * dt ^ 2 * (L_R : ℝ) ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
  rw [residualTransition_apply, residualTransition_apply]
  have hsub : fstLifted z₁ + dt • R z₁ - (fstLifted z₂ + dt • R z₂) =
      (fstLifted z₁ - fstLifted z₂) + dt • (R z₁ - R z₂) := by
    rw [smul_sub]; abel
  rw [hsub]
  have htri : ‖(fstLifted z₁ - fstLifted z₂) + dt • (R z₁ - R z₂)‖ ≤
      ‖fstLifted z₁ - fstLifted z₂‖ + |dt| * ‖R z₁ - R z₂‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
  have hsq : ‖(fstLifted z₁ - fstLifted z₂) + dt • (R z₁ - R z₂)‖ ^ 2 ≤
      (‖fstLifted z₁ - fstLifted z₂‖ + |dt| * ‖R z₁ - R z₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have htwo : (‖fstLifted z₁ - fstLifted z₂‖ + |dt| * ‖R z₁ - R z₂‖) ^ 2 ≤
      2 * ‖fstLifted z₁ - fstLifted z₂‖ ^ 2 + 2 * (|dt| * ‖R z₁ - R z₂‖) ^ 2 := by
    nlinarith [sq_nonneg (‖fstLifted z₁ - fstLifted z₂‖ - |dt| * ‖R z₁ - R z₂‖)]
  have hR_dist : ‖R z₁ - R z₂‖ ≤ (L_R : ℝ) * ‖z₁ - z₂‖ := by
    simpa [dist_eq_norm] using hR.dist_le_mul z₁ z₂
  have hR_sq : ‖R z₁ - R z₂‖ ^ 2 ≤ (L_R : ℝ) ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hR_dist 2
  calc ‖(fstLifted z₁ - fstLifted z₂) + dt • (R z₁ - R z₂)‖ ^ 2
      ≤ 2 * ‖fstLifted z₁ - fstLifted z₂‖ ^ 2 + 2 * (|dt| * ‖R z₁ - R z₂‖) ^ 2 := hsq.trans htwo
    _ = 2 * ‖fstLifted z₁ - fstLifted z₂‖ ^ 2 + 2 * dt ^ 2 * ‖R z₁ - R z₂‖ ^ 2 := by
      rw [mul_pow, sq_abs, mul_assoc]
    _ ≤ 2 * ‖fstLifted z₁ - fstLifted z₂‖ ^ 2 + 2 * dt ^ 2 * ((L_R : ℝ) ^ 2 * ‖z₁ - z₂‖ ^ 2) :=
      by gcongr
    _ = 2 * ‖fstLifted z₁ - fstLifted z₂‖ ^ 2 + 2 * dt ^ 2 * (L_R : ℝ) ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
      ring

/-- Global Lipschitz bound `√(2 (1 + dt² L_R²))` for `residualTransition dt R`. -/
theorem lipschitzWith_residualTransition {n d : ℕ} {dt : ℝ}
    {R : LiftedSpace n d → StateSpace n} {L_R : ℝ≥0} (hR : LipschitzWith L_R R) :
    LipschitzWith ⟨√(2 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2)), Real.sqrt_nonneg _⟩
      (residualTransition dt R) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  change dist (residualTransition dt R z₁) (residualTransition dt R z₂) ≤
    √(2 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2)) * dist z₁ z₂
  rw [dist_eq_norm, dist_eq_norm]
  have hfst : ‖fstLifted z₁ - fstLifted z₂‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
    rw [← fstLifted_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fstLifted_le (z₁ - z₂)) 2
  have hsq : ‖residualTransition dt R z₁ - residualTransition dt R z₂‖ ^ 2 ≤
      (2 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2)) * ‖z₁ - z₂‖ ^ 2 := by
    calc ‖residualTransition dt R z₁ - residualTransition dt R z₂‖ ^ 2
        ≤ 2 * ‖fstLifted z₁ - fstLifted z₂‖ ^ 2 + 2 * dt ^ 2 * (L_R : ℝ) ^ 2 * ‖z₁ - z₂‖ ^ 2 :=
          norm_residualTransition_sub_sq_le hR z₁ z₂
      _ ≤ 2 * ‖z₁ - z₂‖ ^ 2 + 2 * dt ^ 2 * (L_R : ℝ) ^ 2 * ‖z₁ - z₂‖ ^ 2 := by gcongr
      _ = (2 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2)) * ‖z₁ - z₂‖ ^ 2 := by ring
  have hnonneg : 0 ≤ 2 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2) := by positivity
  calc ‖residualTransition dt R z₁ - residualTransition dt R z₂‖
      = √(‖residualTransition dt R z₁ - residualTransition dt R z₂‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(2 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2) * ‖z₁ - z₂‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(2 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2)) * ‖z₁ - z₂‖ := by
        rw [Real.sqrt_mul hnonneg, Real.sqrt_sq (norm_nonneg _)]

/-- Pushforward contraction for `residualTransition dt R`:
`W₂((residualTransition dt R)_# μ, (residualTransition dt R)_# ν)² ≤ 2 (1 + dt² L_R²) W₂(μ, ν)²`.
-/
theorem wasserstein2Sq_map_residualTransition_le {n d : ℕ} {dt : ℝ}
    {R : LiftedSpace n d → StateSpace n} {L_R : ℝ≥0} (hR : LipschitzWith L_R R)
    {μ ν : Measure (LiftedSpace n d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    wasserstein2Sq (μ.map (residualTransition dt R)) (ν.map (residualTransition dt R)) ≤
      2 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2) * wasserstein2Sq μ ν := by
  have h := wasserstein2Sq_map_le_mul (lipschitzWith_residualTransition (dt := dt) hR) hμ hν
  change _ ≤ (√(2 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2))) ^ 2 * wasserstein2Sq μ ν at h
  rwa [Real.sq_sqrt (by positivity : 0 ≤ 2 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2))] at h

/-- Three-term pointwise squared difference bound for `F(x, ξ) = x + dt • b(x) + ε • σ(ξ)`. -/
theorem norm_sdeTransition_sub_sq_le_three_mul {n d : ℕ} {dt ε : ℝ}
    {b : StateSpace n → StateSpace n} {L_b : ℝ≥0} (hb : LipschitzWith L_b b)
    {σ : LabelSpace d → StateSpace n} {L_σ : ℝ≥0} (hσ : LipschitzWith L_σ σ)
    (z₁ z₂ : LiftedSpace n d) :
    ‖sdeTransition dt b ε σ z₁ - sdeTransition dt b ε σ z₂‖ ^ 2 ≤
      3 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2) * ‖fstLifted z₁ - fstLifted z₂‖ ^ 2 +
        3 * ε ^ 2 * (L_σ : ℝ) ^ 2 * ‖sndLifted z₁ - sndLifted z₂‖ ^ 2 := by
  rw [sdeTransition_apply, sdeTransition_apply]
  have hsub : fstLifted z₁ + dt • b (fstLifted z₁) + ε • σ (sndLifted z₁) -
      (fstLifted z₂ + dt • b (fstLifted z₂) + ε • σ (sndLifted z₂)) =
      (fstLifted z₁ - fstLifted z₂) +
        (dt • (b (fstLifted z₁) - b (fstLifted z₂)) +
          ε • (σ (sndLifted z₁) - σ (sndLifted z₂))) := by
    rw [smul_sub, smul_sub]; abel
  rw [hsub]
  let u := ‖fstLifted z₁ - fstLifted z₂‖
  let v := |dt| * ‖b (fstLifted z₁) - b (fstLifted z₂)‖
  let w := |ε| * ‖σ (sndLifted z₁) - σ (sndLifted z₂)‖
  have htri : ‖(fstLifted z₁ - fstLifted z₂) +
      (dt • (b (fstLifted z₁) - b (fstLifted z₂)) +
        ε • (σ (sndLifted z₁) - σ (sndLifted z₂)))‖ ≤ u + v + w := by
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖dt • (b (fstLifted z₁) - b (fstLifted z₂)) +
        ε • (σ (sndLifted z₁) - σ (sndLifted z₂))‖ ≤ v + w := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have hsq : ‖(fstLifted z₁ - fstLifted z₂) +
      (dt • (b (fstLifted z₁) - b (fstLifted z₂)) +
        ε • (σ (sndLifted z₁) - σ (sndLifted z₂)))‖ ^ 2 ≤ (u + v + w) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hthree : (u + v + w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := by
    nlinarith [sq_nonneg (u - v), sq_nonneg (u - w), sq_nonneg (v - w)]
  have hb_dist : ‖b (fstLifted z₁) - b (fstLifted z₂)‖ ≤ (L_b : ℝ) * u := by
    simpa [u, dist_eq_norm] using hb.dist_le_mul (fstLifted z₁) (fstLifted z₂)
  have hσ_dist : ‖σ (sndLifted z₁) - σ (sndLifted z₂)‖ ≤
      (L_σ : ℝ) * ‖sndLifted z₁ - sndLifted z₂‖ := by
    simpa [dist_eq_norm] using hσ.dist_le_mul (sndLifted z₁) (sndLifted z₂)
  have hv2 : v ^ 2 ≤ dt ^ 2 * (L_b : ℝ) ^ 2 * u ^ 2 := by
    dsimp only [v]; rw [mul_pow, sq_abs]
    have hsq_b := pow_le_pow_left₀ (norm_nonneg _) hb_dist 2
    rw [mul_pow] at hsq_b
    nlinarith [sq_nonneg dt]
  have hw2 : w ^ 2 ≤ ε ^ 2 * (L_σ : ℝ) ^ 2 * ‖sndLifted z₁ - sndLifted z₂‖ ^ 2 := by
    dsimp only [w]; rw [mul_pow, sq_abs]
    have hsq_s := pow_le_pow_left₀ (norm_nonneg _) hσ_dist 2
    rw [mul_pow] at hsq_s
    nlinarith [sq_nonneg ε]
  nlinarith [hsq, hthree, hv2, hw2]

/-- Sharp two-term Euclidean Cauchy–Schwarz pointwise bound for `sdeTransition`:
`‖F(z₁) - F(z₂)‖² ≤ 2 (1 + dt² L_b² + ε² L_σ²) ‖z₁ - z₂‖²`. -/
theorem norm_sdeTransition_sub_sq_le_two_mul {n d : ℕ} {dt ε : ℝ}
    {b : StateSpace n → StateSpace n} {L_b : ℝ≥0} (hb : LipschitzWith L_b b)
    {σ : LabelSpace d → StateSpace n} {L_σ : ℝ≥0} (hσ : LipschitzWith L_σ σ)
    (z₁ z₂ : LiftedSpace n d) :
    ‖sdeTransition dt b ε σ z₁ - sdeTransition dt b ε σ z₂‖ ^ 2 ≤
      2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2) * ‖z₁ - z₂‖ ^ 2 := by
  rw [sdeTransition_apply, sdeTransition_apply]
  have hsub : fstLifted z₁ + dt • b (fstLifted z₁) + ε • σ (sndLifted z₁) -
      (fstLifted z₂ + dt • b (fstLifted z₂) + ε • σ (sndLifted z₂)) =
      (fstLifted z₁ - fstLifted z₂) + dt • (b (fstLifted z₁) - b (fstLifted z₂)) +
        ε • (σ (sndLifted z₁) - σ (sndLifted z₂)) := by
    rw [smul_sub, smul_sub]; abel
  rw [hsub]
  let dx := ‖fstLifted z₁ - fstLifted z₂‖
  let dxi := ‖sndLifted z₁ - sndLifted z₂‖
  have hb_dist : ‖b (fstLifted z₁) - b (fstLifted z₂)‖ ≤ (L_b : ℝ) * dx := by
    simpa [dx, dist_eq_norm] using hb.dist_le_mul (fstLifted z₁) (fstLifted z₂)
  have hσ_dist : ‖σ (sndLifted z₁) - σ (sndLifted z₂)‖ ≤ (L_σ : ℝ) * dxi := by
    simpa [dxi, dist_eq_norm] using hσ.dist_le_mul (sndLifted z₁) (sndLifted z₂)
  have htri : ‖(fstLifted z₁ - fstLifted z₂) + dt • (b (fstLifted z₁) - b (fstLifted z₂)) +
      ε • (σ (sndLifted z₁) - σ (sndLifted z₂))‖ ≤
      (1 + |dt| * (L_b : ℝ)) * dx + (|ε| * (L_σ : ℝ)) * dxi := by
    have h1 := norm_add_le
      ((fstLifted z₁ - fstLifted z₂) + dt • (b (fstLifted z₁) - b (fstLifted z₂)))
      (ε • (σ (sndLifted z₁) - σ (sndLifted z₂)))
    have h1a := norm_add_le (fstLifted z₁ - fstLifted z₂)
      (dt • (b (fstLifted z₁) - b (fstLifted z₂)))
    rw [norm_smul, Real.norm_eq_abs] at h1 h1a
    have h2 : |dt| * ‖b (fstLifted z₁) - b (fstLifted z₂)‖ ≤ |dt| * ((L_b : ℝ) * dx) :=
      mul_le_mul_of_nonneg_left hb_dist (abs_nonneg dt)
    have h3 : |ε| * ‖σ (sndLifted z₁) - σ (sndLifted z₂)‖ ≤ |ε| * ((L_σ : ℝ) * dxi) :=
      mul_le_mul_of_nonneg_left hσ_dist (abs_nonneg ε)
    linarith
  have hsq : ‖(fstLifted z₁ - fstLifted z₂) + dt • (b (fstLifted z₁) - b (fstLifted z₂)) +
      ε • (σ (sndLifted z₁) - σ (sndLifted z₂))‖ ^ 2 ≤
      ((1 + |dt| * (L_b : ℝ)) * dx + (|ε| * (L_σ : ℝ)) * dxi) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : ((1 + |dt| * (L_b : ℝ)) * dx + (|ε| * (L_σ : ℝ)) * dxi) ^ 2 ≤
      ((1 + |dt| * (L_b : ℝ)) ^ 2 + (|ε| * (L_σ : ℝ)) ^ 2) * (dx ^ 2 + dxi ^ 2) := by
    nlinarith [sq_nonneg ((1 + |dt| * (L_b : ℝ)) * dxi - (|ε| * (L_σ : ℝ)) * dx)]
  have hcoeff : (1 + |dt| * (L_b : ℝ)) ^ 2 + (|ε| * (L_σ : ℝ)) ^ 2 ≤
      2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2) := by
    have h1 : (1 + |dt| * (L_b : ℝ)) ^ 2 ≤ 2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2) := by
      have hab : (1 - |dt| * (L_b : ℝ)) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith [sq_abs dt]
    have h2 : (|ε| * (L_σ : ℝ)) ^ 2 = ε ^ 2 * (L_σ : ℝ) ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg ε, sq_nonneg (L_σ : ℝ)]
  have hz_sq : dx ^ 2 + dxi ^ 2 = ‖z₁ - z₂‖ ^ 2 := by
    dsimp only [dx, dxi]
    rw [← fstLifted_sub, ← sndLifted_sub, norm_sq_lifted]
  have hdx_nonneg : 0 ≤ dx ^ 2 + dxi ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  calc ‖(fstLifted z₁ - fstLifted z₂) + dt • (b (fstLifted z₁) - b (fstLifted z₂)) +
        ε • (σ (sndLifted z₁) - σ (sndLifted z₂))‖ ^ 2
      ≤ ((1 + |dt| * (L_b : ℝ)) ^ 2 + (|ε| * (L_σ : ℝ)) ^ 2) * (dx ^ 2 + dxi ^ 2) :=
        hsq.trans hcs
    _ ≤ (2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2)) * (dx ^ 2 + dxi ^ 2) :=
      mul_le_mul_of_nonneg_right hcoeff hdx_nonneg
    _ = 2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2) * ‖z₁ - z₂‖ ^ 2 := by
      rw [hz_sq]

/-- Global Lipschitz bound `√(2 (1 + dt² L_b² + ε² L_σ²))` for `sdeTransition dt b ε σ`. -/
theorem lipschitzWith_sdeTransition {n d : ℕ} {dt ε : ℝ}
    {b : StateSpace n → StateSpace n} {L_b : ℝ≥0} (hb : LipschitzWith L_b b)
    {σ : LabelSpace d → StateSpace n} {L_σ : ℝ≥0} (hσ : LipschitzWith L_σ σ) :
    LipschitzWith ⟨√(2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2)),
      Real.sqrt_nonneg _⟩ (sdeTransition dt b ε σ) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  change dist (sdeTransition dt b ε σ z₁) (sdeTransition dt b ε σ z₂) ≤
    √(2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2)) * dist z₁ z₂
  rw [dist_eq_norm, dist_eq_norm]
  have hsq := norm_sdeTransition_sub_sq_le_two_mul (dt := dt) (ε := ε) hb hσ z₁ z₂
  have hnonneg : 0 ≤ 2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2) := by positivity
  calc ‖sdeTransition dt b ε σ z₁ - sdeTransition dt b ε σ z₂‖
      = √(‖sdeTransition dt b ε σ z₁ - sdeTransition dt b ε σ z₂‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2) * ‖z₁ - z₂‖ ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = √(2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2)) * ‖z₁ - z₂‖ := by
        rw [Real.sqrt_mul hnonneg, Real.sqrt_sq (norm_nonneg _)]

/-- Sharp pushforward contraction for `sdeTransition dt b ε σ`:
`W₂((sdeTransition dt b ε σ)_# μ, (sdeTransition dt b ε σ)_# ν)² ≤
2 (1 + dt² L_b² + ε² L_σ²) W₂(μ, ν)²`. -/
theorem wasserstein2Sq_map_sdeTransition_le {n d : ℕ} {dt ε : ℝ}
    {b : StateSpace n → StateSpace n} {L_b : ℝ≥0} (hb : LipschitzWith L_b b)
    {σ : LabelSpace d → StateSpace n} {L_σ : ℝ≥0} (hσ : LipschitzWith L_σ σ)
    {μ ν : Measure (LiftedSpace n d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    wasserstein2Sq (μ.map (sdeTransition dt b ε σ)) (ν.map (sdeTransition dt b ε σ)) ≤
      2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2) * wasserstein2Sq μ ν := by
  have h := wasserstein2Sq_map_le_mul (lipschitzWith_sdeTransition (dt := dt) (ε := ε) hb hσ) hμ hν
  change _ ≤ (√(2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2))) ^ 2 *
    wasserstein2Sq μ ν at h
  rwa [Real.sq_sqrt (by positivity : 0 ≤ 2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2))]
    at h

/-- Pointwise generated empirical `W₂²` bound for residual transitions
`F(x, ξ) = x + dt • R(x, ξ)`:
`W₂(ρ̂_{t+1}, ρ̃_{t+1})² ≤ 4 (1 + dt² L_R²) W₂(η̂_t, η̃_t)² + 2 W₂(ρ̂_{t+1}^train, ρ̃_{t+1})²`. -/
theorem wasserstein2Sq_generated_residualTransition_le {M tildeM n d : ℕ}
    [NeZero M] [NeZero tildeM] {dt : ℝ}
    {R : LiftedSpace n d → StateSpace n} {L_R : ℝ≥0} (hR : LipschitzWith L_R R)
    {hatXCurr hatXNext : Fin M → StateSpace n} {hatXi : Fin M → LabelSpace d}
    (hInt : InterpolatesStep (residualTransition dt R) hatXCurr hatXNext hatXi)
    {tildeXCurr tildeXNext : Fin tildeM → StateSpace n}
    {tildeXi : Fin tildeM → LabelSpace d} :
    wasserstein2Sq
      (sampleEmpiricalMeasure
        (fun i ↦ residualTransition dt R (mkLifted (tildeXCurr i) (tildeXi i))))
      (sampleEmpiricalMeasure tildeXNext) ≤
      4 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2) * wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i) (hatXi i)))
        (sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i) (tildeXi i))) +
        2 * wasserstein2Sq
          (sampleEmpiricalMeasure hatXNext)
          (sampleEmpiricalMeasure tildeXNext) := by
  have h := wasserstein2Sq_generated_le_two_mul_lip_sq_add
    (lipschitzWith_residualTransition (dt := dt) hR) hInt
    (tildeXCurr := tildeXCurr) (tildeXNext := tildeXNext) (tildeXi := tildeXi)
  change _ ≤ 2 * (√(2 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2))) ^ 2 * _ + _ at h
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * (1 + dt ^ 2 * (L_R : ℝ) ^ 2))] at h
  linarith

/-- Pointwise generated empirical `W₂²` bound for discretized-SDE transitions
`F(x, ξ) = x + dt • b(x) + ε • σ(ξ)`:
`W₂(ρ̂_{t+1}, ρ̃_{t+1})² ≤ 4 (1 + dt² L_b² + ε² L_σ²) W₂(η̂_t, η̃_t)² +`
`2 W₂(ρ̂_{t+1}^train, ρ̃_{t+1})²`. -/
theorem wasserstein2Sq_generated_sdeTransition_le {M tildeM n d : ℕ}
    [NeZero M] [NeZero tildeM] {dt ε : ℝ}
    {b : StateSpace n → StateSpace n} {L_b : ℝ≥0} (hb : LipschitzWith L_b b)
    {σ : LabelSpace d → StateSpace n} {L_σ : ℝ≥0} (hσ : LipschitzWith L_σ σ)
    {hatXCurr hatXNext : Fin M → StateSpace n} {hatXi : Fin M → LabelSpace d}
    (hInt : InterpolatesStep (sdeTransition dt b ε σ) hatXCurr hatXNext hatXi)
    {tildeXCurr tildeXNext : Fin tildeM → StateSpace n}
    {tildeXi : Fin tildeM → LabelSpace d} :
    wasserstein2Sq
      (sampleEmpiricalMeasure
        (fun i ↦ sdeTransition dt b ε σ (mkLifted (tildeXCurr i) (tildeXi i))))
      (sampleEmpiricalMeasure tildeXNext) ≤
      4 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2) * wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ mkLifted (hatXCurr i) (hatXi i)))
        (sampleEmpiricalMeasure (fun i ↦ mkLifted (tildeXCurr i) (tildeXi i))) +
        2 * wasserstein2Sq
          (sampleEmpiricalMeasure hatXNext)
          (sampleEmpiricalMeasure tildeXNext) := by
  have h := wasserstein2Sq_generated_le_two_mul_lip_sq_add
    (lipschitzWith_sdeTransition (dt := dt) (ε := ε) hb hσ) hInt
    (tildeXCurr := tildeXCurr) (tildeXNext := tildeXNext) (tildeXi := tildeXi)
  change _ ≤ 2 * (√(2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2))) ^ 2 * _ + _ at h
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * (1 + dt ^ 2 * (L_b : ℝ) ^ 2 + ε ^ 2 * (L_σ : ℝ) ^ 2))]
    at h
  linarith

/-! ### Empirical Wasserstein convergence rate `(A4)` and automatic integrability -/

/-- Empirical 2-Wasserstein convergence rate condition: `𝔼[W₂(μ, μ̂_N)²] ≤ C · N^{-2/α}` for
`N` i.i.d. draws from `μ`, stated universe-polymorphically on `Measure.pi (fun _ ↦ μ)`. -/
def HasEmpiricalW2Rate {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (C α : ℝ) : Prop :=
  0 < C ∧ 0 < α ∧
    ∀ (N : ℕ) [NeZero N],
      ∫ z : Fin N → X, wasserstein2Sq μ (sampleEmpiricalMeasure z)
        ∂(Measure.pi fun _ : Fin N ↦ μ) ≤ C * (N : ℝ) ^ (-2 / α)

theorem hasEmpiricalW2Rate_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (C α : ℝ) :
    HasEmpiricalW2Rate μ C α ↔
      0 < C ∧ 0 < α ∧
        ∀ (N : ℕ) [NeZero N],
          ∫ z : Fin N → X, wasserstein2Sq μ (sampleEmpiricalMeasure z)
            ∂(Measure.pi fun _ : Fin N ↦ μ) ≤ C * (N : ℝ) ^ (-2 / α) := by rfl

@[simp]
theorem hasEmpiricalW2Rate_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {C α : ℝ} :
    HasEmpiricalW2Rate μ C α ↔
      0 < C ∧ 0 < α ∧
        ∀ (N : ℕ) [NeZero N],
          ∫ z : Fin N → X, wasserstein2Sq μ (sampleEmpiricalMeasure z)
            ∂(Measure.pi fun _ : Fin N ↦ μ) ≤ C * (N : ℝ) ^ (-2 / α) := by rfl

theorem HasEmpiricalW2Rate.pos_const {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {C α : ℝ} (h : HasEmpiricalW2Rate μ C α) : 0 < C := h.1

theorem HasEmpiricalW2Rate.pos_exp {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {C α : ℝ} (h : HasEmpiricalW2Rate μ C α) : 0 < α := h.2.1

theorem HasEmpiricalW2Rate.bound {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {C α : ℝ} (h : HasEmpiricalW2Rate μ C α) (N : ℕ) [NeZero N] :
    ∫ z : Fin N → X, wasserstein2Sq μ (sampleEmpiricalMeasure z)
      ∂(Measure.pi fun _ : Fin N ↦ μ) ≤ C * (N : ℝ) ^ (-2 / α) := h.2.2 N

/-- Transfer of `HasEmpiricalW2Rate μ C α` to arbitrary i.i.d. samples `Z : Fin N → Ω → X` on any
probability space `(Ω, P)`. -/
theorem HasEmpiricalW2Rate.integral_wasserstein2Sq_le {X Ω : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) {C α : ℝ} (hRate : HasEmpiricalW2Rate μ C α)
    {N : ℕ} [NeZero N] {Z : Fin N → Ω → X} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ i, HasLaw (Z i) μ P) :
    ∫ ω, wasserstein2Sq μ (sampleEmpiricalMeasure (fun i ↦ Z i ω)) ∂P ≤
      C * (N : ℝ) ^ (-2 / α) := by
  have hpi : HasLaw (fun ω i ↦ Z i ω) (Measure.pi fun _ : Fin N ↦ μ) P :=
    hZ_indep.hasLaw_pi hZ_law
  have hint := hpi.integral_comp
    (continuous_wasserstein2Sq_sampleEmpiricalMeasure_right μ hμ N).aestronglyMeasurable
  dsimp [Function.comp_def] at hint
  rw [hint]
  exact hRate.bound N

/-- Automatic event-restricted Bochner integrability of the generated test empirical `W₂²`
discrepancy `ω ↦ W₂(ρ̂_{t+1}(ω), ρ̃_{t+1}(ω))²` on a measurable good event `E` on which `F ω` is
`L_F`-Lipschitz and interpolates the training step, proved via `G ω z := if ω ∈ E then F ω z else 0`
and Carathéodory joint measurability on `Ω × LiftedSpace n d`. -/
theorem integrableOn_wasserstein2Sq_interpolator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M tildeM n d : ℕ} [NeZero M] [NeZero tildeM]
    {hatXCurr hatXNext : Fin M → Ω → StateSpace n} {hatXi : Fin M → Ω → LabelSpace d}
    {tildeXCurr tildeXNext : Fin tildeM → Ω → StateSpace n}
    {tildeXi : Fin tildeM → Ω → LabelSpace d}
    {π : Measure (StateSpace n × StateSpace n)} [IsProbabilityMeasure π]
    {ν : Measure (LabelSpace d)} [IsProbabilityMeasure ν]
    (hπ₁ : TauCeti.HasFiniteMoment 2 (π.map Prod.fst))
    (hπ₂ : TauCeti.HasFiniteMoment 2 (π.map Prod.snd))
    (hν : TauCeti.HasFiniteMoment 2 ν)
    (hHatPair : ∀ i, HasLaw (fun ω ↦ (hatXCurr i ω, hatXNext i ω)) π P)
    (hHatXi : ∀ i, HasLaw (hatXi i) ν P)
    (hTildePair : ∀ i, HasLaw (fun ω ↦ (tildeXCurr i ω, tildeXNext i ω)) π P)
    (hTildeXi : ∀ i, HasLaw (tildeXi i) ν P)
    {E : Set Ω} (hE : MeasurableSet E)
    {F : Ω → LiftedSpace n d → StateSpace n} {L_F : ℝ≥0}
    (hF_meas : ∀ z : LiftedSpace n d, Measurable fun ω ↦ F ω z)
    (hF_lip : ∀ ω ∈ E, LipschitzWith L_F (F ω))
    (hF_int : ∀ ω ∈ E, InterpolatesStep (F ω) (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω)
      (fun i ↦ hatXi i ω)) :
    IntegrableOn (fun ω ↦ wasserstein2Sq
      (sampleEmpiricalMeasure (fun i ↦ F ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
      (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω))) E P := by
  classical
  let G : Ω → LiftedSpace n d → StateSpace n := fun ω z ↦ if ω ∈ E then F ω z else 0
  have hG_meas : ∀ z : LiftedSpace n d, Measurable fun ω ↦ G ω z := fun z ↦
    Measurable.ite hE (hF_meas z) measurable_const
  have hG_lip : ∀ ω, LipschitzWith L_F (G ω) := fun ω ↦ by
    by_cases hω : ω ∈ E
    · simpa [G, hω] using hF_lip ω hω
    · exact LipschitzWith.of_dist_le_mul fun _ _ ↦ by
        simp only [G, hω, ↓reduceIte, dist_zero_left, norm_zero]; positivity
  let seq := TopologicalSpace.denseSeq (LiftedSpace n d)
  have hd : DenseRange seq := TopologicalSpace.denseRange_denseSeq (LiftedSpace n d)
  have hG_joint : Measurable (fun p : Ω × LiftedSpace n d ↦ G p.1 p.2) :=
    MeasureTheory.measurable_of_continuous_right_of_measurable_denseSeq hd
      (fun ω ↦ (hG_lip ω).continuous) (fun i ↦ hG_meas (seq i))
  have hG_eval_aemeas : ∀ i : Fin tildeM,
      AEMeasurable (fun ω ↦ G ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))) P := fun i ↦ by
    have ht_curr : AEMeasurable (tildeXCurr i) P :=
      measurable_fst.comp_aemeasurable (hTildePair i).aemeasurable
    have ht_xi : AEMeasurable (tildeXi i) P := (hTildeXi i).aemeasurable
    exact hG_joint.comp_aemeasurable (aemeasurable_id.prodMk
      (measurable_uncurry_mkLifted.comp_aemeasurable (ht_curr.prodMk ht_xi)))
  have hGen_aemeas : AEMeasurable
      (fun ω ↦ fun i : Fin tildeM ↦ G ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))) P :=
    aemeasurable_pi_iff.mpr hG_eval_aemeas
  have hNext_aemeas : AEMeasurable (fun ω i ↦ tildeXNext i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ measurable_snd.comp_aemeasurable (hTildePair i).aemeasurable
  have hW_aestrong : AEStronglyMeasurable (fun ω ↦ wasserstein2Sq
      (sampleEmpiricalMeasure (fun i ↦ G ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
      (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω))) P :=
    (continuous_wasserstein2Sq_sampleEmpiricalMeasure_prod tildeM
      tildeM).aestronglyMeasurable.comp_aemeasurable (hGen_aemeas.prodMk hNext_aemeas)
  have hmp_fst : MeasurePreserving (Prod.fst : StateSpace n × StateSpace n → StateSpace n)
      π (π.map Prod.fst) :=
    ⟨measurable_fst, rfl⟩
  have hmp_snd : MeasurePreserving (Prod.snd : StateSpace n × StateSpace n → StateSpace n)
      π (π.map Prod.snd) :=
    ⟨measurable_snd, rfl⟩
  have hMem_hatCurr : ∀ i, Integrable (fun ω ↦ ‖hatXCurr i ω‖ ^ 2) P := fun i ↦
    (hmp_fst.fun_comp_hasLaw (hHatPair i)).integrable_comp
      ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hπ₁.memLp_id)
  have hMem_hatNext : ∀ i, Integrable (fun ω ↦ ‖hatXNext i ω‖ ^ 2) P := fun i ↦
    (hmp_snd.fun_comp_hasLaw (hHatPair i)).integrable_comp
      ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hπ₂.memLp_id)
  have hMem_hatXi : ∀ i, Integrable (fun ω ↦ ‖hatXi i ω‖ ^ 2) P := fun i ↦
    (hHatXi i).integrable_comp
      ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hν.memLp_id)
  have hMem_tildeCurr : ∀ i, Integrable (fun ω ↦ ‖tildeXCurr i ω‖ ^ 2) P := fun i ↦
    (hmp_fst.fun_comp_hasLaw (hTildePair i)).integrable_comp
      ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hπ₁.memLp_id)
  have hMem_tildeNext : ∀ i, Integrable (fun ω ↦ ‖tildeXNext i ω‖ ^ 2) P := fun i ↦
    (hmp_snd.fun_comp_hasLaw (hTildePair i)).integrable_comp
      ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hπ₂.memLp_id)
  have hMem_tildeXi : ∀ i, Integrable (fun ω ↦ ‖tildeXi i ω‖ ^ 2) P := fun i ↦
    (hTildeXi i).integrable_comp
      ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hν.memLp_id)
  let dom : Ω → ℝ := fun ω ↦
    2 * ((tildeM : ℝ)⁻¹ * ∑ i : Fin tildeM,
      (2 * ‖hatXNext 0 ω‖ ^ 2 + 4 * (L_F : ℝ) ^ 2 *
        (‖tildeXCurr i ω‖ ^ 2 + ‖tildeXi i ω‖ ^ 2 + ‖hatXCurr 0 ω‖ ^ 2 + ‖hatXi 0 ω‖ ^ 2))) +
    2 * ((tildeM : ℝ)⁻¹ * ∑ i : Fin tildeM, ‖tildeXNext i ω‖ ^ 2)
  have hDom_int : Integrable dom P := by
    refine Integrable.add ?_ ?_
    · refine Integrable.const_mul (Integrable.const_mul (integrable_finsetSum _ fun i _ ↦ ?_) _) 2
      exact ((hMem_hatNext 0).const_mul 2).add
        ((((((hMem_tildeCurr i).add (hMem_tildeXi i)).add (hMem_hatCurr 0)).add
          (hMem_hatXi 0)).const_mul (4 * (L_F : ℝ) ^ 2)))
    · exact Integrable.const_mul (Integrable.const_mul
        (integrable_finsetSum _ fun i _ ↦ hMem_tildeNext i) _) 2
  have hG_int : Integrable (fun ω ↦ wasserstein2Sq
      (sampleEmpiricalMeasure (fun i ↦ G ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
      (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω))) P := by
    refine hDom_int.mono' hW_aestrong (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (wasserstein2Sq_nonneg _ _)]
    have hbase := wasserstein2Sq_sampleEmpiricalMeasure_prod_le (0 : StateSpace n)
      (fun i ↦ G ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))) (fun i ↦ tildeXNext i ω)
    have hG_sq : ∀ i : Fin tildeM,
        dist (0 : StateSpace n) (G ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))) ^ 2 ≤
          2 * ‖hatXNext 0 ω‖ ^ 2 + 4 * (L_F : ℝ) ^ 2 *
            (‖tildeXCurr i ω‖ ^ 2 + ‖tildeXi i ω‖ ^ 2 + ‖hatXCurr 0 ω‖ ^ 2 + ‖hatXi 0 ω‖ ^ 2) := by
      intro i
      rw [dist_zero_left]
      by_cases hω : ω ∈ E
      · have hint0 : G ω (mkLifted (hatXCurr 0 ω) (hatXi 0 ω)) = hatXNext 0 ω := by
          simpa [G, hω] using (interpolatesStep_iff.mp (hF_int ω hω)) 0
        have hlip := (hG_lip ω).dist_le_mul (mkLifted (tildeXCurr i ω) (tildeXi i ω))
          (mkLifted (hatXCurr 0 ω) (hatXi 0 ω))
        rw [hint0, dist_eq_norm, dist_eq_norm] at hlip
        have hnorm : ‖G ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))‖ ≤
            ‖hatXNext 0 ω‖ + (L_F : ℝ) * ‖mkLifted (tildeXCurr i ω) (tildeXi i ω) -
              mkLifted (hatXCurr 0 ω) (hatXi 0 ω)‖ := by
          calc ‖G ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))‖
              = ‖hatXNext 0 ω +
                  (G ω (mkLifted (tildeXCurr i ω) (tildeXi i ω)) - hatXNext 0 ω)‖ := by simp
            _ ≤ ‖hatXNext 0 ω‖ +
                  ‖G ω (mkLifted (tildeXCurr i ω) (tildeXi i ω)) - hatXNext 0 ω‖ :=
                norm_add_le _ _
            _ ≤ ‖hatXNext 0 ω‖ + (L_F : ℝ) * ‖mkLifted (tildeXCurr i ω) (tildeXi i ω) -
                  mkLifted (hatXCurr 0 ω) (hatXi 0 ω)‖ := by linarith
        have hsq1 : ‖G ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))‖ ^ 2 ≤
            2 * ‖hatXNext 0 ω‖ ^ 2 + 2 * (L_F : ℝ) ^ 2 *
              ‖mkLifted (tildeXCurr i ω) (tildeXi i ω) -
                mkLifted (hatXCurr 0 ω) (hatXi 0 ω)‖ ^ 2 := by
          have hsq_pos := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          nlinarith [sq_nonneg (‖hatXNext 0 ω‖ - (L_F : ℝ) *
            ‖mkLifted (tildeXCurr i ω) (tildeXi i ω) - mkLifted (hatXCurr 0 ω) (hatXi 0 ω)‖)]
        have hz : ‖mkLifted (tildeXCurr i ω) (tildeXi i ω) -
            mkLifted (hatXCurr 0 ω) (hatXi 0 ω)‖ ^ 2 ≤
            2 * (‖tildeXCurr i ω‖ ^ 2 + ‖tildeXi i ω‖ ^ 2 +
              ‖hatXCurr 0 ω‖ ^ 2 + ‖hatXi 0 ω‖ ^ 2) := by
          rw [norm_sq_mkLifted_sub]
          have hx_sq : ‖tildeXCurr i ω - hatXCurr 0 ω‖ ^ 2 ≤
              2 * ‖tildeXCurr i ω‖ ^ 2 + 2 * ‖hatXCurr 0 ω‖ ^ 2 := by
            have htri := norm_sub_le (tildeXCurr i ω) (hatXCurr 0 ω)
            nlinarith [norm_nonneg (tildeXCurr i ω - hatXCurr 0 ω),
              sq_nonneg (‖tildeXCurr i ω‖ - ‖hatXCurr 0 ω‖)]
          have hxi_sq : ‖tildeXi i ω - hatXi 0 ω‖ ^ 2 ≤
              2 * ‖tildeXi i ω‖ ^ 2 + 2 * ‖hatXi 0 ω‖ ^ 2 := by
            have htri := norm_sub_le (tildeXi i ω) (hatXi 0 ω)
            nlinarith [norm_nonneg (tildeXi i ω - hatXi 0 ω),
              sq_nonneg (‖tildeXi i ω‖ - ‖hatXi 0 ω‖)]
          linarith
        nlinarith [sq_nonneg (L_F : ℝ)]
      · simp only [G, hω, ↓reduceIte, norm_zero]
        rw [zero_pow two_ne_zero]
        positivity
    refine hbase.trans ?_
    dsimp only [dom]
    gcongr with i
    · exact hG_sq i
    · simp [dist_zero_left]
  refine hG_int.integrableOn.congr_fun (fun ω hω ↦ ?_) hE
  dsimp only [G]
  simp only [hω, ↓reduceIte]

/-- Uniform diameter-squared bound `W₂(emp x, emp y)² ≤ n` for empirical measures supported inside
`unitCube n = [0, 1]ⁿ`. -/
theorem wasserstein2Sq_le_dim_of_mem_unitCube {tildeM n : ℕ} [NeZero tildeM]
    {x y : Fin tildeM → StateSpace n} (hx : ∀ i, x i ∈ unitCube n) (hy : ∀ i, y i ∈ unitCube n) :
    wasserstein2Sq (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y) ≤ (n : ℝ) := by
  have hbase := wasserstein2Sq_sampleEmpiricalMeasure_le_avg x y
  have hpt : ∀ i : Fin tildeM, dist (x i) (y i) ^ 2 ≤ (n : ℝ) := fun i ↦ by
    rw [dist_eq_norm]
    have hnorm := norm_sub_le_sqrt_of_mem_unitCube (hx i) (hy i)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
  have hsum : ∑ i : Fin tildeM, dist (x i) (y i) ^ 2 ≤ (tildeM : ℝ) * (n : ℝ) := by
    calc ∑ i : Fin tildeM, dist (x i) (y i) ^ 2
        ≤ ∑ _i : Fin tildeM, (n : ℝ) := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (tildeM : ℝ) * (n : ℝ) := by simp
  have hM_pos : (0 : ℝ) < (tildeM : ℝ) := Nat.cast_pos.mpr (NeZero.pos tildeM)
  calc wasserstein2Sq (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y)
      ≤ (tildeM : ℝ)⁻¹ * ∑ i : Fin tildeM, dist (x i) (y i) ^ 2 := hbase
    _ ≤ (tildeM : ℝ)⁻¹ * ((tildeM : ℝ) * (n : ℝ)) := by gcongr
    _ = (n : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]

/-- Full-space Bochner integrability of the generated test empirical `W₂²` discrepancy when `F ω`
is continuous for every `ω`, measurable in `ω`, takes values in `unitCube n`, and target states
`tildeXNext i ω` lie in `unitCube n` almost surely. -/
theorem integrable_wasserstein2Sq_interpolator_of_unitCube {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {tildeM n d : ℕ} [NeZero tildeM]
    {tildeXCurr tildeXNext : Fin tildeM → Ω → StateSpace n}
    {tildeXi : Fin tildeM → Ω → LabelSpace d}
    (hTildeCurr : ∀ i, AEMeasurable (tildeXCurr i) P)
    (hTildeNext : ∀ i, AEMeasurable (tildeXNext i) P)
    (hTildeXi : ∀ i, AEMeasurable (tildeXi i) P)
    {F : Ω → LiftedSpace n d → StateSpace n}
    (hF_meas : ∀ z : LiftedSpace n d, Measurable fun ω ↦ F ω z)
    (hF_cont : ∀ ω, Continuous (F ω))
    (hF_cube : ∀ ω z, F ω z ∈ unitCube n)
    (hNext_cube : ∀ᵐ ω ∂P, ∀ i, tildeXNext i ω ∈ unitCube n) :
    Integrable (fun ω ↦ wasserstein2Sq
      (sampleEmpiricalMeasure (fun i ↦ F ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
      (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω))) P := by
  let seq := TopologicalSpace.denseSeq (LiftedSpace n d)
  have hd : DenseRange seq := TopologicalSpace.denseRange_denseSeq (LiftedSpace n d)
  have hF_joint : Measurable (fun p : Ω × LiftedSpace n d ↦ F p.1 p.2) :=
    MeasureTheory.measurable_of_continuous_right_of_measurable_denseSeq hd hF_cont
      (fun i ↦ hF_meas (seq i))
  have hGen_aemeas : AEMeasurable
      (fun ω ↦ fun i : Fin tildeM ↦ F ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))) P :=
    aemeasurable_pi_iff.mpr fun i ↦
      hF_joint.comp_aemeasurable (aemeasurable_id.prodMk
        (measurable_uncurry_mkLifted.comp_aemeasurable
          ((hTildeCurr i).prodMk (hTildeXi i))))
  have hNext_aemeas : AEMeasurable (fun ω i ↦ tildeXNext i ω) P :=
    aemeasurable_pi_iff.mpr hTildeNext
  have hW_aestrong : AEStronglyMeasurable (fun ω ↦ wasserstein2Sq
      (sampleEmpiricalMeasure (fun i ↦ F ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
      (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω))) P :=
    (continuous_wasserstein2Sq_sampleEmpiricalMeasure_prod tildeM
      tildeM).aestronglyMeasurable.comp_aemeasurable (hGen_aemeas.prodMk hNext_aemeas)
  refine (integrable_const (n : ℝ)).mono' hW_aestrong ?_
  filter_upwards [hNext_cube] with ω hω
  rw [Real.norm_of_nonneg (wasserstein2Sq_nonneg _ _)]
  exact wasserstein2Sq_le_dim_of_mem_unitCube (fun i ↦ hF_cube ω _) hω

/-! ### Empirical `W₂²` convergence rate `(A4)` for finitely supported measures -/

/-- Finite discrete measure `∑ s : ι, ENNReal.ofReal (w s) • Measure.dirac (x s)`. -/
noncomputable def discreteMeasure {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (x : ι → X) (w : ι → ℝ) : Measure X :=
  ∑ s : ι, ENNReal.ofReal (w s) • Measure.dirac (x s)

theorem discreteMeasure_def {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (x : ι → X) (w : ι → ℝ) :
    discreteMeasure x w = ∑ s : ι, ENNReal.ofReal (w s) • Measure.dirac (x s) := by rfl

theorem isProbabilityMeasure_discreteMeasure {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {x : ι → X} {w : ι → ℝ} (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s, w s = 1) :
    IsProbabilityMeasure (discreteMeasure x w) := by
  rw [isProbabilityMeasure_iff, discreteMeasure_def]
  simp [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hw_nn s), hw_sum]

theorem isFiniteMeasure_discreteMeasure {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (x : ι → X) (w : ι → ℝ) :
    IsFiniteMeasure (discreteMeasure x w) := by
  refine ⟨?_⟩
  rw [discreteMeasure_def, sum_apply]
  exact ENNReal.sum_lt_top.mpr fun s _ ↦
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem hasFiniteMoment_discreteMeasure {ι X : Type*} [Fintype ι] [Nonempty ι]
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {x : ι → X} {w : ι → ℝ} :
    TauCeti.HasFiniteMoment 2 (discreteMeasure x w) := by
  have _ : IsFiniteMeasure (discreteMeasure x w) := isFiniteMeasure_discreteMeasure x w
  let s : Set X := closure (Set.range x)
  refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (x (Classical.arbitrary ι))
    (Set.finite_range x).isBounded.closure ?_
  rw [ae_iff, discreteMeasure_def]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hxi : x i ∉ sᶜ := fun h ↦ h (subset_closure (Set.mem_range_self i))
  change ENNReal.ofReal (w i) * (Measure.dirac (x i)) sᶜ = 0
  rw [Measure.dirac_apply' (x i) isClosed_closure.measurableSet.compl]
  exact mul_eq_zero_of_right _ (Set.indicator_of_notMem hxi _)

theorem map_discreteMeasure {ι X Y : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSpace Y]
    {x : ι → X} {w : ι → ℝ} {f : X → Y} (hf : Measurable f) :
    (discreteMeasure x w).map f = discreteMeasure (f ∘ x) w := by
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hf hA, discreteMeasure_def, discreteMeasure_def]
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA,
    Measure.dirac_apply' _ (hA.preimage hf), Function.comp_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : f (x s) ∈ A <;> simp [hs]

theorem pairedInputLaw_discreteMeasure {ι κ : Type*} [Fintype ι] [Fintype κ] {n d : ℕ}
    {x : ι → StateSpace n} {u : ι → ℝ} (hu_nn : ∀ s, 0 ≤ u s) (hu_sum : ∑ s, u s = 1)
    {ξ : κ → LabelSpace d} {v : κ → ℝ} (hv_nn : ∀ t, 0 ≤ v t) (hv_sum : ∑ t, v t = 1) :
    pairedInputLaw (discreteMeasure x u) (discreteMeasure ξ v) =
      discreteMeasure (fun p : ι × κ ↦ mkLifted (x p.1) (ξ p.2))
        (fun p : ι × κ ↦ u p.1 * v p.2) := by
  have _ : IsProbabilityMeasure (discreteMeasure x u) :=
    isProbabilityMeasure_discreteMeasure hu_nn hu_sum
  have _ : IsProbabilityMeasure (discreteMeasure ξ v) :=
    isProbabilityMeasure_discreteMeasure hv_nn hv_sum
  have hprod : (discreteMeasure x u).prod (discreteMeasure ξ v) =
      discreteMeasure (fun p : ι × κ ↦ (x p.1, ξ p.2)) (fun p : ι × κ ↦ u p.1 * v p.2) := by
    refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [discreteMeasure_def, discreteMeasure_def, discreteMeasure_def]
    simp only [sum_apply, smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [ENNReal.ofReal_mul (hu_nn s)]
    have hdir : Measure.dirac (x s, ξ t) (A ×ˢ B) =
        Measure.dirac (x s) A * Measure.dirac (ξ t) B := by
      by_cases h1 : x s ∈ A <;> by_cases h2 : ξ t ∈ B <;>
        simp [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hB,
          Measure.dirac_apply' _ (hA.prod hB), Set.mem_prod, h1, h2]
    rw [hdir]
    ring
  rw [pairedInputLaw_def, hprod, map_discreteMeasure measurable_uncurry_mkLifted]
  rfl

private theorem integral_discreteMeasure_of_top {ι : Type*} [Fintype ι]
    [@MeasurableSpace ι] [DiscreteMeasurableSpace ι] {w : ι → ℝ} (hw_nn : ∀ s, 0 ≤ w s)
    (f : ι → ℝ) :
    ∫ u, f u ∂discreteMeasure id w = ∑ s : ι, w s * f s := by
  rw [discreteMeasure_def]
  simp only [id_eq]
  have hint_s : ∀ s ∈ (Finset.univ : Finset ι),
      Integrable f (ENNReal.ofReal (w s) • Measure.dirac s) := fun s _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  rw [integral_finsetSum_measure hint_s]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw_nn s)]

private theorem wasserstein2Sq_discreteMeasure_emp_le {ι X : Type*} [Fintype ι]
    [DecidableEq ι] [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [MeasurableSingletonClass X] {x : ι → X} {w : ι → ℝ} (hw_nn : ∀ s, 0 ≤ w s)
    (hw_sum : ∑ s, w s = 1) {D : ℝ} (hD : ∀ s t, dist (x s) (x t) ≤ D)
    {N : ℕ} [NeZero N] (idx : Fin N → ι) :
    let q : ι → ℝ := fun s ↦ ((Finset.univ.filter (fun i : Fin N ↦ idx i = s)).card : ℝ) / N
    wasserstein2Sq (discreteMeasure x w) (sampleEmpiricalMeasure (fun i ↦ x (idx i))) ≤
      (∑ s : ι, |w s - q s|) * D ^ 2 := by
  intro q
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hq_nn : ∀ s, 0 ≤ q s := fun s ↦ by dsimp [q]; positivity
  have hq_sum : ∑ s : ι, q s = 1 := by
    dsimp [q]
    rw [← Finset.sum_div, ← Nat.cast_sum,
      ← Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, div_self hN_pos.ne']
  have hemp : sampleEmpiricalMeasure (fun i ↦ x (idx i)) = discreteMeasure x q := by
    rw [sampleEmpiricalMeasure_eq_sum_dirac, discreteMeasure_def]
    have hcard : ∀ s : ι, ENNReal.ofReal (q s) • Measure.dirac (x s) =
        ((Finset.univ.filter (fun i : Fin N ↦ idx i = s)).card : ℝ≥0∞) •
          ((N : ℝ≥0∞)⁻¹ • Measure.dirac (x s)) := by
      intro s
      dsimp only [q]
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast, mul_smul]
    simp_rw [hcard]
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := idx)
      (f := fun i ↦ (N : ℝ≥0∞)⁻¹ • Measure.dirac (x (idx i)))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = s),
        (N : ℝ≥0∞)⁻¹ • Measure.dirac (x (idx i)) =
        ∑ _i ∈ Finset.univ.filter (fun i ↦ idx i = s), (N : ℝ≥0∞)⁻¹ • Measure.dirac (x s) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
  rw [hemp]
  let m : ι → ℝ := fun s ↦ min (w s) (q s)
  let r₁ : ι → ℝ := fun s ↦ w s - m s
  let r₂ : ι → ℝ := fun s ↦ q s - m s
  let Δ : ℝ := ∑ s : ι, r₁ s
  have hm_nn : ∀ s, 0 ≤ m s := fun s ↦ le_min (hw_nn s) (hq_nn s)
  have hr₁_nn : ∀ s, 0 ≤ r₁ s := fun s ↦ sub_nonneg.mpr (min_le_left _ _)
  have hr₂_nn : ∀ s, 0 ≤ r₂ s := fun s ↦ sub_nonneg.mpr (min_le_right _ _)
  have hr₂_sum : ∑ s : ι, r₂ s = Δ := by
    dsimp [Δ, r₁, r₂]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hw_sum, hq_sum]
  have hΔ_nn : 0 ≤ Δ := Finset.sum_nonneg fun s _ ↦ hr₁_nn s
  have hΔ_le : Δ ≤ ∑ s : ι, |w s - q s| := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    dsimp [r₁, m]
    rcases le_total (w s) (q s) with h | h
    · rw [min_eq_left h, sub_self]; exact abs_nonneg _
    · rw [min_eq_right h]; exact le_abs_self _
  by_cases hΔ : Δ = 0
  · have hr₁_zero : ∀ s, r₁ s = 0 := fun s ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ hr₁_nn t)).mp hΔ s (Finset.mem_univ s)
    have hr₂_zero : ∀ s, r₂ s = 0 := fun s ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ hr₂_nn t)).mp
        (hr₂_sum.trans hΔ) s (Finset.mem_univ s)
    have hwq : w = q := funext fun s ↦ by
      have h1 := hr₁_zero s; have h2 := hr₂_zero s
      dsimp [r₁, r₂] at h1 h2; linarith
    rw [hwq, wasserstein2Sq_def, wasserstein2Dist_def,
      TauCeti.wassersteinEDist_self_of_measurable_edist continuous_edist.measurable]
    simp only [ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (sq_nonneg _)
  · have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ_nn (Ne.symm hΔ)
    let γ : Measure (X × X) :=
      (∑ s : ι, ENNReal.ofReal (m s) • Measure.dirac (x s, x s)) +
      (∑ s : ι, ∑ t : ι, ENNReal.ofReal (r₁ s * r₂ t / Δ) • Measure.dirac (x s, x t))
    have hcoup : TauCeti.IsCoupling γ (discreteMeasure x w) (discreteMeasure x q) := by
      refine ⟨?_, ?_⟩
      · refine Measure.ext fun A hA ↦ ?_
        rw [Measure.fst, Measure.map_apply measurable_fst hA, discreteMeasure_def]
        dsimp [γ]
        have hind1 : ∀ s : ι,
            (Prod.fst ⁻¹' A).indicator (1 : X × X → ℝ≥0∞) (x s, x s) = A.indicator 1 (x s) :=
          fun s ↦ by by_cases h : x s ∈ A <;> simp [h]
        have hind2 : ∀ s t : ι,
            (Prod.fst ⁻¹' A).indicator (1 : X × X → ℝ≥0∞) (x s, x t) = A.indicator 1 (x s) :=
          fun s t ↦ by by_cases h : x s ∈ A <;> simp [h]
        simp only [add_apply, sum_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (hA.preimage measurable_fst),
          Measure.dirac_apply' _ hA, hind1, hind2]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hsum_t : (∑ t : ι, ENNReal.ofReal (r₁ s * r₂ t / Δ) * A.indicator 1 (x s)) =
            ENNReal.ofReal (r₁ s) * A.indicator 1 (x s) := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
            (fun t _ ↦ div_nonneg (mul_nonneg (hr₁_nn s) (hr₂_nn t)) hΔ_pos.le)]
          have hval : (∑ t : ι, r₁ s * r₂ t / Δ) = r₁ s := by
            simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
            rw [hr₂_sum, div_self hΔ_pos.ne', mul_one]
          rw [hval]
        rw [hsum_t, ← add_mul, ← ENNReal.ofReal_add (hm_nn s) (hr₁_nn s)]
        have hm_add : m s + r₁ s = w s := by dsimp [r₁]; ring
        rw [hm_add]
      · refine Measure.ext fun A hA ↦ ?_
        rw [Measure.snd, Measure.map_apply measurable_snd hA, discreteMeasure_def]
        dsimp [γ]
        have hind1 : ∀ t : ι,
            (Prod.snd ⁻¹' A).indicator (1 : X × X → ℝ≥0∞) (x t, x t) = A.indicator 1 (x t) :=
          fun t ↦ by by_cases h : x t ∈ A <;> simp [h]
        have hind2 : ∀ s t : ι,
            (Prod.snd ⁻¹' A).indicator (1 : X × X → ℝ≥0∞) (x s, x t) = A.indicator 1 (x t) :=
          fun s t ↦ by by_cases h : x t ∈ A <;> simp [h]
        simp only [add_apply, sum_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (hA.preimage measurable_snd),
          Measure.dirac_apply' _ hA, hind1, hind2]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hsum_s : (∑ s : ι, ENNReal.ofReal (r₁ s * r₂ t / Δ) * A.indicator 1 (x t)) =
            ENNReal.ofReal (r₂ t) * A.indicator 1 (x t) := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
            (fun s _ ↦ div_nonneg (mul_nonneg (hr₁_nn s) (hr₂_nn t)) hΔ_pos.le)]
          have hval : (∑ s : ι, r₁ s * r₂ t / Δ) = r₂ t := by
            simp_rw [div_eq_mul_inv, mul_right_comm _ (r₂ t), ← Finset.sum_mul]
            have hΔ_eq : (∑ s : ι, r₁ s) = Δ := rfl
            rw [hΔ_eq, mul_inv_cancel₀ hΔ_pos.ne', one_mul]
          rw [hval]
        rw [hsum_s, ← add_mul, ← ENNReal.ofReal_add (hm_nn t) (hr₂_nn t)]
        have hm_add : m t + r₂ t = q t := by dsimp [r₂]; ring
        rw [hm_add]
    have hint_γ : Integrable (fun p : X × X ↦ dist p.1 p.2 ^ 2) γ := by
      dsimp [γ]
      refine Integrable.add_measure ?_ ?_
      · refine integrable_finsetSum_measure.mpr fun s _ ↦ ?_
        exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
      · refine integrable_finsetSum_measure.mpr fun s _ ↦ ?_
        refine integrable_finsetSum_measure.mpr fun t _ ↦ ?_
        exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
    have hint_eq : ∫ p : X × X, dist p.1 p.2 ^ 2 ∂γ =
        ∑ s : ι, ∑ t : ι, (r₁ s * r₂ t / Δ) * dist (x s) (x t) ^ 2 := by
      dsimp [γ]
      have h1 : Integrable (fun p : X × X ↦ dist p.1 p.2 ^ 2)
          (∑ s : ι, ENNReal.ofReal (m s) • Measure.dirac (x s, x s)) :=
        integrable_finsetSum_measure.mpr fun s _ ↦
          (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
      have h2 : Integrable (fun p : X × X ↦ dist p.1 p.2 ^ 2)
          (∑ s : ι, ∑ t : ι, ENNReal.ofReal (r₁ s * r₂ t / Δ) • Measure.dirac (x s, x t)) :=
        integrable_finsetSum_measure.mpr fun s _ ↦ integrable_finsetSum_measure.mpr fun t _ ↦
          (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
      rw [integral_add_measure h1 h2]
      have hdiag : ∫ p : X × X, dist p.1 p.2 ^ 2
          ∂(∑ s : ι, ENNReal.ofReal (m s) • Measure.dirac (x s, x s)) = 0 := by
        rw [integral_finsetSum_measure fun s _ ↦
          (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [integral_smul_measure, integral_dirac]; simp
      have hoff : ∫ p : X × X, dist p.1 p.2 ^ 2
          ∂(∑ s : ι, ∑ t : ι, ENNReal.ofReal (r₁ s * r₂ t / Δ) • Measure.dirac (x s, x t)) =
          ∑ s : ι, ∑ t : ι, (r₁ s * r₂ t / Δ) * dist (x s) (x t) ^ 2 := by
        rw [integral_finsetSum_measure fun s _ ↦ integrable_finsetSum_measure.mpr fun t _ ↦
          (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [integral_finsetSum_measure fun t _ ↦
          (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [integral_smul_measure, integral_dirac, smul_eq_mul,
          ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (hr₁_nn s) (hr₂_nn t)) hΔ_pos.le)]
      rw [hdiag, zero_add, hoff]
    calc wasserstein2Sq (discreteMeasure x w) (discreteMeasure x q)
        ≤ ∫ p : X × X, dist p.1 p.2 ^ 2 ∂γ :=
          wasserstein2Sq_le_integral_of_isCoupling hcoup hint_γ
      _ = ∑ s : ι, ∑ t : ι, (r₁ s * r₂ t / Δ) * dist (x s) (x t) ^ 2 := hint_eq
      _ ≤ ∑ s : ι, ∑ t : ι, (r₁ s * r₂ t / Δ) * D ^ 2 := by
          refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ dist_nonneg (hD s t) 2)
            (div_nonneg (mul_nonneg (hr₁_nn s) (hr₂_nn t)) hΔ_pos.le)
      _ = Δ * D ^ 2 := by
          simp_rw [← Finset.sum_mul]
          congr 1
          calc ∑ s : ι, ∑ t : ι, r₁ s * r₂ t / Δ
              = ∑ s : ι, r₁ s * ((∑ t : ι, r₂ t) / Δ) :=
                Finset.sum_congr rfl fun s _ ↦ by
                  simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
            _ = (∑ s : ι, r₁ s) * (Δ / Δ) := by rw [hr₂_sum, ← Finset.sum_mul]
            _ = Δ := by rw [div_self hΔ_pos.ne', mul_one]
      _ ≤ (∑ s : ι, |w s - q s|) * D ^ 2 := mul_le_mul_of_nonneg_right hΔ_le (sq_nonneg D)

/-- Every finitely supported probability measure on a Polish metric space satisfies `(A4)` with
exponent `α = 4` (`N^{-1/2}` Monte Carlo rate). -/
theorem hasEmpiricalW2Rate_discreteMeasure {ι X : Type*} [Fintype ι] [Nonempty ι]
    [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {x : ι → X} {w : ι → ℝ} (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s, w s = 1)
    {D : ℝ} (hD : ∀ s t, dist (x s) (x t) ≤ D) :
    HasEmpiricalW2Rate (discreteMeasure x w) ((Fintype.card ι : ℝ) * D ^ 2 + 1) 4 := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  let P_ι : Measure ι := discreteMeasure id w
  have _ : IsProbabilityMeasure P_ι := isProbabilityMeasure_discreteMeasure hw_nn hw_sum
  have hx_meas : Measurable x := fun _ _ ↦ trivial
  have hpush : P_ι.map x = discreteMeasure x w := by
    simpa [P_ι] using map_discreteMeasure (x := id) (w := w) hx_meas
  have _ : IsProbabilityMeasure (discreteMeasure x w) :=
    isProbabilityMeasure_discreteMeasure hw_nn hw_sum
  have hmom : TauCeti.HasFiniteMoment 2 (discreteMeasure x w) := hasFiniteMoment_discreteMeasure
  refine ⟨by positivity, by norm_num, fun N _ ↦ ?_⟩
  let μ_N : Measure (Fin N → ι) := Measure.pi fun _ : Fin N ↦ P_ι
  have hpi_map : (Measure.pi fun _ : Fin N ↦ discreteMeasure x w) =
      μ_N.map (fun idx : Fin N → ι ↦ fun i ↦ x (idx i)) := by
    rw [← hpush, ← Measure.pi_map_pi fun _ ↦ hx_meas.aemeasurable]
  have hmap_meas : Measurable (fun idx : Fin N → ι ↦ fun i ↦ x (idx i)) :=
    Measurable.of_eval fun i ↦ hx_meas.comp (measurable_pi_apply i)
  have hcont_W := continuous_wasserstein2Sq_sampleEmpiricalMeasure_right (discreteMeasure x w)
    hmom N
  rw [hpi_map, integral_map hmap_meas.aemeasurable hcont_W.aestronglyMeasurable]
  let q : ι → (Fin N → ι) → ℝ := fun s idx ↦
    ((Finset.univ.filter (fun i : Fin N ↦ idx i = s)).card : ℝ) / N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hq_int : ∀ s : ι, Integrable (fun idx : Fin N → ι ↦ |w s - q s idx|) μ_N := fun s ↦ by
    have hq_meas : Measurable (q s) := by
      dsimp [q]
      exact (Measurable.of_discrete (f := fun idx : Fin N → ι ↦
        ((Finset.univ.filter (fun i : Fin N ↦ idx i = s)).card : ℝ))).div_const _
    refine Integrable.of_bound ((measurable_const.sub hq_meas).norm).aestronglyMeasurable 2
      (.of_forall fun idx ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have hw_nn_s : 0 ≤ w s := hw_nn s
    have hw_le1 : w s ≤ 1 := by
      rw [← hw_sum]
      exact Finset.single_le_sum (fun t _ ↦ hw_nn t) (Finset.mem_univ s)
    have hq_nn : 0 ≤ q s idx := by dsimp [q]; positivity
    have hq_le1 : q s idx ≤ 1 := by
      dsimp [q]
      rw [div_le_one hN_pos]
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    rw [abs_le]; constructor <;> linarith
  have hsum_int : Integrable (fun idx : Fin N → ι ↦ (∑ s : ι, |w s - q s idx|) * D ^ 2) μ_N :=
    (integrable_finsetSum Finset.univ fun s _ ↦ hq_int s).mul_const (D ^ 2)
  have hW_int : Integrable (fun idx : Fin N → ι ↦
      wasserstein2Sq (discreteMeasure x w) (sampleEmpiricalMeasure fun i ↦ x (idx i))) μ_N := by
    have hpi_int := integrable_wasserstein2Sq_sampleEmpiricalMeasure_pi hmom N
    rw [hpi_map] at hpi_int
    exact (integrable_map_measure hcont_W.aestronglyMeasurable hmap_meas.aemeasurable).mp hpi_int
  have hmono : ∫ idx : Fin N → ι,
      wasserstein2Sq (discreteMeasure x w) (sampleEmpiricalMeasure fun i ↦ x (idx i)) ∂μ_N ≤
      ∫ idx : Fin N → ι, (∑ s : ι, |w s - q s idx|) * D ^ 2 ∂μ_N :=
    integral_mono_ae hW_int hsum_int (.of_forall fun idx ↦
      wasserstein2Sq_discreteMeasure_emp_le hw_nn hw_sum hD idx)
  rw [integral_mul_const, integral_finsetSum Finset.univ fun s _ ↦ hq_int s] at hmono
  have hcoord : ∀ s : ι, ∫ idx : Fin N → ι, |w s - q s idx| ∂μ_N ≤ (N : ℝ) ^ (-2 / (4 : ℝ)) := by
    intro s
    let X_s : ι → ℝ := fun u ↦ if u = s then 1 else 0
    have hX_meas : Measurable X_s := Measurable.of_discrete
    have hX_mem : MemLp X_s 2 P_ι :=
      (memLp_top_of_bound hX_meas.aestronglyMeasurable 1 (.of_forall fun u ↦ by
        dsimp [X_s]; split_ifs <;> norm_num)).mono_exponent le_top
    have hX_mean : ∫ u, X_s u ∂P_ι = w s := by
      rw [integral_discreteMeasure_of_top hw_nn]
      simp [X_s]
    have hX_sq : ∫ u, (X_s ^ 2) u ∂P_ι = w s := by
      rw [integral_discreteMeasure_of_top hw_nn]
      simp [X_s]
    have hX_var : variance X_s P_ι ≤ 1 / 4 := by
      rw [variance_eq_sub hX_mem, hX_mean, hX_sq]
      nlinarith [sq_nonneg (w s - 1 / 2)]
    let S_s : (Fin N → ι) → ℝ := fun idx ↦ ∑ i : Fin N, X_s (idx i)
    have hq_eq : q s = fun idx ↦ (N : ℝ)⁻¹ * S_s idx := by
      ext idx
      dsimp [q, S_s, X_s]
      rw [div_eq_inv_mul, Finset.card_filter, Nat.cast_sum]
      simp
    have hS_var : variance S_s μ_N ≤ (N : ℝ) * (1 / 4) := by
      have hv := variance_sum_pi (fun _ : Fin N ↦ hX_mem)
      have hS_fn : (∑ i : Fin N, fun idx : Fin N → ι ↦ X_s (idx i)) = S_s := by
        ext idx; simp [S_s]
      rw [hS_fn] at hv
      rw [hv]
      calc ∑ _i : Fin N, variance X_s P_ι
          ≤ ∑ _i : Fin N, (1 / 4 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hX_var
        _ = (N : ℝ) * (1 / 4) := by simp
    have hq_var : variance (q s) μ_N ≤ 1 / (N : ℝ) := by
      rw [hq_eq, variance_const_mul]
      calc (N : ℝ)⁻¹ ^ 2 * variance S_s μ_N
          ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (1 / 4)) := by gcongr
        _ = 1 / (4 * (N : ℝ)) := by field_simp
        _ ≤ 1 / (N : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hN_pos]
            nlinarith
    have hq_mean : ∫ idx, q s idx ∂μ_N = w s := by
      rw [hq_eq, integral_const_mul]
      dsimp only [S_s]
      have hint_eval : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          Integrable (fun idx : Fin N → ι ↦ X_s (idx i)) μ_N := fun i _ ↦
        (measurePreserving_eval (fun _ : Fin N ↦ P_ι) i).integrable_comp_of_integrable
          (hX_mem.integrable one_le_two)
      rw [integral_finsetSum Finset.univ hint_eval]
      have heval : ∀ i : Fin N, ∫ idx : Fin N → ι, X_s (idx i) ∂μ_N = w s := fun i ↦
        ((measurePreserving_eval (fun _ : Fin N ↦ P_ι) i).hasLaw.integral_comp
          hX_meas.aestronglyMeasurable).trans hX_mean
      simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
    have hq_mem : MemLp (q s) 2 μ_N := by
      have hqm : Measurable (q s) := by
        rw [hq_eq]; exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
          hX_meas.comp (measurable_pi_apply i))
      refine (memLp_top_of_bound hqm.aestronglyMeasurable 1 (.of_forall fun idx ↦ ?_)).mono_exponent
        le_top
      rw [Real.norm_of_nonneg (by dsimp [q]; positivity)]
      dsimp [q]; rw [div_le_one hN_pos]
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have habs_mem : MemLp (fun idx ↦ |w s - q s idx|) 2 μ_N :=
      ((memLp_const (w s)).sub hq_mem).abs
    have hsub_sq : ∫ idx, |w s - q s idx| ^ 2 ∂μ_N = variance (q s) μ_N := by
      rw [variance_eq_sub hq_mem, hq_mean]
      have h1 : Integrable (fun idx ↦ q s idx ^ 2) μ_N := hq_mem.integrable_sq
      have h2 : Integrable (fun idx ↦ 2 * w s * q s idx) μ_N :=
        (hq_mem.integrable one_le_two).const_mul _
      have h12 : Integrable (fun idx ↦ q s idx ^ 2 - 2 * w s * q s idx) μ_N := h1.sub h2
      have h3 : Integrable (fun _ : Fin N → ι ↦ w s ^ 2) μ_N := integrable_const _
      have hpt : (fun idx ↦ |w s - q s idx| ^ 2) =
          fun idx ↦ q s idx ^ 2 - 2 * w s * q s idx + w s ^ 2 := by
        ext idx; rw [sq_abs]; ring
      rw [hpt, integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
        hq_mean, integral_const, probReal_univ, one_smul]
      change (∫ idx, q s idx ^ 2 ∂μ_N) - 2 * w s * w s + w s ^ 2 =
        (∫ idx, q s idx ^ 2 ∂μ_N) - w s ^ 2
      ring
    have habs_sq : (∫ idx, |w s - q s idx| ∂μ_N) ^ 2 ≤ 1 / (N : ℝ) := by
      have hv_nn : 0 ≤ variance (fun idx ↦ |w s - q s idx|) μ_N := variance_nonneg _ _
      rw [variance_eq_sub habs_mem] at hv_nn
      change 0 ≤ (∫ idx, |w s - q s idx| ^ 2 ∂μ_N) - (∫ idx, |w s - q s idx| ∂μ_N) ^ 2 at hv_nn
      linarith
    have hsqrt : ∫ idx, |w s - q s idx| ∂μ_N ≤ √(1 / (N : ℝ)) := Real.le_sqrt_of_sq_le habs_sq
    have hrpow : √(1 / (N : ℝ)) = (N : ℝ) ^ (-2 / (4 : ℝ)) := by
      have hexp : (-2 : ℝ) / (4 : ℝ) = -(1 / 2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one,
        Real.sqrt_one, one_div]
    exact hsqrt.trans_eq hrpow
  have hsum_le : (∑ s : ι, ∫ idx : Fin N → ι, |w s - q s idx| ∂μ_N) ≤
      (Fintype.card ι : ℝ) * (N : ℝ) ^ (-2 / (4 : ℝ)) := by
    calc (∑ s : ι, ∫ idx : Fin N → ι, |w s - q s idx| ∂μ_N)
        ≤ ∑ _s : ι, (N : ℝ) ^ (-2 / (4 : ℝ)) := Finset.sum_le_sum fun s _ ↦ hcoord s
      _ = (Fintype.card ι : ℝ) * (N : ℝ) ^ (-2 / (4 : ℝ)) := by simp
  have hrpow_nn : 0 ≤ (N : ℝ) ^ (-2 / (4 : ℝ)) := Real.rpow_nonneg hN_pos.le _
  calc ∫ idx : Fin N → ι,
        wasserstein2Sq (discreteMeasure x w) (sampleEmpiricalMeasure fun i ↦ x (idx i)) ∂μ_N
      ≤ (∑ s : ι, ∫ idx : Fin N → ι, |w s - q s idx| ∂μ_N) * D ^ 2 := hmono
    _ ≤ ((Fintype.card ι : ℝ) * (N : ℝ) ^ (-2 / (4 : ℝ))) * D ^ 2 :=
        mul_le_mul_of_nonneg_right hsum_le (sq_nonneg D)
    _ = ((Fintype.card ι : ℝ) * D ^ 2) * (N : ℝ) ^ (-2 / (4 : ℝ)) := by ring
    _ ≤ ((Fintype.card ι : ℝ) * D ^ 2 + 1) * (N : ℝ) ^ (-2 / (4 : ℝ)) := by nlinarith

end Papers.arxiv_2605_29194

