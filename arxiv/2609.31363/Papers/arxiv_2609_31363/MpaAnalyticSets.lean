module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Abdollahpoorrostam, Ehsan
   Sharifian, Buse Şen, Marco Cuturi, Daniel Kuhn, "Brenier Meets Adversarial Training: Optimal
   Transport Geometry for Robust Learning", arXiv:2609.31363 (v1),
   https://arxiv.org/abs/2609.31363v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31363.DroFoundations
public import Mathlib.Analysis.Analytic.Basic

import PaperLib.Analysis.AnalyticOMinimality.AnalyticOMinimality
import PaperLib.Analysis.AnalyticOMinimality.CellDecomposition
import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
import PaperLib.Optimization.VariationalAnalysis.AnalyticKL
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytic Stationary Sets, Finite Critical Values, and Ascent Convergence for MPA

Formalization of Appendix C.1 (Assumptions `ass:loss_function_smoothness` and
`ass:analytic_loss_function`, Eq. `eq:per_sample_objective_function`, Lemma
`lem:compact_analytic_subset`, Corollary `cor:finite_critical_values`, Definition
`def:ascent-operator`, and Lemma `lem:ascent_convergence`) of
*Brenier Meets Adversarial Training: Optimal Transport Geometry for Robust Learning*
(`arXiv:2609.31363v1`, CC BY 4.0), built on `Mathlib`, `TauCeti`, `PaperLib`, and
`DroFoundations` under standard Lean axioms.

## Main declarations and source correspondence

- `\label{ass:loss_function_smoothness}`, `\label{ass:analytic_loss_function}`:
  `IsGradientLipschitz`, `IsLossSmoothUniform`, `IsLossAnalyticUniform`.
- `\label{eq:per_sample_objective_function}`: `perSampleObj`, `perSampleObj_eq_droDualObjective`,
  `stationarySet`, `jointStationarySet`, `hasGradientAt_perSampleObj`, `gradient_perSampleObj`.
- `\label{lem:compact_analytic_subset}`: `stationarySet_subset_closedBall`,
  `isClosed_stationarySet`, `isCompact_stationarySet`, `stationarySet_eq_zeroLocus_norm_sq`,
  `analyticOnNhd_norm_sq_gradient_perSampleObj`, `nonempty_stationarySet`.
- `\label{cor:finite_critical_values}`: `finite_connectedComponents_stationarySet`,
  `finite_criticalValues_stationarySet`.
- `\label{def:ascent-operator}`: `ascentStep`, `ascentIter`, `ascentLimit`,
  `jointAscentStep`, `jointAscentIter`, `jointAscentLimit`.
- `\label{eq:strong-descent-contidion}`, `\label{lem:ascent_convergence}`:
  `hasLipschitzGrad_perSampleObj`, `perSampleObj_ascentStep_ge`,
  `ascentIter_tendsto_stationarySet`, `ascentLimit_mem_stationarySet`,
  `ascentIter_tendsto_ascentLimit`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_31363

/-! ### 1. Smoothness, Analyticity, and Per-Sample Penalized Objectives -/

section PerSampleObjective

variable {P E : Type*}

/-- Gradient Lipschitz assumption (`L_zz`-smoothness) for a scalar loss `f_loss : E → ℝ`. -/
def IsGradientLipschitz [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f_loss : E → ℝ) (L_zz : ℝ≥0) : Prop :=
  LipschitzWith L_zz (gradient f_loss)

/-- Definitional unfolding of `IsGradientLipschitz`. -/
theorem isGradientLipschitz_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f_loss : E → ℝ) (L_zz : ℝ≥0) :
    IsGradientLipschitz f_loss L_zz = LipschitzWith L_zz (gradient f_loss) := rfl

/-- Simplification characterization of `IsGradientLipschitz`. -/
@[simp, grind =]
theorem isGradientLipschitz_iff [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f_loss : E → ℝ} {L_zz : ℝ≥0} :
    IsGradientLipschitz f_loss L_zz ↔ LipschitzWith L_zz (gradient f_loss) := Iff.rfl

/-- Uniform gradient Lipschitzness over `Θ`. -/
def IsLossSmoothUniform [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Θ : Set P) (f : P → E → ℝ) (L_zz : ℝ≥0) : Prop :=
  ∀ θ ∈ Θ, IsGradientLipschitz (f θ) L_zz

/-- Definitional unfolding of `IsLossSmoothUniform`. -/
theorem isLossSmoothUniform_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Θ : Set P) (f : P → E → ℝ) (L_zz : ℝ≥0) :
    IsLossSmoothUniform Θ f L_zz = ∀ θ ∈ Θ, IsGradientLipschitz (f θ) L_zz := rfl

/-- Simplification characterization of `IsLossSmoothUniform`. -/
@[simp, grind =]
theorem isLossSmoothUniform_iff [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Θ : Set P} {f : P → E → ℝ} {L_zz : ℝ≥0} :
    IsLossSmoothUniform Θ f L_zz ↔ ∀ θ ∈ Θ, IsGradientLipschitz (f θ) L_zz := Iff.rfl

/-- Uniform real analyticity in `z` over `Θ`. -/
def IsLossAnalyticUniform [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Θ : Set P) (f : P → E → ℝ) : Prop :=
  ∀ θ ∈ Θ, AnalyticOnNhd ℝ (f θ) Set.univ

/-- Definitional unfolding of `IsLossAnalyticUniform`. -/
theorem isLossAnalyticUniform_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Θ : Set P) (f : P → E → ℝ) :
    IsLossAnalyticUniform Θ f = ∀ θ ∈ Θ, AnalyticOnNhd ℝ (f θ) Set.univ := rfl

/-- Simplification characterization of `IsLossAnalyticUniform`. -/
@[simp, grind =]
theorem isLossAnalyticUniform_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Θ : Set P} {f : P → E → ℝ} :
    IsLossAnalyticUniform Θ f ↔ ∀ θ ∈ Θ, AnalyticOnNhd ℝ (f θ) Set.univ := Iff.rfl

/-- Per-sample penalized objective `f_i(z) = f_loss z - lam * ‖z - zhat‖^2`. -/
def perSampleObj [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ) (zhat z : E) : ℝ :=
  f_loss z - lam * ‖z - zhat‖ ^ 2

/-- Definitional unfolding of `perSampleObj`. -/
theorem perSampleObj_def [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ) (zhat z : E) :
    perSampleObj f_loss lam zhat z = f_loss z - lam * ‖z - zhat‖ ^ 2 := rfl

/-- Pointwise agreement between `perSampleObj` and `droDualObjective`. -/
theorem perSampleObj_eq_droDualObjective [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ)
    (zhat z : E) :
    perSampleObj f_loss lam zhat z = droDualObjective f_loss lam zhat z := rfl

/-- Stationary set `M_i = {z | ∇ f_i(z) = 0}` of `perSampleObj f_loss lam zhat`. -/
def stationarySet [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f_loss : E → ℝ) (lam : ℝ) (zhat : E) : Set E :=
  { z : E | gradient (perSampleObj f_loss lam zhat) z = 0 }

/-- Definitional unfolding of `stationarySet`. -/
theorem stationarySet_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f_loss : E → ℝ) (lam : ℝ) (zhat : E) :
    stationarySet f_loss lam zhat =
      { z : E | gradient (perSampleObj f_loss lam zhat) z = 0 } := rfl

/-- Membership characterization for `stationarySet`. -/
@[simp, grind =]
theorem mem_stationarySet_iff [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f_loss : E → ℝ} {lam : ℝ} {zhat z : E} :
    z ∈ stationarySet f_loss lam zhat ↔ gradient (perSampleObj f_loss lam zhat) z = 0 := Iff.rfl

/-- Joint stationary set `M = M_1 × ⋯ × M_B` in `Fin B → E`. -/
def jointStationarySet {B : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f_loss : E → ℝ) (lam : ℝ) (zhat : Fin B → E) : Set (Fin B → E) :=
  { z : Fin B → E | ∀ i : Fin B, z i ∈ stationarySet f_loss lam (zhat i) }

/-- Definitional unfolding of `jointStationarySet`. -/
theorem jointStationarySet_def {B : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f_loss : E → ℝ) (lam : ℝ) (zhat : Fin B → E) :
    jointStationarySet f_loss lam zhat =
      { z : Fin B → E | ∀ i : Fin B, z i ∈ stationarySet f_loss lam (zhat i) } := rfl

/-- Membership characterization for `jointStationarySet`. -/
@[simp, grind =]
theorem mem_jointStationarySet_iff {B : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f_loss : E → ℝ} {lam : ℝ} {zhat z : Fin B → E} :
    z ∈ jointStationarySet f_loss lam zhat ↔
      ∀ i : Fin B, z i ∈ stationarySet f_loss lam (zhat i) := Iff.rfl

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma toDual_eq_innerSL (x : E) : toDual ℝ E x = innerSL ℝ x := by
  ext v; rfl

private lemma hasGradientAt_norm_sub_sq (zhat z : E) :
    HasGradientAt (fun w : E ↦ ‖w - zhat‖ ^ 2) ((2 : ℝ) • (z - zhat)) z := by
  have hsub : HasFDerivAt (fun w : E ↦ w - zhat) (ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).sub_const zhat
  have hf := (hasStrictFDerivAt_norm_sq (z - zhat)).hasFDerivAt.comp z hsub
  rw [ContinuousLinearMap.comp_id] at hf
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : toDual ℝ E ((2 : ℝ) • (z - zhat)) = (2 : ℕ) • innerSL ℝ (z - zhat) := by
    ext v
    simp only [toDual_apply_apply, smul_apply, innerSL_apply_apply,
      real_inner_smul_left, nsmul_eq_mul, Nat.cast_ofNat]
  rwa [heq]

/-- Explicit gradient witness for `perSampleObj f_loss lam zhat` when `f_loss` is differentiable
at `z`. -/
theorem hasGradientAt_perSampleObj {f_loss : E → ℝ} (lam : ℝ) (zhat : E) {z : E}
    (hf : DifferentiableAt ℝ f_loss z) :
    HasGradientAt (perSampleObj f_loss lam zhat)
      (gradient f_loss z - (2 * lam) • (z - zhat)) z := by
  have hquad : HasFDerivAt (fun w : E ↦ lam * ‖w - zhat‖ ^ 2)
      (toDual ℝ E ((2 * lam) • (z - zhat))) z := by
    have h := (hasGradientAt_norm_sub_sq zhat z).hasFDerivAt.const_mul lam
    have hsm : lam • toDual ℝ E ((2 : ℝ) • (z - zhat)) =
        toDual ℝ E ((2 * lam) • (z - zhat)) := by
      rw [← map_smul, smul_smul, mul_comm lam 2]
    rwa [hsm] at h
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact hf.hasGradientAt.hasFDerivAt.sub hquad

/-- Gradient formula `∇ f_i(z) = ∇ f_loss(z) - (2 * lam) • (z - zhat)`. -/
theorem gradient_perSampleObj {f_loss : E → ℝ} (lam : ℝ) (zhat : E) {z : E}
    (hf : DifferentiableAt ℝ f_loss z) :
    gradient (perSampleObj f_loss lam zhat) z = gradient f_loss z - (2 * lam) • (z - zhat) :=
  (hasGradientAt_perSampleObj lam zhat hf).gradient

/-- Differentiability of `perSampleObj` inherited from `f_loss`. -/
theorem differentiableAt_perSampleObj {f_loss : E → ℝ} (lam : ℝ) (zhat : E) {z : E}
    (hf : DifferentiableAt ℝ f_loss z) :
    DifferentiableAt ℝ (perSampleObj f_loss lam zhat) z :=
  (hasGradientAt_perSampleObj lam zhat hf).differentiableAt

omit [CompleteSpace E] in
/-- Global real analyticity of `perSampleObj` inherited from `f_loss`. -/
theorem analyticOnNhd_perSampleObj {f_loss : E → ℝ} (lam : ℝ) (zhat : E)
    (hf : AnalyticOnNhd ℝ f_loss Set.univ) :
    AnalyticOnNhd ℝ (perSampleObj f_loss lam zhat) Set.univ := by
  have hsub : AnalyticOnNhd ℝ (fun z : E ↦ z - zhat) Set.univ :=
    analyticOnNhd_id.sub analyticOnNhd_const
  have hsq : AnalyticOnNhd ℝ (fun z : E ↦ ‖z - zhat‖ ^ 2) Set.univ := by
    have hin : AnalyticOnNhd ℝ (fun z : E ↦ ⟪z - zhat, z - zhat⟫_ℝ) Set.univ :=
      (innerSL ℝ).analyticOnNhd_bilinear Set.univ |>.comp
        (fun x hx ↦ AnalyticAt.prod (hsub x hx) (hsub x hx)) (mapsTo_univ _ _)
    simpa only [real_inner_self_eq_norm_sq] using hin
  exact hf.sub (analyticOnNhd_const.mul hsq)

/-- Global real analyticity of `gradient (perSampleObj f_loss lam zhat)`. -/
theorem analyticOnNhd_gradient_perSampleObj {f_loss : E → ℝ}
    (hf : AnalyticOnNhd ℝ f_loss Set.univ) (lam : ℝ) (zhat : E) :
    AnalyticOnNhd ℝ (gradient (perSampleObj f_loss lam zhat)) Set.univ := by
  have hf_per := analyticOnNhd_perSampleObj lam zhat hf
  have hcomp : gradient (perSampleObj f_loss lam zhat) =
      (toDual ℝ E).symm ∘ fderiv ℝ (perSampleObj f_loss lam zhat) := by
    ext z; rfl
  rw [hcomp]
  exact ((toDual ℝ E).symm.analyticOnNhd Set.univ).comp hf_per.fderiv (mapsTo_univ _ _)

end PerSampleObjective

/-! ### 2. Compact Analytic Stationary Sets (`lem:compact_analytic_subset`) -/

section CompactAnalyticSubset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma norm_gradient_le_of_lipschitzWith {f_loss : E → ℝ} {L_z : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) {z : E} (hf_diff : DifferentiableAt ℝ f_loss z) :
    ‖gradient f_loss z‖ ≤ (L_z : ℝ) := by
  set g : E := gradient f_loss z
  by_cases hg : g = 0
  · rw [hg, norm_zero]; exact L_z.coe_nonneg
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg
    have hpath : HasDerivAt (fun t : ℝ ↦ z + t • g) g 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add z
    have hf_der : HasDerivAt (fun t : ℝ ↦ f_loss (z + t • g)) (‖g‖ ^ 2) 0 := by
      have h0 : HasFDerivAt f_loss (toDual ℝ E g) (z + (0 : ℝ) • g) := by
        simpa only [zero_smul, add_zero] using hf_diff.hasGradientAt.hasFDerivAt
      simpa [Function.comp_def, real_inner_self_eq_norm_sq] using h0.comp_hasDerivAt 0 hpath
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (f_loss (z + t • g) - f_loss z)) (𝓝[>] 0)
        (𝓝 (‖g‖ ^ 2)) := by
      simpa [slope_def_module, smul_eq_mul] using hf_der.tendsto_slope_zero_right
    have hbd : ∀ᶠ t : ℝ in 𝓝[>] 0,
        t⁻¹ * (f_loss (z + t • g) - f_loss z) ≤ (L_z : ℝ) * ‖g‖ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hdist := hf_lip.dist_le_mul (z + t • g) z
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
        at hdist
      have hle : f_loss (z + t • g) - f_loss z ≤ t * ((L_z : ℝ) * ‖g‖) :=
        (le_abs_self _).trans (by linarith)
      calc t⁻¹ * (f_loss (z + t • g) - f_loss z) ≤ t⁻¹ * (t * ((L_z : ℝ) * ‖g‖)) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.2 ht.le)
        _ = (L_z : ℝ) * ‖g‖ := by field_simp [ht.ne']
    have hsq : ‖g‖ * ‖g‖ ≤ (L_z : ℝ) * ‖g‖ := by
      simpa [sq] using le_of_tendsto hlim hbd
    exact le_of_mul_le_mul_right hsq hg_pos

/-- Bound `stationarySet f_loss lam zhat ⊆ closedBall zhat (L_z / (2 * lam))`. -/
theorem stationarySet_subset_closedBall {f_loss : E → ℝ} {L_z : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) (hf_diff : Differentiable ℝ f_loss)
    {lam : ℝ} (hlam : 0 < lam) (zhat : E) :
    stationarySet f_loss lam zhat ⊆ Metric.closedBall zhat ((L_z : ℝ) / (2 * lam)) := by
  intro z hz
  rw [mem_stationarySet_iff, gradient_perSampleObj lam zhat (hf_diff z), sub_eq_zero] at hz
  have hnorm : (2 * lam) * ‖z - zhat‖ ≤ (L_z : ℝ) := by
    have h1 : ‖(2 * lam) • (z - zhat)‖ = (2 * lam) * ‖z - zhat‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [← h1, ← hz]
    exact norm_gradient_le_of_lipschitzWith hf_lip (hf_diff z)
  rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ (by positivity)]
  linarith

/-- Closedness of `stationarySet` when `f_loss` is real-analytic on `Set.univ`. -/
theorem isClosed_stationarySet {f_loss : E → ℝ} (hf_an : AnalyticOnNhd ℝ f_loss Set.univ)
    (lam : ℝ) (zhat : E) :
    IsClosed (stationarySet f_loss lam zhat) :=
  isClosed_eq
    (continuousOn_univ.1 (analyticOnNhd_gradient_perSampleObj hf_an lam zhat).continuousOn)
    continuous_const

/-- Compactness of `stationarySet` in finite dimension. -/
theorem isCompact_stationarySet [FiniteDimensional ℝ E] {f_loss : E → ℝ} {L_z : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) (hf_an : AnalyticOnNhd ℝ f_loss Set.univ)
    {lam : ℝ} (hlam : 0 < lam) (zhat : E) :
    IsCompact (stationarySet f_loss lam zhat) :=
  (isCompact_closedBall zhat ((L_z : ℝ) / (2 * lam))).of_isClosed_subset
    (isClosed_stationarySet hf_an lam zhat)
    (stationarySet_subset_closedBall hf_lip
      (fun x ↦ (hf_an x (mem_univ x)).differentiableAt) hlam zhat)

/-- Zero-locus characterization `M_i = {z | ‖∇ f_i(z)‖^2 = 0}`. -/
theorem stationarySet_eq_zeroLocus_norm_sq (f_loss : E → ℝ) (lam : ℝ) (zhat : E) :
    stationarySet f_loss lam zhat =
      { z : E | ‖gradient (perSampleObj f_loss lam zhat) z‖ ^ 2 = 0 } := by
  ext z
  simp [stationarySet, norm_eq_zero]

/-- Global real analyticity of `z ↦ ‖∇ f_i(z)‖^2`. -/
theorem analyticOnNhd_norm_sq_gradient_perSampleObj {f_loss : E → ℝ}
    (hf_an : AnalyticOnNhd ℝ f_loss Set.univ) (lam : ℝ) (zhat : E) :
    AnalyticOnNhd ℝ (fun z : E ↦ ‖gradient (perSampleObj f_loss lam zhat) z‖ ^ 2) Set.univ := by
  have hgrad_an := analyticOnNhd_gradient_perSampleObj hf_an lam zhat
  have hin : AnalyticOnNhd ℝ
      (fun z : E ↦ ⟪gradient (perSampleObj f_loss lam zhat) z,
        gradient (perSampleObj f_loss lam zhat) z⟫_ℝ) Set.univ :=
    (innerSL ℝ).analyticOnNhd_bilinear Set.univ |>.comp
      (fun x hx ↦ AnalyticAt.prod (hgrad_an x hx) (hgrad_an x hx)) (mapsTo_univ _ _)
  simpa only [real_inner_self_eq_norm_sq] using hin

/-- Nonemptiness of `stationarySet` via global maximization of `perSampleObj`. -/
theorem nonempty_stationarySet [FiniteDimensional ℝ E] {f_loss : E → ℝ} {L_z : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) {lam : ℝ} (hlam : 0 < lam) (zhat : E) :
    (stationarySet f_loss lam zhat).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := (adversarialMaximizers_nonempty_isClosed hf_lip hlam zhat).1
  refine ⟨z₀, ?_⟩
  rw [mem_stationarySet_iff]
  have hmax : IsLocalMax (perSampleObj f_loss lam zhat) z₀ :=
    Eventually.of_forall fun w ↦ mem_adversarialMaximizers_iff.1 hz₀ w
  have hf0 : fderiv ℝ (perSampleObj f_loss lam zhat) z₀ = 0 := hmax.fderiv_eq_zero
  rw [gradient, hf0, map_zero]

end CompactAnalyticSubset

/-! ### 3. Finitely Many Connected Components and Critical Values (`cor:finite_critical_values`)
-/

section FiniteCriticalValues

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma closedBall_eq_compactBox_pi {n : ℕ} (x₀ : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.closedBall x₀ δ = Real.compactBox (fun i ↦ x₀ i - δ) (fun i ↦ x₀ i + δ) := by
  ext x
  rw [Metric.mem_closedBall, dist_pi_le_iff hδ, Real.mem_compactBox_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Real.dist_eq, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma image_connectedComponentIn_eq {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (h : α ≃ₜ β) {M : Set α} {z : α} (hz : z ∈ M) :
    h '' connectedComponentIn M z = connectedComponentIn (h '' M) (h z) := by
  refine Subset.antisymm ?_ ?_
  · exact (isPreconnected_connectedComponentIn.image h
        h.continuous.continuousOn).subset_connectedComponentIn
      ⟨z, mem_connectedComponentIn hz, rfl⟩
      (Set.image_mono (connectedComponentIn_subset (F := M) (x := z)))
  · have hsub : h.symm '' connectedComponentIn (h '' M) (h z) ⊆ connectedComponentIn M z :=
      (isPreconnected_connectedComponentIn.image h.symm
        h.symm.continuous.continuousOn).subset_connectedComponentIn
        ⟨h z, mem_connectedComponentIn ⟨z, hz, rfl⟩, h.symm_apply_apply z⟩
        ((Set.image_mono (connectedComponentIn_subset (F := h '' M) (x := h z))).trans
          (fun _ ⟨_, ⟨w, hw, hy⟩, hx⟩ ↦ by subst hx; subst hy; simpa using hw))
    intro y hy
    exact ⟨h.symm y, hsub ⟨y, hy, rfl⟩, h.apply_symm_apply y⟩

/-- Corollary C.2, Part 1: `stationarySet` has finitely
many connected components. -/
theorem finite_connectedComponents_stationarySet {f_loss : E → ℝ} {L_z : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) (hf_an : AnalyticOnNhd ℝ f_loss Set.univ)
    {lam : ℝ} (hlam : 0 < lam) (zhat : E) :
    (connectedComponentIn (stationarySet f_loss lam zhat) ''
      stationarySet f_loss lam zhat).Finite := by
  let n : ℕ := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let e : (Fin n → ℝ) ≃L[ℝ] E :=
    (b.repr.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin n) ℝ)).symm
  let M : Set E := stationarySet f_loss lam zhat
  let R : ℝ := (L_z : ℝ) / (2 * lam)
  let δ : ℝ := ‖(e.symm : E →L[ℝ] (Fin n → ℝ))‖ * R + 1
  have hδ : 0 < δ := by positivity
  let a : Fin n → ℝ := fun i ↦ e.symm zhat i - δ
  let b' : Fin n → ℝ := fun i ↦ e.symm zhat i + δ
  have hab : ∀ i : Fin n, a i < b' i := fun i ↦ by dsimp [a, b']; linarith
  have hM_sub : e.symm '' M ⊆ Real.compactBox a b' := by
    rintro x ⟨z, hzM, rfl⟩
    have hz_ball : z ∈ Metric.closedBall zhat R :=
      stationarySet_subset_closedBall hf_lip
        (fun y ↦ (hf_an y (mem_univ y)).differentiableAt) hlam zhat hzM
    have hz_norm : ‖z - zhat‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz_ball
    have hdist : dist (e.symm z) (e.symm zhat) ≤ δ := by
      rw [dist_eq_norm, ← map_sub]
      calc ‖e.symm (z - zhat)‖ ≤ ‖(e.symm : E →L[ℝ] (Fin n → ℝ))‖ * ‖z - zhat‖ :=
            (e.symm : E →L[ℝ] (Fin n → ℝ)).le_opNorm _
        _ ≤ ‖(e.symm : E →L[ℝ] (Fin n → ℝ))‖ * R :=
            mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)
        _ ≤ δ := by dsimp [δ]; linarith
    rw [← closedBall_eq_compactBox_pi (e.symm zhat) hδ.le]
    exact Metric.mem_closedBall.2 hdist
  let D : Real.OMinimalStructure :=
    FirstOrder.Language.toOMinimalStructureOfRealExpansion
      FirstOrder.Language.isOMinimal_restrictedAnalytic_real
  have hExp : D.IsExpansion Real.restrictedAnalyticFamily :=
    FirstOrder.Language.isExpansion_toOMinimalStructureOfRealExpansion
      FirstOrder.Language.isOMinimal_restrictedAnalytic_real
  let φ : (Fin n → ℝ) → ℝ := fun x ↦ ‖gradient (perSampleObj f_loss lam zhat) (e x)‖ ^ 2
  have hφ_an : AnalyticOnNhd ℝ φ Set.univ :=
    (analyticOnNhd_norm_sq_gradient_perSampleObj hf_an lam zhat).comp
      (e.analyticOnNhd Set.univ) (mapsTo_univ _ _)
  have hφ_def : D.IsDefinableFun (Real.compactBox a b') φ :=
    Real.OMinimalStructure.isDefinableFun_compactBox_of_analyticOnNhd hExp hab isOpen_univ
      (subset_univ _) hφ_an
  let S : Set (Fin n → ℝ) := { x : Fin n → ℝ | x ∈ Real.compactBox a b' ∧ φ x = 0 }
  have hS_def : D.IsDefinable S :=
    Real.OMinimalStructure.IsDefinable.eq_fun hφ_def
      (Real.OMinimalStructure.IsDefinableFun.const hφ_def.definable_domain 0)
  have hS_eq : S = e.symm '' M := by
    ext x
    constructor
    · rintro ⟨_, hxφ⟩
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      dsimp [M]
      rw [stationarySet_eq_zeroLocus_norm_sq]
      exact hxφ
    · intro hx
      refine ⟨hM_sub hx, ?_⟩
      rcases hx with ⟨z, hzM, rfl⟩
      dsimp [M] at hzM
      rw [stationarySet_eq_zeroLocus_norm_sq] at hzM
      simpa [φ] using hzM
  let S' : Set (Fin (0 + n) → ℝ) :=
    { x : Fin (0 + n) → ℝ | x ∘ Fin.cast (Nat.zero_add n).symm ∈ S }
  have hS'_def : D.IsDefinable S' :=
    Real.OMinimalStructure.IsDefinable.cast (Nat.zero_add n).symm hS_def
  obtain ⟨_, hbound⟩ :=
    Real.OMinimalStructure.exists_uniform_connectedComponent_bound (p := 0) (n := n) hS'_def
  have hS_fin : (connectedComponentIn S '' S).Finite := by
    have h0 := (hbound Fin.elim0).1
    have hfib : { y : Fin n → ℝ | Fin.append Fin.elim0 y ∈ S' } = S := by
      ext y
      have happ : Fin.append Fin.elim0 y ∘ Fin.cast (Nat.zero_add n).symm = y := by
        ext i
        change Fin.append Fin.elim0 y (Fin.cast (Nat.zero_add n).symm i) = y i
        have hcast : Fin.cast (Nat.zero_add n).symm i = Fin.natAdd 0 i := by
          ext; simp
        rw [hcast, Fin.append_right]
      simp only [S', mem_ofPred_eq, happ]
    simpa only [hfib] using h0
  have himg_sub : connectedComponentIn M '' M ⊆
      (fun C : Set (Fin n → ℝ) ↦ e.symm.toHomeomorph.symm '' C) ''
        (connectedComponentIn S '' S) := by
    rintro _ ⟨z, hzM, rfl⟩
    refine ⟨connectedComponentIn S (e.symm z), ⟨e.symm z, hS_eq ▸ ⟨z, hzM, rfl⟩, rfl⟩, ?_⟩
    rw [hS_eq]
    change e.symm.toHomeomorph.symm ''
        connectedComponentIn (e.symm.toHomeomorph '' M) (e.symm.toHomeomorph z) =
      connectedComponentIn M z
    rw [← image_connectedComponentIn_eq e.symm.toHomeomorph hzM]
    ext w
    simp
  exact (hS_fin.image _).subset himg_sub

/-- Corollary C.2, Part 2: the set of critical values
`perSampleObj f_loss lam zhat '' stationarySet f_loss lam zhat` is finite. -/
theorem finite_criticalValues_stationarySet {f_loss : E → ℝ} {L_z : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) (hf_an : AnalyticOnNhd ℝ f_loss Set.univ)
    {lam : ℝ} (hlam : 0 < lam) (zhat : E) :
    (perSampleObj f_loss lam zhat '' stationarySet f_loss lam zhat).Finite := by
  let g : E → ℝ := perSampleObj f_loss lam zhat
  let M : Set E := stationarySet f_loss lam zhat
  have hg_an : AnalyticOnNhd ℝ g Set.univ := analyticOnNhd_perSampleObj lam zhat hf_an
  have hex : ∀ x : M, ∃ r > (0 : ℝ), ∀ y ∈ Metric.ball x.1 r ∩ M, g y = g x.1 := by
    intro x
    obtain ⟨U, hU, μ, hμ, β, hβ, hineq⟩ :=
      VariationalAnalysis.exists_lojasiewicz_gradient_ineq_of_analyticAt (hg_an x.1 (mem_univ _))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨r, hr, fun y ⟨hy_ball, hyM⟩ ↦ ?_⟩
    have hgrad : gradient g y = 0 := mem_stationarySet_iff.1 hyM
    have hβ_pos : (0 : ℝ) < β := lt_trans zero_lt_one hβ.1
    have hle := hineq y (hball hy_ball)
    rw [hgrad, norm_zero, Real.zero_rpow hβ_pos.ne'] at hle
    have habs : |g y - g x.1| ≤ 0 := nonpos_of_mul_nonpos_right hle hμ
    exact sub_eq_zero.1 (abs_nonpos_iff.1 habs)
  choose r hr_pos hconst using hex
  have hcover : M ⊆ ⋃ x : M, Metric.ball x.1 (r x) := fun z hz ↦
    mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_pos ⟨z, hz⟩)⟩
  obtain ⟨s, hs⟩ := (isCompact_stationarySet hf_lip hf_an hlam zhat).elim_finite_subcover
    (fun x : M ↦ Metric.ball x.1 (r x)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hsub : g '' M ⊆ (fun x : M ↦ g x.1) '' (s : Set M) := by
    rintro _ ⟨y, hyM, rfl⟩
    obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.1 (hs hyM)
    exact ⟨x, hxs, (hconst x y ⟨hyx, hyM⟩).symm⟩
  exact (s.finite_toSet.image _).subset hsub

end FiniteCriticalValues

/-! ### 4. Ascent Operators and Kurdyka–Łojasiewicz Convergence (`lem:ascent_convergence`) -/

section AscentConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- One-step gradient ascent operator `A_i(z) = z + η • ∇ f_i(z)`. -/
def ascentStep (f_loss : E → ℝ) (lam η : ℝ) (zhat z : E) : E :=
  z + η • gradient (perSampleObj f_loss lam zhat) z

/-- Definitional unfolding of `ascentStep`. -/
theorem ascentStep_def (f_loss : E → ℝ) (lam η : ℝ) (zhat z : E) :
    ascentStep f_loss lam η zhat z = z + η • gradient (perSampleObj f_loss lam zhat) z := rfl

/-- `t`-step gradient ascent operator `A_i^t`. -/
def ascentIter (f_loss : E → ℝ) (lam η : ℝ) (zhat : E) : ℕ → E → E
  | 0 => id
  | t + 1 => ascentStep f_loss lam η zhat ∘ ascentIter f_loss lam η zhat t

/-- Zero-step evaluation of `ascentIter`. -/
@[simp] theorem ascentIter_zero (f_loss : E → ℝ) (lam η : ℝ) (zhat z : E) :
    ascentIter f_loss lam η zhat 0 z = z := rfl

/-- Successor evaluation of `ascentIter`. -/
@[simp] theorem ascentIter_succ (f_loss : E → ℝ) (lam η : ℝ) (zhat : E) (t : ℕ) (z : E) :
    ascentIter f_loss lam η zhat (t + 1) z =
      ascentStep f_loss lam η zhat (ascentIter f_loss lam η zhat t z) := rfl

/-- One-step evaluation of `ascentIter`. -/
theorem ascentIter_one (f_loss : E → ℝ) (lam η : ℝ) (zhat z : E) :
    ascentIter f_loss lam η zhat 1 z = ascentStep f_loss lam η zhat z := rfl

/-- Step-shift identity `A_i^{t+1}(z) = A_i^t(A_i(z))`. -/
theorem ascentIter_succ_apply (f_loss : E → ℝ) (lam η : ℝ) (zhat : E) (t : ℕ) (z : E) :
    ascentIter f_loss lam η zhat (t + 1) z =
      ascentIter f_loss lam η zhat t (ascentStep f_loss lam η zhat z) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [ascentIter_succ]; rw [← ascentIter_succ, ih]

/-- Asymptotic ascent operator `A_i^∞(z) = lim_{t → ∞} A_i^t(z)`. -/
def ascentLimit (f_loss : E → ℝ) (lam η : ℝ) (zhat z₀ : E) : E :=
  limUnder atTop (fun t : ℕ ↦ ascentIter f_loss lam η zhat t z₀)

/-- Definitional unfolding of `ascentLimit`. -/
theorem ascentLimit_def (f_loss : E → ℝ) (lam η : ℝ) (zhat z₀ : E) :
    ascentLimit f_loss lam η zhat z₀ =
      limUnder atTop (fun t : ℕ ↦ ascentIter f_loss lam η zhat t z₀) := rfl

/-- Joint one-step ascent operator `A` on `Fin B → E`. -/
def jointAscentStep {B : ℕ} (f_loss : E → ℝ) (lam η : ℝ) (zhat z : Fin B → E) : Fin B → E :=
  fun i ↦ ascentStep f_loss lam η (zhat i) (z i)

/-- Joint `t`-step ascent operator `A^t` on `Fin B → E`. -/
def jointAscentIter {B : ℕ} (f_loss : E → ℝ) (lam η : ℝ) (zhat : Fin B → E) (t : ℕ)
    (z : Fin B → E) : Fin B → E :=
  fun i ↦ ascentIter f_loss lam η (zhat i) t (z i)

/-- Zero-step evaluation of `jointAscentIter`. -/
@[simp] theorem jointAscentIter_zero {B : ℕ} (f_loss : E → ℝ) (lam η : ℝ)
    (zhat z : Fin B → E) :
    jointAscentIter f_loss lam η zhat 0 z = z := rfl

/-- Successor evaluation of `jointAscentIter`. -/
@[simp] theorem jointAscentIter_succ {B : ℕ} (f_loss : E → ℝ) (lam η : ℝ) (zhat : Fin B → E)
    (t : ℕ) (z : Fin B → E) :
    jointAscentIter f_loss lam η zhat (t + 1) z =
      jointAscentStep f_loss lam η zhat (jointAscentIter f_loss lam η zhat t z) := rfl

/-- Joint asymptotic ascent operator `A^∞` on `Fin B → E`. -/
def jointAscentLimit {B : ℕ} (f_loss : E → ℝ) (lam η : ℝ) (zhat z : Fin B → E) : Fin B → E :=
  fun i ↦ ascentLimit f_loss lam η (zhat i) (z i)

/-- Coordinate evaluation of `jointAscentLimit`. -/
@[simp] theorem jointAscentLimit_apply {B : ℕ} (f_loss : E → ℝ) (lam η : ℝ)
    (zhat z : Fin B → E) (i : Fin B) :
    jointAscentLimit f_loss lam η zhat z i = ascentLimit f_loss lam η (zhat i) (z i) := rfl

/-- Coordinatewise `L`-smoothness of `perSampleObj f_loss lam zhat` with constant
`L_zz + 2 * lam`. -/
theorem hasLipschitzGrad_perSampleObj {f_loss : E → ℝ} {L_zz : ℝ≥0}
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam : ℝ} (hlam : 0 ≤ lam) (zhat : E) :
    TauCeti.HasLipschitzGrad ((L_zz : ℝ) + 2 * lam) (perSampleObj f_loss lam zhat)
      (gradient (perSampleObj f_loss lam zhat)) := by
  refine ⟨by positivity, fun z ↦ ?_, fun x y ↦ ?_⟩
  · have h := (hasGradientAt_perSampleObj lam zhat (hf_diff z)).hasFDerivAt
    rw [← gradient_perSampleObj lam zhat (hf_diff z), toDual_eq_innerSL] at h
    exact h
  · rw [gradient_perSampleObj lam zhat (hf_diff x), gradient_perSampleObj lam zhat (hf_diff y)]
    have hsub : (gradient f_loss x - (2 * lam) • (x - zhat)) -
        (gradient f_loss y - (2 * lam) • (y - zhat)) =
        (gradient f_loss x - gradient f_loss y) - (2 * lam) • (x - y) := by module
    rw [hsub]
    have h1 := norm_sub_le (gradient f_loss x - gradient f_loss y) ((2 * lam) • (x - y))
    have h2 : ‖gradient f_loss x - gradient f_loss y‖ ≤ (L_zz : ℝ) * ‖x - y‖ := by
      simpa [dist_eq_norm] using hf_smooth.dist_le_mul x y
    have h3 : ‖(2 * lam) • (x - y)‖ = (2 * lam) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith

/-- Strong ascent condition: one step of `ascentStep`
increases `perSampleObj` by at least `(1 / η - L / 2) * ‖z' - z‖^2` and
`(1 - η * L / 2) * ‖∇ f_i(z)‖ * ‖z' - z‖`, where `L = L_zz + 2 * lam`. -/
theorem perSampleObj_ascentStep_ge {f_loss : E → ℝ} {L_zz : ℝ≥0}
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam η : ℝ} (hlam : 0 ≤ lam) (hη : 0 < η) (zhat z : E) :
    let L : ℝ := (L_zz : ℝ) + 2 * lam
    let z' : E := ascentStep f_loss lam η zhat z
    (1 / η - L / 2) * ‖z' - z‖ ^ 2 ≤
        perSampleObj f_loss lam zhat z' - perSampleObj f_loss lam zhat z ∧
      (1 - η * L / 2) * ‖gradient (perSampleObj f_loss lam zhat) z‖ * ‖z' - z‖ ≤
        perSampleObj f_loss lam zhat z' - perSampleObj f_loss lam zhat z := by
  intro L z'
  have hsm := hasLipschitzGrad_perSampleObj hf_smooth hf_diff hlam zhat
  have hdesc := hsm.neg.apply_le_add_inner_add_div_norm_sq z z'
  simp only [Pi.neg_apply, inner_neg_left] at hdesc
  have hz'_sub : z' - z = η • gradient (perSampleObj f_loss lam zhat) z := by
    simp [z', ascentStep]
  have hinner : ⟪gradient (perSampleObj f_loss lam zhat) z, z' - z⟫_ℝ =
      (1 / η) * ‖z' - z‖ ^ 2 := by
    have hgrad : gradient (perSampleObj f_loss lam zhat) z = η⁻¹ • (z' - z) := by
      rw [hz'_sub, smul_smul, inv_mul_cancel₀ hη.ne', one_smul]
    rw [hgrad, real_inner_smul_left, real_inner_self_eq_norm_sq, one_div]
  have h1 : (1 / η - L / 2) * ‖z' - z‖ ^ 2 ≤
      perSampleObj f_loss lam zhat z' - perSampleObj f_loss lam zhat z := by linarith
  have hnorm_eq : ‖z' - z‖ = η * ‖gradient (perSampleObj f_loss lam zhat) z‖ := by
    rw [hz'_sub, norm_smul, Real.norm_of_nonneg hη.le]
  have h2 : (1 - η * L / 2) * ‖gradient (perSampleObj f_loss lam zhat) z‖ * ‖z' - z‖ =
      (1 / η - L / 2) * ‖z' - z‖ ^ 2 := by
    rw [sq, hnorm_eq]; field_simp [hη.ne']
  exact ⟨h1, h2.symm ▸ h1⟩

/-- Monotonicity of `t ↦ perSampleObj f_loss lam zhat (ascentIter ... t z₀)` when
`0 < η ≤ 2 / (L_zz + 2 * lam)`. -/
theorem perSampleObj_ascentIter_monotone {f_loss : E → ℝ} {L_zz : ℝ≥0}
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam η : ℝ} (hlam : 0 ≤ lam) (hη_pos : 0 < η)
    (hη_le : η ≤ 2 / ((L_zz : ℝ) + 2 * lam)) (zhat z₀ : E) :
    Monotone (fun t : ℕ ↦ perSampleObj f_loss lam zhat (ascentIter f_loss lam η zhat t z₀)) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  have h := (perSampleObj_ascentStep_ge hf_smooth hf_diff hlam hη_pos zhat
    (ascentIter f_loss lam η zhat t z₀)).1
  have hnonneg : 0 ≤ 1 / η - ((L_zz : ℝ) + 2 * lam) / 2 := by
    rcases eq_or_lt_of_le (show 0 ≤ (L_zz : ℝ) + 2 * lam by positivity) with hL0 | hLpos
    · rw [← hL0, zero_div, sub_zero]; positivity
    · have hmul : η * ((L_zz : ℝ) + 2 * lam) ≤ 2 := (le_div_iff₀ hLpos).1 hη_le
      rw [sub_nonneg, div_le_div_iff₀ two_pos hη_pos]; linarith
  have hge : 0 ≤ (1 / η - ((L_zz : ℝ) + 2 * lam) / 2) *
      ‖ascentStep f_loss lam η zhat (ascentIter f_loss lam η zhat t z₀) -
        ascentIter f_loss lam η zhat t z₀‖ ^ 2 :=
    mul_nonneg hnonneg (sq_nonneg _)
  rw [ascentIter_succ]
  linarith [h, hge]

private lemma rpow_concave_mvt_ineq {θ a b : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (ha : 0 < a) (hb0 : 0 ≤ b) (hba : b ≤ a) :
    (1 - θ) * a ^ (-θ) * (a - b) ≤ a ^ (1 - θ) - b ^ (1 - θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · rw [Real.zero_rpow h1θ.ne', sub_zero, sub_zero, mul_assoc,
      ← Real.rpow_add_one ha.ne', neg_add_eq_sub]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ha.le _) (by linarith [hθ.1])
  · rcases eq_or_lt_of_le hba with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - θ)) (Set.Icc b a) :=
        (Real.continuous_rpow_const h1θ.le).continuousOn
      have hderiv : ∀ x ∈ Set.Ioo b a,
          HasDerivAt (fun t : ℝ ↦ t ^ (1 - θ)) ((1 - θ) * x ^ ((1 - θ) - 1)) x :=
        fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (hb_pos.trans hx.1).ne')
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - θ))
        ((1 - θ) * · ^ ((1 - θ) - 1)) hlt hcont hderiv
      have hξ_pos : 0 < ξ := hb_pos.trans hξ.1
      have hanti : a ^ (-θ) ≤ ξ ^ (-θ) := by
        rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
        · simp
        · rw [Real.rpow_neg ha.le, Real.rpow_neg hξ_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos θ)
            (Real.rpow_le_rpow hξ_pos.le hξ.2.le hθ.1)
      have hle : (1 - θ) * a ^ (-θ) ≤ (a ^ (1 - θ) - b ^ (1 - θ)) / (a - b) := by
        rw [← hslope, show (1 - θ) - 1 = -θ by ring]
        exact mul_le_mul_of_nonneg_left hanti h1θ.le
      exact (le_div_iff₀ (sub_pos.2 hlt)).1 hle

private lemma ascentIter_mem_closedBall {f_loss : E → ℝ} {L_z : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) {lam η : ℝ} (hlam : 0 < lam) (zhat z₀ : E)
    (hmono : Monotone (fun t : ℕ ↦ perSampleObj f_loss lam zhat
      (ascentIter f_loss lam η zhat t z₀))) :
    ∃ R₀ : ℝ, ∀ t : ℕ, ascentIter f_loss lam η zhat t z₀ ∈ Metric.closedBall zhat R₀ := by
  let F := perSampleObj f_loss lam zhat
  let z := fun t : ℕ ↦ ascentIter f_loss lam η zhat t z₀
  refine ⟨(L_z : ℝ) / (2 * lam) +
    Real.sqrt ((max (f_loss zhat - F z₀) 0 + (L_z : ℝ) ^ 2 / (4 * lam)) / lam), fun t ↦ ?_⟩
  have hge0 : F z₀ ≤ F (z t) := hmono (Nat.zero_le t)
  have hlip : f_loss (z t) - f_loss zhat ≤ (L_z : ℝ) * ‖z t - zhat‖ := by
    have hd := hf_lip.dist_le_mul (z t) zhat
    rw [Real.dist_eq, dist_eq_norm] at hd
    exact (le_abs_self _).trans hd
  have hsq : lam * (‖z t - zhat‖ - (L_z : ℝ) / (2 * lam)) ^ 2 ≤
      max (f_loss zhat - F z₀) 0 + (L_z : ℝ) ^ 2 / (4 * lam) := by
    have h1 : lam * ‖z t - zhat‖ ^ 2 - (L_z : ℝ) * ‖z t - zhat‖ ≤ f_loss zhat - F z₀ := by
      dsimp [F, perSampleObj] at hge0 ⊢; linarith
    have h2 : lam * (‖z t - zhat‖ - (L_z : ℝ) / (2 * lam)) ^ 2 =
        lam * ‖z t - zhat‖ ^ 2 - (L_z : ℝ) * ‖z t - zhat‖ + (L_z : ℝ) ^ 2 / (4 * lam) := by
      field_simp [hlam.ne']; ring
    linarith [le_max_left (f_loss zhat - F z₀) 0]
  have habs : |‖z t - zhat‖ - (L_z : ℝ) / (2 * lam)| ≤
      Real.sqrt ((max (f_loss zhat - F z₀) 0 + (L_z : ℝ) ^ 2 / (4 * lam)) / lam) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((le_div_iff₀' hlam).2 hsq)
  rw [Metric.mem_closedBall, dist_eq_norm]
  linarith [(abs_le.1 habs).2]

private lemma ascentIter_cluster_stationary {f_loss : E → ℝ} {L_zz : ℝ≥0}
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam η c_star : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) {zhat z₀ zBar : E}
    (hF_cont : Continuous (perSampleObj f_loss lam zhat))
    (hF_lim : Tendsto
      (fun t : ℕ ↦ perSampleObj f_loss lam zhat (ascentIter f_loss lam η zhat t z₀))
      atTop (𝓝 c_star))
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (fun n : ℕ ↦ ascentIter f_loss lam η zhat (φ n) z₀) atTop (𝓝 zBar)) :
    perSampleObj f_loss lam zhat zBar = c_star ∧ zBar ∈ stationarySet f_loss lam zhat := by
  let F := perSampleObj f_loss lam zhat
  let z := fun t : ℕ ↦ ascentIter f_loss lam η zhat t z₀
  have hF_lim' : Tendsto (fun t : ℕ ↦ F (z t)) atTop (𝓝 c_star) := hF_lim
  have hL_pos : 0 < (L_zz : ℝ) + 2 * lam := by positivity
  have hmul : η * ((L_zz : ℝ) + 2 * lam) < 2 := (lt_div_iff₀ hL_pos).1 hη_lt
  have hα_pos : 0 < 1 / η - ((L_zz : ℝ) + 2 * lam) / 2 := by
    rw [sub_pos, div_lt_div_iff₀ two_pos hη_pos]; linarith
  have hc_eq : F zBar = c_star :=
    tendsto_nhds_unique (hF_cont.continuousAt.tendsto.comp hφ_lim)
      (hF_lim'.comp hφ_mono.tendsto_atTop)
  refine ⟨hc_eq, ?_⟩
  have hdiff_lim : Tendsto (fun t ↦ F (z (t + 1)) - F (z t)) atTop (𝓝 0) := by
    simpa [sub_self] using (hF_lim'.comp (tendsto_add_atTop_nat 1)).sub hF_lim'
  have hstep_sq : Tendsto (fun t ↦ ‖z (t + 1) - z t‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_div] using hdiff_lim.div_const (1 / η - ((L_zz : ℝ) + 2 * lam) / 2))
      (fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
    exact (le_div_iff₀' hα_pos).2
      (perSampleObj_ascentStep_ge hf_smooth hf_diff hlam.le hη_pos zhat (z t)).1
  have hlim_z : Tendsto (fun t ↦ ‖z (t + 1) - z t‖) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hstep_sq
    simpa [Real.sqrt_sq (norm_nonneg _), Function.comp_def] using h
  have hgrad_norm : Tendsto (fun t ↦ ‖gradient F (z t)‖) atTop (𝓝 0) := by
    have heq : (fun t ↦ ‖gradient F (z t)‖) = fun t ↦ η⁻¹ * ‖z (t + 1) - z t‖ := by
      ext t
      have hstep : z (t + 1) - z t = η • gradient F (z t) := by simp [z, ascentStep, F]
      rw [hstep, norm_smul, Real.norm_of_nonneg hη_pos.le, inv_mul_cancel_left₀ hη_pos.ne']
    rw [heq]; simpa [mul_zero] using hlim_z.const_mul η⁻¹
  have hgrad_cont : Continuous (gradient F) :=
    (hasLipschitzGrad_perSampleObj hf_smooth hf_diff hlam.le zhat).continuous_grad
  have hnorm_lim : Tendsto (fun n ↦ ‖gradient F (z (φ n))‖) atTop (𝓝 ‖gradient F zBar‖) :=
    (continuous_norm.tendsto _).comp (hgrad_cont.continuousAt.tendsto.comp hφ_lim)
  exact mem_stationarySet_iff.2 (norm_eq_zero.1
    (tendsto_nhds_unique hnorm_lim (hgrad_norm.comp hφ_mono.tendsto_atTop)))

private lemma rpow_lojasiewicz_of_analyticAt [FiniteDimensional ℝ E] {F : E → ℝ} {zBar : E}
    (hF : AnalyticAt ℝ F zBar) :
    ∃ r > (0 : ℝ), ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ c > (0 : ℝ),
      ∀ y ∈ Metric.ball zBar r, c * |F y - F zBar| ^ θ ≤ ‖gradient F y‖ := by
  obtain ⟨U, hU, μ, hμ, β, hβ, hineq⟩ :=
    VariationalAnalysis.exists_lojasiewicz_gradient_ineq_of_analyticAt hF
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hβ_pos : (0 : ℝ) < β := lt_trans zero_lt_one hβ.1
  refine ⟨r, hr, β⁻¹, ⟨inv_nonneg.2 hβ_pos.le, inv_lt_one_of_one_lt₀ hβ.1⟩,
    μ ^ β⁻¹, Real.rpow_pos_of_pos hμ _, fun y hy ↦ ?_⟩
  have hpow := Real.rpow_le_rpow (mul_nonneg hμ.le (abs_nonneg _))
    (hineq y (hball hy)) (inv_nonneg.2 hβ_pos.le)
  rwa [Real.mul_rpow hμ.le (abs_nonneg _), ← Real.rpow_mul (norm_nonneg _),
    mul_inv_cancel₀ hβ_pos.ne', Real.rpow_one] at hpow

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma dist_add_le_sum_norm_step (z : ℕ → E) (k m : ℕ) :
    dist (z (k + m)) (z k) ≤ ∑ j ∈ Finset.range m, ‖z (k + j + 1) - z (k + j)‖ := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ]
    calc dist (z (k + (m + 1))) (z k)
        ≤ dist (z (k + (m + 1))) (z (k + m)) + dist (z (k + m)) (z k) := dist_triangle _ _ _
      _ = ‖z (k + m + 1) - z (k + m)‖ + dist (z (k + m)) (z k) := by
          rw [dist_eq_norm, Nat.add_assoc]
      _ ≤ ∑ j ∈ Finset.range m, ‖z (k + j + 1) - z (k + j)‖ +
            ‖z (k + m + 1) - z (k + m)‖ := by linarith

/-- Lemma C.3: under Lipschitz continuity, `L_zz`-smoothness,
real analyticity, `0 < lam`, and `0 < η < 2 / (L_zz + 2 * lam)`, the ascent iterates
`ascentIter f_loss lam η zhat t z₀` converge to a stationary point in `stationarySet`. -/
theorem ascentIter_tendsto_stationarySet [FiniteDimensional ℝ E] {f_loss : E → ℝ}
    {L_z L_zz : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_an : AnalyticOnNhd ℝ f_loss Set.univ)
    {lam η : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) (zhat z₀ : E) :
    ∃ z_star ∈ stationarySet f_loss lam zhat,
      Tendsto (fun t : ℕ ↦ ascentIter f_loss lam η zhat t z₀) atTop (𝓝 z_star) := by
  let F : E → ℝ := perSampleObj f_loss lam zhat
  let z : ℕ → E := fun t ↦ ascentIter f_loss lam η zhat t z₀
  let L : ℝ := (L_zz : ℝ) + 2 * lam
  have hf_diff : Differentiable ℝ f_loss := fun x ↦ (hf_an x (mem_univ x)).differentiableAt
  have hF_an : AnalyticOnNhd ℝ F Set.univ := analyticOnNhd_perSampleObj lam zhat hf_an
  have hF_cont : Continuous F := continuousOn_univ.1 hF_an.continuousOn
  have hL_pos : 0 < L := by positivity
  have hmul : η * L < 2 := (lt_div_iff₀ hL_pos).1 hη_lt
  have hα_pos : 0 < 1 / η - L / 2 := by rw [sub_pos, div_lt_div_iff₀ two_pos hη_pos]; linarith
  have hβ_pos : 0 < 1 - η * L / 2 := by linarith
  have hmono : Monotone (F ∘ z) :=
    perSampleObj_ascentIter_monotone hf_smooth hf_diff hlam.le hη_pos hη_lt.le zhat z₀
  have hbdd_top : BddAbove (Set.range (F ∘ z)) :=
    ⟨f_loss zhat + (L_z : ℝ) ^ 2 / (4 * lam), by
      rintro _ ⟨t, rfl⟩; exact droDualObjective_le_quadratic_bound hf_lip hlam zhat (z t)⟩
  let c_star : ℝ := ⨆ t : ℕ, F (z t)
  have hF_lim : Tendsto (F ∘ z) atTop (𝓝 c_star) := tendsto_atTop_ciSup hmono hbdd_top
  have hF_le : ∀ t : ℕ, F (z t) ≤ c_star := fun t ↦ le_ciSup hbdd_top t
  obtain ⟨R₀, hz_ball⟩ := ascentIter_mem_closedBall hf_lip hlam zhat z₀ hmono
  obtain ⟨zBar, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall zhat R₀).tendsto_subseq hz_ball
  obtain ⟨hc_eq, hzBar_stat⟩ := ascentIter_cluster_stationary hf_smooth hf_diff hlam hη_pos hη_lt
    hF_cont hF_lim hφ_mono hφ_lim
  let E_t : ℕ → ℝ := fun t ↦ c_star - F (z t)
  have hE_nonneg : ∀ t, 0 ≤ E_t t := fun t ↦ sub_nonneg.2 (hF_le t)
  have hE_anti : Antitone E_t :=
    antitone_nat_of_succ_le fun t ↦ sub_le_sub_left (hmono (Nat.le_succ t)) _
  have hE_lim : Tendsto E_t atTop (𝓝 0) := by
    have hsub : Tendsto (fun t ↦ c_star - F (z t)) atTop (𝓝 (c_star - c_star)) :=
      tendsto_const_nhds.sub hF_lim
    rwa [sub_self] at hsub
  by_cases hhit : ∃ k : ℕ, E_t k = 0
  · obtain ⟨k, hk⟩ := hhit
    have hfix : ∀ d : ℕ, z (k + d) = z k := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        have hle_c : F (z (k + d + 1)) ≤ c_star := hF_le (k + d + 1)
        have hge_k : F (z (k + d)) = c_star := by rw [ih]; linarith [hk]
        have hdesc : (1 / η - L / 2) * ‖z (k + d + 1) - z (k + d)‖ ^ 2 ≤
            F (z (k + d + 1)) - F (z (k + d)) := by
          simpa only [F, z, L, ascentIter_succ] using
            (perSampleObj_ascentStep_ge hf_smooth hf_diff hlam.le hη_pos zhat (z (k + d))).1
        have hsq0 : ‖z (k + d + 1) - z (k + d)‖ ^ 2 ≤ 0 :=
          nonpos_of_mul_nonpos_right (by linarith) hα_pos
        exact (sub_eq_zero.1 (norm_eq_zero.1
          (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))))).trans ih
    have htend : Tendsto z atTop (𝓝 (z k)) := tendsto_atTop_of_eventually_const fun m hm ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; exact hfix d
    exact ⟨zBar, hzBar_stat,
      (tendsto_nhds_unique (htend.comp hφ_mono.tendsto_atTop) hφ_lim) ▸ htend⟩
  · have hE_pos : ∀ t : ℕ, 0 < E_t t := fun t ↦
      lt_of_le_of_ne (hE_nonneg t) (Ne.symm fun h ↦ hhit ⟨t, h⟩)
    obtain ⟨r, hr, θ, hθ, c, hc, hkl⟩ := rpow_lojasiewicz_of_analyticAt (hF_an zBar (mem_univ _))
    have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
    let C₁ : ℝ := 1 / (1 - η * L / 2) / (c * (1 - θ))
    have hC₁_pos : 0 < C₁ := by positivity
    have hstep_bound : ∀ m : ℕ, z m ∈ Metric.ball zBar r →
        ‖z (m + 1) - z m‖ ≤ C₁ * (E_t m ^ (1 - θ) - E_t (m + 1) ^ (1 - θ)) := fun m hm_ball ↦ by
      have hgrad_kl : c * E_t m ^ θ ≤ ‖gradient F (z m)‖ := by
        have h1 := hkl (z m) hm_ball
        change F zBar = c_star at hc_eq
        rwa [hc_eq, abs_of_nonpos (sub_nonpos.2 (hF_le m)), neg_sub] at h1
      have hdesc : (1 - η * L / 2) * ‖gradient F (z m)‖ * ‖z (m + 1) - z m‖ ≤
          F (z (m + 1)) - F (z m) := by
        simpa only [F, z, L, ascentIter_succ] using
          (perSampleObj_ascentStep_ge hf_smooth hf_diff hlam.le hη_pos zhat (z m)).2
      have hkl_mul : (1 - η * L / 2) * c * E_t m ^ θ * ‖z (m + 1) - z m‖ ≤
          E_t m - E_t (m + 1) := by
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hgrad_kl hβ_pos.le) (norm_nonneg (z (m + 1) - z m))
        dsimp [E_t] at ⊢; linarith
      have hpow_neg : 0 < E_t m ^ (-θ) := Real.rpow_pos_of_pos (hE_pos m) (-θ)
      have hmul_pow : (1 - η * L / 2) * c * ‖z (m + 1) - z m‖ ≤
          E_t m ^ (-θ) * (E_t m - E_t (m + 1)) := by
        have h1 := mul_le_mul_of_nonneg_left hkl_mul hpow_neg.le
        have hinv : E_t m ^ (-θ) * E_t m ^ θ = 1 := by
          rw [← Real.rpow_add (hE_pos m), neg_add_cancel, Real.rpow_zero]
        calc (1 - η * L / 2) * c * ‖z (m + 1) - z m‖
            = (1 - η * L / 2) * c * (E_t m ^ (-θ) * E_t m ^ θ) * ‖z (m + 1) - z m‖ := by
              rw [hinv, mul_one]
          _ = E_t m ^ (-θ) * ((1 - η * L / 2) * c * E_t m ^ θ * ‖z (m + 1) - z m‖) := by ring
          _ ≤ E_t m ^ (-θ) * (E_t m - E_t (m + 1)) := h1
      have hmvt := rpow_concave_mvt_ineq hθ (hE_pos m) (hE_nonneg (m + 1))
        (hE_anti (Nat.le_succ m))
      have hcomb : (1 - η * L / 2) * (c * (1 - θ)) * ‖z (m + 1) - z m‖ ≤
          E_t m ^ (1 - θ) - E_t (m + 1) ^ (1 - θ) := by
        have h1 := mul_le_mul_of_nonneg_left hmul_pow h1θ.le; linarith
      calc ‖z (m + 1) - z m‖
          = C₁ * ((1 - η * L / 2) * (c * (1 - θ)) * ‖z (m + 1) - z m‖) := by
            dsimp [C₁]; field_simp [hβ_pos.ne', hc.ne', h1θ.ne']
        _ ≤ C₁ * (E_t m ^ (1 - θ) - E_t (m + 1) ^ (1 - θ)) :=
            mul_le_mul_of_nonneg_left hcomb hC₁_pos.le
    have hE_rpow_lim : Tendsto (fun t : ℕ ↦ C₁ * E_t t ^ (1 - θ)) atTop (𝓝 0) := by
      have hc0 : Tendsto (fun t : ℕ ↦ C₁ * E_t t ^ (1 - θ)) atTop
          (𝓝 (C₁ * (0 : ℝ) ^ (1 - θ))) :=
        tendsto_const_nhds.mul (((Real.continuous_rpow_const h1θ.le).tendsto 0).comp hE_lim)
      rwa [Real.zero_rpow h1θ.ne', mul_zero] at hc0
    have hev_z : ∀ᶠ n : ℕ in atTop, dist (z (φ n)) zBar < r / 2 :=
      hφ_lim.eventually (Metric.ball_mem_nhds zBar (half_pos hr))
    have hev_r : ∀ᶠ n : ℕ in atTop, C₁ * E_t (φ n) ^ (1 - θ) < r / 2 :=
      (hE_rpow_lim.comp hφ_mono.tendsto_atTop).eventually (Iio_mem_nhds (half_pos hr))
    obtain ⟨N, hN_z, hN_r⟩ := (hev_z.and hev_r).exists
    let k : ℕ := φ N
    have htrap : ∀ d : ℕ, z (k + d) ∈ Metric.ball zBar r ∧
        ∑ j ∈ Finset.range d, ‖z (k + j + 1) - z (k + j)‖ ≤
          C₁ * (E_t k ^ (1 - θ) - E_t (k + d) ^ (1 - θ)) := fun d ↦ by
      induction d with
      | zero => exact ⟨Metric.mem_ball.2 (hN_z.trans (half_lt_self hr)), by simp⟩
      | succ d ih =>
        have hstep := hstep_bound (k + d) ih.1
        have hsum_le : ∑ j ∈ Finset.range (d + 1), ‖z (k + j + 1) - z (k + j)‖ ≤
            C₁ * (E_t k ^ (1 - θ) - E_t (k + (d + 1)) ^ (1 - θ)) := by
          rw [Finset.sum_range_succ]; simp only [Nat.add_assoc k d 1] at hstep ⊢; linarith [ih.2]
        have hball_succ : z (k + (d + 1)) ∈ Metric.ball zBar r := by
          rw [Metric.mem_ball]
          have hdist := dist_add_le_sum_norm_step z k (d + 1)
          have hE_nn : 0 ≤ C₁ * E_t (k + (d + 1)) ^ (1 - θ) :=
            mul_nonneg hC₁_pos.le (Real.rpow_nonneg (hE_nonneg _) _)
          calc dist (z (k + (d + 1))) zBar
              ≤ dist (z (k + (d + 1))) (z k) + dist (z k) zBar := dist_triangle _ _ _
            _ ≤ C₁ * (E_t k ^ (1 - θ) - E_t (k + (d + 1)) ^ (1 - θ)) + dist (z k) zBar := by
                linarith
            _ ≤ C₁ * E_t k ^ (1 - θ) + dist (z k) zBar := by linarith
            _ < r / 2 + r / 2 := add_lt_add hN_r hN_z
            _ = r := add_halves r
        exact ⟨hball_succ, hsum_le⟩
    have hsum_bdd : ∀ d : ℕ, ∑ j ∈ Finset.range d, ‖z (k + j + 1) - z (k + j)‖ ≤
        C₁ * E_t k ^ (1 - θ) := fun d ↦ by
      have h1 := (htrap d).2
      have hE_nn : 0 ≤ C₁ * E_t (k + d) ^ (1 - θ) :=
        mul_nonneg hC₁_pos.le (Real.rpow_nonneg (hE_nonneg _) _)
      linarith
    have hsumm_shift : Summable (fun j : ℕ ↦ ‖z (k + j + 1) - z (k + j)‖) :=
      summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hsum_bdd
    have hsumm : Summable (fun m : ℕ ↦ dist (z m) (z (m + 1))) := by
      have hs1 : Summable (fun m : ℕ ↦ ‖z (m + 1) - z m‖) :=
        (summable_nat_add_iff k).1
          (by simpa only [Nat.add_comm k, Nat.add_assoc] using hsumm_shift)
      rw [show (fun m : ℕ ↦ dist (z m) (z (m + 1))) = fun m ↦ ‖z (m + 1) - z m‖ from
        funext fun m ↦ by rw [dist_comm, dist_eq_norm]]
      exact hs1
    obtain ⟨z_star, hz_star⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsumm)
    exact ⟨zBar, hzBar_stat,
      (tendsto_nhds_unique (hz_star.comp hφ_mono.tendsto_atTop) hφ_lim) ▸ hz_star⟩

/-- `ascentLimit` always lands in `stationarySet` under the hypotheses of
`lem:ascent_convergence`. -/
theorem ascentLimit_mem_stationarySet [FiniteDimensional ℝ E] {f_loss : E → ℝ} {L_z L_zz : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) (hf_smooth : IsGradientLipschitz f_loss L_zz)
    (hf_an : AnalyticOnNhd ℝ f_loss Set.univ) {lam η : ℝ} (hlam : 0 < lam)
    (hη_pos : 0 < η) (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) (zhat z₀ : E) :
    ascentLimit f_loss lam η zhat z₀ ∈ stationarySet f_loss lam zhat := by
  obtain ⟨z_star, hz_stat, hlim⟩ :=
    ascentIter_tendsto_stationarySet hf_lip hf_smooth hf_an hlam hη_pos hη_lt zhat z₀
  rwa [ascentLimit, hlim.limUnder_eq]

/-- Convergence of `ascentIter` to `ascentLimit` under the hypotheses of
`lem:ascent_convergence`. -/
theorem ascentIter_tendsto_ascentLimit [FiniteDimensional ℝ E] {f_loss : E → ℝ} {L_z L_zz : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) (hf_smooth : IsGradientLipschitz f_loss L_zz)
    (hf_an : AnalyticOnNhd ℝ f_loss Set.univ) {lam η : ℝ} (hlam : 0 < lam)
    (hη_pos : 0 < η) (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) (zhat z₀ : E) :
    Tendsto (fun t : ℕ ↦ ascentIter f_loss lam η zhat t z₀) atTop
      (𝓝 (ascentLimit f_loss lam η zhat z₀)) := by
  obtain ⟨z_star, _, hlim⟩ :=
    ascentIter_tendsto_stationarySet hf_lip hf_smooth hf_an hlam hη_pos hη_lt zhat z₀
  rwa [ascentLimit, hlim.limUnder_eq]

end AscentConvergence

end Papers.arxiv_2609_31363

end
