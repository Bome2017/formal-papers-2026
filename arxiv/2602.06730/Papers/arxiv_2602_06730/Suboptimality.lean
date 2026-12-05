module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2602_06730.GradientDescent
public import Papers.arxiv_2602_06730.RiskMinimization

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Suboptimality Guarantees for Robust Performative Prediction (`arXiv:2602.06730v2`)

Distribution-shift Lipschitz continuity of the decoupled performative risk in its distribution
argument, continuity of the diagonal performative risk, existence of a distributionally robust
performative optimum, equilibrium-to-optimum parameter and excess-risk suboptimality bounds, and a
two-dimensional Euclidean dynamic credit-scoring witness simultaneously inhabiting all algorithmic
and equilibrium hypotheses for Siyi Wang, Zifan Wang, and Karl H. Johansson, *Wasserstein Robust
Performative Prediction via Lagrangian Relaxation* (`arXiv:2602.06730v2`, 2026-07-01 source
revision).

## Main declarations

- **Decoupled risk distribution-shift regularity and performative optimum existence**:
  `Papers.arxiv_2602_06730.abs_decoupledRisk_sub_fst_le`,
  `Papers.arxiv_2602_06730.continuousOn_decoupledRisk_diag`,
  `Papers.arxiv_2602_06730.exists_isRobustPerformativeOptimum`.
- **Equilibrium-to-optimum suboptimality guarantees**:
  `Papers.arxiv_2602_06730.norm_sub_le_of_isRobustPerformativeStable_of_optimum`,
  `Papers.arxiv_2602_06730.decoupledRisk_sub_le_of_isRobustPerformativeStable_of_optimum`,
  `Papers.arxiv_2602_06730.suboptimality_of_isRobustPerformativeStable_of_optimum`.
- **Two-dimensional non-degenerate dynamic credit-scoring witness**:
  `Papers.arxiv_2602_06730.exists_quadratic_penalty_performative_witness`.

## Source correspondence

Anchored to `{3analysis,4simulation,6appendix}.tex`:

- `3analysis.tex` (`\label{sec:analysis}`, lines 1–19) and
  `6appendix.tex` (lines 355–369): `abs_decoupledRisk_sub_fst_le`,
  `continuousOn_decoupledRisk_diag`, `exists_isRobustPerformativeOptimum`.
- `3analysis.tex` (`\label{theorem:suboptimality}`, lines 22–46):
  `norm_sub_le_of_isRobustPerformativeStable_of_optimum`,
  `decoupledRisk_sub_le_of_isRobustPerformativeStable_of_optimum`,
  `suboptimality_of_isRobustPerformativeStable_of_optimum`.
- `4simulation.tex` (`\label{sec:simulation}`, lines 8–26):
  `exists_quadratic_penalty_performative_witness`.
-/

public section

namespace Papers.arxiv_2602_06730

open Filter MeasureTheory Set
open Performative (IsEpsilonSensitive abs_integral_sub_integral_le_of_isEpsilonSensitive
  isEpsilonSensitive_dirac_iff isFirstOrderOptimalOn_iff isFirstOrderOptimalOn_of_isMinOn
  meanVec meanVec_dirac quadratic_growth_of_isFirstOrderOptimalOn)
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Decoupled risk distribution-shift regularity and performative optimum existence -/

section DecoupledRiskRegularity

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]

private lemma surrogateLipXi_nonneg {Θ : Set E} {lam_min lam_max L_lam H_lam L_ζ D_ξ μ : ℝ}
    {lam : E → ℝ}
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hμ : 0 < μ) (hL_ζ : 0 ≤ L_ζ) (hD_ξ : 0 ≤ D_ξ) :
    0 ≤ surrogateLipXi lam_max L_ζ D_ξ μ := by
  obtain ⟨_, hlam_min0, hminmax, _, _, _, _, _⟩ := isPenaltyRegularOn_iff.mp hlam
  have hlam_max0 : 0 ≤ lam_max := hlam_min0.trans hminmax
  rw [surrogateLipXi_apply]
  positivity

/-- **Distribution-shift Lipschitz bound for `decoupledRisk` in its first argument**: when `Ξ` is
compact, `P_hat` maps `Θ` into `supportedProbMeasures Ξ` and is `ε`-sensitive on `Θ`, `l`
satisfies `IsLossSmoothOn` and is `L_ζ`-Lipschitz in its second argument on `Ξ` (`0 ≤ L_ζ`),
`robustSurrogate l lam sqDistCost` satisfies `IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ`
(`0 < μ`), and `lam` satisfies `IsPenaltyRegularOn`, every `θ₁, θ₂, θ'` in `Θ` satisfies
`|decoupledRisk ... θ₁ θ' - decoupledRisk ... θ₂ θ'| ≤ ε * L_ξ^f * ‖θ₁ - θ₂‖`, where
`L_ξ^f = surrogateLipXi lam_max L_ζ (Metric.diam Ξ) μ`. -/
theorem abs_decoupledRisk_sub_fst_le {Θ : Set E} {Ξ : Set F}
    {ε L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ L_ζ : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F}
    (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hsens : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hL_ζ : 0 ≤ L_ζ)
    (hl_lip : ∀ θ ∈ Θ, ∀ ζ ∈ Ξ, ∀ ζ' ∈ Ξ, |l θ ζ - l θ ζ'| ≤ L_ζ * ‖ζ - ζ'‖)
    {θ₁ θ₂ θ' : E} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) (hθ' : θ' ∈ Θ) :
    |decoupledRisk l lam sqDistCost Ξ P_hat θ₁ θ' -
      decoupledRisk l lam sqDistCost Ξ P_hat θ₂ θ'| ≤
      ε * surrogateLipXi lam_max L_ζ (Metric.diam Ξ) μ * ‖θ₁ - θ₂‖ := by
  set L_ξ_f : ℝ := surrogateLipXi lam_max L_ζ (Metric.diam Ξ) μ
  have hP₁ : P_hat θ₁ ∈ supportedProbMeasures Ξ := hP θ₁ hθ₁
  have hP₂ : P_hat θ₂ ∈ supportedProbMeasures Ξ := hP θ₂ hθ₂
  obtain ⟨ξ₀, hξ₀⟩ := nonempty_of_mem_supportedProbMeasures hP₁
  have hΞne : Ξ.Nonempty := ⟨ξ₀, hξ₀⟩
  have hΞconv : Convex ℝ Ξ := (strongConcaveOn_iff_convex.mp (hconc.strongConcaveOn hθ₁ hξ₀)).1
  have hL_ξ_nn : 0 ≤ L_ξ_f := surrogateLipXi_nonneg hlam hconc.pos hL_ζ Metric.diam_nonneg
  let f_ext : F → ℝ := fun ξ ↦ worstCaseSurrogate l lam sqDistCost Ξ θ' (projOn Ξ ξ)
  have hf_lip : ∀ ξ₁ ξ₂ : F, |f_ext ξ₁ - f_ext ξ₂| ≤ L_ξ_f * dist ξ₁ ξ₂ := by
    intro ξ₁ ξ₂
    have hπ₁ : projOn Ξ ξ₁ ∈ Ξ := projOn_mem hΞne hΞ.isClosed hΞconv ξ₁
    have hπ₂ : projOn Ξ ξ₂ ∈ Ξ := projOn_mem hΞne hΞ.isClosed hΞconv ξ₂
    have h1 := abs_worstCaseSurrogate_sub_xi_le hΞne hΞ hl hconc hlam hL_ζ hl_lip
      hθ' hπ₁ hπ₂
    have h2 := norm_projOn_sub_projOn_le hΞne hΞ.isClosed hΞconv ξ₁ ξ₂
    rw [← dist_eq_norm ξ₁ ξ₂] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hL_ξ_nn)
  have hae₁ : f_ext =ᵐ[P_hat θ₁] worstCaseSurrogate l lam sqDistCost Ξ θ' :=
    (ae_mem_of_mem_supportedProbMeasures hP₁).mono fun ξ hξ ↦ by
      simp only [f_ext, projOn_eq_self_of_mem hΞne hΞ.isClosed hΞconv hξ]
  have hae₂ : f_ext =ᵐ[P_hat θ₂] worstCaseSurrogate l lam sqDistCost Ξ θ' :=
    (ae_mem_of_mem_supportedProbMeasures hP₂).mono fun ξ hξ ↦ by
      simp only [f_ext, projOn_eq_self_of_mem hΞne hΞ.isClosed hΞconv hξ]
  have hint₁ : Integrable f_ext (P_hat θ₁) :=
    (integrable_worstCaseSurrogate_xi hΞ hl hP₁ lam θ').congr hae₁.symm
  have hint₂ : Integrable f_ext (P_hat θ₂) :=
    (integrable_worstCaseSurrogate_xi hΞ hl hP₂ lam θ').congr hae₂.symm
  have hkr := abs_integral_sub_integral_le_of_isEpsilonSensitive hsens hL_ξ_nn hf_lip
    measurable_edist (x := (⟨θ₁, hθ₁⟩ : Θ)) (x' := (⟨θ₂, hθ₂⟩ : Θ)) hint₁ hint₂
  have hint_eq₁ : ∫ ξ, f_ext ξ ∂(P_hat θ₁) = decoupledRisk l lam sqDistCost Ξ P_hat θ₁ θ' := by
    rw [decoupledRisk_apply]
    exact integral_congr_ae hae₁
  have hint_eq₂ : ∫ ξ, f_ext ξ ∂(P_hat θ₂) = decoupledRisk l lam sqDistCost Ξ P_hat θ₂ θ' := by
    rw [decoupledRisk_apply]
    exact integral_congr_ae hae₂
  have hdist : dist (⟨θ₁, hθ₁⟩ : Θ) (⟨θ₂, hθ₂⟩ : Θ) = ‖θ₁ - θ₂‖ := by
    rw [Subtype.dist_eq, dist_eq_norm]
  rw [hint_eq₁, hint_eq₂, hdist] at hkr
  linarith

/-- **Continuity of the diagonal robust performative risk**: under compact `Ξ`, `ε`-sensitivity
of `P_hat` into `supportedProbMeasures Ξ`, `IsLossSmoothOn`, `IsSurrogateConcaveOn Θ Ξ l lam
sqDistCost μ` (`0 < μ`), `L_ζ`-Lipschitzness of `l(θ, ·)` on `Ξ`, and `IsPenaltyRegularOn` (without
requiring convexity or strong convexity in `θ`), the diagonal risk
`θ ↦ decoupledRisk l lam sqDistCost Ξ P_hat θ θ` is continuous on `Θ`. -/
theorem continuousOn_decoupledRisk_diag {Θ : Set E} {Ξ : Set F}
    {ε L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ L_ζ : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F}
    (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hsens : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hL_ζ : 0 ≤ L_ζ)
    (hl_lip : ∀ θ ∈ Θ, ∀ ζ ∈ Ξ, ∀ ζ' ∈ Ξ, |l θ ζ - l θ ζ'| ≤ L_ζ * ‖ζ - ζ'‖) :
    ContinuousOn (fun θ ↦ decoupledRisk l lam sqDistCost Ξ P_hat θ θ) Θ := by
  rw [Metric.continuousOn_iff]
  intro θ₀ hθ₀ δ hδ
  set C : ℝ := ε * surrogateLipXi lam_max L_ζ (Metric.diam Ξ) μ
  have hC_nn : 0 ≤ C :=
    mul_nonneg hsens.nonneg (surrogateLipXi_nonneg hlam hconc.pos hL_ζ Metric.diam_nonneg)
  have hC1_pos : 0 < C + 1 := by linarith
  have hsnd_cont : ContinuousAt (fun θ ↦ decoupledRisk l lam sqDistCost Ξ P_hat θ₀ θ) θ₀ :=
    (continuous_decoupledRisk_snd hΞ hl hlam (hP θ₀ hθ₀)).continuousAt
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hsnd_cont (δ / 2) (half_pos hδ)
  refine ⟨min r₁ ((δ / 2) / (C + 1)), lt_min hr₁_pos (div_pos (half_pos hδ) hC1_pos),
    fun θ hθ hdist ↦ ?_⟩
  have hdist₁ : dist θ θ₀ < r₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist₂ : dist θ θ₀ < (δ / 2) / (C + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
  have hterm₁ : |decoupledRisk l lam sqDistCost Ξ P_hat θ θ -
      decoupledRisk l lam sqDistCost Ξ P_hat θ₀ θ| < δ / 2 := by
    have hshift := abs_decoupledRisk_sub_fst_le hΞ hP hsens hl hconc hlam hL_ζ
      hl_lip hθ hθ₀ hθ
    rw [← dist_eq_norm θ θ₀] at hshift
    have hlt_mul : (C + 1) * dist θ θ₀ < δ / 2 := by
      have hmul := mul_lt_mul_of_pos_left hdist₂ hC1_pos
      rwa [mul_div_cancel₀ _ hC1_pos.ne'] at hmul
    have hle_mul : C * dist θ θ₀ ≤ (C + 1) * dist θ θ₀ := by
      nlinarith [dist_nonneg (x := θ) (y := θ₀)]
    exact lt_of_le_of_lt hshift (lt_of_le_of_lt hle_mul hlt_mul)
  have hterm₂ : |decoupledRisk l lam sqDistCost Ξ P_hat θ₀ θ -
      decoupledRisk l lam sqDistCost Ξ P_hat θ₀ θ₀| < δ / 2 := by
    simpa only [Real.dist_eq] using hr₁ hdist₁
  rw [Real.dist_eq]
  have hsplit : decoupledRisk l lam sqDistCost Ξ P_hat θ θ -
      decoupledRisk l lam sqDistCost Ξ P_hat θ₀ θ₀ =
      (decoupledRisk l lam sqDistCost Ξ P_hat θ θ -
        decoupledRisk l lam sqDistCost Ξ P_hat θ₀ θ) +
      (decoupledRisk l lam sqDistCost Ξ P_hat θ₀ θ -
        decoupledRisk l lam sqDistCost Ξ P_hat θ₀ θ₀) := by ring
  rw [hsplit]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

/-- **Existence of a distributionally robust performative optimum**: when `Θ` is nonempty and
compact, `Ξ` is compact, `P_hat` maps `Θ` into `supportedProbMeasures Ξ` and is `ε`-sensitive on
`Θ`, `l` satisfies `IsLossSmoothOn` and `L_ζ`-Lipschitzness in its second argument on `Ξ`,
`robustSurrogate l lam sqDistCost` satisfies `IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ`
(`0 < μ`), and `lam` satisfies `IsPenaltyRegularOn`, there exists `θ_o` satisfying
`IsRobustPerformativeOptimum Θ Ξ l lam sqDistCost P_hat θ_o`. -/
theorem exists_isRobustPerformativeOptimum {Θ : Set E} {Ξ : Set F}
    {ε L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ L_ζ : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F}
    (hΘne : Θ.Nonempty) (hΘcomp : IsCompact Θ)
    (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hsens : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hL_ζ : 0 ≤ L_ζ)
    (hl_lip : ∀ θ ∈ Θ, ∀ ζ ∈ Ξ, ∀ ζ' ∈ Ξ, |l θ ζ - l θ ζ'| ≤ L_ζ * ‖ζ - ζ'‖) :
    ∃ θ_o, IsRobustPerformativeOptimum Θ Ξ l lam sqDistCost P_hat θ_o := by
  obtain ⟨θ_o, hθ_o, hmin⟩ := hΘcomp.exists_isMinOn hΘne
    (continuousOn_decoupledRisk_diag hΞ hP hsens hl hconc hlam hL_ζ hl_lip)
  exact ⟨θ_o, isRobustPerformativeOptimum_iff.mpr ⟨hθ_o, hmin⟩⟩

end DecoupledRiskRegularity

/-! ### Equilibrium-to-optimum suboptimality guarantees -/

section SuboptimalityBounds

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]

/-- **Parameter suboptimality bound between a robust performative stable point and a robust
performative optimum**: under convex `Θ`, compact `Ξ`, `ε`-sensitivity of `P_hat` into
`supportedProbMeasures Ξ`, `IsLossSmoothOn`, `IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ`
(`0 < μ`), `L_ζ`-Lipschitzness of `l(θ, ·)` on `Ξ`, `IsPenaltyRegularOn`, `γ_l`-strong convexity
of `θ ↦ l θ ζ` on `Θ`, and positive effective curvature `0 < γ_l - H_lam * Metric.diam Ξ ^ 2`, any
robust performative stable point `θ_s` and robust performative optimum `θ_o` satisfy
`‖θ_s - θ_o‖ ≤ 2 * ε * L_ξ^f / (γ_l - H_lam * Metric.diam Ξ ^ 2)`, where
`L_ξ^f = surrogateLipXi lam_max L_ζ (Metric.diam Ξ) μ`. -/
theorem norm_sub_le_of_isRobustPerformativeStable_of_optimum {Θ : Set E} {Ξ : Set F}
    {ε L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ L_ζ γ_l : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F}
    (hΘconv : Convex ℝ Θ)
    (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hsens : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hL_ζ : 0 ≤ L_ζ)
    (hl_lip : ∀ θ ∈ Θ, ∀ ζ ∈ Ξ, ∀ ζ' ∈ Ξ, |l θ ζ - l θ ζ'| ≤ L_ζ * ‖ζ - ζ'‖)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ))
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2)
    {θ_s θ_o : E}
    (hstab : IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s)
    (hopt : IsRobustPerformativeOptimum Θ Ξ l lam sqDistCost P_hat θ_o) :
    ‖θ_s - θ_o‖ ≤
      2 * ε * surrogateLipXi lam_max L_ζ (Metric.diam Ξ) μ /
        (γ_l - H_lam * Metric.diam Ξ ^ 2) := by
  set γ : ℝ := γ_l - H_lam * Metric.diam Ξ ^ 2
  set L_ξ_f : ℝ := surrogateLipXi lam_max L_ζ (Metric.diam Ξ) μ
  obtain ⟨hθ_s, hmin_s⟩ := isRobustPerformativeStable_iff.mp hstab
  obtain ⟨hθ_o, hmin_o⟩ := isRobustPerformativeOptimum_iff.mp hopt
  have hPs : P_hat θ_s ∈ supportedProbMeasures Ξ := hP θ_s hθ_s
  have hL_ξ_nn : 0 ≤ L_ξ_f := surrogateLipXi_nonneg hlam hconc.pos hL_ζ Metric.diam_nonneg
  have hsc : StrongConvexOn Θ γ (decoupledRisk l lam sqDistCost Ξ P_hat θ_s) :=
    strongConvexOn_decoupledRisk_snd hΘconv hΞ hl hlam hl_sc hPs
  let g_s : E → E := fun x ↦
    ∫ ξ, gradient (fun w ↦ worstCaseSurrogate l lam sqDistCost Ξ w ξ) x ∂(P_hat θ_s)
  have hgrad := Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_decoupledRisk_snd hΞ hl hconc hlam hPs hθ_s)
  have hfo := isFirstOrderOptimalOn_of_isMinOn (g := g_s) hΘconv hθ_s hmin_s hgrad
  have hquad := quadratic_growth_of_isFirstOrderOptimalOn (g := g_s) hsc hgrad hfo θ_o hθ_o
  rw [norm_sub_rev θ_o θ_s] at hquad
  have hopt_le : decoupledRisk l lam sqDistCost Ξ P_hat θ_o θ_o ≤
      decoupledRisk l lam sqDistCost Ξ P_hat θ_s θ_s :=
    isMinOn_iff.mp hmin_o θ_s hθ_s
  have hshift : decoupledRisk l lam sqDistCost Ξ P_hat θ_s θ_o -
      decoupledRisk l lam sqDistCost Ξ P_hat θ_o θ_o ≤ ε * L_ξ_f * ‖θ_s - θ_o‖ :=
    (le_abs_self _).trans (abs_decoupledRisk_sub_fst_le hΞ hP hsens hl hconc hlam
      hL_ζ hl_lip hθ_s hθ_o hθ_o)
  have hsq : γ * ‖θ_s - θ_o‖ ^ 2 ≤ 2 * ε * L_ξ_f * ‖θ_s - θ_o‖ := by linarith
  by_cases hzero : ‖θ_s - θ_o‖ = 0
  · rw [hzero]
    have hε0 : 0 ≤ ε := hsens.nonneg
    positivity
  · have hpos : 0 < ‖θ_s - θ_o‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have hlin : γ * ‖θ_s - θ_o‖ ≤ 2 * ε * L_ξ_f :=
      le_of_mul_le_mul_right (by linarith [sq ‖θ_s - θ_o‖]) hpos
    exact (le_div_iff₀' hγ).mpr hlin

/-- **Excess performative risk bound at a robust performative stable point**: under the regularity,
`IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ` (`0 < μ`), and strong convexity hypotheses of
`norm_sub_le_of_isRobustPerformativeStable_of_optimum`, any robust performative stable point `θ_s`
and robust performative optimum `θ_o` satisfy
`decoupledRisk ... θ_s θ_s - decoupledRisk ... θ_o θ_o ≤
  2 * (ε * L_ξ^f) ^ 2 / (γ_l - H_lam * Metric.diam Ξ ^ 2)`, where
`L_ξ^f = surrogateLipXi lam_max L_ζ (Metric.diam Ξ) μ`. -/
theorem decoupledRisk_sub_le_of_isRobustPerformativeStable_of_optimum {Θ : Set E} {Ξ : Set F}
    {ε L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ L_ζ γ_l : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F}
    (hΘconv : Convex ℝ Θ)
    (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hsens : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hL_ζ : 0 ≤ L_ζ)
    (hl_lip : ∀ θ ∈ Θ, ∀ ζ ∈ Ξ, ∀ ζ' ∈ Ξ, |l θ ζ - l θ ζ'| ≤ L_ζ * ‖ζ - ζ'‖)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ))
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2)
    {θ_s θ_o : E}
    (hstab : IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s)
    (hopt : IsRobustPerformativeOptimum Θ Ξ l lam sqDistCost P_hat θ_o) :
    decoupledRisk l lam sqDistCost Ξ P_hat θ_s θ_s -
      decoupledRisk l lam sqDistCost Ξ P_hat θ_o θ_o ≤
      2 * (ε * surrogateLipXi lam_max L_ζ (Metric.diam Ξ) μ) ^ 2 /
        (γ_l - H_lam * Metric.diam Ξ ^ 2) := by
  set γ : ℝ := γ_l - H_lam * Metric.diam Ξ ^ 2
  set L_ξ_f : ℝ := surrogateLipXi lam_max L_ζ (Metric.diam Ξ) μ
  obtain ⟨hθ_s, hmin_s⟩ := isRobustPerformativeStable_iff.mp hstab
  obtain ⟨hθ_o, _⟩ := isRobustPerformativeOptimum_iff.mp hopt
  have hstab_le : decoupledRisk l lam sqDistCost Ξ P_hat θ_s θ_s ≤
      decoupledRisk l lam sqDistCost Ξ P_hat θ_s θ_o :=
    isMinOn_iff.mp hmin_s θ_o hθ_o
  have hshift : decoupledRisk l lam sqDistCost Ξ P_hat θ_s θ_o -
      decoupledRisk l lam sqDistCost Ξ P_hat θ_o θ_o ≤ ε * L_ξ_f * ‖θ_s - θ_o‖ :=
    (le_abs_self _).trans (abs_decoupledRisk_sub_fst_le hΞ hP hsens hl hconc hlam
      hL_ζ hl_lip hθ_s hθ_o hθ_o)
  have hgap := norm_sub_le_of_isRobustPerformativeStable_of_optimum hΘconv hΞ hP hsens hl
    hconc hlam hL_ζ hl_lip hl_sc hγ hstab hopt
  have hcoeff_nn : 0 ≤ ε * L_ξ_f :=
    mul_nonneg hsens.nonneg (surrogateLipXi_nonneg hlam hconc.pos hL_ζ Metric.diam_nonneg)
  have hmul : ε * L_ξ_f * ‖θ_s - θ_o‖ ≤ ε * L_ξ_f * (2 * ε * L_ξ_f / γ) :=
    mul_le_mul_of_nonneg_left hgap hcoeff_nn
  have hid : ε * L_ξ_f * (2 * ε * L_ξ_f / γ) = 2 * (ε * L_ξ_f) ^ 2 / γ := by ring
  linarith

/-- **Joint parameter and excess-risk suboptimality guarantee**: under convex `Θ`, compact `Ξ`,
`ε`-sensitivity of `P_hat` into `supportedProbMeasures Ξ`, `IsLossSmoothOn`,
`IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ` (`0 < μ`), `L_ζ`-Lipschitzness of `l(θ, ·)` on `Ξ`,
`IsPenaltyRegularOn`, `γ_l`-strong convexity of `θ ↦ l θ ζ` on `Θ`, and
`0 < γ_l - H_lam * Metric.diam Ξ ^ 2`, any robust performative stable point `θ_s` and robust
performative optimum `θ_o` simultaneously satisfy the parameter distance bound
`2 * ε * L_ξ^f / γ` and the excess performative risk bound `2 * (ε * L_ξ^f) ^ 2 / γ`, where
`L_ξ^f = surrogateLipXi lam_max L_ζ (Metric.diam Ξ) μ`. -/
theorem suboptimality_of_isRobustPerformativeStable_of_optimum {Θ : Set E} {Ξ : Set F}
    {ε L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam μ L_ζ γ_l : ℝ}
    {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F}
    (hΘconv : Convex ℝ Θ)
    (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hsens : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hL_ζ : 0 ≤ L_ζ)
    (hl_lip : ∀ θ ∈ Θ, ∀ ζ ∈ Ξ, ∀ ζ' ∈ Ξ, |l θ ζ - l θ ζ'| ≤ L_ζ * ‖ζ - ζ'‖)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ))
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2)
    {θ_s θ_o : E}
    (hstab : IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s)
    (hopt : IsRobustPerformativeOptimum Θ Ξ l lam sqDistCost P_hat θ_o) :
    ‖θ_s - θ_o‖ ≤
        2 * ε * surrogateLipXi lam_max L_ζ (Metric.diam Ξ) μ /
          (γ_l - H_lam * Metric.diam Ξ ^ 2) ∧
      decoupledRisk l lam sqDistCost Ξ P_hat θ_s θ_s -
        decoupledRisk l lam sqDistCost Ξ P_hat θ_o θ_o ≤
        2 * (ε * surrogateLipXi lam_max L_ζ (Metric.diam Ξ) μ) ^ 2 /
          (γ_l - H_lam * Metric.diam Ξ ^ 2) :=
  ⟨norm_sub_le_of_isRobustPerformativeStable_of_optimum hΘconv hΞ hP hsens hl hconc hlam
      hL_ζ hl_lip hl_sc hγ hstab hopt,
    decoupledRisk_sub_le_of_isRobustPerformativeStable_of_optimum hΘconv hΞ hP hsens hl
      hconc hlam hL_ζ hl_lip hl_sc hγ hstab hopt⟩

end SuboptimalityBounds

/-! ### Multi-dimensional non-degenerate dynamic credit-scoring witness -/

section CreditScoringWitness

private noncomputable def creditUnitVec : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

private noncomputable def creditBaseVec : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (1 / 2)

private noncomputable def creditLoss (θ ζ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  5 * ‖θ‖ ^ 2 + ⟪θ, ζ⟫_ℝ

private noncomputable def creditPenalty (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  30 + (1 / 10 : ℝ) * ‖θ‖ ^ 2

private noncomputable def creditDist
    (θ : EuclideanSpace ℝ (Fin 2)) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.dirac (creditBaseVec - (1 / 200 : ℝ) • θ)

private lemma norm_creditUnitVec : ‖creditUnitVec‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0

private lemma creditBaseVec_eq_smul : creditBaseVec = (1 / 2 : ℝ) • creditUnitVec := by
  ext i
  fin_cases i <;> simp [creditBaseVec, creditUnitVec]

private lemma norm_creditBaseVec : ‖creditBaseVec‖ = 1 / 2 := by
  rw [creditBaseVec_eq_smul, norm_smul, norm_creditUnitVec]
  norm_num

private lemma diam_closedBall_unit_fin2 :
    Metric.diam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = 2 := by
  refine le_antisymm ?_ ?_
  · simpa using Metric.diam_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (zero_le_one' ℝ)
  · have he_mem : creditUnitVec ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_creditUnitVec]
    have hne_mem : -creditUnitVec ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_creditUnitVec]
    have hdist : dist creditUnitVec (-creditUnitVec) = 2 := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ creditUnitVec, norm_smul, norm_creditUnitVec]
      norm_num
    exact hdist ▸ Metric.dist_le_diam_of_mem Metric.isBounded_closedBall he_mem hne_mem

private lemma creditDist_mem_supportedProbMeasures :
    ∀ θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      creditDist θ ∈ supportedProbMeasures (Metric.closedBall 0 1) := by
  intro θ hθ
  have hθ_norm : ‖θ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hθ
  refine dirac_mem_supportedProbMeasures Metric.isClosed_closedBall.measurableSet ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have htri : ‖creditBaseVec - (1 / 200 : ℝ) • θ‖ ≤
      ‖creditBaseVec‖ + ‖(1 / 200 : ℝ) • θ‖ := norm_sub_le _ _
  rw [norm_creditBaseVec, norm_smul] at htri
  have hsmul : ‖(1 / 200 : ℝ)‖ * ‖θ‖ ≤ (1 / 200 : ℝ) * 1 := by
    rw [Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left hθ_norm (by norm_num)
  linarith

private lemma creditDist_nonconst :
    ∃ θ₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ θ₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        creditDist θ₁ ≠ creditDist θ₂ := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 1 :=
    Metric.mem_closedBall_self zero_le_one
  have he_mem : creditUnitVec ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_creditUnitVec]
  refine ⟨0, h0_mem, creditUnitVec, he_mem, fun heq ↦ ?_⟩
  have hm := congrArg meanVec heq
  simp only [creditDist, meanVec_dirac, smul_zero, sub_zero] at hm
  have hsmul0 : (1 / 200 : ℝ) • creditUnitVec = 0 := by
    have hsub := congrArg (fun v ↦ creditBaseVec - v) hm
    simpa only [sub_self, sub_sub_cancel] using hsub.symm
  have hnorm := congrArg norm hsmul0
  rw [norm_smul, norm_creditUnitVec, norm_zero] at hnorm
  norm_num at hnorm

private lemma isEpsilonSensitive_creditDist :
    IsEpsilonSensitive
      (fun θ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ creditDist θ) (1 / 200) := by
  change IsEpsilonSensitive
    (fun θ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      Measure.dirac (creditBaseVec - (1 / 200 : ℝ) • θ.1)) (1 / 200)
  rw [isEpsilonSensitive_dirac_iff]
  refine ⟨by norm_num, fun x y ↦ ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  have hdiff : (creditBaseVec - (1 / 200 : ℝ) • x.1) - (creditBaseVec - (1 / 200 : ℝ) • y.1) =
      -(1 / 200 : ℝ) • (x.1 - y.1) := by
    rw [neg_smul, smul_sub]
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  norm_num

private lemma hasGradientAt_norm_sq_space {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (θ : E) :
    HasGradientAt (fun x : E ↦ ‖x‖ ^ 2) ((2 : ℝ) • θ) θ := by
  have h := hasGradientAt_sqDistCost_snd (0 : E) θ
  have hfun : (fun z : E ↦ sqDistCost 0 z) = fun x : E ↦ ‖x‖ ^ 2 :=
    funext fun x ↦ by rw [sqDistCost_apply, zero_sub, norm_neg]
  simpa only [hfun, sub_zero] using h

private lemma gradient_creditPenalty (θ : EuclideanSpace ℝ (Fin 2)) :
    gradient creditPenalty θ = (1 / 5 : ℝ) • θ := by
  rw [show creditPenalty = fun x : EuclideanSpace ℝ (Fin 2) ↦ 30 + (1 / 10 : ℝ) * ‖x‖ ^ 2 from rfl]
  have hfd_sq := Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_norm_sq_space θ)
  have hfd := (hasFDerivAt_const (30 : ℝ) θ).add (hfd_sq.const_mul (1 / 10 : ℝ))
  have hlin : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      (1 / 10 : ℝ) • innerSL ℝ ((2 : ℝ) • θ) = innerSL ℝ ((1 / 5 : ℝ) • θ) := by
    ext v
    simp only [zero_add, smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  rw [hlin] at hfd
  exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr hfd).gradient

private lemma creditPenalty_nonconst :
    ∃ θ₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ θ₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        creditPenalty θ₁ ≠ creditPenalty θ₂ := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 1 :=
    Metric.mem_closedBall_self zero_le_one
  have he_mem : creditUnitVec ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_creditUnitVec]
  refine ⟨0, h0_mem, creditUnitVec, he_mem, ?_⟩
  simp only [creditPenalty, norm_zero, norm_creditUnitVec]
  norm_num

private lemma isPenaltyRegularOn_creditPenalty :
    IsPenaltyRegularOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      30 (301 / 10) (1 / 5) (1 / 5) creditPenalty := by
  rw [isPenaltyRegularOn_iff]
  have hcd : ContDiff ℝ 1 creditPenalty := by
    have hfun : creditPenalty =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ 30 + (1 / 10 : ℝ) * ⟪x, x⟫_ℝ :=
      funext fun x ↦ by rw [creditPenalty, real_inner_self_eq_norm_sq]
    rw [hfun]
    exact contDiff_const.add
      (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id))
  refine ⟨hcd, by norm_num, by norm_num, by norm_num, by norm_num,
    fun θ hθ ↦ ?_, fun θ hθ ↦ ?_, fun θ _ θ' _ ↦ ?_⟩
  · have hθ_norm : ‖θ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hθ
    have hsq_le : ‖θ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg θ]
    have hsq_nn : 0 ≤ ‖θ‖ ^ 2 := sq_nonneg _
    simp only [creditPenalty]
    exact ⟨by linarith, by linarith⟩
  · have hθ_norm : ‖θ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hθ
    rw [gradient_creditPenalty, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  · rw [gradient_creditPenalty, gradient_creditPenalty, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num)]

private lemma gradient_creditLoss_fst (θ ζ : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun x ↦ creditLoss x ζ) θ = (10 : ℝ) • θ + ζ := by
  have hfd_sq := (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_norm_sq_space θ)).const_mul (5 : ℝ)
  have hfd_in : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, ζ⟫_ℝ) (innerSL ℝ ζ) θ := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, ζ⟫_ℝ) = innerSL ℝ ζ :=
      funext fun x ↦ real_inner_comm ζ x
    rw [heq]
    exact (innerSL ℝ ζ).hasFDerivAt
  have hfd := hfd_sq.add hfd_in
  have hfun : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ (5 : ℝ) * ‖y‖ ^ 2) + fun x ↦ ⟪x, ζ⟫_ℝ) =
      fun x ↦ creditLoss x ζ := rfl
  have hlin : (5 : ℝ) • innerSL ℝ ((2 : ℝ) • θ) + innerSL ℝ ζ =
      innerSL ℝ ((10 : ℝ) • θ + ζ) := by
    ext v
    simp only [add_apply, smul_apply, innerSL_apply_apply, inner_add_left, real_inner_smul_left,
      smul_eq_mul]
    ring
  rw [hfun, hlin] at hfd
  exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr hfd).gradient

private lemma gradient_creditLoss_snd (θ ζ : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun z ↦ creditLoss θ z) ζ = θ := by
  have hfd := (hasFDerivAt_const (5 * ‖θ‖ ^ 2) ζ).add ((innerSL ℝ θ).hasFDerivAt (x := ζ))
  have hfun : ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ 5 * ‖θ‖ ^ 2) + ⇑(innerSL ℝ θ)) =
      fun z ↦ creditLoss θ z := rfl
  rw [hfun, zero_add] at hfd
  exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr hfd).gradient

private lemma isLossSmoothOn_creditLoss :
    IsLossSmoothOn
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      10 1 1 creditLoss := by
  rw [isLossSmoothOn_iff]
  have hcd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      creditLoss p.1 p.2) := by
    have hfun : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        creditLoss p.1 p.2) = fun p ↦ 5 * ⟪p.1, p.1⟫_ℝ + ⟪p.1, p.2⟫_ℝ :=
      funext fun p ↦ by rw [creditLoss, real_inner_self_eq_norm_sq]
    rw [hfun]
    exact (contDiff_const.mul (contDiff_fst.inner ℝ contDiff_fst)).add
      (contDiff_fst.inner ℝ contDiff_snd)
  refine ⟨hcd, by norm_num, zero_le_one, zero_le_one,
    fun θ _ θ' _ ζ _ ↦ ?_, fun θ _ ζ _ ζ' _ ↦ ?_, fun θ _ θ' _ ζ _ ↦ ?_⟩
  · rw [gradient_creditLoss_fst, gradient_creditLoss_fst, add_sub_add_right_eq_sub, ← smul_sub,
      norm_smul, Real.norm_of_nonneg (by norm_num)]
  · rw [gradient_creditLoss_fst, gradient_creditLoss_fst, add_sub_add_left_eq_sub, one_mul]
  · rw [gradient_creditLoss_snd, gradient_creditLoss_snd, one_mul]

private lemma isLossConcaveOn_creditLoss :
    IsLossConcaveOn
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      creditLoss := by
  rw [isLossConcaveOn_iff]
  refine fun θ _ ↦ ⟨convex_closedBall 0 1, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [creditLoss, smul_eq_mul, inner_add_right, real_inner_smul_right]
  have hb : b = 1 - a := by linarith
  rw [hb]
  ring_nf
  exact le_rfl

private lemma isSurrogateConcaveOn_creditLoss :
    IsSurrogateConcaveOn
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      creditLoss creditPenalty sqDistCost 60 := by
  simpa only [show (2 : ℝ) * 30 = 60 by norm_num] using
    isSurrogateConcaveOn_of_isLossConcaveOn (convex_closedBall 0 1)
      isLossConcaveOn_creditLoss isPenaltyRegularOn_creditPenalty (by norm_num)

private lemma abs_creditLoss_sub_snd_le :
    ∀ θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ ζ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∀ ζ' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          |creditLoss θ ζ - creditLoss θ ζ'| ≤ 1 * ‖ζ - ζ'‖ := by
  intro θ hθ ζ _ ζ' _
  have hθ_norm : ‖θ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hθ
  have hdiff : creditLoss θ ζ - creditLoss θ ζ' = ⟪θ, ζ - ζ'⟫_ℝ := by
    simp only [creditLoss, inner_sub_right]
    ring
  rw [hdiff, one_mul]
  exact (abs_real_inner_le_norm θ (ζ - ζ')).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ_norm (norm_nonneg _))

private lemma strongConvexOn_creditLoss :
    ∀ ζ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      StrongConvexOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 10
        (fun θ ↦ creditLoss θ ζ) := by
  intro ζ _
  refine ⟨convex_closedBall 0 1, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [creditLoss, smul_eq_mul, inner_add_left, real_inner_smul_left]
  rw [← real_inner_self_eq_norm_sq (a • x + b • y), ← real_inner_self_eq_norm_sq x,
    ← real_inner_self_eq_norm_sq y, ← real_inner_self_eq_norm_sq (x - y)]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm y x]
  have hb : b = 1 - a := by linarith
  rw [hb]
  ring_nf
  exact le_rfl

private lemma credit_rates_valid :
    let Ξ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    let D_ξ := Metric.diam Ξ
    let γ := (10 : ℝ) - (1 / 5) * D_ξ ^ 2
    let L_θξ_f := surrogateLipThetaXi (301 / 10) 1 (1 / 5) D_ξ 60
    let L_θζ_φ := phiLipThetaZeta 1 (1 / 5) D_ξ
    let L_ζθ_φ := phiLipZetaTheta 1 (1 / 5) D_ξ
    let L_θθ_f := surrogateLipThetaTheta 10 (1 / 5) 1 1 (1 / 5) D_ξ 60
    let β := rgdSmoothness L_θθ_f (1 / 200) L_θξ_f
    0 < γ ∧
      rrmRate L_θξ_f (1 / 200) L_θζ_φ L_ζθ_φ 60 γ < 1 ∧
      0 < rgdRate (1 / 20) β (1 / 200) L_θξ_f γ ∧
      rgdRate (1 / 20) β (1 / 200) L_θξ_f γ < 1 := by
  dsimp only
  have hd : Metric.diam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = 2 :=
    diam_closedBall_unit_fin2
  set D_ξ := Metric.diam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  set γ := (10 : ℝ) - (1 / 5) * D_ξ ^ 2
  set L_θξ_f := surrogateLipThetaXi (301 / 10) 1 (1 / 5) D_ξ 60
  set L_θζ_φ := phiLipThetaZeta 1 (1 / 5) D_ξ
  set L_ζθ_φ := phiLipZetaTheta 1 (1 / 5) D_ξ
  set L_θθ_f := surrogateLipThetaTheta 10 (1 / 5) 1 1 (1 / 5) D_ξ 60
  set β := rgdSmoothness L_θθ_f (1 / 200) L_θξ_f
  have hγ_val : γ = 46 / 5 := by simp only [γ, hd]; norm_num
  have hL_θξ_val : L_θξ_f = 1303 / 500 := by
    simp only [L_θξ_f, surrogateLipThetaXi_apply, hd]
    norm_num
  have hL_θζ_val : L_θζ_φ = 9 / 5 := by
    simp only [L_θζ_φ, phiLipThetaZeta_apply, hd]
    norm_num
  have hL_ζθ_val : L_ζθ_φ = 9 / 5 := by
    simp only [L_ζθ_φ, phiLipZetaTheta_apply, hd]
    norm_num
  have hL_θθ_val : L_θθ_f = 5427 / 500 := by
    simp only [L_θθ_f, surrogateLipThetaTheta_apply, hd]
    norm_num
  have hβ_val : β = 1086703 / 100000 := by
    simp only [β, rgdSmoothness_apply, hL_θθ_val, hL_θξ_val]
    norm_num
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · rw [rrmRate_apply, hγ_val, hL_θξ_val, hL_θζ_val, hL_ζθ_val]
    norm_num
  · refine rgdRate_pos_of_lt (by norm_num) ?_
    rw [hγ_val, hL_θξ_val, hβ_val]
    norm_num
  · rw [rgdRate_lt_one_iff (by norm_num) (by linarith) (by linarith)]
    refine ⟨by norm_num, ?_⟩
    rw [hγ_val, hL_θξ_val, hβ_val]
    norm_num

private lemma not_isRobustPerformativeStable_zero_credit :
    ¬ IsRobustPerformativeStable
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        creditLoss creditPenalty sqDistCost creditDist 0 := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hBconv : Convex ℝ B := convex_closedBall 0 1
  have hBcomp : IsCompact B := isCompact_closedBall 0 1
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B := Metric.mem_closedBall_self zero_le_one
  have hb_mem : creditBaseVec ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_creditBaseVec]
    norm_num
  have hnb_mem : -creditBaseVec ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_creditBaseVec]
    norm_num
  have hBne : B.Nonempty := ⟨0, h0_mem⟩
  have hl := isLossSmoothOn_creditLoss
  have hconc := isSurrogateConcaveOn_creditLoss
  have hlam := isPenaltyRegularOn_creditPenalty
  have hP0 : creditDist 0 ∈ supportedProbMeasures B :=
    creditDist_mem_supportedProbMeasures 0 h0_mem
  have hadv0 : advPerturbation creditLoss creditPenalty sqDistCost B 0 creditBaseVec =
      creditBaseVec := by
    symm
    refine (eq_advPerturbation_of_unique
      (existsUnique_isMaxOn_robustSurrogate hBne hBcomp hl hconc
        h0_mem hb_mem)).mpr ⟨hb_mem, isMaxOn_iff.mpr fun ζ _ ↦ ?_⟩
    simp only [robustSurrogate_apply, creditLoss, creditPenalty, norm_zero, inner_zero_left,
      sqDistCost_self]
    have hnn : 0 ≤ sqDistCost creditBaseVec ζ := sqDistCost_nonneg _ _
    linarith
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    ∫ ξ, gradient (fun w ↦ worstCaseSurrogate creditLoss creditPenalty sqDistCost B w ξ) x
      ∂(creditDist 0)
  have hgrad0 : g 0 = creditBaseVec := by
    dsimp only [g]
    have hdirac : creditDist 0 = Measure.dirac creditBaseVec := by
      simp [creditDist]
    rw [hdirac, integral_dirac,
      gradient_worstCaseSurrogate_theta hBne hBcomp hl hconc hlam h0_mem hb_mem,
      hadv0, gradient_robustSurrogate_theta hl hlam 0 creditBaseVec creditBaseVec,
      gradient_creditLoss_fst, sqDistCost_self, zero_smul, sub_zero, smul_zero, zero_add]
  intro hstab
  obtain ⟨_, hmin⟩ := isRobustPerformativeStable_iff.mp hstab
  have hfd := Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_decoupledRisk_snd hBcomp hl hconc hlam hP0 h0_mem)
  have hfo := isFirstOrderOptimalOn_of_isMinOn (g := g) hBconv h0_mem hmin hfd
  have hvi := (isFirstOrderOptimalOn_iff.mp hfo).2 (-creditBaseVec) hnb_mem
  rw [hgrad0, sub_zero, inner_neg_right, real_inner_self_eq_norm_sq, norm_creditBaseVec] at hvi
  norm_num at hvi

/-- **Multi-dimensional non-degenerate dynamic credit-scoring joint satisfiability witness**: on
`EuclideanSpace ℝ (Fin 2)` with unit Euclidean ball constraint sets `Θ = Ξ = closedBall 0 1`,
strategic feature-shift distribution `P_hat θ = Measure.dirac (b - ε • θ)` (`ε = 1 / 200`),
regularized linear-score loss `l θ ζ = 5 * ‖θ‖ ^ 2 + ⟪θ, ζ⟫_ℝ`, quadratic ambiguity penalty
`lam θ = 30 + (1 / 10) * ‖θ‖ ^ 2`, and strong surrogate concavity modulus `μ = 60`
(`IsSurrogateConcaveOn`), every standing assumption, strict parameter positivity condition,
contraction condition (`rrmRate < 1` and `0 < rgdRate < 1`), non-zero performative stability
condition (`θ_s ≠ 0`), performative optimality condition, and equilibrium-to-optimum suboptimality
bound holds simultaneously. -/
theorem exists_quadratic_penalty_performative_witness :
    ∃ (Θ Ξ : Set (EuclideanSpace ℝ (Fin 2)))
      (P_hat : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
      (l : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (lam : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ε L_θθ L_θζ L_ζθ L_ζ lam_min lam_max L_lam H_lam μ γ_l η : ℝ)
      (θ_s θ_o : EuclideanSpace ℝ (Fin 2)),
      (Θ.Nonempty ∧ IsCompact Θ ∧ Convex ℝ Θ ∧ Ξ.Nonempty ∧ IsCompact Ξ ∧ Convex ℝ Ξ) ∧
      (∃ θ₁ ∈ Θ, ∃ θ₂ ∈ Θ, P_hat θ₁ ≠ P_hat θ₂) ∧
      (∃ θ₁ ∈ Θ, ∃ θ₂ ∈ Θ, lam θ₁ ≠ lam θ₂) ∧
      (0 < ε ∧ 0 < L_lam ∧ 0 < H_lam ∧ 0 < lam_min ∧ 0 < μ ∧ 0 < L_ζ) ∧
      (∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ) ∧
      IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε ∧
      IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l ∧
      IsLossConcaveOn Θ Ξ l ∧
      IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ ∧
      IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam ∧
      (∀ θ ∈ Θ, ∀ ζ ∈ Ξ, ∀ ζ' ∈ Ξ, |l θ ζ - l θ ζ'| ≤ L_ζ * ‖ζ - ζ'‖) ∧
      (∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ)) ∧
      0 < γ_l - H_lam * Metric.diam Ξ ^ 2 ∧
      rrmRate (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ) ε
        (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ))
        (phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ)) μ
        (γ_l - H_lam * Metric.diam Ξ ^ 2) < 1 ∧
      0 < η ∧
      0 < rgdRate η
        (rgdSmoothness
          (surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam (Metric.diam Ξ) μ)
          ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ))
        ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ)
        (γ_l - H_lam * Metric.diam Ξ ^ 2) ∧
      rgdRate η
        (rgdSmoothness
          (surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam (Metric.diam Ξ) μ)
          ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ))
        ε (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ)
        (γ_l - H_lam * Metric.diam Ξ ^ 2) < 1 ∧
      IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s ∧
      θ_s ≠ 0 ∧
      IsRobustPerformativeOptimum Θ Ξ l lam sqDistCost P_hat θ_o ∧
      ‖θ_s - θ_o‖ ≤
        2 * ε * surrogateLipXi lam_max L_ζ (Metric.diam Ξ) μ /
          (γ_l - H_lam * Metric.diam Ξ ^ 2) ∧
      decoupledRisk l lam sqDistCost Ξ P_hat θ_s θ_s -
        decoupledRisk l lam sqDistCost Ξ P_hat θ_o θ_o ≤
        2 * (ε * surrogateLipXi lam_max L_ζ (Metric.diam Ξ) μ) ^ 2 /
          (γ_l - H_lam * Metric.diam Ξ ^ 2) := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hBne : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hBcomp : IsCompact B := isCompact_closedBall 0 1
  have hBconv : Convex ℝ B := convex_closedBall 0 1
  have hP := creditDist_mem_supportedProbMeasures
  have hsens := isEpsilonSensitive_creditDist
  have hl := isLossSmoothOn_creditLoss
  have hloss_conc := isLossConcaveOn_creditLoss
  have hconc := isSurrogateConcaveOn_creditLoss
  have hlam := isPenaltyRegularOn_creditPenalty
  have hl_lip := abs_creditLoss_sub_snd_le
  have hl_sc := strongConvexOn_creditLoss
  obtain ⟨hγ_pos, hκ_rm, hκ_gd_pos, hκ_gd_lt⟩ := credit_rates_valid
  obtain ⟨θ_s, hstab, _⟩ := existsUnique_isRobustPerformativeStable hBne hBcomp.isClosed hBconv
    hBcomp hP hsens hl hconc hlam hl_sc hγ_pos hκ_rm
  have hθ_s_ne : θ_s ≠ 0 := by
    rintro rfl
    exact not_isRobustPerformativeStable_zero_credit hstab
  obtain ⟨θ_o, hopt⟩ := exists_isRobustPerformativeOptimum hBne hBcomp hBcomp hP hsens hl
    hconc hlam zero_le_one hl_lip
  obtain ⟨hgap, hrisk⟩ := suboptimality_of_isRobustPerformativeStable_of_optimum hBconv hBcomp
    hP hsens hl hconc hlam zero_le_one hl_lip hl_sc hγ_pos hstab hopt
  exact ⟨B, B, creditDist, creditLoss, creditPenalty,
    1 / 200, 10, 1, 1, 1, 30, 301 / 10, 1 / 5, 1 / 5, 60, 10, 1 / 20, θ_s, θ_o,
    ⟨hBne, hBcomp, hBconv, hBne, hBcomp, hBconv⟩,
    creditDist_nonconst, creditPenalty_nonconst,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    hP, hsens, hl, hloss_conc, hconc, hlam, hl_lip, hl_sc, hγ_pos, hκ_rm,
    by norm_num, hκ_gd_pos, hκ_gd_lt, hstab, hθ_s_ne, hopt, hgap, hrisk⟩

end CreditScoringWitness

end Papers.arxiv_2602_06730
