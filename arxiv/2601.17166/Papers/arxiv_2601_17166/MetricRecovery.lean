module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amandip Sangha, "Recovering Riemannian
   Geometry from Diffusion", arXiv:2601.17166, https://arxiv.org/abs/2601.17166. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2601_17166.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Recovering the Riemannian Metric Tensor from Diffusion

This module formalizes Section 4.1 (*Recovering the metric tensor*) of Amandip Sangha,
*Recovering Riemannian Geometry from Diffusion* (`arXiv:2601.17166`), constructing the unique
smooth Riemannian metric `g` whose inverse metric on cotangent spaces reproduces the carré du champ
`Γ`, together with the intrinsic-versus-Riemannian distance comparison `d_Γ ≤ d_g` and point
separation of `d_Γ`.

## Main declarations

* `Papers.arxiv_2601_17166.cometricAt`: the cotangent co-metric bilinear form
  `⟨α, β⟩_{g_x⁻¹} = Γ(f, h)(x)` (`\eqref{eq:cometric-def}`).
* `Papers.arxiv_2601_17166.HasPosDefCometric`: positive definiteness of `cometricAt` at every
  point of `M`.
* `Papers.arxiv_2601_17166.chartCoordCovector` and
  `Papers.arxiv_2601_17166.localCometricMatrix`: coordinate differential covectors `dx^i` and
  the local coordinate co-metric matrix `G^{ij}(x) = ⟨dx^i, dx^j⟩_{g_x⁻¹}` (`\eqref{eq:Gij}`),
  together with the coordinate representation `\eqref{eq:Gamma-coords}`, smoothness, overlap
  transformation law `\eqref{eq:cometric-transform}`, and positive definiteness.
* `Papers.arxiv_2601_17166.recoveredMetric`: the smooth Riemannian metric `g` on `M`
  reconstructed from `cometricAt` (Theorem 4.1).
* `Papers.arxiv_2601_17166.gamma_eq_inner_mgradient_recoveredMetric`,
  `Papers.arxiv_2601_17166.chartGramMatrix_recoveredMetric`, and
  `Papers.arxiv_2601_17166.recoveredMetric_unique`: the co-metric identity
  `\eqref{eq:Gamma-metric}`, chart Gram inversion `(g_{ij}) = (G^{ij})⁻¹`, and uniqueness of `g`.
* `Papers.arxiv_2601_17166.intrinsicDiffusionEdist_le_riemannianEDist` and
  `Papers.arxiv_2601_17166.eq_of_intrinsicDiffusionEdist_eq_zero`: comparison
  `d_Γ(x, y) ≤ d_g(x, y)` and point separation of the intrinsic diffusion distance.

## Source correspondence

* `main.tex` (`arXiv:2601.17166v1`):
  * Lines 618–629, `\eqref{eq:cometric-def}`: `cometricAt`, `cometricAt_apply_mvfderiv`,
    `cometricAt_comm`.
  * Lines 631–674, 695–727, `\eqref{eq:Gij}`, `\eqref{eq:Gamma-coords}`,
    `\eqref{eq:cometric-transform}`: `chartCoordCovector`, `localCometricMatrix`,
    `gamma_eq_sum_localCometricMatrix`, `localCometricMatrix_overlap`,
    `contMDiffOn_localCometricMatrix_entry`, `posDef_localCometricMatrix`.
  * Theorem 4.1 (`\label{thm:recover-metric-from-Gamma}`, lines 675–765,
    `\eqref{eq:Gamma-metric}`): `HasPosDefCometric`, `recoveredMetric`,
    `gamma_eq_inner_mgradient_recoveredMetric`, `chartGramMatrix_recoveredMetric`,
    `recoveredMetric_unique`.
  * Intrinsic vs. Riemannian distance: `intrinsicDiffusionEdist_le_riemannianEDist`,
    `eq_of_intrinsicDiffusionEdist_eq_zero`.
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Topology

noncomputable section

namespace Papers.arxiv_2601_17166

/-! ### 1. Cotangent co-metric bilinear form (`\eqref{eq:cometric-def}`) -/

section Cometric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Chosen smooth compactly supported representative `f : M → ℝ` realizing `df(x) = α`. -/
def jetRep (x : M) (α : TangentSpace I x →L[ℝ] ℝ) : M → ℝ :=
  Classical.choose (exists_contMDiff_hasCompactSupport_mvfderiv_eq (I := I) x α)

private lemma jetRep_contMDiff (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ (jetRep (I := I) x α) :=
  (Classical.choose_spec
    (exists_contMDiff_hasCompactSupport_mvfderiv_eq (I := I) x α)).1

private lemma jetRep_mvfderiv (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    mvfderiv I (jetRep (I := I) x α) x = α :=
  (Classical.choose_spec
    (exists_contMDiff_hasCompactSupport_mvfderiv_eq (I := I) x α)).2.2.2

variable [MeasurableSpace M] {μ : Measure M} {P : DiffusionSemigroup I M μ}
  (C : FirstOrderDiffusionCalculus P)

/-- Pointwise evaluation of the cotangent co-metric `⟨α, β⟩_{g_x⁻¹} = Γ(f, h)(x)` for any
smooth functions `f, h` realizing `df(x) = α` and `dh(x) = β` (`\eqref{eq:cometric-def}`). -/
def cometricEval (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  C.gamma (jetRep (I := I) x α) (jetRep (I := I) x β) x

/-- Unfolding lemma for `cometricEval`. -/
theorem cometricEval_def (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    cometricEval C x α β = C.gamma (jetRep (I := I) x α) (jetRep (I := I) x β) x := by
  rfl

/-- `cometricEval C x` agrees with `C.gamma f h x` for any smooth functions `f, h` whose
differentials at `x` are `α` and `β`. -/
theorem cometricEval_eq_gamma_of_mvfderiv {x : M} {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    {α β : TangentSpace I x →L[ℝ] ℝ}
    (hdf : mvfderiv I f x = α) (hdh : mvfderiv I h x = β) :
    cometricEval C x α β = C.gamma f h x :=
  C.gamma_jet_mvfderiv (jetRep_contMDiff x α) hf (jetRep_contMDiff x β) hh
    ((jetRep_mvfderiv x α).trans hdf.symm) ((jetRep_mvfderiv x β).trans hdh.symm)

/-- `cometricEval C x` on differentials `mvfderiv I f x` and `mvfderiv I h x` equals
`C.gamma f h x`. -/
theorem cometricEval_mvfderiv {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M) :
    cometricEval C x (mvfderiv I f x) (mvfderiv I h x) = C.gamma f h x :=
  cometricEval_eq_gamma_of_mvfderiv C hf hh rfl rfl

/-- The cotangent co-metric bilinear form `⟨α, β⟩_{g_x⁻¹} := Γ(f, h)(x)` (`\eqref{eq:cometric-def}`)
on `T_x^* M = (TangentSpace I x →L[ℝ] ℝ)`. -/
def cometricAt (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (cometricEval C x)
    (fun α₁ α₂ β ↦ by
      have h1 := jetRep_contMDiff (I := I) (M := M) x α₁
      have h2 := jetRep_contMDiff (I := I) (M := M) x α₂
      have hb := jetRep_contMDiff (I := I) (M := M) x β
      have hsum : mvfderiv I (jetRep (I := I) x α₁ + jetRep (I := I) x α₂) x = α₁ + α₂ := by
        rw [mvfderiv_add (h1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp)),
          jetRep_mvfderiv, jetRep_mvfderiv]
      rw [cometricEval_eq_gamma_of_mvfderiv C (h1.add h2) hb hsum (jetRep_mvfderiv x β)]
      exact congrFun (C.gamma_add_left h1 h2 hb) x)
    (fun c α β ↦ by
      have ha := jetRep_contMDiff (I := I) (M := M) x α
      have hb := jetRep_contMDiff (I := I) (M := M) x β
      have hca : ContMDiff I 𝓘(ℝ) ∞ (c • jetRep (I := I) x α) :=
        (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c)).smul ha
      have hsmul : mvfderiv I (c • jetRep (I := I) x α) x = c • α := by
        rw [TauCeti.mvfderiv_const_smul_field, jetRep_mvfderiv]
      rw [cometricEval_eq_gamma_of_mvfderiv C hca hb hsmul (jetRep_mvfderiv x β)]
      exact congrFun (C.gamma_smul_left c ha hb) x)
    (fun α β₁ β₂ ↦ by
      have ha := jetRep_contMDiff (I := I) (M := M) x α
      have h1 := jetRep_contMDiff (I := I) (M := M) x β₁
      have h2 := jetRep_contMDiff (I := I) (M := M) x β₂
      have hsum : mvfderiv I (jetRep (I := I) x β₁ + jetRep (I := I) x β₂) x = β₁ + β₂ := by
        rw [mvfderiv_add (h1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp)),
          jetRep_mvfderiv, jetRep_mvfderiv]
      rw [cometricEval_eq_gamma_of_mvfderiv C ha (h1.add h2) (jetRep_mvfderiv x α) hsum]
      exact congrFun (C.gamma_add_right ha h1 h2) x)
    (fun c α β ↦ by
      have ha := jetRep_contMDiff (I := I) (M := M) x α
      have hb := jetRep_contMDiff (I := I) (M := M) x β
      have hcb : ContMDiff I 𝓘(ℝ) ∞ (c • jetRep (I := I) x β) :=
        (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c)).smul hb
      have hsmul : mvfderiv I (c • jetRep (I := I) x β) x = c • β := by
        rw [TauCeti.mvfderiv_const_smul_field, jetRep_mvfderiv]
      rw [cometricEval_eq_gamma_of_mvfderiv C ha hcb (jetRep_mvfderiv x α) hsmul]
      exact congrFun (C.gamma_smul_right c ha hb) x)

/-- Pointwise evaluation of `cometricAt` reduces to `cometricEval`. -/
@[simp]
theorem cometricAt_apply (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    cometricAt C x α β = cometricEval C x α β := by
  rfl

/-- Symmetry of the cotangent co-metric (`\eqref{eq:cometric-def}`):
`⟨α, β⟩_{g_x⁻¹} = ⟨β, α⟩_{g_x⁻¹}`. -/
theorem cometricAt_comm (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    cometricAt C x α β = cometricAt C x β α := by
  rw [cometricAt_apply, cometricAt_apply, cometricEval_def, cometricEval_def]
  exact congrFun (C.gamma_symm (jetRep_contMDiff x α) (jetRep_contMDiff x β)) x

/-- Symmetry of `cometricAt C x` as a bilinear form. -/
theorem cometricAt_isSymm (x : M) : (cometricAt C x).IsSymm where
  eq := cometricAt_comm C x

/-- Evaluation of `cometricAt C x` on any smooth functions realizing `df(x) = α` and
`dh(x) = β` equals `Γ(f, h)(x)`. -/
theorem cometricAt_apply_of_mvfderiv {x : M} {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    {α β : TangentSpace I x →L[ℝ] ℝ}
    (hdf : mvfderiv I f x = α) (hdh : mvfderiv I h x = β) :
    cometricAt C x α β = C.gamma f h x :=
  cometricEval_eq_gamma_of_mvfderiv C hf hh hdf hdh

/-- Fundamental evaluation identity for `cometricAt`: for all `f, h ∈ C^∞(M)`,
`⟨df(x), dh(x)⟩_{g_x⁻¹} = Γ(f, h)(x)` (`\eqref{eq:cometric-def}`). -/
theorem cometricAt_apply_mvfderiv {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M) :
    cometricAt C x (mvfderiv I f x) (mvfderiv I h x) = C.gamma f h x :=
  cometricEval_mvfderiv C hf hh x

/-- Non-degeneracy hypothesis of Theorem 4.1: the
cotangent co-metric bilinear form `cometricAt C x` is strictly positive definite on `T_x^* M` at
every point `x ∈ M`. -/
def HasPosDefCometric : Prop :=
  ∀ (x : M) (α : TangentSpace I x →L[ℝ] ℝ), α ≠ 0 → 0 < cometricAt C x α α

/-- Unfolding lemma for `HasPosDefCometric`. -/
theorem hasPosDefCometric_def :
    HasPosDefCometric C ↔
      ∀ (x : M) (α : TangentSpace I x →L[ℝ] ℝ), α ≠ 0 → 0 < cometricAt C x α α := by
  rfl

/-- Under `HasPosDefCometric C`, `cometricAt C x` is nonnegative on the diagonal. -/
theorem cometricAt_self_nonneg (hpos : HasPosDefCometric C) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    0 ≤ cometricAt C x α α := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · exact (hpos x α hα).le

/-- Under `HasPosDefCometric C`, `cometricAt C x` is nondegenerate as a bilinear form on
`T_x^* M`. -/
theorem cometricAt_nondegenerate (hpos : HasPosDefCometric C) (x : M) :
    (cometricAt C x).Nondegenerate := by
  let _ : FiniteDimensional ℝ (TangentSpace I x →L[ℝ] ℝ) :=
    ContinuousLinearMap.finiteDimensional
  refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun α hα ↦ ?_
  by_contra hne
  exact (hpos x α hne).ne' (hα α)

end Cometric

/-! ### 2. Local coordinate co-metric matrix (`\eqref{eq:Gij}`–`\eqref{eq:cometric-transform}`) -/

section LocalCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The `i`-th coordinate differential `dx^i_y : T_y M →L[ℝ] ℝ` associated with the preferred
extended chart `extChartAt I α` and `Module.finBasis ℝ E`. -/
def chartCoordCovector (α : M) (i : Fin (Module.finrank ℝ E)) (y : M) :
    TangentSpace I y →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i) |>.comp
    (mvfderiv I (extChartAt I α) y)

omit [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
/-- Unfolding lemma for `chartCoordCovector`. -/
theorem chartCoordCovector_def (α : M) (i : Fin (Module.finrank ℝ E)) (y : M) :
    chartCoordCovector (I := I) α i y =
      (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)).comp
        (mvfderiv I (extChartAt I α) y) := by
  rfl

omit [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
/-- Application of `chartCoordCovector` to a tangent vector. -/
@[simp]
theorem chartCoordCovector_apply (α : M) (i : Fin (Module.finrank ℝ E)) (y : M)
    (v : TangentSpace I y) :
    chartCoordCovector (I := I) α i y v =
      (Module.finBasis ℝ E).repr (mvfderiv I (extChartAt I α) y v) i := by
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private lemma mvfderiv_extChartAt_apply (α : M) {y : M} (hy : y ∈ (chartAt H α).source)
    (v : TangentSpace I y) :
    mvfderiv I (extChartAt I α) y v =
      (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ y v := by
  rw [mvfderiv_apply_eq_mfderiv_apply]
  exact congrArg (fun L : TangentSpace I y →L[ℝ] E ↦ L v)
    (TangentBundle.continuousLinearMapAt_trivializationAt hy).symm

omit [I.Boundaryless] [T2Space M] in
/-- On `(chartAt H α).source`, `chartCoordCovector α i y` is dual to `chartLocalFrame α j y`. -/
theorem chartCoordCovector_apply_chartLocalFrame (α : M) {y : M}
    (hy : y ∈ (chartAt H α).source) (i j : Fin (Module.finrank ℝ E)) :
    chartCoordCovector (I := I) α i y (Riemannian.Tensor.chartLocalFrame (I := I) α j y) =
      if i = j then 1 else 0 := by
  rw [chartCoordCovector_apply, mvfderiv_extChartAt_apply α hy,
    Riemannian.Tensor.chartLocalFrame_def,
    TauCeti.Manifold.continuousLinearMapAt_localFrame (Module.finBasis ℝ E)
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hy) j,
    Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs with h <;> simp_all [eq_comm]

omit [I.Boundaryless] [T2Space M] in
/-- Expansion of the differential `df_y` of a function in the coordinate coframe
`chartCoordCovector α i y` on `(chartAt H α).source`. -/
theorem mvfderiv_eq_sum_chartCoordCovector (α : M) {y : M} (hy : y ∈ (chartAt H α).source)
    (f : M → ℝ) :
    mvfderiv I f y =
      ∑ i, mvfderiv I f y (Riemannian.Tensor.chartLocalFrame (I := I) α i y) •
        chartCoordCovector (I := I) α i y := by
  ext v
  have hy_triv : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  have hv_exp := (Module.finBasis ℝ E).eq_sum_repr_continuousLinearMapAt_smul_localFrame hy_triv v
  conv_lhs => rw [hv_exp]
  simp only [map_sum, map_smul, smul_eq_mul, sum_apply, smul_apply,
    Riemannian.Tensor.chartLocalFrame_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [chartCoordCovector_apply, mvfderiv_extChartAt_apply α hy, mul_comm]

/-- Smooth compactly supported global function agreeing near `x₀` with the `i`-th chart
coordinate `(Module.finBasis ℝ E).coord i ∘ extChartAt I α`. -/
theorem exists_contMDiff_hasCompactSupport_eq_coord (α : M) {x₀ : M}
    (hx₀ : x₀ ∈ (chartAt H α).source) (i : Fin (Module.finrank ℝ E)) :
    ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ HasCompactSupport u ∧
      (∀ᶠ y in 𝓝 x₀, u y = (Module.finBasis ℝ E).repr (extChartAt I α y) i) ∧
      (∀ᶠ y in 𝓝 x₀, mvfderiv I u y = chartCoordCovector (I := I) α i y) := by
  have hx₀' : x₀ ∈ (extChartAt I α).source := by rwa [extChartAt_source]
  set z₀ := extChartAt I α x₀
  have hz₀_tgt : (extChartAt I α).target ∈ 𝓝 z₀ :=
    (isOpen_extChartAt_target α).mem_nhds ((extChartAt I α).map_source hx₀')
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hz₀_tgt
  let b : ContDiffBump z₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hb_sub : closedBall z₀ b.rOut ⊆ (extChartAt I α).target :=
    (closedBall_subset_ball (half_lt_self hr_pos)).trans hball
  let coordL : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)
  set w : E → ℝ := fun z ↦ b z * coordL z
  have hw_smooth : ContDiff ℝ ∞ w := b.contDiff.mul coordL.contDiff
  have hw_supp : tsupport w ⊆ closedBall z₀ b.rOut := by
    refine Subset.trans (tsupport_mul_subset_left (f := b) (g := fun z ↦ coordL z)) ?_
    rw [b.tsupport_eq]
  have hw_cpct : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ b.rOut)
      ((subset_tsupport w).trans hw_supp)
  obtain ⟨u, hu_smooth, hu_cpct, _, hu_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := I) (c := α)
      hw_smooth hw_cpct (hw_supp.trans hb_sub)
  have hev_u : ∀ᶠ y in 𝓝 x₀, u y = coordL (extChartAt I α y) := by
    have hcont : ContinuousAt (extChartAt I α) x₀ :=
      (continuousOn_extChartAt α).continuousAt ((isOpen_extChartAt_source α).mem_nhds hx₀')
    have hsrc : ∀ᶠ y in 𝓝 x₀, y ∈ (extChartAt I α).source :=
      (isOpen_extChartAt_source α).mem_nhds hx₀'
    have hball_in : ∀ᶠ y in 𝓝 x₀, extChartAt I α y ∈ closedBall z₀ b.rIn :=
      hcont.eventually (closedBall_mem_nhds z₀ b.rIn_pos)
    filter_upwards [hsrc, hball_in] with y hy_src hy_ball
    have hy_tgt : extChartAt I α y ∈ (extChartAt I α).target :=
      hb_sub ((closedBall_subset_closedBall b.rIn_lt_rOut.le) hy_ball)
    calc u y = u ((extChartAt I α).symm (extChartAt I α y)) := by
          rw [(extChartAt I α).left_inv hy_src]
      _ = w (extChartAt I α y) := hu_eq _ hy_tgt
      _ = coordL (extChartAt I α y) := by
          dsimp only [w]
          rw [b.one_of_mem_closedBall hy_ball, one_mul]
  have hev_d : ∀ᶠ y in 𝓝 x₀, mvfderiv I u y = chartCoordCovector (I := I) α i y := by
    filter_upwards [hev_u.eventually_nhds,
      (chartAt H α).open_source.mem_nhds hx₀] with y hy_eq hy_src
    have hy_ext : y ∈ (extChartAt I α).source := by rwa [extChartAt_source]
    rw [Filter.EventuallyEq.mvfderiv_eq hy_eq, chartCoordCovector_def]
    have hmd : MDiffAt (extChartAt I α) y := mdifferentiableAt_extChartAt hy_src
    ext v
    rw [ContinuousLinearMap.comp_apply]
    exact coordL.mvfderiv_comp_apply hmd v
  refine ⟨u, hu_smooth, hu_cpct, ?_, hev_d⟩
  simpa [coordL] using hev_u

/-- Tangent coordinate-change matrix between the chart at `α` and the chart at `β` at `y`: its
`(a, i)` entry is the `a`-th `β`-coordinate of the `i`-th `α`-frame vector (`∂y^a / ∂x^i`). -/
def coordChangeMatrix (α β y : M) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E)
    (tangentCoordChange I α β y).toLinearMap

omit [I.Boundaryless] [T2Space M] in
/-- Unfolding lemma for `coordChangeMatrix`. -/
theorem coordChangeMatrix_def (α β y : M) :
    coordChangeMatrix (I := I) α β y =
      LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E)
        (tangentCoordChange I α β y).toLinearMap := by
  rfl

omit [I.Boundaryless] [T2Space M] in
/-- An entry `(a, i)` of `coordChangeMatrix α β y` equals `dy^a_y (∂/∂x^i|_y)` on the chart
overlap. -/
theorem coordChangeMatrix_apply (α β : M) {y : M}
    (hyα : y ∈ (chartAt H α).source) (hyβ : y ∈ (chartAt H β).source)
    (a i : Fin (Module.finrank ℝ E)) :
    coordChangeMatrix (I := I) α β y a i =
      chartCoordCovector (I := I) β a y (Riemannian.Tensor.chartLocalFrame (I := I) α i y) := by
  rw [coordChangeMatrix_def, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    ← TauCeti.Manifold.continuousLinearMapAt_symmL_coordChange hyα hyβ,
    ← Riemannian.Tensor.chartLocalFrame_eq_symmL, chartCoordCovector_apply,
    mvfderiv_extChartAt_apply β hyβ]

variable [MeasurableSpace M] {μ : Measure M} {P : DiffusionSemigroup I M μ}
  (C : FirstOrderDiffusionCalculus P)

/-- The local coordinate co-metric matrix `G^{ij}(y) := ⟨dx^i_y, dx^j_y⟩_{g_y⁻¹}`
(`\eqref{eq:Gij}`). -/
def localCometricMatrix (α y : M) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i j ↦
    cometricAt C y (chartCoordCovector (I := I) α i y) (chartCoordCovector (I := I) α j y)

/-- Pointwise entry of `localCometricMatrix`. -/
@[simp]
theorem localCometricMatrix_apply (α y : M) (i j : Fin (Module.finrank ℝ E)) :
    localCometricMatrix C α y i j =
      cometricAt C y (chartCoordCovector (I := I) α i y)
        (chartCoordCovector (I := I) α j y) := by
  rfl

/-- `localCometricMatrix C α y` is symmetric (`Hermitian`). -/
theorem localCometricMatrix_symm (α y : M) :
    (localCometricMatrix C α y).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, localCometricMatrix_apply]
  exact cometricAt_comm C y _ _

/-- Coordinate formula for the carré du champ (`\eqref{eq:Gamma-coords}`) on
`(chartAt H α).source`:
`Γ(f, h)(y) = ∑ i, ∑ j, (∂_i f)(y) (∂_j h)(y) G^{ij}(y)`. -/
theorem gamma_eq_sum_localCometricMatrix (α : M) {y : M} (hy : y ∈ (chartAt H α).source)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) :
    C.gamma f h y = ∑ i, ∑ j,
      mvfderiv I f y (Riemannian.Tensor.chartLocalFrame (I := I) α i y) *
        mvfderiv I h y (Riemannian.Tensor.chartLocalFrame (I := I) α j y) *
        localCometricMatrix C α y i j := by
  rw [← cometricAt_apply_mvfderiv C hf hh y]
  conv_lhs =>
    rw [mvfderiv_eq_sum_chartCoordCovector α hy f,
      mvfderiv_eq_sum_chartCoordCovector α hy h]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    localCometricMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Smoothness of every entry of `localCometricMatrix` on `(chartAt H α).source`
(`main.tex` line 636, 699). -/
theorem contMDiffOn_localCometricMatrix_entry (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ localCometricMatrix C α y i j) (chartAt H α).source := by
  intro x₀ hx₀
  obtain ⟨uᵢ, huᵢ_smooth, _, _, huᵢ_d⟩ :=
    exists_contMDiff_hasCompactSupport_eq_coord (I := I) α hx₀ i
  obtain ⟨uⱼ, huⱼ_smooth, _, _, huⱼ_d⟩ :=
    exists_contMDiff_hasCompactSupport_eq_coord (I := I) α hx₀ j
  have hsmooth : ContMDiffAt I 𝓘(ℝ) ∞ (C.gamma uᵢ uⱼ) x₀ :=
    (C.gamma_smooth huᵢ_smooth huⱼ_smooth).contMDiffAt
  refine (hsmooth.contMDiffWithinAt).congr_of_eventuallyEq ?_ ?_
  · refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [huᵢ_d, huⱼ_d] with y hyi hyj
    rw [localCometricMatrix_apply, ← hyi, ← hyj, cometricAt_apply_mvfderiv C huᵢ_smooth huⱼ_smooth]
  · rw [localCometricMatrix_apply, ← huᵢ_d.self_of_nhds, ← huⱼ_d.self_of_nhds,
      cometricAt_apply_mvfderiv C huᵢ_smooth huⱼ_smooth]

/-- Overlap transformation law (`\eqref{eq:cometric-transform}`): on `(chartAt H α).source ∩
(chartAt H β).source`, `G^{(β)}_{ab}(y) = ∑ i, ∑ j, (∂y^a/∂x^i) (∂y^b/∂x^j) G^{(α)}_{ij}(y)`. -/
theorem localCometricMatrix_overlap (α β : M) {y : M}
    (hyα : y ∈ (chartAt H α).source) (hyβ : y ∈ (chartAt H β).source)
    (a b : Fin (Module.finrank ℝ E)) :
    localCometricMatrix C β y a b =
      ∑ i, ∑ j, coordChangeMatrix (I := I) α β y a i *
        coordChangeMatrix (I := I) α β y b j * localCometricMatrix C α y i j := by
  obtain ⟨uₐ, huₐ_smooth, _, _, huₐ_d⟩ :=
    exists_contMDiff_hasCompactSupport_eq_coord (I := I) β hyβ a
  obtain ⟨u_b, hu_b_smooth, _, _, hu_b_d⟩ :=
    exists_contMDiff_hasCompactSupport_eq_coord (I := I) β hyβ b
  have h1 : localCometricMatrix C β y a b = C.gamma uₐ u_b y := by
    rw [localCometricMatrix_apply, ← huₐ_d.self_of_nhds, ← hu_b_d.self_of_nhds,
      cometricAt_apply_mvfderiv C huₐ_smooth hu_b_smooth]
  rw [h1, gamma_eq_sum_localCometricMatrix C α hyα huₐ_smooth hu_b_smooth]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [huₐ_d.self_of_nhds, hu_b_d.self_of_nhds,
    ← coordChangeMatrix_apply α β hyα hyβ a i, ← coordChangeMatrix_apply α β hyα hyβ b j]

/-- Under `HasPosDefCometric C`, `localCometricMatrix C α y` is symmetric positive definite on
`(chartAt H α).source`. -/
theorem posDef_localCometricMatrix (hpos : HasPosDefCometric C) (α : M) {y : M}
    (hy : y ∈ (chartAt H α).source) :
    (localCometricMatrix C α y).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨localCometricMatrix_symm C α y, fun v hv ↦ ?_⟩
  set ξ : TangentSpace I y →L[ℝ] ℝ := ∑ i, v i • chartCoordCovector (I := I) α i y
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    apply hv
    ext i
    have happly := DFunLike.congr_fun h0 (Riemannian.Tensor.chartLocalFrame (I := I) α i y)
    simp only [ξ, sum_apply, smul_apply, smul_eq_mul,
      chartCoordCovector_apply_chartLocalFrame α hy, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_apply] at happly
    exact happly
  have hdot : star v ⬝ᵥ localCometricMatrix C α y *ᵥ v = cometricAt C y ξ ξ := by
    simp only [ξ, star_trivial, dotProduct, Matrix.mulVec, localCometricMatrix_apply,
      map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cometricAt_comm C y (chartCoordCovector (I := I) α i y)]
    ring
  rw [hdot]
  exact hpos y ξ hξ_ne

end LocalCoordinates

/-! ### 3. Metric reconstruction and Theorem 4.1 -/

section MetricReconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] {μ : Measure M} {P : DiffusionSemigroup I M μ}
  (C : FirstOrderDiffusionCalculus P)

/-- Musical linear equivalence `T_x^* M ≃ₗ[ℝ] T_x M` induced by the nondegenerate bilinear form
`cometricAt C x`: sends a covector `α` to the tangent vector `v ↦ cometricAt C x α ·`
under the canonical double-duality identification `T_x M ≃ (T_x^* M)^*`. -/
def cometricDualEquiv (hpos : HasPosDefCometric C) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) ≃ₗ[ℝ] TangentSpace I x :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ : FiniteDimensional ℝ (TangentSpace I x →L[ℝ] ℝ) :=
    ContinuousLinearMap.finiteDimensional
  let toAlg : (TangentSpace I x →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace I x) :=
    (LinearMap.toContinuousLinearMap :
      Module.Dual ℝ (TangentSpace I x) ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ)).symm
  let dbl : TangentSpace I x ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace I x →L[ℝ] ℝ) :=
    (Module.evalEquiv ℝ (TangentSpace I x)).trans (LinearEquiv.dualMap toAlg)
  (LinearMap.BilinForm.toDual (cometricAt C x) (cometricAt_nondegenerate C hpos x)).trans dbl.symm

/-- Characteristic equation of `cometricDualEquiv`: for any covector `α` and any `β`,
`β (cometricDualEquiv C hpos x α) = cometricAt C x α β`. -/
@[simp]
theorem apply_cometricDualEquiv (hpos : HasPosDefCometric C) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    β (cometricDualEquiv C hpos x α) = cometricAt C x α β := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ : FiniteDimensional ℝ (TangentSpace I x →L[ℝ] ℝ) :=
    ContinuousLinearMap.finiteDimensional
  let toAlg : (TangentSpace I x →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace I x) :=
    (LinearMap.toContinuousLinearMap :
      Module.Dual ℝ (TangentSpace I x) ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ)).symm
  let dbl : TangentSpace I x ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace I x →L[ℝ] ℝ) :=
    (Module.evalEquiv ℝ (TangentSpace I x)).trans (LinearEquiv.dualMap toAlg)
  have h1 : dbl (cometricDualEquiv C hpos x α) =
      (LinearMap.BilinForm.toDual (cometricAt C x) (cometricAt_nondegenerate C hpos x)) α :=
    dbl.apply_symm_apply _
  have h2 := LinearMap.congr_fun h1 β
  rw [LinearMap.BilinForm.toDual_def] at h2
  simpa [dbl, toAlg] using h2

/-- Inverse of `cometricDualEquiv`: `cometricAt C x ((cometricDualEquiv C hpos x).symm v) β = β v`
for every `v : T_x M` and `β : T_x^* M`. -/
theorem cometricAt_symm_cometricDualEquiv (hpos : HasPosDefCometric C) (x : M)
    (v : TangentSpace I x) (β : TangentSpace I x →L[ℝ] ℝ) :
    cometricAt C x ((cometricDualEquiv C hpos x).symm v) β = β v := by
  calc cometricAt C x ((cometricDualEquiv C hpos x).symm v) β
      = β (cometricDualEquiv C hpos x ((cometricDualEquiv C hpos x).symm v)) :=
        (apply_cometricDualEquiv C hpos x _ β).symm
    _ = β v := by rw [LinearEquiv.apply_symm_apply]

/-- The fibrewise Riemannian inner product `g_x` recovered by inverting `cometricAt C x`:
`g_x(v, w) = cometricAt C x (Φ⁻¹ v) (Φ⁻¹ w)`. -/
def recoveredInner (hpos : HasPosDefCometric C) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ : T2Space (TangentSpace I x) := inferInstance
  LinearMap.toContinuousBilinearMap
    { toFun := fun v ↦
        { toFun := fun w ↦
            cometricAt C x ((cometricDualEquiv C hpos x).symm v)
              ((cometricDualEquiv C hpos x).symm w)
          map_add' := fun w₁ w₂ ↦ by simp only [map_add]
          map_smul' := fun c w ↦ by simp only [map_smul, smul_eq_mul, RingHom.id_apply] }
      map_add' := fun v₁ v₂ ↦ by
        ext w
        simp only [map_add, LinearMap.add_apply]
        rfl
      map_smul' := fun c v ↦ by
        ext w
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rfl }

/-- Evaluation formula for `recoveredInner`. -/
theorem recoveredInner_apply (hpos : HasPosDefCometric C) (x : M) (v w : TangentSpace I x) :
    recoveredInner C hpos x v w =
      cometricAt C x ((cometricDualEquiv C hpos x).symm v)
        ((cometricDualEquiv C hpos x).symm w) := by
  rfl

/-- `recoveredInner` simplifies to pairing the dualized first argument with the second argument. -/
theorem recoveredInner_eq_symm_apply (hpos : HasPosDefCometric C) (x : M)
    (v w : TangentSpace I x) :
    recoveredInner C hpos x v w = ((cometricDualEquiv C hpos x).symm v) w := by
  rw [recoveredInner_apply, cometricAt_comm, cometricAt_symm_cometricDualEquiv]

/-- Symmetry of `recoveredInner`: `g_x(v, w) = g_x(w, v)`. -/
theorem recoveredInner_symm (hpos : HasPosDefCometric C) (x : M) (v w : TangentSpace I x) :
    recoveredInner C hpos x v w = recoveredInner C hpos x w v := by
  rw [recoveredInner_apply, recoveredInner_apply, cometricAt_comm]

/-- Positive definiteness of `recoveredInner`: `0 < g_x(v, v)` for `v ≠ 0`. -/
theorem recoveredInner_pos (hpos : HasPosDefCometric C) (x : M) (v : TangentSpace I x)
    (hv : v ≠ 0) : 0 < recoveredInner C hpos x v v := by
  rw [recoveredInner_apply]
  exact hpos x _ (by simpa using hv)

/-- In any chart `(chartAt H α).source`, the matrix of `recoveredInner` in `chartLocalFrame α`
equals `(localCometricMatrix C α x)⁻¹` (`\eqref{eq:gij}`). -/
theorem recoveredInner_chartLocalFrame_eq_inv (hpos : HasPosDefCometric C) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) (i j : Fin (Module.finrank ℝ E)) :
    recoveredInner C hpos x
        (Riemannian.Tensor.chartLocalFrame (I := I) α i x)
        (Riemannian.Tensor.chartLocalFrame (I := I) α j x) =
      (localCometricMatrix C α x)⁻¹ i j := by
  let d := Module.finrank ℝ E
  let G := localCometricMatrix C α x
  let B : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦
    recoveredInner C hpos x
      (Riemannian.Tensor.chartLocalFrame (I := I) α i x)
      (Riemannian.Tensor.chartLocalFrame (I := I) α j x)
  have hBG : B * G = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hcoeff (m : Fin d) :
        recoveredInner C hpos x
            (Riemannian.Tensor.chartLocalFrame (I := I) α i x)
            (Riemannian.Tensor.chartLocalFrame (I := I) α m x) =
          ((cometricDualEquiv C hpos x).symm
            (Riemannian.Tensor.chartLocalFrame (I := I) α i x))
            (Riemannian.Tensor.chartLocalFrame (I := I) α m x) :=
      recoveredInner_eq_symm_apply C hpos x _ _
    have hcov : (cometricDualEquiv C hpos x).symm
        (Riemannian.Tensor.chartLocalFrame (I := I) α i x) =
        ∑ m, B i m • chartCoordCovector (I := I) α m x := by
      ext v
      have hx_triv : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
        simpa only [TangentBundle.trivializationAt_baseSet] using hx
      have hv := (Module.finBasis ℝ E).eq_sum_repr_continuousLinearMapAt_smul_localFrame hx_triv v
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, smul_eq_mul, sum_apply, smul_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [chartCoordCovector_apply, mvfderiv_extChartAt_apply α hx,
        ← Riemannian.Tensor.chartLocalFrame_def α]
      dsimp only [B, Matrix.of_apply]
      rw [hcoeff m, mul_comm]
    have hpair := cometricAt_symm_cometricDualEquiv C hpos x
      (Riemannian.Tensor.chartLocalFrame (I := I) α i x)
      (chartCoordCovector (I := I) α k x)
    rw [hcov, map_sum] at hpair
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      chartCoordCovector_apply_chartLocalFrame α hx] at hpair
    simpa only [B, G, Matrix.of_apply, localCometricMatrix_apply, eq_comm] using hpair
  exact congrFun (congrFun (Matrix.inv_eq_left_inv hBG).symm i) j

/-- Entrywise smoothness of `(localCometricMatrix C α x)⁻¹` on `(chartAt H α).source`. -/
private lemma contMDiffOn_localCometricMatrix_inv_entry (hpos : HasPosDefCometric C)
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ (localCometricMatrix C α x)⁻¹ i j)
      (chartAt H α).source := by
  classical
  have hdet_smooth : ContMDiffOn I 𝓘(ℝ) ∞
      (fun x ↦ (localCometricMatrix C α x).det) (chartAt H α).source := by
    have hexp : (fun x : M ↦ (localCometricMatrix C α x).det) =
        fun x : M ↦ ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k, localCometricMatrix C α x (σ k) k := by
      funext x
      rw [Matrix.det_apply]
      simp [Units.smul_def]
    rw [hexp]
    refine contMDiffOn_finsetSum fun σ _ ↦ ContMDiffOn.mul contMDiffOn_const ?_
    exact contMDiffOn_finsetProd fun k _ ↦ contMDiffOn_localCometricMatrix_entry C α (σ k) k
  have hadj_smooth : ContMDiffOn I 𝓘(ℝ) ∞
      (fun x ↦ (localCometricMatrix C α x).adjugate i j) (chartAt H α).source := by
    have hexp : (fun x : M ↦ (localCometricMatrix C α x).adjugate i j) =
        fun x : M ↦ ((localCometricMatrix C α x).updateRow j (Pi.single i (1 : ℝ))).det := by
      funext x
      exact Matrix.adjugate_apply _ _ _
    have hdet_upd : ∀ (A : M → Matrix (Fin (Module.finrank ℝ E))
          (Fin (Module.finrank ℝ E)) ℝ),
        (∀ k l, ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ A x k l) (chartAt H α).source) →
        ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ (A x).det) (chartAt H α).source := by
      intro A hA
      have hexpA : (fun x : M ↦ (A x).det) =
          fun x : M ↦ ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k, A x (σ k) k := by
        funext x
        rw [Matrix.det_apply]
        simp [Units.smul_def]
      rw [hexpA]
      refine contMDiffOn_finsetSum fun σ _ ↦ ContMDiffOn.mul contMDiffOn_const ?_
      exact contMDiffOn_finsetProd fun k _ ↦ hA (σ k) k
    rw [hexp]
    apply hdet_upd
    intro k l
    by_cases hkj : k = j
    · subst k
      simp only [Matrix.updateRow_self]
      exact contMDiffOn_const
    · simp only [Matrix.updateRow_apply, hkj, ite_false]
      exact contMDiffOn_localCometricMatrix_entry C α k l
  have hcongr : ∀ x ∈ (chartAt H α).source,
      (localCometricMatrix C α x)⁻¹ i j =
        ((localCometricMatrix C α x).det)⁻¹ * (localCometricMatrix C α x).adjugate i j := by
    intro x _
    rw [Matrix.inv_def]
    simp only [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  refine ContMDiffOn.congr (ContMDiffOn.mul (hdet_smooth.inv₀ ?_) hadj_smooth) hcongr
  intro x hx
  exact ne_of_gt (posDef_localCometricMatrix C hpos α hx).det_pos

/-- Smoothness (`C^∞`) of the recovered metric section `recoveredInner C hpos` on `M`. -/
theorem contMDiff_recoveredInner (hpos : HasPosDefCometric C) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        x (recoveredInner C hpos x)) := by
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    rw [ENat.coe_top_add_one]
    infer_instance
  let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : ContMDiffVectorBundle ∞ ℝ (Bundle.Trivial M ℝ) I :=
    Bundle.Trivial.contMDiffVectorBundle ℝ
  intro x₀
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hsmooth : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        x (recoveredInner C hpos x)) (chartAt H x₀).source := by
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (Module.finBasis ℝ E)
      (e := trivializationAt E (TangentSpace I) x₀)
      (e' := trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x₀)
      (contMDiffOn_id (s := (chartAt H x₀).source)) ?_ ?_
    · intro y hy
      simp only [TangentBundle.trivializationAt_baseSet, hom_trivializationAt_baseSet]
      exact ⟨hy, hy, trivial⟩
    · intro i
      refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (Module.finBasis ℝ E)
        (e := trivializationAt E (TangentSpace I) x₀)
        (e' := trivializationAt ℝ (Bundle.Trivial M ℝ) x₀)
        (contMDiffOn_id (s := (chartAt H x₀).source)) ?_ ?_
      · intro y hy
        simp only [TangentBundle.trivializationAt_baseSet,
          Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_baseSet]
        exact ⟨hy, mem_univ _⟩
      · intro j
        rw [← Riemannian.Tensor.chartLocalFrame_def]
        intro y hy
        change ContMDiffWithinAt I (I.prod 𝓘(ℝ, ℝ)) ∞
          (fun y : M ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y
            (recoveredInner C hpos y
              (Riemannian.Tensor.chartLocalFrame (I := I) x₀ i y)
              (Riemannian.Tensor.chartLocalFrame (I := I) x₀ j y)))
          (chartAt H x₀).source y
        rw [contMDiffWithinAt_section_iff]
        have hinv := contMDiffOn_localCometricMatrix_inv_entry C hpos x₀ i j y hy
        refine hinv.congr_of_eventuallyEq ?_ ?_
        · refine eventually_nhdsWithin_of_eventually_nhds ?_
          filter_upwards [(chartAt H x₀).open_source.mem_nhds hy] with z hz
          exact (recoveredInner_chartLocalFrame_eq_inv C hpos x₀ hz i j)
        · exact recoveredInner_chartLocalFrame_eq_inv C hpos x₀ hy i j
  exact hsmooth.contMDiffAt ((chartAt H x₀).open_source.mem_nhds hx₀)

/-- **Theorem 4.1:** the unique smooth Riemannian metric
`g` on `M` whose dual co-metric reproduces `Γ` (`\eqref{eq:Gamma-metric}`). -/
def recoveredMetric (hpos : HasPosDefCometric C) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) where
  inner := recoveredInner C hpos
  symm := recoveredInner_symm C hpos
  pos := recoveredInner_pos C hpos
  isVonNBounded x := by
    let e := VectorBundle.continuousLinearEquivAt ℝ E (fun y : M ↦ TangentSpace I y) x
    let _ : IsNormableSpace ℝ (TangentSpace I x) := e.isNormableSpace
    let c := (recoveredInner C hpos x).bilinearComp
      e.symm.toContinuousLinearMap e.symm.toContinuousLinearMap
    have hc : Bornology.IsVonNBounded ℝ {v : E | c v v < 1} :=
      c.isVonNBounded_setOf_lt_one_of_pos fun v hv ↦
        recoveredInner_pos C hpos x (e.symm v) (by simpa using hv)
    refine (hc.image e.symm.toContinuousLinearMap).subset ?_
    intro v hv
    exact ⟨e v, by simpa [c] using hv, by simp⟩
  contMDiff := contMDiff_recoveredInner C hpos

/-- The fibre inner product of `recoveredMetric C hpos` is `recoveredInner C hpos`. -/
@[simp]
theorem recoveredMetric_inner (hpos : HasPosDefCometric C) (x : M) (v w : TangentSpace I x) :
    (recoveredMetric C hpos).inner x v w = recoveredInner C hpos x v w := by
  rfl

/-- Fundamental co-metric / gradient identity (`\eqref{eq:Gamma-metric}`): for the recovered
Riemannian metric `g`, `Γ(f, h)(x) = ⟪grad_g f(x), grad_g h(x)⟫_g` for all `f, h ∈ C^∞(M)`. -/
theorem gamma_eq_inner_mgradient_recoveredMetric (hpos : HasPosDefCometric C)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    C.gamma f h x =
      inner ℝ (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I h x) := by
  intro _
  have h1 : ∀ w : TangentSpace I x,
      (recoveredMetric C hpos).inner x
          (cometricDualEquiv C hpos x (mvfderiv I f x)) w =
        mvfderiv I f x w := by
    intro w
    rw [recoveredMetric_inner, recoveredInner_eq_symm_apply, LinearEquiv.symm_apply_apply]
  have h2 : ∀ w : TangentSpace I x,
      (recoveredMetric C hpos).inner x
          (cometricDualEquiv C hpos x (mvfderiv I h x)) w =
        mvfderiv I h x w := by
    intro w
    rw [recoveredMetric_inner, recoveredInner_eq_symm_apply, LinearEquiv.symm_apply_apply]
  have hg1 : TauCeti.Manifold.mgradient I f x = cometricDualEquiv C hpos x (mvfderiv I f x) :=
    ((TauCeti.Manifold.eq_mgradient_iff).2 h1).symm
  have hg2 : TauCeti.Manifold.mgradient I h x = cometricDualEquiv C hpos x (mvfderiv I h x) :=
    ((TauCeti.Manifold.eq_mgradient_iff).2 h2).symm
  rw [hg1, hg2, ← cometricAt_apply_mvfderiv C hf hh x]
  change cometricAt C x (mvfderiv I f x) (mvfderiv I h x) =
    (recoveredMetric C hpos).inner x
      (cometricDualEquiv C hpos x (mvfderiv I f x))
      (cometricDualEquiv C hpos x (mvfderiv I h x))
  rw [recoveredMetric_inner, recoveredInner_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- The chart Gram matrix of `recoveredMetric C hpos` in `chartLocalFrame α` equals
`(localCometricMatrix C α x)⁻¹` (`\eqref{eq:gij}`). -/
theorem chartGramMatrix_recoveredMetric (hpos : HasPosDefCometric C) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    Riemannian.Tensor.chartGramMatrix (I := I) α x = (localCometricMatrix C α x)⁻¹ := by
  intro _
  ext i j
  rw [Riemannian.Tensor.chartGramMatrix_apply]
  exact recoveredInner_chartLocalFrame_eq_inv C hpos α hx i j

/-- The inverse chart Gram matrix `chartInvGramMatrix` of `recoveredMetric C hpos` equals
`localCometricMatrix C α x` (`\eqref{eq:Gij}`, Theorem 4.1). -/
theorem chartInvGramMatrix_recoveredMetric (hpos : HasPosDefCometric C) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    Riemannian.Tensor.chartInvGramMatrix (I := I) α x = localCometricMatrix C α x := by
  intro _
  rw [Riemannian.Tensor.chartInvGramMatrix_def, chartGramMatrix_recoveredMetric C hpos α hx]
  have hunit : IsUnit (localCometricMatrix C α x).det :=
    (posDef_localCometricMatrix C hpos α hx).det_pos.ne'.isUnit
  exact Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ hunit)

/-- **Uniqueness of the recovered Riemannian metric (Theorem 4.1):** any smooth Riemannian metric
`g'` satisfying `Γ(f, h)(x) = ⟪grad_{g'} f(x), grad_{g'} h(x)⟫_{g'}` for all `f, h ∈ C^∞(M)`
equals `recoveredMetric C hpos`. -/
theorem recoveredMetric_unique (hpos : HasPosDefCometric C)
    (g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg' : ∀ {f h : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) ∞ h → ∀ x : M,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
      C.gamma f h x =
        inner ℝ (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I h x)) :
    g' = recoveredMetric C hpos := by
  ext x v w
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
  have hcom_inner : ∀ y z : TangentSpace I x,
      cometricAt C x (g'.inner x y) (g'.inner x z) = g'.inner x y z := by
    intro y z
    obtain ⟨fy, hfy_s, _, _, hfy_d⟩ :=
      exists_contMDiff_hasCompactSupport_mvfderiv_eq (I := I) x (g'.inner x y)
    obtain ⟨hz, hhz_s, _, _, hhz_d⟩ :=
      exists_contMDiff_hasCompactSupport_mvfderiv_eq (I := I) x (g'.inner x z)
    have hmy : TauCeti.Manifold.mgradient I fy x = y := by
      refine ((TauCeti.Manifold.eq_mgradient_iff).2 fun u ↦ ?_).symm
      change g'.inner x y u = mvfderiv I fy x u
      rw [hfy_d]
    have hmz : TauCeti.Manifold.mgradient I hz x = z := by
      refine ((TauCeti.Manifold.eq_mgradient_iff).2 fun u ↦ ?_).symm
      change g'.inner x z u = mvfderiv I hz x u
      rw [hhz_d]
    rw [cometricAt_apply_of_mvfderiv C hfy_s hhz_s hfy_d hhz_d, hg' hfy_s hhz_s x, hmy, hmz]
    rfl
  have hsymm_eq : ∀ w₀ : TangentSpace I x,
      (cometricDualEquiv C hpos x).symm w₀ = g'.inner x w₀ := by
    intro w₀
    have hker : ∀ β : TangentSpace I x →L[ℝ] ℝ,
        cometricAt C x ((cometricDualEquiv C hpos x).symm w₀ - g'.inner x w₀) β = 0 := by
      intro β
      let y₀ : TangentSpace I x := Riemannian.Tensor.rieszDual (I := I) x β
      have hβ : g'.inner x y₀ = β := by
        ext u
        exact Riemannian.Tensor.inner_rieszDual β u
      rw [map_sub, LinearMap.sub_apply, cometricAt_symm_cometricDualEquiv, ← hβ, hcom_inner,
        sub_eq_zero, g'.symm x y₀ w₀]
    have hzero : (cometricDualEquiv C hpos x).symm w₀ - g'.inner x w₀ = 0 :=
      (cometricAt_nondegenerate C hpos x).1 _ hker
    exact sub_eq_zero.mp hzero
  rw [recoveredMetric_inner, recoveredInner_apply, hsymm_eq v, hsymm_eq w, hcom_inner v w]

end MetricReconstruction

/-! ### 4. Intrinsic diffusion distance vs. Riemannian distance (`d_Γ ≤ d_g`) -/

section DistanceComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {P : DiffusionSemigroup I M μ}
  (C : FirstOrderDiffusionCalculus P)

omit [T2Space M] [IsManifold I ∞ M] in
/-- Under a smooth positive measure `μ` (`Assumption 2.1 (D5)`), the continuous condition
`Γ(u, u) ≤ 1` a.e. for smooth `u` implies `Γ(u, u)(z) ≤ 1` at every point `z : M`. -/
theorem gamma_le_one_of_ae_le_one {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hle : ∀ᵐ z ∂μ, C.gamma u u z ≤ 1) (z : M) : C.gamma u u z ≤ 1 := by
  let _ : μ.IsOpenPosMeasure := P.smoothMeasure.isOpenPosMeasure
  have hcont : Continuous (C.gamma u u) := (C.gamma_smooth hu hu).continuous
  have hopen : IsOpen {z : M | (1 : ℝ) < C.gamma u u z} := isOpen_lt continuous_const hcont
  have hnull : μ {z : M | (1 : ℝ) < C.gamma u u z} = 0 := by
    rw [MeasureTheory.ae_iff] at hle
    simpa only [not_le] using hle
  have hempty : {z : M | (1 : ℝ) < C.gamma u u z} = ∅ :=
    (hopen.measure_eq_zero_iff μ).mp hnull
  by_contra hlt
  rw [not_le] at hlt
  have hz : z ∈ {z : M | (1 : ℝ) < C.gamma u u z} := hlt
  rw [hempty] at hz
  exact hz

/-- **Intrinsic diffusion distance is bounded above by the Riemannian distance of
`recoveredMetric`:** `d_Γ(x, y) ≤ d_g(x, y)`. -/
theorem intrinsicDiffusionEdist_le_riemannianEDist (hpos : HasPosDefCometric C) (x y : M) :
    let g := recoveredMetric C hpos
    intrinsicDiffusionEdist C x y ≤
      Manifold.riemannianEDist I (TauCeti.WithMetric.toWithMetric g x)
        (TauCeti.WithMetric.toWithMetric g y) := by
  intro g
  rw [intrinsicDiffusionEdist_def]
  refine iSup₂_le fun u hu_smooth ↦ iSup₂_le fun _ hu_ae ↦ ?_
  have hu_le : ∀ z : M, C.gamma u u z ≤ 1 := gamma_le_one_of_ae_le_one C hu_smooth hu_ae
  let uW : TauCeti.WithMetric g → ℝ := u ∘ TauCeti.WithMetric.ofWithMetric
  have huW_smooth : ContMDiff I 𝓘(ℝ) 1 uW :=
    (hu_smooth.of_le (by simp)).comp (TauCeti.WithMetric.contMDiff_ofWithMetric (g := g))
  have hgrad_norm : ∀ z : TauCeti.WithMetric g, ‖TauCeti.Manifold.mgradient I uW z‖ ≤ 1 := by
    intro z
    have hsq : ‖TauCeti.Manifold.mgradient I uW z‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq]
      have hgm : inner ℝ (TauCeti.Manifold.mgradient I uW z)
            (TauCeti.Manifold.mgradient I uW z) =
          let _ : RiemannianBundle (fun w : M ↦ TangentSpace I w) := ⟨g.toRiemannianMetric⟩
          inner ℝ (TauCeti.Manifold.mgradient I u z.ofWithMetric)
            (TauCeti.Manifold.mgradient I u z.ofWithMetric) := by
        let _ : RiemannianBundle (fun w : M ↦ TangentSpace I w) := ⟨g.toRiemannianMetric⟩
        have hv₀ : mfderiv I I TauCeti.WithMetric.ofWithMetric z
              (TauCeti.Manifold.mgradient I uW z) =
            TauCeti.Manifold.mgradient I u z.ofWithMetric := by
          rw [TauCeti.Manifold.eq_mgradient_iff]
          intro w₀
          let w : TangentSpace I z :=
            mfderiv I I (TauCeti.WithMetric.toWithMetric g) z.ofWithMetric w₀
          have hw : mfderiv I I TauCeti.WithMetric.ofWithMetric z w = w₀ :=
            TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric z.ofWithMetric w₀
          calc inner ℝ
                  (mfderiv I I TauCeti.WithMetric.ofWithMetric z
                    (TauCeti.Manifold.mgradient I uW z)) w₀
              = g.inner z.ofWithMetric
                  (mfderiv I I TauCeti.WithMetric.ofWithMetric z
                    (TauCeti.Manifold.mgradient I uW z))
                  (mfderiv I I TauCeti.WithMetric.ofWithMetric z w) := by rw [hw]; rfl
            _ = inner ℝ (TauCeti.Manifold.mgradient I uW z) w :=
                (TauCeti.WithMetric.inner_def z _ w).symm
            _ = mvfderiv I uW z w := TauCeti.Manifold.inner_mgradient w
            _ = mvfderiv I u z.ofWithMetric (mfderiv I I TauCeti.WithMetric.ofWithMetric z w) :=
                TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply u z w
            _ = mvfderiv I u z.ofWithMetric w₀ := by rw [hw]
        rw [TauCeti.WithMetric.inner_def, hv₀]
        rfl
      rw [hgm, ← gamma_eq_inner_mgradient_recoveredMetric C hpos hu_smooth hu_smooth z.ofWithMetric]
      exact hu_le z.ofWithMetric
    nlinarith [norm_nonneg (TauCeti.Manifold.mgradient I uW z)]
  have hdiff_bound : ∀ (z : TauCeti.WithMetric g) (v : TangentSpace I z),
      ‖mvfderiv I uW z v‖ₑ ≤ (1 : ℝ≥0) * ‖v‖ₑ := by
    intro z v
    rw [ENNReal.coe_one, one_mul, Real.eNorm_eq_ofReal_abs]
    have hnorm : |mvfderiv I uW z v| ≤ ‖v‖ := by
      rw [← TauCeti.Manifold.inner_mgradient (I := I) (f := uW) v]
      calc |inner ℝ (TauCeti.Manifold.mgradient I uW z) v|
          ≤ ‖TauCeti.Manifold.mgradient I uW z‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (hgrad_norm z) (norm_nonneg v)
        _ = ‖v‖ := one_mul _
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hnorm
  have hclip := TauCeti.Manifold.edist_le_mul_riemannianEDist huW_smooth (C := 1) one_ne_zero
    hdiff_bound (TauCeti.WithMetric.toWithMetric g x) (TauCeti.WithMetric.toWithMetric g y)
  simp only [ENNReal.coe_one, one_mul, uW, Function.comp_apply] at hclip
  have hle_edist : ENNReal.ofReal (u x - u y) ≤ edist (u x) (u y) := by
    rw [eDist_eq_eNorm_sub, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact hle_edist.trans hclip

omit [BorelSpace M] in
/-- **Point separation for the intrinsic diffusion distance:** if `d_Γ(x, y) = 0`, then `x = y`. -/
theorem eq_of_intrinsicDiffusionEdist_eq_zero {x y : M}
    (hxy : intrinsicDiffusionEdist C x y = 0) : x = y := by
  by_contra hne
  have hU_open : IsOpen ({y}ᶜ : Set M) := isClosed_singleton.isOpen_compl
  have hx_mem : x ∈ ({y}ᶜ : Set M) := hne
  obtain ⟨ρ, hρ_sub, hρ_img⟩ :=
    TauCeti.exists_contDiffBump_extChartAt_subset (I := I) hU_open hx_mem
  have hρ_cpct : HasCompactSupport (ρ : E → ℝ) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (extChartAt I x x) ρ.rOut) ?_
    rw [ρ.support_eq]
    exact ball_subset_closedBall
  obtain ⟨u, hu_smooth, hu_cpct, hu_supp, hu_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := I) (c := x)
      (ρ.contDiff : ContDiff ℝ ∞ (ρ : E → ℝ)) hρ_cpct (by rw [ρ.tsupport_eq]; exact hρ_sub)
  have hux : u x = 1 := by
    have hx_src : x ∈ (extChartAt I x).source := mem_extChartAt_source x
    have hx_tgt : extChartAt I x x ∈ (extChartAt I x).target := (extChartAt I x).map_source hx_src
    rw [← (extChartAt I x).left_inv hx_src, hu_eq _ hx_tgt]
    exact ρ.one_of_mem_closedBall (mem_closedBall_self ρ.rIn_pos.le)
  have huy : u y = 0 := by
    by_contra hy0
    have hy_supp : y ∈ tsupport u := subset_tsupport u hy0
    have hy_img := hu_supp hy_supp
    rw [ρ.tsupport_eq] at hy_img
    exact hρ_img hy_img rfl
  have hcont_gamma : Continuous (C.gamma u u) := (C.gamma_smooth hu_smooth hu_smooth).continuous
  obtain ⟨B, hB⟩ := hu_cpct.isCompact.exists_bound_of_continuousOn hcont_gamma.continuousOn
  set M₀ : ℝ := max B 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hgamma_le : ∀ z : M, C.gamma u u z ≤ M₀ ^ 2 := by
    intro z
    by_cases hz : z ∈ tsupport u
    · have hzb : C.gamma u u z ≤ |C.gamma u u z| := le_abs_self _
      have hB_le : |C.gamma u u z| ≤ B := hB z hz
      have hBM : B ≤ M₀ := le_max_left B 1
      have hM_sq : M₀ ≤ M₀ ^ 2 := le_self_pow₀ (le_max_right B 1) (by norm_num)
      exact hzb.trans (hB_le.trans (hBM.trans hM_sq))
    · have hzero : C.gamma u u z = 0 := by
        have hmvf : mvfderiv I u z = mvfderiv I (fun _ : M ↦ (0 : ℝ)) z := by
          rw [(notMem_tsupport_iff_eventuallyEq.mp hz).mvfderiv_eq]
          rfl
        rw [C.gamma_jet_mvfderiv hu_smooth contMDiff_const hu_smooth contMDiff_const hmvf hmvf,
          C.gamma_const_left 0 contMDiff_const, Pi.zero_apply]
      rw [hzero]
      positivity
  let v : M → ℝ := M₀⁻¹ • u
  have hv_smooth : ContMDiff I 𝓘(ℝ) ∞ v :=
    (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := M₀⁻¹)).smul hu_smooth
  have hv_cpct : HasCompactSupport v := hu_cpct.smul_left
  have hv_gamma : ∀ᵐ z ∂μ, C.gamma v v z ≤ 1 := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    have hv_smooth' : ContMDiff I 𝓘(ℝ) ∞ (M₀⁻¹ • u) :=
      (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := M₀⁻¹)).smul hu_smooth
    have hsmul : C.gamma v v z = M₀⁻¹ * (M₀⁻¹ * C.gamma u u z) := by
      change C.gamma (M₀⁻¹ • u) (M₀⁻¹ • u) z = _
      rw [C.gamma_smul_left M₀⁻¹ hu_smooth hv_smooth', Pi.smul_apply,
        C.gamma_smul_right M₀⁻¹ hu_smooth hu_smooth]
      simp [smul_eq_mul]
    rw [hsmul]
    calc M₀⁻¹ * (M₀⁻¹ * C.gamma u u z)
        ≤ M₀⁻¹ * (M₀⁻¹ * M₀ ^ 2) := by gcongr; exact hgamma_le z
      _ = 1 := by field_simp [hM₀_pos.ne']
  have hle : ENNReal.ofReal (v x - v y) ≤ intrinsicDiffusionEdist C x y := by
    rw [intrinsicDiffusionEdist_def]
    exact le_iSup₂ (f := fun u (_ : ContMDiff I 𝓘(ℝ) ∞ u) ↦
        ⨆ (_ : HasCompactSupport u) (_ : ∀ᵐ z ∂μ, C.gamma u u z ≤ 1),
          ENNReal.ofReal (u x - u y))
      v hv_smooth |>.trans' (le_iSup₂ (f := fun (_ : HasCompactSupport v)
        (_ : ∀ᵐ z ∂μ, C.gamma v v z ≤ 1) ↦ ENNReal.ofReal (v x - v y)) hv_cpct hv_gamma)
  rw [hxy, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  have hvx : v x = M₀⁻¹ := by simp [v, hux]
  have hvy : v y = 0 := by simp [v, huy]
  rw [hvx, hvy, sub_zero] at hle
  exact absurd (inv_pos.mpr hM₀_pos) (not_lt_of_ge hle)

end DistanceComparison

end Papers.arxiv_2601_17166

end
