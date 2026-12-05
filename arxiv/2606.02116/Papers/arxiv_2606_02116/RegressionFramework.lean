/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Estefanía Loayza-Romero, Benedikt Sibum, and Kathrin Welker, "Retraction based regression methods
on Riemannian manifolds", arXiv:2606.02116 (v1), https://arxiv.org/abs/2606.02116. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2606_02116/README.md. -/

public import PaperLib.Geometry.Riemannian.SasakiMetric
public import PaperLib.Geometry.Riemannian.TangentRetraction
public import PaperLib.Geometry.Riemannian.VectorTransportRetraction
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-!
# Retraction-Induced Regression Framework on Riemannian Manifolds

This module formalizes Section 3 (`Chapters/retraction_regression.tex`) of Loayza-Romero, Sibum,
and Welker (`arXiv:2606.02116`):

* `Papers.arxiv_2606_02116.RegressionDataSet`: finite manifold-valued regression data set
  `𝒟 = {(t_1, y_1), ..., (t_m, y_m)} ⊂ ℝ × M`.
* `Papers.arxiv_2606_02116.geodesicModel` and `Papers.arxiv_2606_02116.geodesicObjective`:
  Fletcher's geodesic regression model `c_{exp, (x, v)}(t) = exp_x(t v)` and least-squares
  objective `ℱ_{exp}` (Eq. `(1)`).
* `Papers.arxiv_2606_02116.retractionModel`, `Papers.arxiv_2606_02116.fiberScale`,
  `Papers.arxiv_2606_02116.feasibleComponent`, `Papers.arxiv_2606_02116.feasibleDomain`, and
  `Papers.arxiv_2606_02116.retractionObjective`: the retraction regression model
  `c_{R, (x, v)}(t) = R(x, t v)`, open feasible domain `V = ⋂_{i=1}^m V_{y_i}`, and objective
  `ℱ_R : V → [0, ∞)` (Eq. `(3)`).
* `Papers.arxiv_2606_02116.prop_well_posed`: Proposition 3.1,
  establishing openness of `V`, well-posedness of `ℱ_R` on `V`, non-negativity, and zero-residual
  characterization.
* `Papers.arxiv_2606_02116.summandResidualVec`, `Papers.arxiv_2606_02116.summandObjective`,
  `Papers.arxiv_2606_02116.mfderiv_summandObjective`, and
  `Papers.arxiv_2606_02116.sasakiGradient_retractionObjective`: Equations `(4)`, `(5)`, and
  `(6)`, expressing the Sasaki-metric gradient
  `grad ℱ_R(x, v) = ∑_{i=1}^m (dh_i)_{(x, v)}^*(h_i(x, v))`
  and its specialization to geodesic regression via `(d log_y)_z^*(log_y(z)) = -log_z(y)`.
* `Papers.arxiv_2606_02116.theorem_retraction_tangent_bundle`,
  `Papers.arxiv_2606_02116.theorem_retraction_tangent_bundle_iff`, and
  `theorem_retraction_tangent_bundle_counterexample`: Theorem 3.2, formalizing the induced
  retraction `ℛ` on `TM`
  under initial covariant stationarity of `𝒯`, the exact necessary and sufficient condition, and
  the sharpness counterexample on `M = ℝ`.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Set
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2606_02116

/-! ### 1. Regression data sets and geodesic vs. retraction models -/

/-- A finite regression data set `𝒟 = {(t_1, y_1), ..., (t_m, y_m)} ⊂ ℝ × M`. -/
structure RegressionDataSet (M : Type*) where
  /-- Number of observations `m`. -/
  m : ℕ
  /-- Predictor time points `t_i ∈ ℝ`. -/
  t : Fin m → ℝ
  /-- Manifold-valued observations `y_i ∈ M`. -/
  y : Fin m → M

section GeodesicModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Geodesic regression model `c_{exp, (x, v)}(t) = exp_x(t v)` parametrized by `(x, v) ∈ TM`. -/
def geodesicModel [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (z : TangentBundle I M) (t : ℝ) : M :=
  TauCeti.Manifold.riemannianExp I M z.proj (t • z.2)

end GeodesicModel

section ModelsAndWellPosedness

/-- Geodesic regression sum-of-squares objective (Eq. `(1)`):
`ℱ_{exp}(x, v) = (1 / 2) ∑_{i=1}^m dist(y_i, exp_x(t_i v))^2`. -/
def geodesicObjective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (D : RegressionDataSet M) (z : TangentBundle I M) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin D.m, dist (D.y i) (geodesicModel I z (D.t i)) ^ 2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Fiberwise scalar multiplication `l_t : TM → TM, (x, v) ↦ (x, t v)`. -/
def fiberScale (t : ℝ) (z : TangentBundle I M) : TangentBundle I M :=
  TotalSpace.mk' E z.proj (t • z.2)

/-- Retraction-based regression model `c_{R, (x, v)}(t) = R(x, t v)` parametrized by
`(x, v) ∈ TM`. -/
def retractionModel (R : TangentBundle I M → M) (z : TangentBundle I M) (t : ℝ) : M :=
  R (fiberScale I t z)

/-- Feasible component `V_{y_i} = {z ∈ TM | l_{t_i}(z) ∈ U ∧ R(l_{t_i}(z)) ∈ D_{y_i}}` for the
`i`-th observation `(t_i, y_i)`. -/
def feasibleComponent (R : TangentBundle I M → M) (U : Set (TangentBundle I M))
    (D : RegressionDataSet M) (chartD : Fin D.m → Set M) (i : Fin D.m) :
    Set (TangentBundle I M) :=
  {z : TangentBundle I M | fiberScale I (D.t i) z ∈ U ∧ R (fiberScale I (D.t i) z) ∈ chartD i}

/-- Joint feasible optimization domain `V = ⋂_{i=1}^m V_{y_i} ⊆ TM` (Proposition 3.1). -/
def feasibleDomain (R : TangentBundle I M → M) (U : Set (TangentBundle I M))
    (D : RegressionDataSet M) (chartD : Fin D.m → Set M) :
    Set (TangentBundle I M) :=
  ⋂ i : Fin D.m, feasibleComponent I R U D chartD i

/-- Retraction-induced sum-of-squares objective (Eq. `(3)`):
`ℱ_R(x, v) = (1 / 2) ∑_{i=1}^m dist^R_{y_i}(c_{R, (x, v)}(t_i))^2`. -/
def retractionObjective [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (R : TangentBundle I M → M) (D : RegressionDataSet M)
    (chartU : ∀ i : Fin D.m, Set (TangentSpace I (D.y i)))
    (z : TangentBundle I M) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin D.m,
    RiemannianGeometry.retractionDist (I := I) R (D.y i) (chartU i)
      (retractionModel I R z (D.t i)) ^ 2

variable {I}

/-- Smoothness of fiberwise scaling `l_t : TM → TM` on a `C^2` manifold. -/
theorem contMDiff_fiberScale [IsManifold I 2 M] (t : ℝ) :
    ContMDiff I.tangent I.tangent 1 (fiberScale I (M := M) t) := by
  have _ : IsManifold I 1 M := IsManifold.of_le one_le_two
  intro z₀
  let e := trivializationAt E (TangentSpace I) z₀.proj
  have hz₀_base : z₀.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' z₀.proj
  have hz₀_src : z₀ ∈ e.source := e.mem_source.mpr hz₀_base
  have hproj : ContMDiffAt I.tangent I 1 (fun z : TangentBundle I M ↦ (fiberScale I t z).proj) z₀ :=
    contMDiffAt_proj (TangentSpace I)
  have he_src : fiberScale I (M := M) t z₀ ∈ e.source := e.mem_source.mpr hz₀_base
  have htriv : ContMDiffAt I.tangent 𝓘(ℝ, E) 1
      (fun z : TangentBundle I M ↦ (e (fiberScale I t z)).2) z₀ := by
    have hsnd : ContMDiffAt I.tangent 𝓘(ℝ, E) 1
        (fun z : TangentBundle I M ↦ t • (e z).2) z₀ :=
      (contMDiffAt_const (I := I.tangent) (I' := 𝓘(ℝ, ℝ)) (c := t)).smul
        (contMDiffAt_snd.comp z₀ (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hz₀_src)))
    refine hsnd.congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hz₀_src] with z hz
    have hbase : z.proj ∈ e.baseSet := e.mem_source.mp hz
    have hlin := e.linear ℝ hbase
    simpa [fiberScale, TotalSpace.mk'] using hlin.map_smul t z.2
  exact (e.contMDiffAt_iff he_src).mpr ⟨hproj, htriv⟩

/-- Continuity of fiberwise scaling `l_t : TM → TM`. -/
theorem continuous_fiberScale [IsManifold I 2 M] (t : ℝ) :
    Continuous (fiberScale I (M := M) t) :=
  (contMDiff_fiberScale (I := I) (M := M) t).continuous

/-- Each feasible component `V_{y_i} = (R ∘ l_{t_i})⁻¹(D_{y_i}) ∩ l_{t_i}⁻¹(U)` is open in `TM`. -/
theorem isOpen_feasibleComponent [IsManifold I 2 M]
    {n : WithTop ℕ∞}
    {R : TangentBundle I M → M} {U : Set (TangentBundle I M)}
    (hR : RiemannianGeometry.IsManifoldRetraction n R U)
    (D : RegressionDataSet M)
    {chartU : ∀ i : Fin D.m, Set (TangentSpace I (D.y i))}
    {chartD : Fin D.m → Set M}
    (hcharts : ∀ i : Fin D.m,
      RiemannianGeometry.IsInvertibleRetractionChart n R U (D.y i) (chartU i) (chartD i))
    (i : Fin D.m) :
    IsOpen (feasibleComponent I R U D chartD i) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hcont_l := continuous_fiberScale (I := I) (M := M) (D.t i)
  have hcont_R : ContinuousAt R (fiberScale I (M := M) (D.t i) z) :=
    hR.contMDiffOn.continuousOn.continuousAt (hR.isOpen.mem_nhds hz.1)
  have hcont_comp : ContinuousAt (R ∘ fiberScale I (M := M) (D.t i)) z :=
    hcont_R.comp hcont_l.continuousAt
  exact Filter.inter_mem
    (hcont_l.continuousAt.preimage_mem_nhds (hR.isOpen.mem_nhds hz.1))
    (hcont_comp.preimage_mem_nhds ((hcharts i).isOpen_target.mem_nhds hz.2))

/-- **Openness of the joint feasible domain `V = ⋂_{i=1}^m V_{y_i} ⊆ TM`** (Proposition 3.1). -/
theorem isOpen_feasibleDomain [IsManifold I 2 M]
    {n : WithTop ℕ∞}
    {R : TangentBundle I M → M} {U : Set (TangentBundle I M)}
    (hR : RiemannianGeometry.IsManifoldRetraction n R U)
    (D : RegressionDataSet M)
    {chartU : ∀ i : Fin D.m, Set (TangentSpace I (D.y i))}
    {chartD : Fin D.m → Set M}
    (hcharts : ∀ i : Fin D.m,
      RiemannianGeometry.IsInvertibleRetractionChart n R U (D.y i) (chartU i) (chartD i)) :
    IsOpen (feasibleDomain I R U D chartD) :=
  isOpen_iInter_of_finite fun i ↦ isOpen_feasibleComponent hR D hcharts i

/-- **Proposition 3.1** — *Well-posedness of `ℱ_R` on `V`*:
given a `C^n` retraction `R : U → M` (`1 ≤ n`) and invertible retraction charts
`R_{y_i} : U_{y_i} → D_{y_i}` around every observation `y_i`, the joint feasible domain
`V = ⋂_{i=1}^m V_{y_i}` is open in `TM`, every model output `c_{R, (x, v)}(t_i)` lies in `D_{y_i}`
for `(x, v) ∈ V`, and `ℱ_R(x, v) ≥ 0` with `ℱ_R(x, v) = 0` if and only if
`c_{R, (x, v)}(t_i) = y_i` for every `i`. -/
theorem prop_well_posed [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsManifold I 2 M]
    {n : WithTop ℕ∞}
    {R : TangentBundle I M → M} {U : Set (TangentBundle I M)}
    (hR : RiemannianGeometry.IsManifoldRetraction n R U)
    (D : RegressionDataSet M)
    {chartU : ∀ i : Fin D.m, Set (TangentSpace I (D.y i))}
    {chartD : Fin D.m → Set M}
    (hcharts : ∀ i : Fin D.m,
      RiemannianGeometry.IsInvertibleRetractionChart n R U (D.y i) (chartU i) (chartD i)) :
    IsOpen (feasibleDomain I R U D chartD) ∧
      (∀ z ∈ feasibleDomain I R U D chartD,
        (∀ i : Fin D.m, retractionModel I R z (D.t i) ∈ chartD i) ∧
        0 ≤ retractionObjective I R D chartU z ∧
        (retractionObjective I R D chartU z = 0 ↔
          ∀ i : Fin D.m, retractionModel I R z (D.t i) = D.y i)) := by
  refine ⟨isOpen_feasibleDomain hR D hcharts, fun z hz ↦ ?_⟩
  have hmem : ∀ i : Fin D.m, retractionModel I R z (D.t i) ∈ chartD i := by
    intro i
    exact (mem_iInter.mp hz i).2
  refine ⟨hmem, ?_, ?_⟩
  · unfold retractionObjective
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  · unfold retractionObjective
    rw [mul_eq_zero, or_iff_right (by norm_num),
      Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
    simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · exact ((hcharts i).retractionDist_eq_zero_iff (hR.apply_zero (D.y i)) (hmem i)).mp (h i)
    · exact ((hcharts i).retractionDist_eq_zero_iff (hR.apply_zero (D.y i)) (hmem i)).mpr (h i)

end ModelsAndWellPosedness

/-! ### 2. Differential and Sasaki-metric gradient of `ℱ_R` (Equations `(4)`, `(5)`, `(6)`) -/

section ObjectiveGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Auxiliary residual vector map
`h_i : V_{y_i} → T_{y_i} M, (x, v) ↦ R_{y_i}^{-1}(R(l_{t_i}(x, v)))` (Eq. `(4)`). -/
def summandResidualVec (R : TangentBundle I M → M) (D : RegressionDataSet M)
    (chartU : ∀ i : Fin D.m, Set (TangentSpace I (D.y i))) (i : Fin D.m)
    (z : TangentBundle I M) : TangentSpace I (D.y i) :=
  RiemannianGeometry.retractionInv (I := I) R (D.y i) (chartU i)
    (retractionModel I R z (D.t i))

/-- Auxiliary squared-distance summand
`f_i : V_{y_i} → [0, ∞), (x, v) ↦ dist^R_{y_i}(R(l_{t_i}(x, v)))^2` (Eq. `(4)`). -/
def summandObjective (R : TangentBundle I M → M) (D : RegressionDataSet M)
    (chartU : ∀ i : Fin D.m, Set (TangentSpace I (D.y i))) (i : Fin D.m)
    (z : TangentBundle I M) : ℝ :=
  RiemannianGeometry.retractionDist (I := I) R (D.y i) (chartU i)
    (retractionModel I R z (D.t i)) ^ 2

variable {I}

theorem summandObjective_eq_inner (R : TangentBundle I M → M) (D : RegressionDataSet M)
    (chartU : ∀ i : Fin D.m, Set (TangentSpace I (D.y i))) (i : Fin D.m)
    (z : TangentBundle I M) :
    summandObjective I R D chartU i z =
      inner ℝ (summandResidualVec I R D chartU i z) (summandResidualVec I R D chartU i z) := by
  rw [summandObjective, RiemannianGeometry.retractionDist_apply]
  exact (real_inner_self_eq_norm_sq _).symm

theorem retractionObjective_eq_half_sum (R : TangentBundle I M → M) (D : RegressionDataSet M)
    (chartU : ∀ i : Fin D.m, Set (TangentSpace I (D.y i)))
    (z : TangentBundle I M) :
    retractionObjective I R D chartU z =
      (1 / 2 : ℝ) * ∑ i : Fin D.m, summandObjective I R D chartU i z := by
  unfold retractionObjective summandObjective
  rfl

variable [IsManifold I 2 M]

/-- Differentiability of the residual vector map `h_i` at every point `z ∈ V_{y_i}`. -/
theorem mdifferentiableAt_summandResidualVec
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {R : TangentBundle I M → M} {U : Set (TangentBundle I M)}
    (hR : RiemannianGeometry.IsManifoldRetraction n R U)
    (D : RegressionDataSet M)
    {chartU : ∀ i : Fin D.m, Set (TangentSpace I (D.y i))}
    {chartD : Fin D.m → Set M}
    (hcharts : ∀ i : Fin D.m,
      RiemannianGeometry.IsInvertibleRetractionChart n R U (D.y i) (chartU i) (chartD i))
    (i : Fin D.m) {z : TangentBundle I M}
    (hz : z ∈ feasibleComponent I R U D chartD i) :
    MDifferentiableAt I.tangent 𝓘(ℝ, TangentSpace I (D.y i))
      (summandResidualVec I R D chartU i) z := by
  have _ : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hl_cd : ContMDiffAt I.tangent I.tangent 1 (fiberScale I (M := M) (D.t i)) z :=
    (contMDiff_fiberScale (I := I) (M := M) (D.t i)).contMDiffAt
  have hR_cd : ContMDiffAt I.tangent I 1 R (fiberScale I (M := M) (D.t i) z) :=
    (hR.contMDiffOn.of_le hn).contMDiffAt (hR.isOpen.mem_nhds hz.1)
  have hcast_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I (D.y i)) 1
      (fun u : E ↦ (tangentSpaceCastModel I (D.y i)).symm u) :=
    ((tangentSpaceCastModel I (D.y i)).symm.toContinuousLinearMap.contDiff
      (𝕜 := ℝ)).contMDiff.of_le le_top
  have hinv_eq : RiemannianGeometry.retractionInv (I := I) R (D.y i) (chartU i) =
      (fun u : E ↦ (tangentSpaceCastModel I (D.y i)).symm u) ∘
        (fun y : M ↦ tangentSpaceCastModel I (D.y i)
          (RiemannianGeometry.retractionInv (I := I) R (D.y i) (chartU i) y)) := by
    ext y
    exact ((tangentSpaceCastModel I (D.y i)).symm_apply_apply _).symm
  have hinv_on : ContMDiffOn I 𝓘(ℝ, TangentSpace I (D.y i)) 1
      (RiemannianGeometry.retractionInv (I := I) R (D.y i) (chartU i)) (chartD i) := by
    rw [hinv_eq]
    exact hcast_cd.comp_contMDiffOn ((hcharts i).contMDiffOn_retractionInv.of_le hn)
  have hinv_cd : ContMDiffAt I 𝓘(ℝ, TangentSpace I (D.y i)) 1
      (RiemannianGeometry.retractionInv (I := I) R (D.y i) (chartU i))
      (retractionModel I R z (D.t i)) :=
    hinv_on.contMDiffAt ((hcharts i).isOpen_target.mem_nhds hz.2)
  have hcomp : ContMDiffAt I.tangent 𝓘(ℝ, TangentSpace I (D.y i)) 1
      (summandResidualVec I R D chartU i) z :=
    hinv_cd.comp z (hR_cd.comp z hl_cd)
  exact hcomp.mdifferentiableAt one_ne_zero

/-- **Equation `(5)`**:
for every `z ∈ V_{y_i}` and `δ ∈ T_z TM`,
`(df_i)_z(δ) = 2 g_{y_i}((dh_i)_z(δ), h_i(z))`. -/
theorem mfderiv_summandObjective [I.Boundaryless]
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {R : TangentBundle I M → M} {U : Set (TangentBundle I M)}
    (hR : RiemannianGeometry.IsManifoldRetraction n R U)
    (D : RegressionDataSet M)
    {chartU : ∀ i : Fin D.m, Set (TangentSpace I (D.y i))}
    {chartD : Fin D.m → Set M}
    (hcharts : ∀ i : Fin D.m,
      RiemannianGeometry.IsInvertibleRetractionChart n R U (D.y i) (chartU i) (chartD i))
    (i : Fin D.m) {z : TangentBundle I M}
    (hz : z ∈ feasibleComponent I R U D chartD i)
    (δ : TangentSpace I.tangent z) :
    (mfderiv I.tangent 𝓘(ℝ, ℝ) (summandObjective I R D chartU i) z) δ =
      2 * inner ℝ
        ((mfderiv I.tangent 𝓘(ℝ, TangentSpace I (D.y i))
          (summandResidualVec I R D chartU i) z) δ)
        (summandResidualVec I R D chartU i z) := by
  have _ : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hh_diff := mdifferentiableAt_summandResidualVec hn hR D hcharts i hz
  have hf_eq : summandObjective I R D chartU i =
      fun w ↦ inner ℝ (summandResidualVec I R D chartU i w)
        (summandResidualVec I R D chartU i w) := by
    ext w
    exact summandObjective_eq_inner R D chartU i w
  let Dh : TangentSpace I.tangent z →L[ℝ] TangentSpace I (D.y i) :=
    mfderiv I.tangent 𝓘(ℝ, TangentSpace I (D.y i)) (summandResidualVec I R D chartU i) z
  let ψ : E × E → TangentSpace I (D.y i) :=
    summandResidualVec I R D chartU i ∘ (extChartAt I.tangent z).symm
  have hψ_fderiv : HasFDerivAt ψ Dh (extChartAt I.tangent z z) := by
    have h1 : HasFDerivWithinAt ψ Dh (range ↑I.tangent) (extChartAt I.tangent z z) :=
      hh_diff.hasMFDerivAt.2
    rw [I.tangent.range_eq_univ] at h1
    exact hasFDerivWithinAt_univ.mp h1
  have hψ0 : ψ (extChartAt I.tangent z z) = summandResidualVec I R D chartU i z := by
    change summandResidualVec I R D chartU i
      ((extChartAt I.tangent z).symm (extChartAt I.tangent z z)) = _
    rw [(extChartAt I.tangent z).left_inv (mem_extChartAt_source (I := I.tangent) z)]
  have hinner_fderiv := hψ_fderiv.inner ℝ hψ_fderiv
  rw [hψ0] at hinner_fderiv
  have hinner_mf : HasMFDerivAt I.tangent 𝓘(ℝ, ℝ)
      (fun w ↦ inner ℝ (summandResidualVec I R D chartU i w)
        (summandResidualVec I R D chartU i w)) z
      ((fderivInnerCLM ℝ
          (summandResidualVec I R D chartU i z, summandResidualVec I R D chartU i z)).comp
        (Dh.prod Dh)) := by
    refine ⟨hh_diff.continuousAt.inner hh_diff.continuousAt, ?_⟩
    rw [I.tangent.range_eq_univ, hasFDerivWithinAt_univ]
    refine hinner_fderiv.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_target (I := I.tangent) z).mem_nhds
      (mem_extChartAt_target (I := I.tangent) z)] with v hv
    rfl
  rw [hf_eq, hinner_mf.mfderiv]
  change fderivInnerCLM ℝ
      (summandResidualVec I R D chartU i z, summandResidualVec I R D chartU i z)
      (Dh δ, Dh δ) = _
  rw [fderivInnerCLM_apply]
  let x₀ : TangentSpace I (D.y i) := summandResidualVec I R D chartU i z
  let v₀ : TangentSpace I (D.y i) := Dh δ
  change inner ℝ x₀ v₀ + inner ℝ v₀ x₀ = 2 * inner ℝ v₀ x₀
  rw [real_inner_comm x₀ v₀]
  ring

/-- Differentiability of each squared-distance summand `f_i` at `z ∈ V_{y_i}`. -/
theorem mdifferentiableAt_summandObjective [I.Boundaryless]
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {R : TangentBundle I M → M} {U : Set (TangentBundle I M)}
    (hR : RiemannianGeometry.IsManifoldRetraction n R U)
    (D : RegressionDataSet M)
    {chartU : ∀ i : Fin D.m, Set (TangentSpace I (D.y i))}
    {chartD : Fin D.m → Set M}
    (hcharts : ∀ i : Fin D.m,
      RiemannianGeometry.IsInvertibleRetractionChart n R U (D.y i) (chartU i) (chartD i))
    (i : Fin D.m) {z : TangentBundle I M}
    (hz : z ∈ feasibleComponent I R U D chartD i) :
    MDifferentiableAt I.tangent 𝓘(ℝ, ℝ) (summandObjective I R D chartU i) z := by
  have hh_diff := mdifferentiableAt_summandResidualVec hn hR D hcharts i hz
  have hf_eq : summandObjective I R D chartU i =
      fun w ↦ inner ℝ (summandResidualVec I R D chartU i w)
        (summandResidualVec I R D chartU i w) := by
    ext w
    exact summandObjective_eq_inner R D chartU i w
  rw [hf_eq]
  let Dh : TangentSpace I.tangent z →L[ℝ] TangentSpace I (D.y i) :=
    mfderiv I.tangent 𝓘(ℝ, TangentSpace I (D.y i)) (summandResidualVec I R D chartU i) z
  let ψ : E × E → TangentSpace I (D.y i) :=
    summandResidualVec I R D chartU i ∘ (extChartAt I.tangent z).symm
  have hψ_fderiv : HasFDerivAt ψ Dh (extChartAt I.tangent z z) := by
    have h1 : HasFDerivWithinAt ψ Dh (range ↑I.tangent) (extChartAt I.tangent z z) :=
      hh_diff.hasMFDerivAt.2
    rw [I.tangent.range_eq_univ] at h1
    exact hasFDerivWithinAt_univ.mp h1
  have hinner_fderiv := hψ_fderiv.inner ℝ hψ_fderiv
  have hinner_mf : HasMFDerivAt I.tangent 𝓘(ℝ, ℝ)
      (fun w ↦ inner ℝ (summandResidualVec I R D chartU i w)
        (summandResidualVec I R D chartU i w)) z
      ((fderivInnerCLM ℝ (ψ (extChartAt I.tangent z z), ψ (extChartAt I.tangent z z))).comp
        (Dh.prod Dh)) := by
    refine ⟨hh_diff.continuousAt.inner hh_diff.continuousAt, ?_⟩
    rw [I.tangent.range_eq_univ, hasFDerivWithinAt_univ]
    refine hinner_fderiv.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_target (I := I.tangent) z).mem_nhds
      (mem_extChartAt_target (I := I.tangent) z)] with v hv
    rfl
  exact hinner_mf.mdifferentiableAt

end ObjectiveGradient

section SasakiGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Equation `(6)`**:
with respect to the Sasaki Riemannian metric `g^S` (`sasakiRiemannianBundle ∞`) on `TM`, the
Riemannian gradient of the retraction regression objective `ℱ_R` at every feasible point
`(x, v) ∈ V` is `grad ℱ_R(x, v) = ∑_{i=1}^m (dh_i)_{(x, v)}^*(h_i(x, v))`. -/
theorem sasakiGradient_retractionObjective [I.Boundaryless]
    [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {R : TangentBundle I M → M} {U : Set (TangentBundle I M)}
    (hR : RiemannianGeometry.IsManifoldRetraction n R U)
    (D : RegressionDataSet M)
    {chartU : ∀ i : Fin D.m, Set (TangentSpace I (D.y i))}
    {chartD : Fin D.m → Set M}
    (hcharts : ∀ i : Fin D.m,
      RiemannianGeometry.IsInvertibleRetractionChart n R U (D.y i) (chartU i) (chartD i))
    {z : TangentBundle I M} (hz : z ∈ feasibleDomain I R U D chartD) :
    have : RiemannianBundle (TangentSpace I.tangent : TangentBundle I M → Type _) :=
      have _ : IsManifold I ((0 : ℕ∞ω) + 2) M := IsManifold.of_le (n := 2) (by simp)
      have _ : IsContMDiffRiemannianBundle I ((0 : ℕ∞ω) + 1) E (TangentSpace I : M → Type _) :=
        IsContMDiffRiemannianBundle.of_le (n := 1) (by simp)
      RiemannianGeometry.sasakiRiemannianBundle (I := I) (M := M) (0 : ℕ∞ω)
    TauCeti.Manifold.mgradient I.tangent (retractionObjective I R D chartU) z =
      ∑ i : Fin D.m,
        (mfderiv I.tangent 𝓘(ℝ, TangentSpace I (D.y i))
          (summandResidualVec I R D chartU i) z).adjoint
          (summandResidualVec I R D chartU i z) := by
  intro hRiem
  have _ : IsManifold I 1 M := IsManifold.of_le (n := 2) (by simp)
  have hdiff_i : ∀ i : Fin D.m,
      MDifferentiableAt I.tangent 𝓘(ℝ, ℝ) (summandObjective I R D chartU i) z :=
    fun i ↦ mdifferentiableAt_summandObjective hn hR D hcharts i (mem_iInter.mp hz i)
  have hfun : retractionObjective I R D chartU =
      (1 / 2 : ℝ) • fun w ↦ ∑ i : Fin D.m, summandObjective I R D chartU i w := by
    ext w
    exact retractionObjective_eq_half_sum R D chartU w
  apply ext_inner_right ℝ
  intro δ
  rw [TauCeti.Manifold.inner_mgradient δ, hfun,
    TauCeti.mvfderiv_const_smul_field, TauCeti.mvfderiv_fun_sum (fun i _ ↦ hdiff_i i)]
  have hlhs :
      (((1 / 2 : ℝ) • ∑ i : Fin D.m, mvfderiv I.tangent (summandObjective I R D chartU i) z) δ) =
        (1 / 2 : ℝ) * ∑ i : Fin D.m,
          mvfderiv I.tangent (summandObjective I R D chartU i) z δ := by
    rw [smul_apply, sum_apply, smul_eq_mul]
  rw [hlhs, Finset.mul_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let v : TangentSpace I (D.y i) :=
    (mfderiv I.tangent 𝓘(ℝ, TangentSpace I (D.y i))
      (summandResidualVec I R D chartU i) z) δ
  have hadj : inner ℝ
      ((mfderiv I.tangent 𝓘(ℝ, TangentSpace I (D.y i))
        (summandResidualVec I R D chartU i) z).adjoint
        (summandResidualVec I R D chartU i z)) δ =
      inner ℝ (summandResidualVec I R D chartU i z) v :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  have hterm : (mfderiv I.tangent 𝓘(ℝ, ℝ) (summandObjective I R D chartU i) z) δ =
      2 * inner ℝ v (summandResidualVec I R D chartU i z) :=
    mfderiv_summandObjective hn hR D hcharts i (mem_iInter.mp hz i) δ
  have hcomm : inner ℝ (summandResidualVec I R D chartU i z) v =
      inner ℝ v (summandResidualVec I R D chartU i z) :=
    real_inner_comm _ _
  have hlhs_i : mvfderiv I.tangent (summandObjective I R D chartU i) z δ =
      (mfderiv I.tangent 𝓘(ℝ, ℝ) (summandObjective I R D chartU i) z) δ :=
    mvfderiv_apply_eq_mfderiv_apply _ _ _
  have h1 : (1 / 2 : ℝ) * mvfderiv I.tangent (summandObjective I R D chartU i) z δ =
      (1 / 2 : ℝ) * (2 * inner ℝ v (summandResidualVec I R D chartU i z)) :=
    congrArg (fun x : ℝ ↦ (1 / 2 : ℝ) * x) (hlhs_i.trans hterm)
  have h2 : (1 / 2 : ℝ) * (2 * inner ℝ v (summandResidualVec I R D chartU i z)) =
      inner ℝ (summandResidualVec I R D chartU i z) v := by
    rw [hcomm]
    ring
  exact h1.trans (h2.trans hadj.symm)

end SasakiGradient

section GeodesicSpecialization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Specialization to geodesic regression (`R = exp`, Section 3, p. 6)**:
using `(d log_y)_z^*(log_y(z)) = -log_z(y)`, the `i`-th summand of the geodesic regression gradient
satisfies `g^S_z((dh_i)_z^*(h_i(z)), δ) = g_{z_i}(-log_{z_i}(y_i), d(c_{exp, ·}(t_i))_z(δ))`,
matching Fletcher's geodesic regression gradient formula. -/
theorem exponential_adjoint_specialization
    [I.Boundaryless] [T2Space M]
    [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (D : RegressionDataSet M)
    {chartU : ∀ i : Fin D.m, Set (TangentSpace I (D.y i))}
    (hnorm : ∀ i : Fin D.m,
      TauCeti.Manifold.IsNormalDomain I M (D.y i) (chartU i))
    (z : TangentBundle I M) (i : Fin D.m)
    (hexp : D.t i • z.2 ∈ TauCeti.Manifold.expDomain I M z.proj)
    {v : TangentSpace I (D.y i)} (hv : v ∈ chartU i)
    (hmodel : geodesicModel I z (D.t i) = TauCeti.Manifold.riemannianExp I M (D.y i) v)
    {Uz : Set (TangentSpace I (TauCeti.Manifold.riemannianExp I M (D.y i) v))}
    (hnorm_z : TauCeti.Manifold.IsNormalDomain I M
      (TauCeti.Manifold.riemannianExp I M (D.y i) v) Uz)
    (hrev : -mfderiv 𝓘(ℝ, TangentSpace I (D.y i)) I
      (TauCeti.Manifold.riemannianExp I M (D.y i)) v v ∈ Uz)
    (δ : TangentSpace I.tangent z) :
    have : RiemannianBundle (TangentSpace I.tangent : TangentBundle I M → Type _) :=
      have _ : IsManifold I ((0 : ℕ∞ω) + 2) M := IsManifold.of_le (n := ∞) (by simp)
      have _ : IsContMDiffRiemannianBundle I ((0 : ℕ∞ω) + 1) E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      RiemannianGeometry.sasakiRiemannianBundle (I := I) (M := M) (0 : ℕ∞ω)
    inner ℝ
        ((mfderiv I.tangent 𝓘(ℝ, TangentSpace I (D.y i))
          (summandResidualVec I
            (fun w : TangentBundle I M ↦ TauCeti.Manifold.riemannianExp I M w.proj w.2)
            D chartU i) z).adjoint
          (summandResidualVec I
            (fun w : TangentBundle I M ↦ TauCeti.Manifold.riemannianExp I M w.proj w.2)
            D chartU i z)) δ =
      inner ℝ
        (-TauCeti.Manifold.riemannianLog I M
          (TauCeti.Manifold.riemannianExp I M (D.y i) v) Uz (D.y i))
        ((mfderiv I.tangent I (fun w ↦ geodesicModel I w (D.t i)) z) δ) := by
  intro hRiem
  have _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let Rexp : TangentBundle I M → M := fun w ↦ TauCeti.Manifold.riemannianExp I M w.proj w.2
  have hl_cd : ContMDiffAt I.tangent I.tangent 1 (fiberScale I (M := M) (D.t i)) z :=
    (contMDiff_fiberScale (I := I) (M := M) (D.t i)).contMDiffAt
  have hexp_cd : ContMDiffAt I.tangent I 1 Rexp (fiberScale I (M := M) (D.t i) z) :=
    ((TauCeti.Manifold.contMDiffOn_riemannianExp_tangentBundle (I := I) (M := M)).of_le
      (by simp)).contMDiffAt
      ((TauCeti.Manifold.isOpen_setOfPred_mem_expDomain (I := I) (M := M)).mem_nhds hexp)
  have hmodel_diff : MDifferentiableAt I.tangent I (fun w ↦ geodesicModel I w (D.t i)) z :=
    (hexp_cd.comp z hl_cd).mdifferentiableAt one_ne_zero
  have hh_eq : summandResidualVec I Rexp D chartU i =
      (TauCeti.Manifold.riemannianLog I M (D.y i) (chartU i)) ∘
        (fun w ↦ geodesicModel I w (D.t i)) := by
    ext w
    dsimp only [summandResidualVec, Rexp, Function.comp_apply]
    rw [RiemannianGeometry.retractionInv_def, TauCeti.Manifold.riemannianLog_def]
    rfl
  have hlog_cd : ContMDiffAt I 𝓘(ℝ, TangentSpace I (D.y i)) ∞
      (TauCeti.Manifold.riemannianLog I M (D.y i) (chartU i))
      (geodesicModel I z (D.t i)) := by
    rw [hmodel]
    exact (hnorm i).contMDiffOn_riemannianLog.contMDiffAt
      ((hnorm i).isOpen_image.mem_nhds (mem_image_of_mem _ hv))
  have hlog_diff := hlog_cd.mdifferentiableAt (by simp)
  have hadj : inner ℝ
      ((mfderiv I.tangent 𝓘(ℝ, TangentSpace I (D.y i))
        (summandResidualVec I Rexp D chartU i) z).adjoint
        (summandResidualVec I Rexp D chartU i z)) δ =
      inner ℝ (summandResidualVec I Rexp D chartU i z)
        ((mfderiv I.tangent 𝓘(ℝ, TangentSpace I (D.y i))
          (summandResidualVec I Rexp D chartU i) z) δ) :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  refine hadj.trans ?_
  rw [hh_eq, mfderiv_comp z hlog_diff hmodel_diff, ContinuousLinearMap.comp_apply,
    Function.comp_apply]
  have hrad := RiemannianGeometry.inner_riemannianLog_mfderiv_riemannianLog
    (hnorm i) hv hnorm_z hrev
    ((mfderiv I.tangent I (fun w ↦ geodesicModel I w (D.t i)) z) δ)
  rw [hmodel]
  exact hrad

end GeodesicSpecialization

/-! ### 3. Retraction on the second tangent bundle `T^2 M → TM` (Theorem 3.2) -/

section TangentBundleRetraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- **Theorem 3.2** — *Induced retraction on `TM`*:
given a `C^n` retraction `R : U → M` (`1 ≤ n`), a locally `C^n` covariant derivative `∇` with
connector `K`, and a `C^n` initially parallel vector transport `𝒯` associated with `R`,
`ℛ_{(x, v)}(ξ) = (R_x(ξ^hor), 𝒯_{x, ξ^hor}(v + ξ^ver))` is a `C^n` retraction on `TM` with
open domain `(dπ_M)⁻¹(U)`. -/
theorem theorem_retraction_tangent_bundle [I.Boundaryless]
    {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {n : ℕ∞ω} [IsManifold I (n + 2) M]
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E n cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    (hn : 1 ≤ n)
    {R : TangentBundle I M → M} {U : Set (TangentBundle I M)}
    (hR : RiemannianGeometry.IsManifoldRetraction n R U)
    {T : ∀ (x : M) (η : TangentSpace I x),
      TangentSpace I x →L[ℝ] TangentSpace I (R (TotalSpace.mk' E x η : TangentBundle I M))}
    (hT : RiemannianGeometry.IsVectorTransport n R U T)
    (hpar : RiemannianGeometry.IsInitiallyParallelTransport cov R T) :
    RiemannianGeometry.IsManifoldRetraction n
      (fun w : TangentBundle I.tangent (TangentBundle I M) ↦
        RiemannianGeometry.tangentBundleRetraction cov R T w.proj w.2)
      {w : TangentBundle I.tangent (TangentBundle I M) |
        TotalSpace.mk' E w.proj.proj (RiemannianGeometry.horizontalProj w.proj w.2) ∈ U} :=
  (RiemannianGeometry.isManifoldRetraction_tangentBundleRetraction_iff
    hcov hn hR hT).mpr hpar

/-- **Theorem 3.2 for the Levi-Civita connection**: on a `C^m` Riemannian manifold `(M, g)`
with `C^k` metric (`n + 2 ≤ m`, `n + 1 ≤ k`), lifting a `C^n` retraction `R` along any `C^n`
initially parallel vector transport `𝒯` yields a `C^n` retraction `ℛ` on `TM`. -/
theorem theorem_retraction_tangent_bundle_leviCivita [I.Boundaryless]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {n m k : ℕ∞ω} [IsManifold I m M] [IsManifold I (n + 2) M]
    [IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I k E (TangentSpace I : M → Type _)]
    (hm : n + 2 ≤ m) (hk : n + 1 ≤ k) (hn : 1 ≤ n)
    {R : TangentBundle I M → M} {U : Set (TangentBundle I M)}
    (hR : RiemannianGeometry.IsManifoldRetraction n R U)
    {T : ∀ (x : M) (η : TangentSpace I x),
      TangentSpace I x →L[ℝ] TangentSpace I (R (TotalSpace.mk' E x η : TangentBundle I M))}
    (hT : RiemannianGeometry.IsVectorTransport n R U T)
    (hpar : RiemannianGeometry.IsInitiallyParallelTransport (leviCivitaConnection I M) R T) :
    RiemannianGeometry.IsManifoldRetraction n
      (fun w : TangentBundle I.tangent (TangentBundle I M) ↦
        RiemannianGeometry.tangentBundleRetraction
          (leviCivitaConnection I M) R T w.proj w.2)
      {w : TangentBundle I.tangent (TangentBundle I M) |
        TotalSpace.mk' E w.proj.proj (RiemannianGeometry.horizontalProj w.proj w.2) ∈ U} :=
  theorem_retraction_tangent_bundle
    (fun x ↦ _root_.CovariantDerivative.contMDiffCovariantDerivativeOn_leviCivitaConnection
      (I := I) (M := M) (trivializationAt E (TangentSpace I) x).open_baseSet hm hk)
    hn hR hT hpar

/-- **Exact necessary and sufficient condition for Theorem 3.2**:
`ℛ_{(x, v)}(ξ) = (R_x(ξ^hor), 𝒯_{x, ξ^hor}(v + ξ^ver))` is a `C^n` retraction on `TM` if and only if
the vector transport `𝒯` is initially parallel with respect to `∇`. -/
theorem theorem_retraction_tangent_bundle_iff [I.Boundaryless]
    {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {n : ℕ∞ω} [IsManifold I (n + 2) M]
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E n cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    (hn : 1 ≤ n)
    {R : TangentBundle I M → M} {U : Set (TangentBundle I M)}
    (hR : RiemannianGeometry.IsManifoldRetraction n R U)
    {T : ∀ (x : M) (η : TangentSpace I x),
      TangentSpace I x →L[ℝ] TangentSpace I (R (TotalSpace.mk' E x η : TangentBundle I M))}
    (hT : RiemannianGeometry.IsVectorTransport n R U T) :
    RiemannianGeometry.IsManifoldRetraction n
      (fun w : TangentBundle I.tangent (TangentBundle I M) ↦
        RiemannianGeometry.tangentBundleRetraction cov R T w.proj w.2)
      {w : TangentBundle I.tangent (TangentBundle I M) |
        TotalSpace.mk' E w.proj.proj (RiemannianGeometry.horizontalProj w.proj w.2) ∈ U} ↔
      RiemannianGeometry.IsInitiallyParallelTransport cov R T :=
  RiemannianGeometry.isManifoldRetraction_tangentBundleRetraction_iff hcov hn hR hT

/-- **Sharpness counterexample to Theorem 3.2 without initial covariant stationarity**:
on `M = ℝ` with the flat Levi-Civita connection, addition retraction `R_x(η) = x + η`, and
smooth vector transport `𝒯_{x, η}(ξ) = (1 + η)ξ`, `R` is a smooth global retraction and `𝒯` is a
smooth global vector transport for `R`, yet at `(x, v) = (0, 1)` and horizontal tangent vector
`ξ = (1, 0)`, `K_{(0, 1)}((dℛ_{(0, 1)})_{(0, 0)}(1, 0)) ≠ K_{(0, 1)}(1, 0)`. -/
theorem theorem_retraction_tangent_bundle_counterexample :
    RiemannianGeometry.IsManifoldRetraction ⊤ RiemannianGeometry.oneDimAddRetraction Set.univ ∧
      RiemannianGeometry.IsVectorTransport ⊤
        RiemannianGeometry.oneDimAddRetraction Set.univ
        RiemannianGeometry.oneDimScalingTransport ∧
      RiemannianGeometry.connectionConnector
        (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ)
        RiemannianGeometry.oneDimBaseTangent
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent
          (fun w : ℝ × ℝ ↦ RiemannianGeometry.tangentBundleRetraction
            (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ)
            RiemannianGeometry.oneDimAddRetraction
            RiemannianGeometry.oneDimScalingTransport
            RiemannianGeometry.oneDimBaseTangent
            ((tangentSpaceCastModel
              𝓘(ℝ, ℝ).tangent RiemannianGeometry.oneDimBaseTangent).symm w)) 0)
          (tangentSpaceCastModel
            𝓘(ℝ, ℝ).tangent RiemannianGeometry.oneDimBaseTangent
            RiemannianGeometry.oneDimHorizTangent)) ≠
      RiemannianGeometry.connectionConnector
        (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ)
        RiemannianGeometry.oneDimBaseTangent
        RiemannianGeometry.oneDimHorizTangent :=
  RiemannianGeometry.tangentBundleRetraction_scaling_counterexample

end TangentBundleRetraction

end Papers.arxiv_2606_02116

end
