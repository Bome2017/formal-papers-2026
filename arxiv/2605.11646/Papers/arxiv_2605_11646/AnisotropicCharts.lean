module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López,
   "Circles-foliated stationary surfaces of the Dirichlet energy", arXiv:2605.11646,
   https://arxiv.org/abs/2605.11646. Original paper copyright © 2026 Rafael López, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2605_11646.AnisotropicCurvature

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Dirichlet CAMC Predicates, Graph Laplacian, Planar Surfaces, and Horizontal Circle Charts

Stationarity predicates (`IsDirichletCAMCOn`, `CyclicFoliation.IsDirichletCAMC`), the exact graph
Laplacian identity (`Λ = 2 Δ u`) for `TauCeti.graphImmersion`, vanishing of the second fundamental
form and Dirichlet anisotropic mean curvature on affine planes (including `horizPlaneFoliation` and
`obliquePlaneFoliation`), and the exact horizontal-circle chart polynomials for both general unit
directions `e = (e₁₁, 0, e₃₃)` and the vertical direction `e₂`.

## Main declarations

- `IsDirichletCAMCOn`, `isDirichletCAMCOn_def`, `isDirichletCAMCOn_iff`,
  `CyclicFoliation.IsDirichletCAMC`, `CyclicFoliation.isDirichletCAMC_def`,
  `CyclicFoliation.isDirichletCAMC_iff`.
- `dirichletAnisotropicMeanCurvature_graphImmersion`,
  `dirichletAnisotropicMeanCurvature_graphImmersion_eq_zero_of_harmonicAt`.
- `secondFundFormMat_eq_zero_of_subset_affineHyperplane`,
  `dirichletAnisotropicMeanCurvatureDir_eq_zero_of_subset_affineHyperplane`,
  `dirichletAnisotropicMeanCurvature_eq_zero_of_subset_affineHyperplane`,
  `isDirichletCAMC_horizPlaneFoliation`, `isDirichletCAMC_obliquePlaneFoliation`,
  `CyclicFoliation.hasDistinctPlanes_of_isDirichletCAMC_ne_zero`.
- `paramSecondDeriv_horizCircleParam_00`, `paramSecondDeriv_horizCircleParam_01`,
  `paramSecondDeriv_horizCircleParam_10`, `paramSecondDeriv_horizCircleParam_11`,
  `horizCircleParam_camc_h2_poly`,
  `horizCircleParam_dirichletAnisotropicMeanCurvature_eq_iff`.

## Source correspondence

Corresponds to `arXiv:2605.11646`, Sections 1 (Equations (1)–(2)), 2, 3, and 4 (Section 4.2).
-/

public section

namespace Papers.arxiv_2605_11646

open Function InnerProductSpace Laplacian Matrix ParametricSurface Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Stationarity Predicates, Graph Laplacian, and Planar Surfaces -/

/-- A parametrized surface `σ : ℝ² → ℝ³` has **constant anisotropic mean curvature `Λ`** (CAMC)
for the Dirichlet energy on `U ⊆ ℝ²` if on `U` it is regular (`normalCross σ p ≠ 0`), non-vertical
(`unitNormal σ p 2 ≠ 0`), and satisfies `dirichletAnisotropicMeanCurvature σ p = Λ`. -/
def IsDirichletCAMCOn (σ : ℝ² → ℝ³) (Λ : ℝ) (U : Set ℝ²) : Prop :=
  ∀ p ∈ U, normalCross σ p ≠ 0 ∧ unitNormal σ p 2 ≠ 0 ∧ dirichletAnisotropicMeanCurvature σ p = Λ

/-- Defining formula for `IsDirichletCAMCOn`. -/
theorem isDirichletCAMCOn_def (σ : ℝ² → ℝ³) (Λ : ℝ) (U : Set ℝ²) :
    IsDirichletCAMCOn σ Λ U =
      ∀ p ∈ U, normalCross σ p ≠ 0 ∧ unitNormal σ p 2 ≠ 0 ∧
        dirichletAnisotropicMeanCurvature σ p = Λ := by rfl

@[simp, grind =] theorem isDirichletCAMCOn_iff (σ : ℝ² → ℝ³) (Λ : ℝ) (U : Set ℝ²) :
    IsDirichletCAMCOn σ Λ U ↔
      ∀ p ∈ U, normalCross σ p ≠ 0 ∧ unitNormal σ p 2 ≠ 0 ∧
        dirichletAnisotropicMeanCurvature σ p = Λ := Iff.rfl

/-- A `CyclicFoliation` is a **CAMC surface of the Dirichlet energy** with constant `Λ` if on every
circle slice `s ∈ F.domain` there is at least one non-vertical point (`ν₃ ≠ 0`) and at every
non-vertical point `(s, θ)` the anisotropic mean curvature equals `Λ`. -/
def CyclicFoliation.IsDirichletCAMC (F : CyclicFoliation) (Λ : ℝ) : Prop :=
  (∀ s ∈ F.domain, ∃ θ : ℝ, unitNormal F.param (toLp 2 ![s, θ]) 2 ≠ 0) ∧
    ∀ s ∈ F.domain, ∀ θ : ℝ, unitNormal F.param (toLp 2 ![s, θ]) 2 ≠ 0 →
      dirichletAnisotropicMeanCurvature F.param (toLp 2 ![s, θ]) = Λ

/-- Defining formula for `CyclicFoliation.IsDirichletCAMC`. -/
theorem CyclicFoliation.isDirichletCAMC_def (F : CyclicFoliation) (Λ : ℝ) :
    F.IsDirichletCAMC Λ =
      ((∀ s ∈ F.domain, ∃ θ : ℝ, unitNormal F.param (toLp 2 ![s, θ]) 2 ≠ 0) ∧
        ∀ s ∈ F.domain, ∀ θ : ℝ, unitNormal F.param (toLp 2 ![s, θ]) 2 ≠ 0 →
          dirichletAnisotropicMeanCurvature F.param (toLp 2 ![s, θ]) = Λ) := by rfl

@[simp, grind =] theorem CyclicFoliation.isDirichletCAMC_iff (F : CyclicFoliation) (Λ : ℝ) :
    F.IsDirichletCAMC Λ ↔
      (∀ s ∈ F.domain, ∃ θ : ℝ, unitNormal F.param (toLp 2 ![s, θ]) 2 ≠ 0) ∧
        ∀ s ∈ F.domain, ∀ θ : ℝ, unitNormal F.param (toLp 2 ![s, θ]) 2 ≠ 0 →
          dirichletAnisotropicMeanCurvature F.param (toLp 2 ![s, θ]) = Λ := Iff.rfl

private lemma graphImmersion_eq_sum (u : ℝ² → ℝ) :
    TauCeti.graphImmersion u = fun q ↦
      q 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        q 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        u q • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  funext q; ext k; fin_cases k
  · simpa using TauCeti.graphImmersion_castSucc (u := u) (x := q) 0
  · simpa using TauCeti.graphImmersion_castSucc (u := u) (x := q) 1
  · simpa using TauCeti.graphImmersion_last (u := u) (x := q)

private lemma contDiffAt_graphImmersion {u : ℝ² → ℝ} {p : ℝ²} (hu : ContDiffAt ℝ 2 u p) :
    ContDiffAt ℝ 2 (TauCeti.graphImmersion u) p := by
  rw [graphImmersion_eq_sum]
  have h0 : ContDiffAt ℝ 2 (fun q : ℝ² ↦ q 0) p :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ 2 (fun q : ℝ² ↦ q 1) p :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff.contDiffAt
  have hc0 : ContDiffAt ℝ 2 (fun _ : ℝ² ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) p :=
    contDiffAt_const
  have hc1 : ContDiffAt ℝ 2 (fun _ : ℝ² ↦ EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) p :=
    contDiffAt_const
  have hc2 : ContDiffAt ℝ 2 (fun _ : ℝ² ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) p :=
    contDiffAt_const
  exact ((h0.smul hc0).add (h1.smul hc1)).add (hu.smul hc2)

private lemma paramSecondDeriv_graphImmersion {u : ℝ² → ℝ} {p : ℝ²} (hu : ContDiffAt ℝ 2 u p)
    (i j : Fin 2) :
    paramSecondDeriv (TauCeti.graphImmersion u) p i j =
      (fderiv ℝ (fderiv ℝ u) p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  have hu_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ u q :=
    (hu.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
  let c₀ : ℝ³ := toLp 2 (Fin.snoc (ofLp (EuclideanSpace.single j (1 : ℝ))) (0 : ℝ))
  let e₂ : ℝ³ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hev : (fun q ↦ paramTangent (TauCeti.graphImmersion u) q j) =ᶠ[𝓝 p] fun q ↦
      c₀ + fderiv ℝ u q (EuclideanSpace.single j 1) • e₂ := by
    filter_upwards [hu_ev] with q hq
    rw [paramTangent_def, TauCeti.fderiv_graphImmersion hq]
    ext k; fin_cases k
    · simp [c₀, e₂, Fin.snoc, Pi.single_apply, eq_comm]
    · simp [c₀, e₂, Fin.snoc, Pi.single_apply, eq_comm]
    · simp [c₀, e₂, Fin.snoc]
  have h1 : HasFDerivAt (fun q : ℝ² ↦ fderiv ℝ u q (EuclideanSpace.single j 1))
      ((fderiv ℝ (fderiv ℝ u) p).flip (EuclideanSpace.single j 1)) p :=
    hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
  have hfd : HasFDerivAt (fun q : ℝ² ↦ c₀ + fderiv ℝ u q (EuclideanSpace.single j 1) • e₂)
      (((fderiv ℝ (fderiv ℝ u) p).flip (EuclideanSpace.single j 1)).smulRight e₂) p := by
    simpa only [zero_add] using (hasFDerivAt_const c₀ p).fun_add (h1.smul_const e₂)
  rw [paramSecondDeriv_def, (hfd.congr_of_eventuallyEq hev).fderiv]
  simp [e₂]

private lemma inner_toLp_fin3 (u v : Fin 3 → ℝ) :
    inner ℝ (toLp 2 u : ℝ³) (toLp 2 v : ℝ³) = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_toLp_fin3 (u : Fin 3 → ℝ) :
    ‖(toLp 2 u : ℝ³)‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- **Graph Laplacian identity (`Λ = 2 Δ u`).** For any `C²` function `u : ℝ² → ℝ`, the Dirichlet
anisotropic mean curvature of `TauCeti.graphImmersion u` at `p` equals twice the Euclidean
Laplacian `Δ u p`. -/
theorem dirichletAnisotropicMeanCurvature_graphImmersion {u : ℝ² → ℝ} {p : ℝ²}
    (hu : ContDiffAt ℝ 2 u p) :
    dirichletAnisotropicMeanCurvature (TauCeti.graphImmersion u) p = 2 * Δ u p := by
  let σ := TauCeti.graphImmersion u
  have hud := hu.differentiableAt (by norm_num)
  let ux := fderiv ℝ u p (EuclideanSpace.single 0 1)
  let uy := fderiv ℝ u p (EuclideanSpace.single 1 1)
  have hX0 : paramTangent σ p 0 = toLp 2 ![1, 0, ux] := by
    rw [paramTangent_def, TauCeti.fderiv_graphImmersion hud]
    ext k; fin_cases k <;> simp [Fin.snoc, ux]
  have hX1 : paramTangent σ p 1 = toLp 2 ![0, 1, uy] := by
    rw [paramTangent_def, TauCeti.fderiv_graphImmersion hud]
    ext k; fin_cases k <;> simp [Fin.snoc, uy]
  have hN : normalCross σ p = toLp 2 ![-ux, -uy, 1] := by
    rw [normalCross_def, hX0, hX1]
    ext k; fin_cases k <;> simp [cross_apply]
  have hnc : normalCross σ p ≠ 0 := fun h ↦ by
    have h2 := congrArg (fun v : ℝ³ ↦ v 2) h; rw [hN] at h2; norm_num at h2
  have hNe : inner ℝ (normalCross σ p) (EuclideanSpace.single 2 1) = 1 := by
    rw [hN]; simp [EuclideanSpace.inner_single_right]
  have hG00 : firstFundForm σ p 0 0 = 1 + ux ^ 2 := by
    rw [firstFundForm_apply, hX0, inner_toLp_fin3]; simp; ring
  have hG01 : firstFundForm σ p 0 1 = ux * uy := by
    rw [firstFundForm_apply, hX0, hX1, inner_toLp_fin3]; simp
  have hG11 : firstFundForm σ p 1 1 = 1 + uy ^ 2 := by
    rw [firstFundForm_apply, hX1, inner_toLp_fin3]; simp; ring
  have hdet : (firstFundForm σ p).det = 1 + ux ^ 2 + uy ^ 2 := by
    rw [Matrix.det_fin_two, (firstFundForm_isSymm σ p).apply 0 1, hG00, hG01, hG11]; ring
  have hz0 : inner ℝ (paramTangent σ p 0) (EuclideanSpace.single 2 1) = ux := by
    rw [hX0]; simp [EuclideanSpace.inner_single_right]
  have hz1 : inner ℝ (paramTangent σ p 1) (EuclideanSpace.single 2 1) = uy := by
    rw [hX1]; simp [EuclideanSpace.inner_single_right]
  have hh : ∀ i j : Fin 2, inner ℝ (paramSecondDeriv σ p i j) (normalCross σ p) =
      fderiv ℝ (fderiv ℝ u) p (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := fun i j ↦ by
    rw [paramSecondDeriv_graphImmersion hu i j, hN, real_inner_smul_left]
    simp [EuclideanSpace.inner_single_left]
  have hlap : Δ u p =
      fderiv ℝ (fderiv ℝ u) p (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        fderiv ℝ (fderiv ℝ u) p (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by
    have hL := congrFun
      (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (f := u)
        (EuclideanSpace.basisFun (Fin 2) ℝ)) p
    rw [hL, Fin.sum_univ_two]
    simp [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
  rw [dirichletAnisotropicMeanCurvature_def,
    dirichletAnisotropicMeanCurvatureDir_eq_iff_poly (contDiffAt_graphImmersion hu) hnc
      (by rw [hNe]; exact one_ne_zero)]
  rw [hNe, hdet, hG00, hG01, hG11, hz0, hz1, hh 0 0, hh 0 1, hh 1 1, hlap]
  ring

/-- Every harmonic graph `TauCeti.graphImmersion u` has vanishing Dirichlet anisotropic mean
curvature. -/
theorem dirichletAnisotropicMeanCurvature_graphImmersion_eq_zero_of_harmonicAt {u : ℝ² → ℝ}
    {p : ℝ²} (hu : HarmonicAt u p) :
    dirichletAnisotropicMeanCurvature (TauCeti.graphImmersion u) p = 0 := by
  rw [dirichletAnisotropicMeanCurvature_graphImmersion hu.1,
    show Δ u p = 0 from hu.2.self_of_nhds, mul_zero]

/-- **Planar second fundamental form vanishes.** If `σ` is `C²` at `p`, regular at `p`, and maps a
neighborhood `U ∈ 𝓝 p` into `TauCeti.affineHyperplane n d` (`‖n‖ = 1`), then
`secondFundFormMat σ p = 0`. -/
theorem secondFundFormMat_eq_zero_of_subset_affineHyperplane {σ : ℝ² → ℝ³} {p : ℝ²}
    {U : Set ℝ²} {n : ℝ³} {d : ℝ} (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0)
    (hU : U ∈ 𝓝 p) (hn : ‖n‖ = 1) (hsub : σ '' U ⊆ TauCeti.affineHyperplane n d) :
    secondFundFormMat σ p = 0 := by
  have hev_const : (fun q ↦ inner ℝ n (σ q)) =ᶠ[𝓝 p] fun _ ↦ d := by
    filter_upwards [hU] with q hq
    exact (TauCeti.mem_affineHyperplane_iff).mp (hsub ⟨q, hq, rfl⟩)
  have hσ_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ σ q :=
    (hσ.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
  have hev_fd : ∀ᶠ q in 𝓝 p, ∀ v : ℝ², inner ℝ n (fderiv ℝ σ q v) = 0 := by
    filter_upwards [hev_const.eventuallyEq_nhds, hσ_ev] with q hq hσq v
    have hd : HasFDerivAt (fun y ↦ inner ℝ n (σ y)) ((innerSL ℝ n).comp (fderiv ℝ σ q)) q :=
      (innerSL ℝ n).hasFDerivAt.comp q hσq.hasFDerivAt
    have h0 : fderiv ℝ (fun y ↦ inner ℝ n (σ y)) q = 0 := by
      rw [hq.fderiv_eq]; exact (hasFDerivAt_const d q).fderiv
    have := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L v) (hd.fderiv.symm.trans h0)
    simpa using this
  have hn_orth : n ∈ (fderiv ℝ σ p).rangeᗮ := by
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨v, rfl⟩
    exact hev_fd.self_of_nhds v
  have hn_eq := eq_smul_unitNormal_of_mem_orthogonal hnc hn_orth
  have hα_ne : inner ℝ (unitNormal σ p) n ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hn_eq; rw [hn_eq, norm_zero] at hn; norm_num at hn
  have hsec_n : ∀ i j : Fin 2, inner ℝ n (paramSecondDeriv σ p i j) = 0 := fun i j ↦ by
    have hev_t : (fun q ↦ inner ℝ n (paramTangent σ q j)) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hev_fd] with q hq
      rw [paramTangent_def]; exact hq (EuclideanSpace.single j 1)
    have ht_diff : DifferentiableAt ℝ (fun q ↦ paramTangent σ q j) p :=
      (hσ.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)).differentiableAt
    have hd : HasFDerivAt (fun q ↦ inner ℝ n (paramTangent σ q j))
        ((innerSL ℝ n).comp (fderiv ℝ (fun q ↦ paramTangent σ q j) p)) p :=
      (innerSL ℝ n).hasFDerivAt.comp p ht_diff.hasFDerivAt
    have h0 : fderiv ℝ (fun q ↦ inner ℝ n (paramTangent σ q j)) p = 0 := by
      rw [hev_t.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) p).fderiv
    have := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) (hd.fderiv.symm.trans h0)
    simpa [paramSecondDeriv_def] using this
  ext i j
  rw [secondFundFormMat_apply, Matrix.zero_apply]
  have h := hsec_n i j
  rw [hn_eq, real_inner_smul_left,
    real_inner_comm (paramSecondDeriv σ p i j) (unitNormal σ p)] at h
  exact (mul_eq_zero.mp h).resolve_left hα_ne

/-- Directional Dirichlet anisotropic mean curvature vanishes identically on any regular `C²`
surface locally contained in an affine plane. -/
theorem dirichletAnisotropicMeanCurvatureDir_eq_zero_of_subset_affineHyperplane (e : ℝ³)
    {σ : ℝ² → ℝ³} {p : ℝ²} {U : Set ℝ²} {n : ℝ³} {d : ℝ} (hσ : ContDiffAt ℝ 2 σ p)
    (hnc : normalCross σ p ≠ 0) (hU : U ∈ 𝓝 p) (hn : ‖n‖ = 1)
    (hsub : σ '' U ⊆ TauCeti.affineHyperplane n d) :
    dirichletAnisotropicMeanCurvatureDir e σ p = 0 := by
  have hII := secondFundFormMat_eq_zero_of_subset_affineHyperplane hσ hnc hU hn hsub
  have hH : meanCurvature σ p = 0 := by
    simp [meanCurvature_def, weingartenMatrix_def, hII]
  simp [dirichletAnisotropicMeanCurvatureDir_def, hII, hH]

/-- Dirichlet anisotropic mean curvature vanishes identically on any regular `C²` surface locally
contained in an affine plane. -/
theorem dirichletAnisotropicMeanCurvature_eq_zero_of_subset_affineHyperplane {σ : ℝ² → ℝ³}
    {p : ℝ²} {U : Set ℝ²} {n : ℝ³} {d : ℝ} (hσ : ContDiffAt ℝ 2 σ p)
    (hnc : normalCross σ p ≠ 0) (hU : U ∈ 𝓝 p) (hn : ‖n‖ = 1)
    (hsub : σ '' U ⊆ TauCeti.affineHyperplane n d) :
    dirichletAnisotropicMeanCurvature σ p = 0 := by
  rw [dirichletAnisotropicMeanCurvature_def]
  exact dirichletAnisotropicMeanCurvatureDir_eq_zero_of_subset_affineHyperplane
    (EuclideanSpace.single 2 1) hσ hnc hU hn hsub

/-- Every punctured horizontal plane `horizPlaneFoliation z₀` is an anisotropic minimal (`Λ = 0`)
cyclic foliation for the Dirichlet energy. -/
theorem isDirichletCAMC_horizPlaneFoliation (z₀ : ℝ) :
    (horizPlaneFoliation z₀).toCyclicFoliation.IsDirichletCAMC 0 := by
  let R := horizPlaneFoliation z₀
  let F := R.toCyclicFoliation
  have hrad : ∀ t : ℝ, R.radius t = t := horizPlaneFoliation_radius z₀
  have hht : ∀ t : ℝ, R.height t = z₀ := horizPlaneFoliation_height z₀
  have hax : R.axisPoint = 0 := horizPlaneFoliation_axisPoint z₀
  have hν : ∀ s ∈ F.domain, ∀ θ : ℝ,
      unitNormal F.param (toLp 2 ![s, θ]) = EuclideanSpace.single 2 1 := fun s hs θ ↦ by
    have hsR : s ∈ R.domain := by simpa [F] using hs
    have hs_pos : 0 < s := by simpa [R] using hsR
    have hnc : normalCross F.param (toLp 2 ![s, θ]) = s • EuclideanSpace.single 2 1 := by
      rw [R.normalCross_toCyclicFoliation hsR θ, horizPlaneFoliation_axisDir,
        show deriv R.height s = 0 from by
          rw [show R.height = fun _ ↦ z₀ from funext hht]; exact deriv_const s z₀,
        show deriv R.radius s = 1 from by
          rw [show R.radius = id from funext hrad]; exact deriv_id s,
        hrad s]
      simp
    rw [unitNormal_def, hnc, norm_smul, Real.norm_of_nonneg hs_pos.le, PiLp.norm_single,
      norm_one, mul_one, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
  have hsub : F.param '' F.paramDomain ⊆
      TauCeti.affineHyperplane (EuclideanSpace.single 2 1) z₀ := by
    rintro _ ⟨q, _, rfl⟩
    rw [TauCeti.mem_affineHyperplane_iff, CyclicFoliation.param_apply,
      RevolutionFoliation.toCyclicFoliation_center, RevolutionFoliation.toCyclicFoliation_radius,
      RevolutionFoliation.toCyclicFoliation_frame1, RevolutionFoliation.toCyclicFoliation_frame2,
      hax, hht, zero_add, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_add_right, real_inner_smul_right, real_inner_smul_right,
      ← horizPlaneFoliation_axisDir z₀, R.inner_axisDir_frame1, R.inner_axisDir_frame2,
      real_inner_self_eq_norm_sq, R.norm_axisDir]
    ring
  rw [CyclicFoliation.isDirichletCAMC_iff]
  refine ⟨fun s hs ↦ ⟨0, by rw [hν s hs 0]; simp⟩, fun s hs θ _ ↦ ?_⟩
  exact dirichletAnisotropicMeanCurvature_eq_zero_of_subset_affineHyperplane
    ((F.contDiffAt_param hs θ).of_le (by simp))
    (by rw [CyclicFoliation.param_def]; exact F.regular s hs θ)
    (F.isOpen_paramDomain.mem_nhds ((F.toLp_mem_paramDomain_iff).mpr hs))
    (by simp [PiLp.norm_single]) hsub

/-- The punctured oblique plane `obliquePlaneFoliation` is an anisotropic minimal (`Λ = 0`) cyclic
foliation for the Dirichlet energy. -/
theorem isDirichletCAMC_obliquePlaneFoliation :
    obliquePlaneFoliation.toCyclicFoliation.IsDirichletCAMC 0 := by
  let F := obliquePlaneFoliation.toCyclicFoliation
  rw [CyclicFoliation.isDirichletCAMC_iff]
  refine ⟨fun s hs ↦ ⟨0, unitNormal_obliquePlaneFoliation_two_ne_zero (by simpa [F] using hs) 0⟩,
    fun s hs θ _ ↦ ?_⟩
  exact dirichletAnisotropicMeanCurvature_eq_zero_of_subset_affineHyperplane
    ((F.contDiffAt_param hs θ).of_le (by simp))
    (by rw [CyclicFoliation.param_def]; exact F.regular s hs θ)
    (F.isOpen_paramDomain.mem_nhds ((F.toLp_mem_paramDomain_iff).mpr hs))
    obliquePlaneFoliation.norm_axisDir
    (by rw [← CyclicFoliation.surface_def]; exact obliquePlaneFoliation_surface_subset_hyperplane)

/-- Every parallel-plane CAMC cyclic foliation with `Λ ≠ 0` has distinct (non-coincident) planes. -/
theorem CyclicFoliation.hasDistinctPlanes_of_isDirichletCAMC_ne_zero {F : CyclicFoliation}
    {Λ : ℝ} (hpar : F.HasParallelPlanes) (hcamc : F.IsDirichletCAMC Λ) (hΛ : Λ ≠ 0) :
    F.HasDistinctPlanes := by
  by_contra hnot
  rcases F.exists_hyperplane_of_not_hasDistinctPlanes hpar hnot with ⟨v₃, d₀, hv₃, _, hsub⟩
  rcases F.nonempty_domain with ⟨s, hs⟩
  rcases hcamc.1 s hs with ⟨θ, hν⟩
  have h0 : dirichletAnisotropicMeanCurvature F.param (toLp 2 ![s, θ]) = 0 :=
    dirichletAnisotropicMeanCurvature_eq_zero_of_subset_affineHyperplane
      ((F.contDiffAt_param hs θ).of_le (by simp))
      (by rw [CyclicFoliation.param_def]; exact F.regular s hs θ)
      (F.isOpen_paramDomain.mem_nhds ((F.toLp_mem_paramDomain_iff).mpr hs))
      hv₃ (by rw [← CyclicFoliation.surface_def]; exact hsub)
  exact hΛ ((hcamc.2 s hs θ hν).symm.trans h0)

/-! ### 2. `horizCircleParam` Second Derivatives and Exact `h2` Polynomial -/

private lemma contDiffAt_horizCircleParam {a b r : ℝ → ℝ} {s : ℝ}
    (ha : ContDiffAt ℝ 2 a s) (hb : ContDiffAt ℝ 2 b s) (hr : ContDiffAt ℝ 2 r s) (θ : ℝ) :
    ContDiffAt ℝ 2 (horizCircleParam a b r) (toLp 2 ![s, θ]) := by
  let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
  have heq : horizCircleParam a b r = fun q ↦
      (a (P₀ q) + r (P₀ q) * Real.cos (P₁ q)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (b (P₀ q) + r (P₀ q) * Real.sin (P₁ q)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        P₀ q • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext q; ext k; fin_cases k <;> simp [P₀, P₁]
  rw [heq]
  have hp0 : P₀ (toLp 2 ![s, θ]) = s := by rfl
  have ha' : ContDiffAt ℝ 2 (fun q ↦ a (P₀ q)) (toLp 2 ![s, θ]) :=
    (hp0 ▸ ha).comp _ P₀.contDiff.contDiffAt
  have hb' : ContDiffAt ℝ 2 (fun q ↦ b (P₀ q)) (toLp 2 ![s, θ]) :=
    (hp0 ▸ hb).comp _ P₀.contDiff.contDiffAt
  have hr' : ContDiffAt ℝ 2 (fun q ↦ r (P₀ q)) (toLp 2 ![s, θ]) :=
    (hp0 ▸ hr).comp _ P₀.contDiff.contDiffAt
  have hcos : ContDiffAt ℝ 2 (fun q ↦ Real.cos (P₁ q)) (toLp 2 ![s, θ]) :=
    (Real.contDiff_cos.comp P₁.contDiff).contDiffAt
  have hsin : ContDiffAt ℝ 2 (fun q ↦ Real.sin (P₁ q)) (toLp 2 ![s, θ]) :=
    (Real.contDiff_sin.comp P₁.contDiff).contDiffAt
  have hc0 : ContDiffAt ℝ 2 (fun _ : ℝ² ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (toLp 2 ![s, θ]) := contDiffAt_const
  have hc1 : ContDiffAt ℝ 2 (fun _ : ℝ² ↦ EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (toLp 2 ![s, θ]) := contDiffAt_const
  have hc2 : ContDiffAt ℝ 2 (fun _ : ℝ² ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (toLp 2 ![s, θ]) := contDiffAt_const
  exact (((ha'.add (hr'.mul hcos)).smul hc0).add
    ((hb'.add (hr'.mul hsin)).smul hc1)).add (P₀.contDiff.contDiffAt.smul hc2)

private lemma hasFDerivAt_paramTangent_horizCircleParam_zero {a b r : ℝ → ℝ} {s : ℝ}
    (ha : ContDiffAt ℝ 2 a s) (hb : ContDiffAt ℝ 2 b s) (hr : ContDiffAt ℝ 2 r s) (θ : ℝ) :
    let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
    let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
    HasFDerivAt (fun q ↦ paramTangent (horizCircleParam a b r) q 0)
      (P₀.smulRight (toLp 2 ![deriv (deriv a) s + deriv (deriv r) s * Real.cos θ,
          deriv (deriv b) s + deriv (deriv r) s * Real.sin θ, 0]) +
        P₁.smulRight (toLp 2 ![-deriv r s * Real.sin θ, deriv r s * Real.cos θ, 0]))
      (toLp 2 ![s, θ]) := by
  intro P₀ P₁
  let p : ℝ² := toLp 2 ![s, θ]
  have hp₀ : P₀ p = s := by rfl
  have hp₁ : P₁ p = θ := by rfl
  have ha_ev : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ a t :=
    (ha.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hb_ev : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ b t :=
    (hb.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hr_ev : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ r t :=
    (hr.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hev : (fun q ↦ paramTangent (horizCircleParam a b r) q 0) =ᶠ[𝓝 p] fun q ↦
      (deriv a (P₀ q) + deriv r (P₀ q) * Real.cos (P₁ q)) •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (deriv b (P₀ q) + deriv r (P₀ q) * Real.sin (P₁ q)) •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    filter_upwards [P₀.continuous.continuousAt.eventually (hp₀ ▸ ha_ev),
      P₀.continuous.continuousAt.eventually (hp₀ ▸ hb_ev),
      P₀.continuous.continuousAt.eventually (hp₀ ▸ hr_ev)] with q hqa hqb hqr
    have hq : q = toLp 2 ![P₀ q, P₁ q] := by ext i; fin_cases i <;> rfl
    conv_lhs => rw [hq]
    rw [paramTangent_horizCircleParam_zero hqa hqb hqr (P₁ q)]
    ext k; fin_cases k <;> simp
  have ha' : DifferentiableAt ℝ (deriv a) s :=
    (ha.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hb' : DifferentiableAt ℝ (deriv b) s :=
    (hb.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hr' : DifferentiableAt ℝ (deriv r) s :=
    (hr.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hda : HasFDerivAt (fun q ↦ deriv a (P₀ q)) (deriv (deriv a) s • P₀) p :=
    ((hp₀ ▸ ha'.hasDerivAt).hasFDerivAt.comp p P₀.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₀, mul_comm])
  have hdb : HasFDerivAt (fun q ↦ deriv b (P₀ q)) (deriv (deriv b) s • P₀) p :=
    ((hp₀ ▸ hb'.hasDerivAt).hasFDerivAt.comp p P₀.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₀, mul_comm])
  have hdr : HasFDerivAt (fun q ↦ deriv r (P₀ q)) (deriv (deriv r) s • P₀) p :=
    ((hp₀ ▸ hr'.hasDerivAt).hasFDerivAt.comp p P₀.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₀, mul_comm])
  have hcos : HasFDerivAt (fun q ↦ Real.cos (P₁ q)) ((-Real.sin θ) • P₁) p :=
    ((hp₁ ▸ Real.hasDerivAt_cos θ).hasFDerivAt.comp p P₁.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₁, mul_comm])
  have hsin : HasFDerivAt (fun q ↦ Real.sin (P₁ q)) (Real.cos θ • P₁) p :=
    ((hp₁ ▸ Real.hasDerivAt_sin θ).hasFDerivAt.comp p P₁.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₁, mul_comm])
  refine ((((hda.fun_add (hdr.fun_mul hcos)).smul_const _).fun_add
    ((hdb.fun_add (hdr.fun_mul hsin)).smul_const _)).fun_add (hasFDerivAt_const _ p)
      |>.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v k; fin_cases k
  · simp [hp₀, hp₁]; ring
  · simp [hp₀, hp₁]; ring
  · simp [hp₀, hp₁]

private lemma hasFDerivAt_paramTangent_horizCircleParam_one {a b r : ℝ → ℝ} {s : ℝ}
    (ha : ContDiffAt ℝ 2 a s) (hb : ContDiffAt ℝ 2 b s) (hr : ContDiffAt ℝ 2 r s) (θ : ℝ) :
    let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
    let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
    HasFDerivAt (fun q ↦ paramTangent (horizCircleParam a b r) q 1)
      (P₀.smulRight (toLp 2 ![-deriv r s * Real.sin θ, deriv r s * Real.cos θ, 0]) +
        P₁.smulRight (toLp 2 ![-r s * Real.cos θ, -r s * Real.sin θ, 0]))
      (toLp 2 ![s, θ]) := by
  intro P₀ P₁
  let p : ℝ² := toLp 2 ![s, θ]
  have hp₀ : P₀ p = s := by rfl
  have hp₁ : P₁ p = θ := by rfl
  have ha_ev : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ a t :=
    (ha.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hb_ev : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ b t :=
    (hb.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hr_ev : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ r t :=
    (hr.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hev : (fun q ↦ paramTangent (horizCircleParam a b r) q 1) =ᶠ[𝓝 p] fun q ↦
      (-r (P₀ q) * Real.sin (P₁ q)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (r (P₀ q) * Real.cos (P₁ q)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    filter_upwards [P₀.continuous.continuousAt.eventually (hp₀ ▸ ha_ev),
      P₀.continuous.continuousAt.eventually (hp₀ ▸ hb_ev),
      P₀.continuous.continuousAt.eventually (hp₀ ▸ hr_ev)] with q hqa hqb hqr
    have hq : q = toLp 2 ![P₀ q, P₁ q] := by ext i; fin_cases i <;> rfl
    conv_lhs => rw [hq]
    rw [paramTangent_horizCircleParam_one hqa hqb hqr (P₁ q)]
    ext k; fin_cases k <;> simp
  have hdr : HasFDerivAt (fun q ↦ r (P₀ q)) (deriv r s • P₀) p :=
    ((hp₀ ▸ (hr.differentiableAt (by norm_num)).hasDerivAt).hasFDerivAt.comp p
      P₀.hasFDerivAt).congr_fderiv (by ext v; simp [hp₀, mul_comm])
  have hcos : HasFDerivAt (fun q ↦ Real.cos (P₁ q)) ((-Real.sin θ) • P₁) p :=
    ((hp₁ ▸ Real.hasDerivAt_cos θ).hasFDerivAt.comp p P₁.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₁, mul_comm])
  have hsin : HasFDerivAt (fun q ↦ Real.sin (P₁ q)) (Real.cos θ • P₁) p :=
    ((hp₁ ▸ Real.hasDerivAt_sin θ).hasFDerivAt.comp p P₁.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₁, mul_comm])
  refine ((((hdr.fun_neg.fun_mul hsin).smul_const _).fun_add ((hdr.fun_mul hcos).smul_const _))
      |>.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v k; fin_cases k
  · simp [hp₀, hp₁]; ring
  · simp [hp₀, hp₁]; ring
  · simp [hp₀, hp₁]

/-- Second partial derivative `∂²_{ss} X` of `horizCircleParam a b r`. -/
theorem paramSecondDeriv_horizCircleParam_00 {a b r : ℝ → ℝ} {s : ℝ}
    (ha : ContDiffAt ℝ 2 a s) (hb : ContDiffAt ℝ 2 b s) (hr : ContDiffAt ℝ 2 r s) (θ : ℝ) :
    paramSecondDeriv (horizCircleParam a b r) (toLp 2 ![s, θ]) 0 0 =
      toLp 2 ![deriv (deriv a) s + deriv (deriv r) s * Real.cos θ,
        deriv (deriv b) s + deriv (deriv r) s * Real.sin θ, 0] := by
  rw [paramSecondDeriv_def, (hasFDerivAt_paramTangent_horizCircleParam_zero ha hb hr θ).fderiv]
  simp

/-- Mixed second partial derivative `∂²_{sθ} X` of `horizCircleParam a b r`. -/
theorem paramSecondDeriv_horizCircleParam_01 {a b r : ℝ → ℝ} {s : ℝ}
    (ha : ContDiffAt ℝ 2 a s) (hb : ContDiffAt ℝ 2 b s) (hr : ContDiffAt ℝ 2 r s) (θ : ℝ) :
    paramSecondDeriv (horizCircleParam a b r) (toLp 2 ![s, θ]) 0 1 =
      toLp 2 ![-deriv r s * Real.sin θ, deriv r s * Real.cos θ, 0] := by
  rw [paramSecondDeriv_def, (hasFDerivAt_paramTangent_horizCircleParam_one ha hb hr θ).fderiv]
  simp

/-- Mixed second partial derivative `∂²_{θs} X` of `horizCircleParam a b r`. -/
theorem paramSecondDeriv_horizCircleParam_10 {a b r : ℝ → ℝ} {s : ℝ}
    (ha : ContDiffAt ℝ 2 a s) (hb : ContDiffAt ℝ 2 b s) (hr : ContDiffAt ℝ 2 r s) (θ : ℝ) :
    paramSecondDeriv (horizCircleParam a b r) (toLp 2 ![s, θ]) 1 0 =
      toLp 2 ![-deriv r s * Real.sin θ, deriv r s * Real.cos θ, 0] := by
  rw [paramSecondDeriv_def, (hasFDerivAt_paramTangent_horizCircleParam_zero ha hb hr θ).fderiv]
  simp

/-- Second partial derivative `∂²_{θθ} X` of `horizCircleParam a b r`. -/
theorem paramSecondDeriv_horizCircleParam_11 {a b r : ℝ → ℝ} {s : ℝ}
    (ha : ContDiffAt ℝ 2 a s) (hb : ContDiffAt ℝ 2 b s) (hr : ContDiffAt ℝ 2 r s) (θ : ℝ) :
    paramSecondDeriv (horizCircleParam a b r) (toLp 2 ![s, θ]) 1 1 =
      toLp 2 ![-r s * Real.cos θ, -r s * Real.sin θ, 0] := by
  rw [paramSecondDeriv_def, (hasFDerivAt_paramTangent_horizCircleParam_one ha hb hr θ).fderiv]
  simp

private lemma horizCircleParam_fundamental_invariants {a b r : ℝ → ℝ} {s : ℝ}
    (ha : ContDiffAt ℝ 2 a s) (hb : ContDiffAt ℝ 2 b s) (hr : ContDiffAt ℝ 2 r s) (θ : ℝ) :
    let σ := horizCircleParam a b r
    let p : ℝ² := toLp 2 ![s, θ]
    let c := Real.cos θ
    let sn := Real.sin θ
    let q := deriv r s + deriv a s * c + deriv b s * sn
    let H00 := deriv (deriv r) s + deriv (deriv a) s * c + deriv (deriv b) s * sn
    (firstFundForm σ p).det = r s ^ 2 * (1 + q ^ 2) ∧
      firstFundForm σ p 0 0 =
        (deriv a s + deriv r s * c) ^ 2 + (deriv b s + deriv r s * sn) ^ 2 + 1 ∧
      firstFundForm σ p 0 1 = r s * (-deriv a s * sn + deriv b s * c) ∧
      firstFundForm σ p 1 1 = r s ^ 2 ∧
      inner ℝ (paramSecondDeriv σ p 0 0) (normalCross σ p) = -r s * H00 ∧
      inner ℝ (paramSecondDeriv σ p 0 1) (normalCross σ p) = 0 ∧
      inner ℝ (paramSecondDeriv σ p 1 1) (normalCross σ p) = r s ^ 2 := by
  intro σ p c sn q H00
  have had := ha.differentiableAt (by norm_num)
  have hbd := hb.differentiableAt (by norm_num)
  have hrd := hr.differentiableAt (by norm_num)
  have hX0 := paramTangent_horizCircleParam_zero had hbd hrd θ
  have hX1 := paramTangent_horizCircleParam_one had hbd hrd θ
  have hN := normalCross_horizCircleParam had hbd hrd θ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [firstFundForm_det_eq_norm_sq_normalCross, hN, norm_sq_toLp_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
    dsimp only [q, c, sn]
    linear_combination r s ^ 2 * Real.cos_sq_add_sin_sq θ
  · rw [firstFundForm_apply, hX0, inner_toLp_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
    dsimp only [c, sn]; ring
  · rw [firstFundForm_apply, hX0, hX1, inner_toLp_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
    dsimp only [c, sn]; ring
  · rw [firstFundForm_apply, hX1, inner_toLp_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
    linear_combination r s ^ 2 * Real.cos_sq_add_sin_sq θ
  · rw [paramSecondDeriv_horizCircleParam_00 ha hb hr θ, hN, inner_toLp_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
    dsimp only [H00, c, sn]
    linear_combination -r s * deriv (deriv r) s * Real.cos_sq_add_sin_sq θ
  · rw [paramSecondDeriv_horizCircleParam_01 ha hb hr θ, hN, inner_toLp_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]; ring
  · rw [paramSecondDeriv_horizCircleParam_11 ha hb hr θ, hN, inner_toLp_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
    linear_combination r s ^ 2 * Real.cos_sq_add_sin_sq θ

/-- **Reduced degree-5 polynomial for `horizCircleParam` in an arbitrary unit direction
`e = (e₁₁, 0, e₃₃)`.** -/
theorem horizCircleParam_camc_h2_poly {a b r : ℝ → ℝ} {s θ e₁₁ e₃₃ Λ : ℝ}
    (ha : ContDiffAt ℝ 2 a s) (hb : ContDiffAt ℝ 2 b s) (hr : ContDiffAt ℝ 2 r s)
    (hr_pos : 0 < r s) (he : e₁₁ ^ 2 + e₃₃ ^ 2 = 1)
    (hν : inner ℝ (unitNormal (horizCircleParam a b r) (toLp 2 ![s, θ]))
      (toLp 2 ![e₁₁, 0, e₃₃]) ≠ 0)
    (hΛ : dirichletAnisotropicMeanCurvatureDir (toLp 2 ![e₁₁, 0, e₃₃])
      (horizCircleParam a b r) (toLp 2 ![s, θ]) = Λ) :
    let c := Real.cos θ
    let sn := Real.sin θ
    let q := deriv r s + deriv a s * c + deriv b s * sn
    let W := 1 + q ^ 2
    let νe₁ := -e₁₁ * c + e₃₃ * q
    let G00 := (deriv a s + deriv r s * c) ^ 2 + (deriv b s + deriv r s * sn) ^ 2 + 1
    let G01₁ := -deriv a s * sn + deriv b s * c
    let z0 := e₁₁ * (deriv a s + deriv r s * c) + e₃₃
    let z1₁ := -e₁₁ * sn
    let W0 := z0 - G01₁ * z1₁
    let W1 := -G01₁ * z0 + G00 * z1₁
    let H00 := deriv (deriv r) s + deriv (deriv a) s * c + deriv (deriv b) s * sn
    Λ * r s * νe₁ ^ 3 * (W - νe₁ ^ 2) - 2 * (-r s * W0 ^ 2 * H00 + W1 ^ 2) -
      2 * νe₁ ^ 2 * (-r s * z1₁ ^ 2 * H00 + z0 ^ 2) = 0 := by
  intro c sn q W νe₁ G00 G01₁ z0 z1₁ W0 W1 H00
  let σ := horizCircleParam a b r
  let p : ℝ² := toLp 2 ![s, θ]
  let e : ℝ³ := toLp 2 ![e₁₁, 0, e₃₃]
  have had := ha.differentiableAt (by norm_num)
  have hbd := hb.differentiableAt (by norm_num)
  have hrd := hr.differentiableAt (by norm_num)
  have he_norm : ‖e‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, norm_sq_toLp_fin3]
    simpa [e] using he
  have hX0 := paramTangent_horizCircleParam_zero had hbd hrd θ
  have hX1 := paramTangent_horizCircleParam_one had hbd hrd θ
  have hN := normalCross_horizCircleParam had hbd hrd θ
  have hnc := normalCross_horizCircleParam_ne_zero had hbd hrd hr_pos.ne' θ
  have hne : inner ℝ (normalCross σ p) e ≠ 0 := fun h0 ↦
    hν (by rw [unitNormal_def, real_inner_smul_left, h0, mul_zero])
  have hNe : inner ℝ (normalCross σ p) e = r s * νe₁ := by
    rw [hN, inner_toLp_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
    dsimp only [νe₁, q, c, sn]; ring
  have hz0 : inner ℝ (paramTangent σ p 0) e = z0 := by
    rw [hX0, inner_toLp_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
    dsimp only [z0, c]; ring
  have hz1 : inner ℝ (paramTangent σ p 1) e = r s * z1₁ := by
    rw [hX1, inner_toLp_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
    dsimp only [z1₁, sn]; ring
  rcases horizCircleParam_fundamental_invariants ha hb hr θ with
    ⟨hdet, hG00, hG01, hG11, hh00, hh01, hh11⟩
  have hpoly := dirichletAnisotropicMeanCurvatureDir_h2_poly he_norm
    (contDiffAt_horizCircleParam ha hb hr θ) hnc hne hΛ
  rw [hNe, hdet, hG00, hG01, hG11, hz0, hz1, hh00, hh01, hh11] at hpoly
  have hfact : r s ^ 4 * (Λ * r s * νe₁ ^ 3 * (W - νe₁ ^ 2) -
      2 * (-r s * W0 ^ 2 * H00 + W1 ^ 2) -
      2 * νe₁ ^ 2 * (-r s * z1₁ ^ 2 * H00 + z0 ^ 2)) = 0 := by
    dsimp only [W, G00, G01₁, W0, W1]
    linear_combination hpoly
  exact (mul_eq_zero.mp hfact).resolve_left (pow_ne_zero 4 hr_pos.ne')

/-- **Exact vertical-direction CAMC equation for `horizCircleParam` (both directions).**
When `a, b, r` are `C²` at `s`, `r s > 0`, and `q = r' + a' cos θ + b' sin θ ≠ 0`,
`dirichletAnisotropicMeanCurvature (horizCircleParam a b r) (s, θ) = Λ` holds if and only if
`Λ r q³ = 2 q² + 2 ((a' sin θ - b' cos θ)² - r (r'' + a'' cos θ + b'' sin θ))`. -/
theorem horizCircleParam_dirichletAnisotropicMeanCurvature_eq_iff {a b r : ℝ → ℝ} {s θ Λ : ℝ}
    (ha : ContDiffAt ℝ 2 a s) (hb : ContDiffAt ℝ 2 b s) (hr : ContDiffAt ℝ 2 r s)
    (hr_pos : 0 < r s)
    (hq : deriv r s + deriv a s * Real.cos θ + deriv b s * Real.sin θ ≠ 0) :
    let c := Real.cos θ
    let sn := Real.sin θ
    let q := deriv r s + deriv a s * c + deriv b s * sn
    let H00 := deriv (deriv r) s + deriv (deriv a) s * c + deriv (deriv b) s * sn
    dirichletAnisotropicMeanCurvature (horizCircleParam a b r) (toLp 2 ![s, θ]) = Λ ↔
      Λ * r s * q ^ 3 = 2 * q ^ 2 + 2 * ((deriv a s * sn - deriv b s * c) ^ 2 - r s * H00) := by
  intro c sn q H00
  let σ := horizCircleParam a b r
  let p : ℝ² := toLp 2 ![s, θ]
  have had := ha.differentiableAt (by norm_num)
  have hbd := hb.differentiableAt (by norm_num)
  have hrd := hr.differentiableAt (by norm_num)
  have hX0 := paramTangent_horizCircleParam_zero had hbd hrd θ
  have hX1 := paramTangent_horizCircleParam_one had hbd hrd θ
  have hN := normalCross_horizCircleParam had hbd hrd θ
  have hnc := normalCross_horizCircleParam_ne_zero had hbd hrd hr_pos.ne' θ
  have hNe : inner ℝ (normalCross σ p) (EuclideanSpace.single 2 1) = r s * q := by
    rw [hN]; simp [EuclideanSpace.inner_single_right, q, c, sn]
  have hne : inner ℝ (normalCross σ p) (EuclideanSpace.single 2 1) ≠ 0 := by
    rw [hNe]; exact mul_ne_zero hr_pos.ne' hq
  have hz0 : inner ℝ (paramTangent σ p 0) (EuclideanSpace.single 2 1) = 1 := by
    rw [hX0]; simp [EuclideanSpace.inner_single_right]
  have hz1 : inner ℝ (paramTangent σ p 1) (EuclideanSpace.single 2 1) = 0 := by
    rw [hX1]; simp [EuclideanSpace.inner_single_right]
  rcases horizCircleParam_fundamental_invariants ha hb hr θ with
    ⟨hdet, hG00_raw, hG01_raw, hG11, hh00, hh01, hh11⟩
  have hG00 : firstFundForm σ p 0 0 = 1 + q ^ 2 + (deriv a s * sn - deriv b s * c) ^ 2 := by
    rw [hG00_raw]; dsimp only [q, c, sn]
    linear_combination (deriv r s ^ 2 - deriv a s ^ 2 - deriv b s ^ 2) *
      Real.cos_sq_add_sin_sq θ
  have hG01 : firstFundForm σ p 0 1 = -r s * (deriv a s * sn - deriv b s * c) := by
    rw [hG01_raw]; ring
  rw [dirichletAnisotropicMeanCurvature_def,
    dirichletAnisotropicMeanCurvatureDir_eq_iff_poly (contDiffAt_horizCircleParam ha hb hr θ)
      hnc hne Λ]
  rw [hNe, hdet, hG00, hG01, hG11, hz0, hz1, hh00, hh01, hh11]
  have hfac_ne : r s ^ 4 * (1 + q ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 4 hr_pos.ne') (by positivity)
  constructor <;> intro h
  · have h0 : r s ^ 4 * (1 + q ^ 2) *
        (Λ * r s * q ^ 3 - (2 * q ^ 2 + 2 * ((deriv a s * sn - deriv b s * c) ^ 2 - r s * H00))) =
        0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hfac_ne)
  · linear_combination r s ^ 4 * (1 + q ^ 2) * h

end

end Papers.arxiv_2605_11646

end
