module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Tian Wu, "A singular profile for the
   relativistic heat cost and the special Lagrangian curvature equation", arXiv:2607.26970,
   https://arxiv.org/abs/2607.26970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2607_26970.Preliminaries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Graphical Surfaces, Principal Curvatures, and the Special Lagrangian Bridge

This module formalizes the extrinsic differential geometry of two-dimensional graphical surfaces
$\mathcal{M} = \{(z, u(z)) : z \in \Omega\} \subset \mathbb{R}^3$, extracts their intrinsic
principal curvatures from the self-adjoint tangent-plane shape operator, and establishes the
two-branch bridge between the relativistic optimal transport Monge–Ampère equation and the
two-dimensional special Lagrangian curvature equation under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_26970.graphSurface`, `Papers.arxiv_2607_26970.graphSurfaceSet`:
  graphical parametrization $z \mapsto (z_0, z_1, u(z))$ and graphical surface image in
  $\mathbb{R}^3$, together with explicit formulas for `ParametricSurface.normalCross`,
  `ParametricSurface.unitNormal`, `ParametricSurface.firstFundForm`, its inverse,
  `ParametricSurface.secondFundFormMat`, `ParametricSurface.weingartenMatrix`, and the identity
  `otPDEMatrix_eq_one_add_smul_neg_weingartenMatrix`.
* `Papers.arxiv_2607_26970.tangentShapeOperator`,
  `Papers.arxiv_2607_26970.graphPrincipalCurvatures`: intrinsic principal curvatures
  $\kappa_1, \kappa_2$ defined at any $C^2$ point as the sorted real eigenvalues of the symmetric
  endomorphism induced by `TauCeti.shapeOperator` on the Euclidean tangent plane
  `(fderiv ℝ (graphSurface u) z).range`, with trace/determinant identities against
  `-ParametricSurface.weingartenMatrix`, `otPDEMatrix`, and critical-point Hessians.
* `Papers.arxiv_2607_26970.specialLagrangianPhase`,
  `Papers.arxiv_2607_26970.IsSmoothSLCESolution`: the special Lagrangian curvature phase
  $\arctan \kappa_1 + \arctan \kappa_2$ and smooth classical solutions with prescribed phase
  $\Theta$.
* `Papers.arxiv_2607_26970.otPDEMatrix_det_eq_inv_cos_sq_iff`,
  `Papers.arxiv_2607_26970.specialLagrangianPhase_eq_iff_det_and_trace_pos`,
  `Papers.arxiv_2607_26970.specialLagrangianPhase_eq_sub_pi_iff_det_and_trace_neg`: pointwise
  two-branch characterization of $\det(\mathrm{otPDEMatrix}(\tan \Theta, u, z)) = \sec^2 \Theta$
  into the $\Theta$ and $\Theta - \pi$ branches selected by the sign of the trace.
* `isSmoothSLCESolution_of_isSmoothOTSolution_of_trace_pos`,
  `isSmoothSLCESolution_on_ball_of_isSmoothOTSolution_of_center_trace_pos`,
  `isSmoothSLCESolution_of_isSmoothOTSolution_of_isCConvexOn`: sharp bridge theorems from smooth
  relativistic optimal transport solutions to smooth special Lagrangian curvature solutions under
  positive trace, positive center trace on a ball, or $c$-convexity.
* `Papers.arxiv_2607_26970.sphericalCapCounterexample`,
  `Papers.arxiv_2607_26970.sphericalCapRadius`,
  `Papers.arxiv_2607_26970.not_isSmoothSLCESolution_sphericalCapCounterexample`,
  `Papers.arxiv_2607_26970.lowerSphericalCap`,
  `Papers.arxiv_2607_26970.isSmoothOTAndSLCESolution_lowerSphericalCap`: explicit upper and lower
  spherical-cap solutions witnessing both the $\Theta - \pi$ counterexample branch and the positive
  $\Theta$ branch for every $\Theta \in (0, \pi/2)$.

## Source correspondence

* Section 1: `graphSurface`, `graphSurfaceSet`, `graphPrincipalCurvatures`,
  `specialLagrangianPhase`, `IsSmoothSLCESolution`.
* Section 4:
  `otPDEMatrix_eq_one_add_smul_neg_weingartenMatrix`,
  `otPDEMatrix_det_eq_inv_cos_sq_iff`,
  `isSmoothSLCESolution_of_isSmoothOTSolution_of_trace_pos`,
  `isSmoothSLCESolution_on_ball_of_isSmoothOTSolution_of_center_trace_pos`,
  `isSmoothSLCESolution_of_isSmoothOTSolution_of_isCConvexOn`.

## Formalization Notes

* In `\label{lem:ot-slce}` (`arXiv:2607.26970v1`), the algebraic equation
  $(1 + \tan\Theta \cdot \kappa_1)(1 + \tan\Theta \cdot \kappa_2) = \sec^2\Theta$ has two smooth
  branches $\arctan \kappa_1 + \arctan \kappa_2 \in \{\Theta, \Theta - \pi\}$. Without a branch-
  selection condition such as $c$-convexity or positive trace of the Jacobian matrix (which holds
  for the paper's perturbed profiles $u_\varepsilon$ since $\mathcal{A}_\varepsilon > 0$), the upper
  spherical cap $u(z) = \sqrt{\tan^2(\Theta/2) - |z|^2}$ (`sphericalCapCounterexample`) satisfies
  the optimal transport PDE with $a = \tan\Theta$ and $\lambda = \sec^2\Theta$ on a ball centered at
  the origin while having constant phase $\Theta - \pi \neq \Theta$. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Function Matrix Set Filter WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2607_26970

/-! ### Graphical Surface $\mathcal{M} = \{(z, u(z)) : z \in \Omega\} \subset \mathbb{R}^3$ -/

/-- Graphical surface parametrization $z \mapsto (z_0, z_1, u(z))$ from $\mathbb{R}^2$ into
$\mathbb{R}^3$. -/
def graphSurface (u : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![z 0, z 1, u z]

theorem graphSurface_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    graphSurface u z = WithLp.toLp 2 ![z 0, z 1, u z] := by rfl

/-- Graphical surface $\mathcal{M} = \{(z, u(z)) : z \in \Omega\} \subseteq \mathbb{R}^3$ over a
domain $\Omega \subseteq \mathbb{R}^2$. -/
def graphSurfaceSet (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  graphSurface u '' Ω

theorem graphSurfaceSet_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    graphSurfaceSet Ω u = graphSurface u '' Ω := by rfl

@[simp, grind =]
theorem graphSurface_apply_zero (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : graphSurface u z 0 = z 0 := by rfl

@[simp, grind =]
theorem graphSurface_apply_one (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : graphSurface u z 1 = z 1 := by rfl

@[simp, grind =]
theorem graphSurface_apply_two (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : graphSurface u z 2 = u z := by rfl

@[simp, grind =]
theorem mem_graphSurfaceSet_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ graphSurfaceSet Ω u ↔ ∃ z ∈ Ω, graphSurface u z = p := by rfl

private theorem graphSurface_eq_sum_single (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    graphSurface u = fun z : EuclideanSpace ℝ (Fin 2) ↦
      z 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        z 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        u z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  funext z; ext k; fin_cases k <;> simp [graphSurface]

private theorem hasFDerivAt_graphSurface {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} {u' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hu : HasFDerivAt u u' z) :
    HasFDerivAt (graphSurface u)
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (0 : Fin 3) 1) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single (1 : Fin 3) 1) +
        u'.smulRight (EuclideanSpace.single (2 : Fin 3) 1)) z := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have h0 := (P0.hasFDerivAt (x := z)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have h1 := (P1.hasFDerivAt (x := z)).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have h2 := hu.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  rw [graphSurface_eq_sum_single]
  exact (h0.add h1).add h2

/-- Differentiability of `graphSurface u` at `z` follows from differentiability of `u` at `z`. -/
theorem differentiableAt_graphSurface {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u z) :
    DifferentiableAt ℝ (graphSurface u) z :=
  (hasFDerivAt_graphSurface hu.hasFDerivAt).differentiableAt

/-- $C^k$ regularity of `graphSurface u` at `z` follows from $C^k$ regularity of `u` at `z`. -/
theorem contDiffAt_graphSurface {k : WithTop ℕ∞} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ k u z) :
    ContDiffAt ℝ k (graphSurface u) z := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  rw [graphSurface_eq_sum_single]
  exact ((P0.contDiff.contDiffAt.smul contDiffAt_const).add
    (P1.contDiff.contDiffAt.smul contDiffAt_const)).add (hu.smul contDiffAt_const)

/-- Explicit action of `fderiv ℝ (graphSurface u) z` on a tangent vector `v : ℝ²`. -/
theorem fderiv_graphSurface_apply {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u z)
    (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (graphSurface u) z v = WithLp.toLp 2 ![v 0, v 1, inner ℝ (gradient u z) v] := by
  rw [(hasFDerivAt_graphSurface hu.hasGradientAt.hasFDerivAt).fderiv]
  ext k; fin_cases k <;> simp

/-- Injectivity of the differential `fderiv ℝ (graphSurface u) z` at any differentiable point of
`u`. -/
theorem injective_fderiv_graphSurface {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u z) :
    Function.Injective (fderiv ℝ (graphSurface u) z) := by
  intro v w hvw
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) hvw
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) hvw
  simp only [fderiv_graphSurface_apply hu] at h0 h1
  ext i; fin_cases i <;> [exact h0; exact h1]

/-- Coordinate tangent vectors of `graphSurface u` at a differentiable point `z`. -/
theorem paramTangent_graphSurface {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u z) (i : Fin 2) :
    ParametricSurface.paramTangent (graphSurface u) z i =
      if i = 0 then WithLp.toLp 2 ![1, 0, gradient u z 0]
      else WithLp.toLp 2 ![0, 1, gradient u z 1] := by
  rw [ParametricSurface.paramTangent_def, fderiv_graphSurface_apply hu]
  have hinner : inner ℝ (gradient u z) (EuclideanSpace.single i 1) = gradient u z i := by
    rw [← EuclideanSpace.basisFun_apply, EuclideanSpace.inner_basisFun_real]
  rw [hinner]
  fin_cases i <;> ext k <;> fin_cases k <;> simp

/-- Unnormalized cross-product normal `(-∂₀ u, -∂₁ u, 1)` of `graphSurface u`. -/
theorem normalCross_graphSurface {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u z) :
    ParametricSurface.normalCross (graphSurface u) z =
      WithLp.toLp 2 ![-gradient u z 0, -gradient u z 1, 1] := by
  rw [ParametricSurface.normalCross_def, paramTangent_graphSurface hu 0,
    paramTangent_graphSurface hu 1]
  ext k; fin_cases k <;> simp [crossProduct]

/-- Nonvanishing of `ParametricSurface.normalCross (graphSurface u) z`. -/
theorem normalCross_graphSurface_ne_zero {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u z) :
    ParametricSurface.normalCross (graphSurface u) z ≠ 0 := by
  intro h
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) h
  rw [normalCross_graphSurface hu] at h2
  norm_num at h2

private theorem norm_sq_fin_two (g : EuclideanSpace ℝ (Fin 2)) :
    ‖g‖ ^ 2 = g 0 ^ 2 + g 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]

/-- Squared norm `1 + ‖∇u(z)‖²` of `ParametricSurface.normalCross (graphSurface u) z`. -/
theorem norm_sq_normalCross_graphSurface {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u z) :
    ‖ParametricSurface.normalCross (graphSurface u) z‖ ^ 2 = 1 + ‖gradient u z‖ ^ 2 := by
  rw [normalCross_graphSurface hu, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
    Fin.sum_univ_three, norm_sq_fin_two]
  simp; ring

/-- Euclidean norm `√(1 + ‖∇u(z)‖²)` of `ParametricSurface.normalCross (graphSurface u) z`. -/
theorem norm_normalCross_graphSurface {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u z) :
    ‖ParametricSurface.normalCross (graphSurface u) z‖ = √(1 + ‖gradient u z‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_normalCross_graphSurface hu]

/-- Upward unit normal `(1 / √(1 + ‖∇u(z)‖²)) • (-∂₀ u, -∂₁ u, 1)` of `graphSurface u`. -/
theorem unitNormal_graphSurface {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u z) :
    ParametricSurface.unitNormal (graphSurface u) z =
      (1 / √(1 + ‖gradient u z‖ ^ 2)) •
        WithLp.toLp 2 ![-gradient u z 0, -gradient u z 1, 1] := by
  rw [ParametricSurface.unitNormal_def, norm_normalCross_graphSurface hu,
    normalCross_graphSurface hu, one_div]

/-- First fundamental form `I + ∇u ⊗ ∇u` of `graphSurface u`. -/
theorem firstFundForm_graphSurface {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u z) :
    ParametricSurface.firstFundForm (graphSurface u) z =
      1 + Matrix.vecMulVec (gradient u z).ofLp (gradient u z).ofLp := by
  ext i j
  rw [ParametricSurface.firstFundForm_apply, paramTangent_graphSurface hu i,
    paramTangent_graphSurface hu j, PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, sq, mul_comm]

/-- Inverse first fundamental form `I - (1 / (1 + ‖∇u‖²)) (∇u ⊗ ∇u)` of `graphSurface u`. -/
theorem firstFundForm_inv_graphSurface {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u z) :
    (ParametricSurface.firstFundForm (graphSurface u) z)⁻¹ =
      1 - (1 / (1 + ‖gradient u z‖ ^ 2)) •
        Matrix.vecMulVec (gradient u z).ofLp (gradient u z).ofLp := by
  set I := ParametricSurface.firstFundForm (graphSurface u) z with hI_def
  set g := gradient u z with hg_def
  set q : ℝ := 1 + ‖g‖ ^ 2
  have hq_pos : 0 < q := by positivity
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hnorm : q = 1 + (g 0 ^ 2 + g 1 ^ 2) := by simp [q, norm_sq_fin_two]
  set B : Matrix (Fin 2) (Fin 2) ℝ := 1 - (1 / q) • Matrix.vecMulVec g.ofLp g.ofLp
  have hmul : I * B = 1 := by
    rw [hI_def, firstFundForm_graphSurface hu, ← hg_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte] <;>
      field_simp [hq_ne] <;> rw [hnorm] <;> ring
  exact Matrix.inv_eq_right_inv hmul

private theorem paramSecondDeriv_graphSurface {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u z) (i j : Fin 2) :
    ParametricSurface.paramSecondDeriv (graphSurface u) z i j =
      WithLp.toLp 2 ![0, 0, hessianMatrix u z j i] := by
  have hdiff_nhds : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ u w := by
    obtain ⟨U, hU_mem, hU_diff⟩ := hu.contDiffOn (m := 2) le_rfl (by simp)
    obtain ⟨V, hV_sub, hV_open, hzV⟩ := mem_nhds_iff.mp hU_mem
    refine Filter.eventually_of_mem (hV_open.mem_nhds hzV) fun w hw ↦ ?_
    exact ((hU_diff.contDiffAt (Filter.mem_of_superset (hV_open.mem_nhds hw) hV_sub)).of_le
      one_le_two).differentiableAt one_ne_zero
  have hev : (fun w ↦ ParametricSurface.paramTangent (graphSurface u) w j) =ᶠ[𝓝 z]
      fun w ↦ (if j = 0 then EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
        else EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
        gradient u w j • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    filter_upwards [hdiff_nhds] with w hw
    rw [paramTangent_graphSurface hw j]
    fin_cases j <;> ext k <;> fin_cases k <;> simp
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hgrad_diff : DifferentiableAt ℝ (gradient u) z := by
    change DifferentiableAt ℝ
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm ∘ fderiv ℝ u) z
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.differentiableAt.comp z hdf
  have hgj_diff : DifferentiableAt ℝ (fun w ↦ gradient u w j) z :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) j).differentiableAt.comp z hgrad_diff
  set cvec : EuclideanSpace ℝ (Fin 3) :=
    if j = 0 then EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    else EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have hsum_hd : HasFDerivAt
      (fun w ↦ cvec + gradient u w j • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      ((fderiv ℝ (fun w ↦ gradient u w j) z).smulRight
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) z := by
    convert (hasFDerivAt_const cvec z).add
      (hgj_diff.hasFDerivAt.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) using 1
    simp
  rw [ParametricSurface.paramSecondDeriv_def, (hsum_hd.congr_of_eventuallyEq hev).fderiv]
  ext k; fin_cases k <;> simp [hessianMatrix_apply]

/-- Second fundamental form matrix `(1 / √(1 + ‖∇u(z)‖²)) • hessianMatrix u z` of
`graphSurface u` at a $C^2$ point `z`. -/
theorem secondFundFormMat_graphSurface {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u z) :
    ParametricSurface.secondFundFormMat (graphSurface u) z =
      (1 / √(1 + ‖gradient u z‖ ^ 2)) • hessianMatrix u z := by
  have hdiff : DifferentiableAt ℝ u z := (hu.of_le one_le_two).differentiableAt one_ne_zero
  have hsymm : (hessianMatrix u z).IsSymm := hessianMatrix_isSymm hu
  ext i j
  have hij : hessianMatrix u z j i = hessianMatrix u z i j := by
    simpa [Matrix.transpose_apply] using congrArg (fun M ↦ M i j) hsymm
  rw [ParametricSurface.secondFundFormMat_apply, paramSecondDeriv_graphSurface hu i j, hij,
    unitNormal_graphSurface hdiff, PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

/-- Negative Weingarten matrix formula for `graphSurface u` at a $C^2$ point `z`. -/
theorem neg_weingartenMatrix_graphSurface {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u z) :
    -ParametricSurface.weingartenMatrix (graphSurface u) z =
      (1 / √(1 + ‖gradient u z‖ ^ 2)) •
        ((1 - (1 / (1 + ‖gradient u z‖ ^ 2)) •
          Matrix.vecMulVec (gradient u z).ofLp (gradient u z).ofLp) * hessianMatrix u z) := by
  have hdiff : DifferentiableAt ℝ u z := (hu.of_le one_le_two).differentiableAt one_ne_zero
  rw [ParametricSurface.weingartenMatrix_def, Matrix.neg_mul, neg_neg,
    firstFundForm_inv_graphSurface hdiff, secondFundFormMat_graphSurface hu, Matrix.mul_smul]

/-- Key extrinsic bridge: the relativistic optimal transport PDE matrix equals
`I + a • (-ParametricSurface.weingartenMatrix (graphSurface u) z)` at every $C^2$ point `z`. -/
theorem otPDEMatrix_eq_one_add_smul_neg_weingartenMatrix (a : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u z) :
    otPDEMatrix a u z = 1 + a • (-ParametricSurface.weingartenMatrix (graphSurface u) z) := by
  rw [neg_weingartenMatrix_graphSurface hu, smul_smul, otPDEMatrix_def]
  dsimp only
  rw [mul_one_div, add_comm]

/-! ### Intrinsic Principal Curvatures on $T_{(z, u(z))} \mathcal{M} \subset \mathbb{R}^3$ -/

/-- The tangent plane `(fderiv ℝ (graphSurface u) z).range` of `graphSurface u` at any
differentiable point `z` has real dimension $2$. -/
theorem finrank_range_fderiv_graphSurface {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u z) :
    Module.finrank ℝ (fderiv ℝ (graphSurface u) z).range = 2 := by
  let φ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (fderiv ℝ (graphSurface u) z).range :=
    LinearEquiv.ofInjective
      (fderiv ℝ (graphSurface u) z : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (injective_fderiv_graphSurface hu)
  rw [← φ.finrank_eq, finrank_euclideanSpace, Fintype.card_fin]

/-- Intrinsic shape operator on the Euclidean tangent plane `(fderiv ℝ (graphSurface u) z).range`,
obtained by conjugating `TauCeti.shapeOperator` in the upward unit normal direction by the
tangent-plane linear isomorphism. -/
def tangentShapeOperator {u : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u z) :
    Module.End ℝ (fderiv ℝ (graphSurface u) z).range :=
  (LinearEquiv.ofInjective
    (fderiv ℝ (graphSurface u) z : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (injective_fderiv_graphSurface hu)).conj
    (TauCeti.shapeOperator (graphSurface u) z
      (ParametricSurface.unitNormal (graphSurface u) z))

theorem tangentShapeOperator_def {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u z) :
    tangentShapeOperator hu =
      (LinearEquiv.ofInjective
        (fderiv ℝ (graphSurface u) z : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
        (injective_fderiv_graphSurface hu)).conj
        (TauCeti.shapeOperator (graphSurface u) z
          (ParametricSurface.unitNormal (graphSurface u) z)) := by rfl

/-- At any $C^2$ point `z`, the intrinsic tangent-plane shape operator `tangentShapeOperator` is
symmetric with respect to the induced ambient Euclidean inner product on
`(fderiv ℝ (graphSurface u) z).range`. -/
theorem tangentShapeOperator_isSymmetric {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u z) :
    (tangentShapeOperator ((hu.of_le one_le_two).differentiableAt one_ne_zero)).IsSymmetric := by
  have hdiff : DifferentiableAt ℝ u z := (hu.of_le one_le_two).differentiableAt one_ne_zero
  have hinj : Function.Injective (fderiv ℝ (graphSurface u) z) :=
    injective_fderiv_graphSurface hdiff
  let φ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (fderiv ℝ (graphSurface u) z).range :=
    LinearEquiv.ofInjective
      (fderiv ℝ (graphSurface u) z : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) hinj
  let S := TauCeti.shapeOperator (graphSurface u) z
    (ParametricSurface.unitNormal (graphSurface u) z)
  intro x y
  have hx : (x : EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (graphSurface u) z (φ.symm x) :=
    (congrArg Subtype.val (φ.apply_symm_apply x)).symm
  have hy : (y : EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (graphSurface u) z (φ.symm y) :=
    (congrArg Subtype.val (φ.apply_symm_apply y)).symm
  have hcx : ((tangentShapeOperator hdiff x : (fderiv ℝ (graphSurface u) z).range) :
      EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (graphSurface u) z (S (φ.symm x)) := by
    simp [tangentShapeOperator, φ, S, LinearEquiv.conj_apply]
  have hcy : ((tangentShapeOperator hdiff y : (fderiv ℝ (graphSurface u) z).range) :
      EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (graphSurface u) z (S (φ.symm y)) := by
    simp [tangentShapeOperator, φ, S, LinearEquiv.conj_apply]
  rw [Submodule.coe_inner, Submodule.coe_inner, hcx, hcy, hx, hy]
  exact (contDiffAt_graphSurface hu).inner_fderiv_shapeOperator_apply_comm _ (φ.symm x) (φ.symm y)

/-- Intrinsic principal curvatures $\kappa_1, \kappa_2$ (`Fin 2 → ℝ`, sorted in decreasing order)
of the graphical surface $\mathcal{M} = \{(z, u(z))\} \subset \mathbb{R}^3$ at `z`, defined at any
$C^2$ point as the real eigenvalues of the symmetric tangent-plane shape operator and defaulting to
`0` when `¬ ContDiffAt ℝ 2 u z`. -/
def graphPrincipalCurvatures (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ := by
  classical
  exact if hu : ContDiffAt ℝ 2 u z then
    (tangentShapeOperator_isSymmetric hu).eigenvalues
      (finrank_range_fderiv_graphSurface ((hu.of_le one_le_two).differentiableAt one_ne_zero))
  else 0

/-- At a $C^2$ point `z`, `graphPrincipalCurvatures u z` equals the sorted real eigenvalues of the
symmetric tangent-plane shape operator. -/
theorem graphPrincipalCurvatures_of_contDiffAt {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u z) :
    graphPrincipalCurvatures u z =
      (tangentShapeOperator_isSymmetric hu).eigenvalues
        (finrank_range_fderiv_graphSurface
          ((hu.of_le one_le_two).differentiableAt one_ne_zero)) := by
  classical
  simp [graphPrincipalCurvatures, hu]

/-- Outside the $C^2$ locus, `graphPrincipalCurvatures u z` defaults to `0`. -/
theorem graphPrincipalCurvatures_of_not_contDiffAt {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : ¬ ContDiffAt ℝ 2 u z) :
    graphPrincipalCurvatures u z = 0 := by
  classical
  simp [graphPrincipalCurvatures, hu]

/-- The principal curvatures are ordered decreasingly:
`graphPrincipalCurvatures u z 1 ≤ graphPrincipalCurvatures u z 0`. -/
theorem graphPrincipalCurvatures_antitone (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    Antitone (graphPrincipalCurvatures u z) := by
  by_cases hu : ContDiffAt ℝ 2 u z
  · rw [graphPrincipalCurvatures_of_contDiffAt hu]
    exact (tangentShapeOperator_isSymmetric hu).eigenvalues_antitone _
  · rw [graphPrincipalCurvatures_of_not_contDiffAt hu]
    exact antitone_const

/-- Sum of principal curvatures equals the trace of the negative Weingarten matrix. -/
theorem graphPrincipalCurvatures_sum {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u z) :
    graphPrincipalCurvatures u z 0 + graphPrincipalCurvatures u z 1 =
      (-ParametricSurface.weingartenMatrix (graphSurface u) z).trace := by
  have hdiff : DifferentiableAt ℝ u z := (hu.of_le one_le_two).differentiableAt one_ne_zero
  have hfin2 := finrank_range_fderiv_graphSurface hdiff
  have hSymm := tangentShapeOperator_isSymmetric hu
  let T := tangentShapeOperator hdiff
  let eb := (hSymm.eigenvectorBasis hfin2).toBasis
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let φ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (fderiv ℝ (graphSurface u) z).range :=
    LinearEquiv.ofInjective
      (fderiv ℝ (graphSurface u) z : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (injective_fderiv_graphSurface hdiff)
  let S := TauCeti.shapeOperator (graphSurface u) z
    (ParametricSurface.unitNormal (graphSurface u) z)
  have hsum_eig : graphPrincipalCurvatures u z 0 + graphPrincipalCurvatures u z 1 =
      LinearMap.trace ℝ (fderiv ℝ (graphSurface u) z).range T := by
    rw [graphPrincipalCurvatures_of_contDiffAt hu, LinearMap.trace_eq_matrix_trace ℝ eb T,
      hSymm.toMatrix_eigenvectorBasis hfin2, Matrix.trace_diagonal, Fin.sum_univ_two]
    rfl
  rw [hsum_eig]
  change LinearMap.trace ℝ _ (φ.conj S) = _
  rw [LinearMap.trace_conj' S φ, LinearMap.trace_eq_matrix_trace ℝ b S,
    ParametricSurface.weingartenMatrix_eq_neg_toMatrix_shapeOperator (contDiffAt_graphSurface hu),
    neg_neg]

/-- Product of principal curvatures equals the determinant of the negative Weingarten matrix. -/
theorem graphPrincipalCurvatures_mul {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u z) :
    graphPrincipalCurvatures u z 0 * graphPrincipalCurvatures u z 1 =
      (-ParametricSurface.weingartenMatrix (graphSurface u) z).det := by
  have hdiff : DifferentiableAt ℝ u z := (hu.of_le one_le_two).differentiableAt one_ne_zero
  have hfin2 := finrank_range_fderiv_graphSurface hdiff
  have hSymm := tangentShapeOperator_isSymmetric hu
  let T := tangentShapeOperator hdiff
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let φ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (fderiv ℝ (graphSurface u) z).range :=
    LinearEquiv.ofInjective
      (fderiv ℝ (graphSurface u) z : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (injective_fderiv_graphSurface hdiff)
  let S := TauCeti.shapeOperator (graphSurface u) z
    (ParametricSurface.unitNormal (graphSurface u) z)
  have hprod_eig : graphPrincipalCurvatures u z 0 * graphPrincipalCurvatures u z 1 =
      LinearMap.det T := by
    rw [graphPrincipalCurvatures_of_contDiffAt hu, hSymm.det_eq_prod_eigenvalues hfin2,
      Fin.prod_univ_two]
    rfl
  rw [hprod_eig]
  have hconj : T = (φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) ∘ₗ S ∘ₗ
      (φ.symm : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    ext v; simp [T, tangentShapeOperator, φ, S, LinearEquiv.conj_apply]
  rw [hconj, LinearMap.det_conj S φ, ← LinearMap.det_toMatrix b S,
    ParametricSurface.weingartenMatrix_eq_neg_toMatrix_shapeOperator (contDiffAt_graphSurface hu),
    neg_neg]

/-- Determinant of `otPDEMatrix a u z` factors as `(1 + a * κ₁) * (1 + a * κ₂)`. -/
theorem otPDEMatrix_det_eq_prod_principalCurvatures (a : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u z) :
    (otPDEMatrix a u z).det =
      (1 + a * graphPrincipalCurvatures u z 0) * (1 + a * graphPrincipalCurvatures u z 1) := by
  set W := -ParametricSurface.weingartenMatrix (graphSurface u) z
  have hsum := graphPrincipalCurvatures_sum hu
  have hmul := graphPrincipalCurvatures_mul hu
  have hdet2 : (1 + a • W).det = 1 + a * W.trace + a ^ 2 * W.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte]
    ring
  rw [otPDEMatrix_eq_one_add_smul_neg_weingartenMatrix a hu, hdet2, ← hsum, ← hmul]
  ring

/-- Trace of `otPDEMatrix a u z` equals `(1 + a * κ₁) + (1 + a * κ₂)`. -/
theorem otPDEMatrix_trace_eq_sum_principalCurvatures (a : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u z) :
    (otPDEMatrix a u z).trace =
      (1 + a * graphPrincipalCurvatures u z 0) + (1 + a * graphPrincipalCurvatures u z 1) := by
  have hsum := graphPrincipalCurvatures_sum hu
  rw [otPDEMatrix_eq_one_add_smul_neg_weingartenMatrix a hu, Matrix.trace_add, Matrix.trace_one,
    Matrix.trace_smul, Fintype.card_fin, smul_eq_mul, ← hsum]
  norm_num; ring

/-- At a critical point (`gradient u z = 0`), `-ParametricSurface.weingartenMatrix` coincides with
`hessianMatrix u z`. -/
theorem neg_weingartenMatrix_graphSurface_of_gradient_eq_zero
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u z) (hg : gradient u z = 0) :
    -ParametricSurface.weingartenMatrix (graphSurface u) z = hessianMatrix u z := by
  rw [neg_weingartenMatrix_graphSurface hu, hg]
  ext i j; simp

/-- At a $C^2$ critical point (`gradient u z = 0`), the sum of principal curvatures equals the
trace of `hessianMatrix u z`. -/
theorem graphPrincipalCurvatures_sum_of_gradient_eq_zero
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u z) (hg : gradient u z = 0) :
    graphPrincipalCurvatures u z 0 + graphPrincipalCurvatures u z 1 =
      (hessianMatrix u z).trace := by
  rw [graphPrincipalCurvatures_sum hu, neg_weingartenMatrix_graphSurface_of_gradient_eq_zero hu hg]

/-- At a $C^2$ critical point (`gradient u z = 0`), the product of principal curvatures equals the
determinant of `hessianMatrix u z`. -/
theorem graphPrincipalCurvatures_mul_of_gradient_eq_zero
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u z) (hg : gradient u z = 0) :
    graphPrincipalCurvatures u z 0 * graphPrincipalCurvatures u z 1 =
      (hessianMatrix u z).det := by
  rw [graphPrincipalCurvatures_mul hu, neg_weingartenMatrix_graphSurface_of_gradient_eq_zero hu hg]

/-- At a $C^2$ critical point (`gradient u z = 0`) with diagonal Hessian
`Matrix.diagonal ![d₀, d₁]`, the unordered set of principal curvatures equals `{d₀, d₁}`. -/
theorem graphPrincipalCurvatures_pair_eq_of_gradient_eq_zero_of_diagonal
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    {d₀ d₁ : ℝ} (hu : ContDiffAt ℝ 2 u z) (hg : gradient u z = 0)
    (hH : hessianMatrix u z = Matrix.diagonal ![d₀, d₁]) :
    ({graphPrincipalCurvatures u z 0, graphPrincipalCurvatures u z 1} : Set ℝ) = {d₀, d₁} := by
  set κ₀ := graphPrincipalCurvatures u z 0
  set κ₁ := graphPrincipalCurvatures u z 1
  have hsum : κ₀ + κ₁ = d₀ + d₁ := by
    rw [graphPrincipalCurvatures_sum_of_gradient_eq_zero hu hg, hH, Matrix.trace_diagonal,
      Fin.sum_univ_two]; simp
  have hmul : κ₀ * κ₁ = d₀ * d₁ := by
    rw [graphPrincipalCurvatures_mul_of_gradient_eq_zero hu hg, hH, Matrix.det_diagonal,
      Fin.prod_univ_two]; simp
  have hquad : (κ₀ - d₀) * (κ₀ - d₁) = 0 := by
    linear_combination κ₀ * hsum - hmul
  rcases mul_eq_zero.mp hquad with h0 | h1
  · have hk0 : κ₀ = d₀ := sub_eq_zero.mp h0
    have hk1 : κ₁ = d₁ := by linarith
    rw [hk0, hk1]
  · have hk0 : κ₀ = d₁ := sub_eq_zero.mp h1
    have hk1 : κ₁ = d₀ := by linarith
    rw [hk0, hk1, Set.pair_comm]

/-- At a $C^2$ critical point (`gradient u z = 0`) with diagonal Hessian
`Matrix.diagonal ![d₀, d₁]`, the maximum principal curvature magnitude equals `max |d₀| |d₁|`. -/
theorem max_abs_graphPrincipalCurvatures_eq_of_gradient_eq_zero_of_diagonal
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    {d₀ d₁ : ℝ} (hu : ContDiffAt ℝ 2 u z) (hg : gradient u z = 0)
    (hH : hessianMatrix u z = Matrix.diagonal ![d₀, d₁]) :
    max |graphPrincipalCurvatures u z 0| |graphPrincipalCurvatures u z 1| = max |d₀| |d₁| := by
  have hset := graphPrincipalCurvatures_pair_eq_of_gradient_eq_zero_of_diagonal hu hg hH
  have hmem : graphPrincipalCurvatures u z 0 ∈ ({d₀, d₁} : Set ℝ) := by
    rw [← hset]; exact Set.mem_insert _ _
  have hsum : graphPrincipalCurvatures u z 0 + graphPrincipalCurvatures u z 1 = d₀ + d₁ := by
    rw [graphPrincipalCurvatures_sum_of_gradient_eq_zero hu hg, hH, Matrix.trace_diagonal,
      Fin.sum_univ_two]; simp
  rcases hmem with hk0 | hk0
  · have hk1 : graphPrincipalCurvatures u z 1 = d₁ := by linarith
    rw [hk0, hk1]
  · have hk0' : graphPrincipalCurvatures u z 0 = d₁ := Set.mem_singleton_iff.mp hk0
    have hk1 : graphPrincipalCurvatures u z 1 = d₀ := by linarith
    rw [hk0', hk1, max_comm]

/-! ### Special Lagrangian Curvature Equation and Two-Branch Characterization -/

/-- Special Lagrangian curvature phase $\arctan \kappa_1 + \arctan \kappa_2$ of the graphical
surface $\mathcal{M} = \{(z, u(z))\} \subset \mathbb{R}^3$ at `z`. -/
def specialLagrangianPhase (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arctan (graphPrincipalCurvatures u z 0) + Real.arctan (graphPrincipalCurvatures u z 1)

theorem specialLagrangianPhase_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    specialLagrangianPhase u z =
      Real.arctan (graphPrincipalCurvatures u z 0) +
        Real.arctan (graphPrincipalCurvatures u z 1) := by rfl

/-- Smooth classical graphical solution of the two-dimensional special Lagrangian curvature
equation $\arctan \kappa_1 + \arctan \kappa_2 = \Theta$ on $\Omega \subseteq \mathbb{R}^2$. -/
def IsSmoothSLCESolution (Θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ u Ω ∧ ∀ z ∈ Ω, specialLagrangianPhase u z = Θ

theorem isSmoothSLCESolution_def (Θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsSmoothSLCESolution Θ Ω u ↔
      ContDiffOn ℝ ∞ u Ω ∧ ∀ z ∈ Ω, specialLagrangianPhase u z = Θ := by rfl

private theorem one_add_tan_mul_eq_cos_sub_div {Θ κ : ℝ} (hcosΘ : Real.cos Θ ≠ 0) :
    1 + Real.tan Θ * κ =
      Real.cos (Θ - Real.arctan κ) / (Real.cos Θ * Real.cos (Real.arctan κ)) := by
  have hcos_arc : Real.cos (Real.arctan κ) ≠ 0 := (Real.cos_arctan_pos κ).ne'
  conv_lhs => rw [← Real.tan_arctan κ]
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.cos_sub]
  field_simp [hcosΘ, hcos_arc]

private theorem cos_sub_mul_cos_sub_sub_cos_mul_cos (Θ θ₀ θ₁ : ℝ) :
    Real.cos (Θ - θ₀) * Real.cos (Θ - θ₁) - Real.cos θ₀ * Real.cos θ₁ =
      Real.sin Θ * Real.sin ((θ₀ + θ₁) - Θ) := by
  have hsc := Real.sin_sq_add_cos_sq Θ
  rw [Real.cos_sub, Real.cos_sub, Real.sin_sub, Real.sin_add, Real.cos_add]
  linear_combination (Real.cos θ₀ * Real.cos θ₁) * hsc

/-- **Pointwise two-branch characterization.** For $\Theta \in (0, \pi/2)$ and any $C^2$ point `z`,
$\det(\mathrm{otPDEMatrix}(\tan\Theta, u, z)) = 1 / \cos^2\Theta$ holds if and only if
`specialLagrangianPhase u z = Θ` or `specialLagrangianPhase u z = Θ - Real.pi`. -/
theorem otPDEMatrix_det_eq_inv_cos_sq_iff {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u z) :
    (otPDEMatrix (Real.tan Θ) u z).det = 1 / Real.cos Θ ^ 2 ↔
      specialLagrangianPhase u z = Θ ∨ specialLagrangianPhase u z = Θ - Real.pi := by
  have hcosΘ_pos : 0 < Real.cos Θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1, Real.pi_pos], hΘ.2⟩
  have hsinΘ_pos : 0 < Real.sin Θ :=
    Real.sin_pos_of_pos_of_lt_pi hΘ.1 (by linarith [hΘ.2, Real.pi_pos])
  set κ₀ := graphPrincipalCurvatures u z 0
  set κ₁ := graphPrincipalCurvatures u z 1
  set θ₀ := Real.arctan κ₀
  set θ₁ := Real.arctan κ₁
  have hcos0_ne : Real.cos θ₀ ≠ 0 := (Real.cos_arctan_pos κ₀).ne'
  have hcos1_ne : Real.cos θ₁ ≠ 0 := (Real.cos_arctan_pos κ₁).ne'
  have hcosΘ_ne : Real.cos Θ ≠ 0 := hcosΘ_pos.ne'
  have hθ0_mem := Real.arctan_mem_Ioo κ₀
  have hθ1_mem := Real.arctan_mem_Ioo κ₁
  rw [otPDEMatrix_det_eq_prod_principalCurvatures (Real.tan Θ) hu,
    one_add_tan_mul_eq_cos_sub_div hcosΘ_ne, one_add_tan_mul_eq_cos_sub_div hcosΘ_ne]
  change (Real.cos (Θ - θ₀) / (Real.cos Θ * Real.cos θ₀)) *
      (Real.cos (Θ - θ₁) / (Real.cos Θ * Real.cos θ₁)) = 1 / Real.cos Θ ^ 2 ↔
    specialLagrangianPhase u z = Θ ∨ specialLagrangianPhase u z = Θ - Real.pi
  rw [specialLagrangianPhase_def]
  change (Real.cos (Θ - θ₀) / (Real.cos Θ * Real.cos θ₀)) *
      (Real.cos (Θ - θ₁) / (Real.cos Θ * Real.cos θ₁)) = 1 / Real.cos Θ ^ 2 ↔
    θ₀ + θ₁ = Θ ∨ θ₀ + θ₁ = Θ - Real.pi
  have hdet_iff : (Real.cos (Θ - θ₀) / (Real.cos Θ * Real.cos θ₀)) *
      (Real.cos (Θ - θ₁) / (Real.cos Θ * Real.cos θ₁)) = 1 / Real.cos Θ ^ 2 ↔
      Real.cos (Θ - θ₀) * Real.cos (Θ - θ₁) - Real.cos θ₀ * Real.cos θ₁ = 0 := by
    constructor <;> intro h <;> field_simp [hcos0_ne, hcos1_ne, hcosΘ_ne] at h ⊢ <;> linarith
  rw [hdet_iff, cos_sub_mul_cos_sub_sub_cos_mul_cos, mul_eq_zero, or_iff_right hsinΘ_pos.ne']
  set ψ := (θ₀ + θ₁) - Θ
  have hψ_gt : -(3 * Real.pi / 2) < ψ := by linarith [hθ0_mem.1, hθ1_mem.1, hΘ.2]
  have hψ_lt : ψ < Real.pi := by linarith [hθ0_mem.2, hθ1_mem.2, hΘ.1]
  constructor
  · intro hsin
    rcases lt_trichotomy ψ (-Real.pi) with hlt_npi | heq_npi | hgt_npi
    · exfalso
      have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -(ψ + Real.pi))
        (by linarith [Real.pi_pos] : -(ψ + Real.pi) < Real.pi)
      rw [Real.sin_neg, Real.sin_add_pi, neg_neg] at hpos
      linarith
    · right; linarith
    · rcases lt_trichotomy ψ 0 with hlt_zero | heq_zero | hgt_zero
      · exfalso
        have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt_zero) (by linarith)
        rw [Real.sin_neg] at hpos
        linarith
      · left; linarith
      · exfalso
        linarith [Real.sin_pos_of_pos_of_lt_pi hgt_zero hψ_lt]
  · rintro (h0 | hnpi)
    · rw [(by linarith : ψ = 0), Real.sin_zero]
    · rw [(by linarith : ψ = -Real.pi), Real.sin_neg, Real.sin_pi, neg_zero]

private theorem trace_pos_of_specialLagrangianPhase_eq {Θ : ℝ}
    (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u z)
    (hphase : specialLagrangianPhase u z = Θ) :
    0 < (otPDEMatrix (Real.tan Θ) u z).trace := by
  have hcosΘ_pos : 0 < Real.cos Θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1, Real.pi_pos], hΘ.2⟩
  set κ₀ := graphPrincipalCurvatures u z 0
  set κ₁ := graphPrincipalCurvatures u z 1
  set θ₀ := Real.arctan κ₀
  set θ₁ := Real.arctan κ₁
  have hcos0_pos : 0 < Real.cos θ₀ := Real.cos_arctan_pos κ₀
  have hcos1_pos : 0 < Real.cos θ₁ := Real.cos_arctan_pos κ₁
  rw [specialLagrangianPhase_def] at hphase
  rw [otPDEMatrix_trace_eq_sum_principalCurvatures (Real.tan Θ) hu,
    one_add_tan_mul_eq_cos_sub_div hcosΘ_pos.ne', one_add_tan_mul_eq_cos_sub_div hcosΘ_pos.ne']
  change 0 < Real.cos (Θ - θ₀) / (Real.cos Θ * Real.cos θ₀) +
    Real.cos (Θ - θ₁) / (Real.cos Θ * Real.cos θ₁)
  rw [(by linarith : Θ - θ₀ = θ₁), (by linarith : Θ - θ₁ = θ₀)]
  positivity

private theorem trace_neg_of_specialLagrangianPhase_eq_sub_pi {Θ : ℝ}
    (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u z)
    (hphase : specialLagrangianPhase u z = Θ - Real.pi) :
    (otPDEMatrix (Real.tan Θ) u z).trace < 0 := by
  have hcosΘ_pos : 0 < Real.cos Θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1, Real.pi_pos], hΘ.2⟩
  set κ₀ := graphPrincipalCurvatures u z 0
  set κ₁ := graphPrincipalCurvatures u z 1
  set θ₀ := Real.arctan κ₀
  set θ₁ := Real.arctan κ₁
  have hcos0_pos : 0 < Real.cos θ₀ := Real.cos_arctan_pos κ₀
  have hcos1_pos : 0 < Real.cos θ₁ := Real.cos_arctan_pos κ₁
  rw [specialLagrangianPhase_def] at hphase
  rw [otPDEMatrix_trace_eq_sum_principalCurvatures (Real.tan Θ) hu,
    one_add_tan_mul_eq_cos_sub_div hcosΘ_pos.ne', one_add_tan_mul_eq_cos_sub_div hcosΘ_pos.ne']
  change Real.cos (Θ - θ₀) / (Real.cos Θ * Real.cos θ₀) +
    Real.cos (Θ - θ₁) / (Real.cos Θ * Real.cos θ₁) < 0
  rw [(by linarith : Θ - θ₀ = θ₁ + Real.pi), (by linarith : Θ - θ₁ = θ₀ + Real.pi),
    Real.cos_add_pi, Real.cos_add_pi]
  have hp0 : 0 < Real.cos θ₁ / (Real.cos Θ * Real.cos θ₀) := by positivity
  have hp1 : 0 < Real.cos θ₀ / (Real.cos Θ * Real.cos θ₁) := by positivity
  linarith [neg_div (Real.cos Θ * Real.cos θ₀) (Real.cos θ₁),
    neg_div (Real.cos Θ * Real.cos θ₁) (Real.cos θ₀)]

/-- **Positive-trace branch selection.** For $\Theta \in (0, \pi/2)$ and `ContDiffAt ℝ 2 u z`,
`specialLagrangianPhase u z = Θ` holds if and only if
`(otPDEMatrix (Real.tan Θ) u z).det = 1 / Real.cos Θ ^ 2` and
`0 < (otPDEMatrix (Real.tan Θ) u z).trace`. -/
theorem specialLagrangianPhase_eq_iff_det_and_trace_pos {Θ : ℝ}
    (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u z) :
    specialLagrangianPhase u z = Θ ↔
      (otPDEMatrix (Real.tan Θ) u z).det = 1 / Real.cos Θ ^ 2 ∧
        0 < (otPDEMatrix (Real.tan Θ) u z).trace := by
  refine ⟨fun hphase ↦ ⟨(otPDEMatrix_det_eq_inv_cos_sq_iff hΘ hu).mpr (Or.inl hphase),
    trace_pos_of_specialLagrangianPhase_eq hΘ hu hphase⟩, ?_⟩
  rintro ⟨hdet, htr_pos⟩
  rcases (otPDEMatrix_det_eq_inv_cos_sq_iff hΘ hu).mp hdet with hphase | hphase_neg
  · exact hphase
  · exfalso; linarith [trace_neg_of_specialLagrangianPhase_eq_sub_pi hΘ hu hphase_neg]

/-- **Negative-trace branch selection.** For $\Theta \in (0, \pi/2)$ and `ContDiffAt ℝ 2 u z`,
`specialLagrangianPhase u z = Θ - Real.pi` holds if and only if
`(otPDEMatrix (Real.tan Θ) u z).det = 1 / Real.cos Θ ^ 2` and
`(otPDEMatrix (Real.tan Θ) u z).trace < 0`. -/
theorem specialLagrangianPhase_eq_sub_pi_iff_det_and_trace_neg {Θ : ℝ}
    (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u z) :
    specialLagrangianPhase u z = Θ - Real.pi ↔
      (otPDEMatrix (Real.tan Θ) u z).det = 1 / Real.cos Θ ^ 2 ∧
        (otPDEMatrix (Real.tan Θ) u z).trace < 0 := by
  refine ⟨fun hphase ↦ ⟨(otPDEMatrix_det_eq_inv_cos_sq_iff hΘ hu).mpr (Or.inr hphase),
    trace_neg_of_specialLagrangianPhase_eq_sub_pi hΘ hu hphase⟩, ?_⟩
  rintro ⟨hdet, htr_neg⟩
  rcases (otPDEMatrix_det_eq_inv_cos_sq_iff hΘ hu).mp hdet with hphase | hphase_neg
  · exfalso; linarith [trace_pos_of_specialLagrangianPhase_eq hΘ hu hphase]
  · exact hphase_neg

/-! ### Connected Dichotomy, Ball Bridge, and $c$-Convexity Bridge -/

/-- **Bridge under positive trace.** On any open domain $\Omega \subseteq \mathbb{R}^2$, a smooth
solution of the relativistic optimal transport PDE with $a = \tan\Theta$ and
$\lambda = 1 / \cos^2\Theta$ whose PDE matrix has positive trace throughout $\Omega$ is a smooth
solution of the special Lagrangian curvature equation with phase $\Theta$. -/
theorem isSmoothSLCESolution_of_isSmoothOTSolution_of_trace_pos {Θ : ℝ}
    (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hot : IsSmoothOTSolution (Real.tan Θ) (1 / Real.cos Θ ^ 2) Ω u)
    (htr : ∀ z ∈ Ω, 0 < (otPDEMatrix (Real.tan Θ) u z).trace) :
    IsSmoothSLCESolution Θ Ω u := by
  rcases (isSmoothOTSolution_def _ _ _ _).mp hot with ⟨hu_cd, hdet⟩
  rw [isSmoothSLCESolution_def]
  refine ⟨hu_cd, fun z hz ↦ ?_⟩
  have hu2 : ContDiffAt ℝ 2 u z := (hu_cd.contDiffAt (hΩ.mem_nhds hz)).of_le (by simp)
  exact (specialLagrangianPhase_eq_iff_det_and_trace_pos hΘ hu2).mpr ⟨hdet z hz, htr z hz⟩

private theorem continuousOn_otPDEMatrix_trace (a : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) :
    ContinuousOn (fun z ↦ (otPDEMatrix a u z).trace) Ω := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have hu_at : ContDiffAt ℝ ∞ u z := hu.contDiffAt (hΩ.mem_nhds hz)
  have hu3 : ContDiffAt ℝ 3 u z := hu_at.of_le (by simp)
  have hfderiv : ContDiffAt ℝ 2 (fderiv ℝ u) z := hu3.fderiv_right (by norm_num)
  have hgrad : ContDiffAt ℝ 2 (gradient u) z := by
    change ContDiffAt ℝ 2
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm ∘ fderiv ℝ u) z
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.contDiffAt.comp z
      hfderiv
  have hg_cont : ContinuousAt (gradient u) z := hgrad.continuousAt
  have hg_comp_cont : ∀ i : Fin 2, ContinuousAt (fun y ↦ gradient u y i) z := fun i ↦
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).continuous.continuousAt.comp hg_cont
  have hhess_cont : ∀ i j : Fin 2, ContinuousAt (fun y ↦ hessianMatrix u y i j) z := fun i j ↦ by
    have hgi : ContDiffAt ℝ 2 (fun y ↦ gradient u y i) z :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).contDiff.contDiffAt.comp z hgrad
    have hfgi1 : ContDiffAt ℝ 1 (fderiv ℝ (fun y ↦ gradient u y i)) z :=
      hgi.fderiv_right (by norm_num)
    have hfun : (fun y ↦ hessianMatrix u y i j) =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘
          fderiv ℝ (fun y ↦ gradient u y i) := by
      funext y; simp [hessianMatrix_apply]
    rw [hfun]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.continuousAt.comp
      hfgi1.continuousAt
  have hq_cont : ContinuousAt (fun y ↦ 1 + ‖gradient u y‖ ^ 2) z :=
    continuousAt_const.add ((continuous_norm.continuousAt.comp hg_cont).pow 2)
  have hq_ne : 1 + ‖gradient u z‖ ^ 2 ≠ 0 := by positivity
  have hsqrt_ne : √(1 + ‖gradient u z‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcoef_cont : ContinuousAt (fun y ↦ a / √(1 + ‖gradient u y‖ ^ 2)) z :=
    continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp hq_cont) hsqrt_ne
  have hinvq_cont : ContinuousAt (fun y ↦ 1 / (1 + ‖gradient u y‖ ^ 2)) z :=
    continuousAt_const.div hq_cont hq_ne
  have h00_eq : (fun y ↦ otPDEMatrix a u y 0 0) = fun y ↦
      (a / √(1 + ‖gradient u y‖ ^ 2)) *
        ((1 - (1 / (1 + ‖gradient u y‖ ^ 2)) * (gradient u y 0 * gradient u y 0)) *
            hessianMatrix u y 0 0 +
          (0 - (1 / (1 + ‖gradient u y‖ ^ 2)) * (gradient u y 0 * gradient u y 1)) *
            hessianMatrix u y 1 0) + 1 := by
    funext y; rw [otPDEMatrix_def]; dsimp only
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply]
  have h11_eq : (fun y ↦ otPDEMatrix a u y 1 1) = fun y ↦
      (a / √(1 + ‖gradient u y‖ ^ 2)) *
        ((0 - (1 / (1 + ‖gradient u y‖ ^ 2)) * (gradient u y 1 * gradient u y 0)) *
            hessianMatrix u y 0 1 +
          (1 - (1 / (1 + ‖gradient u y‖ ^ 2)) * (gradient u y 1 * gradient u y 1)) *
            hessianMatrix u y 1 1) + 1 := by
    funext y; rw [otPDEMatrix_def]; dsimp only
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply]
  have h00_cont : ContinuousAt (fun y ↦ otPDEMatrix a u y 0 0) z := by
    rw [h00_eq]
    exact (hcoef_cont.mul (((continuousAt_const.sub (hinvq_cont.mul
      ((hg_comp_cont 0).mul (hg_comp_cont 0)))).mul (hhess_cont 0 0)).add
      ((continuousAt_const.sub (hinvq_cont.mul ((hg_comp_cont 0).mul (hg_comp_cont 1)))).mul
        (hhess_cont 1 0)))).add continuousAt_const
  have h11_cont : ContinuousAt (fun y ↦ otPDEMatrix a u y 1 1) z := by
    rw [h11_eq]
    exact (hcoef_cont.mul (((continuousAt_const.sub (hinvq_cont.mul
      ((hg_comp_cont 1).mul (hg_comp_cont 0)))).mul (hhess_cont 0 1)).add
      ((continuousAt_const.sub (hinvq_cont.mul ((hg_comp_cont 1).mul (hg_comp_cont 1)))).mul
        (hhess_cont 1 1)))).add continuousAt_const
  have htr_eq : (fun y ↦ (otPDEMatrix a u y).trace) =
      fun y ↦ otPDEMatrix a u y 0 0 + otPDEMatrix a u y 1 1 :=
    funext fun y ↦ Matrix.trace_fin_two (otPDEMatrix a u y)
  rw [htr_eq]; exact h00_cont.add h11_cont

/-- **Ball bridge from center trace positivity.** On any open ball
$B_\eta(z_0) \subset \mathbb{R}^2$ ($\eta > 0$), if $u$ is a smooth solution of the relativistic
optimal transport PDE with $a = \tan\Theta$ and $\lambda = 1 / \cos^2\Theta$ and
`0 < (otPDEMatrix (Real.tan Θ) u z₀).trace` at the center $z_0$, then $u$ is a smooth solution of
the special Lagrangian curvature equation with phase $\Theta$ throughout $B_\eta(z_0)$. -/
theorem isSmoothSLCESolution_on_ball_of_isSmoothOTSolution_of_center_trace_pos {Θ : ℝ}
    (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) (z₀ : EuclideanSpace ℝ (Fin 2)) {η : ℝ} (hη : 0 < η)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hot : IsSmoothOTSolution (Real.tan Θ) (1 / Real.cos Θ ^ 2) (Metric.ball z₀ η) u)
    (htr₀ : 0 < (otPDEMatrix (Real.tan Θ) u z₀).trace) :
    IsSmoothSLCESolution Θ (Metric.ball z₀ η) u := by
  rcases (isSmoothOTSolution_def _ _ _ _).mp hot with ⟨hu_cd, hdet⟩
  let B := Metric.ball z₀ η
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hz₀_mem : z₀ ∈ B := Metric.mem_ball_self hη
  have hcont : ContinuousOn (fun z ↦ (otPDEMatrix (Real.tan Θ) u z).trace) B :=
    continuousOn_otPDEMatrix_trace (Real.tan Θ) hB_open hu_cd
  have htr_ne_zero : ∀ z ∈ B, (otPDEMatrix (Real.tan Θ) u z).trace ≠ 0 := fun z hz ↦ by
    have hu2 : ContDiffAt ℝ 2 u z := (hu_cd.contDiffAt (hB_open.mem_nhds hz)).of_le (by simp)
    rcases (otPDEMatrix_det_eq_inv_cos_sq_iff hΘ hu2).mp (hdet z hz) with hpos | hneg
    · exact (trace_pos_of_specialLagrangianPhase_eq hΘ hu2 hpos).ne'
    · exact (trace_neg_of_specialLagrangianPhase_eq_sub_pi hΘ hu2 hneg).ne
  refine isSmoothSLCESolution_of_isSmoothOTSolution_of_trace_pos hΘ hB_open hot fun z hz ↦ ?_
  by_contra hnot_pos
  obtain ⟨w, hw_mem, hw_zero⟩ := (convex_ball z₀ η).isPreconnected.intermediate_value hz hz₀_mem
    hcont ⟨not_lt.mp hnot_pos, htr₀.le⟩
  exact htr_ne_zero w hw_mem hw_zero

private theorem second_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {f'' : ℝ}
    (hmin : IsLocalMin f 0) (hf_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t)
    (hf0 : HasDerivAt f 0 0) (hf'' : HasDerivAt (deriv f) f'' 0) : 0 ≤ f'' := by
  by_contra hneg; push Not at hneg
  have hev_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (deriv f (0 + t) - deriv f 0) < 0 :=
    hf''.tendsto_slope_zero_right.eventually (gt_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff] at hev_neg
  obtain ⟨U, hU_mem, hU_prop⟩ := Filter.Eventually.exists_mem
    (((show ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t from hmin)).and (hf_diff.and hev_neg))
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hU_mem
  let t := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_lt : t < δ := half_lt_self hδ_pos
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt
  have hIcc_sub : Set.Icc 0 t ⊆ U := fun s hs ↦ hball_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact hs.2.trans_lt ht_lt
  have hf_cont : ContinuousOn f (Set.Icc 0 t) := fun s hs ↦
    ((hU_prop s (hIcc_sub hs)).2.1).continuousAt.continuousWithinAt
  have hf_d : DifferentiableOn ℝ f (Set.Ioo 0 t) := fun s hs ↦
    ((hU_prop s (hIcc_sub (Set.Ioo_subset_Icc_self hs))).2.1).differentiableWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f ht_pos hf_cont hf_d
  rw [sub_zero] at hc_eq
  have hslope_nonneg : 0 ≤ (f t - f 0) / t :=
    div_nonneg (sub_nonneg.mpr (hU_prop t (hball_sub ht_ball)).1) ht_pos.le
  have hc_slope := (hU_prop c (hIcc_sub (Set.Ioo_subset_Icc_self hc_mem))).2.2 hc_mem.1
  rw [zero_add, hf0.deriv, sub_zero] at hc_slope
  have hc_deriv_neg : deriv f c < 0 := by
    have hmul := mul_lt_mul_of_pos_left hc_slope hc_mem.1
    rwa [mul_inv_cancel_left₀ hc_mem.1.ne', mul_zero] at hmul
  linarith

private theorem hasGradientAt_capShift {R : ℝ} {y₀ z : EuclideanSpace ℝ (Fin 2)}
    (h : ‖z - y₀‖ < R) (b : ℝ) :
    HasGradientAt (fun x ↦ √(R ^ 2 - ‖x - y₀‖ ^ 2) + b)
      (-(1 / √(R ^ 2 - ‖z - y₀‖ ^ 2)) • (z - y₀)) z := by
  have hrad_pos : 0 < R ^ 2 - ‖z - y₀‖ ^ 2 := by nlinarith [norm_nonneg (z - y₀)]
  set S : ℝ := √(R ^ 2 - ‖z - y₀‖ ^ 2)
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  have hf_sub : HasFDerivAt (fun x ↦ x - y₀) (ContinuousLinearMap.id ℝ _) z :=
    (hasFDerivAt_id z).sub_const y₀
  have hf_nsq : HasFDerivAt (fun x ↦ ‖x - y₀‖ ^ 2) ((2 : ℝ) • innerSL ℝ (z - y₀)) z := by
    convert hf_sub.norm_sq using 1; ext v; simp [two_smul]
  have hf_rad : HasFDerivAt (fun x ↦ R ^ 2 - ‖x - y₀‖ ^ 2)
      (-((2 : ℝ) • innerSL ℝ (z - y₀))) z := by
    convert (hasFDerivAt_const (R ^ 2) z).sub hf_nsq using 1; simp
  have hf_add : HasFDerivAt (fun x ↦ √(R ^ 2 - ‖x - y₀‖ ^ 2) + b)
      ((1 / (2 * S)) • (-((2 : ℝ) • innerSL ℝ (z - y₀)))) z := by
    simpa using ((Real.hasDerivAt_sqrt hrad_pos.ne').comp_hasFDerivAt z hf_rad).add_const b
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hf_add using 1; ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, neg_apply, innerSL_apply_apply,
    smul_eq_mul, real_inner_smul_left]
  field_simp [hS_ne]

private theorem contDiffOn_capShift (R : ℝ) (y₀ : EuclideanSpace ℝ (Fin 2)) (b : ℝ) :
    ContDiffOn ℝ ∞ (fun x ↦ √(R ^ 2 - ‖x - y₀‖ ^ 2) + b) (Metric.ball y₀ R) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hrad_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ R ^ 2 - ‖x - y₀‖ ^ 2) =
      fun x ↦ R ^ 2 - ((P0 x - y₀ 0) ^ 2 + (P1 x - y₀ 1) ^ 2) := by
    funext x; rw [norm_sq_fin_two]; rfl
  have hrad_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ R ^ 2 - ‖x - y₀‖ ^ 2) := by
    rw [hrad_eq]
    exact contDiff_const.sub (((P0.contDiff.sub contDiff_const).pow 2).add
      ((P1.contDiff.sub contDiff_const).pow 2))
  have hrad_ne : ∀ x ∈ Metric.ball y₀ R, R ^ 2 - ‖x - y₀‖ ^ 2 ≠ 0 := fun x hx ↦ by
    have hlt : ‖x - y₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    exact (by nlinarith [norm_nonneg (x - y₀)] : 0 < R ^ 2 - ‖x - y₀‖ ^ 2).ne'
  exact (hrad_cd.contDiffOn.sqrt hrad_ne).add contDiffOn_const

private theorem cNormalMap_capShift {R : ℝ} (hR : 0 < R) (a : ℝ)
    {y₀ x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball y₀ R) (b : ℝ) :
    cNormalMap a (fun w ↦ √(R ^ 2 - ‖w - y₀‖ ^ 2) + b) x =
      y₀ + (1 - a / R) • (x - y₀) := by
  have hlt : ‖x - y₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hrad_pos : 0 < R ^ 2 - ‖x - y₀‖ ^ 2 := by nlinarith [norm_nonneg (x - y₀)]
  set S : ℝ := √(R ^ 2 - ‖x - y₀‖ ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hrad_pos
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hR_ne : R ≠ 0 := hR.ne'
  have hS_sq : S ^ 2 = R ^ 2 - ‖x - y₀‖ ^ 2 := Real.sq_sqrt hrad_pos.le
  have hgrad : gradient (fun w ↦ √(R ^ 2 - ‖w - y₀‖ ^ 2) + b) x = (-1 / S) • (x - y₀) := by
    rw [(hasGradientAt_capShift hlt b).gradient, neg_div]
  have hnorm_g : 1 + ‖gradient (fun w ↦ √(R ^ 2 - ‖w - y₀‖ ^ 2) + b) x‖ ^ 2 = (R / S) ^ 2 := by
    rw [hgrad, norm_smul, norm_div, norm_neg, norm_one, Real.norm_of_nonneg hS_pos.le, mul_pow,
      div_pow, one_pow]
    field_simp [hS_ne]; linarith
  have hsqrt_g : √(1 + ‖gradient (fun w ↦ √(R ^ 2 - ‖w - y₀‖ ^ 2) + b) x‖ ^ 2) = R / S := by
    rw [hnorm_g, Real.sqrt_sq (div_pos hR hS_pos).le]
  have hcoef : a / (R / S) * (-1 / S) = -(a / R) := by field_simp [hS_ne, hR_ne]
  rw [cNormalMap_def, hsqrt_g, hgrad, smul_smul, hcoef]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private theorem otPDEMatrix_capShift {R : ℝ} (hR : 0 < R) (a : ℝ)
    {y₀ x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball y₀ R) (b : ℝ) :
    otPDEMatrix a (fun w ↦ √(R ^ 2 - ‖w - y₀‖ ^ 2) + b) x =
      (1 - a / R) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ √(R ^ 2 - ‖w - y₀‖ ^ 2) + b
  have hφ2 : ContDiffAt ℝ 2 φ x :=
    ((contDiffOn_capShift R y₀ b).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).of_le (by simp)
  have hev : cNormalMap a φ =ᶠ[𝓝 x] fun w ↦ (1 - a / R) • w + (a / R) • y₀ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with w hw
    rw [cNormalMap_capShift hR a hw b]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hfd_lin : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 - a / R) • w + (a / R) • y₀)
      ((1 - a / R) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := by
    simpa using ((hasFDerivAt_id x).const_smul (1 - a / R)).add_const ((a / R) • y₀)
  rw [← toMatrix_fderiv_cNormalMap_eq_otPDEMatrix a hφ2,
    (hfd_lin.congr_of_eventuallyEq hev).fderiv]
  ext i j
  simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, Matrix.one_apply,
    PiLp.single_apply]

private theorem dotProduct_hessianMatrix_nonneg_of_isLocalMin
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw : ContDiffOn ℝ ∞ w U)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ U) (hmin : IsLocalMin w z₀)
    (v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ v.ofLp ⬝ᵥ (hessianMatrix w z₀ *ᵥ v.ofLp) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ z₀ + t • v
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_hd : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).smul_const v).const_add z₀
    rwa [one_smul] at h1
  have hγ0 : γ 0 = z₀ := by simp [γ]
  have hmem_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hγ_cont.continuousAt.preimage_mem_nhds (by simpa [hγ0] using hU.mem_nhds hz₀)
  let f : ℝ → ℝ := fun t ↦ w (γ t)
  have hf_min : IsLocalMin f 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t
    have hw_nhds : {x | w z₀ ≤ w x} ∈ 𝓝 z₀ := hmin
    have hpre : γ ⁻¹' {x | w z₀ ≤ w x} ∈ 𝓝 (0 : ℝ) :=
      hγ_cont.continuousAt.preimage_mem_nhds (by rwa [hγ0])
    filter_upwards [hpre] with t ht
    simpa [f, hγ0] using ht
  have hf_hd : ∀ t : ℝ, γ t ∈ U →
      HasDerivAt f (v 0 * gradient w (γ t) 0 + v 1 * gradient w (γ t) 1) t := by
    intro t ht
    have hw_diff : DifferentiableAt ℝ w (γ t) :=
      ((hw.contDiffAt (hU.mem_nhds ht)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt
        one_ne_zero
    have hcomp : HasDerivAt f (inner ℝ (gradient w (γ t)) v) t :=
      hw_diff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hγ_hd t)
    have hval : inner ℝ (gradient w (γ t)) v =
        v 0 * gradient w (γ t) 0 + v 1 * gradient w (γ t) 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
    rwa [hval] at hcomp
  have hf_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t := by
    filter_upwards [hmem_nhds] with t ht
    exact (hf_hd t ht).differentiableAt
  have hgw0 : gradient w z₀ = 0 := by
    have hfz0 := hmin.fderiv_eq_zero
    simp [gradient, hfz0]
  have hf0 : HasDerivAt f 0 0 := by
    have h0 := hf_hd 0 (by simpa [hγ0] using hz₀)
    rw [hγ0, hgw0] at h0
    simpa using h0
  have hderiv_ev : deriv f =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ v 0 * gradient w (γ t) 0 + v 1 * gradient w (γ t) 1 := by
    filter_upwards [hmem_nhds] with t ht
    exact (hf_hd t ht).deriv
  have hw2 : ContDiffAt ℝ 2 w z₀ := (hw.contDiffAt (hU.mem_nhds hz₀)).of_le (by simp)
  have hgrad_cd : ContDiffAt ℝ 1 (gradient w) z₀ := by
    change ContDiffAt ℝ 1
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm ∘ fderiv ℝ w) z₀
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.contDiffAt.comp z₀
      (hw2.fderiv_right (by norm_num))
  have hgi_hd : ∀ i : Fin 2, HasDerivAt (fun t ↦ gradient w (γ t) i)
      (v 0 * hessianMatrix w z₀ i 0 + v 1 * hessianMatrix w z₀ i 1) 0 := fun i ↦ by
    have hgi_cd : ContDiffAt ℝ 1 (fun y ↦ gradient w y i) z₀ :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).contDiff.contDiffAt.comp z₀ hgrad_cd
    have hgi_d : DifferentiableAt ℝ (fun y ↦ gradient w y i) (γ 0) := by
      rw [hγ0]; exact hgi_cd.differentiableAt one_ne_zero
    have hcomp : HasDerivAt ((fun y ↦ gradient w y i) ∘ γ)
        (fderiv ℝ (fun y ↦ gradient w y i) (γ 0) v) 0 :=
      hgi_d.hasFDerivAt.comp_hasDerivAt 0 (hγ_hd 0)
    have hv_sum : v = v 0 • EuclideanSpace.single (0 : Fin 2) 1 +
        v 1 • EuclideanSpace.single (1 : Fin 2) 1 := by ext k; fin_cases k <;> simp
    have hval : fderiv ℝ (fun y ↦ gradient w y i) (γ 0) v =
        v 0 * hessianMatrix w z₀ i 0 + v 1 * hessianMatrix w z₀ i 1 := by
      rw [hγ0]
      conv_lhs => rw [hv_sum]
      rw [map_add, map_smul, map_smul]
      simp [hessianMatrix_apply]
    simpa [Function.comp_def, hval] using hcomp
  have hcomb_hd : HasDerivAt (fun t ↦ v 0 * gradient w (γ t) 0 + v 1 * gradient w (γ t) 1)
      (v.ofLp ⬝ᵥ (hessianMatrix w z₀ *ᵥ v.ofLp)) 0 := by
    convert ((hgi_hd 0).const_mul (v 0)).add ((hgi_hd 1).const_mul (v 1)) using 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  exact second_deriv_nonneg_of_isLocalMin hf_min hf_diff_ev hf0
    (hcomb_hd.congr_of_eventuallyEq hderiv_ev)

private theorem gradient_sub_of_differentiableAt {u φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u y) (hφ : DifferentiableAt ℝ φ y) :
    gradient (fun x ↦ u x - φ x) y = gradient u y - gradient φ y := by
  have hf : HasFDerivAt (fun x ↦ u x - φ x) (fderiv ℝ u y - fderiv ℝ φ y) y :=
    hu.hasFDerivAt.sub hφ.hasFDerivAt
  rw [gradient, gradient, gradient, hf.fderiv, map_sub]

private theorem hessianMatrix_sub_of_open {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {u φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiffOn ℝ ∞ u U) (hφ : ContDiffOn ℝ ∞ φ U)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ U) :
    hessianMatrix (fun x ↦ u x - φ x) z₀ = hessianMatrix u z₀ - hessianMatrix φ z₀ := by
  have hgrad_ev : ∀ i : Fin 2,
      (fun y ↦ gradient (fun x ↦ u x - φ x) y i) =ᶠ[𝓝 z₀]
        fun y ↦ gradient u y i - gradient φ y i := fun i ↦ by
    filter_upwards [hU.mem_nhds hz₀] with y hy
    have hu_d : DifferentiableAt ℝ u y :=
      ((hu.contDiffAt (hU.mem_nhds hy)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt
        one_ne_zero
    have hφ_d : DifferentiableAt ℝ φ y :=
      ((hφ.contDiffAt (hU.mem_nhds hy)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt
        one_ne_zero
    rw [gradient_sub_of_differentiableAt hu_d hφ_d, PiLp.sub_apply]
  ext i j
  have hu2 : ContDiffAt ℝ 2 u z₀ := (hu.contDiffAt (hU.mem_nhds hz₀)).of_le (by simp)
  have hφ2 : ContDiffAt ℝ 2 φ z₀ := (hφ.contDiffAt (hU.mem_nhds hz₀)).of_le (by simp)
  have hu_gi : DifferentiableAt ℝ (fun y ↦ gradient u y i) z₀ := by
    have hg : ContDiffAt ℝ 1 (gradient u) z₀ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.contDiffAt.comp z₀
        (hu2.fderiv_right (by norm_num))
    exact ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).contDiff.contDiffAt.comp z₀
      hg).differentiableAt one_ne_zero
  have hφ_gi : DifferentiableAt ℝ (fun y ↦ gradient φ y i) z₀ := by
    have hg : ContDiffAt ℝ 1 (gradient φ) z₀ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.contDiffAt.comp z₀
        (hφ2.fderiv_right (by norm_num))
    exact ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).contDiff.contDiffAt.comp z₀
      hg).differentiableAt one_ne_zero
  have hf_sub := (hu_gi.hasFDerivAt.sub hφ_gi.hasFDerivAt).congr_of_eventuallyEq (hgrad_ev i)
  rw [hessianMatrix_apply, hf_sub.fderiv]
  simp [hessianMatrix_apply]

/-- **$c$-convexity branch bridge.** On any open domain $\Omega \subseteq \mathbb{R}^2$, if
$u$ is $c$-convex for $a = \tan\Theta$ ($\Theta \in (0, \pi/2)$) and is a smooth solution of the
relativistic optimal transport PDE with $a = \tan\Theta$ and $\lambda = 1 / \cos^2\Theta$, then
$u$ is a smooth solution of the special Lagrangian curvature equation with phase $\Theta$
throughout $\Omega$. -/
theorem isSmoothSLCESolution_of_isSmoothOTSolution_of_isCConvexOn {Θ : ℝ}
    (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hconv : IsCConvexOn (Real.tan Θ) Ω u)
    (hot : IsSmoothOTSolution (Real.tan Θ) (1 / Real.cos Θ ^ 2) Ω u) :
    IsSmoothSLCESolution Θ Ω u := by
  rcases (isSmoothOTSolution_def _ _ _ _).mp hot with ⟨hu_cd, hdet⟩
  have ha_tan : 0 < Real.tan Θ := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hΘ.1 (by linarith [hΘ.2, Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1, Real.pi_pos], hΘ.2⟩)
  set a := Real.tan Θ
  have ha : 0 < a := ha_tan
  refine isSmoothSLCESolution_of_isSmoothOTSolution_of_trace_pos hΘ hΩ hot fun z₀ hz₀ ↦ ?_
  have hu2 : ContDiffAt ℝ 2 u z₀ := (hu_cd.contDiffAt (hΩ.mem_nhds hz₀)).of_le (by simp)
  have htr_ne : (otPDEMatrix a u z₀).trace ≠ 0 := by
    rcases (otPDEMatrix_det_eq_inv_cos_sq_iff hΘ hu2).mp (hdet z₀ hz₀) with hpos | hneg
    · exact (trace_pos_of_specialLagrangianPhase_eq hΘ hu2 hpos).ne'
    · exact (trace_neg_of_specialLagrangianPhase_eq_sub_pi hΘ hu2 hneg).ne
  obtain ⟨y₀, hy₀_mem⟩ := cNormalSet_nonempty_of_isCConvexOn hconv hz₀
  obtain ⟨b, hsup⟩ := mem_cNormalSet_iff.mp hy₀_mem
  rcases (isCSupportAt_def _ _ _ _ _).mp hsup with ⟨_, hle, heq⟩
  change relativisticCost a z₀ y₀ + (b : EReal) = (u z₀ : EReal) at heq
  have hlt : ‖z₀ - y₀‖ < a := by
    by_contra hge
    rw [relativisticCost_of_le (not_lt.mp hge), EReal.bot_add] at heq
    exact EReal.coe_ne_bot (u z₀) heq.symm
  let U : Set (EuclideanSpace ℝ (Fin 2)) := Ω ∩ Metric.ball y₀ a
  have hU_open : IsOpen U := hΩ.inter Metric.isOpen_ball
  have hz₀U : z₀ ∈ U := ⟨hz₀, by simpa [Metric.mem_ball, dist_eq_norm] using hlt⟩
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ √(a ^ 2 - ‖x - y₀‖ ^ 2) + b
  have heq_real : φ z₀ = u z₀ := by
    rw [relativisticCost_of_lt hlt, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
    exact heq
  have hmin : IsLocalMin (fun x ↦ u x - φ x) z₀ := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hz₀U) fun x hx ↦ ?_
    have hlt_x : ‖x - y₀‖ < a := by simpa [Metric.mem_ball, dist_eq_norm] using hx.2
    have hle_x : relativisticCost a x y₀ + (b : EReal) ≤ (u x : EReal) := hle x hx.1
    rw [relativisticCost_of_lt hlt_x, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_x
    change u z₀ - φ z₀ ≤ u x - φ x
    linarith
  have hu_U : ContDiffOn ℝ ∞ u U := hu_cd.mono Set.inter_subset_left
  have hφ_U : ContDiffOn ℝ ∞ φ U := (contDiffOn_capShift a y₀ b).mono Set.inter_subset_right
  have hw_U : ContDiffOn ℝ ∞ (fun x ↦ u x - φ x) U := hu_U.sub hφ_U
  have hu_d : DifferentiableAt ℝ u z₀ := (hu2.of_le one_le_two).differentiableAt one_ne_zero
  have hφ_d : DifferentiableAt ℝ φ z₀ := (hasGradientAt_capShift hlt b).differentiableAt
  have hg_eq : gradient φ z₀ = gradient u z₀ := by
    have hfz := hmin.fderiv_eq_zero
    have hg_sub := gradient_sub_of_differentiableAt hu_d hφ_d
    have hzero : gradient (fun x ↦ u x - φ x) z₀ = 0 := by simp [gradient, hfz]
    exact (sub_eq_zero.mp (hzero ▸ hg_sub).symm).symm
  have hot_φ : otPDEMatrix a φ z₀ = 0 := by
    have h := otPDEMatrix_capShift ha a hz₀U.2 b
    rw [div_self ha.ne', sub_self, zero_smul] at h
    exact h
  set g := gradient u z₀
  set q : ℝ := 1 + ‖g‖ ^ 2
  have hq_pos : 0 < q := by positivity
  have hS_pos : 0 < √q := Real.sqrt_pos.mpr hq_pos
  set H := hessianMatrix (fun x ↦ u x - φ x) z₀
  have hH_sub : H = hessianMatrix u z₀ - hessianMatrix φ z₀ :=
    hessianMatrix_sub_of_open hU_open hu_U hφ_U hz₀U
  have hot_diff : otPDEMatrix a u z₀ =
      (a / √q) • ((1 - (1 / q) • Matrix.vecMulVec g.ofLp g.ofLp) * H) := by
    have hsub : otPDEMatrix a u z₀ = otPDEMatrix a u z₀ - otPDEMatrix a φ z₀ := by
      rw [hot_φ, sub_zero]
    rw [hsub, otPDEMatrix_def, otPDEMatrix_def]
    dsimp only
    rw [hg_eq, add_sub_add_right_eq_sub, ← smul_sub, ← Matrix.mul_sub, ← hH_sub]
  have hd0 := dotProduct_hessianMatrix_nonneg_of_isLocalMin hU_open hw_U hz₀U hmin
    (WithLp.toLp 2 ![1, 0])
  have hd1 := dotProduct_hessianMatrix_nonneg_of_isLocalMin hU_open hw_U hz₀U hmin
    (WithLp.toLp 2 ![0, 1])
  have hd2 := dotProduct_hessianMatrix_nonneg_of_isLocalMin hU_open hw_U hz₀U hmin
    (WithLp.toLp 2 ![-g 1, g 0])
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hd0 hd1 hd2
  have hq_norm : q = 1 + (g 0 ^ 2 + g 1 ^ 2) := by simp [q, norm_sq_fin_two]
  have htr_P : q * ((1 - (1 / q) • Matrix.vecMulVec g.ofLp g.ofLp) * H).trace =
      (1 * (1 * H 0 0 + 0 * H 0 1) + 0 * (1 * H 1 0 + 0 * H 1 1)) +
        (0 * (0 * H 0 0 + 1 * H 0 1) + 1 * (0 * H 1 0 + 1 * H 1 1)) +
        (-g 1 * (-g 1 * H 0 0 + g 0 * H 0 1) + g 0 * (-g 1 * H 1 0 + g 0 * H 1 1)) := by
    have hq_ne : q ≠ 0 := hq_pos.ne'
    rw [Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Fin.isValue, zero_ne_one,
      one_ne_zero, ↓reduceIte]
    field_simp [hq_ne]; rw [hq_norm]; ring
  have htr_P_nonneg : 0 ≤ ((1 - (1 / q) • Matrix.vecMulVec g.ofLp g.ofLp) * H).trace :=
    nonneg_of_mul_nonneg_right (by linarith) hq_pos
  have htr_nonneg : 0 ≤ (otPDEMatrix a u z₀).trace := by
    rw [hot_diff, Matrix.trace_smul, smul_eq_mul]
    exact mul_nonneg (div_nonneg ha.le hS_pos.le) htr_P_nonneg
  exact lt_of_le_of_ne htr_nonneg htr_ne.symm

/-! ### Spherical-Cap Counterexample (`Θ - π` Branch) and Lower Spherical-Cap Benchmark -/

/-- Upper spherical cap $u(z) = \sqrt{\tan^2(\Theta/2) - |z|^2}$, which solves the relativistic
optimal transport PDE with $a = \tan\Theta$ and $\lambda = 1 / \cos^2\Theta$ while lying on the
$\Theta - \pi$ branch of the special Lagrangian curvature equation. -/
def sphericalCapCounterexample (Θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  √(Real.tan (Θ / 2) ^ 2 - ‖z‖ ^ 2)

theorem sphericalCapCounterexample_def (Θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    sphericalCapCounterexample Θ z = √(Real.tan (Θ / 2) ^ 2 - ‖z‖ ^ 2) := by rfl

/-- Domain ball radius $\frac{1}{2} \tan(\Theta/2)$ for `sphericalCapCounterexample Θ`. -/
def sphericalCapRadius (Θ : ℝ) : ℝ :=
  Real.tan (Θ / 2) / 2

theorem sphericalCapRadius_def (Θ : ℝ) :
    sphericalCapRadius Θ = Real.tan (Θ / 2) / 2 := by rfl

private theorem tan_half_pos {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < Real.tan (Θ / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi (half_pos hΘ.1) (by linarith [hΘ.2]))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1], by linarith [hΘ.2]⟩)

private theorem one_sub_tan_div_tan_half {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    1 - Real.tan Θ / Real.tan (Θ / 2) = -1 / Real.cos Θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcosΘ_ne : Real.cos Θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1], hΘ.2⟩).ne'
  have hsin_half_ne : Real.sin (Θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (half_pos hΘ.1) (by linarith [hΘ.2])).ne'
  have hcos_half_ne : Real.cos (Θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1], by linarith [hΘ.2]⟩).ne'
  have htwo : Θ = Θ / 2 + Θ / 2 := (add_halves Θ).symm
  have hcos2 : Real.cos Θ = Real.cos (Θ / 2) ^ 2 - Real.sin (Θ / 2) ^ 2 := by
    (conv_lhs => rw [htwo, Real.cos_add]); ring
  have hsin2 : Real.sin Θ = 2 * Real.sin (Θ / 2) * Real.cos (Θ / 2) := by
    (conv_lhs => rw [htwo, Real.sin_add]); ring
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  field_simp [hcosΘ_ne, hsin_half_ne, hcos_half_ne]
  rw [hcos2, hsin2]
  linear_combination -Real.sin (Θ / 2) * Real.sin_sq_add_cos_sq (Θ / 2)

private theorem one_add_tan_div_inv_tan_half {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    1 + Real.tan Θ / (Real.tan (Θ / 2))⁻¹ = 1 / Real.cos Θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcosΘ_ne : Real.cos Θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1], hΘ.2⟩).ne'
  have hcos_half_ne : Real.cos (Θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1], by linarith [hΘ.2]⟩).ne'
  have htwo : Θ = Θ / 2 + Θ / 2 := (add_halves Θ).symm
  have hcos2 : Real.cos Θ = Real.cos (Θ / 2) ^ 2 - Real.sin (Θ / 2) ^ 2 := by
    (conv_lhs => rw [htwo, Real.cos_add]); ring
  have hsin2 : Real.sin Θ = 2 * Real.sin (Θ / 2) * Real.cos (Θ / 2) := by
    (conv_lhs => rw [htwo, Real.sin_add]); ring
  rw [div_inv_eq_mul, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  field_simp [hcosΘ_ne, hcos_half_ne]
  rw [hcos2, hsin2]
  linear_combination Real.cos (Θ / 2) * Real.sin_sq_add_cos_sq (Θ / 2)

/-- For every $\Theta \in (0, \pi/2)$, `sphericalCapRadius Θ` is strictly positive. -/
theorem sphericalCapRadius_pos {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < sphericalCapRadius Θ :=
  half_pos (tan_half_pos hΘ)

/-- For every $\Theta \in (0, \pi/2)$, `sphericalCapCounterexample Θ` is a smooth classical
solution of the relativistic optimal transport PDE with $a = \tan\Theta$ and
$\lambda = 1 / \cos^2\Theta$ on `Metric.ball 0 (sphericalCapRadius Θ)`. -/
theorem isSmoothOTSolution_sphericalCapCounterexample {Θ : ℝ}
    (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    IsSmoothOTSolution (Real.tan Θ) (1 / Real.cos Θ ^ 2)
      (Metric.ball 0 (sphericalCapRadius Θ)) (sphericalCapCounterexample Θ) := by
  have hR : 0 < Real.tan (Θ / 2) := tan_half_pos hΘ
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (sphericalCapRadius Θ) ⊆
      Metric.ball 0 (Real.tan (Θ / 2)) :=
    Metric.ball_subset_ball (by rw [sphericalCapRadius]; linarith)
  have hfun : sphericalCapCounterexample Θ =
      fun x ↦ √(Real.tan (Θ / 2) ^ 2 - ‖x - 0‖ ^ 2) + 0 := by
    funext x; simp [sphericalCapCounterexample]
  rw [isSmoothOTSolution_def]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [hfun]; exact (contDiffOn_capShift (Real.tan (Θ / 2)) 0 0).mono hsub
  · rw [hfun, otPDEMatrix_capShift hR (Real.tan Θ) (hsub hz) 0,
      one_sub_tan_div_tan_half hΘ, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    ring

/-- Throughout `Metric.ball 0 (sphericalCapRadius Θ)`, `sphericalCapCounterexample Θ` has constant
special Lagrangian phase $\Theta - \pi$. -/
theorem specialLagrangianPhase_sphericalCapCounterexample {Θ : ℝ}
    (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (sphericalCapRadius Θ)) :
    specialLagrangianPhase (sphericalCapCounterexample Θ) z = Θ - Real.pi := by
  have hR : 0 < Real.tan (Θ / 2) := tan_half_pos hΘ
  have hcosΘ_pos : 0 < Real.cos Θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1, Real.pi_pos], hΘ.2⟩
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (sphericalCapRadius Θ) ⊆
      Metric.ball 0 (Real.tan (Θ / 2)) :=
    Metric.ball_subset_ball (by rw [sphericalCapRadius]; linarith)
  rcases (isSmoothOTSolution_def _ _ _ _).mp (isSmoothOTSolution_sphericalCapCounterexample hΘ) with
    ⟨hu_cd, hdet⟩
  have hu2 : ContDiffAt ℝ 2 (sphericalCapCounterexample Θ) z :=
    (hu_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).of_le (by simp)
  have hfun : sphericalCapCounterexample Θ =
      fun x ↦ √(Real.tan (Θ / 2) ^ 2 - ‖x - 0‖ ^ 2) + 0 := by
    funext x; simp [sphericalCapCounterexample]
  have htr_neg : (otPDEMatrix (Real.tan Θ) (sphericalCapCounterexample Θ) z).trace < 0 := by
    rw [hfun, otPDEMatrix_capShift hR (Real.tan Θ) (hsub hz) 0, one_sub_tan_div_tan_half hΘ,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have hpos : 0 < 1 / Real.cos Θ := div_pos zero_lt_one hcosΘ_pos
    norm_num; linarith [neg_div (Real.cos Θ) (1 : ℝ)]
  exact (specialLagrangianPhase_eq_sub_pi_iff_det_and_trace_neg hΘ hu2).mpr ⟨hdet z hz, htr_neg⟩

/-- For every $\Theta \in (0, \pi/2)$, `sphericalCapCounterexample Θ` is **not** a solution of the
special Lagrangian curvature equation with phase $\Theta$ on `Metric.ball 0 (sphericalCapRadius Θ)`,
despite solving the relativistic optimal transport PDE with $a = \tan\Theta$ and
$\lambda = 1 / \cos^2\Theta$. -/
theorem not_isSmoothSLCESolution_sphericalCapCounterexample {Θ : ℝ}
    (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ¬ IsSmoothSLCESolution Θ (Metric.ball 0 (sphericalCapRadius Θ))
      (sphericalCapCounterexample Θ) := by
  intro hslce
  rcases (isSmoothSLCESolution_def _ _ _).mp hslce with ⟨_, hphase⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 (sphericalCapRadius Θ) :=
    Metric.mem_ball_self (sphericalCapRadius_pos hΘ)
  linarith [hphase 0 h0_mem, specialLagrangianPhase_sphericalCapCounterexample hΘ h0_mem,
    Real.pi_pos]

/-- Lower spherical cap $z \mapsto -\sqrt{\cot^2(\Theta/2) - |z|^2}$ representing the positive
$\Theta$ branch. -/
def lowerSphericalCap (Θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -√((Real.tan (Θ / 2))⁻¹ ^ 2 - ‖z‖ ^ 2)

theorem lowerSphericalCap_def (Θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    lowerSphericalCap Θ z = -√((Real.tan (Θ / 2))⁻¹ ^ 2 - ‖z‖ ^ 2) := by rfl

/-- Domain ball radius $\frac{1}{2} \cot(\Theta/2)$ for `lowerSphericalCap Θ`. -/
def lowerSphericalCapRadius (Θ : ℝ) : ℝ :=
  (Real.tan (Θ / 2))⁻¹ / 2

theorem lowerSphericalCapRadius_def (Θ : ℝ) :
    lowerSphericalCapRadius Θ = (Real.tan (Θ / 2))⁻¹ / 2 := by rfl

private theorem otPDEMatrix_neg_cap {R : ℝ} (hR : 0 < R) (a : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) :
    otPDEMatrix a (fun w : EuclideanSpace ℝ (Fin 2) ↦ -√(R ^ 2 - ‖w‖ ^ 2)) x =
      (1 + a / R) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let wneg : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ -√(R ^ 2 - ‖w‖ ^ 2)
  have hw_cd : ContDiffOn ℝ ∞ wneg (Metric.ball 0 R) := by
    have hfun : wneg = fun w ↦ -(√(R ^ 2 - ‖w - 0‖ ^ 2) + 0) := by funext w; simp [wneg]
    rw [hfun]; exact (contDiffOn_capShift R 0 0).neg
  have hw2 : ContDiffAt ℝ 2 wneg x :=
    (hw_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).of_le (by simp)
  have hev : cNormalMap a wneg =ᶠ[𝓝 x] fun w ↦ (1 + a / R) • w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with w hw
    have hlt : ‖w - 0‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hgrad_pos : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ √(R ^ 2 - ‖y‖ ^ 2))
        (-(1 / √(R ^ 2 - ‖w‖ ^ 2)) • w) w := by simpa using hasGradientAt_capShift hlt 0
    have hgrad_neg : gradient wneg w = (1 / √(R ^ 2 - ‖w‖ ^ 2)) • w := by
      have hf_neg : HasFDerivAt wneg (-fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          √(R ^ 2 - ‖y‖ ^ 2)) w) w := hgrad_pos.differentiableAt.hasFDerivAt.neg
      rw [gradient, hf_neg.fderiv, map_neg, ← gradient, hgrad_pos.gradient, neg_smul, neg_neg]
    have hlt' : ‖w‖ < R := by simpa using hlt
    have hrad_pos : 0 < R ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    set S : ℝ := √(R ^ 2 - ‖w‖ ^ 2)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hrad_pos
    have hS_ne : S ≠ 0 := hS_pos.ne'
    have hR_ne : R ≠ 0 := hR.ne'
    have hS_sq : S ^ 2 = R ^ 2 - ‖w‖ ^ 2 := Real.sq_sqrt hrad_pos.le
    have hnorm_g : 1 + ‖gradient wneg w‖ ^ 2 = (R / S) ^ 2 := by
      rw [hgrad_neg, norm_smul, norm_div, norm_one, Real.norm_of_nonneg hS_pos.le, mul_pow,
        div_pow, one_pow]
      field_simp [hS_ne]; linarith
    have hsqrt_g : √(1 + ‖gradient wneg w‖ ^ 2) = R / S := by
      rw [hnorm_g, Real.sqrt_sq (div_pos hR hS_pos).le]
    have hcoef : a / (R / S) * (1 / S) = a / R := by field_simp [hS_ne, hR_ne]
    rw [cNormalMap_def, hsqrt_g, hgrad_neg, smul_smul, hcoef]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hfd_lin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 + a / R) • w)
      ((1 + a / R) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
    (hasFDerivAt_id x).const_smul (1 + a / R)
  change otPDEMatrix a wneg x = _
  rw [← toMatrix_fderiv_cNormalMap_eq_otPDEMatrix a hw2,
    (hfd_lin.congr_of_eventuallyEq hev).fderiv]
  ext i j
  simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, Matrix.one_apply,
    PiLp.single_apply]

/-- **Positive spherical-cap benchmark.** For every $\Theta \in (0, \pi/2)$, the lower spherical cap
$z \mapsto -\sqrt{(\tan(\Theta/2))^{-2} - |z|^2}$ on `Metric.ball 0 ((Real.tan (Θ / 2))⁻¹ / 2)` is
simultaneously a smooth solution of the relativistic optimal transport PDE with $a = \tan\Theta$ and
$\lambda = 1 / \cos^2\Theta$ and a smooth solution of the special Lagrangian curvature equation with
phase $\Theta$. -/
theorem isSmoothOTAndSLCESolution_lowerSphericalCap {Θ : ℝ}
    (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    IsSmoothOTSolution (Real.tan Θ) (1 / Real.cos Θ ^ 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ((Real.tan (Θ / 2))⁻¹ / 2))
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ -√((Real.tan (Θ / 2))⁻¹ ^ 2 - ‖z‖ ^ 2)) ∧
      IsSmoothSLCESolution Θ
        (Metric.ball 0 ((Real.tan (Θ / 2))⁻¹ / 2))
        (fun z ↦ -√((Real.tan (Θ / 2))⁻¹ ^ 2 - ‖z‖ ^ 2)) := by
  set R := (Real.tan (Θ / 2))⁻¹
  have hR : 0 < R := inv_pos.mpr (tan_half_pos hΘ)
  have hcosΘ_pos : 0 < Real.cos Θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1, Real.pi_pos], hΘ.2⟩
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (R / 2) ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (half_le_self hR.le)
  have hcd : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ -√(R ^ 2 - ‖z‖ ^ 2))
      (Metric.ball 0 (R / 2)) := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ -√(R ^ 2 - ‖z‖ ^ 2)) =
        fun z ↦ -(√(R ^ 2 - ‖z - 0‖ ^ 2) + 0) := by funext z; simp
    rw [hfun]; exact (contDiffOn_capShift R 0 0).neg.mono hsub
  have hot : IsSmoothOTSolution (Real.tan Θ) (1 / Real.cos Θ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (R / 2))
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ -√(R ^ 2 - ‖z‖ ^ 2)) := by
    rw [isSmoothOTSolution_def]
    refine ⟨hcd, fun z hz ↦ ?_⟩
    rw [otPDEMatrix_neg_cap hR (Real.tan Θ) (hsub hz), one_add_tan_div_inv_tan_half hΘ,
      Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    ring
  refine ⟨hot, isSmoothSLCESolution_of_isSmoothOTSolution_of_trace_pos hΘ Metric.isOpen_ball hot
    fun z hz ↦ ?_⟩
  rw [otPDEMatrix_neg_cap hR (Real.tan Θ) (hsub hz), one_add_tan_div_inv_tan_half hΘ,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  positivity

/-- Named-definition wrapper for `isSmoothOTAndSLCESolution_lowerSphericalCap`. -/
theorem isSmoothSLCESolution_lowerSphericalCap {Θ : ℝ}
    (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    IsSmoothOTSolution (Real.tan Θ) (1 / Real.cos Θ ^ 2)
        (Metric.ball 0 (lowerSphericalCapRadius Θ)) (lowerSphericalCap Θ) ∧
      IsSmoothSLCESolution Θ (Metric.ball 0 (lowerSphericalCapRadius Θ))
        (lowerSphericalCap Θ) :=
  isSmoothOTAndSLCESolution_lowerSphericalCap hΘ

end Papers.arxiv_2607_26970
