module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. Geremew, V. S. T. Long,
   N. M. Nam, and A. Solano-Herrera, "Solving Regularized Multifacility Location
   Problems with Unknown Number of Centers via Difference-of-Convex Optimization",
   arXiv:2601.16576 (v1), https://arxiv.org/abs/2601.16576. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2601_16576/README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2601_16576.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv

/-!
# Strong Convexity Characterizations, Complete-Graph Laplacian Hessian, and Smoothness of `g_μ`

Segment, first-order quadratic lower-bound, and second-order Loewner and eigenvalue criteria for
strong convexity (Definition 6.1, Remark 6.2), together with `C^2` smoothness, the complete-graph
Laplacian trace identity, the Kronecker-product Hessian formula, `n / μ`-strong convexity, and
`(n / μ + λ n k)`-Lipschitz continuity of `∇g_μ` (Theorem 6.3, `arXiv:2601.16576v1`).

## Main declarations

* Strong convexity criteria: `Papers.arxiv_2601_16576.strongConvexOn_iff_segment_ineq`,
  `Papers.arxiv_2601_16576.strongConvexOn_iff_quad_lower_bound`,
  `Papers.arxiv_2601_16576.euclideanHessian`, `Papers.arxiv_2601_16576.isSymm_euclideanHessian`,
  `Papers.arxiv_2601_16576.isHermitian_euclideanHessian`,
  `Papers.arxiv_2601_16576.strongConvexOn_iff_posSemidef_sub`,
  `Papers.arxiv_2601_16576.strongConvexOn_iff_le_eigenvalues`.
* Smoothness, Laplacian trace, and Hessian of `g_μ`:
  `Papers.arxiv_2601_16576.contDiff_dcaConvexPart1`,
  `Papers.arxiv_2601_16576.contDiff_fusionPenalty`,
  `Papers.arxiv_2601_16576.contDiff_dcaConvexPart`, `Papers.arxiv_2601_16576.lapMatrix_top_eq`,
  `Papers.arxiv_2601_16576.trace_transpose_mul_lapMatrix_top_mul`,
  `Papers.arxiv_2601_16576.fusionPenalty_eq_trace_lapMatrix_top`,
  `Papers.arxiv_2601_16576.basisMatrix`, `Papers.arxiv_2601_16576.matrixHessian`,
  `Papers.arxiv_2601_16576.matrixHessian_dcaConvexPart1`,
  `Papers.arxiv_2601_16576.matrixHessian_fusionPenalty`,
  `Papers.arxiv_2601_16576.posSemidef_matrixHessian_fusionPenalty`,
  `Papers.arxiv_2601_16576.matrixHessian_dcaConvexPart`,
  `Papers.arxiv_2601_16576.posSemidef_matrixHessian_sub`.
* Strong convexity and gradient Lipschitz continuity of `g_μ`:
  `Papers.arxiv_2601_16576.dcaConvexPart_ge_quad_lower_bound`,
  `Papers.arxiv_2601_16576.strongConvexOn_dcaConvexPart`,
  `Papers.arxiv_2601_16576.strictConvexOn_dcaConvexPart`,
  `Papers.arxiv_2601_16576.sum_norm_sq_erase_sub_eq`,
  `Papers.arxiv_2601_16576.norm_gradient_dcaConvexPart_sub_le`,
  `Papers.arxiv_2601_16576.frobenius_norm_gradient_dcaConvexPart_sub_le`,
  `Papers.arxiv_2601_16576.lipschitzWith_gradient_dcaConvexPart`,
  `Papers.arxiv_2601_16576.exists_norm_gradient_dcaConvexPart_sub_eq`.

## Source correspondence

* Section 6 Definition 6.1 & `\label{stronglyconvex}` (Remark 6.2):
  `Papers.arxiv_2601_16576.strongConvexOn_iff_segment_ineq`,
  `Papers.arxiv_2601_16576.strongConvexOn_iff_quad_lower_bound`,
  `Papers.arxiv_2601_16576.strongConvexOn_iff_posSemidef_sub`,
  `Papers.arxiv_2601_16576.strongConvexOn_iff_le_eigenvalues`.
* `\label{thm:smoothness-special}`,
  `\label{eq:hessian-structure}` (Theorem 6.3):
  `Papers.arxiv_2601_16576.contDiff_dcaConvexPart`,
  `Papers.arxiv_2601_16576.fusionPenalty_eq_trace_lapMatrix_top`,
  `Papers.arxiv_2601_16576.matrixHessian_dcaConvexPart`,
  `Papers.arxiv_2601_16576.strongConvexOn_dcaConvexPart`,
  `Papers.arxiv_2601_16576.lipschitzWith_gradient_dcaConvexPart`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_16576

open Set Filter
open scoped InnerProductSpace Kronecker Matrix NNReal Topology

/-! ### 1. Strong convexity and first- and second-order characterizations -/

section StrongConvexity

/-- Definition 6.1 segment characterization of `γ`-strong convexity on a convex set `Ω`. -/
theorem strongConvexOn_iff_segment_ineq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : Convex ℝ Ω) (γ : ℝ) (g : E → ℝ) :
    StrongConvexOn Ω γ g ↔ ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      g (α • x + (1 - α) • y) ≤
        α * g x + (1 - α) * g y - (γ / 2) * α * (1 - α) * ‖x - y‖ ^ 2 := by
  refine ⟨fun hg x hx y hy α hα ↦ ?_, fun h ↦ ⟨hΩ, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · have hle := hg.2 hx hy hα.1 (sub_nonneg.mpr hα.2) (add_sub_cancel α 1)
    simp only [smul_eq_mul] at hle; linarith
  · obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
    have hle := h x hx y hy a ⟨ha, by linarith⟩; simp only [smul_eq_mul]; linarith

private lemma quad_shift_tangent_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ) (g : E → ℝ) (v x y : E) :
    (g x - γ / 2 * ‖x‖ ^ 2) + ⟪v - γ • x, y - x⟫_ℝ ≤ g y - γ / 2 * ‖y‖ ^ 2 ↔
      g x + ⟪v, y - x⟫_ℝ + (γ / 2) * ‖y - x‖ ^ 2 ≤ g y := by
  have hyx : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [inner_sub_left, inner_sub_right, real_inner_smul_left, inner_sub_right,
    real_inner_self_eq_norm_sq, hyx]
  constructor <;> intro h <;> linarith

/-- Remark 6.2(a): first-order quadratic lower-bound characterization
of `γ`-strong convexity on a convex subset `Ω` of a real Hilbert space. -/
theorem strongConvexOn_iff_quad_lower_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} (hΩ : Convex ℝ Ω) {γ : ℝ}
    {g : E → ℝ} {g' : E → E} (hg' : ∀ x ∈ Ω, HasGradientAt g (g' x) x) :
    StrongConvexOn Ω γ g ↔
      ∀ x ∈ Ω, ∀ y ∈ Ω, g x + ⟪g' x, y - x⟫_ℝ + (γ / 2) * ‖y - x‖ ^ 2 ≤ g y := by
  rw [strongConvexOn_iff_convex]; set φ : E → ℝ := fun z ↦ g z - γ / 2 * ‖z‖ ^ 2
  refine ⟨fun hconv x hx y hy ↦ ?_, fun hquad ↦ ⟨hΩ, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · rw [← quad_shift_tangent_iff]; set w := y - x
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    have hg_deriv : HasDerivAt (fun t : ℝ ↦ g (x + t • w)) ⟪g' x, w⟫_ℝ 0 := by
      have hd : HasFDerivAt g (InnerProductSpace.toDual ℝ E (g' x)) (x + (0 : ℝ) • w) := by
        simpa only [zero_smul, add_zero] using (hg' x hx).hasFDerivAt
      have hc := hd.comp_hasDerivAt 0 hpath; rwa [InnerProductSpace.toDual_apply_apply] at hc
    have hsq_eq : (fun t : ℝ ↦ γ / 2 * ‖x + t • w‖ ^ 2) =
        fun t ↦ γ / 2 * ‖x‖ ^ 2 + t * (γ * ⟪x, w⟫_ℝ) + t ^ 2 * (γ / 2 * ‖w‖ ^ 2) := by
      ext t; rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
      ring
    have hsq_deriv : HasDerivAt (fun t : ℝ ↦ γ / 2 * ‖x + t • w‖ ^ 2) ⟪γ • x, w⟫_ℝ 0 := by
      rw [hsq_eq, real_inner_smul_left]
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (γ * ⟪x, w⟫_ℝ)).const_add (γ / 2 * ‖x‖ ^ 2)
      simpa using h1.fun_add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (γ / 2 * ‖w‖ ^ 2))
    have hφ_deriv : HasDerivAt (fun t : ℝ ↦ φ (x + t • w)) ⟪g' x - γ • x, w⟫_ℝ 0 := by
      rw [inner_sub_left]; exact hg_deriv.fun_sub hsq_deriv
    have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hφ_deriv.hasDerivWithinAt
    have hle : ⟪g' x - γ • x, w⟫_ℝ ≤ φ y - φ x := by
      refine le_of_tendsto hlim (eventually_nhdsWithin_iff.mpr ?_)
      filter_upwards [eventually_lt_nhds zero_lt_one] with t ht1 (ht0 : 0 < t)
      have hcomb : (1 - t) • x + t • y = x + t • w := by simp only [w]; module
      have hseg := hconv.2 hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      simp only [hcomb, smul_eq_mul] at hseg; rw [slope_def_field]
      simp only [zero_smul, add_zero, sub_zero]; rw [div_le_iff₀ ht0]; linarith
    simp only [φ] at hle; linarith
  · set z := a • x + b • y; have hz : z ∈ Ω := hΩ hx hy ha hb hab
    have hzx := (quad_shift_tangent_iff γ g (g' z) z x).mpr (hquad z hz x hx)
    have hzy := (quad_shift_tangent_iff γ g (g' z) z y).mpr (hquad z hz y hy)
    have hzero : a • (x - z) + b • (y - z) = 0 := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]; exact sub_self z
    have hinner : a * ⟪g' z - γ • z, x - z⟫_ℝ + b * ⟪g' z - γ • z, y - z⟫_ℝ = 0 := by
      rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hzero, inner_zero_right]
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hzx ha) (mul_le_mul_of_nonneg_left hzy hb)
    have hlhs : a * (φ z + ⟪g' z - γ • z, x - z⟫_ℝ) + b * (φ z + ⟪g' z - γ • z, y - z⟫_ℝ) =
        φ z := by linear_combination φ z * hab + hinner
    simp only [φ] at hlhs; simp only [φ, smul_eq_mul]; linarith

/-- Second-derivative Hessian matrix of `g : EuclideanSpace ℝ (Fin d) → ℝ` at `x`, defined via the
Fréchet derivative of `gradient g` in the standard orthonormal basis. -/
noncomputable def euclideanHessian {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ⟪fderiv ℝ (gradient g) x (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ

theorem euclideanHessian_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanHessian g x = Matrix.of fun i j ↦
      ⟪fderiv ℝ (gradient g) x (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ := by rfl

@[simp, grind =] theorem euclideanHessian_apply {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    euclideanHessian g x i j =
      ⟪fderiv ℝ (gradient g) x (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ := by rfl

private lemma hasFDerivAt_gradient_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    HasFDerivAt (gradient g)
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ g) x)) x :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    |>.hasFDerivAt.comp x ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt

private lemma inner_fderiv_gradient_eq_sndFDeriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x)
    (v w : E) : ⟪fderiv ℝ (gradient g) x v, w⟫_ℝ = fderiv ℝ (fderiv ℝ g) x v w := by
  rw [(hasFDerivAt_gradient_of_contDiffAt hg).fderiv, ContinuousLinearMap.comp_apply]
  change ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ g) x v), w⟫_ℝ = _
  rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Symmetry of `euclideanHessian g x` for a `C^2` function `g`. -/
theorem isSymm_euclideanHessian {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin d)) : (euclideanHessian g x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, euclideanHessian_apply]
  rw [inner_fderiv_gradient_eq_sndFDeriv hg.contDiffAt,
    inner_fderiv_gradient_eq_sndFDeriv hg.contDiffAt]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- `euclideanHessian g x` is Hermitian (real symmetric) for `C^2` `g`. -/
theorem isHermitian_euclideanHessian {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    (euclideanHessian g x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    isSymm_euclideanHessian hg x]

private lemma euclidean_sum_apply {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih => simp [Finset.sum_cons, ih]

private lemma dotProduct_euclideanHessian_mulVec {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (w : Fin d → ℝ) :
    w ⬝ᵥ (euclideanHessian g x *ᵥ w) =
      ⟪fderiv ℝ (gradient g) x (WithLp.toLp 2 w), WithLp.toLp 2 w⟫_ℝ := by
  have hw : WithLp.toLp 2 w = ∑ j : Fin d, w j • EuclideanSpace.single j (1 : ℝ) := by
    ext j; rw [euclidean_sum_apply]; simp [EuclideanSpace.single, PiLp.single_apply]
  rw [hw, map_sum, sum_inner]
  simp_rw [map_smul, real_inner_smul_left, inner_sum, inner_smul_right, ← euclideanHessian_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]; simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_sub_smul_one_mulVec {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (γ : ℝ) (w : Fin d → ℝ) :
    star w ⬝ᵥ ((euclideanHessian g x - γ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w) =
      ⟪fderiv ℝ (gradient g) x (WithLp.toLp 2 w), WithLp.toLp 2 w⟫_ℝ -
        γ * ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, dotProduct_euclideanHessian_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 2; rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change w i * w i = ‖w i‖ ^ 2; rw [Real.norm_eq_abs, sq_abs, sq]

private lemma hasDerivAt_inner_gradient_line {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ} (hg : ContDiff ℝ 2 g) (x v : E)
    (t : ℝ) : HasDerivAt (fun s : ℝ ↦ ⟪gradient g (x + s • v), v⟫_ℝ)
      ⟪fderiv ℝ (gradient g) (x + t • v) v, v⟫_ℝ t := by
  have hpath : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hgrad := (hasFDerivAt_gradient_of_contDiffAt
    (hg.contDiffAt (x := x + t • v))).differentiableAt.hasFDerivAt
  have hd := ((InnerProductSpace.toDual ℝ E v).hasFDerivAt.comp (x + t • v) hgrad).comp_hasDerivAt
    t hpath
  change HasDerivAt (fun s : ℝ ↦ ((InnerProductSpace.toDual ℝ E v) ∘ gradient g) (x + s • v)) _ t
    at hd
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, ← real_inner_comm v] at hd
  exact hd

private lemma isHermitian_smul_one {d : ℕ} (γ : ℝ) :
    (γ • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
  ext i j; simp [Matrix.one_apply, eq_comm]

/-- Remark 6.2(b): a `C^2` function `g` on an open convex set
`Ω ⊆ ℝ^d` is `γ`-strongly convex on `Ω` if and only if `∇^2 g(x) - γ I_d` is positive
semidefinite for all `x ∈ Ω`. -/
theorem strongConvexOn_iff_posSemidef_sub {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {γ : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) :
    StrongConvexOn Ω γ g ↔
      ∀ x ∈ Ω, (euclideanHessian g x - γ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  have hdiff : Differentiable ℝ g := hg.differentiable (by simp)
  rw [strongConvexOn_iff_quad_lower_bound hΩ_conv (fun x _ ↦ (hdiff x).hasGradientAt)]
  refine ⟨fun hquad x hx ↦ ?_, fun hpsd x hx y hy ↦ ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((isHermitian_euclideanHessian hg x).sub (isHermitian_smul_one γ)) fun w ↦ ?_
    rw [dotProduct_sub_smul_one_mulVec]
    set v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
    have hcont : Continuous (fun s : ℝ ↦ x + s • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hev_mem : ∀ᶠ s : ℝ in 𝓝 0, x + s • v ∈ Ω :=
      (hΩ_open.preimage hcont).mem_nhds (by simpa using hx)
    have hd := hasDerivAt_inner_gradient_line hg x v 0; simp only [zero_smul, add_zero] at hd
    have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd.hasDerivWithinAt
    have hge : γ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient g) x v, v⟫_ℝ := by
      refine ge_of_tendsto hlim (eventually_nhdsWithin_iff.mpr ?_)
      filter_upwards [hev_mem] with s hs (hs_pos : 0 < s)
      have h1 := hquad x hx (x + s • v) hs; have h2 := hquad (x + s • v) hs x hx
      have hd1 : (x + s • v) - x = s • v := add_sub_cancel_left x (s • v)
      have hd2 : x - (x + s • v) = -(s • v) := by abel
      rw [hd1, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow] at h1
      rw [hd2, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs_pos, mul_pow] at h2
      have hmono : γ * (s ^ 2 * ‖v‖ ^ 2) ≤
          s * (⟪gradient g (x + s • v), v⟫_ℝ - ⟪gradient g x, v⟫_ℝ) := by linarith
      rw [slope_def_field]; simp only [zero_smul, add_zero, sub_zero]
      rw [le_div_iff₀ hs_pos]; nlinarith
    linarith
  · set v := y - x
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ Ω := fun t ht ↦ by
      have hcomb : (1 - t) • x + t • y = x + t • v := by simp only [v]; module
      exact hcomb ▸ hΩ_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    set θ : ℝ → ℝ := fun t ↦ ⟪gradient g (x + t • v), v⟫_ℝ - γ * t * ‖v‖ ^ 2
    have hθ_deriv : ∀ t : ℝ,
        HasDerivAt θ (⟪fderiv ℝ (gradient g) (x + t • v) v, v⟫_ℝ - γ * ‖v‖ ^ 2) t := fun t ↦
      (hasDerivAt_inner_gradient_line hg x v t).fun_sub
        (by simpa [mul_assoc] using ((hasDerivAt_id t).const_mul γ).mul_const (‖v‖ ^ 2))
    have hθ_mono : MonotoneOn θ (Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ ↦ (hθ_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hθ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [(hθ_deriv t).deriv]
      have hp := (hpsd (x + t • v) (hseg t (interior_subset ht))).dotProduct_mulVec_nonneg v.ofLp
      rwa [dotProduct_sub_smul_one_mulVec] at hp
    set η : ℝ → ℝ := fun t ↦ g (x + t • v) - (γ / 2) * t ^ 2 * ‖v‖ ^ 2 - t * θ 0
    have hη_deriv : ∀ t : ℝ, HasDerivAt η (θ t - θ 0) t := fun t ↦ by
      have hpath : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
      have hdg : HasDerivAt (fun s : ℝ ↦ g (x + s • v)) ⟪gradient g (x + t • v), v⟫_ℝ t := by
        have hd := (hdiff (x + t • v)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hpath
        rwa [InnerProductSpace.toDual_apply_apply] at hd
      have hdsq : HasDerivAt (fun s : ℝ ↦ (γ / 2) * s ^ 2 * ‖v‖ ^ 2) (γ * t * ‖v‖ ^ 2) t := by
        convert (((hasDerivAt_pow 2 t).const_mul (γ / 2)).mul_const (‖v‖ ^ 2)) using 1; ring
      exact (hdg.fun_sub hdsq).fun_sub (by simpa using (hasDerivAt_id t).mul_const (θ 0))
    have hη_mono : MonotoneOn η (Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ ↦ (hη_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hη_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [(hη_deriv t).deriv]
      exact sub_nonneg.mpr (hθ_mono ⟨le_rfl, zero_le_one⟩ (interior_subset ht)
        (interior_subset ht).1)
    have h01 : η 0 ≤ η 1 := hη_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hx1 : x + v = y := add_sub_cancel x y
    simp only [η, θ, zero_smul, add_zero, one_smul, hx1, zero_pow two_ne_zero, mul_zero,
      zero_mul, sub_zero, one_pow, mul_one, one_mul] at h01
    linarith

/-- Remark 6.2(b) eigenvalue characterization: for `C^2` `g` on an open
convex set `Ω ⊆ ℝ^d`, `g` is `γ`-strongly convex on `Ω` iff every eigenvalue of
`euclideanHessian g x` is at least `γ` for all `x ∈ Ω`. -/
theorem strongConvexOn_iff_le_eigenvalues {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {γ : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) :
    StrongConvexOn Ω γ g ↔
      ∀ x ∈ Ω, ∀ i : Fin d, γ ≤ (isHermitian_euclideanHessian hg x).eigenvalues i := by
  rw [strongConvexOn_iff_posSemidef_sub hΩ_open hΩ_conv hg]; refine forall₂_congr fun x _ ↦ ?_
  have hH := isHermitian_euclideanHessian hg x
  rw [Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg,
    and_iff_right (hH.sub (isHermitian_smul_one γ))]
  have hshift : ∀ r : ℝ,
      r ∈ spectrum ℝ (euclideanHessian g x - γ • (1 : Matrix (Fin d) (Fin d) ℝ)) ↔
        r + γ ∈ spectrum ℝ (euclideanHessian g x) := fun r ↦ by
    rw [spectrum.add_mem_iff, Algebra.algebraMap_eq_smul_one, sub_eq_neg_add]
  refine ⟨fun h i ↦ ?_, fun h r hr ↦ ?_⟩
  · have hr : hH.eigenvalues i - γ ∈
        spectrum ℝ (euclideanHessian g x - γ • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      rw [hshift, sub_add_cancel, hH.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
    exact sub_nonneg.mp (h hr)
  · rw [hshift, hH.spectrum_real_eq_range_eigenvalues] at hr
    rcases hr with ⟨i, hi⟩; change 0 ≤ r; linarith [h i]

end StrongConvexity

/-! ### 2. Laplacian trace identity and full Hessian of `g_μ` (Theorem 6.3(a)) -/

section HessianFormula
variable {n k d : ℕ}

private lemma contDiff_coord (ℓ : Fin k) (j : Fin d) :
    ContDiff ℝ 2 (fun X : EuclideanMatrix k d ↦ X ℓ j) := by
  let p1 : EuclideanMatrix k d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    PiLp.proj (p := 2) (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℓ
  let p2 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin d ↦ ℝ) j
  exact (p2.comp p1).contDiff

/-- `C^2` smoothness of the first quadratic term `dcaConvexPart1 mu A`. -/
theorem contDiff_dcaConvexPart1 (mu : ℝ) (A : EuclideanMatrix n d) :
    ContDiff ℝ 2 (dcaConvexPart1 mu A (k := k)) := by
  have heq : dcaConvexPart1 mu A (k := k) = fun X : EuclideanMatrix k d ↦
      (1 / (2 * mu)) * ∑ i : Fin n, ∑ ℓ : Fin k, ∑ j : Fin d, (X ℓ j - A i j) ^ 2 := by
    ext X; simp only [dcaConvexPart1_def, EuclideanSpace.norm_sq_eq, PiLp.sub_apply,
      Real.norm_eq_abs, sq_abs]
  rw [heq]; exact contDiff_const.mul <| ContDiff.sum fun i _ ↦ ContDiff.sum fun ℓ _ ↦
    ContDiff.sum fun j _ ↦ ((contDiff_coord ℓ j).sub contDiff_const).pow 2

/-- `C^2` smoothness of the quadratic fusion penalty `fusionPenalty lam n`. -/
theorem contDiff_fusionPenalty (lam : ℝ) (n : ℕ) :
    ContDiff ℝ 2 (fusionPenalty lam n (k := k) (d := d)) := by
  have heq : fusionPenalty lam n (k := k) (d := d) = fun X : EuclideanMatrix k d ↦
      (lam * (n : ℝ) / 2) * ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
        ∑ j : Fin d, (X p.1 j - X p.2 j) ^ 2 := by
    ext X; simp only [fusionPenalty_def, EuclideanSpace.norm_sq_eq, PiLp.sub_apply,
      Real.norm_eq_abs, sq_abs]
  rw [heq]; exact contDiff_const.mul <| ContDiff.sum fun p _ ↦ ContDiff.sum fun j _ ↦
    ((contDiff_coord p.1 j).sub (contDiff_coord p.2 j)).pow 2

/-- Theorem 6.3: `dcaConvexPart lam mu A` is `C^2` on
`EuclideanMatrix k d`. -/
theorem contDiff_dcaConvexPart (lam mu : ℝ) (A : EuclideanMatrix n d) :
    ContDiff ℝ 2 (dcaConvexPart lam mu A (k := k)) := by
  have heq : dcaConvexPart lam mu A (k := k) =
      fun X ↦ dcaConvexPart1 mu A X + fusionPenalty lam n X :=
    funext fun X ↦ by rw [dcaConvexPart_def, dcaConvexPart1_def]
  exact heq ▸ (contDiff_dcaConvexPart1 mu A).add (contDiff_fusionPenalty lam n)

/-- Complete-graph Laplacian formula `L_{K_k} = k I_k - 1 1^⊤`. -/
theorem lapMatrix_top_eq (k : ℕ) :
    (⊤ : SimpleGraph (Fin k)).lapMatrix ℝ =
      (k : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) - Matrix.of fun _ _ ↦ (1 : ℝ) := by
  rw [SimpleGraph.lapMatrix_top, Fintype.card_fin]
  ext i j; simp [Matrix.one_apply, Matrix.natCast_apply]

/-- Step 2 trace identity:
`tr(X^⊤ L_{K_k} X) = ∑_{s < t} ‖X s - X t‖^2`. -/
theorem trace_transpose_mul_lapMatrix_top_mul (X : EuclideanMatrix k d) :
    ((toMatrix X).transpose * (⊤ : SimpleGraph (Fin k)).lapMatrix ℝ * toMatrix X).trace =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2), ‖X p.1 - X p.2‖ ^ 2 := by
  set L := (⊤ : SimpleGraph (Fin k)).lapMatrix ℝ
  have hcoord : ∀ j : Fin d, ((toMatrix X).transpose * L * toMatrix X) j j =
      (∑ r : Fin k, ∑ s : Fin k, if r ≠ s then (X r j - X s j) ^ 2 else 0) / 2 := fun j ↦ by
    have hdiag : ((toMatrix X).transpose * L * toMatrix X) j j =
        Matrix.toLinearMap₂' ℝ L (fun r ↦ X r j) (fun s ↦ X s j) := by
      rw [Matrix.toLinearMap₂'_apply']
      simp only [Matrix.mul_apply, Matrix.transpose_apply, toMatrix_apply, dotProduct,
        Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hdiag, SimpleGraph.lapMatrix_toLinearMap₂']; simp only [SimpleGraph.top_adj]
  rw [Matrix.trace]; simp only [Matrix.diag_apply, hcoord, ← Finset.sum_div]
  have hswap_sum : (∑ j : Fin d, ∑ r : Fin k, ∑ s : Fin k,
      if r ≠ s then (X r j - X s j) ^ 2 else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 ≠ p.2), ‖X p.1 - X p.2‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    have hnorm : ∀ r s : Fin k, (∑ j : Fin d, if r ≠ s then (X r j - X s j) ^ 2 else 0) =
        if r ≠ s then ‖X r - X s‖ ^ 2 else 0 := fun r s ↦ by
      split_ifs <;> simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm]
    have hprod : Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 ≠ p.2) =
        (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin k × Fin k ↦ p.1 ≠ p.2) := by ext p; simp
    rw [hprod, Finset.sum_filter, Finset.sum_product]
  have hpen := fusionPenalty_eq_quarter_sum_ne 2 1 X
  rw [fusionPenalty_def] at hpen; rw [hswap_sum]; linarith

/-- Matrix trace representation `fusionPenalty lam n X = (λ n / 2) tr(X^⊤ L_{K_k} X)`
(Step 2 of Theorem 6.3(a)). -/
theorem fusionPenalty_eq_trace_lapMatrix_top (lam : ℝ) (n : ℕ) (X : EuclideanMatrix k d) :
    fusionPenalty lam n X =
      (lam * (n : ℝ) / 2) *
        ((toMatrix X).transpose * (⊤ : SimpleGraph (Fin k)).lapMatrix ℝ * toMatrix X).trace := by
  rw [fusionPenalty_def, trace_transpose_mul_lapMatrix_top_mul]

/-- Standard orthonormal basis element `(p, i)` of `EuclideanMatrix k d`. -/
noncomputable def basisMatrix {k d : ℕ} (p : Fin k) (i : Fin d) : EuclideanMatrix k d :=
  WithLp.toLp 2 fun q ↦ if q = p then EuclideanSpace.single i 1 else 0

theorem basisMatrix_def {k d : ℕ} (p : Fin k) (i : Fin d) :
    basisMatrix p i = WithLp.toLp 2 fun q ↦ if q = p then EuclideanSpace.single i 1 else 0 := by rfl

@[simp, grind =] theorem basisMatrix_apply {k d : ℕ} (p q : Fin k) (i : Fin d) :
    basisMatrix p i q = if q = p then EuclideanSpace.single i 1 else 0 := by rfl

private lemma inner_basisMatrix_right (U : EuclideanMatrix k d) (p : Fin k) (i : Fin d) :
    ⟪U, basisMatrix p i⟫_ℝ = U p i := by
  rw [inner_euclideanMatrix]
  have hrow : ∀ q : Fin k, ⟪U q, basisMatrix p i q⟫_ℝ = if q = p then U p i else 0 := fun q ↦ by
    rw [basisMatrix_apply]; split_ifs with hqp
    · subst hqp; simp [PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply]
    · simp
  simp_rw [hrow]; simp

/-- Genuine `(k × d) × (k × d)` second-derivative Hessian matrix of `Φ : EuclideanMatrix k d → ℝ`
at `X`, defined via `fderiv ℝ (gradient Φ) X` in the basis `basisMatrix`. -/
noncomputable def matrixHessian {k d : ℕ} (Φ : EuclideanMatrix k d → ℝ)
    (X : EuclideanMatrix k d) : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ :=
  Matrix.of fun u v ↦ ⟪fderiv ℝ (gradient Φ) X (basisMatrix v.1 v.2), basisMatrix u.1 u.2⟫_ℝ

theorem matrixHessian_def {k d : ℕ} (Φ : EuclideanMatrix k d → ℝ) (X : EuclideanMatrix k d) :
    matrixHessian Φ X = Matrix.of fun u v ↦
      ⟪fderiv ℝ (gradient Φ) X (basisMatrix v.1 v.2), basisMatrix u.1 u.2⟫_ℝ := by rfl

@[simp, grind =] theorem matrixHessian_apply {k d : ℕ} (Φ : EuclideanMatrix k d → ℝ)
    (X : EuclideanMatrix k d) (u v : Fin k × Fin d) :
    matrixHessian Φ X u v =
      ⟪fderiv ℝ (gradient Φ) X (basisMatrix v.1 v.2), basisMatrix u.1 u.2⟫_ℝ := by rfl

private lemma sum_erase_sub_eq (D : EuclideanMatrix k d) (p : Fin k) :
    ∑ j ∈ Finset.univ.erase p, (D p - D j) = (k : ℝ) • D p - ∑ j : Fin k, D j := by
  calc ∑ j ∈ Finset.univ.erase p, (D p - D j)
      = (D p - D p) + ∑ j ∈ Finset.univ.erase p, (D p - D j) := by simp
    _ = ∑ j : Fin k, (D p - D j) :=
        Finset.add_sum_erase Finset.univ (fun j : Fin k ↦ D p - D j) (Finset.mem_univ p)
    _ = (k : ℝ) • D p - ∑ j : Fin k, D j := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ k (D p)]

private noncomputable def dcaHessianOp (lam mu : ℝ) (n : ℕ) :
    EuclideanMatrix k d →L[ℝ] EuclideanMatrix k d :=
  LinearMap.toContinuousLinearMap
    { toFun U := WithLp.toLp 2 fun p : Fin k ↦
        ((n : ℝ) / mu) • U p + (lam * (n : ℝ)) • ∑ j ∈ Finset.univ.erase p, (U p - U j)
      map_add' U V := PiLp.ext fun p ↦ by
        change ((n : ℝ) / mu) • (U + V) p +
            (lam * (n : ℝ)) • ∑ j ∈ Finset.univ.erase p, ((U + V) p - (U + V) j) =
          (((n : ℝ) / mu) • U p + (lam * (n : ℝ)) • ∑ j ∈ Finset.univ.erase p, (U p - U j)) +
            (((n : ℝ) / mu) • V p + (lam * (n : ℝ)) • ∑ j ∈ Finset.univ.erase p, (V p - V j))
        simp only [PiLp.add_apply, add_sub_add_comm, Finset.sum_add_distrib]; module
      map_smul' c U := PiLp.ext fun p ↦ by
        change ((n : ℝ) / mu) • (c • U) p +
            (lam * (n : ℝ)) • ∑ j ∈ Finset.univ.erase p, ((c • U) p - (c • U) j) =
          c • (((n : ℝ) / mu) • U p + (lam * (n : ℝ)) • ∑ j ∈ Finset.univ.erase p, (U p - U j))
        simp only [PiLp.smul_apply, ← smul_sub, ← Finset.smul_sum]; module }

private lemma dcaHessianOp_apply (lam mu : ℝ) (n : ℕ) (U : EuclideanMatrix k d) (p : Fin k) :
    dcaHessianOp lam mu n U p =
      ((n : ℝ) / mu) • U p + (lam * (n : ℝ)) • ∑ j ∈ Finset.univ.erase p, (U p - U j) := by rfl

private lemma gradient_dcaConvexPart_eq_affine (lam mu : ℝ) (A : EuclideanMatrix n d)
    (Y : EuclideanMatrix k d) :
    gradient (dcaConvexPart lam mu A) Y = dcaHessianOp lam mu n Y +
      WithLp.toLp 2 (fun _ : Fin k ↦ -(((n : ℝ) / mu) • dataCentroid A)) := by
  refine PiLp.ext fun p ↦ ?_
  rw [gradient_dcaConvexPart, dcaConvexGrad_apply, PiLp.add_apply, dcaHessianOp_apply]
  change ((n : ℝ) / mu) • (Y p - dataCentroid A) +
      (lam * (n : ℝ)) • ∑ j ∈ Finset.univ.erase p, (Y p - Y j) =
    (((n : ℝ) / mu) • Y p + (lam * (n : ℝ)) • ∑ j ∈ Finset.univ.erase p, (Y p - Y j)) +
      -(((n : ℝ) / mu) • dataCentroid A)
  module

private lemma fderiv_gradient_dcaConvexPart (lam mu : ℝ) (A : EuclideanMatrix n d)
    (X : EuclideanMatrix k d) :
    fderiv ℝ (gradient (dcaConvexPart lam mu A)) X = dcaHessianOp lam mu n := by
  rw [funext (gradient_dcaConvexPart_eq_affine lam mu A)]
  exact (((dcaHessianOp lam mu n).hasFDerivAt (x := X)).add_const _).fderiv

/-- Theorem 6.3(a): exact Kronecker-product
Hessian formula `∇^2 g_μ(X) = (n / μ) I_{kd} + λ n (L_{K_k} ⊗ I_d)`. -/
theorem matrixHessian_dcaConvexPart (lam mu : ℝ) (A : EuclideanMatrix n d)
    (X : EuclideanMatrix k d) :
    matrixHessian (dcaConvexPart lam mu A) X =
      ((n : ℝ) / mu) • (1 : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ) +
        (lam * (n : ℝ)) •
          ((⊤ : SimpleGraph (Fin k)).lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  ext ⟨p, i⟩ ⟨q, j⟩
  rw [matrixHessian_apply, fderiv_gradient_dcaConvexPart, inner_basisMatrix_right,
    dcaHessianOp_apply, sum_erase_sub_eq, lapMatrix_top_eq]
  have hsum : ∑ x : Fin k, basisMatrix q j x = EuclideanSpace.single j (1 : ℝ) := by
    simp [basisMatrix_apply]
  rw [hsum]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.of_apply,
    basisMatrix_apply]
  rcases eq_or_ne p q with rfl | hpq <;> rcases eq_or_ne i j with rfl | hij
  · simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single, hij]
  · have hne : (p, i) ≠ (q, i) := fun h ↦ hpq (Prod.mk.inj h).1
    simp [hpq, hne, EuclideanSpace.single]
  · have hne : (p, i) ≠ (q, j) := fun h ↦ hpq (Prod.mk.inj h).1
    simp [hpq, hij, hne, EuclideanSpace.single]

/-- Step 1 Hessian formula: `∇^2 g_μ^{(1)}(X) = (n / μ) I_{kd}`. -/
theorem matrixHessian_dcaConvexPart1 (mu : ℝ) (A : EuclideanMatrix n d)
    (X : EuclideanMatrix k d) :
    matrixHessian (dcaConvexPart1 mu A) X =
      ((n : ℝ) / mu) • (1 : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ) := by
  have heq : dcaConvexPart1 mu A (k := k) = dcaConvexPart 0 mu A := by
    ext Y; rw [dcaConvexPart_def, ← dcaConvexPart1_def, fusionPenalty_zero_left, add_zero]
  rw [heq, matrixHessian_dcaConvexPart, zero_mul, zero_smul, add_zero]

/-- Step 2 Hessian formula: `∇^2 g_μ^{(2)}(X) = λ n (L_{K_k} ⊗ I_d)`. -/
theorem matrixHessian_fusionPenalty (lam : ℝ) (n : ℕ) (X : EuclideanMatrix k d) :
    matrixHessian (fusionPenalty lam n) X =
      (lam * (n : ℝ)) •
        ((⊤ : SimpleGraph (Fin k)).lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  set L_op : EuclideanMatrix k d →L[ℝ] EuclideanMatrix k d :=
    dcaHessianOp lam 1 n - dcaHessianOp 0 1 n
  have hgrad : ∀ Y : EuclideanMatrix k d, HasGradientAt (fusionPenalty lam n) (L_op Y) Y :=
    fun Y ↦ by
      have hg_eq : L_op Y = dcaConvexGrad lam 1 (0 : EuclideanMatrix n d) Y -
          dcaConvexGrad 0 1 (0 : EuclideanMatrix n d) Y := PiLp.ext fun p ↦ by
        simp only [L_op, FunLike.coe_sub, Pi.sub_apply, PiLp.sub_apply, dcaHessianOp_apply,
          dcaConvexGrad_apply]
        module
      rw [hg_eq, hasGradientAt_iff_hasFDerivAt, map_sub]
      have hsub := (hasGradientAt_dcaConvexPart lam 1 (0 : EuclideanMatrix n d) Y).hasFDerivAt.sub
        (hasGradientAt_dcaConvexPart 0 1 (0 : EuclideanMatrix n d) Y).hasFDerivAt
      have hfun : dcaConvexPart lam 1 (0 : EuclideanMatrix n d) (k := k) -
          dcaConvexPart 0 1 (0 : EuclideanMatrix n d) = fusionPenalty lam n := by
        ext Z; simp only [Pi.sub_apply]
        rw [dcaConvexPart_def, dcaConvexPart_def, fusionPenalty_zero_left, add_zero,
          add_sub_cancel_left]
      rwa [hfun] at hsub
  have hfderiv : fderiv ℝ (gradient (fusionPenalty lam n (k := k) (d := d))) X = L_op := by
    rw [funext fun Y ↦ (hgrad Y).gradient]; exact (L_op.hasFDerivAt (x := X)).fderiv
  have hdiff_hess : matrixHessian (fusionPenalty lam n) X =
      matrixHessian (dcaConvexPart lam 1 (0 : EuclideanMatrix n d)) X -
        matrixHessian (dcaConvexPart 0 1 (0 : EuclideanMatrix n d)) X := by
    ext u v; simp only [matrixHessian_apply, hfderiv, L_op, fderiv_gradient_dcaConvexPart,
      FunLike.coe_sub, Pi.sub_apply, inner_sub_left, Matrix.sub_apply]
  rw [hdiff_hess, matrixHessian_dcaConvexPart, matrixHessian_dcaConvexPart, zero_mul, zero_smul,
    add_zero, add_sub_cancel_left]

/-- Positive semidefiniteness of the fusion-penalty Hessian `∇^2 g_μ^{(2)}(X)` for `0 ≤ lam`. -/
theorem posSemidef_matrixHessian_fusionPenalty {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ)
    (X : EuclideanMatrix k d) : (matrixHessian (fusionPenalty lam n) X).PosSemidef := by
  rw [matrixHessian_fusionPenalty]
  exact ((SimpleGraph.posSemidef_lapMatrix ℝ (⊤ : SimpleGraph (Fin k))).kronecker
    Matrix.PosSemidef.one).smul (by positivity)

/-- Loewner order bound `∇^2 g_μ(X) - (n / μ) I_{kd} ⪰ 0` for `0 ≤ lam`. -/
theorem posSemidef_matrixHessian_sub {lam : ℝ} (hlam : 0 ≤ lam) (mu : ℝ)
    (A : EuclideanMatrix n d) (X : EuclideanMatrix k d) :
    (matrixHessian (dcaConvexPart lam mu A) X -
      ((n : ℝ) / mu) • (1 : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ)).PosSemidef := by
  rw [matrixHessian_dcaConvexPart, add_sub_cancel_left]
  exact ((SimpleGraph.posSemidef_lapMatrix ℝ (⊤ : SimpleGraph (Fin k))).kronecker
    Matrix.PosSemidef.one).smul (by positivity)

end HessianFormula

/-! ### 3. Strong convexity and gradient Lipschitz continuity of `g_μ` (Theorem 6.3(b)–(c)) -/

section StrongConvexityAndLipschitz
variable {n k d : ℕ}

/-- Theorem 6.3(b) quadratic lower bound: for `0 ≤ lam` and all `X, X' : EuclideanMatrix k d`,
`g_μ(X') ≥ g_μ(X) + ⟪∇g_μ(X), X' - X⟫ + (n / (2 μ)) ‖X' - X‖^2`. -/
theorem dcaConvexPart_ge_quad_lower_bound {lam : ℝ} (hlam : 0 ≤ lam) (mu : ℝ)
    (A : EuclideanMatrix n d) (X X' : EuclideanMatrix k d) :
    dcaConvexPart lam mu A X + ⟪gradient (dcaConvexPart lam mu A) X, X' - X⟫_ℝ +
      ((n : ℝ) / (2 * mu)) * ‖X' - X‖ ^ 2 ≤ dcaConvexPart lam mu A X' := by
  have htaylor := dcaConvexPart_add_sub lam mu A X (X' - X)
  rw [add_sub_cancel, ← gradient_dcaConvexPart] at htaylor
  linarith [fusionPenalty_nonneg hlam n (X' - X)]

/-- Theorem 6.3(b): for `0 ≤ lam`, `dcaConvexPart lam mu A` is
strongly convex on `Set.univ` with parameter `(n : ℝ) / mu`. -/
theorem strongConvexOn_dcaConvexPart {lam : ℝ} (hlam : 0 ≤ lam) (mu : ℝ)
    (A : EuclideanMatrix n d) :
    StrongConvexOn Set.univ ((n : ℝ) / mu) (dcaConvexPart lam mu A (k := k)) := by
  rw [strongConvexOn_iff_quad_lower_bound convex_univ
    (fun X _ ↦ (differentiableAt_dcaConvexPart lam mu A X).hasGradientAt)]
  intro X _ X' _; rw [div_div, mul_comm mu 2]
  exact dcaConvexPart_ge_quad_lower_bound hlam mu A X X'

/-- When `[NeZero n]`, `0 ≤ lam`, and `0 < mu`, the strong-convexity modulus `(n : ℝ) / mu` is
strictly positive and `dcaConvexPart lam mu A` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_dcaConvexPart [NeZero n] {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (A : EuclideanMatrix n d) :
    StrictConvexOn ℝ Set.univ (dcaConvexPart lam mu A (k := k)) :=
  (strongConvexOn_dcaConvexPart hlam mu A).strictConvexOn
    (div_pos (Nat.cast_pos.mpr (NeZero.pos n)) hmu)

private lemma sum_norm_sq_smul_sub (a b : ℝ) (D : EuclideanMatrix k d) :
    ∑ p : Fin k, ‖a • D p - b • ∑ j : Fin k, D j‖ ^ 2 =
      a ^ 2 * ‖D‖ ^ 2 - (2 * a * b - (k : ℝ) * b ^ 2) * ‖∑ j : Fin k, D j‖ ^ 2 := by
  set S : EuclideanSpace ℝ (Fin d) := ∑ j : Fin k, D j
  have hterm : ∀ p : Fin k, ‖a • D p - b • S‖ ^ 2 =
      a ^ 2 * ‖D p‖ ^ 2 - (2 * a * b) * ⟪D p, S⟫_ℝ + b ^ 2 * ‖S‖ ^ 2 := fun p ↦ by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right]; ring
  have hsum_in : ∑ p : Fin k, (2 * a * b) * ⟪D p, S⟫_ℝ = 2 * a * b * ‖S‖ ^ 2 := by
    rw [← Finset.mul_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← norm_sq_euclideanMatrix,
    hsum_in, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Exact complete-graph Laplacian squared-norm identity:
`∑ p, ‖∑_{j ≠ p} (D p - D j)‖^2 = k^2 ‖D‖^2 - k ‖∑ j, D j‖^2`. -/
theorem sum_norm_sq_erase_sub_eq (D : EuclideanMatrix k d) :
    ∑ p : Fin k, ‖∑ j ∈ Finset.univ.erase p, (D p - D j)‖ ^ 2 =
      (k : ℝ) ^ 2 * ‖D‖ ^ 2 - (k : ℝ) * ‖∑ j : Fin k, D j‖ ^ 2 := by
  have h1 : ∀ p : Fin k, ∑ j ∈ Finset.univ.erase p, (D p - D j) =
      (k : ℝ) • D p - (1 : ℝ) • ∑ j : Fin k, D j := fun p ↦ by rw [sum_erase_sub_eq, one_smul]
  simp_rw [h1]; rw [sum_norm_sq_smul_sub]; ring

private lemma norm_sq_gradient_dcaConvexPart_sub (lam mu : ℝ) (A : EuclideanMatrix n d)
    (X X' : EuclideanMatrix k d) :
    ‖gradient (dcaConvexPart lam mu A) X' - gradient (dcaConvexPart lam mu A) X‖ ^ 2 =
      ((n : ℝ) / mu + lam * (n : ℝ) * (k : ℝ)) ^ 2 * ‖X' - X‖ ^ 2 -
        (2 * ((n : ℝ) / mu) * (lam * (n : ℝ)) + (k : ℝ) * (lam * (n : ℝ)) ^ 2) *
          ‖∑ j : Fin k, (X' j - X j)‖ ^ 2 := by
  set D := X' - X
  have hsub : gradient (dcaConvexPart lam mu A) X' - gradient (dcaConvexPart lam mu A) X =
      dcaHessianOp lam mu n D := by
    rw [gradient_dcaConvexPart_eq_affine, gradient_dcaConvexPart_eq_affine,
      add_sub_add_right_eq_sub, ← map_sub]
  have hrow : ∀ p : Fin k, dcaHessianOp lam mu n D p =
      ((n : ℝ) / mu + lam * (n : ℝ) * (k : ℝ)) • D p -
        (lam * (n : ℝ)) • ∑ j : Fin k, D j := fun p ↦ by
    rw [dcaHessianOp_apply, sum_erase_sub_eq]; module
  rw [hsub, norm_sq_euclideanMatrix]; simp_rw [hrow]; rw [sum_norm_sq_smul_sub]
  simp only [D, PiLp.sub_apply]; ring

/-- Theorem 6.3(c): for `0 ≤ lam` and `0 < mu`, `∇g_μ` satisfies
`‖∇g_μ(X') - ∇g_μ(X)‖ ≤ (n / μ + λ n k) ‖X' - X‖` for all `X, X' : EuclideanMatrix k d`. -/
theorem norm_gradient_dcaConvexPart_sub_le {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (A : EuclideanMatrix n d) (X X' : EuclideanMatrix k d) :
    ‖gradient (dcaConvexPart lam mu A) X' - gradient (dcaConvexPart lam mu A) X‖ ≤
      ((n : ℝ) / mu + lam * (n : ℝ) * (k : ℝ)) * ‖X' - X‖ := by
  set L : ℝ := (n : ℝ) / mu + lam * (n : ℝ) * (k : ℝ)
  have hL_nn : 0 ≤ L := by positivity
  have hrem_nn : 0 ≤ (2 * ((n : ℝ) / mu) * (lam * (n : ℝ)) + (k : ℝ) * (lam * (n : ℝ)) ^ 2) *
      ‖∑ j : Fin k, (X' j - X j)‖ ^ 2 := by positivity
  have hsq : ‖gradient (dcaConvexPart lam mu A) X' - gradient (dcaConvexPart lam mu A) X‖ ^ 2 ≤
      (L * ‖X' - X‖) ^ 2 := by rw [norm_sq_gradient_dcaConvexPart_sub, mul_pow]; linarith
  nlinarith [norm_nonneg (gradient (dcaConvexPart lam mu A) X' -
    gradient (dcaConvexPart lam mu A) X), mul_nonneg hL_nn (norm_nonneg (X' - X))]

section FrobeniusLipschitz
open scoped Matrix.Norms.Frobenius

/-- Frobenius-norm form of Theorem 6.3(c) via `toMatrix`. -/
theorem frobenius_norm_gradient_dcaConvexPart_sub_le {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (A : EuclideanMatrix n d) (X X' : EuclideanMatrix k d) :
    ‖toMatrix (gradient (dcaConvexPart lam mu A) X') -
        toMatrix (gradient (dcaConvexPart lam mu A) X)‖ ≤
      ((n : ℝ) / mu + lam * (n : ℝ) * (k : ℝ)) * ‖toMatrix X' - toMatrix X‖ := by
  rw [← map_sub, ← map_sub, frobenius_norm_toMatrix, frobenius_norm_toMatrix]
  exact norm_gradient_dcaConvexPart_sub_le hlam hmu A X X'

end FrobeniusLipschitz

/-- Theorem 6.3(c): `gradient (dcaConvexPart lam mu A)` is
Lipschitz continuous with constant `n / μ + λ n k`. -/
theorem lipschitzWith_gradient_dcaConvexPart {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (A : EuclideanMatrix n d) :
    LipschitzWith (Real.toNNReal ((n : ℝ) / mu + lam * (n : ℝ) * (k : ℝ)))
      (gradient (dcaConvexPart lam mu A (k := k))) := by
  set L : ℝ := (n : ℝ) / mu + lam * (n : ℝ) * (k : ℝ)
  have hL_nn : 0 ≤ L := by positivity
  refine LipschitzWith.of_dist_le_mul fun X' X ↦ ?_
  rw [Real.coe_toNNReal L hL_nn, dist_eq_norm, dist_eq_norm]
  exact norm_gradient_dcaConvexPart_sub_le hlam hmu A X X'

/-- Sharpness of the Lipschitz constant `L = n / μ + λ n k` in Theorem 6.3(c): whenever `2 ≤ k`
and `d ≥ 1`, there exist distinct matrices `X ≠ X'` attaining equality in the Lipschitz bound. -/
theorem exists_norm_gradient_dcaConvexPart_sub_eq [NeZero d] {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) (hk : 2 ≤ k) (A : EuclideanMatrix n d) :
    ∃ X X' : EuclideanMatrix k d, X ≠ X' ∧
      ‖gradient (dcaConvexPart lam mu A) X' - gradient (dcaConvexPart lam mu A) X‖ =
        ((n : ℝ) / mu + lam * (n : ℝ) * (k : ℝ)) * ‖X' - X‖ := by
  let p0 : Fin k := ⟨0, by omega⟩; let p1 : Fin k := ⟨1, by omega⟩
  let i0 : Fin d := ⟨0, NeZero.pos d⟩
  let X' : EuclideanMatrix k d := basisMatrix p0 i0 - basisMatrix p1 i0
  refine ⟨0, X', fun h0 ↦ ?_, ?_⟩
  · have hrow : (0 : EuclideanMatrix k d) p0 i0 = X' p0 i0 := congr_arg (fun Y ↦ Y p0 i0) h0
    have hp10 : p0 ≠ p1 := by simp [p0, p1]
    simp [X', hp10, EuclideanSpace.single] at hrow
  · set L : ℝ := (n : ℝ) / mu + lam * (n : ℝ) * (k : ℝ)
    have hL_nn : 0 ≤ L := by positivity
    have hsum_zero : ∑ j : Fin k, (X' j - (0 : EuclideanMatrix k d) j) = 0 := by
      simp only [PiLp.zero_apply, sub_zero, X', PiLp.sub_apply, Finset.sum_sub_distrib,
        basisMatrix_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
    have hsq : ‖gradient (dcaConvexPart lam mu A) X' - gradient (dcaConvexPart lam mu A) 0‖ ^ 2 =
        (L * ‖X' - 0‖) ^ 2 := by
      rw [norm_sq_gradient_dcaConvexPart_sub, hsum_zero, norm_zero, zero_pow two_ne_zero,
        mul_zero, sub_zero, mul_pow]
    nlinarith [norm_nonneg (gradient (dcaConvexPart lam mu A) X' -
      gradient (dcaConvexPart lam mu A) 0), mul_nonneg hL_nn (norm_nonneg (X' - 0)),
      sq_nonneg (‖gradient (dcaConvexPart lam mu A) X' -
        gradient (dcaConvexPart lam mu A) 0‖ - L * ‖X' - 0‖)]

end StrongConvexityAndLipschitz

end Papers.arxiv_2601_16576
