module

/-
Source paper attribution (adapted work):
- Title: Constructal Evolution as a Nonsmooth Dynamical System:
  Stability and Selection of Flow Architectures
- Author: Pascal Stiefenhofer (Newcastle University, United Kingdom)
- Copyright: Copyright (c) 2026 Pascal Stiefenhofer
- Source: https://arxiv.org/abs/2603.06705 (arXiv:2603.06705v1)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer: Provided without warranties (CC BY 4.0 Section 5).
- Modifications: Adapted into a Lean 4 formalization and disproof suite;
  no endorsement by the original author is implied.
-/

public import Papers.arxiv_2603_06705.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Counterexamples and Formal Disproofs of Propositions 2.11, 2.14, and 2.20

This module proves formal `0-sorry` disproofs (with joint standing-assumption non-vacuity
witnesses on canonical Euclidean carriers) of three key structural sufficiency propositions in
Section 2 of `arXiv:2603.06705v1` (`paper_00-5.tex`):

1. **Refutation of Proposition 2.11 (`prop:dissipation_sufficient`, `paper_00-5.tex:817-856`)**:
   On $K = [-1, 1] \subset \mathbb{R}^1$ and $\mathcal{R}(x) = \|x\|$ at $x = 0 \in K$,
   $\partial_C \mathcal{R}(0) = \overline{B}(0, 1)$, $T_K(0) = \mathbb{R}^1$, $N_K(0) = \{0\}$,
   and $\Psi(0) = \mathrm{dist}^2(0, \partial_C \mathcal{R}(0) + N_K(0)) = 0$, whereas
   $e_0 \in F(0) = \Pi_{T_K(0)}(-\partial_C \mathcal{R}(0))$ satisfies
   $\mathcal{R}^\circ(0; e_0) = 1 > 0 = -\Psi(0)$ (`projected_subgradient_counterexample_norm`,
   `not_projected_subgradient_sufficiency`, `not_projected_subgradient_constructal_dissipation`).
2. **Refutation of Proposition 2.14 (`prop:transport_contraction`, `paper_00-5.tex:1086-1137`)**:
   On the compact convex 2D sublevel ellipsoid $K = \{x \in \mathbb{R}^2 : \mathcal{R}(x) \le 1\}$
   with $\mathcal{R}(x) = \frac{11}{4} x_0^2 + \frac{9}{2} x_0 x_1 + \frac{11}{4} x_1^2$
   ($\nabla^2 \mathcal{R} \succeq I$, $\lambda = 1$) and constant symmetric positive-definite
   mobility $M = \mathrm{diag}(1, 10) \succeq I$ ($m = 1$), **every** standing and local
   assumption (`IsFiniteArchitecture`, `IsFilippovRegularOn`, `IsViableOn`,
   `HasConstructalDissipation`, `IsResistanceDrivenAdjustment`, `HasUniformResistanceCurvature`)
   holds simultaneously, yet the regime Jacobian $J = -M \nabla^2 \mathcal{R}$ has Euclidean
   matrix measure $\mu(J) \ge \frac{55}{17} > 0 > -1 = -m\lambda$
   (`coupledJacobianMat_euclideanMatrixMeasure_ge`, `not_constant_mobility_contraction_bound`).
3. **Refutation of Proposition 2.20 (`prop:contraction_sufficient`, `paper_00-5.tex:1738-1804`)**:
   Refuted both for $L_M = 0$ in dimension $n = 2$ at $\nabla \mathcal{R}(0) = 0$
   (`not_gradient_type_structural_contraction`) and even in dimension $n = 1$ (where all matrices
   commute) on $\mathcal{N} = (0, 2)$ with $\mathcal{R}(x) = \frac{1}{2} x_0^2$, $M_1(x) = 3 - x_0$
   ($m = 1$, $L_M = 1$, $\lambda = 1$) at $x_0 = \frac{7}{4}$, where
   $\mu(\nabla f_1(x)) = \frac{1}{2} > -\frac{1}{8} = -m\lambda + \frac{L_M}{2} \|\nabla R(x)\|$
   (`scalar_variable_mobility_counterexample`).

## Main declarations

* `Papers.arxiv_2603_06705.projected_subgradient_counterexample_norm`
* `Papers.arxiv_2603_06705.not_projected_subgradient_sufficiency`
* `Papers.arxiv_2603_06705.not_projected_subgradient_constructal_dissipation`
* `Papers.arxiv_2603_06705.joint_assumptions_coupledEllipsoid`
* `Papers.arxiv_2603_06705.coupledJacobianMat_euclideanMatrixMeasure_ge`
* `Papers.arxiv_2603_06705.not_constant_mobility_contraction_bound`
* `Papers.arxiv_2603_06705.not_gradient_type_structural_contraction`
* `Papers.arxiv_2603_06705.scalar_variable_mobility_counterexample`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_06705

open scoped InnerProductSpace Matrix Pointwise Topology NNReal
open Filter MeasureTheory Metric Set

/-! ### 1. Disproof of Proposition 2.11 (`prop:dissipation_sufficient`, `paper_00-5.tex:817`) -/

/-- Symmetric compact convex admissible interval $K = [-1, 1] \subset \mathbb{R}^1$. -/
def symmUnitInterval : Set (ArchSpace 1) :=
  {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}

/-- Unfolding equation for `symmUnitInterval`. -/
theorem symmUnitInterval_def :
    symmUnitInterval = {x : ArchSpace 1 | x 0 ∈ Set.Icc (-1 : ℝ) 1} := rfl

/-- Nonsmooth $1$-Lipschitz convex resistance functional $\mathcal{R}(x) = \|x\|$ on
$\mathbb{R}^1$. -/
def normResistance (x : ArchSpace 1) : ℝ :=
  ‖x‖

/-- Unit basis vector $e_0 = (1) \in \mathbb{R}^1$. -/
def unitBasisVec1 : ArchSpace 1 :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- Unfolding equation for `unitBasisVec1`. -/
theorem unitBasisVec1_def :
    unitBasisVec1 = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := rfl

/-- `symmUnitInterval` is nonempty, closed, and convex. -/
theorem symmUnitInterval_nonempty_isClosed_convex :
    symmUnitInterval.Nonempty ∧ IsClosed symmUnitInterval ∧ Convex ℝ symmUnitInterval := by
  refine ⟨⟨0, by simp [symmUnitInterval]⟩, ?_, ?_⟩
  · have heq : symmUnitInterval =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Icc (-1 : ℝ) 1 := rfl
    rw [heq]
    exact isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  · intro x hx y hy a b ha hb hab
    simp only [symmUnitInterval, Set.mem_ofPred] at hx hy ⊢
    have hcoord : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
    rw [hcoord]
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩

/-- `normResistance` is locally Lipschitz at every point of $\mathbb{R}^1$. -/
theorem isLocallyLipschitzAt_normResistance (x : ArchSpace 1) :
    VariationalAnalysis.IsLocallyLipschitzAt normResistance x :=
  (VariationalAnalysis.isLocallyLipschitzWithAt_norm x).isLocallyLipschitzAt

/-- At the interior point $0 \in [-1, 1]$, the Bouligand tangent cone is all of $\mathbb{R}^1$. -/
theorem bouligandTangentCone_symmUnitInterval_zero :
    Optimization.bouligandTangentCone symmUnitInterval 0 = Set.univ := by
  obtain ⟨_, _, hconv⟩ := symmUnitInterval_nonempty_isClosed_convex
  have h0 : (0 : ArchSpace 1) ∈ symmUnitInterval := by simp [symmUnitInterval]
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
  apply Optimization.radialCone_subset_bouligandTangentCone hconv h0
  rw [Optimization.mem_radialCone_iff]
  let t : ℝ := (‖v‖ + 1)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by positivity)
  have hy_mem : t • v ∈ symmUnitInterval := by
    simp only [symmUnitInterval, Set.mem_ofPred]
    have habs : |(t • v) 0| ≤ 1 := by
      have h1 : |(t • v) 0| = ‖t • v‖ := by
        rw [EuclideanSpace.norm_eq]
        simp [Real.sqrt_sq_eq_abs]
      have h2 : ‖t • v‖ = ‖v‖ / (‖v‖ + 1) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        dsimp [t]
        ring
      have h3 : ‖v‖ / (‖v‖ + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith [norm_nonneg v])
      linarith
    exact abs_le.mp habs
  refine ⟨h0, ‖v‖ + 1, by positivity, t • v, hy_mem, ?_⟩
  rw [sub_zero, smul_smul]
  dsimp [t]
  rw [mul_inv_cancel₀ (by positivity), one_smul]

/-- Concrete counterexample to Proposition 2.11 (`paper_00-5.tex:817-856`) on $K = [-1, 1]$ and
$\mathcal{R}(x) = \|x\|$ at $x = 0$: $\Psi(0) = 0$, yet $e_0 \in F(0)$ satisfies
$\mathcal{R}^\circ(0; e_0) = 1 > 0 = -\Psi(0)$. -/
theorem projected_subgradient_counterexample_norm :
    kktResidualSq symmUnitInterval normResistance 0 = 0 ∧
    unitBasisVec1 ∈ projectedSubgradientMap symmUnitInterval normResistance 0 ∧
    clarkeDirDerivReal normResistance 0 unitBasisVec1 = 1 ∧
    -kktResidualSq symmUnitInterval normResistance 0 <
      clarkeDirDerivReal normResistance 0 unitBasisVec1 := by
  obtain ⟨_, _, hconv⟩ := symmUnitInterval_nonempty_isClosed_convex
  have h0_mem : (0 : ArchSpace 1) ∈ symmUnitInterval := by simp [symmUnitInterval]
  have hnorm_e : ‖unitBasisVec1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [unitBasisVec1]
  have h0_sub : (0 : ArchSpace 1) ∈ VariationalAnalysis.clarkeGradSubdiff normResistance 0 := by
    apply VariationalAnalysis.zero_mem_clarkeGradSubdiff_of_isLocalMin
    exact Filter.Eventually.of_forall fun y ↦ by simp [normResistance]
  have h0_norm_cone :
      (0 : ArchSpace 1) ∈ VariationalAnalysis.clarkeNormalCone symmUnitInterval 0 := by
    rw [VariationalAnalysis.clarkeNormalCone_eq_convexNormalCone hconv h0_mem]
    exact VariationalAnalysis.zero_mem_convexNormalCone h0_mem
  have h0_sum : (0 : ArchSpace 1) ∈
      VariationalAnalysis.clarkeGradSubdiff normResistance 0 +
      VariationalAnalysis.clarkeNormalCone symmUnitInterval 0 :=
    ⟨0, h0_sub, 0, h0_norm_cone, by simp⟩
  have hPsi0 : kktResidualSq symmUnitInterval normResistance 0 = 0 := by
    rw [kktResidualSq_def, Metric.infDist_zero_of_mem h0_sum]
    ring
  have hnr : normResistance = fun x : ArchSpace 1 ↦ ‖x‖ := rfl
  have hneg_e_sub :
      -unitBasisVec1 ∈ VariationalAnalysis.clarkeGradSubdiff normResistance 0 := by
    rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le]
    intro v
    rw [hnr, VariationalAnalysis.clarkeDirDeriv_norm_zero]
    exact EReal.coe_le_coe_iff.mpr (by
      calc ⟪-unitBasisVec1, v⟫_ℝ ≤ ‖-unitBasisVec1‖ * ‖v‖ := real_inner_le_norm _ _
        _ = 1 * ‖v‖ := by rw [norm_neg, hnorm_e]
        _ = ‖v‖ := one_mul _)
  have he_mem_F : unitBasisVec1 ∈ projectedSubgradientMap symmUnitInterval normResistance 0 := by
    rw [mem_projectedSubgradientMap_iff]
    refine ⟨-unitBasisVec1, hneg_e_sub, ?_⟩
    rw [neg_neg, bouligandTangentCone_symmUnitInterval_zero,
      Optimization.metricProj_eq_self (Set.mem_univ unitBasisVec1)]
  have hdir : clarkeDirDerivReal normResistance 0 unitBasisVec1 = 1 := by
    rw [clarkeDirDerivReal_def, hnr, VariationalAnalysis.clarkeDirDeriv_norm_zero]
    simp [hnorm_e]
  exact ⟨hPsi0, he_mem_F, hdir, by linarith⟩

/-- Formal refutation of Proposition 2.11 (`prop:dissipation_sufficient`,
`paper_00-5.tex:817-856`): the claimed projected-subgradient dissipation inequality
$\sup_{v \in F(x)} \mathcal{R}^\circ(x; v) \le -\Psi(x)$ is false under all stated hypotheses. -/
theorem not_projected_subgradient_sufficiency :
    ¬ (∀ (n : ℕ) (K : Set (ArchSpace n)) (R : ArchSpace n → ℝ),
      K.Nonempty → IsClosed K → Convex ℝ K →
      (∀ x ∈ K, VariationalAnalysis.IsLocallyLipschitzAt R x) →
      ∀ x ∈ K, ∀ v ∈ projectedSubgradientMap K R x,
        clarkeDirDerivReal R x v ≤ -kktResidualSq K R x) := by
  intro hclaim
  obtain ⟨hne, hclosed, hconv⟩ := symmUnitInterval_nonempty_isClosed_convex
  obtain ⟨_, hv_mem, _, hlt⟩ := projected_subgradient_counterexample_norm
  have h0_mem : (0 : ArchSpace 1) ∈ symmUnitInterval := by simp [symmUnitInterval]
  have hle := hclaim 1 symmUnitInterval normResistance hne hclosed hconv
    (fun x _ ↦ isLocallyLipschitzAt_normResistance x) 0 h0_mem unitBasisVec1 hv_mem
  linarith

/-- Formal refutation of the concluding claim of Proposition 2.11 (`paper_00-5.tex:854-855`) that
`HasConstructalDissipation` holds automatically with $\alpha = 1$. -/
theorem not_projected_subgradient_constructal_dissipation :
    ¬ HasConstructalDissipation symmUnitInterval
      (projectedSubgradientMap symmUnitInterval normResistance) normResistance 1
      (kktResidualSq symmUnitInterval normResistance) := by
  intro hdiss
  obtain ⟨hPsi0, hv_mem, hdir, _⟩ := projected_subgradient_counterexample_norm
  have h0_mem : (0 : ArchSpace 1) ∈ symmUnitInterval := by simp [symmUnitInterval]
  have hle := hdiss.2.2.2.2 0 h0_mem unitBasisVec1 hv_mem
  linarith

/-! ### 2. Disproof of Proposition 2.14 (`prop:transport_contraction`, `paper_00-5.tex:1086`) -/

/-- Constant symmetric positive-definite anisotropic mobility matrix $M = \mathrm{diag}(1, 10)$
satisfying $M = M^\top \succeq 1 \cdot I_2$ ($m = 1$). -/
def anisoMobilityMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ), 0; 0, 10]

/-- Constant symmetric positive-definite Hessian matrix
$H = \begin{pmatrix} 11/2 & 9/2 \\ 9/2 & 11/2 \end{pmatrix} \succeq 1 \cdot I_2$ ($\lambda = 1$). -/
def coupledHessianMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(11 / 2 : ℝ), (9 / 2 : ℝ); (9 / 2 : ℝ), (11 / 2 : ℝ)]

/-- Smooth strongly convex quadratic resistance functional
$\mathcal{R}(x) = \frac{1}{2} \langle x, H x \rangle$ on $\mathbb{R}^2$. -/
def coupledQuadResistance (x : ArchSpace 2) : ℝ :=
  (11 / 4 : ℝ) * (x 0) ^ 2 + (9 / 2 : ℝ) * (x 0) * (x 1) + (11 / 4 : ℝ) * (x 1) ^ 2

/-- Compact convex admissible sublevel ellipsoid
$K = \{x \in \mathbb{R}^2 : \mathcal{R}(x) \le 1\}$. -/
def coupledEllipsoidArch : Set (ArchSpace 2) :=
  {x | coupledQuadResistance x ≤ 1}

/-- Constant Jacobian matrix $J = -M H = -\begin{pmatrix} 11/2 & 9/2 \\ 45 & 55 \end{pmatrix}$ of
the constant-mobility gradient flow $\dot{x} = -M \nabla \mathcal{R}(x)$. -/
def coupledJacobianMat : Matrix (Fin 2) (Fin 2) ℝ :=
  -(anisoMobilityMat * coupledHessianMat)

/-- Smooth single-regime resistance-driven velocity vector $f(x) = -M \nabla \mathcal{R}(x)$. -/
def coupledGradFlowVec (x : ArchSpace 2) : ArchSpace 2 :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) coupledJacobianMat x

/-- Singleton Filippov map $F(x) = \{-M \nabla \mathcal{R}(x)\}$. -/
def coupledGradFlowField (x : ArchSpace 2) : Set (ArchSpace 2) :=
  {coupledGradFlowVec x}

/-- Continuous squared-gradient dissipation rate $\Psi(x) = \|\nabla \mathcal{R}(x)\|^2$. -/
def coupledDissipationPsi (x : ArchSpace 2) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) coupledHessianMat x‖ ^ 2

private lemma norm_sq_archSpace2 (v : ArchSpace 2) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma inner_archSpace2 (u v : ArchSpace 2) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, mul_comm]

private lemma contDiff_coupledQuadResistance : ContDiff ℝ 2 coupledQuadResistance := by
  let p0 : ArchSpace 2 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : ArchSpace 2 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp0 : ContDiff ℝ 2 p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 2 p1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  change ContDiff ℝ 2 (fun x : ArchSpace 2 ↦
    (11 / 4 : ℝ) * (p0 x) ^ 2 + (9 / 2 : ℝ) * p0 x * p1 x + (11 / 4 : ℝ) * (p1 x) ^ 2)
  exact ((contDiff_const.mul (hp0.pow 2)).add
    ((contDiff_const.mul hp0).mul hp1)).add (contDiff_const.mul (hp1.pow 2))

private lemma toEuclideanCLM_anisoMobility_apply (v : ArchSpace 2) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) anisoMobilityMat v) 0 = v 0 ∧
    (Matrix.toEuclideanCLM (𝕜 := ℝ) anisoMobilityMat v) 1 = 10 * v 1 := by
  constructor <;>
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, anisoMobilityMat]

private lemma toEuclideanCLM_coupledHessian_apply (v : ArchSpace 2) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) coupledHessianMat v) 0 =
      (11 / 2 : ℝ) * v 0 + (9 / 2 : ℝ) * v 1 ∧
    (Matrix.toEuclideanCLM (𝕜 := ℝ) coupledHessianMat v) 1 =
      (9 / 2 : ℝ) * v 0 + (11 / 2 : ℝ) * v 1 := by
  constructor <;>
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      coupledHessianMat]

private lemma convexOn_univ_coupledQuadResistance :
    ConvexOn ℝ Set.univ coupledQuadResistance := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have hquad_nn : 0 ≤ a * b * ((11 / 4 : ℝ) * (x 0 - y 0) ^ 2 +
      (9 / 2 : ℝ) * (x 0 - y 0) * (x 1 - y 1) + (11 / 4 : ℝ) * (x 1 - y 1) ^ 2) :=
    mul_nonneg (mul_nonneg ha hb) (by
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1),
        sq_nonneg ((x 0 - y 0) + (x 1 - y 1))])
  have hid : coupledQuadResistance (a • x + b • y) =
      a * coupledQuadResistance x + b * coupledQuadResistance y -
      a * b * ((11 / 4 : ℝ) * (x 0 - y 0) ^ 2 +
        (9 / 2 : ℝ) * (x 0 - y 0) * (x 1 - y 1) + (11 / 4 : ℝ) * (x 1 - y 1) ^ 2) := by
    simp only [coupledQuadResistance, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb_eq]
    ring
  simp only [smul_eq_mul]
  linarith

private lemma hasStrictFDerivAt_coupledQuadResistance (x : ArchSpace 2) :
    HasStrictFDerivAt coupledQuadResistance
      (innerSL ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) coupledHessianMat x)) x := by
  let p0 : ArchSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : ArchSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp0 : HasStrictFDerivAt (fun y : ArchSpace 2 ↦ y 0) p0 x := p0.hasStrictFDerivAt
  have hp1 : HasStrictFDerivAt (fun y : ArchSpace 2 ↦ y 1) p1 x := p1.hasStrictFDerivAt
  have h1 := ((hp0.pow 2).const_mul (11 / 4 : ℝ)).add
    (((hp0.mul hp1).const_mul (9 / 2 : ℝ)).add ((hp1.pow 2).const_mul (11 / 4 : ℝ)))
  have hfun : coupledQuadResistance =
      ((fun y : ArchSpace 2 ↦ (11 / 4 : ℝ) * (y 0) ^ 2) +
        ((fun y : ArchSpace 2 ↦ (9 / 2 : ℝ) * (((fun z : ArchSpace 2 ↦ z 0) *
          (fun z : ArchSpace 2 ↦ z 1)) y)) +
        (fun y : ArchSpace 2 ↦ (11 / 4 : ℝ) * (y 1) ^ 2))) := by
    ext y
    simp only [coupledQuadResistance, Pi.add_apply, Pi.mul_apply]
    ring
  rw [hfun]
  refine h1.congr_fderiv ?_
  ext v
  obtain ⟨hx0, hx1⟩ := toEuclideanCLM_coupledHessian_apply x
  rw [innerSL_apply_apply, inner_archSpace2, hx0, hx1]
  simp [p0, p1, PiLp.proj_apply]
  ring

private lemma fderiv_coupledQuadResistance_eq :
    fderiv ℝ coupledQuadResistance =
      ((innerSL ℝ : ArchSpace 2 →L[ℝ] (ArchSpace 2 →L[ℝ] ℝ)).comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) coupledHessianMat) :
        ArchSpace 2 →L[ℝ] (ArchSpace 2 →L[ℝ] ℝ)) := by
  ext x v
  rw [(hasStrictFDerivAt_coupledQuadResistance x).hasFDerivAt.fderiv]
  rfl

private lemma toDual_symm_fderiv_coupledQuadResistance (y : ArchSpace 2) :
    (InnerProductSpace.toDual ℝ (ArchSpace 2)).symm (fderiv ℝ coupledQuadResistance y) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) coupledHessianMat y := by
  apply (InnerProductSpace.toDual ℝ (ArchSpace 2)).injective
  ext v
  rw [LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
    fderiv_coupledQuadResistance_eq]
  rfl

/-- Joint non-vacuity of **all** Section 2 standing and local assumptions on the 2D quadratic
system `(coupledEllipsoidArch, coupledGradFlowField, coupledQuadResistance, anisoMobilityMat)`
(`paper_00-5.tex:219-1074`). -/
theorem joint_assumptions_coupledEllipsoid :
    IsFiniteArchitecture coupledEllipsoidArch ∧
    Convex ℝ coupledEllipsoidArch ∧
    IsFilippovRegularOn coupledEllipsoidArch coupledGradFlowField ∧
    IsViableOn coupledEllipsoidArch coupledGradFlowField ∧
    HasConstructalDissipation coupledEllipsoidArch coupledGradFlowField
      coupledQuadResistance 1 coupledDissipationPsi ∧
    IsResistanceDrivenAdjustment coupledEllipsoidArch coupledGradFlowField
      coupledQuadResistance (fun _ ↦ anisoMobilityMat) 1 ∧
    HasUniformResistanceCurvature coupledEllipsoidArch coupledQuadResistance 1 := by
  have hR_cont : Continuous coupledQuadResistance := contDiff_coupledQuadResistance.continuous
  have hK_closed : IsClosed coupledEllipsoidArch :=
    isClosed_Iic.preimage hR_cont
  have hK_sub : coupledEllipsoidArch ⊆ Metric.closedBall 0 2 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hlow : (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ coupledQuadResistance x := by
      rw [norm_sq_archSpace2, coupledQuadResistance]
      nlinarith [sq_nonneg (x 0 + x 1)]
    have hle1 : coupledQuadResistance x ≤ 1 := hx
    have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by nlinarith
    nlinarith [norm_nonneg x]
  have hK_fin : IsFiniteArchitecture coupledEllipsoidArch :=
    ⟨⟨0, by simp [coupledEllipsoidArch, coupledQuadResistance]⟩,
      IsCompact.of_isClosed_subset (isCompact_closedBall 0 2) hK_closed hK_sub⟩
  have hK_conv : Convex ℝ coupledEllipsoidArch := fun x hx y hy a b ha hb hab ↦ by
    simp only [coupledEllipsoidArch, Set.mem_ofPred] at hx hy ⊢
    calc coupledQuadResistance (a • x + b • y)
        ≤ a * coupledQuadResistance x + b * coupledQuadResistance y :=
          convexOn_univ_coupledQuadResistance.2 trivial trivial ha hb hab
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith
  have hvec_cont : Continuous coupledGradFlowVec :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) coupledJacobianMat).continuous
  have hF_reg : IsFilippovRegularOn coupledEllipsoidArch coupledGradFlowField := by
    refine ⟨fun x _ ↦ ⟨coupledGradFlowVec x, rfl⟩,
      fun x _ ↦ isCompact_singleton,
      fun x _ ↦ convex_singleton _,
      fun x _ U hU_open hsub ↦ ?_,
      fun x _ ↦ ?_⟩
    · have hxU : coupledGradFlowVec x ∈ U := hsub rfl
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
        (hvec_cont.continuousAt.preimage_mem_nhds (hU_open.mem_nhds hxU))
      exact ⟨δ, hδ_pos, fun y _ hy v hv ↦ by rw [hv]; exact hδ hy⟩
    · refine ⟨1, zero_lt_one, ‖coupledGradFlowVec x‖ +
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) coupledJacobianMat‖, by positivity, fun y _ hy v hv ↦ ?_⟩
      rw [hv]
      have h1 : ‖coupledGradFlowVec y - coupledGradFlowVec x‖ ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) coupledJacobianMat‖ * ‖y - x‖ := by
        simpa [coupledGradFlowVec, map_sub] using
          (Matrix.toEuclideanCLM (𝕜 := ℝ) coupledJacobianMat).le_opNorm (y - x)
      have h2 : ‖y - x‖ ≤ 1 := (dist_eq_norm y x ▸ hy).le
      have htri : ‖coupledGradFlowVec y‖ ≤
          ‖coupledGradFlowVec x‖ + ‖coupledGradFlowVec y - coupledGradFlowVec x‖ := by
        calc ‖coupledGradFlowVec y‖
            = ‖coupledGradFlowVec x + (coupledGradFlowVec y - coupledGradFlowVec x)‖ := by
              rw [add_sub_cancel]
          _ ≤ ‖coupledGradFlowVec x‖ + ‖coupledGradFlowVec y - coupledGradFlowVec x‖ :=
              norm_add_le _ _
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) coupledJacobianMat)]
  have hvec_eq_neg_MG : ∀ x : ArchSpace 2,
      coupledGradFlowVec x = -Matrix.toEuclideanCLM (𝕜 := ℝ) anisoMobilityMat
        (Matrix.toEuclideanCLM (𝕜 := ℝ) coupledHessianMat x) := fun x ↦ by
    simp [coupledGradFlowVec, coupledJacobianMat, map_neg, map_mul]
  have hM_coerc : ∀ v : ArchSpace 2,
      1 * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) anisoMobilityMat v⟫_ℝ := fun v ↦ by
    obtain ⟨hm0, hm1⟩ := toEuclideanCLM_anisoMobility_apply v
    rw [norm_sq_archSpace2, inner_archSpace2, hm0, hm1]
    nlinarith [sq_nonneg (v 1)]
  have hH_coerc : ∀ v : ArchSpace 2,
      1 * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) coupledHessianMat v⟫_ℝ := fun v ↦ by
    obtain ⟨hh0, hh1⟩ := toEuclideanCLM_coupledHessian_apply v
    rw [norm_sq_archSpace2, inner_archSpace2, hh0, hh1]
    nlinarith [sq_nonneg (v 0 + v 1)]
  have hviab : IsViableOn coupledEllipsoidArch coupledGradFlowField := by
    intro x hx
    refine ⟨coupledGradFlowVec x, rfl, ?_⟩
    apply Optimization.radialCone_subset_bouligandTangentCone hK_conv hx
    rw [Optimization.mem_radialCone_iff]
    let t : ℝ := 1 / 1000
    refine ⟨hx, 1000, by norm_num, x + t • coupledGradFlowVec x, ?_, ?_⟩
    · simp only [coupledEllipsoidArch, Set.mem_ofPred] at hx ⊢
      obtain ⟨hg0, hg1⟩ := toEuclideanCLM_coupledHessian_apply x
      obtain ⟨hm0, hm1⟩ :=
        toEuclideanCLM_anisoMobility_apply (Matrix.toEuclideanCLM (𝕜 := ℝ) coupledHessianMat x)
      have hv0 : coupledGradFlowVec x 0 = -((11 / 2 : ℝ) * x 0 + (9 / 2 : ℝ) * x 1) := by
        rw [hvec_eq_neg_MG x, PiLp.neg_apply, hm0, hg0]
      have hv1 : coupledGradFlowVec x 1 = -10 * ((9 / 2 : ℝ) * x 0 + (11 / 2 : ℝ) * x 1) := by
        rw [hvec_eq_neg_MG x, PiLp.neg_apply, hm1, hg1]
        ring
      have hstep_le : coupledQuadResistance (x + t • coupledGradFlowVec x) ≤
          coupledQuadResistance x := by
        simp only [coupledQuadResistance, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hv0, hv1, t]
        nlinarith [sq_nonneg ((11 / 2 : ℝ) * x 0 + (9 / 2 : ℝ) * x 1),
          sq_nonneg ((9 / 2 : ℝ) * x 0 + (11 / 2 : ℝ) * x 1),
          sq_nonneg (x 0 - x 1)]
      exact hstep_le.trans hx
    · dsimp [t]
      rw [add_sub_cancel_left, smul_smul]
      norm_num
  have hdiss : HasConstructalDissipation coupledEllipsoidArch coupledGradFlowField
      coupledQuadResistance 1 coupledDissipationPsi := by
    refine ⟨zero_lt_one, ?_, fun _ _ ↦ sq_nonneg _, fun x _ ↦ ?_, fun x _ v hv ↦ ?_⟩
    · unfold coupledDissipationPsi
      exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) coupledHessianMat).continuous.norm.pow 2).continuousOn
    · exact VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
        convexOn_univ_coupledQuadResistance hR_cont.continuousAt
    · rw [hv, clarkeDirDerivReal_of_hasStrictFDerivAt (hasStrictFDerivAt_coupledQuadResistance x),
        hvec_eq_neg_MG x, inner_neg_right, coupledDissipationPsi]
      have hco := hM_coerc (Matrix.toEuclideanCLM (𝕜 := ℝ) coupledHessianMat x)
      linarith
  have hM_symm : anisoMobilityMat.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [anisoMobilityMat]
  have hres_driv : IsResistanceDrivenAdjustment coupledEllipsoidArch coupledGradFlowField
      coupledQuadResistance (fun _ ↦ anisoMobilityMat) 1 := by
    refine ⟨zero_lt_one, (LipschitzWith.const _).locallyLipschitz, fun _ _ ↦ hM_symm,
      fun _ _ v ↦ hM_coerc v, fun x _ ↦ ?_, fun x hx v hv ↦ ?_⟩
    · simp only [coupledGradFlowField, hvec_eq_neg_MG x,
        toDual_symm_fderiv_coupledQuadResistance x]
    · rw [hv, (hasStrictFDerivAt_coupledQuadResistance x).clarkeGradSubdiff_eq_singleton]
      refine ⟨coupledGradFlowVec x, ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) coupledHessianMat x, rfl,
        (hvec_eq_neg_MG x).symm⟩, 0, Optimization.zero_mem_bouligandTangentCone hx, by simp⟩
  have hcurv : HasUniformResistanceCurvature coupledEllipsoidArch coupledQuadResistance 1 := by
    refine ⟨zero_lt_one, Set.univ, isOpen_univ, Set.subset_univ _,
      contDiff_coupledQuadResistance.contDiffOn, fun x _ v ↦ ?_⟩
    rw [fderiv_coupledQuadResistance_eq, ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [real_inner_comm]
    exact hH_coerc v
  exact ⟨hK_fin, hK_conv, hF_reg, hviab, hdiss, hres_driv, hcurv⟩

/-- Despite $M = M^\top \succeq 1 \cdot I_2$ ($m = 1$) and $H = H^\top \succeq 1 \cdot I_2$
($\lambda = 1$), the Jacobian $J = -M H$ of $\dot{x} = -M \nabla \mathcal{R}(x)$ has strictly
positive Euclidean matrix measure $\mu(J) \ge \frac{55}{17} > 0 > -1 = -m\lambda$
(`paper_00-5.tex:1098-1110`). -/
theorem coupledJacobianMat_euclideanMatrixMeasure_ge :
    (55 / 17 : ℝ) ≤ euclideanMatrixMeasure coupledJacobianMat ∧
    (0 : ℝ) < euclideanMatrixMeasure coupledJacobianMat ∧
    -(1 : ℝ) * 1 < euclideanMatrixMeasure coupledJacobianMat := by
  let u : ArchSpace 2 := WithLp.toLp 2 ![4 / Real.sqrt 17, -(1 / Real.sqrt 17)]
  have hsqrt_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hu_norm_sq : ‖u‖ ^ 2 = 1 := by
    rw [norm_sq_archSpace2]
    have u0_eq : u 0 = 4 / Real.sqrt 17 := rfl
    have u1_eq : u 1 = -(1 / Real.sqrt 17) := rfl
    rw [u0_eq, u1_eq, div_pow, neg_sq, div_pow, hsqrt_sq]
    norm_num
  have hJu_coord :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) coupledJacobianMat u) 0 = -(35 / (2 * Real.sqrt 17)) ∧
      (Matrix.toEuclideanCLM (𝕜 := ℝ) coupledJacobianMat u) 1 = -(125 / Real.sqrt 17) := by
    have hJ00 : coupledJacobianMat 0 0 = -(11 / 2 : ℝ) := by
      norm_num [coupledJacobianMat, anisoMobilityMat, coupledHessianMat, Matrix.mul_apply,
        Fin.sum_univ_two]
    have hJ01 : coupledJacobianMat 0 1 = -(9 / 2 : ℝ) := by
      norm_num [coupledJacobianMat, anisoMobilityMat, coupledHessianMat, Matrix.mul_apply,
        Fin.sum_univ_two]
    have hJ10 : coupledJacobianMat 1 0 = -45 := by
      norm_num [coupledJacobianMat, anisoMobilityMat, coupledHessianMat, Matrix.mul_apply,
        Fin.sum_univ_two]
    have hJ11 : coupledJacobianMat 1 1 = -55 := by
      norm_num [coupledJacobianMat, anisoMobilityMat, coupledHessianMat, Matrix.mul_apply,
        Fin.sum_univ_two]
    have u0_eq : u 0 = 4 / Real.sqrt 17 := rfl
    have u1_eq : u 1 = -(1 / Real.sqrt 17) := rfl
    constructor
    · have h0 := congrFun (Matrix.ofLp_toEuclideanCLM coupledJacobianMat u) 0
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) coupledJacobianMat u) 0 =
        (coupledJacobianMat *ᵥ u.ofLp) 0 at h0
      rw [h0]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hJ00, hJ01]
      change -(11 / 2 : ℝ) * u 0 + -(9 / 2 : ℝ) * u 1 = _
      rw [u0_eq, u1_eq]
      ring
    · have h1 := congrFun (Matrix.ofLp_toEuclideanCLM coupledJacobianMat u) 1
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) coupledJacobianMat u) 1 =
        (coupledJacobianMat *ᵥ u.ofLp) 1 at h1
      rw [h1]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hJ10, hJ11]
      change (-45 : ℝ) * u 0 + (-55 : ℝ) * u 1 = _
      rw [u0_eq, u1_eq]
      ring
  have hinner : ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) coupledJacobianMat u⟫_ℝ = 55 / 17 := by
    rw [inner_archSpace2, hJu_coord.1, hJu_coord.2]
    have u0_eq : u 0 = 4 / Real.sqrt 17 := rfl
    have u1_eq : u 1 = -(1 / Real.sqrt 17) := rfl
    rw [u0_eq, u1_eq]
    have hne : Real.sqrt 17 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hne]
    nlinarith [hsqrt_sq]
  have hray := inner_le_euclideanMatrixMeasure_mul_norm_sq coupledJacobianMat u
  rw [hu_norm_sq, mul_one, hinner] at hray
  exact ⟨hray, by linarith, by linarith⟩

/-- Formal refutation of Proposition 2.14 (`prop:transport_contraction`,
`paper_00-5.tex:1086-1111`): under all standing and local assumptions (`IsFiniteArchitecture`,
`IsFilippovRegularOn`, `IsViableOn`, `HasConstructalDissipation`, `IsResistanceDrivenAdjustment`
with constant mobility $M \succeq m I$, and `HasUniformResistanceCurvature` with
$\nabla^2 \mathcal{R} \succeq \lambda I$), the Euclidean matrix-measure bound
$\mu(J(x)) \le -m\lambda$ is false. -/
theorem not_constant_mobility_contraction_bound :
    ¬ (∀ (n : ℕ) (K : Set (ArchSpace n)) (R : ArchSpace n → ℝ)
        (M : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
        (α : ℝ) (Ψ : ArchSpace n → ℝ) (m lam : ℝ),
      IsFiniteArchitecture K →
      Convex ℝ K →
      IsFilippovRegularOn K (fun x ↦ {-Matrix.toEuclideanCLM (𝕜 := ℝ) (M * H) x}) →
      IsViableOn K (fun x ↦ {-Matrix.toEuclideanCLM (𝕜 := ℝ) (M * H) x}) →
      HasConstructalDissipation K (fun x ↦ {-Matrix.toEuclideanCLM (𝕜 := ℝ) (M * H) x}) R α Ψ →
      IsResistanceDrivenAdjustment K (fun x ↦ {-Matrix.toEuclideanCLM (𝕜 := ℝ) (M * H) x}) R
        (fun _ ↦ M) m →
      HasUniformResistanceCurvature K R lam →
      (∀ x ∈ K, fderiv ℝ (fun y ↦ -Matrix.toEuclideanCLM (𝕜 := ℝ) (M * H) y) x =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (-(M * H))) →
      euclideanMatrixMeasure (-(M * H)) ≤ -m * lam) := by
  intro hclaim
  obtain ⟨hK_fin, hK_conv, hF_reg, hviab, hdiss, hres, hcurv⟩ :=
    joint_assumptions_coupledEllipsoid
  have hjac : ∀ x ∈ coupledEllipsoidArch,
      fderiv ℝ (fun y ↦ -Matrix.toEuclideanCLM (𝕜 := ℝ) (anisoMobilityMat * coupledHessianMat) y)
        x = Matrix.toEuclideanCLM (𝕜 := ℝ) coupledJacobianMat := fun x _ ↦ by
    have heq : (fun y ↦ -Matrix.toEuclideanCLM (𝕜 := ℝ) (anisoMobilityMat * coupledHessianMat) y) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) coupledJacobianMat : ArchSpace 2 → ArchSpace 2) := by
      ext y i
      simp [coupledJacobianMat, map_neg]
    rw [heq, ContinuousLinearMap.fderiv]
  have hfield_eq :
      (fun x ↦ {-Matrix.toEuclideanCLM (𝕜 := ℝ) (anisoMobilityMat * coupledHessianMat) x}) =
      coupledGradFlowField := by
    ext x v
    simp [coupledGradFlowField, coupledGradFlowVec, coupledJacobianMat, map_neg]
  rw [← hfield_eq] at hF_reg hviab hdiss hres
  have hle := hclaim 2 coupledEllipsoidArch coupledQuadResistance anisoMobilityMat
    coupledHessianMat 1 coupledDissipationPsi 1 1 hK_fin hK_conv hF_reg hviab hdiss hres hcurv
    hjac
  change euclideanMatrixMeasure coupledJacobianMat ≤ -1 * 1 at hle
  obtain ⟨hge, _, _⟩ := coupledJacobianMat_euclideanMatrixMeasure_ge
  linarith

/-! ### 3. Disproof of Proposition 2.20 (`prop:contraction_sufficient`, `paper_00-5.tex:1738`) -/

/-- Formal refutation of Proposition 2.20 (`prop:contraction_sufficient`,
`paper_00-5.tex:1738-1804`): the claimed structural contraction bound
$\mu(\nabla f_j(x)) \le -m\lambda + \frac{L_M}{2}\|\nabla \mathcal{R}(x)\|$ fails even on
$\mathcal{N} = \mathbb{R}^2$ with constant mobility ($L_M = 0$) at $x = 0$ where
$\|\nabla \mathcal{R}(0)\| = 0$. -/
theorem not_gradient_type_structural_contraction :
    ¬ (∀ (n : ℕ) (N : Set (ArchSpace n)) (R : ArchSpace n → ℝ)
        (M : ArchSpace n → Matrix (Fin n) (Fin n) ℝ) (m L_M lam : ℝ),
      IsOpen N →
      ContDiffOn ℝ 2 R N →
      ContDiffOn ℝ 1 (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M y)) N →
      0 < m → 0 ≤ L_M → 0 < lam →
      (∀ x ∈ N, (M x).IsSymm) →
      (∀ x ∈ N, ∀ v : ArchSpace n,
        m * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (M x) v⟫_ℝ) →
      (∀ x ∈ N, ‖fderiv ℝ (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M y)) x‖ ≤ L_M) →
      (∀ x ∈ N, ∀ v : ArchSpace n, lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ R) x v v) →
      ∀ x ∈ N, ∀ J : Matrix (Fin n) (Fin n) ℝ,
        fderiv ℝ (fun y ↦ -Matrix.toEuclideanCLM (𝕜 := ℝ) (M y)
          ((InnerProductSpace.toDual ℝ (ArchSpace n)).symm (fderiv ℝ R y))) x =
          Matrix.toEuclideanCLM (𝕜 := ℝ) J →
        euclideanMatrixMeasure J ≤ -m * lam + (L_M / 2) * ‖fderiv ℝ R x‖) := by
  intro hclaim
  have hsmooth : ContDiffOn ℝ 2 coupledQuadResistance Set.univ :=
    contDiff_coupledQuadResistance.contDiffOn
  have hM_symm : ∀ x ∈ (Set.univ : Set (ArchSpace 2)), anisoMobilityMat.IsSymm := fun _ _ ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [anisoMobilityMat]
  have hM_coerc : ∀ x ∈ (Set.univ : Set (ArchSpace 2)), ∀ v : ArchSpace 2,
      1 * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) anisoMobilityMat v⟫_ℝ := fun _ _ v ↦ by
    obtain ⟨hm0, hm1⟩ := toEuclideanCLM_anisoMobility_apply v
    rw [norm_sq_archSpace2, inner_archSpace2, hm0, hm1]
    nlinarith [sq_nonneg (v 1)]
  have hDM_zero : ∀ x ∈ (Set.univ : Set (ArchSpace 2)),
      ‖fderiv ℝ (fun _ : ArchSpace 2 ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) anisoMobilityMat) x‖ ≤ 0 :=
    fun x _ ↦ by simp
  have hH_all : ∀ x ∈ (Set.univ : Set (ArchSpace 2)), ∀ v : ArchSpace 2,
      1 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ coupledQuadResistance) x v v := fun x _ v ↦ by
    rw [fderiv_coupledQuadResistance_eq, ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    obtain ⟨hh0, hh1⟩ := toEuclideanCLM_coupledHessian_apply v
    rw [inner_archSpace2, hh0, hh1, norm_sq_archSpace2]
    nlinarith [sq_nonneg (v 0 + v 1)]
  have hJ0 : fderiv ℝ (fun y : ArchSpace 2 ↦ -Matrix.toEuclideanCLM (𝕜 := ℝ) anisoMobilityMat
      ((InnerProductSpace.toDual ℝ (ArchSpace 2)).symm
        (fderiv ℝ coupledQuadResistance y))) 0 =
      Matrix.toEuclideanCLM (𝕜 := ℝ) coupledJacobianMat := by
    have hfun : (fun y : ArchSpace 2 ↦ -Matrix.toEuclideanCLM (𝕜 := ℝ) anisoMobilityMat
        ((InnerProductSpace.toDual ℝ (ArchSpace 2)).symm
          (fderiv ℝ coupledQuadResistance y))) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) coupledJacobianMat : ArchSpace 2 → ArchSpace 2) := by
      ext y i
      rw [toDual_symm_fderiv_coupledQuadResistance y]
      simp [coupledJacobianMat, map_neg, map_mul]
    rw [hfun, ContinuousLinearMap.fderiv]
  have hle := hclaim 2 Set.univ coupledQuadResistance (fun _ ↦ anisoMobilityMat) 1 0 1
    isOpen_univ hsmooth contDiffOn_const zero_lt_one le_rfl zero_lt_one hM_symm hM_coerc
    hDM_zero hH_all 0 trivial coupledJacobianMat hJ0
  obtain ⟨hge, _, _⟩ := coupledJacobianMat_euclideanMatrixMeasure_ge
  simp only [zero_div, zero_mul, add_zero] at hle
  linarith

private lemma toEuclideanCLM_fin_one (c : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (!![c] : Matrix (Fin 1) (Fin 1) ℝ) =
      c • (1 : ArchSpace 1 →L[ℝ] ArchSpace 1) := by
  ext v i
  fin_cases i
  simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]

/-- One-dimensional commuting counterexample to Proposition 2.20 (`paper_00-5.tex:1771-1777`):
on $\mathcal{N} = (0, 2) \subset \mathbb{R}^1$ with $\mathcal{R}(x) = \frac{1}{2} x_0^2$
($\lambda = 1$) and $M_1(x) = (3 - x_0)$ ($m = 1$, $L_M = 1$), at $x = (7/4) \in \mathcal{N}$ the
regime field $f_1(x) = -(3 - x_0) x_0 = x_0^2 - 3 x_0$ has Jacobian $J(7/4) = (1/2)$, so
$\mu(J(7/4)) = \frac{1}{2} > -\frac{1}{8} = -m\lambda + \frac{L_M}{2}\|\nabla\mathcal{R}(7/4)\|$. -/
theorem scalar_variable_mobility_counterexample :
    let N : Set (ArchSpace 1) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 2}
    let R : ArchSpace 1 → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let M : ArchSpace 1 → Matrix (Fin 1) (Fin 1) ℝ := fun x ↦ !![3 - x 0]
    let J1 : Matrix (Fin 1) (Fin 1) ℝ := !![(1 / 2 : ℝ)]
    let xPt : ArchSpace 1 := WithLp.toLp 2 ![(7 / 4 : ℝ)]
    IsOpen N ∧
    ContDiffOn ℝ 2 R N ∧
    ContDiffOn ℝ 1 (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M y)) N ∧
    (∀ x ∈ N, (M x).IsSymm) ∧
    (∀ x ∈ N, ∀ v : ArchSpace 1,
      1 * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (M x) v⟫_ℝ) ∧
    (∀ x ∈ N, ‖fderiv ℝ (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M y)) x‖ ≤ 1) ∧
    (∀ x ∈ N, ∀ v : ArchSpace 1, 1 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ R) x v v) ∧
    xPt ∈ N ∧
    fderiv ℝ (fun y ↦ -Matrix.toEuclideanCLM (𝕜 := ℝ) (M y)
      ((InnerProductSpace.toDual ℝ (ArchSpace 1)).symm (fderiv ℝ R y))) xPt =
      Matrix.toEuclideanCLM (𝕜 := ℝ) J1 ∧
    euclideanMatrixMeasure J1 = (1 / 2 : ℝ) ∧
    -(1 : ℝ) * 1 + ((1 : ℝ) / 2) * ‖fderiv ℝ R xPt‖ < euclideanMatrixMeasure J1 := by
  intro N R M J1 xPt
  let p0 : ArchSpace 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hN_open : IsOpen N := by
    have heq : N = p0 ⁻¹' Set.Ioo (0 : ℝ) 2 := rfl
    rw [heq]
    exact isOpen_Ioo.preimage p0.continuous
  have hR_cd : ContDiffOn ℝ 2 R N :=
    (contDiff_const.mul (p0.contDiff.pow 2)).contDiffOn
  have hM_clm : (fun y : ArchSpace 1 ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M y)) =
      fun y ↦ (3 - p0 y) • (1 : ArchSpace 1 →L[ℝ] ArchSpace 1) := by
    funext y
    exact toEuclideanCLM_fin_one (3 - y 0)
  have hM_cd : ContDiffOn ℝ 1 (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M y)) N := by
    rw [hM_clm]
    exact ((contDiff_const.sub p0.contDiff).smul contDiff_const).contDiffOn
  have hM_symm : ∀ x ∈ N, (M x).IsSymm := fun _ _ ↦ by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  have hM_coerc : ∀ x ∈ N, ∀ v : ArchSpace 1,
      1 * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (M x) v⟫_ℝ := fun x hx v ↦ by
    rw [toEuclideanCLM_fin_one (3 - x 0), smul_apply, one_apply_eq_self, inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hx_lt : x 0 < 2 := hx.2
    nlinarith [sq_nonneg ‖v‖]
  have hDM_le : ∀ x ∈ N,
      ‖fderiv ℝ (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M y)) x‖ ≤ 1 := fun x _ ↦ by
    rw [hM_clm]
    have hsub : HasFDerivAt (fun y : ArchSpace 1 ↦ (3 : ℝ) - p0 y) (-p0) x := by
      have h1 := ((hasFDerivAt_const (3 : ℝ) x).sub p0.hasFDerivAt).congr_fderiv (zero_sub p0)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hfd : fderiv ℝ (fun y : ArchSpace 1 ↦
        (3 - p0 y) • (1 : ArchSpace 1 →L[ℝ] ArchSpace 1)) x =
        (-p0).smulRight (1 : ArchSpace 1 →L[ℝ] ArchSpace 1) :=
      (hsub.smul_const (1 : ArchSpace 1 →L[ℝ] ArchSpace 1)).fderiv
    rw [hfd]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, neg_apply, norm_smul, norm_neg,
      Real.norm_eq_abs]
    have hp0_abs : |p0 v| = ‖v‖ := by
      rw [EuclideanSpace.norm_eq]
      simp [p0, Real.sqrt_sq_eq_abs]
    rw [hp0_abs, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg v) ContinuousLinearMap.norm_id_le
  have hR_hasFDeriv : ∀ y : ArchSpace 1, HasFDerivAt R (innerSL ℝ y) y := fun y ↦ by
    have h1 := (p0.hasFDerivAt (x := y) |>.pow 2).const_mul (1 / 2 : ℝ)
    refine h1.congr_fderiv ?_
    ext v
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one]
    simp [p0, PiLp.proj_apply]
    ring
  have hR_fderiv : fderiv ℝ R = (innerSL ℝ : ArchSpace 1 →L[ℝ] (ArchSpace 1 →L[ℝ] ℝ)) := by
    ext y v
    rw [(hR_hasFDeriv y).fderiv]
  have hH_coerc : ∀ x ∈ N, ∀ v : ArchSpace 1,
      1 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ R) x v v := fun x _ v ↦ by
    rw [hR_fderiv, ContinuousLinearMap.fderiv, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      one_mul]
  have hgrad_R : ∀ y : ArchSpace 1,
      (InnerProductSpace.toDual ℝ (ArchSpace 1)).symm (fderiv ℝ R y) = y := fun y ↦ by
    apply (InnerProductSpace.toDual ℝ (ArchSpace 1)).injective
    ext v
    rw [LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply, hR_fderiv]
    rfl
  have hx0_eq : xPt 0 = 7 / 4 := rfl
  have hx_mem : xPt ∈ N := ⟨by rw [hx0_eq]; norm_num, by rw [hx0_eq]; norm_num⟩
  have hfield_eq : (fun y : ArchSpace 1 ↦ -Matrix.toEuclideanCLM (𝕜 := ℝ) (M y)
      ((InnerProductSpace.toDual ℝ (ArchSpace 1)).symm (fderiv ℝ R y))) =
      fun y ↦ (p0 y - 3) • y := by
    funext y
    rw [hgrad_R y, toEuclideanCLM_fin_one (3 - y 0), smul_apply, one_apply_eq_self, ← neg_smul]
    congr 1
    change -(3 - y 0) = y 0 - 3
    ring
  have hJ_eq : fderiv ℝ (fun y ↦ -Matrix.toEuclideanCLM (𝕜 := ℝ) (M y)
      ((InnerProductSpace.toDual ℝ (ArchSpace 1)).symm (fderiv ℝ R y))) xPt =
      Matrix.toEuclideanCLM (𝕜 := ℝ) J1 := by
    rw [hfield_eq, toEuclideanCLM_fin_one (1 / 2 : ℝ)]
    have hsc : HasFDerivAt (fun y : ArchSpace 1 ↦ p0 y - (3 : ℝ)) p0 xPt :=
      p0.hasFDerivAt.sub_const (3 : ℝ)
    have hcomb : HasFDerivAt (fun y : ArchSpace 1 ↦ (p0 y - 3) • y)
        ((p0 xPt - 3) • ContinuousLinearMap.id ℝ (ArchSpace 1) + p0.smulRight xPt) xPt :=
      (hsc.smul (hasFDerivAt_id xPt)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hcomb.fderiv]
    ext v i
    fin_cases i
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.id_apply, one_apply_eq_self, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    change (xPt 0 - 3) * v 0 + v 0 * xPt 0 = (1 / 2 : ℝ) * v 0
    rw [hx0_eq]
    ring
  have hmu : euclideanMatrixMeasure J1 = (1 / 2 : ℝ) :=
    euclideanMatrixMeasure_fin_one (1 / 2)
  have hx_norm : ‖fderiv ℝ R xPt‖ = 7 / 4 := by
    rw [hR_fderiv]
    have hdual : innerSL ℝ xPt = InnerProductSpace.toDual ℝ (ArchSpace 1) xPt := rfl
    rw [hdual, (InnerProductSpace.toDual ℝ (ArchSpace 1)).norm_map xPt,
      EuclideanSpace.norm_eq, Fin.sum_univ_one, hx0_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    norm_num
  refine ⟨hN_open, hR_cd, hM_cd, hM_symm, hM_coerc, hDM_le, hH_coerc, hx_mem, hJ_eq, hmu, ?_⟩
  rw [hmu, hx_norm]
  norm_num

end Papers.arxiv_2603_06705

end
