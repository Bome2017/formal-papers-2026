module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, Tatiana Tatarenko,
   "Learning Parametric Monotone Games", arXiv:2609.02494 (v1),
   https://arxiv.org/abs/2609.02494. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.KillingField
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.GameTheory.NormalMap
public import Papers.arxiv_2609_02494.Defs

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Convex.Hessian

/-!
# Parametric Monotone Games: Pseudogradients, Monotonicity, and Equilibria

Formalization of Section 2 of Alberto Bemporad and Tatiana Tatarenko, *Learning Parametric
Monotone Games* (`arXiv:2609.02494v1`):

1. **Flattened Jacobians, Hessians, and game pseudogradient**: `agentJacobian`, `agentHessian`,
   `pseudoGradient`, and `pseudoGradientJacobian`, together with symmetry of diagonal Jacobian
   blocks for $C^2$ agent costs (`agentBlock_pseudoGradientJacobian_diag_transpose`).
2. **Parametric $\mu$-monotonicity and differential/matrix criteria** (Definition 2.1,
   ): `IsParametricMonotoneGame`, differential criterion
   `isParametricMonotoneGame_iff_forall_inner_fderiv`, symmetric-Jacobian PSD criterion
   `isParametricMonotoneGame_iff_posSemidef_jacobianMatrix` (`\eqref{eq:monotone-jacobian}`),
   and automatic unilateral $\mu$-strong convexity, convexity, and $C^1$ regularity of slices.
3. **Unconstrained Nash equilibria and variational GNEs**: `IsUnconstrainedNE`, zero-pseudogradient
   equivalence `isUnconstrainedNE_iff_pseudoGradient_eq_zero`, `IsVariationalGNE`, and unique
   existence of variational GNEs and unconstrained NEs under strong monotonicity (`0 < μ`, without
   assuming Lipschitz continuity of the pseudogradient).

## Main declarations

* **Jacobians & pseudogradient**: `agentJacobian`, `agentHessian`,
  `agentHessian_transpose_eq_self`, `inner_agentHessian_nonneg_of_convexOn`, `pseudoGradient`,
  `pseudoGradientJacobian`, `agentBlock_pseudoGradientJacobian_eq_agentHessian`,
  `agentBlock_pseudoGradientJacobian_diag_transpose`.
* **Parametric monotonicity**: `IsParametricMonotoneGame`,
  `isParametricMonotoneGame_iff_forall_inner_fderiv`,
  `isParametricMonotoneGame_iff_posSemidef_jacobianMatrix`,
  `strongConvexOn_agent_of_isParametricMonotoneGame`,
  `convexOn_agent_of_isParametricMonotoneGame`,
  `contDiff_one_agent_of_isParametricMonotoneGame`.
* **Equilibria & unique existence**: `IsUnconstrainedNE`,
  `isUnconstrainedNE_iff_pseudoGradient_eq_zero`, `IsVariationalGNE`,
  `existsUnique_isVariationalGNE_of_stronglyMonotone`,
  `existsUnique_isVariationalGNE_of_isParametricMonotoneGame`,
  `existsUnique_isUnconstrainedNE_of_stronglyMonotone`.

## Source correspondence

Anchored to `main.tex` (Section 2, lines 108–151):
, `\eqref{eq:NEP}`, ,
`\eqref{eq:monotonicity}`, and `\eqref{eq:monotone-jacobian}`.

## Formalization Notes

None in Section 2; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_02494

open ContinuousLinearMap Filter InnerProductSpace Matrix Set Topology
open PaperLib.Optimization.FirstOrder
open scoped ComplexOrder Gradient Matrix

/-! ### 1. Flattened Jacobians, Hessians, and Game Pseudogradient -/

section PseudoGradientAndMonotonicity

private lemma isVariationalInequalitySol_univ_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : E → E} {x : E} :
    GameTheory.IsVariationalInequalitySol Set.univ G x ↔ G x = 0 := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  refine ⟨fun ⟨_, hvi⟩ ↦ ?_, fun hzero ↦ ⟨Set.mem_univ x, fun y _ ↦ by simp [hzero]⟩⟩
  have hneg := hvi (x - G x) (Set.mem_univ _)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hneg
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hneg (sq_nonneg _)))

variable {N m : ℕ} {n : Fin N → ℕ}

/-- Flattened `totalDim n × totalDim n` Jacobian matrix of `F : AgentSpace n → AgentSpace n`. -/
def agentJacobian (F : AgentSpace n → AgentSpace n) (x : AgentSpace n) :
    Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin (totalDim n)) (𝕜 := ℝ)).symm
    ((agentFinEquiv n).toContinuousLinearMap.comp
      ((fderiv ℝ F x).comp (agentFinEquiv n).symm.toContinuousLinearMap))

theorem agentJacobian_def (F : AgentSpace n → AgentSpace n) (x : AgentSpace n) :
    agentJacobian F x =
      (Matrix.toEuclideanCLM (n := Fin (totalDim n)) (𝕜 := ℝ)).symm
        ((agentFinEquiv n).toContinuousLinearMap.comp
          ((fderiv ℝ F x).comp (agentFinEquiv n).symm.toContinuousLinearMap)) := by rfl

/-- Action of `(agentJacobian F x).toEuclideanLin` via `agentFinEquiv`. -/
theorem agentJacobian_toEuclideanLin (F : AgentSpace n → AgentSpace n) (x : AgentSpace n)
    (w : EuclideanSpace ℝ (Fin (totalDim n))) :
    (agentJacobian F x).toEuclideanLin w =
      agentFinEquiv n (fderiv ℝ F x ((agentFinEquiv n).symm w)) := by
  change Matrix.toEuclideanCLM (n := Fin (totalDim n)) (𝕜 := ℝ) (agentJacobian F x) w = _
  rw [agentJacobian_def, StarAlgEquiv.apply_symm_apply]; rfl

/-- `agentMatCLM (agentJacobian F x)` recovers `fderiv ℝ F x`. -/
@[simp]
theorem agentMatCLM_agentJacobian (F : AgentSpace n → AgentSpace n) (x : AgentSpace n) :
    agentMatCLM (agentJacobian F x) = fderiv ℝ F x := by
  ext v i r
  have h := congrArg (fun w ↦ (agentFinEquiv n).symm w i r)
    (agentJacobian_toEuclideanLin F x (agentFinEquiv n v))
  simpa [agentMatCLM_def] using h

/-- Jacobian of an affine map `y ↦ agentMatCLM A y + r` equals `A`. -/
@[simp]
theorem agentJacobian_agentMatCLM_add_const (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (r x : AgentSpace n) :
    agentJacobian (fun y ↦ agentMatCLM A y + r) x = A := by
  rw [agentJacobian_def, ((agentMatCLM A).hasFDerivAt.add_const r).fderiv]
  have hcomp : (agentFinEquiv n).toContinuousLinearMap.comp
      ((agentMatCLM A).comp (agentFinEquiv n).symm.toContinuousLinearMap) =
      Matrix.toEuclideanCLM (n := Fin (totalDim n)) (𝕜 := ℝ) A := by
    ext v k; simp [agentMatCLM_def]
  rw [hcomp, StarAlgEquiv.symm_apply_apply]

/-- Quadratic form of `agentJacobian F x` equals the Fréchet derivative pairing on
`AgentSpace n`. -/
theorem inner_agentJacobian_toEuclideanLin (F : AgentSpace n → AgentSpace n)
    (x v : AgentSpace n) :
    ⟪(agentJacobian F x).toEuclideanLin (agentFinEquiv n v), agentFinEquiv n v⟫_ℝ =
      ⟪fderiv ℝ F x v, v⟫_ℝ := by
  rw [agentJacobian_toEuclideanLin, LinearIsometryEquiv.symm_apply_apply, inner_agentFinEquiv]

/-- Flattened Hessian matrix $\nabla_x^2 \Phi(x)$ of `Φ : AgentSpace n → ℝ`. -/
def agentHessian (Φ : AgentSpace n → ℝ) (x : AgentSpace n) :
    Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ := agentJacobian (gradient Φ) x

theorem agentHessian_def (Φ : AgentSpace n → ℝ) (x : AgentSpace n) :
    agentHessian Φ x = agentJacobian (gradient Φ) x := by rfl

/-- The flattened Hessian of a `C²` scalar function is symmetric (`(agentHessian Φ x)ᵀ = _`). -/
theorem agentHessian_transpose_eq_self {Φ : AgentSpace n → ℝ} (hΦ_c2 : ContDiff ℝ 2 Φ)
    (x : AgentSpace n) : (agentHessian Φ x)ᵀ = agentHessian Φ x := by
  have hgrad_c1 : ContDiff ℝ 1 (gradient Φ) :=
    (InnerProductSpace.toDual ℝ (AgentSpace n)).symm.toContinuousLinearMap.contDiff.comp
      (hΦ_c2.fderiv_right (m := 1) le_rfl)
  have hsymm := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Filter.Eventually.of_forall fun y ↦ hΦ_c2.differentiable (by norm_num) y)
    (hgrad_c1.differentiable one_ne_zero x).hasFDerivAt
  have hlin : (agentHessian Φ x)ᵀ.toEuclideanLin = (agentHessian Φ x).toEuclideanLin := by
    ext1 w
    apply ext_inner_right ℝ
    intro u
    rw [← Matrix.inner_toEuclideanLin_eq_inner_transpose, real_inner_comm, agentHessian_def,
      agentJacobian_toEuclideanLin, agentJacobian_toEuclideanLin]
    have h1 := hsymm ((agentFinEquiv n).symm w) ((agentFinEquiv n).symm u)
    rw [← inner_agentFinEquiv, ← inner_agentFinEquiv, (agentFinEquiv n).apply_symm_apply,
      (agentFinEquiv n).apply_symm_apply] at h1
    exact (real_inner_comm w _).trans h1.symm
  exact Matrix.toEuclideanLin.injective hlin

/-- The flattened Hessian of a globally convex `C²` scalar function has nonnegative quadratic
form. -/
theorem inner_agentHessian_nonneg_of_convexOn {Φ : AgentSpace n → ℝ} (hΦ_c2 : ContDiff ℝ 2 Φ)
    (hΦ_conv : ConvexOn ℝ Set.univ Φ) (x : AgentSpace n)
    (w : EuclideanSpace ℝ (Fin (totalDim n))) :
    0 ≤ ⟪(agentHessian Φ x).toEuclideanLin w, w⟫_ℝ := by
  have hgrad_c1 : ContDiff ℝ 1 (gradient Φ) :=
    (InnerProductSpace.toDual ℝ (AgentSpace n)).symm.toContinuousLinearMap.contDiff.comp
      (hΦ_c2.fderiv_right (m := 1) le_rfl)
  have hpos : (fderiv ℝ (gradient Φ) x : AgentSpace n →ₗ[ℝ] AgentSpace n).IsPositive :=
    hΦ_conv.isPositive_of_hasFDerivAt_gradient Filter.univ_mem
      (Filter.Eventually.of_forall fun y ↦ hΦ_c2.differentiable (by norm_num) y)
      (hgrad_c1.differentiable one_ne_zero x).hasFDerivAt
  have hv : 0 ≤ ⟪fderiv ℝ (gradient Φ) x ((agentFinEquiv n).symm w),
      (agentFinEquiv n).symm w⟫_ℝ := hpos.inner_nonneg_left ((agentFinEquiv n).symm w)
  rw [← inner_agentFinEquiv, (agentFinEquiv n).apply_symm_apply] at hv
  rwa [agentHessian_def, agentJacobian_toEuclideanLin]

/-- Game pseudogradient $F(x, p) = \mathrm{col}(\nabla_{x_1} J_1(x, p), \dots,
\nabla_{x_N} J_N(x, p))$ built on `GameTheory.costPseudoGradient`. -/
def pseudoGradient (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m)) : AgentSpace n :=
  GameTheory.costPseudoGradient (fun i y ↦ J i (WithLp.toLp 2 y) p) x

theorem pseudoGradient_def (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m)) :
    pseudoGradient J x p = GameTheory.costPseudoGradient (fun i y ↦ J i (WithLp.toLp 2 y) p) x :=
  by rfl

@[simp, grind =]
theorem pseudoGradient_apply (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m)) (i : Fin N) :
    pseudoGradient J x p i = gradient (fun y ↦ J i (agentUpdate x i y) p) (x i) := by
  rw [pseudoGradient_def, GameTheory.costPseudoGradient_apply]; simp only [agentUpdate_def]

/-- Expansion of `⟪pseudoGradient J x p, z⟫_ℝ` as the sum of unilateral gradient pairings. -/
theorem inner_pseudoGradient_eq_sum (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x z : AgentSpace n) (p : EuclideanSpace ℝ (Fin m)) :
    ⟪pseudoGradient J x p, z⟫_ℝ =
      ∑ i : Fin N, ⟪gradient (fun y ↦ J i (agentUpdate x i y) p) (x i), z i⟫_ℝ := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pseudoGradient_apply]

/-- When `z ↦ J i z p` is differentiable at `x`, block `i` of `pseudoGradient` equals block `i`
of `∇ (fun z ↦ J i z p) x`. -/
theorem pseudoGradient_apply_eq_gradient_proj
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : AgentSpace n} {p : EuclideanSpace ℝ (Fin m)} {i : Fin N}
    (hdiff : DifferentiableAt ℝ (fun z ↦ J i z p) x) :
    pseudoGradient J x p i = (gradient (fun z ↦ J i z p) x) i := by
  rw [pseudoGradient_apply]
  have hcomp : HasFDerivAt (fun y ↦ J i (agentUpdate x i y) p)
      ((fderiv ℝ (fun z ↦ J i z p) x).comp (agentSingleCLM (n := n) i)) (x i) := by
    have hfx : HasFDerivAt (fun z ↦ J i z p) (fderiv ℝ (fun z ↦ J i z p) x)
        (agentUpdate x i (x i)) := by simpa only [agentUpdate_self] using hdiff.hasFDerivAt
    exact hfx.comp (x i) (hasFDerivAt_agentUpdate x i (x i))
  have hgrad : HasGradientAt (fun y ↦ J i (agentUpdate x i y) p)
      ((gradient (fun z ↦ J i z p) x) i) (x i) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hclm : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n i)))
        ((gradient (fun z ↦ J i z p) x) i) =
        (fderiv ℝ (fun z ↦ J i z p) x).comp (agentSingleCLM (n := n) i) := by
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply]
      rw [real_inner_comm _ ((gradient (fun z ↦ J i z p) x) i), ← inner_agentSingleCLM_left,
        real_inner_comm]
      exact (congrArg (fun L : AgentSpace n →L[ℝ] ℝ ↦ L (agentSingleCLM (n := n) i v))
        (toDual_gradient (f := fun z ↦ J i z p) (x := x))).trans rfl
    exact hclm ▸ hcomp
  exact hgrad.gradient

/-- If every cost `J i (·, p)` is `C²`, then `x ↦ pseudoGradient J x p` is `C¹`. -/
theorem contDiff_pseudoGradient_of_contDiff_two
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ} {p : EuclideanSpace ℝ (Fin m)}
    (hJ : ∀ i : Fin N, ContDiff ℝ 2 (fun x ↦ J i x p)) :
    ContDiff ℝ 1 (fun x ↦ pseudoGradient J x p) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  have hfun : (fun x ↦ pseudoGradient J x p i) = fun x ↦ (gradient (fun z ↦ J i z p) x) i :=
    funext fun x ↦ pseudoGradient_apply_eq_gradient_proj ((hJ i).differentiable (by norm_num) x)
  rw [hfun]
  exact (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := i)).comp
    ((InnerProductSpace.toDual ℝ (AgentSpace n)).symm.toContinuousLinearMap.contDiff.comp
      ((hJ i).fderiv_right (m := 1) le_rfl))

/-- Flattened Jacobian matrix $\nabla_x F(x, p)$ of the pseudogradient at `(x, p)`. -/
def pseudoGradientJacobian (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ :=
  agentJacobian (fun y ↦ pseudoGradient J y p) x

theorem pseudoGradientJacobian_def (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m)) :
    pseudoGradientJacobian J x p = agentJacobian (fun y ↦ pseudoGradient J y p) x := by rfl

/-- Row block `(i, j)` of `pseudoGradientJacobian J x p` equals block `(i, j)` of
`agentHessian (fun z ↦ J i z p) x` when `J` is `C²`. -/
theorem agentBlock_pseudoGradientJacobian_eq_agentHessian
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {p : EuclideanSpace ℝ (Fin m)} (hJ : ∀ k : Fin N, ContDiff ℝ 2 (fun z ↦ J k z p))
    (x : AgentSpace n) (i j : Fin N) :
    agentBlock (pseudoGradientJacobian J x p) i j =
      agentBlock (agentHessian (fun z ↦ J i z p) x) i j := by
  have hpg_c1 := contDiff_pseudoGradient_of_contDiff_two hJ
  have hgrad_c1 : ContDiff ℝ 1 (gradient (fun z ↦ J i z p)) :=
    (InnerProductSpace.toDual ℝ (AgentSpace n)).symm.toContinuousLinearMap.contDiff.comp
      ((hJ i).fderiv_right (m := 1) le_rfl)
  let proj_i : AgentSpace n →L[ℝ] EuclideanSpace ℝ (Fin (n i)) :=
    PiLp.proj (𝕜 := ℝ) 2 (fun k ↦ EuclideanSpace ℝ (Fin (n k))) i
  have hfun : proj_i ∘ (fun y ↦ pseudoGradient J y p) =
      proj_i ∘ gradient (fun z ↦ J i z p) :=
    funext fun y ↦ pseudoGradient_apply_eq_gradient_proj ((hJ i).differentiable (by norm_num) y)
  have hfd : proj_i.comp (fderiv ℝ (fun y ↦ pseudoGradient J y p) x) =
      proj_i.comp (fderiv ℝ (gradient (fun z ↦ J i z p)) x) := by
    have h1 := (proj_i.hasFDerivAt.comp x
      ((hpg_c1.differentiable one_ne_zero x).hasFDerivAt)).fderiv
    have h2 := (proj_i.hasFDerivAt.comp x
      ((hgrad_c1.differentiable one_ne_zero x).hasFDerivAt)).fderiv
    rw [← h1, ← h2, hfun]
  have hlin : (agentBlock (pseudoGradientJacobian J x p) i j).toEuclideanLin =
      (agentBlock (agentHessian (fun z ↦ J i z p) x) i j).toEuclideanLin := by
    ext1 v
    have hact : ∀ B : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ,
        (agentBlock B i j).toEuclideanLin v = proj_i (agentMatCLM B (agentSingleCLM j v)) := by
      intro B
      symm
      rw [show proj_i (agentMatCLM B (agentSingleCLM j v)) =
          agentMatCLM B (agentSingleCLM j v) i from rfl,
        agentMatCLM_apply_block, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hact, hact, pseudoGradientJacobian_def, agentHessian_def, agentMatCLM_agentJacobian,
      agentMatCLM_agentJacobian]
    exact DFunLike.congr_fun hfd (agentSingleCLM j v)
  exact Matrix.toEuclideanLin.injective hlin

/-- Diagonal block `(i, i)` of `pseudoGradientJacobian J x p` is symmetric when `J` is `C²`. -/
theorem agentBlock_pseudoGradientJacobian_diag_transpose
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {p : EuclideanSpace ℝ (Fin m)} (hJ : ∀ k : Fin N, ContDiff ℝ 2 (fun z ↦ J k z p))
    (x : AgentSpace n) (i : Fin N) :
    (agentBlock (pseudoGradientJacobian J x p) i i)ᵀ =
      agentBlock (pseudoGradientJacobian J x p) i i := by
  rw [agentBlock_pseudoGradientJacobian_eq_agentHessian hJ x i i, ← agentBlock_transpose,
    agentHessian_transpose_eq_self (hJ i) x]

/-- Quadratic form of `pseudoGradientJacobian J x p`. -/
theorem inner_pseudoGradientJacobian_toEuclideanLin
    (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x v : AgentSpace n) (p : EuclideanSpace ℝ (Fin m)) :
    ⟪(pseudoGradientJacobian J x p).toEuclideanLin (agentFinEquiv n v), agentFinEquiv n v⟫_ℝ =
      ⟪fderiv ℝ (fun y ↦ pseudoGradient J y p) x v, v⟫_ℝ :=
  inner_agentJacobian_toEuclideanLin (fun y ↦ pseudoGradient J y p) x v

/-! ### 2. Parametric $\mu$-Monotonicity and Unilateral Convexity -/

/-- A parametric game `J` is `μ`-monotone (strongly monotone if `0 < μ`) if `pseudoGradient J · p`
is `μ`-strongly monotone on `AgentSpace n` for every `p`. -/
def IsParametricMonotoneGame (μ : ℝ)
    (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ∀ p : EuclideanSpace ℝ (Fin m),
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ (fun x ↦ pseudoGradient J x p)

theorem isParametricMonotoneGame_def (μ : ℝ)
    (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ) :
    IsParametricMonotoneGame μ J = ∀ p : EuclideanSpace ℝ (Fin m),
      GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ (fun x ↦ pseudoGradient J x p) := by rfl

@[simp, grind =]
theorem isParametricMonotoneGame_iff {μ : ℝ}
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ} :
    IsParametricMonotoneGame μ J ↔
      ∀ (p : EuclideanSpace ℝ (Fin m)) (x y : AgentSpace n),
        μ * ‖x - y‖ ^ 2 ≤ ⟪pseudoGradient J x p - pseudoGradient J y p, x - y⟫_ℝ := by
  simp only [isParametricMonotoneGame_def, GameTheory.isStronglyMonotoneOperatorOn_iff,
    Set.mem_univ, forall_const]

/-- Monotonicity in `μ`: any `μ₁`-monotone game is `μ₂`-monotone for `μ₂ ≤ μ₁`. -/
theorem IsParametricMonotoneGame.mono {μ₁ μ₂ : ℝ}
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    (h : IsParametricMonotoneGame μ₁ J) (hμ : μ₂ ≤ μ₁) : IsParametricMonotoneGame μ₂ J := by
  rw [isParametricMonotoneGame_iff] at h ⊢
  exact fun p x y ↦ (mul_le_mul_of_nonneg_right hμ (sq_nonneg ‖x - y‖)).trans (h p x y)

/-- Differential characterization of `IsParametricMonotoneGame` when `F(·, p)` is `C¹`. -/
theorem isParametricMonotoneGame_iff_forall_inner_fderiv {μ : ℝ}
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hF : ∀ p : EuclideanSpace ℝ (Fin m), ContDiff ℝ 1 (fun x ↦ pseudoGradient J x p)) :
    IsParametricMonotoneGame μ J ↔
      ∀ (p : EuclideanSpace ℝ (Fin m)) (x v : AgentSpace n),
        μ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (fun y ↦ pseudoGradient J y p) x v, v⟫_ℝ := by
  rw [isParametricMonotoneGame_iff]
  exact forall_congr' fun p ↦ InnerProductSpace.forall_mul_norm_sq_le_inner_iff_forall_inner_fderiv
    (fun x ↦ ((hF p).differentiable one_ne_zero x).hasFDerivAt)
    ((hF p).continuous_fderiv one_ne_zero) μ

/-- Matrix Jacobian PSD characterization of `IsParametricMonotoneGame` when `F(·, p)` is `C¹`
(`\eqref{eq:monotone-jacobian}`). -/
theorem isParametricMonotoneGame_iff_posSemidef_jacobianMatrix {μ : ℝ}
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hF : ∀ p : EuclideanSpace ℝ (Fin m), ContDiff ℝ 1 (fun x ↦ pseudoGradient J x p)) :
    IsParametricMonotoneGame μ J ↔
      ∀ (p : EuclideanSpace ℝ (Fin m)) (x : AgentSpace n),
        ((1 / 2 : ℝ) • (pseudoGradientJacobian J x p + (pseudoGradientJacobian J x p)ᵀ) -
          μ • (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)).PosSemidef := by
  rw [isParametricMonotoneGame_iff_forall_inner_fderiv hF]
  refine forall₂_congr fun p x ↦ ?_
  rw [← Matrix.forall_mul_norm_sq_le_inner_toEuclideanLin_iff_posSemidef]
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · have hv := h ((agentFinEquiv n).symm w)
    rwa [← inner_pseudoGradientJacobian_toEuclideanLin,
      (agentFinEquiv n).apply_symm_apply, (agentFinEquiv n).symm.norm_map] at hv
  · have hw := h (agentFinEquiv n v)
    rwa [inner_pseudoGradientJacobian_toEuclideanLin, norm_agentFinEquiv] at hw

/-- In a `μ`-monotone game, each differentiable slice `y ↦ J i (agentUpdate x i y) p` is
`μ`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_agent_of_isParametricMonotoneGame {μ : ℝ}
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hmono : IsParametricMonotoneGame μ J) (i : Fin N) (x : AgentSpace n)
    (p : EuclideanSpace ℝ (Fin m))
    (hdiff : Differentiable ℝ (fun y ↦ J i (agentUpdate x i y) p)) :
    StrongConvexOn Set.univ μ (fun y ↦ J i (agentUpdate x i y) p) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun y _ ↦ (hdiff y).hasGradientAt)]
  intro y₁ _ y₂ _
  let z₁ : AgentSpace n := agentUpdate x i y₁
  let z₂ : AgentSpace n := agentUpdate x i y₂
  have hz_norm : ‖z₂ - z₁‖ ^ 2 = ‖y₂ - y₁‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
    · simp [z₁, z₂]
    · intro j _ hji; simp [z₁, z₂, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hz_inner : ⟪pseudoGradient J z₂ p - pseudoGradient J z₁ p, z₂ - z₁⟫_ℝ =
      ⟪gradient (fun y ↦ J i (agentUpdate x i y) p) y₂ -
        gradient (fun y ↦ J i (agentUpdate x i y) p) y₁, y₂ - y₁⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · have hpg1 : pseudoGradient J z₁ p i = gradient (fun y ↦ J i (agentUpdate x i y) p) y₁ := by
        simp only [pseudoGradient_apply, z₁, agentUpdate_apply_self, agentUpdate_agentUpdate_self]
      have hpg2 : pseudoGradient J z₂ p i = gradient (fun y ↦ J i (agentUpdate x i y) p) y₂ := by
        simp only [pseudoGradient_apply, z₂, agentUpdate_apply_self, agentUpdate_agentUpdate_self]
      simp only [PiLp.sub_apply, hpg1, hpg2, z₁, z₂, agentUpdate_apply_self]
    · intro j _ hji; simp [z₁, z₂, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hle := isParametricMonotoneGame_iff.mp hmono p z₂ z₁
  rwa [hz_norm, hz_inner] at hle

/-- In a `μ`-monotone game with `0 ≤ μ`, each differentiable slice `y ↦ J i (agentUpdate x i y) p`
is convex on `Set.univ`. -/
theorem convexOn_agent_of_isParametricMonotoneGame {μ : ℝ} (hμ : 0 ≤ μ)
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hmono : IsParametricMonotoneGame μ J) (i : Fin N) (x : AgentSpace n)
    (p : EuclideanSpace ℝ (Fin m))
    (hdiff : Differentiable ℝ (fun y ↦ J i (agentUpdate x i y) p)) :
    ConvexOn ℝ Set.univ (fun y ↦ J i (agentUpdate x i y) p) :=
  strongConvexOn_zero.mp
    ((strongConvexOn_agent_of_isParametricMonotoneGame hmono i x p hdiff).mono hμ)

/-- In a `μ`-monotone game with `0 ≤ μ`, each everywhere-differentiable unilateral cost slice
`y ↦ J i (agentUpdate x i y) p` is automatically `C¹` (`ContDiff ℝ 1`) on `ℝ^{n_i}`. -/
theorem contDiff_one_agent_of_isParametricMonotoneGame {μ : ℝ} (hμ : 0 ≤ μ)
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hmono : IsParametricMonotoneGame μ J) (i : Fin N) (x : AgentSpace n)
    (p : EuclideanSpace ℝ (Fin m))
    (hdiff : Differentiable ℝ (fun y ↦ J i (agentUpdate x i y) p)) :
    ContDiff ℝ 1 (fun y ↦ J i (agentUpdate x i y) p) := by
  have hconv : ConvexOn ℝ Set.univ (fun y ↦ J i (agentUpdate x i y) p) :=
    convexOn_agent_of_isParametricMonotoneGame hμ hmono i x p hdiff
  have hgrad_cont : Continuous (gradient (fun y ↦ J i (agentUpdate x i y) p)) :=
    continuous_of_convexOn_of_hasGradientAt hconv fun y ↦ (hdiff y).hasGradientAt
  rw [contDiff_one_iff_fderiv]
  refine ⟨hdiff, ?_⟩
  have hfd : fderiv ℝ (fun y ↦ J i (agentUpdate x i y) p) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n i)))).toContinuousLinearMap ∘
        gradient (fun y ↦ J i (agentUpdate x i y) p) :=
    funext fun y ↦ (toDual_gradient (f := fun w ↦ J i (agentUpdate x i w) p) (x := y)).symm
  rw [hfd]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n i)))).continuous.comp hgrad_cont

/-! ### 3. Unconstrained Nash Equilibria and Variational GNEs -/

/-- Unconstrained Nash equilibrium at parameter `p` (`\eqref{eq:NEP}`). -/
def IsUnconstrainedNE (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (xStar : AgentSpace n) : Prop :=
  GameTheory.IsCostNashEquilibriumOn (fun _ ↦ Set.univ) (fun i y ↦ J i (WithLp.toLp 2 y) p)
    xStar.ofLp

theorem isUnconstrainedNE_def (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (xStar : AgentSpace n) :
    IsUnconstrainedNE J p xStar =
      GameTheory.IsCostNashEquilibriumOn (fun _ ↦ Set.univ) (fun i y ↦ J i (WithLp.toLp 2 y) p)
        xStar.ofLp := by rfl

@[simp, grind =]
theorem isUnconstrainedNE_iff {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {xStar : AgentSpace n} :
    IsUnconstrainedNE J p xStar ↔
      ∀ (i : Fin N) (y : EuclideanSpace ℝ (Fin (n i))),
        J i xStar p ≤ J i (agentUpdate xStar i y) p := by
  simp only [isUnconstrainedNE_def, GameTheory.isCostNashEquilibriumOn_iff, Set.mem_univ,
    implies_true, forall_const, true_and, agentUpdate_def]

/-- For unilateral convex differentiable costs, `IsUnconstrainedNE J p xStar` is equivalent to
`pseudoGradient J xStar p = 0`. -/
theorem isUnconstrainedNE_iff_pseudoGradient_eq_zero
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {xStar : AgentSpace n}
    (hconv : ∀ i : Fin N, ConvexOn ℝ Set.univ (fun y ↦ J i (agentUpdate xStar i y) p))
    (hdiff : ∀ i : Fin N,
      DifferentiableAt ℝ (fun y ↦ J i (agentUpdate xStar i y) p) (xStar i)) :
    IsUnconstrainedNE J p xStar ↔ pseudoGradient J xStar p = 0 := by
  rw [isUnconstrainedNE_def]
  have hconv' : ∀ i : Fin N,
      ConvexOn ℝ Set.univ (fun y ↦ J i (WithLp.toLp 2 (Function.update xStar.ofLp i y)) p) :=
    fun i ↦ by simpa only [agentUpdate_def] using hconv i
  have hdiff' : ∀ i : Fin N, DifferentiableAt ℝ
      (fun y ↦ J i (WithLp.toLp 2 (Function.update xStar.ofLp i y)) p) (xStar i) :=
    fun i ↦ by simpa only [agentUpdate_def] using hdiff i
  rw [GameTheory.isCostNashEquilibriumOn_iff_isQuasiNashEquilibriumOn_of_convexOn hconv' hdiff',
    GameTheory.isQuasiNashEquilibriumOn_iff]
  have huniv : GameTheory.piLpStrategySet
      (fun i : Fin N ↦ (Set.univ : Set (EuclideanSpace ℝ (Fin (n i))))) = Set.univ := by
    ext z; simp [GameTheory.mem_piLpStrategySet_iff]
  rw [huniv, isVariationalInequalitySol_univ_iff, ← pseudoGradient_def]

/-- Variational generalized Nash equilibrium on `X : Set (AgentSpace n)` at `p`. -/
def IsVariationalGNE (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (X : Set (AgentSpace n)) (p : EuclideanSpace ℝ (Fin m)) (xStar : AgentSpace n) : Prop :=
  GameTheory.IsVariationalInequalitySol X (fun x ↦ pseudoGradient J x p) xStar

theorem isVariationalGNE_def (J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (X : Set (AgentSpace n)) (p : EuclideanSpace ℝ (Fin m)) (xStar : AgentSpace n) :
    IsVariationalGNE J X p xStar =
      GameTheory.IsVariationalInequalitySol X (fun x ↦ pseudoGradient J x p) xStar := by rfl

@[simp, grind =]
theorem isVariationalGNE_iff {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {X : Set (AgentSpace n)} {p : EuclideanSpace ℝ (Fin m)} {xStar : AgentSpace n} :
    IsVariationalGNE J X p xStar ↔
      xStar ∈ X ∧ ∀ y ∈ X, 0 ≤ ⟪pseudoGradient J xStar p, y - xStar⟫_ℝ :=
  GameTheory.isVariationalInequalitySol_iff

/-- **Unique existence for strongly monotone continuous VIs on `AgentSpace n`** (no Lipschitz
assumption): for `μ > 0`, nonempty closed convex `X`, and continuous `μ`-strongly monotone `F` on
`X`, `VI(X, F)` admits a unique solution. -/
theorem existsUnique_isVariationalGNE_of_stronglyMonotone
    {X : Set (AgentSpace n)} {F : AgentSpace n → AgentSpace n} {μ : ℝ}
    (hμ : 0 < μ) (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (hcont : ContinuousOn F X) (hstrong : GameTheory.IsStronglyMonotoneOperatorOn X μ F) :
    ∃! xStar : AgentSpace n, GameTheory.IsVariationalInequalitySol X F xStar := by
  obtain ⟨x₀, hx₀⟩ := hne
  let R : ℝ := ‖F x₀‖ / μ + 1
  have hR_pos : 0 < R := by positivity
  let K : Set (AgentSpace n) := X ∩ Metric.closedBall x₀ R
  obtain ⟨xStar, hxStar⟩ := GameTheory.exists_isVariationalInequalitySol_of_compact_convex
    (K := K) ⟨x₀, hx₀, Metric.mem_closedBall_self hR_pos.le⟩
    ((isCompact_closedBall x₀ R).inter_left hclosed)
    (hconv.inter (convex_closedBall x₀ R)) (hcont.mono Set.inter_subset_left)
  have hdist_lt : dist xStar x₀ < R := by
    rw [dist_eq_norm]
    by_cases hxeq : xStar = x₀
    · simpa [hxeq] using hR_pos
    · have hvi0 := hxStar.inner_nonneg ⟨hx₀, Metric.mem_closedBall_self hR_pos.le⟩
      rw [show x₀ - xStar = -(xStar - x₀) by abel, inner_neg_right, neg_nonneg] at hvi0
      have hstr := (GameTheory.isStronglyMonotoneOperatorOn_iff.mp hstrong)
        xStar hxStar.mem.1 x₀ hx₀
      rw [inner_sub_left] at hstr
      have hcs : -⟪F x₀, xStar - x₀⟫_ℝ ≤ ‖F x₀‖ * ‖xStar - x₀‖ := by
        rw [← inner_neg_left]; simpa [norm_neg] using real_inner_le_norm (-F x₀) (xStar - x₀)
      have hsq : μ * ‖xStar - x₀‖ * ‖xStar - x₀‖ ≤ ‖F x₀‖ * ‖xStar - x₀‖ := by
        have hle : μ * ‖xStar - x₀‖ ^ 2 ≤ ‖F x₀‖ * ‖xStar - x₀‖ := by linarith
        simpa only [sq, mul_assoc] using hle
      have hdiv : ‖xStar - x₀‖ ≤ ‖F x₀‖ / μ :=
        (le_div_iff₀' hμ).mpr (le_of_mul_le_mul_right hsq (norm_sub_pos_iff.mpr hxeq))
      linarith
  have hxStar_vi : GameTheory.IsVariationalInequalitySol X F xStar := by
    rw [GameTheory.isVariationalInequalitySol_iff]
    refine ⟨hxStar.mem.1, fun y hy ↦ ?_⟩
    let δ : ℝ := R - dist xStar x₀
    have hδ : 0 < δ := sub_pos.mpr hdist_lt
    let t : ℝ := min 1 (δ / (‖y - xStar‖ + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
    let z : AgentSpace n := (1 - t) • xStar + t • y
    have hz_sub : z - xStar = t • (y - xStar) := by
      dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
    have hz_ball : z ∈ Metric.closedBall x₀ R := by
      rw [Metric.mem_closedBall]
      have hfrac : (δ / (‖y - xStar‖ + 1)) * ‖y - xStar‖ ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg (y - xStar)]
      calc dist z x₀ ≤ dist z xStar + dist xStar x₀ := dist_triangle _ _ _
        _ = t * ‖y - xStar‖ + dist xStar x₀ := by
            rw [dist_eq_norm, hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ ≤ (δ / (‖y - xStar‖ + 1)) * ‖y - xStar‖ + dist xStar x₀ := by
            gcongr; exact min_le_right _ _
        _ ≤ R := by linarith
    have hz_X : z ∈ X := hconv hxStar.mem.1 hy (sub_nonneg.mpr (min_le_left _ _))
      ht_pos.le (sub_add_cancel 1 t)
    have hvi_z := hxStar.inner_nonneg ⟨hz_X, hz_ball⟩
    rw [hz_sub, real_inner_smul_right] at hvi_z
    exact (mul_nonneg_iff_of_pos_left ht_pos).mp hvi_z
  exact ⟨xStar, hxStar_vi, fun y hy ↦
    GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
      (hstrong.isStrictlyMonotoneOperatorOn hμ) hy hxStar_vi⟩

/-- Every strongly monotone parametric game (`0 < μ`) with continuous pseudogradient on nonempty
closed convex `X` admits a unique variational GNE at `p`. -/
theorem existsUnique_isVariationalGNE_of_isParametricMonotoneGame
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {X : Set (AgentSpace n)} {p : EuclideanSpace ℝ (Fin m)} {μ : ℝ}
    (hμ : 0 < μ) (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (hcont : ContinuousOn (fun x ↦ pseudoGradient J x p) X)
    (hmono : IsParametricMonotoneGame μ J) :
    ∃! xStar : AgentSpace n, IsVariationalGNE J X p xStar :=
  existsUnique_isVariationalGNE_of_stronglyMonotone hμ hne hclosed hconv hcont
    fun x _ y _ ↦ hmono p x (Set.mem_univ x) y (Set.mem_univ y)

/-- Every strongly monotone parametric game (`0 < μ`) with continuous pseudogradient and
differentiable unilateral cost slices admits a unique unconstrained NE at `p`. -/
theorem existsUnique_isUnconstrainedNE_of_stronglyMonotone
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {μ : ℝ}
    (hμ : 0 < μ) (hcont : Continuous (fun x ↦ pseudoGradient J x p))
    (hdiff : ∀ (i : Fin N) (x : AgentSpace n),
      Differentiable ℝ (fun y ↦ J i (agentUpdate x i y) p))
    (hmono : IsParametricMonotoneGame μ J) :
    ∃! xStar : AgentSpace n, IsUnconstrainedNE J p xStar := by
  obtain ⟨xStar, hxStar, huniq⟩ := existsUnique_isVariationalGNE_of_isParametricMonotoneGame
    hμ Set.univ_nonempty isClosed_univ convex_univ hcont.continuousOn hmono
  have hiff : ∀ z : AgentSpace n,
      IsUnconstrainedNE J p z ↔ IsVariationalGNE J Set.univ p z := fun z ↦ by
    rw [isUnconstrainedNE_iff_pseudoGradient_eq_zero
      (fun i ↦ convexOn_agent_of_isParametricMonotoneGame hμ.le hmono i z p (hdiff i z))
      (fun i ↦ hdiff i z (z i)), isVariationalGNE_def, isVariationalInequalitySol_univ_iff]
  exact ⟨xStar, (hiff xStar).mpr hxStar, fun y hy ↦ huniq y ((hiff y).mp hy)⟩

end PseudoGradientAndMonotonicity

end Papers.arxiv_2609_02494
