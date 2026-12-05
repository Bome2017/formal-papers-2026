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

public import PaperLib.Analysis.Approximation.SoftplusNetwork.Activation
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2609_02494.Equilibria

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Parametric Monotone Games: Monotonicity by Construction and Splitting Theory

Formalization of Section 4 (Lemma 4.1, Softplus box barrier, Remark 4.2, and Remark 4.3),
Section 4.1 Remark 4.5, and Section 7.2 of Alberto Bemporad and Tatiana Tatarenko, *Learning
Parametric Monotone Games* (`arXiv:2609.02494v1`):

1. **Symmetric/skew-symmetric pseudogradient splitting**: Poincaré
   convex $C^2$ potential recovery for $F_s$, Killing affine rigidity $F_a(x) = S x + r$ with
   $S^\top = -S$ and $S_{ii} = 0$, global $0$-monotonicity, and cost decomposition.
2. **Monotonicity by construction & Section 4.1 Remark 4.5**: `offDiagMatrix`,
   `splitParametricCost`, `isParametricMonotoneGame_splitParametricCost`, and `paramRegPotential`.
3. **Smooth Softplus box-barrier potential**: smoothness and convexity of `smoothBoxBarrier`.
4. **Nonsmooth max-potentials and lifted epigraph GNE**:
   `maxPotential`, `epigraphSharedSet`, `IsEpigraphCoupledGNE`, `IsEpigraphSharedGNE`, and
   the Rosen shared-slack counterexample `epigraphSharedGNE_not_isUnconstrainedNE_counterexample`.
5. **Non-necessity of splitting** (,
   `\eqref{eq:parametric-counterexample}`): `parametricTrigCounterexampleCost`, global
   $0$-monotonicity, unique NE, and `not_exists_splitting_parametricTrigCounterexampleCost`.

## Source correspondence & errata

Anchored to `main.tex` (lines 252–413, 468–470, 705–724). See
`README.md#formalization-notes` for Remark 4.2 coupled vs. Rosen shared slack constraints.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_02494

open ContinuousLinearMap Filter InnerProductSpace Matrix Set Topology
open PaperLib.Optimization.FirstOrder
open scoped ContDiff Gradient Matrix

/-! ### 1. Symmetric/Skew-Symmetric Pseudogradient Splitting -/

section LemmaSplitting

variable {N m : ℕ} {n : Fin N → ℕ}

private def agentCoordCLM (i : Fin N) (c : Fin (n i)) : AgentSpace n →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) c).comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun j ↦ EuclideanSpace ℝ (Fin (n j))) i)

private lemma hasGradientAt_fun_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f₁ f₂ : E → ℝ} {g₁ g₂ x : E}
    (h₁ : HasGradientAt f₁ g₁ x) (h₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun y ↦ f₁ y + f₂ y) (g₁ + g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL] at h₁ h₂ ⊢
  exact (h₁.add h₂).congr_fderiv (map_add (innerSL ℝ) g₁ g₂).symm

private lemma hasGradientAt_fun_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f₁ f₂ : E → ℝ} {g₁ g₂ x : E}
    (h₁ : HasGradientAt f₁ g₁ x) (h₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun y ↦ f₁ y - f₂ y) (g₁ - g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL] at h₁ h₂ ⊢
  exact (h₁.sub h₂).congr_fderiv (map_sub (innerSL ℝ) g₁ g₂).symm

private lemma hasGradientAt_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g x : E} (h : HasGradientAt f g x) (c : ℝ) :
    HasGradientAt (fun y ↦ f y + c) g x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL] at h ⊢
  exact h.add_const c

private lemma hasGradientAt_inner_const_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v y : E) :
    HasGradientAt (fun y' : E ↦ ⟪v, y'⟫_ℝ) v y :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (innerSL ℝ v).hasFDerivAt

private lemma hasGradientAt_inner_const_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v y : E) :
    HasGradientAt (fun y' : E ↦ ⟪y', v⟫_ℝ) v y := by
  have hfun : (fun y' : E ↦ ⟪y', v⟫_ℝ) = fun y' : E ↦ ⟪v, y'⟫_ℝ :=
    funext fun y' ↦ real_inner_comm v y'
  exact hfun ▸ hasGradientAt_inner_const_left v y

private lemma isSkewSymmetricOp_agentMatCLM_iff
    (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) :
    (agentMatCLM A).IsSkewSymmetricOp ↔ Aᵀ = -A := by
  rw [← Matrix.isSkewSymmetricOp_toEuclideanCLM_iff,
    ContinuousLinearMap.isSkewSymmetricOp_iff, ContinuousLinearMap.isSkewSymmetricOp_iff]
  constructor
  · intro h u v
    have huv := h ((agentFinEquiv n).symm u) ((agentFinEquiv n).symm v)
    rw [inner_agentMatCLM, ← inner_agentFinEquiv ((agentFinEquiv n).symm u),
      agentFinEquiv_agentMatCLM, (agentFinEquiv n).apply_symm_apply,
      (agentFinEquiv n).apply_symm_apply] at huv
    exact huv
  · intro h x y
    rw [inner_agentMatCLM, ← inner_agentFinEquiv x (agentMatCLM A y), agentFinEquiv_agentMatCLM]
    exact h (agentFinEquiv n x) (agentFinEquiv n y)

private lemma agentJacobian_add {G₁ G₂ : AgentSpace n → AgentSpace n} {x : AgentSpace n}
    (h₁ : DifferentiableAt ℝ G₁ x) (h₂ : DifferentiableAt ℝ G₂ x) :
    agentJacobian (fun y ↦ G₁ y + G₂ y) x = agentJacobian G₁ x + agentJacobian G₂ x := by
  rw [agentJacobian_def, agentJacobian_def, agentJacobian_def, fderiv_fun_add h₁ h₂,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, map_add]

private lemma hasGradientAt_agentUpdate {Φ : AgentSpace n → ℝ} {x : AgentSpace n} {i : Fin N}
    {y : EuclideanSpace ℝ (Fin (n i))} (hΦ : DifferentiableAt ℝ Φ (agentUpdate x i y)) :
    HasGradientAt (fun y' ↦ Φ (agentUpdate x i y')) (gradient Φ (agentUpdate x i y) i) y := by
  let z : AgentSpace n := agentUpdate x i y
  have hcomp := hΦ.hasFDerivAt.comp y (hasFDerivAt_agentUpdate x i y)
  rw [hasGradientAt_iff_hasFDerivAt]
  have hclm : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n i))) (gradient Φ z i) =
      (fderiv ℝ Φ z).comp (agentSingleCLM (n := n) i) := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply]
    rw [real_inner_comm _ (gradient Φ z i), ← inner_agentSingleCLM_left, real_inner_comm]
    exact congrArg (fun L : AgentSpace n →L[ℝ] ℝ ↦ L (agentSingleCLM i v))
      (toDual_gradient (f := Φ) (x := z))
  exact hclm ▸ hcomp

private def zeroInsert (i : Fin N) (u : EuclideanSpace ℝ (OtherIdx n i)) : AgentSpace n :=
  insertAgent i 0 fun j ↦ WithLp.toLp 2 fun k ↦ u ⟨j, k⟩

private lemma zeroInsert_otherVec (x : AgentSpace n) (i : Fin N) :
    zeroInsert i (otherVec x i) = agentUpdate x i 0 := by
  apply WithLp.ofLp_injective 2; funext j
  rcases eq_or_ne j i with rfl | hne
  · simp [zeroInsert]
  · apply WithLp.ofLp_injective 2; funext k; simp [zeroInsert, hne]

/-- If `Fs : AgentSpace n → AgentSpace n` is `C¹` with symmetric positive-semidefinite flattened
Jacobian everywhere, then `Fs = gradient Ψ` for a globally convex `C²` potential `Ψ`. -/
theorem exists_convex_potential_of_symm_psd_jacobian {Fs : AgentSpace n → AgentSpace n}
    (hFs_c1 : ContDiff ℝ 1 Fs)
    (hFs_symm : ∀ x : AgentSpace n, (agentJacobian Fs x)ᵀ = agentJacobian Fs x)
    (hFs_psd : ∀ x : AgentSpace n, (agentJacobian Fs x).PosSemidef) :
    ∃ Ψ : AgentSpace n → ℝ, ContDiff ℝ 2 Ψ ∧ ConvexOn ℝ Set.univ Ψ ∧
      ∀ x : AgentSpace n, Fs x = gradient Ψ x := by
  have hsymm : ∀ x u v : AgentSpace n, ⟪fderiv ℝ Fs x u, v⟫_ℝ = ⟪u, fderiv ℝ Fs x v⟫_ℝ := by
    intro x u v
    calc ⟪fderiv ℝ Fs x u, v⟫_ℝ
        = ⟪(agentJacobian Fs x).toEuclideanLin (agentFinEquiv n u), agentFinEquiv n v⟫_ℝ := by
            rw [← agentMatCLM_agentJacobian Fs x, inner_agentMatCLM]
      _ = ⟪agentFinEquiv n u, (agentJacobian Fs x).toEuclideanLin (agentFinEquiv n v)⟫_ℝ := by
            rw [← hFs_symm x, ← Matrix.inner_toEuclideanLin_eq_inner_transpose, hFs_symm x]
      _ = ⟪u, fderiv ℝ Fs x v⟫_ℝ := by
            rw [real_inner_comm, ← inner_agentMatCLM, agentMatCLM_agentJacobian, real_inner_comm]
  have hpsd : ∀ x v : AgentSpace n, 0 ≤ ⟪fderiv ℝ Fs x v, v⟫_ℝ := by
    intro x v
    rw [← inner_agentJacobian_toEuclideanLin]
    have hmat : ((1 / 2 : ℝ) • (agentJacobian Fs x + (agentJacobian Fs x)ᵀ) -
        (0 : ℝ) • (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)) = agentJacobian Fs x := by
      rw [hFs_symm x, zero_smul, sub_zero]; ext r c; simp [smul_eq_mul]; ring
    simpa using (Matrix.forall_mul_norm_sq_le_inner_toEuclideanLin_iff_posSemidef
      (agentJacobian Fs x) 0).mpr (hmat.symm ▸ hFs_psd x) (agentFinEquiv n v)
  obtain ⟨Ψ, hΨ_c2, hΨ_conv, hΨ_grad⟩ :=
    InnerProductSpace.exists_convexOn_contDiff_two_hasGradientAt_of_isSymmetric hFs_c1 hsymm hpsd
  exact ⟨Ψ, hΨ_c2, hΨ_conv, fun x ↦ (hΨ_grad x).gradient.symm⟩

/-- If `Fa : AgentSpace n → AgentSpace n` is `C²` with skew-symmetric flattened Jacobian
everywhere, then `Fa x = agentMatCLM S x + r` for a constant skew-symmetric matrix `S`. -/
theorem exists_skewMatrix_affine_of_skew_jacobian {Fa : AgentSpace n → AgentSpace n}
    (hFa_c2 : ContDiff ℝ 2 Fa)
    (hFa_skew : ∀ x : AgentSpace n, (agentJacobian Fa x)ᵀ = -agentJacobian Fa x) :
    ∃ (S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (r : AgentSpace n),
      Sᵀ = -S ∧ ∀ x : AgentSpace n, Fa x = agentMatCLM S x + r := by
  have hskew : ∀ x : AgentSpace n, (fderiv ℝ Fa x).IsSkewSymmetricOp := fun x ↦ by
    rw [← agentMatCLM_agentJacobian Fa x, isSkewSymmetricOp_agentMatCLM_iff]; exact hFa_skew x
  obtain ⟨T, r, _, hT_eq⟩ :=
    InnerProductSpace.exists_isSkewSymmetricOp_affine_of_contDiff_two hFa_c2 hskew
  have hT_fd : fderiv ℝ Fa 0 = T := by
    rw [show Fa = fun x ↦ T x + r from funext hT_eq]; exact (T.hasFDerivAt.add_const r).fderiv
  exact ⟨agentJacobian Fa 0, r, hFa_skew 0,
    fun x ↦ by rw [(agentMatCLM_agentJacobian Fa 0).trans hT_fd, hT_eq x]⟩

/-- When the pseudogradient of a `C²` game splits as `Fs + Fa` with symmetric PSD `∇Fs` and
skew-symmetric `∇Fa`, `Fa x = agentMatCLM S x + r` with `Sᵀ = -S` and zero diagonal blocks. -/
theorem lemma_splitting_skew_diag_zero
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ} {p : EuclideanSpace ℝ (Fin m)}
    (hJ_c2 : ∀ i : Fin N, ContDiff ℝ 2 (fun x ↦ J i x p))
    {Fs Fa : AgentSpace n → AgentSpace n}
    (hsplit : ∀ x : AgentSpace n, pseudoGradient J x p = Fs x + Fa x)
    (hFs_c1 : ContDiff ℝ 1 Fs) (hFa_c2 : ContDiff ℝ 2 Fa)
    (hFs_symm : ∀ x : AgentSpace n, (agentJacobian Fs x)ᵀ = agentJacobian Fs x)
    (hFs_psd : ∀ x : AgentSpace n, (agentJacobian Fs x).PosSemidef)
    (hFa_skew : ∀ x : AgentSpace n, (agentJacobian Fa x)ᵀ = -agentJacobian Fa x) :
    ∃ (S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (r : AgentSpace n),
      Sᵀ = -S ∧ (∀ i : Fin N, agentBlock S i i = 0) ∧
        ∀ x : AgentSpace n, Fa x = agentMatCLM S x + r := by
  obtain ⟨Ψ, hΨ_c2, _, hFs_eq⟩ :=
    exists_convex_potential_of_symm_psd_jacobian hFs_c1 hFs_symm hFs_psd
  obtain ⟨S, r, hS_skew, hFa_eq⟩ := exists_skewMatrix_affine_of_skew_jacobian hFa_c2 hFa_skew
  refine ⟨S, r, hS_skew, fun i ↦ ?_, hFa_eq⟩
  have hpg_fun : (fun y ↦ pseudoGradient J y p) = fun y ↦ gradient Ψ y + (agentMatCLM S y + r) :=
    funext fun y ↦ by rw [hsplit y, hFs_eq y, hFa_eq y]
  have hgrad_c1 : ContDiff ℝ 1 (gradient Ψ) :=
    (InnerProductSpace.toDual ℝ (AgentSpace n)).symm.toContinuousLinearMap.contDiff.comp
      (hΨ_c2.fderiv_right (m := 1) le_rfl)
  have hjac_eq : pseudoGradientJacobian J 0 p = agentHessian Ψ 0 + S := by
    rw [pseudoGradientJacobian_def, hpg_fun,
      agentJacobian_add (hgrad_c1.differentiable one_ne_zero 0)
        ((agentMatCLM S).differentiableAt.fun_add (differentiableAt_const r)),
      ← agentHessian_def, agentJacobian_agentMatCLM_add_const]
  have hblk_symm : (agentBlock S i i)ᵀ = agentBlock S i i := by
    have hsub : agentBlock S i i =
        agentBlock (pseudoGradientJacobian J 0 p) i i - agentBlock (agentHessian Ψ 0) i i := by
      rw [hjac_eq, agentBlock_add, add_sub_cancel_left]
    rw [hsub, Matrix.transpose_sub, agentBlock_pseudoGradientJacobian_diag_transpose hJ_c2 0 i,
      ← agentBlock_transpose, agentHessian_transpose_eq_self hΨ_c2 0]
  have hblk_skew : (agentBlock S i i)ᵀ = -agentBlock S i i := by
    rw [← agentBlock_transpose, hS_skew, agentBlock_neg]
  ext u v
  have huv := congrArg (fun M ↦ M u v) (hblk_symm.symm.trans hblk_skew)
  simp only [Matrix.neg_apply, Matrix.zero_apply] at huv ⊢; linarith

/-- Under the symmetric/skew-symmetric pseudogradient splitting, the game at `p` is globally
`0`-monotone, unilaterally convex, and every cost `J i (·, p)` has the bilinear-potential form. -/
theorem lemma_splitting_monotone_and_cost_form
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ} {p : EuclideanSpace ℝ (Fin m)}
    (hJ_c2 : ∀ i : Fin N, ContDiff ℝ 2 (fun x ↦ J i x p))
    {Ψ : AgentSpace n → ℝ} (hΨ_c2 : ContDiff ℝ 2 Ψ) (hΨ_conv : ConvexOn ℝ Set.univ Ψ)
    {S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ} {r : AgentSpace n}
    (hS_skew : Sᵀ = -S) (hS_diag : ∀ i : Fin N, agentBlock S i i = 0)
    (hpg : ∀ x : AgentSpace n, pseudoGradient J x p = gradient Ψ x + (agentMatCLM S x + r)) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ 0 (fun x ↦ pseudoGradient J x p) ∧
      (∀ (i : Fin N) (x : AgentSpace n), ConvexOn ℝ Set.univ (fun y ↦ J i (agentUpdate x i y) p)) ∧
      ∃ φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ,
        ∀ (i : Fin N) (x : AgentSpace n),
          J i x p = Ψ x +
            (∑ j ∈ Finset.univ.erase i, ⟪x i, (agentBlock S i j).toEuclideanLin (x j)⟫_ℝ) +
            ⟪r i, x i⟫_ℝ + φ i (otherVec x i) := by
  have hΨ_diff : Differentiable ℝ Ψ := hΨ_c2.differentiable (by norm_num)
  have hS_op := (isSkewSymmetricOp_agentMatCLM_iff S).mpr hS_skew
  have hmono :
      GameTheory.IsStronglyMonotoneOperatorOn Set.univ 0 (fun x ↦ pseudoGradient J x p) := by
    rw [GameTheory.isStronglyMonotoneOperatorOn_iff]; intro x _ y _
    have hsub : pseudoGradient J x p - pseudoGradient J y p =
        (gradient Ψ x - gradient Ψ y) + agentMatCLM S (x - y) := by
      rw [hpg x, hpg y, map_sub]; abel
    rw [zero_mul, hsub, inner_add_left, hS_op.inner_self_eq_zero, add_zero]
    exact (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
      (fun z _ ↦ (hΨ_diff z).hasGradientAt)).mp hΨ_conv y trivial x trivial
  have huconv : ∀ (i : Fin N) (x : AgentSpace n),
      ConvexOn ℝ Set.univ (fun y ↦ J i (agentUpdate x i y) p) := by
    intro i x
    let J0 : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin 0) → ℝ := fun k z _ ↦ J k z p
    have hmono0 : IsParametricMonotoneGame 0 J0 := by
      rw [isParametricMonotoneGame_iff]; intro q x₁ x₂
      have hpg0 : ∀ z, pseudoGradient J0 z q = pseudoGradient J z p := fun z ↦ by
        apply WithLp.ofLp_injective 2; funext k; simp [J0]
      rw [hpg0 x₁, hpg0 x₂]
      exact (GameTheory.isStronglyMonotoneOperatorOn_iff.mp hmono) x₁ trivial x₂ trivial
    exact convexOn_agent_of_isParametricMonotoneGame le_rfl hmono0 i x 0 fun y ↦
      ((hJ_c2 i).differentiable (by norm_num) (agentUpdate x i y)).comp y
        (hasFDerivAt_agentUpdate x i y).differentiableAt
  refine ⟨hmono, huconv, ⟨fun i u ↦ J i (zeroInsert i u) p - Ψ (zeroInsert i u), fun i x ↦ ?_⟩⟩
  let w : EuclideanSpace ℝ (Fin (n i)) :=
    ∑ j ∈ Finset.univ.erase i, (agentBlock S i j).toEuclideanLin (x j)
  let g : EuclideanSpace ℝ (Fin (n i)) → ℝ := fun y ↦
    J i (agentUpdate x i y) p - (Ψ (agentUpdate x i y) + ⟪y, w⟫_ℝ + ⟪r i, y⟫_ℝ)
  have hg_fderiv : ∀ y : EuclideanSpace ℝ (Fin (n i)),
      HasFDerivAt g (0 : EuclideanSpace ℝ (Fin (n i)) →L[ℝ] ℝ) y := by
    intro y
    let z : AgentSpace n := agentUpdate x i y
    have hJ_grad : HasGradientAt (fun y' ↦ J i (agentUpdate x i y') p)
        (pseudoGradient J z p i) y := by
      have hdiffJ := (hJ_c2 i).differentiable (by norm_num) z
      rw [pseudoGradient_apply_eq_gradient_proj hdiffJ]
      exact hasGradientAt_agentUpdate (Φ := fun u ↦ J i u p) hdiffJ
    have hw_eq : agentMatCLM S z i = w := by
      rw [agentMatCLM_apply_block, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hS_diag i,
        map_zero, LinearMap.zero_apply, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [agentUpdate_apply_ne x (Finset.ne_of_mem_erase hj) y]
    have hsum_grad := hasGradientAt_fun_add
      (hasGradientAt_fun_add (hasGradientAt_agentUpdate (hΨ_diff z))
        (hasGradientAt_inner_const_right w y)) (hasGradientAt_inner_const_left (r i) y)
    have hpg_i : pseudoGradient J z p i - (gradient Ψ z i + w + r i) = 0 := by
      have hi := congrArg (fun v : AgentSpace n ↦ v i) (hpg z)
      simp only [PiLp.add_apply, hw_eq] at hi; rw [hi]; abel
    have hg_grad : HasGradientAt g 0 y :=
      hpg_i ▸ hasGradientAt_fun_sub hJ_grad hsum_grad
    simpa using hasGradientAt_iff_hasFDerivAt.mp hg_grad
  have hconst := is_const_of_fderiv_eq_zero (fun y ↦ (hg_fderiv y).differentiableAt)
    (fun y ↦ (hg_fderiv y).fderiv) (x i) 0
  have hg_xi : g (x i) = J i x p - (Ψ x + ⟪x i, w⟫_ℝ + ⟪r i, x i⟫_ℝ) := by
    simp only [g, agentUpdate_self]
  have hg_zero : g 0 = J i (zeroInsert i (otherVec x i)) p - Ψ (zeroInsert i (otherVec x i)) := by
    simp only [g, inner_zero_left, inner_zero_right, add_zero, zeroInsert_otherVec]
  rw [← inner_sum (Finset.univ.erase i) (fun j ↦ (agentBlock S i j).toEuclideanLin (x j)) (x i)]
  linarith [hconst, hg_xi, hg_zero]

/-- Complete symmetric/skew-symmetric pseudogradient splitting theorem: convex `C²` potential `Ψ`
for `Fs`, skew-symmetric affine `Fa` with zero diagonal blocks, global `0`-monotonicity,
unilateral convexity, and bilinear-potential cost structure. -/
theorem lemma_splitting
    {J : Fin N → AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ} {p : EuclideanSpace ℝ (Fin m)}
    (hJ_c2 : ∀ i : Fin N, ContDiff ℝ 2 (fun x ↦ J i x p))
    {Fs Fa : AgentSpace n → AgentSpace n}
    (hsplit : ∀ x : AgentSpace n, pseudoGradient J x p = Fs x + Fa x)
    (hFs_c1 : ContDiff ℝ 1 Fs) (hFa_c2 : ContDiff ℝ 2 Fa)
    (hFs_symm : ∀ x : AgentSpace n, (agentJacobian Fs x)ᵀ = agentJacobian Fs x)
    (hFs_psd : ∀ x : AgentSpace n, (agentJacobian Fs x).PosSemidef)
    (hFa_skew : ∀ x : AgentSpace n, (agentJacobian Fa x)ᵀ = -agentJacobian Fa x) :
    (∃ Ψ : AgentSpace n → ℝ, ContDiff ℝ 2 Ψ ∧ ConvexOn ℝ Set.univ Ψ ∧
      ∀ x : AgentSpace n, Fs x = gradient Ψ x) ∧
    (∃ (S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (r : AgentSpace n),
      Sᵀ = -S ∧ (∀ i : Fin N, agentBlock S i i = 0) ∧
        ∀ x : AgentSpace n, Fa x = agentMatCLM S x + r) ∧
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ 0 (fun x ↦ pseudoGradient J x p) ∧
    (∀ (i : Fin N) (x : AgentSpace n), ConvexOn ℝ Set.univ (fun y ↦ J i (agentUpdate x i y) p)) ∧
    ∃ (Ψ : AgentSpace n → ℝ) (S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
        (r : AgentSpace n) (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ),
      ContDiff ℝ 2 Ψ ∧ ConvexOn ℝ Set.univ Ψ ∧ Sᵀ = -S ∧
        (∀ i : Fin N, agentBlock S i i = 0) ∧ (∀ x : AgentSpace n, Fs x = gradient Ψ x) ∧
        (∀ x : AgentSpace n, Fa x = agentMatCLM S x + r) ∧
        ∀ (i : Fin N) (x : AgentSpace n),
          J i x p = Ψ x +
            (∑ j ∈ Finset.univ.erase i, ⟪x i, (agentBlock S i j).toEuclideanLin (x j)⟫_ℝ) +
            ⟪r i, x i⟫_ℝ + φ i (otherVec x i) := by
  obtain ⟨Ψ, hΨ_c2, hΨ_conv, hFs_eq⟩ :=
    exists_convex_potential_of_symm_psd_jacobian hFs_c1 hFs_symm hFs_psd
  obtain ⟨S, r, hS_skew, hS_diag, hFa_eq⟩ :=
    lemma_splitting_skew_diag_zero hJ_c2 hsplit hFs_c1 hFa_c2 hFs_symm hFs_psd hFa_skew
  obtain ⟨hmono, huconv, φ, hJ_eq⟩ := lemma_splitting_monotone_and_cost_form hJ_c2 hΨ_c2 hΨ_conv
    hS_skew hS_diag fun x ↦ by rw [hsplit x, hFs_eq x, hFa_eq x]
  exact ⟨⟨Ψ, hΨ_c2, hΨ_conv, hFs_eq⟩, ⟨S, r, hS_skew, hS_diag, hFa_eq⟩, hmono, huconv,
    ⟨Ψ, S, r, φ, hΨ_c2, hΨ_conv, hS_skew, hS_diag, hFs_eq, hFa_eq, hJ_eq⟩⟩

end LemmaSplitting

/-! ### 2. Monotonicity by Construction and Parameter-Dependent Regularization -/

section MonotoneParametrization

variable {N m : ℕ} {n : Fin N → ℕ}

/-- Projection of a `totalDim n × totalDim n` matrix onto its off-diagonal agent blocks. -/
def offDiagMatrix (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) :
    Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ :=
  matrixOfBlocks fun i j ↦ if i = j then 0 else agentBlock A i j

theorem offDiagMatrix_def (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) :
    offDiagMatrix A = matrixOfBlocks fun i j ↦ if i = j then 0 else agentBlock A i j := by rfl

@[simp, grind =]
theorem offDiagMatrix_apply (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (r c : Fin (totalDim n)) :
    offDiagMatrix A r c =
      (if (finSigmaFinEquiv.symm r).1 = (finSigmaFinEquiv.symm c).1 then 0
        else agentBlock A (finSigmaFinEquiv.symm r).1 (finSigmaFinEquiv.symm c).1)
        (finSigmaFinEquiv.symm r).2 (finSigmaFinEquiv.symm c).2 := by
  rw [offDiagMatrix_def, matrixOfBlocks_apply]

@[simp]
theorem agentBlock_offDiagMatrix_self (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (i : Fin N) : agentBlock (offDiagMatrix A) i i = 0 := by
  simp [offDiagMatrix_def]

theorem agentBlock_offDiagMatrix_of_ne (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    {i j : Fin N} (hij : i ≠ j) : agentBlock (offDiagMatrix A) i j = agentBlock A i j := by
  simp [offDiagMatrix_def, hij]

/-- Zeroing out the diagonal blocks of a skew-symmetric matrix preserves skew-symmetry. -/
theorem offDiagMatrix_transpose_eq_neg {A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ}
    (hA : Aᵀ = -A) : (offDiagMatrix A)ᵀ = -offDiagMatrix A := by
  have hblk : ∀ i j : Fin N,
      agentBlock (offDiagMatrix A)ᵀ i j = agentBlock (-offDiagMatrix A) i j := by
    intro i j; rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [agentBlock_transpose, agentBlock_neg, agentBlock_offDiagMatrix_of_ne A hij.symm,
        agentBlock_offDiagMatrix_of_ne A hij, ← agentBlock_transpose, hA, agentBlock_neg]
  rw [← matrixOfBlocks_agentBlock (offDiagMatrix A)ᵀ,
    ← matrixOfBlocks_agentBlock (-offDiagMatrix A)]
  exact congrArg matrixOfBlocks (funext₂ hblk)

/-- When all diagonal blocks of `A` vanish, `offDiagMatrix A = A`. -/
theorem offDiagMatrix_eq_self_of_diag_zero {A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ}
    (hdiag : ∀ i : Fin N, agentBlock A i i = 0) : offDiagMatrix A = A := by
  have hblk : ∀ i j : Fin N, agentBlock (offDiagMatrix A) i j = agentBlock A i j := by
    intro i j; rcases eq_or_ne i j with rfl | hij
    · rw [agentBlock_offDiagMatrix_self, hdiag]
    · exact agentBlock_offDiagMatrix_of_ne A hij
  calc offDiagMatrix A = matrixOfBlocks (agentBlock (offDiagMatrix A)) :=
        (matrixOfBlocks_agentBlock _).symm
    _ = matrixOfBlocks (agentBlock A) := congrArg matrixOfBlocks (funext₂ hblk)
    _ = A := matrixOfBlocks_agentBlock A

private lemma agentMatCLM_offDiagMatrix_apply
    (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (x : AgentSpace n) (i : Fin N) :
    agentMatCLM (offDiagMatrix A) x i =
      ∑ j ∈ Finset.univ.erase i, (agentBlock A i j).toEuclideanLin (x j) := by
  rw [agentMatCLM_apply_block, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    agentBlock_offDiagMatrix_self, map_zero, LinearMap.zero_apply, zero_add]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [agentBlock_offDiagMatrix_of_ne A (Finset.ne_of_mem_erase hj).symm]

/-- Parametric multi-agent cost constructed from a shared potential `Ψ`, off-diagonal bilinear
couplings `S p`, linear terms `r p`, and arbitrary rival-only functions `φ`. -/
def splitParametricCost (Ψ : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (r : EuclideanSpace ℝ (Fin m) → AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → EuclideanSpace ℝ (Fin m) → ℝ)
    (i : Fin N) (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Ψ x p + (∑ j ∈ Finset.univ.erase i, ⟪x i, (agentBlock (S p) i j).toEuclideanLin (x j)⟫_ℝ) +
    ⟪r p i, x i⟫_ℝ + φ i (otherVec x i) p

theorem splitParametricCost_def (Ψ : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (r : EuclideanSpace ℝ (Fin m) → AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → EuclideanSpace ℝ (Fin m) → ℝ)
    (i : Fin N) (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m)) :
    splitParametricCost Ψ S r φ i x p =
      Ψ x p + (∑ j ∈ Finset.univ.erase i, ⟪x i, (agentBlock (S p) i j).toEuclideanLin (x j)⟫_ℝ) +
        ⟪r p i, x i⟫_ℝ + φ i (otherVec x i) p := by rfl

@[simp, grind =]
theorem splitParametricCost_apply (Ψ : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (r : EuclideanSpace ℝ (Fin m) → AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → EuclideanSpace ℝ (Fin m) → ℝ)
    (i : Fin N) (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m)) :
    splitParametricCost Ψ S r φ i x p =
      Ψ x p + (∑ j ∈ Finset.univ.erase i, ⟪x i, (agentBlock (S p) i j).toEuclideanLin (x j)⟫_ℝ) +
        ⟪r p i, x i⟫_ℝ + φ i (otherVec x i) p := by rfl

/-- Explicit pseudogradient of `splitParametricCost` at `(x, p)` when `Ψ (·, p)` is differentiable
at `x` (requiring no regularity on `φ`). -/
theorem pseudoGradient_splitParametricCost
    {Ψ : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    (S : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (r : EuclideanSpace ℝ (Fin m) → AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → EuclideanSpace ℝ (Fin m) → ℝ)
    {x : AgentSpace n} {p : EuclideanSpace ℝ (Fin m)}
    (hΨ : DifferentiableAt ℝ (fun z ↦ Ψ z p) x) :
    pseudoGradient (splitParametricCost Ψ S r φ) x p =
      gradient (fun z ↦ Ψ z p) x + agentMatCLM (offDiagMatrix (S p)) x + r p := by
  apply WithLp.ofLp_injective 2; funext i
  rw [pseudoGradient_apply, PiLp.add_apply, PiLp.add_apply, agentMatCLM_offDiagMatrix_apply]
  let w : EuclideanSpace ℝ (Fin (n i)) :=
    ∑ j ∈ Finset.univ.erase i, (agentBlock (S p) i j).toEuclideanLin (x j)
  have hfun : (fun y ↦ splitParametricCost Ψ S r φ i (agentUpdate x i y) p) =
      fun y ↦ Ψ (agentUpdate x i y) p + ⟪y, w⟫_ℝ + ⟪r p i, y⟫_ℝ + φ i (otherVec x i) p := by
    funext y
    rw [splitParametricCost_apply, agentUpdate_apply_self, otherVec_agentUpdate_self]
    have hsum : (∑ j ∈ Finset.univ.erase i,
        ⟪y, (agentBlock (S p) i j).toEuclideanLin (agentUpdate x i y j)⟫_ℝ) = ⟪y, w⟫_ℝ := by
      refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
        (inner_sum (Finset.univ.erase i) (fun j ↦ (agentBlock (S p) i j).toEuclideanLin (x j))
          y).symm
      rw [agentUpdate_apply_ne x (Finset.ne_of_mem_erase hj) y]
    rw [hsum]
  rw [hfun]
  have hΨ_grad : HasGradientAt (fun y ↦ Ψ (agentUpdate x i y) p)
      (gradient (fun z ↦ Ψ z p) x i) (x i) := by
    simpa only [agentUpdate_self] using
      hasGradientAt_agentUpdate (Φ := fun z ↦ Ψ z p) (x := x) (i := i) (y := x i)
        (by simpa only [agentUpdate_self] using hΨ)
  exact (hasGradientAt_add_const (hasGradientAt_fun_add (hasGradientAt_fun_add hΨ_grad
    (hasGradientAt_inner_const_right w (x i)))
    (hasGradientAt_inner_const_left (r p i) (x i)))
      (φ i (otherVec x i) p)).gradient

/-- When all diagonal blocks of `S p` vanish, the pseudogradient of `splitParametricCost` is
`gradient (Ψ · p) x + agentMatCLM (S p) x + r p`. -/
theorem pseudoGradient_splitParametricCost_of_diag_zero
    {Ψ : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {S : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ}
    (r : EuclideanSpace ℝ (Fin m) → AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → EuclideanSpace ℝ (Fin m) → ℝ)
    {x : AgentSpace n} {p : EuclideanSpace ℝ (Fin m)}
    (hΨ : DifferentiableAt ℝ (fun z ↦ Ψ z p) x)
    (hdiag : ∀ i : Fin N, agentBlock (S p) i i = 0) :
    pseudoGradient (splitParametricCost Ψ S r φ) x p =
      gradient (fun z ↦ Ψ z p) x + agentMatCLM (S p) x + r p := by
  rw [pseudoGradient_splitParametricCost S r φ hΨ, offDiagMatrix_eq_self_of_diag_zero hdiag]

/-- Instance-wise `μ`-strong monotonicity of `splitParametricCost` at parameter `p`. -/
theorem isStronglyMonotone_splitParametricCost {μ : ℝ}
    {Ψ : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {S : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ}
    (r : EuclideanSpace ℝ (Fin m) → AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → EuclideanSpace ℝ (Fin m) → ℝ)
    {p : EuclideanSpace ℝ (Fin m)}
    (hΨ_diff : Differentiable ℝ (fun x ↦ Ψ x p))
    (hΨ_sconv : StrongConvexOn Set.univ μ (fun x ↦ Ψ x p)) (hS_skew : (S p)ᵀ = -S p) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ
      (fun x ↦ pseudoGradient (splitParametricCost Ψ S r φ) x p) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]; intro x _ y _
  rw [pseudoGradient_splitParametricCost S r φ (hΨ_diff x),
    pseudoGradient_splitParametricCost S r φ (hΨ_diff y)]
  have hsub : (gradient (fun z ↦ Ψ z p) x + agentMatCLM (offDiagMatrix (S p)) x + r p) -
      (gradient (fun z ↦ Ψ z p) y + agentMatCLM (offDiagMatrix (S p)) y + r p) =
      (gradient (fun z ↦ Ψ z p) x - gradient (fun z ↦ Ψ z p) y) +
        agentMatCLM (offDiagMatrix (S p)) (x - y) := by rw [map_sub]; abel
  have hskew := (isSkewSymmetricOp_agentMatCLM_iff _).mpr (offDiagMatrix_transpose_eq_neg hS_skew)
  rw [hsub, inner_add_left, hskew.inner_self_eq_zero, add_zero]
  exact (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ (hΨ_diff z).hasGradientAt)).mp hΨ_sconv y trivial x trivial

/-- Monotonicity enforcement by construction across all parameters `p`. -/
theorem isParametricMonotoneGame_splitParametricCost {μ : ℝ}
    {Ψ : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {S : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ}
    (r : EuclideanSpace ℝ (Fin m) → AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hΨ_diff : ∀ p : EuclideanSpace ℝ (Fin m), Differentiable ℝ (fun x ↦ Ψ x p))
    (hΨ_sconv : ∀ p : EuclideanSpace ℝ (Fin m), StrongConvexOn Set.univ μ (fun x ↦ Ψ x p))
    (hS_skew : ∀ p : EuclideanSpace ℝ (Fin m), (S p)ᵀ = -S p) :
    IsParametricMonotoneGame μ (splitParametricCost Ψ S r φ) := by
  rw [isParametricMonotoneGame_def]
  exact fun p ↦ isStronglyMonotone_splitParametricCost r φ (hΨ_diff p) (hΨ_sconv p) (hS_skew p)

/-- Parameter-dependent quadratically regularized potential `(μTilde p / 2) * ‖x‖ ^ 2 + ΨTilde`. -/
def paramRegPotential (μTilde : EuclideanSpace ℝ (Fin m) → ℝ)
    (ΨTilde : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (μTilde p / 2) * ‖x‖ ^ 2 + ΨTilde x p

theorem paramRegPotential_def (μTilde : EuclideanSpace ℝ (Fin m) → ℝ)
    (ΨTilde : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m)) :
    paramRegPotential μTilde ΨTilde x p = (μTilde p / 2) * ‖x‖ ^ 2 + ΨTilde x p := by rfl

@[simp, grind =]
theorem paramRegPotential_apply (μTilde : EuclideanSpace ℝ (Fin m) → ℝ)
    (ΨTilde : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m)) :
    paramRegPotential μTilde ΨTilde x p = (μTilde p / 2) * ‖x‖ ^ 2 + ΨTilde x p := by rfl

/-- Differentiability of `paramRegPotential` in `x` from differentiability of `ΨTilde (·, p)`. -/
theorem differentiable_paramRegPotential {μTilde : EuclideanSpace ℝ (Fin m) → ℝ}
    {ΨTilde : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ} {p : EuclideanSpace ℝ (Fin m)}
    (hdiff : Differentiable ℝ (fun x ↦ ΨTilde x p)) :
    Differentiable ℝ (fun x ↦ paramRegPotential μTilde ΨTilde x p) :=
  (((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero).const_mul (μTilde p / 2)).add hdiff

/-- If `ΨTilde (·, p)` is convex, then `paramRegPotential μTilde ΨTilde (·, p)` is `μTilde p`-
strongly convex on `Set.univ`. -/
theorem strongConvexOn_paramRegPotential (μTilde : EuclideanSpace ℝ (Fin m) → ℝ)
    {ΨTilde : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ} {p : EuclideanSpace ℝ (Fin m)}
    (hconv : ConvexOn ℝ Set.univ (fun x ↦ ΨTilde x p)) :
    StrongConvexOn Set.univ (μTilde p) (fun x ↦ paramRegPotential μTilde ΨTilde x p) := by
  rw [strongConvexOn_iff_convex]
  convert hconv using 1; funext x; rw [paramRegPotential_apply]; ring

/-- Instance-wise `μTilde p`-strong monotonicity and uniform `μ`-monotonicity under
`paramRegPotential μTilde ΨTilde`. -/
theorem isParametricMonotoneGame_splitParametricCost_paramRegPotential {μ : ℝ}
    {μTilde : EuclideanSpace ℝ (Fin m) → ℝ}
    {ΨTilde : AgentSpace n → EuclideanSpace ℝ (Fin m) → ℝ}
    {S : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ}
    (r : EuclideanSpace ℝ (Fin m) → AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hμ : ∀ p : EuclideanSpace ℝ (Fin m), μ ≤ μTilde p)
    (hdiff : ∀ p : EuclideanSpace ℝ (Fin m), Differentiable ℝ (fun x ↦ ΨTilde x p))
    (hconv : ∀ p : EuclideanSpace ℝ (Fin m), ConvexOn ℝ Set.univ (fun x ↦ ΨTilde x p))
    (hS : ∀ p : EuclideanSpace ℝ (Fin m), (S p)ᵀ = -S p) :
    (∀ p : EuclideanSpace ℝ (Fin m), GameTheory.IsStronglyMonotoneOperatorOn Set.univ (μTilde p)
      (fun x ↦ pseudoGradient
        (splitParametricCost (paramRegPotential μTilde ΨTilde) S r φ) x p)) ∧
      IsParametricMonotoneGame μ
        (splitParametricCost (paramRegPotential μTilde ΨTilde) S r φ) :=
  ⟨fun p ↦ isStronglyMonotone_splitParametricCost r φ (differentiable_paramRegPotential (hdiff p))
      (strongConvexOn_paramRegPotential μTilde (hconv p)) (hS p),
    isParametricMonotoneGame_splitParametricCost r φ
      (fun p ↦ differentiable_paramRegPotential (hdiff p))
      (fun p ↦ (strongConvexOn_paramRegPotential μTilde (hconv p)).mono (hμ p)) hS⟩

end MonotoneParametrization

/-! ### 3. Smooth Softplus Box-Barrier Potential -/

section SmoothBoxBarrier

variable {N : ℕ} {n : Fin N → ℕ}

/-- Smooth Softplus barrier potential approximating box constraints `xMin ≤ x ≤ xMax`. -/
def smoothBoxBarrier (β ε : ℝ) (xMin xMax x : AgentSpace n) : ℝ :=
  β * ε * ∑ i : Fin N, ∑ k : Fin (n i),
    (Real.softplus ((xMin i k - x i k) / ε) + Real.softplus ((x i k - xMax i k) / ε))

theorem smoothBoxBarrier_def (β ε : ℝ) (xMin xMax x : AgentSpace n) :
    smoothBoxBarrier β ε xMin xMax x = β * ε * ∑ i : Fin N, ∑ k : Fin (n i),
      (Real.softplus ((xMin i k - x i k) / ε) + Real.softplus ((x i k - xMax i k) / ε)) := by rfl

@[simp, grind =]
theorem smoothBoxBarrier_apply (β ε : ℝ) (xMin xMax x : AgentSpace n) :
    smoothBoxBarrier β ε xMin xMax x = β * ε * ∑ i : Fin N, ∑ k : Fin (n i),
      (Real.softplus ((xMin i k - x i k) / ε) + Real.softplus ((x i k - xMax i k) / ε)) := by rfl

/-- Arbitrary-order `C^k` smoothness (including `C^∞` and `C²`) of `smoothBoxBarrier`. -/
theorem contDiff_smoothBoxBarrier {k : WithTop ℕ∞} (β ε : ℝ) (xMin xMax : AgentSpace n) :
    ContDiff ℝ k (smoothBoxBarrier β ε xMin xMax) := by
  have hsp : ContDiff ℝ k Real.softplus :=
    (funext Real.rescaledSoftplus_one) ▸ Real.contDiff_rescaledSoftplus 1
  have hfun : smoothBoxBarrier β ε xMin xMax = fun x ↦ β * ε * ∑ i : Fin N, ∑ c : Fin (n i),
      (Real.softplus ((xMin i c - agentCoordCLM i c x) * ε⁻¹) +
        Real.softplus ((agentCoordCLM i c x - xMax i c) * ε⁻¹)) := by
    funext x; simp only [smoothBoxBarrier_apply, div_eq_mul_inv]; rfl
  rw [hfun]
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun c _ ↦ ?_)
  exact (hsp.comp ((contDiff_const.sub (agentCoordCLM i c).contDiff).mul contDiff_const)).add
    (hsp.comp (((agentCoordCLM i c).contDiff.sub contDiff_const).mul contDiff_const))

/-- `C²` smoothness of `smoothBoxBarrier`. -/
theorem contDiff_two_smoothBoxBarrier (β ε : ℝ) (xMin xMax : AgentSpace n) :
    ContDiff ℝ 2 (smoothBoxBarrier β ε xMin xMax) :=
  contDiff_smoothBoxBarrier β ε xMin xMax

/-- Global convexity of `smoothBoxBarrier β ε xMin xMax` for `0 ≤ β` and `0 < ε`. -/
theorem convexOn_smoothBoxBarrier {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε)
    (xMin xMax : AgentSpace n) :
    ConvexOn ℝ Set.univ (smoothBoxBarrier β ε xMin xMax) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smoothBoxBarrier_apply, smul_eq_mul]
  have hterm : ∀ (i : Fin N) (c : Fin (n i)),
      Real.softplus ((xMin i c - (a • x + b • y) i c) / ε) +
        Real.softplus (((a • x + b • y) i c - xMax i c) / ε) ≤
      a * (Real.softplus ((xMin i c - x i c) / ε) + Real.softplus ((x i c - xMax i c) / ε)) +
        b * (Real.softplus ((xMin i c - y i c) / ε) + Real.softplus ((y i c - xMax i c) / ε)) := by
    intro i c
    have h1 : (xMin i c - (a • x + b • y) i c) / ε =
        a * ((xMin i c - x i c) / ε) + b * ((xMin i c - y i c) / ε) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc (xMin i c - (a * x i c + b * y i c)) / ε
          = ((a + b) * xMin i c - (a * x i c + b * y i c)) / ε := by rw [hab, one_mul]
        _ = _ := by ring
    have h2 : ((a • x + b • y) i c - xMax i c) / ε =
        a * ((x i c - xMax i c) / ε) + b * ((y i c - xMax i c) / ε) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc (a * x i c + b * y i c - xMax i c) / ε
          = (a * x i c + b * y i c - (a + b) * xMax i c) / ε := by rw [hab, one_mul]
        _ = _ := by ring
    have hc1 := Real.convexOn_softplus.2 trivial trivial ha hb hab
      (x := (xMin i c - x i c) / ε) (y := (xMin i c - y i c) / ε)
    have hc2 := Real.convexOn_softplus.2 trivial trivial ha hb hab
      (x := (x i c - xMax i c) / ε) (y := (y i c - xMax i c) / ε)
    simp only [smul_eq_mul] at hc1 hc2
    rw [h1, h2]; linarith
  have hsum : (∑ i : Fin N, ∑ c : Fin (n i),
      (Real.softplus ((xMin i c - (a • x + b • y) i c) / ε) +
        Real.softplus (((a • x + b • y) i c - xMax i c) / ε))) ≤
      a * (∑ i : Fin N, ∑ c : Fin (n i),
        (Real.softplus ((xMin i c - x i c) / ε) + Real.softplus ((x i c - xMax i c) / ε))) +
      b * (∑ i : Fin N, ∑ c : Fin (n i),
        (Real.softplus ((xMin i c - y i c) / ε) + Real.softplus ((y i c - xMax i c) / ε))) := by
    calc _ ≤ ∑ i : Fin N, ∑ c : Fin (n i),
          (a * (Real.softplus ((xMin i c - x i c) / ε) + Real.softplus ((x i c - xMax i c) / ε)) +
            b * (Real.softplus ((xMin i c - y i c) / ε) +
              Real.softplus ((y i c - xMax i c) / ε))) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun c _ ↦ hterm i c
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmul := mul_le_mul_of_nonneg_left hsum (mul_nonneg hβ hε.le)
  linarith

end SmoothBoxBarrier

/-! ### 4. Nonsmooth Pointwise-Maximum Potentials and Lifted Epigraph GNE -/

section NonsmoothEpigraph

variable {N : ℕ} {n : Fin N → ℕ}

/-- Pointwise maximum `max_{j} Φ j x` of a finite nonempty family of potentials. -/
def maxPotential {M : ℕ} [NeZero M] (Φ : Fin M → AgentSpace n → ℝ) (x : AgentSpace n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Φ j x)

theorem maxPotential_def {M : ℕ} [NeZero M] (Φ : Fin M → AgentSpace n → ℝ) (x : AgentSpace n) :
    maxPotential Φ x = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Φ j x) := by rfl

@[simp, grind =]
theorem maxPotential_apply {M : ℕ} [NeZero M] (Φ : Fin M → AgentSpace n → ℝ) (x : AgentSpace n) :
    maxPotential Φ x = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Φ j x) := by rfl

theorem le_maxPotential {M : ℕ} [NeZero M] (Φ : Fin M → AgentSpace n → ℝ) (x : AgentSpace n)
    (j : Fin M) : Φ j x ≤ maxPotential Φ x :=
  Finset.le_sup' (fun k ↦ Φ k x) (Finset.mem_univ j)

theorem maxPotential_le_iff {M : ℕ} [NeZero M] {Φ : Fin M → AgentSpace n → ℝ} {x : AgentSpace n}
    {c : ℝ} : maxPotential Φ x ≤ c ↔ ∀ j : Fin M, Φ j x ≤ c := by
  rw [maxPotential_apply, Finset.sup'_le_iff]; simp

/-- Pointwise maximum of globally convex potentials is globally convex. -/
theorem convexOn_maxPotential {M : ℕ} [NeZero M] {Φ : Fin M → AgentSpace n → ℝ}
    (hΦ : ∀ j : Fin M, ConvexOn ℝ Set.univ (Φ j)) : ConvexOn ℝ Set.univ (maxPotential Φ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ maxPotential_le_iff.mpr fun j ↦ ?_⟩
  exact ((hΦ j).2 trivial trivial ha hb hab).trans
    (by simp only [smul_eq_mul]; gcongr <;> exact le_maxPotential Φ _ j)

/-- Joint epigraph constraint set `{(x, y) | ∀ j i, Φ j x ≤ y i}`. -/
def epigraphSharedSet {M : ℕ} (Φ : Fin M → AgentSpace n → ℝ) :
    Set (AgentSpace n × (Fin N → ℝ)) :=
  {xy | ∀ (j : Fin M) (i : Fin N), Φ j xy.1 ≤ xy.2 i}

theorem epigraphSharedSet_def {M : ℕ} (Φ : Fin M → AgentSpace n → ℝ) :
    epigraphSharedSet Φ = {xy | ∀ (j : Fin M) (i : Fin N), Φ j xy.1 ≤ xy.2 i} := by rfl

@[simp, grind =]
theorem mem_epigraphSharedSet_iff {M : ℕ} {Φ : Fin M → AgentSpace n → ℝ}
    {xy : AgentSpace n × (Fin N → ℝ)} :
    xy ∈ epigraphSharedSet Φ ↔ ∀ (j : Fin M) (i : Fin N), Φ j xy.1 ≤ xy.2 i := by rfl

/-- Joint convexity of `epigraphSharedSet Φ` when every `Φ j` is globally convex. -/
theorem convex_epigraphSharedSet {M : ℕ} {Φ : Fin M → AgentSpace n → ℝ}
    (hΦ : ∀ j : Fin M, ConvexOn ℝ Set.univ (Φ j)) : Convex ℝ (epigraphSharedSet Φ) := by
  intro xy₁ h₁ xy₂ h₂ a b ha hb hab j i
  calc Φ j (a • xy₁ + b • xy₂).1
      ≤ a • Φ j xy₁.1 + b • Φ j xy₂.1 := (hΦ j).2 trivial trivial ha hb hab
    _ ≤ a * xy₁.2 i + b * xy₂.2 i := by
        simp only [smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (h₁ j i) ha)
          (mul_le_mul_of_nonneg_left (h₂ j i) hb)

/-- Smooth base agent cost `ΨH x + ∑_{j ≠ i} ⟪x_i, S_{ij} x_j⟫ + ⟪r_i, x_i⟫ + φ_i(x_{-i})`. -/
def epigraphBaseCost (ΨH : AgentSpace n → ℝ)
    (S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (r : AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ) (i : Fin N) (x : AgentSpace n) : ℝ :=
  ΨH x + (∑ j ∈ Finset.univ.erase i, ⟪x i, (agentBlock S i j).toEuclideanLin (x j)⟫_ℝ) +
    ⟪r i, x i⟫_ℝ + φ i (otherVec x i)

theorem epigraphBaseCost_def (ΨH : AgentSpace n → ℝ)
    (S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (r : AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ) (i : Fin N) (x : AgentSpace n) :
    epigraphBaseCost ΨH S r φ i x =
      ΨH x + (∑ j ∈ Finset.univ.erase i, ⟪x i, (agentBlock S i j).toEuclideanLin (x j)⟫_ℝ) +
        ⟪r i, x i⟫_ℝ + φ i (otherVec x i) := by rfl

@[simp, grind =]
theorem epigraphBaseCost_apply (ΨH : AgentSpace n → ℝ)
    (S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (r : AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ) (i : Fin N) (x : AgentSpace n) :
    epigraphBaseCost ΨH S r φ i x =
      ΨH x + (∑ j ∈ Finset.univ.erase i, ⟪x i, (agentBlock S i j).toEuclideanLin (x j)⟫_ℝ) +
        ⟪r i, x i⟫_ℝ + φ i (otherVec x i) := by rfl

/-- Lifted smooth epigraph objective `y_i + epigraphBaseCost ΨH S r φ i x` for agent `i`. -/
def epigraphLiftedCost (ΨH : AgentSpace n → ℝ)
    (S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (r : AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ)
    (i : Fin N) (xy : AgentSpace n × (Fin N → ℝ)) : ℝ :=
  xy.2 i + ΨH xy.1 +
    (∑ j ∈ Finset.univ.erase i, ⟪xy.1 i, (agentBlock S i j).toEuclideanLin (xy.1 j)⟫_ℝ) +
    ⟪r i, xy.1 i⟫_ℝ + φ i (otherVec xy.1 i)

theorem epigraphLiftedCost_def (ΨH : AgentSpace n → ℝ)
    (S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (r : AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ)
    (i : Fin N) (xy : AgentSpace n × (Fin N → ℝ)) :
    epigraphLiftedCost ΨH S r φ i xy = xy.2 i + ΨH xy.1 +
      (∑ j ∈ Finset.univ.erase i, ⟪xy.1 i, (agentBlock S i j).toEuclideanLin (xy.1 j)⟫_ℝ) +
      ⟪r i, xy.1 i⟫_ℝ + φ i (otherVec xy.1 i) := by rfl

@[simp, grind =]
theorem epigraphLiftedCost_apply (ΨH : AgentSpace n → ℝ)
    (S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (r : AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ)
    (i : Fin N) (xy : AgentSpace n × (Fin N → ℝ)) :
    epigraphLiftedCost ΨH S r φ i xy = xy.2 i + ΨH xy.1 +
      (∑ j ∈ Finset.univ.erase i, ⟪xy.1 i, (agentBlock S i j).toEuclideanLin (xy.1 j)⟫_ℝ) +
      ⟪r i, xy.1 i⟫_ℝ + φ i (otherVec xy.1 i) := by rfl

theorem epigraphLiftedCost_eq_add_epigraphBaseCost (ΨH : AgentSpace n → ℝ)
    (S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (r : AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ)
    (i : Fin N) (xy : AgentSpace n × (Fin N → ℝ)) :
    epigraphLiftedCost ΨH S r φ i xy = xy.2 i + epigraphBaseCost ΨH S r φ i xy.1 := by
  rw [epigraphLiftedCost_apply, epigraphBaseCost_apply]; ring

/-- Lifted `ℓ²` Hilbert product space where each agent `i` controls `(x_i, y_i) ∈ ℝ^{n_i} × ℝ`. -/
abbrev LiftedAgentSpace {N : ℕ} (n : Fin N → ℕ) : Type :=
  PiLp 2 (fun i : Fin N ↦ WithLp 2 (EuclideanSpace ℝ (Fin (n i)) × ℝ))

/-- Underlying `(x, y)` profile extracted from a per-agent tuple `(x_i, y_i)`. -/
def epigraphProfile (z : ∀ i : Fin N, WithLp 2 (EuclideanSpace ℝ (Fin (n i)) × ℝ)) :
    AgentSpace n × (Fin N → ℝ) :=
  (WithLp.toLp 2 (fun i ↦ (z i).ofLp.1), fun i ↦ (z i).ofLp.2)

theorem epigraphProfile_def (z : ∀ i : Fin N, WithLp 2 (EuclideanSpace ℝ (Fin (n i)) × ℝ)) :
    epigraphProfile z = (WithLp.toLp 2 (fun i ↦ (z i).ofLp.1), fun i ↦ (z i).ofLp.2) := by rfl

@[simp, grind =]
theorem epigraphProfile_fst_apply
    (z : ∀ i : Fin N, WithLp 2 (EuclideanSpace ℝ (Fin (n i)) × ℝ)) (i : Fin N) :
    (epigraphProfile z).1 i = (z i).ofLp.1 := by rfl

@[simp, grind =]
theorem epigraphProfile_snd_apply
    (z : ∀ i : Fin N, WithLp 2 (EuclideanSpace ℝ (Fin (n i)) × ℝ)) (i : Fin N) :
    (epigraphProfile z).2 i = (z i).ofLp.2 := by rfl

/-- Pseudogradient of the lifted epigraph game on `LiftedAgentSpace n`. -/
def epigraphLiftedPseudoGradient (ΨH : AgentSpace n → ℝ)
    (S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (r : AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ)
    (z : LiftedAgentSpace n) : LiftedAgentSpace n :=
  GameTheory.costPseudoGradient (fun i w ↦ epigraphLiftedCost ΨH S r φ i (epigraphProfile w)) z

theorem epigraphLiftedPseudoGradient_def (ΨH : AgentSpace n → ℝ)
    (S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (r : AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ) (z : LiftedAgentSpace n) :
    epigraphLiftedPseudoGradient ΨH S r φ z = GameTheory.costPseudoGradient
      (fun i w ↦ epigraphLiftedCost ΨH S r φ i (epigraphProfile w)) z := by rfl

/-- Explicit block formula for `epigraphLiftedPseudoGradient`. -/
theorem epigraphLiftedPseudoGradient_apply {ΨH : AgentSpace n → ℝ}
    (S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (r : AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ) {z : LiftedAgentSpace n}
    (hΨH : DifferentiableAt ℝ ΨH (epigraphProfile z.ofLp).1) (i : Fin N) :
    epigraphLiftedPseudoGradient ΨH S r φ z i =
      WithLp.toLp 2 (gradient ΨH (epigraphProfile z.ofLp).1 i +
        agentMatCLM (offDiagMatrix S) (epigraphProfile z.ofLp).1 i + r i, (1 : ℝ)) := by
  rw [epigraphLiftedPseudoGradient_def, GameTheory.costPseudoGradient_apply]
  let x : AgentSpace n := (epigraphProfile z.ofLp).1
  let w : EuclideanSpace ℝ (Fin (n i)) := agentMatCLM (offDiagMatrix S) x i
  let fBase : EuclideanSpace ℝ (Fin (n i)) → ℝ :=
    fun xi ↦ ΨH (agentUpdate x i xi) + ⟪xi, w⟫_ℝ + ⟪r i, xi⟫_ℝ + φ i (otherVec x i)
  have hfun : (fun u : WithLp 2 (EuclideanSpace ℝ (Fin (n i)) × ℝ) ↦
      epigraphLiftedCost ΨH S r φ i (epigraphProfile (Function.update z.ofLp i u))) =
      fun u ↦ u.ofLp.2 + fBase u.ofLp.1 := by
    funext u
    have hprof : (epigraphProfile (Function.update z.ofLp i u)).1 = agentUpdate x i u.ofLp.1 := by
      apply WithLp.ofLp_injective 2; funext k
      rcases eq_or_ne k i with rfl | hne <;> simp [epigraphProfile, x, *]
    rw [epigraphLiftedCost_eq_add_epigraphBaseCost, epigraphProfile_snd_apply,
      Function.update_self, hprof, epigraphBaseCost_apply, agentUpdate_apply_self,
      otherVec_agentUpdate_self]
    have hsum : (∑ j ∈ Finset.univ.erase i,
        ⟪u.ofLp.1, (agentBlock S i j).toEuclideanLin (agentUpdate x i u.ofLp.1 j)⟫_ℝ) =
        ⟪u.ofLp.1, w⟫_ℝ := by
      refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
        ((inner_sum (Finset.univ.erase i) (fun j ↦ (agentBlock S i j).toEuclideanLin (x j))
          u.ofLp.1).symm.trans (by rw [← agentMatCLM_offDiagMatrix_apply]))
      rw [agentUpdate_apply_ne x (Finset.ne_of_mem_erase hj) u.ofLp.1]
    rw [hsum]
  rw [hfun]
  let g_i : EuclideanSpace ℝ (Fin (n i)) := gradient ΨH x i + w + r i
  have hfBase : HasGradientAt fBase g_i (z i).ofLp.1 := by
    have hxi : x i = (z i).ofLp.1 := epigraphProfile_fst_apply z.ofLp i
    have hΨ_g : HasGradientAt (fun xi ↦ ΨH (agentUpdate x i xi))
        (gradient ΨH x i) (z i).ofLp.1 := by
      rw [← hxi]
      simpa only [agentUpdate_self] using
        hasGradientAt_agentUpdate (Φ := ΨH) (x := x) (i := i) (y := x i)
          (by simpa only [agentUpdate_self] using hΨH)
    exact hasGradientAt_add_const (hasGradientAt_fun_add (hasGradientAt_fun_add hΨ_g
      (hasGradientAt_inner_const_right w (z i).ofLp.1))
      (hasGradientAt_inner_const_left (r i) (z i).ofLp.1)) (φ i (otherVec x i))
  let π₁ : WithLp 2 (EuclideanSpace ℝ (Fin (n i)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n i)) :=
    (ContinuousLinearMap.fst ℝ _ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ ℝ).toContinuousLinearMap
  let π₂ : WithLp 2 (EuclideanSpace ℝ (Fin (n i)) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ ℝ).toContinuousLinearMap
  have hcomp := π₂.hasFDerivAt.add
    ((hasGradientAt_iff_hasFDerivAt.mp hfBase).comp (z i) π₁.hasFDerivAt)
  have hgrad : HasGradientAt (fun u : WithLp 2 (EuclideanSpace ℝ (Fin (n i)) × ℝ) ↦
      u.ofLp.2 + fBase u.ofLp.1) (WithLp.toLp 2 (g_i, (1 : ℝ))) (z i) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, add_apply,
      ContinuousLinearMap.comp_apply, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial,
      π₁, π₂]
    change v.ofLp.2 + ⟪g_i, v.ofLp.1⟫_ℝ = ⟪g_i, v.ofLp.1⟫_ℝ + v.ofLp.2 * 1; ring
  exact hgrad.gradient

/-- Global `0`-monotonicity of `epigraphLiftedPseudoGradient` on `LiftedAgentSpace n`. -/
theorem isStronglyMonotoneOperatorOn_epigraphLiftedPseudoGradient {ΨH : AgentSpace n → ℝ}
    {S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ} (r : AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ)
    (hΨH_diff : Differentiable ℝ ΨH) (hΨH_conv : ConvexOn ℝ Set.univ ΨH) (hS_skew : Sᵀ = -S) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ 0
      (epigraphLiftedPseudoGradient ΨH S r φ) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]; intro z₁ _ z₂ _
  let x₁ : AgentSpace n := (epigraphProfile z₁.ofLp).1
  let x₂ : AgentSpace n := (epigraphProfile z₂.ofLp).1
  have hinner : ⟪epigraphLiftedPseudoGradient ΨH S r φ z₁ -
      epigraphLiftedPseudoGradient ΨH S r φ z₂, z₁ - z₂⟫_ℝ =
      ⟪(gradient ΨH x₁ - gradient ΨH x₂) + agentMatCLM (offDiagMatrix S) (x₁ - x₂),
        x₁ - x₂⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.sub_apply, PiLp.sub_apply, epigraphLiftedPseudoGradient_apply S r φ (hΨH_diff x₁) i,
      epigraphLiftedPseudoGradient_apply S r φ (hΨH_diff x₂) i, WithLp.prod_inner_apply]
    have hfst : ((WithLp.toLp 2 (gradient ΨH x₁ i + agentMatCLM (offDiagMatrix S) x₁ i + r i,
        (1 : ℝ)) - WithLp.toLp 2 (gradient ΨH x₂ i + agentMatCLM (offDiagMatrix S) x₂ i + r i,
        (1 : ℝ))).ofLp).1 =
        ((gradient ΨH x₁ - gradient ΨH x₂) + agentMatCLM (offDiagMatrix S) (x₁ - x₂)) i := by
      change (gradient ΨH x₁ i + agentMatCLM (offDiagMatrix S) x₁ i + r i) -
          (gradient ΨH x₂ i + agentMatCLM (offDiagMatrix S) x₂ i + r i) = _
      rw [map_sub]; simp only [PiLp.add_apply, PiLp.sub_apply]; abel
    have hsnd : ((WithLp.toLp 2 (gradient ΨH x₁ i + agentMatCLM (offDiagMatrix S) x₁ i + r i,
        (1 : ℝ)) - WithLp.toLp 2 (gradient ΨH x₂ i + agentMatCLM (offDiagMatrix S) x₂ i + r i,
        (1 : ℝ))).ofLp).2 = 0 := sub_self (1 : ℝ)
    rw [hfst, hsnd, inner_zero_left, add_zero]; rfl
  have hskew := (isSkewSymmetricOp_agentMatCLM_iff _).mpr (offDiagMatrix_transpose_eq_neg hS_skew)
  rw [zero_mul, hinner, inner_add_left, hskew.inner_self_eq_zero, add_zero]
  exact (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun x _ ↦ (hΨH_diff x).hasGradientAt)).mp hΨH_conv x₂ trivial x₁ trivial

/-- Coupled epigraph GNE where each agent `i` enforces `∀ j, Φ j x ≤ y_i`. -/
def IsEpigraphCoupledGNE {M : ℕ} (Φ : Fin M → AgentSpace n → ℝ) (ΨH : AgentSpace n → ℝ)
    (S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (r : AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ)
    (xyStar : AgentSpace n × (Fin N → ℝ)) : Prop :=
  xyStar ∈ epigraphSharedSet Φ ∧ ∀ (i : Fin N) (xi : EuclideanSpace ℝ (Fin (n i))) (yi : ℝ),
    (∀ j : Fin M, Φ j (agentUpdate xyStar.1 i xi) ≤ yi) →
      epigraphLiftedCost ΨH S r φ i xyStar ≤
        epigraphLiftedCost ΨH S r φ i (agentUpdate xyStar.1 i xi, Function.update xyStar.2 i yi)

theorem isEpigraphCoupledGNE_def {M : ℕ} (Φ : Fin M → AgentSpace n → ℝ) (ΨH : AgentSpace n → ℝ)
    (S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (r : AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ)
    (xyStar : AgentSpace n × (Fin N → ℝ)) :
    IsEpigraphCoupledGNE Φ ΨH S r φ xyStar = (xyStar ∈ epigraphSharedSet Φ ∧
      ∀ (i : Fin N) (xi : EuclideanSpace ℝ (Fin (n i))) (yi : ℝ),
        (∀ j : Fin M, Φ j (agentUpdate xyStar.1 i xi) ≤ yi) →
          epigraphLiftedCost ΨH S r φ i xyStar ≤ epigraphLiftedCost ΨH S r φ i
            (agentUpdate xyStar.1 i xi, Function.update xyStar.2 i yi)) := by rfl

@[simp, grind =]
theorem isEpigraphCoupledGNE_iff {M : ℕ} {Φ : Fin M → AgentSpace n → ℝ} {ΨH : AgentSpace n → ℝ}
    {S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ} {r : AgentSpace n}
    {φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ}
    {xyStar : AgentSpace n × (Fin N → ℝ)} :
    IsEpigraphCoupledGNE Φ ΨH S r φ xyStar ↔ xyStar ∈ epigraphSharedSet Φ ∧
      ∀ (i : Fin N) (xi : EuclideanSpace ℝ (Fin (n i))) (yi : ℝ),
        (∀ j : Fin M, Φ j (agentUpdate xyStar.1 i xi) ≤ yi) →
          epigraphLiftedCost ΨH S r φ i xyStar ≤ epigraphLiftedCost ΨH S r φ i
            (agentUpdate xyStar.1 i xi, Function.update xyStar.2 i yi) := by rfl

/-- Exact equilibrium equivalence for coupled epigraph GNEs. -/
theorem isEpigraphCoupledGNE_iff_isUnconstrainedNE_and_eq_maxPotential
    {M m : ℕ} [NeZero M] (Φ : Fin M → AgentSpace n → ℝ) (ΨH : AgentSpace n → ℝ)
    (S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (r : AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (xStar : AgentSpace n) (yStar : Fin N → ℝ) :
    IsEpigraphCoupledGNE Φ ΨH S r φ (xStar, yStar) ↔
      IsUnconstrainedNE (fun i x _ ↦ maxPotential Φ x + epigraphBaseCost ΨH S r φ i x) p xStar ∧
        ∀ i : Fin N, yStar i = maxPotential Φ xStar := by
  rw [isEpigraphCoupledGNE_iff, isUnconstrainedNE_iff]
  constructor
  · rintro ⟨hmem, hopt⟩
    have hy_eq : ∀ i : Fin N, yStar i = maxPotential Φ xStar := by
      intro i; refine le_antisymm ?_ (maxPotential_le_iff.mpr fun j ↦ hmem j i)
      have hle := hopt i (xStar i) (maxPotential Φ xStar) fun j ↦ by
        dsimp only; rw [agentUpdate_self]; exact le_maxPotential Φ xStar j
      rw [epigraphLiftedCost_eq_add_epigraphBaseCost, epigraphLiftedCost_eq_add_epigraphBaseCost]
        at hle
      dsimp only at hle; rw [agentUpdate_self, Function.update_self] at hle; linarith
    refine ⟨fun i xi ↦ ?_, hy_eq⟩
    have hle := hopt i xi (maxPotential Φ (agentUpdate xStar i xi))
      fun j ↦ le_maxPotential Φ (agentUpdate xStar i xi) j
    rw [epigraphLiftedCost_eq_add_epigraphBaseCost, epigraphLiftedCost_eq_add_epigraphBaseCost]
      at hle
    dsimp only at hle; rw [Function.update_self, hy_eq i] at hle; exact hle
  · rintro ⟨hne, hy_eq⟩
    refine ⟨fun j i ↦ by dsimp only; rw [hy_eq i]; exact le_maxPotential Φ xStar j,
      fun i xi yi hfeas ↦ ?_⟩
    rw [epigraphLiftedCost_eq_add_epigraphBaseCost, epigraphLiftedCost_eq_add_epigraphBaseCost]
    dsimp only; rw [Function.update_self, hy_eq i]
    linarith [hne i xi, maxPotential_le_iff.mpr hfeas]

/-- Rosen shared-constraint GNE of `epigraphLiftedCost` over `epigraphSharedSet Φ`. -/
def IsEpigraphSharedGNE {M : ℕ} (Φ : Fin M → AgentSpace n → ℝ) (ΨH : AgentSpace n → ℝ)
    (S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (r : AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ)
    (xyStar : AgentSpace n × (Fin N → ℝ)) : Prop :=
  xyStar ∈ epigraphSharedSet Φ ∧ ∀ (i : Fin N) (xi : EuclideanSpace ℝ (Fin (n i))) (yi : ℝ),
    (agentUpdate xyStar.1 i xi, Function.update xyStar.2 i yi) ∈ epigraphSharedSet Φ →
      epigraphLiftedCost ΨH S r φ i xyStar ≤
        epigraphLiftedCost ΨH S r φ i (agentUpdate xyStar.1 i xi, Function.update xyStar.2 i yi)

theorem isEpigraphSharedGNE_def {M : ℕ} (Φ : Fin M → AgentSpace n → ℝ) (ΨH : AgentSpace n → ℝ)
    (S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (r : AgentSpace n)
    (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ)
    (xyStar : AgentSpace n × (Fin N → ℝ)) :
    IsEpigraphSharedGNE Φ ΨH S r φ xyStar = (xyStar ∈ epigraphSharedSet Φ ∧
      ∀ (i : Fin N) (xi : EuclideanSpace ℝ (Fin (n i))) (yi : ℝ),
        (agentUpdate xyStar.1 i xi, Function.update xyStar.2 i yi) ∈ epigraphSharedSet Φ →
          epigraphLiftedCost ΨH S r φ i xyStar ≤ epigraphLiftedCost ΨH S r φ i
            (agentUpdate xyStar.1 i xi, Function.update xyStar.2 i yi)) := by rfl

@[simp, grind =]
theorem isEpigraphSharedGNE_iff {M : ℕ} {Φ : Fin M → AgentSpace n → ℝ} {ΨH : AgentSpace n → ℝ}
    {S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ} {r : AgentSpace n}
    {φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ}
    {xyStar : AgentSpace n × (Fin N → ℝ)} :
    IsEpigraphSharedGNE Φ ΨH S r φ xyStar ↔ xyStar ∈ epigraphSharedSet Φ ∧
      ∀ (i : Fin N) (xi : EuclideanSpace ℝ (Fin (n i))) (yi : ℝ),
        (agentUpdate xyStar.1 i xi, Function.update xyStar.2 i yi) ∈ epigraphSharedSet Φ →
          epigraphLiftedCost ΨH S r φ i xyStar ≤ epigraphLiftedCost ΨH S r φ i
            (agentUpdate xyStar.1 i xi, Function.update xyStar.2 i yi) := by rfl

/-- Slack tightness `yStar i = maxPotential Φ xStar` at any Rosen shared-constraint GNE. -/
theorem eq_maxPotential_of_isEpigraphSharedGNE {M : ℕ} [NeZero M]
    {Φ : Fin M → AgentSpace n → ℝ} {ΨH : AgentSpace n → ℝ}
    {S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ} {r : AgentSpace n}
    {φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ}
    {xStar : AgentSpace n} {yStar : Fin N → ℝ}
    (hgne : IsEpigraphSharedGNE Φ ΨH S r φ (xStar, yStar)) (i : Fin N) :
    yStar i = maxPotential Φ xStar := by
  rcases hgne with ⟨hmem, hopt⟩
  refine le_antisymm ?_ (maxPotential_le_iff.mpr fun j ↦ hmem j i)
  have hfeas : (agentUpdate xStar i (xStar i), Function.update yStar i (maxPotential Φ xStar)) ∈
      epigraphSharedSet Φ := by
    intro j k; dsimp only; rw [agentUpdate_self]
    rcases eq_or_ne k i with rfl | hne
    · rw [Function.update_self]; exact le_maxPotential Φ xStar j
    · rw [Function.update_of_ne hne]; exact hmem j k
  have hle := hopt i (xStar i) (maxPotential Φ xStar) hfeas
  rw [epigraphLiftedCost_eq_add_epigraphBaseCost, epigraphLiftedCost_eq_add_epigraphBaseCost]
    at hle
  dsimp only at hle; rw [agentUpdate_self, Function.update_self] at hle; linarith

/-- Every unconstrained NE of `maxPotential Φ + epigraphBaseCost` lifts to a Rosen
shared-constraint GNE on `epigraphSharedSet Φ`. -/
theorem isEpigraphSharedGNE_of_isUnconstrainedNE {M m : ℕ} [NeZero M]
    {Φ : Fin M → AgentSpace n → ℝ} {ΨH : AgentSpace n → ℝ}
    {S : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ} {r : AgentSpace n}
    {φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {xStar : AgentSpace n}
    (hne : IsUnconstrainedNE (fun i x _ ↦ maxPotential Φ x + epigraphBaseCost ΨH S r φ i x) p
      xStar) :
    IsEpigraphSharedGNE Φ ΨH S r φ (xStar, fun _ ↦ maxPotential Φ xStar) := by
  have hc := (isEpigraphCoupledGNE_iff_isUnconstrainedNE_and_eq_maxPotential
    Φ ΨH S r φ p xStar (fun _ ↦ maxPotential Φ xStar)).mpr ⟨hne, fun _ ↦ rfl⟩
  exact ⟨hc.1, fun i xi yi hmem ↦ hc.2 i xi yi fun j ↦ by simpa using hmem j i⟩

/-- Two-agent counterexample showing that Rosen's shared-constraint GNE on `epigraphSharedSet Φ`
admits spurious equilibria when `N = 2` and `Φ` couples agents' decisions. -/
theorem epigraphSharedGNE_not_isUnconstrainedNE_counterexample :
    ∃ (Φ : Fin 1 → AgentSpace (fun _ : Fin 2 ↦ 1) → ℝ) (r : AgentSpace (fun _ : Fin 2 ↦ 1)),
      (∀ j : Fin 1, ContDiff ℝ ∞ (Φ j) ∧ ConvexOn ℝ Set.univ (Φ j)) ∧
      IsEpigraphSharedGNE Φ (fun _ ↦ 0) 0 r (fun _ _ ↦ 0) (0, fun _ ↦ 0) ∧
      ∀ xStar : AgentSpace (fun _ : Fin 2 ↦ 1),
        ¬ IsUnconstrainedNE
          (fun i x (_ : EuclideanSpace ℝ (Fin 0)) ↦
            maxPotential Φ x + epigraphBaseCost (fun _ ↦ 0) 0 r (fun _ _ ↦ 0) i x) 0 xStar := by
  let z0 : Fin 1 := 0
  let Φ : Fin 1 → AgentSpace (fun _ : Fin 2 ↦ 1) → ℝ :=
    fun _ x ↦ agentCoordCLM (n := fun _ : Fin 2 ↦ 1) 0 z0 x +
      agentCoordCLM (n := fun _ : Fin 2 ↦ 1) 1 z0 x
  let r : AgentSpace (fun _ : Fin 2 ↦ 1) := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (-2 : ℝ)
  have hr_in : ∀ (i : Fin 2) (u : EuclideanSpace ℝ (Fin 1)),
      ⟪r i, u⟫_ℝ = (-2 : ℝ) * u z0 := by
    intro i u; fin_cases i <;>
      { change ⟪WithLp.toLp 2 fun _ : Fin 1 ↦ (-2 : ℝ), u⟫_ℝ = (-2 : ℝ) * u z0
        rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          RCLike.inner_apply, conj_trivial]; ring }
  refine ⟨Φ, r, fun _ ↦ ⟨(agentCoordCLM (n := fun _ : Fin 2 ↦ 1) 0 z0).contDiff.add
      (agentCoordCLM (n := fun _ : Fin 2 ↦ 1) 1 z0).contDiff, ?_⟩, ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [Φ, map_add, map_smul, smul_eq_mul]; linarith
  · rw [isEpigraphSharedGNE_iff]
    refine ⟨fun _ _ ↦ by simp [Φ], fun i xi yi hmem ↦ ?_⟩
    have hlhs : epigraphLiftedCost (fun _ ↦ 0) 0 r (fun _ _ ↦ 0) i (0, fun _ ↦ 0) = 0 := by
      simp [epigraphLiftedCost_apply]
    have hrhs : epigraphLiftedCost (fun _ ↦ 0) 0 r (fun _ _ ↦ 0) i
        (agentUpdate 0 i xi, Function.update (fun _ : Fin 2 ↦ (0 : ℝ)) i yi) =
        yi + (-2 : ℝ) * xi z0 := by simp [epigraphLiftedCost_apply, hr_in i xi]
    rw [hlhs, hrhs]
    fin_cases i
    · have h0 := hmem 0 0; have h1 := hmem 0 1
      simp [Φ, agentCoordCLM] at h0 h1; linarith
    · have h0 := hmem 0 0; have h1 := hmem 0 1
      simp [Φ, agentCoordCLM] at h0 h1; linarith
  · intro xStar hne
    rw [isUnconstrainedNE_iff] at hne
    let dev : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ xStar 0 z0 + 1
    have hdev := hne 0 dev
    have hmax : ∀ z : AgentSpace (fun _ : Fin 2 ↦ 1), maxPotential Φ z = z 0 z0 + z 1 z0 := fun z ↦
      le_antisymm (maxPotential_le_iff.mpr fun _ ↦ le_rfl) (le_maxPotential Φ z 0)
    simp only [hmax, epigraphBaseCost_apply, agentBlock_zero, map_zero, LinearMap.zero_apply,
      inner_zero_right, Finset.sum_const_zero, add_zero, zero_add] at hdev
    have hu1 : agentUpdate xStar 0 dev 1 = xStar 1 :=
      agentUpdate_apply_ne xStar (by decide) dev
    rw [hr_in 0 (xStar 0), agentUpdate_apply_self, hr_in 0 dev, hu1] at hdev
    change (xStar 0 z0 + xStar 1 z0) + (-2 : ℝ) * xStar 0 z0 ≤
      ((xStar 0 z0 + 1) + xStar 1 z0) + (-2 : ℝ) * (xStar 0 z0 + 1) at hdev
    linarith

end NonsmoothEpigraph

/-! ### 5. Non-Necessity of Splitting and Parametric Trigonometric Counterexample -/

section TrigCounterexample

/-- Parametric two-player scalar-decision monotone game counterexample:
`J_1(x, p) = (1/2)(x_1 - p_1)^2 + (x_1 - p_1) sin(x_2 - p_2)` and
`J_2(x, p) = (1/2)(x_2 - p_2)^2 - (x_2 - p_2) sin(x_1 - p_1)`. -/
def parametricTrigCounterexampleCost (i : Fin 2) (x : AgentSpace (fun _ : Fin 2 ↦ 1))
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then
    (1 / 2 : ℝ) * (x 0 (0 : Fin 1) - p 0) ^ 2 +
      (x 0 (0 : Fin 1) - p 0) * Real.sin (x 1 (0 : Fin 1) - p 1)
  else
    (1 / 2 : ℝ) * (x 1 (0 : Fin 1) - p 1) ^ 2 -
      (x 1 (0 : Fin 1) - p 1) * Real.sin (x 0 (0 : Fin 1) - p 0)

theorem parametricTrigCounterexampleCost_def (i : Fin 2) (x : AgentSpace (fun _ : Fin 2 ↦ 1))
    (p : EuclideanSpace ℝ (Fin 2)) :
    parametricTrigCounterexampleCost i x p =
      if i = 0 then
        (1 / 2 : ℝ) * (x 0 (0 : Fin 1) - p 0) ^ 2 +
          (x 0 (0 : Fin 1) - p 0) * Real.sin (x 1 (0 : Fin 1) - p 1)
      else
        (1 / 2 : ℝ) * (x 1 (0 : Fin 1) - p 1) ^ 2 -
          (x 1 (0 : Fin 1) - p 1) * Real.sin (x 0 (0 : Fin 1) - p 0) := by rfl

@[simp, grind =]
theorem parametricTrigCounterexampleCost_apply (i : Fin 2) (x : AgentSpace (fun _ : Fin 2 ↦ 1))
    (p : EuclideanSpace ℝ (Fin 2)) :
    parametricTrigCounterexampleCost i x p =
      if i = 0 then
        (1 / 2 : ℝ) * (x 0 (0 : Fin 1) - p 0) ^ 2 +
          (x 0 (0 : Fin 1) - p 0) * Real.sin (x 1 (0 : Fin 1) - p 1)
      else
        (1 / 2 : ℝ) * (x 1 (0 : Fin 1) - p 1) ^ 2 -
          (x 1 (0 : Fin 1) - p 1) * Real.sin (x 0 (0 : Fin 1) - p 0) := by rfl

/-- Arbitrary-order `C^k` smoothness of `parametricTrigCounterexampleCost` in `x`. -/
theorem contDiff_parametricTrigCounterexampleCost {k : WithTop ℕ∞} (i : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ k (fun x ↦ parametricTrigCounterexampleCost i x p) := by
  let L₀ : AgentSpace (fun _ : Fin 2 ↦ 1) →L[ℝ] ℝ :=
    agentCoordCLM (n := fun _ : Fin 2 ↦ 1) 0 (0 : Fin 1)
  let L₁ : AgentSpace (fun _ : Fin 2 ↦ 1) →L[ℝ] ℝ :=
    agentCoordCLM (n := fun _ : Fin 2 ↦ 1) 1 (0 : Fin 1)
  fin_cases i
  · change ContDiff ℝ k (fun x ↦
      (1 / 2 : ℝ) * (L₀ x - p 0) ^ 2 + (L₀ x - p 0) * Real.sin (L₁ x - p 1))
    exact (contDiff_const.mul ((L₀.contDiff.sub contDiff_const).pow 2)).add
      ((L₀.contDiff.sub contDiff_const).mul
        (Real.contDiff_sin.comp (L₁.contDiff.sub contDiff_const)))
  · change ContDiff ℝ k (fun x ↦
      (1 / 2 : ℝ) * (L₁ x - p 1) ^ 2 - (L₁ x - p 1) * Real.sin (L₀ x - p 0))
    exact (contDiff_const.mul ((L₁.contDiff.sub contDiff_const).pow 2)).sub
      ((L₁.contDiff.sub contDiff_const).mul
        (Real.contDiff_sin.comp (L₀.contDiff.sub contDiff_const)))

private lemma strongConvexOn_fin1_quad_lin (a b : ℝ) :
    StrongConvexOn Set.univ 1
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0 - a) ^ 2 + (y 0 - a) * b) := by
  rw [strongConvexOn_iff_convex]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * (y 0 - a) ^ 2 + (y 0 - a) * b - (1 : ℝ) / 2 * ‖y‖ ^ 2) =
      fun y ↦ (-a + b) * y 0 + ((1 / 2 : ℝ) * a ^ 2 - a * b) := by
    funext y
    rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs]; ring
  rw [hfun]; refine ⟨convex_univ, fun u _ v _ t s _ _ hts ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith [show (1 : ℝ) * ((1 / 2 : ℝ) * a ^ 2 - a * b) =
    (t + s) * ((1 / 2 : ℝ) * a ^ 2 - a * b) by rw [hts]]

/-- Each player's cost in `parametricTrigCounterexampleCost` is `1`-strongly convex in that
player's own scalar decision variable. -/
theorem strongConvexOn_agent_parametricTrigCounterexampleCost (i : Fin 2)
    (x : AgentSpace (fun _ : Fin 2 ↦ 1)) (p : EuclideanSpace ℝ (Fin 2)) :
    StrongConvexOn Set.univ 1
      (fun y ↦ parametricTrigCounterexampleCost i (agentUpdate x i y) p) := by
  fin_cases i
  · have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦
        parametricTrigCounterexampleCost 0 (agentUpdate x 0 y) p) =
        fun y ↦ (1 / 2 : ℝ) * (y 0 - p 0) ^ 2 +
          (y 0 - p 0) * Real.sin (x 1 (0 : Fin 1) - p 1) := by funext y; simp
    exact hfun ▸ strongConvexOn_fin1_quad_lin (p 0) (Real.sin (x 1 (0 : Fin 1) - p 1))
  · have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦
        parametricTrigCounterexampleCost 1 (agentUpdate x 1 y) p) =
        fun y ↦ (1 / 2 : ℝ) * (y 0 - p 1) ^ 2 +
          (y 0 - p 1) * (-Real.sin (x 0 (0 : Fin 1) - p 0)) := by funext y; simp; ring
    exact hfun ▸ strongConvexOn_fin1_quad_lin (p 1) (-Real.sin (x 0 (0 : Fin 1) - p 0))

private lemma hasGradientAt_fin1_quad_lin (a b : ℝ) (y₀ : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * (y 0 - a) ^ 2 + (y 0 - a) * b)
      (WithLp.toLp 2 fun _ ↦ (y₀ 0 - a) + b) y₀ := by
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hd_sub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 - a) π₀ y₀ :=
    π₀.hasFDerivAt.sub_const a
  have hd_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - a) ^ 2)
      ((2 * (y₀ 0 - a)) • π₀) y₀ := by
    refine (hd_sub.pow 2).congr_fderiv ?_
    ext v; simp only [Nat.add_one_sub_one, pow_one, smul_apply, smul_eq_mul, nsmul_eq_mul]; ring
  have hd_all : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * (y 0 - a) ^ 2 + (y 0 - a) * b) (((y₀ 0 - a) + b) • π₀) y₀ := by
    refine ((hd_sq.const_mul (1 / 2 : ℝ)).add (hd_sub.mul_const b)).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hd_all.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul, π₀,
    EuclideanSpace.proj, PiLp.proj_apply]
  rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    RCLike.inner_apply, conj_trivial]
  change (y₀ 0 - a + b) * v 0 = v 0 * (y₀ 0 - a + b); ring

/-- First component of `pseudoGradient parametricTrigCounterexampleCost x p`. -/
theorem pseudoGradient_parametricTrigCounterexampleCost_zero
    (x : AgentSpace (fun _ : Fin 2 ↦ 1)) (p : EuclideanSpace ℝ (Fin 2)) :
    pseudoGradient parametricTrigCounterexampleCost x p 0 (0 : Fin 1) =
      (x 0 (0 : Fin 1) - p 0) + Real.sin (x 1 (0 : Fin 1) - p 1) := by
  rw [pseudoGradient_apply]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      parametricTrigCounterexampleCost 0 (agentUpdate x 0 y) p) =
      fun y ↦ (1 / 2 : ℝ) * (y 0 - p 0) ^ 2 + (y 0 - p 0) * Real.sin (x 1 (0 : Fin 1) - p 1) := by
    funext y; simp
  rw [hfun, (hasGradientAt_fin1_quad_lin (p 0) (Real.sin (x 1 (0 : Fin 1) - p 1)) (x 0)).gradient]

/-- Second component of `pseudoGradient parametricTrigCounterexampleCost x p`. -/
theorem pseudoGradient_parametricTrigCounterexampleCost_one
    (x : AgentSpace (fun _ : Fin 2 ↦ 1)) (p : EuclideanSpace ℝ (Fin 2)) :
    pseudoGradient parametricTrigCounterexampleCost x p 1 (0 : Fin 1) =
      (x 1 (0 : Fin 1) - p 1) - Real.sin (x 0 (0 : Fin 1) - p 0) := by
  rw [pseudoGradient_apply]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      parametricTrigCounterexampleCost 1 (agentUpdate x 1 y) p) =
      fun y ↦ (1 / 2 : ℝ) * (y 0 - p 1) ^ 2 +
        (y 0 - p 1) * (-Real.sin (x 0 (0 : Fin 1) - p 0)) := by funext y; simp; ring
  rw [hfun, (hasGradientAt_fin1_quad_lin (p 1) (-Real.sin (x 0 (0 : Fin 1) - p 0)) (x 1)).gradient]
  change (x 1 (0 : Fin 1) - p 1) + (-Real.sin (x 0 (0 : Fin 1) - p 0)) = _; ring

private def trigJacobianBlocks (x : AgentSpace (fun _ : Fin 2 ↦ 1))
    (p : EuclideanSpace ℝ (Fin 2)) : (i j : Fin 2) → Matrix (Fin 1) (Fin 1) ℝ :=
  fun i j ↦ Matrix.of fun _ _ ↦
    if i = 0 then (if j = 0 then 1 else Real.cos (x 1 (0 : Fin 1) - p 1))
    else (if j = 0 then -Real.cos (x 0 (0 : Fin 1) - p 0) else 1)

private lemma toEuclideanLin_fin1_apply (B : Matrix (Fin 1) (Fin 1) ℝ)
    (v : EuclideanSpace ℝ (Fin 1)) : B.toEuclideanLin v 0 = B 0 0 * v 0 := by
  change (B *ᵥ v.ofLp) 0 = B 0 0 * v 0; simp [Matrix.mulVec, dotProduct]

private lemma hasFDerivAt_pseudoGradient_parametricTrigCounterexampleCost
    (x : AgentSpace (fun _ : Fin 2 ↦ 1)) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y ↦ pseudoGradient parametricTrigCounterexampleCost y p)
      (agentMatCLM (n := fun _ : Fin 2 ↦ 1) (matrixOfBlocks (trigJacobianBlocks x p))) x := by
  let L₀ : AgentSpace (fun _ : Fin 2 ↦ 1) →L[ℝ] ℝ :=
    agentCoordCLM (n := fun _ : Fin 2 ↦ 1) 0 (0 : Fin 1)
  let L₁ : AgentSpace (fun _ : Fin 2 ↦ 1) →L[ℝ] ℝ :=
    agentCoordCLM (n := fun _ : Fin 2 ↦ 1) 1 (0 : Fin 1)
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))
  let ι₀ : ℝ →L[ℝ] AgentSpace (fun _ : Fin 2 ↦ 1) :=
    (agentSingleCLM (n := fun _ : Fin 2 ↦ 1) 0).comp e
  let ι₁ : ℝ →L[ℝ] AgentSpace (fun _ : Fin 2 ↦ 1) :=
    (agentSingleCLM (n := fun _ : Fin 2 ↦ 1) 1).comp e
  have hfun : (fun y ↦ pseudoGradient parametricTrigCounterexampleCost y p) =
      fun y ↦ ι₀ ((L₀ y - p 0) + Real.sin (L₁ y - p 1)) +
        ι₁ ((L₁ y - p 1) - Real.sin (L₀ y - p 0)) := by
    funext y; apply WithLp.ofLp_injective 2; funext i
    apply WithLp.ofLp_injective 2; funext c; fin_cases i <;> fin_cases c
    · change pseudoGradient parametricTrigCounterexampleCost y p 0 0 = _
      rw [pseudoGradient_parametricTrigCounterexampleCost_zero]
      simp [ι₀, ι₁, e, L₀, L₁, agentCoordCLM]
    · change pseudoGradient parametricTrigCounterexampleCost y p 1 0 = _
      rw [pseudoGradient_parametricTrigCounterexampleCost_one]
      simp [ι₀, ι₁, e, L₀, L₁, agentCoordCLM]
  have hd0 := ι₀.hasFDerivAt.comp x ((L₀.hasFDerivAt.sub_const (p 0)).add
    ((Real.hasDerivAt_sin (L₁ x - p 1)).comp_hasFDerivAt x (L₁.hasFDerivAt.sub_const (p 1))))
  have hd1 := ι₁.hasFDerivAt.comp x ((L₁.hasFDerivAt.sub_const (p 1)).sub
    ((Real.hasDerivAt_sin (L₀ x - p 0)).comp_hasFDerivAt x (L₀.hasFDerivAt.sub_const (p 0))))
  rw [hfun]
  refine (hd0.add hd1).congr_fderiv ?_
  ext v i c; fin_cases i <;> fin_cases c
  · change _ = agentMatCLM (n := fun _ : Fin 2 ↦ 1) (matrixOfBlocks (trigJacobianBlocks x p)) v 0 0
    rw [agentMatCLM_apply_block, Fin.sum_univ_two, PiLp.add_apply]
    simp [trigJacobianBlocks, toEuclideanLin_fin1_apply, ι₀, ι₁, e, L₀, L₁, agentCoordCLM]
  · change _ = agentMatCLM (n := fun _ : Fin 2 ↦ 1) (matrixOfBlocks (trigJacobianBlocks x p)) v 1 0
    rw [agentMatCLM_apply_block, Fin.sum_univ_two, PiLp.add_apply]
    simp [trigJacobianBlocks, toEuclideanLin_fin1_apply, ι₀, ι₁, e, L₀, L₁, agentCoordCLM]; ring

/-- Explicit flattened Jacobian `pseudoGradientJacobian` of `parametricTrigCounterexampleCost`. -/
theorem pseudoGradientJacobian_parametricTrigCounterexampleCost
    (x : AgentSpace (fun _ : Fin 2 ↦ 1)) (p : EuclideanSpace ℝ (Fin 2)) :
    pseudoGradientJacobian parametricTrigCounterexampleCost x p =
      matrixOfBlocks (n := fun _ : Fin 2 ↦ 1) fun i j ↦ Matrix.of fun _ _ ↦
        if i = 0 then (if j = 0 then 1 else Real.cos (x 1 (0 : Fin 1) - p 1))
        else (if j = 0 then -Real.cos (x 0 (0 : Fin 1) - p 0) else 1) := by
  let M := matrixOfBlocks (n := fun _ : Fin 2 ↦ 1) (trigJacobianBlocks x p)
  change pseudoGradientJacobian parametricTrigCounterexampleCost x p = M
  rw [pseudoGradientJacobian_def, agentJacobian_def,
    (hasFDerivAt_pseudoGradient_parametricTrigCounterexampleCost x p).fderiv]
  have hcomp : (agentFinEquiv (fun _ : Fin 2 ↦ 1)).toContinuousLinearMap.comp
      ((agentMatCLM M).comp (agentFinEquiv (fun _ : Fin 2 ↦ 1)).symm.toContinuousLinearMap) =
      Matrix.toEuclideanCLM (n := Fin (totalDim (fun _ : Fin 2 ↦ 1))) (𝕜 := ℝ) M := by
    ext v k; simp [agentMatCLM_def]
  rw [hcomp, StarAlgEquiv.symm_apply_apply]

/-- Entrywise block formula for `pseudoGradientJacobian parametricTrigCounterexampleCost x p`. -/
theorem agentBlock_pseudoGradientJacobian_parametricTrigCounterexampleCost
    (x : AgentSpace (fun _ : Fin 2 ↦ 1)) (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    agentBlock (pseudoGradientJacobian parametricTrigCounterexampleCost x p) i j
      (0 : Fin 1) (0 : Fin 1) =
      if i = 0 then (if j = 0 then 1 else Real.cos (x 1 (0 : Fin 1) - p 1))
      else (if j = 0 then -Real.cos (x 0 (0 : Fin 1) - p 0) else 1) := by
  rw [pseudoGradientJacobian_parametricTrigCounterexampleCost, agentBlock_matrixOfBlocks]; rfl

/-- Global `0`-monotonicity of `parametricTrigCounterexampleCost` across all parameters `p`. -/
theorem isParametricMonotoneGame_parametricTrigCounterexampleCost :
    IsParametricMonotoneGame 0 parametricTrigCounterexampleCost := by
  have hF_c1 : ∀ p : EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ 1 (fun x ↦ pseudoGradient parametricTrigCounterexampleCost x p) := fun p ↦
    contDiff_pseudoGradient_of_contDiff_two fun i ↦
      contDiff_parametricTrigCounterexampleCost i p
  rw [isParametricMonotoneGame_iff_forall_inner_fderiv hF_c1]
  intro p x v
  rw [(hasFDerivAt_pseudoGradient_parametricTrigCounterexampleCost x p).fderiv, zero_mul]
  let z0 : Fin 1 := 0
  let c : ℝ := Real.cos (x 1 z0 - p 1) - Real.cos (x 0 z0 - p 0)
  have hquad : ⟪agentMatCLM (n := fun _ : Fin 2 ↦ 1)
      (matrixOfBlocks (trigJacobianBlocks x p)) v, v⟫_ℝ =
      (v 0 z0) ^ 2 + c * (v 0 z0) * (v 1 z0) + (v 1 z0) ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have h0 : ⟪agentMatCLM (n := fun _ : Fin 2 ↦ 1)
        (matrixOfBlocks (trigJacobianBlocks x p)) v 0, v 0⟫_ℝ =
        (v 0 z0 + Real.cos (x 1 z0 - p 1) * v 1 z0) * v 0 z0 := by
      rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        RCLike.inner_apply, conj_trivial, agentMatCLM_apply_block, Fin.sum_univ_two,
        PiLp.add_apply]
      simp [trigJacobianBlocks, toEuclideanLin_fin1_apply, z0]; ring
    have h1 : ⟪agentMatCLM (n := fun _ : Fin 2 ↦ 1)
        (matrixOfBlocks (trigJacobianBlocks x p)) v 1, v 1⟫_ℝ =
        (-Real.cos (x 0 z0 - p 0) * v 0 z0 + v 1 z0) * v 1 z0 := by
      rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        RCLike.inner_apply, conj_trivial, agentMatCLM_apply_block, Fin.sum_univ_two,
        PiLp.add_apply]
      simp [trigJacobianBlocks, toEuclideanLin_fin1_apply, z0]; ring
    rw [h0, h1]; dsimp only [c]; ring
  rw [hquad]
  have hc_lo : -2 ≤ c := by
    dsimp only [c]; linarith [Real.neg_one_le_cos (x 1 z0 - p 1), Real.cos_le_one (x 0 z0 - p 0)]
  have hc_hi : c ≤ 2 := by
    dsimp only [c]; linarith [Real.cos_le_one (x 1 z0 - p 1), Real.neg_one_le_cos (x 0 z0 - p 0)]
  have hc_sq : c ^ 2 ≤ 4 := by nlinarith
  have hv_sq : (c ^ 2 / 4) * (v 1 z0) ^ 2 ≤ (v 1 z0) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hc_sq (sq_nonneg (v 1 z0))
    linarith
  have hcomp_sq := sq_nonneg (v 0 z0 + (c / 2) * v 1 z0)
  linarith

/-- Exact characterization of unconstrained Nash equilibria of `parametricTrigCounterexampleCost`:
`xStar` is an unconstrained NE at `p` iff `xStar = p` componentwise. -/
theorem isUnconstrainedNE_parametricTrigCounterexampleCost_iff
    (p : EuclideanSpace ℝ (Fin 2)) (xStar : AgentSpace (fun _ : Fin 2 ↦ 1)) :
    IsUnconstrainedNE parametricTrigCounterexampleCost p xStar ↔
      xStar 0 (0 : Fin 1) = p 0 ∧ xStar 1 (0 : Fin 1) = p 1 := by
  have hconv : ∀ i : Fin 2, ConvexOn ℝ Set.univ
      (fun y ↦ parametricTrigCounterexampleCost i (agentUpdate xStar i y) p) := fun i ↦
    strongConvexOn_zero.mp
      ((strongConvexOn_agent_parametricTrigCounterexampleCost i xStar p).mono zero_le_one)
  have hdiff : ∀ i : Fin 2, DifferentiableAt ℝ
      (fun y ↦ parametricTrigCounterexampleCost i (agentUpdate xStar i y) p) (xStar i) := fun i ↦
    ((contDiff_parametricTrigCounterexampleCost (k := 2) i p).differentiable (by norm_num)
      (agentUpdate xStar i (xStar i))).comp (xStar i)
      (hasFDerivAt_agentUpdate xStar i (xStar i)).differentiableAt
  rw [isUnconstrainedNE_iff_pseudoGradient_eq_zero hconv hdiff]
  let z0 : Fin 1 := 0
  constructor
  · intro hzero
    have h0 : pseudoGradient parametricTrigCounterexampleCost xStar p 0 z0 = 0 :=
      congrArg (fun v : AgentSpace (fun _ : Fin 2 ↦ 1) ↦ v 0 z0) hzero
    have h1 : pseudoGradient parametricTrigCounterexampleCost xStar p 1 z0 = 0 :=
      congrArg (fun v : AgentSpace (fun _ : Fin 2 ↦ 1) ↦ v 1 z0) hzero
    rw [pseudoGradient_parametricTrigCounterexampleCost_zero] at h0
    rw [pseudoGradient_parametricTrigCounterexampleCost_one] at h1
    let u₁ : ℝ := xStar 0 z0 - p 0
    let u₂ : ℝ := xStar 1 z0 - p 1
    have hu₁_eq : u₁ = -Real.sin u₂ := by dsimp only [u₁, u₂]; linarith
    have hu₂_eq : u₂ = Real.sin u₁ := by dsimp only [u₁, u₂]; linarith
    have hu₁_zero : u₁ = 0 := by
      by_contra hne
      linarith [show |u₂| < |u₁| by rw [hu₂_eq]; exact Real.abs_sin_lt_abs hne,
        show |u₁| ≤ |u₂| by rw [hu₁_eq, abs_neg]; exact Real.abs_sin_le_abs]
    have hu₂_zero : u₂ = 0 := by rw [hu₂_eq, hu₁_zero, Real.sin_zero]
    exact ⟨sub_eq_zero.mp hu₁_zero, sub_eq_zero.mp hu₂_zero⟩
  · rintro ⟨hx0, hx1⟩
    apply WithLp.ofLp_injective 2; funext i; apply WithLp.ofLp_injective 2; funext c
    fin_cases i <;> fin_cases c
    · change pseudoGradient parametricTrigCounterexampleCost xStar p 0 z0 = 0
      rw [pseudoGradient_parametricTrigCounterexampleCost_zero, hx0, hx1]; simp
    · change pseudoGradient parametricTrigCounterexampleCost xStar p 1 z0 = 0
      rw [pseudoGradient_parametricTrigCounterexampleCost_one, hx0, hx1]; simp

/-- Unique existence of the unconstrained NE of `parametricTrigCounterexampleCost` at every `p`. -/
theorem existsUnique_isUnconstrainedNE_parametricTrigCounterexampleCost
    (p : EuclideanSpace ℝ (Fin 2)) :
    ∃! xStar : AgentSpace (fun _ : Fin 2 ↦ 1),
      IsUnconstrainedNE parametricTrigCounterexampleCost p xStar := by
  let xStar : AgentSpace (fun _ : Fin 2 ↦ 1) :=
    WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun _ ↦ if i = 0 then p 0 else p 1
  refine ⟨xStar, (isUnconstrainedNE_parametricTrigCounterexampleCost_iff p xStar).mpr ⟨rfl, rfl⟩,
    fun y hy ↦ ?_⟩
  rcases (isUnconstrainedNE_parametricTrigCounterexampleCost_iff p y).mp hy with ⟨hy0, hy1⟩
  apply WithLp.ofLp_injective 2; funext i; apply WithLp.ofLp_injective 2; funext c
  fin_cases i <;> fin_cases c
  · exact hy0
  · exact hy1

/-- Non-necessity of symmetric/skew-symmetric splitting: for every parameter `p`,
`parametricTrigCounterexampleCost` is globally `0`-monotone, yet its pseudogradient admits no
splitting `Fs + Fa` with `Fs ∈ C¹` having symmetric Jacobian and `Fa ∈ C²` having skew-symmetric
Jacobian. -/
theorem not_exists_splitting_parametricTrigCounterexampleCost (p : EuclideanSpace ℝ (Fin 2)) :
    ¬ ∃ (Fs Fa : AgentSpace (fun _ : Fin 2 ↦ 1) → AgentSpace (fun _ : Fin 2 ↦ 1)),
      ContDiff ℝ 1 Fs ∧ ContDiff ℝ 2 Fa ∧
      (∀ x, (agentJacobian Fs x)ᵀ = agentJacobian Fs x) ∧
      (∀ x, (agentJacobian Fa x)ᵀ = -agentJacobian Fa x) ∧
      (∀ x, pseudoGradient parametricTrigCounterexampleCost x p = Fs x + Fa x) := by
  rintro ⟨Fs, Fa, hFs_c1, hFa_c2, hFs_symm, hFa_skew, hsplit⟩
  obtain ⟨S, r, hS_skew, hFa_eq⟩ := exists_skewMatrix_affine_of_skew_jacobian hFa_c2 hFa_skew
  have hskew_part : ∀ x : AgentSpace (fun _ : Fin 2 ↦ 1),
      pseudoGradientJacobian parametricTrigCounterexampleCost x p -
        (pseudoGradientJacobian parametricTrigCounterexampleCost x p)ᵀ = S + S := by
    intro x
    have hfun : (fun y ↦ pseudoGradient parametricTrigCounterexampleCost y p) =
        fun y ↦ Fs y + (agentMatCLM S y + r) := funext fun y ↦ by rw [hsplit y, hFa_eq y]
    have hjac : pseudoGradientJacobian parametricTrigCounterexampleCost x p =
        agentJacobian Fs x + S := by
      rw [pseudoGradientJacobian_def, hfun,
        agentJacobian_add (hFs_c1.differentiable one_ne_zero x)
          ((agentMatCLM S).differentiableAt.fun_add (differentiableAt_const r)),
        agentJacobian_agentMatCLM_add_const]
    rw [hjac, Matrix.transpose_add, hFs_symm x, hS_skew]
    ext u v; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]; ring
  let z0 : Fin 1 := 0
  have heval : ∀ x : AgentSpace (fun _ : Fin 2 ↦ 1),
      agentBlock (S + S) 0 1 z0 z0 = Real.cos (x 1 z0 - p 1) + Real.cos (x 0 z0 - p 0) := by
    intro x
    have hmat := congrArg (fun M ↦ agentBlock M 0 1 z0 z0) (hskew_part x).symm
    rw [agentBlock_sub, agentBlock_transpose, Matrix.sub_apply, Matrix.transpose_apply,
      agentBlock_pseudoGradientJacobian_parametricTrigCounterexampleCost,
      agentBlock_pseudoGradientJacobian_parametricTrigCounterexampleCost] at hmat
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, sub_neg_eq_add] at hmat
    exact hmat
  let x₀ : AgentSpace (fun _ : Fin 2 ↦ 1) :=
    WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun _ ↦ if i = 0 then p 0 else p 1
  let xπ : AgentSpace (fun _ : Fin 2 ↦ 1) :=
    WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun _ ↦ if i = 0 then p 0 + Real.pi else p 1 + Real.pi
  have hx0 := heval x₀
  have hxπ := heval xπ
  simp [x₀, xπ, z0] at hx0 hxπ
  linarith

/-- Specialization to `p = 0` showing non-necessity of splitting for the unparameterized game. -/
theorem not_exists_splitting_trigCounterexample_at_zero :
    ¬ ∃ (Fs Fa : AgentSpace (fun _ : Fin 2 ↦ 1) → AgentSpace (fun _ : Fin 2 ↦ 1)),
      ContDiff ℝ 1 Fs ∧ ContDiff ℝ 2 Fa ∧
      (∀ x, (agentJacobian Fs x)ᵀ = agentJacobian Fs x) ∧
      (∀ x, (agentJacobian Fa x)ᵀ = -agentJacobian Fa x) ∧
      (∀ x, pseudoGradient parametricTrigCounterexampleCost x 0 = Fs x + Fa x) :=
  not_exists_splitting_parametricTrigCounterexampleCost 0

end TrigCounterexample

end Papers.arxiv_2609_02494
