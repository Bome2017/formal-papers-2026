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

public import PaperLib.Optimization.InputConvexNetwork.Smooth
public import Papers.arxiv_2609_02494.Equilibria

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Parametric Monotone Games: Pseudogradient Lipschitz Constants

Formalization of Section 6 of Alberto Bemporad and Tatiana Tatarenko, *Learning Parametric
Monotone Games* (`arXiv:2609.02494v1`, lines 590–654), under standard Lean axioms:

1. **Softplus FICNN potential on `AgentSpace n` and Proposition 6.1**: `ficnnAgentPotential`,
`ficnnAgentPreAct`, `ficnnAgentHidden`,
   global $C^\infty$ smoothness, global convexity under `Ficnn.IsNonnegWeights`, linear-isometry
   gradient formula, recursive spectral-norm Jacobian and Hessian bounds ($G_k, H_k$), layerwise
   derivative bounds on `AgentSpace n`, spectral Hessian bound
   `norm_agentHessian_ficnnAgentPotential_le`, and gradient Lipschitz continuity
   `lipschitzWith_gradient_ficnnAgentPotential`.
2. **Surrogate pseudogradient Lipschitz constant and parametric equilibria** (`\eqref{eq:L(p)}`):
   exact spectral-norm Lipschitz constant `‖A‖` in the quadratic special case ($\Psi \equiv 0$),
   full surrogate pseudogradient `surrogatePseudoGradient` and bound `surrogateLipschitzBound`,
   parametric cost model `surrogateParametricCost`, pseudogradient identification,
   $\mu$-monotonicity by construction, and unique unconstrained NE and variational GNE existence
   for `0 < μ`.
3. **Intended-domain witness**: a concrete non-degenerate 2-player, 2D-per-player (`N = 2`,
   `n = ![2, 2]`, `m = 2`), 2-layer Softplus-FICNN parametric surrogate game with `μ = 1 / 2`,
   nonzero nonnegative hidden/output weights, and nonzero skew-symmetric coupling
   `D p - (D p)ᵀ ≠ 0`.

## Main declarations

* **Softplus FICNN potential**: `ficnnAgentPotential`, `ficnnAgentPreAct`, `ficnnAgentHidden`,
  `contDiff_ficnnAgentPotential`, `convexOn_ficnnAgentPotential`, `gradient_ficnnAgentPotential`,
  `ficnnSoftplusBounds_recurrence`, `opNorm_fderiv_ficnnAgentPreAct_le`,
  `opNorm_fderiv_ficnnAgentHidden_le`, `norm_sndFDeriv_ficnnAgentHidden_le`,
  `norm_agentHessian_ficnnAgentPotential_le`, `lipschitzWith_gradient_ficnnAgentPotential`,
  `norm_gradient_ficnnAgentPotential_sub_le`.
* **Surrogate game Lipschitz bounds & equilibria**: `lipschitzWith_quadraticPseudoGradient`,
  `lipschitzWith_quadraticPseudoGradient_iff`, `surrogatePseudoGradient`,
  `surrogateLipschitzBound`, `lipschitzWith_surrogatePseudoGradient`,
  `norm_surrogatePseudoGradient_sub_le`, `surrogateParametricCost`,
  `pseudoGradient_surrogateParametricCost`, `isParametricMonotoneGame_surrogateParametricCost`,
  `lipschitzWith_pseudoGradient_surrogateParametricCost`,
  `existsUnique_isUnconstrainedNE_surrogateParametricCost`,
  `existsUnique_isVariationalGNE_surrogateParametricCost`.
* **Intended-domain witness**: `exists_nondegenerate_surrogateParametricGame_witness`.

## Source correspondence

Anchored to `main.tex` (Section 6, lines 590–654):
, , and `\eqref{eq:L(p)}`.

## Formalization Notes

None in Section 6; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_02494

open ContinuousLinearMap InnerProductSpace Matrix Optimization Set
open PaperLib.Optimization.FirstOrder
open scoped ContDiff Gradient Matrix Matrix.Norms.L2Operator NNReal

/-! ### 1. Softplus FICNN Potential on `AgentSpace n` and Recursive Curvature Bounds -/

section FicnnAgentPotential

private lemma hasGradientAt_add_of_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} {u v x : E}
    (hf : HasGradientAt f u x) (hg : HasGradientAt g v x) :
    HasGradientAt (fun z ↦ f z + g z) (u + v) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).add (hasGradientAt_iff_hasFDerivAt.mp hg)

private lemma gradient_comp_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (e : E ≃ₗᵢ[ℝ] F) {Φ : F → ℝ} {x : E}
    (hΦ : DifferentiableAt ℝ Φ (e x)) :
    gradient (fun y ↦ Φ (e y)) x = e.symm (gradient Φ (e x)) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp : HasFDerivAt (fun y ↦ Φ (e y))
      ((fderiv ℝ Φ (e x)).comp e.toLinearIsometry.toContinuousLinearMap) x :=
    hΦ.hasFDerivAt.comp x e.toLinearIsometry.toContinuousLinearMap.hasFDerivAt
  have hclm : toDual ℝ E (e.symm (gradient Φ (e x))) =
      (fderiv ℝ Φ (e x)).comp e.toLinearIsometry.toContinuousLinearMap := by
    ext u
    simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [← e.inner_map_map, e.apply_symm_apply]
    exact (congrArg (fun L : F →L[ℝ] ℝ ↦ L (e u)) (toDual_gradient (f := Φ) (x := e x))).trans rfl
  exact hclm ▸ hcomp

variable {N k : ℕ} {n : Fin N → ℕ} {width : Fin (k + 1) → ℕ}

private lemma fderiv_comp_agentFinEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin (totalDim n)) → F} {x : AgentSpace n}
    (hg : DifferentiableAt ℝ g (agentFinEquiv n x)) :
    fderiv ℝ (fun y ↦ g (agentFinEquiv n y)) x =
      (fderiv ℝ g (agentFinEquiv n x)).comp
        (agentFinEquiv n).toLinearIsometry.toContinuousLinearMap :=
  (hg.hasFDerivAt.comp x
    (agentFinEquiv n).toLinearIsometry.toContinuousLinearMap.hasFDerivAt).fderiv

private lemma opNorm_fderiv_comp_agentFinEquiv_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : EuclideanSpace ℝ (Fin (totalDim n)) → F} {x : AgentSpace n} {B : ℝ}
    (hB : 0 ≤ B) (hg : DifferentiableAt ℝ g (agentFinEquiv n x))
    (hle : ‖fderiv ℝ g (agentFinEquiv n x)‖ ≤ B) :
    ‖fderiv ℝ (fun y ↦ g (agentFinEquiv n y)) x‖ ≤ B := by
  rw [fderiv_comp_agentFinEquiv hg]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun u ↦ ?_
  calc ‖fderiv ℝ g (agentFinEquiv n x) (agentFinEquiv n u)‖
      ≤ ‖fderiv ℝ g (agentFinEquiv n x)‖ * ‖agentFinEquiv n u‖ :=
        (fderiv ℝ g (agentFinEquiv n x)).le_opNorm _
    _ ≤ B * ‖u‖ := by rw [norm_agentFinEquiv]; exact mul_le_mul_of_nonneg_right hle (norm_nonneg u)

variable (net : Ficnn (totalDim n) 1 width)

/-- Scalar Softplus-activated input-convex neural network potential
$\Psi(x) = w_Y^\top z_Y(x) + U_Y x + c$ on `AgentSpace n`. -/
def ficnnAgentPotential (x : AgentSpace n) : ℝ :=
  net.evalScalar Real.softplus (agentFinEquiv n x).ofLp

theorem ficnnAgentPotential_def :
    ficnnAgentPotential net =
      fun x : AgentSpace n ↦ net.evalScalar Real.softplus (agentFinEquiv n x).ofLp := by rfl

@[simp, grind =]
theorem ficnnAgentPotential_apply (x : AgentSpace n) :
    ficnnAgentPotential net x = net.evalScalar Real.softplus (agentFinEquiv n x).ofLp := by rfl

/-- Hidden pre-activation vector $p_{l+1}(x)$ of `net` on `AgentSpace n` at layer `l`. -/
def ficnnAgentPreAct (l : Fin (k + 1)) (x : AgentSpace n) : EuclideanSpace ℝ (Fin (width l)) :=
  WithLp.toLp 2 (net.preAct Real.softplus (agentFinEquiv n x).ofLp l)

theorem ficnnAgentPreAct_def (l : Fin (k + 1)) :
    ficnnAgentPreAct net l = fun x : AgentSpace n ↦
      WithLp.toLp 2 (net.preAct Real.softplus (agentFinEquiv n x).ofLp l) := by rfl

@[simp, grind =]
theorem ficnnAgentPreAct_apply (l : Fin (k + 1)) (x : AgentSpace n) :
    ficnnAgentPreAct net l x =
      WithLp.toLp 2 (net.preAct Real.softplus (agentFinEquiv n x).ofLp l) := by rfl

/-- Hidden Softplus activation vector $z_{l+1}(x) = \sigma(p_{l+1}(x))$ of `net` on
`AgentSpace n`. -/
def ficnnAgentHidden (l : Fin (k + 1)) (x : AgentSpace n) : EuclideanSpace ℝ (Fin (width l)) :=
  WithLp.toLp 2 (net.evalHidden Real.softplus (agentFinEquiv n x).ofLp l)

theorem ficnnAgentHidden_def (l : Fin (k + 1)) :
    ficnnAgentHidden net l = fun x : AgentSpace n ↦
      WithLp.toLp 2 (net.evalHidden Real.softplus (agentFinEquiv n x).ofLp l) := by rfl

@[simp, grind =]
theorem ficnnAgentHidden_apply (l : Fin (k + 1)) (x : AgentSpace n) :
    ficnnAgentHidden net l x =
      WithLp.toLp 2 (net.evalHidden Real.softplus (agentFinEquiv n x).ofLp l) := by rfl

/-- First-layer pre-activation identity $p_1(x) = W_0 x + b_0$ on `AgentSpace n`. -/
theorem ficnnAgentPreAct_zero (x : AgentSpace n) :
    ficnnAgentPreAct net 0 x =
      WithLp.toLp 2 (net.firstSkip *ᵥ (agentFinEquiv n x).ofLp + net.firstBias) := by
  rw [ficnnAgentPreAct_apply, Ficnn.preAct_zero]

/-- Subsequent-layer pre-activation identity $p_{l+2}(x) = W_{l+1} z_{l+1}(x) + U_{l+1} x + b_{l+1}$
on `AgentSpace n`. -/
theorem ficnnAgentPreAct_succ (l : Fin k) (x : AgentSpace n) :
    ficnnAgentPreAct net l.succ x =
      WithLp.toLp 2 (net.interWeight l *ᵥ (ficnnAgentHidden net l.castSucc x).ofLp +
        net.interSkip l *ᵥ (agentFinEquiv n x).ofLp + net.interBias l) := by
  rw [ficnnAgentPreAct_apply, Ficnn.preAct_succ, ficnnAgentHidden_apply]

/-- Output bypass expansion $\Psi(x) = \langle w_Y, z_Y(x) \rangle + (U_Y x)_0 + c$ on
`AgentSpace n`. -/
theorem ficnnAgentPotential_eq_outWeight_add_bypass (x : AgentSpace n) :
    ficnnAgentPotential net x =
      ⟪WithLp.toLp 2 (net.outWeight 0), ficnnAgentHidden net (Fin.last k) x⟫_ℝ +
        (net.outSkip *ᵥ (agentFinEquiv n x).ofLp) 0 + net.outBias 0 := by
  rw [ficnnAgentPotential_apply, Ficnn.evalScalar_def, Ficnn.eval_apply, ficnnAgentHidden_apply]
  simp only [Pi.add_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.mulVec,
    dotProduct]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Global $C^\infty$ regularity of `ficnnAgentPotential net` on `AgentSpace n`. -/
theorem contDiff_ficnnAgentPotential : ContDiff ℝ ∞ (ficnnAgentPotential net) :=
  net.contDiff_evalScalar_softplus.comp
    (agentFinEquiv n).toLinearIsometry.toContinuousLinearMap.contDiff

/-- Global $C^2$ regularity of `ficnnAgentPotential net` on `AgentSpace n`. -/
theorem contDiff_two_ficnnAgentPotential : ContDiff ℝ 2 (ficnnAgentPotential net) :=
  (contDiff_ficnnAgentPotential net).of_le (by simp)

/-- Global differentiability of `ficnnAgentPotential net` on `AgentSpace n`. -/
theorem differentiable_ficnnAgentPotential : Differentiable ℝ (ficnnAgentPotential net) :=
  (contDiff_ficnnAgentPotential net).differentiable (by simp)

/-- Under `net.IsNonnegWeights`, `ficnnAgentPotential net` is globally convex on `AgentSpace n`. -/
theorem convexOn_ficnnAgentPotential (hW : net.IsNonnegWeights) :
    ConvexOn ℝ Set.univ (ficnnAgentPotential net) := by
  have hconv := net.convexOn_evalScalar_softplus hW
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa only [ficnnAgentPotential_apply, map_add, map_smul] using
    hconv.2 (Set.mem_univ (agentFinEquiv n x)) (Set.mem_univ (agentFinEquiv n y)) ha hb hab

/-- Linear-isometry formula for the gradient of `ficnnAgentPotential net` on `AgentSpace n`. -/
theorem gradient_ficnnAgentPotential (x : AgentSpace n) :
    gradient (ficnnAgentPotential net) x =
      (agentFinEquiv n).symm
        (gradient (fun z : EuclideanSpace ℝ (Fin (totalDim n)) ↦
          net.evalScalar Real.softplus z.ofLp) (agentFinEquiv n x)) :=
  gradient_comp_linearIsometryEquiv (agentFinEquiv n)
    ((net.contDiff_evalScalar_softplus.differentiable (by simp)) (agentFinEquiv n x))

/-- Explicit recurrence relations for the spectral-norm Jacobian bounds $G_1, \dots, G_Y$,
Hessian bounds $H_1, \dots, H_Y$, and output gradient Lipschitz bound $\|w_Y\|_2 H_Y$. -/
theorem ficnnSoftplusBounds_recurrence :
    net.jacobianBound 0 = ‖net.firstSkip‖ ∧
    (∀ l : Fin k, net.jacobianBound l.succ =
      ‖net.interWeight l‖ * net.jacobianBound l.castSucc + ‖net.interSkip l‖) ∧
    net.hessianBound 0 = (1 / 4 : ℝ) * net.jacobianBound 0 ^ 2 ∧
    (∀ l : Fin k, net.hessianBound l.succ =
      (1 / 4 : ℝ) * net.jacobianBound l.succ ^ 2 +
        ‖net.interWeight l‖ * net.hessianBound l.castSucc) ∧
    net.softplusLipschitzBound =
      ‖WithLp.toLp 2 (net.outWeight 0)‖ * net.hessianBound (Fin.last k) :=
  ⟨net.jacobianBound_zero, net.jacobianBound_succ, net.hessianBound_zero, net.hessianBound_succ,
    net.softplusLipschitzBound_def⟩

/-- Uniform spectral operator-norm bound $\|Dp_{l+1}(x)\| \le G_{l+1}$ on `AgentSpace n`. -/
theorem opNorm_fderiv_ficnnAgentPreAct_le (l : Fin (k + 1)) (x : AgentSpace n) :
    ‖fderiv ℝ (ficnnAgentPreAct net l) x‖ ≤ net.jacobianBound l :=
  opNorm_fderiv_comp_agentFinEquiv_le (net.jacobianBound_nonneg l)
    (((net.contDiff_preAct_softplus l).differentiable (by simp)) (agentFinEquiv n x))
    (net.opNorm_fderiv_preAct_softplus_le l (agentFinEquiv n x))

/-- Uniform spectral operator-norm bound $\|Dz_{l+1}(x)\| \le G_{l+1}$ on `AgentSpace n`. -/
theorem opNorm_fderiv_ficnnAgentHidden_le (l : Fin (k + 1)) (x : AgentSpace n) :
    ‖fderiv ℝ (ficnnAgentHidden net l) x‖ ≤ net.jacobianBound l :=
  opNorm_fderiv_comp_agentFinEquiv_le (net.jacobianBound_nonneg l)
    (((net.contDiff_evalHidden_softplus l).differentiable (by simp)) (agentFinEquiv n x))
    (net.opNorm_fderiv_evalHidden_softplus_le l (agentFinEquiv n x))

/-- Inductive bilinear second-derivative bound $\|D^2 z_{l+1}(x)[u, v]\|_2 \le H_{l+1} \|u\| \|v\|$
on `AgentSpace n`. -/
theorem norm_sndFDeriv_ficnnAgentHidden_le (l : Fin (k + 1)) (x u v : AgentSpace n) :
    ‖fderiv ℝ (fun y ↦ fderiv ℝ (ficnnAgentHidden net l) y u) x v‖ ≤
      net.hessianBound l * ‖u‖ * ‖v‖ := by
  let Z : EuclideanSpace ℝ (Fin (totalDim n)) → EuclideanSpace ℝ (Fin (width l)) :=
    fun z ↦ WithLp.toLp 2 (net.evalHidden Real.softplus z.ofLp l)
  have hZ_cd := net.contDiff_evalHidden_softplus l
  have hfun : (fun y ↦ fderiv ℝ (ficnnAgentHidden net l) y u) =
      fun y ↦ fderiv ℝ Z (agentFinEquiv n y) (agentFinEquiv n u) :=
    funext fun y ↦ by rw [ficnnAgentHidden_def, fderiv_comp_agentFinEquiv
      ((hZ_cd.differentiable (by simp)) (agentFinEquiv n y))]; rfl
  have hdZ_diff : DifferentiableAt ℝ (fun z ↦ fderiv ℝ Z z (agentFinEquiv n u))
      (agentFinEquiv n x) :=
    ((hZ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
      (agentFinEquiv n x)
  rw [hfun, fderiv_comp_agentFinEquiv hdZ_diff, ContinuousLinearMap.comp_apply]
  simpa only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    norm_agentFinEquiv, Z] using net.norm_sndFDeriv_evalHidden_softplus_le l
    (agentFinEquiv n x) (agentFinEquiv n u) (agentFinEquiv n v)

/-- Spectral Hessian bound $\|\nabla^2 \Psi(x)\| \le \|w_Y\|_2 H_Y$ for `ficnnAgentPotential net`
on `AgentSpace n`. -/
theorem norm_agentHessian_ficnnAgentPotential_le (x : AgentSpace n) :
    ‖agentHessian (ficnnAgentPotential net) x‖ ≤ net.softplusLipschitzBound := by
  let G : EuclideanSpace ℝ (Fin (totalDim n)) → EuclideanSpace ℝ (Fin (totalDim n)) :=
    gradient (fun z : EuclideanSpace ℝ (Fin (totalDim n)) ↦ net.evalScalar Real.softplus z.ofLp)
  have hG_diff : DifferentiableAt ℝ G (agentFinEquiv n x) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin (totalDim n)))).symm.toLinearIsometry
      |>.toContinuousLinearMap.differentiableAt.comp (agentFinEquiv n x)
      (((net.contDiff_evalScalar_softplus.fderiv_right (m := ∞) (by simp)).differentiable
        (by simp)) (agentFinEquiv n x))
  have hfd : fderiv ℝ (gradient (ficnnAgentPotential net)) x =
      (agentFinEquiv n).symm.toLinearIsometry.toContinuousLinearMap.comp
        ((fderiv ℝ G (agentFinEquiv n x)).comp
          (agentFinEquiv n).toLinearIsometry.toContinuousLinearMap) := by
    rw [show gradient (ficnnAgentPotential net) =
        (agentFinEquiv n).symm.toLinearIsometry.toContinuousLinearMap ∘ G ∘
          (agentFinEquiv n).toLinearIsometry.toContinuousLinearMap
      from funext (gradient_ficnnAgentPotential net)]
    exact ((agentFinEquiv n).symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp x
      (hG_diff.hasFDerivAt.comp x
        (agentFinEquiv n).toLinearIsometry.toContinuousLinearMap.hasFDerivAt)).fderiv
  rw [← norm_agentMatCLM (n := n), agentHessian_def, agentMatCLM_agentJacobian, hfd,
    (agentFinEquiv n).symm.toLinearIsometry.norm_toContinuousLinearMap_comp,
    ← fderiv_comp_agentFinEquiv hG_diff]
  exact opNorm_fderiv_comp_agentFinEquiv_le net.softplusLipschitzBound_nonneg hG_diff
    (net.opNorm_fderiv_gradient_evalScalar_softplus_le (agentFinEquiv n x))

/-- Norm-form Lipschitz bound on $\nabla \Psi$ over `AgentSpace n`. -/
theorem norm_gradient_ficnnAgentPotential_sub_le (x y : AgentSpace n) :
    ‖gradient (ficnnAgentPotential net) x - gradient (ficnnAgentPotential net) y‖ ≤
      net.softplusLipschitzBound * ‖x - y‖ := by
  rw [gradient_ficnnAgentPotential, gradient_ficnnAgentPotential, ← map_sub,
    (agentFinEquiv n).symm.norm_map]
  have hlip := net.lipschitzWith_gradient_evalScalar_softplus.dist_le_mul
    (agentFinEquiv n x) (agentFinEquiv n y)
  rwa [Real.coe_toNNReal _ net.softplusLipschitzBound_nonneg, dist_eq_norm, dist_eq_norm,
    ← map_sub, norm_agentFinEquiv] at hlip

/-- Global `LipschitzWith` regularity of `gradient (ficnnAgentPotential net)` on `AgentSpace n`
with constant `‖w_Y‖₂ * H_Y`. -/
theorem lipschitzWith_gradient_ficnnAgentPotential :
    LipschitzWith (Real.toNNReal net.softplusLipschitzBound)
      (gradient (ficnnAgentPotential net)) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ net.softplusLipschitzBound_nonneg]
  exact norm_gradient_ficnnAgentPotential_sub_le net x y

end FicnnAgentPotential

/-! ### 2. Surrogate Pseudogradient Lipschitz Constant and Parametric Equilibria -/

section SurrogatePseudoGradient

variable {N m k : ℕ} {n : Fin N → ℕ} {width : Fin (k + 1) → ℕ}

private lemma agentMatCLM_add (A B : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) :
    agentMatCLM (A + B) = agentMatCLM A + agentMatCLM B := by
  ext x i r
  simp [agentMatCLM_def, map_add]

/-- Norm bound for the quadratic game pseudogradient $F(x) = A x + q$ ($\Psi \equiv 0$). -/
theorem norm_quadraticPseudoGradient_sub_le
    (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (q x y : AgentSpace n) :
    ‖(agentMatCLM A x + q) - (agentMatCLM A y + q)‖ ≤ ‖A‖ * ‖x - y‖ := by
  rw [add_sub_add_right_eq_sub, ← map_sub]
  simpa only [norm_agentMatCLM] using (agentMatCLM A).le_opNorm (x - y)

/-- In the quadratic special case ($\Psi \equiv 0$), `x ↦ agentMatCLM A x + q` is Lipschitz
continuous with constant `‖A‖`. -/
theorem lipschitzWith_quadraticPseudoGradient
    (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (q : AgentSpace n) :
    LipschitzWith (Real.toNNReal ‖A‖) (fun x : AgentSpace n ↦ agentMatCLM A x + q) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (norm_nonneg A)]
  exact norm_quadraticPseudoGradient_sub_le A q x y

/-- Exactness of the quadratic Lipschitz constant: `x ↦ agentMatCLM A x + q` is `K`-Lipschitz if
and only if `‖A‖ ≤ K`. -/
theorem lipschitzWith_quadraticPseudoGradient_iff
    (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (q : AgentSpace n) (K : ℝ≥0) :
    LipschitzWith K (fun x : AgentSpace n ↦ agentMatCLM A x + q) ↔ ‖A‖ ≤ (K : ℝ) := by
  refine ⟨fun hK ↦ ?_, fun hle ↦ (lipschitzWith_quadraticPseudoGradient A q).weaken
    ((Real.toNNReal_le_iff_le_coe).mpr hle)⟩
  rw [← norm_agentMatCLM (n := n)]
  refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun x ↦ ?_
  simpa only [dist_eq_norm, add_sub_add_right_eq_sub, map_zero, sub_zero] using hK.dist_le_mul x 0

section FixedSurrogate

variable (net : Ficnn (totalDim n) 1 width) (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)

/-- Full surrogate pseudogradient $F(x) = A x + q + \nabla_x \Psi(x)$ on `AgentSpace n`. -/
def surrogatePseudoGradient (q x : AgentSpace n) : AgentSpace n :=
  agentMatCLM A x + q + gradient (ficnnAgentPotential net) x

theorem surrogatePseudoGradient_def (q : AgentSpace n) :
    surrogatePseudoGradient net A q =
      fun x : AgentSpace n ↦ agentMatCLM A x + q + gradient (ficnnAgentPotential net) x := by rfl

@[simp, grind =]
theorem surrogatePseudoGradient_apply (q x : AgentSpace n) :
    surrogatePseudoGradient net A q x =
      agentMatCLM A x + q + gradient (ficnnAgentPotential net) x := by rfl

/-- Upper bound $\|w_Y\|_2 H_Y + \|A\|$ on the Lipschitz constant of `surrogatePseudoGradient`
(`\eqref{eq:L(p)}`). -/
def surrogateLipschitzBound : ℝ := net.softplusLipschitzBound + ‖A‖

theorem surrogateLipschitzBound_def :
    surrogateLipschitzBound net A = net.softplusLipschitzBound + ‖A‖ := by rfl

theorem surrogateLipschitzBound_nonneg : 0 ≤ surrogateLipschitzBound net A :=
  add_nonneg net.softplusLipschitzBound_nonneg (norm_nonneg A)

/-- Norm-form Lipschitz bound $\|F(x) - F(y)\| \le (\|w_Y\|_2 H_Y + \|A\|) \|x - y\|$ for
`surrogatePseudoGradient` (`\eqref{eq:L(p)}`). -/
theorem norm_surrogatePseudoGradient_sub_le (q x y : AgentSpace n) :
    ‖surrogatePseudoGradient net A q x - surrogatePseudoGradient net A q y‖ ≤
      (net.softplusLipschitzBound + ‖A‖) * ‖x - y‖ := by
  have hsplit : surrogatePseudoGradient net A q x - surrogatePseudoGradient net A q y =
      ((agentMatCLM A x + q) - (agentMatCLM A y + q)) +
        (gradient (ficnnAgentPotential net) x - gradient (ficnnAgentPotential net) y) := by
    simp only [surrogatePseudoGradient_apply]; abel
  have htri := (norm_add_le ((agentMatCLM A x + q) - (agentMatCLM A y + q))
    (gradient (ficnnAgentPotential net) x - gradient (ficnnAgentPotential net) y)).trans
    (add_le_add (norm_quadraticPseudoGradient_sub_le A q x y)
      (norm_gradient_ficnnAgentPotential_sub_le net x y))
  rw [hsplit]; linarith

/-- Global `LipschitzWith` continuity of `surrogatePseudoGradient net A q` with constant
`surrogateLipschitzBound net A = net.softplusLipschitzBound + ‖A‖` (`\eqref{eq:L(p)}`). -/
theorem lipschitzWith_surrogatePseudoGradient (q : AgentSpace n) :
    LipschitzWith (Real.toNNReal (surrogateLipschitzBound net A))
      (surrogatePseudoGradient net A q) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [dist_eq_norm, dist_eq_norm,
    Real.coe_toNNReal _ (surrogateLipschitzBound_nonneg net A), surrogateLipschitzBound_def]
  exact norm_surrogatePseudoGradient_sub_le net A q x y

end FixedSurrogate

private lemma hasGradientAt_half_inner_agentMatCLM_symm
    {M : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ} (hM : M.IsSymm) (z : AgentSpace n) :
    HasGradientAt (fun w : AgentSpace n ↦ (1 / 2 : ℝ) * ⟪w, agentMatCLM M w⟫_ℝ)
      (agentMatCLM M z) z := by
  have hfun : (fun w : AgentSpace n ↦ (1 / 2 : ℝ) * ⟪w, agentMatCLM M w⟫_ℝ) =
      fun w ↦ ⟪(1 / 2 : ℝ) • w, agentMatCLM M w⟫_ℝ :=
    funext fun w ↦ (real_inner_smul_left w (agentMatCLM M w) (1 / 2 : ℝ)).symm
  rw [hfun, hasGradientAt_iff_hasFDerivAt_innerSL]
  have hinner := ((hasFDerivAt_id z).const_smul (1 / 2 : ℝ)).inner (𝕜 := ℝ)
    (agentMatCLM M).hasFDerivAt
  have hsymm : ∀ h : AgentSpace n, ⟪z, agentMatCLM M h⟫_ℝ = ⟪agentMatCLM M z, h⟫_ℝ := fun h ↦ by
    rw [real_inner_comm, inner_agentMatCLM, real_inner_comm,
      Matrix.inner_toEuclideanLin_comm_of_isSymm hM, real_inner_comm, ← inner_agentMatCLM]
  have hclm : innerSL ℝ (agentMatCLM M z) =
      (fderivInnerCLM ℝ ((1 / 2 : ℝ) • id z, agentMatCLM M z)).comp
        (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (AgentSpace n)).prod (agentMatCLM M)) := by
    ext h
    simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.id_apply,
      fderivInnerCLM_apply, real_inner_smul_left, id_eq]
    rw [hsymm h, real_inner_comm (agentMatCLM M z) h]
    ring
  exact hclm ▸ hinner

private lemma hasGradientAt_comp_agentUpdate {g : AgentSpace n → ℝ} {v : AgentSpace n}
    (x : AgentSpace n) (i : Fin N) (y : EuclideanSpace ℝ (Fin (n i)))
    (hg : HasGradientAt g v (agentUpdate x i y)) :
    HasGradientAt (fun w ↦ g (agentUpdate x i w)) (v i) y := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
  have hcomp := hg.comp y (hasFDerivAt_agentUpdate x i y)
  have hclm : toDual ℝ (EuclideanSpace ℝ (Fin (n i))) (v i) =
      (toDual ℝ (AgentSpace n) v).comp (agentSingleCLM i) := by
    ext w
    change ⟪v i, w⟫_ℝ = ⟪v, agentSingleCLM i w⟫_ℝ
    rw [real_inner_comm w (v i), ← inner_agentSingleCLM_left, real_inner_comm]
  exact hclm ▸ hcomp

section ParametricCost

variable (μ : ℝ)
  (net : EuclideanSpace ℝ (Fin m) → Ficnn (totalDim n) 1 width)
  (C D : EuclideanSpace ℝ (Fin m) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
  (q : EuclideanSpace ℝ (Fin m) → AgentSpace n)
  (φ : (i : Fin N) → EuclideanSpace ℝ (OtherIdx n i) → EuclideanSpace ℝ (Fin m) → ℝ)

/-- Parametric surrogate cost model combining a Softplus-FICNN potential `ficnnAgentPotential`,
symmetric quadratic curvature `(C p)ᵀ * (C p) + μ • 1`, skew-symmetric inter-agent coupling
`D p - (D p)ᵀ`, linear term `q p`, and unilateral baseline `φ i (otherVec x i) p`. -/
def surrogateParametricCost (i : Fin N) (x : AgentSpace n) (p : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ficnnAgentPotential (net p) x +
    (1 / 2 : ℝ) * ⟪x, agentMatCLM ((C p)ᵀ * (C p) + μ • 1) x⟫_ℝ +
    (∑ j ∈ Finset.univ.erase i,
      ⟪x i, (agentBlock (D p - (D p)ᵀ) i j).toEuclideanLin (x j)⟫_ℝ) +
    ⟪q p i, x i⟫_ℝ + φ i (otherVec x i) p

theorem surrogateParametricCost_def :
    surrogateParametricCost μ net C D q φ = fun i x p ↦
      ficnnAgentPotential (net p) x +
        (1 / 2 : ℝ) * ⟪x, agentMatCLM ((C p)ᵀ * (C p) + μ • 1) x⟫_ℝ +
        (∑ j ∈ Finset.univ.erase i,
          ⟪x i, (agentBlock (D p - (D p)ᵀ) i j).toEuclideanLin (x j)⟫_ℝ) +
        ⟪q p i, x i⟫_ℝ + φ i (otherVec x i) p := by rfl

@[simp, grind =]
theorem surrogateParametricCost_apply (i : Fin N) (x : AgentSpace n)
    (p : EuclideanSpace ℝ (Fin m)) :
    surrogateParametricCost μ net C D q φ i x p =
      ficnnAgentPotential (net p) x +
        (1 / 2 : ℝ) * ⟪x, agentMatCLM ((C p)ᵀ * (C p) + μ • 1) x⟫_ℝ +
        (∑ j ∈ Finset.univ.erase i,
          ⟪x i, (agentBlock (D p - (D p)ᵀ) i j).toEuclideanLin (x j)⟫_ℝ) +
        ⟪q p i, x i⟫_ℝ + φ i (otherVec x i) p := by rfl

private lemma hasGradientAt_surrogateParametricCost_agentUpdate (i : Fin N) (x : AgentSpace n)
    (p : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin (n i))) :
    HasGradientAt (fun w ↦ surrogateParametricCost μ net C D q φ i (agentUpdate x i w) p)
      ((gradient (ficnnAgentPotential (net p)) (agentUpdate x i y)) i +
        agentMatCLM ((C p)ᵀ * (C p) + μ • 1) (agentUpdate x i y) i +
        (∑ j ∈ Finset.univ.erase i, (agentBlock (D p - (D p)ᵀ) i j).toEuclideanLin (x j)) +
        q p i) y := by
  let M : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ := (C p)ᵀ * (C p) + μ • 1
  have hM : M.IsSymm := by
    simp only [Matrix.IsSymm, M, transpose_add, transpose_mul, transpose_transpose,
      transpose_smul, transpose_one]
  let sVec : EuclideanSpace ℝ (Fin (n i)) :=
    ∑ j ∈ Finset.univ.erase i, (agentBlock (D p - (D p)ᵀ) i j).toEuclideanLin (x j)
  have hfun : (fun w ↦ surrogateParametricCost μ net C D q φ i (agentUpdate x i w) p) =
      fun w ↦ (ficnnAgentPotential (net p) (agentUpdate x i w) +
          (1 / 2 : ℝ) * ⟪agentUpdate x i w, agentMatCLM M (agentUpdate x i w)⟫_ℝ) +
        (⟪sVec + q p i, w⟫_ℝ + φ i (otherVec x i) p) := by
    ext w
    simp only [surrogateParametricCost_apply, agentUpdate_apply_self, otherVec_agentUpdate_self,
      M, sVec]
    have hsum : (∑ j ∈ Finset.univ.erase i,
          ⟪w, (agentBlock (D p - (D p)ᵀ) i j).toEuclideanLin (agentUpdate x i w j)⟫_ℝ) =
        ⟪∑ j ∈ Finset.univ.erase i,
          (agentBlock (D p - (D p)ᵀ) i j).toEuclideanLin (x j), w⟫_ℝ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [agentUpdate_apply_ne x (Finset.ne_of_mem_erase hj) w, real_inner_comm]
    rw [hsum, inner_add_left]; ring
  rw [hfun]
  have h1 := hasGradientAt_comp_agentUpdate x i y
    ((differentiable_ficnnAgentPotential (net p) (agentUpdate x i y)).hasGradientAt)
  have h2 := hasGradientAt_comp_agentUpdate x i y
    (hasGradientAt_half_inner_agentMatCLM_symm hM (agentUpdate x i y))
  have h3 : HasGradientAt (fun w ↦ ⟪sVec + q p i, w⟫_ℝ + φ i (otherVec x i) p)
      (sVec + q p i) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin (n i))) (sVec + q p i)).hasFDerivAt.add_const
      (φ i (otherVec x i) p)
  exact hasGradientAt_add_of_hasGradientAt (hasGradientAt_add_of_hasGradientAt h1 h2) h3
    |> fun h ↦ by simpa only [sVec, M, add_assoc] using h

/-- Unilateral differentiability of `surrogateParametricCost` in each agent's own decision. -/
theorem differentiable_surrogateParametricCost_agentUpdate (i : Fin N) (x : AgentSpace n)
    (p : EuclideanSpace ℝ (Fin m)) :
    Differentiable ℝ (fun y ↦ surrogateParametricCost μ net C D q φ i (agentUpdate x i y) p) :=
  fun y ↦ (hasGradientAt_surrogateParametricCost_agentUpdate μ net C D q φ i x p y).differentiableAt

/-- When `D p` has zero diagonal blocks (`∀ i, agentBlock (D p) i i = 0`), the game pseudogradient
of `surrogateParametricCost` equals `surrogatePseudoGradient` with matrix
`(C p)ᵀ * (C p) + (D p - (D p)ᵀ) + μ • 1` (`\eqref{eq:pseudogradient-matrix}`). -/
theorem pseudoGradient_surrogateParametricCost {p : EuclideanSpace ℝ (Fin m)}
    (hD : ∀ i : Fin N, agentBlock (D p) i i = 0) (x : AgentSpace n) :
    pseudoGradient (surrogateParametricCost μ net C D q φ) x p =
      surrogatePseudoGradient (net p) ((C p)ᵀ * (C p) + (D p - (D p)ᵀ) + μ • 1) (q p) x := by
  apply WithLp.ofLp_injective 2; funext i
  change pseudoGradient (surrogateParametricCost μ net C D q φ) x p i =
    (surrogatePseudoGradient (net p) ((C p)ᵀ * (C p) + (D p - (D p)ᵀ) + μ • 1) (q p) x) i
  rw [pseudoGradient_apply,
    (hasGradientAt_surrogateParametricCost_agentUpdate μ net C D q φ i x p (x i)).gradient,
    agentUpdate_self]
  have hS_diag : agentBlock (D p - (D p)ᵀ) i i = 0 := by
    rw [agentBlock_sub, agentBlock_transpose, hD i, transpose_zero, sub_zero]
  have hS_block : (∑ j ∈ Finset.univ.erase i,
        (agentBlock (D p - (D p)ᵀ) i j).toEuclideanLin (x j)) =
      agentMatCLM (D p - (D p)ᵀ) x i := by
    rw [agentMatCLM_apply_block, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hS_diag,
      map_zero, LinearMap.zero_apply, zero_add]
  have hmat : agentMatCLM ((C p)ᵀ * (C p) + (D p - (D p)ᵀ) + μ • 1) x i =
      agentMatCLM ((C p)ᵀ * (C p) + μ • 1) x i + agentMatCLM (D p - (D p)ᵀ) x i := by
    rw [add_right_comm ((C p)ᵀ * (C p)) (D p - (D p)ᵀ) (μ • 1), agentMatCLM_add,
      add_apply, PiLp.add_apply]
  rw [hS_block, surrogatePseudoGradient_apply, PiLp.add_apply, PiLp.add_apply, hmat]; abel

/-- Every surrogate parametric game with nonnegative FICNN weights (`∀ p, (net p).IsNonnegWeights`)
and zero diagonal blocks (`∀ p i, agentBlock (D p) i i = 0`) satisfies `IsParametricMonotoneGame μ`
for all parameter vectors `p`. -/
theorem isParametricMonotoneGame_surrogateParametricCost
    (hW : ∀ p, (net p).IsNonnegWeights) (hD : ∀ p i, agentBlock (D p) i i = 0) :
    IsParametricMonotoneGame μ (surrogateParametricCost μ net C D q φ) := by
  rw [isParametricMonotoneGame_iff]
  intro p x y
  rw [pseudoGradient_surrogateParametricCost μ net C D q φ (hD p) x,
    pseudoGradient_surrogateParametricCost μ net C D q φ (hD p) y]
  let A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ :=
    (C p)ᵀ * (C p) + (D p - (D p)ᵀ) + μ • 1
  have hsub : surrogatePseudoGradient (net p) A (q p) x -
        surrogatePseudoGradient (net p) A (q p) y =
      agentMatCLM A (x - y) +
        (gradient (ficnnAgentPotential (net p)) x - gradient (ficnnAgentPotential (net p)) y) := by
    simp only [surrogatePseudoGradient_apply, map_sub]; abel
  rw [hsub, inner_add_left]
  let w : EuclideanSpace ℝ (Fin (totalDim n)) := agentFinEquiv n (x - y)
  have hC : 0 ≤ ⟪((C p)ᵀ * (C p)).toEuclideanLin w, w⟫_ℝ := by
    have hmul : ((C p)ᵀ * (C p)).toEuclideanLin w =
        (C p)ᵀ.toEuclideanLin ((C p).toEuclideanLin w) :=
      WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec w.ofLp (C p)ᵀ (C p)).symm
    rw [hmul, real_inner_comm, Matrix.inner_toEuclideanLin_eq_inner_transpose, transpose_transpose,
      real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hS : ⟪(D p - (D p)ᵀ).toEuclideanLin w, w⟫_ℝ = 0 := by
    have hskew : ⟪w, (D p - (D p)ᵀ).toEuclideanLin w⟫_ℝ =
        -⟪(D p - (D p)ᵀ).toEuclideanLin w, w⟫_ℝ := by
      rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, transpose_sub, transpose_transpose,
        show (D p)ᵀ - D p = -(D p - (D p)ᵀ) by abel, map_neg, LinearMap.neg_apply, inner_neg_left]
    rw [real_inner_comm] at hskew; linarith
  have hμ_term : ⟪(μ • (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)).toEuclideanLin w,
      w⟫_ℝ = μ * ‖x - y‖ ^ 2 := by
    have hone : (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ).toEuclideanLin w = w :=
      WithLp.ofLp_injective 2 (Matrix.one_mulVec w.ofLp)
    rw [map_smul, LinearMap.smul_apply, hone, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_agentFinEquiv]
  have hmat_inner : μ * ‖x - y‖ ^ 2 ≤ ⟪agentMatCLM A (x - y), x - y⟫_ℝ := by
    rw [inner_agentMatCLM]
    change μ * ‖x - y‖ ^ 2 ≤ ⟪A.toEuclideanLin w, w⟫_ℝ
    have hA_lin : A.toEuclideanLin w =
        ((C p)ᵀ * (C p)).toEuclideanLin w + (D p - (D p)ᵀ).toEuclideanLin w +
          (μ • (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)).toEuclideanLin w := by
      simp only [A, map_add, LinearMap.add_apply]
    rw [hA_lin, inner_add_left, inner_add_left, hS, hμ_term]; linarith
  have hgrad_mono : 0 ≤
      ⟪gradient (ficnnAgentPotential (net p)) x - gradient (ficnnAgentPotential (net p)) y,
        x - y⟫_ℝ :=
    ((convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
      (fun z _ ↦ (differentiable_ficnnAgentPotential (net p) z).hasGradientAt)).mp
      (convexOn_ficnnAgentPotential (net p) (hW p))) y (Set.mem_univ y) x (Set.mem_univ x)
  linarith

/-- For every parameter vector `p` with `∀ i, agentBlock (D p) i i = 0`, the pseudogradient
`x ↦ pseudoGradient (surrogateParametricCost μ net C D q φ) x p` is Lipschitz continuous with
constant `(net p).softplusLipschitzBound + ‖(C p)ᵀ * (C p) + (D p - (D p)ᵀ) + μ • 1‖`
(`\eqref{eq:L(p)}`). -/
theorem lipschitzWith_pseudoGradient_surrogateParametricCost
    {p : EuclideanSpace ℝ (Fin m)} (hD : ∀ i : Fin N, agentBlock (D p) i i = 0) :
    LipschitzWith
      (Real.toNNReal (surrogateLipschitzBound (net p)
        ((C p)ᵀ * (C p) + (D p - (D p)ᵀ) + μ • 1)))
      (fun x ↦ pseudoGradient (surrogateParametricCost μ net C D q φ) x p) := by
  have hfun : (fun x ↦ pseudoGradient (surrogateParametricCost μ net C D q φ) x p) =
      surrogatePseudoGradient (net p) ((C p)ᵀ * (C p) + (D p - (D p)ᵀ) + μ • 1) (q p) :=
    funext fun x ↦ pseudoGradient_surrogateParametricCost μ net C D q φ hD x
  rw [hfun]
  exact lipschitzWith_surrogatePseudoGradient (net p)
    ((C p)ᵀ * (C p) + (D p - (D p)ᵀ) + μ • 1) (q p)

/-- Norm-form Lipschitz inequality for `pseudoGradient (surrogateParametricCost ...)`
(`\eqref{eq:L(p)}`). -/
theorem norm_pseudoGradient_surrogateParametricCost_sub_le
    {p : EuclideanSpace ℝ (Fin m)} (hD : ∀ i : Fin N, agentBlock (D p) i i = 0)
    (x y : AgentSpace n) :
    ‖pseudoGradient (surrogateParametricCost μ net C D q φ) x p -
        pseudoGradient (surrogateParametricCost μ net C D q φ) y p‖ ≤
      ((net p).softplusLipschitzBound +
        ‖(C p)ᵀ * (C p) + (D p - (D p)ᵀ) + μ • 1‖) * ‖x - y‖ := by
  rw [pseudoGradient_surrogateParametricCost μ net C D q φ hD x,
    pseudoGradient_surrogateParametricCost μ net C D q φ hD y]
  exact norm_surrogatePseudoGradient_sub_le (net p)
    ((C p)ᵀ * (C p) + (D p - (D p)ᵀ) + μ • 1) (q p) x y

/-- When `0 < μ`, `∀ p, (net p).IsNonnegWeights`, and `∀ p i, agentBlock (D p) i i = 0`, the
surrogate parametric game admits a unique unconstrained Nash equilibrium at every parameter `p`. -/
theorem existsUnique_isUnconstrainedNE_surrogateParametricCost (hμ : 0 < μ)
    (hW : ∀ p, (net p).IsNonnegWeights) (hD : ∀ p i, agentBlock (D p) i i = 0)
    (p : EuclideanSpace ℝ (Fin m)) :
    ∃! xStar : AgentSpace n, IsUnconstrainedNE (surrogateParametricCost μ net C D q φ) p xStar :=
  existsUnique_isUnconstrainedNE_of_stronglyMonotone hμ
    (lipschitzWith_pseudoGradient_surrogateParametricCost μ net C D q φ (hD p)).continuous
    (fun i x ↦ differentiable_surrogateParametricCost_agentUpdate μ net C D q φ i x p)
    (isParametricMonotoneGame_surrogateParametricCost μ net C D q φ hW hD)

/-- When `0 < μ`, `∀ p, (net p).IsNonnegWeights`, and `∀ p i, agentBlock (D p) i i = 0`, the
surrogate parametric game admits a unique variational GNE on every nonempty closed convex shared
constraint set `X` at every parameter `p`. -/
theorem existsUnique_isVariationalGNE_surrogateParametricCost (hμ : 0 < μ)
    (hW : ∀ p, (net p).IsNonnegWeights) (hD : ∀ p i, agentBlock (D p) i i = 0)
    {X : Set (AgentSpace n)} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (p : EuclideanSpace ℝ (Fin m)) :
    ∃! xStar : AgentSpace n, IsVariationalGNE (surrogateParametricCost μ net C D q φ) X p xStar :=
  existsUnique_isVariationalGNE_of_isParametricMonotoneGame hμ hne hclosed hconv
    (lipschitzWith_pseudoGradient_surrogateParametricCost μ net C D q φ
      (hD p)).continuous.continuousOn
    (isParametricMonotoneGame_surrogateParametricCost μ net C D q φ hW hD)

end ParametricCost

end SurrogatePseudoGradient

/-! ### 3. Concrete Non-Degenerate 2-Player, 2D-per-Player Intended-Domain Witness -/

section Witness

private def witnessNet (p : EuclideanSpace ℝ (Fin 2)) :
    Ficnn (k := 1) (totalDim (![2, 2] : Fin 2 → ℕ)) 1 (![2, 2] : Fin 2 → ℕ) where
  firstSkip := Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0
  firstBias := fun _ ↦ p 0
  interWeight := fun _ ↦ Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  interSkip := fun _ ↦ 0
  interBias := fun _ ↦ 0
  outWeight := Matrix.of fun _ _ ↦ 1
  outSkip := 0
  outBias := fun _ ↦ p 1

private def witnessD (_ : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin (totalDim (![2, 2] : Fin 2 → ℕ)))
      (Fin (totalDim (![2, 2] : Fin 2 → ℕ))) ℝ :=
  matrixOfBlocks (n := (![2, 2] : Fin 2 → ℕ)) fun i j ↦
    if i = 0 ∧ j = 1 then Matrix.of fun r c ↦ if r.val = c.val then 1 else 0 else 0

private def witnessQ (p : EuclideanSpace ℝ (Fin 2)) : AgentSpace (![2, 2] : Fin 2 → ℕ) :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun r ↦
    if hr : r.val < 2 then (if i = 0 then p ⟨r.val, hr⟩ else -p ⟨r.val, hr⟩) else 0

/-- Concrete non-degenerate 2-player, 2D-per-player (`N = 2`, `n = ![2, 2]`, `totalDim n = 4`,
`m = 2`), 2-layer (`k = 1`, hidden widths `![2, 2]`) Softplus-FICNN surrogate game witness with
`μ = 1 / 2 > 0`, positive `softplusLipschitzBound`, nonzero skew-symmetric coupling
`D p - (D p)ᵀ ≠ 0`, `IsParametricMonotoneGame (1 / 2)`, positive `surrogateLipschitzBound`,
unique unconstrained NE, and unique variational GNE on the unit ball. -/
theorem exists_nondegenerate_surrogateParametricGame_witness :
    let n : Fin 2 → ℕ := ![2, 2]
    let width : Fin 2 → ℕ := ![2, 2]
    totalDim n = 4 ∧
    ∃ (net : EuclideanSpace ℝ (Fin 2) → Ficnn (k := 1) (totalDim n) 1 width)
      (C D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
      (q : EuclideanSpace ℝ (Fin 2) → AgentSpace n)
      (φ : (i : Fin 2) → EuclideanSpace ℝ (OtherIdx n i) → EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ p, (net p).IsNonnegWeights) ∧
      (∀ p, 0 < (net p).softplusLipschitzBound) ∧
      (∀ p i, agentBlock (D p) i i = 0) ∧
      (∀ p, D p - (D p)ᵀ ≠ 0) ∧
      IsParametricMonotoneGame (1 / 2 : ℝ) (surrogateParametricCost (1 / 2) net C D q φ) ∧
      (∀ p, 0 < surrogateLipschitzBound (net p)
        ((C p)ᵀ * (C p) + (D p - (D p)ᵀ) + (1 / 2 : ℝ) • 1)) ∧
      (∀ p, LipschitzWith
        (Real.toNNReal (surrogateLipschitzBound (net p)
          ((C p)ᵀ * (C p) + (D p - (D p)ᵀ) + (1 / 2 : ℝ) • 1)))
        (fun x ↦ pseudoGradient (surrogateParametricCost (1 / 2) net C D q φ) x p)) ∧
      (∀ p, ∃! xStar : AgentSpace n,
        IsUnconstrainedNE (surrogateParametricCost (1 / 2) net C D q φ) p xStar) ∧
      (∀ p, ∃! xStar : AgentSpace n,
        IsVariationalGNE (surrogateParametricCost (1 / 2) net C D q φ)
          (Metric.closedBall 0 1) p xStar) := by
  let n : Fin 2 → ℕ := ![2, 2]
  have hW : ∀ p, (witnessNet p).IsNonnegWeights := fun p ↦
    ⟨fun _ i j ↦ by simp only [witnessNet, Matrix.of_apply]; split_ifs <;> norm_num,
      fun _ _ ↦ zero_le_one⟩
  have hLpos : ∀ p, 0 < (witnessNet p).softplusLipschitzBound := fun p ↦ by
    have hf_ne : (witnessNet p).firstSkip ≠ 0 := fun h0 ↦
      one_ne_zero (congrArg (fun M ↦ M ⟨0, by decide⟩ ⟨0, by decide⟩) h0)
    have hj0_pos : 0 < (witnessNet p).jacobianBound 0 :=
      (Ficnn.jacobianBound_zero _).symm ▸ norm_pos_iff.mpr hf_ne
    have hw_ne : (witnessNet p).interWeight 0 ≠ 0 := fun h0 ↦
      one_ne_zero (congrArg (fun M ↦ M ⟨0, by decide⟩ ⟨0, by decide⟩) h0)
    have hj1_pos : 0 < (witnessNet p).jacobianBound (0 : Fin 1).succ := by
      rw [Ficnn.jacobianBound_succ]
      exact add_pos_of_pos_of_nonneg (mul_pos (norm_pos_iff.mpr hw_ne) hj0_pos) (norm_nonneg _)
    have hh1_pos : 0 < (witnessNet p).hessianBound (Fin.last 1) := by
      rw [show Fin.last 1 = (0 : Fin 1).succ from rfl, Ficnn.hessianBound_succ]
      exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (sq_pos_of_pos hj1_pos))
        (mul_nonneg (norm_nonneg _) ((witnessNet p).hessianBound_nonneg _))
    have hout_ne : WithLp.toLp 2 ((witnessNet p).outWeight 0) ≠ 0 := fun h0 ↦
      one_ne_zero (congrArg (fun v : EuclideanSpace ℝ _ ↦ v.ofLp ⟨0, by decide⟩) h0)
    rw [Ficnn.softplusLipschitzBound_def]
    exact mul_pos (norm_pos_iff.mpr hout_ne) hh1_pos
  have hD : ∀ p i, agentBlock (witnessD p) i i = 0 := fun p i ↦ by
    ext r c; fin_cases i <;> simp [witnessD]
  have hskew : ∀ p, witnessD p - (witnessD p)ᵀ ≠ 0 := fun p hzero ↦ by
    have hblk := congrArg
      (fun M ↦ agentBlock (n := n) M 0 1 ⟨0, by decide⟩ ⟨0, by decide⟩) hzero
    simp only [witnessD, n, agentBlock_sub, agentBlock_transpose, agentBlock_matrixOfBlocks,
      agentBlock_zero, Fin.isValue, and_self, ↓reduceIte, one_ne_zero, false_and,
      transpose_zero] at hblk
    change (1 : ℝ) - 0 = 0 at hblk; norm_num at hblk
  refine ⟨by decide, witnessNet, (fun _ ↦ 1), witnessD, witnessQ, (fun _ _ _ ↦ 0),
    hW, hLpos, hD, hskew,
    isParametricMonotoneGame_surrogateParametricCost (1 / 2) witnessNet (fun _ ↦ 1)
      witnessD witnessQ (fun _ _ _ ↦ 0) hW hD,
    fun p ↦ add_pos_of_pos_of_nonneg (hLpos p) (norm_nonneg _),
    fun p ↦ lipschitzWith_pseudoGradient_surrogateParametricCost (1 / 2) witnessNet (fun _ ↦ 1)
      witnessD witnessQ (fun _ _ _ ↦ 0) (hD p),
    fun p ↦ existsUnique_isUnconstrainedNE_surrogateParametricCost (1 / 2) witnessNet
      (fun _ ↦ 1) witnessD witnessQ (fun _ _ _ ↦ 0) (by norm_num) hW hD p,
    fun p ↦ existsUnique_isVariationalGNE_surrogateParametricCost (1 / 2) witnessNet
      (fun _ ↦ 1) witnessD witnessQ (fun _ _ _ ↦ 0) (by norm_num) hW hD
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isClosed_closedBall
      (convex_closedBall 0 1) p⟩

end Witness

end Papers.arxiv_2609_02494
