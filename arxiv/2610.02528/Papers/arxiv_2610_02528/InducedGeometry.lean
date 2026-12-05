module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ouns El Harzli, Yudong Cao, "Autoregressive
   Differentiable Method for Integer Programming", arXiv:2610.02528 (v1),
   https://arxiv.org/abs/2610.02528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02528.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Induced Decision-Space Geometry of Autoregressive Trajectories (Theorem 2)

This module formalizes Theorem 2
and the rank-2 symmetric distinguishing matrix construction from
Section 4.8 and Appendix E of Ouns El Harzli and Yudong Cao,
*Autoregressive Differentiable Method for Integer Programming* (`arXiv:2610.02528v1`),
under standard Lean axioms:

1. **Induced Decision-Space Dynamics (Theorem 2)**:
   - Coordinate Jacobian matrix `rolloutJacobianMat xMap θ : Matrix (Fin n) (Fin p) ℝ` and
     symmetric positive-semidefinite induced trajectory kernel
     `inducedKernelMat J = J * Jᵀ : Matrix (Fin n) (Fin n) ℝ`.
   - Hilbert-space and coordinate chain-rule gradient identity
     $\nabla_\theta (F \circ \tilde{x})(\theta) =
     J_\theta^\top \nabla_{\tilde{x}} F(\tilde{x}_\theta)$
     and continuous-time gradient-ascent dynamics
     $\dot{\tilde{x}} = K_\theta \nabla_{\tilde{x}} F(\tilde{x})$
     (`induced_decision_space_dynamics`), together with specialization to the Phase 2 Lagrangian
     penalized objective
     $F_\lambda(\tilde{x}) = \tilde{x}^\top Q \tilde{x} - \lambda \Phi(\tilde{x})$
     away from active constraint kinks (`induced_decision_space_dynamics_penalizedBQIP`).
2. **Symmetric Matrix Realizing Any Distinguishing Gradient**:
   - Explicit rank-2 symmetric matrix construction `realizeGradSymMatrix` satisfying $S x = g$
     for every $x \neq 0$, yielding $Q = \frac{1}{2} S$ with gradient $g$ at $x$
     (`hasGradientAt_bqipObj_half_realizeGradSymMatrix`).

See `QKBlockDecomposition` for the $(W_Q, W_K, \theta_{\mathrm{rest}})$ Jacobian block
rescaling decomposition, `TransformerSmoothness` for joint parameter-space smoothness, and
`UniversalTheorem3` for universal Theorem 3.

## Main declarations

- `rolloutJacobianMat`, `inducedKernelMat`, `inducedKernelMat_posSemidef`: coordinate Jacobian
  matrix and positive-semidefinite induced kernel $K_\theta = J_\theta J_\theta^\top$.
- `grad_comp_eq_transpose_mulVec`, `induced_decision_space_dynamics`,
  `induced_decision_space_dynamics_penalizedBQIP`: Theorem 2.
- `realizeGradSymMatrix`, `realizeGradSymMatrix_mulVec`,
  `hasGradientAt_bqipObj_half_realizeGradSymMatrix`: symmetric matrix realizing distinguishing
  gradients.

## Source correspondence

- `iclr2027_conference.tex`:
  `rolloutJacobianMat`, `inducedKernelMat`, `inducedKernelMat_posSemidef`,
  `grad_comp_eq_transpose_mulVec`, `induced_decision_space_dynamics`,
  `induced_decision_space_dynamics_penalizedBQIP`.
- `iclr2027_conference.tex`:
  `realizeGradSymMatrix`, `realizeGradSymMatrix_mulVec`,
  `hasGradientAt_bqipObj_half_realizeGradSymMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_02528

open Matrix Optimization Real Set
open scoped BigOperators InnerProduct Topology

/-! ### Section 1: Induced Decision-Space Dynamics (Theorem 2) -/

section InducedFlow

/-- Coordinate Jacobian matrix $J_\theta = \partial \tilde{x}_\theta / \partial \theta \in
\mathbb{R}^{n \times p}$ of a rollout map
`xMap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)` at parameter `θ`. -/
noncomputable def rolloutJacobianMat {p n : ℕ}
    (xMap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin p)) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ xMap θ (EuclideanSpace.single j 1)).ofLp i

/-- Definitional unfolding of `rolloutJacobianMat`. -/
lemma rolloutJacobianMat_def {p n : ℕ}
    (xMap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin p)) :
    rolloutJacobianMat xMap θ =
      Matrix.of fun i j ↦ (fderiv ℝ xMap θ (EuclideanSpace.single j 1)).ofLp i := by rfl

/-- Entrywise evaluation of `rolloutJacobianMat`. -/
@[simp, grind =]
lemma rolloutJacobianMat_apply {p n : ℕ}
    (xMap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin p)) (i : Fin n) (j : Fin p) :
    rolloutJacobianMat xMap θ i j = (fderiv ℝ xMap θ (EuclideanSpace.single j 1)).ofLp i := by rfl

/-- Entrywise evaluation of `rolloutJacobianMat` given `HasFDerivAt xMap J θ`. -/
lemma rolloutJacobianMat_apply_of_hasFDerivAt {p n : ℕ}
    {xMap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {θ : EuclideanSpace ℝ (Fin p)} (hx : HasFDerivAt xMap J θ) (i : Fin n) (j : Fin p) :
    rolloutJacobianMat xMap θ i j = (J (EuclideanSpace.single j 1)).ofLp i := by
  rw [rolloutJacobianMat_apply, hx.fderiv]

private lemma euclidean_eq_sum_single {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    u = ∑ j : Fin p, u.ofLp j • EuclideanSpace.single j 1 := by
  apply WithLp.ofLp_injective
  ext k
  simp [WithLp.ofLp_sum, WithLp.ofLp_smul, EuclideanSpace.single, Pi.single_apply]

private lemma inner_single_left {p : ℕ} (j : Fin p) (w : EuclideanSpace ℝ (Fin p)) :
    inner ℝ (EuclideanSpace.single j (1 : ℝ)) w = w.ofLp j := by
  simp [PiLp.inner_apply, EuclideanSpace.single]

/-- Matrix-vector action of `rolloutJacobianMat` agrees with the Fréchet derivative `J`. -/
theorem rolloutJacobianMat_mulVec_of_hasFDerivAt {p n : ℕ}
    {xMap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {θ : EuclideanSpace ℝ (Fin p)} (hx : HasFDerivAt xMap J θ)
    (u : EuclideanSpace ℝ (Fin p)) :
    rolloutJacobianMat xMap θ *ᵥ u.ofLp = (J u).ofLp := by
  conv_rhs => rw [euclidean_eq_sum_single u]
  rw [map_sum]
  ext i
  simp only [mulVec, dotProduct, rolloutJacobianMat_apply_of_hasFDerivAt hx, WithLp.ofLp_sum,
    Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Matrix-vector action of `(rolloutJacobianMat xMap θ)ᵀ` agrees with the Hilbert-space
adjoint `J†`. -/
theorem rolloutJacobianMat_transpose_mulVec_of_hasFDerivAt {p n : ℕ}
    {xMap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {θ : EuclideanSpace ℝ (Fin p)} (hx : HasFDerivAt xMap J θ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (rolloutJacobianMat xMap θ)ᵀ *ᵥ v.ofLp = ((J†) v).ofLp := by
  ext j
  rw [← inner_single_left j ((J†) v), ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVec, dotProduct,
    transpose_apply, rolloutJacobianMat_apply_of_hasFDerivAt hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Induced decision-space kernel $K_\theta = J_\theta J_\theta^\top \in \mathbb{R}^{n \times
n}$. -/
def inducedKernelMat {n p : ℕ} (J : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  J * Jᵀ

/-- Definitional unfolding of `inducedKernelMat`. -/
lemma inducedKernelMat_def {n p : ℕ} (J : Matrix (Fin n) (Fin p) ℝ) :
    inducedKernelMat J = J * Jᵀ := by rfl

/-- Entrywise expansion of `inducedKernelMat`. -/
@[simp, grind =]
lemma inducedKernelMat_apply {n p : ℕ} (J : Matrix (Fin n) (Fin p) ℝ) (i k : Fin n) :
    inducedKernelMat J i k = ∑ j : Fin p, J i j * J k j := by
  simp [inducedKernelMat_def, Matrix.mul_apply]

/-- The induced kernel $K_\theta = J_\theta J_\theta^\top$ is symmetric. -/
theorem inducedKernelMat_isSymm {n p : ℕ} (J : Matrix (Fin n) (Fin p) ℝ) :
    (inducedKernelMat J).IsSymm := by
  rw [IsSymm, inducedKernelMat_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Quadratic form identity $v^\top K_\theta v = (J_\theta^\top v)^\top (J_\theta^\top v)$
(`\label{thm:induced-flow}` proof). -/
theorem dotProduct_inducedKernelMat_mulVec {n p : ℕ} (J : Matrix (Fin n) (Fin p) ℝ)
    (v : Fin n → ℝ) :
    v ⬝ᵥ (inducedKernelMat J *ᵥ v) = (Jᵀ *ᵥ v) ⬝ᵥ (Jᵀ *ᵥ v) := by
  rw [inducedKernelMat_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

/-- Euclidean norm-square identity $v^\top K_\theta v = \|J_\theta^\top v\|_2^2 \ge 0$
(`\label{thm:induced-flow}` proof). -/
theorem dotProduct_inducedKernelMat_mulVec_eq_norm_sq {n p : ℕ} (J : Matrix (Fin n) (Fin p) ℝ)
    (v : Fin n → ℝ) :
    v ⬝ᵥ (inducedKernelMat J *ᵥ v) = ‖WithLp.toLp 2 (Jᵀ *ᵥ v)‖ ^ 2 := by
  rw [dotProduct_inducedKernelMat_mulVec, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

/-- The induced kernel $K_\theta = J_\theta J_\theta^\top$ is positive semidefinite
(`Matrix.PosSemidef`). -/
theorem inducedKernelMat_posSemidef {n p : ℕ} (J : Matrix (Fin n) (Fin p) ℝ) :
    (inducedKernelMat J).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (inducedKernelMat_isSymm J) fun v ↦ by
    change 0 ≤ v ⬝ᵥ (inducedKernelMat J *ᵥ v)
    rw [dotProduct_inducedKernelMat_mulVec_eq_norm_sq]
    positivity

/-- $J_\theta J_\theta^\top = 0$ if and only if $J_\theta = 0$. -/
theorem inducedKernelMat_eq_zero_iff {n p : ℕ} (J : Matrix (Fin n) (Fin p) ℝ) :
    inducedKernelMat J = 0 ↔ J = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [inducedKernelMat_def, h]⟩
  ext i j
  have hdiag : inducedKernelMat J i i = 0 := by rw [h]; rfl
  rw [inducedKernelMat_apply,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_self_nonneg _)] at hdiag
  exact mul_self_eq_zero.mp (hdiag j (Finset.mem_univ j))

/-- Chain rule for gradients in Hilbert space: $\nabla_\theta (F \circ \tilde{x})(\theta) =
J_\theta^\dagger \nabla_{\tilde{x}} F(\tilde{x}(\theta))$. -/
theorem hasGradientAt_comp_adjoint {p n : ℕ}
    {xMap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {J : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {gradX : EuclideanSpace ℝ (Fin n)} {θ : EuclideanSpace ℝ (Fin p)}
    (hx : HasFDerivAt xMap J θ) (hF : HasGradientAt F gradX (xMap θ)) :
    HasGradientAt (F ∘ xMap) ((J†) gradX) θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hF ⊢
  have hcomp : HasFDerivAt (F ∘ xMap)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) gradX).comp J) θ :=
    hF.comp θ hx
  convert hcomp using 1
  ext u
  simp [ContinuousLinearMap.adjoint_inner_left]

/-- Coordinate chain-rule gradient identity
$\nabla_\theta (F \circ \tilde{x})(\theta) = J_\theta^\top \nabla_{\tilde{x}} F(\tilde{x}(\theta))$
(`\label{thm:induced-flow}` proof). -/
theorem grad_comp_eq_transpose_mulVec {p n : ℕ}
    {xMap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {J : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {gradθ : EuclideanSpace ℝ (Fin p)} {gradX : EuclideanSpace ℝ (Fin n)}
    {θ : EuclideanSpace ℝ (Fin p)}
    (hgradθ : HasGradientAt (F ∘ xMap) gradθ θ)
    (hx : HasFDerivAt xMap J θ)
    (hgradX : HasGradientAt F gradX (xMap θ)) :
    gradθ.ofLp = (rolloutJacobianMat xMap θ)ᵀ *ᵥ gradX.ofLp := by
  have hunique := hgradθ.unique (hasGradientAt_comp_adjoint hx hgradX)
  rw [hunique, rolloutJacobianMat_transpose_mulVec_of_hasFDerivAt hx]

/-- **Theorem 2**:
Under continuous-time parameter-space gradient ascent
$\dot{\theta}(t) = \nabla_\theta F(\tilde{x}_{\theta(t)})$,
the induced trajectory $\tilde{x}(t) = \tilde{x}_{\theta(t)}$ in relaxed decision space satisfies
$$\dot{\tilde{x}}(t) = K_{\theta(t)} \nabla_{\tilde{x}} F(\tilde{x}(t)), \qquad
K_{\theta(t)} := J_{\theta(t)} J_{\theta(t)}^\top \succeq 0.$$ -/
theorem induced_decision_space_dynamics {p n : ℕ}
    {θ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xMap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {J : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {gradθ : EuclideanSpace ℝ (Fin p)} {gradX : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hθ : HasDerivAt θ gradθ t)
    (hgradθ : HasGradientAt (F ∘ xMap) gradθ (θ t))
    (hxMap : HasFDerivAt xMap J (θ t))
    (hgradX : HasGradientAt F gradX (xMap (θ t))) :
    HasDerivAt (fun s ↦ (xMap (θ s)).ofLp)
      (inducedKernelMat (rolloutJacobianMat xMap (θ t)) *ᵥ gradX.ofLp) t ∧
      (inducedKernelMat (rolloutJacobianMat xMap (θ t))).PosSemidef := by
  refine ⟨?_, inducedKernelMat_posSemidef _⟩
  have hchain : HasDerivAt (fun s ↦ xMap (θ s)) (J gradθ) t := hxMap.comp_hasDerivAt t hθ
  have hofLp : HasDerivAt (fun s ↦ (xMap (θ s)).ofLp) (J gradθ).ofLp t :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
      t hchain
  have hvel : (J gradθ).ofLp =
      inducedKernelMat (rolloutJacobianMat xMap (θ t)) *ᵥ gradX.ofLp := by
    rw [← rolloutJacobianMat_mulVec_of_hasFDerivAt hxMap gradθ,
      grad_comp_eq_transpose_mulVec hgradθ hxMap hgradX, inducedKernelMat_def,
      Matrix.mulVec_mulVec]
  rwa [hvel] at hofLp

/-- Gradient of the linear functional `y ↦ c ⬝ᵥ y.ofLp` in Euclidean space. -/
theorem hasGradientAt_dotProduct_const {n : ℕ} (c : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ c ⬝ᵥ y.ofLp) (WithLp.toLp 2 c) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 c)
  have hL : ∀ y : EuclideanSpace ℝ (Fin n), L y = c ⬝ᵥ y.ofLp := by
    intro y
    simp [L, PiLp.inner_apply, dotProduct, mul_comm]
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ c ⬝ᵥ y.ofLp) = L :=
    funext fun y ↦ (hL y).symm
  rw [hfun]
  exact L.hasFDerivAt

/-- Gradient of the quadratic form `y ↦ bqipObj Q y.ofLp` in Euclidean space. -/
theorem hasGradientAt_bqipObj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ bqipObj Q y.ofLp)
      (WithLp.toLp 2 ((Q + Qᵀ) *ᵥ x.ofLp)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hdiff : ∀ h : EuclideanSpace ℝ (Fin n),
      bqipObj Q (x + h).ofLp - bqipObj Q x.ofLp -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (WithLp.toLp 2 ((Q + Qᵀ) *ᵥ x.ofLp))) h =
        bqipObj Q h.ofLp := by
    intro h
    have hcross : ∑ i : Fin n, h.ofLp i * (Qᵀ *ᵥ x.ofLp) i =
        ∑ i : Fin n, x.ofLp i * (Q *ᵥ h.ofLp) i := by
      change h.ofLp ⬝ᵥ (Qᵀ *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (Q *ᵥ h.ofLp)
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    simp only [bqipObj_def, WithLp.ofLp_add, Matrix.mulVec_add,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.add_mulVec, dotProduct, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    linarith [hcross]
  simp_rw [hdiff]
  set C : ℝ := ∑ i : Fin n, ∑ j : Fin n, |Q i j|
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC : ∀ h : EuclideanSpace ℝ (Fin n), ‖bqipObj Q h.ofLp‖ ≤ C * ‖h‖ ^ 2 := fun h ↦ by
    rw [bqipObj_eq_sum, Real.norm_eq_abs]
    calc |∑ i : Fin n, ∑ j : Fin n, Q i j * (h.ofLp i * h.ofLp j)|
        ≤ ∑ i : Fin n, |∑ j : Fin n, Q i j * (h.ofLp i * h.ofLp j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |Q i j * (h.ofLp i * h.ofLp j)| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |Q i j| * ‖h‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          have hprod : |h.ofLp i| * |h.ofLp j| ≤ ‖h‖ ^ 2 := by
            rw [sq]
            exact mul_le_mul (PiLp.norm_apply_le h i) (PiLp.norm_apply_le h j)
              (abs_nonneg _) (norm_nonneg h)
          exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
      _ = C * ‖h‖ ^ 2 := by simp [C, Finset.sum_mul]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n))
    (div_pos hε (add_pos_of_nonneg_of_pos hC0 zero_lt_one))] with h hh
  rw [mem_ball_zero_iff] at hh
  calc ‖bqipObj Q h.ofLp‖ ≤ C * ‖h‖ * ‖h‖ := by simpa [sq, mul_assoc] using hC h
    _ ≤ (C + 1) * (ε / (C + 1)) * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        exact mul_le_mul (by linarith) hh.le (norm_nonneg h) (by positivity)
    _ = ε * ‖h‖ := by field_simp [(add_pos_of_nonneg_of_pos hC0 zero_lt_one).ne']

/-- Explicit gradient of the Phase 2 Lagrangian penalized objective
$F_\lambda(\tilde{x}) = \tilde{x}^\top Q \tilde{x} - \lambda \Phi(\tilde{x})$ away from the
active boundaries $(A \tilde{x})_j = b_j$. -/
theorem hasGradientAt_penalizedBQIPObj {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hnonkink : ∀ j : Fin m, (A *ᵥ x.ofLp) j ≠ b j) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ penalizedBQIPObj Q A b lam y.ofLp)
      (WithLp.toLp 2 ((Q + Qᵀ) *ᵥ x.ofLp -
        lam • (Aᵀ *ᵥ fun j : Fin m ↦ if 0 < (A *ᵥ x.ofLp - b) j then 1 else 0))) x := by
  let s : Fin m → ℝ := fun j ↦ if 0 < (A *ᵥ x.ofLp - b) j then 1 else 0
  let gPen : Fin n → ℝ := Aᵀ *ᵥ s
  have hlin_row : ∀ j : Fin m,
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (A *ᵥ y.ofLp - b) j)
        (WithLp.toLp 2 (fun i ↦ A j i)) x := by
    intro j
    have hdot : (fun y : EuclideanSpace ℝ (Fin n) ↦ (A *ᵥ y.ofLp - b) j) =
        fun y ↦ (fun i ↦ A j i) ⬝ᵥ y.ofLp - b j := by
      ext y; simp [mulVec, dotProduct]
    rw [hdot, hasGradientAt_iff_hasFDerivAt]
    simpa [hasGradientAt_iff_hasFDerivAt] using
      (hasGradientAt_dotProduct_const (fun i ↦ A j i) x).hasFDerivAt.sub_const (b j)
  have hrelu_row : ∀ j : Fin m,
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.relu ((A *ᵥ y.ofLp - b) j))
        (WithLp.toLp 2 (fun i ↦ s j * A j i)) x := by
    intro j
    have hne : (A *ᵥ x.ofLp - b) j ≠ 0 := sub_ne_zero.mpr (hnonkink j)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsj : s j = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hlt.le h)
      have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.relu ((A *ᵥ y.ofLp - b) j)) =ᶠ[𝓝 x]
          fun _ ↦ (0 : ℝ) := by
        have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (A *ᵥ y.ofLp - b) j) x :=
          (hlin_row j).continuousAt
        filter_upwards [hcont.eventually (Iio_mem_nhds hlt)] with y hy
        rw [Real.relu_def, max_eq_left (le_of_lt hy)]
      have hzero : HasGradientAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))
          (0 : EuclideanSpace ℝ (Fin n)) x := by
        rw [hasGradientAt_iff_hasFDerivAt, map_zero]
        exact hasFDerivAt_const (0 : ℝ) x
      have hgr : (WithLp.toLp 2 (fun i ↦ s j * A j i)) = (0 : EuclideanSpace ℝ (Fin n)) := by
        apply WithLp.ofLp_injective; ext i; simp [hsj]
      rw [hgr]
      exact hzero.congr_of_eventuallyEq hev
    · have hsj : s j = 1 := ite_eq_left_iff.mpr fun h ↦ False.elim (h hgt)
      have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.relu ((A *ᵥ y.ofLp - b) j)) =ᶠ[𝓝 x]
          fun y : EuclideanSpace ℝ (Fin n) ↦ (A *ᵥ y.ofLp - b) j := by
        have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (A *ᵥ y.ofLp - b) j) x :=
          (hlin_row j).continuousAt
        filter_upwards [hcont.eventually (Ioi_mem_nhds hgt)] with y hy
        rw [Real.relu_def, max_eq_right (le_of_lt hy)]
      have hgr : (WithLp.toLp 2 (fun i ↦ s j * A j i)) = WithLp.toLp 2 (fun i ↦ A j i) := by
        apply WithLp.ofLp_injective; ext i; simp [hsj]
      rw [hgr]
      exact (hlin_row j).congr_of_eventuallyEq hev
  have hpen : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ violationPenalty A b y.ofLp)
      (WithLp.toLp 2 gPen) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsum : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin m, Real.relu ((A *ᵥ y.ofLp - b) j))
        (∑ j : Fin m, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (WithLp.toLp 2 (fun i ↦ s j * A j i))) x :=
      HasFDerivAt.fun_sum fun j _ ↦ (hrelu_row j).hasFDerivAt
    have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ violationPenalty A b y.ofLp) =
        fun y ↦ ∑ j : Fin m, Real.relu ((A *ᵥ y.ofLp - b) j) := by
      ext y; exact violationPenalty_def A b y.ofLp
    rw [hfun]
    convert hsum using 1
    ext u
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, gPen, mulVec, dotProduct, transpose_apply, sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  have hobj : (fun y : EuclideanSpace ℝ (Fin n) ↦ penalizedBQIPObj Q A b lam y.ofLp) =
      fun y ↦ bqipObj Q y.ofLp - lam * violationPenalty A b y.ofLp := by
    ext y; exact penalizedBQIPObj_def Q A b lam y.ofLp
  rw [hobj]
  have hcomb := (hasGradientAt_bqipObj Q x).hasFDerivAt.sub (hpen.hasFDerivAt.const_mul lam)
  convert hcomb using 1
  ext u
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_apply, smul_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [gPen, s]
  simp only [Pi.sub_apply]
  ring

/-- Specialization of Theorem 2 to the Phase 2 Lagrangian penalized
objective $F_\lambda(\tilde{x}) = \tilde{x}^\top Q \tilde{x} - \lambda \Phi(\tilde{x})$. -/
theorem induced_decision_space_dynamics_penalizedBQIP {p m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ)
    {θ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xMap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {gradθ : EuclideanSpace ℝ (Fin p)} {t : ℝ}
    (hθ : HasDerivAt θ gradθ t)
    (hgradθ : HasGradientAt
      ((fun y : EuclideanSpace ℝ (Fin n) ↦ penalizedBQIPObj Q A b lam y.ofLp) ∘ xMap)
      gradθ (θ t))
    (hxMap : HasFDerivAt xMap J (θ t))
    (hnonkink : ∀ j : Fin m, (A *ᵥ (xMap (θ t)).ofLp) j ≠ b j) :
    HasDerivAt (fun s ↦ (xMap (θ s)).ofLp)
      (inducedKernelMat (rolloutJacobianMat xMap (θ t)) *ᵥ
        ((Q + Qᵀ) *ᵥ (xMap (θ t)).ofLp -
          lam • (Aᵀ *ᵥ fun j : Fin m ↦ if 0 < (A *ᵥ (xMap (θ t)).ofLp - b) j then 1 else 0))) t ∧
      (inducedKernelMat (rolloutJacobianMat xMap (θ t))).PosSemidef :=
  induced_decision_space_dynamics hθ hgradθ hxMap
    (hasGradientAt_penalizedBQIPObj Q A b lam hnonkink)

end InducedFlow

/-! ### Section 2: Symmetric Matrix Realizing Distinguishing Gradient -/

section DistinguishGrad

/-- Explicit symmetric matrix $S = \frac{g x^\top + x g^\top}{r} - \frac{x^\top g}{r^2} x x^\top$
where $r = x^\top x > 0$, satisfying $S x = g$ for every $x \neq 0$. -/
noncomputable def realizeGradSymMatrix {n : ℕ} (x g : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let r := x ⬝ᵥ x
  Matrix.of fun i j ↦
    (g i * x j + x i * g j) / r - ((x ⬝ᵥ g) / r ^ 2) * (x i * x j)

/-- Definitional unfolding of `realizeGradSymMatrix`. -/
lemma realizeGradSymMatrix_def {n : ℕ} (x g : Fin n → ℝ) :
    realizeGradSymMatrix x g =
      Matrix.of fun i j ↦
        (g i * x j + x i * g j) / (x ⬝ᵥ x) - ((x ⬝ᵥ g) / (x ⬝ᵥ x) ^ 2) * (x i * x j) := by rfl

/-- `realizeGradSymMatrix x g` is always symmetric. -/
theorem realizeGradSymMatrix_isSymm {n : ℕ} (x g : Fin n → ℝ) :
    (realizeGradSymMatrix x g).IsSymm := by
  ext i j
  simp only [transpose_apply, realizeGradSymMatrix_def, Matrix.of_apply]
  ring

private lemma dotProduct_self_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  have hnonneg : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hx ?_
  ext i
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (x j))).mp hzero.symm
  exact mul_self_eq_zero.mp (hsum i (Finset.mem_univ i))

/-- Matrix-vector product identity $S x = g$ for every $x \neq 0$. -/
theorem realizeGradSymMatrix_mulVec {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) (g : Fin n → ℝ) :
    realizeGradSymMatrix x g *ᵥ x = g := by
  have hr : x ⬝ᵥ x ≠ 0 := (dotProduct_self_pos_of_ne_zero hx).ne'
  set R : ℝ := ∑ k : Fin n, x k * x k
  set G : ℝ := ∑ k : Fin n, x k * g k
  have hR : R ≠ 0 := hr
  ext i
  simp only [mulVec, dotProduct, realizeGradSymMatrix_def, Matrix.of_apply]
  change ∑ j : Fin n, ((g i * x j + x i * g j) / R - (G / R ^ 2) * (x i * x j)) * x j = g i
  have h1 : ∑ j : Fin n, ((g i * x j + x i * g j) / R - (G / R ^ 2) * (x i * x j)) * x j =
      (g i * ∑ j : Fin n, x j * x j + x i * ∑ j : Fin n, g j * x j) / R -
        (G / R ^ 2) * (x i * ∑ j : Fin n, x j * x j) := by
    have ha : ∑ j : Fin n, ((g i * x j + x i * g j) / R) * x j =
        (g i * ∑ j : Fin n, x j * x j + x i * ∑ j : Fin n, g j * x j) / R := by
      calc ∑ j : Fin n, ((g i * x j + x i * g j) / R) * x j
          = ∑ j : Fin n, (g i * (x j * x j) + x i * (g j * x j)) / R :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ j : Fin n, (g i * (x j * x j) + x i * (g j * x j))) / R :=
            (Finset.sum_div _ _ _).symm
        _ = (g i * ∑ j : Fin n, x j * x j + x i * ∑ j : Fin n, g j * x j) / R := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have hb : ∑ j : Fin n, ((G / R ^ 2) * (x i * x j)) * x j =
        (G / R ^ 2) * (x i * ∑ j : Fin n, x j * x j) := by
      calc ∑ j : Fin n, ((G / R ^ 2) * (x i * x j)) * x j
          = ∑ j : Fin n, ((G / R ^ 2) * x i) * (x j * x j) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ((G / R ^ 2) * x i) * ∑ j : Fin n, x j * x j := (Finset.mul_sum _ _ _).symm
        _ = (G / R ^ 2) * (x i * ∑ j : Fin n, x j * x j) := by ring
    simp only [sub_mul, Finset.sum_sub_distrib, ha, hb]
  have hgx : ∑ j : Fin n, g j * x j = G := Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hxsq : ∑ j : Fin n, x j * x j = R := rfl
  rw [h1, hgx, hxsq]
  field_simp [hR]
  ring

/-- Setting $Q = \frac{1}{2} S$ yields a quadratic objective $f(y) = y^\top Q y$ whose gradient
at $x \neq 0$ is exactly $g$ (Eq. 1072-1086). -/
theorem hasGradientAt_bqipObj_half_realizeGradSymMatrix {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0)
    (g : Fin n → ℝ) :
    HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ bqipObj ((1 / 2 : ℝ) • realizeGradSymMatrix x g) y.ofLp)
      (WithLp.toLp 2 g) (WithLp.toLp 2 x) := by
  have hsymm : (realizeGradSymMatrix x g)ᵀ = realizeGradSymMatrix x g :=
    realizeGradSymMatrix_isSymm x g
  have hQQ : ((1 / 2 : ℝ) • realizeGradSymMatrix x g +
      ((1 / 2 : ℝ) • realizeGradSymMatrix x g)ᵀ) *ᵥ x = g := by
    rw [Matrix.transpose_smul, hsymm, ← add_smul]
    norm_num
    exact realizeGradSymMatrix_mulVec hx g
  have hgrad := hasGradientAt_bqipObj ((1 / 2 : ℝ) • realizeGradSymMatrix x g) (WithLp.toLp 2 x)
  rwa [show (WithLp.toLp 2 x).ofLp = x from rfl, hQQ] at hgrad

end DistinguishGrad

end Papers.arxiv_2610_02528
