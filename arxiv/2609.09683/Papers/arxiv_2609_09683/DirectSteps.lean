module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Smee, Fred Roosta, "Primal-Dual
   Inexact Newton-MR for Nonconvex Optimization with Equality Constraints", arXiv:2609.09683,
   https://arxiv.org/abs/2609.09683v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09683.Basic
public import Papers.arxiv_2609_09683.ProjectedCR

public import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Direct Primal-Dual Inexact Newton-MR: Step Subproblems and Algorithm Setup

Formalization of the normal-step subproblem, economy SVD representations, dual updates,
null-space invariance, and state-space iteration for Algorithm 2 (`alg:direct primal-dual
algorithm`) from Section 3 (`sec:direct algorithm statement`) of Oscar Smee and Fred Roosta,
*Primal-Dual Inexact Newton-MR for Nonconvex Optimization with Equality Constraints*
(`arXiv:2609.09683v1`):

1. **Direct normal step, economy SVD, and properties (`lemma:direct normal component descent
   and norm properties`)**: economy SVD pseudoinverse identities
   $J^\dagger = \Omega \Sigma^{-1} U^\top$, $J^\ddagger = U (\Sigma^\top)^{-1} \Omega^\top$,
   and $P_{\ker(J)} = I - \Omega \Omega^\top$, exact minimum-norm normal component
   $v_k = -J_k^\dagger c_k$, residual annihilation $J_k v_k + c_k = 0$, orthogonality to
   $\ker(J_k)$, and two-sided norm sandwich $\|c_k\|_2 / \kappa_J \le \|v_k\|_2 \le
   \|c_k\|_2 / \sigma_J$.
2. **Dual updates and tangent-step invariance (`sec:direct algorithm setup`)**: least-squares
   multipliers $\lambda^\star(x) = -(J(x)^\top)^+ \nabla f(x)$, invariance
   $Z^\top \nabla_x \mathcal{L}(x, \lambda) = Z^\top \nabla f(x)$ on $\ker(J(x))$, and
   `projectedCRDirect_lagrangianGrad_eq`.
3. **Algorithm 2 state-space formalization (`alg:direct primal-dual algorithm`)**:
   hyperparameter structure `DirectParams`, admissibility predicate `DirectParams.IsAdmissible`,
   adaptive merit update `directMeritParam`, tangent direction `directTangentStep`, search
   direction `directSearchDir`, Armijo backtracking `directStepSize`, state transition
   `directStateStep`, trajectory `directIter`, and penalty monotonicity `directIter_pi_mono`.

## Main declarations

- **Direct normal step & economy SVD**: `directNormalStep`, `directNormalStep_mem_range_transpose`,
  `inner_directNormalStep_eq_zero_of_mem_ker`, `jacobian_pinv_eq_transpose_mul_inv_gram`,
  `pinv_eq_svd`, `kerProjector_eq_one_sub_svd`, `directNormalStep_eq_svd`,
  `jacobian_directNormalStep_add_con_eq_zero`, `norm_directNormalStep_bounds`.
- **Dual multipliers and tangent invariance**: `leastSquaresMultiplier`,
  `leastSquaresMultiplier_eq_svd`, `kerBasis`, `kerBasis_orth`, `kerBasis_mul_transpose`,
  `transpose_kerBasis_lagrangianGrad`, `projectedCRDirect_lagrangianGrad_eq`.
- **Algorithm 2 (`DirectParams`, `directIter`)**: `DirectParams`, `DirectParams.IsAdmissible`,
  `directMeritParam`, `directTangentStep`, `directSearchDir`, `directBacktrackExp`,
  `directStepSize`, `directStateStep`, `directStateStep_of_terminated`,
  `directStateStep_of_not_terminated`, `directIter`, `directIter_pi_mono`.

## Source correspondence

- Section 1, Section 3.1:
  `pinv_eq_svd`, `kerProjector_eq_one_sub_svd`, `directNormalStep`, `directNormalStep_eq_svd`,
  `leastSquaresMultiplier`, `leastSquaresMultiplier_eq_svd`, `DirectParams`, `directStepSize`,
  `directIter`.
- Section 3.2 (Lemma 4):
  `norm_directNormalStep_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2609_09683

/-! ### 1. Direct Normal Step, Economy SVD, and Lemma 4 -/

section DirectNormalStep

variable {d c_dim : ℕ}

/-- Exact minimum-norm normal step $v(x) = -J(x)^\dagger c(x)$ for the direct algorithm. -/
noncomputable def directNormalStep
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -((jacobian c x).pinv.toEuclideanLin (c x))

/-- Definitional unfolding of `directNormalStep`. -/
theorem directNormalStep_def (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) :
    directNormalStep c x = -((jacobian c x).pinv.toEuclideanLin (c x)) := rfl

/-- Evaluation formula for `directNormalStep`. -/
@[simp, grind =] theorem directNormalStep_apply
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) :
    directNormalStep c x = -((jacobian c x).pinv.toEuclideanLin (c x)) := rfl

/-- When `c x = 0`, `directNormalStep c x = 0`. -/
theorem directNormalStep_of_con_eq_zero
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {x : EuclideanSpace ℝ (Fin d)} (hx : c x = 0) : directNormalStep c x = 0 := by
  simp [directNormalStep, hx]

/-- `directNormalStep c x` lies in $\mathrm{range}(J(x)^\top)$. -/
theorem directNormalStep_mem_range_transpose
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) :
    directNormalStep c x ∈ LinearMap.range (jacobian c x)ᵀ.toEuclideanLin :=
  normalComponent_pinv_mem_range_transpose (jacobian c x) (c x)

/-- Every vector $w \in \ker(J(x))$ is orthogonal to `directNormalStep c x`. -/
theorem inner_directNormalStep_eq_zero_of_mem_ker
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ LinearMap.ker (jacobian c x).toEuclideanLin) :
    ⟪w, directNormalStep c x⟫_ℝ = 0 := by
  obtain ⟨u, hu⟩ := directNormalStep_mem_range_transpose c x
  rw [← hu]
  have hadj : (jacobian c x)ᵀ.toEuclideanLin = LinearMap.adjoint (jacobian c x).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hadj, LinearMap.adjoint_inner_right, LinearMap.mem_ker.mp hw, inner_zero_left]

/-- Under full row rank ($J(x)^\top$ injective), $J(x)^\dagger = J(x)^\top (J(x) J(x)^\top)^{-1}$
and $J(x) J(x)^\dagger = I_c$. -/
theorem jacobian_pinv_eq_transpose_mul_inv_gram
    {J : Matrix (Fin c_dim) (Fin d) ℝ} (hJ : Function.Injective Jᵀ.mulVec) :
    J.pinv = Jᵀ * (J * Jᵀ)⁻¹ ∧ J * J.pinv = 1 := by
  have hvec : Function.Injective J.vecMul := by
    simpa only [← Matrix.mulVec_transpose] using hJ
  have hpinv : J.pinv = Jᵀ * (J * Jᵀ)⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_vecMul_injective hvec
  refine ⟨hpinv, ?_⟩
  rw [hpinv]
  exact Optimization.mul_rightInverse_eq_one hJ

/-- Economy SVD pseudoinverse formulas: if $J = U \Sigma \Omega^\top$ with $U^\top U = I_r$,
$\Omega^\top \Omega = I_r$, and $\Sigma$ invertible, then
$J^\dagger = \Omega \Sigma^{-1} U^\top$ and $J^\ddagger = (J^\top)^\dagger =
U (\Sigma^\top)^{-1} \Omega^\top$. -/
theorem pinv_eq_svd {r : ℕ} {J : Matrix (Fin c_dim) (Fin d) ℝ}
    {U : Matrix (Fin c_dim) (Fin r) ℝ} {Sigma : Matrix (Fin r) (Fin r) ℝ}
    {Omega : Matrix (Fin d) (Fin r) ℝ}
    (hJ : J = U * Sigma * Omegaᵀ) (hU : Uᵀ * U = 1) (hOmega : Omegaᵀ * Omega = 1)
    (hSigma : IsUnit Sigma) :
    J.pinv = Omega * Sigma⁻¹ * Uᵀ ∧ Jᵀ.pinv = U * (Sigmaᵀ)⁻¹ * Omegaᵀ := by
  have hS_det : IsUnit Sigma.det := (Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma
  have hSS : Sigma * Sigma⁻¹ = 1 := Sigma.mul_nonsing_inv hS_det
  have hS'S : Sigma⁻¹ * Sigma = 1 := Sigma.nonsing_inv_mul hS_det
  let G : Matrix (Fin d) (Fin c_dim) ℝ := Omega * Sigma⁻¹ * Uᵀ
  have hJG : J * G = U * Uᵀ := by
    rw [hJ]
    calc (U * Sigma * Omegaᵀ) * (Omega * Sigma⁻¹ * Uᵀ)
        = U * (Sigma * (Omegaᵀ * Omega) * Sigma⁻¹) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [hOmega, Matrix.mul_one, hSS, Matrix.mul_one]
  have hGJ : G * J = Omega * Omegaᵀ := by
    rw [hJ]
    calc (Omega * Sigma⁻¹ * Uᵀ) * (U * Sigma * Omegaᵀ)
        = Omega * (Sigma⁻¹ * (Uᵀ * U) * Sigma) * Omegaᵀ := by simp only [Matrix.mul_assoc]
      _ = Omega * Omegaᵀ := by rw [hU, Matrix.mul_one, hS'S, Matrix.mul_one]
  have hpinv : J.pinv = G := by
    rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hJG, hJ]
      calc (U * Uᵀ) * (U * Sigma * Omegaᵀ)
          = U * (Uᵀ * U) * Sigma * Omegaᵀ := by simp only [Matrix.mul_assoc]
        _ = U * Sigma * Omegaᵀ := by rw [hU, Matrix.mul_one]
    · rw [hGJ]
      calc (Omega * Omegaᵀ) * (Omega * Sigma⁻¹ * Uᵀ)
          = Omega * (Omegaᵀ * Omega) * Sigma⁻¹ * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = G := by rw [hOmega, Matrix.mul_one]
    · rw [hJG, Matrix.isHermitian_iff_isSymm]
      simp [Matrix.IsSymm, Matrix.transpose_mul]
    · rw [hGJ, Matrix.isHermitian_iff_isSymm]
      simp [Matrix.IsSymm, Matrix.transpose_mul]
  have hpinvT : Jᵀ.pinv = U * (Sigmaᵀ)⁻¹ * Omegaᵀ := by
    have h1 : Jᵀ.pinv = J.pinvᵀ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose J
    rw [h1, hpinv]
    simp only [G, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
      Matrix.mul_assoc]
  exact ⟨hpinv, hpinvT⟩

/-- Economy SVD null-space projector: under an economy SVD $J = U \Sigma \Omega^\top$,
$P_{\ker(J)} = I - \Omega \Omega^\top$. -/
theorem kerProjector_eq_one_sub_svd {r : ℕ} {J : Matrix (Fin c_dim) (Fin d) ℝ}
    {U : Matrix (Fin c_dim) (Fin r) ℝ} {Sigma : Matrix (Fin r) (Fin r) ℝ}
    {Omega : Matrix (Fin d) (Fin r) ℝ}
    (hJ : J = U * Sigma * Omegaᵀ) (hU : Uᵀ * U = 1) (hOmega : Omegaᵀ * Omega = 1)
    (hSigma : IsUnit Sigma) :
    Optimization.kerProjector J = 1 - Omega * Omegaᵀ := by
  have hS_det : IsUnit Sigma.det := (Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma
  have hS'S : Sigma⁻¹ * Sigma = 1 := Sigma.nonsing_inv_mul hS_det
  have hpinv := (pinv_eq_svd hJ hU hOmega hSigma).1
  have hGJ : J.pinv * J = Omega * Omegaᵀ := by
    rw [hpinv, hJ]
    calc (Omega * Sigma⁻¹ * Uᵀ) * (U * Sigma * Omegaᵀ)
        = Omega * (Sigma⁻¹ * (Uᵀ * U) * Sigma) * Omegaᵀ := by simp only [Matrix.mul_assoc]
      _ = Omega * Omegaᵀ := by rw [hU, Matrix.mul_one, hS'S, Matrix.mul_one]
  rw [← one_sub_pinv_mul_eq_kerProjector J, hGJ]

/-- Economy SVD representation of the direct normal step:
$v = -\Omega \Sigma^{-1} U^\top c(x)$. -/
theorem directNormalStep_eq_svd {r : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (x : EuclideanSpace ℝ (Fin d))
    {U : Matrix (Fin c_dim) (Fin r) ℝ} {Sigma : Matrix (Fin r) (Fin r) ℝ}
    {Omega : Matrix (Fin d) (Fin r) ℝ}
    (hJ : jacobian c x = U * Sigma * Omegaᵀ) (hU : Uᵀ * U = 1) (hOmega : Omegaᵀ * Omega = 1)
    (hSigma : IsUnit Sigma) :
    directNormalStep c x = -((Omega * Sigma⁻¹ * Uᵀ).toEuclideanLin (c x)) := by
  rw [directNormalStep_def, (pinv_eq_svd hJ hU hOmega hSigma).1]

/-- Under full row rank, $J(x) v(x) + c(x) = 0$. -/
theorem jacobian_directNormalStep_add_con_eq_zero
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {x : EuclideanSpace ℝ (Fin d)} (hJ : Function.Injective (jacobian c x)ᵀ.mulVec) :
    (jacobian c x).toEuclideanLin (directNormalStep c x) + c x = 0 := by
  have hmul : (jacobian c x).toEuclideanLin (directNormalStep c x) =
      -((jacobian c x * (jacobian c x).pinv).toEuclideanLin (c x)) := by
    rw [directNormalStep_apply, map_neg]
    congr 1
    apply WithLp.ofLp_injective 2
    simp [Matrix.mulVec_mulVec]
  rw [hmul, (jacobian_pinv_eq_transpose_mul_inv_gram hJ).2, Matrix.toEuclideanLin,
    Matrix.toLpLin_one, LinearMap.id_apply, neg_add_cancel]

/-- Residual annihilation and two-sided norm bounds for the exact normal step: under
`IsJacobianRegularOn c X sigma_J kappa_J`, at every $x \in X$ the exact normal step
$v = -J(x)^\dagger c(x)$ satisfies $J(x) v + c(x) = 0$ and
$\|c(x)\|_2 / \kappa_J \le \|v\|_2 \le \|c(x)\|_2 / \sigma_J$. -/
theorem norm_directNormalStep_bounds
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {sigma_J kappa_J : ℝ}
    (hreg : IsJacobianRegularOn c X sigma_J kappa_J)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    (jacobian c x).toEuclideanLin (directNormalStep c x) + c x = 0 ∧
      ‖c x‖ / kappa_J ≤ ‖directNormalStep c x‖ ∧
      ‖directNormalStep c x‖ ≤ ‖c x‖ / sigma_J := by
  have hJ := hreg.injective_transpose_mulVec hx
  have hres := jacobian_directNormalStep_add_con_eq_zero hJ
  have hsigma := hreg.sigma_pos
  have hkappa : 0 < kappa_J := hsigma.trans_le hreg.sigma_le_kappa
  have hnorm_J : ‖jacobian c x‖ ≤ kappa_J := (hreg.bounds x hx).2
  have hlow : ‖c x‖ / kappa_J ≤ ‖directNormalStep c x‖ := by
    have hceq : c x = -((jacobian c x).toEuclideanLin (directNormalStep c x)) :=
      eq_neg_of_add_eq_zero_right hres
    have hmul : ‖c x‖ ≤ kappa_J * ‖directNormalStep c x‖ := by
      calc ‖c x‖ = ‖(jacobian c x).toEuclideanLin (directNormalStep c x)‖ := by
            rw [hceq, norm_neg]
        _ ≤ ‖jacobian c x‖ * ‖directNormalStep c x‖ :=
            (jacobian c x).l2_opNorm_mulVec (directNormalStep c x)
        _ ≤ kappa_J * ‖directNormalStep c x‖ :=
            mul_le_mul_of_nonneg_right hnorm_J (norm_nonneg _)
    exact (div_le_iff₀' hkappa).mpr hmul
  have hupp : ‖directNormalStep c x‖ ≤ ‖c x‖ / sigma_J := by
    have hpinv := (jacobian_pinv_eq_transpose_mul_inv_gram hJ).1
    have hv_eq : directNormalStep c x = -(WithLp.toLp 2
        (((jacobian c x)ᵀ * (jacobian c x * (jacobian c x)ᵀ)⁻¹) *ᵥ (c x).ofLp)) := by
      rw [directNormalStep_apply, hpinv]
      congr 1
    rw [hv_eq, norm_neg]
    have hgram := Optimization.norm_transpose_mul_inv_mul_toLp_le (hreg.hasGramBounds hx) (c x)
    rwa [Real.sqrt_sq hsigma.le, ← div_eq_inv_mul] at hgram
  exact ⟨hres, hlow, hupp⟩

end DirectNormalStep

/-! ### 2. Dual Multipliers and Orthonormal Null-Space Basis Invariance -/

section DualAndBasis

variable {d c_dim : ℕ}

/-- Least-squares Lagrange multiplier estimate $\lambda^\star(x) = -(J(x)^\top)^+ \nabla f(x)$. -/
noncomputable def leastSquaresMultiplier (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin c_dim) :=
  -((jacobian c x)ᵀ.pinv.toEuclideanLin (∇ f x))

/-- Definitional unfolding of `leastSquaresMultiplier`. -/
theorem leastSquaresMultiplier_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) :
    leastSquaresMultiplier f c x = -((jacobian c x)ᵀ.pinv.toEuclideanLin (∇ f x)) := rfl

/-- Evaluation formula for `leastSquaresMultiplier`. -/
@[simp, grind =] theorem leastSquaresMultiplier_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) :
    leastSquaresMultiplier f c x = -((jacobian c x)ᵀ.pinv.toEuclideanLin (∇ f x)) := rfl

/-- Economy SVD representation of the least-squares multiplier:
$\lambda^\star(x) = -U (\Sigma^\top)^{-1} \Omega^\top \nabla f(x)$. -/
theorem leastSquaresMultiplier_eq_svd {r : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (x : EuclideanSpace ℝ (Fin d))
    {U : Matrix (Fin c_dim) (Fin r) ℝ} {Sigma : Matrix (Fin r) (Fin r) ℝ}
    {Omega : Matrix (Fin d) (Fin r) ℝ}
    (hJ : jacobian c x = U * Sigma * Omegaᵀ) (hU : Uᵀ * U = 1) (hOmega : Omegaᵀ * Omega = 1)
    (hSigma : IsUnit Sigma) :
    leastSquaresMultiplier f c x = -((U * (Sigmaᵀ)⁻¹ * Omegaᵀ).toEuclideanLin (∇ f x)) := by
  rw [leastSquaresMultiplier_def, (pinv_eq_svd hJ hU hOmega hSigma).2]

/-- Canonical orthonormal basis matrix $Z \in \mathbb{R}^{d \times k}$ spanning $\ker(J)$, where
$k = \dim \ker(J)$. -/
noncomputable def kerBasis (J : Matrix (Fin c_dim) (Fin d) ℝ) :
    Matrix (Fin d) (Fin (Module.finrank ℝ (LinearMap.ker J.toEuclideanLin))) ℝ :=
  (exists_orth_basis_matrix_ker J).choose

/-- The columns of `kerBasis J` are orthonormal: `(kerBasis J)ᵀ * kerBasis J = 1`. -/
theorem kerBasis_orth (J : Matrix (Fin c_dim) (Fin d) ℝ) :
    (kerBasis J)ᵀ * kerBasis J = 1 :=
  (exists_orth_basis_matrix_ker J).choose_spec.1

/-- `kerBasis J * (kerBasis J)ᵀ = Optimization.kerProjector J`. -/
theorem kerBasis_mul_transpose (J : Matrix (Fin c_dim) (Fin d) ℝ) :
    kerBasis J * (kerBasis J)ᵀ = Optimization.kerProjector J :=
  (exists_orth_basis_matrix_ker J).choose_spec.2

/-- Reduced-gradient invariance: for any orthonormal basis $Z$ of $\ker(J(x))$
($Z^\top Z = I_k$, $Z Z^\top = P_{\ker(J(x))}$) and any multiplier $\lambda$,
$Z^\top \nabla_x \mathcal{L}(x, \lambda) = Z^\top \nabla f(x)$. -/
theorem transpose_kerBasis_lagrangianGrad {k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin c_dim))
    {Z : Matrix (Fin d) (Fin k) ℝ} (hZ : Zᵀ * Z = 1)
    (hP : Z * Zᵀ = Optimization.kerProjector (jacobian c x)) :
    Zᵀ.toEuclideanLin (lagrangianGrad f c x lam) = Zᵀ.toEuclideanLin (∇ f x) := by
  have hZ_null : Zᵀ * (jacobian c x)ᵀ = 0 := by
    have hP_null : Optimization.kerProjector (jacobian c x) * (jacobian c x)ᵀ = 0 :=
      Optimization.kerProjector_mul_transpose (jacobian c x)
    calc Zᵀ * (jacobian c x)ᵀ = 1 * (Zᵀ * (jacobian c x)ᵀ) := (Matrix.one_mul _).symm
      _ = (Zᵀ * Z) * (Zᵀ * (jacobian c x)ᵀ) := by rw [hZ]
      _ = Zᵀ * ((Z * Zᵀ) * (jacobian c x)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = Zᵀ * (Optimization.kerProjector (jacobian c x) * (jacobian c x)ᵀ) := by rw [hP]
      _ = 0 := by rw [hP_null, Matrix.mul_zero]
  have hkill : Zᵀ.toEuclideanLin ((jacobian c x)ᵀ.toEuclideanLin lam) = 0 := by
    have hcomp : Zᵀ.toEuclideanLin ((jacobian c x)ᵀ.toEuclideanLin lam) =
        (Zᵀ * (jacobian c x)ᵀ).toEuclideanLin lam := by
      apply WithLp.ofLp_injective 2; simp [Matrix.mulVec_mulVec]
    rw [hcomp, hZ_null, map_zero, LinearMap.zero_apply]
  rw [lagrangianGrad_apply, map_add, hkill, add_zero]

/-- Calling `projectedCRDirect` with `lagrangianGrad f c x lam` equals calling it with
`∇ f x`. -/
theorem projectedCRDirect_lagrangianGrad_eq {k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin c_dim))
    (H : Matrix (Fin d) (Fin d) ℝ) {Z : Matrix (Fin d) (Fin k) ℝ}
    (hZ : Zᵀ * Z = 1) (hP : Z * Zᵀ = Optimization.kerProjector (jacobian c x))
    (sigma tau_tan : ℝ) :
    projectedCRDirect H Z (lagrangianGrad f c x lam) sigma tau_tan =
      projectedCRDirect H Z (∇ f x) sigma tau_tan := by
  have hgbar := transpose_kerBasis_lagrangianGrad f c x lam hZ hP
  have hterm : ∀ t, IsDirectCRTerm d (Zᵀ * H * Z)
      (Zᵀ.toEuclideanLin (lagrangianGrad f c x lam)) sigma tau_tan t ↔
      IsDirectCRTerm d (Zᵀ * H * Z) (Zᵀ.toEuclideanLin (∇ f x)) sigma tau_tan t :=
    fun t ↦ by cases t <;> simp only [isDirectCRTerm_zero, isDirectCRTerm_succ, hgbar]
  have hsteps : projectedCRDirectSteps H Z (lagrangianGrad f c x lam) sigma tau_tan =
      projectedCRDirectSteps H Z (∇ f x) sigma tau_tan := by
    classical
    rw [projectedCRDirectSteps_def, projectedCRDirectSteps_def]
    by_cases h1 : ∃ t : ℕ, IsDirectCRTerm d (Zᵀ * H * Z)
        (Zᵀ.toEuclideanLin (lagrangianGrad f c x lam)) sigma tau_tan t
    · have h2 : ∃ t : ℕ, IsDirectCRTerm d (Zᵀ * H * Z)
          (Zᵀ.toEuclideanLin (∇ f x)) sigma tau_tan t :=
        let ⟨t, ht⟩ := h1; ⟨t, (hterm t).mp ht⟩
      simp only [h1, h2, ↓reduceDIte]
      exact le_antisymm (Nat.find_min' h1 ((hterm _).mpr (Nat.find_spec h2)))
        (Nat.find_min' h2 ((hterm _).mp (Nat.find_spec h1)))
    · have h2 : ¬ ∃ t : ℕ, IsDirectCRTerm d (Zᵀ * H * Z)
          (Zᵀ.toEuclideanLin (∇ f x)) sigma tau_tan t :=
        fun ⟨t, ht⟩ ↦ h1 ⟨t, (hterm t).mpr ht⟩
      simp only [h1, h2, ↓reduceDIte]
  classical
  rw [projectedCRDirect_def, projectedCRDirect_def]; dsimp only; rw [hsteps, hgbar]

end DualAndBasis

/-! ### 3. Algorithm 2: Direct Primal-Dual Newton-MR Setup -/

section DirectAlgorithmDefs

/-- Hyperparameters for the direct primal-dual inexact Newton-MR method. -/
@[ext]
structure DirectParams where
  /-- Primal feasibility tolerance $\varepsilon_c \in (0, 1)$. -/
  eps_c : ℝ
  /-- Primal stationarity tolerance $\varepsilon_p \in (0, 1)$. -/
  eps_p : ℝ
  /-- Tangent CR normal-equation relative tolerance $\tau_{\tan} > 0$. -/
  tau_tan : ℝ
  /-- Limited Positive Curvature (LPC) threshold parameter $\sigma > 0$. -/
  sigma : ℝ
  /-- Initial $\ell_2$-merit penalty parameter $\pi_{-1} > 0$. -/
  pi_init : ℝ
  /-- Merit-update decrease parameter $\rho \in (0, 1)$. -/
  rho : ℝ
  /-- Armijo sufficient-decrease parameter $\eta \in (0, 1)$. -/
  eta : ℝ
  /-- Line-search backtracking factor $\theta \in (0, 1)$. -/
  theta : ℝ

/-- Admissibility conditions for direct primal-dual hyperparameters:
$\varepsilon_c, \varepsilon_p, \rho, \eta, \theta \in (0, 1)$ and
$\tau_{\tan}, \sigma, \pi_{-1} > 0$. -/
def DirectParams.IsAdmissible (P : DirectParams) : Prop :=
  0 < P.eps_c ∧ P.eps_c < 1 ∧ 0 < P.eps_p ∧ P.eps_p < 1 ∧
    0 < P.tau_tan ∧ 0 < P.sigma ∧ 0 < P.pi_init ∧
    0 < P.rho ∧ P.rho < 1 ∧ 0 < P.eta ∧ P.eta < 1 ∧ 0 < P.theta ∧ P.theta < 1

/-- Definitional unfolding of `DirectParams.IsAdmissible`. -/
theorem DirectParams.isAdmissible_def (P : DirectParams) :
    P.IsAdmissible =
      (0 < P.eps_c ∧ P.eps_c < 1 ∧ 0 < P.eps_p ∧ P.eps_p < 1 ∧
        0 < P.tau_tan ∧ 0 < P.sigma ∧ 0 < P.pi_init ∧
        0 < P.rho ∧ P.rho < 1 ∧ 0 < P.eta ∧ P.eta < 1 ∧ 0 < P.theta ∧ P.theta < 1) := rfl

/-- Characterization of `DirectParams.IsAdmissible`. -/
@[simp, grind =] theorem DirectParams.isAdmissible_iff (P : DirectParams) :
    P.IsAdmissible ↔
      0 < P.eps_c ∧ P.eps_c < 1 ∧ 0 < P.eps_p ∧ P.eps_p < 1 ∧
        0 < P.tau_tan ∧ 0 < P.sigma ∧ 0 < P.pi_init ∧
        0 < P.rho ∧ P.rho < 1 ∧ 0 < P.eta ∧ P.eta < 1 ∧ 0 < P.theta ∧ P.theta < 1 := Iff.rfl

/-- Positivity of $\varepsilon_c$ for admissible direct parameters. -/
theorem DirectParams.IsAdmissible.eps_c_pos {P : DirectParams} (h : P.IsAdmissible) :
    0 < P.eps_c := h.1
/-- Upper bound $\varepsilon_c < 1$ for admissible direct parameters. -/
theorem DirectParams.IsAdmissible.eps_c_lt_one {P : DirectParams} (h : P.IsAdmissible) :
    P.eps_c < 1 := h.2.1
/-- Positivity of $\varepsilon_p$ for admissible direct parameters. -/
theorem DirectParams.IsAdmissible.eps_p_pos {P : DirectParams} (h : P.IsAdmissible) :
    0 < P.eps_p := h.2.2.1
/-- Upper bound $\varepsilon_p < 1$ for admissible direct parameters. -/
theorem DirectParams.IsAdmissible.eps_p_lt_one {P : DirectParams} (h : P.IsAdmissible) :
    P.eps_p < 1 := h.2.2.2.1
/-- Positivity of $\tau_{\tan}$ for admissible direct parameters. -/
theorem DirectParams.IsAdmissible.tau_tan_pos {P : DirectParams} (h : P.IsAdmissible) :
    0 < P.tau_tan := h.2.2.2.2.1
/-- Positivity of $\sigma$ for admissible direct parameters. -/
theorem DirectParams.IsAdmissible.sigma_pos {P : DirectParams} (h : P.IsAdmissible) :
    0 < P.sigma := h.2.2.2.2.2.1
/-- Positivity of $\pi_{-1}$ for admissible direct parameters. -/
theorem DirectParams.IsAdmissible.pi_init_pos {P : DirectParams} (h : P.IsAdmissible) :
    0 < P.pi_init := h.2.2.2.2.2.2.1
/-- Positivity of $\rho$ for admissible direct parameters. -/
theorem DirectParams.IsAdmissible.rho_pos {P : DirectParams} (h : P.IsAdmissible) :
    0 < P.rho := h.2.2.2.2.2.2.2.1
/-- Upper bound $\rho < 1$ for admissible direct parameters. -/
theorem DirectParams.IsAdmissible.rho_lt_one {P : DirectParams} (h : P.IsAdmissible) :
    P.rho < 1 := h.2.2.2.2.2.2.2.2.1
/-- Positivity of $\eta$ for admissible direct parameters. -/
theorem DirectParams.IsAdmissible.eta_pos {P : DirectParams} (h : P.IsAdmissible) :
    0 < P.eta := h.2.2.2.2.2.2.2.2.2.1
/-- Upper bound $\eta < 1$ for admissible direct parameters. -/
theorem DirectParams.IsAdmissible.eta_lt_one {P : DirectParams} (h : P.IsAdmissible) :
    P.eta < 1 := h.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of $\theta$ for admissible direct parameters. -/
theorem DirectParams.IsAdmissible.theta_pos {P : DirectParams} (h : P.IsAdmissible) :
    0 < P.theta := h.2.2.2.2.2.2.2.2.2.2.2.1
/-- Upper bound $\theta < 1$ for admissible direct parameters. -/
theorem DirectParams.IsAdmissible.theta_lt_one {P : DirectParams} (h : P.IsAdmissible) :
    P.theta < 1 := h.2.2.2.2.2.2.2.2.2.2.2.2

variable {d c_dim : ℕ}

/-- Updated merit penalty parameter $\pi_k = \max\{\pi_k^{\mathrm{trial}}, \pi_{\mathrm{prev}}\}$
at iterate `x`. -/
noncomputable def directMeritParam (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (x : EuclideanSpace ℝ (Fin d)) (pi_prev : ℝ) : ℝ :=
  updateMeritParam pi_prev (directMeritTrial (∇ f x) (directNormalStep c x) (c x) P.rho)

/-- Definitional unfolding of `directMeritParam`. -/
theorem directMeritParam_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (x : EuclideanSpace ℝ (Fin d)) (pi_prev : ℝ) :
    directMeritParam f c P x pi_prev =
      updateMeritParam pi_prev (directMeritTrial (∇ f x) (directNormalStep c x) (c x) P.rho) :=
  rfl

/-- Evaluation formula for `directMeritParam`. -/
@[simp, grind =] theorem directMeritParam_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (x : EuclideanSpace ℝ (Fin d)) (pi_prev : ℝ) :
    directMeritParam f c P x pi_prev =
      updateMeritParam pi_prev (directMeritTrial (∇ f x) (directNormalStep c x) (c x) P.rho) :=
  rfl

/-- Tangent search direction $w_k$ produced by direct projected Conjugate Residual on the null
space of $J(x)$. -/
noncomputable def directTangentStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (projectedCRDirect (lagrangianHessian f c x (dualUpdate x))
    (kerBasis (jacobian c x)) (∇ f x) P.sigma P.tau_tan).1

/-- Definitional unfolding of `directTangentStep`. -/
theorem directTangentStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) :
    directTangentStep f c P dualUpdate x =
      (projectedCRDirect (lagrangianHessian f c x (dualUpdate x))
        (kerBasis (jacobian c x)) (∇ f x) P.sigma P.tau_tan).1 := rfl

/-- Evaluation formula for `directTangentStep`. -/
@[simp, grind =] theorem directTangentStep_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) :
    directTangentStep f c P dualUpdate x =
      (projectedCRDirect (lagrangianHessian f c x (dualUpdate x))
        (kerBasis (jacobian c x)) (∇ f x) P.sigma P.tau_tan).1 := rfl

/-- Combined primal search direction $p_k = v_k + w_k$ in the direct primal-dual step. -/
noncomputable def directSearchDir (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  directNormalStep c x + directTangentStep f c P dualUpdate x

/-- Definitional unfolding of `directSearchDir`. -/
theorem directSearchDir_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) :
    directSearchDir f c P dualUpdate x =
      directNormalStep c x + directTangentStep f c P dualUpdate x := rfl

/-- Evaluation formula for `directSearchDir`. -/
@[simp, grind =] theorem directSearchDir_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) :
    directSearchDir f c P dualUpdate x =
      directNormalStep c x + directTangentStep f c P dualUpdate x := rfl

/-- Armijo backtracking exponent for the direct primal-dual step along $p_k$ with penalty
$\pi_k$. -/
noncomputable def directBacktrackExp (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) (pi_k : ℝ) : ℕ :=
  let p_k := directSearchDir f c P dualUpdate x
  Optimization.backtrackArmijoExp (fun α : ℝ ↦ l2Merit f c pi_k (x + α • p_k))
    P.theta P.eta (meritDirUpper f c x p_k pi_k)

/-- Definitional unfolding of `directBacktrackExp`. -/
theorem directBacktrackExp_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) (pi_k : ℝ) :
    directBacktrackExp f c P dualUpdate x pi_k =
      let p_k := directSearchDir f c P dualUpdate x
      Optimization.backtrackArmijoExp (fun α : ℝ ↦ l2Merit f c pi_k (x + α • p_k))
        P.theta P.eta (meritDirUpper f c x p_k pi_k) := rfl

/-- Evaluation formula for `directBacktrackExp`. -/
@[simp, grind =] theorem directBacktrackExp_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) (pi_k : ℝ) :
    directBacktrackExp f c P dualUpdate x pi_k =
      let p_k := directSearchDir f c P dualUpdate x
      Optimization.backtrackArmijoExp (fun α : ℝ ↦ l2Merit f c pi_k (x + α • p_k))
        P.theta P.eta (meritDirUpper f c x p_k pi_k) := rfl

/-- Backtracking line-search step size $\alpha_k = \theta^{\ell_k}$ for the direct primal-dual
step. -/
noncomputable def directStepSize (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) (pi_k : ℝ) : ℝ :=
  P.theta ^ directBacktrackExp f c P dualUpdate x pi_k

/-- Definitional unfolding of `directStepSize`. -/
theorem directStepSize_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) (pi_k : ℝ) :
    directStepSize f c P dualUpdate x pi_k =
      P.theta ^ directBacktrackExp f c P dualUpdate x pi_k := rfl

/-- Evaluation formula for `directStepSize`. -/
@[simp, grind =] theorem directStepSize_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : EuclideanSpace ℝ (Fin d)) (pi_k : ℝ) :
    directStepSize f c P dualUpdate x pi_k =
      P.theta ^ directBacktrackExp f c P dualUpdate x pi_k := rfl

/-- Single outer transition of the direct primal-dual iteration, leaving terminated states
fixed. -/
noncomputable def directStateStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (st : EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) × ℝ := by
  classical
  exact if IsDirectTerminated f c P.eps_c P.eps_p st.1 then st
    else
      let pi_k := directMeritParam f c P st.1 st.2
      let p_k := directSearchDir f c P dualUpdate st.1
      let alpha_k := directStepSize f c P dualUpdate st.1 pi_k
      (st.1 + alpha_k • p_k, pi_k)

/-- Definitional unfolding of `directStateStep`. -/
theorem directStateStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (st : EuclideanSpace ℝ (Fin d) × ℝ) :
    directStateStep f c P dualUpdate st = by
      classical
      exact if IsDirectTerminated f c P.eps_c P.eps_p st.1 then st
        else
          let pi_k := directMeritParam f c P st.1 st.2
          let p_k := directSearchDir f c P dualUpdate st.1
          let alpha_k := directStepSize f c P dualUpdate st.1 pi_k
          (st.1 + alpha_k • p_k, pi_k) := rfl

/-- `directStateStep` leaves already terminated states unchanged. -/
theorem directStateStep_of_terminated (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {st : EuclideanSpace ℝ (Fin d) × ℝ}
    (hterm : IsDirectTerminated f c P.eps_c P.eps_p st.1) :
    directStateStep f c P dualUpdate st = st := by
  classical
  simp only [directStateStep_def, hterm, ↓reduceIte]

/-- Single-step evaluation of `directStateStep` at a non-terminated state. -/
theorem directStateStep_of_not_terminated (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {st : EuclideanSpace ℝ (Fin d) × ℝ}
    (hnot : ¬ IsDirectTerminated f c P.eps_c P.eps_p st.1) :
    directStateStep f c P dualUpdate st =
      let pi_k := directMeritParam f c P st.1 st.2
      let p_k := directSearchDir f c P dualUpdate st.1
      let alpha_k := directStepSize f c P dualUpdate st.1 pi_k
      (st.1 + alpha_k • p_k, pi_k) := by
  classical
  simp only [directStateStep_def, hnot, ↓reduceIte]

/-- Trajectory `(x_k, pi_{k-1})` generated by the direct primal-dual iteration starting from
`x0` and `P.pi_init`. -/
noncomputable def directIter (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x0 : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d) × ℝ
  | 0 => (x0, P.pi_init)
  | k + 1 => directStateStep f c P dualUpdate (directIter f c P dualUpdate x0 k)

/-- Base state `directIter f c P dualUpdate x0 0 = (x0, P.pi_init)`. -/
@[simp, grind =] theorem directIter_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x0 : EuclideanSpace ℝ (Fin d)) :
    directIter f c P dualUpdate x0 0 = (x0, P.pi_init) := rfl

/-- Step recurrence for `directIter`. -/
@[simp, grind =] theorem directIter_succ (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    directIter f c P dualUpdate x0 (k + 1) =
      directStateStep f c P dualUpdate (directIter f c P dualUpdate x0 k) := rfl

/-- Lower bound `P.pi_init ≤ (directIter ... k).2` and monotone penalty sequence along
`directIter`. -/
theorem directIter_pi_mono (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x0 : EuclideanSpace ℝ (Fin d)) :
    ∀ k : ℕ, P.pi_init ≤ (directIter f c P dualUpdate x0 k).2 ∧
      (directIter f c P dualUpdate x0 k).2 ≤ (directIter f c P dualUpdate x0 (k + 1)).2 := by
  classical
  intro k
  have hstep : ∀ n : ℕ, (directIter f c P dualUpdate x0 n).2 ≤
      (directIter f c P dualUpdate x0 (n + 1)).2 := fun n ↦ by
    by_cases ht : IsDirectTerminated f c P.eps_c P.eps_p (directIter f c P dualUpdate x0 n).1
    · rw [directIter_succ, directStateStep_of_terminated _ _ _ _ ht]
    · rw [directIter_succ, directStateStep_of_not_terminated _ _ _ _ ht]
      exact le_updateMeritParam_left _ _
  induction k with
  | zero => exact ⟨le_rfl, hstep 0⟩
  | succ k ih => exact ⟨ih.1.trans ih.2, hstep (k + 1)⟩

end DirectAlgorithmDefs

end Papers.arxiv_2609_09683
