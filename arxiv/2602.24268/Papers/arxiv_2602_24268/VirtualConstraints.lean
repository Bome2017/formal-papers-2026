module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Anahory Simoes, Leonardo Colombo,
   Juan Giribet, Efstratios Stratoglou, "Virtual Constraint for a Quadrotor UAV Enforcing a
   Body-Axis Pointing Direction", arXiv:2602.24268 (v1), https://arxiv.org/abs/2602.24268.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.EulerEquations
public import Papers.arxiv_2602_24268.Kinematics

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Quadrotor Dynamics, Virtual Constraint Distributions, and Invariant Control on $\mathrm{SE}(3)$

Formalization of Section II of the paper: the underactuated quadrotor equations of motion on
$\mathrm{SE}(3) = \mathrm{SO}(3) \times \mathbb{R}^3$ with diagonal inertia
$J = \mathrm{diag}(J_0, J_1, J_2)$, projection to the velocity-space control-affine system on
$\mathfrak{se}(3) \simeq \mathbb{R}^6$, linear-in-velocity constraint distributions $\mathcal{D}$,
holonomic integrability, the 4-dimensional total control distribution $\mathcal{F}_g$ and
effective control distributions $\mathcal{F}^{\mathcal{I}}_g$, and Proposition 1 (transversality
characterization via the coupling matrix, general and actuated uniqueness, explicit feedback law,
and trajectory-level uniqueness and invariance).

## Main declarations

- **Quadrotor dynamics & velocity-space affine form**:
  `Papers.arxiv_2602_24268.IsQuadrotorSolutionOn`,
  `Papers.arxiv_2602_24268.IsQuadrotorSolution`,
  `Papers.arxiv_2602_24268.quadDrift`,
  `Papers.arxiv_2602_24268.thrustDir`,
  `Papers.arxiv_2602_24268.torqueDir`,
  `Papers.arxiv_2602_24268.isQuadrotorSolutionOn_iff_velocityAffine`,
  `Papers.arxiv_2602_24268.hasDerivAt_omega_of_isQuadrotorSolutionOn`,
  `Papers.arxiv_2602_24268.hasDerivAt_vel_of_isQuadrotorSolutionOn`,
  `Papers.arxiv_2602_24268.isMatrixEulerSolution_of_isQuadrotorSolution_zero_torque`.
- **Constraint, total, and effective control distributions**:
  `Papers.arxiv_2602_24268.se3Dot`,
  `Papers.arxiv_2602_24268.se3DotLinear`,
  `Papers.arxiv_2602_24268.constraintForm`,
  `Papers.arxiv_2602_24268.constraintLinearMap`,
  `Papers.arxiv_2602_24268.constraintFiber`,
  `Papers.arxiv_2602_24268.finrank_constraintFiber`,
  `Papers.arxiv_2602_24268.controlDirection`,
  `Papers.arxiv_2602_24268.controlInputMap`,
  `Papers.arxiv_2602_24268.effectiveControlSubspace`,
  `Papers.arxiv_2602_24268.effectiveControlSubspace_eq_span`,
  `Papers.arxiv_2602_24268.totalControlSubspace`,
  `Papers.arxiv_2602_24268.linearIndependent_totalControlDirection`,
  `Papers.arxiv_2602_24268.finrank_totalControlSubspace`,
  `Papers.arxiv_2602_24268.embeddedTorque`,
  `Papers.arxiv_2602_24268.totalActuation_embeddedTorque`,
  `Papers.arxiv_2602_24268.couplingMatrix`.
- **Proposition 1 (transversality, explicit feedback law & trajectory uniqueness/invariance)**:
  `Papers.arxiv_2602_24268.isCompl_constraintFiber_effectiveControlSubspace_of_det_ne_zero`,
  `Papers.arxiv_2602_24268.det_couplingMatrix_ne_zero_of_isCompl`,
  `Papers.arxiv_2602_24268.proposition_1_general_unique_invariant_control`,
  `Papers.arxiv_2602_24268.hasDerivAt_constraintForm_along_quadrotor`,
  `Papers.arxiv_2602_24268.invariantControlLaw`,
  `Papers.arxiv_2602_24268.eq_invariantControlLaw_iff`,
  `Papers.arxiv_2602_24268.proposition_1_unique_invariant_control`,
  `Papers.arxiv_2602_24268.constraintFiber_invariant_of_zero_deriv`,
  `Papers.arxiv_2602_24268.proposition_1_invariance_of_transversal`,
  `Papers.arxiv_2602_24268.proposition_1_control_eq_invariantControlLaw_of_invariant`,
  `Papers.arxiv_2602_24268.holonomic_levelSet_invariant_of_constraintFiber`.

## Source correspondence

From `main_file__1_.tex` (`arXiv:2602.24268v1`, Section II):
- Equations (3)–(7): quadrotor translational and rotational dynamics with $J = \mathrm{diag}(J_1,
  J_2, J_3)$ (`IsQuadrotorSolutionOn`, `hasDerivAt_omega_of_isQuadrotorSolutionOn`,
  `hasDerivAt_vel_of_isQuadrotorSolutionOn`).
- Section II-A, Equations (8)–(10): linear-in-velocity constraint one-forms $\mu^a$, distribution
  $\mathcal{D}_g$, and holonomic level-set submanifold $\mathcal{M}$ (`constraintForm`,
  `constraintFiber`, `finrank_constraintFiber`, `holonomic_levelSet_invariant_of_constraintFiber`).
- Section II-B, Equations (11)–(13): velocity-space control-affine system
  (`isQuadrotorSolutionOn_iff_velocityAffine`), total control distribution $\mathcal{F}_g$ of
  dimension $4$ (`totalControlSubspace`, `linearIndependent_totalControlDirection`,
  `finrank_totalControlSubspace`), and effective control distribution $\mathcal{F}_g^{\mathcal{I}}$
  (`effectiveControlSubspace`, `effectiveControlSubspace_eq_span`).
- Section II-C, Proposition 1 and Equations (14)–(16):
  transversality $\mathcal{D} \oplus \mathcal{F}^{\mathcal{I}} = T\mathrm{SE}(3)$, invertibility
  of the coupling matrix, general uniqueness (`proposition_1_general_unique_invariant_control`),
  explicit invariance-enforcing feedback law (`invariantControlLaw`, `eq_invariantControlLaw_iff`,
  `proposition_1_unique_invariant_control`), trajectory-level invariance
  (`proposition_1_invariance_of_transversal`), and trajectory-level uniqueness
  (`proposition_1_control_eq_invariantControlLaw_of_invariant`).

## Formalization Notes

None in this section beyond the Section II body-axis derivative note recorded in `Kinematics.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2602_24268

open Matrix
open scoped Matrix

/-! ### 1. Quadrotor equations of motion and velocity-space control-affine form -/

section QuadrotorDynamics

/-- Solution predicate for the quadrotor UAV dynamics on $S \subseteq \mathbb{R}$ with mass `m`,
gravity `g`, diagonal inertia `J = diag(J 0, J 1, J 2)`, attitude `R : ℝ → SO3`, position `p`,
body angular velocity `Ω`, spatial linear velocity `v`, scalar thrust `f`, and body torque `τ`:
$$\dot p = v, \quad m\dot v = f R e_2 - m g e_2, \quad \dot R = R\widehat\Omega, \quad
J\dot\Omega + \Omega \times J\Omega = \tau.$$ -/
def IsQuadrotorSolutionOn (S : Set ℝ) (m g : ℝ) (J : Fin 3 → ℝ)
    (R : ℝ → SO3) (p Ω v : ℝ → Fin 3 → ℝ) (f : ℝ → ℝ) (τ : ℝ → Fin 3 → ℝ) : Prop :=
  IsLeftTrivializedCurveOn S R p Ω v ∧
    ∀ t ∈ S,
      HasDerivAt (fun s ↦ m • v s) (f t • bodyAxis (R t) 2 - (m * g) • stdBasis 2) t ∧
      HasDerivAt (fun s ↦ Matrix.diagonal J *ᵥ Ω s)
        (τ t - Ω t ⨯₃ (Matrix.diagonal J *ᵥ Ω t)) t

/-- Definitional unfolding of `IsQuadrotorSolutionOn`. -/
theorem isQuadrotorSolutionOn_def (S : Set ℝ) (m g : ℝ) (J : Fin 3 → ℝ)
    (R : ℝ → SO3) (p Ω v : ℝ → Fin 3 → ℝ) (f : ℝ → ℝ) (τ : ℝ → Fin 3 → ℝ) :
    IsQuadrotorSolutionOn S m g J R p Ω v f τ =
      (IsLeftTrivializedCurveOn S R p Ω v ∧
        ∀ t ∈ S,
          HasDerivAt (fun s ↦ m • v s) (f t • bodyAxis (R t) 2 - (m * g) • stdBasis 2) t ∧
          HasDerivAt (fun s ↦ Matrix.diagonal J *ᵥ Ω s)
            (τ t - Ω t ⨯₃ (Matrix.diagonal J *ᵥ Ω t)) t) := rfl

/-- Global quadrotor solution on $\mathbb{R}$ (`IsQuadrotorSolutionOn Set.univ`). -/
def IsQuadrotorSolution (m g : ℝ) (J : Fin 3 → ℝ)
    (R : ℝ → SO3) (p Ω v : ℝ → Fin 3 → ℝ) (f : ℝ → ℝ) (τ : ℝ → Fin 3 → ℝ) : Prop :=
  IsQuadrotorSolutionOn Set.univ m g J R p Ω v f τ

/-- Definitional unfolding of `IsQuadrotorSolution`. -/
theorem isQuadrotorSolution_def (m g : ℝ) (J : Fin 3 → ℝ)
    (R : ℝ → SO3) (p Ω v : ℝ → Fin 3 → ℝ) (f : ℝ → ℝ) (τ : ℝ → Fin 3 → ℝ) :
    IsQuadrotorSolution m g J R p Ω v f τ =
      IsQuadrotorSolutionOn Set.univ m g J R p Ω v f τ := rfl

/-- When body torque vanishes identically (`τ = 0`), the rotational dynamics of a global
quadrotor solution reduces to `Dynamics.IsMatrixEulerSolution (Matrix.diagonal J) Ω`. -/
theorem isMatrixEulerSolution_of_isQuadrotorSolution_zero_torque {m g : ℝ} {J : Fin 3 → ℝ}
    {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ} {f : ℝ → ℝ}
    (hsol : IsQuadrotorSolution m g J R p Ω v f (fun _ ↦ 0)) :
    Dynamics.IsMatrixEulerSolution (Matrix.diagonal J) Ω := by
  intro t
  simpa only [zero_sub] using (hsol.2 t (Set.mem_univ t)).2

/-- Drift vector field $a_0(\xi) = (-J^{-1}(\Omega \times J\Omega),\; -g e_2)$ on velocity
space $\mathfrak{se}(3) \simeq \mathbb{R}^6$. -/
noncomputable def quadDrift (g : ℝ) (J : Fin 3 → ℝ) (ξ : Se3Vec) : Se3Vec :=
  (-(Matrix.diagonal (fun k ↦ (J k)⁻¹) *ᵥ (ξ.1 ⨯₃ (Matrix.diagonal J *ᵥ ξ.1))),
    -(g • stdBasis 2))

/-- Definitional unfolding of `quadDrift`. -/
theorem quadDrift_def (g : ℝ) (J : Fin 3 → ℝ) (ξ : Se3Vec) :
    quadDrift g J ξ =
      (-(Matrix.diagonal (fun k ↦ (J k)⁻¹) *ᵥ (ξ.1 ⨯₃ (Matrix.diagonal J *ᵥ ξ.1))),
        -(g • stdBasis 2)) := rfl

/-- Thrust control direction $a_f(R) = (0,\; m^{-1} R e_2) \in \mathbb{R}^6$. -/
noncomputable def thrustDir (m : ℝ) (R : SO3) : Se3Vec :=
  (0, m⁻¹ • bodyAxis R 2)

/-- Definitional unfolding of `thrustDir`. -/
theorem thrustDir_def (m : ℝ) (R : SO3) : thrustDir m R = (0, m⁻¹ • bodyAxis R 2) := rfl

/-- Body-torque control direction $a_{\tau_i} = (J^{-1} e_i,\; 0) \in \mathbb{R}^6$. -/
noncomputable def torqueDir (J : Fin 3 → ℝ) (i : Fin 3) : Se3Vec :=
  (Matrix.diagonal (fun k ↦ (J k)⁻¹) *ᵥ stdBasis i, 0)

/-- Definitional unfolding of `torqueDir`. -/
theorem torqueDir_def (J : Fin 3 → ℝ) (i : Fin 3) :
    torqueDir J i = (Matrix.diagonal (fun k ↦ (J k)⁻¹) *ᵥ stdBasis i, 0) := rfl

private lemma inv_diagonal_mulVec_diagonal {J : Fin 3 → ℝ} (hJ : ∀ k, J k ≠ 0) (w : Fin 3 → ℝ) :
    Matrix.diagonal (fun k ↦ (J k)⁻¹) *ᵥ (Matrix.diagonal J *ᵥ w) = w := by
  ext k
  rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, ← mul_assoc, inv_mul_cancel₀ (hJ k), one_mul]

private lemma diagonal_mulVec_inv_diagonal {J : Fin 3 → ℝ} (hJ : ∀ k, J k ≠ 0) (w : Fin 3 → ℝ) :
    Matrix.diagonal J *ᵥ (Matrix.diagonal (fun k ↦ (J k)⁻¹) *ᵥ w) = w := by
  ext k
  rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, ← mul_assoc, mul_inv_cancel₀ (hJ k), one_mul]

private lemma fst_sum_torqueDir (J w : Fin 3 → ℝ) :
    (∑ i : Fin 3, w i • torqueDir J i).1 = Matrix.diagonal (fun k ↦ (J k)⁻¹) *ᵥ w := by
  ext k
  simp only [Prod.fst_sum, Prod.smul_fst, torqueDir_def, Finset.sum_apply, Pi.smul_apply,
    Matrix.mulVec_diagonal, stdBasis_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, mul_comm]

private lemma snd_sum_torqueDir (J w : Fin 3 → ℝ) :
    (∑ i : Fin 3, w i • torqueDir J i).2 = 0 := by
  rw [Prod.snd_sum]; simp [torqueDir_def]

/-- **Equivalence with the velocity-space control-affine form**: for $m \neq 0$ and invertible
diagonal inertia ($J_k \neq 0$), a curve satisfies the quadrotor equations of motion on $S$
if and only if it is left-trivialized and $\xi = (\Omega, v)$ satisfies
$$\dot\xi = a_0(\xi) + f a_f(R) + \sum_{i=0}^2 \tau_i a_{\tau_i}.$$ -/
theorem isQuadrotorSolutionOn_iff_velocityAffine {S : Set ℝ} {m g : ℝ} (hm : m ≠ 0)
    {J : Fin 3 → ℝ} (hJ : ∀ k, J k ≠ 0) (R : ℝ → SO3) (p Ω v : ℝ → Fin 3 → ℝ)
    (f : ℝ → ℝ) (τ : ℝ → Fin 3 → ℝ) :
    IsQuadrotorSolutionOn S m g J R p Ω v f τ ↔
      IsLeftTrivializedCurveOn S R p Ω v ∧
        ∀ t ∈ S,
          HasDerivAt (fun s ↦ (Ω s, v s))
            (quadDrift g J (Ω t, v t) + f t • thrustDir m (R t) +
              ∑ i : Fin 3, τ t i • torqueDir J i) t := by
  refine ⟨fun ⟨hc, hdyn⟩ ↦ ⟨hc, fun t ht ↦ ?_⟩, fun ⟨hc, haff⟩ ↦ ⟨hc, fun t ht ↦ ?_⟩⟩
  · obtain ⟨hv_m, hΩ_J⟩ := hdyn t ht
    have hv : HasDerivAt v (m⁻¹ • (f t • bodyAxis (R t) 2 - (m * g) • stdBasis 2)) t := by
      have h1 : HasDerivAt (fun s ↦ m⁻¹ • (m • v s))
          (m⁻¹ • (f t • bodyAxis (R t) 2 - (m * g) • stdBasis 2)) t :=
        HasDerivAt.const_smul m⁻¹ hv_m
      rwa [show (fun s ↦ m⁻¹ • (m • v s)) = v from funext fun s ↦ inv_smul_smul₀ hm (v s)] at h1
    have hΩ : HasDerivAt Ω (Matrix.diagonal (fun k ↦ (J k)⁻¹) *ᵥ
        (τ t - Ω t ⨯₃ (Matrix.diagonal J *ᵥ Ω t))) t := by
      have h1 := Dynamics.hasDerivAt_const_mulVec (Matrix.diagonal (fun k ↦ (J k)⁻¹)) hΩ_J
      rwa [show (fun s ↦ Matrix.diagonal (fun k ↦ (J k)⁻¹) *ᵥ (Matrix.diagonal J *ᵥ Ω s)) = Ω
        from funext fun s ↦ inv_diagonal_mulVec_diagonal hJ (Ω s)] at h1
    refine (HasDerivAt.prodMk hΩ hv).congr_deriv ?_
    ext1
    · simp only [quadDrift_def, thrustDir_def, Prod.fst_add, Prod.smul_fst, smul_zero,
        fst_sum_torqueDir, add_zero, Matrix.mulVec_sub]
      abel
    · simp only [quadDrift_def, thrustDir_def, Prod.snd_add, Prod.smul_snd, snd_sum_torqueDir,
        add_zero]
      rw [smul_sub, smul_smul, smul_smul, mul_comm m⁻¹ (f t), ← mul_assoc, inv_mul_cancel₀ hm,
        one_mul, mul_smul]
      abel
  · refine ⟨?_, ?_⟩
    · refine (HasDerivAt.const_smul m (haff t ht).snd).congr_deriv ?_
      simp only [quadDrift_def, thrustDir_def, Prod.snd_add, Prod.smul_snd, snd_sum_torqueDir,
        add_zero, smul_add, smul_neg]
      rw [smul_smul, smul_smul, smul_smul, mul_right_comm m (f t) m⁻¹, mul_inv_cancel₀ hm,
        one_mul]
      abel
    · refine (Dynamics.hasDerivAt_const_mulVec (Matrix.diagonal J) (haff t ht).fst).congr_deriv ?_
      simp only [quadDrift_def, thrustDir_def, Prod.fst_add, Prod.smul_fst, smul_zero,
        fst_sum_torqueDir, add_zero, Matrix.mulVec_add, Matrix.mulVec_neg,
        diagonal_mulVec_inv_diagonal hJ]
      abel

/-- Componentwise angular acceleration formulas along a quadrotor solution with invertible
diagonal inertia (`J k ≠ 0`):
$$\dot\Omega_0 = \frac{\tau_0 - (J_2 - J_1)\Omega_1\Omega_2}{J_0}, \quad
\dot\Omega_1 = \frac{\tau_1 - (J_0 - J_2)\Omega_0\Omega_2}{J_1}, \quad
\dot\Omega_2 = \frac{\tau_2 - (J_1 - J_0)\Omega_0\Omega_1}{J_2}.$$ -/
theorem hasDerivAt_omega_of_isQuadrotorSolutionOn {S : Set ℝ} {m g : ℝ} {J : Fin 3 → ℝ}
    (hJ : ∀ k, J k ≠ 0) {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ} {f : ℝ → ℝ}
    {τ : ℝ → Fin 3 → ℝ} (hsol : IsQuadrotorSolutionOn S m g J R p Ω v f τ)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ Ω s 0) ((τ t 0 - (J 2 - J 1) * (Ω t 1 * Ω t 2)) / J 0) t ∧
      HasDerivAt (fun s ↦ Ω s 1) ((τ t 1 - (J 0 - J 2) * (Ω t 0 * Ω t 2)) / J 1) t ∧
      HasDerivAt (fun s ↦ Ω s 2) ((τ t 2 - (J 1 - J 0) * (Ω t 0 * Ω t 1)) / J 2) t := by
  have h1 := Dynamics.hasDerivAt_const_mulVec (Matrix.diagonal (fun k ↦ (J k)⁻¹))
    (hsol.2 t ht).2
  rw [show (fun s ↦ Matrix.diagonal (fun k ↦ (J k)⁻¹) *ᵥ (Matrix.diagonal J *ᵥ Ω s)) = Ω
    from funext fun s ↦ inv_diagonal_mulVec_diagonal hJ (Ω s)] at h1
  have hpi := hasDerivAt_pi.mp h1
  refine ⟨(hpi 0).congr_deriv ?_, (hpi 1).congr_deriv ?_, (hpi 2).congr_deriv ?_⟩
  · simp only [Matrix.mulVec_diagonal, Pi.sub_apply, cross_apply, div_eq_inv_mul,
      Matrix.cons_val_zero]; ring
  · simp only [Matrix.mulVec_diagonal, Pi.sub_apply, cross_apply, div_eq_inv_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · simp only [Matrix.mulVec_diagonal, Pi.sub_apply, cross_apply, div_eq_inv_mul,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring

/-- Translational acceleration along a quadrotor solution with $m \neq 0$:
$$\dot v(t) = \frac{f(t)}{m}\,b_2(t) - g e_2.$$ -/
theorem hasDerivAt_vel_of_isQuadrotorSolutionOn {S : Set ℝ} {m g : ℝ} (hm : m ≠ 0)
    {J : Fin 3 → ℝ} {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ} {f : ℝ → ℝ}
    {τ : ℝ → Fin 3 → ℝ} (hsol : IsQuadrotorSolutionOn S m g J R p Ω v f τ)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt v ((f t / m) • bodyAxis (R t) 2 - g • stdBasis 2) t := by
  have h1 : HasDerivAt (fun s ↦ m⁻¹ • (m • v s))
      (m⁻¹ • (f t • bodyAxis (R t) 2 - (m * g) • stdBasis 2)) t :=
    HasDerivAt.const_smul m⁻¹ (hsol.2 t ht).1
  rw [show (fun s ↦ m⁻¹ • (m • v s)) = v from funext fun s ↦ inv_smul_smul₀ hm (v s)] at h1
  refine h1.congr_deriv ?_
  rw [smul_sub, smul_smul, smul_smul, div_eq_mul_inv, mul_comm (f t) m⁻¹,
    ← mul_assoc, inv_mul_cancel₀ hm, one_mul]

end QuadrotorDynamics

/-! ### 2. Constraint distributions, effective control distributions, and Proposition 1 -/

section VirtualConstraintTheory

/-- Euclidean pairing on left-trivialized velocities $\mathfrak{se}(3) \simeq \mathbb{R}^6$:
$C \cdot (\Omega, v) = A \cdot \Omega + B \cdot v$. -/
def se3Dot (ξ η : Se3Vec) : ℝ := ξ.1 ⬝ᵥ η.1 + ξ.2 ⬝ᵥ η.2

/-- Definitional unfolding of `se3Dot`. -/
theorem se3Dot_def (ξ η : Se3Vec) : se3Dot ξ η = ξ.1 ⬝ᵥ η.1 + ξ.2 ⬝ᵥ η.2 := rfl

/-- Linearity of `se3Dot C` in the second argument. -/
def se3DotLinear (C : Se3Vec) : Se3Vec →ₗ[ℝ] ℝ where
  toFun ξ := se3Dot C ξ
  map_add' ξ η := by simp only [se3Dot_def, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring
  map_smul' r ξ := by
    simp only [se3Dot_def, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul,
      RingHom.id_apply]; ring

@[simp]
theorem se3DotLinear_apply (C ξ : Se3Vec) : se3DotLinear C ξ = se3Dot C ξ := rfl

/-- Product rule for `t ↦ se3Dot (C t) (ξ t)` along differentiable curves in `Se3Vec`. -/
theorem hasDerivAt_se3Dot {C ξ : ℝ → Se3Vec} {C' ξ' : Se3Vec} {t : ℝ}
    (hC : HasDerivAt C C' t) (hξ : HasDerivAt ξ ξ' t) :
    HasDerivAt (fun s ↦ se3Dot (C s) (ξ s)) (se3Dot C' (ξ t) + se3Dot (C t) ξ') t := by
  refine ((Dynamics.hasDerivAt_dotProduct hC.fst hξ.fst).add
    (Dynamics.hasDerivAt_dotProduct hC.snd hξ.snd)).congr_deriv ?_
  simp only [se3Dot_def]; ring

/-- Evaluation of the `a`-th constraint one-form $\mu^a_g(\xi) = C^a(g) \cdot \xi$. -/
def constraintForm {k : ℕ} (C : Fin k → SE3 → Se3Vec) (a : Fin k) (g : SE3) (ξ : Se3Vec) : ℝ :=
  se3Dot (C a g) ξ

/-- Definitional unfolding of `constraintForm`. -/
theorem constraintForm_def {k : ℕ} (C : Fin k → SE3 → Se3Vec) (a : Fin k) (g : SE3) (ξ : Se3Vec) :
    constraintForm C a g ξ = se3Dot (C a g) ξ := rfl

/-- Bundled linear map $\xi \mapsto (\mu^a_g(\xi))_{a}$ from $\mathbb{R}^6$ to $\mathbb{R}^k$. -/
def constraintLinearMap {k : ℕ} (C : Fin k → SE3 → Se3Vec) (g : SE3) :
    Se3Vec →ₗ[ℝ] (Fin k → ℝ) :=
  LinearMap.pi fun a ↦ se3DotLinear (C a g)

@[simp]
theorem constraintLinearMap_apply {k : ℕ} (C : Fin k → SE3 → Se3Vec) (g : SE3) (ξ : Se3Vec)
    (a : Fin k) : constraintLinearMap C g ξ a = constraintForm C a g ξ := rfl

/-- The constraint distribution fiber $\mathcal{D}_g = \{\xi \in \mathbb{R}^6 \mid \forall a,\,
\mu^a_g(\xi) = 0\}$. -/
def constraintFiber {k : ℕ} (C : Fin k → SE3 → Se3Vec) (g : SE3) : Submodule ℝ Se3Vec :=
  LinearMap.ker (constraintLinearMap C g)

/-- Membership in `constraintFiber C g`. -/
@[simp, grind =]
theorem mem_constraintFiber_iff {k : ℕ} {C : Fin k → SE3 → Se3Vec} {g : SE3} {ξ : Se3Vec} :
    ξ ∈ constraintFiber C g ↔ ∀ a : Fin k, constraintForm C a g ξ = 0 := by
  simp [constraintFiber, funext_iff]

/-- Dimension / codimension of `constraintFiber C g`: when the `k` constraint one-forms are
linearly independent (surjective `constraintLinearMap C g`),
`finrank ℝ (constraintFiber C g) + k = 6`. -/
theorem finrank_constraintFiber {k : ℕ} {C : Fin k → SE3 → Se3Vec} {g : SE3}
    (hsurj : Function.Surjective (constraintLinearMap C g)) :
    Module.finrank ℝ (constraintFiber C g) + k = 6 := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (constraintLinearMap C g)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod] at hsum
  simp_rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
  change k + Module.finrank ℝ (constraintFiber C g) = 6 at hsum
  omega

/-- The $r + 1$ actuated velocity-space directions $(a_f(R), a_{\tau_{\iota(0)}}, \dots,
a_{\tau_{\iota(r-1)}})$ for a subset $\mathcal{I}$ of $r$ body-torque channels indexed by
$\iota : \mathrm{Fin}\,r \to \mathrm{Fin}\,3$. -/
noncomputable def controlDirection {r : ℕ} (m : ℝ) (J : Fin 3 → ℝ) (ι : Fin r → Fin 3)
    (R : SO3) : Fin (r + 1) → Se3Vec :=
  Fin.cons (thrustDir m R) (fun j ↦ torqueDir J (ι j))

/-- Definitional unfolding of `controlDirection`. -/
theorem controlDirection_def {r : ℕ} (m : ℝ) (J : Fin 3 → ℝ) (ι : Fin r → Fin 3) (R : SO3) :
    controlDirection m J ι R = Fin.cons (thrustDir m R) (fun j ↦ torqueDir J (ι j)) := rfl

/-- Zero-th entry of `controlDirection` is `thrustDir m R`. -/
@[simp]
theorem controlDirection_zero {r : ℕ} (m : ℝ) (J : Fin 3 → ℝ) (ι : Fin r → Fin 3) (R : SO3) :
    controlDirection m J ι R 0 = thrustDir m R := rfl

/-- Successor entry of `controlDirection` is `torqueDir J (ι j)`. -/
@[simp]
theorem controlDirection_succ {r : ℕ} (m : ℝ) (J : Fin 3 → ℝ) (ι : Fin r → Fin 3) (R : SO3)
    (j : Fin r) :
    controlDirection m J ι R j.succ = torqueDir J (ι j) := rfl

/-- Linear input map $u \mapsto u_0 a_f(R) + \sum_{j=0}^{r-1} u_{j+1} a_{\tau_{\iota(j)}}$ from
$\mathbb{R}^{r+1}$ into $\mathbb{R}^6$. -/
noncomputable def controlInputMap {r : ℕ} (m : ℝ) (J : Fin 3 → ℝ) (ι : Fin r → Fin 3)
    (R : SO3) : (Fin (r + 1) → ℝ) →ₗ[ℝ] Se3Vec :=
  ∑ l : Fin (r + 1), (LinearMap.proj l).smulRight (controlDirection m J ι R l)

@[simp]
theorem controlInputMap_apply {r : ℕ} (m : ℝ) (J : Fin 3 → ℝ) (ι : Fin r → Fin 3) (R : SO3)
    (u : Fin (r + 1) → ℝ) :
    controlInputMap m J ι R u =
      u 0 • thrustDir m R + ∑ j : Fin r, u j.succ • torqueDir J (ι j) := by
  simp [controlInputMap, Fin.sum_univ_succ, controlDirection]

/-- The effective control distribution fiber $\mathcal{F}_g^{\mathcal{I}} = \mathrm{span}\{a_f(R),
a_{\tau_{\iota(0)}}, \dots, a_{\tau_{\iota(r-1)}}\}$. -/
noncomputable def effectiveControlSubspace {r : ℕ} (m : ℝ) (J : Fin 3 → ℝ)
    (ι : Fin r → Fin 3) (R : SO3) : Submodule ℝ Se3Vec :=
  LinearMap.range (controlInputMap m J ι R)

/-- Definitional unfolding of `effectiveControlSubspace`. -/
theorem effectiveControlSubspace_def {r : ℕ} (m : ℝ) (J : Fin 3 → ℝ)
    (ι : Fin r → Fin 3) (R : SO3) :
    effectiveControlSubspace m J ι R = LinearMap.range (controlInputMap m J ι R) := rfl

/-- Membership in `effectiveControlSubspace`. -/
@[simp]
theorem mem_effectiveControlSubspace_iff {r : ℕ} {m : ℝ} {J : Fin 3 → ℝ} {ι : Fin r → Fin 3}
    {R : SO3} {ξ : Se3Vec} :
    ξ ∈ effectiveControlSubspace m J ι R ↔ ∃ u, controlInputMap m J ι R u = ξ :=
  Iff.rfl

/-- `effectiveControlSubspace` equals the span of the actuated velocity-space directions
`controlDirection m J ι R`. -/
theorem effectiveControlSubspace_eq_span {r : ℕ} (m : ℝ) (J : Fin 3 → ℝ)
    (ι : Fin r → Fin 3) (R : SO3) :
    effectiveControlSubspace m J ι R =
      Submodule.span ℝ (Set.range (controlDirection m J ι R)) := by
  ext ξ
  simp only [mem_effectiveControlSubspace_iff, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun u ↦ ?_
  simp [controlInputMap]

/-- The total control distribution fiber $\mathcal{F}_g = \mathrm{span}\{a_f(R), a_{\tau_0},
a_{\tau_1}, a_{\tau_2}\} \subseteq \mathbb{R}^6$ (Equation (12)), obtained when all three
body-torque channels are actuated ($\mathcal{I} = \{0, 1, 2\}$). -/
noncomputable def totalControlSubspace (m : ℝ) (J : Fin 3 → ℝ) (R : SO3) :
    Submodule ℝ Se3Vec :=
  effectiveControlSubspace m J id R

/-- Definitional unfolding of `totalControlSubspace`. -/
theorem totalControlSubspace_def (m : ℝ) (J : Fin 3 → ℝ) (R : SO3) :
    totalControlSubspace m J R = effectiveControlSubspace m J id R := rfl

/-- For $m \neq 0$ and invertible diagonal inertia ($J_k \neq 0$), the four total control
directions $(a_f(R), a_{\tau_0}, a_{\tau_1}, a_{\tau_2})$ are linearly independent (the linear
input map `controlInputMap m J id R` is injective). -/
theorem linearIndependent_totalControlDirection {m : ℝ} (hm : m ≠ 0) {J : Fin 3 → ℝ}
    (hJ : ∀ k, J k ≠ 0) (R : SO3) : Function.Injective (controlInputMap m J id R) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u (hu : controlInputMap m J id R u = 0)
  have hu1 : (controlInputMap m J id R u).1 = 0 := congrArg Prod.fst hu
  have hu2 : (controlInputMap m J id R u).2 = 0 := congrArg Prod.snd hu
  simp only [controlInputMap_apply, thrustDir_def, torqueDir_def, id_eq, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, zero_add, add_zero, Prod.fst_sum,
    Prod.snd_sum, Finset.sum_const_zero] at hu1 hu2
  have hu_succ : ∀ k : Fin 3, u k.succ = 0 := by
    intro k
    have hk := congrFun hu1 k
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.mulVec_diagonal, stdBasis_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Pi.zero_apply] at hk
    rw [Finset.sum_ite_eq] at hk
    simp only [Finset.mem_univ, ↓reduceIte] at hk
    exact (mul_eq_zero.mp hk).resolve_right (inv_ne_zero (hJ k))
  have hu0 : u 0 = 0 := by
    have hdot : (u 0 • (m⁻¹ • bodyAxis R 2)) ⬝ᵥ bodyAxis R 2 = 0 := by
      rw [hu2, zero_dotProduct]
    rw [smul_dotProduct, smul_dotProduct, bodyAxis_dotProduct_bodyAxis] at hdot
    simp only [↓reduceIte, smul_eq_mul, mul_one] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right (inv_ne_zero hm)
  ext l
  exact Fin.cases hu0 hu_succ l

/-- For $m \neq 0$ and invertible diagonal inertia ($J_k \neq 0$), the total control
distribution $\mathcal{F}_g$ has dimension $4$. -/
theorem finrank_totalControlSubspace {m : ℝ} (hm : m ≠ 0) {J : Fin 3 → ℝ}
    (hJ : ∀ k, J k ≠ 0) (R : SO3) :
    Module.finrank ℝ (totalControlSubspace m J R) = 4 := by
  rw [totalControlSubspace_def, effectiveControlSubspace,
    LinearMap.finrank_range_of_inj (linearIndependent_totalControlDirection hm hJ R),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Embedding of reduced control inputs $u \in \mathbb{R}^{r+1}$ into the full 3-vector of body
torques $\tau \in \mathbb{R}^3$ (setting unselected torque channels to zero). -/
def embeddedTorque {r : ℕ} (ι : Fin r → Fin 3) (u : Fin (r + 1) → ℝ) : Fin 3 → ℝ :=
  fun i ↦ ∑ j : Fin r, if ι j = i then u j.succ else 0

/-- Definitional unfolding of `embeddedTorque`. -/
theorem embeddedTorque_def {r : ℕ} (ι : Fin r → Fin 3) (u : Fin (r + 1) → ℝ) :
    embeddedTorque ι u = fun i ↦ ∑ j : Fin r, if ι j = i then u j.succ else 0 := rfl

/-- Coordinate evaluation of `embeddedTorque`. -/
theorem embeddedTorque_apply {r : ℕ} (ι : Fin r → Fin 3) (u : Fin (r + 1) → ℝ) (i : Fin 3) :
    embeddedTorque ι u i = ∑ j : Fin r, if ι j = i then u j.succ else 0 := rfl

/-- When $\iota$ is injective, `embeddedTorque ι u (ι j) = u j.succ`. -/
@[simp]
theorem embeddedTorque_apply_of_injective {r : ℕ} {ι : Fin r → Fin 3} (hι : Function.Injective ι)
    (u : Fin (r + 1) → ℝ) (j : Fin r) :
    embeddedTorque ι u (ι j) = u j.succ := by
  simp [embeddedTorque, hι.eq_iff]

/-- When $i \notin \mathrm{range}\,\iota$, `embeddedTorque ι u i = 0`. -/
theorem embeddedTorque_apply_of_not_mem_range {r : ℕ} {ι : Fin r → Fin 3}
    (u : Fin (r + 1) → ℝ) {i : Fin 3} (hi : i ∉ Set.range ι) :
    embeddedTorque ι u i = 0 := by
  simp only [embeddedTorque]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [ite_eq_right]
  exact fun h ↦ False.elim (hi ⟨j, h⟩)

/-- Total control actuation $f a_f(R) + \sum_{i=0}^2 \tau_i a_{\tau_i}$ for $\tau =
\mathrm{embeddedTorque}\,\iota\,u$ equals `controlInputMap m J ι R u`. -/
theorem totalActuation_embeddedTorque {r : ℕ} (m : ℝ) (J : Fin 3 → ℝ) (ι : Fin r → Fin 3)
    (R : SO3) (u : Fin (r + 1) → ℝ) :
    u 0 • thrustDir m R + ∑ i : Fin 3, embeddedTorque ι u i • torqueDir J i =
      controlInputMap m J ι R u := by
  rw [controlInputMap_apply]
  congr 1
  simp only [embeddedTorque, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- The $(r + 1) \times (r + 1)$ decoupling/coupling matrix $M(g)_{a, l} = C^a(g) \cdot
\mathrm{controlDirection}_l(g)$ pairing constraint covectors with actuated directions. -/
noncomputable def couplingMatrix {r : ℕ} (C : Fin (r + 1) → SE3 → Se3Vec) (m : ℝ)
    (J : Fin 3 → ℝ) (ι : Fin r → Fin 3) (g : SE3) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun a l ↦ se3Dot (C a g) (controlDirection m J ι g.1 l)

/-- Definitional unfolding of `couplingMatrix`. -/
theorem couplingMatrix_def {r : ℕ} (C : Fin (r + 1) → SE3 → Se3Vec) (m : ℝ)
    (J : Fin 3 → ℝ) (ι : Fin r → Fin 3) (g : SE3) :
    couplingMatrix C m J ι g = fun a l ↦ se3Dot (C a g) (controlDirection m J ι g.1 l) := rfl

/-- Entry evaluation of `couplingMatrix`. -/
@[simp, grind =]
theorem couplingMatrix_apply {r : ℕ} (C : Fin (r + 1) → SE3 → Se3Vec) (m : ℝ)
    (J : Fin 3 → ℝ) (ι : Fin r → Fin 3) (g : SE3) (a l : Fin (r + 1)) :
    couplingMatrix C m J ι g a l = se3Dot (C a g) (controlDirection m J ι g.1 l) := rfl

/-- Action of `couplingMatrix` on a reduced input vector $u \in \mathbb{R}^{r+1}$ equals the
composition `constraintLinearMap C g (controlInputMap m J ι g.1 u)`. -/
theorem couplingMatrix_mulVec_eq {r : ℕ} (C : Fin (r + 1) → SE3 → Se3Vec) (m : ℝ)
    (J : Fin 3 → ℝ) (ι : Fin r → Fin 3) (g : SE3) (u : Fin (r + 1) → ℝ) :
    couplingMatrix C m J ι g *ᵥ u = constraintLinearMap C g (controlInputMap m J ι g.1 u) := by
  ext a
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [couplingMatrix, constraintLinearMap_apply, constraintForm_def,
    controlInputMap_apply, se3Dot_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sum, Prod.snd_sum, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul,
    controlDirection, Fin.cons_zero, Fin.cons_succ, add_mul, Finset.sum_add_distrib]
  simp only [mul_comm (u _)]
  ac_rfl

/-- **Proposition 1 (transversality sufficiency)**: if the $(r + 1) \times (r + 1)$ coupling matrix
$M(g)$ is nonsingular ($\det M(g) \neq 0$), then the constraint distribution $\mathcal{D}_g$ and
the effective control distribution $\mathcal{F}_g^{\mathcal{I}}$ are transversal
($\mathbb{R}^6 = \mathcal{D}_g \oplus \mathcal{F}_g^{\mathcal{I}}$) and the actuated directions
are linearly independent. -/
theorem isCompl_constraintFiber_effectiveControlSubspace_of_det_ne_zero {r : ℕ}
    {C : Fin (r + 1) → SE3 → Se3Vec} {m : ℝ} {J : Fin 3 → ℝ} {ι : Fin r → Fin 3} {g : SE3}
    (hdet : (couplingMatrix C m J ι g).det ≠ 0) :
    IsCompl (constraintFiber C g) (effectiveControlSubspace m J ι g.1) ∧
      Function.Injective (controlInputMap m J ι g.1) := by
  let M := couplingMatrix C m J ι g
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
  have hinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
  let L := constraintLinearMap C g
  let B := controlInputMap m J ι g.1
  have hLB : ∀ u, L (B u) = M *ᵥ u := fun u ↦ (couplingMatrix_mulVec_eq C m J ι g u).symm
  have hcancel : ∀ u, M⁻¹ *ᵥ (M *ᵥ u) = u := fun u ↦ by
    rw [Matrix.mulVec_mulVec, hinvM, Matrix.one_mulVec]
  refine ⟨⟨?_, ?_⟩, fun u₁ u₂ hu ↦ ?_⟩
  · rw [Submodule.disjoint_def]
    rintro ξ hξD ⟨u, rfl⟩
    have hL0 : L (B u) = 0 := hξD
    have hu0 : u = 0 := by rw [← hcancel u, ← hLB, hL0, Matrix.mulVec_zero]
    rw [hu0, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro ξ _
    let u : Fin (r + 1) → ℝ := M⁻¹ *ᵥ L ξ
    have hy : ξ - B u ∈ constraintFiber C g := by
      change L (ξ - B u) = 0
      rw [map_sub, hLB, Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec, sub_self]
    have hmem := Submodule.add_mem_sup hy (LinearMap.mem_range_self B u)
    rwa [sub_add_cancel] at hmem
  · rw [← hcancel u₁, ← hcancel u₂, ← hLB, ← hLB, hu]

private lemma det_generalCouplingMatrix_ne_zero {k : ℕ} {C : Fin k → SE3 → Se3Vec}
    {B : Fin k → Se3Vec} {g : SE3}
    (hcompl : IsCompl (constraintFiber C g) (Submodule.span ℝ (Set.range B)))
    (hsurj : Function.Surjective (constraintLinearMap C g)) :
    (Matrix.of fun a l : Fin k ↦ se3Dot (C a g) (B l)).det ≠ 0 := by
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a l ↦ se3Dot (C a g) (B l)
  let L := constraintLinearMap C g
  have hM_surj : Function.Surjective (Matrix.mulVecLin M) := by
    intro w
    obtain ⟨ξ, rfl⟩ := hsurj w
    have hmem : ξ ∈ constraintFiber C g ⊔ Submodule.span ℝ (Set.range B) := by
      rw [hcompl.sup_eq_top]; trivial
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨u, rfl⟩ := hz
    refine ⟨u, ?_⟩
    ext a
    have hy0 : L y a = 0 := congrFun hy a
    have hLz : L (∑ l : Fin k, u l • B l) a = (M *ᵥ u) a := by
      simp only [L, constraintLinearMap_apply, constraintForm_def, ← se3DotLinear_apply,
        map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    change (M *ᵥ u) a = L ξ a
    rw [← hLz, ← hyz, map_add, Pi.add_apply, hy0, zero_add]
  have hM_inj : Function.Injective (Matrix.mulVecLin M) :=
    LinearMap.injective_iff_surjective.mpr hM_surj
  intro hdet0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  exact hv_ne (hM_inj (by simpa using hv0))

private lemma add_mulVec_eq_zero_iff_eq_neg_inv_mulVec {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (hdet : M.det ≠ 0) (G u : Fin k → ℝ) :
    (∀ a : Fin k, G a + (M *ᵥ u) a = 0) ↔ u = -(M⁻¹ *ᵥ G) := by
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨fun hu ↦ ?_, fun hu a ↦ ?_⟩
  · have hMu : M *ᵥ u = -G := eq_neg_of_add_eq_zero_right (funext hu)
    calc u = (M⁻¹ * M) *ᵥ u := by rw [Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
      _ = M⁻¹ *ᵥ (M *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = -(M⁻¹ *ᵥ G) := by rw [hMu, Matrix.mulVec_neg]
  · rw [hu, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit,
      Matrix.one_mulVec, Pi.neg_apply, add_neg_cancel]

/-- **Proposition 1 (transversality necessity)**: if $\mathcal{D}_g$ and
$\mathcal{F}_g^{\mathcal{I}}$ are transversal and the constraint covectors are independent
(surjective `constraintLinearMap C g`), then $\det M(g) \neq 0$. -/
theorem det_couplingMatrix_ne_zero_of_isCompl {r : ℕ}
    {C : Fin (r + 1) → SE3 → Se3Vec} {m : ℝ} {J : Fin 3 → ℝ} {ι : Fin r → Fin 3} {g : SE3}
    (hcompl : IsCompl (constraintFiber C g) (effectiveControlSubspace m J ι g.1))
    (hsurj : Function.Surjective (constraintLinearMap C g)) :
    (couplingMatrix C m J ι g).det ≠ 0 := by
  rw [effectiveControlSubspace_eq_span] at hcompl
  exact det_generalCouplingMatrix_ne_zero hcompl hsurj

/-- **Proposition 1 (general arbitrary-direction uniqueness)**: for any family of $k$
velocity-space control directions $B_0, \dots, B_{k-1} \in \mathbb{R}^6$ (whether or not thrust
is among the active inputs) whose span is complementary to $\mathcal{D}_g$ with independent
constraint covectors, the invariance linear system $G^a + \sum_{l} u_l (C^a(g) \cdot B_l) = 0$
admits a unique solution $u \in \mathbb{R}^k$. -/
theorem proposition_1_general_unique_invariant_control {k : ℕ}
    {C : Fin k → SE3 → Se3Vec} {B : Fin k → Se3Vec} {g : SE3}
    (hcompl : IsCompl (constraintFiber C g) (Submodule.span ℝ (Set.range B)))
    (hsurj : Function.Surjective (constraintLinearMap C g))
    (G : Fin k → ℝ) :
    ∃! u : Fin k → ℝ, ∀ a : Fin k, G a + ∑ l : Fin k, u l * se3Dot (C a g) (B l) = 0 := by
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a l ↦ se3Dot (C a g) (B l)
  have hiff := add_mulVec_eq_zero_iff_eq_neg_inv_mulVec M
    (det_generalCouplingMatrix_ne_zero hcompl hsurj) G
  have hMu : ∀ u a, (M *ᵥ u) a = ∑ l : Fin k, u l * se3Dot (C a g) (B l) := fun u a ↦ by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  simp_rw [← hMu]
  exact ⟨-(M⁻¹ *ᵥ G), (hiff _).mpr rfl, fun u hu ↦ (hiff u).mp hu⟩

/-- Time derivative of `t ↦ constraintForm C a (R t, p t) (Ω t, v t)` along a quadrotor
solution with reduced control input $u(t) \in \mathbb{R}^{r+1}$. -/
theorem hasDerivAt_constraintForm_along_quadrotor {S : Set ℝ} {r : ℕ}
    {C : Fin (r + 1) → SE3 → Se3Vec} {m g : ℝ} (hm : m ≠ 0) {J : Fin 3 → ℝ}
    (hJ : ∀ k, J k ≠ 0) {ι : Fin r → Fin 3} {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ}
    {u : ℝ → Fin (r + 1) → ℝ}
    (hsol : IsQuadrotorSolutionOn S m g J R p Ω v (fun t ↦ u t 0)
      (fun t ↦ embeddedTorque ι (u t)))
    {t : ℝ} (ht : t ∈ S) {dC : Fin (r + 1) → Se3Vec}
    (hC : ∀ a : Fin (r + 1), HasDerivAt (fun s ↦ C a (R s, p s)) (dC a) t)
    (a : Fin (r + 1)) :
    HasDerivAt (fun s ↦ constraintForm C a (R s, p s) (Ω s, v s))
      (se3Dot (dC a) (Ω t, v t) + se3Dot (C a (R t, p t)) (quadDrift g J (Ω t, v t)) +
        (couplingMatrix C m J ι (R t, p t) *ᵥ u t) a) t := by
  have haff := ((isQuadrotorSolutionOn_iff_velocityAffine hm hJ R p Ω v
    (fun t ↦ u t 0) (fun t ↦ embeddedTorque ι (u t))).mp hsol).2 t ht
  rw [add_assoc (quadDrift g J (Ω t, v t)), totalActuation_embeddedTorque m J ι (R t) (u t)] at haff
  refine (hasDerivAt_se3Dot (hC a) haff).congr_deriv ?_
  rw [← se3DotLinear_apply (C a (R t, p t)), map_add, se3DotLinear_apply, se3DotLinear_apply,
    couplingMatrix_mulVec_eq, constraintLinearMap_apply, constraintForm_def, add_assoc]

/-- Explicit invariance-enforcing feedback control law
$$u^*(R, p, \Omega, v, \dot C) = -M(R, p)^{-1} G(R, p, \Omega, v, \dot C),$$
where $G^a = \dot C^a \cdot (\Omega, v) + C^a(R, p) \cdot a_0(\Omega, v)$. -/
noncomputable def invariantControlLaw {r : ℕ} (C : Fin (r + 1) → SE3 → Se3Vec) (m g : ℝ)
    (J : Fin 3 → ℝ) (ι : Fin r → Fin 3) (R : SO3) (p Ω v : Fin 3 → ℝ)
    (dC : Fin (r + 1) → Se3Vec) : Fin (r + 1) → ℝ :=
  -((couplingMatrix C m J ι (R, p))⁻¹ *ᵥ
    fun a ↦ se3Dot (dC a) (Ω, v) + se3Dot (C a (R, p)) (quadDrift g J (Ω, v)))

/-- Definitional unfolding of `invariantControlLaw`. -/
theorem invariantControlLaw_def {r : ℕ} (C : Fin (r + 1) → SE3 → Se3Vec) (m g : ℝ)
    (J : Fin 3 → ℝ) (ι : Fin r → Fin 3) (R : SO3) (p Ω v : Fin 3 → ℝ)
    (dC : Fin (r + 1) → Se3Vec) :
    invariantControlLaw C m g J ι R p Ω v dC =
      -((couplingMatrix C m J ι (R, p))⁻¹ *ᵥ
        fun a ↦ se3Dot (dC a) (Ω, v) + se3Dot (C a (R, p)) (quadDrift g J (Ω, v))) := rfl

/-- Characterization of solutions to the invariance linear system $G + M u = 0$ via
`invariantControlLaw` whenever $\det M(R, p) \neq 0$. -/
theorem eq_invariantControlLaw_iff {r : ℕ} {C : Fin (r + 1) → SE3 → Se3Vec} {m g : ℝ}
    {J : Fin 3 → ℝ} {ι : Fin r → Fin 3} {R : SO3} {p Ω v : Fin 3 → ℝ}
    {dC : Fin (r + 1) → Se3Vec} {u : Fin (r + 1) → ℝ}
    (hdet : (couplingMatrix C m J ι (R, p)).det ≠ 0) :
    (∀ a : Fin (r + 1),
      se3Dot (dC a) (Ω, v) + se3Dot (C a (R, p)) (quadDrift g J (Ω, v)) +
        (couplingMatrix C m J ι (R, p) *ᵥ u) a = 0) ↔
      u = invariantControlLaw C m g J ι R p Ω v dC :=
  add_mulVec_eq_zero_iff_eq_neg_inv_mulVec (couplingMatrix C m J ι (R, p)) hdet _ u

/-- **Proposition 1 (unique invariance-enforcing feedback controller)**: under transversality
($\det M(R(t), p(t)) \neq 0$), there is a **unique** control vector $u^* \in \mathbb{R}^{r+1}$
(namely $u^* = -M(R(t), p(t))^{-1} G(t)$) such that the time derivative of every constraint
residual $\mu^a(t) = C^a(R(t), p(t)) \cdot \xi(t)$ vanishes at $t$. -/
theorem proposition_1_unique_invariant_control {r : ℕ}
    (C : Fin (r + 1) → SE3 → Se3Vec) (m g : ℝ) (J : Fin 3 → ℝ) (ι : Fin r → Fin 3)
    (R : SO3) (p Ω v : Fin 3 → ℝ) (dC : Fin (r + 1) → Se3Vec)
    (hdet : (couplingMatrix C m J ι (R, p)).det ≠ 0) :
    let G : Fin (r + 1) → ℝ := fun a ↦
      se3Dot (dC a) (Ω, v) + se3Dot (C a (R, p)) (quadDrift g J (Ω, v))
    ∃! u : Fin (r + 1) → ℝ,
      ∀ a : Fin (r + 1), G a + (couplingMatrix C m J ι (R, p) *ᵥ u) a = 0 := by
  intro G
  refine ⟨invariantControlLaw C m g J ι R p Ω v dC,
    (eq_invariantControlLaw_iff hdet).mpr rfl,
    fun u hu ↦ (eq_invariantControlLaw_iff hdet).mp hu⟩

private lemma eq_zero_val_of_hasDerivWithinAt_zero {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt f 0 (Set.Icc 0 T) s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) : f t = f 0 := by
  have hconst := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    hf (fun _ _ ↦ by simp) ht ⟨le_rfl, hT⟩
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  exact hconst.symm

/-- **Control invariance of $\mathcal{D}$**: along any quadrotor solution on $[0, T]$ ($T \ge 0$)
whose constraint residuals $\mu^a(t)$ have zero derivative on $[0, T]$, if the initial velocity
lies in $\mathcal{D}_{(R(0), p(0))}$, then $(\Omega(t), v(t)) \in \mathcal{D}_{(R(t), p(t))}$
for all $t \in [0, T]$. -/
theorem constraintFiber_invariant_of_zero_deriv {T : ℝ} (hT : 0 ≤ T) {k : ℕ}
    {C : Fin k → SE3 → Se3Vec} {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ}
    (hzero : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ a : Fin k,
      HasDerivAt (fun s ↦ constraintForm C a (R s, p s) (Ω s, v s)) 0 t)
    (hinit : (Ω 0, v 0) ∈ constraintFiber C (R 0, p 0)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, (Ω t, v t) ∈ constraintFiber C (R t, p t) := by
  intro t ht
  rw [mem_constraintFiber_iff] at hinit ⊢
  intro a
  exact (eq_zero_val_of_hasDerivWithinAt_zero hT
    (fun s hs ↦ (hzero s hs a).hasDerivWithinAt) ht).trans (hinit a)

/-- **Proposition 1 (invariance from geometric transversality)**: if $\mathcal{D}$ and
$\mathcal{F}^{\mathcal{I}}$ are transversal along a trajectory on $[0, T]$ ($T \ge 0$) with
linearly independent constraint covectors, then at every $t \in [0, T]$ there is a unique
reduced input $u^*(t)$ annihilating the derivative of $\mu^a$, and any quadrotor solution
on $[0, T]$ driven by $u^*$ with $(\Omega(0), v(0)) \in \mathcal{D}_{(R(0), p(0))}$ satisfies
$(\Omega(t), v(t)) \in \mathcal{D}_{(R(t), p(t))}$ for all $t \in [0, T]$. -/
theorem proposition_1_invariance_of_transversal {T : ℝ} (hT : 0 ≤ T) {r : ℕ}
    {C : Fin (r + 1) → SE3 → Se3Vec} {m g : ℝ} (hm : m ≠ 0) {J : Fin 3 → ℝ}
    (hJ : ∀ k, J k ≠ 0) {ι : Fin r → Fin 3} {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ}
    {dC : ℝ → Fin (r + 1) → Se3Vec}
    (hcompl : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsCompl (constraintFiber C (R t, p t)) (effectiveControlSubspace m J ι (R t)))
    (hsurj : ∀ t ∈ Set.Icc (0 : ℝ) T, Function.Surjective (constraintLinearMap C (R t, p t)))
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ a : Fin (r + 1),
      HasDerivAt (fun s ↦ C a (R s, p s)) (dC t a) t)
    {u : ℝ → Fin (r + 1) → ℝ}
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ a : Fin (r + 1),
      se3Dot (dC t a) (Ω t, v t) +
        se3Dot (C a (R t, p t)) (quadDrift g J (Ω t, v t)) +
        (couplingMatrix C m J ι (R t, p t) *ᵥ u t) a = 0)
    (hsol : IsQuadrotorSolutionOn (Set.Icc (0 : ℝ) T) m g J R p Ω v (fun t ↦ u t 0)
      (fun t ↦ embeddedTorque ι (u t)))
    (hinit : (Ω 0, v 0) ∈ constraintFiber C (R 0, p 0)) :
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∃! uStar : Fin (r + 1) → ℝ,
      ∀ a : Fin (r + 1),
        se3Dot (dC t a) (Ω t, v t) +
          se3Dot (C a (R t, p t)) (quadDrift g J (Ω t, v t)) +
          (couplingMatrix C m J ι (R t, p t) *ᵥ uStar) a = 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, (Ω t, v t) ∈ constraintFiber C (R t, p t)) := by
  refine ⟨fun t ht ↦ proposition_1_unique_invariant_control C m g J ι (R t) (p t) (Ω t) (v t)
      (dC t) (det_couplingMatrix_ne_zero_of_isCompl (hcompl t ht) (hsurj t ht)), ?_⟩
  refine constraintFiber_invariant_of_zero_deriv hT (fun t ht a ↦ ?_) hinit
  have hd := hasDerivAt_constraintForm_along_quadrotor hm hJ hsol ht (hC t ht) a
  rwa [hu t ht a] at hd

/-- **Proposition 1 (trajectory-level uniqueness of the feedback controller)**: for $T > 0$,
if $\mathcal{D}$ and $\mathcal{F}^{\mathcal{I}}$ are transversal along a trajectory on $[0, T]$
with linearly independent constraint covectors, then any reduced control input $u(t)$ driving a
quadrotor solution on $[0, T]$ that remains inside $\mathcal{D}$ for all $t \in [0, T]$ must
coincide with `invariantControlLaw` on $[0, T]$. -/
theorem proposition_1_control_eq_invariantControlLaw_of_invariant {T : ℝ} (hT : 0 < T) {r : ℕ}
    {C : Fin (r + 1) → SE3 → Se3Vec} {m g : ℝ} (hm : m ≠ 0) {J : Fin 3 → ℝ}
    (hJ : ∀ k, J k ≠ 0) {ι : Fin r → Fin 3} {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ}
    {dC : ℝ → Fin (r + 1) → Se3Vec} {u : ℝ → Fin (r + 1) → ℝ}
    (hsol : IsQuadrotorSolutionOn (Set.Icc (0 : ℝ) T) m g J R p Ω v (fun t ↦ u t 0)
      (fun t ↦ embeddedTorque ι (u t)))
    (hcompl : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsCompl (constraintFiber C (R t, p t)) (effectiveControlSubspace m J ι (R t)))
    (hsurj : ∀ t ∈ Set.Icc (0 : ℝ) T, Function.Surjective (constraintLinearMap C (R t, p t)))
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ a : Fin (r + 1),
      HasDerivAt (fun s ↦ C a (R s, p s)) (dC t a) t)
    (hinv : ∀ t ∈ Set.Icc (0 : ℝ) T, (Ω t, v t) ∈ constraintFiber C (R t, p t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      u t = invariantControlLaw C m g J ι (R t) (p t) (Ω t) (v t) (dC t) := by
  intro t ht
  refine (eq_invariantControlLaw_iff
    (det_couplingMatrix_ne_zero_of_isCompl (hcompl t ht) (hsurj t ht))).mp fun a ↦ ?_
  exact (uniqueDiffOn_Icc hT t ht).eq_deriv (Set.Icc (0 : ℝ) T)
    (hasDerivAt_constraintForm_along_quadrotor hm hJ hsol ht (hC t ht) a).hasDerivWithinAt
    ((hasDerivWithinAt_const t (Set.Icc (0 : ℝ) T) (0 : ℝ)).congr
      (fun s hs ↦ mem_constraintFiber_iff.mp (hinv s hs) a)
      (mem_constraintFiber_iff.mp (hinv t ht) a))

/-- **Holonomic level-set invariance**: if $\phi^a : \mathrm{SE}(3) \to \mathbb{R}$ has
left-trivialized differential $C^a$ along $(R(t), p(t))$ on $[0, T]$ ($T \ge 0$) and the velocity
stays in $\mathcal{D}$, then $\phi^a(R(t), p(t)) = \phi^a(R(0), p(0))$ for all $t \in [0, T]$. -/
theorem holonomic_levelSet_invariant_of_constraintFiber {T : ℝ} (hT : 0 ≤ T) {k : ℕ}
    {ϕ : Fin k → SE3 → ℝ} {C : Fin k → SE3 → Se3Vec} {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ}
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ a : Fin k,
      HasDerivAt (fun s ↦ ϕ a (R s, p s)) (constraintForm C a (R t, p t) (Ω t, v t)) t)
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) T, (Ω t, v t) ∈ constraintFiber C (R t, p t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ a : Fin k, ϕ a (R t, p t) = ϕ a (R 0, p 0) := by
  intro t ht a
  refine eq_zero_val_of_hasDerivWithinAt_zero hT (f := fun u ↦ ϕ a (R u, p u)) (fun s hs ↦ ?_) ht
  have hd := hdiff s hs a
  rw [mem_constraintFiber_iff.mp (hD s hs) a] at hd
  exact hd.hasDerivWithinAt

end VirtualConstraintTheory

end Papers.arxiv_2602_24268
