module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Wang, Gideon Simpson, Jaroslaw Knap,
   "Optimal Recovery for Solving Variational Problems", arXiv:2609.30049 (v1),
   https://arxiv.org/abs/2609.30049. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2609_30049.OptimalRecovery

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Optimal Recovery Formulation for Variational Problems

This module formalizes Section 3 (`\label{sec:kernel-for-VAR}`, lines 687–999) of Wang, Simpson,
and Knap (*Optimal Recovery for Solving Variational Problems*, `arXiv:2609.30049v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Variational energy and nonlocal observation functionals (`Eqs. (3.1), (3.4)`)**:
   `variationalEnergy`, `nonlocalIntegralFunctional`, and the `L^2(Ω)` Riesz realization
   `nonlocalIntegralCLM`.
2. **Two-step optimal recovery ansatz (`Eqs. (3.2)–(3.3), (3.5), (3.7)`)**:
   `variationalRecoveryAnsatz`, `cardinalBasis`, linearity in the latent parameters `z`,
   exact interior interpolation and boundary vanishing, minimum RKHS norm optimality, the
   reduced finite-dimensional objective `reducedVariationalObj`, `optimalRecoveredSol`, and
   `z`-independent Fréchet sensitivity derivatives `∇_z u_M^z` and `∇_z ∂_j u_M^z`.
3. **Gradient and Hessian of `I_M(z)` (`Eq. (3.6)`)**:
   differentiation under the integral sign via `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
   yielding the exact first directional derivative `D_w I_M(z)`, second directional derivative
   `D^2_{v,w} I_M(z)`, and symmetry of the Hessian `∇²_z I_M(z)`.
4. **Newton iteration and Poisson Dirichlet energy (`Algorithm 1`, `Example 3.1`)**:
   `newtonStep`, exact one-step convergence `newtonStep_quadratic_eq_minimizer` for
   positive-definite quadratic objectives, `poissonDirichletFunctional`, and the explicit
   quadratic representation of `I_M(z)` with inhomogeneous boundary data `b`.
5. **Regularized variational problem (`Eq. (3.10)`)**:
   `regularizedVariationalFunctional`, norm coercivity on `{u | ∀ j, φb j u = 0}` for `γ > 0`,
   strict convexity, and existence and uniqueness of the `γ`-regularized minimizer `u_γ^*`.
-/

public section

namespace Papers.arxiv_2609_30049

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix

noncomputable section

/-! ## Variational Functional and Nonlocal Observation Functionals -/

section VariationalAndNonlocal

/-- Variational energy functional `J(u) = ∫ x in Ω, G(x, u(x), ∇_x u(x))`
(`Eq. (3.1)`, `eqn:var-problem-Sobolev`). -/
def variationalEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → ℝ → (Fin d → ℝ) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, G x (u x) (fun j ↦ fderiv ℝ u x (EuclideanSpace.single j 1))

/-- Definitional unfolding of `variationalEnergy`. -/
theorem variationalEnergy_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → ℝ → (Fin d → ℝ) → ℝ) :
    variationalEnergy Ω G =
      fun u ↦ ∫ x in Ω, G x (u x) (fun j ↦ fderiv ℝ u x (EuclideanSpace.single j 1)) := by
  unfold variationalEnergy; rfl

/-- Evaluation of `variationalEnergy`. -/
@[simp]
theorem variationalEnergy_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → ℝ → (Fin d → ℝ) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    variationalEnergy Ω G u =
      ∫ x in Ω, G x (u x) (fun j ↦ fderiv ℝ u x (EuclideanSpace.single j 1)) := by
  unfold variationalEnergy; rfl

/-- Nonlocal linear observation functional `φ_v(u) = ∫ x in Ω, v(x) * u(x)` induced by a test
function `v` (`Eq. (3.4)`, `eqn:non-local-phi`). -/
def nonlocalIntegralFunctional {E : Type*} [MeasureSpace E]
    (Ω : Set E) (v u : E → ℝ) : ℝ :=
  ∫ x in Ω, v x * u x

/-- Definitional unfolding of `nonlocalIntegralFunctional`. -/
theorem nonlocalIntegralFunctional_def {E : Type*} [MeasureSpace E]
    (Ω : Set E) (v : E → ℝ) :
    nonlocalIntegralFunctional Ω v = fun u ↦ ∫ x in Ω, v x * u x := by
  unfold nonlocalIntegralFunctional; rfl

/-- Evaluation of `nonlocalIntegralFunctional`. -/
@[simp]
theorem nonlocalIntegralFunctional_apply {E : Type*} [MeasureSpace E]
    (Ω : Set E) (v u : E → ℝ) :
    nonlocalIntegralFunctional Ω v u = ∫ x in Ω, v x * u x := by
  unfold nonlocalIntegralFunctional; rfl

theorem nonlocalIntegralFunctional_zero_right {E : Type*} [MeasureSpace E]
    (Ω : Set E) (v : E → ℝ) :
    nonlocalIntegralFunctional Ω v 0 = 0 := by
  simp [nonlocalIntegralFunctional_apply]

theorem nonlocalIntegralFunctional_add_right {E : Type*} [MeasureSpace E]
    (Ω : Set E) (v : E → ℝ) {u₁ u₂ : E → ℝ}
    (h₁ : Integrable (fun x ↦ v x * u₁ x) (volume.restrict Ω))
    (h₂ : Integrable (fun x ↦ v x * u₂ x) (volume.restrict Ω)) :
    nonlocalIntegralFunctional Ω v (u₁ + u₂) =
      nonlocalIntegralFunctional Ω v u₁ + nonlocalIntegralFunctional Ω v u₂ := by
  simp only [nonlocalIntegralFunctional_apply, Pi.add_apply, mul_add]
  exact integral_add h₁ h₂

theorem nonlocalIntegralFunctional_smul_right {E : Type*} [MeasureSpace E]
    (Ω : Set E) (v : E → ℝ) (c : ℝ) (u : E → ℝ) :
    nonlocalIntegralFunctional Ω v (c • u) = c * nonlocalIntegralFunctional Ω v u := by
  simp only [nonlocalIntegralFunctional_apply, Pi.smul_apply, smul_eq_mul]
  have hmul : (fun x ↦ v x * (c * u x)) = fun x ↦ c * (v x * u x) := by ext x; ring
  rw [hmul, integral_const_mul]

/-- Continuous linear functional `u ↦ ⟪v, u⟫_{L^2(Ω)} = ∫ x in Ω, v(x) * u(x)` on
`Lp ℝ 2 (volume.restrict Ω)` constructed via Riesz representation `InnerProductSpace.toDual`
(`Eq. (3.4)`, `eqn:non-local-phi`). -/
def nonlocalIntegralCLM {E : Type*} [MeasureSpace E]
    (Ω : Set E) (v : Lp ℝ 2 (volume.restrict Ω)) :
    StrongDual ℝ (Lp ℝ 2 (volume.restrict Ω)) :=
  InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict Ω)) v

/-- Definitional unfolding of `nonlocalIntegralCLM`. -/
theorem nonlocalIntegralCLM_def {E : Type*} [MeasureSpace E]
    (Ω : Set E) (v : Lp ℝ 2 (volume.restrict Ω)) :
    nonlocalIntegralCLM Ω v = InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict Ω)) v := by
  unfold nonlocalIntegralCLM; rfl

/-- Evaluation of `nonlocalIntegralCLM` coincides with `nonlocalIntegralFunctional`. -/
@[simp]
theorem nonlocalIntegralCLM_apply {E : Type*} [MeasureSpace E]
    (Ω : Set E) (v u : Lp ℝ 2 (volume.restrict Ω)) :
    nonlocalIntegralCLM Ω v u = nonlocalIntegralFunctional Ω v u := by
  rw [nonlocalIntegralCLM_def, InnerProductSpace.toDual_apply_apply,
    MeasureTheory.L2.inner_def, nonlocalIntegralFunctional_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp [RCLike.inner_apply, mul_comm])

end VariationalAndNonlocal

/-! ## Step 1 Optimal Recovery Ansatz and Step 2 Reduced Variational Problem -/

section TwoStepAnsatz

variable {U ιΩ ιb : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [Fintype ιΩ] [DecidableEq ιΩ] [Fintype ιb] [DecidableEq ιb]

/-- Step 1 optimal recovery ansatz `u_M^z` solving `min ‖u‖_U` subject to `φΩ i u = z i` and
`φb j u = 0` (`Eqs. (3.2)–(3.3)`, `eqn:optimal-recovery`, `eqn:uz`). -/
def variationalRecoveryAnsatz (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U) (z : ιΩ → ℝ) : U :=
  optimalRecoveryRepresenter KOp (Sum.elim φΩ φb) (Sum.elim z 0)

/-- Definitional unfolding of `variationalRecoveryAnsatz`. -/
theorem variationalRecoveryAnsatz_def (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U) :
    variationalRecoveryAnsatz KOp φΩ φb =
      fun z ↦ optimalRecoveryRepresenter KOp (Sum.elim φΩ φb) (Sum.elim z 0) := by
  unfold variationalRecoveryAnsatz; rfl

/-- Evaluation of `variationalRecoveryAnsatz`. -/
@[simp]
theorem variationalRecoveryAnsatz_apply (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U) (z : ιΩ → ℝ) :
    variationalRecoveryAnsatz KOp φΩ φb z =
      optimalRecoveryRepresenter KOp (Sum.elim φΩ φb) (Sum.elim z 0) := by
  unfold variationalRecoveryAnsatz; rfl

/-- The `k`-th cardinal basis function `ψ_k = u_M^{e_k}` corresponding to unit `k`-th latent
parameter and homogeneous boundary conditions (`Eq. (3.7)`). -/
def cardinalBasis (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U) (k : ιΩ) : U :=
  variationalRecoveryAnsatz KOp φΩ φb (Pi.single k 1)

/-- Definitional unfolding of `cardinalBasis`. -/
theorem cardinalBasis_def (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U) :
    cardinalBasis KOp φΩ φb =
      fun k ↦ variationalRecoveryAnsatz KOp φΩ φb (Pi.single k 1) := by
  unfold cardinalBasis; rfl

/-- Evaluation of `cardinalBasis`. -/
@[simp]
theorem cardinalBasis_apply (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U) (k : ιΩ) :
    cardinalBasis KOp φΩ φb k =
      variationalRecoveryAnsatz KOp φΩ φb (Pi.single k 1) := by
  unfold cardinalBasis; rfl

theorem variationalRecoveryAnsatz_zero (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U) :
    variationalRecoveryAnsatz KOp φΩ φb 0 = 0 := by
  simp [variationalRecoveryAnsatz_apply, optimalRecoveryRepresenter_def]

theorem variationalRecoveryAnsatz_add (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U) (z₁ z₂ : ιΩ → ℝ) :
    variationalRecoveryAnsatz KOp φΩ φb (z₁ + z₂) =
      variationalRecoveryAnsatz KOp φΩ φb z₁ + variationalRecoveryAnsatz KOp φΩ φb z₂ := by
  simp only [variationalRecoveryAnsatz_apply, optimalRecoveryRepresenter_def]
  have helim : (Sum.elim (z₁ + z₂) (0 : ιb → ℝ) : ιΩ ⊕ ιb → ℝ) =
      Sum.elim z₁ 0 + Sum.elim z₂ 0 := by
    ext (i | j) <;> simp
  rw [helim, Matrix.mulVec_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [add_smul]

theorem variationalRecoveryAnsatz_smul (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U) (c : ℝ) (z : ιΩ → ℝ) :
    variationalRecoveryAnsatz KOp φΩ φb (c • z) =
      c • variationalRecoveryAnsatz KOp φΩ φb z := by
  simp only [variationalRecoveryAnsatz_apply, optimalRecoveryRepresenter_def]
  have helim : (Sum.elim (c • z) (0 : ιb → ℝ) : ιΩ ⊕ ιb → ℝ) =
      c • Sum.elim z 0 := by
    ext (i | j) <;> simp
  rw [helim, Matrix.mulVec_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [smul_smul]

/-- Expansion of `u_M^z` in the cardinal basis: `u_M^z = ∑ k, z k • cardinalBasis KOp φΩ φb k`. -/
theorem variationalRecoveryAnsatz_eq_sum_cardinalBasis (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U) (z : ιΩ → ℝ) :
    variationalRecoveryAnsatz KOp φΩ φb z = ∑ k, z k • cardinalBasis KOp φΩ φb k := by
  have hz : z = ∑ k : ιΩ, z k • Pi.single k 1 := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [hz]
  induction (Finset.univ : Finset ιΩ) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, variationalRecoveryAnsatz_zero]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, variationalRecoveryAnsatz_add, variationalRecoveryAnsatz_smul,
      ih, Finset.sum_insert hk, cardinalBasis_apply]

/-- Interior observation interpolation: `φΩ i (u_M^z) = z i` (`Eq. (3.2)`). -/
theorem variationalRecoveryAnsatz_interior {KOp : StrongDual ℝ U ≃ₗ[ℝ] U}
    {φΩ : ιΩ → StrongDual ℝ U} {φb : ιb → StrongDual ℝ U}
    (hG : (obsGramMatrix KOp (Sum.elim φΩ φb)).PosDef) (z : ιΩ → ℝ) (i : ιΩ) :
    φΩ i (variationalRecoveryAnsatz KOp φΩ φb z) = z i := by
  simpa using optimalRecoveryRepresenter_constraint hG (Sum.elim z 0) (Sum.inl i)

/-- Homogeneous boundary condition satisfaction: `φb j (u_M^z) = 0` (`Eq. (3.2)`). -/
theorem variationalRecoveryAnsatz_boundary {KOp : StrongDual ℝ U ≃ₗ[ℝ] U}
    {φΩ : ιΩ → StrongDual ℝ U} {φb : ιb → StrongDual ℝ U}
    (hG : (obsGramMatrix KOp (Sum.elim φΩ φb)).PosDef) (z : ιΩ → ℝ) (j : ιb) :
    φb j (variationalRecoveryAnsatz KOp φΩ φb z) = 0 := by
  simpa using optimalRecoveryRepresenter_constraint hG (Sum.elim z 0) (Sum.inr j)

/-- Step 1 optimality of `u_M^z`: `u_M^z` minimizes `dualityNormSq KOp` subject to
`∀ i, φΩ i u = z i` and `∀ j, φb j u = 0` (`Eq. (3.2)`). -/
theorem variationalRecoveryAnsatz_isOptimalRecoveryMin {KOp : StrongDual ℝ U ≃ₗ[ℝ] U}
    (hSymm : IsSymmetricDualityOp KOp) (hPos : IsPosDefDualityOp KOp)
    {φΩ : ιΩ → StrongDual ℝ U} {φb : ιb → StrongDual ℝ U}
    (hG : (obsGramMatrix KOp (Sum.elim φΩ φb)).PosDef) (z : ιΩ → ℝ) :
    IsOptimalRecoveryMin KOp (Sum.elim φΩ φb) (Sum.elim z 0)
      (variationalRecoveryAnsatz KOp φΩ φb z) :=
  optimalRecoveryRepresenter_isOptimalRecoveryMin hSymm hPos hG (Sum.elim z 0)

/-- Step 2 reduced finite-dimensional objective `I_M(z) := J(u_M^z)`
(`Eq. (3.5)`, `eqn:finite-dim-var`). -/
def reducedVariationalObj (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U)
    (J : U → ℝ) (z : ιΩ → ℝ) : ℝ :=
  J (variationalRecoveryAnsatz KOp φΩ φb z)

/-- Definitional unfolding of `reducedVariationalObj`. -/
theorem reducedVariationalObj_def (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U) (J : U → ℝ) :
    reducedVariationalObj KOp φΩ φb J = fun z ↦ J (variationalRecoveryAnsatz KOp φΩ φb z) := by
  unfold reducedVariationalObj; rfl

/-- Evaluation of `reducedVariationalObj`. -/
@[simp]
theorem reducedVariationalObj_apply (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U) (J : U → ℝ) (z : ιΩ → ℝ) :
    reducedVariationalObj KOp φΩ φb J z = J (variationalRecoveryAnsatz KOp φΩ φb z) := by
  unfold reducedVariationalObj; rfl

/-- Final optimal recovery solution `u_M^* := u_M^{z^*}` obtained from a minimizer `z^*` of `I_M`
(`Eq. (3.5b)`, `eqn:u-star`). -/
def optimalRecoveredSol (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U) (z_star : ιΩ → ℝ) : U :=
  variationalRecoveryAnsatz KOp φΩ φb z_star

/-- Definitional unfolding of `optimalRecoveredSol`. -/
theorem optimalRecoveredSol_def (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U) :
    optimalRecoveredSol KOp φΩ φb = fun z_star ↦ variationalRecoveryAnsatz KOp φΩ φb z_star := by
  unfold optimalRecoveredSol; rfl

/-- Evaluation of `optimalRecoveredSol`. -/
@[simp]
theorem optimalRecoveredSol_apply (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U) (z_star : ιΩ → ℝ) :
    optimalRecoveredSol KOp φΩ φb z_star = variationalRecoveryAnsatz KOp φΩ φb z_star := by
  unfold optimalRecoveredSol; rfl

theorem optimalRecoveredSol_boundary {KOp : StrongDual ℝ U ≃ₗ[ℝ] U}
    {φΩ : ιΩ → StrongDual ℝ U} {φb : ιb → StrongDual ℝ U}
    (hG : (obsGramMatrix KOp (Sum.elim φΩ φb)).PosDef) (z_star : ιΩ → ℝ) (j : ιb) :
    φb j (optimalRecoveredSol KOp φΩ φb z_star) = 0 :=
  variationalRecoveryAnsatz_boundary hG z_star j

end TwoStepAnsatz

/-! ## Sensitivity Derivatives and Gradient / Hessian of `I_M(z)` -/

private lemma coe_sum_eval {d : ℕ} {U ιΩ : Type*} [AddCommMonoid U]
    [CoeFun U fun _ ↦ EuclideanSpace ℝ (Fin d) → ℝ]
    (hadd : ∀ u v : U, ∀ x, (u + v) x = u x + v x)
    (hzero : ∀ x, (0 : U) x = 0) (s : Finset ιΩ) (f : ιΩ → U)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∑ k ∈ s, f k) x = ∑ k ∈ s, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hzero]
  | insert k s hk ih => rw [Finset.sum_insert hk, hadd, ih, Finset.sum_insert hk]

private lemma coe_zero_of_smul {d : ℕ} {U : Type*} [AddCommMonoid U] [Module ℝ U]
    [CoeFun U fun _ ↦ EuclideanSpace ℝ (Fin d) → ℝ]
    (hsmul : ∀ (c : ℝ) (u : U) x, (c • u) x = c * u x)
    (x : EuclideanSpace ℝ (Fin d)) :
    (0 : U) x = 0 := by
  have h := hsmul 0 (0 : U) x
  rwa [zero_smul, zero_mul] at h

section SensitivityAndDerivatives

variable {d : ℕ} {U ιΩ ιb : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [CoeFun U fun _ ↦ EuclideanSpace ℝ (Fin d) → ℝ]
  [Fintype ιΩ] [DecidableEq ιΩ] [Fintype ιb] [DecidableEq ιb]

/-- Pointwise cardinal basis expansion `u_M^z(x) = ∑ k, z k * cardinalBasis KOp φΩ φb k x`. -/
theorem variationalRecoveryAnsatz_eval_eq_sum
    (hadd : ∀ u v : U, ∀ x, (u + v) x = u x + v x)
    (hsmul : ∀ (c : ℝ) (u : U) x, (c • u) x = c * u x)
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U)
    (z : ιΩ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    variationalRecoveryAnsatz KOp φΩ φb z x =
      ∑ k, z k * cardinalBasis KOp φΩ φb k x := by
  rw [variationalRecoveryAnsatz_eq_sum_cardinalBasis]
  have h0 : ∀ y, (0 : U) y = 0 := coe_zero_of_smul hsmul
  rw [coe_sum_eval hadd h0]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact hsmul (z k) (cardinalBasis KOp φΩ φb k) x

/-- Pointwise spatial partial-derivative expansion
`∂_j u_M^z(x) = ∑ k, z k * ∂_j (cardinalBasis KOp φΩ φb k)(x)`. -/
theorem fderiv_variationalRecoveryAnsatz_eval_eq_sum
    (hadd : ∀ u v : U, ∀ x, (u + v) x = u x + v x)
    (hsmul : ∀ (c : ℝ) (u : U) x, (c • u) x = c * u x)
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U)
    {x : EuclideanSpace ℝ (Fin d)}
    (hdiff : ∀ k, DifferentiableAt ℝ (fun y ↦ cardinalBasis KOp φΩ φb k y) x)
    (z : ιΩ → ℝ) (j : Fin d) :
    fderiv ℝ (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y) x (EuclideanSpace.single j 1) =
      ∑ k, z k * fderiv ℝ (fun y ↦ cardinalBasis KOp φΩ φb k y) x
        (EuclideanSpace.single j 1) := by
  have hfn : (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y) =
      ∑ k : ιΩ, z k • (fun y ↦ cardinalBasis KOp φΩ φb k y) := by
    ext y
    simpa [Finset.sum_apply] using
      variationalRecoveryAnsatz_eval_eq_sum hadd hsmul KOp φΩ φb z y
  rw [hfn, fderiv_sum fun k _ ↦ (hdiff k).const_smul (z k)]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fderiv_const_smul (hdiff k)]
  simp [smul_eq_mul]

/-- Exact sensitivity derivative `∇_z u_M^z(x)` (`Eq. (3.7)`, `eqn:gradz_u`):
`z ↦ u_M^z(x)` is linear, so its Fréchet derivative at every `z` equals its derivative at `0`
and its `k`-th partial derivative equals `cardinalBasis KOp φΩ φb k x`. -/
theorem hasFDerivAt_variationalRecoveryAnsatz_eval
    (hadd : ∀ u v : U, ∀ x, (u + v) x = u x + v x)
    (hsmul : ∀ (c : ℝ) (u : U) x, (c • u) x = c * u x)
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U)
    (x : EuclideanSpace ℝ (Fin d)) (z : ιΩ → ℝ) :
    let L : (ιΩ → ℝ) →L[ℝ] ℝ :=
      ∑ k : ιΩ, cardinalBasis KOp φΩ φb k x • ContinuousLinearMap.proj k
    HasFDerivAt (fun w : ιΩ → ℝ ↦ variationalRecoveryAnsatz KOp φΩ φb w x) L z ∧
      fderiv ℝ (fun w : ιΩ → ℝ ↦ variationalRecoveryAnsatz KOp φΩ φb w x) z =
        fderiv ℝ (fun w : ιΩ → ℝ ↦ variationalRecoveryAnsatz KOp φΩ φb w x) 0 ∧
      ∀ k : ιΩ, fderiv ℝ (fun w : ιΩ → ℝ ↦ variationalRecoveryAnsatz KOp φΩ φb w x) z
        (Pi.single k 1) = variationalRecoveryAnsatz KOp φΩ φb (Pi.single k 1) x := by
  intro L
  have heq : (fun w : ιΩ → ℝ ↦ variationalRecoveryAnsatz KOp φΩ φb w x) = L := by
    ext w
    rw [variationalRecoveryAnsatz_eval_eq_sum hadd hsmul]
    simp [L, mul_comm]
  have hfd : ∀ w : ιΩ → ℝ,
      HasFDerivAt (fun u : ιΩ → ℝ ↦ variationalRecoveryAnsatz KOp φΩ φb u x) L w := by
    intro w; rw [heq]; exact L.hasFDerivAt
  refine ⟨hfd z, ?_, ?_⟩
  · rw [(hfd z).fderiv, (hfd 0).fderiv]
  · intro k
    rw [(hfd z).fderiv, ← cardinalBasis_apply]
    simp [L, Pi.single_apply]

/-- Exact sensitivity derivative `∇_z ∂_j u_M^z(x)` (`Eq. (3.7)`, `eqn:gradz_u`):
`z ↦ ∂_j u_M^z(x)` is linear, so its Fréchet derivative at every `z` is independent of `z`
and its `k`-th partial derivative equals `∂_j (u_M^{e_k})(x)`. -/
theorem hasFDerivAt_fderiv_variationalRecoveryAnsatz_eval
    (hadd : ∀ u v : U, ∀ x, (u + v) x = u x + v x)
    (hsmul : ∀ (c : ℝ) (u : U) x, (c • u) x = c * u x)
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U)
    {x : EuclideanSpace ℝ (Fin d)}
    (hdiff : ∀ k, DifferentiableAt ℝ (fun y ↦ cardinalBasis KOp φΩ φb k y) x)
    (j : Fin d) (z : ιΩ → ℝ) :
    let L : (ιΩ → ℝ) →L[ℝ] ℝ :=
      ∑ k : ιΩ, fderiv ℝ (fun y ↦ cardinalBasis KOp φΩ φb k y) x (EuclideanSpace.single j 1) •
        ContinuousLinearMap.proj k
    HasFDerivAt
        (fun w : ιΩ → ℝ ↦
          fderiv ℝ (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y) x
            (EuclideanSpace.single j 1))
        L z ∧
      fderiv ℝ
        (fun w : ιΩ → ℝ ↦
          fderiv ℝ (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y) x
            (EuclideanSpace.single j 1)) z =
        fderiv ℝ
          (fun w : ιΩ → ℝ ↦
            fderiv ℝ (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y) x
              (EuclideanSpace.single j 1)) 0 ∧
      ∀ k : ιΩ,
        fderiv ℝ
          (fun w : ιΩ → ℝ ↦
            fderiv ℝ (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y) x
              (EuclideanSpace.single j 1)) z
          (Pi.single k 1) =
          fderiv ℝ (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb (Pi.single k 1) y) x
            (EuclideanSpace.single j 1) := by
  intro L
  have heq : (fun w : ιΩ → ℝ ↦
      fderiv ℝ (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y) x
        (EuclideanSpace.single j 1)) = L := by
    ext w
    rw [fderiv_variationalRecoveryAnsatz_eval_eq_sum hadd hsmul KOp φΩ φb hdiff]
    simp [L, mul_comm]
  have hfd : ∀ w : ιΩ → ℝ, HasFDerivAt
      (fun u : ιΩ → ℝ ↦
        fderiv ℝ (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb u y) x
          (EuclideanSpace.single j 1)) L w := by
    intro w; rw [heq]; exact L.hasFDerivAt
  refine ⟨hfd z, ?_, ?_⟩
  · rw [(hfd z).fderiv, (hfd 0).fderiv]
  · intro k
    rw [(hfd z).fderiv, ← cardinalBasis_apply]
    simp [L, Pi.single_apply]

private lemma prod_eq_basis_sum (p : ℝ × (Fin d → ℝ)) :
    p = p.1 • ((1 : ℝ), (0 : Fin d → ℝ)) +
      ∑ j : Fin d, p.2 j • ((0 : ℝ), Pi.single j (1 : ℝ)) := by
  ext
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

private lemma clm_prod_expand (L : ℝ × (Fin d → ℝ) →L[ℝ] ℝ) (p : ℝ × (Fin d → ℝ)) :
    L p = L (1, 0) * p.1 + ∑ j : Fin d, L (0, Pi.single j 1) * p.2 j := by
  conv_lhs => rw [prod_eq_basis_sum p]
  rw [map_add, map_sum]
  simp_rw [map_smul, smul_eq_mul]
  congr 1
  · exact mul_comm _ _
  · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma blm_prod_expand (B : ℝ × (Fin d → ℝ) →L[ℝ] ℝ × (Fin d → ℝ) →L[ℝ] ℝ)
    (p q : ℝ × (Fin d → ℝ)) :
    B p q =
      B (1, 0) (1, 0) * p.1 * q.1 +
      ∑ j : Fin d, B (1, 0) (0, Pi.single j 1) * p.1 * q.2 j +
      ∑ i : Fin d, B (0, Pi.single i 1) (1, 0) * p.2 i * q.1 +
      ∑ i : Fin d, ∑ j : Fin d,
        B (0, Pi.single i 1) (0, Pi.single j 1) * p.2 i * q.2 j := by
  rw [clm_prod_expand (B p) q]
  have h1 : B p (1, 0) =
      B (1, 0) (1, 0) * p.1 + ∑ i : Fin d, B (0, Pi.single i 1) (1, 0) * p.2 i :=
    clm_prod_expand (B.flip ((1 : ℝ), (0 : Fin d → ℝ))) p
  have h2 (j : Fin d) : B p (0, Pi.single j 1) =
      B (1, 0) (0, Pi.single j 1) * p.1 +
        ∑ i : Fin d, B (0, Pi.single i 1) (0, Pi.single j 1) * p.2 i :=
    clm_prod_expand (B.flip ((0 : ℝ), Pi.single j (1 : ℝ))) p
  have hs1 : (∑ i : Fin d, B (0, Pi.single i 1) (1, 0) * p.2 i) * q.1 =
      ∑ i : Fin d, B (0, Pi.single i 1) (1, 0) * p.2 i * q.1 := by
    rw [Finset.sum_mul]
  have hs2 : ∑ j : Fin d,
      (B (1, 0) (0, Pi.single j 1) * p.1 +
        ∑ i : Fin d, B (0, Pi.single i 1) (0, Pi.single j 1) * p.2 i) * q.2 j =
      (∑ j : Fin d, B (1, 0) (0, Pi.single j 1) * p.1 * q.2 j) +
        ∑ i : Fin d, ∑ j : Fin d,
          B (0, Pi.single i 1) (0, Pi.single j 1) * p.2 i * q.2 j := by
    simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
  rw [h1, add_mul, hs1]
  simp_rw [h2]
  rw [hs2]
  ring

private lemma differentiableAt_variationalRecoveryAnsatz
    (hadd : ∀ u v : U, ∀ x, (u + v) x = u x + v x)
    (hsmul : ∀ (c : ℝ) (u : U) x, (c • u) x = c * u x)
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U)
    {x : EuclideanSpace ℝ (Fin d)}
    (hdiff : ∀ k, DifferentiableAt ℝ (fun y ↦ cardinalBasis KOp φΩ φb k y) x)
    (z : ιΩ → ℝ) :
    DifferentiableAt ℝ (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y) x := by
  have hfn : (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y) =
      ∑ k : ιΩ, z k • (fun y ↦ cardinalBasis KOp φΩ φb k y) := by
    ext y
    simpa [Finset.sum_apply] using
      variationalRecoveryAnsatz_eval_eq_sum hadd hsmul KOp φΩ φb z y
  rw [hfn]
  exact DifferentiableAt.sum fun k _ ↦ (hdiff k).const_smul (z k)

private lemma hasDerivAt_ansatz_jet
    (hadd : ∀ u v : U, ∀ x, (u + v) x = u x + v x)
    (hsmul : ∀ (c : ℝ) (u : U) x, (c • u) x = c * u x)
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U)
    {x : EuclideanSpace ℝ (Fin d)}
    (hdiff : ∀ k, DifferentiableAt ℝ (fun y ↦ cardinalBasis KOp φΩ φb k y) x)
    (z w : ιΩ → ℝ) (t : ℝ) :
    let jet (u : U) : ℝ × (Fin d → ℝ) :=
      (u x, fun j ↦ fderiv ℝ (fun y ↦ u y) x (EuclideanSpace.single j 1))
    HasDerivAt (fun s : ℝ ↦ jet (variationalRecoveryAnsatz KOp φΩ φb (z + s • w)))
      (jet (variationalRecoveryAnsatz KOp φΩ φb w)) t := by
  intro jet
  have hlin (s : ℝ) :
      jet (variationalRecoveryAnsatz KOp φΩ φb (z + s • w)) =
        jet (variationalRecoveryAnsatz KOp φΩ φb z) +
          s • jet (variationalRecoveryAnsatz KOp φΩ φb w) := by
    have hu_eq : variationalRecoveryAnsatz KOp φΩ φb (z + s • w) =
        variationalRecoveryAnsatz KOp φΩ φb z +
          s • variationalRecoveryAnsatz KOp φΩ φb w := by
      rw [variationalRecoveryAnsatz_add, variationalRecoveryAnsatz_smul]
    have hdz := differentiableAt_variationalRecoveryAnsatz hadd hsmul KOp φΩ φb hdiff z
    have hdw := differentiableAt_variationalRecoveryAnsatz hadd hsmul KOp φΩ φb hdiff w
    have hfn : (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb (z + s • w) y) =
        (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y) +
          s • (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y) := by
      ext y
      rw [hu_eq, hadd, hsmul]
      rfl
    ext
    · simp only [jet, Prod.fst_add]
      change variationalRecoveryAnsatz KOp φΩ φb (z + s • w) x =
        variationalRecoveryAnsatz KOp φΩ φb z x +
          s * variationalRecoveryAnsatz KOp φΩ φb w x
      rw [hu_eq, hadd, hsmul]
    · simp only [jet, Prod.snd_add]
      rw [hfn, fderiv_add hdz (hdw.const_smul s), fderiv_const_smul hdw]
      simp [smul_eq_mul]
  have haff : HasDerivAt
      (fun s : ℝ ↦ jet (variationalRecoveryAnsatz KOp φΩ φb z) +
        s • jet (variationalRecoveryAnsatz KOp φΩ φb w))
      (jet (variationalRecoveryAnsatz KOp φΩ φb w)) t := by
    simpa using (hasDerivAt_id t).smul_const (jet (variationalRecoveryAnsatz KOp φΩ φb w))
  have heq : (fun s : ℝ ↦ jet (variationalRecoveryAnsatz KOp φΩ φb (z + s • w))) =
      fun s : ℝ ↦ jet (variationalRecoveryAnsatz KOp φΩ φb z) +
        s • jet (variationalRecoveryAnsatz KOp φΩ φb w) := funext hlin
  rwa [heq]

/-- First directional derivative `D_w I_M(z)` of the reduced variational objective
(`Eq. (3.6)`, `eqn:grad-and-hessian`) obtained by differentiation under the integral sign. -/
theorem hasDerivAt_reducedVariationalObj_directional
    (hadd : ∀ u v : U, ∀ x, (u + v) x = u x + v x)
    (hsmul : ∀ (c : ℝ) (u : U) x, (c • u) x = c * u x)
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → ℝ → (Fin d → ℝ) → ℝ)
    (dG : EuclideanSpace ℝ (Fin d) → ℝ → (Fin d → ℝ) →
      ℝ × (Fin d → ℝ) →L[ℝ] ℝ)
    (z w : ιΩ → ℝ)
    (hdiff : ∀ᵐ x ∂(volume.restrict Ω),
      ∀ k, DifferentiableAt ℝ (fun y ↦ cardinalBasis KOp φΩ φb k y) x)
    (hdG : ∀ᵐ x ∂(volume.restrict Ω), ∀ y ξ,
      HasFDerivAt (fun p : ℝ × (Fin d → ℝ) ↦ G x p.1 p.2) (dG x y ξ) (y, ξ))
    (hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun x ↦ G x (variationalRecoveryAnsatz KOp φΩ φb (z + t • w) x)
        (fun j ↦ fderiv ℝ (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb (z + t • w) y) x
          (EuclideanSpace.single j 1)))
      (volume.restrict Ω))
    (hF_int : Integrable
      (fun x ↦ G x (variationalRecoveryAnsatz KOp φΩ φb z x)
        (fun j ↦ fderiv ℝ (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y) x
          (EuclideanSpace.single j 1)))
      (volume.restrict Ω))
    (hF'_meas : AEStronglyMeasurable
      (fun x ↦
        let uz : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y
        let uw : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y
        let ξz := fun j ↦ fderiv ℝ uz x (EuclideanSpace.single j 1)
        let ξw := fun j ↦ fderiv ℝ uw x (EuclideanSpace.single j 1)
        dG x (uz x) ξz (1, 0) * uw x +
          ∑ j : Fin d, dG x (uz x) ξz (0, Pi.single j 1) * ξw j)
      (volume.restrict Ω))
    {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbound_int : Integrable bound (volume.restrict Ω))
    (hbound : ∀ᵐ x ∂(volume.restrict Ω), ∀ t ∈ ball (0 : ℝ) 1,
      ‖let u : EuclideanSpace ℝ (Fin d) → ℝ :=
         fun y ↦ variationalRecoveryAnsatz KOp φΩ φb (z + t • w) y
       let uw : EuclideanSpace ℝ (Fin d) → ℝ :=
         fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y
       let ξ := fun j ↦ fderiv ℝ u x (EuclideanSpace.single j 1)
       let ξw := fun j ↦ fderiv ℝ uw x (EuclideanSpace.single j 1)
       dG x (u x) ξ (1, 0) * uw x +
         ∑ j : Fin d, dG x (u x) ξ (0, Pi.single j 1) * ξw j‖ ≤ bound x) :
    HasDerivAt
      (fun t : ℝ ↦
        reducedVariationalObj KOp φΩ φb
          (fun u : U ↦ variationalEnergy Ω G (fun y ↦ u y)) (z + t • w))
      (∫ x in Ω,
        let uz : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y
        let uw : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y
        let ξz := fun j ↦ fderiv ℝ uz x (EuclideanSpace.single j 1)
        let ξw := fun j ↦ fderiv ℝ uw x (EuclideanSpace.single j 1)
        dG x (uz x) ξz (1, 0) * uw x +
          ∑ j : Fin d, dG x (uz x) ξz (0, Pi.single j 1) * ξw j)
      0 := by
  let F (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    G x (variationalRecoveryAnsatz KOp φΩ φb (z + t • w) x)
      (fun j ↦ fderiv ℝ (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb (z + t • w) y) x
        (EuclideanSpace.single j 1))
  let F' (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    let u : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ variationalRecoveryAnsatz KOp φΩ φb (z + t • w) y
    let uw : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y
    let ξ := fun j ↦ fderiv ℝ u x (EuclideanSpace.single j 1)
    let ξw := fun j ↦ fderiv ℝ uw x (EuclideanSpace.single j 1)
    dG x (u x) ξ (1, 0) * uw x +
      ∑ j : Fin d, dG x (u x) ξ (0, Pi.single j 1) * ξw j
  have hF0 : F 0 = fun x ↦ G x (variationalRecoveryAnsatz KOp φΩ φb z x)
      (fun j ↦ fderiv ℝ (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y) x
        (EuclideanSpace.single j 1)) := by
    ext x; simp [F]
  have hF'0 : F' 0 = fun x ↦
      let uz : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y
      let uw : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y
      let ξz := fun j ↦ fderiv ℝ uz x (EuclideanSpace.single j 1)
      let ξw := fun j ↦ fderiv ℝ uw x (EuclideanSpace.single j 1)
      dG x (uz x) ξz (1, 0) * uw x +
        ∑ j : Fin d, dG x (uz x) ξz (0, Pi.single j 1) * ξw j := by
    ext x; simp [F']
  have hderiv_ae : ∀ᵐ x ∂(volume.restrict Ω), ∀ t ∈ ball (0 : ℝ) 1,
      HasDerivAt (fun s ↦ F s x) (F' t x) t := by
    filter_upwards [hdiff, hdG] with x hx_diff hx_dG t _
    have hjet := hasDerivAt_ansatz_jet hadd hsmul KOp φΩ φb hx_diff z w t
    have hcomp := (hx_dG _ _).comp_hasDerivAt t hjet
    have hval : dG x (variationalRecoveryAnsatz KOp φΩ φb (z + t • w) x)
        (fun j ↦ fderiv ℝ (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb (z + t • w) y) x
          (EuclideanSpace.single j 1))
        (variationalRecoveryAnsatz KOp φΩ φb w x,
          fun j ↦ fderiv ℝ (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y) x
            (EuclideanSpace.single j 1)) = F' t x :=
      clm_prod_expand _ _
    rwa [hval] at hcomp
  have hF0_int : Integrable (F 0) (volume.restrict Ω) := by
    rw [hF0]; exact hF_int
  have hF'0_meas : AEStronglyMeasurable (F' 0) (volume.restrict Ω) := by
    rw [hF'0]; exact hF'_meas
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds (0 : ℝ) zero_lt_one)
    hF_meas hF0_int hF'0_meas hbound hbound_int hderiv_ae).2
  simpa [F, hF'0, reducedVariationalObj_apply, variationalEnergy_apply] using hmain

/-- Second directional derivative `D^2_{v, w} I_M(z)` of the reduced variational objective
(`Eq. (3.6)`, `eqn:grad-and-hessian`) and symmetry when `d2G` is symmetric. -/
theorem hasDerivAt_reducedVariationalObj_second_directional
    (hadd : ∀ u v : U, ∀ x, (u + v) x = u x + v x)
    (hsmul : ∀ (c : ℝ) (u : U) x, (c • u) x = c * u x)
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (dG : EuclideanSpace ℝ (Fin d) → ℝ → (Fin d → ℝ) →
      ℝ × (Fin d → ℝ) →L[ℝ] ℝ)
    (d2G : EuclideanSpace ℝ (Fin d) → ℝ → (Fin d → ℝ) →
      ℝ × (Fin d → ℝ) →L[ℝ] ℝ × (Fin d → ℝ) →L[ℝ] ℝ)
    (z v w : ιΩ → ℝ)
    (hdiff : ∀ᵐ x ∂(volume.restrict Ω),
      ∀ k, DifferentiableAt ℝ (fun y ↦ cardinalBasis KOp φΩ φb k y) x)
    (hd2G : ∀ᵐ x ∂(volume.restrict Ω), ∀ y ξ,
      HasFDerivAt (fun p : ℝ × (Fin d → ℝ) ↦ dG x p.1 p.2) (d2G x y ξ) (y, ξ))
    (hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun x ↦
        let u : EuclideanSpace ℝ (Fin d) → ℝ :=
          fun y ↦ variationalRecoveryAnsatz KOp φΩ φb (z + s • v) y
        let uw : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y
        let ξ := fun j ↦ fderiv ℝ u x (EuclideanSpace.single j 1)
        let ξw := fun j ↦ fderiv ℝ uw x (EuclideanSpace.single j 1)
        dG x (u x) ξ (1, 0) * uw x +
          ∑ j : Fin d, dG x (u x) ξ (0, Pi.single j 1) * ξw j)
      (volume.restrict Ω))
    (hF_int : Integrable
      (fun x ↦
        let uz : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y
        let uw : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y
        let ξz := fun j ↦ fderiv ℝ uz x (EuclideanSpace.single j 1)
        let ξw := fun j ↦ fderiv ℝ uw x (EuclideanSpace.single j 1)
        dG x (uz x) ξz (1, 0) * uw x +
          ∑ j : Fin d, dG x (uz x) ξz (0, Pi.single j 1) * ξw j)
      (volume.restrict Ω))
    (hF'_meas : AEStronglyMeasurable
      (fun x ↦
        let uz : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y
        let uv : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb v y
        let uw : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y
        let ξz := fun j ↦ fderiv ℝ uz x (EuclideanSpace.single j 1)
        let ξv := fun j ↦ fderiv ℝ uv x (EuclideanSpace.single j 1)
        let ξw := fun j ↦ fderiv ℝ uw x (EuclideanSpace.single j 1)
        d2G x (uz x) ξz (uv x, ξv) (uw x, ξw))
      (volume.restrict Ω))
    {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbound_int : Integrable bound (volume.restrict Ω))
    (hbound : ∀ᵐ x ∂(volume.restrict Ω), ∀ s ∈ ball (0 : ℝ) 1,
      ‖let u : EuclideanSpace ℝ (Fin d) → ℝ :=
         fun y ↦ variationalRecoveryAnsatz KOp φΩ φb (z + s • v) y
       let uv : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb v y
       let uw : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y
       let ξ := fun j ↦ fderiv ℝ u x (EuclideanSpace.single j 1)
       let ξv := fun j ↦ fderiv ℝ uv x (EuclideanSpace.single j 1)
       let ξw := fun j ↦ fderiv ℝ uw x (EuclideanSpace.single j 1)
       d2G x (u x) ξ (uv x, ξv) (uw x, ξw)‖ ≤ bound x) :
    HasDerivAt
      (fun s : ℝ ↦
        ∫ x in Ω,
          let u : EuclideanSpace ℝ (Fin d) → ℝ :=
            fun y ↦ variationalRecoveryAnsatz KOp φΩ φb (z + s • v) y
          let uw : EuclideanSpace ℝ (Fin d) → ℝ :=
            fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y
          let ξ := fun j ↦ fderiv ℝ u x (EuclideanSpace.single j 1)
          let ξw := fun j ↦ fderiv ℝ uw x (EuclideanSpace.single j 1)
          dG x (u x) ξ (1, 0) * uw x +
            ∑ j : Fin d, dG x (u x) ξ (0, Pi.single j 1) * ξw j)
      (∫ x in Ω,
        let uz : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y
        let uv : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb v y
        let uw : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y
        let ξz := fun j ↦ fderiv ℝ uz x (EuclideanSpace.single j 1)
        let ξv := fun j ↦ fderiv ℝ uv x (EuclideanSpace.single j 1)
        let ξw := fun j ↦ fderiv ℝ uw x (EuclideanSpace.single j 1)
        d2G x (uz x) ξz (1, 0) (1, 0) * uv x * uw x +
          ∑ j : Fin d, d2G x (uz x) ξz (1, 0) (0, Pi.single j 1) * uv x * ξw j +
          ∑ i : Fin d, d2G x (uz x) ξz (0, Pi.single i 1) (1, 0) * ξv i * uw x +
          ∑ i : Fin d, ∑ j : Fin d,
            d2G x (uz x) ξz (0, Pi.single i 1) (0, Pi.single j 1) * ξv i * ξw j)
      0 := by
  let F (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    let u : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ variationalRecoveryAnsatz KOp φΩ φb (z + s • v) y
    let uw : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y
    let ξ := fun j ↦ fderiv ℝ u x (EuclideanSpace.single j 1)
    let ξw := fun j ↦ fderiv ℝ uw x (EuclideanSpace.single j 1)
    dG x (u x) ξ (1, 0) * uw x +
      ∑ j : Fin d, dG x (u x) ξ (0, Pi.single j 1) * ξw j
  let F' (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    let u : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ variationalRecoveryAnsatz KOp φΩ φb (z + s • v) y
    let uv : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb v y
    let uw : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y
    let ξ := fun j ↦ fderiv ℝ u x (EuclideanSpace.single j 1)
    let ξv := fun j ↦ fderiv ℝ uv x (EuclideanSpace.single j 1)
    let ξw := fun j ↦ fderiv ℝ uw x (EuclideanSpace.single j 1)
    d2G x (u x) ξ (uv x, ξv) (uw x, ξw)
  have hF0 : F 0 = fun x ↦
      let uz : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y
      let uw : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y
      let ξz := fun j ↦ fderiv ℝ uz x (EuclideanSpace.single j 1)
      let ξw := fun j ↦ fderiv ℝ uw x (EuclideanSpace.single j 1)
      dG x (uz x) ξz (1, 0) * uw x +
        ∑ j : Fin d, dG x (uz x) ξz (0, Pi.single j 1) * ξw j := by
    ext x; simp [F]
  have hF'0 : F' 0 = fun x ↦
      let uz : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y
      let uv : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb v y
      let uw : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y
      let ξz := fun j ↦ fderiv ℝ uz x (EuclideanSpace.single j 1)
      let ξv := fun j ↦ fderiv ℝ uv x (EuclideanSpace.single j 1)
      let ξw := fun j ↦ fderiv ℝ uw x (EuclideanSpace.single j 1)
      d2G x (uz x) ξz (uv x, ξv) (uw x, ξw) := by
    ext x; simp [F']
  have hderiv_ae : ∀ᵐ x ∂(volume.restrict Ω), ∀ s ∈ ball (0 : ℝ) 1,
      HasDerivAt (fun r ↦ F r x) (F' s x) s := by
    filter_upwards [hdiff, hd2G] with x hx_diff hx_d2G s _
    have hjet := hasDerivAt_ansatz_jet hadd hsmul KOp φΩ φb hx_diff z v s
    let qw : ℝ × (Fin d → ℝ) :=
      (variationalRecoveryAnsatz KOp φΩ φb w x,
        fun j ↦ fderiv ℝ (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y) x
          (EuclideanSpace.single j 1))
    have heval := (ContinuousLinearMap.apply ℝ ℝ qw).hasFDerivAt.comp
      (variationalRecoveryAnsatz KOp φΩ φb (z + s • v) x,
        fun j ↦ fderiv ℝ (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb (z + s • v) y) x
          (EuclideanSpace.single j 1))
      (hx_d2G _ _)
    have hcomp := heval.comp_hasDerivAt s hjet
    have hFeq : (fun r ↦ F r x) =
        (fun p : ℝ × (Fin d → ℝ) ↦ dG x p.1 p.2 qw) ∘
          fun r ↦ (variationalRecoveryAnsatz KOp φΩ φb (z + r • v) x,
            fun j ↦ fderiv ℝ (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb (z + r • v) y) x
              (EuclideanSpace.single j 1)) := by
      ext r
      exact (clm_prod_expand (dG x _ _) qw).symm
    rw [hFeq]
    exact hcomp
  have hF0_int : Integrable (F 0) (volume.restrict Ω) := by
    rw [hF0]; exact hF_int
  have hF'0_meas : AEStronglyMeasurable (F' 0) (volume.restrict Ω) := by
    rw [hF'0]; exact hF'_meas
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds (0 : ℝ) zero_lt_one)
    hF_meas hF0_int hF'0_meas hbound hbound_int hderiv_ae).2
  have hexp : ∫ x in Ω, F' 0 x =
      ∫ x in Ω,
        let uz : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y
        let uv : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb v y
        let uw : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y
        let ξz := fun j ↦ fderiv ℝ uz x (EuclideanSpace.single j 1)
        let ξv := fun j ↦ fderiv ℝ uv x (EuclideanSpace.single j 1)
        let ξw := fun j ↦ fderiv ℝ uw x (EuclideanSpace.single j 1)
        d2G x (uz x) ξz (1, 0) (1, 0) * uv x * uw x +
          ∑ j : Fin d, d2G x (uz x) ξz (1, 0) (0, Pi.single j 1) * uv x * ξw j +
          ∑ i : Fin d, d2G x (uz x) ξz (0, Pi.single i 1) (1, 0) * ξv i * uw x +
          ∑ i : Fin d, ∑ j : Fin d,
            d2G x (uz x) ξz (0, Pi.single i 1) (0, Pi.single j 1) * ξv i * ξw j := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    let uz : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y
    let uv : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb v y
    let uw : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y
    let ξz := fun j ↦ fderiv ℝ uz x (EuclideanSpace.single j 1)
    let ξv := fun j ↦ fderiv ℝ uv x (EuclideanSpace.single j 1)
    let ξw := fun j ↦ fderiv ℝ uw x (EuclideanSpace.single j 1)
    change d2G x
      (variationalRecoveryAnsatz KOp φΩ φb (z + (0 : ℝ) • v) x)
      (fun j ↦ fderiv ℝ (fun y ↦ variationalRecoveryAnsatz KOp φΩ φb (z + (0 : ℝ) • v) y) x
        (EuclideanSpace.single j 1))
      (uv x, ξv) (uw x, ξw) = _
    simp only [zero_smul, add_zero]
    exact blm_prod_expand (d2G x (uz x) ξz) (uv x, ξv) (uw x, ξw)
  rwa [hexp] at hmain

/-- Symmetry of the Hessian bilinear form `∇²_z I_M(z)` when `d2G` is symmetric (`Eq. (3.6)`). -/
theorem reducedVariationalObj_hessian_symm
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : ιΩ → StrongDual ℝ U) (φb : ιb → StrongDual ℝ U)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (d2G : EuclideanSpace ℝ (Fin d) → ℝ → (Fin d → ℝ) →
      ℝ × (Fin d → ℝ) →L[ℝ] ℝ × (Fin d → ℝ) →L[ℝ] ℝ)
    (z v w : ιΩ → ℝ)
    (hsymm : ∀ᵐ x ∂(volume.restrict Ω),
      let uz : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y
      let ξz := fun j ↦ fderiv ℝ uz x (EuclideanSpace.single j 1)
      ∀ p q, d2G x (uz x) ξz p q = d2G x (uz x) ξz q p) :
    (∫ x in Ω,
      let uz : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y
      let uv : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb v y
      let uw : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y
      let ξz := fun j ↦ fderiv ℝ uz x (EuclideanSpace.single j 1)
      let ξv := fun j ↦ fderiv ℝ uv x (EuclideanSpace.single j 1)
      let ξw := fun j ↦ fderiv ℝ uw x (EuclideanSpace.single j 1)
      d2G x (uz x) ξz (uv x, ξv) (uw x, ξw)) =
    (∫ x in Ω,
      let uz : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb z y
      let uv : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb v y
      let uw : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ variationalRecoveryAnsatz KOp φΩ φb w y
      let ξz := fun j ↦ fderiv ℝ uz x (EuclideanSpace.single j 1)
      let ξv := fun j ↦ fderiv ℝ uv x (EuclideanSpace.single j 1)
      let ξw := fun j ↦ fderiv ℝ uw x (EuclideanSpace.single j 1)
      d2G x (uz x) ξz (uw x, ξw) (uv x, ξv)) := by
  refine integral_congr_ae ?_
  filter_upwards [hsymm] with x hx
  exact hx _ _

end SensitivityAndDerivatives

/-! ## Newton Iteration and Quadratic Poisson Dirichlet Functional (`Example 3.1`) -/

section NewtonAndPoisson

/-- One Newton step `z_{k+1} = z_k - H(z_k)⁻¹ g(z_k)` (`Algorithm 1`, line 857). -/
def newtonStep {n : ℕ} (g : (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  z - (H z)⁻¹.mulVec (g z)

/-- Definitional unfolding of `newtonStep`. -/
theorem newtonStep_def {n : ℕ} (g : (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    newtonStep g H = fun z ↦ z - (H z)⁻¹.mulVec (g z) := by
  unfold newtonStep; rfl

/-- Evaluation of `newtonStep`. -/
@[simp]
theorem newtonStep_apply {n : ℕ} (g : (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    newtonStep g H z = z - (H z)⁻¹.mulVec (g z) := by
  unfold newtonStep; rfl

/-- Quadratic objective `Q(z) = (1 / 2) * zᵀ A z - bᵀ z + c`. -/
def quadraticObjective {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (c : ℝ) (z : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z ⬝ᵥ (A *ᵥ z)) - b ⬝ᵥ z + c

/-- Definitional unfolding of `quadraticObjective`. -/
theorem quadraticObjective_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (c : ℝ) :
    quadraticObjective A b c = fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (A *ᵥ z)) - b ⬝ᵥ z + c := by
  unfold quadraticObjective; rfl

/-- Evaluation of `quadraticObjective`. -/
@[simp]
theorem quadraticObjective_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (c : ℝ) (z : Fin n → ℝ) :
    quadraticObjective A b c z = (1 / 2 : ℝ) * (z ⬝ᵥ (A *ᵥ z)) - b ⬝ᵥ z + c := by
  unfold quadraticObjective; rfl

/-- Single-step exact convergence of Newton's method for a positive-definite quadratic objective
`Q(z) = (1 / 2) * zᵀ A z - bᵀ z + c`: from any initial guess `z`, `newtonStep` reaches the
unique global minimizer `z^* = A⁻¹ b` in one iteration (`Example 3.1`, lines 938–940). -/
theorem newtonStep_quadratic_eq_minimizer {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (b : Fin n → ℝ) (c : ℝ) (z : Fin n → ℝ) :
    let z_star := newtonStep (fun w ↦ A *ᵥ w - b) (fun _ ↦ A) z
    z_star = A⁻¹ *ᵥ b ∧
      IsMinOn (quadraticObjective A b c) Set.univ z_star ∧
      ∀ w : Fin n → ℝ, IsMinOn (quadraticObjective A b c) Set.univ w → w = z_star := by
  intro z_star
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hz_eq : z_star = A⁻¹ *ᵥ b := by
    simp only [z_star, newtonStep_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
    abel
  have hsymm : Aᵀ = A := by
    ext i j
    have hij := congrFun (congrFun hA.isHermitian i) j
    simpa [Matrix.conjTranspose_apply, star_trivial] using hij
  have hAz : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hquad_diff (w : Fin n → ℝ) :
      quadraticObjective A b c w - quadraticObjective A b c (A⁻¹ *ᵥ b) =
        (1 / 2 : ℝ) * ((w - A⁻¹ *ᵥ b) ⬝ᵥ (A *ᵥ (w - A⁻¹ *ᵥ b))) := by
    set u := A⁻¹ *ᵥ b
    have hdot_symm : u ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ b := by
      rw [Matrix.dotProduct_mulVec, ← hsymm, Matrix.vecMul_transpose, hAz, dotProduct_comm]
    simp only [quadraticObjective_apply, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hAz]
    rw [hdot_symm, dotProduct_comm b u, dotProduct_comm b w]
    ring
  have hmin : IsMinOn (quadraticObjective A b c) Set.univ (A⁻¹ *ᵥ b) := by
    intro w _
    have hnonneg : 0 ≤ (w - A⁻¹ *ᵥ b) ⬝ᵥ (A *ᵥ (w - A⁻¹ *ᵥ b)) := by
      simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (w - A⁻¹ *ᵥ b)
    have hhalf : 0 ≤ (1 / 2 : ℝ) * ((w - A⁻¹ *ᵥ b) ⬝ᵥ (A *ᵥ (w - A⁻¹ *ᵥ b))) :=
      mul_nonneg (by norm_num) hnonneg
    exact sub_nonneg.mp (hquad_diff w ▸ hhalf)
  refine ⟨hz_eq, hz_eq ▸ hmin, fun w hw ↦ ?_⟩
  rw [hz_eq]
  by_contra hne
  have hsub_ne : w - A⁻¹ *ᵥ b ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < (w - A⁻¹ *ᵥ b) ⬝ᵥ (A *ᵥ (w - A⁻¹ *ᵥ b)) := by
    simpa [star_trivial] using hA.dotProduct_mulVec_pos hsub_ne
  have hhalf : 0 < (1 / 2 : ℝ) * ((w - A⁻¹ *ᵥ b) ⬝ᵥ (A *ᵥ (w - A⁻¹ *ᵥ b))) :=
    mul_pos (by norm_num) hpos
  have hle : quadraticObjective A b c w ≤ quadraticObjective A b c (A⁻¹ *ᵥ b) := hw (mem_univ _)
  exact not_lt_of_ge (sub_nonpos.mpr hle) (hquad_diff w ▸ hhalf)

/-- Dirichlet energy functional `J(u) = ∫ x in Ω, (1 / 2) * ∑ j, (∂_j u(x))^2`
(`Example 3.1`, `eg:Poisson`). -/
def poissonDirichletFunctional {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, (1 / 2 : ℝ) * ∑ j : Fin d, (fderiv ℝ u x (EuclideanSpace.single j 1)) ^ 2

/-- Definitional unfolding of `poissonDirichletFunctional`. -/
theorem poissonDirichletFunctional_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    poissonDirichletFunctional Ω = fun u ↦
      ∫ x in Ω, (1 / 2 : ℝ) * ∑ j : Fin d, (fderiv ℝ u x (EuclideanSpace.single j 1)) ^ 2 := by
  unfold poissonDirichletFunctional; rfl

/-- Evaluation of `poissonDirichletFunctional`. -/
@[simp]
theorem poissonDirichletFunctional_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    poissonDirichletFunctional Ω u =
      ∫ x in Ω, (1 / 2 : ℝ) * ∑ j : Fin d, (fderiv ℝ u x (EuclideanSpace.single j 1)) ^ 2 := by
  unfold poissonDirichletFunctional; rfl

/-- `poissonDirichletFunctional` is a special case of `variationalEnergy`. -/
theorem poissonDirichletFunctional_eq_variationalEnergy {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    poissonDirichletFunctional Ω u =
      variationalEnergy Ω (fun _ _ ξ ↦ (1 / 2 : ℝ) * ∑ j : Fin d, ξ j ^ 2) u := by
  rw [poissonDirichletFunctional_apply, variationalEnergy_apply]

/-- Explicit quadratic representation of the Dirichlet energy evaluated on the optimal recovery
ansatz `u_M^{(z, b)}` with inhomogeneous boundary data `b` (`Example 3.1`, `eg:Poisson`,
lines 924–934). -/
theorem poissonDirichletFunctional_inhomogeneous_eq_quadratic
    {d MΩ Mb : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [CoeFun U fun _ ↦ EuclideanSpace ℝ (Fin d) → ℝ]
    (hadd : ∀ u v : U, ∀ x, (u + v) x = u x + v x)
    (hsmul : ∀ (c : ℝ) (u : U) x, (c • u) x = c * u x)
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U)
    (φΩ : Fin MΩ → StrongDual ℝ U) (φb : Fin Mb → StrongDual ℝ U)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hdiff : ∀ (k : Fin MΩ ⊕ Fin Mb) (x : EuclideanSpace ℝ (Fin d)),
      DifferentiableAt ℝ (fun y ↦ KOp (Sum.elim φΩ φb k) y) x)
    (hint : ∀ (j : Fin d) (k₁ k₂ : Fin MΩ ⊕ Fin Mb),
      Integrable (fun x ↦
        fderiv ℝ (fun y ↦ KOp (Sum.elim φΩ φb k₁) y) x (EuclideanSpace.single j 1) *
          fderiv ℝ (fun y ↦ KOp (Sum.elim φΩ φb k₂) y) x (EuclideanSpace.single j 1))
        (volume.restrict Ω))
    (b : Fin Mb → ℝ) :
    let φ := Sum.elim φΩ φb
    let Ginv := (obsGramMatrix KOp φ)⁻¹
    let B : Matrix (Fin MΩ ⊕ Fin Mb) (Fin MΩ ⊕ Fin Mb) ℝ :=
      Matrix.of fun k₁ k₂ ↦
        ∑ j : Fin d, ∫ x in Ω,
          fderiv ℝ (fun y ↦ KOp (φ k₁) y) x (EuclideanSpace.single j 1) *
            fderiv ℝ (fun y ↦ KOp (φ k₂) y) x (EuclideanSpace.single j 1)
    let Atot : Matrix (Fin MΩ ⊕ Fin Mb) (Fin MΩ ⊕ Fin Mb) ℝ := Ginvᵀ * B * Ginv
    let AΩΩ : Matrix (Fin MΩ) (Fin MΩ) ℝ := Atot.submatrix Sum.inl Sum.inl
    let AΩb : Matrix (Fin MΩ) (Fin Mb) ℝ := Atot.submatrix Sum.inl Sum.inr
    let Abb : Matrix (Fin Mb) (Fin Mb) ℝ := Atot.submatrix Sum.inr Sum.inr
    ∀ z : Fin MΩ → ℝ,
      poissonDirichletFunctional Ω
          (fun y ↦ optimalRecoveryRepresenter KOp φ (Sum.elim z b) y) =
        quadraticObjective AΩΩ (-(AΩb *ᵥ b)) ((1 / 2 : ℝ) * (b ⬝ᵥ (Abb *ᵥ b))) z := by
  intro φ Ginv B Atot AΩΩ AΩb Abb z
  set y : Fin MΩ ⊕ Fin Mb → ℝ := Sum.elim z b
  set w : Fin MΩ ⊕ Fin Mb → ℝ := Ginv *ᵥ y
  have hu_eq : (fun x ↦ optimalRecoveryRepresenter KOp φ y x) =
      ∑ k : Fin MΩ ⊕ Fin Mb, w k • (fun x ↦ KOp (φ k) x) := by
    ext x
    rw [optimalRecoveryRepresenter_def]
    have h0 : ∀ t, (0 : U) t = 0 := coe_zero_of_smul hsmul
    rw [coe_sum_eval hadd h0]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, Ginv, φ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact hsmul _ (KOp (Sum.elim φΩ φb k)) x
  have hderiv_sq (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
      (fderiv ℝ (fun t ↦ optimalRecoveryRepresenter KOp φ y t) x
          (EuclideanSpace.single j 1)) ^ 2 =
        ∑ k₁ : Fin MΩ ⊕ Fin Mb, ∑ k₂ : Fin MΩ ⊕ Fin Mb,
          (w k₁ * w k₂) *
            (fderiv ℝ (fun t ↦ KOp (φ k₁) t) x (EuclideanSpace.single j 1) *
              fderiv ℝ (fun t ↦ KOp (φ k₂) t) x (EuclideanSpace.single j 1)) := by
    have hdiff' : ∀ k : Fin MΩ ⊕ Fin Mb,
        DifferentiableAt ℝ (fun t ↦ KOp (φ k) t) x := fun k ↦ hdiff k x
    rw [hu_eq, fderiv_sum fun k _ ↦ (hdiff' k).const_smul (w k)]
    simp only [sum_apply]
    have hterm (k : Fin MΩ ⊕ Fin Mb) :
        fderiv ℝ (w k • (fun t ↦ KOp (φ k) t)) x (EuclideanSpace.single j 1) =
          w k * fderiv ℝ (fun t ↦ KOp (φ k) t) x (EuclideanSpace.single j 1) := by
      rw [fderiv_const_smul (hdiff' k)]
      simp [smul_eq_mul]
    simp_rw [hterm]
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    ring
  have hint_tot :
      poissonDirichletFunctional Ω (fun t ↦ optimalRecoveryRepresenter KOp φ y t) =
        (1 / 2 : ℝ) * (y ⬝ᵥ (Atot *ᵥ y)) := by
    simp only [poissonDirichletFunctional_apply, hderiv_sq]
    rw [integral_const_mul]
    congr 1
    have hint_k₁ (j : Fin d) (k₁ : Fin MΩ ⊕ Fin Mb) :
        Integrable (fun x ↦ ∑ k₂ : Fin MΩ ⊕ Fin Mb, w k₁ * w k₂ *
          (fderiv ℝ (fun t ↦ KOp (φ k₁) t) x (EuclideanSpace.single j 1) *
            fderiv ℝ (fun t ↦ KOp (φ k₂) t) x (EuclideanSpace.single j 1)))
          (volume.restrict Ω) :=
      MeasureTheory.integrable_finsetSum _ fun k₂ _ ↦
        (hint j k₁ k₂).const_mul (w k₁ * w k₂)
    have hint_j (j : Fin d) :
        Integrable (fun x ↦ ∑ k₁ : Fin MΩ ⊕ Fin Mb, ∑ k₂ : Fin MΩ ⊕ Fin Mb, w k₁ * w k₂ *
          (fderiv ℝ (fun t ↦ KOp (φ k₁) t) x (EuclideanSpace.single j 1) *
            fderiv ℝ (fun t ↦ KOp (φ k₂) t) x (EuclideanSpace.single j 1)))
          (volume.restrict Ω) :=
      MeasureTheory.integrable_finsetSum _ fun k₁ _ ↦ hint_k₁ j k₁
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_j j]
    have hsum_j : ∀ j : Fin d,
        (∫ x in Ω, ∑ k₁ : Fin MΩ ⊕ Fin Mb, ∑ k₂ : Fin MΩ ⊕ Fin Mb, w k₁ * w k₂ *
          (fderiv ℝ (fun t ↦ KOp (φ k₁) t) x (EuclideanSpace.single j 1) *
            fderiv ℝ (fun t ↦ KOp (φ k₂) t) x (EuclideanSpace.single j 1))) =
        ∑ k₁ : Fin MΩ ⊕ Fin Mb, ∑ k₂ : Fin MΩ ⊕ Fin Mb, w k₁ * w k₂ *
          ∫ x in Ω,
            fderiv ℝ (fun t ↦ KOp (φ k₁) t) x (EuclideanSpace.single j 1) *
              fderiv ℝ (fun t ↦ KOp (φ k₂) t) x (EuclideanSpace.single j 1) := by
      intro j
      rw [MeasureTheory.integral_finsetSum _ fun k₁ _ ↦ hint_k₁ j k₁]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum _ fun k₂ _ ↦
        (hint j k₁ k₂).const_mul (w k₁ * w k₂)]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      exact integral_const_mul _ _
    simp_rw [hsum_j]
    rw [Finset.sum_comm]
    have hquad : y ⬝ᵥ (Atot *ᵥ y) = w ⬝ᵥ (B *ᵥ w) := by
      simp only [Atot, w]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    rw [hquad]
    simp only [dotProduct, Matrix.mulVec, B, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hB_symm : Bᵀ = B := by
    ext k₁ k₂
    simp only [Matrix.transpose_apply, B, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_comm (fderiv ℝ (fun t ↦ KOp (φ k₂) t) _ _)]
  have hAtot_symm : Atotᵀ = Atot := by
    simp only [Atot, Matrix.transpose_mul, Matrix.transpose_transpose, hB_symm, Matrix.mul_assoc]
  have hblock : y ⬝ᵥ (Atot *ᵥ y) =
      z ⬝ᵥ (AΩΩ *ᵥ z) + 2 * ((-(AΩb *ᵥ b)) ⬝ᵥ z) * (-1) + b ⬝ᵥ (Abb *ᵥ b) := by
    have hcross : ∑ i : Fin MΩ, z i * ∑ j : Fin Mb, Atot (Sum.inl i) (Sum.inr j) * b j =
        ∑ j : Fin Mb, b j * ∑ i : Fin MΩ, Atot (Sum.inr j) (Sum.inl i) * z i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hij := congrFun (congrFun hAtot_symm (Sum.inr j)) (Sum.inl i)
      simp only [Matrix.transpose_apply] at hij
      rw [hij]
      ring
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, y, Sum.elim_inl, Sum.elim_inr,
      AΩΩ, AΩb, Abb, Matrix.submatrix_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have h1 : ∑ x : Fin MΩ, z x *
        (∑ x₁ : Fin MΩ, Atot (Sum.inl x) (Sum.inl x₁) * z x₁ +
          ∑ x₂ : Fin Mb, Atot (Sum.inl x) (Sum.inr x₂) * b x₂) =
        (∑ i : Fin MΩ, z i * ∑ i₁ : Fin MΩ, Atot (Sum.inl i) (Sum.inl i₁) * z i₁) +
          ∑ i : Fin MΩ, z i * ∑ j : Fin Mb, Atot (Sum.inl i) (Sum.inr j) * b j := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have h2 : ∑ x : Fin Mb, b x *
        (∑ x₁ : Fin MΩ, Atot (Sum.inr x) (Sum.inl x₁) * z x₁ +
          ∑ x₂ : Fin Mb, Atot (Sum.inr x) (Sum.inr x₂) * b x₂) =
        (∑ j : Fin Mb, b j * ∑ i : Fin MΩ, Atot (Sum.inr j) (Sum.inl i) * z i) +
          ∑ j : Fin Mb, b j * ∑ j₁ : Fin Mb, Atot (Sum.inr j) (Sum.inr j₁) * b j₁ := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have h3 : ∑ i : Fin MΩ, (∑ j : Fin Mb, Atot (Sum.inl i) (Sum.inr j) * b j) * z i =
        ∑ i : Fin MΩ, z i * ∑ j : Fin Mb, Atot (Sum.inl i) (Sum.inr j) * b j :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [h1, h2, ← hcross, h3]
    ring
  rw [hint_tot, hblock, quadraticObjective_apply]
  ring

end NewtonAndPoisson

/-! ## Regularized Variational Problem (`Section 3.2`, `Eq. (3.10)`) -/

section RegularizedVariational

/-- Tikhonov-regularized variational objective `J_γ(u) = J(u) + γ ‖u‖_U²`
(`Eq. (3.10)`, `eqn:regularized-Var`). -/
def regularizedVariationalFunctional {H : Type*} [Norm H] (J : H → ℝ) (γ : ℝ) (u : H) : ℝ :=
  J u + γ * ‖u‖ ^ 2

/-- Definitional unfolding of `regularizedVariationalFunctional`. -/
theorem regularizedVariationalFunctional_def {H : Type*} [Norm H] (J : H → ℝ) (γ : ℝ) :
    regularizedVariationalFunctional J γ = fun u ↦ J u + γ * ‖u‖ ^ 2 := by
  unfold regularizedVariationalFunctional; rfl

/-- Evaluation of `regularizedVariationalFunctional`. -/
@[simp]
theorem regularizedVariationalFunctional_apply {H : Type*} [Norm H]
    (J : H → ℝ) (γ : ℝ) (u : H) :
    regularizedVariationalFunctional J γ u = J u + γ * ‖u‖ ^ 2 := by
  unfold regularizedVariationalFunctional; rfl

/-- On a real Hilbert space `H`, `regularizedVariationalFunctional J γ` agrees with
`J(u) + γ * dualityNormSq (rieszDualityOp H) u` (`Eq. (3.10)`). -/
theorem regularizedVariationalFunctional_eq_dualityNormSq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) (γ : ℝ) (u : H) :
    regularizedVariationalFunctional J γ u =
      J u + γ * dualityNormSq (rieszDualityOp H) u := by
  simp [regularizedVariationalFunctional_apply]

/-- The homogeneous constraint subspace `V₀ = {u : H | ∀ j, φb j u = 0}` is norm-closed. -/
theorem isClosed_homogeneousConstraintSet {H ιb : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (φb : ιb → StrongDual ℝ H) :
    IsClosed {u : H | ∀ j, φb j u = 0} := by
  have heq : {u : H | ∀ j, φb j u = 0} = ⋂ j : ιb, (φb j) ⁻¹' {0} := by
    ext u; simp
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_singleton.preimage (φb j).continuous

/-- The homogeneous constraint subspace `V₀ = {u : H | ∀ j, φb j u = 0}` is convex. -/
theorem convex_homogeneousConstraintSet {H ιb : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (φb : ιb → StrongDual ℝ H) :
    Convex ℝ {u : H | ∀ j, φb j u = 0} := by
  intro u hu v hv a b _ _ _ j
  simp [map_add, map_smul, hu j, hv j]

/-- For `γ > 0`, if `J` is bounded below on `V₀ = {u : H | ∀ j, φb j u = 0}`, then
`regularizedVariationalFunctional J γ` is norm-coercive on `V₀`
(`Section 3.2`, lines 970–973). -/
theorem isNormCoerciveOn_regularizedVariationalFunctional {H ιb : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (φb : ιb → StrongDual ℝ H) {J : H → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hbdd : ∃ m : ℝ, ∀ u ∈ {u : H | ∀ j, φb j u = 0}, m ≤ J u) :
    TauCeti.IsNormCoerciveOn (fun u ↦ (regularizedVariationalFunctional J γ u : EReal))
      {u : H | ∀ j, φb j u = 0} := by
  obtain ⟨m, hm⟩ := hbdd
  refine TauCeti.isNormCoerciveOn_of_rpow_norm_le (α := γ) (β := -m) (p := 2)
    hγ (by norm_num) fun u hu ↦ EReal.coe_le_coe_iff.mpr ?_
  rw [Real.rpow_two, regularizedVariationalFunctional_apply]
  linarith [hm u hu]

/-- On a real Hilbert space `H`, for any `γ > 0`, if `J` is bounded below, convex, and
lower semicontinuous on `V₀ = {u : H | ∀ j, φb j u = 0}`, then there exists a unique
`γ`-regularized minimizer `u_γ^* ∈ V₀` (`Eq. (3.10)`, `eqn:regularized-Var`, line 973). -/
theorem existsUnique_regularized_minimizer {H ιb : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φb : ιb → StrongDual ℝ H) {J : H → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hbdd : ∃ m : ℝ, ∀ u ∈ {u : H | ∀ j, φb j u = 0}, m ≤ J u)
    (hJ_conv : ConvexOn ℝ {u : H | ∀ j, φb j u = 0} J)
    (hJ_lsc : LowerSemicontinuousOn J {u : H | ∀ j, φb j u = 0}) :
    ∃! u_star : H,
      (∀ j, φb j u_star = 0) ∧
        IsMinOn (regularizedVariationalFunctional J γ) {u : H | ∀ j, φb j u = 0} u_star := by
  let V₀ : Set H := {u : H | ∀ j, φb j u = 0}
  have hV₀_ne : V₀.Nonempty := ⟨0, fun j ↦ map_zero (φb j)⟩
  have hV₀_closed : IsClosed V₀ := isClosed_homogeneousConstraintSet φb
  have hnorm_sc : StrictConvexOn ℝ V₀ (fun u : H ↦ γ * ‖u‖ ^ 2) := by
    have h2 : StrictConvexOn ℝ Set.univ (fun u : H ↦ ‖u‖ ^ 2) := by
      have hr := TauCeti.strictConvexOn_norm_rpow (E := H) (q := 2) (by norm_num)
      simpa [Real.rpow_two] using hr
    refine ⟨convex_homogeneousConstraintSet φb, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hlt := h2.2 (mem_univ x) (mem_univ y) hxy ha hb hab
    simp only [smul_eq_mul] at hlt ⊢
    nlinarith
  have hreg_sc : StrictConvexOn ℝ V₀ (regularizedVariationalFunctional J γ) := by
    refine ⟨convex_homogeneousConstraintSet φb, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have h1 := hJ_conv.2 hx hy ha.le hb.le hab
    have h2 := hnorm_sc.2 hx hy hxy ha hb hab
    simp only [regularizedVariationalFunctional_apply, smul_eq_mul] at h1 h2 ⊢
    linarith
  have hnorm_lsc : LowerSemicontinuousOn (fun u : H ↦ γ * ‖u‖ ^ 2) V₀ := by
    have hcont : Continuous (fun u : H ↦ γ * ‖u‖ ^ 2) := by fun_prop
    exact hcont.lowerSemicontinuous.lowerSemicontinuousOn V₀
  have hreg_lsc : LowerSemicontinuousOn (regularizedVariationalFunctional J γ) V₀ :=
    hJ_lsc.add hnorm_lsc
  have hreg_coerc := isNormCoerciveOn_regularizedVariationalFunctional φb hγ hbdd
  exact TauCeti.existsUnique_isMinOn_of_strictConvexOn
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    hV₀_ne hV₀_closed hreg_sc hreg_lsc (Or.inr hreg_coerc)

end RegularizedVariational

end

end Papers.arxiv_2609_30049
