module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, "When Self-Protection
   Backfires: Adaptive Contact Behavior Expands the Endemic Basin in an Addiction Model with
   Nonlinear Relapse", arXiv:2607.00421v1, https://arxiv.org/abs/2607.00421v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00421.LocalFlowInvariance
public import TauCeti.Dynamics.Flow.Stable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Invariance of $\mathcal{R}_0$ and Nonlinear Local Stability of the Addiction-Free Equilibrium

This module formalizes Section 4.1 (`\label{sec:analysis}`, Theorem `\label{thm:R0}`) of Fabio
Sanchez, *"When Self-Protection Backfires: Adaptive Contact Behavior Expands the Endemic Basin in an
Addiction Model with Nonlinear Relapse"* (`arXiv:2607.00421v1`):

1. **Jacobian invariance at the addiction-free equilibrium**: explicit Jacobian matrix
   `afeJacobianMatrix`, characteristic polynomial `charpoly_afeJacobianMatrix`, eigenvalue
   classification `isRoot_charpoly_afeJacobianMatrix_iff` with eigenvalues `-\mu` (multiplicity two)
   and `(\mu + \gamma)(\mathcal{R}_0 - 1)` independent of all behavioral parameters
   `(\tau, \delta, b^s, b^a, \gamma_u)`, and full Fréchet differentiability
   `hasFDerivAt_adaptiveVectorField_afe` of `adaptiveVectorField` at `afeState = (1, 0, 0)`.
2. **Nonlinear threshold stability and instability**: for any admissible parameters with
   `\mathcal{R}_0 < 1`, `afeState_asymptoticallyStable_of_R0_lt_one` proves Lyapunov stability,
   forward positive invariance of `simplex3`, and explicit exponential convergence to `afeState`
   for the adaptive SAR ODE flow; for `\mathcal{R}_0 > 1`, `afeState_unstable_of_R0_gt_one`
   constructs trajectories starting arbitrarily close to `afeState` in `simplex3` that escape
   a fixed neighborhood in finite time while remaining in `simplex3`.

## Main declarations

- `Papers.arxiv_2607_00421.afeJacobianMatrix`
- `Papers.arxiv_2607_00421.charpoly_afeJacobianMatrix`
- `Papers.arxiv_2607_00421.isRoot_charpoly_afeJacobianMatrix_iff`
- `Papers.arxiv_2607_00421.afeJacobianCLM`
- `Papers.arxiv_2607_00421.hasFDerivAt_adaptiveVectorField_afe`
- `Papers.arxiv_2607_00421.afeState_asymptoticallyStable_of_R0_lt_one`
- `Papers.arxiv_2607_00421.afeState_unstable_of_R0_gt_one`

## Source correspondence

- `adaptive_sar_model.tex`:
  - Section `\label{sec:analysis}`, the Jacobian at the addiction-free equilibrium in Theorem
    `\label{thm:R0}`:
    `afeJacobianMatrix`, `charpoly_afeJacobianMatrix`, `isRoot_charpoly_afeJacobianMatrix_iff`,
    `afeJacobianCLM`, `hasFDerivAt_adaptiveVectorField_afe`,
    `afeState_asymptoticallyStable_of_R0_lt_one`, `afeState_unstable_of_R0_gt_one`.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal

noncomputable section

namespace Papers.arxiv_2607_00421

/-! ### Jacobian at the addiction-free equilibrium and Fréchet differentiability -/

/-- Jacobian matrix `J(1, 0, 0)` of the adaptive SAR ODE system at `afeState = (1, 0, 0)`:
`[[-μ, -β κ, 0], [0, β κ - (μ + γ), 0], [0, γ, -μ]]`, independent of behavioral parameters. -/
def afeJacobianMatrix (p : EpidemiologicalParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -p.μ
    | 0, 1 => -p.β * p.κ
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => p.β * p.κ - (p.μ + p.γ)
    | 1, 2 => 0
    | 2, 0 => 0
    | 2, 1 => p.γ
    | 2, 2 => -p.μ

/-- Definitional expansion of `afeJacobianMatrix`. -/
lemma afeJacobianMatrix_def (p : EpidemiologicalParams) :
    afeJacobianMatrix p =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -p.μ
        | 0, 1 => -p.β * p.κ
        | 0, 2 => 0
        | 1, 0 => 0
        | 1, 1 => p.β * p.κ - (p.μ + p.γ)
        | 1, 2 => 0
        | 2, 0 => 0
        | 2, 1 => p.γ
        | 2, 2 => -p.μ :=
  rfl

@[simp, grind =]
lemma afeJacobianMatrix_zero_zero (p : EpidemiologicalParams) :
    afeJacobianMatrix p 0 0 = -p.μ := rfl

@[simp, grind =]
lemma afeJacobianMatrix_zero_one (p : EpidemiologicalParams) :
    afeJacobianMatrix p 0 1 = -p.β * p.κ := rfl

@[simp, grind =]
lemma afeJacobianMatrix_zero_two (p : EpidemiologicalParams) :
    afeJacobianMatrix p 0 2 = 0 := rfl

@[simp, grind =]
lemma afeJacobianMatrix_one_zero (p : EpidemiologicalParams) :
    afeJacobianMatrix p 1 0 = 0 := rfl

@[simp, grind =]
lemma afeJacobianMatrix_one_one (p : EpidemiologicalParams) :
    afeJacobianMatrix p 1 1 = p.β * p.κ - (p.μ + p.γ) := rfl

@[simp, grind =]
lemma afeJacobianMatrix_one_two (p : EpidemiologicalParams) :
    afeJacobianMatrix p 1 2 = 0 := rfl

@[simp, grind =]
lemma afeJacobianMatrix_two_zero (p : EpidemiologicalParams) :
    afeJacobianMatrix p 2 0 = 0 := rfl

@[simp, grind =]
lemma afeJacobianMatrix_two_one (p : EpidemiologicalParams) :
    afeJacobianMatrix p 2 1 = p.γ := rfl

@[simp, grind =]
lemma afeJacobianMatrix_two_two (p : EpidemiologicalParams) :
    afeJacobianMatrix p 2 2 = -p.μ := rfl

/-- Exact factorization of the characteristic polynomial of `afeJacobianMatrix p`:
`\det(X I - J(1, 0, 0)) = (X + \mu)^2 (X - (\beta \kappa - (\mu + \gamma)))`. -/
theorem charpoly_afeJacobianMatrix (p : EpidemiologicalParams) :
    (afeJacobianMatrix p).charpoly =
      (Polynomial.X + Polynomial.C p.μ) ^ 2 *
        (Polynomial.X - Polynomial.C (p.β * p.κ - (p.μ + p.γ))) := by
  dsimp only [Matrix.charpoly, Matrix.charmatrix]
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, afeJacobianMatrix_zero_zero,
    afeJacobianMatrix_zero_one, afeJacobianMatrix_zero_two, afeJacobianMatrix_one_zero,
    afeJacobianMatrix_one_one, afeJacobianMatrix_one_two, afeJacobianMatrix_two_zero,
    afeJacobianMatrix_two_one, afeJacobianMatrix_two_two, Fin.reduceEq, ite_true, ite_false,
    Polynomial.C_0, Polynomial.C_neg, Polynomial.C_sub, Polynomial.C_add, Polynomial.C_mul]
  ring

/-- Characteristic polynomial of `afeJacobianMatrix p` expressed in terms of `basicReprodNum p`:
`\det(X I - J(1, 0, 0)) = (X + \mu)^2 (X - (\mu + \gamma)(\mathcal{R}_0 - 1))`. -/
theorem charpoly_afeJacobianMatrix_eq_R0 {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    (afeJacobianMatrix p).charpoly =
      (Polynomial.X + Polynomial.C p.μ) ^ 2 *
        (Polynomial.X - Polynomial.C ((p.μ + p.γ) * (basicReprodNum p - 1))) := by
  have hmg : p.μ + p.γ ≠ 0 := (add_pos hp.mu_pos hp.gamma_pos).ne'
  have hR0 : p.β * p.κ - (p.μ + p.γ) = (p.μ + p.γ) * (basicReprodNum p - 1) := by
    rw [basicReprodNum_def]
    field_simp [hmg]
  rw [charpoly_afeJacobianMatrix, hR0]

/-- Eigenvalues of `afeJacobianMatrix p` are `-p.μ` and `(p.μ + p.γ) * (basicReprodNum p - 1)`. -/
theorem isRoot_charpoly_afeJacobianMatrix_iff {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) (lam : ℝ) :
    Polynomial.IsRoot (afeJacobianMatrix p).charpoly lam ↔
      lam = -p.μ ∨ lam = (p.μ + p.γ) * (basicReprodNum p - 1) := by
  rw [Polynomial.IsRoot, charpoly_afeJacobianMatrix_eq_R0 hp]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sq_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (sub_eq_zero.mp h)
  · rintro (rfl | rfl)
    · exact Or.inl (by ring)
    · exact Or.inr (by ring)

/-- Continuous linear operator on `EuclideanSpace ℝ (Fin 3)` representing the linearization
`afeJacobianMatrix p` at `afeState`. -/
def afeJacobianCLM (p : EpidemiologicalParams) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ !₂[
        -p.μ * h 0 - p.β * p.κ * h 1,
        (p.β * p.κ - (p.μ + p.γ)) * h 1,
        p.γ * h 1 - p.μ * h 2
      ]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp <;> ring }
    (|p.μ| + |p.β * p.κ| + |p.β * p.κ - (p.μ + p.γ)| + |p.γ| + |p.μ| + 1)
    (fun h ↦ by
      set B0 := |p.μ| + |p.β * p.κ|
      set B1 := |p.β * p.κ - (p.μ + p.γ)|
      set B2 := |p.γ| + |p.μ|
      have hh0 : |h 0| ≤ ‖h‖ := by simpa using coord_sub_abs_le h 0 0
      have hh1 : |h 1| ≤ ‖h‖ := by simpa using coord_sub_abs_le h 0 1
      have hh2 : |h 2| ≤ ‖h‖ := by simpa using coord_sub_abs_le h 0 2
      have h0 : |-p.μ * h 0 - p.β * p.κ * h 1| ≤ B0 * ‖h‖ := by
        calc
          |-p.μ * h 0 - p.β * p.κ * h 1|
              ≤ |-p.μ * h 0| + |p.β * p.κ * h 1| := abs_sub _ _
          _ = |p.μ| * |h 0| + |p.β * p.κ| * |h 1| := by rw [abs_mul, abs_mul, abs_neg]
          _ ≤ |p.μ| * ‖h‖ + |p.β * p.κ| * ‖h‖ :=
              add_le_add (mul_le_mul_of_nonneg_left hh0 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hh1 (abs_nonneg _))
          _ = B0 * ‖h‖ := by dsimp [B0]; ring
      have h1 : |(p.β * p.κ - (p.μ + p.γ)) * h 1| ≤ B1 * ‖h‖ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hh1 (abs_nonneg _)
      have h2 : |p.γ * h 1 - p.μ * h 2| ≤ B2 * ‖h‖ := by
        calc
          |p.γ * h 1 - p.μ * h 2|
              ≤ |p.γ * h 1| + |p.μ * h 2| := abs_sub _ _
          _ = |p.γ| * |h 1| + |p.μ| * |h 2| := by rw [abs_mul, abs_mul]
          _ ≤ |p.γ| * ‖h‖ + |p.μ| * ‖h‖ :=
              add_le_add (mul_le_mul_of_nonneg_left hh1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hh2 (abs_nonneg _))
          _ = B2 * ‖h‖ := by dsimp [B2]; ring
      have hB_eq : |p.μ| + |p.β * p.κ| + |p.β * p.κ - (p.μ + p.γ)| + |p.γ| + |p.μ| + 1 =
          B0 + B1 + B2 + 1 := by dsimp [B0, B1, B2]; ring
      rw [hB_eq]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have ha0 : 0 ≤ |-p.μ * h 0 - p.β * p.κ * h 1| := abs_nonneg _
      have ha1 : 0 ≤ |(p.β * p.κ - (p.μ + p.γ)) * h 1| := abs_nonneg _
      have ha2 : 0 ≤ |p.γ * h 1 - p.μ * h 2| := abs_nonneg _
      have hs0 := sq_le_sq' (by linarith) h0
      have hs1 := sq_le_sq' (by linarith) h1
      have hs2 := sq_le_sq' (by linarith) h2
      rw [sq_abs] at hs0 hs1 hs2
      have hB0 : 0 ≤ B0 := by positivity
      have hB1 : 0 ≤ B1 := by positivity
      have hB2 : 0 ≤ B2 := by positivity
      have hsum_sq : (B0 * ‖h‖) ^ 2 + (B1 * ‖h‖) ^ 2 + (B2 * ‖h‖) ^ 2 ≤
          ((B0 + B1 + B2 + 1) * ‖h‖) ^ 2 := by
        have hsq : B0 ^ 2 + B1 ^ 2 + B2 ^ 2 ≤ (B0 + B1 + B2 + 1) ^ 2 := by nlinarith
        nlinarith [sq_nonneg ‖h‖]
      calc
        Real.sqrt ((-p.μ * h 0 - p.β * p.κ * h 1) ^ 2 +
            ((p.β * p.κ - (p.μ + p.γ)) * h 1) ^ 2 + (p.γ * h 1 - p.μ * h 2) ^ 2)
            ≤ Real.sqrt (((B0 + B1 + B2 + 1) * ‖h‖) ^ 2) :=
              Real.sqrt_le_sqrt (by linarith)
        _ = (B0 + B1 + B2 + 1) * ‖h‖ :=
            Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg _)))

@[simp, grind =]
lemma afeJacobianCLM_zero (p : EpidemiologicalParams) (h : EuclideanSpace ℝ (Fin 3)) :
    afeJacobianCLM p h 0 = -p.μ * h 0 - p.β * p.κ * h 1 :=
  rfl

@[simp, grind =]
lemma afeJacobianCLM_one (p : EpidemiologicalParams) (h : EuclideanSpace ℝ (Fin 3)) :
    afeJacobianCLM p h 1 = (p.β * p.κ - (p.μ + p.γ)) * h 1 :=
  rfl

@[simp, grind =]
lemma afeJacobianCLM_two (p : EpidemiologicalParams) (h : EuclideanSpace ℝ (Fin 3)) :
    afeJacobianCLM p h 2 = p.γ * h 1 - p.μ * h 2 :=
  rfl

/-- **Linearization invariance at the addiction-free equilibrium**: for any admissible parameters,
`adaptiveVectorField p q` is Fréchet differentiable at `afeState = (1, 0, 0)` with derivative
`afeJacobianCLM p`, which is independent of `q`. -/
theorem hasFDerivAt_adaptiveVectorField_afe {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible) :
    HasFDerivAt (adaptiveVectorField p q) (afeJacobianCLM p) afeState := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r0, hr0_pos, _, _, L_rate, _, hL_rate_nn, _, hrate_lip⟩ :=
    exists_lipschitzOnWith_adaptiveEffectiveRate hp hq
  set B_rate : ℝ := L_rate * (1 + r0) + p.β * p.κ
  set C_half : ℝ := B_rate + p.φ
  set C_rem : ℝ := 2 * C_half
  have hB_nn : 0 ≤ B_rate := by
    dsimp [B_rate]; have := hp.beta_pos; have := hp.kappa_pos; positivity
  have hChalf_pos : 0 < C_half := by dsimp [C_half]; linarith [hp.phi_pos]
  have hCrem_pos : 0 < C_rem := by dsimp [C_rem]; linarith
  set δ : ℝ := min r0 (c / C_rem)
  have hδ_pos : 0 < δ := lt_min hr0_pos (div_pos hc hCrem_pos)
  rw [Metric.eventually_nhds_iff_ball]
  refine ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
  have hh_lt : ‖h‖ < δ := by simpa [dist_zero_right] using hh
  have hh_r0 : ‖h‖ ≤ r0 := hh_lt.le.trans (min_le_left _ _)
  have hh_c : ‖h‖ ≤ c / C_rem := hh_lt.le.trans (min_le_right _ _)
  have hx_mem : afeState + h ∈ Metric.closedBall afeState r0 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hh_r0
  have hafe_mem : afeState ∈ Metric.closedBall afeState r0 := Metric.mem_closedBall_self hr0_pos.le
  have hr_diff : |adaptiveEffectiveRate p q (afeState + h) - p.β * p.κ| ≤ L_rate * ‖h‖ := by
    have hlip := hrate_lip (afeState + h) hx_mem afeState hafe_mem
    rw [adaptiveEffectiveRate_afe p hq, add_sub_cancel_left] at hlip
    exact hlip
  have hh0 : |h 0| ≤ ‖h‖ := by simpa using coord_sub_abs_le h 0 0
  have hh1 : |h 1| ≤ ‖h‖ := by simpa using coord_sub_abs_le h 0 1
  have hh2 : |h 2| ≤ ‖h‖ := by simpa using coord_sub_abs_le h 0 2
  have h1h0 : |1 + h 0| ≤ 1 + r0 := by
    calc
      |1 + h 0| ≤ |1| + |h 0| := abs_add_le 1 (h 0)
      _ = 1 + |h 0| := by rw [abs_one]
      _ ≤ 1 + ‖h‖ := add_le_add le_rfl hh0
      _ ≤ 1 + r0 := add_le_add le_rfl hh_r0
  have hprod_diff : |adaptiveEffectiveRate p q (afeState + h) * (1 + h 0) - p.β * p.κ| ≤
      B_rate * ‖h‖ := by
    have heq : adaptiveEffectiveRate p q (afeState + h) * (1 + h 0) - p.β * p.κ =
        (adaptiveEffectiveRate p q (afeState + h) - p.β * p.κ) * (1 + h 0) +
        p.β * p.κ * h 0 := by ring
    rw [heq]
    have habs : |(adaptiveEffectiveRate p q (afeState + h) - p.β * p.κ) * (1 + h 0) +
        p.β * p.κ * h 0| ≤
        |adaptiveEffectiveRate p q (afeState + h) - p.β * p.κ| * |1 + h 0| +
          |p.β * p.κ * h 0| := by
      simpa only [abs_mul] using abs_add_le
        ((adaptiveEffectiveRate p q (afeState + h) - p.β * p.κ) * (1 + h 0)) (p.β * p.κ * h 0)
    have h1 : |adaptiveEffectiveRate p q (afeState + h) - p.β * p.κ| * |1 + h 0| ≤
        (L_rate * ‖h‖) * (1 + r0) :=
      mul_le_mul hr_diff h1h0 (abs_nonneg _) (mul_nonneg hL_rate_nn (norm_nonneg _))
    have h2 : |p.β * p.κ * h 0| ≤ p.β * p.κ * ‖h‖ := by
      rw [abs_mul, abs_of_pos (mul_pos hp.beta_pos hp.kappa_pos)]
      exact mul_le_mul_of_nonneg_left hh0 (mul_pos hp.beta_pos hp.kappa_pos).le
    calc
      |(adaptiveEffectiveRate p q (afeState + h) - p.β * p.κ) * (1 + h 0) + p.β * p.κ * h 0|
          ≤ |adaptiveEffectiveRate p q (afeState + h) - p.β * p.κ| * |1 + h 0| +
              |p.β * p.κ * h 0| := habs
      _ ≤ (L_rate * ‖h‖) * (1 + r0) + p.β * p.κ * ‖h‖ := add_le_add h1 h2
      _ = B_rate * ‖h‖ := by dsimp [B_rate]; ring
  set rem := adaptiveVectorField p q (afeState + h) - adaptiveVectorField p q afeState -
    afeJacobianCLM p h
  have hrem0 : |rem 0| ≤ C_half * ‖h‖ ^ 2 := by
    have heq : rem 0 =
        -(adaptiveEffectiveRate p q (afeState + h) * (1 + h 0) - p.β * p.κ) * h 1 := by
      simp only [rem, PiLp.sub_apply, adaptiveVectorField_zero, PiLp.add_apply, afeState_zero,
        afeState_one, zero_add, afeJacobianCLM_zero]
      ring
    rw [heq, abs_mul, abs_neg]
    calc
      |adaptiveEffectiveRate p q (afeState + h) * (1 + h 0) - p.β * p.κ| * |h 1|
          ≤ (B_rate * ‖h‖) * ‖h‖ :=
            mul_le_mul hprod_diff hh1 (abs_nonneg _) (mul_nonneg hB_nn (norm_nonneg _))
      _ ≤ C_half * ‖h‖ ^ 2 := by nlinarith [hp.phi_pos, sq_nonneg ‖h‖]
  have hrem1 : |rem 1| ≤ C_half * ‖h‖ ^ 2 := by
    have heq : rem 1 =
        (adaptiveEffectiveRate p q (afeState + h) * (1 + h 0) - p.β * p.κ) * h 1 +
        p.φ * h 2 * h 1 := by
      simp only [rem, PiLp.sub_apply, adaptiveVectorField_one, PiLp.add_apply, afeState_zero,
        afeState_one, afeState_two, zero_add, afeJacobianCLM_one]
      ring
    rw [heq]
    have habs : |(adaptiveEffectiveRate p q (afeState + h) * (1 + h 0) - p.β * p.κ) * h 1 +
        p.φ * h 2 * h 1| ≤
        |adaptiveEffectiveRate p q (afeState + h) * (1 + h 0) - p.β * p.κ| * |h 1| +
          p.φ * |h 2| * |h 1| := by
      simpa only [abs_mul, abs_of_pos hp.phi_pos] using abs_add_le
        ((adaptiveEffectiveRate p q (afeState + h) * (1 + h 0) - p.β * p.κ) * h 1)
        (p.φ * h 2 * h 1)
    have h1 : |adaptiveEffectiveRate p q (afeState + h) * (1 + h 0) - p.β * p.κ| * |h 1| ≤
        B_rate * ‖h‖ ^ 2 := by
      calc
        |adaptiveEffectiveRate p q (afeState + h) * (1 + h 0) - p.β * p.κ| * |h 1|
            ≤ (B_rate * ‖h‖) * ‖h‖ :=
              mul_le_mul hprod_diff hh1 (abs_nonneg _) (mul_nonneg hB_nn (norm_nonneg _))
        _ = B_rate * ‖h‖ ^ 2 := by ring
    have h2 : p.φ * |h 2| * |h 1| ≤ p.φ * ‖h‖ ^ 2 := by
      calc
        p.φ * |h 2| * |h 1| ≤ p.φ * ‖h‖ * ‖h‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hh2 hp.phi_pos.le) hh1 (abs_nonneg _)
            (mul_nonneg hp.phi_pos.le (norm_nonneg _))
        _ = p.φ * ‖h‖ ^ 2 := by ring
    calc
      |(adaptiveEffectiveRate p q (afeState + h) * (1 + h 0) - p.β * p.κ) * h 1 +
          p.φ * h 2 * h 1|
          ≤ |adaptiveEffectiveRate p q (afeState + h) * (1 + h 0) - p.β * p.κ| * |h 1| +
              p.φ * |h 2| * |h 1| := habs
      _ ≤ B_rate * ‖h‖ ^ 2 + p.φ * ‖h‖ ^ 2 := add_le_add h1 h2
      _ = C_half * ‖h‖ ^ 2 := by dsimp [C_half]; ring
  have hrem2 : |rem 2| ≤ C_half * ‖h‖ ^ 2 := by
    have heq : rem 2 = -p.φ * h 2 * h 1 := by
      simp only [rem, PiLp.sub_apply, adaptiveVectorField_two, PiLp.add_apply, afeState_one,
        afeState_two, zero_add, afeJacobianCLM_two]
      ring
    rw [heq, abs_mul, abs_mul, abs_neg, abs_of_pos hp.phi_pos]
    calc
      p.φ * |h 2| * |h 1| ≤ p.φ * ‖h‖ * ‖h‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hh2 hp.phi_pos.le) hh1 (abs_nonneg _)
          (mul_nonneg hp.phi_pos.le (norm_nonneg _))
      _ ≤ C_half * ‖h‖ ^ 2 := by nlinarith [sq_nonneg ‖h‖]
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have ha0 : 0 ≤ |rem 0| := abs_nonneg _
  have ha1 : 0 ≤ |rem 1| := abs_nonneg _
  have ha2 : 0 ≤ |rem 2| := abs_nonneg _
  have hs0 := sq_le_sq' (by linarith) hrem0
  have hs1 := sq_le_sq' (by linarith) hrem1
  have hs2 := sq_le_sq' (by linarith) hrem2
  rw [sq_abs] at hs0 hs1 hs2
  have hsq_le : (rem 0) ^ 2 + (rem 1) ^ 2 + (rem 2) ^ 2 ≤ (C_rem * ‖h‖ ^ 2) ^ 2 := by
    have h4 : 3 * (C_half * ‖h‖ ^ 2) ^ 2 ≤ (2 * C_half * ‖h‖ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (C_half * ‖h‖ ^ 2)]
    have h4' : 3 * (C_half * ‖h‖ ^ 2) ^ 2 ≤ (C_rem * ‖h‖ ^ 2) ^ 2 := by
      simpa [C_rem] using h4
    linarith
  have hnorm_le : Real.sqrt ((rem 0) ^ 2 + (rem 1) ^ 2 + (rem 2) ^ 2) ≤ C_rem * ‖h‖ ^ 2 :=
    (Real.sqrt_le_sqrt hsq_le).trans_eq
      (Real.sqrt_sq (mul_nonneg hCrem_pos.le (sq_nonneg ‖h‖)))
  have hCh_le : C_rem * ‖h‖ ≤ c := (le_div_iff₀' hCrem_pos).mp hh_c
  calc
    Real.sqrt ((rem 0) ^ 2 + (rem 1) ^ 2 + (rem 2) ^ 2)
        ≤ C_rem * ‖h‖ ^ 2 := hnorm_le
    _ = (C_rem * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hCh_le (norm_nonneg h)

/-! ### Nonlinear threshold stability and instability of `afeState` -/

private lemma exists_ball_rate_sub_abs_le {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {η : ℝ} (hη : 0 < η) :
    ∃ r₁ > 0, r₁ ≤ 1 / 4 ∧ ∀ y ∈ Metric.closedBall afeState r₁,
      |adaptiveEffectiveRate p q y * y 0 + p.φ * y 2 - p.β * p.κ| ≤ η := by
  obtain ⟨r0, hr0_pos, hr0_14, _, L_rate, _, hL_rate_nn, _, hrate_lip⟩ :=
    exists_lipschitzOnWith_adaptiveEffectiveRate hp hq
  set M : ℝ := L_rate * (1 + r0) + p.β * p.κ + p.φ
  have hM_pos : 0 < M := by
    dsimp [M]; have := hp.beta_pos; have := hp.kappa_pos; have := hp.phi_pos; positivity
  set r₁ : ℝ := min r0 (η / M)
  have hr1_pos : 0 < r₁ := lt_min hr0_pos (div_pos hη hM_pos)
  refine ⟨r₁, hr1_pos, (min_le_left _ _).trans hr0_14, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have hy_r0 : y ∈ Metric.closedBall afeState r0 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hy.trans (min_le_left _ _)
  have hy_eta : ‖y - afeState‖ ≤ η / M := hy.trans (min_le_right _ _)
  have hy0_sub : |y 0 - 1| ≤ ‖y - afeState‖ := by
    simpa [afeState_zero] using coord_sub_abs_le y afeState 0
  have hy2_sub : |y 2| ≤ ‖y - afeState‖ := by
    simpa [afeState_two] using coord_sub_abs_le y afeState 2
  have hy0_abs : |y 0| ≤ 1 + r0 := by
    have heq : y 0 = (y 0 - 1) + 1 := by ring
    rw [heq]
    calc
      |(y 0 - 1) + 1| ≤ |y 0 - 1| + |1| := abs_add_le (y 0 - 1) 1
      _ = |y 0 - 1| + 1 := by rw [abs_one]
      _ ≤ ‖y - afeState‖ + 1 := add_le_add hy0_sub le_rfl
      _ ≤ r0 + 1 := add_le_add (hy.trans (min_le_left _ _)) le_rfl
      _ = 1 + r0 := by ring
  have hr_diff : |adaptiveEffectiveRate p q y - p.β * p.κ| ≤ L_rate * ‖y - afeState‖ := by
    have hlip := hrate_lip y hy_r0 afeState (Metric.mem_closedBall_self hr0_pos.le)
    rwa [adaptiveEffectiveRate_afe p hq] at hlip
  have heq : adaptiveEffectiveRate p q y * y 0 + p.φ * y 2 - p.β * p.κ =
      (adaptiveEffectiveRate p q y - p.β * p.κ) * y 0 +
      p.β * p.κ * (y 0 - 1) + p.φ * y 2 := by ring
  rw [heq]
  have habs1 : |(adaptiveEffectiveRate p q y - p.β * p.κ) * y 0 + p.β * p.κ * (y 0 - 1)| ≤
      |adaptiveEffectiveRate p q y - p.β * p.κ| * |y 0| + p.β * p.κ * |y 0 - 1| := by
    simpa only [abs_mul, abs_of_pos (mul_pos hp.beta_pos hp.kappa_pos)] using abs_add_le
      ((adaptiveEffectiveRate p q y - p.β * p.κ) * y 0) (p.β * p.κ * (y 0 - 1))
  have habs2 : |(adaptiveEffectiveRate p q y - p.β * p.κ) * y 0 +
      p.β * p.κ * (y 0 - 1) + p.φ * y 2| ≤
      |adaptiveEffectiveRate p q y - p.β * p.κ| * |y 0| +
        p.β * p.κ * |y 0 - 1| + p.φ * |y 2| := by
    calc
      |(adaptiveEffectiveRate p q y - p.β * p.κ) * y 0 +
          p.β * p.κ * (y 0 - 1) + p.φ * y 2|
          ≤ |(adaptiveEffectiveRate p q y - p.β * p.κ) * y 0 +
              p.β * p.κ * (y 0 - 1)| + |p.φ * y 2| := abs_add_le _ _
      _ = |(adaptiveEffectiveRate p q y - p.β * p.κ) * y 0 +
            p.β * p.κ * (y 0 - 1)| + p.φ * |y 2| := by rw [abs_mul, abs_of_pos hp.phi_pos]
      _ ≤ |adaptiveEffectiveRate p q y - p.β * p.κ| * |y 0| +
            p.β * p.κ * |y 0 - 1| + p.φ * |y 2| := add_le_add habs1 le_rfl
  have h1 : |adaptiveEffectiveRate p q y - p.β * p.κ| * |y 0| ≤
      (L_rate * ‖y - afeState‖) * (1 + r0) :=
    mul_le_mul hr_diff hy0_abs (abs_nonneg _) (mul_nonneg hL_rate_nn (norm_nonneg _))
  have h2 : p.β * p.κ * |y 0 - 1| ≤ p.β * p.κ * ‖y - afeState‖ :=
    mul_le_mul_of_nonneg_left hy0_sub (mul_pos hp.beta_pos hp.kappa_pos).le
  have h3 : p.φ * |y 2| ≤ p.φ * ‖y - afeState‖ :=
    mul_le_mul_of_nonneg_left hy2_sub hp.phi_pos.le
  calc
    |(adaptiveEffectiveRate p q y - p.β * p.κ) * y 0 +
        p.β * p.κ * (y 0 - 1) + p.φ * y 2|
        ≤ |adaptiveEffectiveRate p q y - p.β * p.κ| * |y 0| +
            p.β * p.κ * |y 0 - 1| + p.φ * |y 2| := habs2
    _ ≤ (L_rate * ‖y - afeState‖) * (1 + r0) + p.β * p.κ * ‖y - afeState‖ +
          p.φ * ‖y - afeState‖ := add_le_add (add_le_add h1 h2) h3
    _ = M * ‖y - afeState‖ := by dsimp [M]; ring
    _ ≤ M * (η / M) := mul_le_mul_of_nonneg_left hy_eta hM_pos.le
    _ = η := mul_div_cancel₀ η hM_pos.ne'

private lemma adaptiveLocalFlow_mem_simplex3_of_subset_ball
    {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible)
    {r : ℝ} (hr : 0 < r) {K : ℝ≥0}
    (hLip : LipschitzOnWith K (adaptiveVectorField p q) (Metric.closedBall afeState r))
    {r' : ℝ} (hr'_pos : 0 < r') (hr'_le : r' ≤ min r (1 / 4))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ simplex3) {t : ℝ} (ht : 0 ≤ t)
    (hball : ∀ τ ∈ Set.Icc 0 t,
      adaptiveLocalFlow p q hr.le hLip τ x ∈ Metric.ball afeState r') :
    adaptiveLocalFlow p q hr.le hLip t x ∈ simplex3 ∧
      (0 < x 1 → 0 < (adaptiveLocalFlow p q hr.le hLip t x) 1) := by
  set φ := adaptiveLocalFlow p q hr.le hLip
  have hsub_closed : Metric.closedBall afeState r' ⊆ Metric.closedBall afeState r :=
    Metric.closedBall_subset_closedBall (hr'_le.trans (min_le_left _ _))
  have hLip' : LipschitzOnWith K (adaptiveVectorField p q) (Metric.closedBall afeState r') :=
    hLip.mono hsub_closed
  set φ' := adaptiveLocalFlow p q hr'_pos.le hLip'
  have hderiv : ∀ τ ∈ Set.Icc 0 t,
      HasDerivWithinAt (fun s ↦ φ s x) (adaptiveRetractedVectorField p q r' (φ τ x))
        (Set.Icc 0 t) τ := by
    intro τ hτ
    have hτ_ball' : φ τ x ∈ Metric.ball afeState r' := hball τ hτ
    have hτ_ball : φ τ x ∈ Metric.ball afeState r :=
      Metric.ball_subset_ball (hr'_le.trans (min_le_left _ _)) hτ_ball'
    have hd := hasDerivAt_adaptiveLocalFlow p q hr.le hLip x hτ_ball
    rw [adaptiveRetractedVectorField_eq_of_mem_closedBall p q
      (Metric.ball_subset_closedBall hτ_ball')]
    exact hd.hasDerivWithinAt
  have hderiv' : ∀ τ ∈ Set.uIcc 0 t,
      HasDerivWithinAt (fun s ↦ φ s x) (adaptiveRetractedVectorField p q r' (φ τ x))
        (Set.uIcc 0 t) τ := by
    rw [Set.uIcc_of_le ht]
    exact hderiv
  have heq : ∀ τ ∈ Set.Icc 0 t, φ τ x = φ' τ x := fun τ hτ ↦ by
    have hsub : Set.uIcc 0 τ ⊆ Set.uIcc 0 t := by
      rw [Set.uIcc_of_le hτ.1, Set.uIcc_of_le ht]
      exact Set.Icc_subset_Icc_right hτ.2
    have huniq := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn
      (hLip'.comp_centeredRadialRetraction hr'_pos.le) hderiv' hsub
    have h0_eq : φ 0 x = φ' 0 x := by simp only [φ, φ', Flow.map_zero']
    rw [h0_eq, φ'.map_zero'] at huniq
    exact huniq
  have hball' : ∀ τ ∈ Set.Icc 0 t, φ' τ x ∈ Metric.ball afeState r' := by
    intro τ hτ
    rw [← heq τ hτ]
    exact hball τ hτ
  have hmem' := adaptiveLocalFlow_mem_simplex3 hp hq hr'_pos (hr'_le.trans (min_le_right _ _))
    hLip' hx ht hball'
  rwa [← heq t ⟨ht, le_rfl⟩] at hmem'

/-- **Threshold stability of the addiction-free equilibrium (`\mathcal{R}_0 < 1`)**: for any
admissible parameters satisfying `basicReprodNum p < 1` and any local Lipschitz ball around
`afeState = (1, 0, 0)`, the adaptive SAR ODE flow `adaptiveLocalFlow` leaves `simplex3` positively
invariant, is Lyapunov stable at `afeState`, and converges exponentially to `afeState`. -/
theorem afeState_asymptoticallyStable_of_R0_lt_one {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible)
    (hR0 : basicReprodNum p < 1) {r : ℝ} (hr : 0 < r) {K : ℝ≥0}
    (hLip : LipschitzOnWith K (adaptiveVectorField p q) (Metric.closedBall afeState r)) :
    let φ := adaptiveLocalFlow p q hr.le hLip
    (∀ ε > 0, ∃ δ > 0, ∀ x ∈ simplex3, dist x afeState < δ →
      ∀ t ≥ 0, φ t x ∈ simplex3 ∧ dist (φ t x) afeState < ε) ∧
    (∃ δ₀ > 0, ∃ c > 0, ∃ C ≥ 1, ∀ x ∈ simplex3, dist x afeState < δ₀ →
      ∀ t ≥ 0, dist (φ t x) afeState ≤ C * dist x afeState * Real.exp (-c * t)) ∧
    (∃ δ₀ > 0, ∀ x ∈ simplex3, dist x afeState < δ₀ →
      Tendsto (fun t ↦ φ t x) atTop (𝓝 afeState)) := by
  intro φ
  have hmg_pos : 0 < p.μ + p.γ := add_pos hp.mu_pos hp.gamma_pos
  have hbk_lt : p.β * p.κ < p.μ + p.γ := by
    have := (div_lt_one hmg_pos).mp (by rw [basicReprodNum_def] at hR0; exact hR0)
    linarith
  set σ : ℝ := (p.μ + p.γ) - p.β * p.κ
  have hσ_pos : 0 < σ := sub_pos.mpr hbk_lt
  obtain ⟨r₁, hr1_pos, _, hr1_bound⟩ := exists_ball_rate_sub_abs_le hp hq (half_pos hσ_pos)
  set r_in : ℝ := min r₁ (min r (1 / 4))
  set r_out : ℝ := min r (1 / 4)
  have hr_in_pos : 0 < r_in := lt_min hr1_pos (lt_min hr (by norm_num))
  have hr_out_pos : 0 < r_out := lt_min hr (by norm_num)
  have hr_in_le_out : r_in ≤ r_out := min_le_right _ _
  have hr_in_lt_out : r_in / 2 < r_out := by linarith
  set r_ball : ℝ := r_in / 2
  have hr_ball_pos : 0 < r_ball := half_pos hr_in_pos
  have hr_ball_le_r1 : r_ball ≤ r₁ :=
    (half_le_self hr_in_pos.le).trans (min_le_left _ _)
  set α : ℝ := 4 * p.γ / σ
  have hα_pos : 0 < α := div_pos (mul_pos (by norm_num) hp.gamma_pos) hσ_pos
  set c_exp : ℝ := min (σ / 4) (p.μ / 2)
  have hc_exp_pos : 0 < c_exp := lt_min (by positivity) (half_pos hp.mu_pos)
  set C_dec : ℝ := Real.sqrt 2 * (1 + α) * (1 + 1 / α)
  have hC_dec_ge : 1 ≤ C_dec := by
    have hsq2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have h1a : 1 ≤ 1 + α := by linarith
    have h1b : 1 ≤ 1 + 1 / α := by linarith [one_div_pos.mpr hα_pos]
    have h1ab : 1 ≤ (1 + α) * (1 + 1 / α) := one_le_mul_of_one_le_of_one_le h1a h1b
    dsimp [C_dec]
    rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hsq2 h1ab
  have h_finite_est : ∀ {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ simplex3) {T : ℝ} (hT : 0 ≤ T),
      (∀ τ ∈ Set.Icc 0 T, φ τ x ∈ Metric.closedBall afeState r_ball) →
      φ T x ∈ simplex3 ∧
        dist (φ T x) afeState ≤ C_dec * dist x afeState * Real.exp (-c_exp * T) := by
    intro x hx T hT h_closed
    have h_ball_out : ∀ τ ∈ Set.Icc 0 T, φ τ x ∈ Metric.ball afeState r_out := by
      intro τ hτ
      have hle := Metric.mem_closedBall.mp (h_closed τ hτ)
      exact Metric.mem_ball.mpr (hle.trans_lt (by linarith))
    have h_simplex : ∀ τ ∈ Set.Icc 0 T, φ τ x ∈ simplex3 := fun τ hτ ↦
      (adaptiveLocalFlow_mem_simplex3_of_subset_ball hp hq hr hLip hr_out_pos le_rfl hx hτ.1
        (fun u hu ↦ h_ball_out u ⟨hu.1, hu.2.trans hτ.2⟩)).1
    refine ⟨h_simplex T ⟨hT, le_rfl⟩, ?_⟩
    set W : ℝ → ℝ := fun τ ↦ (φ τ x) 2 + α * (φ τ x) 1
    have hφ_cont : Continuous (fun τ ↦ φ τ x) := φ.continuous continuous_id continuous_const
    have hcoord_cont : ∀ i : Fin 3, Continuous (fun τ ↦ (φ τ x) i) := fun i ↦
      (coordCLM i).continuous.comp hφ_cont
    have hW_cont : ContinuousOn W (Set.Icc 0 T) :=
      ((hcoord_cont 2).add (continuous_const.mul (hcoord_cont 1))).continuousOn
    have hW_deriv : ∀ τ ∈ Set.Ioo 0 T, HasDerivAt W
        ((adaptiveVectorField p q (φ τ x)) 2 + α * (adaptiveVectorField p q (φ τ x)) 1) τ := by
      intro τ hτ
      have hτ_cc : τ ∈ Set.Icc 0 T := Ioo_subset_Icc_self hτ
      have hrout_r : r_out ≤ r := min_le_left r (1 / 4)
      have hτ_ball : φ τ x ∈ Metric.ball afeState r :=
        Metric.ball_subset_ball hrout_r (h_ball_out τ hτ_cc)
      have hd := hasDerivAt_adaptiveLocalFlow p q hr.le hLip x hτ_ball
      have hd1 := (coordCLM 1).hasFDerivAt.comp_hasDerivAt τ hd
      have hd2 := (coordCLM 2).hasFDerivAt.comp_hasDerivAt τ hd
      exact hd2.add (hd1.const_mul α)
    have hW_ineq : ∀ τ ∈ Set.Ioo 0 T,
        ((adaptiveVectorField p q (φ τ x)) 2 + α * (adaptiveVectorField p q (φ τ x)) 1) ≤
          (-c_exp) * W τ := by
      intro τ hτ
      have hτ_cc : τ ∈ Set.Icc 0 T := Ioo_subset_Icc_self hτ
      have h_mem_r1 : φ τ x ∈ Metric.closedBall afeState r₁ :=
        Metric.closedBall_subset_closedBall hr_ball_le_r1 (h_closed τ hτ_cc)
      have hrate_τ := hr1_bound (φ τ x) h_mem_r1
      have hrate_upper : adaptiveEffectiveRate p q (φ τ x) * (φ τ x) 0 + p.φ * (φ τ x) 2 -
          (p.μ + p.γ) ≤ -(σ / 2) := by
        linarith [(abs_le.mp hrate_τ).2]
      rcases h_simplex τ hτ_cc with ⟨_, ha_nn, hst_nn, _⟩
      have ha_dot : (adaptiveVectorField p q (φ τ x)) 1 ≤ -(σ / 2) * (φ τ x) 1 := by
        rw [adaptiveVectorField_one]
        nlinarith
      have hphi_prod_nn : 0 ≤ p.φ * (φ τ x) 2 * (φ τ x) 1 :=
        mul_nonneg (mul_nonneg hp.phi_pos.le hst_nn) ha_nn
      have hW_step : (adaptiveVectorField p q (φ τ x)) 2 +
          α * (adaptiveVectorField p q (φ τ x)) 1 ≤
          -p.μ * (φ τ x) 2 - p.γ * (φ τ x) 1 := by
        have hv2 : (adaptiveVectorField p q (φ τ x)) 2 =
            p.γ * (φ τ x) 1 - p.φ * (φ τ x) 2 * (φ τ x) 1 - p.μ * (φ τ x) 2 :=
          adaptiveVectorField_two p q (φ τ x)
        have hαa : α * (adaptiveVectorField p q (φ τ x)) 1 ≤ α * (-(σ / 2) * (φ τ x) 1) :=
          mul_le_mul_of_nonneg_left ha_dot hα_pos.le
        have hαeq : α * (-(σ / 2) * (φ τ x) 1) = -2 * p.γ * (φ τ x) 1 := by
          dsimp [α]; field_simp [hσ_pos.ne']; ring
        linarith
      have hc1 : c_exp * (φ τ x) 2 ≤ p.μ * (φ τ x) 2 :=
        mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (half_le_self hp.mu_pos.le)) hst_nn
      have hc2 : c_exp * (α * (φ τ x) 1) ≤ p.γ * (φ τ x) 1 := by
        have hc_sig : c_exp ≤ σ / 4 := min_le_left _ _
        have hc_prod : c_exp * α ≤ p.γ := by
          calc
            c_exp * α ≤ (σ / 4) * α := mul_le_mul_of_nonneg_right hc_sig hα_pos.le
            _ = p.γ := by dsimp [α]; field_simp [hσ_pos.ne']
        have hmul := mul_le_mul_of_nonneg_right hc_prod ha_nn
        linarith [show c_exp * (α * (φ τ x) 1) = c_exp * α * (φ τ x) 1 by ring]
      have hW_eq : (-c_exp) * W τ = -(c_exp * (φ τ x) 2) - c_exp * (α * (φ τ x) 1) := by
        dsimp [W]; ring
      linarith
    have hcomp := TauCeti.le_mul_exp_integral_of_deriv_le_mul hT hW_cont
      (continuousOn_const.mono Ioo_subset_Icc_self) intervalIntegrable_const hW_deriv hW_ineq
    have hint_eq : ∫ _ in (0 : ℝ)..T, (-c_exp : ℝ) = -c_exp * T := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    rw [hint_eq] at hcomp
    rcases hx with ⟨_, hx1_nn, hx2_nn, _⟩
    have hx1_le : x 1 ≤ dist x afeState := by
      have h1 := coord_sub_abs_le x afeState 1
      rw [afeState_one, sub_zero, abs_of_nonneg hx1_nn, ← dist_eq_norm] at h1
      exact h1
    have hx2_le : x 2 ≤ dist x afeState := by
      have h2 := coord_sub_abs_le x afeState 2
      rw [afeState_two, sub_zero, abs_of_nonneg hx2_nn, ← dist_eq_norm] at h2
      exact h2
    have hW0_le : W 0 ≤ (1 + α) * dist x afeState := by
      dsimp [W]
      rw [φ.map_zero']
      nlinarith
    have hWT_le : W T ≤ (1 + α) * dist x afeState * Real.exp (-c_exp * T) :=
      hcomp.trans (mul_le_mul_of_nonneg_right hW0_le (Real.exp_pos _).le)
    rcases h_simplex T ⟨hT, le_rfl⟩ with ⟨_, haT_nn, hstT_nn, hsumT⟩
    have hWT_nn : 0 ≤ W T := by dsimp [W]; positivity
    have hstT_le : (φ T x) 2 ≤ W T := by dsimp [W]; linarith [mul_nonneg hα_pos.le haT_nn]
    have haT_le : (φ T x) 1 ≤ (1 / α) * W T := by
      dsimp [W]
      have : α * (φ T x) 1 ≤ (φ T x) 2 + α * (φ T x) 1 := by linarith
      rw [one_div_mul_eq_div, le_div_iff₀' hα_pos]
      exact this
    have hast_sum : (φ T x) 1 + (φ T x) 2 ≤ (1 + 1 / α) * W T := by linarith
    have hsT_sq : ((φ T x) 0 - 1) ^ 2 = ((φ T x) 1 + (φ T x) 2) ^ 2 := by
      have : (φ T x) 0 - 1 = -((φ T x) 1 + (φ T x) 2) := by linarith
      rw [this, neg_sq]
    have ha_st_sq : (φ T x) 1 ^ 2 + (φ T x) 2 ^ 2 ≤ ((φ T x) 1 + (φ T x) 2) ^ 2 := by
      nlinarith [mul_nonneg haT_nn hstT_nn]
    have hnorm_sq : dist (φ T x) afeState ^ 2 ≤ 2 * ((φ T x) 1 + (φ T x) 2) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, afeState_zero, afeState_one,
        afeState_two, sub_zero]
      linarith
    have hnorm_le1 : dist (φ T x) afeState ≤ Real.sqrt 2 * ((φ T x) 1 + (φ T x) 2) := by
      calc
        dist (φ T x) afeState = Real.sqrt (dist (φ T x) afeState ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
        _ ≤ Real.sqrt (2 * ((φ T x) 1 + (φ T x) 2) ^ 2) := Real.sqrt_le_sqrt hnorm_sq
        _ = Real.sqrt 2 * Real.sqrt (((φ T x) 1 + (φ T x) 2) ^ 2) :=
            Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * ((φ T x) 1 + (φ T x) 2) := by
            rw [Real.sqrt_sq (add_nonneg haT_nn hstT_nn)]
    calc
      dist (φ T x) afeState ≤ Real.sqrt 2 * ((φ T x) 1 + (φ T x) 2) := hnorm_le1
      _ ≤ Real.sqrt 2 * ((1 + 1 / α) * W T) :=
          mul_le_mul_of_nonneg_left hast_sum (Real.sqrt_nonneg 2)
      _ ≤ Real.sqrt 2 * ((1 + 1 / α) * ((1 + α) * dist x afeState * Real.exp (-c_exp * T))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWT_le (by positivity))
            (Real.sqrt_nonneg 2)
      _ = C_dec * dist x afeState * Real.exp (-c_exp * T) := by dsimp [C_dec]; ring
  have h_global_trap : ∀ {η : ℝ} (hη : 0 < η) (hη_le : η ≤ r_ball),
      ∀ {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ simplex3),
        dist x afeState < η / (2 * C_dec) →
        ∀ t ≥ 0, φ t x ∈ simplex3 ∧
          dist (φ t x) afeState ≤ C_dec * dist x afeState * Real.exp (-c_exp * t) ∧
          dist (φ t x) afeState < η := by
    intro η hη hη_le x hx hx_dist
    have h_stay : ∀ t ≥ 0, φ t x ∈ Metric.closedBall afeState η := by
      by_contra hnot
      push Not at hnot
      set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ η ≤ dist (φ t x) afeState}
      have hS_ne : S.Nonempty := by
        obtain ⟨t0, ht0, hnt0⟩ := hnot
        rw [Metric.mem_closedBall] at hnt0
        exact ⟨t0, ht0, (not_le.mp hnt0).le⟩
      have hφ_cont : Continuous (fun t ↦ φ t x) := φ.continuous continuous_id continuous_const
      have hS_closed : IsClosed S :=
        isClosed_Ici.inter (isClosed_le continuous_const (hφ_cont.dist continuous_const))
      have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
      set T := sInf S
      have hT_mem : T ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hT_pos : 0 < T := by
        rcases hT_mem.1.eq_or_lt with h0 | hpos
        · have h1 := hT_mem.2
          rw [← h0, φ.map_zero'] at h1
          have : dist x afeState < η := by
            calc
              dist x afeState < η / (2 * C_dec) := hx_dist
              _ ≤ η / (2 * 1) := div_le_div_of_nonneg_left hη.le (by norm_num) (by linarith)
              _ ≤ η := by linarith
          linarith
        · exact hpos
      have h_closed_eta : ∀ τ ∈ Set.Icc 0 T, φ τ x ∈ Metric.closedBall afeState η := by
        intro τ hτ
        rw [Metric.mem_closedBall]
        rcases hτ.2.eq_or_lt with rfl | hτ_lt
        · have htend : Tendsto (fun u ↦ dist (φ u x) afeState) (𝓝[<] T)
              (𝓝 (dist (φ T x) afeState)) :=
            (hφ_cont.dist continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ u in 𝓝[<] T, dist (φ u x) afeState ≤ η := by
            filter_upwards [Ioo_mem_nhdsLT hT_pos] with u hu
            have hu_not : u ∉ S := fun huS ↦ (csInf_le hS_bdd huS).not_gt hu.2
            exact le_of_not_ge fun hge ↦ hu_not ⟨hu.1.le, hge⟩
          exact le_of_tendsto htend hev
        · have hτ_not : τ ∉ S := fun hτS ↦ (csInf_le hS_bdd hτS).not_gt hτ_lt
          exact le_of_not_ge fun hge ↦ hτ_not ⟨hτ.1, hge⟩
      have h_closed_ball : ∀ τ ∈ Set.Icc 0 T, φ τ x ∈ Metric.closedBall afeState r_ball :=
        fun τ hτ ↦ Metric.closedBall_subset_closedBall hη_le (h_closed_eta τ hτ)
      have h_est := (h_finite_est hx hT_mem.1 h_closed_ball).2
      have hexp_le : Real.exp (-c_exp * T) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hc_exp_pos, hT_mem.1])
      have h_lt : dist (φ T x) afeState < η / 2 := by
        calc
          dist (φ T x) afeState ≤ C_dec * dist x afeState * Real.exp (-c_exp * T) := h_est
          _ ≤ C_dec * dist x afeState * 1 :=
              mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (by linarith) dist_nonneg)
          _ = C_dec * dist x afeState := mul_one _
          _ < C_dec * (η / (2 * C_dec)) := mul_lt_mul_of_pos_left hx_dist (by linarith)
          _ = η / 2 := by field_simp [show C_dec ≠ 0 by linarith]
      linarith [hT_mem.2]
    intro t ht
    have h_closed_ball : ∀ τ ∈ Set.Icc 0 t, φ τ x ∈ Metric.closedBall afeState r_ball :=
      fun τ hτ ↦ Metric.closedBall_subset_closedBall hη_le (h_stay τ hτ.1)
    obtain ⟨hmem_t, hdec_t⟩ := h_finite_est hx ht h_closed_ball
    have hexp_le : Real.exp (-c_exp * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hc_exp_pos, ht])
    have hlt_t : dist (φ t x) afeState < η := by
      calc
        dist (φ t x) afeState ≤ C_dec * dist x afeState * Real.exp (-c_exp * t) := hdec_t
        _ ≤ C_dec * dist x afeState :=
            mul_le_of_le_one_right (mul_nonneg (by linarith) dist_nonneg) hexp_le
        _ < C_dec * (η / (2 * C_dec)) := mul_lt_mul_of_pos_left hx_dist (by linarith)
        _ = η / 2 := by field_simp [show C_dec ≠ 0 by linarith]
        _ < η := half_lt_self hη
    exact ⟨hmem_t, hdec_t, hlt_t⟩
  set δ₀ : ℝ := r_ball / (2 * C_dec)
  have hδ0_pos : 0 < δ₀ := div_pos hr_ball_pos (by linarith)
  refine ⟨?_, ⟨δ₀, hδ0_pos, c_exp, hc_exp_pos, C_dec, hC_dec_ge, fun x hx hx_dist t ht ↦
    (h_global_trap hr_ball_pos le_rfl hx hx_dist t ht).2.1⟩,
    ⟨δ₀, hδ0_pos, fun x hx hx_dist ↦ ?_⟩⟩
  · intro ε hε
    set η : ℝ := min ε r_ball
    have hη_pos : 0 < η := lt_min hε hr_ball_pos
    set δ : ℝ := η / (2 * C_dec)
    refine ⟨δ, div_pos hη_pos (by linarith), fun x hx hx_dist t ht ↦ ?_⟩
    obtain ⟨hmem_t, _, hlt_t⟩ := h_global_trap hη_pos (min_le_right _ _) hx hx_dist t ht
    exact ⟨hmem_t, hlt_t.trans_le (min_le_left _ _)⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    have h_upper : Tendsto (fun t : ℝ ↦ C_dec * dist x afeState * Real.exp (-c_exp * t))
        atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-c_exp * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_exp_pos))
      simpa using hexp.const_mul (C_dec * dist x afeState)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ h_upper
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (h_global_trap hr_ball_pos le_rfl hx hx_dist t ht).2.1

/-- **Threshold instability of the addiction-free equilibrium (`\mathcal{R}_0 > 1`)**: for any
admissible parameters satisfying `1 < basicReprodNum p` and any local Lipschitz ball around
`afeState = (1, 0, 0)`, there exists an escape radius `\varepsilon > 0` such that arbitrarily
close to `afeState` inside `simplex3` there are trajectories of `adaptiveLocalFlow` that stay in
`simplex3` up to a finite time `t \ge 0` at which they escape to distance `\ge \varepsilon`. -/
theorem afeState_unstable_of_R0_gt_one {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible)
    (hR0 : 1 < basicReprodNum p) {r : ℝ} (hr : 0 < r) {K : ℝ≥0}
    (hLip : LipschitzOnWith K (adaptiveVectorField p q) (Metric.closedBall afeState r)) :
    let φ := adaptiveLocalFlow p q hr.le hLip
    ∃ ε > 0, ∀ δ > 0, ∃ x ∈ simplex3, dist x afeState < δ ∧
      ∃ t ≥ 0, (∀ τ ∈ Set.Icc 0 t, φ τ x ∈ simplex3) ∧ ε ≤ dist (φ t x) afeState := by
  intro φ
  have hmg_pos : 0 < p.μ + p.γ := add_pos hp.mu_pos hp.gamma_pos
  have hmg_lt : p.μ + p.γ < p.β * p.κ := by
    have := (one_lt_div hmg_pos).mp (by rw [basicReprodNum_def] at hR0; exact hR0)
    linarith
  set σ : ℝ := p.β * p.κ - (p.μ + p.γ)
  have hσ_pos : 0 < σ := sub_pos.mpr hmg_lt
  obtain ⟨r₁, hr1_pos, _, hr1_bound⟩ := exists_ball_rate_sub_abs_le hp hq (half_pos hσ_pos)
  set r_in : ℝ := min r₁ (min r (1 / 4))
  set r_out : ℝ := min r (1 / 4)
  have hr_in_pos : 0 < r_in := lt_min hr1_pos (lt_min hr (by norm_num))
  have hr_out_pos : 0 < r_out := lt_min hr (by norm_num)
  have hr_in_le_out : r_in ≤ r_out := min_le_right _ _
  have hr_in_le_14 : r_in ≤ 1 / 4 := hr_in_le_out.trans (min_le_right _ _)
  set ε : ℝ := r_in / 2
  have hε_pos : 0 < ε := half_pos hr_in_pos
  refine ⟨ε, hε_pos, fun δ hδ ↦ ?_⟩
  set a0 : ℝ := min (δ / 4) (ε / 4)
  have ha0_pos : 0 < a0 := lt_min (by linarith) (by linarith)
  have ha0_le1 : a0 ≤ 1 := by
    have ha0_eps : a0 ≤ ε / 4 := min_le_right _ _
    dsimp [ε] at ha0_eps
    linarith
  set x : EuclideanSpace ℝ (Fin 3) := !₂[1 - a0, a0, 0]
  have hx0_eq : x 0 = 1 - a0 := rfl
  have hx1_eq : x 1 = a0 := rfl
  have hx2_eq : x 2 = 0 := rfl
  have hx_mem : x ∈ simplex3 := by
    rw [mem_simplex3_iff, hx0_eq, hx1_eq, hx2_eq]
    refine ⟨by linarith, ha0_pos.le, le_rfl, by ring⟩
  have hx_dist_eq : dist x afeState = Real.sqrt 2 * a0 := by
    rw [dist_eq_norm]
    have hsq : ‖x - afeState‖ ^ 2 = (Real.sqrt 2 * a0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hx0_eq, hx1_eq, hx2_eq,
        afeState_zero, afeState_one, afeState_two]
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [← Real.sqrt_sq (norm_nonneg (x - afeState)), hsq]
    exact Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) ha0_pos.le)
  have hx_dist_lt : dist x afeState < δ := by
    have hsq2 : Real.sqrt 2 < 2 := by
      have h1 : Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at h1
    calc
      dist x afeState = Real.sqrt 2 * a0 := hx_dist_eq
      _ < 2 * a0 := mul_lt_mul_of_pos_right hsq2 ha0_pos
      _ ≤ 2 * (δ / 4) := by linarith [min_le_left (δ / 4) (ε / 4)]
      _ < δ := by linarith
  have h_escape : ∃ t ≥ 0, ε ≤ dist (φ t x) afeState := by
    by_contra hnot
    push Not at hnot
    have h_stay : ∀ t ≥ 0, φ t x ∈ Metric.ball afeState r_in := fun t ht ↦
      Metric.mem_ball.mpr ((hnot t ht).trans (half_lt_self hr_in_pos))
    have hφ_cont : Continuous (fun τ ↦ φ τ x) := φ.continuous continuous_id continuous_const
    have ha_cont : Continuous (fun τ ↦ (φ τ x) 1) := (coordCLM 1).continuous.comp hφ_cont
    have h_exp_grow : ∀ t ≥ 0, a0 * Real.exp ((σ / 2) * t) ≤ (φ t x) 1 := by
      intro t ht
      have hderiv : ∀ τ ∈ Set.Ioo 0 t,
          HasDerivAt (fun s ↦ (φ s x) 1) ((adaptiveVectorField p q (φ τ x)) 1) τ := by
        intro τ hτ
        have hτ_cc : τ ∈ Set.Icc 0 t := Ioo_subset_Icc_self hτ
        have hτ_ball : φ τ x ∈ Metric.ball afeState r :=
          Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
            (h_stay τ hτ_cc.1)
        exact (coordCLM 1).hasFDerivAt.comp_hasDerivAt τ
          (hasDerivAt_adaptiveLocalFlow p q hr.le hLip x hτ_ball)
      have hineq : ∀ τ ∈ Set.Ioo 0 t,
          0 ≤ (adaptiveVectorField p q (φ τ x)) 1 + (-(σ / 2)) * (φ τ x) 1 := by
        intro τ hτ
        have hτ_cc : τ ∈ Set.Icc 0 t := Ioo_subset_Icc_self hτ
        have h_ball_out : ∀ u ∈ Set.Icc 0 τ, φ u x ∈ Metric.ball afeState r_out := fun u hu ↦
          Metric.ball_subset_ball hr_in_le_out (h_stay u hu.1)
        have ha_nn : 0 ≤ (φ τ x) 1 :=
          (adaptiveLocalFlow_mem_simplex3_of_subset_ball hp hq hr hLip hr_out_pos le_rfl hx_mem
            hτ_cc.1 h_ball_out).1.2.1
        have h_mem_r1 : φ τ x ∈ Metric.closedBall afeState r₁ :=
          Metric.closedBall_subset_closedBall (min_le_left _ _)
            (Metric.ball_subset_closedBall (h_stay τ hτ_cc.1))
        have hrate_τ := hr1_bound (φ τ x) h_mem_r1
        have hrate_lower : σ / 2 ≤ adaptiveEffectiveRate p q (φ τ x) * (φ τ x) 0 +
            p.φ * (φ τ x) 2 - (p.μ + p.γ) := by
          linarith [(abs_le.mp hrate_τ).1]
        rw [adaptiveVectorField_one]
        nlinarith
      have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht ha_cont.continuousOn
        (continuousOn_const.mono Ioo_subset_Icc_self) intervalIntegrable_const hderiv hineq
      have hint_eq : -(∫ _ in (0 : ℝ)..t, -(σ / 2)) = (σ / 2) * t := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring
      have hx1_eq : (φ 0 x) 1 = a0 := by rw [φ.map_zero', hx1_eq]
      rwa [hint_eq, hx1_eq] at hcomp
    obtain ⟨t0, ht0_gt⟩ := tendsto_atTop_atTop.mp
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (half_pos hσ_pos))) (ε / a0)
    set t1 : ℝ := max t0 0
    have ht1_nn : 0 ≤ t1 := le_max_right _ _
    have hexp_ge : ε / a0 ≤ Real.exp ((σ / 2) * t1) := ht0_gt t1 (le_max_left _ _)
    have ha_ge : ε ≤ (φ t1 x) 1 := by
      have h1 := h_exp_grow t1 ht1_nn
      have h2 : ε ≤ a0 * Real.exp ((σ / 2) * t1) := by
        have := mul_le_mul_of_nonneg_left hexp_ge ha0_pos.le
        rwa [mul_div_cancel₀ ε ha0_pos.ne'] at this
      exact h2.trans h1
    have hdist_ge : |(φ t1 x) 1| ≤ dist (φ t1 x) afeState := by
      simpa [dist_eq_norm, afeState_one] using coord_sub_abs_le (φ t1 x) afeState 1
    have hlt_eps := hnot t1 ht1_nn
    linarith [le_abs_self ((φ t1 x) 1)]
  obtain ⟨t_raw, ht_raw, h_esc_raw⟩ := h_escape
  set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ε ≤ dist (φ t x) afeState}
  have hS_ne : S.Nonempty := ⟨t_raw, ht_raw, h_esc_raw⟩
  have hφ_cont : Continuous (fun t ↦ φ t x) := φ.continuous continuous_id continuous_const
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (isClosed_le continuous_const (hφ_cont.dist continuous_const))
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  set t_star := sInf S
  have ht_mem : t_star ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have h_ball_out : ∀ τ ∈ Set.Icc 0 t_star, φ τ x ∈ Metric.ball afeState r_out := by
    intro τ hτ
    rw [Metric.mem_ball]
    have hle_eps : dist (φ τ x) afeState ≤ ε := by
      rcases hτ.2.eq_or_lt with rfl | hτ_lt
      · rcases ht_mem.1.eq_or_lt with h0 | ht_pos
        · have h1 : dist (φ t_star x) afeState = dist x afeState := by rw [← h0, φ.map_zero']
          rw [h1, hx_dist_eq]
          have hsq2 : Real.sqrt 2 ≤ 2 := by
            have h1' : Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) :=
              Real.sqrt_le_sqrt (by norm_num)
            rwa [Real.sqrt_sq (by norm_num)] at h1'
          calc
            Real.sqrt 2 * a0 ≤ 2 * a0 := mul_le_mul_of_nonneg_right hsq2 ha0_pos.le
            _ ≤ 2 * (ε / 4) := by linarith [min_le_right (δ / 4) (ε / 4)]
            _ ≤ ε := by linarith
        · have htend : Tendsto (fun u ↦ dist (φ u x) afeState) (𝓝[<] t_star)
              (𝓝 (dist (φ t_star x) afeState)) :=
            (hφ_cont.dist continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ u in 𝓝[<] t_star, dist (φ u x) afeState ≤ ε := by
            filter_upwards [Ioo_mem_nhdsLT ht_pos] with u hu
            have hu_not : u ∉ S := fun huS ↦ (csInf_le hS_bdd huS).not_gt hu.2
            exact le_of_not_ge fun hge ↦ hu_not ⟨hu.1.le, hge⟩
          exact le_of_tendsto htend hev
      · have hτ_not : τ ∉ S := fun hτS ↦ (csInf_le hS_bdd hτS).not_gt hτ_lt
        exact le_of_not_ge fun hge ↦ hτ_not ⟨hτ.1, hge⟩
    exact hle_eps.trans_lt ((half_lt_self hr_in_pos).trans_le hr_in_le_out)
  refine ⟨x, hx_mem, hx_dist_lt, t_star, ht_mem.1, fun τ hτ ↦ ?_, ht_mem.2⟩
  exact (adaptiveLocalFlow_mem_simplex3_of_subset_ball hp hq hr hLip hr_out_pos le_rfl hx_mem
    hτ.1 (fun u hu ↦ h_ball_out u ⟨hu.1, hu.2.trans hτ.2⟩)).1

end Papers.arxiv_2607_00421

end
