module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. M. Mallikarjunaiah,
"An HHT-alpha-based finite element framework for wave propagation in constitutively
nonlinear elastic materials", arXiv:2601.04628v1 (2026), https://arxiv.org/abs/2601.04628.
Original paper copyright (c) 2026 S. M. Mallikarjunaiah, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2601_04628.ParametricAnalysis
public import Papers.arxiv_2601_04628.ScalarConstitutive
public import Papers.arxiv_2601_04628.StressWavePDE

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Semi-Discrete Finite Element Assembly, HHT-$\alpha$ Time Integration, and Consistent Tangent

This module formalizes Section 3.3–3.4 of S. M. Mallikarjunaiah,
*"An HHT-$\alpha$-based finite element framework for wave propagation in constitutively nonlinear
elastic materials"* (`arXiv:2601.04628v1`):

* **Continuous Galerkin spatial discretization** (`feStressField`, `feStiffnessMatrix`,
  `feStateMassMatrix`, `feQuadVelocityForce`, `feSemidiscreteResidual`): symmetry and positive
  semidefiniteness of the constant stiffness matrix $\mathbf{K}$, symmetry and strict quadratic
  positivity of the state-dependent tangent mass matrix $\mathbf{M}(\boldsymbol{\Sigma})$, vanishing
  of the quadratic velocity force $\mathbf{F}_{nl}^{vel}$ in the linear limit $b = 0$, and exact
  equivalence with the continuous weak residual `stressWeakResidual` when paired against nodal test
  vectors (`feSemidiscreteResidual_dot_eq_stressWeakResidual`).
* **Newmark kinematic predictors and HHT-$\alpha$ residual** (`newmarkBeta`, `newmarkGamma`,
  `newmarkStressUpdate`, `newmarkRateUpdate`, `newmarkAccelFromStress`, `newmarkRateFromStress`,
  `hhtResidual`): exact algebraic inversion of the Newmark predictor relations for
  $\alpha \in [-1/3, 0]$ and $\Delta t \ne 0$, yielding the exact sensitivities
  $\partial \ddot{\boldsymbol{\Sigma}} / \partial \boldsymbol{\Sigma} =
  1 / (\beta \Delta t^2)$
  and $\partial \dot{\boldsymbol{\Sigma}} / \partial \boldsymbol{\Sigma} =
  \gamma / (\beta \Delta t)$.
* **Newton--Raphson consistent tangent stiffness matrix** (`feNonlinearVelocityMatrix`,
  `feNonlinearGeometricMatrix`, `hhtConsistentTangent`, `hasFDerivAt_hhtStepResidual_smooth`):
  exact Fréchet differentiability of the smooth ($a = 2$) HHT-$\alpha$ step residual with Jacobian
  equal to the four-part consistent tangent operator
  $\mathbf{S}_{tan} = \frac{1}{\beta \Delta t^2}\mathbf{M}(\boldsymbol{\Sigma}) +
  \frac{\gamma}{\beta \Delta t}\mathbf{C}_{nl}(\boldsymbol{\Sigma}, \dot{\boldsymbol{\Sigma}}) +
  (1 + \alpha)\mathbf{K} + \mathbf{K}_{geo}(\boldsymbol{\Sigma}, \dot{\boldsymbol{\Sigma}},
  \ddot{\boldsymbol{\Sigma}})$.
* **Source discrepancies verification witnesses** (`paperSignHHTDefect_cubic_counterexample`,
  `sourceTermScaling_counterexample`): compiling counterexamples illustrating the stiffness-shift
  sign convention in Eq. (39) and the mass-density factor $\rho$ in Eq. (18).

## Main declarations

* `feStressField`, `feStressDerivField`, `feStiffnessMatrix`, `feStiffnessMatrix_isSymm`,
  `feStiffnessMatrix_quadForm`, `feStiffnessMatrix_posSemidef`
* `feStateMassMatrix`, `feStateMassMatrix_isSymm`, `feStateMassMatrix_quadForm`,
  `feStateMassMatrix_quadForm_pos`, `feQuadVelocityForce`, `feQuadVelocityForce_zero_b`,
  `feSemidiscreteResidual`, `feSemidiscreteResidual_dot_eq_stressWeakResidual`
* `newmarkBeta`, `newmarkGamma`, `newmarkBeta_pos`, `newmarkGamma_ge_half`,
  `newmarkStressUpdate`, `newmarkRateUpdate`, `newmarkAccelFromStress`, `newmarkRateFromStress`,
  `newmarkStressUpdate_accelFromStress`, `newmarkRateUpdate_accelFromStress`,
  `newmarkAccelSensitivity`, `newmarkRateSensitivity`
* `feInertialForce`, `hhtResidual`, `feNonlinearVelocityMatrix`, `feNonlinearGeometricMatrix`,
  `hhtConsistentTangent`, `hhtStepResidual`, `hasFDerivAt_hhtStepResidual_smooth`
* `paperSignHHTDefect`, `paperSignHHTDefect_cubic_counterexample`,
  `sourceTermScaling_counterexample`

## Source correspondence

* `WaveSLM-draft.tex` (`arXiv:2601.04628v1`):
  * Section 3.3 (`\label{matrix_system}`, Eqs. (32)–(35), lines 463–479): `feStressField`,
    `feStiffnessMatrix`, `feStateMassMatrix`, `feQuadVelocityForce`, `feSemidiscreteResidual`,
    `feSemidiscreteResidual_dot_eq_stressWeakResidual`.
  * Section 3.4 (`\label{residual}`,
    Eqs. (36)–(46), lines 480–535): `newmarkBeta`, `newmarkGamma`, `newmarkStressUpdate`,
    `newmarkRateUpdate`, `newmarkAccelFromStress`, `newmarkRateFromStress`, `hhtResidual`,
    `feNonlinearVelocityMatrix`, `feNonlinearGeometricMatrix`, `hhtConsistentTangent`,
    `hasFDerivAt_hhtStepResidual_smooth`.

## Formalization Notes

* **Sign convention in the HHT-$\alpha$ stiffness shift** (`\label{residual}`, Eq. (39), line 493,
  and Eqs. (38), (41), (44), lines 489, 504, and 521): `paperSignHHTDefect` formalizes the literal
  $(1 - \alpha)\mathbf{K}\boldsymbol{\Sigma}_{n+1} + \alpha\mathbf{K}\boldsymbol{\Sigma}_n$
  weighting, and `paperSignHHTDefect_cubic_counterexample` shows that at $\alpha = -0.05$ on
  $y(t) = t^3$ it incurs a first-order truncation defect $-(3/5)\Delta t \ne 0$.
* **Mass-density scaling in the strong-form source term** (`\label{strong_form_general}`, Eq. (18),
  line 371): `sourceTermScaling_counterexample` exhibits a smooth 1D momentum-balance solution
  with $\rho = 2$ and $b(x, t) = x$ where $\rho \partial_{tt}\epsilon - \partial_{xx}\sigma = 2 =
  \rho \partial_x b \ne \partial_x b = 1$.
-/

public section

namespace Papers.arxiv_2601_04628

open MeasureTheory Set intervalIntegral
open scoped Matrix

/-! ### 1. Semi-Discrete Finite Element Matrices and Residual -/

section SemidiscreteFEM

private lemma continuous_sum_fin {α : Type*} [TopologicalSpace α] {m : ℕ}
    {f : Fin m → α → ℝ} (hf : ∀ i : Fin m, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : Fin m, f i x) := by
  classical
  induction m with
  | zero => simp [continuous_const]
  | succ m ih =>
    simp_rw [Fin.sum_univ_castSucc]
    exact (ih fun i ↦ hf i.castSucc).add (hf (Fin.last m))

private lemma continuousOn_sum_fin {α : Type*} [TopologicalSpace α] {m : ℕ}
    {f : Fin m → α → ℝ} {s : Set α} (hf : ∀ i : Fin m, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin m, f i x) s := by
  classical
  induction m with
  | zero => simp [continuousOn_const]
  | succ m ih =>
    simp_rw [Fin.sum_univ_castSucc]
    exact (ih fun i ↦ hf i.castSucc).add (hf (Fin.last m))

private lemma continuousOn_sum_clm {α : Type*} [TopologicalSpace α] {m n : ℕ}
    {f : Fin m → α → (Fin n → ℝ) →L[ℝ] ℝ} {s : Set α}
    (hf : ∀ i : Fin m, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin m, f i x) s := by
  classical
  induction m with
  | zero => simp [continuousOn_const]
  | succ m ih =>
    simp_rw [Fin.sum_univ_castSucc]
    exact (ih fun i ↦ hf i.castSucc).add (hf (Fin.last m))

private lemma intervalIntegrable_sum_fin {m : ℕ} {f : Fin m → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i : Fin m, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i : Fin m, f i x) volume a b := by
  classical
  induction m with
  | zero => simp [intervalIntegrable_const]
  | succ m ih =>
    simp_rw [Fin.sum_univ_castSucc]
    exact (ih fun i ↦ hf i.castSucc).add (hf (Fin.last m))

private lemma intervalIntegral_sum_fin {m : ℕ} {f : Fin m → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i : Fin m, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i : Fin m, f i x = ∑ i : Fin m, ∫ x in a..b, f i x := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Fin.sum_univ_castSucc]
    rw [intervalIntegral.integral_add
      (intervalIntegrable_sum_fin fun i ↦ hf i.castSucc) (hf (Fin.last m)),
      ih fun i ↦ hf i.castSucc]


/-- Finite element stress field `σ^h(x) = ∑ I, N I x * S I` reconstructed from shape functions
`N : Fin n → ℝ → ℝ` and nodal stress vector `S : Fin n → ℝ`. -/
def feStressField {n : ℕ} (N : Fin n → ℝ → ℝ) (S : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ I : Fin n, N I x * S I

/-- Function-level unfolding of `feStressField`. -/
theorem feStressField_def {n : ℕ} (N : Fin n → ℝ → ℝ) (S : Fin n → ℝ) :
    feStressField N S = fun x ↦ ∑ I : Fin n, N I x * S I := by rfl

@[simp, grind =]
theorem feStressField_apply {n : ℕ} (N : Fin n → ℝ → ℝ) (S : Fin n → ℝ) (x : ℝ) :
    feStressField N S x = ∑ I : Fin n, N I x * S I := by rfl

/-- Spatial derivative field `∑ I, deriv (N I) x * S I` of a finite element expansion. -/
noncomputable def feStressDerivField {n : ℕ} (N : Fin n → ℝ → ℝ) (S : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ I : Fin n, deriv (N I) x * S I

/-- Function-level unfolding of `feStressDerivField`. -/
theorem feStressDerivField_def {n : ℕ} (N : Fin n → ℝ → ℝ) (S : Fin n → ℝ) :
    feStressDerivField N S = fun x ↦ ∑ I : Fin n, deriv (N I) x * S I := by rfl

@[simp, grind =]
theorem feStressDerivField_apply {n : ℕ} (N : Fin n → ℝ → ℝ) (S : Fin n → ℝ) (x : ℝ) :
    feStressDerivField N S x = ∑ I : Fin n, deriv (N I) x * S I := by rfl

/-- Linearity of `feStressField N` in the nodal coefficient vector `S`. -/
theorem feStressField_add {n : ℕ} (N : Fin n → ℝ → ℝ) (S₁ S₂ : Fin n → ℝ) (x : ℝ) :
    feStressField N (S₁ + S₂) x = feStressField N S₁ x + feStressField N S₂ x := by
  simp [feStressField_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `feStressField N` in the nodal coefficient vector `S`. -/
theorem feStressField_smul {n : ℕ} (N : Fin n → ℝ → ℝ) (c : ℝ) (S : Fin n → ℝ) (x : ℝ) :
    feStressField N (c • S) x = c * feStressField N S x := by
  simp only [feStressField_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ by ring

/-- Pointwise spatial derivative of `feStressField N S` for differentiable shape functions `N I`. -/
theorem deriv_feStressField {n : ℕ} {N : Fin n → ℝ → ℝ}
    (hN : ∀ I : Fin n, Differentiable ℝ (N I)) (S : Fin n → ℝ) (x : ℝ) :
    deriv (feStressField N S) x = feStressDerivField N S x := by
  have hd : ∀ I ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun y ↦ N I y * S I) (deriv (N I) x * S I) x := fun I _ ↦
    ((hN I x).hasDerivAt).mul_const (S I)
  simpa only [feStressField_def, feStressDerivField_apply] using (HasDerivAt.fun_sum hd).deriv

/-- Constant finite element stiffness matrix `K_{IJ} = ∫ x in 0..L, N'_I(x) N'_J(x)`. -/
noncomputable def feStiffnessMatrix {n : ℕ} (L : ℝ) (N : Fin n → ℝ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun I J ↦ ∫ x in (0 : ℝ)..L, deriv (N I) x * deriv (N J) x

@[simp, grind =]
theorem feStiffnessMatrix_apply {n : ℕ} (L : ℝ) (N : Fin n → ℝ → ℝ) (I J : Fin n) :
    feStiffnessMatrix L N I J = ∫ x in (0 : ℝ)..L, deriv (N I) x * deriv (N J) x := by rfl

/-- Symmetry of the finite element stiffness matrix `feStiffnessMatrix L N`. -/
theorem feStiffnessMatrix_isSymm {n : ℕ} (L : ℝ) (N : Fin n → ℝ → ℝ) :
    (feStiffnessMatrix L N).IsSymm := by
  ext I J
  simp only [Matrix.transpose_apply, feStiffnessMatrix_apply]
  exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _

/-- Quadratic energy identity `wᵀ K w = ∫ x in 0..L, (feStressDerivField N w x)^2` for `0 ≤ L` and
continuous shape-function derivatives on `[0, L]`. -/
theorem feStiffnessMatrix_quadForm {n : ℕ} {L : ℝ} (hL : 0 ≤ L) {N : Fin n → ℝ → ℝ}
    (hdN : ∀ I : Fin n, ContinuousOn (deriv (N I)) (Set.Icc 0 L)) (w : Fin n → ℝ) :
    ∑ I : Fin n, ∑ J : Fin n, w I * feStiffnessMatrix L N I J * w J =
      ∫ x in (0 : ℝ)..L, (feStressDerivField N w x) ^ 2 := by
  have hint (I J : Fin n) :
      IntervalIntegrable (fun x ↦ deriv (N I) x * deriv (N J) x) volume 0 L :=
    ((hdN I).mul (hdN J)).intervalIntegrable_of_Icc hL
  calc
    ∑ I : Fin n, ∑ J : Fin n, w I * feStiffnessMatrix L N I J * w J
      = ∑ I : Fin n, ∑ J : Fin n,
          ∫ x in (0 : ℝ)..L, (deriv (N I) x * w I) * (deriv (N J) x * w J) := by
          refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
          rw [feStiffnessMatrix_apply, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_mul_const]
          exact intervalIntegral.integral_congr fun x _ ↦ by ring
    _ = ∑ I : Fin n, ∫ x in (0 : ℝ)..L,
          ∑ J : Fin n, (deriv (N I) x * w I) * (deriv (N J) x * w J) := by
          refine Finset.sum_congr rfl fun I _ ↦ (intervalIntegral_sum_fin fun J ↦ ?_).symm
          exact ((hint I J).const_mul (w I)).mul_const (w J) |>.congr fun x _ ↦ by ring
    _ = ∫ x in (0 : ℝ)..L,
          ∑ I : Fin n, ∑ J : Fin n, (deriv (N I) x * w I) * (deriv (N J) x * w J) := by
          refine (intervalIntegral_sum_fin fun I ↦ ?_).symm
          refine intervalIntegrable_sum_fin fun J ↦ ?_
          exact ((hint I J).const_mul (w I)).mul_const (w J) |>.congr fun x _ ↦ by ring
    _ = ∫ x in (0 : ℝ)..L, (feStressDerivField N w x) ^ 2 := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          rw [feStressDerivField_apply, sq, Finset.sum_mul_sum]

/-- Positive semidefiniteness `0 ≤ wᵀ K w` of the finite element stiffness matrix for `0 ≤ L`. -/
theorem feStiffnessMatrix_posSemidef {n : ℕ} {L : ℝ} (hL : 0 ≤ L) {N : Fin n → ℝ → ℝ}
    (hdN : ∀ I : Fin n, ContinuousOn (deriv (N I)) (Set.Icc 0 L)) (w : Fin n → ℝ) :
    0 ≤ ∑ I : Fin n, ∑ J : Fin n, w I * feStiffnessMatrix L N I J * w J := by
  rw [feStiffnessMatrix_quadForm hL hdN w]
  exact intervalIntegral.integral_nonneg hL fun x _ ↦ sq_nonneg _

/-- State-dependent tangent mass matrix
`M_{IJ}(S) = ∫ x in 0..L, ρ * f'(σ^h(x)) * N_I(x) * N_J(x)`. -/
noncomputable def feStateMassMatrix {n : ℕ} (L ρ a b : ℝ) (N : Fin n → ℝ → ℝ)
    (S : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun I J ↦
    ∫ x in (0 : ℝ)..L, ρ * tangentCompliance1D a b (feStressField N S x) * N I x * N J x

@[simp, grind =]
theorem feStateMassMatrix_apply {n : ℕ} (L ρ a b : ℝ) (N : Fin n → ℝ → ℝ)
    (S : Fin n → ℝ) (I J : Fin n) :
    feStateMassMatrix L ρ a b N S I J =
      ∫ x in (0 : ℝ)..L, ρ * tangentCompliance1D a b (feStressField N S x) * N I x * N J x := by
  rfl

/-- Symmetry of the state-dependent tangent mass matrix `feStateMassMatrix L ρ a b N S`. -/
theorem feStateMassMatrix_isSymm {n : ℕ} (L ρ a b : ℝ) (N : Fin n → ℝ → ℝ) (S : Fin n → ℝ) :
    (feStateMassMatrix L ρ a b N S).IsSymm := by
  ext I J
  simp only [Matrix.transpose_apply, feStateMassMatrix_apply]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

/-- Quadratic mass-energy identity
`wᵀ M(S) w = ∫ x in 0..L, ρ * f'(σ^h(x)) * (feStressField N w x)^2` for `0 ≤ L`, `0 < a`, `0 ≤ b`,
and continuous shape functions on `[0, L]`. -/
theorem feStateMassMatrix_quadForm {n : ℕ} {L ρ a b : ℝ} (hL : 0 ≤ L) (ha : 0 < a) (hb : 0 ≤ b)
    {N : Fin n → ℝ → ℝ} (hN : ∀ I : Fin n, ContinuousOn (N I) (Set.Icc 0 L))
    (S w : Fin n → ℝ) :
    ∑ I : Fin n, ∑ J : Fin n, w I * feStateMassMatrix L ρ a b N S I J * w J =
      ∫ x in (0 : ℝ)..L,
        ρ * tangentCompliance1D a b (feStressField N S x) * (feStressField N w x) ^ 2 := by
  have hσ_cont : ContinuousOn (feStressField N S) (Set.Icc 0 L) :=
    continuousOn_sum_fin fun I ↦ (hN I).mul continuousOn_const
  have hf_cont : ContinuousOn (fun x ↦ ρ * tangentCompliance1D a b (feStressField N S x))
      (Set.Icc 0 L) :=
    continuousOn_const.mul ((continuous_tangentCompliance1D ha hb).comp_continuousOn hσ_cont)
  have hint (I J : Fin n) :
      IntervalIntegrable
        (fun x ↦ ρ * tangentCompliance1D a b (feStressField N S x) * N I x * N J x) volume 0 L :=
    ((hf_cont.mul (hN I)).mul (hN J)).intervalIntegrable_of_Icc hL
  calc
    ∑ I : Fin n, ∑ J : Fin n, w I * feStateMassMatrix L ρ a b N S I J * w J
      = ∑ I : Fin n, ∑ J : Fin n,
          ∫ x in (0 : ℝ)..L,
            ρ * tangentCompliance1D a b (feStressField N S x) *
              ((N I x * w I) * (N J x * w J)) := by
          refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
          rw [feStateMassMatrix_apply, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_mul_const]
          exact intervalIntegral.integral_congr fun x _ ↦ by ring
    _ = ∑ I : Fin n, ∫ x in (0 : ℝ)..L,
          ∑ J : Fin n,
            ρ * tangentCompliance1D a b (feStressField N S x) *
              ((N I x * w I) * (N J x * w J)) := by
          refine Finset.sum_congr rfl fun I _ ↦ (intervalIntegral_sum_fin fun J ↦ ?_).symm
          exact ((hint I J).const_mul (w I)).mul_const (w J) |>.congr fun x _ ↦ by ring
    _ = ∫ x in (0 : ℝ)..L,
          ∑ I : Fin n, ∑ J : Fin n,
            ρ * tangentCompliance1D a b (feStressField N S x) *
              ((N I x * w I) * (N J x * w J)) := by
          refine (intervalIntegral_sum_fin fun I ↦ ?_).symm
          refine intervalIntegrable_sum_fin fun J ↦ ?_
          exact ((hint I J).const_mul (w I)).mul_const (w J) |>.congr fun x _ ↦ by ring
    _ = ∫ x in (0 : ℝ)..L,
          ρ * tangentCompliance1D a b (feStressField N S x) * (feStressField N w x) ^ 2 := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, ← feStressField_apply, sq, mul_assoc]

/-- Strict positive-definiteness of `feStateMassMatrix L ρ a b N S`: whenever `0 < L`, `0 < ρ`,
`0 < a`, `0 ≤ b`, shape functions `N I` are continuous on `[0, L]`, and `feStressField N w` does
not vanish at some point `x₀ ∈ [0, L]`, `0 < wᵀ M(S) w`. -/
theorem feStateMassMatrix_quadForm_pos {n : ℕ} {L ρ a b : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (ha : 0 < a) (hb : 0 ≤ b) {N : Fin n → ℝ → ℝ}
    (hN : ∀ I : Fin n, ContinuousOn (N I) (Set.Icc 0 L)) (S w : Fin n → ℝ)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc 0 L) (hw₀ : feStressField N w x₀ ≠ 0) :
    0 < ∑ I : Fin n, ∑ J : Fin n, w I * feStateMassMatrix L ρ a b N S I J * w J := by
  rw [feStateMassMatrix_quadForm hL.le ha hb hN S w]
  have hσ_cont : ContinuousOn (feStressField N S) (Set.Icc 0 L) :=
    continuousOn_sum_fin fun I ↦ (hN I).mul continuousOn_const
  have hw_cont : ContinuousOn (feStressField N w) (Set.Icc 0 L) :=
    continuousOn_sum_fin fun I ↦ (hN I).mul continuousOn_const
  have hint_cont : ContinuousOn
      (fun x ↦ ρ * tangentCompliance1D a b (feStressField N S x) * (feStressField N w x) ^ 2)
      (Set.Icc 0 L) :=
    (continuousOn_const.mul ((continuous_tangentCompliance1D ha hb).comp_continuousOn hσ_cont)).mul
      (hw_cont.pow 2)
  have hnonneg : ∀ x ∈ Set.Ioc 0 L,
      0 ≤ ρ * tangentCompliance1D a b (feStressField N S x) * (feStressField N w x) ^ 2 :=
    fun x _ ↦ mul_nonneg (mul_nonneg hρ.le (tangentCompliance1D_pos ha hb _).le) (sq_nonneg _)
  have hpos₀ :
      0 < ρ * tangentCompliance1D a b (feStressField N S x₀) * (feStressField N w x₀) ^ 2 :=
    mul_pos (mul_pos hρ (tangentCompliance1D_pos ha hb _)) (sq_pos_of_ne_zero hw₀)
  exact intervalIntegral.integral_pos hL hint_cont hnonneg ⟨x₀, hx₀, hpos₀⟩

/-- Quadratic velocity force vector
`F_{nl,I}^{vel}(S, dS) = ∫ x in 0..L, ρ * f''(σ^h(x)) * (dσ^h(x))^2 * N_I(x)`. -/
noncomputable def feQuadVelocityForce {n : ℕ} (L ρ a b : ℝ) (N : Fin n → ℝ → ℝ)
    (S dS : Fin n → ℝ) : Fin n → ℝ :=
  fun I ↦
    ∫ x in (0 : ℝ)..L,
      ρ * secondCompliance1D a b (feStressField N S x) * (feStressField N dS x) ^ 2 * N I x

@[simp, grind =]
theorem feQuadVelocityForce_apply {n : ℕ} (L ρ a b : ℝ) (N : Fin n → ℝ → ℝ)
    (S dS : Fin n → ℝ) (I : Fin n) :
    feQuadVelocityForce L ρ a b N S dS I =
      ∫ x in (0 : ℝ)..L,
        ρ * secondCompliance1D a b (feStressField N S x) * (feStressField N dS x) ^ 2 * N I x := by
  rfl

/-- In the linear elastic limit `b = 0` (`0 < a`), the quadratic velocity force vanishes
identically. -/
theorem feQuadVelocityForce_zero_b {n : ℕ} (L ρ : ℝ) {a : ℝ} (ha : 0 < a)
    (N : Fin n → ℝ → ℝ) (S dS : Fin n → ℝ) :
    feQuadVelocityForce L ρ a 0 N S dS = 0 := by
  ext I
  simp only [feQuadVelocityForce_apply, Pi.zero_apply, secondCompliance1D_zero_b ha,
    mul_zero, zero_mul, intervalIntegral.integral_zero]

/-- Semi-discrete nonlinear ODE residual vector
`M(S) ddS + F_{nl}^{vel}(S, dS) + K S`. -/
noncomputable def feSemidiscreteResidual {n : ℕ} (L ρ a b : ℝ) (N : Fin n → ℝ → ℝ)
    (S dS ddS : Fin n → ℝ) : Fin n → ℝ :=
  feStateMassMatrix L ρ a b N S *ᵥ ddS +
    feQuadVelocityForce L ρ a b N S dS +
    feStiffnessMatrix L N *ᵥ S

/-- Exact Galerkin equivalence: pairing the semi-discrete residual vector against nodal test
weights `W : Fin n → ℝ` reproduces the continuous weak residual `stressWeakResidual` evaluated on
the finite element fields `feStressField N S`, `feStressField N dS`, `feStressField N ddS`, and
`feStressField N W`. -/
theorem feSemidiscreteResidual_dot_eq_stressWeakResidual {n : ℕ} {L ρ a b : ℝ}
    (ha : 1 < a) (hb : 0 ≤ b) {N : Fin n → ℝ → ℝ}
    (hN : ∀ I : Fin n, ContDiff ℝ 1 (N I)) (S dS ddS W : Fin n → ℝ) :
    ∑ I : Fin n, W I * feSemidiscreteResidual L ρ a b N S dS ddS I =
      stressWeakResidual L ρ a b (feStressField N S) (feStressField N dS)
        (feStressField N ddS) (feStressField N W) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hN_cont (I : Fin n) : Continuous (N I) := (hN I).continuous
  have hdN_cont (I : Fin n) : Continuous (deriv (N I)) := (hN I).continuous_deriv_one
  have hσ_cont : Continuous (feStressField N S) :=
    continuous_sum_fin fun I ↦ (hN_cont I).mul continuous_const
  have hdσ_cont : Continuous (feStressField N dS) :=
    continuous_sum_fin fun I ↦ (hN_cont I).mul continuous_const
  have hddσ_cont : Continuous (feStressField N ddS) :=
    continuous_sum_fin fun I ↦ (hN_cont I).mul continuous_const
  have hW_cont : Continuous (feStressField N W) :=
    continuous_sum_fin fun I ↦ (hN_cont I).mul continuous_const
  have hf1_cont : Continuous (fun x ↦ ρ * tangentCompliance1D a b (feStressField N S x)) :=
    continuous_const.mul ((continuous_tangentCompliance1D ha0 hb).comp hσ_cont)
  have hf2_cont : Continuous (fun x ↦ ρ * secondCompliance1D a b (feStressField N S x)) :=
    continuous_const.mul ((continuous_secondCompliance1D ha hb).comp hσ_cont)
  have hmass_term :
      ∑ I : Fin n, W I * (feStateMassMatrix L ρ a b N S *ᵥ ddS) I =
        ∫ x in (0 : ℝ)..L,
          feStressField N W x * ρ *
            (tangentCompliance1D a b (feStressField N S x) * feStressField N ddS x) := by
    have hint (I J : Fin n) :
        IntervalIntegrable
          (fun x ↦ ρ * tangentCompliance1D a b (feStressField N S x) * N I x * N J x) volume 0 L :=
      ((hf1_cont.mul (hN_cont I)).mul (hN_cont J)).intervalIntegrable 0 L
    calc
      ∑ I : Fin n, W I * (feStateMassMatrix L ρ a b N S *ᵥ ddS) I
        = ∑ I : Fin n, ∑ J : Fin n,
            ∫ x in (0 : ℝ)..L,
              ρ * tangentCompliance1D a b (feStressField N S x) *
                ((N I x * W I) * (N J x * ddS J)) := by
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun J _ ↦ ?_
            rw [feStateMassMatrix_apply, ← mul_assoc, ← intervalIntegral.integral_const_mul,
              ← intervalIntegral.integral_mul_const]
            exact intervalIntegral.integral_congr fun x _ ↦ by ring
      _ = ∫ x in (0 : ℝ)..L,
            ∑ I : Fin n, ∑ J : Fin n,
              ρ * tangentCompliance1D a b (feStressField N S x) *
                ((N I x * W I) * (N J x * ddS J)) := by
            trans ∑ I : Fin n, ∫ x in (0 : ℝ)..L,
              ∑ J : Fin n, ρ * tangentCompliance1D a b (feStressField N S x) *
                ((N I x * W I) * (N J x * ddS J))
            · refine Finset.sum_congr rfl fun I _ ↦ (intervalIntegral_sum_fin fun J ↦ ?_).symm
              exact ((hint I J).const_mul (W I)).mul_const (ddS J) |>.congr fun x _ ↦ by ring
            · refine (intervalIntegral_sum_fin fun I ↦ ?_).symm
              refine intervalIntegrable_sum_fin fun J ↦ ?_
              exact ((hint I J).const_mul (W I)).mul_const (ddS J) |>.congr fun x _ ↦ by ring
      _ = ∫ x in (0 : ℝ)..L,
            feStressField N W x * ρ *
              (tangentCompliance1D a b (feStressField N S x) * feStressField N ddS x) := by
            refine intervalIntegral.integral_congr fun x _ ↦ ?_
            simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul, ← feStressField_apply, ← feStressField_apply]
            ring
  have hvel_term :
      ∑ I : Fin n, W I * feQuadVelocityForce L ρ a b N S dS I =
        ∫ x in (0 : ℝ)..L,
          feStressField N W x * ρ *
            (secondCompliance1D a b (feStressField N S x) * (feStressField N dS x) ^ 2) := by
    have hint (I : Fin n) :
        IntervalIntegrable
          (fun x ↦
            ρ * secondCompliance1D a b (feStressField N S x) *
              (feStressField N dS x) ^ 2 * N I x) volume 0 L :=
      ((hf2_cont.mul (hdσ_cont.pow 2)).mul (hN_cont I)).intervalIntegrable 0 L
    calc
      ∑ I : Fin n, W I * feQuadVelocityForce L ρ a b N S dS I
        = ∑ I : Fin n,
            ∫ x in (0 : ℝ)..L,
              ρ * secondCompliance1D a b (feStressField N S x) *
                (feStressField N dS x) ^ 2 * (N I x * W I) := by
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            rw [feQuadVelocityForce_apply, ← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun x _ ↦ by ring
      _ = ∫ x in (0 : ℝ)..L,
            ∑ I : Fin n,
              ρ * secondCompliance1D a b (feStressField N S x) *
                (feStressField N dS x) ^ 2 * (N I x * W I) := by
            refine (intervalIntegral_sum_fin fun I ↦ ?_).symm
            exact ((hint I).const_mul (W I)).congr fun x _ ↦ by ring
      _ = ∫ x in (0 : ℝ)..L,
            feStressField N W x * ρ *
              (secondCompliance1D a b (feStressField N S x) * (feStressField N dS x) ^ 2) := by
            refine intervalIntegral.integral_congr fun x _ ↦ ?_
            rw [← Finset.mul_sum, ← feStressField_apply]; ring
  have hstiff_term :
      ∑ I : Fin n, W I * (feStiffnessMatrix L N *ᵥ S) I =
        ∫ x in (0 : ℝ)..L, deriv (feStressField N W) x * deriv (feStressField N S) x := by
    have hint (I J : Fin n) :
        IntervalIntegrable (fun x ↦ deriv (N I) x * deriv (N J) x) volume 0 L :=
      ((hdN_cont I).mul (hdN_cont J)).intervalIntegrable 0 L
    calc
      ∑ I : Fin n, W I * (feStiffnessMatrix L N *ᵥ S) I
        = ∑ I : Fin n, ∑ J : Fin n,
            ∫ x in (0 : ℝ)..L, (deriv (N I) x * W I) * (deriv (N J) x * S J) := by
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun J _ ↦ ?_
            rw [feStiffnessMatrix_apply, ← mul_assoc, ← intervalIntegral.integral_const_mul,
              ← intervalIntegral.integral_mul_const]
            exact intervalIntegral.integral_congr fun x _ ↦ by ring
      _ = ∫ x in (0 : ℝ)..L,
            ∑ I : Fin n, ∑ J : Fin n, (deriv (N I) x * W I) * (deriv (N J) x * S J) := by
            trans ∑ I : Fin n, ∫ x in (0 : ℝ)..L,
              ∑ J : Fin n, (deriv (N I) x * W I) * (deriv (N J) x * S J)
            · refine Finset.sum_congr rfl fun I _ ↦ (intervalIntegral_sum_fin fun J ↦ ?_).symm
              exact ((hint I J).const_mul (W I)).mul_const (S J) |>.congr fun x _ ↦ by ring
            · refine (intervalIntegral_sum_fin fun I ↦ ?_).symm
              refine intervalIntegrable_sum_fin fun J ↦ ?_
              exact ((hint I J).const_mul (W I)).mul_const (S J) |>.congr fun x _ ↦ by ring
      _ = ∫ x in (0 : ℝ)..L, deriv (feStressField N W) x * deriv (feStressField N S) x := by
            refine intervalIntegral.integral_congr fun x _ ↦ ?_
            rw [deriv_feStressField (fun I ↦ (hN I).differentiable one_ne_zero),
              deriv_feStressField (fun I ↦ (hN I).differentiable one_ne_zero),
              feStressDerivField_apply, feStressDerivField_apply, Finset.sum_mul_sum]
  have hint_m : IntervalIntegrable
      (fun x ↦
        feStressField N W x * ρ *
          (tangentCompliance1D a b (feStressField N S x) * feStressField N ddS x)) volume 0 L :=
    (((hW_cont.mul continuous_const).mul
      (((continuous_tangentCompliance1D ha0 hb).comp hσ_cont).mul hddσ_cont)).intervalIntegrable
        0 L)
  have hint_v : IntervalIntegrable
      (fun x ↦
        feStressField N W x * ρ *
          (secondCompliance1D a b (feStressField N S x) * (feStressField N dS x) ^ 2))
      volume 0 L :=
    ((((hW_cont.mul continuous_const).mul
      (((continuous_secondCompliance1D ha hb).comp hσ_cont).mul
        (hdσ_cont.pow 2))).intervalIntegrable 0 L))
  have hsum_split :
      ∑ I : Fin n, W I * feSemidiscreteResidual L ρ a b N S dS ddS I =
        (∑ I : Fin n, W I * (feStateMassMatrix L ρ a b N S *ᵥ ddS) I) +
          (∑ I : Fin n, W I * feQuadVelocityForce L ρ a b N S dS I) +
          (∑ I : Fin n, W I * (feStiffnessMatrix L N *ᵥ S) I) := by
    simp only [feSemidiscreteResidual, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hsum_split, hmass_term, hvel_term, hstiff_term, stressWeakResidual_apply,
    ← intervalIntegral.integral_add hint_m hint_v]
  congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

end SemidiscreteFEM

/-! ### 2. HHT-$\alpha$ Time Integration and Consistent Tangent Matrix -/

section HHTConsistentTangent

/-- Newmark parameter `β = (1 - α)^2 / 4` for HHT-`α` integration. -/
noncomputable def newmarkBeta (α : ℝ) : ℝ := (1 - α) ^ 2 / 4

/-- Newmark parameter `γ = 1 / 2 - α` for HHT-`α` integration. -/
noncomputable def newmarkGamma (α : ℝ) : ℝ := (1 / 2 : ℝ) - α

@[simp, grind =]
theorem newmarkBeta_apply (α : ℝ) : newmarkBeta α = (1 - α) ^ 2 / 4 := by rfl

@[simp, grind =]
theorem newmarkGamma_apply (α : ℝ) : newmarkGamma α = (1 / 2 : ℝ) - α := by rfl

/-- Strict positivity `0 < newmarkBeta α` for all `α ∈ [-1 / 3, 0]`. -/
theorem newmarkBeta_pos {α : ℝ} (hα : α ∈ Set.Icc (-1 / 3 : ℝ) 0) : 0 < newmarkBeta α := by
  rw [newmarkBeta_apply]
  have h1 : 0 < 1 - α := by linarith [hα.2]
  positivity

/-- Lower bound `1 / 2 ≤ newmarkGamma α` for all `α ∈ [-1 / 3, 0]`. -/
theorem newmarkGamma_ge_half {α : ℝ} (hα : α ∈ Set.Icc (-1 / 3 : ℝ) 0) :
    (1 / 2 : ℝ) ≤ newmarkGamma α := by
  rw [newmarkGamma_apply]
  linarith [hα.2]

/-- Newmark nodal stress update
`Σ_{n+1} = S_n + Δt dS_n + (Δt^2 / 2) * ((1 - 2β) ddS_n + 2β ddS_{n+1})`. -/
noncomputable def newmarkStressUpdate {n : ℕ} (dt α : ℝ)
    (S_n dS_n ddS_n ddS_np1 : Fin n → ℝ) : Fin n → ℝ :=
  S_n + dt • dS_n +
    (dt ^ 2 / 2) • ((1 - 2 * newmarkBeta α) • ddS_n + (2 * newmarkBeta α) • ddS_np1)

/-- Newmark nodal stress-rate update
`dS_{n+1} = dS_n + Δt * ((1 - γ) ddS_n + γ ddS_{n+1})`. -/
noncomputable def newmarkRateUpdate {n : ℕ} (dt α : ℝ)
    (dS_n ddS_n ddS_np1 : Fin n → ℝ) : Fin n → ℝ :=
  dS_n + dt • ((1 - newmarkGamma α) • ddS_n + newmarkGamma α • ddS_np1)

/-- Nodal acceleration expressed in terms of `Σ_{n+1}` via inversion of the Newmark predictor. -/
noncomputable def newmarkAccelFromStress {n : ℕ} (dt α : ℝ)
    (S_n dS_n ddS_n S_np1 : Fin n → ℝ) : Fin n → ℝ :=
  (1 / (newmarkBeta α * dt ^ 2)) • (S_np1 - S_n - dt • dS_n) -
    ((1 - 2 * newmarkBeta α) / (2 * newmarkBeta α)) • ddS_n

/-- Nodal stress rate expressed in terms of `Σ_{n+1}` via the Newmark predictor relations. -/
noncomputable def newmarkRateFromStress {n : ℕ} (dt α : ℝ)
    (S_n dS_n ddS_n S_np1 : Fin n → ℝ) : Fin n → ℝ :=
  (newmarkGamma α / (newmarkBeta α * dt)) • (S_np1 - S_n) +
    (1 - newmarkGamma α / newmarkBeta α) • dS_n +
    (dt * (1 - newmarkGamma α / (2 * newmarkBeta α))) • ddS_n

/-- Sensitivity scalar `∂(ddS_{n+1}) / ∂(Σ_{n+1}) = 1 / (β Δt^2)`. -/
noncomputable def newmarkAccelSensitivity (dt α : ℝ) : ℝ := 1 / (newmarkBeta α * dt ^ 2)

/-- Sensitivity scalar `∂(dS_{n+1}) / ∂(Σ_{n+1}) = γ / (β Δt)`. -/
noncomputable def newmarkRateSensitivity (dt α : ℝ) : ℝ := newmarkGamma α / (newmarkBeta α * dt)

/-- Exact Newmark stress-predictor inversion identity for `α ∈ [-1 / 3, 0]` and `dt ≠ 0`. -/
theorem newmarkStressUpdate_accelFromStress {n : ℕ} {dt α : ℝ}
    (hα : α ∈ Set.Icc (-1 / 3 : ℝ) 0) (hdt : dt ≠ 0)
    (S_n dS_n ddS_n S_np1 : Fin n → ℝ) :
    newmarkStressUpdate dt α S_n dS_n ddS_n
        (newmarkAccelFromStress dt α S_n dS_n ddS_n S_np1) = S_np1 := by
  have hβ : newmarkBeta α ≠ 0 := (newmarkBeta_pos hα).ne'
  ext I
  simp only [newmarkStressUpdate, newmarkAccelFromStress, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  field_simp [hβ, hdt]
  ring

/-- Exact Newmark stress-rate predictor identity when `ddS_{n+1}` is eliminated in favor of
`Σ_{n+1}` for `α ∈ [-1 / 3, 0]` and `dt ≠ 0`. -/
theorem newmarkRateUpdate_accelFromStress {n : ℕ} {dt α : ℝ}
    (hα : α ∈ Set.Icc (-1 / 3 : ℝ) 0) (hdt : dt ≠ 0)
    (S_n dS_n ddS_n S_np1 : Fin n → ℝ) :
    newmarkRateUpdate dt α dS_n ddS_n
        (newmarkAccelFromStress dt α S_n dS_n ddS_n S_np1) =
      newmarkRateFromStress dt α S_n dS_n ddS_n S_np1 := by
  have hβ : newmarkBeta α ≠ 0 := (newmarkBeta_pos hα).ne'
  ext I
  simp only [newmarkRateUpdate, newmarkAccelFromStress, newmarkRateFromStress, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hβ, hdt]
  ring

/-- Total nonlinear inertial force vector
`F^{inrt}(S, dS, ddS) = M(S) ddS + F_{nl}^{vel}(S, dS)`. -/
noncomputable def feInertialForce {n : ℕ} (L ρ a b : ℝ) (N : Fin n → ℝ → ℝ)
    (S dS ddS : Fin n → ℝ) : Fin n → ℝ :=
  feStateMassMatrix L ρ a b N S *ᵥ ddS + feQuadVelocityForce L ρ a b N S dS

/-- Second-order consistent HHT-`α` discrete residual vector at step `n + 1`:
`F^{inrt}(Σ_{n+1}, dS_{n+1}, ddS_{n+1}) + (1 + α) K Σ_{n+1} - α K S_n`. -/
noncomputable def hhtResidual {n : ℕ} (L ρ a b α : ℝ) (N : Fin n → ℝ → ℝ)
    (S_n S_np1 dS_np1 ddS_np1 : Fin n → ℝ) : Fin n → ℝ :=
  feInertialForce L ρ a b N S_np1 dS_np1 ddS_np1 +
    (1 + α) • (feStiffnessMatrix L N *ᵥ S_np1) -
    α • (feStiffnessMatrix L N *ᵥ S_n)

/-- Nonlinear convective velocity stiffness matrix
`C_{nl,IJ}(S, dS) = ∫ x in 0..L, 2 ρ f''(σ^h(x)) dσ^h(x) N_I(x) N_J(x)`. -/
noncomputable def feNonlinearVelocityMatrix {n : ℕ} (L ρ a b : ℝ) (N : Fin n → ℝ → ℝ)
    (S dS : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun I J ↦
    ∫ x in (0 : ℝ)..L,
      2 * ρ * secondCompliance1D a b (feStressField N S x) * feStressField N dS x * N I x * N J x

/-- Nonlinear geometric stiffness matrix
`K_{geo,IJ}(S, dS, ddS) = ∫ x in 0..L, ρ (f''(σ^h) ddσ^h + f'''(σ^h) (dσ^h)^2) N_I N_J`
arising from the stress-state derivative of `F^{inrt}(S, dS, ddS)` in the smooth `a = 2` regime. -/
noncomputable def feNonlinearGeometricMatrix {n : ℕ} (L ρ b : ℝ) (N : Fin n → ℝ → ℝ)
    (S dS ddS : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun I J ↦
    ∫ x in (0 : ℝ)..L,
      ρ * (secondCompliance1D 2 b (feStressField N S x) * feStressField N ddS x +
        thirdComplianceSmooth b (feStressField N S x) * (feStressField N dS x) ^ 2) *
        N I x * N J x

/-- Consistent Newton--Raphson tangent stiffness matrix
`S_{tan} = (1 / (β Δt^2)) M + (γ / (β Δt)) C_{nl} + (1 + α) K + K_{geo}`. -/
noncomputable def hhtConsistentTangent {n : ℕ} (α dt : ℝ)
    (M_mat C_nl K_mat K_geo : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  newmarkAccelSensitivity dt α • M_mat +
    newmarkRateSensitivity dt α • C_nl +
    (1 + α) • K_mat +
    K_geo

/-- HHT-`α` residual viewed purely as a function of the unknown nodal stress vector `Σ_{n+1}` in
the smooth (`a = 2`) constitutive regime after eliminating `dS_{n+1}` and `ddS_{n+1}` via the
Newmark predictor formulas. -/
noncomputable def hhtStepResidual {n : ℕ} (L ρ b α dt : ℝ) (N : Fin n → ℝ → ℝ)
    (S_n dS_n ddS_n S : Fin n → ℝ) : Fin n → ℝ :=
  hhtResidual L ρ 2 b α N S_n S
    (newmarkRateFromStress dt α S_n dS_n ddS_n S)
    (newmarkAccelFromStress dt α S_n dS_n ddS_n S)

private lemma feInertialForce_apply_eq_integral {n : ℕ} {L ρ a b : ℝ} (hL : 0 ≤ L) (ha : 1 < a)
    (hb : 0 ≤ b) {N : Fin n → ℝ → ℝ} (hN : ∀ I : Fin n, ContinuousOn (N I) (Set.Icc 0 L))
    (S dS ddS : Fin n → ℝ) (I : Fin n) :
    feInertialForce L ρ a b N S dS ddS I =
      ∫ x in (0 : ℝ)..L,
        ρ * (tangentCompliance1D a b (feStressField N S x) * feStressField N ddS x +
          secondCompliance1D a b (feStressField N S x) * (feStressField N dS x) ^ 2) * N I x := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hσ_cont : ContinuousOn (feStressField N S) (Set.Icc 0 L) :=
    continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
  have hdσ_cont : ContinuousOn (feStressField N dS) (Set.Icc 0 L) :=
    continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
  have hddσ_cont : ContinuousOn (feStressField N ddS) (Set.Icc 0 L) :=
    continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
  have hf1_cont : ContinuousOn (fun x ↦ ρ * tangentCompliance1D a b (feStressField N S x))
      (Set.Icc 0 L) :=
    continuousOn_const.mul ((continuous_tangentCompliance1D ha0 hb).comp_continuousOn hσ_cont)
  have hf2_cont : ContinuousOn (fun x ↦ ρ * secondCompliance1D a b (feStressField N S x))
      (Set.Icc 0 L) :=
    continuousOn_const.mul ((continuous_secondCompliance1D ha hb).comp_continuousOn hσ_cont)
  have hint_J (J : Fin n) :
      IntervalIntegrable
        (fun x ↦ ρ * tangentCompliance1D a b (feStressField N S x) * N I x * N J x) volume 0 L :=
    ((hf1_cont.mul (hN I)).mul (hN J)).intervalIntegrable_of_Icc hL
  have hmass :
      (feStateMassMatrix L ρ a b N S *ᵥ ddS) I =
        ∫ x in (0 : ℝ)..L,
          ρ * tangentCompliance1D a b (feStressField N S x) * feStressField N ddS x * N I x := by
    calc
      (feStateMassMatrix L ρ a b N S *ᵥ ddS) I
        = ∑ J : Fin n,
            ∫ x in (0 : ℝ)..L,
              ρ * tangentCompliance1D a b (feStressField N S x) * N I x * (N J x * ddS J) := by
            simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun J _ ↦ ?_
            rw [feStateMassMatrix_apply, ← intervalIntegral.integral_mul_const]
            exact intervalIntegral.integral_congr fun x _ ↦ by ring
      _ = ∫ x in (0 : ℝ)..L,
            ∑ J : Fin n,
              ρ * tangentCompliance1D a b (feStressField N S x) * N I x * (N J x * ddS J) := by
            refine (intervalIntegral_sum_fin fun J ↦ ?_).symm
            exact ((hint_J J).mul_const (ddS J)).congr fun x _ ↦ by ring
      _ = ∫ x in (0 : ℝ)..L,
            ρ * tangentCompliance1D a b (feStressField N S x) * feStressField N ddS x * N I x := by
            refine intervalIntegral.integral_congr fun x _ ↦ ?_
            rw [← Finset.mul_sum, ← feStressField_apply]; ring
  have hint1 : IntervalIntegrable
      (fun x ↦
        ρ * tangentCompliance1D a b (feStressField N S x) * feStressField N ddS x * N I x)
      volume 0 L :=
    ((hf1_cont.mul hddσ_cont).mul (hN I)).intervalIntegrable_of_Icc hL
  have hint2 : IntervalIntegrable
      (fun x ↦
        ρ * secondCompliance1D a b (feStressField N S x) * (feStressField N dS x) ^ 2 * N I x)
      volume 0 L :=
    ((hf2_cont.mul (hdσ_cont.pow 2)).mul (hN I)).intervalIntegrable_of_Icc hL
  rw [feInertialForce, Pi.add_apply, hmass, feQuadVelocityForce_apply,
    ← intervalIntegral.integral_add hint1 hint2]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

private lemma hasFDerivAt_feStressField {n : ℕ} (N : Fin n → ℝ → ℝ) (x : ℝ)
    (S : Fin n → ℝ) :
    HasFDerivAt (fun S : Fin n → ℝ ↦ feStressField N S x)
      (∑ K : Fin n, N K x • (ContinuousLinearMap.proj K : (Fin n → ℝ) →L[ℝ] ℝ)) S := by
  have hd : ∀ K ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun S : Fin n → ℝ ↦ N K x * S K)
        (N K x • (ContinuousLinearMap.proj K : (Fin n → ℝ) →L[ℝ] ℝ)) S := fun K _ ↦
    ((ContinuousLinearMap.proj K : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt).const_mul (N K x)
  simpa only [feStressField_def] using HasFDerivAt.fun_sum hd

private lemma feStressField_sub {n : ℕ} (N : Fin n → ℝ → ℝ) (S₁ S₂ : Fin n → ℝ) (x : ℝ) :
    feStressField N (S₁ - S₂) x = feStressField N S₁ x - feStressField N S₂ x := by
  simp [feStressField_apply, mul_sub, Finset.sum_sub_distrib]

private lemma hasFDerivAt_newmarkAccelField {n : ℕ} (N : Fin n → ℝ → ℝ) (dt α : ℝ)
    (S_n dS_n ddS_n S₀ : Fin n → ℝ) (x : ℝ) :
    HasFDerivAt
      (fun S : Fin n → ℝ ↦ feStressField N (newmarkAccelFromStress dt α S_n dS_n ddS_n S) x)
      (newmarkAccelSensitivity dt α •
        ∑ K : Fin n, N K x • (ContinuousLinearMap.proj K : (Fin n → ℝ) →L[ℝ] ℝ)) S₀ := by
  have heq :
      (fun S : Fin n → ℝ ↦ feStressField N (newmarkAccelFromStress dt α S_n dS_n ddS_n S) x) =
        fun S : Fin n → ℝ ↦
          newmarkAccelSensitivity dt α *
            (feStressField N S x - feStressField N S_n x - dt * feStressField N dS_n x) -
            ((1 - 2 * newmarkBeta α) / (2 * newmarkBeta α)) * feStressField N ddS_n x := by
    ext S
    dsimp only [newmarkAccelFromStress, newmarkAccelSensitivity]
    rw [feStressField_sub, feStressField_smul, feStressField_sub, feStressField_sub,
      feStressField_smul, feStressField_smul]
  rw [heq]
  exact ((((hasFDerivAt_feStressField N x S₀).sub_const _).sub_const _).const_mul
    (newmarkAccelSensitivity dt α)).sub_const _

private lemma hasFDerivAt_newmarkRateField {n : ℕ} (N : Fin n → ℝ → ℝ) (dt α : ℝ)
    (S_n dS_n ddS_n S₀ : Fin n → ℝ) (x : ℝ) :
    HasFDerivAt
      (fun S : Fin n → ℝ ↦ feStressField N (newmarkRateFromStress dt α S_n dS_n ddS_n S) x)
      (newmarkRateSensitivity dt α •
        ∑ K : Fin n, N K x • (ContinuousLinearMap.proj K : (Fin n → ℝ) →L[ℝ] ℝ)) S₀ := by
  have heq :
      (fun S : Fin n → ℝ ↦ feStressField N (newmarkRateFromStress dt α S_n dS_n ddS_n S) x) =
        fun S : Fin n → ℝ ↦
          newmarkRateSensitivity dt α * (feStressField N S x - feStressField N S_n x) +
            (1 - newmarkGamma α / newmarkBeta α) * feStressField N dS_n x +
            dt * (1 - newmarkGamma α / (2 * newmarkBeta α)) * feStressField N ddS_n x := by
    ext S
    dsimp only [newmarkRateFromStress, newmarkRateSensitivity]
    rw [feStressField_add, feStressField_add, feStressField_smul, feStressField_sub,
      feStressField_smul, feStressField_smul]
  rw [heq]
  exact ((((hasFDerivAt_feStressField N x S₀).sub_const _).const_mul
    (newmarkRateSensitivity dt α)).add_const _).add_const _

private lemma abs_secondCompliance1D_two_le {b : ℝ} (hb : 0 ≤ b) (σ : ℝ) :
    |secondCompliance1D 2 b σ| ≤ (3 / 2 : ℝ) * b := by
  have hq : 1 ≤ 1 + b ^ 2 * σ ^ 2 := by nlinarith [sq_nonneg b, sq_nonneg σ]
  have hq_pos : 0 < 1 + b ^ 2 * σ ^ 2 := by positivity
  have hrpow_le : (1 + b ^ 2 * σ ^ 2) ^ (-(5 / 2 : ℝ)) ≤ (1 + b ^ 2 * σ ^ 2)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
  have h2bσ : 2 * (b * |σ|) ≤ 1 + b ^ 2 * σ ^ 2 := by
    have : 0 ≤ (1 - b * |σ|) ^ 2 := sq_nonneg _
    have hsq : (b * |σ|) ^ 2 = b ^ 2 * σ ^ 2 := by rw [mul_pow, sq_abs]
    linarith
  rw [secondCompliance1D_two_eq hb σ, abs_mul, abs_mul, abs_mul,
    show |(-3 : ℝ)| = 3 by norm_num, abs_of_nonneg (sq_nonneg b),
    abs_of_pos (Real.rpow_pos_of_pos hq_pos _)]
  calc
    3 * b ^ 2 * |σ| * (1 + b ^ 2 * σ ^ 2) ^ (-(5 / 2 : ℝ))
      = (3 / 2 : ℝ) * b * (2 * (b * |σ|)) * (1 + b ^ 2 * σ ^ 2) ^ (-(5 / 2 : ℝ)) := by ring
    _ ≤ (3 / 2 : ℝ) * b * (1 + b ^ 2 * σ ^ 2) * (1 + b ^ 2 * σ ^ 2)⁻¹ := by
        gcongr
    _ = (3 / 2 : ℝ) * b := by
        rw [mul_assoc, mul_inv_cancel₀ hq_pos.ne', mul_one]

private lemma abs_thirdComplianceSmooth_le (b σ : ℝ) :
    |thirdComplianceSmooth b σ| ≤ 12 * b ^ 2 := by
  have hq : 1 ≤ 1 + b ^ 2 * σ ^ 2 := by nlinarith [sq_nonneg b, sq_nonneg σ]
  have hq_pos : 0 < 1 + b ^ 2 * σ ^ 2 := by positivity
  have hrpow_le : (1 + b ^ 2 * σ ^ 2) ^ (-(7 / 2 : ℝ)) ≤ (1 + b ^ 2 * σ ^ 2)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
  have hnum_le : |4 * b ^ 2 * σ ^ 2 - 1| ≤ 4 * (1 + b ^ 2 * σ ^ 2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg b, sq_nonneg σ]
  rw [thirdComplianceSmooth_apply, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * b ^ 2),
    abs_of_pos (Real.rpow_pos_of_pos hq_pos _)]
  calc
    3 * b ^ 2 * |4 * b ^ 2 * σ ^ 2 - 1| * (1 + b ^ 2 * σ ^ 2) ^ (-(7 / 2 : ℝ))
      ≤ 3 * b ^ 2 * (4 * (1 + b ^ 2 * σ ^ 2)) * (1 + b ^ 2 * σ ^ 2)⁻¹ := by
        gcongr
    _ = 12 * b ^ 2 := by
        have h1 : 3 * b ^ 2 * (4 * (1 + b ^ 2 * σ ^ 2)) * (1 + b ^ 2 * σ ^ 2)⁻¹ =
            12 * b ^ 2 * ((1 + b ^ 2 * σ ^ 2) * (1 + b ^ 2 * σ ^ 2)⁻¹) := by ring
        rw [h1, mul_inv_cancel₀ hq_pos.ne', mul_one]

private lemma hasFDerivAt_feInertialForce_entry {n : ℕ} {L ρ b α dt : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b)
    {N : Fin n → ℝ → ℝ} (hN : ∀ I : Fin n, ContinuousOn (N I) (Set.Icc 0 L))
    (S_n dS_n ddS_n S₀ : Fin n → ℝ) (I : Fin n) :
    HasFDerivAt
      (fun S : Fin n → ℝ ↦
        feInertialForce L ρ 2 b N S
          (newmarkRateFromStress dt α S_n dS_n ddS_n S)
          (newmarkAccelFromStress dt α S_n dS_n ddS_n S) I)
      ((ContinuousLinearMap.proj I : (Fin n → ℝ) →L[ℝ] ℝ).comp
        (newmarkAccelSensitivity dt α • feStateMassMatrix L ρ 2 b N S₀ +
          newmarkRateSensitivity dt α •
            feNonlinearVelocityMatrix L ρ 2 b N S₀
              (newmarkRateFromStress dt α S_n dS_n ddS_n S₀) +
          feNonlinearGeometricMatrix L ρ b N S₀
            (newmarkRateFromStress dt α S_n dS_n ddS_n S₀)
            (newmarkAccelFromStress dt α S_n dS_n ddS_n S₀)).mulVecLin.toContinuousLinearMap)
      S₀ := by
  have ha0 : (0 : ℝ) < 2 := by norm_num
  have ha1 : (1 : ℝ) < 2 := by norm_num
  let dS_map : (Fin n → ℝ) → Fin n → ℝ := newmarkRateFromStress dt α S_n dS_n ddS_n
  let ddS_map : (Fin n → ℝ) → Fin n → ℝ := newmarkAccelFromStress dt α S_n dS_n ddS_n
  let φ : (Fin n → ℝ) → ℝ → ℝ := fun S x ↦
    ρ * (tangentCompliance1D 2 b (feStressField N S x) * feStressField N (ddS_map S) x +
      secondCompliance1D 2 b (feStressField N S x) * (feStressField N (dS_map S) x) ^ 2) * N I x
  let gradField : ℝ → (Fin n → ℝ) →L[ℝ] ℝ := fun x ↦
    ∑ K : Fin n, N K x • (ContinuousLinearMap.proj K : (Fin n → ℝ) →L[ℝ] ℝ)
  let φ' : (Fin n → ℝ) → ℝ → (Fin n → ℝ) →L[ℝ] ℝ := fun S x ↦
    (ρ * N I x *
      (secondCompliance1D 2 b (feStressField N S x) * feStressField N (ddS_map S) x +
        tangentCompliance1D 2 b (feStressField N S x) * newmarkAccelSensitivity dt α +
        thirdComplianceSmooth b (feStressField N S x) * (feStressField N (dS_map S) x) ^ 2 +
        secondCompliance1D 2 b (feStressField N S x) *
          (2 * feStressField N (dS_map S) x * newmarkRateSensitivity dt α))) • gradField x
  have h_eq_int :
      (fun S : Fin n → ℝ ↦
        feInertialForce L ρ 2 b N S (dS_map S) (ddS_map S) I) =
      fun S ↦ ∫ x in (0 : ℝ)..L, φ S x :=
    funext fun S ↦ feInertialForce_apply_eq_integral hL ha1 hb hN S (dS_map S) (ddS_map S) I
  rw [h_eq_int]
  have hN_sum_cont : ContinuousOn (fun x ↦ ∑ K : Fin n, |N K x|) (Set.Icc 0 L) :=
    continuousOn_sum_fin fun K ↦ (hN K).abs
  let M_N : ℝ := sSup ((fun x ↦ ∑ K : Fin n, |N K x|) '' Set.Icc 0 L) + 1
  have hM_N_le : ∀ x ∈ Set.Icc 0 L, ∑ K : Fin n, |N K x| ≤ M_N := by
    intro x hx
    have hbdd : BddAbove ((fun y ↦ ∑ K : Fin n, |N K y|) '' Set.Icc 0 L) :=
      ((isCompact_Icc (a := (0 : ℝ)) (b := L)).image_of_continuousOn hN_sum_cont).bddAbove
    linarith [le_csSup hbdd (Set.mem_image_of_mem _ hx)]
  have hM_N_nonneg : 0 ≤ M_N :=
    (Finset.sum_nonneg fun K _ ↦ abs_nonneg (N K 0)).trans (hM_N_le 0 ⟨le_rfl, hL⟩)
  let C_dd : ℝ :=
    M_N * (|newmarkAccelSensitivity dt α| * (‖S₀‖ + 1 + ‖S_n‖ + |dt| * ‖dS_n‖) +
      |(1 - 2 * newmarkBeta α) / (2 * newmarkBeta α)| * ‖ddS_n‖)
  let C_d : ℝ :=
    M_N * (|newmarkRateSensitivity dt α| * (‖S₀‖ + 1 + ‖S_n‖) +
      |1 - newmarkGamma α / newmarkBeta α| * ‖dS_n‖ +
      |dt * (1 - newmarkGamma α / (2 * newmarkBeta α))| * ‖ddS_n‖)
  have hfield_le (W : Fin n → ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
      |feStressField N W x| ≤ M_N * ‖W‖ := by
    rw [feStressField_apply]
    calc
      |∑ K : Fin n, N K x * W K| ≤ ∑ K : Fin n, |N K x * W K| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ K : Fin n, |N K x| * ‖W‖ := by
          refine Finset.sum_le_sum fun K _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm W K) (abs_nonneg _)
      _ = (∑ K : Fin n, |N K x|) * ‖W‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ M_N * ‖W‖ := mul_le_mul_of_nonneg_right (hM_N_le x hx) (norm_nonneg W)
  have hS_ball_le {S : Fin n → ℝ} (hS : S ∈ Metric.ball S₀ 1) : ‖S‖ ≤ ‖S₀‖ + 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hS
    linarith [norm_sub_norm_le S S₀]
  have hdd_le {S : Fin n → ℝ} (hS : S ∈ Metric.ball S₀ 1) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
      |feStressField N (ddS_map S) x| ≤ C_dd := by
    have hS1 := hS_ball_le hS
    have h1 : ‖ddS_map S‖ ≤
        |newmarkAccelSensitivity dt α| * (‖S₀‖ + 1 + ‖S_n‖ + |dt| * ‖dS_n‖) +
          |(1 - 2 * newmarkBeta α) / (2 * newmarkBeta α)| * ‖ddS_n‖ := by
      dsimp only [ddS_map, newmarkAccelFromStress, newmarkAccelSensitivity]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hsub1 : ‖S - S_n - dt • dS_n‖ ≤ ‖S - S_n‖ + ‖dt • dS_n‖ := norm_sub_le _ _
        have hsub2 : ‖S - S_n‖ ≤ ‖S‖ + ‖S_n‖ := norm_sub_le _ _
        rw [norm_smul, Real.norm_eq_abs] at hsub1
        linarith
      · rw [norm_smul, Real.norm_eq_abs]
    exact (hfield_le (ddS_map S) hx).trans (mul_le_mul_of_nonneg_left h1 hM_N_nonneg)
  have hd_le {S : Fin n → ℝ} (hS : S ∈ Metric.ball S₀ 1) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
      |feStressField N (dS_map S) x| ≤ C_d := by
    have hS1 := hS_ball_le hS
    have h1 : ‖dS_map S‖ ≤
        |newmarkRateSensitivity dt α| * (‖S₀‖ + 1 + ‖S_n‖) +
          |1 - newmarkGamma α / newmarkBeta α| * ‖dS_n‖ +
          |dt * (1 - newmarkGamma α / (2 * newmarkBeta α))| * ‖ddS_n‖ := by
      dsimp only [dS_map, newmarkRateFromStress, newmarkRateSensitivity]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le S S_n).trans (by linarith)) (abs_nonneg _)
      · rw [norm_smul, Real.norm_eq_abs]
      · rw [norm_smul, Real.norm_eq_abs]
    exact (hfield_le (dS_map S) hx).trans (mul_le_mul_of_nonneg_left h1 hM_N_nonneg)
  let K_coef : ℝ :=
    |ρ| * ((3 / 2 : ℝ) * b * C_dd + 1 * |newmarkAccelSensitivity dt α| +
      12 * b ^ 2 * C_d ^ 2 + (3 / 2 : ℝ) * b * (2 * C_d * |newmarkRateSensitivity dt α|))
  let bound : ℝ → ℝ := fun x ↦ K_coef * |N I x| * ∑ K : Fin n, |N K x|
  have h_uIoc_sub : uIoc 0 L ⊆ Set.Icc 0 L := by
    rw [uIoc_of_le hL]
    exact Set.Ioc_subset_Icc_self
  have hφ_meas : ∀ᶠ S in nhds S₀, AEStronglyMeasurable (φ S) (volume.restrict (uIoc 0 L)) :=
    Filter.Eventually.of_forall fun S ↦ by
      have hσc : ContinuousOn (feStressField N S) (Set.Icc 0 L) :=
        continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
      have hdc : ContinuousOn (feStressField N (dS_map S)) (Set.Icc 0 L) :=
        continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
      have hddc : ContinuousOn (feStressField N (ddS_map S)) (Set.Icc 0 L) :=
        continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
      have hc : ContinuousOn (φ S) (Set.Icc 0 L) :=
        (continuousOn_const.mul
          ((((continuous_tangentCompliance1D ha0 hb).comp_continuousOn hσc).mul hddc).add
            (((continuous_secondCompliance1D ha1 hb).comp_continuousOn hσc).mul
              (hdc.pow 2)))).mul (hN I)
      exact (hc.mono h_uIoc_sub).aestronglyMeasurable measurableSet_uIoc
  have hφ_int : IntervalIntegrable (φ S₀) volume 0 L := by
    have hσc : ContinuousOn (feStressField N S₀) (Set.Icc 0 L) :=
      continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
    have hdc : ContinuousOn (feStressField N (dS_map S₀)) (Set.Icc 0 L) :=
      continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
    have hddc : ContinuousOn (feStressField N (ddS_map S₀)) (Set.Icc 0 L) :=
      continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
    exact ((continuousOn_const.mul
      ((((continuous_tangentCompliance1D ha0 hb).comp_continuousOn hσc).mul hddc).add
        (((continuous_secondCompliance1D ha1 hb).comp_continuousOn hσc).mul
          (hdc.pow 2)))).mul (hN I)).intervalIntegrable_of_Icc hL
  have hφ'_int : IntervalIntegrable (φ' S₀) volume 0 L := by
    have hσc : ContinuousOn (feStressField N S₀) (Set.Icc 0 L) :=
      continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
    have hdc : ContinuousOn (feStressField N (dS_map S₀)) (Set.Icc 0 L) :=
      continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
    have hddc : ContinuousOn (feStressField N (ddS_map S₀)) (Set.Icc 0 L) :=
      continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
    have hcoef : ContinuousOn
        (fun x ↦
          ρ * N I x *
            (secondCompliance1D 2 b (feStressField N S₀ x) * feStressField N (ddS_map S₀) x +
              tangentCompliance1D 2 b (feStressField N S₀ x) * newmarkAccelSensitivity dt α +
              thirdComplianceSmooth b (feStressField N S₀ x) * (feStressField N (dS_map S₀) x) ^ 2 +
              secondCompliance1D 2 b (feStressField N S₀ x) *
                (2 * feStressField N (dS_map S₀) x * newmarkRateSensitivity dt α)))
        (Set.Icc 0 L) := by
      have hc1 : ContinuousOn
          (fun x ↦ secondCompliance1D 2 b (feStressField N S₀ x) * feStressField N (ddS_map S₀) x)
          (Set.Icc 0 L) :=
        ((continuous_secondCompliance1D ha1 hb).comp_continuousOn hσc).mul hddc
      have hc2 : ContinuousOn
          (fun x ↦ tangentCompliance1D 2 b (feStressField N S₀ x) * newmarkAccelSensitivity dt α)
          (Set.Icc 0 L) :=
        ((continuous_tangentCompliance1D ha0 hb).comp_continuousOn hσc).mul continuousOn_const
      have hc3 : ContinuousOn
          (fun x ↦
            thirdComplianceSmooth b (feStressField N S₀ x) * (feStressField N (dS_map S₀) x) ^ 2)
          (Set.Icc 0 L) :=
        ((continuous_thirdComplianceSmooth b).comp_continuousOn hσc).mul (hdc.pow 2)
      have hc4 : ContinuousOn
          (fun x ↦
            secondCompliance1D 2 b (feStressField N S₀ x) *
              (2 * feStressField N (dS_map S₀) x * newmarkRateSensitivity dt α))
          (Set.Icc 0 L) :=
        ((continuous_secondCompliance1D ha1 hb).comp_continuousOn hσc).mul
          ((continuousOn_const.mul hdc).mul continuousOn_const)
      exact (continuousOn_const.mul (hN I)).mul (((hc1.add hc2).add hc3).add hc4)
    have hg : ContinuousOn gradField (Set.Icc 0 L) :=
      continuousOn_sum_clm fun K ↦ (hN K).smul continuousOn_const
    exact (hcoef.smul hg).intervalIntegrable_of_Icc hL
  have hφ'_meas : AEStronglyMeasurable (φ' S₀) (volume.restrict (uIoc 0 L)) := by
    have h1 := hφ'_int.1.aestronglyMeasurable
    rwa [uIoc_of_le hL]
  have h_bound : ∀ᵐ x ∂volume, x ∈ uIoc 0 L → ∀ S ∈ Metric.ball S₀ 1, ‖φ' S x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x hx S hS ↦ ?_
    have hxIcc : x ∈ Set.Icc 0 L := h_uIoc_sub hx
    have hdd_x := hdd_le hS hxIcc
    have hd_x := hd_le hS hxIcc
    have hdd_nn : 0 ≤ C_dd := (abs_nonneg _).trans hdd_x
    have hd_nn : 0 ≤ C_d := (abs_nonneg _).trans hd_x
    have hf1_bd : |tangentCompliance1D 2 b (feStressField N S x)| ≤ 1 := by
      rw [abs_of_pos (tangentCompliance1D_pos ha0 hb _)]
      exact tangentCompliance1D_le_one ha0 hb _
    have hf2_bd := abs_secondCompliance1D_two_le hb (feStressField N S x)
    have hf3_bd := abs_thirdComplianceSmooth_le b (feStressField N S x)
    have hsum4 :
        |secondCompliance1D 2 b (feStressField N S x) * feStressField N (ddS_map S) x +
          tangentCompliance1D 2 b (feStressField N S x) * newmarkAccelSensitivity dt α +
          thirdComplianceSmooth b (feStressField N S x) * (feStressField N (dS_map S) x) ^ 2 +
          secondCompliance1D 2 b (feStressField N S x) *
            (2 * feStressField N (dS_map S) x * newmarkRateSensitivity dt α)| ≤
          (3 / 2 : ℝ) * b * C_dd + 1 * |newmarkAccelSensitivity dt α| +
            12 * b ^ 2 * C_d ^ 2 + (3 / 2 : ℝ) * b * (2 * C_d * |newmarkRateSensitivity dt α|) := by
      have ht1 : |secondCompliance1D 2 b (feStressField N S x) * feStressField N (ddS_map S) x| ≤
          (3 / 2 : ℝ) * b * C_dd := by
        rw [abs_mul]; exact mul_le_mul hf2_bd hdd_x (abs_nonneg _) (by positivity)
      have ht2 : |tangentCompliance1D 2 b (feStressField N S x) * newmarkAccelSensitivity dt α| ≤
          1 * |newmarkAccelSensitivity dt α| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hf1_bd (abs_nonneg _)
      have ht3 :
          |thirdComplianceSmooth b (feStressField N S x) * (feStressField N (dS_map S) x) ^ 2| ≤
            12 * b ^ 2 * C_d ^ 2 := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul hf3_bd (pow_le_pow_left₀ (abs_nonneg _) hd_x 2) (sq_nonneg _)
          (by positivity)
      have ht4 :
          |secondCompliance1D 2 b (feStressField N S x) *
              (2 * feStressField N (dS_map S) x * newmarkRateSensitivity dt α)| ≤
            (3 / 2 : ℝ) * b * (2 * C_d * |newmarkRateSensitivity dt α|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul hf2_bd
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_x (by norm_num)) (abs_nonneg _))
          (by positivity) (by positivity)
      linarith [abs_add_le
        (secondCompliance1D 2 b (feStressField N S x) * feStressField N (ddS_map S) x +
          tangentCompliance1D 2 b (feStressField N S x) * newmarkAccelSensitivity dt α +
          thirdComplianceSmooth b (feStressField N S x) * (feStressField N (dS_map S) x) ^ 2)
        (secondCompliance1D 2 b (feStressField N S x) *
          (2 * feStressField N (dS_map S) x * newmarkRateSensitivity dt α)),
        abs_add_le
          (secondCompliance1D 2 b (feStressField N S x) * feStressField N (ddS_map S) x +
            tangentCompliance1D 2 b (feStressField N S x) * newmarkAccelSensitivity dt α)
          (thirdComplianceSmooth b (feStressField N S x) * (feStressField N (dS_map S) x) ^ 2),
        abs_add_le
          (secondCompliance1D 2 b (feStressField N S x) * feStressField N (ddS_map S) x)
          (tangentCompliance1D 2 b (feStressField N S x) * newmarkAccelSensitivity dt α)]
    have hg_bd : ‖gradField x‖ ≤ ∑ K : Fin n, |N K x| := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun K _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul, ContinuousLinearMap.proj_apply]
      exact norm_le_pi_norm v K
    dsimp only [φ', bound]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul]
    have hK_nn : 0 ≤ K_coef := by dsimp only [K_coef]; positivity
    have h1 :
        |ρ| * |N I x| *
            |secondCompliance1D 2 b (feStressField N S x) * feStressField N (ddS_map S) x +
              tangentCompliance1D 2 b (feStressField N S x) * newmarkAccelSensitivity dt α +
              thirdComplianceSmooth b (feStressField N S x) * (feStressField N (dS_map S) x) ^ 2 +
              secondCompliance1D 2 b (feStressField N S x) *
                (2 * feStressField N (dS_map S) x * newmarkRateSensitivity dt α)| ≤
          K_coef * |N I x| := by
      calc
        |ρ| * |N I x| *
            |secondCompliance1D 2 b (feStressField N S x) * feStressField N (ddS_map S) x +
              tangentCompliance1D 2 b (feStressField N S x) * newmarkAccelSensitivity dt α +
              thirdComplianceSmooth b (feStressField N S x) * (feStressField N (dS_map S) x) ^ 2 +
              secondCompliance1D 2 b (feStressField N S x) *
                (2 * feStressField N (dS_map S) x * newmarkRateSensitivity dt α)|
          = |ρ| *
              |secondCompliance1D 2 b (feStressField N S x) * feStressField N (ddS_map S) x +
                tangentCompliance1D 2 b (feStressField N S x) * newmarkAccelSensitivity dt α +
                thirdComplianceSmooth b (feStressField N S x) * (feStressField N (dS_map S) x) ^ 2 +
                secondCompliance1D 2 b (feStressField N S x) *
                  (2 * feStressField N (dS_map S) x * newmarkRateSensitivity dt α)| *
              |N I x| := by ring
        _ ≤ K_coef * |N I x| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum4 (abs_nonneg ρ))
              (abs_nonneg _)
    exact mul_le_mul h1 hg_bd (norm_nonneg _) (mul_nonneg hK_nn (abs_nonneg _))
  have hbound_int : IntervalIntegrable bound volume 0 L :=
    ((continuousOn_const.mul (hN I).abs).mul hN_sum_cont).intervalIntegrable_of_Icc hL
  have hφ_diff : ∀ᵐ x ∂volume, x ∈ uIoc 0 L → ∀ S ∈ Metric.ball S₀ 1,
      HasFDerivAt (fun S' ↦ φ S' x) (φ' S x) S := by
    refine Filter.Eventually.of_forall fun x _ S _ ↦ ?_
    have hσ_fd := hasFDerivAt_feStressField N x S
    have hdd_fd := hasFDerivAt_newmarkAccelField N dt α S_n dS_n ddS_n S x
    have hd_fd := hasFDerivAt_newmarkRateField N dt α S_n dS_n ddS_n S x
    have hf1_fd := (hasDerivAt_tangentCompliance1D ha1 hb (feStressField N S x)).comp_hasFDerivAt
      S hσ_fd
    have hf2_fd := (hasDerivAt_secondCompliance1D_two hb (feStressField N S x)).comp_hasFDerivAt
      S hσ_fd
    have hdsq_fd := hd_fd.pow 2
    have hcomb := ((hf1_fd.mul hdd_fd).add (hf2_fd.mul hdsq_fd)).const_mul ρ |>.mul_const (N I x)
    refine hcomb.congr_fderiv ?_
    ext dS_inc
    simp only [φ', gradField, dS_map, ddS_map, Function.comp_apply, smul_apply, add_apply,
      sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul]
    ring
  have hInt := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds S₀ zero_lt_one) hφ_meas hφ_int hφ'_meas h_bound hbound_int hφ_diff
  refine hInt.congr_fderiv ?_
  ext dS_inc
  rw [ContinuousLinearMap.intervalIntegral_apply hφ'_int dS_inc]
  have hgrad_apply (x : ℝ) : gradField x dS_inc = feStressField N dS_inc x := by
    simp only [gradField, feStressField_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
  simp only [φ', smul_apply, smul_eq_mul, hgrad_apply]
  have hint_m : IntervalIntegrable
      (fun x ↦
        newmarkAccelSensitivity dt α *
          (ρ * tangentCompliance1D 2 b (feStressField N S₀ x) * feStressField N dS_inc x * N I x))
      volume 0 L := by
    have hσc : ContinuousOn (feStressField N S₀) (Set.Icc 0 L) :=
      continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
    have hδc : ContinuousOn (feStressField N dS_inc) (Set.Icc 0 L) :=
      continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
    exact (continuousOn_const.mul
      (((continuousOn_const.mul
        ((continuous_tangentCompliance1D ha0 hb).comp_continuousOn hσc)).mul hδc).mul
          (hN I))).intervalIntegrable_of_Icc hL
  have hint_c : IntervalIntegrable
      (fun x ↦
        newmarkRateSensitivity dt α *
          (2 * ρ * secondCompliance1D 2 b (feStressField N S₀ x) *
            feStressField N (dS_map S₀) x * feStressField N dS_inc x * N I x))
      volume 0 L := by
    have hσc : ContinuousOn (feStressField N S₀) (Set.Icc 0 L) :=
      continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
    have hdc : ContinuousOn (feStressField N (dS_map S₀)) (Set.Icc 0 L) :=
      continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
    have hδc : ContinuousOn (feStressField N dS_inc) (Set.Icc 0 L) :=
      continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
    exact (continuousOn_const.mul
      ((((continuousOn_const.mul
        ((continuous_secondCompliance1D ha1 hb).comp_continuousOn hσc)).mul hdc).mul hδc).mul
          (hN I))).intervalIntegrable_of_Icc hL
  have hint_g : IntervalIntegrable
      (fun x ↦
        ρ * (secondCompliance1D 2 b (feStressField N S₀ x) * feStressField N (ddS_map S₀) x +
          thirdComplianceSmooth b (feStressField N S₀ x) * (feStressField N (dS_map S₀) x) ^ 2) *
          feStressField N dS_inc x * N I x)
      volume 0 L := by
    have hσc : ContinuousOn (feStressField N S₀) (Set.Icc 0 L) :=
      continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
    have hdc : ContinuousOn (feStressField N (dS_map S₀)) (Set.Icc 0 L) :=
      continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
    have hddc : ContinuousOn (feStressField N (ddS_map S₀)) (Set.Icc 0 L) :=
      continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
    have hδc : ContinuousOn (feStressField N dS_inc) (Set.Icc 0 L) :=
      continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const
    exact (((continuousOn_const.mul
      ((((continuous_secondCompliance1D ha1 hb).comp_continuousOn hσc).mul hddc).add
        (((continuous_thirdComplianceSmooth b).comp_continuousOn hσc).mul (hdc.pow 2)))).mul
          hδc).mul (hN I)).intervalIntegrable_of_Icc hL
  have hsplit :
      (∫ x in (0 : ℝ)..L,
        ρ * N I x *
          (secondCompliance1D 2 b (feStressField N S₀ x) * feStressField N (ddS_map S₀) x +
            tangentCompliance1D 2 b (feStressField N S₀ x) * newmarkAccelSensitivity dt α +
            thirdComplianceSmooth b (feStressField N S₀ x) * (feStressField N (dS_map S₀) x) ^ 2 +
            secondCompliance1D 2 b (feStressField N S₀ x) *
              (2 * feStressField N (dS_map S₀) x * newmarkRateSensitivity dt α)) *
          feStressField N dS_inc x) =
        (∫ x in (0 : ℝ)..L,
          newmarkAccelSensitivity dt α *
            (ρ * tangentCompliance1D 2 b (feStressField N S₀ x) *
              feStressField N dS_inc x * N I x)) +
        (∫ x in (0 : ℝ)..L,
          newmarkRateSensitivity dt α *
            (2 * ρ * secondCompliance1D 2 b (feStressField N S₀ x) *
              feStressField N (dS_map S₀) x * feStressField N dS_inc x * N I x)) +
        (∫ x in (0 : ℝ)..L,
          ρ * (secondCompliance1D 2 b (feStressField N S₀ x) * feStressField N (ddS_map S₀) x +
            thirdComplianceSmooth b (feStressField N S₀ x) * (feStressField N (dS_map S₀) x) ^ 2) *
            feStressField N dS_inc x * N I x) := by
    rw [← intervalIntegral.integral_add hint_m hint_c,
      ← intervalIntegral.integral_add (hint_m.add hint_c) hint_g]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  have hmat_expand (A : Matrix (Fin n) (Fin n) ℝ)
      (f : ℝ → ℝ) (hf_cont : ContinuousOn f (Set.Icc 0 L))
      (hA : ∀ J, A I J = ∫ x in (0 : ℝ)..L, f x * N I x * N J x) :
      (A *ᵥ dS_inc) I = ∫ x in (0 : ℝ)..L, f x * feStressField N dS_inc x * N I x := by
    have hint_J (J : Fin n) : IntervalIntegrable (fun x ↦ f x * N I x * N J x) volume 0 L :=
      ((hf_cont.mul (hN I)).mul (hN J)).intervalIntegrable_of_Icc hL
    calc
      (A *ᵥ dS_inc) I = ∑ J : Fin n, ∫ x in (0 : ℝ)..L, f x * N I x * (N J x * dS_inc J) := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [hA J, ← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun x _ ↦ by ring
      _ = ∫ x in (0 : ℝ)..L, ∑ J : Fin n, f x * N I x * (N J x * dS_inc J) := by
        refine (intervalIntegral_sum_fin fun J ↦ ?_).symm
        exact ((hint_J J).mul_const (dS_inc J)).congr fun x _ ↦ by ring
      _ = ∫ x in (0 : ℝ)..L, f x * feStressField N dS_inc x * N I x := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [← Finset.mul_sum, ← feStressField_apply]; ring
  have hM_mul := hmat_expand (feStateMassMatrix L ρ 2 b N S₀)
    (fun x ↦ ρ * tangentCompliance1D 2 b (feStressField N S₀ x))
    (continuousOn_const.mul ((continuous_tangentCompliance1D ha0 hb).comp_continuousOn
      (continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const)))
    (fun J ↦ feStateMassMatrix_apply L ρ 2 b N S₀ I J)
  have hC_mul := hmat_expand (feNonlinearVelocityMatrix L ρ 2 b N S₀ (dS_map S₀))
    (fun x ↦ 2 * ρ * secondCompliance1D 2 b (feStressField N S₀ x) * feStressField N (dS_map S₀) x)
    ((continuousOn_const.mul ((continuous_secondCompliance1D ha1 hb).comp_continuousOn
      (continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const))).mul
        (continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const))
    (fun _ ↦ rfl)
  have hG_mul := hmat_expand (feNonlinearGeometricMatrix L ρ b N S₀ (dS_map S₀) (ddS_map S₀))
    (fun x ↦
      ρ * (secondCompliance1D 2 b (feStressField N S₀ x) * feStressField N (ddS_map S₀) x +
        thirdComplianceSmooth b (feStressField N S₀ x) * (feStressField N (dS_map S₀) x) ^ 2))
    (continuousOn_const.mul
      ((((continuous_secondCompliance1D ha1 hb).comp_continuousOn
          (continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const)).mul
            (continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const)).add
        (((continuous_thirdComplianceSmooth b).comp_continuousOn
          (continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const)).mul
            ((continuousOn_sum_fin fun K ↦ (hN K).mul continuousOn_const).pow 2))))
    (fun _ ↦ rfl)
  rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← hM_mul, ← hC_mul, ← hG_mul]
  dsimp only [dS_map, ddS_map]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.add_mulVec,
    Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **Exact Newton--Raphson consistent tangent stiffness theorem.**
In the smooth (`a = 2`) constitutive regime, for `0 ≤ L`, `0 ≤ b`, and continuous shape functions
`N I` on `[0, L]`, the HHT-`α` step residual `hhtStepResidual L ρ b α dt N S_n dS_n ddS_n` is
Fréchet differentiable at every nodal stress state `S : Fin n → ℝ`, with Jacobian given by
multiplication by the consistent tangent stiffness matrix
`S_{tan} = (1 / (β Δt^2)) M + (γ / (β Δt)) C_{nl} + (1 + α) K + K_{geo}`. -/
theorem hasFDerivAt_hhtStepResidual_smooth {n : ℕ} {L ρ b α dt : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b)
    {N : Fin n → ℝ → ℝ} (hN : ∀ I : Fin n, ContinuousOn (N I) (Set.Icc 0 L))
    (S_n dS_n ddS_n S : Fin n → ℝ) :
    HasFDerivAt (hhtStepResidual L ρ b α dt N S_n dS_n ddS_n)
      (hhtConsistentTangent α dt
        (feStateMassMatrix L ρ 2 b N S)
        (feNonlinearVelocityMatrix L ρ 2 b N S
          (newmarkRateFromStress dt α S_n dS_n ddS_n S))
        (feStiffnessMatrix L N)
        (feNonlinearGeometricMatrix L ρ b N S
          (newmarkRateFromStress dt α S_n dS_n ddS_n S)
          (newmarkAccelFromStress dt α S_n dS_n ddS_n S))).mulVecLin.toContinuousLinearMap
      S := by
  rw [hasFDerivAt_pi']
  intro I
  have h_inert := hasFDerivAt_feInertialForce_entry (L := L) (ρ := ρ) (α := α) (dt := dt)
    hL hb hN S_n dS_n ddS_n S I
  let K_clm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ((1 + α) • feStiffnessMatrix L N).mulVecLin.toContinuousLinearMap
  have h_stiff :
      HasFDerivAt
        (fun S' : Fin n → ℝ ↦
          ((1 + α) • (feStiffnessMatrix L N *ᵥ S') -
            α • (feStiffnessMatrix L N *ᵥ S_n)) I)
        ((ContinuousLinearMap.proj I : (Fin n → ℝ) →L[ℝ] ℝ).comp K_clm) S := by
    have hpi := (hasFDerivAt_pi'.mp (K_clm.hasFDerivAt (x := S))) I
    have hsmul := hpi.sub_const ((α • (feStiffnessMatrix L N *ᵥ S_n)) I)
    refine HasFDerivAt.congr_of_eventuallyEq (hsmul.congr_fderiv (by ext dS_inc; rfl)) ?_
    refine Filter.Eventually.of_forall fun S' ↦ ?_
    simp [K_clm, LinearMap.coe_toContinuousLinearMap']
  have hcomb := h_inert.add h_stiff
  have heq_fn :
      (fun S' : Fin n → ℝ ↦ hhtStepResidual L ρ b α dt N S_n dS_n ddS_n S' I) =
        fun S' : Fin n → ℝ ↦
          feInertialForce L ρ 2 b N S'
              (newmarkRateFromStress dt α S_n dS_n ddS_n S')
              (newmarkAccelFromStress dt α S_n dS_n ddS_n S') I +
            ((1 + α) • (feStiffnessMatrix L N *ᵥ S') -
              α • (feStiffnessMatrix L N *ᵥ S_n)) I := by
    ext S'
    simp only [hhtStepResidual, hhtResidual, Pi.add_apply, Pi.sub_apply]
    ring
  rw [heq_fn]
  refine HasFDerivAt.congr_of_eventuallyEq (hcomb.congr_fderiv ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  ext dS_inc
  simp only [K_clm, hhtConsistentTangent, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.add_mulVec,
    Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end HHTConsistentTangent

/-! ### 3. Compiling Counterexamples for Source Discrepancies -/

section SourceErrataWitnesses

/-- Literal HHT-`α` stiffness-shift truncation defect with `(1 - α) y''(t_k) + α y''(t_{k-1})`
weighting using Newmark parameters `β = (1 - α)^2 / 4` and `γ = 1 / 2 - α`. -/
noncomputable def paperSignHHTDefect (α dt : ℝ) (y : ℝ → ℝ) (t_n : ℝ) : ℝ :=
  let β := (1 - α) ^ 2 / 4
  let γ := (1 / 2 : ℝ) - α
  (y (t_n + dt) - 2 * y t_n + y (t_n - dt)) / dt ^ 2 -
    (β * ((1 - α) * deriv (deriv y) (t_n + dt) + α * deriv (deriv y) t_n) +
      ((1 / 2 : ℝ) - 2 * β + γ) *
        ((1 - α) * deriv (deriv y) t_n + α * deriv (deriv y) (t_n - dt)) +
      ((1 / 2 : ℝ) + β - γ) *
        ((1 - α) * deriv (deriv y) (t_n - dt) + α * deriv (deriv y) (t_n - 2 * dt)))

/-- **Counterexample to `(1 - α), +α` HHT-`α` stiffness weighting:** for the smooth cubic
trajectory `y(t) = t^3` and the benchmark damping parameter `α = -1 / 20` (`-0.05`), the
`(1 - α), +α` stiffness weighting produces a nonzero first-order truncation defect `-(3 / 5) * dt`
for every `dt > 0`, whereas the standard HHT-`α` weighting `(1 + α), -α` (`hhtTruncationDefect`)
vanishes identically on cubic trajectories (`abs_hhtTruncationDefect_benchmark_le` with
`M₄ = 0`). -/
theorem paperSignHHTDefect_cubic_counterexample {dt : ℝ} (hdt : 0 < dt) :
    paperSignHHTDefect (-1 / 20) dt (fun t : ℝ ↦ t ^ 3) 0 = -(3 / 5 : ℝ) * dt ∧
      paperSignHHTDefect (-1 / 20) dt (fun t : ℝ ↦ t ^ 3) 0 ≠ 0 ∧
      hhtTruncationDefect (-1 / 20) dt (fun t : ℝ ↦ t ^ 3) 0 = 0 := by
  have hd1 : deriv (fun t : ℝ ↦ t ^ 3) = fun t : ℝ ↦ 3 * t ^ 2 := by
    ext t
    simp
  have hd2 : deriv (deriv (fun t : ℝ ↦ t ^ 3)) = fun t : ℝ ↦ 6 * t := by
    rw [hd1]
    ext t
    have h := ((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).congr_deriv
      (show (3 : ℝ) * (↑2 * t ^ (2 - 1)) = 6 * t by ring)
    exact h.deriv
  have hval : paperSignHHTDefect (-1 / 20) dt (fun t : ℝ ↦ t ^ 3) 0 = -(3 / 5 : ℝ) * dt := by
    dsimp only [paperSignHHTDefect]
    rw [hd2]
    field_simp [hdt.ne']
    ring
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]
    exact mul_ne_zero (by norm_num) hdt.ne'
  · rw [hhtTruncationDefect_apply, hd2]
    field_simp [hdt.ne']
    ring

/-- **Counterexample to omitting density `ρ` in the strong-form body-force source term:** for mass
density `ρ = 2`, displacement `u(x, t) = (1 / 2) * x * t^2`, zero stress `σ(x, t) = 0`, and
specific body force `bForce(x, t) = x`, the 1D balance of linear momentum
`∂_x σ + ρ bForce = ρ ∂_{tt} u` holds identically on `ℝ × ℝ`, while the strong-form source term
`ρ ∂_{tt} ε - ∂_{xx} σ` equals `2 = ρ * ∂_x bForce ≠ ∂_x bForce = 1`. -/
theorem sourceTermScaling_counterexample :
    let u : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * p.1 * p.2 ^ 2
    let σ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let bForce : ℝ → ℝ → ℝ := fun x _ ↦ x
    SatisfiesMomentumBalance1D 2 u σ bForce ∧
      ∀ x t : ℝ,
        2 * deriv (deriv (fun s ↦ deriv (fun y ↦ u (y, s)) x)) t -
          deriv (deriv (fun y ↦ σ y t)) x = 2 ∧
        2 * deriv (fun y ↦ bForce y t) x = 2 ∧
        deriv (fun y ↦ bForce y t) x = 1 := by
  intro u σ bForce
  have hu_t (x : ℝ) : deriv (deriv (fun τ ↦ u (x, τ))) = fun _ ↦ x := by
    have hd1 : deriv (fun τ ↦ u (x, τ)) = fun τ ↦ x * τ := by
      ext τ
      have h := ((hasDerivAt_pow 2 τ).const_mul ((1 / 2 : ℝ) * x)).congr_deriv
        (show (1 / 2 : ℝ) * x * (↑2 * τ ^ (2 - 1)) = x * τ by ring)
      exact h.deriv
    rw [hd1]
    ext τ
    simp
  have hσ_x (t : ℝ) : deriv (fun y ↦ σ y t) = fun _ ↦ 0 :=
    funext fun y ↦ deriv_const y (0 : ℝ)
  have hb_x (t : ℝ) : deriv (fun y ↦ bForce y t) = fun _ ↦ 1 :=
    funext fun y ↦ deriv_id y
  constructor
  · refine satisfiesMomentumBalance1D_iff.mpr fun x t ↦ ?_
    have hσ0 : deriv (fun y ↦ σ y t) x = 0 := congrFun (hσ_x t) x
    have hut0 : deriv (deriv (fun τ ↦ u (x, τ))) t = x := congrFun (hu_t x) t
    rw [hσ0, hut0]
    dsimp only [bForce]
    ring
  · intro x t
    have hu_x (s : ℝ) : deriv (fun y ↦ u (y, s)) x = (1 / 2 : ℝ) * s ^ 2 := by
      have h := ((hasDerivAt_id' x).const_mul (1 / 2 : ℝ) |>.mul_const (s ^ 2)).congr_deriv
        (show (1 / 2 : ℝ) * 1 * s ^ 2 = (1 / 2 : ℝ) * s ^ 2 by ring)
      exact h.deriv
    have hu_xtt : deriv (deriv (fun s ↦ deriv (fun y ↦ u (y, s)) x)) t = 1 := by
      have hd1 : deriv (fun s ↦ deriv (fun y ↦ u (y, s)) x) = fun s ↦ s := by
        ext s
        rw [show (fun r ↦ deriv (fun y ↦ u (y, r)) x) = fun r ↦ (1 / 2 : ℝ) * r ^ 2 from
          funext hu_x]
        exact (((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).congr_deriv
          (show (1 / 2 : ℝ) * (↑2 * s ^ (2 - 1)) = s by ring)).deriv
      rw [hd1]
      exact deriv_id t
    have hσ_xx : deriv (deriv (fun y ↦ σ y t)) x = 0 := by
      rw [hσ_x t]
      exact deriv_const x (0 : ℝ)
    have hbx0 : deriv (fun y ↦ bForce y t) x = 1 := congrFun (hb_x t) x
    rw [hu_xtt, hσ_xx, hbx0]
    norm_num

end SourceErrataWitnesses

end Papers.arxiv_2601_04628

