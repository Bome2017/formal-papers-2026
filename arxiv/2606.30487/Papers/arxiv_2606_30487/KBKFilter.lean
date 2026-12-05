module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vaidya, "Discovering the
   Kalman-Bucy-Koopman Filter", arXiv:2606.30487v1, https://arxiv.org/abs/2606.30487. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30487.KoopmanSpectral
public import Papers.arxiv_2606_30487.LeastSquaresProjection
public import Papers.arxiv_2606_30487.MatrixRiccati
public import Papers.arxiv_2606_30487.MortensenHJ

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spectral Kalman–Bucy–Koopman Filter and Exact Value-Function Parameterization

Formalization of Section III Part 1 (lines 681–844) of Umesh Vaidya, *"Discovering the
Kalman-Bucy-Koopman Filter"* (`arXiv:2606.30487v1`):

* Principal Koopman eigenfunction PDE `IsKoopmanPrincipalEigOn` (`dΦ/dx f(x) = Λ Φ(x)`) and
  exact equivalence to `IsKoopmanGenEigenfunctionOn` in real diagonal form;
* Quadratic Koopman value function `quadValueFunction`, initial-condition matching
  `quadValueFunction_zero`, spatial gradient `hasGradientAt_quadValueFunction`, and pullback metric
  cancellation $J_\Phi(x) R_1(x)^{-1} J_\Phi(x)^\top = R$;
* Riccati–linear–scalar KBK system `IsKBKRiccatiSystemOn`, global existence and uniqueness on
  `[0, T]` (`S₀.PosDef`, `R.PosSemidef`, `Q.PosDef`), and **Theorem 2**
  (`quadValueFunction_isClassicalHJSol`, `quadValueFunction_isViscosityHJSol`,
  `exists_grad_linear_growth_quadValueFunction_add`, `theorem1_exists_exact_HJSol`).

## Main declarations

* `IsKoopmanPrincipalEigOn`, `isKoopmanPrincipalEigOn_diagonal_iff`: principal eigenfunction PDE
  and diagonal equivalence.
* `quadValueFunction`, `quadValueFunction_zero`, `hasGradientAt_quadValueFunction`,
  `jacobian_mul_koopmanMetricR1_inv_mul_transpose`: quadratic value function gradient and metric
  pullback cancellation.
* `IsKBKRiccatiSystemOn`, `existsUnique_kbkRiccatiSystem_Icc`, `quadValueFunction_isClassicalHJSol`,
  `quadValueFunction_isViscosityHJSol`, `exists_grad_linear_growth_quadValueFunction_add`,
  `theorem1_exists_exact_HJSol`: global KBK Riccati well-posedness and Theorem 2.

## Source correspondence

Corresponds to `NonlinearEstimation.tex`, Section III
(lines 681–740 and 805–844): Assumption 2 (`\label{assume_peig}`, Eq. (30)), Eqs. (32)–(35),
and Theorem 2 (`\label{theorem1}`, Eqs. (40)–(42)).

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2606_30487

section KBKRiccatiAndTheorem1

/-- Predicate asserting that `Φ` is differentiable on `Ω` and satisfies the principal Koopman
eigenfunction PDE `J_Φ(x) f(x) = Λ Φ(x)` for all `x ∈ Ω`. -/
def IsKoopmanPrincipalEigOn {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (Lam : Matrix (Fin n) (Fin n) ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x ∈ Ω, DifferentiableAt ℝ Φ x ∧ fderiv ℝ Φ x (f x) = matCLM Lam (Φ x)

/-- Definitional unfolding of `IsKoopmanPrincipalEigOn`. -/
theorem isKoopmanPrincipalEigOn_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (Lam : Matrix (Fin n) (Fin n) ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsKoopmanPrincipalEigOn f Ω Lam Φ =
      (∀ x ∈ Ω, DifferentiableAt ℝ Φ x ∧ fderiv ℝ Φ x (f x) = matCLM Lam (Φ x)) := rfl

@[simp, grind =]
theorem isKoopmanPrincipalEigOn_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {Lam : Matrix (Fin n) (Fin n) ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsKoopmanPrincipalEigOn f Ω Lam Φ ↔
      ∀ x ∈ Ω, DifferentiableAt ℝ Φ x ∧ fderiv ℝ Φ x (f x) = matCLM Lam (Φ x) := Iff.rfl

/-- Coordinate bridge: for diagonal `Matrix.diagonal lam`, `IsKoopmanPrincipalEigOn` is
equivalent to each component `(Φ ·).ofLp i` satisfying `IsKoopmanGenEigenfunctionOn f Ω (lam i)`. -/
theorem isKoopmanPrincipalEigOn_diagonal_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {lam : Fin n → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsKoopmanPrincipalEigOn f Ω (Matrix.diagonal lam) Φ ↔
      ∀ i : Fin n, IsKoopmanGenEigenfunctionOn f Ω (lam i) (fun x ↦ (Φ x).ofLp i) := by
  let proj : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap
  have hdiff_iff : ∀ x, DifferentiableAt ℝ Φ x ↔ ∀ i, DifferentiableAt ℝ (fun y ↦ (Φ y).ofLp i) x :=
    fun x ↦ by
      refine ⟨fun h i ↦ (proj i).differentiableAt.comp x h, fun h ↦ ?_⟩
      change DifferentiableAt ℝ (fun y ↦ WithLp.toLp 2 (fun i ↦ (Φ y).ofLp i)) x
      exact (PiLp.continuousLinearEquiv 2 ℝ _).symm.differentiableAt.comp x
        (differentiableAt_pi.mpr h)
  constructor
  · intro hΦ i x hx
    obtain ⟨hd, heq⟩ := hΦ x hx
    refine ⟨(hdiff_iff x).mp hd i, ?_⟩
    have hcomp : HasFDerivAt (fun y ↦ (Φ y).ofLp i) ((proj i).comp (fderiv ℝ Φ x)) x :=
      (proj i).hasFDerivAt.comp x hd.hasFDerivAt
    rw [koopmanGen_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) heq
    simpa [proj, matCLM_ofLp, Matrix.mulVec_diagonal] using hi
  · intro hΦ x hx
    have hdiff : DifferentiableAt ℝ Φ x :=
      (hdiff_iff x).mpr fun i ↦ (hΦ i x hx).1
    refine ⟨hdiff, ?_⟩
    ext i
    have hcomp : HasFDerivAt (fun y ↦ (Φ y).ofLp i) ((proj i).comp (fderiv ℝ Φ x)) x :=
      (proj i).hasFDerivAt.comp x hdiff.hasFDerivAt
    have hg := (hΦ i x hx).2
    rw [koopmanGen_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply] at hg
    simpa [proj, matCLM_ofLp, Matrix.mulVec_diagonal] using hg

/-- Quadratic Koopman value function (`\label{optimalcostKoopmanparamter}`, Eq. (40), line 809):
`V_Φ(x, t) = (1/2) ⟪Φ(x), P(t) Φ(x)⟫ + ⟪s(t), Φ(x)⟫ + r(t)`. -/
noncomputable def quadValueFunction {n d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (P : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d))
    (r : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ⟪Φ x, matCLM (P t) (Φ x)⟫_ℝ + ⟪s t, Φ x⟫_ℝ + r t

/-- Definitional unfolding of `quadValueFunction`. -/
theorem quadValueFunction_def {n d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (P : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d))
    (r : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    quadValueFunction Φ P s r x t =
      (1 / 2 : ℝ) * ⟪Φ x, matCLM (P t) (Φ x)⟫_ℝ + ⟪s t, Φ x⟫_ℝ + r t := rfl

/-- Exact initial-condition matching (`\label{boundarycondition_theorem}`, Eq. (42), line 819):
if `S₀.IsSymm`, `P 0 = S₀⁻¹`, `s 0 = -(matCLM S₀⁻¹ (Φ μ))`, and
`r 0 = (1/2) ⟪Φ μ, matCLM S₀⁻¹ (Φ μ)⟫`, then `V_Φ(x, 0) = mortensenInitialCost (Φ μ) S₀ (Φ x)`. -/
theorem quadValueFunction_zero {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin n)}
    {r : ℝ → ℝ}
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀_symm : S₀.IsSymm) (hS₀_unit : IsUnit S₀)
    (μ x : EuclideanSpace ℝ (Fin n))
    (hP0 : P 0 = S₀⁻¹)
    (hs0 : s 0 = -(matCLM S₀⁻¹ (Φ μ)))
    (hr0 : r 0 = (1 / 2 : ℝ) * ⟪Φ μ, matCLM S₀⁻¹ (Φ μ)⟫_ℝ) :
    quadValueFunction Φ P s r x 0 = mortensenInitialCost (Φ μ) S₀ (Φ x) := by
  have hS₀inv_symm : S₀⁻¹.IsSymm := by
    have _ : IsUnit S₀.det := (Matrix.isUnit_iff_isUnit_det S₀).mp hS₀_unit
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hS₀_symm.eq]
  have hadj : ⟪Φ μ, matCLM S₀⁻¹ (Φ x)⟫_ℝ = ⟪Φ x, matCLM S₀⁻¹ (Φ μ)⟫_ℝ := by
    conv_lhs => rw [← hS₀inv_symm.eq, ← matCLM_adjoint]
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hcomm : ⟪matCLM S₀⁻¹ (Φ μ), Φ x⟫_ℝ = ⟪Φ x, matCLM S₀⁻¹ (Φ μ)⟫_ℝ := real_inner_comm _ _
  rw [quadValueFunction_def, mortensenInitialCost_def, hP0, hs0, hr0]
  simp only [map_sub, inner_sub_left, inner_sub_right, inner_neg_left, hadj, hcomm]
  ring

/-- Spatial gradient of `quadValueFunction`: `∇_x V_Φ(x, t) = J_Φ(x)ᵀ (P(t) Φ(x) + s(t))`. -/
theorem hasGradientAt_quadValueFunction {n d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin d)} (r : ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hPt : (P t).IsSymm) (hΦ : DifferentiableAt ℝ Φ x) :
    HasGradientAt (fun z ↦ quadValueFunction Φ P s r z t)
      (matCLM (jacobianMatrix Φ x)ᵀ (matCLM (P t) (Φ x) + s t)) x := by
  have hquad : HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ⟪Φ z, matCLM (P t) (Φ z)⟫_ℝ)
      (matCLM (jacobianMatrix Φ x)ᵀ (matCLM (P t) (Φ x))) x := by
    have hc := hasGradientAt_comp_fderiv (hasGradientAt_half_quadratic hPt (Φ x)) hΦ.hasFDerivAt
    simpa only [← matCLM_jacobianMatrix Φ x, matCLM_adjoint] using hc
  have hlin : HasGradientAt (fun z ↦ ⟪s t, Φ z⟫_ℝ)
      (matCLM (jacobianMatrix Φ x)ᵀ (s t)) x := by
    have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪s t, y⟫_ℝ) (s t) (Φ x) := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (s t)).hasFDerivAt).congr_fderiv
        (by ext v; simp)
    have hc := hasGradientAt_comp_fderiv hg hΦ.hasFDerivAt
    simpa only [← matCLM_jacobianMatrix Φ x, matCLM_adjoint] using hc
  have hfd : HasFDerivAt (fun z ↦ quadValueFunction Φ P s r z t)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (matCLM (jacobianMatrix Φ x)ᵀ (matCLM (P t) (Φ x) + s t))) x := by
    have hsum := ((hquad.hasFDerivAt.fun_add hlin.hasFDerivAt).fun_add
      (hasFDerivAt_const (𝕜 := ℝ) (r t) x))
    refine hsum.congr_fderiv ?_
    simp only [map_add, add_zero]
  exact hasGradientAt_iff_hasFDerivAt.mpr hfd

/-- Key Koopman metric pullback cancellation identity:
`J_Φ(x) * R₁(x)⁻¹ * (J_Φ(x))ᵀ = R` whenever `R` and `J_Φ(x)` are invertible. -/
theorem jacobian_mul_koopmanMetricR1_inv_mul_transpose {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R)
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hJ : IsUnit (jacobianMatrix Φ x)) :
    jacobianMatrix Φ x * (koopmanMetricR1 R Φ x)⁻¹ * (jacobianMatrix Φ x)ᵀ = R := by
  have hdJ : IsUnit (jacobianMatrix Φ x).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  have hdJT : IsUnit (jacobianMatrix Φ x)ᵀ.det := by simpa [Matrix.det_transpose] using hdJ
  rw [koopmanMetricR1_inv hR hJ]
  calc jacobianMatrix Φ x * ((jacobianMatrix Φ x)⁻¹ * R * ((jacobianMatrix Φ x)ᵀ)⁻¹) *
        (jacobianMatrix Φ x)ᵀ
      = (jacobianMatrix Φ x * (jacobianMatrix Φ x)⁻¹) * R *
          (((jacobianMatrix Φ x)ᵀ)⁻¹ * (jacobianMatrix Φ x)ᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = 1 * R * 1 := by rw [Matrix.mul_nonsing_inv _ hdJ, Matrix.nonsing_inv_mul _ hdJT]
    _ = R := by simp

/-- **KBK Riccati–linear–scalar ODE system (`\label{estimator}`, Eq. (41), lines 812–816)** on
a time set `I`:
* `P'(t) = -Λᵀ P(t) - P(t) Λ - P(t) R P(t) + Cᵀ Q⁻¹ C`,
* `s'(t) = -(Λᵀ + P(t) R) s(t) - Cᵀ Q⁻¹ y(t)`,
* `r'(t) = -(1/2) ⟪s(t), R s(t)⟫ + (1/2) ⟪y(t), Q⁻¹ y(t)⟫`. -/
def IsKBKRiccatiSystemOn {d p : ℕ}
    (Lam R : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin d) ℝ) (y : ℝ → EuclideanSpace ℝ (Fin p))
    (P : ℝ → Matrix (Fin d) (Fin d) ℝ) (s : ℝ → EuclideanSpace ℝ (Fin d)) (r : ℝ → ℝ)
    (I : Set ℝ) : Prop :=
  IsMatrixRiccatiSolOn (fun _ ↦ -Lamᵀ) (fun _ ↦ Cᵀ * Q⁻¹ * C) (fun _ ↦ R) P I ∧
  (∀ t ∈ I, HasDerivWithinAt s
    (-(matCLM (Lamᵀ + P t * R) (s t)) - matCLM (Cᵀ * Q⁻¹) (y t)) I t) ∧
  (∀ t ∈ I, HasDerivWithinAt r
    (-(1 / 2 : ℝ) * ⟪s t, matCLM R (s t)⟫_ℝ +
      (1 / 2 : ℝ) * ⟪y t, matCLM Q⁻¹ (y t)⟫_ℝ) I t)

/-- Definitional unfolding of `IsKBKRiccatiSystemOn`. -/
theorem isKBKRiccatiSystemOn_def {d p : ℕ}
    (Lam R : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin d) ℝ) (y : ℝ → EuclideanSpace ℝ (Fin p))
    (P : ℝ → Matrix (Fin d) (Fin d) ℝ) (s : ℝ → EuclideanSpace ℝ (Fin d)) (r : ℝ → ℝ)
    (I : Set ℝ) :
    IsKBKRiccatiSystemOn Lam R Q C y P s r I =
      (IsMatrixRiccatiSolOn (fun _ ↦ -Lamᵀ) (fun _ ↦ Cᵀ * Q⁻¹ * C) (fun _ ↦ R) P I ∧
       (∀ t ∈ I, HasDerivWithinAt s
         (-(matCLM (Lamᵀ + P t * R) (s t)) - matCLM (Cᵀ * Q⁻¹) (y t)) I t) ∧
       (∀ t ∈ I, HasDerivWithinAt r
         (-(1 / 2 : ℝ) * ⟪s t, matCLM R (s t)⟫_ℝ +
           (1 / 2 : ℝ) * ⟪y t, matCLM Q⁻¹ (y t)⟫_ℝ) I t)) := rfl

/-- Operator derivative form of the KBK Riccati equation
`d/dt (matCLM (P t)) = matCLM (-Lamᵀ * P t - P t * Lam - P t * R * P t + Cᵀ * Q⁻¹ * C)`. -/
theorem IsKBKRiccatiSystemOn.operator_hasDerivWithinAt_P {d p : ℕ}
    {Lam R : Matrix (Fin d) (Fin d) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {C : Matrix (Fin p) (Fin d) ℝ} {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ} {s : ℝ → EuclideanSpace ℝ (Fin d)} {r : ℝ → ℝ}
    {I : Set ℝ} (hsys : IsKBKRiccatiSystemOn Lam R Q C y P s r I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun τ ↦ matCLM (P τ))
      (matCLM (-Lamᵀ * P t - P t * Lam - P t * R * P t + Cᵀ * Q⁻¹ * C)) I t := by
  have hP := isMatrixRiccatiSolOn_iff_operator.mp hsys.1 t ht
  have hadj : (matCLM (-Lamᵀ)).adjoint = -matCLM Lam := by
    rw [matCLM_neg, map_neg, matCLM_adjoint, Matrix.transpose_transpose]
  refine hP.congr_deriv ?_
  dsimp only
  rw [hadj]
  simp only [matCLM_add, matCLM_sub, matCLM_mul, matCLM_neg, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_assoc]
  abel

/-- Global existence, uniqueness on `[0, T]`, symmetry, and strict positive definiteness of
`(P, s, r)` solving `IsKBKRiccatiSystemOn` from initial condition
`(S₀⁻¹, -S₀⁻¹ z₀, (1/2) ⟪z₀, S₀⁻¹ z₀⟫)`. -/
theorem existsUnique_kbkRiccatiSystem_Icc {d p : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (Lam : Matrix (Fin d) (Fin d) ℝ)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosSemidef)
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef)
    (C : Matrix (Fin p) (Fin d) ℝ)
    {y : ℝ → EuclideanSpace ℝ (Fin p)} (hy : ContinuousOn y (Icc 0 T))
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (P : ℝ → Matrix (Fin d) (Fin d) ℝ) (s : ℝ → EuclideanSpace ℝ (Fin d)) (r : ℝ → ℝ),
      P 0 = S₀⁻¹ ∧
      s 0 = -(matCLM S₀⁻¹ z₀) ∧
      r 0 = (1 / 2 : ℝ) * ⟪z₀, matCLM S₀⁻¹ z₀⟫_ℝ ∧
      IsKBKRiccatiSystemOn Lam R Q C y P s r (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, (P t).PosDef) ∧
      (∀ t ∈ Icc 0 T, (P t).IsSymm) ∧
      (∀ P' s' r',
        P' 0 = S₀⁻¹ → s' 0 = -(matCLM S₀⁻¹ z₀) →
        r' 0 = (1 / 2 : ℝ) * ⟪z₀, matCLM S₀⁻¹ z₀⟫_ℝ →
        IsKBKRiccatiSystemOn Lam R Q C y P' s' r' (Icc 0 T) →
        EqOn P' P (Icc 0 T) ∧ EqOn s' s (Icc 0 T) ∧ EqOn r' r (Icc 0 T)) := by
  have hCTC_psd : (Cᵀ * Q⁻¹ * C).PosSemidef := posSemidef_transpose_mul_self hQ.inv.posSemidef C
  obtain ⟨P, hP0, hP_sol, hP_pd, hP_symm, hP_uniq⟩ := exists_posDef_matrixRiccati_Icc hT
    continuousOn_const continuousOn_const continuousOn_const
    (fun _ _ ↦ hCTC_psd) (fun _ _ ↦ hR) hS₀.inv
  let M_lin : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ -(Lamᵀ + P t * R)
  have hM_cont : ContinuousOn M_lin (Icc 0 T) := by
    have hcont : Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ -(Lamᵀ + A * R) := by fun_prop
    exact hcont.comp_continuousOn hP_sol.continuousOn
  let b_lin : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ -(matCLM (Cᵀ * Q⁻¹) (y t))
  have hb_cont : ContinuousOn b_lin (Icc 0 T) :=
    (matCLM (Cᵀ * Q⁻¹)).continuous.comp_continuousOn hy |>.neg
  obtain ⟨s, hs0, hs_sol, hs_uniq⟩ := existsUnique_linearVecODE_Icc hT hM_cont hb_cont
    (-(matCLM S₀⁻¹ z₀))
  have hs_cont : ContinuousOn s (Icc 0 T) := fun t ht ↦ (hs_sol t ht).continuousWithinAt
  let g_r : ℝ → ℝ := fun τ ↦
    -(1 / 2 : ℝ) * ⟪s τ, matCLM R (s τ)⟫_ℝ + (1 / 2 : ℝ) * ⟪y τ, matCLM Q⁻¹ (y τ)⟫_ℝ
  have hg_cont : ContinuousOn g_r (Icc 0 T) := by
    have h1 : ContinuousOn (fun τ ↦ -(1 / 2 : ℝ) * ⟪s τ, matCLM R (s τ)⟫_ℝ) (Icc 0 T) :=
      continuousOn_const.mul (hs_cont.inner ((matCLM R).continuous.comp_continuousOn hs_cont))
    have h2 : ContinuousOn (fun τ ↦ (1 / 2 : ℝ) * ⟪y τ, matCLM Q⁻¹ (y τ)⟫_ℝ) (Icc 0 T) :=
      continuousOn_const.mul (hy.inner ((matCLM Q⁻¹).continuous.comp_continuousOn hy))
    exact h1.add h2
  let r₀ : ℝ := (1 / 2 : ℝ) * ⟪z₀, matCLM S₀⁻¹ z₀⟫_ℝ
  let r : ℝ → ℝ := fun t ↦ r₀ + ∫ τ in (0 : ℝ)..t, g_r τ
  have hr0 : r 0 = r₀ := by simp [r]
  have hr_sol : ∀ t ∈ Icc 0 T, HasDerivWithinAt r (g_r t) (Icc 0 T) t := by
    intro t ht
    have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    have hint : IntervalIntegrable g_r volume 0 T :=
      hg_cont.intervalIntegrable_of_Icc hT
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc_right ht.2
    have hftc := intervalIntegral.integral_hasDerivWithinAt_right
      (s := Icc 0 T)
      (hint.mono_set hsub)
      (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hg_cont t ht)
    simpa only [r, zero_add] using (hasDerivWithinAt_const t (Icc 0 T) r₀).fun_add hftc
  have hs_sol' : ∀ t ∈ Icc 0 T, HasDerivWithinAt s
      (-(matCLM (Lamᵀ + P t * R) (s t)) - matCLM (Cᵀ * Q⁻¹) (y t)) (Icc 0 T) t := by
    intro t ht
    refine (hs_sol t ht).congr_deriv ?_
    simp only [M_lin, b_lin, matCLM_neg, neg_apply, sub_eq_add_neg]
  refine ⟨P, s, r, hP0, hs0, hr0, ⟨hP_sol, hs_sol', hr_sol⟩, hP_pd, hP_symm, ?_⟩
  intro P' s' r' hP'0 hs'0 hr'0 ⟨hP'_sol, hs'_sol, hr'_sol⟩
  have hPP' : EqOn P' P (Icc 0 T) := hP_uniq P' hP'0 hP'_sol
  have hss' : EqOn s' s (Icc 0 T) := hs_uniq s' hs'0 fun t ht ↦ by
    refine (hs'_sol t ht).congr_deriv ?_
    simp only [M_lin, b_lin, matCLM_neg, neg_apply, hPP' ht, sub_eq_add_neg]
  have hrr' : EqOn r' r (Icc 0 T) := by
    have hc1 : ContinuousOn r' (Icc 0 T) := fun u hu ↦ (hr'_sol u hu).continuousWithinAt
    have hc2 : ContinuousOn r (Icc 0 T) := fun u hu ↦ (hr_sol u hu).continuousWithinAt
    have hcont : ContinuousOn (fun u ↦ r' u - r u) (Icc 0 T) := hc1.sub hc2
    have hderiv : ∀ τ ∈ Ico 0 T, HasDerivWithinAt (fun u ↦ r' u - r u) 0 (Ici τ) τ := by
      intro τ hτ
      have hτ_Icc : τ ∈ Icc 0 T := mem_Icc_of_Ico hτ
      have h1 := ((hr'_sol τ hτ_Icc).fun_sub (hr_sol τ hτ_Icc)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hτ)
      refine h1.congr_deriv ?_
      simp only [g_r, hss' hτ_Icc, sub_self]
    intro t ht
    have hconst := constant_of_has_deriv_right_zero hcont hderiv t ht
    rw [hr'0, hr0, sub_self] at hconst
    exact sub_eq_zero.mp hconst
  exact ⟨hPP', hss', hrr'⟩

/-- **Theorem 2 (`\label{theorem1}`, classical HJ solution, lines 806–844)**: under Assumption 3
(`h = C Φ`) and
principal Koopman eigenfunctions (`J_Φ f = Λ Φ`), any solution `(P, s, r)` of
`IsKBKRiccatiSystemOn` (with symmetric `P`, symmetric invertible `R`, `Q`, and invertible `J_Φ`)
makes `quadValueFunction Φ P s r` a classical solution of the Koopman HJ PDE on `ℝⁿ × [0, T]`. -/
theorem quadValueFunction_isClassicalHJSol {n p : ℕ} {T : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Lam R : Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin n)}
    {r : ℝ → ℝ}
    (hspan : IsInEigenfunctionSpanOn Φ h Set.univ C)
    (heig : IsKoopmanPrincipalEigOn f Set.univ Lam Φ)
    (hΦ_cont : Continuous Φ)
    (hΦ_unit : ∀ x : EuclideanSpace ℝ (Fin n), IsUnit (jacobianMatrix Φ x))
    (hR_symm : R.IsSymm) (hR_unit : IsUnit R)
    (hQ_symm : Q.IsSymm) (hQ_unit : IsUnit Q)
    (hP_symm : ∀ t ∈ Icc 0 T, (P t).IsSymm)
    (hsys : IsKBKRiccatiSystemOn Lam R Q C y P s r (Icc 0 T)) :
    IsClassicalHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) T
      (quadValueFunction Φ P s r) := by
  have hQinv_symm : Q⁻¹.IsSymm := by
    have _ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hQ_symm.eq]
  have hP_cont : ContinuousOn P (Icc 0 T) := hsys.1.continuousOn
  have hs_cont : ContinuousOn s (Icc 0 T) := fun t ht ↦ (hsys.2.1 t ht).continuousWithinAt
  have hr_cont : ContinuousOn r (Icc 0 T) := fun t ht ↦ (hsys.2.2 t ht).continuousWithinAt
  refine ⟨?_, fun x t ht ↦ ?_⟩
  · have hΦ1 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ Φ q.1) (univ ×ˢ Icc 0 T) :=
      (hΦ_cont.comp continuous_fst).continuousOn
    have hP2 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ P q.2) (univ ×ˢ Icc 0 T) :=
      hP_cont.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)
    have hs2 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ s q.2) (univ ×ˢ Icc 0 T) :=
      hs_cont.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)
    have hr2 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ r q.2) (univ ×ˢ Icc 0 T) :=
      hr_cont.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)
    have hq1 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (1 / 2 : ℝ) * ⟪Φ q.1, matCLM (P q.2) (Φ q.1)⟫_ℝ) (univ ×ˢ Icc 0 T) :=
      continuousOn_const.mul (hΦ1.inner ((continuous_matCLM.comp_continuousOn hP2).clm_apply hΦ1))
    exact (hq1.add (hs2.inner hΦ1)).add hr2
  · have ht_Icc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    have hPt := hP_symm t ht_Icc
    obtain ⟨hΦ_diff, heig_x⟩ := heig x (mem_univ x)
    have hPop := hsys.operator_hasDerivWithinAt_P ht_Icc
    have hsd := hsys.2.1 t ht_Icc
    have hrd := hsys.2.2 t ht_Icc
    let dtP : Matrix (Fin n) (Fin n) ℝ :=
      -Lamᵀ * P t - P t * Lam - P t * R * P t + Cᵀ * Q⁻¹ * C
    let dts : EuclideanSpace ℝ (Fin n) :=
      -(matCLM (Lamᵀ + P t * R) (s t)) - matCLM (Cᵀ * Q⁻¹) (y t)
    let dtr : ℝ :=
      -(1 / 2 : ℝ) * ⟪s t, matCLM R (s t)⟫_ℝ + (1 / 2 : ℝ) * ⟪y t, matCLM Q⁻¹ (y t)⟫_ℝ
    let vt : ℝ := (1 / 2 : ℝ) * ⟪Φ x, matCLM dtP (Φ x)⟫_ℝ + ⟪dts, Φ x⟫_ℝ + dtr
    let gx : EuclideanSpace ℝ (Fin n) :=
      matCLM (jacobianMatrix Φ x)ᵀ (matCLM (P t) (Φ x) + s t)
    refine ⟨vt, gx, ?_, hasGradientAt_quadValueFunction r hPt hΦ_diff, ?_⟩
    · have hclmP : HasDerivWithinAt (fun τ ↦ matCLM (P τ) (Φ x)) (matCLM dtP (Φ x))
          (Icc 0 T) t := by
        simpa only [map_zero, add_zero] using
          hPop.clm_apply (hasDerivWithinAt_const t (Icc 0 T) (Φ x))
      have hquad : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * ⟪Φ x, matCLM (P τ) (Φ x)⟫_ℝ)
          ((1 / 2 : ℝ) * ⟪Φ x, matCLM dtP (Φ x)⟫_ℝ) (Icc 0 T) t := by
        simpa only [inner_zero_left, add_zero] using
          (HasDerivWithinAt.inner ℝ (hasDerivWithinAt_const t (Icc 0 T) (Φ x)) hclmP).const_mul
            (1 / 2 : ℝ)
      have hlin : HasDerivWithinAt (fun τ ↦ ⟪s τ, Φ x⟫_ℝ) ⟪dts, Φ x⟫_ℝ (Icc 0 T) t := by
        simpa only [inner_zero_right, zero_add] using
          HasDerivWithinAt.inner ℝ hsd (hasDerivWithinAt_const t (Icc 0 T) (Φ x))
      exact (hquad.add hlin).add hrd
    · set z := Φ x
      set Pz := matCLM (P t) z
      set w := Pz + s t
      have hP_adj : (matCLM (P t)).adjoint = matCLM (P t) := by
        rw [matCLM_adjoint, hPt.eq]
      have hR_adj : (matCLM R).adjoint = matCLM R := by
        rw [matCLM_adjoint, hR_symm.eq]
      have hQinv_adj : (matCLM Q⁻¹).adjoint = matCLM Q⁻¹ := by
        rw [matCLM_adjoint, hQinv_symm.eq]
      have hdrift : ⟪gx, f x⟫_ℝ = ⟪w, matCLM Lam z⟫_ℝ := by
        dsimp only [gx]
        rw [← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_left, matCLM_jacobianMatrix,
          heig_x]
      have hquad_term : ⟪gx, matCLM (koopmanMetricR1 R Φ x)⁻¹ gx⟫_ℝ = ⟪w, matCLM R w⟫_ℝ := by
        have hM : jacobianMatrix Φ x * (koopmanMetricR1 R Φ x)⁻¹ * (jacobianMatrix Φ x)ᵀ = R :=
          jacobian_mul_koopmanMetricR1_inv_mul_transpose hR_unit (hΦ_unit x)
        calc ⟪gx, matCLM (koopmanMetricR1 R Φ x)⁻¹ gx⟫_ℝ
            = ⟪w, matCLM (jacobianMatrix Φ x)
                (matCLM (koopmanMetricR1 R Φ x)⁻¹ (matCLM (jacobianMatrix Φ x)ᵀ w))⟫_ℝ := by
                dsimp only [gx]
                rw [← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_left, matCLM_adjoint]
          _ = ⟪w, matCLM (jacobianMatrix Φ x * (koopmanMetricR1 R Φ x)⁻¹ *
                (jacobianMatrix Φ x)ᵀ) w⟫_ℝ := by
                simp only [matCLM_mul, ContinuousLinearMap.comp_apply]
          _ = ⟪w, matCLM R w⟫_ℝ := by rw [hM]
      have hobs : h x = matCLM C z := hspan x (mem_univ x)
      have hsymm_Lam : ⟪z, matCLM (-Lamᵀ * P t - P t * Lam) z⟫_ℝ =
          -2 * ⟪Pz, matCLM Lam z⟫_ℝ := by
        have h1 : ⟪z, matCLM (-Lamᵀ * P t) z⟫_ℝ = -⟪Pz, matCLM Lam z⟫_ℝ := by
          rw [matCLM_mul, ContinuousLinearMap.comp_apply, matCLM_neg, neg_apply,
            inner_neg_right, ← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_right,
            real_inner_comm]
        have h2 : ⟪z, matCLM (P t * Lam) z⟫_ℝ = ⟪Pz, matCLM Lam z⟫_ℝ := by
          rw [matCLM_mul, ContinuousLinearMap.comp_apply, ← hP_adj,
            ContinuousLinearMap.adjoint_inner_right]
        rw [matCLM_sub, sub_apply, inner_sub_right, h1, h2]
        ring
      have hsymm_PRP : ⟪z, matCLM (P t * R * P t) z⟫_ℝ = ⟪Pz, matCLM R Pz⟫_ℝ := by
        rw [matCLM_mul, matCLM_mul, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ← hP_adj, ContinuousLinearMap.adjoint_inner_right,
          hP_adj]
      have hsymm_R : ⟪s t, matCLM R Pz⟫_ℝ = ⟪Pz, matCLM R (s t)⟫_ℝ := by
        rw [real_inner_comm, ← hR_adj, ContinuousLinearMap.adjoint_inner_left, hR_adj]
      have hPRs : ⟪matCLM (P t * R) (s t), z⟫_ℝ = ⟪Pz, matCLM R (s t)⟫_ℝ := by
        rw [matCLM_mul, ContinuousLinearMap.comp_apply, ← hP_adj,
          ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
      have hLam_s : ⟪matCLM Lamᵀ (s t), z⟫_ℝ = ⟪s t, matCLM Lam z⟫_ℝ := by
        rw [← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_left]
      have hCQC : ⟪z, matCLM (Cᵀ * Q⁻¹ * C) z⟫_ℝ = ⟪matCLM C z, matCLM Q⁻¹ (matCLM C z)⟫_ℝ := by
        simp only [matCLM_mul, ContinuousLinearMap.comp_apply, ← matCLM_adjoint,
          ContinuousLinearMap.adjoint_inner_right]
      have hCy : ⟪matCLM (Cᵀ * Q⁻¹) (y t), z⟫_ℝ = ⟪matCLM C z, matCLM Q⁻¹ (y t)⟫_ℝ := by
        rw [matCLM_mul, ContinuousLinearMap.comp_apply, ← matCLM_adjoint,
          ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
      have hyC : ⟪y t, matCLM Q⁻¹ (matCLM C z)⟫_ℝ = ⟪matCLM C z, matCLM Q⁻¹ (y t)⟫_ℝ := by
        rw [← hQinv_adj, ContinuousLinearMap.adjoint_inner_right, real_inner_comm, hQinv_adj]
      have hdtP_val : ⟪z, matCLM dtP z⟫_ℝ =
          -2 * ⟪Pz, matCLM Lam z⟫_ℝ - ⟪Pz, matCLM R Pz⟫_ℝ +
            ⟪matCLM C z, matCLM Q⁻¹ (matCLM C z)⟫_ℝ := by
        have h1 : matCLM dtP = matCLM (-Lamᵀ * P t - P t * Lam) - matCLM (P t * R * P t) +
            matCLM (Cᵀ * Q⁻¹ * C) := by
          simp only [dtP, matCLM_add, matCLM_sub]
        rw [h1, add_apply, sub_apply, inner_add_right, inner_sub_right, hsymm_Lam, hsymm_PRP, hCQC]
      have hdts_val : ⟪dts, z⟫_ℝ =
          -⟪s t, matCLM Lam z⟫_ℝ - ⟪Pz, matCLM R (s t)⟫_ℝ - ⟪matCLM C z, matCLM Q⁻¹ (y t)⟫_ℝ := by
        simp only [dts, matCLM_add, add_apply, inner_sub_left, inner_neg_left, inner_add_left,
          hLam_s, hPRs, hCy]
        ring
      have hquad_exp : ⟪w, matCLM R w⟫_ℝ =
          ⟪Pz, matCLM R Pz⟫_ℝ + 2 * ⟪Pz, matCLM R (s t)⟫_ℝ + ⟪s t, matCLM R (s t)⟫_ℝ := by
        simp only [w, map_add, inner_add_left, inner_add_right, hsymm_R]
        ring
      have hobs_exp : ⟪y t - matCLM C z, matCLM Q⁻¹ (y t - matCLM C z)⟫_ℝ =
          ⟪y t, matCLM Q⁻¹ (y t)⟫_ℝ - 2 * ⟪matCLM C z, matCLM Q⁻¹ (y t)⟫_ℝ +
            ⟪matCLM C z, matCLM Q⁻¹ (matCLM C z)⟫_ℝ := by
        simp only [map_sub, inner_sub_left, inner_sub_right, hyC]
        ring
      have hdrift_exp : ⟪w, matCLM Lam z⟫_ℝ = ⟪Pz, matCLM Lam z⟫_ℝ + ⟪s t, matCLM Lam z⟫_ℝ := by
        simp only [w, inner_add_left]
      rw [hjHamiltonian_def, hdrift, hquad_term, hobs, hdrift_exp, hquad_exp, hobs_exp]
      dsimp only [vt]
      rw [hdtP_val, hdts_val]
      dsimp only [dtr]
      ring

/-- **Theorem 2 (`\label{theorem1}`, viscosity HJ solution)**: `quadValueFunction Φ P s r` is a
Crandall–Lions viscosity solution on `ℝⁿ × (0, T]`. -/
theorem quadValueFunction_isViscosityHJSol {n p : ℕ} {T : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Lam R : Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin n)}
    {r : ℝ → ℝ}
    (hspan : IsInEigenfunctionSpanOn Φ h Set.univ C)
    (heig : IsKoopmanPrincipalEigOn f Set.univ Lam Φ)
    (hΦ_cont : Continuous Φ)
    (hΦ_unit : ∀ x : EuclideanSpace ℝ (Fin n), IsUnit (jacobianMatrix Φ x))
    (hR_symm : R.IsSymm) (hR_unit : IsUnit R)
    (hQ_symm : Q.IsSymm) (hQ_unit : IsUnit Q)
    (hP_symm : ∀ t ∈ Icc 0 T, (P t).IsSymm)
    (hsys : IsKBKRiccatiSystemOn Lam R Q C y P s r (Icc 0 T)) :
    IsViscosityHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) T
      (quadValueFunction Φ P s r) :=
  have hcl := quadValueFunction_isClassicalHJSol hspan heig hΦ_cont hΦ_unit hR_symm hR_unit
    hQ_symm hQ_unit hP_symm hsys
  ⟨hcl.subsol.isViscosityHJSubsol, hcl.supersol.isViscosityHJSupersol⟩

/-- Uniform linear gradient growth of `quadValueFunction Φ P s r` plus any time-only shift `c(t)`
in Koopman coordinates `Φ`: on a compact time interval `[0, T]`, there exist constants `cP, cS ≥ 0`
such that every spatial gradient of `z ↦ quadValueFunction Φ P s r z t + c t` has the form
`J_Φ(x)ᵀ w` with `‖w‖ ≤ cP ‖Φ(x)‖ + cS`. -/
theorem exists_grad_linear_growth_quadValueFunction_add {n d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {P : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin d)}
    (r c : ℝ → ℝ)
    (hΦ_diff : ∀ x, DifferentiableAt ℝ Φ x)
    (hP_cont : ContinuousOn P (Icc 0 T))
    (hs_cont : ContinuousOn s (Icc 0 T))
    (hP_symm : ∀ t ∈ Icc 0 T, (P t).IsSymm) :
    ∃ (cP cS : ℝ), 0 ≤ cP ∧ 0 ≤ cS ∧
      ∀ x, ∀ t ∈ Ioc 0 T, ∀ gx,
        HasGradientAt (fun z ↦ quadValueFunction Φ P s r z t + c t) gx x →
        ∃ w : EuclideanSpace ℝ (Fin d),
          gx = matCLM (jacobianMatrix Φ x)ᵀ w ∧ ‖w‖ ≤ cP * ‖Φ x‖ + cS := by
  have hne : (Icc 0 T).Nonempty := ⟨0, left_mem_Icc.mpr hT⟩
  obtain ⟨tP, _, htP⟩ := isCompact_Icc.exists_isMaxOn hne
    ((continuous_norm.comp continuous_matCLM).comp_continuousOn hP_cont)
  obtain ⟨ts, _, hts⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuous_norm.comp_continuousOn hs_cont)
  refine ⟨‖matCLM (P tP)‖, ‖s ts‖, norm_nonneg _, norm_nonneg _, fun x t ht gx hgx ↦ ?_⟩
  have ht_Icc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
  have hg0 := hasGradientAt_quadValueFunction (s := s) r (hP_symm t ht_Icc) (hΦ_diff x)
  have hg1 : HasGradientAt (fun z ↦ quadValueFunction Φ P s r z t + c t)
      (matCLM (jacobianMatrix Φ x)ᵀ (matCLM (P t) (Φ x) + s t)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [add_zero] using hg0.hasFDerivAt.fun_add (hasFDerivAt_const (c t) x)
  have hgx_eq : gx = matCLM (jacobianMatrix Φ x)ᵀ (matCLM (P t) (Φ x) + s t) :=
    (InnerProductSpace.toDual ℝ _).injective (hgx.hasFDerivAt.unique hg1.hasFDerivAt)
  refine ⟨matCLM (P t) (Φ x) + s t, hgx_eq, ?_⟩
  have hP_le : ‖matCLM (P t)‖ ≤ ‖matCLM (P tP)‖ := htP ht_Icc
  have hs_le : ‖s t‖ ≤ ‖s ts‖ := hts ht_Icc
  calc ‖matCLM (P t) (Φ x) + s t‖
      ≤ ‖matCLM (P t) (Φ x)‖ + ‖s t‖ := norm_add_le _ _
    _ ≤ ‖matCLM (P t)‖ * ‖Φ x‖ + ‖s t‖ := by gcongr; exact (matCLM (P t)).le_opNorm _
    _ ≤ ‖matCLM (P tP)‖ * ‖Φ x‖ + ‖s ts‖ := by gcongr

/-- **Complete Theorem 2 (`\label{theorem1}`, lines 806–844)**: under Assumption 3 and
Assumption 2, for `R.PosDef`, `Q.PosDef`,
`S₀.PosDef`, and continuous `y` on `[0, T]`, there exists a unique triple `(P, s, r)` on `[0, T]`
with `P(t).PosDef` solving Eqs. (41)–(42) such that `V_Φ = quadValueFunction Φ P s r` is a
classical and viscosity HJ solution matching `mortensenInitialCost (Φ μ) S₀ (Φ ·)` at `t = 0`,
and coincides identically on `ℝⁿ × [0, T]` with any Koopman-comparable viscosity solution `V`
(`IsKoopmanComparableOn Φ`) of the Koopman HJ PDE (Eqs. (33)–(34)). -/
theorem theorem1_exists_exact_HJSol {n p : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Lam : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef)
    {C : Matrix (Fin p) (Fin n) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin p)} (hy : ContinuousOn y (Icc 0 T))
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosDef) (μ : EuclideanSpace ℝ (Fin n))
    (hspan : IsInEigenfunctionSpanOn Φ h Set.univ C)
    (heig : IsKoopmanPrincipalEigOn f Set.univ Lam Φ)
    (hΦ_cont : Continuous Φ)
    (hΦ_unit : ∀ x : EuclideanSpace ℝ (Fin n), IsUnit (jacobianMatrix Φ x)) :
    ∃ (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (s : ℝ → EuclideanSpace ℝ (Fin n)) (r : ℝ → ℝ),
      IsKBKRiccatiSystemOn Lam R Q C y P s r (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, (P t).PosDef) ∧
      (∀ x, quadValueFunction Φ P s r x 0 = mortensenInitialCost (Φ μ) S₀ (Φ x)) ∧
      IsClassicalHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) T
        (quadValueFunction Φ P s r) ∧
      IsViscosityHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) T
        (quadValueFunction Φ P s r) ∧
      (∀ V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        IsViscosityHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) T V →
        (∀ x, V x 0 = mortensenInitialCost (Φ μ) S₀ (Φ x)) →
        IsKoopmanComparableOn Φ V (quadValueFunction Φ P s r) T →
        IsKoopmanComparableOn Φ (quadValueFunction Φ P s r) V T →
        ∀ x, ∀ t ∈ Icc 0 T, V x t = quadValueFunction Φ P s r x t) := by
  obtain ⟨P, s, r, hP0, hs0, hr0, hsys, hP_pd, hP_symm, -⟩ :=
    existsUnique_kbkRiccatiSystem_Icc hT Lam hR.posSemidef hQ C hy hS₀ (Φ μ)
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  have hcl := quadValueFunction_isClassicalHJSol hspan heig hΦ_cont hΦ_unit
    hR_symm hR.isUnit (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian) hQ.isUnit hP_symm hsys
  have hvisc : IsViscosityHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) T
      (quadValueFunction Φ P s r) :=
    ⟨hcl.subsol.isViscosityHJSubsol, hcl.supersol.isViscosityHJSupersol⟩
  have hinit : ∀ x, quadValueFunction Φ P s r x 0 = mortensenInitialCost (Φ μ) S₀ (Φ x) :=
    fun x ↦ quadValueFunction_zero (Matrix.isHermitian_iff_isSymm.mp hS₀.isHermitian) hS₀.isUnit
      μ x hP0 hs0 hr0
  have hM_psd : ∀ x, ((koopmanMetricR1 R Φ x)⁻¹).PosSemidef := fun x ↦
    (posDef_koopmanMetricR1 hR (hΦ_unit x)).inv.posSemidef
  have hM_symm : ∀ x, ((koopmanMetricR1 R Φ x)⁻¹).IsSymm := fun x ↦
    Matrix.isHermitian_iff_isSymm.mp (hM_psd x).isHermitian
  have hM_pull : ∀ x (w : EuclideanSpace ℝ (Fin n)),
      ⟪matCLM (jacobianMatrix Φ x)ᵀ w,
        matCLM (koopmanMetricR1 R Φ x)⁻¹ (matCLM (jacobianMatrix Φ x)ᵀ w)⟫_ℝ ≤
        ‖matCLM R‖ * ‖w‖ ^ 2 := fun x w ↦ by
    have heq : ⟪matCLM (jacobianMatrix Φ x)ᵀ w,
        matCLM (koopmanMetricR1 R Φ x)⁻¹ (matCLM (jacobianMatrix Φ x)ᵀ w)⟫_ℝ =
        ⟪w, matCLM R w⟫_ℝ := by
      calc _ = ⟪w, matCLM (jacobianMatrix Φ x) (matCLM (koopmanMetricR1 R Φ x)⁻¹
            (matCLM (jacobianMatrix Φ x)ᵀ w))⟫_ℝ := by
              rw [← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_left, matCLM_adjoint]
        _ = ⟪w, matCLM (jacobianMatrix Φ x * (koopmanMetricR1 R Φ x)⁻¹ *
            (jacobianMatrix Φ x)ᵀ) w⟫_ℝ := by simp only [matCLM_mul, ContinuousLinearMap.comp_apply]
        _ = ⟪w, matCLM R w⟫_ℝ := by
              rw [jacobian_mul_koopmanMetricR1_inv_mul_transpose hR.isUnit (hΦ_unit x)]
    rw [heq]
    calc ⟪w, matCLM R w⟫_ℝ ≤ |⟪w, matCLM R w⟫_ℝ| := le_abs_self _
      _ ≤ ‖w‖ * ‖matCLM R w‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖w‖ * (‖matCLM R‖ * ‖w‖) := by gcongr; exact (matCLM R).le_opNorm _
      _ = ‖matCLM R‖ * ‖w‖ ^ 2 := by ring
  obtain ⟨cP, cS, hcP, hcS, hgrad_lin0⟩ :=
    exists_grad_linear_growth_quadValueFunction_add hT r (fun _ ↦ 0)
      (fun x ↦ (heig x (mem_univ x)).1) hsys.1.continuousOn
      (fun t ht ↦ (hsys.2.1 t ht).continuousWithinAt) hP_symm
  have hgrad_lin : ∀ x, ∀ t ∈ Ioc 0 T, ∀ gx,
      HasGradientAt (fun z ↦ quadValueFunction Φ P s r z t) gx x →
      ∃ w : EuclideanSpace ℝ (Fin n),
        gx = matCLM (jacobianMatrix Φ x)ᵀ w ∧ ‖w‖ ≤ cP * ‖Φ x‖ + cS := fun x t ht gx hgx ↦
    hgrad_lin0 x t ht gx (by simpa only [add_zero] using hgx)
  refine ⟨P, s, r, hsys, hP_pd, hinit, hcl, hvisc, fun V hV hV0 hcomp1 hcomp2 x t ht ↦ ?_⟩
  have hle : V x t ≤ quadValueFunction Φ P s r x t :=
    comparison_viscositySubsol_classicalSupersol_of_koopmanGrowth hV.1 hcl.supersol
      (fun z ↦ (hV0 z).trans (hinit z).symm |>.le) hM_symm hM_psd
      (fun z ↦ heig z (mem_univ z)) hΦ_cont (norm_nonneg _) hcP hcS hM_pull hgrad_lin hcomp1 x t ht
  have hge : quadValueFunction Φ P s r x t ≤ V x t :=
    comparison_classicalSubsol_viscositySupersol_of_koopmanGrowth hcl.subsol hV.2
      (fun z ↦ (hinit z).trans (hV0 z).symm |>.le) hM_symm hM_psd
      (fun z ↦ heig z (mem_univ z)) hΦ_cont (norm_nonneg _) hcP hcS hM_pull hgrad_lin hcomp2 x t ht
  exact le_antisymm hle hge

end KBKRiccatiAndTheorem1

end Papers.arxiv_2606_30487
