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

public import PaperLib.Analysis.PDE.IsotropicLandau.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2606_30487.MatrixRiccati

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Fokker–Planck, Zakai, Kushner–Stratonovich, Estimators, and Kalman–Bucy Filter

Formalization of Subsections II-B (*Estimation in Nonlinear Systems*) and II-C (*Special Case:
Linear–Gaussian (Kalman–Bucy Filter)*) of Umesh Vaidya, *"Discovering the Kalman-Bucy-Koopman
Filter"* (`arXiv:2606.30487v1`): coordinate sum and scaling identities for canonical
`TauCeti.PDE.vecDivergence`, the Fokker–Planck forward operator, Zakai and Kushner–Stratonovich
filtering right-hand sides, smooth and Itô quotient-rule normalization identities, MMSE, MAP, and
credible-set posterior estimators, and global existence, uniqueness, symmetry, and strict positive
definiteness of the linear–Gaussian Kalman–Bucy filter.

## Main declarations

* `vecDivergence_eq_sum_coord_fderiv`, `vecDivergence_const_smul`: coordinate sum and scalar
  homogeneity lemmas for canonical `TauCeti.PDE.vecDivergence`.
* `fokkerPlanckOp`, `zakaiRHS`, `kushnerStratonovichRHS`, `hasDerivAt_normalized_of_zakai`,
  `itoNormalizedZakai_eq_kushnerStratonovichRHS`,
  `hasDerivAt_kushnerStratonovich_of_zakai_itoCompensated`: Fokker–Planck, Zakai, and
  Kushner–Stratonovich filtering operators and smooth/Itô quotient-rule normalization identities.
* `mmseEstimator`, `IsMAPEstimate`, `IsMAPEstimate.hasGradientAt_zero`,
  `IsMAPEstimate.gradient_eq_zero`, `isMAPEstimate_exp_neg_iff`, `IsCredibleSet`: posterior
  state estimators and credible-set predicate.
* `kalmanBucyGain`, `IsKalmanBucyFilterOn`, `existsUnique_kalmanBucyFilter_Icc`: linear–Gaussian
  Kalman–Bucy filter and global well-posedness on `[0, T]`.

## Source correspondence

Corresponds to `NonlinearEstimation.tex`, Subsections II-B and II-C
(lines 327–328, 456–531):
* Divergence notation (lines 327–328): `TauCeti.PDE.vecDivergence`,
  `vecDivergence_eq_sum_coord_fderiv`.
* Subsection II-B (`\label{section_nonlinearestimation}`, Eqs. (9)–(14), lines 456–515):
  `fokkerPlanckOp`, `zakaiRHS`, `kushnerStratonovichRHS`, `hasDerivAt_normalized_of_zakai`,
  `itoNormalizedZakai_eq_kushnerStratonovichRHS`,
  `hasDerivAt_kushnerStratonovich_of_zakai_itoCompensated`, `mmseEstimator`, `IsMAPEstimate`,
  `IsCredibleSet`.
* Subsection II-C (Eqs. (15)–(18), lines 516–531): `kalmanBucyGain`, `IsKalmanBucyFilterOn`,
  `existsUnique_kalmanBucyFilter_Icc`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open PaperLib.Analysis.PDE.IsotropicLandau (vecDivergence vecDivergence_def)
open scoped Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2606_30487

section NonlinearFilteringAndKalmanBucy

/-- Coordinate sum formula `∇ · F(x) = ∑ i, ∂F_i / ∂x_i (x)` when `F` is differentiable at `x`. -/
theorem vecDivergence_eq_sum_coord_fderiv {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) :
    vecDivergence F x =
      ∑ i : Fin n, fderiv ℝ (fun y ↦ (F y).ofLp i) x (EuclideanSpace.single i 1) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [vecDivergence_def, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb_apply : b i = EuclideanSpace.single i 1 := by
    simp [b, EuclideanSpace.basisFun_apply]
  have hb_repr : ∀ v : EuclideanSpace ℝ (Fin n), b.repr v i = v.ofLp i := fun v ↦ by
    simp [b]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hb_apply, hb_repr]
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap
  have hcomp : HasFDerivAt (fun y ↦ (F y).ofLp i) (proj.comp (fderiv ℝ F x)) x :=
    proj.hasFDerivAt.comp x hF.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

/-- Unconditional scalar homogeneity `∇ · (c • F)(x) = c * (∇ · F)(x)` for all `c : ℝ`. -/
theorem vecDivergence_const_smul {n : ℕ} (c : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    vecDivergence (fun y ↦ c • F y) x = c * vecDivergence F x := by
  have hfd : fderiv ℝ (fun y ↦ c • F y) x = c • fderiv ℝ F x := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · by_cases hF : DifferentiableAt ℝ F x
      · exact fderiv_const_smul hF c
      · have hcF : ¬ DifferentiableAt ℝ (fun y ↦ c • F y) x := fun h ↦ hF <| by
          have h' : DifferentiableAt ℝ (fun y ↦ c⁻¹ • (c • F y)) x := h.const_smul c⁻¹
          have heq : (fun y ↦ c⁻¹ • (c • F y)) = F := funext fun y ↦ by
            rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
          exact heq ▸ h'
        rw [fderiv_zero_of_not_differentiableAt hcF, fderiv_zero_of_not_differentiableAt hF,
          smul_zero]
  rw [vecDivergence_def, vecDivergence_def, hfd,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

/-- Fokker–Planck (Kolmogorov forward) operator
`(𝓛* p)(x) = -∇ · (p f)(x) + (1 / 2) ∇ · (R ∇p)(x)`. -/
noncomputable def fokkerPlanckOp {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -vecDivergence (fun y ↦ p y • f y) x +
    (1 / 2 : ℝ) * vecDivergence (fun y ↦ matCLM R (∇ p y)) x

/-- Definitional unfolding of `fokkerPlanckOp`. -/
theorem fokkerPlanckOp_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    fokkerPlanckOp f R p = fun x ↦
      -vecDivergence (fun y ↦ p y • f y) x +
        (1 / 2 : ℝ) * vecDivergence (fun y ↦ matCLM R (∇ p y)) x := rfl

@[simp, grind =]
theorem fokkerPlanckOp_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fokkerPlanckOp f R p x =
      -vecDivergence (fun y ↦ p y • f y) x +
        (1 / 2 : ℝ) * vecDivergence (fun y ↦ matCLM R (∇ p y)) x := rfl

/-- Unconditional scalar homogeneity of `fokkerPlanckOp`:
`fokkerPlanckOp f R (fun y ↦ c * p y) x = c * fokkerPlanckOp f R p x`. -/
theorem fokkerPlanckOp_const_mul {n : ℕ} (c : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fokkerPlanckOp f R (fun y ↦ c * p y) x = c * fokkerPlanckOp f R p x := by
  have hgrad : ∀ y, ∇ (fun z ↦ c * p z) y = c • ∇ p y := by
    intro y
    have hfd : fderiv ℝ (fun z ↦ c * p z) y = c • fderiv ℝ p y := by
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · by_cases hp : DifferentiableAt ℝ p y
        · exact fderiv_const_mul hp c
        · have hcp : ¬ DifferentiableAt ℝ (fun z ↦ c * p z) y := fun h ↦ hp <| by
            have h' := h.const_mul c⁻¹
            have heq : (fun z ↦ c⁻¹ * (c * p z)) = p := funext fun z ↦ by
              rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
            exact heq ▸ h'
          rw [fderiv_zero_of_not_differentiableAt hcp, fderiv_zero_of_not_differentiableAt hp,
            smul_zero]
    simp [gradient, hfd]
  have h1 : (fun y ↦ (c * p y) • f y) = fun y ↦ c • (p y • f y) :=
    funext fun y ↦ mul_smul c (p y) (f y)
  have h2 : (fun y ↦ matCLM R (∇ (fun z ↦ c * p z) y)) =
      fun y ↦ c • matCLM R (∇ p y) :=
    funext fun y ↦ by rw [hgrad y, map_smul]
  simp only [fokkerPlanckOp_apply]
  rw [h1, h2, vecDivergence_const_smul, vecDivergence_const_smul]
  ring

/-- Division by a constant commutes unconditionally with `fokkerPlanckOp`. -/
theorem fokkerPlanckOp_div_const {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (Z : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fokkerPlanckOp f R (fun y ↦ p y / Z) x = fokkerPlanckOp f R p x / Z := by
  have h := fokkerPlanckOp_const_mul Z⁻¹ f R p x
  simpa [div_eq_inv_mul] using h

/-- Right-hand side of the Zakai unnormalized filtering equation:
`(𝓛* pBar)(x) + pBar(x) ⟪h(x), Q⁻¹ y⟫`. -/
noncomputable def zakaiRHS {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m))
    (pBar : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fokkerPlanckOp f R pBar x + pBar x * ⟪h x, matCLM Q⁻¹ y⟫_ℝ

/-- Definitional unfolding of `zakaiRHS`. -/
theorem zakaiRHS_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (pBar : EuclideanSpace ℝ (Fin n) → ℝ) :
    zakaiRHS f R Q h y pBar =
      fun x ↦ fokkerPlanckOp f R pBar x + pBar x * ⟪h x, matCLM Q⁻¹ y⟫_ℝ := rfl

@[simp, grind =]
theorem zakaiRHS_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (pBar : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    zakaiRHS f R Q h y pBar x =
      fokkerPlanckOp f R pBar x + pBar x * ⟪h x, matCLM Q⁻¹ y⟫_ℝ := rfl

/-- Right-hand side of the Kushner–Stratonovich normalized filtering equation:
`(𝓛* p)(x) + p(x) ⟪h(x) - hBar, Q⁻¹ (y - hBar)⟫`. -/
noncomputable def kushnerStratonovichRHS {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y hBar : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fokkerPlanckOp f R p x + p x * ⟪h x - hBar, matCLM Q⁻¹ (y - hBar)⟫_ℝ

/-- Definitional unfolding of `kushnerStratonovichRHS`. -/
theorem kushnerStratonovichRHS_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y hBar : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    kushnerStratonovichRHS f R Q h y hBar p =
      fun x ↦ fokkerPlanckOp f R p x + p x * ⟪h x - hBar, matCLM Q⁻¹ (y - hBar)⟫_ℝ := rfl

@[simp, grind =]
theorem kushnerStratonovichRHS_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y hBar : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    kushnerStratonovichRHS f R Q h y hBar p x =
      fokkerPlanckOp f R p x + p x * ⟪h x - hBar, matCLM Q⁻¹ (y - hBar)⟫_ℝ := rfl

/-- Smooth quotient-rule normalization identity from Zakai: if `p(τ, x) = pBar(τ, x) / Z(τ)` with
`Z(t) ≠ 0`, `Integrable (fun x' ↦ pBar t x' • h x')`,
`Z'(t) = ∫ x', pBar t x' * ⟪h x', Q⁻¹ y(t)⟫`, and `∂_t pBar(t, x) = zakaiRHS ...`, then
`∂_t p(t, x) = (𝓛* p_t)(x) + p_t(x) ⟪h(x) - hBar(t), Q⁻¹ y(t)⟫`. -/
theorem hasDerivAt_normalized_of_zakai {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin m))
    {pBar : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {Z : ℝ → ℝ} {t : ℝ} (hZt : Z t ≠ 0)
    (hint : Integrable (fun x' ↦ pBar t x' • h x'))
    (hZ_deriv : HasDerivAt Z (∫ x', pBar t x' * ⟪h x', matCLM Q⁻¹ (y t)⟫_ℝ) t)
    {x : EuclideanSpace ℝ (Fin n)}
    (hpBar_deriv : HasDerivAt (fun τ ↦ pBar τ x) (zakaiRHS f R Q h (y t) (pBar t) x) t) :
    let p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ x' ↦ pBar τ x' / Z τ
    let hBar : EuclideanSpace ℝ (Fin m) := ∫ x', p t x' • h x'
    HasDerivAt (fun τ ↦ p τ x)
      (fokkerPlanckOp f R (p t) x + p t x * ⟪h x - hBar, matCLM Q⁻¹ (y t)⟫_ℝ) t := by
  intro p hBar
  let w : EuclideanSpace ℝ (Fin m) := matCLM Q⁻¹ (y t)
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ w
  have hint_p : Integrable (fun x' ↦ p t x' • h x') := by
    have hsmul : (fun x' ↦ p t x' • h x') = fun x' ↦ (Z t)⁻¹ • (pBar t x' • h x') := by
      ext x' i
      simp [p, div_eq_inv_mul, mul_assoc]
    rw [hsmul]
    exact hint.smul (Z t)⁻¹
  have hint_eq : (∫ x', pBar t x' * ⟪h x', w⟫_ℝ) / Z t = ⟪hBar, w⟫_ℝ := by
    rw [← MeasureTheory.integral_div]
    have h1 : (fun x' ↦ pBar t x' * ⟪h x', w⟫_ℝ / Z t) = fun x' ↦ L (p t x' • h x') := by
      ext x'
      simp only [L, p, InnerProductSpace.toDual_apply_apply, real_inner_comm w,
        real_inner_smul_right, div_eq_inv_mul]
      ring
    rw [h1, L.integral_comp_comm hint_p]
    simp [L, hBar, real_inner_comm w]
  have hd : HasDerivAt (fun τ ↦ pBar τ x / Z τ)
      ((zakaiRHS f R Q h (y t) (pBar t) x * Z t -
        pBar t x * ∫ x', pBar t x' * ⟪h x', w⟫_ℝ) / Z t ^ 2) t :=
    hpBar_deriv.div hZ_deriv hZt
  refine hd.congr_deriv ?_
  have hdiv : (zakaiRHS f R Q h (y t) (pBar t) x * Z t -
      pBar t x * ∫ x', pBar t x' * ⟪h x', w⟫_ℝ) / Z t ^ 2 =
      zakaiRHS f R Q h (y t) (pBar t) x / Z t -
        p t x * ((∫ x', pBar t x' * ⟪h x', w⟫_ℝ) / Z t) := by
    simp only [p]
    field_simp
  rw [hdiv, hint_eq, zakaiRHS_apply, add_div, fokkerPlanckOp_div_const]
  simp only [p, w, inner_sub_left]
  ring

/-- Exact Itô quotient-rule decomposition: adding the second-order Itô quadratic-variation
correction `(1/2) ∂²_{zz}(u/z) ⟨σ_Z, Q σ_Z⟩ + ∂²_{uz}(u/z) ⟨σ_pBar, Q σ_Z⟩` of `(u, z) = (pBar, Z)`
to the smooth quotient-rule Zakai expression yields `kushnerStratonovichRHS` identically. -/
theorem itoNormalizedZakai_eq_kushnerStratonovichRHS {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ_symm : Q.IsSymm) (hQ_unit : IsUnit Q)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m))
    {pBar : EuclideanSpace ℝ (Fin n) → ℝ} {Z : ℝ} (hZ : Z ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    let p : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦ pBar x' / Z
    let hBar : EuclideanSpace ℝ (Fin m) := ∫ x', p x' • h x'
    let σ_pBar : EuclideanSpace ℝ (Fin m) := pBar x • matCLM Q⁻¹ (h x)
    let σ_Z : EuclideanSpace ℝ (Fin m) := Z • matCLM Q⁻¹ hBar
    let itoCorr : ℝ :=
      (1 / 2 : ℝ) * (2 * pBar x / Z ^ 3) * ⟪σ_Z, matCLM Q σ_Z⟫_ℝ +
        (-1 / Z ^ 2) * ⟪σ_pBar, matCLM Q σ_Z⟫_ℝ
    (fokkerPlanckOp f R p x + p x * ⟪h x - hBar, matCLM Q⁻¹ y⟫_ℝ) + itoCorr =
      kushnerStratonovichRHS f R Q h y hBar p x := by
  intro p hBar σ_pBar σ_Z itoCorr
  have hQinv_symm : Q⁻¹.IsSymm := by
    have _ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hQ_symm.eq]
  have hQQinv : ∀ u v : EuclideanSpace ℝ (Fin m),
      ⟪matCLM Q⁻¹ u, matCLM Q (matCLM Q⁻¹ v)⟫_ℝ = ⟪u, matCLM Q⁻¹ v⟫_ℝ := by
    intro u v
    rw [matCLM_apply_inv_self hQ_unit, ← ContinuousLinearMap.adjoint_inner_right,
      matCLM_adjoint, hQinv_symm.eq]
  have h1 : ⟪σ_Z, matCLM Q σ_Z⟫_ℝ = Z ^ 2 * ⟪hBar, matCLM Q⁻¹ hBar⟫_ℝ := by
    simp only [σ_Z, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hQQinv]
    ring
  have h2 : ⟪σ_pBar, matCLM Q σ_Z⟫_ℝ = pBar x * Z * ⟪h x, matCLM Q⁻¹ hBar⟫_ℝ := by
    simp only [σ_pBar, σ_Z, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      hQQinv]
    ring
  have hito : itoCorr = -p x * ⟪h x - hBar, matCLM Q⁻¹ hBar⟫_ℝ := by
    simp only [itoCorr, p, h1, h2, inner_sub_left]
    field_simp
    ring
  rw [hito, kushnerStratonovichRHS_apply, map_sub, inner_sub_right]
  ring

/-- Normalized posterior evolution in Kushner–Stratonovich form when the trajectory of `pBar`
includes the Itô quadratic-variation drift compensation
`-pBar t x * ⟪h x - hBar, Q⁻¹ hBar⟫`. -/
theorem hasDerivAt_kushnerStratonovich_of_zakai_itoCompensated {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin m))
    {pBar : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {Z : ℝ → ℝ} {t : ℝ} (hZt : Z t ≠ 0)
    (hint : Integrable (fun x' ↦ pBar t x' • h x'))
    (hZ_deriv : HasDerivAt Z (∫ x', pBar t x' * ⟪h x', matCLM Q⁻¹ (y t)⟫_ℝ) t)
    {x : EuclideanSpace ℝ (Fin n)}
    (hpBar_deriv : HasDerivAt (fun τ ↦ pBar τ x)
      (zakaiRHS f R Q h (y t) (pBar t) x -
        pBar t x * ⟪h x - ∫ x', (pBar t x' / Z t) • h x',
          matCLM Q⁻¹ (∫ x', (pBar t x' / Z t) • h x')⟫_ℝ) t) :
    let p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ x' ↦ pBar τ x' / Z τ
    let hBar : EuclideanSpace ℝ (Fin m) := ∫ x', p t x' • h x'
    HasDerivAt (fun τ ↦ p τ x) (kushnerStratonovichRHS f R Q h (y t) hBar (p t) x) t := by
  intro p hBar
  let w : EuclideanSpace ℝ (Fin m) := matCLM Q⁻¹ (y t)
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ w
  have hint_p : Integrable (fun x' ↦ p t x' • h x') := by
    have hsmul : (fun x' ↦ p t x' • h x') = fun x' ↦ (Z t)⁻¹ • (pBar t x' • h x') := by
      ext x' i
      simp [p, div_eq_inv_mul, mul_assoc]
    rw [hsmul]
    exact hint.smul (Z t)⁻¹
  have hint_eq : (∫ x', pBar t x' * ⟪h x', w⟫_ℝ) / Z t = ⟪hBar, w⟫_ℝ := by
    rw [← MeasureTheory.integral_div]
    have h1 : (fun x' ↦ pBar t x' * ⟪h x', w⟫_ℝ / Z t) = fun x' ↦ L (p t x' • h x') := by
      ext x'
      simp only [L, p, InnerProductSpace.toDual_apply_apply, real_inner_comm w,
        real_inner_smul_right, div_eq_inv_mul]
      ring
    rw [h1, L.integral_comp_comm hint_p]
    simp [L, hBar, real_inner_comm w]
  set c := ⟪h x - hBar, matCLM Q⁻¹ hBar⟫_ℝ
  have hd : HasDerivAt (fun τ ↦ pBar τ x / Z τ)
      (((zakaiRHS f R Q h (y t) (pBar t) x - pBar t x * c) * Z t -
        pBar t x * ∫ x', pBar t x' * ⟪h x', w⟫_ℝ) / Z t ^ 2) t :=
    hpBar_deriv.div hZ_deriv hZt
  refine hd.congr_deriv ?_
  have hdiv : ((zakaiRHS f R Q h (y t) (pBar t) x - pBar t x * c) * Z t -
      pBar t x * ∫ x', pBar t x' * ⟪h x', w⟫_ℝ) / Z t ^ 2 =
      zakaiRHS f R Q h (y t) (pBar t) x / Z t - p t x * c -
        p t x * ((∫ x', pBar t x' * ⟪h x', w⟫_ℝ) / Z t) := by
    simp only [p]
    field_simp
  rw [hdiv, hint_eq, zakaiRHS_apply, add_div, kushnerStratonovichRHS_apply,
    fokkerPlanckOp_div_const, map_sub]
  simp only [p, w, c, inner_sub_left, inner_sub_right]
  ring

/-- Minimum mean-square error (MMSE) posterior state estimator `xHat_MMSE = ∫ x, p(x) • x`. -/
noncomputable def mmseEstimator {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∫ x, p x • x

/-- Definitional unfolding of `mmseEstimator`. -/
theorem mmseEstimator_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    mmseEstimator p = ∫ x, p x • x := rfl

/-- Scalar homogeneity of `mmseEstimator`. -/
theorem mmseEstimator_const_mul {n : ℕ} (c : ℝ) (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    mmseEstimator (fun x ↦ c * p x) = c • mmseEstimator p := by
  simp only [mmseEstimator_def, mul_smul]
  exact MeasureTheory.integral_smul c (fun x ↦ p x • x)

/-- Maximum a posteriori (MAP) posterior state estimate: global maximizer of `p` on `ℝⁿ`. -/
def IsMAPEstimate {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsMaxOn p Set.univ xHat

/-- Definitional unfolding of `IsMAPEstimate`. -/
theorem isMAPEstimate_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) :
    IsMAPEstimate p xHat = IsMaxOn p Set.univ xHat := rfl

@[simp, grind =]
theorem isMAPEstimate_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {xHat : EuclideanSpace ℝ (Fin n)} :
    IsMAPEstimate p xHat ↔ ∀ x, p x ≤ p xHat := by
  simp [IsMAPEstimate, IsMaxOn, IsMaxFilter]

/-- Exact zero-gradient statement `HasGradientAt p 0 xHat` at any differentiable MAP estimate. -/
theorem IsMAPEstimate.hasGradientAt_zero {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {xHat : EuclideanSpace ℝ (Fin n)} (hMAP : IsMAPEstimate p xHat)
    (hp : DifferentiableAt ℝ p xHat) :
    HasGradientAt p 0 xHat := by
  have hloc : IsLocalMax p xHat := Filter.Eventually.of_forall (isMAPEstimate_iff.mp hMAP)
  have hfd : fderiv ℝ p xHat = 0 := hloc.fderiv_eq_zero
  have hg := hp.hasGradientAt
  simpa [gradient, hfd] using hg

/-- First-order optimality condition `∇ p(xHat) = 0` at any differentiable MAP estimate. -/
theorem IsMAPEstimate.gradient_eq_zero {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {xHat : EuclideanSpace ℝ (Fin n)} (hMAP : IsMAPEstimate p xHat)
    (hp : DifferentiableAt ℝ p xHat) :
    ∇ p xHat = 0 :=
  (hMAP.hasGradientAt_zero hp).gradient

/-- Equivalence between maximizing a Boltzmann/Gibbs posterior `exp(-V(x))` and minimizing the
energy/value function `V(x)`. -/
theorem isMAPEstimate_exp_neg_iff {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) :
    IsMAPEstimate (fun x ↦ Real.exp (-V x)) xHat ↔ IsMinOn V Set.univ xHat := by
  simp only [isMAPEstimate_iff, IsMinOn, IsMinFilter, eventually_principal, mem_univ,
    forall_true_left, Real.exp_le_exp, neg_le_neg_iff]

/-- Posterior credible set `C` at level `α`: `p` is integrable on `C` (guarding against Bochner
integral zero-totalization) and `∫ x in C, p x = α`. -/
def IsCredibleSet {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IntegrableOn p C ∧ ∫ x in C, p x = α

/-- Definitional unfolding of `IsCredibleSet`. -/
theorem isCredibleSet_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsCredibleSet p α C = (IntegrableOn p C ∧ ∫ x in C, p x = α) := rfl

@[simp, grind =]
theorem isCredibleSet_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsCredibleSet p α C ↔ IntegrableOn p C ∧ ∫ x in C, p x = α := Iff.rfl

/-- For a globally integrable posterior density `p`, `IsCredibleSet p α C` reduces to
`∫ x in C, p x = α`. -/
theorem isCredibleSet_of_integrable_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : Integrable p) {α : ℝ} {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsCredibleSet p α C ↔ ∫ x in C, p x = α :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hp.integrableOn, h⟩⟩

/-- Kalman–Bucy gain matrix `K = S Cᵀ Q⁻¹`. -/
noncomputable def kalmanBucyGain {n p : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  S * Cᵀ * Q⁻¹

/-- Definitional unfolding of `kalmanBucyGain`. -/
theorem kalmanBucyGain_def {n p : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) :
    kalmanBucyGain S C Q = S * Cᵀ * Q⁻¹ := rfl

@[simp, grind =]
theorem matCLM_kalmanBucyGain {n p : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) :
    matCLM (kalmanBucyGain S C Q) = matCLM S ∘L matCLM Cᵀ ∘L matCLM Q⁻¹ := by
  simp [kalmanBucyGain_def, ContinuousLinearMap.comp_assoc]

/-- Linear–Gaussian continuous-time Kalman–Bucy filter equations on a time set `I`:
the error covariance `S(t)` solves `Ṡ = A S + S Aᵀ + R - S Cᵀ Q⁻¹ C S` and the state estimate
`xHat(t)` solves `ẋHat = A xHat + K(t) (y(t) - C xHat)` with `K(t) = S(t) Cᵀ Q⁻¹`. -/
def IsKalmanBucyFilterOn {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin p))
    (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) : Prop :=
  IsMatrixRiccatiSolOn (fun _ ↦ A) (fun _ ↦ R) (fun _ ↦ Cᵀ * Q⁻¹ * C) S I ∧
  ∀ t ∈ I, HasDerivWithinAt xHat
    (matCLM A (xHat t) +
      matCLM (kalmanBucyGain (S t) C Q) (y t - matCLM C (xHat t))) I t

/-- Definitional unfolding of `IsKalmanBucyFilterOn`. -/
theorem isKalmanBucyFilterOn_def {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin p))
    (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) :
    IsKalmanBucyFilterOn A C R Q y S xHat I =
      (IsMatrixRiccatiSolOn (fun _ ↦ A) (fun _ ↦ R) (fun _ ↦ Cᵀ * Q⁻¹ * C) S I ∧
       ∀ t ∈ I, HasDerivWithinAt xHat
         (matCLM A (xHat t) +
           matCLM (kalmanBucyGain (S t) C Q) (y t - matCLM C (xHat t))) I t) := rfl

@[simp, grind =]
theorem isKalmanBucyFilterOn_iff {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {xHat : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ} :
    IsKalmanBucyFilterOn A C R Q y S xHat I ↔
      IsMatrixRiccatiSolOn (fun _ ↦ A) (fun _ ↦ R) (fun _ ↦ Cᵀ * Q⁻¹ * C) S I ∧
      ∀ t ∈ I, HasDerivWithinAt xHat
        (matCLM A (xHat t) +
          matCLM (kalmanBucyGain (S t) C Q) (y t - matCLM C (xHat t))) I t := Iff.rfl

/-- Global existence, uniqueness on `[0, T]`, symmetry, and strict positive definiteness of the
linear–Gaussian Kalman–Bucy filter `(S, xHat)` for `S₀.PosDef`, `R.PosSemidef`, `Q.PosDef`, and
continuous observations `y` on `[0, T]`. -/
theorem existsUnique_kalmanBucyFilter_Icc {n p : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosSemidef)
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef)
    {y : ℝ → EuclideanSpace ℝ (Fin p)} (hy : ContinuousOn y (Icc 0 T))
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosDef)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ (S : ℝ → Matrix (Fin n) (Fin n) ℝ) (xHat : ℝ → EuclideanSpace ℝ (Fin n)),
      S 0 = S₀ ∧
      xHat 0 = x₀ ∧
      IsKalmanBucyFilterOn A C R Q y S xHat (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, (S t).PosDef) ∧
      (∀ t ∈ Icc 0 T, (S t).IsSymm) ∧
      (∀ (S' : ℝ → Matrix (Fin n) (Fin n) ℝ) (xHat' : ℝ → EuclideanSpace ℝ (Fin n)),
        S' 0 = S₀ → xHat' 0 = x₀ →
        IsKalmanBucyFilterOn A C R Q y S' xHat' (Icc 0 T) →
        EqOn S' S (Icc 0 T) ∧ EqOn xHat' xHat (Icc 0 T)) := by
  have hCTC_psd : (Cᵀ * Q⁻¹ * C).PosSemidef :=
    posSemidef_transpose_mul_self hQ.inv.posSemidef C
  obtain ⟨S, hS0, hS_sol, hS_pd, hS_symm, hS_uniq⟩ := exists_posDef_matrixRiccati_Icc hT
    continuousOn_const continuousOn_const continuousOn_const
    (fun _ _ ↦ hR) (fun _ _ ↦ hCTC_psd) hS₀
  let K : ℝ → Matrix (Fin n) (Fin p) ℝ := fun t ↦ kalmanBucyGain (S t) C Q
  have hK_cont : ContinuousOn K (Icc 0 T) := by
    have hmul : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M * Cᵀ * Q⁻¹ := by fun_prop
    exact hmul.comp_continuousOn hS_sol.continuousOn
  let M_lin : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ A - K t * C
  have hM_cont : ContinuousOn M_lin (Icc 0 T) := by
    have hmul : Continuous fun N : Matrix (Fin n) (Fin p) ℝ ↦ A - N * C := by fun_prop
    exact hmul.comp_continuousOn hK_cont
  let b_lin : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ matCLM (K t) (y t)
  have hb_cont : ContinuousOn b_lin (Icc 0 T) :=
    (continuous_matCLM.comp_continuousOn hK_cont).clm_apply hy
  have hRHS_eq : ∀ (t : ℝ) (z : EuclideanSpace ℝ (Fin n)),
      matCLM (M_lin t) z + b_lin t =
        matCLM A z + matCLM (kalmanBucyGain (S t) C Q) (y t - matCLM C z) := by
    intro t z
    simp only [M_lin, b_lin, K, matCLM_sub, matCLM_mul, sub_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    abel
  obtain ⟨xHat, hx0, hx_sol, hx_uniq⟩ := existsUnique_linearVecODE_Icc hT hM_cont hb_cont x₀
  have hx_kb : ∀ t ∈ Icc 0 T, HasDerivWithinAt xHat
      (matCLM A (xHat t) +
        matCLM (kalmanBucyGain (S t) C Q) (y t - matCLM C (xHat t))) (Icc 0 T) t :=
    fun t ht ↦ (hx_sol t ht).congr_deriv (hRHS_eq t (xHat t))
  refine ⟨S, xHat, hS0, hx0, ⟨hS_sol, hx_kb⟩, hS_pd, hS_symm, ?_⟩
  intro S' xHat' hS'0 hx'0 ⟨hS'_sol, hx'_kb⟩
  have hSS' : EqOn S' S (Icc 0 T) := hS_uniq S' hS'0 hS'_sol
  refine ⟨hSS', hx_uniq xHat' hx'0 fun t ht ↦ ?_⟩
  refine (hx'_kb t ht).congr_deriv ?_
  rw [hSS' ht, ← hRHS_eq t (xHat' t)]

end NonlinearFilteringAndKalmanBucy

end Papers.arxiv_2606_30487
