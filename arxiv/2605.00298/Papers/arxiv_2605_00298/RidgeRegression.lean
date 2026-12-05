module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Param Budhraja, Aditya Gangrade, Alex
   Olshevsky, Venkatesh Saligrama, "Data Deletion Can Help in Adaptive RL", arXiv:2605.00298
   (v1), https://arxiv.org/abs/2605.00298v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00298.RidgePath
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Ridge Regression Gaussian Expectations and Corollary 2 (`arXiv:2605.00298v1`)

Gaussian noise moments on `ridgeNoiseMeasure N σ`, exact spectral formula `E_η[D(η)]` (Eq. `(12)`),
uniform expected curvature bound `|E_η[f_i''(t)]| ≤ C` (Eq. `(11)`), expected beneficial deletion,
Corollary 2, and the `(1 / 20, 1 / 10, 1 / 20)` margin check from Section VI and Appendix B of
Budhraja, Gangrade, Olshevsky, and Saligrama, *Data Deletion Can Help in Adaptive RL*
(`arXiv:2605.00298v1`), formalized under standard Lean axioms.

## Main declarations

* Product Gaussian noise moments (`isProbabilityMeasure_ridgeNoiseMeasure` through
  `integral_affine_sq_ridgeNoiseMeasure`).
* Eq. `(12)` (`integral_deletionDescentScalar_ridge`) and Eq. `(11)`
  (`abs_integral_deriv2_pathTestLoss_ridge_le`).
* Expected beneficial deletion, Corollary 2, and `(1 / 20, 1 / 10, 1 / 20)` margin check
  (`expected_deletionLossDiff_ridge_le` through `ridgeThresholdGap_explicit_bounds`).

## Source correspondence

* Section VI & Appendix B (`root.tex:779-806, 824, 1274-1307`): Gaussian noise moments,
  Eq. `(12)` (`eq:D ridge`, `integral_deletionDescentScalar_ridge`), Eq. `(11)` (`eq:C ridge`,
  `abs_integral_deriv2_pathTestLoss_ridge_le`), expected beneficial deletion, Corollary 2
  (`corollary_ridge_beneficial_deletion`), and the `(1 / 20, 1 / 10, 1 / 20)` margin check
  (`ridgeThresholdGap_explicit`, `ridgeThresholdGap_explicit_bounds`).

## Formalization Notes

* Section VI & Appendix B (`root.tex:796, 805, 1275-1307`) describe the ridge-regression corollary
  as a specialization of `thm:main` without specifying expectation over label noise `η`. Because
  squared ridge loss has unbounded gradient in `w` (`not_exists_grad_bound_ridgeLoss`) and
  deletion can strictly increase test risk at `η = 0`
  (`testRisk_lt_expectedDeletedTestLoss_ridgeExample`), the theorems here establish Eq. `(11)` and
  Eq. `(12)` directly in expectation over `η ~ N(0, σ² I_N)` without bounded-gradient assumptions.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_00298

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-! ### Gaussian Noise Moments on `ridgeNoiseMeasure N σ` -/

private noncomputable def ridgeVar (σ : ℝ) : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩

private theorem ridgeNoiseMeasure_eq_pi (N : ℕ) (σ : ℝ) :
    ridgeNoiseMeasure N σ = Measure.pi fun _ : Fin N ↦ gaussianReal 0 (ridgeVar σ) :=
  ridgeNoiseMeasure_def N σ

/-- `ridgeNoiseMeasure N σ` is a probability measure. -/
theorem isProbabilityMeasure_ridgeNoiseMeasure (N : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (ridgeNoiseMeasure N σ) := by
  rw [ridgeNoiseMeasure_eq_pi]; infer_instance

/-- Each coordinate `η ↦ η i` is integrable under `ridgeNoiseMeasure N σ`. -/
theorem integrable_coord_ridgeNoiseMeasure (N : ℕ) (σ : ℝ) (i : Fin N) :
    Integrable (fun η : Fin N → ℝ ↦ η i) (ridgeNoiseMeasure N σ) := by
  rw [ridgeNoiseMeasure_eq_pi]
  exact integrable_eval ((memLp_id_gaussianReal 2).integrable one_le_two)

/-- Each coordinate `η i` has zero mean under `ridgeNoiseMeasure N σ`. -/
theorem integral_coord_ridgeNoiseMeasure (N : ℕ) (σ : ℝ) (i : Fin N) :
    ∫ η : Fin N → ℝ, η i ∂(ridgeNoiseMeasure N σ) = 0 := by
  rw [ridgeNoiseMeasure_eq_pi, integral_eval, integral_id_gaussianReal]

/-- Each squared coordinate `η ↦ η i ^ 2` is integrable under `ridgeNoiseMeasure N σ`. -/
theorem integrable_sq_coord_ridgeNoiseMeasure (N : ℕ) (σ : ℝ) (i : Fin N) :
    Integrable (fun η : Fin N → ℝ ↦ η i ^ 2) (ridgeNoiseMeasure N σ) := by
  rw [ridgeNoiseMeasure_eq_pi]
  exact integrable_comp_eval (μ := fun _ : Fin N ↦ gaussianReal 0 (ridgeVar σ))
    (f := fun x : ℝ ↦ x ^ 2) (memLp_id_gaussianReal 2).integrable_sq

/-- Each squared coordinate `η i ^ 2` has expectation `σ ^ 2` under `ridgeNoiseMeasure N σ`. -/
theorem integral_sq_coord_ridgeNoiseMeasure (N : ℕ) (σ : ℝ) (i : Fin N) :
    ∫ η : Fin N → ℝ, η i ^ 2 ∂(ridgeNoiseMeasure N σ) = σ ^ 2 := by
  have hvar := variance_of_integral_eq_zero (μ := gaussianReal 0 (ridgeVar σ))
    measurable_id.aemeasurable integral_id_gaussianReal
  rw [variance_id_gaussianReal] at hvar
  rw [ridgeNoiseMeasure_eq_pi, integral_comp_eval
    (μ := fun _ : Fin N ↦ gaussianReal 0 (ridgeVar σ)) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)]
  simpa [show (ridgeVar σ : ℝ) = σ ^ 2 from rfl] using hvar.symm

private theorem prod_coord_eq_mul {N : ℕ} {i j : Fin N} (hij : i ≠ j) (η : Fin N → ℝ) :
    (∏ k : Fin N, (if k = i ∨ k = j then η k else 1)) = η i * η j := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, (if k = i ∨ k = j then η k else 1) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hk; simp [hk.1, hk.2.1]
  simp [hij.symm, hrest]

/-- Every coordinate product `η ↦ η i * η j` is integrable under `ridgeNoiseMeasure N σ`. -/
theorem integrable_mul_coord_ridgeNoiseMeasure (N : ℕ) (σ : ℝ) (i j : Fin N) :
    Integrable (fun η : Fin N → ℝ ↦ η i * η j) (ridgeNoiseMeasure N σ) := by
  by_cases hij : i = j
  · subst hij; simpa [sq] using integrable_sq_coord_ridgeNoiseMeasure N σ i
  · rw [ridgeNoiseMeasure_eq_pi]
    have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 (ridgeVar σ)) :=
      (memLp_id_gaussianReal 2).integrable one_le_two
    have hg : ∀ k : Fin N, Integrable (fun x : ℝ ↦ if k = i ∨ k = j then x else 1)
        (gaussianReal 0 (ridgeVar σ)) := fun k ↦ by
      by_cases h : k = i ∨ k = j; { simpa [h] using hid }; { simp [h] }
    exact (Integrable.fintype_prod hg).congr (ae_of_all _ fun η ↦ prod_coord_eq_mul hij η)

/-- Distinct coordinates `η i` and `η j` (`i ≠ j`) are uncorrelated under
`ridgeNoiseMeasure N σ`. -/
theorem integral_mul_coord_ridgeNoiseMeasure (N : ℕ) (σ : ℝ) {i j : Fin N} (hij : i ≠ j) :
    ∫ η : Fin N → ℝ, η i * η j ∂(ridgeNoiseMeasure N σ) = 0 := by
  rw [ridgeNoiseMeasure_eq_pi]
  let g : Fin N → ℝ → ℝ := fun k x ↦ if k = i ∨ k = j then x else 1
  rw [show (fun η : Fin N → ℝ ↦ η i * η j) = fun η ↦ ∏ k : Fin N, g k (η k) from
    funext fun η ↦ (prod_coord_eq_mul hij η).symm, integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, integral_id_gaussianReal])

/-- Every linear functional `η ↦ ∑ j, a j * η j` is integrable under `ridgeNoiseMeasure N σ`. -/
theorem integrable_linear_ridgeNoiseMeasure (N : ℕ) (σ : ℝ) (a : Fin N → ℝ) :
    Integrable (fun η : Fin N → ℝ ↦ ∑ j : Fin N, a j * η j) (ridgeNoiseMeasure N σ) :=
  integrable_finsetSum Finset.univ fun j _ ↦
    (integrable_coord_ridgeNoiseMeasure N σ j).const_mul (a j)

/-- Every linear functional `η ↦ ∑ j, a j * η j` has zero mean under `ridgeNoiseMeasure N σ`. -/
theorem integral_linear_ridgeNoiseMeasure (N : ℕ) (σ : ℝ) (a : Fin N → ℝ) :
    ∫ η : Fin N → ℝ, (∑ j : Fin N, a j * η j) ∂(ridgeNoiseMeasure N σ) = 0 := by
  rw [integral_finsetSum Finset.univ fun j _ ↦
    (integrable_coord_ridgeNoiseMeasure N σ j).const_mul (a j)]
  simp [integral_const_mul, integral_coord_ridgeNoiseMeasure]

private theorem linear_mul_linear_eq_double_sum {N : ℕ} (a b η : Fin N → ℝ) :
    (∑ j : Fin N, a j * η j) * (∑ k : Fin N, b k * η k) =
      ∑ j : Fin N, ∑ k : Fin N, (a j * b k) * (η j * η k) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Every product of two linear functionals in `η` is integrable under `ridgeNoiseMeasure N σ`. -/
theorem integrable_linear_mul_linear_ridgeNoiseMeasure (N : ℕ) (σ : ℝ) (a b : Fin N → ℝ) :
    Integrable (fun η : Fin N → ℝ ↦ (∑ j : Fin N, a j * η j) * (∑ k : Fin N, b k * η k))
      (ridgeNoiseMeasure N σ) := by
  simp_rw [linear_mul_linear_eq_double_sum]
  exact integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
    (integrable_mul_coord_ridgeNoiseMeasure N σ j k).const_mul (a j * b k)

/-- Covariance identity `E[(∑ j, a j * η j) * (∑ k, b k * η k)] = σ ^ 2 * ∑ j, a j * b j`. -/
theorem integral_linear_mul_linear_ridgeNoiseMeasure (N : ℕ) (σ : ℝ) (a b : Fin N → ℝ) :
    ∫ η : Fin N → ℝ, (∑ j : Fin N, a j * η j) * (∑ k : Fin N, b k * η k)
        ∂(ridgeNoiseMeasure N σ) =
      σ ^ 2 * ∑ j : Fin N, a j * b j := by
  simp_rw [linear_mul_linear_eq_double_sum]
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
    (integrable_mul_coord_ridgeNoiseMeasure N σ j k).const_mul (a j * b k)]
  have hrow : ∀ j : Fin N, (∫ η : Fin N → ℝ, ∑ k : Fin N, (a j * b k) * (η j * η k)
      ∂(ridgeNoiseMeasure N σ)) = σ ^ 2 * (a j * b j) := fun j ↦ by
    rw [integral_finsetSum Finset.univ fun k _ ↦
      (integrable_mul_coord_ridgeNoiseMeasure N σ j k).const_mul (a j * b k)]
    simp_rw [show ∀ k : Fin N, (∫ η : Fin N → ℝ, (a j * b k) * (η j * η k)
        ∂(ridgeNoiseMeasure N σ)) = if k = j then σ ^ 2 * (a j * b j) else 0 from fun k ↦ by
      rw [integral_const_mul]; split_ifs with hkj
      · subst hkj; simp_rw [← sq]; rw [integral_sq_coord_ridgeNoiseMeasure, mul_comm]
      · rw [integral_mul_coord_ridgeNoiseMeasure N σ (Ne.symm hkj), mul_zero]]; simp
  simp_rw [hrow, ← Finset.mul_sum]

private theorem affine_mul_affine_eq {N : ℕ} (c₀ d₀ : ℝ) (c d η : Fin N → ℝ) :
    (c₀ + ∑ j : Fin N, c j * η j) * (d₀ + ∑ k : Fin N, d k * η k) =
      (c₀ * d₀ + c₀ * ∑ k : Fin N, d k * η k) +
        (d₀ * ∑ j : Fin N, c j * η j + (∑ j : Fin N, c j * η j) * ∑ k : Fin N, d k * η k) := by
  ring

/-- Every product of two affine functionals in `η` is integrable under `ridgeNoiseMeasure N σ`. -/
theorem integrable_affine_mul_affine_ridgeNoiseMeasure (N : ℕ) (σ c₀ d₀ : ℝ)
    (c d : Fin N → ℝ) :
    Integrable
      (fun η : Fin N → ℝ ↦ (c₀ + ∑ j : Fin N, c j * η j) * (d₀ + ∑ k : Fin N, d k * η k))
      (ridgeNoiseMeasure N σ) := by
  have := isProbabilityMeasure_ridgeNoiseMeasure N σ; simp_rw [affine_mul_affine_eq]
  exact ((integrable_const (c₀ * d₀)).add ((integrable_linear_ridgeNoiseMeasure N σ d).const_mul
    c₀)).add (((integrable_linear_ridgeNoiseMeasure N σ c).const_mul d₀).add
    (integrable_linear_mul_linear_ridgeNoiseMeasure N σ c d))

/-- Expectation
`E[(c₀ + ∑ j, c j * η j) * (d₀ + ∑ k, d k * η k)] = c₀ * d₀ + σ ^ 2 * ∑ j, c j * d j`. -/
theorem integral_affine_mul_affine_ridgeNoiseMeasure (N : ℕ) (σ c₀ d₀ : ℝ) (c d : Fin N → ℝ) :
    ∫ η : Fin N → ℝ, (c₀ + ∑ j : Fin N, c j * η j) * (d₀ + ∑ k : Fin N, d k * η k)
        ∂(ridgeNoiseMeasure N σ) =
      c₀ * d₀ + σ ^ 2 * ∑ j : Fin N, c j * d j := by
  let P := ridgeNoiseMeasure N σ; have := isProbabilityMeasure_ridgeNoiseMeasure N σ
  have h1 : Integrable (fun _ : Fin N → ℝ ↦ c₀ * d₀) P := integrable_const _
  have h2 := (integrable_linear_ridgeNoiseMeasure N σ d).const_mul c₀
  have h3 := (integrable_linear_ridgeNoiseMeasure N σ c).const_mul d₀
  have h4 := integrable_linear_mul_linear_ridgeNoiseMeasure N σ c d
  have h12 : Integrable (fun η ↦ c₀ * d₀ + c₀ * ∑ k, d k * η k) P := h1.add h2
  have h34 : Integrable (fun η ↦ d₀ * ∑ j, c j * η j + (∑ j, c j * η j) * ∑ k, d k * η k) P :=
    h3.add h4
  simp_rw [affine_mul_affine_eq]; rw [integral_add h12 h34, integral_add h1 h2, integral_add h3 h4]
  simp [P, integral_const_mul, integral_linear_ridgeNoiseMeasure,
    integral_linear_mul_linear_ridgeNoiseMeasure]

/-- Every squared affine functional `(c₀ + ∑ j, c j * η j) ^ 2` is integrable under
`ridgeNoiseMeasure N σ`. -/
theorem integrable_affine_sq_ridgeNoiseMeasure (N : ℕ) (σ c₀ : ℝ) (c : Fin N → ℝ) :
    Integrable (fun η : Fin N → ℝ ↦ (c₀ + ∑ j : Fin N, c j * η j) ^ 2)
      (ridgeNoiseMeasure N σ) := by
  simpa only [sq] using integrable_affine_mul_affine_ridgeNoiseMeasure N σ c₀ c₀ c c

/-- Expectation `E[(c₀ + ∑ j, c j * η j) ^ 2] = c₀ ^ 2 + σ ^ 2 * ∑ j, c j ^ 2`. -/
theorem integral_affine_sq_ridgeNoiseMeasure (N : ℕ) (σ c₀ : ℝ) (c : Fin N → ℝ) :
    ∫ η : Fin N → ℝ, (c₀ + ∑ j : Fin N, c j * η j) ^ 2 ∂(ridgeNoiseMeasure N σ) =
      c₀ ^ 2 + σ ^ 2 * ∑ j : Fin N, c j ^ 2 := by
  simpa only [sq] using integral_affine_mul_affine_ridgeNoiseMeasure N σ c₀ c₀ c c

private theorem integrable_norm_add_sum_smul_sq_ridgeNoiseMeasure {d N : ℕ} (σ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    Integrable (fun η : Fin N → ℝ ↦ ‖u + ∑ j : Fin N, η j • v j‖ ^ 2)
      (ridgeNoiseMeasure N σ) := by
  have := isProbabilityMeasure_ridgeNoiseMeasure N σ
  rw [show (fun η : Fin N → ℝ ↦ ‖u + ∑ j : Fin N, η j • v j‖ ^ 2) = fun η ↦ ‖u‖ ^ 2 +
      2 * ∑ j : Fin N, ⟪u, v j⟫ * η j + ∑ j : Fin N, ∑ k : Fin N, ⟪v j, v k⟫ * (η j * η k) from
    funext fun η ↦ by
      rw [norm_add_sq_real, inner_sum, ← real_inner_self_eq_norm_sq (∑ j, η j • v j), sum_inner]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right,
        show ∀ j, η j * ⟪u, v j⟫ = ⟪u, v j⟫ * η j from fun _ ↦ mul_comm _ _,
        show ∀ j k, η j * (η k * ⟪v j, v k⟫) = ⟪v j, v k⟫ * (η j * η k) from fun _ _ ↦ by ring]]
  exact ((integrable_const _).add ((integrable_linear_ridgeNoiseMeasure N σ _).const_mul 2)).add
    (integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_mul_coord_ridgeNoiseMeasure N σ j k).const_mul ⟪v j, v k⟫)

/-! ### Expected Descent Scalar `E_η[D(η)]` (Equation (12)) -/

private theorem deletionDescentScalar_ridge_eq_affine {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    let hM := ridgeGramMatrix_isHermitian x; let u := hM.eigenvectorBasis
    (fun η : Fin N → ℝ ↦
      deletionDescentScalar ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η)) =
      fun η ↦ 2 * ∑ j : Fin d, (hM.eigenvalues j + lam)⁻¹ ^ 3 *
        ((-lam * ⟪u j, w_star⟫ + ∑ k : Fin N, ⟪u j, x k⟫ * η k) *
          (hM.eigenvalues j * ⟪u j, w_star⟫ + ∑ k : Fin N, ⟪u j, x k⟫ * η k)) := by
  intro hM u; funext η; rw [deletionDescentScalar_ridge_eq_sum_eigenvectorBasis hTest x hlam η]
  refine congr_arg (2 * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp_rw [inner_sum, real_inner_smul_right, mul_comm (η _)]; ring

/-- The ridge deletion descent scalar `η ↦ D(η)` is integrable under `ridgeNoiseMeasure N σ`. -/
theorem integrable_deletionDescentScalar_ridge {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ) :
    Integrable (fun η : Fin N → ℝ ↦
      deletionDescentScalar ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η))
      (ridgeNoiseMeasure N σ) := by
  rw [deletionDescentScalar_ridge_eq_affine hTest x hlam]
  exact (integrable_finsetSum Finset.univ fun j _ ↦
    (integrable_affine_mul_affine_ridgeNoiseMeasure N σ _ _ _ _).const_mul _).const_mul 2

/-- Exact spectral formula for the expected ridge deletion descent scalar:
`E_η[D(η)] = 2 ∑_j (μ_j / (μ_j + λ)³) (σ² - λ ⟨u_j, w_⋆⟩²)`. -/
theorem integral_deletionDescentScalar_ridge {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ) :
    ∫ η : Fin N → ℝ,
        deletionDescentScalar ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η)
        ∂(ridgeNoiseMeasure N σ) =
      ridgeExpectedDescentScalar x w_star lam σ := by
  let hM := ridgeGramMatrix_isHermitian x; let u := hM.eigenvectorBasis
  rw [deletionDescentScalar_ridge_eq_affine hTest x hlam, integral_const_mul,
    integral_finsetSum Finset.univ fun j _ ↦
      (integrable_affine_mul_affine_ridgeNoiseMeasure N σ _ _ _ _).const_mul _,
    ridgeExpectedDescentScalar_def]
  refine congr_arg (2 * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [integral_const_mul, integral_affine_mul_affine_ridgeNoiseMeasure,
    show (∑ k : Fin N, ⟪u j, x k⟫ * ⟪u j, x k⟫) = hM.eigenvalues j by
      simp_rw [← sq, ← real_inner_comm (u j)]
      exact sum_inner_eigenvector_sq_eq_eigenvalue x j,
    inv_pow, div_eq_mul_inv]; ring

/-! ### Expected Path Second-Derivative Bound (Equation (11)) -/

private theorem deriv2_pathTestLoss_ridge_affine_eq {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    (i : Fin N) {t : ℝ} (ht : t ≤ 1) (η : Fin N → ℝ) :
    let v_t := ridgePathInv x lam i t (x i); let s_t := ⟪x i, v_t⟫
    let u_t := ridgePathInv x lam i t v_t; let a₀ := -lam * ⟪v_t, w_star⟫
    let a : Fin N → ℝ := fun j ↦ ⟪v_t, x j⟫ - if j = i then t * s_t + 1 else 0
    let b₀ := -lam * ⟪w_star, u_t⟫
    let b : Fin N → ℝ := fun j ↦ (if j = i then 1 - t else 1) * ⟪u_t, x j⟫
    deriv (deriv (pathTestLoss ridgeLoss ridgeRegularizer P_test lam
        (ridgeSample x w_star η) i)) t =
      2 * (‖v_t‖ ^ 2 * (a₀ + ∑ j : Fin N, a j * η j) ^ 2 +
        2 * s_t * ((a₀ + ∑ j : Fin N, a j * η j) * (b₀ + ∑ k : Fin N, b k * η k))) := by
  intro v_t s_t u_t a₀ a b₀ b
  rw [deriv2_pathTestLoss_ridge_eq hTest x hlam η i ht]
  have ha_sum : (∑ j : Fin N, a j * η j) = (∑ j, ⟪v_t, x j⟫ * η j) - (t * s_t + 1) * η i := by
    simp only [a, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hb_sum : (∑ j : Fin N, b j * η j) = (∑ j, ⟪u_t, x j⟫ * η j) - t * ⟪u_t, x i⟫ * η i := by
    simp_rw [show ∀ j, b j * η j = ⟪u_t, x j⟫ * η j -
        if j = i then t * ⟪u_t, x i⟫ * η i else 0 from fun j ↦ by
      by_cases hj : j = i; { subst hj; simp [b]; ring }; { simp [b, hj] },
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hr : ⟪v_t, ridgePathNoiseVec x i t η - lam • w_star⟫ - η i = a₀ + ∑ j, a j * η j := by
    rw [ridgePathNoiseVec_apply, inner_sub_right, inner_sub_right, inner_sum]
    simp_rw [real_inner_smul_right]; rw [ha_sum, real_inner_comm (x i) v_t]
    simp_rw [mul_comm (η _)]; dsimp [a₀]; ring
  have hw : ⟪pathMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) i t - w_star,
      v_t⟫ = b₀ + ∑ j : Fin N, b j * η j := by
    rw [pathMinimizer_ridge_sub_eq x w_star hlam η i ht, inner_ridgePathInv_left x hlam i ht]
    change ⟪ridgePathNoiseVec x i t η - lam • w_star, u_t⟫ = b₀ + ∑ j : Fin N, b j * η j
    rw [ridgePathNoiseVec_apply, inner_sub_left, inner_sub_left, sum_inner]
    simp_rw [real_inner_smul_left, show ∀ j, ⟪x j, u_t⟫ = ⟪u_t, x j⟫ from fun j ↦
      real_inner_comm u_t (x j), mul_comm (η _)]; rw [hb_sum]; dsimp [b₀]; ring
  rw [hr, hw]; ring

/-- For every `i : Fin N` and `t ≤ 1`, the second derivative `η ↦ f_i''(t)` is integrable under
`ridgeNoiseMeasure N σ`. -/
theorem integrable_deriv2_pathTestLoss_ridge {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ)
    (i : Fin N) {t : ℝ} (ht : t ≤ 1) :
    Integrable (fun η : Fin N → ℝ ↦
      deriv (deriv (pathTestLoss ridgeLoss ridgeRegularizer P_test lam
        (ridgeSample x w_star η) i)) t)
      (ridgeNoiseMeasure N σ) := by
  simp_rw [deriv2_pathTestLoss_ridge_affine_eq hTest x hlam i ht]
  exact (((integrable_affine_sq_ridgeNoiseMeasure N σ _ _).const_mul _).add
    ((integrable_affine_mul_affine_ridgeNoiseMeasure N σ _ _ _ _).const_mul _)).const_mul 2

private theorem ridgePathInv_noise_sums_eq {d N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    (i : Fin N) {t : ℝ} (ht : t ≤ 1) :
    let v_t := ridgePathInv x lam i t (x i); let s_t := ⟪x i, v_t⟫
    let u_t := ridgePathInv x lam i t v_t
    let a : Fin N → ℝ := fun j ↦ ⟪v_t, x j⟫ - if j = i then t * s_t + 1 else 0
    let b : Fin N → ℝ := fun j ↦ (if j = i then 1 - t else 1) * ⟪u_t, x j⟫
    (∑ j : Fin N, a j ^ 2) = 1 + (2 * t - 1) * s_t - t * (1 - t) * s_t ^ 2 - lam * ‖v_t‖ ^ 2 ∧
      (∑ j : Fin N, a j * b j) = (t - t * (1 - t) * s_t) * ‖v_t‖ ^ 2 - lam * ⟪v_t, u_t⟫ := by
  intro v_t s_t u_t a b
  have hAv : ridgePathOp x lam i t v_t = x i := ridgePathOp_ridgePathInv x hlam i ht (x i)
  have hxi_u : ⟪x i, u_t⟫ = ‖v_t‖ ^ 2 := by
    dsimp [u_t, v_t]; rw [← inner_ridgePathInv_left x hlam i ht, real_inner_self_eq_norm_sq]
  have hs_comm : ⟪v_t, x i⟫ = s_t := real_inner_comm v_t (x i) ▸ rfl
  have hu_comm : ⟪u_t, x i⟫ = ‖v_t‖ ^ 2 := (real_inner_comm (x i) u_t).trans hxi_u
  have hquad_v : s_t = (∑ j : Fin N, ⟪v_t, x j⟫ ^ 2) + lam * ‖v_t‖ ^ 2 - t * s_t ^ 2 := by
    have h := congr_arg (fun w ↦ ⟪w, v_t⟫) hAv
    rw [ridgePathOp_apply, inner_sub_left, inner_add_left, sum_inner, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    simp_rw [real_inner_smul_left, show ∀ j, ⟪x j, v_t⟫ = ⟪v_t, x j⟫ from fun j ↦
      real_inner_comm v_t (x j), ← sq] at h; rw [hs_comm] at h; exact h.symm
  have hquad_u : ‖v_t‖ ^ 2 =
      (∑ j : Fin N, ⟪v_t, x j⟫ * ⟪u_t, x j⟫) + lam * ⟪v_t, u_t⟫ - t * s_t * ‖v_t‖ ^ 2 := by
    have h := congr_arg (fun w ↦ ⟪w, u_t⟫) hAv
    rw [ridgePathOp_apply, inner_sub_left, inner_add_left, sum_inner, real_inner_smul_left,
      real_inner_smul_left] at h
    simp_rw [real_inner_smul_left, show ∀ j, ⟪x j, v_t⟫ = ⟪v_t, x j⟫ from fun j ↦
      real_inner_comm v_t (x j), show ∀ j, ⟪x j, u_t⟫ = ⟪u_t, x j⟫ from fun j ↦
      real_inner_comm u_t (x j)] at h
    rw [hu_comm, hs_comm, ← mul_assoc] at h; exact h.symm
  refine ⟨?_, ?_⟩
  · simp_rw [show ∀ j, a j ^ 2 = ⟪v_t, x j⟫ ^ 2 +
        if j = i then -2 * (t * s_t + 1) * s_t + (t * s_t + 1) ^ 2 else 0 from fun j ↦ by
      by_cases hj : j = i; { subst hj; simp [a, hs_comm]; ring }; { simp [a, hj] },
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; linarith
  · simp_rw [show ∀ j, a j * b j = ⟪v_t, x j⟫ * ⟪u_t, x j⟫ +
        if j = i then ((s_t - (t * s_t + 1)) * (1 - t) - s_t) * ‖v_t‖ ^ 2 else 0 from fun j ↦ by
      by_cases hj : j = i; { subst hj; simp [a, b, hs_comm, hu_comm]; ring }; { simp [a, b, hj] },
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; linarith

private theorem abs_ridge_det_quad_le {R lam wnorm nv s a0 b0 : ℝ} (hR : 0 ≤ R) (hw : 0 ≤ wnorm)
    (hnv : 0 ≤ nv) (hvn : nv ≤ R / lam) (hs0 : 0 ≤ s) (hs1 : s ≤ R ^ 2 / lam)
    (ha : |a0| ≤ R * wnorm) (hb : |b0| ≤ R / lam * wnorm) :
    |2 * (a0 ^ 2 * nv ^ 2 + 2 * s * a0 * b0)| ≤ 2 * (3 * R ^ 4 / lam ^ 2 * wnorm ^ 2) := by
  have hR2lam : 0 ≤ R ^ 2 / lam := by rw [sq, mul_div_assoc]; exact mul_nonneg hR (hnv.trans hvn)
  have hp1 : a0 ^ 2 * nv ^ 2 ≤ R ^ 4 / lam ^ 2 * wnorm ^ 2 :=
    (mul_le_mul (sq_abs a0 ▸ pow_le_pow_left₀ (abs_nonneg _) ha 2)
      (pow_le_pow_left₀ hnv hvn 2) (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hp2 : |2 * s * a0 * b0| ≤ 2 * (R ^ 4 / lam ^ 2 * wnorm ^ 2) := by
    rw [show 2 * s * a0 * b0 = (2 * s) * (a0 * b0) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * s), abs_mul]
    exact (mul_le_mul (by linarith : 2 * s ≤ 2 * (R ^ 2 / lam))
      (mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hR hw))
      (by positivity) (mul_nonneg (by norm_num) hR2lam)).trans_eq (by ring)
  have htri := abs_add_le (a0 ^ 2 * nv ^ 2) (2 * s * a0 * b0)
  rw [abs_of_nonneg (by positivity : 0 ≤ a0 ^ 2 * nv ^ 2)] at htri
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [show 3 * R ^ 4 / lam ^ 2 *
    wnorm ^ 2 = R ^ 4 / lam ^ 2 * wnorm ^ 2 + 2 * (R ^ 4 / lam ^ 2 * wnorm ^ 2) by ring]

private theorem abs_ridge_noise_quad_le {t s n2 lnv lvu : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hs : 0 ≤ s) (hn2 : 0 ≤ n2) (hlnv0 : 0 ≤ lnv) (hlnv1 : lnv ≤ s) (hlvu0 : 0 ≤ lvu)
    (hlvu1 : lvu ≤ n2) :
    |n2 * (1 + (4 * t - 1) * s - 3 * (t * (1 - t)) * s ^ 2 - lnv) - 2 * s * lvu| ≤
      n2 * (1 + 19 / 4 * s + 3 / 4 * s ^ 2) := by
  have ht01 : 0 ≤ t * (1 - t) ∧ t * (1 - t) ≤ 1 / 4 :=
    ⟨mul_nonneg ht0 (sub_nonneg.mpr ht1), by nlinarith [sq_nonneg (t - 1 / 2)]⟩
  have h1 : -s ≤ (4 * t - 1) * s ∧ (4 * t - 1) * s ≤ 3 * s :=
    ⟨by nlinarith, mul_le_mul_of_nonneg_right (by linarith) hs⟩
  have hm_lo := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg s] :
    1 - 2 * s - 3 / 4 * s ^ 2 ≤ 1 + (4 * t - 1) * s - 3 * (t * (1 - t)) * s ^ 2 - lnv) hn2
  have hm_hi := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg s] :
    1 + (4 * t - 1) * s - 3 * (t * (1 - t)) * s ^ 2 - lnv ≤ 1 + 3 * s) hn2
  have hvu : 0 ≤ 2 * s * lvu ∧ 2 * s * lvu ≤ 2 * s * n2 :=
    ⟨by positivity, mul_le_mul_of_nonneg_left hlvu1 (by positivity)⟩
  rw [abs_le]; constructor <;> linarith [mul_nonneg hs hn2, mul_nonneg (sq_nonneg s) hn2]

/-- Uniform expected curvature bound: for every `i : Fin N` and `t ∈ [0, 1]`,
`|E_η[f_i''(t)]| ≤ ridgeCurvatureConst R_feat lam σ w_star`. -/
theorem abs_integral_deriv2_pathTestLoss_ridge_le {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam R_feat : ℝ} (hlam : 0 < lam)
    (hx : ∀ j, ‖x j‖ ≤ R_feat) (σ : ℝ) (i : Fin N) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |∫ η : Fin N → ℝ, deriv (deriv (pathTestLoss ridgeLoss ridgeRegularizer P_test lam
        (ridgeSample x w_star η) i)) t ∂(ridgeNoiseMeasure N σ)| ≤
      ridgeCurvatureConst R_feat lam σ w_star := by
  let v_t := ridgePathInv x lam i t (x i); let s_t := ⟪x i, v_t⟫
  let u_t := ridgePathInv x lam i t v_t; let a₀ := -lam * ⟪v_t, w_star⟫
  let a : Fin N → ℝ := fun j ↦ ⟪v_t, x j⟫ - if j = i then t * s_t + 1 else 0
  let b₀ := -lam * ⟪w_star, u_t⟫
  let b : Fin N → ℝ := fun j ↦ (if j = i then 1 - t else 1) * ⟪u_t, x j⟫
  have hint_eq : (∫ η : Fin N → ℝ, deriv (deriv (pathTestLoss ridgeLoss ridgeRegularizer P_test
      lam (ridgeSample x w_star η) i)) t ∂(ridgeNoiseMeasure N σ)) =
      2 * (a₀ ^ 2 * ‖v_t‖ ^ 2 + 2 * s_t * a₀ * b₀) + 2 * σ ^ 2 *
        (‖v_t‖ ^ 2 * ∑ j : Fin N, a j ^ 2 + 2 * s_t * ∑ j : Fin N, a j * b j) := by
    simp_rw [deriv2_pathTestLoss_ridge_affine_eq hTest x hlam i ht.2]
    rw [integral_const_mul, integral_add
      ((integrable_affine_sq_ridgeNoiseMeasure N σ a₀ a).const_mul (‖v_t‖ ^ 2))
      ((integrable_affine_mul_affine_ridgeNoiseMeasure N σ a₀ b₀ a b).const_mul (2 * s_t)),
      integral_const_mul, integral_const_mul, integral_affine_sq_ridgeNoiseMeasure,
      integral_affine_mul_affine_ridgeNoiseMeasure]; ring
  have hR : 0 ≤ R_feat := (norm_nonneg (x i)).trans (hx i)
  have hv_le : ‖v_t‖ ≤ R_feat / lam := (norm_ridgePathInv_apply_le x hlam i ht.2 (x i)).trans
    (div_le_div_of_nonneg_right (hx i) hlam.le)
  have hcoerc_v := coercive_ridgePathInv_of_le_one x hlam i ht.2 (x i)
  have hs_nn : 0 ≤ s_t := (mul_nonneg hlam.le (sq_nonneg _)).trans hcoerc_v.1
  have hs_le : s_t ≤ R_feat ^ 2 / lam := ((real_inner_le_norm (x i) v_t).trans
    (mul_le_mul (hx i) hv_le (norm_nonneg _) hR)).trans_eq (by ring)
  have hu_le : ‖u_t‖ ≤ R_feat / lam ^ 2 := ((norm_ridgePathInv_apply_le x hlam i ht.2 v_t).trans
    (div_le_div_of_nonneg_right hv_le hlam.le)).trans_eq (by ring)
  have ha0_le : |a₀| ≤ R_feat * ‖w_star‖ := by
    dsimp [a₀]; rw [abs_mul, abs_neg, abs_of_pos hlam]
    exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm v_t w_star).trans
      (mul_le_mul_of_nonneg_right hv_le (norm_nonneg w_star))) hlam.le).trans_eq (by field_simp)
  have hb0_le : |b₀| ≤ R_feat / lam * ‖w_star‖ := by
    dsimp [b₀]; rw [abs_mul, abs_neg, abs_of_pos hlam]
    exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm w_star u_t).trans
      (mul_le_mul_of_nonneg_left hu_le (norm_nonneg w_star))) hlam.le).trans_eq (by field_simp)
  have hdet := abs_ridge_det_quad_le hR (norm_nonneg w_star) (norm_nonneg v_t)
    hv_le hs_nn hs_le ha0_le hb0_le
  obtain ⟨hsum_aa, hsum_ab⟩ := ridgePathInv_noise_sums_eq x hlam i ht.2
  have hcoerc_u := coercive_ridgePathInv_of_le_one x hlam i ht.2 v_t
  have hlamvu_le : lam * ⟪v_t, u_t⟫ ≤ ‖v_t‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left ((real_inner_le_norm v_t u_t).trans (mul_le_mul_of_nonneg_left
      (norm_ridgePathInv_apply_le x hlam i ht.2 v_t) (norm_nonneg _))) hlam.le).trans_eq
      (by field_simp)
  have hnoise_abs : |‖v_t‖ ^ 2 * ∑ j : Fin N, a j ^ 2 + 2 * s_t * ∑ j : Fin N, a j * b j| ≤
      ‖v_t‖ ^ 2 * (1 + 19 / 4 * s_t + 3 / 4 * s_t ^ 2) := by
    rw [show ‖v_t‖ ^ 2 * ∑ j : Fin N, a j ^ 2 + 2 * s_t * ∑ j : Fin N, a j * b j =
        ‖v_t‖ ^ 2 * (1 + (4 * t - 1) * s_t - 3 * (t * (1 - t)) * s_t ^ 2 - lam * ‖v_t‖ ^ 2) -
          2 * s_t * (lam * ⟪v_t, u_t⟫) by rw [hsum_aa, hsum_ab]; ring]
    exact abs_ridge_noise_quad_le ht.1 ht.2 hs_nn (sq_nonneg _) (by positivity) hcoerc_v.1
      (mul_nonneg hlam.le ((mul_nonneg hlam.le (sq_nonneg _)).trans hcoerc_u.1)) hlamvu_le
  have hnoise_R : ‖v_t‖ ^ 2 * (1 + 19 / 4 * s_t + 3 / 4 * s_t ^ 2) ≤
      R_feat ^ 2 / lam ^ 2 + 19 / 4 * (R_feat ^ 4 / lam ^ 3) + 3 / 4 * (R_feat ^ 6 / lam ^ 4) := by
    have hv_sq : ‖v_t‖ ^ 2 ≤ R_feat ^ 2 / lam ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hv_le 2).trans_eq (by ring)
    have hs_sq : s_t ^ 2 ≤ R_feat ^ 4 / lam ^ 2 :=
      (pow_le_pow_left₀ hs_nn hs_le 2).trans_eq (by ring)
    exact (mul_le_mul hv_sq (by linarith : 1 + 19 / 4 * s_t + 3 / 4 * s_t ^ 2 ≤
      1 + 19 / 4 * (R_feat ^ 2 / lam) + 3 / 4 * (R_feat ^ 4 / lam ^ 2))
      (by positivity) (by positivity)).trans_eq (by ring)
  have hnoise := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hnoise_abs.trans hnoise_R)
    (sq_nonneg σ)) (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_assoc, ← abs_of_nonneg (by positivity : 0 ≤ 2 * σ ^ 2), ← abs_mul] at hnoise
  rw [hint_eq, ridgeCurvatureConst_def]
  exact (abs_add_le _ _).trans ((add_le_add hdet hnoise).trans_eq (by ring))

/-! ### Expected Beneficial Deletion for Ridge Regression and Corollary 2 -/

private theorem integrable_pathTestLoss_ridge {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ)
    (i : Fin N) {t : ℝ} (ht : t ≤ 1) :
    Integrable (fun η : Fin N → ℝ ↦
      pathTestLoss ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η) i t)
      (ridgeNoiseMeasure N σ) := by
  let u := -(lam • ridgePathInv x lam i t w_star)
  let v := fun j : Fin N ↦ (if j = i then 1 - t else 1) • ridgePathInv x lam i t (x j)
  rw [show (fun η : Fin N → ℝ ↦ pathTestLoss ridgeLoss ridgeRegularizer P_test lam
      (ridgeSample x w_star η) i t) = fun η ↦ ‖u + ∑ j : Fin N, η j • v j‖ ^ 2 from
    funext fun η ↦ by
      rw [pathTestLoss_apply, testRisk_ridgeLoss_eq hTest, pathMinimizer_ridge_sub_eq x w_star
        hlam η i ht, ridgePathNoiseVec_apply, map_sub, map_sub, map_sum]; simp_rw [map_smul]
      simp_rw [show ∀ j : Fin N, η j • v j = η j • ridgePathInv x lam i t (x j) -
        if j = i then t • (η i • ridgePathInv x lam i t (x i)) else 0 from fun j ↦ by
          by_cases hj : j = i; { subst hj; simp [v, sub_smul, smul_sub, smul_smul,
            mul_comm (η j) t] }; { simp [v, hj] },
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [sub_eq_add_neg, add_comm]]
  exact integrable_norm_add_sum_smul_sq_ridgeNoiseMeasure σ u v

/-- The full-sample ridge test risk `η ↦ L(ŵ(η))` is integrable under `ridgeNoiseMeasure N σ`. -/
theorem integrable_testRisk_fullMinimizer_ridge {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ) :
    Integrable (fun η : Fin N → ℝ ↦
      testRisk ridgeLoss P_test
        (fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η)))
      (ridgeNoiseMeasure N σ) := by
  by_cases hN : N = 0
  · subst hN; have := isProbabilityMeasure_ridgeNoiseMeasure 0 σ
    exact (integrable_const _).congr (ae_of_all _ fun η ↦ by rw [Subsingleton.elim η 0])
  · have i0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
    simp_rw [← pathTestLoss_zero ridgeLoss ridgeRegularizer P_test lam _ i0]
    exact integrable_pathTestLoss_ridge hTest x hlam σ i0 zero_le_one

/-- The expected leave-one-out ridge test risk `η ↦ (1 / N) ∑_i L(ŵ_{-i}(η))` is integrable
under `ridgeNoiseMeasure N σ`. -/
theorem integrable_expectedDeletedTestLoss_ridge {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ) :
    Integrable (fun η : Fin N → ℝ ↦
      expectedDeletedTestLoss ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η))
      (ridgeNoiseMeasure N σ) := by
  simp_rw [expectedDeletedTestLoss_def, ← pathTestLoss_one ridgeLoss ridgeRegularizer P_test lam]
  exact (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_pathTestLoss_ridge hTest x hlam σ i le_rfl).const_mul _

private theorem fullMinimizer_sub_inner_affine {d N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w_star : EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin d)) :
    (fun η : Fin N → ℝ ↦
        ⟪fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) - w_star, y⟫) =
      fun η ↦ -lam * ⟪ridgeFullInv x lam w_star, y⟫ +
        ∑ j : Fin N, ⟪ridgeFullInv x lam (x j), y⟫ * η j := by
  funext η; rw [fullMinimizer_ridge_sub_eq x w_star hlam η, map_sub, map_sum, inner_sub_left,
    sum_inner]; simp_rw [map_smul, real_inner_smul_left, mul_comm (η _)]; ring

private theorem ridge_r0_affine {d N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w_star : EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (i : Fin N) :
    (fun η : Fin N → ℝ ↦
        ⟪fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) - w_star, x i⟫ -
          η i) =
      fun η ↦ -lam * ⟪ridgeFullInv x lam w_star, x i⟫ +
        ∑ j : Fin N, (⟪ridgeFullInv x lam (x j), x i⟫ - if j = i then 1 else 0) * η j := by
  funext η; rw [congr_fun (fullMinimizer_sub_inner_affine x w_star hlam (x i)) η]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]; ring

private theorem sum_deriv_pathTestLoss_ridge_zero {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (η : Fin N → ℝ) :
    (∑ i : Fin N, deriv (pathTestLoss ridgeLoss ridgeRegularizer P_test lam
        (ridgeSample x w_star η) i) 0) =
      -lam * deletionDescentScalar ridgeLoss ridgeRegularizer P_test lam
        (ridgeSample x w_star η) := by
  set w_hat := fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η)
  set d₀ := w_hat - w_star
  have hvec : (∑ i : Fin N, (⟪d₀, x i⟫ - η i) • x i) = (-lam) • w_hat := by
    have hA : (∑ j : Fin N, ⟪x j, d₀⟫ • x j) + lam • d₀ =
        (∑ j : Fin N, η j • x j) - lam • w_star := by
      have hd : d₀ = ridgeFullInv x lam ((∑ j : Fin N, η j • x j) - lam • w_star) :=
        fullMinimizer_ridge_sub_eq x w_star hlam η
      rw [← ridgeFullOp_apply x lam d₀, hd, ridgeFullOp_ridgeFullInv x hlam]
    simp_rw [sub_smul, show ∀ i : Fin N, ⟪d₀, x i⟫ = ⟪x i, d₀⟫ from fun i ↦
      real_inner_comm (x i) d₀, Finset.sum_sub_distrib]
    rw [eq_sub_of_add_eq hA, ← sub_add_cancel w_hat w_star]; simp only [smul_add, neg_smul]; abel
  simp_rw [fun i ↦ show deriv (pathTestLoss ridgeLoss ridgeRegularizer P_test lam
      (ridgeSample x w_star η) i) 0 = 2 * (⟪d₀, x i⟫ - η i) * ⟪ridgeFullInv x lam d₀, x i⟫ by
    rw [(hasDerivAt_pathTestLoss_ridge_zero hTest x hlam η i).deriv,
      inner_ridgeFullInv_left x hlam]]
  rw [show (∑ i : Fin N, 2 * (⟪d₀, x i⟫ - η i) * ⟪ridgeFullInv x lam d₀, x i⟫) =
      2 * ⟪ridgeFullInv x lam d₀, ∑ i : Fin N, (⟪d₀, x i⟫ - η i) • x i⟫ by
    rw [inner_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right]; ring, hvec, real_inner_smul_right,
    deletionDescentScalar_ridge_eq hTest x hlam η, inner_ridgeFullInv_left x hlam]; ring

private theorem integrable_deriv_pathTestLoss_ridge_zero {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ) (i : Fin N) :
    Integrable (fun η : Fin N → ℝ ↦
      deriv (pathTestLoss ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η) i) 0)
      (ridgeNoiseMeasure N σ) := by
  let v₀ := ridgeFullInv x lam (x i)
  rw [show (fun η : Fin N → ℝ ↦ deriv (pathTestLoss ridgeLoss ridgeRegularizer P_test lam
      (ridgeSample x w_star η) i) 0) = fun η ↦ 2 * ((-lam * ⟪ridgeFullInv x lam w_star, x i⟫ +
      ∑ j : Fin N, (⟪ridgeFullInv x lam (x j), x i⟫ - if j = i then 1 else 0) * η j) *
      (-lam * ⟪ridgeFullInv x lam w_star, v₀⟫ +
      ∑ k : Fin N, ⟪ridgeFullInv x lam (x k), v₀⟫ * η k)) from funext fun η ↦ by
    rw [(hasDerivAt_pathTestLoss_ridge_zero hTest x hlam η i).deriv,
      ← congr_fun (ridge_r0_affine x w_star hlam i) η,
      ← congr_fun (fullMinimizer_sub_inner_affine x w_star hlam v₀) η]; ring]
  exact (integrable_affine_mul_affine_ridgeNoiseMeasure N σ _ _ _ _).const_mul 2

private theorem hasDerivAt_phi_pt (s₀ t : ℝ) (hden : 1 - t * s₀ ≠ 0) :
    HasDerivAt (fun s ↦ s / (1 - s * s₀)) (1 / (1 - t * s₀) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s * s₀) (-s₀) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul_const s₀)).congr_deriv (by ring)
  exact ((hasDerivAt_id t).div h1 hden).congr_deriv (by simp only [id_eq]; field_simp; ring)

private theorem hasDerivAt_phi'_pt (s₀ t : ℝ) (hden : 1 - t * s₀ ≠ 0) :
    HasDerivAt (fun s ↦ 1 / (1 - s * s₀) ^ 2) (2 * s₀ / (1 - t * s₀) ^ 3) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s * s₀) (-s₀) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul_const s₀)).congr_deriv (by ring)
  have hpow : HasDerivAt (fun s : ℝ ↦ (1 - s * s₀) ^ 2) (2 * (1 - t * s₀) * (-s₀)) t :=
    (h1.pow 2).congr_deriv (by ring)
  simp_rw [one_div]; exact (hpow.inv (pow_ne_zero 2 hden)).congr_deriv (by field_simp)

private theorem expected_pathTestLoss_sub_le {d N : ℕ}
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam R_feat : ℝ} (hlam : 0 < lam)
    (hx : ∀ j, ‖x j‖ ≤ R_feat) (σ : ℝ) (i : Fin N) :
    (∫ η : Fin N → ℝ, pathTestLoss ridgeLoss ridgeRegularizer P_test lam
        (ridgeSample x w_star η) i 1 ∂(ridgeNoiseMeasure N σ)) -
      (∫ η : Fin N → ℝ, pathTestLoss ridgeLoss ridgeRegularizer P_test lam
        (ridgeSample x w_star η) i 0 ∂(ridgeNoiseMeasure N σ)) ≤
      (∫ η : Fin N → ℝ, deriv (pathTestLoss ridgeLoss ridgeRegularizer P_test lam
        (ridgeSample x w_star η) i) 0 ∂(ridgeNoiseMeasure N σ)) +
      ridgeCurvatureConst R_feat lam σ w_star / 2 := by
  let P := ridgeNoiseMeasure N σ; let v₀ := ridgeFullInv x lam (x i); let s₀ := ⟪x i, v₀⟫
  have hle_den : ∀ t ≤ (1 : ℝ), t * s₀ < 1 := fun t ht ↦ by
    obtain ⟨hs0_nn, hs0_lt⟩ := leverage_ridgeFullInv_bounds x hlam i
    linarith [mul_le_mul_of_nonneg_right ht hs0_nn]
  have hden : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - t * s₀ ≠ 0 := fun t ht ↦ by linarith [hle_den t ht.2]
  let d₀ := fun η ↦ fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η) - w_star
  let r₀ := fun η ↦ ⟪d₀ η, x i⟫ - η i; let f₀ := fun η ↦ ‖d₀ η‖ ^ 2
  let f₁ := fun η ↦ 2 * r₀ η * ⟪d₀ η, v₀⟫; let f₂ := fun η ↦ r₀ η ^ 2 * ‖v₀‖ ^ 2
  have hf₀_int : Integrable f₀ P := (integrable_pathTestLoss_ridge hTest x hlam σ i
    zero_le_one).congr (ae_of_all _ fun η ↦ by
      dsimp [f₀, d₀]; rw [pathTestLoss_zero, testRisk_ridgeLoss_eq hTest])
  have hf₁_int : Integrable f₁ P := (integrable_deriv_pathTestLoss_ridge_zero hTest x hlam σ
    i).congr (ae_of_all _ fun η ↦ (hasDerivAt_pathTestLoss_ridge_zero hTest x hlam η i).deriv)
  have hf₂_int : Integrable f₂ P := by
    rw [show f₂ = fun η ↦ ‖v₀‖ ^ 2 * (-lam * ⟪ridgeFullInv x lam w_star, x i⟫ +
        ∑ j : Fin N, (⟪ridgeFullInv x lam (x j), x i⟫ - if j = i then 1 else 0) * η j) ^ 2 from
      funext fun η ↦ by
        dsimp [f₂, r₀, d₀]; rw [← congr_fun (ridge_r0_affine x w_star hlam i) η]; ring]
    exact (integrable_affine_sq_ridgeNoiseMeasure N σ _ _).const_mul (‖v₀‖ ^ 2)
  let A₀ := ∫ η, f₀ η ∂P; let A₁ := ∫ η, f₁ η ∂P; let A₂ := ∫ η, f₂ η ∂P
  let φ : ℝ → ℝ := fun t ↦ t / (1 - t * s₀); let φ' : ℝ → ℝ := fun t ↦ 1 / (1 - t * s₀) ^ 2
  let φ'' : ℝ → ℝ := fun t ↦ 2 * s₀ / (1 - t * s₀) ^ 3
  let h : ℝ → ℝ := fun t ↦ A₀ + A₁ * φ t + A₂ * φ t ^ 2
  let h' : ℝ → ℝ := fun t ↦ A₁ * φ' t + A₂ * (2 * (φ t * φ' t))
  let h'' : ℝ → ℝ := fun t ↦ A₁ * φ'' t + A₂ * (2 * (φ' t * φ' t + φ t * φ'' t))
  have hg_eq : ∀ t ≤ (1 : ℝ), (∫ η : Fin N → ℝ, pathTestLoss ridgeLoss ridgeRegularizer P_test lam
      (ridgeSample x w_star η) i t ∂P) = h t := fun t ht ↦ by
    have hg1 : Integrable (fun η ↦ f₀ η + f₁ η * φ t) P := hf₀_int.add (hf₁_int.mul_const (φ t))
    rw [show (fun η ↦ pathTestLoss ridgeLoss ridgeRegularizer P_test lam
        (ridgeSample x w_star η) i t) = fun η ↦ (f₀ η + f₁ η * φ t) + f₂ η * φ t ^ 2 from
      funext fun η ↦ pathTestLoss_ridge_eq_quad_rational hTest x hlam η i
        (lt_add_of_le_of_pos ht (by positivity)) (hle_den t ht),
      integral_add hg1 (hf₂_int.mul_const _), integral_add hf₀_int (hf₁_int.mul_const _),
      integral_mul_const, integral_mul_const]
  have hh_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h (h' t) t := fun t ht ↦ by
    have hphi := hasDerivAt_phi_pt s₀ t (hden t (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht))
    exact (((hasDerivAt_const t A₀).add (hphi.const_mul A₁)).add
      ((hphi.pow 2).const_mul A₂)).congr_deriv (by ring)
  have hh'_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h' (h'' t) t := fun t ht ↦ by
    have hd := hden t (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
    exact ((hasDerivAt_phi'_pt s₀ t hd).const_mul A₁).add ((((hasDerivAt_phi_pt s₀ t hd).mul
      (hasDerivAt_phi'_pt s₀ t hd)).const_mul 2).const_mul A₂)
  have hh''_cont : ContinuousOn h'' (Set.Icc (0 : ℝ) 1) := by
    have hdc : ContinuousOn (fun t : ℝ ↦ 1 - t * s₀) (Set.Icc 0 1) :=
      continuousOn_const.sub (continuousOn_id.mul continuousOn_const)
    have hp2 : ContinuousOn φ' (Set.Icc 0 1) :=
      continuousOn_const.div (hdc.pow 2) fun t ht ↦ pow_ne_zero 2 (hden t ht)
    have hp3 : ContinuousOn φ'' (Set.Icc 0 1) :=
      continuousOn_const.div (hdc.pow 3) fun t ht ↦ pow_ne_zero 3 (hden t ht)
    exact (continuousOn_const.mul hp3).add (continuousOn_const.mul (continuousOn_const.mul
      ((hp2.mul hp2).add ((continuousOn_id.div hdc hden).mul hp3))))
  have hh'_cont : ContinuousOn h' (Set.Icc (0 : ℝ) 1) := fun t ht ↦
    (hh'_deriv t (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)).continuousAt.continuousWithinAt
  have hu_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t :=
    fun t _ ↦ ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hh'_deriv
    intervalIntegrable_const (hh''_cont.intervalIntegrable_of_Icc zero_le_one)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hh_deriv
    (hh'_cont.intervalIntegrable_of_Icc zero_le_one)
  simp only [sub_self, zero_mul, sub_zero, one_mul, zero_sub, neg_mul,
    intervalIntegral.integral_neg, sub_neg_eq_add] at hibp
  have hh0_eq : h' 0 = ∫ η : Fin N → ℝ, deriv (pathTestLoss ridgeLoss ridgeRegularizer P_test lam
      (ridgeSample x w_star η) i) 0 ∂P := by
    simp_rw [fun η ↦ (hasDerivAt_pathTestLoss_ridge_zero hTest x hlam η i).deriv]
    dsimp [h', φ, φ', A₁]; norm_num; rfl
  have hh''_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, h'' t = ∫ η : Fin N → ℝ, deriv (deriv (pathTestLoss
      ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η) i)) t ∂P := fun t ht ↦ by
    simp_rw [fun η ↦ show deriv (deriv (pathTestLoss ridgeLoss ridgeRegularizer P_test lam
        (ridgeSample x w_star η) i)) t = f₁ η * φ'' t + f₂ η * (2 * (φ' t * φ' t + φ t * φ'' t))
      by rw [(hasDerivAt_deriv_pathTestLoss_ridge_of_le_one hTest x hlam η i ht.2).deriv]; dsimp
           [f₁, f₂, φ, φ', φ'']; ring]
    rw [integral_add (hf₁_int.mul_const _) (hf₂_int.mul_const _), integral_mul_const,
      integral_mul_const]
  have hmono : (∫ t in (0 : ℝ)..1, (1 - t) * h'' t) ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * ridgeCurvatureConst R_feat lam σ w_star :=
    intervalIntegral.integral_mono_on zero_le_one
      (((continuousOn_const.sub continuousOn_id).mul hh''_cont).intervalIntegrable_of_Icc
        zero_le_one) (((continuousOn_const.sub continuousOn_id).mul
        continuousOn_const).intervalIntegrable_of_Icc zero_le_one) fun t ht ↦
      mul_le_mul_of_nonneg_left (hh''_eq t ht ▸ (le_abs_self _).trans
        (abs_integral_deriv2_pathTestLoss_ridge_le hTest x hlam hx σ i ht)) (sub_nonneg.mpr ht.2)
  have hhalf : ∫ t in (0 : ℝ)..1, (1 - t) * ridgeCurvatureConst R_feat lam σ w_star =
      ridgeCurvatureConst R_feat lam σ w_star / 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun t ↦ 1 - t) (fun t ht ↦
      ((((hu_deriv t ht).pow 2).neg).div_const 2).congr_deriv (by ring))
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_mul_const]; norm_num at h; rw [h]; ring
  rw [hg_eq 1 le_rfl, hg_eq 0 zero_le_one, ← hh0_eq]; linarith

/-- Expected test-loss bound for uniform single-example deletion in ridge regression:
`E_η[L_del(η)] - E_η[L(ŵ(η))] ≤ -(λ / N) ridgeExpectedDescentScalar + C / 2`. -/
theorem expected_deletionLossDiff_ridge_le {d N : ℕ} (hN : 0 < N)
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam R_feat : ℝ} (hlam : 0 < lam)
    (hx : ∀ i, ‖x i‖ ≤ R_feat) (σ : ℝ) :
    (∫ η : Fin N → ℝ,
        expectedDeletedTestLoss ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η)
        ∂(ridgeNoiseMeasure N σ)) -
      (∫ η : Fin N → ℝ,
        testRisk ridgeLoss P_test
          (fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η))
        ∂(ridgeNoiseMeasure N σ)) ≤
      -(lam / (N : ℝ)) * ridgeExpectedDescentScalar x w_star lam σ +
        ridgeCurvatureConst R_feat lam σ w_star / 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let P := ridgeNoiseMeasure N σ; let S := ridgeSample x w_star
  let F : Fin N → ℝ → ℝ :=
    fun i t ↦ ∫ η, pathTestLoss ridgeLoss ridgeRegularizer P_test lam (S η) i t ∂P
  have hdel_eq : (∫ η, expectedDeletedTestLoss ridgeLoss ridgeRegularizer P_test lam (S η) ∂P) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, F i 1 := by
    simp_rw [expectedDeletedTestLoss_def, ← pathTestLoss_one ridgeLoss ridgeRegularizer P_test lam]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_pathTestLoss_ridge hTest x hlam σ i le_rfl]
  have hfull_eq : (∫ η, testRisk ridgeLoss P_test (fullMinimizer ridgeLoss ridgeRegularizer lam
      (S η)) ∂P) = (N : ℝ)⁻¹ * ∑ i : Fin N, F i 0 := by
    simp_rw [F, pathTestLoss_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hN_pos.ne', one_mul]
  have hsum_le : (∑ i : Fin N, (F i 1 - F i 0)) ≤ (∑ i : Fin N, ∫ η, deriv (pathTestLoss
      ridgeLoss ridgeRegularizer P_test lam (S η) i) 0 ∂P) +
      (N : ℝ) * (ridgeCurvatureConst R_feat lam σ w_star / 2) := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        expected_pathTestLoss_sub_le hTest x hlam hx σ i
  have hsum_deriv : (∑ i : Fin N, ∫ η, deriv (pathTestLoss ridgeLoss ridgeRegularizer P_test lam
      (S η) i) 0 ∂P) = -lam * ridgeExpectedDescentScalar x w_star lam σ := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_deriv_pathTestLoss_ridge_zero hTest x hlam σ i]
    simp_rw [sum_deriv_pathTestLoss_ridge_zero hTest x hlam]
    rw [integral_const_mul, integral_deletionDescentScalar_ridge hTest x hlam σ]
  rw [hdel_eq, hfull_eq, ← mul_sub, ← Finset.sum_sub_distrib]
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)
  rw [hsum_deriv, mul_add] at hmul_le
  linarith [show (N : ℝ)⁻¹ * ((N : ℝ) * (ridgeCurvatureConst R_feat lam σ w_star / 2)) =
      ridgeCurvatureConst R_feat lam σ w_star / 2 by field_simp [hN_pos.ne'],
    show (N : ℝ)⁻¹ * (-lam * ridgeExpectedDescentScalar x w_star lam σ) =
      -(lam / (N : ℝ)) * ridgeExpectedDescentScalar x w_star lam σ by ring]

/-- Beneficial single-example deletion in expectation for ridge regression whenever
`λ E_η[D(η)] > C N / 2`. -/
theorem beneficial_deletion_ridge_of_condition {d N : ℕ} (hN : 0 < N)
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {lam R_feat : ℝ} (hlam : 0 < lam)
    (hx : ∀ i, ‖x i‖ ≤ R_feat) (σ : ℝ)
    (hcond : ridgeCurvatureConst R_feat lam σ w_star * (N : ℝ) / 2 <
      lam * ridgeExpectedDescentScalar x w_star lam σ) :
    (∫ η : Fin N → ℝ,
        expectedDeletedTestLoss ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η)
        ∂(ridgeNoiseMeasure N σ)) <
      ∫ η : Fin N → ℝ,
        testRisk ridgeLoss P_test
          (fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η))
        ∂(ridgeNoiseMeasure N σ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlt := div_lt_div_of_pos_right hcond hN_pos
  rw [div_right_comm _ 2, mul_div_cancel_right₀ _ hN_pos.ne', mul_div_right_comm] at hlt
  linarith [expected_deletionLossDiff_ridge_le hN hTest x hlam hx σ]

/-- Under the sphere norm assumption `‖x_i‖ = R_feat`, the spectral, regularization-range, and
SNR bounds imply `λ E_η[D(η)] > C N / 2`. -/
theorem ridge_condition_of_snr_bounds {d N : ℕ} [NeZero d] (hN : 0 < N)
    {R_feat lam σ k₁ k₂ k₃ : ℝ} (hR : 0 < R_feat) (hσ : 0 < σ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hgap : 0 < ridgeThresholdGap k₁ k₂ k₃)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ = R_feat)
    {w_star : EuclideanSpace ℝ (Fin d)}
    (hlam_lo : max (ridgeMaxEigenvalue x / (k₁ * R_feat ^ 2))
      (max (19 / (4 * k₂)) √(3 / (4 * k₂))) < lam / R_feat ^ 2)
    (hlam_hi : lam * ‖w_star‖ ^ 2 < k₃ * σ ^ 2)
    (hsnr : ridgeSNR R_feat w_star σ < (1 / 3 : ℝ) * ridgeThresholdGap k₁ k₂ k₃) :
    ridgeCurvatureConst R_feat lam σ w_star * (N : ℝ) / 2 <
      lam * ridgeExpectedDescentScalar x w_star lam σ := by
  have hR2 : 0 < R_feat ^ 2 := sq_pos_of_pos hR; have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hk2_lo : 19 / (4 * k₂) < lam / R_feat ^ 2 :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hlam_lo
  have hk2_sqrt : √(3 / (4 * k₂)) < lam / R_feat ^ 2 :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hlam_lo
  have hlam : 0 < lam := (div_pos_iff_of_pos_right hR2).mp (lt_trans (by positivity) hk2_lo)
  have h1k3 : 0 < 1 - k₃ := by
    rw [ridgeThresholdGap_apply] at hgap; have h1k := pow_pos (by linarith : 0 < 1 + k₁) 3
    nlinarith [(lt_div_iff₀ h1k).mp (by linarith : 1 + 2 * k₂ < 2 * (1 - k₃) / (1 + k₁) ^ 3)]
  have hmumax_lt : ridgeMaxEigenvalue x < k₁ * lam := by
    have := (div_lt_iff₀ (mul_pos hk₁ hR2)).mp ((le_max_left _ _).trans_lt hlam_lo)
    nlinarith [show lam / R_feat ^ 2 * (k₁ * R_feat ^ 2) = k₁ * lam by field_simp [hR2.ne']]
  let hM := ridgeGramMatrix_isHermitian x; let μ := hM.eigenvalues; let u := hM.eigenvectorBasis
  have htrace : (∑ j : Fin d, μ j) = (N : ℝ) * R_feat ^ 2 := sum_eigenvalues_ridgeGramMatrix hx
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hex_pos : ∃ j₀ : Fin d, 0 < μ j₀ := by
    by_contra hno; push Not at hno
    have hsum0 : (∑ j : Fin d, μ j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ le_antisymm (hno j) (eigenvalues_ridgeGramMatrix_nonneg x j)
    rw [htrace] at hsum0; nlinarith
  have hw_proj : ∀ j : Fin d, ⟪u j, w_star⟫ ^ 2 ≤ ‖w_star‖ ^ 2 := fun j ↦ by
    simpa [hM.eigenvectorBasis.orthonormal.1 j, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (u j) w_star) 2
  let D' : ℝ := 2 * ((1 - k₃) * σ ^ 2 * ((N : ℝ) * R_feat ^ 2) / ((1 + k₁) * lam) ^ 3)
  have hD_lt : D' < ridgeExpectedDescentScalar x w_star lam σ := by
    rw [ridgeExpectedDescentScalar_def, show D' = 2 * ∑ j : Fin d, μ j / ((1 + k₁) * lam) ^ 3 *
      ((1 - k₃) * σ ^ 2) by dsimp [D']; rw [← Finset.sum_mul, ← Finset.sum_div, htrace]; ring]
    have hw_lt : ∀ j : Fin d, (1 - k₃) * σ ^ 2 < σ ^ 2 - lam * ⟪u j, w_star⟫ ^ 2 := fun j ↦ by
      linarith [hlam_hi, mul_le_mul_of_nonneg_left (hw_proj j) hlam.le]
    refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun j _ ↦ ?_) ?_) (by norm_num)
    · have hμ_nn := eigenvalues_ridgeGramMatrix_nonneg x j
      exact mul_le_mul (div_le_div_of_nonneg_left hμ_nn (pow_pos (by linarith) 3)
        (pow_le_pow_left₀ (by linarith) (by linarith [eigenvalues_le_ridgeMaxEigenvalue x j]) 3))
        (hw_lt j).le (mul_nonneg h1k3.le hσ2.le) (by positivity)
    · rcases hex_pos with ⟨j₀, hj₀⟩; have hμ₀ := eigenvalues_ridgeGramMatrix_nonneg x j₀
      exact ⟨j₀, Finset.mem_univ j₀, mul_lt_mul' (div_lt_div_of_pos_left hj₀
        (pow_pos (by linarith) 3) (pow_lt_pow_left₀
          (by linarith [eigenvalues_le_ridgeMaxEigenvalue x j₀]) (by linarith)
          (by norm_num : 3 ≠ 0))).le
        (hw_lt j₀) (mul_nonneg h1k3.le hσ2.le) (div_pos hj₀ (pow_pos (add_pos_of_nonneg_of_pos
          hμ₀ hlam) 3))⟩
  have hk2_1 : 19 / 4 * (R_feat ^ 2 / lam) < k₂ := by
    have := mul_lt_mul_of_pos_right ((lt_div_iff₀ hR2).mp hk2_lo) hk₂
    rw [mul_div_assoc', div_lt_iff₀ hlam]
    linarith [show 19 / (4 * k₂) * R_feat ^ 2 * k₂ = 19 / 4 * R_feat ^ 2 by field_simp [hk₂.ne']]
  have hk2_2 : 3 / 4 * (R_feat ^ 4 / lam ^ 2) < k₂ := by
    have hpow := pow_lt_pow_left₀ hk2_sqrt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rw [Real.sq_sqrt (by positivity), div_pow, show (R_feat ^ 2) ^ 2 = R_feat ^ 4 by ring] at hpow
    have := mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity : 0 < R_feat ^ 4)).mp hpow) hk₂
    rw [mul_div_assoc', div_lt_iff₀ (sq_pos_of_pos hlam)]
    linarith [show 3 / (4 * k₂) * R_feat ^ 4 * k₂ = 3 / 4 * R_feat ^ 4 by field_simp [hk₂.ne']]
  let C' : ℝ :=
    2 * (R_feat ^ 2 / lam ^ 2) * (3 * R_feat ^ 2 * ‖w_star‖ ^ 2 + σ ^ 2 * (1 + 2 * k₂))
  have hC_lt : ridgeCurvatureConst R_feat lam σ w_star < C' := by
    have hbr := mul_lt_mul_of_pos_left (by linarith : 1 + 19 / 4 * (R_feat ^ 2 / lam) +
      3 / 4 * (R_feat ^ 4 / lam ^ 2) < 1 + 2 * k₂) (div_pos hR2 (sq_pos_of_pos hlam))
    rw [ridgeCurvatureConst_def, show R_feat ^ 2 / lam ^ 2 + 19 / 4 * (R_feat ^ 4 / lam ^ 3) +
        3 / 4 * (R_feat ^ 6 / lam ^ 4) = R_feat ^ 2 / lam ^ 2 *
        (1 + 19 / 4 * (R_feat ^ 2 / lam) + 3 / 4 * (R_feat ^ 4 / lam ^ 2)) by ring,
      show C' = 2 * (3 * R_feat ^ 4 / lam ^ 2 * ‖w_star‖ ^ 2 +
        σ ^ 2 * (R_feat ^ 2 / lam ^ 2 * (1 + 2 * k₂))) by dsimp [C']; ring]
    linarith [mul_lt_mul_of_pos_left hbr hσ2]
  have hCD' : C' * (N : ℝ) / 2 < lam * D' := by
    have hsnr_mul : 3 * (R_feat ^ 2 * ‖w_star‖ ^ 2) < ridgeThresholdGap k₁ k₂ k₃ * σ ^ 2 := by
      rw [ridgeSNR_apply] at hsnr; linarith [(div_lt_iff₀ hσ2).mp hsnr]
    have hdiff : lam * D' - C' * (N : ℝ) / 2 = ((N : ℝ) * R_feat ^ 2 / lam ^ 2) *
        (ridgeThresholdGap k₁ k₂ k₃ * σ ^ 2 - 3 * (R_feat ^ 2 * ‖w_star‖ ^ 2)) := by
      dsimp [C', D']; rw [ridgeThresholdGap_apply]; field_simp [hlam.ne',
        (by linarith : 1 + k₁ ≠ 0)]; ring
    linarith [mul_pos (div_pos (mul_pos hN_pos hR2) (sq_pos_of_pos hlam)) (sub_pos.mpr hsnr_mul)]
  exact (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hC_lt hN_pos) (by norm_num)).trans
    (hCD'.trans (mul_lt_mul_of_pos_left hD_lt hlam))

/-- Division-free ridge-regression beneficial-deletion criterion valid even when `w_star = 0`,
replacing `lam / R_feat ^ 2 < k₃ / ridgeSNR R_feat w_star σ` by
`lam * ‖w_star‖ ^ 2 < k₃ * σ ^ 2`. -/
theorem corollary_ridge_beneficial_deletion_of_mul_lt {d N : ℕ} [NeZero d] (hN : 0 < N)
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    {R_feat lam σ k₁ k₂ k₃ : ℝ} (hR : 0 < R_feat) (hσ : 0 < σ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hgap : 0 < ridgeThresholdGap k₁ k₂ k₃) (hx : ∀ i, ‖x i‖ = R_feat)
    (hlam_lo : max (ridgeMaxEigenvalue x / (k₁ * R_feat ^ 2))
      (max (19 / (4 * k₂)) √(3 / (4 * k₂))) < lam / R_feat ^ 2)
    (hlam_hi : lam * ‖w_star‖ ^ 2 < k₃ * σ ^ 2)
    (hsnr : ridgeSNR R_feat w_star σ < (1 / 3 : ℝ) * ridgeThresholdGap k₁ k₂ k₃) :
    (∫ η : Fin N → ℝ,
        expectedDeletedTestLoss ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η)
        ∂(ridgeNoiseMeasure N σ)) <
      ∫ η : Fin N → ℝ,
        testRisk ridgeLoss P_test
          (fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η))
        ∂(ridgeNoiseMeasure N σ) :=
  beneficial_deletion_ridge_of_condition hN hTest x ((div_pos_iff_of_pos_right
    (sq_pos_of_pos hR)).mp (lt_trans (by positivity) (((le_max_left _ _).trans
      (le_max_right _ _)).trans_lt hlam_lo))) (fun i ↦ (hx i).le) σ
    (ridge_condition_of_snr_bounds hN hR hσ hk₁ hk₂ hgap hx hlam_lo hlam_hi hsnr)

/-- Under the spectral, regularization-range, and SNR conditions with `w_star ≠ 0` and clean
isotropic test distribution, uniform single-example data deletion strictly decreases the expected
population test loss averaged over Gaussian training label noise `η ~ N(0, σ² I_N)`. -/
theorem corollary_ridge_beneficial_deletion {d N : ℕ} [NeZero d] (hN : 0 < N)
    {P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {w_star : EuclideanSpace ℝ (Fin d)} (hw_star : w_star ≠ 0)
    (hTest : IsCleanIsotropicTestDist P_test w_star)
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    {R_feat lam σ k₁ k₂ k₃ : ℝ} (hR : 0 < R_feat) (hσ : 0 < σ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hgap : 0 < ridgeThresholdGap k₁ k₂ k₃) (hx : ∀ i, ‖x i‖ = R_feat)
    (hlam_lo : max (ridgeMaxEigenvalue x / (k₁ * R_feat ^ 2))
      (max (19 / (4 * k₂)) √(3 / (4 * k₂))) < lam / R_feat ^ 2)
    (hlam_hi : lam / R_feat ^ 2 < k₃ / ridgeSNR R_feat w_star σ)
    (hsnr : ridgeSNR R_feat w_star σ < (1 / 3 : ℝ) * ridgeThresholdGap k₁ k₂ k₃) :
    (∫ η : Fin N → ℝ,
        expectedDeletedTestLoss ridgeLoss ridgeRegularizer P_test lam (ridgeSample x w_star η)
        ∂(ridgeNoiseMeasure N σ)) <
      ∫ η : Fin N → ℝ,
        testRisk ridgeLoss P_test
          (fullMinimizer ridgeLoss ridgeRegularizer lam (ridgeSample x w_star η))
        ∂(ridgeNoiseMeasure N σ) := by
  have hsnr_pos : 0 < ridgeSNR R_feat w_star σ := by
    have := norm_pos_iff.mpr hw_star; rw [ridgeSNR_apply]; positivity
  have hlam_mul : lam * ‖w_star‖ ^ 2 < k₃ * σ ^ 2 := by
    have hmul := (lt_div_iff₀ hsnr_pos).mp hlam_hi; rw [ridgeSNR_apply] at hmul
    rw [show lam / R_feat ^ 2 * (R_feat ^ 2 * ‖w_star‖ ^ 2 / σ ^ 2) = lam * ‖w_star‖ ^ 2 / σ ^ 2
      by field_simp [hR.ne', hσ.ne']] at hmul; exact (div_lt_iff₀ (sq_pos_of_pos hσ)).mp hmul
  exact corollary_ridge_beneficial_deletion_of_mul_lt hN hTest x hR hσ hk₁ hk₂ hgap hx hlam_lo
    hlam_mul hsnr

/-- Exact rational evaluation `ridgeThresholdGap (1 / 20) (1 / 10) (1 / 20) = 20434 / 46305`. -/
theorem ridgeThresholdGap_explicit :
    ridgeThresholdGap (1 / 20 : ℝ) (1 / 10 : ℝ) (1 / 20 : ℝ) = 20434 / 46305 := by
  norm_num [ridgeThresholdGap_apply]

/-- Strict decimal enclosure `0.44 < ridgeThresholdGap (1 / 20) (1 / 10) (1 / 20) < 0.45`. -/
theorem ridgeThresholdGap_explicit_bounds :
    (0.44 : ℝ) < ridgeThresholdGap (1 / 20 : ℝ) (1 / 10 : ℝ) (1 / 20 : ℝ) ∧
      ridgeThresholdGap (1 / 20 : ℝ) (1 / 10 : ℝ) (1 / 20 : ℝ) < 0.45 := by
  rw [ridgeThresholdGap_explicit]; norm_num

end Papers.arxiv_2605_00298
