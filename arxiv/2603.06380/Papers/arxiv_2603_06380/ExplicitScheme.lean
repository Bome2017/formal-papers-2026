module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhisek Ganguly, Santosh Ansumali, and Sauro Succi, "Kinetic-based regularization: Learning spatial
derivatives and PDE applications", arXiv:2603.06380, https://arxiv.org/abs/2603.06380v1. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2603_06380/README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.NonuniformThreePoint
public import Papers.arxiv_2603_06380.KernelMoments
public import Papers.arxiv_2603_06380.QuadraticModel
public import Papers.arxiv_2603_06380.SecondOrderCorrection

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Explicit KBR Derivative Scheme and Formalization Notes (`arXiv:2603.06380`)

Formalization of the explicit derivative extraction scheme for kinetic-based regularization (KBR),
its quadratic difference identities, repaired explicit Laplacian and gradient formulas, coordinate
centering equivalence, end-to-end coupling with `kbrExactSecondOrder`, equivalence and convergence
orders against non-uniform three-point finite differences, radial Gaussian-kernel counterexamples to
the literal printed formulas in the source paper, and all-Gaussian joint non-vacuity witnesses
(`arXiv:2603.06380`, Section 2, Section 3, and Appendix A.2).

## Main declarations

* `Papers.arxiv_2603_06380.explicitUncorrected_quadratic`,
  `Papers.arxiv_2603_06380.explicitFirstOrder_quadratic`,
  `Papers.arxiv_2603_06380.explicitDiff_quadratic`: quadratic expansion and difference
  identities for uncorrected (`weightSum P₀ = 1`) and first-order consistent
  (`IsFirstMomentConsistent x P x₀`) KBR predictors.
* `Papers.arxiv_2603_06380.explicitLaplacian`,
  `Papers.arxiv_2603_06380.explicitLaplacian_def`,
  `Papers.arxiv_2603_06380.explicitLaplacian_zero`,
  `Papers.arxiv_2603_06380.explicitLaplacian_add`,
  `Papers.arxiv_2603_06380.explicitLaplacian_smul`,
  `Papers.arxiv_2603_06380.explicitLaplacian_const`: repaired explicit Laplacian approximation
  `2 * (kbrWeightedSum x φ P - φVal) / secondMomentError x P x₀` and algebraic API.
* `Papers.arxiv_2603_06380.explicitGradient`, `Papers.arxiv_2603_06380.explicitGradient_def`,
  `Papers.arxiv_2603_06380.explicitGradient_zero`,
  `Papers.arxiv_2603_06380.explicitGradient_add`,
  `Papers.arxiv_2603_06380.explicitGradient_smul`: repaired explicit gradient approximation
  including the `+ explicitLaplacian x φ P x₀ φVal * x₀` offset term.
* `Papers.arxiv_2603_06380.kbrWeightedSum_sub_const_comp_add`,
  `Papers.arxiv_2603_06380.firstMoment_sub_const`,
  `Papers.arxiv_2603_06380.secondMomentError_sub_const_zero`,
  `Papers.arxiv_2603_06380.explicitLaplacian_centered`,
  `Papers.arxiv_2603_06380.explicitGradientCentered`,
  `Papers.arxiv_2603_06380.explicitGradientCentered_def`,
  `Papers.arxiv_2603_06380.explicitGradientCentered_eq_explicitGradient`: coordinate-shift
  identities showing that centering at `x₀ = 0` eliminates `+ φ''(x₀) * x₀` and agrees with
  `explicitGradient` when `weightSum P₀ = 1`, `IsFirstMomentConsistent x P x₀`, and
  `firstMoment x P₀ ≠ x₀`.
* `Papers.arxiv_2603_06380.explicitLaplacian_quadratic`,
  `Papers.arxiv_2603_06380.explicitLaplacian_quadratic_eq_secondDeriv`,
  `Papers.arxiv_2603_06380.explicitGradient_quadratic`,
  `Papers.arxiv_2603_06380.explicitGradient_quadratic_eq_deriv`,
  `Papers.arxiv_2603_06380.explicitLaplacian_kbrExactSecondOrder_quadratic`,
  `Papers.arxiv_2603_06380.explicitGradient_kbrExactSecondOrder_quadratic`: exactness of the
  repaired explicit Laplacian and gradient on `quadratic1D a b c` both directly and when `φVal`
  is supplied by `kbrExactSecondOrder` on unseen points.
* `Papers.arxiv_2603_06380.explicitLaplacianPaperLiteral`,
  `Papers.arxiv_2603_06380.explicitLaplacianPaperLiteral_def`,
  `Papers.arxiv_2603_06380.explicitGradientPaperLiteral`,
  `Papers.arxiv_2603_06380.explicitGradientPaperLiteral_def`,
  `Papers.arxiv_2603_06380.explicitGradient_at_zero_eq_paperLiteral`,
  `Papers.arxiv_2603_06380.explicitGradientCentered_eq_paperLiteral`: literal source formulas
  and their exact reduction at centered coordinates.
* `Papers.arxiv_2603_06380.explicitLaplacianPaperLiteral_counterexample_linear`,
  `Papers.arxiv_2603_06380.explicitLaplacianPaperLiteral_counterexample_sq`,
  `Papers.arxiv_2603_06380.explicitGradientPaperLiteral_counterexample_sq`: all-Gaussian radial
  counterexamples disproving the literal Laplacian and gradient formulas on `x = ![0, 1, 2]` with
  `θ = 1` at `x₀ = 1 / 2`.
* `Papers.arxiv_2603_06380.explicitScheme_gaussian_witness`,
  `Papers.arxiv_2603_06380.explicitScheme_kbrExactSecondOrder_gaussian_witness`: all-Gaussian
  KBR joint non-vacuity witnesses recovering exact first and second derivatives of
  `quadratic1D a b c` both directly and end-to-end via `kbrExactSecondOrder`.
* `Papers.arxiv_2603_06380.explicitLaplacian_eq_nonUniformFD2`,
  `Papers.arxiv_2603_06380.explicitGradient_eq_nonUniformFD1`,
  `Papers.arxiv_2603_06380.explicitLaplacian_error_le`,
  `Papers.arxiv_2603_06380.explicitGradient_error_le`: exact equivalence of the repaired
  explicit KBR Laplacian and gradient on three-point stencils `![x₀ - hMinus, x₀, x₀ + hPlus]`
  with `NumericalAnalysis.FiniteDifference.nonUniformFD2` and `nonUniformFD1`, together with
  first-order `(M / 3) * max hMinus hPlus` and second-order `(M / 6) * (hMinus * hPlus)` `C^3`
  convergence bounds.

## Source correspondence

All references are to `iclr2026_conference.tex`:
* Section 3 (Results, line 150) and Appendix A.2 (`\label{asec:explicit}`, lines 343–482):
  `explicitLaplacian_eq_nonUniformFD2`, `explicitGradient_eq_nonUniformFD1`,
  `explicitLaplacian_error_le`, `explicitGradient_error_le`.
* Appendix A.2 (`\label{asec:explicit}`, lines 343–482):
  `explicitUncorrected_quadratic`, `explicitFirstOrder_quadratic`, `explicitDiff_quadratic`,
  `explicitLaplacian`, `explicitGradient`, `explicitGradientCentered`,
  `explicitLaplacian_quadratic`, `explicitGradient_quadratic`,
  `explicitLaplacianPaperLiteral`, `explicitGradientPaperLiteral`.

## Formalization notes

Two formula discrepancies occur in Appendix A.2 (`\label{asec:explicit}` and
`\label{alg:kbr_explicit_derivative}`, lines 378–476):
1. **Laplacian formula**: The paper writes `φ^{(0)}(x₀) - φ^{(1)}(x₀) = c Θ(x₀)` and
   `φ''(x₀) = 2 [φ^{(0)}(x₀) - φ^{(1)}(x₀)] / Θ(x₀)`, dropping both `b (x̂₀ - x₀)` and
   `c (Θ^{(0)}(x₀) - Θ(x₀))` and reversing the sign against `φ(x₀)`. Using `φ^{(1)}(x₀) - φ(x₀)`
   repairs the formula (`explicitLaplacian`), whereas on `x = ![0, 1, 2]` with radial Gaussian
   weights (`θ = 1`) at `x₀ = 1 / 2`, the literal expression evaluates strictly positive (`≠ 0`) on
   `t ↦ t` and strictly less than `2` on `t ↦ t ^ 2`.
2. **Gradient formula**: The paper's expression recovers the origin slope `b = φ'(0)` rather than
   `φ'(x₀) = b + 2 c x₀`, omitting `+ φ''(x₀) * x₀`. Including this term repairs `explicitGradient`
   for general `x₀`, while `explicitGradientCentered_eq_explicitGradient` shows that shifting to
   centered coordinates `x₀ = 0` eliminates it; on `t ↦ t ^ 2` at `x₀ = 1 / 2` with radial Gaussian
   weights (`θ = 1`) and exact second derivative `2`, the literal formula yields `0 ≠ 1`.
-/

@[expose] public section

namespace Papers.arxiv_2603_06380

/-! ### 1. Quadratic Expansion and Difference Identities -/

section ExplicitDifferences

variable {ι : Type*} [Fintype ι]

/-- Quadratic expansion of the uncorrected KBR predictor under normalized weights
(`weightSum P₀ = 1`): `kbrWeightedSum x (quadratic1D a b c) P₀` equals
`quadratic1D a b c x₀ + b * (firstMoment x P₀ - x₀) + c * secondMomentError x P₀ x₀`. -/
theorem explicitUncorrected_quadratic {x P₀ : ι → ℝ} (hsum : weightSum P₀ = 1)
    (a b c x₀ : ℝ) :
    kbrWeightedSum x (quadratic1D a b c) P₀ =
      quadratic1D a b c x₀ + b * (firstMoment x P₀ - x₀) +
        c * secondMomentError x P₀ x₀ := by
  have hq : quadratic1D a b c = fun t ↦ a + b * t + c * t ^ 2 :=
    funext (quadratic1D_def a b c)
  rw [hq, kbrWeightedSum_quadratic_norm hsum a b c x₀]

/-- Quadratic expansion of the first-order corrected KBR predictor under
`IsFirstMomentConsistent x P x₀`: `kbrWeightedSum x (quadratic1D a b c) P` equals
`quadratic1D a b c x₀ + c * secondMomentError x P x₀`. -/
theorem explicitFirstOrder_quadratic {x P : ι → ℝ} {x₀ : ℝ}
    (hcons : IsFirstMomentConsistent x P x₀) (a b c : ℝ) :
    kbrWeightedSum x (quadratic1D a b c) P =
      quadratic1D a b c x₀ + c * secondMomentError x P x₀ := by
  have hq : quadratic1D a b c = fun t ↦ a + b * t + c * t ^ 2 :=
    funext (quadratic1D_def a b c)
  rw [hq, kbrWeightedSum_quadratic hcons a b c]

/-- Exact difference between normalized uncorrected (`weightSum P₀ = 1`) and first-order
consistent (`IsFirstMomentConsistent x P x₀`) KBR predictions on `quadratic1D a b c`:
`b * (firstMoment x P₀ - x₀) + c * (secondMomentError x P₀ x₀ - secondMomentError x P x₀)`. -/
theorem explicitDiff_quadratic {x P₀ P : ι → ℝ} {x₀ : ℝ}
    (hsum : weightSum P₀ = 1) (hcons : IsFirstMomentConsistent x P x₀) (a b c : ℝ) :
    kbrWeightedSum x (quadratic1D a b c) P₀ - kbrWeightedSum x (quadratic1D a b c) P =
      b * (firstMoment x P₀ - x₀) +
        c * (secondMomentError x P₀ x₀ - secondMomentError x P x₀) := by
  rw [explicitUncorrected_quadratic hsum a b c x₀, explicitFirstOrder_quadratic hcons a b c]
  ring

end ExplicitDifferences

/-! ### 2. Repaired Explicit Laplacian and Gradient Schemes -/

section RepairedExplicitScheme

variable {ι : Type*} [Fintype ι]

/-- Repaired explicit KBR Laplacian approximation
`2 * (kbrWeightedSum x φ P - φVal) / secondMomentError x P x₀` using the first-order
consistent prediction, field value `φVal`, and second-moment error `secondMomentError x P x₀`
(non-degenerate when `secondMomentError x P x₀ ≠ 0`). -/
noncomputable def explicitLaplacian (x : ι → ℝ) (φ : ℝ → ℝ) (P : ι → ℝ)
    (x₀ φVal : ℝ) : ℝ :=
  2 * (kbrWeightedSum x φ P - φVal) / secondMomentError x P x₀

/-- Definitional formula for `explicitLaplacian`. -/
theorem explicitLaplacian_def (x : ι → ℝ) (φ : ℝ → ℝ) (P : ι → ℝ) (x₀ φVal : ℝ) :
    explicitLaplacian x φ P x₀ φVal =
      2 * (kbrWeightedSum x φ P - φVal) / secondMomentError x P x₀ := rfl

/-- `explicitLaplacian` of the zero field with zero value vanishes. -/
@[simp, grind =]
theorem explicitLaplacian_zero (x : ι → ℝ) (P : ι → ℝ) (x₀ : ℝ) :
    explicitLaplacian x (fun _ ↦ 0) P x₀ 0 = 0 := by
  simp [explicitLaplacian_def]

/-- Additivity of `explicitLaplacian` in `(φ, φVal)`. -/
@[simp]
theorem explicitLaplacian_add (x : ι → ℝ) (φ ψ : ℝ → ℝ) (P : ι → ℝ)
    (x₀ φVal ψVal : ℝ) :
    explicitLaplacian x (fun t ↦ φ t + ψ t) P x₀ (φVal + ψVal) =
      explicitLaplacian x φ P x₀ φVal + explicitLaplacian x ψ P x₀ ψVal := by
  simp only [explicitLaplacian_def, kbrWeightedSum_add]
  ring

/-- Scalar homogeneity of `explicitLaplacian` in `(φ, φVal)`. -/
@[simp]
theorem explicitLaplacian_smul (x : ι → ℝ) (c : ℝ) (φ : ℝ → ℝ) (P : ι → ℝ)
    (x₀ φVal : ℝ) :
    explicitLaplacian x (fun t ↦ c * φ t) P x₀ (c * φVal) =
      c * explicitLaplacian x φ P x₀ φVal := by
  simp only [explicitLaplacian_def, kbrWeightedSum_smul]
  ring

/-- For normalized weights `weightSum P = 1`, `explicitLaplacian` vanishes on constant fields
with matching point value `c`. -/
theorem explicitLaplacian_const {x P : ι → ℝ} (hsum : weightSum P = 1) (c x₀ : ℝ) :
    explicitLaplacian x (fun _ ↦ c) P x₀ c = 0 := by
  simp [explicitLaplacian_def, kbrWeightedSum_const, hsum]

/-- Repaired explicit KBR gradient approximation at evaluation point `x₀`, combining the
difference quotient of uncorrected (`P₀`) and consistent (`P`) predictions with the
second-derivative shift `explicitLaplacian x φ P x₀ φVal * x₀` (non-degenerate when
`firstMoment x P₀ ≠ x₀` and `secondMomentError x P x₀ ≠ 0`). -/
noncomputable def explicitGradient (x : ι → ℝ) (φ : ℝ → ℝ) (P₀ P : ι → ℝ)
    (x₀ φVal : ℝ) : ℝ :=
  ((kbrWeightedSum x φ P₀ - kbrWeightedSum x φ P) -
      (explicitLaplacian x φ P x₀ φVal / 2) *
        (secondMomentError x P₀ x₀ - secondMomentError x P x₀)) /
    (firstMoment x P₀ - x₀) +
  explicitLaplacian x φ P x₀ φVal * x₀

/-- Definitional formula for `explicitGradient`. -/
theorem explicitGradient_def (x : ι → ℝ) (φ : ℝ → ℝ) (P₀ P : ι → ℝ) (x₀ φVal : ℝ) :
    explicitGradient x φ P₀ P x₀ φVal =
      ((kbrWeightedSum x φ P₀ - kbrWeightedSum x φ P) -
          (explicitLaplacian x φ P x₀ φVal / 2) *
            (secondMomentError x P₀ x₀ - secondMomentError x P x₀)) /
        (firstMoment x P₀ - x₀) +
      explicitLaplacian x φ P x₀ φVal * x₀ := rfl

/-- `explicitGradient` of the zero field with zero value vanishes. -/
@[simp, grind =]
theorem explicitGradient_zero (x : ι → ℝ) (P₀ P : ι → ℝ) (x₀ : ℝ) :
    explicitGradient x (fun _ ↦ 0) P₀ P x₀ 0 = 0 := by
  simp [explicitGradient_def]

/-- Additivity of `explicitGradient` in `(φ, φVal)`. -/
@[simp]
theorem explicitGradient_add (x : ι → ℝ) (φ ψ : ℝ → ℝ) (P₀ P : ι → ℝ)
    (x₀ φVal ψVal : ℝ) :
    explicitGradient x (fun t ↦ φ t + ψ t) P₀ P x₀ (φVal + ψVal) =
      explicitGradient x φ P₀ P x₀ φVal + explicitGradient x ψ P₀ P x₀ ψVal := by
  simp only [explicitGradient_def, kbrWeightedSum_add, explicitLaplacian_add]
  ring

/-- Scalar homogeneity of `explicitGradient` in `(φ, φVal)`. -/
@[simp]
theorem explicitGradient_smul (x : ι → ℝ) (c : ℝ) (φ : ℝ → ℝ) (P₀ P : ι → ℝ)
    (x₀ φVal : ℝ) :
    explicitGradient x (fun t ↦ c * φ t) P₀ P x₀ (c * φVal) =
      c * explicitGradient x φ P₀ P x₀ φVal := by
  simp only [explicitGradient_def, kbrWeightedSum_smul, explicitLaplacian_smul]
  ring

/-- Translating stencil nodes by `-x₀` and evaluating `fun t ↦ φ (x₀ + t)` preserves
`kbrWeightedSum`. -/
@[simp]
theorem kbrWeightedSum_sub_const_comp_add (x : ι → ℝ) (φ : ℝ → ℝ) (P : ι → ℝ) (x₀ : ℝ) :
    kbrWeightedSum (fun i ↦ x i - x₀) (fun t ↦ φ (x₀ + t)) P =
      kbrWeightedSum x φ P := by
  simp only [kbrWeightedSum_def, add_sub_cancel]

/-- Shifting stencil nodes by `-x₀` subtracts `x₀ * weightSum P` from `firstMoment`. -/
theorem firstMoment_sub_const (x P : ι → ℝ) (x₀ : ℝ) :
    firstMoment (fun i ↦ x i - x₀) P = firstMoment x P - x₀ * weightSum P := by
  rw [firstMoment_def, firstMoment_def, weightSum_def]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Evaluating `secondMomentError` at `0` in coordinates shifted by `-x₀` equals
`secondMomentError x P x₀ - 2 * x₀ * (firstMoment x P - x₀ * weightSum P)`. -/
theorem secondMomentError_sub_const_zero (x P : ι → ℝ) (x₀ : ℝ) :
    secondMomentError (fun i ↦ x i - x₀) P 0 =
      secondMomentError x P x₀ - 2 * x₀ * (firstMoment x P - x₀ * weightSum P) := by
  rw [secondMomentError_def, secondMomentError_def, firstMoment_def, weightSum_def]
  have hterm : ∀ i, ((x i - x₀) ^ 2 - 0 ^ 2) * P i =
      (x i ^ 2 - x₀ ^ 2) * P i - 2 * x₀ * (x i * P i) + 2 * x₀ ^ 2 * P i :=
    fun i ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Under `IsFirstMomentConsistent x P x₀`, `explicitLaplacian` is invariant under shifting
stencil coordinates by `-x₀` and evaluating `fun t ↦ φ (x₀ + t)` at `0`. -/
theorem explicitLaplacian_centered {x P : ι → ℝ} {x₀ : ℝ}
    (hcons : IsFirstMomentConsistent x P x₀) (φ : ℝ → ℝ) (φVal : ℝ) :
    explicitLaplacian (fun i ↦ x i - x₀) (fun t ↦ φ (x₀ + t)) P 0 φVal =
      explicitLaplacian x φ P x₀ φVal := by
  rw [explicitLaplacian_def, explicitLaplacian_def, kbrWeightedSum_sub_const_comp_add,
    secondMomentError_sub_const_zero, hcons.1, hcons.2, mul_one, sub_self, mul_zero, sub_zero]

/-- Centered explicit KBR gradient obtained by evaluating `explicitGradient` in shifted
coordinates `fun i ↦ x i - x₀` at origin `0` on `fun t ↦ φ (x₀ + t)` (where `+ φ''(0) * 0`
vanishes). -/
noncomputable def explicitGradientCentered (x : ι → ℝ) (φ : ℝ → ℝ) (P₀ P : ι → ℝ)
    (x₀ φVal : ℝ) : ℝ :=
  explicitGradient (fun i ↦ x i - x₀) (fun t ↦ φ (x₀ + t)) P₀ P 0 φVal

/-- Definitional formula for `explicitGradientCentered`. -/
theorem explicitGradientCentered_def (x : ι → ℝ) (φ : ℝ → ℝ) (P₀ P : ι → ℝ)
    (x₀ φVal : ℝ) :
    explicitGradientCentered x φ P₀ P x₀ φVal =
      explicitGradient (fun i ↦ x i - x₀) (fun t ↦ φ (x₀ + t)) P₀ P 0 φVal := rfl

/-- Equivalence between centered and unshifted explicit KBR gradients: under `weightSum P₀ = 1`,
`IsFirstMomentConsistent x P x₀`, and `firstMoment x P₀ ≠ x₀`, evaluating `explicitGradient` in
shifted coordinates at `0` agrees identically with the unshifted `explicitGradient` containing
`+ explicitLaplacian x φ P x₀ φVal * x₀`. -/
theorem explicitGradientCentered_eq_explicitGradient {x P₀ P : ι → ℝ} {x₀ : ℝ}
    (hsum : weightSum P₀ = 1) (hcons : IsFirstMomentConsistent x P x₀)
    (hfm : firstMoment x P₀ ≠ x₀) (φ : ℝ → ℝ) (φVal : ℝ) :
    explicitGradientCentered x φ P₀ P x₀ φVal =
      explicitGradient x φ P₀ P x₀ φVal := by
  rw [explicitGradientCentered_def, explicitGradient_def, explicitGradient_def,
    kbrWeightedSum_sub_const_comp_add, kbrWeightedSum_sub_const_comp_add,
    explicitLaplacian_centered hcons, firstMoment_sub_const, hsum,
    secondMomentError_sub_const_zero, secondMomentError_sub_const_zero,
    hsum, hcons.1, hcons.2]
  have hden : firstMoment x P₀ - x₀ ≠ 0 := sub_ne_zero.mpr hfm
  field_simp [hden]
  ring

/-- Exactness of `explicitLaplacian` on `quadratic1D a b c`: under
`IsFirstMomentConsistent x P x₀`, `secondMomentError x P x₀ ≠ 0`, and
`φVal = quadratic1D a b c x₀`, `explicitLaplacian` recovers `2 * c`. -/
theorem explicitLaplacian_quadratic {x P : ι → ℝ} {x₀ φVal a b c : ℝ}
    (hcons : IsFirstMomentConsistent x P x₀) (hTheta : secondMomentError x P x₀ ≠ 0)
    (hval : φVal = quadratic1D a b c x₀) :
    explicitLaplacian x (quadratic1D a b c) P x₀ φVal = 2 * c := by
  rw [explicitLaplacian_def, explicitFirstOrder_quadratic hcons a b c, hval]
  field_simp [hTheta]
  ring

/-- Exactness of `explicitLaplacian` against `deriv (deriv (quadratic1D a b c)) x₀` under
`IsFirstMomentConsistent x P x₀`, `secondMomentError x P x₀ ≠ 0`, and
`φVal = quadratic1D a b c x₀`. -/
theorem explicitLaplacian_quadratic_eq_secondDeriv {x P : ι → ℝ} {x₀ φVal a b c : ℝ}
    (hcons : IsFirstMomentConsistent x P x₀) (hTheta : secondMomentError x P x₀ ≠ 0)
    (hval : φVal = quadratic1D a b c x₀) :
    explicitLaplacian x (quadratic1D a b c) P x₀ φVal =
      deriv (deriv (quadratic1D a b c)) x₀ := by
  rw [explicitLaplacian_quadratic hcons hTheta hval, deriv_deriv_quadratic1D]

/-- Exactness of `explicitGradient` on `quadratic1D a b c`: under `weightSum P₀ = 1`,
`IsFirstMomentConsistent x P x₀`, `secondMomentError x P x₀ ≠ 0`, `firstMoment x P₀ ≠ x₀`,
and `φVal = quadratic1D a b c x₀`, `explicitGradient` recovers `b + 2 * c * x₀`. -/
theorem explicitGradient_quadratic {x P₀ P : ι → ℝ} {x₀ φVal a b c : ℝ}
    (hsum : weightSum P₀ = 1) (hcons : IsFirstMomentConsistent x P x₀)
    (hTheta : secondMomentError x P x₀ ≠ 0) (hfm : firstMoment x P₀ ≠ x₀)
    (hval : φVal = quadratic1D a b c x₀) :
    explicitGradient x (quadratic1D a b c) P₀ P x₀ φVal = b + 2 * c * x₀ := by
  rw [explicitGradient_def, explicitDiff_quadratic hsum hcons a b c,
    explicitLaplacian_quadratic hcons hTheta hval]
  have hden : firstMoment x P₀ - x₀ ≠ 0 := sub_ne_zero.mpr hfm
  field_simp [hden]
  ring

/-- Exactness of `explicitGradient` against `deriv (quadratic1D a b c) x₀` under
`weightSum P₀ = 1`, `IsFirstMomentConsistent x P x₀`, `secondMomentError x P x₀ ≠ 0`,
`firstMoment x P₀ ≠ x₀`, and `φVal = quadratic1D a b c x₀`. -/
theorem explicitGradient_quadratic_eq_deriv {x P₀ P : ι → ℝ} {x₀ φVal a b c : ℝ}
    (hsum : weightSum P₀ = 1) (hcons : IsFirstMomentConsistent x P x₀)
    (hTheta : secondMomentError x P x₀ ≠ 0) (hfm : firstMoment x P₀ ≠ x₀)
    (hval : φVal = quadratic1D a b c x₀) :
    explicitGradient x (quadratic1D a b c) P₀ P x₀ φVal =
      deriv (quadratic1D a b c) x₀ := by
  rw [explicitGradient_quadratic hsum hcons hTheta hfm hval, deriv_quadratic1D]

end RepairedExplicitScheme

/-! ### 3. Paper-Literal Explicit Formulas and Disproofs -/

section PaperLiteralDefs

variable {ι : Type*} [Fintype ι]

/-- Literal explicit Laplacian formula printed in the source paper,
`2 * (kbrWeightedSum x φ P₀ - kbrWeightedSum x φ P) / secondMomentError x P x₀`. -/
noncomputable def explicitLaplacianPaperLiteral (x : ι → ℝ) (φ : ℝ → ℝ)
    (P₀ P : ι → ℝ) (x₀ : ℝ) : ℝ :=
  2 * (kbrWeightedSum x φ P₀ - kbrWeightedSum x φ P) / secondMomentError x P x₀

/-- Definitional formula for `explicitLaplacianPaperLiteral`. -/
theorem explicitLaplacianPaperLiteral_def (x : ι → ℝ) (φ : ℝ → ℝ) (P₀ P : ι → ℝ)
    (x₀ : ℝ) :
    explicitLaplacianPaperLiteral x φ P₀ P x₀ =
      2 * (kbrWeightedSum x φ P₀ - kbrWeightedSum x φ P) / secondMomentError x P x₀ := rfl

/-- Literal explicit gradient formula printed in the source paper, omitting the
`+ d2Val * x₀` offset (matching `explicitGradient` only at `x₀ = 0`). -/
noncomputable def explicitGradientPaperLiteral (x : ι → ℝ) (φ : ℝ → ℝ)
    (P₀ P : ι → ℝ) (x₀ d2Val : ℝ) : ℝ :=
  ((kbrWeightedSum x φ P₀ - kbrWeightedSum x φ P) -
      (d2Val / 2) * (secondMomentError x P₀ x₀ - secondMomentError x P x₀)) /
    (firstMoment x P₀ - x₀)

/-- Definitional formula for `explicitGradientPaperLiteral`. -/
theorem explicitGradientPaperLiteral_def (x : ι → ℝ) (φ : ℝ → ℝ)
    (P₀ P : ι → ℝ) (x₀ d2Val : ℝ) :
    explicitGradientPaperLiteral x φ P₀ P x₀ d2Val =
      ((kbrWeightedSum x φ P₀ - kbrWeightedSum x φ P) -
          (d2Val / 2) * (secondMomentError x P₀ x₀ - secondMomentError x P x₀)) /
        (firstMoment x P₀ - x₀) := rfl

/-- At `x₀ = 0`, `explicitGradient` coincides with `explicitGradientPaperLiteral` evaluated at
`d2Val = explicitLaplacian x φ P 0 φVal`. -/
theorem explicitGradient_at_zero_eq_paperLiteral (x : ι → ℝ) (φ : ℝ → ℝ)
    (P₀ P : ι → ℝ) (φVal : ℝ) :
    explicitGradient x φ P₀ P 0 φVal =
      explicitGradientPaperLiteral x φ P₀ P 0 (explicitLaplacian x φ P 0 φVal) := by
  simp [explicitGradient_def, explicitGradientPaperLiteral_def]

/-- `explicitGradientCentered` coincides with `explicitGradientPaperLiteral` evaluated in shifted
coordinates `fun i ↦ x i - x₀` at `0` on `fun t ↦ φ (x₀ + t)` whenever
`IsFirstMomentConsistent x P x₀`. -/
theorem explicitGradientCentered_eq_paperLiteral {x P : ι → ℝ} {x₀ : ℝ}
    (hcons : IsFirstMomentConsistent x P x₀) (φ : ℝ → ℝ) (P₀ : ι → ℝ) (φVal : ℝ) :
    explicitGradientCentered x φ P₀ P x₀ φVal =
      explicitGradientPaperLiteral (fun i ↦ x i - x₀) (fun t ↦ φ (x₀ + t)) P₀ P 0
        (explicitLaplacian x φ P x₀ φVal) := by
  rw [explicitGradientCentered_def, explicitGradient_at_zero_eq_paperLiteral,
    explicitLaplacian_centered hcons]

end PaperLiteralDefs

section CounterexamplesAndWitnesses

private lemma explicitGaussian_counterexample_moments :
    (let x : Fin 3 → ℝ := ![0, 1, 2]
    let P₀ : Fin 3 → ℝ := gaussianKBRWeight x 1 (1 / 2)
    ∃ xTilde : ℝ,
      let P : Fin 3 → ℝ := gaussianKBRWeight x 1 xTilde
      (∀ i, 0 < P₀ i ∧ 0 < P i) ∧
        weightSum P₀ = 1 ∧
        1 / 2 < firstMoment x P₀ ∧
        firstMoment x P₀ ≠ 1 / 2 ∧
        IsFirstMomentConsistent x P (1 / 2) ∧
        0 < secondMomentError x P (1 / 2) ∧
        secondMomentError x P₀ (1 / 2) < 1 / 2 ∧
        1 / 2 < 2 * secondMomentError x P (1 / 2)) := by
  intro x P₀
  obtain ⟨xTilde, ⟨hcons, hThetaPos⟩, _⟩ := lagrangeMultiplier_gaussianKBRWeight_offCenter_witness
  obtain ⟨hfm_gt, hfm_ne⟩ := firstMoment_gaussianKBRWeight_offCenter_witness
  have hsum : weightSum P₀ = 1 := weightSum_gaussianKBRWeight x 1 (1 / 2)
  have hu01 : gaussianUnnorm x 1 (1 / 2) 0 = gaussianUnnorm x 1 (1 / 2) 1 := by
    simp only [gaussianUnnorm_def, x, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 2; norm_num
  have hP01 : P₀ 0 = P₀ 1 := by
    simp only [P₀, gaussianKBRWeight_def, hu01]
  have hP0_sum : 2 * P₀ 0 + P₀ 2 = 1 := by
    have h1 := hsum
    rw [weightSum_def, Fin.sum_univ_three, hP01] at h1
    linarith
  have hP02_div : P₀ 2 / P₀ 0 = Real.exp (-2) := by
    simp only [P₀, gaussianKBRWeight_def, gaussianUnnorm_def]
    have hden_ne : (∑ j : Fin 3, Real.exp (-((x j - 1 / 2) ^ 2) / 1)) ≠ 0 :=
      (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
    rw [div_div_div_cancel_right₀ hden_ne, ← Real.exp_sub]
    congr 1
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val]
    ring
  have hexp_n2 : Real.exp (-2) < 1 / 7 := by
    have h1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (7 : ℝ) < Real.exp 2 := by
      have hp : (27 / 10 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
        pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hp
      norm_num at hp ⊢
      linarith
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) (by linarith)
  have hP02_lt : P₀ 2 < 1 / 15 := by
    have hpos0 : 0 < P₀ 0 := gaussianKBRWeight_pos x 1 (1 / 2) 0
    have hdiv : P₀ 2 / P₀ 0 < 1 / 7 := by rw [hP02_div]; exact hexp_n2
    have hlt : P₀ 2 * 7 < P₀ 0 := by rwa [div_lt_iff₀ hpos0, mul_comm, ← div_eq_mul_one_div,
      lt_div_iff₀ (by norm_num)] at hdiv
    linarith
  have hTheta0_lt : secondMomentError x P₀ (1 / 2) < 1 / 2 := by
    rw [secondMomentError_def, Fin.sum_univ_three, ← hP01]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  let P : Fin 3 → ℝ := gaussianKBRWeight x 1 xTilde
  have hP_sum : P 0 + P 1 + P 2 = 1 := by
    have h1 := hcons.1
    rwa [weightSum_def, Fin.sum_univ_three] at h1
  have hP_fm : P 1 + 2 * P 2 = 1 / 2 := by
    have h2 := hcons.2
    rw [firstMoment_def, Fin.sum_univ_three] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2
    linarith
  have hThetaP_gt : 1 / 2 < 2 * secondMomentError x P (1 / 2) := by
    rw [secondMomentError_eq_sum_sq_sub hcons, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hP2_pos : 0 < P 2 := gaussianKBRWeight_pos x 1 xTilde 2
    linarith
  refine ⟨xTilde, fun i ↦ ⟨gaussianKBRWeight_pos x 1 (1 / 2) i, gaussianKBRWeight_pos x 1 xTilde i⟩,
    hsum, hfm_gt, hfm_ne, hcons, hThetaPos, hTheta0_lt, hThetaP_gt⟩

/-- Radial Gaussian-kernel counterexample on `x = ![0, 1, 2]`, `θ = 1`, `x₀ = 1 / 2`, using
uncorrected radial Gaussian weights `P₀ = gaussianKBRWeight x 1 (1 / 2)` and consistent
Gaussian weights `P = gaussianKBRWeight x 1 xTilde`: for the linear field `quadratic1D 0 1 0`,
`explicitLaplacianPaperLiteral` is strictly positive and hence fails to equal
`0 = deriv (deriv (quadratic1D 0 1 0)) (1 / 2)`. -/
theorem explicitLaplacianPaperLiteral_counterexample_linear :
    (let x : Fin 3 → ℝ := ![0, 1, 2]
    let P₀ : Fin 3 → ℝ := gaussianKBRWeight x 1 (1 / 2)
    ∃ xTilde : ℝ,
      let P : Fin 3 → ℝ := gaussianKBRWeight x 1 xTilde
      (∀ i, 0 < P₀ i ∧ 0 < P i) ∧
        weightSum P₀ = 1 ∧
        IsFirstMomentConsistent x P (1 / 2) ∧
        0 < secondMomentError x P (1 / 2) ∧
        deriv (deriv (quadratic1D 0 1 0)) (1 / 2) = 0 ∧
        0 < explicitLaplacianPaperLiteral x (quadratic1D 0 1 0) P₀ P (1 / 2) ∧
        explicitLaplacianPaperLiteral x (quadratic1D 0 1 0) P₀ P (1 / 2) ≠
          deriv (deriv (quadratic1D 0 1 0)) (1 / 2)) := by
  intro x P₀
  obtain ⟨xTilde, hpos, hsum, hfm_gt, _, hcons, hTheta, _⟩ :=
    explicitGaussian_counterexample_moments
  let P : Fin 3 → ℝ := gaussianKBRWeight x 1 xTilde
  have hd2 : deriv (deriv (quadratic1D 0 1 0)) (1 / 2) = 0 := by
    rw [deriv_deriv_quadratic1D]
    norm_num
  have hlt : 0 < explicitLaplacianPaperLiteral x (quadratic1D 0 1 0) P₀ P (1 / 2) := by
    rw [explicitLaplacianPaperLiteral_def, explicitDiff_quadratic hsum hcons 0 1 0]
    simp only [one_mul, zero_mul, add_zero]
    exact div_pos (mul_pos two_pos (sub_pos.mpr hfm_gt)) hTheta
  exact ⟨xTilde, hpos, hsum, hcons, hTheta, hd2, hlt, by rw [hd2]; exact hlt.ne'⟩

/-- Radial Gaussian-kernel counterexample on `x = ![0, 1, 2]`, `θ = 1`, `x₀ = 1 / 2`: for the
quadratic field `quadratic1D 0 0 1`, `explicitLaplacianPaperLiteral` evaluates strictly below
`2 = deriv (deriv (quadratic1D 0 0 1)) (1 / 2)`. -/
theorem explicitLaplacianPaperLiteral_counterexample_sq :
    (let x : Fin 3 → ℝ := ![0, 1, 2]
    let P₀ : Fin 3 → ℝ := gaussianKBRWeight x 1 (1 / 2)
    ∃ xTilde : ℝ,
      let P : Fin 3 → ℝ := gaussianKBRWeight x 1 xTilde
      (∀ i, 0 < P₀ i ∧ 0 < P i) ∧
        weightSum P₀ = 1 ∧
        IsFirstMomentConsistent x P (1 / 2) ∧
        0 < secondMomentError x P (1 / 2) ∧
        deriv (deriv (quadratic1D 0 0 1)) (1 / 2) = 2 ∧
        explicitLaplacianPaperLiteral x (quadratic1D 0 0 1) P₀ P (1 / 2) <
          deriv (deriv (quadratic1D 0 0 1)) (1 / 2) ∧
        explicitLaplacianPaperLiteral x (quadratic1D 0 0 1) P₀ P (1 / 2) ≠
          deriv (deriv (quadratic1D 0 0 1)) (1 / 2)) := by
  intro x P₀
  obtain ⟨xTilde, hpos, hsum, _, _, hcons, hTheta, hTheta0_lt, hThetaP_gt⟩ :=
    explicitGaussian_counterexample_moments
  let P : Fin 3 → ℝ := gaussianKBRWeight x 1 xTilde
  have hd2 : deriv (deriv (quadratic1D 0 0 1)) (1 / 2) = 2 := by
    rw [deriv_deriv_quadratic1D]
    norm_num
  have hlt : explicitLaplacianPaperLiteral x (quadratic1D 0 0 1) P₀ P (1 / 2) < 2 := by
    rw [explicitLaplacianPaperLiteral_def, explicitDiff_quadratic hsum hcons 0 0 1,
      div_lt_iff₀ hTheta]
    simp only [zero_mul, zero_add, one_mul]
    linarith
  exact ⟨xTilde, hpos, hsum, hcons, hTheta, hd2, by rw [hd2]; exact hlt,
    by rw [hd2]; exact hlt.ne⟩

/-- Radial Gaussian-kernel counterexample on `x = ![0, 1, 2]`, `θ = 1`, `x₀ = 1 / 2`: for
`quadratic1D 0 0 1`, even with exact second derivative `2 = deriv (deriv (quadratic1D 0 0 1))
(1 / 2)`, `explicitGradientPaperLiteral` evaluates to
`0 ≠ 1 = deriv (quadratic1D 0 0 1) (1 / 2)`. -/
theorem explicitGradientPaperLiteral_counterexample_sq :
    (let x : Fin 3 → ℝ := ![0, 1, 2]
    let P₀ : Fin 3 → ℝ := gaussianKBRWeight x 1 (1 / 2)
    ∃ xTilde : ℝ,
      let P : Fin 3 → ℝ := gaussianKBRWeight x 1 xTilde
      (∀ i, 0 < P₀ i ∧ 0 < P i) ∧
        weightSum P₀ = 1 ∧
        firstMoment x P₀ ≠ 1 / 2 ∧
        IsFirstMomentConsistent x P (1 / 2) ∧
        0 < secondMomentError x P (1 / 2) ∧
        deriv (deriv (quadratic1D 0 0 1)) (1 / 2) = 2 ∧
        deriv (quadratic1D 0 0 1) (1 / 2) = 1 ∧
        explicitGradientPaperLiteral x (quadratic1D 0 0 1) P₀ P (1 / 2) 2 = 0 ∧
        explicitGradientPaperLiteral x (quadratic1D 0 0 1) P₀ P (1 / 2) 2 ≠
          deriv (quadratic1D 0 0 1) (1 / 2)) := by
  intro x P₀
  obtain ⟨xTilde, hpos, hsum, _, hfm_ne, hcons, hTheta, _⟩ :=
    explicitGaussian_counterexample_moments
  let P : Fin 3 → ℝ := gaussianKBRWeight x 1 xTilde
  have hd2 : deriv (deriv (quadratic1D 0 0 1)) (1 / 2) = 2 := by
    rw [deriv_deriv_quadratic1D]
    norm_num
  have hd1 : deriv (quadratic1D 0 0 1) (1 / 2) = 1 := by
    rw [deriv_quadratic1D]
    norm_num
  have hval : explicitGradientPaperLiteral x (quadratic1D 0 0 1) P₀ P (1 / 2) 2 = 0 := by
    rw [explicitGradientPaperLiteral_def, explicitDiff_quadratic hsum hcons 0 0 1]
    dsimp only [x, P₀, P]
    simp
  exact ⟨xTilde, hpos, hsum, hfm_ne, hcons, hTheta, hd2, hd1, hval,
    by rw [hd1, hval]; norm_num⟩

/-! ### 4. All-Gaussian KBR Joint Non-Vacuity Witness -/

/-- All-Gaussian KBR joint non-vacuity witness on `x = ![0, 1, 2]`, `θ = 1`, `x₀ = 1 / 2`:
the uncorrected weights `P₀ = gaussianKBRWeight x 1 (1 / 2)` satisfy `weightSum P₀ = 1` and
`firstMoment x P₀ ≠ 1 / 2`, while the unique Lagrange multiplier `xTilde` produces consistent
Gaussian weights `P = gaussianKBRWeight x 1 xTilde` with `IsFirstMomentConsistent x P (1 / 2)` and
`0 < secondMomentError x P (1 / 2)`, jointly satisfying every hypothesis of
`explicitLaplacian_quadratic` and `explicitGradient_quadratic` and recovering exact first and
second derivatives of `quadratic1D a b c` at `1 / 2` for all `a, b, c : ℝ`. -/
theorem explicitScheme_gaussian_witness :
    let x : Fin 3 → ℝ := ![0, 1, 2]
    let P₀ : Fin 3 → ℝ := gaussianKBRWeight x 1 (1 / 2)
    ∃! xTilde : ℝ,
      let P : Fin 3 → ℝ := gaussianKBRWeight x 1 xTilde
      weightSum P₀ = 1 ∧
        firstMoment x P₀ ≠ 1 / 2 ∧
        IsFirstMomentConsistent x P (1 / 2) ∧
        0 < secondMomentError x P (1 / 2) ∧
        ∀ a b c : ℝ,
          explicitLaplacian x (quadratic1D a b c) P (1 / 2) (quadratic1D a b c (1 / 2)) =
            deriv (deriv (quadratic1D a b c)) (1 / 2) ∧
          explicitGradient x (quadratic1D a b c) P₀ P (1 / 2) (quadratic1D a b c (1 / 2)) =
            deriv (quadratic1D a b c) (1 / 2) := by
  intro x P₀
  obtain ⟨xTilde, ⟨hcons, hpos⟩, huniq⟩ := lagrangeMultiplier_gaussianKBRWeight_offCenter_witness
  have hsum : weightSum P₀ = 1 := weightSum_gaussianKBRWeight x 1 (1 / 2)
  have hfm : firstMoment x P₀ ≠ 1 / 2 := firstMoment_gaussianKBRWeight_offCenter_witness.2
  have hTheta : secondMomentError x (gaussianKBRWeight x 1 xTilde) (1 / 2) ≠ 0 := hpos.ne'
  refine ⟨xTilde, ⟨hsum, hfm, hcons, hpos, fun a b c ↦ ⟨?_, ?_⟩⟩, fun y hy ↦ ?_⟩
  · exact explicitLaplacian_quadratic_eq_secondDeriv hcons hTheta rfl
  · exact explicitGradient_quadratic_eq_deriv hsum hcons hTheta hfm rfl
  · exact huniq y ⟨hy.2.2.1, hy.2.2.2.1⟩

/-- End-to-end unseen-point explicit Laplacian theorem: substituting the repaired second-order
prediction `kbrExactSecondOrder` for `φVal` recovers `deriv (deriv (quadratic1D a b c)) x₀`
without prior knowledge of `φ x₀`. -/
theorem explicitLaplacian_kbrExactSecondOrder_quadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x P : ι → ℝ} {y : κ → ℝ} {x₀ : ℝ}
    (hP : IsFirstMomentConsistent x P x₀) (hTheta : secondMomentError x P x₀ ≠ 0)
    {Q : ι → κ → ℝ}
    (hQ : ∀ i, P i ≠ 0 →
      IsFirstMomentConsistent y (Q i) (x i) ∧ secondMomentError y (Q i) (x i) ≠ 0)
    (a b c : ℝ) :
    let phiHat2 := kbrExactSecondOrder x (quadratic1D a b c) P x₀
      (fun i ↦ kbrWeightedSum y (quadratic1D a b c) (Q i))
      (fun i ↦ secondMomentError y (Q i) (x i))
    explicitLaplacian x (quadratic1D a b c) P x₀ phiHat2 =
      deriv (deriv (quadratic1D a b c)) x₀ :=
  explicitLaplacian_quadratic_eq_secondDeriv hP hTheta
    (kbrExactSecondOrder_quadratic_stencil hP hQ a b c)

/-- End-to-end unseen-point explicit gradient theorem: substituting the repaired second-order
prediction `kbrExactSecondOrder` for `φVal` recovers `deriv (quadratic1D a b c) x₀` without prior
knowledge of `φ x₀`. -/
theorem explicitGradient_kbrExactSecondOrder_quadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x P₀ P : ι → ℝ} {y : κ → ℝ} {x₀ : ℝ}
    (hsum : weightSum P₀ = 1) (hP : IsFirstMomentConsistent x P x₀)
    (hTheta : secondMomentError x P x₀ ≠ 0) (hfm : firstMoment x P₀ ≠ x₀)
    {Q : ι → κ → ℝ}
    (hQ : ∀ i, P i ≠ 0 →
      IsFirstMomentConsistent y (Q i) (x i) ∧ secondMomentError y (Q i) (x i) ≠ 0)
    (a b c : ℝ) :
    let phiHat2 := kbrExactSecondOrder x (quadratic1D a b c) P x₀
      (fun i ↦ kbrWeightedSum y (quadratic1D a b c) (Q i))
      (fun i ↦ secondMomentError y (Q i) (x i))
    explicitGradient x (quadratic1D a b c) P₀ P x₀ phiHat2 =
      deriv (quadratic1D a b c) x₀ :=
  explicitGradient_quadratic_eq_deriv hsum hP hTheta hfm
    (kbrExactSecondOrder_quadratic_stencil hP hQ a b c)

/-- End-to-end all-Gaussian KBR witness combining `kbrExactSecondOrder` on extended stencil
`y = ![-1, 0, 1, 2, 3]` with `explicitLaplacian` and `explicitGradient` at `x₀ = 1 / 2`: all
weights are strictly positive Gaussian KBR weights, and both derivatives are recovered exactly for
every quadratic polynomial `quadratic1D a b c` without knowing `φ (1 / 2)` in advance. -/
theorem explicitScheme_kbrExactSecondOrder_gaussian_witness :
    let x : Fin 3 → ℝ := ![0, 1, 2]
    let y : Fin 5 → ℝ := ![-1, 0, 1, 2, 3]
    let x₀ : ℝ := 1 / 2
    let P₀ : Fin 3 → ℝ := gaussianKBRWeight x 1 x₀
    ∃ (xTilde : ℝ) (xTildeTrain : Fin 3 → ℝ),
      let P : Fin 3 → ℝ := gaussianKBRWeight x 1 xTilde
      let Q : Fin 3 → Fin 5 → ℝ := fun i ↦ gaussianKBRWeight y 1 (xTildeTrain i)
      (∀ i, 0 < P₀ i ∧ 0 < P i) ∧
        (∀ i j, 0 < Q i j) ∧
        weightSum P₀ = 1 ∧
        firstMoment x P₀ ≠ x₀ ∧
        IsFirstMomentConsistent x P x₀ ∧
        0 < secondMomentError x P x₀ ∧
        (∀ i, IsFirstMomentConsistent y (Q i) (x i) ∧ 0 < secondMomentError y (Q i) (x i)) ∧
        ∀ a b c : ℝ,
          let phiHat2 := kbrExactSecondOrder x (quadratic1D a b c) P x₀
            (fun i ↦ kbrWeightedSum y (quadratic1D a b c) (Q i))
            (fun i ↦ secondMomentError y (Q i) (x i))
          explicitLaplacian x (quadratic1D a b c) P x₀ phiHat2 =
            deriv (deriv (quadratic1D a b c)) x₀ ∧
          explicitGradient x (quadratic1D a b c) P₀ P x₀ phiHat2 =
            deriv (quadratic1D a b c) x₀ := by
  intro x y x₀ P₀
  obtain ⟨xTilde, xTildeTrain, hPpos, hQpos, hPcons, hΘP, hxTrain, _⟩ :=
    kbrExactSecondOrder_gaussian_witness
  have hsum : weightSum P₀ = 1 := weightSum_gaussianKBRWeight x 1 x₀
  have hfm : firstMoment x P₀ ≠ x₀ := firstMoment_gaussianKBRWeight_offCenter_witness.2
  refine ⟨xTilde, xTildeTrain, fun i ↦ ⟨gaussianKBRWeight_pos x 1 x₀ i, hPpos i⟩,
    hQpos, hsum, hfm, hPcons, hΘP, hxTrain, fun a b c ↦ ⟨?_, ?_⟩⟩
  · exact explicitLaplacian_kbrExactSecondOrder_quadratic hPcons hΘP.ne'
      (fun i _ ↦ ⟨(hxTrain i).1, (hxTrain i).2.ne'⟩) a b c
  · exact explicitGradient_kbrExactSecondOrder_quadratic hsum hPcons hΘP.ne' hfm
      (fun i _ ↦ ⟨(hxTrain i).1, (hxTrain i).2.ne'⟩) a b c

end CounterexamplesAndWitnesses

/-! ### 5. Equivalence with Non-Uniform Three-Point Finite Differences and Convergence Rates -/

section NonUniformFiniteDifferenceEquivalence

private lemma quadratic1D_interpolant_threePoint (f : ℝ → ℝ) (x₀ : ℝ) {hMinus hPlus : ℝ}
    (hm : hMinus ≠ 0) (hp : hPlus ≠ 0) (hsum : hMinus + hPlus ≠ 0) :
    let a := NumericalAnalysis.FiniteDifference.nonUniformFD2 f x₀ hMinus hPlus / 2
    let b := NumericalAnalysis.FiniteDifference.nonUniformFD1 f x₀ hMinus hPlus - 2 * a * x₀
    let c₀ := f x₀ - a * x₀ ^ 2 - b * x₀
    let x : Fin 3 → ℝ := ![x₀ - hMinus, x₀, x₀ + hPlus]
    (∀ i : Fin 3, f (x i) = quadratic1D c₀ b a (x i)) ∧
      f x₀ = quadratic1D c₀ b a x₀ := by
  intro a b c₀ x
  have hx0 : x 0 = x₀ - hMinus := rfl
  have hx1 : x 1 = x₀ := rfl
  have hx2 : x 2 = x₀ + hPlus := rfl
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · change f (x 0) = quadratic1D c₀ b a (x 0)
      rw [hx0, quadratic1D_def]
      dsimp only [c₀, b, a]
      rw [NumericalAnalysis.FiniteDifference.nonUniformFD1_def,
        NumericalAnalysis.FiniteDifference.nonUniformFD2_def]
      field_simp [hm, hp, hsum]
      ring
    · change f (x 1) = quadratic1D c₀ b a (x 1)
      rw [hx1, quadratic1D_def]
      dsimp only [c₀, b, a]
      ring
    · change f (x 2) = quadratic1D c₀ b a (x 2)
      rw [hx2, quadratic1D_def]
      dsimp only [c₀, b, a]
      rw [NumericalAnalysis.FiniteDifference.nonUniformFD1_def,
        NumericalAnalysis.FiniteDifference.nonUniformFD2_def]
      field_simp [hm, hp, hsum]
      ring
  · rw [quadratic1D_def]
    dsimp only [c₀, b, a]
    ring

private lemma kbrWeightedSum_eq_of_forall_eq {ι : Type*} [Fintype ι]
    (x : ι → ℝ) {f g : ℝ → ℝ} (hfg : ∀ i, f (x i) = g (x i)) (W : ι → ℝ) :
    kbrWeightedSum x f W = kbrWeightedSum x g W := by
  rw [kbrWeightedSum_def, kbrWeightedSum_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hfg i]

/-- On any non-degenerate three-point stencil `x = ![x₀ - hMinus, x₀, x₀ + hPlus]`, the repaired
explicit KBR Laplacian `explicitLaplacian x f P x₀ (f x₀)` coincides identically with the
non-uniform three-point second-derivative finite difference
`NumericalAnalysis.FiniteDifference.nonUniformFD2 f x₀ hMinus hPlus` whenever `P` is first-moment
consistent at `x₀` and `secondMomentError x P x₀ ≠ 0`. -/
theorem explicitLaplacian_eq_nonUniformFD2 (f : ℝ → ℝ) {x₀ hMinus hPlus : ℝ}
    (hm : hMinus ≠ 0) (hp : hPlus ≠ 0) (hsum : hMinus + hPlus ≠ 0)
    {P : Fin 3 → ℝ} :
    let x : Fin 3 → ℝ := ![x₀ - hMinus, x₀, x₀ + hPlus]
    IsFirstMomentConsistent x P x₀ →
      secondMomentError x P x₀ ≠ 0 →
      explicitLaplacian x f P x₀ (f x₀) =
        NumericalAnalysis.FiniteDifference.nonUniformFD2 f x₀ hMinus hPlus := by
  intro x hcons hTheta
  let a := NumericalAnalysis.FiniteDifference.nonUniformFD2 f x₀ hMinus hPlus / 2
  let b := NumericalAnalysis.FiniteDifference.nonUniformFD1 f x₀ hMinus hPlus - 2 * a * x₀
  let c₀ := f x₀ - a * x₀ ^ 2 - b * x₀
  obtain ⟨hq_stencil, hq_x₀⟩ := quadratic1D_interpolant_threePoint f x₀ hm hp hsum
  have hkbr_P : kbrWeightedSum x f P = kbrWeightedSum x (quadratic1D c₀ b a) P :=
    kbrWeightedSum_eq_of_forall_eq x hq_stencil P
  have hlap_eq : explicitLaplacian x f P x₀ (f x₀) =
      explicitLaplacian x (quadratic1D c₀ b a) P x₀ (quadratic1D c₀ b a x₀) := by
    rw [explicitLaplacian_def, explicitLaplacian_def, hkbr_P, hq_x₀]
  rw [hlap_eq, explicitLaplacian_quadratic hcons hTheta rfl]
  dsimp only [a]
  ring

/-- On any non-degenerate three-point stencil `x = ![x₀ - hMinus, x₀, x₀ + hPlus]`, the repaired
explicit KBR gradient `explicitGradient x f P₀ P x₀ (f x₀)` coincides identically with the
non-uniform three-point first-derivative finite difference
`NumericalAnalysis.FiniteDifference.nonUniformFD1 f x₀ hMinus hPlus` whenever `weightSum P₀ = 1`,
`firstMoment x P₀ ≠ x₀`, `IsFirstMomentConsistent x P x₀`, and `secondMomentError x P x₀ ≠ 0`. -/
theorem explicitGradient_eq_nonUniformFD1 (f : ℝ → ℝ) {x₀ hMinus hPlus : ℝ}
    (hm : hMinus ≠ 0) (hp : hPlus ≠ 0) (hsum : hMinus + hPlus ≠ 0)
    {P₀ P : Fin 3 → ℝ} :
    let x : Fin 3 → ℝ := ![x₀ - hMinus, x₀, x₀ + hPlus]
    weightSum P₀ = 1 →
      IsFirstMomentConsistent x P x₀ →
      secondMomentError x P x₀ ≠ 0 →
      firstMoment x P₀ ≠ x₀ →
      explicitGradient x f P₀ P x₀ (f x₀) =
        NumericalAnalysis.FiniteDifference.nonUniformFD1 f x₀ hMinus hPlus := by
  intro x hsumP₀ hcons hTheta hfm
  let a := NumericalAnalysis.FiniteDifference.nonUniformFD2 f x₀ hMinus hPlus / 2
  let b := NumericalAnalysis.FiniteDifference.nonUniformFD1 f x₀ hMinus hPlus - 2 * a * x₀
  let c₀ := f x₀ - a * x₀ ^ 2 - b * x₀
  obtain ⟨hq_stencil, hq_x₀⟩ := quadratic1D_interpolant_threePoint f x₀ hm hp hsum
  have hkbr_eq : ∀ W : Fin 3 → ℝ, kbrWeightedSum x f W = kbrWeightedSum x (quadratic1D c₀ b a) W :=
    kbrWeightedSum_eq_of_forall_eq x hq_stencil
  have hlap_eq : explicitLaplacian x f P x₀ (f x₀) =
      explicitLaplacian x (quadratic1D c₀ b a) P x₀ (quadratic1D c₀ b a x₀) := by
    rw [explicitLaplacian_def, explicitLaplacian_def, hkbr_eq P, hq_x₀]
  have hgrad_eq : explicitGradient x f P₀ P x₀ (f x₀) =
      explicitGradient x (quadratic1D c₀ b a) P₀ P x₀ (quadratic1D c₀ b a x₀) := by
    rw [explicitGradient_def, explicitGradient_def, hkbr_eq P₀, hkbr_eq P, hlap_eq]
  rw [hgrad_eq, explicitGradient_quadratic hsumP₀ hcons hTheta hfm rfl]
  dsimp only [b, a]
  ring

/-- First-order convergence bound for the repaired explicit KBR Laplacian on any three-point stencil
`x = ![x₀ - hMinus, x₀, x₀ + hPlus]` (`0 < hMinus`, `0 < hPlus`): for any `C^3` function `f` on
`[x₀ - hMinus, x₀ + hPlus]` with `|iteratedDeriv 3 f y| ≤ M`, any first-moment consistent weights
`P` with `secondMomentError x P x₀ ≠ 0` satisfy
`|explicitLaplacian x f P x₀ (f x₀) - deriv (deriv f) x₀| ≤ (M / 3) * max hMinus hPlus`. -/
theorem explicitLaplacian_error_le {f : ℝ → ℝ} {x₀ hMinus hPlus M : ℝ}
    (hm : 0 < hMinus) (hp : 0 < hPlus)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (x₀ - hMinus) (x₀ + hPlus)))
    (hM : ∀ y ∈ Set.Icc (x₀ - hMinus) (x₀ + hPlus), |iteratedDeriv 3 f y| ≤ M)
    {P : Fin 3 → ℝ} :
    let x : Fin 3 → ℝ := ![x₀ - hMinus, x₀, x₀ + hPlus]
    IsFirstMomentConsistent x P x₀ →
      secondMomentError x P x₀ ≠ 0 →
      |explicitLaplacian x f P x₀ (f x₀) - deriv (deriv f) x₀| ≤
        (M / 3) * max hMinus hPlus := by
  intro x hcons hTheta
  rw [explicitLaplacian_eq_nonUniformFD2 f hm.ne' hp.ne' (add_pos hm hp).ne' hcons hTheta]
  exact NumericalAnalysis.FiniteDifference.nonUniformFD2_error_le hm hp hf hM

/-- Second-order convergence bound for the repaired explicit KBR gradient on any three-point stencil
`x = ![x₀ - hMinus, x₀, x₀ + hPlus]` (`0 < hMinus`, `0 < hPlus`): for any `C^3` function `f` on
`[x₀ - hMinus, x₀ + hPlus]` with `|iteratedDeriv 3 f y| ≤ M`, any normalized `P₀` with
`firstMoment x P₀ ≠ x₀` and first-moment consistent `P` with `secondMomentError x P x₀ ≠ 0` satisfy
`|explicitGradient x f P₀ P x₀ (f x₀) - deriv f x₀| ≤ (M / 6) * (hMinus * hPlus)`. -/
theorem explicitGradient_error_le {f : ℝ → ℝ} {x₀ hMinus hPlus M : ℝ}
    (hm : 0 < hMinus) (hp : 0 < hPlus)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (x₀ - hMinus) (x₀ + hPlus)))
    (hM : ∀ y ∈ Set.Icc (x₀ - hMinus) (x₀ + hPlus), |iteratedDeriv 3 f y| ≤ M)
    {P₀ P : Fin 3 → ℝ} :
    let x : Fin 3 → ℝ := ![x₀ - hMinus, x₀, x₀ + hPlus]
    weightSum P₀ = 1 →
      IsFirstMomentConsistent x P x₀ →
      secondMomentError x P x₀ ≠ 0 →
      firstMoment x P₀ ≠ x₀ →
      |explicitGradient x f P₀ P x₀ (f x₀) - deriv f x₀| ≤
        (M / 6) * (hMinus * hPlus) := by
  intro x hsumP₀ hcons hTheta hfm
  rw [explicitGradient_eq_nonUniformFD1 f hm.ne' hp.ne' (add_pos hm hp).ne'
    hsumP₀ hcons hTheta hfm]
  exact NumericalAnalysis.FiniteDifference.nonUniformFD1_error_le hm hp hf hM

end NonUniformFiniteDifferenceEquivalence

end Papers.arxiv_2603_06380
