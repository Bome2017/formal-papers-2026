module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhisek Ganguly, Santosh Ansumali, and Sauro Succi, "Kinetic-based regularization: Learning spatial
derivatives and PDE applications", arXiv:2603.06380, https://arxiv.org/abs/2603.06380v1. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2603_06380/README.md. -/

public import Papers.arxiv_2603_06380.KernelMoments
public import Papers.arxiv_2603_06380.QuadraticModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exact Second-Order Correction for 1D KBR (`arXiv:2603.06380`)

Formalization of the second-order correction analysis from Appendix A.1 of
Ganguly–Ansumali–Succi (`arXiv:2603.06380`):

1. **Original KBR self-correction** (`kbrOrigSecondOrder`): exact quadratic bias formula
   showing the uncancelled residual `c * (Θ(x₀) - ∑ i, Θ_i(x_i) * P_i)`.
2. **Repaired Lemma A.1.1** (`kbrExactSecondOrder`): exact second-order correction eliminating
   all quadratic terms (`kbrExactSecondOrder_quadratic` and stencil-generalized
   `kbrExactSecondOrder_quadratic_stencil`), together with its subtraction form
   (`kbrExactSecondOrder_eq_sub`).
3. **Algorithm 1 literal formula** (`kbrAlgOne`): exact quadratic error decomposition
   (`kbrAlgOne_quadratic_residual`), exactness on even quadratics (`kbrAlgOne_even_quadratic`),
   and failure on linear fields with Gaussian KBR weights (`kbrAlgOne_linear_counterexample`).
4. **Literal paper formula discrepancies** (`kbrPaperEq6`, `kbrPaperSignErr`): all-Gaussian
   counterexamples disproving exactness of the literal Eq. `(6)` expression (with both extended
   Gaussian training variances and test-weight variances) on quadratic and linear fields, and
   proving the `+ 2 * c * Θ(x₀)` overshoot from the sign discrepancy in proof line 298.
5. **Joint non-vacuity witnesses**: an all-Gaussian KBR witness on an extended 5-point stencil
   (`kbrExactSecondOrder_gaussian_witness`) using
   `existsUnique_lagrangeMultiplier_gaussianKBRWeight`, and a single-stencil witness with Gaussian
   test weights and signed training weights (`kbrExactSecondOrder_singleStencil_witness`).

## Main declarations

* `Papers.arxiv_2603_06380.kbrWeightedSum_quadratic1D`,
  `Papers.arxiv_2603_06380.secondMomentError_eq_add_sub_sq`: quadratic expansion of
  `kbrWeightedSum` on `quadratic1D` and variance-shift identity for `secondMomentError`.
* `Papers.arxiv_2603_06380.kbrOrigSecondOrder`,
  `Papers.arxiv_2603_06380.kbrOrigSecondOrder_def`,
  `Papers.arxiv_2603_06380.kbrOrigSecondOrder_quadratic`,
  `Papers.arxiv_2603_06380.kbrOrigSecondOrder_quadratic_stencil`,
  `Papers.arxiv_2603_06380.kbrOrigSecondOrder_counterexample_sq`: original KBR self-correction
  and its residual thermal error on unseen points with all-Gaussian weights.
* `Papers.arxiv_2603_06380.kbrExactSecondOrder`,
  `Papers.arxiv_2603_06380.kbrExactSecondOrder_def`,
  `Papers.arxiv_2603_06380.kbrExactSecondOrder_eq_sub`,
  `Papers.arxiv_2603_06380.kbrExactSecondOrder_quadratic`,
  `Papers.arxiv_2603_06380.kbrExactSecondOrder_quadratic_stencil`: repaired Lemma A.1.1 and
  exact reproduction of all 1D quadratic polynomials.
* `Papers.arxiv_2603_06380.kbrAlgOne`, `Papers.arxiv_2603_06380.kbrAlgOne_def`,
  `Papers.arxiv_2603_06380.kbrAlgOne_eq_kbrExactSecondOrder`,
  `Papers.arxiv_2603_06380.kbrAlgOne_const_of_weightSum_eq_one`,
  `Papers.arxiv_2603_06380.kbrAlgOne_quadratic_residual`,
  `Papers.arxiv_2603_06380.kbrAlgOne_even_quadratic`,
  `Papers.arxiv_2603_06380.kbrAlgOne_linear_counterexample`: Algorithm 1 formula, constant
  reproduction, quadratic residual identity, even-quadratic exactness, and Gaussian linear
  counterexample.
* `Papers.arxiv_2603_06380.kbrPaperEq6`, `Papers.arxiv_2603_06380.kbrPaperEq6_def`,
  `Papers.arxiv_2603_06380.not_lemma_A_1_1_literal`,
  `Papers.arxiv_2603_06380.kbrPaperEq6_counterexample_sq`,
  `Papers.arxiv_2603_06380.kbrPaperEq6_counterexample_testvar_sq`,
  `Papers.arxiv_2603_06380.kbrPaperEq6_counterexample_linear`,
  `kbrPaperEq6_counterexample_testvar_linear`: literal Eq. (6), direct negation of the
  universally quantified literal Lemma A.1.1
  statement, and all-Gaussian quadratic and linear counterexamples.
* `Papers.arxiv_2603_06380.kbrPaperSignErr`, `Papers.arxiv_2603_06380.kbrPaperSignErr_def`,
  `Papers.arxiv_2603_06380.kbrPaperSignErr_eq_add_two_mul`,
  `Papers.arxiv_2603_06380.kbrPaperSignErr_eq_add_two_mul_stencil`,
  `Papers.arxiv_2603_06380.kbrPaperSignErr_counterexample_sq`: sign-error variant matching the
  literal subtraction in Eq. (6) with training-point predictors.
* `Papers.arxiv_2603_06380.kbrExactSecondOrder_gaussian_witness`,
  `Papers.arxiv_2603_06380.kbrExactSecondOrder_singleStencil_witness`: joint non-vacuity
  witnesses for `kbrExactSecondOrder` on an extended 5-point all-Gaussian stencil and on a
  3-point single stencil with Gaussian test weights and signed training weights.

## Source correspondence

All references are to `iclr2026_conference.tex`:
* Appendix A.1 (`\label{asec:secendordercorrection}`, Eq. (7), lines 288–293):
  `Papers.arxiv_2603_06380.kbrOrigSecondOrder`,
  `Papers.arxiv_2603_06380.kbrOrigSecondOrder_quadratic`,
  `Papers.arxiv_2603_06380.kbrOrigSecondOrder_counterexample_sq`.
* Appendix A.1 (Lemma A.1.1, Eq. (6), Eq. (8), lines 274–301):
  `Papers.arxiv_2603_06380.kbrExactSecondOrder`,
  `Papers.arxiv_2603_06380.kbrExactSecondOrder_eq_sub`,
  `Papers.arxiv_2603_06380.kbrExactSecondOrder_quadratic`,
  `Papers.arxiv_2603_06380.kbrExactSecondOrder_quadratic_stencil`,
  `Papers.arxiv_2603_06380.kbrPaperEq6`,
  `Papers.arxiv_2603_06380.not_lemma_A_1_1_literal`,
  `Papers.arxiv_2603_06380.kbrPaperSignErr`.
* Appendix A.1 (`\label{alg:kbr_explicit}`, lines 305–339):
  `Papers.arxiv_2603_06380.kbrAlgOne`, `Papers.arxiv_2603_06380.kbrAlgOne_quadratic_residual`,
  `Papers.arxiv_2603_06380.kbrAlgOne_even_quadratic`,
  `Papers.arxiv_2603_06380.kbrAlgOne_linear_counterexample`.

## Formalization notes

1. In Eq. (6) (`\label{eq:new_2nd_corr}`, lines 277–278) and proof line 297, the numerator inside
   the correction sum uses `\phi^{(1)}(x)` (test-point predictor) instead of `\phi^{(1)}(x_i)`
   (training-point predictor); proof line 298 then evaluates `\phi^{(1)}(x)` as
   `x_i^2 + \Theta(x_i)` as if `\phi^{(1)}(x_i)` had been written
   (`not_lemma_A_1_1_literal`, `kbrPaperEq6_counterexample_sq`,
   `kbrPaperEq6_counterexample_testvar_sq`, `kbrPaperEq6_counterexample_linear`,
   `kbrPaperEq6_counterexample_testvar_linear`).
2. In Eq. (6) (`\label{eq:new_2nd_corr}`, line 278), the correction sum is subtracted while proof
   line 298 drops the minus sign when simplifying `x_i^2 - (x_i^2 + \Theta(x_i))`, yielding
   `+\Theta(x_i)` rather than `-\Theta(x_i)`. Subtracting with `\phi^{(1)}(x_i)` produces
   `\phi(x) + 2c\,\Theta(x)` (`kbrPaperSignErr_eq_add_two_mul`,
   `kbrPaperSignErr_counterexample_sq`); adding the correction term (`kbrExactSecondOrder`) or
   reversing the numerator (`kbrExactSecondOrder_eq_sub`) yields exact quadratic reproduction.
3. Algorithm 1 (`\label{alg:kbr_explicit}`, lines 322–335) likewise substitutes `\phi^{(1)}(x)`
   and test-point weights `P` inside `\Theta(x_i)` (`kbrAlgOne`), canceling `c` on quadratics
   (`kbrAlgOne_even_quadratic`) while retaining a nonzero linear residual proportional to `b`
   (`kbrAlgOne_quadratic_residual`, `kbrAlgOne_linear_counterexample`).
* Non-degeneracy domain note: requiring `\Theta(x_i) ≠ 0` at every active node with strictly
  positive Gaussian weights necessitates an extended training stencil `y` whose open convex hull
  contains all `x_i` (`kbrExactSecondOrder_gaussian_witness`), while single-stencil operation
  uses signed first-moment-consistent training weights
  (`kbrExactSecondOrder_singleStencil_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2603_06380

section BridgeLemmas

variable {ι : Type*} [Fintype ι]

/-- Quadratic expansion of `kbrWeightedSum` on `quadratic1D a b c` under first-moment
consistency at `x₀`. -/
theorem kbrWeightedSum_quadratic1D {x P : ι → ℝ} {x₀ : ℝ}
    (hcons : IsFirstMomentConsistent x P x₀) (a b c : ℝ) :
    kbrWeightedSum x (quadratic1D a b c) P =
      quadratic1D a b c x₀ + c * secondMomentError x P x₀ := by
  have hfn : quadratic1D a b c = fun t ↦ a + b * t + c * t ^ 2 :=
    funext (quadratic1D_def a b c)
  rw [quadratic1D_def]
  nth_rw 1 [hfn]
  exact kbrWeightedSum_quadratic hcons a b c

/-- Under normalized weights (`weightSum P = 1`), `secondMomentError x P z` shifts from
`secondMomentError x P x₀` by `x₀ ^ 2 - z ^ 2`. -/
theorem secondMomentError_eq_add_sub_sq {x P : ι → ℝ} (hsum : weightSum P = 1) (x₀ z : ℝ) :
    secondMomentError x P z = secondMomentError x P x₀ + (x₀ ^ 2 - z ^ 2) := by
  rw [secondMomentError_def, secondMomentError_def]
  rw [weightSum_def] at hsum
  have hterm : ∀ i, (x i ^ 2 - z ^ 2) * P i =
      (x i ^ 2 - x₀ ^ 2) * P i + (x₀ ^ 2 - z ^ 2) * P i := fun i ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one]

end BridgeLemmas

/-! ### 1. Original KBR Self-Correction -/

section OriginalSecondOrder

variable {ι : Type*} [Fintype ι]

/-- Original KBR second-order self-correction `∑ i, (2 * φ (x i) - phi1Train i) * P i` using
training-point first-order predictions `phi1Train i`. -/
def kbrOrigSecondOrder (x : ι → ℝ) (φ : ℝ → ℝ) (P : ι → ℝ) (phi1Train : ι → ℝ) : ℝ :=
  ∑ i, (2 * φ (x i) - phi1Train i) * P i

/-- Definitional formula for `kbrOrigSecondOrder`. -/
theorem kbrOrigSecondOrder_def (x : ι → ℝ) (φ : ℝ → ℝ) (P : ι → ℝ) (phi1Train : ι → ℝ) :
    kbrOrigSecondOrder x φ P phi1Train = ∑ i, (2 * φ (x i) - phi1Train i) * P i :=
  rfl

/-- `kbrOrigSecondOrder` vanishes under zero weights. -/
@[simp, grind =]
theorem kbrOrigSecondOrder_zero_weights (x : ι → ℝ) (φ : ℝ → ℝ) (phi1Train : ι → ℝ) :
    kbrOrigSecondOrder x φ 0 phi1Train = 0 := by
  simp [kbrOrigSecondOrder_def]

/-- `kbrOrigSecondOrder` on a constant field `c` with matching constant training predictions
equals `c * weightSum P`. -/
@[simp]
theorem kbrOrigSecondOrder_const (x : ι → ℝ) (c : ℝ) (P : ι → ℝ) :
    kbrOrigSecondOrder x (fun _ ↦ c) P (fun _ ↦ c) = c * weightSum P := by
  rw [kbrOrigSecondOrder_def, weightSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Additivity of `kbrOrigSecondOrder` in the field and training predictions. -/
@[simp]
theorem kbrOrigSecondOrder_add (x : ι → ℝ) (φ ψ : ℝ → ℝ) (P phi1 psi1 : ι → ℝ) :
    kbrOrigSecondOrder x (fun t ↦ φ t + ψ t) P (phi1 + psi1) =
      kbrOrigSecondOrder x φ P phi1 + kbrOrigSecondOrder x ψ P psi1 := by
  simp only [kbrOrigSecondOrder_def, Pi.add_apply]
  have hterm : ∀ i, (2 * (φ (x i) + ψ (x i)) - (phi1 i + psi1 i)) * P i =
      (2 * φ (x i) - phi1 i) * P i + (2 * ψ (x i) - psi1 i) * P i := fun i ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib]

/-- Scalar homogeneity of `kbrOrigSecondOrder` in the field and training predictions. -/
@[simp]
theorem kbrOrigSecondOrder_smul (x : ι → ℝ) (r : ℝ) (φ : ℝ → ℝ) (P phi1 : ι → ℝ) :
    kbrOrigSecondOrder x (fun t ↦ r * φ t) P (r • phi1) = r * kbrOrigSecondOrder x φ P phi1 := by
  simp only [kbrOrigSecondOrder_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Stencil-generalized quadratic expansion of `kbrOrigSecondOrder`: when `P` is first-moment
consistent at `x₀` and each active training weight `Q i` on stencil `y` is first-moment
consistent at `x i`, `kbrOrigSecondOrder` equals
`φ(x₀) + c * (Θ_P(x₀) - ∑ i, Θ_{Q i}(x_i) * P_i)`. -/
theorem kbrOrigSecondOrder_quadratic_stencil {κ : Type*} [Fintype κ]
    {x P : ι → ℝ} {y : κ → ℝ} {x₀ : ℝ}
    (hP : IsFirstMomentConsistent x P x₀) {Q : ι → κ → ℝ}
    (hQ : ∀ i, P i ≠ 0 → IsFirstMomentConsistent y (Q i) (x i)) (a b c : ℝ) :
    kbrOrigSecondOrder x (quadratic1D a b c) P
      (fun i ↦ kbrWeightedSum y (quadratic1D a b c) (Q i)) =
      quadratic1D a b c x₀ +
        c * (secondMomentError x P x₀ - ∑ i, secondMomentError y (Q i) (x i) * P i) := by
  rw [kbrOrigSecondOrder_def]
  have hterm : ∀ i,
      (2 * quadratic1D a b c (x i) - kbrWeightedSum y (quadratic1D a b c) (Q i)) * P i =
        quadratic1D a b c (x i) * P i - c * (secondMomentError y (Q i) (x i) * P i) := by
    intro i
    by_cases hPi : P i = 0
    · simp [hPi]
    · rw [kbrWeightedSum_quadratic1D (hQ i hPi) a b c]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_phi : ∑ i, quadratic1D a b c (x i) * P i =
      quadratic1D a b c x₀ + c * secondMomentError x P x₀ := by
    rw [← kbrWeightedSum_def]
    exact kbrWeightedSum_quadratic1D hP a b c
  rw [hsum_phi]
  ring

/-- Quadratic expansion of `kbrOrigSecondOrder` on a single stencil `x`. -/
theorem kbrOrigSecondOrder_quadratic {x P : ι → ℝ} {x₀ : ℝ}
    (hP : IsFirstMomentConsistent x P x₀) {Q : ι → ι → ℝ}
    (hQ : ∀ i, P i ≠ 0 → IsFirstMomentConsistent x (Q i) (x i)) (a b c : ℝ) :
    kbrOrigSecondOrder x (quadratic1D a b c) P
      (fun i ↦ kbrWeightedSum x (quadratic1D a b c) (Q i)) =
      quadratic1D a b c x₀ +
        c * (secondMomentError x P x₀ - ∑ i, secondMomentError x (Q i) (x i) * P i) :=
  kbrOrigSecondOrder_quadratic_stencil hP hQ a b c

end OriginalSecondOrder

/-! ### 2. Repaired Second-Order Correction -/

section ExactSecondOrder

variable {ι : Type*} [Fintype ι]

/-- Repaired exact second-order KBR predictor:
`kbrWeightedSum x φ P + secondMomentError x P x₀ * ∑ i, ((φ (x i) - phi1Train i) /`
`thetaTrain i) * P i`, where `phi1Train i` and `thetaTrain i` are the training-point
first-order prediction and second-moment error at `x i`. -/
noncomputable def kbrExactSecondOrder (x : ι → ℝ) (φ : ℝ → ℝ) (P : ι → ℝ) (x₀ : ℝ)
    (phi1Train thetaTrain : ι → ℝ) : ℝ :=
  kbrWeightedSum x φ P +
    secondMomentError x P x₀ * ∑ i, ((φ (x i) - phi1Train i) / thetaTrain i) * P i

/-- Definitional formula for `kbrExactSecondOrder`. -/
theorem kbrExactSecondOrder_def (x : ι → ℝ) (φ : ℝ → ℝ) (P : ι → ℝ) (x₀ : ℝ)
    (phi1Train thetaTrain : ι → ℝ) :
    kbrExactSecondOrder x φ P x₀ phi1Train thetaTrain =
      kbrWeightedSum x φ P +
        secondMomentError x P x₀ * ∑ i, ((φ (x i) - phi1Train i) / thetaTrain i) * P i :=
  rfl

/-- Equivalent subtraction form of `kbrExactSecondOrder` with negated numerator
`phi1Train i - φ (x i)`. -/
theorem kbrExactSecondOrder_eq_sub (x : ι → ℝ) (φ : ℝ → ℝ) (P : ι → ℝ) (x₀ : ℝ)
    (phi1Train thetaTrain : ι → ℝ) :
    kbrExactSecondOrder x φ P x₀ phi1Train thetaTrain =
      kbrWeightedSum x φ P -
        secondMomentError x P x₀ * ∑ i, ((phi1Train i - φ (x i)) / thetaTrain i) * P i := by
  rw [kbrExactSecondOrder_def]
  have hterm : ∀ i, ((φ (x i) - phi1Train i) / thetaTrain i) * P i =
      -(((phi1Train i - φ (x i)) / thetaTrain i) * P i) := fun i ↦ by ring
  simp_rw [hterm, Finset.sum_neg_distrib]
  ring

/-- `kbrExactSecondOrder` vanishes under zero weights. -/
@[simp, grind =]
theorem kbrExactSecondOrder_zero_weights (x : ι → ℝ) (φ : ℝ → ℝ) (x₀ : ℝ)
    (phi1Train thetaTrain : ι → ℝ) :
    kbrExactSecondOrder x φ 0 x₀ phi1Train thetaTrain = 0 := by
  rw [kbrExactSecondOrder_def, kbrWeightedSum_def, secondMomentError_zero_right]
  simp

/-- `kbrExactSecondOrder` on a constant field `c` with matching constant training predictions
equals `c * weightSum P`. -/
@[simp]
theorem kbrExactSecondOrder_const (x : ι → ℝ) (c : ℝ) (P : ι → ℝ) (x₀ : ℝ)
    (thetaTrain : ι → ℝ) :
    kbrExactSecondOrder x (fun _ ↦ c) P x₀ (fun _ ↦ c) thetaTrain = c * weightSum P := by
  rw [kbrExactSecondOrder_def, kbrWeightedSum_const]
  simp

private lemma sum_corr_quadratic_eq_neg {κ : Type*} [Fintype κ]
    {x P : ι → ℝ} {y : κ → ℝ} (hsum : weightSum P = 1) {Q : ι → κ → ℝ}
    (hQ : ∀ i, P i ≠ 0 →
      IsFirstMomentConsistent y (Q i) (x i) ∧ secondMomentError y (Q i) (x i) ≠ 0)
    (a b c : ℝ) :
    ∑ i, ((quadratic1D a b c (x i) - kbrWeightedSum y (quadratic1D a b c) (Q i)) /
        secondMomentError y (Q i) (x i)) * P i = -c := by
  have hterm : ∀ i,
      ((quadratic1D a b c (x i) - kbrWeightedSum y (quadratic1D a b c) (Q i)) /
          secondMomentError y (Q i) (x i)) * P i = -c * P i := by
    intro i
    by_cases hPi : P i = 0
    · simp [hPi]
    · obtain ⟨hQi, hθi⟩ := hQ i hPi
      rw [kbrWeightedSum_quadratic1D hQi a b c]
      have hnum : quadratic1D a b c (x i) -
          (quadratic1D a b c (x i) + c * secondMomentError y (Q i) (x i)) =
          -c * secondMomentError y (Q i) (x i) := by ring
      rw [hnum, mul_div_cancel_right₀ (-c) hθi]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← weightSum_def, hsum, mul_one]

/-- Stencil-generalized exact second-order reproduction: whenever test weights `P` are
first-moment consistent at `x₀` and training weights `Q i` over stencil `y` are first-moment
consistent at `x i` with nonzero second-moment error at every active node `P i ≠ 0`,
`kbrExactSecondOrder` reproduces `quadratic1D a b c x₀` exactly for all `a, b, c`. -/
theorem kbrExactSecondOrder_quadratic_stencil {κ : Type*} [Fintype κ]
    {x P : ι → ℝ} {y : κ → ℝ} {x₀ : ℝ}
    (hP : IsFirstMomentConsistent x P x₀) {Q : ι → κ → ℝ}
    (hQ : ∀ i, P i ≠ 0 →
      IsFirstMomentConsistent y (Q i) (x i) ∧ secondMomentError y (Q i) (x i) ≠ 0)
    (a b c : ℝ) :
    kbrExactSecondOrder x (quadratic1D a b c) P x₀
      (fun i ↦ kbrWeightedSum y (quadratic1D a b c) (Q i))
      (fun i ↦ secondMomentError y (Q i) (x i)) =
      quadratic1D a b c x₀ := by
  rw [kbrExactSecondOrder_def, kbrWeightedSum_quadratic1D hP a b c,
    sum_corr_quadratic_eq_neg hP.1 hQ a b c]
  ring

/-- Single-stencil exact second-order reproduction: for all `a, b, c, x₀`, `kbrExactSecondOrder`
reproduces `quadratic1D a b c x₀` exactly when `P` is first-moment consistent at `x₀` and `Q i`
is first-moment consistent at `x i` with nonzero second-moment error at every active node
`P i ≠ 0`. -/
theorem kbrExactSecondOrder_quadratic {x P : ι → ℝ} {x₀ : ℝ}
    (hP : IsFirstMomentConsistent x P x₀) {Q : ι → ι → ℝ}
    (hQ : ∀ i, P i ≠ 0 →
      IsFirstMomentConsistent x (Q i) (x i) ∧ secondMomentError x (Q i) (x i) ≠ 0)
    (a b c : ℝ) :
    kbrExactSecondOrder x (quadratic1D a b c) P x₀
      (fun i ↦ kbrWeightedSum x (quadratic1D a b c) (Q i))
      (fun i ↦ secondMomentError x (Q i) (x i)) =
      quadratic1D a b c x₀ :=
  kbrExactSecondOrder_quadratic_stencil hP hQ a b c

end ExactSecondOrder

/-! ### 3. Algorithm 1 Literal Formula and Quadratic Residual -/

section AlgorithmOne

variable {ι : Type*} [Fintype ι]

/-- Second-order correction variant that reuses the test-point predictor `kbrWeightedSum x φ P` in
the numerator and the test-point weights `P` inside the node-wise denominators
`secondMomentError x P (x i)`. -/
noncomputable def kbrAlgOne (x : ι → ℝ) (φ : ℝ → ℝ) (P : ι → ℝ) (x₀ : ℝ) : ℝ :=
  let phi1 := kbrWeightedSum x φ P
  let thetaX := secondMomentError x P x₀
  phi1 + thetaX * ∑ i, ((φ (x i) - phi1) / secondMomentError x P (x i)) * P i

/-- Definitional formula for `kbrAlgOne`. -/
theorem kbrAlgOne_def (x : ι → ℝ) (φ : ℝ → ℝ) (P : ι → ℝ) (x₀ : ℝ) :
    kbrAlgOne x φ P x₀ =
      kbrWeightedSum x φ P +
        secondMomentError x P x₀ *
          ∑ i, ((φ (x i) - kbrWeightedSum x φ P) / secondMomentError x P (x i)) * P i :=
  rfl

/-- `kbrAlgOne` coincides with `kbrExactSecondOrder` evaluated at constant training predictor
`fun _ ↦ kbrWeightedSum x φ P` and test-weight variance `fun i ↦ secondMomentError x P (x i)`. -/
theorem kbrAlgOne_eq_kbrExactSecondOrder (x : ι → ℝ) (φ : ℝ → ℝ) (P : ι → ℝ) (x₀ : ℝ) :
    kbrAlgOne x φ P x₀ =
      kbrExactSecondOrder x φ P x₀ (fun _ ↦ kbrWeightedSum x φ P)
        (fun i ↦ secondMomentError x P (x i)) :=
  rfl

/-- `kbrAlgOne` vanishes under zero weights. -/
@[simp, grind =]
theorem kbrAlgOne_zero_weights (x : ι → ℝ) (φ : ℝ → ℝ) (x₀ : ℝ) :
    kbrAlgOne x φ 0 x₀ = 0 := by
  rw [kbrAlgOne_eq_kbrExactSecondOrder, kbrExactSecondOrder_zero_weights]

/-- Under normalized weights (`weightSum P = 1`), `kbrAlgOne` reproduces any constant field `c`. -/
theorem kbrAlgOne_const_of_weightSum_eq_one {x P : ι → ℝ} (hsum : weightSum P = 1)
    (c x₀ : ℝ) :
    kbrAlgOne x (fun _ ↦ c) P x₀ = c := by
  rw [kbrAlgOne_def, kbrWeightedSum_const, hsum, mul_one]
  simp

/-- Exact quadratic decomposition of `kbrAlgOne`: under first-moment consistency at `x₀` and
nonzero `secondMomentError x P (x i)` on active nodes, the quadratic `c`-error cancels while a
linear-coefficient `b`-residual remains. -/
theorem kbrAlgOne_quadratic_residual {x P : ι → ℝ} {x₀ : ℝ}
    (hP : IsFirstMomentConsistent x P x₀)
    (hθ : ∀ i, P i ≠ 0 → secondMomentError x P (x i) ≠ 0) (a b c : ℝ) :
    kbrAlgOne x (quadratic1D a b c) P x₀ =
      quadratic1D a b c x₀ +
        b * secondMomentError x P x₀ *
          ∑ i, ((x i - x₀) / secondMomentError x P (x i)) * P i := by
  rw [kbrAlgOne_def, kbrWeightedSum_quadratic1D hP a b c]
  have hterm : ∀ i,
      ((quadratic1D a b c (x i) -
          (quadratic1D a b c x₀ + c * secondMomentError x P x₀)) /
          secondMomentError x P (x i)) * P i =
        b * (((x i - x₀) / secondMomentError x P (x i)) * P i) - c * P i := by
    intro i
    by_cases hPi : P i = 0
    · simp [hPi]
    · have hθi : secondMomentError x P (x i) ≠ 0 := hθ i hPi
      have hshift : secondMomentError x P (x i) =
          secondMomentError x P x₀ + (x₀ ^ 2 - x i ^ 2) :=
        secondMomentError_eq_add_sub_sq hP.1 x₀ (x i)
      have hnum : quadratic1D a b c (x i) -
          (quadratic1D a b c x₀ + c * secondMomentError x P x₀) =
          b * (x i - x₀) - c * secondMomentError x P (x i) := by
        rw [quadratic1D_def, quadratic1D_def, hshift]
        ring
      rw [hnum, sub_div, mul_div_assoc, mul_div_cancel_right₀ c hθi]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsumP : ∑ i, P i = 1 := by
    rw [← weightSum_def]
    exact hP.1
  rw [hsumP, mul_one]
  ring

/-- `kbrAlgOne` is exact on even quadratics `quadratic1D a 0 c` whenever `P` is first-moment
consistent at `x₀` and `secondMomentError x P (x i) ≠ 0` on active nodes. -/
theorem kbrAlgOne_even_quadratic {x P : ι → ℝ} {x₀ : ℝ}
    (hP : IsFirstMomentConsistent x P x₀)
    (hθ : ∀ i, P i ≠ 0 → secondMomentError x P (x i) ≠ 0) (a c : ℝ) :
    kbrAlgOne x (quadratic1D a 0 c) P x₀ = quadratic1D a 0 c x₀ := by
  rw [kbrAlgOne_quadratic_residual hP hθ a 0 c, zero_mul, zero_mul, add_zero]

end AlgorithmOne

/-! ### 4. Literal Paper Equation (6) and Sign-Error Variants -/

section PaperLiteralVariants

variable {ι : Type*} [Fintype ι]

/-- Subtracted second-order correction using the test-point predictor `kbrWeightedSum x φ P` in
the numerator and training variances `thetaTrain i` in the denominator. -/
noncomputable def kbrPaperEq6 (x : ι → ℝ) (φ : ℝ → ℝ) (P : ι → ℝ) (x₀ : ℝ)
    (thetaTrain : ι → ℝ) : ℝ :=
  kbrWeightedSum x φ P -
    secondMomentError x P x₀ * ∑ i, ((φ (x i) - kbrWeightedSum x φ P) / thetaTrain i) * P i

/-- Definitional formula for `kbrPaperEq6`. -/
theorem kbrPaperEq6_def (x : ι → ℝ) (φ : ℝ → ℝ) (P : ι → ℝ) (x₀ : ℝ)
    (thetaTrain : ι → ℝ) :
    kbrPaperEq6 x φ P x₀ thetaTrain =
      kbrWeightedSum x φ P -
        secondMomentError x P x₀ * ∑ i, ((φ (x i) - kbrWeightedSum x φ P) / thetaTrain i) * P i :=
  rfl

/-- `kbrPaperEq6` vanishes under zero weights. -/
@[simp, grind =]
theorem kbrPaperEq6_zero_weights (x : ι → ℝ) (φ : ℝ → ℝ) (x₀ : ℝ) (thetaTrain : ι → ℝ) :
    kbrPaperEq6 x φ 0 x₀ thetaTrain = 0 := by
  rw [kbrPaperEq6_def, kbrWeightedSum_def, secondMomentError_zero_right]
  simp

/-- Sign-reversed variant subtracting the correction sum with training-point predictions
`phi1Train i` and training variances `thetaTrain i`. -/
noncomputable def kbrPaperSignErr (x : ι → ℝ) (φ : ℝ → ℝ) (P : ι → ℝ) (x₀ : ℝ)
    (phi1Train thetaTrain : ι → ℝ) : ℝ :=
  kbrWeightedSum x φ P -
    secondMomentError x P x₀ * ∑ i, ((φ (x i) - phi1Train i) / thetaTrain i) * P i

/-- Definitional formula for `kbrPaperSignErr`. -/
theorem kbrPaperSignErr_def (x : ι → ℝ) (φ : ℝ → ℝ) (P : ι → ℝ) (x₀ : ℝ)
    (phi1Train thetaTrain : ι → ℝ) :
    kbrPaperSignErr x φ P x₀ phi1Train thetaTrain =
      kbrWeightedSum x φ P -
        secondMomentError x P x₀ * ∑ i, ((φ (x i) - phi1Train i) / thetaTrain i) * P i :=
  rfl

/-- `kbrPaperSignErr` vanishes under zero weights. -/
@[simp, grind =]
theorem kbrPaperSignErr_zero_weights (x : ι → ℝ) (φ : ℝ → ℝ) (x₀ : ℝ)
    (phi1Train thetaTrain : ι → ℝ) :
    kbrPaperSignErr x φ 0 x₀ phi1Train thetaTrain = 0 := by
  rw [kbrPaperSignErr_def, kbrWeightedSum_def, secondMomentError_zero_right]
  simp

/-- Stencil-generalized expansion of `kbrPaperSignErr` on `quadratic1D a b c`: subtracting the
correction sum doubles the second-order error to `φ(x₀) + 2 * c * Θ(x₀)`. -/
theorem kbrPaperSignErr_eq_add_two_mul_stencil {κ : Type*} [Fintype κ]
    {x P : ι → ℝ} {y : κ → ℝ} {x₀ : ℝ}
    (hP : IsFirstMomentConsistent x P x₀) {Q : ι → κ → ℝ}
    (hQ : ∀ i, P i ≠ 0 →
      IsFirstMomentConsistent y (Q i) (x i) ∧ secondMomentError y (Q i) (x i) ≠ 0)
    (a b c : ℝ) :
    kbrPaperSignErr x (quadratic1D a b c) P x₀
      (fun i ↦ kbrWeightedSum y (quadratic1D a b c) (Q i))
      (fun i ↦ secondMomentError y (Q i) (x i)) =
      quadratic1D a b c x₀ + 2 * c * secondMomentError x P x₀ := by
  rw [kbrPaperSignErr_def, kbrWeightedSum_quadratic1D hP a b c,
    sum_corr_quadratic_eq_neg hP.1 hQ a b c]
  ring

/-- Single-stencil expansion of `kbrPaperSignErr` on `quadratic1D a b c`, giving
`quadratic1D a b c x₀ + 2 * c * secondMomentError x P x₀`. -/
theorem kbrPaperSignErr_eq_add_two_mul {x P : ι → ℝ} {x₀ : ℝ}
    (hP : IsFirstMomentConsistent x P x₀) {Q : ι → ι → ℝ}
    (hQ : ∀ i, P i ≠ 0 →
      IsFirstMomentConsistent x (Q i) (x i) ∧ secondMomentError x (Q i) (x i) ≠ 0)
    (a b c : ℝ) :
    kbrPaperSignErr x (quadratic1D a b c) P x₀
      (fun i ↦ kbrWeightedSum x (quadratic1D a b c) (Q i))
      (fun i ↦ secondMomentError x (Q i) (x i)) =
      quadratic1D a b c x₀ + 2 * c * secondMomentError x P x₀ :=
  kbrPaperSignErr_eq_add_two_mul_stencil hP hQ a b c

end PaperLiteralVariants

/-! ### 5. Counterexamples and Joint Non-Vacuity Witnesses -/

section CounterexamplesAndWitnesses

private lemma exp_one_gt_two_seven : (27 / 10 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma exp_neg_lt_one_div {a b : ℝ} (hb : 0 < b) (hab : b < Real.exp a) :
    Real.exp (-a) < 1 / b := by
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ hb hab

private lemma fin2_gaussian_test_props :
    let x : Fin 2 → ℝ := ![0, 2]
    ∃ xTilde : ℝ,
      let P : Fin 2 → ℝ := gaussianKBRWeight x 1 xTilde
      (∀ i, 0 < P i) ∧
        P = ![3 / 4, 1 / 4] ∧
        IsFirstMomentConsistent x P (1 / 2) ∧
        secondMomentError x P (1 / 2) = 3 / 4 ∧
        secondMomentError x P (x 0) = 1 ∧
        secondMomentError x P (x 1) = -3 := by
  intro x
  have hx₀ : (1 / 2 : ℝ) ∈ Set.Ioo (Finset.univ.inf' Finset.univ_nonempty x)
      (Finset.univ.sup' Finset.univ_nonempty x) := by
    refine ⟨?_, ?_⟩
    · calc Finset.univ.inf' Finset.univ_nonempty x ≤ x 0 := Finset.inf'_le x (Finset.mem_univ 0)
        _ < 1 / 2 := by simp [x]
    · calc (1 / 2 : ℝ) < x 1 := by simp [x]; norm_num
        _ ≤ Finset.univ.sup' Finset.univ_nonempty x := Finset.le_sup' x (Finset.mem_univ 1)
  obtain ⟨xTilde, ⟨hcons, _⟩, _⟩ :=
    existsUnique_lagrangeMultiplier_gaussianKBRWeight one_pos hx₀
  let P : Fin 2 → ℝ := gaussianKBRWeight x 1 xTilde
  have hsum : P 0 + P 1 = 1 := by
    have h1 := hcons.1
    rwa [weightSum_def, Fin.sum_univ_two] at h1
  have hfm : 0 * P 0 + 2 * P 1 = 1 / 2 := by
    have h2 := hcons.2
    rw [firstMoment_def, Fin.sum_univ_two] at h2
    simpa [x] using h2
  have hP1 : P 1 = 1 / 4 := by linarith
  have hP0 : P 0 = 3 / 4 := by linarith
  have hPeq : P = ![3 / 4, 1 / 4] := by
    ext i
    fin_cases i <;> simp [hP0, hP1]
  refine ⟨xTilde, fun i ↦ gaussianKBRWeight_pos x 1 xTilde i, hPeq, hcons, ?_, ?_, ?_⟩
  · change secondMomentError x P (1 / 2) = 3 / 4
    rw [secondMomentError_def, Fin.sum_univ_two, hPeq]
    simp [x]; norm_num
  · change secondMomentError x P (x 0) = 1
    rw [secondMomentError_def, Fin.sum_univ_two, hPeq]
    simp [x]; norm_num
  · change secondMomentError x P (x 1) = -3
    rw [secondMomentError_def, Fin.sum_univ_two, hPeq]
    simp [x]; norm_num

private lemma fin2_symm_gaussian_train_props :
    let x : Fin 2 → ℝ := ![0, 2]
    let y : Fin 4 → ℝ := ![-2, 0, 2, 4]
    ∃ xTildeTrain : Fin 2 → ℝ,
      let Q : Fin 2 → Fin 4 → ℝ := fun i ↦ gaussianKBRWeight y 1 (xTildeTrain i)
      (∀ i j, 0 < Q i j) ∧
        (∀ i, IsFirstMomentConsistent y (Q i) (x i) ∧ 0 < secondMomentError y (Q i) (x i)) ∧
        secondMomentError y (Q 1) (x 1) = secondMomentError y (Q 0) (x 0) ∧
        secondMomentError y (Q 0) (x 0) < 3 / 4 := by
  intro x y
  have hyx : ∀ i : Fin 2, x i ∈ Set.Ioo (Finset.univ.inf' Finset.univ_nonempty y)
      (Finset.univ.sup' Finset.univ_nonempty y) := by
    intro i
    have hbounds : (-2 : ℝ) < x i ∧ x i < 4 := by fin_cases i <;> norm_num [x]
    refine ⟨?_, ?_⟩
    · calc Finset.univ.inf' Finset.univ_nonempty y ≤ y 0 := Finset.inf'_le y (Finset.mem_univ 0)
        _ < x i := by simp only [y, Matrix.cons_val_zero]; exact hbounds.1
    · calc x i < y 3 := by simp only [y, Matrix.cons_val]; exact hbounds.2
        _ ≤ Finset.univ.sup' Finset.univ_nonempty y := Finset.le_sup' y (Finset.mem_univ 3)
  obtain ⟨t₀, ⟨hQ0, hθ0⟩, _⟩ := existsUnique_lagrangeMultiplier_gaussianKBRWeight one_pos (hyx 0)
  obtain ⟨t₁, ⟨hQ1, hθ1⟩, ht₁_uniq⟩ :=
    existsUnique_lagrangeMultiplier_gaussianKBRWeight one_pos (hyx 1)
  let Q0 := gaussianKBRWeight y 1 t₀
  have hrev_y : ∀ j : Fin 4, y j = 2 - y (Fin.rev j) := fun j ↦ by
    fin_cases j <;> norm_num [y, Fin.rev]
  have hu_sym : ∀ j : Fin 4, gaussianUnnorm y 1 (2 - t₀) j = gaussianUnnorm y 1 t₀ (Fin.rev j) :=
    fun j ↦ by
      rw [gaussianUnnorm_def, gaussianUnnorm_def, hrev_y j]
      congr 2; ring
  have hden_sym : ∑ j : Fin 4, gaussianUnnorm y 1 (2 - t₀) j =
      ∑ j : Fin 4, gaussianUnnorm y 1 t₀ j := by
    simp_rw [hu_sym]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
  have hQ_sym : ∀ j : Fin 4, gaussianKBRWeight y 1 (2 - t₀) j = Q0 (Fin.rev j) := fun j ↦ by
    dsimp only [Q0]
    rw [gaussianKBRWeight_def, gaussianKBRWeight_def, hu_sym, hden_sym]
  have hcons_sym : IsFirstMomentConsistent y (gaussianKBRWeight y 1 (2 - t₀)) (x 1) := by
    refine ⟨weightSum_gaussianKBRWeight y 1 (2 - t₀), ?_⟩
    rw [firstMoment_def]
    have hsum_y : ∑ j : Fin 4, y j * gaussianKBRWeight y 1 (2 - t₀) j =
        ∑ j : Fin 4, (2 - y (Fin.rev j)) * Q0 (Fin.rev j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hrev_y j, hQ_sym j]
    rw [hsum_y]
    have hrev_sum : ∑ j : Fin 4, (2 - y (Fin.rev j)) * Q0 (Fin.rev j) =
        ∑ j : Fin 4, (2 - y j) * Q0 j :=
      Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
    rw [hrev_sum]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs1 : ∑ j : Fin 4, Q0 j = 1 := by rw [← weightSum_def]; exact hQ0.1
    have hs2 : ∑ j : Fin 4, y j * Q0 j = 0 := by rw [← firstMoment_def]; exact hQ0.2
    rw [hs1, hs2]
    norm_num [x]
  have hθ_sym : 0 < secondMomentError y (gaussianKBRWeight y 1 (2 - t₀)) (x 1) :=
    secondMomentError_pos_of_strictPos hcons_sym (gaussianKBRWeight_pos y 1 (2 - t₀))
      ⟨0, 1, by norm_num [y]⟩
  have ht₁_eq : t₁ = 2 - t₀ := (ht₁_uniq (2 - t₀) ⟨hcons_sym, hθ_sym⟩).symm
  have hθ_eq : secondMomentError y (gaussianKBRWeight y 1 t₁) (x 1) =
      secondMomentError y Q0 (x 0) := by
    rw [ht₁_eq, secondMomentError_eq_sum_sq_sub hcons_sym, secondMomentError_eq_sum_sq_sub hQ0]
    have hterm : ∑ j : Fin 4, (y j - x 1) ^ 2 * gaussianKBRWeight y 1 (2 - t₀) j =
        ∑ j : Fin 4, (y (Fin.rev j) - x 0) ^ 2 * Q0 (Fin.rev j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hQ_sym j, hrev_y j]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hterm]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
  have ht₀_neg : t₀ < 0 := by
    have hy_ne : ∃ i j : Fin 4, y i ≠ y j := ⟨0, 1, by norm_num [y]⟩
    have hmono := strictMono_firstMoment_gaussianKBRWeight (x := y) one_pos hy_ne
    have hfm0 : 0 < firstMoment y (gaussianKBRWeight y 1 0) := by
      rw [firstMoment_def]
      simp_rw [gaussianKBRWeight_def, ← mul_div_assoc, ← Finset.sum_div]
      refine div_pos ?_ (Finset.sum_pos (fun j _ ↦ gaussianUnnorm_pos y 1 0 j) Finset.univ_nonempty)
      rw [Fin.sum_univ_four]
      simp only [gaussianUnnorm_def, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hexp : (-2 : ℝ) * Real.exp (-((-2 - 0) ^ 2) / 1) +
          0 * Real.exp (-((0 - 0) ^ 2) / 1) + 2 * Real.exp (-((2 - 0) ^ 2) / 1) +
          4 * Real.exp (-((4 - 0) ^ 2) / 1) = 4 * Real.exp (-16) := by
        ring_nf
      rw [hexp]
      exact mul_pos (by norm_num) (Real.exp_pos _)
    have hlt_fm : firstMoment y (gaussianKBRWeight y 1 t₀) <
        firstMoment y (gaussianKBRWeight y 1 0) := by
      rw [hQ0.2]
      exact hfm0
    by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with hlt | heq
    · linarith [hmono hlt]
    · rw [heq] at hlt_fm
      exact lt_irrefl _ hlt_fm
  have hQ0_sum : Q0 0 + Q0 1 + Q0 2 + Q0 3 = 1 := by
    have h1 := hQ0.1
    rwa [weightSum_def, Fin.sum_univ_four] at h1
  have hQ0_fm : Q0 0 = Q0 2 + 2 * Q0 3 := by
    have h2 := hQ0.2
    rw [firstMoment_def, Fin.sum_univ_four] at h2
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2
    change (-2) * Q0 0 + 0 * Q0 1 + 2 * Q0 2 + 4 * Q0 3 = x 0 at h2
    norm_num [x] at h2
    linarith
  have hQ01_lt1 : Q0 1 < 1 := by
    have hpos0 : 0 < Q0 0 := gaussianKBRWeight_pos y 1 t₀ 0
    have hpos2 : 0 < Q0 2 := gaussianKBRWeight_pos y 1 t₀ 2
    have hpos3 : 0 < Q0 3 := gaussianKBRWeight_pos y 1 t₀ 3
    linarith
  have hexp4 : Real.exp (-4) < 1 / 50 := by
    refine exp_neg_lt_one_div (by norm_num) ?_
    have hpow : (27 / 10 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
      pow_lt_pow_left₀ exp_one_gt_two_seven (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hQ01_pos : 0 < Q0 1 := gaussianKBRWeight_pos y 1 t₀ 1
  have hQ02_lt : Q0 2 < 1 / 50 := by
    have hratio : Q0 2 / Q0 1 = Real.exp (-4 + 4 * t₀) := by
      simp only [Q0, gaussianKBRWeight_def, gaussianUnnorm_def]
      have hden_ne : (∑ j : Fin 4, Real.exp (-((y j - t₀) ^ 2) / 1)) ≠ 0 :=
        (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
      rw [div_div_div_cancel_right₀ hden_ne, ← Real.exp_sub]
      congr 1
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have h1 : Q0 2 / Q0 1 < 1 / 50 := by
      rw [hratio]
      exact (Real.exp_lt_exp.mpr (by linarith)).trans hexp4
    have hmul : Q0 2 < (1 / 50) * Q0 1 := (div_lt_iff₀ hQ01_pos).mp h1
    linarith
  have hQ03_lt : Q0 3 < 1 / 50 := by
    have hratio : Q0 3 / Q0 1 = Real.exp (-16 + 8 * t₀) := by
      simp only [Q0, gaussianKBRWeight_def, gaussianUnnorm_def]
      have hden_ne : (∑ j : Fin 4, Real.exp (-((y j - t₀) ^ 2) / 1)) ≠ 0 :=
        (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
      rw [div_div_div_cancel_right₀ hden_ne, ← Real.exp_sub]
      congr 1
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have h1 : Q0 3 / Q0 1 < 1 / 50 := by
      rw [hratio]
      exact (Real.exp_lt_exp.mpr (by linarith)).trans hexp4
    have hmul : Q0 3 < (1 / 50) * Q0 1 := (div_lt_iff₀ hQ01_pos).mp h1
    linarith
  have hθ0_lt : secondMomentError y Q0 (x 0) < 3 / 4 := by
    rw [secondMomentError_def, Fin.sum_univ_four]
    simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hrew : ((-2) ^ 2 - 0 ^ 2) * Q0 0 + (0 ^ 2 - 0 ^ 2) * Q0 1 +
        (2 ^ 2 - 0 ^ 2) * Q0 2 + (4 ^ 2 - 0 ^ 2) * Q0 3 = 8 * Q0 2 + 24 * Q0 3 := by
      linarith [hQ0_fm]
    rw [hrew]
    linarith
  let xTildeTrain : Fin 2 → ℝ := ![t₀, t₁]
  refine ⟨xTildeTrain, fun i j ↦ gaussianKBRWeight_pos y 1 (xTildeTrain i) j, fun i ↦ ?_,
    ?_, ?_⟩
  · fin_cases i
    · exact ⟨hQ0, hθ0⟩
    · exact ⟨hQ1, hθ1⟩
  · simpa [xTildeTrain] using hθ_eq
  · simpa [xTildeTrain] using hθ0_lt

private lemma fin2_asym_gaussian_train_props :
    let x : Fin 2 → ℝ := ![0, 2]
    let y : Fin 4 → ℝ := ![-1, 0, 2, 10]
    ∃ xTildeTrain : Fin 2 → ℝ,
      let Q : Fin 2 → Fin 4 → ℝ := fun i ↦ gaussianKBRWeight y 1 (xTildeTrain i)
      (∀ i j, 0 < Q i j) ∧
        (∀ i, IsFirstMomentConsistent y (Q i) (x i) ∧ 0 < secondMomentError y (Q i) (x i)) ∧
        secondMomentError y (Q 1) (x 1) < 1 / 32 ∧
        1 / 16 < secondMomentError y (Q 0) (x 0) := by
  intro x y
  have hyx : ∀ i : Fin 2, x i ∈ Set.Ioo (Finset.univ.inf' Finset.univ_nonempty y)
      (Finset.univ.sup' Finset.univ_nonempty y) := by
    intro i
    have hbounds : (-1 : ℝ) < x i ∧ x i < 10 := by fin_cases i <;> norm_num [x]
    refine ⟨?_, ?_⟩
    · calc Finset.univ.inf' Finset.univ_nonempty y ≤ y 0 := Finset.inf'_le y (Finset.mem_univ 0)
        _ < x i := by simp only [y, Matrix.cons_val_zero]; exact hbounds.1
    · calc x i < y 3 := by simp only [y, Matrix.cons_val]; exact hbounds.2
        _ ≤ Finset.univ.sup' Finset.univ_nonempty y := Finset.le_sup' y (Finset.mem_univ 3)
  obtain ⟨t₀, ⟨hQ0, hθ0⟩, _⟩ := existsUnique_lagrangeMultiplier_gaussianKBRWeight one_pos (hyx 0)
  obtain ⟨t₁, ⟨hQ1, hθ1⟩, _⟩ := existsUnique_lagrangeMultiplier_gaussianKBRWeight one_pos (hyx 1)
  let Q0 := gaussianKBRWeight y 1 t₀
  let Q1 := gaussianKBRWeight y 1 t₁
  have hmono := strictMono_firstMoment_gaussianKBRWeight (x := y) one_pos ⟨0, 1, by norm_num [y]⟩
  have ht₀_pos : 0 < t₀ := by
    have hfm0 : firstMoment y (gaussianKBRWeight y 1 0) < 0 := by
      rw [firstMoment_def]
      simp_rw [gaussianKBRWeight_def, ← mul_div_assoc, ← Finset.sum_div]
      refine div_neg_of_neg_of_pos ?_
        (Finset.sum_pos (fun j _ ↦ gaussianUnnorm_pos y 1 0 j) Finset.univ_nonempty)
      rw [Fin.sum_univ_four]
      simp only [gaussianUnnorm_def, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hexp_n3 : Real.exp (-3) < 1 / 3 := by
        refine exp_neg_lt_one_div (by norm_num) ?_
        have hp : (27 / 10 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
          pow_lt_pow_left₀ exp_one_gt_two_seven (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at hp
        norm_num at hp
        linarith
      have hexp_n99 : Real.exp (-99) < 1 / 30 := by
        refine exp_neg_lt_one_div (by norm_num) ?_
        have hp : (2 : ℝ) ^ 99 < Real.exp 1 ^ 99 :=
          pow_lt_pow_left₀ (by linarith [exp_one_gt_two_seven]) (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at hp
        have h299 : (30 : ℝ) < (2 : ℝ) ^ 99 := by norm_num
        norm_num at hp
        linarith
      have hexp_n4 : Real.exp (-4) < Real.exp (-1) / 3 := by
        rw [show (-4 : ℝ) = (-1) + (-3) by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos (-1)]
      have hexp_n100 : Real.exp (-100) < Real.exp (-1) / 30 := by
        rw [show (-100 : ℝ) = (-1) + (-99) by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos (-1)]
      norm_num
      linarith
    have hlt : firstMoment y (gaussianKBRWeight y 1 0) <
        firstMoment y (gaussianKBRWeight y 1 t₀) := by
      rw [hQ0.2]
      exact hfm0
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with h | h
    · linarith [hmono h]
    · rw [h] at hlt
      exact lt_irrefl _ hlt
  have ht₀_lt : t₀ < 1 / 2 := by
    have hfm_half : 0 < firstMoment y (gaussianKBRWeight y 1 (1 / 2)) := by
      rw [firstMoment_def]
      simp_rw [gaussianKBRWeight_def, ← mul_div_assoc, ← Finset.sum_div]
      refine div_pos ?_ (Finset.sum_pos (fun j _ ↦ gaussianUnnorm_pos y 1 (1 / 2) j)
        Finset.univ_nonempty)
      rw [Fin.sum_univ_four]
      simp only [gaussianUnnorm_def, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hsame : Real.exp (-(((-1 : ℝ) - 1 / 2) ^ 2) / 1) =
          Real.exp (-(((2 : ℝ) - 1 / 2) ^ 2) / 1) := by
        congr 1; norm_num
      have hpos : 0 < Real.exp (-(((10 : ℝ) - 1 / 2) ^ 2) / 1) := Real.exp_pos _
      norm_num at hsame hpos ⊢
      linarith [Real.exp_pos (-(9 / 4))]
    have hlt : firstMoment y (gaussianKBRWeight y 1 t₀) <
        firstMoment y (gaussianKBRWeight y 1 (1 / 2)) := by
      rw [hQ0.2]
      exact hfm_half
    by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with h | h
    · linarith [hmono h]
    · rw [h] at hlt
      exact lt_irrefl _ hlt
  have ht₁_gt : 3 < t₁ := by
    have hfm3 : firstMoment y (gaussianKBRWeight y 1 3) < 2 := by
      rw [firstMoment_def]
      simp_rw [gaussianKBRWeight_def, ← mul_div_assoc, ← Finset.sum_div]
      rw [div_lt_iff₀ (Finset.sum_pos (fun j _ ↦ gaussianUnnorm_pos y 1 3 j) Finset.univ_nonempty),
        Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [gaussianUnnorm_def, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hexp_n40 : Real.exp (-40) < 1 / 4 := by
        refine exp_neg_lt_one_div (by norm_num) ?_
        have hp : (2 : ℝ) ^ 40 < Real.exp 1 ^ 40 :=
          pow_lt_pow_left₀ (by linarith [exp_one_gt_two_seven]) (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at hp
        have h240 : (4 : ℝ) < (2 : ℝ) ^ 40 := by norm_num
        norm_num at hp
        linarith
      have h40 : (8 : ℝ) * Real.exp (-49) < 2 * Real.exp (-9) := by
        rw [show (-49 : ℝ) = (-9) + (-40) by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos (-9)]
      have h16pos : 0 < Real.exp (-((-1 - 3 : ℝ) ^ 2) / 1) := Real.exp_pos _
      norm_num at h40 h16pos ⊢
      linarith
    have hlt : firstMoment y (gaussianKBRWeight y 1 3) <
        firstMoment y (gaussianKBRWeight y 1 t₁) := by
      rw [hQ1.2]
      exact hfm3
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with h | h
    · linarith [hmono h]
    · rw [h] at hlt
      exact lt_irrefl _ hlt
  have hQ_ratio : ∀ (t : ℝ) (j k : Fin 4),
      gaussianKBRWeight y 1 t j / gaussianKBRWeight y 1 t k =
        Real.exp ((y k - t) ^ 2 - (y j - t) ^ 2) := fun t j k ↦ by
    simp only [gaussianKBRWeight_def, gaussianUnnorm_def]
    have hden_ne : (∑ m : Fin 4, Real.exp (-((y m - t) ^ 2) / 1)) ≠ 0 :=
      (Finset.sum_pos (fun m _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
    rw [div_div_div_cancel_right₀ hden_ne, ← Real.exp_sub]
    congr 1; ring
  have hQ0_sum : Q0 0 + Q0 1 + Q0 2 + Q0 3 = 1 := by
    have h1 := hQ0.1
    rwa [weightSum_def, Fin.sum_univ_four] at h1
  have hQ01_pos : 0 < Q0 1 := gaussianKBRWeight_pos y 1 t₀ 1
  have hQ00_div : Q0 0 / Q0 1 = Real.exp (-1 - 2 * t₀) := by
    dsimp only [Q0]
    rw [hQ_ratio t₀ 0 1]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1; ring
  have hQ02_div : Q0 2 / Q0 1 = Real.exp (-4 + 4 * t₀) := by
    dsimp only [Q0]
    rw [hQ_ratio t₀ 2 1]
    simp only [y, Matrix.cons_val_one, Matrix.cons_val]
    congr 1; ring
  have hQ03_div : Q0 3 / Q0 1 = Real.exp (-100 + 20 * t₀) := by
    dsimp only [Q0]
    rw [hQ_ratio t₀ 3 1]
    simp only [y, Matrix.cons_val_one, Matrix.cons_val]
    congr 1; ring
  have hexp_n1 : Real.exp (-1) < 1 / 2 :=
    exp_neg_lt_one_div (by norm_num) (by linarith [exp_one_gt_two_seven])
  have hexp_n2_hi : Real.exp (-2) < 1 / 7 := by
    refine exp_neg_lt_one_div (by norm_num) ?_
    have hp : (27 / 10 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
      pow_lt_pow_left₀ exp_one_gt_two_seven (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    linarith
  have hexp_n2_lo : (1 / 8 : ℝ) < Real.exp (-2) := by
    have h2 : Real.exp 2 < 8 := by
      have h1 : Real.exp 1 < 28 / 10 := by linarith [Real.exp_one_lt_d9]
      have hp : Real.exp 1 ^ 2 < (28 / 10 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      rw [← Real.exp_nat_mul] at hp
      norm_num at hp
      linarith
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 2) h2
  have hQ00_lt : Q0 0 < (1 / 2 : ℝ) * Q0 1 := by
    rw [← div_lt_iff₀ hQ01_pos, hQ00_div]
    exact (Real.exp_lt_exp.mpr (by linarith)).trans hexp_n1
  have hQ02_lt : Q0 2 < (1 / 7 : ℝ) * Q0 1 := by
    rw [← div_lt_iff₀ hQ01_pos, hQ02_div]
    exact (Real.exp_lt_exp.mpr (by linarith)).trans hexp_n2_hi
  have hQ03_lt : Q0 3 < (1 / 7 : ℝ) * Q0 1 := by
    rw [← div_lt_iff₀ hQ01_pos, hQ03_div]
    exact (Real.exp_lt_exp.mpr (by linarith)).trans hexp_n2_hi
  have hQ01_gt : 1 / 2 < Q0 1 := by linarith
  have hQ00_gt : 1 / 16 < Q0 0 := by
    have hratio_gt : 1 / 8 < Q0 0 / Q0 1 := by
      rw [hQ00_div]
      exact hexp_n2_lo.trans (Real.exp_lt_exp.mpr (by linarith))
    have h1 : (1 / 8 : ℝ) * Q0 1 < Q0 0 := (lt_div_iff₀ hQ01_pos).mp hratio_gt
    linarith
  have hθ0_gt : 1 / 16 < secondMomentError y Q0 (x 0) := by
    rw [secondMomentError_eq_sum_sq_sub hQ0, Fin.sum_univ_four]
    simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hnn1 : 0 ≤ (0 - 0 : ℝ) ^ 2 * Q0 1 :=
      mul_nonneg (sq_nonneg _) (gaussianKBRWeight_pos y 1 t₀ 1).le
    have hnn2 : 0 ≤ (2 - 0 : ℝ) ^ 2 * Q0 2 :=
      mul_nonneg (sq_nonneg _) (gaussianKBRWeight_pos y 1 t₀ 2).le
    have hnn3 : 0 ≤ (10 - 0 : ℝ) ^ 2 * Q0 3 :=
      mul_nonneg (sq_nonneg _) (gaussianKBRWeight_pos y 1 t₀ 3).le
    linarith
  have hQ1_fm : 8 * Q1 3 = 3 * Q1 0 + 2 * Q1 1 := by
    have h2 := hQ1.2
    rw [firstMoment_def, Fin.sum_univ_four] at h2
    have h1 := hQ1.1
    rw [weightSum_def, Fin.sum_univ_four] at h1
    simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2
    change (-1) * Q1 0 + 0 * Q1 1 + 2 * Q1 2 + 10 * Q1 3 = 2 at h2
    have hs : Q1 0 + Q1 1 + Q1 2 + Q1 3 = 1 := h1
    linarith
  have hexp8 : Real.exp (-8) < 1 / 2000 := by
    refine exp_neg_lt_one_div (by norm_num) ?_
    have hp : (27 / 10 : ℝ) ^ 8 < Real.exp 1 ^ 8 :=
      pow_lt_pow_left₀ exp_one_gt_two_seven (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    linarith
  have hQ12_pos : 0 < Q1 2 := gaussianKBRWeight_pos y 1 t₁ 2
  have hQ12_lt : Q1 2 < 1 := by
    have hp0 : 0 < Q1 0 := gaussianKBRWeight_pos y 1 t₁ 0
    have hp1 : 0 < Q1 1 := gaussianKBRWeight_pos y 1 t₁ 1
    have hp3 : 0 < Q1 3 := gaussianKBRWeight_pos y 1 t₁ 3
    have h1 := hQ1.1
    rw [weightSum_def, Fin.sum_univ_four] at h1
    change Q1 0 + Q1 1 + Q1 2 + Q1 3 = 1 at h1
    linarith
  have hQ10_lt : Q1 0 < 1 / 2000 := by
    have hratio : Q1 0 / Q1 2 = Real.exp (3 - 6 * t₁) := by
      dsimp only [Q1]
      rw [hQ_ratio t₁ 0 2]
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val]
      congr 1; ring
    have hdiv : Q1 0 / Q1 2 < 1 / 2000 := by
      rw [hratio]
      exact (Real.exp_lt_exp.mpr (by linarith)).trans hexp8
    have hmul : Q1 0 < (1 / 2000) * Q1 2 := (div_lt_iff₀ hQ12_pos).mp hdiv
    linarith
  have hQ11_lt : Q1 1 < 1 / 2000 := by
    have hratio : Q1 1 / Q1 2 = Real.exp (4 - 4 * t₁) := by
      dsimp only [Q1]
      rw [hQ_ratio t₁ 1 2]
      simp only [y, Matrix.cons_val_one, Matrix.cons_val]
      congr 1; ring
    have hdiv : Q1 1 / Q1 2 < 1 / 2000 := by
      rw [hratio]
      exact (Real.exp_lt_exp.mpr (by linarith)).trans hexp8
    have hmul : Q1 1 < (1 / 2000) * Q1 2 := (div_lt_iff₀ hQ12_pos).mp hdiv
    linarith
  have hθ1_lt : secondMomentError y Q1 (x 1) < 1 / 32 := by
    rw [secondMomentError_eq_sum_sq_sub hQ1, Fin.sum_univ_four]
    simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hrew : (-1 - 2 : ℝ) ^ 2 * Q1 0 + (0 - 2) ^ 2 * Q1 1 +
        (2 - 2) ^ 2 * Q1 2 + (10 - 2) ^ 2 * Q1 3 = 33 * Q1 0 + 20 * Q1 1 := by
      linarith [hQ1_fm]
    rw [hrew]
    linarith
  let xTildeTrain : Fin 2 → ℝ := ![t₀, t₁]
  refine ⟨xTildeTrain, fun i j ↦ gaussianKBRWeight_pos y 1 (xTildeTrain i) j, fun i ↦ ?_,
    hθ1_lt, hθ0_gt⟩
  fin_cases i
  · exact ⟨hQ0, hθ0⟩
  · exact ⟨hQ1, hθ1⟩

private lemma fin3_dyadic_gaussian_props :
    (let x : Fin 3 → ℝ := ![0, 1, 2]
    let θ : ℝ := 1 / Real.log 2
    let P : Fin 3 → ℝ := gaussianKBRWeight x θ 0
    0 < θ ∧ (∀ i, 0 < P i) ∧
      P = ![16 / 25, 8 / 25, 1 / 25] ∧
      IsFirstMomentConsistent x P (2 / 5) ∧
      secondMomentError x P (2 / 5) = 8 / 25 ∧
      secondMomentError x P (x 0) = 12 / 25 ∧
      secondMomentError x P (x 1) = -(13 / 25) ∧
      secondMomentError x P (x 2) = -(88 / 25) ∧
      ∀ i, secondMomentError x P (x i) ≠ 0) := by
  intro x θ P
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hθ : 0 < θ := one_div_pos.mpr hlog
  have hu0 : gaussianUnnorm x θ 0 0 = 1 := by
    simp [gaussianUnnorm_def, x]
  have hu1 : gaussianUnnorm x θ 0 1 = 1 / 2 := by
    rw [gaussianUnnorm_def]
    have harg : -((x 1 - 0) ^ 2) / θ = Real.log (1 / 2) := by
      rw [one_div, Real.log_inv]
      simp only [x, θ, Matrix.cons_val_one, sub_zero]
      field_simp [hlog.ne']
      norm_num
    rw [harg, Real.exp_log (by norm_num)]
  have hu2 : gaussianUnnorm x θ 0 2 = 1 / 16 := by
    rw [gaussianUnnorm_def]
    have harg : -((x 2 - 0) ^ 2) / θ = Real.log (1 / 16) := by
      rw [one_div, Real.log_inv, show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      simp only [x, θ, Matrix.cons_val, sub_zero]
      field_simp [hlog.ne']
      norm_num
    rw [harg, Real.exp_log (by norm_num)]
  have hden : ∑ j : Fin 3, gaussianUnnorm x θ 0 j = 25 / 16 := by
    rw [Fin.sum_univ_three, hu0, hu1, hu2]
    norm_num
  have hPeq : P = ![16 / 25, 8 / 25, 1 / 25] := by
    ext i
    dsimp only [P]
    rw [gaussianKBRWeight_def, hden]
    fin_cases i
    · dsimp; rw [hu0]; norm_num
    · dsimp; rw [hu1]; norm_num
    · dsimp; rw [hu2]; norm_num
  have hcons : IsFirstMomentConsistent x P (2 / 5) := by
    rw [isFirstMomentConsistent_iff, weightSum_def, firstMoment_def, hPeq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [x]
  have hθ_ne : ∀ i, secondMomentError x P (x i) ≠ 0 := by
    intro i
    fin_cases i <;>
    · rw [secondMomentError_def, hPeq, Fin.sum_univ_three]
      norm_num [x]
  refine ⟨hθ, fun i ↦ gaussianKBRWeight_pos x θ 0 i, hPeq, hcons, ?_, ?_, ?_, ?_, hθ_ne⟩ <;>
  · rw [secondMomentError_def, hPeq, Fin.sum_univ_three]
    norm_num [x]

/-- All-Gaussian counterexample showing that the original KBR self-correction
`kbrOrigSecondOrder` fails on `quadratic1D 0 0 1` at unseen point `x₀ = 1 / 2`. -/
theorem kbrOrigSecondOrder_counterexample_sq :
    (let x : Fin 2 → ℝ := ![0, 2]
    let y : Fin 4 → ℝ := ![-2, 0, 2, 4]
    let x₀ : ℝ := 1 / 2
    ∃ (xTilde : ℝ) (xTildeTrain : Fin 2 → ℝ),
      let P : Fin 2 → ℝ := gaussianKBRWeight x 1 xTilde
      let Q : Fin 2 → Fin 4 → ℝ := fun i ↦ gaussianKBRWeight y 1 (xTildeTrain i)
      (∀ i, 0 < P i) ∧ (∀ i j, 0 < Q i j) ∧
        IsFirstMomentConsistent x P x₀ ∧
        (∀ i, IsFirstMomentConsistent y (Q i) (x i) ∧ 0 < secondMomentError y (Q i) (x i)) ∧
        quadratic1D 0 0 1 x₀ < kbrOrigSecondOrder x (quadratic1D 0 0 1) P
          (fun i ↦ kbrWeightedSum y (quadratic1D 0 0 1) (Q i)) ∧
        kbrOrigSecondOrder x (quadratic1D 0 0 1) P
          (fun i ↦ kbrWeightedSum y (quadratic1D 0 0 1) (Q i)) ≠ quadratic1D 0 0 1 x₀) := by
  intro x y x₀
  obtain ⟨xTilde, hPpos, _, hPcons, hΘP, _⟩ := fin2_gaussian_test_props
  obtain ⟨xTildeTrain, hQpos, hQ, hΘeq, hΘ0⟩ := fin2_symm_gaussian_train_props
  let P : Fin 2 → ℝ := gaussianKBRWeight x 1 xTilde
  let Q : Fin 2 → Fin 4 → ℝ := fun i ↦ gaussianKBRWeight y 1 (xTildeTrain i)
  have hval : kbrOrigSecondOrder x (quadratic1D 0 0 1) P
      (fun i ↦ kbrWeightedSum y (quadratic1D 0 0 1) (Q i)) =
      1 / 4 + (3 / 4 - secondMomentError y (Q 0) (x 0)) := by
    rw [kbrOrigSecondOrder_quadratic_stencil hPcons (fun i _ ↦ (hQ i).1) 0 0 1, hΘP,
      Fin.sum_univ_two, hΘeq]
    have hPsum : P 0 + P 1 = 1 := by
      have h1 := hPcons.1
      rwa [weightSum_def, Fin.sum_univ_two] at h1
    have hq : quadratic1D 0 0 1 x₀ = 1 / 4 := by norm_num [quadratic1D_def, x₀]
    rw [hq]
    calc 1 / 4 + 1 * (3 / 4 - (secondMomentError y (Q 0) (x 0) * P 0 +
          secondMomentError y (Q 0) (x 0) * P 1))
        = 1 / 4 + (3 / 4 - secondMomentError y (Q 0) (x 0) * (P 0 + P 1)) := by ring
      _ = 1 / 4 + (3 / 4 - secondMomentError y (Q 0) (x 0)) := by rw [hPsum, mul_one]
  have hlt : quadratic1D 0 0 1 x₀ < kbrOrigSecondOrder x (quadratic1D 0 0 1) P
      (fun i ↦ kbrWeightedSum y (quadratic1D 0 0 1) (Q i)) := by
    rw [hval, quadratic1D_def]
    norm_num [x₀]
    exact hΘ0
  exact ⟨xTilde, xTildeTrain, hPpos, hQpos, hPcons, hQ, hlt, hlt.ne'⟩

/-- Gaussian KBR counterexample showing that `kbrAlgOne` fails on the linear function
`fun t ↦ t` (`quadratic1D 0 1 0`) at unseen point `x₀ = 2 / 5` using normalized Gaussian KBR
weights `gaussianKBRWeight x (1 / Real.log 2) 0` (`![16 / 25, 8 / 25, 1 / 25]`) with
`0 < θ` and nonzero denominators `secondMomentError x P (x i)`. -/
theorem kbrAlgOne_linear_counterexample :
    (let x : Fin 3 → ℝ := ![0, 1, 2]
    let θ : ℝ := 1 / Real.log 2
    let P : Fin 3 → ℝ := gaussianKBRWeight x θ 0
    let x₀ : ℝ := 2 / 5
    0 < θ ∧ (∀ i, 0 < P i) ∧
      IsFirstMomentConsistent x P x₀ ∧
      (∀ i, secondMomentError x P (x i) ≠ 0) ∧
      kbrAlgOne x (fun t ↦ t) P x₀ = 226 / 2145 ∧
      kbrAlgOne x (fun t ↦ t) P x₀ ≠ x₀) := by
  intro x θ P x₀
  obtain ⟨hθ, hPpos, hPeq, hcons, hΘ, hθ0, hθ1, hθ2, hθ_ne⟩ := fin3_dyadic_gaussian_props
  have hfn : (fun t : ℝ ↦ t) = quadratic1D 0 1 0 :=
    funext fun t ↦ by rw [quadratic1D_def]; ring
  have heq : kbrAlgOne x (fun t ↦ t) P x₀ = 226 / 2145 := by
    rw [hfn, kbrAlgOne_quadratic_residual hcons (fun i _ ↦ hθ_ne i) 0 1 0, hΘ,
      Fin.sum_univ_three, hθ0, hθ1, hθ2, hPeq, quadratic1D_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  exact ⟨hθ, hPpos, hcons, hθ_ne, heq, by rw [heq]; norm_num [x₀]⟩

/-- All-Gaussian counterexample showing that `kbrPaperEq6` with extended-stencil Gaussian
training variances fails to reproduce `quadratic1D 0 0 1` (`t ↦ t^2`) at unseen `x₀ = 1 / 2`. -/
theorem kbrPaperEq6_counterexample_sq :
    (let x : Fin 2 → ℝ := ![0, 2]
    let y : Fin 4 → ℝ := ![-2, 0, 2, 4]
    let x₀ : ℝ := 1 / 2
    ∃ (xTilde : ℝ) (xTildeTrain : Fin 2 → ℝ),
      let P : Fin 2 → ℝ := gaussianKBRWeight x 1 xTilde
      let Q : Fin 2 → Fin 4 → ℝ := fun i ↦ gaussianKBRWeight y 1 (xTildeTrain i)
      (∀ i, 0 < P i) ∧ (∀ i j, 0 < Q i j) ∧
        IsFirstMomentConsistent x P x₀ ∧
        (∀ i, IsFirstMomentConsistent y (Q i) (x i) ∧ 0 < secondMomentError y (Q i) (x i)) ∧
        kbrPaperEq6 x (quadratic1D 0 0 1) P x₀ (fun i ↦ secondMomentError y (Q i) (x i)) = 1 ∧
        kbrPaperEq6 x (quadratic1D 0 0 1) P x₀ (fun i ↦ secondMomentError y (Q i) (x i)) ≠
          quadratic1D 0 0 1 x₀) := by
  intro x y x₀
  obtain ⟨xTilde, hPpos, hPeq, hPcons, hΘP, _⟩ := fin2_gaussian_test_props
  obtain ⟨xTildeTrain, hQpos, hQ, hΘeq, _⟩ := fin2_symm_gaussian_train_props
  have heq : kbrPaperEq6 x (quadratic1D 0 0 1) (gaussianKBRWeight x 1 xTilde) x₀
      (fun i ↦ secondMomentError y (gaussianKBRWeight y 1 (xTildeTrain i)) (x i)) = 1 := by
    rw [kbrPaperEq6_def, kbrWeightedSum_quadratic1D hPcons 0 0 1, hΘP, Fin.sum_univ_two, hΘeq,
      hPeq]
    have hq0 : quadratic1D 0 0 1 x₀ = 1 / 4 := by norm_num [quadratic1D_def, x₀]
    have hx0 : quadratic1D 0 0 1 (x 0) = 0 := by norm_num [quadratic1D_def, x]
    have hx1 : quadratic1D 0 0 1 (x 1) = 4 := by norm_num [quadratic1D_def, x]
    rw [hq0, hx0, hx1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hθ_ne : secondMomentError y (gaussianKBRWeight y 1 (xTildeTrain 0)) (x 0) ≠ 0 :=
      (hQ 0).2.ne'
    dsimp [x, y] at hθ_ne ⊢
    field_simp [hθ_ne]
    ring
  refine ⟨xTilde, xTildeTrain, hPpos, hQpos, hPcons, hQ, heq, ?_⟩
  rw [heq, quadratic1D_def]
  norm_num [x₀]

/-- Gaussian KBR counterexample showing that `kbrPaperEq6` with test-weight variances
`secondMomentError x P (x i)` fails to reproduce `quadratic1D 0 0 1` at unseen `x₀ = 1 / 2`. -/
theorem kbrPaperEq6_counterexample_testvar_sq :
    (let x : Fin 2 → ℝ := ![0, 2]
    let x₀ : ℝ := 1 / 2
    ∃ xTilde : ℝ,
      let P : Fin 2 → ℝ := gaussianKBRWeight x 1 xTilde
      (∀ i, 0 < P i) ∧ IsFirstMomentConsistent x P x₀ ∧
        (∀ i, secondMomentError x P (x i) ≠ 0) ∧
        kbrPaperEq6 x (quadratic1D 0 0 1) P x₀ (fun i ↦ secondMomentError x P (x i)) = 7 / 4 ∧
        kbrPaperEq6 x (quadratic1D 0 0 1) P x₀ (fun i ↦ secondMomentError x P (x i)) ≠
          quadratic1D 0 0 1 x₀) := by
  intro x x₀
  obtain ⟨xTilde, hPpos, hPeq, hPcons, hΘP, hθ0, hθ1⟩ := fin2_gaussian_test_props
  have hθ_ne : ∀ i, secondMomentError x (gaussianKBRWeight x 1 xTilde) (x i) ≠ 0 := by
    intro i; fin_cases i
    · dsimp; rw [hθ0]; norm_num
    · dsimp; rw [hθ1]; norm_num
  have heq : kbrPaperEq6 x (quadratic1D 0 0 1) (gaussianKBRWeight x 1 xTilde) x₀
      (fun i ↦ secondMomentError x (gaussianKBRWeight x 1 xTilde) (x i)) = 7 / 4 := by
    rw [kbrPaperEq6_def, kbrWeightedSum_quadratic1D hPcons 0 0 1, hΘP, Fin.sum_univ_two,
      hθ0, hθ1, hPeq, quadratic1D_def, quadratic1D_def, quadratic1D_def]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [x₀]
  exact ⟨xTilde, hPpos, hPcons, hθ_ne, heq, by rw [heq, quadratic1D_def]; norm_num [x₀]⟩

/-- Explicit negation of the universally quantified literal Lemma A.1.1 statement, proved
directly from `kbrPaperEq6_counterexample_testvar_sq`. -/
theorem not_lemma_A_1_1_literal :
    ¬ ∀ {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (θ x₀ : ℝ),
      0 < θ → (∀ i, x₀ ≠ x i) → ∀ xTilde : ℝ,
      IsFirstMomentConsistent x (gaussianKBRWeight x θ xTilde) x₀ →
      (∀ i, secondMomentError x (gaussianKBRWeight x θ xTilde) (x i) ≠ 0) →
      ∀ a b c : ℝ,
        kbrPaperEq6 x (quadratic1D a b c) (gaussianKBRWeight x θ xTilde) x₀
          (fun i ↦ secondMomentError x (gaussianKBRWeight x θ xTilde) (x i)) =
          quadratic1D a b c x₀ := by
  intro h
  obtain ⟨xTilde, _, hPcons, hθ_ne, _, hne⟩ := kbrPaperEq6_counterexample_testvar_sq
  have hx₀ : ∀ i : Fin 2, (1 / 2 : ℝ) ≠ (![0, 2] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  exact hne (h (![0, 2] : Fin 2 → ℝ) 1 (1 / 2) one_pos hx₀ xTilde hPcons hθ_ne 0 0 1)

/-- All-Gaussian counterexample showing that `kbrPaperEq6` with extended-stencil Gaussian
training variances fails even on the linear polynomial `quadratic1D 0 1 0` (`t ↦ t`) at unseen
`x₀ = 1 / 2`. -/
theorem kbrPaperEq6_counterexample_linear :
    (let x : Fin 2 → ℝ := ![0, 2]
    let y : Fin 4 → ℝ := ![-1, 0, 2, 10]
    let x₀ : ℝ := 1 / 2
    ∃ (xTilde : ℝ) (xTildeTrain : Fin 2 → ℝ),
      let P : Fin 2 → ℝ := gaussianKBRWeight x 1 xTilde
      let Q : Fin 2 → Fin 4 → ℝ := fun i ↦ gaussianKBRWeight y 1 (xTildeTrain i)
      (∀ i, 0 < P i) ∧ (∀ i j, 0 < Q i j) ∧
        IsFirstMomentConsistent x P x₀ ∧
        (∀ i, IsFirstMomentConsistent y (Q i) (x i) ∧ 0 < secondMomentError y (Q i) (x i)) ∧
        kbrPaperEq6 x (quadratic1D 0 1 0) P x₀ (fun i ↦ secondMomentError y (Q i) (x i)) <
          quadratic1D 0 1 0 x₀ ∧
        kbrPaperEq6 x (quadratic1D 0 1 0) P x₀ (fun i ↦ secondMomentError y (Q i) (x i)) ≠
          quadratic1D 0 1 0 x₀) := by
  intro x y x₀
  obtain ⟨xTilde, hPpos, hPeq, hPcons, hΘP, _⟩ := fin2_gaussian_test_props
  obtain ⟨xTildeTrain, hQpos, hQ, hθ1_lt, hθ0_gt⟩ := fin2_asym_gaussian_train_props
  let P : Fin 2 → ℝ := gaussianKBRWeight x 1 xTilde
  let Q : Fin 2 → Fin 4 → ℝ := fun i ↦ gaussianKBRWeight y 1 (xTildeTrain i)
  have hval : kbrPaperEq6 x (quadratic1D 0 1 0) P x₀
      (fun i ↦ secondMomentError y (Q i) (x i)) =
      1 / 2 - (9 / 32) * (1 / secondMomentError y (Q 1) (x 1) -
        1 / secondMomentError y (Q 0) (x 0)) := by
    dsimp only [P]
    rw [kbrPaperEq6_def, kbrWeightedSum_quadratic1D hPcons 0 1 0, hΘP, Fin.sum_univ_two, hPeq]
    simp only [quadratic1D_def, x, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [x₀]
    ring
  have hpos_diff : 0 < 1 / secondMomentError y (Q 1) (x 1) -
      1 / secondMomentError y (Q 0) (x 0) := by
    have h1 : (0 : ℝ) < secondMomentError y (Q 1) (x 1) := (hQ 1).2
    have h0 : (0 : ℝ) < secondMomentError y (Q 0) (x 0) := (hQ 0).2
    rw [sub_pos, one_div_lt_one_div h0 h1]
    exact lt_trans hθ1_lt (lt_trans (by norm_num) hθ0_gt)
  have hmul_pos : 0 < (9 / 32 : ℝ) * (1 / secondMomentError y (Q 1) (x 1) -
      1 / secondMomentError y (Q 0) (x 0)) := by positivity
  have hlt : kbrPaperEq6 x (quadratic1D 0 1 0) P x₀
      (fun i ↦ secondMomentError y (Q i) (x i)) < quadratic1D 0 1 0 x₀ := by
    rw [hval, quadratic1D_def, show (0 : ℝ) + 1 * x₀ + 0 * x₀ ^ 2 = 1 / 2 by norm_num [x₀]]
    exact sub_lt_self _ hmul_pos
  exact ⟨xTilde, xTildeTrain, hPpos, hQpos, hPcons, hQ, hlt, hlt.ne⟩

/-- Gaussian KBR counterexample showing that `kbrPaperEq6` with test-weight variances fails on
the linear polynomial `quadratic1D 0 1 0` at unseen `x₀ = 2 / 5`. -/
theorem kbrPaperEq6_counterexample_testvar_linear :
    (let x : Fin 3 → ℝ := ![0, 1, 2]
    let θ : ℝ := 1 / Real.log 2
    let P : Fin 3 → ℝ := gaussianKBRWeight x θ 0
    let x₀ : ℝ := 2 / 5
    0 < θ ∧ (∀ i, 0 < P i) ∧ IsFirstMomentConsistent x P x₀ ∧
      (∀ i, secondMomentError x P (x i) ≠ 0) ∧
      kbrPaperEq6 x (quadratic1D 0 1 0) P x₀ (fun i ↦ secondMomentError x P (x i)) = 298 / 429 ∧
      kbrPaperEq6 x (quadratic1D 0 1 0) P x₀ (fun i ↦ secondMomentError x P (x i)) ≠
        quadratic1D 0 1 0 x₀) := by
  intro x θ P x₀
  obtain ⟨hθ, hPpos, hPeq, hcons, hΘ, hθ0, hθ1, hθ2, hθ_ne⟩ := fin3_dyadic_gaussian_props
  have heq : kbrPaperEq6 x (quadratic1D 0 1 0) P x₀
      (fun i ↦ secondMomentError x P (x i)) = 298 / 429 := by
    dsimp only [P]
    rw [kbrPaperEq6_def, kbrWeightedSum_quadratic1D hcons 0 1 0, hΘ, Fin.sum_univ_three,
      hθ0, hθ1, hθ2, hPeq, quadratic1D_def, quadratic1D_def, quadratic1D_def, quadratic1D_def]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num [x₀]
  exact ⟨hθ, hPpos, hcons, hθ_ne, heq, by rw [heq, quadratic1D_def]; norm_num [x₀]⟩

/-- All-Gaussian counterexample showing that subtracting the correction sum with training-point
predictors (`kbrPaperSignErr`) overshoots `quadratic1D 0 0 1 (1 / 2)` (`1 / 4`) and yields
`7 / 4`. -/
theorem kbrPaperSignErr_counterexample_sq :
    (let x : Fin 2 → ℝ := ![0, 2]
    let y : Fin 4 → ℝ := ![-2, 0, 2, 4]
    let x₀ : ℝ := 1 / 2
    ∃ (xTilde : ℝ) (xTildeTrain : Fin 2 → ℝ),
      let P : Fin 2 → ℝ := gaussianKBRWeight x 1 xTilde
      let Q : Fin 2 → Fin 4 → ℝ := fun i ↦ gaussianKBRWeight y 1 (xTildeTrain i)
      (∀ i, 0 < P i) ∧ (∀ i j, 0 < Q i j) ∧
        IsFirstMomentConsistent x P x₀ ∧
        (∀ i, IsFirstMomentConsistent y (Q i) (x i) ∧ 0 < secondMomentError y (Q i) (x i)) ∧
        kbrPaperSignErr x (quadratic1D 0 0 1) P x₀
          (fun i ↦ kbrWeightedSum y (quadratic1D 0 0 1) (Q i))
          (fun i ↦ secondMomentError y (Q i) (x i)) = 7 / 4 ∧
        kbrPaperSignErr x (quadratic1D 0 0 1) P x₀
          (fun i ↦ kbrWeightedSum y (quadratic1D 0 0 1) (Q i))
          (fun i ↦ secondMomentError y (Q i) (x i)) ≠ quadratic1D 0 0 1 x₀) := by
  intro x y x₀
  obtain ⟨xTilde, hPpos, _, hPcons, hΘP, _⟩ := fin2_gaussian_test_props
  obtain ⟨xTildeTrain, hQpos, hQ, _⟩ := fin2_symm_gaussian_train_props
  let P : Fin 2 → ℝ := gaussianKBRWeight x 1 xTilde
  let Q : Fin 2 → Fin 4 → ℝ := fun i ↦ gaussianKBRWeight y 1 (xTildeTrain i)
  have heq : kbrPaperSignErr x (quadratic1D 0 0 1) P x₀
      (fun i ↦ kbrWeightedSum y (quadratic1D 0 0 1) (Q i))
      (fun i ↦ secondMomentError y (Q i) (x i)) = 7 / 4 := by
    rw [kbrPaperSignErr_eq_add_two_mul_stencil hPcons (fun i _ ↦ ⟨(hQ i).1, (hQ i).2.ne'⟩) 0 0 1,
      hΘP, quadratic1D_def]
    norm_num [x₀]
  exact ⟨xTilde, xTildeTrain, hPpos, hQpos, hPcons, hQ, heq,
    by rw [heq, quadratic1D_def]; norm_num [x₀]⟩

/-- All-Gaussian KBR joint non-vacuity witness on extended stencil `y = ![-1, 0, 1, 2, 3]` with
training nodes `x = ![0, 1, 2]`, bandwidth `θ = 1`, and test point `x₀ = 1 / 2`: applying
`existsUnique_lagrangeMultiplier_gaussianKBRWeight` yields strictly positive Gaussian KBR weights
`P` and `Q i` everywhere, positive second-moment errors, and exact reproduction of
`quadratic1D a b c (1 / 2)` for all `a, b, c`. -/
theorem kbrExactSecondOrder_gaussian_witness :
    (let x : Fin 3 → ℝ := ![0, 1, 2]
    let y : Fin 5 → ℝ := ![-1, 0, 1, 2, 3]
    let x₀ : ℝ := 1 / 2
    ∃ (xTilde : ℝ) (xTildeTrain : Fin 3 → ℝ),
      let P : Fin 3 → ℝ := gaussianKBRWeight x 1 xTilde
      let Q : Fin 3 → Fin 5 → ℝ := fun i ↦ gaussianKBRWeight y 1 (xTildeTrain i)
      (∀ i, 0 < P i) ∧
      (∀ i j, 0 < Q i j) ∧
      IsFirstMomentConsistent x P x₀ ∧
      0 < secondMomentError x P x₀ ∧
      (∀ i, IsFirstMomentConsistent y (Q i) (x i) ∧
        0 < secondMomentError y (Q i) (x i)) ∧
      (∀ a b c : ℝ,
        kbrExactSecondOrder x (quadratic1D a b c) P x₀
          (fun i ↦ kbrWeightedSum y (quadratic1D a b c) (Q i))
          (fun i ↦ secondMomentError y (Q i) (x i)) =
          quadratic1D a b c x₀)) := by
  intro x y x₀
  have hx₀ : x₀ ∈ Set.Ioo (Finset.univ.inf' Finset.univ_nonempty x)
      (Finset.univ.sup' Finset.univ_nonempty x) := by
    refine ⟨?_, ?_⟩
    · calc Finset.univ.inf' Finset.univ_nonempty x ≤ x 0 := Finset.inf'_le x (Finset.mem_univ 0)
        _ < x₀ := by simp [x, x₀]
    · calc x₀ < x 2 := by simp [x, x₀]; norm_num
        _ ≤ Finset.univ.sup' Finset.univ_nonempty x := Finset.le_sup' x (Finset.mem_univ 2)
  obtain ⟨xTilde, ⟨hPcons, hΘP⟩, _⟩ :=
    existsUnique_lagrangeMultiplier_gaussianKBRWeight one_pos hx₀
  have hyx : ∀ i : Fin 3, x i ∈ Set.Ioo (Finset.univ.inf' Finset.univ_nonempty y)
      (Finset.univ.sup' Finset.univ_nonempty y) := by
    intro i
    have hbounds : (-1 : ℝ) < x i ∧ x i < 3 := by
      fin_cases i <;> norm_num [x]
    refine ⟨?_, ?_⟩
    · calc Finset.univ.inf' Finset.univ_nonempty y ≤ y 0 := Finset.inf'_le y (Finset.mem_univ 0)
        _ < x i := by simp only [y, Matrix.cons_val_zero]; exact hbounds.1
    · calc x i < y 4 := by simp only [y, Matrix.cons_val]; exact hbounds.2
        _ ≤ Finset.univ.sup' Finset.univ_nonempty y := Finset.le_sup' y (Finset.mem_univ 4)
  have hexTrain : ∀ i : Fin 3, ∃ t : ℝ,
      IsFirstMomentConsistent y (gaussianKBRWeight y 1 t) (x i) ∧
        0 < secondMomentError y (gaussianKBRWeight y 1 t) (x i) := by
    intro i
    obtain ⟨t, ht, _⟩ := existsUnique_lagrangeMultiplier_gaussianKBRWeight one_pos (hyx i)
    exact ⟨t, ht⟩
  choose xTildeTrain hxTrain using hexTrain
  refine ⟨xTilde, xTildeTrain, ?_, ?_, hPcons, hΘP, hxTrain, fun a b c ↦ ?_⟩
  · exact fun i ↦ gaussianKBRWeight_pos x 1 xTilde i
  · exact fun i j ↦ gaussianKBRWeight_pos y 1 (xTildeTrain i) j
  · exact kbrExactSecondOrder_quadratic_stencil hPcons
      (fun i _ ↦ ⟨(hxTrain i).1, (hxTrain i).2.ne'⟩) a b c

/-- Single-stencil joint non-vacuity witness for `kbrExactSecondOrder_quadratic` on
`x = ![0, 1, 2]` with `x₀ = 1 / 2`, positive Gaussian test weights
`P = gaussianKBRWeight x 1 xTilde`, and signed first-moment-consistent training weights
`Q : Fin 3 → Fin 3 → ℝ` with nonzero second-moment errors at every node. -/
theorem kbrExactSecondOrder_singleStencil_witness :
    (let x : Fin 3 → ℝ := ![0, 1, 2]
    let x₀ : ℝ := 1 / 2
    ∃ (xTilde : ℝ) (Q : Fin 3 → Fin 3 → ℝ),
      let P : Fin 3 → ℝ := gaussianKBRWeight x 1 xTilde
      (∀ i, 0 < P i) ∧
      IsFirstMomentConsistent x P x₀ ∧
      0 < secondMomentError x P x₀ ∧
      (∀ i, IsFirstMomentConsistent x (Q i) (x i) ∧
        secondMomentError x (Q i) (x i) ≠ 0) ∧
      (∀ a b c : ℝ,
        kbrExactSecondOrder x (quadratic1D a b c) P x₀
          (fun i ↦ kbrWeightedSum x (quadratic1D a b c) (Q i))
          (fun i ↦ secondMomentError x (Q i) (x i)) =
          quadratic1D a b c x₀)) := by
  intro x x₀
  have hx₀ : x₀ ∈ Set.Ioo (Finset.univ.inf' Finset.univ_nonempty x)
      (Finset.univ.sup' Finset.univ_nonempty x) := by
    refine ⟨?_, ?_⟩
    · calc Finset.univ.inf' Finset.univ_nonempty x ≤ x 0 := Finset.inf'_le x (Finset.mem_univ 0)
        _ < x₀ := by simp [x, x₀]
    · calc x₀ < x 2 := by simp [x, x₀]; norm_num
        _ ≤ Finset.univ.sup' Finset.univ_nonempty x := Finset.le_sup' x (Finset.mem_univ 2)
  obtain ⟨xTilde, ⟨hPcons, hΘP⟩, _⟩ :=
    existsUnique_lagrangeMultiplier_gaussianKBRWeight one_pos hx₀
  choose Q hQ using exists_signed_isFirstMomentConsistent_secondMomentError_ne_zero
  refine ⟨xTilde, Q, fun i ↦ gaussianKBRWeight_pos x 1 xTilde i, hPcons, hΘP, hQ, fun a b c ↦ ?_⟩
  exact kbrExactSecondOrder_quadratic hPcons (fun i _ ↦ hQ i) a b c

end CounterexamplesAndWitnesses

end Papers.arxiv_2603_06380
