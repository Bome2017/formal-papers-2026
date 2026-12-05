module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ByoungSeon Choi, M. Y. Choi, "Derivation of
   the General Solution of the Black-Scholes Boundary-Value Problem", arXiv:2609.36447 (v1),
   https://arxiv.org/abs/2609.36447. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Probabilists' Hermite Polynomials and Heat Kernel Modes

This module formalizes the probabilists' Hermite polynomials `He`, their basic analytic and
algebraic identities, and the Hermite heat kernel modes `kernelMode` together with their
partial derivatives, heat PDE, and local Gaussian dominating bounds. All results are proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.36447».He`: real-valued probabilists' Hermite polynomials.
* `Papers.«arxiv-2609.36447».He_eq_rodrigues`, `He_eq_op_iterate`: Rodrigues and iterated
  differential-operator formulas.
* `Papers.«arxiv-2609.36447».He_add_two`, `He_succ_recurrence`: three-term recurrence.
* `Papers.«arxiv-2609.36447».He_mul_stdNormal_eq_deriv`,
  `Papers.«arxiv-2609.36447».hasDerivAt_He_mul_stdNormal`,
  `Papers.«arxiv-2609.36447».integral_Ioi_He_mul_stdNormal`: Gaussian density derivative and
  upper-tail integral identities.
* `Papers.«arxiv-2609.36447».hermite_aeval_add`, `He_add`: translation binomial identity.
* `Papers.«arxiv-2609.36447».integral_He_mul_stdNormal_eq_zero`: orthogonality against the
  standard normal density.
* `Papers.«arxiv-2609.36447».kernelMode`, `hasDerivAt_kernelMode_h`,
  `hasDerivAt_kernelMode_tau`, `kernelMode_heat_pde`: Hermite heat kernel modes and their
  Kolmogorov-Fokker-Planck PDE.
* `Papers.«arxiv-2609.36447».integrable_one_add_abs_pow_mul_exp_sub_mul_sq`,
  `Papers.«arxiv-2609.36447».exists_bound_kernelMode_local`: local uniform Gaussian dominating
  bounds for differentiating under the integral sign.

## Source correspondence

From `CC_SolutionDerivationMM.tex` (`arXiv:2609.36447v1`):
* Equation `\label{GS102}`: `He_eq_rodrigues`, `He_succ_eq_diff_op`, `He_eq_op_iterate`.
* Normalization identity in Section 2: `integral_exp_neg_half_sq_mul_He_eq_zero`,
  `integral_He_mul_stdNormal_eq_zero`.
* Lemma `\label{lemma:HermitePolynomials101}` (parts a–d): `He_add_two`, `He_succ_recurrence`,
  `He_mul_stdNormal_eq_deriv`, `integral_Ioi_He_mul_stdNormal`, `He_add`.
* Kernel modes `\label{Eq:NewGS202}` and heat PDE `\label{Eq:CCsolution101}`:
  `kernelMode`, `hasDerivAt_kernelMode_h`, `hasDerivAt_kernelMode_tau`, `kernelMode_heat_pde`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_36447

open MeasureTheory Filter ProbabilityTheory Real Polynomial
open scoped Topology NNReal

/-! ## Probabilists' Hermite polynomials -/

/-- The `j`-th probabilists' Hermite polynomial evaluated on `ℝ`. -/
def He (j : ℕ) (z : ℝ) : ℝ :=
  Polynomial.aeval z (Polynomial.hermite j)

/-- Unfolding identity for `He`. -/
theorem He_def (j : ℕ) (z : ℝ) :
    He j z = Polynomial.aeval z (Polynomial.hermite j) :=
  rfl

/-- Base value `He 0 z = 1`. -/
@[simp]
theorem He_zero (z : ℝ) : He 0 z = 1 := by
  simp [He_def]

/-- Linear Hermite polynomial `He 1 z = z`. -/
@[simp]
theorem He_one (z : ℝ) : He 1 z = z := by
  simp [He_def]

/-- Three-term recurrence for `He` in `(n + 2)` form. -/
theorem He_add_two (n : ℕ) (x : ℝ) :
    He (n + 2) x = x * He (n + 1) x - (n + 1 : ℝ) * He n x := by
  rw [He_def, Polynomial.hermite_add_two, map_sub, map_mul, aeval_X, map_nsmul, nsmul_eq_mul]
  simp only [He_def, Nat.cast_add, Nat.cast_one]

/-- Three-term recurrence for `He` valid for all `l : ℕ`. -/
theorem He_succ_recurrence (l : ℕ) (x : ℝ) :
    He (l + 1) x = x * He l x - (l : ℝ) * He (l - 1) x := by
  cases l with
  | zero => simp
  | succ n =>
    rw [Nat.add_succ, Nat.succ_sub_one, He_add_two n x, Nat.cast_add, Nat.cast_one]

/-- Quadratic Hermite polynomial `He 2 z = z ^ 2 - 1`. -/
@[simp]
theorem He_two (z : ℝ) : He 2 z = z ^ 2 - 1 := by
  rw [He_add_two 0 z, He_one, He_zero]
  ring

/-- Cubic Hermite polynomial `He 3 z = z ^ 3 - 3 * z`. -/
@[simp]
theorem He_three (z : ℝ) : He 3 z = z ^ 3 - 3 * z := by
  rw [He_add_two 1 z, He_two, He_one]
  ring

/-- Parity of `He`: `He j (-z) = (-1) ^ j * He j z`. -/
@[simp]
theorem He_neg (j : ℕ) (z : ℝ) : He j (-z) = (-1) ^ j * He j z := by
  rw [He_def, He_def, Polynomial.hermite_aeval_neg]

/-- Odd-order probabilists' Hermite polynomials vanish at the origin. -/
theorem He_odd_at_zero {j : ℕ} (hj : Odd j) : He j 0 = 0 := by
  have h := He_neg j 0
  rw [neg_zero, hj.neg_one_pow] at h
  linarith

/-- Derivative of `He j` at `z` is `j * He (j - 1) z`. -/
theorem hasDerivAt_He (j : ℕ) (z : ℝ) :
    HasDerivAt (He j) ((j : ℝ) * He (j - 1) z) z := by
  have hd : HasDerivAt (fun y : ℝ ↦ Polynomial.aeval y (Polynomial.hermite j))
      (Polynomial.aeval z (Polynomial.derivative (Polynomial.hermite j))) z :=
    (Polynomial.hermite j).hasDerivAt_aeval z
  rw [Polynomial.derivative_hermite, map_nsmul, nsmul_eq_mul] at hd
  exact hd

/-- Rodrigues formula for `He`. -/
theorem He_eq_rodrigues (j : ℕ) (z : ℝ) :
    He j z = (-1) ^ j * Real.exp (z ^ 2 / 2) *
      deriv^[j] (fun y ↦ Real.exp (-(y ^ 2 / 2))) z := by
  rw [He_def, Polynomial.hermite_eq_deriv_gaussian']
  ring

/-- Step identity expressing `He (j + 1)` via the lowering operator `z - d/dz`. -/
theorem He_succ_eq_diff_op (j : ℕ) (z : ℝ) :
    He (j + 1) z = z * He j z - deriv (He j) z := by
  rw [He_succ_recurrence j z, (hasDerivAt_He j z).deriv]

/-- Iterated differential-operator representation of `He`. -/
theorem He_eq_op_iterate (j : ℕ) :
    He j = (fun f z ↦ z * f z - deriv f z)^[j] (fun _ ↦ 1) := by
  induction j with
  | zero =>
    ext z
    simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih]
    ext z
    exact He_succ_eq_diff_op j z

private lemma deriv_iterate_const_mul (c : ℝ) (g : ℝ → ℝ) (l : ℕ) (x : ℝ) :
    deriv^[l] (fun y ↦ c * g y) x = c * deriv^[l] g x := by
  induction l generalizing x with
  | zero => rfl
  | succ l ih =>
    have hfun : deriv^[l] (fun y ↦ c * g y) = fun y ↦ c * deriv^[l] g y :=
      funext ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hfun, deriv_const_mul_field]

/-- Product of `He l` with the standard normal density equals `(-1)^l` times the `l`-th
derivative of the standard normal density. -/
theorem He_mul_stdNormal_eq_deriv (l : ℕ) (x : ℝ) :
    He l x * ProbabilityTheory.gaussianPDFReal 0 1 x =
      (-1) ^ l * deriv^[l] (ProbabilityTheory.gaussianPDFReal 0 1) x := by
  have hpdf : ProbabilityTheory.gaussianPDFReal 0 1 =
      fun y ↦ (Real.sqrt (2 * π))⁻¹ * Real.exp (-(y ^ 2 / 2)) :=
    funext TauCeti.Probability.gaussianPDFReal_zero_one
  rw [hpdf, deriv_iterate_const_mul, Polynomial.deriv_gaussian_eq_hermite_mul_gaussian,
    ← He_def]
  have hsign : (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    He l x * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(x ^ 2 / 2)))
        = ((-1 : ℝ) ^ l * (-1 : ℝ) ^ l) *
            ((Real.sqrt (2 * π))⁻¹ * (He l x * Real.exp (-(x ^ 2 / 2)))) := by
          rw [hsign, one_mul]
          ring
    _ = (-1) ^ l * ((Real.sqrt (2 * π))⁻¹ *
          ((-1) ^ l * He l x * Real.exp (-(x ^ 2 / 2)))) := by
          ring

/-- Derivative of `y ↦ He l y * gaussianPDFReal 0 1 y` at `x` is
`-(He (l + 1) x * gaussianPDFReal 0 1 x)`. -/
theorem hasDerivAt_He_mul_stdNormal (l : ℕ) (x : ℝ) :
    HasDerivAt (fun y ↦ He l y * ProbabilityTheory.gaussianPDFReal 0 1 y)
      (-(He (l + 1) x * ProbabilityTheory.gaussianPDFReal 0 1 x)) x := by
  have h1 := hasDerivAt_He l x
  have h2 := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
  convert h1.mul h2 using 1
  simp only [sub_zero, NNReal.coe_one, div_one]
  rw [He_succ_recurrence l x]
  ring

/-- For every `l : ℕ`, `x ↦ He l x * gaussianPDFReal 0 1 x` is Lebesgue-integrable. -/
theorem integrable_He_mul_stdNormal (l : ℕ) :
    MeasureTheory.Integrable (fun x ↦ He l x * ProbabilityTheory.gaussianPDFReal 0 1 x) := by
  have h := (TauCeti.integrable_aeval_mul_gaussian (Polynomial.hermite l)).const_mul
    (Real.sqrt (2 * π))⁻¹
  refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [TauCeti.Probability.gaussianPDFReal_zero_one, He_def]
  ring

/-- Upper-tail integral identity: for `1 ≤ l`, the integral of `He l * φ` on `(d, ∞)` equals
`He (l - 1) d * φ d`. -/
theorem integral_Ioi_He_mul_stdNormal {l : ℕ} (hl : 1 ≤ l) (d : ℝ) :
    ∫ x in Set.Ioi d, He l x * ProbabilityTheory.gaussianPDFReal 0 1 x =
      He (l - 1) d * ProbabilityTheory.gaussianPDFReal 0 1 d := by
  let F : ℝ → ℝ := fun y ↦ -(He (l - 1) y * ProbabilityTheory.gaussianPDFReal 0 1 y)
  have hderiv : ∀ x : ℝ, HasDerivAt F
      (He l x * ProbabilityTheory.gaussianPDFReal 0 1 x) x := by
    intro x
    have hd := (hasDerivAt_He_mul_stdNormal (l - 1) x).neg
    rwa [Nat.sub_add_cancel hl, neg_neg] at hd
  have hint : IntegrableOn (fun x ↦ He l x * ProbabilityTheory.gaussianPDFReal 0 1 x)
      (Set.Ioi d) :=
    (integrable_He_mul_stdNormal l).integrableOn
  have hFint : IntegrableOn F (Set.Ioi d) :=
    (integrable_He_mul_stdNormal (l - 1)).neg.integrableOn
  have htend : Tendsto F atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (fun x _ ↦ hderiv x) hint hFint
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x) hint htend
  simpa only [F, zero_sub, neg_neg] using hftc

private lemma aeval_hermite_mul_X {R : Type*} [CommRing R] (j : ℕ) (x : R) :
    x * Polynomial.aeval x (Polynomial.hermite j) =
      Polynomial.aeval x (Polynomial.hermite (j + 1)) +
        (j : R) * Polynomial.aeval x (Polynomial.hermite (j - 1)) := by
  cases j with
  | zero =>
    simp
  | succ m =>
    have h := congrArg (Polynomial.aeval x) (Polynomial.hermite_add_two m)
    simp only [map_sub, map_mul, map_add, map_one, map_natCast, aeval_X, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at h
    rw [show m + 1 + 1 = m + 2 from rfl, h, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

private lemma succ_mul_choose_eq (n j : ℕ) :
    (n + 1).choose (j + 1) * (j + 1) = (n + 1) * n.choose j := by
  have h := Nat.choose_mul (n := n + 1) (k := j + 1) (s := 1) (by omega)
  simpa using h

/-- Translation binomial formula for `Polynomial.hermite` evaluated in any commutative ring. -/
theorem hermite_aeval_add {R : Type*} [CommRing R] (l : ℕ) (x a : R) :
    Polynomial.aeval (x + a) (Polynomial.hermite l) =
      ∑ j ∈ Finset.range (l + 1), (l.choose j : R) * a ^ (l - j) *
        Polynomial.aeval x (Polynomial.hermite j) := by
  let H : ℕ → R → R := fun k y ↦ Polynomial.aeval y (Polynomial.hermite k)
  change H l (x + a) = ∑ j ∈ Finset.range (l + 1), (l.choose j : R) * a ^ (l - j) * H j x
  induction l using Nat.twoStepInduction with
  | zero =>
    simp [H]
  | one =>
    simp [H, Finset.sum_range_succ]
    ring
  | more n ih0 ih1 =>
    have hrec : H (n + 2) (x + a) =
        (x + a) * H (n + 1) (x + a) - (n + 1 : R) * H n (x + a) := by
      have h := congrArg (Polynomial.aeval (x + a)) (Polynomial.hermite_add_two n)
      simp only [map_sub, map_mul, map_add, map_one, map_natCast, aeval_X, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one] at h
      exact h
    rw [hrec, ih1, ih0, add_mul, Finset.mul_sum, Finset.mul_sum]
    have hxsplit :
        (∑ j ∈ Finset.range (n + 2),
          x * (((n + 1).choose j : R) * a ^ (n + 1 - j) * H j x)) =
          (∑ j ∈ Finset.range (n + 2),
            ((n + 1).choose j : R) * a ^ (n + 1 - j) * H (j + 1) x) +
          ∑ j ∈ Finset.range (n + 2),
            ((n + 1).choose j : R) * a ^ (n + 1 - j) * ((j : R) * H (j - 1) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hxH : x * H j x = H (j + 1) x + (j : R) * H (j - 1) x :=
        aeval_hermite_mul_X j x
      calc
        x * (((n + 1).choose j : R) * a ^ (n + 1 - j) * H j x)
            = ((n + 1).choose j : R) * a ^ (n + 1 - j) * (x * H j x) := by ring
        _ = ((n + 1).choose j : R) * a ^ (n + 1 - j) * H (j + 1) x +
            ((n + 1).choose j : R) * a ^ (n + 1 - j) * ((j : R) * H (j - 1) x) := by
            rw [hxH]
            ring
    have hcancel :
        (∑ j ∈ Finset.range (n + 2),
          ((n + 1).choose j : R) * a ^ (n + 1 - j) * ((j : R) * H (j - 1) x)) =
          (n + 1 : R) * ∑ j ∈ Finset.range (n + 1),
            (n.choose j : R) * a ^ (n - j) * H j x := by
      rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hbin : ((n + 1).choose (j + 1) : R) * ((j + 1 : ℕ) : R) =
          (n + 1 : R) * (n.choose j : R) := by
        simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
          congrArg (Nat.cast : ℕ → R) (succ_mul_choose_eq n j)
      rw [show (j + 1 : ℕ) - 1 = j from by omega, show n + 1 - (j + 1) = n - j from by omega]
      calc
        ((n + 1).choose (j + 1) : R) * a ^ (n - j) * (((j + 1 : ℕ) : R) * H j x)
            = (((n + 1).choose (j + 1) : R) * ((j + 1 : ℕ) : R)) * a ^ (n - j) * H j x := by ring
        _ = (n + 1 : R) * (n.choose j : R) * a ^ (n - j) * H j x := by rw [hbin]
        _ = (n + 1 : R) * ((n.choose j : R) * a ^ (n - j) * H j x) := by ring
    have hasum :
        (∑ j ∈ Finset.range (n + 2),
          a * (((n + 1).choose j : R) * a ^ (n + 1 - j) * H j x)) =
          ∑ j ∈ Finset.range (n + 2),
            ((n + 1).choose j : R) * a ^ (n + 2 - j) * H j x := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 2 - j = (n + 1 - j) + 1 from by omega, pow_succ]
      ring
    rw [hxsplit, hcancel, hasum, Finset.mul_sum]
    have hclean : ∀ X Y Z : R, (X + Y) + Z - Y = X + Z := fun X Y Z ↦ by ring
    rw [hclean]
    have hsplit1 :
        (∑ j ∈ Finset.range (n + 2),
          ((n + 1).choose j : R) * a ^ (n + 1 - j) * H (j + 1) x) =
          (∑ j ∈ Finset.range (n + 1),
            ((n + 1).choose j : R) * a ^ (n + 1 - j) * H (j + 1) x) + H (n + 2) x := by
      rw [Finset.sum_range_succ]
      simp
    have hsplit2 :
        (∑ j ∈ Finset.range (n + 2),
          ((n + 1).choose j : R) * a ^ (n + 2 - j) * H j x) =
          (∑ j ∈ Finset.range (n + 1),
            ((n + 1).choose (j + 1) : R) * a ^ (n + 1 - j) * H (j + 1) x) +
            a ^ (n + 2) * H 0 x := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show n + 2 - (j + 1) = n + 1 - j from by omega]
    have hsplitR :
        (∑ j ∈ Finset.range (n + 2 + 1),
          ((n + 2).choose j : R) * a ^ (n + 2 - j) * H j x) =
          (∑ j ∈ Finset.range (n + 1),
            ((n + 2).choose (j + 1) : R) * a ^ (n + 1 - j) * H (j + 1) x) +
            a ^ (n + 2) * H 0 x + H (n + 2) x := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul,
        Nat.choose_zero_right, Nat.sub_zero]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show n + 2 - (j + 1) = n + 1 - j from by omega]
    have hmid :
        (∑ j ∈ Finset.range (n + 1),
          ((n + 1).choose j : R) * a ^ (n + 1 - j) * H (j + 1) x) +
          ∑ j ∈ Finset.range (n + 1),
            ((n + 1).choose (j + 1) : R) * a ^ (n + 1 - j) * H (j + 1) x =
          ∑ j ∈ Finset.range (n + 1),
            ((n + 2).choose (j + 1) : R) * a ^ (n + 1 - j) * H (j + 1) x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpas : ((n + 2).choose (j + 1) : R) =
          ((n + 1).choose j : R) + ((n + 1).choose (j + 1) : R) := by
        simpa [Nat.cast_add] using congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_succ (n + 1) j)
      rw [hpas]
      ring
    rw [hsplit1, hsplit2, hsplitR]
    linear_combination hmid

/-- Translation binomial formula for `He`. -/
theorem He_add (l : ℕ) (x a : ℝ) :
    He l (x + a) =
      ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) * a ^ (l - j) * He j x := by
  simpa only [He_def] using hermite_aeval_add l x a

/-- Orthogonality of `He l` against the constant `1` under the Gaussian weight `e^{-z²/2}`. -/
theorem integral_exp_neg_half_sq_mul_He_eq_zero {l : ℕ} (hl : 0 < l) :
    ∫ z : ℝ, Real.exp (-(z ^ 2 / 2)) * He l z = 0 := by
  have h := TauCeti.integral_hermite_mul_hermite_mul_gaussian 0 l
  rw [ite_eq_right (by omega : (0 : ℕ) ≠ l)] at h
  refine Eq.trans ?_ h
  congr 1
  ext z
  simp only [He_def, Polynomial.hermite_zero, map_one, one_mul, mul_comm]

/-- Orthogonality of `He l` (`0 < l`) against the standard normal density. -/
theorem integral_He_mul_stdNormal_eq_zero {l : ℕ} (hl : 0 < l) :
    ∫ z : ℝ, He l z * ProbabilityTheory.gaussianPDFReal 0 1 z = 0 := by
  have hfn :
      (fun z : ℝ ↦ He l z * ProbabilityTheory.gaussianPDFReal 0 1 z) =
        fun z : ℝ ↦ (Real.sqrt (2 * π))⁻¹ * (Real.exp (-(z ^ 2 / 2)) * He l z) := by
    ext z
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    ring
  rw [hfn, integral_const_mul, integral_exp_neg_half_sq_mul_He_eq_zero hl, mul_zero]

/-! ## Hermite heat kernel modes -/

/-- The `l`-th Hermite heat kernel mode at variance `v ^ 2 * τ` and mean `h`. -/
def kernelMode (l : ℕ) (v u h τ : ℝ) : ℝ :=
  (1 / (v * Real.sqrt τ) ^ l) * He l ((u - h) / (v * Real.sqrt τ)) *
    ProbabilityTheory.gaussianPDFReal h (v ^ 2 * τ).toNNReal u

/-- Unfolding identity for `kernelMode`. -/
theorem kernelMode_def (l : ℕ) (v u h τ : ℝ) :
    kernelMode l v u h τ =
      (1 / (v * Real.sqrt τ) ^ l) * He l ((u - h) / (v * Real.sqrt τ)) *
        ProbabilityTheory.gaussianPDFReal h (v ^ 2 * τ).toNNReal u :=
  rfl

/-- At order `0`, `kernelMode` reduces to the Gaussian heat kernel density. -/
@[simp]
theorem kernelMode_zero (v u h τ : ℝ) :
    kernelMode 0 v u h τ = ProbabilityTheory.gaussianPDFReal h (v ^ 2 * τ).toNNReal u := by
  simp [kernelMode_def]

/-- Standardized expression for `kernelMode` in terms of `gaussianPDFReal 0 1`. -/
theorem kernelMode_eq_stdNormal {v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ) (l : ℕ) (u h : ℝ) :
    kernelMode l v u h τ =
      (1 / (v * Real.sqrt τ) ^ (l + 1)) * He l ((u - h) / (v * Real.sqrt τ)) *
        ProbabilityTheory.gaussianPDFReal 0 1 ((u - h) / (v * Real.sqrt τ)) := by
  have hpos : 0 < v ^ 2 * τ := by positivity
  have hcoe : ((v ^ 2 * τ).toNNReal : ℝ) = v ^ 2 * τ :=
    Real.coe_toNNReal (v ^ 2 * τ) hpos.le
  have hsqrt : Real.sqrt ((v ^ 2 * τ).toNNReal : ℝ) = v * Real.sqrt τ := by
    rw [hcoe, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv.le]
  have hsne : v * Real.sqrt τ ≠ 0 := by positivity
  rw [kernelMode_def, TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one, hsqrt]
  rw [pow_succ]
  field_simp [hsne]

/-- The order-`0` kernel mode integrates to `1`. -/
theorem integral_kernelMode_zero {v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ) (h : ℝ) :
    ∫ u : ℝ, kernelMode 0 v u h τ = 1 := by
  simp_rw [kernelMode_zero]
  have hvar : (v ^ 2 * τ).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    linarith [show (0 : ℝ) < v ^ 2 * τ by positivity]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one h hvar

/-- Higher-order (`0 < l`) kernel modes integrate to `0`. -/
theorem integral_kernelMode_of_pos {l : ℕ} (hl : 0 < l) {v τ : ℝ}
    (hv : 0 < v) (hτ : 0 < τ) (h : ℝ) :
    ∫ u : ℝ, kernelMode l v u h τ = 0 := by
  have hfn :
      (fun u : ℝ ↦ kernelMode l v u h τ) =
        fun u : ℝ ↦ (1 / (v * Real.sqrt τ) ^ (l + 1)) *
          (He l ((u - h) / (v * Real.sqrt τ)) *
            ProbabilityTheory.gaussianPDFReal 0 1 ((u - h) / (v * Real.sqrt τ))) := by
    ext u
    rw [kernelMode_eq_stdNormal hv hτ l u h, mul_assoc]
  rw [hfn, integral_const_mul]
  let g : ℝ → ℝ := fun z ↦ He l z * ProbabilityTheory.gaussianPDFReal 0 1 z
  have hshift :
      (∫ u : ℝ, g ((u - h) / (v * Real.sqrt τ))) =
        ∫ u : ℝ, g (u / (v * Real.sqrt τ)) :=
    integral_sub_right_eq_self (fun u ↦ g (u / (v * Real.sqrt τ))) h
  have hscale :
      (∫ u : ℝ, g (u / (v * Real.sqrt τ))) =
        |(v * Real.sqrt τ)⁻¹⁻¹| * ∫ z : ℝ, g z := by
    simp_rw [div_eq_mul_inv, mul_comm _ (v * Real.sqrt τ)⁻¹]
    rw [Measure.integral_comp_mul_left g (v * Real.sqrt τ)⁻¹, smul_eq_mul]
  change (1 / (v * Real.sqrt τ) ^ (l + 1)) * (∫ u : ℝ, g ((u - h) / (v * Real.sqrt τ))) = 0
  rw [hshift, hscale, show ∫ z : ℝ, g z = 0 from integral_He_mul_stdNormal_eq_zero hl]
  ring

/-- Spatial derivative of `kernelMode l` in `h` is `kernelMode (l + 1)`. -/
theorem hasDerivAt_kernelMode_h {v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ)
    (l : ℕ) (u h : ℝ) :
    HasDerivAt (fun h' ↦ kernelMode l v u h' τ) (kernelMode (l + 1) v u h τ) h := by
  let s := v * Real.sqrt τ
  have hsne : s ≠ 0 := by positivity
  have hfun :
      (fun h' : ℝ ↦ kernelMode l v u h' τ) =
        fun h' : ℝ ↦ (1 / s ^ (l + 1)) *
          (He l ((u - h') / s) * ProbabilityTheory.gaussianPDFReal 0 1 ((u - h') / s)) := by
    ext h'
    rw [kernelMode_eq_stdNormal hv hτ l u h', mul_assoc]
  rw [hfun, kernelMode_eq_stdNormal hv hτ (l + 1) u h]
  have hlin : HasDerivAt (fun h' : ℝ ↦ (u - h') / s) (-1 / s) h := by
    refine (((hasDerivAt_id h).const_sub u).div_const s).congr_deriv ?_
    ring
  have hcomp := (hasDerivAt_He_mul_stdNormal l ((u - h) / s)).comp h hlin
  refine (hcomp.const_mul (1 / s ^ (l + 1))).congr_deriv ?_
  rw [pow_succ]
  field_simp [hsne]
  dsimp only [s]
  ring

/-- Second-step spatial derivative of `kernelMode` in `h`. -/
theorem hasDerivAt_kernelMode_h_two {v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ)
    (l : ℕ) (u h : ℝ) :
    HasDerivAt (fun h' ↦ kernelMode (l + 1) v u h' τ) (kernelMode (l + 2) v u h τ) h :=
  hasDerivAt_kernelMode_h hv hτ (l + 1) u h

private lemma hasDerivAt_stdMode_scaling (l : ℕ) (a r : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ t ^ (l + 1) * (He l (a * t) * ProbabilityTheory.gaussianPDFReal 0 1 (a * t)))
      (-(r ^ l * (He (l + 2) (a * r) * ProbabilityTheory.gaussianPDFReal 0 1 (a * r)))) r := by
  have ht1 : HasDerivAt (fun t : ℝ ↦ t ^ (l + 1)) (((l + 1 : ℕ) : ℝ) * r ^ l) r := by
    simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (l + 1) r
  have ht2 : HasDerivAt (fun t : ℝ ↦ a * t) a r := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id r).const_mul a
  have ht3 := (hasDerivAt_He_mul_stdNormal l (a * r)).comp r ht2
  refine (ht1.mul ht3).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · simp [Function.comp_apply]
  · simp only [Function.comp_apply]
    have hrec := He_add_two l (a * r)
    push_cast
    calc
      (↑l + 1) * r ^ l * (He l (a * r) * ProbabilityTheory.gaussianPDFReal 0 1 (a * r)) +
          r ^ (l + 1) * (-(He (l + 1) (a * r) * ProbabilityTheory.gaussianPDFReal 0 1 (a * r)) * a)
          = -(r ^ l * ((a * r * He (l + 1) (a * r) - (↑l + 1) * He l (a * r)) *
              ProbabilityTheory.gaussianPDFReal 0 1 (a * r))) := by
            rw [pow_succ]
            ring
      _ = -(r ^ l * (He (l + 2) (a * r) * ProbabilityTheory.gaussianPDFReal 0 1 (a * r))) := by
          rw [← hrec]

private lemma hasDerivAt_sqrt_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) ((2 : ℝ) * Real.sqrt x) (Real.sqrt x) := by
    simpa using hasDerivAt_pow 2 (Real.sqrt x)
  have hne : (2 : ℝ) * Real.sqrt x ≠ 0 := by positivity
  have hinv := hsq.of_local_left_inverse Real.continuous_sqrt.continuousAt hne ?_
  · rwa [one_div]
  · filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.sq_sqrt hy.le

private lemma hasDerivAt_inv_v_sqrt {v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ) :
    HasDerivAt (fun τ' : ℝ ↦ (v * Real.sqrt τ')⁻¹)
      (-(1 / 2 * v ^ 2 * (v * Real.sqrt τ)⁻¹ ^ 3)) τ := by
  have hs : HasDerivAt (fun τ' : ℝ ↦ v * Real.sqrt τ') (v * (2 * Real.sqrt τ)⁻¹) τ := by
    simpa only [one_div] using (hasDerivAt_sqrt_pos hτ).const_mul v
  have hsne : v * Real.sqrt τ ≠ 0 := by positivity
  convert hs.inv hsne using 1
  have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  field_simp [hv.ne', hτ.ne', hsq]

/-- Time derivative of `kernelMode l` in `τ` is `(1 / 2) * v ^ 2 * kernelMode (l + 2)`. -/
theorem hasDerivAt_kernelMode_tau {v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ)
    (l : ℕ) (u h : ℝ) :
    HasDerivAt (fun τ' ↦ kernelMode l v u h τ')
      (1 / 2 * v ^ 2 * kernelMode (l + 2) v u h τ) τ := by
  let r : ℝ → ℝ := fun τ' ↦ (v * Real.sqrt τ')⁻¹
  let f : ℝ → ℝ :=
    fun t ↦ t ^ (l + 1) * (He l ((u - h) * t) * ProbabilityTheory.gaussianPDFReal 0 1 ((u - h) * t))
  have hcomp := (hasDerivAt_stdMode_scaling l (u - h) (r τ)).comp τ (hasDerivAt_inv_v_sqrt hv hτ)
  have heq : (fun τ' ↦ kernelMode l v u h τ') =ᶠ[𝓝 τ] fun τ' ↦ f (r τ') := by
    filter_upwards [isOpen_Ioi.mem_nhds hτ] with τ' hτ'
    rw [kernelMode_eq_stdNormal hv hτ' l u h]
    simp only [f, r, div_eq_mul_inv, one_mul, inv_pow, mul_assoc]
  refine hcomp.congr_of_eventuallyEq heq |>.congr_deriv ?_
  rw [kernelMode_eq_stdNormal hv hτ (l + 2) u h]
  simp only [r, div_eq_mul_inv, one_mul, inv_pow]
  rw [show l + 2 + 1 = l + 3 from rfl, pow_add]
  ring

/-- Each `kernelMode l` satisfies the Kolmogorov-Fokker-Planck (heat) PDE in `(h, τ)`. -/
theorem kernelMode_heat_pde {v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ)
    (l : ℕ) (u h : ℝ) :
    deriv (fun τ' ↦ kernelMode l v u h τ') τ =
      1 / 2 * v ^ 2 * deriv (deriv (fun h' ↦ kernelMode l v u h' τ)) h := by
  have hdτ := (hasDerivAt_kernelMode_tau hv hτ l u h).deriv
  have hdh1 : deriv (fun h' ↦ kernelMode l v u h' τ) =
      fun h' ↦ kernelMode (l + 1) v u h' τ :=
    funext fun h' ↦ (hasDerivAt_kernelMode_h hv hτ l u h').deriv
  have hdh2 := (hasDerivAt_kernelMode_h_two hv hτ l u h).deriv
  rw [hdτ, hdh1, hdh2]

/-! ## Local Gaussian dominating bounds -/

/-- For `0 < c`, any polynomial-in-`|u|` exponential-linear weight is integrable against
`exp (-c * u ^ 2)`. -/
theorem integrable_one_add_abs_pow_mul_exp_sub_mul_sq {c : ℝ} (hc : 0 < c)
    (m : ℕ) (M : ℝ) :
    MeasureTheory.Integrable
      (fun u : ℝ ↦ (1 + |u|) ^ m * Real.exp (M * |u| - c * u ^ 2)) := by
  let K₀ : ℝ := (m.factorial : ℝ) / (c / 8) ^ m * Real.exp (c / 4)
  let K : ℝ := K₀ * Real.exp (M ^ 2 / c)
  have hgauss : MeasureTheory.Integrable (fun u : ℝ ↦ K * Real.exp (-(c / 2) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < c / 2)).const_mul K
  refine hgauss.mono' (by fun_prop) (Filter.Eventually.of_forall fun u ↦ ?_)
  have hpoly : (1 + |u|) ^ m * Real.exp (-(c / 4) * |u| ^ 2) ≤ K₀ := by
    have hpoly0 :
        (1 + |u|) ^ m * Real.exp (-(c / 4) * |u| ^ 2) ≤
          (m.factorial : ℝ) / (c / 4 / 2) ^ m * Real.exp (c / 4) :=
      TauCeti.one_add_pow_mul_exp_neg_mul_sq_le (a := c / 4) (by positivity) m
    simpa [K₀, show (c / 4) / 2 = c / 8 from by ring] using hpoly0
  have hpoly' : (1 + |u|) ^ m ≤ K₀ * Real.exp ((c / 4) * u ^ 2) := by
    have hpos : 0 < Real.exp (-(c / 4) * |u| ^ 2) := Real.exp_pos _
    calc
      (1 + |u|) ^ m = ((1 + |u|) ^ m * Real.exp (-(c / 4) * |u| ^ 2)) *
          Real.exp ((c / 4) * |u| ^ 2) := by
            rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ K₀ * Real.exp ((c / 4) * |u| ^ 2) := by gcongr
      _ = K₀ * Real.exp ((c / 4) * u ^ 2) := by rw [sq_abs]
  have hquad : M * |u| - (c / 4) * u ^ 2 ≤ M ^ 2 / c := by
    have hsq : 0 ≤ (M - (c / 2) * |u|) ^ 2 := sq_nonneg _
    have hexp : (M - (c / 2) * |u|) ^ 2 = M ^ 2 - M * c * |u| + c ^ 2 / 4 * u ^ 2 := by
      rw [← sq_abs u]
      ring
    rw [le_div_iff₀ hc]
    nlinarith [hsq, hexp]
  have hquad' : M * |u| - (3 * c / 4) * u ^ 2 ≤ M ^ 2 / c - (c / 2) * u ^ 2 := by
    have hsplit :
        M * |u| - (3 * c / 4) * u ^ 2 = (M * |u| - (c / 4) * u ^ 2) - (c / 2) * u ^ 2 := by
      ring
    linarith
  have hnonneg : 0 ≤ (1 + |u|) ^ m * Real.exp (M * |u| - c * u ^ 2) := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  calc
    (1 + |u|) ^ m * Real.exp (M * |u| - c * u ^ 2)
        ≤ (K₀ * Real.exp ((c / 4) * u ^ 2)) * Real.exp (M * |u| - c * u ^ 2) := by gcongr
    _ = K₀ * Real.exp (M * |u| - (3 * c / 4) * u ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
    _ ≤ K₀ * Real.exp (M ^ 2 / c - (c / 2) * u ^ 2) := by
          gcongr
    _ = K * Real.exp (-(c / 2) * u ^ 2) := by
          simp only [K, sub_eq_add_neg, Real.exp_add, neg_mul]
          ring

private lemma abs_He_le (l : ℕ) (z : ℝ) :
    |He l z| ≤ (∑ k ∈ Finset.range (l + 1), |((Polynomial.hermite l).coeff k : ℝ)|) *
      (1 + |z|) ^ l := by
  rw [He_def, aeval_eq_sum_range, Polynomial.natDegree_hermite]
  calc
    |∑ k ∈ Finset.range (l + 1), (Polynomial.hermite l).coeff k • z ^ k|
        ≤ ∑ k ∈ Finset.range (l + 1),
            |(Polynomial.hermite l).coeff k • z ^ k| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (l + 1),
          |((Polynomial.hermite l).coeff k : ℝ)| * (1 + |z|) ^ l := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkle : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [zsmul_eq_mul, abs_mul, abs_pow]
        gcongr
        calc
          |z| ^ k ≤ (1 + |z|) ^ k := pow_le_pow_left₀ (abs_nonneg z) (by linarith) k
          _ ≤ (1 + |z|) ^ l := pow_le_pow_right₀ (by linarith [abs_nonneg z]) hkle
    _ = _ := by rw [← Finset.sum_mul]

/-- Local uniform Gaussian dominating bound for `kernelMode l` on
`h ∈ (h₀ - 1, h₀ + 1)` and `τ ∈ (τ₀ / 2, 2 * τ₀)`. -/
theorem exists_bound_kernelMode_local {v τ₀ : ℝ} (hv : 0 < v) (hτ₀ : 0 < τ₀)
    (h₀ : ℝ) (l : ℕ) :
    ∃ C ≥ 0, ∃ c > 0, ∀ h ∈ Set.Ioo (h₀ - 1) (h₀ + 1),
      ∀ τ ∈ Set.Ioo (τ₀ / 2) (2 * τ₀), ∀ u : ℝ,
        |kernelMode l v u h τ| ≤ C * (1 + |u|) ^ l * Real.exp (-c * u ^ 2) := by
  let sMin : ℝ := v * Real.sqrt (τ₀ / 2)
  have hsMin : 0 < sMin := by positivity
  let A : ℝ := ∑ k ∈ Finset.range (l + 1), |((Polynomial.hermite l).coeff k : ℝ)|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let Kz : ℝ := 1 + (|h₀| + 1) / sMin
  have hKz : 1 ≤ Kz := by
    have : 0 ≤ (|h₀| + 1) / sMin := by positivity
    linarith
  let c : ℝ := 1 / (8 * v ^ 2 * τ₀)
  have hc : 0 < c := by positivity
  let C : ℝ := (1 / sMin ^ (l + 1)) * A * Kz ^ l * (Real.sqrt (2 * π))⁻¹ *
    Real.exp ((|h₀| + 1) ^ 2 / (4 * v ^ 2 * τ₀))
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, c, hc, fun h hh τ hτ u ↦ ?_⟩
  have hτpos : 0 < τ := lt_trans (by positivity) hτ.1
  have hsge : sMin ≤ v * Real.sqrt τ := by
    dsimp [sMin]
    gcongr
    exact hτ.1.le
  have hhabs : |h| ≤ |h₀| + 1 := by
    rw [abs_le]
    have hl := hh.1.le
    have hu := hh.2.le
    have h0l := neg_abs_le h₀
    have h0u := le_abs_self h₀
    constructor <;> linarith
  let z : ℝ := (u - h) / (v * Real.sqrt τ)
  have hz_bound : 1 + |z| ≤ Kz * (1 + |u|) := by
    have habs_z : |z| ≤ (|u| + (|h₀| + 1)) / sMin := by
      dsimp [z]
      rw [abs_div, abs_of_pos (by positivity : 0 < v * Real.sqrt τ)]
      calc
        |u - h| / (v * Real.sqrt τ) ≤ |u - h| / sMin := by gcongr
        _ ≤ (|u| + |h|) / sMin := by
            gcongr
            exact abs_sub u h
        _ ≤ (|u| + (|h₀| + 1)) / sMin := by gcongr
    have h1 : 1 / sMin ≤ Kz := by
      have : 1 ≤ |h₀| + 1 := by linarith [abs_nonneg h₀]
      calc
        1 / sMin ≤ (|h₀| + 1) / sMin := by gcongr
        _ ≤ Kz := by
            dsimp [Kz]
            linarith
    calc
      1 + |z| ≤ 1 + (|u| + (|h₀| + 1)) / sMin := by linarith [habs_z]
      _ = Kz + (1 / sMin) * |u| := by
            dsimp [Kz]
            ring
      _ ≤ Kz + Kz * |u| := by gcongr
      _ = Kz * (1 + |u|) := by ring
  have hgauss_bound : Real.exp (-(z ^ 2 / 2)) ≤
      Real.exp ((|h₀| + 1) ^ 2 / (4 * v ^ 2 * τ₀)) * Real.exp (-c * u ^ 2) := by
    rw [← Real.exp_add]
    gcongr
    have hzsq : z ^ 2 = (u - h) ^ 2 / (v ^ 2 * τ) := by
      dsimp [z]
      rw [div_pow, mul_pow, Real.sq_sqrt hτpos.le]
    have hden : v ^ 2 * τ ≤ 2 * v ^ 2 * τ₀ := by
      have : τ ≤ 2 * τ₀ := hτ.2.le
      nlinarith [sq_nonneg v]
    have hnum : (1 / 2 : ℝ) * u ^ 2 - (|h₀| + 1) ^ 2 ≤ (u - h) ^ 2 := by
      have hsq1 : 0 ≤ (u - 2 * h) ^ 2 := sq_nonneg _
      have hsq2 : h ^ 2 ≤ (|h₀| + 1) ^ 2 := by
        rw [← sq_abs h]
        exact sq_le_sq' (by linarith [abs_nonneg h, abs_nonneg h₀]) hhabs
      nlinarith
    have hstep1 : (u - h) ^ 2 / (2 * (2 * v ^ 2 * τ₀)) ≤ (u - h) ^ 2 / (2 * (v ^ 2 * τ)) := by
      gcongr
    have hstep2 : ((1 / 2 : ℝ) * u ^ 2 - (|h₀| + 1) ^ 2) / (4 * v ^ 2 * τ₀) ≤
        (u - h) ^ 2 / (2 * (2 * v ^ 2 * τ₀)) := by
      rw [show (2 : ℝ) * (2 * v ^ 2 * τ₀) = 4 * v ^ 2 * τ₀ from by ring]
      gcongr
    have hlin : -(((1 / 2 : ℝ) * u ^ 2 - (|h₀| + 1) ^ 2) / (4 * v ^ 2 * τ₀)) =
        (|h₀| + 1) ^ 2 / (4 * v ^ 2 * τ₀) + -(1 / (8 * v ^ 2 * τ₀)) * u ^ 2 := by ring
    have hgoal : -(z ^ 2 / 2) ≤ (|h₀| + 1) ^ 2 / (4 * v ^ 2 * τ₀) + -c * u ^ 2 := by
      rw [hzsq, div_div, mul_comm (v ^ 2 * τ) 2]
      dsimp [c]
      linarith [hstep1, hstep2, hlin]
    exact hgoal
  rw [kernelMode_eq_stdNormal hv hτpos l u h, TauCeti.Probability.gaussianPDFReal_zero_one]
  change |(1 / (v * Real.sqrt τ) ^ (l + 1)) * He l z *
      ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(z ^ 2 / 2)))| ≤
    C * (1 + |u|) ^ l * Real.exp (-c * u ^ 2)
  rw [abs_mul, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / (v * Real.sqrt τ) ^ (l + 1)),
    abs_of_pos (by positivity : 0 < (Real.sqrt (2 * π))⁻¹),
    abs_of_pos (Real.exp_pos _)]
  have hscale : 1 / (v * Real.sqrt τ) ^ (l + 1) ≤ 1 / sMin ^ (l + 1) := by
    gcongr
  have hHe : |He l z| ≤ A * (Kz * (1 + |u|)) ^ l := by
    calc
      |He l z| ≤ A * (1 + |z|) ^ l := abs_He_le l z
      _ ≤ A * (Kz * (1 + |u|)) ^ l := by gcongr
  calc
    (1 / (v * Real.sqrt τ) ^ (l + 1)) * |He l z| *
        ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(z ^ 2 / 2)))
        ≤ (1 / sMin ^ (l + 1)) * (A * (Kz * (1 + |u|)) ^ l) *
            ((Real.sqrt (2 * π))⁻¹ *
              (Real.exp ((|h₀| + 1) ^ 2 / (4 * v ^ 2 * τ₀)) * Real.exp (-c * u ^ 2))) := by
          gcongr
    _ = C * (1 + |u|) ^ l * Real.exp (-c * u ^ 2) := by
          rw [mul_pow Kz (1 + |u|) l]
          dsimp [C]
          ring

end Papers.arxiv_2609_36447
