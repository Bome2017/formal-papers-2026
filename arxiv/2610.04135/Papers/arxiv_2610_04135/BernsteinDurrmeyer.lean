module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JungHo Lee, Edward H. Kennedy, "Minimax
   Rates for Learning Smooth Populations of Parameters", arXiv:2610.04135,
   https://arxiv.org/abs/2610.04135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Analysis.Polynomial.Bernstein

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Bernstein–Durrmeyer Operator, Derriennic's Eigenbasis Theorem, and Discrete Hahn Polynomials

Develops the Bernstein–Durrmeyer approximation operator on $L^1([0, 1])$ and its dual discrete
binomial-mixture operator, establishes $L^2([0, 1])$ self-adjointness and explicit spectral theory
via Derriennic's eigenbasis theorem (Derriennic 1981, Theorem III.3), and constructs the singular
system pairing the shifted orthonormal Legendre polynomials on $[0, 1]$ with the discrete Hahn
(Gram) orthogonal polynomials on $\{0, \dots, t\}$.

## Main declarations

* `binomialMixtureOp`, `binomialMixtureOp_def`, `binomialMixtureOp_of_lt`, `binomialMixtureOp_one`,
  `binomialMixtureOp_const`, `binomialMixtureOp_add`, `binomialMixtureOp_smul`,
  `binomialMixtureOp_mono`, `abs_binomialMixtureOp_le_of_bounded`,
  `binomialMixtureOp_eq_zero_of_orthogonal`
* `discreteInner`, `discreteInner_def`, `discreteNorm`, `discreteNorm_def`, `discreteInner_comm`,
  `discreteInner_nonneg_self`, `discreteNorm_nonneg`, `discreteInner_add_left`,
  `discreteInner_add_right`, `discreteInner_smul_left`, `discreteInner_smul_right`
* `bernsteinDurrmeyerPoly`, `bernsteinDurrmeyerPoly_def`, `bernsteinDurrmeyerOp`,
  `bernsteinDurrmeyerOp_def`, `bernsteinDurrmeyerOp_apply`, `degree_bernsteinDurrmeyerPoly_le`,
  `continuous_bernsteinDurrmeyerOp`, `bernsteinDurrmeyerPoly_add`, `bernsteinDurrmeyerOp_add`,
  `bernsteinDurrmeyerPoly_smul`, `bernsteinDurrmeyerOp_smul`, `bernsteinDurrmeyerPoly_const`,
  `bernsteinDurrmeyerOp_const`, `integral_mul_bernsteinDurrmeyerOp`,
  `integral_mul_bernsteinDurrmeyerOp_eq_discreteInner`, `bernsteinDurrmeyerOp_selfAdjoint`
* `bernsteinDurrmeyerEigenval`, `bernsteinDurrmeyerEigenval_def`,
  `bernsteinDurrmeyerEigenval_zero`, `bernsteinDurrmeyerEigenval_succ`,
  `bernsteinDurrmeyerEigenval_eq_zero_of_lt`, `bernsteinDurrmeyerEigenval_pos`,
  `bernsteinDurrmeyerEigenval_eq_zero_iff`, `bernsteinDurrmeyerEigenval_nonneg`,
  `bernsteinDurrmeyerEigenval_le_one`, `bernsteinDurrmeyerEigenval_antitone`,
  `bernsteinDurrmeyerEigenval_mono_left`, `bernsteinDurrmeyerEigenval_eq_factorial`
* `binomialMixtureOp_pow`, `sum_descPochhammer_smul_bernsteinPolynomial`,
  `bernsteinDurrmeyerPoly_pow`, `degree_bernsteinDurrmeyerPoly_pow_le`,
  `degree_bernsteinDurrmeyerPoly_eval_le`, `degree_bernsteinDurrmeyerPoly_eval_lt`,
  `coeff_bernsteinDurrmeyerPoly_pow`, `bernsteinDurrmeyerOp_shiftedLegendreOrthonormal`
* `hahnPolynomial`, `hahnPolynomial_def`, `hahnPolynomial_of_lt`, `hahnPolynomial_of_gt`,
  `discreteInner_hahnPolynomial`, `discreteNorm_hahnPolynomial`,
  `sum_bernsteinPolynomial_mul_hahnPolynomial`, `mul_binomialMixtureOp_shiftedLegendreOrthonormal`,
  `bernsteinDurrmeyerEigenval_two_one`, `hahnPolynomial_zero_two`,
  `bernsteinDurrmeyerEigenval_two_three`

## Source correspondence

* `main.tex` (`arXiv:2610.04135`):
  - `\label{sec:shared_framework}`:
    `binomialMixtureOp`, `discreteInner`, `discreteNorm`, `bernsteinDurrmeyerPoly`,
    `bernsteinDurrmeyerOp`, `integral_mul_bernsteinDurrmeyerOp`, `bernsteinDurrmeyerOp_selfAdjoint`.
  - `\label{lem:bernstein_durrmeyer_eigen}` (Theorem III.3 of Derriennic 1981):
    `bernsteinDurrmeyerEigenval`, `binomialMixtureOp_pow`,
    `sum_descPochhammer_smul_bernsteinPolynomial`, `bernsteinDurrmeyerPoly_pow`,
    `coeff_bernsteinDurrmeyerPoly_pow`, `bernsteinDurrmeyerOp_shiftedLegendreOrthonormal`.
  - `\label{sec:proposed_estimator}`, `\label{prop:singular_system}`: `hahnPolynomial`,
    `discreteInner_hahnPolynomial`, `discreteNorm_hahnPolynomial`,
    `sum_bernsteinPolynomial_mul_hahnPolynomial`,
    `mul_binomialMixtureOp_shiftedLegendreOrthonormal`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial ProbabilityTheory Set
open scoped Nat

namespace Papers.arxiv_2610_04135

/-! ### Section 1: Binomial Mixture Operator and Discrete Inner Product -/

section BinomialMixture

/-- Binomial mixture operator sending $f : \mathbb{R} \to \mathbb{R}$ to the discrete sequence
$x \mapsto \int_0^1 b_{t, x}(q)\, f(q)\,\mathrm{d}q$. -/
def binomialMixtureOp (t : ℕ) (f : ℝ → ℝ) (x : ℕ) : ℝ :=
  ∫ q in (0 : ℝ)..1, (bernsteinPolynomial ℝ t x).eval q * f q
/-- Definitional unfolding of `binomialMixtureOp`. -/
lemma binomialMixtureOp_def (t : ℕ) (f : ℝ → ℝ) (x : ℕ) :
    binomialMixtureOp t f x = ∫ q in (0 : ℝ)..1, (bernsteinPolynomial ℝ t x).eval q * f q := rfl
/-- Out-of-range vanishing of `binomialMixtureOp` when $t < x$. -/
@[simp, grind =]
theorem binomialMixtureOp_of_lt {t x : ℕ} (h : t < x) (f : ℝ → ℝ) :
    binomialMixtureOp t f x = 0 := by
  simp [binomialMixtureOp_def, bernsteinPolynomial.eq_zero_of_lt ℝ h]
/-- Unit-constant evaluation `binomialMixtureOp t (fun _ ↦ 1) x = 1 / (t + 1)` for `x ≤ t`. -/
theorem binomialMixtureOp_one {t x : ℕ} (hx : x ≤ t) :
    binomialMixtureOp t (fun _ ↦ (1 : ℝ)) x = 1 / ((t : ℝ) + 1) := by
  simp [binomialMixtureOp_def, integral_eval_bernsteinPolynomial t x hx]
/-- Constant evaluation `binomialMixtureOp t (fun _ ↦ c) x = c / (t + 1)` for `x ≤ t`. -/
theorem binomialMixtureOp_const {t x : ℕ} (hx : x ≤ t) (c : ℝ) :
    binomialMixtureOp t (fun _ ↦ c) x = c / ((t : ℝ) + 1) := by
  simp_rw [binomialMixtureOp_def, mul_comm ((bernsteinPolynomial ℝ t x).eval _) c,
    intervalIntegral.integral_const_mul, integral_eval_bernsteinPolynomial t x hx, mul_one_div]
/-- Additivity of `binomialMixtureOp` for interval-integrable functions on $[0, 1]$. -/
theorem binomialMixtureOp_add (t x : ℕ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) :
    binomialMixtureOp t (f + g) x = binomialMixtureOp t f x + binomialMixtureOp t g x := by
  have hc : ContinuousOn (fun q : ℝ ↦ (bernsteinPolynomial ℝ t x).eval q) (Set.uIcc 0 1) :=
    (bernsteinPolynomial ℝ t x).continuous.continuousOn
  rw [binomialMixtureOp_def, binomialMixtureOp_def, binomialMixtureOp_def,
    show (fun q ↦ (bernsteinPolynomial ℝ t x).eval q * (f + g) q) = fun q ↦
      (bernsteinPolynomial ℝ t x).eval q * f q + (bernsteinPolynomial ℝ t x).eval q * g q by
      ext q; simp [mul_add],
    intervalIntegral.integral_add (hf.continuousOn_mul hc) (hg.continuousOn_mul hc)]
/-- Scalar homogeneity of `binomialMixtureOp`. -/
theorem binomialMixtureOp_smul (t x : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    binomialMixtureOp t (c • f) x = c * binomialMixtureOp t f x := by
  rw [binomialMixtureOp_def, binomialMixtureOp_def,
    show (fun q ↦ (bernsteinPolynomial ℝ t x).eval q * (c • f) q) =
      fun q ↦ c * ((bernsteinPolynomial ℝ t x).eval q * f q) by
      ext q; simp only [Pi.smul_apply, smul_eq_mul]; ring,
    intervalIntegral.integral_const_mul]
/-- Order monotonicity of `binomialMixtureOp` on $[0, 1]$. -/
theorem binomialMixtureOp_mono (t x : ℕ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hfg : ∀ q ∈ Set.Icc (0 : ℝ) 1, f q ≤ g q) :
    binomialMixtureOp t f x ≤ binomialMixtureOp t g x := by
  have hc : ContinuousOn (fun q : ℝ ↦ (bernsteinPolynomial ℝ t x).eval q) (Set.uIcc 0 1) :=
    (bernsteinPolynomial ℝ t x).continuous.continuousOn
  refine intervalIntegral.integral_mono_on zero_le_one (hf.continuousOn_mul hc)
    (hg.continuousOn_mul hc) fun q hq ↦ ?_
  exact mul_le_mul_of_nonneg_left (hfg q hq) (bernsteinPolynomial_eval_nonneg hq.1 hq.2)
/-- Uniform $L^\infty([0, 1])$ bound `|binomialMixtureOp t f x| ≤ M / (t + 1)`. -/
theorem abs_binomialMixtureOp_le_of_bounded (t x : ℕ) {f : ℝ → ℝ} {M : ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hM : ∀ q ∈ Set.Icc (0 : ℝ) 1, |f q| ≤ M) :
    |binomialMixtureOp t f x| ≤ M / ((t : ℝ) + 1) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  by_cases hxt : x ≤ t
  · have hc : ContinuousOn (fun q : ℝ ↦ (bernsteinPolynomial ℝ t x).eval q) (Set.uIcc 0 1) :=
      (bernsteinPolynomial ℝ t x).continuous.continuousOn
    calc
      |binomialMixtureOp t f x|
          ≤ ∫ q in (0 : ℝ)..1, |(bernsteinPolynomial ℝ t x).eval q * f q| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ q in (0 : ℝ)..1, (bernsteinPolynomial ℝ t x).eval q * M := by
          refine intervalIntegral.integral_mono_on zero_le_one (hf.continuousOn_mul hc).abs
            (((bernsteinPolynomial ℝ t x).continuous.mul continuous_const).intervalIntegrable 0 1)
            fun q hq ↦ ?_
          rw [abs_mul, abs_of_nonneg (bernsteinPolynomial_eval_nonneg hq.1 hq.2)]
          exact mul_le_mul_of_nonneg_left (hM q hq) (bernsteinPolynomial_eval_nonneg hq.1 hq.2)
      _ = M / ((t : ℝ) + 1) := by
          simpa [binomialMixtureOp_def] using (binomialMixtureOp_const hxt M)
  · rw [binomialMixtureOp_of_lt (Nat.lt_of_not_ge hxt), abs_zero]; positivity

private lemma degree_C_mul_le' (c : ℝ) (p : ℝ[X]) : (C c * p).degree ≤ p.degree :=
  (degree_mul_le _ _).trans ((add_le_add degree_C_le le_rfl).trans_eq (zero_add _))

private lemma degree_bernsteinPolynomial_le_nat (t x : ℕ) :
    (bernsteinPolynomial ℝ t x).degree ≤ (t : WithBot ℕ) := by
  by_cases hxt : x ≤ t
  · rw [bernsteinPolynomial]
    have h1 : ((t.choose x : ℝ[X]) * X ^ x).degree ≤ (x : WithBot ℕ) :=
      (degree_mul_le _ _).trans ((add_le_add (degree_natCast_le _) (degree_X_pow_le x)).trans
        (by simp))
    have hsub : (1 - X : ℝ[X]).degree ≤ 1 := (degree_sub_le 1 X).trans (by simp)
    have h2 : ((1 - X : ℝ[X]) ^ (t - x)).degree ≤ ((t - x : ℕ) : WithBot ℕ) := by
      simpa using (degree_pow_le _ (t - x)).trans (nsmul_le_nsmul_right hsub (t - x))
    refine (degree_mul_le _ _).trans ((add_le_add h1 h2).trans ?_)
    exact_mod_cast (Nat.add_sub_of_le hxt).le
  · rw [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_of_not_ge hxt), degree_zero]; exact bot_le

/-- Orthogonality vanishing of `binomialMixtureOp t f x` when `f` is orthogonal to degree `≤ t`. -/
theorem binomialMixtureOp_eq_zero_of_orthogonal {t x : ℕ} {f : ℝ → ℝ}
    (horth : ∀ p : ℝ[X], p.degree ≤ (t : WithBot ℕ) →
      ∫ q in (0 : ℝ)..1, p.eval q * f q = 0) :
    binomialMixtureOp t f x = 0 :=
  horth (bernsteinPolynomial ℝ t x) (degree_bernsteinPolynomial_le_nat t x)

/-- Normalized discrete uniform inner product on $\{0, \dots, t\}$:
$\langle F, G \rangle_t = \frac{1}{t + 1} \sum_{x=0}^t F(x) G(x)$. -/
def discreteInner (t : ℕ) (f g : ℕ → ℝ) : ℝ :=
  ((t : ℝ) + 1)⁻¹ * ∑ x ∈ Finset.range (t + 1), f x * g x
/-- Definitional unfolding of `discreteInner`. -/
lemma discreteInner_def (t : ℕ) (f g : ℕ → ℝ) :
    discreteInner t f g = ((t : ℝ) + 1)⁻¹ * ∑ x ∈ Finset.range (t + 1), f x * g x := rfl
/-- Discrete Euclidean norm associated to `discreteInner`. -/
def discreteNorm (t : ℕ) (f : ℕ → ℝ) : ℝ := Real.sqrt (discreteInner t f f)
/-- Definitional unfolding of `discreteNorm`. -/
lemma discreteNorm_def (t : ℕ) (f : ℕ → ℝ) :
    discreteNorm t f = Real.sqrt (discreteInner t f f) := rfl
/-- Symmetry of `discreteInner`. -/
theorem discreteInner_comm (t : ℕ) (f g : ℕ → ℝ) :
    discreteInner t f g = discreteInner t g f := by
  simp only [discreteInner_def]; congr 1; exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
/-- Nonnegativity of the discrete self-inner product `discreteInner t f f`. -/
theorem discreteInner_nonneg_self (t : ℕ) (f : ℕ → ℝ) : 0 ≤ discreteInner t f f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ mul_self_nonneg (f x))
/-- Nonnegativity of `discreteNorm`. -/
theorem discreteNorm_nonneg (t : ℕ) (f : ℕ → ℝ) : 0 ≤ discreteNorm t f := Real.sqrt_nonneg _
/-- Left additivity of `discreteInner`. -/
theorem discreteInner_add_left (t : ℕ) (f g h : ℕ → ℝ) :
    discreteInner t (f + g) h = discreteInner t f h + discreteInner t g h := by
  simp only [discreteInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
/-- Right additivity of `discreteInner`. -/
theorem discreteInner_add_right (t : ℕ) (f g h : ℕ → ℝ) :
    discreteInner t f (g + h) = discreteInner t f g + discreteInner t f h := by
  rw [discreteInner_comm, discreteInner_add_left, discreteInner_comm t g, discreteInner_comm t h]
/-- Left scalar homogeneity of `discreteInner`. -/
theorem discreteInner_smul_left (t : ℕ) (c : ℝ) (f g : ℕ → ℝ) :
    discreteInner t (c • f) g = c * discreteInner t f g := by
  simp only [discreteInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring
/-- Right scalar homogeneity of `discreteInner`. -/
theorem discreteInner_smul_right (t : ℕ) (c : ℝ) (f g : ℕ → ℝ) :
    discreteInner t f (c • g) = c * discreteInner t f g := by
  rw [discreteInner_comm, discreteInner_smul_left, discreteInner_comm]

end BinomialMixture

/-! ### Section 2: Bernstein–Durrmeyer Operator -/

section BernsteinDurrmeyerOperator

/-- Polynomial-ring Bernstein–Durrmeyer operator of degree at most $t$:
$M_t f = (t + 1) \sum_{x=0}^t \left(\int_0^1 b_{t, x}(q)\, f(q)\,\mathrm{d}q\right) b_{t, x}(X)$. -/
def bernsteinDurrmeyerPoly (t : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  ((t : ℝ) + 1) • ∑ x ∈ Finset.range (t + 1),
    C (binomialMixtureOp t f x) * bernsteinPolynomial ℝ t x
/-- Real-valued Bernstein–Durrmeyer operator $M_t f(q) = (M_t f).\mathrm{eval}\,q$. -/
def bernsteinDurrmeyerOp (t : ℕ) (f : ℝ → ℝ) (q : ℝ) : ℝ :=
  (bernsteinDurrmeyerPoly t f).eval q
/-- Definitional unfolding of `bernsteinDurrmeyerPoly`. -/
lemma bernsteinDurrmeyerPoly_def (t : ℕ) (f : ℝ → ℝ) :
    bernsteinDurrmeyerPoly t f = ((t : ℝ) + 1) • ∑ x ∈ Finset.range (t + 1),
      C (binomialMixtureOp t f x) * bernsteinPolynomial ℝ t x := rfl
/-- Definitional unfolding of `bernsteinDurrmeyerOp`. -/
lemma bernsteinDurrmeyerOp_def (t : ℕ) (f : ℝ → ℝ) (q : ℝ) :
    bernsteinDurrmeyerOp t f q = (bernsteinDurrmeyerPoly t f).eval q := rfl
/-- Pointwise expansion of `bernsteinDurrmeyerOp t f q`. -/
theorem bernsteinDurrmeyerOp_apply (t : ℕ) (f : ℝ → ℝ) (q : ℝ) :
    bernsteinDurrmeyerOp t f q = ((t : ℝ) + 1) * ∑ x ∈ Finset.range (t + 1),
      binomialMixtureOp t f x * (bernsteinPolynomial ℝ t x).eval q := by
  simp [bernsteinDurrmeyerOp_def, bernsteinDurrmeyerPoly_def, eval_finsetSum, smul_eq_mul]
/-- Degree bound `(bernsteinDurrmeyerPoly t f).degree ≤ t` in `WithBot ℕ`. -/
theorem degree_bernsteinDurrmeyerPoly_le (t : ℕ) (f : ℝ → ℝ) :
    (bernsteinDurrmeyerPoly t f).degree ≤ (t : WithBot ℕ) := by
  rw [bernsteinDurrmeyerPoly_def]
  refine (degree_smul_le _ _).trans ((degree_sum_le _ _).trans (Finset.sup_le fun x _ ↦ ?_))
  exact (degree_C_mul_le' _ _).trans (degree_bernsteinPolynomial_le_nat t x)
/-- Continuity of `bernsteinDurrmeyerOp t f` everywhere on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_bernsteinDurrmeyerOp (t : ℕ) (f : ℝ → ℝ) :
    Continuous (bernsteinDurrmeyerOp t f) := by
  change Continuous (fun q ↦ (bernsteinDurrmeyerPoly t f).eval q)
  exact (bernsteinDurrmeyerPoly t f).continuous
/-- Polynomial-level additivity of `bernsteinDurrmeyerPoly`. -/
theorem bernsteinDurrmeyerPoly_add (t : ℕ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) :
    bernsteinDurrmeyerPoly t (f + g) =
      bernsteinDurrmeyerPoly t f + bernsteinDurrmeyerPoly t g := by
  simp only [bernsteinDurrmeyerPoly_def, ← smul_add, ← Finset.sum_add_distrib]
  refine congr_arg (((t : ℝ) + 1) • ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [binomialMixtureOp_add t x hf hg, map_add, add_mul]
/-- Additivity of `bernsteinDurrmeyerOp` for interval-integrable functions. -/
theorem bernsteinDurrmeyerOp_add (t : ℕ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) (q : ℝ) :
    bernsteinDurrmeyerOp t (f + g) q =
      bernsteinDurrmeyerOp t f q + bernsteinDurrmeyerOp t g q := by
  rw [bernsteinDurrmeyerOp_def, bernsteinDurrmeyerOp_def, bernsteinDurrmeyerOp_def,
    bernsteinDurrmeyerPoly_add t hf hg, eval_add]
/-- Polynomial-level scalar homogeneity of `bernsteinDurrmeyerPoly`. -/
theorem bernsteinDurrmeyerPoly_smul (t : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    bernsteinDurrmeyerPoly t (c • f) = c • bernsteinDurrmeyerPoly t f := by
  simp only [bernsteinDurrmeyerPoly_def]
  rw [smul_comm c ((t : ℝ) + 1)]; congr 1; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [binomialMixtureOp_smul, map_mul, mul_assoc, ← smul_eq_C_mul]
/-- Scalar homogeneity of `bernsteinDurrmeyerOp`. -/
theorem bernsteinDurrmeyerOp_smul (t : ℕ) (c : ℝ) (f : ℝ → ℝ) (q : ℝ) :
    bernsteinDurrmeyerOp t (c • f) q = c * bernsteinDurrmeyerOp t f q := by
  rw [bernsteinDurrmeyerOp_def, bernsteinDurrmeyerOp_def, bernsteinDurrmeyerPoly_smul, eval_smul,
    smul_eq_mul]
/-- Constant-polynomial reproduction of `bernsteinDurrmeyerPoly`. -/
@[simp]
theorem bernsteinDurrmeyerPoly_const (t : ℕ) (c : ℝ) :
    bernsteinDurrmeyerPoly t (fun _ ↦ c) = C c := by
  have ht1 : ((t : ℝ) + 1) ≠ 0 := by positivity
  have hsum : ∑ x ∈ Finset.range (t + 1),
      C (binomialMixtureOp t (fun _ ↦ c) x) * bernsteinPolynomial ℝ t x =
      C (c / ((t : ℝ) + 1)) * ∑ x ∈ Finset.range (t + 1), bernsteinPolynomial ℝ t x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [binomialMixtureOp_const (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) c]
  rw [bernsteinDurrmeyerPoly_def, hsum, bernsteinPolynomial.sum, mul_one, smul_eq_C_mul, ← C_mul,
    mul_div_cancel₀ _ ht1]
/-- Constant-function reproduction `bernsteinDurrmeyerOp t (fun _ ↦ c) q = c`. -/
@[simp]
theorem bernsteinDurrmeyerOp_const (t : ℕ) (c q : ℝ) :
    bernsteinDurrmeyerOp t (fun _ ↦ c) q = c := by
  rw [bernsteinDurrmeyerOp_def, bernsteinDurrmeyerPoly_const, eval_C]
/-- Pairing identity for `bernsteinDurrmeyerOp` against interval-integrable `g` on `[0, 1]`. -/
theorem integral_mul_bernsteinDurrmeyerOp (t : ℕ) (f : ℝ → ℝ) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) :
    ∫ q in (0 : ℝ)..1, g q * bernsteinDurrmeyerOp t f q =
      ((t : ℝ) + 1) * ∑ x ∈ Finset.range (t + 1),
        binomialMixtureOp t f x * binomialMixtureOp t g x := by
  have hint : ∀ x ∈ Finset.range (t + 1), IntervalIntegrable
      (fun q : ℝ ↦ ((t : ℝ) + 1) * binomialMixtureOp t f x *
        ((bernsteinPolynomial ℝ t x).eval q * g q)) volume 0 1 := fun x _ ↦
    (hg.continuousOn_mul (bernsteinPolynomial ℝ t x).continuous.continuousOn).const_mul _
  have hfun : (fun q : ℝ ↦ g q * bernsteinDurrmeyerOp t f q) = fun q : ℝ ↦
      ∑ x ∈ Finset.range (t + 1),
        ((t : ℝ) + 1) * binomialMixtureOp t f x * ((bernsteinPolynomial ℝ t x).eval q * g q) := by
    ext q; rw [bernsteinDurrmeyerOp_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hfun, intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, ← binomialMixtureOp_def]; ring
/-- Discrete inner-product form of `integral_mul_bernsteinDurrmeyerOp`. -/
theorem integral_mul_bernsteinDurrmeyerOp_eq_discreteInner (t : ℕ) (f : ℝ → ℝ) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) :
    ∫ q in (0 : ℝ)..1, g q * bernsteinDurrmeyerOp t f q =
      ((t : ℝ) + 1) ^ 2 * discreteInner t (binomialMixtureOp t f) (binomialMixtureOp t g) := by
  have ht1 : ((t : ℝ) + 1) ≠ 0 := by positivity
  rw [integral_mul_bernsteinDurrmeyerOp t f hg, discreteInner_def]; field_simp [ht1]
/-- $L^2([0, 1])$ **self-adjointness** of `bernsteinDurrmeyerOp t`. -/
theorem bernsteinDurrmeyerOp_selfAdjoint (t : ℕ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) :
    ∫ q in (0 : ℝ)..1, f q * bernsteinDurrmeyerOp t g q =
      ∫ q in (0 : ℝ)..1, g q * bernsteinDurrmeyerOp t f q := by
  rw [integral_mul_bernsteinDurrmeyerOp t g hf, integral_mul_bernsteinDurrmeyerOp t f hg]
  congr 1; exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

end BernsteinDurrmeyerOperator

/-! ### Section 3: Bernstein–Durrmeyer Eigenvalues -/

section Eigenvalues

/-- Eigenvalue $\lambda_{t, k} = \prod_{j=0}^{k-1} \frac{t - j}{t + j + 2}$ of the degree-$t$
Bernstein–Durrmeyer operator on the $k$-th shifted Legendre polynomial. -/
def bernsteinDurrmeyerEigenval (t k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, ((t : ℝ) - j) / ((t : ℝ) + j + 2)
/-- Definitional unfolding of `bernsteinDurrmeyerEigenval`. -/
lemma bernsteinDurrmeyerEigenval_def (t k : ℕ) :
    bernsteinDurrmeyerEigenval t k = ∏ j ∈ Finset.range k, ((t : ℝ) - j) / ((t : ℝ) + j + 2) :=
  rfl
/-- Constant-mode eigenvalue `bernsteinDurrmeyerEigenval t 0 = 1`. -/
@[simp, grind =]
theorem bernsteinDurrmeyerEigenval_zero (t : ℕ) : bernsteinDurrmeyerEigenval t 0 = 1 := by
  simp [bernsteinDurrmeyerEigenval_def]
/-- Step recurrence for `bernsteinDurrmeyerEigenval t (k + 1)`. -/
theorem bernsteinDurrmeyerEigenval_succ (t k : ℕ) :
    bernsteinDurrmeyerEigenval t (k + 1) =
      bernsteinDurrmeyerEigenval t k * (((t : ℝ) - k) / ((t : ℝ) + k + 2)) := by
  rw [bernsteinDurrmeyerEigenval_def, bernsteinDurrmeyerEigenval_def, Finset.prod_range_succ]
/-- Vanishing of `bernsteinDurrmeyerEigenval t k` for modes `k > t`. -/
@[simp, grind =]
theorem bernsteinDurrmeyerEigenval_eq_zero_of_lt {t k : ℕ} (h : t < k) :
    bernsteinDurrmeyerEigenval t k = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr h) (by simp)
/-- Strict positivity of `bernsteinDurrmeyerEigenval t k` for `k ≤ t`. -/
theorem bernsteinDurrmeyerEigenval_pos {t k : ℕ} (hk : k ≤ t) :
    0 < bernsteinDurrmeyerEigenval t k :=
  Finset.prod_pos fun j hj ↦ div_pos
    (sub_pos.mpr (Nat.cast_lt.mpr ((Finset.mem_range.mp hj).trans_le hk))) (by positivity)
/-- Characterization of vanishing eigenvalues: `bernsteinDurrmeyerEigenval t k = 0 ↔ t < k`. -/
theorem bernsteinDurrmeyerEigenval_eq_zero_iff (t k : ℕ) :
    bernsteinDurrmeyerEigenval t k = 0 ↔ t < k :=
  ⟨fun h0 ↦ not_le.mp fun hle ↦ (bernsteinDurrmeyerEigenval_pos hle).ne' h0,
    fun hlt ↦ bernsteinDurrmeyerEigenval_eq_zero_of_lt hlt⟩
/-- Nonnegativity of `bernsteinDurrmeyerEigenval t k` for all `t, k : ℕ`. -/
theorem bernsteinDurrmeyerEigenval_nonneg (t k : ℕ) : 0 ≤ bernsteinDurrmeyerEigenval t k := by
  rcases le_or_gt k t with hk | hk
  · exact (bernsteinDurrmeyerEigenval_pos hk).le
  · rw [bernsteinDurrmeyerEigenval_eq_zero_of_lt hk]
/-- Upper bound `bernsteinDurrmeyerEigenval t k ≤ 1` for all `t, k : ℕ`. -/
theorem bernsteinDurrmeyerEigenval_le_one (t k : ℕ) : bernsteinDurrmeyerEigenval t k ≤ 1 := by
  rcases le_or_gt k t with hk | hk
  · refine Finset.prod_le_one₀ (fun j hj ↦ div_nonneg (sub_nonneg.mpr
      (Nat.cast_le.mpr ((Finset.mem_range.mp hj).le.trans hk))) (by positivity))
      fun j _ ↦ (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  · rw [bernsteinDurrmeyerEigenval_eq_zero_of_lt hk]; exact zero_le_one
/-- Spectral decay: `k ↦ bernsteinDurrmeyerEigenval t k` is antitone on `ℕ`. -/
theorem bernsteinDurrmeyerEigenval_antitone (t : ℕ) : Antitone (bernsteinDurrmeyerEigenval t) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases le_or_gt t k with htk | hkt
  · rw [bernsteinDurrmeyerEigenval_eq_zero_of_lt (Nat.lt_succ_of_le htk)]
    exact bernsteinDurrmeyerEigenval_nonneg t k
  · rw [bernsteinDurrmeyerEigenval_succ]
    exact mul_le_of_le_one_right (bernsteinDurrmeyerEigenval_nonneg t k)
      ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
/-- Monotonicity in degree: `t₁ ≤ t₂ → bernsteinDurrmeyerEigenval t₁ k ≤ ... t₂ k`. -/
theorem bernsteinDurrmeyerEigenval_mono_left {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (k : ℕ) :
    bernsteinDurrmeyerEigenval t₁ k ≤ bernsteinDurrmeyerEigenval t₂ k := by
  rcases lt_or_ge t₁ k with hlt | hle
  · rw [bernsteinDurrmeyerEigenval_eq_zero_of_lt hlt]; exact bernsteinDurrmeyerEigenval_nonneg t₂ k
  · refine Finset.prod_le_prod₀ (fun j hj ↦ div_nonneg (sub_nonneg.mpr
      (Nat.cast_le.mpr ((Finset.mem_range.mp hj).le.trans hle))) (by positivity)) fun j _ ↦ ?_
    have ht' : (t₁ : ℝ) ≤ t₂ := Nat.cast_le.mpr ht
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
/-- Closed-form factorial ratio for `bernsteinDurrmeyerEigenval t k` when `k ≤ t`:
$\lambda_{t, k} = \frac{t!\,(t + 1)!}{(t - k)!\,(t + k + 1)!}$. -/
theorem bernsteinDurrmeyerEigenval_eq_factorial {t k : ℕ} (hk : k ≤ t) :
    bernsteinDurrmeyerEigenval t k =
      ((t ! * (t + 1)! : ℕ) : ℝ) / ((t - k)! * (t + k + 1)! : ℕ) := by
  induction k with
  | zero =>
    have hden : ((t ! * (t + 1)! : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos t.factorial_pos (t + 1).factorial_pos).ne'
    rw [bernsteinDurrmeyerEigenval_zero, Nat.sub_zero, Nat.add_zero]
    exact (div_self hden).symm
  | succ k ih =>
    rw [bernsteinDurrmeyerEigenval_succ, ih (Nat.le_of_succ_le hk)]
    have hf1 : ((t - k)! : ℝ) = ((t : ℝ) - k) * ((t - (k + 1))! : ℝ) := by
      rw [show t - k = (t - (k + 1)) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, Nat.cast_sub hk]; push_cast; ring
    have hf2 : ((t + (k + 1) + 1)! : ℝ) = ((t : ℝ) + k + 2) * ((t + k + 1)! : ℝ) := by
      rw [show t + (k + 1) + 1 = (t + k + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      push_cast; ring
    have hne1 : (t : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : t ≠ k))
    have hne2 : (t : ℝ) + k + 2 ≠ 0 := by positivity
    have hne3 : ((t - (k + 1))! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    have hne4 : ((t + k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    push_cast; rw [hf1, hf2]; field_simp [hne1, hne2, hne3, hne4]

end Eigenvalues

/-! ### Section 4: Derriennic's Eigenbasis Theorem -/

section DerriennicTheorem

/-- Exact monomial moment of the binomial mixture operator: for `x ≤ t`,
$\int_0^1 b_{t, x}(q)\, q^m\,\mathrm{d}q = \frac{t!\,(x + m)!}{x!\,(t + m + 1)!}$. -/
theorem binomialMixtureOp_pow {t x : ℕ} (hx : x ≤ t) (m : ℕ) :
    binomialMixtureOp t (fun q ↦ q ^ m) x =
      ((t ! * (x + m)! : ℕ) : ℝ) / ((x ! * (t + m + 1)! : ℕ) : ℝ) := by
  have hint : ∫ q in (0 : ℝ)..1, (bernsteinPolynomial ℝ t x).eval q * q ^ m =
      ∫ q in (0 : ℝ)..1, q ^ (m : ℝ) * (1 - q) ^ (0 : ℝ) * (bernsteinPolynomial ℝ t x).eval q := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun q _ ↦ by
      rw [Real.rpow_natCast, Real.rpow_zero, mul_one, mul_comm]
  rw [binomialMixtureOp_def, hint,
    integral_rpow_mul_one_sub_rpow_mul_eval_bernsteinPolynomial_eq_gamma hx
      (by linarith) (by linarith)]
  rw [show (x : ℝ) + (m : ℝ) + 1 = ((x + m : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, add_zero, Real.Gamma_nat_eq_factorial,
    show (t : ℝ) + (m : ℝ) + 0 + 2 = ((t + m + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial]
  have hch : (t.choose x : ℝ) * (x ! : ℝ) * ((t - x)! : ℝ) = (t ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hx
  have hne1 : (x ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos x).ne'
  have hne2 : ((t - x)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hne3 : ((t + m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  push_cast; rw [← hch]; field_simp [hne1, hne2, hne3]

/-- Falling-factorial Bernstein identity:
$\sum_{x=0}^t (x)^{\underline{j}} b_{t, x}(X) = (t)^{\underline{j}} X^j$. -/
theorem sum_descPochhammer_smul_bernsteinPolynomial (t j : ℕ) :
    ∑ x ∈ Finset.range (t + 1),
        (descPochhammer ℝ j).eval (x : ℝ) • bernsteinPolynomial ℝ t x =
      (descPochhammer ℝ j).eval (t : ℝ) • X ^ j := by
  rcases lt_or_ge t j with htj | hjt
  · rw [descPochhammer_eval_natCast_of_lt htj, zero_smul]
    exact Finset.sum_eq_zero fun x hx ↦ by
      rw [descPochhammer_eval_natCast_of_lt ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)).trans_lt
        htj), zero_smul]
  · have hsplit : ∑ x ∈ Finset.range (t + 1),
        (descPochhammer ℝ j).eval (x : ℝ) • bernsteinPolynomial ℝ t x =
        ∑ y ∈ Finset.range (t - j + 1),
          (descPochhammer ℝ j).eval ((y + j : ℕ) : ℝ) • bernsteinPolynomial ℝ t (y + j) := by
      rw [show t + 1 = j + (t - j + 1) by omega, Finset.sum_range_add, Finset.sum_eq_zero
        fun x hx ↦ by rw [descPochhammer_eval_natCast_of_lt (Finset.mem_range.mp hx), zero_smul],
        zero_add]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [add_comm y j]
    have hterm : ∀ y ∈ Finset.range (t - j + 1),
        (descPochhammer ℝ j).eval ((y + j : ℕ) : ℝ) • bernsteinPolynomial ℝ t (y + j) =
          ((descPochhammer ℝ j).eval (t : ℝ) • X ^ j) * bernsteinPolynomial ℝ (t - j) y := by
      intro y hy
      have hy' : y ≤ t - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
      have hnat : (y + j).descFactorial j * t.choose (y + j) =
          t.descFactorial j * (t - j).choose y := by
        have hch := Nat.choose_mul (n := t) (Nat.le_add_left j y)
        simp only [Nat.add_sub_cancel] at hch
        rw [Nat.descFactorial_eq_factorial_mul_choose (y + j) j,
          Nat.descFactorial_eq_factorial_mul_choose t j]; nlinarith [hch]
      have hC : C ((y + j).descFactorial j : ℝ) * (t.choose (y + j) : ℝ[X]) =
          C (t.descFactorial j : ℝ) * ((t - j).choose y : ℝ[X]) := by
        have hcast : ((y + j).descFactorial j : ℝ) * (t.choose (y + j) : ℝ) =
            (t.descFactorial j : ℝ) * ((t - j).choose y : ℝ) := by exact_mod_cast hnat
        simp only [← map_natCast C, ← C_mul, hcast]
      rw [descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial,
        bernsteinPolynomial, bernsteinPolynomial, smul_eq_C_mul, smul_eq_C_mul,
        show t - (y + j) = (t - j) - y by omega, pow_add X y j]
      linear_combination (X ^ j * X ^ y * (1 - X) ^ (t - j - y)) * hC
    rw [hsplit, Finset.sum_congr rfl hterm, ← Finset.mul_sum, bernsteinPolynomial.sum, mul_one]

private lemma descFactorial_add_eq_sum_descPochhammer (x m : ℕ) :
    (((x + m)! : ℕ) : ℝ) / (x ! : ℝ) =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * (m.descFactorial (m - j) : ℝ) * (descPochhammer ℝ j).eval (x : ℝ) := by
  have hfac : (x ! : ℝ) * ((x + m).descFactorial m : ℝ) = ((x + m)! : ℝ) := by
    exact_mod_cast (by simpa [Nat.add_sub_cancel] using
      Nat.factorial_mul_descFactorial (Nat.le_add_left m x))
  have hx0 : (x ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos x).ne'
  rw [(div_eq_iff hx0).mpr (by rw [mul_comm, hfac])]
  have hcv := Ring.descPochhammer_smeval_add (R := ℝ) (r := (x : ℝ)) (s := (m : ℝ)) m
    (Commute.all _ _)
  rw [show (x : ℝ) + (m : ℝ) = ((x + m : ℕ) : ℝ) by push_cast; ring,
    descPochhammer_smeval_eq_descFactorial] at hcv
  rw [hcv, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
    (m.choose i : ℝ) * ((descPochhammer ℤ i).smeval (x : ℝ) *
      (descPochhammer ℤ j).smeval (m : ℝ)))]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [descPochhammer_smeval_eq_descFactorial, descPochhammer_smeval_eq_descFactorial,
      descPochhammer_eval_eq_descFactorial]; ring

/-- Exact polynomial expansion of `bernsteinDurrmeyerPoly t (fun q ↦ q ^ m)`. -/
theorem bernsteinDurrmeyerPoly_pow (t m : ℕ) :
    bernsteinDurrmeyerPoly t (fun q ↦ q ^ m) =
      ∑ j ∈ Finset.range (m + 1),
        C ((((t + 1)! : ℕ) : ℝ) / ((t + m + 1)! : ℕ) *
          (m.choose j : ℝ) * (m.descFactorial (m - j) : ℝ) *
          (descPochhammer ℝ j).eval (t : ℝ)) * X ^ j := by
  let c : ℝ := ((t + 1)! : ℝ) / ((t + m + 1)! : ℝ)
  have hterm : ∀ x ∈ Finset.range (t + 1),
      ((t : ℝ) + 1) • (C (binomialMixtureOp t (fun q ↦ q ^ m) x) * bernsteinPolynomial ℝ t x) =
        c • ∑ j ∈ Finset.range (m + 1),
          ((m.choose j : ℝ) * (m.descFactorial (m - j) : ℝ)) •
            ((descPochhammer ℝ j).eval (x : ℝ) • bernsteinPolynomial ℝ t x) := by
    intro x hx
    rw [binomialMixtureOp_pow (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) m]
    have hx0 : (x ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos x).ne'
    have htm0 : ((t + m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    have hcoef : ((t : ℝ) + 1) * (((t ! * (x + m)! : ℕ) : ℝ) / (x ! * (t + m + 1)! : ℕ)) =
        c * (((x + m)! : ℝ) / (x ! : ℝ)) := by
      dsimp only [c]
      rw [show ((t + 1)! : ℝ) = ((t : ℝ) + 1) * (t ! : ℝ) by
        rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring]
      push_cast; field_simp [hx0, htm0]
    rw [← smul_eq_C_mul, smul_smul, hcoef, descFactorial_add_eq_sum_descPochhammer,
      ← smul_smul, Finset.sum_smul]
    simp only [smul_smul]
  rw [bernsteinDurrmeyerPoly_def, Finset.smul_sum, Finset.sum_congr rfl hterm, ← Finset.smul_sum,
    Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.smul_sum, sum_descPochhammer_smul_bernsteinPolynomial, smul_smul, smul_smul,
    smul_eq_C_mul]
  congr 2; dsimp only [c]; ring

/-- Degree bound `(bernsteinDurrmeyerPoly t (fun q ↦ q ^ m)).degree ≤ m` in `WithBot ℕ`. -/
theorem degree_bernsteinDurrmeyerPoly_pow_le (t m : ℕ) :
    (bernsteinDurrmeyerPoly t (fun q ↦ q ^ m)).degree ≤ (m : WithBot ℕ) := by
  rw [bernsteinDurrmeyerPoly_pow]
  exact (degree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ((degree_C_mul_le' _ _).trans
    (degree_X_pow_le j)).trans
    (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))

private lemma bernsteinDurrmeyerPoly_sum {ι : Type*} (t : ℕ) (s : Finset ι)
    (c : ι → ℝ) (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume 0 1) :
    bernsteinDurrmeyerPoly t (fun q ↦ ∑ i ∈ s, c i * g i q) =
      ∑ i ∈ s, C (c i) * bernsteinDurrmeyerPoly t (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp [bernsteinDurrmeyerPoly_def, binomialMixtureOp_def]
  | cons a s ha ih =>
    have hga : IntervalIntegrable (g a) volume 0 1 := hg a (Finset.mem_cons_self a s)
    have hgs : ∀ i ∈ s, IntervalIntegrable (g i) volume 0 1 :=
      fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)
    have hca : IntervalIntegrable (c a • g a) volume 0 1 := hga.const_mul (c a)
    have hsum_int : IntervalIntegrable (fun q ↦ ∑ i ∈ s, c i * g i q) volume 0 1 := by
      rw [show (fun q ↦ ∑ i ∈ s, c i * g i q) = ∑ i ∈ s, (fun q ↦ c i * g i q) by ext q; simp]
      exact IntervalIntegrable.sum s fun i hi ↦ (hgs i hi).const_mul (c i)
    have hsplit : (fun q ↦ ∑ i ∈ Finset.cons a s ha, c i * g i q) =
        c a • g a + fun q ↦ ∑ i ∈ s, c i * g i q := by ext q; simp [Finset.sum_cons, smul_eq_mul]
    rw [hsplit, bernsteinDurrmeyerPoly_add t hca hsum_int,
      bernsteinDurrmeyerPoly_smul, smul_eq_C_mul, ih hgs, Finset.sum_cons]

/-- Polynomial degree preservation `(bernsteinDurrmeyerPoly t (fun q ↦ p.eval q)).degree ≤
p.degree`. -/
theorem degree_bernsteinDurrmeyerPoly_eval_le (t : ℕ) (p : ℝ[X]) :
    (bernsteinDurrmeyerPoly t (fun q ↦ p.eval q)).degree ≤ p.degree := by
  by_cases hp0 : p = 0
  · subst hp0; simp [bernsteinDurrmeyerPoly_def, binomialMixtureOp_def]
  · have heval : (fun q ↦ p.eval q) = fun q ↦ ∑ m ∈ Finset.range (p.natDegree + 1),
        p.coeff m * q ^ m := _root_.funext fun q ↦ p.eval_eq_sum_range q
    rw [heval, bernsteinDurrmeyerPoly_sum t (Finset.range (p.natDegree + 1)) p.coeff
      (fun m q ↦ q ^ m) fun m _ ↦ (continuous_pow m).intervalIntegrable 0 1]
    refine (degree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    exact (degree_C_mul_le' _ _).trans ((degree_bernsteinDurrmeyerPoly_pow_le t m).trans
      (by rw [degree_eq_natDegree hp0, Nat.cast_le]
          exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))

/-- Strict degree bound preservation `p.degree < k → (bernsteinDurrmeyerPoly t ...).degree < k`.
-/
theorem degree_bernsteinDurrmeyerPoly_eval_lt (t : ℕ) {p : ℝ[X]} {k : ℕ}
    (hp : p.degree < (k : WithBot ℕ)) :
    (bernsteinDurrmeyerPoly t (fun q ↦ p.eval q)).degree < (k : WithBot ℕ) :=
  (degree_bernsteinDurrmeyerPoly_eval_le t p).trans_lt hp

private lemma factorial_div_mul_descPochhammer_eq_eigenval (t m : ℕ) :
    (((t + 1)! : ℕ) : ℝ) / ((t + m + 1)! : ℕ) * (descPochhammer ℝ m).eval (t : ℝ) =
      bernsteinDurrmeyerEigenval t m := by
  induction m with
  | zero =>
    have ht1 : ((t + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    simp [div_self ht1]
  | succ m ih =>
    have hfac : ((t + (m + 1) + 1)! : ℝ) = ((t : ℝ) + m + 2) * ((t + m + 1)! : ℝ) := by
      rw [show t + (m + 1) + 1 = (t + m + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      push_cast; ring
    have hne1 : ((t + m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    have hne2 : (t : ℝ) + m + 2 ≠ 0 := by positivity
    rw [bernsteinDurrmeyerEigenval_succ, ← ih, descPochhammer_succ_eval, hfac]
    field_simp [hne1, hne2]
/-- Leading-coefficient formula `(bernsteinDurrmeyerPoly t (fun q ↦ q ^ m)).coeff m =
bernsteinDurrmeyerEigenval t m`. -/
theorem coeff_bernsteinDurrmeyerPoly_pow (t m : ℕ) :
    (bernsteinDurrmeyerPoly t (fun q ↦ q ^ m)).coeff m = bernsteinDurrmeyerEigenval t m := by
  rw [bernsteinDurrmeyerPoly_pow, finsetSum_coeff]
  have hdiag : ∀ j ∈ Finset.range (m + 1), j ≠ m →
      (C ((((t + 1)! : ℕ) : ℝ) / ((t + m + 1)! : ℕ) * (m.choose j : ℝ) *
        (m.descFactorial (m - j) : ℝ) * (descPochhammer ℝ j).eval (t : ℝ)) * X ^ j).coeff m =
        0 := fun j _ hjm ↦ by rw [coeff_C_mul_X_pow]; simp [hjm.symm]
  rw [Finset.sum_eq_single m hdiag (fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm)]
  simp only [coeff_C_mul_X_pow, ↓reduceIte, Nat.choose_self, Nat.cast_one, mul_one,
    Nat.sub_self, Nat.descFactorial_zero]
  exact factorial_div_mul_descPochhammer_eq_eigenval t m

private def shiftedLegendrePoly (k : ℕ) : ℝ[X] :=
  C (Real.sqrt (2 * (k : ℝ) + 1)) * (legendre k).comp (C 2 * X - 1)

private lemma eval_shiftedLegendrePoly (k : ℕ) (q : ℝ) :
    (shiftedLegendrePoly k).eval q = shiftedLegendreOrthonormal k q := by
  simp [shiftedLegendrePoly, shiftedLegendreOrthonormal_apply]
private lemma natDegree_two_mul_X_sub_one : (C (2 : ℝ) * X - 1).natDegree = 1 := by
  rw [show C (2 : ℝ) * X - 1 = C (2 : ℝ) * X + C (-1 : ℝ) by simp [sub_eq_add_neg],
    natDegree_add_C, natDegree_C_mul_X _ two_ne_zero]
private lemma natDegree_shiftedLegendrePoly (k : ℕ) : (shiftedLegendrePoly k).natDegree = k := by
  have hsqrt : Real.sqrt (2 * (k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [shiftedLegendrePoly, natDegree_C_mul hsqrt, natDegree_comp, natDegree_two_mul_X_sub_one,
    mul_one, natDegree_legendre]
private lemma shiftedLegendrePoly_ne_zero (k : ℕ) : shiftedLegendrePoly k ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun p : ℝ[X] ↦ p.eval (1 : ℝ)) h0
  rw [eval_shiftedLegendrePoly, shiftedLegendreOrthonormal_one, eval_zero] at h
  exact (Real.sqrt_pos.mpr (by positivity)).ne' h
private lemma coeff_shiftedLegendrePoly_ne_zero (k : ℕ) : (shiftedLegendrePoly k).coeff k ≠ 0 := by
  nth_rw 2 [← natDegree_shiftedLegendrePoly k]; rw [coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (shiftedLegendrePoly_ne_zero k)

private theorem bernsteinDurrmeyerPoly_shiftedLegendreOrthonormal (t k : ℕ) :
    bernsteinDurrmeyerPoly t (shiftedLegendreOrthonormal k) =
      C (bernsteinDurrmeyerEigenval t k) * shiftedLegendrePoly k := by
  let Φ : ℝ[X] := shiftedLegendrePoly k
  let P : ℝ[X] := bernsteinDurrmeyerPoly t (shiftedLegendreOrthonormal k)
  have hΦ_eval : shiftedLegendreOrthonormal k = fun q ↦ Φ.eval q :=
    _root_.funext fun q ↦ (eval_shiftedLegendrePoly k q).symm
  have hΦ_deg : Φ.degree = (k : WithBot ℕ) := by
    rw [degree_eq_natDegree (shiftedLegendrePoly_ne_zero k), natDegree_shiftedLegendrePoly k]
  have hP_deg : P.degree < ((k + 1 : ℕ) : WithBot ℕ) := by
    change (bernsteinDurrmeyerPoly t (shiftedLegendreOrthonormal k)).degree < _
    rw [hΦ_eval]
    exact (degree_bernsteinDurrmeyerPoly_eval_le t Φ).trans_lt
      (by rw [hΦ_deg]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k))
  have hcoeff_zero : ∀ j < k, legendreCoeff (fun u ↦ P.eval u) j = 0 := fun j hjk ↦ by
    have hcomm : legendreCoeff (fun u ↦ P.eval u) j = ∫ u in (0 : ℝ)..1,
        shiftedLegendreOrthonormal j u *
          bernsteinDurrmeyerOp t (shiftedLegendreOrthonormal k) u := by
      rw [legendreCoeff_def]
      exact intervalIntegral.integral_congr fun u _ ↦ by rw [bernsteinDurrmeyerOp_def, mul_comm]
    rw [hcomm, bernsteinDurrmeyerOp_selfAdjoint t
      ((continuous_shiftedLegendreOrthonormal j).intervalIntegrable 0 1)
      ((continuous_shiftedLegendreOrthonormal k).intervalIntegrable 0 1)]
    have hPj_deg : (bernsteinDurrmeyerPoly t (shiftedLegendreOrthonormal j)).degree <
        (k : WithBot ℕ) := by
      rw [show shiftedLegendreOrthonormal j = fun u ↦ (shiftedLegendrePoly j).eval u from
        _root_.funext fun u ↦ (eval_shiftedLegendrePoly j u).symm]
      exact (degree_bernsteinDurrmeyerPoly_eval_le t (shiftedLegendrePoly j)).trans_lt (by
        rw [degree_eq_natDegree (shiftedLegendrePoly_ne_zero j), natDegree_shiftedLegendrePoly j]
        exact WithBot.coe_lt_coe.mpr hjk)
    obtain ⟨d, hd⟩ := exists_eq_sum_shiftedLegendreOrthonormal hPj_deg
    have heq : (fun u ↦ shiftedLegendreOrthonormal k u *
        bernsteinDurrmeyerOp t (shiftedLegendreOrthonormal j) u) = fun u ↦
          ∑ r ∈ Finset.range k,
            d r * (shiftedLegendreOrthonormal k u * shiftedLegendreOrthonormal r u) := by
      ext u; rw [bernsteinDurrmeyerOp_def, hd u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hint : ∀ r ∈ Finset.range k, IntervalIntegrable
        (fun u ↦ d r * (shiftedLegendreOrthonormal k u * shiftedLegendreOrthonormal r u))
        volume 0 1 := fun r _ ↦ ((continuous_const.mul
          ((continuous_shiftedLegendreOrthonormal k).mul
            (continuous_shiftedLegendreOrthonormal r))).intervalIntegrable 0 1)
    rw [heq, intervalIntegral.integral_finsetSum hint]
    exact Finset.sum_eq_zero fun r hr ↦ by
      rw [intervalIntegral.integral_const_mul, integral_shiftedLegendreOrthonormal_mul]
      simp [(Finset.mem_range.mp hr).ne']
  let c : ℝ := legendreCoeff (fun u ↦ P.eval u) k
  have hP_eq : P = C c * Φ := Polynomial.funext fun q ↦ by
    have hproj := (legendreProj_eval_eq_of_degree_lt hP_deg q).symm
    rw [legendreProj_apply, Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦ by
      rw [hcoeff_zero j (Finset.mem_range.mp hj), zero_mul], zero_add] at hproj
    rw [hproj, eval_mul, eval_C, eval_shiftedLegendrePoly]
  have hP_coeff : P.coeff k = Φ.coeff k * bernsteinDurrmeyerEigenval t k := by
    let Q : ℝ[X] := ∑ m ∈ Finset.range k, C (Φ.coeff m) * X ^ m
    have hQ_deg : Q.degree < (k : WithBot ℕ) :=
      (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun m hm ↦
        ((degree_C_mul_le' _ _).trans (degree_X_pow_le m)).trans_lt
          (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hm)))
    have hΦ_split : Φ = Q + C (Φ.coeff k) * X ^ k := by
      have hsum := Φ.as_sum_range' (n := k + 1) (by rw [natDegree_shiftedLegendrePoly k]; omega)
      rw [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial] at hsum
      simpa only [Q, ← C_mul_X_pow_eq_monomial] using hsum
    have hfun_split : shiftedLegendreOrthonormal k =
        (fun q ↦ Q.eval q) + Φ.coeff k • fun q ↦ q ^ k := by
      ext q; (conv_lhs => rw [hΦ_eval, hΦ_split]); simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hck : IntervalIntegrable (Φ.coeff k • fun q : ℝ ↦ q ^ k) volume 0 1 :=
      ((continuous_pow k).intervalIntegrable 0 1).const_mul (Φ.coeff k)
    change P.coeff k = _; dsimp only [P]
    rw [hfun_split, bernsteinDurrmeyerPoly_add t (Q.continuous.intervalIntegrable 0 1) hck,
      bernsteinDurrmeyerPoly_smul, coeff_add,
      coeff_eq_zero_of_degree_lt (degree_bernsteinDurrmeyerPoly_eval_lt t hQ_deg),
      zero_add, smul_eq_C_mul, coeff_C_mul, coeff_bernsteinDurrmeyerPoly_pow]
  have hc_eq : c = bernsteinDurrmeyerEigenval t k := by
    have hco := congrArg (fun p : ℝ[X] ↦ p.coeff k) hP_eq
    rw [coeff_C_mul] at hco
    exact mul_right_cancel₀ (coeff_shiftedLegendrePoly_ne_zero k)
      (by rw [← hco, hP_coeff, mul_comm])
  simpa only [P, Φ, hc_eq] using hP_eq

/-- **Derriennic's Eigenbasis Theorem** (Derriennic 1981, Theorem III.3):
`bernsteinDurrmeyerOp t (shiftedLegendreOrthonormal k) q =
bernsteinDurrmeyerEigenval t k * shiftedLegendreOrthonormal k q`. -/
theorem bernsteinDurrmeyerOp_shiftedLegendreOrthonormal (t k : ℕ) (q : ℝ) :
    bernsteinDurrmeyerOp t (shiftedLegendreOrthonormal k) q =
      bernsteinDurrmeyerEigenval t k * shiftedLegendreOrthonormal k q := by
  rw [bernsteinDurrmeyerOp_def, bernsteinDurrmeyerPoly_shiftedLegendreOrthonormal,
    eval_mul, eval_C, eval_shiftedLegendrePoly]

end DerriennicTheorem

/-! ### Section 5: Discrete Hahn (Gram) Polynomials & Singular System -/

section HahnSingularSystem

/-- Discrete Hahn (Gram) orthonormal polynomial on $\{0, \dots, t\}$:
$h_{k, t}(x) = \lambda_{t, k}^{-1/2} (t + 1) \int_0^1 b_{t, x}(q) \varphi_k(q)\,\mathrm{d}q$. -/
def hahnPolynomial (k t x : ℕ) : ℝ :=
  (Real.sqrt (bernsteinDurrmeyerEigenval t k))⁻¹ * ((t : ℝ) + 1) *
    binomialMixtureOp t (shiftedLegendreOrthonormal k) x
/-- Definitional unfolding of `hahnPolynomial`. -/
lemma hahnPolynomial_def (k t x : ℕ) :
    hahnPolynomial k t x = (Real.sqrt (bernsteinDurrmeyerEigenval t k))⁻¹ * ((t : ℝ) + 1) *
      binomialMixtureOp t (shiftedLegendreOrthonormal k) x := rfl
/-- Out-of-range vanishing of `hahnPolynomial` when $t < k$. -/
@[simp, grind =]
theorem hahnPolynomial_of_lt {k t : ℕ} (h : t < k) (x : ℕ) : hahnPolynomial k t x = 0 := by
  simp [hahnPolynomial_def, bernsteinDurrmeyerEigenval_eq_zero_of_lt h]
/-- Out-of-range vanishing of `hahnPolynomial` when $t < x$. -/
@[simp, grind =]
theorem hahnPolynomial_of_gt {k t x : ℕ} (h : t < x) : hahnPolynomial k t x = 0 := by
  simp [hahnPolynomial_def, binomialMixtureOp_of_lt h]
/-- **Discrete orthonormality** of the Hahn (Gram) polynomials for $k, \ell \le t$. -/
theorem discreteInner_hahnPolynomial {k ℓ t : ℕ} (hk : k ≤ t) (hℓ : ℓ ≤ t) :
    discreteInner t (hahnPolynomial k t) (hahnPolynomial ℓ t) = if k = ℓ then 1 else 0 := by
  have ht1 : ((t : ℝ) + 1) ≠ 0 := by positivity
  have hsum : discreteInner t (hahnPolynomial k t) (hahnPolynomial ℓ t) =
      (Real.sqrt (bernsteinDurrmeyerEigenval t k))⁻¹ *
        (Real.sqrt (bernsteinDurrmeyerEigenval t ℓ))⁻¹ *
        (((t : ℝ) + 1) * ∑ x ∈ Finset.range (t + 1),
          binomialMixtureOp t (shiftedLegendreOrthonormal k) x *
            binomialMixtureOp t (shiftedLegendreOrthonormal ℓ) x) := by
    rw [discreteInner_def, Finset.sum_congr rfl fun x _ ↦ show
        hahnPolynomial k t x * hahnPolynomial ℓ t x =
          ((Real.sqrt (bernsteinDurrmeyerEigenval t k))⁻¹ *
            (Real.sqrt (bernsteinDurrmeyerEigenval t ℓ))⁻¹ * ((t : ℝ) + 1) ^ 2) *
            (binomialMixtureOp t (shiftedLegendreOrthonormal k) x *
              binomialMixtureOp t (shiftedLegendreOrthonormal ℓ) x) by
          rw [hahnPolynomial_def, hahnPolynomial_def]; ring, ← Finset.mul_sum]
    field_simp [ht1]
  rw [hsum, ← integral_mul_bernsteinDurrmeyerOp t (shiftedLegendreOrthonormal k)
    ((continuous_shiftedLegendreOrthonormal ℓ).intervalIntegrable 0 1)]
  have hint : ∫ q in (0 : ℝ)..1, shiftedLegendreOrthonormal ℓ q *
      bernsteinDurrmeyerOp t (shiftedLegendreOrthonormal k) q =
      bernsteinDurrmeyerEigenval t k * if k = ℓ then 1 else 0 := by
    simp_rw [eq_comm (a := k) (b := ℓ)]
    rw [← integral_shiftedLegendreOrthonormal_mul ℓ k, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun q _ ↦ by
      rw [bernsteinDurrmeyerOp_shiftedLegendreOrthonormal]; ring
  rw [hint]
  split_ifs with hkl
  · subst hkl
    have hpos := bernsteinDurrmeyerEigenval_pos hk
    rw [mul_one, mul_assoc, mul_left_comm (Real.sqrt (bernsteinDurrmeyerEigenval t k))⁻¹,
      ← mul_assoc (Real.sqrt (bernsteinDurrmeyerEigenval t k))⁻¹, ← mul_inv,
      Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · simp
/-- Unit discrete norm of `hahnPolynomial k t` for $k \le t$. -/
theorem discreteNorm_hahnPolynomial {k t : ℕ} (hk : k ≤ t) :
    discreteNorm t (hahnPolynomial k t) = 1 := by
  rw [discreteNorm_def, discreteInner_hahnPolynomial hk hk]; simp
/-- **Singular-system forward identity** mapping discrete Hahn to shifted Legendre polynomials. -/
theorem sum_bernsteinPolynomial_mul_hahnPolynomial {k t : ℕ} (hk : k ≤ t) (q : ℝ) :
    ∑ x ∈ Finset.range (t + 1), hahnPolynomial k t x * (bernsteinPolynomial ℝ t x).eval q =
      Real.sqrt (bernsteinDurrmeyerEigenval t k) * shiftedLegendreOrthonormal k q := by
  have hpos := bernsteinDurrmeyerEigenval_pos hk
  have hsum : ∑ x ∈ Finset.range (t + 1),
      hahnPolynomial k t x * (bernsteinPolynomial ℝ t x).eval q =
      (Real.sqrt (bernsteinDurrmeyerEigenval t k))⁻¹ *
        bernsteinDurrmeyerOp t (shiftedLegendreOrthonormal k) q := by
    rw [bernsteinDurrmeyerOp_apply, ← mul_assoc,
      mul_comm (Real.sqrt (bernsteinDurrmeyerEigenval t k))⁻¹ ((t : ℝ) + 1), Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hahnPolynomial_def]; ring
  rw [hsum, bernsteinDurrmeyerOp_shiftedLegendreOrthonormal, ← mul_assoc]
  congr 1; rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hpos).ne', Real.mul_self_sqrt hpos.le]
/-- **Singular-system adjoint identity** for binomial mixture coefficients of $\varphi_k$. -/
theorem mul_binomialMixtureOp_shiftedLegendreOrthonormal {k t : ℕ} (hk : k ≤ t) (x : ℕ) :
    ((t : ℝ) + 1) * binomialMixtureOp t (shiftedLegendreOrthonormal k) x =
      Real.sqrt (bernsteinDurrmeyerEigenval t k) * hahnPolynomial k t x := by
  have hsqrt_ne := (Real.sqrt_pos.mpr (bernsteinDurrmeyerEigenval_pos hk)).ne'
  rw [hahnPolynomial_def]; field_simp [hsqrt_ne]

end HahnSingularSystem

/-! ### Section 6: Concrete Witnesses and Sharpness -/

section Witnesses

/-- Concrete eigenvalue witness: $\lambda_{2, 1} = 1 / 2$. -/
theorem bernsteinDurrmeyerEigenval_two_one : bernsteinDurrmeyerEigenval 2 1 = 1 / 2 := by
  rw [bernsteinDurrmeyerEigenval_succ, bernsteinDurrmeyerEigenval_zero]; norm_num
/-- Concrete constant Hahn polynomial witness: $h_{0, 2}(x) = 1$ for $x \le 2$. -/
theorem hahnPolynomial_zero_two {x : ℕ} (hx : x ≤ 2) : hahnPolynomial 0 2 x = 1 := by
  rw [hahnPolynomial_def, bernsteinDurrmeyerEigenval_zero, Real.sqrt_one, inv_one, one_mul,
    show shiftedLegendreOrthonormal 0 = fun _ ↦ (1 : ℝ) from
      _root_.funext shiftedLegendreOrthonormal_zero,
    binomialMixtureOp_one hx]
  norm_num
/-- Sharpness witness for `k ≤ t` in `bernsteinDurrmeyerEigenval_pos`: $\lambda_{2, 3} = 0$. -/
theorem bernsteinDurrmeyerEigenval_two_three : bernsteinDurrmeyerEigenval 2 3 = 0 :=
  bernsteinDurrmeyerEigenval_eq_zero_of_lt (by norm_num)

end Witnesses

end Papers.arxiv_2610_04135
