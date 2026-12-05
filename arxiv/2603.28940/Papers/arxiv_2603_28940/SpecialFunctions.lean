module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco, "Hypergeometric Bernoulli
   Polynomials Defined on Simplicial $d$-Polytopic Numbers", arXiv:2603.28940,
   https://arxiv.org/abs/2603.28940. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Papers.arxiv_2603_28940.SimplicialNumbers

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Simplicial Exponential and Simplicial Hypergeometric Functions

This module formalizes under standard Lean axioms the analytic and formal-power-series theory of
the simplicial $d$-polytopic exponential function $\exp_d$ and simplicial hypergeometric series
${}_r\sigma_s^d$ from Ronald Orozco, *"Hypergeometric Bernoulli Polynomials Defined on Simplicial
$d$-Polytopic Numbers"* (`arXiv:2603.28940`):

1. **Simplicial $d$-polytopic exponential and partial sums**: complex/real series, formal power
   series over commutative $\mathbb{Q}$-algebras, degree-$n$ partial-sum polynomials
   $\mathrm{T}_{d, n}$, entireness ($d \ge 1$) and unit-disk geometric pole ($d = 0$),
   superfactorial and ${}_0 F_{d-1}$ formulas ($d = 1, \dots, 5$), $d = 2$ modified Bessel $I_1$
   and ODE IVP, deformed Cauchy product $\exp_d(x)\exp_d(y) = \exp_d(x \oplus_d y)$, and the
   bivariate Narayana generating function.
2. **Simplicial hypergeometric series ${}_r\sigma_s^d$**: parameter symmetries, field-homomorphism
   naturality, reductions to ${}_r F_s$ ($d = 1$) and $\exp_d$ ($r = s = 0$), entireness and local
   nonvanishing near $0$ of ${}_1\sigma_1^d(1; n + 1; z)$ ($d \ge 1$), and exponential tail
   identities relating $\exp_d(x) - \mathrm{T}_{d, n - 1}(x)$ to ${}_1\sigma_1^d(1; n + 1; x)$.

## Main declarations

* `Papers.arxiv_2603_28940.complexSimplicialExp`, `realSimplicialExp`, `simplicialExpSeries`,
  `simplicialExpPartialSum`, `simplicialExpPartialSumPoly`, `analyticOnNhd_complexSimplicialExp`,
  `contDiff_realSimplicialExp`, `not_analyticOnNhd_complexSimplicialExp_zero`.
* `Papers.arxiv_2603_28940.realSimplicialExp_eq_prod_factorial_tsum`,
  `complexSimplicialExp_eq_generalized`, `realSimplicialExp_two_of_pos`,
  `complexSimplicialExp_two_sq_div_two`, `realSimplicialExp_two_ode`,
  `complexSimplicialExp_two_ode`.
* `Papers.arxiv_2603_28940.complexSimplicialExpOplus`, `realSimplicialExpOplus`,
  `realSimplicialExp_mul`, `complexSimplicialExp_mul`, `simplicialExpSeries_rescale_mul`,
  `hasSum_bivariateNarayana_generating`, `bivariateNarayana_generating_source_typo_counterexample`.
* `Papers.arxiv_2603_28940.simplicialHypergeomCoeff`, `simplicialHypergeom`,
  `simplicialHypergeom_one_left`, `realSimplicialExp_sub_partialSum_eq_simplicialHypergeom`,
  `simplicialHypergeom_one_natCast_succ`,
  `exists_pos_forall_simplicialHypergeom_one_natCast_succ_ne_zero`.

## Source correspondence

Source: `main.tex`:
* Section 3.3 (`main.tex:518-568`): `complexSimplicialExp`, `realSimplicialExp`,
  `simplicialExpSeries`, `realSimplicialExp_eq_prod_factorial_tsum`,
  `complexSimplicialExp_eq_generalized`, `realSimplicialExp_eq_generalized`,
  `{real,complex}SimplicialExp_{one,two,three,four,five}_eq_generalized`,
  `analyticOnNhd_complexSimplicialExp`, `contDiff_realSimplicialExp`, `realSimplicialExp_two_ode`,
  `complexSimplicialExp_two_ode`, `realSimplicialExp_two_of_pos`,
  `complexSimplicialExp_two_sq_div_two`.
* Section 3.3 (`main.tex:604-620`): `{complex,real}SimplicialExpOplus`, `realSimplicialExp_mul`,
  `complexSimplicialExp_mul`, `hasSum_bivariateHoggattPoly_mul_pow`,
  `simplicialExpSeries_rescale_mul`, `hasSum_bivariateNarayana_generating`,
  `bivariateNarayana_generating_source_typo_counterexample`.
* Section 3.4 (`main.tex:639-673`): `simplicialHypergeomCoeff`, `simplicialHypergeom`,
  `simplicialHypergeom_one_left`, `{real,complex}SimplicialExp_eq_simplicialHypergeom`,
  `simplicialHypergeom_empty_eq_generalized`, `simplicialExpPartialSum`,
  `natDegree_simplicialExpPartialSumPoly`, `{real,complex}SimplicialExp_sub_partialSum`,
  `{real,complex}SimplicialExp_sub_partialSum_eq_simplicialHypergeom`,
  `simplicialHypergeom_one_natCast_succ`, `complex_simplicialHypergeom_one_natCast_succ`,
  `exists_pos_forall_simplicialHypergeom_one_natCast_succ_ne_zero`.

## Formalization Notes

* In `main.tex:548`, $\exp_d(z)$ is stated to be entire for all $d \in \mathbb{N} = \{0, 1, \dots\}$
  (`main.tex:176-178`). At $d = 0$, $\exp_0(z) = \sum_{n=0}^{\infty} z^n = (1 - z)^{-1}$ for
  $|z| < 1$ (`hasSum_complexSimplicialExp_zero_of_norm_lt_one`), which diverges at $z = 1$
  (`not_summable_complexSimplicialExp_zero_at_one`) and is not entire
  (`not_analyticOnNhd_complexSimplicialExp_zero`). Entireness holds for all $d \ge 1$
  (`analyticOnNhd_complexSimplicialExp`).
* In `main.tex:618`, the bivariate Narayana generating function prints $\langle n \rangle_d!$ in the
  denominator where $d = 2$ is specialized on the left-hand side; at $d = 3, x = y = t = 1$ this
  fails (`bivariateNarayana_generating_source_typo_counterexample`), whereas the repaired identity
  with $\langle n \rangle_2!$ holds (`hasSum_bivariateNarayana_generating`).
-/

@[expose] public section

namespace Papers.arxiv_2603_28940

open Filter Finset Polynomial
open scoped Topology NNReal ENNReal

private lemma cast_simplitorial_field_ne_zero {K : Type*} [Field K] [CharZero K] (d n : ℕ) :
    (simplitorial d n : K) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d n).ne'

private lemma summable_norm_of_le_div_factorial {𝕂 : Type*} [RCLike 𝕂] {c : ℕ → 𝕂} {M : ℝ}
    (hM : ∀ n : ℕ, ‖c n‖ ≤ M / (n.factorial : ℝ)) (z : 𝕂) :
    Summable (fun n : ℕ ↦ ‖c n * z ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((Real.summable_pow_div_factorial ‖z‖).mul_left M)
  rw [norm_mul, norm_pow]
  calc ‖c n‖ * ‖z‖ ^ n ≤ (M / (n.factorial : ℝ)) * ‖z‖ ^ n :=
        mul_le_mul_of_nonneg_right (hM n) (pow_nonneg (norm_nonneg z) n)
    _ = M * (‖z‖ ^ n / (n.factorial : ℝ)) := by ring

private lemma analyticOnNhd_tsum_of_norm_le_div_factorial {𝕂 : Type*} [RCLike 𝕂] {c : ℕ → 𝕂}
    {M : ℝ} (hM : ∀ n : ℕ, ‖c n‖ ≤ M / (n.factorial : ℝ)) :
    AnalyticOnNhd 𝕂 (fun z : 𝕂 ↦ ∑' n : ℕ, c n * z ^ n) Set.univ := by
  let p : FormalMultilinearSeries 𝕂 𝕂 𝕂 := FormalMultilinearSeries.ofScalars 𝕂 c
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ p.le_radius_of_summable_norm ?_
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (r : ℝ)).mul_left M)
    rw [FormalMultilinearSeries.ofScalars_norm]
    calc ‖c n‖ * (r : ℝ) ^ n ≤ (M / (n.factorial : ℝ)) * (r : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (hM n) (pow_nonneg r.coe_nonneg n)
      _ = M * ((r : ℝ) ^ n / (n.factorial : ℝ)) := by ring
  have han : AnalyticOnNhd 𝕂 p.sum (Metric.eball 0 p.radius) := p.analyticOnNhd
  rw [hrad, Metric.eball_top] at han
  have heq : p.sum = fun z : 𝕂 ↦ ∑' n : ℕ, c n * z ^ n := funext fun z ↦ by
    rw [FormalMultilinearSeries.sum]
    exact tsum_congr fun n ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rwa [heq] at han

/-! ### 1. Simplicial $d$-polytopic exponential function and partial sums -/

/-- The complex simplicial $d$-polytopic exponential function
$\exp_d(z) = \sum_{n=0}^{\infty} \frac{z^n}{\langle n \rangle_d!}$. -/
noncomputable def complexSimplicialExp (d : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / (simplitorial d n : ℂ)

/-- Definitional unfolding of `complexSimplicialExp`. -/
theorem complexSimplicialExp_def (d : ℕ) (z : ℂ) :
    complexSimplicialExp d z = ∑' n : ℕ, z ^ n / (simplitorial d n : ℂ) := rfl

/-- The real simplicial $d$-polytopic exponential function
$\exp_d(x) = \sum_{n=0}^{\infty} \frac{x^n}{\langle n \rangle_d!}$. -/
noncomputable def realSimplicialExp (d : ℕ) (x : ℝ) : ℝ := ∑' n : ℕ, x ^ n / (simplitorial d n : ℝ)

/-- Definitional unfolding of `realSimplicialExp`. -/
theorem realSimplicialExp_def (d : ℕ) (x : ℝ) :
    realSimplicialExp d x = ∑' n : ℕ, x ^ n / (simplitorial d n : ℝ) := rfl

/-- The formal simplicial $d$-polytopic exponential power series
$\sum_{n=0}^{\infty} \frac{X^n}{\langle n \rangle_d!}$ over a commutative $\mathbb{Q}$-algebra. -/
def simplicialExpSeries {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((simplitorial d n : ℚ)⁻¹)

/-- Definitional unfolding of `simplicialExpSeries`. -/
theorem simplicialExpSeries_def {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) :
    (simplicialExpSeries d : PowerSeries R) =
      PowerSeries.mk fun n ↦ algebraMap ℚ R ((simplitorial d n : ℚ)⁻¹) := rfl

@[simp, grind =] theorem coeff_simplicialExpSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (d n : ℕ) : PowerSeries.coeff n (simplicialExpSeries d : PowerSeries R) =
      algebraMap ℚ R ((simplitorial d n : ℚ)⁻¹) := PowerSeries.coeff_mk _ _

@[simp, grind =] theorem constantCoeff_simplicialExpSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (d : ℕ) : PowerSeries.constantCoeff (simplicialExpSeries d : PowerSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_simplicialExpSeries,
    simplitorial_zero, Nat.cast_one, inv_one, map_one]

/-- At dimension $d = 1$, `simplicialExpSeries` coincides with `PowerSeries.exp`. -/
@[simp, grind =] theorem simplicialExpSeries_one_left {R : Type*} [CommRing R] [Algebra ℚ R] :
    (simplicialExpSeries 1 : PowerSeries R) = PowerSeries.exp R := by
  ext n; rw [coeff_simplicialExpSeries, PowerSeries.coeff_exp, simplitorial_one_left, one_div]

/-- The $n$-th partial sum $\mathrm{T}_{d, n}(x) = \sum_{k=0}^{n} \frac{x^k}{\langle k \rangle_d!}$
of the simplicial $d$-polytopic exponential series in any commutative $\mathbb{Q}$-algebra $R$. -/
def simplicialExpPartialSum {R : Type*} [CommRing R] [Algebra ℚ R] (d n : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R ((simplitorial d k : ℚ)⁻¹) * x ^ k

/-- Definitional unfolding of `simplicialExpPartialSum`. -/
theorem simplicialExpPartialSum_def {R : Type*} [CommRing R] [Algebra ℚ R] (d n : ℕ) (x : R) :
    simplicialExpPartialSum d n x =
      ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R ((simplitorial d k : ℚ)⁻¹) * x ^ k := rfl

/-- The $n$-th partial sum polynomial
$\mathrm{T}_{d, n}(X) = \sum_{k=0}^{n} \frac{1}{\langle k \rangle_d!} X^k \in R[X]$. -/
noncomputable def simplicialExpPartialSumPoly {R : Type*} [CommRing R] [Algebra ℚ R] (d n : ℕ) :
    R[X] := ∑ k ∈ Finset.range (n + 1), C (algebraMap ℚ R ((simplitorial d k : ℚ)⁻¹)) * X ^ k

/-- Definitional unfolding of `simplicialExpPartialSumPoly`. -/
theorem simplicialExpPartialSumPoly_def {R : Type*} [CommRing R] [Algebra ℚ R] (d n : ℕ) :
    (simplicialExpPartialSumPoly d n : R[X]) =
      ∑ k ∈ Finset.range (n + 1), C (algebraMap ℚ R ((simplitorial d k : ℚ)⁻¹)) * X ^ k := rfl

/-- Evaluating `simplicialExpPartialSumPoly d n` at `x` yields `simplicialExpPartialSum d n x`. -/
@[simp, grind =] theorem eval_simplicialExpPartialSumPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (d n : ℕ) (x : R) :
    (simplicialExpPartialSumPoly d n).eval x = simplicialExpPartialSum d n x := by
  rw [simplicialExpPartialSumPoly_def, simplicialExpPartialSum_def, eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_mul, eval_C, eval_pow, eval_X]

private lemma poly_coeff_sum_range {R : Type*} [Semiring R] (m : ℕ) (p : ℕ → R[X]) (k : ℕ) :
    (∑ j ∈ Finset.range m, p j).coeff k = ∑ j ∈ Finset.range m, (p j).coeff k := by
  induction m with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, coeff_add, ih, Finset.sum_range_succ]

/-- Over any nontrivial commutative $\mathbb{Q}$-algebra $R$, the partial-sum polynomial
$\mathrm{T}_{d, n}(X)$ has degree $n$. -/
theorem natDegree_simplicialExpPartialSumPoly {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (d n : ℕ) : (simplicialExpPartialSumPoly d n : R[X]).natDegree = n := by
  have hcoeff : ∀ k : ℕ, (simplicialExpPartialSumPoly d n : R[X]).coeff k =
      if k ≤ n then algebraMap ℚ R ((simplitorial d k : ℚ)⁻¹) else 0 := fun k ↦ by
    rw [simplicialExpPartialSumPoly_def, poly_coeff_sum_range]; simp_rw [coeff_C_mul, coeff_X_pow]
    split_ifs with hkn
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk.symm]
      · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hk
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : k ≠ j := by have := Finset.mem_range.mp hj; omega
      simp [hjk]
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [hcoeff k, ite_eq_right_iff.mpr fun hkn ↦ absurd hkn (Nat.not_le_of_lt hk)]
  · rw [hcoeff n, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, ← map_zero (algebraMap ℚ R)]
    exact (RingHom.injective (algebraMap ℚ R)).ne
      (inv_ne_zero (cast_simplitorial_field_ne_zero d n))

@[simp, grind =] theorem simplicialExpPartialSum_zero_index {R : Type*} [CommRing R] [Algebra ℚ R]
    (d : ℕ) (x : R) : simplicialExpPartialSum d 0 x = 1 := by simp [simplicialExpPartialSum_def]

@[simp, grind =] theorem simplicialExpPartialSum_zero_arg {R : Type*} [CommRing R] [Algebra ℚ R]
    (d n : ℕ) : simplicialExpPartialSum d n (0 : R) = 1 := by
  rw [simplicialExpPartialSum_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; rw [zero_pow hk, mul_zero]
  · simp

/-- Naturality of `simplicialExpPartialSum` under $\mathbb{Q}$-algebra ring homomorphisms. -/
theorem map_simplicialExpPartialSum {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S]
    [Algebra ℚ S] (f : R →+* S) (d n : ℕ) (x : R) :
    f (simplicialExpPartialSum d n x) = simplicialExpPartialSum d n (f x) := by
  simp [simplicialExpPartialSum_def, f.map_rat_algebraMap]

/-- Over $\mathbb{R}$, `simplicialExpPartialSum d n x` equals
$\sum_{k=0}^{n} x^k / \langle k \rangle_d!$. -/
theorem real_simplicialExpPartialSum_eq (d n : ℕ) (x : ℝ) :
    simplicialExpPartialSum d n x = ∑ k ∈ Finset.range (n + 1), x ^ k / (simplitorial d k : ℝ) := by
  rw [simplicialExpPartialSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_inv₀, map_natCast, div_eq_inv_mul]

/-- Over $\mathbb{C}$, `simplicialExpPartialSum d n z` equals
$\sum_{k=0}^{n} z^k / \langle k \rangle_d!$. -/
theorem complex_simplicialExpPartialSum_eq (d n : ℕ) (z : ℂ) :
    simplicialExpPartialSum d n z = ∑ k ∈ Finset.range (n + 1), z ^ k / (simplitorial d k : ℂ) := by
  rw [simplicialExpPartialSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_inv₀, map_natCast, div_eq_inv_mul]

@[simp, grind =] theorem complexSimplicialExp_zero (d : ℕ) : complexSimplicialExp d 0 = 1 := by
  rw [complexSimplicialExp_def, tsum_eq_single 0 (fun n hn ↦ by rw [zero_pow hn, zero_div])]; simp

@[simp, grind =] theorem realSimplicialExp_zero (d : ℕ) : realSimplicialExp d 0 = 1 := by
  rw [realSimplicialExp_def, tsum_eq_single 0 (fun n hn ↦ by rw [zero_pow hn, zero_div])]; simp

/-- Compatibility between real and complex simplicial exponentials. -/
theorem complexSimplicialExp_ofReal (d : ℕ) (x : ℝ) :
    complexSimplicialExp d (x : ℂ) = (realSimplicialExp d x : ℂ) := by
  rw [complexSimplicialExp_def, realSimplicialExp_def, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by push_cast; rfl

@[simp, grind =] theorem complexSimplicialExp_one_left (z : ℂ) :
    complexSimplicialExp 1 z = Complex.exp z := by
  rw [complexSimplicialExp_def, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  exact tsum_congr fun n ↦ by rw [simplitorial_one_left]

@[simp, grind =] theorem realSimplicialExp_one_left (x : ℝ) :
    realSimplicialExp 1 x = Real.exp x := by
  rw [realSimplicialExp_def, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact tsum_congr fun n ↦ by rw [simplitorial_one_left]

/-! ### Summability, entireness for $d \ge 1$, and $d = 0$ boundary behavior -/

private lemma norm_inv_simplitorial_le {𝕂 : Type*} [RCLike 𝕂] {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ‖((simplitorial d n : 𝕂))⁻¹‖ ≤ 1 / (n.factorial : ℝ) := by
  rw [norm_inv, RCLike.norm_natCast, one_div]
  exact inv_anti₀ (Nat.cast_pos.mpr n.factorial_pos)
    (Nat.cast_le.mpr (factorial_le_simplitorial hd n))

/-- Absolute summability of the complex $\mathrm{S}_d$-exponential series ($d \ge 1$). -/
theorem summable_norm_complexSimplicialExp_term {d : ℕ} (hd : 1 ≤ d) (z : ℂ) :
    Summable (fun n : ℕ ↦ ‖z ^ n / (simplitorial d n : ℂ)‖) := by
  simpa [div_eq_inv_mul] using
    summable_norm_of_le_div_factorial (𝕂 := ℂ) (norm_inv_simplitorial_le hd) z

/-- Absolute summability of the real $\mathrm{S}_d$-exponential series ($d \ge 1$). -/
theorem summable_norm_realSimplicialExp_term {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    Summable (fun n : ℕ ↦ ‖x ^ n / (simplitorial d n : ℝ)‖) := by
  simpa [div_eq_inv_mul] using
    summable_norm_of_le_div_factorial (𝕂 := ℝ) (norm_inv_simplitorial_le hd) x

/-- Series convergence to `complexSimplicialExp d z` for $d \ge 1$. -/
theorem hasSum_complexSimplicialExp {d : ℕ} (hd : 1 ≤ d) (z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n / (simplitorial d n : ℂ)) (complexSimplicialExp d z) := by
  rw [complexSimplicialExp_def]; exact (summable_norm_complexSimplicialExp_term hd z).of_norm.hasSum

/-- Series convergence to `realSimplicialExp d x` for $d \ge 1$. -/
theorem hasSum_realSimplicialExp {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (simplitorial d n : ℝ)) (realSimplicialExp d x) := by
  rw [realSimplicialExp_def]; exact (summable_norm_realSimplicialExp_term hd x).of_norm.hasSum

/-- For every positive dimension $d \ge 1$, `complexSimplicialExp d` is entire on $\mathbb{C}$. -/
theorem analyticOnNhd_complexSimplicialExp {d : ℕ} (hd : 1 ≤ d) :
    AnalyticOnNhd ℂ (complexSimplicialExp d) Set.univ := by
  have han := analyticOnNhd_tsum_of_norm_le_div_factorial (𝕂 := ℂ) (norm_inv_simplitorial_le hd)
  have heq : (fun z : ℂ ↦ ∑' n : ℕ, ((simplitorial d n : ℂ))⁻¹ * z ^ n) = complexSimplicialExp d :=
    funext fun z ↦ by simp_rw [complexSimplicialExp_def, div_eq_inv_mul]
  rwa [heq] at han

/-- Complex differentiability of `complexSimplicialExp d` on $\mathbb{C}$ for $d \ge 1$. -/
theorem differentiable_complexSimplicialExp {d : ℕ} (hd : 1 ≤ d) :
    Differentiable ℂ (complexSimplicialExp d) :=
  fun z ↦ (analyticOnNhd_complexSimplicialExp hd z (Set.mem_univ z)).differentiableAt

/-- Real-analyticity of `realSimplicialExp d` on $\mathbb{R}$ for $d \ge 1$. -/
theorem analyticOnNhd_realSimplicialExp {d : ℕ} (hd : 1 ≤ d) :
    AnalyticOnNhd ℝ (realSimplicialExp d) Set.univ := by
  have han := analyticOnNhd_tsum_of_norm_le_div_factorial (𝕂 := ℝ) (norm_inv_simplitorial_le hd)
  have heq : (fun x : ℝ ↦ ∑' n : ℕ, ((simplitorial d n : ℝ))⁻¹ * x ^ n) = realSimplicialExp d :=
    funext fun x ↦ by simp_rw [realSimplicialExp_def, div_eq_inv_mul]
  rwa [heq] at han

/-- Real-analytic smoothness ($C^\omega$) of `realSimplicialExp d` on $\mathbb{R}$ ($d \ge 1$). -/
theorem contDiff_realSimplicialExp {d : ℕ} (hd : 1 ≤ d) : ContDiff ℝ ⊤ (realSimplicialExp d) :=
  (analyticOnNhd_realSimplicialExp hd).contDiff

/-- Geometric series identity $\exp_0(z) = (1 - z)^{-1}$ for $\|z\| < 1$. -/
theorem hasSum_complexSimplicialExp_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ n / (simplitorial 0 n : ℂ)) (1 - z)⁻¹ := by
  simpa [simplitorial_zero_left] using hasSum_geometric_of_norm_lt_one hz

/-- Evaluation $\exp_0(z) = (1 - z)^{-1}$ for $\|z\| < 1$. -/
theorem complexSimplicialExp_zero_left_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    complexSimplicialExp 0 z = (1 - z)⁻¹ :=
  (hasSum_complexSimplicialExp_zero_of_norm_lt_one hz).tsum_eq

/-- Divergence of the defining series of $\exp_0(1)$. -/
theorem not_summable_complexSimplicialExp_zero_at_one :
    ¬ Summable (fun n : ℕ ↦ (1 : ℂ) ^ n / (simplitorial 0 n : ℂ)) := by
  simp only [one_pow, simplitorial_zero_left, Nat.cast_one, div_one]
  intro h; have ht := h.tendsto_atTop_zero; rw [tendsto_const_nhds_iff] at ht; exact one_ne_zero ht

/-- Non-differentiability of `complexSimplicialExp 0` on $\mathbb{C}$ (pole at $z = 1$). -/
theorem not_differentiable_complexSimplicialExp_zero :
    ¬ Differentiable ℂ (complexSimplicialExp 0) := by
  intro hdiff
  have hcont : ContinuousAt (fun z : ℂ ↦ ‖complexSimplicialExp 0 z‖) 1 :=
    (hdiff 1).continuousAt.norm
  let seq : ℕ → ℂ := fun k ↦ (1 : ℂ) - (((k : ℝ) + 1)⁻¹ : ℂ)
  have htend : Tendsto seq atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [seq] using tendsto_const_nhds.sub ((Complex.continuous_ofReal.tendsto 0).comp hinv)
  have hlim : Tendsto (fun k : ℕ ↦ ‖complexSimplicialExp 0 (seq k)‖) atTop
      (𝓝 ‖complexSimplicialExp 0 1‖) := hcont.tendsto.comp htend
  have heq : (fun k : ℕ ↦ ‖complexSimplicialExp 0 (seq k)‖) = fun k : ℕ ↦ (k : ℝ) + 1 := by
    funext k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
    have hnn : 0 ≤ (1 : ℝ) - ((k : ℝ) + 1)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hge)
    have hlt : (1 : ℝ) - ((k : ℝ) + 1)⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr hk1)
    have hseq : seq k = (((1 : ℝ) - ((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by
      dsimp only [seq]; push_cast; rfl
    have hnorm : ‖seq k‖ < 1 := by rw [hseq, Complex.norm_real, Real.norm_of_nonneg hnn]; exact hlt
    rw [complexSimplicialExp_zero_left_of_norm_lt_one hnorm]
    have h1sub : (1 : ℂ) - seq k = ((((k : ℝ) + 1 : ℝ) : ℂ))⁻¹ := by
      dsimp only [seq]; push_cast; ring
    rw [h1sub, inv_inv, Complex.norm_real, Real.norm_of_nonneg hk1.le]
  rw [heq] at hlim
  exact not_tendsto_atTop_of_tendsto_nhds hlim
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

/-- At $d = 0$, `complexSimplicialExp 0` is not entire on $\mathbb{C}$. -/
theorem not_analyticOnNhd_complexSimplicialExp_zero :
    ¬ AnalyticOnNhd ℂ (complexSimplicialExp 0) Set.univ := fun han ↦
  not_differentiable_complexSimplicialExp_zero fun z ↦ (han z (Set.mem_univ z)).differentiableAt

/-! ### Superfactorial series and generalized hypergeometric representations -/

private lemma simplicialExp_term_eq_prod_factorial {K : Type*} [Field K] [CharZero K]
    (d n : ℕ) (z : K) :
    z ^ n / (simplitorial d n : K) =
      (∏ i ∈ Finset.range d, (i.factorial : K)) *
        (((d.factorial : K) * z) ^ n / ∏ i ∈ Finset.range d, ((n + i).factorial : K)) := by
  have hdf : (d.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  have hpi : (∏ i ∈ Finset.range d, (i.factorial : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hpn : (∏ i ∈ Finset.range d, ((n + i).factorial : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (n + i).factorial_ne_zero
  have hs : (simplitorial d n : K) =
      (∏ i ∈ Finset.range d, ((n + i).factorial : K)) /
        ((d.factorial : K) ^ n * ∏ i ∈ Finset.range d, (i.factorial : K)) := by
    simpa [map_div₀, map_mul, map_pow, map_prod] using
      congrArg (algebraMap ℚ K) (simplitorial_eq_prod_factorial d n)
  rw [hs, mul_pow]; field_simp [hdf, hpi, hpn]

/-- Superfactorial series representation of `realSimplicialExp`. -/
theorem realSimplicialExp_eq_prod_factorial_tsum (d : ℕ) (x : ℝ) :
    realSimplicialExp d x =
      (∏ i ∈ Finset.range d, (i.factorial : ℝ)) *
        ∑' n : ℕ, ((d.factorial : ℝ) * x) ^ n / ∏ i ∈ Finset.range d, ((n + i).factorial : ℝ) := by
  rw [realSimplicialExp_def, ← tsum_mul_left]
  exact tsum_congr fun n ↦ simplicialExp_term_eq_prod_factorial d n x

/-- Superfactorial series representation of `complexSimplicialExp`. -/
theorem complexSimplicialExp_eq_prod_factorial_tsum (d : ℕ) (z : ℂ) :
    complexSimplicialExp d z =
      (∏ i ∈ Finset.range d, (i.factorial : ℂ)) *
        ∑' n : ℕ, ((d.factorial : ℂ) * z) ^ n / ∏ i ∈ Finset.range d, ((n + i).factorial : ℂ) := by
  rw [complexSimplicialExp_def, ← tsum_mul_left]
  exact tsum_congr fun n ↦ simplicialExp_term_eq_prod_factorial d n z

/-- Termwise ${}_0 F_{d-1}$ identity for the $n$-th $\mathrm{S}_d$-exponential term ($d \ge 1$). -/
theorem simplicialExp_term_eq_generalizedCoeff {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (hd : 1 ≤ d) (z : K) (n : ℕ) :
    z ^ n / (simplitorial d n : K) =
      Hypergeometric.generalizedCoeff (p := 0) (q := d - 1) ![]
        (fun j : Fin (d - 1) ↦ ((j.1 + 2 : ℕ) : K)) ((d.factorial : K) * z) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [simplicialExp_term_eq_prod_factorial, Hypergeometric.generalizedCoeff_def]
  simp only [Fin.prod_univ_zero, one_mul]
  change (∏ i ∈ Finset.range (m + 1), (i.factorial : K)) *
      ((((m + 1).factorial : K) * z) ^ n / ∏ i ∈ Finset.range (m + 1), ((n + i).factorial : K)) =
    (((m + 1).factorial : K) * z) ^ n /
      ((n.factorial : K) * ∏ j : Fin m, (ascPochhammer K n).eval (((j.1 + 2 : ℕ) : K)))
  have hpi : (∏ j ∈ Finset.range m, ((j + 1).factorial : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (j + 1).factorial_ne_zero
  have hprod_i : (∏ i ∈ Finset.range (m + 1), (i.factorial : K)) =
      ∏ j ∈ Finset.range m, ((j + 1).factorial : K) := by
    rw [Finset.prod_range_succ', Nat.factorial_zero, Nat.cast_one, mul_one]
  have hfin_eq : (∏ j : Fin m, (ascPochhammer K n).eval (((j.1 + 2 : ℕ) : K))) =
      ∏ j ∈ Finset.range m, (ascPochhammer K n).eval (((j + 2 : ℕ) : K)) :=
    Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ (ascPochhammer K n).eval (((j + 2 : ℕ) : K))) m
  have hprod_ni : (∏ i ∈ Finset.range (m + 1), ((n + i).factorial : K)) =
      (n.factorial : K) *
        ((∏ j ∈ Finset.range m, ((j + 1).factorial : K)) *
          ∏ j : Fin m, (ascPochhammer K n).eval (((j.1 + 2 : ℕ) : K))) := by
    rw [Finset.prod_range_succ', add_zero, mul_comm _ (n.factorial : K), hfin_eq,
      ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [ascPochhammer_nat_eq_natCast_ascFactorial, ← Nat.cast_mul,
      show j + 2 = (j + 1) + 1 by omega, Nat.factorial_mul_ascFactorial,
      show j + 1 + n = n + (j + 1) by omega]
  have hnf : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hpoc : (∏ j : Fin m, (ascPochhammer K n).eval (((j.1 + 2 : ℕ) : K))) ≠ 0 := by
    rw [hfin_eq]; refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    rw [ascPochhammer_nat_eq_natCast_ascFactorial]
    exact Nat.cast_ne_zero.mpr (Nat.ascFactorial_pos (j + 1) n).ne'
  rw [hprod_i, hprod_ni]; field_simp [hpi, hnf, hpoc]

/-- Generalized hypergeometric formula $\exp_d(z) = {}_0 F_{d-1}(; 2, \dots, d; d!\, z)$
($d \ge 1$). -/
theorem complexSimplicialExp_eq_generalized {d : ℕ} (hd : 1 ≤ d) (z : ℂ) :
    complexSimplicialExp d z =
      Hypergeometric.generalized (p := 0) (q := d - 1) ![]
        (fun j : Fin (d - 1) ↦ ((j.1 + 2 : ℕ) : ℂ)) ((d.factorial : ℂ) * z) := by
  rw [complexSimplicialExp_def, Hypergeometric.generalized_def]
  exact tsum_congr (simplicialExp_term_eq_generalizedCoeff hd z)

/-- Generalized hypergeometric formula $\exp_d(x) = {}_0 F_{d-1}(; 2, \dots, d; d!\, x)$
($d \ge 1$). -/
theorem realSimplicialExp_eq_generalized {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    realSimplicialExp d x =
      Hypergeometric.generalized (p := 0) (q := d - 1) ![]
        (fun j : Fin (d - 1) ↦ ((j.1 + 2 : ℕ) : ℝ)) ((d.factorial : ℝ) * x) := by
  rw [realSimplicialExp_def, Hypergeometric.generalized_def]
  exact tsum_congr (simplicialExp_term_eq_generalizedCoeff hd x)

/-- Specialization $\exp_1(x) = {}_0 F_0(; ; x)$ on $\mathbb{R}$. -/
theorem realSimplicialExp_one_eq_generalized (x : ℝ) :
    realSimplicialExp 1 x = Hypergeometric.generalized ![] ![] x := by
  have hb : (fun j : Fin 0 ↦ ((j.1 + 2 : ℕ) : ℝ)) = ![] := funext fun j ↦ Fin.elim0 j
  rw [realSimplicialExp_eq_generalized le_rfl, hb]; simp

/-- Specialization $\exp_1(z) = {}_0 F_0(; ; z)$ on $\mathbb{C}$. -/
theorem complexSimplicialExp_one_eq_generalized (z : ℂ) :
    complexSimplicialExp 1 z = Hypergeometric.generalized ![] ![] z := by
  have hb : (fun j : Fin 0 ↦ ((j.1 + 2 : ℕ) : ℂ)) = ![] := funext fun j ↦ Fin.elim0 j
  rw [complexSimplicialExp_eq_generalized le_rfl, hb]; simp

/-- Triangular specialization $\exp_2(x) = {}_0 F_1(; 2; 2x)$ on $\mathbb{R}$. -/
theorem realSimplicialExp_two_eq_generalized (x : ℝ) :
    realSimplicialExp 2 x = Hypergeometric.generalized ![] ![2] (2 * x) := by
  have hb : (fun j : Fin 1 ↦ ((j.1 + 2 : ℕ) : ℝ)) = ![2] := by funext j; fin_cases j; norm_num
  have hx : ((2 : ℕ).factorial : ℝ) * x = 2 * x := by rw [Nat.factorial_two]; norm_num
  rw [realSimplicialExp_eq_generalized (by omega : 1 ≤ 2), hb, hx]

/-- Triangular specialization $\exp_2(z) = {}_0 F_1(; 2; 2z)$ on $\mathbb{C}$. -/
theorem complexSimplicialExp_two_eq_generalized (z : ℂ) :
    complexSimplicialExp 2 z = Hypergeometric.generalized ![] ![2] (2 * z) := by
  have hb : (fun j : Fin 1 ↦ ((j.1 + 2 : ℕ) : ℂ)) = ![2] := by funext j; fin_cases j; norm_num
  have hz : ((2 : ℕ).factorial : ℂ) * z = 2 * z := by rw [Nat.factorial_two]; norm_num
  rw [complexSimplicialExp_eq_generalized (by omega : 1 ≤ 2), hb, hz]

/-- Tetrahedral specialization $\exp_3(x) = {}_0 F_2(; 2, 3; 6x)$ on $\mathbb{R}$. -/
theorem realSimplicialExp_three_eq_generalized (x : ℝ) :
    realSimplicialExp 3 x = Hypergeometric.generalized ![] ![2, 3] (6 * x) := by
  have hb : (fun j : Fin 2 ↦ ((j.1 + 2 : ℕ) : ℝ)) = ![2, 3] := by funext j; fin_cases j <;> norm_num
  rw [realSimplicialExp_eq_generalized (by omega : 1 ≤ 3), hb,
    show (3 : ℕ).factorial = 6 by decide]; norm_num

/-- Tetrahedral specialization $\exp_3(z) = {}_0 F_2(; 2, 3; 6z)$ on $\mathbb{C}$. -/
theorem complexSimplicialExp_three_eq_generalized (z : ℂ) :
    complexSimplicialExp 3 z = Hypergeometric.generalized ![] ![2, 3] (6 * z) := by
  have hb : (fun j : Fin 2 ↦ ((j.1 + 2 : ℕ) : ℂ)) = ![2, 3] := by funext j; fin_cases j <;> norm_num
  rw [complexSimplicialExp_eq_generalized (by omega : 1 ≤ 3), hb,
    show (3 : ℕ).factorial = 6 by decide]; norm_num

/-- Pentachoron specialization $\exp_4(x) = {}_0 F_3(; 2, 3, 4; 24x)$ on $\mathbb{R}$. -/
theorem realSimplicialExp_four_eq_generalized (x : ℝ) :
    realSimplicialExp 4 x = Hypergeometric.generalized ![] ![2, 3, 4] (24 * x) := by
  have hb : (fun j : Fin 3 ↦ ((j.1 + 2 : ℕ) : ℝ)) = ![2, 3, 4] := by
    funext j; fin_cases j <;> norm_num
  rw [realSimplicialExp_eq_generalized (by omega : 1 ≤ 4), hb,
    show (4 : ℕ).factorial = 24 by decide]; norm_num

/-- Pentachoron specialization $\exp_4(z) = {}_0 F_3(; 2, 3, 4; 24z)$ on $\mathbb{C}$. -/
theorem complexSimplicialExp_four_eq_generalized (z : ℂ) :
    complexSimplicialExp 4 z = Hypergeometric.generalized ![] ![2, 3, 4] (24 * z) := by
  have hb : (fun j : Fin 3 ↦ ((j.1 + 2 : ℕ) : ℂ)) = ![2, 3, 4] := by
    funext j; fin_cases j <;> norm_num
  rw [complexSimplicialExp_eq_generalized (by omega : 1 ≤ 4), hb,
    show (4 : ℕ).factorial = 24 by decide]; norm_num

/-- Hexateron specialization $\exp_5(x) = {}_0 F_4(; 2, 3, 4, 5; 120x)$ on $\mathbb{R}$. -/
theorem realSimplicialExp_five_eq_generalized (x : ℝ) :
    realSimplicialExp 5 x = Hypergeometric.generalized ![] ![2, 3, 4, 5] (120 * x) := by
  have hb : (fun j : Fin 4 ↦ ((j.1 + 2 : ℕ) : ℝ)) = ![2, 3, 4, 5] := by
    funext j; fin_cases j <;> norm_num
  rw [realSimplicialExp_eq_generalized (by omega : 1 ≤ 5), hb,
    show (5 : ℕ).factorial = 120 by decide]; norm_num

/-- Hexateron specialization $\exp_5(z) = {}_0 F_4(; 2, 3, 4, 5; 120z)$ on $\mathbb{C}$. -/
theorem complexSimplicialExp_five_eq_generalized (z : ℂ) :
    complexSimplicialExp 5 z = Hypergeometric.generalized ![] ![2, 3, 4, 5] (120 * z) := by
  have hb : (fun j : Fin 4 ↦ ((j.1 + 2 : ℕ) : ℂ)) = ![2, 3, 4, 5] := by
    funext j; fin_cases j <;> norm_num
  rw [complexSimplicialExp_eq_generalized (by omega : 1 ≤ 5), hb,
    show (5 : ℕ).factorial = 120 by decide]; norm_num

/-! ### Modified Bessel $I_1$ formula and second-order ODE at $d = 2$ -/

private lemma simplitorial_two_cast {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (simplitorial 2 n : K) = ((n.factorial : K) * ((n + 1).factorial : K)) / (2 : K) ^ n := by
  have h := congrArg (algebraMap ℚ K) (simplitorial_eq_prod_factorial 2 n)
  rw [Finset.prod_range_succ, Finset.prod_range_one, Finset.prod_range_succ, Finset.prod_range_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, add_zero] at h
  simpa [map_div₀, map_mul, map_pow] using h

/-- Bridge $\exp_2(z) = {}_0\tilde{F}_1(; 2; 2z)$ to `Complex.regularizedHGFun` on $\mathbb{C}$. -/
theorem complexSimplicialExp_two_eq_regularizedHGFun (z : ℂ) :
    complexSimplicialExp 2 z = Complex.regularizedHGFun 0 {2} (2 * z) := by
  refine (hasSum_complexSimplicialExp (by omega : 1 ≤ 2) z).unique
    ((Complex.hasSum_regularizedHGFun (a := 0) (b := {2}) (by simp) (2 * z)).congr_fun fun n ↦ ?_)
  have hgam : Complex.Gamma (2 + (n : ℂ)) = ((n + 1).factorial : ℂ) := by
    rw [show (2 : ℂ) + (n : ℂ) = ((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1f : ((n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero
  rw [Complex.regularizedHGFunCoeff_zero_singleton, hgam, simplitorial_two_cast, mul_pow]
  field_simp [hnf, hn1f]

private lemma realSimplicialExp_two_eq_regularizedHGFun_re (x : ℝ) :
    realSimplicialExp 2 x = (Complex.regularizedHGFun 0 {(2 : ℂ)} ((2 * x : ℝ) : ℂ)).re := by
  have h := congrArg Complex.re (complexSimplicialExp_ofReal 2 x)
  rw [Complex.ofReal_re, complexSimplicialExp_two_eq_regularizedHGFun] at h
  simpa [Complex.ofReal_mul] using h.symm

/-- Complex modified Bessel $I_1$ formula $\exp_2(w^2 / 2) = I_1(2w) / w$ for $w \ne 0$. -/
theorem complexSimplicialExp_two_sq_div_two {w : ℂ} (hw : w ≠ 0) :
    complexSimplicialExp 2 (w ^ 2 / 2) = Complex.besselI 1 (2 * w) / w := by
  rw [complexSimplicialExp_two_eq_regularizedHGFun, Complex.besselI_def,
    show (2 * w) / 2 = w by field_simp, show (2 : ℂ) * (w ^ 2 / 2) = w ^ 2 by ring,
    Complex.cpow_one, show (1 : ℂ) + 1 = 2 by ring, mul_div_cancel_left₀ _ hw]

/-- Modified Bessel $I_1$ identity $\exp_2(x) = \frac{I_1(2\sqrt{2x})}{\sqrt{2x}}$ for $x > 0$. -/
theorem realSimplicialExp_two_of_pos {x : ℝ} (hx : 0 < x) :
    realSimplicialExp 2 x = Real.besselI 1 (2 * Real.sqrt (2 * x)) / Real.sqrt (2 * x) := by
  let s : ℝ := Real.sqrt (2 * x)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs_sq : s ^ 2 = 2 * x := Real.sq_sqrt (by positivity)
  have hb := (Real.hasSum_besselI_natCast 1 (2 * s)).div_const s; rw [Nat.cast_one] at hb
  refine (hasSum_realSimplicialExp (by omega : 1 ≤ 2) x).unique (hb.congr_fun fun j ↦ ?_)
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hj1f : ((j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (j + 1).factorial_ne_zero
  rw [show (2 * s) / 2 = s by ring, pow_succ, pow_mul, hs_sq, mul_pow, simplitorial_two_cast]
  field_simp [hs_ne, hjf, hj1f]

/-- Second-order differential equation $x y''(x) + 2 y'(x) - 2 y(x) = 0$ for $y = \exp_2$. -/
theorem realSimplicialExp_two_ode (x : ℝ) :
    x * deriv (deriv (realSimplicialExp 2)) x + 2 * deriv (realSimplicialExp 2) x -
      2 * realSimplicialExp 2 x = 0 := by
  let g : ℝ → ℝ → ℝ := fun b y ↦ (Complex.regularizedHGFun 0 {(b : ℂ)} ((2 * y : ℝ) : ℂ)).re
  have hg_deriv : ∀ b y : ℝ, HasDerivAt (g b) (2 * g (b + 1) y) y := fun b y ↦
    ((Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re b (2 * y)).comp y
      ((hasDerivAt_id y).const_mul 2)).congr_deriv (by dsimp only [g]; push_cast; ring)
  have hf_eq : realSimplicialExp 2 = g 2 := funext realSimplicialExp_two_eq_regularizedHGFun_re
  have hd1_eq : deriv (realSimplicialExp 2) = fun y ↦ 2 * g 3 y := by
    funext y; rw [hf_eq, (hg_deriv 2 y).deriv]; norm_num
  have hd2_at : deriv (deriv (realSimplicialExp 2)) x = 4 * g 4 x := by
    rw [hd1_eq]; have h3 := ((hg_deriv 3 x).const_mul 2).deriv; norm_num at h3 ⊢; linarith
  have hcontig : g 2 x = 2 * g 3 x + (2 * x) * g 4 x := by
    have hc := congrArg Complex.re
      (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (2 : ℂ) ((2 * x : ℝ) : ℂ))
    rw [show (2 : ℂ) + 1 = ((3 : ℝ) : ℂ) by norm_num,
      show (2 : ℂ) + 2 = ((4 : ℝ) : ℂ) by norm_num, Complex.add_re,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hc
    exact hc
  rw [hd2_at, hd1_eq, hf_eq]; linear_combination -2 * hcontig

/-- Complex second-order ODE $z y''(z) + 2 y'(z) - 2 y(z) = 0$ for $y = \exp_2$. -/
theorem complexSimplicialExp_two_ode (z : ℂ) :
    z * deriv (deriv (complexSimplicialExp 2)) z + 2 * deriv (complexSimplicialExp 2) z -
      2 * complexSimplicialExp 2 z = 0 := by
  let g : ℂ → ℂ → ℂ := fun b w ↦ Complex.regularizedHGFun 0 {b} (2 * w)
  have hg_step : ∀ b w : ℂ, HasDerivAt (Complex.regularizedHGFun 0 {b})
      (Complex.regularizedHGFun 0 {b + 1} w) w := fun b w ↦ by
    have hdiff := (Complex.analyticOnNhd_regularizedHGFun_zero (b := {b}) w
      (Set.mem_univ w)).differentiableAt
    have hd := Complex.hasSum_deriv_regularizedHGFun (a := 0) (b := {b}) (by simp) w
    have hrhs := Complex.hasSum_regularizedHGFun (a := 0) (b := {b + 1}) (by simp) w
    have hval : deriv (Complex.regularizedHGFun 0 {b}) w =
        Complex.regularizedHGFun 0 {b + 1} w := hd.unique (hrhs.congr_fun fun n ↦ by
      have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
      rw [Complex.regularizedHGFunCoeff_zero_singleton,
        Complex.regularizedHGFunCoeff_zero_singleton, Nat.factorial_succ,
        show b + ((n + 1 : ℕ) : ℂ) = b + 1 + n by push_cast; ring]
      push_cast; field_simp [hn1])
    exact hval ▸ hdiff.hasDerivAt
  have hg_deriv : ∀ b w : ℂ, HasDerivAt (g b) (2 * g (b + 1) w) w := fun b w ↦
    ((hg_step b (2 * w)).comp w ((hasDerivAt_id w).const_mul 2)).congr_deriv
      (by dsimp only [g]; ring)
  have hf_eq : complexSimplicialExp 2 = g 2 := funext complexSimplicialExp_two_eq_regularizedHGFun
  have hd1_eq : deriv (complexSimplicialExp 2) = fun w ↦ 2 * g 3 w := by
    funext w; rw [hf_eq, (hg_deriv 2 w).deriv, show (2 : ℂ) + 1 = 3 by ring]
  have hd2_at : deriv (deriv (complexSimplicialExp 2)) z = 4 * g 4 z := by
    rw [hd1_eq, ((hg_deriv 3 z).const_mul 2).deriv, show (3 : ℂ) + 1 = 4 by ring]; ring
  have hcontig : g 2 z = 2 * g 3 z + (2 * z) * g 4 z := by
    simpa [g, show (2 : ℂ) + 1 = 3 by ring, show (2 : ℂ) + 2 = 4 by ring] using
      Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (2 : ℂ) (2 * z)
  rw [hd2_at, hd1_eq, hf_eq]; linear_combination -2 * hcontig

/-! ### Deformed exponential Cauchy product and bivariate Narayana generating function -/

/-- The complex deformed simplicial exponential $\exp_d(z \oplus_d w)$. -/
noncomputable def complexSimplicialExpOplus (d : ℕ) (z w : ℂ) : ℂ :=
  ∑' n : ℕ, bivariateHoggattPoly d n z w / (simplitorial d n : ℂ)

/-- Definitional unfolding of `complexSimplicialExpOplus`. -/
theorem complexSimplicialExpOplus_def (d : ℕ) (z w : ℂ) :
    complexSimplicialExpOplus d z w =
      ∑' n : ℕ, bivariateHoggattPoly d n z w / (simplitorial d n : ℂ) := rfl

/-- The real deformed simplicial exponential $\exp_d(x \oplus_d y)$. -/
noncomputable def realSimplicialExpOplus (d : ℕ) (x y : ℝ) : ℝ :=
  ∑' n : ℕ, bivariateHoggattPoly d n x y / (simplitorial d n : ℝ)

/-- Definitional unfolding of `realSimplicialExpOplus`. -/
theorem realSimplicialExpOplus_def (d : ℕ) (x y : ℝ) :
    realSimplicialExpOplus d x y =
      ∑' n : ℕ, bivariateHoggattPoly d n x y / (simplitorial d n : ℝ) := rfl

@[simp, grind =] theorem complexSimplicialExpOplus_zero_left (d : ℕ) (w : ℂ) :
    complexSimplicialExpOplus d 0 w = complexSimplicialExp d w := by
  simp [complexSimplicialExpOplus_def, complexSimplicialExp_def]

@[simp, grind =] theorem complexSimplicialExpOplus_zero_right (d : ℕ) (z : ℂ) :
    complexSimplicialExpOplus d z 0 = complexSimplicialExp d z := by
  simp [complexSimplicialExpOplus_def, complexSimplicialExp_def]

@[simp, grind =] theorem realSimplicialExpOplus_zero_left (d : ℕ) (y : ℝ) :
    realSimplicialExpOplus d 0 y = realSimplicialExp d y := by
  simp [realSimplicialExpOplus_def, realSimplicialExp_def]

@[simp, grind =] theorem realSimplicialExpOplus_zero_right (d : ℕ) (x : ℝ) :
    realSimplicialExpOplus d x 0 = realSimplicialExp d x := by
  simp [realSimplicialExpOplus_def, realSimplicialExp_def]

/-- Real-complex compatibility for `SimplicialExpOplus`. -/
theorem complexSimplicialExpOplus_ofReal (d : ℕ) (x y : ℝ) :
    complexSimplicialExpOplus d (x : ℂ) (y : ℂ) = (realSimplicialExpOplus d x y : ℂ) := by
  rw [complexSimplicialExpOplus_def, realSimplicialExpOplus_def, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  have hb := map_bivariateHoggattPoly Complex.ofRealHom d n x y
  rw [Complex.ofReal_div, Complex.ofReal_natCast]; exact congrArg (· / _) hb.symm

private lemma sum_range_simplitorial_inv_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (d n : ℕ) (x y : R) :
    (∑ j ∈ Finset.range (n + 1),
      (x ^ j * algebraMap ℚ R ((simplitorial d j : ℚ)⁻¹)) *
        (y ^ (n - j) * algebraMap ℚ R ((simplitorial d (n - j) : ℚ)⁻¹))) =
      bivariateHoggattPoly d n x y * algebraMap ℚ R ((simplitorial d n : ℚ)⁻¹) := by
  rw [← Finset.sum_range_reflect, bivariateHoggattPoly_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsn : (simplitorial d n : ℚ) ≠ 0 := cast_simplitorial_field_ne_zero d n
  have hsk : (simplitorial d k : ℚ) ≠ 0 := cast_simplitorial_field_ne_zero d k
  have hsnk : (simplitorial d (n - k) : ℚ) ≠ 0 := cast_simplitorial_field_ne_zero d (n - k)
  have hrat : ((simplitorial d (n - k) : ℚ)⁻¹) * ((simplitorial d k : ℚ)⁻¹) =
      hoggattBinom d n k * ((simplitorial d n : ℚ)⁻¹) := by
    rw [hoggattBinom_of_le hkn]; field_simp [hsn, hsk, hsnk]
  rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hkn]
  calc (x ^ (n - k) * algebraMap ℚ R ((simplitorial d (n - k) : ℚ)⁻¹)) *
        (y ^ k * algebraMap ℚ R ((simplitorial d k : ℚ)⁻¹))
      = algebraMap ℚ R (((simplitorial d (n - k) : ℚ)⁻¹) * ((simplitorial d k : ℚ)⁻¹)) *
          x ^ (n - k) * y ^ k := by rw [map_mul]; ring
    _ = algebraMap ℚ R (hoggattBinom d n k) * x ^ (n - k) * y ^ k *
          algebraMap ℚ R ((simplitorial d n : ℚ)⁻¹) := by rw [hrat, map_mul]; ring

/-- Formal power series multiplication law for `simplicialExpSeries` under `PowerSeries.rescale`. -/
theorem simplicialExpSeries_rescale_mul {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) (x y : R) :
    PowerSeries.rescale x (simplicialExpSeries d : PowerSeries R) *
        PowerSeries.rescale y (simplicialExpSeries d : PowerSeries R) =
      PowerSeries.mk fun n ↦
        bivariateHoggattPoly d n x y * algebraMap ℚ R ((simplitorial d n : ℚ)⁻¹) := by
  ext n; rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j l ↦ PowerSeries.coeff j (PowerSeries.rescale x (simplicialExpSeries d)) *
        PowerSeries.coeff l (PowerSeries.rescale y (simplicialExpSeries d)))]
  simp_rw [PowerSeries.coeff_rescale, coeff_simplicialExpSeries]
  exact sum_range_simplitorial_inv_mul d n x y

/-- Cauchy-product series convergence to $\exp_d(z) \exp_d(w)$ on $\mathbb{C}$ ($d \ge 1$). -/
theorem hasSum_complexSimplicialExpOplus {d : ℕ} (hd : 1 ≤ d) (z w : ℂ) :
    HasSum (fun n : ℕ ↦ bivariateHoggattPoly d n z w / (simplitorial d n : ℂ))
      (complexSimplicialExp d z * complexSimplicialExp d w) := by
  have hcauchy := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_complexSimplicialExp_term hd z) (summable_norm_complexSimplicialExp_term hd w)
  rw [← complexSimplicialExp_def, ← complexSimplicialExp_def] at hcauchy
  exact hcauchy.congr_fun fun n ↦ by
    simpa [div_eq_mul_inv] using (sum_range_simplitorial_inv_mul d n z w).symm

/-- Product formula $\exp_d(z) \exp_d(w) = \exp_d(z \oplus_d w)$ on $\mathbb{C}$ ($d \ge 1$). -/
theorem complexSimplicialExp_mul {d : ℕ} (hd : 1 ≤ d) (z w : ℂ) :
    complexSimplicialExp d z * complexSimplicialExp d w = complexSimplicialExpOplus d z w :=
  (hasSum_complexSimplicialExpOplus hd z w).tsum_eq.symm

/-- Cauchy-product series convergence to $\exp_d(x) \exp_d(y)$ on $\mathbb{R}$ ($d \ge 1$). -/
theorem hasSum_realSimplicialExpOplus {d : ℕ} (hd : 1 ≤ d) (x y : ℝ) :
    HasSum (fun n : ℕ ↦ bivariateHoggattPoly d n x y / (simplitorial d n : ℝ))
      (realSimplicialExp d x * realSimplicialExp d y) := by
  have hcauchy := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_realSimplicialExp_term hd x) (summable_norm_realSimplicialExp_term hd y)
  rw [← realSimplicialExp_def, ← realSimplicialExp_def] at hcauchy
  exact hcauchy.congr_fun fun n ↦ by
    simpa [div_eq_mul_inv] using (sum_range_simplitorial_inv_mul d n x y).symm

/-- Product formula $\exp_d(x) \exp_d(y) = \exp_d(x \oplus_d y)$ on $\mathbb{R}$ ($d \ge 1$). -/
theorem realSimplicialExp_mul {d : ℕ} (hd : 1 ≤ d) (x y : ℝ) :
    realSimplicialExp d x * realSimplicialExp d y = realSimplicialExpOplus d x y :=
  (hasSum_realSimplicialExpOplus hd x y).tsum_eq.symm

/-- Exponential generating function of `bivariateHoggattPoly` on $\mathbb{R}$ ($d \ge 1$). -/
theorem hasSum_bivariateHoggattPoly_mul_pow {d : ℕ} (hd : 1 ≤ d) (x y t : ℝ) :
    HasSum (fun n : ℕ ↦ bivariateHoggattPoly d n x y * t ^ n / (simplitorial d n : ℝ))
      (realSimplicialExp d (x * t) * realSimplicialExp d (y * t)) :=
  (hasSum_realSimplicialExpOplus hd (x * t) (y * t)).congr_fun fun n ↦ by
    rw [bivariateHoggattPoly_mul]

/-- Complex exponential generating function of `bivariateHoggattPoly` ($d \ge 1$). -/
theorem hasSum_complex_bivariateHoggattPoly_mul_pow {d : ℕ} (hd : 1 ≤ d) (z w t : ℂ) :
    HasSum (fun n : ℕ ↦ bivariateHoggattPoly d n z w * t ^ n / (simplitorial d n : ℂ))
      (complexSimplicialExp d (z * t) * complexSimplicialExp d (w * t)) :=
  (hasSum_complexSimplicialExpOplus hd (z * t) (w * t)).congr_fun fun n ↦ by
    rw [bivariateHoggattPoly_mul]

/-- Generating function of the bivariate Narayana polynomials ($d = 2$) for $x, y, t > 0$. -/
theorem hasSum_bivariateNarayana_generating {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ bivariateHoggattPoly 2 n x y * t ^ n / (simplitorial 2 n : ℝ))
      ((Real.besselI 1 (2 * Real.sqrt (2 * x * t)) / Real.sqrt (2 * x * t)) *
        (Real.besselI 1 (2 * Real.sqrt (2 * y * t)) / Real.sqrt (2 * y * t))) := by
  have h := hasSum_bivariateHoggattPoly_mul_pow (by omega : 1 ≤ 2) x y t
  rwa [realSimplicialExp_two_of_pos (mul_pos hx ht), realSimplicialExp_two_of_pos (mul_pos hy ht),
    ← mul_assoc 2 x t, ← mul_assoc 2 y t] at h

/-- Infinite-sum form of the bivariate Narayana generating function for $x, y, t > 0$. -/
theorem bivariateNarayana_generating_tsum {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    ((Real.besselI 1 (2 * Real.sqrt (2 * x * t)) / Real.sqrt (2 * x * t)) *
      (Real.besselI 1 (2 * Real.sqrt (2 * y * t)) / Real.sqrt (2 * y * t))) =
      ∑' n : ℕ, bivariateHoggattPoly 2 n x y * t ^ n / (simplitorial 2 n : ℝ) :=
  (hasSum_bivariateNarayana_generating hx hy ht).tsum_eq.symm

/-- Counterexample at $d = 3, x = y = t = 1$ to the denominator typo $\langle n \rangle_d!$ in the
bivariate Narayana generating function. -/
theorem bivariateNarayana_generating_source_typo_counterexample :
    ((Real.besselI 1 (2 * Real.sqrt (2 * 1 * 1)) / Real.sqrt (2 * 1 * 1)) *
      (Real.besselI 1 (2 * Real.sqrt (2 * 1 * 1)) / Real.sqrt (2 * 1 * 1))) ≠
      ∑' n : ℕ, bivariateHoggattPoly 2 n (1 : ℝ) 1 * (1 : ℝ) ^ n / (simplitorial 3 n : ℝ) := by
  have ha := hasSum_bivariateNarayana_generating zero_lt_one zero_lt_one zero_lt_one
  have hpoly_nonneg : ∀ n : ℕ, 0 ≤ bivariateHoggattPoly 2 n (1 : ℝ) 1 := fun n ↦ by
    rw [bivariateHoggattPoly_def]; refine Finset.sum_nonneg fun k _ ↦ ?_
    have hq : (0 : ℝ) ≤ algebraMap ℚ ℝ (hoggattBinom 2 n k) := by
      rw [eq_ratCast]; exact Rat.cast_nonneg.mpr (hoggattBinom_nonneg 2 n k)
    positivity
  have hsimp_le : ∀ n : ℕ, simplitorial 2 n ≤ simplitorial 3 n := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [simplitorial_succ, simplitorial_succ]; refine Nat.mul_le_mul ih ?_
      rw [simplicialNumber_succ_right m (by omega : 1 ≤ 3)]; exact Nat.le_add_left _ _
  have hle : ∀ n : ℕ,
      bivariateHoggattPoly 2 n (1 : ℝ) 1 * (1 : ℝ) ^ n / (simplitorial 3 n : ℝ) ≤
        bivariateHoggattPoly 2 n (1 : ℝ) 1 * (1 : ℝ) ^ n / (simplitorial 2 n : ℝ) := fun n ↦ by
    rw [one_pow, mul_one]
    exact div_le_div_of_nonneg_left (hpoly_nonneg n)
      (Nat.cast_pos.mpr (simplitorial_pos 2 n)) (Nat.cast_le.mpr (hsimp_le n))
  have hb_sum : Summable (fun n : ℕ ↦
      bivariateHoggattPoly 2 n (1 : ℝ) 1 * (1 : ℝ) ^ n / (simplitorial 3 n : ℝ)) :=
    Summable.of_nonneg_of_le
      (fun n ↦ div_nonneg (by rw [one_pow, mul_one]; exact hpoly_nonneg n)
        (Nat.cast_nonneg (simplitorial 3 n))) hle ha.summable
  have hlt2 : bivariateHoggattPoly 2 2 (1 : ℝ) 1 * (1 : ℝ) ^ 2 / (simplitorial 3 2 : ℝ) <
      bivariateHoggattPoly 2 2 (1 : ℝ) 1 * (1 : ℝ) ^ 2 / (simplitorial 2 2 : ℝ) := by
    have hp2 : bivariateHoggattPoly 2 2 (1 : ℝ) 1 = 5 := by
      rw [bivariateHoggattPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, hoggattBinom_zero_right, hoggattBinom_self,
        hoggattBinom_one_right (by omega : 1 ≤ 2),
        show simplicialNumber 2 2 = 3 by decide]
      norm_num
    rw [hp2, show simplitorial 3 2 = 4 by decide, show simplitorial 2 2 = 3 by decide]; norm_num
  exact (hasSum_lt hle hlt2 hb_sum.hasSum ha).ne'

/-! ### 2. Simplicial $d$-polytopic hypergeometric series ${}_r\sigma_s^d$ -/

/-- The $n$-th coefficient of the simplicial hypergeometric series ${}_r\sigma_s^d(a; b; z)$. -/
noncomputable def simplicialHypergeomCoeff {K : Type*} [Field K] [CharZero K] {r s : ℕ}
    (d : ℕ) (a : Fin r → K) (b : Fin s → K) (z : K) (n : ℕ) : K :=
  ((∏ i : Fin r, simplicialPochhammer d (a i) n) * z ^ n) /
    ((∏ j : Fin s, simplicialPochhammer d (b j) n) * (simplitorial d n : K))

/-- Definitional unfolding of `simplicialHypergeomCoeff`. -/
theorem simplicialHypergeomCoeff_def {K : Type*} [Field K] [CharZero K] {r s : ℕ}
    (d : ℕ) (a : Fin r → K) (b : Fin s → K) (z : K) (n : ℕ) :
    simplicialHypergeomCoeff d a b z n =
      ((∏ i : Fin r, simplicialPochhammer d (a i) n) * z ^ n) /
        ((∏ j : Fin s, simplicialPochhammer d (b j) n) * (simplitorial d n : K)) := rfl

@[simp, grind =] theorem simplicialHypergeomCoeff_zero {K : Type*} [Field K] [CharZero K] {r s : ℕ}
    (d : ℕ) (a : Fin r → K) (b : Fin s → K) (z : K) :
    simplicialHypergeomCoeff d a b z 0 = 1 := by simp [simplicialHypergeomCoeff_def]

@[simp, grind =] theorem simplicialHypergeomCoeff_zero_arg {K : Type*} [Field K] [CharZero K]
    {r s : ℕ} (d : ℕ) (a : Fin r → K) (b : Fin s → K) {n : ℕ} (hn : n ≠ 0) :
    simplicialHypergeomCoeff d a b 0 n = 0 := by simp [simplicialHypergeomCoeff_def, zero_pow hn]

/-- The simplicial $d$-polytopic hypergeometric series ${}_r\sigma_s^d(a; b; z)$. -/
noncomputable def simplicialHypergeom {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    {r s : ℕ} (d : ℕ) (a : Fin r → K) (b : Fin s → K) (z : K) : K :=
  ∑' n : ℕ, simplicialHypergeomCoeff d a b z n

/-- Definitional unfolding of `simplicialHypergeom`. -/
theorem simplicialHypergeom_def {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    {r s : ℕ} (d : ℕ) (a : Fin r → K) (b : Fin s → K) (z : K) :
    simplicialHypergeom d a b z = ∑' n : ℕ, simplicialHypergeomCoeff d a b z n := rfl

@[simp, grind =] theorem simplicialHypergeom_zero {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] {r s : ℕ} (d : ℕ) (a : Fin r → K) (b : Fin s → K) :
    simplicialHypergeom d a b 0 = 1 := by
  rw [simplicialHypergeom_def, tsum_eq_single 0
    (fun n hn ↦ simplicialHypergeomCoeff_zero_arg d a b hn), simplicialHypergeomCoeff_zero]

/-- Invariance of `simplicialHypergeomCoeff` under permuting the upper parameters. -/
theorem simplicialHypergeomCoeff_comp_perm_upper {K : Type*} [Field K] [CharZero K] {r s : ℕ}
    (d : ℕ) (a : Fin r → K) (b : Fin s → K) (z : K) (n : ℕ) (σ : Equiv.Perm (Fin r)) :
    simplicialHypergeomCoeff d (a ∘ σ) b z n = simplicialHypergeomCoeff d a b z n := by
  simp only [simplicialHypergeomCoeff_def, Function.comp_apply]
  rw [Equiv.prod_comp σ (fun i ↦ simplicialPochhammer d (a i) n)]

/-- Invariance of `simplicialHypergeomCoeff` under permuting the lower parameters. -/
theorem simplicialHypergeomCoeff_comp_perm_lower {K : Type*} [Field K] [CharZero K] {r s : ℕ}
    (d : ℕ) (a : Fin r → K) (b : Fin s → K) (z : K) (n : ℕ) (τ : Equiv.Perm (Fin s)) :
    simplicialHypergeomCoeff d a (b ∘ τ) z n = simplicialHypergeomCoeff d a b z n := by
  simp only [simplicialHypergeomCoeff_def, Function.comp_apply]
  rw [Equiv.prod_comp τ (fun j ↦ simplicialPochhammer d (b j) n)]

/-- Field homomorphisms commute with `simplicialHypergeomCoeff`. -/
theorem map_simplicialHypergeomCoeff {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) {r s : ℕ} (d : ℕ) (a : Fin r → K) (b : Fin s → K) (z : K) (n : ℕ) :
    f (simplicialHypergeomCoeff d a b z n) =
      simplicialHypergeomCoeff d (f ∘ a) (f ∘ b) (f z) n := by
  simp [simplicialHypergeomCoeff_def, map_div₀, map_prod, map_simplicialPochhammer]

/-- Real-complex compatibility for `simplicialHypergeom`. -/
theorem complex_simplicialHypergeom_ofReal {r s : ℕ} (d : ℕ) (a : Fin r → ℝ) (b : Fin s → ℝ)
    (x : ℝ) : simplicialHypergeom d (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ)) (x : ℂ) =
      Complex.ofReal (simplicialHypergeom d a b x) := by
  rw [simplicialHypergeom_def, simplicialHypergeom_def, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ (map_simplicialHypergeomCoeff Complex.ofRealHom d a b x n).symm

/-- At $d = 1$, `simplicialHypergeomCoeff` reduces to `Hypergeometric.generalizedCoeff`. -/
@[simp, grind =] theorem simplicialHypergeomCoeff_one_left {K : Type*} [Field K] [CharZero K]
    {r s : ℕ} (a : Fin r → K) (b : Fin s → K) (z : K) (n : ℕ) :
    simplicialHypergeomCoeff 1 a b z n = Hypergeometric.generalizedCoeff a b z n := by
  rw [simplicialHypergeomCoeff_def, Hypergeometric.generalizedCoeff_def, simplitorial_one_left,
    mul_comm _ (n.factorial : K)]; simp_rw [simplicialPochhammer_one_left]

/-- At dimension $d = 1$, ${}_r\sigma_s^1(a; b; z)$ equals ${}_r F_s(a; b; z)$. -/
@[simp, grind =] theorem simplicialHypergeom_one_left {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] {r s : ℕ} (a : Fin r → K) (b : Fin s → K) (z : K) :
    simplicialHypergeom 1 a b z = Hypergeometric.generalized a b z := by
  rw [simplicialHypergeom_def, Hypergeometric.generalized_def]
  simp_rw [simplicialHypergeomCoeff_one_left]

@[simp, grind =] theorem simplicialHypergeomCoeff_empty {K : Type*} [Field K] [CharZero K]
    (d : ℕ) (z : K) (n : ℕ) :
    simplicialHypergeomCoeff d ![] ![] z n = z ^ n / (simplitorial d n : K) := by
  simp [simplicialHypergeomCoeff_def]

/-- Empty-parameter identity $\exp_d(x) = {}_0\sigma_0^d(-; -; x)$ on $\mathbb{R}$. -/
theorem realSimplicialExp_eq_simplicialHypergeom (d : ℕ) (x : ℝ) :
    realSimplicialExp d x = simplicialHypergeom (r := 0) (s := 0) d ![] ![] x := by
  rw [realSimplicialExp_def, simplicialHypergeom_def]; simp_rw [simplicialHypergeomCoeff_empty]

/-- Empty-parameter identity $\exp_d(z) = {}_0\sigma_0^d(-; -; z)$ on $\mathbb{C}$. -/
theorem complexSimplicialExp_eq_simplicialHypergeom (d : ℕ) (z : ℂ) :
    complexSimplicialExp d z = simplicialHypergeom (r := 0) (s := 0) d ![] ![] z := by
  rw [complexSimplicialExp_def, simplicialHypergeom_def]; simp_rw [simplicialHypergeomCoeff_empty]

/-- Identity ${}_0\sigma_0^d(-; -; z) = {}_0 F_{d-1}(; 2, \dots, d; d!\, z)$ for $d \ge 1$. -/
theorem simplicialHypergeom_empty_eq_generalized {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] {d : ℕ} (hd : 1 ≤ d) (z : K) :
    simplicialHypergeom (r := 0) (s := 0) d ![] ![] z =
      Hypergeometric.generalized (p := 0) (q := d - 1) ![]
        (fun j : Fin (d - 1) ↦ ((j.1 + 2 : ℕ) : K)) ((d.factorial : K) * z) := by
  rw [simplicialHypergeom_def, Hypergeometric.generalized_def]
  exact tsum_congr fun n ↦ by
    rw [simplicialHypergeomCoeff_empty, simplicialExp_term_eq_generalizedCoeff hd z n]

/-! ### Kummer-type series ${}_1\sigma_1^d(1; n + 1; z)$ and exponential tail identities -/

/-- When the upper parameter is $1$, the $k$-th term of ${}_1\sigma_1^d(1; b; z)$ is
$z^k / (b)_{d, k}$. -/
theorem simplicialHypergeomCoeff_one_singleton {K : Type*} [Field K] [CharZero K]
    (d : ℕ) (b z : K) (k : ℕ) :
    simplicialHypergeomCoeff d ![1] ![b] z k = z ^ k / simplicialPochhammer d b k := by
  have hsk : (simplitorial d k : K) ≠ 0 := cast_simplitorial_field_ne_zero d k
  rw [simplicialHypergeomCoeff_def, Fin.prod_univ_one, Fin.prod_univ_one, Matrix.cons_val_zero,
    Matrix.cons_val_zero, simplicialPochhammer_one_arg, mul_comm (simplicialPochhammer d b k),
    mul_div_mul_left _ _ hsk]

/-- Ratio formula for the $k$-th term of ${}_1\sigma_1^d(1; n + 1; z)$. -/
theorem simplicialHypergeomCoeff_one_natCast_succ {K : Type*} [Field K] [CharZero K]
    (d n : ℕ) (z : K) (k : ℕ) :
    simplicialHypergeomCoeff d ![1] ![(n : K) + 1] z k =
      (simplitorial d n : K) * z ^ k / (simplitorial d (n + k) : K) := by
  have hsn : (simplitorial d n : K) ≠ 0 := cast_simplitorial_field_ne_zero d n
  have hsnk : (simplitorial d (n + k) : K) ≠ 0 := cast_simplitorial_field_ne_zero d (n + k)
  have hpoc := simplicialPochhammer_natCast_succ_mul_simplitorial (R := K) d n k
  have hpoc_ne : simplicialPochhammer d ((n : K) + 1) k ≠ 0 := left_ne_zero_of_mul (hpoc ▸ hsnk)
  rw [simplicialHypergeomCoeff_one_singleton, ← hpoc]; field_simp [hsn, hpoc_ne]

private lemma norm_simplitorial_div_simplitorial_add_le {𝕂 : Type*} [RCLike 𝕂] {d : ℕ}
    (hd : 1 ≤ d) (n k : ℕ) :
    ‖(simplitorial d n : 𝕂) / (simplitorial d (n + k) : 𝕂)‖ ≤
      (simplitorial d n : ℝ) / (k.factorial : ℝ) := by
  rw [norm_div, RCLike.norm_natCast, RCLike.norm_natCast]
  have hle : k.factorial ≤ simplitorial d (n + k) :=
    (Nat.factorial_le (Nat.le_add_left k n)).trans (factorial_le_simplitorial hd (n + k))
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg (simplitorial d n))
    (Nat.cast_pos.mpr k.factorial_pos) (Nat.cast_le.mpr hle)

private lemma summable_norm_simplicialHypergeomCoeff_one_natCast_succ {𝕂 : Type*} [RCLike 𝕂]
    {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (z : 𝕂) :
    Summable (fun k : ℕ ↦ ‖simplicialHypergeomCoeff d ![1] ![(n : 𝕂) + 1] z k‖) := by
  refine (summable_norm_of_le_div_factorial (𝕂 := 𝕂)
    (norm_simplitorial_div_simplitorial_add_le hd n) z).congr fun k ↦ ?_
  rw [simplicialHypergeomCoeff_one_natCast_succ, div_mul_eq_mul_div]

/-- Absolute summability of ${}_1\sigma_1^d(1; n + 1; z)$ on $\mathbb{C}$ ($d \ge 1$). -/
theorem summable_norm_simplicialHypergeomCoeff_one_natCast_succ_complex {d : ℕ} (hd : 1 ≤ d)
    (n : ℕ) (z : ℂ) :
    Summable (fun k : ℕ ↦ ‖simplicialHypergeomCoeff d ![1] ![(n : ℂ) + 1] z k‖) :=
  summable_norm_simplicialHypergeomCoeff_one_natCast_succ hd n z

/-- Absolute summability of ${}_1\sigma_1^d(1; n + 1; x)$ on $\mathbb{R}$ ($d \ge 1$). -/
theorem summable_norm_simplicialHypergeomCoeff_one_natCast_succ_real {d : ℕ} (hd : 1 ≤ d)
    (n : ℕ) (x : ℝ) :
    Summable (fun k : ℕ ↦ ‖simplicialHypergeomCoeff d ![1] ![(n : ℝ) + 1] x k‖) :=
  summable_norm_simplicialHypergeomCoeff_one_natCast_succ hd n x

/-- Series convergence to ${}_1\sigma_1^d(1; n + 1; z)$ on $\mathbb{C}$ ($d \ge 1$). -/
theorem hasSum_complex_simplicialHypergeom_one_natCast_succ {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ z ^ k / simplicialPochhammer d ((n : ℂ) + 1) k)
      (simplicialHypergeom d ![1] ![(n : ℂ) + 1] z) := by
  rw [simplicialHypergeom_def]
  exact (summable_norm_simplicialHypergeomCoeff_one_natCast_succ_complex hd n z).of_norm.hasSum
    |>.congr_fun fun k ↦ by rw [simplicialHypergeomCoeff_one_singleton]

/-- Series convergence to ${}_1\sigma_1^d(1; n + 1; x)$ on $\mathbb{R}$ ($d \ge 1$). -/
theorem hasSum_real_simplicialHypergeom_one_natCast_succ {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / simplicialPochhammer d ((n : ℝ) + 1) k)
      (simplicialHypergeom d ![1] ![(n : ℝ) + 1] x) := by
  rw [simplicialHypergeom_def]
  exact (summable_norm_simplicialHypergeomCoeff_one_natCast_succ_real hd n x).of_norm.hasSum
    |>.congr_fun fun k ↦ by rw [simplicialHypergeomCoeff_one_singleton]

private lemma analyticOnNhd_simplicialHypergeom_one_natCast_succ {𝕂 : Type*} [RCLike 𝕂] {d : ℕ}
    (hd : 1 ≤ d) (n : ℕ) :
    AnalyticOnNhd 𝕂 (simplicialHypergeom d ![1] ![(n : 𝕂) + 1]) Set.univ := by
  have han := analyticOnNhd_tsum_of_norm_le_div_factorial (𝕂 := 𝕂)
    (norm_simplitorial_div_simplitorial_add_le hd n)
  have heq : (fun z : 𝕂 ↦ ∑' k : ℕ,
      ((simplitorial d n : 𝕂) / (simplitorial d (n + k) : 𝕂)) * z ^ k) =
      simplicialHypergeom d ![1] ![(n : 𝕂) + 1] :=
    funext fun z ↦ by
      rw [simplicialHypergeom_def]
      exact tsum_congr fun k ↦ by rw [simplicialHypergeomCoeff_one_natCast_succ, div_mul_eq_mul_div]
  rwa [heq] at han

/-- For $d \ge 1$ and $n \in \mathbb{N}$, $z \mapsto {}_1\sigma_1^d(1; n + 1; z)$ is entire. -/
theorem analyticOnNhd_complex_simplicialHypergeom_one_natCast_succ {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    AnalyticOnNhd ℂ (simplicialHypergeom d ![1] ![(n : ℂ) + 1]) Set.univ :=
  analyticOnNhd_simplicialHypergeom_one_natCast_succ hd n

/-- Complex differentiability of $z \mapsto {}_1\sigma_1^d(1; n + 1; z)$ for $d \ge 1$. -/
theorem differentiable_complex_simplicialHypergeom_one_natCast_succ {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    Differentiable ℂ (simplicialHypergeom d ![1] ![(n : ℂ) + 1]) :=
  fun z ↦ (analyticOnNhd_complex_simplicialHypergeom_one_natCast_succ hd n z
    (Set.mem_univ z)).differentiableAt

/-- Real-analyticity of $x \mapsto {}_1\sigma_1^d(1; n + 1; x)$ on $\mathbb{R}$ for $d \ge 1$. -/
theorem analyticOnNhd_real_simplicialHypergeom_one_natCast_succ {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    AnalyticOnNhd ℝ (simplicialHypergeom d ![1] ![(n : ℝ) + 1]) Set.univ :=
  analyticOnNhd_simplicialHypergeom_one_natCast_succ hd n

/-- Smoothness ($C^\omega$) of $x \mapsto {}_1\sigma_1^d(1; n + 1; x)$ on $\mathbb{R}$
($d \ge 1$). -/
theorem contDiff_real_simplicialHypergeom_one_natCast_succ {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ContDiff ℝ ⊤ (simplicialHypergeom d ![1] ![(n : ℝ) + 1]) :=
  (analyticOnNhd_real_simplicialHypergeom_one_natCast_succ hd n).contDiff

/-- At $z = 0$, ${}_1\sigma_1^d(1; m + 1; 0) = 1 \ne 0$. -/
theorem simplicialHypergeom_one_natCast_succ_zero_ne_zero {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] (d m : ℕ) :
    simplicialHypergeom d ![1] ![(m : K) + 1] 0 ≠ 0 := by
  rw [simplicialHypergeom_zero]; exact one_ne_zero

/-- For $d \ge 1$ and $m \in \mathbb{N}$, there exists $r > 0$ such that
${}_1\sigma_1^d(1; m + 1; t) \ne 0$ for all $t \in \mathbb{C}$ with $\|t\| < r$. -/
theorem exists_pos_forall_simplicialHypergeom_one_natCast_succ_ne_zero {d : ℕ} (hd : 1 ≤ d)
    (m : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℂ, ‖t‖ < r → simplicialHypergeom d ![1] ![(m : ℂ) + 1] t ≠ 0 := by
  have han := analyticOnNhd_complex_simplicialHypergeom_one_natCast_succ hd m 0 (Set.mem_univ 0)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (han.continuousAt.eventually_ne (simplicialHypergeom_one_natCast_succ_zero_ne_zero d m))
  exact ⟨r, hr, fun t ht ↦ hball (by simpa [Metric.mem_ball, dist_zero_right] using ht)⟩

private lemma tsum_pow_div_simplitorial_sub_range {𝕂 : Type*} [RCLike 𝕂] {d : ℕ} (hd : 1 ≤ d)
    (n : ℕ) (z : 𝕂) :
    (∑' k : ℕ, z ^ k / (simplitorial d k : 𝕂)) -
        (∑ k ∈ Finset.range n, z ^ k / (simplitorial d k : 𝕂)) =
      (z ^ n / (simplitorial d n : 𝕂)) *
        ∑' k : ℕ, z ^ k / simplicialPochhammer d ((n : 𝕂) + 1) k := by
  have hsum : Summable (fun k : ℕ ↦ z ^ k / (simplitorial d k : 𝕂)) :=
    Summable.of_norm (by simpa [div_eq_inv_mul] using
      summable_norm_of_le_div_factorial (𝕂 := 𝕂) (norm_inv_simplitorial_le hd) z)
  rw [← hsum.sum_add_tsum_nat_add n, add_sub_cancel_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hsn : (simplitorial d n : 𝕂) ≠ 0 := cast_simplitorial_field_ne_zero d n
  have hsnk : (simplitorial d (n + k) : 𝕂) ≠ 0 := cast_simplitorial_field_ne_zero d (n + k)
  have hpoc := simplicialPochhammer_natCast_succ_mul_simplitorial (R := 𝕂) d n k
  have hpoc_ne : simplicialPochhammer d ((n : 𝕂) + 1) k ≠ 0 := left_ne_zero_of_mul (hpoc ▸ hsnk)
  rw [Nat.add_comm k n, pow_add, ← hpoc]; field_simp [hsn, hpoc_ne]

/-- Exponential tail series identity on $\mathbb{R}$ ($d \ge 1, n \ge 1$). -/
theorem realSimplicialExp_sub_partialSum {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (x : ℝ) :
    realSimplicialExp d x - simplicialExpPartialSum d (n - 1) x =
      (x ^ n / (simplitorial d n : ℝ)) *
        ∑' k : ℕ, x ^ k / simplicialPochhammer d ((n : ℝ) + 1) k := by
  rw [realSimplicialExp_def, real_simplicialExpPartialSum_eq, Nat.sub_add_cancel hn]
  exact tsum_pow_div_simplitorial_sub_range hd n x

/-- Exponential tail hypergeometric identity on $\mathbb{R}$ ($d \ge 1, n \ge 1$). -/
theorem realSimplicialExp_sub_partialSum_eq_simplicialHypergeom {d n : ℕ} (hd : 1 ≤ d)
    (hn : 1 ≤ n) (x : ℝ) :
    realSimplicialExp d x - simplicialExpPartialSum d (n - 1) x =
      (x ^ n / (simplitorial d n : ℝ)) * simplicialHypergeom d ![1] ![(n : ℝ) + 1] x := by
  rw [realSimplicialExp_sub_partialSum hd hn x, simplicialHypergeom_def]; congr 1
  exact tsum_congr fun k ↦ (simplicialHypergeomCoeff_one_singleton d ((n : ℝ) + 1) x k).symm

/-- Exponential tail series identity on $\mathbb{C}$ ($d \ge 1, n \ge 1$). -/
theorem complexSimplicialExp_sub_partialSum {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (z : ℂ) :
    complexSimplicialExp d z - simplicialExpPartialSum d (n - 1) z =
      (z ^ n / (simplitorial d n : ℂ)) *
        ∑' k : ℕ, z ^ k / simplicialPochhammer d ((n : ℂ) + 1) k := by
  rw [complexSimplicialExp_def, complex_simplicialExpPartialSum_eq, Nat.sub_add_cancel hn]
  exact tsum_pow_div_simplitorial_sub_range hd n z

/-- Exponential tail hypergeometric identity on $\mathbb{C}$ ($d \ge 1, n \ge 1$). -/
theorem complexSimplicialExp_sub_partialSum_eq_simplicialHypergeom {d n : ℕ} (hd : 1 ≤ d)
    (hn : 1 ≤ n) (z : ℂ) :
    complexSimplicialExp d z - simplicialExpPartialSum d (n - 1) z =
      (z ^ n / (simplitorial d n : ℂ)) * simplicialHypergeom d ![1] ![(n : ℂ) + 1] z := by
  rw [complexSimplicialExp_sub_partialSum hd hn z, simplicialHypergeom_def]; congr 1
  exact tsum_congr fun k ↦ (simplicialHypergeomCoeff_one_singleton d ((n : ℂ) + 1) z k).symm

/-- Closed generalized-hypergeometric formula for ${}_1\sigma_1^d(1; n + 1; x)$ on $\mathbb{R}$
($d \ge 1, n \ge 1, x \ne 0$). -/
theorem simplicialHypergeom_one_natCast_succ {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {x : ℝ}
    (hx : x ≠ 0) :
    simplicialHypergeom d ![1] ![(n : ℝ) + 1] x =
      ((simplitorial d n : ℝ) / x ^ n) *
        (Hypergeometric.generalized ![] (fun j : Fin (d - 1) ↦ ((j.1 + 2 : ℕ) : ℝ))
          ((d.factorial : ℝ) * x) - simplicialExpPartialSum d (n - 1) x) := by
  have htail := realSimplicialExp_sub_partialSum_eq_simplicialHypergeom hd hn x
  rw [realSimplicialExp_eq_generalized hd x] at htail
  have hxn : x ^ n ≠ 0 := pow_ne_zero n hx
  have hsn : (simplitorial d n : ℝ) ≠ 0 := cast_simplitorial_field_ne_zero d n
  rw [htail]; field_simp [hxn, hsn]

/-- Closed generalized-hypergeometric formula for ${}_1\sigma_1^d(1; n + 1; z)$ on $\mathbb{C}$
($d \ge 1, n \ge 1, z \ne 0$). -/
theorem complex_simplicialHypergeom_one_natCast_succ {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {z : ℂ}
    (hz : z ≠ 0) :
    simplicialHypergeom d ![1] ![(n : ℂ) + 1] z =
      ((simplitorial d n : ℂ) / z ^ n) *
        (Hypergeometric.generalized ![] (fun j : Fin (d - 1) ↦ ((j.1 + 2 : ℕ) : ℂ))
          ((d.factorial : ℂ) * z) - simplicialExpPartialSum d (n - 1) z) := by
  have htail := complexSimplicialExp_sub_partialSum_eq_simplicialHypergeom hd hn z
  rw [complexSimplicialExp_eq_generalized hd z] at htail
  have hzn : z ^ n ≠ 0 := pow_ne_zero n hz
  have hsn : (simplitorial d n : ℂ) ≠ 0 := cast_simplitorial_field_ne_zero d n
  rw [htail]; field_simp [hzn, hsn]

end Papers.arxiv_2603_28940
