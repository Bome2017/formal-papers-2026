module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vangapally, Wenhan Wu, Chen Chen,
   Zhishuai Guo, "Communication-Efficient Federated AUC Maximization with Cyclic Client
   Participation", arXiv:2601.01649, https://arxiv.org/abs/2601.01649. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Probability, Without-Replacement Sampling, and Permutation Variance Tools

This module provides finite-`PMF` expectation helpers bridging `PMF.toMeasure` Bochner integrals
with finite weighted sums, inner-product Young/Jensen inequalities, independent-product variance
bounds, exact finite-population without-replacement sampling mean and variance formulas, and
Hoeffding's exact random-permutation mean and variance bounds used throughout the formalization
of *Communication-Efficient Federated AUC Maximization with Cyclic Client Participation*
(`arXiv:2601.01649`).

## Main definitions

* `Papers.arxiv_2601_01649.pmfExp`: scalar expectation under a finite `PMF`.
* `Papers.arxiv_2601_01649.pmfExpVec`: vector expectation in a real normed space under a `PMF`.
* `Papers.arxiv_2601_01649.SubsetCard`: subsets of `Fin G₀` of fixed cardinality `M`.
* `Papers.arxiv_2601_01649.uniformSubsetPMF`: uniform without-replacement client-sampling `PMF`.
* `Papers.arxiv_2601_01649.finPopFactor`: finite-population correction `(G₀ - M) / (M (G₀ - 1))`.

## Main results

* `Papers.arxiv_2601_01649.pmfExp_eq_integral`: bridges `pmfExp` with `PMF.toMeasure` integrals
  (with basic helpers `norm_sub_sq_le_two_mul`, `pmf_toReal_nonneg`, and `pmf_pi_toReal`).
* `Papers.arxiv_2601_01649.pmfExp_pi_norm_sum_sq`: exact variance of independent vector sums.
* `Papers.arxiv_2601_01649.pmfExpVec_uniformSubset_avg`: unbiasedness of without-replacement
  subset averages.
* `Papers.arxiv_2601_01649.pmfExp_uniformSubset_var`: exact finite-population variance identity.
* `Papers.arxiv_2601_01649.pmfExpVec_uniformPerm_avg` and
  `Papers.arxiv_2601_01649.pmfExp_uniformPerm_var_le`: mean and Hoeffding variance bound for
  uniform random-permutation matching.
-/

public section

namespace Papers.arxiv_2601_01649

open scoped BigOperators RealInnerProductSpace
open Cslib.Probability.PMF MeasureTheory

section InnerProductHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weighted Young inequality for real inner products:
`⟪x, y⟫ ≤ ‖x‖² / (2 c) + (c / 2) ‖y‖²` for every `c > 0`. -/
theorem inner_le_young (x y : E) {c : ℝ} (hc : 0 < c) :
    ⟪x, y⟫ ≤ 1 / (2 * c) * ‖x‖ ^ 2 + c / 2 * ‖y‖ ^ 2 := by
  have h0 : 0 ≤ ‖(1 / Real.sqrt c) • x - Real.sqrt c • y‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg c)] at h0
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hmul : (1 / Real.sqrt c) * Real.sqrt c = 1 := by field_simp
  have h1 : (1 / Real.sqrt c * ‖x‖) ^ 2 = (1 / c) * ‖x‖ ^ 2 := by
    rw [mul_pow, div_pow, one_pow, hsq]
  have h2 : (Real.sqrt c * ‖y‖) ^ 2 = c * ‖y‖ ^ 2 := by
    rw [mul_pow, hsq]
  have hcross : 2 * (1 / Real.sqrt c * (Real.sqrt c * ⟪x, y⟫)) = 2 * ⟪x, y⟫ := by
    calc 2 * (1 / Real.sqrt c * (Real.sqrt c * ⟪x, y⟫))
        = 2 * ((1 / Real.sqrt c) * Real.sqrt c) * ⟪x, y⟫ := by ring
      _ = 2 * ⟪x, y⟫ := by rw [hmul, mul_one]
  rw [h1, h2, hcross] at h0
  have hdiv : 1 / (2 * c) = (1 / c) / 2 := by ring
  rw [hdiv]
  linarith

/-- Weighted parallelogram upper bound `‖x + y‖² ≤ (1 + δ) ‖x‖² + (1 + δ⁻¹) ‖y‖²`. -/
theorem norm_add_sq_le_weighted (x y : E) {δ : ℝ} (hδ : 0 < δ) :
    ‖x + y‖ ^ 2 ≤ (1 + δ) * ‖x‖ ^ 2 + (1 + δ⁻¹) * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real]
  have hy := inner_le_young x y (c := δ⁻¹) (inv_pos.mpr hδ)
  have h1 : 1 / (2 * δ⁻¹) = δ / 2 := by field_simp
  rw [h1] at hy
  linarith

/-- Standard two-term squared-norm bound `‖x + y‖² ≤ 2 ‖x‖² + 2 ‖y‖²`. -/
theorem norm_add_sq_le_two_mul (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_sq_le_weighted x y (δ := 1) one_pos
  norm_num at h
  exact h

/-- Standard two-term difference squared-norm bound `‖x - y‖² ≤ 2 ‖x‖² + 2 ‖y‖²`. -/
theorem norm_sub_sq_le_two_mul (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two_mul x (-y)

/-- Standard three-term squared-norm bound `‖x + y + z‖² ≤ 3 (‖x‖² + ‖y‖² + ‖z‖²)`. -/
theorem norm_add_three_sq_le (x y z : E) :
    ‖x + y + z‖ ^ 2 ≤ 3 * ‖x‖ ^ 2 + 3 * ‖y‖ ^ 2 + 3 * ‖z‖ ^ 2 := by
  have h1 := norm_add_sq_le_weighted (x + y) z (δ := 1 / 2) (by positivity)
  have h2 := norm_add_sq_le_two_mul x y
  norm_num at h1
  linarith

/-- Standard four-term squared-norm bound. -/
theorem norm_add_four_sq_le (a b c d : E) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + 4 * ‖c‖ ^ 2 + 4 * ‖d‖ ^ 2 := by
  have h1 : ‖(a + b) + (c + d)‖ ^ 2 ≤ 2 * ‖a + b‖ ^ 2 + 2 * ‖c + d‖ ^ 2 :=
    norm_add_sq_le_two_mul (a + b) (c + d)
  have h2 := norm_add_sq_le_two_mul a b
  have h3 := norm_add_sq_le_two_mul c d
  rw [add_assoc (a + b)]
  linarith

omit [InnerProductSpace ℝ E] in
/-- Finite-sum Cauchy–Schwarz inequality for squared norms:
`‖∑ i ∈ s, x i‖² ≤ s.card * ∑ i ∈ s, ‖x i‖²`. -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (s : Finset ι) (x : ι → E) :
    ‖∑ i ∈ s, x i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 := by
  have htri : ‖∑ i ∈ s, x i‖ ≤ ∑ i ∈ s, ‖x i‖ := norm_sum_le s x
  have hsq : ‖∑ i ∈ s, x i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ i ∈ s, (1 : ℝ) * ‖x i‖) ^ 2 ≤
      (∑ _i ∈ s, (1 : ℝ) ^ 2) * ∑ i ∈ s, ‖x i‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖x i‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact hsq.trans hcs

/-- Three-point inner-product polarization identity:
`2 ⟪b - a, b - v⟫ = ‖b - a‖² + ‖b - v‖² - ‖a - v‖²`. -/
theorem two_mul_inner_sub_eq (a b v : E) :
    2 * ⟪b - a, b - v⟫ = ‖b - a‖ ^ 2 + ‖b - v‖ ^ 2 - ‖a - v‖ ^ 2 := by
  have h : a - v = (b - v) - (b - a) := by abel
  have hsq : ‖a - v‖ ^ 2 = ‖b - v‖ ^ 2 - 2 * ⟪b - v, b - a⟫ + ‖b - a‖ ^ 2 := by
    rw [h, norm_sub_sq_real]
  rw [real_inner_comm (b - a) (b - v)] at hsq
  linarith

end InnerProductHelpers

section PMFExpectation

/-- Scalar expectation of a real-valued function under a `PMF` on a finite type. -/
noncomputable def pmfExp {Ω : Type*} [Fintype Ω] (p : PMF Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω, (p ω).toReal * f ω

/-- Vector expectation of a normed-space-valued function under a `PMF` on a finite type. -/
noncomputable def pmfExpVec {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : PMF Ω) (f : Ω → E) : E :=
  ∑ ω, (p ω).toReal • f ω

/-- Explicit finite-sum formula for `pmfExp`. -/
theorem pmfExp_eq_sum {Ω : Type*} [Fintype Ω] (p : PMF Ω) (f : Ω → ℝ) :
    pmfExp p f = ∑ ω, (p ω).toReal * f ω := by rfl

/-- Explicit finite-sum formula for `pmfExpVec`. -/
theorem pmfExpVec_eq_sum {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : PMF Ω) (f : Ω → E) :
    pmfExpVec p f = ∑ ω, (p ω).toReal • f ω := by rfl

/-- `pmfExp` coincides with the Bochner integral with respect to `p.toMeasure`. -/
theorem pmfExp_eq_integral {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : PMF Ω) (f : Ω → ℝ) :
    pmfExp p f = ∫ ω, f ω ∂p.toMeasure := by
  simp only [pmfExp, PMF.integral_eq_sum, smul_eq_mul]

/-- `pmfExpVec` coincides with the Bochner integral with respect to `p.toMeasure`. -/
theorem pmfExpVec_eq_integral {Ω E : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : PMF Ω) (f : Ω → E) :
    pmfExpVec p f = ∫ ω, f ω ∂p.toMeasure := by
  simp only [pmfExpVec, PMF.integral_eq_sum]

/-- The real masses of a finite `PMF` sum to `1`. -/
theorem sum_pmf_toReal {Ω : Type*} [Fintype Ω] (p : PMF Ω) :
    ∑ ω : Ω, (p ω).toReal = 1 := by
  have h := Cslib.Probability.PMF.sum_affine p 1 0 (fun _ => (0 : ℝ))
  simp only [mul_zero, add_zero, mul_one, zero_mul] at h
  exact h

/-- Each real mass `(p ω).toReal` is nonnegative. -/
theorem pmf_toReal_nonneg {Ω : Type*} (p : PMF Ω) (ω : Ω) : 0 ≤ (p ω).toReal :=
  ENNReal.toReal_nonneg

@[simp]
theorem pmfExp_const {Ω : Type*} [Fintype Ω] (p : PMF Ω) (c : ℝ) :
    pmfExp p (fun _ => c) = c := by
  simp only [pmfExp, ← Finset.sum_mul, sum_pmf_toReal, one_mul]

/-- Scalar expectation of the zero function is `0`. -/
theorem pmfExp_zero {Ω : Type*} [Fintype Ω] (p : PMF Ω) :
    pmfExp p (fun _ => 0) = 0 := pmfExp_const p 0

theorem pmfExp_add {Ω : Type*} [Fintype Ω] (p : PMF Ω) (f g : Ω → ℝ) :
    pmfExp p (fun ω => f ω + g ω) = pmfExp p f + pmfExp p g := by
  simp only [pmfExp, mul_add, Finset.sum_add_distrib]

theorem pmfExp_sub {Ω : Type*} [Fintype Ω] (p : PMF Ω) (f g : Ω → ℝ) :
    pmfExp p (fun ω => f ω - g ω) = pmfExp p f - pmfExp p g := by
  simp only [pmfExp, mul_sub, Finset.sum_sub_distrib]

theorem pmfExp_const_mul {Ω : Type*} [Fintype Ω] (p : PMF Ω) (c : ℝ) (f : Ω → ℝ) :
    pmfExp p (fun ω => c * f ω) = c * pmfExp p f := by
  simp only [pmfExp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

theorem pmfExp_neg {Ω : Type*} [Fintype Ω] (p : PMF Ω) (f : Ω → ℝ) :
    pmfExp p (fun ω => -f ω) = -pmfExp p f := by
  simpa only [neg_one_mul] using pmfExp_const_mul p (-1) f

theorem pmfExp_sum {Ω ι : Type*} [Fintype Ω] (p : PMF Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    pmfExp p (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, pmfExp p (f i) := by
  simp only [pmfExp, Finset.mul_sum]
  exact Finset.sum_comm

@[gcongr]
theorem pmfExp_mono {Ω : Type*} [Fintype Ω] (p : PMF Ω) {f g : Ω → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : pmfExp p f ≤ pmfExp p g := by
  refine Finset.sum_le_sum fun ω _ => ?_
  exact mul_le_mul_of_nonneg_left (h ω) (pmf_toReal_nonneg p ω)

theorem pmfExp_nonneg {Ω : Type*} [Fintype Ω] (p : PMF Ω) {f : Ω → ℝ}
    (h : ∀ ω, 0 ≤ f ω) : 0 ≤ pmfExp p f := by
  simpa only [pmfExp_zero] using pmfExp_mono p h

theorem pmfExp_le_const {Ω : Type*} [Fintype Ω] (p : PMF Ω) {f : Ω → ℝ} {c : ℝ}
    (h : ∀ ω, f ω ≤ c) : pmfExp p f ≤ c := by
  simpa only [pmfExp_const] using pmfExp_mono p h

theorem pmfExp_pure {Ω : Type*} [Fintype Ω] (a : Ω) (f : Ω → ℝ) :
    pmfExp (PMF.pure a) f = f a := by
  classical
  simp only [pmfExp, PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one,
    ENNReal.toReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

theorem pmfExp_map {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (g : α → β) (f : β → ℝ) :
    pmfExp (p.map g) f = pmfExp p (fun a => f (g a)) :=
  Cslib.Probability.PMF.sum_map_mul p g f

theorem pmfExp_bind {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (k : α → PMF β)
    (f : β → ℝ) :
    pmfExp (p.bind k) f = pmfExp p (fun a => pmfExp (k a) f) :=
  Cslib.Probability.PMF.sum_bind_mul p k f

/-- Expectation of a function on an independent pair `p × q` written via `PMF.bind`/`PMF.map`. -/
theorem pmfExp_bind_map_prod {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (q : PMF β)
    (f : α × β → ℝ) :
    pmfExp (p.bind fun a => q.map fun b => (a, b)) f =
      pmfExp p (fun a => pmfExp q (fun b => f (a, b))) := by
  rw [pmfExp_bind]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [pmfExp_map]

/-- Expectation of a single coordinate under a product `PMF.pi`. -/
theorem pmfExp_pi_eval {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (i : ι) (f : α i → ℝ) :
    pmfExp (Cslib.Probability.PMF.pi p) (fun x => f (x i)) = pmfExp (p i) f :=
  Cslib.Probability.PMF.sum_pi_mul_eval p i f

/-- Real mass of `PMF.pi` factors as the product of real coordinate masses. -/
theorem pmf_pi_toReal {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (x : ∀ i, α i) :
    (Cslib.Probability.PMF.pi p x).toReal = ∏ i, (p i (x i)).toReal := by
  simp only [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]

/-- Expectation of a product of coordinate functions under `PMF.pi` factors. -/
theorem pmfExp_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (f : ∀ i, α i → ℝ) :
    pmfExp (Cslib.Probability.PMF.pi p) (fun x => ∏ i, f i (x i)) =
      ∏ i, pmfExp (p i) (f i) := by
  simp only [pmfExp, pmf_pi_toReal, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => (p i a).toReal * f i a)).symm

/-- Inner product commutes with finite vector expectation on the left. -/
theorem inner_pmfExpVec_left {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : PMF Ω) (f : Ω → E) (y : E) :
    ⟪pmfExpVec p f, y⟫ = pmfExp p (fun ω => ⟪f ω, y⟫) := by
  simp only [pmfExpVec, pmfExp, sum_inner, real_inner_smul_left]

/-- Inner product commutes with finite vector expectation on the right. -/
theorem inner_pmfExpVec_right {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : PMF Ω) (x : E) (f : Ω → E) :
    ⟪x, pmfExpVec p f⟫ = pmfExp p (fun ω => ⟪x, f ω⟫) := by
  simp only [pmfExpVec, pmfExp, inner_sum, real_inner_smul_right]

/-- Vector expectation of a constant vector equals that vector. -/
@[simp]
theorem pmfExpVec_const {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : PMF Ω) (c : E) :
    pmfExpVec p (fun _ => c) = c := by
  simp only [pmfExpVec, ← Finset.sum_smul, sum_pmf_toReal, one_smul]

/-- Vector expectation under a point-mass `PMF.pure`. -/
theorem pmfExpVec_pure {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Ω) (f : Ω → E) :
    pmfExpVec (PMF.pure a) f = f a := by
  classical
  simp only [pmfExpVec, PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one,
    ENNReal.toReal_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

theorem pmfExpVec_sub {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : PMF Ω) (f g : Ω → E) :
    pmfExpVec p (fun ω => f ω - g ω) = pmfExpVec p f - pmfExpVec p g := by
  simp only [pmfExpVec, smul_sub, Finset.sum_sub_distrib]

theorem pmfExpVec_add {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : PMF Ω) (f g : Ω → E) :
    pmfExpVec p (fun ω => f ω + g ω) = pmfExpVec p f + pmfExpVec p g := by
  simp only [pmfExpVec, smul_add, Finset.sum_add_distrib]

theorem pmfExpVec_smul {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : PMF Ω) (c : ℝ) (f : Ω → E) :
    pmfExpVec p (fun ω => c • f ω) = c • pmfExpVec p f := by
  simp only [pmfExpVec, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [smul_comm]

/-- Expectation of a pairwise inner product of independent coordinates vanishes when either has
zero mean. -/
theorem pmfExp_pi_inner_eq_zero {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (X : ∀ i, α i → E) {i j : ι} (hij : i ≠ j)
    (hzero : pmfExpVec (p j) (X j) = 0) :
    pmfExp (Cslib.Probability.PMF.pi p) (fun x => ⟪X i (x i), X j (x j)⟫) = 0 := by
  let S : Finset ι := {i, j}
  have hpi : ∀ x : ∀ k, α k,
      (Cslib.Probability.PMF.pi p x).toReal * ⟪X i (x i), X j (x j)⟫ =
      (∏ k ∈ Finset.univ \ S, (p k (x k)).toReal) *
        ((p i (x i)).toReal * ((p j (x j)).toReal * ⟪X i (x i), X j (x j)⟫)) := by
    intro x
    rw [pmf_pi_toReal, ← Finset.prod_sdiff (Finset.subset_univ S)]
    have hS : ∏ k ∈ S, (p k (x k)).toReal = (p i (x i)).toReal * (p j (x j)).toReal := by
      simp only [S, Finset.prod_pair hij]
    rw [hS]
    ring
  -- Factor out coordinate `j` using `Fintype.piFinset` or `Equiv.piSplitAt`.
  let e := Equiv.piSplitAt j α
  rw [pmfExp]
  rw [← e.symm.sum_comp]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ b : ∀ k : {k // k ≠ j}, α k,
      ∑ a : α j, (Cslib.Probability.PMF.pi p (e.symm (a, b))).toReal *
        ⟪X i (e.symm (a, b) i), X j (e.symm (a, b) j)⟫ = 0 := by
    intro b
    have hfactor : ∀ a : α j,
        (Cslib.Probability.PMF.pi p (e.symm (a, b))).toReal =
          (p j a).toReal * ∏ k : {k // k ≠ j}, (p k.1 (b k)).toReal := by
      intro a
      rw [pmf_pi_toReal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · simp only [e, Equiv.piSplitAt_symm_apply, ↓reduceDIte]
      · refine Finset.prod_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun k _ => ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩)
          (fun k hk => ?_)
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp only [e, Equiv.piSplitAt_symm_apply, hkj, ↓reduceDIte]
    have hval_i : ∀ a : α j, e.symm (a, b) i = b ⟨i, hij⟩ := fun a => by
      simp only [e, Equiv.piSplitAt_symm_apply, hij, ↓reduceDIte]
    have hval_j : ∀ a : α j, e.symm (a, b) j = a := fun a => by
      simp only [e, Equiv.piSplitAt_symm_apply, ↓reduceDIte]
    simp_rw [hfactor, hval_i, hval_j]
    have hrearr :
        ∑ a : α j, (p j a).toReal * (∏ k : {k // k ≠ j}, (p k.1 (b k)).toReal) *
          ⟪X i (b ⟨i, hij⟩), X j a⟫ =
        (∏ k : {k // k ≠ j}, (p k.1 (b k)).toReal) *
          ∑ a : α j, (p j a).toReal * ⟪X i (b ⟨i, hij⟩), X j a⟫ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [hrearr]
    have hinner : ∑ a : α j, (p j a).toReal * ⟪X i (b ⟨i, hij⟩), X j a⟫ = 0 := by
      rw [← pmfExp, ← inner_pmfExpVec_right, hzero, inner_zero_right]
    rw [hinner, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun b _ => hterm b

/-- Exact variance identity for sums of independent zero-mean Hilbert-space random vectors. -/
theorem pmfExp_pi_norm_sum_sq {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (X : ∀ i, α i → E)
    (hzero : ∀ i, pmfExpVec (p i) (X i) = 0) :
    pmfExp (Cslib.Probability.PMF.pi p) (fun x => ‖∑ i : ι, X i (x i)‖ ^ 2) =
      ∑ i : ι, pmfExp (p i) (fun a => ‖X i a‖ ^ 2) := by
  have hexp : ∀ x : ∀ i, α i,
      ‖∑ i : ι, X i (x i)‖ ^ 2 =
        ∑ i : ι, ∑ j : ι, ⟪X i (x i), X j (x j)⟫ := by
    intro x
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
  simp_rw [hexp, pmfExp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp_rw [real_inner_self_eq_norm_sq]
    exact pmfExp_pi_eval p i (fun a => ‖X i a‖ ^ 2)
  · intro j _ hji
    exact pmfExp_pi_inner_eq_zero p X hji.symm (hzero j)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Expectation of `‖(n⁻¹) • ∑ i, X_i‖²` is bounded by `σ² / n` when each `X_i` is independent,
zero-mean, and has second moment `≤ σ²`. -/
theorem pmfExp_pi_norm_avg_sq_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (X : ∀ i, α i → E) {σ : ℝ}
    (hzero : ∀ i, pmfExpVec (p i) (X i) = 0)
    (hvar : ∀ i, pmfExp (p i) (fun a => ‖X i a‖ ^ 2) ≤ σ ^ 2) :
    pmfExp (Cslib.Probability.PMF.pi p)
      (fun x => ‖((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, X i (x i)‖ ^ 2) ≤
      σ ^ 2 / (Fintype.card ι : ℝ) := by
  by_cases hcard : Fintype.card ι = 0
  · simp only [hcard, Nat.cast_zero, inv_zero, zero_smul, norm_zero, zero_pow two_ne_zero,
      pmfExp_zero, div_zero, le_refl]
  · have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hnorm : ∀ x : ∀ i, α i,
        ‖((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, X i (x i)‖ ^ 2 =
          ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ‖∑ i : ι, X i (x i)‖ ^ 2 := fun x => by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), mul_pow]
    simp_rw [hnorm]
    rw [pmfExp_const_mul, pmfExp_pi_norm_sum_sq p X hzero]
    have hsum : ∑ i : ι, pmfExp (p i) (fun a => ‖X i a‖ ^ 2) ≤
        (Fintype.card ι : ℝ) * σ ^ 2 := by
      calc ∑ i : ι, pmfExp (p i) (fun a => ‖X i a‖ ^ 2)
          ≤ ∑ _i : ι, σ ^ 2 := Finset.sum_le_sum fun i _ => hvar i
        _ = (Fintype.card ι : ℝ) * σ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ∑ i : ι, pmfExp (p i) (fun a => ‖X i a‖ ^ 2)
        ≤ ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ((Fintype.card ι : ℝ) * σ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = σ ^ 2 / (Fintype.card ι : ℝ) := by field_simp

/-- Finite sum distributes through vector expectation. -/
theorem pmfExpVec_sum {Ω ι E : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : PMF Ω) (s : Finset ι) (f : ι → Ω → E) :
    pmfExpVec p (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, pmfExpVec p (f i) := by
  simp only [pmfExpVec, Finset.smul_sum]
  rw [Finset.sum_comm]

/-- Marginal vector expectation of a single coordinate under a finite product `PMF.pi`. -/
theorem pmfExpVec_pi_eval {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (i : ι) (f : α i → E) :
    pmfExpVec (Cslib.Probability.PMF.pi p) (fun x => f (x i)) = pmfExpVec (p i) f := by
  let e := Equiv.piSplitAt i α
  rw [pmfExpVec, ← e.symm.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ a : α i,
      ∑ b : ∀ k : {k // k ≠ i}, α k,
        (Cslib.Probability.PMF.pi p (e.symm (a, b))).toReal • f (e.symm (a, b) i) =
      (p i a).toReal • f a := fun a => by
    have hfactor : ∀ b : ∀ k : {k // k ≠ i}, α k,
        (Cslib.Probability.PMF.pi p (e.symm (a, b))).toReal =
          (p i a).toReal * ∏ k : {k // k ≠ i}, (p k.1 (b k)).toReal := fun b => by
      rw [pmf_pi_toReal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · simp only [e, Equiv.piSplitAt_symm_apply, ↓reduceDIte]
      · refine Finset.prod_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun k _ => ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩)
          (fun k hk => ?_)
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp only [e, Equiv.piSplitAt_symm_apply, hki, ↓reduceDIte]
    have hval : ∀ b : ∀ k : {k // k ≠ i}, α k, e.symm (a, b) i = a := fun b => by
      simp only [e, Equiv.piSplitAt_symm_apply, ↓reduceDIte]
    have hterm_b : ∀ b : ∀ k : {k // k ≠ i}, α k,
        (Cslib.Probability.PMF.pi p (e.symm (a, b))).toReal • f (e.symm (a, b) i) =
        (∏ k : {k // k ≠ i}, (p k.1 (b k)).toReal) • ((p i a).toReal • f a) := fun b => by
      rw [hfactor b, hval b, mul_comm, mul_smul]
    simp_rw [hterm_b]
    rw [← Finset.sum_smul]
    have hprod1 : ∑ b : ∀ k : {k // k ≠ i}, α k,
        ∏ k : {k // k ≠ i}, (p k.1 (b k)).toReal = 1 := by
      have h := Fintype.prod_sum (fun k : {k // k ≠ i} => fun x : α k.1 => (p k.1 x).toReal)
      rw [← h]
      exact Finset.prod_eq_one fun k _ => sum_pmf_toReal (p k.1)
    rw [hprod1, one_smul]
  simp_rw [hterm]
  rfl

/-- Tower property (coordinate disintegration) for finite product `PMF.pi`:
integrating out coordinate `i` via `Function.update` preserves expectation. -/
theorem pmfExp_pi_cond_update {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (p : ι → PMF Ω) (i : ι) (f : (ι → Ω) → ℝ) :
    pmfExp (Cslib.Probability.PMF.pi p) f =
      pmfExp (Cslib.Probability.PMF.pi p)
        (fun ω => pmfExp (p i) (fun x => f (Function.update ω i x))) := by
  symm
  simp only [pmfExp]
  have hpush : ∀ ω : ι → Ω,
      (Cslib.Probability.PMF.pi p ω).toReal *
        ∑ x : Ω, (p i x).toReal * f (Function.update ω i x) =
      ∑ x : Ω, (Cslib.Probability.PMF.pi p ω).toReal *
        (p i x).toReal * f (Function.update ω i x) := fun ω => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  simp_rw [hpush]
  rw [← Fintype.sum_prod_type']
  let inv : (ι → Ω) × Ω ≃ (ι → Ω) × Ω :=
    { toFun := fun q => (Function.update q.1 i q.2, q.1 i)
      invFun := fun q => (Function.update q.1 i q.2, q.1 i)
      left_inv := fun ⟨ω, x⟩ => Prod.ext (by ext j; by_cases h : j = i <;> simp [h])
        (by simp)
      right_inv := fun ⟨ω, x⟩ => Prod.ext (by ext j; by_cases h : j = i <;> simp [h])
        (by simp) }
  rw [← inv.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hwt : ∀ x : Ω,
      (Cslib.Probability.PMF.pi p (Function.update ω i x)).toReal * (p i (ω i)).toReal =
      (Cslib.Probability.PMF.pi p ω).toReal * (p i x).toReal := fun x => by
    rw [pmf_pi_toReal, pmf_pi_toReal,
      ← Finset.mul_prod_erase Finset.univ (fun j => (p j (Function.update ω i x j)).toReal)
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => (p j (ω j)).toReal) (Finset.mem_univ i)]
    have hprod : ∏ j ∈ Finset.univ.erase i, (p j (Function.update ω i x j)).toReal =
        ∏ j ∈ Finset.univ.erase i, (p j (ω j)).toReal :=
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    simp only [Function.update_self, hprod]
    ring
  have hupd : ∀ x : Ω, Function.update (Function.update ω i x) i (ω i) = ω := fun x => by
    ext j; by_cases h : j = i <;> simp [h]
  have hterm : ∀ x : Ω,
      (Cslib.Probability.PMF.pi p (Function.update ω i x)).toReal * (p i (ω i)).toReal *
        f (Function.update (Function.update ω i x) i (ω i)) =
      (p i x).toReal * ((Cslib.Probability.PMF.pi p ω).toReal * f ω) := fun x => by
    rw [hwt x, hupd x]; ring
  simp_rw [inv, Equiv.coe_fn_mk, hterm]
  rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]

/-- Expectation of `f : α → ℝ` under a `PMF α` on any (possibly infinite) type `α` via `tsum`.
Agrees with `pmfExp` when `[Fintype α]` and with the Lebesgue/Bochner integral whenever
`p.support.Finite`. -/
noncomputable def pmfExpInf {α : Type*} (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑' x : α, (p x).toReal * f x

/-- Finite-sum formula for `pmfExpInf` on any finite superset `s` of `p.support`. -/
theorem pmfExpInf_eq_sum_of_subset {α : Type*} (p : PMF α) (f : α → ℝ) {s : Finset α}
    (hs : p.support ⊆ (s : Set α)) :
    pmfExpInf p f = ∑ x ∈ s, (p x).toReal * f x := by
  rw [pmfExpInf]
  refine tsum_eq_sum fun x hx => ?_
  have hx0 : p x = 0 := by
    by_contra hne
    exact hx (hs (Function.mem_support.mpr hne))
  rw [hx0, ENNReal.toReal_zero, zero_mul]

/-- Finite-sum normalization on any finite superset `s` of `p.support`. -/
theorem sum_pmf_toReal_of_subset {α : Type*} (p : PMF α) {s : Finset α}
    (hs : p.support ⊆ (s : Set α)) :
    ∑ x ∈ s, (p x).toReal = 1 := by
  have htsum : ∑' x : α, p x = 1 := p.tsum_coe
  have hfin : ∑ x ∈ s, p x = 1 := by
    rw [← htsum]
    symm
    refine tsum_eq_sum fun x hx => ?_
    by_contra hne
    exact hx (hs (Function.mem_support.mpr hne))
  have hne : ∀ x ∈ s, p x ≠ ⊤ := fun x _ => p.apply_ne_top x
  rw [← ENNReal.toReal_sum hne, hfin, ENNReal.toReal_one]

/-- `pmfExpInf` agrees with `pmfExp` on any `[Fintype α]`. -/
theorem pmfExpInf_eq_pmfExp {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    pmfExpInf p f = pmfExp p f :=
  tsum_fintype _

/-- `pmfExpInf` of a Dirac `PMF.pure a` evaluates `f a`. -/
theorem pmfExpInf_pure {α : Type*} (a : α) (f : α → ℝ) :
    pmfExpInf (PMF.pure a) f = f a := by
  rw [pmfExpInf, tsum_eq_single a]
  · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  · intro x hx
    simp only [PMF.pure_apply_of_ne a x hx, ENNReal.toReal_zero, zero_mul]

/-- The support of `p.map g` is finite whenever `[Finite Ω]`. -/
theorem pmf_support_finite_map {Ω α : Type*} [Finite Ω] (p : PMF Ω) (g : Ω → α) :
    (p.map g).support.Finite := by
  refine (Set.finite_range g).subset fun y hy => ?_
  rw [PMF.mem_support_map_iff] at hy
  obtain ⟨ω, _, rfl⟩ := hy
  exact ⟨ω, rfl⟩

/-- The support of `p.bind q` is finite whenever `p` and each `q a` have finite support. -/
theorem pmf_support_finite_bind {α β : Type*} (p : PMF α) (hp : p.support.Finite)
    (q : α → PMF β) (hq : ∀ a, (q a).support.Finite) :
    (p.bind q).support.Finite := by
  classical
  refine (hp.toFinset.biUnion fun a => (hq a).toFinset).finite_toSet.subset fun b hb => ?_
  rw [PMF.mem_support_bind_iff] at hb
  obtain ⟨a, ha, hba⟩ := hb
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
    ⟨a, hp.mem_toFinset.mpr ha, (hq a).mem_toFinset.mpr hba⟩)

/-- Expectation of `f` under `p.map g` from a finite type `Ω` equals `pmfExp p (f ∘ g)`. -/
theorem pmfExpInf_map_of_fintype {Ω α : Type*} [Fintype Ω] (p : PMF Ω) (g : Ω → α) (f : α → ℝ) :
    pmfExpInf (p.map g) f = pmfExp p (fun ω => f (g ω)) := by
  classical
  let s : Finset α := Finset.univ.image g
  have hs : (p.map g).support ⊆ (s : Set α) := fun y hy => by
    rw [PMF.mem_support_map_iff] at hy
    obtain ⟨ω, _, rfl⟩ := hy
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem g (Finset.mem_univ ω))
  rw [pmfExpInf_eq_sum_of_subset _ _ hs, pmfExp_eq_sum]
  have hmap : ∀ y ∈ s, ((p.map g) y).toReal = ∑ ω : Ω, if y = g ω then (p ω).toReal else 0 :=
    fun y _ => by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun ω _ => by
        by_cases h : y = g ω <;> simp [h, p.apply_ne_top])]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : y = g ω <;> simp [h]
  calc ∑ y ∈ s, ((p.map g) y).toReal * f y
      = ∑ y ∈ s, ∑ ω : Ω, (if y = g ω then (p ω).toReal else 0) * f y :=
        Finset.sum_congr rfl fun y hy => by rw [hmap y hy, Finset.sum_mul]
    _ = ∑ ω : Ω, ∑ y ∈ s, if y = g ω then (p ω).toReal * f y else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases h : y = g ω <;> simp [h]
    _ = ∑ ω : Ω, (p ω).toReal * f (g ω) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        have hmem : g ω ∈ s := Finset.mem_image_of_mem g (Finset.mem_univ ω)
        simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]

/-- Tower property for `pmfExpInf` on a `PMF.bind` of finitely-supported PMFs. -/
theorem pmfExpInf_bind_of_finite {α β : Type*} (p : PMF α) (hp : p.support.Finite)
    (q : α → PMF β) (hq : ∀ a, (q a).support.Finite) (f : β → ℝ) :
    pmfExpInf (p.bind q) f = pmfExpInf p (fun a => pmfExpInf (q a) f) := by
  classical
  let sA : Finset α := hp.toFinset
  let sB : Finset β := sA.biUnion fun a => (hq a).toFinset
  have hsA : p.support ⊆ (sA : Set α) := fun a ha => Finset.mem_coe.mpr (hp.mem_toFinset.mpr ha)
  have hsB : (p.bind q).support ⊆ (sB : Set β) := fun b hb => by
    rw [PMF.mem_support_bind_iff] at hb
    obtain ⟨a, ha, hba⟩ := hb
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨a, hp.mem_toFinset.mpr ha, (hq a).mem_toFinset.mpr hba⟩)
  rw [pmfExpInf_eq_sum_of_subset _ _ hsB, pmfExpInf_eq_sum_of_subset _ _ hsA]
  have hbind : ∀ b ∈ sB, ((p.bind q) b).toReal = ∑ a ∈ sA, (p a).toReal * (q a b).toReal :=
    fun b _ => by
      rw [PMF.bind_apply, tsum_eq_sum (s := sA) fun a ha => ?_]
      · rw [ENNReal.toReal_sum fun a _ =>
          ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)]
        refine Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul
      · have hp0 : p a = 0 := by
          by_contra hne
          exact ha (hp.mem_toFinset.mpr (Function.mem_support.mpr hne))
        rw [hp0, zero_mul]
  calc ∑ b ∈ sB, ((p.bind q) b).toReal * f b
      = ∑ b ∈ sB, ∑ a ∈ sA, (p a).toReal * ((q a b).toReal * f b) :=
        Finset.sum_congr rfl fun b hb => by
          rw [hbind b hb, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a ∈ sA, (p a).toReal * ∑ b ∈ sB, (q a b).toReal * f b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ a ∈ sA, (p a).toReal * pmfExpInf (q a) f := by
        refine Finset.sum_congr rfl fun a ha => ?_
        congr 1
        symm
        refine pmfExpInf_eq_sum_of_subset (q a) f fun b hb => ?_
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a, ha, (hq a).mem_toFinset.mpr hb⟩)

/-- Monotonicity of `pmfExpInf` for finitely-supported PMFs. -/
theorem pmfExpInf_mono {α : Type*} (p : PMF α) (hp : p.support.Finite) {f g : α → ℝ}
    (h : ∀ x ∈ p.support, f x ≤ g x) :
    pmfExpInf p f ≤ pmfExpInf p g := by
  have hs : p.support ⊆ (hp.toFinset : Set α) := fun x hx =>
    Finset.mem_coe.mpr (hp.mem_toFinset.mpr hx)
  rw [pmfExpInf_eq_sum_of_subset _ _ hs, pmfExpInf_eq_sum_of_subset _ _ hs]
  refine Finset.sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (h x (hp.mem_toFinset.mp hx)) ENNReal.toReal_nonneg

/-- Additivity of `pmfExpInf` for finitely-supported PMFs. -/
theorem pmfExpInf_add {α : Type*} (p : PMF α) (hp : p.support.Finite) (f g : α → ℝ) :
    pmfExpInf p (fun x => f x + g x) = pmfExpInf p f + pmfExpInf p g := by
  have hs : p.support ⊆ (hp.toFinset : Set α) := fun x hx =>
    Finset.mem_coe.mpr (hp.mem_toFinset.mpr hx)
  rw [pmfExpInf_eq_sum_of_subset _ _ hs, pmfExpInf_eq_sum_of_subset _ _ hs,
    pmfExpInf_eq_sum_of_subset _ _ hs, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => mul_add _ _ _

/-- Constant scaling of `pmfExpInf` for finitely-supported PMFs. -/
theorem pmfExpInf_const_mul {α : Type*} (p : PMF α) (hp : p.support.Finite) (c : ℝ) (f : α → ℝ) :
    pmfExpInf p (fun x => c * f x) = c * pmfExpInf p f := by
  have hs : p.support ⊆ (hp.toFinset : Set α) := fun x hx =>
    Finset.mem_coe.mpr (hp.mem_toFinset.mpr hx)
  rw [pmfExpInf_eq_sum_of_subset _ _ hs, pmfExpInf_eq_sum_of_subset _ _ hs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Expectation of a constant under a finitely-supported PMF equals that constant. -/
theorem pmfExpInf_const {α : Type*} (p : PMF α) (hp : p.support.Finite) (c : ℝ) :
    pmfExpInf p (fun _ => c) = c := by
  have hs : p.support ⊆ (hp.toFinset : Set α) := fun x hx =>
    Finset.mem_coe.mpr (hp.mem_toFinset.mpr hx)
  rw [pmfExpInf_eq_sum_of_subset _ _ hs, ← Finset.sum_mul, sum_pmf_toReal_of_subset p hs, one_mul]

end PMFExpectation

section UniformSubsetSampling

/-- The finite type of `M`-element subsets of `Fin G₀` (active clients drawn without replacement
from a single group of size `G₀`). -/
abbrev SubsetCard (G₀ M : ℕ) : Type := { S : Finset (Fin G₀) // S.card = M }

/-- `SubsetCard G₀ M` is nonempty whenever `M ≤ G₀`. -/
theorem subsetCard_nonempty {G₀ M : ℕ} (hM : M ≤ G₀) : Nonempty (SubsetCard G₀ M) := by
  have hle : M ≤ (Finset.univ : Finset (Fin G₀)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hM
  obtain ⟨S, -, hcard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨⟨S, hcard⟩⟩

/-- Cardinality of `SubsetCard G₀ M` equals `G₀.choose M`. -/
theorem card_subsetCard (G₀ M : ℕ) :
    Fintype.card (SubsetCard G₀ M) = G₀.choose M := by
  have heq : Fintype.card (SubsetCard G₀ M) =
      ((Finset.univ : Finset (Fin G₀)).powersetCard M).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Uniform without-replacement sampling of `M` clients from a group of size `G₀`. -/
noncomputable def uniformSubsetPMF (G₀ M : ℕ) (hM : M ≤ G₀) : PMF (SubsetCard G₀ M) :=
  @Cslib.Probability.PMF.uniformOfFintype (SubsetCard G₀ M) inferInstance (subsetCard_nonempty hM)

/-- Finite-population without-replacement variance factor `(G₀ - M) / (M (G₀ - 1))`
(zero when `G₀ ≤ 1`). -/
noncomputable def finPopFactor (G₀ M : ℕ) : ℝ :=
  if G₀ ≤ 1 then 0 else ((G₀ : ℝ) - (M : ℝ)) / ((M : ℝ) * ((G₀ : ℝ) - 1))

theorem finPopFactor_self (G₀ : ℕ) : finPopFactor G₀ G₀ = 0 := by
  simp only [finPopFactor, sub_self, zero_div, ite_self]

theorem finPopFactor_nonneg {G₀ M : ℕ} (hM : M ≤ G₀) : 0 ≤ finPopFactor G₀ M := by
  unfold finPopFactor
  split_ifs with h
  · exact le_rfl
  · have hG : (1 : ℝ) < G₀ := by exact_mod_cast (Nat.lt_of_not_ge h)
    have hMG : (M : ℝ) ≤ G₀ := Nat.cast_le.mpr hM
    exact div_nonneg (sub_nonneg.mpr hMG) (mul_nonneg (Nat.cast_nonneg M) (sub_nonneg.mpr hG.le))

/-- Number of `M`-element subsets of `Fin G₀` containing a given element `i`. -/
private theorem card_subsetCard_mem {G₀ M : ℕ} (hM1 : 1 ≤ M) (i : Fin G₀) :
    (Finset.univ.filter fun S : SubsetCard G₀ M => i ∈ S.1).card = (G₀ - 1).choose (M - 1) := by
  have h1 : (Finset.univ.filter fun S : SubsetCard G₀ M => i ∈ S.1).card =
      (((Finset.univ : Finset (Fin G₀)).erase i).powersetCard (M - 1)).card := by
    refine Finset.card_bij (fun S _ => S.1.erase i) ?_ ?_ ?_
    · intro S hS
      have hi : i ∈ S.1 := (Finset.mem_filter.mp hS).2
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase i (Finset.subset_univ _), ?_⟩
      rw [Finset.card_erase_of_mem hi, S.2]
    · intro S₁ hS₁ S₂ hS₂ heq
      have hi₁ : i ∈ S₁.1 := (Finset.mem_filter.mp hS₁).2
      have hi₂ : i ∈ S₂.1 := (Finset.mem_filter.mp hS₂).2
      apply Subtype.ext
      rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, heq]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      refine ⟨⟨insert i T, ?_⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hiT, hT.2, Nat.sub_add_cancel hM1]
      · simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert_self, and_self]
      · exact Finset.erase_insert hiT
  rw [h1, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- Number of `M`-element subsets of `Fin G₀` containing two distinct elements `i ≠ j`. -/
private theorem card_subsetCard_mem_two {G₀ M : ℕ} (hM2 : 2 ≤ M) {i j : Fin G₀} (hij : i ≠ j) :
    (Finset.univ.filter fun S : SubsetCard G₀ M => i ∈ S.1 ∧ j ∈ S.1).card =
      (G₀ - 2).choose (M - 2) := by
  have h1 : (Finset.univ.filter fun S : SubsetCard G₀ M => i ∈ S.1 ∧ j ∈ S.1).card =
      ((((Finset.univ : Finset (Fin G₀)).erase i).erase j).powersetCard (M - 2)).card := by
    refine Finset.card_bij (fun S _ => (S.1.erase i).erase j) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hi, hj⟩ := (Finset.mem_filter.mp hS).2
      have hj' : j ∈ S.1.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase j (Finset.erase_subset_erase i (Finset.subset_univ _)), ?_⟩
      rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi, S.2, Nat.sub_sub]
    · intro S₁ hS₁ S₂ hS₂ heq
      obtain ⟨hi₁, hj₁⟩ := (Finset.mem_filter.mp hS₁).2
      obtain ⟨hi₂, hj₂⟩ := (Finset.mem_filter.mp hS₂).2
      have hj₁' : j ∈ S₁.1.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj₁⟩
      have hj₂' : j ∈ S₂.1.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj₂⟩
      apply Subtype.ext
      have her : S₁.1.erase i = S₂.1.erase i := by
        rw [← Finset.insert_erase hj₁', ← Finset.insert_erase hj₂', heq]
      rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, her]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hjT : j ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h)).2).1 rfl
      have hiJT : i ∉ insert j T := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hij, hiT⟩
      refine ⟨⟨insert i (insert j T), ?_⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hiJT, Finset.card_insert_of_notMem hjT, hT.2]
        omega
      · simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert_self, Finset.mem_insert,
          or_true, and_self]
      · rw [Finset.erase_insert hiJT, Finset.erase_insert hjT]
  have hj_mem : j ∈ (Finset.univ : Finset (Fin G₀)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [h1, Finset.card_powersetCard, Finset.card_erase_of_mem hj_mem,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, Nat.sub_sub]

/-- Unbiasedness of uniform without-replacement subset averages in any real normed space. -/
theorem pmfExpVec_uniformSubset_avg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G₀ M : ℕ} (hM1 : 1 ≤ M) (hM : M ≤ G₀) (x : Fin G₀ → E) :
    pmfExpVec (uniformSubsetPMF G₀ M hM) (fun S => ((M : ℝ)⁻¹) • ∑ i ∈ S.1, x i) =
      ((G₀ : ℝ)⁻¹) • ∑ i : Fin G₀, x i := by
  have _ : Nonempty (SubsetCard G₀ M) := subsetCard_nonempty hM
  have hG1 : 1 ≤ G₀ := le_trans hM1 hM
  have hGpos : (0 : ℝ) < G₀ := Nat.cast_pos.mpr hG1
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hch_pos : (0 : ℝ) < (G₀.choose M : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hM)
  have hmass : ∀ S : SubsetCard G₀ M,
      (uniformSubsetPMF G₀ M hM S).toReal = (G₀.choose M : ℝ)⁻¹ := fun S => by
    simp only [uniformSubsetPMF, Cslib.Probability.PMF.uniformOfFintype_apply,
      card_subsetCard, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp only [pmfExpVec, hmass, smul_smul]
  rw [← Finset.smul_sum]
  have hswap : ∑ S : SubsetCard G₀ M, ∑ i ∈ S.1, x i =
      ∑ i : Fin G₀, ((G₀ - 1).choose (M - 1) : ℝ) • x i := by
    have h1 : ∀ S : SubsetCard G₀ M, ∑ i ∈ S.1, x i =
        ∑ i : Fin G₀, if i ∈ S.1 then x i else 0 := fun S => by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, card_subsetCard_mem hM1 i]
  rw [hswap, ← Finset.smul_sum, smul_smul]
  congr 1
  have hcomb : G₀ * (G₀ - 1).choose (M - 1) = M * G₀.choose M := by
    have h := Nat.add_one_mul_choose_eq (G₀ - 1) (M - 1)
    have hGeq : G₀ - 1 + 1 = G₀ := Nat.sub_add_cancel hG1
    have hMeq : M - 1 + 1 = M := Nat.sub_add_cancel hM1
    rw [hGeq, hMeq] at h
    exact h.trans (mul_comm _ _)
  have hcombR : (G₀ : ℝ) * ((G₀ - 1).choose (M - 1) : ℝ) = (M : ℝ) * (G₀.choose M : ℝ) := by
    exact_mod_cast hcomb
  field_simp
  linarith

/-- Exact finite-population variance identity for uniform without-replacement subset averages:
`𝔼_S ‖M⁻¹ ∑_{i ∈ S} x_i - x̄‖² = finPopFactor G₀ M * (G₀⁻¹ ∑_i ‖x_i - x̄‖²)`. -/
theorem pmfExp_uniformSubset_var {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G₀ M : ℕ} (hM1 : 1 ≤ M) (hM : M ≤ G₀) (x : Fin G₀ → E) :
    let xbar : E := ((G₀ : ℝ)⁻¹) • ∑ i : Fin G₀, x i
    pmfExp (uniformSubsetPMF G₀ M hM)
      (fun S => ‖((M : ℝ)⁻¹) • ∑ i ∈ S.1, x i - xbar‖ ^ 2) =
      finPopFactor G₀ M * (((G₀ : ℝ)⁻¹) * ∑ i : Fin G₀, ‖x i - xbar‖ ^ 2) := by
  intro xbar
  have _ : Nonempty (SubsetCard G₀ M) := subsetCard_nonempty hM
  have hG1 : 1 ≤ G₀ := le_trans hM1 hM
  have hGpos : (0 : ℝ) < G₀ := Nat.cast_pos.mpr hG1
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  let y : Fin G₀ → E := fun i => x i - xbar
  have hysum : ∑ i : Fin G₀, y i = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, xbar, smul_smul]
    rw [mul_inv_cancel₀ hGpos.ne', one_smul, sub_self]
  have hSdiff : ∀ S : SubsetCard G₀ M,
      ((M : ℝ)⁻¹) • ∑ i ∈ S.1, x i - xbar = ((M : ℝ)⁻¹) • ∑ i ∈ S.1, y i := fun S => by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, S.2, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, smul_smul, inv_mul_cancel₀ hMpos.ne', one_smul]
  simp_rw [hSdiff]
  by_cases hG_le1 : G₀ ≤ 1
  · have hGeq1 : G₀ = 1 := le_antisymm hG_le1 hG1
    have hMeq1 : M = 1 := le_antisymm (hM.trans hG_le1) hM1
    subst hGeq1; subst hMeq1
    have hy0 : ∀ i : Fin 1, y i = 0 := fun i => by
      have h := hysum
      rw [Fin.sum_univ_one] at h
      have hi : i = 0 := Subsingleton.elim i 0
      rw [hi]
      exact h
    simp only [finPopFactor, le_refl, ↓reduceIte, zero_mul, hy0, Finset.sum_const_zero,
      smul_zero, norm_zero, zero_pow two_ne_zero, pmfExp_zero]
  · have hG2 : 2 ≤ G₀ := by omega
    have hch_pos : (0 : ℝ) < (G₀.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM)
    have hmass : ∀ S : SubsetCard G₀ M,
        (uniformSubsetPMF G₀ M hM S).toReal = (G₀.choose M : ℝ)⁻¹ := fun S => by
      simp only [uniformSubsetPMF, Cslib.Probability.PMF.uniformOfFintype_apply,
        card_subsetCard, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hnorm : ∀ S : SubsetCard G₀ M,
        ‖((M : ℝ)⁻¹) • ∑ i ∈ S.1, y i‖ ^ 2 =
          ((M : ℝ)⁻¹) ^ 2 * ∑ i ∈ S.1, ∑ j ∈ S.1, ⟪y i, y j⟫ := fun S => by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le), mul_pow,
        ← real_inner_self_eq_norm_sq, sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun i _ => inner_sum _ _ _
    simp_rw [hnorm]
    rw [pmfExp_const_mul]
    have hexpand :
        pmfExp (uniformSubsetPMF G₀ M hM) (fun S => ∑ i ∈ S.1, ∑ j ∈ S.1, ⟪y i, y j⟫) =
        (G₀.choose M : ℝ)⁻¹ *
          ∑ i : Fin G₀, ∑ j : Fin G₀,
            ((Finset.univ.filter fun S : SubsetCard G₀ M => i ∈ S.1 ∧ j ∈ S.1).card : ℝ) *
              ⟪y i, y j⟫ := by
      simp only [pmfExp, hmass, ← Finset.mul_sum]
      congr 1
      have h1 : ∀ S : SubsetCard G₀ M,
          ∑ i ∈ S.1, ∑ j ∈ S.1, ⟪y i, y j⟫ =
          ∑ i : Fin G₀, ∑ j : Fin G₀, if i ∈ S.1 ∧ j ∈ S.1 then ⟪y i, y j⟫ else 0 := fun S => by
        have hrow : ∀ i : Fin G₀,
            (if i ∈ S.1 then ∑ j ∈ S.1, ⟪y i, y j⟫ else 0) =
            ∑ j : Fin G₀, if i ∈ S.1 ∧ j ∈ S.1 then ⟪y i, y j⟫ else 0 := fun i => by
          by_cases hi : i ∈ S.1
          · simp only [hi, ↓reduceIte, true_and, ← Finset.sum_filter]
            congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          · simp only [hi, ↓reduceIte, false_and, Finset.sum_const_zero]
        rw [← Finset.sum_congr rfl (fun i _ => hrow i), ← Finset.sum_filter]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hexpand]
    -- Separate diagonal `i = j` and off-diagonal `i ≠ j`.
    have hoff : ∑ i : Fin G₀, ∑ j : Fin G₀,
          ((Finset.univ.filter fun S : SubsetCard G₀ M => i ∈ S.1 ∧ j ∈ S.1).card : ℝ) *
            ⟪y i, y j⟫ =
        (((G₀ - 1).choose (M - 1) : ℝ) -
          (if 2 ≤ M then ((G₀ - 2).choose (M - 2) : ℝ) else 0)) *
          ∑ i : Fin G₀, ‖y i‖ ^ 2 := by
      have hdiag_off : ∀ i : Fin G₀,
          ∑ j : Fin G₀,
            ((Finset.univ.filter fun S : SubsetCard G₀ M => i ∈ S.1 ∧ j ∈ S.1).card : ℝ) *
              ⟪y i, y j⟫ =
          ((G₀ - 1).choose (M - 1) : ℝ) * ‖y i‖ ^ 2 +
            (if 2 ≤ M then ((G₀ - 2).choose (M - 2) : ℝ) else 0) *
              ∑ j ∈ Finset.univ.erase i, ⟪y i, y j⟫ := fun i => by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        · simp only [and_self, card_subsetCard_mem hM1 i, real_inner_self_eq_norm_sq]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          split_ifs with hM2
          · rw [card_subsetCard_mem_two hM2 hji]
          · have hMeq1 : M = 1 := by omega
            have hempty : (Finset.univ.filter fun S : SubsetCard G₀ M =>
                i ∈ S.1 ∧ j ∈ S.1) = ∅ := by
              ext S
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, not_and]
              intro hi hjS
              have hcard2 : 2 ≤ S.1.card := by
                have hsub : ({i, j} : Finset (Fin G₀)) ⊆ S.1 := by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                calc 2 = ({i, j} : Finset (Fin G₀)).card := (Finset.card_pair hji).symm
                  _ ≤ S.1.card := Finset.card_le_card hsub
              omega
            rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
      simp_rw [hdiag_off, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hcross : ∑ i : Fin G₀, ∑ j ∈ Finset.univ.erase i, ⟪y i, y j⟫ =
          -∑ i : Fin G₀, ‖y i‖ ^ 2 := by
        have htot : ∑ i : Fin G₀, ∑ j : Fin G₀, ⟪y i, y j⟫ = 0 := by
          have : ∑ i : Fin G₀, ∑ j : Fin G₀, ⟪y i, y j⟫ =
              ⟪∑ i : Fin G₀, y i, ∑ j : Fin G₀, y j⟫ := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun i _ => (inner_sum _ _ _).symm
          rw [this, hysum, inner_zero_left]
        have hsplit : ∀ i : Fin G₀,
            ∑ j : Fin G₀, ⟪y i, y j⟫ = ‖y i‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, ⟪y i, y j⟫ :=
          fun i => by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
              real_inner_self_eq_norm_sq]
        simp_rw [hsplit, Finset.sum_add_distrib] at htot
        linarith
      rw [hcross]
      ring
    rw [hoff]
    -- Match binomial ratios to `finPopFactor G₀ M`.
    have hcomb1 : (G₀ : ℝ) * ((G₀ - 1).choose (M - 1) : ℝ) = (M : ℝ) * (G₀.choose M : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (G₀ - 1) (M - 1)
      rw [Nat.sub_add_cancel hG1, Nat.sub_add_cancel hM1] at h
      exact_mod_cast h.trans (mul_comm _ _)
    have hcomb2 : (G₀ : ℝ) * ((G₀ : ℝ) - 1) *
        (if 2 ≤ M then ((G₀ - 2).choose (M - 2) : ℝ) else 0) =
        (M : ℝ) * ((M : ℝ) - 1) * (G₀.choose M : ℝ) := by
      split_ifs with hM2
      · have h1 := Nat.add_one_mul_choose_eq (G₀ - 2) (M - 2)
        have hG1' : G₀ - 2 + 1 = G₀ - 1 := by omega
        have hM1' : M - 2 + 1 = M - 1 := by omega
        rw [hG1', hM1'] at h1
        have h1R : ((G₀ : ℝ) - 1) * ((G₀ - 2).choose (M - 2) : ℝ) =
            ((M : ℝ) - 1) * ((G₀ - 1).choose (M - 1) : ℝ) := by
          have h1' : (G₀ - 1) * (G₀ - 2).choose (M - 2) =
              (M - 1) * (G₀ - 1).choose (M - 1) := h1.trans (mul_comm _ _)
          have hGsub : ((G₀ - 1 : ℕ) : ℝ) = (G₀ : ℝ) - 1 := by
            simpa only [Nat.cast_one] using Nat.cast_sub (R := ℝ) hG1
          have hMsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
            simpa only [Nat.cast_one] using Nat.cast_sub (R := ℝ) hM1
          rw [← hGsub, ← hMsub]
          exact_mod_cast h1'
        calc (G₀ : ℝ) * ((G₀ : ℝ) - 1) * ((G₀ - 2).choose (M - 2) : ℝ)
            = (G₀ : ℝ) * (((G₀ : ℝ) - 1) * ((G₀ - 2).choose (M - 2) : ℝ)) := by ring
          _ = (G₀ : ℝ) * (((M : ℝ) - 1) * ((G₀ - 1).choose (M - 1) : ℝ)) := by rw [h1R]
          _ = ((M : ℝ) - 1) * ((G₀ : ℝ) * ((G₀ - 1).choose (M - 1) : ℝ)) := by ring
          _ = ((M : ℝ) - 1) * ((M : ℝ) * (G₀.choose M : ℝ)) := by rw [hcomb1]
          _ = (M : ℝ) * ((M : ℝ) - 1) * (G₀.choose M : ℝ) := by ring
      · have hMeq1 : M = 1 := by omega
        subst hMeq1
        simp only [Nat.cast_one, sub_self, mul_zero, zero_mul]
    simp only [finPopFactor, hG_le1, ↓reduceIte]
    have hGm1 : (0 : ℝ) < (G₀ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ G₀ := Nat.cast_le.mpr hG2
      linarith
    have hcoeff : ((M : ℝ)⁻¹) ^ 2 * ((G₀.choose M : ℝ)⁻¹ *
        (((G₀ - 1).choose (M - 1) : ℝ) -
          if 2 ≤ M then ((G₀ - 2).choose (M - 2) : ℝ) else 0)) =
        ((G₀ : ℝ) - (M : ℝ)) / ((M : ℝ) * ((G₀ : ℝ) - 1)) * (G₀ : ℝ)⁻¹ := by
      field_simp [hMpos.ne', hGpos.ne', hGm1.ne', hch_pos.ne']
      nlinarith [hcomb1, hcomb2]
    calc ((M : ℝ)⁻¹) ^ 2 * ((G₀.choose M : ℝ)⁻¹ *
          ((((G₀ - 1).choose (M - 1) : ℝ) -
            if 2 ≤ M then ((G₀ - 2).choose (M - 2) : ℝ) else 0) * ∑ i : Fin G₀, ‖y i‖ ^ 2))
        = (((M : ℝ)⁻¹) ^ 2 * ((G₀.choose M : ℝ)⁻¹ *
            (((G₀ - 1).choose (M - 1) : ℝ) -
              if 2 ≤ M then ((G₀ - 2).choose (M - 2) : ℝ) else 0))) *
            ∑ i : Fin G₀, ‖y i‖ ^ 2 := by ring
      _ = ((G₀ : ℝ) - (M : ℝ)) / ((M : ℝ) * ((G₀ : ℝ) - 1)) * (G₀ : ℝ)⁻¹ *
            ∑ i : Fin G₀, ‖y i‖ ^ 2 := by rw [hcoeff]
      _ = ((G₀ : ℝ) - (M : ℝ)) / ((M : ℝ) * ((G₀ : ℝ) - 1)) *
            ((G₀ : ℝ)⁻¹ * ∑ i : Fin G₀, ‖y i‖ ^ 2) := by ring

/-- Upper bound on uniform without-replacement subset sampling variance under a uniform
within-group deviation bound `‖x i - x̄‖² ≤ D²`. -/
theorem pmfExp_uniformSubset_var_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G₀ M : ℕ} (hM1 : 1 ≤ M) (hM : M ≤ G₀) (x : Fin G₀ → E) {D : ℝ}
    (hD : ∀ i : Fin G₀, ‖x i - ((G₀ : ℝ)⁻¹) • ∑ j : Fin G₀, x j‖ ^ 2 ≤ D ^ 2) :
    pmfExp (uniformSubsetPMF G₀ M hM)
      (fun S => ‖((M : ℝ)⁻¹) • ∑ i ∈ S.1, x i - ((G₀ : ℝ)⁻¹) • ∑ j : Fin G₀, x j‖ ^ 2) ≤
      finPopFactor G₀ M * D ^ 2 := by
  rw [pmfExp_uniformSubset_var hM1 hM x]
  have hGpos : (0 : ℝ) < G₀ := Nat.cast_pos.mpr (le_trans hM1 hM)
  have havg : ((G₀ : ℝ)⁻¹) * ∑ i : Fin G₀,
      ‖x i - ((G₀ : ℝ)⁻¹) • ∑ j : Fin G₀, x j‖ ^ 2 ≤ D ^ 2 := by
    calc ((G₀ : ℝ)⁻¹) * ∑ i : Fin G₀, ‖x i - ((G₀ : ℝ)⁻¹) • ∑ j : Fin G₀, x j‖ ^ 2
        ≤ ((G₀ : ℝ)⁻¹) * ∑ _i : Fin G₀, D ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hD i) (inv_nonneg.mpr hGpos.le)
      _ = D ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  exact mul_le_mul_of_nonneg_left havg (finPopFactor_nonneg hM)

end UniformSubsetSampling

section UniformPermutationVariance

/-- Number of permutations of `ι` mapping `r` to `s` equals `(n - 1)!`. -/
private theorem card_perm_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (r s : ι) :
    (Finset.univ.filter fun π : Equiv.Perm ι => π r = s).card =
      (Fintype.card ι - 1).factorial := by
  have h1 : (Finset.univ.filter fun π : Equiv.Perm ι => π r = s).card =
      Fintype.card (Equiv.Perm {x : ι // x ≠ r}) := by
    let σ₀ : Equiv.Perm ι := Equiv.swap r s
    have hbij : (Finset.univ.filter fun π : Equiv.Perm ι => π r = s).card =
        (Finset.univ.filter fun π : Equiv.Perm ι => π r = r).card := by
      refine Finset.card_bij (fun π _ => σ₀ * π) ?_ ?_ ?_
      · intro π hπ
        have hpr : π r = s := (Finset.mem_filter.mp hπ).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, hpr,
          σ₀, Equiv.swap_apply_right]
      · intro π₁ _ π₂ _ h
        exact mul_left_cancel h
      · intro π hπ
        have hpr : π r = r := (Finset.mem_filter.mp hπ).2
        refine ⟨σ₀ * π, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, hpr,
            σ₀, Equiv.swap_apply_left]
        · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    rw [hbij]
    refine Finset.card_bij
      (fun π hπ => Equiv.Perm.subtypePerm π (fun x => by
        have hpr : π r = r := (Finset.mem_filter.mp hπ).2
        exact ⟨fun hx h => hx (by rw [h, hpr]),
          fun hx h => hx (π.injective (h.trans hpr.symm))⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro π₁ hπ₁ π₂ hπ₂ heq
      have h1r : π₁ r = r := (Finset.mem_filter.mp hπ₁).2
      have h2r : π₂ r = r := (Finset.mem_filter.mp hπ₂).2
      ext x
      by_cases hx : x = r
      · rw [hx, h1r, h2r]
      · have h := congrArg (fun τ => (τ ⟨x, hx⟩).1) heq
        exact h
    · intro τ _
      refine ⟨Equiv.Perm.ofSubtype τ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp only [ne_eq, not_true_eq_false,
          not_false_eq_true])
      · ext ⟨x, hx⟩
        simp only [Equiv.Perm.subtypePerm_apply]
        exact Equiv.Perm.ofSubtype_apply_of_mem τ hx
  have hsub : Fintype.card {x : ι // x ≠ r} = (Finset.univ.erase r).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  rw [h1, Fintype.card_perm, hsub, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

/-- Number of permutations mapping two distinct `r₁ ≠ r₂` to two distinct `s₁ ≠ s₂` equals
`(n - 2)!`. -/
private theorem card_perm_apply_two_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r₁ r₂ s₁ s₂ : ι} (hr : r₁ ≠ r₂) (hs : s₁ ≠ s₂) :
    (Finset.univ.filter fun π : Equiv.Perm ι => π r₁ = s₁ ∧ π r₂ = s₂).card =
      (Fintype.card ι - 2).factorial := by
  have h1 : (Finset.univ.filter fun π : Equiv.Perm ι => π r₁ = s₁ ∧ π r₂ = s₂).card =
      (Finset.univ.filter fun π : Equiv.Perm ι => π r₁ = r₁ ∧ π r₂ = r₂).card := by
    let σ₁ : Equiv.Perm ι := Equiv.swap r₁ s₁
    let σ₂ : Equiv.Perm ι := Equiv.swap r₂ (σ₁ s₂)
    have hr₂ne : σ₁ s₂ ≠ r₁ := by
      intro h
      have : s₂ = σ₁ r₁ := by rw [← h, Equiv.swap_apply_self]
      rw [Equiv.swap_apply_left] at this
      exact hs this.symm
    let σ : Equiv.Perm ι := σ₂ * σ₁
    have hσ1 : σ s₁ = r₁ := by
      simp only [σ, Equiv.Perm.mul_apply, σ₁, Equiv.swap_apply_right, σ₂]
      exact Equiv.swap_apply_of_ne_of_ne hr hr₂ne.symm
    have hσ2 : σ s₂ = r₂ := by
      simp only [σ, Equiv.Perm.mul_apply, σ₂, Equiv.swap_apply_right]
    refine Finset.card_bij (fun π _ => σ * π) ?_ ?_ ?_
    · intro π hπ
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hπ).2
      simp only [Finset.mem_filter, Finset.mem_univ, Equiv.Perm.mul_apply, h1, h2,
        hσ1, hσ2, and_self]
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h
    · intro π hπ
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hπ).2
      refine ⟨σ⁻¹ * π, ?_, by rw [← mul_assoc, mul_inv_cancel, one_mul]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, h1, h2]
      exact ⟨by rw [← hσ1]; exact Equiv.symm_apply_apply σ s₁,
        by rw [← hσ2]; exact Equiv.symm_apply_apply σ s₂⟩
  rw [h1]
  have h2 : (Finset.univ.filter fun π : Equiv.Perm ι => π r₁ = r₁ ∧ π r₂ = r₂).card =
      Fintype.card (Equiv.Perm {x : ι // x ≠ r₁ ∧ x ≠ r₂}) := by
    refine Finset.card_bij
      (fun π hπ => Equiv.Perm.subtypePerm π (fun x => by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hπ).2
        refine ⟨fun ⟨hx1, hx2⟩ => ⟨fun h => hx1 (by rw [h, h1]), fun h => hx2 (by rw [h, h2])⟩,
          fun ⟨hx1, hx2⟩ => ⟨fun h => hx1 (π.injective (h.trans h1.symm)),
            fun h => hx2 (π.injective (h.trans h2.symm))⟩⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro π₁ hπ₁ π₂ hπ₂ heq
      obtain ⟨h11, h12⟩ := (Finset.mem_filter.mp hπ₁).2
      obtain ⟨h21, h22⟩ := (Finset.mem_filter.mp hπ₂).2
      ext x
      by_cases hx1 : x = r₁
      · rw [hx1, h11, h21]
      · by_cases hx2 : x = r₂
        · rw [hx2, h12, h22]
        · exact congrArg (fun τ => (τ ⟨x, ⟨hx1, hx2⟩⟩).1) heq
    · intro τ _
      refine ⟨Equiv.Perm.ofSubtype τ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp only [ne_eq, not_true_eq_false,
            false_and, not_false_eq_true]),
          Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp only [ne_eq, not_true_eq_false,
            and_false, not_false_eq_true])⟩
      · ext ⟨x, hx⟩
        simp only [Equiv.Perm.subtypePerm_apply]
        exact Equiv.Perm.ofSubtype_apply_of_mem τ hx
  rw [h2, Fintype.card_perm]
  congr 1
  have hsub : Fintype.card {x : ι // x ≠ r₁ ∧ x ≠ r₂} =
      ((Finset.univ.erase r₁).erase r₂).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_comm]
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr.symm, Finset.mem_univ r₂⟩),
    Finset.card_erase_of_mem (Finset.mem_univ r₁), Finset.card_univ, Nat.sub_sub]

/-- Expectation of a uniform random-permutation average equals the grand double average. -/
theorem pmfExpVec_uniformPerm_avg {ι E : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ι → ι → E) :
    pmfExpVec (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm ι))
      (fun π => ((Fintype.card ι : ℝ)⁻¹) • ∑ r : ι, a r (π r)) =
      (((Fintype.card ι : ℝ) ^ 2)⁻¹) • ∑ r : ι, ∑ s : ι, a r s := by
  let n := Fintype.card ι
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hmass : ∀ π : Equiv.Perm ι,
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm ι) π).toReal =
        (n.factorial : ℝ)⁻¹ := fun π => by
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_perm,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, n]
  simp only [pmfExpVec, hmass, smul_smul, ← Finset.smul_sum]
  have hswap : ∑ π : Equiv.Perm ι, ∑ r : ι, a r (π r) =
      ((n - 1).factorial : ℝ) • ∑ r : ι, ∑ s : ι, a r s := by
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : ∀ π : Equiv.Perm ι, a r (π r) = ∑ s : ι, if π r = s then a r s else 0 :=
      fun π => by simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, card_perm_apply_eq r s]
  rw [hswap, smul_smul]
  congr 1
  have hfac : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
  have hfacR : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by exact_mod_cast hfac
  field_simp [hnpos.ne', hfac_pos.ne']
  linarith

/-- Hoeffding's exact variance bound for uniform random-permutation matching: for `n ≥ 2`,
`𝔼_π ‖n⁻¹ ∑_r a(r, π r) - ā‖² ≤ (n - 1)⁻¹ * (n⁻² ∑_{r,s} ‖a(r,s) - ā_{r,·}‖²)`. -/
theorem pmfExp_uniformPerm_var_le {ι E : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : ι → ι → E) :
    let n : ℝ := Fintype.card ι
    let rowMean : ι → E := fun r => n⁻¹ • ∑ s : ι, a r s
    let grandMean : E := n⁻¹ • ∑ r : ι, rowMean r
    pmfExp (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm ι))
      (fun π => ‖n⁻¹ • ∑ r : ι, a r (π r) - grandMean‖ ^ 2) ≤
      (if Fintype.card ι ≤ 1 then 0 else (n - 1)⁻¹ * (n ^ 2)⁻¹ *
        ∑ r : ι, ∑ s : ι, ‖a r s - rowMean r‖ ^ 2) := by
  intro n rowMean grandMean
  have hn1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hnpos : 0 < n := Nat.cast_pos.mpr hn1
  let colMean : ι → E := fun s => n⁻¹ • ∑ r : ι, a r s
  let b : ι → ι → E := fun r s => a r s - rowMean r - colMean s + grandMean
  have hgrand_col : n⁻¹ • ∑ s : ι, colMean s = grandMean := by
    simp only [colMean, grandMean, rowMean, ← Finset.smul_sum, smul_smul]
    congr 1
    exact Finset.sum_comm
  have hbrow : ∀ r : ι, ∑ s : ι, b r s = 0 := fun r => by
    simp only [b, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    have h1 : ∑ s : ι, a r s = n • rowMean r := by
      simp only [rowMean, smul_smul, mul_inv_cancel₀ hnpos.ne', one_smul]
    have h2 : ∑ s : ι, colMean s = n • grandMean := by
      rw [← hgrand_col, smul_smul, mul_inv_cancel₀ hnpos.ne', one_smul]
    change ∑ s : ι, a r s - n • rowMean r - ∑ s : ι, colMean s + n • grandMean = 0
    rw [h1, h2]
    abel
  have hbcol : ∀ s : ι, ∑ r : ι, b r s = 0 := fun s => by
    simp only [b, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    have h1 : ∑ r : ι, a r s = n • colMean s := by
      simp only [colMean, smul_smul, mul_inv_cancel₀ hnpos.ne', one_smul]
    have h2 : ∑ r : ι, rowMean r = n • grandMean := by
      simp only [grandMean, smul_smul, mul_inv_cancel₀ hnpos.ne', one_smul]
    change ∑ r : ι, a r s - ∑ r : ι, rowMean r - n • colMean s + n • grandMean = 0
    rw [h1, h2]
    abel
  have hperm_eq : ∀ π : Equiv.Perm ι,
      n⁻¹ • ∑ r : ι, a r (π r) - grandMean = n⁻¹ • ∑ r : ι, b r (π r) := fun π => by
    have hsum_col : ∑ r : ι, colMean (π r) = n • grandMean := by
      rw [Equiv.sum_comp π colMean, ← hgrand_col, smul_smul, mul_inv_cancel₀ hnpos.ne', one_smul]
    have hsum_row : ∑ r : ι, rowMean r = n • grandMean := by
      simp only [grandMean, smul_smul, mul_inv_cancel₀ hnpos.ne', one_smul]
    simp only [b, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, hsum_col, hsum_row, smul_add, smul_sub,
      smul_smul]
    have hinv : n⁻¹ * n = 1 := inv_mul_cancel₀ hnpos.ne'
    change n⁻¹ • ∑ r : ι, a r (π r) - grandMean =
      n⁻¹ • ∑ r : ι, a r (π r) - (n⁻¹ * n) • grandMean - (n⁻¹ * n) • grandMean +
        (n⁻¹ * n) • grandMean
    rw [hinv, one_smul]
    abel
  simp_rw [hperm_eq]
  by_cases hn_le1 : Fintype.card ι ≤ 1
  · simp only [hn_le1, ↓reduceIte]
    have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hn_le1
    have hb0 : ∀ r s : ι, b r s = 0 := fun r s => by
      have h := hbrow r
      have h1 : ∑ t : ι, b r t = b r s := by
        rw [Finset.sum_eq_single s]
        · intro t _ ht; exact absurd (Subsingleton.elim t s) ht
        · intro hs; exact absurd (Finset.mem_univ s) hs
      rw [← h1]
      exact h
    simp only [hb0, Finset.sum_const_zero, smul_zero, norm_zero, zero_pow two_ne_zero, pmfExp_zero,
      le_refl]
  · simp only [hn_le1, ↓reduceIte]
    have hn2 : 2 ≤ Fintype.card ι := by omega
    have hnm1_pos : (0 : ℝ) < n - 1 := by
      have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2
      linarith
    have hfac_pos : (0 : ℝ) < ((Fintype.card ι).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmass : ∀ π : Equiv.Perm ι,
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm ι) π).toReal =
          ((Fintype.card ι).factorial : ℝ)⁻¹ := fun π => by
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_perm,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hnorm : ∀ π : Equiv.Perm ι,
        ‖n⁻¹ • ∑ r : ι, b r (π r)‖ ^ 2 =
          (n⁻¹) ^ 2 * ∑ r₁ : ι, ∑ r₂ : ι, ⟪b r₁ (π r₁), b r₂ (π r₂)⟫ := fun π => by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), mul_pow,
        ← real_inner_self_eq_norm_sq, sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun r₁ _ => inner_sum _ _ _
    simp_rw [hnorm]
    rw [pmfExp_const_mul]
    -- Compute exact Hoeffding expectation: `(n - 1)⁻¹ ∑_{r, s} ‖b r s‖²`.
    have hhoeff :
        pmfExp (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm ι))
          (fun π => ∑ r₁ : ι, ∑ r₂ : ι, ⟪b r₁ (π r₁), b r₂ (π r₂)⟫) =
        (n - 1)⁻¹ * ∑ r : ι, ∑ s : ι, ‖b r s‖ ^ 2 := by
      simp_rw [pmfExp_sum]
      have hterm : ∀ r₁ r₂ : ι,
          pmfExp (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm ι))
            (fun π => ⟪b r₁ (π r₁), b r₂ (π r₂)⟫) =
          if r₁ = r₂ then n⁻¹ * ∑ s : ι, ‖b r₁ s‖ ^ 2
          else (n * (n - 1))⁻¹ * ∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.erase s₁,
            ⟪b r₁ s₁, b r₂ s₂⟫ := fun r₁ r₂ => by
        by_cases hrr : r₁ = r₂
        · subst hrr
          simp only [↓reduceIte, real_inner_self_eq_norm_sq, pmfExp, hmass, ← Finset.mul_sum]
          have h1 : ∀ π : Equiv.Perm ι, ‖b r₁ (π r₁)‖ ^ 2 =
              ∑ s : ι, if π r₁ = s then ‖b r₁ s‖ ^ 2 else 0 := fun π => by
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          simp_rw [h1]
          rw [Finset.sum_comm]
          have h2 : ∑ s : ι, ∑ π : Equiv.Perm ι, (if π r₁ = s then ‖b r₁ s‖ ^ 2 else 0) =
              ((Fintype.card ι - 1).factorial : ℝ) * ∑ s : ι, ‖b r₁ s‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              card_perm_apply_eq r₁ s]
          rw [h2, ← mul_assoc]
          congr 1
          have hfac : Fintype.card ι * (Fintype.card ι - 1).factorial =
              (Fintype.card ι).factorial := Nat.mul_factorial_pred (by omega)
          have hfacR : n * ((Fintype.card ι - 1).factorial : ℝ) =
              ((Fintype.card ι).factorial : ℝ) := by
            dsimp only [n]
            exact_mod_cast hfac
          field_simp [hnpos.ne', hfac_pos.ne']
          linarith
        · simp only [hrr, ↓reduceIte, pmfExp, hmass, ← Finset.mul_sum]
          have h1 : ∀ π : Equiv.Perm ι, ⟪b r₁ (π r₁), b r₂ (π r₂)⟫ =
              ∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.erase s₁,
                if π r₁ = s₁ ∧ π r₂ = s₂ then ⟪b r₁ s₁, b r₂ s₂⟫ else 0 := fun π => by
            have hne : π r₂ ≠ π r₁ := fun h => hrr (π.injective h.symm)
            rw [Finset.sum_eq_single (π r₁)]
            · rw [Finset.sum_eq_single (π r₂)]
              · simp only [and_self, ↓reduceIte]
              · intro s₂ _ hs₂
                simp only [hs₂.symm, and_false, ↓reduceIte]
              · intro hmem
                exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) hmem
            · intro s₁ _ hs₁
              exact Finset.sum_eq_zero fun s₂ _ => by
                simp only [hs₁.symm, false_and, ↓reduceIte]
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          simp_rw [h1]
          rw [Finset.sum_comm]
          have h2 : ∑ s₁ : ι, ∑ π : Equiv.Perm ι, ∑ s₂ ∈ Finset.univ.erase s₁,
                (if π r₁ = s₁ ∧ π r₂ = s₂ then ⟪b r₁ s₁, b r₂ s₂⟫ else 0) =
              ((Fintype.card ι - 2).factorial : ℝ) *
                ∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.erase s₁, ⟪b r₁ s₁, b r₂ s₂⟫ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s₁ _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s₂ hs₂ => ?_
            have hss : s₁ ≠ s₂ := (Finset.mem_erase.mp hs₂).1.symm
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              card_perm_apply_two_eq hrr hss]
          rw [h2, ← mul_assoc]
          congr 1
          have hfac1 : Fintype.card ι * (Fintype.card ι - 1).factorial =
              (Fintype.card ι).factorial := Nat.mul_factorial_pred (by omega)
          have hfac2 : (Fintype.card ι - 1) * (Fintype.card ι - 2).factorial =
              (Fintype.card ι - 1).factorial := by
            have := Nat.mul_factorial_pred (n := Fintype.card ι - 1) (by omega)
            simpa only [Nat.sub_sub] using this
          have hfacR : n * (n - 1) * ((Fintype.card ι - 2).factorial : ℝ) =
              ((Fintype.card ι).factorial : ℝ) := by
            have hcast : ((Fintype.card ι - 1 : ℕ) : ℝ) = n - 1 := by
              dsimp only [n]
              simpa only [Nat.cast_one] using Nat.cast_sub (R := ℝ) hn1
            rw [← hcast]
            dsimp only [n]
            exact_mod_cast (by rw [mul_assoc, hfac2, hfac1] :
              Fintype.card ι * (Fintype.card ι - 1) * (Fintype.card ι - 2).factorial =
                (Fintype.card ι).factorial)
          field_simp [hnpos.ne', hnm1_pos.ne', hfac_pos.ne']
          linarith
      simp_rw [hterm]
      have hsplit : ∀ r₁ : ι,
          ∑ r₂ : ι, (if r₁ = r₂ then n⁻¹ * ∑ s : ι, ‖b r₁ s‖ ^ 2
            else (n * (n - 1))⁻¹ * ∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.erase s₁, ⟪b r₁ s₁, b r₂ s₂⟫) =
          n⁻¹ * ∑ s : ι, ‖b r₁ s‖ ^ 2 +
            (n * (n - 1))⁻¹ * ∑ r₂ ∈ Finset.univ.erase r₁,
              ∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.erase s₁, ⟪b r₁ s₁, b r₂ s₂⟫ := fun r₁ => by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₁)]
        simp only [↓reduceIte]
        congr 1
        rw [Finset.mul_sum (s := Finset.univ.erase r₁)]
        refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
        have hne : r₁ ≠ r₂ := (Finset.mem_erase.mp hr₂).1.symm
        simp only [hne, ↓reduceIte]
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      -- Evaluate the off-diagonal sum via double-centering: it equals `+∑_{r, s} ‖b r s‖²`!
      have hcross : ∀ r₁ : ι,
          ∑ r₂ ∈ Finset.univ.erase r₁, ∑ s₁ : ι, ∑ s₂ ∈ Finset.univ.erase s₁,
            ⟪b r₁ s₁, b r₂ s₂⟫ = ∑ s₁ : ι, ‖b r₁ s₁‖ ^ 2 := fun r₁ => by
        have hinner : ∀ r₂ : ι, ∀ s₁ : ι,
            ∑ s₂ ∈ Finset.univ.erase s₁, ⟪b r₁ s₁, b r₂ s₂⟫ = -⟪b r₁ s₁, b r₂ s₁⟫ :=
          fun r₂ s₁ => by
            have h0 : ∑ s₂ : ι, ⟪b r₁ s₁, b r₂ s₂⟫ = 0 := by
              rw [← inner_sum, hbrow r₂, inner_zero_right]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₁)] at h0
            linarith
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s₁ _ => ?_
        have h0 : ∑ r₂ : ι, ⟪b r₁ s₁, b r₂ s₁⟫ = 0 := by
          rw [← inner_sum, hbcol s₁, inner_zero_right]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₁),
          real_inner_self_eq_norm_sq] at h0
        rw [Finset.sum_neg_distrib]
        linarith
      simp_rw [hcross]
      have hcoeff : n⁻¹ + (n * (n - 1))⁻¹ = (n - 1)⁻¹ := by
        field_simp [hnpos.ne', hnm1_pos.ne']
        ring
      calc n⁻¹ * ∑ r₁ : ι, ∑ s : ι, ‖b r₁ s‖ ^ 2 +
            (n * (n - 1))⁻¹ * ∑ r₁ : ι, ∑ s₁ : ι, ‖b r₁ s₁‖ ^ 2
          = (n⁻¹ + (n * (n - 1))⁻¹) * ∑ r₁ : ι, ∑ s : ι, ‖b r₁ s‖ ^ 2 := by ring
        _ = (n - 1)⁻¹ * ∑ r₁ : ι, ∑ s : ι, ‖b r₁ s‖ ^ 2 := by rw [hcoeff]
    rw [hhoeff]
    -- Orthogonal projection bound: `∑_{r, s} ‖b r s‖² ≤ ∑_{r, s} ‖a r s - rowMean r‖²`.
    have horth : ∑ r : ι, ∑ s : ι, ‖b r s‖ ^ 2 ≤
        ∑ r : ι, ∑ s : ι, ‖a r s - rowMean r‖ ^ 2 := by
      let c : ι → E := fun s => colMean s - grandMean
      have hdecomp : ∀ r s : ι, a r s - rowMean r = b r s + c s := fun r s => by
        simp only [b, c]; abel
      have hcs : ∀ r s : ι,
          ‖a r s - rowMean r‖ ^ 2 = ‖b r s‖ ^ 2 + 2 * ⟪b r s, c s⟫ + ‖c s‖ ^ 2 := fun r s => by
        rw [hdecomp r s, norm_add_sq_real]
      simp_rw [hcs, Finset.sum_add_distrib]
      have hcross0 : ∑ r : ι, ∑ s : ι, 2 * ⟪b r s, c s⟫ = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [← Finset.mul_sum, ← sum_inner, hbcol s, inner_zero_left, mul_zero]
      rw [hcross0, add_zero]
      have hnonneg : 0 ≤ ∑ r : ι, ∑ s : ι, ‖c s‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    calc (n⁻¹) ^ 2 * ((n - 1)⁻¹ * ∑ r : ι, ∑ s : ι, ‖b r s‖ ^ 2)
        = (n - 1)⁻¹ * (n ^ 2)⁻¹ * ∑ r : ι, ∑ s : ι, ‖b r s‖ ^ 2 := by rw [inv_pow]; ring
      _ ≤ (n - 1)⁻¹ * (n ^ 2)⁻¹ * ∑ r : ι, ∑ s : ι, ‖a r s - rowMean r‖ ^ 2 :=
        mul_le_mul_of_nonneg_left horth (by positivity)

end UniformPermutationVariance

end Papers.arxiv_2601_01649
