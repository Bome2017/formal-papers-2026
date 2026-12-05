module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Bruno, Ugo Vaccaro, "An Information
   Theoretic Treatment of Yager's Probability Distribution Negation", arXiv:2608.00594 (v1),
   https://arxiv.org/abs/2608.00594, DOI: https://doi.org/10.1007/s00500-026-11413-9. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2608_00594.MajorizationDivergence

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Section 3: Yager's Negation Maximizes the Kullback–Leibler Divergence

This module formalizes Section 3 of Bruno and Vaccaro (2026), proving that
among all independent (linear) probability distribution negators $\mathcal{N}_\alpha$
($\alpha \in [0, 1]$), Yager's negation $\mathcal{N}_Y = \mathcal{N}_0$ maximizes the
Kullback–Leibler divergence $D(\mathbf{p} \Vert \mathcal{N}_\alpha(\mathbf{p}))$.

## Main declarations

- `yagerNegation_mem_probSimplex`: simplex closure of Yager's negation for $n \ge 2$.
- `chiSqDivReal`, `chiSqDivReal_def`, `chiSqDivReal_uniformDist`,
  `chiSqDivReal_uniformDist_eq_sum_sq`, `chiSqDivReal_uniformDist_nonneg`,
  `chiSqDivReal_uniformDist_eq_zero_iff`, `chiSqDivReal_uniformDist_pos_of_ne`,
  `ofReal_chiSqDivReal_uniformDist`: real-valued Pearson $\chi^2$-divergence, its uniform
  specialization $n \sum_{i=1}^n p_i^2 - 1$, nonnegativity via Cauchy–Schwarz, equality
  characterization $\mathbf{p} = \mathbf{u}_n$, and bridge to `InformationTheory.chiSqDiv`.
- `klDiv_pmfOfProbSimplex_eq_ofReal_log_two_mul_klDivBase2`, `klDivBase2_nonneg_of_pos`,
  `klDiv_indepNegation_convex`, `klDiv_indepNegation_antitone`,
  `klDiv_indepNegation_le_yagerNegation`, `klDiv_indepNegation_lt_yagerNegation_of_ne`,
  `klDiv_isNegator_le_yagerNegation`: unconditional `[0, ∞]` convexity, monotonicity, and global
  maximality of Yager's negation on the entire probability simplex (including Dirac vertices).
- `convexOn_klDivBase2_indepNegation`, `hasDerivAt_klDivBase2_indepNegation`,
  `deriv_klDivBase2_indepNegation_eq`, `deriv_klDivBase2_indepNegation_one`,
  `deriv_klDivBase2_indepNegation_one_nonpos`, `deriv_klDivBase2_indepNegation_one_neg_of_ne`,
  `deriv_klDivBase2_indepNegation_nonpos`, `deriv_klDivBase2_indepNegation_neg_of_ne`,
  `antitoneOn_klDivBase2_indepNegation`, `strictAntiOn_klDivBase2_indepNegation_of_ne`,
  `klDivBase2_indepNegation_le_yagerNegation`, `klDivBase2_indepNegation_lt_yagerNegation_of_ne`,
  `isGreatest_klDivBase2_indepNegation`, `klDivBase2_isNegator_le_yagerNegation`: real-valued
  base-$2$ convexity, derivative formula, boundary evaluation at $\alpha = 1$ in terms of
  $\chi^2(\mathbf{p} \Vert \mathbf{u}_n)$, antitonicity on $[0, 1]$, and $\arg\max$
  characterization on the interior of `ProbSimplex n`.
- `klDivBase2_fin2_witness`, `klDiv_dirac_fin2_witness`: non-vacuity and boundary witnesses.

## Source correspondence

In `arXiv.tex`, Section 3:
- `\label{eq:max_relative_entropy}` (eq. (10)) and `\label{th:1}`:
  `klDiv_indepNegation_le_yagerNegation`, `klDiv_isNegator_le_yagerNegation`,
  `klDivBase2_indepNegation_le_yagerNegation`, `klDivBase2_isNegator_le_yagerNegation`, and
  `isGreatest_klDivBase2_indepNegation`.
- Convexity of $\alpha \mapsto D(\mathbf{p} \Vert \mathcal{N}_\alpha(\mathbf{p}))$ on $[0, 1]$ and
  `\label{eq:f_convexity}` (eq. (11)): `klDiv_indepNegation_convex`,
  `convexOn_klDivBase2_indepNegation`, and `deriv_klDivBase2_indepNegation_nonpos`.
- Derivative formula `\label{eq:f_derivative}` (eq. (12)):
  `hasDerivAt_klDivBase2_indepNegation` and `deriv_klDivBase2_indepNegation_eq`.
- Boundary derivative evaluation `\label{eq:step_1_f'1}`,
  `\label{eq:final_step_f'1}` (eqs. (13)–(15)) and Pearson $\chi^2$-divergence:
  `chiSqDivReal`, `chiSqDivReal_uniformDist`, `chiSqDivReal_uniformDist_nonneg`,
  `chiSqDivReal_uniformDist_eq_zero_iff`, `ofReal_chiSqDivReal_uniformDist`, and
  `deriv_klDivBase2_indepNegation_one`.
- Non-positivity of $f'(\alpha)$ and antitonicity of $f(\alpha)$ on $[0, 1]$ (eq. (16)):
  `deriv_klDivBase2_indepNegation_nonpos` and `antitoneOn_klDivBase2_indepNegation`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory Topology

namespace Papers.arxiv_2608_00594

/-! ### 1. Simplex closure and strict positivity of negator coordinates -/

section NegatorPositivity

/-- For $n \ge 2$, Yager's negation maps `ProbSimplex n` into itself. -/
theorem yagerNegation_mem_probSimplex {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℝ}
    (hp : p ∈ ProbSimplex n) : yagerNegation n p ∈ ProbSimplex n :=
  (isNegator_yagerNegator hn).isProbNegation.1 hp

private lemma card_sub_one_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma yagerNegator_pos_of_lt_one {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x < 1) :
    0 < yagerNegator n x := by
  rw [yagerNegator_apply]
  exact div_pos (sub_pos.mpr hx) (card_sub_one_pos_of_two_le hn)

private lemma indepNegator_pos_of_lt_one {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {x : ℝ} (hx : x < 1) :
    0 < indepNegator n α x := by
  rw [indepNegator_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hy_pos : 0 < (1 - x) / ((n : ℝ) - 1) :=
    div_pos (sub_pos.mpr hx) (card_sub_one_pos_of_two_le hn)
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · simpa using hy_pos
  · exact add_pos_of_pos_of_nonneg (mul_pos hα_pos (one_div_pos.mpr hn_pos))
      (mul_nonneg (sub_nonneg.mpr hα.2) hy_pos.le)

private lemma indepNegator_pos_of_mem_Ioc {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) {x : ℝ} (hx : x ≤ 1) :
    0 < indepNegator n α x := by
  rw [indepNegator_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hy_nn : 0 ≤ (1 - x) / ((n : ℝ) - 1) :=
    div_nonneg (sub_nonneg.mpr hx) (card_sub_one_pos_of_two_le hn).le
  exact add_pos_of_pos_of_nonneg (mul_pos hα.1 (one_div_pos.mpr hn_pos))
    (mul_nonneg (sub_nonneg.mpr hα.2) hy_nn)

private lemma hasDerivAt_indepNegator {n : ℕ} (x α : ℝ) :
    HasDerivAt (fun t ↦ indepNegator n t x) (1 / (n : ℝ) - (1 - x) / ((n : ℝ) - 1)) α := by
  have hfun : (fun t ↦ indepNegator n t x) =
      fun t ↦ (1 / (n : ℝ) - (1 - x) / ((n : ℝ) - 1)) * t + (1 - x) / ((n : ℝ) - 1) := by
    ext t; rw [indepNegator_apply]; ring
  rw [hfun]
  simpa using ((hasDerivAt_id α).const_mul (1 / (n : ℝ) - (1 - x) / ((n : ℝ) - 1))).add_const
    ((1 - x) / ((n : ℝ) - 1))

end NegatorPositivity

/-! ### 2. Pearson $\chi^2$-divergence and uniform distribution -/

section ChiSqDiv

/-- Pearson $\chi^2$-divergence
$\chi^2(\mathbf{p} \Vert \mathbf{q}) = \sum_{i=1}^n \frac{p_i^2}{q_i} - 1$. -/
noncomputable def chiSqDivReal {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, p i ^ 2 / q i - 1

/-- Definitional unfolding of `chiSqDivReal`. -/
lemma chiSqDivReal_def {n : ℕ} (p q : Fin n → ℝ) :
    chiSqDivReal p q = ∑ i : Fin n, p i ^ 2 / q i - 1 := rfl

/-- For $\mathbf{p} \in \mathbb{R}^n$ with $n > 0$, Pearson $\chi^2$-divergence relative to the
uniform distribution simplifies to
$\chi^2(\mathbf{p} \Vert \mathbf{u}_n) = n \sum_{i=1}^n p_i^2 - 1$. -/
theorem chiSqDivReal_uniformDist {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ) :
    chiSqDivReal p (uniformDist n) = (n : ℝ) * (∑ i : Fin n, p i ^ 2) - 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [chiSqDivReal_def]
  have hterm : ∀ i : Fin n, p i ^ 2 / uniformDist n i = (n : ℝ) * p i ^ 2 := fun i ↦ by
    rw [uniformDist_apply]; field_simp [hn_ne]
  simp_rw [hterm, ← Finset.mul_sum]

/-- Centered quadratic identity for Pearson $\chi^2$-divergence against the uniform distribution:
for $\mathbf{p} \in \mathcal{P}_n$ with $n > 0$,
$\chi^2(\mathbf{p} \Vert \mathbf{u}_n) = n \sum_{i=1}^n (p_i - 1 / n)^2$. -/
theorem chiSqDivReal_uniformDist_eq_sum_sq {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ}
    (hp : p ∈ ProbSimplex n) :
    chiSqDivReal p (uniformDist n) = (n : ℝ) * ∑ i : Fin n, (p i - 1 / (n : ℝ)) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hp_sum : ∑ i : Fin n, p i = 1 := sum_eq_one_of_mem_probSimplex hp
  rw [chiSqDivReal_uniformDist hn p]
  have hsq : ∀ i : Fin n,
      (p i - 1 / (n : ℝ)) ^ 2 = p i ^ 2 - 2 * (1 / (n : ℝ)) * p i + (1 / (n : ℝ)) ^ 2 :=
    fun i ↦ by ring
  simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]
  ring

/-- Nonnegativity of Pearson $\chi^2$-divergence relative to the uniform distribution via
Cauchy–Schwarz $(\sum_{i=1}^n p_i)^2 \le n \sum_{i=1}^n p_i^2$. -/
theorem chiSqDivReal_uniformDist_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n) :
    0 ≤ chiSqDivReal p (uniformDist n) := by
  have hn : 0 < n := pos_of_mem_probSimplex hp
  rw [chiSqDivReal_uniformDist hn p]
  have hcs : (∑ i : Fin n, p i) ^ 2 ≤ (Finset.univ.card : ℝ) * ∑ i : Fin n, p i ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [sum_eq_one_of_mem_probSimplex hp, one_pow, Finset.card_univ, Fintype.card_fin] at hcs
  linarith

/-- For $\mathbf{p} \in \mathcal{P}_n$, $\chi^2(\mathbf{p} \Vert \mathbf{u}_n) = 0$ if and only if
$\mathbf{p} = \mathbf{u}_n$. -/
theorem chiSqDivReal_uniformDist_eq_zero_iff {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n) :
    chiSqDivReal p (uniformDist n) = 0 ↔ p = uniformDist n := by
  have hn : 0 < n := pos_of_mem_probSimplex hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [chiSqDivReal_uniformDist_eq_sum_sq hn hp, mul_eq_zero, or_iff_right hn_pos.ne',
    Finset.sum_sq_eq_zero_iff]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i _ ↦ ?_⟩
  · rw [uniformDist_apply]; exact sub_eq_zero.mp (h i (Finset.mem_univ i))
  · rw [h, uniformDist_apply, sub_self]

/-- For $\mathbf{p} \in \mathcal{P}_n$ with $\mathbf{p} \ne \mathbf{u}_n$,
$0 < \chi^2(\mathbf{p} \Vert \mathbf{u}_n)$. -/
theorem chiSqDivReal_uniformDist_pos_of_ne {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n)
    (hne : p ≠ uniformDist n) : 0 < chiSqDivReal p (uniformDist n) :=
  lt_of_le_of_ne (chiSqDivReal_uniformDist_nonneg hp)
    (Ne.symm (mt (chiSqDivReal_uniformDist_eq_zero_iff hp).mp hne))

/-- Bridge between `chiSqDivReal p (uniformDist n)` and PaperLib's measure-theoretic Pearson
divergence `InformationTheory.chiSqDiv`. -/
theorem ofReal_chiSqDivReal_uniformDist {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ}
    (hp : p ∈ ProbSimplex n) :
    ENNReal.ofReal (chiSqDivReal p (uniformDist n)) =
      InformationTheory.chiSqDiv (pmfOfProbSimplex hp).toMeasure
        (pmfOfProbSimplex (uniformDist_mem_probSimplex hn)).toMeasure := by
  let hu := uniformDist_mem_probSimplex hn
  let μ : Measure (Fin n) := (pmfOfProbSimplex hp).toMeasure
  let ν : Measure (Fin n) := (pmfOfProbSimplex hu).toMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hν_ne : ∀ i : Fin n, ν {i} ≠ 0 := fun i ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), pmfOfProbSimplex_apply,
      uniformDist_apply]
    exact (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hn_pos)).ne'
  have hac : μ ≪ ν := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hν_ne
  change ENNReal.ofReal (chiSqDivReal p (uniformDist n)) = InformationTheory.chiSqDiv μ ν
  rw [InformationTheory.chiSqDiv_of_ac hac, lintegral_fintype]
  have hterm : ∀ i : Fin n,
      ENNReal.ofReal (((μ.rnDeriv ν i).toReal - 1) ^ 2) * ν {i} =
        ENNReal.ofReal (((n : ℝ) * p i - 1) ^ 2 * (1 / (n : ℝ))) := fun i ↦ by
    have hμi : μ {i} = ENNReal.ofReal (p i) := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), pmfOfProbSimplex_apply]
    have hνi : ν {i} = ENNReal.ofReal (1 / (n : ℝ)) := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), pmfOfProbSimplex_apply,
        uniformDist_apply]
    have hrn : (μ.rnDeriv ν i).toReal = (n : ℝ) * p i := by
      rw [Measure.rnDeriv_eq_measure_singleton_div (hν_ne i) (measure_ne_top ν _),
        ENNReal.toReal_div, hμi, hνi, ENNReal.toReal_ofReal (nonneg_of_mem_probSimplex hp i),
        ENNReal.toReal_ofReal (one_div_nonneg.mpr hn_pos.le), one_div, div_inv_eq_mul, mul_comm]
    rw [hrn, hνi, ← ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    mul_nonneg (sq_nonneg _) (one_div_nonneg.mpr hn_pos.le)]
  congr 1
  rw [chiSqDivReal_uniformDist_eq_sum_sq hn hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hn_pos.ne']

end ChiSqDiv

/-! ### 3. Unconditional $[0, \infty]$ convexity and maximality of Yager's negation -/

section MeasureKLDivergence

/-- Bridge between Mathlib's `InformationTheory.klDiv` on `PMF` measures and `klDivBase2` when the
reference distribution `q` has strictly positive coordinates. -/
theorem klDiv_pmfOfProbSimplex_eq_ofReal_log_two_mul_klDivBase2 {n : ℕ} {p q : Fin n → ℝ}
    (hp : p ∈ ProbSimplex n) (hq : q ∈ ProbSimplex n) (hq_pos : ∀ i : Fin n, 0 < q i) :
    InformationTheory.klDiv (pmfOfProbSimplex hp).toMeasure (pmfOfProbSimplex hq).toMeasure =
      ENNReal.ofReal (Real.log 2 * klDivBase2 p q) := by
  let μ : Measure (Fin n) := (pmfOfProbSimplex hp).toMeasure
  let ν : Measure (Fin n) := (pmfOfProbSimplex hq).toMeasure
  have hν_ne : ∀ i : Fin n, ν {i} ≠ 0 := fun i ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), pmfOfProbSimplex_apply]
    exact (ENNReal.ofReal_pos.mpr (hq_pos i)).ne'
  have hμ_real : ∀ i : Fin n, μ.real {i} = p i := fun i ↦ by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
      toReal_pmfOfProbSimplex_apply]
  have hν_real : ∀ i : Fin n, ν.real {i} = q i := fun i ↦ by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
      toReal_pmfOfProbSimplex_apply]
  change InformationTheory.klDiv μ ν = ENNReal.ofReal (Real.log 2 * klDivBase2 p q)
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_ne, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  simp_rw [hμ_real, hν_real]
  rw [klDivBase2_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.logb]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-- Nonnegativity of `klDivBase2 p q` on `ProbSimplex n` when `q` has strictly positive
coordinates. -/
theorem klDivBase2_nonneg_of_pos {n : ℕ} {p q : Fin n → ℝ} (hp : p ∈ ProbSimplex n)
    (hq : q ∈ ProbSimplex n) (hq_pos : ∀ i : Fin n, 0 < q i) : 0 ≤ klDivBase2 p q := by
  rw [klDivBase2_eq_discreteKLDiv_div]
  exact div_nonneg (InformationTheory.discreteKLDiv_nonneg
    (nonneg_of_mem_probSimplex hp) (nonneg_of_mem_probSimplex hq)
    (sum_eq_one_of_mem_probSimplex hp) (sum_eq_one_of_mem_probSimplex hq)
    fun i hqi ↦ absurd hqi (hq_pos i).ne') (Real.log_nonneg (by norm_num))

/-- Unconditional $[0, \infty]$-valued convexity of
$\alpha \mapsto D(\mathbf{p} \Vert \mathcal{N}_\alpha(\mathbf{p}))$ on $[0, 1]$ for all
$\mathbf{p} \in \mathcal{P}_n$ (including Dirac vertices). -/
theorem klDiv_indepNegation_convex {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {a b : ℝ≥0} (hab : a + b = 1) :
    InformationTheory.klDiv (pmfOfProbSimplex hp).toMeasure
        (pmfOfProbSimplex (indepNegation_mem_probSimplex hn
          ((convex_Icc (0 : ℝ) 1) hα₁ hα₂ a.coe_nonneg b.coe_nonneg
            (by exact_mod_cast hab)) hp)).toMeasure ≤
      a * InformationTheory.klDiv (pmfOfProbSimplex hp).toMeasure
        (pmfOfProbSimplex (indepNegation_mem_probSimplex hn hα₁ hp)).toMeasure +
      b * InformationTheory.klDiv (pmfOfProbSimplex hp).toMeasure
        (pmfOfProbSimplex (indepNegation_mem_probSimplex hn hα₂ hp)).toMeasure := by
  have hα := (convex_Icc (0 : ℝ) 1) hα₁ hα₂ a.coe_nonneg b.coe_nonneg (by exact_mod_cast hab)
  have hpmf_mix :
      pmfOfProbSimplex (indepNegation_mem_probSimplex hn hα hp) =
        (pmfOfProbSimplex (indepNegation_mem_probSimplex hn hα₁ hp)).mix hab
          (pmfOfProbSimplex (indepNegation_mem_probSimplex hn hα₂ hp)) := by
    ext i
    rw [pmfOfProbSimplex_apply, PMF.mix_apply, pmfOfProbSimplex_apply, pmfOfProbSimplex_apply]
    have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    have h1 : 1 - ((a : ℝ) * α₁ + (b : ℝ) * α₂) =
        (a : ℝ) * (1 - α₁) + (b : ℝ) * (1 - α₂) := by
      linear_combination -hab_real
    have hlin : indepNegation n ((a : ℝ) • α₁ + (b : ℝ) • α₂) bp i =
        (a : ℝ) * indepNegation n α₁ bp i + (b : ℝ) * indepNegation n α₂ bp i := by
      simp only [indepNegation_apply, smul_eq_mul]
      rw [h1]
      ring
    have hx₁ : 0 ≤ indepNegation n α₁ bp i :=
      nonneg_of_mem_probSimplex (indepNegation_mem_probSimplex hn hα₁ hp) i
    have hx₂ : 0 ≤ indepNegation n α₂ bp i :=
      nonneg_of_mem_probSimplex (indepNegation_mem_probSimplex hn hα₂ hp) i
    rw [hlin, ENNReal.ofReal_add (mul_nonneg a.coe_nonneg hx₁) (mul_nonneg b.coe_nonneg hx₂),
      ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  rw [hpmf_mix, PMF.toMeasure_mix]
  exact InformationTheory.klDiv_smul_add_smul_right_le hab

end MeasureKLDivergence

/-! ### 4. Real-valued base-$2$ convexity, derivative calculus, and Yager maximality -/

section RealKLDivergence

/-- Real-valued base-$2$ convexity of
$\alpha \mapsto D(\mathbf{p} \Vert \mathcal{N}_\alpha(\mathbf{p}))$ on $[0, 1]$ on the interior
of `ProbSimplex n`. -/
theorem convexOn_klDivBase2_indepNegation {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) (hbp : ∀ i : Fin n, bp i < 1) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun α ↦ klDivBase2 bp (indepNegation n α bp)) := by
  refine ⟨convex_Icc (0 : ℝ) 1, fun α₁ hα₁ α₂ hα₂ a b ha hb hab ↦ ?_⟩
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := Subtype.ext hab
  have ha_enn : (a' : ℝ≥0∞) = ENNReal.ofReal a := by rw [← ENNReal.ofReal_coe_nnreal]; rfl
  have hb_enn : (b' : ℝ≥0∞) = ENNReal.ofReal b := by rw [← ENNReal.ofReal_coe_nnreal]; rfl
  have hα := (convex_Icc (0 : ℝ) 1) hα₁ hα₂ ha hb hab
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos_of : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ∀ i : Fin n, 0 < indepNegation n t bp i :=
    fun ht i ↦ by rw [indepNegation_apply]; exact indepNegator_pos_of_lt_one hn ht (hbp i)
  have hbridge : ∀ {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1),
      InformationTheory.klDiv (pmfOfProbSimplex hp).toMeasure
        (pmfOfProbSimplex (indepNegation_mem_probSimplex hn ht hp)).toMeasure =
      ENNReal.ofReal (Real.log 2 * klDivBase2 bp (indepNegation n t bp)) :=
    fun ht ↦ klDiv_pmfOfProbSimplex_eq_ofReal_log_two_mul_klDivBase2 hp
      (indepNegation_mem_probSimplex hn ht hp) (hpos_of ht)
  have hnn : ∀ {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1),
      0 ≤ Real.log 2 * klDivBase2 bp (indepNegation n t bp) :=
    fun ht ↦ mul_nonneg hlog2_pos.le
      (klDivBase2_nonneg_of_pos hp (indepNegation_mem_probSimplex hn ht hp) (hpos_of ht))
  have hconv := klDiv_indepNegation_convex hn hp hα₁ hα₂ hab'
  change InformationTheory.klDiv (pmfOfProbSimplex hp).toMeasure
      (pmfOfProbSimplex (indepNegation_mem_probSimplex hn hα hp)).toMeasure ≤
    (a' : ℝ≥0∞) * InformationTheory.klDiv (pmfOfProbSimplex hp).toMeasure
      (pmfOfProbSimplex (indepNegation_mem_probSimplex hn hα₁ hp)).toMeasure +
    (b' : ℝ≥0∞) * InformationTheory.klDiv (pmfOfProbSimplex hp).toMeasure
      (pmfOfProbSimplex (indepNegation_mem_probSimplex hn hα₂ hp)).toMeasure at hconv
  rw [hbridge hα, hbridge hα₁, hbridge hα₂, ha_enn, hb_enn,
    ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add (mul_nonneg ha (hnn hα₁)) (mul_nonneg hb (hnn hα₂))] at hconv
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (mul_nonneg ha (hnn hα₁)) (mul_nonneg hb (hnn hα₂)))).mp hconv
  change klDivBase2 bp (indepNegation n (a * α₁ + b * α₂) bp) ≤
    a * klDivBase2 bp (indepNegation n α₁ bp) + b * klDivBase2 bp (indepNegation n α₂ bp)
  exact le_of_mul_le_mul_left (hreal.trans_eq (by ring)) hlog2_pos

/-- Explicit derivative formula for
$f(\alpha) = D(\mathbf{p} \Vert \mathcal{N}_\alpha(\mathbf{p}))$ on $\alpha \in [0, 1]$:
$f'(\alpha) = -\frac{1}{\ln 2} \sum_{i=1}^n p_i \frac{1/n - (1 - p_i)/(n - 1)}{N_\alpha(p_i)}$. -/
theorem hasDerivAt_klDivBase2_indepNegation {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : ∀ i : Fin n, bp i < 1) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ klDivBase2 bp (indepNegation n t bp))
      (-(1 / Real.log 2) * ∑ i : Fin n,
        bp i * ((1 / (n : ℝ) - (1 - bp i) / ((n : ℝ) - 1)) / indepNegator n α (bp i))) α := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  have hfun : (fun t ↦ klDivBase2 bp (indepNegation n t bp)) =
      fun t ↦ ∑ i : Fin n, bp i * Real.logb 2 (bp i / indepNegator n t (bp i)) := by
    ext t; simp only [klDivBase2_def, indepNegation_apply, indepNegator_apply]
  rw [hfun, Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  set g : ℝ → ℝ := fun t ↦ indepNegator n t (bp i)
  set d : ℝ := 1 / (n : ℝ) - (1 - bp i) / ((n : ℝ) - 1)
  have hg : HasDerivAt g d α := hasDerivAt_indepNegator (bp i) α
  have hg_ne : g α ≠ 0 := (indepNegator_pos_of_lt_one hn hα (hbp i)).ne'
  change HasDerivAt (fun t ↦ bp i * Real.logb 2 (bp i / g t))
    (-(1 / Real.log 2) * (bp i * (d / g α))) α
  rcases eq_or_ne (bp i) 0 with hpi | hpi
  · simpa [hpi] using hasDerivAt_const α (0 : ℝ)
  · have hdiv : HasDerivAt (fun t ↦ bp i / g t) ((0 * g α - bp i * d) / g α ^ 2) α :=
      (hasDerivAt_const α (bp i)).fun_div hg hg_ne
    have hlog : HasDerivAt (fun t ↦ Real.log (bp i / g t))
        (((0 * g α - bp i * d) / g α ^ 2) / (bp i / g α)) α :=
      hdiv.log (div_ne_zero hpi hg_ne)
    have hlogb : HasDerivAt (fun t ↦ Real.logb 2 (bp i / g t))
        ((((0 * g α - bp i * d) / g α ^ 2) / (bp i / g α)) / Real.log 2) α := by
      simpa only [Real.logb] using hlog.div_const (Real.log 2)
    convert hlogb.const_mul (bp i) using 1
    field_simp [hpi, hg_ne, hlog2_ne]
    ring

/-- Pointwise evaluation of `deriv (fun t ↦ klDivBase2 bp (indepNegation n t bp)) α` on
$\alpha \in [0, 1]$. -/
theorem deriv_klDivBase2_indepNegation_eq {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : ∀ i : Fin n, bp i < 1) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    deriv (fun t ↦ klDivBase2 bp (indepNegation n t bp)) α =
      -(1 / Real.log 2) * ∑ i : Fin n,
        bp i * ((1 / (n : ℝ) - (1 - bp i) / ((n : ℝ) - 1)) / indepNegator n α (bp i)) :=
  (hasDerivAt_klDivBase2_indepNegation hn hbp hα).deriv

/-- Evaluation of the derivative at $\alpha = 1$ in terms of Pearson $\chi^2$-divergence:
$f'(1) = -\frac{1}{(n - 1) \ln 2} \chi^2(\mathbf{p} \Vert \mathbf{u}_n)$. -/
theorem deriv_klDivBase2_indepNegation_one {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) (hbp : ∀ i : Fin n, bp i < 1) :
    deriv (fun t ↦ klDivBase2 bp (indepNegation n t bp)) 1 =
      -(1 / (((n : ℝ) - 1) * Real.log 2)) * chiSqDivReal bp (uniformDist n) := by
  rw [deriv_klDivBase2_indepNegation_eq hn hbp ⟨zero_le_one, le_rfl⟩,
    chiSqDivReal_uniformDist (by omega) bp]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
  have hsub_ne : (n : ℝ) - 1 ≠ 0 := (card_sub_one_pos_of_two_le hn).ne'
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [indepNegator_one, uniformNegator_apply]
  have hterm : ∀ i : Fin n,
      bp i * ((1 / (n : ℝ) - (1 - bp i) / ((n : ℝ) - 1)) / (1 / (n : ℝ))) =
        ((n : ℝ) * bp i ^ 2 - bp i) / ((n : ℝ) - 1) := fun i ↦ by
    field_simp [hn_ne, hsub_ne]
    ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_eq_one_of_mem_probSimplex hp]
  field_simp [hsub_ne, hlog2_ne]

/-- Non-positivity of the boundary derivative $f'(1) \le 0$. -/
theorem deriv_klDivBase2_indepNegation_one_nonpos {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) (hbp : ∀ i : Fin n, bp i < 1) :
    deriv (fun t ↦ klDivBase2 bp (indepNegation n t bp)) 1 ≤ 0 := by
  rw [deriv_klDivBase2_indepNegation_one hn hp hbp]
  have hcoeff : 0 < 1 / (((n : ℝ) - 1) * Real.log 2) :=
    one_div_pos.mpr (mul_pos (card_sub_one_pos_of_two_le hn) (Real.log_pos (by norm_num)))
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcoeff.le)
    (chiSqDivReal_uniformDist_nonneg hp)

/-- Strict negativity $f'(1) < 0$ whenever $\mathbf{p} \ne \mathbf{u}_n$. -/
theorem deriv_klDivBase2_indepNegation_one_neg_of_ne {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) (hbp : ∀ i : Fin n, bp i < 1) (hne : bp ≠ uniformDist n) :
    deriv (fun t ↦ klDivBase2 bp (indepNegation n t bp)) 1 < 0 := by
  rw [deriv_klDivBase2_indepNegation_one hn hp hbp]
  have hcoeff : 0 < 1 / (((n : ℝ) - 1) * Real.log 2) :=
    one_div_pos.mpr (mul_pos (card_sub_one_pos_of_two_le hn) (Real.log_pos (by norm_num)))
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hcoeff)
    (chiSqDivReal_uniformDist_pos_of_ne hp hne)

/-- Non-positivity $f'(\alpha) \le f'(1) \le 0$ for all $\alpha \in [0, 1]$ by convexity. -/
theorem deriv_klDivBase2_indepNegation_nonpos {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) (hbp : ∀ i : Fin n, bp i < 1) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    deriv (fun t ↦ klDivBase2 bp (indepNegation n t bp)) α ≤ 0 := by
  have hmono : MonotoneOn (deriv (fun t ↦ klDivBase2 bp (indepNegation n t bp)))
      (Set.Icc (0 : ℝ) 1) :=
    (convexOn_klDivBase2_indepNegation hn hp hbp).monotoneOn_deriv
      fun t ht ↦ (hasDerivAt_klDivBase2_indepNegation hn hbp ht).differentiableAt
  exact (hmono hα ⟨zero_le_one, le_rfl⟩ hα.2).trans
    (deriv_klDivBase2_indepNegation_one_nonpos hn hp hbp)

/-- Strict negativity $f'(\alpha) < 0$ for all $\alpha \in [0, 1]$ when
$\mathbf{p} \ne \mathbf{u}_n$. -/
theorem deriv_klDivBase2_indepNegation_neg_of_ne {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) (hbp : ∀ i : Fin n, bp i < 1) (hne : bp ≠ uniformDist n) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    deriv (fun t ↦ klDivBase2 bp (indepNegation n t bp)) α < 0 := by
  have hmono : MonotoneOn (deriv (fun t ↦ klDivBase2 bp (indepNegation n t bp)))
      (Set.Icc (0 : ℝ) 1) :=
    (convexOn_klDivBase2_indepNegation hn hp hbp).monotoneOn_deriv
      fun t ht ↦ (hasDerivAt_klDivBase2_indepNegation hn hbp ht).differentiableAt
  exact (hmono hα ⟨zero_le_one, le_rfl⟩ hα.2).trans_lt
    (deriv_klDivBase2_indepNegation_one_neg_of_ne hn hp hbp hne)

/-- Antitonicity of $\alpha \mapsto D(\mathbf{p} \Vert \mathcal{N}_\alpha(\mathbf{p}))$ on
$\alpha \in [0, 1]$. -/
theorem antitoneOn_klDivBase2_indepNegation {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) (hbp : ∀ i : Fin n, bp i < 1) :
    AntitoneOn (fun α ↦ klDivBase2 bp (indepNegation n α bp)) (Set.Icc (0 : ℝ) 1) :=
  antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1)
    (fun _ hα ↦ (hasDerivAt_klDivBase2_indepNegation hn hbp hα).continuousAt.continuousWithinAt)
    (fun _ hα ↦ (hasDerivAt_klDivBase2_indepNegation hn hbp
      (interior_subset hα)).differentiableAt.differentiableWithinAt)
    (fun _ hα ↦ deriv_klDivBase2_indepNegation_nonpos hn hp hbp (interior_subset hα))

/-- Strict antitonicity of $\alpha \mapsto D(\mathbf{p} \Vert \mathcal{N}_\alpha(\mathbf{p}))$ on
$\alpha \in [0, 1]$ whenever $\mathbf{p} \ne \mathbf{u}_n$. -/
theorem strictAntiOn_klDivBase2_indepNegation_of_ne {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) (hbp : ∀ i : Fin n, bp i < 1) (hne : bp ≠ uniformDist n) :
    StrictAntiOn (fun α ↦ klDivBase2 bp (indepNegation n α bp)) (Set.Icc (0 : ℝ) 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) 1)
    (fun _ hα ↦ (hasDerivAt_klDivBase2_indepNegation hn hbp hα).continuousAt.continuousWithinAt)
    (fun _ hα ↦ deriv_klDivBase2_indepNegation_neg_of_ne hn hp hbp hne (interior_subset hα))

/-- Yager's negation maximizes base-$2$ Kullback–Leibler divergence among independent negators:
for $\mathbf{p} \in \mathcal{P}_n$ with $p_i < 1$ and $\alpha \in [0, 1]$, we have
$D(\mathbf{p} \Vert \mathcal{N}_\alpha(\mathbf{p})) \le
D(\mathbf{p} \Vert \mathcal{N}_Y(\mathbf{p}))$.
-/
theorem klDivBase2_indepNegation_le_yagerNegation {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) (hbp : ∀ i : Fin n, bp i < 1) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    klDivBase2 bp (indepNegation n α bp) ≤ klDivBase2 bp (yagerNegation n bp) := by
  simpa only [indepNegation_zero] using
    antitoneOn_klDivBase2_indepNegation hn hp hbp ⟨le_rfl, zero_le_one⟩ hα hα.1

/-- Strict maximality of Yager's negation in base-$2$ Kullback–Leibler divergence for
$\alpha \in (0, 1]$ whenever $\mathbf{p} \ne \mathbf{u}_n$ and $p_i < 1$. -/
theorem klDivBase2_indepNegation_lt_yagerNegation_of_ne {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) (hbp : ∀ i : Fin n, bp i < 1) (hne : bp ≠ uniformDist n) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    klDivBase2 bp (indepNegation n α bp) < klDivBase2 bp (yagerNegation n bp) := by
  simpa only [indepNegation_zero] using
    strictAntiOn_klDivBase2_indepNegation_of_ne hn hp hbp hne
      ⟨le_rfl, zero_le_one⟩ ⟨hα.1.le, hα.2⟩ hα.1

/-- Variational $\arg\max$ characterization of Yager's negation in base-$2$ Kullback–Leibler
divergence over $\alpha \in [0, 1]$. -/
theorem isGreatest_klDivBase2_indepNegation {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) (hbp : ∀ i : Fin n, bp i < 1) :
    IsGreatest ((fun α ↦ klDivBase2 bp (indepNegation n α bp)) '' Set.Icc (0 : ℝ) 1)
      (klDivBase2 bp (yagerNegation n bp)) :=
  ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩,
    fun _ ⟨_, hα, hy⟩ ↦ hy ▸ klDivBase2_indepNegation_le_yagerNegation hn hp hbp hα⟩

/-- For $n \ge 3$, $\mathbf{p} \in \mathcal{P}_n$ with $p_i < 1$, and any $n$-ary negator
`IsNegator n N`, Yager's negation maximizes base-$2$ Kullback–Leibler divergence:
$D(\mathbf{p} \Vert N(\mathbf{p})) \le D(\mathbf{p} \Vert \mathcal{N}_Y(\mathbf{p}))$. -/
theorem klDivBase2_isNegator_le_yagerNegation {n : ℕ} (hn : 3 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) (hbp : ∀ i : Fin n, bp i < 1) {N : ℝ → ℝ} (hN : IsNegator n N) :
    klDivBase2 bp (fun i ↦ N (bp i)) ≤ klDivBase2 bp (yagerNegation n bp) := by
  obtain ⟨α, hα, hEq⟩ := (isNegator_iff_exists_indepNegator hn N).mp hN
  have hfun : (fun i ↦ N (bp i)) = indepNegation n α bp :=
    funext fun i ↦ hEq (bp i) (mem_Icc_of_mem_probSimplex hp i)
  rw [hfun]
  exact klDivBase2_indepNegation_le_yagerNegation (by omega) hp hbp hα

end RealKLDivergence

/-! ### 5. Unconditional $[0, \infty]$ antitonicity and maximality across `ProbSimplex n` -/

section UnconditionalKLMaximality

private lemma eq_pi_single_of_coord_eq_one {n : ℕ} {bp : Fin n → ℝ} (hp : bp ∈ ProbSimplex n)
    {i₀ : Fin n} (hi₀ : bp i₀ = 1) (j : Fin n) (hj : j ≠ i₀) : bp j = 0 := by
  classical
  have hsum : ∑ i ∈ Finset.univ.erase i₀, bp i = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ bp (Finset.mem_univ i₀)
    linarith [sum_eq_one_of_mem_probSimplex hp]
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ nonneg_of_mem_probSimplex hp i).mp hsum j
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)

/-- Unconditional $[0, \infty]$-valued antitonicity of
$\alpha \mapsto D(\mathbf{p} \Vert \mathcal{N}_\alpha(\mathbf{p}))$ on $[0, 1]$ for all
$\mathbf{p} \in \mathcal{P}_n$ (including Dirac vertices). -/
theorem klDiv_indepNegation_antitone {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) (hle : α₁ ≤ α₂) :
    InformationTheory.klDiv (pmfOfProbSimplex hp).toMeasure
        (pmfOfProbSimplex (indepNegation_mem_probSimplex hn hα₂ hp)).toMeasure ≤
      InformationTheory.klDiv (pmfOfProbSimplex hp).toMeasure
        (pmfOfProbSimplex (indepNegation_mem_probSimplex hn hα₁ hp)).toMeasure := by
  by_cases hdirac : ∃ i₀ : Fin n, bp i₀ = 1
  · obtain ⟨i₀, hi₀⟩ := hdirac
    rcases eq_or_lt_of_le hα₁.1 with rfl | hα₁_pos
    · have hnot_ac : ¬ ((pmfOfProbSimplex hp).toMeasure ≪
          (pmfOfProbSimplex (indepNegation_mem_probSimplex hn hα₁ hp)).toMeasure) := by
        intro hac
        have hν0 : (pmfOfProbSimplex (indepNegation_mem_probSimplex hn hα₁ hp)).toMeasure {i₀} =
            0 := by
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i₀),
            pmfOfProbSimplex_apply, indepNegation_apply, hi₀]
          simp
        have hμ0 := hac hν0
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i₀),
          pmfOfProbSimplex_apply, hi₀, ENNReal.ofReal_one] at hμ0
        exact one_ne_zero hμ0
      rw [InformationTheory.klDiv_of_not_ac hnot_ac]
      exact le_top
    · have hα₂_pos : 0 < α₂ := hα₁_pos.trans_le hle
      have hpos₁ : ∀ i : Fin n, 0 < indepNegation n α₁ bp i := fun i ↦ by
        rw [indepNegation_apply]
        exact indepNegator_pos_of_mem_Ioc hn ⟨hα₁_pos, hα₁.2⟩ (le_one_of_mem_probSimplex hp i)
      have hpos₂ : ∀ i : Fin n, 0 < indepNegation n α₂ bp i := fun i ↦ by
        rw [indepNegation_apply]
        exact indepNegator_pos_of_mem_Ioc hn ⟨hα₂_pos, hα₂.2⟩ (le_one_of_mem_probSimplex hp i)
      rw [klDiv_pmfOfProbSimplex_eq_ofReal_log_two_mul_klDivBase2 hp
          (indepNegation_mem_probSimplex hn hα₂ hp) hpos₂,
        klDiv_pmfOfProbSimplex_eq_ofReal_log_two_mul_klDivBase2 hp
          (indepNegation_mem_probSimplex hn hα₁ hp) hpos₁]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by norm_num)))
      rw [klDivBase2_def, klDivBase2_def,
        Finset.sum_eq_single i₀
          (fun j _ hj ↦ by simp [eq_pi_single_of_coord_eq_one hp hi₀ j hj])
          (fun h ↦ absurd (Finset.mem_univ i₀) h),
        Finset.sum_eq_single i₀
          (fun j _ hj ↦ by simp [eq_pi_single_of_coord_eq_one hp hi₀ j hj])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      simp only [hi₀, one_mul, indepNegation_apply, sub_self, zero_div, mul_zero, add_zero]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      refine Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (div_pos zero_lt_one (mul_pos hα₂_pos (one_div_pos.mpr hn_pos))) ?_
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos hα₁_pos (one_div_pos.mpr hn_pos))
        (mul_le_mul_of_nonneg_right hle (one_div_nonneg.mpr hn_pos.le))
  · push Not at hdirac
    have hbp : ∀ i : Fin n, bp i < 1 :=
      fun i ↦ lt_of_le_of_ne (le_one_of_mem_probSimplex hp i) (hdirac i)
    have hpos₁ : ∀ i : Fin n, 0 < indepNegation n α₁ bp i := fun i ↦ by
      rw [indepNegation_apply]; exact indepNegator_pos_of_lt_one hn hα₁ (hbp i)
    have hpos₂ : ∀ i : Fin n, 0 < indepNegation n α₂ bp i := fun i ↦ by
      rw [indepNegation_apply]; exact indepNegator_pos_of_lt_one hn hα₂ (hbp i)
    rw [klDiv_pmfOfProbSimplex_eq_ofReal_log_two_mul_klDivBase2 hp
        (indepNegation_mem_probSimplex hn hα₂ hp) hpos₂,
      klDiv_pmfOfProbSimplex_eq_ofReal_log_two_mul_klDivBase2 hp
        (indepNegation_mem_probSimplex hn hα₁ hp) hpos₁]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (antitoneOn_klDivBase2_indepNegation hn hp hbp hα₁ hα₂ hle) (Real.log_nonneg (by norm_num)))

/-- Unconditional Yager KL-divergence maximality across the entire probability simplex:
for all $n \ge 2$, $\mathbf{p} \in \mathcal{P}_n$ (including Dirac vertices), and
$\alpha \in [0, 1]$, we have
$D(\mathbf{p} \Vert \mathcal{N}_\alpha(\mathbf{p})) \le
D(\mathbf{p} \Vert \mathcal{N}_Y(\mathbf{p}))$.
-/
theorem klDiv_indepNegation_le_yagerNegation {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    InformationTheory.klDiv (pmfOfProbSimplex hp).toMeasure
        (pmfOfProbSimplex (indepNegation_mem_probSimplex hn hα hp)).toMeasure ≤
      InformationTheory.klDiv (pmfOfProbSimplex hp).toMeasure
        (pmfOfProbSimplex (yagerNegation_mem_probSimplex hn hp)).toMeasure := by
  have hant := klDiv_indepNegation_antitone hn hp ⟨le_rfl, zero_le_one⟩ hα hα.1
  have hy_eq : pmfOfProbSimplex (indepNegation_mem_probSimplex hn
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) hp) =
      pmfOfProbSimplex (yagerNegation_mem_probSimplex hn hp) := by
    ext i; simp [pmfOfProbSimplex_apply]
  rwa [hy_eq] at hant

/-- Strict $[0, \infty]$-valued maximality of Yager's negation for $\alpha \in (0, 1]$ whenever
$\mathbf{p} \ne \mathbf{u}_n$. -/
theorem klDiv_indepNegation_lt_yagerNegation_of_ne {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) (hne : bp ≠ uniformDist n) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    InformationTheory.klDiv (pmfOfProbSimplex hp).toMeasure
        (pmfOfProbSimplex (indepNegation_mem_probSimplex hn ⟨hα.1.le, hα.2⟩ hp)).toMeasure <
      InformationTheory.klDiv (pmfOfProbSimplex hp).toMeasure
        (pmfOfProbSimplex (yagerNegation_mem_probSimplex hn hp)).toMeasure := by
  have hα_pos : ∀ i : Fin n, 0 < indepNegation n α bp i := fun i ↦ by
    rw [indepNegation_apply]
    exact indepNegator_pos_of_mem_Ioc hn hα (le_one_of_mem_probSimplex hp i)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hdirac : ∃ i₀ : Fin n, bp i₀ = 1
  · obtain ⟨i₀, hi₀⟩ := hdirac
    have hnot_ac : ¬ ((pmfOfProbSimplex hp).toMeasure ≪
        (pmfOfProbSimplex (yagerNegation_mem_probSimplex hn hp)).toMeasure) := by
      intro hac
      have hν0 : (pmfOfProbSimplex (yagerNegation_mem_probSimplex hn hp)).toMeasure {i₀} = 0 := by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i₀),
          pmfOfProbSimplex_apply, yagerNegation_apply, hi₀]
        simp
      have hμ0 := hac hν0
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i₀),
        pmfOfProbSimplex_apply, hi₀, ENNReal.ofReal_one] at hμ0
      exact one_ne_zero hμ0
    rw [InformationTheory.klDiv_of_not_ac hnot_ac,
      klDiv_pmfOfProbSimplex_eq_ofReal_log_two_mul_klDivBase2 hp
        (indepNegation_mem_probSimplex hn ⟨hα.1.le, hα.2⟩ hp) hα_pos]
    exact ENNReal.ofReal_lt_top
  · push Not at hdirac
    have hbp : ∀ i : Fin n, bp i < 1 :=
      fun i ↦ lt_of_le_of_ne (le_one_of_mem_probSimplex hp i) (hdirac i)
    have hy_pos : ∀ i : Fin n, 0 < yagerNegation n bp i := fun i ↦ by
      rw [yagerNegation_apply]; exact yagerNegator_pos_of_lt_one hn (hbp i)
    have hlt := klDivBase2_indepNegation_lt_yagerNegation_of_ne hn hp hbp hne hα
    have hα_nn := klDivBase2_nonneg_of_pos hp
      (indepNegation_mem_probSimplex hn ⟨hα.1.le, hα.2⟩ hp) hα_pos
    rw [klDiv_pmfOfProbSimplex_eq_ofReal_log_two_mul_klDivBase2 hp
        (indepNegation_mem_probSimplex hn ⟨hα.1.le, hα.2⟩ hp) hα_pos,
      klDiv_pmfOfProbSimplex_eq_ofReal_log_two_mul_klDivBase2 hp
        (yagerNegation_mem_probSimplex hn hp) hy_pos]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hlog2_pos (hα_nn.trans_lt hlt))).mpr
      (mul_lt_mul_of_pos_left hlt hlog2_pos)

/-- Unconditional $[0, \infty]$-valued KL-divergence maximality of Yager's negation across all
$n$-ary negators ($n \ge 3$) on the entire probability simplex: for every
$\mathbf{p} \in \mathcal{P}_n$ and `hN : IsNegator n N`,
$D(\mathbf{p} \Vert N(\mathbf{p})) \le D(\mathbf{p} \Vert \mathcal{N}_Y(\mathbf{p}))$. -/
theorem klDiv_isNegator_le_yagerNegation {n : ℕ} (hn : 3 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) {N : ℝ → ℝ} (hN : IsNegator n N) :
    InformationTheory.klDiv (pmfOfProbSimplex hp).toMeasure
        (pmfOfProbSimplex (hN.isProbNegation.1 hp)).toMeasure ≤
      InformationTheory.klDiv (pmfOfProbSimplex hp).toMeasure
        (pmfOfProbSimplex (yagerNegation_mem_probSimplex (by omega) hp)).toMeasure := by
  obtain ⟨α, hα, hEq⟩ := (isNegator_iff_exists_indepNegator hn N).mp hN
  have hpmf : pmfOfProbSimplex (hN.isProbNegation.1 hp) =
      pmfOfProbSimplex (indepNegation_mem_probSimplex (by omega) hα hp) := by
    ext i
    simp [pmfOfProbSimplex_apply, hEq (bp i) (mem_Icc_of_mem_probSimplex hp i)]
  rw [hpmf]
  exact klDiv_indepNegation_le_yagerNegation (by omega) hp hα

end UnconditionalKLMaximality

/-! ### 6. Non-vacuity and concrete benchmark witnesses -/

section Witnesses

/-- Concrete interior witness on `Fin 2` at $\mathbf{p} = (2/3, 1/3)$: Pearson $\chi^2$-divergence
equals $1/9 > 0$, $f'(1) < 0$, and $D(\mathbf{p} \Vert \mathcal{N}_{1/2}(\mathbf{p})) <
D(\mathbf{p} \Vert \mathcal{N}_Y(\mathbf{p}))$. -/
theorem klDivBase2_fin2_witness :
    let bp : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    bp ∈ ProbSimplex 2 ∧
      chiSqDivReal bp (uniformDist 2) = 1 / 9 ∧
      deriv (fun t ↦ klDivBase2 bp (indepNegation 2 t bp)) 1 < 0 ∧
      klDivBase2 bp (indepNegation 2 (1 / 2) bp) < klDivBase2 bp (yagerNegation 2 bp) := by
  dsimp only
  let bp : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  have hp : bp ∈ ProbSimplex 2 := mem_probSimplex_iff_nonneg_sum_eq_one.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [bp], by simp [bp, Fin.sum_univ_two]; norm_num⟩
  have hbp : ∀ i : Fin 2, bp i < 1 := fun i ↦ by fin_cases i <;> norm_num [bp]
  have hne : bp ≠ uniformDist 2 := fun h ↦ by
    have h0 := congr_fun h 0
    simp only [bp, Matrix.cons_val_zero, uniformDist_apply, Nat.cast_ofNat] at h0
    norm_num at h0
  refine ⟨hp, ?_,
    deriv_klDivBase2_indepNegation_one_neg_of_ne (by decide) hp hbp hne,
    klDivBase2_indepNegation_lt_yagerNegation_of_ne (by decide) hp hbp hne
      ⟨by norm_num, by norm_num⟩⟩
  rw [chiSqDivReal_uniformDist (by decide) bp]
  simp only [bp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  norm_num

/-- Concrete Dirac-vertex witness on `Fin 2` at $\mathbf{p} = (1, 0)$: Yager's negation assigns
zero mass to outcome $0$, yielding $D(\mathbf{p} \Vert \mathcal{N}_Y(\mathbf{p})) = \infty$ while
$D(\mathbf{p} \Vert \mathcal{N}_{1/2}(\mathbf{p})) < \infty$. -/
theorem klDiv_dirac_fin2_witness :
    let bp : Fin 2 → ℝ := ![1, 0]
    ∃ hp : bp ∈ ProbSimplex 2,
      InformationTheory.klDiv (pmfOfProbSimplex hp).toMeasure
        (pmfOfProbSimplex (indepNegation_mem_probSimplex (by decide)
          (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1) hp)).toMeasure <
      InformationTheory.klDiv (pmfOfProbSimplex hp).toMeasure
        (pmfOfProbSimplex (yagerNegation_mem_probSimplex (by decide) hp)).toMeasure := by
  dsimp only
  let bp : Fin 2 → ℝ := ![1, 0]
  have hp : bp ∈ ProbSimplex 2 := mem_probSimplex_iff_nonneg_sum_eq_one.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [bp], by simp [bp, Fin.sum_univ_two]⟩
  have hne : bp ≠ uniformDist 2 := fun h ↦ by
    have h0 := congr_fun h 0
    simp only [bp, Matrix.cons_val_zero, uniformDist_apply, Nat.cast_ofNat] at h0
    norm_num at h0
  exact ⟨hp, klDiv_indepNegation_lt_yagerNegation_of_ne (by decide) hp hne
    ⟨by norm_num, by norm_num⟩⟩

end Witnesses

end Papers.arxiv_2608_00594
end
