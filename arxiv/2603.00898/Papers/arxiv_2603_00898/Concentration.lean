module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "High
   Probability Work Efficient Parallel Algorithms", arXiv:2603.00898,
   https://arxiv.org/abs/2603.00898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.BoundedDifferences
public import CslibFrontier.Probability.Chernoff
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Concentration Bounds (Section 2.2)

This module formalizes all concentration inequalities from Section 2.2 of Hutton and Melrod,
*High Probability Work Efficient Parallel Algorithms* (`arXiv:2603.00898`, `main.tex:251-345`):

* **Theorem 2.1 (`thm:chernoff`)**: Multiplicative Chernoff bounds for independent
  `{0, 1}`-valued (and `[0, 1]`-valued) random variables, recalling
  `CslibFrontier.Probability.Chernoff` and providing general measure-theoretic and binomial forms.
* **Theorem 2.2 (`thm:geom-concentration`)**: Upper-tail concentration for sums of independent
  shifted geometric random variables `G_i ~ Ge(p)` supported on `{1, 2, ...}`, together with
  the matching binomial lower-tail bound used in the placement analysis.
* **Theorem 2.3 (`thm:weighted-geom`)**: Bernstein-type upper-tail concentration for weighted
  sums of independent `Ge(1/2)` (and `Ge(1/2)`-dominated) random variables.
* **Definition & Theorem 2.4 (`thm:mobd`)**: Lipschitz / bounded-differences property and
  McDiarmid's inequality, recalling `CslibFrontier.Probability.BoundedDifferences`.

## Main definitions

* `Papers.arxiv_2603_00898.shiftedGeometricMeasure`: `Ge(p)` supported on `{1, 2, ...}` with
  mean `1 / p`.
* `Papers.arxiv_2603_00898.HasLipschitzProperty`: coordinatewise bounded-differences property
  (`Cslib.Probability.HasBoundedDifferences`).

## Main results

* `Papers.arxiv_2603_00898.chernoff_upper_tail_pmf`, `chernoff_lower_tail_pmf`,
  `chernoff_upper_tail`, `chernoff_lower_tail`, `binomial_upper_tail`, `binomial_lower_tail`
  (`thm:chernoff`, `main.tex:258-263`).
* `Papers.arxiv_2603_00898.sum_shiftedGeometric_tail`
  (`thm:geom-concentration`, `main.tex:268-275`).
* `Papers.arxiv_2603_00898.weighted_shiftedGeometric_tail`, `weighted_subgeom_tail`
  (`thm:weighted-geom`, `main.tex:292-306`).
* `Papers.arxiv_2603_00898.mcdiarmid_bounded_differences`
  (`thm:mobd`, `main.tex:341-344`).
-/

public section

namespace Papers.arxiv_2603_00898

open MeasureTheory ProbabilityTheory
open scoped unitInterval BigOperators ENNReal

/-! ### Helper Lemmas for Finite Sums & Independence -/

private theorem integrable_exp_mul_sum₀ {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P)
    {s : Finset ι} {t : ℝ}
    (h_int : ∀ i ∈ s, Integrable (fun ω => Real.exp (t * X i ω)) P) :
    Integrable (fun ω => Real.exp (t * (∑ i ∈ s, X i) ω)) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_apply, Finset.sum_empty, mul_zero, Real.exp_zero]
    exact integrable_const _
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, Integrable (fun ω => Real.exp (t * X j ω)) P :=
      fun j hj => h_int j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi]
    exact IndepFun.integrable_exp_mul_add
      (h_indep.indepFun_finsetSum_of_notMem₀ h_meas hi).symm
      (h_int i (Finset.mem_insert_self i s)) (ih hs)

private theorem integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hadd : (fun ω => ∑ j ∈ insert i s, f j ω) = fun ω => f i ω + ∑ j ∈ s, f j ω := by
      funext ω; exact Finset.sum_insert hi
    rw [hadd]
    exact h1.add h2

private theorem integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsum_int : Integrable (fun ω => ∑ j ∈ s, f j ω) P :=
      integrable_sum_finset (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s)) hsum_int,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

/-! ### Theorem 2.1: Multiplicative Chernoff Bounds (`thm:chernoff`, `main.tex:258-263`) -/

/-- **Theorem 2.1 (`thm:chernoff`, upper tail, PMF form)** (`main.tex:258-260`):
for independent `[0, 1]`-valued random variables (in particular `{0, 1}`-valued) on a finite
product PMF with mean `μ`, `Pr[X ≥ (1 + δ) μ] ≤ exp(-δ² μ / (2 + δ))` for every `δ ≥ 0`.
Directly recalls `Cslib.Probability.PMF.pi_sum_ge_one_add_mul`. -/
theorem chernoff_upper_tail_pmf {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {μ δ : ℝ}
    (hμ : ∑ i, ∑ a, (p i a).toReal * score i a ≤ μ) (hδ : 0 ≤ δ) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | (1 + δ) * μ ≤ ∑ i, score i (ω i)}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / (2 + δ))) :=
  Cslib.Probability.PMF.pi_sum_ge_one_add_mul p score hscore hμ hδ

/-- **Theorem 2.1 (`thm:chernoff`, lower tail, PMF form)** (`main.tex:258-262`):
for independent `[0, 1]`-valued random variables on a finite product PMF with mean at least `μ`,
`Pr[X ≤ (1 - δ) μ] ≤ exp(-δ² μ / 2)` for every `δ ∈ [0, 1]`.
Directly recalls `Cslib.Probability.PMF.pi_sum_le_one_sub_mul`. -/
theorem chernoff_lower_tail_pmf {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {μ δ : ℝ}
    (hμ : μ ≤ ∑ i, ∑ a, (p i a).toReal * score i a) (hδ : 0 ≤ δ) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | ∑ i, score i (ω i) ≤ (1 - δ) * μ}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / 2)) :=
  Cslib.Probability.PMF.pi_sum_le_one_sub_mul p score hscore hμ hδ

private theorem exp_mul_le_one_add_mul {s : ℝ} (hs : s ∈ Set.Icc 0 1) (t : ℝ) :
    Real.exp (t * s) ≤ 1 + s * (Real.exp t - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t) (sub_nonneg.mpr hs.2) hs.1
    (sub_add_cancel 1 s)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm s t] at h
  linarith

private theorem mgf_sum_le_of_mem_Icc {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hX_bdd : ∀ i ω, X i ω ∈ Set.Icc 0 1) (t : ℝ) :
    mgf (fun ω => ∑ i, X i ω) P t ≤
      Real.exp ((∑ i, ∫ ω, X i ω ∂P) * (Real.exp t - 1)) := by
  have hsum_eq : (fun ω => ∑ i, X i ω) = ∑ i, X i := by
    funext ω; simp
  have hX_int : ∀ i, Integrable (X i) P := fun i =>
    Integrable.of_bound (hX_meas i).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hX_bdd i ω).1]
      exact (hX_bdd i ω).2)
  have hle : ∀ i, mgf (X i) P t ≤ Real.exp ((∫ ω, X i ω ∂P) * (Real.exp t - 1)) := by
    intro i
    have hexp_meas : Measurable (fun ω => Real.exp (t * X i ω)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp (hX_meas i)
    have hexp_int : Integrable (fun ω => Real.exp (t * X i ω)) P :=
      Integrable.of_bound hexp_meas.aestronglyMeasurable (max 1 (Real.exp t))
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          rcases le_or_gt 0 t with ht | ht
          · exact (Real.exp_le_exp.mpr (by nlinarith [(hX_bdd i ω).2])).trans (le_max_right _ _)
          · exact (Real.exp_le_one_iff.mpr (by nlinarith [(hX_bdd i ω).1])).trans (le_max_left _ _))
    have hlin_int : Integrable (fun ω => 1 + X i ω * (Real.exp t - 1)) P :=
      (integrable_const (1 : ℝ)).add ((hX_int i).mul_const (Real.exp t - 1))
    calc mgf (X i) P t
        = ∫ ω, Real.exp (t * X i ω) ∂P := rfl
      _ ≤ ∫ ω, (1 + X i ω * (Real.exp t - 1)) ∂P :=
          integral_mono hexp_int hlin_int fun ω => exp_mul_le_one_add_mul (hX_bdd i ω) t
      _ = 1 + (∫ ω, X i ω ∂P) * (Real.exp t - 1) := by
          rw [integral_add (integrable_const 1) ((hX_int i).mul_const _), integral_const,
            Measure.real, measure_univ, ENNReal.toReal_one, one_smul, integral_mul_const]
      _ ≤ Real.exp ((∫ ω, X i ω ∂P) * (Real.exp t - 1)) := by
          linarith [Real.add_one_le_exp ((∫ ω, X i ω ∂P) * (Real.exp t - 1))]
  rw [hsum_eq, hindep.mgf_sum hX_meas Finset.univ, Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) (fun i _ => hle i)

private theorem integrable_exp_mul_sum_Icc {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_bdd : ∀ i ω, X i ω ∈ Set.Icc 0 1) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * ∑ i, X i ω)) P := by
  have hmeas : Measurable (fun ω => ∑ i, X i ω) :=
    Finset.measurable_sum Finset.univ fun i _ => hX_meas i
  refine Integrable.of_bound
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
      hmeas).aestronglyMeasurable
    (Real.exp (|t| * Fintype.card ι)) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have hsum_nonneg : 0 ≤ ∑ i, X i ω := Finset.sum_nonneg fun i _ => (hX_bdd i ω).1
  have hsum_le : ∑ i, X i ω ≤ Fintype.card ι := by
    calc ∑ i, X i ω ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hX_bdd i ω).2
      _ = Fintype.card ι := by simp
  calc t * ∑ i, X i ω ≤ |t| * ∑ i, X i ω := mul_le_mul_of_nonneg_right (le_abs_self t) hsum_nonneg
    _ ≤ |t| * Fintype.card ι := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg t)

/-- **Theorem 2.1 (`thm:chernoff`, upper tail, measure-theoretic form)** (`main.tex:258-260`):
for independent random variables `X i` valued in `[0, 1]` (in particular `{0, 1}`) with mean
sum at most `μ`, `P.real {ω | (1 + δ) * μ ≤ ∑ i, X i ω} ≤ exp(-δ² μ / (2 + δ))`
for every `δ ≥ 0`. -/
theorem chernoff_upper_tail {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hX_bdd : ∀ i ω, X i ω ∈ Set.Icc 0 1) {μ δ : ℝ}
    (hμ : ∑ i, ∫ ω, X i ω ∂P ≤ μ) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * μ ≤ ∑ i, X i ω} ≤ Real.exp (-(δ ^ 2 * μ / (2 + δ))) := by
  have hmean_nonneg : 0 ≤ ∑ i, ∫ ω, X i ω ∂P :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => (hX_bdd i ω).1
  have hμ0 : 0 ≤ μ := hmean_nonneg.trans hμ
  have hpos : 0 < 1 + δ := by linarith
  let t := Real.log (1 + δ)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have hmarkov := measure_ge_le_exp_mul_mgf (μ := P) ((1 + δ) * μ) ht
    (integrable_exp_mul_sum_Icc hX_meas hX_bdd t)
  have hmgf := mgf_sum_le_of_mem_Icc hX_meas hindep hX_bdd t
  have hstep : P.real {ω | (1 + δ) * μ ≤ ∑ i, X i ω} ≤
      Real.exp (μ * (δ - (1 + δ) * Real.log (1 + δ))) := by
    calc P.real {ω | (1 + δ) * μ ≤ ∑ i, X i ω}
        ≤ Real.exp (-t * ((1 + δ) * μ)) * mgf (fun ω => ∑ i, X i ω) P t := hmarkov
      _ ≤ Real.exp (-t * ((1 + δ) * μ)) *
            Real.exp ((∑ i, ∫ ω, X i ω ∂P) * (Real.exp t - 1)) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = Real.exp (-t * ((1 + δ) * μ) + (∑ i, ∫ ω, X i ω ∂P) * δ) := by
          rw [← Real.exp_add, Real.exp_log hpos, add_sub_cancel_left]
      _ ≤ Real.exp (μ * (δ - (1 + δ) * Real.log (1 + δ))) := by
          refine Real.exp_le_exp.mpr ?_
          have : (∑ i, ∫ ω, X i ω ∂P) * δ ≤ μ * δ := mul_le_mul_of_nonneg_right hμ hδ
          dsimp only [t]; linarith
  refine hstep.trans (Real.exp_le_exp.mpr ?_)
  calc μ * (δ - (1 + δ) * Real.log (1 + δ))
      ≤ μ * (δ - (1 + δ) * (2 * δ / (δ + 2))) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left
          (mul_le_mul_of_nonneg_left (Real.le_log_one_add_of_nonneg hδ) (by linarith)) δ) hμ0
    _ = -(δ ^ 2 * μ / (2 + δ)) := by
        have : (0 : ℝ) < 2 + δ := by linarith
        field_simp; ring

/-- **Theorem 2.1 (`thm:chernoff`, lower tail, measure-theoretic form)** (`main.tex:258-262`):
for independent random variables `X i` valued in `[0, 1]` with mean sum at least `μ`,
`P.real {ω | ∑ i, X i ω ≤ (1 - δ) * μ} ≤ exp(-δ² μ / 2)` for every `δ ≥ 0`. -/
theorem chernoff_lower_tail {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hX_bdd : ∀ i ω, X i ω ∈ Set.Icc 0 1) {μ δ : ℝ}
    (hμ : μ ≤ ∑ i, ∫ ω, X i ω ∂P) (hδ : 0 ≤ δ) :
    P.real {ω | ∑ i, X i ω ≤ (1 - δ) * μ} ≤ Real.exp (-(δ ^ 2 * μ / 2)) := by
  rcases lt_or_ge μ 0 with hμ0 | hμ0
  · exact (measureReal_le_one (μ := P)).trans
      (Real.one_le_exp (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hμ0.le) zero_le_two)))
  have ht : -δ ≤ 0 := neg_nonpos.mpr hδ
  have hmarkov := measure_le_le_exp_mul_mgf (μ := P) ((1 - δ) * μ) ht
    (integrable_exp_mul_sum_Icc hX_meas hX_bdd (-δ))
  have hmgf := mgf_sum_le_of_mem_Icc hX_meas hindep hX_bdd (-δ)
  have hexp : Real.exp (-δ) - 1 ≤ 0 := sub_nonpos.2 (Real.exp_le_one_iff.2 (by linarith))
  calc P.real {ω | ∑ i, X i ω ≤ (1 - δ) * μ}
      ≤ Real.exp (-(-δ) * ((1 - δ) * μ)) * mgf (fun ω => ∑ i, X i ω) P (-δ) := hmarkov
    _ ≤ Real.exp (-(-δ) * ((1 - δ) * μ)) *
          Real.exp ((∑ i, ∫ ω, X i ω ∂P) * (Real.exp (-δ) - 1)) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-(-δ) * ((1 - δ) * μ) + (∑ i, ∫ ω, X i ω ∂P) * (Real.exp (-δ) - 1)) := by
        rw [← Real.exp_add]
    _ ≤ Real.exp (-(δ ^ 2 * μ / 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : (∑ i, ∫ ω, X i ω ∂P) * (Real.exp (-δ) - 1) ≤ μ * (Real.exp (-δ) - 1) :=
          mul_le_mul_of_nonpos_right hμ hexp
        have h2 := Real.exp_neg_le_one_sub_add_sq_div_two hδ
        have h3 : μ * (Real.exp (-δ) - 1) ≤ μ * (1 - δ + δ ^ 2 / 2 - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hμ0
        linarith

/-- Exact moment generating function of Mathlib's `ProbabilityTheory.binomial n p`. -/
theorem mgf_binomial (n : ℕ) (p : I) (t : ℝ) :
    mgf (fun k : ℕ => (k : ℝ)) (ProbabilityTheory.binomial n p) t =
      ((1 - (p : ℝ)) + (p : ℝ) * Real.exp t) ^ n := by
  rw [mgf, integral_binomial]
  have hbin := add_pow ((p : ℝ) * Real.exp t) (1 - (p : ℝ)) n
  rw [add_comm ((p : ℝ) * Real.exp t) (1 - (p : ℝ))] at hbin
  rw [hbin]
  have hIic : Finset.Iic n = Finset.range (n + 1) := by ext k; simp
  rw [hIic]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, mul_pow, ← Real.exp_nat_mul]
  have : (k : ℝ) * t = t * (k : ℝ) := mul_comm _ _
  rw [this]
  ring

/-- Upper-tail Chernoff bound directly for `ProbabilityTheory.binomial n p`. -/
theorem binomial_upper_tail (n : ℕ) (p : I) {δ : ℝ} (hδ : 0 ≤ δ) :
    (ProbabilityTheory.binomial n p).real {k : ℕ | (1 + δ) * (n * (p : ℝ)) ≤ (k : ℝ)} ≤
      Real.exp (-(δ ^ 2 * (n * (p : ℝ)) / (2 + δ))) := by
  have hμ0 : 0 ≤ (n : ℝ) * (p : ℝ) := mul_nonneg (Nat.cast_nonneg n) p.2.1
  have hpos : 0 < 1 + δ := by linarith
  let t := Real.log (1 + δ)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have hmarkov := measure_ge_le_exp_mul_mgf (μ := ProbabilityTheory.binomial n p)
    (X := fun k : ℕ => (k : ℝ)) ((1 + δ) * (n * (p : ℝ))) ht (integrable_binomial _)
  rw [mgf_binomial] at hmarkov
  have hbase : 1 - (p : ℝ) + (p : ℝ) * Real.exp t ≤ Real.exp ((p : ℝ) * δ) := by
    rw [Real.exp_log hpos]
    have : 1 - (p : ℝ) + (p : ℝ) * (1 + δ) = 1 + (p : ℝ) * δ := by ring
    rw [this]
    linarith [Real.add_one_le_exp ((p : ℝ) * δ)]
  have hbase_nonneg : 0 ≤ 1 - (p : ℝ) + (p : ℝ) * Real.exp t :=
    add_nonneg (sub_nonneg.mpr p.2.2) (mul_nonneg p.2.1 (Real.exp_pos _).le)
  have hpow : (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ n ≤ Real.exp ((n : ℝ) * (p : ℝ) * δ) := by
    calc (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ n
        ≤ (Real.exp ((p : ℝ) * δ)) ^ n := pow_le_pow_left₀ hbase_nonneg hbase n
      _ = Real.exp ((n : ℝ) * (p : ℝ) * δ) := by rw [← Real.exp_nat_mul]; ring_nf
  have hstep : (ProbabilityTheory.binomial n p).real
      {k : ℕ | (1 + δ) * (n * (p : ℝ)) ≤ (k : ℝ)} ≤
      Real.exp (((n : ℝ) * (p : ℝ)) * (δ - (1 + δ) * Real.log (1 + δ))) := by
    calc _ ≤ Real.exp (-t * ((1 + δ) * (n * (p : ℝ)))) *
              (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ n := hmarkov
      _ ≤ Real.exp (-t * ((1 + δ) * (n * (p : ℝ)))) * Real.exp ((n : ℝ) * (p : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (((n : ℝ) * (p : ℝ)) * (δ - (1 + δ) * Real.log (1 + δ))) := by
          rw [← Real.exp_add]; congr 1; dsimp only [t]; ring
  refine hstep.trans (Real.exp_le_exp.mpr ?_)
  calc ((n : ℝ) * (p : ℝ)) * (δ - (1 + δ) * Real.log (1 + δ))
      ≤ ((n : ℝ) * (p : ℝ)) * (δ - (1 + δ) * (2 * δ / (δ + 2))) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left
          (mul_le_mul_of_nonneg_left (Real.le_log_one_add_of_nonneg hδ) (by linarith)) δ) hμ0
    _ = -(δ ^ 2 * ((n : ℝ) * (p : ℝ)) / (2 + δ)) := by
        have : (0 : ℝ) < 2 + δ := by linarith
        field_simp; ring

/-- Lower-tail Chernoff bound directly for `ProbabilityTheory.binomial n p`. -/
theorem binomial_lower_tail (n : ℕ) (p : I) {δ : ℝ} (hδ : 0 ≤ δ) :
    (ProbabilityTheory.binomial n p).real {k : ℕ | (k : ℝ) ≤ (1 - δ) * (n * (p : ℝ))} ≤
      Real.exp (-(δ ^ 2 * (n * (p : ℝ)) / 2)) := by
  have ht : -δ ≤ 0 := neg_nonpos.mpr hδ
  have hmarkov := measure_le_le_exp_mul_mgf (μ := ProbabilityTheory.binomial n p)
    (X := fun k : ℕ => (k : ℝ)) ((1 - δ) * (n * (p : ℝ))) ht (integrable_binomial _)
  rw [mgf_binomial] at hmarkov
  have hbase : 1 - (p : ℝ) + (p : ℝ) * Real.exp (-δ) ≤
      Real.exp ((p : ℝ) * (Real.exp (-δ) - 1)) := by
    have : 1 - (p : ℝ) + (p : ℝ) * Real.exp (-δ) = 1 + (p : ℝ) * (Real.exp (-δ) - 1) := by ring
    rw [this]
    linarith [Real.add_one_le_exp ((p : ℝ) * (Real.exp (-δ) - 1))]
  have hbase_nonneg : 0 ≤ 1 - (p : ℝ) + (p : ℝ) * Real.exp (-δ) :=
    add_nonneg (sub_nonneg.mpr p.2.2) (mul_nonneg p.2.1 (Real.exp_pos _).le)
  have hpow : (1 - (p : ℝ) + (p : ℝ) * Real.exp (-δ)) ^ n ≤
      Real.exp ((n : ℝ) * (p : ℝ) * (Real.exp (-δ) - 1)) := by
    calc (1 - (p : ℝ) + (p : ℝ) * Real.exp (-δ)) ^ n
        ≤ (Real.exp ((p : ℝ) * (Real.exp (-δ) - 1))) ^ n :=
          pow_le_pow_left₀ hbase_nonneg hbase n
      _ = Real.exp ((n : ℝ) * (p : ℝ) * (Real.exp (-δ) - 1)) := by
          rw [← Real.exp_nat_mul]; ring_nf
  calc _ ≤ Real.exp (-(-δ) * ((1 - δ) * (n * (p : ℝ)))) *
            (1 - (p : ℝ) + (p : ℝ) * Real.exp (-δ)) ^ n := hmarkov
    _ ≤ Real.exp (-(-δ) * ((1 - δ) * (n * (p : ℝ)))) *
          Real.exp ((n : ℝ) * (p : ℝ) * (Real.exp (-δ) - 1)) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (-(-δ) * ((1 - δ) * (n * (p : ℝ))) +
          (n : ℝ) * (p : ℝ) * (Real.exp (-δ) - 1)) := by rw [← Real.exp_add]
    _ ≤ Real.exp (-(δ ^ 2 * (n * (p : ℝ)) / 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hμ0 : 0 ≤ (n : ℝ) * (p : ℝ) := mul_nonneg (Nat.cast_nonneg n) p.2.1
        have h2 := Real.exp_neg_le_one_sub_add_sq_div_two hδ
        have h3 : (n : ℝ) * (p : ℝ) * (Real.exp (-δ) - 1) ≤
            (n : ℝ) * (p : ℝ) * (1 - δ + δ ^ 2 / 2 - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hμ0
        linarith

/-! ### Shifted Geometric Distribution `Ge(p)` on `{1, 2, ...}` and Theorem 2.2 -/

/-- Shifted geometric distribution `Ge(p)` supported on `{1, 2, ...}` with
`Pr[G = k] = (1 - p)^(k - 1) p` and mean `1 / p`, matching Section 2.2 (`main.tex:268-311`). -/
noncomputable def shiftedGeometricMeasure (p : I) : Measure ℕ :=
  (ProbabilityTheory.geometricMeasure p).map (· + 1)

instance isProbabilityMeasure_shiftedGeometricMeasure (p : I) :
    IsProbabilityMeasure (shiftedGeometricMeasure p) :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr inferInstance

/-- Exact survival probability `(shiftedGeometricMeasure p).real {j | k + 1 ≤ j} = (1 - p)^k`
for `p > 0`. -/
theorem shiftedGeometricMeasure_tail_eq {p : I} (hp : 0 < (p : ℝ)) (k : ℕ) :
    (shiftedGeometricMeasure p).real {j : ℕ | k + 1 ≤ j} = (1 - (p : ℝ)) ^ k := by
  have hp_ne : p ≠ 0 := by
    intro h
    rw [h] at hp
    exact lt_irrefl 0 hp
  have hmap : (shiftedGeometricMeasure p).real {j : ℕ | k + 1 ≤ j} =
      (ProbabilityTheory.geometricMeasure p).real {j : ℕ | k ≤ j} := by
    rw [Measure.real, Measure.real, shiftedGeometricMeasure,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    congr 2
    ext j
    simp
  rw [hmap, TauCeti.Probability.geometricMeasure_real_Ici hp_ne k]

/-- The mean of a `Ge(p)` random variable on `{1, 2, ...}` is `1 / p` (`main.tex:278`). -/
theorem integral_cast_shiftedGeometricMeasure {p : I} (hp : p ≠ 0) :
    ∫ k, (k : ℝ) ∂shiftedGeometricMeasure p = (p : ℝ)⁻¹ := by
  have hp_pos : (0 : ℝ) < p := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hmap : ∫ k, (k : ℝ) ∂shiftedGeometricMeasure p =
      ∫ k, ((k : ℝ) + 1) ∂ProbabilityTheory.geometricMeasure p := by
    rw [shiftedGeometricMeasure, integral_map (Measurable.of_discrete).aemeasurable
      (Measurable.of_discrete).aestronglyMeasurable]
    simp
  rw [hmap, integral_add TauCeti.Probability.integrable_cast_geometricMeasure (integrable_const 1)]
  have hint : ∫ k, (k : ℝ) ∂ProbabilityTheory.geometricMeasure p = (1 - (p : ℝ)) / (p : ℝ) := by
    have h1 := TauCeti.Probability.integral_id_map_cast_geometricMeasure (p := p)
    have h2 := integral_map (μ := ProbabilityTheory.geometricMeasure p)
      (φ := (Nat.cast : ℕ → ℝ)) (f := id)
      (Measurable.of_discrete).aemeasurable aestronglyMeasurable_id
    simpa only [id_eq] using h2.symm.trans h1
  rw [hint, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  field_simp
  ring

/-- Exponential integrability criterion for `Ge(p)` on `{1, 2, ...}`. -/
theorem integrable_exp_mul_cast_shiftedGeometricMeasure {p : I} (hp : p ≠ 0) {t : ℝ}
    (ht : (1 - (p : ℝ)) * Real.exp t < 1) :
    Integrable (fun k : ℕ => Real.exp (t * (k : ℝ))) (shiftedGeometricMeasure p) := by
  have h0 : Integrable (fun k : ℕ => Real.exp (t * (k : ℝ)))
      (ProbabilityTheory.geometricMeasure p) := by
    have hiff := (TauCeti.Probability.integrable_exp_mul_id_map_cast_geometricMeasure_iff
      hp t).mpr ht
    exact (integrable_map_measure
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (Measurable.of_discrete).aemeasurable).mp hiff
  rw [shiftedGeometricMeasure, integrable_map_measure
    (Measurable.of_discrete).aestronglyMeasurable (Measurable.of_discrete).aemeasurable]
  have heq : (fun k : ℕ => Real.exp (t * (k : ℝ))) ∘ (· + 1) =
      fun k : ℕ => Real.exp t * Real.exp (t * (k : ℝ)) := by
    funext k
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    rw [mul_add, mul_one, Real.exp_add, mul_comm]
  rw [heq]
  exact h0.const_mul (Real.exp t)

/-- Exact MGF of `Ge(p)` on `{1, 2, ...}`: `p e^t / (1 - (1 - p) e^t)` (`main.tex:310`). -/
theorem mgf_cast_shiftedGeometricMeasure {p : I} (hp : p ≠ 0) {t : ℝ}
    (ht : (1 - (p : ℝ)) * Real.exp t < 1) :
    mgf (fun k : ℕ => (k : ℝ)) (shiftedGeometricMeasure p) t =
      (p : ℝ) * Real.exp t / (1 - (1 - (p : ℝ)) * Real.exp t) := by
  rw [mgf, shiftedGeometricMeasure, integral_map (Measurable.of_discrete).aemeasurable
    (Measurable.of_discrete).aestronglyMeasurable]
  have heq : (fun k : ℕ => Real.exp (t * ((k + 1 : ℕ) : ℝ))) =
      fun k : ℕ => Real.exp t * Real.exp (t * (k : ℝ)) := by
    funext k
    push_cast
    rw [mul_add, mul_one, Real.exp_add, mul_comm]
  rw [heq, integral_const_mul]
  have hmgf0 := TauCeti.Probability.mgf_id_map_cast_geometricMeasure hp ht
  rw [mgf] at hmgf0
  have hmap := integral_map (μ := ProbabilityTheory.geometricMeasure p)
    (φ := (Nat.cast : ℕ → ℝ)) (f := fun x : ℝ => Real.exp (t * x))
    (Measurable.of_discrete).aemeasurable
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hint_eq : ∫ k, Real.exp (t * (k : ℝ)) ∂ProbabilityTheory.geometricMeasure p =
      (p : ℝ) / (1 - (1 - (p : ℝ)) * Real.exp t) := by
    simpa only [id_eq] using hmap.symm.trans hmgf0
  rw [hint_eq]
  ring

/-- Elementary calculus inequality `log λ - (λ - 1) ≤ -(λ - 1)^2 / (2 λ)` for `λ ≥ 1`. -/
private theorem log_sub_sub_one_le {lam : ℝ} (hlam : 1 ≤ lam) :
    Real.log lam - (lam - 1) ≤ -((lam - 1) ^ 2 / (2 * lam)) := by
  have hlam_pos : 0 < lam := by linarith
  suffices h : 0 ≤ (lam - 1 / lam) / 2 - Real.log lam by
    have halg : (lam - 1) - (lam - 1) ^ 2 / (2 * lam) = (lam - 1 / lam) / 2 := by
      field_simp; ring
    linarith
  let g : ℝ → ℝ := fun x => (x - x⁻¹) / 2 - Real.log x
  have hmono : MonotoneOn g (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · refine ((continuousOn_id.sub (continuousOn_inv₀.mono fun x hx =>
        ne_of_gt (lt_of_lt_of_le zero_lt_one hx))).div_const 2).sub
        (Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx))
    · intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (interior_subset hx)
      exact (((differentiableAt_id.sub (differentiableAt_inv hx_pos.ne')).div_const 2).sub
        (Real.differentiableAt_log hx_pos.ne')).differentiableWithinAt
    · intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (interior_subset hx)
      have hderiv : HasDerivAt g ((x - 1) ^ 2 / (2 * x ^ 2)) x := by
        have h1 : HasDerivAt (fun y : ℝ => y - y⁻¹) (1 - (-(x ^ 2)⁻¹)) x :=
          (hasDerivAt_id x).sub (hasDerivAt_inv hx_pos.ne')
        have h2 := (h1.div_const 2).sub (Real.hasDerivAt_log hx_pos.ne')
        convert h2 using 1
        field_simp; ring
      rw [hderiv.deriv]
      positivity
  have hg1 : g 1 = 0 := by simp [g]
  have hmem1 : (1 : ℝ) ∈ Set.Ici (1 : ℝ) := le_rfl
  have hmeml : lam ∈ Set.Ici (1 : ℝ) := hlam
  have hle := hmono hmem1 hmeml hlam
  simpa [g, hg1, one_div] using hle

/-- Core MGF exponent estimate for geometric tail bounds: for `0 < p < 1` and `λ ≥ 1`,
`log λ - (λ / p - 1) * log ((λ - p) / (λ * (1 - p))) ≤ -(λ - 1)^2 / (2 λ)`. -/
private theorem geom_mgf_exponent_le {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam : 1 ≤ lam) :
    Real.log lam - (lam / p - 1) * Real.log ((lam - p) / (lam * (1 - p))) ≤
      -((lam - 1) ^ 2 / (2 * lam)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hlam_pos : 0 < lam := by linarith
  have hlp : 0 < lam - p := by linarith
  set a : ℝ := (lam - p) / (lam * (1 - p))
  have ha_pos : 0 < a := div_pos hlp (mul_pos hlam_pos h1p)
  have hlog_ge : 1 - a⁻¹ ≤ Real.log a := by
    have h1 := Real.add_one_le_exp (a⁻¹ - 1)
    have h2 : a⁻¹ ≤ Real.exp (a⁻¹ - 1) := by linarith
    have h3 : Real.log a⁻¹ ≤ a⁻¹ - 1 := by
      calc Real.log a⁻¹ ≤ Real.log (Real.exp (a⁻¹ - 1)) :=
            Real.log_le_log (inv_pos.mpr ha_pos) h2
        _ = a⁻¹ - 1 := Real.log_exp _
    rw [Real.log_inv] at h3
    linarith
  have h1_sub : 1 - a⁻¹ = p * (lam - 1) / (lam - p) := by
    dsimp only [a]
    field_simp
    ring
  have hcoeff_nonneg : 0 ≤ lam / p - 1 := by
    rw [sub_nonneg, one_le_div hp0]; linarith
  have hmul : lam - 1 ≤ (lam / p - 1) * Real.log a := by
    have hprod : (lam / p - 1) * (p * (lam - 1) / (lam - p)) = lam - 1 := by
      field_simp
    calc lam - 1 = (lam / p - 1) * (p * (lam - 1) / (lam - p)) := hprod.symm
      _ = (lam / p - 1) * (1 - a⁻¹) := by rw [h1_sub]
      _ ≤ (lam / p - 1) * Real.log a := mul_le_mul_of_nonneg_left hlog_ge hcoeff_nonneg
  linarith [log_sub_sub_one_le hlam]

/-- **Mean of a sum of `r` shifted geometric `Ge(p)` random variables**: `E[∑ G_i] = r / p`
(`main.tex:278`). -/
theorem sum_shiftedGeometric_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} {p : I} (hp : p ≠ 0) {G : Fin r → Ω → ℕ}
    (hG_law : ∀ i, HasLaw (G i) (shiftedGeometricMeasure p) P) :
    ∫ ω, ∑ i : Fin r, (G i ω : ℝ) ∂P = (r : ℝ) / (p : ℝ) := by
  have hint_each : ∀ i : Fin r, Integrable (fun ω => (G i ω : ℝ)) P := by
    intro i
    have h1 : Integrable (fun k : ℕ => (k : ℝ)) (shiftedGeometricMeasure p) := by
      rw [shiftedGeometricMeasure, integrable_map_measure
        (Measurable.of_discrete).aestronglyMeasurable (Measurable.of_discrete).aemeasurable]
      have hcomp : (fun k : ℕ => (k : ℝ)) ∘ (· + 1) = fun k : ℕ => (k : ℝ) + 1 := by
        funext k; simp
      rw [hcomp]
      exact TauCeti.Probability.integrable_cast_geometricMeasure.add (integrable_const 1)
    rw [← (hG_law i).map_eq] at h1
    exact (integrable_map_measure (Measurable.of_discrete).aestronglyMeasurable
      (hG_law i).aemeasurable).mp h1
  rw [integral_sum_finset fun i _ => hint_each i]
  have heach : ∀ i : Fin r, ∫ ω, (G i ω : ℝ) ∂P = (p : ℝ)⁻¹ := by
    intro i
    have h1 := integral_map (hG_law i).aemeasurable
      (f := fun k : ℕ => (k : ℝ)) (Measurable.of_discrete).aestronglyMeasurable
    rw [(hG_law i).map_eq] at h1
    rw [← h1, integral_cast_shiftedGeometricMeasure hp]
  simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    div_eq_mul_inv]

/-- **Theorem 2.2 (`thm:geom-concentration`)** (`main.tex:268-275`):
for independent `G_1, ..., G_r ~ Ge(p)` (`p ∈ (0, 1]`), `G = ∑ G_i`, and every `λ ≥ 1`,
`Pr[G ≥ λ * E[G]] ≤ exp(-((λ - 1)^2 / (2 λ)) * r)`. -/
theorem sum_shiftedGeometric_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ} {p : I} (hp : p ≠ 0) {G : Fin r → Ω → ℕ}
    (hindep : iIndepFun G P)
    (hG_law : ∀ i, HasLaw (G i) (shiftedGeometricMeasure p) P)
    {lam : ℝ} (hlam : 1 ≤ lam) :
    P.real {ω | lam * (∫ ω', ∑ i : Fin r, (G i ω' : ℝ) ∂P) ≤ ∑ i : Fin r, (G i ω : ℝ)} ≤
      Real.exp (-((lam - 1) ^ 2 / (2 * lam)) * r) := by
  rw [sum_shiftedGeometric_mean hp hG_law]
  have hp_pos : (0 : ℝ) < p := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  rcases eq_or_lt_of_le p.2.2 with hp1 | hp1
  · -- Degenerate case `p = 1`: each `G i = 1` a.e.
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simp only [Nat.cast_zero, mul_zero, Real.exp_zero]
      exact measureReal_le_one (μ := P)
    rcases eq_or_lt_of_le hlam with rfl | hlam_gt
    · simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, zero_mul,
        Real.exp_zero]
      exact measureReal_le_one (μ := P)
    · have hp_eq : p = 1 := Subtype.ext hp1
      have hae_each : ∀ i : Fin r, ∀ᵐ ω ∂P, G i ω = 1 := by
        intro i
        rw [ae_iff]
        have hpre : {ω | ¬G i ω = 1} = G i ⁻¹' ({1}ᶜ : Set ℕ) := by ext ω; simp
        rw [hpre]
        have hmap := Measure.map_apply_of_aemeasurable (hG_law i).aemeasurable
          (measurableSet_singleton (1 : ℕ)).compl
        have hmap' : P (G i ⁻¹' ({1}ᶜ : Set ℕ)) = (P.map (G i)) ({1}ᶜ : Set ℕ) := hmap.symm
        rw [hmap', (hG_law i).map_eq, shiftedGeometricMeasure, hp_eq,
          TauCeti.Probability.geometricMeasure_one,
          Measure.map_apply Measurable.of_discrete (measurableSet_singleton (1 : ℕ)).compl,
          Measure.dirac_apply' _ (Measurable.of_discrete (measurableSet_singleton (1 : ℕ)).compl)]
        simp
      have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin r, G i ω = 1 := ae_all_iff.mpr hae_each
      have hzero : P {ω | lam * ((r : ℝ) / (p : ℝ)) ≤ ∑ i : Fin r, (G i ω : ℝ)} = 0 := by
        refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hae_all)
        intro hall
        have hsum : ∑ i : Fin r, (G i ω : ℝ) = (r : ℝ) := by simp [hall]
        simp only [Set.mem_ofPred_eq] at hω
        rw [hsum, hp1, div_one] at hω
        have hr_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
        nlinarith
      rw [Measure.real, hzero, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  · -- General case `0 < p < 1`: exact MGF bound at `θ = log ((λ - p) / (λ (1 - p)))`
    have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    have hlam_pos : 0 < lam := by linarith
    have hlp : 0 < lam - (p : ℝ) := by linarith
    let a : ℝ := (lam - (p : ℝ)) / (lam * (1 - (p : ℝ)))
    have ha_ge : 1 ≤ a := by
      dsimp only [a]
      rw [one_le_div (mul_pos hlam_pos h1p)]
      nlinarith
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha_ge
    let θ : ℝ := Real.log a
    have hθ_nonneg : 0 ≤ θ := Real.log_nonneg ha_ge
    have hθ_lt : (1 - (p : ℝ)) * Real.exp θ < 1 := by
      rw [Real.exp_log ha_pos]
      have : (1 - (p : ℝ)) * a = 1 - (p : ℝ) / lam := by dsimp only [a]; field_simp
      rw [this]
      have : 0 < (p : ℝ) / lam := div_pos hp_pos hlam_pos
      linarith
    let X : Fin r → Ω → ℝ := fun i ω => (G i ω : ℝ)
    have hindepX : iIndepFun X P :=
      hindep.comp (fun _ => (Nat.cast : ℕ → ℝ)) (fun _ => Measurable.of_discrete)
    have hX_aemeas : ∀ i, AEMeasurable (X i) P := fun i =>
      (Measurable.of_discrete).comp_aemeasurable (hG_law i).aemeasurable
    have hX_int : ∀ i, Integrable (fun ω => Real.exp (θ * X i ω)) P := by
      intro i
      have h1 := integrable_exp_mul_cast_shiftedGeometricMeasure hp hθ_lt
      rw [← (hG_law i).map_eq] at h1
      exact (integrable_map_measure (Measurable.of_discrete).aestronglyMeasurable
        (hG_law i).aemeasurable).mp h1
    have hsum_int : Integrable (fun ω => Real.exp (θ * ∑ i : Fin r, X i ω)) P := by
      have hfun : (fun ω => Real.exp (θ * ∑ i : Fin r, X i ω)) =
          fun ω => Real.exp (θ * (∑ i ∈ Finset.univ, X i) ω) := by
        funext ω; simp
      rw [hfun]
      exact integrable_exp_mul_sum₀ hindepX hX_aemeas fun i _ => hX_int i
    have hmarkov := measure_ge_le_exp_mul_mgf (lam * ((r : ℝ) / (p : ℝ))) hθ_nonneg hsum_int
    have hmgf_sum : mgf (fun ω => ∑ i : Fin r, X i ω) P θ =
        ((lam - (p : ℝ)) / (1 - (p : ℝ))) ^ r := by
      have hfun : (fun ω => ∑ i : Fin r, X i ω) = ∑ i ∈ Finset.univ, X i := by funext ω; simp
      rw [hfun, hindepX.mgf_sum₀ hX_aemeas Finset.univ]
      have heach : ∀ i : Fin r, mgf (X i) P θ = (lam - (p : ℝ)) / (1 - (p : ℝ)) := by
        intro i
        rw [mgf]
        have h1 := integral_map (hG_law i).aemeasurable
          (f := fun k : ℕ => Real.exp (θ * (k : ℝ))) (Measurable.of_discrete).aestronglyMeasurable
        rw [(hG_law i).map_eq] at h1
        change ∫ ω, Real.exp (θ * (G i ω : ℝ)) ∂P = _
        rw [← h1]
        have h2 := mgf_cast_shiftedGeometricMeasure hp hθ_lt
        rw [mgf] at h2
        rw [h2, Real.exp_log ha_pos]
        dsimp only [a]
        field_simp
        rw [sub_sub_cancel]
        exact div_self hp_pos.ne'
      simp only [heach, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hmgf_sum] at hmarkov
    refine hmarkov.trans ?_
    have hratio_pos : 0 < (lam - (p : ℝ)) / (1 - (p : ℝ)) := div_pos hlp h1p
    have heq_exp : Real.exp (-θ * (lam * ((r : ℝ) / (p : ℝ)))) *
        ((lam - (p : ℝ)) / (1 - (p : ℝ))) ^ r =
        Real.exp ((r : ℝ) * (Real.log lam - (lam / (p : ℝ) - 1) * Real.log a)) := by
      rw [← Real.exp_log hratio_pos, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have hlog_split : Real.log ((lam - (p : ℝ)) / (1 - (p : ℝ))) = Real.log lam + Real.log a := by
        rw [← Real.log_mul hlam_pos.ne' ha_pos.ne']
        congr 1; dsimp only [a]; field_simp
      rw [hlog_split]
      dsimp only [θ]
      ring
    rw [heq_exp]
    refine Real.exp_le_exp.mpr ?_
    have hexp := geom_mgf_exponent_le hp_pos hp1 hlam
    nlinarith [Nat.cast_nonneg (α := ℝ) r]

/-- Exact binomial-geometric lower-tail bound: for any `p ∈ (0, 1]`, `r : ℕ`, `λ ≥ 1`, and
any `T : ℕ` with `λ * r / p ≤ T + 1` (in particular `T = ⌊λ * r / p⌋`),
`Pr[Bin(T, p) < r] ≤ exp(-((λ - 1)^2 / (2 λ)) * r)`.
Used directly in `Placement.lean` (`lem:placement-block`). -/
theorem binomial_lt_le_exp_geom {p : I} (hp : p ≠ 0) {r T : ℕ} {lam : ℝ}
    (hlam : 1 ≤ lam) (hT : lam * (r : ℝ) / (p : ℝ) ≤ (T : ℝ) + 1) :
    (ProbabilityTheory.binomial T p).real (Set.Iio r) ≤
      Real.exp (-((lam - 1) ^ 2 / (2 * lam)) * r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp
  have hp_pos : (0 : ℝ) < p := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  rcases eq_or_lt_of_le p.2.2 with hp1 | hp1
  · -- Case `p = 1`: `Bin(T, 1)` is concentrated at `T`.
    rcases lt_or_ge T r with hTr | hTr
    · have hlam_eq : lam = 1 := by
        have h1 : (T : ℝ) + 1 ≤ r := by exact_mod_cast hTr
        rw [hp1, div_one] at hT
        have hr_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
        nlinarith
      subst hlam_eq
      simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, zero_mul,
        Real.exp_zero]
      exact measureReal_le_one (μ := ProbabilityTheory.binomial T p)
    · have hzero : (ProbabilityTheory.binomial T p).real (Set.Iio r) = 0 := by
        rw [Measure.real, ENNReal.toReal_eq_zero_iff]
        left
        have hle : (ProbabilityTheory.binomial T p) (Set.Iio r) ≤
            (ProbabilityTheory.binomial T p) {k | k ≠ T} :=
          measure_mono fun k (hk : k < r) => Nat.ne_of_lt (lt_of_lt_of_le hk hTr)
        have hT1 : (ProbabilityTheory.binomial T p) {T} = 1 := by
          rw [binomial_singleton, Nat.choose_self, hp1]; simp
        have hcompl : (ProbabilityTheory.binomial T p) {k | k ≠ T} = 0 := by
          have : {k : ℕ | k ≠ T} = ({T} : Set ℕ)ᶜ := by ext k; simp
          rw [this, prob_compl_eq_zero_iff (measurableSet_singleton T)]
          exact hT1
        exact le_antisymm (hle.trans hcompl.le) bot_le
      rw [hzero]
      exact (Real.exp_pos _).le
  · -- Case `0 < p < 1`: exact MGF at `e^s = (1 - p) / (λ - p)`.
    have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    have hlam_pos : 0 < lam := by linarith
    have hlp : 0 < lam - (p : ℝ) := by linarith
    let a : ℝ := (lam - (p : ℝ)) / (lam * (1 - (p : ℝ)))
    have ha_ge : 1 ≤ a := by
      dsimp only [a]; rw [one_le_div (mul_pos hlam_pos h1p)]; nlinarith
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha_ge
    let es : ℝ := (1 - (p : ℝ)) / (lam - (p : ℝ))
    have hes_pos : 0 < es := div_pos h1p hlp
    have hes_le : es ≤ 1 := by dsimp only [es]; rw [div_le_one hlp]; linarith
    let s : ℝ := Real.log es
    have hs_nonpos : s ≤ 0 := Real.log_nonpos hes_pos.le hes_le
    have hsub : Set.Iio r ⊆ {k : ℕ | (k : ℝ) ≤ ((r - 1 : ℕ) : ℝ)} := by
      intro k (hk : k < r)
      have : k ≤ r - 1 := Nat.le_sub_one_of_lt hk
      exact_mod_cast this
    have hmarkov : (ProbabilityTheory.binomial T p).real (Set.Iio r) ≤
        Real.exp (-s * ((r - 1 : ℕ) : ℝ)) *
          mgf (fun k : ℕ => (k : ℝ)) (ProbabilityTheory.binomial T p) s :=
      (measureReal_mono hsub).trans (measure_le_le_exp_mul_mgf ((r - 1 : ℕ) : ℝ) hs_nonpos
        (integrable_binomial _))
    rw [mgf_binomial] at hmarkov
    have hbase : 1 - (p : ℝ) + (p : ℝ) * Real.exp s = a⁻¹ := by
      rw [Real.exp_log hes_pos]
      dsimp only [es, a]
      field_simp
      ring
    rw [hbase] at hmarkov
    have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hr_pos), Nat.cast_one]
    have hlog_es : -s = Real.log lam + Real.log a := by
      dsimp only [s, es]
      rw [← Real.log_inv, ← Real.log_mul hlam_pos.ne' ha_pos.ne']
      congr 1; dsimp only [a]; field_simp
    have hlog_inv_a : Real.log a⁻¹ = -Real.log a := Real.log_inv a
    have hbound : Real.exp (-s * ((r - 1 : ℕ) : ℝ)) * (a⁻¹) ^ T ≤
        Real.exp ((r : ℝ) * (Real.log lam - (lam / (p : ℝ) - 1) * Real.log a)) := by
      rw [hr1, ← Real.exp_log (inv_pos.mpr ha_pos), ← Real.exp_nat_mul, ← Real.exp_add,
        hlog_es, hlog_inv_a]
      refine Real.exp_le_exp.mpr ?_
      have hlog_a_nonneg : 0 ≤ Real.log a := Real.log_nonneg ha_ge
      have hlog_lam_nonneg : 0 ≤ Real.log lam := Real.log_nonneg hlam
      have hT' : lam * (r : ℝ) / (p : ℝ) - 1 ≤ (T : ℝ) := by linarith
      have hmul_T : (lam * (r : ℝ) / (p : ℝ) - 1) * Real.log a ≤ (T : ℝ) * Real.log a :=
        mul_le_mul_of_nonneg_right hT' hlog_a_nonneg
      have halg : (lam * (r : ℝ) / (p : ℝ) - 1) * Real.log a =
          ((r : ℝ) * (lam / (p : ℝ)) - 1) * Real.log a := by ring
      nlinarith
    refine hmarkov.trans (hbound.trans (Real.exp_le_exp.mpr ?_))
    have hexp := geom_mgf_exponent_le hp_pos hp1 hlam
    nlinarith [Nat.cast_nonneg (α := ℝ) r]

/-! ### Theorem 2.3: Weighted Sums of `Ge(1/2)` Variables (`thm:weighted-geom`) -/

/-- The success probability `1 / 2` as an element of `unitInterval`. -/
noncomputable def halfUnitInterval : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Coercion value of `halfUnitInterval`. -/
theorem halfUnitInterval_coe : (halfUnitInterval : ℝ) = 1 / 2 := by rfl

/-- `halfUnitInterval` is nonzero. -/
theorem halfUnitInterval_ne_zero : halfUnitInterval ≠ 0 := by
  intro h
  have : ((halfUnitInterval : I) : ℝ) = 0 := congrArg Subtype.val h
  norm_num [halfUnitInterval] at this

/-- Elementary Taylor bound `exp θ ≤ 1 + θ + θ^2` for `θ ∈ [0, 1/4]`. -/
private theorem exp_le_one_add_add_sq {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 4) :
    Real.exp θ ≤ 1 + θ + θ ^ 2 := by
  have hbd := Real.exp_bound' (x := θ) (n := 3) h0 (by linarith) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hbd
  have hfact3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [hfact3] at hbd
  nlinarith [sq_nonneg θ]

/-- Key log-MGF bound from the proof of Theorem 2.3 (`main.tex:312`):
for `θ ∈ [0, 1/4]`, `(1/2) * e^θ / (1 - (1/2) * e^θ) * e^(-2 θ) ≤ exp(4 θ^2)`. -/
theorem geom_half_centered_mgf_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 4) :
    ((1 / 2 : ℝ) * Real.exp θ / (1 - (1 / 2 : ℝ) * Real.exp θ)) * Real.exp (-2 * θ) ≤
      Real.exp (4 * θ ^ 2) := by
  have hexp_le : Real.exp θ ≤ 1 + θ + θ ^ 2 := exp_le_one_add_add_sq h0 h1
  have h2sub_pos : 0 < 2 - Real.exp θ := by nlinarith
  have hden_pos : 0 < 1 - (1 / 2 : ℝ) * Real.exp θ := by linarith
  have hlhs_eq : ((1 / 2 : ℝ) * Real.exp θ / (1 - (1 / 2 : ℝ) * Real.exp θ)) * Real.exp (-2 * θ) =
      Real.exp (-θ) / (2 - Real.exp θ) := by
    have hcomb : Real.exp θ * Real.exp (-2 * θ) = Real.exp (-θ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul_den : 2 * (1 - (1 / 2 : ℝ) * Real.exp θ) = 2 - Real.exp θ := by ring
    calc ((1 / 2 : ℝ) * Real.exp θ / (1 - (1 / 2 : ℝ) * Real.exp θ)) * Real.exp (-2 * θ)
        = (Real.exp θ * Real.exp (-2 * θ)) / (2 * (1 - (1 / 2 : ℝ) * Real.exp θ)) := by
          field_simp
      _ = Real.exp (-θ) / (2 - Real.exp θ) := by rw [hcomb, hmul_den]
  rw [hlhs_eq, div_le_iff₀ h2sub_pos]
  have hmul : Real.exp (-θ) ≤ Real.exp (4 * θ ^ 2) * (2 - Real.exp θ) ↔
      Real.exp (-(θ + 4 * θ ^ 2)) ≤ 2 - Real.exp θ := by
    have h1 : Real.exp (-(θ + 4 * θ ^ 2)) = Real.exp (-θ) / Real.exp (4 * θ ^ 2) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [h1, div_le_iff₀ (Real.exp_pos _), mul_comm]
  rw [hmul]
  have hu0 : 0 ≤ θ + 4 * θ ^ 2 := by positivity
  have hneg := Real.exp_neg_le_one_sub_add_sq_div_two hu0
  have hpoly : 1 - (θ + 4 * θ ^ 2) + (θ + 4 * θ ^ 2) ^ 2 / 2 ≤ 1 - θ - θ ^ 2 := by
    have : (1 - θ - θ ^ 2) - (1 - (θ + 4 * θ ^ 2) + (θ + 4 * θ ^ 2) ^ 2 / 2) =
        θ ^ 2 * (5 / 2 - 4 * θ - 8 * θ ^ 2) := by ring
    have hpos : 0 ≤ 5 / 2 - 4 * θ - 8 * θ ^ 2 := by nlinarith
    nlinarith [sq_nonneg θ]
  linarith

/-- Core Bernstein optimization step from Theorem 2.3 (`main.tex:324-328`):
if `P[Y ≥ t] ≤ exp(-c * t + 4 * c^2 * W₂)` for all `c ∈ [0, 1 / (4 W_∞)]`, then
`P[Y ≥ t] ≤ exp(-min(t^2 / (16 W₂), t / (8 W_∞)))`. -/
private theorem bernstein_geom_optimize {W₂ W_inf t pval : ℝ}
    (hW₂ : 0 < W₂) (hWinf : 0 < W_inf) (ht : 0 ≤ t)
    (hmgf : ∀ c : ℝ, 0 ≤ c → c ≤ 1 / (4 * W_inf) →
      pval ≤ Real.exp (-c * t + 4 * c ^ 2 * W₂)) :
    pval ≤ Real.exp (-min (t ^ 2 / (16 * W₂)) (t / (8 * W_inf))) := by
  let c : ℝ := min (t / (8 * W₂)) (1 / (4 * W_inf))
  have hc0 : 0 ≤ c := le_min (by positivity) (by positivity)
  have hc_le : c ≤ 1 / (4 * W_inf) := min_le_right _ _
  refine (hmgf c hc0 hc_le).trans (Real.exp_le_exp.mpr ?_)
  rcases le_or_gt (t / (8 * W₂)) (1 / (4 * W_inf)) with hcase | hcase
  · have hc_eq : c = t / (8 * W₂) := min_eq_left hcase
    have hmin : min (t ^ 2 / (16 * W₂)) (t / (8 * W_inf)) = t ^ 2 / (16 * W₂) := by
      refine min_eq_left ?_
      have h1 : t / (8 * W₂) * (t / 2) ≤ 1 / (4 * W_inf) * (t / 2) :=
        mul_le_mul_of_nonneg_right hcase (by linarith)
      have h2 : t / (8 * W₂) * (t / 2) = t ^ 2 / (16 * W₂) := by field_simp; ring
      have h3 : 1 / (4 * W_inf) * (t / 2) = t / (8 * W_inf) := by field_simp; ring
      linarith
    rw [hc_eq, hmin]
    have : -(t / (8 * W₂)) * t + 4 * (t / (8 * W₂)) ^ 2 * W₂ = -(t ^ 2 / (16 * W₂)) := by
      field_simp; ring
    linarith
  · have hc_eq : c = 1 / (4 * W_inf) := min_eq_right hcase.le
    have hmin : min (t ^ 2 / (16 * W₂)) (t / (8 * W_inf)) = t / (8 * W_inf) := by
      refine min_eq_right ?_
      have h1 : 1 / (4 * W_inf) * (t / 2) ≤ t / (8 * W₂) * (t / 2) :=
        mul_le_mul_of_nonneg_right hcase.le (by linarith)
      have h2 : t / (8 * W₂) * (t / 2) = t ^ 2 / (16 * W₂) := by field_simp; ring
      have h3 : 1 / (4 * W_inf) * (t / 2) = t / (8 * W_inf) := by field_simp; ring
      linarith
    rw [hc_eq, hmin]
    have hW2_lt : 2 * W₂ < t * W_inf := by
      have h1 := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * W_inf)
        (by positivity : (0 : ℝ) < 8 * W₂)).mp hcase
      linarith
    have hstep : 4 * (1 / (4 * W_inf)) ^ 2 * W₂ ≤ t / (8 * W_inf) := by
      have h1 : 4 * (1 / (4 * W_inf)) ^ 2 * W₂ = W₂ / (4 * W_inf ^ 2) := by field_simp
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hneg : -(1 / (4 * W_inf)) * t = -(t / (4 * W_inf)) := by ring
    rw [hneg]
    have : -(t / (4 * W_inf)) + t / (8 * W_inf) = -(t / (8 * W_inf)) := by field_simp; ring
    linarith

/-- **Theorem 2.3 (`thm:weighted-geom`)** (`main.tex:292-306`):
for independent `G_1, ..., G_r ~ Ge(1/2)`, nonnegative weights `w_1, ..., w_r ≥ 0` with
`W_1 = ∑ w_i`, `W_2 = ∑ w_i^2`, and `W_∞ = max_i w_i > 0`, and every `t ≥ 0`,
`Pr[∑ w_i G_i ≥ 2 W_1 + t] ≤ exp(-min(t^2 / (16 W_2), t / (8 W_∞)))`. -/
theorem weighted_shiftedGeometric_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ} (hr : 0 < r) {G : Fin r → Ω → ℕ}
    (hindep : iIndepFun G P)
    (hG_law : ∀ i, HasLaw (G i) (shiftedGeometricMeasure halfUnitInterval) P)
    {w : Fin r → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw_pos : ∃ i, 0 < w i) {t : ℝ} (ht : 0 ≤ t) :
    let W₁ := ∑ i : Fin r, w i
    let W₂ := ∑ i : Fin r, w i ^ 2
    let W_inf := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)) w
    P.real {ω | 2 * W₁ + t ≤ ∑ i : Fin r, w i * (G i ω : ℝ)} ≤
      Real.exp (-min (t ^ 2 / (16 * W₂)) (t / (8 * W_inf))) := by
  intro W₁ W₂ W_inf
  obtain ⟨i₀, hi₀⟩ := hw_pos
  have hWinf_pos : 0 < W_inf :=
    lt_of_lt_of_le hi₀ (Finset.le_sup' w (Finset.mem_univ i₀))
  have hW₂_pos : 0 < W₂ := by
    have hle : w i₀ ^ 2 ≤ ∑ i : Fin r, w i ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (w i)) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le (sq_pos_of_pos hi₀) hle
  refine bernstein_geom_optimize hW₂_pos hWinf_pos ht fun c hc0 hc_le => ?_
  let Y : Fin r → Ω → ℝ := fun i ω => w i * ((G i ω : ℝ) - 2)
  have hY_sum : ∀ ω, 2 * W₁ + ∑ i : Fin r, Y i ω = ∑ i : Fin r, w i * (G i ω : ℝ) := by
    intro ω
    have : ∑ i : Fin r, Y i ω = (∑ i : Fin r, w i * (G i ω : ℝ)) - 2 * W₁ := by
      simp only [Y, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, W₁]
      ring
    linarith
  have hevent : {ω | 2 * W₁ + t ≤ ∑ i : Fin r, w i * (G i ω : ℝ)} =
      {ω | t ≤ ∑ i : Fin r, Y i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← hY_sum ω, add_le_add_iff_left]
  rw [hevent]
  have hcw_le : ∀ i, c * w i ≤ 1 / 4 := by
    intro i
    have hwi : w i ≤ W_inf := Finset.le_sup' w (Finset.mem_univ i)
    calc c * w i ≤ (1 / (4 * W_inf)) * W_inf :=
          mul_le_mul hc_le hwi (hw i) (by positivity)
      _ = 1 / 4 := by field_simp
  have hcw_lt : ∀ i, (1 - (halfUnitInterval : ℝ)) * Real.exp (c * w i) < 1 := by
    intro i
    rw [halfUnitInterval_coe]
    have h1 := exp_le_one_add_add_sq (mul_nonneg hc0 (hw i)) (hcw_le i)
    nlinarith [mul_nonneg hc0 (hw i), hcw_le i]
  have hindepY : iIndepFun Y P :=
    hindep.comp (fun i (k : ℕ) => w i * ((k : ℝ) - 2)) (fun _ => Measurable.of_discrete)
  have hY_aemeas : ∀ i, AEMeasurable (Y i) P := fun i =>
    (Measurable.of_discrete (f := fun k : ℕ => w i * ((k : ℝ) - 2))).comp_aemeasurable
      (hG_law i).aemeasurable
  have hY_int : ∀ i, Integrable (fun ω => Real.exp (c * Y i ω)) P := by
    intro i
    have h1 := integrable_exp_mul_cast_shiftedGeometricMeasure halfUnitInterval_ne_zero (hcw_lt i)
    rw [← (hG_law i).map_eq] at h1
    have h2 : Integrable (fun ω => Real.exp (c * w i * (G i ω : ℝ))) P :=
      (integrable_map_measure (Measurable.of_discrete).aestronglyMeasurable
        (hG_law i).aemeasurable).mp h1
    have heq : (fun ω => Real.exp (c * Y i ω)) =
        fun ω => Real.exp (-2 * (c * w i)) * Real.exp (c * w i * (G i ω : ℝ)) := by
      funext ω; rw [← Real.exp_add]; congr 1; dsimp only [Y]; ring
    rw [heq]
    exact h2.const_mul _
  have hsum_int : Integrable (fun ω => Real.exp (c * ∑ i : Fin r, Y i ω)) P := by
    have hfun : (fun ω => Real.exp (c * ∑ i : Fin r, Y i ω)) =
        fun ω => Real.exp (c * (∑ i ∈ Finset.univ, Y i) ω) := by
      funext ω; simp
    rw [hfun]
    exact integrable_exp_mul_sum₀ hindepY hY_aemeas fun i _ => hY_int i
  have hmarkov := measure_ge_le_exp_mul_mgf t hc0 hsum_int
  have hmgf_sum : mgf (fun ω => ∑ i : Fin r, Y i ω) P c ≤ Real.exp (4 * c ^ 2 * W₂) := by
    have hfun : (fun ω => ∑ i : Fin r, Y i ω) = ∑ i ∈ Finset.univ, Y i := by funext ω; simp
    rw [hfun, hindepY.mgf_sum₀ hY_aemeas Finset.univ]
    have heach : ∀ i : Fin r, mgf (Y i) P c ≤ Real.exp (4 * (c * w i) ^ 2) := by
      intro i
      rw [mgf]
      have heq : (fun ω => Real.exp (c * Y i ω)) =
          fun ω => Real.exp (-2 * (c * w i)) * Real.exp (c * w i * (G i ω : ℝ)) := by
        funext ω; rw [← Real.exp_add]; congr 1; dsimp only [Y]; ring
      rw [heq, integral_const_mul]
      have h1 := integral_map (hG_law i).aemeasurable
        (f := fun k : ℕ => Real.exp (c * w i * (k : ℝ)))
        (Measurable.of_discrete).aestronglyMeasurable
      rw [(hG_law i).map_eq] at h1
      rw [← h1]
      have h2 := mgf_cast_shiftedGeometricMeasure halfUnitInterval_ne_zero (hcw_lt i)
      rw [mgf, halfUnitInterval_coe] at h2
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hhalf] at h2
      rw [h2, mul_comm]
      exact geom_half_centered_mgf_le (mul_nonneg hc0 (hw i)) (hcw_le i)
    calc ∏ i : Fin r, mgf (Y i) P c
        ≤ ∏ i : Fin r, Real.exp (4 * (c * w i) ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) (fun i _ => heach i)
      _ = Real.exp (∑ i : Fin r, 4 * (c * w i) ^ 2) := (Real.exp_sum _ _).symm
      _ = Real.exp (4 * c ^ 2 * W₂) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_; ring
  calc P.real {ω | t ≤ ∑ i : Fin r, Y i ω}
      ≤ Real.exp (-c * t) * mgf (fun ω => ∑ i : Fin r, Y i ω) P c := hmarkov
    _ ≤ Real.exp (-c * t) * Real.exp (4 * c ^ 2 * W₂) :=
        mul_le_mul_of_nonneg_left hmgf_sum (Real.exp_pos _).le
    _ = Real.exp (-c * t + 4 * c ^ 2 * W₂) := (Real.exp_add _ _).symm

/-- Stochastic-domination extension of Theorem 2.3 (`main.tex:486-497, 741-752`):
for independent `ℕ`-valued random variables `X_1, ..., X_r` stochastically dominated by
`Ge(1/2)` (meaning `Pr[X_i ≥ k + 1] ≤ (1/2)^k` for all `k : ℕ`), the exact same tail bound
holds for `∑ w_i X_i`. -/
theorem weighted_subgeom_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ} (hr : 0 < r) {X : Fin r → Ω → ℕ}
    (hX_meas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hdom : ∀ i (k : ℕ), P.real {ω | k + 1 ≤ X i ω} ≤ (1 / 2 : ℝ) ^ k)
    {w : Fin r → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_pos : ∃ i, 0 < w i) {t : ℝ} (ht : 0 ≤ t) :
    let W₁ := ∑ i : Fin r, w i
    let W₂ := ∑ i : Fin r, w i ^ 2
    let W_inf := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)) w
    P.real {ω | 2 * W₁ + t ≤ ∑ i : Fin r, w i * (X i ω : ℝ)} ≤
      Real.exp (-min (t ^ 2 / (16 * W₂)) (t / (8 * W_inf))) := by
  intro W₁ W₂ W_inf
  obtain ⟨i₀, hi₀⟩ := hw_pos
  have hWinf_pos : 0 < W_inf :=
    lt_of_lt_of_le hi₀ (Finset.le_sup' w (Finset.mem_univ i₀))
  have hW₂_pos : 0 < W₂ := lt_of_lt_of_le (sq_pos_of_pos hi₀)
    (Finset.single_le_sum (fun i _ => sq_nonneg (w i)) (Finset.mem_univ i₀))
  refine bernstein_geom_optimize hW₂_pos hWinf_pos ht fun c hc0 hc_le => ?_
  have hcw_le : ∀ i, c * w i ≤ 1 / 4 := fun i =>
    (mul_le_mul hc_le (Finset.le_sup' w (Finset.mem_univ i)) (hw i) (by positivity)).trans
      (by field_simp; rfl)
  have hmgf_dom : ∀ i,
      Integrable (fun ω => Real.exp (c * w i * (X i ω : ℝ))) P ∧
      ∫ ω, Real.exp (c * w i * (X i ω : ℝ)) ∂P ≤
        (1 / 2 : ℝ) * Real.exp (c * w i) / (1 - (1 / 2 : ℝ) * Real.exp (c * w i)) := by
    intro i
    set θ : ℝ := c * w i
    have hθ0 : 0 ≤ θ := mul_nonneg hc0 (hw i)
    have hθ1 : θ ≤ 1 / 4 := hcw_le i
    have hexp_le : Real.exp θ ≤ 1 + θ + θ ^ 2 := exp_le_one_add_add_sq hθ0 hθ1
    have hratio_lt : (1 / 2 : ℝ) * Real.exp θ < 1 := by nlinarith
    have hratio_nonneg : 0 ≤ (1 / 2 : ℝ) * Real.exp θ := by positivity
    have hdecomp : ∀ n : ℕ, ENNReal.ofReal (Real.exp (θ * (n : ℝ))) =
        1 + ∑' k : ℕ, if k + 1 ≤ n then
          ENNReal.ofReal (Real.exp (θ * ((k + 1 : ℕ) : ℝ)) - Real.exp (θ * (k : ℝ))) else 0 := by
      intro n
      have hfin : ∑' k : ℕ, (if k + 1 ≤ n then
            ENNReal.ofReal (Real.exp (θ * ((k + 1 : ℕ) : ℝ)) - Real.exp (θ * (k : ℝ))) else 0) =
          ∑ k ∈ Finset.range n,
            ENNReal.ofReal (Real.exp (θ * ((k + 1 : ℕ) : ℝ)) - Real.exp (θ * (k : ℝ))) := by
        rw [tsum_eq_sum (s := Finset.range n)]
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          simp [hk]
        · intro k hk
          rw [Finset.mem_range] at hk
          have : ¬ k + 1 ≤ n := by omega
          simp [this]
      rw [hfin]
      have hnonneg : ∀ k : ℕ, 0 ≤ Real.exp (θ * ((k + 1 : ℕ) : ℝ)) - Real.exp (θ * (k : ℝ)) := by
        intro k
        refine sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)
        push_cast; nlinarith
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hnonneg k),
        Finset.sum_range_sub (fun k : ℕ => Real.exp (θ * (k : ℝ))),
        Nat.cast_zero, mul_zero, Real.exp_zero, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr (Real.one_le_exp (by positivity)))]
      congr 1; ring
    have hlintegral_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (X i ω : ℝ))) ∂P ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp θ / (1 - (1 / 2 : ℝ) * Real.exp θ)) := by
      have hfun : (fun ω => ENNReal.ofReal (Real.exp (θ * (X i ω : ℝ)))) =
          fun ω => (1 : ℝ≥0∞) + ∑' k : ℕ,
            ({ω' | k + 1 ≤ X i ω'}).indicator
              (fun _ => ENNReal.ofReal
                (Real.exp (θ * ((k + 1 : ℕ) : ℝ)) - Real.exp (θ * (k : ℝ)))) ω := by
        funext ω
        rw [hdecomp (X i ω)]
        congr 1; refine tsum_congr fun k => ?_
        by_cases hk : k + 1 ≤ X i ω
        · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hk, ↓reduceIte]
        · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hk, ↓reduceIte]
      rw [hfun, lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
        lintegral_tsum fun k =>
          (measurable_const.indicator (measurableSet_le measurable_const (hX_meas i))).aemeasurable]
      have hterm : ∀ k : ℕ,
          ∫⁻ ω, ({ω' | k + 1 ≤ X i ω'}).indicator
              (fun _ => ENNReal.ofReal
                (Real.exp (θ * ((k + 1 : ℕ) : ℝ)) - Real.exp (θ * (k : ℝ)))) ω ∂P ≤
          ENNReal.ofReal ((Real.exp (θ * ((k + 1 : ℕ) : ℝ)) - Real.exp (θ * (k : ℝ))) *
            (1 / 2 : ℝ) ^ k) := by
        intro k
        rw [lintegral_indicator (measurableSet_le measurable_const (hX_meas i)), lintegral_const,
          Measure.restrict_apply_univ]
        have hP_eq : P {ω' | k + 1 ≤ X i ω'} = ENNReal.ofReal (P.real {ω' | k + 1 ≤ X i ω'}) :=
          (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
        have hdiff_nonneg : 0 ≤ Real.exp (θ * ((k + 1 : ℕ) : ℝ)) - Real.exp (θ * (k : ℝ)) := by
          refine sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)
          push_cast; nlinarith
        rw [hP_eq, ← ENNReal.ofReal_mul hdiff_nonneg]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hdom i k) hdiff_nonneg)
      have hsum_real : HasSum
          (fun k : ℕ => (Real.exp (θ * ((k + 1 : ℕ) : ℝ)) - Real.exp (θ * (k : ℝ))) *
            (1 / 2 : ℝ) ^ k)
          ((Real.exp θ - 1) / (1 - (1 / 2 : ℝ) * Real.exp θ)) := by
        have h1 : (fun k : ℕ => (Real.exp (θ * ((k + 1 : ℕ) : ℝ)) - Real.exp (θ * (k : ℝ))) *
            (1 / 2 : ℝ) ^ k) =
            fun k : ℕ => (Real.exp θ - 1) * ((1 / 2 : ℝ) * Real.exp θ) ^ k := by
          funext k
          rw [mul_pow, ← Real.exp_nat_mul]
          have hmul_k : (k : ℝ) * θ = θ * (k : ℝ) := mul_comm _ _
          rw [hmul_k]
          push_cast
          rw [mul_add, mul_one, Real.exp_add]
          ring
        rw [h1]
        have hgeom := hasSum_geometric_of_lt_one hratio_nonneg hratio_lt
        simpa [div_eq_mul_inv] using hgeom.mul_left (Real.exp θ - 1)
      have hsum_enn : ∑' k : ℕ, ENNReal.ofReal
          ((Real.exp (θ * ((k + 1 : ℕ) : ℝ)) - Real.exp (θ * (k : ℝ))) * (1 / 2 : ℝ) ^ k) =
          ENNReal.ofReal ((Real.exp θ - 1) / (1 - (1 / 2 : ℝ) * Real.exp θ)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg
          (sub_nonneg.mpr (Real.exp_le_exp.mpr (by push_cast; nlinarith))) (by positivity))
          hsum_real.summable, hsum_real.tsum_eq]
      calc (1 : ℝ≥0∞) + ∑' k, ∫⁻ ω, ({ω' | k + 1 ≤ X i ω'}).indicator _ ω ∂P
          ≤ 1 + ∑' k, ENNReal.ofReal
              ((Real.exp (θ * ((k + 1 : ℕ) : ℝ)) - Real.exp (θ * (k : ℝ))) * (1 / 2 : ℝ) ^ k) :=
            add_le_add le_rfl (tsum_le_tsum hterm)
        _ = ENNReal.ofReal 1 +
              ENNReal.ofReal ((Real.exp θ - 1) / (1 - (1 / 2 : ℝ) * Real.exp θ)) := by
            rw [hsum_enn, ENNReal.ofReal_one]
        _ = ENNReal.ofReal (1 + (Real.exp θ - 1) / (1 - (1 / 2 : ℝ) * Real.exp θ)) := by
            rw [← ENNReal.ofReal_add zero_le_one (div_nonneg (sub_nonneg.mpr (Real.one_le_exp hθ0))
              (sub_nonneg.mpr hratio_lt.le))]
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp θ / (1 - (1 / 2 : ℝ) * Real.exp θ)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hden : 0 < 1 - (1 / 2 : ℝ) * Real.exp θ := sub_pos.mpr hratio_lt
            rw [le_div_iff₀ hden, add_mul, one_mul, div_mul_cancel₀ _ hden.ne']
            linarith
    have hint : Integrable (fun ω => Real.exp (θ * (X i ω : ℝ))) P := by
      refine ⟨((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
        ((Measurable.of_discrete).comp (hX_meas i))).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)]
      exact lt_of_le_of_lt hlintegral_le ENNReal.ofReal_lt_top
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le) hint.aestronglyMeasurable]
    exact ((ENNReal.toReal_le_toReal (lt_of_le_of_lt hlintegral_le ENNReal.ofReal_lt_top).ne
      ENNReal.ofReal_ne_top).mpr hlintegral_le).trans
      (by rw [ENNReal.toReal_ofReal (div_nonneg (by positivity) (sub_nonneg.mpr hratio_lt.le))])
  let Y : Fin r → Ω → ℝ := fun i ω => w i * ((X i ω : ℝ) - 2)
  have hY_sum : ∀ ω, 2 * W₁ + ∑ i : Fin r, Y i ω = ∑ i : Fin r, w i * (X i ω : ℝ) := by
    intro ω
    have : ∑ i : Fin r, Y i ω = (∑ i : Fin r, w i * (X i ω : ℝ)) - 2 * W₁ := by
      simp only [Y, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, W₁]; ring
    linarith
  have hevent : {ω | 2 * W₁ + t ≤ ∑ i : Fin r, w i * (X i ω : ℝ)} =
      {ω | t ≤ ∑ i : Fin r, Y i ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, ← hY_sum ω, add_le_add_iff_left]
  rw [hevent]
  have hindepY : iIndepFun Y P :=
    hindep.comp (fun i (k : ℕ) => w i * ((k : ℝ) - 2)) (fun _ => Measurable.of_discrete)
  have hY_meas : ∀ i, Measurable (Y i) := fun i =>
    (Measurable.of_discrete (f := fun k : ℕ => w i * ((k : ℝ) - 2))).comp (hX_meas i)
  have hY_int : ∀ i, Integrable (fun ω => Real.exp (c * Y i ω)) P := by
    intro i
    have heq : (fun ω => Real.exp (c * Y i ω)) =
        fun ω => Real.exp (-2 * (c * w i)) * Real.exp (c * w i * (X i ω : ℝ)) := by
      funext ω; rw [← Real.exp_add]; congr 1; dsimp only [Y]; ring
    rw [heq]
    exact (hmgf_dom i).1.const_mul _
  have hsum_int : Integrable (fun ω => Real.exp (c * ∑ i : Fin r, Y i ω)) P := by
    have hfun : (fun ω => Real.exp (c * ∑ i : Fin r, Y i ω)) =
        fun ω => Real.exp (c * (∑ i ∈ Finset.univ, Y i) ω) := by
      funext ω; simp
    rw [hfun]
    exact hindepY.integrable_exp_mul_sum hY_meas fun i _ => hY_int i
  have hmarkov := measure_ge_le_exp_mul_mgf t hc0 hsum_int
  have hmgf_sum : mgf (fun ω => ∑ i : Fin r, Y i ω) P c ≤ Real.exp (4 * c ^ 2 * W₂) := by
    have hfun : (fun ω => ∑ i : Fin r, Y i ω) = ∑ i ∈ Finset.univ, Y i := by funext ω; simp
    rw [hfun, hindepY.mgf_sum hY_meas Finset.univ]
    have heach : ∀ i : Fin r, mgf (Y i) P c ≤ Real.exp (4 * (c * w i) ^ 2) := by
      intro i
      rw [mgf]
      have heq : (fun ω => Real.exp (c * Y i ω)) =
          fun ω => Real.exp (-2 * (c * w i)) * Real.exp (c * w i * (X i ω : ℝ)) := by
        funext ω; rw [← Real.exp_add]; congr 1; dsimp only [Y]; ring
      rw [heq, integral_const_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_right (hmgf_dom i).2 (Real.exp_pos _).le).trans
        (geom_half_centered_mgf_le (mul_nonneg hc0 (hw i)) (hcw_le i))
    calc ∏ i : Fin r, mgf (Y i) P c
        ≤ ∏ i : Fin r, Real.exp (4 * (c * w i) ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) (fun i _ => heach i)
      _ = Real.exp (∑ i : Fin r, 4 * (c * w i) ^ 2) := (Real.exp_sum _ _).symm
      _ = Real.exp (4 * c ^ 2 * W₂) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  calc P.real {ω | t ≤ ∑ i : Fin r, Y i ω}
      ≤ Real.exp (-c * t) * mgf (fun ω => ∑ i : Fin r, Y i ω) P c := hmarkov
    _ ≤ Real.exp (-c * t) * Real.exp (4 * c ^ 2 * W₂) :=
        mul_le_mul_of_nonneg_left hmgf_sum (Real.exp_pos _).le
    _ = Real.exp (-c * t + 4 * c ^ 2 * W₂) := (Real.exp_add _ _).symm

/-! ### Definition & Theorem 2.4: Bounded Differences / McDiarmid (`thm:mobd`) -/

/-- **Definition (Lipschitz / bounded-differences property)** (`main.tex:335-339`):
a function `f` of `n` coordinates has bounded differences `d` if changing coordinate `i`
alone changes `f` by at most `d i`. Directly aliases `Cslib.Probability.HasBoundedDifferences`. -/
abbrev HasLipschitzProperty {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    (f : (∀ i, α i) → ℝ) (d : ι → ℝ) : Prop :=
  Cslib.Probability.HasBoundedDifferences f d

/-- Equivalence between `HasLipschitzProperty` and the paper's two-vector formulation
(`main.tex:336-338`): `|f a - f a'| ≤ d i` whenever `a` and `a'` differ only in coordinate `i`. -/
theorem hasLipschitzProperty_iff_coord_diff {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    (f : (∀ i, α i) → ℝ) (d : ι → ℝ) :
    HasLipschitzProperty f d ↔
      ∀ (i : ι) (a a' : ∀ j, α j), (∀ j, j ≠ i → a j = a' j) → |f a - f a'| ≤ d i := by
  constructor
  · intro hf i a a' hdiff
    have ha : a = Function.update a' i (a i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hdiff j hj]
    rw [ha]
    exact hf a' i (a i)
  · intro h x i a
    exact h i (Function.update x i a) x fun j hj => Function.update_of_ne hj a x

/-- **Theorem 2.4 (`thm:mobd`, McDiarmid)** (`main.tex:341-344`):
if `f` satisfies the Lipschitz property with constants `d i` and coordinates are drawn
independently from `p`, then
`Pr[|f(X) - E[f(X)]| > t] ≤ 2 * exp(-2 t^2 / ∑ d_i^2)` for every `t ≥ 0`.
Directly recalls `Cslib.Probability.HasBoundedDifferences.pi_abs_sub_mean_ge`. -/
theorem mcdiarmid_bounded_differences {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {f : (∀ i, α i) → ℝ} {d : ι → ℝ} (hf : HasLipschitzProperty f d)
    (p : ∀ i, PMF (α i)) {t : ℝ} (ht : 0 ≤ t) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {x | t < |f x - ∑ y, (Cslib.Probability.PMF.pi p y).toReal * f y|}).toReal ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ i, d i ^ 2) := by
  have hsub : {x | t < |f x - ∑ y, (Cslib.Probability.PMF.pi p y).toReal * f y|} ⊆
      {x | t ≤ |f x - ∑ y, (Cslib.Probability.PMF.pi p y).toReal * f y|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact le_of_lt hx
  have hne_top : (Cslib.Probability.PMF.pi p).toOuterMeasure
      {x | t ≤ |f x - ∑ y, (Cslib.Probability.PMF.pi p y).toReal * f y|} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc (Cslib.Probability.PMF.pi p).toOuterMeasure _
        ≤ (Cslib.Probability.PMF.pi p).toOuterMeasure Set.univ :=
          OuterMeasure.mono _ (Set.subset_univ _)
      _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)
  have hmono : ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {x | t < |f x - ∑ y, (Cslib.Probability.PMF.pi p y).toReal * f y|}).toReal ≤
      ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {x | t ≤ |f x - ∑ y, (Cslib.Probability.PMF.pi p y).toReal * f y|}).toReal :=
    ENNReal.toReal_mono hne_top (OuterMeasure.mono _ hsub)
  exact hmono.trans (hf.pi_abs_sub_mean_ge p ht)

end Papers.arxiv_2603_00898
