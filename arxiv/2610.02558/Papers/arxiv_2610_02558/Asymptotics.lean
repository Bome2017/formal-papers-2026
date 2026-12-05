module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Diadie Ba, "Bias-Corrected
   Estimators for Joint Entropy, Conditional Entropy, and Mutual Information in the Discrete
   Bivariate Case: Theory and an Application to Motor Insurance", arXiv:2610.02558,
   https://arxiv.org/abs/2610.02558. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02558.Defs
public import Papers.arxiv_2610_02558.Bias
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.Cdf.QuantileConvergence

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Asymptotic Equivalence, Transfer of Asymptotics, and Limiting Laws

Formalizes Section 4.1–4.2 (`\label{thm:asymp}`, and
`[Ba2019a, Ba2020]`) of Amadou Diadié Bâ (*Bias-Corrected Estimators for Joint Entropy,
Conditional Entropy, and Mutual Information in the Discrete Bivariate Case: Theory and an
Application to Motor Insurance*, `arXiv:2610.02558`): exact `C / (2 * n)` differences and
asymptotic equivalence (`\eqref{eq:asympeq1}`–`\eqref{eq:asympeq2}`), transfer of consistency,
asymptotic normality, Studentized limits, and confidence-interval coverage, plus the strong law
and multivariate-delta Gaussian CLT with closed-form asymptotic variances under full support.
-/

public section

namespace Papers.arxiv_2610_02558

open Asymptotics Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
open InformationTheory Set WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### Asymptotic Equivalence -/

noncomputable section AsymptoticEquivalence

/-- Exact difference `corrJointEntropy xy - plugInJointEntropy xy = (|α| * |β| - 1) / (2 * n)`. -/
lemma corrJointEntropy_sub_plugIn {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) : corrJointEntropy xy -
      plugInJointEntropy xy = ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) - 1) / (2 * n) := by
  rw [corrJointEntropy_def]; ring

/-- Exact difference `corrCondEntropy xy - plugInCondEntropy xy = |α| * (|β| - 1) / (2 * n)`. -/
lemma corrCondEntropy_sub_plugIn {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) : corrCondEntropy xy -
      plugInCondEntropy xy = ((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) - 1)) / (2 * n) := by
  rw [corrCondEntropy_def]; ring

/-- Exact difference `corrMutualInfo xy - plugInMutualInfo xy = -(|α| - 1)(|β| - 1) / (2 * n)`. -/
lemma corrMutualInfo_sub_plugIn {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) : corrMutualInfo xy -
      plugInMutualInfo xy = (-(((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1))) /
        (2 * (n : ℝ)) := by rw [corrMutualInfo_def]; ring

/-- Envelope constant `C_max = (|α| * |β| - 1) + |α| * (|β| - 1) + (|α| - 1) * (|β| - 1)`. -/
@[expose] def asympEquivMaxConst (α β : Type*) [Fintype α] [Fintype β] : ℝ :=
  ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) - 1) + (Fintype.card α : ℝ) *
    ((Fintype.card β : ℝ) - 1) + ((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)

/-- Definitional unfolding of `asympEquivMaxConst`. -/
lemma asympEquivMaxConst_def (α β : Type*) [Fintype α] [Fintype β] :
    asympEquivMaxConst α β = ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) - 1) +
      (Fintype.card α : ℝ) * ((Fintype.card β : ℝ) - 1) +
      ((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1) := rfl

/-- Nonnegativity of `asympEquivMaxConst α β` on nonempty finite alphabets. -/
lemma asympEquivMaxConst_nonneg (α β : Type*) [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    0 ≤ asympEquivMaxConst α β := by
  rw [asympEquivMaxConst_def]
  nlinarith [show (1 : ℝ) ≤ Fintype.card α by exact_mod_cast Fintype.card_pos (α := α),
    show (1 : ℝ) ≤ Fintype.card β by exact_mod_cast Fintype.card_pos (α := β)]

private lemma abs_sub_le_maxConst_of_eq {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
    [NeZero n] (xy : Fin n → α × β) {d C : ℝ} (hd : d = C / (2 * (n : ℝ)))
    (hC : (1 : ℝ) ≤ Fintype.card α → (1 : ℝ) ≤ Fintype.card β → |C| ≤ asympEquivMaxConst α β) :
    |d| = |C| / (2 * (n : ℝ)) ∧ |d| ≤ asympEquivMaxConst α β / (2 * (n : ℝ)) :=
  have heq : |d| = |C| / (2 * (n : ℝ)) := by
    rw [hd, abs_div, abs_of_nonneg (a := 2 * (n : ℝ)) (by positivity)]
  ⟨heq, heq.trans_le (div_le_div_of_nonneg_right
    (hC (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨(xy 0).1⟩)
      (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨(xy 0).2⟩)) (by positivity))⟩

/-- Sharp magnitude identity and `C_max` bound for the joint entropy correction. -/
lemma abs_corrJointEntropy_sub_plugIn_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    |corrJointEntropy xy - plugInJointEntropy xy| = |((Fintype.card α : ℝ) *
        (Fintype.card β : ℝ) - 1)| / (2 * (n : ℝ)) ∧
      |corrJointEntropy xy - plugInJointEntropy xy| ≤ asympEquivMaxConst α β / (2 * (n : ℝ)) :=
  abs_sub_le_maxConst_of_eq xy (corrJointEntropy_sub_plugIn xy) fun ha hb ↦ by
    rw [abs_of_nonneg (by nlinarith), asympEquivMaxConst_def]; nlinarith

/-- Sharp magnitude identity and `C_max` bound for the conditional entropy correction. -/
lemma abs_corrCondEntropy_sub_plugIn_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    |corrCondEntropy xy - plugInCondEntropy xy| = |((Fintype.card α : ℝ) *
        ((Fintype.card β : ℝ) - 1))| / (2 * (n : ℝ)) ∧
      |corrCondEntropy xy - plugInCondEntropy xy| ≤ asympEquivMaxConst α β / (2 * (n : ℝ)) :=
  abs_sub_le_maxConst_of_eq xy (corrCondEntropy_sub_plugIn xy) fun ha hb ↦ by
    rw [abs_of_nonneg (by nlinarith), asympEquivMaxConst_def]; nlinarith

/-- Sharp magnitude identity and `C_max` bound for the mutual information correction. -/
lemma abs_corrMutualInfo_sub_plugIn_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    |corrMutualInfo xy - plugInMutualInfo xy| = |-(((Fintype.card α : ℝ) - 1) *
        ((Fintype.card β : ℝ) - 1))| / (2 * (n : ℝ)) ∧
      |corrMutualInfo xy - plugInMutualInfo xy| ≤ asympEquivMaxConst α β / (2 * (n : ℝ)) :=
  abs_sub_le_maxConst_of_eq xy (corrMutualInfo_sub_plugIn xy) fun ha hb ↦ by
    rw [abs_neg, abs_of_nonneg (by nlinarith), asympEquivMaxConst_def]; nlinarith

private lemma measureReal_setOf_eq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p : Ω → Prop} (hp : ∀ ω, ¬ p ω) : P.real {ω | p ω} = 0 := by
  rw [Set.eq_empty_of_forall_notMem hp, measureReal_empty]

private lemma tendstoInMeasure_of_tendsto_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (h : ∀ ε > (0 : ℝ), Tendsto (fun n ↦ P.real {ω | ε ≤ |f n ω - g ω|}) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop g := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε
  simpa only [ENNReal.ofReal_zero, MeasureTheory.ofReal_measureReal (measure_ne_top P _),
    Real.dist_eq] using ENNReal.tendsto_ofReal (h ε hε)

/-- General asymptotic equivalence from a `B / (2 * n)` bound. -/
theorem asymp_equiv_of_abs_le_div {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {θ_hat θ_corr : (n : ℕ) → Ω n → ℝ} {B : ℝ}
    (hbound : ∀ (n : ℕ) [NeZero n] (ω : Ω n), |θ_corr n ω - θ_hat n ω| ≤ B / (2 * (n : ℝ))) :
    (∃ M > (0 : ℝ), ∀ᶠ n in atTop, (P n).real {ω | M / n < |θ_corr n ω - θ_hat n ω|} = 0) ∧
      (∀ ω : ∀ n, Ω n, (fun n ↦ θ_corr n (ω n) - θ_hat n (ω n)) =O[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹)
      ∧ (∀ ω : ∀ n, Ω n, Tendsto (fun n : ℕ ↦ √n * (θ_corr n (ω n) - θ_hat n (ω n))) atTop (𝓝 0))
      ∧ (∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |√n * (θ_corr n ω - θ_hat n ω)|})
          atTop (𝓝 0)) := by
  obtain ⟨ω₁⟩ := nonempty_of_isProbabilityMeasure (P 1)
  have hB_nn : 0 ≤ B := by have := (abs_nonneg _).trans (hbound 1 ω₁); norm_num at this; linarith
  have hsqrt {n : ℕ} (hn : 1 ≤ n) (ω : Ω n) :
      |√(n : ℝ) * (θ_corr n ω - θ_hat n ω)| ≤ B / (2 * √(n : ℝ)) := by
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩; have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hbound n ω) (Real.sqrt_nonneg _)).trans_eq
      (by field_simp [hn0.ne']; rw [Real.sq_sqrt hn0.le]; ring)
  have ht0 : Tendsto (fun n : ℕ ↦ B / (2 * √(n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop <| Tendsto.const_mul_atTop zero_lt_two
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨⟨B / 2 + 1, by linarith, eventually_atTop.mpr ⟨1, fun n hn ↦
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    measureReal_setOf_eq_zero _ fun ω (hω : _ < _) ↦ not_lt_of_ge ((hbound n ω).trans
      (by rw [show B / (2 * (n : ℝ)) = (B / 2) / n by ring]; gcongr; linarith)) hω⟩⟩,
    fun ω ↦ isBigO_iff.mpr ⟨B / 2, eventually_atTop.mpr ⟨1, fun n hn ↦
      have : NeZero n := ⟨Nat.ne_of_gt hn⟩
      by simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
        using (hbound n (ω n)).trans_eq (by ring)⟩⟩,
    fun ω ↦ (tendsto_zero_iff_abs_tendsto_zero _).mpr <| squeeze_zero' (Eventually.of_forall
      fun _ ↦ abs_nonneg _) (eventually_atTop.mpr ⟨1, fun n hn ↦ hsqrt hn (ω n)⟩) ht0,
    fun ε hε ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ge_atTop 1, ht0.eventually (gt_mem_nhds hε)] with n hn hlt
      exact (measureReal_setOf_eq_zero _ fun ω (hω : ε ≤ _) ↦
        not_lt_of_ge hω ((hsqrt hn ω).trans_lt hlt)).symm⟩

/-- General asymptotic equivalence from `θ_corr - θ_hat = C / (2 * n)`. -/
theorem asymp_equiv_of_eq_div {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {θ_hat θ_corr : (n : ℕ) → Ω n → ℝ} {C : ℝ}
    (hdiff : ∀ (n : ℕ) [NeZero n] (ω : Ω n), θ_corr n ω - θ_hat n ω = C / (2 * (n : ℝ))) :
    (∀ (n : ℕ) [NeZero n] (ω : Ω n), |θ_corr n ω - θ_hat n ω| = |C| / (2 * (n : ℝ))) ∧
      (∃ M > (0 : ℝ), ∀ᶠ n in atTop, (P n).real {ω | M / n < |θ_corr n ω - θ_hat n ω|} = 0) ∧
      (∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦ (P n).real
        {ω | ε ≤ (n : ℝ) * |(θ_corr n ω - θ_hat n ω) - C / (2 * (n : ℝ))|}) atTop (𝓝 0)) ∧
      (∀ ω : ∀ n, Ω n, (fun n ↦ θ_corr n (ω n) - θ_hat n (ω n)) =O[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹)
      ∧ (∀ ω : ∀ n, Ω n, Tendsto (fun n : ℕ ↦ √n * (θ_corr n (ω n) - θ_hat n (ω n))) atTop (𝓝 0))
      ∧ (∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |√n * (θ_corr n ω - θ_hat n ω)|})
          atTop (𝓝 0)) := by
  have habs (n : ℕ) [NeZero n] (ω : Ω n) : |θ_corr n ω - θ_hat n ω| = |C| / (2 * (n : ℝ)) := by
    rw [hdiff n ω, abs_div, abs_of_nonneg (a := 2 * (n : ℝ)) (by positivity)]
  obtain ⟨hOp, hO, hdet, hprob⟩ := asymp_equiv_of_abs_le_div (P := P) fun n _ ω ↦ (habs n ω).le
  exact ⟨habs, hOp, fun ε hε ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    (measureReal_setOf_eq_zero (P n) fun ω (hω : ε ≤ _) ↦ not_le_of_gt hε <| hω.trans_eq <| by
      rw [hdiff n ω, sub_self, abs_zero, mul_zero]).symm⟩), hO, hdet, hprob⟩

/-- Fixed-space `TendstoInMeasure` convergence `√n * (θ_corr - θ_hat) → 0`. -/
lemma tendstoInMeasure_sqrt_mul_sub_of_abs_le_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ_hat θ_corr : ℕ → Ω → ℝ} {B : ℝ}
    (hbound : ∀ (n : ℕ) [NeZero n] (ω : Ω), |θ_corr n ω - θ_hat n ω| ≤ B / (2 * (n : ℝ))) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_corr n ω - θ_hat n ω)) atTop 0 :=
  tendstoInMeasure_of_tendsto_measureReal fun ε hε ↦ by simpa only [Pi.zero_apply, sub_zero] using
    (asymp_equiv_of_abs_le_div (P := fun _ : ℕ ↦ P) hbound).2.2.2 ε hε

/-- Varying-space `TendstoInDistribution` convergence `√n * (θ_corr - θ_hat) → 0`. -/
lemma tendstoInDistribution_sqrt_mul_sub_zero_of_abs_le_div {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {θ_hat θ_corr : (n : ℕ) → Ω n → ℝ} {B : ℝ}
    (hmeas : ∀ n, AEMeasurable (fun ω ↦ θ_corr n ω - θ_hat n ω) (P n))
    (hbound : ∀ (n : ℕ) [NeZero n] (ω : Ω n), |θ_corr n ω - θ_hat n ω| ≤ B / (2 * (n : ℝ))) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_corr n ω - θ_hat n ω))
      atTop (fun _ : Ω' ↦ (0 : ℝ)) P P' :=
  tendstoInDistribution_of_tendsto_measure_dist_ge
    ⟨fun _ ↦ aemeasurable_const, aemeasurable_const, tendsto_const_nhds.congr fun n ↦
      ProbabilityMeasure.toMeasure_injective <| by
        change P'.map (fun _ ↦ (0 : ℝ)) = (P n).map (fun _ ↦ (0 : ℝ))
        simp only [Measure.map_const, measure_univ, one_smul]⟩
    (fun n ↦ (hmeas n).const_mul _) fun ε hε ↦ by simpa only [dist_zero_right, Real.norm_eq_abs]
      using (asymp_equiv_of_abs_le_div (P := P) hbound).2.2.2 ε hε

/-- Asymptotic equivalence predicate for `(θ_hat, θ_corr)`. -/
@[expose] def EstimatorAsympEquiv {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (θ_hat θ_corr : (n : ℕ) → Ω n → ℝ) (B C : ℝ) : Prop :=
  (∀ (n : ℕ) [NeZero n] (ω : Ω n),
    |θ_corr n ω - θ_hat n ω| ≤ B / (2 * n) ∧ |θ_corr n ω - θ_hat n ω| = |C| / (2 * n)) ∧
  (∃ M > 0, ∀ᶠ n in atTop, (P n).real {ω | M / n < |θ_corr n ω - θ_hat n ω|} = 0) ∧
  (∀ ω : ∀ n, Ω n, (fun n ↦ θ_corr n (ω n) - θ_hat n (ω n)) =O[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹) ∧
  (∀ ω : ∀ n, Ω n, Tendsto (fun n : ℕ ↦ √n * (θ_corr n (ω n) - θ_hat n (ω n))) atTop (𝓝 0)) ∧
  ∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |√n * (θ_corr n ω - θ_hat n ω)|}) atTop (𝓝 0)

/-- Definitional unfolding of `EstimatorAsympEquiv`. -/
lemma EstimatorAsympEquiv_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (θ_hat θ_corr : (n : ℕ) → Ω n → ℝ) (B C : ℝ) :
    EstimatorAsympEquiv P θ_hat θ_corr B C = ((∀ (n : ℕ) [NeZero n] (ω : Ω n),
      |θ_corr n ω - θ_hat n ω| ≤ B / (2 * n) ∧ |θ_corr n ω - θ_hat n ω| = |C| / (2 * n)) ∧
      (∃ M > 0, ∀ᶠ n in atTop, (P n).real {ω | M / n < |θ_corr n ω - θ_hat n ω|} = 0) ∧
      (∀ ω : ∀ n, Ω n, (fun n ↦ θ_corr n (ω n) - θ_hat n (ω n)) =O[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹)
      ∧ (∀ ω : ∀ n, Ω n, Tendsto (fun n : ℕ ↦ √n * (θ_corr n (ω n) - θ_hat n (ω n))) atTop (𝓝 0))
      ∧ ∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |√n * (θ_corr n ω - θ_hat n ω)|})
          atTop (𝓝 0)) := rfl

private lemma thm_asymp_spec {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {α β : Type*}
    (XY : ∀ (n : ℕ), [NeZero n] → Fin n → Ω n → α × β)
    (f_hat f_corr : ∀ {n : ℕ} [NeZero n], (Fin n → α × β) → ℝ) {B C : ℝ}
    (hdiff : ∀ {n : ℕ} [NeZero n] (xy : Fin n → α × β), f_corr xy - f_hat xy = C / (2 * (n : ℝ)))
    (hbound : ∀ {n : ℕ} [NeZero n] (xy : Fin n → α × β),
      |f_corr xy - f_hat xy| ≤ B / (2 * (n : ℝ))) :
    EstimatorAsympEquiv P
      (fun n ω ↦ if hn : n = 0 then 0 else let _ : NeZero n := ⟨hn⟩; f_hat (fun k ↦ XY n k ω))
      (fun n ω ↦ if hn : n = 0 then 0 else let _ : NeZero n := ⟨hn⟩; f_corr (fun k ↦ XY n k ω))
      B C :=
  let ⟨habs, hOp, _, hO, hdet, hprob⟩ := asymp_equiv_of_eq_div (P := P) (C := C)
    fun n _ ω ↦ by simp only [NeZero.ne n, ↓reduceDIte]; exact hdiff _
  ⟨fun n _ ω ↦ ⟨by simp only [NeZero.ne n, ↓reduceDIte]; exact hbound _, habs n ω⟩,
    hOp, hO, hdet, hprob⟩

/-- Asymptotic equivalence for joint entropy. -/
theorem thm_asymp_joint {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β]
    (XY : ∀ (n : ℕ), [NeZero n] → Fin n → Ω n → α × β) :
    let θh : (n : ℕ) → Ω n → ℝ := fun n ω ↦
      if hn : n = 0 then 0 else let _ : NeZero n := ⟨hn⟩; plugInJointEntropy (fun k ↦ XY n k ω)
    let θc : (n : ℕ) → Ω n → ℝ := fun n ω ↦
      if hn : n = 0 then 0 else let _ : NeZero n := ⟨hn⟩; corrJointEntropy (fun k ↦ XY n k ω)
    EstimatorAsympEquiv P θh θc (asympEquivMaxConst α β)
      ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) - 1) :=
  thm_asymp_spec XY _ _ corrJointEntropy_sub_plugIn
    fun x ↦ (abs_corrJointEntropy_sub_plugIn_le x).2

/-- Asymptotic equivalence for conditional entropy. -/
theorem thm_asymp_cond {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β]
    (XY : ∀ (n : ℕ), [NeZero n] → Fin n → Ω n → α × β) :
    let θh : (n : ℕ) → Ω n → ℝ := fun n ω ↦
      if hn : n = 0 then 0 else let _ : NeZero n := ⟨hn⟩; plugInCondEntropy (fun k ↦ XY n k ω)
    let θc : (n : ℕ) → Ω n → ℝ := fun n ω ↦
      if hn : n = 0 then 0 else let _ : NeZero n := ⟨hn⟩; corrCondEntropy (fun k ↦ XY n k ω)
    EstimatorAsympEquiv P θh θc (asympEquivMaxConst α β)
      ((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) - 1)) :=
  thm_asymp_spec XY _ _ corrCondEntropy_sub_plugIn fun x ↦ (abs_corrCondEntropy_sub_plugIn_le x).2

/-- Asymptotic equivalence for mutual information. -/
theorem thm_asymp_mi {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β]
    (XY : ∀ (n : ℕ), [NeZero n] → Fin n → Ω n → α × β) :
    let θh : (n : ℕ) → Ω n → ℝ := fun n ω ↦
      if hn : n = 0 then 0 else let _ : NeZero n := ⟨hn⟩; plugInMutualInfo (fun k ↦ XY n k ω)
    let θc : (n : ℕ) → Ω n → ℝ := fun n ω ↦
      if hn : n = 0 then 0 else let _ : NeZero n := ⟨hn⟩; corrMutualInfo (fun k ↦ XY n k ω)
    EstimatorAsympEquiv P θh θc (asympEquivMaxConst α β)
      (-(((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1))) :=
  thm_asymp_spec XY _ _ corrMutualInfo_sub_plugIn fun x ↦ (abs_corrMutualInfo_sub_plugIn_le x).2

end AsymptoticEquivalence

/-! ### Transfer of Asymptotic Properties -/

noncomputable section AsymptoticTransfer

section ConsistencyAndNormality

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)]

private lemma dist_sqrt_mul_sub (n : ℕ) (a b θ : ℝ) :
    dist (√(n : ℝ) * (a - θ)) (√(n : ℝ) * (b - θ)) = |√(n : ℝ) * (a - b)| := by
  rw [Real.dist_eq, show √(n : ℝ) * (a - θ) - √(n : ℝ) * (b - θ) = √(n : ℝ) * (a - b) by ring]

/-- `√n`-scaled convergence in probability implies unscaled convergence in probability. -/
theorem tendsto_prob_sub_of_sqrt_mul {θ_hat θ_corr : (n : ℕ) → Ω n → ℝ}
    (hdiff : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦ (P n).real
      {ω | ε ≤ |√(n : ℝ) * (θ_corr n ω - θ_hat n ω)|}) atTop (𝓝 0)) : ∀ ε > (0 : ℝ),
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |θ_corr n ω - θ_hat n ω|}) atTop (𝓝 0) :=
  fun ε hε ↦ squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ measureReal_mono fun ω (hω : ε ≤ _) ↦ by
      have := Real.one_le_sqrt.mpr (by exact_mod_cast hn : (1 : ℝ) ≤ n)
      simpa only [Set.mem_ofPred_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using
        (one_mul ε).symm.trans_le (mul_le_mul this hω hε.le (Real.sqrt_nonneg _))⟩) (hdiff ε hε)

/-- Tail-probability consistency transfer. -/
theorem transfer_consistency_prob {θ_hat θ_corr : (n : ℕ) → Ω n → ℝ} {θ : ℝ}
    (hdiff : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦ (P n).real
      {ω | ε ≤ |√(n : ℝ) * (θ_corr n ω - θ_hat n ω)|}) atTop (𝓝 0)) (hhat : ∀ ε > (0 : ℝ),
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |θ_hat n ω - θ|}) atTop (𝓝 0)) : ∀ ε > (0 : ℝ),
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |θ_corr n ω - θ|}) atTop (𝓝 0) := fun ε hε ↦ by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ (measureReal_mono (μ := P n)
    (s₁ := {ω | ε ≤ |θ_corr n ω - θ|})
    (s₂ := {ω | ε / 2 ≤ |θ_corr n ω - θ_hat n ω|} ∪ {ω | ε / 2 ≤ |θ_hat n ω - θ|})
    fun ω (hω : ε ≤ _) ↦ (le_or_gt (ε / 2) |θ_corr n ω - θ_hat n ω|).elim Or.inl fun _ ↦
      Or.inr (show ε / 2 ≤ |θ_hat n ω - θ| by linarith [abs_sub_le (θ_corr n ω) (θ_hat n ω) θ])
    ).trans (measureReal_union_le _ _)) ?_
  simpa only [add_zero] using ((tendsto_prob_sub_of_sqrt_mul (P := P) hdiff) (ε / 2)
    (half_pos hε)).add (hhat (ε / 2) (half_pos hε))

/-- Tail-probability consistency transfer under `θ_corr - θ_hat = C / (2 * n)`. -/
theorem transfer_consistency_prob_of_eq_div {θ_hat θ_corr : (n : ℕ) → Ω n → ℝ} {C θ : ℝ}
    (hdiff : ∀ (n : ℕ) [NeZero n] (ω : Ω n), θ_corr n ω - θ_hat n ω = C / (2 * (n : ℝ)))
    (hhat : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |θ_hat n ω - θ|})
      atTop (𝓝 0)) : ∀ ε > (0 : ℝ),
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |θ_corr n ω - θ|}) atTop (𝓝 0) :=
  transfer_consistency_prob (asymp_equiv_of_eq_div (P := P) hdiff).2.2.2.2.2 hhat

/-- Fixed-space `TendstoInMeasure` consistency transfer. -/
theorem transfer_consistency_inMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {θ_hat θ_corr : ℕ → Ω₀ → ℝ} {θ : ℝ}
    (hdiff : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦
      P₀.real {ω | ε ≤ |√(n : ℝ) * (θ_corr n ω - θ_hat n ω)|}) atTop (𝓝 0))
    (hhat : TendstoInMeasure P₀ θ_hat atTop (fun _ ↦ θ)) :
    TendstoInMeasure P₀ θ_corr atTop (fun _ ↦ θ) :=
  tendstoInMeasure_of_tendsto_measureReal (transfer_consistency_prob (P := fun _ : ℕ ↦ P₀) hdiff
    fun ε hε ↦ by
      simpa only [Function.comp_def, ENNReal.toReal_zero, Real.dist_eq, Measure.real_def]
        using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          (tendstoInMeasure_iff_dist.mp hhat ε hε))

/-- Fixed-space `TendstoInMeasure` consistency transfer under `θ_corr - θ_hat = C / (2 * n)`. -/
theorem transfer_consistency_inMeasure_of_eq_div {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {θ_hat θ_corr : ℕ → Ω₀ → ℝ} {C θ : ℝ}
    (hdiff : ∀ (n : ℕ) [NeZero n] (ω : Ω₀), θ_corr n ω - θ_hat n ω = C / (2 * (n : ℝ)))
    (hhat : TendstoInMeasure P₀ θ_hat atTop (fun _ ↦ θ)) :
    TendstoInMeasure P₀ θ_corr atTop (fun _ ↦ θ) :=
  transfer_consistency_inMeasure (asymp_equiv_of_eq_div (P := fun _ ↦ P₀) hdiff).2.2.2.2.2 hhat

/-- Almost sure consistency transfer when `θ_corr - θ_hat → 0` a.s. -/
theorem transfer_consistency_ae {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {θ_hat θ_corr : ℕ → Ω₀ → ℝ} {θ : ℝ}
    (hdiff : ∀ᵐ ω ∂P₀, Tendsto (fun n : ℕ ↦ θ_corr n ω - θ_hat n ω) atTop (𝓝 0))
    (hhat : ∀ᵐ ω ∂P₀, Tendsto (fun n : ℕ ↦ θ_hat n ω) atTop (𝓝 θ)) :
    ∀ᵐ ω ∂P₀, Tendsto (fun n : ℕ ↦ θ_corr n ω) atTop (𝓝 θ) := by
  filter_upwards [hdiff, hhat] with ω h₁ h₂; simpa only [add_sub_cancel, add_zero] using h₂.add h₁

/-- Almost sure consistency transfer when `θ_corr - θ_hat = C / (2 * n)`. -/
theorem transfer_consistency_ae_of_eq_div {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {θ_hat θ_corr : ℕ → Ω₀ → ℝ} {C θ : ℝ}
    (hdiff : ∀ (n : ℕ) [NeZero n] (ω : Ω₀), θ_corr n ω - θ_hat n ω = C / (2 * (n : ℝ)))
    (hhat : ∀ᵐ ω ∂P₀, Tendsto (fun n : ℕ ↦ θ_hat n ω) atTop (𝓝 θ)) :
    ∀ᵐ ω ∂P₀, Tendsto (fun n : ℕ ↦ θ_corr n ω) atTop (𝓝 θ) :=
  transfer_consistency_ae (ae_of_all P₀ fun ω ↦ (tendsto_const_nhds.div_atTop
    (Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop)).congr'
    (eventually_atTop.mpr ⟨1, fun n hn ↦
      have : NeZero n := ⟨Nat.ne_of_gt hn⟩; (hdiff n ω).symm⟩)) hhat

/-- Distributional transfer: `√n * (θ_corr - θ) →_d W`. -/
theorem transfer_tendstoInDistribution {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {θ_hat θ_corr : (n : ℕ) → Ω n → ℝ} {θ : ℝ} {W : Ω' → ℝ}
    (hdiff : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦ (P n).real
      {ω | ε ≤ |√(n : ℝ) * (θ_corr n ω - θ_hat n ω)|}) atTop (𝓝 0))
    (hcorr : ∀ n, AEMeasurable (θ_corr n) (P n))
    (hhat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ)) atTop W P P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_corr n ω - θ)) atTop W P P' :=
  tendstoInDistribution_of_tendsto_measure_dist_ge hhat
    (fun n ↦ ((hcorr n).sub_const θ).const_mul _)
    fun ε hε ↦ by simpa only [dist_sqrt_mul_sub] using hdiff ε hε

/-- Asymptotic normality transfer. -/
theorem transfer_asymptotic_normality {v : ℝ≥0} {θ_hat θ_corr : (n : ℕ) → Ω n → ℝ} {θ : ℝ}
    (hdiff : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦ (P n).real
      {ω | ε ≤ |√(n : ℝ) * (θ_corr n ω - θ_hat n ω)|}) atTop (𝓝 0))
    (hcorr : ∀ n, AEMeasurable (θ_corr n) (P n))
    (hhat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 v)) : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_corr n ω - θ)) atTop (id : ℝ → ℝ) P (gaussianReal 0 v) :=
  transfer_tendstoInDistribution hdiff hcorr hhat

/-- Asymptotic normality transfer specialized to `θ_corr - θ_hat = C / (2 * n)`. -/
theorem transfer_asymptotic_normality_of_eq_div {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {θ_hat θ_corr : (n : ℕ) → Ω n → ℝ}
    {C θ : ℝ} {W : Ω' → ℝ}
    (hdiff : ∀ (n : ℕ) [NeZero n] (ω : Ω n), θ_corr n ω - θ_hat n ω = C / (2 * (n : ℝ)))
    (hhat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ)) atTop W P P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_corr n ω - θ)) atTop W P P' :=
  tendstoInDistribution_of_tendsto_measure_dist_ge hhat (fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [aemeasurable_const]
    · have : NeZero n := ⟨hn⟩
      exact ((hhat.forall_aemeasurable n).add_const (√(n : ℝ) * (C / (2 * n)))).congr <|
        Eventually.of_forall fun ω ↦ by rw [← hdiff n ω]; ring) fun ε hε ↦ by
    simpa only [dist_sqrt_mul_sub] using (asymp_equiv_of_eq_div (P := P) hdiff).2.2.2.2.2 ε hε

end ConsistencyAndNormality

section VarianceEstimationAndCI

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)]

/-- Square-root consistency: if `σ_hat_sq →_P σ ^ 2` with `0 < σ`, then `√(σ_hat_sq) →_P σ`. -/
theorem tendsto_prob_sqrt_of_sq {σ_hat_sq : (n : ℕ) → Ω n → ℝ} {σ : ℝ} (hσ_pos : 0 < σ)
    (hσ_sq : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |σ_hat_sq n ω - σ ^ 2|})
      atTop (𝓝 0)) : ∀ ε > (0 : ℝ),
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |√(σ_hat_sq n ω) - σ|}) atTop (𝓝 0) :=
  fun ε hε ↦ squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono
    fun ω (hω : ε ≤ _) ↦ le_of_not_gt fun (hlt : |σ_hat_sq n ω - σ ^ 2| < _) ↦ by
      have hp : 0 < σ_hat_sq n ω := by
        linarith [(abs_lt.mp (hlt.trans_le (min_le_left _ _))).1, sq_pos_of_pos hσ_pos]
      have hm : |√(σ_hat_sq n ω) - σ| * (√(σ_hat_sq n ω) + σ) = |σ_hat_sq n ω - σ ^ 2| := by
        rw [← abs_of_pos (add_pos (Real.sqrt_pos.mpr hp) hσ_pos), ← abs_mul]
        congr 1; nlinarith [Real.sq_sqrt hp.le]
      nlinarith [(mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _))
        (abs_nonneg _)).trans_eq hm, hlt.trans_le (min_le_right (σ ^ 2 / 2) (ε * σ))])
    (hσ_sq (min (σ ^ 2 / 2) (ε * σ)) (lt_min (by positivity) (mul_pos hε hσ_pos)))

/-- Studentized Gaussian convergence from a consistent scale estimator `σ_hat →_P σ > 0`. -/
theorem tendstoInDistribution_studentized_of_sigma_consistent {Ω' Ω'' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace Ω'']
    {P'' : Measure Ω''} [IsProbabilityMeasure P''] {θ_hat σ_hat : (n : ℕ) → Ω n → ℝ}
    {θ σ : ℝ} {W : Ω' → ℝ} {Z₀ : Ω'' → ℝ} (hσ_pos : 0 < σ)
    (hhat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ)) atTop W P P')
    (hW : HasLaw W (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P'') (hσ_meas : ∀ n, AEMeasurable (σ_hat n) (P n))
    (hσ : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |σ_hat n ω - σ|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ) / σ_hat n ω)
      atTop Z₀ P P'' :=
  tendstoInDistribution_div_gaussianReal_std hσ_pos hhat hW hZ₀ hσ_meas hσ

private lemma transfer_var_aux {Ω' Ω'' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {θ_hat θ_corr σ_hat_sq : (n : ℕ) → Ω n → ℝ} {θ σ : ℝ}
    {W : Ω' → ℝ} {Z₀ : Ω'' → ℝ} (hσ_pos : 0 < σ)
    (hhat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ)) atTop W P P')
    (hc : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_corr n ω - θ)) atTop W P P')
    (hW : HasLaw W (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P'') (hσ_meas : ∀ n, AEMeasurable (σ_hat_sq n) (P n))
    (hσ_sq : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |σ_hat_sq n ω - σ ^ 2|})
      atTop (𝓝 0)) : (∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦
        (P n).real {ω | ε ≤ |√(σ_hat_sq n ω) - σ|}) atTop (𝓝 0)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √n * (θ_hat n ω - θ) / √(σ_hat_sq n ω))
        atTop Z₀ P P'' ∧ TendstoInDistribution
        (fun (n : ℕ) ω ↦ √n * (θ_corr n ω - θ) / √(σ_hat_sq n ω)) atTop Z₀ P P'' :=
  let hsp := tendsto_prob_sqrt_of_sq (P := P) hσ_pos hσ_sq
  let hsm n := Real.continuous_sqrt.measurable.comp_aemeasurable (hσ_meas n)
  ⟨hsp, tendstoInDistribution_studentized_of_sigma_consistent hσ_pos hhat hW hZ₀ hsm hsp,
    tendstoInDistribution_studentized_of_sigma_consistent hσ_pos hc hW hZ₀ hsm hsp⟩

/-- Variance estimation and Studentized convergence transfer. -/
theorem transfer_variance_estimation {Ω' Ω'' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {θ_hat θ_corr σ_hat_sq : (n : ℕ) → Ω n → ℝ} {θ σ : ℝ}
    {W : Ω' → ℝ} {Z₀ : Ω'' → ℝ} (hσ_pos : 0 < σ) (hdiff : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦
      (P n).real {ω | ε ≤ |√(n : ℝ) * (θ_corr n ω - θ_hat n ω)|}) atTop (𝓝 0))
    (hcorr : ∀ n, AEMeasurable (θ_corr n) (P n))
    (hhat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ)) atTop W P P')
    (hW : HasLaw W (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P'') (hσ_meas : ∀ n, AEMeasurable (σ_hat_sq n) (P n))
    (hσ_sq : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |σ_hat_sq n ω - σ ^ 2|})
      atTop (𝓝 0)) : (∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦
        (P n).real {ω | ε ≤ |√(σ_hat_sq n ω) - σ|}) atTop (𝓝 0)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √n * (θ_hat n ω - θ) / √(σ_hat_sq n ω))
        atTop Z₀ P P'' ∧ TendstoInDistribution
        (fun (n : ℕ) ω ↦ √n * (θ_corr n ω - θ) / √(σ_hat_sq n ω)) atTop Z₀ P P'' :=
  transfer_var_aux hσ_pos hhat
    (transfer_tendstoInDistribution hdiff hcorr hhat) hW hZ₀ hσ_meas hσ_sq

/-- Variance estimation transfer specialized to `θ_corr - θ_hat = C / (2 * n)`. -/
theorem transfer_variance_estimation_of_eq_div {Ω' Ω'' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {θ_hat θ_corr σ_hat_sq : (n : ℕ) → Ω n → ℝ} {C θ σ : ℝ}
    {W : Ω' → ℝ} {Z₀ : Ω'' → ℝ} (hσ_pos : 0 < σ)
    (hdiff : ∀ (n : ℕ) [NeZero n] (ω : Ω n), θ_corr n ω - θ_hat n ω = C / (2 * (n : ℝ)))
    (hhat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ)) atTop W P P')
    (hW : HasLaw W (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P'') (hσ_meas : ∀ n, AEMeasurable (σ_hat_sq n) (P n))
    (hσ_sq : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |σ_hat_sq n ω - σ ^ 2|})
      atTop (𝓝 0)) : (∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦
        (P n).real {ω | ε ≤ |√(σ_hat_sq n ω) - σ|}) atTop (𝓝 0)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √n * (θ_hat n ω - θ) / √(σ_hat_sq n ω))
        atTop Z₀ P P'' ∧ TendstoInDistribution
        (fun (n : ℕ) ω ↦ √n * (θ_corr n ω - θ) / √(σ_hat_sq n ω)) atTop Z₀ P P'' :=
  transfer_var_aux hσ_pos hhat
    (transfer_asymptotic_normality_of_eq_div hdiff hhat) hW hZ₀ hσ_meas hσ_sq

/-- Positivity and CDF properties of `stdNormalQuantile (1 - α / 2)` for `α ∈ (0, 1)`. -/
lemma stdNormalQuantile_one_sub_half_pos {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < stdNormalQuantile (1 - α / 2) ∧
      cdf (gaussianReal 0 1) (stdNormalQuantile (1 - α / 2)) = 1 - α / 2 ∧
      cdf (gaussianReal 0 1) (-stdNormalQuantile (1 - α / 2)) = α / 2 :=
  let hm : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  let hc := cdf_gaussianReal_stdNormalQuantile hm.1 hm.2
  ⟨stdNormalQuantile_one_half ▸ strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ hm
    (by linarith [hα.2]), hc, by rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, hc]; ring⟩

private lemma map_real_of_aemeasurable {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : Measure Ω₀)
    {f : Ω₀ → ℝ} (hf : AEMeasurable f μ) {s : Set ℝ} (hs : MeasurableSet s) :
    (μ.map f).real s = μ.real (f ⁻¹' s) := by
  rw [Measure.real_def, Measure.map_apply_of_aemeasurable hf hs]; rfl

private lemma tendsto_prob_le_stdNormal {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {T : (n : ℕ) → Ω n → ℝ} {Z₀ : Ω'' → ℝ}
    (hT : TendstoInDistribution T atTop Z₀ P P'') (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P'')
    (x : ℝ) : Tendsto (fun n : ℕ ↦ (P n).real {ω | T n ω ≤ x}) atTop
      (𝓝 (cdf (gaussianReal 0 1) x)) := by
  have : NullSingletonClass (P''.map Z₀) :=
    hZ₀.map_eq.symm ▸ nullSingletonClass_gaussianReal one_ne_zero
  rw [show cdf (gaussianReal 0 1) x = P''.real {ω' | Z₀ ω' ≤ x} by
    rw [show {ω' | Z₀ ω' ≤ x} = Z₀ ⁻¹' Set.Iic x from rfl,
      ← map_real_of_aemeasurable P'' hZ₀.aemeasurable measurableSet_Iic, hZ₀.map_eq, cdf_eq_real]]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦
    (Real.norm_eq_abs _).trans_le <| le_csSup (bddAbove_range_abs_measureReal_le_sub (P n) P''
      (T n) Z₀) ⟨x, rfl⟩) ((tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
        hT.forall_aemeasurable hZ₀.aemeasurable).mp hT)

/-- Symmetric two-sided standard normal quantile coverage for `T n →_d N(0, 1)`. -/
lemma tendsto_measureReal_Icc_stdNormalQuantile_of_tendstoInDistribution {Ω'' : Type*}
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {T : (n : ℕ) → Ω n → ℝ} {Z₀ : Ω'' → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hT : TendstoInDistribution T atTop Z₀ P P'') (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P'') :
    let z := stdNormalQuantile (1 - α / 2)
    Tendsto (fun n : ℕ ↦ (P n).real {ω | -z ≤ T n ω ∧ T n ω ≤ z}) atTop (𝓝 (1 - α)) := by
  intro z; have hz := stdNormalQuantile_one_sub_half_pos hα
  have hnl : HasLaw (fun ω'' ↦ -Z₀ ω'') (gaussianReal 0 1) P'' :=
    (⟨continuous_neg.measurable.aemeasurable, by rw [gaussianReal_map_neg, neg_zero]⟩ :
      HasLaw (-·) (gaussianReal 0 1) (gaussianReal 0 1)).comp hZ₀
  have heq (n : ℕ) : (P n).real {ω | -z ≤ T n ω ∧ T n ω ≤ z} =
      (P n).real {ω | T n ω ≤ z} - (1 - (P n).real {ω | -T n ω ≤ z}) := by
    have mR {s : Set ℝ} (hs : MeasurableSet s) :=
      map_real_of_aemeasurable (P n) (hT.forall_aemeasurable n) hs
    rw [show {ω | -z ≤ T n ω ∧ T n ω ≤ z} = T n ⁻¹' (Set.Iic z \ Set.Iio (-z)) by
        ext ω; simp [and_comm], ← mR (measurableSet_Iic.diff measurableSet_Iio),
      measureReal_sdiff (fun _ hx ↦ le_trans (le_of_lt hx) (neg_le_self hz.1.le))
        measurableSet_Iio (measure_ne_top _ _), mR measurableSet_Iic,
      show Set.Iio (-z) = (Neg.neg ⁻¹' Set.Iic z)ᶜ by ext x; simp [lt_neg],
      probReal_compl_eq_one_sub (continuous_neg.measurable measurableSet_Iic),
      mR (continuous_neg.measurable measurableSet_Iic)]; rfl
  simp_rw [heq]; exact (show 1 - α = (1 - α / 2) - (1 - (1 - α / 2)) by ring) ▸
    (hz.2.1 ▸ tendsto_prob_le_stdNormal hT hZ₀ z).sub ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hz.2.1 ▸ tendsto_prob_le_stdNormal (hT.continuous_comp continuous_neg) hnl z))

private lemma ci_mem_Icc_iff_abs_le {θ_hat θ σ_hat z n_real : ℝ} (hσ : 0 < σ_hat)
    (hn : 0 < n_real) : θ ∈ Set.Icc (θ_hat - z * σ_hat / n_real) (θ_hat + z * σ_hat / n_real) ↔
      -z ≤ n_real * (θ_hat - θ) / σ_hat ∧ n_real * (θ_hat - θ) / σ_hat ≤ z := by
  rw [Set.mem_Icc, le_div_iff₀ hσ, div_le_iff₀ hσ, sub_le_comm, le_div_iff₀ hn,
    ← sub_le_iff_le_add', le_div_iff₀ hn]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma abs_measureReal_sub_le_of_sdiff {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : Measure Ω₀)
    [IsFiniteMeasure μ] {S₁ S₂ E : Set Ω₀} (h1 : S₁ \ S₂ ⊆ E) (h2 : S₂ \ S₁ ⊆ E) :
    |μ.real S₁ - μ.real S₂| ≤ μ.real E :=
  have hs (A B : Set Ω₀) (h : A \ B ⊆ E) : μ.real A ≤ μ.real B + μ.real E :=
    (measureReal_mono fun x hx ↦ (Classical.em (x ∈ B)).elim Or.inl
      fun hb ↦ Or.inr (h ⟨hx, hb⟩)).trans (measureReal_union_le B E)
  abs_sub_le_iff.mpr ⟨by linarith [hs S₁ S₂ h1], by linarith [hs S₂ S₁ h2]⟩

private lemma tendsto_abs_ci_sub_stud {θ_hat σ_hat : (n : ℕ) → Ω n → ℝ} {θ σ z : ℝ}
    (hσ_pos : 0 < σ) (hσ : ∀ ε > (0 : ℝ),
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |σ_hat n ω - σ|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ |(P n).real {ω | θ ∈ Set.Icc (θ_hat n ω - z * σ_hat n ω / √(n : ℝ))
        (θ_hat n ω + z * σ_hat n ω / √(n : ℝ))} - (P n).real
        {ω | -z ≤ √(n : ℝ) * (θ_hat n ω - θ) / σ_hat n ω ∧
          √(n : ℝ) * (θ_hat n ω - θ) / σ_hat n ω ≤ z}|) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) (eventually_atTop.mpr ⟨1, fun n hn ↦
    have hsqrt : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hsub {A B : Set (Ω n)} (h : ∀ {ω}, 0 < σ_hat n ω → ω ∈ A → ω ∈ B)
        (ω : Ω n) (hA : ω ∈ A) (hnB : ω ∉ B) : σ ≤ |σ_hat n ω - σ| :=
      (lt_or_ge 0 (σ_hat n ω)).elim (fun hp ↦ absurd (h hp hA) hnB) fun _ ↦
        (by linarith : σ ≤ σ - σ_hat n ω).trans (abs_sub_comm (σ_hat n ω) σ ▸ le_abs_self _)
    abs_measureReal_sub_le_of_sdiff (P n)
      (fun _ ⟨h1, h2⟩ ↦ hsub (fun hp ↦ (ci_mem_Icc_iff_abs_le hp hsqrt).mp) _ h1 h2)
      (fun _ ⟨h1, h2⟩ ↦ hsub (fun hp ↦ (ci_mem_Icc_iff_abs_le hp hsqrt).mpr) _ h1 h2)⟩)
    (hσ σ hσ_pos)

/-- Asymptotic confidence interval coverage for the plug-in estimator `[θ_hat ± z σ_hat / √n]`. -/
theorem tendsto_measureReal_mem_Icc_ci_plugIn {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {θ_hat σ_hat : (n : ℕ) → Ω n → ℝ} {θ σ α : ℝ} {W : Ω' → ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hσ_pos : 0 < σ)
    (hhat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ)) atTop W P P')
    (hW : HasLaw W (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (hσ_meas : ∀ n, AEMeasurable (σ_hat n) (P n)) (hσ : ∀ ε > (0 : ℝ),
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |σ_hat n ω - σ|}) atTop (𝓝 0)) :
    let z := stdNormalQuantile (1 - α / 2)
    Tendsto (fun n : ℕ ↦ (P n).real {ω | θ ∈ Set.Icc (θ_hat n ω - z * σ_hat n ω / √(n : ℝ))
      (θ_hat n ω + z * σ_hat n ω / √(n : ℝ))}) atTop (𝓝 (1 - α)) := by
  intro z
  have hcov := tendsto_measureReal_Icc_stdNormalQuantile_of_tendstoInDistribution hα
    (tendstoInDistribution_studentized_of_sigma_consistent hσ_pos hhat hW
      (HasLaw.id (μ := gaussianReal 0 1)) hσ_meas hσ) (HasLaw.id (μ := gaussianReal 0 1))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦
    (Real.norm_eq_abs _).trans_le (abs_sub_le _ ((P n).real {ω | -z ≤ √(n : ℝ) *
      (θ_hat n ω - θ) / σ_hat n ω ∧ √(n : ℝ) * (θ_hat n ω - θ) / σ_hat n ω ≤ z}) _)) ?_)
  simpa only [add_zero, Real.norm_eq_abs] using (tendsto_abs_ci_sub_stud (θ_hat := θ_hat)
    (θ := θ) (z := z) hσ_pos hσ).add (tendsto_iff_norm_sub_tendsto_zero.mp hcov)

/-- Asymptotic confidence interval coverage for `[θ_corr ± z σ_hat / √n]`. -/
theorem tendsto_measureReal_mem_Icc_ci_corr {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {θ_hat θ_corr σ_hat : (n : ℕ) → Ω n → ℝ} {θ σ α : ℝ} {W : Ω' → ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hσ_pos : 0 < σ) (hdiff : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦
      (P n).real {ω | ε ≤ |√(n : ℝ) * (θ_corr n ω - θ_hat n ω)|}) atTop (𝓝 0))
    (hcorr : ∀ n, AEMeasurable (θ_corr n) (P n))
    (hhat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ)) atTop W P P')
    (hW : HasLaw W (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (hσ_meas : ∀ n, AEMeasurable (σ_hat n) (P n)) (hσ : ∀ ε > (0 : ℝ),
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |σ_hat n ω - σ|}) atTop (𝓝 0)) :
    let z := stdNormalQuantile (1 - α / 2)
    Tendsto (fun n : ℕ ↦ (P n).real {ω | θ ∈ Set.Icc (θ_corr n ω - z * σ_hat n ω / √n)
      (θ_corr n ω + z * σ_hat n ω / √n)}) atTop (𝓝 (1 - α)) :=
  tendsto_measureReal_mem_Icc_ci_plugIn hα hσ_pos
    (transfer_tendstoInDistribution hdiff hcorr hhat) hW hσ_meas hσ

/-- Asymptotic confidence interval coverage for `θ_corr` under `θ_corr - θ_hat = C / (2 * n)`. -/
theorem tendsto_measureReal_mem_Icc_ci_corr_of_eq_div {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {θ_hat θ_corr σ_hat : (n : ℕ) → Ω n → ℝ}
    {C θ σ α : ℝ} {W : Ω' → ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hσ_pos : 0 < σ)
    (hdiff : ∀ (n : ℕ) [NeZero n] (ω : Ω n), θ_corr n ω - θ_hat n ω = C / (2 * (n : ℝ)))
    (hhat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ)) atTop W P P')
    (hW : HasLaw W (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (hσ_meas : ∀ n, AEMeasurable (σ_hat n) (P n)) (hσ : ∀ ε > (0 : ℝ),
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |σ_hat n ω - σ|}) atTop (𝓝 0)) :
    let z := stdNormalQuantile (1 - α / 2)
    Tendsto (fun n : ℕ ↦ (P n).real {ω | θ ∈ Set.Icc (θ_corr n ω - z * σ_hat n ω / √n)
      (θ_corr n ω + z * σ_hat n ω / √n)}) atTop (𝓝 (1 - α)) :=
  tendsto_measureReal_mem_Icc_ci_plugIn hα hσ_pos
    (transfer_asymptotic_normality_of_eq_div hdiff hhat) hW hσ_meas hσ

private lemma ci_xor_mem_bnd {θ_₁ θ_₂ θ σ_hat z n_real δ : ℝ} (hσ : 0 < σ_hat) (hn : 0 < n_real)
    (hab : |n_real * (θ_₁ - θ) / σ_hat - n_real * (θ_₂ - θ) / σ_hat| < δ)
    (h1 : θ ∈ Set.Icc (θ_₁ - z * σ_hat / n_real) (θ_₁ + z * σ_hat / n_real))
    (h2 : θ ∉ Set.Icc (θ_₂ - z * σ_hat / n_real) (θ_₂ + z * σ_hat / n_real)) :
    let bnd (x : ℝ) := x ∈ Set.Icc (z - δ) (z + δ) ∨ x ∈ Set.Icc (-z - δ) (-z + δ)
    bnd (n_real * (θ_₁ - θ) / σ_hat) ∧ bnd (n_real * (θ_₂ - θ) / σ_hat) := by
  obtain ⟨_, _⟩ := abs_lt.mp hab
  have := (ci_mem_Icc_iff_abs_le hσ hn).mp h1; have hb := (ci_mem_Icc_iff_abs_le hσ hn).not.mp h2
  rcases lt_or_ge (n_real * (θ_₂ - θ) / σ_hat) (-z) with hlt | hge
  · exact ⟨Or.inr ⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩⟩
  · have : z < n_real * (θ_₂ - θ) / σ_hat := by by_contra!; exact hb ⟨hge, this⟩
    exact ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩

/-- General atomless confidence-interval coverage transfer. -/
theorem transfer_ci_coverage_of_atomless {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {θ_hat θ_corr σ_hat : (n : ℕ) → Ω n → ℝ}
    {θ σ z cov : ℝ} {Z : Ω' → ℝ} (hσ_pos : 0 < σ) (hZ_noatoms : NullSingletonClass (P'.map Z))
    (hdiff : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦
      (P n).real {ω | ε ≤ |√(n : ℝ) * (θ_corr n ω - θ_hat n ω)|}) atTop (𝓝 0))
    (hhat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ)) atTop Z P P')
    (hσ_meas : ∀ n, AEMeasurable (σ_hat n) (P n))
    (hσ : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |σ_hat n ω - σ|}) atTop (𝓝 0))
    (hcov_hat : Tendsto (fun n : ℕ ↦ (P n).real {ω | θ ∈ Set.Icc
      (θ_hat n ω - z * σ_hat n ω / √n) (θ_hat n ω + z * σ_hat n ω / √n)}) atTop (𝓝 cov)) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | θ ∈ Set.Icc (θ_corr n ω - z * σ_hat n ω / √n)
      (θ_corr n ω + z * σ_hat n ω / √n)}) atTop (𝓝 cov) := by
  let T_hat (n : ℕ) (ω : Ω n) : ℝ := √(n : ℝ) * (θ_hat n ω - θ) / σ_hat n ω
  have hT_hat := hhat.div_of_tendsto_measure_abs_sub_ge hσ_pos.ne' hσ_meas hσ
  let μZ : ProbabilityMeasure ℝ := ⟨P'.map (fun ω' ↦ Z ω' / σ), inferInstance⟩
  have : NullSingletonClass (μZ : Measure ℝ) := ⟨fun y ↦ by
    have hm : Measurable (· / σ) := measurable_id.div_const σ
    rw [show (μZ : Measure ℝ) {y} = ((P'.map Z).map (· / σ)) {y} from congrArg (· {y})
      (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hhat.aemeasurable_limit).symm,
      Measure.map_apply hm (measurableSet_singleton y), show (· / σ) ⁻¹' {y} = {y * σ} by
      ext x; simp [div_eq_iff hσ_pos.ne']]
    exact measure_singleton (y * σ)⟩
  let ci (f : (n : ℕ) → Ω n → ℝ) (n : ℕ) : Set (Ω n) :=
    {ω | θ ∈ Set.Icc (f n ω - z * σ_hat n ω / √n) (f n ω + z * σ_hat n ω / √n)}
  have hcov_diff : Tendsto (fun n ↦ (P n).real (ci θ_corr n) - (P n).real (ci θ_hat n))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro η hη; have hη6 : 0 < η / 6 := by positivity
    obtain ⟨δ, hδ_pos, hev_anti⟩ :=
      ProbabilityMeasure.eventually_forall_measureReal_Icc_lt_of_tendsto (μ := μZ)
        hT_hat.tendsto hη6
    filter_upwards [eventually_ge_atTop 1, hev_anti, (hσ (σ / 2) (half_pos hσ_pos)).eventually
      (gt_mem_nhds hη6), (hdiff (δ * (σ / 2)) (mul_pos hδ_pos (half_pos hσ_pos))).eventually
      (gt_mem_nhds hη6)] with n hn h_anti h_sig h_dif
    have hsqrt : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    let B₁ := {ω | σ / 2 ≤ |σ_hat n ω - σ|}
    let B₂ := {ω | δ * (σ / 2) ≤ |√(n : ℝ) * (θ_corr n ω - θ_hat n ω)|}
    let bnd (c : ℝ) := {ω | T_hat n ω ∈ Set.Icc (c - δ) (c + δ)}
    have hE_bnd (c : ℝ) : (P n).real (bnd c) < η / 6 := (map_real_of_aemeasurable (P n)
      (hT_hat.forall_aemeasurable n) measurableSet_Icc).symm.trans_lt (h_anti c)
    have h_good {ω : Ω n} (hnot : ω ∉ B₁ ∪ B₂) : 0 < σ_hat n ω ∧
        |√(n : ℝ) * (θ_corr n ω - θ) / σ_hat n ω - T_hat n ω| < δ := by
      simp only [B₁, B₂, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have hσ_gt : σ / 2 < σ_hat n ω := by linarith [(abs_lt.mp hnot.1).1]
      have hσ0 : 0 < σ_hat n ω := (half_pos hσ_pos).trans hσ_gt
      rw [show √(n : ℝ) * (θ_corr n ω - θ) / σ_hat n ω - T_hat n ω = √(n : ℝ) *
          (θ_corr n ω - θ_hat n ω) / σ_hat n ω by dsimp [T_hat]; ring,
        abs_div, abs_of_pos hσ0, div_lt_iff₀ hσ0]
      exact ⟨hσ0, hnot.2.trans (mul_lt_mul_of_pos_left hσ_gt hδ_pos)⟩
    rw [Real.dist_eq, sub_zero]; have hμ := measureReal_union_le (μ := P n)
    refine lt_of_le_of_lt (abs_measureReal_sub_le_of_sdiff (P n) (E := B₁ ∪ B₂ ∪ (bnd z ∪ bnd (-z)))
      (fun ω ⟨h1, h2⟩ ↦ (Classical.em _).elim Or.inl fun hnb ↦
        Or.inr (let ⟨hσ0, htd⟩ := h_good hnb; (ci_xor_mem_bnd hσ0 hsqrt htd h1 h2).2))
      (fun ω ⟨h1, h2⟩ ↦ (Classical.em _).elim Or.inl fun hnb ↦
        Or.inr (let ⟨hσ0, htd⟩ := h_good hnb
          (ci_xor_mem_bnd hσ0 hsqrt ((abs_sub_comm _ _).trans_lt htd) h1 h2).1)))
      (by linarith [h_sig, h_dif, hE_bnd z, hE_bnd (-z),
        hμ (B₁ ∪ B₂) (bnd z ∪ bnd (-z)), hμ B₁ B₂, hμ (bnd z) (bnd (-z))])
  simpa only [ci, add_sub_cancel, add_zero] using hcov_hat.add hcov_diff

/-- Confidence-interval coverage transfer. -/
theorem transfer_ci_coverage {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {θ_hat θ_corr σ_hat : (n : ℕ) → Ω n → ℝ}
    {θ σ α : ℝ} {W : Ω' → ℝ} (hσ_pos : 0 < σ)
    (hdiff : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦
      (P n).real {ω | ε ≤ |√(n : ℝ) * (θ_corr n ω - θ_hat n ω)|}) atTop (𝓝 0))
    (hhat : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ)) atTop W P P')
    (hW : HasLaw W (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (hσ_meas : ∀ n, AEMeasurable (σ_hat n) (P n))
    (hσ : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |σ_hat n ω - σ|}) atTop (𝓝 0))
    (hcov_hat : let z := stdNormalQuantile (1 - α / 2); Tendsto (fun n : ℕ ↦
      (P n).real {ω | θ ∈ Set.Icc (θ_hat n ω - z * σ_hat n ω / √n)
        (θ_hat n ω + z * σ_hat n ω / √n)}) atTop (𝓝 (1 - α))) :
    let z := stdNormalQuantile (1 - α / 2)
    Tendsto (fun n : ℕ ↦ (P n).real {ω | θ ∈ Set.Icc (θ_corr n ω - z * σ_hat n ω / √n)
      (θ_corr n ω + z * σ_hat n ω / √n)}) atTop (𝓝 (1 - α)) :=
  transfer_ci_coverage_of_atomless hσ_pos (hW.map_eq ▸ nullSingletonClass_gaussianReal
    (NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ_pos).ne')) hdiff hhat hσ_meas hσ hcov_hat

end VarianceEstimationAndCI

end AsymptoticTransfer

/-! ### Strong Law of Large Numbers and Multivariate-Delta CLT (`[Ba2019a, Ba2020]`) -/

noncomputable section StrongLawAndCLT

section EntropyVectorMaps

/-- Empirical multinomial covariance matrix `S_p` on `(α × β)`. -/
@[expose] def bivarEmpCovMatrix {α β : Type*} [DecidableEq α] [DecidableEq β]
    (p : PMF (α × β)) : Matrix (α × β) (α × β) ℝ :=
  fun z₁ z₂ ↦ (if z₁ = z₂ then (p z₁).toReal else 0) - (p z₁).toReal * (p z₂).toReal

/-- Definitional unfolding of `bivarEmpCovMatrix`. -/
lemma bivarEmpCovMatrix_def {α β : Type*} [DecidableEq α] [DecidableEq β] (p : PMF (α × β)) :
    bivarEmpCovMatrix p = fun z₁ z₂ ↦
      (if z₁ = z₂ then (p z₁).toReal else 0) - (p z₁).toReal * (p z₂).toReal := rfl

/-- Entrywise evaluation of `bivarEmpCovMatrix`. -/
@[simp] lemma bivarEmpCovMatrix_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    (p : PMF (α × β)) (z₁ z₂ : α × β) : bivarEmpCovMatrix p z₁ z₂ =
      (if z₁ = z₂ then (p z₁).toReal else 0) - (p z₁).toReal * (p z₂).toReal := rfl

/-- Gradient vector in `EuclideanSpace ℝ (α × β)` of joint entropy at `p`. -/
@[expose] def gradJoint {α β : Type*} (p : PMF (α × β)) : EuclideanSpace ℝ (α × β) :=
  toLp 2 (fun z : α × β ↦ -(Real.log (p z).toReal + 1))

/-- Definitional unfolding of `gradJoint`. -/
lemma gradJoint_def {α β : Type*} (p : PMF (α × β)) :
    gradJoint p = toLp 2 (fun z : α × β ↦ -(Real.log (p z).toReal + 1)) := rfl

/-- Coordinatewise evaluation of `gradJoint`. -/
@[simp] lemma gradJoint_apply {α β : Type*} (p : PMF (α × β)) (z : α × β) :
    gradJoint p z = -(Real.log (p z).toReal + 1) := rfl

/-- Gradient vector in `EuclideanSpace ℝ (α × β)` of conditional entropy at `p`. -/
@[expose] def gradCond {α β : Type*} (p : PMF (α × β)) : EuclideanSpace ℝ (α × β) :=
  toLp 2 (fun z : α × β ↦ Real.log (marginalFst p z.1).toReal - Real.log (p z).toReal)

/-- Definitional unfolding of `gradCond`. -/
lemma gradCond_def {α β : Type*} (p : PMF (α × β)) : gradCond p =
    toLp 2 (fun z : α × β ↦ Real.log (marginalFst p z.1).toReal - Real.log (p z).toReal) := rfl

/-- Coordinatewise evaluation of `gradCond`. -/
@[simp] lemma gradCond_apply {α β : Type*} (p : PMF (α × β)) (i : α) (j : β) :
    gradCond p (i, j) = Real.log (marginalFst p i).toReal - Real.log (p (i, j)).toReal := rfl

/-- Gradient vector in `EuclideanSpace ℝ (α × β)` of mutual information at `p`. -/
@[expose] def gradMutual {α β : Type*} (p : PMF (α × β)) : EuclideanSpace ℝ (α × β) :=
  toLp 2 (fun z : α × β ↦
    Real.log ((p z).toReal / ((marginalFst p z.1).toReal * (marginalSnd p z.2).toReal)) - 1)

/-- Definitional unfolding of `gradMutual`. -/
lemma gradMutual_def {α β : Type*} (p : PMF (α × β)) : gradMutual p = toLp 2 (fun z : α × β ↦
    Real.log ((p z).toReal / ((marginalFst p z.1).toReal * (marginalSnd p z.2).toReal)) - 1) := rfl

/-- Coordinatewise evaluation of `gradMutual`. -/
@[simp] lemma gradMutual_apply {α β : Type*} (p : PMF (α × β)) (i : α) (j : β) :
    gradMutual p (i, j) = Real.log
      ((p (i, j)).toReal / ((marginalFst p i).toReal * (marginalSnd p j).toReal)) - 1 := rfl

private lemma toReal_ne_zero_of_pos {γ : Type*} (q : PMF γ) (c : γ) (hc : 0 < q c) :
    (q c).toReal ≠ 0 := (ENNReal.toReal_pos hc.ne' (q.apply_ne_top c)).ne'

private lemma hasFDerivAt_sum_negMulLog_comp {E γ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype γ] {L : γ → E →L[ℝ] ℝ} {x : E} (hx : ∀ c : γ, L c x ≠ 0) :
    HasFDerivAt (fun v : E ↦ ∑ c : γ, Real.negMulLog (L c v))
      (∑ c : γ, (-(Real.log (L c x) + 1)) • L c) x :=
  HasFDerivAt.fun_sum fun c _ ↦ ((Real.hasDerivAt_negMulLog (hx c)).comp_hasFDerivAt x
    (L c).hasFDerivAt).congr_fderiv (by congr 1; ring)

private lemma hasFDerivAt_marginalSum {E γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype γ] (x : E) (L : γ → E →L[ℝ] ℝ) (q : PMF γ) (hq : ∀ c : γ, 0 < q c)
    (hL : ∀ c : γ, L c x = (q c).toReal) :
    HasFDerivAt (fun v : E ↦ ∑ c : γ, Real.negMulLog (L c v))
      (∑ c : γ, (-(Real.log (q c).toReal + 1)) • L c) x :=
  (hasFDerivAt_sum_negMulLog_comp fun c ↦ (hL c).symm ▸ toReal_ne_zero_of_pos q c (hq c))
    |>.congr_fderiv (Finset.sum_congr rfl fun c _ ↦ by rw [hL c])

private lemma cont_sum_negMulLog {E γ : Type*} [TopologicalSpace E] [Fintype γ]
    (L : γ → E → ℝ) (hL : ∀ c, Continuous (L c)) :
    Continuous (fun v : E ↦ ∑ c : γ, Real.negMulLog (L c v)) :=
  continuous_finsetSum Finset.univ fun c _ ↦ Real.continuous_negMulLog.comp (hL c)

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Continuous joint entropy functional on `EuclideanSpace ℝ (α × β)`. -/
@[expose] def jointEntropyVecMap (v : EuclideanSpace ℝ (α × β)) : ℝ :=
  ∑ z : α × β, Real.negMulLog (v z)

/-- Definitional unfolding of `jointEntropyVecMap`. -/
lemma jointEntropyVecMap_def : (jointEntropyVecMap : EuclideanSpace ℝ (α × β) → ℝ) =
    fun v ↦ ∑ z : α × β, Real.negMulLog (v z) := rfl

/-- Pointwise evaluation of `jointEntropyVecMap`. -/
@[simp] lemma jointEntropyVecMap_apply (v : EuclideanSpace ℝ (α × β)) :
    jointEntropyVecMap v = ∑ z : α × β, Real.negMulLog (v z) := rfl

/-- Continuous conditional entropy functional on `EuclideanSpace ℝ (α × β)`. -/
@[expose] def condEntropyVecMap (v : EuclideanSpace ℝ (α × β)) : ℝ :=
  (∑ z : α × β, Real.negMulLog (v z)) - ∑ i : α, Real.negMulLog (∑ j : β, v (i, j))

/-- Definitional unfolding of `condEntropyVecMap`. -/
lemma condEntropyVecMap_def : (condEntropyVecMap : EuclideanSpace ℝ (α × β) → ℝ) = fun v ↦
    (∑ z : α × β, Real.negMulLog (v z)) - ∑ i : α, Real.negMulLog (∑ j : β, v (i, j)) := rfl

/-- Pointwise evaluation of `condEntropyVecMap`. -/
@[simp] lemma condEntropyVecMap_apply (v : EuclideanSpace ℝ (α × β)) : condEntropyVecMap v =
    (∑ z : α × β, Real.negMulLog (v z)) - ∑ i : α, Real.negMulLog (∑ j : β, v (i, j)) := rfl

/-- Continuous mutual information functional on `EuclideanSpace ℝ (α × β)`. -/
@[expose] def mutualInfoVecMap (v : EuclideanSpace ℝ (α × β)) : ℝ :=
  (∑ i : α, Real.negMulLog (∑ j : β, v (i, j))) +
    (∑ j : β, Real.negMulLog (∑ i : α, v (i, j))) - ∑ z : α × β, Real.negMulLog (v z)

/-- Definitional unfolding of `mutualInfoVecMap`. -/
lemma mutualInfoVecMap_def : (mutualInfoVecMap : EuclideanSpace ℝ (α × β) → ℝ) = fun v ↦
    (∑ i : α, Real.negMulLog (∑ j : β, v (i, j))) + (∑ j : β, Real.negMulLog (∑ i : α, v (i, j)))
      - ∑ z : α × β, Real.negMulLog (v z) := rfl

/-- Pointwise evaluation of `mutualInfoVecMap`. -/
@[simp] lemma mutualInfoVecMap_apply (v : EuclideanSpace ℝ (α × β)) : mutualInfoVecMap v =
    (∑ i : α, Real.negMulLog (∑ j : β, v (i, j))) + (∑ j : β, Real.negMulLog (∑ i : α, v (i, j)))
      - ∑ z : α × β, Real.negMulLog (v z) := rfl

private lemma cont_fstSum : Continuous
    (fun v : EuclideanSpace ℝ (α × β) ↦ ∑ i : α, Real.negMulLog (∑ j : β, v (i, j))) :=
  cont_sum_negMulLog _ fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
    PiLp.continuous_apply 2 _ (i, j)

private lemma cont_jointMap : Continuous (jointEntropyVecMap : EuclideanSpace ℝ (α × β) → ℝ) :=
  cont_sum_negMulLog _ fun z ↦ PiLp.continuous_apply 2 _ z

private lemma cont_condMap : Continuous (condEntropyVecMap : EuclideanSpace ℝ (α × β) → ℝ) :=
  cont_jointMap.sub cont_fstSum

private lemma cont_miMap : Continuous (mutualInfoVecMap : EuclideanSpace ℝ (α × β) → ℝ) :=
  (cont_fstSum.add (cont_sum_negMulLog _ fun j ↦ continuous_finsetSum Finset.univ
    fun i _ ↦ PiLp.continuous_apply 2 _ (i, j))).sub cont_jointMap

private lemma jointMap_toLp (q : PMF (α × β)) :
    jointEntropyVecMap (toLp 2 (fun z ↦ (q z).toReal)) = jointEntropy q := by
  rw [jointEntropyVecMap_apply, jointEntropy_def, pmfShannonEntropyReal_def]

private lemma condMap_toLp (q : PMF (α × β)) :
    condEntropyVecMap (toLp 2 (fun z ↦ (q z).toReal)) = condEntropy q := by
  rw [condEntropyVecMap_apply, condEntropy_eq_jointEntropy_sub_marginalFst, jointEntropy_def]
  simp only [pmfShannonEntropyReal_def, toReal_marginalFst_apply]

private lemma miMap_toLp (q : PMF (α × β)) :
    mutualInfoVecMap (toLp 2 (fun z ↦ (q z).toReal)) = bivarMutualInfo q := by
  rw [mutualInfoVecMap_apply, bivarMutualInfo_eq_add_sub_jointEntropy, jointEntropy_def]
  simp only [pmfShannonEntropyReal_def, toReal_marginalFst_apply, toReal_marginalSnd_apply]

private noncomputable def marginalFstProj (i : α) : EuclideanSpace ℝ (α × β) →L[ℝ] ℝ :=
  ∑ j : β, EuclideanSpace.proj (𝕜 := ℝ) (i, j)

private noncomputable def marginalSndProj (j : β) : EuclideanSpace ℝ (α × β) →L[ℝ] ℝ :=
  ∑ i : α, EuclideanSpace.proj (𝕜 := ℝ) (i, j)

private lemma hasFDerivAt_marginalFstSum (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (α × β) ↦ ∑ i : α, Real.negMulLog (∑ j : β, v (i, j)))
      (∑ i : α, (-(Real.log (marginalFst p i).toReal + 1)) • marginalFstProj (β := β) i)
      (toLp 2 (fun z ↦ (p z).toReal)) := by
  simpa only [marginalFstProj, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply] using
    hasFDerivAt_marginalSum (toLp 2 (fun z ↦ (p z).toReal)) marginalFstProj (marginalFst p)
      (marginalFst_pos_of_pos p hp) fun i ↦ by rw [toReal_marginalFst_apply]; simp [marginalFstProj]

private lemma hasFDerivAt_marginalSndSum (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (α × β) ↦ ∑ j : β, Real.negMulLog (∑ i : α, v (i, j)))
      (∑ j : β, (-(Real.log (marginalSnd p j).toReal + 1)) • marginalSndProj (α := α) j)
      (toLp 2 (fun z ↦ (p z).toReal)) := by
  simpa only [marginalSndProj, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply] using
    hasFDerivAt_marginalSum (toLp 2 (fun z ↦ (p z).toReal)) marginalSndProj (marginalSnd p)
      (marginalSnd_pos_of_pos p hp) fun j ↦ by rw [toReal_marginalSnd_apply]; simp [marginalSndProj]

/-- Fréchet derivative of `jointEntropyVecMap` at `toLp 2 (fun z ↦ (p z).toReal)`. -/
theorem hasFDerivAt_jointEntropyVecMap (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) :
    HasFDerivAt (jointEntropyVecMap : EuclideanSpace ℝ (α × β) → ℝ)
      (innerSL ℝ (gradJoint p)) (toLp 2 (fun z ↦ (p z).toReal)) := by
  rw [jointEntropyVecMap_def]
  exact (hasFDerivAt_sum_negMulLog_comp (L := fun z : α × β ↦ EuclideanSpace.proj (𝕜 := ℝ) z)
    fun z ↦ toReal_ne_zero_of_pos p z (hp z)).congr_fderiv
    (ContinuousLinearMap.ext fun h ↦ by simp [innerSL_apply_apply, PiLp.inner_apply, mul_comm])

/-- Fréchet derivative of `condEntropyVecMap` at `toLp 2 (fun z ↦ (p z).toReal)`. -/
theorem hasFDerivAt_condEntropyVecMap (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) :
    HasFDerivAt (condEntropyVecMap : EuclideanSpace ℝ (α × β) → ℝ)
      (innerSL ℝ (gradCond p)) (toLp 2 (fun z ↦ (p z).toReal)) := by
  rw [condEntropyVecMap_def]; refine ((hasFDerivAt_jointEntropyVecMap p hp).fun_sub
    (hasFDerivAt_marginalFstSum p hp)).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [sub_apply, innerSL_apply_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gradJoint_apply,
    gradCond_apply, marginalFstProj, PiLp.proj_apply, Fintype.sum_prod_type, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Fréchet derivative of `mutualInfoVecMap` at `toLp 2 (fun z ↦ (p z).toReal)`. -/
theorem hasFDerivAt_mutualInfoVecMap (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z) :
    HasFDerivAt (mutualInfoVecMap : EuclideanSpace ℝ (α × β) → ℝ)
      (innerSL ℝ (gradMutual p)) (toLp 2 (fun z ↦ (p z).toReal)) := by
  rw [mutualInfoVecMap_def]; refine (((hasFDerivAt_marginalFstSum p hp).fun_add
    (hasFDerivAt_marginalSndSum p hp)).fun_sub (hasFDerivAt_jointEntropyVecMap p hp)).congr_fderiv
    (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [sub_apply, add_apply, innerSL_apply_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gradJoint_apply,
    gradMutual_apply, marginalFstProj, marginalSndProj, PiLp.proj_apply, Fintype.sum_prod_type,
    Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i ↦ -(Real.log (marginalSnd p j).toReal + 1) * h (i, j))]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    have hf := toReal_ne_zero_of_pos _ i (marginalFst_pos_of_pos p hp i)
    have hs := toReal_ne_zero_of_pos _ j (marginalSnd_pos_of_pos p hp j)
    rw [Real.log_div (toReal_ne_zero_of_pos p _ (hp (i, j))) (mul_ne_zero hf hs),
      Real.log_mul hf hs]; ring

end EntropyVectorMaps

section AsymptoticVariances

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Closed-form asymptotic variance of joint entropy estimators (`[Ba2019a, Ba2020]`). -/
@[expose] def asympVarJoint (p : PMF (α × β)) : ℝ :=
  ∑ z : α × β, (p z).toReal * (Real.log (p z).toReal) ^ 2 - (jointEntropy p) ^ 2

/-- Definitional unfolding of `asympVarJoint`. -/
lemma asympVarJoint_def (p : PMF (α × β)) : asympVarJoint p =
    ∑ z : α × β, (p z).toReal * (Real.log (p z).toReal) ^ 2 - (jointEntropy p) ^ 2 := rfl

/-- Closed-form asymptotic variance of conditional entropy estimators (`[Ba2019a, Ba2020]`). -/
@[expose] def asympVarCond (p : PMF (α × β)) : ℝ := ∑ i : α, ∑ j : β,
  (p (i, j)).toReal * (Real.log ((p (i, j)).toReal / (marginalFst p i).toReal)) ^ 2 -
    (condEntropy p) ^ 2

/-- Definitional unfolding of `asympVarCond`. -/
lemma asympVarCond_def (p : PMF (α × β)) : asympVarCond p = ∑ i : α, ∑ j : β,
    (p (i, j)).toReal * (Real.log ((p (i, j)).toReal / (marginalFst p i).toReal)) ^ 2 -
      (condEntropy p) ^ 2 := rfl

/-- Closed-form asymptotic variance of mutual information estimators (`[Ba2019a, Ba2020]`). -/
@[expose] def asympVarMutual (p : PMF (α × β)) : ℝ := ∑ i : α, ∑ j : β, (p (i, j)).toReal *
  (Real.log ((p (i, j)).toReal / ((marginalFst p i).toReal * (marginalSnd p j).toReal))) ^ 2 -
    (bivarMutualInfo p) ^ 2

/-- Definitional unfolding of `asympVarMutual`. -/
lemma asympVarMutual_def (p : PMF (α × β)) : asympVarMutual p = ∑ i : α, ∑ j : β,
    (p (i, j)).toReal * (Real.log ((p (i, j)).toReal /
      ((marginalFst p i).toReal * (marginalSnd p j).toReal))) ^ 2 - (bivarMutualInfo p) ^ 2 := rfl

private lemma sq_sum_mul_le_sum_mul_sq (p : PMF (α × β)) (a : α × β → ℝ) :
    (∑ i : α, ∑ j : β, (p (i, j)).toReal * a (i, j)) ^ 2 ≤
      ∑ i : α, ∑ j : β, (p (i, j)).toReal * a (i, j) ^ 2 := by
  simpa only [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg, mul_pow,
    Real.sq_sqrt ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one, one_mul, Fintype.sum_prod_type]
    using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (α × β))
      (fun z ↦ √((p z).toReal)) (fun z ↦ √((p z).toReal) * a z)

/-- Nonnegativity of `asympVarJoint p` for any `p : PMF (α × β)`. -/
lemma asympVarJoint_nonneg (p : PMF (α × β)) : 0 ≤ asympVarJoint p := by
  rw [asympVarJoint_def, Fintype.sum_prod_type, jointEntropy_eq_neg_sum, neg_sq]
  linarith [sq_sum_mul_le_sum_mul_sq p (fun z ↦ Real.log (p z).toReal)]

/-- Nonnegativity of `asympVarCond p` for any `p : PMF (α × β)`. -/
lemma asympVarCond_nonneg (p : PMF (α × β)) : 0 ≤ asympVarCond p := by
  rw [asympVarCond_def, condEntropy_def, neg_sq]
  linarith [sq_sum_mul_le_sum_mul_sq p fun z ↦ Real.log ((p z).toReal / (marginalFst p z.1).toReal)]

/-- Nonnegativity of `asympVarMutual p` for any `p : PMF (α × β)`. -/
lemma asympVarMutual_nonneg (p : PMF (α × β)) : 0 ≤ asympVarMutual p := by
  rw [asympVarMutual_def, bivarMutualInfo_def]; linarith [sq_sum_mul_le_sum_mul_sq p fun z ↦
    Real.log ((p z).toReal / ((marginalFst p z.1).toReal * (marginalSnd p z.2).toReal))]

/-- Under independence `p = (marginalFst p).prod (marginalSnd p)`, `asympVarMutual p = 0`. -/
lemma asympVarMutual_eq_zero_of_eq_prod {p : PMF (α × β)}
    (hp : p = (marginalFst p).prod (marginalSnd p)) : asympVarMutual p = 0 := by
  rw [asympVarMutual_def, (bivarMutualInfo_eq_zero_iff p).mpr hp, zero_pow two_ne_zero, sub_zero]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    simp [show (p (i, j)).toReal = (marginalFst p i).toReal * (marginalSnd p j).toReal by
      simpa only [PMF.prod_apply, ENNReal.toReal_mul] using congrArg (fun q ↦ (q (i, j)).toReal) hp]

private lemma quadForm_bivarEmpCovMatrix [DecidableEq α] [DecidableEq β]
    (p : PMF (α × β)) (u : α × β → ℝ) : u ⬝ᵥ (bivarEmpCovMatrix p).mulVec u =
      ∑ z : α × β, (p z).toReal * u z ^ 2 - (∑ z : α × β, (p z).toReal * u z) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, bivarEmpCovMatrix_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl fun x _ ↦ show u x * ((p x).toReal * u x - ∑ y, (p x).toReal *
      (p y).toReal * u y) = (p x).toReal * u x ^ 2 - (p x).toReal * u x * ∑ y, (p y).toReal * u y
    by simp_rw [mul_assoc, ← Finset.mul_sum]; ring, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]

private lemma quadForm_sub_one [DecidableEq α] [DecidableEq β] (p : PMF (α × β)) (L : α × β → ℝ) :
    (fun z ↦ L z - 1) ⬝ᵥ (bivarEmpCovMatrix p).mulVec (fun z ↦ L z - 1) =
      ∑ z : α × β, (p z).toReal * (L z) ^ 2 - (∑ z : α × β, (p z).toReal * L z) ^ 2 := by
  rw [quadForm_bivarEmpCovMatrix]
  simp_rw [show ∀ z, (p z).toReal * (L z - 1) ^ 2 = (p z).toReal * (L z) ^ 2 -
    2 * ((p z).toReal * L z) + (p z).toReal from fun z ↦ by ring, mul_sub, mul_one,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, PMF.sum_toReal_eq_one]; ring

/-- Quadratic-form identity for `asympVarJoint p`. -/
lemma asympVarJoint_eq_quadForm [DecidableEq α] [DecidableEq β] (p : PMF (α × β)) :
    (gradJoint p).ofLp ⬝ᵥ (bivarEmpCovMatrix p).mulVec (gradJoint p).ofLp = asympVarJoint p := by
  rw [show (gradJoint p).ofLp = fun z ↦ -Real.log (p z).toReal - 1 from
    funext fun z ↦ by simp only [gradJoint_apply]; ring, quadForm_sub_one, asympVarJoint_def]
  simp_rw [neg_sq, mul_neg, Finset.sum_neg_distrib, Fintype.sum_prod_type, jointEntropy_eq_neg_sum]

/-- Quadratic-form identity for `asympVarCond p`. -/
lemma asympVarCond_eq_quadForm [DecidableEq α] [DecidableEq β] (p : PMF (α × β)) :
    (gradCond p).ofLp ⬝ᵥ (bivarEmpCovMatrix p).mulVec (gradCond p).ofLp = asympVarCond p := by
  rw [quadForm_bivarEmpCovMatrix, asympVarCond_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have he (i : α) (j : β) : (p (i, j)).toReal * gradCond p (i, j) =
      -((p (i, j)).toReal * Real.log ((p (i, j)).toReal / (marginalFst p i).toReal)) ∧
      (p (i, j)).toReal * (gradCond p (i, j)) ^ 2 =
        (p (i, j)).toReal * (Real.log ((p (i, j)).toReal / (marginalFst p i).toReal)) ^ 2 := by
    by_cases hp0 : (p (i, j)).toReal = 0
    · simp [hp0]
    · have hf : 0 < (marginalFst p i).toReal := (lt_of_le_of_ne ENNReal.toReal_nonneg
        (Ne.symm hp0)).trans_le ((toReal_marginalFst_apply p i).symm ▸ Finset.single_le_sum
          (f := fun b ↦ (p (i, b)).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ j))
      simp [show gradCond p (i, j) = -Real.log ((p (i, j)).toReal / (marginalFst p i).toReal) by
        rw [gradCond_apply, Real.log_div hp0 hf.ne']; ring]
  simp_rw [fun i j ↦ (he i j).1, fun i j ↦ (he i j).2, Finset.sum_neg_distrib, condEntropy_def]

/-- Quadratic-form identity for `asympVarMutual p`. -/
lemma asympVarMutual_eq_quadForm [DecidableEq α] [DecidableEq β] (p : PMF (α × β)) :
    (gradMutual p).ofLp ⬝ᵥ (bivarEmpCovMatrix p).mulVec (gradMutual p).ofLp =
      asympVarMutual p := by
  rw [show (gradMutual p).ofLp = fun z ↦ Real.log ((p z).toReal /
    ((marginalFst p z.1).toReal * (marginalSnd p z.2).toReal)) - 1 from rfl, quadForm_sub_one,
    asympVarMutual_def]; simp_rw [Fintype.sum_prod_type, bivarMutualInfo_def]

end AsymptoticVariances

private lemma ae_corr {Ω γ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → γ}
    {f_hat f_corr : ∀ {n : ℕ} [NeZero n], (Fin n → γ) → ℝ} {C θ : ℝ}
    (hdiff : ∀ (n : ℕ) [NeZero n] (xy : Fin n → γ), f_corr xy - f_hat xy = C / (2 * (n : ℝ)))
    (hplug : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; f_hat (fun k : Fin n ↦ Z k.val ω)) atTop (𝓝 θ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; f_corr (fun k : Fin n ↦ Z k.val ω)) atTop (𝓝 θ) :=
  transfer_consistency_ae_of_eq_div (C := C)
    (fun n _ _ ↦ by simp only [NeZero.ne n, ↓reduceDIte]; exact hdiff n _) hplug

private lemma inMeas_corr {Ω γ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → γ}
    {f_hat f_corr : ∀ {n : ℕ} [NeZero n], (Fin n → γ) → ℝ} {C θ : ℝ}
    (hdiff : ∀ (n : ℕ) [NeZero n] (xy : Fin n → γ), f_corr xy - f_hat xy = C / (2 * (n : ℝ)))
    (hplug : TendstoInMeasure P (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; f_hat (fun k : Fin n ↦ Z k.val ω)) atTop (fun _ ↦ θ)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; f_corr (fun k : Fin n ↦ Z k.val ω)) atTop (fun _ ↦ θ) :=
  transfer_consistency_inMeasure_of_eq_div (C := C)
    (fun n _ _ ↦ by simp only [NeZero.ne n, ↓reduceDIte]; exact hdiff n _) hplug

private lemma clt_corr {Ω Ω' γ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → γ} {f_hat f_corr : ∀ {n : ℕ} [NeZero n], (Fin n → γ) → ℝ} {C θ : ℝ} {W : Ω' → ℝ}
    (hdiff : ∀ (n : ℕ) [NeZero n] (xy : Fin n → γ), f_corr xy - f_hat xy = C / (2 * (n : ℝ)))
    (hplug : TendstoInDistribution (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; √(n : ℝ) * (f_hat (fun k : Fin n ↦ Z k.val ω) - θ))
      atTop W (fun _ ↦ P) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; √(n : ℝ) * (f_corr (fun k : Fin n ↦ Z k.val ω) - θ))
      atTop W (fun _ ↦ P) P' := by
  let S (f : ∀ {n : ℕ} [NeZero n], (Fin n → γ) → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
    if hn : n = 0 then θ else let _ : NeZero n := ⟨hn⟩; f (fun k : Fin n ↦ Z k.val ω)
  have hc (f : ∀ {n : ℕ} [NeZero n], (Fin n → γ) → ℝ) :
      (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else let _ : NeZero n := ⟨hn⟩;
        √(n : ℝ) * (f (fun k : Fin n ↦ Z k.val ω) - θ)) =
      fun (n : ℕ) ω ↦ √(n : ℝ) * (S f n ω - θ) := by ext n _; by_cases hn : n = 0 <;> simp [S, hn]
  exact (hc f_corr).symm ▸ transfer_asymptotic_normality_of_eq_div (C := C)
    (fun n _ _ ↦ by dsimp only [S]; simp only [NeZero.ne n, ↓reduceDIte]; exact hdiff n _)
    (hc f_hat ▸ hplug)

private noncomputable def empIndVec {α β : Type*} [DecidableEq α] [DecidableEq β] (u : α × β) :
    EuclideanSpace ℝ (α × β) := toLp 2 (fun z ↦ if u = z then (1 : ℝ) else 0)

private lemma toReal_empPMF_eq {γ : Type*} [Fintype γ] [DecidableEq γ]
    (Z : ℕ → γ) (n : ℕ) [NeZero n] (z : γ) : (empiricalPMF (fun k : Fin n ↦ Z k.val) z).toReal =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, if Z k = z then (1 : ℝ) else 0 := by
  rw [toReal_empiricalPMF_apply, empiricalDist_apply, empiricalCount_def, Finset.card_filter,
    Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun k ↦ if Z k = z then (1 : ℝ) else 0)]
  simp [div_eq_inv_mul]

private lemma toLp_empPMF_eq_smul_sum {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (Z : ℕ → α × β) (n : ℕ) [NeZero n] :
    toLp 2 (fun z : α × β ↦ (empiricalPMF (fun k : Fin n ↦ Z k.val) z).toReal) =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, empIndVec (Z k) := by
  ext z; rw [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, show (∑ k ∈ Finset.range n,
    empIndVec (Z k)) z = ∑ k ∈ Finset.range n, empIndVec (Z k) z by
    simpa only [PiLp.proj_apply] using map_sum (EuclideanSpace.proj (𝕜 := ℝ) z) _ _]
  simpa only [empIndVec, PiLp.toLp_apply] using toReal_empPMF_eq Z n z

private lemma aemeasurable_empMean {Ω α β : Type*} [Finite α] [Finite β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {Z : ℕ → Ω → α × β}
    (hZ : ∀ k, AEMeasurable (Z k) P) (n : ℕ) :
    AEMeasurable (fun ω ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, empIndVec (Z k ω)) P := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  exact (measurable_const_smul (n : ℝ)⁻¹).comp_aemeasurable
    (Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦
      (Measurable.of_discrete (f := empIndVec)).comp_aemeasurable (hZ k))

section StrongLawConsistency

variable {Ω α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

private lemma integral_comp_hasLaw_fintype {Ω₀ γ : Type*} [Fintype γ] [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {p : PMF γ} {Z₀ : Ω₀ → γ} (hZ₀ : HasLaw Z₀ p.toMeasure P₀) (f : γ → ℝ) :
    ∫ ω, f (Z₀ ω) ∂P₀ = ∑ u : γ, (p u).toReal * f u := by
  rw [← integral_map hZ₀.aemeasurable (f := f) Measurable.of_discrete.aestronglyMeasurable,
    hZ₀.map_eq, integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun u _ ↦ by simp [Measure.real, p.toMeasure_apply_singleton]

private lemma integral_indicator_eq_toReal {Ω₀ γ : Type*} [Finite γ] [DecidableEq γ]
    [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (p : PMF γ) {Z₀ : Ω₀ → γ} (hZ₀ : HasLaw Z₀ p.toMeasure P₀) (z : γ) :
    ∫ ω, (if Z₀ ω = z then (1 : ℝ) else 0) ∂P₀ = (p z).toReal := by
  let _ := Fintype.ofFinite γ; rw [integral_comp_hasLaw_fintype hZ₀
    (fun u ↦ if u = z then (1 : ℝ) else 0), Finset.sum_eq_single z (fun _ _ h ↦ by simp [h])
    (by simp)]; simp

variable [IsProbabilityMeasure P]

/-- Strong law for empirical cell frequencies (`[Ba2019a, Ba2020]`). -/
theorem ae_tendsto_toReal_empiricalPMF (p : PMF (α × β)) {Z : ℕ → Ω → α × β}
    (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) :
    ∀ᵐ ω ∂P, ∀ z : α × β, Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; (empiricalPMF (fun k : Fin n ↦ Z k.val ω) z).toReal)
        atTop (𝓝 (p z).toReal) := by
  rw [ae_all_iff]; intro z
  have hIm : Measurable (fun u : α × β ↦ if u = z then (1 : ℝ) else 0) := Measurable.of_discrete
  have hslln := strong_law_ae_real (fun k ω ↦ if Z k ω = z then (1 : ℝ) else 0)
    (Integrable.of_bound (hIm.comp_aemeasurable (hZ 0).aemeasurable).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by by_cases h : Z 0 ω = z <;> simp [h]))
    (fun i j hij ↦ (hindep.comp (fun _ u ↦ if u = z then (1 : ℝ) else 0)
      (fun _ ↦ hIm)).indepFun hij) (fun k ↦ ((hZ k).identDistrib (hZ 0)).comp hIm)
  rw [integral_indicator_eq_toReal p (hZ 0) z] at hslln; filter_upwards [hslln] with ω hω
  exact hω.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
    have hn0 := Nat.ne_of_gt hn; have : NeZero n := ⟨hn0⟩
    simp only [hn0, ↓reduceDIte, toReal_empPMF_eq (fun k ↦ Z k ω) n z, inv_mul_eq_div]⟩)

private lemma ae_plugIn (p : PMF (α × β)) {Z : ℕ → Ω → α × β} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) {g : EuclideanSpace ℝ (α × β) → ℝ}
    (hg_cont : Continuous g) {est : PMF (α × β) → ℝ}
    (heq : ∀ q : PMF (α × β), g (toLp 2 (fun z ↦ (q z).toReal)) = est q) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else let _ : NeZero n := ⟨hn⟩;
      est (empiricalPMF (fun k : Fin n ↦ Z k.val ω))) atTop (𝓝 (est p)) := by
  filter_upwards [ae_tendsto_toReal_empiricalPMF p hindep hZ] with ω hω
  have hg := (hg_cont.comp (PiLp.continuous_toLp 2 _)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr hω); rw [Function.comp_apply, heq p] at hg
  exact hg.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
    have hn0 := Nat.ne_of_gt hn; have : NeZero n := ⟨hn0⟩
    simp only [Function.comp_apply, hn0, ↓reduceDIte, heq]⟩)

private lemma inMeas_plugIn (p : PMF (α × β)) {Z : ℕ → Ω → α × β} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) {g : EuclideanSpace ℝ (α × β) → ℝ}
    (hg_cont : Continuous g) {est : PMF (α × β) → ℝ}
    (heq : ∀ q : PMF (α × β), g (toLp 2 (fun z ↦ (q z).toReal)) = est q) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; est (empiricalPMF (fun k : Fin n ↦ Z k.val ω)))
      atTop (fun _ ↦ est p) :=
  tendstoInMeasure_of_tendsto_ae (fun n ↦ by
    by_cases hn : n = 0
    · simp [hn, aestronglyMeasurable_const]
    · have : NeZero n := ⟨hn⟩
      exact (hg_cont.measurable.comp_aemeasurable
        (aemeasurable_empMean (fun k ↦ (hZ k).aemeasurable) n)).aestronglyMeasurable.congr
        (Eventually.of_forall fun ω ↦ by
          simp only [Function.comp_apply, hn, ↓reduceDIte, ← heq,
            toLp_empPMF_eq_smul_sum (fun k ↦ Z k ω) n]))
    (ae_plugIn p hindep hZ hg_cont heq)

/-- Almost sure consistency of `plugInJointEntropy` (`[Ba2019a, Ba2020]`). -/
theorem ae_tendsto_plugInJointEntropy (p : PMF (α × β)) {Z : ℕ → Ω → α × β}
    (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) : ∀ᵐ ω ∂P,
    Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else let _ : NeZero n := ⟨hn⟩;
      plugInJointEntropy (fun k : Fin n ↦ Z k.val ω)) atTop (𝓝 (jointEntropy p)) :=
  ae_plugIn p hindep hZ cont_jointMap jointMap_toLp

/-- Almost sure consistency of `plugInCondEntropy` (`[Ba2019a, Ba2020]`). -/
theorem ae_tendsto_plugInCondEntropy (p : PMF (α × β)) {Z : ℕ → Ω → α × β}
    (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) : ∀ᵐ ω ∂P,
    Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else let _ : NeZero n := ⟨hn⟩;
      plugInCondEntropy (fun k : Fin n ↦ Z k.val ω)) atTop (𝓝 (condEntropy p)) :=
  ae_plugIn p hindep hZ cont_condMap condMap_toLp

/-- Almost sure consistency of `plugInMutualInfo` (`[Ba2019a, Ba2020]`). -/
theorem ae_tendsto_plugInMutualInfo (p : PMF (α × β)) {Z : ℕ → Ω → α × β}
    (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) : ∀ᵐ ω ∂P,
    Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else let _ : NeZero n := ⟨hn⟩;
      plugInMutualInfo (fun k : Fin n ↦ Z k.val ω)) atTop (𝓝 (bivarMutualInfo p)) :=
  ae_plugIn p hindep hZ cont_miMap miMap_toLp

/-- Almost sure consistency of `corrJointEntropy` (`[Ba2019a, Ba2020]`). -/
theorem ae_tendsto_corrJointEntropy (p : PMF (α × β)) {Z : ℕ → Ω → α × β}
    (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) : ∀ᵐ ω ∂P,
    Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else let _ : NeZero n := ⟨hn⟩;
      corrJointEntropy (fun k : Fin n ↦ Z k.val ω)) atTop (𝓝 (jointEntropy p)) :=
  ae_corr (fun _ _ ↦ corrJointEntropy_sub_plugIn) (ae_tendsto_plugInJointEntropy p hindep hZ)

/-- Almost sure consistency of `corrCondEntropy` (`[Ba2019a, Ba2020]`). -/
theorem ae_tendsto_corrCondEntropy (p : PMF (α × β)) {Z : ℕ → Ω → α × β}
    (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) : ∀ᵐ ω ∂P,
    Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else let _ : NeZero n := ⟨hn⟩;
      corrCondEntropy (fun k : Fin n ↦ Z k.val ω)) atTop (𝓝 (condEntropy p)) :=
  ae_corr (fun _ _ ↦ corrCondEntropy_sub_plugIn) (ae_tendsto_plugInCondEntropy p hindep hZ)

/-- Almost sure consistency of `corrMutualInfo` (`[Ba2019a, Ba2020]`). -/
theorem ae_tendsto_corrMutualInfo (p : PMF (α × β)) {Z : ℕ → Ω → α × β}
    (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) : ∀ᵐ ω ∂P,
    Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else let _ : NeZero n := ⟨hn⟩;
      corrMutualInfo (fun k : Fin n ↦ Z k.val ω)) atTop (𝓝 (bivarMutualInfo p)) :=
  ae_corr (fun _ _ ↦ corrMutualInfo_sub_plugIn) (ae_tendsto_plugInMutualInfo p hindep hZ)

/-- Consistency in probability (`TendstoInMeasure`) of `plugInJointEntropy`. -/
theorem tendstoInMeasure_plugInJointEntropy (p : PMF (α × β)) {Z : ℕ → Ω → α × β}
    (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else let _ : NeZero n := ⟨hn⟩;
      plugInJointEntropy (fun k : Fin n ↦ Z k.val ω)) atTop (fun _ ↦ jointEntropy p) :=
  inMeas_plugIn p hindep hZ cont_jointMap jointMap_toLp

/-- Consistency in probability (`TendstoInMeasure`) of `plugInCondEntropy`. -/
theorem tendstoInMeasure_plugInCondEntropy (p : PMF (α × β)) {Z : ℕ → Ω → α × β}
    (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else let _ : NeZero n := ⟨hn⟩;
      plugInCondEntropy (fun k : Fin n ↦ Z k.val ω)) atTop (fun _ ↦ condEntropy p) :=
  inMeas_plugIn p hindep hZ cont_condMap condMap_toLp

/-- Consistency in probability (`TendstoInMeasure`) of `plugInMutualInfo`. -/
theorem tendstoInMeasure_plugInMutualInfo (p : PMF (α × β)) {Z : ℕ → Ω → α × β}
    (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else let _ : NeZero n := ⟨hn⟩;
      plugInMutualInfo (fun k : Fin n ↦ Z k.val ω)) atTop (fun _ ↦ bivarMutualInfo p) :=
  inMeas_plugIn p hindep hZ cont_miMap miMap_toLp

/-- Consistency in probability (`TendstoInMeasure`) of `corrJointEntropy`. -/
theorem tendstoInMeasure_corrJointEntropy (p : PMF (α × β)) {Z : ℕ → Ω → α × β}
    (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else let _ : NeZero n := ⟨hn⟩;
      corrJointEntropy (fun k : Fin n ↦ Z k.val ω)) atTop (fun _ ↦ jointEntropy p) :=
  inMeas_corr (fun _ _ ↦ corrJointEntropy_sub_plugIn)
    (tendstoInMeasure_plugInJointEntropy p hindep hZ)

/-- Consistency in probability (`TendstoInMeasure`) of `corrCondEntropy`. -/
theorem tendstoInMeasure_corrCondEntropy (p : PMF (α × β)) {Z : ℕ → Ω → α × β}
    (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else let _ : NeZero n := ⟨hn⟩;
      corrCondEntropy (fun k : Fin n ↦ Z k.val ω)) atTop (fun _ ↦ condEntropy p) :=
  inMeas_corr (fun _ _ ↦ corrCondEntropy_sub_plugIn)
    (tendstoInMeasure_plugInCondEntropy p hindep hZ)

/-- Consistency in probability (`TendstoInMeasure`) of `corrMutualInfo`. -/
theorem tendstoInMeasure_corrMutualInfo (p : PMF (α × β)) {Z : ℕ → Ω → α × β}
    (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else let _ : NeZero n := ⟨hn⟩;
      corrMutualInfo (fun k : Fin n ↦ Z k.val ω)) atTop (fun _ ↦ bivarMutualInfo p) :=
  inMeas_corr (fun _ _ ↦ corrMutualInfo_sub_plugIn)
    (tendstoInMeasure_plugInMutualInfo p hindep hZ)

end StrongLawConsistency

section GaussianDeltaCLT

private lemma indicator_vec_moments {Ω α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF (α × β)) {Z₀ : Ω → α × β}
    (hZ₀ : HasLaw Z₀ p.toMeasure P) : MemLp (fun ω ↦ empIndVec (Z₀ ω)) 2 P ∧
      ∫ ω, empIndVec (Z₀ ω) ∂P = toLp 2 (fun z ↦ (p z).toReal) ∧
      TauCeti.covMatrix (P.map (fun ω ↦ empIndVec (Z₀ ω))) = bivarEmpCovMatrix p := by
  let X₀ : Ω → EuclideanSpace ℝ (α × β) := fun ω ↦ empIndVec (Z₀ ω)
  have hX₀_Lp : MemLp X₀ 2 P := MemLp.of_bound ((Measurable.of_discrete (f :=
      empIndVec)).comp_aemeasurable hZ₀.aemeasurable).aestronglyMeasurable 1
    (ae_of_all P fun ω ↦ by
      have : ‖X₀ ω‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (Z₀ ω)
        (fun _ _ h ↦ by simp [X₀, empIndVec, h.symm]) (by simp)]; simp [X₀, empIndVec]
      nlinarith [norm_nonneg (X₀ ω)])
  have hLp (z : α × β) : MemLp (fun ω ↦ (X₀ ω).ofLp z) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) z).comp_memLp' hX₀_Lp
  refine ⟨hX₀_Lp, ?_, ?_⟩
  · ext z; rw [PiLp.toLp_apply, show (∫ ω, X₀ ω ∂P) z = ∫ ω, X₀ ω z ∂P by
      simpa only [PiLp.proj_apply] using ((EuclideanSpace.proj (𝕜 := ℝ) z).integral_comp_comm
        (hX₀_Lp.integrable one_le_two)).symm]; exact integral_indicator_eq_toReal p hZ₀ z
  · ext z₁ z₂; rw [covMatrix_map_apply hX₀_Lp z₁ z₂, bivarEmpCovMatrix_apply,
      covariance_eq_sub (hLp z₁) (hLp z₂), show P[(fun ω ↦ X₀ ω z₁) * (fun ω ↦ X₀ ω z₂)] =
        if z₁ = z₂ then (p z₁).toReal else 0 by
        simp only [Pi.mul_apply, X₀, empIndVec, PiLp.toLp_apply]
        rw [integral_comp_hasLaw_fintype hZ₀ fun u ↦
          (if u = z₁ then (1 : ℝ) else 0) * if u = z₂ then 1 else 0]
        split_ifs with heq
        · subst heq; rw [Finset.sum_eq_single z₁ (fun _ _ h ↦ by simp [h]) (by simp)]; simp
        · exact Finset.sum_eq_zero fun u _ ↦ by by_cases hu : u = z₁ <;> simp [hu, heq]]
    simp only [X₀, empIndVec, PiLp.toLp_apply]
    rw [integral_indicator_eq_toReal p hZ₀ z₁, integral_indicator_eq_toReal p hZ₀ z₂]

/-- Identification of `bivarEmpCovMatrix p` with the covariance matrix of empirical indicators. -/
theorem bivarEmpCovMatrix_eq_covMatrix_map {Ω α β : Type*} [Finite α] [Finite β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF (α × β)) {Z₀ : Ω → α × β}
    (hZ₀ : HasLaw Z₀ p.toMeasure P) : bivarEmpCovMatrix p =
      TauCeti.covMatrix (P.map (fun ω ↦ toLp 2 (fun z ↦ if Z₀ ω = z then (1 : ℝ) else 0))) :=
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β; (indicator_vec_moments p hZ₀).2.2.symm

/-- `bivarEmpCovMatrix p` is symmetric positive semidefinite. -/
theorem posSemidef_bivarEmpCovMatrix {α β : Type*} [Finite α] [Finite β]
    [DecidableEq α] [DecidableEq β] (p : PMF (α × β)) : (bivarEmpCovMatrix p).PosSemidef := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  let _ : MeasurableSpace α := ⊤; let _ : MeasurableSpace β := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  rw [bivarEmpCovMatrix_eq_covMatrix_map p (HasLaw.id (μ := p.toMeasure))]
  exact posSemidef_covMatrix_map (indicator_vec_moments p (HasLaw.id (μ := p.toMeasure))).1

variable {Ω α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

private lemma clt_of_fderiv {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] (p : PMF (α × β)) {Z : ℕ → Ω → α × β} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) {g : EuclideanSpace ℝ (α × β) → ℝ}
    (hg_cont : Continuous g) {grad : EuclideanSpace ℝ (α × β)}
    (hg : HasFDerivAt g (innerSL ℝ grad) (toLp 2 (fun z ↦ (p z).toReal)))
    {v : ℝ} (hv_nn : 0 ≤ v) (hv_eq : grad.ofLp ⬝ᵥ (bivarEmpCovMatrix p).mulVec grad.ofLp = v)
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 ⟨v, hv_nn⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩
      √(n : ℝ) * (g (toLp 2 (fun z ↦ (empiricalPMF (fun k : Fin n ↦ Z k.val ω) z).toReal)) -
        g (toLp 2 (fun z ↦ (p z).toReal)))) atTop W (fun _ ↦ P) P' := by
  let θ_p : EuclideanSpace ℝ (α × β) := toLp 2 (fun z ↦ (p z).toReal)
  obtain ⟨hX₀_Lp, hX₀_int, hS_eq⟩ := indicator_vec_moments p (hZ 0)
  let S := TauCeti.covMatrix (P.map (fun ω ↦ empIndVec (Z 0 ω)))
  have hS : S.PosSemidef := posSemidef_covMatrix_map hX₀_Lp
  let Y (n : ℕ) (ω : Ω) := (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, empIndVec (Z k ω)
  have hsmul : (fun (n : ℕ) ω ↦ √(n : ℝ) • (Y n ω - θ_p)) = fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ •
      (∑ k ∈ Finset.range n, (empIndVec ∘ Z k) ω - (n : ℝ) • ∫ ω', (empIndVec ∘ Z 0) ω' ∂P) := by
    funext n ω; dsimp only [Function.comp_def]; rw [hX₀_int]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Y]
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
      dsimp only [Y]; rw [smul_sub, smul_sub, smul_smul, smul_smul,
        show √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ from eq_inv_of_mul_eq_one_left
          (by rw [mul_right_comm, hsq, mul_inv_cancel₀ hn0.ne']),
        show (√(n : ℝ))⁻¹ * n = √(n : ℝ) by
          rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_ne_zero'.mpr hn0), hsq]]
  have hEq : (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else let _ : NeZero n := ⟨hn⟩;
      √(n : ℝ) * (g (toLp 2 (fun z ↦ (empiricalPMF (fun k : Fin n ↦ Z k.val ω) z).toReal)) -
        g θ_p)) = fun (n : ℕ) ω ↦ √(n : ℝ) * (g (Y n ω) - g θ_p) := by
    ext n ω; by_cases hn : n = 0
    · simp [hn]
    · have : NeZero n := ⟨hn⟩
      simp only [hn, ↓reduceDIte, toLp_empPMF_eq_smul_sum (fun k ↦ Z k ω) n, Y]
  have hv_nn_eq : (⟨v, hv_nn⟩ : ℝ≥0) =
      ⟨grad.ofLp ⬝ᵥ S.mulVec grad.ofLp, hS.dotProduct_mulVec_nonneg grad.ofLp⟩ :=
    Subtype.ext (by dsimp only [S]; rw [hS_eq, hv_eq])
  exact hEq ▸ tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt (P := fun _ ↦ P)
    (P' := multivariateGaussian 0 S) (P'' := P') (r := fun n : ℕ ↦ √(n : ℝ)) (Y := Y)
    (θ := θ_p) hS (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    (hsmul ▸ tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      (hindep.comp (fun _ ↦ empIndVec) (fun _ ↦ Measurable.of_discrete))
      (fun k ↦ ((hZ k).identDistrib (hZ 0)).comp Measurable.of_discrete) hX₀_Lp HasLaw.id)
    (HasLaw.id (μ := multivariateGaussian 0 S)) (fun n ↦ hg_cont.measurable.comp_aemeasurable
      (aemeasurable_empMean (fun k ↦ (hZ k).aemeasurable) n)) hg (hv_nn_eq ▸ hW)

/-- Gaussian CLT for `plugInJointEntropy` (`[Ba2019a, Ba2020]`) under full support. -/
theorem tendstoInDistribution_sqrt_mul_plugInJointEntropy_sub {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z)
    {Z : ℕ → Ω → α × β} (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P)
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 ⟨asympVarJoint p, asympVarJoint_nonneg p⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; √(n : ℝ) * (plugInJointEntropy (fun k : Fin n ↦ Z k.val ω) -
        jointEntropy p)) atTop W (fun _ ↦ P) P' := by
  simpa only [jointMap_toLp, ← plugInJointEntropy_def] using clt_of_fderiv p hindep hZ
    cont_jointMap (hasFDerivAt_jointEntropyVecMap p hp) _ (asympVarJoint_eq_quadForm p) hW

/-- Gaussian CLT for `plugInCondEntropy` (`[Ba2019a, Ba2020]`) under full support. -/
theorem tendstoInDistribution_sqrt_mul_plugInCondEntropy_sub {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z)
    {Z : ℕ → Ω → α × β} (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P)
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 ⟨asympVarCond p, asympVarCond_nonneg p⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; √(n : ℝ) * (plugInCondEntropy (fun k : Fin n ↦ Z k.val ω) -
        condEntropy p)) atTop W (fun _ ↦ P) P' := by
  simpa only [condMap_toLp, ← plugInCondEntropy_def] using clt_of_fderiv p hindep hZ
    cont_condMap (hasFDerivAt_condEntropyVecMap p hp) _ (asympVarCond_eq_quadForm p) hW

/-- Gaussian CLT for `plugInMutualInfo` (`[Ba2019a, Ba2020]`) under full support. -/
theorem tendstoInDistribution_sqrt_mul_plugInMutualInfo_sub {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z)
    {Z : ℕ → Ω → α × β} (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P)
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 ⟨asympVarMutual p, asympVarMutual_nonneg p⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; √(n : ℝ) * (plugInMutualInfo (fun k : Fin n ↦ Z k.val ω) -
        bivarMutualInfo p)) atTop W (fun _ ↦ P) P' := by
  simpa only [miMap_toLp, ← plugInMutualInfo_def] using clt_of_fderiv p hindep hZ
    cont_miMap (hasFDerivAt_mutualInfoVecMap p hp) _ (asympVarMutual_eq_quadForm p) hW

/-- Gaussian CLT for `corrJointEntropy` (`[Ba2019a, Ba2020]`). -/
theorem tendstoInDistribution_sqrt_mul_corrJointEntropy_sub {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z)
    {Z : ℕ → Ω → α × β} (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P)
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 ⟨asympVarJoint p, asympVarJoint_nonneg p⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; √(n : ℝ) * (corrJointEntropy (fun k : Fin n ↦ Z k.val ω) -
        jointEntropy p)) atTop W (fun _ ↦ P) P' :=
  clt_corr (fun _ _ ↦ corrJointEntropy_sub_plugIn)
    (tendstoInDistribution_sqrt_mul_plugInJointEntropy_sub p hp hindep hZ hW)

/-- Gaussian CLT for `corrCondEntropy` (`[Ba2019a, Ba2020]`). -/
theorem tendstoInDistribution_sqrt_mul_corrCondEntropy_sub {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z)
    {Z : ℕ → Ω → α × β} (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P)
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 ⟨asympVarCond p, asympVarCond_nonneg p⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; √(n : ℝ) * (corrCondEntropy (fun k : Fin n ↦ Z k.val ω) -
        condEntropy p)) atTop W (fun _ ↦ P) P' :=
  clt_corr (fun _ _ ↦ corrCondEntropy_sub_plugIn)
    (tendstoInDistribution_sqrt_mul_plugInCondEntropy_sub p hp hindep hZ hW)

/-- Gaussian CLT for `corrMutualInfo` (`[Ba2019a, Ba2020]`). -/
theorem tendstoInDistribution_sqrt_mul_corrMutualInfo_sub {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z)
    {Z : ℕ → Ω → α × β} (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P)
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 ⟨asympVarMutual p, asympVarMutual_nonneg p⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; √(n : ℝ) * (corrMutualInfo (fun k : Fin n ↦ Z k.val ω) -
        bivarMutualInfo p)) atTop W (fun _ ↦ P) P' :=
  clt_corr (fun _ _ ↦ corrMutualInfo_sub_plugIn)
    (tendstoInDistribution_sqrt_mul_plugInMutualInfo_sub p hp hindep hZ hW)

end GaussianDeltaCLT

end StrongLawAndCLT

end Papers.arxiv_2610_02558
