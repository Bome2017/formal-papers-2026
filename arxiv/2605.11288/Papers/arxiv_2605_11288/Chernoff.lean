module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, António Girão,
   Bertille Granet, Gal Kronenberg, "On $2$-factors of Hamiltonian graphs", arXiv:2605.11288,
   https://arxiv.org/abs/2605.11288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Moments.Basic

/-!
# Chernoff Concentration Bounds for Bernoulli Sums and Hypergeometric Variables

Formalization of the multiplicative Chernoff inequalities used in Alberto Espuny Díaz,
António Girão, Bertille Granet, and Gal Kronenberg, *"On $2$-factors of Hamiltonian graphs"*
(`arXiv:2605.11288`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
built using `PaperLib`'s finite-population Hoeffding comparison (`HoeffdingComparison`) and
`TauCeti`'s binomial, hypergeometric, uniform, and moment-generating function APIs.

## Main declarations

- `Papers.arxiv_2605_11288.chernoff_Icc_sum_abs_ge`,
  `Papers.arxiv_2605_11288.chernoff_bernoulli_sum_abs_ge`: two-sided multiplicative Chernoff
  bound `2 * exp (-δ ^ 2 * μ / 3)` for sums of independent `[0, 1]`-valued or `{0, 1}`-valued
  random variables.
- `Papers.arxiv_2605_11288.chernoff_Icc_sum_le_one_sub_mul`,
  `Papers.arxiv_2605_11288.chernoff_bernoulli_sum_le_one_sub_mul`,
  `Papers.arxiv_2605_11288.chernoff_Icc_sum_ge_one_add_mul`,
  `Papers.arxiv_2605_11288.chernoff_bernoulli_sum_ge_one_add_mul`: one-sided lower- and
  upper-tail multiplicative Chernoff bounds for independent sums.
- `Papers.arxiv_2605_11288.chernoff_uniformPi_indicator_abs_ge`,
  `Papers.arxiv_2605_11288.chernoff_uniformPi_indicator_le`,
  `Papers.arxiv_2605_11288.chernoff_uniformPi_indicator_lt`,
  `Papers.arxiv_2605_11288.exists_mem_of_measureReal_lt_one_uniformPi`: specialization to
  independent uniform choices from finite lists on a product measure `Measure.pi`.
- `Papers.arxiv_2605_11288.chernoff_hypergeometric_abs_ge`,
  `Papers.arxiv_2605_11288.chernoff_hypergeometric_hasLaw_abs_ge`: two-sided multiplicative
  Chernoff bound for `TauCeti.Probability.hypergeometricMeasure` and random variables with
  hypergeometric law.
- `Papers.arxiv_2605_11288.chernoff_finset_powersetCard_inter_abs_ge`,
  `Papers.arxiv_2605_11288.chernoff_powersetCard_inter_abs_ge`,
  `Papers.arxiv_2605_11288.chernoff_powersetCard_inter_le_one_sub_mul`,
  `Papers.arxiv_2605_11288.chernoff_powersetCard_inter_ge_one_add_mul`: concentration of
  `#(U ∩ S)` when `U` is sampled uniformly from `s.powersetCard k` or `Finset.univ.powersetCard k`.
-/

public section

noncomputable section

open scoped Finset ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_11288

private lemma abs_sub_ge_subset_union {Ω : Type*} (f : Ω → ℝ) (m δ : ℝ) :
    {ω | δ * m ≤ |f ω - m|} ⊆ {ω | (1 + δ) * m ≤ f ω} ∪ {ω | f ω ≤ (1 - δ) * m} := by
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  rcases le_abs.mp hω with h | h <;> [left; right] <;> linarith

private lemma exp_neg_sq_mul_div_two_le_div_three {m δ : ℝ} (hm : 0 ≤ m) :
    Real.exp (-δ ^ 2 * m / 2) ≤ Real.exp (-δ ^ 2 * m / 3) := by
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ δ ^ 2 * m := by positivity
  linarith

private lemma two_sided_chernoff_combine {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} {m δ : ℝ} (hm : 0 ≤ m)
    (h_up : μ.real {ω | (1 + δ) * m ≤ f ω} ≤ Real.exp (-m * δ ^ 2 / 3))
    (h_lo : μ.real {ω | f ω ≤ (1 - δ) * m} ≤ Real.exp (-m * δ ^ 2 / 2)) :
    μ.real {ω | δ * m ≤ |f ω - m|} ≤ 2 * Real.exp (-δ ^ 2 * m / 3) := by
  have h_le : μ.real {ω | δ * m ≤ |f ω - m|} ≤
      μ.real {ω | (1 + δ) * m ≤ f ω} + μ.real {ω | f ω ≤ (1 - δ) * m} :=
    (measureReal_mono (abs_sub_ge_subset_union f m δ)).trans (measureReal_union_le _ _)
  have h_up' : μ.real {ω | (1 + δ) * m ≤ f ω} ≤ Real.exp (-δ ^ 2 * m / 3) := by
    rw [show -δ ^ 2 * m / 3 = -m * δ ^ 2 / 3 by ring]; exact h_up
  have h_lo' : μ.real {ω | f ω ≤ (1 - δ) * m} ≤ Real.exp (-δ ^ 2 * m / 3) := by
    refine h_lo.trans ?_
    rw [show -m * δ ^ 2 / 2 = -δ ^ 2 * m / 2 by ring]
    exact exp_neg_sq_mul_div_two_le_div_three hm
  linarith

private lemma ae_mem_Icc_of_ae_zero_or_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {Y : Ω → ℝ} (h01 : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1) :
    ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [h01] with ω hω
  rcases hω with h0 | h1 <;> simp [*]

private lemma card_filter_eq_sum_indicator {ι C : Type*} [DecidableEq C] (s : Finset ι)
    (c : C) (ω : ι → C) :
    ((s.filter fun i ↦ ω i = c).card : ℝ) = ∑ i ∈ s, if ω i = c then (1 : ℝ) else 0 := by
  simp [Finset.sum_boole]

/-! ### MGF and elementary calculus bounds -/

private lemma exp_mul_le_one_add_mul_exp_sub_one {t x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (t * x) ≤ 1 + x * (Real.exp t - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm t x]; linarith

private lemma exp_mul_le_exp_mul_exp_sub_one {t x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (t * x) ≤ Real.exp (x * (Real.exp t - 1)) :=
  (exp_mul_le_one_add_mul_exp_sub_one hx0 hx1).trans
    (by simpa [add_comm] using Real.add_one_le_exp (x * (Real.exp t - 1)))

private lemma integrable_of_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (h01 : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) : Integrable X μ :=
  Integrable.of_bound hX.aestronglyMeasurable 1 <| by
    filter_upwards [h01] with ω hω; rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2

private lemma integrable_exp_mul_of_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (h01 : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) μ :=
  Integrable.of_bound
    (Real.continuous_exp.measurable.comp_aemeasurable (hX.const_mul t)).aestronglyMeasurable
    (Real.exp |t|) <| by
    filter_upwards [h01] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr <|
      (mul_le_mul_of_nonneg_right (le_abs_self t) hω.1).trans
        ((mul_le_mul_of_nonneg_left hω.2 (abs_nonneg t)).trans_eq (mul_one |t|))

private lemma mgf_le_exp_integral_mul_exp_sub_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (h01 : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf X μ t ≤ Real.exp (μ[X] * (Real.exp t - 1)) := by
  have hX_int := integrable_of_mem_Icc hX h01
  have h_le : (fun ω ↦ Real.exp (t * X ω)) ≤ᵐ[μ] fun ω ↦ 1 + X ω * (Real.exp t - 1) := by
    filter_upwards [h01] with ω hω; exact exp_mul_le_one_add_mul_exp_sub_one hω.1 hω.2
  calc
    mgf X μ t = ∫ ω, Real.exp (t * X ω) ∂μ := rfl
    _ ≤ ∫ ω, 1 + X ω * (Real.exp t - 1) ∂μ :=
        integral_mono_ae (integrable_exp_mul_of_mem_Icc hX h01 t)
          ((integrable_const (1 : ℝ)).add (hX_int.mul_const _)) h_le
    _ = 1 + μ[X] * (Real.exp t - 1) := by
        rw [integral_add (integrable_const (1 : ℝ)) (hX_int.mul_const _),
          integral_const, integral_mul_const, smul_eq_mul]; simp [measureReal_def]
    _ ≤ Real.exp (μ[X] * (Real.exp t - 1)) := by
        simpa [add_comm] using Real.add_one_le_exp (μ[X] * (Real.exp t - 1))

private lemma mgf_sum_le_exp_mul_exp_sub_one {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t ≤ Real.exp ((∑ i ∈ s, μ[X i]) * (Real.exp t - 1)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rw [h_indep.mgf_sum_of_aemeasurable hX]
  calc
    ∏ i ∈ s, mgf (X i) μ t
        ≤ ∏ i ∈ s, Real.exp (μ[X i] * (Real.exp t - 1)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i hi ↦
            mgf_le_exp_integral_mul_exp_sub_one (hX i hi) (h01 i hi) t
    _ = Real.exp ((∑ i ∈ s, μ[X i]) * (Real.exp t - 1)) := by rw [← Real.exp_sum, Finset.sum_mul]

private lemma exp_two_thirds_le_two : Real.exp (2 / 3 : ℝ) ≤ 2 := by
  have hpow : Real.exp (2 / 3 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (3 : ℕ) := by
    calc
      Real.exp (2 / 3 : ℝ) ^ (3 : ℕ) = Real.exp ((3 : ℕ) * (2 / 3 : ℝ)) :=
        (Real.exp_nat_mul _ 3).symm
      _ = Real.exp ((2 : ℕ) * (1 : ℝ)) := by norm_num
      _ = Real.exp 1 ^ (2 : ℕ) := Real.exp_nat_mul 1 2
      _ < (2.72 : ℝ) ^ (2 : ℕ) := by
        have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 : ℝ)]
      _ < (2 : ℝ) ^ (3 : ℕ) := by norm_num
  by_contra h; push Not at h
  have : (2 : ℝ) ^ (3 : ℕ) ≤ Real.exp (2 / 3 : ℝ) ^ (3 : ℕ) := by gcongr
  linarith

private lemma exp_two_thirds_mul_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (2 * x / 3) ≤ 1 + x := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 / 3 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [show x * (2 / 3 : ℝ) = 2 * x / 3 by ring] at h
  nlinarith [exp_two_thirds_le_two]

private lemma one_add_mul_log_sub_ge_sq_div_three {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ ^ 2 / 3 ≤ (1 + δ) * Real.log (1 + δ) - δ := by
  let f : ℝ → ℝ := fun x ↦ (1 + x) * Real.log (1 + x) - x - x ^ 2 / 3
  have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (Real.log (1 + x) - 2 * x / 3) x :=
    fun x hx ↦ by
      have hpos : (0 : ℝ) < 1 + x := by linarith [hx.1]
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      have hsub := ((h1.mul ((Real.hasDerivAt_log hpos.ne').comp x h1)).sub
        (hasDerivAt_id x)).sub ((hasDerivAt_pow 2 x).div_const 3)
      convert hsub using 1 <;> [rfl; (dsimp; field_simp [hpos.ne']; ring)]
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [(hf_deriv x (interior_subset hx)).deriv, interior_Icc] at *
        linarith [Real.log_exp (2 * x / 3),
          Real.log_le_log (Real.exp_pos (2 * x / 3))
            (exp_two_thirds_mul_le_one_add hx.1.le hx.2.le)]
  have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨hδ0, hδ1⟩ hδ0
  dsimp [f] at hle; norm_num at hle; linarith

private lemma one_sub_mul_log_add_ge_sq_div_two {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    δ ^ 2 / 2 ≤ (1 - δ) * Real.log (1 - δ) + δ := by
  let g : ℝ → ℝ := fun x ↦ (1 - x) * Real.log (1 - x) + x - x ^ 2 / 2
  have hg_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (-Real.log (1 - x) - x) x :=
    fun x hx ↦ by
      have hpos : (0 : ℝ) < 1 - x := by linarith [hx.2]
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
      have hsub := ((h1.mul ((Real.hasDerivAt_log hpos.ne').comp x h1)).add
        (hasDerivAt_id x)).sub ((hasDerivAt_pow 2 x).div_const 2)
      convert hsub using 1 <;> [rfl; (dsimp; field_simp [hpos.ne']; ring)]
  have hmono : MonotoneOn g (Set.Ico (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [(hg_deriv x (interior_subset hx)).deriv, interior_Ico] at *
        have hexp : 1 - x ≤ Real.exp (-x) := by
          simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
        linarith [Real.log_exp (-x), Real.log_le_log (by linarith [hx.2] : (0 : ℝ) < 1 - x) hexp]
  have hle := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hδ0, hδ1⟩ hδ0
  dsimp [g] at hle; norm_num at hle; linarith

private lemma upper_tail_chernoff_of_mgf_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {m δ : ℝ}
    (hm : 0 ≤ m) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hint : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Y ω)) μ)
    (hmgf : ∀ t : ℝ, mgf Y μ t ≤ Real.exp (m * (Real.exp t - 1))) :
    μ.real {ω | (1 + δ) * m ≤ Y ω} ≤ Real.exp (-m * δ ^ 2 / 3) := by
  let t : ℝ := Real.log (1 + δ)
  have hexpt : Real.exp t = 1 + δ := Real.exp_log (by linarith)
  have h_calc := one_add_mul_log_sub_ge_sq_div_three hδ0 hδ1
  calc
    μ.real {ω | (1 + δ) * m ≤ Y ω}
        ≤ Real.exp (-t * ((1 + δ) * m)) * mgf Y μ t :=
          measure_ge_le_exp_mul_mgf ((1 + δ) * m) (Real.log_nonneg (by linarith)) (hint t)
    _ ≤ Real.exp (-t * ((1 + δ) * m)) * Real.exp (m * (Real.exp t - 1)) :=
        mul_le_mul_of_nonneg_left (hmgf t) (Real.exp_pos _).le
    _ = Real.exp (-m * ((1 + δ) * Real.log (1 + δ) - δ)) := by
        rw [← Real.exp_add]; congr 1; rw [hexpt]; dsimp [t]; ring
    _ ≤ Real.exp (-m * δ ^ 2 / 3) := Real.exp_le_exp.mpr (by nlinarith)

private lemma lower_tail_chernoff_of_mgf_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {m δ : ℝ}
    (hm : 0 ≤ m) (hδ0 : 0 ≤ δ) (h_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hint : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Y ω)) μ)
    (hmgf : ∀ t : ℝ, mgf Y μ t ≤ Real.exp (m * (Real.exp t - 1))) :
    μ.real {ω | Y ω ≤ (1 - δ) * m} ≤ Real.exp (-m * δ ^ 2 / 2) := by
  rcases lt_trichotomy δ 1 with hδ1 | rfl | hδ1
  · let t : ℝ := Real.log (1 - δ)
    have hexpt : Real.exp t = 1 - δ := Real.exp_log (by linarith)
    have h_calc := one_sub_mul_log_add_ge_sq_div_two hδ0 hδ1
    calc
      μ.real {ω | Y ω ≤ (1 - δ) * m}
          ≤ Real.exp (-t * ((1 - δ) * m)) * mgf Y μ t :=
            measure_le_le_exp_mul_mgf ((1 - δ) * m)
              (Real.log_nonpos (by linarith) (by linarith)) (hint t)
      _ ≤ Real.exp (-t * ((1 - δ) * m)) * Real.exp (m * (Real.exp t - 1)) :=
          mul_le_mul_of_nonneg_left (hmgf t) (Real.exp_pos _).le
      _ = Real.exp (-m * ((1 - δ) * Real.log (1 - δ) + δ)) := by
          rw [← Real.exp_add]; congr 1; rw [hexpt]; dsimp [t]; ring
      _ ≤ Real.exp (-m * δ ^ 2 / 2) := Real.exp_le_exp.mpr (by nlinarith)
  · have h_bound : ∀ r : ℕ, μ.real {ω | Y ω ≤ 0} ≤ Real.exp (m * (Real.exp (-(r : ℝ)) - 1)) :=
      fun r ↦ (measure_le_le_exp_mul_mgf (μ := μ) (X := Y) (t := -(r : ℝ)) 0
        (neg_nonpos.mpr (Nat.cast_nonneg r))
          (hint (-(r : ℝ)))).trans (by simpa using hmgf (-(r : ℝ)))
    have htend : Filter.Tendsto (fun r : ℕ ↦ Real.exp (m * (Real.exp (-(r : ℝ)) - 1)))
        Filter.atTop (nhds (Real.exp (m * (0 - 1)))) :=
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const))).continuousAt.tendsto.comp
        (Real.tendsto_exp_atBot.comp
          (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    have hle_neg : μ.real {ω | Y ω ≤ 0} ≤ Real.exp (-m) := by
      simpa using le_of_tendsto_of_tendsto tendsto_const_nhds htend
        (Filter.Eventually.of_forall h_bound)
    rw [show (1 - (1 : ℝ)) * m = 0 by ring, show -m * (1 : ℝ) ^ 2 / 2 = -m / 2 by ring]
    exact hle_neg.trans (Real.exp_le_exp.mpr (by linarith))
  · rcases hm.eq_or_lt with rfl | hm_pos
    · simp
    · have hsub : {ω | Y ω ≤ (1 - δ) * m} ⊆ {ω | ¬ (0 ≤ Y ω)} := fun ω hω h0 ↦ by
        have hneg : (1 - δ) * m < 0 := mul_neg_of_neg_of_pos (by linarith) hm_pos
        linarith [Set.mem_ofPred_eq.mp hω]
      rw [measureReal_def, measure_mono_null hsub (ae_iff.mp h_nonneg), ENNReal.toReal_zero]
      exact (Real.exp_pos _).le

/-! ### Independent Bernoulli and `[0, 1]`-valued sums -/

section BernoulliSum

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}

private lemma measureReal_sum_ge_one_add_mul_le_exp_div_three
    (h_indep : iIndepFun X μ) {s : Finset ι} {δ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | (1 + δ) * (∑ i ∈ s, μ[X i]) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(∑ i ∈ s, μ[X i]) * δ ^ 2 / 3) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hm : 0 ≤ ∑ i ∈ s, μ[X i] :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  exact upper_tail_chernoff_of_mgf_le hm hδ0 hδ1
    (fun t ↦ h_indep.integrable_exp_mul_sum_of_aemeasurable hX fun i hi ↦
      integrable_exp_mul_of_mem_Icc (hX i hi) (h01 i hi) t)
    (mgf_sum_le_exp_mul_exp_sub_one h_indep hX h01)

private lemma measureReal_sum_le_one_sub_mul_le_exp
    (h_indep : iIndepFun X μ) {s : Finset ι} {δ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ0 : 0 ≤ δ) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, μ[X i])} ≤
      Real.exp (-(∑ i ∈ s, μ[X i]) * δ ^ 2 / 2) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hm : 0 ≤ ∑ i ∈ s, μ[X i] :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  have hae_nonneg : ∀ᵐ ω ∂μ, 0 ≤ ∑ i ∈ s, X i ω := by
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ s, 0 ≤ X i ω :=
      (ae_ball_iff s.countable_toSet).mpr fun i hi ↦ (h01 i hi).mono fun _ hω ↦ hω.1
    filter_upwards [hall] with ω hω
    exact Finset.sum_nonneg hω
  exact lower_tail_chernoff_of_mgf_le hm hδ0 hae_nonneg
    (fun t ↦ h_indep.integrable_exp_mul_sum_of_aemeasurable hX fun i hi ↦
      integrable_exp_mul_of_mem_Icc (hX i hi) (h01 i hi) t)
    (mgf_sum_le_exp_mul_exp_sub_one h_indep hX h01)

/-- One-sided upper-tail multiplicative Chernoff bound for a finite sum of mutually independent
`[0, 1]`-valued random variables. -/
theorem chernoff_Icc_sum_ge_one_add_mul (h_indep : iIndepFun X μ) {s : Finset ι} {δ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | (1 + δ) * (∑ i ∈ s, μ[X i]) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-δ ^ 2 * (∑ i ∈ s, μ[X i]) / 3) := by
  rw [show -δ ^ 2 * (∑ i ∈ s, μ[X i]) / 3 = -(∑ i ∈ s, μ[X i]) * δ ^ 2 / 3 by ring]
  exact measureReal_sum_ge_one_add_mul_le_exp_div_three h_indep hX h01 hδ0 hδ1

/-- One-sided lower-tail multiplicative Chernoff bound for a finite sum of mutually independent
`[0, 1]`-valued random variables. -/
theorem chernoff_Icc_sum_le_one_sub_mul (h_indep : iIndepFun X μ) {s : Finset ι} {δ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ0 : 0 ≤ δ) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, μ[X i])} ≤
      Real.exp (-δ ^ 2 * (∑ i ∈ s, μ[X i]) / 2) := by
  rw [show -δ ^ 2 * (∑ i ∈ s, μ[X i]) / 2 = -(∑ i ∈ s, μ[X i]) * δ ^ 2 / 2 by ring]
  exact measureReal_sum_le_one_sub_mul_le_exp h_indep hX h01 hδ0

/-- Two-sided multiplicative Chernoff bound for a finite sum of mutually independent
`[0, 1]`-valued random variables and `0 ≤ δ ≤ 1`. -/
theorem chernoff_Icc_sum_abs_ge (h_indep : iIndepFun X μ) {s : Finset ι} {δ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | δ * (∑ i ∈ s, μ[X i]) ≤ |∑ i ∈ s, X i ω - ∑ i ∈ s, μ[X i]|} ≤
      2 * Real.exp (-δ ^ 2 * (∑ i ∈ s, μ[X i]) / 3) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hm : 0 ≤ ∑ i ∈ s, μ[X i] :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  exact two_sided_chernoff_combine hm
    (measureReal_sum_ge_one_add_mul_le_exp_div_three h_indep hX h01 hδ0 hδ1)
    (measureReal_sum_le_one_sub_mul_le_exp h_indep hX h01 hδ0)

/-- One-sided upper-tail multiplicative Chernoff bound for a finite sum of independent
`{0, 1}`-valued Bernoulli random variables. -/
theorem chernoff_bernoulli_sum_ge_one_add_mul (h_indep : iIndepFun X μ) {s : Finset ι} {δ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | (1 + δ) * (∑ i ∈ s, μ[X i]) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-δ ^ 2 * (∑ i ∈ s, μ[X i]) / 3) :=
  chernoff_Icc_sum_ge_one_add_mul h_indep hX
    (fun i hi ↦ ae_mem_Icc_of_ae_zero_or_one (h01 i hi)) hδ0 hδ1

/-- One-sided lower-tail multiplicative Chernoff bound for a finite sum of independent
`{0, 1}`-valued Bernoulli random variables. -/
theorem chernoff_bernoulli_sum_le_one_sub_mul (h_indep : iIndepFun X μ) {s : Finset ι} {δ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1) (hδ0 : 0 ≤ δ) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, μ[X i])} ≤
      Real.exp (-δ ^ 2 * (∑ i ∈ s, μ[X i]) / 2) :=
  chernoff_Icc_sum_le_one_sub_mul h_indep hX
    (fun i hi ↦ ae_mem_Icc_of_ae_zero_or_one (h01 i hi)) hδ0

/-- Two-sided multiplicative Chernoff bound for a finite sum of independent `{0, 1}`-valued
Bernoulli random variables and `0 ≤ δ ≤ 1`. -/
theorem chernoff_bernoulli_sum_abs_ge (h_indep : iIndepFun X μ) {s : Finset ι} {δ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | δ * (∑ i ∈ s, μ[X i]) ≤ |∑ i ∈ s, X i ω - ∑ i ∈ s, μ[X i]|} ≤
      2 * Real.exp (-δ ^ 2 * (∑ i ∈ s, μ[X i]) / 3) :=
  chernoff_Icc_sum_abs_ge h_indep hX
    (fun i hi ↦ ae_mem_Icc_of_ae_zero_or_one (h01 i hi)) hδ0 hδ1

end BernoulliSum

/-! ### Independent uniform list-choice product spaces -/

section UniformPi

variable {ι C : Type*} [Fintype ι] [MeasurableSpace C] [MeasurableSingletonClass C]

/-- The product of uniform measures on nonempty finite subsets `L i ⊆ C` is a probability
measure. -/
theorem isProbabilityMeasure_uniformPi (L : ι → Finset C) (hL : ∀ i, (L i).Nonempty) :
    IsProbabilityMeasure (Measure.pi fun i : ι ↦ uniformOn (L i : Set C)) := by
  have : ∀ i, IsProbabilityMeasure (uniformOn (L i : Set C)) := fun i ↦
    isProbabilityMeasure_uniformOn (L i).finite_toSet (hL i)
  infer_instance

/-- Almost every sample from `Measure.pi (fun i ↦ uniformOn (L i : Set C))` picks an element of
`L i` at every coordinate `i`. -/
theorem ae_mem_uniformPi (L : ι → Finset C) (hL : ∀ i, (L i).Nonempty) :
    ∀ᵐ ω ∂(Measure.pi fun i : ι ↦ uniformOn (L i : Set C)), ∀ i, ω i ∈ L i := by
  have hprob : ∀ i, IsProbabilityMeasure (uniformOn (L i : Set C)) := fun i ↦
    isProbabilityMeasure_uniformOn (L i).finite_toSet (hL i)
  have hpi : IsProbabilityMeasure (Measure.pi fun i : ι ↦ uniformOn (L i : Set C)) :=
    isProbabilityMeasure_uniformPi L hL
  rw [ae_iff]
  have hset : {ω : ι → C | ¬∀ i, ω i ∈ L i} = (Set.univ.pi fun i ↦ (L i : Set C))ᶜ := by
    ext ω; simp
  rw [hset, measure_compl (MeasurableSet.univ_pi fun i ↦ (L i).measurableSet) (measure_ne_top _ _),
    Measure.pi_pi]
  have hprod : (∏ i : ι, uniformOn (L i : Set C) (L i : Set C)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ uniformOn_self (L i).finite_toSet (hL i)
  simp [hprod]

/-- Probabilistic-method extraction on `Measure.pi (fun i ↦ uniformOn (L i : Set C))`: if a bad
event has probability strictly less than `1`, then there exists a valid selection `ω` with
`ω i ∈ L i` for all `i` that avoids the bad event. -/
theorem exists_mem_of_measureReal_lt_one_uniformPi (L : ι → Finset C) (hL : ∀ i, (L i).Nonempty)
    {bad : Set (ι → C)}
    (hbad : (Measure.pi fun i : ι ↦ uniformOn (L i : Set C)).real bad < 1) :
    ∃ ω : ι → C, (∀ i, ω i ∈ L i) ∧ ω ∉ bad := by
  have hpi : IsProbabilityMeasure (Measure.pi fun i : ι ↦ uniformOn (L i : Set C)) :=
    isProbabilityMeasure_uniformPi L hL
  set μ := Measure.pi fun i : ι ↦ uniformOn (L i : Set C)
  by_contra hnone
  push Not at hnone
  have hsub : {ω : ι → C | ∀ i, ω i ∈ L i} ⊆ bad := hnone
  have hae_bad : ∀ᵐ ω ∂μ, ω ∈ bad := (ae_mem_uniformPi L hL).mono hsub
  have hfull : μ.real bad = 1 := by
    have hcompl : μ badᶜ = 0 := ae_iff.mp hae_bad
    have hbad1 : μ bad = 1 := by
      have hle : (1 : ENNReal) ≤ μ bad + μ badᶜ := by
        calc
          (1 : ENNReal) = μ Set.univ := (measure_univ).symm
          _ = μ (bad ∪ badᶜ) := by rw [Set.union_compl_self]
          _ ≤ μ bad + μ badᶜ := measure_union_le _ _
      rw [hcompl, add_zero] at hle
      exact le_antisymm (prob_le_one) hle
    rw [measureReal_def, hbad1, ENNReal.toReal_one]
  linarith

/-- Expectation of a single coordinate indicator `1_{ω i = c}` under the product uniform measure
`Measure.pi (fun j ↦ uniformOn (L j : Set C))`. -/
theorem integral_uniformPi_indicator [DecidableEq C] (L : ι → Finset C) (hL : ∀ i, (L i).Nonempty)
    (i : ι) (c : C) :
    ∫ ω, (if ω i = c then (1 : ℝ) else 0)
        ∂(Measure.pi fun j : ι ↦ uniformOn (L j : Set C)) =
      if c ∈ L i then ((L i).card : ℝ)⁻¹ else 0 := by
  have hprob : ∀ j, IsProbabilityMeasure (uniformOn (L j : Set C)) := fun j ↦
    isProbabilityMeasure_uniformOn (L j).finite_toSet (hL j)
  have hmp : MeasurePreserving (Function.eval i)
      (Measure.pi fun j : ι ↦ uniformOn (L j : Set C)) (uniformOn (L i : Set C)) :=
    measurePreserving_eval (fun j : ι ↦ uniformOn (L j : Set C)) i
  have hmeas : Measurable (fun x : C ↦ if x = c then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_singleton c) measurable_const measurable_const
  have hcomp : ∫ ω, (if ω i = c then (1 : ℝ) else 0)
        ∂(Measure.pi fun j : ι ↦ uniformOn (L j : Set C)) =
      ∫ x, (if x = c then (1 : ℝ) else 0) ∂(uniformOn (L i : Set C)) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
      hmeas.aestronglyMeasurable]
  rw [hcomp, Finset.integral_uniformOn_finset, smul_eq_mul]
  by_cases hc : c ∈ L i <;> simp [hc]

private lemma iIndepFun_uniformPi_indicator [DecidableEq C] (L : ι → Finset C)
    (hL : ∀ i, (L i).Nonempty) (c : C) :
    iIndepFun (fun i (ω : ι → C) ↦ if ω i = c then (1 : ℝ) else 0)
      (Measure.pi fun i : ι ↦ uniformOn (L i : Set C)) := by
  have : ∀ i, IsProbabilityMeasure (uniformOn (L i : Set C)) := fun i ↦
    isProbabilityMeasure_uniformOn (L i).finite_toSet (hL i)
  exact iIndepFun_pi fun _ ↦
    (Measurable.ite (measurableSet_singleton c) measurable_const measurable_const).aemeasurable

/-- Two-sided multiplicative Chernoff bound for the count of coordinates in `s` taking a fixed
value `c` under independent uniform choices `ω i ∈ L i`. -/
theorem chernoff_uniformPi_indicator_abs_ge [DecidableEq C] (L : ι → Finset C)
    (hL : ∀ i, (L i).Nonempty) (s : Finset ι) (c : C) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun i : ι ↦ uniformOn (L i : Set C)).real
        {ω | δ * (∑ i ∈ s, if c ∈ L i then ((L i).card : ℝ)⁻¹ else 0) ≤
          |((s.filter fun i ↦ ω i = c).card : ℝ) -
            ∑ i ∈ s, if c ∈ L i then ((L i).card : ℝ)⁻¹ else 0|} ≤
      2 * Real.exp (-δ ^ 2 * (∑ i ∈ s, if c ∈ L i then ((L i).card : ℝ)⁻¹ else 0) / 3) := by
  set μ := Measure.pi fun i : ι ↦ uniformOn (L i : Set C)
  have hmeas : Measurable (fun x : C ↦ if x = c then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_singleton c) measurable_const measurable_const
  have hmain := chernoff_bernoulli_sum_abs_ge (iIndepFun_uniformPi_indicator L hL c) (s := s)
    (fun i _ ↦ (hmeas.comp (measurable_pi_apply i)).aemeasurable)
    (fun i _ ↦ Filter.Eventually.of_forall fun ω ↦ by split_ifs <;> simp) hδ0 hδ1
  have hint : ∑ i ∈ s, μ[fun ω ↦ if ω i = c then (1 : ℝ) else 0] =
      ∑ i ∈ s, if c ∈ L i then ((L i).card : ℝ)⁻¹ else 0 :=
    Finset.sum_congr rfl fun i _ ↦ integral_uniformPi_indicator L hL i c
  rw [hint] at hmain
  simpa only [← card_filter_eq_sum_indicator] using hmain

/-- One-sided lower-tail multiplicative Chernoff bound for the count of coordinates in `s`
taking a fixed value `c` under independent uniform choices `ω i ∈ L i`. -/
theorem chernoff_uniformPi_indicator_le [DecidableEq C] (L : ι → Finset C)
    (hL : ∀ i, (L i).Nonempty) (s : Finset ι) (c : C) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    (Measure.pi fun i : ι ↦ uniformOn (L i : Set C)).real
        {ω | ((s.filter fun i ↦ ω i = c).card : ℝ) ≤
          (1 - δ) * (∑ i ∈ s, if c ∈ L i then ((L i).card : ℝ)⁻¹ else 0)} ≤
      Real.exp (-δ ^ 2 * (∑ i ∈ s, if c ∈ L i then ((L i).card : ℝ)⁻¹ else 0) / 2) := by
  set μ := Measure.pi fun i : ι ↦ uniformOn (L i : Set C)
  have hmeas : Measurable (fun x : C ↦ if x = c then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_singleton c) measurable_const measurable_const
  have hmain := chernoff_bernoulli_sum_le_one_sub_mul
    (iIndepFun_uniformPi_indicator L hL c) (s := s)
    (fun i _ ↦ (hmeas.comp (measurable_pi_apply i)).aemeasurable)
    (fun i _ ↦ Filter.Eventually.of_forall fun ω ↦ by split_ifs <;> simp) hδ0
  have hint : ∑ i ∈ s, μ[fun ω ↦ if ω i = c then (1 : ℝ) else 0] =
      ∑ i ∈ s, if c ∈ L i then ((L i).card : ℝ)⁻¹ else 0 :=
    Finset.sum_congr rfl fun i _ ↦ integral_uniformPi_indicator L hL i c
  rw [hint] at hmain
  simpa only [← card_filter_eq_sum_indicator] using hmain

/-- Strict lower-tail multiplicative Chernoff bound for the count of coordinates in `s` taking a
fixed value `c` under independent uniform choices `ω i ∈ L i`. -/
theorem chernoff_uniformPi_indicator_lt [DecidableEq C] (L : ι → Finset C)
    (hL : ∀ i, (L i).Nonempty) (s : Finset ι) (c : C) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    (Measure.pi fun i : ι ↦ uniformOn (L i : Set C)).real
        {ω | ((s.filter fun i ↦ ω i = c).card : ℝ) <
          (1 - δ) * (∑ i ∈ s, if c ∈ L i then ((L i).card : ℝ)⁻¹ else 0)} ≤
      Real.exp (-δ ^ 2 * (∑ i ∈ s, if c ∈ L i then ((L i).card : ℝ)⁻¹ else 0) / 2) := by
  have : IsProbabilityMeasure (Measure.pi fun i : ι ↦ uniformOn (L i : Set C)) :=
    isProbabilityMeasure_uniformPi L hL
  refine (measureReal_mono (s₂ := {ω | ((s.filter fun i ↦ ω i = c).card : ℝ) ≤
      (1 - δ) * (∑ i ∈ s, if c ∈ L i then ((L i).card : ℝ)⁻¹ else 0)})
    (fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; exact le_of_lt hω)
    (measure_ne_top _ _)).trans ?_
  exact chernoff_uniformPi_indicator_le L hL s c hδ0

end UniformPi

/-! ### Hypergeometric concentration and uniform fixed-size subset sampling -/

section Hypergeometric

private lemma convexOn_exp_const_mul (t : ℝ) :
    ConvexOn ℝ Set.univ (fun y : ℝ ↦ Real.exp (t * y)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa [smul_eq_mul, mul_add, mul_left_comm, mul_comm] using
    convexOn_exp.2 (Set.mem_univ (t * x)) (Set.mem_univ (t * y)) ha hb hab

private lemma card_filter_lt_fin {N K : ℕ} (hK : K ≤ N) :
    #(Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < K) = K := by
  have h : (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < K) =
      (Finset.univ : Finset (Fin K)).map (Fin.castLEEmb hK) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private def sampleImg {N n : ℕ} (hn : n ≤ N) (π : Equiv.Perm (Fin N)) : Finset (Fin N) :=
  Finset.univ.image (fun i : Fin n ↦ π (Fin.castLEEmb hn i))

private lemma sampleImg_mem_powersetCard {N n : ℕ} (hn : n ≤ N) (π : Equiv.Perm (Fin N)) :
    sampleImg hn π ∈ (Finset.univ : Finset (Fin N)).powersetCard n := by
  refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
  have hinj : Function.Injective (fun i : Fin n ↦ π (Fin.castLEEmb hn i)) :=
    π.injective.comp (Fin.castLEEmb hn).injective
  rw [sampleImg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma sampleImg_fiber_card_eq {N n : ℕ} (hn : n ≤ N) {A B : Finset (Fin N)}
    (hA : A ∈ (Finset.univ : Finset (Fin N)).powersetCard n)
    (hB : B ∈ (Finset.univ : Finset (Fin N)).powersetCard n) :
    #(Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ sampleImg hn π = A) =
      #(Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ sampleImg hn π = B) := by
  have hAc : #A = n := (Finset.mem_powersetCard.mp hA).2
  have hBc : #B = n := (Finset.mem_powersetCard.mp hB).2
  let e₁ : A ≃ B := Finset.equivOfCardEq (by rw [hAc, hBc])
  let e₂ : (Aᶜ : Finset (Fin N)) ≃ (Bᶜ : Finset (Fin N)) :=
    Finset.equivOfCardEq (by simp [Finset.card_compl, hAc, hBc])
  let σ : Equiv.Perm (Fin N) :=
    { toFun := fun x ↦ if hx : x ∈ A then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).1
      invFun := fun y ↦ if hy : y ∈ B then (e₁.symm ⟨y, hy⟩).1 else (e₂.symm ⟨y,
        Finset.mem_compl.mpr hy⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x ∈ A <;> simp [hx, (by first | exact (e₁ ⟨x, hx⟩).2 |
          exact Finset.mem_compl.mp (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).2)]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ B <;> simp [hy, (by first | exact (e₁.symm ⟨y, hy⟩).2 |
          exact Finset.mem_compl.mp (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).2)] }
  have hσ_mem : ∀ x : Fin N, σ x ∈ B ↔ x ∈ A := fun x ↦ by
    by_cases hx : x ∈ A
    · simp [σ, hx, (e₁ ⟨x, hx⟩).2]
    · simp [σ, hx, Finset.mem_compl.mp (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).2]
  have hmul : ∀ π : Equiv.Perm (Fin N), sampleImg hn (σ * π) = B ↔ sampleImg hn π = A := fun π ↦ by
    constructor <;> intro h <;> ext y
    · have hy : σ y ∈ sampleImg hn (σ * π) ↔ y ∈ sampleImg hn π := by
        simp [sampleImg, Equiv.Perm.mul_apply, σ.injective.eq_iff]
      rw [← hσ_mem y, ← h, hy]
    · have hy : y ∈ sampleImg hn (σ * π) ↔ σ.symm y ∈ sampleImg hn π := by
        simp only [sampleImg, Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by rw [← hi, σ.symm_apply_apply]⟩,
          fun ⟨i, hi⟩ ↦ ⟨i, by rw [hi, σ.apply_symm_apply]⟩⟩
      rw [hy, h, ← hσ_mem (σ.symm y), σ.apply_symm_apply]
  refine Finset.card_bij (fun π _ ↦ σ * π)
    (fun π hπ ↦ by simp only [Finset.mem_filter, Finset.mem_univ,
      true_and] at hπ ⊢; exact (hmul π).mpr hπ)
    (fun _ _ _ _ h ↦ mul_left_cancel h) fun π' hπ' ↦ ⟨σ⁻¹ * π', ?_, mul_inv_cancel_left σ π'⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ' ⊢
  rwa [← hmul (σ⁻¹ * π'), mul_inv_cancel_left]

private lemma factorial_inv_mul_sum_perm_eq_choose_inv_mul_sum_powersetCard
    {N n : ℕ} (hn : n ≤ N) (g : Finset (Fin N) → ℝ) :
    (Nat.factorial N : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin N), g (sampleImg hn π) =
      (N.choose n : ℝ)⁻¹ * ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard n, g A := by
  let A₀ := sampleImg hn (1 : Equiv.Perm (Fin N))
  have hA₀ : A₀ ∈ (Finset.univ : Finset (Fin N)).powersetCard n := sampleImg_mem_powersetCard hn 1
  let c : ℕ := #(Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ sampleImg hn π = A₀)
  have hc_pos : 0 < c := Finset.card_pos.mpr ⟨1, by simp [A₀]⟩
  have hsum : ∀ h : Finset (Fin N) → ℝ,
      ∑ π : Equiv.Perm (Fin N), h (sampleImg hn π) =
        (c : ℝ) * ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard n, h A := by
    intro h
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin N)).powersetCard n)
      (fun π _ ↦ sampleImg_mem_powersetCard hn π) (fun π ↦ h (sampleImg hn π)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hconst : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin N) ↦ sampleImg hn π = A),
        h (sampleImg hn π) =
        ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin N) ↦ sampleImg hn π = A), h A :=
      Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, sampleImg_fiber_card_eq hn hA hA₀]
  have hcount : (Nat.factorial N : ℝ) = (c : ℝ) * (N.choose n : ℝ) := by
    have h1 := hsum (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Finset.card_powersetCard] at h1
    exact h1
  rw [hsum g, hcount]
  field_simp [Nat.cast_ne_zero.mpr hc_pos.ne', Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hn),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)]

private lemma pi_uniformOn_univ_eq_uniformOn_univ (n N : ℕ) (hN : 0 < N) :
    Measure.pi (fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin N))) =
      uniformOn (Set.univ : Set (Fin n → Fin N)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  apply Measure.ext_of_singleton
  intro σ
  have hpi : ({σ} : Set (Fin n → Fin N)) = Set.univ.pi (fun i : Fin n ↦ ({σ i} : Set (Fin N))) :=
    by ext f; simp [funext_iff]
  have hsing : ∀ i : Fin n, uniformOn (Set.univ : Set (Fin N)) {σ i} = (N : ℝ≥0∞)⁻¹ := fun i ↦ by
    simpa [Finset.coe_univ] using Finset.uniformOn_coe_finset_apply_singleton Finset.univ (σ i)
  have hRHS : uniformOn (Set.univ : Set (Fin n → Fin N)) {σ} = ((N ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
    simpa [Finset.coe_univ, Fintype.card_fun, Fintype.card_fin] using
      Finset.uniformOn_coe_finset_apply_singleton (Finset.univ : Finset (Fin n → Fin N)) σ
  calc
    (Measure.pi fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin N))) {σ}
        = (Measure.pi fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin N)))
            (Set.univ.pi fun i : Fin n ↦ ({σ i} : Set (Fin N))) := by rw [hpi]
    _ = ∏ i : Fin n, uniformOn (Set.univ : Set (Fin N)) {σ i} := Measure.pi_pi _ _
    _ = ((N ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
          simp_rw [hsing, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Nat.cast_pow, ENNReal.inv_pow]
    _ = uniformOn (Set.univ : Set (Fin n → Fin N)) {σ} := hRHS.symm

private lemma hasLaw_indicator_lt_uniformOn_univ {N K : ℕ} (hK : K ≤ N) (hN : 0 < N) :
    HasLaw (fun j : Fin N ↦ if (j : ℕ) < K then (1 : ℕ) else 0)
      Ber((1 : ℕ), 0, ⟨(K : ℝ) / N, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        div_le_one_of_le₀ (by exact_mod_cast hK) (Nat.cast_nonneg _)⟩)
      (uniformOn (Set.univ : Set (Fin N))) := by
  let p : unitInterval :=
    ⟨(K : ℝ) / N, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (by exact_mod_cast hK) (Nat.cast_nonneg _)⟩
  let f : Fin N → ℕ := fun j ↦ if (j : ℕ) < K then 1 else 0
  refine ⟨Measurable.of_discrete.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k)]
  have hpre : f ⁻¹' {k} =
      ((Finset.univ.filter fun j : Fin N ↦ f j = k : Finset (Fin N)) : Set (Fin N)) := by
    ext j; simp
  have hU : uniformOn (Set.univ : Set (Fin N))
      ((Finset.univ.filter fun j : Fin N ↦ f j = k : Finset (Fin N)) : Set (Fin N)) =
      (#(Finset.univ.filter fun j : Fin N ↦ f j = k) : ℝ≥0∞) / (N : ℝ≥0∞) := by
    simpa [Finset.coe_univ, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] using
      (uniformOn_apply_finset (s := (Finset.univ : Finset (Fin N)))
        (t := Finset.univ.filter fun j : Fin N ↦ f j = k))
  rw [hpre, hU]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases eq_or_ne k 1 with rfl | hk1
  · have hf1 : (Finset.univ.filter fun j : Fin N ↦ f j = 1) =
        Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < K := by ext j; simp [f]
    rw [hf1, card_filter_lt_fin hK, bernoulliMeasure_apply_of_mem_of_notMem p
      (measurableSet_singleton 1) rfl (by decide),
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
      show (p : ℝ) = (K : ℝ) / N from rfl, ENNReal.ofReal_div_of_pos hNpos]
    simp
  · rcases eq_or_ne k 0 with rfl | hk0
    · have hf0 : (Finset.univ.filter fun j : Fin N ↦ f j = 0) =
          (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < K)ᶜ := by ext j; simp [f]
      have hsymm : ((unitInterval.symm p : unitInterval) : ℝ) = ((N - K : ℕ) : ℝ) / N := by
        simp only [unitInterval.coe_symm_eq, p]; rw [Nat.cast_sub hK]; field_simp [hNpos.ne']
      rw [hf0, Finset.card_compl, Fintype.card_fin, card_filter_lt_fin hK,
        bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by decide) rfl,
        ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, hsymm,
        ENNReal.ofReal_div_of_pos hNpos]
      simp
    · have hf_empty : (Finset.univ.filter fun j : Fin N ↦ f j = k) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun j _ ↦ ?_
        dsimp [f]; split_ifs <;> simp [hk1.symm, hk0.symm]
      rw [hf_empty, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div,
        bernoulliMeasure_apply_of_notMem_of_notMem p (measurableSet_singleton k)
          (by simpa [eq_comm] using hk1) (by simpa [eq_comm] using hk0)]

private lemma mgf_hypergeometricMeasure_le {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) (t : ℝ) :
    mgf id ((TauCeti.Probability.hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) t ≤
      Real.exp (((K : ℝ) * n / N) * (Real.exp t - 1)) := by
  by_cases hN : N = 0
  · subst hN
    have hK0 : K = 0 := Nat.le_zero.mp hK
    have hn0 : n = 0 := Nat.le_zero.mp hn
    subst hK0 hn0
    rw [TauCeti.Probability.mgf_id_map_cast_hypergeometricMeasure hK t]
    simp [TauCeti.Probability.hypergeometricWeight_of_le]
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  let X_nat : Fin N → ℕ := fun j ↦ if (j : ℕ) < K then 1 else 0
  let X : Fin N → ℝ := fun j ↦ (X_nat j : ℝ)
  have hhoeff := ProbabilityTheory.hoeffding_withoutReplacement_le_withReplacement_sum_castLE
    (S := Set.univ) (φ := fun y : ℝ ↦ Real.exp (t * y)) (convexOn_exp_const_mul t)
    hn X (fun _ _ ↦ Set.mem_univ _)
  let tSet : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < K
  have hlhs_perm : ∀ π : Equiv.Perm (Fin N),
      Real.exp (t * ∑ i : Fin n, X (π (Fin.castLEEmb hn i))) =
        Real.exp (t * (#(sampleImg hn π ∩ tSet) : ℝ)) := fun π ↦ by
    congr 2
    have hsum : ∑ j ∈ sampleImg hn π, X j = ∑ i : Fin n, X (π (Fin.castLEEmb hn i)) :=
      Finset.sum_image fun _ _ _ _ h ↦ (π.injective.comp (Fin.castLEEmb hn).injective) h
    have hfilter : (sampleImg hn π).filter (fun j : Fin N ↦ (j : ℕ) < K) =
        sampleImg hn π ∩ tSet := by ext j; simp [tSet]
    rw [← hsum]; dsimp only [X, X_nat]; rw [← Nat.cast_sum, Finset.sum_boole, hfilter]; simp
  have hlhs_eq :
      (Nat.factorial N : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin N), Real.exp (t * ∑ i : Fin n, X (π (Fin.castLEEmb hn i))) =
        mgf id ((TauCeti.Probability.hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) t := by
    simp_rw [hlhs_perm]
    rw [factorial_inv_mul_sum_perm_eq_choose_inv_mul_sum_powersetCard hn
      (fun A ↦ Real.exp (t * (#(A ∩ tSet) : ℝ)))]
    let U := (Finset.univ : Finset (Fin N)).powersetCard n
    have hint_U :
        mgf (fun A : Finset (Fin N) ↦ (#(A ∩ tSet) : ℝ))
          (uniformOn (U : Set (Finset (Fin N)))) t =
          (N.choose n : ℝ)⁻¹ * ∑ A ∈ U, Real.exp (t * (#(A ∩ tSet) : ℝ)) := by
      rw [mgf, Finset.integral_uniformOn_finset, smul_eq_mul]; simp [U, Finset.card_powersetCard]
    have hlaw := Finset.map_card_inter_uniformOn_powersetCard (Finset.univ : Finset (Fin N)) tSet n
    rw [Finset.card_univ, Fintype.card_fin, Finset.univ_inter, card_filter_lt_fin hK] at hlaw
    have hlaw_hg : HasLaw (fun A : Finset (Fin N) ↦ (#(A ∩ tSet) : ℝ))
        ((TauCeti.Probability.hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ))
        (uniformOn (U : Set (Finset (Fin N)))) :=
      HasLaw.comp ⟨Measurable.of_discrete.aemeasurable, rfl⟩
        ⟨Finset.aemeasurable_uniformOn_finset _ _, hlaw⟩
    rw [← hint_U, ← mgf_id_map hlaw_hg.aemeasurable, hlaw_hg.map_eq]
  let p : unitInterval :=
    ⟨(K : ℝ) / N, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (by exact_mod_cast hK) (Nat.cast_nonneg _)⟩
  let ν : Measure (Fin n → Fin N) :=
    Measure.pi (fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin N)))
  have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure ν := inferInstance
  have hrhs_eq :
      ((N : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Fin N, Real.exp (t * ∑ i : Fin n, X (σ i)) =
        mgf id Bin(ℝ, n, p) t := by
    have hint_ν : mgf (fun σ : Fin n → Fin N ↦ ∑ i : Fin n, X (σ i)) ν t =
        ((N : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Fin N, Real.exp (t * ∑ i : Fin n, X (σ i)) := by
      dsimp only [ν]
      rw [mgf, pi_uniformOn_univ_eq_uniformOn_univ n N hNpos,
        TauCeti.Probability.integral_uniformOn_univ]
      simp [Fintype.card_fin, smul_eq_mul]
    let Z : Fin n → (Fin n → Fin N) → ℕ := fun i σ ↦ X_nat (σ i)
    have hindep : iIndepFun Z ν :=
      (iIndepFun_pi (μ := fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin N)))
        (fun _ ↦ aemeasurable_id)).comp (fun _ ↦ X_nat) (fun _ ↦ Measurable.of_discrete)
    have hZ : ∀ i : Fin n, HasLaw (Z i) Ber((1 : ℕ), 0, p) ν := fun i ↦
      (hasLaw_indicator_lt_uniformOn_univ hK hNpos).comp
        (measurePreserving_eval (fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin N))) i).hasLaw
    have hsumZ : HasLaw (fun σ ↦ ∑ i : Fin n, Z i σ) Bin(n, p) ν := by
      simpa only [Fintype.card_fin] using
        TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hZ
    have hsumX : HasLaw (fun σ ↦ ∑ i : Fin n, X (σ i)) Bin(ℝ, n, p) ν := by
      simpa only [Function.comp_def, Nat.cast_sum] using
        (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
          HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p)).comp hsumZ
    rw [← hint_ν, ← mgf_id_map hsumX.aemeasurable, hsumX.map_eq]
  rw [hlhs_eq, hrhs_eq, TauCeti.Probability.mgf_id_map_cast_binomial] at hhoeff
  refine hhoeff.trans ?_
  have hbase_nonneg : 0 ≤ 1 - (p : ℝ) + (p : ℝ) * Real.exp t :=
    add_nonneg (sub_nonneg.mpr p.2.2) (mul_nonneg p.2.1 (Real.exp_pos t).le)
  have hbase_le : 1 - (p : ℝ) + (p : ℝ) * Real.exp t ≤ Real.exp ((p : ℝ) * (Real.exp t - 1)) := by
    linarith [Real.add_one_le_exp ((p : ℝ) * (Real.exp t - 1))]
  calc
    (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ n
        ≤ (Real.exp ((p : ℝ) * (Real.exp t - 1))) ^ n := pow_le_pow_left₀ hbase_nonneg hbase_le n
    _ = Real.exp ((n : ℝ) * ((p : ℝ) * (Real.exp t - 1))) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp (((K : ℝ) * n / N) * (Real.exp t - 1)) := by congr 1; simp only [p]; ring

private lemma hypergeometricMeasure_real_ge_one_add_mul_le_exp_div_three
    {N K n : ℕ} {δ : ℝ} (hK : K ≤ N) (hn : n ≤ N) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (TauCeti.Probability.hypergeometricMeasure N K n).real
        {k : ℕ | (1 + δ) * ((K : ℝ) * n / N) ≤ (k : ℝ)} ≤
      Real.exp (-((K : ℝ) * n / N) * δ ^ 2 / 3) := by
  have : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure N K n) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hK hn
  have : IsProbabilityMeasure
      ((TauCeti.Probability.hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr this
  set m : ℝ := (K : ℝ) * n / N
  have h_eq :
      (TauCeti.Probability.hypergeometricMeasure N K n).real {k : ℕ | (1 + δ) * m ≤ (k : ℝ)} =
        ((TauCeti.Probability.hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)).real
          {x : ℝ | (1 + δ) * m ≤ x} := by
    have hmeas : MeasurableSet {x : ℝ | (1 + δ) * m ≤ x} := measurableSet_Ici
    rw [measureReal_def, measureReal_def, Measure.map_apply Measurable.of_discrete hmeas]; rfl
  rw [h_eq]
  exact upper_tail_chernoff_of_mgf_le (Y := id) (by positivity) hδ0 hδ1
    (fun _ ↦ TauCeti.Probability.integrable_map_cast_hypergeometricMeasure _ _ _ _)
    (mgf_hypergeometricMeasure_le hK hn)

private lemma hypergeometricMeasure_real_le_one_sub_mul_le_exp
    {N K n : ℕ} {δ : ℝ} (hK : K ≤ N) (hn : n ≤ N) (hδ0 : 0 ≤ δ) :
    (TauCeti.Probability.hypergeometricMeasure N K n).real
        {k : ℕ | (k : ℝ) ≤ (1 - δ) * ((K : ℝ) * n / N)} ≤
      Real.exp (-((K : ℝ) * n / N) * δ ^ 2 / 2) := by
  have : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure N K n) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hK hn
  have : IsProbabilityMeasure
      ((TauCeti.Probability.hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr this
  set m : ℝ := (K : ℝ) * n / N
  have h_eq :
      (TauCeti.Probability.hypergeometricMeasure N K n).real {k : ℕ | (k : ℝ) ≤ (1 - δ) * m} =
        ((TauCeti.Probability.hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)).real
          {x : ℝ | x ≤ (1 - δ) * m} := by
    have hmeas : MeasurableSet {x : ℝ | x ≤ (1 - δ) * m} := measurableSet_Iic
    rw [measureReal_def, measureReal_def, Measure.map_apply Measurable.of_discrete hmeas]; rfl
  rw [h_eq]
  have hnonneg : ∀ᵐ x ∂(TauCeti.Probability.hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ),
      0 ≤ x := by
    have hmeas : MeasurableSet {x : ℝ | ¬ (0 ≤ x)} :=
      (measurableSet_Ici : MeasurableSet {x : ℝ | (0 : ℝ) ≤ x}).compl
    rw [ae_iff, Measure.map_apply Measurable.of_discrete hmeas,
      show (Nat.cast : ℕ → ℝ) ⁻¹' {x : ℝ | ¬ (0 ≤ x)} = ∅ by ext k; simp [Nat.cast_nonneg],
      measure_empty]
  exact lower_tail_chernoff_of_mgf_le (Y := id) (by positivity) hδ0 hnonneg
    (fun _ ↦ TauCeti.Probability.integrable_map_cast_hypergeometricMeasure _ _ _ _)
    (mgf_hypergeometricMeasure_le hK hn)

/-- Two-sided multiplicative Chernoff bound for `TauCeti.Probability.hypergeometricMeasure N K n`
with `K ≤ N`, `n ≤ N`, and `0 ≤ δ ≤ 1`. -/
theorem chernoff_hypergeometric_abs_ge {N K n : ℕ} {δ : ℝ} (hK : K ≤ N) (hn : n ≤ N)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (TauCeti.Probability.hypergeometricMeasure N K n).real
        {k : ℕ | δ * ((K : ℝ) * n / N) ≤ |(k : ℝ) - (K : ℝ) * n / N|} ≤
      2 * Real.exp (-δ ^ 2 * ((K : ℝ) * n / N) / 3) := by
  have : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure N K n) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hK hn
  exact two_sided_chernoff_combine (by positivity)
    (hypergeometricMeasure_real_ge_one_add_mul_le_exp_div_three hK hn hδ0 hδ1)
    (hypergeometricMeasure_real_le_one_sub_mul_le_exp hK hn hδ0)

/-- Two-sided multiplicative Chernoff bound for any random variable `X` whose law is
`TauCeti.Probability.hypergeometricMeasure N K n`. -/
theorem chernoff_hypergeometric_hasLaw_abs_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {N K n : ℕ} {δ : ℝ}
    (hX : HasLaw X (TauCeti.Probability.hypergeometricMeasure N K n) P)
    (hK : K ≤ N) (hn : n ≤ N) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | δ * ((K : ℝ) * n / N) ≤ |(X ω : ℝ) - (K : ℝ) * n / N|} ≤
      2 * Real.exp (-δ ^ 2 * ((K : ℝ) * n / N) / 3) := by
  have : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure N K n) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hK hn
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have hmap := congrArg (fun ν : Measure ℕ ↦ ν Set.univ) hX.map_eq
    simpa [Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ] using hmap
  have h_up : P.real {ω | (1 + δ) * ((K : ℝ) * n / N) ≤ (X ω : ℝ)} ≤
      Real.exp (-((K : ℝ) * n / N) * δ ^ 2 / 3) := by
    rw [hX.measureReal_eq (p := fun k : ℕ ↦ (1 + δ) * ((K : ℝ) * n / N) ≤ (k : ℝ))
      MeasurableSet.of_discrete]
    exact hypergeometricMeasure_real_ge_one_add_mul_le_exp_div_three hK hn hδ0 hδ1
  have h_lo : P.real {ω | (X ω : ℝ) ≤ (1 - δ) * ((K : ℝ) * n / N)} ≤
      Real.exp (-((K : ℝ) * n / N) * δ ^ 2 / 2) := by
    rw [hX.measureReal_eq (p := fun k : ℕ ↦ (k : ℝ) ≤ (1 - δ) * ((K : ℝ) * n / N))
      MeasurableSet.of_discrete]
    exact hypergeometricMeasure_real_le_one_sub_mul_le_exp hK hn hδ0
  exact two_sided_chernoff_combine (by positivity) h_up h_lo

variable {α : Type*} [DecidableEq α]
  [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]

private lemma hasLaw_card_inter_powersetCard (s t : Finset α) (k : ℕ) :
    HasLaw (fun U : Finset α ↦ #(U ∩ t))
      (TauCeti.Probability.hypergeometricMeasure #s #(s ∩ t) k)
      (uniformOn (s.powersetCard k : Set (Finset α))) :=
  ⟨Finset.aemeasurable_uniformOn_finset _ _, Finset.map_card_inter_uniformOn_powersetCard s t k⟩

/-- Two-sided multiplicative Chernoff bound for `#(U ∩ t)` when `U` is sampled uniformly from
`s.powersetCard k`. -/
theorem chernoff_finset_powersetCard_inter_abs_ge (s t : Finset α) {k : ℕ} {δ : ℝ}
    (hk : k ≤ #s) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (uniformOn (s.powersetCard k : Set (Finset α))).real
        {U | δ * ((#(s ∩ t) : ℝ) * k / #s) ≤ |(#(U ∩ t) : ℝ) - (#(s ∩ t) : ℝ) * k / #s|} ≤
      2 * Real.exp (-δ ^ 2 * ((#(s ∩ t) : ℝ) * k / #s) / 3) :=
  chernoff_hypergeometric_hasLaw_abs_ge (hasLaw_card_inter_powersetCard s t k)
    (Finset.card_le_card Finset.inter_subset_left) hk hδ0 hδ1

/-- One-sided lower-tail multiplicative Chernoff bound for `#(U ∩ t)` when `U` is sampled
uniformly from `s.powersetCard k`. -/
theorem chernoff_finset_powersetCard_inter_le_one_sub_mul (s t : Finset α) {k : ℕ} {δ : ℝ}
    (hk : k ≤ #s) (hδ0 : 0 ≤ δ) :
    (uniformOn (s.powersetCard k : Set (Finset α))).real
        {U | (#(U ∩ t) : ℝ) ≤ (1 - δ) * ((#(s ∩ t) : ℝ) * k / #s)} ≤
      Real.exp (-δ ^ 2 * ((#(s ∩ t) : ℝ) * k / #s) / 2) := by
  rw [show -δ ^ 2 * ((#(s ∩ t) : ℝ) * k / #s) / 2 =
    -((#(s ∩ t) : ℝ) * k / #s) * δ ^ 2 / 2 by ring]
  rw [(hasLaw_card_inter_powersetCard s t k).measureReal_eq
    (p := fun j : ℕ ↦ (j : ℝ) ≤ (1 - δ) * ((#(s ∩ t) : ℝ) * k / #s))
    MeasurableSet.of_discrete]
  exact hypergeometricMeasure_real_le_one_sub_mul_le_exp
    (Finset.card_le_card Finset.inter_subset_left) hk hδ0

/-- One-sided upper-tail multiplicative Chernoff bound for `#(U ∩ t)` when `U` is sampled
uniformly from `s.powersetCard k`. -/
theorem chernoff_finset_powersetCard_inter_ge_one_add_mul (s t : Finset α) {k : ℕ} {δ : ℝ}
    (hk : k ≤ #s) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (uniformOn (s.powersetCard k : Set (Finset α))).real
        {U | (1 + δ) * ((#(s ∩ t) : ℝ) * k / #s) ≤ (#(U ∩ t) : ℝ)} ≤
      Real.exp (-δ ^ 2 * ((#(s ∩ t) : ℝ) * k / #s) / 3) := by
  rw [show -δ ^ 2 * ((#(s ∩ t) : ℝ) * k / #s) / 3 =
    -((#(s ∩ t) : ℝ) * k / #s) * δ ^ 2 / 3 by ring]
  rw [(hasLaw_card_inter_powersetCard s t k).measureReal_eq
    (p := fun j : ℕ ↦ (1 + δ) * ((#(s ∩ t) : ℝ) * k / #s) ≤ (j : ℝ))
    MeasurableSet.of_discrete]
  exact hypergeometricMeasure_real_ge_one_add_mul_le_exp_div_three
    (Finset.card_le_card Finset.inter_subset_left) hk hδ0 hδ1

/-- Two-sided multiplicative Chernoff bound for `#(U ∩ S)` when `U` is sampled uniformly from
`Finset.univ.powersetCard k`. -/
theorem chernoff_powersetCard_inter_abs_ge [Fintype α] (S : Finset α) {k : ℕ} {δ : ℝ}
    (hk : k ≤ Fintype.card α) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (uniformOn ((Finset.univ : Finset α).powersetCard k : Set (Finset α))).real
        {U | δ * ((#S : ℝ) * k / Fintype.card α) ≤
          |(#(U ∩ S) : ℝ) - (#S : ℝ) * k / Fintype.card α|} ≤
      2 * Real.exp (-δ ^ 2 * ((#S : ℝ) * k / Fintype.card α) / 3) := by
  simpa [Finset.card_univ, Finset.univ_inter] using
    chernoff_finset_powersetCard_inter_abs_ge (Finset.univ : Finset α) S
      (by simpa [Finset.card_univ] using hk) hδ0 hδ1

/-- One-sided lower-tail multiplicative Chernoff bound for `#(U ∩ S)` when `U` is sampled
uniformly from `Finset.univ.powersetCard k`. -/
theorem chernoff_powersetCard_inter_le_one_sub_mul [Fintype α] (S : Finset α) {k : ℕ} {δ : ℝ}
    (hk : k ≤ Fintype.card α) (hδ0 : 0 ≤ δ) :
    (uniformOn ((Finset.univ : Finset α).powersetCard k : Set (Finset α))).real
        {U | (#(U ∩ S) : ℝ) ≤ (1 - δ) * ((#S : ℝ) * k / Fintype.card α)} ≤
      Real.exp (-δ ^ 2 * ((#S : ℝ) * k / Fintype.card α) / 2) := by
  simpa [Finset.card_univ, Finset.univ_inter] using
    chernoff_finset_powersetCard_inter_le_one_sub_mul (Finset.univ : Finset α) S
      (by simpa [Finset.card_univ] using hk) hδ0

/-- One-sided upper-tail multiplicative Chernoff bound for `#(U ∩ S)` when `U` is sampled
uniformly from `Finset.univ.powersetCard k`. -/
theorem chernoff_powersetCard_inter_ge_one_add_mul [Fintype α] (S : Finset α) {k : ℕ} {δ : ℝ}
    (hk : k ≤ Fintype.card α) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (uniformOn ((Finset.univ : Finset α).powersetCard k : Set (Finset α))).real
        {U | (1 + δ) * ((#S : ℝ) * k / Fintype.card α) ≤ (#(U ∩ S) : ℝ)} ≤
      Real.exp (-δ ^ 2 * ((#S : ℝ) * k / Fintype.card α) / 3) := by
  simpa [Finset.card_univ, Finset.univ_inter] using
    chernoff_finset_powersetCard_inter_ge_one_add_mul (Finset.univ : Finset α) S
      (by simpa [Finset.card_univ] using hk) hδ0 hδ1

end Hypergeometric

end Papers.arxiv_2605_11288
