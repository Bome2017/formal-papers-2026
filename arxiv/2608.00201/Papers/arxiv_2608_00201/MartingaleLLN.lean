module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungwon Lee, Xiaoou Li, "On the
   Asymptotics of Item Selection in Multidimensional Computerized Adaptive Testing",
   arXiv:2608.00201, https://arxiv.org/abs/2608.00201. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.Martingale.VanRyzin
import PaperLib.Statistics.Bayesian.MeanSquareError
import Mathlib.Analysis.PSeries
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Adaptive Martingale Laws of Large Numbers, Bracketing ULLN, and Bernoulli Bounds

Formalizes adaptive martingale LLNs and finite-sample binary martingale moment bounds for MCAT:
1. **Moment-bounded adaptive martingale LLN** (`\label{lemma:lemma4}`):
   `Papers.«arxiv-2608.00201».ae_tendsto_inv_mul_sum_Icc_sub_condExp_zero_of_unif_rpow_moment`.
2. **Compact uniform martingale LLN via bracketing** (`\label{lemma:lemma5}`):
   `Papers.«arxiv-2608.00201».ae_uniform_tendsto_avg_sub_condExp_zero_of_compact` and
   `Papers.«arxiv-2608.00201».ae_tendsto_sSup_avg_sub_condExp_zero_of_compact`.
3. **Adaptive Bernoulli process and fourth-moment bound** (`\label{eq:model}`):
   `Papers.«arxiv-2608.00201».IsAdaptiveBernoulliProcess`, `condExp_adaptive_binary`, and
   `Papers.«arxiv-2608.00201».integral_norm_pow_four_sum_weighted_bernoulli_le`.
4. **Non-vacuity witness**:
   `Papers.«arxiv-2608.00201».exists_nontrivial_adaptiveBernoulli_martingaleLLN_witness`.

## Source correspondence

* `\label{lemma:lemma4}`, `\label{lemma:lemma5}`, `\label{eq:model}` in
  `main.tex` (`arXiv:2608.00201v1`).
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2608_00201

open ProbabilityTheory

/-! ### Conditional Law Compatibility and Moment Transfer Helpers -/

section LawHelpers

private lemma measurable_prod_nat_apply {g : ℕ → ℝ → ℝ} (hg : ∀ a, Measurable (g a)) :
    Measurable (fun p : ℕ × ℝ ↦ g p.1 p.2) := by
  intro s hs
  have h_eq : (fun p : ℕ × ℝ ↦ g p.1 p.2) ⁻¹' s = ⋃ a : ℕ, ({a} : Set ℕ) ×ˢ (g a ⁻¹' s) := by
    ext ⟨a, y⟩
    simp
  rw [h_eq]
  exact MeasurableSet.iUnion fun a ↦ (measurableSet_singleton a).prod (hg a hs)

private lemma stronglyMeasurable_comp_selection {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {j : ℕ → Ω → ℕ} {Y : ℕ → Ω → ℝ} {s : ℕ}
    (hY : StronglyMeasurable[ℱ s] (Y s)) (hj : Measurable[ℱ (s - 1)] (j s))
    {g : ℕ → ℝ → ℝ} (hg : ∀ a, Measurable (g a)) :
    StronglyMeasurable[ℱ s] (fun ω ↦ g (j s ω) (Y s ω)) := by
  have hmeas_j : Measurable[ℱ s] (j s) := hj.mono (ℱ.mono (Nat.sub_le s 1)) le_rfl
  have hmeas_Y : Measurable[ℱ s] (Y s) := hY.measurable
  have hmeas_pair : @Measurable Ω (ℕ × ℝ) (ℱ s) inferInstance (fun ω ↦ (j s ω, Y s ω)) :=
    hmeas_j.prodMk hmeas_Y
  exact ((measurable_prod_nat_apply hg).comp hmeas_pair).stronglyMeasurable

private lemma condExp_comp_selection_bdd {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} {j : ℕ → Ω → ℕ}
    {μ : ℕ → Measure ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hY : StronglyMeasurable[ℱ s] (Y s)) (hj : Measurable[ℱ (s - 1)] (j s))
    (h_law : ∀ s, 1 ≤ s → ∀ f : ℝ → ℝ, Measurable f → (∃ B, ∀ y, |f y| ≤ B) →
      P[fun ω ↦ f (Y s ω) | ℱ (s - 1)] =ᵐ[P] fun ω ↦ ∫ y, f y ∂(μ (j s ω)))
    {g : ℕ → ℝ → ℝ} (hg : ∀ a, Measurable (g a)) {B : ℝ} (hB : ∀ a y, |g a y| ≤ B) :
    P[fun ω ↦ g (j s ω) (Y s ω) | ℱ (s - 1)] =ᵐ[P]
      fun ω ↦ ∫ y, g (j s ω) y ∂(μ (j s ω)) := by
  have hg_int : Integrable (fun ω ↦ g (j s ω) (Y s ω)) P := Integrable.of_bound
    ((stronglyMeasurable_comp_selection hY hj hg).mono (ℱ.le s)).aestronglyMeasurable B
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hB (j s ω) (Y s ω))
  have h_ae_a : ∀ a : ℕ, ∀ᵐ ω ∂P, j s ω = a →
      P[fun ω' ↦ g (j s ω') (Y s ω') | ℱ (s - 1)] ω = ∫ y, g (j s ω) y ∂(μ (j s ω)) := by
    intro a
    let A : Set Ω := {ω | j s ω = a}
    have hA_meas : MeasurableSet[ℱ (s - 1)] A := hj (measurableSet_singleton a)
    have hga_int : Integrable (fun ω ↦ g a (Y s ω)) P := Integrable.of_bound
      ((((hg a).comp hY.measurable).stronglyMeasurable).mono (ℱ.le s)).aestronglyMeasurable B
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hB a (Y s ω))
    have h_ind_eq : A.indicator (fun ω ↦ g (j s ω) (Y s ω)) =
        A.indicator (fun ω ↦ g a (Y s ω)) := by
      ext ω; by_cases hω : ω ∈ A
      · have hja : j s ω = a := hω; simp [hω, hja]
      · simp [hω]
    have h1 := condExp_indicator hg_int hA_meas
    rw [h_ind_eq] at h1
    filter_upwards [h1, condExp_indicator hga_int hA_meas,
      h_law s hs (g a) (hg a) ⟨B, hB a⟩] with ω h1ω h2ω h3ω hja
    have hce_eq : (A.indicator P[fun ω' ↦ g (j s ω') (Y s ω') | ℱ (s - 1)]) ω =
        (A.indicator P[fun ω' ↦ g a (Y s ω') | ℱ (s - 1)]) ω := by rw [← h1ω, ← h2ω]
    have hωA : ω ∈ A := hja
    simp only [Set.indicator_of_mem hωA] at hce_eq
    rw [hce_eq, h3ω, hja]
  filter_upwards [ae_all_iff.mpr h_ae_a] with ω hω
  exact hω (j s ω) rfl

private lemma rpow_le_one_add_rpow_top {y p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) :
    |y| ^ p ≤ 1 + |y| ^ q := by
  by_cases hy : |y| ≤ 1
  · have h1 : |y| ^ p ≤ 1 := Real.rpow_le_one (abs_nonneg y) hy hp0
    linarith [Real.rpow_nonneg (abs_nonneg y) q]
  · have hy1 : 1 ≤ |y| := (not_le.mp hy).le
    have h2 : |y| ^ p ≤ |y| ^ q := Real.rpow_le_rpow_of_exponent_le hy1 hpq
    linarith

private lemma integrable_abs_of_integrable_rpow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {F : ℝ → ℝ} {q : ℝ} (hq : 1 ≤ q) (hF_int : Integrable (fun y : ℝ ↦ |F y| ^ q) μ) :
    Integrable (fun y : ℝ ↦ |F y|) μ := by
  have hq_pos : 0 < q := by positivity
  have h_eq : (fun y : ℝ ↦ |F y|) = fun y ↦ (|F y| ^ q) ^ (1 / q) := by
    ext y
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  have h_aem : AEStronglyMeasurable (fun y : ℝ ↦ |F y|) μ := by
    rw [h_eq]
    exact (hF_int.aemeasurable.pow_const _).aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add hF_int).mono' h_aem (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  simpa only [Pi.add_apply, Real.rpow_one] using
    rpow_le_one_add_rpow_top (y := F y) zero_le_one hq

private lemma integrable_rpow_of_integrable_top {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hq_int : Integrable (fun y : ℝ ↦ |y| ^ q) μ) :
    Integrable (fun y : ℝ ↦ |y| ^ p) μ := by
  have h_meas : Measurable (fun y : ℝ ↦ |y| ^ p) :=
    continuous_abs.measurable.pow_const p
  refine ((integrable_const (1 : ℝ)).add hq_int).mono' h_meas.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) p)]
  exact rpow_le_one_add_rpow_top hp0 hpq

private lemma condExp_comp_selection_nonneg {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} {j : ℕ → Ω → ℕ}
    {μ : ℕ → Measure ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hY : StronglyMeasurable[ℱ s] (Y s)) (hj : Measurable[ℱ (s - 1)] (j s))
    (h_law : ∀ s, 1 ≤ s → ∀ f : ℝ → ℝ, Measurable f → (∃ B, ∀ y, |f y| ≤ B) →
      P[fun ω ↦ f (Y s ω) | ℱ (s - 1)] =ᵐ[P] fun ω ↦ ∫ y, f y ∂(μ (j s ω)))
    {g : ℕ → ℝ → ℝ} (hg_meas : ∀ a, Measurable (g a)) (hg_nn : ∀ a y, 0 ≤ g a y)
    (hg_int : ∀ a, Integrable (g a) (μ a)) {C : ℝ} (hC : ∀ a, ∫ y, g a y ∂(μ a) ≤ C) :
    Integrable (fun ω ↦ g (j s ω) (Y s ω)) P ∧
      (∫ ω, g (j s ω) (Y s ω) ∂P ≤ C) ∧
      (P[fun ω ↦ g (j s ω) (Y s ω) | ℱ (s - 1)] =ᵐ[P]
        fun ω ↦ ∫ y, g (j s ω) y ∂(μ (j s ω))) := by
  have hg_sm : StronglyMeasurable[ℱ s] (fun ω ↦ g (j s ω) (Y s ω)) :=
    stronglyMeasurable_comp_selection hY hj hg_meas
  let gN : ℕ → ℕ → ℝ → ℝ := fun N a y ↦ min (g a y) (N : ℝ)
  have hgN_meas : ∀ N a, Measurable (gN N a) := fun N a ↦ (hg_meas a).min measurable_const
  have hgN_bdd : ∀ N a y, |gN N a y| ≤ (N : ℝ) := fun N a y ↦ by
    rw [abs_of_nonneg (le_min (hg_nn a y) (Nat.cast_nonneg N))]
    exact min_le_right _ _
  have hgN_int_mu : ∀ N a, Integrable (gN N a) (μ a) ∧ ∫ y, gN N a y ∂(μ a) ≤ C := fun N a ↦ by
    have hi : Integrable (gN N a) (μ a) :=
      (hg_int a).mono' (hgN_meas N a).aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg_nn a y) (Nat.cast_nonneg N))]
        exact min_le_left _ _)
    exact ⟨hi, (integral_mono hi (hg_int a) fun y ↦ min_le_left _ _).trans (hC a)⟩
  have hgN_int_P : ∀ N, Integrable (fun ω ↦ gN N (j s ω) (Y s ω)) P := fun N ↦
    Integrable.of_bound
      ((stronglyMeasurable_comp_selection hY hj (hgN_meas N)).mono
        (ℱ.le s)).aestronglyMeasurable
      (N : ℝ) (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hgN_bdd N (j s ω) (Y s ω))
  have h_int_N : ∀ N : ℕ, ∫ ω, gN N (j s ω) (Y s ω) ∂P ≤ C := fun N ↦ by
    have hce := condExp_comp_selection_bdd hs hY hj h_law (hgN_meas N) (hgN_bdd N)
    rw [← integral_condExp (ℱ.le (s - 1)), integral_congr_ae hce]
    exact (integral_mono (integrable_condExp.congr hce) (integrable_const C)
      fun ω ↦ (hgN_int_mu N (j s ω)).2).trans_eq (by simp)
  let φ : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ ENNReal.ofReal (gN N (j s ω) (Y s ω))
  have hφ_sup : ∀ ω, (⨆ N : ℕ, φ N ω) = ENNReal.ofReal (g (j s ω) (Y s ω)) := fun ω ↦ by
    refine le_antisymm (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (g (j s ω) (Y s ω))
    have h_eq : gN N (j s ω) (Y s ω) = g (j s ω) (Y s ω) := min_eq_left hN
    simpa only [φ, h_eq] using le_iSup (fun N ↦ φ N ω) N
  have h_lint_le : ∫⁻ ω, ENNReal.ofReal (g (j s ω) (Y s ω)) ∂P ≤ ENNReal.ofReal C := by
    rw [← funext hφ_sup, lintegral_iSup' (fun N ↦ (hgN_int_P N).aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun ω m n hmn ↦
        ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hmn)))]
    refine iSup_le fun N ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hgN_int_P N)
      (ae_of_all _ fun ω ↦ le_min (hg_nn _ _) (Nat.cast_nonneg N))]
    exact ENNReal.ofReal_le_ofReal (h_int_N N)
  have hP_int : Integrable (fun ω ↦ g (j s ω) (Y s ω)) P :=
    ⟨(hg_sm.mono (ℱ.le s)).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ hg_nn (j s ω) (Y s ω))]
      exact h_lint_le.trans_lt ENNReal.ofReal_lt_top⟩
  have hP_le : ∫ ω, g (j s ω) (Y s ω) ∂P ≤ C := by
    have hC_nn : 0 ≤ C := (integral_nonneg fun y ↦ hg_nn 0 y).trans (hC 0)
    rw [← ofReal_integral_eq_lintegral_ofReal hP_int
      (ae_of_all _ fun ω ↦ hg_nn (j s ω) (Y s ω))] at h_lint_le
    exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp h_lint_le
  have h_tend_mu : ∀ a : ℕ,
      Tendsto (fun N : ℕ ↦ ∫ y, gN N a y ∂(μ a)) atTop (𝓝 (∫ y, g a y ∂(μ a))) := fun a ↦
    tendsto_integral_of_dominated_convergence (g a) (fun N ↦ (hgN_meas N a).aestronglyMeasurable)
      (hg_int a) (fun N ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg_nn a y) (Nat.cast_nonneg N))]
        exact min_le_left _ _)
      (ae_of_all _ fun y ↦ tendsto_atTop_of_eventually_const fun N (hN : ⌈g a y⌉₊ ≤ N) ↦
        min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN)))
  have h_le_ae : (fun ω ↦ ∫ y, g (j s ω) y ∂(μ (j s ω))) ≤ᵐ[P]
      P[fun ω ↦ g (j s ω) (Y s ω) | ℱ (s - 1)] := by
    have hN_le : ∀ N : ℕ, ∀ᵐ ω ∂P,
        ∫ y, gN N (j s ω) y ∂(μ (j s ω)) ≤ P[fun ω' ↦ g (j s ω') (Y s ω') | ℱ (s - 1)] ω :=
      fun N ↦ by
        filter_upwards [condExp_comp_selection_bdd hs hY hj h_law (hgN_meas N) (hgN_bdd N),
          condExp_mono (m := ℱ (s - 1)) (hgN_int_P N) hP_int
            (ae_of_all _ fun ω ↦ min_le_left (g (j s ω) (Y s ω)) (N : ℝ))] with ω h1 h2
        exact h1.symm.trans_le h2
    filter_upwards [ae_all_iff.mpr hN_le] with ω hω
    exact le_of_tendsto (h_tend_mu (j s ω)) (Eventually.of_forall hω)
  let L : Ω → ℝ := fun ω ↦ ∫ y, g (j s ω) y ∂(μ (j s ω))
  have hL_int : Integrable L P := Integrable.of_bound
    (((measurable_of_countable (fun a ↦ ∫ y, g a y ∂(μ a))).comp hj).mono
      (ℱ.le (s - 1)) le_rfl).aestronglyMeasurable C (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y ↦ hg_nn (j s ω) y)]
        exact hC (j s ω))
  have h_int_L_eq : ∫ ω, L ω ∂P = ∫ ω, g (j s ω) (Y s ω) ∂P := by
    have h1 : Tendsto (fun N : ℕ ↦ ∫ ω, ∫ y, gN N (j s ω) y ∂(μ (j s ω)) ∂P) atTop
        (𝓝 (∫ ω, L ω ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ C)
        (fun N ↦ ((measurable_of_countable (fun a ↦ ∫ y, gN N a y ∂(μ a))).comp
          (hj.mono (ℱ.le (s - 1)) le_rfl)).aestronglyMeasurable)
        (integrable_const C) (fun N ↦ ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y ↦ le_min (hg_nn _ _)
            (Nat.cast_nonneg N))]
          exact (hgN_int_mu N (j s ω)).2) (ae_of_all _ fun ω ↦ h_tend_mu (j s ω))
    have h2 : Tendsto (fun N : ℕ ↦ ∫ ω, gN N (j s ω) (Y s ω) ∂P) atTop
        (𝓝 (∫ ω, g (j s ω) (Y s ω) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun ω ↦ g (j s ω) (Y s ω))
        (fun N ↦ (hgN_int_P N).aestronglyMeasurable) hP_int
        (fun N ↦ ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg_nn _ _) (Nat.cast_nonneg N))]
          exact min_le_left _ _)
        (ae_of_all _ fun ω ↦ tendsto_atTop_of_eventually_const
          fun N (hN : ⌈g (j s ω) (Y s ω)⌉₊ ≤ N) ↦
            min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN)))
    simp_rw [fun N ↦ show ∫ ω, ∫ y, gN N (j s ω) y ∂(μ (j s ω)) ∂P =
        ∫ ω, gN N (j s ω) (Y s ω) ∂P by
      rw [← integral_congr_ae (condExp_comp_selection_bdd hs hY hj h_law (hgN_meas N) (hgN_bdd N)),
        integral_condExp (ℱ.le (s - 1))]] at h1
    exact tendsto_nhds_unique h1 h2
  have h_diff_eq0 : ∫ ω, (P[fun ω' ↦ g (j s ω') (Y s ω') | ℱ (s - 1)] ω - L ω) ∂P = 0 := by
    rw [integral_sub integrable_condExp hL_int, integral_condExp (ℱ.le (s - 1)), h_int_L_eq,
      sub_self]
  exact ⟨hP_int, hP_le, ((integral_eq_zero_iff_of_nonneg_ae
    (h_le_ae.mono fun ω hω ↦ sub_nonneg.mpr hω)
    (integrable_condExp.sub hL_int)).mp h_diff_eq0).mono fun ω hω ↦ sub_eq_zero.mp hω⟩

/-- Regular conditional expectation representation for uniformly `L¹`-bounded measurable functions
`g (j s ω) (Y s ω)` of an adapted observation `Y s` with conditional law `μ (j s ω)` given
`ℱ (s - 1)`. -/
theorem condExp_comp_selection_ae_eq_integral {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ}
    {j : ℕ → Ω → ℕ} {μ : ℕ → Measure ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hY : StronglyMeasurable[ℱ s] (Y s)) (hj : Measurable[ℱ (s - 1)] (j s))
    (h_law : ∀ s, 1 ≤ s → ∀ f : ℝ → ℝ, Measurable f → (∃ B, ∀ y, |f y| ≤ B) →
      P[fun ω ↦ f (Y s ω) | ℱ (s - 1)] =ᵐ[P] fun ω ↦ ∫ y, f y ∂(μ (j s ω)))
    {g : ℕ → ℝ → ℝ} (hg_meas : ∀ a, Measurable (g a))
    (hg_int : ∀ a, Integrable (g a) (μ a)) {C : ℝ} (hC : ∀ a, ∫ y, |g a y| ∂(μ a) ≤ C) :
    Integrable (fun ω ↦ g (j s ω) (Y s ω)) P ∧
      P[fun ω ↦ g (j s ω) (Y s ω) | ℱ (s - 1)] =ᵐ[P]
        fun ω ↦ ∫ y, g (j s ω) y ∂(μ (j s ω)) := by
  let gPos : ℕ → ℝ → ℝ := fun a y ↦ max (g a y) 0
  let gNeg : ℕ → ℝ → ℝ := fun a y ↦ max (-g a y) 0
  have hgPos_meas : ∀ a, Measurable (gPos a) := fun a ↦ (hg_meas a).max measurable_const
  have hgNeg_meas : ∀ a, Measurable (gNeg a) := fun a ↦ (hg_meas a).neg.max measurable_const
  have hgPos_int : ∀ a, Integrable (gPos a) (μ a) := fun a ↦
    (hg_int a).abs.mono' (hgPos_meas a).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hgNeg_int : ∀ a, Integrable (gNeg a) (μ a) := fun a ↦
    (hg_int a).abs.mono' (hgNeg_meas a).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _))
  have hp := condExp_comp_selection_nonneg hs hY hj h_law hgPos_meas (fun _ _ ↦ le_max_right _ _)
    hgPos_int fun a ↦ (integral_mono (hgPos_int a) (hg_int a).abs fun y ↦
      max_le (le_abs_self _) (abs_nonneg _)).trans (hC a)
  have hn := condExp_comp_selection_nonneg hs hY hj h_law hgNeg_meas (fun _ _ ↦ le_max_right _ _)
    hgNeg_int fun a ↦ (integral_mono (hgNeg_int a) (hg_int a).abs fun y ↦
      max_le (neg_le_abs _) (abs_nonneg _)).trans (hC a)
  have h_split : (fun ω ↦ g (j s ω) (Y s ω)) =
      (fun ω ↦ gPos (j s ω) (Y s ω)) - (fun ω ↦ gNeg (j s ω) (Y s ω)) := by
    ext ω; simp [gPos, gNeg, max_zero_sub_max_neg_zero_eq_self]
  refine ⟨h_split ▸ hp.1.sub hn.1, ?_⟩
  rw [h_split]
  filter_upwards [condExp_sub hp.1 hn.1 (ℱ (s - 1)), hp.2.2, hn.2.2] with ω hsub h1 h2
  have h_eq_a : g (j s ω) = fun y ↦ gPos (j s ω) y - gNeg (j s ω) y := by
    ext y; simp [gPos, gNeg, max_zero_sub_max_neg_zero_eq_self]
  simp only [Pi.sub_apply] at hsub ⊢
  rw [hsub, h1, h2, h_eq_a, integral_sub (hgPos_int (j s ω)) (hgNeg_int (j s ω))]

end LawHelpers

/-! ### Lemma B.4: Adaptive Martingale Strong Law under Uniform `(2 + η)`-Moment Bounds -/

section AdaptiveMartingaleLLN

private lemma sum_range_inv_succ_sq_bound (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ ^ 2 ≤ ∑' k : ℕ, ((k : ℝ) + 1)⁻¹ ^ 2 := by
  have hs : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ 2) := by
    refine ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun k ↦ ?_
    push_cast; rw [one_div, inv_pow]
  exact hs.sum_le_tsum (Finset.range n) fun _ _ ↦ by positivity

private lemma sum_Icc_one_eq_sum_range_succ {E : Type*} [AddCommMonoid E]
    (f : ℕ → E) (n : ℕ) :
    ∑ s ∈ Finset.Icc 1 n, f s = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma l2_martingale_ae_tendsto {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {d : ℕ → Ω → ℝ} {S2 : ℝ}
    (hd_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k))
    (hd_L2 : ∀ k, MemLp (d k) 2 P)
    (hd_ce0 : ∀ k, P[d k | ℱ k] =ᵐ[P] 0)
    (h_sum_bdd : ∀ n, ∑ k ∈ Finset.range n, ∫ ω, d k ω ^ 2 ∂P ≤ S2) :
    ∀ᵐ ω ∂P, ∃ L : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, d k ω) atTop (𝓝 L) := by
  let M : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, d k ω
  have hM_sm : StronglyAdapted ℱ M := fun n ↦ by
    rw [show M n = ∑ k ∈ Finset.range n, d k by ext ω; simp [M]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (hd_sm k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
  have hM_L2 : ∀ n, MemLp (M n) 2 P := fun n ↦ memLp_finsetSum (Finset.range n) fun k _ ↦ hd_L2 k
  have hM_int : ∀ n, Integrable (M n) P := fun n ↦ (hM_L2 n).integrable one_le_two
  have hM_mg : Martingale M ℱ P := by
    refine ⟨hM_sm, fun i j hij ↦ ?_⟩
    induction j, hij using Nat.le_induction with
    | base => exact (condExp_of_stronglyMeasurable (ℱ.le i) (hM_sm i) (hM_int i)).eventuallyEq
    | succ k hik ih =>
      rw [show M (k + 1) = M k + d k by ext ω; simp [M, Finset.sum_range_succ]]
      have htower : P[d k | ℱ i] =ᵐ[P] 0 := (ℱ.condExp_condExp (d k) hik).symm.trans
        ((condExp_congr_ae (hd_ce0 k)).trans (by simp only [condExp_zero]; rfl))
      filter_upwards [condExp_add (hM_int k) ((hd_L2 k).integrable one_le_two) (ℱ i),
        ih, htower] with ω ha h1 h2
      simp only [Pi.add_apply, Pi.zero_apply] at ha h1 h2 ⊢; rw [ha, h1, h2, add_zero]
  have hM_sq : ∀ n, ∫ ω, M n ω ^ 2 ∂P = ∑ k ∈ Finset.range n, ∫ ω, d k ω ^ 2 ∂P := fun n ↦ by
    induction n with
    | zero => simp [M]
    | succ k ih =>
      have hprod : Integrable (fun ω ↦ M k ω * d k ω) P := (hM_L2 k).integrable_mul (hd_L2 k)
      have hcross : ∫ ω, M k ω * d k ω ∂P = 0 := by
        have hpull := condExp_mul_of_stronglyMeasurable_left (hM_sm k) hprod
          ((hd_L2 k).integrable one_le_two)
        have h0 : P[fun ω ↦ M k ω * d k ω | ℱ k] =ᵐ[P] 0 := by
          filter_upwards [hpull, hd_ce0 k] with ω hp hz
          simp only [Pi.zero_apply] at hz ⊢
          change P[M k * d k | ℱ k] ω = 0
          rw [hp, Pi.mul_apply, hz, mul_zero]
        rw [← integral_condExp (ℱ.le k), integral_congr_ae h0]; simp
      simp_rw [show ∀ ω, M (k + 1) ω ^ 2 = (M k ω ^ 2 + 2 * (M k ω * d k ω)) + d k ω ^ 2 from
        fun ω ↦ by simp [M, Finset.sum_range_succ]; ring]
      rw [integral_add (f := fun ω ↦ M k ω ^ 2 + 2 * (M k ω * d k ω))
          ((hM_L2 k).integrable_sq.add (hprod.const_mul 2)) (hd_L2 k).integrable_sq,
        integral_add (f := fun ω ↦ M k ω ^ 2) (hM_L2 k).integrable_sq (hprod.const_mul 2),
        integral_const_mul, hcross, mul_zero, add_zero, ih, Finset.sum_range_succ]
  have hM_L1_bdd : ∀ n, eLpNorm (M n) 1 P ≤ ((1 + S2) / 2).toNNReal := fun n ↦ by
    have h_int_le : ∫ ω, |M n ω| ∂P ≤ (1 + S2) / 2 := by
      have h_rhs : Integrable (fun ω ↦ (1 + M n ω ^ 2) / 2) P :=
        (((integrable_const (1 : ℝ)).add (hM_L2 n).integrable_sq).div_const 2).congr
          (ae_of_all _ fun _ ↦ rfl)
      have h_le1 := integral_mono (hM_int n).abs h_rhs
        (fun ω ↦ by nlinarith [sq_nonneg (|M n ω| - 1), sq_abs (M n ω)])
      have h_eq : ∫ ω, (1 + M n ω ^ 2) / 2 ∂P = (1 + ∫ ω, M n ω ^ 2 ∂P) / 2 := by
        rw [integral_div, integral_add (f := fun _ ↦ (1 : ℝ)) (integrable_const 1)
            (hM_L2 n).integrable_sq, integral_const]; simp
      linarith [h_eq ▸ h_le1, (hM_sq n).symm ▸ h_sum_bdd n]
    rw [eLpNorm_one_eq_lintegral_eNorm ((hM_int n).aestronglyMeasurable)]
    simp_rw [Real.eNorm_eq_ofReal_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal (hM_int n).abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal h_int_le).trans_eq rfl
  exact (hM_mg.submartingale.ae_tendsto_limitProcess
    ((iSup_le hM_L1_bdd).trans_lt ENNReal.coe_lt_top)).mono fun ω hω ↦ ⟨_, hω⟩

/-- **Adaptive martingale law of large numbers under uniform `(2 + η)` conditional moments**:
if `(Y_s)` is an adapted real sequence whose conditional law given `(ℱ (s - 1), j s)` agrees with
`μ (j s)` and has uniformly bounded `(2 + η)`-th absolute moment (`0 < η`, `0 < C_η`), then
`r⁻¹ * ∑ i ∈ Finset.Icc 1 r, (Y i ω - P[Y i | ℱ (i - 1)] ω) → 0` almost surely. -/
theorem ae_tendsto_inv_mul_sum_Icc_sub_condExp_zero_of_unif_rpow_moment
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} {j : ℕ → Ω → ℕ} {μ : ℕ → Measure ℝ}
    {η C_η : ℝ} (hη : 0 < η) (hC : 0 < C_η)
    (hY_meas : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (Y s))
    (hj_meas : ∀ s, 1 ≤ s → Measurable[ℱ (s - 1)] (j s))
    (hμ_prob : ∀ a, IsProbabilityMeasure (μ a))
    (hμ_int : ∀ a, Integrable (fun y : ℝ ↦ |y| ^ (2 + η)) (μ a))
    (hμ_bound : ∀ a, ∫ y : ℝ, |y| ^ (2 + η) ∂(μ a) ≤ C_η)
    (h_law : ∀ s, 1 ≤ s → ∀ f : ℝ → ℝ, Measurable f → (∃ B, ∀ y, |f y| ≤ B) →
      P[fun ω ↦ f (Y s ω) | ℱ (s - 1)] =ᵐ[P] fun ω ↦ ∫ y, f y ∂(μ (j s ω))) :
    ∀ᵐ ω ∂P, Tendsto
      (fun r : ℕ ↦ (r : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 r, (Y i ω - P[Y i | ℱ (i - 1)] ω))
      atTop (𝓝 0) := by
  have hY_sq_int : ∀ s, 1 ≤ s →
      Integrable (fun ω ↦ Y s ω ^ 2) P ∧ ∫ ω, Y s ω ^ 2 ∂P ≤ 1 + C_η := fun s hs ↦ by
    have hμ_sq_int : ∀ a, Integrable (fun y : ℝ ↦ y ^ 2) (μ a) := fun a ↦ by
      simpa only [Real.rpow_two, sq_abs] using
        integrable_rpow_of_integrable_top (by positivity)
          (by linarith : (2 : ℝ) ≤ 2 + η) (hμ_int a)
    have hμ_sq_bdd : ∀ a, ∫ y : ℝ, y ^ 2 ∂(μ a) ≤ 1 + C_η := fun a ↦ by
      have h_rhs : Integrable (fun y : ℝ ↦ 1 + |y| ^ (2 + η)) (μ a) :=
        ((integrable_const (1 : ℝ)).add (hμ_int a)).congr (ae_of_all _ fun _ ↦ rfl)
      refine (integral_mono (hμ_sq_int a) h_rhs fun y ↦ by
        simpa only [Real.rpow_two, sq_abs] using
          rpow_le_one_add_rpow_top (y := y) (by positivity)
            (by linarith : (2 : ℝ) ≤ 2 + η)).trans ?_
      rw [integral_add (f := fun _ ↦ (1 : ℝ)) (integrable_const 1) (hμ_int a), integral_const]
      simp only [smul_eq_mul, probReal_univ, one_mul]; linarith [hμ_bound a]
    exact (condExp_comp_selection_nonneg hs (hY_meas s hs) (hj_meas s hs) h_law
      (fun _ ↦ measurable_id.pow_const 2) (fun _ _ ↦ sq_nonneg _) hμ_sq_int hμ_sq_bdd).imp
      (fun h ↦ h) (fun h ↦ h.1)
  have hY_L2 : ∀ s, 1 ≤ s → MemLp (Y s) 2 P := fun s hs ↦
    (memLp_two_iff_integrable_sq
      ((hY_meas s hs).mono (ℱ.le s)).aestronglyMeasurable).mpr (hY_sq_int s hs).1
  let d : ℕ → Ω → ℝ := fun k ω ↦ ((k : ℝ) + 1)⁻¹ * (Y (k + 1) ω - P[Y (k + 1) | ℱ k] ω)
  have hd_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k) := fun k ↦
    stronglyMeasurable_const.mul ((hY_meas (k + 1) (Nat.succ_pos k)).sub
      (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k))))
  have hd_L2 : ∀ k, MemLp (d k) 2 P := fun k ↦
    ((hY_L2 (k + 1) (Nat.succ_pos k)).sub
      ((hY_L2 (k + 1) (Nat.succ_pos k)).condExp one_le_two)).const_mul ((k : ℝ) + 1)⁻¹
  have hd_ce0 : ∀ k, P[d k | ℱ k] =ᵐ[P] 0 := fun k ↦ by
    have hY1_int : Integrable (Y (k + 1)) P :=
      (hY_L2 (k + 1) (Nat.succ_pos k)).integrable one_le_two
    have hsub0 : P[Y (k + 1) - P[Y (k + 1) | ℱ k] | ℱ k] =ᵐ[P] 0 := by
      filter_upwards [condExp_sub hY1_int integrable_condExp (ℱ k),
        condExp_condExp_of_le (μ := P) (f := Y (k + 1)) le_rfl (ℱ.le k)] with ω hsub hcc
      simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢; rw [hsub, hcc, sub_self]
    filter_upwards [condExp_smul (μ := P) ((k : ℝ) + 1)⁻¹ (Y (k + 1) - P[Y (k + 1) | ℱ k]) (ℱ k),
      hsub0] with ω h1 h2
    change P[d k | ℱ k] ω = 0
    rw [show d k = ((k : ℝ) + 1)⁻¹ • (Y (k + 1) - P[Y (k + 1) | ℱ k]) from rfl, h1, Pi.smul_apply,
      h2, Pi.zero_apply, smul_zero]
  let S2 : ℝ := (∑' k : ℕ, ((k : ℝ) + 1)⁻¹ ^ 2) * (1 + C_η)
  have h_sum_bdd : ∀ n, ∑ k ∈ Finset.range n, ∫ ω, d k ω ^ 2 ∂P ≤ S2 := fun n ↦ by
    have hterm : ∀ k ∈ Finset.range n, ∫ ω, d k ω ^ 2 ∂P ≤ ((k : ℝ) + 1)⁻¹ ^ 2 * (1 + C_η) :=
      fun k _ ↦ by
        rw [show (fun ω ↦ d k ω ^ 2) = fun ω ↦
            ((k : ℝ) + 1)⁻¹ ^ 2 * (Y (k + 1) ω - P[Y (k + 1) | ℱ k] ω) ^ 2 from
          funext fun ω ↦ by simp [d, mul_pow], integral_const_mul]
        have h_opt := integral_sub_condExp_sq_le (ℱ.le k) (hY_L2 (k + 1) (Nat.succ_pos k))
          (Z := 0) aestronglyMeasurable_const (MemLp.zero (p := 2))
        simp only [Pi.zero_apply, sub_zero] at h_opt
        exact mul_le_mul_of_nonneg_left (h_opt.trans (hY_sq_int (k + 1) (Nat.succ_pos k)).2)
          (sq_nonneg _)
    calc ∑ k ∈ Finset.range n, ∫ ω, d k ω ^ 2 ∂P
        ≤ ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ ^ 2 * (1 + C_η) := Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ ^ 2) * (1 + C_η) := (Finset.sum_mul _ _ _).symm
      _ ≤ S2 := mul_le_mul_of_nonneg_right (sum_range_inv_succ_sq_bound n) (by linarith)
  filter_upwards [l2_martingale_ae_tendsto hd_sm hd_L2 hd_ce0 h_sum_bdd] with ω ⟨L, hL⟩
  have hM_Icc : Tendsto (fun n ↦ ∑ s ∈ Finset.Icc 1 n, (Y s ω - P[Y s | ℱ (s - 1)] ω) / (s : ℝ))
      atTop (𝓝 L) := hL.congr fun n ↦ by
    rw [sum_Icc_one_eq_sum_range_succ]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [d, div_eq_inv_mul, Nat.cast_add]
  exact Real.tendsto_inv_mul_sum_Icc_one_zero_of_tendsto_sum_div (by norm_num : (0 : ℝ) < (1 : ℕ))
    (fun _ _ _ _ hab ↦ Nat.cast_le.mpr hab) tendsto_natCast_atTop_atTop hM_Icc

end AdaptiveMartingaleLLN

/-! ### Lemma B.5: Uniform Martingale Law of Large Numbers via Bracketing -/

section CompactUniformLLN

private lemma exists_countable_dense_subset_of_isCompact {E : Type*} [PseudoMetricSpace E]
    {Θ : Set E} (hΘ : IsCompact Θ) :
    ∃ D : Set E, D.Countable ∧ D ⊆ Θ ∧ Θ ⊆ closure D := by
  have hnet : ∀ k : ℕ, ∃ F : Set E, F.Finite ∧ F ⊆ Θ ∧
      Θ ⊆ ⋃ c ∈ F, Metric.ball c ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ :=
      Metric.finite_approx_of_totallyBounded hΘ.totallyBounded ((k : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨F, hF_fin, hF_sub, hF_cov⟩
  choose F hF_fin hF_sub hF_cov using hnet
  refine ⟨⋃ k : ℕ, F k, Set.countable_iUnion fun k ↦ (hF_fin k).countable,
    Set.iUnion_subset hF_sub, fun θ hθ ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨c, hcF, hθc⟩ := Set.mem_iUnion₂.mp (hF_cov k hθ)
  refine ⟨c, Set.mem_iUnion.mpr ⟨k, hcF⟩, ?_⟩
  have hlt : dist θ c < ((k : ℝ) + 1)⁻¹ := Metric.mem_ball.mp hθc
  rw [one_div] at hk
  exact hlt.trans hk

private noncomputable def uBracket {E : Type*} [PseudoMetricSpace E]
    (h : ℕ → E → ℝ → ℝ) (Θ : Set E) (c : E) (δ : ℝ) (a : ℕ) (y : ℝ) : ℝ :=
  sSup ((fun θ ↦ h a θ y) '' (Metric.ball c δ ∩ Θ))

private noncomputable def lBracket {E : Type*} [PseudoMetricSpace E]
    (h : ℕ → E → ℝ → ℝ) (Θ : Set E) (c : E) (δ : ℝ) (a : ℕ) (y : ℝ) : ℝ :=
  sInf ((fun θ ↦ h a θ y) '' (Metric.ball c δ ∩ Θ))

private lemma uBracket_eq_sSup_dense {E : Type*} [PseudoMetricSpace E]
    {h : ℕ → E → ℝ → ℝ} {Θ D : Set E} {F : ℝ → ℝ} {c : E} {δ : ℝ} {a : ℕ} {y : ℝ}
    (hc : c ∈ Θ) (hδ : 0 < δ) (hD_sub : D ⊆ Θ) (hD_dense : Θ ⊆ closure D)
    (hh_cont : ContinuousOn (fun θ ↦ h a θ y) Θ) (hF_bdd : ∀ θ ∈ Θ, |h a θ y| ≤ F y) :
    uBracket h Θ c δ a y = sSup ((fun θ ↦ h a θ y) '' (D ∩ Metric.ball c δ)) := by
  have hS_ne : (Metric.ball c δ ∩ Θ).Nonempty := ⟨c, Metric.mem_ball_self hδ, hc⟩
  have hDS_sub : D ∩ Metric.ball c δ ⊆ Metric.ball c δ ∩ Θ := fun θ hθ ↦ ⟨hθ.2, hD_sub hθ.1⟩
  obtain ⟨d₀, hd₀D, hcd₀⟩ := Metric.mem_closure_iff.mp (hD_dense hc) δ hδ
  have hDS_ne : (D ∩ Metric.ball c δ).Nonempty :=
    ⟨d₀, hd₀D, by simpa only [Metric.mem_ball, dist_comm] using hcd₀⟩
  have hS_bdd : BddAbove ((fun θ ↦ h a θ y) '' (Metric.ball c δ ∩ Θ)) :=
    ⟨F y, by rintro _ ⟨θ, hθ, rfl⟩; exact (le_abs_self _).trans (hF_bdd θ hθ.2)⟩
  have hDS_bdd : BddAbove ((fun θ ↦ h a θ y) '' (D ∩ Metric.ball c δ)) :=
    hS_bdd.mono (Set.image_mono hDS_sub)
  refine le_antisymm ?_ (csSup_le_csSup hS_bdd (hDS_ne.image _) (Set.image_mono hDS_sub))
  refine csSup_le (hS_ne.image _) ?_
  rintro _ ⟨θ, ⟨hθ_ball, hθ_Θ⟩, rfl⟩
  refine le_of_forall_pos_lt_add fun r hr ↦ ?_
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousOn_iff.mp hh_cont θ hθ_Θ r hr
  obtain ⟨d, hdD, hθd⟩ := Metric.mem_closure_iff.mp (hD_dense hθ_Θ)
    (min r₁ (δ - dist θ c)) (lt_min hr₁_pos (sub_pos.mpr (Metric.mem_ball.mp hθ_ball)))
  have hd_ball : d ∈ Metric.ball c δ := by
    rw [Metric.mem_ball]
    calc dist d c ≤ dist d θ + dist θ c := dist_triangle d θ c
      _ < (δ - dist θ c) + dist θ c := by
        linarith [hθd.trans_le (min_le_right r₁ (δ - dist θ c)), dist_comm d θ]
      _ = δ := sub_add_cancel _ _
  have hd_val : h a θ y - r < h a d y := by
    have hdiff := hr₁ d (hD_sub hdD) (by rw [dist_comm]; exact hθd.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at hdiff; linarith [(abs_lt.mp hdiff).1]
  linarith [le_csSup hDS_bdd ⟨d, ⟨hdD, hd_ball⟩, rfl⟩]

open scoped Pointwise in
private lemma lBracket_eq_neg_uBracket {E : Type*} [PseudoMetricSpace E]
    (h : ℕ → E → ℝ → ℝ) (Θ : Set E) (c : E) (δ : ℝ) (a : ℕ) (y : ℝ) :
    lBracket h Θ c δ a y = -uBracket (fun a' θ y' ↦ -h a' θ y') Θ c δ a y := by
  simp only [lBracket, uBracket]
  rw [show (fun θ ↦ -h a θ y) '' (Metric.ball c δ ∩ Θ) =
      -((fun θ ↦ h a θ y) '' (Metric.ball c δ ∩ Θ)) by
    ext x; simp only [Set.mem_image, Set.mem_neg]
    exact ⟨fun ⟨θ, hθ, hx⟩ ↦ ⟨θ, hθ, by linarith⟩, fun ⟨θ, hθ, hx⟩ ↦ ⟨θ, hθ, by linarith⟩⟩,
    ← Real.sInf_def]

private lemma measurable_uBracket {E : Type*} [PseudoMetricSpace E]
    {h : ℕ → E → ℝ → ℝ} {Θ D : Set E} {F : ℝ → ℝ} {c : E} {δ : ℝ} {a : ℕ}
    (hc : c ∈ Θ) (hδ : 0 < δ) (hD_count : D.Countable) (hD_sub : D ⊆ Θ) (hD_dense : Θ ⊆ closure D)
    (hh_meas : ∀ θ ∈ Θ, Measurable (h a θ)) (hh_cont : ∀ y, ContinuousOn (fun θ ↦ h a θ y) Θ)
    (hF_bdd : ∀ θ ∈ Θ, ∀ y, |h a θ y| ≤ F y) :
    Measurable (uBracket h Θ c δ a) := by
  rw [show uBracket h Θ c δ a = fun y ↦ sSup ((fun θ ↦ h a θ y) '' (D ∩ Metric.ball c δ)) from
    funext fun y ↦ uBracket_eq_sSup_dense hc hδ hD_sub hD_dense (hh_cont y)
      fun θ hθ ↦ hF_bdd θ hθ y]
  exact Measurable.sSup (hD_count.mono Set.inter_subset_left) fun θ hθ ↦ hh_meas θ (hD_sub hθ.1)

private lemma measurable_lBracket {E : Type*} [PseudoMetricSpace E]
    {h : ℕ → E → ℝ → ℝ} {Θ D : Set E} {F : ℝ → ℝ} {c : E} {δ : ℝ} {a : ℕ}
    (hc : c ∈ Θ) (hδ : 0 < δ) (hD_count : D.Countable) (hD_sub : D ⊆ Θ) (hD_dense : Θ ⊆ closure D)
    (hh_meas : ∀ θ ∈ Θ, Measurable (h a θ)) (hh_cont : ∀ y, ContinuousOn (fun θ ↦ h a θ y) Θ)
    (hF_bdd : ∀ θ ∈ Θ, ∀ y, |h a θ y| ≤ F y) :
    Measurable (lBracket h Θ c δ a) := by
  rw [show lBracket h Θ c δ a = fun y ↦ -uBracket (fun a' θ y' ↦ -h a' θ y') Θ c δ a y from
    funext fun y ↦ lBracket_eq_neg_uBracket h Θ c δ a y]
  exact (measurable_uBracket hc hδ hD_count hD_sub hD_dense
    (fun θ hθ ↦ (hh_meas θ hθ).neg) (fun y ↦ (hh_cont y).neg)
    (fun θ hθ y ↦ by simpa only [abs_neg] using hF_bdd θ hθ y)).neg

private lemma bracket_bounds {E : Type*} [PseudoMetricSpace E]
    {h : ℕ → E → ℝ → ℝ} {Θ : Set E} {F Ψ : ℝ → ℝ} {c : E} {δ : ℝ} {a : ℕ} {y : ℝ}
    (hc : c ∈ Θ) (hδ : 0 < δ) (hF_bdd : ∀ θ ∈ Θ, |h a θ y| ≤ F y)
    (hΨ_lip : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, |h a θ₁ y - h a θ₂ y| ≤ Ψ y * dist θ₁ θ₂) :
    (|uBracket h Θ c δ a y| ≤ F y) ∧ (|lBracket h Θ c δ a y| ≤ F y) ∧
      (∀ θ ∈ Metric.ball c δ ∩ Θ,
        lBracket h Θ c δ a y ≤ h a θ y ∧ h a θ y ≤ uBracket h Θ c δ a y) ∧
      (uBracket h Θ c δ a y - lBracket h Θ c δ a y ≤ 2 * δ * |Ψ y|) := by
  have hS_ne : (Metric.ball c δ ∩ Θ).Nonempty := ⟨c, Metric.mem_ball_self hδ, hc⟩
  have h_bddAbove : BddAbove ((fun θ ↦ h a θ y) '' (Metric.ball c δ ∩ Θ)) :=
    ⟨F y, by rintro _ ⟨θ, hθ, rfl⟩; exact (le_abs_self _).trans (hF_bdd θ hθ.2)⟩
  have h_bddBelow : BddBelow ((fun θ ↦ h a θ y) '' (Metric.ball c δ ∩ Θ)) :=
    ⟨-F y, by rintro _ ⟨θ, hθ, rfl⟩; exact (abs_le.mp (hF_bdd θ hθ.2)).1⟩
  have hu_le : uBracket h Θ c δ a y ≤ F y :=
    csSup_le (hS_ne.image _) (by rintro _ ⟨θ, hθ, rfl⟩; exact (le_abs_self _).trans (hF_bdd θ hθ.2))
  have h_negF_le_u : -F y ≤ uBracket h Θ c δ a y :=
    (abs_le.mp (hF_bdd c hc)).1.trans (le_csSup h_bddAbove ⟨c, ⟨Metric.mem_ball_self hδ, hc⟩, rfl⟩)
  have hl_le : lBracket h Θ c δ a y ≤ F y :=
    (csInf_le h_bddBelow ⟨c, ⟨Metric.mem_ball_self hδ, hc⟩, rfl⟩).trans
      ((le_abs_self _).trans (hF_bdd c hc))
  have h_negF_le_l : -F y ≤ lBracket h Θ c δ a y :=
    le_csInf (hS_ne.image _) (by rintro _ ⟨θ, hθ, rfl⟩; exact (abs_le.mp (hF_bdd θ hθ.2)).1)
  have h_osc : uBracket h Θ c δ a y - lBracket h Θ c δ a y ≤ 2 * δ * |Ψ y| := by
    have h_pair : ∀ θ₁ ∈ Metric.ball c δ ∩ Θ, ∀ θ₂ ∈ Metric.ball c δ ∩ Θ,
        h a θ₁ y ≤ h a θ₂ y + 2 * δ * |Ψ y| := fun θ₁ hθ₁ θ₂ hθ₂ ↦ by
      have hdist : dist θ₁ θ₂ < 2 * δ := by
        calc dist θ₁ θ₂ ≤ dist θ₁ c + dist c θ₂ := dist_triangle θ₁ c θ₂
          _ < δ + δ := by
            rw [dist_comm c θ₂]
            exact add_lt_add (Metric.mem_ball.mp hθ₁.1) (Metric.mem_ball.mp hθ₂.1)
          _ = 2 * δ := by ring
      have hdiff : h a θ₁ y - h a θ₂ y ≤ |Ψ y| * (2 * δ) := by
        calc h a θ₁ y - h a θ₂ y ≤ |h a θ₁ y - h a θ₂ y| := le_abs_self _
          _ ≤ Ψ y * dist θ₁ θ₂ := hΨ_lip θ₁ hθ₁.2 θ₂ hθ₂.2
          _ ≤ |Ψ y| * dist θ₁ θ₂ := mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg
          _ ≤ |Ψ y| * (2 * δ) := mul_le_mul_of_nonneg_left hdist.le (abs_nonneg _)
      linarith
    have h1 : ∀ θ₂ ∈ Metric.ball c δ ∩ Θ, uBracket h Θ c δ a y - 2 * δ * |Ψ y| ≤ h a θ₂ y :=
      fun θ₂ hθ₂ ↦ by
        have hu : uBracket h Θ c δ a y ≤ h a θ₂ y + 2 * δ * |Ψ y| :=
          csSup_le (hS_ne.image _) (by rintro _ ⟨θ₁, hθ₁, rfl⟩; exact h_pair θ₁ hθ₁ θ₂ hθ₂)
        linarith
    have h2 : uBracket h Θ c δ a y - 2 * δ * |Ψ y| ≤ lBracket h Θ c δ a y :=
      le_csInf (hS_ne.image _) (by rintro _ ⟨θ₂, hθ₂, rfl⟩; exact h1 θ₂ hθ₂)
    linarith
  refine ⟨abs_le.mpr ⟨h_negF_le_u, hu_le⟩, abs_le.mpr ⟨h_negF_le_l, hl_le⟩, fun θ hθ ↦ ?_, h_osc⟩
  exact ⟨csInf_le h_bddBelow ⟨θ, hθ, rfl⟩, le_csSup h_bddAbove ⟨θ, hθ, rfl⟩⟩

private lemma ae_tendsto_bracket_avg_zero {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} {j : ℕ → Ω → ℕ}
    {μ : ℕ → Measure ℝ} {F : ℝ → ℝ} {η C_F : ℝ} (hη : 0 < η) (hCF : 0 < C_F)
    (hY_meas : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (Y s))
    (hj_meas : ∀ s, 1 ≤ s → Measurable[ℱ (s - 1)] (j s))
    (hμ_prob : ∀ a, IsProbabilityMeasure (μ a))
    (hF_int : ∀ a, Integrable (fun y : ℝ ↦ |F y| ^ (2 + η)) (μ a))
    (hF_mom : ∀ a, ∫ y : ℝ, |F y| ^ (2 + η) ∂(μ a) ≤ C_F)
    (h_law : ∀ s, 1 ≤ s → ∀ f : ℝ → ℝ, Measurable f → (∃ B, ∀ y, |f y| ≤ B) →
      P[fun ω ↦ f (Y s ω) | ℱ (s - 1)] =ᵐ[P] fun ω ↦ ∫ y, f y ∂(μ (j s ω)))
    (g : ℕ → ℝ → ℝ) (hg_meas : ∀ a, Measurable (g a)) (hg_bdd : ∀ a y, |g a y| ≤ F y) :
    ∀ᵐ ω ∂P, Tendsto (fun r : ℕ ↦ (r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r,
      (g (j s ω) (Y s ω) - ∫ y, g (j s ω) y ∂(μ (j s ω)))) atTop (𝓝 0) := by
  let Z : ℕ → Ω → ℝ := fun s ω ↦ g (j s ω) (Y s ω)
  let ν : ℕ → Measure ℝ := fun a ↦ (μ a).map (g a)
  have hZ_sm : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (Z s) := fun s hs ↦
    stronglyMeasurable_comp_selection (hY_meas s hs) (hj_meas s hs) hg_meas
  have hν_prob : ∀ a, IsProbabilityMeasure (ν a) := fun a ↦ by
    let _ := hμ_prob a
    exact ⟨by
      rw [Measure.map_apply (hg_meas a) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hg_rpow_int : ∀ a, Integrable (fun y : ℝ ↦ |g a y| ^ (2 + η)) (μ a) := fun a ↦
    (hF_int a).mono' ((continuous_abs.measurable.comp (hg_meas a)).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) ((hg_bdd a y).trans (le_abs_self _)) (by positivity))
  have hν_int : ∀ a, Integrable (fun z : ℝ ↦ |z| ^ (2 + η)) (ν a) := fun a ↦ by
    rw [integrable_map_measure (continuous_abs.measurable.pow_const _).aestronglyMeasurable
      (hg_meas a).aemeasurable]; exact hg_rpow_int a
  have hν_bdd : ∀ a, ∫ z : ℝ, |z| ^ (2 + η) ∂(ν a) ≤ C_F := fun a ↦ by
    rw [integral_map (hg_meas a).aemeasurable
      (continuous_abs.measurable.pow_const _).aestronglyMeasurable]
    exact (integral_mono (hg_rpow_int a) (hF_int a) fun y ↦
      Real.rpow_le_rpow (abs_nonneg _) ((hg_bdd a y).trans (le_abs_self _)) (by positivity)).trans
      (hF_mom a)
  have h_law_Z : ∀ s, 1 ≤ s → ∀ f : ℝ → ℝ, Measurable f → (∃ B, ∀ z, |f z| ≤ B) →
      P[fun ω ↦ f (Z s ω) | ℱ (s - 1)] =ᵐ[P] fun ω ↦ ∫ z, f z ∂(ν (j s ω)) := by
    intro s hs f hf ⟨B, hB⟩
    refine (condExp_comp_selection_bdd hs (hY_meas s hs) (hj_meas s hs) h_law
      (fun a ↦ hf.comp (hg_meas a)) (fun a y ↦ hB (g a y))).trans (ae_of_all _ fun ω ↦ ?_)
    change ∫ y, f (g (j s ω) y) ∂(μ (j s ω)) = ∫ z, f z ∂((μ (j s ω)).map (g (j s ω)))
    rw [← integral_map (hg_meas (j s ω)).aemeasurable hf.aestronglyMeasurable]
  have hg_L1_mu : ∀ a, Integrable (g a) (μ a) := fun a ↦ by
    let _ := hμ_prob a
    exact (integrable_abs_of_integrable_rpow (by linarith : (1 : ℝ) ≤ 2 + η) (hF_int a)).mono'
      (hg_meas a).aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]; exact (hg_bdd a y).trans (le_abs_self _))
  have hg_L1_bdd : ∀ a, ∫ y, |g a y| ∂(μ a) ≤ 1 + C_F := fun a ↦ by
    let _ := hμ_prob a
    have h_rhs : Integrable (fun y : ℝ ↦ 1 + |F y| ^ (2 + η)) (μ a) :=
      ((integrable_const (1 : ℝ)).add (hF_int a)).congr (ae_of_all _ fun _ ↦ rfl)
    refine (integral_mono (hg_L1_mu a).abs h_rhs fun y ↦ by
      have hF_le := rpow_le_one_add_rpow_top (y := F y) (p := 1) (q := 2 + η)
        zero_le_one (by linarith)
      rw [Real.rpow_one] at hF_le; exact ((hg_bdd a y).trans (le_abs_self _)).trans hF_le).trans ?_
    rw [integral_add (f := fun _ ↦ (1 : ℝ)) (integrable_const 1) (hF_int a), integral_const]
    simp only [smul_eq_mul, probReal_univ, one_mul]; linarith [hF_mom a]
  have hce_all : ∀ᵐ ω ∂P, ∀ s : ℕ, 1 ≤ s →
      P[Z s | ℱ (s - 1)] ω = ∫ y, g (j s ω) y ∂(μ (j s ω)) := ae_all_iff.mpr fun s ↦ by
    by_cases hs : 1 ≤ s
    · exact (condExp_comp_selection_ae_eq_integral hs (hY_meas s hs) (hj_meas s hs) h_law hg_meas
        hg_L1_mu hg_L1_bdd).2.mono fun ω hω _ ↦ hω
    · exact ae_of_all _ fun _ h ↦ (hs h).elim
  filter_upwards [ae_tendsto_inv_mul_sum_Icc_sub_condExp_zero_of_unif_rpow_moment
    hη hCF hZ_sm hj_meas hν_prob hν_int hν_bdd h_law_Z, hce_all] with ω hω hce
  refine hω.congr fun r ↦ ?_
  congr 1; exact Finset.sum_congr rfl fun s hs ↦ by rw [hce s (Finset.mem_Icc.mp hs).1]

private lemma integrable_of_abs_le_abs_rpow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {F g : ℝ → ℝ} {η : ℝ} (hη : 0 < η) (hg_meas : Measurable g)
    (hF_int : Integrable (fun y : ℝ ↦ |F y| ^ (2 + η)) μ) (hg_bdd : ∀ y, |g y| ≤ F y) :
    Integrable g μ :=
  (integrable_abs_of_integrable_rpow (by linarith : (1 : ℝ) ≤ 2 + η) hF_int).mono'
    hg_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]; exact (hg_bdd y).trans (le_abs_self _))

private lemma bracket_avg_abs_lt {E : Type*} [PseudoMetricSpace E]
    {μ : ℕ → Measure ℝ} {Θ : Set E} {h : ℕ → E → ℝ → ℝ} {c : E} {δ : ℝ} {θ : E}
    {j : ℕ → ℕ} {Y : ℕ → ℝ} {r : ℕ} {ε : ℝ} (hr : 1 ≤ r)
    (h_lu : ∀ a y, lBracket h Θ c δ a y ≤ h a θ y ∧ h a θ y ≤ uBracket h Θ c δ a y)
    (h_int_mono : ∀ a, ∫ y, lBracket h Θ c δ a y ∂(μ a) ≤ ∫ y, h a θ y ∂(μ a) ∧
      ∫ y, h a θ y ∂(μ a) ≤ ∫ y, uBracket h Θ c δ a y ∂(μ a))
    (h_gap : ∀ a, ∫ y, uBracket h Θ c δ a y ∂(μ a) - ∫ y, lBracket h Θ c δ a y ∂(μ a) ≤ ε / 2)
    (hu_lt : |(r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r,
      (uBracket h Θ c δ (j s) (Y s) - ∫ y, uBracket h Θ c δ (j s) y ∂(μ (j s)))| < ε / 2)
    (hl_lt : |(r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r,
      (lBracket h Θ c δ (j s) (Y s) - ∫ y, lBracket h Θ c δ (j s) y ∂(μ (j s)))| < ε / 2) :
    |(r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r, (h (j s) θ (Y s) - ∫ y, h (j s) θ y ∂(μ (j s)))| < ε := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have h_card : ((Finset.Icc 1 r).card : ℝ) = (r : ℝ) := by rw [Nat.card_Icc]; simp
  have h_upper : (r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r,
      (h (j s) θ (Y s) - ∫ y, h (j s) θ y ∂(μ (j s))) < ε := by
    have h_sum : ∑ s ∈ Finset.Icc 1 r, (h (j s) θ (Y s) - ∫ y, h (j s) θ y ∂(μ (j s))) ≤
        (∑ s ∈ Finset.Icc 1 r, (uBracket h Θ c δ (j s) (Y s) -
          ∫ y, uBracket h Θ c δ (j s) y ∂(μ (j s)))) + (r : ℝ) * (ε / 2) := by
      calc ∑ s ∈ Finset.Icc 1 r, (h (j s) θ (Y s) - ∫ y, h (j s) θ y ∂(μ (j s)))
          ≤ ∑ s ∈ Finset.Icc 1 r, ((uBracket h Θ c δ (j s) (Y s) -
              ∫ y, uBracket h Θ c δ (j s) y ∂(μ (j s))) + ε / 2) :=
            Finset.sum_le_sum fun s _ ↦ by
              linarith [(h_lu (j s) (Y s)).2, (h_int_mono (j s)).1, h_gap (j s)]
        _ = (∑ s ∈ Finset.Icc 1 r, (uBracket h Θ c δ (j s) (Y s) -
              ∫ y, uBracket h Θ c δ (j s) y ∂(μ (j s)))) + (r : ℝ) * (ε / 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, h_card]
    have h_mul := mul_le_mul_of_nonneg_left h_sum (inv_nonneg.mpr hr_pos.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul] at h_mul
    linarith [(abs_lt.mp hu_lt).2]
  have h_lower : -ε < (r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r,
      (h (j s) θ (Y s) - ∫ y, h (j s) θ y ∂(μ (j s))) := by
    have h_sum : (∑ s ∈ Finset.Icc 1 r, (lBracket h Θ c δ (j s) (Y s) -
          ∫ y, lBracket h Θ c δ (j s) y ∂(μ (j s)))) - (r : ℝ) * (ε / 2) ≤
        ∑ s ∈ Finset.Icc 1 r, (h (j s) θ (Y s) - ∫ y, h (j s) θ y ∂(μ (j s))) := by
      calc (∑ s ∈ Finset.Icc 1 r, (lBracket h Θ c δ (j s) (Y s) -
            ∫ y, lBracket h Θ c δ (j s) y ∂(μ (j s)))) - (r : ℝ) * (ε / 2)
          = ∑ s ∈ Finset.Icc 1 r, ((lBracket h Θ c δ (j s) (Y s) -
              ∫ y, lBracket h Θ c δ (j s) y ∂(μ (j s))) - ε / 2) := by
            symm; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, h_card]
        _ ≤ ∑ s ∈ Finset.Icc 1 r, (h (j s) θ (Y s) - ∫ y, h (j s) θ y ∂(μ (j s))) :=
            Finset.sum_le_sum fun s _ ↦ by
              linarith [(h_lu (j s) (Y s)).1, (h_int_mono (j s)).2, h_gap (j s)]
    have h_mul := mul_le_mul_of_nonneg_left h_sum (inv_nonneg.mpr hr_pos.le)
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul] at h_mul
    linarith [(abs_lt.mp hl_lt).1]
  exact abs_lt.mpr ⟨h_lower, h_upper⟩

private lemma ae_eventually_uniform_avg_sub_condExp_lt
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace E] {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} {j : ℕ → Ω → ℕ}
    {μ : ℕ → Measure ℝ} {Θ : Set E} {h : ℕ → E → ℝ → ℝ} {F Ψ : ℝ → ℝ} {η C_F C_Ψ : ℝ}
    (hη : 0 < η) (hCF : 0 < C_F) (hCΨ : 0 ≤ C_Ψ) (hΘ : IsCompact Θ)
    (hY_meas : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (Y s))
    (hj_meas : ∀ s, 1 ≤ s → Measurable[ℱ (s - 1)] (j s))
    (hμ_prob : ∀ a, IsProbabilityMeasure (μ a))
    (h_law : ∀ s, 1 ≤ s → ∀ f : ℝ → ℝ, Measurable f → (∃ B, ∀ y, |f y| ≤ B) →
      P[fun ω ↦ f (Y s ω) | ℱ (s - 1)] =ᵐ[P] fun ω ↦ ∫ y, f y ∂(μ (j s ω)))
    (hh_meas : ∀ a, ∀ θ ∈ Θ, Measurable (h a θ))
    (hh_cont : ∀ a y, ContinuousOn (fun θ ↦ h a θ y) Θ)
    (hF_bound : ∀ a, ∀ θ ∈ Θ, ∀ y, |h a θ y| ≤ F y)
    (hF_int : ∀ a, Integrable (fun y : ℝ ↦ |F y| ^ (2 + η)) (μ a))
    (hF_mom : ∀ a, ∫ y : ℝ, |F y| ^ (2 + η) ∂(μ a) ≤ C_F)
    (hΨ_lip : ∀ a, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ y, |h a θ₁ y - h a θ₂ y| ≤ Ψ y * dist θ₁ θ₂)
    (hΨ_int : ∀ a, Integrable Ψ (μ a)) (hΨ_mom : ∀ a, ∫ y : ℝ, |Ψ y| ∂(μ a) ≤ C_Ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ r : ℕ in atTop, ∀ θ ∈ Θ,
      |(r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r,
        (h (j s ω) θ (Y s ω) - ∫ y, h (j s ω) θ y ∂(μ (j s ω)))| < ε := by
  obtain ⟨D, hD_count, hD_sub, hD_dense⟩ := exists_countable_dense_subset_of_isCompact hΘ
  let δ : ℝ := ε / (4 * (C_Ψ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    Metric.finite_approx_of_totallyBounded hΘ.totallyBounded δ hδ
  have h_bracket_ae : ∀ c ∈ t, ∀ᵐ ω ∂P,
      Tendsto (fun r : ℕ ↦ (r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r,
        (uBracket h Θ c δ (j s ω) (Y s ω) -
          ∫ y, uBracket h Θ c δ (j s ω) y ∂(μ (j s ω)))) atTop (𝓝 0) ∧
      Tendsto (fun r : ℕ ↦ (r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r,
        (lBracket h Θ c δ (j s ω) (Y s ω) -
          ∫ y, lBracket h Θ c δ (j s ω) y ∂(μ (j s ω)))) atTop (𝓝 0) := fun c hc ↦
    (ae_tendsto_bracket_avg_zero hη hCF hY_meas hj_meas hμ_prob hF_int hF_mom h_law
      (uBracket h Θ c δ) (fun a ↦ measurable_uBracket (ht_sub hc) hδ hD_count hD_sub hD_dense
        (hh_meas a) (hh_cont a) (hF_bound a))
      (fun a y ↦ (bracket_bounds (ht_sub hc) hδ (hF_bound a · · y)
        (hΨ_lip a · · · · y)).1)).and
      (ae_tendsto_bracket_avg_zero hη hCF hY_meas hj_meas hμ_prob hF_int hF_mom h_law
        (lBracket h Θ c δ) (fun a ↦ measurable_lBracket (ht_sub hc) hδ hD_count hD_sub hD_dense
          (hh_meas a) (hh_cont a) (hF_bound a))
        (fun a y ↦ (bracket_bounds (ht_sub hc) hδ (hF_bound a · · y)
          (hΨ_lip a · · · · y)).2.1))
  have h_gap_int : ∀ c ∈ t, ∀ a,
      ∫ y, uBracket h Θ c δ a y ∂(μ a) - ∫ y, lBracket h Θ c δ a y ∂(μ a) ≤ ε / 2 := by
    intro c hc a
    have hcΘ : c ∈ Θ := ht_sub hc
    let _ := hμ_prob a
    have hu_int : Integrable (uBracket h Θ c δ a) (μ a) := integrable_of_abs_le_abs_rpow hη
      (measurable_uBracket hcΘ hδ hD_count hD_sub hD_dense (hh_meas a) (hh_cont a) (hF_bound a))
      (hF_int a) fun y ↦ (bracket_bounds hcΘ hδ (hF_bound a · · y) (hΨ_lip a · · · · y)).1
    have hl_int : Integrable (lBracket h Θ c δ a) (μ a) := integrable_of_abs_le_abs_rpow hη
      (measurable_lBracket hcΘ hδ hD_count hD_sub hD_dense (hh_meas a) (hh_cont a) (hF_bound a))
      (hF_int a) fun y ↦ (bracket_bounds hcΘ hδ (hF_bound a · · y) (hΨ_lip a · · · · y)).2.1
    have h_le : ∫ y, uBracket h Θ c δ a y ∂(μ a) - ∫ y, lBracket h Θ c δ a y ∂(μ a) ≤
        2 * δ * C_Ψ := by
      rw [← integral_sub hu_int hl_int]
      refine (integral_mono (hu_int.sub hl_int) ((hΨ_int a).abs.const_mul (2 * δ)) fun y ↦
        (bracket_bounds hcΘ hδ (hF_bound a · · y) (hΨ_lip a · · · · y)).2.2.2).trans ?_
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hΨ_mom a) (by positivity)
    have h1 : 2 * δ * C_Ψ = (ε / 2) * (C_Ψ / (C_Ψ + 1)) := by
      dsimp only [δ]; field_simp [(by positivity : (0 : ℝ) < C_Ψ + 1).ne']; ring
    exact h_le.trans (h1 ▸ mul_le_of_le_one_right (half_pos hε).le
      ((div_le_one (by positivity)).mpr (lt_add_one C_Ψ).le))
  filter_upwards [(ae_ball_iff ht_fin.countable).mpr h_bracket_ae] with ω hω
  have h_ev : ∀ c ∈ t, ∀ᶠ r : ℕ in atTop,
      |(r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r, (uBracket h Θ c δ (j s ω) (Y s ω) -
        ∫ y, uBracket h Θ c δ (j s ω) y ∂(μ (j s ω)))| < ε / 2 ∧
      |(r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r, (lBracket h Θ c δ (j s ω) (Y s ω) -
        ∫ y, lBracket h Θ c δ (j s ω) y ∂(μ (j s ω)))| < ε / 2 := fun c hc ↦ by
    filter_upwards [(Metric.tendsto_nhds.mp (hω c hc).1) (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp (hω c hc).2) (ε / 2) (half_pos hε)] with r hru hrl
    exact ⟨by simpa only [Real.dist_eq, sub_zero] using hru,
      by simpa only [Real.dist_eq, sub_zero] using hrl⟩
  filter_upwards [(ht_fin.eventually_all).mpr h_ev, eventually_ge_atTop 1] with r hr hr_pos θ hθ
  obtain ⟨c, hc_t, hθ_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hθ)
  have hcΘ : c ∈ Θ := ht_sub hc_t
  have hθ_mem : θ ∈ Metric.ball c δ ∩ Θ := ⟨hθ_ball, hθ⟩
  have h_ints : ∀ a, Integrable (uBracket h Θ c δ a) (μ a) ∧
      Integrable (h a θ) (μ a) ∧ Integrable (lBracket h Θ c δ a) (μ a) := fun a ↦ by
    let _ := hμ_prob a
    exact ⟨integrable_of_abs_le_abs_rpow hη
        (measurable_uBracket hcΘ hδ hD_count hD_sub hD_dense (hh_meas a) (hh_cont a) (hF_bound a))
        (hF_int a) (fun y ↦ (bracket_bounds hcΘ hδ (hF_bound a · · y) (hΨ_lip a · · · · y)).1),
      integrable_of_abs_le_abs_rpow hη (hh_meas a θ hθ) (hF_int a) (fun y ↦ hF_bound a θ hθ y),
      integrable_of_abs_le_abs_rpow hη
        (measurable_lBracket hcΘ hδ hD_count hD_sub hD_dense (hh_meas a) (hh_cont a) (hF_bound a))
        (hF_int a) (fun y ↦ (bracket_bounds hcΘ hδ (hF_bound a · · y) (hΨ_lip a · · · · y)).2.1)⟩
  refine bracket_avg_abs_lt hr_pos
    (fun a y ↦ (bracket_bounds hcΘ hδ (hF_bound a · · y) (hΨ_lip a · · · · y)).2.2.1 θ hθ_mem)
    (fun a ↦ ⟨integral_mono (h_ints a).2.2 (h_ints a).2.1 fun y ↦
      (bracket_bounds hcΘ hδ (hF_bound a · · y) (hΨ_lip a · · · · y)).2.2.1 θ hθ_mem |>.1,
      integral_mono (h_ints a).2.1 (h_ints a).1 fun y ↦
        (bracket_bounds hcΘ hδ (hF_bound a · · y) (hΨ_lip a · · · · y)).2.2.1 θ hθ_mem |>.2⟩)
    (h_gap_int c hc_t) (hr c hc_t).1 (hr c hc_t).2

/-- **Uniform adaptive martingale law of large numbers over compact parameter spaces**: under a
uniform `(2 + η)`-integrable envelope `F` and an `L¹`-integrable Lipschitz envelope `Ψ`, the
empirical-minus-conditional-integral process converges to `0` uniformly over `θ ∈ Θ` almost
surely. -/
theorem ae_uniform_tendsto_avg_sub_condExp_zero_of_compact
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace E] {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} {j : ℕ → Ω → ℕ}
    {μ : ℕ → Measure ℝ} {Θ : Set E} {h : ℕ → E → ℝ → ℝ} {F Ψ : ℝ → ℝ} {η C_F C_Ψ : ℝ}
    (hη : 0 < η) (hCF : 0 < C_F) (hCΨ : 0 ≤ C_Ψ)
    (hΘ : IsCompact Θ)
    (hY_meas : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (Y s))
    (hj_meas : ∀ s, 1 ≤ s → Measurable[ℱ (s - 1)] (j s))
    (hμ_prob : ∀ a, IsProbabilityMeasure (μ a))
    (h_law : ∀ s, 1 ≤ s → ∀ f : ℝ → ℝ, Measurable f → (∃ B, ∀ y, |f y| ≤ B) →
      P[fun ω ↦ f (Y s ω) | ℱ (s - 1)] =ᵐ[P] fun ω ↦ ∫ y, f y ∂(μ (j s ω)))
    (hh_meas : ∀ a, ∀ θ ∈ Θ, Measurable (h a θ))
    (hh_cont : ∀ a y, ContinuousOn (fun θ ↦ h a θ y) Θ)
    (hF_bound : ∀ a, ∀ θ ∈ Θ, ∀ y, |h a θ y| ≤ F y)
    (hF_int : ∀ a, Integrable (fun y : ℝ ↦ |F y| ^ (2 + η)) (μ a))
    (hF_mom : ∀ a, ∫ y : ℝ, |F y| ^ (2 + η) ∂(μ a) ≤ C_F)
    (hΨ_lip : ∀ a, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ y, |h a θ₁ y - h a θ₂ y| ≤ Ψ y * dist θ₁ θ₂)
    (hΨ_int : ∀ a, Integrable Ψ (μ a))
    (hΨ_mom : ∀ a, ∫ y : ℝ, |Ψ y| ∂(μ a) ≤ C_Ψ) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ r : ℕ in atTop, ∀ θ ∈ Θ,
      |(r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r,
        (h (j s ω) θ (Y s ω) - ∫ y, h (j s ω) θ y ∂(μ (j s ω)))| < ε := by
  have h_seq : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ r : ℕ in atTop, ∀ θ ∈ Θ,
      |(r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r,
        (h (j s ω) θ (Y s ω) - ∫ y, h (j s ω) θ y ∂(μ (j s ω)))| < 1 / ((m : ℝ) + 1) :=
    fun m ↦ ae_eventually_uniform_avg_sub_condExp_lt hη hCF hCΨ hΘ hY_meas hj_meas hμ_prob
      h_law hh_meas hh_cont hF_bound hF_int hF_mom hΨ_lip hΨ_int hΨ_mom (by positivity)
  filter_upwards [ae_all_iff.mpr h_seq] with ω hω ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact (hω m).mono fun r hr θ hθ ↦ (hr θ hθ).trans hm

/-- **Supremum form of the uniform adaptive martingale law of large numbers over compact parameter
spaces**: under the hypotheses of
`Papers.«arxiv-2608.00201».ae_uniform_tendsto_avg_sub_condExp_zero_of_compact`, the supremum over
`θ : Θ` of the absolute empirical-minus-conditional-integral averages converges to `0` almost
surely. -/
theorem ae_tendsto_sSup_avg_sub_condExp_zero_of_compact
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace E] {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} {j : ℕ → Ω → ℕ}
    {μ : ℕ → Measure ℝ} {Θ : Set E} {h : ℕ → E → ℝ → ℝ} {F Ψ : ℝ → ℝ} {η C_F C_Ψ : ℝ}
    (hη : 0 < η) (hCF : 0 < C_F) (hCΨ : 0 ≤ C_Ψ)
    (hΘ : IsCompact Θ)
    (hY_meas : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (Y s))
    (hj_meas : ∀ s, 1 ≤ s → Measurable[ℱ (s - 1)] (j s))
    (hμ_prob : ∀ a, IsProbabilityMeasure (μ a))
    (h_law : ∀ s, 1 ≤ s → ∀ f : ℝ → ℝ, Measurable f → (∃ B, ∀ y, |f y| ≤ B) →
      P[fun ω ↦ f (Y s ω) | ℱ (s - 1)] =ᵐ[P] fun ω ↦ ∫ y, f y ∂(μ (j s ω)))
    (hh_meas : ∀ a, ∀ θ ∈ Θ, Measurable (h a θ))
    (hh_cont : ∀ a y, ContinuousOn (fun θ ↦ h a θ y) Θ)
    (hF_bound : ∀ a, ∀ θ ∈ Θ, ∀ y, |h a θ y| ≤ F y)
    (hF_int : ∀ a, Integrable (fun y : ℝ ↦ |F y| ^ (2 + η)) (μ a))
    (hF_mom : ∀ a, ∫ y : ℝ, |F y| ^ (2 + η) ∂(μ a) ≤ C_F)
    (hΨ_lip : ∀ a, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ y, |h a θ₁ y - h a θ₂ y| ≤ Ψ y * dist θ₁ θ₂)
    (hΨ_int : ∀ a, Integrable Ψ (μ a))
    (hΨ_mom : ∀ a, ∫ y : ℝ, |Ψ y| ∂(μ a) ≤ C_Ψ) :
    ∀ᵐ ω ∂P, Tendsto (fun r : ℕ ↦ sSup (Set.range fun θ : Θ ↦
      |(r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r,
        (h (j s ω) θ.1 (Y s ω) - ∫ y, h (j s ω) θ.1 y ∂(μ (j s ω)))|)) atTop (𝓝 0) := by
  filter_upwards [ae_uniform_tendsto_avg_sub_condExp_zero_of_compact hη hCF hCΨ hΘ hY_meas hj_meas
    hμ_prob h_law hh_meas hh_cont hF_bound hF_int hF_mom hΨ_lip hΨ_int hΨ_mom] with ω hω
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hω (ε / 2) (half_pos hε)] with r hr
  rcases Θ.eq_empty_or_nonempty with rfl | ⟨θ₀, hθ₀⟩
  · have h_emp : (Set.range fun θ : (∅ : Set E) ↦ |(r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r,
        (h (j s ω) θ.1 (Y s ω) - ∫ y, h (j s ω) θ.1 y ∂(μ (j s ω)))|) = ∅ := by ext x; simp
    rw [h_emp, Real.sSup_empty]; simpa [Real.dist_eq] using hε
  · have hne : (Set.range fun θ : Θ ↦ |(r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r,
        (h (j s ω) θ.1 (Y s ω) - ∫ y, h (j s ω) θ.1 y ∂(μ (j s ω)))|).Nonempty :=
      ⟨_, ⟨⟨θ₀, hθ₀⟩, rfl⟩⟩
    have hbdd : BddAbove (Set.range fun θ : Θ ↦ |(r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r,
        (h (j s ω) θ.1 (Y s ω) - ∫ y, h (j s ω) θ.1 y ∂(μ (j s ω)))|) :=
      ⟨ε / 2, by rintro _ ⟨θ, rfl⟩; exact (hr θ.1 θ.2).le⟩
    have hnn : 0 ≤ sSup (Set.range fun θ : Θ ↦ |(r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r,
        (h (j s ω) θ.1 (Y s ω) - ∫ y, h (j s ω) θ.1 y ∂(μ (j s ω)))|) :=
      (abs_nonneg _).trans (le_csSup hbdd ⟨⟨θ₀, hθ₀⟩, rfl⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact (csSup_le hne (by rintro _ ⟨θ, rfl⟩; exact (hr θ.1 θ.2).le)).trans_lt (half_lt_self hε)

end CompactUniformLLN

/-! ### Adaptive Binary Bernoulli Process Interface and Fourth-Moment Bound -/

section AdaptiveBernoulliAndFourthMoment

/-- An `(ℱ, P)`-adapted binary response process `(j_s, Y_s)_{s ≥ 1}` with conditional success
probabilities `p : J → ℝ` satisfies: for every `s ≥ 1`, `j s` is `ℱ (s - 1)`-measurable, `Y s` is
`ℱ s`-measurable, and `P[1_{Y_s} | ℱ (s - 1)] = p (j s)` almost surely. -/
def IsAdaptiveBernoulliProcess {Ω J : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace J]
    (p : J → ℝ) (ℱ : Filtration ℕ m0) (P : Measure Ω)
    (j : ℕ → Ω → J) (Y : ℕ → Ω → Bool) : Prop :=
  ∀ s, 1 ≤ s → Measurable[ℱ (s - 1)] (j s) ∧ Measurable[ℱ s] (Y s) ∧
    P[fun ω ↦ (if Y s ω then (1 : ℝ) else 0) | ℱ (s - 1)] =ᵐ[P] fun ω ↦ p (j s ω)

/-- Definitional unfolding of `Papers.«arxiv-2608.00201».IsAdaptiveBernoulliProcess`. -/
theorem isAdaptiveBernoulliProcess_def {Ω J : Type*} {m0 : MeasurableSpace Ω}
    [MeasurableSpace J] (p : J → ℝ) (ℱ : Filtration ℕ m0) (P : Measure Ω)
    (j : ℕ → Ω → J) (Y : ℕ → Ω → Bool) :
    IsAdaptiveBernoulliProcess p ℱ P j Y =
      (∀ s, 1 ≤ s → Measurable[ℱ (s - 1)] (j s) ∧ Measurable[ℱ s] (Y s) ∧
        P[fun ω ↦ (if Y s ω then (1 : ℝ) else 0) | ℱ (s - 1)] =ᵐ[P] fun ω ↦ p (j s ω)) := rfl

/-- Characterization of `Papers.«arxiv-2608.00201».IsAdaptiveBernoulliProcess`. -/
@[simp, grind =]
theorem isAdaptiveBernoulliProcess_iff {Ω J : Type*} {m0 : MeasurableSpace Ω}
    [MeasurableSpace J] {p : J → ℝ} {ℱ : Filtration ℕ m0} {P : Measure Ω}
    {j : ℕ → Ω → J} {Y : ℕ → Ω → Bool} :
    IsAdaptiveBernoulliProcess p ℱ P j Y ↔
      ∀ s, 1 ≤ s → Measurable[ℱ (s - 1)] (j s) ∧ Measurable[ℱ s] (Y s) ∧
        P[fun ω ↦ (if Y s ω then (1 : ℝ) else 0) | ℱ (s - 1)] =ᵐ[P] fun ω ↦ p (j s ω) :=
  Iff.rfl

private lemma stronglyMeasurable_bool_ind {Ω : Type*} {m : MeasurableSpace Ω} {Y : Ω → Bool}
    (hY : Measurable[m] Y) :
    StronglyMeasurable[m] (fun ω ↦ if Y ω then (1 : ℝ) else 0) := by
  let _ : MeasurableSpace Ω := m
  exact (measurable_const.ite (hY (measurableSet_singleton true))
    measurable_const).stronglyMeasurable

/-- Conditional expectation of any measurable function `g (j s ω) (Y s ω)` of the adaptive
selection and binary response given `ℱ (s - 1)` equals
`p (j s ω) * g (j s ω) true + (1 - p (j s ω)) * g (j s ω) false` almost everywhere. -/
theorem condExp_adaptive_binary {Ω J : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace J]
    {P : Measure Ω} [IsFiniteMeasure P] {p : J → ℝ} {ℱ : Filtration ℕ m0}
    {j : ℕ → Ω → J} {Y : ℕ → Ω → Bool}
    (hproc : IsAdaptiveBernoulliProcess p ℱ P j Y) {s : ℕ} (hs : 1 ≤ s)
    {g : J → Bool → ℝ} (hg_meas : ∀ b : Bool, Measurable (fun a : J ↦ g a b))
    (hg_int : ∀ b : Bool, Integrable (fun ω ↦ g (j s ω) b) P) :
    P[fun ω ↦ g (j s ω) (Y s ω) | ℱ (s - 1)] =ᵐ[P]
      fun ω ↦ p (j s ω) * g (j s ω) true + (1 - p (j s ω)) * g (j s ω) false := by
  obtain ⟨hj, hY, hp⟩ := hproc s hs
  let Z : Ω → ℝ := fun ω ↦ if Y s ω then 1 else 0
  let u : Ω → ℝ := fun ω ↦ g (j s ω) true - g (j s ω) false
  let v : Ω → ℝ := fun ω ↦ g (j s ω) false
  have hZ_sm : StronglyMeasurable[ℱ s] Z := stronglyMeasurable_bool_ind hY
  have hZ_int : Integrable Z P := Integrable.of_bound
    (hZ_sm.mono (ℱ.le s)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      dsimp only [Z]; split_ifs <;> norm_num)
  have hu_sm : StronglyMeasurable[ℱ (s - 1)] u :=
    (((hg_meas true).comp hj).sub ((hg_meas false).comp hj)).stronglyMeasurable
  have hv_sm : StronglyMeasurable[ℱ (s - 1)] v := ((hg_meas false).comp hj).stronglyMeasurable
  have huZ_int : Integrable (u * Z) P := ((hg_int true).sub (hg_int false)).mono
    ((hu_sm.mono (ℱ.le (s - 1))).mul (hZ_sm.mono (ℱ.le s))).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (by dsimp only [Z]; split_ifs <;> norm_num))
  rw [show (fun ω ↦ g (j s ω) (Y s ω)) = u * Z + v from by
    ext ω; dsimp only [Pi.add_apply, Pi.mul_apply, u, v, Z]; cases Y s ω <;> simp]
  filter_upwards [condExp_add huZ_int (hg_int false) (ℱ (s - 1)),
    condExp_mul_of_stronglyMeasurable_left hu_sm huZ_int hZ_int, hp] with ω ha hm hpω
  simp only [Pi.add_apply] at ha
  rw [ha, hm, condExp_of_stronglyMeasurable (ℱ.le (s - 1)) hv_sm (hg_int false)]
  dsimp only [u, v, Pi.mul_apply]
  change _ * P[Z | ℱ (s - 1)] ω + _ = _
  rw [show P[Z | ℱ (s - 1)] ω = p (j s ω) from hpω]; ring

private lemma ae_abs_sub_condExp_bool_le_one {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ m0) {Y : Ω → Bool}
    (hY : Measurable Y) :
    ∀ᵐ ω ∂P, |(if Y ω then (1 : ℝ) else 0) -
      P[fun ω' ↦ if Y ω' then (1 : ℝ) else 0 | m] ω| ≤ 1 := by
  let Z : Ω → ℝ := fun ω ↦ if Y ω then 1 else 0
  have hZ_sm : StronglyMeasurable Z := stronglyMeasurable_bool_ind hY
  have hZ_int : Integrable Z P :=
    Integrable.of_bound hZ_sm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      dsimp only [Z]; split_ifs <;> norm_num)
  have h0 : (fun _ : Ω ↦ (0 : ℝ)) ≤ᵐ[P] P[Z | m] := by
    have hle := condExp_mono (m := m) (integrable_const (0 : ℝ)) hZ_int
      (ae_of_all _ fun ω ↦ by dsimp only [Z]; split_ifs <;> norm_num)
    simpa [condExp_const hm] using hle
  have h1 : P[Z | m] ≤ᵐ[P] (fun _ : Ω ↦ (1 : ℝ)) := by
    have hle := condExp_mono (m := m) hZ_int (integrable_const (1 : ℝ))
      (ae_of_all _ fun ω ↦ by dsimp only [Z]; split_ifs <;> norm_num)
    simpa [condExp_const hm] using hle
  filter_upwards [h0, h1] with ω h0ω h1ω
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hZ0 : 0 ≤ Z ω := by dsimp only [Z]; split_ifs <;> norm_num
    linarith
  · have hZ1 : Z ω ≤ 1 := by dsimp only [Z]; split_ifs <;> norm_num
    linarith

private lemma integral_inner_martingale_bool_step_zero {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℕ m0} {k : ℕ}
    {eHat : Ω → ℝ} (he_sm : StronglyMeasurable[ℱ (k + 1)] eHat)
    (he_bdd : ∀ᵐ ω ∂P, |eHat ω| ≤ 1) (he_ce : P[eHat | ℱ k] =ᵐ[P] 0)
    {β : Ω → E} (hβ_sm : StronglyMeasurable[ℱ k] β) {Mβ : ℝ} (hβ_bdd : ∀ᵐ ω ∂P, ‖β ω‖ ≤ Mβ)
    {U : Ω → E} (hU_sm : StronglyMeasurable[ℱ k] U) {MU : ℝ} (hU_bdd : ∀ᵐ ω ∂P, ‖U ω‖ ≤ MU) :
    ∫ ω, ⟪U ω, eHat ω • β ω⟫_ℝ ∂P = 0 := by
  let φ : Ω → ℝ := fun ω ↦ ⟪U ω, β ω⟫_ℝ
  have hφ_sm : StronglyMeasurable[ℱ k] φ := hU_sm.inner hβ_sm
  have hφ_int : Integrable φ P := by
    refine Integrable.of_bound (hφ_sm.mono (ℱ.le k)).aestronglyMeasurable (max (MU * Mβ) 0) ?_
    filter_upwards [hU_bdd, hβ_bdd] with ω hUω hβω
    rw [Real.norm_eq_abs]
    have h_inn : |⟪U ω, β ω⟫_ℝ| ≤ ‖U ω‖ * ‖β ω‖ := by
      simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (U ω) (β ω)
    exact h_inn.trans ((mul_le_mul hUω hβω (norm_nonneg _)
      ((norm_nonneg _).trans hUω)).trans (le_max_left _ _))
  have he_int : Integrable eHat P :=
    Integrable.of_bound (he_sm.mono (ℱ.le (k + 1))).aestronglyMeasurable 1
      (he_bdd.mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω)
  have hprod_int : Integrable (φ * eHat) P := by
    refine hφ_int.mono
      ((hφ_sm.mono (ℱ.le k)).mul (he_sm.mono (ℱ.le (k + 1)))).aestronglyMeasurable ?_
    filter_upwards [he_bdd] with ω hω
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hω
  have hpull := condExp_mul_of_stronglyMeasurable_left hφ_sm hprod_int he_int
  have h0 : P[φ * eHat | ℱ k] =ᵐ[P] 0 := by
    filter_upwards [hpull, he_ce] with ω hp hz
    simp only [Pi.zero_apply] at hz ⊢
    rw [hp, Pi.mul_apply, hz, mul_zero]
  have h_eq : (fun ω ↦ ⟪U ω, eHat ω • β ω⟫_ℝ) = φ * eHat := by
    ext ω; simp [φ, real_inner_smul_right, mul_comm]
  rw [h_eq, ← integral_condExp (ℱ.le k), integral_congr_ae h0]
  simp

private lemma bernoulli_martingale_sq_bound {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℕ m0} {eHat : ℕ → Ω → ℝ} {β : ℕ → Ω → E} {C : ℝ}
    (hC_nn : 0 ≤ C)
    (he_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (eHat (k + 1)))
    (he_bdd : ∀ k, ∀ᵐ ω ∂P, |eHat (k + 1) ω| ≤ 1)
    (he_ce : ∀ k, P[eHat (k + 1) | ℱ k] =ᵐ[P] 0)
    (hβ_sm : ∀ k, StronglyMeasurable[ℱ k] (β k)) (hβ_bdd : ∀ k ω, ‖β k ω‖ ≤ C) :
    let d : ℕ → Ω → E := fun k ω ↦ eHat (k + 1) ω • β k ω
    let S : ℕ → Ω → E := fun n ω ↦ ∑ k ∈ Finset.range n, d k ω
    (∀ k, StronglyMeasurable[ℱ (k + 1)] (d k)) ∧
    (∀ k, ∀ᵐ ω ∂P, ‖d k ω‖ ≤ C) ∧
    (∀ n, StronglyMeasurable[ℱ n] (S n)) ∧
    (∀ n, ∀ᵐ ω ∂P, ‖S n ω‖ ≤ (n : ℝ) * C) ∧
    (∀ n m : ℕ, Integrable (fun ω ↦ ‖S n ω‖ ^ m) P) ∧
    (∀ n : ℕ, ∫ ω, ‖S n ω‖ ^ 2 ∂P ≤ (n : ℝ) * C ^ 2) := by
  intro d S
  have hd_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k) := fun k ↦
    (he_sm k).smul ((hβ_sm k).mono (ℱ.mono (Nat.le_succ k)))
  have hd_bdd : ∀ k, ∀ᵐ ω ∂P, ‖d k ω‖ ≤ C := fun k ↦
    (he_bdd k).mono fun ω hω ↦ by
      rw [show d k ω = eHat (k + 1) ω • β k ω from rfl, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hω).trans (hβ_bdd k ω)
  have hS_sm : ∀ n, StronglyMeasurable[ℱ n] (S n) := fun n ↦ by
    rw [show S n = ∑ k ∈ Finset.range n, d k by ext ω; simp [S]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (hd_sm k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
  have hS_bdd : ∀ n, ∀ᵐ ω ∂P, ‖S n ω‖ ≤ (n : ℝ) * C := fun n ↦
    ((ae_ball_iff (Finset.finite_toSet (Finset.range n)).countable).mpr
      fun k _ ↦ hd_bdd k).mono fun ω hω ↦ (norm_sum_le _ _).trans
        ((Finset.sum_le_sum hω).trans_eq (by simp))
  have hS_pow : ∀ n m : ℕ, Integrable (fun ω ↦ ‖S n ω‖ ^ m) P := fun n m ↦
    Integrable.of_bound (((hS_sm n).mono (ℱ.le n)).norm.pow m).aestronglyMeasurable
      (((n : ℝ) * C) ^ m) ((hS_bdd n).mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) m)]
        exact pow_le_pow_left₀ (norm_nonneg _) hω m)
  have hd_pow : ∀ k m : ℕ, Integrable (fun ω ↦ ‖d k ω‖ ^ m) P := fun k m ↦
    Integrable.of_bound (((hd_sm k).mono (ℱ.le (k + 1))).norm.pow m).aestronglyMeasurable
      (C ^ m) ((hd_bdd k).mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) m)]
        exact pow_le_pow_left₀ (norm_nonneg _) hω m)
  have h_sq : ∀ n : ℕ, ∫ ω, ‖S n ω‖ ^ 2 ∂P ≤ (n : ℝ) * C ^ 2 := fun n ↦ by
    induction n with
    | zero => simp [S]
    | succ k ih =>
      have h_cross_int : Integrable (fun ω ↦ 2 * ⟪S k ω, d k ω⟫_ℝ) P := by
        refine Integrable.of_bound (stronglyMeasurable_const.mul
          (((hS_sm k).mono (ℱ.le k)).inner ((hd_sm k).mono (ℱ.le (k + 1))))).aestronglyMeasurable
          (2 * ((k : ℝ) * C * C)) ?_
        filter_upwards [hS_bdd k, hd_bdd k] with ω hSω hdω
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h_inn : |⟪S k ω, d k ω⟫_ℝ| ≤ ‖S k ω‖ * ‖d k ω‖ := by
          simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (S k ω) (d k ω)
        exact mul_le_mul_of_nonneg_left
          (h_inn.trans (mul_le_mul hSω hdω (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg k) hC_nn)))
          (by norm_num)
      have h_cross0 : ∫ ω, ⟪S k ω, d k ω⟫_ℝ ∂P = 0 :=
        integral_inner_martingale_bool_step_zero (he_sm k) (he_bdd k) (he_ce k)
          (hβ_sm k) (ae_of_all _ (hβ_bdd k)) (hS_sm k) (hS_bdd k)
      simp_rw [fun ω ↦ show ‖S (k + 1) ω‖ ^ 2 =
          (‖S k ω‖ ^ 2 + 2 * ⟪S k ω, d k ω⟫_ℝ) + ‖d k ω‖ ^ 2 by
        rw [show S (k + 1) ω = S k ω + d k ω by simp [S, Finset.sum_range_succ], norm_add_sq_real]]
      rw [integral_add (f := fun ω ↦ ‖S k ω‖ ^ 2 + 2 * ⟪S k ω, d k ω⟫_ℝ)
          ((hS_pow k 2).add h_cross_int) (hd_pow k 2),
        integral_add (f := fun ω ↦ ‖S k ω‖ ^ 2) (hS_pow k 2) h_cross_int,
        integral_const_mul, h_cross0, mul_zero, add_zero]
      have hdk_le : ∫ ω, ‖d k ω‖ ^ 2 ∂P ≤ C ^ 2 :=
        (integral_mono_ae (hd_pow k 2) (integrable_const (C ^ 2))
          ((hd_bdd k).mono fun ω hω ↦ pow_le_pow_left₀ (norm_nonneg _) hω 2)).trans_eq (by simp)
      push_cast; linarith
  exact ⟨hd_sm, hd_bdd, hS_sm, hS_bdd, hS_pow, h_sq⟩

private lemma bernoulli_martingale_pow4_bound {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℕ m0} {eHat : ℕ → Ω → ℝ} {β : ℕ → Ω → E} {C : ℝ}
    (hC_nn : 0 ≤ C)
    (he_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (eHat (k + 1)))
    (he_bdd : ∀ k, ∀ᵐ ω ∂P, |eHat (k + 1) ω| ≤ 1)
    (he_ce : ∀ k, P[eHat (k + 1) | ℱ k] =ᵐ[P] 0)
    (hβ_sm : ∀ k, StronglyMeasurable[ℱ k] (β k)) (hβ_bdd : ∀ k ω, ‖β k ω‖ ≤ C) :
    ∀ n : ℕ, ∫ ω, ‖∑ k ∈ Finset.range n, eHat (k + 1) ω • β k ω‖ ^ 4 ∂P ≤
      (4 * (n : ℝ) ^ 2 + 3 * (n : ℝ)) * C ^ 4 := by
  obtain ⟨hd_sm, hd_bdd, hS_sm, hS_bdd, hS_pow, h_sq⟩ :=
    bernoulli_martingale_sq_bound hC_nn he_sm he_bdd he_ce hβ_sm hβ_bdd
  intro n
  let d : ℕ → Ω → E := fun k ω ↦ eHat (k + 1) ω • β k ω
  let S : ℕ → Ω → E := fun n ω ↦ ∑ k ∈ Finset.range n, d k ω
  change ∫ ω, ‖S n ω‖ ^ 4 ∂P ≤ (4 * (n : ℝ) ^ 2 + 3 * (n : ℝ)) * C ^ 4
  induction n with
  | zero => simp [S]
  | succ k ih =>
    let L : Ω → ℝ := fun ω ↦ 4 * (‖S k ω‖ ^ 2 * ⟪S k ω, d k ω⟫_ℝ)
    have hL_int : Integrable L P := by
      refine Integrable.of_bound (stronglyMeasurable_const.mul
        ((((hS_sm k).mono (ℱ.le k)).norm.pow 2).mul
          (((hS_sm k).mono (ℱ.le k)).inner
            ((hd_sm k).mono (ℱ.le (k + 1)))))).aestronglyMeasurable
        (4 * (((k : ℝ) * C) ^ 2 * ((k : ℝ) * C * C))) ?_
      filter_upwards [hS_bdd k, hd_bdd k] with ω hSω hdω
      rw [Real.norm_eq_abs]; dsimp only [L]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_mul, abs_of_nonneg (sq_nonneg _)]
      have h_inn : |⟪S k ω, d k ω⟫_ℝ| ≤ ‖S k ω‖ * ‖d k ω‖ := by
        simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (S k ω) (d k ω)
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hSω 2)
        (h_inn.trans (mul_le_mul hSω hdω (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg k) hC_nn)))
        (abs_nonneg _) (by positivity)) (by norm_num)
    have hL_zero : ∫ ω, L ω ∂P = 0 := by
      have hU_sm : StronglyMeasurable[ℱ k] (fun ω ↦ ‖S k ω‖ ^ 2 • S k ω) :=
        ((hS_sm k).norm.pow 2).smul (hS_sm k)
      have hU_bdd : ∀ᵐ ω ∂P, ‖‖S k ω‖ ^ 2 • S k ω‖ ≤ ((k : ℝ) * C) ^ 3 :=
        (hS_bdd k).mono fun ω hω ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← pow_succ]
          exact pow_le_pow_left₀ (norm_nonneg _) hω 3
      have h0 := integral_inner_martingale_bool_step_zero (he_sm k) (he_bdd k) (he_ce k)
        (hβ_sm k) (ae_of_all _ (hβ_bdd k)) hU_sm hU_bdd
      rw [show L = fun ω ↦ 4 * ⟪‖S k ω‖ ^ 2 • S k ω, d k ω⟫_ℝ by
          ext ω; simp [L, real_inner_smul_left], integral_const_mul, h0, mul_zero]
    have h_rhs12 : Integrable (fun ω ↦ ‖S k ω‖ ^ 4 + 8 * C ^ 2 * ‖S k ω‖ ^ 2) P :=
      (hS_pow k 4).add ((hS_pow k 2).const_mul (8 * C ^ 2))
    have h_ae_ineq : (fun ω ↦ ‖S (k + 1) ω‖ ^ 4 - L ω) ≤ᵐ[P]
        fun ω ↦ ‖S k ω‖ ^ 4 + 8 * C ^ 2 * ‖S k ω‖ ^ 2 + 3 * C ^ 4 := by
      filter_upwards [hd_bdd k] with ω hdω
      have h_sq : ‖S (k + 1) ω‖ ^ 2 = ‖S k ω‖ ^ 2 + 2 * ⟪S k ω, d k ω⟫_ℝ + ‖d k ω‖ ^ 2 := by
        rw [show S (k + 1) ω = S k ω + d k ω by simp [S, Finset.sum_range_succ], norm_add_sq_real]
      have h_four : ‖S (k + 1) ω‖ ^ 4 - L ω = ‖S k ω‖ ^ 4 + 2 * ‖S k ω‖ ^ 2 * ‖d k ω‖ ^ 2 +
          4 * ⟪S k ω, d k ω⟫_ℝ ^ 2 + 4 * ‖d k ω‖ ^ 2 * ⟪S k ω, d k ω⟫_ℝ + ‖d k ω‖ ^ 4 := by
        rw [show ‖S (k + 1) ω‖ ^ 4 = (‖S (k + 1) ω‖ ^ 2) ^ 2 by ring, h_sq]; dsimp only [L]; ring
      have h_inn : |⟪S k ω, d k ω⟫_ℝ| ≤ ‖S k ω‖ * ‖d k ω‖ := by
        simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (S k ω) (d k ω)
      have hd2 : ‖d k ω‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdω 2
      have h1 : 2 * ‖S k ω‖ ^ 2 * ‖d k ω‖ ^ 2 ≤ 2 * C ^ 2 * ‖S k ω‖ ^ 2 := by
        nlinarith [sq_nonneg ‖S k ω‖]
      have h2 : 4 * ⟪S k ω, d k ω⟫_ℝ ^ 2 ≤ 4 * C ^ 2 * ‖S k ω‖ ^ 2 := by
        have h_sq' : ⟪S k ω, d k ω⟫_ℝ ^ 2 ≤ (‖S k ω‖ * ‖d k ω‖) ^ 2 := by
          simpa only [sq_abs] using sq_le_sq.mpr
            (by rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; exact h_inn)
        nlinarith [sq_nonneg ‖S k ω‖]
      have h3 : 4 * ‖d k ω‖ ^ 2 * ⟪S k ω, d k ω⟫_ℝ ≤ 2 * C ^ 2 * ‖S k ω‖ ^ 2 + 2 * C ^ 4 := by
        have h_le : ⟪S k ω, d k ω⟫_ℝ ≤ ‖S k ω‖ * C :=
          (le_abs_self _).trans (h_inn.trans (mul_le_mul_of_nonneg_left hdω (norm_nonneg _)))
        have h_amgm : 2 * (‖S k ω‖ * C) ≤ ‖S k ω‖ ^ 2 + C ^ 2 := by
          nlinarith [sq_nonneg (‖S k ω‖ - C)]
        nlinarith [sq_nonneg ‖d k ω‖, sq_nonneg C]
      linarith [pow_le_pow_left₀ (norm_nonneg _) hdω 4]
    have h_int_mono := integral_mono_ae ((hS_pow (k + 1) 4).sub hL_int)
      (h_rhs12.add (integrable_const (3 * C ^ 4))) h_ae_ineq
    change ∫ ω, (‖S (k + 1) ω‖ ^ 4 - L ω) ∂P ≤
        ∫ ω, ((‖S k ω‖ ^ 4 + 8 * C ^ 2 * ‖S k ω‖ ^ 2) + 3 * C ^ 4) ∂P at h_int_mono
    rw [integral_sub (hS_pow (k + 1) 4) hL_int, hL_zero, sub_zero,
      integral_add (f := fun ω ↦ ‖S k ω‖ ^ 4 + 8 * C ^ 2 * ‖S k ω‖ ^ 2)
        h_rhs12 (integrable_const _),
      integral_add (f := fun ω ↦ ‖S k ω‖ ^ 4) (hS_pow k 4) ((hS_pow k 2).const_mul (8 * C ^ 2)),
      integral_const_mul, integral_const] at h_int_mono
    simp only [smul_eq_mul, probReal_univ, one_mul] at h_int_mono
    have h_sq_k := h_sq k
    have h_step : ∫ ω, ‖S k ω‖ ^ 4 ∂P + 8 * C ^ 2 * ∫ ω, ‖S k ω‖ ^ 2 ∂P + 3 * C ^ 4 ≤
        (4 * (k : ℝ) ^ 2 + 11 * (k : ℝ) + 3) * C ^ 4 := by nlinarith [sq_nonneg C]
    have h_poly : 4 * (k : ℝ) ^ 2 + 11 * (k : ℝ) + 3 ≤
        4 * ((k : ℝ) + 1) ^ 2 + 3 * ((k : ℝ) + 1) := by
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    exact h_int_mono.trans (h_step.trans (by
      push_cast; exact mul_le_mul_of_nonneg_right h_poly (pow_nonneg hC_nn 4)))

/-- **Dimension- and horizon-free fourth-moment bound for adaptive weighted Bernoulli martingale
sums**: for an adaptive binary Bernoulli process `(j_s, Y_s)` with conditional probability `p` and
any strongly measurable feature map `α : J → EuclideanSpace ℝ ι` bounded by `‖α a‖ ≤ C_α`, the
normalized sum
`(Real.sqrt T)⁻¹ • ∑ s ∈ Finset.Icc 1 T, ((if Y s ω then 1 else 0) - p (j s ω)) • α (j s ω)`
has uniformly bounded fourth moment `≤ 7 * C_α ^ 4` for all `T ≥ 1`. -/
theorem integral_norm_pow_four_sum_weighted_bernoulli_le
    {Ω J ι : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace J] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : J → ℝ} {ℱ : Filtration ℕ m0}
    {j : ℕ → Ω → J} {Y : ℕ → Ω → Bool}
    (hproc : IsAdaptiveBernoulliProcess p ℱ P j Y)
    {α : J → EuclideanSpace ℝ ι} {C_α : ℝ}
    (hα_sm : StronglyMeasurable α) (hα_bdd : ∀ a, ‖α a‖ ≤ C_α) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, ‖(Real.sqrt (T : ℝ))⁻¹ • ∑ s ∈ Finset.Icc 1 T,
      ((if Y s ω then (1 : ℝ) else 0) - p (j s ω)) • α (j s ω)‖ ^ 4 ∂P ≤ 7 * C_α ^ 4 := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hC_nn : 0 ≤ C_α := (norm_nonneg (α (j 1 ω₀))).trans (hα_bdd (j 1 ω₀))
  let Z : ℕ → Ω → ℝ := fun s ω ↦ if Y s ω then 1 else 0
  let pHat : ℕ → Ω → ℝ := fun s ↦ P[Z s | ℱ (s - 1)]
  let eHat : ℕ → Ω → ℝ := fun s ω ↦ Z s ω - pHat s ω
  have heHat_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (eHat (k + 1)) := fun k ↦
    (stronglyMeasurable_bool_ind (hproc (k + 1) (Nat.succ_pos k)).2.1).sub
      (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k)))
  have heHat_bdd : ∀ k, ∀ᵐ ω ∂P, |eHat (k + 1) ω| ≤ 1 := fun k ↦
    ae_abs_sub_condExp_bool_le_one (ℱ.le k)
      ((hproc (k + 1) (Nat.succ_pos k)).2.1.mono (ℱ.le (k + 1)) le_rfl)
  have heHat_ce : ∀ k, P[eHat (k + 1) | ℱ k] =ᵐ[P] 0 := fun k ↦ by
    have hZ_int : Integrable (Z (k + 1)) P := Integrable.of_bound
      ((stronglyMeasurable_bool_ind (hproc (k + 1) (Nat.succ_pos k)).2.1).mono
        (ℱ.le (k + 1))).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        dsimp only [Z]; split_ifs <;> norm_num)
    filter_upwards [condExp_sub hZ_int integrable_condExp (ℱ k),
      condExp_condExp_of_le (μ := P) (f := Z (k + 1)) le_rfl (ℱ.le k)] with ω hsub hcc
    simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢
    change P[Z (k + 1) - P[Z (k + 1) | ℱ k] | ℱ k] ω = 0
    rw [hsub, hcc, sub_self]
  have h_pow4 := bernoulli_martingale_pow4_bound hC_nn heHat_sm heHat_bdd heHat_ce
    (fun k ↦ hα_sm.comp_measurable (hproc (k + 1) (Nat.succ_pos k)).1)
    (fun k ω ↦ hα_bdd (j (k + 1) ω)) T
  let S : Ω → EuclideanSpace ℝ ι := fun ω ↦ ∑ k ∈ Finset.range T, eHat (k + 1) ω • α (j (k + 1) ω)
  have hS_ae_eq : S =ᵐ[P] fun ω ↦
      ∑ s ∈ Finset.Icc 1 T, ((if Y s ω then (1 : ℝ) else 0) - p (j s ω)) • α (j s ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ s ∈ Finset.Icc 1 T, pHat s ω = p (j s ω) :=
      (ae_ball_iff (Finset.finite_toSet (Finset.Icc 1 T)).countable).mpr fun s hs ↦
        (hproc s (Finset.mem_Icc.mp hs).1).2.2
    refine hall.mono fun ω hω ↦ ?_
    change ∑ k ∈ Finset.range T, eHat (k + 1) ω • α (j (k + 1) ω) = _
    rw [← sum_Icc_one_eq_sum_range_succ (fun s ↦ eHat s ω • α (j s ω)) T]
    exact Finset.sum_congr rfl fun s hs ↦ by dsimp only [eHat]; rw [hω s hs]
  have h_norm4_ae :
      (fun ω ↦ ‖(Real.sqrt (T : ℝ))⁻¹ • ∑ s ∈ Finset.Icc 1 T,
        ((if Y s ω then (1 : ℝ) else 0) - p (j s ω)) • α (j s ω)‖ ^ 4) =ᵐ[P]
        fun ω ↦ ((Real.sqrt (T : ℝ))⁻¹) ^ 4 * ‖S ω‖ ^ 4 := by
    refine hS_ae_eq.mono fun ω hω ↦ ?_
    have hω' : ∑ s ∈ Finset.Icc 1 T,
        ((if Y s ω then (1 : ℝ) else 0) - p (j s ω)) • α (j s ω) = S ω := hω.symm
    dsimp only; rw [hω', norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow]
  rw [integral_congr_ae h_norm4_ae, integral_const_mul]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have h_inv_sqrt4 : ((Real.sqrt (T : ℝ))⁻¹) ^ 4 = (T : ℝ)⁻¹ ^ 2 := by
    rw [inv_pow, inv_pow]; congr 1
    calc Real.sqrt (T : ℝ) ^ 4 = (Real.sqrt (T : ℝ) ^ 2) ^ 2 := by ring
      _ = (T : ℝ) ^ 2 := by rw [Real.sq_sqrt hT_pos.le]
  have h_num_le : (4 * (T : ℝ) ^ 2 + 3 * (T : ℝ)) * C_α ^ 4 ≤ 7 * (T : ℝ) ^ 2 * C_α ^ 4 :=
    mul_le_mul_of_nonneg_right
      (by linarith [le_self_pow₀ hT_ge1 (by norm_num : (2 : ℕ) ≠ 0)]) (pow_nonneg hC_nn 4)
  calc ((Real.sqrt (T : ℝ))⁻¹) ^ 4 * ∫ ω, ‖S ω‖ ^ 4 ∂P
      ≤ (T : ℝ)⁻¹ ^ 2 * ((4 * (T : ℝ) ^ 2 + 3 * (T : ℝ)) * C_α ^ 4) := by
        rw [h_inv_sqrt4]; exact mul_le_mul_of_nonneg_left h_pow4 (sq_nonneg _)
    _ ≤ (T : ℝ)⁻¹ ^ 2 * (7 * (T : ℝ) ^ 2 * C_α ^ 4) :=
        mul_le_mul_of_nonneg_left h_num_le (sq_nonneg _)
    _ = 7 * C_α ^ 4 := by field_simp [hT_pos.ne']

end AdaptiveBernoulliAndFourthMoment

/-! ### Non-Vacuity Witness on `ℕ → ℝ` -/

section Witnesses

private lemma integral_Icc_zero_one_threshold (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) :
    ∫ u in Set.Icc (0 : ℝ) 1, f (if u ≤ q then (1 : ℝ) else 0) ∂volume =
      q * f 1 + (1 - q) * f 0 := by
  have hf1_int : IntegrableOn (fun u : ℝ ↦ f (if u ≤ q then (1 : ℝ) else 0)) (Set.Icc 0 q)
      volume :=
    IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      ((hf.comp (measurable_const.ite measurableSet_Iic measurable_const)).aestronglyMeasurable)
      B (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hB _)
  have hf2_int : IntegrableOn (fun u : ℝ ↦ f (if u ≤ q then (1 : ℝ) else 0)) (Set.Ioc q 1)
      volume :=
    IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      ((hf.comp (measurable_const.ite measurableSet_Iic measurable_const)).aestronglyMeasurable)
      B (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hB _)
  rw [← Set.Icc_union_Ioc_eq_Icc hq.1 hq.2,
    setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
      (Set.mem_Icc.mp h1).2.not_gt (Set.mem_Ioc.mp h2).1) measurableSet_Ioc hf1_int hf2_int]
  have h1 : ∫ u in Set.Icc (0 : ℝ) q, f (if u ≤ q then (1 : ℝ) else 0) ∂volume = q * f 1 := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ f 1) (fun u hu ↦ by simp [hu.2]),
      setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hq.1, smul_eq_mul]
  have h2 : ∫ u in Set.Ioc q 1, f (if u ≤ q then (1 : ℝ) else 0) ∂volume = (1 - q) * f 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ f 0)
        (fun u hu ↦ by simp [not_le.mpr hu.1]),
      setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2), smul_eq_mul]
  rw [h1, h2]

/-- **Active `[Nontrivial]` non-vacuity witness** on `ℕ → ℝ` equipped with the infinite-product
uniform measure `Measure.infinitePi (fun _ ↦ volume.restrict (Set.Icc (0 : ℝ) 1))`: constructs a
non-constant `Real.sigmoid`-parameterized adaptive Bernoulli selection process `(j_s, Y_s)`
verifying `Papers.«arxiv-2608.00201».IsAdaptiveBernoulliProcess`,
`Papers.«arxiv-2608.00201».ae_tendsto_inv_mul_sum_Icc_sub_condExp_zero_of_unif_rpow_moment`, and
`Papers.«arxiv-2608.00201».integral_norm_pow_four_sum_weighted_bernoulli_le`. -/
theorem exists_nontrivial_adaptiveBernoulli_martingaleLLN_witness :
    Nontrivial (ℕ → ℝ) ∧
      ∃ (P : Measure (ℕ → ℝ)) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
        (p : ℕ → ℝ) (j : ℕ → (ℕ → ℝ) → ℕ) (Y : ℕ → (ℕ → ℝ) → Bool) (μ : ℕ → Measure ℝ),
        IsProbabilityMeasure P ∧
        (∀ a, p a = Real.sigmoid (if a = 1 then 0 else 1)) ∧
        (∃ ω₁ ω₂ : ℕ → ℝ, j 2 ω₁ ≠ j 2 ω₂) ∧
        IsAdaptiveBernoulliProcess p ℱ P j Y ∧
        (∀ a, IsProbabilityMeasure (μ a)) ∧
        (∀ᵐ ω ∂P, Tendsto (fun r : ℕ ↦ (r : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 r,
          ((if Y i ω then (1 : ℝ) else 0) -
            P[fun ω' ↦ if Y i ω' then (1 : ℝ) else 0 | ℱ (i - 1)] ω)) atTop (𝓝 0)) ∧
        (∀ T : ℕ, 1 ≤ T → ∀ (α : ℕ → EuclideanSpace ℝ (Fin 2)) (C_α : ℝ),
          (∀ a, ‖α a‖ ≤ C_α) →
          ∫ ω, ‖(Real.sqrt (T : ℝ))⁻¹ • ∑ s ∈ Finset.Icc 1 T,
            ((if Y s ω then (1 : ℝ) else 0) - p (j s ω)) • α (j s ω)‖ ^ 4 ∂P ≤
              7 * C_α ^ 4) := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let U : ℕ → (ℕ → ℝ) → ℝ := fun s ω ↦ ω s
  have hU_sm : ∀ s, StronglyMeasurable (U s) := fun s ↦ (measurable_pi_apply s).stronglyMeasurable
  have hU_ind : iIndepFun U P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ x ↦ x) fun _ ↦ measurable_id
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) := Filtration.natural U hU_sm
  have hU_meas_le : ∀ {k n : ℕ}, k ≤ n → Measurable[ℱ n] (U k) := fun {k n} hkn ↦ by
    change Measurable[⨆ i ≤ n, MeasurableSpace.comap (U i) inferInstance] (U k)
    exact (comap_measurable (U k)).mono
      (le_iSup₂ (f := fun i (_ : i ≤ n) ↦ MeasurableSpace.comap (U i) inferInstance) k hkn) le_rfl
  let j : ℕ → (ℕ → ℝ) → ℕ := fun s ω ↦ if s ≤ 1 then 1 else if ω (s - 1) ≤ 1 / 2 then 1 else 2
  have hj_meas : ∀ s, 1 ≤ s → Measurable[ℱ (s - 1)] (j s) := fun s hs ↦ by
    dsimp only [j]
    split_ifs
    · exact measurable_const
    · let _ : MeasurableSpace (ℕ → ℝ) := ℱ (s - 1)
      exact measurable_const.ite (measurableSet_le (hU_meas_le le_rfl) measurable_const)
        measurable_const
  let p : ℕ → ℝ := fun a ↦ Real.sigmoid (if a = 1 then 0 else 1)
  have hp_mem : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1 := fun a ↦
    ⟨(Real.sigmoid_pos _).le, (Real.sigmoid_lt_one _).le⟩
  let Y : ℕ → (ℕ → ℝ) → Bool := fun s ω ↦ decide (ω s ≤ p (j s ω))
  have hY_meas : ∀ s, 1 ≤ s → Measurable[ℱ s] (Y s) := fun s hs ↦ by
    let _ : MeasurableSpace (ℕ → ℝ) := ℱ s
    have hj_s : Measurable[ℱ s] (j s) := (hj_meas s hs).mono (ℱ.mono (Nat.sub_le s 1)) le_rfl
    have hS : MeasurableSet[ℱ s] {ω | U s ω ≤ p (j s ω)} :=
      measurableSet_le (hU_meas_le le_rfl) ((measurable_of_countable p).comp hj_s)
    have hY_eq : Y s = fun ω ↦ if ω ∈ {ω | U s ω ≤ p (j s ω)} then true else false := by
      ext ω; simp [Y, U]
    rw [hY_eq]
    exact measurable_const.ite hS measurable_const
  let μ : ℕ → Measure ℝ := fun a ↦ bernoulliMeasure (1 : ℝ) 0 ⟨p a, hp_mem a⟩
  let Yreal : ℕ → (ℕ → ℝ) → ℝ := fun s ω ↦ if Y s ω then 1 else 0
  have hYreal_sm : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (Yreal s) := fun s hs ↦
    stronglyMeasurable_bool_ind (hY_meas s hs)
  have h_law : ∀ s, 1 ≤ s → ∀ f : ℝ → ℝ, Measurable f → (∃ B, ∀ y, |f y| ≤ B) →
      P[fun ω ↦ f (Yreal s ω) | ℱ (s - 1)] =ᵐ[P] fun ω ↦ ∫ y, f y ∂(μ (j s ω)) := by
    intro s hs f hf ⟨B, hB⟩
    have h_ae_a : ∀ a : ℕ, ∀ᵐ ω ∂P, j s ω = a →
        P[fun ω' ↦ f (Yreal s ω') | ℱ (s - 1)] ω = ∫ y, f y ∂(μ (j s ω)) := fun a ↦ by
      let A : Set (ℕ → ℝ) := {ω | j s ω = a}
      have hA_meas : MeasurableSet[ℱ (s - 1)] A := hj_meas s hs (measurableSet_singleton a)
      let φa : (ℕ → ℝ) → ℝ := fun ω ↦ f (if U s ω ≤ p a then 1 else 0)
      have hφa_comap : StronglyMeasurable[MeasurableSpace.comap (U s) inferInstance] φa := by
        let _ : MeasurableSpace (ℕ → ℝ) := MeasurableSpace.comap (U s) inferInstance
        exact (hf.comp (measurable_const.ite (measurableSet_le (comap_measurable (U s))
          measurable_const) measurable_const)).stronglyMeasurable
      have hφa_int : Integrable φa P := Integrable.of_bound
        (hφa_comap.mono (hU_sm s).measurable.comap_le).aestronglyMeasurable B
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hB _)
      have hYf_int : Integrable (fun ω ↦ f (Yreal s ω)) P := by
        have hsm := (hf.comp (hYreal_sm s hs).measurable).stronglyMeasurable.mono (ℱ.le s)
        exact Integrable.of_bound hsm.aestronglyMeasurable B
          (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hB _)
      have h_ind_eq : A.indicator (fun ω ↦ f (Yreal s ω)) = A.indicator φa := by
        ext ω; by_cases hω : ω ∈ A
        · have hja : j s ω = a := hω; simp [hω, Yreal, Y, U, φa, hja]
        · simp [hω]
      have h1 := condExp_indicator hYf_int hA_meas
      have h2 := condExp_indicator hφa_int hA_meas
      have hind : Indep (MeasurableSpace.comap (U s) inferInstance) (ℱ (s - 1)) P := by
        have h_ind := indep_iSup_of_disjoint (fun k ↦ (hU_sm k).measurable.comap_le) hU_ind
          (S := ({s} : Set ℕ)) (T := {k | k ≤ s - 1})
          (Set.disjoint_singleton_left.mpr (by change ¬ (s ≤ s - 1); omega))
        rwa [_root_.iSup_singleton] at h_ind
      have h3 := condExp_indep_eq (hU_sm s).measurable.comap_le (ℱ.le (s - 1)) hφa_comap hind
      have h_int_eq : ∫ ω, φa ω ∂P = ∫ y, f y ∂(μ a) := by
        have h_eq1 : ∫ ω, φa ω ∂P = ∫ u, f (if u ≤ p a then (1 : ℝ) else 0) ∂ν := by
          rw [← Measure.infinitePi_map_eval (fun _ ↦ ν) s]
          exact (integral_map (measurable_pi_apply s).aemeasurable
            ((hf.comp (measurable_const.ite measurableSet_Iic
              measurable_const)).aestronglyMeasurable)).symm
        rw [h_eq1, integral_Icc_zero_one_threshold (p a) (hp_mem a) hf hB]
        simp only [μ, integral_bernoulliMeasure, smul_eq_mul]
      rw [h_ind_eq] at h1
      filter_upwards [h1, h2, h3] with ω h1ω h2ω h3ω hja
      have hce_eq : (A.indicator P[fun ω' ↦ f (Yreal s ω') | ℱ (s - 1)]) ω =
          (A.indicator P[φa | ℱ (s - 1)]) ω := by rw [← h1ω, ← h2ω]
      have hωA : ω ∈ A := hja
      simp only [Set.indicator_of_mem hωA] at hce_eq
      rw [hce_eq, h3ω, h_int_eq, hja]
    exact ae_all_iff.mpr h_ae_a |>.mono fun ω hω ↦ hω (j s ω) rfl
  have hproc : IsAdaptiveBernoulliProcess p ℱ P j Y := fun s hs ↦ by
    refine ⟨hj_meas s hs, hY_meas s hs, ?_⟩
    let clamp : ℝ → ℝ := fun y ↦ max (min y 1) 0
    have hclamp_meas : Measurable clamp := (measurable_id.min measurable_const).max measurable_const
    have hclamp_bdd : ∃ B, ∀ y, |clamp y| ≤ B := ⟨1, fun y ↦ by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (min_le_right _ _) zero_le_one⟩
    refine (condExp_congr_ae (ae_of_all _ fun ω ↦ ?_)).symm.trans
      ((h_law s hs clamp hclamp_meas hclamp_bdd).trans (ae_of_all _ fun ω ↦ ?_))
    · dsimp only [Yreal, clamp]; split_ifs <;> norm_num
    · simp only [μ, integral_bernoulliMeasure, smul_eq_mul, clamp]; norm_num
  have hμ_int : ∀ a, Integrable (fun y : ℝ ↦ |y| ^ (2 + (1 : ℝ))) (μ a) := fun _ ↦
    integrable_bernoulliMeasure _ _ _ _
  have hμ_bdd : ∀ a, ∫ y : ℝ, |y| ^ (2 + (1 : ℝ)) ∂(μ a) ≤ 1 := fun a ↦ by
    simp only [μ, integral_bernoulliMeasure, smul_eq_mul]; norm_num
    exact (Real.sigmoid_lt_one _).le
  have h_lln := ae_tendsto_inv_mul_sum_Icc_sub_condExp_zero_of_unif_rpow_moment
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    hYreal_sm hj_meas (fun _ ↦ inferInstance) hμ_int hμ_bdd h_law
  refine ⟨inferInstance, P, ℱ, p, j, Y, μ, inferInstance, fun _ ↦ rfl,
    ⟨fun _ ↦ 0, fun _ ↦ 1, by simp [j]; norm_num⟩, hproc, fun _ ↦ inferInstance, h_lln,
    fun T hT α C_α hα ↦ integral_norm_pow_four_sum_weighted_bernoulli_le hproc
      StronglyMeasurable.of_discrete hα hT⟩

end Witnesses

end Papers.arxiv_2608_00201
