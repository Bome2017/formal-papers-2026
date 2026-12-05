module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "On Same-Sample and Independent-Sample Stochastic Extragradient
for Monotone Variational Inequalities", arXiv:2608.06182 (v1),
https://arxiv.org/abs/2608.06182v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2608_06182.Setup

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Papers.arxiv_2608_06182.SequenceLemma

/-!
# Shared Deterministic, Gap, Rate, and Stopped-Martingale Helpers for Unbounded High-Prob SEG

This internal helper module factors the shared deterministic projection, restricted-ball-gap,
polynomial-rate, conditional-expectation, and stopped martingale-difference upper bounds used by
both the independent-sample (`I-SEG`) and same-sample (`S-SEG`) unbounded-domain high-probability
convergence analyses.

## Main declarations

* `Papers.arxiv_2608_06182.inner_nonneg_of_isMintyVIPSol`,
  `Papers.arxiv_2608_06182.norm_hilbertProjection_sub_of_mem`,
  `Papers.arxiv_2608_06182.young_inner_le`: Minty inner-product positivity, nonexpansiveness
  of Hilbert projections, and weighted Young's inequality.
* `Papers.arxiv_2608_06182.stronglyMeasurable_comp_continuousOn`,
  `Papers.arxiv_2608_06182.integrable_inner_of_integrable_norm_sq`,
  `Papers.arxiv_2608_06182.memLp_two_sample_of_memLp_sub`,
  `Papers.arxiv_2608_06182.condExp_tower_const_le`,
  `Papers.arxiv_2608_06182.setIntegral_le_const_of_condExp_le`: shared measurability,
  integrability, $L^2$ sample membership, and conditional-expectation comparison lemmas.
* `Papers.arxiv_2608_06182.bddAbove_ballGap_of_isLipschitzOn`,
  `Papers.arxiv_2608_06182.ballGap_nonneg_of_mem`,
  `Papers.arxiv_2608_06182.continuous_ballGap_of_isLipschitzOn`,
  `Papers.arxiv_2608_06182.integrable_ballGap_ergodicAvg`: boundedness, nonnegativity,
  continuity, and Bochner integrability of the restricted ball-gap at ergodic averages.
* `Papers.arxiv_2608_06182.inv_step_telescope_sum_le`,
  `Papers.arxiv_2608_06182.poly_rate_bound_of_sum_and_sqrt`,
  `Papers.arxiv_2608_06182.stopped_martingale_upper_integral_le`,
  `Papers.arxiv_2608_06182.condExp_ergodic_decomp_le`,
  `Papers.arxiv_2608_06182.poly_step_properties`: telescoping distance sum, polynomial
  step-size properties and rate estimate, $L^1$ stopped martingale-difference sum bound, and
  conditional expectation decomposition helper.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2608_06182

section SharedHelpers

/-- Minty VIP solutions satisfy `0 ≤ inner ℝ (F y) (y - xStar)` for all `y ∈ X` when `F` is
monotone and continuous on a convex set `X`. -/
lemma inner_nonneg_of_isMintyVIPSol {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} (hconv : Convex ℝ X) {F : E → E}
    (hmono : GameTheory.IsMonotoneOperatorOn X F) (hcont : ContinuousOn F X)
    {xStar y : E} (hxStar : IsMintyVIPSol X F xStar) (hy : y ∈ X) :
    0 ≤ inner ℝ (F y) (y - xStar) := by
  have hvi := (isMintyVIPSol_iff_isVariationalInequalitySol hconv hmono hcont).mp hxStar
  have h1 := hvi.inner_nonneg hy
  have h2 := GameTheory.isMonotoneOperatorOn_iff.mp hmono y hy xStar hxStar.mem
  rw [inner_sub_left] at h2
  linarith

/-- Nonexpansiveness of the Hilbert projection onto `X` centered at any point `z ∈ X`. -/
lemma norm_hilbertProjection_sub_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (w : E) {z : E} (hz : z ∈ X) :
    ‖GameTheory.hilbertProjection X hne hcomp hconv w - z‖ ≤ ‖w - z‖ := by
  have h := (GameTheory.lipschitzWith_one_hilbertProjection X hne hcomp hconv).dist_le_mul w z
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm,
    GameTheory.hilbertProjection_eq_self hne hcomp hconv hz] using h

/-- Composition with a continuous-on map `F` preserves strong measurability for maps taking
values in `X`. -/
lemma stronglyMeasurable_comp_continuousOn {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type*} {m : MeasurableSpace Ω} {X : Set E} {F : E → E} (hcont : ContinuousOn F X)
    {g : Ω → E} (hg_meas : StronglyMeasurable[m] g) (hg_mem : ∀ ω, g ω ∈ X) :
    StronglyMeasurable[m] (fun ω ↦ F (g ω)) := by
  let g' : Ω → ↥X := fun ω ↦ ⟨g ω, hg_mem ω⟩
  have hg'_meas : Measurable[m] g' := hg_meas.measurable.subtype_mk
  exact ((continuousOn_iff_continuous_domRestrict.mp hcont).measurable.comp
    hg'_meas).stronglyMeasurable

/-- Integrability of the inner product of two processes with integrable squared norms. -/
lemma integrable_inner_of_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → E} (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) (hg_sq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ inner ℝ (f ω) (g ω)) μ := by
  refine ((hf_sq.add hg_sq).const_mul (1 / 2 : ℝ)).mono' (hf_meas.inner hg_meas)
    (ae_of_all _ fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have hin : |inner ℝ (f ω) (g ω)| ≤ ‖f ω‖ * ‖g ω‖ := abs_real_inner_le_norm _ _
  nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]

/-- Square-integrability of stochastic sample evaluations `F_samp (idx k ω) (z k ω)` from
`L^2` membership of `z k - xStar`, `L`-Lipschitzness of `F`, and integrable variance. -/
lemma memLp_two_sample_of_memLp_sub {E Ω ι : Type*} [NormedAddCommGroup E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Set E} {F : E → E} {F_samp : ι → E → E} {L : ℝ} (hlip : IsLipschitzOn X L F)
    {z : ℕ → Ω → E} {idx : ℕ → Ω → ι} {xStar : E} (hxStar : xStar ∈ X)
    {k : ℕ} (hz_k_mem : ∀ ω, z k ω ∈ X) (hz_L2 : MemLp (fun ω ↦ z k ω - xStar) 2 μ)
    (hsamp_int : Integrable (fun ω ↦ F_samp (idx k ω) (z k ω)) μ)
    (hvar_sq : Integrable (fun ω ↦ ‖F (z k ω) - F_samp (idx k ω) (z k ω)‖ ^ 2) μ) :
    MemLp (fun ω ↦ F_samp (idx k ω) (z k ω)) 2 μ := by
  have hL_pos : 0 < L := hlip.pos
  have hmeas := hsamp_int.aestronglyMeasurable
  have hz_sq_int := hz_L2.integrable_norm_pow (by norm_num)
  have hdom : Integrable (fun ω ↦ 4 * L ^ 2 * ‖z k ω - xStar‖ ^ 2 + 4 * ‖F xStar‖ ^ 2 +
      2 * ‖F (z k ω) - F_samp (idx k ω) (z k ω)‖ ^ 2) μ :=
    ((hz_sq_int.const_mul (4 * L ^ 2)).add (integrable_const _)).add (hvar_sq.const_mul 2)
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr
    (hdom.mono' (hmeas.norm.pow 2) (ae_of_all _ fun ω ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hF1 : ‖F (z k ω)‖ ≤ L * ‖z k ω - xStar‖ + ‖F xStar‖ :=
    (norm_le_norm_sub_add _ _).trans (by gcongr; exact hlip.norm_sub_le (hz_k_mem ω) hxStar)
  have hF_sq : ‖F (z k ω)‖ ^ 2 ≤ 2 * L ^ 2 * ‖z k ω - xStar‖ ^ 2 + 2 * ‖F xStar‖ ^ 2 := by
    nlinarith [norm_nonneg (F (z k ω)), sq_nonneg (L * ‖z k ω - xStar‖ - ‖F xStar‖)]
  have htri : ‖F_samp (idx k ω) (z k ω)‖ ≤
      ‖F (z k ω)‖ + ‖F (z k ω) - F_samp (idx k ω) (z k ω)‖ := by
    conv_lhs =>
      rw [show F_samp (idx k ω) (z k ω) =
        F (z k ω) - (F (z k ω) - F_samp (idx k ω) (z k ω)) by abel]
    exact norm_sub_le _ _
  nlinarith [norm_nonneg (F_samp (idx k ω) (z k ω)),
    sq_nonneg (‖F (z k ω)‖ - ‖F (z k ω) - F_samp (idx k ω) (z k ω)‖)]

/-- Weighted Young's inequality for inner products in a real inner product space. -/
lemma young_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (a b : E) :
    inner ℝ a b ≤ (c / 2) * ‖a‖ ^ 2 + (1 / (2 * c)) * ‖b‖ ^ 2 := by
  have hin : inner ℝ a b ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
  have hsq : 0 ≤ (c * ‖a‖ - ‖b‖) ^ 2 := sq_nonneg _
  have hmul : 2 * c * inner ℝ a b ≤ c ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ 2 * c)
    linarith
  have h2c : 0 < 2 * c := by positivity
  calc inner ℝ a b
      = (2 * c * inner ℝ a b) / (2 * c) := by field_simp [h2c.ne']
    _ ≤ (c ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2) / (2 * c) := div_le_div_of_nonneg_right hmul h2c.le
    _ = (c / 2) * ‖a‖ ^ 2 + (1 / (2 * c)) * ‖b‖ ^ 2 := by field_simp [hc.ne']

/-- Tower monotonicity pushing a constant upper bound from `m₂` down to `m₁ ≤ m₂`. -/
lemma condExp_tower_const_le {Ω : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (h12 : m₁ ≤ m₂) (h2 : m₂ ≤ mΩ)
    {V : Ω → ℝ} {B : ℝ} (hle : μ[V | m₂] ≤ᵐ[μ] fun _ ↦ B) :
    μ[V | m₁] ≤ᵐ[μ] fun _ ↦ B := by
  have htower : μ[μ[V | m₂] | m₁] =ᵐ[μ] μ[V | m₁] := condExp_condExp_of_le h12 h2
  have hm : μ[μ[V | m₂] | m₁] ≤ᵐ[μ] μ[(fun _ : Ω ↦ B) | m₁] :=
    condExp_mono integrable_condExp (integrable_const B) hle
  rw [condExp_const (h12.trans h2) B] at hm
  exact htower.symm.trans_le hm

/-- Set-integral bound on an `m`-measurable event `A` from a conditional expectation bound
`μ[f | m] ≤ᵐ[μ] g` and a pointwise bound `g ≤ C` on `A`. -/
lemma setIntegral_le_const_of_condExp_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {A : Set Ω}
    (hA : MeasurableSet[m] A) {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hce : μ[f | m] ≤ᵐ[μ] g) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ ω ∈ A, g ω ≤ C) :
    ∫ ω in A, f ω ∂μ ≤ C := by
  have h1 : ∫ ω in A, f ω ∂μ = ∫ ω in A, μ[f | m] ω ∂μ :=
    (setIntegral_condExp hm hf hA).symm
  have h2 : ∫ ω in A, μ[f | m] ω ∂μ ≤ ∫ ω in A, g ω ∂μ :=
    setIntegral_mono_ae integrable_condExp.integrableOn hg.integrableOn hce
  have h3 : ∫ ω in A, g ω ∂μ ≤ ∫ _ in A, C ∂μ :=
    setIntegral_mono_on hg.integrableOn (integrable_const C).integrableOn (hm _ hA) hb
  have h4 : ∫ _ in A, C ∂μ ≤ C := by
    rw [setIntegral_const, smul_eq_mul]
    nlinarith [measureReal_le_one (μ := μ) (s := A)]
  exact h1.trans_le (h2.trans (h3.trans h4))

/-- Set-integral linear bound on an `m`-measurable event `A` from `μ[V | m] ≤ᵐ C1 * W + C2`. -/
lemma setIntegral_le_linear_of_condExp_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {A : Set Ω}
    (hA : MeasurableSet[m] A) {V W : Ω → ℝ} (hV : Integrable V μ) (hW : Integrable W μ)
    {C1 C2 : ℝ} (hC2 : 0 ≤ C2) (hce : μ[V | m] ≤ᵐ[μ] fun ω ↦ C1 * W ω + C2) :
    ∫ ω in A, V ω ∂μ ≤ C1 * ∫ ω in A, W ω ∂μ + C2 := by
  have h1 : ∫ ω in A, V ω ∂μ = ∫ ω in A, μ[V | m] ω ∂μ := (setIntegral_condExp hm hV hA).symm
  have h2 : ∫ ω in A, μ[V | m] ω ∂μ ≤ ∫ ω in A, (C1 * W ω + C2) ∂μ :=
    setIntegral_mono_ae integrable_condExp.integrableOn
      ((hW.const_mul C1).add (integrable_const C2)).integrableOn hce
  have h3 : ∫ ω in A, (C1 * W ω + C2) ∂μ = C1 * ∫ ω in A, W ω ∂μ + C2 * μ.real A := by
    rw [integral_add (f := fun ω ↦ C1 * W ω) (g := fun _ ↦ C2)
        (hW.const_mul C1).integrableOn (integrable_const C2).integrableOn,
      integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (μ.real A)]
  have h4 : C2 * μ.real A ≤ C2 := by nlinarith [measureReal_le_one (μ := μ) (s := A)]
  linarith

/-- Boundedness and explicit Lipschitz growth bound for `ballGap X F xStar R x`. -/
lemma bddAbove_ballGap_of_isLipschitzOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} {F : E → E} {L R : ℝ}
    (hlip : IsLipschitzOn X L F) {xStar : E} (hxStar : xStar ∈ X) (hR : 0 ≤ R) (x : E) :
    BddAbove ((fun u ↦ inner ℝ (F u) (x - u)) '' (X ∩ Metric.closedBall xStar R)) ∧
      ballGap X F xStar R x ≤ (L * R + ‖F xStar‖) * (‖x - xStar‖ + R) := by
  let S : Set E := X ∩ Metric.closedBall xStar R
  have hne_S : S.Nonempty := ⟨xStar, hxStar, Metric.mem_closedBall_self hR⟩
  have hL_pos : 0 < L := hlip.pos
  have hbound : ∀ u ∈ S,
      inner ℝ (F u) (x - u) ≤ (L * R + ‖F xStar‖) * (‖x - xStar‖ + R) := by
    intro u ⟨huX, huB⟩
    have hu_dist : ‖u - xStar‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using huB
    have hFu : ‖F u‖ ≤ L * R + ‖F xStar‖ := by
      calc ‖F u‖ ≤ ‖F u - F xStar‖ + ‖F xStar‖ := norm_le_norm_sub_add _ _
        _ ≤ L * ‖u - xStar‖ + ‖F xStar‖ := by gcongr; exact hlip.norm_sub_le huX hxStar
        _ ≤ L * R + ‖F xStar‖ := by gcongr
    have hxu : ‖x - u‖ ≤ ‖x - xStar‖ + R := by
      calc ‖x - u‖ ≤ ‖x - xStar‖ + ‖xStar - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖x - xStar‖ + ‖u - xStar‖ := by rw [norm_sub_rev xStar u]
        _ ≤ ‖x - xStar‖ + R := by gcongr
    exact (real_inner_le_norm _ _).trans (mul_le_mul hFu hxu (norm_nonneg _) (by positivity))
  have hbdd : BddAbove ((fun u ↦ inner ℝ (F u) (x - u)) '' S) :=
    ⟨_, by rintro _ ⟨u, hu, rfl⟩; exact hbound u hu⟩
  refine ⟨hbdd, ?_⟩
  rw [ballGap_def, restrictedGap_def]
  exact csSup_le (hne_S.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hbound u hu)

/-- Nonnegativity of `ballGap X F xStar R x` for `x ∈ X` when `xStar` is a Minty VIP solution. -/
lemma ballGap_nonneg_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} (hconv : Convex ℝ X) {F : E → E} {L R : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn X F) (hlip : IsLipschitzOn X L F)
    {xStar : E} (hxStar : IsMintyVIPSol X F xStar) (hR : 0 ≤ R) {x : E} (hx : x ∈ X) :
    0 ≤ ballGap X F xStar R x :=
  restrictedGap_nonneg_of_isVariationalInequalitySol hx
    ((isMintyVIPSol_iff_isVariationalInequalitySol hconv hmono hlip.continuousOn).mp hxStar)
    (Metric.mem_closedBall_self hR) (bddAbove_ballGap_of_isLipschitzOn hlip hxStar.mem hR x).1

/-- Global continuity of `ballGap X F xStar R` under `IsLipschitzOn X L F`. -/
lemma continuous_ballGap_of_isLipschitzOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} {F : E → E} {L R : ℝ}
    (hlip : IsLipschitzOn X L F) {xStar : E} (hxStar : xStar ∈ X) (hR : 0 ≤ R) :
    Continuous (fun x ↦ ballGap X F xStar R x) := by
  let M : ℝ := L * R + ‖F xStar‖
  have hL_pos : 0 < L := hlip.pos
  have hM_nn : 0 ≤ M := by positivity
  let S : Set E := X ∩ Metric.closedBall xStar R
  have hne_S : S.Nonempty := ⟨xStar, hxStar, Metric.mem_closedBall_self hR⟩
  have hdiff_le : ∀ x y : E,
      ballGap X F xStar R x ≤ ballGap X F xStar R y + M * ‖x - y‖ := by
    intro x y
    have hbdd_y := (bddAbove_ballGap_of_isLipschitzOn hlip hxStar hR y).1
    rw [ballGap_def, restrictedGap_def]
    refine csSup_le (hne_S.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu_norm : ‖u - xStar‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hu.2
    have hFu : ‖F u‖ ≤ M := by
      calc ‖F u‖ ≤ ‖F u - F xStar‖ + ‖F xStar‖ := norm_le_norm_sub_add _ _
        _ ≤ L * ‖u - xStar‖ + ‖F xStar‖ := by gcongr; exact hlip.norm_sub_le hu.1 hxStar
        _ ≤ M := by dsimp only [M]; gcongr
    have h1 : inner ℝ (F u) (x - u) = inner ℝ (F u) (y - u) + inner ℝ (F u) (x - y) := by
      rw [show x - u = (y - u) + (x - y) by abel, inner_add_right]
    have h2 : inner ℝ (F u) (y - u) ≤ ballGap X F xStar R y := inner_le_restrictedGap hu hbdd_y
    have h3 : inner ℝ (F u) (x - y) ≤ M * ‖x - y‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hFu (norm_nonneg _))
    linarith
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) fun x y ↦ ?_).continuous
  rw [Real.coe_toNNReal M hM_nn, Real.dist_eq, dist_eq_norm]
  have hsym := hdiff_le y x
  rw [norm_sub_rev y x] at hsym
  exact abs_le.mpr ⟨by linarith, by linarith [hdiff_le x y]⟩

/-- Integrability of the restricted ball gap evaluated at the ergodic average of `L^2`
processes in `X`. -/
lemma integrable_ballGap_ergodicAvg {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Set E} (hconv : Convex ℝ X) {F : E → E} {L R : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn X F) (hlip : IsLipschitzOn X L F)
    {xStar : E} (hxStar : IsMintyVIPSol X F xStar) (hR : 0 ≤ R)
    {xHat : ℕ → Ω → E} (hxHat_mem : ∀ k ω, xHat k ω ∈ X)
    (hxHat_meas : ∀ k, StronglyMeasurable (xHat k))
    (hxHat_L2 : ∀ k, MemLp (fun ω ↦ xHat k ω - xStar) 2 μ) (N : ℕ) :
    Integrable (fun ω ↦ ballGap X F xStar R (ergodicAvg (fun k ↦ xHat k ω) N)) μ := by
  let xBar : Ω → E := fun ω ↦ ergodicAvg (fun k ↦ xHat k ω) N
  have hxBar_sm : StronglyMeasurable xBar := by
    have heq : xBar = fun ω ↦ ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), xHat k ω := rfl
    rw [heq]
    exact (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ hxHat_meas k).const_smul _
  have hY_sm :=
    (continuous_ballGap_of_isLipschitzOn hlip hxStar.mem hR).comp_stronglyMeasurable hxBar_sm
  have hxBar_int : Integrable (fun ω ↦ xBar ω - xStar) μ := by
    have heq : (fun ω ↦ xBar ω - xStar) =
        fun ω ↦ ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), (xHat k ω - xStar) := by
      ext ω; have hpos : (0 : ℝ) < N + 1 := by positivity
      dsimp only [xBar]
      rw [ergodicAvg_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add, Nat.cast_one,
        inv_mul_cancel₀ hpos.ne', one_smul]
    rw [heq]
    exact (integrable_finsetSum _ fun k _ ↦ (hxHat_L2 k).integrable one_le_two).smul _
  have hL_pos : 0 < L := hlip.pos
  refine ((hxBar_int.norm.add (integrable_const R)).const_mul
    (L * R + ‖F xStar‖)).mono' hY_sm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hnn := ballGap_nonneg_of_mem hconv hmono hlip hxStar hR
    (ergodicAvg_mem_convex hconv (N := N) fun k _ ↦ hxHat_mem k ω)
  rw [Real.norm_of_nonneg hnn]
  exact (bddAbove_ballGap_of_isLipschitzOn hlip hxStar.mem hR (xBar ω)).2

/-- Telescoping upper bound for weighted squared-distance differences with nonincreasing positive
step sizes when `u` and all iterates `x k` lie in `Metric.closedBall xStar (D / 2)`. -/
lemma inv_step_telescope_sum_le {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {u xStar : E} {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_anti : Antitone γ)
    {D : ℝ} (hD : 0 ≤ D) (hu : u ∈ Metric.closedBall xStar (D / 2)) (N : ℕ)
    (hx : ∀ k ≤ N + 1, ‖x k - xStar‖ ≤ D / 2) :
    ∑ k ∈ Finset.range (N + 1), (1 / (2 * γ k)) * (‖u - x k‖ ^ 2 - ‖u - x (k + 1)‖ ^ 2) ≤
      D ^ 2 / (2 * γ (N + 1)) := by
  have hu_dist : ‖u - xStar‖ ≤ D / 2 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hu
  have hux : ∀ k ≤ N + 1, ‖u - x k‖ ^ 2 ≤ D ^ 2 := fun k hk ↦ by
    have h1 : ‖u - x k‖ ≤ D := by
      calc ‖u - x k‖ ≤ ‖u - xStar‖ + ‖xStar - x k‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖u - xStar‖ + ‖x k - xStar‖ := by rw [norm_sub_rev xStar (x k)]
        _ ≤ D / 2 + D / 2 := add_le_add hu_dist (hx k hk)
        _ = D := by ring
    nlinarith [norm_nonneg (u - x k)]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      (1 / (2 * γ k)) * (‖u - x k‖ ^ 2 - ‖u - x (k + 1)‖ ^ 2) ≤
        (‖u - x k‖ ^ 2 / (2 * γ k) - ‖u - x (k + 1)‖ ^ 2 / (2 * γ (k + 1))) +
          (1 / (2 * γ (k + 1)) - 1 / (2 * γ k)) * D ^ 2 := by
    intro k hk
    have hinv_le : 1 / (2 * γ k) ≤ 1 / (2 * γ (k + 1)) :=
      one_div_le_one_div_of_le (by linarith [hγ_pos (k + 1)])
        (by linarith [hγ_anti (Nat.le_succ k)])
    have hmul := mul_le_mul_of_nonneg_left (hux (k + 1) (Finset.mem_range.mp hk))
      (sub_nonneg.mpr hinv_le)
    have hid : (1 / (2 * γ k)) * (‖u - x k‖ ^ 2 - ‖u - x (k + 1)‖ ^ 2) =
        (‖u - x k‖ ^ 2 / (2 * γ k) - ‖u - x (k + 1)‖ ^ 2 / (2 * γ (k + 1))) +
          (1 / (2 * γ (k + 1)) - 1 / (2 * γ k)) * ‖u - x (k + 1)‖ ^ 2 := by ring
    linarith
  calc ∑ k ∈ Finset.range (N + 1), (1 / (2 * γ k)) * (‖u - x k‖ ^ 2 - ‖u - x (k + 1)‖ ^ 2)
      ≤ ∑ k ∈ Finset.range (N + 1),
          ((‖u - x k‖ ^ 2 / (2 * γ k) - ‖u - x (k + 1)‖ ^ 2 / (2 * γ (k + 1))) +
            (1 / (2 * γ (k + 1)) - 1 / (2 * γ k)) * D ^ 2) := Finset.sum_le_sum hterm
    _ = (‖u - x 0‖ ^ 2 / (2 * γ 0) - ‖u - x (N + 1)‖ ^ 2 / (2 * γ (N + 1))) +
          (1 / (2 * γ (N + 1)) - 1 / (2 * γ 0)) * D ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul,
            Finset.sum_range_sub' (fun k ↦ ‖u - x k‖ ^ 2 / (2 * γ k)) (N + 1),
            Finset.sum_range_sub (fun k ↦ 1 / (2 * γ k)) (N + 1)]
    _ ≤ D ^ 2 / (2 * γ 0) - 0 + (1 / (2 * γ (N + 1)) - 1 / (2 * γ 0)) * D ^ 2 := by
          have h0 : ‖u - x 0‖ ^ 2 / (2 * γ 0) ≤ D ^ 2 / (2 * γ 0) :=
            div_le_div_of_nonneg_right (hux 0 (Nat.zero_le (N + 1))) (by linarith [hγ_pos 0])
          have hN : 0 ≤ ‖u - x (N + 1)‖ ^ 2 / (2 * γ (N + 1)) :=
            div_nonneg (sq_nonneg _) (by positivity [hγ_pos (N + 1)])
          linarith
    _ = D ^ 2 / (2 * γ (N + 1)) := by ring

private lemma rpow_neg_alpha_sum_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℝ) ^ (-α)) ≤
      (1 - α)⁻¹ * ((N + 1 : ℝ) ^ (1 - α)) := by
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  have hstep : ∀ k : ℕ, (1 - α) * ((k + 1 : ℝ) ^ (-α)) ≤
      ((k + 1 : ℝ) ^ (1 - α)) - ((k : ℝ) ^ (1 - α)) := by
    intro k
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, Real.zero_rpow h1mα.ne', sub_zero,
        mul_one]
      linarith
    | succ m =>
      have ha_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - α))
          (Set.Icc (m + 1 : ℝ) (m + 2 : ℝ)) := fun x hx ↦
        (Real.continuousAt_rpow_const x (1 - α)
          (Or.inl (lt_of_lt_of_le ha_pos hx.1).ne')).continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ioo (m + 1 : ℝ) (m + 2 : ℝ),
          HasDerivAt (fun t : ℝ ↦ t ^ (1 - α)) ((1 - α) * x ^ (-α)) x := fun x hx ↦ by
        simpa [show (1 - α) - 1 = -α by ring] using
          Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl (lt_trans ha_pos hx.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - α))
        (fun x ↦ (1 - α) * x ^ (-α)) (by linarith : (m + 1 : ℝ) < m + 2) hcont hderiv
      rw [show (m + 2 : ℝ) - (m + 1 : ℝ) = 1 by ring, div_one] at hslope
      have hrpow_le :=
        Real.rpow_le_rpow_of_nonpos (lt_trans ha_pos hc.1) hc.2.le (by linarith : -α ≤ 0)
      have hmul := mul_le_mul_of_nonneg_left hrpow_le h1mα.le
      push_cast
      ring_nf at hmul hslope ⊢
      linarith
  have hsum : (1 - α) * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℝ) ^ (-α)) ≤
      (N + 1 : ℝ) ^ (1 - α) := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range (N + 1), (1 - α) * ((k + 1 : ℝ) ^ (-α))
        ≤ ∑ k ∈ Finset.range (N + 1), (((k + 1 : ℝ) ^ (1 - α)) - ((k : ℝ) ^ (1 - α))) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = (N + 1 : ℝ) ^ (1 - α) - (0 : ℝ) ^ (1 - α) := by
          simpa using Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ (1 - α)) (N + 1)
      _ = (N + 1 : ℝ) ^ (1 - α) := by rw [Real.zero_rpow h1mα.ne', sub_zero]
  exact (le_inv_mul_iff₀ h1mα).mpr hsum

/-- Explicit `C * N ^ (-(1 - α))` upper bound for polynomial step sizes `γ0 * (k + 1) ^ (-α)`
with `1 / 2 < α < 1`. -/
lemma poly_rate_bound_of_sum_and_sqrt (α γ0 K1 K2 K3 : ℝ)
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hγ0 : 0 < γ0)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      K1 / (2 * (N + 1 : ℝ) * (γ0 * (N + 2 : ℝ) ^ (-α))) +
        K2 / (N + 1 : ℝ) * ∑ k ∈ Finset.range (N + 1), (γ0 * (k + 1 : ℝ) ^ (-α)) +
        K3 * Real.sqrt (1 / (N + 1 : ℝ)) ≤
          C * (N : ℝ) ^ (-(1 - α)) := by
  have hα0 : 0 < α := by linarith
  have h1mα : 0 < 1 - α := sub_pos.mpr hα_hi
  let C : ℝ := K1 / (2 * γ0) * (3 : ℝ) ^ α + K2 * γ0 * (1 - α)⁻¹ + K3 + 1
  refine ⟨C, by positivity, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1_le : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp1_pos : (0 : ℝ) < N + 1 := by linarith
  have hNp1_ge : (N : ℝ) ≤ N + 1 := by linarith
  have hpow1 : (N + 2 : ℝ) ^ α / (N + 1 : ℝ) ≤ (3 : ℝ) ^ α * (N : ℝ) ^ (-(1 - α)) := by
    have hnum := Real.rpow_le_rpow (by positivity) (by linarith : (N + 2 : ℝ) ≤ 3 * N) hα0.le
    rw [Real.mul_rpow (by norm_num) hN_pos.le] at hnum
    refine (div_le_div₀ (by positivity) hnum hN_pos hNp1_ge).trans_eq ?_
    rw [mul_div_assoc, ← Real.rpow_sub_one hN_pos.ne']
    congr 2; ring
  have hterm1 : K1 / (2 * (N + 1 : ℝ) * (γ0 * (N + 2 : ℝ) ^ (-α))) ≤
      (K1 / (2 * γ0) * (3 : ℝ) ^ α) * (N : ℝ) ^ (-(1 - α)) := by
    have hEq : K1 / (2 * (N + 1 : ℝ) * (γ0 * (N + 2 : ℝ) ^ (-α))) =
        (K1 / (2 * γ0)) * ((N + 2 : ℝ) ^ α / (N + 1 : ℝ)) := by
      rw [Real.rpow_neg (by positivity)]
      field_simp [hNp1_pos.ne', hγ0.ne',
        (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < N + 2) α).ne']
    rw [hEq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow1 (by positivity)
  have hsum_le : ∑ k ∈ Finset.range (N + 1), (γ0 * (k + 1 : ℝ) ^ (-α)) ≤
      γ0 * ((1 - α)⁻¹ * (N + 1 : ℝ) ^ (1 - α)) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (rpow_neg_alpha_sum_le hα0 hα_hi N) hγ0.le
  have hpow2 : (N + 1 : ℝ) ^ (-α) ≤ (N : ℝ) ^ (-(1 - α)) :=
    (Real.rpow_le_rpow_of_nonpos hN_pos hNp1_ge (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hN1_le (by linarith))
  have hterm2 : K2 / (N + 1 : ℝ) * ∑ k ∈ Finset.range (N + 1), (γ0 * (k + 1 : ℝ) ^ (-α)) ≤
      (K2 * γ0 * (1 - α)⁻¹) * (N : ℝ) ^ (-(1 - α)) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le (div_nonneg hK2 hNp1_pos.le)
    have hEq : K2 / (N + 1 : ℝ) * (γ0 * ((1 - α)⁻¹ * (N + 1 : ℝ) ^ (1 - α))) =
        (K2 * γ0 * (1 - α)⁻¹) * (N + 1 : ℝ) ^ (-α) := by
      rw [Real.rpow_sub hNp1_pos, Real.rpow_one, Real.rpow_neg hNp1_pos.le]
      field_simp [hNp1_pos.ne']
    rw [hEq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity))
  have hpow3 : Real.sqrt (1 / (N + 1 : ℝ)) ≤ (N : ℝ) ^ (-(1 - α)) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg_one, ← Real.rpow_mul hNp1_pos.le]
    exact (Real.rpow_le_rpow_of_nonpos hN_pos hNp1_ge (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hN1_le (by linarith))
  have hterm3 : K3 * Real.sqrt (1 / (N + 1 : ℝ)) ≤ K3 * (N : ℝ) ^ (-(1 - α)) :=
    mul_le_mul_of_nonneg_left hpow3 hK3
  have hpow_pos : 0 ≤ (N : ℝ) ^ (-(1 - α)) := Real.rpow_nonneg hN_pos.le _
  dsimp only [C]
  linarith

/-- Integrability and $L^1$ square-root bound for the stopped martingale-difference error sum
`|∑ inner (ΔTilde k) (x k - xStar)| + (D / 2) * ‖∑ ΔTilde k‖`. -/
lemma stopped_martingale_upper_integral_le {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : Filtration ℕ mΩ} {x Δ : ℕ → Ω → E} {A_evt : ℕ → Set Ω} {xStar : E} {D M_Δ : ℝ}
    (hD : 0 ≤ D)
    (hx_meas : ∀ k, StronglyMeasurable[𝒢 k] (fun ω ↦ x k ω - xStar))
    (hA_meas : ∀ k, MeasurableSet[𝒢 k] (A_evt k))
    (hA_bound : ∀ k, ∀ ω ∈ A_evt k, ‖x k ω - xStar‖ ^ 2 ≤ D ^ 2 / 4)
    (hΔ_meas : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (Δ k))
    (hΔ_L2 : ∀ k, MemLp (Δ k) 2 μ)
    (hΔ_cond : ∀ k, μ[Δ k | 𝒢 k] =ᵐ[μ] 0)
    (hΔ_A_sq : ∀ k, ∫ ω in A_evt k, ‖Δ k ω‖ ^ 2 ∂μ ≤ M_Δ) (N : ℕ) :
    let ΔTilde := fun k ↦ (A_evt k).indicator (Δ k)
    let sTilde := fun k ω ↦ inner ℝ (ΔTilde k ω) (x k ω - xStar)
    let S_upper := fun ω ↦
      |∑ k ∈ Finset.range (N + 1), sTilde k ω| +
        (D / 2) * ‖∑ k ∈ Finset.range (N + 1), ΔTilde k ω‖
    Integrable S_upper μ ∧ ∫ ω, S_upper ω ∂μ ≤ D * Real.sqrt ((N + 1 : ℝ) * M_Δ) := by
  intro ΔTilde sTilde S_upper
  have hΔTilde_meas : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (ΔTilde k) := fun k ↦
    (hΔ_meas k).indicator (𝒢.mono k.le_succ _ (hA_meas k))
  have hΔTilde_L2 : ∀ k, MemLp (ΔTilde k) 2 μ := fun k ↦
    (hΔ_L2 k).norm.mono' ((hΔTilde_meas k).mono (𝒢.le (k + 1))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ A_evt k <;> simp [ΔTilde, hω])
  have hΔTilde_cond : ∀ k, μ[ΔTilde k | 𝒢 k] =ᵐ[μ] 0 := fun k ↦ by
    filter_upwards [condExp_indicator ((hΔ_L2 k).integrable one_le_two) (hA_meas k),
      hΔ_cond k] with ω hind h0
    by_cases hω : ω ∈ A_evt k
    · simp only [ΔTilde, hind, Set.indicator_of_mem hω, Pi.zero_apply] at h0 ⊢; exact h0
    · simp [ΔTilde, hind, hω]
  have hsTilde_meas : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (sTilde k) := fun k ↦
    (hΔTilde_meas k).inner ((hx_meas k).mono (𝒢.mono k.le_succ))
  have hsTilde_L2 : ∀ k, MemLp (sTilde k) 2 μ := fun k ↦ by
    refine ((hΔTilde_L2 k).norm.const_mul (D / 2)).mono'
      ((hsTilde_meas k).mono (𝒢.le (k + 1))).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ A_evt k
    · have hnorm_le : ‖x k ω - xStar‖ ≤ D / 2 := by
        nlinarith [hA_bound k ω hω, norm_nonneg (x k ω - xStar)]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _)).trans_eq (mul_comm _ _))
    · simp [sTilde, ΔTilde, hω]
  have hsTilde_cond : ∀ k, μ[sTilde k | 𝒢 k] =ᵐ[μ] 0 := fun k ↦ by
    have hs_eq : sTilde k = fun ω ↦ inner ℝ (x k ω - xStar) (ΔTilde k ω) := by
      ext ω; exact real_inner_comm (x k ω - xStar) (ΔTilde k ω)
    have hpull : μ[fun ω ↦ inner ℝ (x k ω - xStar) (ΔTilde k ω) | 𝒢 k] =ᵐ[μ]
        fun ω ↦ inner ℝ (x k ω - xStar) (μ[ΔTilde k | 𝒢 k] ω) :=
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (hx_meas k)
        (((hsTilde_L2 k).integrable one_le_two).congr (ae_of_all _ fun ω ↦
          real_inner_comm (x k ω - xStar) (ΔTilde k ω)))
        ((hΔTilde_L2 k).integrable one_le_two)
    rw [hs_eq]
    filter_upwards [hpull, hΔTilde_cond k] with ω hp h0
    simp only [Pi.zero_apply] at h0 ⊢; rw [hp, h0, inner_zero_right]
  have hS_int : Integrable S_upper μ :=
    (integrable_finsetSum _ fun k _ ↦ (hsTilde_L2 k).integrable one_le_two).abs.add
      ((integrable_finsetSum _ fun k _ ↦ (hΔTilde_L2 k).integrable one_le_two).norm.const_mul _)
  refine ⟨hS_int, ?_⟩
  have hΔTilde_sq : ∀ k, ∫ ω, ‖ΔTilde k ω‖ ^ 2 ∂μ ≤ M_Δ := fun k ↦ by
    have heq : (fun ω ↦ ‖ΔTilde k ω‖ ^ 2) = (A_evt k).indicator (fun ω ↦ ‖Δ k ω‖ ^ 2) := by
      ext ω; by_cases hω : ω ∈ A_evt k <;> simp [ΔTilde, hω]
    rw [heq, integral_indicator (𝒢.le k _ (hA_meas k))]
    exact hΔ_A_sq k
  have hsTilde_sq : ∀ k, ∫ ω, (sTilde k ω) ^ 2 ∂μ ≤ (D ^ 2 / 4) * M_Δ := fun k ↦ by
    have hint1 : Integrable (fun ω ↦ (sTilde k ω) ^ 2) μ :=
      ((hsTilde_L2 k).integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun ω ↦ by simp)
    have hint2 : Integrable (fun ω ↦ (D ^ 2 / 4) * ‖ΔTilde k ω‖ ^ 2) μ :=
      ((hΔTilde_L2 k).integrable_norm_pow (by norm_num)).const_mul _
    calc ∫ ω, (sTilde k ω) ^ 2 ∂μ ≤ ∫ ω, (D ^ 2 / 4) * ‖ΔTilde k ω‖ ^ 2 ∂μ := by
          refine integral_mono hint1 hint2 fun ω ↦ ?_
          by_cases hω : ω ∈ A_evt k
          · have h1 := abs_real_inner_le_norm (ΔTilde k ω) (x k ω - xStar)
            have h2 : (sTilde k ω) ^ 2 ≤ ‖ΔTilde k ω‖ ^ 2 * ‖x k ω - xStar‖ ^ 2 := by
              nlinarith [abs_nonneg (sTilde k ω), sq_abs (sTilde k ω)]
            nlinarith [hA_bound k ω hω, sq_nonneg ‖ΔTilde k ω‖]
          · simp [sTilde, ΔTilde, hω]
      _ = (D ^ 2 / 4) * ∫ ω, ‖ΔTilde k ω‖ ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ (D ^ 2 / 4) * M_Δ := mul_le_mul_of_nonneg_left (hΔTilde_sq k) (by positivity)
  have hL1_s := integral_abs_sum_martingaleDiff_le_sqrt hsTilde_meas hsTilde_L2 hsTilde_cond N
  have hL1_Δ := integral_norm_sum_martingaleDiff_le_sqrt hΔTilde_meas hΔTilde_L2 hΔTilde_cond N
  have hsum_s : ∑ k ∈ Finset.range (N + 1), ∫ ω, (sTilde k ω) ^ 2 ∂μ ≤
      (D ^ 2 / 4) * ((N + 1 : ℝ) * M_Δ) := by
    refine (Finset.sum_le_sum fun k _ ↦ hsTilde_sq k).trans_eq ?_
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hsum_Δ : ∑ k ∈ Finset.range (N + 1), ∫ ω, ‖ΔTilde k ω‖ ^ 2 ∂μ ≤ (N + 1 : ℝ) * M_Δ := by
    refine (Finset.sum_le_sum fun k _ ↦ hΔTilde_sq k).trans_eq ?_
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hI1 : ∫ ω, |∑ k ∈ Finset.range (N + 1), sTilde k ω| ∂μ ≤
      (D / 2) * Real.sqrt ((N + 1 : ℝ) * M_Δ) := by
    refine hL1_s.trans ((Real.sqrt_le_sqrt hsum_s).trans_eq ?_)
    rw [Real.sqrt_mul (by positivity), show D ^ 2 / 4 = (D / 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hI2 : ∫ ω, (D / 2) * ‖∑ k ∈ Finset.range (N + 1), ΔTilde k ω‖ ∂μ ≤
      (D / 2) * Real.sqrt ((N + 1 : ℝ) * M_Δ) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hL1_Δ.trans (Real.sqrt_le_sqrt hsum_Δ)) (by positivity)
  rw [integral_add (integrable_finsetSum _ fun k _ ↦ (hsTilde_L2 k).integrable one_le_two).abs
    ((integrable_finsetSum _ fun k _ ↦ (hΔTilde_L2 k).integrable one_le_two).norm.const_mul _)]
  linarith

/-- Conditional expectation bound on `E_δ` deduced from a pointwise decomposition
`Y ω ≤ (N + 1)⁻¹ * (D_δ ^ 2 / (2 * γ (N + 1)) + R_tilde ω + S_upper ω)` on `E_δ`. -/
lemma condExp_ergodic_decomp_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E_δ : Set Ω} (hE_meas : MeasurableSet E_δ) {δ : ℝ}
    (hδ1 : δ < 1) (hE_prob : 1 - δ ≤ μ.real E_δ) {Y R_tilde S_upper : Ω → ℝ}
    (hY_int : Integrable Y μ) (hR_int : Integrable R_tilde μ) (hS_int : Integrable S_upper μ)
    (hR_nn : ∀ ω, 0 ≤ R_tilde ω) (hS_nn : ∀ ω, 0 ≤ S_upper ω)
    {D_δ γN B_R B_S : ℝ} (hγN : 0 < γN) (N : ℕ)
    (hY_on_E : ∀ ω ∈ E_δ, Y ω ≤ ((N + 1 : ℝ)⁻¹) * (D_δ ^ 2 / (2 * γN) + R_tilde ω + S_upper ω))
    (hR_le : ∫ ω, R_tilde ω ∂μ ≤ B_R) (hS_le : ∫ ω, S_upper ω ∂μ ≤ B_S) :
    (μ.real E_δ)⁻¹ * ∫ ω in E_δ, Y ω ∂μ ≤
      D_δ ^ 2 / (2 * (N + 1 : ℝ) * γN) + (1 - δ)⁻¹ * (((N + 1 : ℝ)⁻¹) * (B_R + B_S)) := by
  have hE_pos : 0 < μ.real E_δ := by linarith
  have hinv_le : (μ.real E_δ)⁻¹ ≤ (1 - δ)⁻¹ := inv_anti₀ (by linarith) hE_prob
  have hNp1_pos : (0 : ℝ) < N + 1 := by positivity
  have hint_E_le : ∫ ω in E_δ, Y ω ∂μ ≤
      ((N + 1 : ℝ)⁻¹) * ((D_δ ^ 2 / (2 * γN)) * μ.real E_δ +
        ∫ ω, R_tilde ω ∂μ + ∫ ω, S_upper ω ∂μ) := by
    have h1 := setIntegral_mono_on hY_int.integrableOn
      ((((integrable_const _).add hR_int).add hS_int).const_mul _).integrableOn hE_meas hY_on_E
    have h2 : ∫ ω in E_δ, ((N + 1 : ℝ)⁻¹) *
        (D_δ ^ 2 / (2 * γN) + R_tilde ω + S_upper ω) ∂μ =
        ((N + 1 : ℝ)⁻¹) * ((D_δ ^ 2 / (2 * γN)) * μ.real E_δ +
          ∫ ω in E_δ, R_tilde ω ∂μ + ∫ ω in E_δ, S_upper ω ∂μ) := by
      have hconstR : Integrable (fun ω ↦ D_δ ^ 2 / (2 * γN) + R_tilde ω) μ :=
        (integrable_const (D_δ ^ 2 / (2 * γN))).add hR_int
      rw [integral_const_mul,
        integral_add (f := fun ω ↦ D_δ ^ 2 / (2 * γN) + R_tilde ω) (g := S_upper)
          hconstR.integrableOn hS_int.integrableOn,
        integral_add (f := fun _ ↦ D_δ ^ 2 / (2 * γN)) (g := R_tilde)
          (integrable_const _).integrableOn hR_int.integrableOn,
        setIntegral_const, smul_eq_mul, mul_comm (μ.real E_δ)]
    have h3 := setIntegral_le_integral hR_int (ae_of_all _ hR_nn) (s := E_δ)
    have h4 := setIntegral_le_integral hS_int (ae_of_all _ hS_nn) (s := E_δ)
    refine (h1.trans_eq h2).trans ?_; gcongr
  have hmul := mul_le_mul_of_nonneg_left hint_E_le (inv_nonneg.mpr hE_pos.le)
  have hEq : (μ.real E_δ)⁻¹ * (((N + 1 : ℝ)⁻¹) *
      ((D_δ ^ 2 / (2 * γN)) * μ.real E_δ + ∫ ω, R_tilde ω ∂μ + ∫ ω, S_upper ω ∂μ)) =
      D_δ ^ 2 / (2 * (N + 1 : ℝ) * γN) +
        (μ.real E_δ)⁻¹ * (((N + 1 : ℝ)⁻¹) * (∫ ω, R_tilde ω ∂μ + ∫ ω, S_upper ω ∂μ)) := by
    field_simp [hE_pos.ne', hNp1_pos.ne', hγN.ne']; ring
  rw [hEq] at hmul
  have hR_int_nn := integral_nonneg_of_ae (ae_of_all μ hR_nn)
  have hS_int_nn := integral_nonneg_of_ae (ae_of_all μ hS_nn)
  have h2 := mul_le_mul_of_nonneg_right hinv_le
    (by positivity : 0 ≤ ((N + 1 : ℝ)⁻¹) * (∫ ω, R_tilde ω ∂μ + ∫ ω, S_upper ω ∂μ))
  have hsum_RS : ((N + 1 : ℝ)⁻¹) * (∫ ω, R_tilde ω ∂μ + ∫ ω, S_upper ω ∂μ) ≤
      ((N + 1 : ℝ)⁻¹) * (B_R + B_S) :=
    mul_le_mul_of_nonneg_left (add_le_add hR_le hS_le) (by positivity)
  exact hmul.trans (add_le_add_right
    (h2.trans (mul_le_mul_of_nonneg_left hsum_RS (by positivity))) _)

/-- Positivity, upper bound, monotonicity, and square-summability for polynomial step sizes
`γ k = γ0 * (k + 1) ^ (-α)` with `1 / 2 < α < 1` and `0 < γ0 ≤ γMax`. -/
lemma poly_step_properties {γ : ℕ → ℝ} {γ0 α γMax : ℝ} (hα_lo : 1 / 2 < α)
    (hγ0_pos : 0 < γ0) (hγ0_le : γ0 ≤ γMax) (hγ_eq : ∀ k, γ k = γ0 * ((k + 1 : ℝ) ^ (-α))) :
    (∀ k, 0 < γ k) ∧ (∀ k, γ k ≤ γMax) ∧ Antitone γ ∧ Summable (fun k ↦ (γ k) ^ 2) := by
  have hα0 : 0 < α := by linarith
  refine ⟨fun k ↦ by rw [hγ_eq k]; exact mul_pos hγ0_pos (Real.rpow_pos_of_pos (by positivity) _),
    fun k ↦ by
      rw [hγ_eq k]
      have hpow_le : ((k + 1 : ℝ) ^ (-α)) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ k + 1)
          (by linarith : -α ≤ 0)
      exact (mul_le_of_le_one_right hγ0_pos.le hpow_le).trans hγ0_le,
    fun m n hmn ↦ by
      rw [hγ_eq m, hγ_eq n]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hmn) (by linarith)) hγ0_pos.le,
    ?_⟩
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (by linarith : -(2 * α) < -1))
  refine (hs.mul_left (γ0 ^ 2)).congr fun k ↦ ?_
  rw [hγ_eq k, mul_pow]
  congr 1
  rw [← Real.rpow_natCast ((k + 1 : ℝ) ^ (-α)) 2, ← Real.rpow_mul (by positivity)]
  push_cast; ring_nf

end SharedHelpers

end Papers.arxiv_2608_06182
