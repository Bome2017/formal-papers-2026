module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "On Same-Sample and Independent-Sample Stochastic Extragradient
for Monotone Variational Inequalities", arXiv:2608.06182 (v1),
https://arxiv.org/abs/2608.06182v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2608_06182.Setup

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Holder
import Papers.arxiv_2608_06182.SequenceLemma

/-!
# Restricted-Gap Convergence of Independent-Sample DSEG on Unbounded Domains

This module formalizes the expected restricted-gap convergence rate for Independent-Sample Double
Step-Size Extragradient (`I-SEG` with `DSEG` step sizes) on `Set.univ` in a second-countable real
Hilbert space under monotonicity, mean `L`-Lipschitzness, conditional unbiasedness, and a
generalized conditional variance bound (`arxiv.tex`,
`\label{eqn:DSEG}` at lines 698–709 and `\label{proposition:independent-sample-DSEG-restricted-gap}`
at lines 1963–2103).

## Main declarations

* `Papers.arxiv_2608_06182.eq_zero_of_isMintyVIPSol_univ`: `F xStar = 0` for any continuous
  Minty VIP solution on `Set.univ`.
* `Papers.arxiv_2608_06182.memLp_two_isegIter_sub_dseg`,
  `Papers.arxiv_2608_06182.memLp_two_isegExtrap_sub_dseg`: inductive $L^2(\mu)$ bounds for
  centered `I-SEG` iterates and extrapolated iterates with general step sizes `γHat`, `γ`.
* `Papers.arxiv_2608_06182.iseg_dseg_sq_dist_condExp_le`: one-step conditional squared-distance
  Robbins–Siegmund bound for unconstrained `I-SEG` with `γHat k ≤ 1 / (3 * L)`.
* `Papers.arxiv_2608_06182.iseg_dseg_restricted_gap`: uniform-in-`(x0, N)` expected
  restricted-gap rate `C / ∑ k ∈ Finset.range (N + 1), γ k` for `x0 ∈ Metric.closedBall y D`.
* `Papers.arxiv_2608_06182.dseg_poly_stepSizes_satisfy_dseg`: verification of `(DSEG)` for
  polynomial schedules `γ k = γ0 * (k + 1) ^ (-a)` and `γHat k = γHat0 * (k + 1) ^ (-b)`.
* `Papers.arxiv_2608_06182.iseg_dseg_restricted_gap_poly`: explicit `O((N + 1) ^ (-(1 - a)))`
  and `O(N ^ (-(1 - a)))` polynomial rate specialization.
* `Papers.arxiv_2608_06182.iseg_dseg_restricted_gap_euclidean`,
  `Papers.arxiv_2608_06182.iseg_dseg_restricted_gap_poly_euclidean`: specializations to
  `EuclideanSpace ℝ (Fin d)`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2608_06182

/-! ### Unconstrained Minty Solutions and Measurability/L² Helpers -/

section Helpers

/-- Any Minty variational inequality solution `xStar` on `Set.univ` for an operator `F` that is
continuous at `xStar` satisfies `F xStar = 0`. -/
theorem eq_zero_of_isMintyVIPSol_univ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {xStar : E} (hxStar : IsMintyVIPSol Set.univ F xStar)
    (hcont : ContinuousAt F xStar) : F xStar = 0 := by
  have hle : ∀ t : ℝ, 0 < t → inner ℝ (F (xStar - t • F xStar)) (F xStar) ≤ 0 := fun t ht ↦ by
    have h0 := hxStar.inner_nonpos (Set.mem_univ (xStar - t • F xStar))
    rw [show xStar - (xStar - t • F xStar) = t • F xStar by abel, real_inner_smul_right] at h0
    by_contra hlt; push Not at hlt; nlinarith
  have htend_arg : Tendsto (fun t : ℝ ↦ xStar - t • F xStar) (𝓝[>] 0) (𝓝 xStar) := by
    have hlim : Tendsto (fun t : ℝ ↦ xStar - t • F xStar) (𝓝 0) (𝓝 (xStar - (0 : ℝ) • F xStar)) :=
      tendsto_const_nhds.sub (continuous_id.tendsto 0 |>.smul_const (F xStar))
    rw [zero_smul, sub_zero] at hlim; exact hlim.mono_left nhdsWithin_le_nhds
  have htend_in : Tendsto (fun t : ℝ ↦ inner ℝ (F (xStar - t • F xStar)) (F xStar)) (𝓝[>] 0)
      (𝓝 (inner ℝ (F xStar) (F xStar))) :=
    ((continuous_id.inner continuous_const).tendsto (F xStar)).comp (hcont.tendsto.comp htend_arg)
  have hnonpos : inner ℝ (F xStar) (F xStar) ≤ 0 :=
    le_of_tendsto htend_in (eventually_nhdsWithin_of_forall hle)
  rw [real_inner_self_eq_norm_sq] at hnonpos
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (F xStar)])

private lemma stronglyMeasurable_sampleEval {E Ω ι : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {m : MeasurableSpace Ω} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {F_samp : ι → E → E} (hF : ∀ i, Measurable (F_samp i))
    {idx : Ω → ι} (hidx : Measurable[m] idx) {x : Ω → E} (hx : StronglyMeasurable[m] x) :
    StronglyMeasurable[m] (fun ω ↦ F_samp (idx ω) (x ω)) := by
  refine Measurable.stronglyMeasurable fun s hs ↦ ?_
  have hpre : (fun ω ↦ F_samp (idx ω) (x ω)) ⁻¹' s =
      ⋃ i : ι, (idx ⁻¹' {i} ∩ x ⁻¹' (F_samp i ⁻¹' s)) := by ext ω; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦
    (hidx (measurableSet_singleton i)).inter (hx.measurable (hF i hs))

private lemma condExp_add_fun {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → E}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    μ[fun ω ↦ f ω + g ω | m] =ᵐ[μ] fun ω ↦ μ[f | m] ω + μ[g | m] ω :=
  (condExp_congr_ae (ae_of_all _ fun _ ↦ rfl)).trans (condExp_add hf hg m)

private lemma condExp_sub_fun {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → E}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    μ[fun ω ↦ f ω - g ω | m] =ᵐ[μ] fun ω ↦ μ[f | m] ω - μ[g | m] ω :=
  (condExp_congr_ae (ae_of_all _ fun _ ↦ rfl)).trans (condExp_sub hf hg m)

private lemma condExp_const_mul_fun {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (c : ℝ) {f : Ω → ℝ} :
    μ[fun ω ↦ c * f ω | m] =ᵐ[μ] fun ω ↦ c * μ[f | m] ω :=
  (condExp_congr_ae (ae_of_all _ fun ω ↦ (smul_eq_mul c (f ω)).symm)).trans (condExp_smul c f m)

private lemma condExp_inner_left_eq {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g g_mean : Ω → E}
    (hf_meas : StronglyMeasurable[m] f) (hg_int : Integrable g μ)
    (hfg_int : Integrable (fun ω ↦ inner ℝ (f ω) (g ω)) μ) (hg_ce : μ[g | m] =ᵐ[μ] g_mean) :
    μ[fun ω ↦ inner ℝ (f ω) (g ω) | m] =ᵐ[μ] fun ω ↦ inner ℝ (f ω) (g_mean ω) := by
  filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hf_meas hfg_int hg_int,
    hg_ce] with ω hp hce
  change μ[fun ω' ↦ inner ℝ (f ω') (g ω') | m] ω = inner ℝ (f ω) (μ[g | m] ω) at hp
  rw [hp, hce]

private lemma condExp_sub_unbiased_zero {E Ω ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {𝒢 : Filtration ℕ mΩ} {F : E → E} {F_samp : ι → E → E}
    {z : ℕ → Ω → E} {idx : ℕ → Ω → ι} {L : ℝ} (hlip : IsLipschitzOn Set.univ L F)
    (hz_adp : StronglyAdapted 𝒢 z) (hunb : IsUnbiasedOracle μ 𝒢 F F_samp z idx) (k : ℕ) :
    μ[fun ω ↦ F (z k ω) - F_samp (idx k ω) (z k ω) | 𝒢 k] =ᵐ[μ] 0 := by
  have hF_meas := (continuousOn_univ.mp hlip.continuousOn).comp_stronglyMeasurable (hz_adp k)
  have hce_F := condExp_of_stronglyMeasurable (𝒢.le k) hF_meas (hunb.integrable_mean k)
  filter_upwards [condExp_sub_fun (hunb.integrable_mean k) (hunb.integrable_sample k),
    hunb.condExp_ae_eq k] with ω hs hun
  rw [hs, hce_F, hun, sub_self]; rfl

private lemma memLp_two_comp_of_memLp_sub {E Ω : Type*} [NormedAddCommGroup E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ' : Filtration ℕ mΩ}
    {F : E → E} {L : ℝ} (hlip : IsLipschitzOn Set.univ L F)
    {z : ℕ → Ω → E} {xStar : E} (hxStar_zero : F xStar = 0)
    (hz_adp : StronglyAdapted ℱ' z) (hz_L2 : ∀ k, MemLp (fun ω ↦ z k ω - xStar) 2 μ) (k : ℕ) :
    MemLp (fun ω ↦ F (z k ω)) 2 μ :=
  ((hz_L2 k).norm.const_mul L).mono'
    (((continuousOn_univ.mp hlip.continuousOn).comp_stronglyMeasurable
      (hz_adp k)).mono (ℱ'.le k)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      simpa [hxStar_zero] using hlip.norm_sub_le (Set.mem_univ (z k ω)) (Set.mem_univ xStar))

private lemma memLp_two_sample_of_memLp_sub {E Ω ι : Type*} [NormedAddCommGroup E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Set E} {F : E → E}
    {F_samp : ι → E → E} {L : ℝ} (hlip : IsLipschitzOn X L F) {z : ℕ → Ω → E} {idx : ℕ → Ω → ι}
    {xStar : E} (hxStar : xStar ∈ X) {k : ℕ} (hz_k_mem : ∀ ω, z k ω ∈ X)
    (hz_L2 : MemLp (fun ω ↦ z k ω - xStar) 2 μ)
    (hsamp_int : Integrable (fun ω ↦ F_samp (idx k ω) (z k ω)) μ)
    (hvar_sq : Integrable (fun ω ↦ ‖F (z k ω) - F_samp (idx k ω) (z k ω)‖ ^ 2) μ) :
    MemLp (fun ω ↦ F_samp (idx k ω) (z k ω)) 2 μ := by
  have hL_pos := hlip.pos
  have hmeas := hsamp_int.aestronglyMeasurable
  have hdom := (((hz_L2.integrable_norm_pow (by norm_num)).const_mul (4 * L ^ 2)).add
    (integrable_const (4 * ‖F xStar‖ ^ 2))).add (hvar_sq.const_mul 2)
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr
    (hdom.mono' (hmeas.norm.pow 2) (ae_of_all _ fun ω ↦ ?_))
  simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
  have hF1 : ‖F (z k ω)‖ ≤ L * ‖z k ω - xStar‖ + ‖F xStar‖ :=
    (norm_le_norm_sub_add _ _).trans (by gcongr; exact hlip.norm_sub_le (hz_k_mem ω) hxStar)
  have hF_sq : ‖F (z k ω)‖ ^ 2 ≤ 2 * L ^ 2 * ‖z k ω - xStar‖ ^ 2 + 2 * ‖F xStar‖ ^ 2 := by
    nlinarith [norm_nonneg (F (z k ω)), sq_nonneg (L * ‖z k ω - xStar‖ - ‖F xStar‖)]
  have htri : ‖F_samp (idx k ω) (z k ω)‖ ≤
      ‖F (z k ω)‖ + ‖F (z k ω) - F_samp (idx k ω) (z k ω)‖ := by
    conv_lhs => rw [show F_samp (idx k ω) (z k ω) =
      F (z k ω) - (F (z k ω) - F_samp (idx k ω) (z k ω)) by abel]
    exact norm_sub_le _ _
  nlinarith [norm_nonneg (F_samp (idx k ω) (z k ω)),
    sq_nonneg (‖F (z k ω)‖ - ‖F (z k ω) - F_samp (idx k ω) (z k ω)‖)]

private lemma bddAbove_ballGap_univ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {L D : ℝ} (hlip : IsLipschitzOn Set.univ L F) (hD : 0 ≤ D) (y x : E) :
    BddAbove ((fun u ↦ inner ℝ (F u) (x - u)) '' (Set.univ ∩ Metric.closedBall y D)) ∧
      ballGap Set.univ F y D x ≤ (L * D + ‖F y‖) * (‖x - y‖ + D) := by
  have hL_pos := hlip.pos
  have hne : (Set.univ ∩ Metric.closedBall y D).Nonempty :=
    ⟨y, Set.mem_univ y, Metric.mem_closedBall_self hD⟩
  have hbound : ∀ u ∈ Set.univ ∩ Metric.closedBall y D,
      inner ℝ (F u) (x - u) ≤ (L * D + ‖F y‖) * (‖x - y‖ + D) := fun u ⟨_, huB⟩ ↦ by
    have hu_d : ‖u - y‖ ≤ D := by simpa only [Metric.mem_closedBall, dist_eq_norm] using huB
    have hFu : ‖F u‖ ≤ L * D + ‖F y‖ := by
      have h1 := (hlip.norm_sub_le (Set.mem_univ u) (Set.mem_univ y)).trans
        (mul_le_mul_of_nonneg_left hu_d hL_pos.le)
      linarith [norm_le_norm_sub_add (F u) (F y)]
    have hxu : ‖x - u‖ ≤ ‖x - y‖ + D :=
      (norm_sub_le_norm_sub_add_norm_sub x y u).trans (by rw [norm_sub_rev y u]; linarith)
    exact (real_inner_le_norm _ _).trans (mul_le_mul hFu hxu (norm_nonneg _) (by positivity))
  refine ⟨⟨_, by rintro _ ⟨u, hu, rfl⟩; exact hbound u hu⟩, ?_⟩
  rw [ballGap_def, restrictedGap_def]
  exact csSup_le (hne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hbound u hu)

private lemma continuous_ballGap_univ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {L D : ℝ} (hlip : IsLipschitzOn Set.univ L F) (hD : 0 ≤ D) (y : E) :
    Continuous (fun x ↦ ballGap Set.univ F y D x) := by
  let M : ℝ := L * D + ‖F y‖
  have hL_pos := hlip.pos; have hM_nn : 0 ≤ M := by positivity
  have hne : (Set.univ ∩ Metric.closedBall y D).Nonempty :=
    ⟨y, Set.mem_univ y, Metric.mem_closedBall_self hD⟩
  have hdiff : ∀ a b : E, ballGap Set.univ F y D a ≤ ballGap Set.univ F y D b + M * ‖a - b‖ :=
    fun a b ↦ by
      have hbdd := (bddAbove_ballGap_univ hlip hD y b).1
      rw [ballGap_def, restrictedGap_def]; refine csSup_le (hne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hu_d : ‖u - y‖ ≤ D := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hu.2
      have hFu : ‖F u‖ ≤ M := by
        have h1 := (hlip.norm_sub_le (Set.mem_univ u) (Set.mem_univ y)).trans
          (mul_le_mul_of_nonneg_left hu_d hL_pos.le)
        dsimp only [M]; linarith [norm_le_norm_sub_add (F u) (F y)]
      have h1 : inner ℝ (F u) (a - u) = inner ℝ (F u) (b - u) + inner ℝ (F u) (a - b) := by
        rw [show a - u = (b - u) + (a - b) by abel, inner_add_right]
      have h2 := (inner_le_restrictedGap hu hbdd).trans_eq (ballGap_def _ _ _ _ _).symm
      have h3 := (real_inner_le_norm (F u) (a - b)).trans
        (mul_le_mul_of_nonneg_right hFu (norm_nonneg _))
      linarith
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) fun a b ↦ ?_).continuous
  rw [Real.coe_toNNReal M hM_nn, Real.dist_eq, dist_eq_norm, abs_le]
  have hsym := hdiff b a; rw [norm_sub_rev b a] at hsym
  exact ⟨by linarith, by linarith [hdiff a b]⟩

private lemma integrable_ballGap_weightedAvg {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : Filtration ℕ mΩ} {F : E → E} {L D : ℝ} (hlip : IsLipschitzOn Set.univ L F) (hD : 0 < D)
    {y xStar : E} (hxStar_zero : F xStar = 0) (hxStar_ball : xStar ∈ Metric.closedBall y D)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) {xHat : ℕ → Ω → E}
    (hxHat_adp : StronglyAdapted 𝒢 xHat)
    (hxHat_L2 : ∀ k, MemLp (fun ω ↦ xHat k ω - xStar) 2 μ) (N : ℕ) :
    Integrable (fun ω ↦ ballGap Set.univ F y D (weightedAvg γ (fun k ↦ xHat k ω) N)) μ := by
  have hL_pos := hlip.pos
  have hΓ_pos : 0 < ∑ k ∈ Finset.range (N + 1), γ k :=
    Finset.sum_pos (fun k _ ↦ hγ_pos k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  let xBar : Ω → E := fun ω ↦ weightedAvg γ (fun k ↦ xHat k ω) N
  have hxBar_sm : StronglyMeasurable xBar := by
    change StronglyMeasurable (fun ω ↦ (∑ k ∈ Finset.range (N + 1), γ k)⁻¹ •
      ∑ k ∈ Finset.range (N + 1), γ k • xHat k ω)
    exact (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
      ((hxHat_adp k).mono (𝒢.le k)).const_smul (γ k)).const_smul _
  have hY_sm := (continuous_ballGap_univ hlip hD.le y).comp_stronglyMeasurable hxBar_sm
  have hxBar_sub_int : Integrable (fun ω ↦ xBar ω - xStar) μ := by
    have heq : (fun ω ↦ xBar ω - xStar) = fun ω ↦ (∑ k ∈ Finset.range (N + 1), γ k)⁻¹ •
        ∑ k ∈ Finset.range (N + 1), γ k • (xHat k ω - xStar) := by
      ext ω; dsimp only [xBar]; rw [weightedAvg_def]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [smul_smul, inv_mul_cancel₀ hΓ_pos.ne', one_smul]
    rw [heq]
    exact (integrable_finsetSum _ fun k _ ↦ ((hxHat_L2 k).integrable one_le_two).smul (γ k)).smul _
  refine (((hxBar_sub_int.norm.add (integrable_const (‖xStar - y‖ + D))).const_mul
    (L * D + ‖F y‖))).mono' hY_sm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hbdd := bddAbove_ballGap_univ hlip hD.le y (xBar ω)
  have hY_nn : 0 ≤ ballGap Set.univ F y D (xBar ω) := by
    have h0 := inner_le_restrictedGap (X := Set.univ) (Z := Metric.closedBall y D)
      (F := F) (x := xBar ω) ⟨Set.mem_univ _, hxStar_ball⟩ hbdd.1
    rwa [hxStar_zero, inner_zero_left] at h0
  rw [Real.norm_of_nonneg hY_nn]
  have hbd1 : ‖xBar ω - y‖ + D ≤ ‖xBar ω - xStar‖ + (‖xStar - y‖ + D) := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (xBar ω) xStar y]
  exact hbdd.2.trans (mul_le_mul_of_nonneg_left hbd1 (by positivity))

end Helpers

/-! ### Square-Integrability for Asymmetric Step-Size I-SEG -/

section DSEGL2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private lemma memLp_two_iseg_iter_and_extrap_dseg {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ℱ ℱHat : Filtration ℕ mΩ}
    (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} {L A σ : ℝ} (hF_meas : ∀ i, Measurable (F_samp i))
    (hlip : IsLipschitzOn X L F) {γHat γ : ℕ → ℝ} (hγHat_pos : ∀ k, 0 < γHat k)
    (hγ_pos : ∀ k, 0 < γ k) {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k)) {x0 : E} (hx0 : x0 ∈ X)
    {xStar : E} (hxStar : xStar ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasGeneralizedVarianceBound μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0))
      iSeq xStar A σ)
    (hvarHat : HasGeneralizedVarianceBound μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0))
      iHatSeq xStar A σ) (k : ℕ) :
    MemLp (fun ω ↦
      segIter X hne hclosed.isComplete hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0) k ω - xStar)
      2 μ ∧
    MemLp (fun ω ↦
      segExtrap X hne hclosed.isComplete hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0) k ω - xStar)
      2 μ := by
  have hcomp := hclosed.isComplete
  let x := segIter X hne hcomp hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0)
  let xHat := segExtrap X hne hcomp hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0)
  have hx_adp := stronglyAdapted_segIter hle1 hle2 hne hcomp hconv hF_meas γHat γ hi hiHat
    stronglyMeasurable_const (x0 := fun _ ↦ x0)
  have hxHat_adp := stronglyAdapted_segExtrap hle1 hle2 hne hcomp hconv hF_meas γHat γ hi hiHat
    stronglyMeasurable_const (x0 := fun _ ↦ x0)
  have hproj_step : ∀ {m : ℕ} {w v : Ω → E} {α : ℝ}, 0 < α →
      AEStronglyMeasurable (fun ω ↦ w ω - xStar) μ →
      MemLp (fun ω ↦ x m ω - xStar) 2 μ → MemLp v 2 μ →
      (∀ ω, w ω = GameTheory.hilbertProjection X hne hcomp hconv (x m ω - α • v ω)) →
      MemLp (fun ω ↦ w ω - xStar) 2 μ := fun {m w v α} hα hmeas hxm hv heq ↦ by
    refine (hxm.norm.add (hv.norm.const_mul α)).mono' hmeas (ae_of_all _ fun ω ↦ ?_)
    have hp := (GameTheory.lipschitzWith_one_hilbertProjection X hne hcomp hconv).dist_le_mul
      (x m ω - α • v ω) xStar
    simp only [NNReal.coe_one, one_mul, dist_eq_norm,
      GameTheory.hilbertProjection_eq_self hne hcomp hconv hxStar] at hp
    rw [← heq ω, show (x m ω - α • v ω) - xStar = (x m ω - xStar) - α • v ω by abel] at hp
    refine hp.trans ((norm_sub_le _ _).trans ?_)
    simp only [Pi.add_apply, norm_smul, Real.norm_of_nonneg hα.le, le_rfl]
  have hstep_extrap : ∀ m, MemLp (fun ω ↦ x m ω - xStar) 2 μ →
      MemLp (fun ω ↦ xHat m ω - xStar) 2 μ := fun m hm ↦
    hproj_step (hγHat_pos m)
      ((((hxHat_adp m).sub stronglyMeasurable_const).mono (ℱHat.le m)).aestronglyMeasurable) hm
      (memLp_two_sample_of_memLp_sub hlip hxStar
        (fun ω ↦ segIter_mem hne hcomp hconv F_samp γHat γ iSeq iHatSeq hx0 m) hm
        (hunb.integrable_sample m) (hvar.integrable_sq m))
      (fun ω ↦ segExtrap_eq X hne hcomp hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0) m ω)
  induction k with
  | zero =>
    have hx0_L2 : MemLp (fun ω ↦ x 0 ω - xStar) 2 μ := by
      have h0 : (fun ω ↦ x 0 ω - xStar) = fun _ ↦ x0 - xStar := rfl
      rw [h0]; exact memLp_const (x0 - xStar)
    exact ⟨hx0_L2, hstep_extrap 0 hx0_L2⟩
  | succ m ih =>
    have hGhat_m := memLp_two_sample_of_memLp_sub hlip hxStar
      (fun ω ↦ segExtrap_mem hne hcomp hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0) m ω) ih.2
      (hunbHat.integrable_sample m) (hvarHat.integrable_sq m)
    have hx_succ := hproj_step (hγ_pos m)
      ((((hx_adp (m + 1)).sub stronglyMeasurable_const).mono (ℱ.le (m + 1))).aestronglyMeasurable)
      ih.1 hGhat_m
      (fun ω ↦ segIter_succ X hne hcomp hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0) m ω)
    exact ⟨hx_succ, hstep_extrap (m + 1) hx_succ⟩

/-- Square-integrability of centered `I-SEG` iterates `x_k - xStar` under asymmetric step sizes
`γHat`, `γ`, unbiasedness, and a generalized conditional variance bound. -/
theorem memLp_two_isegIter_sub_dseg {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ℱ ℱHat : Filtration ℕ mΩ}
    (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} {L A σ : ℝ} (hF_meas : ∀ i, Measurable (F_samp i))
    (hlip : IsLipschitzOn X L F) {γHat γ : ℕ → ℝ} (hγHat_pos : ∀ k, 0 < γHat k)
    (hγ_pos : ∀ k, 0 < γ k) {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k)) {x0 : E} (hx0 : x0 ∈ X)
    {xStar : E} (hxStar : xStar ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasGeneralizedVarianceBound μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0))
      iSeq xStar A σ)
    (hvarHat : HasGeneralizedVarianceBound μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0))
      iHatSeq xStar A σ) (k : ℕ) :
    MemLp (fun ω ↦
      segIter X hne hclosed.isComplete hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0) k ω - xStar)
      2 μ :=
  (memLp_two_iseg_iter_and_extrap_dseg hle1 hle2 hne hclosed hconv hF_meas hlip hγHat_pos hγ_pos
    hi hiHat hx0 hxStar hunb hunbHat hvar hvarHat k).1

/-- Square-integrability of centered `I-SEG` extrapolated iterates `xHat_k - xStar` under
asymmetric step sizes `γHat`, `γ`, unbiasedness, and a generalized conditional variance bound. -/
theorem memLp_two_isegExtrap_sub_dseg {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ℱ ℱHat : Filtration ℕ mΩ}
    (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} {L A σ : ℝ} (hF_meas : ∀ i, Measurable (F_samp i))
    (hlip : IsLipschitzOn X L F) {γHat γ : ℕ → ℝ} (hγHat_pos : ∀ k, 0 < γHat k)
    (hγ_pos : ∀ k, 0 < γ k) {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k)) {x0 : E} (hx0 : x0 ∈ X)
    {xStar : E} (hxStar : xStar ∈ X)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasGeneralizedVarianceBound μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0))
      iSeq xStar A σ)
    (hvarHat : HasGeneralizedVarianceBound μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0))
      iHatSeq xStar A σ) (k : ℕ) :
    MemLp (fun ω ↦
      segExtrap X hne hclosed.isComplete hconv F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0) k ω - xStar)
      2 μ :=
  (memLp_two_iseg_iter_and_extrap_dseg hle1 hle2 hne hclosed hconv hF_meas hlip hγHat_pos hγ_pos
    hi hiHat hx0 hxStar hunb hunbHat hvar hvarHat k).2

end DSEGL2

/-! ### Conditional Moment Estimates and One-Step Robbins–Siegmund Bound -/

section MomentEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma iseg_dseg_sample_sq_condExp_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ} {F : E → E}
    {F_samp : ι → E → E} {L A σ : ℝ} (hlip : IsLipschitzOn Set.univ L F)
    {z : ℕ → Ω → E} {idx : ℕ → Ω → ι} {xStar : E} (hxStar_zero : F xStar = 0)
    (hz_adp : StronglyAdapted 𝒢 z) (hz_L2 : ∀ k, MemLp (fun ω ↦ z k ω - xStar) 2 μ)
    (hunb : IsUnbiasedOracle μ 𝒢 F F_samp z idx)
    (hvar : HasGeneralizedVarianceBound μ 𝒢 F F_samp z idx xStar A σ) (k : ℕ) :
    μ[fun ω ↦ ‖F_samp (idx k ω) (z k ω)‖ ^ 2 | 𝒢 k] =ᵐ[μ]
      (fun ω ↦ ‖F (z k ω)‖ ^ 2 +
        μ[fun ω' ↦ ‖F (z k ω') - F_samp (idx k ω') (z k ω')‖ ^ 2 | 𝒢 k] ω) ∧
    μ[fun ω ↦ ‖F_samp (idx k ω) (z k ω)‖ ^ 2 | 𝒢 k] ≤ᵐ[μ]
      fun ω ↦ (L ^ 2 + A) * ‖z k ω - xStar‖ ^ 2 + σ ^ 2 := by
  let Z : Ω → E := fun ω ↦ F (z k ω)
  let Y : Ω → E := fun ω ↦ F_samp (idx k ω) (z k ω)
  have hZ_meas := (continuousOn_univ.mp hlip.continuousOn).comp_stronglyMeasurable (hz_adp k)
  have hZ_L2 := memLp_two_comp_of_memLp_sub hlip hxStar_zero hz_adp hz_L2 k
  have hY_L2 := memLp_two_sample_of_memLp_sub hlip (Set.mem_univ xStar) (fun _ ↦ Set.mem_univ _)
    (hz_L2 k) (hunb.integrable_sample k) (hvar.integrable_sq k)
  have hZ_sq_int := hZ_L2.integrable_norm_pow (by norm_num)
  have hZY_int : Integrable (fun ω ↦ inner ℝ (Z ω) (Y ω)) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hZ_L2 hY_L2)
  have hce_Z : μ[fun ω ↦ ‖Z ω‖ ^ 2 | 𝒢 k] = fun ω ↦ ‖Z ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable (𝒢.le k) (hZ_meas.norm.pow 2) hZ_sq_int
  have hpull := condExp_inner_left_eq hZ_meas (hunb.integrable_sample k) hZY_int
    (hunb.condExp_ae_eq k)
  have hdecomp : μ[fun ω ↦ ‖Y ω‖ ^ 2 | 𝒢 k] =ᵐ[μ]
      fun ω ↦ ‖Z ω‖ ^ 2 + μ[fun ω' ↦ ‖Z ω' - Y ω'‖ ^ 2 | 𝒢 k] ω := by
    have h_eq : (fun ω ↦ ‖Y ω‖ ^ 2) =
        fun ω ↦ (‖Z ω - Y ω‖ ^ 2 + 2 * inner ℝ (Z ω) (Y ω)) - ‖Z ω‖ ^ 2 := by
      ext ω; rw [norm_sub_sq_real]; ring
    have h1_int : Integrable (fun ω ↦ ‖Z ω - Y ω‖ ^ 2) μ := hvar.integrable_sq k
    have h2_int : Integrable (fun ω ↦ 2 * inner ℝ (Z ω) (Y ω)) μ := hZY_int.const_mul 2
    have h12_int : Integrable (fun ω ↦ ‖Z ω - Y ω‖ ^ 2 + 2 * inner ℝ (Z ω) (Y ω)) μ :=
      h1_int.add h2_int
    rw [h_eq]
    filter_upwards [condExp_sub_fun h12_int hZ_sq_int, condExp_add_fun h1_int h2_int,
      condExp_const_mul_fun 2 (f := fun ω ↦ inner ℝ (Z ω) (Y ω)) (m := 𝒢 k),
      hpull] with ω h1 h2 hsm hp
    rw [h1, h2, hsm, hce_Z, hp, real_inner_self_eq_norm_sq]; ring
  refine ⟨hdecomp, ?_⟩
  filter_upwards [hdecomp, hvar.condExp_le k] with ω hd hv
  have hZ_norm : ‖Z ω‖ ≤ L * ‖z k ω - xStar‖ := by
    simpa [Z, hxStar_zero] using hlip.norm_sub_le (Set.mem_univ (z k ω)) (Set.mem_univ xStar)
  have hZ_sq : ‖Z ω‖ ^ 2 ≤ L ^ 2 * ‖z k ω - xStar‖ ^ 2 := by
    nlinarith [norm_nonneg (Z ω), norm_nonneg (z k ω - xStar)]
  linarith

private lemma iseg_dseg_moments_aux {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k)
    {F : E → E} {F_samp : ι → E → E} {L A σ : ℝ} (hF_meas : ∀ i, Measurable (F_samp i))
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F) (hlip : IsLipschitzOn Set.univ L F)
    {xStar : E} (hxStar : IsMintyVIPSol Set.univ F xStar) {γHat : ℕ → ℝ}
    (hγHat_pos : ∀ k, 0 < γHat k) (hγHat_le : ∀ k, γHat k ≤ 1 / (3 * L))
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq) {x xHat : ℕ → Ω → E}
    (hx_adp : StronglyAdapted ℱ x) (hxHat_adp : StronglyAdapted ℱHat xHat)
    (hx_L2 : ∀ k, MemLp (fun ω ↦ x k ω - xStar) 2 μ)
    (hxHat_L2 : ∀ k, MemLp (fun ω ↦ xHat k ω - xStar) 2 μ)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp x iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp xHat iHatSeq)
    (hvar : HasGeneralizedVarianceBound μ ℱ F F_samp x iSeq xStar A σ)
    (hvarHat : HasGeneralizedVarianceBound μ ℱHat F F_samp xHat iHatSeq xStar A σ)
    (k : ℕ) (hxHat_eq : ∀ ω, xHat k ω = x k ω - γHat k • F_samp (iSeq k ω) (x k ω)) :
    let C1 := L ^ 2 + A + σ ^ 2
    let C2 := 1 + C1 / (9 * L ^ 2)
    let C := (L ^ 2 + A) * C2 + σ ^ 2 + C2
    (μ[fun ω ↦ ‖xHat k ω - xStar‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦ C2 * (1 + ‖x k ω - xStar‖ ^ 2)) ∧
    (μ[fun ω ↦ ‖F_samp (iHatSeq k ω) (xHat k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ C * (1 + ‖x k ω - xStar‖ ^ 2)) ∧
    (μ[fun ω ↦ -inner ℝ (F_samp (iHatSeq k ω) (xHat k ω)) (F_samp (iSeq k ω) (x k ω)) | ℱ k] ≤ᵐ[μ]
      fun ω ↦ -(2 / 3 : ℝ) * ‖F (x k ω)‖ ^ 2 + L * γHat k * C1 * (1 + ‖x k ω - xStar‖ ^ 2)) := by
  intro C1 C2 C
  have hL_pos := hlip.pos; have hA_nn := hvar.nonneg_A; have hσ_nn := hvar.nonneg_sigma
  have hγHatk := hγHat_pos k
  have hxStar_zero : F xStar = 0 :=
    eq_zero_of_isMintyVIPSol_univ hxStar (hlip.continuousOn.continuousAt Filter.univ_mem)
  let G : Ω → E := fun ω ↦ F_samp (iSeq k ω) (x k ω)
  let GHat : Ω → E := fun ω ↦ F_samp (iHatSeq k ω) (xHat k ω)
  have hG_L2 := memLp_two_sample_of_memLp_sub hlip (Set.mem_univ xStar) (fun _ ↦ Set.mem_univ _)
    (hx_L2 k) (hunb.integrable_sample k) (hvar.integrable_sq k)
  have hGHat_L2 := memLp_two_sample_of_memLp_sub hlip (Set.mem_univ xStar)
    (fun _ ↦ Set.mem_univ _) (hxHat_L2 k) (hunbHat.integrable_sample k) (hvarHat.integrable_sq k)
  have hx_sq_int := (hx_L2 k).integrable_norm_pow (by norm_num)
  have hxHat_sq_int := (hxHat_L2 k).integrable_norm_pow (by norm_num)
  have hG_sq_int := hG_L2.integrable_norm_pow (by norm_num)
  have hG_m := iseg_dseg_sample_sq_condExp_le hlip hxStar_zero hx_adp hx_L2 hunb hvar k
  have hGHat_m := iseg_dseg_sample_sq_condExp_le hlip hxStar_zero hxHat_adp hxHat_L2 hunbHat
    hvarHat k
  have hHat_bound : μ[fun ω ↦ ‖xHat k ω - xStar‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ C2 * (1 + ‖x k ω - xStar‖ ^ 2) := by
    have hT2_in : Integrable (fun ω ↦ inner ℝ (x k ω - xStar) (G ω)) μ :=
      memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hx_L2 k) hG_L2)
    have h_eq : (fun ω ↦ ‖xHat k ω - xStar‖ ^ 2) = fun ω ↦
        (‖x k ω - xStar‖ ^ 2 + (-2 * γHat k) * inner ℝ (x k ω - xStar) (G ω)) +
          (γHat k) ^ 2 * ‖G ω‖ ^ 2 := by
      ext ω
      rw [hxHat_eq ω, show (x k ω - γHat k • G ω) - xStar = (x k ω - xStar) - γHat k • G ω by abel,
        norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγHatk.le]
      ring
    have hT1_int : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ := hx_sq_int
    have hT2_int : Integrable (fun ω ↦ (-2 * γHat k) * inner ℝ (x k ω - xStar) (G ω)) μ :=
      hT2_in.const_mul (-2 * γHat k)
    have hT3_int : Integrable (fun ω ↦ (γHat k) ^ 2 * ‖G ω‖ ^ 2) μ :=
      hG_sq_int.const_mul ((γHat k) ^ 2)
    have hT12_int : Integrable
        (fun ω ↦ ‖x k ω - xStar‖ ^ 2 + (-2 * γHat k) * inner ℝ (x k ω - xStar) (G ω)) μ :=
      hT1_int.add hT2_int
    have hce_T1 : μ[fun ω ↦ ‖x k ω - xStar‖ ^ 2 | ℱ k] = fun ω ↦ ‖x k ω - xStar‖ ^ 2 :=
      condExp_of_stronglyMeasurable (ℱ.le k)
        (((hx_adp k).sub stronglyMeasurable_const).norm.pow 2) hT1_int
    have hpull := condExp_inner_left_eq (f := fun ω ↦ x k ω - xStar)
      ((hx_adp k).sub stronglyMeasurable_const) (hunb.integrable_sample k) hT2_in
      (hunb.condExp_ae_eq k)
    have hγHat_sq_le : (γHat k) ^ 2 ≤ 1 / (9 * L ^ 2) := by
      have hnn : 0 ≤ 1 / (3 * L) := by positivity
      exact (sq_le_sq' (by linarith) (hγHat_le k)).trans_eq (by ring)
    rw [h_eq]
    filter_upwards [condExp_add_fun hT12_int hT3_int, condExp_add_fun hT1_int hT2_int,
      condExp_const_mul_fun (-2 * γHat k) (f := fun ω ↦ inner ℝ (x k ω - xStar) (G ω)) (m := ℱ k),
      condExp_const_mul_fun ((γHat k) ^ 2) (f := fun ω ↦ ‖G ω‖ ^ 2) (m := ℱ k),
      hpull, hG_m.2] with ω h1 h2 hs2 hs3 hp hg
    have hm := GameTheory.isMonotoneOperatorOn_iff.mp hmono (x k ω) (Set.mem_univ _) xStar
      (Set.mem_univ _)
    rw [hxStar_zero, sub_zero, real_inner_comm] at hm
    have ht2 : (-2 * γHat k) * μ[fun ω ↦ inner ℝ (x k ω - xStar) (G ω) | ℱ k] ω ≤ 0 := by
      rw [hp]; nlinarith
    have h1x : (L ^ 2 + A) * ‖x k ω - xStar‖ ^ 2 + σ ^ 2 ≤ C1 * (1 + ‖x k ω - xStar‖ ^ 2) := by
      dsimp only [C1]; nlinarith [sq_nonneg ‖x k ω - xStar‖]
    have ht3 : (γHat k) ^ 2 * μ[fun ω ↦ ‖G ω‖ ^ 2 | ℱ k] ω ≤
        (C1 / (9 * L ^ 2)) * (1 + ‖x k ω - xStar‖ ^ 2) := by
      have hnn : 0 ≤ C1 * (1 + ‖x k ω - xStar‖ ^ 2) := by dsimp only [C1]; positivity
      exact (mul_le_mul_of_nonneg_left (hg.trans h1x) (sq_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right hγHat_sq_le hnn).trans_eq (by ring))
    rw [h1, h2, hce_T1, hs2, hs3]; dsimp only [C2]; linarith
  have hGHat_bound : μ[fun ω ↦ ‖GHat ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ C * (1 + ‖x k ω - xStar‖ ^ 2) := by
    have hR_int : Integrable (fun ω ↦ (L ^ 2 + A) * ‖xHat k ω - xStar‖ ^ 2 + σ ^ 2) μ :=
      (hxHat_sq_int.const_mul (L ^ 2 + A)).add (integrable_const _)
    have hce_c : μ[(fun _ : Ω ↦ σ ^ 2) | ℱ k] = fun _ ↦ σ ^ 2 := condExp_const (ℱ.le k) _
    filter_upwards [condExp_condExp_of_le (hle1 k) (ℱHat.le k) (f := fun ω ↦ ‖GHat ω‖ ^ 2),
      condExp_mono (m := ℱ k) integrable_condExp hR_int hGHat_m.2,
      condExp_add_fun (hxHat_sq_int.const_mul (L ^ 2 + A)) (integrable_const (σ ^ 2)),
      condExp_const_mul_fun (L ^ 2 + A) (f := fun ω ↦ ‖xHat k ω - xStar‖ ^ 2) (m := ℱ k),
      hHat_bound] with ω ht h1 hadd hsm hxhat
    rw [← ht]; refine h1.trans ?_; rw [hadd, hce_c, hsm]
    have hC2_nn : 0 ≤ C2 := by dsimp only [C2, C1]; positivity
    have hm := mul_le_mul_of_nonneg_left hxhat (by positivity : 0 ≤ L ^ 2 + A)
    dsimp only [C]; nlinarith [sq_nonneg σ, sq_nonneg ‖x k ω - xStar‖]
  refine ⟨hHat_bound, hGHat_bound, ?_⟩
  have hG_meas_hat := stronglyMeasurable_sampleEval hF_meas (hi k) ((hx_adp k).mono (hle1 k))
  have hGGhat_int : Integrable (fun ω ↦ inner ℝ (G ω) (GHat ω)) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hG_L2 hGHat_L2)
  have hhat_eq : μ[fun ω ↦ -inner ℝ (GHat ω) (G ω) | ℱHat k] =ᵐ[μ]
      fun ω ↦ -inner ℝ (F (xHat k ω)) (G ω) := by
    filter_upwards [condExp_const_mul_fun (-1 : ℝ) (f := fun ω ↦ inner ℝ (G ω) (GHat ω))
        (m := ℱHat k),
      condExp_inner_left_eq hG_meas_hat (hunbHat.integrable_sample k) hGGhat_int
        (hunbHat.condExp_ae_eq k)] with ω hsm hp
    have hneg : (fun ω' ↦ -inner ℝ (GHat ω') (G ω')) =
        fun ω' ↦ (-1 : ℝ) * inner ℝ (G ω') (GHat ω') := by
      ext ω'; rw [real_inner_comm]; ring
    rw [hneg, hsm, hp, real_inner_comm]; ring
  have hFx_meas := (continuousOn_univ.mp hlip.continuousOn).comp_stronglyMeasurable (hx_adp k)
  have hFxHat_L2 := memLp_two_comp_of_memLp_sub hlip hxStar_zero hxHat_adp hxHat_L2 k
  have hFx_L2 := memLp_two_comp_of_memLp_sub hlip hxStar_zero hx_adp hx_L2 k
  have hFxHat_G_int : Integrable (fun ω ↦ inner ℝ (F (xHat k ω)) (G ω)) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hFxHat_L2 hG_L2)
  have hFx_G_int : Integrable (fun ω ↦ inner ℝ (F (x k ω)) (G ω)) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hFx_L2 hG_L2)
  have hFxHat_G_neg_int : Integrable (fun ω ↦ -inner ℝ (F (xHat k ω)) (G ω)) μ :=
    hFxHat_G_int.neg
  have hFx_G_neg_int : Integrable (fun ω ↦ -inner ℝ (F (x k ω)) (G ω)) μ :=
    hFx_G_int.neg
  have hpt_le : ∀ ω, -inner ℝ (F (xHat k ω)) (G ω) ≤
      -inner ℝ (F (x k ω)) (G ω) + L * γHat k * ‖G ω‖ ^ 2 := fun ω ↦ by
    have hsplit : inner ℝ (F (xHat k ω)) (G ω) =
        inner ℝ (F (x k ω)) (G ω) + inner ℝ (F (xHat k ω) - F (x k ω)) (G ω) := by
      rw [← inner_add_left, add_sub_cancel]
    have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm (F (xHat k ω) - F (x k ω)) (G ω))
    have hx_diff : ‖xHat k ω - x k ω‖ = γHat k * ‖G ω‖ := by
      rw [hxHat_eq ω, show (x k ω - γHat k • G ω) - x k ω = -(γHat k • G ω) by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hγHatk.le]
    have hFx_diff : ‖F (xHat k ω) - F (x k ω)‖ ≤ L * (γHat k * ‖G ω‖) := by
      rw [← hx_diff]; exact hlip.norm_sub_le (Set.mem_univ _) (Set.mem_univ _)
    have hmul := mul_le_mul_of_nonneg_right hFx_diff (norm_nonneg (G ω))
    linarith
  have hpull_k := condExp_inner_left_eq hFx_meas (hunb.integrable_sample k) hFx_G_int
    (hunb.condExp_ae_eq k)
  filter_upwards [condExp_condExp_of_le (hle1 k) (ℱHat.le k)
      (f := fun ω ↦ -inner ℝ (GHat ω) (G ω)),
    condExp_congr_ae (m := ℱ k) hhat_eq,
    condExp_mono (m := ℱ k) hFxHat_G_neg_int
      (show Integrable (fun ω ↦ -inner ℝ (F (x k ω)) (G ω) + L * γHat k * ‖G ω‖ ^ 2) μ from
        hFx_G_neg_int.add (hG_sq_int.const_mul (L * γHat k)))
      (ae_of_all _ hpt_le),
    condExp_add_fun (m := ℱ k) hFx_G_neg_int
      (show Integrable (fun ω ↦ L * γHat k * ‖G ω‖ ^ 2) μ from
        hG_sq_int.const_mul (L * γHat k)),
    condExp_neg (fun ω ↦ inner ℝ (F (x k ω)) (G ω)) (ℱ k), hpull_k,
    condExp_const_mul_fun (L * γHat k) (f := fun ω ↦ ‖G ω‖ ^ 2) (m := ℱ k),
    hG_m.1, hvar.condExp_le k] with ω ht hc hm ha hn hp hs hd hv
  have h1 : μ[fun ω' ↦ -inner ℝ (F (x k ω')) (G ω') | ℱ k] ω = -‖F (x k ω)‖ ^ 2 := by
    change μ[-fun ω' ↦ inner ℝ (F (x k ω')) (G ω') | ℱ k] ω = _
    rw [hn, Pi.neg_apply, hp, real_inner_self_eq_norm_sq]
  have h2 : μ[fun ω' ↦ L * γHat k * ‖G ω'‖ ^ 2 | ℱ k] ω =
      L * γHat k * (‖F (x k ω)‖ ^ 2 + μ[fun ω' ↦ ‖F (x k ω') - G ω'‖ ^ 2 | ℱ k] ω) := by
    rw [hs, hd]
  have hLγ_le : L * γHat k ≤ 1 / 3 :=
    (mul_le_mul_of_nonneg_left (hγHat_le k) hL_pos.le).trans_eq (by field_simp [hL_pos.ne'])
  have hvar_b : μ[fun ω' ↦ ‖F (x k ω') - G ω'‖ ^ 2 | ℱ k] ω ≤
      C1 * (1 + ‖x k ω - xStar‖ ^ 2) := by
    have hv' : μ[fun ω' ↦ ‖F (x k ω') - G ω'‖ ^ 2 | ℱ k] ω ≤ A * ‖x k ω - xStar‖ ^ 2 + σ ^ 2 := hv
    dsimp only [C1]; nlinarith [sq_nonneg L, sq_nonneg ‖x k ω - xStar‖]
  have hmul_var : L * γHat k * μ[fun ω' ↦ ‖F (x k ω') - G ω'‖ ^ 2 | ℱ k] ω ≤
      L * γHat k * C1 * (1 + ‖x k ω - xStar‖ ^ 2) :=
    (mul_le_mul_of_nonneg_left hvar_b (by positivity)).trans_eq (by ring)
  rw [← ht, hc]; have hm' := hm.trans_eq ha; rw [h1, h2] at hm'; nlinarith [sq_nonneg ‖F (x k ω)‖]

/-- One-step conditional squared-distance Robbins–Siegmund bound for unconstrained `I-SEG` under
`DSEG` step sizes `0 < γ k`, `0 < γHat k`, and `γHat k ≤ 1 / (3 * L)`. -/
theorem iseg_dseg_sq_dist_condExp_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ℱ ℱHat : Filtration ℕ mΩ}
    (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {F : E → E} {F_samp : ι → E → E} {L A σ : ℝ} (hF_meas : ∀ i, Measurable (F_samp i))
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F) (hlip : IsLipschitzOn Set.univ L F)
    {xStar : E} (hxStar : IsMintyVIPSol Set.univ F xStar)
    {γHat γ : ℕ → ℝ} (hγHat_pos : ∀ k, 0 < γHat k) (hγ_pos : ∀ k, 0 < γ k)
    (hγHat_le : ∀ k, γHat k ≤ 1 / (3 * L))
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k)) (x0 : E)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp γHat γ
        iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp γHat γ
        iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasGeneralizedVarianceBound μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp γHat γ
        iSeq iHatSeq (fun _ ↦ x0)) iSeq xStar A σ)
    (hvarHat : HasGeneralizedVarianceBound μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp γHat γ
        iSeq iHatSeq (fun _ ↦ x0)) iHatSeq xStar A σ) (k : ℕ) :
    let x := segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0)
    let C1 := L ^ 2 + A + σ ^ 2
    let C2 := 1 + C1 / (9 * L ^ 2)
    let C := (L ^ 2 + A) * C2 + σ ^ 2 + C2
    let η := (γ k) ^ 2 + 2 * L * γ k * (γHat k) ^ 2
    μ[fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (1 + C * η) * ‖x k ω - xStar‖ ^ 2 - (4 / 3 : ℝ) * γ k * γHat k * ‖F (x k ω)‖ ^ 2 +
        C * η := by
  intro x C1 C2 C η
  have hcomp : IsComplete (Set.univ : Set E) := isClosed_univ.isComplete
  have hL_pos := hlip.pos; have hA_nn := hvar.nonneg_A; have hσ_nn := hvar.nonneg_sigma
  have hγk := hγ_pos k; have hγHatk := hγHat_pos k
  have hxStar_zero : F xStar = 0 :=
    eq_zero_of_isMintyVIPSol_univ hxStar (hlip.continuousOn.continuousAt Filter.univ_mem)
  let xHat := segExtrap Set.univ Set.univ_nonempty hcomp convex_univ F_samp γHat γ iSeq iHatSeq
    (fun _ ↦ x0)
  let G : Ω → E := fun ω ↦ F_samp (iSeq k ω) (x k ω)
  let GHat : Ω → E := fun ω ↦ F_samp (iHatSeq k ω) (xHat k ω)
  have hx_adp := stronglyAdapted_segIter hle1 hle2 Set.univ_nonempty hcomp convex_univ
    hF_meas γHat γ hi hiHat stronglyMeasurable_const (x0 := fun _ ↦ x0)
  have hxHat_adp := stronglyAdapted_segExtrap hle1 hle2 Set.univ_nonempty hcomp convex_univ hF_meas
    γHat γ hi hiHat stronglyMeasurable_const (x0 := fun _ ↦ x0)
  have hx_L2 := memLp_two_isegIter_sub_dseg hle1 hle2 Set.univ_nonempty isClosed_univ convex_univ
    hF_meas hlip hγHat_pos hγ_pos hi hiHat (Set.mem_univ x0) (Set.mem_univ xStar)
    hunb hunbHat hvar hvarHat
  have hxHat_L2 := memLp_two_isegExtrap_sub_dseg hle1 hle2 Set.univ_nonempty isClosed_univ
    convex_univ hF_meas hlip hγHat_pos hγ_pos hi hiHat (Set.mem_univ x0) (Set.mem_univ xStar)
    hunb hunbHat hvar hvarHat
  have hG_L2 := memLp_two_sample_of_memLp_sub hlip (Set.mem_univ xStar) (fun _ ↦ Set.mem_univ _)
    (hx_L2 k) (hunb.integrable_sample k) (hvar.integrable_sq k)
  have hGHat_L2 := memLp_two_sample_of_memLp_sub hlip (Set.mem_univ xStar)
    (fun _ ↦ Set.mem_univ _) (hxHat_L2 k) (hunbHat.integrable_sample k) (hvarHat.integrable_sq k)
  have hx_sq_int := (hx_L2 k).integrable_norm_pow (by norm_num)
  have hGHat_sq_int := hGHat_L2.integrable_norm_pow (by norm_num)
  have hGGhat_int : Integrable (fun ω ↦ inner ℝ (GHat ω) (G ω)) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hGHat_L2 hG_L2)
  have hW2_in : Integrable (fun ω ↦ inner ℝ (xHat k ω - xStar) (GHat ω)) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hxHat_L2 k) hGHat_L2)
  have hxHat_eq : ∀ ω, xHat k ω = x k ω - γHat k • G ω := fun ω ↦ by
    dsimp only [xHat, G]
    rw [segExtrap_eq, GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _)]
  let W1 : Ω → ℝ := fun ω ↦ ‖x k ω - xStar‖ ^ 2
  let W2 : Ω → ℝ := fun ω ↦ (-2 * γ k) * inner ℝ (xHat k ω - xStar) (GHat ω)
  let W3 : Ω → ℝ := fun ω ↦ (2 * γ k * γHat k) * (-inner ℝ (GHat ω) (G ω))
  let W4 : Ω → ℝ := fun ω ↦ (γ k) ^ 2 * ‖GHat ω‖ ^ 2
  have hW1_int : Integrable W1 μ := hx_sq_int
  have hW2_int : Integrable W2 μ := hW2_in.const_mul (-2 * γ k)
  have hW3_int : Integrable W3 μ := hGGhat_int.neg.const_mul (2 * γ k * γHat k)
  have hW4_int : Integrable W4 μ := hGHat_sq_int.const_mul ((γ k) ^ 2)
  have hW12_int : Integrable (fun ω ↦ W1 ω + W2 ω) μ := hW1_int.add hW2_int
  have hW123_int : Integrable (fun ω ↦ (W1 ω + W2 ω) + W3 ω) μ := hW12_int.add hW3_int
  have h_succ_eq : (fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2) = fun ω ↦ ((W1 ω + W2 ω) + W3 ω) + W4 ω :=
    by
    ext ω
    have hx_succ_eq : x (k + 1) ω = x k ω - γ k • GHat ω := by
      dsimp only [x, GHat]
      rw [segIter_succ, GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _)]
    have hsplit : x k ω - xStar = (xHat k ω - xStar) + γHat k • G ω := by rw [hxHat_eq ω]; abel
    dsimp only [W1, W2, W3, W4]
    rw [hx_succ_eq, show (x k ω - γ k • GHat ω) - xStar = (x k ω - xStar) - γ k • GHat ω by abel,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγk.le]
    conv_lhs => arg 1; arg 2; rw [hsplit, inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (G ω) (GHat ω)]; ring
  have hW1_ce : μ[W1 | ℱ k] = W1 := condExp_of_stronglyMeasurable (ℱ.le k)
    (((hx_adp k).sub stronglyMeasurable_const).norm.pow 2) hW1_int
  have hW2_pull := condExp_inner_left_eq (f := fun ω ↦ xHat k ω - xStar)
    ((hxHat_adp k).sub stronglyMeasurable_const) (hunbHat.integrable_sample k) hW2_in
    (hunbHat.condExp_ae_eq k)
  have hW2_ce : μ[W2 | ℱ k] ≤ᵐ[μ] 0 := by
    have hW2_hat : μ[W2 | ℱHat k] ≤ᵐ[μ] 0 := by
      filter_upwards [condExp_const_mul_fun (-2 * γ k)
        (f := fun ω ↦ inner ℝ (xHat k ω - xStar) (GHat ω)) (m := ℱHat k), hW2_pull] with ω hs hp
      have hm := GameTheory.isMonotoneOperatorOn_iff.mp hmono (xHat k ω) (Set.mem_univ _) xStar
        (Set.mem_univ _)
      rw [hxStar_zero, sub_zero, real_inner_comm] at hm
      change _ ≤ (0 : ℝ); dsimp only [W2]; rw [hs, hp]; nlinarith
    have hm := condExp_mono integrable_condExp (integrable_const (0 : ℝ)) hW2_hat (m := ℱ k)
    rw [condExp_const (ℱ.le k)] at hm
    exact (condExp_condExp_of_le (hle1 k) (ℱHat.le k)).symm.trans_le hm
  have hmom := iseg_dseg_moments_aux hle1 hF_meas hmono hlip hxStar hγHat_pos hγHat_le hi
    hx_adp hxHat_adp hx_L2 hxHat_L2 hunb hunbHat hvar hvarHat k hxHat_eq
  rw [h_succ_eq]
  filter_upwards [condExp_add_fun hW123_int hW4_int, condExp_add_fun hW12_int hW3_int,
    condExp_add_fun hW1_int hW2_int, hW2_ce,
    condExp_const_mul_fun (2 * γ k * γHat k) (f := fun ω ↦ -inner ℝ (GHat ω) (G ω)) (m := ℱ k),
    hmom.2.2,
    condExp_const_mul_fun ((γ k) ^ 2) (f := fun ω ↦ ‖GHat ω‖ ^ 2) (m := ℱ k),
    hmom.2.1] with ω h1 h2 h3 hw2 hs3 hc hs4 hg
  have hw2' : μ[W2 | ℱ k] ω ≤ 0 := hw2
  have hw3 : μ[W3 | ℱ k] ω ≤ -(4 / 3 : ℝ) * γ k * γHat k * ‖F (x k ω)‖ ^ 2 +
      2 * L * γ k * (γHat k) ^ 2 * C1 * (1 + ‖x k ω - xStar‖ ^ 2) := by
    dsimp only [W3]; rw [hs3]
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring)
  have hw4 : μ[W4 | ℱ k] ω ≤ (γ k) ^ 2 * C * (1 + ‖x k ω - xStar‖ ^ 2) := by
    dsimp only [W4]; rw [hs4]; exact (mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans_eq (by ring)
  have hC1_le_C : C1 ≤ C := by
    have : 0 ≤ C1 / (9 * L ^ 2) := by positivity
    dsimp only [C, C2, C1]; nlinarith [show 0 ≤ L ^ 2 + A by positivity]
  have h1x_nn : 0 ≤ 1 + ‖x k ω - xStar‖ ^ 2 := by positivity
  have hC1_mul : 2 * L * γ k * (γHat k) ^ 2 * C1 * (1 + ‖x k ω - xStar‖ ^ 2) ≤
      2 * L * γ k * (γHat k) ^ 2 * C * (1 + ‖x k ω - xStar‖ ^ 2) := by gcongr
  rw [h1, h2, h3, hW1_ce]; dsimp only [W1, η]; linarith

end MomentEstimates

/-! ### Expected Restricted-Gap Rate and Polynomial DSEG Specialization -/

section GapConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma iseg_dseg_pointwise_gap_sum_le {Ω ι : Type*} {F : E → E} {F_samp : ι → E → E}
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F) {γHat γ : ℕ → ℝ}
    (hγ_pos : ∀ k, 0 < γ k) (iSeq iHatSeq : ℕ → Ω → ι) {x0 xStar y : E} {D : ℝ}
    (hx0 : x0 ∈ Metric.closedBall y D) (hxStar : xStar ∈ Metric.closedBall y D)
    {x xHat : ℕ → Ω → E} (N : ℕ) (ω : Ω)
    (hx0_eq : x 0 ω = x0)
    (hxHat_eq : ∀ k, xHat k ω = x k ω - γHat k • F_samp (iSeq k ω) (x k ω))
    (hx_succ_eq : ∀ k, x (k + 1) ω = x k ω - γ k • F_samp (iHatSeq k ω) (xHat k ω)) :
    let G := fun k ω' ↦ F_samp (iSeq k ω') (x k ω')
    let GHat := fun k ω' ↦ F_samp (iHatSeq k ω') (xHat k ω')
    let Δ := fun k ω' ↦ F (xHat k ω') - GHat k ω'
    ballGap Set.univ F y D (weightedAvg γ (fun k ↦ xHat k ω) N) ≤
      (∑ k ∈ Finset.range (N + 1), γ k)⁻¹ *
        (2 * D ^ 2 +
          ∑ k ∈ Finset.range (N + 1),
            ((γ k) ^ 2 / 2 * ‖GHat k ω‖ ^ 2 - γ k * γHat k * inner ℝ (GHat k ω) (G k ω)) +
          ∑ k ∈ Finset.range (N + 1), γ k * inner ℝ (Δ k ω) (xHat k ω - xStar) +
          (2 * D) * ‖∑ k ∈ Finset.range (N + 1), γ k • Δ k ω‖) := by
  intro G GHat Δ
  have hne_XZ : (Set.univ ∩ Metric.closedBall y D).Nonempty := ⟨xStar, Set.mem_univ _, hxStar⟩
  have hΓ_pos : 0 < ∑ k ∈ Finset.range (N + 1), γ k :=
    Finset.sum_pos (fun k _ ↦ hγ_pos k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  refine restrictedGap_weightedAvg_le_of_sum_le hne_XZ hΓ_pos fun u hu ↦ ?_
  have hx0_d : ‖x0 - y‖ ≤ D := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx0
  have hxs_d : ‖xStar - y‖ ≤ D := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hxStar
  have hu_d : ‖u - y‖ ≤ D := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hu.2
  have hux0 : ‖u - x0‖ ≤ 2 * D :=
    (norm_sub_le_norm_sub_add_norm_sub u y x0).trans (by rw [norm_sub_rev y x0]; linarith)
  have huxStar : ‖xStar - u‖ ≤ 2 * D :=
    (norm_sub_le_norm_sub_add_norm_sub xStar y u).trans (by rw [norm_sub_rev y u]; linarith)
  have hstep : ∀ k ∈ Finset.range (N + 1),
      γ k * inner ℝ (F u) (xHat k ω - u) ≤
        (1 / 2 : ℝ) * (‖u - x k ω‖ ^ 2 - ‖u - x (k + 1) ω‖ ^ 2) +
          ((γ k) ^ 2 / 2 * ‖GHat k ω‖ ^ 2 - γ k * γHat k * inner ℝ (GHat k ω) (G k ω)) +
          γ k * inner ℝ (Δ k ω) (xHat k ω - xStar) + γ k * inner ℝ (Δ k ω) (xStar - u) :=
    fun k _ ↦ by
      have hnorm_id : (1 / 2 : ℝ) * (‖u - x k ω‖ ^ 2 - ‖u - x (k + 1) ω‖ ^ 2) =
          γ k * inner ℝ (GHat k ω) (xHat k ω - u) +
            γ k * γHat k * inner ℝ (GHat k ω) (G k ω) - (γ k) ^ 2 / 2 * ‖GHat k ω‖ ^ 2 := by
        have hsplit : u - x k ω = -(xHat k ω - u) - γHat k • G k ω := by rw [hxHat_eq k]; abel
        rw [hx_succ_eq k, show u - (x k ω - γ k • GHat k ω) = (u - x k ω) + γ k • GHat k ω by abel,
          norm_add_sq_real, norm_smul, Real.norm_of_nonneg (hγ_pos k).le, real_inner_smul_right,
          hsplit, inner_sub_left, inner_neg_left, real_inner_smul_left,
          real_inner_comm (xHat k ω - u) (GHat k ω), real_inner_comm (G k ω) (GHat k ω)]
        ring
      have hF_split : inner ℝ (F (xHat k ω)) (xHat k ω - u) =
          inner ℝ (GHat k ω) (xHat k ω - u) + inner ℝ (Δ k ω) (xHat k ω - xStar) +
            inner ℝ (Δ k ω) (xStar - u) := by
        rw [show F (xHat k ω) = GHat k ω + Δ k ω by dsimp only [Δ]; abel, inner_add_left]
        conv_lhs => arg 2; rw [show xHat k ω - u = (xHat k ω - xStar) + (xStar - u) by abel,
          inner_add_right]
        ring
      have hmono_u : inner ℝ (F u) (xHat k ω - u) ≤ inner ℝ (F (xHat k ω)) (xHat k ω - u) := by
        have hm := GameTheory.isMonotoneOperatorOn_iff.mp hmono (xHat k ω) (Set.mem_univ _) u
          (Set.mem_univ _)
        rw [inner_sub_left] at hm; linarith
      have hmul := mul_le_mul_of_nonneg_left hmono_u (hγ_pos k).le
      rw [hF_split] at hmul; linarith
  have hsum_le := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib] at hsum_le
  have htel : ∑ k ∈ Finset.range (N + 1),
      (1 / 2 : ℝ) * (‖u - x k ω‖ ^ 2 - ‖u - x (k + 1) ω‖ ^ 2) ≤ 2 * D ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ ‖u - x k ω‖ ^ 2) (N + 1), hx0_eq]
    have h0 : ‖u - x0‖ ^ 2 ≤ 4 * D ^ 2 := by nlinarith [norm_nonneg (u - x0)]
    nlinarith [sq_nonneg ‖u - x (N + 1) ω‖]
  have hlast : ∑ k ∈ Finset.range (N + 1), γ k * inner ℝ (Δ k ω) (xStar - u) ≤
      (2 * D) * ‖∑ k ∈ Finset.range (N + 1), γ k • Δ k ω‖ := by
    have hsm : ∑ k ∈ Finset.range (N + 1), γ k * inner ℝ (Δ k ω) (xStar - u) =
        inner ℝ (∑ k ∈ Finset.range (N + 1), γ k • Δ k ω) (xStar - u) := by
      rw [sum_inner]; exact Finset.sum_congr rfl fun k _ ↦ (real_inner_smul_left _ _ _).symm
    rw [hsm]
    exact (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left huxStar (norm_nonneg _)).trans_eq (mul_comm _ _))
  linarith

private lemma iseg_dseg_residual_and_martingale_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ℱ ℱHat : Filtration ℕ mΩ}
    (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {F : E → E} {F_samp : ι → E → E} {L A σ : ℝ} (hF_meas : ∀ i, Measurable (F_samp i))
    (hlip : IsLipschitzOn Set.univ L F) {xStar : E}
    {γHat γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγHat_pos : ∀ k, 0 < γHat k)
    (hγ_sq : Summable (fun k ↦ (γ k) ^ 2)) (hγ_γHat_sq : Summable (fun k ↦ γ k * (γHat k) ^ 2))
    {iHatSeq : ℕ → Ω → ι} (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k))
    {iSeq : ℕ → Ω → ι} {x xHat : ℕ → Ω → E}
    (hxHat_adp : StronglyAdapted ℱHat xHat)
    (hx_L2 : ∀ k, MemLp (fun ω ↦ x k ω - xStar) 2 μ)
    (hxHat_L2 : ∀ k, MemLp (fun ω ↦ xHat k ω - xStar) 2 μ)
    (hunb : IsUnbiasedOracle μ ℱ F F_samp x iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp xHat iHatSeq)
    (hvar : HasGeneralizedVarianceBound μ ℱ F F_samp x iSeq xStar A σ)
    (hvarHat : HasGeneralizedVarianceBound μ ℱHat F F_samp xHat iHatSeq xStar A σ)
    {C1 C M : ℝ} (hC_pos : 0 < C) (hC1_le : C1 ≤ C) (hM_nn : 0 ≤ M)
    (hx_M : ∀ k, ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ ≤ M)
    (hxHat_M : ∀ k, ∫ ω, ‖xHat k ω - xStar‖ ^ 2 ∂μ ≤ C * (1 + M))
    (hGHat_ce : ∀ k, μ[fun ω ↦ ‖F_samp (iHatSeq k ω) (xHat k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ C * (1 + ‖x k ω - xStar‖ ^ 2))
    (hcross_ce : ∀ k,
      μ[fun ω ↦ -inner ℝ (F_samp (iHatSeq k ω) (xHat k ω)) (F_samp (iSeq k ω) (x k ω)) | ℱ k]
        ≤ᵐ[μ] fun ω ↦ -(2 / 3 : ℝ) * ‖F (x k ω)‖ ^ 2 +
          L * γHat k * C1 * (1 + ‖x k ω - xStar‖ ^ 2))
    (N : ℕ) :
    let G := fun k ω' ↦ F_samp (iSeq k ω') (x k ω')
    let GHat := fun k ω' ↦ F_samp (iHatSeq k ω') (xHat k ω')
    let Δ := fun k ω' ↦ F (xHat k ω') - GHat k ω'
    let S_η := ∑' j : ℕ, ((γ j) ^ 2 + 2 * L * γ j * (γHat j) ^ 2)
    Integrable (fun ω ↦ ∑ k ∈ Finset.range (N + 1),
      ((γ k) ^ 2 / 2 * ‖GHat k ω‖ ^ 2 - γ k * γHat k * inner ℝ (GHat k ω) (G k ω))) μ ∧
    Integrable (fun ω ↦ ∑ k ∈ Finset.range (N + 1), γ k * inner ℝ (Δ k ω) (xHat k ω - xStar)) μ ∧
    Integrable (fun ω ↦ ‖∑ k ∈ Finset.range (N + 1), γ k • Δ k ω‖) μ ∧
    ∫ ω, (∑ k ∈ Finset.range (N + 1),
      ((γ k) ^ 2 / 2 * ‖GHat k ω‖ ^ 2 - γ k * γHat k * inner ℝ (GHat k ω) (G k ω))) ∂μ ≤
        C * (1 + M) * S_η ∧
    ∫ ω, (∑ k ∈ Finset.range (N + 1), γ k * inner ℝ (Δ k ω) (xHat k ω - xStar)) ∂μ = 0 ∧
    ∫ ω, ‖∑ k ∈ Finset.range (N + 1), γ k • Δ k ω‖ ∂μ ≤
      Real.sqrt ((A * C * (1 + M) + σ ^ 2) * ∑' k : ℕ, (γ k) ^ 2) := by
  intro G GHat Δ S_η
  have hL_pos := hlip.pos; have hA_nn := hvar.nonneg_A; have hσ_nn := hvar.nonneg_sigma
  let η : ℕ → ℝ := fun k ↦ (γ k) ^ 2 + 2 * L * γ k * (γHat k) ^ 2
  have hη_nn : ∀ k, 0 ≤ η k := fun k ↦ by
    have := hγ_pos k; have := hγHat_pos k; dsimp only [η]; positivity
  have hη_sum : Summable η := hγ_sq.add ((hγ_γHat_sq.mul_left (2 * L)).congr fun k ↦ by ring)
  have hG_L2 : ∀ k, MemLp (G k) 2 μ := fun k ↦ memLp_two_sample_of_memLp_sub hlip
    (Set.mem_univ xStar) (fun _ ↦ Set.mem_univ _) (hx_L2 k) (hunb.integrable_sample k)
    (hvar.integrable_sq k)
  have hGHat_L2 : ∀ k, MemLp (GHat k) 2 μ := fun k ↦ memLp_two_sample_of_memLp_sub hlip
    (Set.mem_univ xStar) (fun _ ↦ Set.mem_univ _) (hxHat_L2 k) (hunbHat.integrable_sample k)
    (hvarHat.integrable_sq k)
  have hΔ_int : ∀ k, Integrable (Δ k) μ := fun k ↦
    (hunbHat.integrable_mean k).sub (hunbHat.integrable_sample k)
  have hΔ_L2 : ∀ k, MemLp (Δ k) 2 μ := fun k ↦
    (memLp_two_iff_integrable_sq_norm (hΔ_int k).aestronglyMeasurable).mpr
      (by dsimp only [Δ, GHat]; simpa only [norm_sub_rev] using hvarHat.integrable_sq k)
  let R_term : ℕ → Ω → ℝ := fun k ω ↦
    (γ k) ^ 2 / 2 * ‖GHat k ω‖ ^ 2 - γ k * γHat k * inner ℝ (GHat k ω) (G k ω)
  let S_term : ℕ → Ω → ℝ := fun k ω ↦ γ k * inner ℝ (Δ k ω) (xHat k ω - xStar)
  have hGGhat_int : ∀ k, Integrable (fun ω ↦ inner ℝ (GHat k ω) (G k ω)) μ := fun k ↦
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hGHat_L2 k) (hG_L2 k))
  have hR_int : ∀ k, Integrable (R_term k) μ := fun k ↦
    (((hGHat_L2 k).integrable_norm_pow (by norm_num)).const_mul ((γ k) ^ 2 / 2)).sub
      ((hGGhat_int k).const_mul (γ k * γHat k))
  have hS_in_int : ∀ k, Integrable (fun ω ↦ inner ℝ (xHat k ω - xStar) (Δ k ω)) μ := fun k ↦
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hxHat_L2 k) (hΔ_L2 k))
  have hS_int : ∀ k, Integrable (S_term k) μ := fun k ↦
    ((hS_in_int k).congr (ae_of_all _ fun ω ↦ real_inner_comm _ _)).const_mul (γ k)
  refine ⟨integrable_finsetSum _ fun k _ ↦ hR_int k, integrable_finsetSum _ fun k _ ↦ hS_int k,
    (integrable_finsetSum _ fun k _ ↦ (hΔ_int k).smul (γ k)).norm, ?_, ?_, ?_⟩
  · rw [integral_finsetSum _ fun k _ ↦ hR_int k]
    have hterm_le : ∀ k, ∫ ω, R_term k ω ∂μ ≤ C * (1 + M) * η k := fun k ↦ by
      have hγk := hγ_pos k; have hγHatk := hγHat_pos k
      have hce_bound : μ[R_term k | ℱ k] ≤ᵐ[μ] fun ω ↦ C * η k * (1 + ‖x k ω - xStar‖ ^ 2) := by
        have hR1_int : Integrable (fun ω ↦ ((γ k) ^ 2 / 2) * ‖GHat k ω‖ ^ 2) μ :=
          ((hGHat_L2 k).integrable_norm_pow (by norm_num)).const_mul ((γ k) ^ 2 / 2)
        have hR2_int : Integrable (fun ω ↦ (γ k * γHat k) * (-inner ℝ (GHat k ω) (G k ω))) μ :=
          (hGGhat_int k).neg.const_mul (γ k * γHat k)
        have hsub : R_term k = fun ω ↦ ((γ k) ^ 2 / 2) * ‖GHat k ω‖ ^ 2 +
            (γ k * γHat k) * (-inner ℝ (GHat k ω) (G k ω)) := by ext ω; dsimp only [R_term]; ring
        rw [hsub]
        filter_upwards [condExp_add_fun hR1_int hR2_int,
          condExp_const_mul_fun ((γ k) ^ 2 / 2) (f := fun ω ↦ ‖GHat k ω‖ ^ 2) (m := ℱ k),
          condExp_const_mul_fun (γ k * γHat k) (f := fun ω ↦ -inner ℝ (GHat k ω) (G k ω))
            (m := ℱ k),
          hGHat_ce k, hcross_ce k] with ω ha hs1 hs2 hg hc
        have hc' : μ[fun ω' ↦ -inner ℝ (GHat k ω') (G k ω') | ℱ k] ω ≤
            L * γHat k * C1 * (1 + ‖x k ω - xStar‖ ^ 2) := by
          have : -(2 / 3 : ℝ) * ‖F (x k ω)‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖F (x k ω)‖]
          linarith
        have h1x_nn : 0 ≤ 1 + ‖x k ω - xStar‖ ^ 2 := by positivity
        have hmul1 := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (γ k) ^ 2 / 2)
        have hmul2 := mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ γ k * γHat k)
        have hC1_mul : γ k * γHat k * (L * γHat k * C1 * (1 + ‖x k ω - xStar‖ ^ 2)) ≤
            γ k * γHat k * (L * γHat k * C * (1 + ‖x k ω - xStar‖ ^ 2)) := by gcongr
        have hη_ge : (γ k) ^ 2 / 2 + L * γ k * (γHat k) ^ 2 ≤ η k := by
          have hLγγ : 0 ≤ L * γ k * (γHat k) ^ 2 := by positivity
          dsimp only [η]; linarith [sq_nonneg (γ k)]
        have hcoeff := mul_le_mul_of_nonneg_right hη_ge (mul_nonneg hC_pos.le h1x_nn)
        rw [ha, hs1, hs2]; linarith
      have hrhs_int : Integrable (fun ω ↦ C * η k * (1 + ‖x k ω - xStar‖ ^ 2)) μ :=
        ((integrable_const (1 : ℝ)).add ((hx_L2 k).integrable_norm_pow (by norm_num))).const_mul _
      have hint_m := integral_mono_ae integrable_condExp hrhs_int hce_bound
      have hce_R := integral_condExp (μ := μ) (m := ℱ k) (ℱ.le k) (f := R_term k)
      rw [hce_R, integral_const_mul, integral_add (integrable_const (1 : ℝ))
        ((hx_L2 k).integrable_norm_pow (by norm_num)), integral_const, probReal_univ, smul_eq_mul,
        one_mul] at hint_m
      have h1M : 1 + ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ ≤ 1 + M := by linarith [hx_M k]
      have hmul := mul_le_mul_of_nonneg_left h1M (mul_nonneg hC_pos.le (hη_nn k))
      linarith [show C * η k * (1 + M) = C * (1 + M) * η k by ring]
    calc ∑ k ∈ Finset.range (N + 1), ∫ ω, R_term k ω ∂μ
        ≤ ∑ k ∈ Finset.range (N + 1), C * (1 + M) * η k := Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = C * (1 + M) * ∑ k ∈ Finset.range (N + 1), η k := (Finset.mul_sum _ _ _).symm
      _ ≤ C * (1 + M) * S_η := mul_le_mul_of_nonneg_left
          (hη_sum.sum_le_tsum (Finset.range (N + 1)) fun k _ ↦ hη_nn k)
          (mul_nonneg hC_pos.le (by positivity))
  · rw [integral_finsetSum _ fun k _ ↦ hS_int k]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hΔ_cond := condExp_sub_unbiased_zero hlip hxHat_adp hunbHat k
    have hpull := condExp_inner_left_eq (f := fun ω ↦ xHat k ω - xStar)
      ((hxHat_adp k).sub stronglyMeasurable_const) (hΔ_int k) (hS_in_int k) hΔ_cond
    have hS_cond : μ[S_term k | ℱHat k] =ᵐ[μ] 0 := by
      have hS_eq : S_term k = fun ω ↦ γ k * inner ℝ (xHat k ω - xStar) (Δ k ω) := by
        ext ω; simp [S_term, real_inner_comm]
      rw [hS_eq]
      filter_upwards [condExp_const_mul_fun (γ k)
        (f := fun ω ↦ inner ℝ (xHat k ω - xStar) (Δ k ω)) (m := ℱHat k), hpull] with ω hsm hp
      change _ = (0 : ℝ); rw [hsm, hp, Pi.zero_apply, inner_zero_right, mul_zero]
    rw [(integral_condExp (ℱHat.le k)).symm, integral_congr_ae hS_cond]
    simp only [Pi.zero_apply, integral_zero]
  · let δ_term : ℕ → Ω → E := fun k ω ↦ γ k • Δ k ω
    have hδ_meas : ∀ k, StronglyMeasurable[ℱHat (k + 1)] (δ_term k) := fun k ↦ by
      have hFx_m := (continuousOn_univ.mp hlip.continuousOn).comp_stronglyMeasurable (hxHat_adp k)
      have hGH_m := stronglyMeasurable_sampleEval hF_meas (hiHat k) ((hxHat_adp k).mono (hle2 k))
      exact ((hFx_m.mono ((hle2 k).trans (hle1 (k + 1)))).sub
        (hGH_m.mono (hle1 (k + 1)))).const_smul (γ k)
    have hδ_cond : ∀ k, μ[δ_term k | ℱHat k] =ᵐ[μ] 0 := fun k ↦ by
      filter_upwards [condExp_smul (γ k) (Δ k) (ℱHat k),
        condExp_sub_unbiased_zero hlip hxHat_adp hunbHat k] with ω hs h0
      have h0' : μ[Δ k | ℱHat k] ω = 0 := h0
      change μ[(γ k) • Δ k | ℱHat k] ω = 0
      rw [hs, Pi.smul_apply, h0', smul_zero]
    have hmart := integral_norm_sum_martingaleDiff_le_sqrt hδ_meas
      (fun k ↦ (hΔ_L2 k).const_smul (γ k)) hδ_cond N
    have hterm_sq : ∀ k, ∫ ω, ‖δ_term k ω‖ ^ 2 ∂μ ≤ (γ k) ^ 2 * (A * C * (1 + M) + σ ^ 2) :=
      fun k ↦ by
        have heq : (fun ω ↦ ‖δ_term k ω‖ ^ 2) = fun ω ↦ (γ k) ^ 2 * ‖Δ k ω‖ ^ 2 := by
          ext ω; dsimp only [δ_term]; rw [norm_smul, Real.norm_of_nonneg (hγ_pos k).le, mul_pow]
        rw [heq, integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hrhs_int : Integrable (fun ω ↦ A * ‖xHat k ω - xStar‖ ^ 2 + σ ^ 2) μ :=
          ((hxHat_L2 k).integrable_norm_pow (by norm_num)).const_mul A |>.add (integrable_const _)
        have hm := integral_mono_ae integrable_condExp hrhs_int (hvarHat.condExp_le k)
        have hce : ∫ ω, μ[fun ω' ↦ ‖Δ k ω'‖ ^ 2 | ℱHat k] ω ∂μ = ∫ ω, ‖Δ k ω‖ ^ 2 ∂μ :=
          integral_condExp (ℱHat.le k)
        dsimp only [Δ, GHat] at hce ⊢
        rw [hce, integral_add (((hxHat_L2 k).integrable_norm_pow (by norm_num)).const_mul A)
            (integrable_const _), integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
          one_mul] at hm
        have hAx := mul_le_mul_of_nonneg_left (hxHat_M k) hA_nn
        linarith
    have hsum_sq : ∑ k ∈ Finset.range (N + 1), ∫ ω, ‖δ_term k ω‖ ^ 2 ∂μ ≤
        (A * C * (1 + M) + σ ^ 2) * ∑' k : ℕ, (γ k) ^ 2 :=
      calc ∑ k ∈ Finset.range (N + 1), ∫ ω, ‖δ_term k ω‖ ^ 2 ∂μ
          ≤ ∑ k ∈ Finset.range (N + 1), (γ k) ^ 2 * (A * C * (1 + M) + σ ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ hterm_sq k
        _ = (A * C * (1 + M) + σ ^ 2) * ∑ k ∈ Finset.range (N + 1), (γ k) ^ 2 := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ (A * C * (1 + M) + σ ^ 2) * ∑' k : ℕ, (γ k) ^ 2 := mul_le_mul_of_nonneg_left
            (hγ_sq.sum_le_tsum (Finset.range (N + 1)) fun k _ ↦ sq_nonneg _) (by positivity)
    exact hmart.trans (Real.sqrt_le_sqrt hsum_sq)

/-- Expected restricted-gap convergence rate `O((∑ k ∈ Finset.range (N + 1), γ k)⁻¹)` for
unconstrained `I-SEG` under `DSEG` step sizes, with a constant `C > 0` independent of both the
initial point `x0 ∈ Metric.closedBall y D` and the horizon `N : ℕ`. -/
theorem iseg_dseg_restricted_gap {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ℱ ℱHat : Filtration ℕ mΩ}
    (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {F : E → E} {F_samp : ι → E → E} {L A σ : ℝ} (hF_meas : ∀ i, Measurable (F_samp i))
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F) (hlip : IsLipschitzOn Set.univ L F)
    {y xStar : E} {D : ℝ} (hD : 0 < D) (hxStar : IsMintyVIPSol Set.univ F xStar)
    (hxStar_ball : xStar ∈ Metric.closedBall y D)
    {γHat γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγHat_pos : ∀ k, 0 < γHat k)
    (hγHat_le : ∀ k, γHat k ≤ 1 / (3 * L)) (hγ_sq : Summable (fun k ↦ (γ k) ^ 2))
    (hγ_γHat_sq : Summable (fun k ↦ γ k * (γHat k) ^ 2))
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k))
    (hunb : ∀ x0 ∈ Metric.closedBall y D, IsUnbiasedOracle μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp γHat γ
        iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : ∀ x0 ∈ Metric.closedBall y D, IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp γHat γ
        iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : ∀ x0 ∈ Metric.closedBall y D, HasGeneralizedVarianceBound μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp γHat γ
        iSeq iHatSeq (fun _ ↦ x0)) iSeq xStar A σ)
    (hvarHat : ∀ x0 ∈ Metric.closedBall y D, HasGeneralizedVarianceBound μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp γHat γ
        iSeq iHatSeq (fun _ ↦ x0)) iHatSeq xStar A σ) :
    ∃ C > 0, ∀ x0 ∈ Metric.closedBall y D, ∀ N : ℕ,
      let xHat := segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0)
      Integrable (fun ω ↦ ballGap Set.univ F y D (weightedAvg γ (fun k ↦ xHat k ω) N)) μ ∧
      ∫ ω, ballGap Set.univ F y D (weightedAvg γ (fun k ↦ xHat k ω) N) ∂μ ≤
        C / ∑ k ∈ Finset.range (N + 1), γ k := by
  have hcomp : IsComplete (Set.univ : Set E) := isClosed_univ.isComplete
  have hL_pos := hlip.pos
  have hA_nn := (hvar xStar hxStar_ball).nonneg_A
  have hσ_nn := (hvar xStar hxStar_ball).nonneg_sigma
  let C1 : ℝ := L ^ 2 + A + σ ^ 2
  let C2 : ℝ := 1 + C1 / (9 * L ^ 2)
  let C_val : ℝ := (L ^ 2 + A) * C2 + σ ^ 2 + C2
  let η : ℕ → ℝ := fun k ↦ (γ k) ^ 2 + 2 * L * γ k * (γHat k) ^ 2
  let S_η : ℝ := ∑' k : ℕ, η k
  let S_γ : ℝ := ∑' k : ℕ, (γ k) ^ 2
  let M : ℝ := (4 * D ^ 2 + C_val * S_η) * Real.exp (C_val * S_η)
  let C_gap : ℝ := 2 * D ^ 2 + C_val * (1 + M) * S_η +
    (2 * D) * Real.sqrt ((A * C_val * (1 + M) + σ ^ 2) * S_γ)
  have hC1_div_nn : 0 ≤ C1 / (9 * L ^ 2) := by positivity
  have hC2_ge_one : 1 ≤ C2 := by dsimp only [C2]; linarith
  have hC_pos : 0 < C_val := by dsimp only [C_val]; nlinarith [sq_pos_of_pos hL_pos]
  have hC1_le : C1 ≤ C_val := by
    dsimp only [C_val, C1]; nlinarith [show 0 ≤ L ^ 2 + A by positivity]
  have hC2_le : C2 ≤ C_val := by
    dsimp only [C_val]; nlinarith [show 0 ≤ L ^ 2 + A by positivity]
  have hη_nn : ∀ k, 0 ≤ η k := fun k ↦ by
    have := hγ_pos k; have := hγHat_pos k; dsimp only [η]; positivity
  have hη_sum : Summable η := hγ_sq.add ((hγ_γHat_sq.mul_left (2 * L)).congr fun k ↦ by ring)
  have hS_η_nn : 0 ≤ S_η := tsum_nonneg hη_nn
  have hS_γ_nn : 0 ≤ S_γ := tsum_nonneg fun k ↦ sq_nonneg (γ k)
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨C_gap, by dsimp only [C_gap]; positivity, fun x0 hx0 N ↦ ?_⟩
  let x := segIter Set.univ Set.univ_nonempty hcomp convex_univ F_samp γHat γ iSeq iHatSeq
    (fun _ ↦ x0)
  let xHat := segExtrap Set.univ Set.univ_nonempty hcomp convex_univ F_samp γHat γ iSeq iHatSeq
    (fun _ ↦ x0)
  have hx_adp := stronglyAdapted_segIter hle1 hle2 Set.univ_nonempty hcomp convex_univ
    hF_meas γHat γ hi hiHat stronglyMeasurable_const (x0 := fun _ ↦ x0)
  have hxHat_adp := stronglyAdapted_segExtrap hle1 hle2 Set.univ_nonempty hcomp convex_univ hF_meas
    γHat γ hi hiHat stronglyMeasurable_const (x0 := fun _ ↦ x0)
  have hx_L2 := memLp_two_isegIter_sub_dseg hle1 hle2 Set.univ_nonempty isClosed_univ convex_univ
    hF_meas hlip hγHat_pos hγ_pos hi hiHat (Set.mem_univ x0) (Set.mem_univ xStar)
    (hunb x0 hx0) (hunbHat x0 hx0) (hvar x0 hx0) (hvarHat x0 hx0)
  have hxHat_L2 := memLp_two_isegExtrap_sub_dseg hle1 hle2 Set.univ_nonempty isClosed_univ
    convex_univ hF_meas hlip hγHat_pos hγ_pos hi hiHat (Set.mem_univ x0) (Set.mem_univ xStar)
    (hunb x0 hx0) (hunbHat x0 hx0) (hvar x0 hx0) (hvarHat x0 hx0)
  have hΓ_pos : 0 < ∑ k ∈ Finset.range (N + 1), γ k :=
    Finset.sum_pos (fun k _ ↦ hγ_pos k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  let Y : Ω → ℝ := fun ω ↦ ballGap Set.univ F y D (weightedAvg γ (fun k ↦ xHat k ω) N)
  have hxStar_zero : F xStar = 0 :=
    eq_zero_of_isMintyVIPSol_univ hxStar (hlip.continuousOn.continuousAt Filter.univ_mem)
  have hY_int : Integrable Y μ := integrable_ballGap_weightedAvg hlip hD hxStar_zero hxStar_ball
    hγ_pos hxHat_adp hxHat_L2 N
  refine ⟨hY_int, ?_⟩
  have hxHat_eq : ∀ k ω, xHat k ω = x k ω - γHat k • F_samp (iSeq k ω) (x k ω) := fun k ω ↦ by
    dsimp only [xHat]
    rw [segExtrap_eq, GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _)]
  have hx_succ_eq : ∀ k ω, x (k + 1) ω = x k ω - γ k • F_samp (iHatSeq k ω) (xHat k ω) :=
    fun k ω ↦ by
      dsimp only [x]
      rw [segIter_succ, GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _)]
  have hmom : ∀ k,
      (μ[fun ω ↦ ‖xHat k ω - xStar‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦ C2 * (1 + ‖x k ω - xStar‖ ^ 2)) ∧
      (μ[fun ω ↦ ‖F_samp (iHatSeq k ω) (xHat k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
        fun ω ↦ C_val * (1 + ‖x k ω - xStar‖ ^ 2)) ∧
      (μ[fun ω ↦ -inner ℝ (F_samp (iHatSeq k ω) (xHat k ω)) (F_samp (iSeq k ω) (x k ω)) | ℱ k]
        ≤ᵐ[μ] fun ω ↦ -(2 / 3 : ℝ) * ‖F (x k ω)‖ ^ 2 +
          L * γHat k * C1 * (1 + ‖x k ω - xStar‖ ^ 2)) := fun k ↦
    iseg_dseg_moments_aux hle1 hF_meas hmono hlip hxStar hγHat_pos hγHat_le hi hx_adp hxHat_adp
      hx_L2 hxHat_L2 (hunb x0 hx0) (hunbHat x0 hx0) (hvar x0 hx0) (hvarHat x0 hx0) k
      (hxHat_eq k)
  have hx0_xStar_sq : ‖x0 - xStar‖ ^ 2 ≤ 4 * D ^ 2 := by
    have hx0_d : ‖x0 - y‖ ≤ D := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx0
    have hxs_d : ‖xStar - y‖ ≤ D := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hxStar_ball
    have htri : ‖x0 - xStar‖ ≤ 2 * D :=
      (norm_sub_le_norm_sub_add_norm_sub x0 y xStar).trans (by rw [norm_sub_rev y xStar]; linarith)
    nlinarith [norm_nonneg (x0 - xStar)]
  have hx_M : ∀ k, ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ ≤ M := fun k ↦ by
    have hint_k := almostSureSequenceLemma_integral_le (ℱ := ℱ)
      (a := fun j ω ↦ ‖x j ω - xStar‖ ^ 2) (c := fun j ↦ C_val * η j) (d := fun j ↦ C_val * η j)
      (a0 := ‖x0 - xStar‖ ^ 2) (fun j ↦ ((hx_adp j).sub stronglyMeasurable_const).norm.pow 2)
      (fun j ↦ (hx_L2 j).integrable_norm_pow (by norm_num))
      (ae_of_all _ fun ω ↦ rfl) (sq_nonneg _)
      (fun j ↦ mul_nonneg hC_pos.le (hη_nn j)) (hη_sum.mul_left C_val)
      (fun j ↦ mul_nonneg hC_pos.le (hη_nn j)) (hη_sum.mul_left C_val)
      (fun j ↦ by
        filter_upwards [iseg_dseg_sq_dist_condExp_le hle1 hle2 hF_meas hmono hlip hxStar hγHat_pos
          hγ_pos hγHat_le hi hiHat x0 (hunb x0 hx0) (hunbHat x0 hx0) (hvar x0 hx0)
          (hvarHat x0 hx0) j] with ω hω
        have : 0 ≤ (4 / 3 : ℝ) * γ j * γHat j * ‖F (x j ω)‖ ^ 2 := by
          have := hγ_pos j; have := hγHat_pos j; positivity
        dsimp only [C_val, C2, C1, η] at hω ⊢; linarith) k
    rw [show ∑' j : ℕ, C_val * η j = C_val * S_η from tsum_mul_left] at hint_k
    exact hint_k.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have hxHat_M : ∀ k, ∫ ω, ‖xHat k ω - xStar‖ ^ 2 ∂μ ≤ C_val * (1 + M) := fun k ↦ by
    have hrhs_int : Integrable (fun ω ↦ C2 * (1 + ‖x k ω - xStar‖ ^ 2)) μ :=
      ((integrable_const (1 : ℝ)).add ((hx_L2 k).integrable_norm_pow (by norm_num))).const_mul C2
    have hle := integral_mono_ae integrable_condExp hrhs_int (hmom k).1
    have hce := integral_condExp (μ := μ) (m := ℱ k) (ℱ.le k) (f := fun ω ↦ ‖xHat k ω - xStar‖ ^ 2)
    rw [hce, integral_const_mul, integral_add (integrable_const (1 : ℝ))
      ((hx_L2 k).integrable_norm_pow (by norm_num)), integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hle
    have h1M : 1 + ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ ≤ 1 + M := by linarith [hx_M k]
    exact hle.trans ((mul_le_mul_of_nonneg_left h1M (by linarith)).trans
      (mul_le_mul_of_nonneg_right hC2_le (by positivity)))
  obtain ⟨hR_int, hS_int, hΔ_int, hR_le, hS_eq, hΔ_le⟩ :=
    iseg_dseg_residual_and_martingale_le hle1 hle2 hF_meas hlip hγ_pos hγHat_pos hγ_sq hγ_γHat_sq
      hiHat hxHat_adp hx_L2 hxHat_L2 (hunb x0 hx0) (hunbHat x0 hx0) (hvar x0 hx0)
      (hvarHat x0 hx0) hC_pos hC1_le hM_nn hx_M hxHat_M (fun k ↦ (hmom k).2.1)
      (fun k ↦ (hmom k).2.2) N
  let G := fun k ω' ↦ F_samp (iSeq k ω') (x k ω')
  let GHat := fun k ω' ↦ F_samp (iHatSeq k ω') (xHat k ω')
  let Δ := fun k ω' ↦ F (xHat k ω') - GHat k ω'
  let fR : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range (N + 1),
    ((γ k) ^ 2 / 2 * ‖GHat k ω‖ ^ 2 - γ k * γHat k * inner ℝ (GHat k ω) (G k ω))
  let fS : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range (N + 1), γ k * inner ℝ (Δ k ω) (xHat k ω - xStar)
  let fD : Ω → ℝ := fun ω ↦ (2 * D) * ‖∑ k ∈ Finset.range (N + 1), γ k • Δ k ω‖
  have hfR_int : Integrable fR μ := hR_int
  have hfS_int : Integrable fS μ := hS_int
  have hfD_int : Integrable fD μ := hΔ_int.const_mul (2 * D)
  have hpt : ∀ ω, Y ω ≤ (∑ k ∈ Finset.range (N + 1), γ k)⁻¹ *
      (((2 * D ^ 2 + fR ω) + fS ω) + fD ω) := fun ω ↦
    iseg_dseg_pointwise_gap_sum_le hmono hγ_pos iSeq iHatSeq hx0 hxStar_ball N ω rfl
      (fun k ↦ hxHat_eq k ω) (fun k ↦ hx_succ_eq k ω)
  have hconst_int : Integrable (fun _ : Ω ↦ 2 * D ^ 2) μ := integrable_const _
  have hm := integral_mono hY_int
    (((((hconst_int.add hfR_int).add hfS_int).add hfD_int).const_mul _)) hpt
  simp only [Pi.add_apply] at hm
  rw [integral_const_mul,
    integral_add (f := fun ω ↦ 2 * D ^ 2 + fR ω + fS ω) (g := fD)
      ((hconst_int.add hfR_int).add hfS_int) hfD_int,
    integral_add (f := fun ω ↦ 2 * D ^ 2 + fR ω) (g := fS)
      (hconst_int.add hfR_int) hfS_int,
    integral_add (f := fun _ : Ω ↦ 2 * D ^ 2) (g := fR) hconst_int hfR_int,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hm
  have hfD_le : ∫ ω, fD ω ∂μ ≤ (2 * D) * Real.sqrt ((A * C_val * (1 + M) + σ ^ 2) * S_γ) := by
    rw [show ∫ ω, fD ω ∂μ = (2 * D) * ∫ ω, ‖∑ k ∈ Finset.range (N + 1), γ k • Δ k ω‖ ∂μ from
      integral_const_mul _ _]
    exact mul_le_mul_of_nonneg_left hΔ_le (by positivity)
  have hsum_le : 2 * D ^ 2 + ∫ ω, fR ω ∂μ + ∫ ω, fS ω ∂μ + ∫ ω, fD ω ∂μ ≤ C_gap := by
    have hR : ∫ ω, fR ω ∂μ ≤ C_val * (1 + M) * S_η := hR_le
    have hS : ∫ ω, fS ω ∂μ = 0 := hS_eq
    dsimp only [C_gap]; linarith only [hR, hS, hfD_le]
  exact (hm.trans (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hΓ_pos.le))).trans_eq
    (inv_mul_eq_div _ _)

private lemma summable_rpow_neg_sq {γ0 a : ℝ} (ha : 1 / 2 < a) :
    Summable (fun k : ℕ ↦ (γ0 * (k + 1 : ℝ) ^ (-a)) ^ 2) := by
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (by linarith : -(2 * a) < -1))
  refine (hs.mul_left (γ0 ^ 2)).congr fun k ↦ ?_
  rw [mul_pow, ← Real.rpow_natCast ((k + 1 : ℝ) ^ (-a)) 2, ← Real.rpow_mul (by positivity)]
  push_cast; ring_nf

private lemma summable_rpow_neg_mul_sq {γ0 γHat0 a b : ℝ} (hab2 : 1 < a + 2 * b) :
    Summable (fun k : ℕ ↦ (γ0 * (k + 1 : ℝ) ^ (-a)) * (γHat0 * (k + 1 : ℝ) ^ (-b)) ^ 2) := by
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (by linarith : -(a + 2 * b) < -1))
  refine (hs.mul_left (γ0 * γHat0 ^ 2)).congr fun k ↦ ?_
  have hpow : (k + 1 : ℝ) ^ (-(a + 2 * b)) = (k + 1 : ℝ) ^ (-a) * ((k + 1 : ℝ) ^ (-b)) ^ 2 := by
    rw [← Real.rpow_natCast ((k + 1 : ℝ) ^ (-b)) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity)]
    congr 1; push_cast; ring
  push_cast; rw [hpow]; ring

/-- Verification that polynomial step sizes `γ k = γ0 * (k + 1) ^ (-a)` and
`γHat k = γHat0 * (k + 1) ^ (-b)` with `1 / 2 < a < 1`, `a + b ≤ 1`, `1 < a + 2 * b`, and
`0 < γ0 ≤ γHat0 < 1 / (3 * max L (Real.sqrt A))` satisfy all `(DSEG)` conditions. -/
theorem dseg_poly_stepSizes_satisfy_dseg {L A γ0 γHat0 a b : ℝ} (ha_lo : 1 / 2 < a) (ha_hi : a < 1)
    (hab_sum : a + b ≤ 1) (hab2 : 1 < a + 2 * b) (hγ0_pos : 0 < γ0) (hγ0_le : γ0 ≤ γHat0)
    (hγHat0_lt : γHat0 < 1 / (3 * max L (Real.sqrt A))) :
    let γ : ℕ → ℝ := fun k ↦ γ0 * (k + 1 : ℝ) ^ (-a)
    let γHat : ℕ → ℝ := fun k ↦ γHat0 * (k + 1 : ℝ) ^ (-b)
    (∀ k, 0 < γ k) ∧ (∀ k, γ k ≤ γHat k) ∧ (∀ k, γHat k < 1 / (3 * max L (Real.sqrt A))) ∧
      ¬ Summable (fun k ↦ γ k * γHat k) ∧
      Summable (fun k ↦ (γ k) ^ 2) ∧ Summable (fun k ↦ γ k * (γHat k) ^ 2) := by
  intro γ γHat
  have hb_pos : 0 < b := by linarith
  have hγHat0_pos : 0 < γHat0 := lt_of_lt_of_le hγ0_pos hγ0_le
  refine ⟨fun k ↦ mul_pos hγ0_pos (Real.rpow_pos_of_pos (by positivity) _), fun k ↦ ?_,
    fun k ↦ ?_, ?_, summable_rpow_neg_sq ha_lo, summable_rpow_neg_mul_sq hab2⟩
  · have hpow := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ k + 1)
      (by linarith : -a ≤ -b)
    exact mul_le_mul hγ0_le hpow (Real.rpow_nonneg (by positivity) _) hγHat0_pos.le
  · have hpow : (k + 1 : ℝ) ^ (-b) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ k + 1)
        (by linarith)
    exact (mul_le_of_le_one_right hγHat0_pos.le hpow).trans_lt hγHat0_lt
  · intro hsum
    have hdiv : Summable (fun k : ℕ ↦ 1 / (k + 1 : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
        (hsum.mul_left (γ0 * γHat0)⁻¹)
      have hpow_le := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ k + 1)
        (by linarith : (-1 : ℝ) ≤ -(a + b))
      rw [Real.rpow_neg_one, ← one_div] at hpow_le
      have hprod_eq : γ k * γHat k = (γ0 * γHat0) * (k + 1 : ℝ) ^ (-(a + b)) := by
        dsimp only [γ, γHat]
        rw [show -(a + b) = -a + -b by ring, Real.rpow_add (by positivity)]; ring
      rwa [hprod_eq, ← mul_assoc, inv_mul_cancel₀ (mul_pos hγ0_pos hγHat0_pos).ne', one_mul]
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp (by
      simpa only [one_div, Nat.cast_add, Nat.cast_one] using hdiv))

private lemma rpow_neg_alpha_sum_ge {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (N : ℕ) :
    ((1 - (2 : ℝ) ^ (-(1 - a))) / (1 - a)) * (N + 1 : ℝ) ^ (1 - a) ≤
      ∑ k ∈ Finset.range (N + 1), (k + 1 : ℝ) ^ (-a) := by
  have h1ma : 0 < 1 - a := sub_pos.mpr ha1
  have hstep : ∀ k : ℕ, ((k + 2 : ℝ) ^ (1 - a) - (k + 1 : ℝ) ^ (1 - a)) ≤
      (1 - a) * (k + 1 : ℝ) ^ (-a) := fun k ↦ by
    have ha_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - a)) (Set.Icc (k + 1 : ℝ) (k + 2 : ℝ)) :=
      fun t ht ↦ (Real.continuousAt_rpow_const t (1 - a)
        (Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo (k + 1 : ℝ) (k + 2 : ℝ),
        HasDerivAt (fun s : ℝ ↦ s ^ (1 - a)) ((1 - a) * t ^ (-a)) t := fun t ht ↦ by
      simpa [show (1 - a) - 1 = -a by ring] using
        Real.hasDerivAt_rpow_const (p := 1 - a) (Or.inl (lt_trans ha_pos ht.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (1 - a))
      (fun t ↦ (1 - a) * t ^ (-a)) (by linarith : (k + 1 : ℝ) < k + 2) hcont hderiv
    rw [show (k + 2 : ℝ) - (k + 1 : ℝ) = 1 by ring, div_one] at hslope
    have hrpow_le := Real.rpow_le_rpow_of_nonpos ha_pos hc.1.le (by linarith : -a ≤ 0)
    have hmul := mul_le_mul_of_nonneg_left hrpow_le h1ma.le
    linarith
  have hsum : (N + 2 : ℝ) ^ (1 - a) - 1 ≤
      (1 - a) * ∑ k ∈ Finset.range (N + 1), (k + 1 : ℝ) ^ (-a) := by
    rw [Finset.mul_sum]
    have htel := Finset.sum_range_sub (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (1 - a))) (N + 1)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, Real.one_rpow] at htel
    rw [show ((N : ℝ) + 1 + 1) = (N + 2 : ℝ) by ring] at htel
    calc (N + 2 : ℝ) ^ (1 - a) - 1
        = ∑ k ∈ Finset.range (N + 1), ((k + 2 : ℝ) ^ (1 - a) - (k + 1 : ℝ) ^ (1 - a)) := by
          rw [← htel]; exact Finset.sum_congr rfl fun k _ ↦ by ring_nf
      _ ≤ ∑ k ∈ Finset.range (N + 1), (1 - a) * (k + 1 : ℝ) ^ (-a) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
  have h2_le : (1 : ℝ) ≤ (2 : ℝ) ^ (-(1 - a)) * (N + 2 : ℝ) ^ (1 - a) := by
    have hpow := Real.rpow_le_rpow (by norm_num) (by linarith : (2 : ℝ) ≤ N + 2) h1ma.le
    calc (1 : ℝ) = (2 : ℝ) ^ (-(1 - a)) * (2 : ℝ) ^ (1 - a) := by
          rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
      _ ≤ (2 : ℝ) ^ (-(1 - a)) * (N + 2 : ℝ) ^ (1 - a) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by norm_num) _)
  have h1m2_pos : 0 < 1 - (2 : ℝ) ^ (-(1 - a)) := by
    have hlt := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (by linarith : -(1 - a) < 0)
    linarith
  have hNp1_le := Real.rpow_le_rpow (by positivity) (by linarith : (N + 1 : ℝ) ≤ N + 2) h1ma.le
  have hmul : (1 - (2 : ℝ) ^ (-(1 - a))) * (N + 1 : ℝ) ^ (1 - a) ≤
      (1 - a) * ∑ k ∈ Finset.range (N + 1), (k + 1 : ℝ) ^ (-a) :=
    (mul_le_mul_of_nonneg_left hNp1_le h1m2_pos.le).trans (le_trans (by linarith) hsum)
  rw [div_mul_eq_mul_div, div_le_iff₀ h1ma]; linarith

/-- Polynomial step-size specialization of `iseg_dseg_restricted_gap`: for
`γ k = γ0 * (k + 1) ^ (-a)` and `γHat k = γHat0 * (k + 1) ^ (-b)` with `1 / 2 < a < 1`,
`1 < a + 2 * b`, and `0 < γHat0 ≤ 1 / (3 * L)` (in particular under `a + b ≤ 1`), the expected
restricted gap decays at the explicit rate `O((N + 1) ^ (-(1 - a)))` and `O(N ^ (-(1 - a)))`. -/
theorem iseg_dseg_restricted_gap_poly {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ℱ ℱHat : Filtration ℕ mΩ}
    (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {F : E → E} {F_samp : ι → E → E} {L A σ : ℝ} (hF_meas : ∀ i, Measurable (F_samp i))
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F) (hlip : IsLipschitzOn Set.univ L F)
    {y xStar : E} {D : ℝ} (hD : 0 < D) (hxStar : IsMintyVIPSol Set.univ F xStar)
    (hxStar_ball : xStar ∈ Metric.closedBall y D)
    {γ0 γHat0 a b : ℝ} (ha_lo : 1 / 2 < a) (ha_hi : a < 1) (hab2 : 1 < a + 2 * b)
    (hγ0_pos : 0 < γ0) (hγHat0_pos : 0 < γHat0) (hγHat0_le : γHat0 ≤ 1 / (3 * L))
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k))
    (hunb : ∀ x0 ∈ Metric.closedBall y D, IsUnbiasedOracle μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp
        (fun k ↦ γHat0 * (k + 1 : ℝ) ^ (-b)) (fun k ↦ γ0 * (k + 1 : ℝ) ^ (-a))
        iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : ∀ x0 ∈ Metric.closedBall y D, IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp
        (fun k ↦ γHat0 * (k + 1 : ℝ) ^ (-b)) (fun k ↦ γ0 * (k + 1 : ℝ) ^ (-a))
        iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : ∀ x0 ∈ Metric.closedBall y D, HasGeneralizedVarianceBound μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp
        (fun k ↦ γHat0 * (k + 1 : ℝ) ^ (-b)) (fun k ↦ γ0 * (k + 1 : ℝ) ^ (-a))
        iSeq iHatSeq (fun _ ↦ x0)) iSeq xStar A σ)
    (hvarHat : ∀ x0 ∈ Metric.closedBall y D, HasGeneralizedVarianceBound μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp
        (fun k ↦ γHat0 * (k + 1 : ℝ) ^ (-b)) (fun k ↦ γ0 * (k + 1 : ℝ) ^ (-a))
        iSeq iHatSeq (fun _ ↦ x0)) iHatSeq xStar A σ) :
    let γ : ℕ → ℝ := fun k ↦ γ0 * (k + 1 : ℝ) ^ (-a)
    let γHat : ℕ → ℝ := fun k ↦ γHat0 * (k + 1 : ℝ) ^ (-b)
    ∃ C > 0, ∀ x0 ∈ Metric.closedBall y D,
      let xHat := segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0)
      (∀ N : ℕ,
        Integrable (fun ω ↦ ballGap Set.univ F y D (weightedAvg γ (fun k ↦ xHat k ω) N)) μ ∧
        ∫ ω, ballGap Set.univ F y D (weightedAvg γ (fun k ↦ xHat k ω) N) ∂μ ≤
          C * (N + 1 : ℝ) ^ (-(1 - a))) ∧
      ((fun N : ℕ ↦ ∫ ω, ballGap Set.univ F y D (weightedAvg γ (fun k ↦ xHat k ω) N) ∂μ) =O[atTop]
        fun N : ℕ ↦ (N : ℝ) ^ (-(1 - a))) := by
  intro γ γHat
  have ha0 : 0 < a := by linarith
  have h1ma : 0 < 1 - a := sub_pos.mpr ha_hi
  have hb_pos : 0 < b := by linarith
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ mul_pos hγ0_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hγHat_pos : ∀ k, 0 < γHat k := fun k ↦
    mul_pos hγHat0_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hγHat_le : ∀ k, γHat k ≤ 1 / (3 * L) := fun k ↦ by
    have hpow : (k + 1 : ℝ) ^ (-b) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ k + 1)
        (by linarith)
    exact (mul_le_of_le_one_right hγHat0_pos.le hpow).trans hγHat0_le
  obtain ⟨C0, hC0_pos, hC0⟩ := iseg_dseg_restricted_gap hle1 hle2 hF_meas hmono hlip hD hxStar
    hxStar_ball hγ_pos hγHat_pos hγHat_le (summable_rpow_neg_sq ha_lo)
    (summable_rpow_neg_mul_sq hab2) hi hiHat hunb hunbHat hvar hvarHat
  let c0 : ℝ := γ0 * ((1 - (2 : ℝ) ^ (-(1 - a))) / (1 - a))
  have hc0_pos : 0 < c0 := by
    have hlt := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (by linarith : -(1 - a) < 0)
    dsimp only [c0]; positivity
  refine ⟨C0 / c0, div_pos hC0_pos hc0_pos, fun x0 hx0 ↦ ?_⟩
  have hrate : ∀ N : ℕ,
      let xHat := segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0)
      Integrable (fun ω ↦ ballGap Set.univ F y D (weightedAvg γ (fun k ↦ xHat k ω) N)) μ ∧
      ∫ ω, ballGap Set.univ F y D (weightedAvg γ (fun k ↦ xHat k ω) N) ∂μ ≤
        (C0 / c0) * (N + 1 : ℝ) ^ (-(1 - a)) := fun N ↦ by
    obtain ⟨hInt, hle⟩ := hC0 x0 hx0 N
    refine ⟨hInt, hle.trans ?_⟩
    have hsum_ge : c0 * (N + 1 : ℝ) ^ (1 - a) ≤ ∑ k ∈ Finset.range (N + 1), γ k := by
      have h0 := mul_le_mul_of_nonneg_left (rpow_neg_alpha_sum_ge ha0 ha_hi N) hγ0_pos.le
      have heq : ∑ k ∈ Finset.range (N + 1), γ k =
          γ0 * ∑ k ∈ Finset.range (N + 1), (k + 1 : ℝ) ^ (-a) := by
        dsimp only [γ]; rw [Finset.mul_sum]
      rw [heq]; dsimp only [c0]; linarith
    have hc_pos : 0 < c0 * (N + 1 : ℝ) ^ (1 - a) :=
      mul_pos hc0_pos (Real.rpow_pos_of_pos (by positivity) _)
    calc C0 / ∑ k ∈ Finset.range (N + 1), γ k
        ≤ C0 / (c0 * (N + 1 : ℝ) ^ (1 - a)) :=
          div_le_div_of_nonneg_left hC0_pos.le hc_pos hsum_ge
      _ = (C0 / c0) * (N + 1 : ℝ) ^ (-(1 - a)) := by
          rw [Real.rpow_neg (by positivity)]; ring
  refine ⟨hrate, ?_⟩
  rw [Asymptotics.isBigO_iff']
  refine ⟨C0 / c0, div_pos hC0_pos hc0_pos, eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let xHat := segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
    F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0)
  have hxStar_zero : F xStar = 0 :=
    eq_zero_of_isMintyVIPSol_univ hxStar (hlip.continuousOn.continuousAt Filter.univ_mem)
  have hpt_nn : ∀ ω, 0 ≤ ballGap Set.univ F y D (weightedAvg γ (fun k ↦ xHat k ω) N) :=
    fun ω ↦ by
      have hbdd :=
        (bddAbove_ballGap_univ hlip hD.le y (weightedAvg γ (fun k ↦ xHat k ω) N)).1
      have h0 := inner_le_restrictedGap (X := Set.univ) (Z := Metric.closedBall y D)
        (F := F) (x := weightedAvg γ (fun k ↦ xHat k ω) N) ⟨Set.mem_univ _, hxStar_ball⟩ hbdd
      rwa [hxStar_zero, inner_zero_left] at h0
  have hgap_nn := integral_nonneg_of_ae (ae_of_all μ hpt_nn)
  dsimp only [xHat] at hgap_nn
  have hpow_le := Real.rpow_le_rpow_of_nonpos hN_pos (by linarith : (N : ℝ) ≤ N + 1)
    (by linarith : -(1 - a) ≤ 0)
  rw [Real.norm_of_nonneg hgap_nn, Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
  exact (hrate N).2.trans (mul_le_mul_of_nonneg_left hpow_le (div_pos hC0_pos hc0_pos).le)

/-- Specialization of `iseg_dseg_restricted_gap` to `EuclideanSpace ℝ (Fin d)`. -/
theorem iseg_dseg_restricted_gap_euclidean {d : ℕ} {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ℱ ℱHat : Filtration ℕ mΩ}
    (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F_samp : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L A σ : ℝ}
    (hF_meas : ∀ i, Measurable (F_samp i))
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F) (hlip : IsLipschitzOn Set.univ L F)
    {y xStar : EuclideanSpace ℝ (Fin d)} {D : ℝ} (hD : 0 < D)
    (hxStar : IsMintyVIPSol Set.univ F xStar) (hxStar_ball : xStar ∈ Metric.closedBall y D)
    {γHat γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγHat_pos : ∀ k, 0 < γHat k)
    (hγHat_le : ∀ k, γHat k ≤ 1 / (3 * L)) (hγ_sq : Summable (fun k ↦ (γ k) ^ 2))
    (hγ_γHat_sq : Summable (fun k ↦ γ k * (γHat k) ^ 2))
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k))
    (hunb : ∀ x0 ∈ Metric.closedBall y D, IsUnbiasedOracle μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp γHat γ
        iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : ∀ x0 ∈ Metric.closedBall y D, IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp γHat γ
        iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : ∀ x0 ∈ Metric.closedBall y D, HasGeneralizedVarianceBound μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp γHat γ
        iSeq iHatSeq (fun _ ↦ x0)) iSeq xStar A σ)
    (hvarHat : ∀ x0 ∈ Metric.closedBall y D, HasGeneralizedVarianceBound μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp γHat γ
        iSeq iHatSeq (fun _ ↦ x0)) iHatSeq xStar A σ) :
    ∃ C > 0, ∀ x0 ∈ Metric.closedBall y D, ∀ N : ℕ,
      let xHat := segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0)
      Integrable (fun ω ↦ ballGap Set.univ F y D (weightedAvg γ (fun k ↦ xHat k ω) N)) μ ∧
      ∫ ω, ballGap Set.univ F y D (weightedAvg γ (fun k ↦ xHat k ω) N) ∂μ ≤
        C / ∑ k ∈ Finset.range (N + 1), γ k :=
  iseg_dseg_restricted_gap hle1 hle2 hF_meas hmono hlip hD hxStar hxStar_ball hγ_pos hγHat_pos
    hγHat_le hγ_sq hγ_γHat_sq hi hiHat hunb hunbHat hvar hvarHat

/-- Specialization of `iseg_dseg_restricted_gap_poly` to `EuclideanSpace ℝ (Fin d)`. -/
theorem iseg_dseg_restricted_gap_poly_euclidean {d : ℕ} {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ℱ ℱHat : Filtration ℕ mΩ}
    (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F_samp : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L A σ : ℝ}
    (hF_meas : ∀ i, Measurable (F_samp i))
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F) (hlip : IsLipschitzOn Set.univ L F)
    {y xStar : EuclideanSpace ℝ (Fin d)} {D : ℝ} (hD : 0 < D)
    (hxStar : IsMintyVIPSol Set.univ F xStar) (hxStar_ball : xStar ∈ Metric.closedBall y D)
    {γ0 γHat0 a b : ℝ} (ha_lo : 1 / 2 < a) (ha_hi : a < 1) (hab2 : 1 < a + 2 * b)
    (hγ0_pos : 0 < γ0) (hγHat0_pos : 0 < γHat0) (hγHat0_le : γHat0 ≤ 1 / (3 * L))
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k))
    (hunb : ∀ x0 ∈ Metric.closedBall y D, IsUnbiasedOracle μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp
        (fun k ↦ γHat0 * (k + 1 : ℝ) ^ (-b)) (fun k ↦ γ0 * (k + 1 : ℝ) ^ (-a))
        iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : ∀ x0 ∈ Metric.closedBall y D, IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp
        (fun k ↦ γHat0 * (k + 1 : ℝ) ^ (-b)) (fun k ↦ γ0 * (k + 1 : ℝ) ^ (-a))
        iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : ∀ x0 ∈ Metric.closedBall y D, HasGeneralizedVarianceBound μ ℱ F F_samp
      (segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp
        (fun k ↦ γHat0 * (k + 1 : ℝ) ^ (-b)) (fun k ↦ γ0 * (k + 1 : ℝ) ^ (-a))
        iSeq iHatSeq (fun _ ↦ x0)) iSeq xStar A σ)
    (hvarHat : ∀ x0 ∈ Metric.closedBall y D, HasGeneralizedVarianceBound μ ℱHat F F_samp
      (segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ F_samp
        (fun k ↦ γHat0 * (k + 1 : ℝ) ^ (-b)) (fun k ↦ γ0 * (k + 1 : ℝ) ^ (-a))
        iSeq iHatSeq (fun _ ↦ x0)) iHatSeq xStar A σ) :
    let γ : ℕ → ℝ := fun k ↦ γ0 * (k + 1 : ℝ) ^ (-a)
    let γHat : ℕ → ℝ := fun k ↦ γHat0 * (k + 1 : ℝ) ^ (-b)
    ∃ C > 0, ∀ x0 ∈ Metric.closedBall y D,
      let xHat := segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        F_samp γHat γ iSeq iHatSeq (fun _ ↦ x0)
      (∀ N : ℕ,
        Integrable (fun ω ↦ ballGap Set.univ F y D (weightedAvg γ (fun k ↦ xHat k ω) N)) μ ∧
        ∫ ω, ballGap Set.univ F y D (weightedAvg γ (fun k ↦ xHat k ω) N) ∂μ ≤
          C * (N + 1 : ℝ) ^ (-(1 - a))) ∧
      ((fun N : ℕ ↦ ∫ ω, ballGap Set.univ F y D (weightedAvg γ (fun k ↦ xHat k ω) N) ∂μ) =O[atTop]
        fun N : ℕ ↦ (N : ℝ) ^ (-(1 - a))) :=
  iseg_dseg_restricted_gap_poly hle1 hle2 hF_meas hmono hlip hD hxStar hxStar_ball
    ha_lo ha_hi hab2 hγ0_pos hγHat0_pos hγHat0_le hi hiHat hunb hunbHat hvar hvarHat

end GapConvergence

end Papers.arxiv_2608_06182
