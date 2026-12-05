module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balazs Hoffmann, Miklos Rasonyi,
   "Exponential investors with weakly mean-reverting prices", arXiv:2610.08631 (v1),
   https://arxiv.org/abs/2610.08631v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08631.EntropyDuality
public import Papers.arxiv_2610_08631.LowerBound

import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Optimal Certainty-Equivalent Growth Rate for Weak Mean Reversion (Sections 3 and 10)

This module completes the formalization of Theorem 3.1 (`\label{thm:3.1}`, equations (3.1)–(3.4))
and Section 10 (equation (10.1)) of Balázs Hoffmann and Miklós Rásonyi,
*"Exponential investors with weakly mean-reverting prices"* (`arXiv:2610.08631v1`), under
standard Lean axioms.

## Main Results

* `Papers.arxiv_2610_08631.liminf_neg_log_exp_moment_ge`: lower bound
  $\liminf_{T \to \infty} (-\log \mathbb{E}[\exp(-V_T^{\beta,\varepsilon})]) / T^{2\beta+1} > 0$
  from Section 10 (equation (10.1)).
* `Papers.arxiv_2610_08631.thm_3_1_i`, `Papers.arxiv_2610_08631.thm_3_1_ii`,
  `Papers.arxiv_2610_08631.thm_3_1_iii`,
  `Papers.arxiv_2610_08631.thm_3_1_optimal_certainty_equivalent_growth`: the three parts and
  combined statement of Theorem 3.1, proving that $c_T \le C T^{2\beta+1}$,
  every admissible family satisfies $C(\mathbb{H}) \le 2\beta + 1$, the smoothed-power strategy
  $H^{\beta,\varepsilon,T}$ is admissible for all $T \ge 1$, and
  $C(\mathbb{H}^{\beta,\varepsilon}) = 2\beta + 1$.
* `Papers.arxiv_2610_08631.canonicalWiener_witness_exists`: non-vacuity instantiation on the
  canonical glued Wiener space `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_08631

section SectionTen

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Section 10: from $\mathbb{E}[\exp(-V_T^{\beta,\varepsilon})] \le
C \exp(-b T^{2\beta+1})$ for large $T$ (10.1), the normalized log-moment satisfies
$\liminf_{T \to \infty} (-\log \mathbb{E}[\exp(-V_T^{\beta,\varepsilon})]) / T^{2\beta+1} > 0$. -/
theorem liminf_neg_log_exp_moment_ge
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcB : ∀ ω, Continuous (fun t ↦ B t ω))
    {α β ε μ : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε) (hμ : μ ≠ 0) :
    let θ := marketPriceOfRisk α β μ (weakMeanRevFactor α β B)
    let H : ℝ≥0 → ℝ≥0 → Ω → ℝ :=
      fun T ↦ candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))
    (0 : EReal) < Filter.liminf (fun T : ℝ≥0 ↦
      ((-Real.log (∫ ω, Real.exp (-gainsProcess hB θ T (H T) T ω) ∂P) /
        (T : ℝ) ^ (2 * β + 1) : ℝ) : EReal)) atTop := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  dsimp only
  let θ := marketPriceOfRisk α β μ (weakMeanRevFactor α β B)
  let H : ℝ≥0 → ℝ≥0 → Ω → ℝ :=
    fun T ↦ candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))
  let f (T : ℝ≥0) : ℝ := -Real.log (∫ ω, Real.exp (-gainsProcess hB θ T (H T) T ω) ∂P)
  obtain ⟨C, b, T₀, hC, hb, hT₀, hexp⟩ := exp_moment_upper hα hβ0 hβ1 hε hμ
  have h_tend : Tendsto (fun T : ℝ≥0 ↦ Real.log C / (T : ℝ) ^ (2 * β + 1)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun T : ℝ≥0 ↦ (T : ℝ) ^ (2 * β + 1)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < 2 * β + 1)).comp
        (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    exact tendsto_const_nhds.div_atTop hpow
  have hev_ge : ∀ᶠ T : ℝ≥0 in atTop,
      ((b / 2 : ℝ) : EReal) ≤ ((f T / (T : ℝ) ^ (2 * β + 1) : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop ⟨T₀, zero_le_one.trans hT₀⟩,
      h_tend.eventually (gt_mem_nhds (half_pos hb))] with T hT_ge h_small
    have hT : T₀ ≤ (T : ℝ) := hT_ge
    have hT1 : 1 ≤ (T : ℝ) := hT₀.trans hT
    have hT_pos : 0 < (T : ℝ) := zero_lt_one.trans_le hT1
    have hT_pow_pos : 0 < (T : ℝ) ^ (2 * β + 1) := Real.rpow_pos_of_pos hT_pos _
    obtain ⟨hint, hbound⟩ := hexp hB hcB T hT
    have hint_pos : 0 < ∫ ω, Real.exp (-gainsProcess hB θ T (H T) T ω) ∂P :=
      (integral_pos_iff_support_of_nonneg (fun _ ↦ Real.exp_nonneg _) hint).mpr
        (by
          have hsupp : Function.support (fun ω ↦ Real.exp (-gainsProcess hB θ T (H T) T ω)) =
              univ := by
            ext ω; simp [(Real.exp_pos _).ne']
          rw [hsupp, measure_univ]; exact zero_lt_one)
    have hlog_le : Real.log (∫ ω, Real.exp (-gainsProcess hB θ T (H T) T ω) ∂P) ≤
        Real.log C - b * (T : ℝ) ^ (2 * β + 1) := by
      have h1 := Real.log_le_log hint_pos hbound
      rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith
    have hf_ge : b * (T : ℝ) ^ (2 * β + 1) - Real.log C ≤ f T := by
      dsimp only [f]; linarith
    have hratio : b - Real.log C / (T : ℝ) ^ (2 * β + 1) ≤ f T / (T : ℝ) ^ (2 * β + 1) := by
      rw [le_div_iff₀ hT_pow_pos, sub_mul, div_mul_cancel₀ _ hT_pow_pos.ne']
      exact hf_ge
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hlim_ge : ((b / 2 : ℝ) : EReal) ≤
      Filter.liminf (fun T : ℝ≥0 ↦ ((f T / (T : ℝ) ^ (2 * β + 1) : ℝ) : EReal)) atTop :=
    le_liminf_of_le (by isBoundedDefault) hev_ge
  exact lt_of_lt_of_le (EReal.coe_pos.mpr (half_pos hb)) hlim_ge

end SectionTen

section MainTheorem

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Theorem 3.1(i)** (`\label{thm:3.1}`, equations (3.1)–(3.2)): for $0 < \beta < 1$,
$\alpha > 0$, $\mu \ne 0$, there exists $C_{\alpha,\beta,\mu} > 0$ such that
$c_T \le C_{\alpha,\beta,\mu} T^{2\beta+1}$ for all $T \ge 1$, and consequently every
admissible family $\mathbb{H} = \{H^T\}_{T \ge 1}$ satisfies $C(\mathbb{H}) \le 2\beta + 1$. -/
theorem thm_3_1_i {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (μ : ℝ) :
    (∃ C : ℝ, 0 < C ∧ ∀ (Ω' : Type*) (mΩ' : MeasurableSpace Ω') (ℱ' : Filtration ℝ≥0 mΩ')
      (B' : ℝ≥0 → Ω' → ℝ) (P' : Measure Ω') (hB' : IsFilteredPreBrownianReal ℱ' B' P'),
      (∀ ω, Continuous (fun t ↦ B' t ω)) → ∀ T : ℝ≥0, 1 ≤ (T : ℝ) →
      certaintyEquivalent hB' (marketPriceOfRisk α β μ (weakMeanRevFactor α β B')) T ≤
        C * (T : ℝ) ^ (2 * β + 1)) ∧
    (∀ {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ℱ' : Filtration ℝ≥0 mΩ'}
      {B' : ℝ≥0 → Ω' → ℝ} {P' : Measure Ω'} (hB' : IsFilteredPreBrownianReal ℱ' B' P'),
      (∀ ω, Continuous (fun t ↦ B' t ω)) → ∀ {H : ℝ≥0 → ℝ≥0 → Ω' → ℝ},
      (∀ T : ℝ≥0, 1 ≤ (T : ℝ) →
        IsAdmissibleStrategy hB' (marketPriceOfRisk α β μ (weakMeanRevFactor α β B')) T (H T)) →
      certaintyEquivalentOrder hB' (marketPriceOfRisk α β μ (weakMeanRevFactor α β B')) H ≤
        2 * β + 1) :=
  ⟨upper_bound_certaintyEquivalent hα hβ0 hβ1 μ,
   fun hB' hcB' _ hH ↦ upper_bound_certaintyEquivalentOrder hB' hcB' hα hβ0 hβ1 μ hH⟩

/-- **Theorem 3.1(ii)** (`\label{thm:3.1}`, equation (3.3)): for each fixed $\varepsilon > 0$
and every $T \ge 1$, the smoothed-power strategy
$H_t^{\beta,\varepsilon,T} = ((T + 1 - t)^\beta - 1)\varphi_\varepsilon(S_t)$ is admissible
($H^{\beta,\varepsilon,T} \in \mathcal{A}_T$). -/
theorem thm_3_1_ii (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ ω, Continuous (fun t ↦ B t ω)) {α β ε : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hε : 0 < ε) (μ : ℝ) {T : ℝ≥0} (hT1 : 1 ≤ (T : ℝ)) :
    IsAdmissibleStrategy hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T
      (candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))) :=
  (lem_6_1_terminal_wealth_and_admissibility hB hcB hα hβ0 hβ1 hε μ
    (NNReal.coe_pos.mp (zero_lt_one.trans_le hT1))).1

/-- **Theorem 3.1(iii)** (`\label{thm:3.1}`, equation (3.4)): for $0 < \beta < 1$, $\alpha > 0$,
$\mu \ne 0$, and every $\varepsilon > 0$, the admissible family
$\mathbb{H}^{\beta,\varepsilon} = \{H^{\beta,\varepsilon,T}\}_{T \ge 1}$ attains the optimal
certainty-equivalent growth order $C(\mathbb{H}^{\beta,\varepsilon}) = 2\beta + 1$. -/
theorem thm_3_1_iii (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ ω, Continuous (fun t ↦ B t ω)) {α β ε : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hε : 0 < ε) {μ : ℝ} (hμ : μ ≠ 0) :
    certaintyEquivalentOrder hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B))
      (fun T ↦ candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))) =
      2 * β + 1 := by
  let θ := marketPriceOfRisk α β μ (weakMeanRevFactor α β B)
  let H : ℝ≥0 → ℝ≥0 → Ω → ℝ :=
    fun T ↦ candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))
  let S_ord : Set ℝ := {ϑ : ℝ | 0 < ϑ ∧
    (0 : EReal) < Filter.liminf (fun T : ℝ≥0 ↦
      ((-Real.log (∫ ω, Real.exp (-gainsProcess hB θ T (H T) T ω) ∂P) /
        (T : ℝ) ^ ϑ : ℝ) : EReal)) atTop}
  have hadm : ∀ T : ℝ≥0, 1 ≤ (T : ℝ) → IsAdmissibleStrategy hB θ T (H T) :=
    fun _ hT1 ↦ thm_3_1_ii hB hcB hα hβ0 hβ1 hε μ hT1
  have hub : certaintyEquivalentOrder hB θ H ≤ 2 * β + 1 :=
    upper_bound_certaintyEquivalentOrder hB hcB hα hβ0 hβ1 μ hadm
  have hmem : 2 * β + 1 ∈ S_ord :=
    ⟨by linarith, liminf_neg_log_exp_moment_ge hB hcB hα hβ0 hβ1 hε hμ⟩
  obtain ⟨_, C, _, hC_ub⟩ := entropy_identity_and_upper_bound hB hcB hα hβ0 hβ1 μ 0
  have hbdd : BddAbove S_ord := by
    refine ⟨2 * β + 1, fun y hy ↦ ?_⟩
    by_contra hy_gt; push Not at hy_gt
    have h_ratio_tend : Tendsto (fun T : ℝ≥0 ↦ C * (T : ℝ) ^ (2 * β + 1 - y)) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = C * 0 by ring]; exact tendsto_const_nhds.mul
        (((tendsto_rpow_neg_atTop (by linarith : 0 < -(2 * β + 1 - y))).comp
          (NNReal.tendsto_coe_atTop.mpr tendsto_id)).congr fun T ↦ by
            simp [Function.comp_apply])
    have hyL := hy.2
    generalize hL : Filter.liminf (fun T : ℝ≥0 ↦
      ((-Real.log (∫ ω, Real.exp (-gainsProcess hB θ T (H T) T ω) ∂P) /
        (T : ℝ) ^ y : ℝ) : EReal)) atTop = L at hyL
    obtain ⟨r, hr0, hrL⟩ : ∃ r : ℝ, 0 < r ∧ (r : EReal) < L := by
      cases L with
      | bot => exact absurd hyL (not_lt_of_ge bot_le)
      | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
      | coe z => have hz := EReal.coe_pos.mp hyL
                 exact ⟨z / 2, half_pos hz, EReal.coe_lt_coe_iff.mpr (half_lt_self hz)⟩
    rw [← hL] at hrL
    obtain ⟨T, hT_gt, hT1, hT_sm⟩ := ((eventually_lt_of_lt_liminf hrL).and
      (((eventually_ge_atTop (1 : ℝ≥0)).mono fun T hT ↦
        (by exact_mod_cast hT : 1 ≤ (T : ℝ))).and
        (h_ratio_tend.eventually (gt_mem_nhds hr0)))).exists
    have hf_le : -Real.log (∫ ω, Real.exp (-gainsProcess hB θ T (H T) T ω) ∂P) ≤
        C * (T : ℝ) ^ (2 * β + 1) :=
      (weak_duality_inequality hB hcB hα hβ0 hβ1 μ T (hadm T hT1)).trans
        (hC_ub Ω mΩ ℱ B P hB hcB T hT1)
    have hT_pos : 0 < (T : ℝ) := zero_lt_one.trans_le hT1
    have hrat : -Real.log (∫ ω, Real.exp (-gainsProcess hB θ T (H T) T ω) ∂P) /
        (T : ℝ) ^ y ≤ C * (T : ℝ) ^ (2 * β + 1 - y) := by
      rwa [div_le_iff₀ (Real.rpow_pos_of_pos hT_pos y), mul_assoc, ← Real.rpow_add hT_pos,
        sub_add_cancel]
    have hgt_r := EReal.coe_lt_coe_iff.mp hT_gt; linarith
  have hlb : 2 * β + 1 ≤ certaintyEquivalentOrder hB θ H := by
    rw [certaintyEquivalentOrder_def]
    exact le_csSup hbdd hmem
  exact le_antisymm hub hlb

/-- **Theorem 3.1 (Optimal order of certainty equivalent growth for sublinear mean reversion)**
(`\label{thm:3.1}`, equations (3.1)–(3.4)):
Assume $0 < \beta < 1$, $\alpha > 0$, $\mu \ne 0$. Then:
(i) $c_T \le C_{\alpha,\beta,\mu} T^{2\beta+1}$ for all $T \ge 1$, and every admissible family
$\mathbb{H} = \{H^T\}_{T \ge 1}$ satisfies $C(\mathbb{H}) \le 2\beta + 1$;
(ii) for each $\varepsilon > 0$ and every $T \ge 1$, $H^{\beta,\varepsilon,T} \in \mathcal{A}_T$;
(iii) the admissible family $\mathbb{H}^{\beta,\varepsilon} = \{H^{\beta,\varepsilon,T}\}_{T \ge 1}$
satisfies $C(\mathbb{H}^{\beta,\varepsilon}) = 2\beta + 1$. -/
theorem thm_3_1_optimal_certainty_equivalent_growth
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcB : ∀ ω, Continuous (fun t ↦ B t ω))
    {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) {μ : ℝ} (hμ : μ ≠ 0) :
    (∃ C : ℝ, 0 < C ∧ ∀ (Ω' : Type*) (mΩ' : MeasurableSpace Ω') (ℱ' : Filtration ℝ≥0 mΩ')
      (B' : ℝ≥0 → Ω' → ℝ) (P' : Measure Ω') (hB' : IsFilteredPreBrownianReal ℱ' B' P'),
      (∀ ω, Continuous (fun t ↦ B' t ω)) → ∀ T : ℝ≥0, 1 ≤ (T : ℝ) →
      certaintyEquivalent hB' (marketPriceOfRisk α β μ (weakMeanRevFactor α β B')) T ≤
        C * (T : ℝ) ^ (2 * β + 1)) ∧
    (∀ {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ℱ' : Filtration ℝ≥0 mΩ'}
      {B' : ℝ≥0 → Ω' → ℝ} {P' : Measure Ω'} (hB' : IsFilteredPreBrownianReal ℱ' B' P'),
      (∀ ω, Continuous (fun t ↦ B' t ω)) → ∀ {H : ℝ≥0 → ℝ≥0 → Ω' → ℝ},
      (∀ T : ℝ≥0, 1 ≤ (T : ℝ) →
        IsAdmissibleStrategy hB' (marketPriceOfRisk α β μ (weakMeanRevFactor α β B')) T (H T)) →
      certaintyEquivalentOrder hB' (marketPriceOfRisk α β μ (weakMeanRevFactor α β B')) H ≤
        2 * β + 1) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ {T : ℝ≥0}, 1 ≤ (T : ℝ) →
      IsAdmissibleStrategy hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T
        (candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B)))) ∧
    (∀ {ε : ℝ}, 0 < ε →
      certaintyEquivalentOrder hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B))
        (fun T ↦ candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))) =
        2 * β + 1) :=
  ⟨upper_bound_certaintyEquivalent hα hβ0 hβ1 μ,
   fun hB' hcB' _ hH ↦ upper_bound_certaintyEquivalentOrder hB' hcB' hα hβ0 hβ1 μ hH,
   fun {_} hε {_} hT1 ↦ thm_3_1_ii hB hcB hα hβ0 hβ1 hε μ hT1,
   fun {_} hε ↦ thm_3_1_iii hB hcB hα hβ0 hβ1 hε hμ⟩

/-- **Canonical Wiener-space non-vacuity witness**: on the glued Wiener space
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` equipped with the natural filtration of
`gluedWienerProcess`, all standing hypotheses of `thm_3_1_optimal_certainty_equivalent_growth`
are jointly satisfied on a nontrivial probability space. -/
theorem canonicalWiener_witness_exists
    {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) {μ : ℝ} (hμ : μ ≠ 0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P),
      Nontrivial Ω ∧
      (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      (∀ {ε : ℝ}, 0 < ε → ∀ {T : ℝ≥0}, 1 ≤ (T : ℝ) →
        IsAdmissibleStrategy hW (marketPriceOfRisk α β μ (weakMeanRevFactor α β W)) T
          (candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β W)))) ∧
      (∀ {ε : ℝ}, 0 < ε →
        certaintyEquivalentOrder hW (marketPriceOfRisk α β μ (weakMeanRevFactor α β W))
          (fun T ↦ candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β W))) =
          2 * β + 1) := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := stdWienerInfinitePi
  let W : ℝ≥0 → Ω → ℝ := gluedWienerProcess
  have hmeas : ∀ t, StronglyMeasurable (W t) := fun t ↦
    (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural W hmeas
  have hW : IsFilteredPreBrownianReal ℱ W P :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hcW : ∀ ω, Continuous (fun t ↦ W t ω) := continuous_gluedWienerProcess
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, W, hW,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f 0 0) h)⟩,
    hcW,
    fun {_} hε {_} hT1 ↦ thm_3_1_ii hW hcW hα hβ0 hβ1 hε μ hT1,
    fun {_} hε ↦ thm_3_1_iii hW hcW hα hβ0 hβ1 hε hμ⟩

end MainTheorem

end Papers.arxiv_2610_08631
