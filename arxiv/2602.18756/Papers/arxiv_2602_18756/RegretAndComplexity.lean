module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jieming Kong, Karthyek Murthy, "Multiunit
   I.I.D. Prophet Inequalities via Extreme Value Asymptotics", arXiv:2602.18756,
   https://arxiv.org/abs/2602.18756. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18756.CompetitiveRatio
public import Papers.arxiv_2602_18756.Defs
public import Papers.arxiv_2602_18756.GammaExpansion
public import Papers.arxiv_2602_18756.Prophet
public import Papers.arxiv_2602_18756.ValueAsymptotics
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Analysis.Asymptotics.RegularlyVaryingSeq
import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.ReversedWeibull
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Cdf

/-!
# Finite-Mean `γ = 1` Regret Refutation and Large-Market Competition Complexity

Completes the CE-vs-DP regret analysis (`thm:regret-ce-dp` refutation at `γ = 1` for the
finite-mean law `logSqParetoMeasure`) and formalizes large-market competition complexity
(`sec:comp-complexity`: `def:cc`, `eq:cc-def`, `prop:cc-frechet`, `eq:cc-frechet`, `eq:cc-large-k`,
and the `γ ≤ 0` distinction between `quantileCompetitionComplexity` and `competitionComplexity`
on `uniformMeasure 0 1`) for `arXiv:2602.18756`.

## Main declarations

- `Papers.arxiv_2602_18756.regret_ce_dp_eq_one_counterexample`: finite-mean `γ = 1` witness
  `logSqParetoMeasure` where `(dpValue μ n 1 - ceValue μ n 1) / evtQuantile μ n → +∞`, refuting
  the unguarded `γ = 1` case of `thm:regret-ce-dp`.
- `Papers.arxiv_2602_18756.competitionComplexity_eq_quantileCompetitionComplexity_frechet`,
  `Papers.arxiv_2602_18756.competitionComplexity_frechet`: closed-form competition complexity in
  the Fréchet regime `γ ∈ (0, 1)` (`prop:cc-frechet`, `eq:cc-frechet`).
- `Papers.arxiv_2602_18756.quantileCompetitionComplexity_one_eq_one`: quantile-level competition
  complexity equals `1` when `ρ = 1` (`Main.tex:991`, `γ ≤ 0`).
- `Papers.arxiv_2602_18756.competitionComplexity_dp_uniform_zero_one_eq_two`: on
  `uniformMeasure 0 1` (`γ = -1`, `k = 1`), `competitionComplexity (dpValue μ) μ 1 = 2 ≠ 1`,
  distinguishing `def:cc` from `eq:cc-def` when `γ < 0`.
- `Papers.arxiv_2602_18756.competitionComplexity_large_k`: large-`k` competition-complexity
  expansion `1 + ((1 - γ) / 2) * (Real.log k / k) + O(1 / k)` (`eq:cc-large-k`).

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2602.18756`):
- Section 4.2: `regret_ce_dp_eq_one_counterexample`.
- Section 7: competition complexity characterizations and
  asymptotic expansions.

## Formalization Notes

At `γ = 1`, `logSqParetoMeasure` has finite mean `2 * exp 1`, yet normalized CE-vs-DP regret
diverges to `+∞` (`regret_ce_dp_eq_one_counterexample`). For `γ < 0`, `def:cc` (`C^π_k`) and
`eq:cc-def` (`quantileCompetitionComplexity`) can differ (`2 ≠ 1` for `uniformMeasure 0 1` at
`k = 1`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_18756

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped Asymptotics

/-! ### 1. Finite-Mean `γ = 1` Regret Counterexample on `logSqParetoMeasure` -/

private lemma dpValue_one_rec_lower_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (q : ℝ) :
    ∀ t : ℕ,
      μ.real (Set.Ici q) * dpValue μ t 1 ≥
        (1 - (1 - μ.real (Set.Ici q)) ^ t) * ∫ x in Set.Ici q, x ∂μ := by
  let p := μ.real (Set.Ici q)
  let a := ∫ x in Set.Ici q, x ∂μ
  have hIio : μ.real (Set.Iio q) = 1 - p := by
    have hdisj : Disjoint (Set.Ici q) (Set.Iio q) :=
      Set.disjoint_iff.mpr fun _ ⟨hx1, hx2⟩ ↦ not_lt_of_ge hx1 hx2
    have hunion : Set.Ici q ∪ Set.Iio q = Set.univ := by ext x; simp
    have hpart : μ.real (Set.Ici q) + μ.real (Set.Iio q) = 1 := by
      rw [← measureReal_union hdisj measurableSet_Iio, hunion, probReal_univ]
    dsimp [p]
    linarith
  have hp_nn : 0 ≤ p := measureReal_nonneg
  have h1p_nn : 0 ≤ 1 - p := by rw [← hIio]; exact measureReal_nonneg
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
      have hstep := dpStepObj_le_dpValue_step μ hint (dpValue μ t 1) (dpValue μ t 0) q
      rw [← dpValue_succ_succ μ t 0] at hstep
      rw [dpStepObj_def, dpValue_zero_right, mul_zero, add_zero, hIio] at hstep
      calc
        (1 - (1 - p) ^ (t + 1)) * a
          = p * a + (1 - p) * ((1 - (1 - p) ^ t) * a) := by ring
        _ ≤ p * a + (1 - p) * (p * dpValue μ t 1) := by gcongr
        _ = p * (a + (1 - p) * dpValue μ t 1) := by ring
        _ ≤ p * dpValue μ (t + 1) 1 := by gcongr

private lemma logSqPareto_real_Ici_evtQuantile {n : ℕ} (hn : 2 ≤ n) :
    logSqParetoMeasure.real (Set.Ici (evtQuantile logSqParetoMeasure n)) = 1 / (n : ℝ) := by
  let μ := logSqParetoMeasure
  let q := evtQuantile μ n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hcdf : cdf μ q = 1 - 1 / (n : ℝ) := by
    dsimp [q]
    rw [evtQuantile_def]
    exact Measure.cdf_quantile μ continuous_cdf_logSqParetoMeasure
      (sub_pos.mpr ((div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : 1 < n))))
      (sub_lt_self 1 (one_div_pos.mpr hn_pos))
  have hS : survivalFun μ q = 1 / (n : ℝ) := by rw [survivalFun_def, hcdf]; ring
  have hScont : Continuous (survivalFun μ) := by
    rw [funext (survivalFun_def μ)]
    exact continuous_const.sub continuous_cdf_logSqParetoMeasure
  have hnoatom : μ {q} = 0 := (continuousAt_survivalFun_iff μ q).mp hScont.continuousAt
  rw [show Set.Ici q = Set.Ioi q ∪ {q} by ext x; simp [le_iff_lt_or_eq, eq_comm],
    measureReal_union (Set.disjoint_iff.mpr fun _ ⟨hx1, hx2⟩ ↦
      ne_of_gt hx1 (Set.mem_singleton_iff.mp hx2)) (measurableSet_singleton q),
    show μ.real {q} = 0 by simp [Measure.real, hnoatom], add_zero,
    ← survivalFun_eq_measureReal_Ioi, hS]

private lemma dpValue_logSqParetoMeasure_one_ge :
    ∀ᶠ n : ℕ in atTop,
      (3 / 5 : ℝ) * (Real.exp 1 * n / Real.log n) ≤ dpValue logSqParetoMeasure n 1 := by
  let μ := logSqParetoMeasure
  have hq_top : Tendsto (fun n : ℕ ↦ evtQuantile μ n) atTop atTop :=
    (tendsto_evtQuantile_atTop_of_frechet μ one_pos
      inMaxDomainOfAttraction_logSqParetoMeasure).comp tendsto_natCast_atTop_atTop
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he_lt_log_sq : ∀ᶠ n : ℕ in atTop, 2 * Real.exp 1 ≤ Real.log (n : ℝ) ^ 2 := by
    filter_upwards [hlog_top.eventually (eventually_ge_atTop (Real.sqrt (2 * Real.exp 1)))]
      with n hn
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hq_top.eventually (eventually_gt_atTop (Real.exp 1)),
    evtQuantile_logSqParetoMeasure_le, he_lt_log_sq] with n hn2 hq_e hq_le hlog_sq
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let q := evtQuantile μ n
  have hq_gt1 : 1 < q := (Real.one_lt_exp_iff.mpr one_pos).trans hq_e
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq_gt1
  have hq_le_n : q ≤ n := by
    have h1 : 2 * Real.exp 1 * n / Real.log (n : ℝ) ^ 2 ≤ n := by
      rw [div_le_iff₀ (sq_pos_of_pos hlogn_pos)]
      nlinarith
    exact hq_le.trans h1
  have hlogq_le_n : Real.log q ≤ Real.log (n : ℝ) :=
    Real.log_le_log (zero_lt_one.trans hq_gt1) hq_le_n
  have hp_eq : μ.real (Set.Ici q) = 1 / (n : ℝ) := logSqPareto_real_Ici_evtQuantile hn2
  have hrec := dpValue_one_rec_lower_bound μ integrable_id_logSqParetoMeasure q n
  rw [hp_eq] at hrec
  have hIci_ge : Real.exp 1 / Real.log (n : ℝ) ≤ ∫ x in Set.Ici q, x ∂μ := by
    have hset_eq := setIntegral_Ici_eq_mul_add_integral_survivalFun μ
      integrable_id_logSqParetoMeasure q
    have htail : ∫ u in Set.Ioi q, survivalFun μ u = Real.exp 1 / Real.log q := by
      rw [show ∫ u in Set.Ioi q, survivalFun μ u =
          Real.exp 1 * ∫ u in Set.Ioi q, u⁻¹ / Real.log u ^ 2 from by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : q < u) ↦ ?_
        rw [survivalFun_logSqParetoMeasure,
          ite_eq_right_iff.mpr fun h ↦ absurd (hq_e.trans hu) (not_lt.mpr h)]
        ring,
        integral_inv_div_log_sq_Ioi hq_gt1, div_eq_mul_inv]
    have hq_nn : 0 ≤ q * μ.real (Set.Ici q) :=
      mul_nonneg (zero_lt_one.trans hq_gt1).le measureReal_nonneg
    have hdiv_ge : Real.exp 1 / Real.log (n : ℝ) ≤ Real.exp 1 / Real.log q :=
      div_le_div_of_nonneg_left (Real.exp_pos 1).le hlogq_pos hlogq_le_n
    linarith [hset_eq, htail, hq_nn, hdiv_ge]
  have hbern : (1 - (1 - 1 / (n : ℝ)) ^ n) ≥ (3 / 5 : ℝ) := by
    have h1 : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / (n : ℝ))) := by
      have := Real.add_one_le_exp (-(1 / (n : ℝ)))
      linarith
    have h2 : (1 - 1 / (n : ℝ)) ^ n ≤ Real.exp (-1) := by
      have h0n : 0 ≤ 1 - 1 / (n : ℝ) :=
        sub_nonneg.mpr ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 1 ≤ n)))
      refine (pow_le_pow_left₀ h0n h1 n).trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hn_pos.ne']
    have he_inv : Real.exp (-1) ≤ 2 / 5 := by
      rw [Real.exp_neg]
      have hexp1 := Real.exp_one_gt_d9
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 1)).mpr (by linarith)
    linarith
  have h1n_pos : 0 ≤ 1 - (1 - 1 / (n : ℝ)) ^ n := by
    have h0n : 0 ≤ 1 - 1 / (n : ℝ) :=
      sub_nonneg.mpr ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 1 ≤ n)))
    have hle1 : 1 - 1 / (n : ℝ) ≤ 1 := sub_le_self 1 (one_div_pos.mpr hn_pos).le
    exact sub_nonneg.mpr (pow_le_one₀ h0n hle1)
  have hmul_rec :
      (3 / 5 : ℝ) * (Real.exp 1 / Real.log (n : ℝ)) ≤ (1 / (n : ℝ)) * dpValue μ n 1 :=
    calc (3 / 5 : ℝ) * (Real.exp 1 / Real.log (n : ℝ))
        ≤ (1 - (1 - 1 / (n : ℝ)) ^ n) * (Real.exp 1 / Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hbern (by positivity)
      _ ≤ (1 - (1 - 1 / (n : ℝ)) ^ n) * ∫ x in Set.Ici q, x ∂μ :=
          mul_le_mul_of_nonneg_left hIci_ge h1n_pos
      _ ≤ (1 / (n : ℝ)) * dpValue μ n 1 := hrec
  calc
    (3 / 5 : ℝ) * (Real.exp 1 * (n : ℝ) / Real.log (n : ℝ))
      = (n : ℝ) * ((3 / 5 : ℝ) * (Real.exp 1 / Real.log (n : ℝ))) := by ring
    _ ≤ (n : ℝ) * ((1 / (n : ℝ)) * dpValue μ n 1) :=
        mul_le_mul_of_nonneg_left hmul_rec hn_pos.le
    _ = dpValue μ n 1 := by
        rw [← mul_assoc (n : ℝ) (1 / (n : ℝ)), mul_one_div_cancel hn_pos.ne', one_mul]

theorem regret_ce_dp_eq_one_counterexample :
    let μ := logSqParetoMeasure
    IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
    InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 1) ∧
    Integrable id μ ∧
    Tendsto
      (fun n : ℕ ↦
        (dpValue μ n 1 - ceValue μ n 1) / ((1 : ℝ) ^ (-1 : ℝ) * evtQuantile μ n))
      atTop atTop ∧
    ¬ ∃ cγ : ℝ,
      Tendsto
        (fun n : ℕ ↦
          (dpValue μ n 1 - ceValue μ n 1) / ((1 : ℝ) ^ (-1 : ℝ) * evtQuantile μ n))
        atTop (𝓝 cγ) := by
  let μ := logSqParetoMeasure
  have hlog_top : Tendsto (fun n : ℕ ↦ (1 / 40 : ℝ) * Real.log (n : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  have hdiv_top : Tendsto
      (fun n : ℕ ↦
        (dpValue μ n 1 - ceValue μ n 1) / ((1 : ℝ) ^ (-1 : ℝ) * evtQuantile μ n))
      atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hlog_top
    filter_upwards [eventually_ge_atTop (2 : ℕ), dpValue_logSqParetoMeasure_one_ge,
      tendsto_ceValue_logSqParetoMeasure_one.eventually
        (Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 11 / 20)),
      evtQuantile_logSqParetoMeasure_le,
      (tendsto_evtQuantile_atTop_of_frechet μ one_pos
        inMaxDomainOfAttraction_logSqParetoMeasure).comp
          tendsto_natCast_atTop_atTop |>.eventually (eventually_gt_atTop (0 : ℝ))]
      with n hn2 hdp_ge hce_lt hq_le hq_pos
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hscale_pos : 0 < Real.exp 1 * n / Real.log (n : ℝ) := by positivity
    have hce_le : ceValue μ n 1 ≤ (11 / 20 : ℝ) * (Real.exp 1 * n / Real.log (n : ℝ)) :=
      (div_lt_iff₀ hscale_pos).mp hce_lt |>.le
    have hdiff_ge : (1 / 20 : ℝ) * (Real.exp 1 * n / Real.log (n : ℝ)) ≤
        dpValue μ n 1 - ceValue μ n 1 := by
      dsimp [μ] at hdp_ge hce_le ⊢
      linarith
    have hq_pos' : 0 < evtQuantile μ n := hq_pos
    have hnum_nn : 0 ≤ (1 / 20 : ℝ) * (Real.exp 1 * n / Real.log (n : ℝ)) := by positivity
    have h_quot :
        ((1 / 20 : ℝ) * (Real.exp 1 * n / Real.log (n : ℝ))) /
          (2 * Real.exp 1 * n / Real.log (n : ℝ) ^ 2) ≤
        (dpValue μ n 1 - ceValue μ n 1) / evtQuantile μ n :=
      calc
        ((1 / 20 : ℝ) * (Real.exp 1 * n / Real.log (n : ℝ))) /
            (2 * Real.exp 1 * n / Real.log (n : ℝ) ^ 2)
          ≤ ((1 / 20 : ℝ) * (Real.exp 1 * n / Real.log (n : ℝ))) / evtQuantile μ n :=
              div_le_div_of_nonneg_left hnum_nn hq_pos' hq_le
        _ ≤ (dpValue μ n 1 - ceValue μ n 1) / evtQuantile μ n :=
              div_le_div_of_nonneg_right hdiff_ge hq_pos'.le
    have h_eq :
        ((1 / 20 : ℝ) * (Real.exp 1 * n / Real.log (n : ℝ))) /
          (2 * Real.exp 1 * n / Real.log (n : ℝ) ^ 2) =
        (1 / 40 : ℝ) * Real.log (n : ℝ) := by
      field_simp [Real.exp_ne_zero 1, hn_pos.ne', hlogn_pos.ne']
      ring
    rw [Real.one_rpow, one_mul]
    exact h_eq ▸ h_quot
  refine ⟨isProbabilityMeasure_logSqParetoMeasure, logSqParetoMeasure_Iio_zero,
    inMaxDomainOfAttraction_logSqParetoMeasure, integrable_id_logSqParetoMeasure, hdiv_top, ?_⟩
  rintro ⟨cγ, hcγ⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcγ.eventually (Iio_mem_nhds (lt_add_one cγ)))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hdiv_top.eventually (eventually_ge_atTop (cγ + 2)))
  linarith [hN (max N M) (le_max_left _ _), hM (max N M) (le_max_right _ _)]

/-! ### 2. Competition Complexity in the Fréchet Regime (`prop:cc-frechet`, `eq:cc-frechet`) -/

private lemma tendsto_inf_ratio_of_scale {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ : 0 < γ)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (A B : ℕ → ℝ) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hA : Tendsto (fun m : ℕ ↦ A m / evtQuantile μ m) atTop (𝓝 α))
    (hB : Tendsto (fun n : ℕ ↦ B n / evtQuantile μ n) atTop (𝓝 β)) :
    Tendsto
      (fun n : ℕ ↦ sInf {q : ℝ | ∃ m ≥ n, A m ≥ B n ∧ q = (m : ℝ) / (n : ℝ)})
      atTop (𝓝 ((α / β) ^ (-1 / γ))) := by
  let S : ℕ → Set ℝ := fun n ↦ {q : ℝ | ∃ m ≥ n, A m ≥ B n ∧ q = (m : ℝ) / (n : ℝ)}
  let ρ : ℝ := α / β
  let cStar : ℝ := ρ ^ (-1 / γ)
  have hβ : 0 < β := hα.trans_le hαβ
  have hρ_pos : 0 < ρ := div_pos hα hβ
  have hρ_le : ρ ≤ 1 := (div_le_one hβ).mpr hαβ
  have hcStar_ge : 1 ≤ cStar :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ_pos hρ_le
      (neg_div γ 1 ▸ neg_nonpos.mpr (one_div_pos.mpr hγ).le)
  have hcStar_pow : ρ * cStar ^ γ = 1 := by
    dsimp [cStar]
    rw [← Real.rpow_mul hρ_pos.le, show (-1 / γ) * γ = -1 by field_simp [hγ.ne'],
      Real.rpow_neg_one, mul_inv_cancel₀ hρ_pos.ne']
  have hrv := isRegularlyVaryingSeq_evtQuantile_frechet μ hγ hdoa
  have hU_pos : ∀ᶠ n : ℕ in atTop, 0 < evtQuantile μ n := hrv.eventually_pos
  have hbdd : ∀ n : ℕ, 1 ≤ n → BddBelow (S n) := fun n hn ↦
    ⟨1, by
      rintro q ⟨m, hmn, _, rfl⟩
      exact (one_le_div (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hmn)⟩
  have h_upper : ∀ c : ℝ, cStar < c →
      ∀ᶠ n : ℕ in atTop, (S n).Nonempty ∧ sInf (S n) ≤ c := by
    intro c hc
    let c' : ℝ := (cStar + c) / 2
    have hc'_gt_cStar : cStar < c' := by dsimp [c']; linarith
    have hc'_lt_c : c' < c := by dsimp [c']; linarith
    have hc'_gt1 : 1 < c' := hcStar_ge.trans_lt hc'_gt_cStar
    have hc'_pos : 0 < c' := zero_lt_one.trans hc'_gt1
    have hprod_gt : 1 < ρ * c' ^ γ := by
      calc (1 : ℝ) = ρ * cStar ^ γ := hcStar_pow.symm
        _ < ρ * c' ^ γ :=
            mul_lt_mul_of_pos_left
              (Real.rpow_lt_rpow (zero_le_one.trans hcStar_ge) hc'_gt_cStar hγ) hρ_pos
    let m : ℕ → ℕ := fun n ↦ ⌊c' * (n : ℝ)⌋₊
    have hm_ge : ∀ᶠ n : ℕ in atTop, n ≤ m n := by
      filter_upwards [eventually_ge_atTop (⌈(c' - 1)⁻¹⌉₊ + 1)] with n hn
      have hn_ge : (c' - 1)⁻¹ ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(c' - 1)⁻¹⌉₊ ≤ n))
      have h1 : 1 ≤ (c' - 1) * (n : ℝ) := (inv_le_iff_one_le_mul₀' (by linarith)).mp hn_ge
      exact Nat.le_floor (by linarith)
    have hm_top : Tendsto m atTop atTop := tendsto_atTop_mono' atTop hm_ge tendsto_id
    have hU_ratio : Tendsto (fun n : ℕ ↦ evtQuantile μ (m n) / evtQuantile μ n)
        atTop (𝓝 (c' ^ γ)) := hrv.tendsto_div_floor hc'_pos
    have hratio : Tendsto (fun n : ℕ ↦ A (m n) / B n) atTop (𝓝 (ρ * c' ^ γ)) := by
      have h1 := ((hA.comp hm_top).mul hU_ratio).div hB hβ.ne'
      have hlim_eq : α * c' ^ γ / β = ρ * c' ^ γ := by dsimp [ρ]; ring
      rw [hlim_eq] at h1
      refine h1.congr' ((hm_top.eventually hU_pos).and (hU_pos.and
        (hB.eventually (Ioi_mem_nhds (half_lt_self hβ)))) |>.mono fun n ⟨hUm, hUn, hBn⟩ ↦ ?_)
      have hBn_ne : B n ≠ 0 := by
        have := mul_pos ((half_pos hβ).trans hBn) hUn
        rw [div_mul_cancel₀ _ hUn.ne'] at this
        exact this.ne'
      dsimp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
      field_simp [hUm.ne', hUn.ne', hBn_ne]
    filter_upwards [eventually_ge_atTop (1 : ℕ), hm_ge, hU_pos,
      hB.eventually (Ioi_mem_nhds (half_lt_self hβ)),
      hratio.eventually (Ioi_mem_nhds hprod_gt)] with n hn1 hmn hUn hBn hAB
    have hBn_pos : 0 < B n := by
      have := mul_pos ((half_pos hβ).trans hBn) hUn
      rwa [div_mul_cancel₀ _ hUn.ne'] at this
    have hAB_ge : B n ≤ A (m n) := (one_lt_div hBn_pos).mp hAB |>.le
    have hmem : (m n : ℝ) / (n : ℝ) ∈ S n := ⟨m n, hmn, hAB_ge, rfl⟩
    have hn_pos : (0 : ℝ) < n := by positivity
    have hdiv_le : (m n : ℝ) / (n : ℝ) ≤ c := by
      calc (m n : ℝ) / (n : ℝ) ≤ (c' * (n : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hn_pos.le
        _ = c' := mul_div_cancel_right₀ _ hn_pos.ne'
        _ ≤ c := hc'_lt_c.le
    exact ⟨⟨_, hmem⟩, (csInf_le (hbdd n hn1) hmem).trans hdiv_le⟩
  have h_lower : ∀ c : ℝ, c < cStar → ∀ᶠ n : ℕ in atTop, c < sInf (S n) := by
    intro c hc
    by_cases hc1 : c < 1
    · filter_upwards [eventually_ge_atTop (1 : ℕ), h_upper (cStar + 1) (lt_add_one cStar)]
        with n hn1 ⟨hne, _⟩
      exact hc1.trans_le (le_csInf hne fun q ⟨m, hmn, _, hq⟩ ↦
        hq ▸ (one_le_div (Nat.cast_pos.mpr hn1)).mpr (Nat.cast_le.mpr hmn))
    · have hc_ge1 : 1 ≤ c := not_lt.mp hc1
      let c₁ : ℝ := (c + cStar) / 2
      have hcc₁ : c < c₁ := by dsimp [c₁]; linarith
      have hc₁_cStar : c₁ < cStar := by dsimp [c₁]; linarith
      have hc₁_pos : 0 < c₁ := zero_lt_one.trans (hc_ge1.trans_lt hcc₁)
      have hprod_lt : ρ * c₁ ^ γ < 1 := by
        calc ρ * c₁ ^ γ < ρ * cStar ^ γ :=
              mul_lt_mul_of_pos_left
                (Real.rpow_lt_rpow hc₁_pos.le hc₁_cStar hγ) hρ_pos
          _ = 1 := hcStar_pow
      obtain ⟨δ, hδ_pos, hδ_lt⟩ :
          ∃ δ : ℝ, 0 < δ ∧ δ < β ∧ (α + δ) / (β - δ) * (c₁ ^ γ + δ) < 1 := by
        have hcont : ContinuousAt
            (fun t : ℝ ↦ (α + t) / (β - t) * (c₁ ^ γ + t)) 0 := by
          fun_prop (disch := simp [hβ.ne'])
        have h0_eq : (α + 0) / (β - 0) * (c₁ ^ γ + 0) = ρ * c₁ ^ γ := by
          simp [ρ]
        obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
          (hcont.eventually (Iio_mem_nhds (h0_eq.symm ▸ hprod_lt)))
        refine ⟨min (r / 2) (β / 2), lt_min (half_pos hr_pos) (half_pos hβ),
          (min_le_right _ _).trans_lt (half_lt_self hβ), ?_⟩
        refine hr_ball (Metric.mem_ball.mpr ?_)
        rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hr_pos) (half_pos hβ))]
        exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
      have hU_floor : Tendsto (fun n : ℕ ↦ evtQuantile μ ⌊c₁ * (n : ℝ)⌋₊ / evtQuantile μ n)
          atTop (𝓝 (c₁ ^ γ)) := hrv.tendsto_div_floor hc₁_pos
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hU_pos.and
        (hA.eventually (Iio_mem_nhds (lt_add_of_pos_right α hδ_pos))))
      filter_upwards [eventually_ge_atTop (max N₁ 2), hU_pos,
        h_upper (cStar + 1) (lt_add_one cStar),
        hB.eventually (Ioi_mem_nhds (sub_lt_self β hδ_pos)),
        hU_floor.eventually (Iio_mem_nhds (lt_add_of_pos_right (c₁ ^ γ) hδ_pos))]
        with n hn_max hUn ⟨hne, _⟩ hBn hUn_floor
      have hN₁n : N₁ ≤ n := (le_max_left _ _).trans hn_max
      have hn2 : 2 ≤ n := (le_max_right _ _).trans hn_max
      have hn_pos : (0 : ℝ) < n := by positivity
      refine lt_of_lt_of_le hcc₁ (le_csInf hne fun q ⟨m, hmn, hAm, hq⟩ ↦ ?_)
      have hm_gt_floor : ⌊c₁ * (n : ℝ)⌋₊ < m := by
        by_contra! hm_le
        obtain ⟨hUm_pos, hAm_lt⟩ := hN₁ m (hN₁n.trans hmn)
        have hAm_le : A m ≤ (α + δ) * evtQuantile μ m := (div_lt_iff₀ hUm_pos).mp hAm_lt |>.le
        have hBn_ge : (β - δ) * evtQuantile μ n ≤ B n := (lt_div_iff₀ hUn).mp hBn |>.le
        have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
        have hUm_le : evtQuantile μ m ≤ evtQuantile μ ⌊c₁ * (n : ℝ)⌋₊ :=
          monotoneOn_evtQuantile μ hm1 (hm1.trans_le (Nat.cast_le.mpr hm_le))
            (Nat.cast_le.mpr hm_le)
        have hU_fl_le : evtQuantile μ ⌊c₁ * (n : ℝ)⌋₊ ≤ (c₁ ^ γ + δ) * evtQuantile μ n :=
          (div_lt_iff₀ hUn).mp hUn_floor |>.le
        have hAm_strict : A m < B n :=
          calc A m ≤ (α + δ) * evtQuantile μ m := hAm_le
            _ ≤ (α + δ) * evtQuantile μ ⌊c₁ * (n : ℝ)⌋₊ :=
                mul_le_mul_of_nonneg_left hUm_le (by positivity)
            _ ≤ (α + δ) * ((c₁ ^ γ + δ) * evtQuantile μ n) :=
                mul_le_mul_of_nonneg_left hU_fl_le (by positivity)
            _ = ((α + δ) / (β - δ) * (c₁ ^ γ + δ)) * ((β - δ) * evtQuantile μ n) := by
                field_simp [(sub_pos.mpr hδ_lt.1).ne']
            _ < 1 * ((β - δ) * evtQuantile μ n) :=
                mul_lt_mul_of_pos_right hδ_lt.2 (mul_pos (sub_pos.mpr hδ_lt.1) hUn)
            _ ≤ B n := by linarith
        linarith
      have hcn_lt_m : c₁ * (n : ℝ) < (m : ℝ) :=
        (Nat.lt_floor_add_one (c₁ * (n : ℝ))).trans_le (by exact_mod_cast hm_gt_floor)
      rw [hq]
      exact (le_div_iff₀ hn_pos).mpr hcn_lt_m.le
  rw [tendsto_order]
  refine ⟨h_lower, fun c hc ↦ ?_⟩
  let c' : ℝ := (cStar + c) / 2
  exact (h_upper c' (by dsimp [c']; linarith)).mono fun _ h ↦ h.2.trans_lt (by dsimp [c']; linarith)

private lemma quantileCompetitionComplexity_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ ρ : ℝ} (hγ : 0 < γ)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    quantileCompetitionComplexity μ ρ = ρ ^ (-1 / γ) := by
  have hrv := isRegularlyVaryingSeq_evtQuantile_frechet μ hγ hdoa
  have h_lim := (tendsto_inf_ratio_of_scale hγ hdoa
    (fun m ↦ ρ * evtQuantile μ m) (fun n ↦ evtQuantile μ n) hρ0 hρ1
    (tendsto_const_nhds.congr' (hrv.eventually_ne_zero.mono fun m hm ↦
      (mul_div_cancel_right₀ _ hm).symm))
    (tendsto_const_nhds.congr' (hrv.eventually_ne_zero.mono fun n hn ↦
      (div_self hn).symm))).liminf_eq
  rw [div_one] at h_lim
  rwa [quantileCompetitionComplexity_def]

theorem competitionComplexity_eq_quantileCompetitionComplexity_frechet
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {k : ℕ} (hk : 1 ≤ k) :
    competitionComplexity (dpValue μ) μ k = quantileCompetitionComplexity μ (dpACR γ k) ∧
    competitionComplexity (ceValue μ) μ k = quantileCompetitionComplexity μ (ceACR γ k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hβ_pos : 0 < Real.Gamma (k + 1 - γ) / ((1 - γ) * Real.Gamma k) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (sub_pos.mpr hγ1) (Real.Gamma_pos_of_pos hk_pos))
  have hdp_pos : 0 < dpScaleSeq γ k := by
    rw [dpScaleSeq_def]
    exact div_pos (dpSeq_pos hγ1 hγ0.ne' hk) (Real.rpow_pos_of_pos (sub_pos.mpr hγ1) γ)
  have hce_pos : 0 < ceSeq γ k := ceSeq_pos (by linarith) hγ1 hk
  have hdp_le : dpScaleSeq γ k ≤ Real.Gamma (k + 1 - γ) / ((1 - γ) * Real.Gamma k) := by
    have h1 := dpACR_le_one γ hγ1 k hk
    rw [dpACR_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hγ0, hγ1⟩ h,
      dpFormula_eq_mul_dpScaleSeq hγ1 k] at h1
    have h2 : dpScaleSeq γ k / (Real.Gamma (k + 1 - γ) / ((1 - γ) * Real.Gamma k)) ≤ 1 :=
      h1.trans_eq' (by field_simp [hβ_pos.ne'])
    exact (div_le_one hβ_pos).mp h2
  have hce_le : ceSeq γ k ≤ Real.Gamma (k + 1 - γ) / ((1 - γ) * Real.Gamma k) := by
    have h1 := (ceACR_le_dpACR γ hk).trans (dpACR_le_one γ hγ1 k hk)
    rw [ceACR_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hγ0, hγ1⟩ h,
      ceFormula_eq_mul_ceSeq (by linarith) hγ1 hk] at h1
    have h2 : ceSeq γ k / (Real.Gamma (k + 1 - γ) / ((1 - γ) * Real.Gamma k)) ≤ 1 :=
      h1.trans_eq' (by field_simp [hβ_pos.ne'])
    exact (div_le_one hβ_pos).mp h2
  have hdp_rat : dpScaleSeq γ k / (Real.Gamma (k + 1 - γ) / ((1 - γ) * Real.Gamma k)) =
      dpACR γ k := by
    rw [dpACR_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hγ0, hγ1⟩ h,
      dpFormula_eq_mul_dpScaleSeq hγ1 k]
    field_simp [hβ_pos.ne']
  have hce_rat : ceSeq γ k / (Real.Gamma (k + 1 - γ) / ((1 - γ) * Real.Gamma k)) =
      ceACR γ k := by
    rw [ceACR_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hγ0, hγ1⟩ h,
      ceFormula_eq_mul_ceSeq (by linarith) hγ1 hk]
    field_simp [hβ_pos.ne']
  have hdp_cc := (tendsto_inf_ratio_of_scale hγ0 hdoa (fun m ↦ dpValue μ m k)
    (fun n ↦ prophetValue μ n k) hdp_pos hdp_le
    (tendsto_dpValue_div_evtQuantile_frechet μ h0 hγ0 hγ1 hdoa hk)
    (tendsto_prophetValue_div_evtQuantile_frechet μ h0 hγ0 hγ1 hdoa hk)).liminf_eq
  have hce_cc := (tendsto_inf_ratio_of_scale hγ0 hdoa (fun m ↦ ceValue μ m k)
    (fun n ↦ prophetValue μ n k) hce_pos hce_le
    (tendsto_ceValue_div_evtQuantile_frechet μ h0 hγ0 hγ1 hdoa hk)
    (tendsto_prophetValue_div_evtQuantile_frechet μ h0 hγ0 hγ1 hdoa hk)).liminf_eq
  rw [← competitionComplexity_def] at hdp_cc hce_cc
  rw [hdp_rat] at hdp_cc
  rw [hce_rat] at hce_cc
  have hdp_q := quantileCompetitionComplexity_frechet μ hγ0 hdoa (dpACR_pos k hk)
    (dpACR_le_one γ hγ1 k hk)
  have hce_q := quantileCompetitionComplexity_frechet μ hγ0 hdoa (ceACR_pos k hk)
    ((ceACR_le_dpACR γ hk).trans (dpACR_le_one γ hγ1 k hk))
  exact ⟨hdp_cc.trans hdp_q.symm, hce_cc.trans hce_q.symm⟩

theorem competitionComplexity_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {k : ℕ} (hk : 1 ≤ k) :
    competitionComplexity (dpValue μ) μ k = dpACR γ k ^ (-1 / γ) ∧
    competitionComplexity (ceValue μ) μ k = ceACR γ k ^ (-1 / γ) := by
  have heq := competitionComplexity_eq_quantileCompetitionComplexity_frechet
    μ h0 hγ0 hγ1 hdoa hk
  have hdp_q := quantileCompetitionComplexity_frechet μ hγ0 hdoa (dpACR_pos k hk)
    (dpACR_le_one γ hγ1 k hk)
  have hce_q := quantileCompetitionComplexity_frechet μ hγ0 hdoa (ceACR_pos k hk)
    ((ceACR_le_dpACR γ hk).trans (dpACR_le_one γ hγ1 k hk))
  exact ⟨heq.1.trans hdp_q, heq.2.trans hce_q⟩

/-! ### 3. Quantile vs Value Competition Complexity for `γ ≤ 0` -/

theorem quantileCompetitionComplexity_one_eq_one (μ : Measure ℝ) :
    quantileCompetitionComplexity μ 1 = 1 := by
  have h_ev :
      (fun n : ℕ ↦
        sInf {q : ℝ | ∃ m ≥ n, (1 : ℝ) * evtQuantile μ m ≥ evtQuantile μ n ∧ q = (m : ℝ) / n})
      =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hn_pos : (0 : ℝ) < n := by positivity
    let S := {q : ℝ | ∃ m ≥ n, (1 : ℝ) * evtQuantile μ m ≥ evtQuantile μ n ∧ q = (m : ℝ) / n}
    have hmem : (1 : ℝ) ∈ S := ⟨n, le_rfl, by rw [one_mul], (div_self hn_pos.ne').symm⟩
    have hlb : ∀ q ∈ S, (1 : ℝ) ≤ q := by
      rintro q ⟨m, hmn, _, rfl⟩
      exact (one_le_div hn_pos).mpr (Nat.cast_le.mpr hmn)
    exact le_antisymm (csInf_le ⟨1, hlb⟩ hmem) (le_csInf ⟨1, hmem⟩ hlb)
  rw [quantileCompetitionComplexity_def]
  exact (tendsto_const_nhds.congr' h_ev.symm).liminf_eq

private lemma prophetValue_uniform_zero_one_one {n : ℕ} (hn : 1 ≤ n) :
    prophetValue (uniformMeasure 0 1) n 1 = (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  let μ := uniformMeasure 0 1
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformMeasure zero_lt_one
  have h0 : μ (Set.Iio 0) = 0 := by
    simpa [μ] using uniformMeasure_Iio zero_lt_one (zero_le_one : (0 : ℝ) ≤ 1)
  have hxStar : rightEndpoint μ = (1 : EReal) := rightEndpoint_uniformMeasure zero_lt_one
  have hint : Integrable id μ :=
    integrable_id_of_measure_Iio_zero_of_rightEndpoint_coe μ h0 hxStar
  rw [prophetValue_one_eq_integral_survivalFun μ h0 hint hn]
  let g : ℝ → ℝ := fun x ↦ 1 - (1 - survivalFun μ x) ^ n
  have hS_Ioi1 : ∀ x > (1 : ℝ), survivalFun μ x = 0 := fun x hx ↦ by
    rw [survivalFun_def, cdf_uniformMeasure zero_lt_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (zero_lt_one.trans hx)),
      ite_eq_left_iff.mpr fun h ↦ absurd hx.le h, sub_self]
  have hg_zero : Set.EqOn g (fun _ ↦ (0 : ℝ)) (Set.Ioi 1) := fun x hx ↦ by
    dsimp [g]
    rw [hS_Ioi1 x hx, sub_zero, one_pow, sub_self]
  have hg_Ioc : Set.EqOn g (fun x ↦ 1 - x ^ n) (Set.Ioc 0 1) := fun x hx ↦ by
    dsimp [g]
    rw [survivalFun_def, cdf_uniformMeasure zero_lt_one,
      ite_eq_right_iff.mpr fun h ↦ absurd hx.1 (not_lt.mpr h)]
    by_cases hx1 : 1 ≤ x
    · have : x = 1 := le_antisymm hx.2 hx1
      subst this
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1, sub_zero, sub_zero, div_one, sub_sub_cancel]
  have hint_Ioc : IntegrableOn g (Set.Ioc 0 1) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ 1 - x ^ n) (Set.Icc 0 1) :=
      (continuous_const.sub (continuous_pow n)).continuousOn
    exact (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun x hx ↦ (hg_Ioc hx).symm) measurableSet_Ioc
  have hint_Ioi : IntegrableOn g (Set.Ioi 1) :=
    (integrableOn_zero (μ := volume) (s := Set.Ioi 1)).congr_fun
      (fun x hx ↦ (hg_zero hx).symm) measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi,
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hg_zero hx, integral_zero, add_zero,
    setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ hg_Ioc hx,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow n).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero n), one_pow, sub_zero]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hn1]
  ring

private lemma evtQuantile_uniform_zero_one {n : ℕ} (hn : 1 ≤ n) :
    evtQuantile (uniformMeasure 0 1) n = 1 - (n : ℝ)⁻¹ := by
  let μ := uniformMeasure 0 1
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [evtQuantile_def, Measure.quantile_of_nonpos]
  · have hn_pos : (0 : ℝ) < n := by positivity
    have h1n : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hn2)
    have hp0 : 0 < 1 - (n : ℝ)⁻¹ := sub_pos.mpr h1n
    have hp1 : 1 - (n : ℝ)⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr hn_pos)
    have hcdf_eq : cdf μ (1 - (n : ℝ)⁻¹) = 1 - (n : ℝ)⁻¹ := by
      rw [cdf_uniformMeasure zero_lt_one]
      split_ifs <;> linarith
    have hle : evtQuantile μ n ≤ 1 - (n : ℝ)⁻¹ := by
      rw [evtQuantile_def, one_div, Measure.quantile_le_iff _ hp0 hp1, hcdf_eq]
    have hcdf_le := Measure.le_cdf_quantile μ hp1
    rw [← one_div, ← evtQuantile_def, one_div] at hcdf_le
    rw [cdf_uniformMeasure zero_lt_one] at hcdf_le
    split_ifs at hcdf_le with h0 h1
    · linarith
    · exact absurd (h1.trans hle) (not_le.mpr hp1)
    · linarith

theorem competitionComplexity_dp_uniform_zero_one_eq_two :
    competitionComplexity (dpValue (uniformMeasure 0 1)) (uniformMeasure 0 1) 1 = 2 ∧
      quantileCompetitionComplexity (uniformMeasure 0 1) 1 = 1 := by
  let μ := uniformMeasure 0 1
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformMeasure zero_lt_one
  have h0 : μ (Set.Iio 0) = 0 := by
    simpa [μ] using uniformMeasure_Iio zero_lt_one (zero_le_one : (0 : ℝ) ≤ 1)
  have hxStar : rightEndpoint μ = (1 : EReal) := rightEndpoint_uniformMeasure zero_lt_one
  have hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 (-1)) := by
    have h1 := (inMaxDomainOfAttraction_reversedWeibullMeasure_iff_generalizedExtremeValueMeasure
      μ one_pos one_pos 0).mp (inMaxDomainOfAttraction_uniformMeasure zero_lt_one)
    simpa using h1
  have hdp_asymp : Tendsto (fun m : ℕ ↦ (m : ℝ) * (1 - dpValue μ m 1)) atTop (𝓝 2) := by
    have hsub := tendsto_dpValue_sub_div_weibull μ h0 (by norm_num : (-1 : ℝ) < 0) hdoa hxStar
      le_rfl
    have hscale : dpScaleSeq (-1) 1 = 2 := by
      rw [dpScaleSeq_def, dpSeq_one]
      norm_num [show (1 - (-1 : ℝ)) ^ (-1 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    rw [hscale, Nat.cast_one, one_mul] at hsub
    refine hsub.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun m hm ↦ ?_)
    rw [evtQuantile_uniform_zero_one hm, sub_sub_cancel, div_inv_eq_mul, mul_comm]
  have hprop_asymp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - prophetValue μ n 1)) atTop (𝓝 1) := by
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [add_zero] at h1
      have h2 := h1.inv₀ one_ne_zero
      rw [inv_one] at h2
      refine h2.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun n _ ↦ ?_)
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      dsimp only [Function.comp_apply]
      push_cast
      field_simp [hn0]
    refine hnat.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ ?_)
    dsimp only
    rw [prophetValue_uniform_zero_one_one hn]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hn1]
    ring
  let S : ℕ → Set ℝ := fun n ↦
    {q : ℝ | ∃ m ≥ n, dpValue μ m 1 ≥ prophetValue μ n 1 ∧ q = (m : ℝ) / (n : ℝ)}
  have hbdd : ∀ n : ℕ, 1 ≤ n → BddBelow (S n) := fun n hn ↦
    ⟨1, by
      rintro q ⟨m, hmn, _, rfl⟩
      exact (one_le_div (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hmn)⟩
  have h_upper : ∀ c : ℝ, 2 < c → ∀ᶠ n : ℕ in atTop, (S n).Nonempty ∧ sInf (S n) ≤ c := by
    intro c hc
    let c' : ℝ := (2 + c) / 2
    have hc'2 : 2 < c' := by dsimp [c']; linarith
    have hc'c : c' < c := by dsimp [c']; linarith
    obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ (2 + δ) / c' < 1 - δ := by
      have hcont : ContinuousAt (fun t : ℝ ↦ (2 + t) / c' - (1 - t)) 0 := by
        fun_prop (disch := linarith)
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
        (hcont.eventually (Iio_mem_nhds (show (2 + 0) / c' - (1 - 0) < 0 by
          rw [add_zero, sub_zero, sub_lt_zero]
          exact (div_lt_one (by linarith)).mpr hc'2)))
      refine ⟨min (r / 2) (1 / 2), lt_min (half_pos hr_pos) (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num),
        sub_lt_zero.mp (hr_ball (Metric.mem_ball.mpr ?_))⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hr_pos) (by norm_num))]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    let m : ℕ → ℕ := fun n ↦ ⌈c' * (n : ℝ)⌉₊
    have hm_ge : ∀ᶠ n : ℕ in atTop, n ≤ m n :=
      (eventually_ge_atTop (1 : ℕ)).mono fun n _ ↦ by
        exact_mod_cast (show (n : ℝ) ≤ ⌈c' * (n : ℝ)⌉₊ from
          (le_mul_of_one_le_left (by positivity) (by linarith)).trans (Nat.le_ceil _))
    have hm_top : Tendsto m atTop atTop := tendsto_atTop_mono' atTop hm_ge tendsto_id
    filter_upwards [eventually_ge_atTop (max 1 ⌈(c - c')⁻¹⌉₊), hm_ge,
      (hdp_asymp.comp hm_top).eventually (Iio_mem_nhds (lt_add_of_pos_right 2 hδ_pos)),
      hprop_asymp.eventually (Ioi_mem_nhds (sub_lt_self 1 hδ_pos))]
      with n hn_max hmn hdp_m hprop_n
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn_max
    have hn_pos : (0 : ℝ) < n := by positivity
    have hm_pos : (0 : ℝ) < m n := by exact_mod_cast (hn1.trans hmn)
    have hmn_ge_cn : c' * (n : ℝ) ≤ (m n : ℝ) := Nat.le_ceil _
    have hdp_def : 1 - dpValue μ (m n) 1 ≤ (2 + δ) / (m n : ℝ) :=
      (le_div_iff₀ hm_pos).mpr (by dsimp only [Function.comp_apply] at hdp_m; linarith)
    have hprop_def : (1 - δ) / (n : ℝ) ≤ 1 - prophetValue μ n 1 :=
      (div_le_iff₀ hn_pos).mpr (by linarith)
    have hdp_ge_prop : prophetValue μ n 1 ≤ dpValue μ (m n) 1 := by
      have hcmp : (2 + δ) / (m n : ℝ) ≤ (1 - δ) / (n : ℝ) := by
        calc (2 + δ) / (m n : ℝ) ≤ (2 + δ) / (c' * (n : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hmn_ge_cn
          _ = ((2 + δ) / c') / (n : ℝ) := by ring
          _ ≤ (1 - δ) / (n : ℝ) := div_le_div_of_nonneg_right hδ_lt.2.le hn_pos.le
      linarith
    have hq_le : (m n : ℝ) / (n : ℝ) ≤ c := by
      have hm_lt : (m n : ℝ) < c' * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hn_inv : (n : ℝ)⁻¹ ≤ c - c' := by
        rw [inv_le_comm₀ hn_pos (sub_pos.mpr hc'c)]
        exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hn_max)
      exact (div_le_iff₀ hn_pos).mpr (by nlinarith [mul_inv_cancel₀ hn_pos.ne'])
    have hmem : (m n : ℝ) / (n : ℝ) ∈ S n := ⟨m n, hmn, hdp_ge_prop, rfl⟩
    exact ⟨⟨_, hmem⟩, (csInf_le (hbdd n hn1) hmem).trans hq_le⟩
  have h_lower : ∀ c : ℝ, c < 2 → ∀ᶠ n : ℕ in atTop, c < sInf (S n) := by
    intro c hc
    by_cases hc1 : c < 1
    · filter_upwards [eventually_ge_atTop (1 : ℕ), h_upper 3 (by norm_num)] with n hn1 ⟨hne, _⟩
      exact hc1.trans_le (le_csInf hne fun q ⟨m, hmn, _, hq⟩ ↦
        hq ▸ (one_le_div (Nat.cast_pos.mpr hn1)).mpr (Nat.cast_le.mpr hmn))
    · have hc_ge1 : 1 ≤ c := not_lt.mp hc1
      let c₁ : ℝ := (c + 2) / 2
      have hcc₁ : c < c₁ := by dsimp [c₁]; linarith
      have hc₁2 : c₁ < 2 := by dsimp [c₁]; linarith
      obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 2 ∧ 1 + δ < (2 - δ) / c₁ := by
        have hcont : ContinuousAt (fun t : ℝ ↦ (1 + t) - (2 - t) / c₁) 0 := by
          fun_prop (disch := linarith)
        obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
          (hcont.eventually (Iio_mem_nhds (show (1 + 0) - (2 - 0) / c₁ < 0 by
            rw [add_zero, sub_zero, sub_lt_zero]
            exact (one_lt_div (by linarith)).mpr hc₁2)))
        refine ⟨min (r / 2) 1, lt_min (half_pos hr_pos) one_pos,
          (min_le_right _ _).trans_lt one_lt_two,
          sub_lt_zero.mp (hr_ball (Metric.mem_ball.mpr ?_))⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hr_pos) one_pos)]
        exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        (hdp_asymp.eventually (Ioi_mem_nhds (sub_lt_self 2 hδ_pos)))
      filter_upwards [eventually_ge_atTop (max N₁ 1), h_upper 3 (by norm_num),
        hprop_asymp.eventually (Iio_mem_nhds (lt_add_of_pos_right 1 hδ_pos))]
        with n hn_max ⟨hne, _⟩ hprop_n
      have hn1 : 1 ≤ n := (le_max_right _ _).trans hn_max
      have hn_pos : (0 : ℝ) < n := by positivity
      refine lt_of_lt_of_le hcc₁ (le_csInf hne fun q ⟨m, hmn, hdp_ge, hq⟩ ↦ ?_)
      have hm_gt : ⌊c₁ * (n : ℝ)⌋₊ < m := by
        by_contra! hm_le
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (hn1.trans hmn)
        have hdp_m := hN₁ m ((le_max_left _ _).trans hn_max |>.trans hmn)
        have hdp_ge_m : (2 - δ) / (m : ℝ) < 1 - dpValue μ m 1 :=
          (div_lt_iff₀ hm_pos).mpr (by linarith)
        have hprop_le_n : 1 - prophetValue μ n 1 < (1 + δ) / (n : ℝ) :=
          (lt_div_iff₀ hn_pos).mpr (by linarith)
        have hm_le_cn : (m : ℝ) ≤ c₁ * (n : ℝ) :=
          (Nat.cast_le.mpr hm_le).trans (Nat.floor_le (by positivity))
        have h1 : (1 + δ) / (n : ℝ) < (2 - δ) / (m : ℝ) := calc
          (1 + δ) / (n : ℝ) < ((2 - δ) / c₁) / (n : ℝ) :=
              div_lt_div_of_pos_right hδ_lt.2 hn_pos
          _ = (2 - δ) / (c₁ * (n : ℝ)) := by ring
          _ ≤ (2 - δ) / (m : ℝ) :=
              div_le_div_of_nonneg_left (by linarith) hm_pos hm_le_cn
        linarith
      have hcn_lt_m : c₁ * (n : ℝ) < (m : ℝ) :=
        (Nat.lt_floor_add_one (c₁ * (n : ℝ))).trans_le (by exact_mod_cast hm_gt)
      rw [hq]
      exact (le_div_iff₀ hn_pos).mpr hcn_lt_m.le
  have hlim := (by
    rw [tendsto_order]
    refine ⟨h_lower, fun c hc ↦ ?_⟩
    let c' : ℝ := (2 + c) / 2
    exact (h_upper c' (by dsimp [c']; linarith)).mono
      fun _ h ↦ h.2.trans_lt (by dsimp [c']; linarith)
    : Tendsto (fun n : ℕ ↦ sInf (S n)) atTop (𝓝 2)).liminf_eq
  rw [← competitionComplexity_def] at hlim
  exact ⟨hlim, quantileCompetitionComplexity_one_eq_one μ⟩

/-! ### 4. Large-`k` Competition Complexity Expansion (`eq:cc-large-k`) -/

private lemma rpow_neg_inv_one_sub_taylor {γ : ℝ} (hγ0 : 0 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ≤ 1 / 2 →
      |(1 - x) ^ (-1 / γ) - (1 + x / γ)| ≤ C * x ^ 2 := by
  let p : ℝ := -1 / γ
  let C : ℝ := (1 / γ) * (1 / γ + 1) * (2 : ℝ) ^ (1 / γ + 2)
  have hC : 0 ≤ C := by positivity
  let f : ℝ → ℝ := fun t ↦ (1 - t) ^ p - (1 + t / γ)
  have hf : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt f ((1 / γ) * ((1 - t) ^ (p - 1) - 1)) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_id' t).const_sub (1 : ℝ)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ p) ((-1) * p * (1 - t) ^ (p - 1)) t :=
      h1.rpow_const (Or.inl h1t.ne')
    have h3 : HasDerivAt (fun s : ℝ ↦ 1 + s / γ) (1 / γ) t := by
      simpa only [one_div] using ((hasDerivAt_id' t).div_const γ).const_add 1
    refine (h2.sub h3).congr_deriv ?_
    dsimp [p]
    ring
  let g : ℝ → ℝ := fun t ↦ (1 / γ) * ((1 - t) ^ (p - 1) - 1)
  have hg : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt g ((1 / γ) * (1 / γ + 1) * (1 - t) ^ (p - 2)) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_id' t).const_sub (1 : ℝ)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (p - 1))
        ((-1) * (p - 1) * (1 - t) ^ (p - 1 - 1)) t :=
      h1.rpow_const (Or.inl h1t.ne')
    refine ((h2.sub_const 1).const_mul (1 / γ)).congr_deriv ?_
    dsimp [p]
    rw [show -1 / γ - 1 - 1 = -1 / γ - 2 by ring]
    ring
  have hg_bd : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      |(1 / γ) * (1 / γ + 1) * (1 - t) ^ (p - 2)| ≤ C := fun t ht ↦ by
    have h1t : 1 / 2 ≤ 1 - t := by linarith [ht.2]
    have hp2 : p - 2 ≤ 0 := by
      have : 0 < 1 / γ := one_div_pos.mpr hγ0
      dsimp [p]; rw [neg_div]; linarith
    have hpow : (1 - t) ^ (p - 2) ≤ (2 : ℝ) ^ (1 / γ + 2) := by
      calc (1 - t) ^ (p - 2) ≤ (1 / 2 : ℝ) ^ (p - 2) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) h1t hp2
        _ = (2 : ℝ) ^ (1 / γ + 2) := by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
            congr 1; dsimp [p]; ring
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hderiv_bd : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), |g t| ≤ C * |t| := fun t ht ↦ by
    have hsub : Set.Icc (-|t|) |t| ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun s hs ↦
      have h1 : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hm := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_deriv_le (C := C)
      (fun s hs ↦ (hg s (hsub hs)).differentiableAt)
      (fun s hs ↦ by
        rw [Real.norm_eq_abs, (hg s (hsub hs)).deriv]
        exact hg_bd s (hsub hs))
      ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩ (abs_le.mp le_rfl)
    have hg0 : g 0 = 0 := by simp [g]
    simpa only [Real.norm_eq_abs, hg0, sub_zero] using hm
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hsub : Set.Icc (-|x|) |x| ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun s hs ↦
    ⟨by linarith [hs.1, (abs_le.mp hx).1], by linarith [hs.2, (abs_le.mp hx).2]⟩
  have hm := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_deriv_le (C := C * |x|)
    (fun t ht ↦ (hf t (hsub ht)).differentiableAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs, (hf t (hsub ht)).deriv]
      exact (hderiv_bd t (hsub ht)).trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hC))
    ⟨neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩ (abs_le.mp le_rfl)
  have hf0 : f 0 = 0 := by simp [f]
  simpa only [f, Real.norm_eq_abs, hf0, sub_zero, mul_assoc, ← sq, sq_abs] using hm

private lemma rpow_neg_inv_expansion_of_large_k {γ M₀ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {ρ : ℕ → ℝ}
    (hρ : ∀ k : ℕ, 1 ≤ k →
      |ρ k - (1 - γ * (1 - γ) / 2 * (Real.log k / k))| ≤ M₀ / k) :
    ∃ M : ℝ, ∀ k : ℕ, 1 ≤ k →
      |ρ k ^ (-1 / γ) - (1 + (1 - γ) / 2 * (Real.log k / k))| ≤ M / k := by
  obtain ⟨C, hC_nn, hC⟩ := rpow_neg_inv_one_sub_taylor hγ0
  let c : ℝ := γ * (1 - γ) / 2
  have hc_pos : 0 < c := by dsimp [c]; exact div_pos (mul_pos hγ0 (sub_pos.mpr hγ1)) two_pos
  have hlog_div : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).congr fun _ ↦ by simp
  have hlog_sq_div : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) ^ 2 / (k : ℝ)) atTop (𝓝 0) := by
    have h1 :=
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).pow 2
    rw [zero_pow two_ne_zero] at h1
    refine h1.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun k hk ↦ ?_)
    have hk0 : (0 : ℝ) < k := by positivity
    rw [Function.comp_apply, div_pow, ← Real.rpow_natCast ((k : ℝ) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul hk0.le, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hx_lim : Tendsto (fun k : ℕ ↦ 1 - ρ k) atTop (𝓝 0) := by
    have h_abs : Tendsto (fun k : ℕ ↦ |1 - ρ k|) atTop (𝓝 0) := by
      have hhi : Tendsto (fun k : ℕ ↦ c * (Real.log (k : ℝ) / k) + |M₀| / k) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using (hlog_div.const_mul c).add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hhi
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      have hk_pos : (0 : ℝ) < k := by positivity
      have h1 := hρ k hk
      have htri : |1 - ρ k| ≤ |1 - c * (Real.log k / k) - ρ k| + |c * (Real.log k / k)| := by
        have := abs_add_le (1 - c * (Real.log k / k) - ρ k) (c * (Real.log k / k))
        rwa [show 1 - c * (Real.log k / k) - ρ k + c * (Real.log k / k) = 1 - ρ k by ring] at this
      have hbd1 : |1 - c * (Real.log k / k) - ρ k| ≤ |M₀| / k := by
        rw [abs_sub_comm]
        exact h1.trans (div_le_div_of_nonneg_right (le_abs_self M₀) hk_pos.le)
      have hbd2 : |c * (Real.log k / k)| = c * (Real.log k / k) :=
        abs_of_nonneg (mul_nonneg hc_pos.le (div_nonneg
          (Real.log_nonneg (by exact_mod_cast hk)) hk_pos.le))
      linarith
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (h_abs.congr fun k ↦ (Real.norm_eq_abs _).symm)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℕ)).and
    ((hx_lim.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))).and
      (hlog_sq_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))))
  let M₁ : ℝ := C * (2 * c ^ 2 + 2 * M₀ ^ 2) + |M₀| / γ
  let f_err : ℕ → ℝ := fun j ↦ (j : ℝ) * |ρ j ^ (-1 / γ) - (1 + (1 - γ) / 2 * (Real.log j / j))|
  let M₂ : ℝ := ∑ j ∈ Finset.Ico 1 k₀, f_err j
  refine ⟨max M₁ M₂, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by positivity
  by_cases hk_ge : k₀ ≤ k
  · obtain ⟨_, hball, hsq⟩ := hk₀ k hk_ge
    have hx_abs : |1 - ρ k| ≤ 1 / 2 := by
      simpa only [Real.dist_eq, sub_zero] using hball.le
    have ht1 : |ρ k ^ (-1 / γ) - (1 + (1 - ρ k) / γ)| ≤ C * (1 - ρ k) ^ 2 := by
      simpa only [sub_sub_cancel] using hC (1 - ρ k) hx_abs
    have hrem : |(1 + (1 - ρ k) / γ) - (1 + (1 - γ) / 2 * (Real.log k / k))| ≤
        (|M₀| / γ) / k := by
      have h_id : (1 + (1 - ρ k) / γ) - (1 + (1 - γ) / 2 * (Real.log k / k)) =
          -(ρ k - (1 - c * (Real.log k / k))) / γ := by
        dsimp [c]; field_simp [hγ0.ne']; ring
      rw [h_id, abs_div, abs_neg, abs_of_pos hγ0]
      exact (div_le_div_of_nonneg_right
        ((hρ k hk).trans (div_le_div_of_nonneg_right (le_abs_self M₀) hk_pos.le)) hγ0.le).trans_eq
        (by ring)
    have hsq_bd : (1 - ρ k) ^ 2 ≤ (2 * c ^ 2 + 2 * M₀ ^ 2) / k := by
      let r := ρ k - (1 - c * (Real.log k / k))
      have h1 : 1 - ρ k = c * (Real.log k / k) - r := by dsimp [r]; ring
      have h2 : (1 - ρ k) ^ 2 ≤ 2 * (c * (Real.log k / k)) ^ 2 + 2 * r ^ 2 := by
        rw [h1]; nlinarith [sq_nonneg (c * (Real.log k / k) + r)]
      have hlog_le : (Real.log (k : ℝ) / k) ^ 2 ≤ 1 / k := by
        have hpow : (Real.log (k : ℝ) / k) ^ 2 = (Real.log k ^ 2 / k) / k := by
          rw [div_pow, sq (k : ℝ), div_div]
        rw [hpow]
        exact div_le_div_of_nonneg_right hsq.le hk_pos.le
      have hr_le : r ^ 2 ≤ M₀ ^ 2 / k := by
        have hr_abs : |r| ≤ M₀ / k := hρ k hk
        have hsq1 : r ^ 2 ≤ (M₀ / k) ^ 2 := by
          rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg r) hr_abs 2
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        calc r ^ 2 ≤ M₀ ^ 2 / (k : ℝ) ^ 2 := by simpa [div_pow] using hsq1
          _ ≤ M₀ ^ 2 / k := div_le_div_of_nonneg_left (sq_nonneg M₀) hk_pos (by nlinarith)
      calc (1 - ρ k) ^ 2 ≤ 2 * (c ^ 2 * (1 / k)) + 2 * (M₀ ^ 2 / k) := by
            have := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ c ^ 2)
            rw [← mul_pow] at this
            nlinarith
        _ = (2 * c ^ 2 + 2 * M₀ ^ 2) / k := by ring
    have htri := abs_add_le (ρ k ^ (-1 / γ) - (1 + (1 - ρ k) / γ))
      ((1 + (1 - ρ k) / γ) - (1 + (1 - γ) / 2 * (Real.log k / k)))
    rw [show ρ k ^ (-1 / γ) - (1 + (1 - ρ k) / γ) +
        ((1 + (1 - ρ k) / γ) - (1 + (1 - γ) / 2 * (Real.log k / k))) =
      ρ k ^ (-1 / γ) - (1 + (1 - γ) / 2 * (Real.log k / k)) by ring] at htri
    have hbd : |ρ k ^ (-1 / γ) - (1 + (1 - γ) / 2 * (Real.log k / k))| ≤ M₁ / k :=
      calc |ρ k ^ (-1 / γ) - (1 + (1 - γ) / 2 * (Real.log k / k))|
          ≤ |ρ k ^ (-1 / γ) - (1 + (1 - ρ k) / γ)| +
              |(1 + (1 - ρ k) / γ) - (1 + (1 - γ) / 2 * (Real.log k / k))| := htri
        _ ≤ C * ((2 * c ^ 2 + 2 * M₀ ^ 2) / k) + (|M₀| / γ) / k :=
            add_le_add (ht1.trans (mul_le_mul_of_nonneg_left hsq_bd hC_nn)) hrem
        _ = M₁ / k := by dsimp [M₁]; ring
    exact hbd.trans (div_le_div_of_nonneg_right (le_max_left _ _) hk_pos.le)
  · have hk_mem : k ∈ Finset.Ico 1 k₀ := Finset.mem_Ico.mpr ⟨hk, not_le.mp hk_ge⟩
    have hle : f_err k ≤ M₂ := Finset.single_le_sum (f := f_err)
      (fun j _ ↦ mul_nonneg (Nat.cast_nonneg j) (abs_nonneg _)) hk_mem
    exact ((le_div_iff₀' hk_pos).mpr hle).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) hk_pos.le)

theorem competitionComplexity_large_k (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ)) :
    (∃ M_dp : ℝ, ∀ k : ℕ, 1 ≤ k →
      |competitionComplexity (dpValue μ) μ k - (1 + (1 - γ) / 2 * (Real.log k / k))| ≤
        M_dp / k) ∧
    (∃ M_ce : ℝ, ∀ k : ℕ, 1 ≤ k →
      |competitionComplexity (ceValue μ) μ k - (1 + (1 - γ) / 2 * (Real.log k / k))| ≤
        M_ce / k) := by
  obtain ⟨M₀, hM₀⟩ := dpACR_large_k
  obtain ⟨M₁, hM₁⟩ := ceACR_large_k
  obtain ⟨M_dp, hM_dp⟩ := rpow_neg_inv_expansion_of_large_k hγ0 hγ1
    (fun k hk ↦ hM₀ γ ⟨hγ0, hγ1⟩ k hk)
  obtain ⟨M_ce, hM_ce⟩ := rpow_neg_inv_expansion_of_large_k hγ0 hγ1
    (fun k hk ↦ hM₁ γ ⟨hγ0, hγ1⟩ k hk)
  refine ⟨⟨M_dp, fun k hk ↦ ?_⟩, ⟨M_ce, fun k hk ↦ ?_⟩⟩
  · rw [(competitionComplexity_frechet μ h0 hγ0 hγ1 hdoa hk).1]
    exact hM_dp k hk
  · rw [(competitionComplexity_frechet μ h0 hγ0 hγ1 hdoa hk).2]
    exact hM_ce k hk

end Papers.arxiv_2602_18756
