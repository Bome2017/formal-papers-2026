module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Li, Andi Han, Jiaojiao Jiang, Junbin
   Gao, "The Exact Worst-Case Tail Probability under Bounded Kurtosis", arXiv:2607.05226,
   https://arxiv.org/abs/2607.05226. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05226.TwoSidedAndProofDegree
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Moments.FourthMomentDeviation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2607_05226.Attainment

/-!
# Worst-Case Quantiles, Sample Averages, Margins, and Certifiable Kurtosis

Formalization of the four main applications of the exact bounded-kurtosis tail map from
*The Exact Worst-Case Tail Probability under Bounded Kurtosis* (`arXiv:2607.05226`), inside
`Papers.arxiv_2607_05226`, under standard Lean axioms:

1. **Exact worst-case quantiles (`cor:quantile`)**: `oneSidedQuantile` ($t_p(\kappa)$) and
   `twoSidedQuantile` ($t^{(2)}_p(\kappa)$), sharp chance-constraint equivalences and attainment
   (`cor_quantile_oneSided`, `cor_quantile_twoSided`), and unstandardized moment-class versions
   (`cor_quantile_oneSided_of_moments`, `cor_quantile_twoSided_of_moments`).
2. **Sample means and median-of-means (`lem:avgkurt`)**: the exact fourth-moment identity
   $\kappa_m = 3 + (\kappa - 3)/m$ for standardized i.i.d. averages (`lem_avgkurt`) and its
   exact one-sided and median-of-means block tail bounds (`sampleMean_tail_le`,
   `medianOfMeans_block_tail_le`).
3. **Exact margin bound (`cor:margin`)**: sharp upper bound and attainment for
   $\mathbb{P}(M \le 0)$ given positive mean $\gamma > 0$, variance $\sigma^2$, and fourth
   central moment at most $\kappa \sigma^4$ (`cor_margin`).
4. **Directional tails under certifiable kurtosis (`prop:certifiable`)**: multivariate
   sum-of-squares certifiable kurtosis (`IsMvSOS`, `HasCertifiableKurtosis`), sharp directional
   tail bounds with explicit degree-`4` SOS certificates outside the central regime
   (`prop_certifiable_bound`), two-sided collapse above $c(\kappa)$ (`prop_certifiable_twoSided`),
   and unimprovability on isotropic distributions for $\kappa \ge 3$
   (`prop_certifiable_unimprovable`).

## Main declarations

- `Papers.arxiv_2607_05226.oneSidedQuantile`, `Papers.arxiv_2607_05226.twoSidedQuantile`,
  `Papers.arxiv_2607_05226.cor_quantile_oneSided`,
  `Papers.arxiv_2607_05226.cor_quantile_oneSided_of_moments`,
  `Papers.arxiv_2607_05226.cor_quantile_twoSided`,
  `Papers.arxiv_2607_05226.cor_quantile_twoSided_of_moments`.
- `Papers.arxiv_2607_05226.lem_avgkurt`, `Papers.arxiv_2607_05226.sampleMean_tail_le`,
  `Papers.arxiv_2607_05226.medianOfMeans_block_tail_le`.
- `Papers.arxiv_2607_05226.cor_margin`.
- `Papers.arxiv_2607_05226.IsMvSOS`, `Papers.arxiv_2607_05226.HasCertifiableKurtosis`,
  `Papers.arxiv_2607_05226.prop_certifiable_bound`,
  `Papers.arxiv_2607_05226.prop_certifiable_twoSided`,
  `Papers.arxiv_2607_05226.prop_certifiable_unimprovable`.

## Source correspondence

- `sections/4b_consequences.tex`: `\label{cor:quantile}`, `\label{prop:certifiable}`.
- `sections/9l_consproofs.tex`: `\label{app:consproofs}`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2607_05226

/-! ### Exact worst-case quantiles (`cor:quantile`) -/

section Quantiles

/-- Exact one-sided worst-case quantile $t_p(\kappa)$ under bounded kurtosis $\kappa$. -/
@[expose]
noncomputable def oneSidedQuantile (p κ : ℝ) : ℝ :=
  if 1 / (1 + tongueRight κ ^ 2) ≤ p then Real.sqrt ((1 - p) / p)
  else Real.sqrt (1 + Real.sqrt ((κ - 1) * ((1 - p) / p)))

/-- Definitional unfolding of `oneSidedQuantile`. -/
lemma oneSidedQuantile_def (p κ : ℝ) : oneSidedQuantile p κ =
    if 1 / (1 + tongueRight κ ^ 2) ≤ p then Real.sqrt ((1 - p) / p)
    else Real.sqrt (1 + Real.sqrt ((κ - 1) * ((1 - p) / p))) := rfl

/-- Exact two-sided worst-case quantile $t^{(2)}_p(\kappa)$ under bounded kurtosis $\kappa$. -/
@[expose]
noncomputable def twoSidedQuantile (p κ : ℝ) : ℝ :=
  if 1 / κ ≤ p then 1 / Real.sqrt p
  else Real.sqrt (1 + Real.sqrt ((κ - 1) * ((1 - p) / p)))

/-- Definitional unfolding of `twoSidedQuantile`. -/
lemma twoSidedQuantile_def (p κ : ℝ) : twoSidedQuantile p κ =
    if 1 / κ ≤ p then 1 / Real.sqrt p
    else Real.sqrt (1 + Real.sqrt ((κ - 1) * ((1 - p) / p))) := rfl

private lemma one_div_one_add_tongueLeft_sq_lt_one {κ : ℝ} (hκ : 1 ≤ κ) :
    1 / (1 + tongueLeft κ ^ 2) < 1 := by
  have hb : 0 < tongueLeft κ := tongueLeft_pos hκ
  rw [div_lt_one (by positivity)]; nlinarith

private lemma regimeTwoValue_strictAntiOn {κ t₁ t₂ : ℝ} (hκ : 1 < κ) (ht₁ : 1 < t₁)
    (ht : t₁ < t₂) : regimeTwoValue t₂ κ < regimeTwoValue t₁ κ := by
  rw [regimeTwoValue_def, regimeTwoValue_def]
  have hκ1 : 0 < κ - 1 := sub_pos.mpr hκ
  have hd₁ : 0 < (t₁ ^ 2 - 1) ^ 2 + (κ - 1) := by positivity
  have h1 : 0 < t₁ ^ 2 - 1 := by nlinarith
  have h2 : 0 < t₂ ^ 2 - 1 := by nlinarith
  have ht12 : t₁ ^ 2 < t₂ ^ 2 := by nlinarith
  have hsq : (t₁ ^ 2 - 1) ^ 2 < (t₂ ^ 2 - 1) ^ 2 := by nlinarith
  exact div_lt_div_of_pos_left hκ1 hd₁ (by linarith)

private lemma tailSupOne_strictAntiOn {κ t₁ t₂ : ℝ} (hκ : 1 < κ)
    (ht₁ : tongueLeft κ ≤ t₁) (ht : t₁ < t₂) : tailSupOne t₂ κ < tailSupOne t₁ κ := by
  set b := tongueLeft κ; set c := tongueRight κ
  have hb_pos : 0 < b := tongueLeft_pos hκ.le
  have hc_gt1 : 1 < c := one_lt_tongueRight_of_one_lt hκ
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le hb_pos ht₁
  have ht₂_pos : 0 < t₂ := lt_trans ht₁_pos ht
  have hne : ∀ x : ℝ, ¬(x = 1 ∧ κ = 1) := fun _ ⟨_, hk⟩ ↦ by linarith
  by_cases ht₂c : t₂ ≤ c
  · rw [tailSupOne_eq_of_regimeI hκ.le ht₁_pos ht₁ (ht.le.trans ht₂c),
      tailSupOne_eq_of_regimeI hκ.le ht₂_pos (ht₁.trans ht.le) ht₂c]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  · push Not at ht₂c
    by_cases hc_t₁ : c ≤ t₁
    · rw [tailSupOne_eq_of_regimeII hκ.le ht₁_pos hc_t₁ (hne t₁),
        tailSupOne_eq_of_regimeII hκ.le ht₂_pos (hc_t₁.trans ht.le) (hne t₂)]
      exact regimeTwoValue_strictAntiOn hκ (lt_of_lt_of_le hc_gt1 hc_t₁) ht
    · push Not at hc_t₁
      have hv_t₂ : tailSupOne t₂ κ < 1 / (1 + c ^ 2) := by
        rw [tailSupOne_eq_of_regimeII hκ.le ht₂_pos ht₂c.le (hne t₂), gluing_regimeI_regimeII hκ]
        exact regimeTwoValue_strictAntiOn hκ hc_gt1 ht₂c
      have hv_t₁ : 1 / (1 + c ^ 2) < tailSupOne t₁ κ := by
        rw [tailSupOne_eq_of_regimeI hκ.le ht₁_pos ht₁ hc_t₁.le]
        exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
      exact hv_t₂.trans hv_t₁

private lemma oneSidedQuantile_spec {p κ : ℝ} (hκ : 1 < κ) (hp0 : 0 < p)
    (hp1 : p < 1 / (1 + tongueLeft κ ^ 2)) :
    tongueLeft κ < oneSidedQuantile p κ ∧ tailSupOne (oneSidedQuantile p κ) κ = p ∧
      ∃ μ ∈ boundedKurtosisClass κ,
        (μ : Measure ℝ).real (Set.Ici (oneSidedQuantile p κ)) = p := by
  have hp_lt1 : p < 1 := hp1.trans (one_div_one_add_tongueLeft_sq_lt_one hκ.le)
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hq_pos : 0 < (1 - p) / p := div_pos h1mp_pos hp0
  set b := tongueLeft κ; set c := tongueRight κ
  have hb_pos : 0 < b := tongueLeft_pos hκ.le
  have hc_gt1 : 1 < c := one_lt_tongueRight_of_one_lt hκ
  by_cases hbranch : 1 / (1 + c ^ 2) ≤ p
  · have htp_eq : oneSidedQuantile p κ = Real.sqrt ((1 - p) / p) := by
      rw [oneSidedQuantile_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd hbranch hn
    set tp := oneSidedQuantile p κ
    have htp_pos : 0 < tp := by rw [htp_eq]; exact Real.sqrt_pos.mpr hq_pos
    have htp_sq : tp ^ 2 = (1 - p) / p := by rw [htp_eq]; exact Real.sq_sqrt hq_pos.le
    have hval : 1 / (1 + tp ^ 2) = p := by rw [htp_sq]; field_simp [hp0.ne']; ring
    have hinv : 1 / p = 1 + tp ^ 2 := by rw [htp_sq]; field_simp [hp0.ne']; ring
    have hbt_lt : b < tp := by
      have h1 : 1 + b ^ 2 < 1 / p := by
        have hlt := (lt_div_iff₀ (by positivity : 0 < 1 + b ^ 2)).mp hp1
        rw [lt_div_iff₀ hp0]; linarith
      nlinarith
    have htc_le : tp ≤ c := by
      have h1 : 1 / p ≤ 1 + c ^ 2 := by
        have hle := (div_le_iff₀ (by positivity : 0 < 1 + c ^ 2)).mp hbranch
        rw [div_le_iff₀ hp0]; linarith
      nlinarith
    have htail_eq : tailSupOne tp κ = p :=
      (tailSupOne_eq_of_regimeI hκ.le htp_pos hbt_lt.le htc_le).trans hval
    have hkc : cantelliKurtosis tp ≤ κ := (tongue_equiv htp_pos hκ.le).mpr ⟨hbt_lt.le, htc_le⟩
    refine ⟨hbt_lt, htail_eq, (cantelliExtremalMeasure 1 tp).toProbabilityMeasure,
      boundedKurtosisClass_mono hkc (boundedKurtosisEqClass_subset _
        (cantelliExtremalMeasure_mem_boundedKurtosisEqClass htp_pos)), ?_⟩
    rw [Measure.coe_toProbabilityMeasure]
    change (cantelliExtremalMeasure 1 tp).real {x : ℝ | tp ≤ x} = p
    rw [cantelliExtremalMeasure_real_Ici zero_le_one htp_pos, hval]
  · push Not at hbranch
    have htp_eq : oneSidedQuantile p κ =
        Real.sqrt (1 + Real.sqrt ((κ - 1) * ((1 - p) / p))) := by
      rw [oneSidedQuantile_def]; exact ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_le.mpr hbranch)
    set tp := oneSidedQuantile p κ
    have hκ1 : 0 < κ - 1 := sub_pos.mpr hκ
    have htp_sq : tp ^ 2 = 1 + Real.sqrt ((κ - 1) * ((1 - p) / p)) := by
      rw [htp_eq]; exact Real.sq_sqrt (by positivity)
    have htp_gt1 : 1 < tp := by
      have hrt : 0 < Real.sqrt ((κ - 1) * ((1 - p) / p)) := Real.sqrt_pos.mpr (mul_pos hκ1 hq_pos)
      have hsq1 : 1 < tp ^ 2 := by linarith
      have htp_nn : 0 ≤ tp := by rw [htp_eq]; exact Real.sqrt_nonneg _
      nlinarith
    have htp_sub_sq : (tp ^ 2 - 1) ^ 2 = (κ - 1) * ((1 - p) / p) := by
      rw [show tp ^ 2 - 1 = Real.sqrt ((κ - 1) * ((1 - p) / p)) by linarith]
      exact Real.sq_sqrt (by positivity)
    have hval : regimeTwoValue tp κ = p := by
      rw [regimeTwoValue_def, htp_sub_sq]
      have hden : (0 : ℝ) < (κ - 1) * ((1 - p) / p) + (κ - 1) := by positivity
      field_simp [hp0.ne', hden.ne']; ring
    have hct_lt : c < tp := by
      have hp_lt_c : p < regimeTwoValue c κ := by rwa [← gluing_regimeI_regimeII hκ]
      rw [regimeTwoValue_def] at hp_lt_c
      have hDc : (0 : ℝ) < (c ^ 2 - 1) ^ 2 + (κ - 1) := by positivity
      have h1 : p * ((c ^ 2 - 1) ^ 2 + (κ - 1)) < κ - 1 := (lt_div_iff₀ hDc).mp hp_lt_c
      have h2 : (c ^ 2 - 1) ^ 2 < (κ - 1) * ((1 - p) / p) := by
        refine lt_of_mul_lt_mul_left ?_ hp0.le
        have hmul : p * ((κ - 1) * ((1 - p) / p)) = (κ - 1) * (1 - p) := by field_simp [hp0.ne']
        rw [hmul]; nlinarith
      rw [← htp_sub_sq] at h2
      have hc2_pos : 0 < c ^ 2 - 1 := by nlinarith
      have ht2_pos : 0 < tp ^ 2 - 1 := by nlinarith
      have hcsq : c ^ 2 - 1 < tp ^ 2 - 1 := by nlinarith
      nlinarith
    have hne : ¬(tp = 1 ∧ κ = 1) := fun ⟨h1, _⟩ ↦ by linarith
    have htail_eq : tailSupOne tp κ = p :=
      (tailSupOne_eq_of_regimeII hκ.le (zero_lt_one.trans htp_gt1) hct_lt.le hne).trans hval
    rcases regimeIIWitness_mem_and_tail hκ.le (zero_lt_one.trans htp_gt1) hct_lt.le hne with
      ⟨hμ_eq, hμ_tail⟩
    have hbc_lt : tongueLeft κ < tongueRight κ :=
      (tongueLeft_lt_one_of_one_lt hκ).trans (one_lt_tongueRight_of_one_lt hκ)
    exact ⟨hbc_lt.trans hct_lt, htail_eq,
      regimeIIWitness tp κ hκ.le (zero_lt_one.trans htp_gt1) hct_lt.le hne,
      boundedKurtosisEqClass_subset κ hμ_eq, hμ_tail.trans hval⟩

/-- **Corollary (`cor:quantile` (i), one-sided worst-case quantile)**: for `1 < κ`,
`0 < p < 1 / (1 + tongueLeft κ ^ 2)`, and any `t : ℝ`, `(μ : Measure ℝ).real (Set.Ici t) ≤ p`
holds for every `μ ∈ boundedKurtosisClass κ` if and only if `oneSidedQuantile p κ ≤ t`, with
equality attained at `t = oneSidedQuantile p κ`. -/
theorem cor_quantile_oneSided {p κ : ℝ} (hκ : 1 < κ) (hp0 : 0 < p)
    (hp1 : p < 1 / (1 + tongueLeft κ ^ 2)) (t : ℝ) :
    ((∀ μ ∈ boundedKurtosisClass κ, (μ : Measure ℝ).real (Set.Ici t) ≤ p) ↔
      oneSidedQuantile p κ ≤ t) ∧
    (∃ μ ∈ boundedKurtosisClass κ,
      (μ : Measure ℝ).real (Set.Ici (oneSidedQuantile p κ)) = p) := by
  rcases oneSidedQuantile_spec hκ hp0 hp1 with ⟨_, htail_tp, hwit⟩
  refine ⟨?_, hwit⟩; constructor
  · intro hall; by_contra hlt; push Not at hlt
    have hp_lt_tail : p < tailSupOne t κ := by
      by_cases hbt : tongueLeft κ ≤ t
      · rw [← htail_tp]; exact tailSupOne_strictAntiOn hκ hbt hlt
      · push Not at hbt
        have hvb : tailSupOne (tongueLeft κ) κ = 1 / (1 + tongueLeft κ ^ 2) :=
          tailSupOne_eq_of_regimeI hκ.le (tongueLeft_pos hκ.le) le_rfl
            (tongueLeft_le_tongueRight hκ.le)
        calc p < 1 / (1 + tongueLeft κ ^ 2) := hp1
          _ = tailSupOne (tongueLeft κ) κ := hvb.symm
          _ ≤ tailSupOne t κ := tailSupOne_antitone_left hbt.le κ
    have htail_le : tailSupOne t κ ≤ p := tailSupOne_le_of_forall hκ.le hall
    linarith
  · intro hle μ hμ
    calc (μ : Measure ℝ).real (Set.Ici t) ≤ tailSupOne t κ := measureReal_Ici_le_tailSupOne hμ
      _ ≤ tailSupOne (oneSidedQuantile p κ) κ := tailSupOne_antitone_left hle κ
      _ = p := htail_tp

private lemma affine_map_moments {κ a b : ℝ} {ν : ProbabilityMeasure ℝ}
    (hν : ν ∈ boundedKurtosisClass κ) :
    let μ : ProbabilityMeasure ℝ :=
      ((ν : Measure ℝ).map (fun x ↦ a + b * x)).toProbabilityMeasure
    MemLp (id : ℝ → ℝ) 4 (μ : Measure ℝ) ∧
      ∫ y, y ∂(μ : Measure ℝ) = a ∧
      ∫ y, (y - a) ^ 2 ∂(μ : Measure ℝ) = b ^ 2 ∧
      ∫ y, (y - a) ^ 4 ∂(μ : Measure ℝ) ≤ κ * b ^ 4 := by
  rcases mem_boundedKurtosisClass_iff.mp hν with ⟨hLp, h1, h2, h4⟩
  let f : ℝ → ℝ := fun x ↦ a + b * x
  have hf_meas : Measurable f := measurable_const.add (measurable_id.const_mul b)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Measure.coe_toProbabilityMeasure,
      memLp_map_measure_iff aestronglyMeasurable_id hf_meas.aemeasurable]
    have hsub : MemLp (fun x : ℝ ↦ b * x) 4 (ν : Measure ℝ) := by
      simpa [Pi.smul_def, smul_eq_mul] using hLp.const_smul b
    simpa [f, Function.comp_def, Pi.add_def] using (memLp_const a).add hsub
  · have hm := integral_map hf_meas.aemeasurable aestronglyMeasurable_id (μ := (ν : Measure ℝ))
    simp only [id_eq] at hm; rw [Measure.coe_toProbabilityMeasure, hm]; dsimp only [f]
    have hint_id : Integrable (fun x : ℝ ↦ x) (ν : Measure ℝ) := integrable_of_memLp_four hLp
    rw [integral_add (integrable_const a) (hint_id.const_mul b),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, h1, mul_zero,
      add_zero]
  · rw [Measure.coe_toProbabilityMeasure, integral_map hf_meas.aemeasurable
      (by fun_prop : Continuous fun y : ℝ ↦ (y - a) ^ 2).aestronglyMeasurable]
    simp only [f, add_sub_cancel_left]
    rw [show (fun x : ℝ ↦ (b * x) ^ 2) = fun x ↦ b ^ 2 * x ^ 2 by ext x; ring,
      integral_const_mul, h2, mul_one]
  · rw [Measure.coe_toProbabilityMeasure, integral_map hf_meas.aemeasurable
      (by fun_prop : Continuous fun y : ℝ ↦ (y - a) ^ 4).aestronglyMeasurable]
    simp only [f, add_sub_cancel_left]
    rw [show (fun x : ℝ ↦ (b * x) ^ 4) = fun x ↦ b ^ 4 * x ^ 4 by ext x; ring,
      integral_const_mul, mul_comm κ (b ^ 4)]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- Unstandardized one-sided worst-case quantile equivalence for laws with mean `μ₀`, variance
`σ ^ 2` (`0 < σ`), and fourth central moment at most `κ * σ ^ 4` (`cor:quantile` (i)). -/
theorem cor_quantile_oneSided_of_moments {p κ μ₀ σ t : ℝ} (hκ : 1 < κ) (hσ : 0 < σ)
    (hp0 : 0 < p) (hp1 : p < 1 / (1 + tongueLeft κ ^ 2)) :
    (∀ μ : ProbabilityMeasure ℝ, MemLp (id : ℝ → ℝ) 4 (μ : Measure ℝ) →
      ∫ x, x ∂(μ : Measure ℝ) = μ₀ →
      ∫ x, (x - μ₀) ^ 2 ∂(μ : Measure ℝ) = σ ^ 2 →
      ∫ x, (x - μ₀) ^ 4 ∂(μ : Measure ℝ) ≤ κ * σ ^ 4 →
      (μ : Measure ℝ).real (Set.Ici (μ₀ + t * σ)) ≤ p) ↔
    oneSidedQuantile p κ ≤ t := by
  rw [← (cor_quantile_oneSided hκ hp0 hp1 t).1]; constructor
  · intro hall ν hν
    let f : ℝ → ℝ := fun x ↦ μ₀ + σ * x
    have hf_meas : Measurable f := measurable_const.add (measurable_id.const_mul σ)
    rcases affine_map_moments (a := μ₀) (b := σ) hν with ⟨hμ_Lp, hμ_mean, hμ_var, hμ_4⟩
    have htail_eq : (ν : Measure ℝ).real (Set.Ici t) =
        (((ν : Measure ℝ).map f).toProbabilityMeasure : Measure ℝ).real (Set.Ici (μ₀ + t * σ)) := by
      rw [Measure.coe_toProbabilityMeasure, map_measureReal_apply hf_meas measurableSet_Ici]
      congr 1; ext x; simp only [f, Set.mem_preimage, Set.mem_Ici]
      exact ⟨fun hx ↦ by nlinarith, fun hx ↦ by nlinarith⟩
    rw [htail_eq]; exact hall _ hμ_Lp hμ_mean hμ_var hμ_4
  · intro hall μ hLp hmean hvar h4
    let g : ℝ → ℝ := fun x ↦ (x - μ₀) / σ
    have hg_meas : Measurable g := (measurable_id.sub measurable_const).div_const σ
    have htail_eq : (μ : Measure ℝ).real (Set.Ici (μ₀ + t * σ)) =
        (((μ : Measure ℝ).map g).toProbabilityMeasure : Measure ℝ).real (Set.Ici t) := by
      rw [Measure.coe_toProbabilityMeasure, map_measureReal_apply hg_meas measurableSet_Ici]
      congr 1; ext x; simp only [g, Set.mem_preimage, Set.mem_Ici, le_div_iff₀ hσ]
      exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩
    rw [htail_eq]; exact hall _ (standardize_mem_boundedKurtosisClass hLp hσ hmean hvar h4)

private lemma tailSupTwo_strictAntiOn {κ t₁ t₂ : ℝ} (hκ : 1 < κ) (ht₁ : 1 ≤ t₁) (ht : t₁ < t₂) :
    tailSupTwo t₂ κ < tailSupTwo t₁ κ := by
  set sκ := Real.sqrt κ
  have hsκ_gt1 : 1 < sκ := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hκ
  have hsκ_sq : sκ ^ 2 = κ := Real.sq_sqrt (by linarith)
  have hne : ∀ x : ℝ, ¬(x = 1 ∧ κ = 1) := fun _ ⟨_, hk⟩ ↦ by linarith
  by_cases ht₂s : t₂ ≤ sκ
  · have ht₁_le : t₁ ^ 2 ≤ κ := by
      rw [← hsκ_sq]; exact pow_le_pow_left₀ (by linarith) (ht.le.trans ht₂s) 2
    have ht₂_le : t₂ ^ 2 ≤ κ := by
      rw [← hsκ_sq]; exact pow_le_pow_left₀ (by linarith) ht₂s 2
    rw [tailSupTwo_eq_chebyshev ht₁ ht₁_le, tailSupTwo_eq_chebyshev (ht₁.trans ht.le) ht₂_le]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  · push Not at ht₂s
    by_cases hs_t₁ : sκ ≤ t₁
    · have ht₁_ge : κ ≤ t₁ ^ 2 := by
        rw [← hsκ_sq]; exact pow_le_pow_left₀ (by linarith) hs_t₁ 2
      have ht₂_ge : κ ≤ t₂ ^ 2 := by
        rw [← hsκ_sq]; exact pow_le_pow_left₀ (by linarith) (hs_t₁.trans ht.le) 2
      rw [tailSupTwo_eq_binding ht₁ hκ.le ht₁_ge (hne t₁),
        tailSupTwo_eq_binding (ht₁.trans ht.le) hκ.le ht₂_ge (hne t₂)]
      exact regimeTwoValue_strictAntiOn hκ (lt_of_lt_of_le hsκ_gt1 hs_t₁) ht
    · push Not at hs_t₁
      have ht₁_le : t₁ ^ 2 ≤ κ := by
        rw [← hsκ_sq]; exact pow_le_pow_left₀ (by linarith) hs_t₁.le 2
      have ht₂_ge : κ ≤ t₂ ^ 2 := by
        rw [← hsκ_sq]; exact pow_le_pow_left₀ (by linarith) ht₂s.le 2
      have hv_glue : regimeTwoValue sκ κ = 1 / κ := by
        rw [regimeTwoValue_def, hsκ_sq]
        have hden : (0 : ℝ) < (κ - 1) ^ 2 + (κ - 1) := by positivity
        field_simp [hden.ne', (show κ ≠ 0 by linarith)]; ring
      have hv_t₂ : tailSupTwo t₂ κ < 1 / κ := by
        rw [tailSupTwo_eq_binding (ht₁.trans ht.le) hκ.le ht₂_ge (hne t₂), ← hv_glue]
        exact regimeTwoValue_strictAntiOn hκ hsκ_gt1 ht₂s
      have hv_t₁ : 1 / κ < tailSupTwo t₁ κ := by
        rw [tailSupTwo_eq_chebyshev ht₁ ht₁_le]
        exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
      exact hv_t₂.trans hv_t₁

private lemma twoSidedQuantile_spec {p κ : ℝ} (hκ : 1 < κ) (hp0 : 0 < p) (hp1 : p < 1) :
    1 < twoSidedQuantile p κ ∧ tailSupTwo (twoSidedQuantile p κ) κ = p ∧
      ∃ μ ∈ boundedKurtosisClass κ,
        (μ : Measure ℝ).real {x : ℝ | twoSidedQuantile p κ ≤ |x|} = p := by
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hq_pos : 0 < (1 - p) / p := div_pos h1mp_pos hp0
  by_cases hbranch : 1 / κ ≤ p
  · have ht2_eq : twoSidedQuantile p κ = 1 / Real.sqrt p := by
      rw [twoSidedQuantile_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd hbranch hn
    set t2 := twoSidedQuantile p κ
    have hsp_lt1 : Real.sqrt p < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hp0.le hp1
    have ht2_gt1 : 1 < t2 := by rw [ht2_eq]; exact one_lt_one_div (Real.sqrt_pos.mpr hp0) hsp_lt1
    have ht2_sq : t2 ^ 2 = 1 / p := by rw [ht2_eq, div_pow, one_pow, Real.sq_sqrt hp0.le]
    have hval : 1 / t2 ^ 2 = p := by rw [ht2_sq, one_div_one_div]
    have ht2_le_κ : t2 ^ 2 ≤ κ := by
      rw [ht2_sq, div_le_iff₀ hp0]
      have h1 := (div_le_iff₀ (by linarith : 0 < κ)).mp hbranch; linarith
    rcases chebyshevTwoSidedWitness_mem_and_tail ht2_gt1.le ht2_le_κ with ⟨hμ, hμ_tail⟩
    exact ⟨ht2_gt1, (tailSupTwo_eq_chebyshev ht2_gt1.le ht2_le_κ).trans hval,
      chebyshevTwoSidedWitness t2 κ ht2_gt1.le ht2_le_κ, hμ, hμ_tail.trans hval⟩
  · push Not at hbranch
    have ht2_eq : twoSidedQuantile p κ =
        Real.sqrt (1 + Real.sqrt ((κ - 1) * ((1 - p) / p))) := by
      rw [twoSidedQuantile_def]; exact ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_le.mpr hbranch)
    set t2 := twoSidedQuantile p κ
    have hκ1 : 0 < κ - 1 := sub_pos.mpr hκ
    have ht2_sq : t2 ^ 2 = 1 + Real.sqrt ((κ - 1) * ((1 - p) / p)) := by
      rw [ht2_eq]; exact Real.sq_sqrt (by positivity)
    have ht2_gt1 : 1 < t2 := by
      have hrt : 0 < Real.sqrt ((κ - 1) * ((1 - p) / p)) := Real.sqrt_pos.mpr (mul_pos hκ1 hq_pos)
      have hsq1 : 1 < t2 ^ 2 := by linarith
      have ht2_nn : 0 ≤ t2 := by rw [ht2_eq]; exact Real.sqrt_nonneg _
      nlinarith
    have ht2_sub_sq : (t2 ^ 2 - 1) ^ 2 = (κ - 1) * ((1 - p) / p) := by
      rw [show t2 ^ 2 - 1 = Real.sqrt ((κ - 1) * ((1 - p) / p)) by linarith]
      exact Real.sq_sqrt (by positivity)
    have hval : regimeTwoValue t2 κ = p := by
      rw [regimeTwoValue_def, ht2_sub_sq]
      have hden : (0 : ℝ) < (κ - 1) * ((1 - p) / p) + (κ - 1) := by positivity
      field_simp [hp0.ne', hden.ne']; ring
    have hκ_le_t2 : κ ≤ t2 ^ 2 := by
      have h1 : p * κ < 1 := (lt_div_iff₀ (by linarith : 0 < κ)).mp hbranch
      have h2 : κ - 1 < (1 - p) / p := by rw [lt_div_iff₀ hp0]; linarith
      have h3 : (κ - 1) ^ 2 < (κ - 1) * ((1 - p) / p) := by nlinarith
      have h4 : κ - 1 < Real.sqrt ((κ - 1) * ((1 - p) / p)) := by
        calc κ - 1 = Real.sqrt ((κ - 1) ^ 2) := (Real.sqrt_sq hκ1.le).symm
          _ < Real.sqrt ((κ - 1) * ((1 - p) / p)) := Real.sqrt_lt_sqrt (sq_nonneg _) h3
      linarith
    have hne : ¬(t2 = 1 ∧ κ = 1) := fun ⟨h1, _⟩ ↦ by linarith
    rcases bindingTwoSidedWitness_mem_and_tail ht2_gt1.le hκ.le hκ_le_t2 hne with ⟨hμ_eq, hμ_tail⟩
    exact ⟨ht2_gt1, (tailSupTwo_eq_binding ht2_gt1.le hκ.le hκ_le_t2 hne).trans hval,
      bindingTwoSidedWitness t2 κ ht2_gt1.le hκ.le hκ_le_t2 hne,
      boundedKurtosisEqClass_subset κ hμ_eq, hμ_tail.trans hval⟩

/-- **Corollary (`cor:quantile` (ii), two-sided worst-case quantile)**: for `1 < κ`, `0 < p < 1`,
and any `t : ℝ`, `(μ : Measure ℝ).real {x : ℝ | t ≤ |x|} ≤ p` holds for every
`μ ∈ boundedKurtosisClass κ` if and only if `twoSidedQuantile p κ ≤ t`, with equality attained
at `t = twoSidedQuantile p κ`. -/
theorem cor_quantile_twoSided {p κ : ℝ} (hκ : 1 < κ) (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ) :
    ((∀ μ ∈ boundedKurtosisClass κ, (μ : Measure ℝ).real {x : ℝ | t ≤ |x|} ≤ p) ↔
      twoSidedQuantile p κ ≤ t) ∧
    (∃ μ ∈ boundedKurtosisClass κ,
      (μ : Measure ℝ).real {x : ℝ | twoSidedQuantile p κ ≤ |x|} = p) := by
  rcases twoSidedQuantile_spec hκ hp0 hp1 with ⟨_, htail_t2, hwit⟩
  refine ⟨?_, hwit⟩; constructor
  · intro hall; by_contra hlt; push Not at hlt
    have hp_lt_tail : p < tailSupTwo t κ := by
      by_cases ht1 : 1 ≤ t
      · rw [← htail_t2]; exact tailSupTwo_strictAntiOn hκ ht1 hlt
      · push Not at ht1
        calc p < 1 := hp1
          _ = tailSupTwo 1 κ := (tailSupTwo_eq_one_of_le_one hκ.le zero_lt_one le_rfl).symm
          _ ≤ tailSupTwo t κ := tailSupTwo_antitone_left ht1.le κ
    have htail_le : tailSupTwo t κ ≤ p := tailSupTwo_le_of_forall hκ.le hall
    linarith
  · intro hle μ hμ
    calc (μ : Measure ℝ).real {x : ℝ | t ≤ |x|}
        ≤ tailSupTwo t κ := measureReal_abs_ge_le_tailSupTwo hμ
      _ ≤ tailSupTwo (twoSidedQuantile p κ) κ := tailSupTwo_antitone_left hle κ
      _ = p := htail_t2

/-- Unstandardized two-sided worst-case quantile equivalence for laws with mean `μ₀`, variance
`σ ^ 2` (`0 < σ`), and fourth central moment at most `κ * σ ^ 4` (`cor:quantile` (ii)). -/
theorem cor_quantile_twoSided_of_moments {p κ μ₀ σ t : ℝ} (hκ : 1 < κ) (hσ : 0 < σ)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ μ : ProbabilityMeasure ℝ, MemLp (id : ℝ → ℝ) 4 (μ : Measure ℝ) →
      ∫ x, x ∂(μ : Measure ℝ) = μ₀ →
      ∫ x, (x - μ₀) ^ 2 ∂(μ : Measure ℝ) = σ ^ 2 →
      ∫ x, (x - μ₀) ^ 4 ∂(μ : Measure ℝ) ≤ κ * σ ^ 4 →
      (μ : Measure ℝ).real {x : ℝ | t * σ ≤ |x - μ₀|} ≤ p) ↔
    twoSidedQuantile p κ ≤ t := by
  rw [← (cor_quantile_twoSided hκ hp0 hp1 t).1]; constructor
  · intro hall ν hν
    let f : ℝ → ℝ := fun x ↦ μ₀ + σ * x
    have hf_meas : Measurable f := measurable_const.add (measurable_id.const_mul σ)
    rcases affine_map_moments (a := μ₀) (b := σ) hν with ⟨hμ_Lp, hμ_mean, hμ_var, hμ_4⟩
    have hmeas_set : MeasurableSet {x : ℝ | t * σ ≤ |x - μ₀|} :=
      measurableSet_le measurable_const
        (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
    have htail_eq : (ν : Measure ℝ).real {x : ℝ | t ≤ |x|} =
        (((ν : Measure ℝ).map f).toProbabilityMeasure : Measure ℝ).real
          {x : ℝ | t * σ ≤ |x - μ₀|} := by
      rw [Measure.coe_toProbabilityMeasure, map_measureReal_apply hf_meas hmeas_set]
      congr 1; ext x
      simp only [f, Set.mem_preimage, Set.mem_ofPred_eq, add_sub_cancel_left, abs_mul,
        abs_of_pos hσ, mul_comm σ]
      exact ⟨fun hx ↦ mul_le_mul_of_nonneg_right hx hσ.le, fun hx ↦ le_of_mul_le_mul_right hx hσ⟩
    rw [htail_eq]; exact hall _ hμ_Lp hμ_mean hμ_var hμ_4
  · intro hall μ hLp hmean hvar h4
    let g : ℝ → ℝ := fun x ↦ (x - μ₀) / σ
    have hg_meas : Measurable g := (measurable_id.sub measurable_const).div_const σ
    have htail_eq : (μ : Measure ℝ).real {x : ℝ | t * σ ≤ |x - μ₀|} =
        (((μ : Measure ℝ).map g).toProbabilityMeasure : Measure ℝ).real {x : ℝ | t ≤ |x|} := by
      rw [Measure.coe_toProbabilityMeasure, map_measureReal_apply hg_meas
        (measurableSet_le measurable_const continuous_abs.measurable)]
      congr 1; ext x
      simp only [g, Set.mem_preimage, Set.mem_ofPred_eq, abs_div, abs_of_pos hσ, le_div_iff₀ hσ]
    rw [htail_eq]; exact hall _ (standardize_mem_boundedKurtosisClass hLp hσ hmean hvar h4)

end Quantiles

/-! ### Sample means and median-of-means (`lem:avgkurt`) -/

section SampleMeans

private lemma integrable_sum_finset {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha, Pi.add_def] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_sum_finset {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha, Pi.add_def] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma abs_mul4_le_sum_pow_four (a b c d : ℝ) :
    |a * b * c * d| ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  have hab : 2 * |a| * |b| ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have hcd : 2 * |c| * |d| ≤ c ^ 2 + d ^ 2 := by
    nlinarith [sq_nonneg (|c| - |d|), sq_abs c, sq_abs d]
  have hab_sq : 2 * a ^ 2 * b ^ 2 ≤ a ^ 4 + b ^ 4 := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have hcd_sq : 2 * c ^ 2 * d ^ 2 ≤ c ^ 4 + d ^ 4 := by nlinarith [sq_nonneg (c ^ 2 - d ^ 2)]
  have hprod : 4 * |a * b * c * d| ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    calc 4 * |a * b * c * d| = (2 * |a| * |b|) * (2 * |c| * |d|) := by
          rw [abs_mul, abs_mul, abs_mul]; ring
      _ ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := mul_le_mul hab hcd (by positivity) (by positivity)
  have hsq : 2 * (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) ≤
      (a ^ 2 + b ^ 2) ^ 2 + (c ^ 2 + d ^ 2) ^ 2 := by
    nlinarith [sq_nonneg ((a ^ 2 + b ^ 2) - (c ^ 2 + d ^ 2))]
  have hnn : 0 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by positivity
  linarith [abs_nonneg (a * b * c * d)]

private lemma integrable_mul4_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f₁ f₂ f₃ f₄ : Ω → ℝ}
    (h₁ : MemLp f₁ 4 P) (h₂ : MemLp f₂ 4 P) (h₃ : MemLp f₃ 4 P) (h₄ : MemLp f₄ 4 P) :
    Integrable (fun ω ↦ f₁ ω * f₂ ω * f₃ ω * f₄ ω) P :=
  ((((integrable_pow_four_of_memLp_four h₁).add (integrable_pow_four_of_memLp_four h₂)).add
    (integrable_pow_four_of_memLp_four h₃)).add (integrable_pow_four_of_memLp_four h₄)).mono'
    ((((h₁.aestronglyMeasurable.mul h₂.aestronglyMeasurable).mul h₃.aestronglyMeasurable).mul
      h₄.aestronglyMeasurable))
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_mul4_le_sum_pow_four _ _ _ _)

private lemma sum_pow_four_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (∑ i, a i) ^ 4 = ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, a i₁ * a i₂ * a i₃ * a i₄ := by
  calc (∑ i, a i) ^ 4 = ((∑ i₁, a i₁) * (∑ i₂, a i₂)) * ((∑ i₃, a i₃) * (∑ i₄, a i₄)) := by ring
    _ = ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, a i₁ * a i₂ * a i₃ * a i₄ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
          Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun i₄ _ ↦ by ring

private lemma sum_ite_ne_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (f : ι → ℝ) :
    (∑ j : ι, if j ≠ i then f j else 0) = ∑ j ∈ Finset.univ.erase i, f j := by
  rw [← Finset.sum_filter]; congr 1; ext j; simp

private def quadMult {ι : Type*} [DecidableEq ι] (i j k l s : ι) : ℕ :=
  (if i = s then 1 else 0) + (if j = s then 1 else 0) +
    (if k = s then 1 else 0) + (if l = s then 1 else 0)

private lemma quad_eq_prod_quadMult {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (i j k l : ι) :
    x i * x j * x k * x l = ∏ s ∈ ({i, j, k, l} : Finset ι), x s ^ quadMult i j k l s := by
  have h1 : ∀ s : ι, x s ^ quadMult i j k l s =
      (if i = s then x s else 1) * (if j = s then x s else 1) *
      (if k = s then x s else 1) * (if l = s then x s else 1) := fun s ↦ by
    dsimp only [quadMult]; split_ifs <;> ring
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_ite_eq]
  simp [Finset.mem_insert, Finset.mem_singleton]

private lemma integral_quad_eq_zero_of_isolated {ι : Type*} [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P) (hLp : ∀ r, MemLp (Y r) 4 P)
    (hmean : ∀ r, ∫ ω, Y r ω ∂P = 0) {i j k l r : ι}
    (hr : r ∈ ({i, j, k, l} : Finset ι)) (hm : quadMult i j k l r = 1) :
    ∫ ω, Y i ω * Y j ω * Y k ω * Y l ω ∂P = 0 := by
  let S : Finset ι := {i, j, k, l}
  have hprod_eq : (fun ω ↦ Y i ω * Y j ω * Y k ω * Y l ω) =
      fun ω ↦ ∏ s : S, Y s.1 ω ^ quadMult i j k l s.1 := by
    ext ω; rw [quad_eq_prod_quadMult (fun s ↦ Y s ω) i j k l, ← Finset.prod_coe_sort]
  rw [hprod_eq]
  have hind_S : iIndepFun (fun s : S ↦ Y s.1) P := hindep.precomp Subtype.val_injective
  rw [hind_S.integral_fun_prod_comp (fun s ↦ (hLp s.1).aemeasurable)
    (fun s ↦ (continuous_pow _).aestronglyMeasurable)]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨r, hr⟩) (by simp [hm, hmean r])

private lemma integral_quad_pair {ι : Type*}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P) (hLp : ∀ r, MemLp (Y r) 4 P)
    {a b : ι} (hab : a ≠ b) :
    ∫ ω, Y a ω ^ 2 * Y b ω ^ 2 ∂P = (∫ ω, Y a ω ^ 2 ∂P) * (∫ ω, Y b ω ^ 2 ∂P) := by
  classical
  let S : Finset ι := {a, b}
  have hprod_eq : (fun ω ↦ Y a ω ^ 2 * Y b ω ^ 2) = fun ω ↦ ∏ s : S, Y s.1 ω ^ 2 := by
    ext ω; rw [Finset.prod_coe_sort S (fun s ↦ Y s ω ^ 2)]; simp [S, Finset.prod_pair hab]
  rw [hprod_eq]
  have hind_S : iIndepFun (fun s : S ↦ Y s.1) P := hindep.precomp Subtype.val_injective
  rw [hind_S.integral_fun_prod_comp (fun s ↦ (hLp s.1).aemeasurable)
    (fun s ↦ (continuous_pow 2).aestronglyMeasurable),
    Finset.prod_coe_sort S (fun s ↦ ∫ ω, Y s ω ^ 2 ∂P)]
  simp [S, Finset.prod_pair hab]

private lemma integral_quad_zero_of {ι : Type*} [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P) (hLp : ∀ r, MemLp (Y r) 4 P)
    (hmean : ∀ r, ∫ ω, Y r ω ∂P = 0) {i j k l : ι} (r : ι)
    (hr : r ∈ ({i, j, k, l} : Finset ι)) (hm : quadMult i j k l r = 1) :
    ∫ ω, Y i ω * Y j ω * Y k ω * Y l ω ∂P =
      (if i = j ∧ j = k ∧ k = l then ∫ ω, Y i ω ^ 4 ∂P else 0) +
      (if i = j ∧ k = l ∧ i ≠ k then (∫ ω, Y i ω ^ 2 ∂P) * (∫ ω, Y k ω ^ 2 ∂P) else 0) +
      (if i = k ∧ j = l ∧ i ≠ j then (∫ ω, Y i ω ^ 2 ∂P) * (∫ ω, Y j ω ^ 2 ∂P) else 0) +
      (if i = l ∧ j = k ∧ i ≠ j then (∫ ω, Y i ω ^ 2 ∂P) * (∫ ω, Y j ω ^ 2 ∂P) else 0) := by
  rw [integral_quad_eq_zero_of_isolated hindep hLp hmean hr hm]
  dsimp only [quadMult] at hm
  by_cases h1 : i = j ∧ j = k ∧ k = l
  · rcases h1 with ⟨rfl, rfl, rfl⟩; split_ifs at hm <;> omega
  by_cases h2 : i = j ∧ k = l ∧ i ≠ k
  · rcases h2 with ⟨rfl, rfl, _⟩; split_ifs at hm <;> omega
  by_cases h3 : i = k ∧ j = l ∧ i ≠ j
  · rcases h3 with ⟨rfl, rfl, _⟩; split_ifs at hm <;> omega
  by_cases h4 : i = l ∧ j = k ∧ i ≠ j
  · rcases h4 with ⟨rfl, rfl, _⟩; split_ifs at hm <;> omega
  simp [h1, h2, h3, h4]

private lemma integral_quad_eval {ι : Type*} [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P) (hLp : ∀ r, MemLp (Y r) 4 P)
    (hmean : ∀ r, ∫ ω, Y r ω ∂P = 0) (i j k l : ι) :
    ∫ ω, Y i ω * Y j ω * Y k ω * Y l ω ∂P =
      (if i = j ∧ j = k ∧ k = l then ∫ ω, Y i ω ^ 4 ∂P else 0) +
      (if i = j ∧ k = l ∧ i ≠ k then (∫ ω, Y i ω ^ 2 ∂P) * (∫ ω, Y k ω ^ 2 ∂P) else 0) +
      (if i = k ∧ j = l ∧ i ≠ j then (∫ ω, Y i ω ^ 2 ∂P) * (∫ ω, Y j ω ^ 2 ∂P) else 0) +
      (if i = l ∧ j = k ∧ i ≠ j then (∫ ω, Y i ω ^ 2 ∂P) * (∫ ω, Y j ω ^ 2 ∂P) else 0) := by
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      by_cases hil : i = l
      · subst hil
        simp only [and_self, ↓reduceIte, ne_eq, not_true_eq_false, and_false, add_zero]
        congr 1; ext ω; ring
      · exact integral_quad_zero_of hindep hLp hmean l (by simp)
          (by dsimp only [quadMult]; simp [hil])
    · by_cases hil : i = l
      · subst hil
        exact integral_quad_zero_of hindep hLp hmean k (by simp)
          (by dsimp only [quadMult]; simp [hik])
      · by_cases hkl : k = l
        · subst hkl
          simp only [hik, ↓reduceIte, ne_eq, not_false_eq_true, and_self, false_and, true_and,
            zero_add, add_zero]
          rw [show (fun ω ↦ Y i ω * Y i ω * Y k ω * Y k ω) = fun ω ↦ Y i ω ^ 2 * Y k ω ^ 2 by
            ext ω; ring]
          exact integral_quad_pair hindep hLp hik
        · exact integral_quad_zero_of hindep hLp hmean k (by simp)
            (by dsimp only [quadMult]; simp [hik, Ne.symm hkl])
  · by_cases hik : i = k
    · subst hik
      by_cases hil : i = l
      · subst hil
        exact integral_quad_zero_of hindep hLp hmean j (by simp)
          (by dsimp only [quadMult]; simp [hij])
      · by_cases hjl : j = l
        · subst hjl
          simp only [hij, Ne.symm hij, ↓reduceIte, ne_eq, not_false_eq_true, and_self, false_and,
            zero_add, add_zero]
          rw [show (fun ω ↦ Y i ω * Y j ω * Y i ω * Y j ω) = fun ω ↦ Y i ω ^ 2 * Y j ω ^ 2 by
            ext ω; ring]
          exact integral_quad_pair hindep hLp hij
        · exact integral_quad_zero_of hindep hLp hmean j (by simp)
            (by dsimp only [quadMult]; simp [hij, Ne.symm hjl])
    · by_cases hil : i = l
      · subst hil
        by_cases hjk : j = k
        · subst hjk
          simp only [hij, Ne.symm hij, ↓reduceIte, ne_eq, not_false_eq_true, and_self, false_and,
            true_and, zero_add]
          rw [show (fun ω ↦ Y i ω * Y j ω * Y j ω * Y i ω) = fun ω ↦ Y i ω ^ 2 * Y j ω ^ 2 by
            ext ω; ring]
          exact integral_quad_pair hindep hLp hij
        · exact integral_quad_zero_of hindep hLp hmean j (by simp)
            (by dsimp only [quadMult]; simp [hij, Ne.symm hjk])
      · exact integral_quad_zero_of hindep hLp hmean i (by simp)
          (by dsimp only [quadMult]; simp [Ne.symm hij, Ne.symm hik, Ne.symm hil])

private lemma integral_sum_pow_four_of_iIndepFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P) (hLp : ∀ r, MemLp (Y r) 4 P)
    (hmean : ∀ r, ∫ ω, Y r ω ∂P = 0) :
    ∫ ω, (∑ i, Y i ω) ^ 4 ∂P =
      ∑ i, ∫ ω, Y i ω ^ 4 ∂P +
        3 * ∑ i, ∑ j ∈ Finset.univ.erase i, (∫ ω, Y i ω ^ 2 ∂P) * (∫ ω, Y j ω ^ 2 ∂P) := by
  have hint_quad : ∀ i j k l : ι, Integrable (fun ω ↦ Y i ω * Y j ω * Y k ω * Y l ω) P :=
    fun i j k l ↦ integrable_mul4_of_memLp_four (hLp i) (hLp j) (hLp k) (hLp l)
  have hexp : (fun ω ↦ (∑ i, Y i ω) ^ 4) =
      fun ω ↦ ∑ i, ∑ j, ∑ k, ∑ l, Y i ω * Y j ω * Y k ω * Y l ω := by
    ext ω; exact sum_pow_four_eq fun i ↦ Y i ω
  rw [hexp, integral_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦
    integrable_sum_finset _ fun k _ ↦ integrable_sum_finset _ fun l _ ↦ hint_quad i j k l]
  simp_rw [integral_sum_finset _ fun j _ ↦ integrable_sum_finset _ fun k _ ↦
    integrable_sum_finset _ fun l _ ↦ hint_quad _ j k l]
  simp_rw [integral_sum_finset _ fun k _ ↦ integrable_sum_finset _ fun l _ ↦ hint_quad _ _ k l]
  simp_rw [integral_sum_finset _ fun l _ ↦ hint_quad _ _ _ l]
  simp_rw [integral_quad_eval hindep hLp hmean]
  simp only [Finset.sum_add_distrib]
  have hdiag : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      if i = j ∧ j = k ∧ k = l then ∫ ω, Y i ω ^ 4 ∂P else 0) =
      ∑ i : ι, ∫ ω, Y i ω ^ 4 ∂P := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have h1 : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      if i = j ∧ k = l ∧ i ≠ k then (∫ ω, Y i ω ^ 2 ∂P) * (∫ ω, Y k ω ^ 2 ∂P) else 0) =
      ∑ i : ι, ∑ k ∈ Finset.univ.erase i, (∫ ω, Y i ω ^ 2 ∂P) * (∫ ω, Y k ω ^ 2 ∂P) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · have hinner : ∀ k : ι, (∑ l : ι, if i = i ∧ k = l ∧ i ≠ k then
          (∫ ω, Y i ω ^ 2 ∂P) * (∫ ω, Y k ω ^ 2 ∂P) else 0) =
          if k ≠ i then (∫ ω, Y i ω ^ 2 ∂P) * (∫ ω, Y k ω ^ 2 ∂P) else 0 := fun k ↦ by
        rw [Finset.sum_eq_single k]
        · by_cases hik : i = k <;> simp [hik, eq_comm]
        · intro l _ hlk; simp [hlk.symm]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      rw [Finset.sum_congr rfl fun k _ ↦ hinner k]; exact sum_ite_ne_univ i _
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have h2 : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      if i = k ∧ j = l ∧ i ≠ j then (∫ ω, Y i ω ^ 2 ∂P) * (∫ ω, Y j ω ^ 2 ∂P) else 0) =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (∫ ω, Y i ω ^ 2 ∂P) * (∫ ω, Y j ω ^ 2 ∂P) := by
    rw [← h1]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  have h3 : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      if i = l ∧ j = k ∧ i ≠ j then (∫ ω, Y i ω ^ 2 ∂P) * (∫ ω, Y j ω ^ 2 ∂P) else 0) =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (∫ ω, Y i ω ^ 2 ∂P) * (∫ ω, Y j ω ^ 2 ∂P) := by
    rw [← h1]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hdiag, h1, h2, h3]
  ring

private lemma integral_sum_sq_of_iIndepFun {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P) (hLp : ∀ r, MemLp (Y r) 4 P)
    (hmean : ∀ r, ∫ ω, Y r ω ∂P = 0) :
    ∫ ω, (∑ i, Y i ω) ^ 2 ∂P = ∑ i, ∫ ω, Y i ω ^ 2 ∂P := by
  have hint_prod : ∀ i j : ι, Integrable (fun ω ↦ Y i ω * Y j ω) P := fun i j ↦
    ((hLp i).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
      ((hLp j).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
  have hexp : (fun ω ↦ (∑ i, Y i ω) ^ 2) = fun ω ↦ ∑ i, ∑ j, Y i ω * Y j ω := by
    ext ω; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [hexp, integral_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦ hint_prod i j]
  simp_rw [integral_sum_finset _ fun j _ ↦ hint_prod _ j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp_rw [sq]
  · intro j _ hji
    have hind_ij : IndepFun (Y i) (Y j) P := hindep.indepFun hji.symm
    have hmul := hind_ij.integral_mul_eq_mul_integral (hLp i).aestronglyMeasurable
      (hLp j).aestronglyMeasurable
    simp only [Pi.mul_apply] at hmul
    rw [hmul, hmean i, hmean j, mul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- **Lemma (`lem:avgkurt`, kurtosis of an average)**: for `0 < m` and i.i.d. observations
`X : Fin m → Ω → ℝ` with mean `μ₀`, variance `σ ^ 2` (`0 < σ`), and fourth central moment
`κ * σ ^ 4`, the standardized sample mean `S_m ω = √m * ((∑ i, X i ω) / m - μ₀) / σ` has law in
`boundedKurtosisEqClass (3 + (κ - 3) / m)` (hence `MemLp S_m 4 P`, mean `0`, variance `1`, and
fourth moment `3 + (κ - 3) / m`). -/
theorem lem_avgkurt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} (hm : 0 < m) {X : Fin m → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hm⟩) P P)
    (hLp : MemLp (X ⟨0, hm⟩) 4 P) {μ₀ σ κ : ℝ} (hσ : 0 < σ)
    (hmean : ∫ ω, X ⟨0, hm⟩ ω ∂P = μ₀)
    (hvar : ∫ ω, (X ⟨0, hm⟩ ω - μ₀) ^ 2 ∂P = σ ^ 2)
    (h4 : ∫ ω, (X ⟨0, hm⟩ ω - μ₀) ^ 4 ∂P = κ * σ ^ 4) :
    (P.map (fun ω ↦ Real.sqrt m * ((∑ i, X i ω) / m - μ₀) / σ)).toProbabilityMeasure ∈
      boundedKurtosisEqClass (3 + (κ - 3) / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsm_sq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_pos.le
  let Y : Fin m → Ω → ℝ := fun i ω ↦ (X i ω - μ₀) / σ
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun _ x ↦ (x - μ₀) / σ) fun _ ↦ (measurable_id.sub measurable_const).div_const σ
  have hXi_Lp : ∀ i, MemLp (X i) 4 P := fun i ↦ ((hident i).memLp_iff).mpr hLp
  have hY_Lp : ∀ i, MemLp (Y i) 4 P := fun i ↦ by
    have hsub : MemLp (fun ω ↦ X i ω - μ₀) 4 P := by
      simpa [Pi.sub_def] using (hXi_Lp i).sub (memLp_const μ₀)
    simpa [Y, Pi.smul_def, smul_eq_mul, div_eq_inv_mul] using hsub.const_smul σ⁻¹
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
    simp only [Y]; rw [integral_div, integral_sub (integrable_of_memLp_four (hXi_Lp i))
      (integrable_const μ₀), integral_const, probReal_univ, smul_eq_mul, one_mul,
      (hident i).integral_eq.trans hmean, sub_self, zero_div]
  have hY_sq : ∀ i, ∫ ω, Y i ω ^ 2 ∂P = 1 := fun i ↦ by
    have hid2 : IdentDistrib (fun ω ↦ (X i ω - μ₀) ^ 2) (fun ω ↦ (X ⟨0, hm⟩ ω - μ₀) ^ 2) P P :=
      (hident i).comp ((measurable_id.sub measurable_const).pow_const 2)
    rw [show (fun ω ↦ Y i ω ^ 2) = fun ω ↦ (X i ω - μ₀) ^ 2 / σ ^ 2 by ext ω; dsimp [Y]; ring,
      integral_div, hid2.integral_eq.trans hvar, div_self (pow_ne_zero 2 hσ.ne')]
  have hY_4 : ∀ i, ∫ ω, Y i ω ^ 4 ∂P = κ := fun i ↦ by
    have hid4 : IdentDistrib (fun ω ↦ (X i ω - μ₀) ^ 4) (fun ω ↦ (X ⟨0, hm⟩ ω - μ₀) ^ 4) P P :=
      (hident i).comp ((measurable_id.sub measurable_const).pow_const 4)
    rw [show (fun ω ↦ Y i ω ^ 4) = fun ω ↦ (X i ω - μ₀) ^ 4 / σ ^ 4 by ext ω; dsimp [Y]; ring,
      integral_div, hid4.integral_eq.trans h4, mul_div_cancel_right₀ κ (pow_ne_zero 4 hσ.ne')]
  let S : Ω → ℝ := fun ω ↦ Real.sqrt m * ((∑ i, X i ω) / m - μ₀) / σ
  have hS_eq : S = fun ω ↦ (∑ i, Y i ω) / Real.sqrt m := by
    ext ω; dsimp only [S]
    have hsum_sub : ∑ i : Fin m, (X i ω - μ₀) = (∑ i, X i ω) - m * μ₀ := by
      simp [Finset.sum_sub_distrib]
    have hdiv_m : Real.sqrt m / (m : ℝ) = 1 / Real.sqrt m := by
      calc Real.sqrt m / (m : ℝ) = Real.sqrt m / Real.sqrt m ^ 2 := by rw [hsm_sq]
        _ = 1 / Real.sqrt m := by field_simp [hsm_pos.ne']
    calc Real.sqrt m * ((∑ i, X i ω) / m - μ₀) / σ
        = (Real.sqrt m / m) * ((∑ i, (X i ω - μ₀)) / σ) := by
          rw [hsum_sub]; field_simp [hm_pos.ne', hσ.ne']
      _ = (1 / Real.sqrt m) * ∑ i, Y i ω := by rw [hdiv_m]; simp only [Y, Finset.sum_div]
      _ = (∑ i, Y i ω) / Real.sqrt m := by ring
  have hS_Lp : MemLp S 4 P := by
    rw [hS_eq]; simpa [Pi.smul_def, smul_eq_mul, div_eq_inv_mul] using
      (memLp_sum_finset _ fun i _ ↦ hY_Lp i).const_smul (Real.sqrt m)⁻¹
  rw [map_mem_boundedKurtosisEqClass_iff hS_Lp.aemeasurable]
  refine ⟨hS_Lp, ?_, ?_, ?_⟩
  · rw [hS_eq, integral_div, integral_sum_finset _ fun i _ ↦ integrable_of_memLp_four (hY_Lp i)]
    simp [hY_mean]
  · rw [hS_eq, show (fun ω ↦ ((∑ i, Y i ω) / Real.sqrt m) ^ 2) =
        fun ω ↦ (∑ i, Y i ω) ^ 2 / m by ext ω; rw [div_pow, hsm_sq],
      integral_div, integral_sum_sq_of_iIndepFun hY_indep hY_Lp hY_mean]
    simp [hY_sq, div_self hm_pos.ne']
  · rw [hS_eq]
    have hsm_4 : Real.sqrt m ^ 4 = (m : ℝ) ^ 2 := by
      calc Real.sqrt m ^ 4 = (Real.sqrt m ^ 2) ^ 2 := by ring
        _ = (m : ℝ) ^ 2 := by rw [hsm_sq]
    rw [show (fun ω ↦ ((∑ i, Y i ω) / Real.sqrt m) ^ 4) =
        fun ω ↦ (∑ i, Y i ω) ^ 4 / (m : ℝ) ^ 2 by ext ω; rw [div_pow, hsm_4],
      integral_div, integral_sum_pow_four_of_iIndepFun hY_indep hY_Lp hY_mean]
    simp only [hY_4, hY_sq, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
    field_simp [hm_pos.ne']; ring

private lemma sampleMean_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 0 < m) {X : Fin m → Ω → ℝ}
    (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hm⟩) P P)
    (hLp : MemLp (X ⟨0, hm⟩) 4 P) (μ₀ σ : ℝ) :
    AEMeasurable (fun ω ↦ Real.sqrt m * ((∑ i, X i ω) / m - μ₀) / σ) P :=
  ((((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    (((hident i).memLp_iff).mpr hLp).aemeasurable).div_const (m : ℝ)).sub
    aemeasurable_const).const_mul (Real.sqrt m)).div_const σ

/-- Exact one-sided tail bound for the sample mean `(∑ i, X i ω) / m` under bounded kurtosis
(`lem:avgkurt` composed with `thm:main-map`). -/
theorem sampleMean_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} (hm : 0 < m) {X : Fin m → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hm⟩) P P)
    (hLp : MemLp (X ⟨0, hm⟩) 4 P) {μ₀ σ κ t : ℝ} (hσ : 0 < σ)
    (hmean : ∫ ω, X ⟨0, hm⟩ ω ∂P = μ₀)
    (hvar : ∫ ω, (X ⟨0, hm⟩ ω - μ₀) ^ 2 ∂P = σ ^ 2)
    (h4 : ∫ ω, (X ⟨0, hm⟩ ω - μ₀) ^ 4 ∂P = κ * σ ^ 4) :
    P.real {ω | t * σ / Real.sqrt m ≤ (∑ i, X i ω) / m - μ₀} ≤
      tailSupOne t (3 + (κ - 3) / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  let S : Ω → ℝ := fun ω ↦ Real.sqrt m * ((∑ i, X i ω) / m - μ₀) / σ
  have hS_cls : (P.map S).toProbabilityMeasure ∈ boundedKurtosisClass (3 + (κ - 3) / m) :=
    boundedKurtosisEqClass_subset _ (lem_avgkurt hm hindep hident hLp hσ hmean hvar h4)
  have hevent : P.real {ω | t * σ / Real.sqrt m ≤ (∑ i, X i ω) / m - μ₀} =
      ((P.map S).toProbabilityMeasure : Measure ℝ).real (Set.Ici t) := by
    rw [Measure.coe_toProbabilityMeasure, map_measureReal_apply_of_aemeasurable
      (sampleMean_aemeasurable hm hident hLp μ₀ σ) measurableSet_Ici]
    congr 1; ext ω
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_le_iff₀ hsm_pos,
      le_div_iff₀ hσ]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hevent]; exact measureReal_Ici_le_tailSupOne hS_cls

/-- Exact per-block two-sided deviation bound at threshold `2 * (σ / √m)` for median-of-means
blocks of size `m` (`lem:avgkurt` composed with `thm:twosided`). -/
theorem medianOfMeans_block_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {X : Fin m → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hm⟩) P P)
    (hLp : MemLp (X ⟨0, hm⟩) 4 P) {μ₀ σ κ : ℝ} (hσ : 0 < σ) (hκ : 1 ≤ κ)
    (hmean : ∫ ω, X ⟨0, hm⟩ ω ∂P = μ₀)
    (hvar : ∫ ω, (X ⟨0, hm⟩ ω - μ₀) ^ 2 ∂P = σ ^ 2)
    (h4 : ∫ ω, (X ⟨0, hm⟩ ω - μ₀) ^ 4 ∂P = κ * σ ^ 4) :
    let κB := 3 + (κ - 3) / m
    P.real {ω | 2 * (σ / Real.sqrt m) ≤ |(∑ i, X i ω) / m - μ₀|} ≤ tailSupTwo 2 κB ∧
      tailSupTwo 2 κB = min (1 / 4 : ℝ) ((κB - 1) / (8 + κB)) := by
  dsimp only
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  set κB := 3 + (κ - 3) / m
  have hκB_ge1 : 1 ≤ κB := by
    have hdiv : -2 ≤ (κ - 3) / m := by rw [le_div_iff₀ hm_pos]; nlinarith
    dsimp only [κB]; linarith
  let S : Ω → ℝ := fun ω ↦ Real.sqrt m * ((∑ i, X i ω) / m - μ₀) / σ
  have hS_cls : (P.map S).toProbabilityMeasure ∈ boundedKurtosisClass κB :=
    boundedKurtosisEqClass_subset _ (lem_avgkurt hm hindep hident hLp hσ hmean hvar h4)
  have hmeas_set : MeasurableSet {x : ℝ | (2 : ℝ) ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hevent : P.real {ω | 2 * (σ / Real.sqrt m) ≤ |(∑ i, X i ω) / m - μ₀|} =
      ((P.map S).toProbabilityMeasure : Measure ℝ).real {x : ℝ | (2 : ℝ) ≤ |x|} := by
    rw [Measure.coe_toProbabilityMeasure, map_measureReal_apply_of_aemeasurable
      (sampleMean_aemeasurable hm hident hLp μ₀ σ) hmeas_set]
    congr 1; ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_div, abs_mul, abs_of_pos hsm_pos,
      abs_of_pos hσ, le_div_iff₀ hσ,
      show 2 * (σ / Real.sqrt m) = 2 * σ / Real.sqrt m by ring, div_le_iff₀ hsm_pos,
      mul_comm _ (Real.sqrt m)]
  refine ⟨by rw [hevent]; exact measureReal_abs_ge_le_tailSupTwo hS_cls, ?_⟩
  by_cases h4_le : 4 ≤ κB
  · have hv : tailSupTwo 2 κB = 1 / 4 := by
      have h := tailSupTwo_eq_chebyshev (by norm_num : (1 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ^ 2 ≤ κB)
      norm_num at h; exact h
    rw [hv, eq_comm, min_eq_left]; rw [le_div_iff₀ (by linarith : 0 < 8 + κB)]; linarith
  · push Not at h4_le
    have hv : tailSupTwo 2 κB = (κB - 1) / (8 + κB) := by
      have h := tailSupTwo_eq_binding (by norm_num : (1 : ℝ) ≤ 2) hκB_ge1
        (by linarith : κB ≤ (2 : ℝ) ^ 2) (by norm_num)
      rw [h, regimeTwoValue_def]; ring_nf
    rw [hv, eq_comm, min_eq_right]; rw [div_le_iff₀ (by linarith : 0 < 8 + κB)]; linarith

end SampleMeans

/-! ### Exact margin bound (`cor:margin`) -/

section MarginBound

/-- **Corollary (`cor:margin`, exact margin bound)**: for `1 ≤ κ`, `0 < γ`, and `0 < σ`, every
Borel probability measure `μ` with `MemLp id 4 μ`, mean `γ`, variance `σ ^ 2`, and fourth central
moment at most `κ * σ ^ 4` satisfies `(μ : Measure ℝ).real (Set.Iic 0) ≤ tailSupOne (γ / σ) κ`,
and this bound is attained by a probability measure in the same moment class. -/
theorem cor_margin {γ σ κ : ℝ} (hκ : 1 ≤ κ) (_hγ : 0 < γ) (hσ : 0 < σ) :
    (∀ μ : ProbabilityMeasure ℝ, MemLp (id : ℝ → ℝ) 4 (μ : Measure ℝ) →
      ∫ x, x ∂(μ : Measure ℝ) = γ →
      ∫ x, (x - γ) ^ 2 ∂(μ : Measure ℝ) = σ ^ 2 →
      ∫ x, (x - γ) ^ 4 ∂(μ : Measure ℝ) ≤ κ * σ ^ 4 →
      (μ : Measure ℝ).real (Set.Iic 0) ≤ tailSupOne (γ / σ) κ) ∧
    (∃ μstar : ProbabilityMeasure ℝ, MemLp (id : ℝ → ℝ) 4 (μstar : Measure ℝ) ∧
      ∫ x, x ∂(μstar : Measure ℝ) = γ ∧
      ∫ x, (x - γ) ^ 2 ∂(μstar : Measure ℝ) = σ ^ 2 ∧
      ∫ x, (x - γ) ^ 4 ∂(μstar : Measure ℝ) ≤ κ * σ ^ 4 ∧
      (μstar : Measure ℝ).real (Set.Iic 0) = tailSupOne (γ / σ) κ) := by
  constructor
  · intro μ hLp hmean hvar h4
    let g : ℝ → ℝ := fun x ↦ (γ - x) / σ
    have hg_meas : Measurable g := (measurable_const.sub measurable_id).div_const σ
    have hs := standardize_moments hLp hσ hmean hvar h4
    let ν : ProbabilityMeasure ℝ := ((μ : Measure ℝ).map g).toProbabilityMeasure
    have hν : ν ∈ boundedKurtosisClass κ := by
      rw [map_mem_boundedKurtosisClass_iff hg_meas.aemeasurable,
        show g = fun x ↦ -((x - γ) / σ) by ext x; dsimp [g]; ring]
      refine ⟨hs.1.neg, by rw [integral_neg]; simpa using hs.2.1,
        by simpa [neg_sq] using hs.2.2.1, ?_⟩
      simpa [show (fun x : ℝ ↦ (-((x - γ) / σ)) ^ 4) = fun x ↦ ((x - γ) / σ) ^ 4 by ext x; ring]
        using hs.2.2.2
    have hevent : (μ : Measure ℝ).real (Set.Iic 0) = (ν : Measure ℝ).real (Set.Ici (γ / σ)) := by
      rw [Measure.coe_toProbabilityMeasure, map_measureReal_apply hg_meas measurableSet_Ici]
      congr 1; ext x
      simp only [g, Set.mem_preimage, Set.mem_Ici, Set.mem_Iic, div_le_div_iff_of_pos_right hσ]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hevent]; exact measureReal_Ici_le_tailSupOne hν
  · obtain ⟨νstar, hν_mem, hν_tail⟩ :=
      exists_mem_boundedKurtosisClass_tailSupOne_eq (t := γ / σ) hκ
    let f : ℝ → ℝ := fun x ↦ γ + (-σ) * x
    have hf_meas : Measurable f := measurable_const.add (measurable_id.const_mul (-σ))
    rcases affine_map_moments (a := γ) (b := -σ) hν_mem with ⟨hμ_Lp, hμ_mean, hμ_var, hμ_4⟩
    rw [neg_sq] at hμ_var
    rw [show (-σ) ^ 4 = σ ^ 4 by ring] at hμ_4
    have hμ_tail :
        (((νstar : Measure ℝ).map f).toProbabilityMeasure : Measure ℝ).real (Set.Iic 0) =
          tailSupOne (γ / σ) κ := by
      rw [Measure.coe_toProbabilityMeasure, map_measureReal_apply hf_meas measurableSet_Iic,
        ← hν_tail]
      congr 1; ext x; simp only [f, Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, div_le_iff₀ hσ]
      exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩
    exact ⟨_, hμ_Lp, hμ_mean, hμ_var, hμ_4, hμ_tail⟩

end MarginBound

/-! ### Directional tails under certifiable kurtosis (`prop:certifiable`) -/

section CertifiableKurtosis

/-- A multivariate real polynomial in `d` variables is a sum of squares. -/
@[expose]
def IsMvSOS {d : ℕ} (P : MvPolynomial (Fin d) ℝ) : Prop :=
  ∃ (k : ℕ) (g : Fin k → MvPolynomial (Fin d) ℝ), P = ∑ j, g j ^ 2

/-- Definitional unfolding of `IsMvSOS`. -/
lemma isMvSOS_def {d : ℕ} (P : MvPolynomial (Fin d) ℝ) : IsMvSOS P =
    ∃ (k : ℕ) (g : Fin k → MvPolynomial (Fin d) ℝ), P = ∑ j, g j ^ 2 := rfl

/-- Characterization of `IsMvSOS`. -/
@[simp]
theorem isMvSOS_iff {d : ℕ} {P : MvPolynomial (Fin d) ℝ} : IsMvSOS P ↔
    ∃ (k : ℕ) (g : Fin k → MvPolynomial (Fin d) ℝ), P = ∑ j, g j ^ 2 := Iff.rfl

private lemma isMvSOS_eval_nonneg {d : ℕ} {P : MvPolynomial (Fin d) ℝ} (hP : IsMvSOS P)
    (u : Fin d → ℝ) : 0 ≤ MvPolynomial.eval u P := by
  rcases hP with ⟨k, g, rfl⟩
  simp only [map_sum, map_pow]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

private lemma isMvSOS_zero {d : ℕ} : IsMvSOS (0 : MvPolynomial (Fin d) ℝ) := ⟨0, Fin.elim0, by simp⟩
private lemma isMvSOS_sq {d : ℕ} (q : MvPolynomial (Fin d) ℝ) : IsMvSOS (q ^ 2) :=
  ⟨1, fun _ ↦ q, by simp⟩

private lemma isMvSOS_add {d : ℕ} {P Q : MvPolynomial (Fin d) ℝ} (hP : IsMvSOS P) (hQ : IsMvSOS Q) :
    IsMvSOS (P + Q) := by
  rcases hP with ⟨k₁, g₁, rfl⟩; rcases hQ with ⟨k₂, g₂, rfl⟩
  refine ⟨k₁ + k₂, Fin.addCases g₁ g₂, ?_⟩
  rw [Fin.sum_univ_add]; congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> simp

private lemma isMvSOS_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {P : MvPolynomial (Fin d) ℝ}
    (hP : IsMvSOS P) : IsMvSOS (MvPolynomial.C c * P) := by
  rcases hP with ⟨k, g, rfl⟩
  refine ⟨k, fun j ↦ MvPolynomial.C (Real.sqrt c) * g j, ?_⟩
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow, ← map_pow, Real.sq_sqrt hc]

private lemma isMvSOS_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → MvPolynomial (Fin d) ℝ} (hF : ∀ i ∈ s, IsMvSOS (F i)) :
    IsMvSOS (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMvSOS_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isMvSOS_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- The multivariate quartic polynomial
$u \mapsto \kappa \langle u, \mathrm{cov}\, u\rangle^2 -
\mathbb{E}\langle u, X - \mu_0\rangle^4$. -/
@[expose]
noncomputable def certifiableKurtosisPoly {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω)
    (μ₀ : EuclideanSpace ℝ (Fin d)) (cov : Matrix (Fin d) (Fin d) ℝ) (κ : ℝ) :
    MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C κ *
    (∑ i : Fin d, ∑ j : Fin d,
      MvPolynomial.C (cov i j) * MvPolynomial.X i * MvPolynomial.X j) ^ 2 -
  ∑ i₁ : Fin d, ∑ i₂ : Fin d, ∑ i₃ : Fin d, ∑ i₄ : Fin d,
    MvPolynomial.C (∫ ω, (X ω - μ₀).ofLp i₁ * (X ω - μ₀).ofLp i₂ *
      (X ω - μ₀).ofLp i₃ * (X ω - μ₀).ofLp i₄ ∂P) *
    (MvPolynomial.X i₁ * MvPolynomial.X i₂ * MvPolynomial.X i₃ * MvPolynomial.X i₄)

/-- Definitional unfolding of `certifiableKurtosisPoly`. -/
lemma certifiableKurtosisPoly_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω)
    (μ₀ : EuclideanSpace ℝ (Fin d)) (cov : Matrix (Fin d) (Fin d) ℝ) (κ : ℝ) :
    certifiableKurtosisPoly X P μ₀ cov κ =
      MvPolynomial.C κ *
        (∑ i : Fin d, ∑ j : Fin d,
          MvPolynomial.C (cov i j) * MvPolynomial.X i * MvPolynomial.X j) ^ 2 -
      ∑ i₁ : Fin d, ∑ i₂ : Fin d, ∑ i₃ : Fin d, ∑ i₄ : Fin d,
        MvPolynomial.C (∫ ω, (X ω - μ₀).ofLp i₁ * (X ω - μ₀).ofLp i₂ *
          (X ω - μ₀).ofLp i₃ * (X ω - μ₀).ofLp i₄ ∂P) *
        (MvPolynomial.X i₁ * MvPolynomial.X i₂ * MvPolynomial.X i₃ * MvPolynomial.X i₄) := rfl

/-- A random vector `X` in `EuclideanSpace ℝ (Fin d)` has `κ`-certifiable kurtosis with mean `μ₀`
and covariance `cov` when the quartic polynomial
$u \mapsto \kappa \langle u, \mathrm{cov}\, u\rangle^2 - \mathbb{E}\langle u, X - \mu_0\rangle^4$
is a multivariate sum of squares. -/
@[expose]
def HasCertifiableKurtosis {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω)
    (μ₀ : EuclideanSpace ℝ (Fin d)) (cov : Matrix (Fin d) (Fin d) ℝ) (κ : ℝ) : Prop :=
  IsMvSOS (certifiableKurtosisPoly X P μ₀ cov κ)

/-- Definitional unfolding of `HasCertifiableKurtosis`. -/
lemma hasCertifiableKurtosis_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω)
    (μ₀ : EuclideanSpace ℝ (Fin d)) (cov : Matrix (Fin d) (Fin d) ℝ) (κ : ℝ) :
    HasCertifiableKurtosis X P μ₀ cov κ = IsMvSOS (certifiableKurtosisPoly X P μ₀ cov κ) := rfl

/-- Characterization of `HasCertifiableKurtosis`. -/
@[simp]
theorem hasCertifiableKurtosis_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω)
    (μ₀ : EuclideanSpace ℝ (Fin d)) (cov : Matrix (Fin d) (Fin d) ℝ) (κ : ℝ) :
    HasCertifiableKurtosis X P μ₀ cov κ ↔ IsMvSOS (certifiableKurtosisPoly X P μ₀ cov κ) := Iff.rfl

private lemma integral_sum4 {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} (f : ι → ι → ι → ι → Ω → ℝ)
    (hf : ∀ i₁ i₂ i₃ i₄, Integrable (f i₁ i₂ i₃ i₄) P) :
    ∫ ω, ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, f i₁ i₂ i₃ i₄ ω ∂P =
      ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, ∫ ω, f i₁ i₂ i₃ i₄ ω ∂P := by
  have h1 : ∀ i₁ i₂ i₃, Integrable (fun ω ↦ ∑ i₄, f i₁ i₂ i₃ i₄ ω) P := fun i₁ i₂ i₃ ↦
    integrable_sum_finset _ fun i₄ _ ↦ hf i₁ i₂ i₃ i₄
  have h2 : ∀ i₁ i₂, Integrable (fun ω ↦ ∑ i₃, ∑ i₄, f i₁ i₂ i₃ i₄ ω) P := fun i₁ i₂ ↦
    integrable_sum_finset _ fun i₃ _ ↦ h1 i₁ i₂ i₃
  rw [integral_sum_finset _ fun i₁ _ ↦ integrable_sum_finset _ fun i₂ _ ↦ h2 i₁ i₂]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [integral_sum_finset _ fun i₂ _ ↦ h2 i₁ i₂]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [integral_sum_finset _ fun i₃ _ ↦ h1 i₁ i₂ i₃]
  exact Finset.sum_congr rfl fun i₃ _ ↦ integral_sum_finset _ fun i₄ _ ↦ hf i₁ i₂ i₃ i₄

private lemma eval_certifiableKurtosisPoly {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    {μ₀ : EuclideanSpace ℝ (Fin d)} {cov : Matrix (Fin d) (Fin d) ℝ} {κ : ℝ}
    (hLp : ∀ u : EuclideanSpace ℝ (Fin d), MemLp (fun ω ↦ inner ℝ u (X ω - μ₀)) 4 P)
    (u : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval u.ofLp (certifiableKurtosisPoly X P μ₀ cov κ) =
      κ * (star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp)) ^ 2 -
        ∫ ω, (inner ℝ u (X ω - μ₀)) ^ 4 ∂P := by
  let Y : Fin d → Ω → ℝ := fun i ω ↦ (X ω - μ₀).ofLp i
  let c : Fin d → ℝ := u.ofLp
  have hcoord_Lp : ∀ i : Fin d, MemLp (Y i) 4 P := fun i ↦ by
    convert hLp (WithLp.toLp 2 (Pi.single i (1 : ℝ))) using 1; ext ω; simp [Y, PiLp.inner_apply]
  have hint_quad : ∀ i₁ i₂ i₃ i₄ : Fin d,
      Integrable (fun ω ↦ Y i₁ ω * Y i₂ ω * Y i₃ ω * Y i₄ ω) P := fun i₁ i₂ i₃ i₄ ↦
    integrable_mul4_of_memLp_four (hcoord_Lp i₁) (hcoord_Lp i₂) (hcoord_Lp i₃) (hcoord_Lp i₄)
  let Q_cov : MvPolynomial (Fin d) ℝ :=
    ∑ i : Fin d, ∑ j : Fin d, MvPolynomial.C (cov i j) * MvPolynomial.X i * MvPolynomial.X j
  let Q_mom : MvPolynomial (Fin d) ℝ :=
    ∑ i₁ : Fin d, ∑ i₂ : Fin d, ∑ i₃ : Fin d, ∑ i₄ : Fin d,
      MvPolynomial.C (∫ ω, Y i₁ ω * Y i₂ ω * Y i₃ ω * Y i₄ ω ∂P) *
      (MvPolynomial.X i₁ * MvPolynomial.X i₂ * MvPolynomial.X i₃ * MvPolynomial.X i₄)
  have heval_cov : MvPolynomial.eval c Q_cov = star c ⬝ᵥ (cov *ᵥ c) := by
    dsimp only [Q_cov]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, dotProduct,
      Matrix.mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have heval_mom : MvPolynomial.eval c Q_mom = ∫ ω, (inner ℝ u (X ω - μ₀)) ^ 4 ∂P := by
    dsimp only [Q_mom]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hterm : ∀ i₁ i₂ i₃ i₄ : Fin d,
        (∫ ω, Y i₁ ω * Y i₂ ω * Y i₃ ω * Y i₄ ω ∂P) * (c i₁ * c i₂ * c i₃ * c i₄) =
        ∫ ω, (Y i₁ ω * c i₁) * (Y i₂ ω * c i₂) * (Y i₃ ω * c i₃) * (Y i₄ ω * c i₄) ∂P := by
      intro i₁ i₂ i₃ i₄; rw [← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
    simp_rw [hterm]
    rw [← integral_sum4 _ fun i₁ i₂ i₃ i₄ ↦ ?_]
    · refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      have hinner : inner ℝ u (X ω - μ₀) = ∑ i : Fin d, Y i ω * c i := by
        simp [Y, c, PiLp.inner_apply]
      rw [hinner]; exact (sum_pow_four_eq fun i ↦ Y i ω * c i).symm
    · have hrew : (fun ω ↦ (Y i₁ ω * c i₁) * (Y i₂ ω * c i₂) * (Y i₃ ω * c i₃) * (Y i₄ ω * c i₄)) =
          fun ω ↦ (Y i₁ ω * Y i₂ ω * Y i₃ ω * Y i₄ ω) * (c i₁ * c i₂ * c i₃ * c i₄) := by
        ext ω; ring
      rw [hrew]; exact (hint_quad i₁ i₂ i₃ i₄).mul_const _
  rw [certifiableKurtosisPoly_def]
  change MvPolynomial.eval c (MvPolynomial.C κ * Q_cov ^ 2 - Q_mom) = _
  rw [map_sub, map_mul, map_pow, MvPolynomial.eval_C, heval_cov, heval_mom]

private lemma directional_standardized_mem {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    {μ₀ : EuclideanSpace ℝ (Fin d)} {cov : Matrix (Fin d) (Fin d) ℝ} {κ : ℝ}
    (hLp : ∀ u : EuclideanSpace ℝ (Fin d), MemLp (fun ω ↦ inner ℝ u (X ω - μ₀)) 4 P)
    (hmean : ∀ u : EuclideanSpace ℝ (Fin d), ∫ ω, inner ℝ u (X ω - μ₀) ∂P = 0)
    (hcov : ∀ u : EuclideanSpace ℝ (Fin d),
      ∫ ω, (inner ℝ u (X ω - μ₀)) ^ 2 ∂P = star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp))
    (hcert : HasCertifiableKurtosis X P μ₀ cov κ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : 0 < star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp)) :
    1 ≤ κ ∧
      (P.map (fun ω ↦ inner ℝ u (X ω - μ₀) /
        Real.sqrt (star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp)))).toProbabilityMeasure ∈
        boundedKurtosisClass κ := by
  set σu := Real.sqrt (star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp))
  have hσu_pos : 0 < σu := Real.sqrt_pos.mpr hu
  have hσu_sq : σu ^ 2 = star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp) := Real.sq_sqrt hu.le
  have hσu_4 : σu ^ 4 = (star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp)) ^ 2 := by
    calc σu ^ 4 = (σu ^ 2) ^ 2 := by ring
      _ = (star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp)) ^ 2 := by rw [hσu_sq]
  have hev := isMvSOS_eval_nonneg (Iff.mp (hasCertifiableKurtosis_iff X P μ₀ cov κ) hcert) u.ofLp
  rw [eval_certifiableKurtosisPoly hLp u] at hev
  have h4_le : ∫ ω, (inner ℝ u (X ω - μ₀)) ^ 4 ∂P ≤ κ * σu ^ 4 := by rw [hσu_4]; linarith
  have hsq_le_4 : (star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp)) ^ 2 ≤ ∫ ω, (inner ℝ u (X ω - μ₀)) ^ 4 ∂P := by
    rw [← hcov u]; exact sq_integral_sq_le_integral_pow_four (hLp u)
  have hκ1 : 1 ≤ κ := by
    have hmul : 1 * (star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp)) ^ 2 ≤
        κ * (star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp)) ^ 2 := by linarith
    exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hu)
  have hvar0 : ∫ ω, (inner ℝ u (X ω - μ₀) - 0) ^ 2 ∂P = σu ^ 2 := by
    simpa only [sub_zero] using (hcov u).trans hσu_sq.symm
  have h4_0 : ∫ ω, (inner ℝ u (X ω - μ₀) - 0) ^ 4 ∂P ≤ κ * σu ^ 4 := by
    simpa only [sub_zero] using h4_le
  have hstd := standardize_mem_boundedKurtosisClass (hLp u) hσu_pos (hmean u) hvar0 h4_0
  refine ⟨hκ1, ?_⟩
  rwa [show (fun ω ↦ (inner ℝ u (X ω - μ₀) - 0) / σu) =
    (fun ω ↦ inner ℝ u (X ω - μ₀) / Real.sqrt (star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp))) by
    ext ω; simp [σu]] at hstd

/-- **Proposition (`prop:certifiable` and (i), exact directional tails at degree `4`)**:
under `κ`-certifiable kurtosis, every direction `u` with `σ_u ^ 2 = u^T cov u > 0` satisfies
`P(⟪u, X - μ₀⟫ ≥ t σ_u) ≤ tailSupOne t κ` for all `t > 0`, and whenever `(t, κ)` lies outside the
central regime (`tongueLeft κ ≤ t` or in Regime IIIa), there is an explicit `OneSidedCert t κ`
certifying `tailSupOne t κ`. -/
theorem prop_certifiable_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    {μ₀ : EuclideanSpace ℝ (Fin d)} {cov : Matrix (Fin d) (Fin d) ℝ} {κ : ℝ}
    (hLp : ∀ u : EuclideanSpace ℝ (Fin d), MemLp (fun ω ↦ inner ℝ u (X ω - μ₀)) 4 P)
    (hmean : ∀ u : EuclideanSpace ℝ (Fin d), ∫ ω, inner ℝ u (X ω - μ₀) ∂P = 0)
    (hcov : ∀ u : EuclideanSpace ℝ (Fin d),
      ∫ ω, (inner ℝ u (X ω - μ₀)) ^ 2 ∂P = star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp))
    (hcert : HasCertifiableKurtosis X P μ₀ cov κ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : 0 < star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp))
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t * Real.sqrt (star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp)) ≤ inner ℝ u (X ω - μ₀)} ≤
      tailSupOne t κ ∧
    ((tongueLeft κ ≤ t ∨
        (1 < κ ∧ κ ≤ plateauKappaMax ∧ max (plateauLeft κ) 0 ≤ t ∧ t ≤ tongueLeft κ)) →
      ∃ c : OneSidedCert t κ, c.bound = tailSupOne t κ) := by
  rcases directional_standardized_mem hLp hmean hcov hcert hu with ⟨hκ, hν⟩
  set σu := Real.sqrt (star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp))
  have hσu_pos : 0 < σu := Real.sqrt_pos.mpr hu
  let Y : Ω → ℝ := fun ω ↦ inner ℝ u (X ω - μ₀) / σu
  have hevent : P.real {ω | t * σu ≤ inner ℝ u (X ω - μ₀)} =
      ((P.map Y).toProbabilityMeasure : Measure ℝ).real (Set.Ici t) := by
    rw [Measure.coe_toProbabilityMeasure,
      map_measureReal_apply_of_aemeasurable ((hLp u).aemeasurable.div_const σu) measurableSet_Ici]
    congr 1; ext ω
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, le_div_iff₀ hσu_pos]
  refine ⟨by rw [hevent]; exact measureReal_Ici_le_tailSupOne hν, ?_⟩
  rintro (hbt | ⟨hκ1, hkp, htl, htu⟩)
  · by_cases htc : t ≤ tongueRight κ
    · exact ⟨regimeICert t κ ht,
        (regimeICert_bound t κ ht).trans (tailSupOne_eq_of_regimeI hκ ht hbt htc).symm⟩
    · push Not at htc
      have hne : ¬(t = 1 ∧ κ = 1) := by
        rintro ⟨rfl, rfl⟩
        have hc1 : tongueRight 1 = 1 := by
          rw [tongueRight_def, show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          norm_num
        linarith
      exact ⟨regimeIICert t κ hκ htc.le hne,
        (regimeIICert_bound t κ hκ htc.le hne).trans
          (tailSupOne_eq_of_regimeII hκ ht htc.le hne).symm⟩
  · exact ⟨regimeIIIaCert t κ hκ1 htl,
      (regimeIIIaCert_bound t κ hκ1 htl).trans
        (tailSupOne_eq_of_regimeIIIa hκ1 hkp ht htl htu).symm⟩

/-- **Proposition (`prop:certifiable` (iii), two-sided collapse above $c(\kappa)$)**: for
`tongueRight κ ≤ t` and `(t, κ) ≠ (1, 1)`, the same bound `tailSupOne t κ` holds for the two-sided
event `{|⟪u, X - μ₀⟫| ≥ t σ_u}`. -/
theorem prop_certifiable_twoSided {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    {μ₀ : EuclideanSpace ℝ (Fin d)} {cov : Matrix (Fin d) (Fin d) ℝ} {κ : ℝ}
    (hLp : ∀ u : EuclideanSpace ℝ (Fin d), MemLp (fun ω ↦ inner ℝ u (X ω - μ₀)) 4 P)
    (hmean : ∀ u : EuclideanSpace ℝ (Fin d), ∫ ω, inner ℝ u (X ω - μ₀) ∂P = 0)
    (hcov : ∀ u : EuclideanSpace ℝ (Fin d),
      ∫ ω, (inner ℝ u (X ω - μ₀)) ^ 2 ∂P = star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp))
    (hcert : HasCertifiableKurtosis X P μ₀ cov κ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : 0 < star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp))
    {t : ℝ} (htc : tongueRight κ ≤ t) (hne : ¬(t = 1 ∧ κ = 1)) :
    P.real {ω | t * Real.sqrt (star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp)) ≤ |inner ℝ u (X ω - μ₀)|} ≤
      tailSupOne t κ := by
  rcases directional_standardized_mem hLp hmean hcov hcert hu with ⟨hκ, hν⟩
  have ht1 : 1 ≤ t := (one_le_tongueRight hκ).trans htc
  set σu := Real.sqrt (star u.ofLp ⬝ᵥ (cov *ᵥ u.ofLp))
  have hσu_pos : 0 < σu := Real.sqrt_pos.mpr hu
  let Y : Ω → ℝ := fun ω ↦ inner ℝ u (X ω - μ₀) / σu
  have hmeas_set : MeasurableSet {x : ℝ | t ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hevent : P.real {ω | t * σu ≤ |inner ℝ u (X ω - μ₀)|} =
      ((P.map Y).toProbabilityMeasure : Measure ℝ).real {x : ℝ | t ≤ |x|} := by
    rw [Measure.coe_toProbabilityMeasure,
      map_measureReal_apply_of_aemeasurable ((hLp u).aemeasurable.div_const σu) hmeas_set]
    congr 1; ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_div, abs_of_pos hσu_pos,
      le_div_iff₀ hσu_pos]
  rw [hevent, (cor_collapse_iff hκ ht1).mpr ⟨htc, hne⟩]
  exact measureReal_abs_ge_le_tailSupTwo hν

private lemma exists_extremal_law_of_tongueLeft_le {t κ : ℝ} (hκ : 1 < κ)
    (hbt : tongueLeft κ ≤ t) :
    ∃ (μξ : ProbabilityMeasure ℝ) (κξ : ℝ),
      μξ ∈ boundedKurtosisEqClass κξ ∧ 1 ≤ κξ ∧ κξ ≤ κ ∧
      (μξ : Measure ℝ).real (Set.Ici t) = tailSupOne t κ := by
  have ht_pos : 0 < t := lt_of_lt_of_le (tongueLeft_pos hκ.le) hbt
  by_cases htc : t ≤ tongueRight κ
  · refine ⟨(cantelliExtremalMeasure 1 t).toProbabilityMeasure, cantelliKurtosis t,
      cantelliExtremalMeasure_mem_boundedKurtosisEqClass ht_pos,
      one_le_cantelliKurtosis ht_pos.ne', (tongue_equiv ht_pos hκ.le).mpr ⟨hbt, htc⟩, ?_⟩
    rw [Measure.coe_toProbabilityMeasure]
    change (cantelliExtremalMeasure 1 t).real {x : ℝ | t ≤ x} = tailSupOne t κ
    rw [cantelliExtremalMeasure_real_Ici zero_le_one ht_pos,
      tailSupOne_eq_of_regimeI hκ.le ht_pos hbt htc]
  · push Not at htc
    have hne : ¬(t = 1 ∧ κ = 1) := fun ⟨_, hk⟩ ↦ by linarith
    rcases regimeIIWitness_mem_and_tail hκ.le ht_pos htc.le hne with ⟨hμ_eq, hμ_tail⟩
    exact ⟨regimeIIWitness t κ hκ.le ht_pos htc.le hne, κ, hμ_eq, hκ.le, le_rfl,
      hμ_tail.trans (tailSupOne_eq_of_regimeII hκ.le ht_pos htc.le hne).symm⟩

/-- **Proposition (`prop:certifiable` (ii), unimprovability for $\kappa \ge 3$)**: for `1 ≤ d`,
`3 ≤ κ`, `tongueLeft κ ≤ t`, and any unit vector `v : EuclideanSpace ℝ (Fin d)` (`‖v‖ = 1`),
there exist a probability space `(Ω, P)` and an isotropic centered random vector
`X : Ω → EuclideanSpace ℝ (Fin d)` (`cov = 1`) with `κ`-certifiable kurtosis such that
`P.real {ω | t ≤ inner ℝ v (X ω)} = tailSupOne t κ`. -/
theorem prop_certifiable_unimprovable {d : ℕ} (hd : 1 ≤ d) {t κ : ℝ} (hκ : 3 ≤ κ)
    (hbt : tongueLeft κ ≤ t) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → EuclideanSpace ℝ (Fin d)),
      (∀ u : EuclideanSpace ℝ (Fin d), MemLp (fun ω ↦ inner ℝ u (X ω)) 4 P) ∧
      (∀ u : EuclideanSpace ℝ (Fin d), ∫ ω, inner ℝ u (X ω) ∂P = 0) ∧
      (∀ u : EuclideanSpace ℝ (Fin d),
        ∫ ω, (inner ℝ u (X ω)) ^ 2 ∂P =
          star u.ofLp ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ u.ofLp)) ∧
      HasCertifiableKurtosis X P 0 1 κ ∧
      P.real {ω | t ≤ inner ℝ v (X ω)} = tailSupOne t κ := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by simp
  have horth_fam : Orthonormal ℝ (({i₀} : Set (Fin d)).domRestrict fun _ : Fin d ↦ v) := by
    rw [orthonormal_iff_ite]; intro a b
    have hab : a = b := Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans
      (Set.mem_singleton_iff.mp b.2).symm)
    subst hab; simp [hv]
  obtain ⟨b, hb_ext⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth_fam
  have hbi₀ : b i₀ = v := hb_ext i₀ (Set.mem_singleton i₀)
  rcases exists_extremal_law_of_tongueLeft_le (by linarith : 1 < κ) hbt with
    ⟨μξ, κξ, hμξ_eq, _, hκξ_le, hμξ_tail⟩
  let marg : Fin d → Measure ℝ := fun i ↦
    if i = i₀ then (μξ : Measure ℝ) else (symmRademacherProb : Measure ℝ)
  have hmarg_prob : ∀ i : Fin d, IsProbabilityMeasure (marg i) := fun i ↦ by
    dsimp only [marg]; split_ifs <;> infer_instance
  let P : Measure (Fin d → ℝ) := Measure.pi marg
  have hP_prob : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure marg
  let X : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ i : Fin d, ω i • b i
  have hcoord_law : ∀ i : Fin d, P.map (fun ω : Fin d → ℝ ↦ ω i) = marg i := fun i ↦
    (measurePreserving_eval marg i).map_eq
  have hrad := mem_boundedKurtosisEqClass_iff.mp symmRademacherProb_mem_boundedKurtosisEqClass_one
  have hξ := mem_boundedKurtosisEqClass_iff.mp hμξ_eq
  have hcoord_Lp : ∀ i : Fin d, MemLp (fun ω : Fin d → ℝ ↦ ω i) 4 P := fun i ↦ by
    have hmap : MemLp (id : ℝ → ℝ) 4 (P.map (fun ω : Fin d → ℝ ↦ ω i)) := by
      rw [hcoord_law i]; dsimp only [marg]; split_ifs <;> [exact hξ.1; exact hrad.1]
    simpa [Function.id_comp] using
      (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply i).aemeasurable).mp hmap
  have hcoord_int : ∀ (i : Fin d) (φ : ℝ → ℝ), Continuous φ →
      ∫ ω : Fin d → ℝ, φ (ω i) ∂P =
        if i = i₀ then ∫ x, φ x ∂(μξ : Measure ℝ)
        else ∫ x, φ x ∂(symmRademacherProb : Measure ℝ) := fun i φ hφ ↦ by
    rw [← integral_map (measurable_pi_apply i).aemeasurable hφ.aestronglyMeasurable, hcoord_law i]
    dsimp only [marg]; split_ifs <;> rfl
  have hcoord_mean : ∀ i : Fin d, ∫ ω : Fin d → ℝ, ω i ∂P = 0 := fun i ↦ by
    simpa [hξ.2.1, hrad.2.1] using hcoord_int i id continuous_id
  have hcoord_sq : ∀ i : Fin d, ∫ ω : Fin d → ℝ, ω i ^ 2 ∂P = 1 := fun i ↦ by
    rw [hcoord_int i (fun x ↦ x ^ 2) (continuous_pow 2), hξ.2.2.1, hrad.2.2.1]; simp
  have hcoord_4 : ∀ i : Fin d, ∫ ω : Fin d → ℝ, ω i ^ 4 ∂P = if i = i₀ then κξ else 1 := fun i ↦ by
    rw [hcoord_int i (fun x ↦ x ^ 4) (continuous_pow 4), hξ.2.2.2, hrad.2.2.2]
  have hinner_X : ∀ (u : EuclideanSpace ℝ (Fin d)) (ω : Fin d → ℝ),
      inner ℝ u (X ω) = ∑ i : Fin d, b.repr u i * ω i := fun u ω ↦ by
    dsimp only [X]; rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, mul_comm, OrthonormalBasis.repr_apply_apply, real_inner_comm]
  have hcoord_indep : iIndepFun (fun (i : Fin d) (ω : Fin d → ℝ) ↦ ω i) P :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  let Y : EuclideanSpace ℝ (Fin d) → Fin d → (Fin d → ℝ) → ℝ := fun u i ω ↦ b.repr u i * ω i
  have hY_indep : ∀ u, iIndepFun (Y u) P := fun u ↦
    hcoord_indep.comp (fun i x ↦ b.repr u i * x) fun _ ↦ measurable_id.const_mul _
  have hY_Lp : ∀ u i, MemLp (Y u i) 4 P := fun u i ↦ by
    simpa [Y, Pi.smul_def, smul_eq_mul] using (hcoord_Lp i).const_smul (b.repr u i)
  have hY_mean : ∀ u i, ∫ ω, Y u i ω ∂P = 0 := fun u i ↦ by
    simp only [Y, integral_const_mul, hcoord_mean i, mul_zero]
  have hY_sq : ∀ u i, ∫ ω, Y u i ω ^ 2 ∂P = (b.repr u i) ^ 2 := fun u i ↦ by
    rw [show (fun ω ↦ Y u i ω ^ 2) = fun ω ↦ (b.repr u i) ^ 2 * ω i ^ 2 by ext ω; dsimp [Y]; ring,
      integral_const_mul, hcoord_sq i, mul_one]
  have hLp_lin : ∀ w : EuclideanSpace ℝ (Fin d), MemLp (fun ω ↦ inner ℝ w (X ω)) 4 P := fun w ↦ by
    simp_rw [hinner_X w]; exact memLp_sum_finset _ fun i _ ↦ hY_Lp w i
  have hnorm_repr : ∀ w : EuclideanSpace ℝ (Fin d), ∑ i : Fin d, (b.repr w i) ^ 2 = ‖w‖ ^ 2 := by
    intro w; have hn : ‖b.repr w‖ ^ 2 = ‖w‖ ^ 2 := by rw [b.repr.norm_map w]
    rw [EuclideanSpace.norm_sq_eq] at hn; simpa [Real.norm_eq_abs, sq_abs] using hn
  have hdot_one : ∀ w : EuclideanSpace ℝ (Fin d),
      star w.ofLp ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ w.ofLp) = ‖w‖ ^ 2 := fun w ↦ by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [dotProduct, Matrix.one_mulVec, sq]
  refine ⟨Fin d → ℝ, inferInstance, P, hP_prob, X, hLp_lin, ?_, ?_, ?_, ?_⟩
  · intro u; simp_rw [hinner_X u]
    rw [integral_sum_finset _ fun i _ ↦ (integrable_of_memLp_four (hcoord_Lp i)).const_mul _]
    simp [integral_const_mul, hcoord_mean]
  · intro u; simp_rw [hinner_X u]
    rw [integral_sum_sq_of_iIndepFun (hY_indep u) (hY_Lp u) (hY_mean u)]
    simp_rw [hY_sq u]; rw [hnorm_repr, hdot_one]
  · rw [hasCertifiableKurtosis_iff]
    let L : Fin d → MvPolynomial (Fin d) ℝ := fun i ↦
      ∑ r : Fin d, MvPolynomial.C ((b i).ofLp r) * MvPolynomial.X r
    let S_orth : Finset (Fin d) := Finset.univ.erase i₀
    let Q_sos : MvPolynomial (Fin d) ℝ :=
      MvPolynomial.C (κ - κξ) * (L i₀ ^ 2) ^ 2 +
      MvPolynomial.C (2 * κ - 6) * (∑ j ∈ S_orth, (L i₀ * L j) ^ 2) +
      MvPolynomial.C (κ - 3) * (∑ j ∈ S_orth, L j ^ 2) ^ 2 +
      MvPolynomial.C 2 * (∑ j ∈ S_orth, (L j ^ 2) ^ 2)
    have hQ_sos : IsMvSOS Q_sos :=
      isMvSOS_add (isMvSOS_add
        (isMvSOS_add (isMvSOS_smul (sub_nonneg.mpr hκξ_le) (isMvSOS_sq _))
          (isMvSOS_smul (by linarith) (isMvSOS_sum _ fun j _ ↦ isMvSOS_sq _)))
        (isMvSOS_smul (by linarith) (isMvSOS_sq _)))
        (isMvSOS_smul zero_le_two (isMvSOS_sum _ fun j _ ↦ isMvSOS_sq _))
    have hpoly_eq : certifiableKurtosisPoly X P 0 1 κ = Q_sos := by
      apply MvPolynomial.funext; intro uVec
      let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 uVec
      have heval_lhs : MvPolynomial.eval uVec (certifiableKurtosisPoly X P 0 1 κ) =
          κ * (∑ i : Fin d, (b.repr u i) ^ 2) ^ 2 - ∫ ω, (inner ℝ u (X ω)) ^ 4 ∂P := by
        have h1 := eval_certifiableKurtosisPoly (μ₀ := 0) (cov := 1) (κ := κ)
          (fun w ↦ by simpa only [sub_zero] using hLp_lin w) u
        simp only [sub_zero] at h1; rw [h1, hdot_one, hnorm_repr]
      have hY_4 : ∀ i, ∫ ω, Y u i ω ^ 4 ∂P =
          (b.repr u i) ^ 4 * (if i = i₀ then κξ else 1) := fun i ↦ by
        rw [show (fun ω ↦ Y u i ω ^ 4) = fun ω ↦ (b.repr u i) ^ 4 * ω i ^ 4 by
          ext ω; dsimp [Y]; ring, integral_const_mul, hcoord_4 i]
      have hint_4 : ∫ ω, (inner ℝ u (X ω)) ^ 4 ∂P =
          ∑ i : Fin d, (b.repr u i) ^ 4 * (if i = i₀ then κξ else 1) +
            3 * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (b.repr u i) ^ 2 * (b.repr u j) ^ 2 := by
        simp_rw [hinner_X u]
        rw [integral_sum_pow_four_of_iIndepFun (hY_indep u) (hY_Lp u) (hY_mean u)]
        simp [hY_4, hY_sq u]
      set a := b.repr u i₀
      set W2 := ∑ j ∈ S_orth, (b.repr u j) ^ 2
      set W4 := ∑ j ∈ S_orth, (b.repr u j) ^ 4
      have hsum_all_2 : ∑ i : Fin d, (b.repr u i) ^ 2 = a ^ 2 + W2 :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
      have hsum_all_4 :
          ∑ i : Fin d, (b.repr u i) ^ 4 * (if i = i₀ then κξ else 1) = a ^ 4 * κξ + W4 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; simp only [↓reduceIte]; congr 1
        exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      have hpairs :
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (b.repr u i) ^ 2 * (b.repr u j) ^ 2) =
            2 * a ^ 2 * W2 + (W2 ^ 2 - W4) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hinner_split : ∀ i ∈ S_orth,
            (∑ j ∈ Finset.univ.erase i, (b.repr u i) ^ 2 * (b.repr u j) ^ 2) =
              (b.repr u i) ^ 2 * a ^ 2 +
                ∑ j ∈ S_orth.erase i, (b.repr u i) ^ 2 * (b.repr u j) ^ 2 := fun i hi ↦ by
          have hi₀_mem : i₀ ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, Finset.mem_univ i₀⟩
          rw [← Finset.add_sum_erase _ _ hi₀_mem, Finset.erase_right_comm]
        rw [Finset.sum_congr rfl hinner_split, Finset.sum_add_distrib]
        have hsq_exp : W2 ^ 2 = ∑ i ∈ S_orth, ((b.repr u i) ^ 4 +
            ∑ j ∈ S_orth.erase i, (b.repr u i) ^ 2 * (b.repr u j) ^ 2) := by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hi]; ring_nf
        have h2 : (∑ i ∈ S_orth, ∑ j ∈ S_orth.erase i, (b.repr u i) ^ 2 * (b.repr u j) ^ 2) =
            W2 ^ 2 - W4 := by rw [hsq_exp, Finset.sum_add_distrib]; dsimp only [W4]; ring
        rw [← Finset.sum_mul, mul_comm _ (a ^ 2), h2]; dsimp only [W2]; rw [← Finset.mul_sum]; ring
      have hL_eval : ∀ i : Fin d, MvPolynomial.eval uVec (L i) = b.repr u i := fun i ↦ by
        dsimp only [L, u]
        simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          OrthonormalBasis.repr_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      have heval_rhs : MvPolynomial.eval uVec Q_sos =
          (κ - κξ) * (a ^ 2) ^ 2 + (2 * κ - 6) * (a ^ 2 * W2) + (κ - 3) * W2 ^ 2 + 2 * W4 := by
        dsimp only [Q_sos]
        simp only [map_add, map_mul, map_pow, map_sum, MvPolynomial.eval_C, hL_eval]
        rw [show (∑ j ∈ S_orth, (a * (b.repr u).ofLp j) ^ 2) = a ^ 2 * W2 by
              simp_rw [mul_pow, ← Finset.mul_sum]; rfl,
          show (∑ j ∈ S_orth, ((b.repr u).ofLp j ^ 2) ^ 2) = W4 by
              dsimp only [W4]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
      rw [heval_lhs, hint_4, hsum_all_2, hsum_all_4, hpairs, heval_rhs]; ring
    rwa [hpoly_eq]
  · have hv_inner : ∀ ω : Fin d → ℝ, inner ℝ v (X ω) = ω i₀ := fun ω ↦ by
      rw [hinner_X v ω, Finset.sum_eq_single i₀]
      · rw [← hbi₀, OrthonormalBasis.repr_self]; simp
      · intro j _ hji₀; rw [← hbi₀, OrthonormalBasis.repr_self]; simp [hji₀]
      · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
    have hevent : P.real {ω | t ≤ inner ℝ v (X ω)} =
        (P.map (fun ω : Fin d → ℝ ↦ ω i₀)).real (Set.Ici t) := by
      rw [map_measureReal_apply (measurable_pi_apply i₀) measurableSet_Ici]
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, hv_inner ω]
    rw [hevent, hcoord_law i₀]; dsimp only [marg]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hμξ_tail]

end CertifiableKurtosis

end Papers.arxiv_2607_05226
