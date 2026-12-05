module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Rezapour, Vahed Maroufy,
   "Ball-Codifference Screening for Heavy-Tailed Predictors", arXiv:2607.20821 (v1),
   https://arxiv.org/abs/2607.20821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20821.TrimmedEstimator

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Papers.arxiv_2607_20821.DenominatorSupport

/-!
# Trimming-Rate Divergence Counterexample for $\sqrt{n}$-Scaled Ball-Codifference

Lean 4 formalization (under standard Lean axioms) of the countable-atom probability measure and
trimming-rate divergence counterexample showing that the bare trimming conditions $a_n \downarrow 0$
and $n a_n \to \infty$ in `\label{ass:main}`(iii) of Mohsen Rezapour and Vahed Maroufy,
*Ball-Codifference Screening for Heavy-Tailed Predictors* (`arXiv:2607.20821v1`), do not suffice to
make the $\sqrt{n}$-scaled trimming bias asymptotically negligible, inside
`namespace Papers.arxiv_2607_20821`.

## Main declarations

* `Papers.arxiv_2607_20821.exists_trimming_rate_divergence_counterexample`: exhibits a Borel
  probability measure $F$ on $\mathbb{R} \times \mathbb{R}$ satisfying
  `IsGlivenkoCantelli F (productBallIndicatorClass ℝ ℝ)` and an antitone positive sequence
  $a_n = (n + 1)^{-1/20} \downarrow 0$ with $n a_n \to \infty$ such that
  $\sqrt{n}(\widehat{\mathrm{BCodif}}_{s, a_n}^2 - \mathrm{BCodif}_s^2(F))$ diverges to $\infty$
  in probability under $F^{\otimes n}$.

## Source correspondence

* `ball_codifference.tex`: Section `\label{sec:asymptotic}`
  (`\label{ass:main}`(iii)), Appendix `\label{app:proof_clt}` (`\eqref{eq:kappa_G_app}`), and
  Appendix `\label{app:local}`.

## Formalization Notes

Under `\label{ass:main}`(iii) and Appendix `\label{app:proof_clt}` Step 1, $a_n \downarrow 0$ and
$n a_n \to \infty$ alone do not render the $\sqrt{n}$-scaled trimming error $o_p(1)$ when small
population balls carry positive total mass (`exists_trimming_rate_divergence_counterexample`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2607_20821

section TrimmingDivergence

private noncomputable def teleWeight (k : ℕ) : ℝ := 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))
private noncomputable def diagAtom (k : ℕ) : ℝ × ℝ :=
  (2 * Real.pi * (k : ℝ) + Real.pi / 2, 2 * Real.pi * (k : ℝ) + Real.pi / 2)
private noncomputable def teleMeasure : Measure (ℝ × ℝ) :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (teleWeight k) • Measure.dirac (diagAtom k)

private lemma teleWeight_pos (k : ℕ) : 0 < teleWeight k := by dsimp [teleWeight]; positivity

private lemma sum_teleWeight_range (N : ℕ) :
    ∑ k ∈ Finset.range N, teleWeight k = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hsub : teleWeight m = 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
      dsimp [teleWeight]; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity,
        show (m : ℝ) + 2 ≠ 0 by positivity]; ring
    rw [Finset.sum_range_succ, ih, hsub]; push_cast; ring

private lemma hasSum_teleWeight : HasSum teleWeight 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ (teleWeight_pos k).le]
  simp_rw [sum_teleWeight_range]
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma diagAtom_fst_injective : Function.Injective fun k : ℕ ↦ (diagAtom k).1 := by
  intro i j hij
  exact Nat.cast_injective (mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    (by dsimp [diagAtom] at hij; linarith))

private lemma isProbabilityMeasure_teleMeasure : IsProbabilityMeasure teleMeasure := by
  refine ⟨?_⟩
  rw [teleMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (teleWeight_pos k).le) hasSum_teleWeight.summable,
    hasSum_teleWeight.tsum_eq, ENNReal.ofReal_one]

private lemma teleMeasure_real_apply {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    teleMeasure.real s = ∑' k : ℕ, s.indicator (fun _ ↦ teleWeight k) (diagAtom k) := by
  have hsum : Summable fun k : ℕ ↦ s.indicator (fun _ ↦ teleWeight k) (diagAtom k) :=
    Summable.of_nonneg_of_le (fun k ↦ Set.indicator_nonneg (fun _ _ ↦ (teleWeight_pos k).le) _)
      (fun k ↦ Set.indicator_le_self' (fun _ _ ↦ (teleWeight_pos k).le) _)
      hasSum_teleWeight.summable
  rw [measureReal_def, teleMeasure, Measure.sum_apply _ hs]
  have hterm (k : ℕ) : (ENNReal.ofReal (teleWeight k) • Measure.dirac (diagAtom k)) s =
      ENNReal.ofReal (s.indicator (fun _ ↦ teleWeight k) (diagAtom k)) := by
    rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
    classical
    by_cases h : diagAtom k ∈ s <;> simp [h]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ Set.indicator_nonneg (fun _ _ ↦ (teleWeight_pos k).le) _) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun k ↦
      Set.indicator_nonneg (fun _ _ ↦ (teleWeight_pos k).le) _)]

private lemma teleMeasure_real_singleton (k : ℕ) :
    teleMeasure.real {diagAtom k} = teleWeight k := by
  rw [teleMeasure_real_apply (measurableSet_singleton _), tsum_eq_single k]
  · simp
  · intro m hm; simp [show diagAtom m ≠ diagAtom k from fun h ↦
      hm (diagAtom_fst_injective (congrArg Prod.fst h))]

private lemma teleMeasure_marginal_real_singleton (k : ℕ) :
    teleMeasure.fst.real {(diagAtom k).1} = teleWeight k ∧
      teleMeasure.snd.real {(diagAtom k).2} = teleWeight k := by
  have hgen (proj : ℝ × ℝ → ℝ) (hpm : Measurable proj)
      (hval : ∀ m, proj (diagAtom m) = (diagAtom m).1) :
      (teleMeasure.map proj).real {proj (diagAtom k)} = teleWeight k := by
    rw [measureReal_def, Measure.map_apply hpm (measurableSet_singleton _), ← measureReal_def,
      teleMeasure_real_apply (hpm (measurableSet_singleton _)), tsum_eq_single k]
    · simp
    · intro m hm
      simp [Set.mem_preimage, show proj (diagAtom m) ≠ proj (diagAtom k) by
        rw [hval m, hval k]; exact fun h ↦ hm (diagAtom_fst_injective h)]
  exact ⟨hgen Prod.fst measurable_fst fun _ ↦ rfl, hgen Prod.snd measurable_snd fun _ ↦ rfl⟩

private lemma setIntegral_teleMeasure {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bd : ∀ w, |f w| ≤ C) :
    ∫ w in s, f w ∂teleMeasure = ∑' k : ℕ, teleWeight k * s.indicator f (diagAtom k) := by
  have hprob : IsProbabilityMeasure teleMeasure := isProbabilityMeasure_teleMeasure
  have hint : Integrable (s.indicator f) teleMeasure :=
    Integrable.of_bound (hf_meas.indicator hs).aestronglyMeasurable (max C 0)
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs]
        classical
        by_cases hw : w ∈ s <;> simp [hw, (hf_bd w).trans (le_max_left C 0)])
  rw [← integral_indicator hs, teleMeasure, integral_sum_measure hint]
  exact tsum_congr fun k ↦ by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (teleWeight_pos k).le,
      smul_eq_mul]

private lemma isGlivenkoCantelli_teleMeasure :
    IsGlivenkoCantelli teleMeasure (productBallIndicatorClass ℝ ℝ) := by
  have hprob : IsProbabilityMeasure teleMeasure := isProbabilityMeasure_teleMeasure
  classical
  refine isGlivenkoCantelli_of_bracketingNumber_lt_top teleMeasure
    (fun _ hf ↦ (measurable_of_mem_productBallIndicatorClass hf).aemeasurable) fun ε hε ↦ ?_
  let K : ℕ := Nat.floor (1 / ε) + 1
  let S : Finset (ℝ × ℝ) := (Finset.range K).image diagAtom
  let mkL : Finset (ℝ × ℝ) → (ℝ × ℝ → ℝ) := fun T ↦ (T : Set (ℝ × ℝ)).indicator (fun _ ↦ (1 : ℝ))
  let mkU : Finset (ℝ × ℝ) → (ℝ × ℝ → ℝ) :=
    fun T ↦ ((T : Set (ℝ × ℝ)) ∪ (S : Set (ℝ × ℝ))ᶜ).indicator (fun _ ↦ (1 : ℝ))
  let B : Finset ((ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) := S.powerset.image fun T ↦ (mkL T, mkU T)
  have hSc : teleMeasure.real (S : Set (ℝ × ℝ))ᶜ ≤ ε := by
    have hadd := measureReal_union (μ := teleMeasure)
      (disjoint_compl_right (a := (S : Set (ℝ × ℝ)))) S.measurableSet.compl
    rw [Set.union_compl_self, probReal_univ] at hadd
    have hS_ge : 1 - 1 / ((K : ℝ) + 1) ≤ teleMeasure.real (S : Set (ℝ × ℝ)) := by
      rw [teleMeasure_real_apply S.measurableSet, ← sum_teleWeight_range K]
      have hfin : ∑ k ∈ Finset.range K, teleWeight k =
          ∑ k ∈ Finset.range K, (S : Set (ℝ × ℝ)).indicator (fun _ ↦ teleWeight k) (diagAtom k) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Set.indicator_of_mem (Finset.mem_coe.mpr (Finset.mem_image_of_mem diagAtom hk))]
      rw [hfin]
      exact Summable.sum_le_tsum (Finset.range K)
        (fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ (teleWeight_pos k).le) _)
        (Summable.of_nonneg_of_le (fun k ↦ Set.indicator_nonneg (fun _ _ ↦ (teleWeight_pos k).le) _)
          (fun k ↦ Set.indicator_le_self' (fun _ _ ↦ (teleWeight_pos k).le) _)
          hasSum_teleWeight.summable)
    have hK_gt : 1 / ε < (K : ℝ) + 1 := by
      have : 1 / ε < (K : ℝ) := by dsimp [K]; exact_mod_cast Nat.lt_floor_add_one (1 / ε)
      linarith
    have hinv_lt : 1 / ((K : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      calc (1 : ℝ) = (1 / ε) * ε := (one_div_mul_cancel hε.ne').symm
        _ < ((K : ℝ) + 1) * ε := mul_lt_mul_of_pos_right hK_gt hε
        _ = ε * ((K : ℝ) + 1) := mul_comm _ _
    linarith
  have hcov : IsBracketingCover teleMeasure ε (productBallIndicatorClass ℝ ℝ) B := by
    refine ⟨fun p hp ↦ ?_, fun f hf ↦ ?_⟩
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hp
      have hTsub : (T : Set (ℝ × ℝ)) ⊆ (S : Set (ℝ × ℝ)) :=
        Finset.coe_subset.mpr (Finset.mem_powerset.mp hT)
      refine ⟨Integrable.of_bound (measurable_const.indicator T.measurableSet).aestronglyMeasurable
          1 (ae_of_all _ fun w ↦ by dsimp [mkL]; by_cases hw : w ∈ T <;> simp [hw]),
        Integrable.of_bound (measurable_const.indicator
          (T.measurableSet.union S.measurableSet.compl)).aestronglyMeasurable 1
          (ae_of_all _ fun w ↦ by dsimp [mkU]; by_cases hw : w ∈ T ∨ w ∉ S <;> simp [hw]),
        fun w ↦ Set.indicator_le_indicator_of_subset Set.subset_union_left (fun _ ↦ zero_le_one) w,
        ?_⟩
      have hdiff_eq : (fun w ↦ mkU T w - mkL T w) =
          ((S : Set (ℝ × ℝ))ᶜ).indicator (1 : ℝ × ℝ → ℝ) := by
        funext w; dsimp only [mkU, mkL, Pi.one_apply]
        by_cases hwS : w ∈ (S : Set (ℝ × ℝ))
        · by_cases hwT : w ∈ (T : Set (ℝ × ℝ)) <;> simp [hwS, hwT]
        · simp [hwS, show w ∉ (T : Set (ℝ × ℝ)) from fun h ↦ hwS (hTsub h)]
      rw [hdiff_eq, integral_indicator_one S.measurableSet.compl]; exact hSc
    · rcases hf with ⟨w₁, w₂, rfl⟩
      let T : Finset (ℝ × ℝ) := S.filter fun w ↦ w ∈ prodMetricBall w₁ w₂
      refine ⟨(mkL T, mkU T), Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr
        (Finset.filter_subset _ _), rfl⟩, fun w ↦ ?_⟩
      by_cases hwS : w ∈ S
      · by_cases hwB : w ∈ prodMetricBall w₁ w₂
        · have hwT : w ∈ T := Finset.mem_filter.mpr ⟨hwS, hwB⟩
          simp [mkL, mkU, hwT, hwB]
        · simp [mkL, mkU, show w ∉ T from fun h ↦ hwB (Finset.mem_filter.mp h).2, hwS, hwB]
      · have hwT : w ∉ T := fun h ↦ hwS (Finset.mem_filter.mp h).1
        by_cases hwB : w ∈ prodMetricBall w₁ w₂ <;> simp [mkL, mkU, hwT, hwS, hwB]
  exact (bracketingNumber_le_card hcov).trans_lt (ENat.natCast_lt_top B.card)

private lemma localCodiffWeight_teleMeasure_sub_trimmed {t : ℝ} (ht : 0 < t) (w₁ w₂ : ℝ × ℝ) :
    localCodiffWeight teleMeasure w₁ w₂ - trimmedLocalCodiffWeight t teleMeasure w₁ w₂ =
      if teleMeasure.real (prodMetricBall w₁ w₂) = 0 then 0
      else 1 - teleMeasure.real (prodMetricBall w₁ w₂) /
        max (teleMeasure.real (prodMetricBall w₁ w₂)) t := by
  let A := prodMetricBall w₁ w₂
  have hA : MeasurableSet A := measurableSet_prodMetricBall w₁ w₂
  have hcos_1 (k : ℕ) : Real.cos (diagAtom k).1 = 0 := by
    dsimp only [diagAtom]
    rw [add_comm, mul_comm (2 * Real.pi) (k : ℝ), Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
  have hc1 : ∫ w in A, Real.cos (w.1 - w.2) ∂teleMeasure = teleMeasure.real A := by
    rw [setIntegral_teleMeasure hA (f := fun w ↦ Real.cos (w.1 - w.2)) (by fun_prop)
      (fun _ ↦ Real.abs_cos_le_one _), teleMeasure_real_apply hA]
    refine tsum_congr fun k ↦ ?_
    have hsub : Real.cos ((diagAtom k).1 - (diagAtom k).2) = 1 := by simp [diagAtom]
    classical
    by_cases hm : diagAtom k ∈ A <;> simp [hm, hsub]
  have hc_zero (f : ℝ × ℝ → ℝ) (hfm : Measurable f) (hfb : ∀ w, |f w| ≤ 1)
      (hf0 : ∀ k, f (diagAtom k) = 0) : ∫ w in A, f w ∂teleMeasure = 0 := by
    rw [setIntegral_teleMeasure hA hfm hfb]
    have hz (k : ℕ) : teleWeight k * A.indicator f (diagAtom k) = 0 := by
      classical
      by_cases hm : diagAtom k ∈ A <;> simp [hm, hf0]
    simp_rw [hz, tsum_zero]
  rw [localCodiffWeight_def, trimmedLocalCodiffWeight_of_pos ht, hc1,
    hc_zero (fun w ↦ Real.cos w.1) (by fun_prop) (fun _ ↦ Real.abs_cos_le_one _) hcos_1,
    hc_zero (fun w ↦ Real.cos w.2) (by fun_prop) (fun _ ↦ Real.abs_cos_le_one _) hcos_1]
  by_cases hp : teleMeasure.real A = 0
  · rw [ite_eq_left hp, ite_eq_left hp]; simp [hp]
  · rw [ite_eq_right hp, ite_eq_right hp, div_self hp]; ring

private lemma ballCodiffSq_sub_trimmed_ge_of_diag {t : ℝ} (ht : 0 < t) (k : ℕ) :
    teleWeight k ^ 2 * (teleWeight k * (1 - teleWeight k)) ^ 2 *
        (1 - teleWeight k / max (teleWeight k) t) ≤
      ballCodiffSq teleMeasure - trimmedBallCodiffSq t teleMeasure := by
  have hprob : IsProbabilityMeasure teleMeasure := isProbabilityMeasure_teleMeasure
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ (ballDiscrepancy teleMeasure p.1 p.2) ^ 2 *
    (localCodiffWeight teleMeasure p.1 p.2 - trimmedLocalCodiffWeight t teleMeasure p.1 p.2)
  have hf_int1 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (ballDiscrepancy teleMeasure p.1 p.2) ^ 2 * localCodiffWeight teleMeasure p.1 p.2)
      (teleMeasure.prod teleMeasure) :=
    Integrable.of_bound ((((measurable_ballDiscrepancy teleMeasure).pow_const 2).mul
      (measurable_localCodiffWeight teleMeasure)).aestronglyMeasurable) 2 (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        have hd : |ballDiscrepancy teleMeasure p.1 p.2| ^ 2 ≤ 1 := by
          simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_ballDiscrepancy_le_one _ p.1 p.2) 2
        nlinarith [sq_nonneg |ballDiscrepancy teleMeasure p.1 p.2|,
          abs_nonneg (localCodiffWeight teleMeasure p.1 p.2),
          abs_localCodiffWeight_le_two teleMeasure p.1 p.2])
  have hf_int2 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (ballDiscrepancy teleMeasure p.1 p.2) ^ 2 * trimmedLocalCodiffWeight t teleMeasure p.1 p.2)
      (teleMeasure.prod teleMeasure) :=
    Integrable.of_bound ((((measurable_ballDiscrepancy teleMeasure).pow_const 2).mul
      (measurable_trimmedLocalCodiffWeight t teleMeasure)).aestronglyMeasurable) 2
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]
        exact abs_ballDiscrepancy_sq_mul_trimmedLocalCodiffWeight_le_two t _ p)
  have hdiff_eq : ballCodiffSq teleMeasure - trimmedBallCodiffSq t teleMeasure =
      ∫ p, f p ∂(teleMeasure.prod teleMeasure) := by
    rw [ballCodiffSq_def, trimmedBallCodiffSq_def, ← integral_sub hf_int1 hf_int2]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only [f]; ring)
  have hf_nonneg (p : (ℝ × ℝ) × (ℝ × ℝ)) : 0 ≤ f p := by
    refine mul_nonneg (sq_nonneg _) ?_
    rw [localCodiffWeight_teleMeasure_sub_trimmed ht]
    by_cases hp : teleMeasure.real (prodMetricBall p.1 p.2) = 0
    · rw [ite_eq_left hp]
    · rw [ite_eq_right hp]
      linarith [(div_le_one (lt_of_lt_of_le ht (le_max_right _ _))).mpr
        (le_max_left (teleMeasure.real (prodMetricBall p.1 p.2)) t)]
  have hf_int : Integrable f (teleMeasure.prod teleMeasure) := by
    have heq : f = fun p ↦ (ballDiscrepancy teleMeasure p.1 p.2) ^ 2 *
        localCodiffWeight teleMeasure p.1 p.2 - (ballDiscrepancy teleMeasure p.1 p.2) ^ 2 *
          trimmedLocalCodiffWeight t teleMeasure p.1 p.2 := by funext p; dsimp only [f]; ring
    rw [heq]; exact hf_int1.sub hf_int2
  have hmass : (teleMeasure.prod teleMeasure).real {(diagAtom k, diagAtom k)} =
      teleWeight k ^ 2 := by
    rw [← Set.singleton_prod_singleton, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, teleMeasure_real_singleton, sq]
  have hf_val : f (diagAtom k, diagAtom k) =
      (teleWeight k * (1 - teleWeight k)) ^ 2 * (1 - teleWeight k / max (teleWeight k) t) := by
    dsimp only [f]
    have hD : ballDiscrepancy teleMeasure (diagAtom k) (diagAtom k) =
        teleWeight k * (1 - teleWeight k) := by
      rw [ballDiscrepancy_def, prodMetricBall_self, closedMetricBall_self, closedMetricBall_self,
        teleMeasure_real_singleton, (teleMeasure_marginal_real_singleton k).1,
        (teleMeasure_marginal_real_singleton k).2]; ring
    rw [hD, localCodiffWeight_teleMeasure_sub_trimmed ht, prodMetricBall_self,
      teleMeasure_real_singleton, ite_eq_right (teleWeight_pos k).ne']
  rw [hdiff_eq]
  calc teleWeight k ^ 2 * (teleWeight k * (1 - teleWeight k)) ^ 2 *
          (1 - teleWeight k / max (teleWeight k) t)
      = (teleMeasure.prod teleMeasure).real {(diagAtom k, diagAtom k)} *
          f (diagAtom k, diagAtom k) := by rw [hmass, hf_val]; ring
    _ = ∫ p in {(diagAtom k, diagAtom k)}, f p ∂(teleMeasure.prod teleMeasure) := by
        rw [integral_singleton, smul_eq_mul]
    _ ≤ ∫ p, f p ∂(teleMeasure.prod teleMeasure) :=
        setIntegral_le_integral hf_int (ae_of_all _ hf_nonneg)

private lemma exists_teleWeight_mem_band {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1 / 5) :
    ∃ k : ℕ, 1 ≤ k ∧ t / 8 ≤ teleWeight k ∧ teleWeight k ≤ t / 2 := by
  let k : ℕ := Nat.ceil (√(2 / t))
  have h10 : (10 : ℝ) ≤ 2 / t := by rw [le_div_iff₀ ht_pos]; linarith
  have hrt_ge3 : (3 : ℝ) ≤ √(2 / t) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hk_ge : √(2 / t) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < √(2 / t) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hsq : √(2 / t) * √(2 / t) = 2 / t := Real.mul_self_sqrt (by positivity)
  have hprod_ge : 2 / t ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) := by nlinarith
  have hprod_le : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ 8 / t := by
    have h4 : (2 * √(2 / t)) * (2 * √(2 / t)) = 8 / t := by
      calc (2 * √(2 / t)) * (2 * √(2 / t)) = 4 * (√(2 / t) * √(2 / t)) := by ring
        _ = 4 * (2 / t) := by rw [hsq]
        _ = 8 / t := by ring
    nlinarith
  refine ⟨k, by exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ)), ?_, ?_⟩
  · dsimp only [teleWeight]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : t * (8 / t) = 8 := by field_simp [ht_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hprod_le ht_pos.le]
  · dsimp only [teleWeight]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : t * (2 / t) = 2 := by field_simp [ht_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hprod_ge ht_pos.le]

/-- **Trimming-rate divergence counterexample**: there exist a probability measure `F` on `ℝ × ℝ`
satisfying `IsGlivenkoCantelli F (productBallIndicatorClass ℝ ℝ)` and a positive decreasing
trimming sequence `a n ↓ 0` with `n * a n → ∞` such that `√n * (trimmedEmpBallCodiffSq (a n) -
ballCodiffSq F)` diverges to `∞` in probability (every bounded window `[-M, M]` has probability
tending to `0`). -/
theorem exists_trimming_rate_divergence_counterexample :
    ∃ (F : Measure (ℝ × ℝ)) (a : ℕ → ℝ),
      IsProbabilityMeasure F ∧
      IsGlivenkoCantelli F (productBallIndicatorClass ℝ ℝ) ∧
      (∀ n, 0 < a n) ∧
      Antitone a ∧
      Tendsto a atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * a n) atTop atTop ∧
      ∀ M > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ F).real
        {z : Fin n → ℝ × ℝ |
          |√(n : ℝ) * (trimmedEmpBallCodiffSq (a n) (fun k ↦ (z k).1) (fun k ↦ (z k).2) -
            ballCodiffSq F)| ≤ M}) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(1 / 20 : ℝ))
  have ha_pos : ∀ n, 0 < a n := fun n ↦ Real.rpow_pos_of_pos (by positivity) _
  have ha_anti : Antitone a := fun m n hmn ↦
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
  have ha_zero : Tendsto a atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hpow_top (p c : ℝ) (hp : 0 < p) (hc : 0 < c) :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ p / c) atTop atTop :=
    ((tendsto_rpow_atTop hp).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_div_const hc
  have ha_na : Tendsto (fun n : ℕ ↦ (n : ℝ) * a n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hpow_top (19 / 20) 2 (by norm_num) (by norm_num))
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have heq : ((n : ℝ) + 1) ^ (19 / 20 : ℝ) / 2 = (((n : ℝ) + 1) / 2) * a n := by
      dsimp only [a]; rw [div_mul_eq_mul_div, ← Real.rpow_one_add' (by positivity) (by norm_num)]
      norm_num
    rw [heq]; exact mul_le_mul_of_nonneg_right (by linarith) (ha_pos n).le
  have hrt_half (n : ℕ) (hn1 : 1 ≤ n) : √((n : ℝ) + 1) / 2 ≤ √(n : ℝ) := by
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [div_le_iff₀ (by norm_num)]
    calc √((n : ℝ) + 1) ≤ √(4 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = √4 * √(n : ℝ) := Real.sqrt_mul (by norm_num) _
      _ = √(n : ℝ) * 2 := by rw [h4, mul_comm]
  have ha4_eq (n : ℕ) : (a n) ^ 4 = ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ)) := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  refine ⟨teleMeasure, a, isProbabilityMeasure_teleMeasure, isGlivenkoCantelli_teleMeasure,
    ha_pos, ha_anti, ha_zero, ha_na, fun M hM ↦ ?_⟩
  have hprob : IsProbabilityMeasure teleMeasure := isProbabilityMeasure_teleMeasure
  have hbias_lower : ∀ᶠ n : ℕ in atTop,
      (a n) ^ 4 / 32768 ≤ ballCodiffSq teleMeasure - trimmedBallCodiffSq (a n) teleMeasure := by
    filter_upwards [(ha_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5))).mono
      fun _ h ↦ h.le] with n hn5
    obtain ⟨k, hk1, hlo, hhi⟩ := exists_teleWeight_mem_band (ha_pos n) hn5
    have hwk_le : teleWeight k ≤ 1 / 2 := by
      have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      dsimp only [teleWeight]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h1sub : 1 / 2 ≤ 1 - teleWeight k / a n := by
      have : teleWeight k / a n ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (ha_pos n) (by norm_num)]; linarith
      linarith
    have hD2 : (a n) ^ 2 / 256 ≤ (teleWeight k * (1 - teleWeight k)) ^ 2 :=
      (show (a n) ^ 2 / 256 = (a n / 16) ^ 2 by ring).trans_le
        (pow_le_pow_left₀ (by positivity) (by nlinarith [ha_pos n]) 2)
    have hw2 : (a n) ^ 2 / 64 ≤ teleWeight k ^ 2 :=
      (show (a n) ^ 2 / 64 = (a n / 8) ^ 2 by ring).trans_le
        (pow_le_pow_left₀ (by positivity) hlo 2)
    refine le_trans ?_ (ballCodiffSq_sub_trimmed_ge_of_diag (ha_pos n) k)
    rw [max_eq_right (by linarith [ha_pos n])]
    exact (show (a n) ^ 4 / 32768 = ((a n) ^ 2 / 64) * ((a n) ^ 2 / 256) * (1 / 2) by ring).trans_le
      (mul_le_mul (mul_le_mul hw2 hD2 (by positivity) (by positivity)) h1sub (by norm_num)
        (by positivity))
  have hsqrt_a4_div : Tendsto (fun n : ℕ ↦ √(n : ℝ) * (a n) ^ 4 / 32768) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hpow_top (3 / 10) 65536 (by norm_num) (by norm_num))
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have h310 : ((n : ℝ) + 1) ^ (3 / 10 : ℝ) = √((n : ℝ) + 1) * (a n) ^ 4 := by
      rw [ha4_eq n, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]; norm_num
    rw [show ((n : ℝ) + 1) ^ (3 / 10 : ℝ) / 65536 = (√((n : ℝ) + 1) / 2) * (a n) ^ 4 / 32768 by
      rw [h310]; ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hrt_half n hn1) (by positivity))
      (by norm_num)
  have hratio : Tendsto (fun n : ℕ ↦
      (100 * (a n)⁻¹ ^ 3) / (√(n : ℝ) * (a n) ^ 4 / 32768 - M)) atTop (𝓝 0) := by
    have hinv_tend : Tendsto (fun n : ℕ ↦
        (√(n : ℝ) * (a n) ^ 4 / 32768 - M) / (100 * (a n)⁻¹ ^ 3)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_
        ((hpow_top (3 / 20) 6553600 (by norm_num) (by norm_num)).atTop_add
          (tendsto_const_nhds (x := -(M / 100))))
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have ha_inv3 : (a n)⁻¹ ^ 3 = ((n : ℝ) + 1) ^ (3 / 20 : ℝ) := by
        dsimp only [a]; rw [← Real.rpow_neg (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]; norm_num
      have ha_inv_ge1 : 1 ≤ (a n)⁻¹ ^ 3 := by
        rw [ha_inv3]
        exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
      rw [sub_div]
      have h1 : ((n : ℝ) + 1) ^ (3 / 20 : ℝ) / 6553600 ≤
          (√(n : ℝ) * (a n) ^ 4 / 32768) / (100 * (a n)⁻¹ ^ 3) := by
        have hnum : ((n : ℝ) + 1) ^ (3 / 20 : ℝ) * (100 * (a n)⁻¹ ^ 3) =
            100 * (√((n : ℝ) + 1) * (a n) ^ 4) := by
          rw [ha_inv3, ha4_eq n, Real.sqrt_eq_rpow,
            show ((n : ℝ) + 1) ^ (3 / 20 : ℝ) * (100 * ((n : ℝ) + 1) ^ (3 / 20 : ℝ)) =
              100 * (((n : ℝ) + 1) ^ (3 / 20 : ℝ) * ((n : ℝ) + 1) ^ (3 / 20 : ℝ)) by ring,
            ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; norm_num
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [hrt_half n hn1, pow_nonneg (ha_pos n).le 4]
      have h2 : M / (100 * (a n)⁻¹ ^ 3) ≤ M / 100 :=
        div_le_div_of_nonneg_left hM.le (by norm_num) (by linarith)
      linarith
    exact (tendsto_inv_atTop_zero.comp hinv_tend).congr fun n ↦ by simp [inv_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 4, hbias_lower,
    (ha_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le,
    hsqrt_a4_div.eventually (eventually_gt_atTop M)] with n hn4 hbias hn_a1 hbig
  let πn := Measure.pi fun _ : Fin n ↦ teleMeasure
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let f : (Fin n → ℝ × ℝ) → ℝ := fun z ↦
    √(n : ℝ) * |trimmedEmpBallCodiffSq (a n) (fun k ↦ (z k).1) (fun k ↦ (z k).2) -
      trimmedBallCodiffSq (a n) teleMeasure|
  have hf_int : Integrable f πn :=
    (integrable_abs_trimmedEmpBallCodiffSq_sub_const teleMeasure (a n) _
      (abs_trimmedBallCodiffSq_le_two (a n) teleMeasure) n).const_mul _
  have hsub : {z : Fin n → ℝ × ℝ |
        |√(n : ℝ) * (trimmedEmpBallCodiffSq (a n) (fun k ↦ (z k).1) (fun k ↦ (z k).2) -
          ballCodiffSq teleMeasure)| ≤ M} ⊆
      {z : Fin n → ℝ × ℝ | √(n : ℝ) * (a n) ^ 4 / 32768 - M ≤ f z} := fun z hz ↦ by
    have hz' : |√(n : ℝ) * (trimmedEmpBallCodiffSq (a n) (fun k ↦ (z k).1) (fun k ↦ (z k).2) -
        ballCodiffSq teleMeasure)| ≤ M := hz
    have h1 : √(n : ℝ) * (a n) ^ 4 / 32768 ≤
        √(n : ℝ) * (ballCodiffSq teleMeasure - trimmedBallCodiffSq (a n) teleMeasure) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hbias hsqrt_pos.le
    have h2 : √(n : ℝ) * (ballCodiffSq teleMeasure - trimmedBallCodiffSq (a n) teleMeasure) ≤
        |√(n : ℝ) * (trimmedEmpBallCodiffSq (a n) (fun k ↦ (z k).1) (fun k ↦ (z k).2) -
          ballCodiffSq teleMeasure)| + f z := by
      dsimp only [f]
      rw [show √(n : ℝ) * (ballCodiffSq teleMeasure - trimmedBallCodiffSq (a n) teleMeasure) =
        -(√(n : ℝ) * (trimmedEmpBallCodiffSq (a n) (fun k ↦ (z k).1) (fun k ↦ (z k).2) -
          ballCodiffSq teleMeasure)) + √(n : ℝ) *
          (trimmedEmpBallCodiffSq (a n) (fun k ↦ (z k).1) (fun k ↦ (z k).2) -
            trimmedBallCodiffSq (a n) teleMeasure) by ring]
      linarith [neg_le_abs (√(n : ℝ) * (trimmedEmpBallCodiffSq (a n) (fun k ↦ (z k).1)
        (fun k ↦ (z k).2) - ballCodiffSq teleMeasure)),
        mul_le_mul_of_nonneg_left (le_abs_self (trimmedEmpBallCodiffSq (a n) (fun k ↦ (z k).1)
          (fun k ↦ (z k).2) - trimmedBallCodiffSq (a n) teleMeasure)) hsqrt_pos.le]
    change √(n : ℝ) * (a n) ^ 4 / 32768 - M ≤ f z; linarith
  have hL1 : ∫ z, f z ∂πn ≤ 100 * (a n)⁻¹ ^ 3 := by
    dsimp only [f]; rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left
      (integral_abs_trimmedEmpBallCodiffSq_sub_le teleMeasure (ha_pos n) hn_a1 hn4)
      hsqrt_pos.le).trans_eq (by field_simp [hsqrt_pos.ne'])
  have hmk : (√(n : ℝ) * (a n) ^ 4 / 32768 - M) *
      πn.real {z : Fin n → ℝ × ℝ | √(n : ℝ) * (a n) ^ 4 / 32768 - M ≤ f z} ≤ ∫ z, f z ∂πn := by
    simpa only [measureReal_def] using mul_meas_ge_le_integral_of_nonneg
      (ae_of_all πn fun _ ↦ mul_nonneg hsqrt_pos.le (abs_nonneg _)) hf_int
      (√(n : ℝ) * (a n) ^ 4 / 32768 - M)
  refine (measureReal_mono hsub).trans ?_
  rw [le_div_iff₀' (sub_pos.mpr hbig)]
  exact hmk.trans hL1

end TrimmingDivergence

end Papers.arxiv_2607_20821
