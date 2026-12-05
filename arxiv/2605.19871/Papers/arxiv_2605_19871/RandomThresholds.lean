module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiechen Zhang, "Threshold Rules for the
   Classical Prophet Inequality", arXiv:2605.19871, https://arxiv.org/abs/2605.19871. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2605_19871.DeterministicThresholds

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Randomized Median Threshold Certificate (`arXiv:2605.19871`, Sections 4.1–4.2)

Formalizes Sections 4.1 and 4.2 of Jiechen Zhang, *Threshold Rules for the Classical Prophet
Inequality* (`arXiv:2605.19871`), proving the surplus formula for random thresholds
(`eq:random-surplus`), the Stieltjes self-integral lower bound for general right-continuous CDFs
(Footnote 1), the averaged surplus bound (`eq:random-surplus-bound`), and the $1/2$ prophet
inequality guarantee for the randomized analogue $\tau \overset{d}{=} \mathsf{M}$.

## Main declarations

* `integral_pos_sub_eq_tail_integral`: tail integral formula
  $\mathbb{E}[(X_i - t)^+] = \int_{(t, \infty)} (1 - F_i(x))\,dx$.
* `random_threshold_surplus_formula`: double-integral surplus formula for any independent random
  threshold $\tau \ge 0$ (`eq:random-surplus`, Section 4.1).
* `integral_cdf_self_ge_half_sq`, `integral_cdf_self_eq_half_sq_of_noAtoms`: Stieltjes
  self-integral bound $\int_{[0, x]} F(t)\,dF(t) \ge \frac{1}{2} F(x)^2$ (Footnote 1).
* `telescoping_prod_cdf`: telescoping identity
  $\sum_{i=1}^n (1 - F_i(x))\prod_{j < i} F_j(x) = 1 - F(x)$.
* `integral_pos_sub_iid_eq`:
  $\mathbb{E}[(\mathsf{M} - \tau)^+] = \int_{(0, \infty)} F(x)(1 - F(x))\,dx$
  for an independent copy $\tau \overset{d}{=} \mathsf{M}$.
* `random_median_surplus_bound`, `random_median_threshold_prophet_ineq`: averaged surplus bound
  (`eq:random-surplus-bound`) and
  $\mathbb{E}[\mathsf{ALG}(\tau)] \ge \frac{1}{2}\mathbb{E}[\mathsf{M}]$
  for $\tau \overset{d}{=} \mathsf{M}$ (Section 4.2).

## Source correspondence

* `main.tex`:
  * Section 4.1 (A surplus formula for random thresholds, lines 204–234):
    `integral_pos_sub_eq_tail_integral`,
    `random_threshold_surplus_formula`.
  * Section 4.2 (A randomized analogue of the median threshold, lines 235–330, Footnote 1):
    `integral_cdf_self_ge_half_sq`,
    `integral_cdf_self_eq_half_sq_of_noAtoms`, `telescoping_prod_cdf`, `integral_pos_sub_iid_eq`,
    `random_median_surplus_bound`, `random_median_threshold_prophet_ineq`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2605_19871

open MeasureTheory ProbabilityTheory Finset Filter Topology

section RandomSurplusFormula

/-- Helper: any cumulative distribution function `cdf μ` is monotone, hence Borel measurable. -/
private lemma measurable_cdf (μ : Measure ℝ) : Measurable (cdf μ) :=
  (monotone_cdf μ).measurable

/-- Helper: finite sums of measurable `ENNReal`-valued functions commute with `lintegral`. -/
private lemma lintegral_finset_sum' {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ENNReal} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq, lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Helper: a measurable bounded real function is `IntegrableOn` any finite-measure set. -/
private lemma integrableOn_of_measurable_bounded {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) (hs_fin : μ s ≠ ⊤) {f : α → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hC : ∀ x ∈ s, ‖f x‖ ≤ C) :
    IntegrableOn f s μ := by
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  have hle : (∫⁻ x in s, ‖f x‖ₑ ∂μ) ≤ ∫⁻ _ in s, ENNReal.ofReal C ∂μ := by
    refine setLIntegral_mono' hs fun x hx ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC x hx)
  rw [setLIntegral_const] at hle
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hs_fin))

/-- Helper: product of marginal CDFs over any index set is nonnegative. -/
private lemma prod_marginalCdf_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (s : Finset (Fin n)) (x : ℝ) :
    0 ≤ ∏ j ∈ s, marginalCdf P X j x :=
  Finset.prod_nonneg fun j _ ↦ cdf_nonneg (P.map (X j)) x

/-- Helper: product of marginal CDFs over any index set is at most $1$. -/
private lemma prod_marginalCdf_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (s : Finset (Fin n)) (x : ℝ) :
    ∏ j ∈ s, marginalCdf P X j x ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    calc marginalCdf P X a x * ∏ j ∈ s, marginalCdf P X j x
        ≤ 1 * 1 := mul_le_mul (cdf_le_one (P.map (X a)) x) ih
          (prod_marginalCdf_nonneg P X s x) zero_le_one
      _ = 1 := one_mul 1

/-- Helper: product of marginal CDFs is monotone in $x$. -/
private lemma prod_marginalCdf_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (s : Finset (Fin n)) {t x : ℝ} (htx : t ≤ x) :
    ∏ j ∈ s, marginalCdf P X j t ≤ ∏ j ∈ s, marginalCdf P X j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (monotone_cdf (P.map (X a)) htx) ih
      (prod_marginalCdf_nonneg P X s t) (cdf_nonneg (P.map (X a)) x)

/-- Tail integral formula for $(X_i - t)^+$ when $X_i \ge 0$ and $t \ge 0$:
$$\mathbb{E}[(X_i - t)^+] = \int_{(t, \infty)} (1 - F_i(x))\,dx.$$ -/
theorem integral_pos_sub_eq_tail_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P) (i : Fin n)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, max (X i ω - t) 0 ∂P = ∫ x in Set.Ioi t, (1 - marginalCdf P X i x) := by
  have hint_lhs : Integrable (fun ω ↦ max (X i ω - t) 0) P := by
    refine Integrable.mono' (hX_int i)
      (((hX_meas i).sub measurable_const).max measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [hX_nn i ω]) (hX_nn i ω)
  have h_enn : (∫⁻ ω, ENNReal.ofReal (max (X i ω - t) 0) ∂P) =
      ∫⁻ x in Set.Ioi t, ENNReal.ofReal (1 - marginalCdf P X i x) := by
    have hpt : ∀ ω, ENNReal.ofReal (max (X i ω - t) 0) =
        ∫⁻ x in Set.Ioi t, Set.indicator {y : ℝ | y < X i ω} (fun _ ↦ (1 : ENNReal)) x := by
      intro ω
      by_cases hle : X i ω ≤ t
      · rw [max_eq_right (sub_nonpos.mpr hle), ENNReal.ofReal_zero]
        symm
        refine (lintegral_eq_zero_iff (measurable_const.indicator measurableSet_Iio)).mpr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx_gt
        by_cases hx : x < X i ω
        · exact absurd (lt_of_lt_of_le hx hle) (not_lt.mpr (le_of_lt hx_gt))
        · simp [hx]
      · push Not at hle
        rw [max_eq_left (sub_nonneg.mpr (le_of_lt hle))]
        have hinter : Set.Ioi t ∩ {y : ℝ | y < X i ω} = Set.Ioo t (X i ω) := by
          ext y
          simp
        have hmeas_y : MeasurableSet {y : ℝ | y < X i ω} :=
          measurableSet_lt measurable_id measurable_const
        rw [lintegral_indicator hmeas_y, setLIntegral_const, Measure.restrict_apply hmeas_y,
          Set.inter_comm, hinter, Real.volume_Ioo, ENNReal.ofReal_sub (X i ω) ht]
        simp
    simp_rw [hpt]
    rw [lintegral_lintegral_swap]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      have hset : {ω | x < X i ω} = (X i ⁻¹' Set.Iic x)ᶜ := by
        ext ω
        simp
      have hind_eq : (fun ω ↦ Set.indicator {y : ℝ | y < X i ω} (fun _ ↦ (1 : ENNReal)) x) =
          Set.indicator {ω | x < X i ω} (fun _ ↦ (1 : ENNReal)) := by
        ext ω
        simp [Set.indicator]
      simp_rw [hind_eq]
      rw [lintegral_indicator (measurableSet_lt measurable_const (hX_meas i)),
        setLIntegral_const, hset, prob_compl_eq_one_sub (hX_meas i measurableSet_Iic),
        marginalCdf_eq_real hX_meas, Measure.real,
        ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal (measure_ne_top P _), one_mul]
      rfl
    · have hmeas_set : MeasurableSet {p : Ω × ℝ | p.2 < X i p.1} :=
        measurableSet_lt measurable_snd ((hX_meas i).comp measurable_fst)
      have heq_ind :
          Function.uncurry (fun ω x ↦ Set.indicator {y : ℝ | y < X i ω} (fun _ ↦ (1 : ENNReal)) x) =
          Set.indicator {p : Ω × ℝ | p.2 < X i p.1} (fun _ ↦ (1 : ENNReal)) := by
        ext p
        simp [Function.uncurry, Set.indicator]
      rw [heq_ind]
      exact (measurable_const.indicator hmeas_set).aemeasurable
  have h_fin : (∫⁻ x in Set.Ioi t, ENNReal.ofReal (1 - marginalCdf P X i x)) ≠ ⊤ := by
    rw [← h_enn]
    exact hint_lhs.lintegral_lt_top.ne
  have hint_rhs : IntegrableOn (fun x ↦ 1 - marginalCdf P X i x) (Set.Ioi t) volume := by
    refine ⟨(measurable_const.sub (measurable_cdf (P.map (X i)))).aestronglyMeasurable, ?_⟩
    have hnn_rhs : ∀ x, 0 ≤ 1 - marginalCdf P X i x :=
      fun x ↦ sub_nonneg.mpr (cdf_le_one (P.map (X i)) x)
    have heq_norm : ∀ x, (‖1 - marginalCdf P X i x‖ₑ : ENNReal) =
        ENNReal.ofReal (1 - marginalCdf P X i x) := fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn_rhs x)]
    refine (setLIntegral_mono' measurableSet_Ioi fun x _ ↦ le_of_eq (heq_norm x)).trans_lt ?_
    exact lt_top_iff_ne_top.mpr h_fin
  have h_lhs := integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω ↦ le_max_right _ (0 : ℝ)) hint_lhs.aestronglyMeasurable
  have h_rhs := integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ sub_nonneg.mpr (cdf_le_one (P.map (X i)) x))
    hint_rhs.aestronglyMeasurable
  rw [marginalCdf_def] at h_enn ⊢
  rw [h_lhs, h_rhs, h_enn]

/-- For $t \ge 0$, $x \mapsto 1 - F_i(x)$ is Lebesgue integrable on $(t, \infty)$ whenever
$X_i \ge 0$ is integrable. -/
private lemma integrableOn_Ioi_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_int : ∀ i, Integrable (X i) P) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun x ↦ 1 - marginalCdf P X i x) (Set.Ioi t) volume := by
  have hint_lhs : Integrable (fun ω ↦ max (X i ω - t) (0 : ℝ)) P :=
    ((hX_int i).sub (integrable_const t)).sup (integrable_zero _ _ _)
  have h_enn : (∫⁻ ω, ENNReal.ofReal (max (X i ω - t) 0) ∂P) =
      ∫⁻ x in Set.Ioi t, ENNReal.ofReal (1 - marginalCdf P X i x) := by
    have hpt : ∀ ω, ENNReal.ofReal (max (X i ω - t) 0) =
        ∫⁻ x in Set.Ioi t, Set.indicator {y : ℝ | y < X i ω} (fun _ ↦ (1 : ENNReal)) x := by
      intro ω
      by_cases hle : X i ω ≤ t
      · rw [max_eq_right (sub_nonpos.mpr hle), ENNReal.ofReal_zero]
        symm
        refine (lintegral_eq_zero_iff (measurable_const.indicator measurableSet_Iio)).mpr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx_gt
        by_cases hx : x < X i ω
        · exact absurd (lt_of_lt_of_le hx hle) (not_lt.mpr (le_of_lt hx_gt))
        · simp [hx]
      · push Not at hle
        rw [max_eq_left (sub_nonneg.mpr (le_of_lt hle))]
        have hinter : Set.Ioi t ∩ {y : ℝ | y < X i ω} = Set.Ioo t (X i ω) := by
          ext y
          simp
        have hmeas_y : MeasurableSet {y : ℝ | y < X i ω} :=
          measurableSet_lt measurable_id measurable_const
        rw [lintegral_indicator hmeas_y, setLIntegral_const, Measure.restrict_apply hmeas_y,
          Set.inter_comm, hinter, Real.volume_Ioo, ENNReal.ofReal_sub (X i ω) ht]
        simp
    simp_rw [hpt]
    rw [lintegral_lintegral_swap]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      have hset : {ω | x < X i ω} = (X i ⁻¹' Set.Iic x)ᶜ := by
        ext ω
        simp
      have hind_eq : (fun ω ↦ Set.indicator {y : ℝ | y < X i ω} (fun _ ↦ (1 : ENNReal)) x) =
          Set.indicator {ω | x < X i ω} (fun _ ↦ (1 : ENNReal)) := by
        ext ω
        simp [Set.indicator]
      simp_rw [hind_eq]
      rw [lintegral_indicator (measurableSet_lt measurable_const (hX_meas i)),
        setLIntegral_const, hset, prob_compl_eq_one_sub (hX_meas i measurableSet_Iic),
        marginalCdf_eq_real hX_meas, Measure.real,
        ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal (measure_ne_top P _), one_mul]
      rfl
    · have hmeas_set : MeasurableSet {p : Ω × ℝ | p.2 < X i p.1} :=
        measurableSet_lt measurable_snd ((hX_meas i).comp measurable_fst)
      have heq_ind :
          Function.uncurry (fun ω x ↦ Set.indicator {y : ℝ | y < X i ω} (fun _ ↦ (1 : ENNReal)) x) =
          Set.indicator {p : Ω × ℝ | p.2 < X i p.1} (fun _ ↦ (1 : ENNReal)) := by
        ext p
        simp [Function.uncurry, Set.indicator]
      rw [heq_ind]
      exact (measurable_const.indicator hmeas_set).aemeasurable
  refine ⟨(measurable_const.sub (measurable_cdf (P.map (X i)))).aestronglyMeasurable, ?_⟩
  have hnn_rhs : ∀ x, 0 ≤ 1 - marginalCdf P X i x :=
    fun x ↦ sub_nonneg.mpr (cdf_le_one (P.map (X i)) x)
  have heq_norm : ∀ x, (‖1 - marginalCdf P X i x‖ₑ : ENNReal) =
      ENNReal.ofReal (1 - marginalCdf P X i x) := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn_rhs x)]
  refine (setLIntegral_mono' measurableSet_Ioi fun x _ ↦ le_of_eq (heq_norm x)).trans_lt ?_
  rw [← h_enn]
  exact hint_lhs.lintegral_lt_top

/-- For any finite measure $\mu$ on $\mathbb{R}$, atoms $\{x \mid \mu(\{x\}) \ne 0\}$ have
Lebesgue measure zero. -/
private lemma ae_measure_singleton_eq_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂volume, μ {x} = 0 := by
  have hcnt : Set.Countable {x : ℝ | μ {x} ≠ 0} := by
    have h := Measure.countable_meas_level_set_pos (μ := μ) measurable_id
    convert h using 1
    ext x
    simp [pos_iff_ne_zero]
  rw [ae_iff]
  exact hcnt.measure_zero volume

/-- Measurability of `t ↦ ∫ x in Set.Ioi t, (1 - marginalCdf P X i x)`. -/
private lemma measurable_setIntegral_Ioi_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (X : Fin n → Ω → ℝ) (i : Fin n) :
    Measurable (fun t : ℝ ↦ ∫ x in Set.Ioi t, (1 - marginalCdf P X i x)) := by
  have hint_eq : (fun t : ℝ ↦ ∫ x in Set.Ioi t, (1 - marginalCdf P X i x)) =
      fun t ↦ ∫ x, Set.indicator (Set.Ioi t) (fun y ↦ 1 - marginalCdf P X i y) x := by
    ext t
    rw [integral_indicator measurableSet_Ioi]
  rw [hint_eq]
  refine StronglyMeasurable.measurable ?_
  refine StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ ↦
    Set.indicator (Set.Ioi p.1) (fun y ↦ 1 - marginalCdf P X i y) p.2) ?_
  have heq_ind : (fun p : ℝ × ℝ ↦
      Set.indicator (Set.Ioi p.1) (fun y ↦ 1 - marginalCdf P X i y) p.2) =
      Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun p ↦ 1 - marginalCdf P X i p.2) := by
    ext p
    simp [Set.indicator]
  rw [heq_ind]
  exact ((measurable_const.sub ((measurable_cdf (P.map (X i))).comp measurable_snd)).indicator
    (measurableSet_lt measurable_fst measurable_snd)).stronglyMeasurable

/-- Measurability of `x ↦ ∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂μ`. -/
private lemma measurable_setIntegral_Icc_prod_cdf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (μ : Measure ℝ) [IsFiniteMeasure μ] {n : ℕ} (X : Fin n → Ω → ℝ)
    (i : Fin n) :
    Measurable (fun x : ℝ ↦
      ∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂μ) := by
  have hint_eq : (fun x : ℝ ↦
      ∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂μ) =
      fun x ↦ ∫ t, Set.indicator (Set.Icc 0 x)
        (fun s ↦ ∏ j ∈ Finset.Iio i, marginalCdf P X j s) t ∂μ := by
    ext x
    rw [integral_indicator measurableSet_Icc]
  rw [hint_eq]
  refine StronglyMeasurable.measurable ?_
  refine StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ ↦
    Set.indicator (Set.Icc 0 p.1) (fun s ↦ ∏ j ∈ Finset.Iio i, marginalCdf P X j s) p.2) ?_
  have heq_ind : (fun p : ℝ × ℝ ↦
      Set.indicator (Set.Icc 0 p.1) (fun s ↦ ∏ j ∈ Finset.Iio i, marginalCdf P X j s) p.2) =
      Set.indicator {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1}
        (fun p ↦ ∏ j ∈ Finset.Iio i, marginalCdf P X j p.2) := by
    ext p
    simp [Set.indicator]
  rw [heq_ind]
  exact (((Finset.measurable_fun_prod (Finset.Iio i) fun j _ ↦
    (measurable_cdf (P.map (X j))).comp measurable_snd)).indicator
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))).stronglyMeasurable

/-- Tonelli swap for a single summand of `eq:random-surplus`. -/
private lemma tonelli_surplus_summand {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μτ : Measure ℝ) [IsProbabilityMeasure μτ] {n : ℕ} (X : Fin n → Ω → ℝ) (i : Fin n)
    (hh_int : ∀ t ≥ 0, IntegrableOn (fun x ↦ 1 - marginalCdf P X i x) (Set.Ioi t) volume) :
    (∫⁻ t in Set.Ici 0, ENNReal.ofReal ((∫ x in Set.Ioi t, (1 - marginalCdf P X i x)) *
        (∏ j ∈ Finset.Iio i, marginalCdf P X j t)) ∂μτ) =
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal ((1 - marginalCdf P X i x) *
        ∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂μτ) := by
  let g : ℝ → ℝ := fun t ↦ ∏ j ∈ Finset.Iio i, marginalCdf P X j t
  let h : ℝ → ℝ := fun x ↦ 1 - marginalCdf P X i x
  have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ Finset.prod_nonneg fun j _ ↦ cdf_nonneg (P.map (X j)) t
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ sub_nonneg.mpr (cdf_le_one (P.map (X i)) x)
  have hg_meas : Measurable g :=
    Finset.measurable_fun_prod (Finset.Iio i) fun j _ ↦ measurable_cdf (P.map (X j))
  have hh_meas : Measurable h := measurable_const.sub (measurable_cdf (P.map (X i)))
  have hterm1 : (∫⁻ t in Set.Ici 0, ENNReal.ofReal ((∫ x in Set.Ioi t, h x) * g t) ∂μτ) =
      ∫⁻ t in Set.Ici 0,
        (∫⁻ x in Set.Ioi 0, Set.indicator {p : ℝ × ℝ | p.1 < p.2}
          (fun p ↦ ENNReal.ofReal (g p.1) * ENNReal.ofReal (h p.2)) (t, x)) ∂μτ := by
    rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht,
        ENNReal.ofReal_mul (integral_nonneg hh_nn), mul_comm,
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hh_nn)
          hh_meas.aestronglyMeasurable,
        ENNReal.ofReal_toReal (hh_int t ht).lintegral_lt_top.ne,
        ← lintegral_const_mul _ hh_meas.ennreal_ofReal]
      have hinter : Set.Ioi t ∩ Set.Ioi (0 : ℝ) = Set.Ioi t :=
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi ht)
      have hset_eq : {p : ℝ × ℝ | p.1 < p.2} = {p : ℝ × ℝ | p.2 ∈ Set.Ioi p.1} := rfl
      rw [hset_eq, ← hinter, ← Measure.restrict_restrict measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ioi]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      by_cases htx : t < x <;> simp [Set.indicator, htx]
    · simp [ht]
  rw [hterm1, lintegral_lintegral_swap, ← lintegral_indicator (μ := volume) measurableSet_Ioi]
  conv_rhs => rw [← lintegral_indicator (μ := volume) measurableSet_Ioi]
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_measure_singleton_eq_zero μτ] with x hx_atom
    by_cases hx0 : x ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hx0, Set.indicator_of_mem hx0]
      have h_inner : (∫⁻ t in Set.Ici 0, Set.indicator {p : ℝ × ℝ | p.1 < p.2}
            (fun p ↦ ENNReal.ofReal (g p.1) * ENNReal.ofReal (h p.2)) (t, x) ∂μτ) =
          ENNReal.ofReal (h x) * ∫⁻ t in Set.Ico 0 x, ENNReal.ofReal (g t) ∂μτ := by
        have hinter : Set.Iio x ∩ Set.Ici (0 : ℝ) = Set.Ico 0 x := by
          ext s
          simp [and_comm]
        rw [← lintegral_const_mul _ hg_meas.ennreal_ofReal, ← hinter,
          ← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
        refine setLIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
        by_cases htx : t < x <;> simp [Set.indicator, htx, mul_comm]
      have h_ico_icc : (∫⁻ t in Set.Ico 0 x, ENNReal.ofReal (g t) ∂μτ) =
          ∫⁻ t in Set.Icc 0 x, ENNReal.ofReal (g t) ∂μτ := by
        have hunion : Set.Icc 0 x = Set.Ico 0 x ∪ {x} := by
          ext s
          simp only [Set.mem_Icc, Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hs0, hsx⟩
            rcases lt_or_eq_of_le hsx with hlt | rfl
            · exact Or.inl ⟨hs0, hlt⟩
            · exact Or.inr rfl
          · rintro (⟨hs0, hlt⟩ | rfl)
            · exact ⟨hs0, le_of_lt hlt⟩
            · exact ⟨le_of_lt hx0, le_rfl⟩
        have hdisj : Disjoint (Set.Ico (0 : ℝ) x) {x} := by
          rw [Set.disjoint_singleton_right]
          simp
        rw [hunion, lintegral_union (measurableSet_singleton x) hdisj,
          setLIntegral_measure_zero _ _ hx_atom, add_zero]
      have hg_int : IntegrableOn g (Set.Icc 0 x) μτ :=
        integrableOn_of_measurable_bounded μτ measurableSet_Icc (measure_ne_top μτ _) hg_meas
          fun t _ ↦ by
            rw [Real.norm_of_nonneg (hg_nn t)]
            exact prod_marginalCdf_le_one P X (Finset.Iio i) t
      rw [h_inner, h_ico_icc, ENNReal.ofReal_mul (hh_nn x),
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg_nn)
          hg_meas.aestronglyMeasurable, ENNReal.ofReal_toReal hg_int.lintegral_lt_top.ne]
    · simp [hx0]
  · exact ((hg_meas.comp measurable_fst).ennreal_ofReal.mul
      (hh_meas.comp measurable_snd).ennreal_ofReal).indicator
        (measurableSet_lt measurable_fst measurable_snd) |>.aemeasurable

/-- `ENNReal` lower-integral form of `eq:random-surplus` (Section 4.1). -/
private lemma lintegral_random_threshold_surplus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P)
    (hX_indep : iIndepFun X P) {τ : Ω → ℝ} (hτ_meas : Measurable τ)
    (hτ_nn : ∀ ω, 0 ≤ τ ω) (hτ_indep : IndepFun τ (fun ω (i : Fin n) ↦ X i ω) P) :
    (∫⁻ ω, ENNReal.ofReal (∑ i : Fin n, max (X i ω - τ ω) 0 * stopIndicator X τ i ω) ∂P) =
      (∫⁻ t in Set.Ici 0, ENNReal.ofReal (∑ i : Fin n,
        (∫ x in Set.Ioi t, (1 - marginalCdf P X i x)) *
          (∏ j ∈ Finset.Iio i, marginalCdf P X j t)) ∂(P.map τ)) ∧
    (∫⁻ t in Set.Ici 0, ENNReal.ofReal (∑ i : Fin n,
        (∫ x in Set.Ioi t, (1 - marginalCdf P X i x)) *
          (∏ j ∈ Finset.Iio i, marginalCdf P X j t)) ∂(P.map τ)) =
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (∑ i : Fin n, (1 - marginalCdf P X i x) *
        (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ))) := by
  let μτ : Measure ℝ := P.map τ
  have : IsProbabilityMeasure μτ :=
    ⟨by rw [Measure.map_apply hτ_meas MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
  let Φ : ℝ × (Fin n → ℝ) → ℝ := fun p ↦
    ∑ i : Fin n, max (p.2 i - p.1) 0 *
      stopIndicator (fun j (v : Fin n → ℝ) ↦ v j) (fun _ ↦ p.1) i p.2
  have hΦ_meas : Measurable Φ := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    let sndVec : ℝ × (Fin n → ℝ) → Fin n → ℝ := fun p ↦ p.2
    have hsnd : Measurable sndVec := measurable_snd
    have hm1 : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ max (p.2 i - p.1) (0 : ℝ)) :=
      Measurable.max (((measurable_pi_iff.mp hsnd i)).sub measurable_fst)
        (measurable_const (a := (0 : ℝ)))
    have hm2 : Measurable (fun p : ℝ × (Fin n → ℝ) ↦
        stopIndicator (fun j (v : Fin n → ℝ) ↦ v j) (fun _ ↦ p.1) i p.2) := by
      have heq : (fun p : ℝ × (Fin n → ℝ) ↦
          stopIndicator (fun j (v : Fin n → ℝ) ↦ v j) (fun _ ↦ p.1) i p.2) =
          Set.indicator {p : ℝ × (Fin n → ℝ) | p.1 < p.2 i ∧ ∀ j < i, p.2 j ≤ p.1}
            (fun _ ↦ (1 : ℝ)) := rfl
      rw [heq]
      refine measurable_const.indicator ?_
      change MeasurableSet ({p : ℝ × (Fin n → ℝ) | p.1 < p.2 i} ∩
        {p : ℝ × (Fin n → ℝ) | ∀ j < i, p.2 j ≤ p.1})
      refine (measurableSet_lt measurable_fst (measurable_pi_iff.mp hsnd i)).inter ?_
      have hset : {p : ℝ × (Fin n → ℝ) | ∀ j < i, p.2 j ≤ p.1} =
          ⋂ j ∈ Finset.Iio i, {p : ℝ × (Fin n → ℝ) | p.2 j ≤ p.1} := by
        ext p
        simp
      rw [hset]
      exact Finset.measurableSet_biInter (Finset.Iio i) fun j _ ↦
        measurableSet_le (measurable_pi_iff.mp hsnd j) measurable_fst
    exact hm1.mul hm2
  have hΦ_nn : ∀ p, 0 ≤ Φ p := fun p ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_max_right _ _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p.2)
  have hXvec_meas : Measurable (fun ω (i : Fin n) ↦ X i ω) :=
    measurable_pi_iff.mpr hX_meas
  have hjoint_map : P.map (fun ω ↦ (τ ω, fun i ↦ X i ω)) =
      μτ.prod (P.map (fun ω (i : Fin n) ↦ X i ω)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hτ_meas.aemeasurable hXvec_meas.aemeasurable).mp hτ_indep
  have h_inner_eq : ∀ t : ℝ, 0 ≤ t →
      (∫ v, Φ (t, v) ∂(P.map (fun ω (i : Fin n) ↦ X i ω))) =
        ∑ i : Fin n, (∫ x in Set.Ioi t, (1 - marginalCdf P X i x)) *
          (∏ j ∈ Finset.Iio i, marginalCdf P X j t) := by
    intro t ht
    have hΦt_meas : Measurable (fun v : Fin n → ℝ ↦ Φ (t, v)) :=
      hΦ_meas.comp (measurable_const.prodMk measurable_id)
    rw [integral_map hXvec_meas.aemeasurable hΦt_meas.aestronglyMeasurable]
    have hdet := integral_thresholdAlg_det hX_meas hX_nn hX_int hX_indep ht
    rw [integral_thresholdAlg_decomposition hX_meas hX_nn hX_int measurable_const (fun _ ↦ ht)]
      at hdet
    have hfirst :
        (∫ ω, Set.indicator {ω' | t < prophetMax X ω'} (fun _ ↦ t) ω ∂P) =
          exceedProb P X t * t := by
      rw [integral_indicator (measurableSet_lt measurable_const (measurable_prophetMax hX_meas))]
      simp [exceedProb_def, Measure.real, smul_eq_mul]
    rw [hfirst] at hdet
    have hsum_eq : (∫ ω, ∑ i : Fin n, max (X i ω - t) 0 * stopIndicator X (fun _ ↦ t) i ω ∂P) =
        ∑ i : Fin n, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) * ∫ ω, max (X i ω - t) 0 ∂P := by
      linarith
    have hlhs_eq : (∫ ω, Φ (t, fun i ↦ X i ω) ∂P) =
        ∫ ω, ∑ i : Fin n, max (X i ω - t) 0 * stopIndicator X (fun _ ↦ t) i ω ∂P := rfl
    rw [hlhs_eq, hsum_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_pos_sub_eq_tail_integral hX_meas hX_nn hX_int i ht, mul_comm]
  have h_enn1 : (∫⁻ ω, ENNReal.ofReal
        (∑ i : Fin n, max (X i ω - τ ω) 0 * stopIndicator X τ i ω) ∂P) =
      ∫⁻ t in Set.Ici 0, ENNReal.ofReal (∑ i : Fin n,
        (∫ x in Set.Ioi t, (1 - marginalCdf P X i x)) *
          (∏ j ∈ Finset.Iio i, marginalCdf P X j t)) ∂μτ := by
    have h1 : (∫⁻ ω, ENNReal.ofReal (Φ (τ ω, fun i ↦ X i ω)) ∂P) =
        ∫⁻ p, ENNReal.ofReal (Φ p) ∂(P.map (fun ω ↦ (τ ω, fun i ↦ X i ω))) :=
      (lintegral_map hΦ_meas.ennreal_ofReal (hτ_meas.prodMk hXvec_meas)).symm
    rw [hjoint_map, lintegral_prod _ hΦ_meas.ennreal_ofReal.aemeasurable] at h1
    have hsupp : μτ (Set.Ici (0 : ℝ))ᶜ = 0 := by
      rw [Set.compl_Ici, Measure.map_apply hτ_meas measurableSet_Iio]
      have hemp : τ ⁻¹' Set.Iio 0 = ∅ := by
        ext ω
        simp [not_lt.mpr (hτ_nn ω)]
      rw [hemp]
      simp
    rw [← lintegral_add_compl
          (f := fun t : ℝ ↦ ∫⁻ y, ENNReal.ofReal (Φ (t, y)) ∂(P.map (fun ω (i : Fin n) ↦ X i ω)))
          measurableSet_Ici,
      setLIntegral_measure_zero _ _ hsupp, add_zero] at h1
    refine h1.trans (setLIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_)
    have hint_v : Integrable (fun v ↦ Φ (t, v)) (P.map (fun ω (i : Fin n) ↦ X i ω)) := by
      have hΦt_meas : Measurable (fun v : Fin n → ℝ ↦ Φ (t, v)) :=
        hΦ_meas.comp (measurable_const.prodMk measurable_id)
      rw [integrable_map_measure hΦt_meas.aestronglyMeasurable hXvec_meas.aemeasurable]
      refine Integrable.mono' (integrable_prophetMax hX_meas hX_nn hX_int)
        (hΦ_meas.comp (measurable_const.prodMk hXvec_meas)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [Real.norm_of_nonneg (hΦ_nn _)]
      have hdec := thresholdAlg_pointwise_decomposition X (fun _ ↦ ht) ω
      have hleM := thresholdAlg_le_prophetMax (X := X) (fun _ ↦ ht) ω
      have hfirst_nn : 0 ≤ Set.indicator {ω' | t < prophetMax X ω'} (fun _ ↦ t) ω :=
        Set.indicator_nonneg (fun _ _ ↦ ht) ω
      have heq_f : Φ (t, fun i ↦ X i ω) =
          ∑ i : Fin n, max (X i ω - t) 0 * stopIndicator X (fun _ ↦ t) i ω := rfl
      linarith
    have h_in := h_inner_eq t ht
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun v ↦ hΦ_nn (t, v))
      hint_v.aestronglyMeasurable] at h_in
    rw [← h_in, ENNReal.ofReal_toReal hint_v.lintegral_lt_top.ne]
  have h_enn2 : (∫⁻ t in Set.Ici 0, ENNReal.ofReal (∑ i : Fin n,
        (∫ x in Set.Ioi t, (1 - marginalCdf P X i x)) *
          (∏ j ∈ Finset.Iio i, marginalCdf P X j t)) ∂μτ) =
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (∑ i : Fin n, (1 - marginalCdf P X i x) *
        (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂μτ)) := by
    have hsum1 : ∀ t : ℝ, ENNReal.ofReal (∑ i : Fin n,
        (∫ x in Set.Ioi t, (1 - marginalCdf P X i x)) *
          (∏ j ∈ Finset.Iio i, marginalCdf P X j t)) =
        ∑ i : Fin n, ENNReal.ofReal ((∫ x in Set.Ioi t, (1 - marginalCdf P X i x)) *
          (∏ j ∈ Finset.Iio i, marginalCdf P X j t)) := fun t ↦
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg
        (integral_nonneg fun x ↦ sub_nonneg.mpr (cdf_le_one (P.map (X i)) x))
        (Finset.prod_nonneg fun j _ ↦ cdf_nonneg (P.map (X j)) t)
    have hsum2 : ∀ x : ℝ, ENNReal.ofReal (∑ i : Fin n, (1 - marginalCdf P X i x) *
        (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂μτ)) =
        ∑ i : Fin n, ENNReal.ofReal ((1 - marginalCdf P X i x) *
          (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂μτ)) := fun x ↦
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg
        (sub_nonneg.mpr (cdf_le_one (P.map (X i)) x))
        (integral_nonneg fun t ↦ Finset.prod_nonneg fun j _ ↦ cdf_nonneg (P.map (X j)) t)
    simp_rw [hsum1, hsum2]
    have h_lsum1 : (∫⁻ t in Set.Ici 0, ∑ i : Fin n, ENNReal.ofReal
          ((∫ x in Set.Ioi t, (1 - marginalCdf P X i x)) *
            (∏ j ∈ Finset.Iio i, marginalCdf P X j t)) ∂μτ) =
        ∑ i : Fin n, ∫⁻ t in Set.Ici 0, ENNReal.ofReal
          ((∫ x in Set.Ioi t, (1 - marginalCdf P X i x)) *
            (∏ j ∈ Finset.Iio i, marginalCdf P X j t)) ∂μτ :=
      lintegral_finset_sum' (μτ.restrict (Set.Ici 0)) Finset.univ fun i _ ↦
        ((measurable_setIntegral_Ioi_one_sub_cdf P X i).mul
          (Finset.measurable_fun_prod (Finset.Iio i) fun j _ ↦
            measurable_cdf (P.map (X j)))).ennreal_ofReal
    have h_lsum2 : (∫⁻ x in Set.Ioi 0, ∑ i : Fin n, ENNReal.ofReal
          ((1 - marginalCdf P X i x) *
            (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂μτ))) =
        ∑ i : Fin n, ∫⁻ x in Set.Ioi 0, ENNReal.ofReal
          ((1 - marginalCdf P X i x) *
            (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂μτ)) :=
      lintegral_finset_sum' (volume.restrict (Set.Ioi 0)) Finset.univ fun i _ ↦
        ((measurable_const.sub (measurable_cdf (P.map (X i)))).mul
          (measurable_setIntegral_Icc_prod_cdf P μτ X i)).ennreal_ofReal
    rw [h_lsum1, h_lsum2]
    refine Finset.sum_congr rfl fun i _ ↦ tonelli_surplus_summand P μτ X i ?_
    exact fun t ht ↦ integrableOn_Ioi_one_sub_cdf hX_meas hX_int i ht
  exact ⟨h_enn1, h_enn2⟩

/-- Surplus formula for random thresholds (`eq:random-surplus`, Section 4.1):
for any independent threshold $\tau \ge 0$ with law $\mu_\tau = \mathbb{P} \circ \tau^{-1}$,
$$\mathbb{E}\left[\sum_{i=1}^n (X_i - \tau)^+ I_i\right]
  = \int_{[0, \infty)} \sum_{i=1}^n \left(\int_{(t, \infty)} (1 - F_i(x))\,dx\right)
      \prod_{j < i} F_j(t)\,d\mu_\tau(t)
  = \int_{(0, \infty)} \sum_{i=1}^n (1 - F_i(x))
      \left(\int_{[0, x]} \prod_{j < i} F_j(t)\,d\mu_\tau(t)\right) dx.$$ -/
theorem random_threshold_surplus_formula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P)
    (hX_indep : iIndepFun X P) {τ : Ω → ℝ} (hτ_meas : Measurable τ)
    (hτ_nn : ∀ ω, 0 ≤ τ ω) (hτ_indep : IndepFun τ (fun ω (i : Fin n) ↦ X i ω) P) :
    (∫ ω, ∑ i : Fin n, max (X i ω - τ ω) 0 * stopIndicator X τ i ω ∂P) =
      (∫ t in Set.Ici 0, ∑ i : Fin n,
        (∫ x in Set.Ioi t, (1 - marginalCdf P X i x)) *
          (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ)) ∧
    (∫ t in Set.Ici 0, ∑ i : Fin n,
        (∫ x in Set.Ioi t, (1 - marginalCdf P X i x)) *
          (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ)) =
      ∫ x in Set.Ioi 0, ∑ i : Fin n, (1 - marginalCdf P X i x) *
        (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ)) := by
  let μτ : Measure ℝ := P.map τ
  have : IsProbabilityMeasure μτ :=
    ⟨by rw [Measure.map_apply hτ_meas MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
  have ⟨h_enn1, h_enn2⟩ :=
    lintegral_random_threshold_surplus hX_meas hX_nn hX_int hX_indep hτ_meas hτ_nn hτ_indep
  have h_lhs_nn : ∀ ω, 0 ≤ ∑ i : Fin n, max (X i ω - τ ω) 0 * stopIndicator X τ i ω := fun ω ↦
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (le_max_right _ _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h_lhs_meas : Measurable (fun ω ↦
      ∑ i : Fin n, max (X i ω - τ ω) 0 * stopIndicator X τ i ω) := by
    have hdec := thresholdAlg_pointwise_decomposition X hτ_nn
    have heq : (fun ω ↦ ∑ i : Fin n, max (X i ω - τ ω) 0 * stopIndicator X τ i ω) =
        fun ω ↦ thresholdAlg X τ ω -
          Set.indicator {ω' | τ ω' < prophetMax X ω'} τ ω := by
      ext ω
      linarith [hdec ω]
    rw [heq]
    exact (measurable_thresholdAlg hX_meas hτ_meas).sub
      (hτ_meas.indicator (measurableSet_lt hτ_meas (measurable_prophetMax hX_meas)))
  have h_rhs1_nn : ∀ t : ℝ, 0 ≤ ∑ i : Fin n,
      (∫ x in Set.Ioi t, (1 - marginalCdf P X i x)) *
        (∏ j ∈ Finset.Iio i, marginalCdf P X j t) := fun t ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (integral_nonneg fun x ↦ sub_nonneg.mpr (cdf_le_one (P.map (X i)) x))
      (Finset.prod_nonneg fun j _ ↦ cdf_nonneg (P.map (X j)) t)
  have h_rhs1_meas : Measurable (fun t : ℝ ↦ ∑ i : Fin n,
      (∫ x in Set.Ioi t, (1 - marginalCdf P X i x)) *
        (∏ j ∈ Finset.Iio i, marginalCdf P X j t)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_setIntegral_Ioi_one_sub_cdf P X i).mul
        (Finset.measurable_fun_prod (Finset.Iio i) fun j _ ↦ measurable_cdf (P.map (X j)))
  have h_rhs2_nn : ∀ x : ℝ, 0 ≤ ∑ i : Fin n, (1 - marginalCdf P X i x) *
      (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂μτ) := fun x ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (cdf_le_one (P.map (X i)) x))
      (integral_nonneg fun t ↦ Finset.prod_nonneg fun j _ ↦ cdf_nonneg (P.map (X j)) t)
  have h_rhs2_meas : Measurable (fun x : ℝ ↦ ∑ i : Fin n, (1 - marginalCdf P X i x) *
      (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂μτ)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.sub (measurable_cdf (P.map (X i)))).mul
        (measurable_setIntegral_Icc_prod_cdf P μτ X i)
  refine ⟨?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h_lhs_nn)
        h_lhs_meas.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h_rhs1_nn)
        h_rhs1_meas.aestronglyMeasurable, h_enn1]
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h_rhs1_nn)
        h_rhs1_meas.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h_rhs2_nn)
        h_rhs2_meas.aestronglyMeasurable, h_enn2]

end RandomSurplusFormula

section RandomizedMedian

/-- Stieltjes self-integral lower bound (Footnote 1, Section 4.2): for any probability measure
$\mu$ on $\mathbb{R}$ with $\mu((-\infty, 0)) = 0$ and any $x \ge 0$,
$$\frac{1}{2} F(x)^2 \le \int_{[0, x]} F(t)\,d\mu(t),$$
holding unconditionally even when $F = \mathrm{cdf}(\mu)$ has jumps. -/
theorem integral_cdf_self_ge_half_sq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {x : ℝ} (hx : 0 ≤ x) :
    (1 / 2) * (cdf μ x) ^ 2 ≤ ∫ t in Set.Icc 0 x, cdf μ t ∂μ := by
  let S : Set (ℝ × ℝ) := Set.Icc 0 x ×ˢ Set.Icc 0 x
  let A : Set (ℝ × ℝ) := {p ∈ S | p.1 ≤ p.2}
  let B : Set (ℝ × ℝ) := {p ∈ S | p.2 ≤ p.1}
  have hA_meas : MeasurableSet A :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_le measurable_fst measurable_snd)
  have hB_meas : MeasurableSet B :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hAB_union : S ⊆ A ∪ B := by
    rintro ⟨s, t⟩ hp
    rcases le_total s t with hst | hts
    · exact Or.inl ⟨hp, hst⟩
    · exact Or.inr ⟨hp, hts⟩
  have hB_swap : B = Prod.swap ⁻¹' A := by
    ext ⟨s, t⟩
    simp [A, B, S, and_left_comm, and_comm]
  have hμA_eq_B : (μ.prod μ) B = (μ.prod μ) A := by
    rw [hB_swap, ← Measure.map_apply measurable_swap hA_meas, Measure.prod_swap]
  have hμB : (μ.prod μ) B = ∫⁻ t in Set.Icc 0 x, ENNReal.ofReal (cdf μ t) ∂μ := by
    rw [Measure.prod_apply hB_meas, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Icc 0 x
    · rw [Set.indicator_of_mem ht]
      have hsec : Prod.mk t ⁻¹' B = Set.Icc 0 t := by
        ext s
        simp only [Set.mem_preimage, B, S, Set.mem_prod, Set.mem_Icc]
        exact ⟨fun h ↦ ⟨h.1.2.1, h.2⟩, fun h ↦ ⟨⟨ht, ⟨h.1, le_trans h.2 ht.2⟩⟩, h.2⟩⟩
      have hIcc_eq_Iic : μ (Set.Icc 0 t) = μ (Set.Iic t) := by
        have hunion : Set.Iic t = Set.Icc 0 t ∪ Set.Iio 0 := by
          ext s
          simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc, Set.mem_Iio]
          exact ⟨fun hs ↦ (lt_or_ge s 0).symm.imp (fun h0 ↦ ⟨h0, hs⟩) id,
            fun h ↦ h.elim And.right fun h0 ↦ le_trans (le_of_lt h0) ht.1⟩
        rw [hunion]
        exact le_antisymm (measure_mono Set.subset_union_left)
          ((measure_union_le _ _).trans (by simp [hμ0]))
      rw [hsec, hIcc_eq_Iic, ofReal_cdf]
    · rw [Set.indicator_of_notMem ht]
      have hemp : Prod.mk t ⁻¹' B = ∅ := by
        ext s
        simp only [Set.mem_preimage, B, S, Set.mem_prod, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ ht h.1.1
      rw [hemp, measure_empty]
  have hIcc_x : μ (Set.Icc 0 x) = ENNReal.ofReal (cdf μ x) := by
    have hIcc_eq_Iic : μ (Set.Icc 0 x) = μ (Set.Iic x) := by
      have hunion : Set.Iic x = Set.Icc 0 x ∪ Set.Iio 0 := by
        ext s
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc, Set.mem_Iio]
        exact ⟨fun hs ↦ (lt_or_ge s 0).symm.imp (fun h0 ↦ ⟨h0, hs⟩) id,
          fun h ↦ h.elim And.right fun h0 ↦ le_trans (le_of_lt h0) hx⟩
      rw [hunion]
      exact le_antisymm (measure_mono Set.subset_union_left)
        ((measure_union_le _ _).trans (by simp [hμ0]))
    rw [hIcc_eq_Iic, ofReal_cdf]
  have h_enn_le : ENNReal.ofReal ((cdf μ x) ^ 2) ≤
      2 * ∫⁻ t in Set.Icc 0 x, ENNReal.ofReal (cdf μ t) ∂μ := by
    calc ENNReal.ofReal ((cdf μ x) ^ 2)
        = ENNReal.ofReal (cdf μ x) * ENNReal.ofReal (cdf μ x) := by
          rw [sq, ENNReal.ofReal_mul (cdf_nonneg μ x)]
      _ = (μ.prod μ) S := by
          rw [Measure.prod_prod, hIcc_x]
      _ ≤ (μ.prod μ) (A ∪ B) := measure_mono hAB_union
      _ ≤ (μ.prod μ) A + (μ.prod μ) B := measure_union_le A B
      _ = 2 * ∫⁻ t in Set.Icc 0 x, ENNReal.ofReal (cdf μ t) ∂μ := by
          rw [← hμA_eq_B, hμB, two_mul]
  have hint_cdf : IntegrableOn (fun t ↦ cdf μ t) (Set.Icc 0 x) μ :=
    integrableOn_of_measurable_bounded μ measurableSet_Icc (measure_ne_top μ _) (measurable_cdf μ)
      fun t _ ↦ by
        rw [Real.norm_of_nonneg (cdf_nonneg μ t)]
        exact cdf_le_one μ t
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun t ↦ cdf_nonneg μ t)
    hint_cdf.aestronglyMeasurable]
  have h_real := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hint_cdf.lintegral_lt_top.ne) h_enn_le
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h_real
  linarith

/-- Exact Stieltjes self-integral identity $\int_{[0, x]} F(t)\,d\mu(t) = \frac{1}{2} F(x)^2$
when $\mu$ has no atoms. -/
theorem integral_cdf_self_eq_half_sq_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ0 : μ (Set.Iio 0) = 0) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in Set.Icc 0 x, cdf μ t ∂μ) = (1 / 2) * (cdf μ x) ^ 2 := by
  let S : Set (ℝ × ℝ) := Set.Icc 0 x ×ˢ Set.Icc 0 x
  let A : Set (ℝ × ℝ) := {p ∈ S | p.1 ≤ p.2}
  let B : Set (ℝ × ℝ) := {p ∈ S | p.2 ≤ p.1}
  let D : Set (ℝ × ℝ) := {p ∈ S | p.1 = p.2}
  have hA_meas : MeasurableSet A :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_le measurable_fst measurable_snd)
  have hB_meas : MeasurableSet B :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hD_meas : MeasurableSet D :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_eq_fun measurable_fst measurable_snd)
  have hAB_eq : A ∪ B = S := by
    ext ⟨s, t⟩
    simp only [A, B, S, Set.mem_union, Set.mem_sep_iff]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hp ↦ (le_total s t).imp (And.intro hp) (And.intro hp)⟩
  have hAB_inter : A ∩ B = D := by
    ext ⟨s, t⟩
    simp only [A, B, D, Set.mem_inter_iff, Set.mem_sep_iff]
    exact ⟨fun h ↦ ⟨h.1.1, le_antisymm h.1.2 h.2.2⟩,
      fun h ↦ ⟨⟨h.1, le_of_eq h.2⟩, ⟨h.1, ge_of_eq h.2⟩⟩⟩
  have hD_null : (μ.prod μ) D = 0 := by
    rw [Measure.prod_apply hD_meas]
    have hzero : (fun t ↦ μ (Prod.mk t ⁻¹' D)) = fun _ ↦ (0 : ENNReal) := by
      ext t
      have hsub : Prod.mk t ⁻¹' D ⊆ {t} := by
        rintro s ⟨_, hst⟩
        exact hst.symm
      exact measure_mono_null hsub (measure_singleton t)
    rw [hzero, lintegral_zero]
  have hB_swap : B = Prod.swap ⁻¹' A := by
    ext ⟨s, t⟩
    simp [A, B, S, and_left_comm, and_comm]
  have hμA_eq_B : (μ.prod μ) B = (μ.prod μ) A := by
    rw [hB_swap, ← Measure.map_apply measurable_swap hA_meas, Measure.prod_swap]
  have hμB : (μ.prod μ) B = ∫⁻ t in Set.Icc 0 x, ENNReal.ofReal (cdf μ t) ∂μ := by
    rw [Measure.prod_apply hB_meas, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Icc 0 x
    · rw [Set.indicator_of_mem ht]
      have hsec : Prod.mk t ⁻¹' B = Set.Icc 0 t := by
        ext s
        simp only [Set.mem_preimage, B, S, Set.mem_prod, Set.mem_Icc]
        exact ⟨fun h ↦ ⟨h.1.2.1, h.2⟩, fun h ↦ ⟨⟨ht, ⟨h.1, le_trans h.2 ht.2⟩⟩, h.2⟩⟩
      have hIcc_eq_Iic : μ (Set.Icc 0 t) = μ (Set.Iic t) := by
        have hunion : Set.Iic t = Set.Icc 0 t ∪ Set.Iio 0 := by
          ext s
          simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc, Set.mem_Iio]
          exact ⟨fun hs ↦ (lt_or_ge s 0).symm.imp (fun h0 ↦ ⟨h0, hs⟩) id,
            fun h ↦ h.elim And.right fun h0 ↦ le_trans (le_of_lt h0) ht.1⟩
        rw [hunion]
        exact le_antisymm (measure_mono Set.subset_union_left)
          ((measure_union_le _ _).trans (by simp [hμ0]))
      rw [hsec, hIcc_eq_Iic, ofReal_cdf]
    · rw [Set.indicator_of_notMem ht]
      have hemp : Prod.mk t ⁻¹' B = ∅ := by
        ext s
        simp only [Set.mem_preimage, B, S, Set.mem_prod, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ ht h.1.1
      rw [hemp, measure_empty]
  have hIcc_x : μ (Set.Icc 0 x) = ENNReal.ofReal (cdf μ x) := by
    have hIcc_eq_Iic : μ (Set.Icc 0 x) = μ (Set.Iic x) := by
      have hunion : Set.Iic x = Set.Icc 0 x ∪ Set.Iio 0 := by
        ext s
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc, Set.mem_Iio]
        exact ⟨fun hs ↦ (lt_or_ge s 0).symm.imp (fun h0 ↦ ⟨h0, hs⟩) id,
          fun h ↦ h.elim And.right fun h0 ↦ le_trans (le_of_lt h0) hx⟩
      rw [hunion]
      exact le_antisymm (measure_mono Set.subset_union_left)
        ((measure_union_le _ _).trans (by simp [hμ0]))
    rw [hIcc_eq_Iic, ofReal_cdf]
  have h_enn : ENNReal.ofReal ((cdf μ x) ^ 2) =
      2 * ∫⁻ t in Set.Icc 0 x, ENNReal.ofReal (cdf μ t) ∂μ := by
    have hadd := measure_union_add_inter (μ := μ.prod μ) A hB_meas
    rw [hAB_eq, hAB_inter, hD_null, add_zero, ← hμA_eq_B, hμB, ← two_mul,
      Measure.prod_prod, hIcc_x, ← ENNReal.ofReal_mul (cdf_nonneg μ x), ← sq] at hadd
    exact hadd
  have hint_cdf : IntegrableOn (fun t ↦ cdf μ t) (Set.Icc 0 x) μ :=
    integrableOn_of_measurable_bounded μ measurableSet_Icc (measure_ne_top μ _) (measurable_cdf μ)
      fun t _ ↦ by
        rw [Real.norm_of_nonneg (cdf_nonneg μ t)]
        exact cdf_le_one μ t
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun t ↦ cdf_nonneg μ t)
    hint_cdf.aestronglyMeasurable]
  have h_real := congrArg ENNReal.toReal h_enn
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h_real
  linarith

/-- Telescoping sum identity (Section 4.2):
$$\sum_{i=1}^n (1 - F_i(x)) \prod_{j < i} F_j(x) = 1 - F(x).$$ -/
theorem telescoping_prod_cdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (x : ℝ) :
    (∑ i : Fin n, (1 - marginalCdf P X i x) * ∏ j ∈ Finset.Iio i, marginalCdf P X j x) =
      1 - jointProdCdf P X x := by
  rw [jointProdCdf_def]
  dsimp only
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have h0 : Finset.Iio (0 : Fin (m + 1)) = ∅ := by
      ext j
      simp
    rw [h0, Finset.prod_empty, mul_one]
    have hsucc : ∀ k : Fin m,
        (∏ j ∈ Finset.Iio k.succ, marginalCdf P X j x) =
          marginalCdf P X 0 x * ∏ j ∈ Finset.Iio k, marginalCdf P (fun r ↦ X r.succ) j x := by
      intro k
      have hset : Finset.Iio k.succ =
          insert 0 ((Finset.Iio k).image Fin.succ) := by
        ext j
        cases j using Fin.cases with
        | zero => simp
        | succ r => simp [Fin.succ_lt_succ_iff]
      rw [hset, Finset.prod_insert (by simp),
        Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
      rfl
    simp_rw [hsucc]
    have hfactor : (∑ k : Fin m, (1 - marginalCdf P X k.succ x) *
          (marginalCdf P X 0 x * ∏ j ∈ Finset.Iio k, marginalCdf P (fun r ↦ X r.succ) j x)) =
        marginalCdf P X 0 x * ∑ k : Fin m, (1 - marginalCdf P (fun r ↦ X r.succ) k x) *
          ∏ j ∈ Finset.Iio k, marginalCdf P (fun r ↦ X r.succ) j x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [marginalCdf_def]
      ring
    rw [hfactor, ih (fun r ↦ X r.succ)]
    simp_rw [marginalCdf_def]
    ring

/-- `ENNReal` lower-integral form of `integral_pos_sub_iid_eq`. -/
private lemma lintegral_pos_sub_iid_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) {τ : Ω → ℝ} (hτ_meas : Measurable τ)
    (hτ_nn : ∀ ω, 0 ≤ τ ω) (hτ_id : IdentDistrib τ (prophetMax X) P P)
    (hτ_indep : IndepFun τ (prophetMax X) P) :
    (∫⁻ ω, ENNReal.ofReal (max (prophetMax X ω - τ ω) 0) ∂P) =
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (jointProdCdf P X x * (1 - jointProdCdf P X x)) := by
  let M := prophetMax X
  have hM_meas : Measurable M := measurable_prophetMax hX_meas
  have : IsProbabilityMeasure (P.map τ) :=
    ⟨by rw [Measure.map_apply hτ_meas MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
  have hpt : ∀ ω, ENNReal.ofReal (max (M ω - τ ω) 0) =
      ∫⁻ x in Set.Ioi 0, Set.indicator {p : ℝ × ℝ | p.1 < x ∧ x < p.2}
        (fun _ ↦ (1 : ENNReal)) (τ ω, M ω) := by
    intro ω
    by_cases hle : M ω ≤ τ ω
    · rw [max_eq_right (sub_nonpos.mpr hle), ENNReal.ofReal_zero]
      symm
      refine (lintegral_eq_zero_iff (measurable_const.indicator
        ((measurableSet_lt measurable_const measurable_id).inter
          (measurableSet_lt measurable_id measurable_const)))).mpr ?_
      refine Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hx : τ ω < x ∧ x < M ω
      · exact absurd (lt_trans hx.1 hx.2) (not_lt_of_ge hle)
      · simp [hx]
    · push Not at hle
      rw [max_eq_left (sub_nonneg.mpr (le_of_lt hle))]
      have hinter : Set.Ioi (0 : ℝ) ∩ {x | τ ω < x ∧ x < M ω} = Set.Ioo (τ ω) (M ω) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_Ioo]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt (hτ_nn ω) h.1, h⟩⟩
      have hmeas_x : MeasurableSet {x : ℝ | τ ω < x ∧ x < M ω} :=
        (measurableSet_lt measurable_const measurable_id).inter
          (measurableSet_lt measurable_id measurable_const)
      have hind_x : (fun x ↦ Set.indicator {p : ℝ × ℝ | p.1 < x ∧ x < p.2}
            (fun _ ↦ (1 : ENNReal)) (τ ω, M ω)) =
          Set.indicator {x : ℝ | τ ω < x ∧ x < M ω} (fun _ ↦ (1 : ENNReal)) := by
        ext x
        simp [Set.indicator]
      rw [hind_x, lintegral_indicator hmeas_x, setLIntegral_const, Measure.restrict_apply hmeas_x,
        Set.inter_comm, hinter, Real.volume_Ioo, ENNReal.ofReal_sub _ (hτ_nn ω), one_mul]
  change (∫⁻ ω, ENNReal.ofReal (max (M ω - τ ω) 0) ∂P) = _
  simp_rw [hpt]
  rw [lintegral_lintegral_swap, ← lintegral_indicator (μ := volume) measurableSet_Ioi]
  conv_rhs => rw [← lintegral_indicator (μ := volume) measurableSet_Ioi]
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_measure_singleton_eq_zero (P.map τ)] with x hx_atom
    by_cases hx0 : x ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hx0, Set.indicator_of_mem hx0]
      have hind_ω : (fun ω ↦ Set.indicator {p : ℝ × ℝ | p.1 < x ∧ x < p.2}
            (fun _ ↦ (1 : ENNReal)) (τ ω, M ω)) =
          Set.indicator ({ω | τ ω < x} ∩ {ω | x < M ω}) (fun _ ↦ (1 : ENNReal)) := by
        ext ω
        simp [Set.indicator]
      simp_rw [hind_ω]
      have hmeas_inter : MeasurableSet ({ω | τ ω < x} ∩ {ω | x < M ω}) :=
        (measurableSet_lt hτ_meas measurable_const).inter
          (measurableSet_lt measurable_const hM_meas)
      rw [lintegral_indicator hmeas_inter, setLIntegral_const]
      have h_indep_meas : P ({ω | τ ω < x} ∩ {ω | x < M ω}) =
          P {ω | τ ω < x} * P {ω | x < M ω} :=
        hτ_indep.meas_inter ⟨Set.Iio x, measurableSet_Iio, rfl⟩
          ⟨Set.Ioi x, measurableSet_Ioi, rfl⟩
      have h_τ_lt : P {ω | τ ω < x} = ENNReal.ofReal (jointProdCdf P X x) := by
        have h_le_eq : P {ω | τ ω ≤ x} = P {ω | τ ω < x} + P {ω | τ ω = x} := by
          have hunion : {ω | τ ω ≤ x} = {ω | τ ω < x} ∪ {ω | τ ω = x} := by
            ext ω
            exact le_iff_lt_or_eq (a := τ ω) (b := x)
          have hdisj : Disjoint {ω | τ ω < x} {ω | τ ω = x} := by
            rw [Set.disjoint_left]
            intro ω hlt heq
            exact ne_of_lt hlt heq
          rw [hunion, measure_union hdisj (hτ_meas (measurableSet_singleton x))]
        have h_eq0 : P {ω | τ ω = x} = 0 := by
          change P (τ ⁻¹' {x}) = 0
          rw [← Measure.map_apply hτ_meas (measurableSet_singleton x)]
          exact hx_atom
        rw [h_eq0, add_zero] at h_le_eq
        rw [← h_le_eq]
        change P (τ ⁻¹' Set.Iic x) = _
        rw [← Measure.map_apply hτ_meas measurableSet_Iic, hτ_id.map_eq,
          ← ofReal_cdf, jointProdCdf_eq_cdf_prophetMax hX_meas hX_indep (le_of_lt hx0)]
      have h_M_gt : P {ω | x < M ω} = ENNReal.ofReal (1 - jointProdCdf P X x) := by
        have hcompl : {ω | x < M ω} = (M ⁻¹' Set.Iic x)ᶜ := by
          ext ω
          simp
        rw [hcompl, prob_compl_eq_one_sub (hM_meas measurableSet_Iic),
          ← Measure.map_apply hM_meas measurableSet_Iic, ← ofReal_cdf,
          jointProdCdf_eq_cdf_prophetMax hX_meas hX_indep (le_of_lt hx0),
          ENNReal.ofReal_sub 1 (cdf_nonneg (P.map M) x), ENNReal.ofReal_one]
      have hF_nn : 0 ≤ jointProdCdf P X x := by
        rw [jointProdCdf_def]
        exact prod_marginalCdf_nonneg P X Finset.univ x
      rw [one_mul, h_indep_meas, h_τ_lt, h_M_gt, ← ENNReal.ofReal_mul hF_nn]
    · simp [hx0]
  · have hmeas_3 : MeasurableSet {q : Ω × ℝ | τ q.1 < q.2 ∧ q.2 < M q.1} :=
      (measurableSet_lt (hτ_meas.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd (hM_meas.comp measurable_fst))
    have heq_3 :
        Function.uncurry (fun ω x ↦ Set.indicator {p : ℝ × ℝ | p.1 < x ∧ x < p.2}
          (fun _ ↦ (1 : ENNReal)) (τ ω, M ω)) =
        Set.indicator {q : Ω × ℝ | τ q.1 < q.2 ∧ q.2 < M q.1} (fun _ ↦ (1 : ENNReal)) := by
      ext q
      simp [Function.uncurry, Set.indicator]
    rw [heq_3]
    exact (measurable_const.indicator hmeas_3).aemeasurable

/-- Tail integral formula for $\mathbb{E}[(\mathsf{M} - \tau)^+]$ when
$\tau \overset{d}{=} \mathsf{M}$ is independent of $\mathsf{M}$:
$$\mathbb{E}[(\mathsf{M} - \tau)^+] = \int_{(0, \infty)} F(x)(1 - F(x))\,dx.$$ -/
theorem integral_pos_sub_iid_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P)
    (hX_indep : iIndepFun X P) {τ : Ω → ℝ} (hτ_meas : Measurable τ)
    (hτ_nn : ∀ ω, 0 ≤ τ ω) (hτ_id : IdentDistrib τ (prophetMax X) P P)
    (hτ_indep : IndepFun τ (prophetMax X) P) :
    ∫ ω, max (prophetMax X ω - τ ω) 0 ∂P =
      ∫ x in Set.Ioi 0, jointProdCdf P X x * (1 - jointProdCdf P X x) := by
  let M := prophetMax X
  have hM_meas : Measurable M := measurable_prophetMax hX_meas
  have hM_nn : ∀ ω, 0 ≤ M ω := prophetMax_nonneg X
  have hM_int : Integrable M P := integrable_prophetMax hX_meas hX_nn hX_int
  have hint_lhs : Integrable (fun ω ↦ max (M ω - τ ω) 0) P := by
    refine Integrable.mono' hM_int
      ((hM_meas.sub hτ_meas).max measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ (0 : ℝ))]
    exact max_le (by linarith [hτ_nn ω]) (hM_nn ω)
  have h_enn := lintegral_pos_sub_iid_eq hX_meas hX_indep hτ_meas hτ_nn hτ_id hτ_indep
  have hnn_r : ∀ x, 0 ≤ jointProdCdf P X x * (1 - jointProdCdf P X x) := fun x ↦ by
    rw [jointProdCdf_def]
    exact mul_nonneg (prod_marginalCdf_nonneg P X Finset.univ x)
      (sub_nonneg.mpr (prod_marginalCdf_le_one P X Finset.univ x))
  have hint_rhs : IntegrableOn (fun x ↦ jointProdCdf P X x * (1 - jointProdCdf P X x))
      (Set.Ioi 0) volume := by
    have hmeas_r : Measurable (fun x ↦ jointProdCdf P X x * (1 - jointProdCdf P X x)) :=
      (Finset.measurable_fun_prod Finset.univ fun j _ ↦ measurable_cdf (P.map (X j))).mul
        (measurable_const.sub (Finset.measurable_fun_prod Finset.univ fun j _ ↦
          measurable_cdf (P.map (X j))))
    refine ⟨hmeas_r.aestronglyMeasurable, ?_⟩
    have heq_norm : ∀ x, (‖jointProdCdf P X x * (1 - jointProdCdf P X x)‖ₑ : ENNReal) =
        ENNReal.ofReal (jointProdCdf P X x * (1 - jointProdCdf P X x)) := fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn_r x)]
    refine (setLIntegral_mono' measurableSet_Ioi fun x _ ↦ le_of_eq (heq_norm x)).trans_lt ?_
    rw [← h_enn]
    exact hint_lhs.lintegral_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω ↦ le_max_right _ (0 : ℝ)) hint_lhs.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn_r)
      hint_rhs.aestronglyMeasurable, h_enn]

/-- Averaged surplus bound (`eq:random-surplus-bound`, Section 4.2): when
$\tau \overset{d}{=} \mathsf{M}$ is independent of $(X_1, \dots, X_n)$,
$$\mathbb{E}\left[\sum_{i=1}^n (X_i - \tau)^+ I_i\right]
  \ge \frac{1}{2}\mathbb{E}[(\mathsf{M} - \tau)^+].$$ -/
theorem random_median_surplus_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P)
    (hX_indep : iIndepFun X P) {τ : Ω → ℝ} (hτ_meas : Measurable τ)
    (hτ_nn : ∀ ω, 0 ≤ τ ω) (hτ_id : IdentDistrib τ (prophetMax X) P P)
    (hτ_indep : IndepFun τ (fun ω (i : Fin n) ↦ X i ω) P) :
    (1 / 2) * (∫ ω, max (prophetMax X ω - τ ω) 0 ∂P) ≤
      ∫ ω, ∑ i : Fin n, max (X i ω - τ ω) 0 * stopIndicator X τ i ω ∂P := by
  let M := prophetMax X
  have hM_meas : Measurable M := measurable_prophetMax hX_meas
  have hτM_indep : IndepFun τ M P := by
    have hcomp : M = (fun v : Fin n → ℝ ↦ Finset.fold max 0 (fun i ↦ v i) Finset.univ) ∘
        (fun ω (i : Fin n) ↦ X i ω) := rfl
    rw [hcomp]
    refine hτ_indep.comp measurable_id ?_
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.fold_insert ha]
      exact (measurable_pi_apply a).max ih
  have : IsProbabilityMeasure (P.map τ) :=
    ⟨by rw [Measure.map_apply hτ_meas MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
  have hμτ0 : (P.map τ) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hτ_meas measurableSet_Iio]
    have hemp : τ ⁻¹' Set.Iio 0 = ∅ := by
      ext ω
      simp [not_lt.mpr (hτ_nn ω)]
    rw [hemp]
    simp
  have h_key_bound : ∀ (i : Fin n) {x : ℝ}, 0 ≤ x →
      (1 / 2) * jointProdCdf P X x * (∏ j ∈ Finset.Iio i, marginalCdf P X j x) ≤
        ∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ) := by
    intro i x hx
    let A : ℝ := ∏ l ∈ Finset.univ \ Finset.Iio i, marginalCdf P X l x
    have hA_nn : 0 ≤ A := Finset.prod_nonneg fun l _ ↦ cdf_nonneg (P.map (X l)) x
    have hF_split : ∀ y : ℝ, jointProdCdf P X y =
        (∏ j ∈ Finset.Iio i, marginalCdf P X j y) *
          (∏ l ∈ Finset.univ \ Finset.Iio i, marginalCdf P X l y) := fun y ↦ by
      rw [jointProdCdf_def]
      dsimp only
      rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.Iio i)), mul_comm]
    have h_int_F_le : (∫ t in Set.Icc 0 x, jointProdCdf P X t ∂(P.map τ)) ≤
        (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ)) * A := by
      rw [← integral_mul_const]
      refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun t ht ↦ ?_
      · exact integrableOn_of_measurable_bounded (P.map τ) measurableSet_Icc (measure_ne_top _ _)
          (Finset.measurable_fun_prod (Finset.univ : Finset (Fin n)) fun j _ ↦
            measurable_cdf (P.map (X j)))
          fun s _ ↦ by
            rw [jointProdCdf_def, Real.norm_of_nonneg (prod_marginalCdf_nonneg P X Finset.univ s)]
            exact prod_marginalCdf_le_one P X Finset.univ s
      · exact integrableOn_of_measurable_bounded (P.map τ) measurableSet_Icc (measure_ne_top _ _)
          ((Finset.measurable_fun_prod (Finset.Iio i) fun j _ ↦
            measurable_cdf (P.map (X j))).mul measurable_const)
          fun s _ ↦ by
            rw [Real.norm_of_nonneg
              (mul_nonneg (prod_marginalCdf_nonneg P X (Finset.Iio i) s) hA_nn)]
            exact mul_le_of_le_one_left hA_nn (prod_marginalCdf_le_one P X (Finset.Iio i) s)
      · rw [hF_split t]
        exact mul_le_mul_of_nonneg_left
          (prod_marginalCdf_mono P X (Finset.univ \ Finset.Iio i) ht.2)
          (prod_marginalCdf_nonneg P X (Finset.Iio i) t)
    have h_self : (1 / 2) * (jointProdCdf P X x) ^ 2 ≤
        ∫ t in Set.Icc 0 x, jointProdCdf P X t ∂(P.map τ) := by
      have hself := integral_cdf_self_ge_half_sq (P.map τ) hμτ0 hx
      have hcdf_eq : ∀ y ≥ 0, cdf (P.map τ) y = jointProdCdf P X y := fun y hy ↦ by
        rw [hτ_id.map_eq, ← jointProdCdf_eq_cdf_prophetMax hX_meas hX_indep hy]
      rw [hcdf_eq x hx] at hself
      exact hself.trans_eq (setIntegral_congr_fun measurableSet_Icc fun t ht ↦ hcdf_eq t ht.1)
    by_cases hA0 : A = 0
    · have hFx0 : jointProdCdf P X x = 0 := by
        rw [hF_split x]
        change (∏ j ∈ Finset.Iio i, marginalCdf P X j x) * A = 0
        rw [hA0, mul_zero]
      rw [hFx0]
      simp only [mul_zero, zero_mul]
      exact integral_nonneg fun t ↦ prod_marginalCdf_nonneg P X (Finset.Iio i) t
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have h_mul : ((1 / 2) * jointProdCdf P X x *
          (∏ j ∈ Finset.Iio i, marginalCdf P X j x)) * A ≤
          (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ)) * A := by
        have heq_lhs : ((1 / 2) * jointProdCdf P X x *
            (∏ j ∈ Finset.Iio i, marginalCdf P X j x)) * A =
            (1 / 2) * (jointProdCdf P X x) ^ 2 := by
          have hFx := hF_split x
          calc ((1 / 2) * jointProdCdf P X x *
                (∏ j ∈ Finset.Iio i, marginalCdf P X j x)) * A
              = (1 / 2) * jointProdCdf P X x *
                  ((∏ j ∈ Finset.Iio i, marginalCdf P X j x) * A) := by ring
            _ = (1 / 2) * jointProdCdf P X x * jointProdCdf P X x := by rw [← hFx]
            _ = (1 / 2) * (jointProdCdf P X x) ^ 2 := by ring
        rw [heq_lhs]
        exact le_trans h_self h_int_F_le
      exact le_of_mul_le_mul_right h_mul hA_pos
  rw [integral_pos_sub_iid_eq hX_meas hX_nn hX_int hX_indep hτ_meas hτ_nn hτ_id hτM_indep,
    (random_threshold_surplus_formula hX_meas hX_nn hX_int hX_indep hτ_meas hτ_nn hτ_indep).1,
    (random_threshold_surplus_formula hX_meas hX_nn hX_int hX_indep hτ_meas hτ_nn hτ_indep).2,
    ← integral_const_mul]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun x hx ↦ ?_
  · have h_prod_meas : Measurable (fun x ↦ jointProdCdf P X x * (1 - jointProdCdf P X x)) :=
      (Finset.measurable_fun_prod (Finset.univ : Finset (Fin n)) fun j _ ↦
        measurable_cdf (P.map (X j))).mul (measurable_const.sub
          (Finset.measurable_fun_prod (Finset.univ : Finset (Fin n)) fun j _ ↦
            measurable_cdf (P.map (X j))))
    have hmeas_r : Measurable (fun x ↦
        (1 / 2 : ℝ) * (jointProdCdf P X x * (1 - jointProdCdf P X x))) :=
      measurable_const.mul h_prod_meas
    refine ⟨hmeas_r.aestronglyMeasurable, ?_⟩
    have hnn_r : ∀ x, 0 ≤ jointProdCdf P X x * (1 - jointProdCdf P X x) := fun x ↦ by
      rw [jointProdCdf_def]
      exact mul_nonneg (prod_marginalCdf_nonneg P X Finset.univ x)
        (sub_nonneg.mpr (prod_marginalCdf_le_one P X Finset.univ x))
    have hint_lhs : Integrable (fun ω ↦ max (M ω - τ ω) (0 : ℝ)) P := by
      refine Integrable.mono' (integrable_prophetMax hX_meas hX_nn hX_int)
        ((hM_meas.sub hτ_meas).max measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [hτ_nn ω]) (prophetMax_nonneg X ω)
    have h_fin : (∫⁻ x in Set.Ioi 0,
          ENNReal.ofReal (jointProdCdf P X x * (1 - jointProdCdf P X x))) < ⊤ := by
      rw [← lintegral_pos_sub_iid_eq hX_meas hX_indep hτ_meas hτ_nn hτ_id hτM_indep]
      exact hint_lhs.lintegral_lt_top
    have heq_norm : ∀ x,
        (‖(1 / 2 : ℝ) * (jointProdCdf P X x * (1 - jointProdCdf P X x))‖ₑ : ENNReal) =
        ENNReal.ofReal (1 / 2 : ℝ) *
          ENNReal.ofReal (jointProdCdf P X x * (1 - jointProdCdf P X x)) :=
      fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (by norm_num) (hnn_r x)),
          ENNReal.ofReal_mul (by norm_num)]
    calc (∫⁻ x in Set.Ioi 0,
            ‖(1 / 2 : ℝ) * (jointProdCdf P X x * (1 - jointProdCdf P X x))‖ₑ ∂volume)
        ≤ ∫⁻ x in Set.Ioi 0,
            ENNReal.ofReal (1 / 2 : ℝ) *
              ENNReal.ofReal (jointProdCdf P X x * (1 - jointProdCdf P X x)) ∂volume :=
          setLIntegral_mono' measurableSet_Ioi fun x _ ↦ le_of_eq (heq_norm x)
      _ = ENNReal.ofReal (1 / 2 : ℝ) *
            ∫⁻ x in Set.Ioi 0,
              ENNReal.ofReal (jointProdCdf P X x * (1 - jointProdCdf P X x)) ∂volume :=
          lintegral_const_mul _ h_prod_meas.ennreal_ofReal
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_fin
  · have h_meas2 : Measurable (fun x : ℝ ↦ ∑ i : Fin n, (1 - marginalCdf P X i x) *
        (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ))) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_const.sub (measurable_cdf (P.map (X i)))).mul
          (measurable_setIntegral_Icc_prod_cdf P (P.map τ) X i)
    refine ⟨h_meas2.aestronglyMeasurable, ?_⟩
    have hnn2 : ∀ x, 0 ≤ ∑ i : Fin n, (1 - marginalCdf P X i x) *
        (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ)) := fun x ↦
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (cdf_le_one (P.map (X i)) x))
        (integral_nonneg fun t ↦ Finset.prod_nonneg fun j _ ↦ cdf_nonneg (P.map (X j)) t)
    have heq_norm : ∀ x, (‖∑ i : Fin n, (1 - marginalCdf P X i x) *
          (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ))‖ₑ : ENNReal) =
        ENNReal.ofReal (∑ i : Fin n, (1 - marginalCdf P X i x) *
          (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ))) := fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn2 x)]
    refine (setLIntegral_mono' measurableSet_Ioi fun x _ ↦ le_of_eq (heq_norm x)).trans_lt ?_
    have ⟨h_enn1, h_enn2⟩ :=
      lintegral_random_threshold_surplus hX_meas hX_nn hX_int hX_indep hτ_meas hτ_nn hτ_indep
    rw [← h_enn2, ← h_enn1]
    have hint_s : Integrable (fun ω ↦
        ∑ i : Fin n, max (X i ω - τ ω) 0 * stopIndicator X τ i ω) P := by
      refine Integrable.mono' (integrable_prophetMax hX_meas hX_nn hX_int)
        (by
          have hdec := thresholdAlg_pointwise_decomposition X hτ_nn
          have heq : (fun ω ↦ ∑ i : Fin n, max (X i ω - τ ω) 0 * stopIndicator X τ i ω) =
              fun ω ↦ thresholdAlg X τ ω -
                Set.indicator {ω' | τ ω' < prophetMax X ω'} τ ω := by
            ext ω
            linarith [hdec ω]
          rw [heq]
          exact ((measurable_thresholdAlg hX_meas hτ_meas).sub
            (hτ_meas.indicator (measurableSet_lt hτ_meas hM_meas))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hnn_s : 0 ≤ ∑ i : Fin n, max (X i ω - τ ω) 0 * stopIndicator X τ i ω :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_max_right _ _)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      rw [Real.norm_of_nonneg hnn_s]
      have hdec := thresholdAlg_pointwise_decomposition X hτ_nn ω
      have hleM := thresholdAlg_le_prophetMax (X := X) hτ_nn ω
      have hfirst_nn : 0 ≤ Set.indicator {ω' | τ ω' < prophetMax X ω'} τ ω :=
        Set.indicator_nonneg (fun ω' _ ↦ hτ_nn ω') ω
      linarith
    exact hint_s.lintegral_lt_top
  · calc (1 / 2) * (jointProdCdf P X x * (1 - jointProdCdf P X x))
        = (1 / 2) * jointProdCdf P X x *
            (∑ i : Fin n, (1 - marginalCdf P X i x) *
              ∏ j ∈ Finset.Iio i, marginalCdf P X j x) := by
          rw [telescoping_prod_cdf]
          ring
      _ = ∑ i : Fin n, (1 - marginalCdf P X i x) *
            ((1 / 2) * jointProdCdf P X x * ∏ j ∈ Finset.Iio i, marginalCdf P X j x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : Fin n, (1 - marginalCdf P X i x) *
            (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (h_key_bound i (le_of_lt hx))
            (sub_nonneg.mpr (cdf_le_one (P.map (X i)) x))

/-- Randomized median threshold guarantee (Section 4.2): if $\tau \overset{d}{=} \mathsf{M}$
is independent of $(X_1, \dots, X_n)$ and ties occur with probability zero
($\mathbb{P}(\mathsf{M} = \tau) = 0$), then
$$\mathbb{E}[\mathsf{ALG}(\tau)] \ge \frac{1}{2}\mathbb{E}[\mathsf{M}].$$ -/
theorem random_median_threshold_prophet_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P)
    (hX_indep : iIndepFun X P) {τ : Ω → ℝ} (hτ_meas : Measurable τ)
    (hτ_nn : ∀ ω, 0 ≤ τ ω) (hτ_id : IdentDistrib τ (prophetMax X) P P)
    (hτ_indep : IndepFun τ (fun ω (i : Fin n) ↦ X i ω) P)
    (h_noties : P {ω | prophetMax X ω = τ ω} = 0) :
    (1 / 2) * (∫ ω, prophetMax X ω ∂P) ≤ ∫ ω, thresholdAlg X τ ω ∂P := by
  let M := prophetMax X
  have hM_meas : Measurable M := measurable_prophetMax hX_meas
  have hM_int : Integrable M P := integrable_prophetMax hX_meas hX_nn hX_int
  have hτ_int : Integrable τ P := hτ_id.integrable_iff.mpr hM_int
  have hτM_indep : IndepFun τ M P := by
    have hcomp : M = (fun v : Fin n → ℝ ↦ Finset.fold max 0 (fun i ↦ v i) Finset.univ) ∘
        (fun ω (i : Fin n) ↦ X i ω) := rfl
    rw [hcomp]
    refine hτ_indep.comp measurable_id ?_
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.fold_insert ha]
      exact (measurable_pi_apply a).max ih
  have h_decomp := integral_thresholdAlg_decomposition hX_meas hX_nn hX_int hτ_meas hτ_nn
  have h_surplus :=
    random_median_surplus_bound hX_meas hX_nn hX_int hX_indep hτ_meas hτ_nn hτ_id hτ_indep
  have h_exch : (∫ ω, Set.indicator {ω' | τ ω' < M ω'} (fun ω' ↦ M ω' + τ ω') ω ∂P) =
      ∫ ω, M ω ∂P := by
    have h_swap_id : IdentDistrib (fun ω ↦ (τ ω, M ω)) (fun ω ↦ (M ω, τ ω)) P P := by
      refine ⟨(hτ_meas.prodMk hM_meas).aemeasurable, (hM_meas.prodMk hτ_meas).aemeasurable, ?_⟩
      rw [(indepFun_iff_map_prod_eq_prod_map_map hτ_meas.aemeasurable hM_meas.aemeasurable).mp
            hτM_indep,
        (indepFun_iff_map_prod_eq_prod_map_map hM_meas.aemeasurable hτ_meas.aemeasurable).mp
            hτM_indep.symm,
        hτ_id.map_eq]
    have h_eq_swap : (∫ ω, Set.indicator {ω' | τ ω' < M ω'} (fun ω' ↦ M ω' + τ ω') ω ∂P) =
        ∫ ω, Set.indicator {ω' | M ω' < τ ω'} (fun ω' ↦ M ω' + τ ω') ω ∂P := by
      have h1 : (fun ω ↦ Set.indicator {ω' | τ ω' < M ω'} (fun ω' ↦ M ω' + τ ω') ω) =
          (fun p : ℝ × ℝ ↦ Set.indicator {q : ℝ × ℝ | q.1 < q.2} (fun q ↦ q.2 + q.1) p) ∘
            (fun ω ↦ (τ ω, M ω)) := by
        ext ω
        simp [Set.indicator]
      have h2 : (fun ω ↦ Set.indicator {ω' | M ω' < τ ω'} (fun ω' ↦ M ω' + τ ω') ω) =
          (fun p : ℝ × ℝ ↦ Set.indicator {q : ℝ × ℝ | q.1 < q.2} (fun q ↦ q.2 + q.1) p) ∘
            (fun ω ↦ (M ω, τ ω)) := by
        ext ω
        simp [Set.indicator, add_comm]
      rw [h1, h2]
      refine (h_swap_id.comp ?_).integral_eq
      exact (measurable_snd.add measurable_fst).indicator
        (measurableSet_lt measurable_fst measurable_snd)
    have h_ae_ne : ∀ᵐ ω ∂P, τ ω ≠ M ω := by
      rw [ae_iff]
      simpa [eq_comm] using h_noties
    have h_ae_sum : (fun ω ↦ Set.indicator {ω' | τ ω' < M ω'} (fun ω' ↦ M ω' + τ ω') ω +
        Set.indicator {ω' | M ω' < τ ω'} (fun ω' ↦ M ω' + τ ω') ω) =ᵐ[P] fun ω ↦ M ω + τ ω := by
      filter_upwards [h_ae_ne] with ω hne
      rcases lt_trichotomy (τ ω) (M ω) with hlt | heq | hgt
      · simp [Set.indicator, hlt, not_lt_of_gt hlt]
      · exact absurd heq hne
      · simp [Set.indicator, hgt, not_lt_of_gt hgt]
    have hint_a : Integrable (fun ω ↦
        Set.indicator {ω' | τ ω' < M ω'} (fun ω' ↦ M ω' + τ ω') ω) P :=
      (hM_int.add hτ_int).indicator (measurableSet_lt hτ_meas hM_meas)
    have hint_b : Integrable (fun ω ↦
        Set.indicator {ω' | M ω' < τ ω'} (fun ω' ↦ M ω' + τ ω') ω) P :=
      (hM_int.add hτ_int).indicator (measurableSet_lt hM_meas hτ_meas)
    have h_sum_int : (∫ ω, Set.indicator {ω' | τ ω' < M ω'} (fun ω' ↦ M ω' + τ ω') ω ∂P) +
        (∫ ω, Set.indicator {ω' | M ω' < τ ω'} (fun ω' ↦ M ω' + τ ω') ω ∂P) =
        (∫ ω, M ω ∂P) + (∫ ω, τ ω ∂P) := by
      rw [← integral_add hint_a hint_b, integral_congr_ae h_ae_sum, integral_add hM_int hτ_int]
    rw [← h_eq_swap, hτ_id.integral_eq] at h_sum_int
    linarith
  have h_combine : (∫ ω, Set.indicator {ω' | τ ω' < prophetMax X ω'} τ ω ∂P) +
      (1 / 2) * (∫ ω, max (prophetMax X ω - τ ω) 0 ∂P) =
      (1 / 2) * ∫ ω, Set.indicator {ω' | τ ω' < M ω'} (fun ω' ↦ M ω' + τ ω') ω ∂P := by
    have hint_t : Integrable (fun ω ↦ Set.indicator {ω' | τ ω' < M ω'} τ ω) P :=
      hτ_int.indicator (measurableSet_lt hτ_meas hM_meas)
    have hint_m : Integrable (fun ω ↦ max (M ω - τ ω) 0) P :=
      (hM_int.sub hτ_int).sup (integrable_zero _ _ _)
    change (∫ ω, Set.indicator {ω' | τ ω' < M ω'} τ ω ∂P) +
        (1 / 2) * (∫ ω, max (M ω - τ ω) 0 ∂P) =
      (1 / 2) * ∫ ω, Set.indicator {ω' | τ ω' < M ω'} (fun ω' ↦ M ω' + τ ω') ω ∂P
    rw [← integral_const_mul, ← integral_add hint_t (hint_m.const_mul (1 / 2)),
      ← integral_const_mul]
    congr 1
    ext ω
    by_cases h : τ ω < M ω
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h,
        max_eq_left (sub_nonneg.mpr (le_of_lt h))]
      ring
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h,
        max_eq_right (sub_nonpos.mpr (not_lt.mp h))]
      ring
  linarith

end RandomizedMedian

end Papers.arxiv_2605_19871
