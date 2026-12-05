module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang,
"A Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem",
arXiv:2608.30579 (v1), https://arxiv.org/abs/2608.30579.
Original paper copyright (c) 2026 Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See Papers/arxiv-2608.30579/README.md.
-/

public import Papers.arxiv_2608_30579.EntropyInequalities
public import Papers.arxiv_2608_30579.FisherContinuity

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Continuity of Variance, Differential Entropy, and Scaled Convolution on Weighted $L^1$

Continuity of the second-moment functional `varOfWeightedL1`, the differential-entropy functional
`diffEntropyOfWeightedL1`, and the scaled-convolution differential-entropy functional on the
compact smoothed tail class $\overline{\mathcal{I}_{a,l}} \subseteq L^1_{1+x^2}$ for
`arXiv:2608.30579v1`.

## Main declarations

- `Papers.«arxiv-2608.30579».varOfWeightedL1`,
  `Papers.«arxiv-2608.30579».dist_varOfWeightedL1_le`,
  `Papers.«arxiv-2608.30579».continuous_varOfWeightedL1`.
- `Papers.«arxiv-2608.30579».diffEntropyOfWeightedL1`,
  `Papers.«arxiv-2608.30579».continuousOn_diffEntropyOfWeightedL1`,
  `Papers.«arxiv-2608.30579».continuousOn_scaledConv_diffEntropyOfWeightedL1`.

## Source correspondence

- `finite_entropy_cclt_arxiv.tex` (`arXiv:2608.30579v1`):
  - Section 3.2 (`\label{prop:conditional-fisher}`), Eqs. (3.11)–(3.15).

## Formalization notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2608_30579

/-! ### Variance, differential entropy, and scaled convolution on `WeightedL1` -/

section WeightedL1Entropy

private lemma measureOfL1_eq_withDensity_of_ae_eq {p : Lp ℝ 1 (volume : Measure ℝ)} {f : ℝ → ℝ}
    (hf : (p : ℝ → ℝ) =ᵐ[volume] f) :
    measureOfL1 p = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  rw [measureOfL1_def]
  exact withDensity_congr_ae (hf.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Second moment `∫ y, y ^ 2 * p y` of an element `p : WeightedL1` (`L^1((1 + y^2) dy)`). -/
@[expose] noncomputable def varOfWeightedL1 (p : WeightedL1) : ℝ :=
  ∫ y, y ^ 2 * p y

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».varOfWeightedL1`. -/
lemma varOfWeightedL1_def (p : WeightedL1) : varOfWeightedL1 p = ∫ y, y ^ 2 * p y := rfl

private lemma integrable_sq_mul_weightedL1 (p : WeightedL1) :
    Integrable (fun y : ℝ ↦ y ^ 2 * p y) volume := by
  have hp_int : Integrable (fun y : ℝ ↦ (1 + y ^ 2) * |p y|) volume := by
    let g : ℝ → ℝ := fun y ↦ ‖(p : ℝ → ℝ) y‖
    have h1 : Integrable g weightedLebesgue := (L1.integrable_coeFn p).norm
    rw [weightedLebesgue_def, integrable_withDensity_iff
      (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (1 + x ^ 2))
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [g, Pi.mul_apply]
    rw [ENNReal.toReal_ofReal (by positivity), Real.norm_eq_abs, mul_comm]
  refine hp_int.mono'
    ((continuous_id.pow 2).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable p).mono_ac volume_absolutelyContinuous_weightedLebesgue))
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg y)]
  nlinarith [abs_nonneg (p y)]

private lemma norm_weightedL1_eq_integral (p : WeightedL1) :
    ‖p‖ = ∫ y, (1 + y ^ 2) * |p y| := by
  rw [L1.norm_eq_integral_norm]
  let g : ℝ → ℝ := fun y ↦ ‖(p : ℝ → ℝ) y‖
  change ∫ y, g y ∂weightedLebesgue = _
  conv_lhs => rw [weightedLebesgue_def]
  rw [integral_withDensity_eq_integral_toReal_smul
      (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (1 + x ^ 2))
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [g]
  rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity), Real.norm_eq_abs]

private lemma norm_weightedL1_sub_eq_integral (p q : WeightedL1) :
    ‖p - q‖ = ∫ y, (1 + y ^ 2) * |p y - q y| := by
  rw [norm_weightedL1_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ae_weightedLebesgue_iff.mp (Lp.coeFn_sub p q)] with y hy
  rw [hy, Pi.sub_apply]

/-- `varOfWeightedL1` is 1-Lipschitz (hence continuous) on `WeightedL1`. -/
theorem dist_varOfWeightedL1_le (p q : WeightedL1) :
    |varOfWeightedL1 p - varOfWeightedL1 q| ≤ ‖p - q‖ := by
  rw [varOfWeightedL1_def, varOfWeightedL1_def,
    ← integral_sub (integrable_sq_mul_weightedL1 p) (integrable_sq_mul_weightedL1 q),
    norm_weightedL1_sub_eq_integral]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((integrable_sq_mul_weightedL1 p).sub (integrable_sq_mul_weightedL1 q)).abs
    (by
      have hpq := integrable_sq_mul_weightedL1 (p - q)
      have hpq1 := (L1.integrable_coeFn (weightedL1ToL1 (p - q))).norm
      have hae1 : (fun y : ℝ ↦ ‖(weightedL1ToL1 (p - q)) y‖) =ᵐ[volume] fun y ↦ |p y - q y| := by
        filter_upwards [coeFn_weightedL1ToL1 (p - q),
          ae_weightedLebesgue_iff.mp (Lp.coeFn_sub p q)] with y h1 h2
        rw [h1, h2, Pi.sub_apply, Real.norm_eq_abs]
      have hae2 : (fun y : ℝ ↦ |y ^ 2 * (p - q) y|) =ᵐ[volume] fun y ↦ y ^ 2 * |p y - q y| := by
        filter_upwards [ae_weightedLebesgue_iff.mp (Lp.coeFn_sub p q)] with y hy
        rw [hy, Pi.sub_apply, abs_mul, abs_of_nonneg (sq_nonneg y)]
      exact ((hpq1.congr hae1).add (hpq.norm.congr hae2)).congr (ae_of_all _ fun y ↦ by
        dsimp only [Pi.add_apply]; ring))
    (fun y ↦ ?_))
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg y)]
  nlinarith [abs_nonneg (p y - q y)]

/-- `varOfWeightedL1` is continuous on `WeightedL1`. -/
theorem continuous_varOfWeightedL1 : Continuous varOfWeightedL1 :=
  continuous_iff_continuousAt.mpr fun p ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun {q} hq ↦ (dist_varOfWeightedL1_le q p).trans_lt (by simpa [dist_eq_norm] using hq)⟩

/-- Real-valued differential entropy `(diffEntropy (measureOfL1 (weightedL1ToL1 p))).toReal`
associated to `p : WeightedL1`. -/
@[expose] noncomputable def diffEntropyOfWeightedL1 (p : WeightedL1) : ℝ :=
  (diffEntropy (measureOfL1 (weightedL1ToL1 p))).toReal

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».diffEntropyOfWeightedL1`. -/
lemma diffEntropyOfWeightedL1_def (p : WeightedL1) :
    diffEntropyOfWeightedL1 p = (diffEntropy (measureOfL1 (weightedL1ToL1 p))).toReal := rfl

private lemma abs_mul_log_sub_mul_log_le {u v C : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hCu : |Real.log u + 1| ≤ C) (hCv : |Real.log v + 1| ≤ C) :
    |u * Real.log u - v * Real.log v| ≤ C * |u - v| := by
  have hC : 0 ≤ C := (abs_nonneg _).trans hCu
  have hderiv : ∀ t ∈ Set.Icc (min u v) (max u v),
      HasDerivWithinAt (fun x : ℝ ↦ x * Real.log x) (Real.log t + 1)
        (Set.Icc (min u v) (max u v)) t := fun t ht ↦ by
    have ht_pos : 0 < t := (lt_min hu hv).trans_le ht.1
    exact (((hasDerivAt_id t).mul (Real.hasDerivAt_log ht_pos.ne')).congr_deriv (by
      simp only [id_eq]; field_simp [ht_pos.ne'])).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (min u v) (max u v), ‖Real.log t + 1‖ ≤ C := fun t ht ↦ by
    have ht_pos : 0 < t := (lt_min hu hv).trans_le ht.1
    rw [Real.norm_eq_abs, abs_le]
    have hlog_ge : Real.log (min u v) ≤ Real.log t :=
      Real.log_le_log (lt_min hu hv) ht.1
    have hlog_le : Real.log t ≤ Real.log (max u v) :=
      Real.log_le_log ht_pos ht.2
    rcases le_total u v with huv | huv
    · rw [min_eq_left huv] at hlog_ge; rw [max_eq_right huv] at hlog_le
      exact ⟨by linarith [(abs_le.mp hCu).1], by linarith [(abs_le.mp hCv).2]⟩
    · rw [min_eq_right huv] at hlog_ge; rw [max_eq_left huv] at hlog_le
      exact ⟨by linarith [(abs_le.mp hCv).1], by linarith [(abs_le.mp hCu).2]⟩
  have hmvt := (convex_Icc (min u v) (max u v)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (Set.right_mem_Icc.mpr (min_le_max)) (Set.left_mem_Icc.mpr (min_le_max))
  simp only [Real.norm_eq_abs] at hmvt
  rcases le_total u v with huv | huv
  · rwa [min_eq_left huv, max_eq_right huv] at hmvt
  · rwa [min_eq_right huv, max_eq_left huv, abs_sub_comm (v * Real.log v),
      abs_sub_comm v u] at hmvt

private lemma exists_secondMoment_bound_smoothedTailClass {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ P₀ : Measure ℝ, IsProbabilityMeasure P₀ → MemLp id 2 P₀ →
      ∫ x, x ∂P₀ = 0 → (∀ R > 0, tailSecondMoment (P₀ ∗ gaussianReal 0 a.toNNReal) R ≤ l R) →
      ∫ x, x ^ 2 ∂P₀ ≤ M₂ := by
  obtain ⟨R_hl, hR_hl⟩ := Metric.tendsto_atTop.mp hl (1 / 2) one_half_pos
  let R₀ : ℝ := max (Real.sqrt (2 * a)) (max R_hl 1)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  have hl_R₀ : l R₀ ≤ 1 / 2 := by
    have hd := hR_hl R₀ ((le_max_left _ _).trans (le_max_right _ _))
    rw [Real.dist_eq, sub_zero] at hd; exact (le_abs_self _).trans hd.le
  have ha_R₀ : 1 / 2 ≤ 1 - a / R₀ ^ 2 := by
    have hsq : 2 * a ≤ R₀ ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2)
    have hdiv : a / R₀ ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ (sq_pos_of_pos hR₀_pos)]; linarith
    linarith
  refine ⟨(2 * R₀) ^ 2 + 1, by positivity, fun P₀ _ h2 hmean htail ↦ ?_⟩
  have h1 := (mul_le_mul_of_nonneg_left ha_R₀ (tailSecondMoment_nonneg P₀ (2 * R₀))).trans
    ((tailSecondMoment_unconv_gaussianReal_le h2 hmean ha hR₀_pos).trans
      ((htail R₀ hR₀_pos).trans hl_R₀))
  have hvar_eq : Var[id; P₀] = ∫ x, x ^ 2 ∂P₀ := by
    rw [variance_eq_integral measurable_id.aemeasurable]; simp only [id_eq]; rw [hmean]; simp
  linarith [variance_le_sq_add_tailSecondMoment h2 (2 * R₀)]

/-- `diffEntropyOfWeightedL1` is Lipschitz (hence continuous) on `closedSmoothedTailClass a l`
whenever `a > 0` and `l R → 0` as `R → ∞`. -/
theorem continuousOn_diffEntropyOfWeightedL1 {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) :
    ContinuousOn diffEntropyOfWeightedL1 (closedSmoothedTailClass a l) := by
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_secondMoment_bound_smoothedTailClass ha hl
  let C : ℝ := 2 * |Real.log ((Real.sqrt (2 * Real.pi * a))⁻¹)| + (1 + M₂) / a + 1
  have hC_pos : 0 < C := by positivity
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  refine ⟨ε / C, div_pos hε hC_pos, fun q hq hpq ↦ ?_⟩
  rw [closedSmoothedTailClass_eq_smoothedTailClass ha hl] at hp hq
  obtain ⟨P₁, hprob₁, h2₁, hm₁, ht₁, hae₁⟩ := mem_smoothedTailClass_iff.mp hp
  obtain ⟨P₂, hprob₂, h2₂, hm₂, ht₂, hae₂⟩ := mem_smoothedTailClass_iff.mp hq
  let _ := hprob₁; let _ := hprob₂
  have hsq₁ : ∫ x, x ^ 2 ∂P₁ ≤ M₂ := hM₂ P₁ hprob₁ h2₁ hm₁ ht₁
  have hsq₂ : ∫ x, x ^ 2 ∂P₂ ≤ M₂ := hM₂ P₂ hprob₂ h2₂ hm₂ ht₂
  have hmem₁ : measureOfL1 (weightedL1ToL1 p) = P₁ ∗ gaussianReal 0 a.toNNReal :=
    (measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 p).trans hae₁)).trans
      (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
  have hmem₂ : measureOfL1 (weightedL1ToL1 q) = P₂ ∗ gaussianReal 0 a.toNNReal :=
    (measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 q).trans hae₂)).trans
      (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
  have hd₁ := diffEntropy_conv_gaussianReal_eq_neg_smoothedNegentropy h2₁ ha
  have hd₂ := diffEntropy_conv_gaussianReal_eq_neg_smoothedNegentropy h2₂ ha
  rw [Real.dist_eq, diffEntropyOfWeightedL1_def, diffEntropyOfWeightedL1_def,
    hmem₁, hmem₂, hd₁, hd₂, EReal.toReal_coe, EReal.toReal_coe,
    gaussianSmoothedNegentropy_def, gaussianSmoothedNegentropy_def]
  have hpt : ∀ y : ℝ,
      |gaussianSmoothedPDF P₂ a y * Real.log (gaussianSmoothedPDF P₂ a y) -
        gaussianSmoothedPDF P₁ a y * Real.log (gaussianSmoothedPDF P₁ a y)| ≤
      C * (1 + y ^ 2) * |gaussianSmoothedPDF P₂ a y - gaussianSmoothedPDF P₁ a y| := fun y ↦ by
    have hb₁ : |Real.log (gaussianSmoothedPDF P₁ a y) + 1| ≤ C * (1 + y ^ 2) := by
      refine (abs_log_gaussianSmoothedPDF_add_one_le P₁ h2₁ ha le_rfl le_rfl y).trans ?_
      rw [smoothedLogDomConst_def]
      have hdiv_le : (1 + ∫ x, x ^ 2 ∂P₁) / a ≤ (1 + M₂) / a :=
        div_le_div_of_nonneg_right (by linarith) ha.le
      have hC1 : smoothedLogDomConst P₁ a a ≤ C := by
        rw [smoothedLogDomConst_def]; dsimp only [C]; linarith
      exact mul_le_mul_of_nonneg_right hC1 (by positivity)
    have hb₂ : |Real.log (gaussianSmoothedPDF P₂ a y) + 1| ≤ C * (1 + y ^ 2) := by
      refine (abs_log_gaussianSmoothedPDF_add_one_le P₂ h2₂ ha le_rfl le_rfl y).trans ?_
      rw [smoothedLogDomConst_def]
      have hdiv_le : (1 + ∫ x, x ^ 2 ∂P₂) / a ≤ (1 + M₂) / a :=
        div_le_div_of_nonneg_right (by linarith) ha.le
      have hC2 : smoothedLogDomConst P₂ a a ≤ C := by
        rw [smoothedLogDomConst_def]; dsimp only [C]; linarith
      exact mul_le_mul_of_nonneg_right hC2 (by positivity)
    exact abs_mul_log_sub_mul_log_le (gaussianSmoothedPDF_pos P₂ ha y)
      (gaussianSmoothedPDF_pos P₁ ha y) hb₂ hb₁
  have hint_diff : Integrable (fun y : ℝ ↦
      gaussianSmoothedPDF P₂ a y * Real.log (gaussianSmoothedPDF P₂ a y) -
        gaussianSmoothedPDF P₁ a y * Real.log (gaussianSmoothedPDF P₁ a y)) volume :=
    (integrable_gaussianSmoothedNegentropy P₂ h2₂ ha).sub
      (integrable_gaussianSmoothedNegentropy P₁ h2₁ ha)
  have hint_rhs : Integrable (fun y : ℝ ↦ C * ((1 + y ^ 2) * |q y - p y|)) volume := by
    have hnorm_int : Integrable (fun y : ℝ ↦ (1 + y ^ 2) * |(q - p) y|) volume := by
      let g : ℝ → ℝ := fun y ↦ ‖((q - p : WeightedL1) : ℝ → ℝ) y‖
      have h1 : Integrable g weightedLebesgue := (L1.integrable_coeFn (q - p)).norm
      rw [weightedLebesgue_def, integrable_withDensity_iff
        (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (1 + x ^ 2))
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
      refine h1.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only [g, Pi.mul_apply]
      rw [ENNReal.toReal_ofReal (by positivity), Real.norm_eq_abs, mul_comm]
    refine (hnorm_int.const_mul C).congr ?_
    filter_upwards [ae_weightedLebesgue_iff.mp (Lp.coeFn_sub q p)] with y hy
    rw [hy]; rfl
  have hae_bound : (fun y : ℝ ↦
      |gaussianSmoothedPDF P₂ a y * Real.log (gaussianSmoothedPDF P₂ a y) -
        gaussianSmoothedPDF P₁ a y * Real.log (gaussianSmoothedPDF P₁ a y)|) ≤ᵐ[volume]
      fun y : ℝ ↦ C * ((1 + y ^ 2) * |q y - p y|) := by
    filter_upwards [hae₁, hae₂] with y hy₁ hy₂
    refine (hpt y).trans_eq ?_
    rw [← hy₁, ← hy₂]; ring
  have habs_int :
      |(∫ y, gaussianSmoothedPDF P₁ a y * Real.log (gaussianSmoothedPDF P₁ a y)) -
        ∫ y, gaussianSmoothedPDF P₂ a y * Real.log (gaussianSmoothedPDF P₂ a y)| ≤
      C * ‖q - p‖ := by
    rw [abs_sub_comm, ← integral_sub (integrable_gaussianSmoothedNegentropy P₂ h2₂ ha)
      (integrable_gaussianSmoothedNegentropy P₁ h2₁ ha)]
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae hint_diff.abs hint_rhs
      hae_bound).trans_eq ?_)
    rw [integral_const_mul, norm_weightedL1_sub_eq_integral]
  have hdist_lt : ‖q - p‖ < ε / C := by simpa [dist_eq_norm] using hpq
  have hmul : C * ‖q - p‖ < C * (ε / C) := mul_lt_mul_of_pos_left hdist_lt hC_pos
  rw [mul_div_cancel₀ _ hC_pos.ne'] at hmul
  rw [neg_sub_neg]
  linarith

private lemma tailSecondMoment_scaledConv_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h2μ : MemLp id 2 μ) (h2ν : MemLp id 2 ν)
    (hmμ : ∫ x, x ∂μ = 0) (hmν : ∫ y, y ∂ν = 0)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (-1 : ℝ) 1) {M lR R : ℝ} (hM : 0 ≤ M)
    (hsqμ : ∫ x, x ^ 2 ∂μ ≤ M) (hsqν : ∫ y, y ^ 2 ∂ν ≤ M)
    (htμ : tailSecondMoment μ (R / 2) ≤ lR) (htν : tailSecondMoment ν (R / 2) ≤ lR)
    (hR : 2 ≤ R) :
    tailSecondMoment (scaledConv μ ν lam) R ≤ (4 + 4 * M) * lR := by
  have h1m : 0 ≤ 1 - lam ^ 2 := by nlinarith [hlam.1, hlam.2]
  have hlR_nn : 0 ≤ lR := (tailSecondMoment_nonneg μ (R / 2)).trans htμ
  have hR_half_ge1 : 1 ≤ R / 2 := by linarith
  have hm_sc : ∫ z, z ∂(scaledConv μ ν lam) = 0 := by
    rw [integral_scaledConv h2μ h2ν lam, hmμ, hmν]; ring
  set f : ℝ × ℝ → ℝ := fun p ↦ lam * p.1 + Real.sqrt (1 - lam ^ 2) * p.2
  have hf_meas : Measurable f :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  set S_R : Set ℝ := {z : ℝ | R ≤ |z|}
  set S_half : Set ℝ := {x : ℝ | R / 2 ≤ |x|}
  have hS_R : MeasurableSet S_R := measurableSet_le measurable_const continuous_abs.measurable
  have hS_half : MeasurableSet S_half := measurableSet_le measurable_const continuous_abs.measurable
  have hsub : f ⁻¹' S_R ⊆ (S_half ×ˢ univ) ∪ (univ ×ˢ S_half) := by
    rintro ⟨x, y⟩ hp
    change R ≤ |lam * x + Real.sqrt (1 - lam ^ 2) * y| at hp
    have habs_lam : |lam| ≤ 1 := abs_le.mpr hlam
    have habs_sq : |Real.sqrt (1 - lam ^ 2)| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
      nlinarith [sq_nonneg lam]
    have htri : |lam * x + Real.sqrt (1 - lam ^ 2) * y| ≤ |x| + |y| := by
      calc |lam * x + Real.sqrt (1 - lam ^ 2) * y|
        _ ≤ |lam * x| + |Real.sqrt (1 - lam ^ 2) * y| := abs_add_le _ _
        _ = |lam| * |x| + |Real.sqrt (1 - lam ^ 2)| * |y| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * |x| + 1 * |y| := add_le_add (mul_le_mul_of_nonneg_right habs_lam (abs_nonneg _))
            (mul_le_mul_of_nonneg_right habs_sq (abs_nonneg _))
        _ = |x| + |y| := by ring
    by_cases hx : R / 2 ≤ |x|
    · exact Or.inl ⟨hx, mem_univ _⟩
    · refine Or.inr ⟨mem_univ _, ?_⟩
      change R / 2 ≤ |y|
      linarith
  have hsq_pt (p : ℝ × ℝ) : (f p) ^ 2 ≤ 2 * p.1 ^ 2 + 2 * p.2 ^ 2 := by
    dsimp only [f]
    have h1 : (lam * p.1) ^ 2 ≤ p.1 ^ 2 := by nlinarith [sq_nonneg lam, sq_nonneg p.1]
    have h2 : (Real.sqrt (1 - lam ^ 2) * p.2) ^ 2 ≤ p.2 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1m]
      nlinarith [sq_nonneg lam, sq_nonneg p.2]
    nlinarith [sq_nonneg (lam * p.1 - Real.sqrt (1 - lam ^ 2) * p.2)]
  have h2μ_sq : Integrable (fun x : ℝ ↦ 2 * x ^ 2) μ := by
    simpa only [id_eq] using h2μ.integrable_sq.const_mul 2
  have h2ν_sq : Integrable (fun y : ℝ ↦ 2 * y ^ 2) ν := by
    simpa only [id_eq] using h2ν.integrable_sq.const_mul 2
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ 2 * p.1 ^ 2 + 2 * p.2 ^ 2) (μ.prod ν) :=
    (h2μ_sq.comp_fst ν).add (h2ν_sq.comp_snd μ)
  have hint_f2 : Integrable (fun p : ℝ × ℝ ↦ (f p) ^ 2) (μ.prod ν) :=
    hint_prod.mono' (hf_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_pt p)
  have hmap_eq : scaledConv μ ν lam = (μ.prod ν).map f := by
    rw [scaledConv_def, Measure.conv,
      Measure.map_prod_map _ _ (measurable_const_mul lam)
        (measurable_const_mul (Real.sqrt (1 - lam ^ 2))),
      Measure.map_map measurable_add
        ((measurable_const_mul lam).prodMap (measurable_const_mul (Real.sqrt (1 - lam ^ 2))))]
    rfl
  have hrew : tailSecondMoment (scaledConv μ ν lam) R =
      ∫ p in f ⁻¹' S_R, (f p) ^ 2 ∂(μ.prod ν) := by
    rw [tailSecondMoment_def, hm_sc]
    simp only [sub_zero]
    rw [hmap_eq, setIntegral_map (f := fun x : ℝ ↦ x ^ 2) hS_R (by fun_prop) hf_meas.aemeasurable]
  have htail_μ_eq : tailSecondMoment μ (R / 2) = ∫ x in S_half, x ^ 2 ∂μ := by
    rw [tailSecondMoment_def, hmμ]; simp only [sub_zero]; rfl
  have htail_ν_eq : tailSecondMoment ν (R / 2) = ∫ y in S_half, y ^ 2 ∂ν := by
    rw [tailSecondMoment_def, hmν]; simp only [sub_zero]; rfl
  have hprob_le_μ : μ.real S_half ≤ lR := by
    calc μ.real S_half
      _ = ∫ _ in S_half, (1 : ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ x in S_half, x ^ 2 ∂μ :=
          setIntegral_mono_on (integrable_const 1).integrableOn h2μ.integrable_sq.integrableOn
            hS_half fun x hx ↦ by
              have h1 : (1 : ℝ) ≤ |x| := hR_half_ge1.trans hx
              nlinarith [sq_abs x, abs_nonneg x]
      _ = tailSecondMoment μ (R / 2) := htail_μ_eq.symm
      _ ≤ lR := htμ
  have hprob_le_ν : ν.real S_half ≤ lR := by
    calc ν.real S_half
      _ = ∫ _ in S_half, (1 : ℝ) ∂ν := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ y in S_half, y ^ 2 ∂ν :=
          setIntegral_mono_on (integrable_const 1).integrableOn h2ν.integrable_sq.integrableOn
            hS_half fun y hy ↦ by
              have h1 : (1 : ℝ) ≤ |y| := hR_half_ge1.trans hy
              nlinarith [sq_abs y, abs_nonneg y]
      _ = tailSecondMoment ν (R / 2) := htail_ν_eq.symm
      _ ≤ lR := htν
  have hint_A : ∫ p in S_half ×ˢ univ, (2 * p.1 ^ 2 + 2 * p.2 ^ 2) ∂(μ.prod ν) =
      2 * tailSecondMoment μ (R / 2) + 2 * μ.real S_half * ∫ y, y ^ 2 ∂ν := by
    rw [← integral_indicator (hS_half.prod MeasurableSet.univ)]
    have hcongr :
        (fun p : ℝ × ℝ ↦ (S_half ×ˢ univ).indicator (fun q ↦ 2 * q.1 ^ 2 + 2 * q.2 ^ 2) p) =
        fun p ↦ S_half.indicator (fun x ↦ 2 * x ^ 2) p.1 * (1 : ℝ) +
          S_half.indicator (fun _ : ℝ ↦ (1 : ℝ)) p.1 * (2 * p.2 ^ 2) := by
      ext ⟨x, y⟩
      by_cases hx : x ∈ S_half <;> simp [hx]
    rw [hcongr, integral_add
      ((h2μ_sq.indicator hS_half).mul_prod (integrable_const (1 : ℝ)))
      (((integrable_const (1 : ℝ)).indicator hS_half).mul_prod h2ν_sq),
      integral_prod_mul (fun x ↦ S_half.indicator (fun t ↦ 2 * t ^ 2) x) (fun _ : ℝ ↦ (1 : ℝ)),
      integral_indicator hS_half, integral_const_mul, ← htail_μ_eq,
      integral_const, probReal_univ, smul_eq_mul, mul_one,
      integral_prod_mul (fun x ↦ S_half.indicator (fun _ : ℝ ↦ (1 : ℝ)) x) (fun y ↦ 2 * y ^ 2),
      integral_indicator hS_half, setIntegral_const, smul_eq_mul, mul_one,
      integral_const_mul]
    ring
  have hint_B : ∫ p in univ ×ˢ S_half, (2 * p.1 ^ 2 + 2 * p.2 ^ 2) ∂(μ.prod ν) =
      2 * (∫ x, x ^ 2 ∂μ) * ν.real S_half + 2 * tailSecondMoment ν (R / 2) := by
    rw [← integral_indicator (MeasurableSet.univ.prod hS_half)]
    have hcongr :
        (fun p : ℝ × ℝ ↦ (univ ×ˢ S_half).indicator (fun q ↦ 2 * q.1 ^ 2 + 2 * q.2 ^ 2) p) =
        fun p ↦ (2 * p.1 ^ 2) * S_half.indicator (fun _ : ℝ ↦ (1 : ℝ)) p.2 +
          (1 : ℝ) * S_half.indicator (fun y ↦ 2 * y ^ 2) p.2 := by
      ext ⟨x, y⟩
      by_cases hy : y ∈ S_half <;> simp [hy]
    rw [hcongr, integral_add
      (h2μ_sq.mul_prod ((integrable_const (1 : ℝ)).indicator hS_half))
      ((integrable_const (1 : ℝ)).mul_prod (h2ν_sq.indicator hS_half)),
      integral_prod_mul (fun x ↦ 2 * x ^ 2) (fun y ↦ S_half.indicator (fun _ : ℝ ↦ (1 : ℝ)) y),
      integral_indicator hS_half, setIntegral_const, smul_eq_mul, mul_one,
      integral_const_mul,
      integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun y ↦ S_half.indicator (fun t ↦ 2 * t ^ 2) y),
      integral_const, probReal_univ, smul_eq_mul, mul_one,
      integral_indicator hS_half, integral_const_mul, ← htail_ν_eq]
    ring
  calc tailSecondMoment (scaledConv μ ν lam) R
    _ = ∫ p in f ⁻¹' S_R, (f p) ^ 2 ∂(μ.prod ν) := hrew
    _ ≤ ∫ p in (S_half ×ˢ univ) ∪ (univ ×ˢ S_half), (f p) ^ 2 ∂(μ.prod ν) :=
        setIntegral_mono_set hint_f2.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)
          (ae_of_all _ fun p hp ↦ hsub hp)
    _ ≤ ∫ p in (S_half ×ˢ univ) ∪ (univ ×ˢ S_half), (2 * p.1 ^ 2 + 2 * p.2 ^ 2) ∂(μ.prod ν) :=
        setIntegral_mono_on hint_f2.integrableOn hint_prod.integrableOn
          ((hS_half.prod MeasurableSet.univ).union (MeasurableSet.univ.prod hS_half))
          fun p _ ↦ hsq_pt p
    _ ≤ (∫ p in S_half ×ˢ univ, (2 * p.1 ^ 2 + 2 * p.2 ^ 2) ∂(μ.prod ν)) +
          ∫ p in univ ×ˢ S_half, (2 * p.1 ^ 2 + 2 * p.2 ^ 2) ∂(μ.prod ν) := by
        rw [← integral_indicator (hS_half.prod MeasurableSet.univ),
          ← integral_indicator (MeasurableSet.univ.prod hS_half),
          ← integral_indicator
            ((hS_half.prod MeasurableSet.univ).union (MeasurableSet.univ.prod hS_half)),
          ← integral_add (hint_prod.indicator (hS_half.prod MeasurableSet.univ))
            (hint_prod.indicator (MeasurableSet.univ.prod hS_half))]
        refine integral_mono
          (hint_prod.indicator
            ((hS_half.prod MeasurableSet.univ).union (MeasurableSet.univ.prod hS_half)))
          ((hint_prod.indicator (hS_half.prod MeasurableSet.univ)).add
            (hint_prod.indicator (MeasurableSet.univ.prod hS_half))) fun p ↦ ?_
        dsimp only [Pi.add_apply]
        by_cases h1 : p ∈ S_half ×ˢ univ
        · have hu : p ∈ (S_half ×ˢ univ) ∪ (univ ×ˢ S_half) := Or.inl h1
          simp only [hu, h1, Set.indicator_of_mem, le_add_iff_nonneg_right]
          exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _
        · by_cases h2 : p ∈ univ ×ˢ S_half
          · have hu : p ∈ (S_half ×ˢ univ) ∪ (univ ×ˢ S_half) := Or.inr h2
            simp only [hu, h1, h2, Set.indicator_of_mem, Set.indicator_of_notMem,
              not_false_eq_true, zero_add, le_refl]
          · have hu : p ∉ (S_half ×ˢ univ) ∪ (univ ×ˢ S_half) := by
              simp only [Set.mem_union, h1, h2, or_self, not_false_eq_true]
            simp only [hu, h1, h2, Set.indicator_of_notMem, not_false_eq_true, add_zero, le_refl]
    _ = 2 * tailSecondMoment μ (R / 2) + 2 * μ.real S_half * (∫ y, y ^ 2 ∂ν) +
          (2 * (∫ x, x ^ 2 ∂μ) * ν.real S_half + 2 * tailSecondMoment ν (R / 2)) := by
        rw [hint_A, hint_B]
    _ ≤ 2 * lR + 2 * lR * M + (2 * M * lR + 2 * lR) := by
        have h1 : μ.real S_half * ∫ y, y ^ 2 ∂ν ≤ lR * M :=
          mul_le_mul hprob_le_μ hsqν (integral_nonneg fun _ ↦ sq_nonneg _) hlR_nn
        have h2 : (∫ x, x ^ 2 ∂μ) * ν.real S_half ≤ M * lR :=
          mul_le_mul hsqμ hprob_le_ν ENNReal.toReal_nonneg hM
        linarith
    _ = (4 + 4 * M) * lR := by ring

private lemma tendsto_of_conv_gaussianReal_tendsto {R : ℕ → ProbabilityMeasure ℝ}
    {R₀ : ProbabilityMeasure ℝ} {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (h2_k : ∀ k, MemLp id 2 (R k : Measure ℝ))
    (hsq_k : ∀ k, ∫ x, x ^ 2 ∂(R k : Measure ℝ) ≤ M₂)
    {a : ℝ}
    (hconv : Tendsto (fun k ↦ ((R k : Measure ℝ) ∗ gaussianReal 0 a.toNNReal).toProbabilityMeasure)
      atTop (𝓝 ((R₀ : Measure ℝ) ∗ gaussianReal 0 a.toNNReal).toProbabilityMeasure)) :
    Tendsto R atTop (𝓝 R₀) := by
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ Set.range fun m ↦ R (ns m)} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    let δ : ℝ := if ε = ∞ then 1 else ε.toReal
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; split_ifs with htop <;> [exact one_pos; exact ENNReal.toReal_pos hε.ne' htop]
    have hδ_le : ENNReal.ofReal δ ≤ ε := by
      dsimp only [δ]; split_ifs with htop
      · rw [htop]; exact le_top
      · exact (ENNReal.ofReal_toReal htop).le
    let K : ℝ := Real.sqrt (M₂ / δ) + 1
    have hK_pos : 0 < K := by positivity
    refine ⟨Icc (-K) K, isCompact_Icc, ?_⟩
    rintro μ ⟨_, ⟨m, rfl⟩, rfl⟩
    change (R (ns m) : Measure ℝ) (Icc (-K) K)ᶜ ≤ ε
    have hsub_compl : (Icc (-K) K)ᶜ ⊆ {x : ℝ | K ≤ |x|} := fun x hx ↦ by
      rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h1 | h2
      · exact (by linarith : K ≤ -x).trans (neg_le_abs x)
      · exact h2.le.trans (le_abs_self x)
    have hreal_le : (R (ns m) : Measure ℝ).real (Icc (-K) K)ᶜ ≤ δ := by
      calc (R (ns m) : Measure ℝ).real (Icc (-K) K)ᶜ
        _ ≤ (R (ns m) : Measure ℝ).real {x : ℝ | K ≤ |x|} :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_compl)
        _ = ∫ _ in {x : ℝ | K ≤ |x|}, (1 : ℝ) ∂(R (ns m) : Measure ℝ) := by
            rw [setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ ∫ x in {x : ℝ | K ≤ |x|}, x ^ 2 / K ^ 2 ∂(R (ns m) : Measure ℝ) :=
            setIntegral_mono_on (integrable_const 1).integrableOn
              ((h2_k (ns m)).integrable_sq.div_const (K ^ 2)).integrableOn
              (measurableSet_le measurable_const continuous_abs.measurable) fun x hx ↦ by
                rw [one_le_div (sq_pos_of_pos hK_pos), ← sq_abs x]
                exact pow_le_pow_left₀ hK_pos.le hx 2
        _ ≤ ∫ x, x ^ 2 / K ^ 2 ∂(R (ns m) : Measure ℝ) :=
            setIntegral_le_integral ((h2_k (ns m)).integrable_sq.div_const (K ^ 2))
              (ae_of_all _ fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg K))
        _ = (∫ x, x ^ 2 ∂(R (ns m) : Measure ℝ)) / K ^ 2 := integral_div _ _
        _ ≤ M₂ / K ^ 2 := div_le_div_of_nonneg_right (hsq_k (ns m)) (sq_nonneg K)
        _ ≤ δ := by
            rw [div_le_iff₀ (sq_pos_of_pos hK_pos)]
            have hK2 : M₂ / δ ≤ K ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_le
              (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [K]; linarith) 2)
            have hmul := mul_le_mul_of_nonneg_left hK2 hδ_pos.le
            rwa [mul_div_cancel₀ _ hδ_pos.ne'] at hmul
    rw [← ENNReal.ofReal_toReal (measure_ne_top (R (ns m) : Measure ℝ) _)]
    exact (ENNReal.ofReal_le_ofReal hreal_le).trans hδ_le
  obtain ⟨R', _, ms, hms, hR'_lim⟩ :=
    (isCompact_closure_of_isTightMeasureSet htight).isSeqCompact fun m ↦ subset_closure ⟨m, rfl⟩
  refine ⟨ms, ?_⟩
  have hconv_R' :
      Tendsto
        (fun j ↦ ((R (ns (ms j)) : Measure ℝ) ∗ gaussianReal 0 a.toNNReal).toProbabilityMeasure)
        atTop (𝓝 ((R' : Measure ℝ) ∗ gaussianReal 0 a.toNNReal).toProbabilityMeasure) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    obtain ⟨B, hB⟩ := f.bddAbove_range_norm_comp
    let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : ℝ ↦ ∫ y, f (x + y) ∂gaussianReal 0 a.toNNReal)
      (continuous_of_dominated (fun _ ↦ by fun_prop)
        (fun x ↦ ae_of_all _ fun y ↦ (hB ⟨x + y, rfl⟩).trans (le_max_left _ _))
        (integrable_const (max B 0))
        (ae_of_all _ fun _ ↦ by fun_prop))
      (max B 0) fun x ↦ by
        have hbd_y (y : ℝ) : ‖f (x + y)‖ ≤ max B 0 :=
          (hB ⟨x + y, rfl⟩).trans (le_max_left _ _)
        have h1 := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 a.toNNReal)
          (ae_of_all _ hbd_y)
        rwa [probReal_univ, mul_one] at h1
    have hint_conv (μ : Measure ℝ) [IsProbabilityMeasure μ] :
        ∫ z, f z ∂((μ ∗ gaussianReal 0 a.toNNReal).toProbabilityMeasure : Measure ℝ) =
          ∫ x, g x ∂μ := by
      change ∫ z, f z ∂(μ ∗ gaussianReal 0 a.toNNReal) = ∫ x, g x ∂μ
      rw [Measure.conv, integral_map measurable_add.aemeasurable f.continuous.aestronglyMeasurable,
        integral_prod _ ((integrable_const (max B 0)).mono' (by fun_prop)
          (ae_of_all _ fun q ↦ (hB ⟨q.1 + q.2, rfl⟩).trans (le_max_left _ _)))]
      rfl
    have hlim_g := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hR'_lim) g
    have hlim_g' : Tendsto (fun i ↦ ∫ x, g x ∂(R (ns (ms i)) : Measure ℝ)) atTop
        (𝓝 (∫ x, g x ∂(R' : Measure ℝ))) := hlim_g
    simpa only [hint_conv] using hlim_g'
  have hconv_sub := hconv.comp (hns.comp hms.tendsto_atTop)
  have heq_conv : ((R' : Measure ℝ) ∗ gaussianReal 0 a.toNNReal).toProbabilityMeasure =
      ((R₀ : Measure ℝ) ∗ gaussianReal 0 a.toNNReal).toProbabilityMeasure :=
    tendsto_nhds_unique hconv_R' hconv_sub
  have heq_meas : (R' : Measure ℝ) ∗ gaussianReal 0 a.toNNReal =
      (R₀ : Measure ℝ) ∗ gaussianReal 0 a.toNNReal :=
    congrArg ProbabilityMeasure.toMeasure heq_conv
  have hext (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (h : charFun μ = charFun ν) : μ = ν := Measure.ext_of_charFun h
  have hR'_eq : R' = R₀ := by
    apply Subtype.ext
    refine @hext (R' : Measure ℝ) (R₀ : Measure ℝ) R'.prop R₀.prop (funext fun t ↦ ?_)
    have hcf := congrArg (fun μ ↦ charFun μ t) heq_meas
    rw [charFun_conv, charFun_conv, charFun_gaussianReal] at hcf
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) hcf
  rwa [← hR'_eq]

private lemma memLp_id_two_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) :
    MemLp id 2 (μ ∗ ν) := by
  rw [Measure.conv, memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable]
  exact (hμ2.comp_measurePreserving measurePreserving_fst).add
    (hν2.comp_measurePreserving measurePreserving_snd)

private lemma integral_id_conv_gaussianReal {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h2 : MemLp id 2 P₀) (v : ℝ≥0) :
    ∫ y, y ∂(P₀ ∗ gaussianReal 0 v) = ∫ x, x ∂P₀ := by
  have hp_id : Integrable (fun x : ℝ ↦ x) P₀ := h2.integrable one_le_two
  have hg_id : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable one_le_two
  have hm₁ : Integrable (fun p : ℝ × ℝ ↦ p.1) (P₀.prod (gaussianReal 0 v)) := by
    simpa [mul_one] using hp_id.mul_prod (integrable_const (1 : ℝ))
  have hm₂ : Integrable (fun p : ℝ × ℝ ↦ p.2) (P₀.prod (gaussianReal 0 v)) := by
    simpa [one_mul] using (integrable_const (1 : ℝ)).mul_prod hg_id
  have hfst : ∫ p : ℝ × ℝ, p.1 ∂(P₀.prod (gaussianReal 0 v)) = ∫ x, x ∂P₀ := by
    have hmp : MeasurePreserving Prod.fst (P₀.prod (gaussianReal 0 v)) P₀ := measurePreserving_fst
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map measurable_fst.aemeasurable (f := fun x : ℝ ↦ x)
      aestronglyMeasurable_id).symm
  rw [Measure.conv, integral_map measurable_add.aemeasurable (f := fun y : ℝ ↦ y)
      aestronglyMeasurable_id, integral_add hm₁ hm₂, hfst,
    show ∫ p : ℝ × ℝ, p.2 ∂(P₀.prod (gaussianReal 0 v)) =
      ∫ p : ℝ × ℝ, (1 : ℝ) * p.2 ∂(P₀.prod (gaussianReal 0 v)) by simp,
    integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun z : ℝ ↦ z), integral_id_gaussianReal]
  simp

private lemma memLp_id_two_gaussianReal (v : ℝ≥0) : MemLp id 2 (gaussianReal 0 v) :=
  memLp_id_gaussianReal 2

private lemma secondMoment_conv_gaussianReal_le {a M₂ : ℝ} (ha : 0 < a) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2μ : MemLp id 2 μ) (hmμ : ∫ x, x ∂μ = 0)
    (hsqμ : ∫ x, x ^ 2 ∂μ ≤ M₂) :
    ∫ z, z ^ 2 ∂(μ ∗ gaussianReal 0 a.toNNReal) ≤ M₂ + a := by
  have hm_conv : ∫ z, z ∂(μ ∗ gaussianReal 0 a.toNNReal) = 0 :=
    (integral_id_conv_gaussianReal h2μ a.toNNReal).trans hmμ
  have hv_conv : Var[id; μ ∗ gaussianReal 0 a.toNNReal] =
      ∫ z, z ^ 2 ∂(μ ∗ gaussianReal 0 a.toNNReal) := by
    rw [variance_eq_integral measurable_id.aemeasurable]; simp only [id_eq]; rw [hm_conv]; simp
  have hv_μ : Var[id; μ] = ∫ x, x ^ 2 ∂μ := by
    rw [variance_eq_integral measurable_id.aemeasurable]; simp only [id_eq]; rw [hmμ]; simp
  have hvar_add : Var[id; μ ∗ gaussianReal 0 a.toNNReal] =
      Var[id; μ] + Var[id; gaussianReal 0 a.toNNReal] := by
    rw [Measure.conv, variance_id_map measurable_add.aemeasurable]
    change Var[fun p : ℝ × ℝ ↦ id p.1 + id p.2; μ.prod (gaussianReal 0 a.toNNReal)] = _
    exact variance_add_prod h2μ (memLp_id_two_gaussianReal a.toNNReal)
  rw [← hv_conv, hvar_add, hv_μ, variance_id_gaussianReal, Real.coe_toNNReal _ ha.le]
  linarith

private lemma tailSecondMoment_conv_gaussianReal_le_of_lt_two {a M₂ : ℝ} (ha : 0 < a)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (h2μ : MemLp id 2 μ) (hmμ : ∫ x, x ∂μ = 0)
    (hsqμ : ∫ x, x ^ 2 ∂μ ≤ M₂) (r : ℝ) :
    tailSecondMoment (μ ∗ gaussianReal 0 a.toNNReal) r ≤ M₂ + a + 1 := by
  have h2_conv : MemLp id 2 (μ ∗ gaussianReal 0 a.toNNReal) :=
    memLp_id_two_conv h2μ (memLp_id_two_gaussianReal a.toNNReal)
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) (μ ∗ gaussianReal 0 a.toNNReal) := by
    simpa only [id_eq] using h2_conv.integrable_sq
  have hle1 : tailSecondMoment (μ ∗ gaussianReal 0 a.toNNReal) r ≤
      ∫ x, x ^ 2 ∂(μ ∗ gaussianReal 0 a.toNNReal) := by
    rw [tailSecondMoment_def, (integral_id_conv_gaussianReal h2μ a.toNNReal).trans hmμ]
    simp only [sub_zero]
    exact setIntegral_le_integral hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hsm := secondMoment_conv_gaussianReal_le ha h2μ hmμ hsqμ
  linarith

private lemma tendsto_scaledConv_toProbabilityMeasure {a : ℝ} (ha : 0 < a)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (-1 : ℝ) 1)
    {p₀ q₀ : WeightedL1} {P₀ Q₀ : Measure ℝ} [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₀]
    (haeP₀ : (p₀ : ℝ → ℝ) =ᵐ[volume] gaussianSmoothedPDF P₀ a)
    (haeQ₀ : (q₀ : ℝ → ℝ) =ᵐ[volume] gaussianSmoothedPDF Q₀ a)
    {p q : ℕ → WeightedL1} {P Q : ℕ → Measure ℝ}
    [hprobP : ∀ k, IsProbabilityMeasure (P k)] [hprobQ : ∀ k, IsProbabilityMeasure (Q k)]
    (haeP : ∀ k, (p k : ℝ → ℝ) =ᵐ[volume] gaussianSmoothedPDF (P k) a)
    (haeQ : ∀ k, (q k : ℝ → ℝ) =ᵐ[volume] gaussianSmoothedPDF (Q k) a)
    (hp_l1 : Tendsto (fun k ↦ ‖weightedL1ToL1 (p k) - weightedL1ToL1 p₀‖) atTop (𝓝 0))
    (hq_l1 : Tendsto (fun k ↦ ‖weightedL1ToL1 (q k) - weightedL1ToL1 q₀‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (scaledConv (P k) (Q k) lam ∗ gaussianReal 0 a.toNNReal).toProbabilityMeasure)
      atTop (𝓝 (scaledConv P₀ Q₀ lam ∗ gaussianReal 0 a.toNNReal).toProbabilityMeasure) := by
  have h1m : 0 ≤ 1 - lam ^ 2 := by nlinarith [hlam.1, hlam.2]
  have hsc_eq₀ : scaledConv (measureOfL1 (weightedL1ToL1 p₀))
      (measureOfL1 (weightedL1ToL1 q₀)) lam = scaledConv P₀ Q₀ lam ∗ gaussianReal 0 a.toNNReal := by
    have hm1 : measureOfL1 (weightedL1ToL1 p₀) = P₀ ∗ gaussianReal 0 a.toNNReal :=
      (measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 p₀).trans haeP₀)).trans
        (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
    have hm2 : measureOfL1 (weightedL1ToL1 q₀) = Q₀ ∗ gaussianReal 0 a.toNNReal :=
      (measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 q₀).trans haeQ₀)).trans
        (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
    rw [hm1, hm2, scaledConv_conv_gaussianReal P₀ Q₀ hlam a.toNNReal]
  have hsc_eq (k : ℕ) : scaledConv (measureOfL1 (weightedL1ToL1 (p k)))
      (measureOfL1 (weightedL1ToL1 (q k))) lam =
      scaledConv (P k) (Q k) lam ∗ gaussianReal 0 a.toNNReal := by
    have hm1 : measureOfL1 (weightedL1ToL1 (p k)) = P k ∗ gaussianReal 0 a.toNNReal :=
      (measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 (p k)).trans (haeP k))).trans
        (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
    have hm2 : measureOfL1 (weightedL1ToL1 (q k)) = Q k ∗ gaussianReal 0 a.toNNReal :=
      (measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 (q k)).trans (haeQ k))).trans
        (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
    rw [hm1, hm2, scaledConv_conv_gaussianReal (P k) (Q k) hlam a.toNNReal]
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hbd : ∃ B : ℝ, 0 < B ∧ ∀ x, ‖f x‖ ≤ B := by
    obtain ⟨B, hB⟩ := f.bddAbove_range_norm_comp
    refine ⟨max B 1, by positivity, fun x ↦ (hB ⟨x, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨B, hB_pos, hB⟩ := hbd
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hp_l1.add hq_l1) (ε / B) (div_pos hε hB_pos)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hint_eq (μ₁ μ₂ : Measure ℝ) (hμ₁ : IsProbabilityMeasure μ₁) (hμ₂ : IsProbabilityMeasure μ₂) :
      ∫ z, f z ∂(scaledConv μ₁ μ₂ lam) =
        ∫ x, ∫ y, f (lam * x + Real.sqrt (1 - lam ^ 2) * y) ∂μ₂ ∂μ₁ := by
    have hcont_inner : Continuous (fun x : ℝ ↦
        ∫ y, f (x + y) ∂(μ₂.map (Real.sqrt (1 - lam ^ 2) * ·))) :=
      continuous_of_dominated (fun _ ↦ by fun_prop)
        (fun _ ↦ ae_of_all _ fun _ ↦ hB _) (integrable_const B)
        (ae_of_all _ fun _ ↦ by fun_prop)
    rw [scaledConv_def, Measure.conv,
      integral_map measurable_add.aemeasurable f.continuous.aestronglyMeasurable,
      integral_prod _ (by
        refine (integrable_const B).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
        exact hB _)]
    dsimp only
    rw [integral_map (measurable_const_mul lam).aemeasurable hcont_inner.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [integral_map (f := fun y : ℝ ↦ f (lam * x + y))
      (measurable_const_mul (Real.sqrt (1 - lam ^ 2))).aemeasurable (by fun_prop)]
  have hprob_u1 : IsProbabilityMeasure (measureOfL1 (weightedL1ToL1 (p k))) := by
    have hm : measureOfL1 (weightedL1ToL1 (p k)) = P k ∗ gaussianReal 0 a.toNNReal :=
      (measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 (p k)).trans (haeP k))).trans
        (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
    rw [hm]; infer_instance
  have hprob_u2 : IsProbabilityMeasure (measureOfL1 (weightedL1ToL1 (q k))) := by
    have hm : measureOfL1 (weightedL1ToL1 (q k)) = Q k ∗ gaussianReal 0 a.toNNReal :=
      (measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 (q k)).trans (haeQ k))).trans
        (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
    rw [hm]; infer_instance
  have hprob_x1 : IsProbabilityMeasure (measureOfL1 (weightedL1ToL1 p₀)) := by
    have hm : measureOfL1 (weightedL1ToL1 p₀) = P₀ ∗ gaussianReal 0 a.toNNReal :=
      (measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 p₀).trans haeP₀)).trans
        (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
    rw [hm]; infer_instance
  have hprob_x2 : IsProbabilityMeasure (measureOfL1 (weightedL1ToL1 q₀)) := by
    have hm : measureOfL1 (weightedL1ToL1 q₀) = Q₀ ∗ gaussianReal 0 a.toNNReal :=
      (measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 q₀).trans haeQ₀)).trans
        (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
    rw [hm]; infer_instance
  have heq_k : ∫ z, f z ∂(scaledConv (P k) (Q k) lam ∗ gaussianReal 0 a.toNNReal) =
      ∫ z, f z ∂(scaledConv (measureOfL1 (weightedL1ToL1 (p k)))
        (measureOfL1 (weightedL1ToL1 (q k))) lam) := by rw [hsc_eq k]
  have heq_0 : ∫ z, f z ∂(scaledConv P₀ Q₀ lam ∗ gaussianReal 0 a.toNNReal) =
      ∫ z, f z ∂(scaledConv (measureOfL1 (weightedL1ToL1 p₀))
        (measureOfL1 (weightedL1ToL1 q₀)) lam) := by rw [hsc_eq₀]
  change |∫ z, f z ∂(scaledConv (P k) (Q k) lam ∗ gaussianReal 0 a.toNNReal) -
    ∫ z, f z ∂(scaledConv P₀ Q₀ lam ∗ gaussianReal 0 a.toNNReal)| < ε
  rw [heq_k, heq_0, hint_eq _ _ hprob_u1 hprob_u2, hint_eq _ _ hprob_x1 hprob_x2]
  have hsplit :
      (∫ x, ∫ y, f (lam * x + Real.sqrt (1 - lam ^ 2) * y)
          ∂(measureOfL1 (weightedL1ToL1 (q k)))
          ∂(measureOfL1 (weightedL1ToL1 (p k)))) -
        (∫ x, ∫ y, f (lam * x + Real.sqrt (1 - lam ^ 2) * y)
          ∂(measureOfL1 (weightedL1ToL1 q₀))
          ∂(measureOfL1 (weightedL1ToL1 p₀))) =
      (∫ x, ∫ y, f (lam * x + Real.sqrt (1 - lam ^ 2) * y)
          ∂(measureOfL1 (weightedL1ToL1 (q k)))
          ∂(measureOfL1 (weightedL1ToL1 (p k)))) -
      (∫ x, ∫ y, f (lam * x + Real.sqrt (1 - lam ^ 2) * y)
          ∂(measureOfL1 (weightedL1ToL1 q₀))
          ∂(measureOfL1 (weightedL1ToL1 (p k)))) +
      ((∫ x, ∫ y, f (lam * x + Real.sqrt (1 - lam ^ 2) * y)
          ∂(measureOfL1 (weightedL1ToL1 q₀))
          ∂(measureOfL1 (weightedL1ToL1 (p k)))) -
       (∫ x, ∫ y, f (lam * x + Real.sqrt (1 - lam ^ 2) * y)
          ∂(measureOfL1 (weightedL1ToL1 q₀))
          ∂(measureOfL1 (weightedL1ToL1 p₀)))) := by ring
  have hterm1 :
      |(∫ x, ∫ y, f (lam * x + Real.sqrt (1 - lam ^ 2) * y)
          ∂(measureOfL1 (weightedL1ToL1 (q k)))
          ∂(measureOfL1 (weightedL1ToL1 (p k)))) -
       (∫ x, ∫ y, f (lam * x + Real.sqrt (1 - lam ^ 2) * y)
          ∂(measureOfL1 (weightedL1ToL1 q₀))
          ∂(measureOfL1 (weightedL1ToL1 (p k))))| ≤
      B * ‖weightedL1ToL1 (q k) - weightedL1ToL1 q₀‖ := by
    have hm1_eq : measureOfL1 (weightedL1ToL1 (q k)) =
        volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianSmoothedPDF (Q k) a y)) :=
      measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 (q k)).trans (haeQ k))
    have hm0_eq : measureOfL1 (weightedL1ToL1 q₀) =
        volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianSmoothedPDF Q₀ a y)) :=
      measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 q₀).trans haeQ₀)
    have hm1_conv : measureOfL1 (weightedL1ToL1 (q k)) = Q k ∗ gaussianReal 0 a.toNNReal :=
      hm1_eq.trans (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
    have hm0_conv : measureOfL1 (weightedL1ToL1 q₀) = Q₀ ∗ gaussianReal 0 a.toNNReal :=
      hm0_eq.trans (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
    have hm_outer : measureOfL1 (weightedL1ToL1 (p k)) = P k ∗ gaussianReal 0 a.toNNReal :=
      (measureOfL1_eq_withDensity_of_ae_eq
        ((coeFn_weightedL1ToL1 (p k)).trans (haeP k))).trans
        (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
    have hinner_le (x : ℝ) :
        |(∫ y, f (lam * x + Real.sqrt (1 - lam ^ 2) * y)
            ∂(measureOfL1 (weightedL1ToL1 (q k)))) -
         (∫ y, f (lam * x + Real.sqrt (1 - lam ^ 2) * y)
            ∂(measureOfL1 (weightedL1ToL1 q₀)))| ≤
        B * ‖weightedL1ToL1 (q k) - weightedL1ToL1 q₀‖ := by
      rw [hm1_eq, hm0_eq,
        integral_withDensity_eq_integral_toReal_smul
          (continuous_iff_continuousAt.mpr fun y ↦
            (hasDerivAt_gaussianSmoothedPDF _ ha y).continuousAt).measurable.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        integral_withDensity_eq_integral_toReal_smul
          (continuous_iff_continuousAt.mpr fun y ↦
            (hasDerivAt_gaussianSmoothedPDF _ ha y).continuousAt).measurable.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hi1 : Integrable (fun y : ℝ ↦
          gaussianSmoothedPDF (Q k) a y * f (lam * x + Real.sqrt (1 - lam ^ 2) * y)) volume :=
        ((integrable_gaussianSmoothedPDF (Q k) ha).bdd_mul
          (by fun_prop :
            Continuous fun y : ℝ ↦ f (lam * x + Real.sqrt (1 - lam ^ 2) * y)).aestronglyMeasurable
          (ae_of_all _ fun y ↦ hB _)).congr (ae_of_all _ fun y ↦ mul_comm _ _)
      have hi0 : Integrable (fun y : ℝ ↦
          gaussianSmoothedPDF Q₀ a y * f (lam * x + Real.sqrt (1 - lam ^ 2) * y)) volume :=
        ((integrable_gaussianSmoothedPDF Q₀ ha).bdd_mul
          (by fun_prop :
            Continuous fun y : ℝ ↦ f (lam * x + Real.sqrt (1 - lam ^ 2) * y)).aestronglyMeasurable
          (ae_of_all _ fun y ↦ hB _)).congr (ae_of_all _ fun y ↦ mul_comm _ _)
      have hcongr1 : (∫ y, (ENNReal.ofReal (gaussianSmoothedPDF (Q k) a y)).toReal •
          f (lam * x + Real.sqrt (1 - lam ^ 2) * y)) =
          ∫ y, gaussianSmoothedPDF (Q k) a y * f (lam * x + Real.sqrt (1 - lam ^ 2) * y) :=
        integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only; rw [ENNReal.toReal_ofReal (gaussianSmoothedPDF_pos _ ha y).le, smul_eq_mul])
      have hcongr0 : (∫ y, (ENNReal.ofReal (gaussianSmoothedPDF Q₀ a y)).toReal •
          f (lam * x + Real.sqrt (1 - lam ^ 2) * y)) =
          ∫ y, gaussianSmoothedPDF Q₀ a y * f (lam * x + Real.sqrt (1 - lam ^ 2) * y) :=
        integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only; rw [ENNReal.toReal_ofReal (gaussianSmoothedPDF_pos _ ha y).le, smul_eq_mul])
      rw [hcongr1, hcongr0, ← integral_sub hi1 hi0]
      have hnorm_l1 : ‖weightedL1ToL1 (q k) - weightedL1ToL1 q₀‖ =
          ∫ y, |gaussianSmoothedPDF (Q k) a y - gaussianSmoothedPDF Q₀ a y| := by
        rw [L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (weightedL1ToL1 (q k)) (weightedL1ToL1 q₀),
          (coeFn_weightedL1ToL1 (q k)).trans (haeQ k),
          (coeFn_weightedL1ToL1 q₀).trans haeQ₀] with y hs hy1 hy0
        rw [hs, Pi.sub_apply, hy1, hy0, Real.norm_eq_abs]
      rw [hnorm_l1, ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono (hi1.sub hi0).abs
        (((integrable_gaussianSmoothedPDF (Q k) ha).sub
          (integrable_gaussianSmoothedPDF Q₀ ha)).abs.const_mul B) fun y ↦ ?_)
      rw [← sub_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using hB (lam * x + Real.sqrt (1 - lam ^ 2) * y))
        (abs_nonneg _)).trans_eq (mul_comm _ B)
    rw [hm_outer]
    have hcont1 : Continuous (fun x : ℝ ↦ ∫ y, f (lam * x + Real.sqrt (1 - lam ^ 2) * y)
        ∂(measureOfL1 (weightedL1ToL1 (q k)))) := by
      rw [hm1_conv]
      refine continuous_of_dominated (fun _ ↦ by fun_prop)
        (fun _ ↦ ae_of_all _ fun _ ↦ hB _)
        (integrable_const B) (ae_of_all _ fun _ ↦ by fun_prop)
    have hcont0 : Continuous (fun x : ℝ ↦ ∫ y, f (lam * x + Real.sqrt (1 - lam ^ 2) * y)
        ∂(measureOfL1 (weightedL1ToL1 q₀))) := by
      rw [hm0_conv]
      refine continuous_of_dominated (fun _ ↦ by fun_prop)
        (fun _ ↦ ae_of_all _ fun _ ↦ hB _)
        (integrable_const B) (ae_of_all _ fun _ ↦ by fun_prop)
    have hint1 : Integrable (fun x : ℝ ↦ ∫ y, f (lam * x + Real.sqrt (1 - lam ^ 2) * y)
        ∂(measureOfL1 (weightedL1ToL1 (q k)))) (P k ∗ gaussianReal 0 a.toNNReal) :=
      (integrable_const B).mono' hcont1.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ hB _)).trans ?_
        rw [hm1_conv]; simp)
    have hint0 : Integrable (fun x : ℝ ↦ ∫ y, f (lam * x + Real.sqrt (1 - lam ^ 2) * y)
        ∂(measureOfL1 (weightedL1ToL1 q₀))) (P k ∗ gaussianReal 0 a.toNNReal) :=
      (integrable_const B).mono' hcont0.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ hB _)).trans ?_
        rw [hm0_conv]; simp)
    rw [← integral_sub hint1 hint0]
    refine abs_integral_le_integral_abs.trans ((integral_mono (hint1.sub hint0).abs
      (integrable_const _) (fun x ↦ hinner_le x)).trans ?_)
    simp
  have hterm2 :
      |(∫ x, ∫ y, f (lam * x + Real.sqrt (1 - lam ^ 2) * y)
          ∂(measureOfL1 (weightedL1ToL1 q₀))
          ∂(measureOfL1 (weightedL1ToL1 (p k)))) -
       (∫ x, ∫ y, f (lam * x + Real.sqrt (1 - lam ^ 2) * y)
          ∂(measureOfL1 (weightedL1ToL1 q₀))
          ∂(measureOfL1 (weightedL1ToL1 p₀)))| ≤
      B * ‖weightedL1ToL1 (p k) - weightedL1ToL1 p₀‖ := by
    have hm1_eq : measureOfL1 (weightedL1ToL1 (p k)) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianSmoothedPDF (P k) a x)) :=
      measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 (p k)).trans (haeP k))
    have hm0_eq : measureOfL1 (weightedL1ToL1 p₀) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianSmoothedPDF P₀ a x)) :=
      measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 p₀).trans haeP₀)
    have hm_inner : measureOfL1 (weightedL1ToL1 q₀) = Q₀ ∗ gaussianReal 0 a.toNNReal :=
      (measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 q₀).trans haeQ₀)).trans
        (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
    rw [hm1_eq, hm0_eq, hm_inner,
      integral_withDensity_eq_integral_toReal_smul
        (continuous_iff_continuousAt.mpr fun x ↦
          (hasDerivAt_gaussianSmoothedPDF _ ha x).continuousAt).measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul
        (continuous_iff_continuousAt.mpr fun x ↦
          (hasDerivAt_gaussianSmoothedPDF _ ha x).continuousAt).measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    let g : ℝ → ℝ := fun x ↦ ∫ y, f (lam * x + Real.sqrt (1 - lam ^ 2) * y)
      ∂(Q₀ ∗ gaussianReal 0 a.toNNReal)
    have hg_cont : Continuous g := continuous_of_dominated (fun _ ↦ by fun_prop)
      (fun _ ↦ ae_of_all _ fun _ ↦ hB _) (integrable_const B) (ae_of_all _ fun _ ↦ by fun_prop)
    have hg_bdd : ∀ x, ‖g x‖ ≤ B := fun x ↦ by
      refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ hB _)).trans ?_; simp
    have hi1 : Integrable (fun x : ℝ ↦ gaussianSmoothedPDF (P k) a x * g x) volume :=
      ((integrable_gaussianSmoothedPDF (P k) ha).bdd_mul hg_cont.aestronglyMeasurable
        (ae_of_all _ hg_bdd)).congr (ae_of_all _ fun x ↦ mul_comm _ _)
    have hi0 : Integrable (fun x : ℝ ↦ gaussianSmoothedPDF P₀ a x * g x) volume :=
      ((integrable_gaussianSmoothedPDF P₀ ha).bdd_mul hg_cont.aestronglyMeasurable
        (ae_of_all _ hg_bdd)).congr (ae_of_all _ fun x ↦ mul_comm _ _)
    have hcongr1 : (∫ x, (ENNReal.ofReal (gaussianSmoothedPDF (P k) a x)).toReal • g x) =
        ∫ x, gaussianSmoothedPDF (P k) a x * g x :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (gaussianSmoothedPDF_pos _ ha x).le, smul_eq_mul])
    have hcongr0 : (∫ x, (ENNReal.ofReal (gaussianSmoothedPDF P₀ a x)).toReal • g x) =
        ∫ x, gaussianSmoothedPDF P₀ a x * g x :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (gaussianSmoothedPDF_pos _ ha x).le, smul_eq_mul])
    rw [hcongr1, hcongr0, ← integral_sub hi1 hi0]
    have hnorm_l1 : ‖weightedL1ToL1 (p k) - weightedL1ToL1 p₀‖ =
        ∫ x, |gaussianSmoothedPDF (P k) a x - gaussianSmoothedPDF P₀ a x| := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (weightedL1ToL1 (p k)) (weightedL1ToL1 p₀),
        (coeFn_weightedL1ToL1 (p k)).trans (haeP k),
        (coeFn_weightedL1ToL1 p₀).trans haeP₀] with x hs hy1 hy0
      rw [hs, Pi.sub_apply, hy1, hy0, Real.norm_eq_abs]
    rw [hnorm_l1, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono (hi1.sub hi0).abs
      (((integrable_gaussianSmoothedPDF (P k) ha).sub
        (integrable_gaussianSmoothedPDF P₀ ha)).abs.const_mul B) fun x ↦ ?_)
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hg_bdd x)
      (abs_nonneg _)).trans_eq (mul_comm _ B)
  have hsum_lt : B * ‖weightedL1ToL1 (q k) - weightedL1ToL1 q₀‖ +
      B * ‖weightedL1ToL1 (p k) - weightedL1ToL1 p₀‖ < ε := by
    have hd := hN k hk
    rw [Real.dist_eq, add_zero, sub_zero,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hd
    have hmul : B * (‖weightedL1ToL1 (p k) - weightedL1ToL1 p₀‖ +
        ‖weightedL1ToL1 (q k) - weightedL1ToL1 q₀‖) < B * (ε / B) :=
      mul_lt_mul_of_pos_left hd hB_pos
    rw [mul_div_cancel₀ _ hB_pos.ne'] at hmul
    linarith
  rw [hsplit]
  exact (abs_add_le _ _).trans_lt ((add_le_add hterm1 hterm2).trans_lt hsum_lt)

/-- Continuity of
`(p, q) ↦ (diffEntropy (scaledConv (measureOfL1 (weightedL1ToL1 p))`
`(measureOfL1 (weightedL1ToL1 q)) lam)).toReal`
on `closedSmoothedTailClass a l ×ˢ closedSmoothedTailClass a l` for `a > 0`, `l R → 0`, and
`lam ∈ Set.Icc (-1) 1`. -/
theorem continuousOn_scaledConv_diffEntropyOfWeightedL1 {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) {lam : ℝ} (hlam : lam ∈ Set.Icc (-1 : ℝ) 1) :
    ContinuousOn (fun pq : WeightedL1 × WeightedL1 ↦
      (diffEntropy (scaledConv (measureOfL1 (weightedL1ToL1 pq.1))
        (measureOfL1 (weightedL1ToL1 pq.2)) lam)).toReal)
      (closedSmoothedTailClass a l ×ˢ closedSmoothedTailClass a l) := by
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_secondMoment_bound_smoothedTailClass ha hl
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u x₀ hux
  have hp_conv : Tendsto (fun k ↦ (u k).1.1) atTop (𝓝 x₀.1.1) :=
    (continuous_fst.comp continuous_subtype_val).tendsto x₀ |>.comp hux
  have hq_conv : Tendsto (fun k ↦ (u k).1.2) atTop (𝓝 x₀.1.2) :=
    (continuous_snd.comp continuous_subtype_val).tendsto x₀ |>.comp hux
  have hp_l1 : Tendsto (fun k ↦ ‖weightedL1ToL1 (u k).1.1 - weightedL1ToL1 x₀.1.1‖)
      atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (weightedL1ToL1.continuous.tendsto x₀.1.1 |>.comp hp_conv)
  have hq_l1 : Tendsto (fun k ↦ ‖weightedL1ToL1 (u k).1.2 - weightedL1ToL1 x₀.1.2‖)
      atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (weightedL1ToL1.continuous.tendsto x₀.1.2 |>.comp hq_conv)
  have hsub_cl : closedSmoothedTailClass a l ⊆ smoothedTailClass a l := by
    rw [closedSmoothedTailClass_def]
    exact (isClosed_smoothedTailClass ha hl).closure_subset_iff.mpr Subset.rfl
  obtain ⟨P₀, hprobP₀, h2P₀, hmP₀, htP₀, haeP₀⟩ := mem_smoothedTailClass_iff.mp (hsub_cl x₀.2.1)
  obtain ⟨Q₀, hprobQ₀, h2Q₀, hmQ₀, htQ₀, haeQ₀⟩ := mem_smoothedTailClass_iff.mp (hsub_cl x₀.2.2)
  let _ := hprobP₀; let _ := hprobQ₀
  choose P hprobP h2P hmP htP haeP using fun k ↦ mem_smoothedTailClass_iff.mp (hsub_cl (u k).2.1)
  choose Q hprobQ h2Q hmQ htQ haeQ using fun k ↦ mem_smoothedTailClass_iff.mp (hsub_cl (u k).2.2)
  let R₀ : Measure ℝ := scaledConv P₀ Q₀ lam
  let R : ℕ → Measure ℝ := fun k ↦ scaledConv (P k) (Q k) lam
  have hR₀_prob : IsProbabilityMeasure R₀ := isProbabilityMeasure_scaledConv P₀ Q₀ lam
  have hR_prob (k : ℕ) : IsProbabilityMeasure (R k) := by
    let _ := hprobP k; let _ := hprobQ k; exact isProbabilityMeasure_scaledConv (P k) (Q k) lam
  have hR₀_2 : MemLp id 2 R₀ := memLp_id_two_scaledConv h2P₀ h2Q₀ lam
  have hR_2 (k : ℕ) : MemLp id 2 (R k) := by
    let _ := hprobP k; let _ := hprobQ k; exact memLp_id_two_scaledConv (h2P k) (h2Q k) lam
  have hR₀_mean : ∫ x, x ∂R₀ = 0 := by
    rw [integral_scaledConv h2P₀ h2Q₀ lam, hmP₀, hmQ₀]; ring
  have hR_mean (k : ℕ) : ∫ x, x ∂(R k) = 0 := by
    let _ := hprobP k; let _ := hprobQ k
    rw [integral_scaledConv (h2P k) (h2Q k) lam, hmP k, hmQ k]; ring
  have hR₀_sq : ∫ x, x ^ 2 ∂R₀ ≤ M₂ := by
    have hvar_eq : Var[id; R₀] = ∫ x, x ^ 2 ∂R₀ := by
      rw [variance_eq_integral measurable_id.aemeasurable]; simp only [id_eq]; rw [hR₀_mean]; simp
    have hvP : Var[id; P₀] = ∫ x, x ^ 2 ∂P₀ := by
      rw [variance_eq_integral measurable_id.aemeasurable]; simp only [id_eq]; rw [hmP₀]; simp
    have hvQ : Var[id; Q₀] = ∫ x, x ^ 2 ∂Q₀ := by
      rw [variance_eq_integral measurable_id.aemeasurable]; simp only [id_eq]; rw [hmQ₀]; simp
    rw [← hvar_eq, variance_scaledConv h2P₀ h2Q₀ hlam, hvP, hvQ]
    have h1 := hM₂ P₀ hprobP₀ h2P₀ hmP₀ htP₀
    have h2 := hM₂ Q₀ hprobQ₀ h2Q₀ hmQ₀ htQ₀
    have hlam_sq : 0 ≤ lam ^ 2 := sq_nonneg lam
    have h1m_sq : 0 ≤ 1 - lam ^ 2 := by nlinarith [hlam.1, hlam.2]
    nlinarith
  have hR_sq (k : ℕ) : ∫ x, x ^ 2 ∂(R k) ≤ M₂ := by
    let _ := hprobP k; let _ := hprobQ k
    have hvar_eq : Var[id; R k] = ∫ x, x ^ 2 ∂(R k) := by
      rw [variance_eq_integral measurable_id.aemeasurable]; simp only [id_eq]; rw [hR_mean k]; simp
    have hvP : Var[id; P k] = ∫ x, x ^ 2 ∂(P k) := by
      rw [variance_eq_integral measurable_id.aemeasurable]; simp only [id_eq]; rw [hmP k]; simp
    have hvQ : Var[id; Q k] = ∫ x, x ^ 2 ∂(Q k) := by
      rw [variance_eq_integral measurable_id.aemeasurable]; simp only [id_eq]; rw [hmQ k]; simp
    rw [← hvar_eq, variance_scaledConv (h2P k) (h2Q k) hlam, hvP, hvQ]
    have h1 := hM₂ (P k) (hprobP k) (h2P k) (hmP k) (htP k)
    have h2 := hM₂ (Q k) (hprobQ k) (h2Q k) (hmQ k) (htQ k)
    have hlam_sq : 0 ≤ lam ^ 2 := sq_nonneg lam
    have h1m_sq : 0 ≤ 1 - lam ^ 2 := by nlinarith [hlam.1, hlam.2]
    nlinarith
  have hsc_eq₀ : scaledConv (measureOfL1 (weightedL1ToL1 x₀.1.1))
      (measureOfL1 (weightedL1ToL1 x₀.1.2)) lam = R₀ ∗ gaussianReal 0 a.toNNReal := by
    have hm1 : measureOfL1 (weightedL1ToL1 x₀.1.1) = P₀ ∗ gaussianReal 0 a.toNNReal :=
      (measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 x₀.1.1).trans haeP₀)).trans
        (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
    have hm2 : measureOfL1 (weightedL1ToL1 x₀.1.2) = Q₀ ∗ gaussianReal 0 a.toNNReal :=
      (measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 x₀.1.2).trans haeQ₀)).trans
        (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
    rw [hm1, hm2, scaledConv_conv_gaussianReal P₀ Q₀ hlam a.toNNReal]
  have hsc_eq (k : ℕ) : scaledConv (measureOfL1 (weightedL1ToL1 (u k).1.1))
      (measureOfL1 (weightedL1ToL1 (u k).1.2)) lam = R k ∗ gaussianReal 0 a.toNNReal := by
    let _ := hprobP k; let _ := hprobQ k
    have hm1 : measureOfL1 (weightedL1ToL1 (u k).1.1) = P k ∗ gaussianReal 0 a.toNNReal :=
      (measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 (u k).1.1).trans (haeP k))).trans
        (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
    have hm2 : measureOfL1 (weightedL1ToL1 (u k).1.2) = Q k ∗ gaussianReal 0 a.toNNReal :=
      (measureOfL1_eq_withDensity_of_ae_eq ((coeFn_weightedL1ToL1 (u k).1.2).trans (haeQ k))).trans
        (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
    rw [hm1, hm2, scaledConv_conv_gaussianReal (P k) (Q k) hlam a.toNNReal]
  have hweak_conv : Tendsto (fun k ↦ (R k ∗ gaussianReal 0 a.toNNReal).toProbabilityMeasure)
      atTop (𝓝 (R₀ ∗ gaussianReal 0 a.toNNReal).toProbabilityMeasure) :=
    @tendsto_scaledConv_toProbabilityMeasure a ha lam hlam x₀.1.1 x₀.1.2 P₀ Q₀
      hprobP₀ hprobQ₀ haeP₀ haeQ₀ (fun k ↦ (u k).1.1) (fun k ↦ (u k).1.2) P Q
      hprobP hprobQ haeP haeQ hp_l1 hq_l1
  have hR_weak : Tendsto (fun k ↦ (R k).toProbabilityMeasure) atTop (𝓝 R₀.toProbabilityMeasure) :=
    tendsto_of_conv_gaussianReal_tendsto hM₂_nn hR_2 hR_sq hweak_conv
  let l_R : ℝ → ℝ := fun r ↦ if r < 2 then M₂ + a + 1 else (4 + 4 * (M₂ + a)) * l (r / 2)
  have hl_R : Tendsto l_R atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ (4 + 4 * (M₂ + a)) * l (r / 2)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply, id_eq] using
        (hl.comp (tendsto_id.atTop_div_const two_pos)).const_mul _
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr
    simp [l_R, not_lt.mpr hr]
  have htail_R₀ : ∀ r > 0, tailSecondMoment (R₀ ∗ gaussianReal 0 a.toNNReal) r ≤ l_R r :=
    fun r _ ↦ by
    by_cases hr2 : r < 2
    · simp only [l_R, hr2, ↓reduceIte]
      exact tailSecondMoment_conv_gaussianReal_le_of_lt_two ha hR₀_2 hR₀_mean hR₀_sq r
    · simp only [l_R, hr2, ↓reduceIte]
      dsimp only [R₀]
      rw [← scaledConv_conv_gaussianReal P₀ Q₀ hlam a.toNNReal]
      exact tailSecondMoment_scaledConv_le
        (memLp_id_two_conv h2P₀ (memLp_id_two_gaussianReal a.toNNReal))
        (memLp_id_two_conv h2Q₀ (memLp_id_two_gaussianReal a.toNNReal))
        ((integral_id_conv_gaussianReal h2P₀ a.toNNReal).trans hmP₀)
        ((integral_id_conv_gaussianReal h2Q₀ a.toNNReal).trans hmQ₀) hlam (by positivity)
        (secondMoment_conv_gaussianReal_le ha h2P₀ hmP₀ (hM₂ P₀ hprobP₀ h2P₀ hmP₀ htP₀))
        (secondMoment_conv_gaussianReal_le ha h2Q₀ hmQ₀ (hM₂ Q₀ hprobQ₀ h2Q₀ hmQ₀ htQ₀))
        (htP₀ (r / 2) (by linarith)) (htQ₀ (r / 2) (by linarith)) (not_lt.mp hr2)
  have htail_R (k : ℕ) : ∀ r > 0, tailSecondMoment (R k ∗ gaussianReal 0 a.toNNReal) r ≤ l_R r :=
    fun r _ ↦ by
    let _ := hprobP k; let _ := hprobQ k
    by_cases hr2 : r < 2
    · simp only [l_R, hr2, ↓reduceIte]
      exact tailSecondMoment_conv_gaussianReal_le_of_lt_two ha (hR_2 k) (hR_mean k) (hR_sq k) r
    · simp only [l_R, hr2, ↓reduceIte]
      dsimp only [R]
      rw [← scaledConv_conv_gaussianReal (P k) (Q k) hlam a.toNNReal]
      exact tailSecondMoment_scaledConv_le
        (memLp_id_two_conv (h2P k) (memLp_id_two_gaussianReal a.toNNReal))
        (memLp_id_two_conv (h2Q k) (memLp_id_two_gaussianReal a.toNNReal))
        ((integral_id_conv_gaussianReal (h2P k) a.toNNReal).trans (hmP k))
        ((integral_id_conv_gaussianReal (h2Q k) a.toNNReal).trans (hmQ k)) hlam (by positivity)
        (secondMoment_conv_gaussianReal_le ha (h2P k) (hmP k)
          (hM₂ (P k) (hprobP k) (h2P k) (hmP k) (htP k)))
        (secondMoment_conv_gaussianReal_le ha (h2Q k) (hmQ k)
          (hM₂ (Q k) (hprobQ k) (h2Q k) (hmQ k) (htQ k)))
        (htP k (r / 2) (by linarith)) (htQ k (r / 2) (by linarith)) (not_lt.mp hr2)
  let p₀ : WeightedL1 := smoothedPDFWeightedL1 R₀ hR₀_2 ha
  let p_k : ℕ → WeightedL1 := fun k ↦ by
    let _ := hprobP k; let _ := hprobQ k; exact smoothedPDFWeightedL1 (R k) (hR_2 k) ha
  have hp₀_mem : p₀ ∈ closedSmoothedTailClass a l_R :=
    subset_closedSmoothedTailClass a l_R
      (smoothedPDFWeightedL1_mem_smoothedTailClass R₀ hR₀_2 hR₀_mean ha htail_R₀)
  have hpk_mem (k : ℕ) : p_k k ∈ closedSmoothedTailClass a l_R := by
    let _ := hprobP k; let _ := hprobQ k
    exact subset_closedSmoothedTailClass a l_R
      (smoothedPDFWeightedL1_mem_smoothedTailClass (R k) (hR_2 k) (hR_mean k) ha (htail_R k))
  have hp_norm : Tendsto (fun k ↦ ‖p_k k - p₀‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R_ε, hR_ε⟩ := Metric.tendsto_atTop.mp hl_R (ε / 12) (by positivity)
    let R_cut : ℝ := max R_ε 1
    have hR_ge1 : 1 ≤ R_cut := le_max_right _ _
    have hR_pos : 0 < R_cut := one_pos.trans_le hR_ge1
    have hlR_lt : l_R R_cut < ε / 12 := by
      have hd := hR_ε R_cut (le_max_left _ _)
      rw [Real.dist_eq, sub_zero] at hd; exact (le_abs_self _).trans_lt hd
    set S_R : Set ℝ := {y : ℝ | R_cut ≤ |y|}
    have hS_R : MeasurableSet S_R := measurableSet_le measurable_const continuous_abs.measurable
    have hcompl_eq : S_Rᶜ = Ioo (-R_cut) R_cut := by ext y; simp [S_R, not_le, abs_lt]
    let q_k : ℕ → ℝ → ℝ := fun k ↦ gaussianSmoothedPDF (R k) a
    let q₀ : ℝ → ℝ := gaussianSmoothedPDF R₀ a
    have hq_cont (k : ℕ) : Continuous (q_k k) := by
      let _ := hprobP k; let _ := hprobQ k
      exact continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_gaussianSmoothedPDF (R k) ha y).continuousAt
    have hq₀_cont : Continuous q₀ :=
      continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_gaussianSmoothedPDF R₀ ha y).continuousAt
    have hpt_lim (y : ℝ) : Tendsto (fun k ↦ q_k k y) atTop (𝓝 (q₀ y)) := by
      have hcont : Continuous (fun x : ℝ ↦ gaussianPDFReal x a.toNNReal y) := by
        simp_rw [gaussianPDFReal_toNNReal_of_pos ha]; fun_prop
      have hbdd : ∀ x : ℝ, ‖gaussianPDFReal x a.toNNReal y‖ ≤ (Real.sqrt (2 * Real.pi * a))⁻¹ :=
        fun x ↦ by
          rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _),
            gaussianPDFReal_toNNReal_of_pos ha]
          exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      have hweak_f := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hR_weak)
        (BoundedContinuousFunction.ofNormedAddCommGroup _ hcont _ hbdd)
      simpa [q_k, q₀, gaussianSmoothedPDF_def] using hweak_f
    have hinner_lim : Tendsto (fun k ↦ ∫ y in Ioo (-R_cut) R_cut, (1 + y ^ 2) * |q_k k y - q₀ y|)
        atTop (𝓝 0) := by
      have hlim :=
        tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioo (-R_cut) R_cut))
        (F := fun k y ↦ (1 + y ^ 2) * |q_k k y - q₀ y|)
        (bound := fun _ ↦ (1 + R_cut ^ 2) * (2 * (Real.sqrt (2 * Real.pi * a))⁻¹))
        (fun k ↦ (by have _ := hq_cont k; fun_prop :
          Continuous fun y ↦ (1 + y ^ 2) * |q_k k y - q₀ y|).aestronglyMeasurable)
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (fun k ↦ (ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ by
          let _ := hprobP k; let _ := hprobQ k
          rw [Real.norm_of_nonneg (by positivity)]
          have hy2 : 1 + y ^ 2 ≤ 1 + R_cut ^ 2 := by
            have hsq : y ^ 2 ≤ R_cut ^ 2 := by
              rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le 2
            linarith
          have habs_q : |q_k k y - q₀ y| ≤ 2 * (Real.sqrt (2 * Real.pi * a))⁻¹ := by
            have htri := abs_sub (q_k k y) (q₀ y)
            rw [abs_of_pos (gaussianSmoothedPDF_pos (R k) ha y),
              abs_of_pos (gaussianSmoothedPDF_pos R₀ ha y)] at htri
            linarith [gaussianSmoothedPDF_le (R k) ha y, gaussianSmoothedPDF_le R₀ ha y]
          exact mul_le_mul hy2 habs_q (abs_nonneg _) (by positivity))
        (ae_of_all _ fun y ↦ by
          have hpt := (((hpt_lim y).sub_const (q₀ y)).abs.const_mul (1 + y ^ 2))
          simpa using hpt)
      simpa only [integral_zero] using hlim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hinner_lim (ε / 3) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    let _ := hprobP k; let _ := hprobQ k
    have hdiff_int : Integrable (fun y ↦ (1 + y ^ 2) * |q_k k y - q₀ y|) volume :=
      ((integrable_one_add_sq_mul_gaussianSmoothedPDF (R k) (hR_2 k) ha).add
        (integrable_one_add_sq_mul_gaussianSmoothedPDF R₀ hR₀_2 ha)).mono'
        (by have _ := hq_cont k; fun_prop :
          Continuous fun y ↦ (1 + y ^ 2) * |q_k k y - q₀ y|).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
          have htri := abs_sub (q_k k y) (q₀ y)
          rw [abs_of_pos (gaussianSmoothedPDF_pos (R k) ha y),
            abs_of_pos (gaussianSmoothedPDF_pos R₀ ha y)] at htri
          nlinarith [sq_nonneg y])
    have htail_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (h2μ : MemLp id 2 μ)
        (hmμ : ∫ x, x ∂μ = 0) :
        tailSecondMoment (μ ∗ gaussianReal 0 a.toNNReal) R_cut =
          ∫ y in S_R, y ^ 2 * gaussianSmoothedPDF μ a y := by
      have hm_conv : ∫ z, z ∂(μ ∗ gaussianReal 0 a.toNNReal) = 0 :=
        (integral_id_conv_gaussianReal h2μ a.toNNReal).trans hmμ
      rw [tailSecondMoment_def, hm_conv]
      simp only [sub_zero]
      rw [conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha]
      change ∫ y in S_R, y ^ 2 ∂(volume.withDensity fun y ↦
        ENNReal.ofReal (gaussianSmoothedPDF μ a y)) = _
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (hs := hS_R)
          (continuous_iff_continuousAt.mpr fun y ↦
            (hasDerivAt_gaussianSmoothedPDF μ ha y).continuousAt).measurable.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun hS_R fun y _ ↦ ?_
      rw [ENNReal.toReal_ofReal (gaussianSmoothedPDF_pos μ ha y).le, smul_eq_mul, mul_comm]
    have houter : ∫ y in S_R, (1 + y ^ 2) * |q_k k y - q₀ y| ≤ 4 * l_R R_cut := by
      have hi_k : IntegrableOn (fun y ↦ y ^ 2 * q_k k y) S_R volume :=
        (integrable_sq_mul_gaussianSmoothedPDF (R k) (hR_2 k) ha).integrableOn
      have hi_0 : IntegrableOn (fun y ↦ y ^ 2 * q₀ y) S_R volume :=
        (integrable_sq_mul_gaussianSmoothedPDF R₀ hR₀_2 ha).integrableOn
      calc ∫ y in S_R, (1 + y ^ 2) * |q_k k y - q₀ y|
        _ ≤ ∫ y in S_R, (2 * (y ^ 2 * q_k k y) + 2 * (y ^ 2 * q₀ y)) :=
            setIntegral_mono_on hdiff_int.integrableOn
              (((hi_k.const_mul 2).add (hi_0.const_mul 2)).congr (ae_of_all _ fun _ ↦ rfl)) hS_R
              fun y hy ↦ by
                have hy2 : 1 ≤ y ^ 2 := by
                  rw [← sq_abs y]; simpa using pow_le_pow_left₀ zero_le_one (hR_ge1.trans hy) 2
                have htri := abs_sub (q_k k y) (q₀ y)
                rw [abs_of_pos (gaussianSmoothedPDF_pos (R k) ha y),
                  abs_of_pos (gaussianSmoothedPDF_pos R₀ ha y)] at htri
                nlinarith [gaussianSmoothedPDF_pos (R k) ha y, gaussianSmoothedPDF_pos R₀ ha y]
        _ = 2 * tailSecondMoment (R k ∗ gaussianReal 0 a.toNNReal) R_cut +
              2 * tailSecondMoment (R₀ ∗ gaussianReal 0 a.toNNReal) R_cut := by
            rw [integral_add (hi_k.const_mul 2) (hi_0.const_mul 2), integral_const_mul,
              integral_const_mul, htail_eq (R k) (hR_2 k) (hR_mean k),
              htail_eq R₀ hR₀_2 hR₀_mean]
        _ ≤ 4 * l_R R_cut := by linarith [htail_R k R_cut hR_pos, htail_R₀ R_cut hR_pos]
    have hnorm_eq : ‖p_k k - p₀‖ = ∫ y, (1 + y ^ 2) * |q_k k y - q₀ y| := by
      rw [norm_weightedL1_sub_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_smoothedPDFWeightedL1 (R k) (hR_2 k) ha,
        coeFn_smoothedPDFWeightedL1 R₀ hR₀_2 ha] with y hy1 hy0
      rw [hy1, hy0]
    have hinner := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)] at hinner
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hnorm_eq,
      ← integral_add_compl hS_R hdiff_int, hcompl_eq]
    linarith
  have hp_tendsto : Tendsto (fun k ↦ (⟨p_k k, hpk_mem k⟩ : closedSmoothedTailClass a l_R))
      atTop (𝓝 ⟨p₀, hp₀_mem⟩) :=
    tendsto_subtype_rng.mpr (tendsto_iff_norm_sub_tendsto_zero.mpr hp_norm)
  have hcont_at := (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_diffEntropyOfWeightedL1 ha hl_R)).continuousAt (x := ⟨p₀, hp₀_mem⟩)
  have hgoal_lim := hcont_at.tendsto.comp hp_tendsto
  have hm_0 : measureOfL1 (weightedL1ToL1 p₀) = R₀ ∗ gaussianReal 0 a.toNNReal :=
    (measureOfL1_eq_withDensity_of_ae_eq
      ((coeFn_weightedL1ToL1 p₀).trans (coeFn_smoothedPDFWeightedL1 R₀ hR₀_2 ha))).trans
      (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
  dsimp only [Function.comp_def, Set.domRestrict_apply]
  rw [hsc_eq₀, ← hm_0]
  refine hgoal_lim.congr' ?_
  filter_upwards with k
  let _ := hprobP k; let _ := hprobQ k
  have hm_k : measureOfL1 (weightedL1ToL1 (p_k k)) = R k ∗ gaussianReal 0 a.toNNReal :=
    (measureOfL1_eq_withDensity_of_ae_eq
      ((coeFn_weightedL1ToL1 (p_k k)).trans
        (coeFn_smoothedPDFWeightedL1 (R k) (hR_2 k) ha))).trans
      (conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha).symm
  dsimp only [Function.comp_def, Set.domRestrict_apply, diffEntropyOfWeightedL1]
  rw [hsc_eq k, hm_k]

end WeightedL1Entropy

end Papers.arxiv_2608_30579
