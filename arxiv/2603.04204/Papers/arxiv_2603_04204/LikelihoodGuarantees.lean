module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Razafindralambo, Rémy Sun, Frédéric
   Precioso, Damien Garreau, Pierre-Alexandre Mattei, "Beyond Mixtures and Products for Ensemble
   Aggregation: A Likelihood Perspective on Generalized Means", arXiv:2603.04204 (v1),
   https://arxiv.org/abs/2603.04204. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04204.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Likelihood Guarantees for Generalized Mean Aggregation

This module formalizes Section 2.1 (KL variational characterizations) and Sections 3.1–3.2 of
`arXiv:2603.04204v1`:

1. **Variational KL characterizations of canonical pooling** (Section 2.1, eqs. (2) and (4)):
   over positive probability densities `q`, the linear pool minimizes the average forward KL
   divergence `(1 / 2) * (KL(p₁ ‖ q) + KL(p₂ ‖ q))` with `μ`-a.e. uniqueness, and the
   multiplicative pool (Product-of-Experts) minimizes the average reverse KL divergence
   `(1 / 2) * (KL(q ‖ p₁) + KL(q ‖ p₂))` with `μ`-a.e. uniqueness.
2. **Well-definedness and normalizing constant bounds** (Proposition 3.1, eqs. (11)–(14)): for
   any `k ≥ 1` probability densities on `(X, μ)` and `r : EReal`, `Z_{k,r} ≤ Z_{k,+∞} ≤ k < ∞`;
   for positive densities, `Z_{k,r} > 0` and `p̊_{k,r} = M_{k,r} / Z_{k,r}` is a positive
   probability density; and for `r ≤ 1`, `Z_{k,r} ≤ 1` so `-log Z_{k,r} ≥ 0`.
3. **Wisdom of Crowds on Log-likelihood** (Theorem 3.1, eqs. (15)–(19)): for `0 ≤ r ≤ 1` and
   positive component densities, `log p̊_{k,r}(x) ≥ (1 / k) ∑ i, log p^(i)(x)` everywhere.

## Main declarations

- `densityPowerMean_le_sum`, `integrable_densityPowerMean`, `densityPowerMeanNorm_le_top`,
  `lintegral_densityPowerMean_lt_top`, `densityPowerMeanNorm_le_card`, `densityPowerMeanNorm_pos`,
  `isPosProbDensity_normDensityPowerMean`, `isPosProbDensity_multiplicativePool`:
  well-definedness and finiteness of `Z_{k,r}` and `p̊_{k,r}` for all `r : EReal`.
- `densityPowerMeanNorm_le_one`, `neg_log_densityPowerMeanNorm_nonneg`: normalization bound
  `Z_{k,r} ≤ 1` and `-log Z_{k,r} ≥ 0` for `r ≤ 1`.
- `linearPool_minimizes_forward_kl`, `linearPool_forward_kl_eq_iff`,
  `multiplicativePool_minimizes_reverse_kl`, `multiplicativePool_reverse_kl_eq_iff`: variational
  KL optimality and `μ`-a.e. uniqueness for linear and multiplicative pooling.
- `log_normDensityPowerMean_ge_avg_sub_log_norm`, `wisdomOfCrowds_logLikelihood`,
  `likelihoodGuarantees_nondegenerate_witness`: log-likelihood lower bounds and joint witness.

## Source correspondence

From `uai2026-template.tex` (`arXiv:2603.04204v1`):

- Section 2.1 (`\label{section: canonical examples}`, eqs. (2), (4)):
  `linearPool_minimizes_forward_kl`, `linearPool_forward_kl_eq_iff`,
  `multiplicativePool_minimizes_reverse_kl`, `multiplicativePool_reverse_kl_eq_iff`.
- Section 3.1, Proposition 3.1 (`\label{proposition: generalized p-mean well defined}`,
  eqs. (11)–(14)): `integrable_densityPowerMean`, `densityPowerMeanNorm_le_top`,
  `lintegral_densityPowerMean_lt_top`, `densityPowerMeanNorm_le_card`, `densityPowerMeanNorm_pos`,
  `isPosProbDensity_normDensityPowerMean`, `densityPowerMeanNorm_le_one`,
  `neg_log_densityPowerMeanNorm_nonneg`.
- Section 3.2, Theorem 3.1 (`\label{theorem: log-likelihood inequality}`, eqs. (15)–(19)):
  `log_normDensityPowerMean_ge_avg_sub_log_norm`, `wisdomOfCrowds_logLikelihood`.
-/

public section

open Filter Finset MeasureTheory PaperLib
open scoped ENNReal

namespace Papers.arxiv_2603_04204

section WellDefinedness

variable {X : Type*} [MeasurableSpace X]

/-- Pointwise domination of `densityPowerMean` by the sum of nonnegative component densities. -/
theorem densityPowerMean_le_sum {μ : Measure X} (r : EReal) {k : ℕ} (hk : 0 < k)
    {p : Fin k → X → ℝ} (hp : ∀ i, IsProbDensity μ (p i)) (x : X) :
    densityPowerMean r hk p x ≤ ∑ i : Fin k, p i x := by
  rw [densityPowerMean_apply]
  exact Real.powerMean_le_sum_of_nonneg r hk fun i ↦ (hp i).nonneg x

private lemma finset_sum_integrable {μ : Measure X} {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_eq {μ : Measure X} {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (finset_sum_integrable s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Integrability of the unnormalized generalized power mean `M_{k,r}` of `k ≥ 1` probability
densities for every extended real order `r : EReal` (Proposition 3.1). -/
theorem integrable_densityPowerMean {μ : Measure X} (r : EReal) {k : ℕ} (hk : 0 < k)
    {p : Fin k → X → ℝ} (hp : ∀ i, IsProbDensity μ (p i)) :
    Integrable (densityPowerMean r hk p) μ := by
  have hsum_int : Integrable (fun x ↦ ∑ i : Fin k, p i x) μ :=
    finset_sum_integrable Finset.univ fun i _ ↦ (hp i).integrable
  have hmeas : AEStronglyMeasurable (densityPowerMean r hk p) μ :=
    (measurable_densityPowerMean r hk fun i ↦ (hp i).measurable).aestronglyMeasurable
  refine hsum_int.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (densityPowerMean_nonneg r hk (fun i y ↦ (hp i).nonneg y) x)]
  exact densityPowerMean_le_sum r hk hp x

/-- Monotonicity bound `Z_{k,r} ≤ Z_{k,+∞}` on the normalizing constant for every extended real
order `r : EReal` (Proposition 3.1, eq. (12)). -/
theorem densityPowerMeanNorm_le_top {μ : Measure X} (r : EReal) {k : ℕ} (hk : 0 < k)
    {p : Fin k → X → ℝ} (hp : ∀ i, IsProbDensity μ (p i)) :
    densityPowerMeanNorm μ r hk p ≤ densityPowerMeanNorm μ ⊤ hk p := by
  rw [densityPowerMeanNorm_def, densityPowerMeanNorm_def]
  refine integral_mono (integrable_densityPowerMean r hk hp)
    (integrable_densityPowerMean ⊤ hk hp) fun x ↦ ?_
  simp only [densityPowerMean_apply]
  exact Real.powerMean_le_top r hk fun i ↦ (hp i).nonneg x

/-- Finiteness of the Lebesgue integral `∫⁻ x, ENNReal.ofReal (M_{k,r}(x)) ∂μ < ⊤` for every
extended real order `r : EReal` (Proposition 3.1, eq. (11)). -/
theorem lintegral_densityPowerMean_lt_top {μ : Measure X} (r : EReal) {k : ℕ} (hk : 0 < k)
    {p : Fin k → X → ℝ} (hp : ∀ i, IsProbDensity μ (p i)) :
    ∫⁻ x, ENNReal.ofReal (densityPowerMean r hk p x) ∂μ < ⊤ := by
  have hfin := (integrable_densityPowerMean r hk hp).hasFiniteIntegral
  have heq : (fun x ↦ ENNReal.ofReal (densityPowerMean r hk p x)) =
      fun x ↦ ‖densityPowerMean r hk p x‖ₑ := by
    ext x
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (densityPowerMean_nonneg r hk (fun i y ↦ (hp i).nonneg y) x)]
  rwa [heq]

/-- Finiteness bound `Z_{k,r} ≤ k` on the normalizing constant for every extended real order
`r : EReal` (Proposition 3.1, eqs. (12)–(13)). -/
theorem densityPowerMeanNorm_le_card {μ : Measure X} (r : EReal) {k : ℕ} (hk : 0 < k)
    {p : Fin k → X → ℝ} (hp : ∀ i, IsProbDensity μ (p i)) :
    densityPowerMeanNorm μ r hk p ≤ k := by
  have hsum_int : Integrable (fun x ↦ ∑ i : Fin k, p i x) μ :=
    finset_sum_integrable Finset.univ fun i _ ↦ (hp i).integrable
  rw [densityPowerMeanNorm_def]
  calc ∫ x, densityPowerMean r hk p x ∂μ
      ≤ ∫ x, ∑ i : Fin k, p i x ∂μ :=
        integral_mono (integrable_densityPowerMean r hk hp) hsum_int
          (densityPowerMean_le_sum r hk hp)
    _ = ∑ i : Fin k, ∫ x, p i x ∂μ :=
        integral_finset_sum_eq Finset.univ fun i _ ↦ (hp i).integrable
    _ = ∑ _i : Fin k, (1 : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ (hp i).integral_eq_one
    _ = k := by simp

/-- Strict positivity `0 < Z_{k,r}` of the normalizing constant when all `k ≥ 1` component
densities are strictly positive (Proposition 3.1). -/
theorem densityPowerMeanNorm_pos {μ : Measure X} (r : EReal) {k : ℕ} (hk : 0 < k)
    {p : Fin k → X → ℝ} (hp : ∀ i, IsPosProbDensity μ (p i)) :
    0 < densityPowerMeanNorm μ r hk p := by
  have hp' : ∀ i, IsProbDensity μ (p i) := fun i ↦ (hp i).isProbDensity
  have hnonneg : 0 ≤ᶠ[ae μ] densityPowerMean r hk p :=
    Eventually.of_forall fun x ↦ densityPowerMean_nonneg r hk (fun i y ↦ (hp' i).nonneg y) x
  rw [densityPowerMeanNorm_def,
    integral_pos_iff_support_of_nonneg_ae hnonneg (integrable_densityPowerMean r hk hp')]
  have hsupp : Function.support (densityPowerMean r hk p) = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (densityPowerMean_pos r hk (fun i y ↦ (hp i).pos y) x).ne'
  rw [hsupp]
  exact pos_iff_ne_zero.mpr
    (Measure.measure_univ_ne_zero.mpr (hp' ⟨0, hk⟩).measure_ne_zero)

/-- For any `k ≥ 1` positive probability densities and any extended real order `r : EReal`,
the normalized generalized power mean `p̊_{k,r}` is a positive probability density
(Proposition 3.1). -/
theorem isPosProbDensity_normDensityPowerMean {μ : Measure X} (r : EReal) {k : ℕ} (hk : 0 < k)
    {p : Fin k → X → ℝ} (hp : ∀ i, IsPosProbDensity μ (p i)) :
    IsPosProbDensity μ (normDensityPowerMean μ r hk p) := by
  have hp' : ∀ i, IsProbDensity μ (p i) := fun i ↦ (hp i).isProbDensity
  have hZ_pos : 0 < densityPowerMeanNorm μ r hk p := densityPowerMeanNorm_pos r hk hp
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [normDensityPowerMean_def]
    exact (measurable_densityPowerMean r hk fun i ↦ (hp' i).measurable).div_const _
  · intro x
    rw [normDensityPowerMean_apply]
    exact div_nonneg (densityPowerMean_nonneg r hk (fun i y ↦ (hp' i).nonneg y) x) hZ_pos.le
  · simp_rw [normDensityPowerMean_apply]
    rw [integral_div, ← densityPowerMeanNorm_def, div_self hZ_pos.ne']
  · intro x
    rw [normDensityPowerMean_apply]
    exact div_pos (densityPowerMean_pos r hk (fun i y ↦ (hp i).pos y) x) hZ_pos

/-- For any two positive probability densities `p₁, p₂` on `(X, μ)`, their multiplicative pool
(Product-of-Experts) `multiplicativePool μ p₁ p₂` is a positive probability density (Section 2.1,
eq. (3)). -/
theorem isPosProbDensity_multiplicativePool {μ : Measure X} {p₁ p₂ : X → ℝ}
    (hp₁ : IsPosProbDensity μ p₁) (hp₂ : IsPosProbDensity μ p₂) :
    IsPosProbDensity μ (multiplicativePool μ p₁ p₂) := by
  have hp : ∀ i : Fin 2, IsPosProbDensity μ (![p₁, p₂] i) := fun i ↦ by
    fin_cases i <;> assumption
  rw [← normDensityPowerMean_two_zero]
  exact isPosProbDensity_normDensityPowerMean 0 (by decide) hp

/-- Normalization bound `Z_{k,r} ≤ 1` for all extended real orders `r ≤ 1`
(Proposition 3.1, eq. (14)). -/
theorem densityPowerMeanNorm_le_one {μ : Measure X} {r : EReal} (hr : r ≤ 1) {k : ℕ} (hk : 0 < k)
    {p : Fin k → X → ℝ} (hp : ∀ i, IsProbDensity μ (p i)) :
    densityPowerMeanNorm μ r hk p ≤ 1 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h1_eq : densityPowerMean 1 hk p = fun x ↦ (1 / (k : ℝ)) * ∑ i : Fin k, p i x := by
    ext x
    simp [densityPowerMean_apply, Real.powerMean_one]
  have h1_int : Integrable (densityPowerMean 1 hk p) μ :=
    integrable_densityPowerMean 1 hk hp
  have h1_integral : ∫ x, densityPowerMean 1 hk p x ∂μ = 1 := by
    rw [h1_eq, integral_const_mul,
      integral_finset_sum_eq Finset.univ fun i _ ↦ (hp i).integrable]
    simp_rw [fun i ↦ (hp i).integral_eq_one]
    simp [hk_ne]
  rw [densityPowerMeanNorm_def, ← h1_integral]
  refine integral_mono (integrable_densityPowerMean r hk hp) h1_int fun x ↦ ?_
  simp only [densityPowerMean_apply]
  exact Real.powerMean_le_powerMean_of_nonneg hr hk fun i ↦ (hp i).nonneg x

/-- Nonnegativity `-log Z_{k,r} ≥ 0` of the normalization log-bonus for positive probability
densities whenever `r ≤ 1` (Section 3.1, discussion after eq. (14)). -/
theorem neg_log_densityPowerMeanNorm_nonneg {μ : Measure X} {r : EReal} (hr : r ≤ 1) {k : ℕ}
    (hk : 0 < k) {p : Fin k → X → ℝ} (hp : ∀ i, IsPosProbDensity μ (p i)) :
    0 ≤ -Real.log (densityPowerMeanNorm μ r hk p) := by
  have hZ_pos : 0 < densityPowerMeanNorm μ r hk p := densityPowerMeanNorm_pos r hk hp
  have hZ_le : densityPowerMeanNorm μ r hk p ≤ 1 :=
    densityPowerMeanNorm_le_one hr hk fun i ↦ (hp i).isProbDensity
  have hlog_le : Real.log (densityPowerMeanNorm μ r hk p) ≤ 0 :=
    Real.log_nonpos hZ_pos.le hZ_le
  linarith

end WellDefinedness

section VariationalKL

variable {X : Type*} [MeasurableSpace X]

private lemma kl_pointwise_nonneg_and_eq_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ a * Real.log (a / b) - (a - b) ∧ (a * Real.log (a / b) - (a - b) = 0 ↔ a = b) := by
  have hdiv : 0 < b / a := div_pos hb ha
  have hlog_neg : Real.log (b / a) = -Real.log (a / b) := by
    rw [Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne', neg_sub]
  have harith : a * (b / a - 1) = b - a := by field_simp
  refine ⟨?_, ⟨fun heq ↦ ?_, fun heq ↦ by subst heq; simp [ha.ne']⟩⟩
  · have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hdiv) ha.le
    rw [hlog_neg, harith, mul_neg] at hmul
    linarith
  · by_contra hne
    have hlt :=
      Real.log_lt_sub_one_of_pos hdiv (fun h ↦ hne ((div_eq_one_iff_eq ha.ne').mp h).symm)
    have hmul := mul_lt_mul_of_pos_left hlt ha
    rw [hlog_neg, harith, mul_neg] at hmul
    linarith

private lemma kl_integral_nonneg_and_eq_iff {μ : Measure X} {u v : X → ℝ}
    (hu : IsPosProbDensity μ u) (hv : IsPosProbDensity μ v)
    (huv : Integrable (fun x ↦ u x * Real.log (u x / v x)) μ) :
    0 ≤ ∫ x, u x * Real.log (u x / v x) ∂μ ∧
      (∫ x, u x * Real.log (u x / v x) ∂μ = 0 ↔ u =ᵐ[μ] v) := by
  let f : X → ℝ := fun x ↦ u x * Real.log (u x / v x) - (u x - v x)
  have hf_nonneg : ∀ x, 0 ≤ f x :=
    fun x ↦ (kl_pointwise_nonneg_and_eq_iff (hu.pos x) (hv.pos x)).1
  have hsub1 : ∫ x, (u x * Real.log (u x / v x) - (u x - v x)) ∂μ =
      ∫ x, u x * Real.log (u x / v x) ∂μ - ∫ x, (u x - v x) ∂μ :=
    integral_sub huv (hu.isProbDensity.integrable.sub hv.isProbDensity.integrable)
  have hsub2 : ∫ x, (u x - v x) ∂μ = ∫ x, u x ∂μ - ∫ x, v x ∂μ :=
    integral_sub hu.isProbDensity.integrable hv.isProbDensity.integrable
  have hf_int_eq : ∫ x, f x ∂μ = ∫ x, u x * Real.log (u x / v x) ∂μ := by
    dsimp only [f]
    rw [hsub1, hsub2, hu.isProbDensity.integral_eq_one, hv.isProbDensity.integral_eq_one,
      sub_self, sub_zero]
  refine ⟨hf_int_eq ▸ integral_nonneg hf_nonneg, ?_⟩
  rw [← hf_int_eq, integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf_nonneg)
    (huv.sub (hu.isProbDensity.integrable.sub hv.isProbDensity.integrable))]
  simp only [EventuallyEq, Pi.zero_apply, ae_iff]
  have hset : {x | ¬f x = 0} = {x | ¬u x = v x} := by
    ext x; simp only [Set.mem_ofPred_eq, not_iff_not]
    exact (kl_pointwise_nonneg_and_eq_iff (hu.pos x) (hv.pos x)).2
  rw [hset]

private lemma abs_mul_log_div_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a < 2 * b) :
    |a * Real.log (a / b)| ≤ a * Real.log 2 + b := by
  rw [abs_mul, abs_of_pos ha]
  rcases le_total 1 (a / b) with hge | hle
  · have hlog_le : Real.log (a / b) ≤ Real.log 2 :=
      Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).mpr hab.le)
    rw [abs_of_nonneg (Real.log_nonneg hge)]
    linarith [mul_le_mul_of_nonneg_left hlog_le ha.le]
  · rw [abs_of_nonpos (Real.log_nonpos (div_pos ha hb).le hle), ← Real.log_inv, inv_div]
    have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
    have harith : a * (b / a - 1) = b - a := by field_simp
    rw [harith] at hmul
    have hlog2 : 0 ≤ a * Real.log 2 := mul_nonneg ha.le (Real.log_nonneg (by norm_num))
    linarith

private lemma integrable_mul_log_div_linearPool {μ : Measure X} {p₁ p₂ : X → ℝ}
    (hp₁ : IsPosProbDensity μ p₁) (hp₂ : IsPosProbDensity μ p₂) :
    Integrable (fun x ↦ p₁ x * Real.log (p₁ x / linearPool p₁ p₂ x)) μ := by
  have hm : IsPosProbDensity μ (linearPool p₁ p₂) := isPosProbDensity_linearPool hp₁ hp₂
  refine ((hp₁.isProbDensity.integrable.mul_const (Real.log 2)).add
    hm.isProbDensity.integrable).mono'
    (hp₁.isProbDensity.measurable.mul
      (hp₁.isProbDensity.measurable.div hm.isProbDensity.measurable).log).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_mul_log_div_le (hp₁.pos x) (hm.pos x)
    (by simp only [linearPool_apply]; linarith [hp₂.pos x])

private lemma integral_half_kl_sum {μ : Measure X} {u₁ u₂ v₁ v₂ : X → ℝ}
    (h1 : Integrable (fun x ↦ u₁ x * Real.log (u₁ x / v₁ x)) μ)
    (h2 : Integrable (fun x ↦ u₂ x * Real.log (u₂ x / v₂ x)) μ) :
    ∫ x, (1 / 2 : ℝ) * (u₁ x * Real.log (u₁ x / v₁ x) + u₂ x * Real.log (u₂ x / v₂ x)) ∂μ =
      (1 / 2 : ℝ) * (∫ x, u₁ x * Real.log (u₁ x / v₁ x) ∂μ +
        ∫ x, u₂ x * Real.log (u₂ x / v₂ x) ∂μ) := by
  rw [integral_const_mul, integral_add h1 h2]

private lemma forward_kl_diff_eq {μ : Measure X} {p₁ p₂ q : X → ℝ}
    (hp₁ : IsPosProbDensity μ p₁) (hp₂ : IsPosProbDensity μ p₂) (hq : IsPosProbDensity μ q)
    (h1q : Integrable (fun x ↦ p₁ x * Real.log (p₁ x / q x)) μ)
    (h2q : Integrable (fun x ↦ p₂ x * Real.log (p₂ x / q x)) μ) :
    Integrable (fun x ↦ linearPool p₁ p₂ x * Real.log (linearPool p₁ p₂ x / q x)) μ ∧
      ∫ x, linearPool p₁ p₂ x * Real.log (linearPool p₁ p₂ x / q x) ∂μ =
        (1 / 2 : ℝ) * (∫ x, p₁ x * Real.log (p₁ x / q x) ∂μ +
            ∫ x, p₂ x * Real.log (p₂ x / q x) ∂μ) -
          (1 / 2 : ℝ) * (∫ x, p₁ x * Real.log (p₁ x / linearPool p₁ p₂ x) ∂μ +
            ∫ x, p₂ x * Real.log (p₂ x / linearPool p₁ p₂ x) ∂μ) := by
  let m := linearPool p₁ p₂
  have hm : IsPosProbDensity μ m := isPosProbDensity_linearPool hp₁ hp₂
  have h1m : Integrable (fun x ↦ p₁ x * Real.log (p₁ x / m x)) μ :=
    integrable_mul_log_div_linearPool hp₁ hp₂
  have h2m : Integrable (fun x ↦ p₂ x * Real.log (p₂ x / m x)) μ := by
    have hcomm : linearPool p₂ p₁ = m := by ext x; simp only [m, linearPool_apply, add_comm]
    have h := integrable_mul_log_div_linearPool hp₂ hp₁
    rwa [hcomm] at h
  have hpt : (fun x ↦ m x * Real.log (m x / q x)) = fun x ↦
      (1 / 2 : ℝ) * (p₁ x * Real.log (p₁ x / q x) + p₂ x * Real.log (p₂ x / q x)) -
        (1 / 2 : ℝ) * (p₁ x * Real.log (p₁ x / m x) + p₂ x * Real.log (p₂ x / m x)) := by
    ext x
    rw [Real.log_div (hm.pos x).ne' (hq.pos x).ne', Real.log_div (hp₁.pos x).ne' (hq.pos x).ne',
      Real.log_div (hp₂.pos x).ne' (hq.pos x).ne', Real.log_div (hp₁.pos x).ne' (hm.pos x).ne',
      Real.log_div (hp₂.pos x).ne' (hm.pos x).ne']
    simp only [m, linearPool_apply]
    ring
  refine ⟨by rw [hpt]; exact ((h1q.add h2q).const_mul _).sub ((h1m.add h2m).const_mul _), ?_⟩
  have hsub : ∫ x, ((1 / 2 : ℝ) * (p₁ x * Real.log (p₁ x / q x) + p₂ x * Real.log (p₂ x / q x)) -
      (1 / 2 : ℝ) * (p₁ x * Real.log (p₁ x / m x) + p₂ x * Real.log (p₂ x / m x))) ∂μ =
      ∫ x, (1 / 2 : ℝ) * (p₁ x * Real.log (p₁ x / q x) + p₂ x * Real.log (p₂ x / q x)) ∂μ -
      ∫ x, (1 / 2 : ℝ) * (p₁ x * Real.log (p₁ x / m x) + p₂ x * Real.log (p₂ x / m x)) ∂μ :=
    integral_sub ((h1q.add h2q).const_mul _) ((h1m.add h2m).const_mul _)
  rw [hpt, hsub, integral_half_kl_sum h1q h2q, integral_half_kl_sum h1m h2m]

/-- Linear pooling minimizes the average forward KL divergence `(1 / 2) * (KL(p₁ ‖ q) + KL(p₂ ‖ q))`
over all positive probability densities `q` with finite forward KL divergences (Section 2.1,
eq. (2)). -/
theorem linearPool_minimizes_forward_kl {μ : Measure X} {p₁ p₂ q : X → ℝ}
    (hp₁ : IsPosProbDensity μ p₁) (hp₂ : IsPosProbDensity μ p₂) (hq : IsPosProbDensity μ q)
    (h1q : Integrable (fun x ↦ p₁ x * Real.log (p₁ x / q x)) μ)
    (h2q : Integrable (fun x ↦ p₂ x * Real.log (p₂ x / q x)) μ) :
    (1 / 2 : ℝ) * (∫ x, p₁ x * Real.log (p₁ x / linearPool p₁ p₂ x) ∂μ +
        ∫ x, p₂ x * Real.log (p₂ x / linearPool p₁ p₂ x) ∂μ) ≤
      (1 / 2 : ℝ) * (∫ x, p₁ x * Real.log (p₁ x / q x) ∂μ +
        ∫ x, p₂ x * Real.log (p₂ x / q x) ∂μ) := by
  obtain ⟨hmq_int, hdiff⟩ := forward_kl_diff_eq hp₁ hp₂ hq h1q h2q
  have hnonneg := (kl_integral_nonneg_and_eq_iff (isPosProbDensity_linearPool hp₁ hp₂) hq hmq_int).1
  linarith

/-- Uniqueness of the forward KL minimizer: equality holds in `linearPool_minimizes_forward_kl` if
and only if `q =ᵐ[μ] linearPool p₁ p₂` (Section 2.1, eq. (2)). -/
theorem linearPool_forward_kl_eq_iff {μ : Measure X} {p₁ p₂ q : X → ℝ}
    (hp₁ : IsPosProbDensity μ p₁) (hp₂ : IsPosProbDensity μ p₂) (hq : IsPosProbDensity μ q)
    (h1q : Integrable (fun x ↦ p₁ x * Real.log (p₁ x / q x)) μ)
    (h2q : Integrable (fun x ↦ p₂ x * Real.log (p₂ x / q x)) μ) :
    (1 / 2 : ℝ) * (∫ x, p₁ x * Real.log (p₁ x / linearPool p₁ p₂ x) ∂μ +
        ∫ x, p₂ x * Real.log (p₂ x / linearPool p₁ p₂ x) ∂μ) =
      (1 / 2 : ℝ) * (∫ x, p₁ x * Real.log (p₁ x / q x) ∂μ +
        ∫ x, p₂ x * Real.log (p₂ x / q x) ∂μ) ↔
      q =ᵐ[μ] linearPool p₁ p₂ := by
  obtain ⟨hmq_int, hdiff⟩ := forward_kl_diff_eq hp₁ hp₂ hq h1q h2q
  have heq_iff := (kl_integral_nonneg_and_eq_iff (isPosProbDensity_linearPool hp₁ hp₂) hq hmq_int).2
  rw [hdiff, sub_eq_zero] at heq_iff
  exact ⟨fun h ↦ (heq_iff.mp h.symm).symm, fun h ↦ (heq_iff.mpr h.symm).symm⟩

private lemma sqrt_mul_abs_log_div_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) * |Real.log (b / a)| ≤ 2 * (a + b) := by
  set u := Real.sqrt (b / a)
  have hu : 0 < u := Real.sqrt_pos.mpr (div_pos hb ha)
  have hsq : u ^ 2 = b / a := Real.sq_sqrt (div_pos hb ha).le
  have hsqrt_ab : Real.sqrt (a * b) = a * u := by
    rw [show a * b = (a * u) ^ 2 by calc a * b = a ^ 2 * (b / a) := by field_simp
      _ = (a * u) ^ 2 := by rw [← hsq]; ring, Real.sqrt_sq (mul_pos ha hu).le]
  rw [hsqrt_ab, show Real.log (b / a) = 2 * Real.log u by rw [← hsq, Real.log_pow]; norm_num,
    abs_mul, abs_of_pos (by norm_num)]
  rcases le_total 1 u with hge | hle
  · rw [abs_of_nonneg (Real.log_nonneg hge)]
    have hmul := mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos hu).trans (sub_le_self u zero_le_one))
      (by positivity : 0 ≤ 2 * a * u)
    have hu2 : 2 * a * u * u = 2 * b := by rw [mul_assoc, mul_assoc, ← sq, hsq]; field_simp
    linarith
  · rw [abs_of_nonpos (Real.log_nonpos hu.le hle), ← Real.log_inv]
    have hmul := mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos (inv_pos.mpr hu)).trans (sub_le_self u⁻¹ zero_le_one))
      (by positivity : 0 ≤ 2 * a * u)
    have hinv : 2 * a * u * u⁻¹ = 2 * a := by field_simp
    linarith

private lemma integral_sqrt_mul_pos {μ : Measure X} {p₁ p₂ : X → ℝ}
    (hp₁ : IsPosProbDensity μ p₁) (hp₂ : IsPosProbDensity μ p₂) :
    0 < ∫ y, Real.sqrt (p₁ y * p₂ y) ∂μ := by
  have hp : ∀ i : Fin 2, IsPosProbDensity μ (![p₁, p₂] i) := fun i ↦ by fin_cases i <;> assumption
  have hpos := densityPowerMeanNorm_pos 0 (by decide) hp
  rw [densityPowerMeanNorm_def] at hpos
  have h0 : ∀ y, densityPowerMean 0 (by decide) ![p₁, p₂] y = Real.sqrt (p₁ y * p₂ y) := by
    intro y
    simp only [densityPowerMean_apply, Real.powerMean_zero, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.sqrt_eq_rpow]
    congr 1
  simp_rw [h0] at hpos
  exact hpos

private lemma integrable_multiplicativePool_mul_log_div {μ : Measure X} {p₁ p₂ : X → ℝ}
    (hp₁ : IsPosProbDensity μ p₁) (hp₂ : IsPosProbDensity μ p₂) :
    Integrable (fun x ↦ multiplicativePool μ p₁ p₂ x *
      Real.log (multiplicativePool μ p₁ p₂ x / p₁ x)) μ := by
  let g := multiplicativePool μ p₁ p₂
  let Z := ∫ y, Real.sqrt (p₁ y * p₂ y) ∂μ
  have hg : IsPosProbDensity μ g := isPosProbDensity_multiplicativePool hp₁ hp₂
  have hZ : 0 < Z := integral_sqrt_mul_pos hp₁ hp₂
  have hpt : (fun x ↦ g x * Real.log (g x / p₁ x)) = fun x ↦
      (1 / (2 * Z)) * (Real.sqrt (p₁ x * p₂ x) * Real.log (p₂ x / p₁ x)) - Real.log Z * g x := by
    ext x
    have hratio : 0 < Real.sqrt (p₁ x * p₂ x) / p₁ x :=
      div_pos (Real.sqrt_pos.mpr (mul_pos (hp₁.pos x) (hp₂.pos x))) (hp₁.pos x)
    have hsq : (Real.sqrt (p₁ x * p₂ x) / p₁ x) ^ 2 = p₂ x / p₁ x := by
      rw [div_pow, Real.sq_sqrt (mul_pos (hp₁.pos x) (hp₂.pos x)).le]; field_simp
    have hlog_ratio : Real.log (Real.sqrt (p₁ x * p₂ x) / p₁ x) =
        (1 / 2 : ℝ) * Real.log (p₂ x / p₁ x) := by
      have h := congrArg Real.log hsq; rw [Real.log_pow] at h; linarith
    have hgx : g x = Real.sqrt (p₁ x * p₂ x) / Z := multiplicativePool_apply μ p₁ p₂ x
    rw [show g x / p₁ x = (Real.sqrt (p₁ x * p₂ x) / p₁ x) / Z from by rw [hgx]; ring,
      Real.log_div hratio.ne' hZ.ne', hlog_ratio, hgx]
    ring
  have hint_core : Integrable (fun x ↦ Real.sqrt (p₁ x * p₂ x) * Real.log (p₂ x / p₁ x)) μ := by
    refine ((hp₁.isProbDensity.integrable.add hp₂.isProbDensity.integrable).const_mul 2).mono'
      ((hp₁.isProbDensity.measurable.mul hp₂.isProbDensity.measurable).sqrt.mul
        (hp₂.isProbDensity.measurable.div hp₁.isProbDensity.measurable).log).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_mul_abs_log_div_le (hp₁.pos x) (hp₂.pos x)
  rw [hpt]
  exact (hint_core.const_mul _).sub (hg.isProbDensity.integrable.const_mul _)

private lemma integral_half_kl_sum_add_const {μ : Measure X} {u v₁ v₂ : X → ℝ} (c : ℝ)
    (hu : IsPosProbDensity μ u) (h1 : Integrable (fun x ↦ u x * Real.log (u x / v₁ x)) μ)
    (h2 : Integrable (fun x ↦ u x * Real.log (u x / v₂ x)) μ) :
    ∫ x, ((1 / 2 : ℝ) * (u x * Real.log (u x / v₁ x) + u x * Real.log (u x / v₂ x)) +
        c * u x) ∂μ =
      (1 / 2 : ℝ) * (∫ x, u x * Real.log (u x / v₁ x) ∂μ +
        ∫ x, u x * Real.log (u x / v₂ x) ∂μ) + c := by
  have hadd : ∫ x, ((1 / 2 : ℝ) * (u x * Real.log (u x / v₁ x) + u x * Real.log (u x / v₂ x)) +
      c * u x) ∂μ =
      ∫ x, (1 / 2 : ℝ) * (u x * Real.log (u x / v₁ x) + u x * Real.log (u x / v₂ x)) ∂μ +
      ∫ x, c * u x ∂μ :=
    integral_add ((h1.add h2).const_mul _) (hu.isProbDensity.integrable.const_mul _)
  rw [hadd, integral_half_kl_sum h1 h2, integral_const_mul, hu.isProbDensity.integral_eq_one,
    mul_one]

private lemma reverse_kl_diff_eq {μ : Measure X} {p₁ p₂ q : X → ℝ}
    (hp₁ : IsPosProbDensity μ p₁) (hp₂ : IsPosProbDensity μ p₂) (hq : IsPosProbDensity μ q)
    (hq1 : Integrable (fun x ↦ q x * Real.log (q x / p₁ x)) μ)
    (hq2 : Integrable (fun x ↦ q x * Real.log (q x / p₂ x)) μ) :
    Integrable (fun x ↦ q x * Real.log (q x / multiplicativePool μ p₁ p₂ x)) μ ∧
      ∫ x, q x * Real.log (q x / multiplicativePool μ p₁ p₂ x) ∂μ =
        (1 / 2 : ℝ) * (∫ x, q x * Real.log (q x / p₁ x) ∂μ +
            ∫ x, q x * Real.log (q x / p₂ x) ∂μ) -
          (1 / 2 : ℝ) * (∫ x, multiplicativePool μ p₁ p₂ x *
              Real.log (multiplicativePool μ p₁ p₂ x / p₁ x) ∂μ +
            ∫ x, multiplicativePool μ p₁ p₂ x *
              Real.log (multiplicativePool μ p₁ p₂ x / p₂ x) ∂μ) := by
  let g := multiplicativePool μ p₁ p₂
  let Z := ∫ y, Real.sqrt (p₁ y * p₂ y) ∂μ
  have hg : IsPosProbDensity μ g := isPosProbDensity_multiplicativePool hp₁ hp₂
  have hZ : 0 < Z := integral_sqrt_mul_pos hp₁ hp₂
  have hg1 : Integrable (fun x ↦ g x * Real.log (g x / p₁ x)) μ :=
    integrable_multiplicativePool_mul_log_div hp₁ hp₂
  have hg2 : Integrable (fun x ↦ g x * Real.log (g x / p₂ x)) μ := by
    have hcomm : multiplicativePool μ p₂ p₁ = g := by
      ext x; simp only [g, multiplicativePool_apply, mul_comm]
    have h := integrable_multiplicativePool_mul_log_div hp₂ hp₁
    rwa [hcomm] at h
  have hid : ∀ {u : X → ℝ}, (∀ x, 0 < u x) →
      (fun x ↦ u x * Real.log (u x / g x)) = fun x ↦
        (1 / 2 : ℝ) * (u x * Real.log (u x / p₁ x) + u x * Real.log (u x / p₂ x)) +
          Real.log Z * u x := by
    intro u hu
    ext x
    have hgx : Z * g x = Real.sqrt (p₁ x * p₂ x) := by
      have hdef : g x = Real.sqrt (p₁ x * p₂ x) / Z := multiplicativePool_apply μ p₁ p₂ x
      rw [hdef, mul_div_cancel₀ _ hZ.ne']
    have hprod : p₁ x * p₂ x = (Z * g x) ^ 2 := by
      rw [hgx, Real.sq_sqrt (mul_pos (hp₁.pos x) (hp₂.pos x)).le]
    have hlog_sum : Real.log (p₁ x) + Real.log (p₂ x) = 2 * (Real.log Z + Real.log (g x)) := by
      rw [← Real.log_mul (hp₁.pos x).ne' (hp₂.pos x).ne', hprod, Real.log_pow,
        Real.log_mul hZ.ne' (hg.pos x).ne']
      ring
    rw [Real.log_div (hu x).ne' (hg.pos x).ne', Real.log_div (hu x).ne' (hp₁.pos x).ne',
      Real.log_div (hu x).ne' (hp₂.pos x).ne']
    linear_combination (1 / 2 : ℝ) * u x * hlog_sum
  have hq_pt := hid hq.pos
  refine ⟨by
    rw [hq_pt]
    exact ((hq1.add hq2).const_mul _).add (hq.isProbDensity.integrable.const_mul _), ?_⟩
  have hq_int := hq_pt ▸ integral_half_kl_sum_add_const (Real.log Z) hq hq1 hq2
  have h0 : ∫ x, g x * Real.log (g x / g x) ∂μ = 0 := by simp [(hg.pos _).ne']
  have hg_int :=
    h0.symm.trans ((hid hg.pos) ▸ integral_half_kl_sum_add_const (Real.log Z) hg hg1 hg2)
  linarith

/-- Multiplicative pooling (Product-of-Experts) minimizes the average reverse KL divergence
`(1 / 2) * (KL(q ‖ p₁) + KL(q ‖ p₂))` over all positive probability densities `q` with finite
reverse KL divergences (Section 2.1, eq. (4)). -/
theorem multiplicativePool_minimizes_reverse_kl {μ : Measure X} {p₁ p₂ q : X → ℝ}
    (hp₁ : IsPosProbDensity μ p₁) (hp₂ : IsPosProbDensity μ p₂) (hq : IsPosProbDensity μ q)
    (hq1 : Integrable (fun x ↦ q x * Real.log (q x / p₁ x)) μ)
    (hq2 : Integrable (fun x ↦ q x * Real.log (q x / p₂ x)) μ) :
    (1 / 2 : ℝ) * (∫ x, multiplicativePool μ p₁ p₂ x *
        Real.log (multiplicativePool μ p₁ p₂ x / p₁ x) ∂μ +
        ∫ x, multiplicativePool μ p₁ p₂ x *
        Real.log (multiplicativePool μ p₁ p₂ x / p₂ x) ∂μ) ≤
      (1 / 2 : ℝ) * (∫ x, q x * Real.log (q x / p₁ x) ∂μ +
        ∫ x, q x * Real.log (q x / p₂ x) ∂μ) := by
  obtain ⟨hqg_int, hdiff⟩ := reverse_kl_diff_eq hp₁ hp₂ hq hq1 hq2
  have hnonneg :=
    (kl_integral_nonneg_and_eq_iff hq (isPosProbDensity_multiplicativePool hp₁ hp₂) hqg_int).1
  linarith

/-- Uniqueness of the reverse KL minimizer: equality holds in
`multiplicativePool_minimizes_reverse_kl` if and only if `q =ᵐ[μ] multiplicativePool p₁ p₂`
(Section 2.1, eq. (4)). -/
theorem multiplicativePool_reverse_kl_eq_iff {μ : Measure X} {p₁ p₂ q : X → ℝ}
    (hp₁ : IsPosProbDensity μ p₁) (hp₂ : IsPosProbDensity μ p₂) (hq : IsPosProbDensity μ q)
    (hq1 : Integrable (fun x ↦ q x * Real.log (q x / p₁ x)) μ)
    (hq2 : Integrable (fun x ↦ q x * Real.log (q x / p₂ x)) μ) :
    (1 / 2 : ℝ) * (∫ x, multiplicativePool μ p₁ p₂ x *
        Real.log (multiplicativePool μ p₁ p₂ x / p₁ x) ∂μ +
        ∫ x, multiplicativePool μ p₁ p₂ x *
        Real.log (multiplicativePool μ p₁ p₂ x / p₂ x) ∂μ) =
      (1 / 2 : ℝ) * (∫ x, q x * Real.log (q x / p₁ x) ∂μ +
        ∫ x, q x * Real.log (q x / p₂ x) ∂μ) ↔
      q =ᵐ[μ] multiplicativePool μ p₁ p₂ := by
  obtain ⟨hqg_int, hdiff⟩ := reverse_kl_diff_eq hp₁ hp₂ hq hq1 hq2
  have heq_iff :=
    (kl_integral_nonneg_and_eq_iff hq (isPosProbDensity_multiplicativePool hp₁ hp₂) hqg_int).2
  rw [hdiff, sub_eq_zero] at heq_iff
  exact ⟨fun h ↦ heq_iff.mp h.symm, fun h ↦ (heq_iff.mpr h).symm⟩

end VariationalKL

section WisdomOfCrowds

variable {X : Type*} [MeasurableSpace X]

/-- Intermediate log-likelihood lower bound for `0 ≤ r` (Section 3.2, eq. (18)):
`log p̊_{k,r}(x) ≥ (1 / k) ∑ i, log p^(i)(x) - log Z_{k,r}`. -/
theorem log_normDensityPowerMean_ge_avg_sub_log_norm {μ : Measure X} {r : EReal} (hr : 0 ≤ r)
    {k : ℕ} (hk : 0 < k) {p : Fin k → X → ℝ} (hp : ∀ i, IsPosProbDensity μ (p i)) (x : X) :
    (1 / (k : ℝ)) * ∑ i : Fin k, Real.log (p i x) - Real.log (densityPowerMeanNorm μ r hk p) ≤
      Real.log (normDensityPowerMean μ r hk p x) := by
  have hpos : ∀ i y, 0 < p i y := fun i y ↦ (hp i).pos y
  have hmean_le : densityPowerMean 0 hk p x ≤ densityPowerMean r hk p x := by
    simp only [densityPowerMean_apply]
    exact Real.powerMean_le_powerMean hr hk fun i ↦ hpos i x
  have hlog_le := (Real.log_le_log_iff (densityPowerMean_pos 0 hk hpos x)
    (densityPowerMean_pos r hk hpos x)).mpr hmean_le
  rw [densityPowerMean_apply, Real.log_powerMean_zero hk fun i ↦ hpos i x] at hlog_le
  rw [log_normDensityPowerMean_eq_sub_log hk hpos (densityPowerMeanNorm_pos r hk hp) x]
  linarith

/-- **Wisdom of Crowds on Log-likelihood** (Theorem 3.1, eq. (15)): for any `k ≥ 1` positive
probability
densities `p^(1), ..., p^(k)` on `(X, μ)`, any order `r ∈ [0, 1]` (`0 ≤ r ≤ 1` in `EReal`), and
every point `x : X`, the normalized generalized power mean density achieves a log-likelihood at
least the average of the individual log-likelihoods. -/
theorem wisdomOfCrowds_logLikelihood {μ : Measure X} {r : EReal} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {k : ℕ} (hk : 0 < k) {p : Fin k → X → ℝ} (hp : ∀ i, IsPosProbDensity μ (p i)) (x : X) :
    (1 / (k : ℝ)) * ∑ i : Fin k, Real.log (p i x) ≤
      Real.log (normDensityPowerMean μ r hk p x) := by
  have h1 := log_normDensityPowerMean_ge_avg_sub_log_norm hr0 hk hp x
  have h2 := neg_log_densityPowerMeanNorm_nonneg hr1 hk hp
  linarith

/-- Unconditional nondegenerate joint-hypothesis witness on `Fin 2` with counting measure
`Measure.count`, simultaneously satisfying all hypotheses of `wisdomOfCrowds_logLikelihood`,
`linearPool_minimizes_forward_kl`, and `multiplicativePool_minimizes_reverse_kl` with distinct
positive densities `p₁ ≠ p₂`. -/
theorem likelihoodGuarantees_nondegenerate_witness :
    let p₁ : Fin 2 → ℝ := ![(3 / 4 : ℝ), 1 / 4]
    let p₂ : Fin 2 → ℝ := ![(1 / 4 : ℝ), 3 / 4]
    let q : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
    let r : EReal := ((1 / 2 : ℝ) : EReal)
    IsPosProbDensity Measure.count p₁ ∧
      IsPosProbDensity Measure.count p₂ ∧
      IsPosProbDensity Measure.count q ∧
      p₁ ≠ p₂ ∧
      (0 : EReal) ≤ r ∧
      r ≤ 1 ∧
      (∀ i : Fin 2, IsPosProbDensity Measure.count (![p₁, p₂] i)) ∧
      Integrable (fun x ↦ p₁ x * Real.log (p₁ x / q x)) Measure.count ∧
      Integrable (fun x ↦ p₂ x * Real.log (p₂ x / q x)) Measure.count ∧
      Integrable (fun x ↦ q x * Real.log (q x / p₁ x)) Measure.count ∧
      Integrable (fun x ↦ q x * Real.log (q x / p₂ x)) Measure.count := by
  intro p₁ p₂ q r
  have hmk : ∀ f : Fin 2 → ℝ, (∀ y, 0 < f y) → f 0 + f 1 = 1 →
      IsPosProbDensity Measure.count f := fun f hpos hsum ↦
    ⟨⟨Measurable.of_discrete, fun y ↦ (hpos y).le,
      by rw [integral_count, Fin.sum_univ_two]; exact hsum⟩, hpos⟩
  have hp1 : IsPosProbDensity Measure.count p₁ :=
    hmk p₁ (fun y ↦ by fin_cases y <;> norm_num [p₁]) (by norm_num [p₁])
  have hp2 : IsPosProbDensity Measure.count p₂ :=
    hmk p₂ (fun y ↦ by fin_cases y <;> norm_num [p₂]) (by norm_num [p₂])
  have hq : IsPosProbDensity Measure.count q :=
    hmk q (fun y ↦ by fin_cases y <;> norm_num [q]) (by norm_num [q])
  have hne : p₁ ≠ p₂ := fun h ↦ by have h0 := congrFun h 0; norm_num [p₁, p₂] at h0
  have hp : ∀ i : Fin 2, IsPosProbDensity Measure.count (![p₁, p₂] i) := fun i ↦ by
    fin_cases i <;> assumption
  have hfin : IsFiniteMeasure (Measure.count : Measure (Fin 2)) := ⟨by simp⟩
  exact ⟨hp1, hp2, hq, hne, EReal.coe_le_coe (by norm_num), EReal.coe_le_coe (by norm_num), hp,
    Integrable.of_finite, Integrable.of_finite, Integrable.of_finite, Integrable.of_finite⟩

end WisdomOfCrowds

end Papers.arxiv_2603_04204
