module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, and Mikael Skoglund, "Minimax Quantile
Lower Bounds for Interactive Statistical Decision Making with Privacy", arXiv:2606.23096 (v1),
https://arxiv.org/abs/2606.23096. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2606_23096/README.md. -/

public import PaperLib.Statistics.Sequential.InformationBound
public import Papers.arxiv_2606_23096.BanditModel
public import Papers.arxiv_2606_23096.Fano
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# $K$-Armed Gaussian Bandits via High-Probability Interactive Fano

This module formalizes Section VI.C (`\label{sec:karmed-fano-bandit}`, Theorem 8
`\label{thm:karmed-fano-bandit}` and Remark 8 `\label{rem:fano-kl-confidence-term}`) of
Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, and Mikael Skoglund,
*"Minimax Quantile Lower Bounds for Interactive Statistical Decision Making with Privacy"*
(`arXiv:2606.23096v1`).

## Main declarations

- `Papers.arxiv_2606_23096.kArmBanditOutcomeLaw`: outcome law `P^{M, \pi}` on
  `BoundedBanditMeans K`.
- `Papers.arxiv_2606_23096.revKLGen`, `Papers.arxiv_2606_23096.convexOn_revKLGen`,
  `Papers.arxiv_2606_23096.fDiv_revKLGen_eq_klDiv_symm`,
  `Papers.arxiv_2606_23096.fDiv_revKLGen_gaussianBanditLaw`: reverse-KL generator `t ↦ -\log t`
  and reverse-KL duality `D_{-\log}(P \Vert Q) = \mathrm{KL}(Q \Vert P)`.
- `Papers.arxiv_2606_23096.fanoBinaryDiv_revKLGen_of_pos`,
  `Papers.arxiv_2606_23096.antitoneOn_binaryKLDiv_left`,
  `Papers.arxiv_2606_23096.ofReal_binaryKLDiv_le_fanoBinaryDiv_revKLGen`: binary reverse-KL
  evaluation, left antitonicity on `[0, q]`, and uniform Fano lower bound across `p ∈ [0, r]`.
- `Papers.arxiv_2606_23096.fanoZeroBanditModel`,
  `Papers.arxiv_2606_23096.fanoHardBanditModel`,
  `Papers.arxiv_2606_23096.uniformHardArmPrior`: reference model, $K$-point hard alternatives, and
  uniform prior on `BoundedBanditMeans K`.
- `Papers.arxiv_2606_23096.boundedBanditLoss_fanoHardBanditModel`,
  `Papers.arxiv_2606_23096.sublevel_boundedBanditLoss_fanoHardBanditModel_subset`,
  `Papers.arxiv_2606_23096.pairwiseDisjoint_armPullCount_gt_half`,
  `Papers.arxiv_2606_23096.refSuccessProb_uniformHardArmPrior_le`,
  `Papers.arxiv_2606_23096.lintegral_fDiv_revKLGen_uniformHardArmPrior`: hard-family regret,
  reference success bound `\bar{\rho}_{\Delta_\alpha, Q} \le 1 / K`, and average reverse-KL
  identity `\alpha^2 T / (2 K)`.
- `Papers.arxiv_2606_23096.k_armed_gaussian_bandit_minimax_quantile`,
  `Papers.arxiv_2606_23096.k_armed_gaussian_bandit_minimax_quantile_of_le`: Fano minimax quantile
  lower bound for $K$-armed bounded-mean Gaussian bandits.
- `Papers.arxiv_2606_23096.mul_binaryKLDiv_inv_nat_eq`,
  `Papers.arxiv_2606_23096.binaryKLDiv_one_half_one_sub_eq_half_lecamLogBound`: confidence-term
  identities.
- `Papers.arxiv_2606_23096.k_armed_gaussian_bandit_nonvacuous`,
  `Papers.arxiv_2606_23096.three_armed_gaussian_bandit_witness`: non-vacuity and finiteness
  verification on the $K$-armed bandit class.

## Source correspondence

- `\label{sec:karmed-fano-bandit}` (Section VI.C) →
  `Papers.arxiv_2606_23096.kArmBanditOutcomeLaw`, `Papers.arxiv_2606_23096.revKLGen`,
  `Papers.arxiv_2606_23096.fDiv_revKLGen_eq_klDiv_symm`,
  `Papers.arxiv_2606_23096.fDiv_revKLGen_gaussianBanditLaw`,
  `Papers.arxiv_2606_23096.fanoZeroBanditModel`, `Papers.arxiv_2606_23096.fanoHardBanditModel`,
  `Papers.arxiv_2606_23096.uniformHardArmPrior`
- `\label{thm:karmed-fano-bandit}` (Theorem 8) →
  `Papers.arxiv_2606_23096.k_armed_gaussian_bandit_minimax_quantile`,
  `Papers.arxiv_2606_23096.fanoBinaryDiv_revKLGen_of_pos`,
  `Papers.arxiv_2606_23096.antitoneOn_binaryKLDiv_left`,
  `Papers.arxiv_2606_23096.ofReal_binaryKLDiv_le_fanoBinaryDiv_revKLGen`,
  `Papers.arxiv_2606_23096.boundedBanditLoss_fanoHardBanditModel`,
  `Papers.arxiv_2606_23096.sublevel_boundedBanditLoss_fanoHardBanditModel_subset`,
  `Papers.arxiv_2606_23096.pairwiseDisjoint_armPullCount_gt_half`,
  `Papers.arxiv_2606_23096.refSuccessProb_uniformHardArmPrior_le`,
  `Papers.arxiv_2606_23096.lintegral_fDiv_revKLGen_uniformHardArmPrior`
- `\label{rem:fano-kl-confidence-term}` (Remark 8) →
  `Papers.arxiv_2606_23096.k_armed_gaussian_bandit_minimax_quantile_of_le`,
  `Papers.arxiv_2606_23096.mul_binaryKLDiv_inv_nat_eq`,
  `Papers.arxiv_2606_23096.binaryKLDiv_one_half_one_sub_eq_half_lecamLogBound`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23096

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

attribute [local instance] BanditPolicy.isMarkov
private lemma ofReal_le_of_forall_one_sub_mul_le {C : ℝ} (hC : 0 < C) {Q : ℝ≥0∞}
    (h : ∀ η ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - η) * C) ≤ Q) : ENNReal.ofReal C ≤ Q := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0; · exact zero_le
  have hr_top : r ≠ ⊤ := ne_top_of_lt hr
  have hr_lt : r.toReal < C := by
    simpa [ENNReal.toReal_ofReal hC.le] using
      (ENNReal.toReal_lt_toReal hr_top ENNReal.ofReal_ne_top).mpr hr
  have hη : 1 - r.toReal / C ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ((div_lt_one hC).mpr hr_lt),
    sub_lt_self 1 (div_pos (ENNReal.toReal_pos hr0 hr_top) hC)⟩
  have h' := h (1 - r.toReal / C) hη
  have heq : (1 - (1 - r.toReal / C)) * C = r.toReal := by field_simp [hC.ne']; ring
  rwa [heq, ENNReal.ofReal_toReal hr_top] at h'

/-! ### Outcome law on the $K$-armed bounded-mean Gaussian bandit class -/

/-- Outcome law `P^{M, \pi}` on `BanditTranscript K T` for the unit-variance $K$-armed Gaussian
bandit model class `BoundedBanditMeans K`. -/
noncomputable def kArmBanditOutcomeLaw (K T : ℕ) (M : BoundedBanditMeans K)
    (π : BanditPolicy K T) : Measure (BanditTranscript K T) := gaussianBanditLaw π M.1 1

theorem kArmBanditOutcomeLaw_def (K T : ℕ) (M : BoundedBanditMeans K) (π : BanditPolicy K T) :
    kArmBanditOutcomeLaw K T M π = gaussianBanditLaw π M.1 1 := by rfl

/-- Every `kArmBanditOutcomeLaw K T M π` is a probability measure on `BanditTranscript K T`. -/
instance instIsProbabilityMeasureKArmBanditOutcomeLaw (K T : ℕ) (M : BoundedBanditMeans K)
    (π : BanditPolicy K T) : IsProbabilityMeasure (kArmBanditOutcomeLaw K T M π) := by
  rw [kArmBanditOutcomeLaw_def]; infer_instance

/-! ### Reverse-KL $f$-divergence generator and binary Fano lower bounds -/

/-- Reverse-KL $f$-divergence generator `t ↦ -\log t`. -/
noncomputable def revKLGen (t : ℝ) : ℝ := -Real.log t

theorem revKLGen_def (t : ℝ) : revKLGen t = -Real.log t := by rfl

/-- The reverse-KL generator `revKLGen` is convex on `(0, ∞)`. -/
theorem convexOn_revKLGen : ConvexOn ℝ (Set.Ioi 0) revKLGen := by
  rw [funext revKLGen_def]; exact strictConcaveOn_log_Ioi.concaveOn.neg

/-- Normalization `revKLGen 1 = 0` at unit likelihood ratio. -/
@[simp, grind =]
theorem revKLGen_one : revKLGen 1 = 0 := by simp [revKLGen_def]

private lemma revKLGen_subgrad {t : ℝ} (ht : 0 < t) : (-1 : ℝ) * (t - 1) ≤ revKLGen t := by
  rw [revKLGen_def]; linarith [Real.log_le_sub_one_of_pos ht]

/-- Reverse-KL duality: for mutually absolutely continuous probability measures `P ≪ Q` and
`Q ≪ P`, the $f$-divergence generated by `revKLGen` satisfies
`D_{-\log}(P \Vert Q) = \mathrm{KL}(Q \Vert P)`. -/
theorem fDiv_revKLGen_eq_klDiv_symm {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    fDiv revKLGen P Q = klDiv Q P := by
  have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (klFun (Q.rnDeriv P x).toReal)) Q :=
    (ENNReal.measurable_ofReal.comp
      (continuous_klFun.measurable.comp (Q.measurable_rnDeriv P).ennreal_toReal)).aemeasurable
  rw [fDiv_eq_lintegral_of_subgrad convexOn_revKLGen revKLGen_one
      (fun _ ht ↦ revKLGen_subgrad ht) hPQ,
    klDiv_eq_lintegral_klFun_of_ac hQP, ← lintegral_rnDeriv_mul hPQ hm]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := Q) hQP, Q.rnDeriv_self] with x hmul hself
  have hprod : Q.rnDeriv P x * P.rnDeriv Q x = 1 := by
    simpa only [Pi.mul_apply, Pi.one_apply, hself] using hmul
  have hp0 : P.rnDeriv Q x ≠ 0 := fun h0 ↦ by simp [h0] at hprod
  have hq0 : Q.rnDeriv P x ≠ 0 := fun h0 ↦ by simp [h0] at hprod
  have hp_top : P.rnDeriv Q x ≠ ⊤ := fun htop ↦ by simp [htop, ENNReal.mul_top hq0] at hprod
  set u : ℝ := (P.rnDeriv Q x).toReal
  set v : ℝ := (Q.rnDeriv P x).toReal
  have hu : 0 < u := ENNReal.toReal_pos hp0 hp_top
  have hv_inv : v = u⁻¹ := eq_inv_of_mul_eq_one_left
    (by dsimp [u, v]; rw [← ENNReal.toReal_mul, hprod, ENNReal.toReal_one])
  rw [fDivShifted_of_pos revKLGen (-1) hu, revKLGen_def, ← ENNReal.ofReal_toReal hp_top]
  change ENNReal.ofReal (-Real.log u - (-1) * (u - 1)) = ENNReal.ofReal u * ENNReal.ofReal (klFun v)
  rw [← ENNReal.ofReal_mul hu.le]; congr 1
  rw [klFun_apply, hv_inv, Real.log_inv]; field_simp [hu.ne']; ring

/-- Reverse-KL duality specialized to unit-variance Gaussian bandit transcript laws:
`D_{-\log}(P^{\mu_1, \pi} \Vert P^{\mu_2, \pi}) = \mathrm{KL}(P^{\mu_2, \pi} \Vert P^{\mu_1, \pi})`.
-/
theorem fDiv_revKLGen_gaussianBanditLaw {K T : ℕ} (π : BanditPolicy K T) (μ₁ μ₂ : Fin K → ℝ) :
    fDiv revKLGen (gaussianBanditLaw π μ₁ 1) (gaussianBanditLaw π μ₂ 1) =
      klDiv (gaussianBanditLaw π μ₂ 1) (gaussianBanditLaw π μ₁ 1) :=
  fDiv_revKLGen_eq_klDiv_symm
    (gaussianBanditLaw_absolutelyContinuous π μ₁ μ₂ one_ne_zero)
    (gaussianBanditLaw_absolutelyContinuous π μ₂ μ₁ one_ne_zero)

private lemma bernoulliLaw_ac_of_mem_Ioo (p : ℝ) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    bernoulliLaw p ≪ bernoulliLaw q := by
  refine TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero ?_
  rintro (_ | _)
  · rw [bernoulliLaw_apply_false_of_mem_Icc ⟨hq.1.le, hq.2.le⟩]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hq.2)).ne'
  · rw [bernoulliLaw_apply_true_of_mem_Icc ⟨hq.1.le, hq.2.le⟩]
    exact (ENNReal.ofReal_pos.mpr hq.1).ne'

private lemma klDiv_bernoulliLaw_of_mem_Ioo {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    klDiv (bernoulliLaw p) (bernoulliLaw q) = ENNReal.ofReal (binaryKLDiv p q) := by
  have hq_Icc : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1.le, hq.2.le⟩
  have hQ_true : bernoulliLaw q {true} = ENNReal.ofReal q :=
    bernoulliLaw_apply_true_of_mem_Icc hq_Icc
  have hQ_false : bernoulliLaw q {false} = ENNReal.ofReal (1 - q) :=
    bernoulliLaw_apply_false_of_mem_Icc hq_Icc
  have hQ_true_ne : bernoulliLaw q {true} ≠ 0 :=
    hQ_true ▸ (ENNReal.ofReal_pos.mpr hq.1).ne'
  have hQ_false_ne : bernoulliLaw q {false} ≠ 0 :=
    hQ_false ▸ (ENNReal.ofReal_pos.mpr (sub_pos.mpr hq.2)).ne'
  have hrn_true : ((bernoulliLaw p).rnDeriv (bernoulliLaw q) true).toReal = p / q := by
    rw [Measure.rnDeriv_eq_measure_singleton_div hQ_true_ne (measure_ne_top _ _),
      ENNReal.toReal_div, ← Measure.real_def, ← Measure.real_def,
      bernoulliLaw_real_true_of_mem_Icc hp, bernoulliLaw_real_true_of_mem_Icc hq_Icc]
  have hrn_false : ((bernoulliLaw p).rnDeriv (bernoulliLaw q) false).toReal =
      (1 - p) / (1 - q) := by
    rw [Measure.rnDeriv_eq_measure_singleton_div hQ_false_ne (measure_ne_top _ _),
      ENNReal.toReal_div, ← Measure.real_def, ← Measure.real_def,
      bernoulliLaw_real_false_of_mem_Icc hp, bernoulliLaw_real_false_of_mem_Icc hq_Icc]
  have hkl1 : 0 ≤ klFun (p / q) := klFun_nonneg (div_nonneg hp.1 hq.1.le)
  have hkl2 : 0 ≤ klFun ((1 - p) / (1 - q)) :=
    klFun_nonneg (div_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2.le))
  rw [klDiv_eq_lintegral_klFun_of_ac (bernoulliLaw_ac_of_mem_Ioo p hq), lintegral_fintype,
    Fintype.sum_bool, hrn_true, hrn_false, hQ_true, hQ_false,
    ← ENNReal.ofReal_mul hkl1, ← ENNReal.ofReal_mul hkl2,
    ← ENNReal.ofReal_add (mul_nonneg hkl1 hq.1.le) (mul_nonneg hkl2 (sub_nonneg.mpr hq.2.le)),
    binaryKLDiv_eq_add_mul_klFun p hq]
  congr 1; ring

/-- For `\epsilon \in (0, 1)` and `p \in (0, 1 - \epsilon]`, the truncated binary reverse-KL
divergence equals `\mathrm{KL}(p \Vert 1 - \epsilon)`. -/
theorem fanoBinaryDiv_revKLGen_of_pos {ε p : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ioc (0 : ℝ) (1 - ε)) :
    fanoBinaryDiv revKLGen ε p = ENNReal.ofReal (binaryKLDiv p (1 - ε)) := by
  have h1ε : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  have hp_Ioo : p ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, lt_of_le_of_lt hp.2 h1ε.2⟩
  rw [fanoBinaryDiv_of_le revKLGen hp.2,
    fDiv_revKLGen_eq_klDiv_symm (bernoulliLaw_ac_of_mem_Ioo (1 - ε) hp_Ioo)
      (bernoulliLaw_ac_of_mem_Ioo p h1ε),
    klDiv_bernoulliLaw_of_mem_Ioo ⟨hp.1.le, hp_Ioo.2.le⟩ h1ε]

private lemma convexOn_binaryKLDiv_left {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ConvexOn ℝ (Icc 0 1) (fun p ↦ binaryKLDiv p q) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hq1 : 0 < 1 - q := sub_pos.mpr hq.2
  have hdiv1 : (a * x + b * y) / q = a • (x / q) + b • (y / q) := by simp only [smul_eq_mul]; ring
  have hdiv2 : (1 - (a * x + b * y)) / (1 - q) =
      a • ((1 - x) / (1 - q)) + b • ((1 - y) / (1 - q)) := by
    simp only [smul_eq_mul]; linear_combination -(1 / (1 - q)) * hab
  have hc1 := convexOn_klFun.2 (show 0 ≤ x / q from div_nonneg hx.1 hq.1.le)
    (show 0 ≤ y / q from div_nonneg hy.1 hq.1.le) ha hb hab
  have hc2 := convexOn_klFun.2
    (show 0 ≤ (1 - x) / (1 - q) from div_nonneg (sub_nonneg.mpr hx.2) hq1.le)
    (show 0 ≤ (1 - y) / (1 - q) from div_nonneg (sub_nonneg.mpr hy.2) hq1.le) ha hb hab
  rw [← hdiv1] at hc1; rw [← hdiv2] at hc2
  simp only [smul_eq_mul] at hc1 hc2
  rw [binaryKLDiv_eq_add_mul_klFun (a * x + b * y) hq,
    binaryKLDiv_eq_add_mul_klFun x hq, binaryKLDiv_eq_add_mul_klFun y hq]
  linarith [mul_le_mul_of_nonneg_left hc1 hq.1.le, mul_le_mul_of_nonneg_left hc2 hq1.le]

/-- For any `q \in (0, 1)`, the binary KL divergence `p ↦ \mathrm{KL}(p \Vert q)` is antitone
(non-increasing) on `[0, q]`. -/
theorem antitoneOn_binaryKLDiv_left {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    AntitoneOn (fun p ↦ binaryKLDiv p q) (Icc 0 q) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  rcases eq_or_lt_of_le hp₁.2 with rfl | hp₁q
  · rw [le_antisymm hp₂.2 hp₁₂]
  · have hq_sub : 0 < q - p₁ := sub_pos.mpr hp₁q
    set a : ℝ := (q - p₂) / (q - p₁)
    set b : ℝ := (p₂ - p₁) / (q - p₁)
    have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hp₂.2) hq_sub.le
    have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr hp₁₂) hq_sub.le
    have hab : a + b = 1 := by
      dsimp [a, b]; rw [← add_div, show q - p₂ + (p₂ - p₁) = q - p₁ by ring, div_self hq_sub.ne']
    have hcomb : a • p₁ + b • q = p₂ := by
      simp only [smul_eq_mul, a, b]; field_simp [hq_sub.ne']; ring
    have hp₁_Icc : p₁ ∈ Icc (0 : ℝ) 1 := ⟨hp₁.1, hp₁.2.trans hq.2.le⟩
    have hcvx := (convexOn_binaryKLDiv_left hq).2 hp₁_Icc ⟨hq.1.le, hq.2.le⟩ ha0 hb0 hab
    dsimp only at hcvx ⊢; rw [hcomb, binaryKLDiv_self] at hcvx
    simp only [smul_eq_mul, mul_zero, add_zero] at hcvx
    exact hcvx.trans (mul_le_of_le_one_left (binaryKLDiv_nonneg hp₁_Icc hq) (by linarith))

/-- Uniform binary reverse-KL Fano lower bound: for `\epsilon \in (0, 1)`,
`r \in (0, 1 - \epsilon]`, and `p \in [0, r]`,
`\mathrm{KL}(r \Vert 1 - \epsilon) \le d_{-\log, \epsilon}(p)`. -/
theorem ofReal_binaryKLDiv_le_fanoBinaryDiv_revKLGen {ε r p : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioc (0 : ℝ) (1 - ε)) (hp : p ∈ Icc (0 : ℝ) r) :
    ENNReal.ofReal (binaryKLDiv r (1 - ε)) ≤ fanoBinaryDiv revKLGen ε p := by
  have h1ε : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · rw [fanoBinaryDiv_of_le revKLGen h1ε.1.le,
      fDiv_bernoulliLaw_zero_right_of_pos revKLGen h1ε.1 h1ε.2.le]
    exact le_top
  · rw [fanoBinaryDiv_revKLGen_of_pos hε ⟨hp_pos, hp.2.trans hr.2⟩]
    exact ENNReal.ofReal_le_ofReal
      (antitoneOn_binaryKLDiv_left h1ε ⟨hp_pos.le, hp.2.trans hr.2⟩ ⟨hr.1.le, hr.2⟩ hp.2)

/-! ### Hard $K$-point bandit family and Fano minimax quantile lower bound -/

/-- Reference all-zero bandit mean vector `M_0 = (0, \dots, 0)` in `BoundedBanditMeans K`. -/
def fanoZeroBanditModel (K : ℕ) : BoundedBanditMeans K := ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

theorem fanoZeroBanditModel_def (K : ℕ) :
    fanoZeroBanditModel K = ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩ := by rfl

@[simp, grind =]
theorem coe_fanoZeroBanditModel (K : ℕ) : (fanoZeroBanditModel K).1 = 0 := by rfl

/-- Hard single-spike bandit alternative `M_j \in [0, 1]^K` assigning mean `\alpha \in [0, 1]` to
arm `j` and mean `0` to all other arms `a \ne j`. -/
def fanoHardBanditModel (K : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (j : Fin K) :
    BoundedBanditMeans K :=
  ⟨fun a ↦ if a = j then α else 0, fun a ↦ by dsimp; split_ifs <;> exact ⟨by linarith, by linarith⟩⟩

theorem fanoHardBanditModel_def (K : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (j : Fin K) :
    fanoHardBanditModel K hα0 hα1 j =
      ⟨fun a ↦ if a = j then α else 0,
        fun a ↦ by dsimp; split_ifs <;> exact ⟨by linarith, by linarith⟩⟩ := by rfl

@[simp, grind =]
theorem coe_fanoHardBanditModel_apply (K : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (j a : Fin K) : (fanoHardBanditModel K hα0 hα1 j).1 a = if a = j then α else 0 := by rfl

/-- Measurability of the finite arm-indexed embedding `j ↦ fanoHardBanditModel K hα0 hα1 j`. -/
@[fun_prop]
theorem measurable_fanoHardBanditModel (K : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Measurable (fanoHardBanditModel K hα0 hα1) := measurable_of_countable _

/-- Uniform prior `(1 / K) \sum_{j=1}^K \delta_{M_j}` supported on the `K` single-spike hard bandit
alternatives in `BoundedBanditMeans K`. -/
noncomputable def uniformHardArmPrior (K : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Measure (BoundedBanditMeans K) :=
  (K : ℝ≥0∞)⁻¹ • ∑ j : Fin K, Measure.dirac (fanoHardBanditModel K hα0 hα1 j)

theorem uniformHardArmPrior_def (K : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    uniformHardArmPrior K hα0 hα1 =
      (K : ℝ≥0∞)⁻¹ • ∑ j : Fin K, Measure.dirac (fanoHardBanditModel K hα0 hα1 j) := by rfl

/-- For `[NeZero K]`, `uniformHardArmPrior K hα0 hα1` is a probability measure on
`BoundedBanditMeans K`. -/
instance instIsProbabilityMeasureUniformHardArmPrior (K : ℕ) [NeZero K] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsProbabilityMeasure (uniformHardArmPrior K hα0 hα1) := by
  refine ⟨?_⟩
  rw [← lintegral_one, uniformHardArmPrior_def, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne K)) (ENNReal.natCast_ne_top K)

private lemma integral_finset_sum_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {ι : Type*} (s : Finset ι) (m : ι → α) (g : α → ℝ) :
    ∫ x, g x ∂(∑ i ∈ s, Measure.dirac (m i)) = ∑ i ∈ s, g (m i) := by
  suffices Integrable g (∑ i ∈ s, Measure.dirac (m i)) ∧
      ∫ x, g x ∂(∑ i ∈ s, Measure.dirac (m i)) = ∑ i ∈ s, g (m i) from this.2
  classical
  induction s using Finset.induction with
  | empty => exact ⟨integrable_zero_measure, by simp⟩
  | @insert i t hit ih =>
      have h1 : Integrable g (Measure.dirac (m i)) := integrable_dirac (by simp)
      rw [Finset.sum_insert hit, Finset.sum_insert hit]
      exact ⟨h1.add_measure ih.1, by rw [integral_add_measure h1 ih.1, integral_dirac, ih.2]⟩

/-- Under the single-spike model `M_j = fanoHardBanditModel K hα0 hα1 j`, cumulative pseudo-regret
equals `\alpha (T - N_j(T))`. -/
theorem boundedBanditLoss_fanoHardBanditModel {K T : ℕ} [NeZero K] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (j : Fin K) (h : BanditTranscript K T) :
    boundedBanditLoss (fanoHardBanditModel K hα0 hα1 j) h =
      ENNReal.ofReal (α * ((T : ℝ) - (armPullCount j h : ℝ))) := by
  have hbest : bestArmMean (fanoHardBanditModel K hα0 hα1 j).1 = α := by
    refine le_antisymm (bestArmMean_le_iff.mpr fun a ↦ ?_)
      (by simpa using le_bestArmMean (fanoHardBanditModel K hα0 hα1 j).1 j)
    rw [coe_fanoHardBanditModel_apply]; split_ifs <;> linarith
  rw [boundedBanditLoss_def, banditPseudoRegret_eq_sum_armPullCount, hbest]; congr 1
  have hterm : ∀ a : Fin K,
      (armPullCount a h : ℝ) * (α - (fanoHardBanditModel K hα0 hα1 j).1 a) =
        α * (armPullCount a h : ℝ) - if a = j then α * (armPullCount j h : ℝ) else 0 := by
    intro a; rw [coe_fanoHardBanditModel_apply]; by_cases haj : a = j <;> simp [haj]; ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ j]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hsum : ∑ a : Fin K, (armPullCount a h : ℝ) = (T : ℝ) := by
    exact_mod_cast sum_armPullCount h
  rw [hsum]; ring

/-- For `1 ≤ T` and `0 < α ≤ 1`, achieving pseudo-regret at most
`\Delta_\alpha = \alpha (T - 1) / 2` under `M_j` forces arm `j` to be pulled strictly more than
`T / 2` times. -/
theorem sublevel_boundedBanditLoss_fanoHardBanditModel_subset {K T : ℕ} [NeZero K]
    (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (j : Fin K) :
    {h : BanditTranscript K T |
        boundedBanditLoss (fanoHardBanditModel K hα0.le hα1 j) h ≤
          ENNReal.ofReal (α * ((T : ℝ) - 1) / 2)} ⊆
      {h : BanditTranscript K T | (T : ℝ) / 2 < (armPullCount j h : ℝ)} := by
  intro h hh
  simp only [mem_ofPred_eq, boundedBanditLoss_fanoHardBanditModel hα0.le hα1 j h] at hh ⊢
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hreal : α * ((T : ℝ) - (armPullCount j h : ℝ)) ≤ α * ((T : ℝ) - 1) / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  have hmul : α * ((T : ℝ) - (armPullCount j h : ℝ)) ≤ α * (((T : ℝ) - 1) / 2) := by linarith
  linarith [le_of_mul_le_mul_left hmul hα0]

/-- Two distinct arms cannot both be pulled strictly more than `T / 2` times over horizon `T`. -/
theorem pairwiseDisjoint_armPullCount_gt_half (K T : ℕ) :
    (univ : Set (Fin K)).PairwiseDisjoint
      fun j : Fin K ↦ {h : BanditTranscript K T | (T : ℝ) / 2 < (armPullCount j h : ℝ)} := by
  intro j₁ _ j₂ _ hj₁₂
  refine Set.disjoint_left.mpr fun h hj₁ hj₂ ↦ ?_
  simp only [mem_ofPred_eq] at hj₁ hj₂
  have hpair_le : armPullCount j₁ h + armPullCount j₂ h ≤ T :=
    (Finset.sum_pair (f := fun a ↦ armPullCount a h) hj₁₂).symm.trans_le
      ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq (sum_armPullCount h))
  have hpair_real : (armPullCount j₁ h : ℝ) + (armPullCount j₂ h : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast hpair_le
  linarith

/-- Under any reference probability measure `Q` on `BanditTranscript K T`, `1 ≤ T`, and
`0 < α ≤ 1`, the prior-averaged reference success probability under `uniformHardArmPrior` at
threshold `\Delta_\alpha = \alpha (T - 1) / 2` is at most `1 / K`. -/
theorem refSuccessProb_uniformHardArmPrior_le {K T : ℕ} [NeZero K] (hT : 1 ≤ T)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (Q : Measure (BanditTranscript K T)) [IsProbabilityMeasure Q] :
    refSuccessProb (uniformHardArmPrior K hα0.le hα1) boundedBanditLoss
        (ENNReal.ofReal (α * ((T : ℝ) - 1) / 2)) Q ≤ 1 / (K : ℝ) := by
  set Δ : ℝ≥0∞ := ENNReal.ofReal (α * ((T : ℝ) - 1) / 2)
  set g : BoundedBanditMeans K → ℝ := fun M ↦ Q.real {h | boundedBanditLoss M h ≤ Δ}
  set E : Fin K → Set (BanditTranscript K T) :=
    fun j ↦ {h : BanditTranscript K T | (T : ℝ) / 2 < (armPullCount j h : ℝ)}
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  rw [refSuccessProb_def, uniformHardArmPrior_def]
  change ∫ M, g M ∂((K : ℝ≥0∞)⁻¹ • ∑ j : Fin K,
      Measure.dirac (fanoHardBanditModel K hα0.le hα1 j)) ≤ 1 / (K : ℝ)
  rw [integral_smul_measure, integral_finset_sum_dirac Finset.univ
    (fanoHardBanditModel K hα0.le hα1) g]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  have hsum_le : ∑ j : Fin K, g (fanoHardBanditModel K hα0.le hα1 j) ≤ 1 := by
    calc
      ∑ j : Fin K, g (fanoHardBanditModel K hα0.le hα1 j)
        ≤ ∑ j : Fin K, Q.real (E j) := Finset.sum_le_sum fun j _ ↦ measureReal_mono
            (sublevel_boundedBanditLoss_fanoHardBanditModel_subset hT hα0 hα1 j)
      _ = Q.real (⋃ j ∈ (Finset.univ : Finset (Fin K)), E j) :=
          (measureReal_biUnion_finset
            (fun j₁ _ j₂ _ hj₁₂ ↦
              pairwiseDisjoint_armPullCount_gt_half K T (mem_univ j₁) (mem_univ j₂) hj₁₂)
            (fun j _ ↦ measurableSet_lt measurable_const
              (measurable_from_nat.comp (measurable_armPullCount j)))).symm
      _ ≤ 1 := by simp
  calc
    (K : ℝ)⁻¹ * ∑ j : Fin K, g (fanoHardBanditModel K hα0.le hα1 j)
      ≤ (K : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hK_pos.le)
    _ = 1 / (K : ℝ) := by ring

/-- Exact transcript KL divergence from the all-zero reference model `0` to the single-spike model
`M_j`: `\mathrm{KL}(P_0^\pi \Vert P_j^\pi) = (\alpha^2 / 2)\,\mathbb{E}_0^\pi[N_j(T)]`. -/
theorem klDiv_zero_fanoHardBanditModel {K T : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π : BanditPolicy K T) (j : Fin K) :
    klDiv (gaussianBanditLaw π 0 1)
        (gaussianBanditLaw π (fanoHardBanditModel K hα0 hα1 j).1 1) =
      (∫⁻ h, (armPullCount j h : ℝ≥0∞) ∂(gaussianBanditLaw π 0 1)) *
        ENNReal.ofReal (α ^ 2 / 2) := by
  rw [klDiv_gaussianBanditLaw π 0 _ one_ne_zero, Finset.sum_eq_single j]
  · simp [coe_fanoHardBanditModel_apply]
  · intro a _ haj; simp [coe_fanoHardBanditModel_apply, haj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Policy-independent prior-averaged reverse-KL identity against the all-zero reference law:
`\int^{-} M, D_{-\log}(P^{M, \pi} \Vert P_0^\pi)\,d\mu = \alpha^2 T / (2 K)`. -/
theorem lintegral_fDiv_revKLGen_uniformHardArmPrior {K T : ℕ} [NeZero K] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (π : BanditPolicy K T) :
    ∫⁻ M, fDiv revKLGen (kArmBanditOutcomeLaw K T M π) (gaussianBanditLaw π 0 1)
        ∂(uniformHardArmPrior K hα0 hα1) =
      ENNReal.ofReal (α ^ 2 * (T : ℝ) / (2 * (K : ℝ))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  rw [uniformHardArmPrior_def, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp_rw [lintegral_dirac, kArmBanditOutcomeLaw_def, fDiv_revKLGen_gaussianBanditLaw,
    klDiv_zero_fanoHardBanditModel hα0 hα1 π]
  rw [← Finset.sum_mul, gaussianBanditLaw_def, sum_lintegral_armPullCount, smul_eq_mul,
    ← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_inv_of_pos hK_pos,
    ← ENNReal.ofReal_natCast T, ← ENNReal.ofReal_mul (Nat.cast_nonneg T),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hK_pos.le)]
  congr 1; ring

private lemma k_armed_bandit_fano_step {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : 2 ≤ T)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 - 1 / (K : ℝ))) {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1)
    (hkl : α ^ 2 * (T : ℝ) / (2 * (K : ℝ)) < binaryKLDiv (1 / (K : ℝ)) (1 - ε))
    {δ' : ℝ} (hδ' : δ' ∈ Ico (0 : ℝ) ε) :
    ENNReal.ofReal (α * ((T : ℝ) - 1) / 2) ≤
      lowerMinimaxQuantile (kArmBanditOutcomeLaw K T) boundedBanditLoss δ' := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hε_Ioo : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, lt_trans hε.2 (sub_lt_self 1 (by positivity))⟩
  have hr_Ioc : 1 / (K : ℝ) ∈ Ioc (0 : ℝ) (1 - ε) := ⟨by positivity, by linarith [hε.2]⟩
  set μ := uniformHardArmPrior K hα.1.le hα.2
  set Δ := ENNReal.ofReal (α * ((T : ℝ) - 1) / 2)
  refine (hp_interactive_fano_of_uniform_bound convexOn_revKLGen revKLGen_one
    (kArmBanditOutcomeLaw K T) μ measurable_uncurry_boundedBanditLoss Δ
    (fun π ↦ measurable_boundedBandit_real_loss_le π 1 Δ)
    (fun π ↦ gaussianBanditLaw π 0 1) ⟨hε_Ioo.1.le, hε_Ioo.2.le⟩ (fun π ↦ ?_) hδ').1
  have h_lt : ENNReal.ofReal (α ^ 2 * (T : ℝ) / (2 * (K : ℝ))) <
      ENNReal.ofReal (binaryKLDiv (1 / (K : ℝ)) (1 - ε)) :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hkl)).mpr hkl
  have hρ_Icc : refSuccessProb μ boundedBanditLoss Δ (gaussianBanditLaw π 0 1) ∈
      Icc (0 : ℝ) (1 / (K : ℝ)) :=
    ⟨refSuccessProb_nonneg _ _ _ _,
      refSuccessProb_uniformHardArmPrior_le (by omega) hα.1 hα.2 (gaussianBanditLaw π 0 1)⟩
  rw [lintegral_fDiv_revKLGen_uniformHardArmPrior hα.1.le hα.2 π]
  exact lt_of_lt_of_le h_lt (ofReal_binaryKLDiv_le_fanoBinaryDiv_revKLGen hε_Ioo hr_Ioc hρ_Icc)

/-- Fano minimax quantile lower bound for unit-variance $K$-armed Gaussian bandits on `[0, 1]^K`:
for `2 ≤ K`, `2 ≤ T`, and `\delta \in (0, 1 - 1 / K)`, both `\mathfrak{M}_{-}(\delta)` and
`\mathfrak{M}(\delta)` are at least
`((T - 1) / 2) \min(1, \sqrt{(2 K / T)\,\mathrm{KL}(1 / K \Vert 1 - \delta)})`. -/
theorem k_armed_gaussian_bandit_minimax_quantile {K T : ℕ} [NeZero K]
    (hK : 2 ≤ K) (hT : 2 ≤ T) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 - 1 / (K : ℝ))) :
    ENNReal.ofReal ((((T : ℝ) - 1) / 2) *
        min 1 √(2 * (K : ℝ) / (T : ℝ) * binaryKLDiv (1 / (K : ℝ)) (1 - δ))) ≤
      lowerMinimaxQuantile (kArmBanditOutcomeLaw K T) boundedBanditLoss δ ∧
    ENNReal.ofReal ((((T : ℝ) - 1) / 2) *
        min 1 √(2 * (K : ℝ) / (T : ℝ) * binaryKLDiv (1 / (K : ℝ)) (1 - δ))) ≤
      strictMinimaxQuantile (kArmBanditOutcomeLaw K T) boundedBanditLoss δ := by
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hT_real : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hT1_pos : (0 : ℝ) < ((T : ℝ) - 1) / 2 := by linarith
  have h1K_Icc : 1 / (K : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hK_pos).mpr (by linarith)⟩
  have hlower_aux : ∀ ε ∈ Ioo δ (1 - 1 / (K : ℝ)),
      ENNReal.ofReal ((((T : ℝ) - 1) / 2) *
          min 1 √(2 * (K : ℝ) / (T : ℝ) * binaryKLDiv (1 / (K : ℝ)) (1 - ε))) ≤
        lowerMinimaxQuantile (kArmBanditOutcomeLaw K T) boundedBanditLoss δ := by
    intro ε hε
    have hε_adm : ε ∈ Ioo (0 : ℝ) (1 - 1 / (K : ℝ)) := ⟨lt_trans hδ.1 hε.1, hε.2⟩
    have h1ε : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans (by positivity : (0 : ℝ) < 1 / (K : ℝ))
      (by linarith [hε.2]), sub_lt_self 1 hε_adm.1⟩
    have hkl_pos : 0 < binaryKLDiv (1 / (K : ℝ)) (1 - ε) :=
      (binaryKLDiv_pos_iff h1K_Icc h1ε).mpr (by linarith [hε.2])
    set A : ℝ := min 1 √(2 * (K : ℝ) / (T : ℝ) * binaryKLDiv (1 / (K : ℝ)) (1 - ε))
    have hA_pos : 0 < A := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
    have hA_le_one : A ≤ 1 := min_le_left _ _
    refine ofReal_le_of_forall_one_sub_mul_le (mul_pos hT1_pos hA_pos) fun η hη ↦ ?_
    set α : ℝ := (1 - η) * A
    have hα_pos : 0 < α := mul_pos (sub_pos.mpr hη.2) hA_pos
    have hα_le_one : α ≤ 1 := by nlinarith [hη.1, hA_pos, hA_le_one]
    have hα_lt_sqrt : α < √(2 * (K : ℝ) / (T : ℝ) * binaryKLDiv (1 / (K : ℝ)) (1 - ε)) :=
      (show α < A by dsimp [α]; nlinarith [hη.1, hA_pos]).trans_le (min_le_right _ _)
    have hα_sq : α ^ 2 < 2 * (K : ℝ) / (T : ℝ) * binaryKLDiv (1 / (K : ℝ)) (1 - ε) := by
      have hsq : α ^ 2 < (√(2 * (K : ℝ) / (T : ℝ) * binaryKLDiv (1 / (K : ℝ)) (1 - ε))) ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_pos hα_pos, abs_of_nonneg (Real.sqrt_nonneg _)])
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hkl_lt : α ^ 2 * (T : ℝ) / (2 * (K : ℝ)) < binaryKLDiv (1 / (K : ℝ)) (1 - ε) := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul := mul_lt_mul_of_pos_right hα_sq hT_pos
      have hrhs : 2 * (K : ℝ) / (T : ℝ) * binaryKLDiv (1 / (K : ℝ)) (1 - ε) * (T : ℝ) =
          binaryKLDiv (1 / (K : ℝ)) (1 - ε) * (2 * (K : ℝ)) := by field_simp [hT_pos.ne']
      rwa [hrhs] at hmul
    have hstep := k_armed_bandit_fano_step hK hT hε_adm ⟨hα_pos, hα_le_one⟩ hkl_lt ⟨hδ.1.le, hε.1⟩
    rwa [show (1 - η) * ((((T : ℝ) - 1) / 2) * A) = α * ((T : ℝ) - 1) / 2 by dsimp [α]; ring]
  have hlower : ENNReal.ofReal ((((T : ℝ) - 1) / 2) *
        min 1 √(2 * (K : ℝ) / (T : ℝ) * binaryKLDiv (1 / (K : ℝ)) (1 - δ))) ≤
      lowerMinimaxQuantile (kArmBanditOutcomeLaw K T) boundedBanditLoss δ := by
    let S : Set ℝ := Ioo δ (1 - 1 / (K : ℝ))
    have : (𝓝[S] δ).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hδ.2.ne]; exact ⟨le_rfl, hδ.2.le⟩
    let Φ : ℝ → ℝ≥0∞ := fun ε ↦ ENNReal.ofReal ((((T : ℝ) - 1) / 2) *
      min 1 √(2 * (K : ℝ) / (T : ℝ) * binaryKLDiv (1 / (K : ℝ)) (1 - ε)))
    have h1δ : 1 - δ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_trans (by positivity : (0 : ℝ) < 1 / (K : ℝ)) (by linarith [hδ.2]), sub_lt_self 1 hδ.1⟩
    have hcont_kl : ContinuousAt (fun ε : ℝ ↦ binaryKLDiv (1 / (K : ℝ)) (1 - ε)) δ :=
      ((continuousOn_binaryKLDiv_right (1 / (K : ℝ))).continuousAt
        (Ioo_mem_nhds h1δ.1 h1δ.2)).comp (continuous_const.sub continuous_id).continuousAt
    have hcont_outer : Continuous (fun x : ℝ ↦
        ENNReal.ofReal ((((T : ℝ) - 1) / 2) * min 1 √(2 * (K : ℝ) / (T : ℝ) * x))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    exact le_of_tendsto (hcont_outer.continuousAt.comp hcont_kl).continuousWithinAt
      (eventually_nhdsWithin_of_forall hlower_aux)
  exact ⟨hlower, hlower.trans
    (lowerMinimaxQuantile_le_strictMinimaxQuantile (kArmBanditOutcomeLaw K T) boundedBanditLoss δ)⟩

/-- Moderate-confidence specialization of the $K$-armed Gaussian bandit lower bound: when
`2 K\,\mathrm{KL}(1 / K \Vert 1 - \delta) \le T`, both `\mathfrak{M}_{-}(\delta)` and
`\mathfrak{M}(\delta)` are at least
`((T - 1) / 2) \sqrt{(2 K / T)\,\mathrm{KL}(1 / K \Vert 1 - \delta)}`. -/
theorem k_armed_gaussian_bandit_minimax_quantile_of_le {K T : ℕ} [NeZero K]
    (hK : 2 ≤ K) (hT : 2 ≤ T) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 - 1 / (K : ℝ)))
    (hle : 2 * (K : ℝ) * binaryKLDiv (1 / (K : ℝ)) (1 - δ) ≤ (T : ℝ)) :
    ENNReal.ofReal ((((T : ℝ) - 1) / 2) *
        √(2 * (K : ℝ) / (T : ℝ) * binaryKLDiv (1 / (K : ℝ)) (1 - δ))) ≤
      lowerMinimaxQuantile (kArmBanditOutcomeLaw K T) boundedBanditLoss δ ∧
    ENNReal.ofReal ((((T : ℝ) - 1) / 2) *
        √(2 * (K : ℝ) / (T : ℝ) * binaryKLDiv (1 / (K : ℝ)) (1 - δ))) ≤
      strictMinimaxQuantile (kArmBanditOutcomeLaw K T) boundedBanditLoss δ := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hT)
  have hquot_le : 2 * (K : ℝ) / (T : ℝ) * binaryKLDiv (1 / (K : ℝ)) (1 - δ) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hT_pos]; exact hle
  have h := k_armed_gaussian_bandit_minimax_quantile hK hT hδ
  rwa [min_eq_right (Real.sqrt_le_one.mpr hquot_le)] at h

/-! ### Confidence-term scaling identities and intended-domain non-vacuity -/

/-- Exact decomposition of the $K$-armed Fano confidence term for `2 ≤ K` and `\delta \in (0, 1)`:
`K\,\mathrm{KL}(1 / K \Vert 1 - \delta) =`
`(K - 1)\log(1 / \delta) - \log K - \log(1 - \delta) + (K - 1)\log(1 - 1 / K)`. -/
theorem mul_binaryKLDiv_inv_nat_eq {K : ℕ} (hK : 2 ≤ K) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    (K : ℝ) * binaryKLDiv (1 / (K : ℝ)) (1 - δ) =
      ((K : ℝ) - 1) * Real.log (1 / δ) - Real.log (K : ℝ) - Real.log (1 - δ) +
        ((K : ℝ) - 1) * Real.log (1 - 1 / (K : ℝ)) := by
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have h1K_pos : (0 : ℝ) < 1 / (K : ℝ) := by positivity
  have h1mK_pos : (0 : ℝ) < 1 - 1 / (K : ℝ) := by
    linarith [(div_lt_one hK_pos).mpr (by linarith : (1 : ℝ) < (K : ℝ))]
  rw [binaryKLDiv_def, show 1 - (1 - δ) = δ by ring,
    Real.log_div h1K_pos.ne' (sub_pos.mpr hδ.2).ne', Real.log_div h1mK_pos.ne' hδ.1.ne',
    Real.log_div one_ne_zero hK_pos.ne', Real.log_div one_ne_zero hδ.1.ne', Real.log_one]
  field_simp [hK_pos.ne']; ring

/-- Two-armed confidence-term identity: for `\delta \in (0, 1)`,
`\mathrm{KL}(1 / 2 \Vert 1 - \delta) = (1 / 2)\log(1 / (4 \delta (1 - \delta))) =`
`(1 / 2)\,\Lambda_\delta`. -/
theorem binaryKLDiv_one_half_one_sub_eq_half_lecamLogBound {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    binaryKLDiv (1 / 2) (1 - δ) = (1 / 2) * lecamLogBound δ := by
  have hδ0 : (0 : ℝ) < δ := hδ.1
  have h1δ_pos : (0 : ℝ) < 1 - δ := sub_pos.mpr hδ.2
  have ha : (0 : ℝ) < (1 / 2) / (1 - δ) := by positivity
  have hb : (0 : ℝ) < (1 / 2) / δ := by positivity
  rw [binaryKLDiv_def, lecamLogBound_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show 1 - (1 - δ) = δ by ring, ← mul_add, ← Real.log_mul ha.ne' hb.ne']
  congr 2; field_simp [hδ0.ne', h1δ_pos.ne']; ring

/-- Intended-domain non-vacuity and finiteness for $K$-armed bounded-mean Gaussian bandits:
for `2 ≤ K`, `2 ≤ T`, and `\delta \in (0, 1 - 1 / K)`,
`0 < \mathfrak{M}_{-}(\delta)` and `\mathfrak{M}(\delta) \le T`. -/
theorem k_armed_gaussian_bandit_nonvacuous {K T : ℕ} [NeZero K]
    (hK : 2 ≤ K) (hT : 2 ≤ T) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 - 1 / (K : ℝ))) :
    0 < lowerMinimaxQuantile (kArmBanditOutcomeLaw K T) boundedBanditLoss δ ∧
      strictMinimaxQuantile (kArmBanditOutcomeLaw K T) boundedBanditLoss δ ≤
        ENNReal.ofReal (T : ℝ) := by
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hT_real : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have h1K_Icc : 1 / (K : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hK_pos).mpr (by linarith)⟩
  have h1δ : 1 - δ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_trans (by positivity : (0 : ℝ) < 1 / (K : ℝ)) (by linarith [hδ.2]), sub_lt_self 1 hδ.1⟩
  have hkl_pos : 0 < binaryKLDiv (1 / (K : ℝ)) (1 - δ) :=
    (binaryKLDiv_pos_iff h1K_Icc h1δ).mpr (by linarith [hδ.2])
  have hpos : 0 < ENNReal.ofReal ((((T : ℝ) - 1) / 2) *
      min 1 √(2 * (K : ℝ) / (T : ℝ) * binaryKLDiv (1 / (K : ℝ)) (1 - δ))) :=
    ENNReal.ofReal_pos.mpr (mul_pos (by linarith)
      (lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))))
  refine ⟨hpos.trans_le (k_armed_gaussian_bandit_minimax_quantile hK hT hδ).1, ?_⟩
  refine (strictMinimaxQuantile_le_iSup (kArmBanditOutcomeLaw K T) boundedBanditLoss δ
    (BanditPolicy.constArm T 0)).trans (iSup_le fun M ↦ ?_)
  refine lossQuantile_le_of_measure_le (r := ENNReal.ofReal (T : ℝ)) ?_
  have hempty : {h : BanditTranscript K T | ENNReal.ofReal (T : ℝ) < boundedBanditLoss M h} = ∅ :=
    eq_empty_of_forall_notMem fun h hh ↦ hh.not_ge (boundedBanditLoss_le_horizon M h)
  rw [hempty]; simp

/-- Concrete three-armed Gaussian bandit witness (`K = 3`, `T = 4`, `\delta = 1 / 3 < 2 / 3`):
strictly positive lower minimax quantile and finite strict minimax quantile bounded by `4`. -/
theorem three_armed_gaussian_bandit_witness :
    0 < lowerMinimaxQuantile (kArmBanditOutcomeLaw 3 4) boundedBanditLoss (1 / 3) ∧
      strictMinimaxQuantile (kArmBanditOutcomeLaw 3 4) boundedBanditLoss (1 / 3) ≤
        ENNReal.ofReal 4 := by
  simpa using k_armed_gaussian_bandit_nonvacuous (K := 3) (T := 4) (by norm_num) (by norm_num)
    (δ := 1 / 3) ⟨by norm_num, by norm_num⟩

end Papers.arxiv_2606_23096
