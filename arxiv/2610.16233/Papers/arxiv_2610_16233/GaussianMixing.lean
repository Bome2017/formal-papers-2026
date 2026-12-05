module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gengze Xu, Anxin Guo, Yifei Hu, Xiangyu Wu,
   Yong Liu, Ziqiao Wang, "Learning Rules, Memorizing Facts: An Information-Theoretic View of
   Hallucination", arXiv:2610.16233 (v1), https://arxiv.org/abs/2610.16233v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.SurveySampling.HorvitzThompson
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2610_16233.GaussianModel

import PaperLib.Probability.StochasticApproximation.VarianceReduction
import PaperLib.Statistics.Nonparametric.EmpiricalCdf
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Quantile

/-!
# Large-Sample Asymptotics of Additive Gaussian Data Mixing

This module proves large-sample convergence in probability of the empirical negative log-likelihood
minimizer, atomic fact recall, full-pool composite fact recall, and conditional false-positive
hallucination rate in the additive Gaussian rules-and-facts data-mixing model, together with an
explicit intended-domain Borel probability-space witness, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16233.gaussianRecallLimit`: large-sample convergence in probability of
  `empiricalGaussianMin`, `atomicEmpiricalRecall`, `compositeEmpiricalRecall`, and
  `gaussianFalsePositiveRate` under i.i.d. Gaussian marginal atomic and rule samples and
  independent uniform without-replacement composite subset selection.
* `Papers.arxiv_2610_16233.exists_gaussianRecallLimit_witness`: explicit product/infinite-product
  Borel probability space satisfying all hypotheses of `gaussianRecallLimit` for any $\theta \in
  \mathbb{R}$ and $\sigma_B, \sigma_X > 0$ with interior limiting mixture $a = 1 / 2$.

## Source correspondence

Source files: `rules-and-facts.tex` and `Appendix.tex`.

* `\label{thm:gaussian-recall}` (`rules-and-facts.tex:173-203`, `Appendix.tex:764-928`):
  `gaussianRecallLimit`, `exists_gaussianRecallLimit_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2610_16233

private lemma tendstoInMeasure_add_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ : ℕ → Ω → ℝ} {g₁ g₂ : Ω → ℝ}
    (h₁ : TendstoInMeasure P f₁ atTop g₁) (h₂ : TendstoInMeasure P f₂ atTop g₂) :
    TendstoInMeasure P (fun k ω ↦ f₁ k ω + f₂ k ω) atTop (fun ω ↦ g₁ ω + g₂ ω) := by
  rw [tendstoInMeasure_iff_norm] at h₁ h₂ ⊢
  intro ε hε
  have hlim : Tendsto (fun k ↦ P {ω | ε / 2 ≤ ‖f₁ k ω - g₁ ω‖} +
      P {ω | ε / 2 ≤ ‖f₂ k ω - g₂ ω‖}) atTop (𝓝 0) := by
    simpa using Tendsto.add (h₁ (ε / 2) (half_pos hε)) (h₂ (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) fun k ↦ ?_
  have hsub : {ω | ε ≤ ‖f₁ k ω + f₂ k ω - (g₁ ω + g₂ ω)‖} ⊆
      {ω | ε / 2 ≤ ‖f₁ k ω - g₁ ω‖} ∪ {ω | ε / 2 ≤ ‖f₂ k ω - g₂ ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.norm_eq_abs] at hω ⊢
    by_contra hnot
    push Not at hnot
    have htri : |f₁ k ω + f₂ k ω - (g₁ ω + g₂ ω)| ≤
        |f₁ k ω - g₁ ω| + |f₂ k ω - g₂ ω| := by
      simpa [add_sub_add_comm] using abs_add_le (f₁ k ω - g₁ ω) (f₂ k ω - g₂ ω)
    linarith [hnot.1, hnot.2]
  exact (measure_mono hsub).trans (measure_union_le _ _)

private lemma tendstoInMeasure_const_smul_seq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ → ℝ} {c₀ : ℝ} {f : ℕ → Ω → ℝ} {f₀ : ℝ}
    (hc : Tendsto c atTop (𝓝 c₀))
    (hf : TendstoInMeasure P f atTop (fun _ ↦ f₀)) :
    TendstoInMeasure P (fun k ω ↦ c k * f k ω) atTop (fun _ ↦ c₀ * f₀) := by
  have hdecomp : (fun k ω ↦ c k * f k ω) =
      fun k ω ↦ c k * (f k ω - f₀) + c k * f₀ := by ext k ω; ring
  have hlim : (fun _ : Ω ↦ c₀ * f₀) = fun _ : Ω ↦ 0 + c₀ * f₀ := by ext; ring
  rw [hdecomp, hlim]
  refine tendstoInMeasure_add_local ?_ ?_
  · rw [tendstoInMeasure_iff_norm] at hf ⊢
    intro ε hε
    have hc_bdd : ∀ᶠ k in atTop, |c k| ≤ |c₀| + 1 := by
      filter_upwards [hc.abs.eventually (eventually_lt_nhds (lt_add_one |c₀|))] with k hk
      exact hk.le
    have hM_pos : 0 < |c₀| + 1 := by positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hf (ε / (|c₀| + 1)) (div_pos hε hM_pos))
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hc_bdd] with k hk
    refine measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_mul] at hω ⊢
    rw [div_le_iff₀ hM_pos, mul_comm]
    exact hω.trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
  · refine TauCeti.tendstoInMeasure_of_tendsto_measure_rate_lt_dist
      (rate := fun k ↦ |c k * f₀ - c₀ * f₀|) ?_ ?_
    · simpa [sub_self] using ((hc.mul_const f₀).sub_const (c₀ * f₀)).abs
    · simp [Real.dist_eq]

private lemma tendstoInMeasure_of_l2_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {c : ℝ} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0))
    (hf_int : ∀ᶠ k in atTop, Integrable (fun ω ↦ (f k ω - c) ^ 2) P)
    (hl2 : ∀ᶠ k in atTop, ∫ ω, (f k ω - c) ^ 2 ∂P ≤ b k) :
    TendstoInMeasure P f atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hε2_enn_ne : ENNReal.ofReal (ε ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hε2_pos).ne'
  have hε2_enn_top : ENNReal.ofReal (ε ^ 2) ≠ ∞ := ENNReal.ofReal_ne_top
  have hlim : Tendsto (fun k ↦ ENNReal.ofReal (b k) * (ENNReal.ofReal (ε ^ 2))⁻¹) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ ENNReal.ofReal (b k)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hb
    have hinv_top : (ENNReal.ofReal (ε ^ 2))⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hε2_enn_ne
    simpa using ENNReal.Tendsto.mul_const h0 (Or.inr hinv_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hf_int, hl2] with k hint hk
  set g : Ω → ℝ := fun ω ↦ (f k ω - c) ^ 2
  have hg_aem : AEMeasurable (fun ω ↦ ENNReal.ofReal (g ω)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable hint.aestronglyMeasurable.aemeasurable
  have hmarkov := mul_meas_ge_le_lintegral₀ hg_aem (ENNReal.ofReal (ε ^ 2))
  have hset : {ω | ε ≤ ‖f k ω - c‖} ⊆ {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (g ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
    exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by simpa [abs_of_pos hε] using hω))
  have hlint : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P ≤ ENNReal.ofReal (b k) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hk
  have hdiv : P {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (g ω)} ≤
      ENNReal.ofReal (b k) * (ENNReal.ofReal (ε ^ 2))⁻¹ := by
    rw [mul_comm (ENNReal.ofReal (b k)), ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl hε2_enn_ne) (Or.inl hε2_enn_top), mul_comm]
    exact hmarkov.trans hlint
  exact (measure_mono hset).trans hdiv

private lemma aemeasurable_of_map_gaussian_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 1 ≤ m) {μ₀ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {Y : Ω → Fin m → ℝ}
    (hmap : P.map Y = Measure.pi fun _ : Fin m ↦ gaussianReal μ₀ v) :
    AEMeasurable Y P := by
  by_contra hnot
  have hP0 : P ≠ 0 := IsProbabilityMeasure.ne_zero P
  rw [Measure.map_of_not_aemeasurable_of_ne_zero hnot hP0] at hmap
  let y₀ : Fin m → ℝ := Classical.ofNonempty
  have h0 : (Measure.pi fun _ : Fin m ↦ gaussianReal μ₀ v) {y₀} = 0 := by
    have hsing : ({y₀} : Set (Fin m → ℝ)) = Set.univ.pi fun i ↦ {y₀ i} := by
      ext y; simp [funext_iff]
    rw [hsing, Measure.pi_pi]
    have i₀ : Fin m := ⟨0, by omega⟩
    have hatom : gaussianReal μ₀ v {y₀ i₀} = 0 := by
      have := nullSingletonClass_gaussianReal (μ := μ₀) hv
      exact measure_singleton (y₀ i₀)
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) hatom
  have h1 : (Measure.dirac y₀ : Measure (Fin m → ℝ)) {y₀} = 1 := by simp
  rw [hmap] at h1
  exact one_ne_zero (h1.symm.trans h0)

private lemma sampleMean_gaussian_l2 {m : ℕ} (hm : 1 ≤ m) (μ₀ : ℝ) (v : ℝ≥0) :
    Integrable (fun y : Fin m → ℝ ↦ ((m : ℝ)⁻¹ * (∑ i : Fin m, y i) - μ₀) ^ 2)
      (Measure.pi fun _ : Fin m ↦ gaussianReal μ₀ v) ∧
    ∫ y : Fin m → ℝ, ((m : ℝ)⁻¹ * (∑ i : Fin m, y i) - μ₀) ^ 2
        ∂(Measure.pi fun _ : Fin m ↦ gaussianReal μ₀ v) = (v : ℝ) / (m : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set Q : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal μ₀ v
  have hcoord_lp : ∀ i : Fin m, MemLp (fun y : Fin m → ℝ ↦ y i) 2 Q := fun i ↦
    (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ i)
  have hsum_lp : MemLp (fun y : Fin m → ℝ ↦ ∑ i : Fin m, y i) 2 Q :=
    memLp_finsetSum (Finset.univ : Finset (Fin m)) fun i _ ↦ hcoord_lp i
  have havg_lp : MemLp (fun y : Fin m → ℝ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, y i) 2 Q :=
    hsum_lp.const_mul (m : ℝ)⁻¹
  have hsub_lp : MemLp (fun y : Fin m → ℝ ↦ (m : ℝ)⁻¹ * (∑ i : Fin m, y i) - μ₀) 2 Q :=
    havg_lp.sub (memLp_const μ₀)
  have hint_sq : Integrable (fun y : Fin m → ℝ ↦ ((m : ℝ)⁻¹ * (∑ i : Fin m, y i) - μ₀) ^ 2) Q := by
    simpa [Real.norm_eq_abs, sq_abs] using hsub_lp.integrable_norm_pow (by norm_num)
  have hmean : ∫ y : Fin m → ℝ, ((m : ℝ)⁻¹ * ∑ i : Fin m, y i) ∂Q = μ₀ := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hcoord_lp i).integrable one_le_two]
    have hi : ∀ i : Fin m, ∫ y : Fin m → ℝ, y i ∂Q = μ₀ := fun i ↦ by
      have hmp := (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal μ₀ v) i).map_eq
      have hmap_int : ∫ x : ℝ, x ∂Q.map (fun y : Fin m → ℝ ↦ y i) = ∫ y : Fin m → ℝ, y i ∂Q :=
        integral_map (measurable_pi_apply i).aemeasurable measurable_id'.aestronglyMeasurable
      rw [← hmap_int, hmp, integral_id_gaussianReal]
    simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hm_ne μ₀
  have hvar : Var[fun y : Fin m → ℝ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, y i; Q] = (v : ℝ) / (m : ℝ) := by
    rw [variance_const_mul]
    have hsum_eq : (fun y : Fin m → ℝ ↦ ∑ i : Fin m, y i) =
        ∑ i : Fin m, fun y : Fin m → ℝ ↦ id (y i) := by ext y; simp
    rw [hsum_eq, variance_sum_pi (fun _ ↦ memLp_id_gaussianReal 2)]
    simp only [variance_id_gaussianReal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hm_ne]
  have hvar_eq : Var[fun y : Fin m → ℝ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, y i; Q] =
      ∫ y : Fin m → ℝ, ((m : ℝ)⁻¹ * (∑ i : Fin m, y i) - μ₀) ^ 2 ∂Q := by
    rw [variance_eq_integral havg_lp.aestronglyMeasurable.aemeasurable, hmean]
  exact ⟨hint_sq, hvar_eq.symm.trans hvar⟩

private lemma empiricalVar_gaussian_l1 {m : ℕ} (hm : 1 ≤ m) (μ₀ : ℝ) (v : ℝ≥0) :
    Integrable (fun y : Fin m → ℝ ↦
        (m : ℝ)⁻¹ * ∑ i : Fin m, (y i - (m : ℝ)⁻¹ * ∑ j : Fin m, y j) ^ 2)
      (Measure.pi fun _ : Fin m ↦ gaussianReal μ₀ v) ∧
    ∫ y : Fin m → ℝ, ((m : ℝ)⁻¹ * ∑ i : Fin m, (y i - (m : ℝ)⁻¹ * ∑ j : Fin m, y j) ^ 2)
        ∂(Measure.pi fun _ : Fin m ↦ gaussianReal μ₀ v) ≤ (v : ℝ) := by
  set Q : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal μ₀ v
  have hcoord_lp : ∀ i : Fin m, MemLp (fun y : Fin m → ℝ ↦ y i - μ₀) 2 Q := fun i ↦
    ((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval _ i)).sub (memLp_const μ₀)
  have hterm_int : ∀ i : Fin m, Integrable (fun y : Fin m → ℝ ↦
      (y i - (m : ℝ)⁻¹ * ∑ j : Fin m, y j) ^ 2) Q := fun i ↦ by
    have hsum : MemLp (fun y : Fin m → ℝ ↦ ∑ j : Fin m, y j) 2 Q :=
      memLp_finsetSum (Finset.univ : Finset (Fin m)) fun j _ ↦
        (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ j)
    have hdiff : MemLp (fun y : Fin m → ℝ ↦ y i - (m : ℝ)⁻¹ * ∑ j : Fin m, y j) 2 Q :=
      ((memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ i)).sub
        (hsum.const_mul (m : ℝ)⁻¹)
    simpa [Real.norm_eq_abs, sq_abs] using hdiff.integrable_norm_pow (by norm_num)
  have hint : Integrable (fun y : Fin m → ℝ ↦
      (m : ℝ)⁻¹ * ∑ i : Fin m, (y i - (m : ℝ)⁻¹ * ∑ j : Fin m, y j) ^ 2) Q :=
    (integrable_finsetSum _ fun i _ ↦ hterm_int i).const_mul (m : ℝ)⁻¹
  have hdom_int : Integrable (fun y : Fin m → ℝ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (y i - μ₀) ^ 2) Q :=
    (integrable_finsetSum _ fun i _ ↦ by
      simpa [Real.norm_eq_abs, sq_abs] using (hcoord_lp i).integrable_norm_pow (by norm_num)
    ).const_mul (m : ℝ)⁻¹
  have hle_pt : ∀ y : Fin m → ℝ,
      (m : ℝ)⁻¹ * (∑ i : Fin m, (y i - (m : ℝ)⁻¹ * ∑ j : Fin m, y j) ^ 2) ≤
        (m : ℝ)⁻¹ * ∑ i : Fin m, (y i - μ₀) ^ 2 := fun y ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let u : Fin m → ℝ := fun i ↦ y i - μ₀
    have hrew : ∀ i : Fin m,
        (y i - (m : ℝ)⁻¹ * ∑ j : Fin m, y j) ^ 2 =
          ‖u i - ProbabilityTheory.miniBatchAvg u Finset.univ‖ ^ 2 := fun i ↦ by
      rw [ProbabilityTheory.miniBatchAvg_def, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Real.norm_eq_abs, sq_abs]
      congr 1
      simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hm_ne]
      ring
    simp_rw [hrew]
    simpa [u, Real.norm_eq_abs, sq_abs] using
      ProbabilityTheory.sum_norm_sub_miniBatchAvg_sq_le (Finset.univ : Finset (Fin m)) u
  have hdom_eq : ∫ y : Fin m → ℝ, ((m : ℝ)⁻¹ * ∑ i : Fin m, (y i - μ₀) ^ 2) ∂Q = (v : ℝ) := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ by
      simpa [Real.norm_eq_abs, sq_abs] using (hcoord_lp i).integrable_norm_pow (by norm_num)]
    have hi : ∀ i : Fin m, ∫ y : Fin m → ℝ, (y i - μ₀) ^ 2 ∂Q = (v : ℝ) := fun i ↦ by
      have hmp := (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal μ₀ v) i).map_eq
      have hvar := variance_fun_id_gaussianReal (μ := μ₀) (v := v)
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
      have hmap_int : ∫ t : ℝ, (t - μ₀) ^ 2 ∂Q.map (fun y : Fin m → ℝ ↦ y i) =
          ∫ y : Fin m → ℝ, (y i - μ₀) ^ 2 ∂Q :=
        integral_map (f := fun t : ℝ ↦ (t - μ₀) ^ 2)
          (@measurable_pi_apply (Fin m) (fun _ ↦ ℝ) _ i).aemeasurable
          ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable
      rw [← hmap_int, hmp, hvar]
    simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hm_ne (v : ℝ)
  exact ⟨hint, (integral_mono hint hdom_int hle_pt).trans_eq hdom_eq⟩

private lemma compositePool_empiricalVar_eq {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ) :
    ((n₁ * n₂ : ℕ) : ℝ)⁻¹ *
      (∑ p : Fin n₁ × Fin n₂,
        (compositePool b x p -
          ((n₁ * n₂ : ℕ) : ℝ)⁻¹ * ∑ q : Fin n₁ × Fin n₂, compositePool b x q) ^ 2) =
    (n₁ : ℝ)⁻¹ * (∑ i : Fin n₁, (b i - (n₁ : ℝ)⁻¹ * ∑ i' : Fin n₁, b i') ^ 2) +
      (n₂ : ℝ)⁻¹ * (∑ j : Fin n₂, (x j - (n₂ : ℝ)⁻¹ * ∑ j' : Fin n₂, x j') ^ 2) := by
  have hn₁_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₂_ne : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set mb : ℝ := (n₁ : ℝ)⁻¹ * ∑ i : Fin n₁, b i
  set mx : ℝ := (n₂ : ℝ)⁻¹ * ∑ j : Fin n₂, x j
  have hsum_pool : ((n₁ * n₂ : ℕ) : ℝ)⁻¹ * (∑ q : Fin n₁ × Fin n₂, compositePool b x q) =
      mb + mx := by
    rw [Fintype.sum_prod_type]
    simp only [compositePool_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul]
    dsimp [mb, mx]
    field_simp [hn₁_ne, hn₂_ne]
  rw [hsum_pool]
  set ub : Fin n₁ → ℝ := fun i ↦ b i - mb
  set ux : Fin n₂ → ℝ := fun j ↦ x j - mx
  have hux0 : ∑ j : Fin n₂, ux j = 0 := by
    simp only [ux, mx, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel_left₀ hn₂_ne, sub_self]
  have hpt : ∀ p : Fin n₁ × Fin n₂,
      (compositePool b x p - (mb + mx)) ^ 2 =
        ub p.1 ^ 2 + 2 * ub p.1 * ux p.2 + ux p.2 ^ 2 := fun p ↦ by
    simp only [compositePool_apply, ub, ux]; ring
  simp_rw [hpt]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ i : Fin n₁,
      (∑ j : Fin n₂, (ub i ^ 2 + 2 * ub i * ux j + ux j ^ 2)) =
        (n₂ : ℝ) * ub i ^ 2 + ∑ j : Fin n₂, ux j ^ 2 := fun i ↦ by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hux0, mul_zero, add_zero]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  dsimp [ub, ux]
  field_simp [hn₁_ne, hn₂_ne]

private lemma ks_le_inv_add_sup_of_noAtoms (P_emp Q : Measure ℝ)
    [IsProbabilityMeasure Q] [NullSingletonClass Q]
    {M : ℕ} (hM : 2 ≤ M) :
    ProbabilityTheory.kolmogorovSmirnovDist P_emp Q ≤
      1 / (M : ℝ) +
        (Finset.Ico 1 M).sup' (Finset.nonempty_Ico.mpr (by omega)) fun j ↦
          |cdf P_emp (Q.quantile ((j : ℝ) / (M : ℝ))) -
            cdf Q (Q.quantile ((j : ℝ) / (M : ℝ)))| := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  set f : ℕ → ℝ := fun j ↦
    |cdf P_emp (Q.quantile ((j : ℝ) / (M : ℝ))) - cdf Q (Q.quantile ((j : ℝ) / (M : ℝ)))|
  set Δ : ℝ := (Finset.Ico 1 M).sup' (Finset.nonempty_Ico.mpr (by omega)) f
  set q : ℕ → ℝ := fun j ↦ Q.quantile ((j : ℝ) / (M : ℝ))
  have hq_cdf : ∀ j, 1 ≤ j → j < M → cdf Q (q j) = (j : ℝ) / (M : ℝ) := fun j hj1 hjM ↦
    Q.cdf_quantile_of_noAtoms (div_pos (by exact_mod_cast hj1) hM_pos)
      ((div_lt_one hM_pos).mpr (by exact_mod_cast hjM))
  have hf_le : ∀ j, 1 ≤ j → j < M → |cdf P_emp (q j) - (j : ℝ) / (M : ℝ)| ≤ Δ :=
    fun j hj1 hjM ↦ hq_cdf j hj1 hjM ▸ Finset.le_sup' f (Finset.mem_Ico.mpr ⟨hj1, hjM⟩)
  rw [ProbabilityTheory.kolmogorovSmirnovDist_le_iff]
  intro t
  rcases le_or_gt t (q 1) with ht1 | ht1
  · have hQ_le : cdf Q t ≤ 1 / (M : ℝ) :=
      (monotone_cdf Q ht1).trans_eq (by simpa using hq_cdf 1 le_rfl (by omega))
    have hd1 := abs_le.mp (hf_le 1 le_rfl (by omega)); rw [Nat.cast_one] at hd1
    exact abs_le.mpr ⟨by linarith [monotone_cdf P_emp ht1, cdf_nonneg P_emp t, cdf_nonneg Q t],
      by linarith [monotone_cdf P_emp ht1, cdf_nonneg P_emp t, cdf_nonneg Q t]⟩
  · rcases le_or_gt (q (M - 1)) t with htM | htM
    · have hQ_ge : ((M - 1 : ℕ) : ℝ) / (M : ℝ) ≤ cdf Q t :=
        (hq_cdf (M - 1) (by omega) (by omega)).symm.trans_le (monotone_cdf Q htM)
      have hstep : 1 - ((M - 1 : ℕ) : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]; field_simp [hM_pos.ne']; ring
      have hdM := abs_le.mp (hf_le (M - 1) (by omega) (by omega))
      exact abs_le.mpr
        ⟨by linarith [monotone_cdf P_emp htM, cdf_le_one P_emp t, cdf_le_one Q t],
         by linarith [monotone_cdf P_emp htM, cdf_le_one P_emp t, cdf_le_one Q t]⟩
    · have hS_ne : ((Finset.Ico 1 M).filter fun j ↦ q j ≤ t).Nonempty :=
        ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ht1.le⟩⟩
      set j := ((Finset.Ico 1 M).filter fun i ↦ q i ≤ t).max' hS_ne
      have hj_mem := Finset.max'_mem _ hS_ne
      rw [Finset.mem_filter, Finset.mem_Ico] at hj_mem
      have hj1 : 1 ≤ j := hj_mem.1.1
      have hjM1 : j < M - 1 := by
        by_contra hge; exact htM.not_ge ((by omega : j = M - 1) ▸ hj_mem.2)
      have htj1 : t ≤ q (j + 1) := by
        by_contra hlt; push Not at hlt
        have hj1_mem : j + 1 ∈ (Finset.Ico 1 M).filter fun i ↦ q i ≤ t :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hlt.le⟩
        have := Finset.le_max' _ (j + 1) hj1_mem
        omega
      have hQ1 : (j : ℝ) / (M : ℝ) ≤ cdf Q t :=
        (hq_cdf j hj1 (by omega)).symm.trans_le (monotone_cdf Q hj_mem.2)
      have hQ2 : cdf Q t ≤ ((j + 1 : ℕ) : ℝ) / (M : ℝ) :=
        (monotone_cdf Q htj1).trans_eq (hq_cdf (j + 1) (by omega) (by omega))
      have hstep : ((j + 1 : ℕ) / (M : ℝ) : ℝ) - (j : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
        push_cast; field_simp [hM_pos.ne']; ring
      have hd1 := abs_le.mp (hf_le j hj1 (by omega))
      have hd2 := abs_le.mp (hf_le (j + 1) (by omega) (by omega))
      exact abs_le.mpr ⟨by linarith [monotone_cdf P_emp hj_mem.2, monotone_cdf P_emp htj1],
        by linarith [monotone_cdf P_emp hj_mem.2, monotone_cdf P_emp htj1]⟩

private lemma tendstoInMeasure_ks_gaussian_triangular {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (μ₀ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {Y : (k : ℕ) → Ω → Fin (m k) → ℝ}
    (hmap : ∀ k, P.map (Y k) = Measure.pi fun _ : Fin (m k) ↦ gaussianReal μ₀ v) :
    TendstoInMeasure P
      (fun k ω ↦
        if hk : 1 ≤ m k then
          ProbabilityTheory.kolmogorovSmirnovDist
            (@TauCeti.Probability.empiricalMeasureOfFintype ℝ _ (Fin (m k)) _ ⟨⟨0, hk⟩⟩ (Y k ω))
            (gaussianReal μ₀ v)
        else 0)
      atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  obtain ⟨M, hM2, hM_inv⟩ : ∃ M : ℕ, 2 ≤ M ∧ 1 / (M : ℝ) ≤ ε / 2 := by
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 / ε)
    refine ⟨max M₀ 2, le_max_right _ _, ?_⟩
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < max M₀ 2))]
    have hlt : 2 / ε < ((max M₀ 2 : ℕ) : ℝ) := hM₀.trans_le (Nat.cast_le.mpr (le_max_left M₀ 2))
    linarith [(div_lt_iff₀ hε).mp hlt]
  set Q : Measure ℝ := gaussianReal μ₀ v
  have _ : NullSingletonClass Q := nullSingletonClass_gaussianReal (μ := μ₀) hv
  have hcoord_point : ∀ j ∈ Finset.Ico 1 M,
      Tendsto (fun k ↦ P {ω |
        if hk : 1 ≤ m k then
          ε / 2 ≤ |@ProbabilityTheory.empiricalCdfOfFintype (Fin (m k)) _ ⟨⟨0, hk⟩⟩ (Y k ω)
            (Q.quantile ((j : ℝ) / (M : ℝ))) - cdf Q (Q.quantile ((j : ℝ) / (M : ℝ)))|
        else False}) atTop (𝓝 0) := by
    intro j _
    set t : ℝ := Q.quantile ((j : ℝ) / (M : ℝ))
    have hl2 : TendstoInMeasure P
        (fun k ω ↦ if hk : 1 ≤ m k then
          @ProbabilityTheory.empiricalCdfOfFintype (Fin (m k)) _ ⟨⟨0, hk⟩⟩ (Y k ω) t
        else cdf Q t)
        atTop (fun _ ↦ cdf Q t) := by
      refine tendstoInMeasure_of_l2_bound (b := fun k ↦ 1 / (4 * (m k : ℝ)))
        (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hm).const_mul_atTop (by positivity : (0 : ℝ) < 4)))
        ?_ ?_
      · filter_upwards [hm.eventually (eventually_ge_atTop 1)] with k hk1
        let _ : Nonempty (Fin (m k)) := ⟨⟨0, hk1⟩⟩
        have hY_aem : AEMeasurable (Y k) P := aemeasurable_of_map_gaussian_pi hk1 hv (hmap k)
        have hg_meas : Measurable (fun y : Fin (m k) → ℝ ↦
            (ProbabilityTheory.empiricalCdfOfFintype y t - cdf Q t) ^ 2) :=
          ((ProbabilityTheory.measurable_empiricalCdfOfFintype_apply t).sub
            measurable_const).pow_const 2
        have hintQ : Integrable (fun y : Fin (m k) → ℝ ↦
            (ProbabilityTheory.empiricalCdfOfFintype y t - cdf Q t) ^ 2)
            (Measure.pi fun _ : Fin (m k) ↦ Q) :=
          Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            nlinarith [ProbabilityTheory.empiricalCdfOfFintype_nonneg y t,
              ProbabilityTheory.empiricalCdfOfFintype_le_one y t,
              cdf_nonneg Q t, cdf_le_one Q t])
        rw [← hmap k] at hintQ
        exact ((integrable_map_measure hg_meas.aestronglyMeasurable hY_aem).mp hintQ).congr
          (ae_of_all _ fun ω ↦ by simp [hk1])
      · filter_upwards [hm.eventually (eventually_ge_atTop 1)] with k hk1
        let _ : Nonempty (Fin (m k)) := ⟨⟨0, hk1⟩⟩
        have hY_aem : AEMeasurable (Y k) P := aemeasurable_of_map_gaussian_pi hk1 hv (hmap k)
        have hg_meas : Measurable (fun y : Fin (m k) → ℝ ↦
            (ProbabilityTheory.empiricalCdfOfFintype y t - cdf Q t) ^ 2) :=
          ((ProbabilityTheory.measurable_empiricalCdfOfFintype_apply t).sub
            measurable_const).pow_const 2
        have hrew : (fun ω ↦ ((if hk : 1 ≤ m k then
              @ProbabilityTheory.empiricalCdfOfFintype (Fin (m k)) _ ⟨⟨0, hk⟩⟩ (Y k ω) t
            else cdf Q t) - cdf Q t) ^ 2) =
            fun ω ↦ (ProbabilityTheory.empiricalCdfOfFintype (Y k ω) t - cdf Q t) ^ 2 := by
          ext ω; simp [hk1]
        rw [hrew, ← integral_map hY_aem hg_meas.aestronglyMeasurable, hmap k]
        simpa [Fintype.card_fin] using
          ProbabilityTheory.integral_sq_empiricalCdfOfFintype_sub_cdf_le
            (μ := Measure.pi fun _ : Fin (m k) ↦ Q) (Q := Q)
            (X := fun i (y : Fin (m k) → ℝ) ↦ y i) (fun i ↦ measurable_pi_apply i)
            (fun i ↦ (measurePreserving_eval (fun _ : Fin (m k) ↦ Q) i).map_eq)
            (fun i j hij ↦ (iIndepFun_pi (μ := fun _ : Fin (m k) ↦ Q) (X := fun _ x ↦ x)
              fun _ ↦ measurable_id.aemeasurable).indepFun hij) t
    rw [tendstoInMeasure_iff_norm] at hl2
    refine (hl2 (ε / 2) (half_pos hε)).congr' ?_
    filter_upwards [hm.eventually (eventually_ge_atTop 1)] with k hk1
    simp [hk1, Real.norm_eq_abs]
  have hsum_lim : Tendsto (fun k ↦ ∑ j ∈ Finset.Ico 1 M, P {ω |
      if hk : 1 ≤ m k then
        ε / 2 ≤ |@ProbabilityTheory.empiricalCdfOfFintype (Fin (m k)) _ ⟨⟨0, hk⟩⟩ (Y k ω)
          (Q.quantile ((j : ℝ) / (M : ℝ))) - cdf Q (Q.quantile ((j : ℝ) / (M : ℝ)))|
      else False}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.Ico 1 M) fun j hj ↦ hcoord_point j hj
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hm.eventually (eventually_ge_atTop 1)] with k hk1
  let _ : Nonempty (Fin (m k)) := ⟨⟨0, hk1⟩⟩
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_biUnion_finset_le _ _)
  simp only [Set.mem_ofPred_eq, sub_zero, hk1, ↓reduceDIte, Real.norm_eq_abs] at hω ⊢
  set P_emp : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype (Y k ω) : Measure ℝ)
  rw [abs_of_nonneg (ProbabilityTheory.kolmogorovSmirnovDist_nonneg P_emp Q)] at hω
  have hbr := ks_le_inv_add_sup_of_noAtoms P_emp Q hM2
  have hneM : (Finset.Ico 1 M).Nonempty := Finset.nonempty_Ico.mpr (by omega)
  set gM : ℕ → ℝ := fun j ↦
    |cdf P_emp (Q.quantile ((j : ℝ) / (M : ℝ))) - cdf Q (Q.quantile ((j : ℝ) / (M : ℝ)))|
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_sup' hneM gM
  have hge : ε / 2 ≤ gM j₀ := by linarith [hω, hbr, hM_inv, hj₀_eq]
  exact Set.mem_biUnion hj₀_mem hge

private lemma ks_compositePool_le {n₁ n₂ : ℕ} [Nonempty (Fin n₁)] [Nonempty (Fin n₂)]
    (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ) (θ : ℝ) (vB vX : ℝ≥0) :
    ProbabilityTheory.kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (compositePool b x) : Measure ℝ)
      (gaussianReal θ (vB + vX)) ≤
    ProbabilityTheory.kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype b : Measure ℝ) (gaussianReal 0 vB) +
    ProbabilityTheory.kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) (gaussianReal θ vX) := by
  set PB : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype b : Measure ℝ)
  set PX : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
  set Pcomp : Measure ℝ :=
    (TauCeti.Probability.empiricalMeasureOfFintype (compositePool b x) : Measure ℝ)
  set QB : Measure ℝ := gaussianReal 0 vB
  set QX : Measure ℝ := gaussianReal θ vX
  set Qc : Measure ℝ := gaussianReal θ (vB + vX)
  have hQc_eq : QB ∗ QX = Qc := by
    simpa [QB, QX, Qc] using
      gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := θ) (v₁ := vB) (v₂ := vX)
  have hPX_conv : PX ∗ QB = QB ∗ PX := Measure.conv_comm PX QB
  rw [ProbabilityTheory.kolmogorovSmirnovDist_le_iff]
  intro t
  have hcdf_comp : cdf Pcomp t =
      (Fintype.card (Fin n₂) : ℝ)⁻¹ * ∑ j : Fin n₂, cdf PB (t - x j) := by
    change ProbabilityTheory.empiricalCdfOfFintype (compositePool b x) t =
      (Fintype.card (Fin n₂) : ℝ)⁻¹ *
        ∑ j : Fin n₂, ProbabilityTheory.empiricalCdfOfFintype b (t - x j)
    simp only [ProbabilityTheory.empiricalCdfOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
      mul_inv, Finset.mul_sum]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : b i + x j ≤ t ↔ b i ≤ t - x j := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    by_cases h : b i ≤ t - x j
    · have hc : b i + x j ≤ t := hiff.mpr h
      simp only [compositePool_apply, Set.indicator_of_mem (Set.mem_Iic.mpr h),
        Set.indicator_of_mem (Set.mem_Iic.mpr hc), Pi.one_apply, mul_one, mul_comm]
    · have hc : ¬(b i + x j ≤ t) := fun h' ↦ h (hiff.mp h')
      simp only [compositePool_apply, Set.indicator_of_notMem (Set.mem_Iic.not.mpr h),
        Set.indicator_of_notMem (Set.mem_Iic.not.mpr hc), mul_zero]
  have herr1 : |cdf Pcomp t - (Fintype.card (Fin n₂) : ℝ)⁻¹ * ∑ j : Fin n₂, cdf QB (t - x j)| ≤
      ProbabilityTheory.kolmogorovSmirnovDist PB QB := by
    rw [hcdf_comp, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (Fintype.card (Fin n₂) : ℝ)⁻¹)]
    have hsum : |∑ j : Fin n₂, (cdf PB (t - x j) - cdf QB (t - x j))| ≤
        (Fintype.card (Fin n₂) : ℝ) * ProbabilityTheory.kolmogorovSmirnovDist PB QB := by
      calc |∑ j : Fin n₂, (cdf PB (t - x j) - cdf QB (t - x j))|
          ≤ ∑ j : Fin n₂, |cdf PB (t - x j) - cdf QB (t - x j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n₂, ProbabilityTheory.kolmogorovSmirnovDist PB QB :=
            Finset.sum_le_sum fun j _ ↦
              ProbabilityTheory.abs_cdf_sub_le_kolmogorovSmirnovDist PB QB (t - x j)
        _ = (Fintype.card (Fin n₂) : ℝ) * ProbabilityTheory.kolmogorovSmirnovDist PB QB := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hn₂_ne : (Fintype.card (Fin n₂) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
      (inv_mul_cancel_left₀ hn₂_ne _)
  have hconv_cdf : ∀ (μ₁ μ₂ : Measure ℝ), [IsProbabilityMeasure μ₁] → [IsProbabilityMeasure μ₂] →
      Integrable (fun u : ℝ ↦ cdf μ₂ (t - u)) μ₁ ∧
        ∫ u, cdf μ₂ (t - u) ∂μ₁ = cdf (μ₁ ∗ μ₂) t := by
    intro μ₁ μ₂ _ _
    have hint : Integrable (fun u : ℝ ↦ cdf μ₂ (t - u)) μ₁ := by
      refine Integrable.of_bound
        ((monotone_cdf μ₂).measurable.comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable
        1 (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_of_nonneg (cdf_nonneg μ₂ _)]
      exact cdf_le_one μ₂ _
    refine ⟨hint, ?_⟩
    have hl : (μ₁ ∗ μ₂) (Set.Iic t) = ∫⁻ u, ENNReal.ofReal (cdf μ₂ (t - u)) ∂μ₁ := by
      rw [← lintegral_indicator_one measurableSet_Iic,
        Measure.lintegral_conv (f := (Set.Iic t).indicator (1 : ℝ → ℝ≥0∞))
          (measurable_const.indicator measurableSet_Iic)]
      refine lintegral_congr fun u ↦ ?_
      have hset : ∀ y : ℝ, (Set.Iic t).indicator (1 : ℝ → ℝ≥0∞) (u + y) =
          (Set.Iic (t - u)).indicator (1 : ℝ → ℝ≥0∞) y := fun y ↦ by
        have : u + y ≤ t ↔ y ≤ t - u := by constructor <;> intro h <;> linarith
        by_cases hy : y ≤ t - u
        · simp [hy, this.mpr hy]
        · have hy' : ¬(u + y ≤ t) := fun h ↦ hy (this.mp h)
          simp [hy, hy']
      simp_rw [hset]
      rw [lintegral_indicator_one measurableSet_Iic, cdf_eq_real, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [cdf_eq_real, Measure.real, hl,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun u ↦ cdf_nonneg μ₂ _),
      ENNReal.toReal_ofReal (integral_nonneg fun u ↦ cdf_nonneg μ₂ _)]
  have hmid_eq : (Fintype.card (Fin n₂) : ℝ)⁻¹ * (∑ j : Fin n₂, cdf QB (t - x j)) =
      ∫ u, cdf PX (t - u) ∂QB := by
    have h1 := (hconv_cdf PX QB).2
    have h2 := (hconv_cdf QB PX).2
    have h3 : ∫ u, cdf QB (t - u) ∂PX =
        (Fintype.card (Fin n₂) : ℝ)⁻¹ * ∑ j : Fin n₂, cdf QB (t - x j) := by
      simpa [PX, smul_eq_mul] using
        TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass
          (x := x) (fun u : ℝ ↦ cdf QB (t - u))
    rw [← h3, h1, hPX_conv, ← h2]
  have herr2 : |∫ u, cdf PX (t - u) ∂QB - cdf Qc t| ≤
      ProbabilityTheory.kolmogorovSmirnovDist PX QX := by
    rw [← hQc_eq, ← (hconv_cdf QB QX).2,
      ← integral_sub (hconv_cdf QB PX).1 (hconv_cdf QB QX).1]
    calc |∫ u, (cdf PX (t - u) - cdf QX (t - u)) ∂QB|
        ≤ ∫ u, |cdf PX (t - u) - cdf QX (t - u)| ∂QB := abs_integral_le_integral_abs
      _ ≤ ∫ _u, ProbabilityTheory.kolmogorovSmirnovDist PX QX ∂QB :=
          integral_mono ((hconv_cdf QB PX).1.sub (hconv_cdf QB QX).1).abs
            (integrable_const _) fun u ↦
              ProbabilityTheory.abs_cdf_sub_le_kolmogorovSmirnovDist PX QX (t - u)
      _ = ProbabilityTheory.kolmogorovSmirnovDist PX QX := by
          rw [integral_const, probReal_univ, one_smul]
  rw [hmid_eq] at herr1
  calc |cdf Pcomp t - cdf Qc t|
      ≤ |cdf Pcomp t - ∫ u, cdf PX (t - u) ∂QB| +
          |∫ u, cdf PX (t - u) ∂QB - cdf Qc t| := abs_sub_le _ _ _
    _ ≤ ProbabilityTheory.kolmogorovSmirnovDist PB QB +
          ProbabilityTheory.kolmogorovSmirnovDist PX QX := add_le_add herr1 herr2

private lemma empiricalRecall_sub_gaussian_abs_le {κ : Type*} [Fintype κ] [Nonempty κ]
    (y : κ → ℝ) (w r μ₀ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (hr : 0 ≤ r) :
    |(Fintype.card κ : ℝ)⁻¹ * (∑ i : κ, if |y i - w| ≤ r then (1 : ℝ) else 0) -
      (cdf (gaussianReal μ₀ v) (w + r) - cdf (gaussianReal μ₀ v) (w - r))| ≤
    2 * ProbabilityTheory.kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) (gaussianReal μ₀ v) := by
  set P_emp : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ)
  set Q : Measure ℝ := gaussianReal μ₀ v
  have hIcc_emp : P_emp.real (Set.Icc (w - r) (w + r)) =
      (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, if |y i - w| ≤ r then (1 : ℝ) else 0 := by
    rw [Measure.real, TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum]
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiff : |y i - w| ≤ r ↔ y i ∈ Set.Icc (w - r) (w + r) := by
        rw [abs_sub_le_iff, Set.mem_Icc]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases h : |y i - w| ≤ r
      · simp [h, hiff.mp h]
      · have hn : y i ∉ Set.Icc (w - r) (w + r) := fun hm ↦ h (hiff.mpr hm)
        simp [h, hn]
    · intro i _
      by_cases h : y i ∈ Set.Icc (w - r) (w + r) <;> simp [h]
  rw [← hIcc_emp]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hQ_left : ContinuousAt (cdf Q) (w - r) :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal μ₀ hv (w - r)).continuousAt
  obtain ⟨δ, hδ_pos, hδ_cdf⟩ := Metric.continuousAt_iff.mp hQ_left η hη
  have hP_mono : P_emp.real (Set.Icc (w - r) (w + r)) ≤
      P_emp.real (Set.Ioc (w - r - δ / 2) (w + r)) :=
    measureReal_mono fun z hz ↦ ⟨by linarith [hz.1], hz.2⟩
  have hP_lower : P_emp.real (Set.Ioc (w - r) (w + r)) ≤
      P_emp.real (Set.Icc (w - r) (w + r)) :=
    measureReal_mono Set.Ioc_subset_Icc_self
  have hIoc1 := ProbabilityTheory.abs_measureReal_Ioc_sub_le_two_mul_kolmogorovSmirnovDist
    P_emp Q (by linarith : w - r ≤ w + r)
  have hIoc2 := ProbabilityTheory.abs_measureReal_Ioc_sub_le_two_mul_kolmogorovSmirnovDist
    P_emp Q (by linarith : w - r - δ / 2 ≤ w + r)
  rw [Q.measureReal_Ioc_eq_cdf_sub (by linarith)] at hIoc1
  rw [Q.measureReal_Ioc_eq_cdf_sub (by linarith)] at hIoc2
  have hclose : |cdf Q (w - r - δ / 2) - cdf Q (w - r)| < η :=
    hδ_cdf (by
      rw [Real.dist_eq, show w - r - δ / 2 - (w - r) = -(δ / 2) by ring,
        abs_neg, abs_of_pos (half_pos hδ_pos)]
      linarith)
  have hb1 := abs_le.mp hIoc1
  have hb2 := abs_le.mp hIoc2
  have hc := abs_lt.mp hclose
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma gaussianFalsePositiveRate_sub_abs_le {n₁ n₂ : ℕ} (hn₂ : 1 ≤ n₂)
    (b : Fin n₁ → ℝ) (x : Fin n₂ → ℝ) {δ : ℝ} (hδ : 0 < δ) (w : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    let ε_N := (ProbabilityTheory.gaussianReal w 1).real (toleranceNeighborhood b x δ)
    ε_N ≤ 4 * ((n₁ * n₂ : ℕ) : ℝ) * δ / Real.sqrt (2 * Real.pi) ∧
      (ε_N < 1 →
        |gaussianFalsePositiveRate b x δ w r - limitingGaussianFPR r| ≤ ε_N / (1 - ε_N)) := by
  intro ε_N
  set μ : Measure ℝ := ProbabilityTheory.gaussianReal w 1
  set T : Set ℝ := toleranceNeighborhood b x δ
  set A : Set ℝ := {z : ℝ | |z - w| ≤ r}
  have hT_meas : MeasurableSet T := measurableSet_toleranceNeighborhood b x δ
  have hA_eq : A = Set.Icc (w - r) (w + r) := by
    ext z; simp only [A, Set.mem_ofPred_eq, Set.mem_Icc, abs_sub_le_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hA_meas : MeasurableSet A := hA_eq ▸ measurableSet_Icc
  have hIcc_le : ∀ c : ℝ, μ.real (Set.Icc (c - δ) (c + δ)) ≤
      2 * δ / Real.sqrt (2 * Real.pi) := fun c ↦ by
    rw [Measure.real, gaussianReal_apply_eq_integral w one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun z _ ↦
        gaussianPDFReal_nonneg w 1 z)]
    have hpt : ∀ z ∈ Set.Icc (c - δ) (c + δ),
        gaussianPDFReal w 1 z ≤ (Real.sqrt (2 * Real.pi))⁻¹ := fun z _ ↦ by
      rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one]
      simp only [NNReal.coe_one, Real.sqrt_one, div_one, ← stdNormalPdf_def]
      exact stdNormalPdf_le_inv_sqrt_two_pi (z - w)
    have hfin : volume (Set.Icc (c - δ) (c + δ)) < ∞ := measure_Icc_lt_top
    calc ∫ z in Set.Icc (c - δ) (c + δ), gaussianPDFReal w 1 z
        ≤ ∫ _z in Set.Icc (c - δ) (c + δ), (Real.sqrt (2 * Real.pi))⁻¹ :=
          setIntegral_mono_on (integrable_gaussianPDFReal w 1).integrableOn
            (integrableOn_const hfin.ne) measurableSet_Icc hpt
      _ = volume.real (Set.Icc (c - δ) (c + δ)) * (Real.sqrt (2 * Real.pi))⁻¹ := by
          rw [setIntegral_const, smul_eq_mul]
      _ = 2 * δ / Real.sqrt (2 * Real.pi) := by
          rw [Real.volume_real_Icc_of_le (by linarith)]
          ring
  have hε_le : ε_N ≤ 4 * ((n₁ * n₂ : ℕ) : ℝ) * δ / Real.sqrt (2 * Real.pi) := by
    have hn₁_le : n₁ ≤ n₁ * n₂ := Nat.le_mul_of_pos_right n₁ hn₂
    have hT_union : ε_N ≤
        (∑ i : Fin n₁, μ.real (Set.Icc (b i - δ) (b i + δ))) +
          ∑ p : Fin n₁ × Fin n₂,
            μ.real (Set.Icc (compositePool b x p - δ) (compositePool b x p + δ)) := by
      dsimp [ε_N, T]
      rw [toleranceNeighborhood_def]
      refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
      · exact measureReal_iUnion_fintype_le (μ := μ) fun i : Fin n₁ ↦ Set.Icc (b i - δ) (b i + δ)
      · exact measureReal_iUnion_fintype_le (μ := μ)
          fun p : Fin n₁ × Fin n₂ ↦ Set.Icc (compositePool b x p - δ) (compositePool b x p + δ)
    have hb_sum : ∑ i : Fin n₁, μ.real (Set.Icc (b i - δ) (b i + δ)) ≤
        (n₁ : ℝ) * (2 * δ / Real.sqrt (2 * Real.pi)) :=
      (Finset.sum_le_sum fun i _ ↦ hIcc_le (b i)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hc_sum : ∑ p : Fin n₁ × Fin n₂,
        μ.real (Set.Icc (compositePool b x p - δ) (compositePool b x p + δ)) ≤
        ((n₁ * n₂ : ℕ) : ℝ) * (2 * δ / Real.sqrt (2 * Real.pi)) :=
      (Finset.sum_le_sum fun p _ ↦ hIcc_le (compositePool b x p)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul])
    have hn₁_cast : (n₁ : ℝ) ≤ ((n₁ * n₂ : ℕ) : ℝ) := by exact_mod_cast hn₁_le
    have hfactor_pos : 0 ≤ 2 * δ / Real.sqrt (2 * Real.pi) := by positivity
    calc ε_N
        ≤ (n₁ : ℝ) * (2 * δ / Real.sqrt (2 * Real.pi)) +
            ((n₁ * n₂ : ℕ) : ℝ) * (2 * δ / Real.sqrt (2 * Real.pi)) :=
          hT_union.trans (add_le_add hb_sum hc_sum)
      _ ≤ ((n₁ * n₂ : ℕ) : ℝ) * (2 * δ / Real.sqrt (2 * Real.pi)) +
            ((n₁ * n₂ : ℕ) : ℝ) * (2 * δ / Real.sqrt (2 * Real.pi)) :=
          add_le_add (mul_le_mul_of_nonneg_right hn₁_cast hfactor_pos) le_rfl
      _ = 4 * ((n₁ * n₂ : ℕ) : ℝ) * δ / Real.sqrt (2 * Real.pi) := by ring
  refine ⟨hε_le, fun hε_lt1 ↦ ?_⟩
  have hcompl_real : μ.real Tᶜ = 1 - ε_N := by
    dsimp [ε_N]
    exact probReal_compl_eq_one_sub hT_meas
  have hcompl_pos : 0 < 1 - ε_N := by linarith
  have hA_prob : μ.real A = limitingGaussianFPR r := by
    rw [hA_eq, TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one w one_ne_zero
      (by linarith) Set.Ioo_subset_Icc_self Subset.rfl]
    simp only [NNReal.coe_one, Real.sqrt_one, div_one, add_sub_cancel_left,
      show w - r - w = -r by ring, ← stdNormalCdf_def, stdNormalCdf_neg, limitingGaussianFPR_def]
    ring
  have hA_split : μ.real A = μ.real (Tᶜ ∩ A) + μ.real (T ∩ A) := by
    have hunion : A = (Tᶜ ∩ A) ∪ (T ∩ A) := by ext z; by_cases hz : z ∈ T <;> simp [hz]
    have hdisj : Disjoint (Tᶜ ∩ A) (T ∩ A) :=
      Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_left
    conv_lhs => rw [hunion]
    exact measureReal_union hdisj (hT_meas.inter hA_meas)
  have hcond_eq : gaussianFalsePositiveRate b x δ w r = μ.real (Tᶜ ∩ A) / (1 - ε_N) := by
    rw [gaussianFalsePositiveRate_def, Measure.real, ProbabilityTheory.cond_apply hT_meas.compl,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real, ← Measure.real, hcompl_real,
      div_eq_inv_mul]
  have hTA_nonneg : 0 ≤ μ.real (T ∩ A) := measureReal_nonneg
  have hTA_le : μ.real (T ∩ A) ≤ ε_N := measureReal_mono Set.inter_subset_left
  have hβ_nonneg : 0 ≤ limitingGaussianFPR r := by rw [← hA_prob]; exact measureReal_nonneg
  have hβ_le1 : limitingGaussianFPR r ≤ 1 := by rw [← hA_prob]; exact measureReal_le_one
  have hdiff : gaussianFalsePositiveRate b x δ w r - limitingGaussianFPR r =
      (limitingGaussianFPR r * ε_N - μ.real (T ∩ A)) / (1 - ε_N) := by
    rw [hcond_eq]
    field_simp [hcompl_pos.ne']
    linarith [hA_prob, hA_split]
  rw [hdiff, abs_div, abs_of_pos hcompl_pos]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) hcompl_pos.le
  · nlinarith [measureReal_nonneg (μ := μ) (s := T)]
  · nlinarith

private lemma abs_cdf_gaussianReal_sub_le (μ₀ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (s t : ℝ) :
    |cdf (gaussianReal μ₀ v) s - cdf (gaussianReal μ₀ v) t| ≤
      |s - t| / (Real.sqrt (2 * Real.pi) * Real.sqrt (v : ℝ)) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hderiv : ∀ x : ℝ, HasDerivAt (cdf (gaussianReal μ₀ v))
      (gaussianPDFReal μ₀ v x) x :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal μ₀ hv
  have hbound : ∀ x : ℝ, ‖gaussianPDFReal μ₀ v x‖ ≤
      (Real.sqrt (2 * Real.pi) * Real.sqrt (v : ℝ))⁻¹ := fun x ↦ by
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg μ₀ v x),
      TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one, ← stdNormalPdf_def,
      div_eq_mul_inv, mul_inv]
    exact mul_le_mul_of_nonneg_right (stdNormalPdf_le_inv_sqrt_two_pi _) (by positivity)
  have hlip := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (hderiv x).hasDerivWithinAt) (fun x _ ↦ hbound x) (Set.mem_univ t) (Set.mem_univ s)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
  exact hlip.trans_eq (by rw [div_eq_mul_inv]; ring)

/-- Large-sample asymptotics of the additive Gaussian rules-and-facts data-mixing model:
under marginal atomic samples $B_k \sim \mathcal{N}(0, \sigma_B^2)^{\otimes n_1(k)}$ and rule
instances $X_k \sim \mathcal{N}(\theta, \sigma_X^2)^{\otimes n_2(k)}$ (without requiring $B_k$ and
$X_k$ to be independent of each other), uniform without-replacement subset selection $K_k$ of
$n(k) \le n_1(k) n_2(k)$ composite training facts independent of $(B_k, X_k)$ with
$n_1(k), n_2(k) \to \infty$, $a_k = n(k)/(n_1(k) + n(k)) \to a$,
$n_1(k) n_2(k) \delta_k \to 0$, and an approximate or exact learned center $W_k$ satisfying
$W_k - \widehat{W}_k \xrightarrow{\mathbb{P}} 0$, the learned center $W_k$, atomic recall,
full-pool composite recall, and conditional false-positive rate converge in probability to
$a\theta$, $\alpha^{\mathrm{ato}}(r; a)$, $\alpha^{\mathrm{comp}}(r; a)$, and $2\Phi(r) - 1$. -/
theorem gaussianRecallLimit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θ σ_B σ_X : ℝ} (hσB : 0 < σ_B) (hσX : 0 < σ_X)
    {n₁ n₂ n : ℕ → ℕ}
    (hn₁ : Tendsto n₁ atTop atTop) (hn₂ : Tendsto n₂ atTop atTop)
    (hn_le : ∀ k, n k ≤ n₁ k * n₂ k)
    {a : ℝ} (ha : Tendsto (fun k ↦ compositeProportion (n₁ k) (n k)) atTop (𝓝 a))
    {δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k)
    (hδ_lim : Tendsto (fun k ↦ ((n₁ k * n₂ k : ℕ) : ℝ) * δ k) atTop (𝓝 0))
    {B : (k : ℕ) → Ω → Fin (n₁ k) → ℝ}
    {X : (k : ℕ) → Ω → Fin (n₂ k) → ℝ}
    {K : (k : ℕ) → Ω → Finset (Fin (n₁ k) × Fin (n₂ k))}
    (hB_law : ∀ k, HasLaw (B k)
      (Measure.pi fun _ : Fin (n₁ k) ↦ gaussianReal 0 ⟨σ_B ^ 2, sq_nonneg _⟩) P)
    (hX_law : ∀ k, HasLaw (X k)
      (Measure.pi fun _ : Fin (n₂ k) ↦ gaussianReal θ ⟨σ_X ^ 2, sq_nonneg _⟩) P)
    (hK_law : ∀ k, HasLaw (K k)
      (ProbabilityTheory.uniformSubsetMeasure (Fin (n₁ k) × Fin (n₂ k)) (n k)) P)
    (hindep : ∀ k, IndepFun (fun ω ↦ (B k ω, X k ω)) (K k) P)
    {W : ℕ → Ω → ℝ}
    (hW_diff : TendstoInMeasure P
      (fun k ω ↦ W k ω - empiricalGaussianMin (B k ω) (X k ω) (K k ω)) atTop (fun _ ↦ 0)) :
    let σ_c : ℝ := Real.sqrt (σ_B ^ 2 + σ_X ^ 2)
    a ∈ Set.Icc 0 1 ∧
      TendstoInMeasure P W atTop (fun _ ↦ a * θ) ∧
      (∀ r : ℝ, 0 ≤ r →
        TendstoInMeasure P (fun k ω ↦ atomicEmpiricalRecall (B k ω) (W k ω) r)
          atTop (fun _ ↦ limitingAtomicRecall θ σ_B a r)) ∧
      (∀ r : ℝ, 0 ≤ r →
        TendstoInMeasure P (fun k ω ↦ compositeEmpiricalRecall (B k ω) (X k ω) (W k ω) r)
          atTop (fun _ ↦ limitingCompositeRecall θ σ_c a r)) ∧
      (∀ r : ℝ, 0 ≤ r →
        TendstoInMeasure P
          (fun k ω ↦ gaussianFalsePositiveRate (B k ω) (X k ω) (δ k) (W k ω) r)
          atTop (fun _ ↦ limitingGaussianFPR r)) := by
  intro σ_c
  let W_hat : ℕ → Ω → ℝ := fun k ω ↦ empiricalGaussianMin (B k ω) (X k ω) (K k ω)
  set vB : ℝ≥0 := ⟨σ_B ^ 2, sq_nonneg _⟩
  set vX : ℝ≥0 := ⟨σ_X ^ 2, sq_nonneg _⟩
  have hvB : vB ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσB).ne'
  have hvX : vX ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσX).ne'
  have hvBX : vB + vX ≠ 0 :=
    NNReal.coe_ne_zero.mp (by positivity : (0 : ℝ) < σ_B ^ 2 + σ_X ^ 2).ne'
  have hσc_pos : 0 < σ_c := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_vB : Real.sqrt (vB : ℝ) = σ_B := Real.sqrt_sq hσB.le
  have hsqrt_vBX : Real.sqrt ((vB + vX : ℝ≥0) : ℝ) = σ_c := rfl
  have ha_mem : a ∈ Set.Icc 0 1 := mem_Icc_of_tendsto_compositeProportion ha
  set barB : ℕ → Ω → ℝ := fun k ω ↦ (n₁ k : ℝ)⁻¹ * ∑ i : Fin (n₁ k), B k ω i
  set barX : ℕ → Ω → ℝ := fun k ω ↦ (n₂ k : ℝ)⁻¹ * ∑ j : Fin (n₂ k), X k ω j
  have hmean_meas : ∀ (m : ℕ) (c : ℝ),
      Measurable fun y : Fin m → ℝ ↦ ((m : ℝ)⁻¹ * (∑ i : Fin m, y i) - c) ^ 2 := fun m c ↦
    ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_pi_apply i)).sub measurable_const).pow_const 2
  have hbarB_lim : TendstoInMeasure P barB atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_of_l2_bound (b := fun k ↦ (vB : ℝ) / (n₁ k : ℝ))
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn₁)) ?_ ?_
    · filter_upwards [hn₁.eventually (eventually_ge_atTop 1)] with k hk1
      have hintQ := (sampleMean_gaussian_l2 hk1 0 vB).1
      rw [← (hB_law k).map_eq] at hintQ
      exact (integrable_map_measure (hmean_meas (n₁ k) 0).aestronglyMeasurable
        (hB_law k).aemeasurable).mp hintQ
    · filter_upwards [hn₁.eventually (eventually_ge_atTop 1)] with k hk1
      have hmap_int : ∫ y : Fin (n₁ k) → ℝ, ((n₁ k : ℝ)⁻¹ * (∑ i, y i) - 0) ^ 2 ∂P.map (B k) =
          ∫ ω : Ω, (barB k ω - 0) ^ 2 ∂P :=
        integral_map (hB_law k).aemeasurable (hmean_meas (n₁ k) 0).aestronglyMeasurable
      rw [← hmap_int, (hB_law k).map_eq, (sampleMean_gaussian_l2 hk1 0 vB).2]
  have hbarX_lim : TendstoInMeasure P barX atTop (fun _ ↦ θ) := by
    refine tendstoInMeasure_of_l2_bound (b := fun k ↦ (vX : ℝ) / (n₂ k : ℝ))
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn₂)) ?_ ?_
    · filter_upwards [hn₂.eventually (eventually_ge_atTop 1)] with k hk1
      have hintQ := (sampleMean_gaussian_l2 hk1 θ vX).1
      rw [← (hX_law k).map_eq] at hintQ
      exact (integrable_map_measure (hmean_meas (n₂ k) θ).aestronglyMeasurable
        (hX_law k).aemeasurable).mp hintQ
    · filter_upwards [hn₂.eventually (eventually_ge_atTop 1)] with k hk1
      have hmap_int : ∫ y : Fin (n₂ k) → ℝ, ((n₂ k : ℝ)⁻¹ * (∑ j, y j) - θ) ^ 2 ∂P.map (X k) =
          ∫ ω : Ω, (barX k ω - θ) ^ 2 ∂P :=
        integral_map (hX_law k).aemeasurable (hmean_meas (n₂ k) θ).aestronglyMeasurable
      rw [← hmap_int, (hX_law k).map_eq, (sampleMean_gaussian_l2 hk1 θ vX).2]
  set D_sub : ℕ → Ω → ℝ := fun k ω ↦
    ((∑ p ∈ K k ω, compositePool (B k ω) (X k ω) p) -
      (n k : ℝ) * (barB k ω + barX k ω)) / ((n₁ k + n k : ℕ) : ℝ)
  have hD_lim : TendstoInMeasure P D_sub atTop (fun _ ↦ 0) := by
    have hD_step : ∀ k, 2 ≤ n₁ k → 2 ≤ n₂ k →
        Integrable (fun ω ↦ (D_sub k ω - 0) ^ 2) P ∧
          ∫ ω, (D_sub k ω - 0) ^ 2 ∂P ≤ ((vB : ℝ) + (vX : ℝ)) / (n₁ k : ℝ) := by
      intro k hk1 hk2
      classical
      set U := Fin (n₁ k) × Fin (n₂ k)
      have hN_card : Fintype.card U = n₁ k * n₂ k := by simp [U]
      have hN2 : 2 ≤ Fintype.card U := by rw [hN_card]; nlinarith
      have hBX_aem : AEMeasurable (fun ω ↦ (B k ω, X k ω)) P :=
        (hB_law k).aemeasurable.prodMk (hX_law k).aemeasurable
      set Q_BX : Measure ((Fin (n₁ k) → ℝ) × (Fin (n₂ k) → ℝ)) := P.map (fun ω ↦ (B k ω, X k ω))
      have hQ_BX_fst : Q_BX.map Prod.fst = Measure.pi fun _ : Fin (n₁ k) ↦ gaussianReal 0 vB :=
        (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hBX_aem).trans
          (hB_law k).map_eq
      have hQ_BX_snd : Q_BX.map Prod.snd = Measure.pi fun _ : Fin (n₂ k) ↦ gaussianReal θ vX :=
        (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hBX_aem).trans
          (hX_law k).map_eq
      set Q_K := ProbabilityTheory.uniformSubsetMeasure U (n k)
      have hQ_K_prob : IsProbabilityMeasure Q_K :=
        ProbabilityTheory.isProbabilityMeasure_uniformSubsetMeasure (by rw [hN_card]; exact hn_le k)
      have hjoint_aem : AEMeasurable (fun ω ↦ ((B k ω, X k ω), K k ω)) P :=
        hBX_aem.prodMk (hK_law k).aemeasurable
      have hjoint_map : P.map (fun ω ↦ ((B k ω, X k ω), K k ω)) = Q_BX.prod Q_K := by
        rw [(hindep k).map_prod_eq_prod_map_map hBX_aem (hK_law k).aemeasurable,
          (hK_law k).map_eq]
      let g : ((Fin (n₁ k) → ℝ) × (Fin (n₂ k) → ℝ)) × Finset U → ℝ := fun z ↦
        (((∑ p ∈ z.2, compositePool z.1.1 z.1.2 p) -
          (n k : ℝ) * (((n₁ k : ℝ)⁻¹ * ∑ i, z.1.1 i) + ((n₂ k : ℝ)⁻¹ * ∑ j, z.1.2 j))) /
          ((n₁ k + n k : ℕ) : ℝ) - 0) ^ 2
      have hg_meas : Measurable g := by
        have hsumK : Measurable fun z : ((Fin (n₁ k) → ℝ) × (Fin (n₂ k) → ℝ)) × Finset U ↦
            ∑ p ∈ z.2, compositePool z.1.1 z.1.2 p := by
          have hrew : (fun z : ((Fin (n₁ k) → ℝ) × (Fin (n₂ k) → ℝ)) × Finset U ↦
              ∑ p ∈ z.2, compositePool z.1.1 z.1.2 p) =
              fun z ↦ ∑ p : U, if p ∈ z.2 then compositePool z.1.1 z.1.2 p else 0 := by
            ext z; simp
          rw [hrew]
          refine Finset.measurable_sum Finset.univ fun p _ ↦ ?_
          have hmem : MeasurableSet
              {z : ((Fin (n₁ k) → ℝ) × (Fin (n₂ k) → ℝ)) × Finset U | p ∈ z.2} := by
            change MeasurableSet (Prod.snd ⁻¹' {s : Finset U | p ∈ s})
            exact measurable_snd MeasurableSet.of_discrete
          have hcp : Measurable fun z : ((Fin (n₁ k) → ℝ) × (Fin (n₂ k) → ℝ)) × Finset U ↦
              compositePool z.1.1 z.1.2 p :=
            ((measurable_pi_apply p.1).comp (measurable_fst.comp measurable_fst)).add
              ((measurable_pi_apply p.2).comp (measurable_snd.comp measurable_fst))
          exact Measurable.ite hmem hcp measurable_const
        have hbM : Measurable fun z : ((Fin (n₁ k) → ℝ) × (Fin (n₂ k) → ℝ)) × Finset U ↦
            (n₁ k : ℝ)⁻¹ * ∑ i : Fin (n₁ k), z.1.1 i :=
          measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
            (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
        have hxM : Measurable fun z : ((Fin (n₁ k) → ℝ) × (Fin (n₂ k) → ℝ)) × Finset U ↦
            (n₂ k : ℝ)⁻¹ * ∑ j : Fin (n₂ k), z.1.2 j :=
          measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
            (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
        exact ((((hsumK.sub (measurable_const.mul (hbM.add hxM))).div_const _).sub
          measurable_const).pow_const 2)
      have hinner_bound : ∀ bx : (Fin (n₁ k) → ℝ) × (Fin (n₂ k) → ℝ),
          ∫ s : Finset U, g (bx, s) ∂Q_K ≤
            ((n₁ k : ℝ)⁻¹ * (∑ i, (bx.1 i - (n₁ k : ℝ)⁻¹ * ∑ i', bx.1 i') ^ 2) +
             (n₂ k : ℝ)⁻¹ * (∑ j, (bx.2 j - (n₂ k : ℝ)⁻¹ * ∑ j', bx.2 j') ^ 2)) / (n₁ k : ℝ) := by
        intro ⟨b, x⟩
        rcases eq_or_ne (n k) 0 with hnk0 | hnk_pos
        · have hQK_dirac : Q_K = Measure.dirac ∅ := by
            ext t ht
            dsimp [Q_K]
            rw [hnk0, ProbabilityTheory.uniformSubsetMeasure_def, Finset.powersetCard_zero,
              Finset.coe_singleton, uniformOn_singleton, Measure.dirac_apply' _ ht]
            by_cases hmem : (∅ : Finset U) ∈ t <;> simp [hmem]
          rw [hQK_dirac, integral_dirac]
          have hg0 : g ((b, x), ∅) = 0 := by simp [g, hnk0]
          rw [hg0]
          exact div_nonneg (add_nonneg
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) (by positivity)
        · have hnk1 : 1 ≤ n k := by omega
          have hnk_le_card : n k ≤ Fintype.card U := by rw [hN_card]; exact hn_le k
          have hm_pool : ((n₁ k * n₂ k : ℕ) : ℝ)⁻¹ * (∑ q : U, compositePool b x q) =
              ((n₁ k : ℝ)⁻¹ * ∑ i, b i) + ((n₂ k : ℝ)⁻¹ * ∑ j, x j) := by
            have hn₁_ne : (n₁ k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hn₂_ne : (n₂ k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [Fintype.sum_prod_type]
            simp only [compositePool_apply, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul]
            field_simp [hn₁_ne, hn₂_ne]
          have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hn_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnk_pos
          have htot_ne : ((n₁ k + n k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hg_ht : ∀ s : Finset U,
              g ((b, x), s) = ((n k : ℝ) / ((n₁ k + n k : ℕ) : ℝ) / (Fintype.card U : ℝ)) ^ 2 *
                (ProbabilityTheory.horvitzThompsonEst Q_K id (compositePool b x) s -
                 ∑ q : U, compositePool b x q) ^ 2 := by
            intro s
            rw [ProbabilityTheory.horvitzThompsonEst_def]
            have hterm : ∀ p ∈ id s,
                (ProbabilityTheory.inclusionProb Q_K id p)⁻¹ * compositePool b x p =
                  ((Fintype.card U : ℝ) / (n k : ℝ)) * compositePool b x p := fun p _ ↦ by
              dsimp [Q_K]
              rw [ProbabilityTheory.inclusionProb_uniformSubsetMeasure hnk1 hnk_le_card p, inv_div]
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
            have htot_eq : ∑ q : U, compositePool b x q =
                (Fintype.card U : ℝ) * (((n₁ k : ℝ)⁻¹ * ∑ i, b i) + ((n₂ k : ℝ)⁻¹ * ∑ j, x j)) := by
              rw [← hm_pool, hN_card]; push_cast; field_simp [hN_ne]
            rw [htot_eq]
            dsimp only [g, id]
            field_simp [hN_ne, hn_ne, htot_ne]
            ring
          simp_rw [hg_ht]
          rw [integral_const_mul]
          have hπ_pos : ∀ p : U, compositePool b x p ≠ 0 →
              0 < ProbabilityTheory.inclusionProb Q_K id p := fun p _ ↦ by
            dsimp [Q_K]
            rw [ProbabilityTheory.inclusionProb_uniformSubsetMeasure hnk1 hnk_le_card p]
            have : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk1
            have : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr (by omega)
            positivity
          have hunb := ProbabilityTheory.integral_horvitzThompsonEst (μ := Q_K) (S := id)
            (fun _ ↦ MeasurableSet.of_discrete) hπ_pos
          have hvar_srs := ProbabilityTheory.variance_horvitzThompsonEst_uniformSubsetMeasure
            (U := U) hN2 hnk1 hnk_le_card (compositePool b x)
          have hmse_eq : ∫ s, (ProbabilityTheory.horvitzThompsonEst Q_K id (compositePool b x) s -
                ∑ q : U, compositePool b x q) ^ 2 ∂Q_K =
              Var[ProbabilityTheory.horvitzThompsonEst Q_K id (compositePool b x); Q_K] := by
            rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hunb]
          rw [hmse_eq, hvar_srs]
          set V_emp : ℝ := ((n₁ k * n₂ k : ℕ) : ℝ)⁻¹ *
            ∑ p : U, (compositePool b x p -
              ((n₁ k * n₂ k : ℕ) : ℝ)⁻¹ * ∑ q : U, compositePool b x q) ^ 2
          have hV_eq := compositePool_empiricalVar_eq (by omega) (by omega) b x
          have hsum_sq_eq : (Fintype.card U : ℝ) * (∑ p : U, compositePool b x p ^ 2) -
              (∑ p : U, compositePool b x p) ^ 2 = (Fintype.card U : ℝ) ^ 2 * V_emp := by
            dsimp only [V_emp]
            rw [← hN_card]
            set mZ : ℝ := (Fintype.card U : ℝ)⁻¹ * ∑ q : U, compositePool b x q
            have hsq_exp : ∀ p : U, (compositePool b x p - mZ) ^ 2 =
                compositePool b x p ^ 2 - 2 * mZ * compositePool b x p + mZ ^ 2 := fun _ ↦ by ring
            simp_rw [hsq_exp]
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            dsimp only [mZ]
            field_simp [hN_ne]
            ring
          rw [hsum_sq_eq]
          have hV_nonneg : 0 ≤ V_emp :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have hN_ge2 : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hN2
          have hN1_pos : (0 : ℝ) < (Fintype.card U : ℝ) - 1 := by linarith
          have hn_le_N : (n k : ℝ) ≤ Fintype.card U := by exact_mod_cast hnk_le_card
          have hn_ge1 : (1 : ℝ) ≤ n k := by exact_mod_cast hnk1
          have hfpc_le1 : ((Fintype.card U : ℝ) - (n k : ℝ)) / ((Fintype.card U : ℝ) - 1) ≤ 1 := by
            rw [div_le_one hN1_pos]; linarith
          have hcoef_eq : ((n k : ℝ) / ((n₁ k + n k : ℕ) : ℝ) / (Fintype.card U : ℝ)) ^ 2 *
              ((((Fintype.card U : ℝ) - (n k : ℝ)) / ((n k : ℝ) * ((Fintype.card U : ℝ) - 1))) *
                ((Fintype.card U : ℝ) ^ 2 * V_emp)) =
              (((n k : ℝ) / ((n₁ k + n k : ℕ) : ℝ) ^ 2) *
                (((Fintype.card U : ℝ) - (n k : ℝ)) / ((Fintype.card U : ℝ) - 1))) * V_emp := by
            field_simp [hN_ne, hn_ne, htot_ne, hN1_pos.ne']
          rw [hcoef_eq]
          have hcoef_le : ((n k : ℝ) / ((n₁ k + n k : ℕ) : ℝ) ^ 2) *
              (((Fintype.card U : ℝ) - (n k : ℝ)) / ((Fintype.card U : ℝ) - 1)) ≤
              1 / (n₁ k : ℝ) := by
            have h1 : ((n k : ℝ) / ((n₁ k + n k : ℕ) : ℝ) ^ 2) *
                (((Fintype.card U : ℝ) - (n k : ℝ)) / ((Fintype.card U : ℝ) - 1)) ≤
                (n k : ℝ) / ((n₁ k + n k : ℕ) : ℝ) ^ 2 :=
              (mul_le_mul_of_nonneg_left hfpc_le1 (by positivity)).trans_eq (mul_one _)
            refine h1.trans ?_
            have hn₁_pos : (0 : ℝ) < n₁ k := Nat.cast_pos.mpr (by omega)
            have htot_pos : (0 : ℝ) < ((n₁ k + n k : ℕ) : ℝ) ^ 2 := by positivity
            rw [div_le_div_iff₀ htot_pos hn₁_pos, one_mul, Nat.cast_add]
            nlinarith [sq_nonneg ((n₁ k : ℝ) - (n k : ℝ))]
          calc ((n k : ℝ) / ((n₁ k + n k : ℕ) : ℝ) ^ 2) *
                (((Fintype.card U : ℝ) - (n k : ℝ)) / ((Fintype.card U : ℝ) - 1)) * V_emp
              ≤ (1 / (n₁ k : ℝ)) * V_emp := mul_le_mul_of_nonneg_right hcoef_le hV_nonneg
            _ = V_emp / (n₁ k : ℝ) := by ring
            _ = ((n₁ k : ℝ)⁻¹ * (∑ i, (b i - (n₁ k : ℝ)⁻¹ * ∑ i', b i') ^ 2) +
                 (n₂ k : ℝ)⁻¹ * (∑ j, (x j - (n₂ k : ℝ)⁻¹ * ∑ j', x j') ^ 2)) / (n₁ k : ℝ) := by
                rw [← hV_eq]
      set fB : (Fin (n₁ k) → ℝ) → ℝ := fun b ↦
        (n₁ k : ℝ)⁻¹ * ∑ i, (b i - (n₁ k : ℝ)⁻¹ * ∑ i', b i') ^ 2
      set fX : (Fin (n₂ k) → ℝ) → ℝ := fun x ↦
        (n₂ k : ℝ)⁻¹ * ∑ j, (x j - (n₂ k : ℝ)⁻¹ * ∑ j', x j') ^ 2
      have hvar_meas : ∀ m : ℕ, Measurable fun y : Fin m → ℝ ↦
          (m : ℝ)⁻¹ * ∑ i : Fin m, (y i - (m : ℝ)⁻¹ * ∑ i' : Fin m, y i') ^ 2 := fun m ↦
        measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
          ((measurable_pi_apply i).sub (measurable_const.mul
            (Finset.measurable_sum Finset.univ fun i' _ ↦ measurable_pi_apply i'))).pow_const 2)
      have hint_dom_B : Integrable (fun bx : (Fin (n₁ k) → ℝ) × (Fin (n₂ k) → ℝ) ↦ fB bx.1) Q_BX :=
        (integrable_map_measure (hvar_meas (n₁ k)).aestronglyMeasurable
          measurable_fst.aemeasurable).mp
          (hQ_BX_fst.symm ▸ (empiricalVar_gaussian_l1 (m := n₁ k) (by omega) 0 vB).1)
      have hint_dom_X : Integrable (fun bx : (Fin (n₁ k) → ℝ) × (Fin (n₂ k) → ℝ) ↦ fX bx.2) Q_BX :=
        (integrable_map_measure (hvar_meas (n₂ k)).aestronglyMeasurable
          measurable_snd.aemeasurable).mp
          (hQ_BX_snd.symm ▸ (empiricalVar_gaussian_l1 (m := n₂ k) (by omega) θ vX).1)
      have hdom_BX : Integrable (fun bx ↦ (fB bx.1 + fX bx.2) / (n₁ k : ℝ)) Q_BX :=
        (hint_dom_B.add hint_dom_X).div_const _
      have hg_int_prod : Integrable g (Q_BX.prod Q_K) := by
        rw [integrable_prod_iff hg_meas.aestronglyMeasurable]
        refine ⟨ae_of_all _ fun _ ↦ Integrable.of_finite,
          hdom_BX.mono' hg_meas.norm.aestronglyMeasurable.integral_prod_right'
            (ae_of_all _ fun bx ↦ ?_)⟩
        have hgnorm : (fun s : Finset U ↦ ‖g (bx, s)‖) = fun s ↦ g (bx, s) := by
          ext s; exact Real.norm_of_nonneg (sq_nonneg _)
        rw [hgnorm, Real.norm_of_nonneg (integral_nonneg fun s ↦ sq_nonneg _)]
        exact hinner_bound bx
      have hintP : Integrable (fun ω ↦ (D_sub k ω - 0) ^ 2) P :=
        (integrable_map_measure hg_meas.aestronglyMeasurable hjoint_aem).mp
          (hjoint_map.symm ▸ hg_int_prod)
      refine ⟨hintP, ?_⟩
      change ∫ ω, g ((B k ω, X k ω), K k ω) ∂P ≤ ((vB : ℝ) + (vX : ℝ)) / (n₁ k : ℝ)
      rw [← integral_map hjoint_aem hg_meas.aestronglyMeasurable, hjoint_map,
        integral_prod g hg_int_prod]
      calc ∫ bx, (∫ s, g (bx, s) ∂Q_K) ∂Q_BX
          ≤ ∫ bx, ((fB bx.1 + fX bx.2) / (n₁ k : ℝ)) ∂Q_BX :=
            integral_mono hg_int_prod.integral_prod_left hdom_BX hinner_bound
        _ = ((∫ b, fB b ∂(Measure.pi fun _ : Fin (n₁ k) ↦ gaussianReal 0 vB)) +
             (∫ x, fX x ∂(Measure.pi fun _ : Fin (n₂ k) ↦ gaussianReal θ vX))) / (n₁ k : ℝ) := by
            rw [integral_div, integral_add hint_dom_B hint_dom_X, ← hQ_BX_fst, ← hQ_BX_snd,
              integral_map measurable_fst.aemeasurable (hvar_meas (n₁ k)).aestronglyMeasurable,
              integral_map measurable_snd.aemeasurable (hvar_meas (n₂ k)).aestronglyMeasurable]
        _ ≤ ((vB : ℝ) + (vX : ℝ)) / (n₁ k : ℝ) :=
            div_le_div_of_nonneg_right
              (add_le_add (empiricalVar_gaussian_l1 (m := n₁ k) (by omega) 0 vB).2
                (empiricalVar_gaussian_l1 (m := n₂ k) (by omega) θ vX).2)
              (by positivity)
    refine tendstoInMeasure_of_l2_bound
      (b := fun k ↦ ((vB : ℝ) + (vX : ℝ)) / (n₁ k : ℝ))
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn₁)) ?_ ?_
    · filter_upwards [hn₁.eventually (eventually_ge_atTop 2),
        hn₂.eventually (eventually_ge_atTop 2)] with k hk1 hk2
      exact (hD_step k hk1 hk2).1
    · filter_upwards [hn₁.eventually (eventually_ge_atTop 2),
        hn₂.eventually (eventually_ge_atTop 2)] with k hk1 hk2
      exact (hD_step k hk1 hk2).2
  have hWhat_lim : TendstoInMeasure P W_hat atTop (fun _ ↦ a * θ) := by
    have hmain := tendstoInMeasure_add_local
      (tendstoInMeasure_add_local hbarB_lim
        (tendstoInMeasure_const_smul_seq ha hbarX_lim))
      hD_lim
    have hlim_eq : (fun _ : Ω ↦ (0 + a * θ) + 0) = fun _ : Ω ↦ a * θ := by ext; ring
    rw [hlim_eq] at hmain
    refine hmain.congr' ?_ EventuallyEq.rfl
    filter_upwards [hn₁.eventually (eventually_ge_atTop 1)] with k hk1
    classical
    have hK_card : ∀ᵐ ω ∂P, (K k ω).card = n k := by
      rw [ae_iff]
      let bad : Finset (Finset (Fin (n₁ k) × Fin (n₂ k))) :=
        Finset.univ.filter fun s ↦ ¬s.card = n k
      have hpre : {ω | ¬(K k ω).card = n k} = K k ⁻¹' (bad : Set _) := by
        ext ω; simp [bad]
      rw [hpre, ← Measure.map_apply_of_aemeasurable (hK_law k).aemeasurable
        bad.measurableSet, (hK_law k).map_eq, ProbabilityTheory.uniformSubsetMeasure_def,
        uniformOn_apply_finset]
      have hinter_empty :
          ((Finset.univ : Finset (Fin (n₁ k) × Fin (n₂ k))).powersetCard (n k)) ∩ bad = ∅ := by
        ext s; simp [bad, Finset.mem_powersetCard]
      simp [hinter_empty]
    filter_upwards [hK_card] with ω hcard
    dsimp [W_hat, barB, barX, D_sub]
    rw [empiricalGaussianMin_def, compositeProportion_def, hcard]
    simp only [compositePool_apply]
    have hn₁_ne : (n₁ k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htot_ne : ((n₁ k + n k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn₁_ne, htot_ne]
    push_cast
    ring
  have hW_lim : TendstoInMeasure P W atTop (fun _ ↦ a * θ) := by
    have hsum := tendstoInMeasure_add_local hW_diff hWhat_lim
    have h0 : (fun _ : Ω ↦ 0 + a * θ) = fun _ ↦ a * θ := by ext; ring
    have hfn : (fun k ω ↦ (W k ω - W_hat k ω) + W_hat k ω) = W := by ext k ω; ring
    rw [h0, hfn] at hsum
    exact hsum
  have hKS_B := tendstoInMeasure_ks_gaussian_triangular hn₁ 0 hvB fun k ↦ (hB_law k).map_eq
  have hKS_X := tendstoInMeasure_ks_gaussian_triangular hn₂ θ hvX fun k ↦ (hX_law k).map_eq
  have hW_abs : TendstoInMeasure P (fun k ω ↦ |W k ω - a * θ|) atTop (fun _ ↦ 0) := by
    rw [tendstoInMeasure_iff_norm] at hW_lim ⊢
    intro ε hε
    refine (hW_lim ε hε).congr fun k ↦ ?_
    congr 1; ext ω; simp [Real.norm_eq_abs]
  have hato_lim : ∀ r : ℝ, 0 ≤ r →
      TendstoInMeasure P (fun k ω ↦ atomicEmpiricalRecall (B k ω) (W k ω) r)
        atTop (fun _ ↦ limitingAtomicRecall θ σ_B a r) := by
    intro r hr
    have htarget_eq : cdf (gaussianReal 0 vB) (a * θ + r) - cdf (gaussianReal 0 vB) (a * θ - r) =
        limitingAtomicRecall θ σ_B a r := by
      rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hvB,
        TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hvB, sub_zero, sub_zero,
        hsqrt_vB, ← stdNormalCdf_def, ← stdNormalCdf_def,
        show (a * θ - r) / σ_B = -((r - a * θ) / σ_B) by ring, stdNormalCdf_neg,
        show (a * θ + r) / σ_B = (r + a * θ) / σ_B by ring, limitingAtomicRecall_def]
      ring
    set err_ato : ℕ → Ω → ℝ := fun k ω ↦
      2 * (if hk : 1 ≤ n₁ k then
            ProbabilityTheory.kolmogorovSmirnovDist
              (@TauCeti.Probability.empiricalMeasureOfFintype ℝ _ (Fin (n₁ k)) _ ⟨⟨0, hk⟩⟩ (B k ω))
              (gaussianReal 0 vB)
          else 0) +
        (2 / (Real.sqrt (2 * Real.pi) * σ_B)) * |W k ω - a * θ|
    have herr_lim : TendstoInMeasure P err_ato atTop (fun _ ↦ 0) := by
      have h1 := tendstoInMeasure_const_smul_seq (c := fun _ ↦ (2 : ℝ)) tendsto_const_nhds hKS_B
      have h2 := tendstoInMeasure_const_smul_seq
        (c := fun _ ↦ 2 / (Real.sqrt (2 * Real.pi) * σ_B)) tendsto_const_nhds hW_abs
      have h12 := tendstoInMeasure_add_local h1 h2
      have h0 : (fun _ : Ω ↦ (2 : ℝ) * 0 + 2 / (Real.sqrt (2 * Real.pi) * σ_B) * 0) =
          fun _ ↦ 0 := by ext; ring
      rw [h0] at h12
      exact h12
    rw [tendstoInMeasure_iff_norm] at herr_lim ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (herr_lim ε hε)
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hn₁.eventually (eventually_ge_atTop 1)] with k hk1
    refine measure_mono fun ω hω ↦ ?_
    let _ : Nonempty (Fin (n₁ k)) := ⟨⟨0, hk1⟩⟩
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
    have h1 : |atomicEmpiricalRecall (B k ω) (W k ω) r -
        (cdf (gaussianReal 0 vB) (W k ω + r) - cdf (gaussianReal 0 vB) (W k ω - r))| ≤
        2 * ProbabilityTheory.kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (B k ω) : Measure ℝ)
          (gaussianReal 0 vB) := by
      simpa [atomicEmpiricalRecall_def, Fintype.card_fin] using
        empiricalRecall_sub_gaussian_abs_le (B k ω) (W k ω) r 0 hvB hr
    have hlip1 := abs_cdf_gaussianReal_sub_le 0 hvB (W k ω + r) (a * θ + r)
    have hlip2 := abs_cdf_gaussianReal_sub_le 0 hvB (W k ω - r) (a * θ - r)
    rw [hsqrt_vB, show W k ω + r - (a * θ + r) = W k ω - a * θ by ring] at hlip1
    rw [hsqrt_vB, show W k ω - r - (a * θ - r) = W k ω - a * θ by ring] at hlip2
    have htri : |atomicEmpiricalRecall (B k ω) (W k ω) r - limitingAtomicRecall θ σ_B a r| ≤
        err_ato k ω := by
      rw [← htarget_eq]
      dsimp [err_ato]
      simp only [hk1, ↓reduceDIte]
      have hsplit : atomicEmpiricalRecall (B k ω) (W k ω) r -
          (cdf (gaussianReal 0 vB) (a * θ + r) - cdf (gaussianReal 0 vB) (a * θ - r)) =
          (atomicEmpiricalRecall (B k ω) (W k ω) r -
            (cdf (gaussianReal 0 vB) (W k ω + r) - cdf (gaussianReal 0 vB) (W k ω - r))) +
          (cdf (gaussianReal 0 vB) (W k ω + r) - cdf (gaussianReal 0 vB) (a * θ + r)) -
          (cdf (gaussianReal 0 vB) (W k ω - r) - cdf (gaussianReal 0 vB) (a * θ - r)) := by
        ring
      have habs : |atomicEmpiricalRecall (B k ω) (W k ω) r -
          (cdf (gaussianReal 0 vB) (a * θ + r) - cdf (gaussianReal 0 vB) (a * θ - r))| ≤
          |atomicEmpiricalRecall (B k ω) (W k ω) r -
            (cdf (gaussianReal 0 vB) (W k ω + r) - cdf (gaussianReal 0 vB) (W k ω - r))| +
          |cdf (gaussianReal 0 vB) (W k ω + r) - cdf (gaussianReal 0 vB) (a * θ + r)| +
          |cdf (gaussianReal 0 vB) (W k ω - r) - cdf (gaussianReal 0 vB) (a * θ - r)| := by
        rw [hsplit]
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hsum_lip : |W k ω - a * θ| / (Real.sqrt (2 * Real.pi) * σ_B) +
          |W k ω - a * θ| / (Real.sqrt (2 * Real.pi) * σ_B) =
          2 / (Real.sqrt (2 * Real.pi) * σ_B) * |W k ω - a * θ| := by ring
      linarith
    exact hω.trans (htri.trans (le_abs_self _))
  have hcomp_lim : ∀ r : ℝ, 0 ≤ r →
      TendstoInMeasure P (fun k ω ↦ compositeEmpiricalRecall (B k ω) (X k ω) (W k ω) r)
        atTop (fun _ ↦ limitingCompositeRecall θ σ_c a r) := by
    intro r hr
    have htarget_eq :
        cdf (gaussianReal θ (vB + vX)) (a * θ + r) -
          cdf (gaussianReal θ (vB + vX)) (a * θ - r) =
        limitingCompositeRecall θ σ_c a r := by
      rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one θ hvBX,
        TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one θ hvBX,
        hsqrt_vBX, ← stdNormalCdf_def, ← stdNormalCdf_def,
        show (a * θ - r - θ) / σ_c = -((r + (1 - a) * θ) / σ_c) by ring, stdNormalCdf_neg,
        show (a * θ + r - θ) / σ_c = (r - (1 - a) * θ) / σ_c by ring,
        limitingCompositeRecall_def]
      ring
    set err_comp : ℕ → Ω → ℝ := fun k ω ↦
      2 * ((if hk1 : 1 ≤ n₁ k then
              ProbabilityTheory.kolmogorovSmirnovDist
                (@TauCeti.Probability.empiricalMeasureOfFintype ℝ _
                  (Fin (n₁ k)) _ ⟨⟨0, hk1⟩⟩ (B k ω))
                (gaussianReal 0 vB)
            else 0) +
           (if hk2 : 1 ≤ n₂ k then
              ProbabilityTheory.kolmogorovSmirnovDist
                (@TauCeti.Probability.empiricalMeasureOfFintype ℝ _
                  (Fin (n₂ k)) _ ⟨⟨0, hk2⟩⟩ (X k ω))
                (gaussianReal θ vX)
            else 0)) +
        (2 / (Real.sqrt (2 * Real.pi) * σ_c)) * |W k ω - a * θ|
    have herr_lim : TendstoInMeasure P err_comp atTop (fun _ ↦ 0) := by
      have h1 := tendstoInMeasure_const_smul_seq (c := fun _ ↦ (2 : ℝ)) tendsto_const_nhds
        (tendstoInMeasure_add_local hKS_B hKS_X)
      have h2 := tendstoInMeasure_const_smul_seq
        (c := fun _ ↦ 2 / (Real.sqrt (2 * Real.pi) * σ_c)) tendsto_const_nhds hW_abs
      have h12 := tendstoInMeasure_add_local h1 h2
      have h0 : (fun _ : Ω ↦ (2 : ℝ) * (0 + 0) + 2 / (Real.sqrt (2 * Real.pi) * σ_c) * 0) =
          fun _ ↦ 0 := by ext; ring
      rw [h0] at h12
      exact h12
    rw [tendstoInMeasure_iff_norm] at herr_lim ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (herr_lim ε hε)
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hn₁.eventually (eventually_ge_atTop 1),
      hn₂.eventually (eventually_ge_atTop 1)] with k hk1 hk2
    refine measure_mono fun ω hω ↦ ?_
    let _ : Nonempty (Fin (n₁ k)) := ⟨⟨0, hk1⟩⟩
    let _ : Nonempty (Fin (n₂ k)) := ⟨⟨0, hk2⟩⟩
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
    have h1 : |compositeEmpiricalRecall (B k ω) (X k ω) (W k ω) r -
        (cdf (gaussianReal θ (vB + vX)) (W k ω + r) -
          cdf (gaussianReal θ (vB + vX)) (W k ω - r))| ≤
        2 * ProbabilityTheory.kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (compositePool (B k ω) (X k ω)) :
            Measure ℝ)
          (gaussianReal θ (vB + vX)) := by
      simpa [compositeEmpiricalRecall_def, Fintype.card_prod, Fintype.card_fin] using
        empiricalRecall_sub_gaussian_abs_le (compositePool (B k ω) (X k ω))
          (W k ω) r θ hvBX hr
    have hks_le := ks_compositePool_le (B k ω) (X k ω) θ vB vX
    have hlip1 := abs_cdf_gaussianReal_sub_le θ hvBX (W k ω + r) (a * θ + r)
    have hlip2 := abs_cdf_gaussianReal_sub_le θ hvBX (W k ω - r) (a * θ - r)
    rw [hsqrt_vBX, show W k ω + r - (a * θ + r) = W k ω - a * θ by ring] at hlip1
    rw [hsqrt_vBX, show W k ω - r - (a * θ - r) = W k ω - a * θ by ring] at hlip2
    have htri :
        |compositeEmpiricalRecall (B k ω) (X k ω) (W k ω) r -
          limitingCompositeRecall θ σ_c a r| ≤ err_comp k ω := by
      rw [← htarget_eq]
      dsimp [err_comp]
      simp only [hk1, hk2, ↓reduceDIte]
      have hsplit : compositeEmpiricalRecall (B k ω) (X k ω) (W k ω) r -
          (cdf (gaussianReal θ (vB + vX)) (a * θ + r) -
            cdf (gaussianReal θ (vB + vX)) (a * θ - r)) =
          (compositeEmpiricalRecall (B k ω) (X k ω) (W k ω) r -
            (cdf (gaussianReal θ (vB + vX)) (W k ω + r) -
              cdf (gaussianReal θ (vB + vX)) (W k ω - r))) +
          (cdf (gaussianReal θ (vB + vX)) (W k ω + r) -
            cdf (gaussianReal θ (vB + vX)) (a * θ + r)) -
          (cdf (gaussianReal θ (vB + vX)) (W k ω - r) -
            cdf (gaussianReal θ (vB + vX)) (a * θ - r)) := by ring
      have habs : |compositeEmpiricalRecall (B k ω) (X k ω) (W k ω) r -
          (cdf (gaussianReal θ (vB + vX)) (a * θ + r) -
            cdf (gaussianReal θ (vB + vX)) (a * θ - r))| ≤
          |compositeEmpiricalRecall (B k ω) (X k ω) (W k ω) r -
            (cdf (gaussianReal θ (vB + vX)) (W k ω + r) -
              cdf (gaussianReal θ (vB + vX)) (W k ω - r))| +
          |cdf (gaussianReal θ (vB + vX)) (W k ω + r) -
            cdf (gaussianReal θ (vB + vX)) (a * θ + r)| +
          |cdf (gaussianReal θ (vB + vX)) (W k ω - r) -
            cdf (gaussianReal θ (vB + vX)) (a * θ - r)| := by
        rw [hsplit]
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hsum_lip : |W k ω - a * θ| / (Real.sqrt (2 * Real.pi) * σ_c) +
          |W k ω - a * θ| / (Real.sqrt (2 * Real.pi) * σ_c) =
          2 / (Real.sqrt (2 * Real.pi) * σ_c) * |W k ω - a * θ| := by ring
      linarith
    exact hω.trans (htri.trans (le_abs_self _))
  have hfpr_lim : ∀ r : ℝ, 0 ≤ r →
      TendstoInMeasure P
        (fun k ω ↦ gaussianFalsePositiveRate (B k ω) (X k ω) (δ k) (W k ω) r)
        atTop (fun _ ↦ limitingGaussianFPR r) := by
    intro r hr
    set u_k : ℕ → ℝ := fun k ↦
      4 * ((n₁ k * n₂ k : ℕ) : ℝ) * δ k / Real.sqrt (2 * Real.pi)
    have hu_lim : Tendsto u_k atTop (𝓝 0) := by
      have h1 := (hδ_lim.const_mul 4).div_const (Real.sqrt (2 * Real.pi))
      simpa [u_k, mul_assoc] using h1
    refine TauCeti.tendstoInMeasure_of_tendsto_measure_rate_lt_dist
      (rate := fun k ↦ if u_k k < 1 / 2 then 2 * u_k k else 1) ?_ ?_
    · have h0 : Tendsto (fun k ↦ 2 * u_k k) atTop (𝓝 0) := by
        simpa using hu_lim.const_mul 2
      refine h0.congr' ?_
      filter_upwards [hu_lim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
        with k hk
      exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hn₂.eventually (eventually_ge_atTop 1),
        hu_lim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk2 huk
      have hempty : {ω : Ω | (if u_k k < 1 / 2 then 2 * u_k k else 1) <
          dist (gaussianFalsePositiveRate (B k ω) (X k ω) (δ k) (W k ω) r)
            (limitingGaussianFPR r)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
          huk, ↓reduceIte, Real.dist_eq]
        obtain ⟨hε_le, hbound⟩ := gaussianFalsePositiveRate_sub_abs_le
          hk2 (B k ω) (X k ω) (hδ_pos k) (W k ω) hr
        have hε_lt1 : (gaussianReal (W k ω) 1).real
            (toleranceNeighborhood (B k ω) (X k ω) (δ k)) < 1 := by linarith [hε_le, huk]
        have h1_sub : 1 / 2 ≤ 1 - (gaussianReal (W k ω) 1).real
            (toleranceNeighborhood (B k ω) (X k ω) (δ k)) := by linarith [hε_le, huk]
        calc |gaussianFalsePositiveRate (B k ω) (X k ω) (δ k) (W k ω) r -
              limitingGaussianFPR r|
            ≤ (gaussianReal (W k ω) 1).real (toleranceNeighborhood (B k ω) (X k ω) (δ k)) /
                (1 - (gaussianReal (W k ω) 1).real
                  (toleranceNeighborhood (B k ω) (X k ω) (δ k))) := hbound hε_lt1
          _ ≤ u_k k / (1 / 2) := by
              refine div_le_div₀ (by positivity [hδ_pos k]) hε_le (by norm_num) h1_sub
          _ = 2 * u_k k := by ring
      change (0 : ℝ≥0∞) = P _
      rw [hempty, measure_empty]
  exact ⟨ha_mem, hW_lim, hato_lim, hcomp_lim, hfpr_lim⟩

/-- Joint intended-domain non-vacuity witness for `gaussianRecallLimit`: for any $\theta \in
\mathbb{R}$ and $\sigma_B, \sigma_X > 0$, there exists an explicit Borel probability space
$(\Omega, P)$ carrying independent nondegenerate Gaussian atomic facts, rule instances, and uniform
without replacement subset selections with interior limiting mixture $a = 1 / 2$ satisfying every
hypothesis of `gaussianRecallLimit`. -/
theorem exists_gaussianRecallLimit_witness
    {θ σ_B σ_X : ℝ} (hσB : 0 < σ_B) (hσX : 0 < σ_X) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n₁ n₂ n : ℕ → ℕ) (δ : ℕ → ℝ)
      (B : (k : ℕ) → Ω → Fin (n₁ k) → ℝ)
      (X : (k : ℕ) → Ω → Fin (n₂ k) → ℝ)
      (K : (k : ℕ) → Ω → Finset (Fin (n₁ k) × Fin (n₂ k))),
      Tendsto n₁ atTop atTop ∧
      Tendsto n₂ atTop atTop ∧
      (∀ k, n k ≤ n₁ k * n₂ k) ∧
      Tendsto (fun k ↦ compositeProportion (n₁ k) (n k)) atTop (𝓝 (1 / 2 : ℝ)) ∧
      (∀ k, 0 < δ k) ∧
      Tendsto (fun k ↦ ((n₁ k * n₂ k : ℕ) : ℝ) * δ k) atTop (𝓝 0) ∧
      (∀ k, HasLaw (B k)
        (Measure.pi fun _ : Fin (n₁ k) ↦ gaussianReal 0 ⟨σ_B ^ 2, sq_nonneg _⟩) P) ∧
      (∀ k, HasLaw (X k)
        (Measure.pi fun _ : Fin (n₂ k) ↦ gaussianReal θ ⟨σ_X ^ 2, sq_nonneg _⟩) P) ∧
      (∀ k, HasLaw (K k)
        (ProbabilityTheory.uniformSubsetMeasure (Fin (n₁ k) × Fin (n₂ k)) (n k)) P) ∧
      (∀ k, IndepFun (fun ω ↦ (B k ω, X k ω)) (K k) P ∧ IndepFun (B k) (X k) P) ∧
      TendstoInMeasure P (fun k ω ↦ empiricalGaussianMin (B k ω) (X k ω) (K k ω))
        atTop (fun _ ↦ (1 / 2 : ℝ) * θ) := by
  have hn_le : ∀ k, k + 2 ≤ (k + 2) * (k + 2) := fun k ↦ by nlinarith
  let Ωk : ℕ → Type := fun k ↦
    ((Fin (k + 2) → ℝ) × (Fin (k + 2) → ℝ)) × Finset (Fin (k + 2) × Fin (k + 2))
  let μB : (k : ℕ) → Measure (Fin (k + 2) → ℝ) :=
    fun k ↦ Measure.pi fun _ : Fin (k + 2) ↦ gaussianReal 0 ⟨σ_B ^ 2, sq_nonneg _⟩
  let μX : (k : ℕ) → Measure (Fin (k + 2) → ℝ) :=
    fun k ↦ Measure.pi fun _ : Fin (k + 2) ↦ gaussianReal θ ⟨σ_X ^ 2, sq_nonneg _⟩
  let μK : (k : ℕ) → Measure (Finset (Fin (k + 2) × Fin (k + 2))) :=
    fun k ↦ ProbabilityTheory.uniformSubsetMeasure (Fin (k + 2) × Fin (k + 2)) (k + 2)
  let _hB_prob : ∀ k, IsProbabilityMeasure (μB k) := fun k ↦
    @Measure.pi.instIsProbabilityMeasure _ _ _ _
      (fun _ : Fin (k + 2) ↦ gaussianReal 0 ⟨σ_B ^ 2, sq_nonneg _⟩)
      fun _ ↦ instIsProbabilityMeasureGaussianReal _ _
  let _hX_prob : ∀ k, IsProbabilityMeasure (μX k) := fun k ↦
    @Measure.pi.instIsProbabilityMeasure _ _ _ _
      (fun _ : Fin (k + 2) ↦ gaussianReal θ ⟨σ_X ^ 2, sq_nonneg _⟩)
      fun _ ↦ instIsProbabilityMeasureGaussianReal _ _
  let _hK_prob : ∀ k, IsProbabilityMeasure (μK k) := fun k ↦
    ProbabilityTheory.isProbabilityMeasure_uniformSubsetMeasure
      (by simp [Fintype.card_prod, Fintype.card_fin])
  let μBX : (k : ℕ) → Measure ((Fin (k + 2) → ℝ) × (Fin (k + 2) → ℝ)) :=
    fun k ↦ (μB k).prod (μX k)
  let _hBX_prob : ∀ k, IsProbabilityMeasure (μBX k) := fun k ↦ by dsimp [μBX]; infer_instance
  let μk : (k : ℕ) → Measure (Ωk k) := fun k ↦ (μBX k).prod (μK k)
  let _hμk_prob : ∀ k, IsProbabilityMeasure (μk k) := fun k ↦ by dsimp [μk]; infer_instance
  let Ω := (k : ℕ) → Ωk k
  let P : Measure Ω := Measure.infinitePi μk
  let _hP_prob : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have ha : Tendsto (fun k ↦ compositeProportion (k + 2) (k + 2)) atTop (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [compositeProportion_def]
    have hpos : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hpos]; ring
  have hδ_pos : ∀ k : ℕ, 0 < (((k + 2 : ℕ) : ℝ)⁻¹ ^ 3) := fun _ ↦ by positivity
  have hδ_lim : Tendsto
      (fun k : ℕ ↦ (((k + 2) * (k + 2) : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ)⁻¹ ^ 3)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    refine hinv.congr fun k ↦ ?_
    have hpos : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hpos]
  have heval_law : ∀ k, HasLaw (fun ω : Ω ↦ ω k) (μk k) P :=
    fun k ↦ (measurePreserving_eval_infinitePi μk k).hasLaw
  have hB_law : ∀ k, HasLaw (fun ω : Ω ↦ (ω k).1.1) (μB k) P := fun k ↦
    ((measurePreserving_fst (μ := μB k) (ν := μX k)).comp
      (measurePreserving_fst (μ := μBX k) (ν := μK k))).hasLaw.comp (heval_law k)
  have hX_law : ∀ k, HasLaw (fun ω : Ω ↦ (ω k).1.2) (μX k) P := fun k ↦
    ((measurePreserving_snd (μ := μB k) (ν := μX k)).comp
      (measurePreserving_fst (μ := μBX k) (ν := μK k))).hasLaw.comp (heval_law k)
  have hK_law : ∀ k, HasLaw (fun ω : Ω ↦ (ω k).2) (μK k) P := fun k ↦
    (measurePreserving_snd (μ := μBX k) (ν := μK k)).hasLaw.comp (heval_law k)
  have hindep : ∀ k, IndepFun (fun ω : Ω ↦ ((ω k).1.1, (ω k).1.2)) (fun ω : Ω ↦ (ω k).2) P ∧
      IndepFun (fun ω : Ω ↦ (ω k).1.1) (fun ω : Ω ↦ (ω k).1.2) P := fun k ↦ by
    have heval : P.map (fun ω : Ω ↦ ω k) = μk k := (heval_law k).map_eq
    have hm1 : Measurable (fun ω : Ω ↦ (ω k).1) := measurable_fst.comp (measurable_pi_apply k)
    have hm2 : Measurable (fun ω : Ω ↦ (ω k).2) := measurable_snd.comp (measurable_pi_apply k)
    have h1 : P.map (fun ω : Ω ↦ (ω k).1) = μBX k := by
      change P.map (Prod.fst ∘ fun ω : Ω ↦ ω k) = μBX k
      rw [← Measure.map_map measurable_fst (measurable_pi_apply k), heval]
      exact (measurePreserving_fst (μ := μBX k) (ν := μK k)).map_eq
    refine ⟨?_, ?_⟩
    · rw [indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable]
      have h3 : P.map (fun ω : Ω ↦ (ω k).2) = μK k := by
        change P.map (Prod.snd ∘ fun ω : Ω ↦ ω k) = μK k
        rw [← Measure.map_map measurable_snd (measurable_pi_apply k), heval]
        exact (measurePreserving_snd (μ := μBX k) (ν := μK k)).map_eq
      rw [show P.map (fun ω : Ω ↦ ((ω k).1, (ω k).2)) = μk k by simpa [Prod.mk.eta] using heval,
        h1, h3]
    · rw [indepFun_iff_map_prod_eq_prod_map_map (hB_law k).aemeasurable
        (hX_law k).aemeasurable, (hB_law k).map_eq, (hX_law k).map_eq]
      simpa [Prod.mk.eta] using h1
  have hdiff0 : TendstoInMeasure P
      (fun k (ω : Ω) ↦ empiricalGaussianMin ((ω k).1.1) ((ω k).1.2) ((ω k).2) -
        empiricalGaussianMin ((ω k).1.1) ((ω k).1.2) ((ω k).2)) atTop (fun _ ↦ 0) := by
    rw [tendstoInMeasure_iff_norm]; intro ε hε; simp [hε.not_ge]
  have hlim := (gaussianRecallLimit hσB hσX (tendsto_add_atTop_nat 2) (tendsto_add_atTop_nat 2)
    hn_le ha hδ_pos hδ_lim hB_law hX_law hK_law (fun k ↦ (hindep k).1) hdiff0).2.1
  exact ⟨Ω, inferInstance, P, inferInstance, (fun k ↦ k + 2), (fun k ↦ k + 2), (fun k ↦ k + 2),
    (fun k ↦ ((k + 2 : ℕ) : ℝ)⁻¹ ^ 3), (fun k ω ↦ (ω k).1.1), (fun k ω ↦ (ω k).1.2),
    (fun k ω ↦ (ω k).2), tendsto_add_atTop_nat 2, tendsto_add_atTop_nat 2, hn_le, ha, hδ_pos,
    hδ_lim, hB_law, hX_law, hK_law, hindep, hlim⟩

end Papers.arxiv_2610_16233
