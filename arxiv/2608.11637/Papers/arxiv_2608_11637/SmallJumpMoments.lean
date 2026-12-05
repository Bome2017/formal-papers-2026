module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, Wei Xu, "Uniform Local Asymptotics
   for Lévy Processes with Subexponential Jumps", arXiv:2608.11637,
   https://arxiv.org/abs/2608.11637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11637.BigJumpMoment

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Small-Jump Scale Tightness, Uniform Variance/Drift Estimate, and Exponential Moment

Formalizes Lemma 3.1(1)–(2) (`\label{Lemma.302}`) and Proposition 3.4 (`\label{Prop.306}`) of
`arXiv:2608.11637`:
- `lemma_302_part1`: scale tightness $\limsup_{K \to \infty} \limsup_{t \to \infty}
  \mathbf{P}(|M_t| \ge K b(t)) = 0$.
- `prop_306`: uniform bound $\sup_{t \ge t_0} \bigl(t / b(t)^2 + t \int_{-\infty}^1
  (|y / b(t)|^2 \wedge |y / b(t)|)\,\nu(dy)\bigr) < \infty$.
- `lemma_302_part2`: uniform exponential moment
  $\sup_{t \ge t_0} \mathbf{E}[\exp(M_t / b(t))] < \infty$.

## Main declarations

- `Papers.«arxiv-2608.11637».lemma_302_part1`
- `Papers.«arxiv-2608.11637».prop_306`
- `Papers.«arxiv-2608.11637».lemma_302_part2`

## Source correspondence

- `26LocalProbSub1001.tex` (`arXiv:2608.11637`), Section 3 (lines 656–664) and Section 3.1
  (lines 1079–1247).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_11637

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology Asymptotics

/-- **Lemma 3.1(1)** (`\label{Lemma.302}`, L656–659, L1079–1108): scale tightness of `smallJumpLaw`
under Condition 1.1(1)–(2). -/
theorem lemma_302_part1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
    {σ : ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν) {α : ℝ}
    (hα : α ∈ Ioc (1 : ℝ) 2) (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    {b : ℝ → ℝ} (hb : SatisfiesFluctuationScale P X α b) :
    limsup (fun K : ℝ ↦ limsup (fun t : ℝ ↦ smallJumpLaw σ ν t {y | K * b t ≤ |y|}) atTop)
      atTop = 0 := by
  let := hX.isProbabilityMeasure; have hα0 : 0 ≤ α := zero_le_one.trans hα.1.le
  have hν_mom := (integrable_posPart_rpow_iff hX hα).mp hmom
  obtain ⟨C, hC_pos, hC⟩ := integral_abs_rpow_bigJumpLaw_le hX hα hν_mom
  obtain ⟨c, hc_pos, hbt_ge⟩ := hb.exists_rpow_le
  refine nonpos_iff_eq_zero.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_); rw [zero_add]
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  have hevX : ∀ᶠ K : ℝ in atTop, ∀ᶠ t : ℝ in atTop, P {ω | (K / 2) * b t ≤ |X t ω|} < ε / 2 :=
    (tendsto_id.atTop_div_const (r := (2 : ℝ)) zero_lt_two).eventually (hb.eventually_prob_lt hε2)
  have hevZ : ∀ᶠ K : ℝ in atTop, ENNReal.ofReal (C * (2 / (c * K)) ^ α) ≤ ε / 2 := by
    have ht0 : Tendsto (fun K : ℝ ↦ ENNReal.ofReal (C * (2 / (c * K)) ^ α)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]; refine ENNReal.tendsto_ofReal ?_
      rw [show (0 : ℝ) = C * 0 ^ α by rw [Real.zero_rpow (zero_lt_one.trans hα.1).ne', mul_zero]]
      exact Tendsto.const_mul C (Tendsto.rpow_const
        (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hc_pos)) (Or.inr hα0))
    exact (ht0.eventually (gt_mem_nhds hε2)).mono fun _ h ↦ h.le
  apply limsup_le_of_le ⟨0, fun _ _ ↦ zero_le⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hevX, hevZ] with K hK_pos hXK hZK
  apply limsup_le_of_le ⟨0, fun _ _ ↦ zero_le⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hbt_ge, hXK] with t ht_pos hbt hXt
  have hr_pos : 0 < (K / 2) * b t := mul_pos (half_pos hK_pos) (hb.pos t)
  have hconv : smallJumpLaw σ ν t {y | K * b t ≤ |y|} ≤
      P {ω | K / 2 * b t ≤ |X t ω|} + bigJumpLaw ν t {z | K / 2 * b t ≤ |z|} := by
    set μ₁ := smallJumpLaw σ ν t; set μ₂ := bigJumpLaw ν t; set r := K / 2 * b t
    have hm2 : MeasurableSet {z : ℝ | r ≤ |z|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    have hsub : {y : ℝ | 2 * r ≤ |y|} ×ˢ {z : ℝ | r ≤ |z|}ᶜ ⊆
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {w : ℝ | r ≤ |w|} := by
      intro ⟨y, z⟩ ⟨hy, hz⟩; change r ≤ |y + z|
      have hz' : |z| < r := not_le.mp hz; have hy' : 2 * r ≤ |y| := hy
      have htri := abs_add_le (y + z) (-z); rw [add_neg_cancel_right, abs_neg] at htri; linarith
    have hprod : μ₁ {y | 2 * r ≤ |y|} * μ₂ {z | r ≤ |z|}ᶜ ≤ (μ₁ ∗ μ₂) {w | r ≤ |w|} := by
      rw [← Measure.prod_prod, Measure.conv, Measure.map_apply measurable_add hm2]
      exact measure_mono hsub
    have hsplit : μ₁ {y | 2 * r ≤ |y|} ≤ (μ₁ ∗ μ₂) {w | r ≤ |w|} + μ₂ {z | r ≤ |z|} := by
      calc μ₁ {y | 2 * r ≤ |y|}
          = μ₁ {y | 2 * r ≤ |y|} * (μ₂ {z | r ≤ |z|}ᶜ + μ₂ {z | r ≤ |z|}) := by
            rw [add_comm, measure_add_measure_compl hm2, measure_univ, mul_one]
        _ ≤ (μ₁ ∗ μ₂) {w | r ≤ |w|} + μ₂ {z | r ≤ |z|} := by
            rw [mul_add]
            exact add_le_add hprod (by simpa using mul_le_mul_of_nonneg_right prob_le_one zero_le)
    rwa [show 2 * (K / 2 * b t) = K * b t by ring,
      ← map_eq_smallJumpLaw_conv_bigJumpLaw hX ht_pos.le,
      Measure.map_apply (hX.isLevyProcess.measurable_eval ht_pos.le) hm2] at hsplit
  have hmark : bigJumpLaw ν t {z | K / 2 * b t ≤ |z|} ≤
      ENNReal.ofReal (C * (2 / (c * K)) ^ α) := by
    have hdiv := markov_ofReal_le (S := {z : ℝ | K / 2 * b t ≤ |z|})
      (Real.rpow_pos_of_pos hr_pos α) (continuous_abs.rpow_const fun _ ↦ Or.inr hα0).measurable
      (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (integrable_abs_rpow_bigJumpLaw hX hα hν_mom ht_pos.le)
      (fun z hz ↦ Real.rpow_le_rpow hr_pos.le hz hα0) (hC t ht_pos.le)
    refine hdiv.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcb : (c * K / 2) ^ α * t ≤ (K / 2 * b t) ^ α := by
      calc (c * K / 2) ^ α * t = ((K / 2) * (c * t ^ (1 / α))) ^ α := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow hc_pos.le (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le,
              one_div_mul_cancel (zero_lt_one.trans hα.1).ne', Real.rpow_one,
              show (c * K / 2) ^ α = (K / 2 * c) ^ α by ring_nf,
              Real.mul_rpow (by positivity) hc_pos.le, mul_assoc]
        _ ≤ (K / 2 * b t) ^ α := Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_left hbt (by positivity)) hα0
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hr_pos α), show 2 / (c * K) = (c * K / 2)⁻¹ by field_simp,
      Real.inv_rpow (by positivity)]
    calc C * t = C * ((c * K / 2) ^ α)⁻¹ * ((c * K / 2) ^ α * t) := by
          field_simp [(Real.rpow_pos_of_pos (by positivity : 0 < c * K / 2) α).ne']
      _ ≤ C * ((c * K / 2) ^ α)⁻¹ * (K / 2 * b t) ^ α :=
          mul_le_mul_of_nonneg_left hcb (by positivity)
  calc smallJumpLaw σ ν t {y | K * b t ≤ |y|}
      ≤ P {ω | K / 2 * b t ≤ |X t ω|} + bigJumpLaw ν t {z | K / 2 * b t ≤ |z|} := hconv
    _ ≤ ε / 2 + ε / 2 := add_le_add hXt.le (hmark.trans hZK)
    _ = ε := ENNReal.add_halves ε

lemma smallJumpLaw_split_neg {σ : ℝ} {ν : Measure ℝ} (hσ : 0 ≤ σ) (hν : IsLevyMeasure ν)
    (hint : Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) ν) {a : ℝ} (ha : 1 ≤ a) {t : ℝ} (ht : 0 ≤ t) :
    let ν_mid := ν.restrict (Ioc (-a) 1); let ν_neg := ν.restrict (Iic (-a))
    smallJumpLaw σ ν t = (Measure.dirac (-(t * ∫ y, y ∂ν_neg)) ∗ smallJumpLaw σ ν_mid t) ∗
      compoundPoissonSemigroup ν_neg t.toNNReal := by
  intro ν_mid ν_neg; let := isFiniteMeasure_restrict_Iic_neg hν (zero_lt_one.trans_le ha)
  have hint_neg : Integrable (fun y : ℝ ↦ y) ν_neg :=
    hint.integrableOn.neg.congr_fun (fun y (hy : y ≤ -a) ↦ by
      have hneg : y < 0 := by linarith
      have hy_ge1 : 1 ≤ |y| := by rw [abs_of_neg hneg]; linarith
      simp only [Pi.neg_apply]
      rw [min_eq_left (by rw [← sq_abs]; nlinarith), abs_of_neg hneg, neg_neg])
      measurableSet_Iic
  rw [Measure.conv_comm (Measure.dirac _) _, Measure.conv_assoc]
  refine Measure.ext_of_charFun (funext fun z ↦ ?_)
  rw [charFun_smallJumpLaw_of_params hσ hν hint ht z, charFun_conv,
    charFun_smallJumpLaw_of_params hσ (hν.restrict _) hint.integrableOn ht z,
    charFun_shifted_compoundPoisson hint_neg ht z, ← Complex.exp_add]; congr 1
  rw [show ν_mid.restrict (Iic 1) = ν.restrict (Ioc (-a) 1) by
    rw [Measure.restrict_restrict measurableSet_Iic, inter_eq_right.mpr Ioc_subset_Iic_self]]
  have hint_all := (integrable_cexp_sub_one_sub_linear hint z).integrableOn (s := Iic 1)
  rw [(Iic_union_Ioc_eq_Iic (by linarith : -a ≤ 1)).symm] at hint_all ⊢
  rw [setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 (mem_Ioc.mp h2).1)
    measurableSet_Ioc hint_all.left_of_union hint_all.right_of_union]
  change (t : ℂ) * (-((σ ^ 2 / 2 * z ^ 2 : ℝ) : ℂ) +
    ((∫ y, _ ∂ν_neg) + ∫ y in Ioc (-a) 1, _ ∂ν)) = _; ring

lemma secondMoment_smallJumpLaw_le {σ : ℝ} {μ : Measure ℝ} (hσ : 0 ≤ σ)
    (hμ : IsLevyMeasure μ) (hint : Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) μ)
    (hsq : IntegrableOn (fun y : ℝ ↦ y ^ 2) (Iic 1) μ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun y : ℝ ↦ y ^ 2) (smallJumpLaw σ μ t) ∧
      ∫ y, y ^ 2 ∂(smallJumpLaw σ μ t) ≤ t * (σ ^ 2 + ∫ y in Iic (1 : ℝ), y ^ 2 ∂μ) := by
  set ξ := smallJumpLaw σ μ t; set V : ℝ := t * (σ ^ 2 + ∫ y in Iic (1 : ℝ), y ^ 2 ∂μ)
  have hV_nn : 0 ≤ V :=
    mul_nonneg ht (add_nonneg (sq_nonneg σ) (integral_nonneg fun _ ↦ sq_nonneg _))
  set A : ℝ := 2 * t * ∫ y in Iic (1 : ℝ), y ^ 2 ∂μ
  let z : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hz_pos : ∀ k : ℕ, 0 < z k := fun k ↦ by dsimp [z]; positivity
  have hfk_le : ∀ k : ℕ, ∫⁻ y, ENNReal.ofReal (2 * (1 - Real.cos (z k * y)) / (z k) ^ 2) ∂ξ ≤
      ENNReal.ofReal (V + (z k) ^ 2 * A ^ 2) := fun k ↦ by
    have hcos_int : Integrable (fun y : ℝ ↦ 2 * (1 - Real.cos (z k * y)) / (z k) ^ 2) ξ :=
      Integrable.of_bound (by fun_prop) (4 / (z k) ^ 2) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg
          (div_nonneg (by linarith [Real.cos_le_one (z k * y)]) (sq_nonneg _))]
        exact div_le_div_of_nonneg_right
          (by linarith [Real.neg_one_le_cos (z k * y)]) (sq_nonneg _))
    rw [← ofReal_integral_eq_lintegral_ofReal hcos_int (ae_of_all _ fun y ↦
      div_nonneg (by linarith [Real.cos_le_one (z k * y)]) (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcexp_int : Integrable (fun y : ℝ ↦ Complex.exp ((z k : ℂ) * (y : ℂ) * Complex.I)) ξ :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y ↦ by
        rw [show (z k : ℂ) * (y : ℂ) * Complex.I = ((z k * y : ℝ) : ℂ) * Complex.I by
          push_cast; rfl, Complex.norm_exp_ofReal_mul_I])
    have hre_char : (charFun ξ (z k)).re = ∫ y, Real.cos (z k * y) ∂ξ := by
      rw [charFun_apply_real, ← Complex.reCLM_apply,
        (Complex.reCLM.integral_comp_comm hcexp_int).symm]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; rw [Complex.reCLM_apply, show (z k : ℂ) * (y : ℂ) * Complex.I =
          ((z k * y : ℝ) : ℂ) * Complex.I by push_cast; rfl]; exact Complex.exp_ofReal_mul_I_re _)
    have hint_lhs : ∫ y, 2 * (1 - Real.cos (z k * y)) / (z k) ^ 2 ∂ξ =
        2 * (1 - (charFun ξ (z k)).re) / (z k) ^ 2 := by
      simp_rw [div_eq_mul_inv, mul_assoc]
      rw [integral_const_mul, integral_mul_const,
        integral_sub (integrable_const 1) (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦
          by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)),
        integral_const, probReal_univ, smul_eq_mul, one_mul, hre_char]
    rw [hint_lhs, charFun_smallJumpLaw_of_params hσ hμ hint ht (z k)]
    obtain ⟨hI_re, hI_im⟩ := cexp_Iic_re_im hint (z k)
    set I_int : ℂ := ∫ y in Iic (1 : ℝ), (Complex.exp ((z k * y : ℝ) * Complex.I) - 1 -
      ((z k * y : ℝ) * Complex.I)) ∂μ
    set w : ℂ := (t : ℂ) * (-((σ ^ 2 / 2 * (z k) ^ 2 : ℝ) : ℂ) + I_int)
    have hw_re : w.re = -t * (σ ^ 2 / 2 * (z k) ^ 2 +
        ∫ y in Iic (1 : ℝ), (1 - Real.cos (z k * y)) ∂μ) := by
      dsimp only [w]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_re, Complex.neg_re, Complex.ofReal_re, hI_re]; ring
    have hw_re_nonpos : w.re ≤ 0 := by
      rw [hw_re]
      have hnn : 0 ≤ ∫ y in Iic (1 : ℝ), (1 - Real.cos (z k * y)) ∂μ :=
        setIntegral_nonneg measurableSet_Iic fun y _ ↦ by linarith [Real.cos_le_one (z k * y)]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (add_nonneg (by positivity) hnn)
    have hneg_wre_le : -w.re ≤ (z k) ^ 2 / 2 * V := by
      rw [hw_re]
      have hcos_le : ∫ y in Iic (1 : ℝ), (1 - Real.cos (z k * y)) ∂μ ≤
          (z k) ^ 2 / 2 * ∫ y in Iic (1 : ℝ), y ^ 2 ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono ((hsq.const_mul ((z k) ^ 2 / 2)).mono' (by fun_prop)
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (by linarith [Real.cos_le_one (z k * y)])]
            linarith [Real.one_sub_sq_div_two_le_cos (x := z k * y),
              show (z k * y) ^ 2 / 2 = (z k) ^ 2 / 2 * y ^ 2 by ring]))
          (hsq.const_mul _) fun y ↦ by
            linarith [Real.one_sub_sq_div_two_le_cos (x := z k * y),
              show (z k * y) ^ 2 / 2 = (z k) ^ 2 / 2 * y ^ 2 by ring]
      dsimp [V]; nlinarith
    have hw_im_le : |w.im| ≤ (z k) ^ 2 * A := by
      have hw_im : w.im = t * I_int.im := by
        dsimp only [w]; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
          Complex.neg_im, Complex.ofReal_im]; ring
      rw [hw_im, abs_mul, abs_of_nonneg ht, hI_im]
      have h2sq : ∀ u : ℝ, |u - Real.sin u| ≤ 2 * u ^ 2 := fun u ↦ by
        by_cases hu : |u| ≤ 1
        · exact (Real.abs_sub_sin_le u).trans (by rw [← sq_abs]; nlinarith [abs_nonneg u])
        · have htri : |u - Real.sin u| ≤ |u| + |Real.sin u| := by
            simpa using abs_sub_le u 0 (Real.sin u)
          have h1 : |u - Real.sin u| ≤ |u| + 1 := htri.trans (by linarith [Real.abs_sin_le_one u])
          rw [← sq_abs]; nlinarith [not_le.mp hu]
      have hbound : ‖∫ y in Iic (1 : ℝ), (Real.sin (z k * y) - z k * y) ∂μ‖ ≤
          ∫ y in Iic (1 : ℝ), 2 * (z k) ^ 2 * y ^ 2 ∂μ :=
        (norm_integral_le_integral_norm _).trans (integral_mono
          ((hsq.const_mul (2 * (z k) ^ 2)).mono' (by fun_prop) (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_sub_comm]
            exact (h2sq (z k * y)).trans_eq (by ring)))
          (hsq.const_mul _) fun y ↦ by
            rw [Real.norm_eq_abs, abs_sub_comm]; exact (h2sq (z k * y)).trans_eq (by ring))
      rw [Real.norm_eq_abs, integral_const_mul] at hbound; dsimp [A]; nlinarith
    have hexp_re : 1 - (Complex.exp w).re ≤ -w.re + w.im ^ 2 / 2 := by
      rw [Complex.exp_re]
      have hexp1 : Real.exp w.re ≤ 1 := Real.exp_le_one_iff.mpr hw_re_nonpos
      have hcos_nn : 0 ≤ 1 - Real.cos w.im := by linarith [Real.cos_le_one w.im]
      have hcos_sq : 1 - Real.cos w.im ≤ w.im ^ 2 / 2 := by
        linarith [Real.one_sub_sq_div_two_le_cos (x := w.im)]
      nlinarith [Real.add_one_le_exp w.re, Real.exp_pos w.re]
    rw [div_le_iff₀ (sq_pos_of_pos (hz_pos k))]
    have him_sq : w.im ^ 2 ≤ (z k) ^ 4 * A ^ 2 := by
      rw [← sq_abs w.im]; nlinarith [mul_self_le_mul_self (abs_nonneg w.im) hw_im_le]
    nlinarith [sq_pos_of_pos (hz_pos k)]
  have hz_tend : Tendsto z atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hpt_tend : ∀ y : ℝ, Tendsto (fun k : ℕ ↦
      ENNReal.ofReal (2 * (1 - Real.cos (z k * y)) / (z k) ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (y ^ 2))) := fun y ↦ by
    refine ENNReal.tendsto_ofReal ?_
    by_cases hy : y = 0
    · subst hy; simp
    · simp_rw [show ∀ k : ℕ, 2 * (1 - Real.cos (z k * y)) / (z k) ^ 2 =
          y ^ 2 * (Real.sin (z k * y / 2) / (z k * y / 2)) ^ 2 from fun k ↦ by
        have hc2 := Real.cos_two_mul (z k * y / 2); have hs2 := Real.sin_sq (z k * y / 2)
        rw [show 2 * (z k * y / 2) = z k * y by ring] at hc2
        field_simp [(hz_pos k).ne', hy]; nlinarith]
      simpa using ((Real.tendsto_sin_div_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (hz_tend.mul_const y).div_const 2,
          Eventually.of_forall fun k ↦ div_ne_zero (mul_ne_zero (hz_pos k).ne' hy)
            two_ne_zero⟩)).pow 2).const_mul (y ^ 2)
  have hfatou : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂ξ ≤ ENNReal.ofReal V := by
    calc ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂ξ
        = ∫⁻ y, liminf (fun k : ℕ ↦
            ENNReal.ofReal (2 * (1 - Real.cos (z k * y)) / (z k) ^ 2)) atTop ∂ξ :=
          lintegral_congr fun y ↦ (hpt_tend y).liminf_eq.symm
      _ ≤ liminf (fun k : ℕ ↦ ∫⁻ y,
            ENNReal.ofReal (2 * (1 - Real.cos (z k * y)) / (z k) ^ 2) ∂ξ) atTop :=
          lintegral_liminf_le fun _ ↦ by fun_prop
      _ ≤ liminf (fun k : ℕ ↦ ENNReal.ofReal (V + (z k) ^ 2 * A ^ 2)) atTop :=
          liminf_le_liminf (Eventually.of_forall hfk_le)
      _ = ENNReal.ofReal V := (ENNReal.tendsto_ofReal (by
          simpa using tendsto_const_nhds.add ((hz_tend.pow 2).mul_const (A ^ 2)))).liminf_eq
  have hint_sq : Integrable (fun y : ℝ ↦ y ^ 2) ξ := by
    refine ⟨(by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    exact (lintegral_congr fun y ↦ by rw [Real.eNorm_eq_ofReal (sq_nonneg y)]).trans_lt
      (hfatou.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hint_sq, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun y ↦ sq_nonneg y)] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff hV_nn).mp hfatou

private lemma integrableOn_min_one_div_sq {ν : Measure ℝ} (hν : IsLevyMeasure ν) (s : ℝ) :
    IntegrableOn (fun y : ℝ ↦ min 1 ((y / s) ^ 2)) (Iic 1) ν := by
  refine (hν.integrable_min_one_norm_sq.integrableOn.const_mul (max 1 (1 / s ^ 2))).mono'
    (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _)), Real.norm_eq_abs, sq_abs, div_pow]
  rcases le_total 1 (y ^ 2) with hy | hy
  · rw [min_eq_left hy]; exact (min_le_left _ _).trans (by linarith [le_max_left 1 (1 / s ^ 2)])
  · rw [min_eq_right hy]; refine (min_le_right _ _).trans ?_
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (by rw [← one_div]; exact le_max_right 1 (1 / s ^ 2))
      (sq_nonneg y)

private lemma integrableOn_min_scaled_Iic {ν : Measure ℝ}
    (hint : Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) ν) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ ↦ min (|y / a| ^ 2) |y / a|) (Iic 1) ν := by
  refine (hint.integrableOn.const_mul (a⁻¹ + (a ^ 2)⁻¹)).mono'
    (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (abs_nonneg _)), sq_abs, abs_div,
    abs_of_pos ha, div_pow]
  by_cases hy1 : |y| ≤ 1
  · rw [min_eq_sq_of_abs_le hy1]; refine (min_le_left _ _).trans ?_
    rw [div_eq_mul_inv, mul_comm]
    nlinarith [sq_nonneg y, mul_nonneg (inv_nonneg.mpr ha.le) (sq_nonneg y)]
  · rw [min_eq_abs_of_not_le hy1]; refine (min_le_right _ _).trans ?_
    rw [div_eq_mul_inv, mul_comm]
    nlinarith [abs_nonneg y, mul_nonneg (inv_nonneg.mpr (sq_nonneg a)) (abs_nonneg y)]

private lemma prop_306_scaled_Iic_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ : ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν)
    {a : ℝ} (ha_ge1 : 1 ≤ a) :
    ∫ y in Iic (1 : ℝ), min (|y / a| ^ 2) |y / a| ∂ν ≤
      (∫ y in Iic (1 : ℝ), min 1 ((y / a) ^ 2) ∂ν) + ∫ y in Iic (-a), |y / a| ∂ν := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha_ge1
  have hmin_int1 := integrableOn_min_one_div_sq hX.isLevyMeasure a
  have habs_ind : IntegrableOn ((Iic (-a)).indicator (fun y : ℝ ↦ |y / a|)) (Iic 1) ν := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic,
      inter_eq_left.mpr (Iic_subset_Iic.mpr (by linarith))]
    simpa [abs_div, abs_of_pos ha_pos, div_eq_mul_inv] using
      (hX.integrableOn_abs_Iic_neg ha_ge1).mul_const a⁻¹
  have hadd : IntegrableOn (fun y : ℝ ↦ min 1 ((y / a) ^ 2) +
      (Iic (-a)).indicator (fun y' : ℝ ↦ |y' / a|) y) (Iic 1) ν :=
    hmin_int1.add habs_ind
  calc ∫ y in Iic (1 : ℝ), min (|y / a| ^ 2) |y / a| ∂ν
      ≤ ∫ y in Iic (1 : ℝ), (min 1 ((y / a) ^ 2) +
          (Iic (-a)).indicator (fun y' : ℝ ↦ |y' / a|) y) ∂ν := by
        refine setIntegral_mono_on (integrableOn_min_scaled_Iic hX.integrable_min_abs_sq ha_pos)
          hadd measurableSet_Iic fun y (hy : y ≤ 1) ↦ ?_
        by_cases hya : y ≤ -a
        · rw [indicator_of_mem hya]
          linarith [min_le_right (|y / a| ^ 2) |y / a|, le_min zero_le_one (sq_nonneg (y / a))]
        · rw [indicator_of_notMem hya, add_zero, sq_abs]
          have habs_le : |y / a| ≤ 1 := by
            rw [abs_div, abs_of_pos ha_pos, div_le_one ha_pos]
            exact abs_le.mpr ⟨(not_le.mp hya).le, hy.trans ha_ge1⟩
          have hsq_le : (y / a) ^ 2 ≤ 1 := by
            rw [← sq_abs (y / a)]; nlinarith [abs_nonneg (y / a)]
          rw [min_eq_right hsq_le]
          exact min_le_left _ _
    _ = (∫ y in Iic (1 : ℝ), min 1 ((y / a) ^ 2) ∂ν) + ∫ y in Iic (-a), |y / a| ∂ν := by
        rw [show (∫ y in Iic (1 : ℝ), (min 1 ((y / a) ^ 2) +
            (Iic (-a)).indicator (fun y' : ℝ ↦ |y' / a|) y) ∂ν) =
            (∫ y in Iic (1 : ℝ), min 1 ((y / a) ^ 2) ∂ν) +
              ∫ y in Iic (1 : ℝ), (Iic (-a)).indicator (fun y' : ℝ ↦ |y' / a|) y ∂ν from
          integral_add hmin_int1 habs_ind,
          integral_indicator (μ := ν.restrict (Iic 1)) measurableSet_Iic,
          Measure.restrict_restrict measurableSet_Iic,
          inter_eq_left.mpr (Iic_subset_Iic.mpr (by linarith))]

private lemma prop_306_negTail_mean_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ : ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν)
    {t a c C₀ C₁ K₂ : ℝ} (ht_nn : 0 ≤ t) (hc_pos : 0 < c) (ha_ge1 : 1 ≤ a)
    (hC₀ : C₀ = σ ^ 2 * (1 / c ^ 2) + C₁ + 1) (hC₁_nn : 0 ≤ C₁)
    (hst1 : t / a ^ 2 ≤ 1 / c ^ 2) (hst2 : t * ∫ y in Iic (1 : ℝ), min 1 ((y / a) ^ 2) ∂ν ≤ C₁)
    (hMt_C₀ : smallJumpLaw σ ν t {y | K₂ * a ≤ |y|} < ENNReal.ofReal (Real.exp (-C₀) / 4)) :
    t * ∫ y in Iic (-a), |y / a| ∂ν ≤ K₂ + 2 * Real.sqrt C₀ := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha_ge1
  have hC₀_pos : 0 < C₀ := by rw [hC₀]; positivity
  set ν_mid := ν.restrict (Ioc (-a) 1); set ν_neg := ν.restrict (Iic (-a))
  let := isFiniteMeasure_restrict_Iic_neg hX.isLevyMeasure ha_pos
  set mY : ℝ := -(t * ∫ y, y ∂ν_neg); set ξ := smallJumpLaw σ ν_mid t
  set μY := Measure.dirac mY ∗ ξ; set μJ := compoundPoissonSemigroup ν_neg t.toNNReal
  have hsplit := smallJumpLaw_split_neg hX.sigma_nonneg hX.isLevyMeasure hX.integrable_min_abs_sq
    ha_ge1 ht_nn
  have hrate_le : t * ν.real (Iic (-a)) ≤ C₁ := by
    have hsub : Iic (-a) ⊆ Iic (1 : ℝ) := Iic_subset_Iic.mpr (by linarith)
    have hfin_a : ν (Iic (-a)) ≠ ∞ := by
      rw [← Measure.restrict_apply_univ]; exact measure_ne_top ν_neg _
    have h1 : ν.real (Iic (-a)) ≤ ∫ y in Iic (1 : ℝ), min 1 ((y / a) ^ 2) ∂ν :=
      calc ν.real (Iic (-a)) = ∫ _ in Iic (-a), (1 : ℝ) ∂ν := by simp
        _ ≤ ∫ y in Iic (-a), min 1 ((y / a) ^ 2) ∂ν :=
            setIntegral_mono_on (integrableOn_const (hs := hfin_a))
              ((integrableOn_min_one_div_sq hX.isLevyMeasure a).mono_set hsub) measurableSet_Iic
              fun y (hy : y ≤ -a) ↦ le_min le_rfl (by
                have hdiv : 1 ≤ -y / a := (one_le_div ha_pos).mpr (by linarith)
                nlinarith [show (y / a) ^ 2 = (-y / a) ^ 2 by ring])
        _ ≤ ∫ y in Iic (1 : ℝ), min 1 ((y / a) ^ 2) ∂ν :=
            setIntegral_mono_set (integrableOn_min_one_div_sq hX.isLevyMeasure a)
              (ae_of_all _ fun _ ↦ le_min zero_le_one (sq_nonneg _)) hsub.eventuallySubset
    exact (mul_le_mul_of_nonneg_left h1 ht_nn).trans hst2
  have hJ0_ge : Real.exp (-C₀) ≤ μJ.real {0} := by
    by_cases h0 : ν_neg Set.univ = 0
    · have hJ : μJ = Measure.dirac 0 := by simp [μJ, Measure.measure_univ_eq_zero.mp h0]
      rw [hJ]; simp [Real.exp_le_one_iff, neg_nonpos.mpr hC₀_pos.le]
    · let : IsProbabilityMeasure (ProbabilityTheory.cond ν_neg Set.univ) :=
        cond_isProbabilityMeasure h0
      have hexp := exp_neg_le_compoundPoissonMeasure_real_singleton_zero
        ((ν_neg Set.univ).toNNReal * t.toNNReal) (ProbabilityTheory.cond ν_neg Set.univ)
      rw [← compoundPoissonSemigroup_def] at hexp
      refine (Real.exp_le_exp.mpr ?_).trans hexp
      rw [neg_le_neg_iff, NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal, Real.coe_toNNReal t ht_nn,
        Measure.restrict_apply_univ, ← measureReal_def, mul_comm]
      have hσc : 0 ≤ σ ^ 2 * (1 / c ^ 2) := by positivity
      exact hrate_le.trans (by rw [hC₀]; linarith)
  have hY_tail : μY.real (Ici (K₂ * a)) ≤ 1 / 4 := by
    have hprod_le : μY (Ici (K₂ * a)) * μJ {0} ≤ (smallJumpLaw σ ν t) {y | K₂ * a ≤ |y|} := by
      rw [hsplit]
      calc μY (Ici (K₂ * a)) * μJ {0}
          = (μY.prod μJ) (Ici (K₂ * a) ×ˢ {0}) := (Measure.prod_prod _ _).symm
        _ ≤ (μY ∗ μJ) (Ici (K₂ * a)) := by
            rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ici]
            exact measure_mono fun ⟨y, z⟩ ⟨hy, hz⟩ ↦ by
              simp only [mem_singleton_iff] at hz; subst hz; simpa using hy
        _ ≤ (μY ∗ μJ) {y | K₂ * a ≤ |y|} :=
            measure_mono fun y (hy : K₂ * a ≤ y) ↦ hy.trans (le_abs_self y)
    have hreal_prod : μY.real (Ici (K₂ * a)) * μJ.real {0} ≤ Real.exp (-C₀) / 4 := by
      rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hprod_le.trans hMt_C₀.le)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    nlinarith [Real.exp_pos (-C₀), measureReal_nonneg (μ := μY) (s := Ici (K₂ * a))]
  have hmY_eq : mY / a = t * ∫ y in Iic (-a), |y / a| ∂ν := by
    dsimp only [mY, ν_neg]
    rw [show -(t * ∫ y in Iic (-a), y ∂ν) / a = t * ∫ y in Iic (-a), (-y / a) ∂ν by
      have h1 : ∫ y in Iic (-a), (-y / a) ∂ν = -(∫ y in Iic (-a), y ∂ν) / a := by
        simp_rw [neg_div]; rw [integral_neg, integral_div]
      rw [h1]; ring]
    congr 1; refine setIntegral_congr_fun measurableSet_Iic fun y (hy : y ≤ -a) ↦ ?_
    rw [abs_of_neg (div_neg_of_neg_of_pos (by linarith) ha_pos), neg_div]
  rw [← hmY_eq]
  by_cases hcase : mY ≤ K₂ * a
  · exact ((div_le_iff₀ ha_pos).mpr hcase).trans (by linarith [Real.sqrt_nonneg C₀])
  · set d : ℝ := mY - K₂ * a; have hd_pos : 0 < d := sub_pos.mpr (not_le.mp hcase)
    have hdir_apply : μY (Ici (K₂ * a)) = ξ (Ici (-d)) := by
      dsimp only [μY]
      rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ici, Measure.dirac_prod,
        Measure.map_apply measurable_prodMk_left (measurable_add measurableSet_Ici)]
      congr 1; ext z; simp only [mem_preimage, mem_Ici, d]; constructor <;> intro h <;> linarith
    have hξ_Iio : 3 / 4 ≤ ξ.real (Iio (-d)) := by
      have hcompl : ξ.real (Ici (-d)) + ξ.real (Iio (-d)) = 1 := by
        rw [← compl_Iio, add_comm, measureReal_add_measureReal_compl measurableSet_Iio,
          probReal_univ]
      have hξ_Ici : ξ.real (Ici (-d)) ≤ 1 / 4 := by
        rwa [measureReal_def, hdir_apply, ← measureReal_def] at hY_tail
      linarith
    have hsq_mid : IntegrableOn (fun y : ℝ ↦ y ^ 2) (Iic 1) ν_mid ∧
        t * (σ ^ 2 + ∫ y in Iic (1 : ℝ), y ^ 2 ∂ν_mid) ≤ C₀ * a ^ 2 := by
      have hrest : ν_mid.restrict (Iic 1) = ν.restrict (Ioc (-a) 1) := by
        rw [Measure.restrict_restrict measurableSet_Iic, inter_eq_right.mpr Ioc_subset_Iic_self]
      have hpt_eq : ∀ y ∈ Ioc (-a) 1, y ^ 2 = a ^ 2 * min 1 ((y / a) ^ 2) := fun y hy ↦ by
        have h1 : (y / a) ^ 2 ≤ 1 := by
          rw [div_pow, div_le_one (sq_pos_of_pos ha_pos), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr ⟨hy.1.le, hy.2.trans ha_ge1⟩) 2
        rw [min_eq_right h1, div_pow]; field_simp [ha_pos.ne']
      refine ⟨by dsimp only [IntegrableOn, ν_mid]; rw [hrest]
                 exact (((integrableOn_min_one_div_sq hX.isLevyMeasure a).mono_set
                   Ioc_subset_Iic_self).const_mul (a ^ 2)).congr
                   (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ (hpt_eq y hy).symm), ?_⟩
      have hint_le : ∫ y in Iic (1 : ℝ), y ^ 2 ∂ν_mid ≤
          a ^ 2 * ∫ y in Iic (1 : ℝ), min 1 ((y / a) ^ 2) ∂ν := by
        rw [show ∫ y in Iic (1 : ℝ), y ^ 2 ∂ν_mid = ∫ y in Ioc (-a) 1, y ^ 2 ∂ν by
            dsimp only [ν_mid]; rw [Measure.restrict_restrict measurableSet_Iic,
              inter_eq_right.mpr Ioc_subset_Iic_self],
          setIntegral_congr_fun measurableSet_Ioc hpt_eq, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_mono_set
          (integrableOn_min_one_div_sq hX.isLevyMeasure a)
          (ae_of_all _ fun _ ↦ le_min zero_le_one (sq_nonneg _))
          Ioc_subset_Iic_self.eventuallySubset) (sq_nonneg a)
      have ht_a2 : t ≤ a ^ 2 * (1 / c ^ 2) := by
        have := (div_le_iff₀ (sq_pos_of_pos ha_pos)).mp hst1; linarith
      calc t * (σ ^ 2 + ∫ y in Iic (1 : ℝ), y ^ 2 ∂ν_mid)
          ≤ t * σ ^ 2 + a ^ 2 * (t * ∫ y in Iic (1 : ℝ), min 1 ((y / a) ^ 2) ∂ν) := by
            nlinarith [sq_nonneg a]
        _ ≤ a ^ 2 * (1 / c ^ 2) * σ ^ 2 + a ^ 2 * C₁ :=
            add_le_add (mul_le_mul_of_nonneg_right ht_a2 (sq_nonneg σ))
              (mul_le_mul_of_nonneg_left hst2 (sq_nonneg a))
        _ ≤ C₀ * a ^ 2 := by rw [hC₀]; nlinarith [sq_nonneg a]
    obtain ⟨hξ_sq_int, hξ_sq_le⟩ := secondMoment_smallJumpLaw_le hX.sigma_nonneg
      (hX.isLevyMeasure.restrict _) hX.integrable_min_abs_sq.integrableOn hsq_mid.1 ht_nn
    have hmark_real := markov_real_ofReal_le (S := Iio (-d)) (sq_pos_of_pos hd_pos)
      (by fun_prop : Measurable fun z : ℝ ↦ z ^ 2) (fun _ ↦ sq_nonneg _) hξ_sq_int
      (fun z (hz : z < -d) ↦ by nlinarith) hξ_sq_le
    have hcheb : d ^ 2 * (3 / 4) ≤ C₀ * a ^ 2 := by nlinarith [sq_nonneg d]
    have hd_le : d ≤ 2 * Real.sqrt C₀ * a := by
      have hsq_le : d ^ 2 ≤ (2 * Real.sqrt C₀ * a) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC₀_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num]; nlinarith
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) ha_pos.le) hsq_le
    rw [div_le_iff₀ ha_pos]; dsimp [d] at hd_le; linarith

/-- **Proposition 3.4** (`\label{Prop.306}`, L1112–1235): uniform bound on $t / b(t)^2$ and the
scaled small-jump integral $t \int_{-\infty}^1 (|y / b(t)|^2 \wedge |y / b(t)|)\,\nu(dy)$. -/
theorem prop_306 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ} {σ : ℝ}
    {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν) {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) 2)
    (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P) {b : ℝ → ℝ}
    (hb : SatisfiesFluctuationScale P X α b) :
    ∃ t₀ > 0, ∃ C > 0, ∀ t ≥ t₀,
      t / (b t) ^ 2 + t * ∫ y in Iic (1 : ℝ), min (|y / b t| ^ 2) |y / b t| ∂ν ≤ C := by
  have hα_pos : 0 < α := zero_lt_one.trans hα.1
  obtain ⟨c, hc_pos, hbt_rpow⟩ := hb.exists_rpow_le
  have hbt_ge_c : ∀ᶠ t in atTop, max 1 c ≤ b t :=
    (hb.tendsto_atTop hα_pos).eventually_ge_atTop (max 1 c)
  have hstep1_ev : ∀ᶠ t in atTop, t / (b t) ^ 2 ≤ 1 / c ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hbt_rpow, hbt_ge_c] with t ht_pos hcr hbc
    have hdiv_ge1 : 1 ≤ b t / c := (one_le_div hc_pos).mpr ((le_max_right 1 c).trans hbc)
    have ht_le : t ≤ (b t / c) ^ (2 : ℝ) :=
      calc t = (t ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul ht_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
        _ ≤ (b t / c) ^ α := Real.rpow_le_rpow (Real.rpow_nonneg ht_pos.le _)
            ((le_div_iff₀ hc_pos).mpr (by linarith)) hα_pos.le
        _ ≤ (b t / c) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hdiv_ge1 hα.2
    rw [Real.rpow_two, div_pow] at ht_le
    rw [div_le_div_iff₀ (sq_pos_of_pos (hb.pos t)) (sq_pos_of_pos hc_pos), one_mul]
    exact (le_div_iff₀ (sq_pos_of_pos hc_pos)).mp ht_le
  have hls1 := lemma_302_part1 hX hα hmom hb
  have hev : ∀ {r : ℝ}, 0 < r → ∀ᶠ K : ℝ in atTop, ∀ᶠ t : ℝ in atTop,
      smallJumpLaw σ ν t {y | K * b t ≤ |y|} < ENNReal.ofReal r := fun {r} hr ↦
    (eventually_lt_of_limsup_lt (by rw [hls1]; exact ENNReal.ofReal_pos.mpr hr)).mono
      fun _ hK ↦ eventually_lt_of_limsup_lt hK
  obtain ⟨K₁, hK₁_ge1, ht_K₁⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hev (by norm_num : (0 : ℝ) < 1 / 8))).exists
  set u₀ : ℝ := 1 / (4 * K₁); set C₁ : ℝ := 24 * Real.log 2 / u₀ ^ 2
  have hsinc_ge : ∀ z : ℝ, min 1 (z ^ 2) / 24 ≤ 1 - Real.sin z / z := by
    suffices hpos : ∀ w ≥ 0, min 1 (w ^ 2) / 24 ≤ 1 - Real.sin w / w from fun z ↦ by
      rcases le_total 0 z with hz | hz
      · exact hpos z hz
      · simpa [Real.sin_neg, neg_div_neg_eq] using hpos (-z) (neg_nonneg.mpr hz)
    intro w hw; rcases eq_or_lt_of_le hw with rfl | hw_pos
    · simp
    rcases le_or_gt 2 w with hw2 | hw2
    · have hsin : Real.sin w / w ≤ 1 / 2 :=
        (div_le_iff₀ hw_pos).mpr (by linarith [Real.sin_le_one w])
      linarith [min_le_left 1 (w ^ 2)]
    · let f : ℝ → ℝ := fun s ↦ s - Real.sin s - 2 / (3 * Real.pi ^ 2) * s ^ 3
      have hdf : ∀ s : ℝ, HasDerivAt f (1 - Real.cos s - 2 / Real.pi ^ 2 * s ^ 2) s := fun s ↦ by
        have h3 : HasDerivAt (fun x : ℝ ↦ 2 / (3 * Real.pi ^ 2) * x ^ 3)
            (2 / Real.pi ^ 2 * s ^ 2) s := by
          convert (hasDerivAt_pow 3 s).const_mul (2 / (3 * Real.pi ^ 2)) using 1; ring
        exact ((hasDerivAt_id s).sub (Real.hasDerivAt_sin s)).sub h3
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w)
        (fun s _ ↦ (hdf s).continuousAt.continuousWithinAt) (fun s _ ↦ (hdf s).hasDerivWithinAt)
        (fun s hs ↦ by
          have hs' := interior_subset hs
          have hpi : |s| ≤ Real.pi := by
            rw [abs_of_nonneg hs'.1]; linarith [hs'.2, hw2, Real.pi_gt_three]
          linarith [Real.cos_le_one_sub_mul_cos_sq hpi]) ⟨le_rfl, hw_pos.le⟩ ⟨hw_pos.le, le_rfl⟩
        hw_pos.le
      dsimp only [f] at hmono
      have hdiv : 2 / (3 * Real.pi ^ 2) * w ^ 2 ≤ 1 - Real.sin w / w := by
        rw [show 1 - Real.sin w / w = (w - Real.sin w) / w by field_simp [hw_pos.ne'],
          le_div_iff₀ hw_pos]
        linarith [Real.sin_zero]
      have hpi4 : (1 : ℝ) / 24 ≤ 2 / (3 * Real.pi ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [Real.pi_lt_four, Real.pi_gt_three]
      exact ((div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_right hpi4 (sq_nonneg w)).trans hdiv)
  have hstep2_ev : ∀ᶠ t in atTop, t * ∫ y in Iic (1 : ℝ), min 1 ((y / b t) ^ 2) ∂ν ≤ C₁ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), ht_K₁] with t ht_pos hMt
    have hu₀_pos : 0 < u₀ := by dsimp [u₀]; positivity
    have hu₀_le1 : u₀ ≤ 1 := by dsimp [u₀]; rw [div_le_one (by positivity)]; linarith
    have hbt_pos := hb.pos t; set μM := smallJumpLaw σ ν t
    have hMt_real : μM.real {y | K₁ * b t ≤ |y|} ≤ 1 / 8 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hMt.le).trans_eq
        (ENNReal.toReal_ofReal (by norm_num))
    have hcos_ub : ∀ u ∈ Ioc (0 : ℝ) u₀,
        t * ∫ y in Iic (1 : ℝ), (1 - Real.cos (u / b t * y)) ∂ν ≤ Real.log 2 := fun u hu ↦ by
      have hmS : MeasurableSet {y : ℝ | K₁ * b t ≤ |y|} :=
        measurableSet_le measurable_const continuous_abs.measurable
      have hcexp_int : Integrable (fun y : ℝ ↦
          Complex.exp (((u / b t : ℝ) : ℂ) * (y : ℂ) * Complex.I)) μM :=
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y ↦ by
          rw [show ((u / b t : ℝ) : ℂ) * (y : ℂ) * Complex.I =
            ((u / b t * y : ℝ) : ℂ) * Complex.I by push_cast; rfl, Complex.norm_exp_ofReal_mul_I])
      have hdiff_le : ‖(1 : ℂ) - charFun μM (u / b t)‖ ≤ 1 / 2 := by
        have hsub_eq : (1 : ℂ) - charFun μM (u / b t) =
            ∫ y, (1 - Complex.exp (((u / b t * y : ℝ) : ℂ) * Complex.I)) ∂μM := by
          rw [charFun_apply_real]
          nth_rw 1 [show (1 : ℂ) = ∫ _, (1 : ℂ) ∂μM by rw [integral_const, probReal_univ, one_smul]]
          rw [← integral_sub (integrable_const _) hcexp_int]
          exact integral_congr_ae (ae_of_all _ fun y ↦ by
            change (1 : ℂ) - Complex.exp _ = _; push_cast; rfl)
        rw [hsub_eq]
        have hind_int : Integrable ({y : ℝ | K₁ * b t ≤ |y|}.indicator (fun _ ↦ (2 : ℝ))) μM :=
          (integrable_const (2 : ℝ)).indicator hmS
        have hdom_int : Integrable (fun y : ℝ ↦
            u * K₁ + {y : ℝ | K₁ * b t ≤ |y|}.indicator (fun _ ↦ (2 : ℝ)) y) μM :=
          (integrable_const (u * K₁)).add hind_int
        refine (norm_integral_le_integral_norm _).trans ((integral_mono
          (Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact (norm_sub_le _ _).trans
              (by rw [norm_one, Complex.norm_exp_ofReal_mul_I]; norm_num)))
          hdom_int fun y ↦ ?_).trans ?_)
        · change ‖1 - Complex.exp (((u / b t * y : ℝ) : ℂ) * Complex.I)‖ ≤
            u * K₁ + {y : ℝ | K₁ * b t ≤ |y|}.indicator (fun _ ↦ (2 : ℝ)) y
          by_cases hy : K₁ * b t ≤ |y|
          · rw [indicator_of_mem hy]
            have h2 : ‖(1 : ℂ) - Complex.exp (((u / b t * y : ℝ) : ℂ) * Complex.I)‖ ≤ 2 :=
              (norm_sub_le _ _).trans (by rw [norm_one, Complex.norm_exp_ofReal_mul_I]; norm_num)
            linarith [mul_pos hu.1 (zero_lt_one.trans_le hK₁_ge1)]
          · rw [indicator_of_notMem hy, add_zero, norm_sub_rev,
              show ((u / b t * y : ℝ) : ℂ) * Complex.I =
                Complex.I * ((u / b t * y : ℝ) : ℂ) by ring]
            refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hu.1 hbt_pos)]
            calc u / b t * |y| ≤ u / b t * (K₁ * b t) :=
                  mul_le_mul_of_nonneg_left (not_le.mp hy).le (div_nonneg hu.1.le hbt_pos.le)
              _ = u * K₁ := by field_simp [hbt_pos.ne']
        · rw [show ∫ y, (u * K₁ + {y : ℝ | K₁ * b t ≤ |y|}.indicator (fun _ ↦ (2 : ℝ)) y) ∂μM =
              (∫ _, u * K₁ ∂μM) +
                ∫ y, {y : ℝ | K₁ * b t ≤ |y|}.indicator (fun _ ↦ (2 : ℝ)) y ∂μM from
              integral_add (integrable_const _) hind_int, integral_const, probReal_univ,
            smul_eq_mul, one_mul, integral_indicator hmS, setIntegral_const, smul_eq_mul]
          have huK : u * K₁ ≤ 1 / 4 :=
            (mul_le_mul_of_nonneg_right hu.2 (by positivity)).trans_eq
              (by dsimp [u₀]; field_simp [(zero_lt_one.trans_le hK₁_ge1).ne'])
          linarith
      have hnorm_ge : (1 : ℝ) / 2 ≤ ‖charFun μM (u / b t)‖ := by
        have htri := norm_add_le (1 - charFun μM (u / b t)) (charFun μM (u / b t))
        rw [sub_add_cancel, norm_one] at htri; linarith
      rw [charFun_smallJumpLaw hX ht_pos.le (u / b t), Complex.norm_exp] at hnorm_ge
      obtain ⟨hIc_re, _⟩ := cexp_Iic_re_im hX.integrable_min_abs_sq (u / b t)
      set I_c : ℂ := ∫ y in Iic (1 : ℝ), (Complex.exp ((u / b t * y : ℝ) * Complex.I) - 1 -
        ((u / b t * y : ℝ) * Complex.I)) ∂ν
      have hre_exp : (((t : ℂ) * (-((σ ^ 2 / 2 * (u / b t) ^ 2 : ℝ) : ℂ) + I_c))).re =
          -(t * (σ ^ 2 / 2 * (u / b t) ^ 2 +
            ∫ y in Iic (1 : ℝ), (1 - Real.cos (u / b t * y)) ∂ν)) := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.neg_re, Complex.ofReal_re, hIc_re]; ring
      rw [hre_exp, show (1 : ℝ) / 2 = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num] at hnorm_ge
      have hle_log := neg_le_neg_iff.mp (Real.exp_le_exp.mp hnorm_ge)
      have hσ_nn : 0 ≤ t * (σ ^ 2 / 2 * (u / b t) ^ 2) := by positivity
      linarith
    set ν₁ := ν.restrict (Iic 1); set vol₀ := volume.restrict (Ioc 0 u₀)
    let : SigmaFinite ν₁ := (hX.isLevyMeasure.restrict (Iic 1)).sigmaFinite
    have hre_pt : ∀ w : ℝ, (Complex.exp ((w : ℂ) * Complex.I) - 1 -
        (w : ℂ) * Complex.I).re = -(1 - Real.cos w) := fun w ↦ by
      rw [Complex.sub_re, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hcos_int : ∀ u : ℝ, Integrable (fun y : ℝ ↦ 1 - Real.cos (u / b t * y)) ν₁ := fun u ↦ by
      have hg :=
        (integrable_cexp_sub_one_sub_linear hX.integrable_min_abs_sq (u / b t)).integrableOn
          (s := Iic 1)
      exact (Complex.reCLM.integrable_comp hg).neg.congr (ae_of_all _ fun y ↦ by
        dsimp only [Pi.neg_apply, Function.comp_def]; rw [Complex.reCLM_apply, hre_pt, neg_neg])
    have htonelli : ENNReal.ofReal t * ∫⁻ y, ∫⁻ u,
        ENNReal.ofReal (1 - Real.cos (u / b t * y)) ∂vol₀ ∂ν₁ ≤
        ENNReal.ofReal (u₀ * Real.log 2) := by
      have hm_in : Measurable (fun u : ℝ ↦ ∫⁻ y, ENNReal.ofReal (1 - Real.cos (u / b t * y)) ∂ν₁) :=
        Measurable.lintegral_prod_right'
          (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (1 - Real.cos (p.1 / b t * p.2))) (by fun_prop)
      rw [← lintegral_lintegral_swap (by fun_prop :
        Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (1 - Real.cos (p.1 / b t * p.2))).aemeasurable,
        ← lintegral_const_mul _ hm_in]
      calc ∫⁻ u, ENNReal.ofReal t * ∫⁻ y, ENNReal.ofReal (1 - Real.cos (u / b t * y)) ∂ν₁ ∂vol₀
          ≤ ∫⁻ _, ENNReal.ofReal (Real.log 2) ∂vol₀ := lintegral_mono_ae (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            rw [← ofReal_integral_eq_lintegral_ofReal (hcos_int u)
              (ae_of_all _ fun y ↦ sub_nonneg.mpr (Real.cos_le_one _)),
              ← ENNReal.ofReal_mul ht_pos.le]
            exact ENNReal.ofReal_le_ofReal (hcos_ub u hu))
        _ = ENNReal.ofReal (u₀ * Real.log 2) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
              mul_comm, ENNReal.ofReal_mul hu₀_pos.le]
    have hinner_lb : ∀ y : ℝ, ENNReal.ofReal (u₀ ^ 3 / 24 * min 1 ((y / b t) ^ 2)) ≤
        ∫⁻ u, ENNReal.ofReal (1 - Real.cos (u / b t * y)) ∂vol₀ := fun y ↦ by
      let : IsFiniteMeasure vol₀ :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hu_int : Integrable (fun u : ℝ ↦ 1 - Real.cos (u / b t * y)) vol₀ :=
        Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
          linarith [Real.neg_one_le_cos (u / b t * y)])
      rw [← ofReal_integral_eq_lintegral_ofReal hu_int
        (ae_of_all _ fun u ↦ sub_nonneg.mpr (Real.cos_le_one _))]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hy0 : y = 0
      · subst hy0; simp
      · set cy : ℝ := y / b t; have hcy_ne : cy ≠ 0 := div_ne_zero hy0 hbt_pos.ne'
        simp_rw [show ∀ u : ℝ, u / b t * y = u * cy from fun _ ↦ by dsimp [cy]; ring]
        change _ ≤ ∫ u in Ioc 0 u₀, (1 - Real.cos (u * cy))
        rw [← intervalIntegral.integral_of_le hu₀_pos.le,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ u - Real.sin (u * cy) / cy)
            (fun u _ ↦ by
              have hd := ((hasDerivAt_id u).mul_const cy).sin.div_const cy
              rw [one_mul, mul_div_cancel_right₀ _ hcy_ne] at hd; exact (hasDerivAt_id u).sub hd)
            ((by fun_prop : Continuous fun u : ℝ ↦ 1 - Real.cos (u * cy)).intervalIntegrable _ _)]
        simp only [zero_mul, Real.sin_zero, zero_div, sub_zero]
        have hmin_scale : u₀ ^ 2 * min 1 (cy ^ 2) ≤ min 1 ((u₀ * cy) ^ 2) := by
          rw [mul_pow]; rcases le_total 1 (cy ^ 2) with hcy1 | hcy1
          · rw [min_eq_left hcy1, mul_one, le_min_iff]
            exact ⟨by nlinarith [hu₀_pos, hu₀_le1], le_mul_of_one_le_right (sq_nonneg u₀) hcy1⟩
          · rw [min_eq_right hcy1, min_eq_right
              ((mul_le_of_le_one_left (sq_nonneg cy) (by nlinarith [hu₀_pos, hu₀_le1])).trans hcy1)]
        rw [show u₀ - Real.sin (u₀ * cy) / cy = u₀ * (1 - Real.sin (u₀ * cy) / (u₀ * cy)) by
          field_simp [hu₀_pos.ne', hcy_ne]]
        calc u₀ ^ 3 / 24 * min 1 (cy ^ 2) = u₀ * (u₀ ^ 2 * min 1 (cy ^ 2) / 24) := by ring
          _ ≤ u₀ * (min 1 ((u₀ * cy) ^ 2) / 24) := mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hmin_scale (by norm_num)) hu₀_pos.le
          _ ≤ u₀ * (1 - Real.sin (u₀ * cy) / (u₀ * cy)) :=
              mul_le_mul_of_nonneg_left (hsinc_ge (u₀ * cy)) hu₀_pos.le
    have hlhs : ENNReal.ofReal (t * (u₀ ^ 3 / 24) *
        ∫ y in Iic (1 : ℝ), min 1 ((y / b t) ^ 2) ∂ν) ≤ ENNReal.ofReal (u₀ * Real.log 2) := by
      calc ENNReal.ofReal (t * (u₀ ^ 3 / 24) * ∫ y in Iic (1 : ℝ), min 1 ((y / b t) ^ 2) ∂ν)
          = ENNReal.ofReal t * ∫⁻ y, ENNReal.ofReal (u₀ ^ 3 / 24 * min 1 ((y / b t) ^ 2)) ∂ν₁ := by
            rw [mul_assoc, ENNReal.ofReal_mul ht_pos.le, ← integral_const_mul,
              ofReal_integral_eq_lintegral_ofReal
                ((integrableOn_min_one_div_sq hX.isLevyMeasure (b t)).const_mul _)
                (ae_of_all _ fun y ↦ mul_nonneg (by positivity) (le_min zero_le_one (sq_nonneg _)))]
        _ ≤ ENNReal.ofReal t * ∫⁻ y, ∫⁻ u, ENNReal.ofReal (1 - Real.cos (u / b t * y)) ∂vol₀ ∂ν₁ :=
            mul_le_mul_of_nonneg_left (lintegral_mono hinner_lb) zero_le
        _ ≤ ENNReal.ofReal (u₀ * Real.log 2) := htonelli
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hu₀_pos.le
      (Real.log_nonneg one_le_two))).mp hlhs
    dsimp [C₁]; rw [le_div_iff₀ (sq_pos_of_pos hu₀_pos)]
    have hmul := mul_le_mul_of_nonneg_left hreal (by positivity : (0 : ℝ) ≤ 24 / u₀)
    calc t * (∫ y in Iic (1 : ℝ), min 1 ((y / b t) ^ 2) ∂ν) * u₀ ^ 2
        = (24 / u₀) * (t * (u₀ ^ 3 / 24) * ∫ y in Iic (1 : ℝ), min 1 ((y / b t) ^ 2) ∂ν) := by
          field_simp [hu₀_pos.ne']
      _ ≤ (24 / u₀) * (u₀ * Real.log 2) := hmul
      _ = 24 * Real.log 2 := by field_simp [hu₀_pos.ne']
  set C₀ : ℝ := σ ^ 2 * (1 / c ^ 2) + C₁ + 1
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
  obtain ⟨K₂, hK₂_pos, ht_K₂⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hev (by positivity : 0 < Real.exp (-C₀) / 4))).exists
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    ((((eventually_ge_atTop (1 : ℝ)).and hbt_ge_c).and (hstep1_ev.and hstep2_ev)).and ht_K₂)
  refine ⟨max 1 T₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    1 / c ^ 2 + C₁ + K₂ + 2 * Real.sqrt C₀, by positivity, fun t ht ↦ ?_⟩
  obtain ⟨⟨⟨ht_ge1, hbc⟩, hst1, hst2⟩, hMt_C₀⟩ := hT₀ t ((le_max_right 1 T₀).trans ht)
  have ht_nn : 0 ≤ t := zero_le_one.trans ht_ge1
  have ha_ge1 : 1 ≤ b t := (le_max_left 1 c).trans hbc
  have hmY := prop_306_negTail_mean_le hX ht_nn hc_pos ha_ge1 rfl hC₁_nn hst1 hst2 hMt_C₀
  have hsum_int := prop_306_scaled_Iic_le hX ha_ge1
  nlinarith [mul_le_mul_of_nonneg_left hsum_int ht_nn]

/-- **Lemma 3.1(2)** (`\label{Lemma.302}`, L661–664, L1237–1247): uniform exponential moment bound
$\sup_{t \ge t_0} \mathbf{E}[\exp(M_t / b(t))] < \infty$. -/
theorem lemma_302_part2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
    {σ : ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν) {α : ℝ}
    (hα : α ∈ Ioc (1 : ℝ) 2) (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    {b : ℝ → ℝ} (hb : SatisfiesFluctuationScale P X α b) :
    ∃ t₀ > 0, ∃ C > 0, ∀ t ≥ t₀, ∫ y, Real.exp (y / b t) ∂(smallJumpLaw σ ν t) ≤ C := by
  obtain ⟨t₁, ht₁_pos, C₁, _, hprop⟩ := prop_306 hX hα hmom hb
  obtain ⟨t₂, ht₂⟩ := eventually_atTop.mp
    ((hb.tendsto_atTop (zero_lt_one.trans hα.1)).eventually_ge_atTop 1)
  refine ⟨max t₁ t₂, lt_of_lt_of_le ht₁_pos (le_max_left _ _),
    Real.exp ((σ ^ 2 / 2 + Real.exp 2) * C₁), Real.exp_pos _, fun t ht ↦ ?_⟩
  have ht1 : t₁ ≤ t := (le_max_left _ _).trans ht; have ht_nn : 0 ≤ t := ht₁_pos.le.trans ht1
  have hbt_ge1 : 1 ≤ b t := ht₂ t ((le_max_right _ _).trans ht); have hbt_pos := hb.pos t
  have hexp := integral_exp_mul_smallJumpLaw hX ht_nn (lam := (b t)⁻¹) (inv_nonneg.mpr hbt_pos.le)
  simp_rw [inv_mul_eq_div] at hexp; refine hexp.trans (Real.exp_le_exp.mpr ?_)
  have hint_exp := integrableOn_exp_sub_one_sub_Iic hX.integrable_min_abs_sq
    (lam := (b t)⁻¹) (inv_nonneg.mpr hbt_pos.le)
  simp_rw [inv_mul_eq_div] at hint_exp
  have hint_le : ∫ y in Iic (1 : ℝ), (Real.exp (y / b t) - 1 - y / b t) ∂ν ≤
      Real.exp 2 * ∫ y in Iic (1 : ℝ), min (|y / b t| ^ 2) |y / b t| ∂ν := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_exp ((integrableOn_min_scaled_Iic hX.integrable_min_abs_sq
      hbt_pos).const_mul _) measurableSet_Iic fun y (hy : y ≤ 1) ↦ ?_
    have hub := exp_sub_one_sub_le_of_le zero_le_one ((div_le_one hbt_pos).mpr (hy.trans hbt_ge1))
    rwa [show (1 : ℝ) + 1 = 2 by norm_num, min_comm, ← sq_abs] at hub
  have hp := hprop t ht1
  have h1 : t * (σ ^ 2 * ((b t)⁻¹) ^ 2 / 2) = σ ^ 2 / 2 * (t / (b t) ^ 2) := by rw [inv_pow]; ring
  have hnn1 : 0 ≤ t / (b t) ^ 2 := div_nonneg ht_nn (sq_nonneg _)
  have hnn2 : 0 ≤ t * ∫ y in Iic (1 : ℝ), min (|y / b t| ^ 2) |y / b t| ∂ν :=
    mul_nonneg ht_nn (integral_nonneg fun _ ↦ le_min (sq_nonneg _) (abs_nonneg _))
  nlinarith [sq_nonneg σ, Real.exp_pos 2, mul_le_mul_of_nonneg_left hint_le ht_nn]

end Papers.arxiv_2608_11637

