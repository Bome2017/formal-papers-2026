/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24485.ControlledDiffusionDefs

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2605_24485.DoobKernel
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.BrownianMotion.Integral.L2
import TauCeti.Probability.Process.ElementaryDensity
import TauCeti.Probability.Process.Predictable.Measure

/-!
# Unconditional Stochastic Verification (`Theorem \ref{main_value}`)

Unconditional proof of the dynamic programming verification lower bound
`V_λ(t₀, x) ≤ J^λ_{t₀, x}(u)` for every admissible controlled diffusion `(X, u)` on any filtered
probability space carrying an independent `d`-dimensional Brownian motion
(`LLTT_optimal_optimizer.tex`, Theorem `\ref{main_value}`, lines 298–340), under standard Lean
axioms and without any assumed Itô formula or Novikov integrability condition.

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:
* `valueFunClosed_le_finiteHorizonCost`: unconditional verification lower bound
  `V_λ(t₀, x) ≤ J^λ_{t₀, x}(u)` for any admissible controlled diffusion.
* `valueFunClosed_le_finiteHorizonCost_data`: bundled form for `AdmissibleControlData`.
* `bddBelow_finiteHorizonCost_range`: lower boundedness of the finite-horizon cost over all
  admissible controls.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. One-step Gaussian Completion-of-the-Square Identity -/

section OneStepGaussian

variable {d : ℕ}

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by simpa using tendsto_const_nhds) fun i s hi ih hf ↦ ?_
  simp_rw [Finset.sum_insert hi]
  exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma measurable_prodMk_of {α β γ : Type*} {m : MeasurableSpace α}
    [MeasurableSpace β] [MeasurableSpace γ] {f : α → β} {g : α → γ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) : Measurable[m] fun x ↦ (f x, g x) :=
  let : MeasurableSpace α := m; hf.prodMk hg

private lemma continuous_hLambdaClosed_space {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam s : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (hsT : s ≤ T) : Continuous (hLambdaClosed f T β lam s) :=
  (hLambdaClosed_continuousOn_Iic hf hT hβ hlam).comp_continuous
    (continuous_const.prodMk continuous_id) fun y ↦ ⟨Set.mem_Iic.2 hsT, Set.mem_univ y⟩

private def oneStepFactor {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (T β lam s Δr : ℝ) (y a w : Fin d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (hLambdaClosed f T β lam s
      (WithLp.toLp 2 fun i : Fin d ↦ y i + Δr * a i + √(2 * β) * w i) *
    Real.exp (-(1 / √(2 * β)) * (∑ i : Fin d, a i * w i) -
      (Δr / (4 * β)) * ∑ i : Fin d, a i ^ 2))

private lemma measurable_oneStepFactor_of {α : Type*} [MeasurableSpace α]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {T β lam s Δr : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hsT : s ≤ T)
    {y a w : α → Fin d → ℝ}
    (hy : ∀ i : Fin d, Measurable fun x ↦ y x i)
    (ha : ∀ i : Fin d, Measurable fun x ↦ a x i)
    (hw : ∀ i : Fin d, Measurable fun x ↦ w x i) :
    Measurable fun x : α ↦ oneStepFactor (f := f) T β lam s Δr (y x) (a x) (w x) := by
  have hm1 : Measurable fun x : α ↦ hLambdaClosed f T β lam s
      (WithLp.toLp 2 fun i : Fin d ↦ y x i + Δr * a x i + √(2 * β) * w x i) :=
    (continuous_hLambdaClosed_space hf hT hβ hlam hsT).measurable.comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp (Measurable.of_eval fun i ↦
        continuous_add.measurable.comp
          ((continuous_add.measurable.comp ((hy i).prodMk (measurable_const.mul (ha i)))).prodMk
            (measurable_const.mul (hw i)))))
  have hm2 : Measurable fun x : α ↦ Real.exp (-(1 / √(2 * β)) * (∑ i : Fin d, a x i * w x i) -
      (Δr / (4 * β)) * ∑ i : Fin d, a x i ^ 2) :=
    Real.continuous_exp.measurable.comp (continuous_sub.measurable.comp
      ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        continuous_mul.measurable.comp ((ha i).prodMk (hw i)))).prodMk
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ (ha i).pow_const 2))))
  exact ENNReal.measurable_ofReal.comp (continuous_mul.measurable.comp (hm1.prodMk hm2))

private lemma pi_gaussianReal_eq_withDensity_of_ne_zero {v : ℝ≥0} (hv : v ≠ 0) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v) =
      (volume : Measure (Fin d → ℝ)).withDensity fun w ↦ ∏ i : Fin d, gaussianPDF 0 v (w i) := by
  have hsf : ∀ _ : Fin d, SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 v)) := by
    intro _; rw [← gaussianReal_of_var_ne_zero 0 hv]; infer_instance
  rw [show (fun _ : Fin d ↦ gaussianReal 0 v) = fun _ ↦ (volume : Measure ℝ).withDensity
      (gaussianPDF 0 v) from funext fun _ ↦ gaussianReal_of_var_ne_zero 0 hv]
  exact @TauCeti.pi_withDensity (Fin d) _ (fun _ ↦ ℝ) _ (fun _ ↦ volume) _
    (fun _ ↦ gaussianPDF 0 v) (fun _ ↦ measurable_gaussianPDF 0 v) hsf

private lemma prod_gaussianPDF_eq_ofReal {v : ℝ≥0} (hv : v ≠ 0) (w : Fin d → ℝ) :
    ∏ i : Fin d, gaussianPDF 0 v (w i) =
      ENNReal.ofReal ((2 * π * (v : ℝ)) ^ (-(d : ℝ) / 2) *
        Real.exp (-(∑ i : Fin d, w i ^ 2) / (2 * (v : ℝ)))) := by
  rw [show (∏ i : Fin d, gaussianPDF 0 v (w i)) = ENNReal.ofReal (∏ i : Fin d,
      gaussianPDFReal 0 v (w i)) by
    simp_rw [gaussianPDF]
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 v (w i)).symm]
  congr 1
  rw [Finset.prod_congr rfl (fun i _ ↦ show gaussianPDFReal 0 v (w i) =
      (√(2 * π * (v : ℝ)))⁻¹ * Real.exp (-(w i) ^ 2 / (2 * (v : ℝ))) by
    rw [gaussianPDFReal_def]; simp), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    Real.inv_sqrt_pow_eq_rpow (by positivity : (0 : ℝ) ≤ 2 * π * (v : ℝ)) d]
  congr 2; rw [← Finset.sum_div, Finset.sum_neg_distrib]

private lemma lintegral_oneStep_gaussian {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ s t : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (hst : s < t) (ht : t ≤ T₀ - t₀) (htT : t₀ ≤ T₀) (y a : EuclideanSpace ℝ (Fin d)) :
    let Δr : ℝ := (t : ℝ) - (s : ℝ)
    ∫⁻ w : Fin d → ℝ, oneStepFactor (f := f) (T₀ : ℝ) β lam ((t₀ : ℝ) + (t : ℝ)) Δr
        (WithLp.ofLp y) (WithLp.ofLp a) w ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 (t - s)) =
      ENNReal.ofReal (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (s : ℝ)) y) := by
  intro Δr
  have hv_ne : t - s ≠ 0 := (tsub_pos_of_lt hst).ne'
  have hΔr_eq : ((t - s : ℝ≥0) : ℝ) = Δr := NNReal.coe_sub hst.le
  have hΔr_pos : 0 < Δr := sub_pos.2 (NNReal.coe_lt_coe.2 hst)
  have hsqrt_pos : 0 < √(2 * β) := Real.sqrt_pos.2 (by positivity)
  have ht_le_T : (t₀ : ℝ) + (t : ℝ) ≤ (T₀ : ℝ) := by
    have h1 := NNReal.coe_le_coe.2 ht; rw [NNReal.coe_sub htT] at h1; linarith
  have hs_lt_t : (t₀ : ℝ) + (s : ℝ) < (t₀ : ℝ) + (t : ℝ) := by linarith [NNReal.coe_lt_coe.2 hst]
  have hs_lt_T : (t₀ : ℝ) + (s : ℝ) < (T₀ : ℝ) := hs_lt_t.trans_le ht_le_T
  have hmeas_g : Measurable fun w : Fin d → ℝ ↦ ∏ i : Fin d, gaussianPDF 0 (t - s) (w i) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_gaussianPDF 0 (t - s)).comp (measurable_pi_apply i)
  have hmeas_f : Measurable fun w : Fin d → ℝ ↦
      oneStepFactor (f := f) (T₀ : ℝ) β lam ((t₀ : ℝ) + (t : ℝ)) Δr
        (WithLp.ofLp y) (WithLp.ofLp a) w :=
    measurable_oneStepFactor_of (Δr := Δr) hf hT hβ hlam ht_le_T
      (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) measurable_pi_apply
  rw [pi_gaussianReal_eq_withDensity_of_ne_zero hv_ne,
    lintegral_withDensity_eq_lintegral_mul volume hmeas_g hmeas_f]
  let c : ℝ := Δr / √(2 * β); let ca : Fin d → ℝ := fun i ↦ c * a i
  let G : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal ((2 * π * Δr) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * Δr)) *
      hLambdaClosed f (T₀ : ℝ) β lam ((t₀ : ℝ) + (t : ℝ)) (y + √(2 * β) • z))
  let G_pi : (Fin d → ℝ) → ℝ≥0∞ := fun w ↦ G (WithLp.toLp 2 w)
  have hcomb : ∀ w : Fin d → ℝ, (∏ i : Fin d, gaussianPDF 0 (t - s) (w i)) *
        oneStepFactor (f := f) (T₀ : ℝ) β lam ((t₀ : ℝ) + (t : ℝ)) Δr
          (WithLp.ofLp y) (WithLp.ofLp a) w = G_pi (w + ca) := fun w ↦ by
    dsimp only [G_pi, G, oneStepFactor]
    rw [prod_gaussianPDF_eq_ofReal hv_ne w, hΔr_eq, ← ENNReal.ofReal_mul (by positivity)]; congr 1
    have harg : (WithLp.toLp 2 fun i : Fin d ↦ y i + Δr * a i + √(2 * β) * w i) =
        y + √(2 * β) • WithLp.toLp 2 (w + ca) := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.add_apply, ca, c]
      field_simp [hsqrt_pos.ne']; ring
    have hnorm_sq : ‖WithLp.toLp 2 (w + ca)‖ ^ 2 = (∑ i : Fin d, w i ^ 2) +
        2 * c * (∑ i : Fin d, a i * w i) + c ^ 2 * ∑ i : Fin d, a i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [show ∀ i : Fin d, ‖(WithLp.toLp 2 (w + ca)) i‖ ^ 2 =
          w i ^ 2 + 2 * c * (a i * w i) + c ^ 2 * a i ^ 2 from fun i ↦ by
        simp only [Pi.add_apply, ca, Real.norm_eq_abs, sq_abs]; ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have hexp : -(∑ i : Fin d, w i ^ 2) / (2 * Δr) +
        (-(1 / √(2 * β)) * (∑ i : Fin d, a i * w i) - (Δr / (4 * β)) * ∑ i : Fin d, a i ^ 2) =
        -‖WithLp.toLp 2 (w + ca)‖ ^ 2 / (2 * Δr) := by
      rw [hnorm_sq, show c ^ 2 = Δr ^ 2 / (2 * β) by
        dsimp only [c]; rw [div_pow, Real.sq_sqrt (by positivity)]]
      dsimp only [c]; field_simp [hΔr_pos.ne', hβ.ne', hsqrt_pos.ne']; ring
    rw [harg, ← hexp, Real.exp_add]; ring
  refine (lintegral_congr hcomb).trans ?_
  rw [lintegral_add_right_eq_self G_pi ca]
  have hG_meas : Measurable G := ENNReal.measurable_ofReal.comp
    (continuous_mul.measurable.comp
      ((measurable_const.mul (Real.continuous_exp.measurable.comp
          (((continuous_norm.measurable.pow_const 2).neg).div_const _))).prodMk
        ((continuous_hLambdaClosed_space hf hT hβ hlam ht_le_T).measurable.comp
          ((continuous_const_add y).comp (continuous_const_smul (√(2 * β)))).measurable)))
  refine ((PiLp.volume_preserving_toLp (Fin d)).lintegral_comp hG_meas).trans ?_
  let H : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (diffHeatKernel β Δr u *
    hLambdaClosed f (T₀ : ℝ) β lam ((t₀ : ℝ) + (t : ℝ)) (y + u))
  have hH_meas : Measurable H := ENNReal.measurable_ofReal.comp (continuous_mul.measurable.comp
    (((contDiff_diffHeatKernel (d := d) (k := 0) β Δr).continuous.measurable).prodMk
      ((continuous_hLambdaClosed_space hf hT hβ hlam ht_le_T).measurable.comp
        (continuous_const_add y).measurable)))
  have hG_eq_H : ∀ z : EuclideanSpace ℝ (Fin d),
      G z = ENNReal.ofReal ((√(2 * β)) ^ d) * H (√(2 * β) • z) := fun z ↦ by
    dsimp only [G, H]; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [diffHeatKernel_apply, norm_smul, Real.norm_of_nonneg hsqrt_pos.le, mul_pow,
      Real.sq_sqrt (by positivity)]
    have hpref : (√(2 * β)) ^ d * (4 * π * (β * Δr)) ^ (-(d : ℝ) / 2) =
        (2 * π * Δr) ^ (-(d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring,
        show (4 * π * (β * Δr)) ^ (-(d : ℝ) / 2) =
          (2 * β) ^ (-(d : ℝ) / 2) * (2 * π * Δr) ^ (-(d : ℝ) / 2) by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring,
        ← mul_assoc, ← Real.rpow_add (by positivity),
        show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
    rw [show -(2 * β * ‖z‖ ^ 2) / (4 * (β * Δr)) = -‖z‖ ^ 2 / (2 * Δr) by
      field_simp [hβ.ne', hΔr_pos.ne']; ring, ← hpref]; ring
  simp_rw [hG_eq_H]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_map hH_meas (continuous_const_smul (√(2 * β))).measurable,
    show Measure.map (fun z : EuclideanSpace ℝ (Fin d) ↦ √(2 * β) • z) volume =
        ENNReal.ofReal ((√(2 * β) ^ d)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin d))) by
      ext s hs
      rw [Measure.map_apply (continuous_const_smul _).measurable hs,
        Measure.addHaar_preimage_smul volume hsqrt_pos.ne' s, finrank_euclideanSpace_fin,
        abs_of_pos (inv_pos.2 (pow_pos hsqrt_pos d)), smul_apply, smul_eq_mul],
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (pow_pos hsqrt_pos d).ne', ENNReal.ofReal_one, one_mul,
    ← lintegral_sub_right_eq_self H y]
  simp_rw [show ∀ v : EuclideanSpace ℝ (Fin d), H (v - y) =
      ENNReal.ofReal (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (s : ℝ)) y) *
        ENNReal.ofReal (doobKernel f (T₀ : ℝ) β lam ((t₀ : ℝ) + (s : ℝ)) y
          ((t₀ : ℝ) + (t : ℝ)) v) from fun v ↦ by
    dsimp only [H]
    rw [← ENNReal.ofReal_mul (hLambda_pos hf hT hβ hlam hs_lt_T y).le, doobKernel_def,
      show (t₀ : ℝ) + (t : ℝ) - ((t₀ : ℝ) + (s : ℝ)) = Δr by dsimp only [Δr]; ring,
      add_sub_cancel, mul_div_cancel₀ _ (hLambda_pos hf hT hβ hlam hs_lt_T y).ne']]
  have hdoob_meas : Measurable fun v : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal
        (doobKernel f (T₀ : ℝ) β lam ((t₀ : ℝ) + (s : ℝ)) y ((t₀ : ℝ) + (t : ℝ)) v) := by
    refine ENNReal.measurable_ofReal.comp ?_
    rw [show doobKernel f (T₀ : ℝ) β lam ((t₀ : ℝ) + (s : ℝ)) y ((t₀ : ℝ) + (t : ℝ)) =
        fun v ↦ diffHeatKernel β ((t₀ : ℝ) + (t : ℝ) - ((t₀ : ℝ) + (s : ℝ))) (v - y) *
          hLambdaClosed f (T₀ : ℝ) β lam ((t₀ : ℝ) + (t : ℝ)) v /
            hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (s : ℝ)) y from
      funext fun v ↦ doobKernel_def f (T₀ : ℝ) β lam ((t₀ : ℝ) + (s : ℝ)) y ((t₀ : ℝ) + (t : ℝ)) v]
    exact (continuous_mul.measurable.comp
      ((((contDiff_diffHeatKernel (d := d) (k := 0) β _).continuous.comp
        (continuous_sub_right y)).measurable).prodMk
        (continuous_hLambdaClosed_space hf hT hβ hlam ht_le_T).measurable)).div_const _
  rw [lintegral_const_mul _ hdoob_meas,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_doobKernel hf hT hβ hlam hs_lt_t ht_le_T y)
      (ae_of_all _ fun v ↦ (doobKernel_pos hf hT hβ hlam hs_lt_t ht_le_T y v).le),
    integral_doobKernel hf hT hβ hlam hs_lt_t ht_le_T y, ENNReal.ofReal_one, mul_one]

end OneStepGaussian

/-! ### 2. Multi-step Elementary Process Identity -/

section MultiStepElementary

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma lintegral_comp_indep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → α} {Z : Ω → β}
    (hY : Measurable Y) (hZ : Measurable Z) (hindep : IndepFun Y Z P)
    {Φ : α × β → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (Y ω, Z ω) ∂P = ∫⁻ ω, (∫⁻ w, Φ (Y ω, w) ∂(P.map Z)) ∂P := by
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply hY MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply hZ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [← lintegral_map hΦ (hY.prodMk hZ),
    (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).1 hindep,
    lintegral_prod _ hΦ.aemeasurable, lintegral_map hΦ.lintegral_prod_right' hY]

private lemma measurable_step_pair {m : MeasurableSpace Ω}
    (B : Fin d → ℝ≥0 → Ω → ℝ) {β : ℝ} (x : EuclideanSpace ℝ (Fin d))
    {n : ℕ} (r : Fin (n + 1) → ℝ≥0) (a : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin n))
    (ha_m : ∀ l ∈ S, Measurable[m] (a l))
    (hB_m : ∀ l ∈ S, ∀ i : Fin d, Measurable[m] (fun ω ↦ B i (r l.succ) ω - B i (r l.castSucc) ω)) :
    Measurable[m] (fun ω ↦ x + ∑ l ∈ S,
      (((r l.succ : ℝ) - (r l.castSucc : ℝ)) • a l ω +
        √(2 * β) • WithLp.toLp 2 (fun i : Fin d ↦ B i (r l.succ) ω - B i (r l.castSucc) ω))) ∧
    Measurable[m] (fun ω ↦ ∏ l ∈ S,
      Real.exp (-(1 / √(2 * β)) *
          (∑ i : Fin d, a l ω i * (B i (r l.succ) ω - B i (r l.castSucc) ω)) -
        (((r l.succ : ℝ) - (r l.castSucc : ℝ)) / (4 * β)) * ‖a l ω‖ ^ 2)) := by
  let : MeasurableSpace Ω := m
  refine ⟨continuous_add.measurable.comp (measurable_const.prodMk
      (Finset.measurable_sum S fun l hl ↦ continuous_add.measurable.comp
        (((continuous_const_smul _).measurable.comp (ha_m l hl)).prodMk
          ((continuous_const_smul _).measurable.comp
            ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
              (Measurable.of_eval (hB_m l hl))))))),
    Finset.measurable_prod S fun l hl ↦ Real.continuous_exp.measurable.comp
      (continuous_sub.measurable.comp
        ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
          continuous_mul.measurable.comp
            (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (ha_m l hl)).prodMk
              (hB_m l hl i)))).prodMk
          (measurable_const.mul ((continuous_norm.measurable.comp (ha_m l hl)).pow_const 2))))⟩

private lemma map_brownian_increment {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsIndepFilteredBrownian ℱ B P) {s t : ℝ≥0} (hst : s ≤ t) :
    P.map (fun ω (i : Fin d) ↦ B i t ω - B i s ω) =
      Measure.pi fun _ : Fin d ↦ gaussianReal 0 (t - s) := by
  have : IsProbabilityMeasure P := hB.isProbability
  have hmeas : ∀ i : Fin d, AEMeasurable (fun ω ↦ B i t ω - B i s ω) P := fun i ↦
    ((((hB.coord i).adapted t).mono (ℱ.le t) le_rfl).sub
      (((hB.coord i).adapted s).mono (ℱ.le s) le_rfl)).aemeasurable
  rw [(iIndepFun_iff_map_fun_eq_pi_map hmeas).1 (hB.iIndep_sub hst)]
  congr 1; funext i; exact ((hB.coord i).toIsPreBrownianReal.hasLaw_sub_of_le hst).map_eq

private lemma measurable_brownian_increment {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsIndepFilteredBrownian ℱ B P) (s t : ℝ≥0) :
    Measurable (fun ω (i : Fin d) ↦ B i t ω - B i s ω) :=
  Measurable.of_eval fun i ↦
    (((hB.coord i).adapted t).mono (ℱ.le t) le_rfl).sub
      (((hB.coord i).adapted s).mono (ℱ.le s) le_rfl)

private lemma lintegral_stepControl_succ {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsIndepFilteredBrownian ℱ B P)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {β lam : ℝ} {t₀ T₀ s t : ℝ≥0} (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (hst : s < t) (ht : t ≤ T₀ - t₀) (htT : t₀ < T₀)
    {Xprev a : Ω → EuclideanSpace ℝ (Fin d)} {Eprev : Ω → ℝ}
    (hX : Measurable[ℱ s] Xprev) (ha : Measurable[ℱ s] a) (hE : Measurable[ℱ s] Eprev)
    (hE_nn : ∀ ω, 0 ≤ Eprev ω) :
    let Δr : ℝ := (t : ℝ) - (s : ℝ)
    ∫⁻ ω, ENNReal.ofReal (hLambdaClosed f (T₀ : ℝ) β lam ((t₀ : ℝ) + (t : ℝ))
          (Xprev ω + Δr • a ω + √(2 * β) • WithLp.toLp 2 (fun i : Fin d ↦ B i t ω - B i s ω)) *
        (Eprev ω * Real.exp (-(1 / √(2 * β)) * (∑ i : Fin d, a ω i * (B i t ω - B i s ω)) -
          (Δr / (4 * β)) * ‖a ω‖ ^ 2))) ∂P =
      ∫⁻ ω, ENNReal.ofReal
        (hLambdaClosed f (T₀ : ℝ) β lam ((t₀ : ℝ) + (s : ℝ)) (Xprev ω) * Eprev ω) ∂P := by
  intro Δr
  have : IsProbabilityMeasure P := hB.isProbability
  have ht_le_T : (t₀ : ℝ) + (t : ℝ) ≤ (T₀ : ℝ) := by
    have h1 := NNReal.coe_le_coe.2 ht; rw [NNReal.coe_sub htT.le] at h1; linarith
  have hs_lt_T : (t₀ : ℝ) + (s : ℝ) < (T₀ : ℝ) :=
    lt_of_lt_of_le (by linarith [NNReal.coe_lt_coe.2 hst]) ht_le_T
  let ΔB : Ω → Fin d → ℝ := fun ω i ↦ B i t ω - B i s ω
  let Y : Ω → ((Fin d → ℝ) × (Fin d → ℝ)) × ℝ :=
    fun ω ↦ ((WithLp.ofLp (Xprev ω), WithLp.ofLp (a ω)), Eprev ω)
  have hY_ℱ : Measurable[ℱ s] Y := measurable_prodMk_of (measurable_prodMk_of
    (let : MeasurableSpace Ω := ℱ s;
      Measurable.of_eval fun i ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp hX)
    (let : MeasurableSpace Ω := ℱ s;
      Measurable.of_eval fun i ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp ha))
    hE
  let Φ : (((Fin d → ℝ) × (Fin d → ℝ)) × ℝ) × (Fin d → ℝ) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (max p.1.2 0) *
      oneStepFactor (f := f) (T₀ : ℝ) β lam ((t₀ : ℝ) + (t : ℝ)) Δr p.1.1.1 p.1.1.2 p.2
  have hΦ_meas : Measurable Φ :=
    (ENNReal.measurable_ofReal.comp
        ((measurable_snd.comp measurable_fst).max measurable_const)).mul
      (measurable_oneStepFactor_of (Δr := Δr) hf hT hβ hlam ht_le_T
        (fun i ↦ (measurable_pi_apply i).comp
          (measurable_fst.comp (measurable_fst.comp measurable_fst)))
        (fun i ↦ (measurable_pi_apply i).comp
          (measurable_snd.comp (measurable_fst.comp measurable_fst)))
        (fun i ↦ (measurable_pi_apply i).comp measurable_snd))
  have hrew : ∀ ω, ENNReal.ofReal (hLambdaClosed f (T₀ : ℝ) β lam ((t₀ : ℝ) + (t : ℝ))
        (Xprev ω + Δr • a ω + √(2 * β) • WithLp.toLp 2 (ΔB ω)) *
      (Eprev ω * Real.exp (-(1 / √(2 * β)) * (∑ i : Fin d, a ω i * ΔB ω i) -
        (Δr / (4 * β)) * ‖a ω‖ ^ 2))) = Φ (Y ω, ΔB ω) := fun ω ↦ by
    dsimp only [Φ, Y, oneStepFactor]
    rw [max_eq_left (hE_nn ω), ← ENNReal.ofReal_mul (hE_nn ω)]; congr 1
    rw [show Xprev ω + Δr • a ω + √(2 * β) • WithLp.toLp 2 (ΔB ω) =
        WithLp.toLp 2 (fun i : Fin d ↦ Xprev ω i + Δr * a ω i + √(2 * β) * ΔB ω i) from by
      ext i; simp,
      show ‖a ω‖ ^ 2 = ∑ i : Fin d, (a ω i) ^ 2 by simp [EuclideanSpace.norm_sq_eq]]
    exact mul_left_comm _ _ _
  refine (lintegral_congr hrew).trans ((lintegral_comp_indep (hY_ℱ.mono (ℱ.le s) le_rfl)
    (measurable_brownian_increment hB s t)
    (indep_of_indep_of_le_left (hB.indep_sub_past hst.le).symm hY_ℱ.comap_le) hΦ_meas).trans ?_)
  rw [map_brownian_increment hB hst.le]
  refine lintegral_congr fun ω ↦ ?_
  dsimp only [Φ, Y]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_oneStep_gaussian hf hT hβ hlam hst ht htT.le (Xprev ω) (a ω),
    max_eq_left (hE_nn ω), ← ENNReal.ofReal_mul (hE_nn ω),
    hLambdaClosed_eq_of_lt f hs_lt_T, mul_comm]

private lemma lintegral_stepControl_eq_hLambda {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsIndepFilteredBrownian ℱ B P)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {β lam : ℝ} {t₀ T₀ : ℝ≥0} (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t₀ < T₀) (x : EuclideanSpace ℝ (Fin d))
    {n : ℕ} (r : Fin (n + 1) → ℝ≥0) (hr_mono : StrictMono r)
    (hr0 : r 0 = 0) (hrn : r (Fin.last n) = T₀ - t₀)
    (a : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (ha_meas : ∀ k : Fin n, Measurable[ℱ (r k.castSucc)] (a k)) :
    let Xstep (k : Fin (n + 1)) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
      x + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1),
        (((r j.succ : ℝ) - (r j.castSucc : ℝ)) • a j ω +
          √(2 * β) • WithLp.toLp 2 (fun i : Fin d ↦ B i (r j.succ) ω - B i (r j.castSucc) ω))
    let Estep (k : Fin (n + 1)) (ω : Ω) : ℝ :=
      ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1), Real.exp (-(1 / √(2 * β)) *
          (∑ i : Fin d, a j ω i * (B i (r j.succ) ω - B i (r j.castSucc) ω)) -
        (((r j.succ : ℝ) - (r j.castSucc : ℝ)) / (4 * β)) * ‖a j ω‖ ^ 2)
    ∫⁻ ω, ENNReal.ofReal
        (gibbsDensity f (T₀ : ℝ) β lam (Xstep (Fin.last n) ω) * Estep (Fin.last n) ω) ∂P =
      ENNReal.ofReal (hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x) := by
  intro Xstep Estep
  have : IsProbabilityMeasure P := hB.isProbability
  have hstep : ∀ k : Fin (n + 1),
      ∫⁻ ω, ENNReal.ofReal
          (hLambdaClosed f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r k : ℝ)) (Xstep k ω) * Estep k ω) ∂P =
        ENNReal.ofReal (hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x) := fun k ↦ by
    refine Fin.induction ?_ ?_ k
    · simp [Xstep, Estep, hr0, hLambdaClosed_eq_of_lt f (NNReal.coe_lt_coe.2 htT)]
    · intro j ih; rw [← ih]
      have hfilt : Finset.univ.filter (fun l : Fin n ↦ l.1 < j.succ.1) =
          insert j (Finset.univ.filter (fun l : Fin n ↦ l.1 < j.castSucc.1)) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
        exact ⟨fun h ↦ h.eq_or_lt.imp (fun heq ↦ Fin.ext heq) id,
          fun h ↦ h.elim (fun heq ↦ heq ▸ le_rfl) le_of_lt⟩
      have hj_notMem : j ∉ Finset.univ.filter (fun l : Fin n ↦ l.1 < j.castSucc.1) := by simp
      obtain ⟨hX_meas, hE_meas⟩ := measurable_step_pair (m := ℱ (r j.castSucc)) B x r a
        (Finset.univ.filter fun l : Fin n ↦ l.1 < j.castSucc.1)
        (fun l hl ↦ (ha_meas l).mono (ℱ.mono (hr_mono.monotone
          (show l.castSucc ≤ j.castSucc from (Finset.mem_filter.1 hl).2.le))) le_rfl)
        (fun l hl i ↦ by
          have hl_le : r l.succ ≤ r j.castSucc := hr_mono.monotone
            (show l.succ ≤ j.castSucc from Nat.succ_le_of_lt (Finset.mem_filter.1 hl).2)
          exact continuous_sub.measurable.comp (measurable_prodMk_of
            (((hB.coord i).adapted (r l.succ)).mono (ℱ.mono hl_le) le_rfl)
            (((hB.coord i).adapted (r l.castSucc)).mono
              (ℱ.mono ((hr_mono l.castSucc_lt_succ).le.trans hl_le)) le_rfl)))
      have hcongr : ∀ ω, hLambdaClosed f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r j.succ : ℝ))
            (Xstep j.succ ω) * Estep j.succ ω =
          hLambdaClosed f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r j.succ : ℝ))
              (Xstep j.castSucc ω + ((r j.succ : ℝ) - (r j.castSucc : ℝ)) • a j ω +
                √(2 * β) • WithLp.toLp 2
                  (fun i : Fin d ↦ B i (r j.succ) ω - B i (r j.castSucc) ω)) *
            (Estep j.castSucc ω * Real.exp (-(1 / √(2 * β)) *
                (∑ i : Fin d, a j ω i * (B i (r j.succ) ω - B i (r j.castSucc) ω)) -
              (((r j.succ : ℝ) - (r j.castSucc : ℝ)) / (4 * β)) * ‖a j ω‖ ^ 2)) := fun ω ↦ by
        rw [show Xstep j.succ ω = Xstep j.castSucc ω +
            ((r j.succ : ℝ) - (r j.castSucc : ℝ)) • a j ω +
            √(2 * β) • WithLp.toLp 2 (fun i : Fin d ↦ B i (r j.succ) ω - B i (r j.castSucc) ω) by
          simp only [Xstep, hfilt, Finset.sum_insert hj_notMem]; abel,
          show Estep j.succ ω = Estep j.castSucc ω * Real.exp (-(1 / √(2 * β)) *
              (∑ i : Fin d, a j ω i * (B i (r j.succ) ω - B i (r j.castSucc) ω)) -
            (((r j.succ : ℝ) - (r j.castSucc : ℝ)) / (4 * β)) * ‖a j ω‖ ^ 2) by
          simp only [Estep, hfilt, Finset.prod_insert hj_notMem]; ring]
      simp_rw [hcongr]
      exact lintegral_stepControl_succ hB hf hT hβ hlam (hr_mono j.castSucc_lt_succ)
        (hrn ▸ hr_mono.monotone (Fin.le_last j.succ)) htT hX_meas (ha_meas j) hE_meas
        (fun ω ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hT_eq : (t₀ : ℝ) + (r (Fin.last n) : ℝ) = (T₀ : ℝ) := by
    rw [hrn, NNReal.coe_sub htT.le]; ring
  simpa only [hT_eq, hLambdaClosed_T] using hstep (Fin.last n)

end MultiStepElementary

/-! ### 3. Predictable `L²` Approximation by Common-Partition Elementary Controls -/

section ElementaryApprox

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

private structure ElemTerm (ℱ : Filtration ℝ≥0 mΩ) (δ : ℝ≥0) where
  s : ℝ≥0
  t : ℝ≥0
  A : Set Ω
  hst : s < t
  ht : t ≤ δ
  hA : MeasurableSet[ℱ s] A
  c : ℝ

private def elemTermLp {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {δ : ℝ≥0} (e : ElemTerm ℱ δ) : Lp ℝ 2 (ℱ.predictableMeasure P δ) :=
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  e.c • indicatorConstLp 2 (measurableSet_predictable_Ioc_prod e.s e.t e.hA)
    (measure_ne_top _ _) (1 : ℝ)

private lemma exists_elemTerms_approx {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {δ : ℝ≥0}
    (u : Lp ℝ 2 (ℱ.predictableMeasure P δ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : List (ElemTerm ℱ δ), ‖(L.map (elemTermLp (P := P))).sum - u‖ < ε := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let μ := ℱ.predictableMeasure P δ
  let S : Set (Lp ℝ 2 μ) := {g | ∃ (s t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[ℱ s] A),
    g = indicatorConstLp 2 (measurableSet_predictable_Ioc_prod s t hA) (measure_ne_top _ _) 1}
  have hu_mem : u ∈ closure (Submodule.span ℝ S : Set (Lp ℝ 2 μ)) := by
    change u ∈ (Submodule.span ℝ S).topologicalClosure
    rw [ℱ.topologicalClosure_span_indicatorConstLp_Ioc_prod_eq_top μ
      (fun _ _ _ _ ↦ measure_ne_top _ _)
      (ℱ.predictableMeasure_singleton_zero_prod P δ MeasurableSet.univ)]; trivial
  obtain ⟨V, hV_span, hV_dist⟩ := Metric.mem_closure_iff.1 hu_mem ε hε
  obtain ⟨coeffs, hsupp, hV_eq⟩ := Submodule.mem_span_set.1 hV_span
  have hsupport_ae : ∀ᵐ p ∂μ, p.1 ≤ δ := by
    have hb := ae_restrict_mem (μ := μ)
      (measurableSet_predictable_Ioc_prod 0 δ (𝓕 := ℱ) MeasurableSet.univ)
    rw [ℱ.predictableMeasure_restrict, min_self] at hb; exact hb.mono fun _ hp ↦ hp.1.2
  have hterm_clip : ∀ (g : Lp ℝ 2 μ), g ∈ S → ∀ (r : ℝ),
      ∃ L : List (ElemTerm ℱ δ), (L.map (elemTermLp (P := P))).sum = r • g := by
    rintro g ⟨s, t, A, hA, rfl⟩ r
    have hclip : indicatorConstLp (μ := μ) 2 (measurableSet_predictable_Ioc_prod s t hA)
        (measure_ne_top _ _) (1 : ℝ) = indicatorConstLp (μ := μ) 2
          (measurableSet_predictable_Ioc_prod s (min t δ) hA) (measure_ne_top _ _) (1 : ℝ) :=
      (indicatorConstLp_inj _ _ _ _ one_ne_zero).2 (hsupport_ae.mono fun p hp ↦ by
        simp only [mem_prod, mem_Ioc, le_min_iff, hp, and_true])
    by_cases hlt : s < min t δ
    · exact ⟨[⟨s, min t δ, A, hlt, min_le_right _ _, hA, r⟩], by simp [elemTermLp, hclip]⟩
    · exact ⟨[], by simp [hclip, Ioc_eq_empty hlt]⟩
  have hfinset_list : ∀ (F : Finset (Lp ℝ 2 μ)), (↑F : Set (Lp ℝ 2 μ)) ⊆ S →
      ∃ L : List (ElemTerm ℱ δ), (L.map (elemTermLp (P := P))).sum = ∑ g ∈ F, coeffs g • g := by
    classical
    intro F; refine Finset.induction_on F (fun _ ↦ ⟨[], by simp⟩) fun g F hg ih hsub ↦ ?_
    obtain ⟨Lg, hLg⟩ := hterm_clip g (hsub (by simp)) (coeffs g)
    obtain ⟨LF, hLF⟩ := ih (Set.Subset.trans (Finset.coe_subset.2 (Finset.subset_insert g F)) hsub)
    exact ⟨Lg ++ LF, by rw [List.map_append, List.sum_append, hLg, hLF, Finset.sum_insert hg]⟩
  obtain ⟨L, hL⟩ := hfinset_list coeffs.support hsupp
  exact ⟨L, by rwa [hL, show (∑ g ∈ coeffs.support, coeffs g • g) = V from hV_eq,
    ← dist_eq_norm, dist_comm]⟩

private lemma partition_unique_interval {n : ℕ} {r : Fin (n + 1) → ℝ≥0}
    {τ : ℝ≥0} (hτ0 : r 0 < τ) (hτn : τ ≤ r (Fin.last n)) :
    ∃ k : Fin n, τ ∈ Ioc (r k.castSucc) (r k.succ) := by
  classical
  let F : Finset (Fin (n + 1)) := Finset.univ.filter fun m ↦ r m < τ
  have hFne : F.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ0⟩⟩
  let m₀ : Fin (n + 1) := F.max' hFne
  have hm₀_lt_τ : r m₀ < τ := (Finset.mem_filter.1 (Finset.max'_mem F hFne)).2
  have hm₀_lt_n : m₀.1 < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 m₀.2) fun h ↦
    not_lt_of_ge hτn ((show m₀ = Fin.last n from Fin.ext h) ▸ hm₀_lt_τ)
  let k : Fin n := ⟨m₀.1, hm₀_lt_n⟩
  refine ⟨k, hm₀_lt_τ, by_contra fun hgt ↦ ?_⟩; push Not at hgt
  have hle : k.succ ≤ m₀ := Finset.le_max' F k.succ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩)
  have : m₀.1 + 1 ≤ m₀.1 := hle; omega

private lemma partition_Ioc_disjoint {n : ℕ} {r : Fin (n + 1) → ℝ≥0}
    (hr_mono : StrictMono r) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) {τ : ℝ≥0}
    (h1 : τ ∈ Ioc (r k₁.castSucc) (r k₁.succ))
    (h2 : τ ∈ Ioc (r k₂.castSucc) (r k₂.succ)) : False := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge (h1.2.trans (hr_mono.monotone (Nat.succ_le_of_lt hlt))) h2.1
  · exact not_lt_of_ge (h2.2.trans (hr_mono.monotone (Nat.succ_le_of_lt hgt))) h1.1

private lemma step_indicator_sum_sq {n : ℕ} {r : Fin (n + 1) → ℝ≥0}
    (hr_mono : StrictMono r) (c : Fin n → ℝ) (τ : ℝ≥0) :
    (∑ k : Fin n, (Ioc (r k.castSucc) (r k.succ)).indicator (fun _ ↦ c k) τ) ^ 2 =
      ∑ k : Fin n, (Ioc (r k.castSucc) (r k.succ)).indicator (fun _ ↦ c k ^ 2) τ := by
  by_cases hex : ∃ k₀ : Fin n, τ ∈ Ioc (r k₀.castSucc) (r k₀.succ)
  · obtain ⟨k₀, hk₀⟩ := hex
    rw [Finset.sum_eq_single k₀, Finset.sum_eq_single k₀]
    · simp [hk₀]
    · exact fun k _ hne ↦ indicator_of_notMem (fun hk ↦ partition_Ioc_disjoint hr_mono hne hk hk₀) _
    · exact fun h ↦ (h (Finset.mem_univ k₀)).elim
    · exact fun k _ hne ↦ indicator_of_notMem (fun hk ↦ partition_Ioc_disjoint hr_mono hne hk hk₀) _
    · exact fun h ↦ (h (Finset.mem_univ k₀)).elim
  · push Not at hex; simp [indicator_of_notMem (hex _)]

private lemma indicator_Ioc_eq_sum_partition {n : ℕ} {r : Fin (n + 1) → ℝ≥0}
    (hr_mono : StrictMono r) {s t : ℝ≥0} (hs : s ∈ Set.range r) (ht : t ∈ Set.range r)
    {τ : ℝ≥0} (hτ0 : r 0 < τ) (hτn : τ ≤ r (Fin.last n)) (c : ℝ) :
    (Ioc s t).indicator (fun _ ↦ c) τ = ∑ k : Fin n, (Ioc (r k.castSucc) (r k.succ)).indicator
      (fun _ ↦ if s ≤ r k.castSucc ∧ r k.succ ≤ t then c else 0) τ := by
  obtain ⟨k₀, hk₀⟩ := partition_unique_interval hτ0 hτn
  obtain ⟨m₁, hm₁⟩ := hs; obtain ⟨m₂, hm₂⟩ := ht
  rw [Finset.sum_eq_single k₀]
  · rw [indicator_of_mem hk₀, Set.indicator_apply]
    exact if_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨hm₁ ▸ hr_mono.monotone (Nat.le_of_lt_succ
        (hr_mono.lt_iff_lt.1 (hm₁.symm ▸ h1.trans_le hk₀.2))),
      hm₂ ▸ hr_mono.monotone (Nat.succ_le_of_lt
        (hr_mono.lt_iff_lt.1 (hm₂.symm ▸ hk₀.1.trans_le h2)))⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1.trans_lt hk₀.1, hk₀.2.trans h2⟩⟩ rfl rfl
  · exact fun k _ hne ↦ indicator_of_notMem (fun hk ↦ partition_Ioc_disjoint hr_mono hne hk hk₀) _
  · exact fun h ↦ (h (Finset.mem_univ k₀)).elim

private lemma sub_eq_sum_partition {n : ℕ} {r : Fin (n + 1) → ℝ≥0}
    (hr_mono : StrictMono r) {s t : ℝ≥0} (hs : s ∈ Set.range r) (ht : t ∈ Set.range r)
    (hst : s < t) (g : ℝ≥0 → ℝ) :
    g t - g s = ∑ k : Fin n,
      if s ≤ r k.castSucc ∧ r k.succ ≤ t then g (r k.succ) - g (r k.castSucc) else 0 := by
  obtain ⟨m₁, rfl⟩ := hs; obtain ⟨m₂, rfl⟩ := ht
  have hm : m₁ < m₂ := hr_mono.lt_iff_lt.1 hst
  simp_rw [show ∀ k : Fin n, (r m₁ ≤ r k.castSucc ∧ r k.succ ≤ r m₂) ↔ (m₁.1 ≤ k.1 ∧ k.1 < m₂.1)
    from fun k ↦ by
      rw [hr_mono.le_iff_le, hr_mono.le_iff_le]
      change (m₁.1 ≤ k.1 ∧ k.1 + 1 ≤ m₂.1) ↔ (m₁.1 ≤ k.1 ∧ k.1 < m₂.1)
      omega]
  have haux : ∀ (b : ℕ) (hb : b ≤ n), m₁.1 ≤ b →
      ∑ k : Fin n, (if m₁.1 ≤ k.1 ∧ k.1 < b then g (r k.succ) - g (r k.castSucc) else 0) =
        g (r ⟨b, Nat.lt_succ_of_le hb⟩) - g (r m₁) := by
    intro b; induction b with
    | zero => intro _ hle; have : m₁ = 0 := Fin.ext (Nat.eq_zero_of_le_zero hle); subst this; simp
    | succ b ih =>
      intro hb hle; rcases hle.eq_or_lt with heq | hlt
      · simp_rw [show ∀ k : Fin n, (if m₁.1 ≤ k.1 ∧ k.1 < b + 1 then
            g (r k.succ) - g (r k.castSucc) else 0) = 0 from fun k ↦
          ite_eq_right_iff.2 fun h ↦ by omega, Finset.sum_const_zero]
        rw [show m₁ = ⟨b + 1, Nat.lt_succ_of_le hb⟩ from Fin.ext heq, sub_self]
      · let kb : Fin n := ⟨b, hb⟩
        have hsplit : ∀ k : Fin n,
            (if m₁.1 ≤ k.1 ∧ k.1 < b + 1 then g (r k.succ) - g (r k.castSucc) else 0) =
            (if m₁.1 ≤ k.1 ∧ k.1 < b then g (r k.succ) - g (r k.castSucc) else 0) +
            (if k = kb then g (r kb.succ) - g (r kb.castSucc) else 0) := fun k ↦ by
          by_cases hk : k = kb
          · subst hk; split_ifs <;> simp_all [kb]
          · have : k.1 ≠ b := fun h ↦ hk (Fin.ext h)
            have : (m₁.1 ≤ k.1 ∧ k.1 < b + 1) ↔ (m₁.1 ≤ k.1 ∧ k.1 < b) := by omega
            split_ifs <;> simp_all
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [ih (Nat.le_of_lt hb) (Nat.le_of_lt_succ hlt)]
        change (g (r kb.castSucc) - g (r m₁)) + (g (r kb.succ) - g (r kb.castSucc)) =
          g (r kb.succ) - g (r m₁); ring
  have hres := haux m₂.1 (Nat.lt_succ_iff.1 m₂.2) hm.le; rw [Fin.eta] at hres; exact hres.symm

private lemma list_sum_finset_sum {α ι : Type*} (s : Finset ι) (M : List α) (f : α → ι → ℝ) :
    (M.map fun a ↦ ∑ k ∈ s, f a k).sum = ∑ k ∈ s, (M.map fun a ↦ f a k).sum := by
  induction M with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private lemma measurable_list_sum_real {α : Type*} {m : MeasurableSpace α}
    (L : List (α → ℝ)) (hL : ∀ f ∈ L, Measurable[m] f) :
    Measurable[m] (fun x ↦ (L.map fun f ↦ f x).sum) := by
  let : MeasurableSpace α := m
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil]; exact measurable_const
  | cons f t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact continuous_add.measurable.comp
      ((hL f (List.mem_cons_self ..)).prodMk (ih fun g hg ↦ hL g (List.mem_cons_of_mem f hg)))

private lemma stronglyMeasurable_list_sum_real {α : Type*} {m : MeasurableSpace α}
    (L : List (α → ℝ)) (hL : ∀ f ∈ L, StronglyMeasurable[m] f) :
    StronglyMeasurable[m] (fun x ↦ (L.map fun f ↦ f x).sum) := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil]; exact stronglyMeasurable_const
  | cons f t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hL f (List.mem_cons_self ..)).add (ih fun g hg ↦ hL g (List.mem_cons_of_mem f hg))

private lemma coeFn_list_sum_Lp {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (L : List (Lp ℝ 2 μ)) :
    (⇑L.sum : α → ℝ) =ᵐ[μ] fun x ↦ (L.map fun f : Lp ℝ 2 μ ↦ (f : α → ℝ) x).sum := by
  induction L with
  | nil => simp only [List.sum_nil, List.map_nil]; exact Lp.coeFn_zero ℝ 2 μ
  | cons f t ih =>
    simp only [List.sum_cons, List.map_cons]
    filter_upwards [Lp.coeFn_add f t.sum, ih] with x hadd hih; simp only [hadd, Pi.add_apply, hih]

private lemma exists_common_partition_approx {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsIndepFilteredBrownian ℱ B P)
    {δ : ℝ≥0} (U : Fin d → Lp ℝ 2 (ℱ.predictableMeasure P δ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (r : Fin (n + 1) → ℝ≥0) (_ : StrictMono r) (_ : r 0 = 0)
      (_ : r (Fin.last n) = δ) (a : Fin n → Ω → EuclideanSpace ℝ (Fin d))
      (_ : ∀ k : Fin n, Measurable[ℱ (r k.castSucc)] (a k))
      (V : Fin d → Lp ℝ 2 (ℱ.predictableMeasure P δ)),
      (∀ i : Fin d, ‖V i - U i‖ < ε) ∧
      (∀ i : Fin d, StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ ∑ k : Fin n, (Ioc (r k.castSucc) (r k.succ)).indicator
          (fun _ ↦ a k p.2 i) p.1)) ∧
      (∀ i : Fin d, (V i : ℝ≥0 × Ω → ℝ) =ᵐ[ℱ.predictableMeasure P δ]
        fun p ↦ ∑ k : Fin n, (Ioc (r k.castSucc) (r k.succ)).indicator
          (fun _ ↦ a k p.2 i) p.1) ∧
      (∀ i : Fin d, ((hB.coord i).l2Integral δ (V i) : Ω → ℝ) =ᵐ[P]
        fun ω ↦ ∑ k : Fin n, a k ω i * (B i (r k.succ) ω - B i (r k.castSucc) ω)) := by
  classical
  have : IsProbabilityMeasure P := hB.isProbability
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let μ := ℱ.predictableMeasure P δ
  choose L hL using fun i : Fin d ↦ exists_elemTerms_approx (U i) hε
  let pts : Finset ℝ≥0 := {0, δ} ∪ Finset.univ.biUnion fun i : Fin d ↦
    ((L i).map (·.s)).toFinset ∪ ((L i).map (·.t)).toFinset
  have h0_mem : (0 : ℝ≥0) ∈ pts := by simp [pts]
  have hδ_mem : δ ∈ pts := by simp [pts]
  have hpts_le : ∀ q ∈ pts, q ≤ δ := fun q hq ↦ by
    simp only [pts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map] at hq
    rcases hq with (rfl | rfl) | ⟨i, ⟨e, _, rfl⟩ | ⟨e, _, rfl⟩⟩
    · exact bot_le
    · exact le_rfl
    · exact e.hst.le.trans e.ht
    · exact e.ht
  let n : ℕ := pts.card - 1
  have hcard : pts.card = n + 1 := (Nat.sub_add_cancel (Finset.card_pos.2 ⟨0, h0_mem⟩)).symm
  let emb : Fin (n + 1) ↪o ℝ≥0 := pts.orderEmbOfFin hcard
  let r : Fin (n + 1) → ℝ≥0 := emb
  have hr_mono : StrictMono r := emb.strictMono
  have hr0 : r 0 = 0 := by
    change emb ⟨0, Nat.succ_pos n⟩ = 0; rw [Finset.orderEmbOfFin_zero hcard (Nat.succ_pos n)]
    exact le_antisymm (Finset.min'_le pts 0 h0_mem) bot_le
  have hrn : r (Fin.last n) = δ := by
    change emb ⟨(n + 1) - 1, _⟩ = δ; rw [Finset.orderEmbOfFin_last hcard (Nat.succ_pos n)]
    exact le_antisymm (Finset.max'_le pts _ _ hpts_le) (Finset.le_max' pts δ hδ_mem)
  have hrange : Set.range r = (pts : Set ℝ≥0) := Finset.range_orderEmbOfFin pts hcard
  have hs_range : ∀ i : Fin d, ∀ e ∈ L i, e.s ∈ Set.range r := fun i e he ↦ by
    rw [hrange]; simp only [Finset.mem_coe, pts, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map]
    exact Or.inr ⟨i, Or.inl ⟨e, he, rfl⟩⟩
  have ht_range : ∀ i : Fin d, ∀ e ∈ L i, e.t ∈ Set.range r := fun i e he ↦ by
    rw [hrange]; simp only [Finset.mem_coe, pts, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map]
    exact Or.inr ⟨i, Or.inr ⟨e, he, rfl⟩⟩
  let ok (k : Fin n) (e : ElemTerm ℱ δ) : Prop := e.s ≤ r k.castSucc ∧ r k.succ ≤ e.t
  let a : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ WithLp.toLp 2 fun i : Fin d ↦
    ((L i).map fun e ↦ if ok k e then e.A.indicator (fun _ ↦ e.c) ω else 0).sum
  have ha_meas : ∀ k : Fin n, Measurable[ℱ (r k.castSucc)] (a k) := fun k ↦ by
    let : MeasurableSpace Ω := ℱ (r k.castSucc)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun i ↦ ?_)
    rw [show (fun ω ↦ ((L i).map fun e ↦
          if ok k e then e.A.indicator (fun _ ↦ e.c) ω else 0).sum) =
        fun ω ↦ (((L i).map fun e ω' ↦
          if ok k e then e.A.indicator (fun _ ↦ e.c) ω' else 0).map fun f ↦ f ω).sum from
      funext fun ω ↦ by rw [List.map_map]; rfl]
    refine measurable_list_sum_real _ fun g hg ↦ ?_
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 hg
    by_cases hcond : ok k e
    · simpa only [hcond, ite_true] using measurable_const.indicator (ℱ.mono hcond.1 _ e.hA)
    · simpa only [hcond, ite_false] using (measurable_const : Measurable fun _ : Ω ↦ (0 : ℝ))
  let V : Fin d → Lp ℝ 2 μ := fun i ↦ ((L i).map (elemTermLp (P := P))).sum
  refine ⟨n, r, hr_mono, hr0, hrn, a, ha_meas, V, hL, ?_, ?_, ?_⟩
  · intro i; refine Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_
    rw [show (fun p : ℝ≥0 × Ω ↦ (Ioc (r k.castSucc) (r k.succ)).indicator
          (fun _ ↦ a k p.2 i) p.1) =
        fun p ↦ (((L i).map fun e (q : ℝ≥0 × Ω) ↦ if ok k e then
            (Ioc (r k.castSucc) (r k.succ) ×ˢ e.A).indicator (fun _ ↦ e.c) q else 0).map
          fun f ↦ f p).sum from funext fun p ↦ by
      rw [List.map_map]; change (Ioc (r k.castSucc) (r k.succ)).indicator (fun _ ↦
        ((L i).map fun e ↦ if ok k e then e.A.indicator (fun _ ↦ e.c) p.2 else 0).sum) p.1 = _
      by_cases hp : p.1 ∈ Ioc (r k.castSucc) (r k.succ)
      · rw [indicator_of_mem hp]; congr 1; refine List.map_congr_left fun e _ ↦ ?_
        by_cases hc : ok k e <;> by_cases hA : p.2 ∈ e.A <;> simp [hc, hp, hA]
      · rw [indicator_of_notMem hp]; symm; refine List.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
        by_cases hc : ok k e
        · simp [hc, show p ∉ Ioc (r k.castSucc) (r k.succ) ×ˢ e.A from fun h ↦ hp h.1]
        · simp [hc]]
    refine stronglyMeasurable_list_sum_real _ fun g hg ↦ ?_
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 hg
    by_cases hcond : ok k e
    · simpa only [hcond, ite_true] using stronglyMeasurable_const.indicator
        (measurableSet_predictable_Ioc_prod (r k.castSucc) (r k.succ) (ℱ.mono hcond.1 _ e.hA))
    · simpa only [hcond, ite_false] using
        (stronglyMeasurable_const : StronglyMeasurable[ℱ.predictable] fun _ : ℝ≥0 × Ω ↦ (0 : ℝ))
  · intro i
    have hsupp : ∀ᵐ p ∂μ, p.1 ∈ Ioc (0 : ℝ≥0) δ := by
      have hb := ae_restrict_mem (μ := μ)
        (measurableSet_predictable_Ioc_prod 0 δ (𝓕 := ℱ) MeasurableSet.univ)
      rw [ℱ.predictableMeasure_restrict, min_self] at hb; exact hb.mono fun _ hp ↦ hp.1
    have hterm_ae : ∀ e : ElemTerm ℱ δ, (elemTermLp (P := P) e : ℝ≥0 × Ω → ℝ) =ᵐ[μ]
        fun p ↦ (Ioc e.s e.t).indicator (fun _ ↦ e.A.indicator (fun _ ↦ e.c) p.2) p.1 := fun e ↦ by
      filter_upwards [Lp.coeFn_smul e.c (indicatorConstLp (μ := μ) 2
          (measurableSet_predictable_Ioc_prod e.s e.t e.hA) (measure_ne_top _ _) (1 : ℝ)),
        indicatorConstLp_coeFn (μ := μ) (p := 2) (c := (1 : ℝ))
          (hs := measurableSet_predictable_Ioc_prod e.s e.t e.hA) (hμs := measure_ne_top _ _)]
        with p hsmul hind
      simp only [elemTermLp, hsmul, Pi.smul_apply, smul_eq_mul, hind]
      by_cases hp1 : p.1 ∈ Ioc e.s e.t <;> by_cases hp2 : p.2 ∈ e.A <;> simp [hp1, hp2]
    filter_upwards [coeFn_list_sum_Lp ((L i).map (elemTermLp (P := P))), hsupp,
      (ae_ball_iff (L i).toFinset.countable_toSet).2 fun e _ ↦ hterm_ae e] with p hsum hp_mem hp_all
    rw [hsum, List.map_map,
      show ((L i).map ((fun f : Lp ℝ 2 μ ↦ (f : ℝ≥0 × Ω → ℝ) p) ∘ elemTermLp (P := P))).sum =
          ((L i).map fun e ↦ ∑ k : Fin n, (Ioc (r k.castSucc) (r k.succ)).indicator
            (fun _ ↦ if ok k e then e.A.indicator (fun _ ↦ e.c) p.2 else 0) p.1).sum by
        congr 1; refine List.map_congr_left fun e he ↦ ?_
        simp only [Function.comp_apply, hp_all e (List.mem_toFinset.2 he)]
        exact indicator_Ioc_eq_sum_partition hr_mono (hs_range i e he) (ht_range i e he)
          (hr0.symm ▸ hp_mem.1) (hrn.symm ▸ hp_mem.2) (e.A.indicator (fun _ ↦ e.c) p.2),
      list_sum_finset_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : p.1 ∈ Ioc (r k.castSucc) (r k.succ)
    · simp only [indicator_of_mem hk, a]
    · simp only [indicator_of_notMem hk]
      exact List.sum_eq_zero fun x hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; rfl
  · intro i
    have hmap_sum : (hB.coord i).l2Integral δ (V i) =
        ((L i).map fun e ↦ (hB.coord i).l2Integral δ (elemTermLp (P := P) e)).sum := by
      dsimp only [V]; induction L i with
      | nil => simp
      | cons e t ih => simp only [List.map_cons, List.sum_cons, map_add, ih]
    have hterm_ito : ∀ e : ElemTerm ℱ δ,
        ((hB.coord i).l2Integral δ (elemTermLp (P := P) e) : Ω → ℝ) =ᵐ[P]
          fun ω ↦ e.A.indicator (fun _ ↦ e.c) ω * (B i e.t ω - B i e.s ω) := fun e ↦ by
      rw [show (hB.coord i).l2Integral δ (elemTermLp (P := P) e) =
          e.c • (hB.coord i).l2Integral δ (indicatorConstLp 2
            (measurableSet_predictable_Ioc_prod e.s e.t e.hA) (measure_ne_top _ _) (1 : ℝ)) by
        simp [elemTermLp]]
      filter_upwards [Lp.coeFn_smul e.c ((hB.coord i).l2Integral δ (indicatorConstLp 2
          (measurableSet_predictable_Ioc_prod e.s e.t e.hA) (measure_ne_top _ _) (1 : ℝ))),
        (hB.coord i).coeFn_l2Integral_indicatorConstLp_Ioc_prod_of_le e.hst.le e.ht e.hA (1 : ℝ)]
        with ω h1 h2
      simp only [h1, Pi.smul_apply, smul_eq_mul, h2]; by_cases hA : ω ∈ e.A <;> simp [hA]
    rw [hmap_sum]
    filter_upwards [coeFn_list_sum_Lp ((L i).map fun e ↦
        (hB.coord i).l2Integral δ (elemTermLp (P := P) e)),
      (ae_ball_iff (L i).toFinset.countable_toSet).2 fun e _ ↦ hterm_ito e] with ω hsum hω
    rw [hsum, List.map_map,
      show ((L i).map ((fun f : Lp ℝ 2 P ↦ (f : Ω → ℝ) ω) ∘
          fun e ↦ (hB.coord i).l2Integral δ (elemTermLp (P := P) e))).sum =
          ((L i).map fun e ↦ ∑ k : Fin n,
            (if ok k e then e.A.indicator (fun _ ↦ e.c) ω else 0) *
            (B i (r k.succ) ω - B i (r k.castSucc) ω)).sum by
        congr 1; refine List.map_congr_left fun e he ↦ ?_
        simp only [Function.comp_apply, hω e (List.mem_toFinset.2 he),
          sub_eq_sum_partition hr_mono (hs_range i e he) (ht_range i e he) e.hst (fun s ↦ B i s ω),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring,
      list_sum_finset_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [a, ← List.sum_map_mul_right]

end ElementaryApprox

/-! ### 4. Convergence, Fatou's Lemma, Jensen's Inequality, and Main Verification Theorem -/

section VerificationMain

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma map_coe_timeMeasure (δ : ℝ≥0) :
    (TauCeti.Probability.timeMeasure δ).map ((↑) : ℝ≥0 → ℝ) =
      (volume : Measure ℝ).restrict (Ioc (0 : ℝ) (δ : ℝ)) := by
  ext s hs
  rw [Measure.map_apply NNReal.continuous_coe.measurable hs,
    TauCeti.Probability.timeMeasure_apply δ (NNReal.continuous_coe.measurable hs),
    Measure.restrict_apply hs]
  congr 1; ext x; simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ioc]
  exact ⟨fun ⟨τ, ⟨hτs, h0, hδ⟩, h⟩ ↦ h ▸ ⟨hτs, NNReal.coe_pos.2 h0, NNReal.coe_le_coe.2 hδ⟩,
    fun ⟨hxs, hx0, hxδ⟩ ↦ ⟨⟨x, hx0.le⟩, ⟨hxs, hx0, hxδ⟩, rfl⟩⟩

private lemma integral_timeMeasure_eq_intervalIntegral {t₀ T₀ : ℝ≥0} (htT : t₀ ≤ T₀)
    (g : ℝ → ℝ) (hg : AEStronglyMeasurable (fun τ : ℝ≥0 ↦ g ((t₀ : ℝ) + (τ : ℝ)))
      (TauCeti.Probability.timeMeasure (T₀ - t₀))) :
    ∫ τ : ℝ≥0, g ((t₀ : ℝ) + (τ : ℝ)) ∂TauCeti.Probability.timeMeasure (T₀ - t₀) =
      ∫ s in (t₀ : ℝ)..(T₀ : ℝ), g s := by
  let δ : ℝ≥0 := T₀ - t₀; obtain ⟨h, hh_sm, hh_ae⟩ := hg
  have hmeas_g : AEStronglyMeasurable (fun x : ℝ ↦ g ((t₀ : ℝ) + x))
      ((TauCeti.Probability.timeMeasure δ).map ((↑) : ℝ≥0 → ℝ)) := by
    refine ⟨fun x ↦ h x.toNNReal, hh_sm.comp_measurable continuous_real_toNNReal.measurable, ?_⟩
    obtain ⟨t, hsub, ht_meas, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 hh_ae)
    let s' : Set ℝ := Real.toNNReal ⁻¹' t ∪ (Ici (0 : ℝ))ᶜ
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (t := s') (fun x hx ↦ by
      by_cases h0 : 0 ≤ x
      · exact Or.inl (hsub (by simpa [Real.coe_toNNReal x h0] using hx))
      · exact Or.inr h0) ?_
    rwa [Measure.map_apply NNReal.continuous_coe.measurable
        ((continuous_real_toNNReal.measurable ht_meas).union measurableSet_Ici.compl),
      show ((↑) : ℝ≥0 → ℝ) ⁻¹' s' = t from by ext τ; simp [s']]
  have hint := integral_map NNReal.continuous_coe.measurable.aemeasurable hmeas_g
  rw [map_coe_timeMeasure δ] at hint
  rw [← hint, ← intervalIntegral.integral_of_le (NNReal.coe_nonneg δ),
    intervalIntegral.integral_comp_add_left g (t₀ : ℝ), add_zero,
    show (t₀ : ℝ) + (δ : ℝ) = (T₀ : ℝ) by dsimp only [δ]; rw [NNReal.coe_sub htT]; ring]

private lemma ae_tendsto_zero_of_lintegral_geom {P : Measure Ω}
    {g : ℕ → Ω → ℝ≥0∞} (hg : ∀ m, AEMeasurable (g m) P)
    {C q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ m, ∫⁻ ω, g m ω ∂P ≤ ENNReal.ofReal (C * q ^ m)) :
    ∀ᵐ ω ∂P, Tendsto (fun m ↦ g m ω) atTop (𝓝 0) := by
  have htsum_lt : ∫⁻ ω, ∑' m, g m ω ∂P < ⊤ := by
    rw [lintegral_tsum hg]
    refine lt_of_le_of_lt ((tsum_le_tsum hbound).trans (tsum_le_tsum fun m ↦
      ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hq0 m)))) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (le_max_right C 0) (pow_nonneg hq0 m))
      ((summable_geometric_of_lt_one hq0 hq1).mul_left (max C 0))]
    exact ENNReal.ofReal_lt_top
  have hmeas : AEMeasurable (fun ω ↦ ∑' m, g m ω) P := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    exact AEMeasurable.iSup fun N ↦ Finset.aemeasurable_fun_sum (Finset.range N) fun m _ ↦ hg m
  exact (ae_lt_top' hmeas htsum_lt.ne).mono fun ω hω ↦
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne

private lemma tendsto_integral_and_sq_of_L2 {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    {g : ℝ≥0 → ℝ} {fseq : ℕ → ℝ≥0 → ℝ}
    (hg_sq : Integrable (fun τ ↦ g τ ^ 2) μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf_meas : ∀ m, AEStronglyMeasurable (fseq m) μ)
    (hdiff_int : ∀ m, Integrable (fun τ ↦ (fseq m τ - g τ) ^ 2) μ)
    (hdiff_tendsto : Tendsto (fun m ↦ ∫ τ, (fseq m τ - g τ) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ τ, fseq m τ ∂μ) atTop (𝓝 (∫ τ, g τ ∂μ)) ∧
    Tendsto (fun m ↦ ∫ τ, fseq m τ ^ 2 ∂μ) atTop (𝓝 (∫ τ, g τ ^ 2 ∂μ)) := by
  have hg_int : Integrable g μ :=
    ((memLp_two_iff_integrable_sq hg_meas).2 hg_sq).integrable one_le_two
  have hf_sq_int : ∀ m, Integrable (fun τ ↦ fseq m τ ^ 2) μ := fun m ↦
    (((hdiff_int m).add hg_sq).const_mul 2).mono' ((hf_meas m).pow 2) (ae_of_all _ fun τ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (fseq m τ - 2 * g τ)])
  have hf_int : ∀ m, Integrable (fseq m) μ := fun m ↦
    ((memLp_two_iff_integrable_sq (hf_meas m)).2 (hf_sq_int m)).integrable one_le_two
  have hyoung : ∀ {η : ℝ}, 0 < η → ∀ a b : ℝ, 2 * |a * b| ≤ η * a ^ 2 + η⁻¹ * b ^ 2 :=
    fun {η} hη a b ↦ by
      have h1 : η * (2 * |a * b|) ≤ η ^ 2 * a ^ 2 + b ^ 2 := by
        rcases le_or_gt 0 (a * b) with hge | hlt
        · rw [abs_of_nonneg hge]; nlinarith [sq_nonneg (η * a - b)]
        · rw [abs_of_neg hlt]; nlinarith [sq_nonneg (η * a + b)]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hη.le)
      rwa [show η⁻¹ * (η * (2 * |a * b|)) = 2 * |a * b| by field_simp [hη.ne'],
        show η⁻¹ * (η ^ 2 * a ^ 2 + b ^ 2) = η * a ^ 2 + η⁻¹ * b ^ 2 by field_simp [hη.ne']] at h2
  refine ⟨Metric.tendsto_atTop.2 fun ε hε ↦ ?_, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  · let M : ℝ := (μ univ).toReal + 1; let η : ℝ := ε / (2 * M)
    have hM : 0 < M := by dsimp only [M]; positivity
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hdiff_tendsto (2 * η * ε) (by positivity)
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, ← integral_sub (hf_int m) hg_int]
    have hbound : |∫ τ, (fseq m τ - g τ) ∂μ| ≤
        η * (μ univ).toReal + (4 * η)⁻¹ * ∫ τ, (fseq m τ - g τ) ^ 2 ∂μ := by
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
        ((integral_mono ((hf_int m).sub hg_int).norm
          ((integrable_const η).add ((hdiff_int m).const_mul (4 * η)⁻¹)) fun τ ↦ by
            have h := hyoung (show 0 < 2 * η by positivity) 1 (fseq m τ - g τ)
            dsimp only [Pi.sub_apply, Pi.add_apply]
            rw [Real.norm_eq_abs]
            rw [one_mul, one_pow, mul_one] at h
            have hinv : (2 * η)⁻¹ = 2 * (4 * η)⁻¹ := by field_simp [hη.ne']; ring
            rw [hinv] at h
            linarith).trans_eq ?_)
      dsimp only [Pi.add_apply]
      rw [integral_add (integrable_const η) ((hdiff_int m).const_mul (4 * η)⁻¹), integral_const,
        smul_eq_mul, mul_comm (μ.real univ), measureReal_def, integral_const_mul]
    have hd_lt := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hd_lt
    have h1 : η * (μ univ).toReal < ε / 2 :=
      (mul_lt_mul_of_pos_left (show (μ univ).toReal < M by dsimp only [M]; linarith)
        hη).trans_eq (by dsimp only [η]; field_simp [hM.ne'])
    have h2 : (4 * η)⁻¹ * ∫ τ, (fseq m τ - g τ) ^ 2 ∂μ < ε / 2 :=
      (mul_lt_mul_of_pos_left hd_lt (by positivity : (0 : ℝ) < (4 * η)⁻¹)).trans_eq
        (by field_simp [hη.ne']; ring)
    linarith
  · let G0 : ℝ := ∫ τ, g τ ^ 2 ∂μ; have hG0 : 0 ≤ G0 := integral_nonneg fun _ ↦ sq_nonneg _
    let η : ℝ := ε / (2 * (G0 + 1)); have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hdiff_tendsto (ε / (2 * (1 + η⁻¹))) (by positivity)
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, ← integral_sub (hf_sq_int m) hg_sq]
    have hbound : |∫ τ, (fseq m τ ^ 2 - g τ ^ 2) ∂μ| ≤
        (1 + η⁻¹) * (∫ τ, (fseq m τ - g τ) ^ 2 ∂μ) + η * G0 := by
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
        ((integral_mono ((hf_sq_int m).sub hg_sq).norm
          (((hdiff_int m).const_mul (1 + η⁻¹)).add (hg_sq.const_mul η)) fun τ ↦ by
            dsimp only [Pi.sub_apply, Pi.add_apply]
            rw [Real.norm_eq_abs, show fseq m τ ^ 2 - g τ ^ 2 =
                (fseq m τ - g τ) ^ 2 + 2 * g τ * (fseq m τ - g τ) by ring]
            have htri := abs_add_le ((fseq m τ - g τ) ^ 2) (2 * g τ * (fseq m τ - g τ))
            rw [abs_of_nonneg (sq_nonneg (fseq m τ - g τ)),
              show |2 * g τ * (fseq m τ - g τ)| = 2 * |g τ * (fseq m τ - g τ)| by
                rw [mul_assoc, abs_mul, abs_of_pos two_pos]] at htri
            linarith [hyoung hη (g τ) (fseq m τ - g τ)]).trans_eq ?_)
      dsimp only [Pi.add_apply]
      rw [integral_add ((hdiff_int m).const_mul (1 + η⁻¹)) (hg_sq.const_mul η),
        integral_const_mul, integral_const_mul]
    have hd_lt := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hd_lt
    have h1 : (1 + η⁻¹) * ∫ τ, (fseq m τ - g τ) ^ 2 ∂μ < ε / 2 :=
      (mul_lt_mul_of_pos_left hd_lt (by positivity : (0 : ℝ) < 1 + η⁻¹)).trans_eq
        (by field_simp [show 1 + η⁻¹ ≠ 0 by positivity])
    have h2 : η * G0 < ε / 2 :=
      (mul_lt_mul_of_pos_left (show G0 < G0 + 1 by linarith) hη).trans_eq
        (by dsimp only [η]; field_simp [show G0 + 1 ≠ 0 by positivity])
    linarith

private lemma integral_step_indicator_sum {δ : ℝ≥0} {n : ℕ}
    {r : Fin (n + 1) → ℝ≥0} (hr_mono : StrictMono r) (hrn : r (Fin.last n) = δ)
    (c : Fin n → ℝ) :
    ∫ τ : ℝ≥0, (∑ k : Fin n, (Ioc (r k.castSucc) (r k.succ)).indicator (fun _ ↦ c k) τ)
      ∂TauCeti.Probability.timeMeasure δ =
      ∑ k : Fin n, ((r k.succ : ℝ) - (r k.castSucc : ℝ)) * c k := by
  rw [integral_finsetSum Finset.univ fun k _ ↦ (integrable_const (c k)).indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, measureReal_def,
    TauCeti.Probability.timeMeasure_Ioc,
    min_eq_left (hrn ▸ hr_mono.monotone (Fin.le_last k.succ)),
    ENNReal.toReal_ofReal (sub_nonneg.2 (NNReal.coe_le_coe.2 (hr_mono k.castSucc_lt_succ).le))]

private lemma integral_step_indicator_sum_sq {δ : ℝ≥0} {n : ℕ}
    {r : Fin (n + 1) → ℝ≥0} (hr_mono : StrictMono r) (hrn : r (Fin.last n) = δ)
    (c : Fin n → ℝ) :
    ∫ τ : ℝ≥0, (∑ k : Fin n, (Ioc (r k.castSucc) (r k.succ)).indicator (fun _ ↦ c k) τ) ^ 2
      ∂TauCeti.Probability.timeMeasure δ =
      ∑ k : Fin n, ((r k.succ : ℝ) - (r k.castSucc : ℝ)) * c k ^ 2 := by
  simp_rw [step_indicator_sum_sq hr_mono c]
  exact integral_step_indicator_sum hr_mono hrn (fun k ↦ c k ^ 2)

private lemma ae_tendsto_l2Integral_geom {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) {δ : ℝ≥0}
    (U : Lp ℝ 2 (ℱ.predictableMeasure P δ)) (V : ℕ → Lp ℝ 2 (ℱ.predictableMeasure P δ))
    (hV : ∀ m, ‖V m - U‖ < (1 / 2 : ℝ) ^ m) :
    ∀ᵐ ω ∂P, Tendsto (fun m ↦ (hW.l2Integral δ (V m) : Ω → ℝ) ω) atTop
      (𝓝 ((hW.l2Integral δ U : Ω → ℝ) ω)) := by
  let I : Lp ℝ 2 P := hW.l2Integral δ U
  let diff (m : ℕ) (ω : Ω) : ℝ := (hW.l2Integral δ (V m) : Ω → ℝ) ω - (I : Ω → ℝ) ω
  have hlint_le : ∀ m, ∫⁻ ω, ‖diff m ω‖ₑ ∂P ≤ ENNReal.ofReal (1 * (1 / 2 : ℝ) ^ m) := fun m ↦ by
    rw [one_mul, lintegral_congr_ae
        ((Lp.coeFn_sub (hW.l2Integral δ (V m)) I).symm.mono fun ω hω ↦ by
          rw [show diff m ω = _ from hω]),
      ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
    refine (eLpNorm_le_eLpNorm_of_exponent_le (one_le_two : (1 : ℝ≥0∞) ≤ 2)).trans ?_
    rw [← ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_lt_top.ne, ← Lp.norm_def]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← map_sub, (hW.l2Integral δ).norm_map]; exact (hV m).le
  have hmeas : ∀ m, AEMeasurable (fun ω ↦ ‖diff m ω‖ₑ) P := fun m ↦
    ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).eNorm
  filter_upwards [ae_tendsto_zero_of_lintegral_geom hmeas (by norm_num) (by norm_num) hlint_le]
    with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hω
  rw [ENNReal.toReal_zero] at h0
  exact h0.congr fun m ↦ by
    simp only [Function.comp_apply, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
      Real.norm_eq_abs, diff, I]

private lemma valueFunClosed_le_of_fatou_jensen {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hB : IsIndepFilteredBrownian ℱ B P) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ : ℝ≥0} (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β)
    (hlam : 0 < lam) (htT : t₀ < T₀) (x : EuclideanSpace ℝ (Fin d))
    {X u : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hfX : Integrable (fun ω ↦ f (X (T₀ : ℝ) ω)) P)
    (U : Fin d → Lp ℝ 2 (ℱ.predictableMeasure P (T₀ - t₀)))
    (hu_fiber : ∀ i : Fin d,
      (∀ᵐ ω ∂P, Integrable (fun τ : ℝ≥0 ↦ (u ((t₀ : ℝ) + (τ : ℝ)) ω i) ^ 2)
        (TauCeti.Probability.timeMeasure (T₀ - t₀))) ∧
      Integrable (fun ω ↦ ∫ τ : ℝ≥0, (u ((t₀ : ℝ) + (τ : ℝ)) ω i) ^ 2
        ∂TauCeti.Probability.timeMeasure (T₀ - t₀)) P)
    (hQ_meas : AEStronglyMeasurable (fun ω ↦ gibbsDensity f (T₀ : ℝ) β lam (X (T₀ : ℝ) ω) *
        Real.exp (-(1 / √(2 * β)) *
            (∑ i : Fin d, ((hB.coord i).l2Integral (T₀ - t₀) (U i) : Ω → ℝ) ω) -
          (1 / (4 * β)) * ∑ i : Fin d, ∫ τ : ℝ≥0, (u ((t₀ : ℝ) + (τ : ℝ)) ω i) ^ 2
            ∂TauCeti.Probability.timeMeasure (T₀ - t₀))) P)
    (hFatou : ∫⁻ ω, ENNReal.ofReal (gibbsDensity f (T₀ : ℝ) β lam (X (T₀ : ℝ) ω) *
        Real.exp (-(1 / √(2 * β)) *
            (∑ i : Fin d, ((hB.coord i).l2Integral (T₀ - t₀) (U i) : Ω → ℝ) ω) -
          (1 / (4 * β)) * ∑ i : Fin d, ∫ τ : ℝ≥0, (u ((t₀ : ℝ) + (τ : ℝ)) ω i) ^ 2
            ∂TauCeti.Probability.timeMeasure (T₀ - t₀))) ∂P ≤
      ENNReal.ofReal (hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x)) :
    valueFunClosed f (T₀ : ℝ) β lam (t₀ : ℝ) x ≤
      finiteHorizonCost f (T₀ : ℝ) lam (t₀ : ℝ) X u P := by
  let δ : ℝ≥0 := T₀ - t₀; let μ_δ := TauCeti.Probability.timeMeasure δ
  have ht_lt_T : (t₀ : ℝ) < (T₀ : ℝ) := NNReal.coe_lt_coe.2 htT
  let I : Fin d → Lp ℝ 2 P := fun i ↦ (hB.coord i).l2Integral δ (U i)
  let Q (ω : Ω) : ℝ := gibbsDensity f (T₀ : ℝ) β lam (X (T₀ : ℝ) ω) *
    Real.exp (-(1 / √(2 * β)) * (∑ i : Fin d, I i ω) -
      (1 / (4 * β)) * ∑ i : Fin d, ∫ τ : ℝ≥0, (u ((t₀ : ℝ) + (τ : ℝ)) ω i) ^ 2 ∂μ_δ)
  have hQ_nn : ∀ ω, 0 ≤ Q ω := fun ω ↦
    mul_nonneg (gibbsDensity_pos hf hT hβ hlam _).le (Real.exp_pos _).le
  have hQ_int : Integrable Q P := ⟨hQ_meas, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hQ_nn)]
    exact lt_of_le_of_lt hFatou ENNReal.ofReal_lt_top⟩
  have hQ_le : ∫ ω, Q ω ∂P ≤ hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x := by
    rw [← ENNReal.ofReal_le_ofReal_iff (hLambda_pos hf hT hβ hlam ht_lt_T x).le,
      ofReal_integral_eq_lintegral_ofReal hQ_int (ae_of_all _ hQ_nn)]; exact hFatou
  let M_lam : ℝ := partitionFunc f (T₀ : ℝ) β lam
  have hM_pos : 0 < M_lam := partitionFunc_pos hf hT hβ hlam
  let Φ (ω : Ω) : ℝ := -invTemp (T₀ : ℝ) β lam * f (X (T₀ : ℝ) ω) -
    (1 / √(2 * β)) * (∑ i : Fin d, I i ω) -
    (1 / (4 * β)) * ∑ i : Fin d, ∫ τ : ℝ≥0, (u ((t₀ : ℝ) + (τ : ℝ)) ω i) ^ 2 ∂μ_δ
  have hexp_Φ : ∀ ω, Real.exp (Φ ω) = M_lam * Q ω := fun ω ↦ by
    dsimp only [Φ, Q, M_lam]
    rw [gibbsDensity_def, ← mul_assoc, mul_div_cancel₀ _ hM_pos.ne', ← Real.exp_add]; congr 1; ring
  have hI_sum_int : Integrable (fun ω ↦ ∑ i : Fin d, I i ω) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (Lp.memLp (I i)).integrable one_le_two
  have hu_sum_int : Integrable (fun ω ↦ ∑ i : Fin d,
      ∫ τ : ℝ≥0, (u ((t₀ : ℝ) + (τ : ℝ)) ω i) ^ 2 ∂μ_δ) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hu_fiber i).2
  have hΦ_int : Integrable Φ P :=
    ((hfX.const_mul _).sub (hI_sum_int.const_mul _)).sub (hu_sum_int.const_mul _)
  have hExp_bound : Real.exp (∫ ω, Φ ω ∂P) ≤ M_lam * hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x := by
    refine (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ Set.mem_univ _) hΦ_int
      (by rw [show Real.exp ∘ Φ = fun ω ↦ M_lam * Q ω from funext hexp_Φ]
          exact hQ_int.const_mul M_lam)).trans ?_
    rw [show (∫ ω, Real.exp (Φ ω) ∂P) = M_lam * ∫ ω, Q ω ∂P by
      simp_rw [hexp_Φ]; exact integral_const_mul M_lam Q]
    exact mul_le_mul_of_nonneg_left hQ_le hM_pos.le
  have hcost_ae : (fun ω ↦ ∑ i : Fin d, ∫ τ : ℝ≥0, (u ((t₀ : ℝ) + (τ : ℝ)) ω i) ^ 2 ∂μ_δ) =ᵐ[P]
      fun ω ↦ ∫ s in (t₀ : ℝ)..(T₀ : ℝ), ‖u s ω‖ ^ 2 := by
    filter_upwards [ae_all_iff.2 fun i ↦ (hu_fiber i).1] with ω hω
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hω i]
    have hnorm_sq : (fun τ : ℝ≥0 ↦ ∑ i : Fin d, (u ((t₀ : ℝ) + (τ : ℝ)) ω i) ^ 2) =
        fun τ : ℝ≥0 ↦ ‖u ((t₀ : ℝ) + (τ : ℝ)) ω‖ ^ 2 := funext fun τ ↦ by
      simp [EuclideanSpace.norm_sq_eq]
    rw [hnorm_sq]; exact integral_timeMeasure_eq_intervalIntegral htT.le (fun s ↦ ‖u s ω‖ ^ 2)
      (hnorm_sq ▸ Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hω i).1)
  have hInt_Φ : ∫ ω, Φ ω ∂P =
      -invTemp (T₀ : ℝ) β lam * finiteHorizonCost f (T₀ : ℝ) lam (t₀ : ℝ) X u P := by
    have hI_zero : ∫ ω, (∑ i : Fin d, I i ω) ∂P = 0 := by
      rw [integral_finsetSum Finset.univ fun i _ ↦ (Lp.memLp (I i)).integrable one_le_two]
      simp [I, TauCeti.Probability.IsFilteredPreBrownianReal.integral_l2Integral]
    have hsub1 : Integrable (fun ω ↦ -invTemp (T₀ : ℝ) β lam * f (X (T₀ : ℝ) ω) -
        1 / √(2 * β) * ∑ i : Fin d, I i ω) P :=
      (hfX.const_mul (-invTemp (T₀ : ℝ) β lam)).sub (hI_sum_int.const_mul (1 / √(2 * β)))
    dsimp only [Φ]
    rw [integral_sub hsub1 (hu_sum_int.const_mul (1 / (4 * β))),
      integral_sub (hfX.const_mul (-invTemp (T₀ : ℝ) β lam)) (hI_sum_int.const_mul (1 / √(2 * β))),
      integral_const_mul, integral_const_mul, integral_const_mul, hI_zero, mul_zero, sub_zero,
      integral_congr_ae hcost_ae, finiteHorizonCost_def,
      integral_add hfX ((hu_sum_int.congr hcost_ae).const_mul _), integral_const_mul, invTemp_def]
    field_simp [hT.ne', hβ.ne', hlam.ne']; ring
  have hlog_le : ∫ ω, Φ ω ∂P ≤ Real.log M_lam + Real.log (hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x) := by
    rw [← Real.log_mul hM_pos.ne' (hLambda_pos hf hT hβ hlam ht_lt_T x).ne',
      ← Real.log_exp (∫ ω, Φ ω ∂P)]
    exact Real.log_le_log (Real.exp_pos _) hExp_bound
  rw [hInt_Φ] at hlog_le
  have hmul := mul_le_mul_of_nonpos_left hlog_le
    (neg_nonpos.2 (by positivity) : -(2 * lam * β / (T₀ : ℝ)) ≤ 0)
  rw [valueFunClosed_eq_of_lt f ht_lt_T, valueFun_def, phiLambda_def]
  rw [show -(2 * lam * β / (T₀ : ℝ)) *
        (-invTemp (T₀ : ℝ) β lam * finiteHorizonCost f (T₀ : ℝ) lam (t₀ : ℝ) X u P) =
        finiteHorizonCost f (T₀ : ℝ) lam (t₀ : ℝ) X u P by
      rw [invTemp_def]; field_simp [hT.ne', hβ.ne', hlam.ne']] at hmul
  dsimp only [M_lam] at hmul
  linarith [show lam / (T₀ : ℝ) * (-2 * β * Real.log (hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x)) -
      2 * lam * β / (T₀ : ℝ) * Real.log (partitionFunc f (T₀ : ℝ) β lam) =
      -(2 * lam * β / (T₀ : ℝ)) * (Real.log (partitionFunc f (T₀ : ℝ) β lam) +
        Real.log (hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x)) by ring]

/-- **Unconditional dynamic programming verification lower bound (`Theorem \ref{main_value}`).**
For any admissible controlled diffusion `(X, u)` on any filtered probability space carrying an
independent `d`-dimensional Brownian motion `B`, with integrable terminal cost `f (X T₀)`,
`V_λ(t₀, x) ≤ J^λ_{t₀, x}(u)`. -/
theorem valueFunClosed_le_finiteHorizonCost {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {β lam : ℝ} {t₀ T₀ : ℝ≥0} (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) (hB : IsIndepFilteredBrownian ℱ B P)
    {X u : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hdiff : IsAdmissibleControlledDiffusion ℱ B P hB β t₀ T₀ x X u)
    (hfX : Integrable (fun ω ↦ f (X (T₀ : ℝ) ω)) P) :
    valueFunClosed f (T₀ : ℝ) β lam (t₀ : ℝ) x ≤
      finiteHorizonCost f (T₀ : ℝ) lam (t₀ : ℝ) X u P := by
  have : IsProbabilityMeasure P := hB.isProbability
  have hB0 : ∀ᵐ ω ∂P, ∀ i : Fin d, B i 0 ω = 0 :=
    ae_all_iff.2 fun i ↦ (hB.coord i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  rcases hdiff.htT.eq_or_lt with rfl | htT
  · rw [valueFunClosed_T, finiteHorizonCost_def]
    simp_rw [intervalIntegral.integral_same, mul_zero, add_zero]
    have hX_eq : (fun ω ↦ f (X (t₀ : ℝ) ω)) =ᵐ[P] fun _ ↦ f x := by
      filter_upwards [hdiff.hX_sde, hB0] with ω hXω hB0ω
      rw [show X (t₀ : ℝ) ω = x from by ext i; simpa [hB0ω i] using hXω 0 bot_le i]
    rw [integral_congr_ae hX_eq, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul]
  · let δ : ℝ≥0 := T₀ - t₀; let μ_δ := TauCeti.Probability.timeMeasure δ
    let μ_P := ℱ.predictableMeasure P δ
    have hT_eq : (t₀ : ℝ) + (δ : ℝ) = (T₀ : ℝ) := by
      dsimp only [δ]; rw [NNReal.coe_sub htT.le]; ring
    have hU_memLp : ∀ i : Fin d,
        MemLp (fun p : ℝ≥0 × Ω ↦ u ((t₀ : ℝ) + (p.1 : ℝ)) p.2 i) 2 μ_P := fun i ↦
      (ℱ.memLp_predictableMeasure_iff P (hdiff.hu_pred i) δ 2).2 ((memLp_two_iff_integrable_sq
        ((hdiff.hu_pred i).mono ℱ.predictable_le_prod).aestronglyMeasurable).2 (hdiff.hu_L2 i))
    let U : Fin d → Lp ℝ 2 μ_P := fun i ↦ (hU_memLp i).toLp _
    choose nseq rseq hr_mono hr0 hrn aseq ha_meas Vseq hV_dist huStep_pred hV_ae hV_ito using
      fun m : ℕ ↦ exists_common_partition_approx hB U (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m)
    let uStep (m : ℕ) (i : Fin d) (τ : ℝ≥0) (ω : Ω) : ℝ :=
      ∑ k : Fin (nseq m), (Ioc (rseq m k.castSucc) (rseq m k.succ)).indicator
        (fun _ ↦ aseq m k ω i) τ
    let Xseq (m : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
      x + ∑ j : Fin (nseq m), (((rseq m j.succ : ℝ) - (rseq m j.castSucc : ℝ)) • aseq m j ω +
        √(2 * β) • WithLp.toLp 2
          (fun i : Fin d ↦ B i (rseq m j.succ) ω - B i (rseq m j.castSucc) ω))
    let Eseq (m : ℕ) (ω : Ω) : ℝ :=
      ∏ j : Fin (nseq m), Real.exp (-(1 / √(2 * β)) *
          (∑ i : Fin d, aseq m j ω i * (B i (rseq m j.succ) ω - B i (rseq m j.castSucc) ω)) -
        (((rseq m j.succ : ℝ) - (rseq m j.castSucc : ℝ)) / (4 * β)) * ‖aseq m j ω‖ ^ 2)
    have hlint_m : ∀ m : ℕ,
        ∫⁻ ω, ENNReal.ofReal (gibbsDensity f (T₀ : ℝ) β lam (Xseq m ω) * Eseq m ω) ∂P =
          ENNReal.ofReal (hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x) := fun m ↦ by
      have hfilt : Finset.univ.filter (fun j : Fin (nseq m) ↦ j.1 < (Fin.last (nseq m)).1) =
          Finset.univ := by ext j; simp
      simpa only [Xseq, Eseq, hfilt] using lintegral_stepControl_eq_hLambda hB hf hT hβ hlam
        htT x (rseq m) (hr_mono m) (hr0 m) (hrn m) (aseq m) (ha_meas m)
    have hgibbs_cont : Continuous (gibbsDensity f (T₀ : ℝ) β lam) := by
      simpa only [show hLambdaClosed f (T₀ : ℝ) β lam (T₀ : ℝ) =
        gibbsDensity f (T₀ : ℝ) β lam from funext (hLambdaClosed_T f (T₀ : ℝ) β lam)] using
        continuous_hLambdaClosed_space hf hT hβ hlam (le_refl (T₀ : ℝ))
    have hXE_meas : ∀ m : ℕ, Measurable fun ω ↦
        gibbsDensity f (T₀ : ℝ) β lam (Xseq m ω) * Eseq m ω := fun m ↦ by
      obtain ⟨hXm, hEm⟩ := measurable_step_pair (m := mΩ) B x (rseq m) (aseq m) Finset.univ
        (fun j _ ↦ (ha_meas m j).mono (ℱ.le _) le_rfl)
        (fun j _ i ↦ (((hB.coord i).adapted _).mono (ℱ.le _) le_rfl).sub
          (((hB.coord i).adapted _).mono (ℱ.le _) le_rfl))
      exact (hgibbs_cont.measurable.comp hXm).mul hEm
    have hu_fiber : ∀ i : Fin d,
        (∀ᵐ ω ∂P, Integrable (fun τ : ℝ≥0 ↦ (u ((t₀ : ℝ) + (τ : ℝ)) ω i) ^ 2) μ_δ) ∧
        Integrable (fun ω ↦ ∫ τ : ℝ≥0, (u ((t₀ : ℝ) + (τ : ℝ)) ω i) ^ 2 ∂μ_δ) P := fun i ↦ by
      have h1 := (integrable_prod_iff'
        (((hdiff.hu_pred i).mono ℱ.predictable_le_prod).aestronglyMeasurable.pow 2)).1
        (hdiff.hu_L2 i)
      exact ⟨h1.1, h1.2.congr (ae_of_all _ fun ω ↦ integral_congr_ae (ae_of_all _ fun τ ↦
        Real.norm_of_nonneg (sq_nonneg _)))⟩
    have huStep_L2_tendsto : ∀ i : Fin d, ∀ᵐ ω ∂P,
        Tendsto (fun m ↦ ∫ τ : ℝ≥0, uStep m i τ ω ∂μ_δ) atTop
          (𝓝 (∫ τ : ℝ≥0, u ((t₀ : ℝ) + (τ : ℝ)) ω i ∂μ_δ)) ∧
        Tendsto (fun m ↦ ∫ τ : ℝ≥0, (uStep m i τ ω) ^ 2 ∂μ_δ) atTop
          (𝓝 (∫ τ : ℝ≥0, (u ((t₀ : ℝ) + (τ : ℝ)) ω i) ^ 2 ∂μ_δ)) := fun i ↦ by
      let sqD (m : ℕ) (p : ℝ≥0 × Ω) : ℝ≥0∞ :=
        ENNReal.ofReal ((uStep m i p.1 p.2 - u ((t₀ : ℝ) + (p.1 : ℝ)) p.2 i) ^ 2)
      have hsqD_meas : ∀ m, Measurable[ℱ.predictable] (sqD m) := fun m ↦
        ENNReal.measurable_ofReal.comp
          ((((huStep_pred m i).sub (hdiff.hu_pred i)).measurable).pow_const 2)
      have hlint_sq : ∀ m, ∫⁻ ω, (∫⁻ τ, sqD m (τ, ω) ∂μ_δ) ∂P ≤
          ENNReal.ofReal (1 * (1 / 4 : ℝ) ^ m) := fun m ↦ by
        rw [one_mul, ← lintegral_lintegral_swap
            ((hsqD_meas m).mono ℱ.predictable_le_prod le_rfl).aemeasurable,
          ← ℱ.lintegral_predictableMeasure P (hsqD_meas m) δ]
        let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        let D : Lp ℝ 2 μ_P := Vseq m i - U i
        have hdiff_ae : (fun p ↦ sqD m p) =ᵐ[μ_P] fun p ↦ ‖(D : ℝ≥0 × Ω → ℝ) p‖ₑ ^ (2 : ℝ) := by
          filter_upwards [hV_ae m i, (hU_memLp i).coeFn_toLp,
            Lp.coeFn_sub (Vseq m i) (U i)] with p hVp hUp hsub
          dsimp only [sqD, D]
          rw [hsub, Pi.sub_apply, hVp, hUp, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_two, sq_abs]
        rw [lintegral_congr_ae hdiff_ae,
          show ∫⁻ p, ‖(D : ℝ≥0 × Ω → ℝ) p‖ₑ ^ (2 : ℝ) ∂μ_P =
              (eLpNorm (D : ℝ≥0 × Ω → ℝ) 2 μ_P) ^ (2 : ℝ) by
            rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.aestronglyMeasurable _),
              eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
              show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one],
          ← ENNReal.ofReal_toReal (Lp.memLp D).eLpNorm_lt_top.ne, ← Lp.norm_def,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
        exact ENNReal.ofReal_le_ofReal
          ((pow_le_pow_left₀ (norm_nonneg _) (hV_dist m i).le 2).trans_eq
            (by rw [← pow_mul, mul_comm, pow_mul]; norm_num))
      filter_upwards [(hu_fiber i).1, ae_tendsto_zero_of_lintegral_geom
        (fun m ↦
          (((hsqD_meas m).mono ℱ.predictable_le_prod le_rfl).lintegral_prod_left).aemeasurable)
        (by norm_num) (by norm_num) hlint_sq] with ω hω_sq hω_tendsto
      have hg_sm : AEStronglyMeasurable (fun τ : ℝ≥0 ↦ u ((t₀ : ℝ) + (τ : ℝ)) ω i) μ_δ :=
        (((hdiff.hu_pred i).mono ℱ.predictable_le_prod).comp_measurable
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      have hf_sm : ∀ m, AEStronglyMeasurable (fun τ : ℝ≥0 ↦ uStep m i τ ω) μ_δ := fun m ↦
        (((huStep_pred m i).mono ℱ.predictable_le_prod).comp_measurable
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      have hf_sq : ∀ m, Integrable (fun τ : ℝ≥0 ↦ (uStep m i τ ω) ^ 2) μ_δ := fun m ↦
        (integrable_finsetSum Finset.univ fun k _ ↦
          (integrable_const _).indicator measurableSet_Ioc).congr
          (ae_of_all _ fun τ ↦ (step_indicator_sum_sq (hr_mono m) (fun k ↦ aseq m k ω i) τ).symm)
      have hdiff_int : ∀ m,
          Integrable (fun τ : ℝ≥0 ↦ (uStep m i τ ω - u ((t₀ : ℝ) + (τ : ℝ)) ω i) ^ 2) μ_δ :=
        fun m ↦ (((hf_sq m).add hω_sq).const_mul 2).mono' (((hf_sm m).sub hg_sm).pow 2)
          (ae_of_all _ fun τ ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg (uStep m i τ ω + u ((t₀ : ℝ) + (τ : ℝ)) ω i)])
      refine tendsto_integral_and_sq_of_L2 hω_sq hg_sm hf_sm hdiff_int ?_
      have h0 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hω_tendsto
      rw [ENNReal.toReal_zero] at h0
      exact h0.congr fun m ↦ by
        dsimp only [Function.comp_apply, sqD]
        rw [← ofReal_integral_eq_lintegral_ofReal (hdiff_int m) (ae_of_all _ fun _ ↦ sq_nonneg _),
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    let Q (ω : Ω) : ℝ := gibbsDensity f (T₀ : ℝ) β lam (X (T₀ : ℝ) ω) *
      Real.exp (-(1 / √(2 * β)) * (∑ i : Fin d, ((hB.coord i).l2Integral δ (U i) : Ω → ℝ) ω) -
        (1 / (4 * β)) * ∑ i : Fin d, ∫ τ : ℝ≥0, (u ((t₀ : ℝ) + (τ : ℝ)) ω i) ^ 2 ∂μ_δ)
    have hQ_tendsto : ∀ᵐ ω ∂P, Tendsto (fun m ↦ gibbsDensity f (T₀ : ℝ) β lam (Xseq m ω) * Eseq m ω)
        atTop (𝓝 (Q ω)) := by
      filter_upwards [hdiff.hX_sde, hB0, ae_all_iff.2 fun m ↦ ae_all_iff.2 fun i ↦ hV_ito m i,
        ae_all_iff.2 fun i ↦ ae_tendsto_l2Integral_geom (hB.coord i) (U i) (fun m ↦ Vseq m i)
          (fun m ↦ hV_dist m i), ae_all_iff.2 huStep_L2_tendsto] with ω hXω hB0ω hitoω hIω huω
      have hX_tendsto : Tendsto (fun m ↦ Xseq m ω) atTop (𝓝 (X (T₀ : ℝ) ω)) := by
        refine ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).tendsto _).comp
          (tendsto_pi_nhds.2 fun i ↦ ?_)
        have hXi_eq : ∀ m, Xseq m ω i =
            x i + (∫ τ : ℝ≥0, uStep m i τ ω ∂μ_δ) + √(2 * β) * B i δ ω := fun m ↦ by
          have htel : ∑ j : Fin (nseq m),
              (B i (rseq m j.succ) ω - B i (rseq m j.castSucc) ω) = B i δ ω := by
            have hsub := sub_eq_sum_partition (hr_mono m) ⟨0, hr0 m⟩ ⟨Fin.last (nseq m), hrn m⟩
              (tsub_pos_of_lt htT) (fun s ↦ B i s ω)
            rw [hB0ω i, sub_zero] at hsub; rw [hsub]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hc : (0 : ℝ≥0) ≤ rseq m j.castSucc ∧ rseq m j.succ ≤ δ :=
              ⟨bot_le, hrn m ▸ (hr_mono m).monotone (Fin.le_last j.succ)⟩
            split_ifs; rfl
          dsimp only [Xseq]; rw [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum,
            (integral_step_indicator_sum (hr_mono m) (hrn m) (fun k ↦ aseq m k ω i)).symm, htel]
          ring
        have hlim_i : X (T₀ : ℝ) ω i =
            x i + (∫ τ : ℝ≥0, u ((t₀ : ℝ) + (τ : ℝ)) ω i ∂μ_δ) + √(2 * β) * B i δ ω := by
          have hi := hXω δ le_rfl i; rw [hT_eq] at hi
          rw [show μ_δ = TauCeti.nnvolume.restrict (Ioc 0 δ) from by
            dsimp only [μ_δ]; rw [TauCeti.Probability.timeMeasure_def, ← TauCeti.nnvolume_def]]
          exact hi
        refine (tendsto_congr fun m ↦ (hXi_eq m).symm).mp ?_
        rw [hlim_i]; exact (tendsto_const_nhds.add (huω i).1).add tendsto_const_nhds
      have hE_tendsto : Tendsto (fun m ↦ Eseq m ω) atTop (𝓝 (Real.exp (-(1 / √(2 * β)) *
          (∑ i : Fin d, ((hB.coord i).l2Integral δ (U i) : Ω → ℝ) ω) -
        (1 / (4 * β)) * ∑ i : Fin d, ∫ τ : ℝ≥0, (u ((t₀ : ℝ) + (τ : ℝ)) ω i) ^ 2 ∂μ_δ))) := by
        have hEm_eq : ∀ m, Eseq m ω = Real.exp (-(1 / √(2 * β)) *
              (∑ i : Fin d, ((hB.coord i).l2Integral δ (Vseq m i) : Ω → ℝ) ω) -
            (1 / (4 * β)) * ∑ i : Fin d, ∫ τ : ℝ≥0, (uStep m i τ ω) ^ 2 ∂μ_δ) := fun m ↦ by
          dsimp only [Eseq]; rw [← Real.exp_sum]; congr 1
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm,
            Finset.sum_congr rfl fun i _ ↦ (hitoω m i).symm]
          congr 1
          simp_rw [show ∀ j : Fin (nseq m), ‖aseq m j ω‖ ^ 2 = ∑ i : Fin d, (aseq m j ω i) ^ 2 from
              fun j ↦ by simp [EuclideanSpace.norm_sq_eq],
            div_eq_mul_inv, mul_right_comm _ (4 * β)⁻¹, ← Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          simp_rw [fun i : Fin d ↦ show ∑ j : Fin (nseq m),
              ((rseq m j.succ : ℝ) - (rseq m j.castSucc : ℝ)) * (aseq m j ω i) ^ 2 =
              ∫ τ : ℝ≥0, (uStep m i τ ω) ^ 2 ∂μ_δ by
            dsimp only [uStep]; simp_rw [step_indicator_sum_sq (hr_mono m)]
            exact (integral_step_indicator_sum (hr_mono m) (hrn m) _).symm, one_mul]
        simp_rw [hEm_eq]
        exact Real.continuous_exp.continuousAt.tendsto.comp
          ((tendsto_const_nhds.mul (tendsto_sum_finset Finset.univ fun i _ ↦ hIω i)).sub
            (tendsto_const_nhds.mul (tendsto_sum_finset Finset.univ fun i _ ↦ (huω i).2)))
      exact (hgibbs_cont.continuousAt.tendsto.comp hX_tendsto).mul hE_tendsto
    refine valueFunClosed_le_of_fatou_jensen hB hf hT hβ hlam htT x hfX U hu_fiber
      (aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hXE_meas m).aestronglyMeasurable)
        hQ_tendsto) ?_
    rw [lintegral_congr_ae (hQ_tendsto.mono fun ω hω ↦
      ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω).liminf_eq).symm)]
    refine (lintegral_liminf_le fun m ↦ ENNReal.measurable_ofReal.comp (hXE_meas m)).trans ?_
    simp only [Function.comp_apply]
    rw [show (fun m ↦ ∫⁻ ω, ENNReal.ofReal (gibbsDensity f (T₀ : ℝ) β lam (Xseq m ω) *
          Eseq m ω) ∂P) = fun _ ↦ ENNReal.ofReal (hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x) from
      funext hlint_m, Filter.liminf_const]

/-- Bundled version of `valueFunClosed_le_finiteHorizonCost` for `AdmissibleControlData`. -/
theorem valueFunClosed_le_finiteHorizonCost_data
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {β lam : ℝ} {t₀ T₀ : ℝ≥0} (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) (data : AdmissibleControlData f β t₀ T₀ x) :
    valueFunClosed f (T₀ : ℝ) β lam (t₀ : ℝ) x ≤
      let := data.mΩ
      finiteHorizonCost f (T₀ : ℝ) lam (t₀ : ℝ) data.X data.u data.P :=
  let := data.mΩ
  valueFunClosed_le_finiteHorizonCost hf hT hβ hlam x data.hB data.admissible data.hfX

/-- The set of finite-horizon control costs over all admissible controlled diffusions is
bounded below by `V_λ(t₀, x)`. -/
theorem bddBelow_finiteHorizonCost_range
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {β lam : ℝ} {t₀ T₀ : ℝ≥0} (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) :
    BddBelow (Set.range fun data : AdmissibleControlData f β t₀ T₀ x ↦
      let := data.mΩ
      finiteHorizonCost f (T₀ : ℝ) lam (t₀ : ℝ) data.X data.u data.P) :=
  ⟨valueFunClosed f (T₀ : ℝ) β lam (t₀ : ℝ) x, by
    rintro _ ⟨data, rfl⟩
    exact valueFunClosed_le_finiteHorizonCost_data hf hT hβ hlam x data⟩

end VerificationMain

end Papers.arxiv_2605_24485

end
