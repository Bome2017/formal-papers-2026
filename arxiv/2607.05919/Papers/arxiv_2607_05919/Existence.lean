/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Distribution
   solutions of a static dispersion Schrödinger equation", arXiv:2607.05919,
   https://arxiv.org/abs/2607.05919. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_05919/README.md.
-/

public import Papers.arxiv_2607_05919.RegularityIntegrability
public import Papers.arxiv_2607_05919.CoulombKernel
public import Papers.arxiv_2607_05919.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Bases
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Existence of a Positive Radial Solution for `arXiv:2607.05919`

Constructs a positive, continuous, radial solution $w \in L^9(\mathbb{R}^3)$ of the modified
Coulomb integral equation at $a = 1, q = 7$ in both its $(4\pi)^{-1}$-scaled form
(`exists_positive_scaledIntegralSol_one_seven`) and unscaled form `\eqref{A1}`
(`exists_positive_isIntegralSol_one_seven`) by maximizing $B(f, g) = \int f \, T g$ over
radial nonnegative functions in the unit ball of $L^{8/7}(\mathbb{R}^3)$.
All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev p87 : ℝ≥0∞ := ENNReal.ofReal (8 / 7 : ℝ)
private abbrev p8 : ℝ≥0∞ := ENNReal.ofReal (8 : ℝ)
private abbrev p7 : ℝ≥0∞ := ENNReal.ofReal (7 : ℝ)

/-! ### Part 1: Operator Bounds, Hölder Continuity, and Radial Symmetry -/

section OperatorRegularity

private lemma holderConjugate_eight_p87 : ((8 : ℝ)).HolderConjugate (8 / 7 : ℝ) := by
  rw [Real.holderConjugate_iff]; norm_num
private lemma eLpNorm_eq_lintegral_rpow {p : ℝ} (hp : 0 < p) {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Type*} [NormedAddCommGroup E] {f : α → E}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ p⁻¹ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    hf, ENNReal.toReal_ofReal hp.le, one_div]
private lemma lintegral_enorm_rpow_le {p : ℝ} (hp : 0 < p) {f : E3 → ℝ} {C : ℝ≥0∞}
    (hf : AEStronglyMeasurable f volume) (hle : eLpNorm f (ENNReal.ofReal p) volume ≤ C) :
    ∫⁻ x : E3, ‖f x‖ₑ ^ p ≤ C ^ p := by
  have h := ENNReal.rpow_le_rpow hle hp.le
  rwa [eLpNorm_eq_lintegral_rpow hp hf, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne',
    ENNReal.rpow_one] at h
private lemma lintegral_enorm_mul_le_eLpNorm {f g : E3 → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x : E3, ‖f x‖ₑ * ‖g x‖ₑ ≤ eLpNorm f p8 volume * eLpNorm g p87 volume := by
  rw [eLpNorm_eq_lintegral_rpow (by norm_num) hf, eLpNorm_eq_lintegral_rpow (by norm_num) hg]
  simpa only [Pi.mul_apply, one_div] using ENNReal.lintegral_mul_le_Lp_mul_Lq volume
    holderConjugate_eight_p87 hf.eNorm hg.eNorm
private lemma integrable_mul_of_p8_p87 {f g : E3 → ℝ} (hf : MemLp f p8 volume)
    (hg : MemLp g p87 volume) : Integrable (fun x : E3 ↦ f x * g x) volume :=
  ⟨hf.aestronglyMeasurable.mul hg.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm]
    exact ((lintegral_congr fun x ↦ eNorm_mul _ _).trans_le
      (lintegral_enorm_mul_le_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable)).trans_lt
      (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top)⟩
private lemma integrable_and_integral_rpow_of_memLp {p : ℝ} (hp : 0 < p) {u : E3 → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) volume) (hu_nn : ∀ x, 0 ≤ u x) :
    Integrable (fun x : E3 ↦ (u x) ^ p) volume ∧
      ∫ x : E3, (u x) ^ p = (eLpNorm u (ENNReal.ofReal p) volume).toReal ^ p := by
  have hint : Integrable (fun x : E3 ↦ (u x) ^ p) volume := by
    have h := hu.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp.le] at h
    exact h.congr (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_of_nonneg (hu_nn x)])
  have h2 := congrArg ENNReal.toReal (show ENNReal.ofReal (∫ x : E3, (u x) ^ p) =
      eLpNorm u (ENNReal.ofReal p) volume ^ p by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x ↦
      Real.rpow_nonneg (hu_nn x) _), eLpNorm_eq_lintegral_rpow hp hu.aestronglyMeasurable,
      ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
    exact lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal (hu_nn x), ENNReal.ofReal_rpow_of_nonneg (hu_nn x) hp.le])
  exact ⟨hint, by rwa [ENNReal.toReal_ofReal (integral_nonneg fun x ↦
    Real.rpow_nonneg (hu_nn x) _), ← ENNReal.toReal_rpow] at h2⟩

private def coulombOp (f : E3 → ℝ) (x : E3) : ℝ :=
  (4 * Real.pi)⁻¹ * ∫ y : E3, coulombKernel 1 (x - y) * f y
private def coulombForm (f g : E3 → ℝ) : ℝ := ∫ x : E3, f x * coulombOp g x
private def Cinf : ℝ := (4 * Real.pi)⁻¹ * (eLpNorm (coulombKernel 1) p8 volume).toReal
private lemma integrable_coulombKernel_mul {f : E3 → ℝ} (hf : MemLp f p87 volume) (x : E3) :
    Integrable (fun y : E3 ↦ coulombKernel 1 (x - y) * f y) volume :=
  integrable_mul_of_p8_p87 ((memLp_coulombKernel_of_three_lt zero_lt_one
    (by norm_num : (3 : ℝ) < 8)).comp_measurePreserving (Measure.measurePreserving_sub_left _ x)) hf
private lemma aestronglyMeasurable_coulombOp {f : E3 → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (coulombOp f) volume :=
  (((continuous_coulombKernel zero_lt_one).comp
    (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      hf.comp_snd).integral_prod_right'.const_mul _
private lemma coulombOp_nonneg {f : E3 → ℝ} (hf : ∀ x, 0 ≤ f x) (x : E3) : 0 ≤ coulombOp f x :=
  mul_nonneg (inv_nonneg.mpr (by positivity))
    (integral_nonneg fun y ↦ mul_nonneg (coulombKernel_nonneg zero_le_one _) (hf y))
private lemma enorm_coulombOp_le {f : E3 → ℝ} (hf : AEStronglyMeasurable f volume) (x : E3) :
    ‖coulombOp f x‖ₑ ≤ ENNReal.ofReal Cinf * eLpNorm f p87 volume := by
  have hK0 := memLp_coulombKernel_of_three_lt zero_lt_one (by norm_num : (3 : ℝ) < 8)
  have hmp := Measure.measurePreserving_sub_left (volume : Measure E3) x
  rw [show ENNReal.ofReal Cinf =
      ENNReal.ofReal (4 * Real.pi)⁻¹ * eLpNorm (coulombKernel 1) p8 volume by
      rw [Cinf, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK0.eLpNorm_lt_top.ne],
    coulombOp, eNorm_mul, Real.eNorm_eq_ofReal (by positivity), mul_assoc]; gcongr
  refine ((eNorm_integral_le_lintegral_eNorm _).trans_eq
    (lintegral_congr fun y ↦ eNorm_mul _ _)).trans ?_
  rw [← eLpNorm_comp_measurePreserving hK0.aestronglyMeasurable hmp]
  exact lintegral_enorm_mul_le_eLpNorm (hK0.comp_measurePreserving hmp).aestronglyMeasurable hf
private lemma abs_coulombOp_le {f : E3 → ℝ} (hf : MemLp f p87 volume) (x : E3) :
    |coulombOp f x| ≤ Cinf * (eLpNorm f p87 volume).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne)
    (enorm_coulombOp_le hf.aestronglyMeasurable x)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by unfold Cinf; positivity),
    Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h

private lemma exists_coulombOp_eLpNorm_bound {s : ℝ} (hs : 24 / 5 ≤ s) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : E3 → ℝ, AEStronglyMeasurable f volume →
      eLpNorm (coulombOp f) (ENNReal.ofReal s) volume ≤ C * eLpNorm f p87 volume := by
  have hs0 : 0 < s := by linarith
  have hs_sub : 0 ≤ s - 24 / 5 := by linarith
  let r_nn : ℝ≥0 := ⟨8 / 7, by norm_num⟩; let t_nn : ℝ≥0 := ⟨24 / 5, by norm_num⟩
  have hrel : (t_nn : ℝ)⁻¹ = (r_nn : ℝ)⁻¹ - (2 : ℝ) / Module.finrank ℝ E3 := by
    rw [finrank_euclideanSpace_fin]; change (24 / 5 : ℝ)⁻¹ = (8 / 7 : ℝ)⁻¹ - 2 / (3 : ℕ); norm_num
  obtain ⟨Chls, hChls⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (E := E3) (F := ℝ) volume
    (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast (by norm_num : (1 : ℝ) < 8 / 7)) hrel
  let A : ℝ≥0∞ := ENNReal.ofReal (4 * Real.pi)⁻¹ * (Chls : ℝ≥0∞)
  refine ⟨(ENNReal.ofReal Cinf ^ (s - 24 / 5) * A ^ (24 / 5 : ℝ)) ^ s⁻¹,
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hs0.le) (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hs_sub ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top))), fun f hf ↦ ?_⟩
  have h245 : eLpNorm (coulombOp f) (ENNReal.ofReal (24 / 5 : ℝ)) volume ≤
      A * eLpNorm f p87 volume := by
    have hpt : ∀ x : E3, ‖coulombOp f x‖ₑ ≤
        ENNReal.ofReal (4 * Real.pi)⁻¹ * TauCeti.rieszPotential volume 2 f x := fun x ↦ by
      rw [coulombOp, eNorm_mul, Real.eNorm_eq_ofReal (by positivity)]; gcongr
      rw [TauCeti.rieszPotential_def, finrank_euclideanSpace_fin]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
      filter_upwards [show ∀ᵐ y : E3 ∂volume, y ≠ x by rw [ae_iff]; simp] with y hy
      have hxy : x - y ≠ 0 := sub_ne_zero.mpr hy.symm
      rw [eNorm_mul]; gcongr; rw [Real.eNorm_eq_ofReal (coulombKernel_nonneg zero_le_one _)]
      refine (ENNReal.ofReal_le_ofReal (coulombKernel_le_inv_norm zero_lt_one hxy)).trans_eq ?_
      rw [ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hxy), ofReal_norm]
      norm_num [ENNReal.rpow_neg_one]
    rw [eLpNorm_eq_lintegral_rpow (by norm_num) (aestronglyMeasurable_coulombOp hf)]
    calc (∫⁻ x : E3, ‖coulombOp f x‖ₑ ^ (24 / 5 : ℝ)) ^ (24 / 5 : ℝ)⁻¹
        ≤ (∫⁻ x : E3, (ENNReal.ofReal (4 * Real.pi)⁻¹ *
            TauCeti.rieszPotential volume 2 f x) ^ (24 / 5 : ℝ)) ^ (24 / 5 : ℝ)⁻¹ :=
          ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hpt x) (by norm_num))
            (by norm_num)
      _ = ENNReal.ofReal (4 * Real.pi)⁻¹ *
            eLpNorm (TauCeti.rieszPotential volume 2 f) (ENNReal.ofReal (24 / 5 : ℝ)) volume := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 24 / 5)]
          rw [lintegral_const_mul'' _ ((TauCeti.aemeasurable_rieszPotential hf.eNorm).pow_const _),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            mul_inv_cancel₀ (by norm_num), ENNReal.rpow_one,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top
              (TauCeti.aemeasurable_rieszPotential hf.eNorm).aestronglyMeasurable,
            ENNReal.toReal_ofReal (by norm_num), one_div]; rfl
      _ ≤ A * eLpNorm f p87 volume := by
          rw [show ENNReal.ofReal (24 / 5 : ℝ) = (t_nn : ℝ≥0∞) from
              (ENNReal.ofReal_eq_coe_nnreal (by norm_num)),
            show p87 = (r_nn : ℝ≥0∞) from ENNReal.ofReal_eq_coe_nnreal (by norm_num), mul_assoc]
          gcongr; exact hChls f
  have hint_245 := lintegral_enorm_rpow_le (by norm_num) (aestronglyMeasurable_coulombOp hf) h245
  rw [eLpNorm_eq_lintegral_rpow hs0 (aestronglyMeasurable_coulombOp hf)]
  have hcalc : ∫⁻ x : E3, ‖coulombOp f x‖ₑ ^ s ≤
      (ENNReal.ofReal Cinf ^ (s - 24 / 5) * A ^ (24 / 5 : ℝ)) * eLpNorm f p87 volume ^ s :=
    calc ∫⁻ x : E3, ‖coulombOp f x‖ₑ ^ s
        ≤ ∫⁻ x : E3, (ENNReal.ofReal Cinf * eLpNorm f p87 volume) ^ (s - 24 / 5) *
            ‖coulombOp f x‖ₑ ^ (24 / 5 : ℝ) := lintegral_mono fun x ↦ by
          conv_lhs => rw [← sub_add_cancel s (24 / 5 : ℝ)]
          rw [ENNReal.rpow_add_of_nonneg _ _ hs_sub (by norm_num)]
          gcongr; exact enorm_coulombOp_le hf x
      _ = (ENNReal.ofReal Cinf * eLpNorm f p87 volume) ^ (s - 24 / 5) *
            ∫⁻ x : E3, ‖coulombOp f x‖ₑ ^ (24 / 5 : ℝ) :=
          lintegral_const_mul'' _ ((aestronglyMeasurable_coulombOp hf).eNorm.pow_const _)
      _ ≤ (ENNReal.ofReal Cinf * eLpNorm f p87 volume) ^ (s - 24 / 5) *
            (A * eLpNorm f p87 volume) ^ (24 / 5 : ℝ) := by gcongr
      _ = (ENNReal.ofReal Cinf ^ (s - 24 / 5) * A ^ (24 / 5 : ℝ)) * eLpNorm f p87 volume ^ s := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs_sub, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ hs_sub (by norm_num), sub_add_cancel]
  exact (ENNReal.rpow_le_rpow hcalc (inv_nonneg.mpr hs0.le)).trans_eq (by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hs0.le), ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hs0.ne', ENNReal.rpow_one])

private lemma memLp_coulombOp_of_ge {s : ℝ} (hs : 24 / 5 ≤ s) {f : E3 → ℝ}
    (hf : MemLp f p87 volume) : MemLp (coulombOp f) (ENNReal.ofReal s) volume :=
  let ⟨_, hC, hle⟩ := exists_coulombOp_eLpNorm_bound hs
  (hle f hf.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top hC.lt_top hf.eLpNorm_lt_top)

private lemma exists_coulombOp_holder_bound :
    ∃ L : ℝ, 0 < L ∧ ∀ f : E3 → ℝ, MemLp f p87 volume → ∀ x x' : E3,
      |coulombOp f x - coulombOp f x'| ≤ L * √‖x - x'‖ * (eLpNorm f p87 volume).toReal := by
  let sK : E3 → ℝ := fun z ↦ √(coulombKernel 1 z)
  have hsK_cont : Continuous sK := Real.continuous_sqrt.comp (continuous_coulombKernel zero_lt_one)
  have hK4 := memLp_coulombKernel_of_three_lt zero_lt_one (by norm_num : (3 : ℝ) < 4)
  have hsK_fin : eLpNorm sK p8 volume ≠ ∞ := by
    rw [eLpNorm_eq_lintegral_rpow (by norm_num) hsK_cont.aestronglyMeasurable]
    have hlt := hK4.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow (by norm_num) hK4.aestronglyMeasurable] at hlt
    rw [show ∫⁻ z : E3, ‖sK z‖ₑ ^ (8 : ℝ) = ∫⁻ z : E3, ‖coulombKernel 1 z‖ₑ ^ (4 : ℝ) from
      lintegral_congr fun z ↦ by
        have hnn := coulombKernel_nonneg zero_le_one z
        rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), Real.eNorm_eq_ofReal hnn,
          ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hnn]; norm_num]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) fun htop ↦ hlt.ne (by
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)])
  refine ⟨(4 * Real.pi)⁻¹ * (2 * (eLpNorm sK p8 volume).toReal) + 1, by positivity,
    fun f hf x x' ↦ ?_⟩
  have hsub : coulombOp f x - coulombOp f x' =
      (4 * Real.pi)⁻¹ * ∫ y : E3, (coulombKernel 1 (x - y) - coulombKernel 1 (x' - y)) * f y := by
    rw [coulombOp, coulombOp, ← mul_sub,
      ← integral_sub (integrable_coulombKernel_mul hf x) (integrable_coulombKernel_mul hf x')]
    congr 2; ext y; ring
  have hsK_m : ∀ a : E3, AEStronglyMeasurable (fun y : E3 ↦ sK (a - y)) volume := fun a ↦
    (hsK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hsK_shift : ∀ a : E3, eLpNorm (fun y : E3 ↦ sK (a - y)) p8 volume = eLpNorm sK p8 volume :=
    fun a ↦ eLpNorm_comp_measurePreserving hsK_cont.aestronglyMeasurable
      (Measure.measurePreserving_sub_left volume a)
  have hpt : ∀ y : E3, |coulombKernel 1 (x - y) - coulombKernel 1 (x' - y)| ≤
      √‖x - x'‖ * (sK (x - y) + sK (x' - y)) := fun y ↦ by
    have h1 : |coulombKernel 1 (x - y) - coulombKernel 1 (x' - y)| ≤ ‖x - x'‖ := by
      have h := abs_coulombKernel_sub_le zero_lt_one (x - y) (x' - y)
      simp only [sub_sub_sub_cancel_right] at h; linarith [norm_nonneg (x - x')]
    have h2 : |coulombKernel 1 (x - y) - coulombKernel 1 (x' - y)| ≤
        coulombKernel 1 (x - y) + coulombKernel 1 (x' - y) :=
      abs_le.mpr ⟨by linarith [coulombKernel_nonneg zero_le_one (x - y),
        coulombKernel_nonneg zero_le_one (x' - y)],
        by linarith [coulombKernel_nonneg zero_le_one (x - y),
        coulombKernel_nonneg zero_le_one (x' - y)]⟩
    have hmid : |coulombKernel 1 (x - y) - coulombKernel 1 (x' - y)| ≤
        √‖x - x'‖ * √(coulombKernel 1 (x - y) + coulombKernel 1 (x' - y)) := by
      rw [← Real.sqrt_mul (norm_nonneg _), ← Real.sqrt_sq (abs_nonneg _)]
      exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _))
    refine hmid.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt ?_).trans_eq
      (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))) (Real.sqrt_nonneg _))
    have := Real.sq_sqrt (coulombKernel_nonneg zero_le_one (x - y))
    have := Real.sq_sqrt (coulombKernel_nonneg zero_le_one (x' - y))
    have : 0 ≤ sK (x - y) * sK (x' - y) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    simp only [sK] at this ⊢; nlinarith
  have hle : ‖coulombOp f x - coulombOp f x'‖ₑ ≤
      ENNReal.ofReal (4 * Real.pi)⁻¹ * ENNReal.ofReal (√‖x - x'‖) *
        (2 * eLpNorm sK p8 volume * eLpNorm f p87 volume) := by
    rw [hsub, eNorm_mul, Real.eNorm_eq_ofReal (by positivity), mul_assoc]; gcongr
    calc ‖∫ y : E3, (coulombKernel 1 (x - y) - coulombKernel 1 (x' - y)) * f y‖ₑ
        ≤ ∫⁻ y : E3, ‖coulombKernel 1 (x - y) - coulombKernel 1 (x' - y)‖ₑ * ‖f y‖ₑ :=
          (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y ↦ eNorm_mul _ _)
      _ ≤ ∫⁻ y : E3, ENNReal.ofReal (√‖x - x'‖) *
            (‖sK (x - y)‖ₑ * ‖f y‖ₑ + ‖sK (x' - y)‖ₑ * ‖f y‖ₑ) := lintegral_mono fun y ↦ by
          rw [← add_mul, ← mul_assoc]; gcongr
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal (Real.sqrt_nonneg _),
            Real.eNorm_eq_ofReal (Real.sqrt_nonneg _),
            ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
            ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]; exact ENNReal.ofReal_le_ofReal (hpt y)
      _ = ENNReal.ofReal (√‖x - x'‖) *
            ((∫⁻ y : E3, ‖sK (x - y)‖ₑ * ‖f y‖ₑ) + ∫⁻ y : E3, ‖sK (x' - y)‖ₑ * ‖f y‖ₑ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1
          simpa only [Pi.mul_apply] using lintegral_add_left'
            ((hsK_m x).eNorm.mul hf.aestronglyMeasurable.eNorm)
            (fun y : E3 ↦ ‖sK (x' - y)‖ₑ * ‖f y‖ₑ)
      _ ≤ ENNReal.ofReal (√‖x - x'‖) * (2 * eLpNorm sK p8 volume * eLpNorm f p87 volume) := by
          rw [show 2 * eLpNorm sK p8 volume * eLpNorm f p87 volume = eLpNorm sK p8 volume *
              eLpNorm f p87 volume + eLpNorm sK p8 volume * eLpNorm f p87 volume by ring]
          gcongr <;> [rw [← hsK_shift x]; rw [← hsK_shift x']] <;>
            exact lintegral_enorm_mul_le_eLpNorm (hsK_m _) hf.aestronglyMeasurable
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hsK_fin) hf.eLpNorm_lt_top.ne)) hle
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (4 * Real.pi)⁻¹),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg _), show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hreal
  nlinarith [Real.sqrt_nonneg ‖x - x'‖, ENNReal.toReal_nonneg (a := eLpNorm f p87 volume)]

private lemma continuous_of_half_holder {u : E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hu : ∀ x y : E3, |u x - u y| ≤ L * √‖x - y‖) : Continuous u := by
  rw [Metric.continuous_iff]; intro x ε hε; refine ⟨(ε / L) ^ 2, by positivity, fun x' hx' ↦ ?_⟩
  rw [dist_eq_norm] at hx'; rw [Real.dist_eq]
  exact ((hu x' x).trans_lt (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (norm_nonneg _) hx') hL)
    ).trans_eq (by rw [Real.sqrt_sq (by positivity)]; field_simp [hL.ne'])

private lemma continuous_coulombOp {f : E3 → ℝ} (hf : MemLp f p87 volume) :
    Continuous (coulombOp f) :=
  let ⟨L₀, hL₀, hhol⟩ := exists_coulombOp_holder_bound
  continuous_of_half_holder (L := L₀ * (eLpNorm f p87 volume).toReal + 1) (by positivity)
    fun x y ↦ (hhol f hf x y).trans (by nlinarith [Real.sqrt_nonneg ‖x - y‖])

private lemma exists_linearIsometryEquiv_map {x₁ x₂ : E3} (h : ‖x₁‖ = ‖x₂‖) :
    ∃ e : E3 ≃ₗᵢ[ℝ] E3, e x₁ = x₂ := by
  by_cases hx : x₁ = x₂
  · exact ⟨LinearIsometryEquiv.refl ℝ E3, hx⟩
  set v : E3 := x₁ - x₂; have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  let L : E3 →ₗ[ℝ] E3 :=
    LinearMap.id - ((2 / ‖v‖ ^ 2 : ℝ) • (innerSL ℝ v).toLinearMap).smulRight v
  have hL_apply : ∀ z : E3, L z = z - (2 * ⟪v, z⟫ / ‖v‖ ^ 2) • v := fun z ↦ by
    simp only [L, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_eq_mul]
    rw [show (2 / ‖v‖ ^ 2) * ⟪v, z⟫ = 2 * ⟪v, z⟫ / ‖v‖ ^ 2 by ring]
  have hL_inv : ∀ z : E3, L (L z) = z := fun z ↦ by
    rw [hL_apply, hL_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      show 2 * (⟪v, z⟫ - 2 * ⟪v, z⟫ / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
        -(2 * ⟪v, z⟫ / ‖v‖ ^ 2) by field_simp [hv]; ring, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hL_norm : ∀ z : E3, ‖L z‖ = ‖z‖ := fun z ↦ by
    have hsq : ‖L z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [hL_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm z v]; field_simp [hv]; ring
    nlinarith [norm_nonneg (L z), norm_nonneg z]
  refine ⟨{ LinearEquiv.ofInvolutive L hL_inv with norm_map' := hL_norm }, ?_⟩
  change L x₁ = x₂; rw [hL_apply, show 2 * ⟪v, x₁⟫ = ‖v‖ ^ 2 by
      have hsq : ‖x₂‖ ^ 2 = ‖x₁ - v‖ ^ 2 := by simp [v]
      rw [norm_sub_sq_real, ← real_inner_comm x₁ v] at hsq; linarith [congrArg (· ^ 2) h],
    div_self (pow_ne_zero 2 hv), one_smul]; simp [v]

private lemma coulombOp_radial {f : E3 → ℝ} (hf : ∀ x y : E3, ‖x‖ = ‖y‖ → f x = f y)
    {x₁ x₂ : E3} (hx : ‖x₁‖ = ‖x₂‖) : coulombOp f x₁ = coulombOp f x₂ := by
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_map hx; rw [coulombOp, coulombOp]; congr 1
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun y : E3 ↦ coulombKernel 1 (x₂ - y) * f y)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
    dsimp only; rw [← he, ← e.map_sub, coulombKernel_map_linearIsometryEquiv,
      hf (e y) y (e.norm_map y)])

private lemma integrable_mul_coulombOp {f g : E3 → ℝ} (hf : MemLp f p87 volume)
    (hg : MemLp g p87 volume) : Integrable (fun x : E3 ↦ f x * coulombOp g x) volume :=
  (integrable_mul_of_p8_p87 (memLp_coulombOp_of_ge (s := 8) (by norm_num) hg) hf).congr
    (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
private lemma abs_coulombForm_le {f g : E3 → ℝ} (hf : MemLp f p87 volume)
    (hg : MemLp g p87 volume) : |coulombForm f g| ≤
      (eLpNorm f p87 volume).toReal * (eLpNorm (coulombOp g) p8 volume).toReal := by
  have hTg := memLp_coulombOp_of_ge (s := 8) (by norm_num) hg
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hTg.eLpNorm_lt_top.ne)
    ((((eNorm_integral_le_lintegral_eNorm _).trans_eq
      (lintegral_congr fun x ↦ by rw [eNorm_mul, mul_comm])).trans
      (lintegral_enorm_mul_le_eLpNorm hTg.aestronglyMeasurable hf.aestronglyMeasurable)).trans_eq
      (mul_comm _ _) : ‖coulombForm f g‖ₑ ≤ eLpNorm f p87 volume * eLpNorm (coulombOp g) p8 volume)
  rwa [ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h
private lemma integrable_prod_coulombKernel {f g : E3 → ℝ} (hf : MemLp f p87 volume)
    (hg : MemLp g p87 volume) : Integrable
      (fun p : E3 × E3 ↦ coulombKernel 1 (p.1 - p.2) * (f p.1 * g p.2)) (volume.prod volume) := by
  have hmeas : AEStronglyMeasurable
      (fun p : E3 × E3 ↦ coulombKernel 1 (p.1 - p.2) * (f p.1 * g p.2)) (volume.prod volume) :=
    ((continuous_coulombKernel zero_lt_one).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd)
  refine ⟨hmeas, ?_⟩; rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hmeas.eNorm]
  have hg_abs : MemLp (fun y : E3 ↦ |g y|) p87 volume := by simpa [Real.norm_eq_abs] using hg.norm
  have hTg_abs := memLp_coulombOp_of_ge (s := 8) (by norm_num) hg_abs
  simp_rw [show ∀ x : E3, ∫⁻ y : E3, ‖coulombKernel 1 (x - y) * (f x * g y)‖ₑ =
      ‖f x‖ₑ * (ENNReal.ofReal (4 * Real.pi) * ‖coulombOp (fun y ↦ |g y|) x‖ₑ) from fun x ↦ by
    have hlint : ∫⁻ y : E3, ‖coulombKernel 1 (x - y) * g y‖ₑ =
        ENNReal.ofReal (∫ y : E3, coulombKernel 1 (x - y) * |g y|) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_coulombKernel_mul hg_abs x)
        (Filter.Eventually.of_forall fun y ↦
          mul_nonneg (coulombKernel_nonneg zero_le_one _) (abs_nonneg _))]
      exact lintegral_congr fun y ↦ by
        rw [eNorm_mul, Real.eNorm_eq_ofReal (coulombKernel_nonneg zero_le_one _),
          Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (coulombKernel_nonneg zero_le_one _)]
    calc ∫⁻ y : E3, ‖coulombKernel 1 (x - y) * (f x * g y)‖ₑ
        = ∫⁻ y : E3, ‖f x‖ₑ * ‖coulombKernel 1 (x - y) * g y‖ₑ :=
          lintegral_congr fun y ↦ by simp only [eNorm_mul]; ring
      _ = ‖f x‖ₑ * ∫⁻ y : E3, ‖coulombKernel 1 (x - y) * g y‖ₑ :=
          lintegral_const_mul'' _ ((continuous_coulombKernel zero_lt_one).comp
            (continuous_const.sub continuous_id) |>.aestronglyMeasurable.mul
            hg.aestronglyMeasurable).eNorm
      _ = ‖f x‖ₑ * (ENNReal.ofReal (4 * Real.pi) * ‖coulombOp (fun y ↦ |g y|) x‖ₑ) := by
          rw [hlint, Real.eNorm_eq_ofReal (coulombOp_nonneg (fun _ ↦ abs_nonneg _) x),
            coulombOp, ← ENNReal.ofReal_mul (by positivity)]; congr 2; field_simp [Real.pi_ne_zero]]
  calc ∫⁻ x : E3, ‖f x‖ₑ * (ENNReal.ofReal (4 * Real.pi) * ‖coulombOp (fun y ↦ |g y|) x‖ₑ)
      = ENNReal.ofReal (4 * Real.pi) * ∫⁻ x : E3, ‖coulombOp (fun y ↦ |g y|) x‖ₑ * ‖f x‖ₑ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact lintegral_congr fun _ ↦ by ring
    _ ≤ ENNReal.ofReal (4 * Real.pi) *
          (eLpNorm (coulombOp (fun y ↦ |g y|)) p8 volume * eLpNorm f p87 volume) := by
        gcongr; exact lintegral_enorm_mul_le_eLpNorm hTg_abs.aestronglyMeasurable
          hf.aestronglyMeasurable
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top hTg_abs.eLpNorm_lt_top hf.eLpNorm_lt_top)

private lemma coulombForm_eq_prod {f g : E3 → ℝ} (hf : MemLp f p87 volume)
    (hg : MemLp g p87 volume) : coulombForm f g = (4 * Real.pi)⁻¹ *
      ∫ p : E3 × E3, coulombKernel 1 (p.1 - p.2) * (f p.1 * g p.2) ∂(volume.prod volume) := by
  rw [integral_prod _ (integrable_prod_coulombKernel hf hg), ← integral_const_mul, coulombForm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [coulombOp, ← mul_assoc, mul_comm (f x), mul_assoc, ← integral_const_mul]
  congr 1; exact congrArg (integral volume) (funext fun y ↦ by ring)

private lemma coulombForm_comm {f g : E3 → ℝ} (hf : MemLp f p87 volume)
    (hg : MemLp g p87 volume) : coulombForm f g = coulombForm g f := by
  rw [coulombForm_eq_prod hf hg, coulombForm_eq_prod hg hf]; congr 1
  rw [integral_prod _ (integrable_prod_coulombKernel hf hg),
    integral_prod_symm _ (integrable_prod_coulombKernel hg hf)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [coulombKernel_sub_comm, mul_comm (g y) (f x)]))

end OperatorRegularity

/-! ### Part 2: Positive Semidefiniteness via Gaussian Mixture -/

section GaussianMixture

private lemma sq_image_Ioi : (fun u : ℝ ↦ u ^ 2) '' Ioi 0 = Ioi 0 :=
  Set.ext fun t ↦ ⟨fun ⟨_, hu, h⟩ ↦ h ▸ sq_pos_of_pos hu,
    fun ht ↦ ⟨√t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩⟩
private lemma sq_hasDerivWithinAt_Ioi :
    ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ ↦ u ^ 2) (2 * u) (Ioi 0) u := fun u _ ↦
  (show HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * u) u by simpa using hasDerivAt_pow 2 u).hasDerivWithinAt
private lemma sq_injOn_Ioi : InjOn (fun u : ℝ ↦ u ^ 2) (Ioi 0) := fun u₁ h1 u₂ h2 heq ↦ by
  nlinarith [le_of_lt h1, le_of_lt h2]
private lemma sq_rpow_neg_half {u : ℝ} (hu : 0 < u) : 2 * u * (u ^ 2) ^ (-1 / 2 : ℝ) = 2 := by
  rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le,
    show ((2 : ℕ) : ℝ) * (-1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; field_simp [hu.ne']

private lemma integrableOn_rpow_neg_half_mul_exp {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ) * Real.exp (-t * r ^ 2)) (Ioi 0) volume := by
  rw [← sq_image_Ioi, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi sq_hasDerivWithinAt_Ioi sq_injOn_Ioi]
  exact (((integrable_exp_neg_mul_sq (sq_pos_of_pos hr)).const_mul 2).integrableOn).congr_fun
    (fun u (hu : 0 < u) ↦ by
      simp only [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * u)]
      rw [← mul_assoc, sq_rpow_neg_half hu, show -u ^ 2 * r ^ 2 = -(r ^ 2) * u ^ 2 by ring])
    measurableSet_Ioi

private lemma integral_rpow_neg_half_mul_exp {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) * Real.exp (-t * r ^ 2) = √Real.pi / r := by
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (g := fun t : ℝ ↦ t ^ (-1 / 2 : ℝ) * Real.exp (-t * r ^ 2))
    measurableSet_Ioi sq_hasDerivWithinAt_Ioi sq_injOn_Ioi
  rw [sq_image_Ioi] at hchg
  rw [hchg, setIntegral_congr_fun measurableSet_Ioi (fun u (hu : 0 < u) ↦ by
      rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * u), ← mul_assoc, sq_rpow_neg_half hu,
        show -u ^ 2 * r ^ 2 = -(r ^ 2) * u ^ 2 by ring] :
      ∀ u ∈ Ioi (0 : ℝ), |2 * u| • ((u ^ 2) ^ (-1 / 2 : ℝ) * Real.exp (-u ^ 2 * r ^ 2)) =
        2 * Real.exp (-(r ^ 2) * u ^ 2)),
    integral_const_mul, integral_gaussian_Ioi, Real.sqrt_div Real.pi_nonneg, Real.sqrt_sq hr.le]
  ring

private lemma integral_cauchy_schlomilch {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) * Real.exp (-t * r ^ 2 - (4 * t)⁻¹) =
      √Real.pi * Real.exp (-r) / r := by
  have hchg1 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (g := fun t : ℝ ↦ t ^ (-1 / 2 : ℝ) * Real.exp (-t * r ^ 2 - (4 * t)⁻¹))
    measurableSet_Ioi sq_hasDerivWithinAt_Ioi sq_injOn_Ioi
  rw [sq_image_Ioi] at hchg1; set I : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (-(r * u - (2 * u)⁻¹) ^ 2)
  have hstep1 : ∫ t in Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) * Real.exp (-t * r ^ 2 - (4 * t)⁻¹) =
      2 * Real.exp (-r) * I := by
    rw [hchg1, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u (hu0 : 0 < u) ↦ by
      rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * u), ← mul_assoc, sq_rpow_neg_half hu0,
        show -(u ^ 2) * r ^ 2 - (4 * u ^ 2)⁻¹ = -r + -(r * u - (2 * u)⁻¹) ^ 2 by
          field_simp [hu0.ne']; ring, Real.exp_add]; ring
  have hI_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-(r * u - (2 * u)⁻¹) ^ 2)) (Ioi 0) volume := by
    refine (((integrable_exp_neg_mul_sq (sq_pos_of_pos hr)).const_mul (Real.exp r)).integrableOn
      (s := Ioi 0)).mono' ((ContinuousOn.rexp (ContinuousOn.neg (ContinuousOn.pow
      ((continuousOn_const.mul continuousOn_id).sub ((continuousOn_const.mul continuousOn_id).inv₀
        fun u hu ↦ mul_ne_zero two_ne_zero (ne_of_gt hu))) 2))).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu0 : 0 < u)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsq : -(r * u - (2 * u)⁻¹) ^ 2 = r - r ^ 2 * u ^ 2 - (4 * u ^ 2)⁻¹ := by
      field_simp [hu0.ne']; ring
    linarith [show (0 : ℝ) ≤ (4 * u ^ 2)⁻¹ by positivity]
  have hinv_img : (fun u : ℝ ↦ (2 * r * u)⁻¹) '' Ioi 0 = Ioi 0 := Set.ext fun v ↦
    ⟨fun ⟨_, hu, h⟩ ↦ h ▸ inv_pos.mpr (mul_pos (mul_pos zero_lt_two hr) hu), fun hv ↦
      ⟨(2 * r * v)⁻¹, inv_pos.mpr (mul_pos (mul_pos zero_lt_two hr) hv),
        by field_simp [hr.ne', hv.ne']⟩⟩
  have hinv_drv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ (2 * r * u)⁻¹) (-(2 * r * u ^ 2)⁻¹) (Ioi 0) u :=
    fun u (hu0 : 0 < u) ↦ (((show HasDerivAt (fun v : ℝ ↦ 2 * r * v) (2 * r) u by
      simpa using (hasDerivAt_id u).const_mul (2 * r)).inv (by positivity)).congr_deriv
      (by field_simp [hr.ne', hu0.ne'])).hasDerivWithinAt
  have hinv_inj : InjOn (fun u : ℝ ↦ (2 * r * u)⁻¹) (Ioi 0) := fun _ _ _ _ heq ↦
    mul_left_cancel₀ (by positivity : (2 * r : ℝ) ≠ 0) (inv_injective heq)
  have hinv_pt : ∀ u ∈ Ioi (0 : ℝ),
      |(-(2 * r * u ^ 2)⁻¹)| • Real.exp (-(r * (2 * r * u)⁻¹ - (2 * (2 * r * u)⁻¹)⁻¹) ^ 2) =
        (2 * r * u ^ 2)⁻¹ * Real.exp (-(r * u - (2 * u)⁻¹) ^ 2) := fun u (hu0 : 0 < u) ↦ by
    rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity : 0 < (2 * r * u ^ 2)⁻¹)]
    congr 2; field_simp [hr.ne', hu0.ne']; ring
  have hI_inv : I =
      ∫ u in Ioi (0 : ℝ), (2 * r * u ^ 2)⁻¹ * Real.exp (-(r * u - (2 * u)⁻¹) ^ 2) := by
    have hchg2 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (g := fun u : ℝ ↦ Real.exp (-(r * u - (2 * u)⁻¹) ^ 2)) measurableSet_Ioi hinv_drv hinv_inj
    rw [hinv_img] at hchg2; exact hchg2.trans (setIntegral_congr_fun measurableSet_Ioi hinv_pt)
  have hI_inv_int : IntegrableOn
      (fun u : ℝ ↦ (2 * r * u ^ 2)⁻¹ * Real.exp (-(r * u - (2 * u)⁻¹) ^ 2)) (Ioi 0) volume :=
    ((MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      (g := fun u : ℝ ↦ Real.exp (-(r * u - (2 * u)⁻¹) ^ 2)) measurableSet_Ioi hinv_drv
      hinv_inj).mp (by rwa [hinv_img])).congr_fun hinv_pt measurableSet_Ioi
  have h2I : 2 * I = √Real.pi / r := by
    have hsum : 2 * I = r⁻¹ *
        ∫ u in Ioi (0 : ℝ), (r + (2 * u ^ 2)⁻¹) * Real.exp (-(r * u - (2 * u)⁻¹) ^ 2) := by
      rw [two_mul]; conv_lhs => rhs; rw [hI_inv]
      rw [← integral_add hI_int hI_inv_int, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u (hu0 : 0 < u) ↦ by
        field_simp [hr.ne', hu0.ne']
    let hfun : ℝ → ℝ := fun u ↦ r * u - (2 * u)⁻¹
    have hh_img : hfun '' Ioi 0 = univ := by
      ext s; simp only [mem_image, mem_Ioi, mem_univ, iff_true]
      have hsq : |s| < √(s ^ 2 + 2 * r) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)
      have hnum : 0 < s + √(s ^ 2 + 2 * r) := by linarith [neg_abs_le s]
      refine ⟨(s + √(s ^ 2 + 2 * r)) / (2 * r), by positivity, ?_⟩
      have hnum2 : (s + √(s ^ 2 + 2 * r)) ^ 2 - 2 * r = 2 * s * (s + √(s ^ 2 + 2 * r)) := by
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ s ^ 2 + 2 * r)]
      simp only [hfun]
      rw [show r * ((s + √(s ^ 2 + 2 * r)) / (2 * r)) - (2 * ((s + √(s ^ 2 + 2 * r)) / (2 * r)))⁻¹ =
          ((s + √(s ^ 2 + 2 * r)) ^ 2 - 2 * r) / (2 * (s + √(s ^ 2 + 2 * r))) by
        field_simp [hr.ne', hnum.ne'], hnum2]; field_simp [hnum.ne']
    have hh_inj : InjOn hfun (Ioi 0) := fun u₁ (h1 : 0 < u₁) u₂ (h2 : 0 < u₂) heq ↦ by
      rcases mul_eq_zero.mp (by rw [show (u₁ - u₂) * (r + (2 * u₁ * u₂)⁻¹) =
          r * u₁ - (2 * u₁)⁻¹ - (r * u₂ - (2 * u₂)⁻¹) by field_simp [h1.ne', h2.ne']; ring,
        sub_eq_zero.mpr heq] : (u₁ - u₂) * (r + (2 * u₁ * u₂)⁻¹) = 0) with hsub | hpos
      · linarith
      · linarith [show (0 : ℝ) < r + (2 * u₁ * u₂)⁻¹ by positivity]
    have hchg3 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (f := hfun) (f' := fun u : ℝ ↦ r + (2 * u ^ 2)⁻¹) (g := fun s : ℝ ↦ Real.exp (-s ^ 2))
      measurableSet_Ioi (fun u (hu0 : 0 < u) ↦ by
        have h1 : HasDerivAt (fun v : ℝ ↦ r * v) r u := by simpa using (hasDerivAt_id u).const_mul r
        have h2 : HasDerivAt (fun v : ℝ ↦ (2 * v)⁻¹) (-(2 * u ^ 2)⁻¹) u :=
          ((show HasDerivAt (fun v : ℝ ↦ 2 * v) 2 u by
            simpa using (hasDerivAt_id u).const_mul 2).inv (by positivity)).congr_deriv
            (by field_simp [hu0.ne'])
        exact ((h1.sub h2).congr_deriv (by ring)).hasDerivWithinAt) hh_inj
    rw [hh_img, Measure.restrict_univ] at hchg3
    rw [hsum, show (∫ u in Ioi (0 : ℝ), (r + (2 * u ^ 2)⁻¹) * Real.exp (-(r * u - (2 * u)⁻¹) ^ 2)) =
      √Real.pi by
      rw [← (by simpa using integral_gaussian (1 : ℝ) : ∫ s : ℝ, Real.exp (-s ^ 2) = √Real.pi),
        hchg3]
      exact setIntegral_congr_fun measurableSet_Ioi fun u (hu0 : 0 < u) ↦ by
        rw [smul_eq_mul, abs_of_pos (by positivity : 0 < r + (2 * u ^ 2)⁻¹)]]; ring
  rw [hstep1, show I = √Real.pi / (2 * r) by
    linarith [show √Real.pi / (2 * r) = (√Real.pi / r) / 2 by ring]]; ring

private lemma coulombKernel_one_eq_gaussian_mixture {z : E3} (hz : z ≠ 0) :
    coulombKernel 1 z = (√Real.pi)⁻¹ * ∫ t in Ioi (0 : ℝ),
        t ^ (-1 / 2 : ℝ) * (1 - Real.exp (-(4 * t)⁻¹)) * Real.exp (-t * ‖z‖ ^ 2) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz; have hint1 := integrableOn_rpow_neg_half_mul_exp hr
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ) * Real.exp (-t * ‖z‖ ^ 2 - (4 * t)⁻¹)) (Ioi 0) volume := by
    refine hint1.mono' (((ContinuousOn.rpow_const continuousOn_id
      fun t ht ↦ Or.inl (ne_of_gt ht)).mul (ContinuousOn.rexp
        ((continuousOn_id.neg.mul continuousOn_const).sub ((continuousOn_const.mul continuousOn_id
          ).inv₀ fun t ht ↦ mul_ne_zero (by norm_num) (ne_of_gt ht))))).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht0 : 0 < t)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [show (0 : ℝ) ≤ (4 * t)⁻¹ by positivity])) (Real.rpow_nonneg ht0.le _)
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ by
        rw [sub_eq_add_neg (-t * ‖z‖ ^ 2), Real.exp_add]; ring :
        ∀ t ∈ Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) * (1 - Real.exp (-(4 * t)⁻¹)) * Real.exp (-t * ‖z‖ ^ 2)
          = t ^ (-1 / 2 : ℝ) * Real.exp (-t * ‖z‖ ^ 2) -
            t ^ (-1 / 2 : ℝ) * Real.exp (-t * ‖z‖ ^ 2 - (4 * t)⁻¹)),
    integral_sub hint1 hint2, integral_rpow_neg_half_mul_exp hr, integral_cauchy_schlomilch hr,
    coulombKernel_eq_of_ne_zero zero_lt_one hz]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hr.ne']

private lemma integrable_exp_neg_mul_norm_sq_e3 {a : ℝ} (ha : 0 < a) :
    Integrable (fun w : E3 ↦ Real.exp (-a * ‖w‖ ^ 2)) volume := by
  let g : (Fin 3 → ℝ) → ℝ := fun v ↦ ∏ i : Fin 3, Real.exp (-a * (v i) ^ 2)
  rw [show (fun w : E3 ↦ Real.exp (-a * ‖w‖ ^ 2)) = g ∘ (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm by
    ext w; simp only [Function.comp_apply, g, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      Finset.mul_sum, Real.exp_sum]; rfl]
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)
    ).integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding).mpr
    (MeasureTheory.Integrable.fintype_prod (fun (_ : Fin 3) ↦ integrable_exp_neg_mul_sq ha))

private lemma integral_exp_neg_mul_norm_sq_e3 {a : ℝ} (ha : 0 < a) :
    ∫ w : E3, Real.exp (-a * ‖w‖ ^ 2) = (Real.pi / a) ^ (3 / 2 : ℝ) := by
  let g : (Fin 3 → ℝ) → ℝ := fun v ↦ ∏ i : Fin 3, Real.exp (-a * (v i) ^ 2)
  simp_rw [show ∀ w : E3, Real.exp (-a * ‖w‖ ^ 2) =
      g ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm w) from fun w ↦ by
    simp only [g, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum, Real.exp_sum]
    rfl]
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)).integral_comp'
      (g := g)]
  change ∫ y : Fin 3 → ℝ, ∏ i : Fin 3, Real.exp (-a * (y i) ^ 2)
    ∂(Measure.pi fun (_ : Fin 3) ↦ (volume : Measure ℝ)) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod (fun _ s ↦ Real.exp (-a * s ^ 2))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, integral_gaussian]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((Real.pi / a) ^ (1 / 2 : ℝ)) 3,
    ← Real.rpow_mul (by positivity)]; norm_num

private lemma exp_neg_mul_norm_sub_sq_eq {t : ℝ} (ht : 0 < t) (x y : E3) :
    Real.exp (-t * ‖x - y‖ ^ 2) = (4 * t / Real.pi) ^ (3 / 2 : ℝ) *
      ∫ z : E3, Real.exp (-2 * t * ‖x - z‖ ^ 2) * Real.exp (-2 * t * ‖y - z‖ ^ 2) := by
  set m : E3 := (1 / 2 : ℝ) • (x + y)
  have hpar : ∀ z : E3, -2 * t * ‖x - z‖ ^ 2 + -2 * t * ‖y - z‖ ^ 2 =
      -t * ‖x - y‖ ^ 2 + -(4 * t) * ‖z - m‖ ^ 2 := fun z ↦ by
    have hnorm : 2 * ‖x - z‖ ^ 2 + 2 * ‖y - z‖ ^ 2 = ‖x - y‖ ^ 2 + 4 * ‖z - m‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.sub_apply,
        PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, m, Fin.sum_univ_three]; ring
    nlinarith
  rw [show (fun z : E3 ↦ Real.exp (-2 * t * ‖x - z‖ ^ 2) * Real.exp (-2 * t * ‖y - z‖ ^ 2)) =
      fun z ↦ Real.exp (-t * ‖x - y‖ ^ 2) * Real.exp (-(4 * t) * ‖z - m‖ ^ 2) by
      ext z; rw [← Real.exp_add, hpar z, Real.exp_add],
    integral_const_mul, integral_sub_right_eq_self (fun w : E3 ↦ Real.exp (-(4 * t) * ‖w‖ ^ 2)) m,
    integral_exp_neg_mul_norm_sq_e3 (by positivity), ← mul_assoc,
    mul_comm ((4 * t / Real.pi) ^ (3 / 2 : ℝ)), mul_assoc,
    ← Real.mul_rpow (by positivity) (by positivity),
    show 4 * t / Real.pi * (Real.pi / (4 * t)) = 1 by field_simp [Real.pi_ne_zero, ht.ne'],
    Real.one_rpow, mul_one]

private def gaussWeight (t : ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * (√Real.pi)⁻¹ * t ^ (-1 / 2 : ℝ) *
    (1 - Real.exp (-(4 * t)⁻¹)) * (4 * t / Real.pi) ^ (3 / 2 : ℝ)
private lemma measurable_gaussWeight : Measurable gaussWeight :=
  ((((measurable_const.mul measurable_const).mul (measurable_id.pow_const _)).mul
    (measurable_const.sub (Real.continuous_exp.measurable.comp
      ((measurable_const.mul measurable_id).inv.neg)))).mul
    (((measurable_const.mul measurable_id).div_const _).pow_const _))
private lemma gaussWeight_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ gaussWeight t :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
    (Real.rpow_nonneg ht.le _))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))))
    (Real.rpow_nonneg (by positivity) _)
private def gaussPair (x y : E3) (tz : ℝ × E3) : ℝ :=
  gaussWeight tz.1 *
    (Real.exp (-2 * tz.1 * ‖x - tz.2‖ ^ 2) * Real.exp (-2 * tz.1 * ‖y - tz.2‖ ^ 2))

private lemma gaussKernel_eval {x y : E3} (hxy : x ≠ y) (c : ℝ) :
    ∫⁻ tz : ℝ × E3, ENNReal.ofReal (|c| * gaussPair x y tz)
      ∂((volume.restrict (Ioi 0)).prod volume) =
      ENNReal.ofReal ((4 * Real.pi)⁻¹ * coulombKernel 1 (x - y) * |c|) ∧
    ∫ tz : ℝ × E3, c * gaussPair x y tz ∂((volume.restrict (Ioi 0)).prod volume) =
      (4 * Real.pi)⁻¹ * coulombKernel 1 (x - y) * c := by
  have hxy_sub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hmeas_p : Measurable (gaussPair x y) :=
    (measurable_gaussWeight.comp measurable_fst).mul (by fun_prop)
  have hpair_nn : ∀ {t : ℝ} (ht : 0 < t) (z : E3), 0 ≤ gaussPair x y (t, z) := fun ht _ ↦
    mul_nonneg (gaussWeight_nonneg ht) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hz_int : ∀ t > (0 : ℝ), Integrable (fun z : E3 ↦
      Real.exp (-2 * t * ‖x - z‖ ^ 2) * Real.exp (-2 * t * ‖y - z‖ ^ 2)) volume := fun t ht ↦ by
    refine ((show Integrable (fun z : E3 ↦ Real.exp (-2 * t * ‖x - z‖ ^ 2)) volume by
        simpa [Function.comp_def, neg_mul] using
          ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
            (MeasurableEquiv.subLeft x).measurableEmbedding).mpr
            (integrable_exp_neg_mul_norm_sq_e3 (by positivity : 0 < 2 * t))).mono'
      (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y - z‖]))
  have hz_val : ∀ t ∈ Ioi (0 : ℝ), ∀ d : ℝ, ∫ z : E3, d * gaussPair x y (t, z) =
      (4 * Real.pi)⁻¹ * (√Real.pi)⁻¹ * d *
        (t ^ (-1 / 2 : ℝ) * (1 - Real.exp (-(4 * t)⁻¹)) * Real.exp (-t * ‖x - y‖ ^ 2)) :=
    fun t (ht0 : 0 < t) d ↦ by
      rw [show (fun z : E3 ↦ d * gaussPair x y (t, z)) = fun z ↦ (d * gaussWeight t) *
            (Real.exp (-2 * t * ‖x - z‖ ^ 2) * Real.exp (-2 * t * ‖y - z‖ ^ 2)) by
          ext z; simp only [gaussPair]; ring, integral_const_mul, gaussWeight,
        show d * ((4 * Real.pi)⁻¹ * (√Real.pi)⁻¹ * t ^ (-1 / 2 : ℝ) *
              (1 - Real.exp (-(4 * t)⁻¹)) * (4 * t / Real.pi) ^ (3 / 2 : ℝ)) *
              ∫ z : E3, Real.exp (-2 * t * ‖x - z‖ ^ 2) * Real.exp (-2 * t * ‖y - z‖ ^ 2) =
            (4 * Real.pi)⁻¹ * (√Real.pi)⁻¹ * d * (t ^ (-1 / 2 : ℝ) * (1 - Real.exp (-(4 * t)⁻¹)) *
              ((4 * t / Real.pi) ^ (3 / 2 : ℝ) *
                ∫ z : E3, Real.exp (-2 * t * ‖x - z‖ ^ 2) * Real.exp (-2 * t * ‖y - z‖ ^ 2)))
            by ring, ← exp_neg_mul_norm_sub_sq_eq ht0 x y]
  have hint_t : IntegrableOn
      (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ) * (1 - Real.exp (-(4 * t)⁻¹)) * Real.exp (-t * ‖x - y‖ ^ 2))
      (Ioi 0) volume := by
    refine (integrableOn_rpow_neg_half_mul_exp (norm_pos_iff.mpr hxy_sub)).mono'
      ((((ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ne_of_gt ht)).mul
        (continuousOn_const.sub (ContinuousOn.rexp ((continuousOn_const.mul continuousOn_id).inv₀
          (fun t ht ↦ mul_ne_zero (by norm_num) (ne_of_gt ht))).neg))).mul
        (ContinuousOn.rexp (continuousOn_id.neg.mul continuousOn_const))).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht0 : 0 < t)
    have h1 : 0 ≤ 1 - Real.exp (-(4 * t)⁻¹) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) h1)
      (Real.exp_pos _).le)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show 1 - Real.exp (-(4 * t)⁻¹) ≤ 1 by linarith [Real.exp_pos (-(4 * t)⁻¹)])
      (Real.rpow_nonneg ht0.le _)) (Real.exp_pos _).le).trans_eq (by ring)
  have hlint : ∫⁻ tz : ℝ × E3, ENNReal.ofReal (|c| * gaussPair x y tz)
      ∂((volume.restrict (Ioi 0)).prod volume) =
      ENNReal.ofReal ((4 * Real.pi)⁻¹ * coulombKernel 1 (x - y) * |c|) := by
    rw [lintegral_prod _ (hmeas_p.const_mul |c|).ennreal_ofReal.aemeasurable]
    change (∫⁻ t in Ioi (0 : ℝ), ∫⁻ z : E3, _) = _
    rw [setLIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (by simpa [gaussPair, mul_assoc] using
            ((hz_int t ht).const_mul (gaussWeight t)).const_mul |c|)
          (Filter.Eventually.of_forall fun z ↦ mul_nonneg (abs_nonneg c) (hpair_nn ht z)),
          hz_val t ht |c|] : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ z : E3, ENNReal.ofReal (|c| * gaussPair x y
            (t, z)) = ENNReal.ofReal ((4 * Real.pi)⁻¹ * (√Real.pi)⁻¹ * |c| *
            (t ^ (-1 / 2 : ℝ) * (1 - Real.exp (-(4 * t)⁻¹)) * Real.exp (-t * ‖x - y‖ ^ 2)))),
      ← ofReal_integral_eq_lintegral_ofReal (hint_t.const_mul _)
        (ae_restrict_mem measurableSet_Ioi |>.mono fun t (ht0 : 0 < t) ↦
          mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _)
            (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))))
            (Real.exp_pos _).le)),
      integral_const_mul, coulombKernel_one_eq_gaussian_mixture hxy_sub]; congr 1; ring
  refine ⟨hlint, ?_⟩
  rw [integral_prod _ ⟨(hmeas_p.const_mul c).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm]
      have hae : ∀ᵐ tz : ℝ × E3 ∂((volume.restrict (Ioi 0)).prod volume), tz.1 ∈ Ioi (0 : ℝ) :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      rw [show ∫⁻ tz : ℝ × E3, ‖c * gaussPair x y tz‖ₑ ∂((volume.restrict (Ioi 0)).prod volume) =
          ∫⁻ tz : ℝ × E3, ENNReal.ofReal (|c| * gaussPair x y tz)
            ∂((volume.restrict (Ioi 0)).prod volume) from lintegral_congr_ae (hae.mono fun ⟨t, z⟩ ht
          ↦ by dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hpair_nn ht z)]),
        hlint]; exact ENNReal.ofReal_lt_top⟩]
  change (∫ t in Ioi (0 : ℝ), ∫ z : E3, _) = _
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hz_val t ht c, integral_const_mul,
    coulombKernel_one_eq_gaussian_mixture hxy_sub]; ring
private lemma coulombForm_self_nonneg {f : E3 → ℝ} (hf : MemLp f p87 volume) :
    0 ≤ coulombForm f f := by
  let μtz : Measure (ℝ × E3) := (volume.restrict (Ioi 0)).prod volume
  let μxy : Measure (E3 × E3) := volume.prod volume
  let F : (ℝ × E3) × (E3 × E3) → ℝ := fun q ↦ (f q.2.1 * f q.2.2) * gaussPair q.2.1 q.2.2 q.1
  have hF_meas : AEStronglyMeasurable F (μtz.prod μxy) :=
    ((hf.aestronglyMeasurable.comp_fst (ν := volume)).comp_snd (μ := μtz) |>.mul
      ((hf.aestronglyMeasurable.comp_snd (μ := volume)).comp_snd (μ := μtz))).mul
      ((measurable_gaussWeight.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable.mul
      (show Continuous fun q : (ℝ × E3) × (E3 × E3) ↦
        Real.exp (-2 * q.1.1 * ‖q.2.1 - q.1.2‖ ^ 2) *
          Real.exp (-2 * q.1.1 * ‖q.2.2 - q.1.2‖ ^ 2) by fun_prop).aestronglyMeasurable)
  have hae_ne : ∀ᵐ p : E3 × E3 ∂μxy, p.1 ≠ p.2 := by
    have hm : MeasurableSet {p : E3 × E3 | p.1 = p.2} := isClosed_diagonal.measurableSet
    rw [ae_iff]; simp only [not_not]; rw [Measure.prod_apply hm]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)).mpr ?_
    filter_upwards with x
    simp [show Prod.mk x ⁻¹' {p : E3 × E3 | p.1 = p.2} = {x} by ext y; simp [eq_comm]]
  have hae_t : ∀ᵐ tz : ℝ × E3 ∂μtz, tz.1 ∈ Ioi (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hF_int : Integrable F (μtz.prod μxy) := ⟨hF_meas, by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hF_meas.eNorm,
      lintegral_congr_ae (hae_ne.mono fun p hp ↦ (lintegral_congr_ae (hae_t.mono fun ⟨t, z⟩ ht ↦ by
        simp only [F, gaussPair]; rw [Real.eNorm_eq_ofReal_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (gaussWeight_nonneg ht)
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))])).trans
        (gaussKernel_eval hp (f p.1 * f p.2)).1)]
    have hlt := (integrable_prod_coulombKernel hf hf).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hlt
    rw [show ∫⁻ p : E3 × E3, ENNReal.ofReal
          ((4 * Real.pi)⁻¹ * coulombKernel 1 (p.1 - p.2) * |f p.1 * f p.2|) ∂μxy =
        ENNReal.ofReal (4 * Real.pi)⁻¹ *
          ∫⁻ p : E3 × E3, ‖coulombKernel 1 (p.1 - p.2) * (f p.1 * f p.2)‖ₑ ∂μxy by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun p ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity),
          abs_mul (coulombKernel 1 (p.1 - p.2)),
          abs_of_nonneg (coulombKernel_nonneg zero_le_one _)]; congr 1; ring]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt⟩
  rw [← (show ∫ q : (ℝ × E3) × (E3 × E3), F q ∂(μtz.prod μxy) = coulombForm f f by
      rw [integral_prod_symm _ hF_int, coulombForm_eq_prod hf hf, ← integral_const_mul]
      exact integral_congr_ae (hae_ne.mono fun p hp ↦
        (gaussKernel_eval hp (f p.1 * f p.2)).2.trans (mul_assoc _ _ _))),
    integral_prod _ hF_int]
  refine integral_nonneg_of_ae (hae_t.mono fun ⟨t, z⟩ ht ↦ ?_)
  change 0 ≤ ∫ p : E3 × E3, F ((t, z), p) ∂(volume.prod volume)
  let ψ : E3 → ℝ := fun a ↦ f a * Real.exp (-2 * t * ‖a - z‖ ^ 2)
  rw [show (fun p : E3 × E3 ↦ F ((t, z), p)) = fun p : E3 × E3 ↦
      gaussWeight t * (ψ p.1 * ψ p.2) by ext p; simp only [F, gaussPair, ψ]; ring,
    integral_const_mul,
    integral_prod_mul (μ := (volume : Measure E3)) (ν := (volume : Measure E3)) ψ ψ]
  exact mul_nonneg (gaussWeight_nonneg ht) (mul_self_nonneg _)

private lemma coulombForm_sq_le {f g : E3 → ℝ} (hf : MemLp f p87 volume)
    (hg : MemLp g p87 volume) : (coulombForm f g) ^ 2 ≤ coulombForm f f * coulombForm g g := by
  have hquad : ∀ s : ℝ, 0 ≤ coulombForm f f + 2 * s * coulombForm f g + s ^ 2 * coulombForm g g :=
    fun s ↦ by
      have hOp : ∀ x : E3, coulombOp (fun y ↦ f y + s * g y) x =
          coulombOp f x + s * coulombOp g x := fun x ↦ by
        simp only [coulombOp]; rw [show (fun y : E3 ↦ coulombKernel 1 (x - y) * (f y + s * g y)) =
          fun y : E3 ↦ coulombKernel 1 (x - y) * f y + s * (coulombKernel 1 (x - y) * g y) by
          ext y; ring, integral_add (integrable_coulombKernel_mul hf x)
            ((integrable_coulombKernel_mul hg x).const_mul s), integral_const_mul]; ring
      have hff := integrable_mul_coulombOp hf hf; have hfg := integrable_mul_coulombOp hf hg
      have hgf := integrable_mul_coulombOp hg hf; have hgg := integrable_mul_coulombOp hg hg
      have hA := integral_add (hff.add (hfg.const_mul s))
        ((hgf.const_mul s).add (hgg.const_mul (s ^ 2)))
      have hB := integral_add hff (hfg.const_mul s)
      have hC := integral_add (hgf.const_mul s) (hgg.const_mul (s ^ 2))
      simp only [Pi.add_apply] at hA hB hC
      rw [← (show coulombForm (fun x ↦ f x + s * g x) (fun x ↦ f x + s * g x) =
          coulombForm f f + 2 * s * coulombForm f g + s ^ 2 * coulombForm g g by
        rw [show coulombForm (fun x ↦ f x + s * g x) (fun x ↦ f x + s * g x) =
            ∫ x : E3, ((f x * coulombOp f x + s * (f x * coulombOp g x)) +
              (s * (g x * coulombOp f x) + s ^ 2 * (g x * coulombOp g x))) by
          simp only [coulombForm, hOp]; congr 1; ext x; ring,
          hA, hB, hC, integral_const_mul, integral_const_mul, integral_const_mul]
        change coulombForm f f + s * coulombForm f g +
          (s * coulombForm g f + s ^ 2 * coulombForm g g) = _
        rw [coulombForm_comm hg hf]; ring)]
      exact coulombForm_self_nonneg (hf.add (hg.const_mul s))
  by_cases hgg : coulombForm g g = 0
  · have hzero : coulombForm f g = 0 := by
      by_contra hne; have h := hquad (-(coulombForm f f + 1) / (2 * coulombForm f g))
      rw [hgg, mul_zero, add_zero] at h
      have : 2 * (-(coulombForm f f + 1) / (2 * coulombForm f g)) * coulombForm f g =
          -(coulombForm f f + 1) := by field_simp [hne]
      linarith
    rw [hzero, hgg]; norm_num
  · have hgg_pos : 0 < coulombForm g g := lt_of_le_of_ne (coulombForm_self_nonneg hg) (Ne.symm hgg)
    have hmul := mul_nonneg hgg_pos.le (hquad (-coulombForm f g / coulombForm g g))
    have : coulombForm g g * (coulombForm f f +
        2 * (-coulombForm f g / coulombForm g g) * coulombForm f g +
        (-coulombForm f g / coulombForm g g) ^ 2 * coulombForm g g) =
        coulombForm f f * coulombForm g g - (coulombForm f g) ^ 2 := by
      field_simp [hgg_pos.ne']; ring
    linarith

end GaussianMixture

/-! ### Part 3: Spherical-Shell Radial Decay and Strong $L^8$ Compactness -/

section DecayAndCompactness

private lemma radial_holder_decay {u : E3 → ℝ} {L K : ℝ} (hL : 0 < L) (hK : 0 < K)
    (hu_nn : ∀ x, 0 ≤ u x) (hu_rad : ∀ x y : E3, ‖x‖ = ‖y‖ → u x = u y)
    (hu_hol : ∀ x y : E3, |u x - u y| ≤ L * √‖x - y‖)
    (hu_int : Integrable (fun x : E3 ↦ (u x) ^ (8 : ℝ)) volume)
    (hu_le : ∫ x : E3, (u x) ^ (8 : ℝ) ≤ K) {x : E3} (hx : 1 ≤ ‖x‖) :
    u x ≤ max ((2 ^ 10 * L ^ 2 * K / (8 * Real.pi)) ^ (1 / 10 : ℝ))
              ((2 ^ 9 * K / (8 * Real.pi)) ^ (1 / 8 : ℝ)) * ‖x‖ ^ (-1 / 5 : ℝ) := by
  set m : ℝ := u x; set R : ℝ := ‖x‖
  have hm_nn : 0 ≤ m := hu_nn x; have hR_pos : 0 < R := zero_lt_one.trans_le hx
  rcases eq_or_lt_of_le hm_nn with hm0 | hm
  · rw [← hm0]; exact mul_nonneg (le_max_of_le_left (by positivity)) (Real.rpow_nonneg hR_pos.le _)
  set r : ℝ := min (1 / 2) ((m / (2 * L)) ^ 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (sq_pos_of_pos (div_pos hm (by positivity)))
  have hr_half : r ≤ 1 / 2 := min_le_left _ _; have hr_m : r ≤ (m / (2 * L)) ^ 2 := min_le_right _ _
  let A : Set E3 := ball 0 (R + r) \ closedBall 0 (R - r)
  have hvol_A : 8 * Real.pi * R ^ 2 * r ≤ (volume A).toReal := by
    have hRr : 0 ≤ R - r := by linarith
    have hdiff := measure_sdiff (μ := (volume : Measure E3)) (closedBall_subset_ball (by linarith) :
      closedBall (0 : E3) (R - r) ⊆ ball 0 (R + r)) measurableSet_closedBall.nullMeasurableSet
      measure_closedBall_lt_top.ne
    change 8 * Real.pi * R ^ 2 * r ≤ (volume (ball (0 : E3) (R + r) \ closedBall 0 (R - r))).toReal
    rw [hdiff, EuclideanSpace.volume_ball_fin_three, EuclideanSpace.volume_closedBall_fin_three,
      ← ENNReal.ofReal_pow (by linarith : 0 ≤ R + r), ← ENNReal.ofReal_pow hRr,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (pow_nonneg hRr 3),
      ← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg hRr 3) (by positivity)),
      show (R + r) ^ 3 * (Real.pi * 4 / 3) - (R - r) ^ 3 * (Real.pi * 4 / 3) =
        8 * Real.pi * R ^ 2 * r + 8 / 3 * Real.pi * r ^ 3 by ring,
      ENNReal.toReal_ofReal (by positivity)]
    linarith [show (0 : ℝ) ≤ 8 / 3 * Real.pi * r ^ 3 by positivity]
  have hA_lb : ∀ z ∈ A, m / 2 ≤ u z := fun z hz ↦ by
    have hz1 : ‖z‖ < R + r := by simpa [mem_ball, dist_zero_right] using hz.1
    have hz2 : R - r < ‖z‖ := by
      have h := hz.2; simp only [mem_closedBall, dist_zero_right, not_le] at h; exact h
    have hz_pos : 0 < ‖z‖ := by linarith
    let z' : E3 := (R / ‖z‖) • z
    have hz'_norm : ‖z'‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hz_pos.ne']
    have hdist : ‖z - z'‖ ≤ r := by
      rw [show z - z' = (1 - R / ‖z‖) • z by simp only [z', sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs, show |1 - R / ‖z‖| * ‖z‖ = |‖z‖ - R| by
          rw [show |1 - R / ‖z‖| * ‖z‖ = |1 - R / ‖z‖| * |‖z‖| by rw [abs_of_pos hz_pos],
            ← abs_mul, sub_mul, one_mul, div_mul_cancel₀ _ hz_pos.ne'], abs_le]
      constructor <;> linarith
    have hhol : |u z - m| ≤ m / 2 :=
      calc |u z - m| = |u z - u z'| := by rw [hu_rad z' x hz'_norm]
        _ ≤ L * √‖z - z'‖ := hu_hol z z'
        _ ≤ L * √((m / (2 * L)) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdist.trans hr_m)) hL.le
        _ = m / 2 := by rw [Real.sqrt_sq (by positivity)]; field_simp [hL.ne']
    linarith [(abs_le.mp hhol).1]
  have hint_lb : (m / 2) ^ (8 : ℝ) * (8 * Real.pi * R ^ 2 * r) ≤ K :=
    calc (m / 2) ^ (8 : ℝ) * (8 * Real.pi * R ^ 2 * r)
        ≤ (m / 2) ^ (8 : ℝ) * (volume A).toReal :=
          mul_le_mul_of_nonneg_left hvol_A (Real.rpow_nonneg (by positivity) _)
      _ = ∫ _z in A, (m / 2) ^ (8 : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
      _ ≤ ∫ z in A, (u z) ^ (8 : ℝ) := setIntegral_mono_on
          (integrableOn_const ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne)
          hu_int.integrableOn (measurableSet_ball.diff measurableSet_closedBall)
          fun z hz ↦ Real.rpow_le_rpow (by positivity) (hA_lb z hz) (by norm_num)
      _ ≤ ∫ z : E3, (u z) ^ (8 : ℝ) := setIntegral_le_integral hu_int
          (Filter.Eventually.of_forall fun z ↦ Real.rpow_nonneg (hu_nn z) _)
      _ ≤ K := hu_le
  have hR_neg2 : R ^ (-2 : ℝ) = (R ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR_pos.le, Real.rpow_natCast]
  have hpow : ∀ {p C : ℝ}, 0 < p → 0 ≤ C → m ^ p ≤ C * R ^ (-2 : ℝ) →
      m ≤ C ^ (1 / p) * R ^ (-2 / p) := fun {p C} hp hC hle ↦
    calc m = (m ^ p) ^ (1 / p) := by rw [← Real.rpow_mul hm.le, mul_one_div_cancel hp.ne',
            Real.rpow_one]
      _ ≤ (C * R ^ (-2 : ℝ)) ^ (1 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hm.le _) hle (by positivity)
      _ = C ^ (1 / p) * R ^ (-2 / p) := by
            rw [Real.mul_rpow hC (Real.rpow_nonneg hR_pos.le _), ← Real.rpow_mul hR_pos.le,
              mul_one_div]
  rcases le_total ((m / (2 * L)) ^ 2) (1 / 2) with hbr | hbr
  · rw [show r = (m / (2 * L)) ^ 2 from min_eq_right hbr,
      show (m / 2) ^ (8 : ℝ) * (8 * Real.pi * R ^ 2 * (m / (2 * L)) ^ 2) =
        m ^ (10 : ℝ) * (8 * Real.pi * R ^ 2) / (2 ^ 10 * L ^ 2) by
        simp_rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
      div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 10 * L ^ 2)] at hint_lb
    refine ((hpow (C := 2 ^ 10 * L ^ 2 * K / (8 * Real.pi)) (by norm_num : (0 : ℝ) < 10)
      (by positivity) (((le_div_iff₀ (by positivity : (0 : ℝ) < 8 * Real.pi * R ^ 2)).mpr
        hint_lb).trans_eq (by rw [hR_neg2]; field_simp [Real.pi_ne_zero, hR_pos.ne']))).trans_eq
      (by norm_num)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hR_pos.le _))
  · rw [show r = 1 / 2 from min_eq_left hbr,
      show (m / 2) ^ (8 : ℝ) * (8 * Real.pi * R ^ 2 * (1 / 2)) =
        m ^ (8 : ℝ) * (8 * Real.pi * R ^ 2) / 2 ^ 9 by
        simp_rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
      div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 9)] at hint_lb
    refine ((hpow (C := 2 ^ 9 * K / (8 * Real.pi)) (by norm_num : (0 : ℝ) < 8) (by positivity)
      (((le_div_iff₀ (by positivity : (0 : ℝ) < 8 * Real.pi * R ^ 2)).mpr hint_lb).trans_eq
        (by rw [hR_neg2]; field_simp [Real.pi_ne_zero, hR_pos.ne']))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
        (by positivity))).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hR_pos.le _))
private lemma exists_subseq_tendsto_of_bdd {F : ℕ → ℕ → ℝ} {M : ℝ} (hM : ∀ n j, |F n j| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j : ℕ, ∃ l : ℝ, Tendsto (fun k ↦ F (φ k) j) atTop (𝓝 l) := by
  choose σ_of hσ_mono hl_ex using fun p : ℕ × {ψ : ℕ → ℕ // StrictMono ψ} ↦
    let ⟨l, _, σ, hσ, hl⟩ := isCompact_Icc.tendsto_subseq (fun n ↦ abs_le.mp (hM (p.2.1 n) p.1))
    (⟨σ, hσ, l, hl⟩ : ∃ σ, StrictMono σ ∧ ∃ l, Tendsto (fun k ↦ F (p.2.1 (σ k)) p.1) atTop (𝓝 l))
  let tower : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun j t ↦ ⟨t.1 ∘ σ_of (j, t), t.2.comp (hσ_mono (j, t))⟩
  have hsub : ∀ j d : ℕ, ∃ τ : ℕ → ℕ, StrictMono τ ∧ (tower (j + d)).1 = (tower j).1 ∘ τ := by
    intro j d; induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨τ, hτ, hτ_eq⟩ := ih
      exact ⟨τ ∘ σ_of (j + d, tower (j + d)), hτ.comp (hσ_mono _), by
        change (tower (j + d)).1 ∘ σ_of (j + d, tower (j + d)) = _; rw [hτ_eq]; rfl⟩
  let φ : ℕ → ℕ := fun k ↦ (tower k).1 k
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ (tower k).2
    (lt_of_lt_of_le (Nat.lt_succ_self k) ((hσ_mono (k, tower k)).id_le (k + 1))), fun j ↦ ?_⟩
  obtain ⟨l, hl⟩ := hl_ex (j, tower j); refine ⟨l, ?_⟩
  rw [Metric.tendsto_atTop] at hl ⊢; intro ε hε; obtain ⟨N, hN⟩ := hl ε hε
  refine ⟨max N (j + 1), fun k hk ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ((le_max_right N (j + 1)).trans hk)
  obtain ⟨τ, hτ, hτ_eq⟩ := hsub (j + 1) d
  rw [show φ (j + 1 + d) = (tower (j + 1)).1 (τ (j + 1 + d)) by
    simp only [φ, hτ_eq, Function.comp_apply]]
  exact hN (τ (j + 1 + d)) (((le_max_left N (j + 1)).trans hk).trans (hτ.id_le _))
private lemma lintegral_rpow_le_of_tendsto {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞} {v : ℕ → E3 → ℝ}
    {u : E3 → ℝ} (hv_meas : ∀ k, AEStronglyMeasurable (v k) volume) (hv_nn : ∀ k x, 0 ≤ v k x)
    (hu_nn : ∀ x, 0 ≤ u x) (htend : ∀ x, Tendsto (fun k ↦ v k x) atTop (𝓝 (u x)))
    (hle : ∀ k, eLpNorm (v k) (ENNReal.ofReal p) volume ≤ C) : ∫⁻ x : E3, ‖u x‖ₑ ^ p ≤ C ^ p := by
  simp_rw [show ∀ x : E3, ‖u x‖ₑ ^ p = liminf (fun k ↦ ‖v k x‖ₑ ^ p) atTop from fun x ↦
    (show Tendsto (fun k ↦ ‖v k x‖ₑ ^ p) atTop (𝓝 (‖u x‖ₑ ^ p)) by
      simpa only [Function.comp_def, ← Real.eNorm_eq_ofReal (hv_nn _ _),
        ← Real.eNorm_eq_ofReal (hu_nn _)] using ((ENNReal.continuous_rpow_const (y := p)).tendsto _
        ).comp ((ENNReal.continuous_ofReal.tendsto _).comp (htend x))).liminf_eq.symm]
  exact (lintegral_liminf_le' fun k ↦ (hv_meas k).eNorm.pow_const p).trans
    (liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun k ↦
      lintegral_enorm_rpow_le hp (hv_meas k) (hle k)))
private lemma exists_subseq_tendsto_eLpNorm_eight {f : ℕ → E3 → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) volume) (hf_nn : ∀ n x, 0 ≤ f n x)
    (hf_rad : ∀ n x y, ‖x‖ = ‖y‖ → f n x = f n y) (hf_norm : ∀ n, eLpNorm (f n) p87 volume ≤ 1) :
    ∃ (φ : ℕ → ℕ) (u : E3 → ℝ), StrictMono φ ∧ Continuous u ∧ (∀ x, 0 ≤ u x) ∧
      (∀ x y, ‖x‖ = ‖y‖ → u x = u y) ∧ MemLp u p8 volume ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ coulombOp (f (φ k)) x - u x) p8 volume) atTop (𝓝 0) := by
  classical
  obtain ⟨C8, hC8_ne, hC8⟩ := exists_coulombOp_eLpNorm_bound (s := 8) (by norm_num)
  obtain ⟨C7, hC7_ne, hC7⟩ := exists_coulombOp_eLpNorm_bound (s := 7) (by norm_num)
  obtain ⟨L, hL, hL_hol⟩ := exists_coulombOp_holder_bound
  have hf_mem : ∀ n, MemLp (f n) p87 volume := fun n ↦ (hf_norm n).trans_lt (by norm_num)
  have hf_toReal : ∀ n, (eLpNorm (f n) p87 volume).toReal ≤ 1 := fun n ↦
    (ENNReal.toReal_mono (by norm_num) (hf_norm n)).trans_eq ENNReal.toReal_one
  let v : ℕ → E3 → ℝ := fun n ↦ coulombOp (f n)
  have hv_nn : ∀ n x, 0 ≤ v n x := fun n x ↦ coulombOp_nonneg (hf_nn n) x
  have hv_rad : ∀ n x y, ‖x‖ = ‖y‖ → v n x = v n y := fun n _ _ h ↦ coulombOp_radial (hf_rad n) h
  have hv_bdd : ∀ n x, |v n x| ≤ Cinf := fun n x ↦ (abs_coulombOp_le (hf_mem n) x).trans
    (mul_le_of_le_one_right (by unfold Cinf; positivity) (hf_toReal n))
  have hv_hol : ∀ n x y, |v n x - v n y| ≤ L * √‖x - y‖ := fun n x y ↦
    (hL_hol (f n) (hf_mem n) x y).trans
      (mul_le_of_le_one_right (mul_nonneg hL.le (Real.sqrt_nonneg _)) (hf_toReal n))
  have hv_8 : ∀ n, eLpNorm (v n) p8 volume ≤ C8 := fun n ↦
    (hC8 (f n) (hf_meas n)).trans (by simpa using mul_le_mul_right (hf_norm n) C8)
  have hv_7 : ∀ n, eLpNorm (v n) p7 volume ≤ C7 := fun n ↦
    (hC7 (f n) (hf_meas n)).trans (by simpa using mul_le_mul_right (hf_norm n) C7)
  set K8 : ℝ := C8.toReal ^ (8 : ℝ) + 1; have hK8 : 0 < K8 := by positivity
  set Cdec : ℝ := max ((2 ^ 10 * L ^ 2 * K8 / (8 * Real.pi)) ^ (1 / 10 : ℝ))
                      ((2 ^ 9 * K8 / (8 * Real.pi)) ^ (1 / 8 : ℝ))
  have hCdec_nn : 0 ≤ Cdec := le_max_of_le_left (by positivity)
  have hv_dec : ∀ n x, 1 ≤ ‖x‖ → v n x ≤ Cdec * ‖x‖ ^ (-1 / 5 : ℝ) := fun n x hx ↦ by
    have h8 := integrable_and_integral_rpow_of_memLp (by norm_num : (0 : ℝ) < 8)
      (memLp_coulombOp_of_ge (by norm_num) (hf_mem n)) (hv_nn n)
    exact radial_holder_decay hL hK8 (hv_nn n) (hv_rad n) (hv_hol n) h8.1 (by
      rw [h8.2]; linarith [Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_mono hC8_ne (hv_8 n)) (by norm_num : (0 : ℝ) ≤ 8)]) hx
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq E3
  obtain ⟨φ, hφ_mono, hφ_conv⟩ :=
    exists_subseq_tendsto_of_bdd (F := fun n j ↦ v n (d j)) (fun n j ↦ hv_bdd n (d j))
  have hrad_hol : ∀ {ε : ℝ} (_ : 0 < ε) {x y : E3}, ‖x - y‖ < (ε / (3 * L)) ^ 2 →
      L * √‖x - y‖ < ε / 3 := fun {ε} hε {x y} h1 ↦
    (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (norm_nonneg _) h1) hL).trans_eq
      (by rw [Real.sqrt_sq (by positivity)]; field_simp [hL.ne'])
  have hcauchy : ∀ x : E3, CauchySeq (fun k ↦ v (φ k) x) := fun x ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨y, hy, ⟨j, rfl⟩⟩ := hd_dense.inter_open_nonempty (ball x ((ε / (3 * L)) ^ 2))
      isOpen_ball ⟨x, Metric.mem_ball_self (by positivity)⟩
    have hdist := hrad_hol hε (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy)
    obtain ⟨l, hl⟩ := hφ_conv j
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun k hk m hm ↦ ?_⟩; have hkm := hN k hk m hm; rw [Real.dist_eq] at hkm ⊢
    have h1 := hv_hol (φ k) x (d j); have h2 := hv_hol (φ m) (d j) x; rw [norm_sub_rev] at h2
    linarith [abs_sub_le (v (φ k) x) (v (φ m) (d j)) (v (φ m) x),
      abs_sub_le (v (φ k) x) (v (φ k) (d j)) (v (φ m) (d j))]
  choose u hu_tendsto using fun x ↦ cauchySeq_tendsto_of_complete (hcauchy x)
  have hu_nn : ∀ x, 0 ≤ u x := fun x ↦ ge_of_tendsto' (hu_tendsto x) fun k ↦ hv_nn (φ k) x
  have hu_rad : ∀ x y, ‖x‖ = ‖y‖ → u x = u y := fun x y hxy ↦
    tendsto_nhds_unique (hu_tendsto x) (by simpa only [hv_rad (φ _) x y hxy] using hu_tendsto y)
  have hu_hol : ∀ x y, |u x - u y| ≤ L * √‖x - y‖ := fun x y ↦
    le_of_tendsto' ((hu_tendsto x).sub (hu_tendsto y) |>.abs) fun k ↦ hv_hol (φ k) x y
  have hu_cont : Continuous u := continuous_of_half_holder hL hu_hol
  have hu_dec : ∀ x, 1 ≤ ‖x‖ → u x ≤ Cdec * ‖x‖ ^ (-1 / 5 : ℝ) := fun x hx ↦
    le_of_tendsto' (hu_tendsto x) fun k ↦ hv_dec (φ k) x hx
  have hv_m : ∀ k, AEStronglyMeasurable (v (φ k)) volume := fun k ↦
    aestronglyMeasurable_coulombOp (hf_meas (φ k))
  have hu_le8 := lintegral_rpow_le_of_tendsto (by norm_num : (0 : ℝ) < 8) hv_m
    (fun k ↦ hv_nn (φ k)) hu_nn hu_tendsto (fun k ↦ hv_8 (φ k))
  have hu_mem8 : MemLp u p8 volume := by
    change eLpNorm u p8 volume < ∞
    rw [eLpNorm_eq_lintegral_rpow (by norm_num) hu_cont.aestronglyMeasurable]
    exact ((ENNReal.rpow_le_rpow hu_le8 (by norm_num)).trans_eq (by
      rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (by norm_num), ENNReal.rpow_one])).trans_lt
      hC8_ne.lt_top
  have hu_le7 := lintegral_rpow_le_of_tendsto (by norm_num : (0 : ℝ) < 7) hv_m
    (fun k ↦ hv_nn (φ k)) hu_nn hu_tendsto (fun k ↦ hv_7 (φ k))
  have hunif : ∀ R : ℝ, 0 < R → ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x ∈ closedBall (0 : E3) R,
      |v (φ k) x - u x| < ε := fun R _ ε hε ↦ by
    obtain ⟨s, _, hs_fin, hs_cov⟩ := (isCompact_closedBall (0 : E3) R).elim_finite_subcover_image
      (fun y _ ↦ isOpen_ball)
      (fun x hx ↦ mem_biUnion hx (Metric.mem_ball_self (by positivity : 0 < (ε / (3 * L)) ^ 2)))
    choose Ny hNy using fun y (_ : y ∈ s) ↦
      Metric.tendsto_atTop.mp (hu_tendsto y) (ε / 3) (by positivity)
    let N : ℕ := hs_fin.toFinset.sup fun y ↦ if h : y ∈ s then Ny y h else 0
    refine ⟨N, fun k hk x hx ↦ ?_⟩; obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp (hs_cov hx)
    have hky : |v (φ k) y - u y| < ε / 3 := by
      simpa [Real.dist_eq] using hNy y hys k ((show Ny y hys ≤ N by
        simpa [hys] using Finset.le_sup (f := fun z ↦ if h : z ∈ s then Ny z h else 0)
          (hs_fin.mem_toFinset.mpr hys)).trans hk)
    have hxy_hol := hrad_hol hε (by simpa [Metric.mem_ball, dist_eq_norm] using hxy)
    have h1 := hv_hol (φ k) x y; have h2 := hu_hol y x; rw [norm_sub_rev] at h2
    linarith [abs_sub_le (v (φ k) x) (u y) (u x), abs_sub_le (v (φ k) x) (v (φ k) y) (u y)]
  refine ⟨φ, u, hφ_mono, hu_cont, hu_nn, hu_rad, hu_mem8, ?_⟩
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    rcases eq_or_ne ε ∞ with rfl | hfin
    · exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hfin, by rw [ENNReal.ofReal_toReal hfin]⟩
  set Ctail : ℝ := 2 ^ 8 * (Cdec + 1) * (2 * C7.toReal ^ (7 : ℝ) + 1)
  have hCtail_pos : 0 < Ctail := by positivity
  set R : ℝ := max 1 ((2 * Ctail / δ ^ 8) ^ (5 : ℝ))
  have hR1 : 1 ≤ R := le_max_left _ _; have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have htail_small : Ctail * R ^ (-1 / 5 : ℝ) ≤ δ ^ 8 / 2 :=
    (mul_le_mul_of_nonneg_left (by
      rw [show (-1 / 5 : ℝ) = -(1 / 5 : ℝ) by norm_num, Real.rpow_neg hR_pos.le]
      exact inv_anti₀ (by positivity) ((show 2 * Ctail / δ ^ 8 =
        ((2 * Ctail / δ ^ 8) ^ (5 : ℝ)) ^ (1 / 5 : ℝ) by
        rw [← Real.rpow_mul (by positivity)]; norm_num).trans_le
        (Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by norm_num))) :
      R ^ (-1 / 5 : ℝ) ≤ (2 * Ctail / δ ^ 8)⁻¹) hCtail_pos.le).trans_eq
      (by field_simp [hCtail_pos.ne', hδ_pos.ne'])
  set volR : ℝ := (volume (closedBall (0 : E3) R)).toReal + 1
  have hvolR_pos : 0 < volR := by positivity
  set dR : ℝ := δ ^ 8 / (2 * volR); set ctail : ℝ := 2 ^ 8 * (Cdec + 1) * R ^ (-1 / 5 : ℝ)
  obtain ⟨N, hN⟩ := hunif R hR_pos (dR ^ (1 / 8 : ℝ)) (by positivity)
  rw [Filter.eventually_atTop]; refine ⟨N, fun k hk ↦ ?_⟩
  change eLpNorm (fun x ↦ v (φ k) x - u x) p8 volume ≤ ε
  rw [eLpNorm_eq_lintegral_rpow (by norm_num) (show AEStronglyMeasurable
    (fun x : E3 ↦ v (φ k) x - u x) volume from (hv_m k).sub hu_cont.aestronglyMeasurable)]
  refine le_trans ?_ hδ_le
  have hball_le : ∫⁻ x in closedBall (0 : E3) R, ‖v (φ k) x - u x‖ₑ ^ (8 : ℝ) ≤
      ENNReal.ofReal (δ ^ 8 / 2) :=
    calc ∫⁻ x in closedBall (0 : E3) R, ‖v (φ k) x - u x‖ₑ ^ (8 : ℝ)
        ≤ ∫⁻ _x in closedBall (0 : E3) R, ENNReal.ofReal dR :=
          setLIntegral_mono_ae measurable_const.aemeasurable (Filter.Eventually.of_forall
            fun x hx ↦ by
              rw [Real.eNorm_eq_ofReal_abs,
                ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 8)]
              exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (abs_nonneg _)
                (hN k hk x hx).le (by norm_num)).trans_eq (by
                  rw [← Real.rpow_mul (by positivity)]; norm_num)))
      _ = ENNReal.ofReal dR * volume (closedBall (0 : E3) R) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal dR * ENNReal.ofReal volR := by
          gcongr; rw [← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
          exact ENNReal.ofReal_le_ofReal (by simp only [volR]; linarith)
      _ = ENNReal.ofReal (δ ^ 8 / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; simp only [dR]
          field_simp [hvolR_pos.ne']
  have htail_le : ∫⁻ x in (closedBall (0 : E3) R)ᶜ, ‖v (φ k) x - u x‖ₑ ^ (8 : ℝ) ≤
      ENNReal.ofReal (δ ^ 8 / 2) := by
    have hpt_tail : ∀ x ∈ (closedBall (0 : E3) R)ᶜ, ‖v (φ k) x - u x‖ₑ ^ (8 : ℝ) ≤
        ENNReal.ofReal ctail * (‖v (φ k) x‖ₑ ^ (7 : ℝ) + ‖u x‖ₑ ^ (7 : ℝ)) := fun x hx ↦ by
      have hxR : R < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx
      have h1 := (hv_dec (φ k) x (hR1.trans hxR.le)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hR_pos hxR.le (by norm_num)) hCdec_nn)
      have h2 := (hu_dec x (hR1.trans hxR.le)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hR_pos hxR.le (by norm_num)) hCdec_nn)
      have habs : |v (φ k) x - u x| ≤ 2 * max (v (φ k) x) (u x) := abs_le.mpr
        ⟨by linarith [hv_nn (φ k) x, hu_nn x, le_max_left (v (φ k) x) (u x),
            le_max_right (v (φ k) x) (u x)],
         by linarith [hv_nn (φ k) x, hu_nn x, le_max_left (v (φ k) x) (u x),
            le_max_right (v (φ k) x) (u x)]⟩
      have hmax_le : max (v (φ k) x) (u x) ≤ (Cdec + 1) * R ^ (-1 / 5 : ℝ) :=
        max_le (h1.trans (by nlinarith [Real.rpow_nonneg hR_pos.le (-1 / 5 : ℝ)]))
          (h2.trans (by nlinarith [Real.rpow_nonneg hR_pos.le (-1 / 5 : ℝ)]))
      have hmax_nn : 0 ≤ max (v (φ k) x) (u x) := le_max_of_le_left (hv_nn _ _)
      have h8_le : |v (φ k) x - u x| ^ (8 : ℝ) ≤
          ctail * ((v (φ k) x) ^ (7 : ℝ) + (u x) ^ (7 : ℝ)) :=
        calc |v (φ k) x - u x| ^ (8 : ℝ) ≤ (2 * max (v (φ k) x) (u x)) ^ (8 : ℝ) :=
              Real.rpow_le_rpow (abs_nonneg _) habs (by norm_num)
          _ = 2 ^ 8 * (max (v (φ k) x) (u x) * (max (v (φ k) x) (u x)) ^ (7 : ℝ)) := by
              rw [Real.mul_rpow (by norm_num) hmax_nn, show (2 : ℝ) ^ (8 : ℝ) = 2 ^ 8 by norm_cast,
                show (8 : ℝ) = 1 + 7 by norm_num, Real.rpow_add' hmax_nn (by norm_num),
                Real.rpow_one]
          _ ≤ 2 ^ 8 * (((Cdec + 1) * R ^ (-1 / 5 : ℝ)) *
                ((v (φ k) x) ^ (7 : ℝ) + (u x) ^ (7 : ℝ))) := by
              gcongr; rcases le_total (v (φ k) x) (u x) with hle | hle
              · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (hv_nn (φ k) x) (7 : ℝ)]
              · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (hu_nn x) (7 : ℝ)]
          _ = _ := by simp only [ctail]; ring
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal (hv_nn _ _),
        Real.eNorm_eq_ofReal (hu_nn _),
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 8),
        ENNReal.ofReal_rpow_of_nonneg (hv_nn _ _) (by norm_num : (0 : ℝ) ≤ 7),
        ENNReal.ofReal_rpow_of_nonneg (hu_nn _) (by norm_num : (0 : ℝ) ≤ 7),
        ← ENNReal.ofReal_add (Real.rpow_nonneg (hv_nn _ _) _) (Real.rpow_nonneg (hu_nn _) _),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h8_le
    calc ∫⁻ x in (closedBall (0 : E3) R)ᶜ, ‖v (φ k) x - u x‖ₑ ^ (8 : ℝ)
        ≤ ∫⁻ x : E3, ENNReal.ofReal ctail * (‖v (φ k) x‖ₑ ^ (7 : ℝ) + ‖u x‖ₑ ^ (7 : ℝ)) :=
          (setLIntegral_mono_ae ((((hv_m k).eNorm.pow_const 7).add
            (hu_cont.aestronglyMeasurable.eNorm.pow_const 7)).const_mul _).restrict
            (Filter.Eventually.of_forall hpt_tail)).trans (setLIntegral_le_lintegral _ _)
      _ = ENNReal.ofReal ctail *
            ((∫⁻ x : E3, ‖v (φ k) x‖ₑ ^ (7 : ℝ)) + ∫⁻ x : E3, ‖u x‖ₑ ^ (7 : ℝ)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left' ((hv_m k).eNorm.pow_const 7)]
      _ ≤ ENNReal.ofReal ctail * (C7 ^ (7 : ℝ) + C7 ^ (7 : ℝ)) := by
          gcongr; exact lintegral_enorm_rpow_le (by norm_num) (hv_m k) (hv_7 (φ k))
      _ ≤ ENNReal.ofReal (Ctail * R ^ (-1 / 5 : ℝ)) := by
          have hfin7 : C7 ^ (7 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC7_ne
          rw [← ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hfin7, hfin7⟩),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [ENNReal.toReal_add hfin7 hfin7, ← ENNReal.toReal_rpow]
          exact (mul_le_mul_of_nonneg_left (by linarith :
            C7.toReal ^ (7 : ℝ) + C7.toReal ^ (7 : ℝ) ≤ 2 * C7.toReal ^ (7 : ℝ) + 1)
            (by positivity : 0 ≤ ctail)).trans_eq (by simp only [ctail, Ctail]; ring)
      _ ≤ ENNReal.ofReal (δ ^ 8 / 2) := ENNReal.ofReal_le_ofReal htail_small
  rw [← lintegral_add_compl _ measurableSet_closedBall]
  exact (ENNReal.rpow_le_rpow (add_le_add hball_le htail_le) (by norm_num)).trans_eq (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ← Real.rpow_natCast δ 8,
      ← ENNReal.ofReal_rpow_of_nonneg hδ_pos.le (by norm_num : (0 : ℝ) ≤ (8 : ℕ)),
      ← ENNReal.rpow_mul, show ((8 : ℕ) : ℝ) * (8 : ℝ)⁻¹ = 1 by norm_num, ENNReal.rpow_one])

end DecayAndCompactness

/-! ### Part 4: Maximizer Attainment, Young Equality, and Fixed-Point Rescaling -/

section MaximizerAndExistence

private def Adm : Set (E3 → ℝ) :=
  {f : E3 → ℝ | AEStronglyMeasurable f volume ∧ (∀ x, 0 ≤ f x) ∧
    (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧ eLpNorm f p87 volume ≤ 1}

private lemma memLp_of_mem_Adm {f : E3 → ℝ} (hf : f ∈ Adm) : MemLp f p87 volume :=
  hf.2.2.2.trans_lt (by norm_num)

private lemma rpow_seven_div_mem_Adm {u : E3 → ℝ} {N : ℝ} (hN : 0 < N)
    (hu_meas : AEStronglyMeasurable u volume) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_rad : ∀ x y, ‖x‖ = ‖y‖ → u x = u y) (hu_mem : MemLp u p8 volume)
    (hu_norm : (eLpNorm u p8 volume).toReal = N) :
    let g : E3 → ℝ := fun x ↦ (u x) ^ (7 : ℝ) / N ^ (7 : ℝ)
    g ∈ Adm ∧ eLpNorm g p87 volume = 1 ∧ ∫ x : E3, g x * u x = N := by
  intro g
  have hg_meas : AEStronglyMeasurable g volume :=
    ((hu_meas.aemeasurable.pow_const (7 : ℝ)).div_const _).aestronglyMeasurable
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ div_nonneg (Real.rpow_nonneg (hu_nn x) _) (by positivity)
  have hlint_u8 : ∫⁻ x : E3, ‖u x‖ₑ ^ (8 : ℝ) = ENNReal.ofReal (N ^ (8 : ℝ)) := by
    have h1 := congrArg (fun a : ℝ≥0∞ ↦ a ^ (8 : ℝ)) (show eLpNorm u p8 volume = ENNReal.ofReal N
      by rw [← hu_norm, ENNReal.ofReal_toReal hu_mem.eLpNorm_lt_top.ne])
    rwa [eLpNorm_eq_lintegral_rpow (by norm_num) hu_meas, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hN.le (by norm_num : (0 : ℝ) ≤ 8)] at h1
  have hg_norm : eLpNorm g p87 volume = 1 := by
    rw [eLpNorm_eq_lintegral_rpow (by norm_num) hg_meas, show (fun x : E3 ↦ ‖g x‖ₑ ^ (8 / 7 : ℝ)) =
      fun x : E3 ↦ ENNReal.ofReal (N ^ (-8 : ℝ)) * ‖u x‖ₑ ^ (8 : ℝ) by
        ext x; rw [Real.eNorm_eq_ofReal (hg_nn x), Real.eNorm_eq_ofReal (hu_nn x),
          ENNReal.ofReal_rpow_of_nonneg (hg_nn x) (by norm_num : (0 : ℝ) ≤ 8 / 7),
          ENNReal.ofReal_rpow_of_nonneg (hu_nn x) (by norm_num : (0 : ℝ) ≤ 8),
          ← ENNReal.ofReal_mul (by positivity)]; congr 1; simp only [g]
        rw [Real.div_rpow (Real.rpow_nonneg (hu_nn x) _) (Real.rpow_nonneg hN.le _),
          ← Real.rpow_mul (hu_nn x), ← Real.rpow_mul hN.le,
          show (7 : ℝ) * (8 / 7 : ℝ) = 8 by norm_num, Real.rpow_neg hN.le, div_eq_inv_mul],
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlint_u8,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hN, neg_add_cancel, Real.rpow_zero,
      ENNReal.ofReal_one, ENNReal.one_rpow]
  have hu8 := integrable_and_integral_rpow_of_memLp (by norm_num : (0 : ℝ) < 8) hu_mem hu_nn
  refine ⟨⟨hg_meas, hg_nn, fun x y h ↦ by simp only [g, hu_rad x y h], hg_norm.le⟩, hg_norm, ?_⟩
  rw [show (fun x : E3 ↦ g x * u x) = fun x : E3 ↦ N ^ (-7 : ℝ) * (u x) ^ (8 : ℝ) by
      ext x; simp only [g]
      rw [div_mul_eq_mul_div, div_eq_inv_mul, ← Real.rpow_neg hN.le,
        show (8 : ℝ) = 7 + 1 by norm_num, Real.rpow_add' (hu_nn x) (by norm_num), Real.rpow_one],
    integral_const_mul, hu8.2, hu_norm, ← Real.rpow_add hN]; norm_num

private lemma exists_maximizer_coulombForm :
    ∃ (M : ℝ) (h : E3 → ℝ), 0 < M ∧ h ∈ Adm ∧ eLpNorm h p87 volume = 1 ∧
      coulombForm h h = M ∧ (eLpNorm (coulombOp h) p8 volume).toReal = M := by
  obtain ⟨C8, hC8_ne, hC8⟩ := exists_coulombOp_eLpNorm_bound (s := 8) (by norm_num)
  let S : Set ℝ := (fun f ↦ coulombForm f f) '' Adm
  have hS_bdd : BddAbove S := ⟨C8.toReal, by
    rintro _ ⟨f, hf, rfl⟩; have hfm := memLp_of_mem_Adm hf
    exact (((le_abs_self _).trans (abs_coulombForm_le hfm hfm)).trans (mul_le_mul
      ((ENNReal.toReal_mono (by norm_num) hf.2.2.2).trans_eq ENNReal.toReal_one)
      (ENNReal.toReal_mono hC8_ne ((hC8 f hf.1).trans
        (by simpa using mul_le_mul_right hf.2.2.2 C8)))
      ENNReal.toReal_nonneg zero_le_one)).trans_eq (one_mul _)⟩
  have hS_pos : ∃ y ∈ S, 0 < y := by
    set V : ℝ := (volume (ball (0 : E3) 1)).toReal
    have hV_pos : 0 < V :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
    set c : ℝ := V ^ (-7 / 8 : ℝ); have hc_pos : 0 < c := by positivity
    let f₀ : E3 → ℝ := Set.indicator (ball (0 : E3) 1) (fun _ ↦ c)
    have hf₀_meas : AEStronglyMeasurable f₀ volume :=
      aestronglyMeasurable_const.indicator measurableSet_ball
    have hf₀_nn : ∀ x, 0 ≤ f₀ x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hc_pos.le) x
    have hf₀_norm : eLpNorm f₀ p87 volume = 1 := by
      rw [eLpNorm_eq_lintegral_rpow (by norm_num) hf₀_meas,
        show (fun x : E3 ↦ ‖f₀ x‖ₑ ^ (8 / 7 : ℝ)) =
            Set.indicator (ball (0 : E3) 1) (fun _ ↦ ENNReal.ofReal (c ^ (8 / 7 : ℝ))) by
          ext x; by_cases hx : x ∈ ball (0 : E3) 1 <;>
            simp [f₀, hx, Real.eNorm_eq_ofReal hc_pos.le, ENNReal.ofReal_rpow_of_nonneg hc_pos.le
              (by norm_num : (0 : ℝ) ≤ 8 / 7), ENNReal.zero_rpow_of_pos
              (by norm_num : (0 : ℝ) < 8 / 7)],
        lintegral_indicator measurableSet_ball, setLIntegral_const,
        ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)]
      change ENNReal.ofReal (c ^ (8 / 7 : ℝ) * V) ^ (8 / 7 : ℝ)⁻¹ = 1
      simp only [c, ← Real.rpow_mul hV_pos.le]
      rw [show (-7 / 8 : ℝ) * (8 / 7 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
        inv_mul_cancel₀ hV_pos.ne', ENNReal.ofReal_one, ENNReal.one_rpow]
    have hf₀_adm : f₀ ∈ Adm := ⟨hf₀_meas, hf₀_nn,
      fun x y h ↦ by simp only [f₀, Set.indicator, mem_ball, dist_zero_right, h], hf₀_norm.le⟩
    refine ⟨coulombForm f₀ f₀, ⟨f₀, hf₀_adm, rfl⟩, ?_⟩
    have hf₀_mem := memLp_of_mem_Adm hf₀_adm; let e0 : E3 := EuclideanSpace.single 0 (2 : ℝ)
    set cK : ℝ := coulombKernel 1 e0; have hcK_pos : 0 < cK := coulombKernel_pos zero_lt_one e0
    have hconst : ∀ a : ℝ, a * V = ∫ _x in ball (0 : E3) 1, a := fun a ↦ by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
    have hOp_lb : ∀ x ∈ ball (0 : E3) 1, (4 * Real.pi)⁻¹ * (cK * c * V) ≤ coulombOp f₀ x := by
      intro x hx; rw [coulombOp]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hx1 : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
      rw [hconst (cK * c)]
      exact (setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        (integrable_coulombKernel_mul hf₀_mem x).integrableOn measurableSet_ball fun y hy ↦ by
          have hy1 : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
          simp only [f₀, Set.indicator_of_mem hy]
          exact mul_le_mul_of_nonneg_right (coulombKernel_le_coulombKernel_of_norm_le zero_lt_one
            (by rw [show ‖e0‖ = 2 by simp [e0]]; linarith [norm_sub_le x y])) hc_pos.le).trans
        (setIntegral_le_integral (integrable_coulombKernel_mul hf₀_mem x)
          (Filter.Eventually.of_forall fun y ↦
            mul_nonneg (coulombKernel_nonneg zero_le_one _) (hf₀_nn y)))
    refine lt_of_lt_of_le (by positivity : 0 < c * ((4 * Real.pi)⁻¹ * (cK * c * V)) * V) ?_
    rw [hconst]; exact (setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      (integrable_mul_coulombOp hf₀_mem hf₀_mem).integrableOn measurableSet_ball fun x hx ↦ by
        simp only [f₀, Set.indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_left (hOp_lb x hx) hc_pos.le).trans
      (setIntegral_le_integral (integrable_mul_coulombOp hf₀_mem hf₀_mem)
        (Filter.Eventually.of_forall fun x ↦ mul_nonneg (hf₀_nn x) (coulombOp_nonneg hf₀_nn x)))
  set M : ℝ := sSup S; have hS_ne : S.Nonempty := let ⟨y, hy, _⟩ := hS_pos; ⟨y, hy⟩
  have hM_pos : 0 < M := let ⟨y, hy, hy0⟩ := hS_pos; hy0.trans_le (le_csSup hS_bdd hy)
  have hB_le_M : ∀ f ∈ Adm, coulombForm f f ≤ M := fun f hf ↦ le_csSup hS_bdd ⟨f, hf, rfl⟩
  have hTf_le_M : ∀ f ∈ Adm, (eLpNorm (coulombOp f) p8 volume).toReal ≤ M := fun f hf ↦ by
    set N : ℝ := (eLpNorm (coulombOp f) p8 volume).toReal
    have hN_nn : 0 ≤ N := ENNReal.toReal_nonneg; rcases eq_or_lt_of_le hN_nn with hN0 | hN_pos
    · rw [← hN0]; exact hM_pos.le
    have hfm := memLp_of_mem_Adm hf
    have hg := rpow_seven_div_mem_Adm hN_pos (aestronglyMeasurable_coulombOp hf.1)
      (coulombOp_nonneg hf.2.1) (fun _ _ h ↦ coulombOp_radial hf.2.2.1 h)
      (memLp_coulombOp_of_ge (by norm_num) hfm) rfl
    have hcs := coulombForm_sq_le (memLp_of_mem_Adm hg.1) hfm
    rw [show coulombForm (fun x ↦ (coulombOp f x) ^ (7 : ℝ) / N ^ (7 : ℝ)) f = N from hg.2.2] at hcs
    nlinarith [hcs.trans (mul_le_mul (hB_le_M _ hg.1) (hB_le_M f hf)
      (coulombForm_self_nonneg hfm) hM_pos.le)]
  choose f hf_adm hf_gt using fun n : ℕ ↦
    let ⟨_, ⟨f, hf, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hS_ne
      (by linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity] : M - ((n : ℝ) + 1)⁻¹ < sSup S)
    (⟨f, hf, hy⟩ : ∃ f ∈ Adm, M - ((n : ℝ) + 1)⁻¹ < coulombForm f f)
  have hB_tend : Tendsto (fun n ↦ coulombForm (f n) (f n)) atTop (𝓝 M) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun n ↦ ?_) (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    rw [norm_norm, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hB_le_M (f n) (hf_adm n)))]
    dsimp only [Function.comp_apply]; linarith [hf_gt n]
  obtain ⟨φ, u, hφ_mono, hu_cont, hu_nn, hu_rad, hu_mem8, hu_tend⟩ :=
    exists_subseq_tendsto_eLpNorm_eight (fun n ↦ (hf_adm n).1) (fun n ↦ (hf_adm n).2.1)
      (fun n ↦ (hf_adm n).2.2.1) (fun n ↦ (hf_adm n).2.2.2)
  have hdiff_real : Tendsto
      (fun k ↦ (eLpNorm (fun x ↦ coulombOp (f (φ k)) x - u x) p8 volume).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by norm_num : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp hu_tend
  have hnorm_tend : Tendsto (fun k ↦ (eLpNorm (coulombOp (f (φ k))) p8 volume).toReal)
      atTop (𝓝 (eLpNorm u p8 volume).toReal) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun k ↦ ?_) hdiff_real
    rw [norm_norm, Real.norm_eq_abs]
    have hp8 : (1 : ℝ≥0∞) ≤ p8 := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by norm_num)
    let d : E3 → ℝ := fun x ↦ coulombOp (f (φ k)) x - u x
    have hk_mem := memLp_coulombOp_of_ge (s := 8) (by norm_num) (memLp_of_mem_Adm (hf_adm (φ k)))
    have hd_fin : eLpNorm d p8 volume ≠ ∞ := (hk_mem.sub hu_mem8).eLpNorm_lt_top.ne
    have h1r := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu_mem8.eLpNorm_lt_top.ne, hd_fin⟩)
      (show eLpNorm (coulombOp (f (φ k))) p8 volume ≤ eLpNorm u p8 volume + eLpNorm d p8 volume by
        rw [show coulombOp (f (φ k)) = u + d by ext x; simp [d]]
        exact eLpNorm_add_le hp8)).trans_eq (ENNReal.toReal_add hu_mem8.eLpNorm_lt_top.ne hd_fin)
    have h2r := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hk_mem.eLpNorm_lt_top.ne, hd_fin⟩)
      (show eLpNorm u p8 volume ≤ eLpNorm (coulombOp (f (φ k))) p8 volume + eLpNorm d p8 volume by
        rw [show u = coulombOp (f (φ k)) + -d by ext x; simp [d]]
        exact (eLpNorm_add_le hp8).trans_eq (by rw [eLpNorm_neg]))).trans_eq
      (ENNReal.toReal_add hk_mem.eLpNorm_lt_top.ne hd_fin)
    rw [abs_le]; constructor <;> linarith
  have hu_norm_eq : (eLpNorm u p8 volume).toReal = M := le_antisymm
    (le_of_tendsto' hnorm_tend fun k ↦ hTf_le_M (f (φ k)) (hf_adm (φ k)))
    (le_of_tendsto_of_tendsto (hB_tend.comp hφ_mono.tendsto_atTop) hnorm_tend
      (Filter.Eventually.of_forall fun k ↦
        ((le_abs_self _).trans (abs_coulombForm_le (memLp_of_mem_Adm (hf_adm (φ k)))
          (memLp_of_mem_Adm (hf_adm (φ k))))).trans (mul_le_of_le_one_left ENNReal.toReal_nonneg
          ((ENNReal.toReal_mono (by norm_num) (hf_adm (φ k)).2.2.2).trans_eq ENNReal.toReal_one))))
  let h : E3 → ℝ := fun x ↦ (u x) ^ (7 : ℝ) / M ^ (7 : ℝ)
  have hh := rpow_seven_div_mem_Adm hM_pos hu_cont.aestronglyMeasurable hu_nn hu_rad hu_mem8
    hu_norm_eq
  have hhm : MemLp h p87 volume := memLp_of_mem_Adm hh.1
  have hBhf_tend : Tendsto (fun k ↦ coulombForm h (f (φ k))) atTop (𝓝 M) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun k ↦ ?_) hdiff_real
    rw [norm_norm, Real.norm_eq_abs, ← hh.2.2, coulombForm, ← integral_sub
      (integrable_mul_coulombOp hhm (memLp_of_mem_Adm (hf_adm (φ k))))
      ((integrable_mul_of_p8_p87 hu_mem8 hhm).congr (Filter.Eventually.of_forall fun _ ↦
        mul_comm _ _))]
    have hmeas_d : AEStronglyMeasurable (fun x : E3 ↦ coulombOp (f (φ k)) x - u x) volume :=
      (aestronglyMeasurable_coulombOp (hf_adm (φ k)).1).sub hu_cont.aestronglyMeasurable
    have hfin_d : eLpNorm (fun x : E3 ↦ coulombOp (f (φ k)) x - u x) p8 volume ≠ ∞ :=
      ((memLp_coulombOp_of_ge (s := 8) (by norm_num)
        (memLp_of_mem_Adm (hf_adm (φ k)))).sub hu_mem8).eLpNorm_lt_top.ne
    have hr := ENNReal.toReal_mono hfin_d
      ((((eNorm_integral_le_lintegral_eNorm _).trans_eq
        (lintegral_congr fun x ↦ by rw [← mul_sub, eNorm_mul, mul_comm])).trans
        (lintegral_enorm_mul_le_eLpNorm hmeas_d hh.1.1)).trans_eq (by rw [hh.2.1, mul_one]) :
        ‖∫ x : E3, (h x * coulombOp (f (φ k)) x - h x * u x)‖ₑ ≤
          eLpNorm (fun x ↦ coulombOp (f (φ k)) x - u x) p8 volume)
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at hr
  have hM2_le : M ^ 2 ≤ coulombForm h h * M := le_of_tendsto_of_tendsto (hBhf_tend.pow 2)
    ((hB_tend.comp hφ_mono.tendsto_atTop).const_mul (coulombForm h h))
    (Filter.Eventually.of_forall fun k ↦ coulombForm_sq_le hhm (memLp_of_mem_Adm (hf_adm (φ k))))
  have hBhh_eq : coulombForm h h = M := le_antisymm (hB_le_M h hh.1) (by nlinarith)
  have hTh_ge : M ≤ (eLpNorm (coulombOp h) p8 volume).toReal := by
    have h1 := (le_abs_self _).trans (abs_coulombForm_le hhm hhm)
    rwa [hBhh_eq, hh.2.1, ENNReal.toReal_one, one_mul] at h1
  exact ⟨M, h, hM_pos, hh.1, hh.2.1, hBhh_eq, le_antisymm (hTf_le_M h hh.1) hTh_ge⟩

/-- Existence of a genuine positive, continuous, radial solution $w \in L^9(\mathbb{R}^3)$ of the
$(4\pi)^{-1}$-scaled modified Coulomb integral equation at parameters $a = 1$ and $q = 7$. -/
theorem exists_positive_scaledIntegralSol_one_seven :
    ∃ w : EuclideanSpace ℝ (Fin 3) → ℝ,
      Continuous w ∧ (∀ x, 0 < w x) ∧
      (∀ x, Integrable (fun y ↦ coulombKernel 1 (x - y) * (w y) ^ (7 : ℝ)) volume) ∧
      (∀ x, w x = (4 * Real.pi)⁻¹ * ∫ y, coulombKernel 1 (x - y) * (w y) ^ (7 : ℝ)) ∧
      MemLp w (ENNReal.ofReal (3 * (7 - 1 : ℝ) / 2)) volume := by
  obtain ⟨M, h, hM_pos, hh_adm, hh_norm, hBhh, hTh_norm⟩ := exists_maximizer_coulombForm
  have hhm := memLp_of_mem_Adm hh_adm; have hh_nn := hh_adm.2.1
  have hThm : MemLp (coulombOp h) p8 volume := memLp_coulombOp_of_ge (by norm_num) hhm
  have hTh_nn := coulombOp_nonneg hh_nn; let b : E3 → ℝ := fun x ↦ coulombOp h x / M
  have hb_nn : ∀ x, 0 ≤ b x := fun x ↦ div_nonneg (hTh_nn x) hM_pos.le
  have hh_int := integrable_and_integral_rpow_of_memLp (by norm_num : (0 : ℝ) < 8 / 7) hhm hh_nn
  have hh_val : ∫ x : E3, (h x) ^ (8 / 7 : ℝ) = 1 := by
    rw [hh_int.2, hh_norm, ENNReal.toReal_one, Real.one_rpow]
  have hTh_int := integrable_and_integral_rpow_of_memLp (by norm_num : (0 : ℝ) < 8) hThm hTh_nn
  have hb8_rew : (fun x : E3 ↦ (b x) ^ (8 : ℝ)) =
      fun x : E3 ↦ M ^ (-8 : ℝ) * (coulombOp h x) ^ (8 : ℝ) := funext fun x ↦ by
    dsimp [b]; rw [Real.div_rpow (hTh_nn x) hM_pos.le, div_eq_inv_mul, ← Real.rpow_neg hM_pos.le]
  have hb8_int : Integrable (fun x : E3 ↦ (b x) ^ (8 : ℝ)) volume := hb8_rew ▸ hTh_int.1.const_mul _
  have hb8_val : ∫ x : E3, (b x) ^ (8 : ℝ) = 1 := by
    rw [hb8_rew, integral_const_mul, hTh_int.2, hTh_norm, ← Real.rpow_add hM_pos, neg_add_cancel,
      Real.rpow_zero]
  have hhb_rew : (fun x : E3 ↦ h x * b x) = fun x : E3 ↦ M⁻¹ * (h x * coulombOp h x) :=
    funext fun x ↦ by simp only [b]; ring
  have hhb_int : Integrable (fun x : E3 ↦ h x * b x) volume :=
    hhb_rew ▸ (integrable_mul_coulombOp hhm hhm).const_mul _
  have hhb_val : ∫ x : E3, h x * b x = 1 := by
    rw [hhb_rew, integral_const_mul]; change M⁻¹ * coulombForm h h = 1
    rw [hBhh, inv_mul_cancel₀ hM_pos.ne']
  let gap : E3 → ℝ := fun x ↦
    (7 / 8 : ℝ) * (h x) ^ (8 / 7 : ℝ) + (1 / 8 : ℝ) * (b x) ^ (8 : ℝ) - h x * b x
  have hpow1 : ∀ x : E3, ((h x) ^ (8 / 7 : ℝ)) ^ (7 / 8 : ℝ) = h x ∧
      ((b x) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) = b x := fun x ↦
    ⟨by rw [← Real.rpow_mul (hh_nn x)]; norm_num, by rw [← Real.rpow_mul (hb_nn x)]; norm_num⟩
  have hgap_nn : ∀ x : E3, 0 ≤ gap x := fun x ↦ by
    have hy := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 7 / 8)
      (by norm_num : (0 : ℝ) ≤ 1 / 8) (Real.rpow_nonneg (hh_nn x) (8 / 7 : ℝ))
      (Real.rpow_nonneg (hb_nn x) (8 : ℝ)) (by norm_num)
    rw [(hpow1 x).1, (hpow1 x).2] at hy; simp only [gap]; linarith
  have hgap_zero : ∫ x : E3, gap x = 0 := by
    have h1 := integral_sub ((hh_int.1.const_mul (7 / 8 : ℝ)).add (hb8_int.const_mul (1 / 8 : ℝ)))
      hhb_int
    have h2 := integral_add (hh_int.1.const_mul (7 / 8 : ℝ)) (hb8_int.const_mul (1 / 8 : ℝ))
    simp only [Pi.add_apply] at h1 h2
    change ∫ x : E3, ((7 / 8 : ℝ) * (h x) ^ (8 / 7 : ℝ) + (1 / 8 : ℝ) * (b x) ^ (8 : ℝ) -
      h x * b x) = 0
    rw [h1, h2, integral_const_mul, integral_const_mul, hh_val, hb8_val, hhb_val]; norm_num
  have hae_eq : ∀ᵐ x : E3 ∂volume, h x = M ^ (-7 : ℝ) * (coulombOp h x) ^ (7 : ℝ) := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg hgap_nn
      (((hh_int.1.const_mul _).add (hb8_int.const_mul _)).sub hhb_int)).mp hgap_zero] with x hx
    have hp_eq := (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos (by norm_num : (0 : ℝ) < 7 / 8)
      (by norm_num : (0 : ℝ) < 1 / 8) (Real.rpow_nonneg (hh_nn x) _)
      (Real.rpow_nonneg (hb_nn x) _) (by norm_num)).mp (by
        rw [(hpow1 x).1, (hpow1 x).2]
        change (7 / 8 : ℝ) * (h x) ^ (8 / 7 : ℝ) + (1 / 8 : ℝ) * (b x) ^ (8 : ℝ) - h x * b x = 0
          at hx; linarith)
    rw [← (hpow1 x).1, hp_eq, ← Real.rpow_mul (hb_nn x), show (8 : ℝ) * (7 / 8 : ℝ) = 7 by norm_num]
    dsimp [b]; rw [Real.div_rpow (hTh_nn x) hM_pos.le, div_eq_inv_mul, ← Real.rpow_neg hM_pos.le]
  let w : E3 → ℝ := fun x ↦ M ^ (-7 / 6 : ℝ) * coulombOp h x
  have hw_pos : ∀ x : E3, 0 < w x := fun x ↦ by
    refine mul_pos (by positivity) (mul_pos (by positivity) ?_)
    have hnn : ∀ y : E3, 0 ≤ coulombKernel 1 (x - y) * h y := fun y ↦
      mul_nonneg (coulombKernel_nonneg zero_le_one _) (hh_nn y)
    refine lt_of_le_of_ne (integral_nonneg hnn) (Ne.symm fun h0 ↦ ?_)
    have hh0 : ∀ᵐ y : E3 ∂volume, h y = 0 :=
      ((integral_eq_zero_iff_of_nonneg hnn (integrable_coulombKernel_mul hhm x)).mp h0).mono
        fun y hy ↦ (mul_eq_zero.mp hy).resolve_left (coulombKernel_pos zero_lt_one (x - y)).ne'
    have hh_zero : ∫ y : E3, (h y) ^ (8 / 7 : ℝ) = 0 :=
      (integral_congr_ae (hh0.mono fun y hy ↦ by
        rw [hy, Real.zero_rpow (by norm_num)])).trans (integral_zero E3 ℝ)
    linarith [hh_val, hh_zero]
  have hw_pow_ae : ∀ᵐ y : E3 ∂volume, (w y) ^ (7 : ℝ) = M ^ (-7 / 6 : ℝ) * h y :=
    hae_eq.mono fun y hy ↦ by
      simp only [w]; rw [Real.mul_rpow (by positivity) (hTh_nn y), ← Real.rpow_mul hM_pos.le, hy,
        ← mul_assoc, ← Real.rpow_add hM_pos]; congr 2; norm_num
  refine ⟨w, continuous_const.mul (continuous_coulombOp hhm), hw_pos,
    fun x ↦ ((integrable_coulombKernel_mul hhm x).const_mul (M ^ (-7 / 6 : ℝ))).congr
      (hw_pow_ae.mono fun y hy ↦ by dsimp only; rw [hy]; ring),
    fun x ↦ ?_, by
      rw [show (3 * (7 - 1 : ℝ) / 2 : ℝ) = 9 by norm_num]
      exact (memLp_coulombOp_of_ge (s := 9) (by norm_num) hhm).const_mul (M ^ (-7 / 6 : ℝ))⟩
  rw [show ∫ y : E3, coulombKernel 1 (x - y) * (w y) ^ (7 : ℝ) =
      M ^ (-7 / 6 : ℝ) * ∫ y : E3, coulombKernel 1 (x - y) * h y by
    rw [← integral_const_mul]
    exact integral_congr_ae (hw_pow_ae.mono fun y hy ↦ by dsimp only; rw [hy]; ring)]
  simp only [w, coulombOp]; ring

/-- Existence of a genuine positive, continuous, radial solution $w \in L^9(\mathbb{R}^3)$ of the
unscaled modified Coulomb integral equation `\eqref{A1}` at parameters $a = 1$ and $q = 7$. -/
theorem exists_positive_isIntegralSol_one_seven :
    ∃ w : EuclideanSpace ℝ (Fin 3) → ℝ,
      Continuous w ∧ IsIntegralSol 1 7 w ∧
      MemLp w (ENNReal.ofReal (3 * (7 - 1 : ℝ) / 2)) volume := by
  obtain ⟨w, hw_cont, hw_pos, hw_int, hw_eq, hw_mem⟩ := exists_positive_scaledIntegralSol_one_seven
  let c : ℝ := (4 * Real.pi) ^ (-1 / 6 : ℝ); have hc_pos : 0 < c := by positivity
  let w₁ : E3 → ℝ := fun x ↦ c * w x; have hw₁_cont : Continuous w₁ := continuous_const.mul hw_cont
  have hrew : ∀ x : E3, (fun y ↦ coulombKernel 1 (x - y) * (w₁ y) ^ (7 : ℝ)) =
      fun y ↦ c ^ (7 : ℝ) * (coulombKernel 1 (x - y) * (w y) ^ (7 : ℝ)) := fun x ↦ by
    ext y; simp only [w₁, Real.mul_rpow hc_pos.le (hw_pos y).le]; ring
  refine ⟨w₁, hw₁_cont, IsIntegralSol.mk' hw₁_cont.aestronglyMeasurable
    (fun x ↦ mul_pos hc_pos (hw_pos x)) (fun x ↦ by rw [hrew]; exact (hw_int x).const_mul _)
    (fun x ↦ ?_), hw_mem.const_mul c⟩
  rw [hrew, integral_const_mul, show c ^ (7 : ℝ) = c * (4 * Real.pi)⁻¹ by
      simp only [c, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
      conv_rhs => rw [← Real.rpow_neg_one (4 * Real.pi)]
      rw [← Real.rpow_add (by positivity)]; congr 1; norm_num,
    mul_assoc, ← hw_eq x]

end MaximizerAndExistence

end Papers.arxiv_2607_05919

end
