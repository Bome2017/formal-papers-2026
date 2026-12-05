module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov,
   "Threshold Decomposition of Vorticity Stretching and Palinstrophy",
   arXiv:2605.01873 (arXiv:2605.01873v3), https://arxiv.org/abs/2605.01873v3.
   Original paper copyright (c) 2026 Rishad Shahmurov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2605_01873.Defs
public import Papers.arxiv_2605_01873.LayerCake
public import Papers.arxiv_2605_01873.NonlinearRoot
public import Papers.arxiv_2605_01873.Renormalization
public import Papers.arxiv_2605_01873.ThresholdIdentity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Coarea.Real

/-!
# Classical $L^p$ Balance, Palinstrophy Recombination, and Critical Comparisons

Formalizes Section 3.3–3.5 and Appendix A of `arXiv:2605.01873v3`:
- Recovery of the classical finite-time $L^p$ vorticity balance (`\label{cor:classical-lp}` &
  `\label{prop:appendix-lp}` for $p > 1$):
  $\frac{1}{p}\left[\int_{\mathbb{R}^3} f^p\,dx\right]_{t_0}^{t_1} +
  \nu\iint_I f^p|\nabla\xi|^2\,dx\,dt +
  \nu(p-1)\iint_I f^{p-2}|\nabla f|^2\,dx\,dt = \iint_I \alpha f^p\,dx\,dt$;
- Palinstrophy recombination at $p = 2$:
  $\widehat{\mathfrak{Q}}_{2,I} = \nu\iint_I |\nabla\omega|^2$;
- Combined weighted-threshold-integral versions of the nonlinear vorticity root and parabolic
  scaling law;
- Enstrophy–palinstrophy identity at $p = 2$:
  $\frac{1}{2}\left[\int_{\mathbb{R}^3} |\omega|^2\,dx\right]_{t_0}^{t_1} +
  \nu\iint_I |\nabla\omega|^2\,dx\,dt = \iint_I \alpha|\omega|^2\,dx\,dt$.

## Main declarations
* `classical_lp_vorticity_balance`
* `dissipativeLayerCake_two_eq`, `weightedThresholdIntegral_two_eq`,
  `weightedThresholdReal_two_eq`
* `weightedThresholdIntegral_three_halves_bounds`, `weightedThresholdReal_three_halves_bounds`
* `weightedThresholdIntegral_rescaledVel`
* `enstrophy_palinstrophy_balance`

## Source correspondence
* `\label{cor:classical-lp}` — `classical_lp_vorticity_balance`
* `\label{cor:pal}` — `dissipativeLayerCake_two_eq`, `weightedThresholdIntegral_two_eq`,
  `weightedThresholdReal_two_eq`
* `\label{prop:root}` — `weightedThresholdIntegral_three_halves_bounds`,
  `weightedThresholdReal_three_halves_bounds`
* `\label{prop:scaling}` — `weightedThresholdIntegral_rescaledVel`
* `\label{prop:appendix-lp}` — `classical_lp_vorticity_balance`, `enstrophy_palinstrophy_balance`

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2605_01873

open EuclideanSpace IncompressibleNavierStokes MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal Gradient Laplacian NNReal RealInnerProductSpace Topology

/-! ### 1. Layer-cake power integrals and Fubini identities -/

private lemma integrableOn_Ioo_rpow_sub_two_pb {p F : ℝ} (hp : 1 < p) (hF : 0 ≤ F) :
    IntegrableOn (fun a : ℝ ↦ a ^ (p - 2)) (Ioo 0 F) volume := by
  rcases eq_or_lt_of_le hF with rfl | hF_pos
  · simp
  · rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le hF_pos.le]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < p - 2)

private lemma integral_Ioo_rpow_sub_two_pb {p F : ℝ} (hp : 1 < p) (hF : 0 ≤ F) :
    ∫ a in Ioo 0 F, a ^ (p - 2) = F ^ (p - 1) / (p - 1) := by
  rcases eq_or_lt_of_le hF with rfl | hF_pos
  · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hF_pos.le,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 2))]
    have hp1 : p - 2 + 1 = p - 1 := by ring
    rw [hp1, Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero]

private lemma integral_Ioo_rpow_sub_two_mul_sub_pb {p F : ℝ} (hp : 1 < p) (hF : 0 ≤ F) :
    ∫ a in Ioo 0 F, a ^ (p - 2) * (F - a) = F ^ p / (p * (p - 1)) := by
  rcases eq_or_lt_of_le hF with rfl | hF_pos
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have hp_pos : 0 < p := by linarith
    have hp1_pos : 0 < p - 1 := by linarith
    have hint1 : IntegrableOn (fun a : ℝ ↦ F * a ^ (p - 2)) (Ioo 0 F) volume :=
      (integrableOn_Ioo_rpow_sub_two_pb hp hF).const_mul F
    have hint2 : IntegrableOn (fun a : ℝ ↦ a ^ (p - 1)) (Ioo 0 F) volume := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le hF_pos.le]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < p - 1)
    have hcongr : Set.EqOn (fun a : ℝ ↦ a ^ (p - 2) * (F - a))
        (fun a : ℝ ↦ F * a ^ (p - 2) - a ^ (p - 1)) (Ioo 0 F) := by
      intro a ha
      have ha_pos : 0 < a := ha.1
      have hap : a ^ (p - 2) * a = a ^ (p - 1) := by
        calc
          a ^ (p - 2) * a = a ^ (p - 2) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = a ^ (p - 2 + 1) := (Real.rpow_add ha_pos (p - 2) 1).symm
          _ = a ^ (p - 1) := by congr 1; ring
      calc
        a ^ (p - 2) * (F - a) = F * a ^ (p - 2) - a ^ (p - 2) * a := by ring
        _ = F * a ^ (p - 2) - a ^ (p - 1) := by rw [hap]
    have h_int2 : ∫ a in Ioo 0 F, a ^ (p - 1) = F ^ p / p := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hF_pos.le,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 1))]
      have hp0 : p - 1 + 1 = p := by ring
      rw [hp0, Real.zero_rpow hp_pos.ne', sub_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_sub hint1 hint2,
      integral_const_mul, integral_Ioo_rpow_sub_two_pb hp hF, h_int2]
    field_simp [hp_pos.ne', hp1_pos.ne']
    have hFp : F * p * F ^ (p - 1) = p * F ^ p := by
      calc
        F * p * F ^ (p - 1) = p * (F ^ (p - 1) * F ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = p * F ^ (p - 1 + 1) := by rw [← Real.rpow_add hF_pos]
        _ = p * F ^ p := by congr 2; ring
    rw [hFp]; ring

private lemma lintegral_Ioo_rpow_sub_two_mul_sub_pb {p F : ℝ} (hp : 1 < p) (hF : 0 ≤ F) :
    ∫⁻ a in Ioo 0 F, ENNReal.ofReal (a ^ (p - 2) * (F - a)) =
      ENNReal.ofReal (F ^ p / (p * (p - 1))) := by
  rcases eq_or_lt_of_le hF with rfl | hF_pos
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have hint : IntegrableOn (fun a : ℝ ↦ a ^ (p - 2) * (F - a)) (Ioo 0 F) volume := by
      have hint1 : IntegrableOn (fun a : ℝ ↦ F * a ^ (p - 2)) (Ioo 0 F) volume :=
        (integrableOn_Ioo_rpow_sub_two_pb hp hF).const_mul F
      have hint2 : IntegrableOn (fun a : ℝ ↦ a ^ (p - 1)) (Ioo 0 F) volume := by
        rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
          ← intervalIntegrable_iff_integrableOn_Ioc_of_le hF_pos.le]
        exact intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < p - 1)
      refine (hint1.sub hint2).congr_fun (fun a ha ↦ ?_) measurableSet_Ioo
      have ha_pos : 0 < a := ha.1
      have hap : a ^ (p - 2) * a = a ^ (p - 1) := by
        calc
          a ^ (p - 2) * a = a ^ (p - 2) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = a ^ (p - 2 + 1) := (Real.rpow_add ha_pos (p - 2) 1).symm
          _ = a ^ (p - 1) := by congr 1; ring
      calc
        F * a ^ (p - 2) - a ^ (p - 1) = F * a ^ (p - 2) - a ^ (p - 2) * a := by rw [hap]
        _ = a ^ (p - 2) * (F - a) := by ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioo fun a ha ↦
          mul_nonneg (Real.rpow_nonneg ha.1.le _) (sub_nonneg.mpr ha.2.le)),
      integral_Ioo_rpow_sub_two_mul_sub_pb hp hF]

private lemma contDiff_one_vorticity_pb {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (vorticity u) := by
  rw [show vorticity u = fun w : Spacetime3 ↦ WithLp.toLp 2 fun m ↦
      fderiv ℝ (fun y ↦ u (y, w.2) (curlIndexPair m).2) w.1 (single (curlIndexPair m).1 1) -
        fderiv ℝ (fun y ↦ u (y, w.2) (curlIndexPair m).1) w.1 (single (curlIndexPair m).2 1) from
    funext fun w ↦ (vorticity_def u w).trans (vecCurl_def (fun x ↦ u (x, w.2)) w.1)]
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun m ↦ ?_)
  have hsf : ∀ (k a : Fin 3) (w : Spacetime3), fderiv ℝ (fun y ↦ u (y, w.2) k) w.1 (single a 1) =
      fderiv ℝ (fun q : Spacetime3 ↦ u q k) w (single a 1, 0) := fun k a w ↦ by
    have hc : HasFDerivAt (fun y : Vec3 ↦ (y, w.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
      (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
    exact congr_arg (· (single a 1)) (((((proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hu).differentiable
      (by norm_num) w).hasFDerivAt).comp w.1 hc).fderiv
  simp_rw [hsf]; exact (((((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiff_const).sub
    ((((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiff_const))

private lemma continuous_vorticityMag_pb {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    Continuous (vorticityMag u) := by
  rw [funext (vorticityMag_def u)]
  exact (contDiff_one_vorticity_pb hu).continuous.norm

private lemma endpoint_weighted_integral {p t₀ t₁ t : ℝ} {u : Spacetime3 → Vec3}
    (hp : 1 < p) (hu : ContDiff ℝ 2 u) (hdec : HasUniformVorticityDecayOn t₀ t₁ u)
    (ht_mem : t ∈ Icc t₀ t₁)
    (hft_int : Integrable (fun x : Vec3 ↦ vorticityMag u (x, t) ^ p) volume) :
    IntegrableOn (fun a : ℝ ↦ a ^ (p - 2) * ∫ x : Vec3, posPart (vorticityMag u (x, t) - a))
      (Ioi (0 : ℝ)) volume ∧
    (∫ a in Ioi (0 : ℝ), a ^ (p - 2) * ∫ x : Vec3, posPart (vorticityMag u (x, t) - a)) =
      (1 / (p * (p - 1))) * ∫ x : Vec3, vorticityMag u (x, t) ^ p := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hcont_f := continuous_vorticityMag_pb hu
  have hcont_ft : Continuous (fun x : Vec3 ↦ vorticityMag u (x, t)) :=
    hcont_f.comp (continuous_id.prodMk continuous_const)
  have hofReal_x : ∀ a : ℝ, 0 < a →
      ENNReal.ofReal (∫ x : Vec3, posPart (vorticityMag u (x, t) - a)) =
        ∫⁻ x : Vec3, ENNReal.ofReal (posPart (vorticityMag u (x, t) - a)) := fun a ha ↦ by
    obtain ⟨R, _, hR_dec⟩ := hasUniformVorticityDecayOn_iff.mp hdec (a / 2) (half_pos ha)
    have hint_x : Integrable (fun x : Vec3 ↦ posPart (vorticityMag u (x, t) - a)) volume := by
      refine ((continuous_id.max continuous_const).comp (hcont_ft.sub continuous_const))
        |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ ?_)
      rw [mem_closedBall_zero_iff]; by_contra hgt
      have hle : vorticityMag u (x, t) ≤ a / 2 := hR_dec x (not_le.mp hgt).le t ht_mem
      simp only [Function.mem_support, Function.comp_apply, Pi.sub_apply, id_eq] at hx
      exact hx (max_eq_right (by linarith))
    exact ofReal_integral_eq_lintegral_ofReal hint_x
      (Eventually.of_forall fun x ↦ posPart_nonneg _)
  have hm_pair : Measurable (fun q : ℝ × Vec3 ↦
      ENNReal.ofReal (q.1 ^ (p - 2) * posPart (vorticityMag u (q.2, t) - q.1))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_fst.pow_const (p - 2)).mul
        ((measurable_id.max measurable_const).comp
          ((hcont_ft.measurable.comp measurable_snd).sub measurable_fst)))
  have h_tonelli : (∫⁻ a in Ioi (0 : ℝ),
      ENNReal.ofReal (a ^ (p - 2) * ∫ x : Vec3, posPart (vorticityMag u (x, t) - a))) =
      ENNReal.ofReal ((1 / (p * (p - 1))) * ∫ x : Vec3, vorticityMag u (x, t) ^ p) := by
    have h_lhs : (∫⁻ a in Ioi (0 : ℝ),
        ENNReal.ofReal (a ^ (p - 2) * ∫ x : Vec3, posPart (vorticityMag u (x, t) - a))) =
        ∫⁻ a in Ioi (0 : ℝ), ∫⁻ x : Vec3,
          ENNReal.ofReal (a ^ (p - 2) * posPart (vorticityMag u (x, t) - a)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ?_
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt ha) _), hofReal_x a ha,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt ha) _)]
    rw [h_lhs, lintegral_lintegral_swap hm_pair.aemeasurable]
    have h_inner : ∀ x : Vec3, (∫⁻ a in Ioi (0 : ℝ),
        ENNReal.ofReal (a ^ (p - 2) * posPart (vorticityMag u (x, t) - a))) =
        ENNReal.ofReal ((1 / (p * (p - 1))) * vorticityMag u (x, t) ^ p) := fun x ↦ by
      set F := vorticityMag u (x, t)
      have hF_nn : 0 ≤ F := by dsimp [F]; exact norm_nonneg _
      have h_split : (∫⁻ a in Ioi (0 : ℝ),
          ENNReal.ofReal (a ^ (p - 2) * posPart (F - a))) =
          ∫⁻ a in Ioo 0 F, ENNReal.ofReal (a ^ (p - 2) * (F - a)) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun a ↦ ?_
        by_cases ha0 : 0 < a
        · by_cases haF : a < F
          · rw [indicator_of_mem ha0, indicator_of_mem (show a ∈ Ioo 0 F from ⟨ha0, haF⟩),
              posPart_of_nonneg (sub_nonneg.mpr haF.le)]
          · rw [indicator_of_mem ha0,
              indicator_of_notMem (fun (hc : a ∈ Ioo 0 F) ↦ haF hc.2),
              posPart_of_nonpos (sub_nonpos.mpr (not_lt.mp haF)), mul_zero, ENNReal.ofReal_zero]
        · rw [indicator_of_notMem ha0,
            indicator_of_notMem (fun (hc : a ∈ Ioo 0 F) ↦ ha0 hc.1)]
      rw [h_split, lintegral_Ioo_rpow_sub_two_mul_sub_pb hp hF_nn]
      congr 1; ring
    simp_rw [h_inner]
    rw [← ofReal_integral_eq_lintegral_ofReal (hft_int.const_mul _)
      (Eventually.of_forall fun x ↦ mul_nonneg (by positivity)
        (Real.rpow_nonneg (by rw [vorticityMag_def]; exact norm_nonneg _) _)),
      integral_const_mul]
  have hint_a : IntegrableOn
      (fun a : ℝ ↦ a ^ (p - 2) * ∫ x : Vec3, posPart (vorticityMag u (x, t) - a))
      (Ioi (0 : ℝ)) volume := by
    refine ⟨?_, ?_⟩
    · have hm_lint : Measurable (fun a : ℝ ↦ ∫⁻ x : Vec3,
          ENNReal.ofReal (a ^ (p - 2) * posPart (vorticityMag u (x, t) - a))) :=
        hm_pair.lintegral_prod_right'
      have hae_eq : EqOn
          (fun a : ℝ ↦ a ^ (p - 2) * ∫ x : Vec3, posPart (vorticityMag u (x, t) - a))
          (fun a : ℝ ↦ (∫⁻ x : Vec3,
            ENNReal.ofReal (a ^ (p - 2) * posPart (vorticityMag u (x, t) - a))).toReal)
          (Ioi (0 : ℝ)) := fun a ha ↦ by
        have hrhs : (∫⁻ x : Vec3,
            ENNReal.ofReal (a ^ (p - 2) * posPart (vorticityMag u (x, t) - a))) =
            ENNReal.ofReal (a ^ (p - 2) * ∫ x : Vec3, posPart (vorticityMag u (x, t) - a)) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt ha) _), hofReal_x a ha,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x ↦ ?_
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt ha) _)]
        dsimp only
        rw [hrhs, ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (le_of_lt ha) _)
          (integral_nonneg fun _ ↦ posPart_nonneg _))]
      exact hm_lint.ennreal_toReal.aestronglyMeasurable.restrict.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha ↦ (hae_eq ha).symm)
    · rw [HasFiniteIntegral]
      have hcongr : ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)),
          ‖a ^ (p - 2) * ∫ x : Vec3, posPart (vorticityMag u (x, t) - a)‖ₑ =
          ENNReal.ofReal (a ^ (p - 2) * ∫ x : Vec3, posPart (vorticityMag u (x, t) - a)) := by
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun a ha ↦ ?_
        have hnn : 0 ≤ a ^ (p - 2) * ∫ x : Vec3, posPart (vorticityMag u (x, t) - a) :=
          mul_nonneg (Real.rpow_nonneg (le_of_lt ha) _) (integral_nonneg fun _ ↦ posPart_nonneg _)
        rw [← ofReal_norm, Real.norm_of_nonneg hnn]
      rw [lintegral_congr_ae hcongr, h_tonelli]
      exact ENNReal.ofReal_lt_top
  refine ⟨hint_a, ?_⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal hint_a
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha ↦
      mul_nonneg (Real.rpow_nonneg (le_of_lt ha) _) (integral_nonneg fun _ ↦ posPart_nonneg _))
  rw [h_tonelli] at h1
  have h_lhs_nn : 0 ≤ ∫ a in Ioi (0 : ℝ),
      a ^ (p - 2) * ∫ x : Vec3, posPart (vorticityMag u (x, t) - a) :=
    setIntegral_nonneg measurableSet_Ioi fun a ha ↦
      mul_nonneg (Real.rpow_nonneg (le_of_lt ha) _) (integral_nonneg fun _ ↦ posPart_nonneg _)
  have h_rhs_nn : 0 ≤ 1 / (p * (p - 1)) * ∫ x : Vec3, vorticityMag u (x, t) ^ p :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦
      Real.rpow_nonneg (by rw [vorticityMag_def]; exact norm_nonneg _) _)
  exact (ENNReal.ofReal_eq_ofReal_iff h_lhs_nn h_rhs_nn).mp h1

private lemma measurable_ite_prod_pb {U : Set (ℝ × Spacetime3)} [DecidablePred (· ∈ U)]
    (hU : IsOpen U) {g : ℝ × Spacetime3 → ℝ} (hg : ContinuousOn g U) :
    Measurable (fun q : ℝ × Spacetime3 ↦ if q ∈ U then g q else 0) := by
  have heq : (fun q : ℝ × Spacetime3 ↦ if q ∈ U then g q else 0) =
      Function.extend Subtype.val (U.domRestrict g) (fun _ ↦ 0) := by
    ext q
    by_cases hq : q ∈ U
    · simp [hq, Function.extend_val_apply]
    · simp [hq, Function.extend_apply']
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe hU.measurableSet).measurable_extend
    (continuousOn_iff_continuous_domRestrict.mp hg).measurable measurable_const

private lemma measurable_ite_sp_pb {U : Set Spacetime3} [DecidablePred (· ∈ U)]
    (hU : IsOpen U) {g : Spacetime3 → ℝ} (hg : ContinuousOn g U) :
    Measurable (fun z : Spacetime3 ↦ if z ∈ U then g z else 0) := by
  have heq : (fun z : Spacetime3 ↦ if z ∈ U then g z else 0) =
      Function.extend Subtype.val (U.domRestrict g) (fun _ ↦ 0) := by
    ext z
    by_cases hz : z ∈ U
    · simp [hz, Function.extend_val_apply]
    · simp [hz, Function.extend_apply']
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe hU.measurableSet).measurable_extend
    (continuousOn_iff_continuous_domRestrict.mp hg).measurable measurable_const

private lemma continuousOn_stretching_mul_mag {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u) :
    ContinuousOn (fun z : Spacetime3 ↦ stretchingRate u z * vorticityMag u z)
      {z : Spacetime3 | 0 < vorticityMag u z} := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hopen : IsOpen {z : Spacetime3 | 0 < vorticityMag u z} :=
    isOpen_lt continuous_const (continuous_vorticityMag_pb hu2)
  have hω_cd := contDiff_one_vorticity_pb hu2
  have hdir_cd_all : ∀ w ∈ {q : Spacetime3 | 0 < vorticityMag u q},
      ContDiffAt ℝ 1 (vorticityDir u) w := fun w hw ↦ by
    have hωw_ne : vorticity u w ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [← vorticityMag_def]; exact hw.ne')
    have heq2 : vorticityDir u = fun q : Spacetime3 ↦
        (‖vorticity u q‖ ^ 2) ^ (-(1 / 2 : ℝ)) • vorticity u q := by
      ext q
      rcases eq_or_lt_of_le (norm_nonneg (vorticity u q)) with h0 | hp_q
      · have hq0 : vorticity u q = 0 := norm_eq_zero.mp h0.symm
        simp [vorticityDir_def, hq0]
      · have hpow : (‖vorticity u q‖ ^ 2) ^ (-(1 / 2 : ℝ)) = ‖vorticity u q‖⁻¹ := by
          rw [← Real.rpow_natCast ‖vorticity u q‖ 2, ← Real.rpow_mul hp_q.le,
            show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        rw [vorticityDir_def, vorticityMag_def, hpow]
    rw [heq2]
    have hnsq : ContDiff ℝ 1 (fun q : Spacetime3 ↦ ‖vorticity u q‖ ^ 2) := by
      rw [show (fun q : Spacetime3 ↦ ‖vorticity u q‖ ^ 2) =
          fun q ↦ ⟪vorticity u q, vorticity u q⟫ from
        funext fun q ↦ (real_inner_self_eq_norm_sq _).symm]
      exact hω_cd.inner ℝ hω_cd
    have hpos_sq : ‖vorticity u w‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hωw_ne)).ne'
    have hnsq_at : ContDiffAt ℝ 1 (fun q : Spacetime3 ↦ ‖vorticity u q‖ ^ 2) w := hnsq.contDiffAt
    have hω_at : ContDiffAt ℝ 1 (vorticity u) w := hω_cd.contDiffAt
    exact (hnsq_at.rpow contDiffAt_const hpos_sq).smul hω_at
  refine hopen.continuousOn_iff.mpr fun z hz ↦ ?_
  have hdir_cd := hdir_cd_all z hz
  have hstr_cont : ContinuousAt (stretchingRate u) z := by
    rw [show stretchingRate u = fun w : Spacetime3 ↦
        ∑ i : Fin 3, ∑ j : Fin 3,
          vorticityDir u w i * strainTensor u w i j * vorticityDir u w j from
      funext fun w ↦ stretchingRate_apply u w]
    have hterm : ∀ i j : Fin 3, ContinuousAt
        (fun w : Spacetime3 ↦ vorticityDir u w i * strainTensor u w i j * vorticityDir u w j) z :=
      fun i j ↦ by
        have hdir_i : ContinuousAt (fun w : Spacetime3 ↦ vorticityDir u w i) z :=
          ((proj i : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp z hdir_cd).continuousAt
        have hdir_j : ContinuousAt (fun w : Spacetime3 ↦ vorticityDir u w j) z :=
          ((proj j : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp z hdir_cd).continuousAt
        have hstrain : ContinuousAt (fun w : Spacetime3 ↦ strainTensor u w i j) z := by
          have heq_s : (fun w : Spacetime3 ↦ strainTensor u w i j) = fun w ↦
              (1 / 2 : ℝ) * (fderiv ℝ (fun q : Spacetime3 ↦ u q i) w (single j 1, 0) +
                fderiv ℝ (fun q : Spacetime3 ↦ u q j) w (single i 1, 0)) := funext fun w ↦ by
            rw [strainTensor_apply, spatialVelGrad_apply, spatialVelGrad_apply,
              gradient_apply_eq_fderiv, gradient_apply_eq_fderiv]
            have hc : HasFDerivAt (fun y : Vec3 ↦ (y, w.2))
                (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
              (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
            have h1 : fderiv ℝ (fun y ↦ u (y, w.2) i) w.1 (single j 1) =
                fderiv ℝ (fun q : Spacetime3 ↦ u q i) w (single j 1, 0) :=
              congr_arg (· (single j 1))
                (((((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hu2).differentiable
                  (by norm_num) w).hasFDerivAt).comp w.1 hc).fderiv
            have h2 : fderiv ℝ (fun y ↦ u (y, w.2) j) w.1 (single i 1) =
                fderiv ℝ (fun q : Spacetime3 ↦ u q j) w (single i 1, 0) :=
              congr_arg (· (single i 1))
                (((((proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hu2).differentiable
                  (by norm_num) w).hasFDerivAt).comp w.1 hc).fderiv
            rw [h1, h2]
          rw [heq_s]
          exact continuousAt_const.fun_mul
            (((((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hu2).fderiv_right (m := 1)
                (by norm_num)).clm_apply contDiff_const).continuous.continuousAt.fun_add
              ((((proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hu2).fderiv_right (m := 1)
                (by norm_num)).clm_apply contDiff_const).continuous.continuousAt)
        exact (hdir_i.fun_mul hstrain).fun_mul hdir_j
    simp only [Fin.sum_univ_three]
    convert (((hterm 0 0).fun_add (hterm 0 1)).fun_add (hterm 0 2)).fun_add
      ((((hterm 1 0).fun_add (hterm 1 1)).fun_add (hterm 1 2)).fun_add
        (((hterm 2 0).fun_add (hterm 2 1)).fun_add (hterm 2 2))) using 2
    ring
  exact hstr_cont.mul (continuous_vorticityMag_pb hu2).continuousAt

private lemma stretching_weighted_integral {p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hp : 1 < p) (hu : ContDiff ℝ ∞ u)
    (hstr_int : IntegrableOn (fun z : Spacetime3 ↦ stretchingRate u z * vorticityMag u z ^ p)
      (spacetimeSlab t₀ t₁) volume) :
    IntegrableOn (fun a : ℝ ↦ a ^ (p - 2) *
        ∫ z in superlevelSlab u t₀ t₁ a, stretchingRate u z * vorticityMag u z)
      (Ioi (0 : ℝ)) volume ∧
    (∫ a in Ioi (0 : ℝ), a ^ (p - 2) *
        ∫ z in superlevelSlab u t₀ t₁ a, stretchingRate u z * vorticityMag u z) =
      (1 / (p - 1)) *
        ∫ z in spacetimeSlab t₀ t₁, stretchingRate u z * vorticityMag u z ^ p := by
  have hp1_pos : 0 < p - 1 := by linarith
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hcont_f := continuous_vorticityMag_pb hu2
  let μ_a : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let S : Set (ℝ × Spacetime3) :=
    {q : ℝ × Spacetime3 | 0 < q.1 ∧ q.2.2 ∈ Icc t₀ t₁ ∧ q.1 < vorticityMag u q.2}
  let U : Set (ℝ × Spacetime3) :=
    {q : ℝ × Spacetime3 | 0 < q.1 ∧ 0 < vorticityMag u q.2}
  let K : ℝ × Spacetime3 → ℝ := S.indicator fun q ↦
    q.1 ^ (p - 2) * (stretchingRate u q.2 * vorticityMag u q.2)
  have hS_meas : MeasurableSet S := by
    have heq : S = ((Ioi (0 : ℝ)) ×ˢ spacetimeSlab t₀ t₁) ∩
        {q : ℝ × Spacetime3 | q.1 < vorticityMag u q.2} := by
      ext q; simp [S, spacetimeSlab_def, and_assoc]
    rw [heq]
    exact (measurableSet_Ioi.prod (MeasurableSet.univ.prod measurableSet_Icc)).inter
      (isOpen_lt continuous_fst (hcont_f.comp continuous_snd)).measurableSet
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const (hcont_f.comp continuous_snd))
  have hK_meas : Measurable K := by
    have hK_eq : K = S.indicator (fun q : ℝ × Spacetime3 ↦
        if q ∈ U then q.1 ^ (p - 2) * (stretchingRate u q.2 * vorticityMag u q.2) else 0) := by
      ext q
      by_cases hq : q ∈ S
      · have hqU : q ∈ U := ⟨hq.1, lt_trans hq.1 hq.2.2⟩
        simp [K, hq, hqU]
      · simp [K, hq]
    rw [hK_eq]
    refine (measurable_ite_prod_pb hU_open ?_).indicator hS_meas
    exact ((continuous_fst.continuousOn).rpow_const
        fun (q : ℝ × Spacetime3) (hq : q ∈ U) ↦ Or.inl (ne_of_gt hq.1)).mul
      ((continuousOn_stretching_mul_mag hu).comp continuous_snd.continuousOn
        fun (q : ℝ × Spacetime3) (hq : q ∈ U) ↦ hq.2)
  have hK_slice_z : ∀ z : Spacetime3,
      (fun a : ℝ ↦ K (a, z)) =
        if z.2 ∈ Icc t₀ t₁ then
          (Ioo 0 (vorticityMag u z)).indicator
            (fun a : ℝ ↦ a ^ (p - 2) * (stretchingRate u z * vorticityMag u z))
        else 0 := fun z ↦ by
    funext a
    dsimp only [K]
    split_ifs with hzt
    · by_cases ha : 0 < a ∧ a < vorticityMag u z
      · have hmem : (a, z) ∈ S := ⟨ha.1, hzt, ha.2⟩
        rw [indicator_of_mem hmem, indicator_of_mem ha]
      · have hnot : (a, z) ∉ S := fun hc ↦ ha ⟨hc.1, hc.2.2⟩
        rw [indicator_of_notMem hnot, indicator_of_notMem ha]
    · have hnot : (a, z) ∉ S := fun hc ↦ hzt hc.2.1
      rw [indicator_of_notMem hnot, Pi.zero_apply]
  have hK_slice_a : ∀ {a : ℝ}, 0 < a →
      (fun z : Spacetime3 ↦ K (a, z)) =
        (superlevelSlab u t₀ t₁ a).indicator
          (fun z : Spacetime3 ↦ a ^ (p - 2) * (stretchingRate u z * vorticityMag u z)) :=
    fun {a} ha ↦ by
      funext z
      dsimp only [K]
      by_cases hz : z ∈ superlevelSlab u t₀ t₁ a
      · have hmem : (a, z) ∈ S := ⟨ha, (mem_superlevelSlab_iff.mp hz).1,
          (mem_superlevelSlab_iff.mp hz).2⟩
        rw [indicator_of_mem hmem, indicator_of_mem hz]
      · have hnot : (a, z) ∉ S := fun hc ↦ hz (mem_superlevelSlab_iff.mpr ⟨hc.2.1, hc.2.2⟩)
        rw [indicator_of_notMem hnot, indicator_of_notMem hz]
  have h_z_int : ∀ z : Spacetime3, Integrable (fun a : ℝ ↦ K (a, z)) μ_a := fun z ↦ by
    rw [hK_slice_z z]
    split_ifs with hzt
    · have hF_nn : 0 ≤ vorticityMag u z := by rw [vorticityMag_def]; exact norm_nonneg _
      dsimp only [μ_a]
      rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
      exact (integrableOn_Ioo_rpow_sub_two_pb hp hF_nn).mul_const _
    · exact integrable_zero ℝ ℝ μ_a
  have h_z_val : ∀ z : Spacetime3, (∫ a : ℝ, K (a, z) ∂μ_a) =
      (spacetimeSlab t₀ t₁).indicator
        (fun z : Spacetime3 ↦ (1 / (p - 1)) * (stretchingRate u z * vorticityMag u z ^ p)) z :=
    fun z ↦ by
      rw [hK_slice_z z]
      split_ifs with hzt
      · have hF_nn : 0 ≤ vorticityMag u z := by rw [vorticityMag_def]; exact norm_nonneg _
        dsimp only [μ_a]
        rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr Ioo_subset_Ioi_self, integral_mul_const,
          integral_Ioo_rpow_sub_two_pb hp hF_nn,
          indicator_of_mem (mem_spacetimeSlab_iff.mpr hzt)]
        have hp_eq : vorticityMag u z ^ (p - 1) * vorticityMag u z = vorticityMag u z ^ p := by
          rcases eq_or_lt_of_le hF_nn with h0 | hp_z
          · rw [← h0, Real.zero_rpow (by linarith : p - 1 ≠ 0), zero_mul,
              Real.zero_rpow (by linarith : p ≠ 0)]
          · calc
              vorticityMag u z ^ (p - 1) * vorticityMag u z =
                  vorticityMag u z ^ (p - 1) * vorticityMag u z ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = vorticityMag u z ^ (p - 1 + 1) := (Real.rpow_add hp_z (p - 1) 1).symm
              _ = vorticityMag u z ^ p := by congr 1; ring
        calc
          vorticityMag u z ^ (p - 1) / (p - 1) * (stretchingRate u z * vorticityMag u z) =
              (1 / (p - 1)) * (stretchingRate u z *
                (vorticityMag u z ^ (p - 1) * vorticityMag u z)) := by ring
          _ = (1 / (p - 1)) * (stretchingRate u z * vorticityMag u z ^ p) := by rw [hp_eq]
      · simp [indicator_of_notMem (fun hc ↦ hzt (mem_spacetimeSlab_iff.mp hc))]
  have h_z_norm : ∀ z : Spacetime3, (∫ a : ℝ, ‖K (a, z)‖ ∂μ_a) =
      (spacetimeSlab t₀ t₁).indicator
        (fun z : Spacetime3 ↦
          (1 / (p - 1)) * ‖stretchingRate u z * vorticityMag u z ^ p‖) z := fun z ↦ by
    have hKz := hK_slice_z z
    simp_rw [congr_fun hKz]
    split_ifs with hzt
    · have hF_nn : 0 ≤ vorticityMag u z := by rw [vorticityMag_def]; exact norm_nonneg _
      have hnorm_ind : (fun a : ℝ ↦ ‖(Ioo 0 (vorticityMag u z)).indicator
          (fun b : ℝ ↦ b ^ (p - 2) * (stretchingRate u z * vorticityMag u z)) a‖) =
          (Ioo 0 (vorticityMag u z)).indicator
            (fun a : ℝ ↦ a ^ (p - 2) * ‖stretchingRate u z * vorticityMag u z‖) := by
        funext a
        by_cases ha : a ∈ Ioo 0 (vorticityMag u z)
        · rw [indicator_of_mem ha, indicator_of_mem ha, norm_mul,
            Real.norm_of_nonneg (Real.rpow_nonneg ha.1.le _)]
        · rw [indicator_of_notMem ha, indicator_of_notMem ha, norm_zero]
      dsimp only [μ_a]
      rw [hnorm_ind, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
        integral_mul_const, integral_Ioo_rpow_sub_two_pb hp hF_nn,
        indicator_of_mem (mem_spacetimeSlab_iff.mpr hzt)]
      have hp_eq : vorticityMag u z ^ (p - 1) * ‖stretchingRate u z * vorticityMag u z‖ =
          ‖stretchingRate u z * vorticityMag u z ^ p‖ := by
        rcases eq_or_lt_of_le hF_nn with h0 | hp_z
        · rw [← h0, Real.zero_rpow (by linarith : p - 1 ≠ 0), zero_mul,
            Real.zero_rpow (by linarith : p ≠ 0), mul_zero, norm_zero]
        · rw [norm_mul, norm_mul, Real.norm_of_nonneg hF_nn,
            Real.norm_of_nonneg (Real.rpow_nonneg hp_z.le _)]
          calc
            vorticityMag u z ^ (p - 1) * (‖stretchingRate u z‖ * vorticityMag u z) =
                ‖stretchingRate u z‖ *
                  (vorticityMag u z ^ (p - 1) * vorticityMag u z ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
            _ = ‖stretchingRate u z‖ * vorticityMag u z ^ (p - 1 + 1) := by
              rw [← Real.rpow_add hp_z]
            _ = ‖stretchingRate u z‖ * vorticityMag u z ^ p := by congr 2; ring
      calc
        vorticityMag u z ^ (p - 1) / (p - 1) * ‖stretchingRate u z * vorticityMag u z‖ =
            (1 / (p - 1)) *
              (vorticityMag u z ^ (p - 1) * ‖stretchingRate u z * vorticityMag u z‖) := by ring
        _ = (1 / (p - 1)) * ‖stretchingRate u z * vorticityMag u z ^ p‖ := by rw [hp_eq]
    · simp [indicator_of_notMem (fun hc ↦ hzt (mem_spacetimeSlab_iff.mp hc))]
  have hm_slab : MeasurableSet (spacetimeSlab t₀ t₁) := by
    rw [spacetimeSlab_def]; exact MeasurableSet.univ.prod measurableSet_Icc
  have hK_int : Integrable K (μ_a.prod volume) := by
    rw [integrable_prod_iff' hK_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall h_z_int, ?_⟩
    simp_rw [h_z_norm]
    have h_ind_in : IntegrableOn
        (fun z : Spacetime3 ↦ (1 / (p - 1)) * ‖stretchingRate u z * vorticityMag u z ^ p‖)
        (spacetimeSlab t₀ t₁) volume :=
      hstr_int.norm.const_mul (1 / (p - 1))
    exact IntegrableOn.integrable_indicator h_ind_in hm_slab
  have h_a_int : IntegrableOn (fun a : ℝ ↦ a ^ (p - 2) *
      ∫ z in superlevelSlab u t₀ t₁ a, stretchingRate u z * vorticityMag u z)
      (Ioi (0 : ℝ)) volume := by
    have h1 := hK_int.integral_prod_left
    refine h1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha ↦ ?_)
    dsimp only
    rw [hK_slice_a ha]
    have hm_sup : MeasurableSet (superlevelSlab u t₀ t₁ a) := by
      have heq : superlevelSlab u t₀ t₁ a = spacetimeSlab t₀ t₁ ∩ {z | a < vorticityMag u z} := by
        ext z; simp [superlevelSlab_def, spacetimeSlab_def]
      rw [heq]
      exact hm_slab.inter (isOpen_lt continuous_const hcont_f).measurableSet
    rw [integral_indicator hm_sup, integral_const_mul]
  refine ⟨h_a_int, ?_⟩
  have h_lhs : (∫ a : ℝ, (∫ z : Spacetime3, K (a, z)) ∂μ_a) =
      ∫ a in Ioi (0 : ℝ), a ^ (p - 2) *
        ∫ z in superlevelSlab u t₀ t₁ a, stretchingRate u z * vorticityMag u z := by
    refine setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ?_
    rw [hK_slice_a ha]
    have hm_sup : MeasurableSet (superlevelSlab u t₀ t₁ a) := by
      have heq : superlevelSlab u t₀ t₁ a = spacetimeSlab t₀ t₁ ∩ {z | a < vorticityMag u z} := by
        ext z; simp [superlevelSlab_def, spacetimeSlab_def]
      rw [heq]
      exact hm_slab.inter (isOpen_lt continuous_const hcont_f).measurableSet
    rw [integral_indicator hm_sup, integral_const_mul]
  rw [← h_lhs, ← integral_prod K hK_int, integral_prod_symm K hK_int]
  simp_rw [h_z_val]
  rw [integral_indicator hm_slab, integral_const_mul]

/-! ### 2. Classical finite-time $L^p$ vorticity balance -/

/-- **Classical finite-time $L^p$ vorticity balance (`\label{cor:classical-lp}` and
`\label{prop:appendix-lp}` for $p > 1$)**: equating the threshold layer-cake identity with the
Fubini evaluation of $\int_0^\infty a^{p-2}\widehat{Q}_I(a)\,da$
recovers
$$
  \frac{1}{p}\left[\int_{\mathbb{R}^3} f^p\,dx\right]_{t_0}^{t_1} +
  \nu\iint_I f^p|\nabla\xi|^2\,dx\,dt +
  \nu(p-1)\iint_I f^{p-2}|\nabla f|^2\,dx\,dt =
  \iint_I \alpha f^p\,dx\,dt.
$$ -/
theorem classical_lp_vorticity_balance {ν p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    {pres : Spacetime3 → ℝ} (hp : 1 < p) (hν : 0 < ν)
    (hns : IsSmoothNavierStokesOn ν t₀ t₁ u pres) (ht : t₀ ≤ t₁)
    (hdec : HasUniformVorticityDecayOn t₀ t₁ u)
    (hfin : dissipativeLayerCake ν p u t₀ t₁ ≠ ⊤)
    (hft₀ : Integrable (fun x : Vec3 ↦ vorticityMag u (x, t₀) ^ p) volume)
    (hft₁ : Integrable (fun x : Vec3 ↦ vorticityMag u (x, t₁) ^ p) volume)
    (hstr_int : IntegrableOn (fun z : Spacetime3 ↦ stretchingRate u z * vorticityMag u z ^ p)
      (spacetimeSlab t₀ t₁) volume) :
    (1 / p) * ((∫ x : Vec3, vorticityMag u (x, t₁) ^ p) -
        ∫ x : Vec3, vorticityMag u (x, t₀) ^ p) +
      ν * (∫ z in spacetimeSlab t₀ t₁,
        vorticityMag u z ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) z)) +
      ν * (p - 1) * (∫ z in spacetimeSlab t₀ t₁,
        vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) =
      ∫ z in spacetimeSlab t₀ t₁, stretchingRate u z * vorticityMag u z ^ p := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hu : ContDiff ℝ ∞ u := (isSmoothNavierStokesOn_iff.mp hns).1
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  obtain ⟨hint_str, hval_str⟩ := stretching_weighted_integral hp hu hstr_int
  obtain ⟨hint_t₁, hval_t₁⟩ := endpoint_weighted_integral hp hu2 hdec ⟨ht, le_rfl⟩ hft₁
  obtain ⟨hint_t₀, hval_t₀⟩ := endpoint_weighted_integral hp hu2 hdec ⟨le_rfl, ht⟩ hft₀
  have hwt_lhs : weightedThresholdReal p u t₀ t₁ =
      (1 / (p - 1)) * (∫ z in spacetimeSlab t₀ t₁, stretchingRate u z * vorticityMag u z ^ p) -
        (1 / (p * (p - 1))) * ((∫ x : Vec3, vorticityMag u (x, t₁) ^ p) -
          ∫ x : Vec3, vorticityMag u (x, t₀) ^ p) := by
    rw [weightedThresholdReal_def]
    have hcongr : EqOn (fun a : ℝ ↦ a ^ (p - 2) * thresholdFunctional u t₀ t₁ a)
        (fun a : ℝ ↦
          a ^ (p - 2) * (∫ z in superlevelSlab u t₀ t₁ a, stretchingRate u z * vorticityMag u z) -
          (a ^ (p - 2) * (∫ x : Vec3, posPart (vorticityMag u (x, t₁) - a)) -
            a ^ (p - 2) * (∫ x : Vec3, posPart (vorticityMag u (x, t₀) - a))))
        (Ioi (0 : ℝ)) := fun a _ ↦ by
      dsimp only
      rw [thresholdFunctional_def]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    have hint_diff : IntegrableOn (fun a : ℝ ↦
        (a ^ (p - 2) * ∫ x : Vec3, posPart (vorticityMag u (x, t₁) - a)) -
        a ^ (p - 2) * ∫ x : Vec3, posPart (vorticityMag u (x, t₀) - a))
        (Ioi (0 : ℝ)) volume := hint_t₁.sub hint_t₀
    rw [integral_sub hint_str hint_diff, integral_sub hint_t₁ hint_t₀,
      hval_str, hval_t₁, hval_t₀]
    ring
  have hwt_rhs := weightedThresholdReal_eq_dissipativeLayerCakeReal hp hν hns ht hdec hfin
  rw [hwt_lhs, dissipativeLayerCakeReal_def] at hwt_rhs
  have hmul := congr_arg (fun s : ℝ ↦ (p - 1) * s) hwt_rhs
  have h1 : (p - 1) * ((1 / (p - 1)) *
      (∫ z in spacetimeSlab t₀ t₁, stretchingRate u z * vorticityMag u z ^ p) -
      (1 / (p * (p - 1))) * ((∫ x : Vec3, vorticityMag u (x, t₁) ^ p) -
        ∫ x : Vec3, vorticityMag u (x, t₀) ^ p)) =
      (∫ z in spacetimeSlab t₀ t₁, stretchingRate u z * vorticityMag u z ^ p) -
        (1 / p) * ((∫ x : Vec3, vorticityMag u (x, t₁) ^ p) -
          ∫ x : Vec3, vorticityMag u (x, t₀) ^ p) := by
    field_simp [hp_pos.ne', hp1_pos.ne']
  have h2 : (p - 1) * ((ν / (p - 1)) * (∫ z in spacetimeSlab t₀ t₁,
        vorticityMag u z ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) z)) +
      ν * ∫ z in spacetimeSlab t₀ t₁,
        vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) =
      ν * (∫ z in spacetimeSlab t₀ t₁,
        vorticityMag u z ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) z)) +
      ν * (p - 1) * (∫ z in spacetimeSlab t₀ t₁,
        vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) := by
    field_simp [hp1_pos.ne']
  rw [h1, h2] at hmul
  linarith

/-! ### 3. Palinstrophy recombination at $p = 2$ -/

private lemma measurable_grad_vorticityMag_sq_pb {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    Measurable (fun z : Spacetime3 ↦ ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) := by
  have hvort_cd := contDiff_one_vorticity_pb hu
  have hcont_f := continuous_vorticityMag_pb hu
  have hopen : IsOpen {z : Spacetime3 | 0 < vorticityMag u z} := isOpen_lt continuous_const hcont_f
  have heq : (fun z : Spacetime3 ↦ ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) =
      fun z ↦ if z ∈ {w : Spacetime3 | 0 < vorticityMag u w} then
        ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 else 0 := funext fun z ↦ by
    simp only [mem_ofPred_eq]
    split_ifs with hp_z
    · rfl
    · have hf0 : vorticityMag u z = 0 :=
        le_antisymm (not_lt.mp hp_z) (by rw [vorticityMag_def]; exact norm_nonneg _)
      have hw0 : vorticity u (z.1, z.2) = 0 :=
        norm_eq_zero.mp (by rw [← vorticityMag_def]; exact hf0)
      have hfn : (fun y ↦ vorticityMag u (y, z.2)) = fun y ↦ ‖vorticity u (y, z.2)‖ :=
        funext fun y ↦ vorticityMag_def u (y, z.2)
      rw [hfn, gradient_norm_eq_zero_of_eq_zero (w := fun y ↦ vorticity u (y, z.2)) hw0,
        norm_zero, sq, mul_zero]
  rw [heq]
  refine measurable_ite_sp_pb (U := {w : Spacetime3 | 0 < vorticityMag u w}) hopen ?_
  have hf_cd_all : ∀ w ∈ {q : Spacetime3 | 0 < vorticityMag u q},
      ContDiffAt ℝ 1 (vorticityMag u) w := fun w hw ↦ by
    have hωw_ne : vorticity u w ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [← vorticityMag_def]; exact hw.ne')
    have heq2 : vorticityMag u = fun q : Spacetime3 ↦ (‖vorticity u q‖ ^ 2) ^ (1 / 2 : ℝ) := by
      ext q
      rw [vorticityMag_def, ← Real.rpow_natCast ‖vorticity u q‖ 2,
        ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    rw [heq2]
    have hnsq : ContDiff ℝ 1 (fun q : Spacetime3 ↦ ‖vorticity u q‖ ^ 2) := by
      rw [show (fun q : Spacetime3 ↦ ‖vorticity u q‖ ^ 2) =
          fun q ↦ ⟪vorticity u q, vorticity u q⟫ from
        funext fun q ↦ (real_inner_self_eq_norm_sq _).symm]
      exact hvort_cd.inner ℝ hvort_cd
    have hpos_sq : ‖vorticity u w‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hωw_ne)).ne'
    have hnsq_at : ContDiffAt ℝ 1 (fun q : Spacetime3 ↦ ‖vorticity u q‖ ^ 2) w := hnsq.contDiffAt
    exact hnsq_at.rpow contDiffAt_const hpos_sq
  refine hopen.continuousOn_iff.mpr fun z hz ↦ ?_
  have hf_cd := hf_cd_all z hz
  have hcomp_cont : ∀ j : Fin 3,
      ContinuousAt (fun w : Spacetime3 ↦ ∇ (fun y ↦ vorticityMag u (y, w.2)) w.1 j ^ 2) z :=
    fun j ↦ by
      have hev : (fun w : Spacetime3 ↦
          ∇ (fun y ↦ vorticityMag u (y, w.2)) w.1 j ^ 2) =ᶠ[𝓝 z]
          fun w ↦ (fderiv ℝ (vorticityMag u) w (single j 1, 0)) ^ 2 := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        rw [gradient_apply_eq_fderiv]
        have hc : HasFDerivAt (fun y : Vec3 ↦ (y, w.2))
            (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
          (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
        exact congr_arg (· ^ 2) (congr_arg (· (single j 1))
          ((((hf_cd_all w hw).differentiableAt one_ne_zero).hasFDerivAt).comp w.1 hc).fderiv)
      refine ContinuousAt.congr ?_ hev.symm
      exact (((hf_cd.fderiv_right (m := (0 : WithTop ℕ∞)) (by norm_num)).clm_apply
        contDiffAt_const).continuousAt).pow 2
  rw [show (fun w : Spacetime3 ↦ ‖∇ (fun y ↦ vorticityMag u (y, w.2)) w.1‖ ^ 2) =
      fun w ↦ ∑ j : Fin 3, ∇ (fun y ↦ vorticityMag u (y, w.2)) w.1 j ^ 2 from
    funext fun _ ↦ by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]]
  simp only [Fin.sum_univ_three]
  exact ((hcomp_cont 0).fun_add (hcomp_cont 1)).fun_add (hcomp_cont 2)

private lemma measurable_sq_mul_velGradNormSq_dir_pb {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    Measurable (fun z : Spacetime3 ↦
      vorticityMag u z ^ 2 * velGradNormSq (spatialVelGrad (vorticityDir u) z)) := by
  have hvort_cd := contDiff_one_vorticity_pb hu
  have hcont_f := continuous_vorticityMag_pb hu
  have hopen : IsOpen {z : Spacetime3 | 0 < vorticityMag u z} := isOpen_lt continuous_const hcont_f
  have heq : (fun z : Spacetime3 ↦
      vorticityMag u z ^ 2 * velGradNormSq (spatialVelGrad (vorticityDir u) z)) =
      fun z ↦ if z ∈ {w : Spacetime3 | 0 < vorticityMag u w} then
        vorticityMag u z ^ 2 * velGradNormSq (spatialVelGrad (vorticityDir u) z)
      else 0 := funext fun z ↦ by
    simp only [mem_ofPred_eq]
    split_ifs with hp_z
    · rfl
    · have hf0 : vorticityMag u z = 0 :=
        le_antisymm (not_lt.mp hp_z) (by rw [vorticityMag_def]; exact norm_nonneg _)
      rw [hf0, sq, zero_mul, zero_mul]
  rw [heq]
  refine measurable_ite_sp_pb (U := {w : Spacetime3 | 0 < vorticityMag u w}) hopen ?_
  have hdir_cd_all : ∀ w ∈ {q : Spacetime3 | 0 < vorticityMag u q},
      ContDiffAt ℝ 1 (vorticityDir u) w := fun w hw ↦ by
    have hωw_ne : vorticity u w ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [← vorticityMag_def]; exact hw.ne')
    have heq2 : vorticityDir u = fun q : Spacetime3 ↦
        (‖vorticity u q‖ ^ 2) ^ (-(1 / 2 : ℝ)) • vorticity u q := by
      ext q
      rcases eq_or_lt_of_le (norm_nonneg (vorticity u q)) with h0 | hp_q
      · have hq0 : vorticity u q = 0 := norm_eq_zero.mp h0.symm
        simp [vorticityDir_def, hq0]
      · have hpow : (‖vorticity u q‖ ^ 2) ^ (-(1 / 2 : ℝ)) = ‖vorticity u q‖⁻¹ := by
          rw [← Real.rpow_natCast ‖vorticity u q‖ 2, ← Real.rpow_mul hp_q.le,
            show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        rw [vorticityDir_def, vorticityMag_def, hpow]
    rw [heq2]
    have hnsq : ContDiff ℝ 1 (fun q : Spacetime3 ↦ ‖vorticity u q‖ ^ 2) := by
      rw [show (fun q : Spacetime3 ↦ ‖vorticity u q‖ ^ 2) =
          fun q ↦ ⟪vorticity u q, vorticity u q⟫ from
        funext fun q ↦ (real_inner_self_eq_norm_sq _).symm]
      exact hvort_cd.inner ℝ hvort_cd
    have hpos_sq : ‖vorticity u w‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hωw_ne)).ne'
    have hnsq_at : ContDiffAt ℝ 1 (fun q : Spacetime3 ↦ ‖vorticity u q‖ ^ 2) w := hnsq.contDiffAt
    have hvort_at : ContDiffAt ℝ 1 (vorticity u) w := hvort_cd.contDiffAt
    exact (hnsq_at.rpow contDiffAt_const hpos_sq).smul hvort_at
  refine (hcont_f.continuousOn.pow 2).mul (hopen.continuousOn_iff.mpr fun z hz ↦ ?_)
  have hdir_cd := hdir_cd_all z hz
  have hcomp_cont : ∀ (i j : Fin 3),
      ContinuousAt (fun w : Spacetime3 ↦ spatialVelGrad (vorticityDir u) w i j ^ 2) z :=
    fun i j ↦ by
      have hev : (fun w : Spacetime3 ↦ spatialVelGrad (vorticityDir u) w i j ^ 2) =ᶠ[𝓝 z]
          fun w ↦ (fderiv ℝ (fun q : Spacetime3 ↦ vorticityDir u q i) w (single j 1, 0)) ^ 2 := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        rw [spatialVelGrad_apply, gradient_apply_eq_fderiv]
        have hc : HasFDerivAt (fun y : Vec3 ↦ (y, w.2))
            (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
          (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
        have hpi : ContDiffAt ℝ 1 (fun q : Spacetime3 ↦ vorticityDir u q i) w :=
          (proj i : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp w (hdir_cd_all w hw)
        exact congr_arg (· ^ 2) (congr_arg (· (single j 1))
          (((hpi.differentiableAt one_ne_zero).hasFDerivAt).comp w.1 hc).fderiv)
      refine ContinuousAt.congr ?_ hev.symm
      have hpi_z : ContDiffAt ℝ 1 (fun q : Spacetime3 ↦ vorticityDir u q i) z :=
        (proj i : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp z hdir_cd
      exact (((hpi_z.fderiv_right (m := (0 : WithTop ℕ∞)) (by norm_num)).clm_apply
        contDiffAt_const).continuousAt).pow 2
  rw [show (fun w : Spacetime3 ↦ velGradNormSq (spatialVelGrad (vorticityDir u) w)) =
      fun w ↦ ∑ i : Fin 3, ∑ j : Fin 3, spatialVelGrad (vorticityDir u) w i j ^ 2 from
    funext fun _ ↦ velGradNormSq_apply _]
  simp only [Fin.sum_univ_three]
  exact ((((hcomp_cont 0 0).fun_add (hcomp_cont 0 1)).fun_add (hcomp_cont 0 2)).fun_add
    (((hcomp_cont 1 0).fun_add (hcomp_cont 1 1)).fun_add (hcomp_cont 1 2))).fun_add
    (((hcomp_cont 2 0).fun_add (hcomp_cont 2 1)).fun_add (hcomp_cont 2 2))

private lemma ae_spacetime_velGradNormSq_vorticity_eq {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) :
    ∀ᵐ z : Spacetime3 ∂volume,
      velGradNormSq (spatialVelGrad (vorticity u) z) =
        ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 +
          vorticityMag u z ^ 2 * velGradNormSq (spatialVelGrad (vorticityDir u) z) := by
  have hvort_cd := contDiff_one_vorticity_pb hu
  let E : Set Spacetime3 := {z : Spacetime3 |
    velGradNormSq (spatialVelGrad (vorticity u) z) ≠
      ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 +
        vorticityMag u z ^ 2 * velGradNormSq (spatialVelGrad (vorticityDir u) z)}
  have hE_meas : MeasurableSet E := by
    have hm_lhs : Measurable (fun z : Spacetime3 ↦
        velGradNormSq (spatialVelGrad (vorticity u) z)) := by
      rw [show (fun w : Spacetime3 ↦ velGradNormSq (spatialVelGrad (vorticity u) w)) =
          fun w ↦ ∑ i : Fin 3, ∑ j : Fin 3, spatialVelGrad (vorticity u) w i j ^ 2 from
        funext fun _ ↦ velGradNormSq_apply _]
      refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
      have heq3 : (fun w : Spacetime3 ↦ spatialVelGrad (vorticity u) w i j ^ 2) =
          fun w ↦ fderiv ℝ (fun q : Spacetime3 ↦ vorticity u q i) w (single j 1, 0) ^ 2 :=
        funext fun w ↦ by
          rw [spatialVelGrad_apply, gradient_apply_eq_fderiv]
          have hc : HasFDerivAt (fun y : Vec3 ↦ (y, w.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
            (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
          exact congr_arg (· ^ 2) (congr_arg (· (single j 1))
            (((((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hvort_cd).differentiable
              one_ne_zero w).hasFDerivAt).comp w.1 hc).fderiv)
      rw [heq3]
      exact ((((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hvort_cd).fderiv_right (m := 0)
        (by norm_num)).clm_apply contDiff_const).continuous.measurable.pow_const 2
    have hE_eq : E = {z : Spacetime3 |
        velGradNormSq (spatialVelGrad (vorticity u) z) -
          (‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 +
            vorticityMag u z ^ 2 * velGradNormSq (spatialVelGrad (vorticityDir u) z)) ≠ 0} := by
      ext z; simp [E, sub_ne_zero]
    rw [hE_eq]
    exact ((measurableSet_singleton (0 : ℝ)).preimage (hm_lhs.sub
      ((measurable_grad_vorticityMag_sq_pb hu).add
        (measurable_sq_mul_velGradNormSq_dir_pb hu)))).compl
  rw [ae_iff]
  change volume E = 0
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hE_meas]
  have hslice_zero : ∀ t : ℝ, volume ((fun x : Vec3 ↦ (x, t)) ⁻¹' E) = 0 := fun t ↦ by
    have hωt : ContDiff ℝ 1 (fun x : Vec3 ↦ vorticity u (x, t)) :=
      hvort_cd.comp (contDiff_id.prodMk contDiff_const)
    have h_eq_set : ((fun x : Vec3 ↦ (x, t)) ⁻¹' E) = {x : Vec3 | ¬ (x, t) ∉ E} := by
      ext x; simp
    rw [h_eq_set, ← ae_iff]
    filter_upwards [ae_velGradNormSq_eq_grad_norm_sq_add_dir_sq hωt] with x hx
    simpa [E, spatialVelGrad_eq_spatialGradVec, vorticityMag_def, vorticityDir_def,
      vorticityDirVec_def] using hx
  simp_rw [hslice_zero]
  simp

private lemma integral_grad_sq_add_dir_sq_eq_palinstrophy {t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u)
    (hpal_int : IntegrableOn (fun z : Spacetime3 ↦ velGradNormSq (spatialVelGrad (vorticity u) z))
      (spacetimeSlab t₀ t₁) volume) :
    (∫ z in spacetimeSlab t₀ t₁,
        vorticityMag u z ^ 2 * velGradNormSq (spatialVelGrad (vorticityDir u) z)) +
      (∫ z in spacetimeSlab t₀ t₁, ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) =
      ∫ z in spacetimeSlab t₀ t₁, velGradNormSq (spatialVelGrad (vorticity u) z) := by
  have h_sum_int : IntegrableOn (fun z : Spacetime3 ↦
      ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 +
        vorticityMag u z ^ 2 * velGradNormSq (spatialVelGrad (vorticityDir u) z))
      (spacetimeSlab t₀ t₁) volume :=
    hpal_int.congr_fun_ae (ae_restrict_of_ae (ae_spacetime_velGradNormSq_vorticity_eq hu))
  have h_amp_int : IntegrableOn (fun z : Spacetime3 ↦
      ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) (spacetimeSlab t₀ t₁) volume :=
    h_sum_int.mono' (measurable_grad_vorticityMag_sq_pb hu).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (velGradNormSq_nonneg _)))
  have h_dir_int : IntegrableOn (fun z : Spacetime3 ↦
      vorticityMag u z ^ 2 * velGradNormSq (spatialVelGrad (vorticityDir u) z))
      (spacetimeSlab t₀ t₁) volume :=
    h_sum_int.mono' (measurable_sq_mul_velGradNormSq_dir_pb hu).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (velGradNormSq_nonneg _))]
        exact le_add_of_nonneg_left (sq_nonneg _))
  rw [add_comm, ← integral_add h_amp_int h_dir_int]
  exact integral_congr_ae (ae_restrict_of_ae
    ((ae_spacetime_velGradNormSq_vorticity_eq hu).mono fun _ h ↦ h.symm))

/-- **Palinstrophy recombination for the dissipative layer-cake functional at $p = 2$**:
for every $C^2$ velocity field $u$ and viscosity $\nu \in \mathbb{R}$,
$\widehat{\mathfrak{Q}}_{2,I}^{\mathrm{diss}} =
\nu \iint_I \|\nabla\omega\|_{\mathrm{HS}}^2\,dx\,dt$ in $[0, \infty]$. -/
theorem dissipativeLayerCake_two_eq {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) :
    dissipativeLayerCake ν 2 u t₀ t₁ =
      ENNReal.ofReal ν * ∫⁻ z in spacetimeSlab t₀ t₁,
        ENNReal.ofReal (velGradNormSq (spatialVelGrad (vorticity u) z)) := by
  rw [dissipativeLayerCake_def,
    show (2 : ℝ) - 1 = 1 by norm_num, div_one,
    show (2 : ℝ) - 2 = 0 by norm_num]
  simp only [Real.rpow_two, Real.rpow_zero, one_mul]
  have hm_dir : AEMeasurable (fun z : Spacetime3 ↦
      ENNReal.ofReal
        (vorticityMag u z ^ 2 *
          velGradNormSq (spatialVelGrad (vorticityDir u) z)))
      (volume.restrict (spacetimeSlab t₀ t₁)) :=
    (ENNReal.measurable_ofReal.comp
      (measurable_sq_mul_velGradNormSq_dir_pb hu)).aemeasurable
  rw [← mul_add, ← lintegral_add_left' hm_dir]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_spacetime_velGradNormSq_vorticity_eq hu)] with z hz
  rw [hz, add_comm, ENNReal.ofReal_add (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (velGradNormSq_nonneg _))]

/-- **Palinstrophy recombination (`\label{cor:pal}` in $[0, \infty]$)**: at $p = 2$,
$\widehat{\mathfrak{Q}}_{2,I} = \int_0^\infty \widehat{Q}_I(a)\,da =
\nu \iint_I \|\nabla\omega\|_{\mathrm{HS}}^2\,dx\,dt$. -/
theorem weightedThresholdIntegral_two_eq {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    {pres : Spacetime3 → ℝ} (hν : 0 ≤ ν) (hns : IsSmoothNavierStokesOn ν t₀ t₁ u pres)
    (ht : t₀ ≤ t₁) (hdec : HasUniformVorticityDecayOn t₀ t₁ u) :
    weightedThresholdIntegral 2 u t₀ t₁ =
      ENNReal.ofReal ν * ∫⁻ z in spacetimeSlab t₀ t₁,
        ENNReal.ofReal (velGradNormSq (spatialVelGrad (vorticity u) z)) := by
  have hu : ContDiff ℝ ∞ u := (isSmoothNavierStokesOn_iff.mp hns).1
  rw [weightedThresholdIntegral_eq_dissipativeLayerCake (by norm_num) hν hns ht hdec,
    dissipativeLayerCake_two_eq (hu.of_le (by simp))]

/-- **Palinstrophy recombination (`\label{cor:pal}` in $\mathbb{R}$)**: when $\nu > 0$ and the
spacetime palinstrophy $\iint_I \|\nabla\omega\|_{\mathrm{HS}}^2\,dx\,dt$ is finite,
$\int_0^\infty \widehat{Q}_I(a)\,da = \nu \iint_I \|\nabla\omega\|_{\mathrm{HS}}^2\,dx\,dt$. -/
theorem weightedThresholdReal_two_eq {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    {pres : Spacetime3 → ℝ} (hν : 0 < ν) (hns : IsSmoothNavierStokesOn ν t₀ t₁ u pres)
    (ht : t₀ ≤ t₁) (hdec : HasUniformVorticityDecayOn t₀ t₁ u)
    (hpal_int : IntegrableOn (fun z : Spacetime3 ↦ velGradNormSq (spatialVelGrad (vorticity u) z))
      (spacetimeSlab t₀ t₁) volume) :
    weightedThresholdReal 2 u t₀ t₁ =
      ν * ∫ z in spacetimeSlab t₀ t₁, velGradNormSq (spatialVelGrad (vorticity u) z) := by
  have hu : ContDiff ℝ ∞ u := (isSmoothNavierStokesOn_iff.mp hns).1
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hfin : dissipativeLayerCake ν 2 u t₀ t₁ ≠ ⊤ := by
    rw [dissipativeLayerCake_two_eq hu2]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have hlt := hpal_int.2
    rw [hasFiniteIntegral_def] at hlt
    have heq : (∫⁻ z in spacetimeSlab t₀ t₁,
        ENNReal.ofReal (velGradNormSq (spatialVelGrad (vorticity u) z))) =
        ∫⁻ z in spacetimeSlab t₀ t₁,
          ‖velGradNormSq (spatialVelGrad (vorticity u) z)‖ₑ :=
      lintegral_congr fun z ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (velGradNormSq_nonneg _)]
    rw [heq]; exact hlt.ne
  rw [weightedThresholdReal_eq_dissipativeLayerCakeReal (by norm_num) hν hns ht hdec hfin,
    dissipativeLayerCakeReal_def,
    show (2 : ℝ) - 1 = 1 by norm_num, div_one,
    show (2 : ℝ) - 2 = 0 by norm_num]
  simp only [Real.rpow_two, Real.rpow_zero, one_mul]
  rw [← mul_add, integral_grad_sq_add_dir_sq_eq_palinstrophy hu2 hpal_int]

/-! ### 4. Combined critical root bounds and parabolic scaling -/

/-- **Two-sided $H^1$ comparison at the critical exponent $p = 3/2$ (`\label{prop:root}` in
$[0, \infty]$)**: for $Z = f^{-1/4}\omega = \mathrm{nonlinearVorticityRoot}\,(3/2)\,u$,
$\frac{16\nu}{9}\iint_{\{f>0\}} \|\nabla Z\|_{\mathrm{HS}}^2 \le \widehat{\mathfrak{Q}}_{3/2,I}
\le 2\nu\iint_{\{f>0\}} \|\nabla Z\|_{\mathrm{HS}}^2$. -/
theorem weightedThresholdIntegral_three_halves_bounds {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    {pres : Spacetime3 → ℝ} (hν : 0 ≤ ν) (hns : IsSmoothNavierStokesOn ν t₀ t₁ u pres)
    (ht : t₀ ≤ t₁) (hdec : HasUniformVorticityDecayOn t₀ t₁ u) :
    ENNReal.ofReal (16 * ν / 9) * (∫⁻ z in superlevelSlab u t₀ t₁ 0,
        ENNReal.ofReal (velGradNormSq (spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) z))) ≤
      weightedThresholdIntegral (3 / 2) u t₀ t₁ ∧
    weightedThresholdIntegral (3 / 2) u t₀ t₁ ≤
      ENNReal.ofReal (2 * ν) * ∫⁻ z in superlevelSlab u t₀ t₁ 0,
        ENNReal.ofReal (velGradNormSq (spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) z)) := by
  have hu : ContDiff ℝ ∞ u := (isSmoothNavierStokesOn_iff.mp hns).1
  rw [weightedThresholdIntegral_eq_dissipativeLayerCake (by norm_num) hν hns ht hdec]
  exact dissipativeLayerCake_three_halves_bounds hν (hu.of_le (by simp))

/-- **Two-sided $H^1$ comparison at $p = 3/2$ (`\label{prop:root}` in $\mathbb{R}$)**:
$\frac{16\nu}{9}\iint_{\{f>0\}} \|\nabla Z\|_{\mathrm{HS}}^2 \le
\int_0^\infty a^{-1/2}\widehat{Q}_I(a)\,da \le
2\nu\iint_{\{f>0\}} \|\nabla Z\|_{\mathrm{HS}}^2$. -/
theorem weightedThresholdReal_three_halves_bounds {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    {pres : Spacetime3 → ℝ} (hν : 0 < ν) (hns : IsSmoothNavierStokesOn ν t₀ t₁ u pres)
    (ht : t₀ ≤ t₁) (hdec : HasUniformVorticityDecayOn t₀ t₁ u)
    (hfin : dissipativeLayerCake ν (3 / 2) u t₀ t₁ ≠ ⊤) :
    (16 * ν / 9) * (∫ z in superlevelSlab u t₀ t₁ 0,
        velGradNormSq (spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) z)) ≤
      weightedThresholdReal (3 / 2) u t₀ t₁ ∧
    weightedThresholdReal (3 / 2) u t₀ t₁ ≤
      (2 * ν) * ∫ z in superlevelSlab u t₀ t₁ 0,
        velGradNormSq (spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) z) := by
  have hu : ContDiff ℝ ∞ u := (isSmoothNavierStokesOn_iff.mp hns).1
  rw [weightedThresholdReal_eq_dissipativeLayerCakeReal (by norm_num) hν hns ht hdec hfin]
  exact dissipativeLayerCakeReal_three_halves_bounds hν (hu.of_le (by simp)) hfin

private lemma hasUniformVorticityDecayOn_rescaledVel {r : ℝ} (hr : 0 < r) (x₀ : Vec3)
    {t₀ ta tb : ℝ} {u : Spacetime3 → Vec3}
    (hdec : HasUniformVorticityDecayOn (t₀ + r ^ 2 * ta) (t₀ + r ^ 2 * tb) u) :
    HasUniformVorticityDecayOn ta tb (rescaledVel r x₀ t₀ u) := by
  rw [hasUniformVorticityDecayOn_iff] at hdec ⊢
  intro ε hε
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  obtain ⟨R₀, _, hR₀⟩ := hdec (ε / r ^ 2) (div_pos hε hr2_pos)
  refine ⟨(R₀ + ‖x₀‖) / r, by positivity, fun x hx t ht ↦ ?_⟩
  rw [div_le_iff₀ hr] at hx
  have hnorm_ge : R₀ ≤ ‖x₀ + r • x‖ := by
    have htri : ‖r • x‖ ≤ ‖x₀ + r • x‖ + ‖x₀‖ := by
      simpa [sub_eq_add_neg] using norm_sub_le (x₀ + r • x) x₀
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_comm] at htri
    linarith
  have ht' : t₀ + r ^ 2 * t ∈ Icc (t₀ + r ^ 2 * ta) (t₀ + r ^ 2 * tb) :=
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  rw [vorticityMag_rescaledVel_eq]
  calc
    r ^ 2 * vorticityMag u (x₀ + r • x, t₀ + r ^ 2 * t) ≤ r ^ 2 * (ε / r ^ 2) :=
      mul_le_mul_of_nonneg_left (hR₀ _ hnorm_ge _ ht') hr2_pos.le
    _ = ε := mul_div_cancel₀ ε hr2_pos.ne'

/-- **Parabolic scaling law for $\widehat{\mathfrak{Q}}_{p,I}$**:
under $u_r(x, t) = r\,u(x_0 + r x, t_0 + r^2 t)$ ($r > 0$),
$\widehat{\mathfrak{Q}}_p[u_r; [t_a, t_b]] =
r^{2p - 3} \widehat{\mathfrak{Q}}_p[u; [t_0 + r^2 t_a, t_0 + r^2 t_b]]$. -/
theorem weightedThresholdIntegral_rescaledVel {ν p r : ℝ} {u : Spacetime3 → Vec3}
    {pres : Spacetime3 → ℝ} (hp : 1 < p) (hν : 0 ≤ ν) (hr : 0 < r)
    (x₀ : Vec3) (t₀ ta tb : ℝ) (hta : ta ≤ tb)
    (hns : IsSmoothNavierStokesOn ν (t₀ + r ^ 2 * ta) (t₀ + r ^ 2 * tb) u pres)
    (hdec : HasUniformVorticityDecayOn (t₀ + r ^ 2 * ta) (t₀ + r ^ 2 * tb) u) :
    weightedThresholdIntegral p (rescaledVel r x₀ t₀ u) ta tb =
      ENNReal.ofReal (r ^ (2 * p - 3)) *
        weightedThresholdIntegral p u (t₀ + r ^ 2 * ta) (t₀ + r ^ 2 * tb) := by
  have hu : ContDiff ℝ ∞ u := (isSmoothNavierStokesOn_iff.mp hns).1
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hta' : t₀ + r ^ 2 * ta ≤ t₀ + r ^ 2 * tb := by nlinarith
  let Q : ThresholdPacket := ⟨x₀, t₀, r⟩
  have hns_r : IsSmoothNavierStokesOn ν ta tb (rescaledVel r x₀ t₀ u) (packetPress Q pres) := by
    have h1 := isSmoothNavierStokesOn_packetVel hns Q hr
    have h_a : ((t₀ + r ^ 2 * ta) - Q.time) / Q.scale ^ 2 = ta := by
      dsimp [Q]; field_simp [hr2_pos.ne']; ring
    have h_b : ((t₀ + r ^ 2 * tb) - Q.time) / Q.scale ^ 2 = tb := by
      dsimp [Q]; field_simp [hr2_pos.ne']; ring
    rw [h_a, h_b] at h1
    exact h1
  have hdec_r : HasUniformVorticityDecayOn ta tb (rescaledVel r x₀ t₀ u) :=
    hasUniformVorticityDecayOn_rescaledVel hr x₀ hdec
  rw [weightedThresholdIntegral_eq_dissipativeLayerCake hp hν hns_r hta hdec_r,
    weightedThresholdIntegral_eq_dissipativeLayerCake hp hν hns hta' hdec,
    dissipativeLayerCake_rescaledVel hp hr x₀ t₀ ta tb (hu.of_le (by simp))]

/-! ### 5. Appendix A enstrophy–palinstrophy balance (`\label{prop:appendix-lp}` at $p = 2$) -/

/-- **Enstrophy–palinstrophy identity (`\label{prop:appendix-lp}` at $p = 2$)**: combining the
$p = 2$ classical balance (`classical_lp_vorticity_balance`) with palinstrophy recombination
yields
$$
  \frac{1}{2}\left[\int_{\mathbb{R}^3} \|\omega\|^2\,dx\right]_{t_0}^{t_1} +
  \nu \iint_I \|\nabla\omega\|_{\mathrm{HS}}^2\,dx\,dt =
  \iint_I \alpha \|\omega\|^2\,dx\,dt.
$$ -/
theorem enstrophy_palinstrophy_balance {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    {pres : Spacetime3 → ℝ} (hν : 0 < ν)
    (hns : IsSmoothNavierStokesOn ν t₀ t₁ u pres) (ht : t₀ ≤ t₁)
    (hdec : HasUniformVorticityDecayOn t₀ t₁ u)
    (hpal_int : IntegrableOn (fun z : Spacetime3 ↦ velGradNormSq (spatialVelGrad (vorticity u) z))
      (spacetimeSlab t₀ t₁) volume)
    (hωt₀ : Integrable (fun x : Vec3 ↦ ‖vorticity u (x, t₀)‖ ^ 2) volume)
    (hωt₁ : Integrable (fun x : Vec3 ↦ ‖vorticity u (x, t₁)‖ ^ 2) volume)
    (hstr_int : IntegrableOn (fun z : Spacetime3 ↦ stretchingRate u z * ‖vorticity u z‖ ^ 2)
      (spacetimeSlab t₀ t₁) volume) :
    (1 / 2 : ℝ) * ((∫ x : Vec3, ‖vorticity u (x, t₁)‖ ^ 2) -
        ∫ x : Vec3, ‖vorticity u (x, t₀)‖ ^ 2) +
      ν * ∫ z in spacetimeSlab t₀ t₁, velGradNormSq (spatialVelGrad (vorticity u) z) =
      ∫ z in spacetimeSlab t₀ t₁, stretchingRate u z * ‖vorticity u z‖ ^ 2 := by
  have hu : ContDiff ℝ ∞ u := (isSmoothNavierStokesOn_iff.mp hns).1
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hfin : dissipativeLayerCake ν 2 u t₀ t₁ ≠ ⊤ := by
    rw [dissipativeLayerCake_two_eq hu2]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have hlt := hpal_int.2
    rw [hasFiniteIntegral_def] at hlt
    have heq : (∫⁻ z in spacetimeSlab t₀ t₁,
        ENNReal.ofReal (velGradNormSq (spatialVelGrad (vorticity u) z))) =
        ∫⁻ z in spacetimeSlab t₀ t₁,
          ‖velGradNormSq (spatialVelGrad (vorticity u) z)‖ₑ :=
      lintegral_congr fun z ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (velGradNormSq_nonneg _)]
    rw [heq]; exact hlt.ne
  have hft₀ : Integrable (fun x : Vec3 ↦ vorticityMag u (x, t₀) ^ (2 : ℝ)) volume := by
    simpa [vorticityMag_def] using hωt₀
  have hft₁ : Integrable (fun x : Vec3 ↦ vorticityMag u (x, t₁) ^ (2 : ℝ)) volume := by
    simpa [vorticityMag_def] using hωt₁
  have hstr_rpow : IntegrableOn
      (fun z : Spacetime3 ↦ stretchingRate u z * vorticityMag u z ^ (2 : ℝ))
      (spacetimeSlab t₀ t₁) volume := by
    simpa [vorticityMag_def] using hstr_int
  have hbal := classical_lp_vorticity_balance (by norm_num : (1 : ℝ) < 2) hν hns ht hdec hfin
    hft₀ hft₁ hstr_rpow
  simp only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num,
    show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero, one_mul, mul_one] at hbal
  have hrecomb := integral_grad_sq_add_dir_sq_eq_palinstrophy hu2 hpal_int
  have hrecomb_mul := congr_arg (fun s : ℝ ↦ ν * s) hrecomb
  simp only [vorticityMag_def] at hbal hrecomb_mul ⊢
  linarith

end Papers.arxiv_2605_01873
