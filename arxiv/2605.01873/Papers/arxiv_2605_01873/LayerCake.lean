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
public import Papers.arxiv_2605_01873.NonlinearRoot
public import Papers.arxiv_2605_01873.ThresholdIdentity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.Coarea.Integral
import TauCeti.MeasureTheory.Function.Coarea.Real

/-!
# Weighted Threshold Layer-Cake Reconstruction

Formalizes Section 3.1–3.2 of `arXiv:2605.01873v3`:
for every $p > 1$, $\nu > 0$, and smooth divergence-free velocity field $u$ on $[t_0, t_1]$
($t_0 \le t_1$),
$$
  \widehat{\mathfrak{Q}}_{p,I} = \int_0^\infty a^{p-2} \widehat{Q}_I(a)\,da =
  \frac{\nu}{p-1}\iint_I f^p|\nabla\xi|^2\,dx\,dt + \nu\iint_I f^{p-2}|\nabla f|^2\,dx\,dt
$$
in $[0,\infty]$ (`weightedThresholdIntegral_eq_dissipativeLayerCake`), and in $\mathbb{R}$ when
$\widehat{\mathfrak{Q}}_{p,I}^{\mathrm{diss}} < \infty$
(`weightedThresholdReal_eq_dissipativeLayerCakeReal`).

## Main declarations
* `weightedThresholdIntegral_eq_dissipativeLayerCake`,
  `weightedThresholdReal_eq_dissipativeLayerCakeReal`

## Source correspondence
* `\label{thm:layercake}` — `weightedThresholdIntegral_eq_dissipativeLayerCake`,
  `weightedThresholdReal_eq_dissipativeLayerCakeReal`

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2605_01873

open EuclideanSpace IncompressibleNavierStokes MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal Gradient Laplacian NNReal RealInnerProductSpace Topology

/-! ### 1. One-dimensional power integrals and measurability helpers -/

private lemma measurable_ite_lc {U : Set Spacetime3} [DecidablePred (· ∈ U)]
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

private lemma integral_Ioo_rpow_sub_two {p F : ℝ} (hp : 1 < p) (hF : 0 ≤ F) :
    ∫ a in Ioo 0 F, a ^ (p - 2) = F ^ (p - 1) / (p - 1) := by
  rcases eq_or_lt_of_le hF with rfl | hF_pos
  · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hF_pos.le,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 2))]
    have hp1 : p - 2 + 1 = p - 1 := by ring
    rw [hp1, Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero]

private lemma lintegral_Ioo_rpow_sub_two {p F : ℝ} (hp : 1 < p) (hF : 0 ≤ F) :
    ∫⁻ a in Ioo 0 F, ENNReal.ofReal (a ^ (p - 2)) =
      ENNReal.ofReal (F ^ (p - 1) / (p - 1)) := by
  rcases eq_or_lt_of_le hF with rfl | hF_pos
  · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · have hint : IntegrableOn (fun a : ℝ ↦ a ^ (p - 2)) (Ioo 0 F) volume := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le hF_pos.le]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < p - 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioo fun a ha ↦ Real.rpow_nonneg ha.1.le _),
      integral_Ioo_rpow_sub_two hp hF]

private lemma integral_Ioo_rpow_sub_two_mul_sub {p F : ℝ} (hp : 1 < p) (hF : 0 ≤ F) :
    ∫ a in Ioo 0 F, a ^ (p - 2) * (F - a) = F ^ p / (p * (p - 1)) := by
  rcases eq_or_lt_of_le hF with rfl | hF_pos
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have hp_pos : 0 < p := by linarith
    have hp1_pos : 0 < p - 1 := by linarith
    have hint1 : IntegrableOn (fun a : ℝ ↦ F * a ^ (p - 2)) (Ioo 0 F) volume := by
      have h0 : IntegrableOn (fun a : ℝ ↦ a ^ (p - 2)) (Ioo 0 F) volume := by
        rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
          ← intervalIntegrable_iff_integrableOn_Ioc_of_le hF_pos.le]
        exact intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < p - 2)
      exact h0.const_mul F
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
      integral_const_mul, integral_Ioo_rpow_sub_two hp hF, h_int2]
    field_simp [hp_pos.ne', hp1_pos.ne']
    have hFp : F * p * F ^ (p - 1) = p * F ^ p := by
      calc
        F * p * F ^ (p - 1) = p * (F ^ (p - 1) * F ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = p * F ^ (p - 1 + 1) := by rw [← Real.rpow_add hF_pos]
        _ = p * F ^ p := by congr 2; ring
    rw [hFp]; ring

private lemma lintegral_Ioo_rpow_sub_two_mul_sub {p F : ℝ} (hp : 1 < p) (hF : 0 ≤ F) :
    ∫⁻ a in Ioo 0 F, ENNReal.ofReal (a ^ (p - 2) * (F - a)) =
      ENNReal.ofReal (F ^ p / (p * (p - 1))) := by
  rcases eq_or_lt_of_le hF with rfl | hF_pos
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have hint : IntegrableOn (fun a : ℝ ↦ a ^ (p - 2) * (F - a)) (Ioo 0 F) volume := by
      have hint1 : IntegrableOn (fun a : ℝ ↦ F * a ^ (p - 2)) (Ioo 0 F) volume := by
        have h0 : IntegrableOn (fun a : ℝ ↦ a ^ (p - 2)) (Ioo 0 F) volume := by
          rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
            ← intervalIntegrable_iff_integrableOn_Ioc_of_le hF_pos.le]
          exact intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < p - 2)
        exact h0.const_mul F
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
      integral_Ioo_rpow_sub_two_mul_sub hp hF]

private lemma contDiff_one_vorticity_aux {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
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

private lemma continuous_vorticityMag_aux {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    Continuous (vorticityMag u) := by
  rw [show vorticityMag u = fun z ↦ ‖vorticity u z‖ from funext (vorticityMag_def u)]
  exact (contDiff_one_vorticity_aux hu).continuous.norm

private lemma continuousOn_spatialGrad_vorticityMag_aux {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ ∞ u) :
    ContinuousOn (fun z : Spacetime3 ↦ ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖)
      {z : Spacetime3 | 0 < vorticityMag u z} := by
  have hopen : IsOpen {z : Spacetime3 | 0 < vorticityMag u z} :=
    isOpen_lt continuous_const (continuous_vorticityMag_aux (hu.of_le (by simp)))
  refine hopen.continuousOn_iff.mpr fun z hz ↦ ?_
  have hmag_z := contDiffAt_vorticityMag_of_pos hu hz
  have hmag_z2 : ContDiffAt ℝ 2 (vorticityMag u) z := hmag_z.of_le (by simp)
  have hev : (fun w : Spacetime3 ↦ ‖∇ (fun y ↦ vorticityMag u (y, w.2)) w.1‖) =ᶠ[𝓝 z]
      fun w ↦ Real.sqrt (∑ j : Fin 3, (fderiv ℝ (vorticityMag u) w (single j 1, 0)) ^ 2) := by
    filter_upwards [hmag_z2.eventually (by simp)] with w hw
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, gradient_apply_eq_fderiv]
    have hc : HasFDerivAt (fun y : Vec3 ↦ (y, w.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
      (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
    have h1 : fderiv ℝ (fun y ↦ vorticityMag u (y, w.2)) w.1 (single j 1) =
        fderiv ℝ (vorticityMag u) w (single j 1, 0) :=
      congr_arg (· (single j 1)) ((((hw.differentiableAt (by norm_num)).hasFDerivAt).comp w.1
        hc).fderiv)
    rw [h1]
  refine ContinuousAt.congr ?_ hev.symm
  simp_rw [Fin.sum_univ_three]
  have hterm : ∀ j : Fin 3, ContinuousAt
      (fun w ↦ (fderiv ℝ (vorticityMag u) w (single j 1, 0)) ^ 2) z := fun j ↦
    (((hmag_z.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).continuousAt).pow 2
  exact Real.continuous_sqrt.continuousAt.comp (((hterm 0).fun_add (hterm 1)).fun_add (hterm 2))

private lemma measurable_regular_fiber_lintegral {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u) :
    Measurable fun p : ℝ × ℝ ↦
      ∫⁻ x in {x : Vec3 | 0 < vorticityMag u (x, p.1) ∧
          0 < ‖∇ (fun y ↦ vorticityMag u (y, p.1)) x‖} ∩
        (fun x ↦ vorticityMag u (x, p.1)) ⁻¹' {p.2},
        ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, p.1)) x‖ ∂μHE[2] := by
  let U : Set Spacetime3 := {z : Spacetime3 |
    0 < vorticityMag u z ∧ 0 < ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖}
  have hU₀ : IsOpen {z : Spacetime3 | 0 < vorticityMag u z} :=
    isOpen_lt continuous_const (continuous_vorticityMag_aux (hu.of_le (by simp)))
  have hU : IsOpen U :=
    (continuousOn_spatialGrad_vorticityMag_aux hu).isOpen_inter_preimage hU₀ isOpen_Ioi
  let W : Spacetime3 → ℝ := fun z ↦ ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖
  have hW : ContinuousOn W U := (continuousOn_spatialGrad_vorticityMag_aux hu).mono fun _ hz ↦ hz.1
  let A : Set (ℝ × Spacetime3) := {q | q.2 ∈ U ∧ q.1 < W q.2}
  have hA_open : IsOpen A := by
    have hU' : IsOpen {q : ℝ × Spacetime3 | q.2 ∈ U} := hU.preimage continuous_snd
    have hdiff : ContinuousOn (fun q : ℝ × Spacetime3 ↦ W q.2 - q.1)
        {q : ℝ × Spacetime3 | q.2 ∈ U} :=
      (hW.comp continuous_snd.continuousOn fun _ hq ↦ hq).sub continuous_fst.continuousOn
    convert hdiff.isOpen_inter_preimage hU' (isOpen_Ioi (a := (0 : ℝ))) using 1
    ext q; exact ⟨fun h ↦ ⟨h.1, sub_pos.mpr h.2⟩, fun h ↦ ⟨h.1, sub_pos.mp h.2⟩⟩
  have : LocallyCompactSpace A := hA_open.locallyCompactSpace
  have hA_sigma : IsSigmaCompact A :=
    isSigmaCompact_iff_sigmaCompactSpace.mpr (inferInstance : SigmaCompactSpace A)
  let Φ : ℝ × Spacetime3 → ℝ × (ℝ × ℝ) :=
    fun q ↦ (q.1, (q.2.2, vorticityMag u q.2))
  have hΦ_cont : Continuous Φ :=
    continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk
      ((continuous_vorticityMag_aux (hu.of_le (by simp))).comp continuous_snd))
  have hm_H := hA_sigma.measurable_hausdorffMeasure_inter_preimage hΦ_cont.continuousOn (2 : ℕ)
  let c₂ : ℝ≥0 := Measure.addHaarScalarFactor
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    (μH[(2 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 2)))
  have hm_HE : Measurable fun r : ℝ × (ℝ × ℝ) ↦ (c₂ : ℝ≥0∞) * μH[(2 : ℕ)] (A ∩ Φ ⁻¹' {r}) :=
    measurable_const.mul hm_H
  have hslice_eq : ∀ p : ℝ × ℝ,
      (∫⁻ x in {x : Vec3 | (x, p.1) ∈ U} ∩ (fun x ↦ vorticityMag u (x, p.1)) ⁻¹' {p.2},
        ENNReal.ofReal (W (x, p.1)) ∂μHE[2]) =
      ∫⁻ c in Ioi (0 : ℝ), (c₂ : ℝ≥0∞) * μH[(2 : ℕ)] (A ∩ Φ ⁻¹' {(c, p)}) := fun ⟨t, s⟩ ↦ by
    let S_p : Set Vec3 := {x : Vec3 | (x, t) ∈ U} ∩ (fun x ↦ vorticityMag u (x, t)) ⁻¹' {s}
    have hS_meas : MeasurableSet S_p :=
      (hU.preimage (continuous_id.prodMk continuous_const)).measurableSet.inter
        ((isClosed_singleton.preimage
          ((continuous_vorticityMag_aux (hu.of_le (by simp))).comp
            (continuous_id.prodMk continuous_const))).measurableSet)
    let μ_p : Measure Vec3 := (μHE[2] : Measure Vec3).restrict S_p
    have hW_p_nn : 0 ≤ᵐ[μ_p] fun x : Vec3 ↦ S_p.indicator (fun y ↦ W (y, t)) x :=
      Eventually.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ norm_nonneg _) x
    have hW_p_meas : AEMeasurable (fun x : Vec3 ↦ S_p.indicator (fun y ↦ W (y, t)) x) μ_p := by
      have hcont_on : ContinuousOn (fun x : Vec3 ↦ W (x, t)) S_p :=
        hW.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ hx.1
      exact (hcont_on.aemeasurable hS_meas).indicator hS_meas
    have hcongr_S : (∫⁻ x in S_p, ENNReal.ofReal (W (x, t)) ∂μHE[2]) =
        ∫⁻ x, ENNReal.ofReal (S_p.indicator (fun y ↦ W (y, t)) x) ∂μ_p :=
      setLIntegral_congr_fun hS_meas fun x hx ↦ by rw [indicator_of_mem hx]
    rw [hcongr_S, lintegral_eq_lintegral_meas_lt μ_p hW_p_nn hW_p_meas]
    refine setLIntegral_congr_fun measurableSet_Ioi fun c hc ↦ ?_
    let E_cp : Set Vec3 := {x : Vec3 | (x, t) ∈ U ∧ c < W (x, t)} ∩
      (fun x ↦ vorticityMag u (x, t)) ⁻¹' {s}
    have hset_eq : {x : Vec3 | c < S_p.indicator (fun y ↦ W (y, t)) x} = E_cp := by
      ext x
      by_cases hx : x ∈ S_p
      · change c < S_p.indicator (fun y ↦ W (y, t)) x ↔
          ((x, t) ∈ U ∧ c < W (x, t)) ∧ vorticityMag u (x, t) = s
        rw [indicator_of_mem hx]
        exact ⟨fun hlt ↦ ⟨⟨hx.1, hlt⟩, hx.2⟩, fun h ↦ h.1.2⟩
      · change c < S_p.indicator (fun y ↦ W (y, t)) x ↔
          ((x, t) ∈ U ∧ c < W (x, t)) ∧ vorticityMag u (x, t) = s
        rw [indicator_of_notMem hx]
        exact ⟨fun hlt ↦ False.elim ((hc : 0 < c).not_gt hlt), fun h ↦ False.elim (hx ⟨h.1.1, h.2⟩)⟩
    have hE_sub : E_cp ⊆ S_p := fun x hx ↦ ⟨hx.1.1, hx.2⟩
    rw [hset_eq, Measure.restrict_apply' hS_meas, inter_eq_left.mpr hE_sub]
    let ι : Vec3 → ℝ × Spacetime3 := fun x ↦ (c, (x, t))
    have hι_iso : Isometry ι := fun x y ↦ by simp [ι, Prod.edist_eq]
    have himg : ι '' E_cp = A ∩ Φ ⁻¹' {(c, (t, s))} := by
      ext ⟨c', ⟨x, t'⟩⟩
      simp only [ι, mem_image, Prod.mk.injEq, E_cp, A, Φ, mem_inter_iff, mem_ofPred_eq,
        mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨y, ⟨⟨hyU, hyW⟩, hyF⟩, rfl, rfl, rfl⟩; exact ⟨⟨hyU, hyW⟩, rfl, rfl, hyF⟩
      · rintro ⟨⟨hxU, hxW⟩, rfl, rfl, hxF⟩; exact ⟨x, ⟨⟨hxU, hxW⟩, hxF⟩, rfl, rfl, rfl⟩
    have hμHE : (μHE[2] : Measure Vec3) =
        Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 2)))
          (μH[(2 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 2))) •
        (μH[(2 : ℕ)] : Measure Vec3) :=
      Measure.euclideanHausdorffMeasure_def 2
    rw [hμHE, smul_apply, ENNReal.smul_def,
      smul_eq_mul, ← himg, hι_iso.hausdorffMeasure_image
        (Or.inl (by norm_num : (0 : ℝ) ≤ (2 : ℕ)))]
  have hfun_eq : (fun p : ℝ × ℝ ↦
      ∫⁻ x in {x : Vec3 | 0 < vorticityMag u (x, p.1) ∧
          0 < ‖∇ (fun y ↦ vorticityMag u (y, p.1)) x‖} ∩
        (fun x ↦ vorticityMag u (x, p.1)) ⁻¹' {p.2},
        ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, p.1)) x‖ ∂μHE[2]) =
      fun p : ℝ × ℝ ↦ ∫⁻ c in Ioi (0 : ℝ), (c₂ : ℝ≥0∞) * μH[(2 : ℕ)] (A ∩ Φ ⁻¹' {(c, p)}) :=
    funext fun p ↦ hslice_eq p
  rw [hfun_eq]
  exact (measurable_swap_iff.mpr hm_HE).lintegral_prod_right'

/-! ### 2. Weighted threshold reconstruction -/

private lemma directional_layercake_lintegral {p t₀ t₁ : ℝ} (hp : 1 < p)
    {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u) (hdec : HasUniformVorticityDecayOn t₀ t₁ u) :
    (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (p - 2)) *
        ENNReal.ofReal (∫ z in superlevelSlab u t₀ t₁ a,
          vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z))) =
      ENNReal.ofReal (1 / (p - 1)) * ∫⁻ z in spacetimeSlab t₀ t₁,
        ENNReal.ofReal (vorticityMag u z ^ p *
          velGradNormSq (spatialVelGrad (vorticityDir u) z)) := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hcont_f := continuous_vorticityMag_aux hu2
  let G : Spacetime3 → ℝ := fun z ↦
    vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)
  have hG_nn : ∀ z : Spacetime3, 0 ≤ G z := fun z ↦
    mul_nonneg (by rw [vorticityMag_def]; exact norm_nonneg _) (velGradNormSq_nonneg _)
  have hG_contOn : ContinuousOn G {z : Spacetime3 | 0 < vorticityMag u z} := by
    have hopen : IsOpen {z : Spacetime3 | 0 < vorticityMag u z} :=
      isOpen_lt continuous_const hcont_f
    refine hopen.continuousOn_iff.mpr fun z hz ↦ ?_
    have hω_cd := contDiff_one_vorticity_aux hu2
    have hdir_cd_all : ∀ w ∈ {q : Spacetime3 | 0 < vorticityMag u q},
        ContDiffAt ℝ 1 (vorticityDir u) w := fun w hw ↦ by
      have hωw_ne : vorticity u w ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [← vorticityMag_def]; exact hw.ne')
      have heq : vorticityDir u =
          fun q : Spacetime3 ↦ (‖vorticity u q‖ ^ 2) ^ (-(1 / 2 : ℝ)) • vorticity u q := by
        ext q
        rcases eq_or_lt_of_le (norm_nonneg (vorticity u q)) with h0 | hp_q
        · have hq0 : vorticity u q = 0 := norm_eq_zero.mp h0.symm
          simp [vorticityDir_def, hq0]
        · have hpow : (‖vorticity u q‖ ^ 2) ^ (-(1 / 2 : ℝ)) = ‖vorticity u q‖⁻¹ := by
            rw [← Real.rpow_natCast ‖vorticity u q‖ 2, ← Real.rpow_mul hp_q.le,
              show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
          rw [vorticityDir_def, vorticityMag_def, hpow]
      rw [heq]
      have hnsq : ContDiff ℝ 1 (fun q : Spacetime3 ↦ ‖vorticity u q‖ ^ 2) := by
        rw [show (fun q : Spacetime3 ↦ ‖vorticity u q‖ ^ 2) =
            fun q ↦ ⟪vorticity u q, vorticity u q⟫ from
          funext fun q ↦ (real_inner_self_eq_norm_sq _).symm]
        exact hω_cd.inner ℝ hω_cd
      have hpos_sq : ‖vorticity u w‖ ^ 2 ≠ 0 :=
        (sq_pos_of_pos (norm_pos_iff.mpr hωw_ne)).ne'
      exact (((hnsq.contDiffAt (x := w)).rpow contDiffAt_const hpos_sq).smul
        (hω_cd.contDiffAt (x := w)))
    have hdir_cd := hdir_cd_all z hz
    have hvg_cont : ContinuousAt
        (fun w : Spacetime3 ↦ velGradNormSq (spatialVelGrad (vorticityDir u) w)) z := by
      have hcomp_cont : ∀ (i j : Fin 3),
          ContinuousAt (fun w : Spacetime3 ↦ spatialVelGrad (vorticityDir u) w i j ^ 2) z :=
        fun i j ↦ by
          have hev : (fun w : Spacetime3 ↦ spatialVelGrad (vorticityDir u) w i j ^ 2) =ᶠ[𝓝 z]
              fun w ↦ (fderiv ℝ (fun q : Spacetime3 ↦ vorticityDir u q i) w
                (single j 1, 0)) ^ 2 := by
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
          exact ((hpi_z.fderiv_right (m := 0) (by norm_num)).clm_apply
            contDiffAt_const).continuousAt.pow 2
      rw [show (fun w : Spacetime3 ↦ velGradNormSq (spatialVelGrad (vorticityDir u) w)) =
          fun w ↦ ∑ i : Fin 3, ∑ j : Fin 3,
            spatialVelGrad (vorticityDir u) w i j ^ 2 from funext fun _ ↦ velGradNormSq_apply _]
      simp only [Fin.sum_univ_three]
      exact ((((hcomp_cont 0 0).add (hcomp_cont 0 1)).add (hcomp_cont 0 2)).add
        (((hcomp_cont 1 0).add (hcomp_cont 1 1)).add (hcomp_cont 1 2))).add
        (((hcomp_cont 2 0).add (hcomp_cont 2 1)).add (hcomp_cont 2 2))
    exact (hcont_f.continuousAt).mul hvg_cont
  have hofReal_sup : ∀ a : ℝ, 0 < a →
      ENNReal.ofReal (∫ z in superlevelSlab u t₀ t₁ a, G z) =
        ∫⁻ z in spacetimeSlab t₀ t₁, (Ioo 0 (vorticityMag u z)).indicator 1 a *
          ENNReal.ofReal (G z) := fun a ha ↦ by
    obtain ⟨R, _, hR_dec⟩ := hasUniformVorticityDecayOn_iff.mp hdec (a / 2) (half_pos ha)
    have hm_sup : MeasurableSet (superlevelSlab u t₀ t₁ a) := by
      have heq : superlevelSlab u t₀ t₁ a = spacetimeSlab t₀ t₁ ∩ {z | a < vorticityMag u z} := by
        ext z; simp [superlevelSlab_def, spacetimeSlab_def]
      rw [heq]
      exact (MeasurableSet.univ.prod measurableSet_Icc).inter
        (isOpen_lt continuous_const hcont_f).measurableSet
    have hsup_sub_comp : superlevelSlab u t₀ t₁ a ⊆ closedBall (0 : Vec3) R ×ˢ Icc t₀ t₁ := by
      intro z hz
      obtain ⟨hzt, hza⟩ := mem_superlevelSlab_iff.mp hz
      refine ⟨mem_closedBall_zero_iff.mpr ?_, hzt⟩
      by_contra hgt
      have hle := hR_dec z.1 (not_le.mp hgt).le z.2 hzt
      linarith
    have hG_intOn : IntegrableOn G (superlevelSlab u t₀ t₁ a) volume := by
      have hK_comp : IsCompact (closedBall (0 : Vec3) R ×ˢ Icc t₀ t₁) :=
        (isCompact_closedBall 0 R).prod isCompact_Icc
      have hK_sub : closedBall (0 : Vec3) R ×ˢ Icc t₀ t₁ ∩ {z | a ≤ vorticityMag u z} ⊆
          {z : Spacetime3 | 0 < vorticityMag u z} := fun z hz ↦ ha.trans_le hz.2
      have hK2_comp :
          IsCompact (closedBall (0 : Vec3) R ×ˢ Icc t₀ t₁ ∩ {z | a ≤ vorticityMag u z}) :=
        hK_comp.inter_right (isClosed_le continuous_const hcont_f)
      have hsup_sub2 : superlevelSlab u t₀ t₁ a ⊆
          closedBall (0 : Vec3) R ×ˢ Icc t₀ t₁ ∩ {z | a ≤ vorticityMag u z} :=
        fun z hz ↦ ⟨hsup_sub_comp hz, (mem_superlevelSlab_iff.mp hz).2.le⟩
      exact ((hG_contOn.mono hK_sub).integrableOn_compact hK2_comp).mono_set hsup_sub2
    rw [ofReal_integral_eq_lintegral_ofReal hG_intOn (Eventually.of_forall hG_nn),
      ← lintegral_indicator hm_sup, spacetimeSlab_def,
      ← lintegral_indicator (MeasurableSet.univ.prod measurableSet_Icc)]
    refine lintegral_congr fun z ↦ ?_
    by_cases hzt : z.2 ∈ Icc t₀ t₁
    · by_cases hza : a < vorticityMag u z
      · rw [indicator_of_mem (mem_superlevelSlab_iff.mpr ⟨hzt, hza⟩),
          indicator_of_mem (show z ∈ univ ×ˢ Icc t₀ t₁ from ⟨trivial, hzt⟩),
          indicator_of_mem (show a ∈ Ioo 0 (vorticityMag u z) from ⟨ha, hza⟩),
          Pi.one_apply, one_mul]
      · rw [indicator_of_notMem (fun hc ↦ hza (mem_superlevelSlab_iff.mp hc).2),
          indicator_of_mem (show z ∈ univ ×ˢ Icc t₀ t₁ from ⟨trivial, hzt⟩),
          indicator_of_notMem (fun hc : a ∈ Ioo 0 (vorticityMag u z) ↦ hza hc.2), zero_mul]
    · rw [indicator_of_notMem (fun hc ↦ hzt (mem_superlevelSlab_iff.mp hc).1),
        indicator_of_notMem (fun hc : z ∈ univ ×ˢ Icc t₀ t₁ ↦ hzt hc.2)]
  have hm_G : Measurable (fun z : Spacetime3 ↦ ENNReal.ofReal (G z)) := by
    have heq : G = fun z : Spacetime3 ↦
        if z ∈ {w : Spacetime3 | 0 < vorticityMag u w} then
          vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)
        else 0 := funext fun z ↦ by
      dsimp only [G]
      simp only [mem_ofPred_eq]
      split_ifs with hp_z
      · rfl
      · have hf0 : vorticityMag u z = 0 :=
          le_antisymm (not_lt.mp hp_z) (by rw [vorticityMag_def]; exact norm_nonneg _)
        rw [hf0, zero_mul]
    rw [heq]
    have hopen : IsOpen {z : Spacetime3 | 0 < vorticityMag u z} :=
      isOpen_lt continuous_const hcont_f
    exact ENNReal.measurable_ofReal.comp
      (measurable_ite_lc hopen hG_contOn)
  have hm_joint : Measurable (Function.uncurry fun (a : ℝ) (z : Spacetime3) ↦
      ENNReal.ofReal (a ^ (p - 2)) *
        ((Ioo 0 (vorticityMag u z)).indicator 1 a * ENNReal.ofReal (G z))) := by
    have hset_open : IsOpen {q : ℝ × Spacetime3 | 0 < q.1 ∧ q.1 < vorticityMag u q.2} :=
      (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst (hcont_f.comp continuous_snd))
    have hind_eq : (Function.uncurry fun (a : ℝ) (z : Spacetime3) ↦
        ENNReal.ofReal (a ^ (p - 2)) *
          ((Ioo 0 (vorticityMag u z)).indicator 1 a * ENNReal.ofReal (G z))) =
        fun q : ℝ × Spacetime3 ↦ ENNReal.ofReal (q.1 ^ (p - 2)) *
          ({r : ℝ × Spacetime3 | 0 < r.1 ∧ r.1 < vorticityMag u r.2}.indicator 1 q *
            ENNReal.ofReal (G q.2)) := by
      ext ⟨a, z⟩
      simp only [Function.uncurry_apply_pair]
      congr 1
    rw [hind_eq]
    exact (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const (p - 2))).mul
      ((measurable_const.indicator hset_open.measurableSet).mul
        (hm_G.comp continuous_snd.measurable))
  calc
    (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (p - 2)) *
        ENNReal.ofReal (∫ z in superlevelSlab u t₀ t₁ a, G z))
      = ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (p - 2)) *
          ∫⁻ z in spacetimeSlab t₀ t₁,
            (Ioo 0 (vorticityMag u z)).indicator 1 a * ENNReal.ofReal (G z) :=
        setLIntegral_congr_fun measurableSet_Ioi fun a ha ↦ by rw [hofReal_sup a ha]
    _ = ∫⁻ a in Ioi (0 : ℝ), ∫⁻ z in spacetimeSlab t₀ t₁,
          ENNReal.ofReal (a ^ (p - 2)) *
            ((Ioo 0 (vorticityMag u z)).indicator 1 a * ENNReal.ofReal (G z)) :=
        setLIntegral_congr_fun measurableSet_Ioi fun a _ ↦
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ z in spacetimeSlab t₀ t₁, ∫⁻ a in Ioi (0 : ℝ),
          ENNReal.ofReal (a ^ (p - 2)) *
            ((Ioo 0 (vorticityMag u z)).indicator 1 a * ENNReal.ofReal (G z)) :=
        lintegral_lintegral_swap
          (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume.restrict (spacetimeSlab t₀ t₁))
          hm_joint.aemeasurable
    _ = ∫⁻ z in spacetimeSlab t₀ t₁,
          ENNReal.ofReal (1 / (p - 1)) *
            ENNReal.ofReal (vorticityMag u z ^ p *
              velGradNormSq (spatialVelGrad (vorticityDir u) z)) := by
        refine lintegral_congr fun z ↦ ?_
        have hf_nn : 0 ≤ vorticityMag u z := by rw [vorticityMag_def]; exact norm_nonneg _
        have hinner : (∫⁻ a in Ioi (0 : ℝ),
            ENNReal.ofReal (a ^ (p - 2)) *
              ((Ioo 0 (vorticityMag u z)).indicator 1 a * ENNReal.ofReal (G z))) =
            (∫⁻ a in Ioo 0 (vorticityMag u z), ENNReal.ofReal (a ^ (p - 2))) *
              ENNReal.ofReal (G z) := by
          rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
            show volume.restrict (Ioo 0 (vorticityMag u z)) =
              (volume.restrict (Ioi (0 : ℝ))).restrict (Ioo 0 (vorticityMag u z)) by
              rw [Measure.restrict_restrict measurableSet_Ioo,
                inter_eq_left.mpr Ioo_subset_Ioi_self],
            ← lintegral_indicator measurableSet_Ioo]
          refine setLIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
          by_cases ha : a ∈ Ioo 0 (vorticityMag u z)
          · rw [indicator_of_mem ha, indicator_of_mem ha, Pi.one_apply, one_mul]
          · rw [indicator_of_notMem ha, indicator_of_notMem ha, zero_mul, mul_zero]
        rw [hinner, lintegral_Ioo_rpow_sub_two hp hf_nn,
          ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hf_nn _) hp1_pos.le),
          ← ENNReal.ofReal_mul (one_div_nonneg.mpr hp1_pos.le)]
        congr 1
        dsimp only [G]
        have hp_mul : vorticityMag u z ^ (p - 1) * vorticityMag u z = vorticityMag u z ^ p := by
          rcases eq_or_lt_of_le hf_nn with h0 | hf_pos
          · rw [← h0, mul_zero, Real.zero_rpow hp_pos.ne']
          · calc
              vorticityMag u z ^ (p - 1) * vorticityMag u z =
                vorticityMag u z ^ (p - 1) * vorticityMag u z ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = vorticityMag u z ^ p := by rw [← Real.rpow_add hf_pos]; congr 1; ring
        calc
          vorticityMag u z ^ (p - 1) / (p - 1) *
              (vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)) =
            (1 / (p - 1)) * ((vorticityMag u z ^ (p - 1) * vorticityMag u z) *
              velGradNormSq (spatialVelGrad (vorticityDir u) z)) := by ring
          _ = _ := by rw [hp_mul]
    _ = ENNReal.ofReal (1 / (p - 1)) * ∫⁻ z in spacetimeSlab t₀ t₁,
          ENNReal.ofReal (vorticityMag u z ^ p *
            velGradNormSq (spatialVelGrad (vorticityDir u) z)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma ae_ofReal_integral_levelSet_eq_lintegral_regular_fiber {t₀ t₁ : ℝ}
    {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u) (hdec : HasUniformVorticityDecayOn t₀ t₁ u) :
    ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)),
      ENNReal.ofReal (∫ t in Icc t₀ t₁, ∫ x in {x : Vec3 | vorticityMag u (x, t) = a},
        ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) =
      ∫⁻ t in Icc t₀ t₁, ∫⁻ x in {x : Vec3 | 0 < vorticityMag u (x, t) ∧
          0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖} ∩
        (fun x ↦ vorticityMag u (x, t)) ⁻¹' {a},
        ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hcont_f := continuous_vorticityMag_aux hu2
  let R_set : ℝ → Set Vec3 := fun t ↦ {x : Vec3 |
    0 < vorticityMag u (x, t) ∧ 0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖}
  let L_set : ℝ → ℝ → Set Vec3 := fun t a ↦ {x : Vec3 | vorticityMag u (x, t) = a}
  have h_fiber_eq : ∀ (t a : ℝ), 0 < a →
      (∫⁻ x in L_set t a, ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) =
      ∫⁻ x in R_set t ∩ (fun x ↦ vorticityMag u (x, t)) ⁻¹' {a},
        ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] := fun t a ha ↦ by
    have hL_meas : MeasurableSet (L_set t a) :=
      (isClosed_singleton.preimage
        (hcont_f.comp (continuous_id.prodMk continuous_const))).measurableSet
    have hR_open : IsOpen (R_set t) :=
      ((continuousOn_spatialGrad_vorticityMag_aux hu).isOpen_inter_preimage
        (isOpen_lt continuous_const hcont_f) isOpen_Ioi).preimage
        (continuous_id.prodMk continuous_const)
    change (∫⁻ x in L_set t a, ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) =
      ∫⁻ x in R_set t ∩ L_set t a, ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]
    rw [← lintegral_indicator hL_meas, ← lintegral_indicator (hR_open.measurableSet.inter hL_meas)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxL : x ∈ L_set t a
    · rw [indicator_of_mem hxL]
      by_cases hxR : x ∈ R_set t
      · rw [indicator_of_mem (show x ∈ R_set t ∩ L_set t a from ⟨hxR, hxL⟩)]
      · rw [indicator_of_notMem (fun h : x ∈ R_set t ∩ L_set t a ↦ hxR h.1)]
        have hf_pos : 0 < vorticityMag u (x, t) := by
          change vorticityMag u (x, t) = a at hxL; linarith
        have hg0 : ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ = 0 :=
          le_antisymm (not_lt.mp fun hg ↦ hxR ⟨hf_pos, hg⟩) (norm_nonneg _)
        rw [hg0, ENNReal.ofReal_zero]
    · rw [indicator_of_notMem hxL, indicator_of_notMem (fun h : x ∈ R_set t ∩ L_set t a ↦ hxL h.2)]
  have hcov : Ioi (0 : ℝ) = ⋃ m : ℕ, Ioi (((m : ℝ) + 1)⁻¹) := by
    ext a; simp only [mem_Ioi, mem_iUnion]
    refine ⟨fun ha ↦ ?_, fun ⟨m, hm⟩ ↦ lt_trans (by positivity) hm⟩
    obtain ⟨m, hm⟩ := exists_nat_gt a⁻¹
    exact ⟨m, (inv_lt_comm₀ ha (by positivity)).mp (hm.trans (by linarith))⟩
  rw [ae_restrict_iff' measurableSet_Ioi, hcov]
  suffices h_each : ∀ m : ℕ, ∀ᵐ a ∂volume, ((m : ℝ) + 1)⁻¹ < a →
      ENNReal.ofReal (∫ t in Icc t₀ t₁, ∫ x in L_set t a,
        ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) =
      ∫⁻ t in Icc t₀ t₁, ∫⁻ x in R_set t ∩ (fun x ↦ vorticityMag u (x, t)) ⁻¹' {a},
        ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] by
    filter_upwards [ae_all_iff.mpr h_each] with a ha hm_in
    obtain ⟨m, hm⟩ := mem_iUnion.mp hm_in
    exact ha m hm
  intro m
  let b : ℝ := ((m : ℝ) + 1)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨R, _, hR_dec⟩ := hasUniformVorticityDecayOn_iff.mp hdec (b / 2) (half_pos hb)
  have h_joint_lt_top : (∫⁻ a in Ioi b, ∫⁻ t in Icc t₀ t₁, ∫⁻ x in L_set t a,
      ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) < ⊤ := by
    let K_sp : Set Spacetime3 :=
      closedBall (0 : Vec3) R ×ˢ Icc t₀ t₁ ∩ {z | b / 2 ≤ vorticityMag u z}
    have hK_comp : IsCompact K_sp :=
      ((isCompact_closedBall 0 R).prod isCompact_Icc).inter_right
        (isClosed_le continuous_const hcont_f)
    have hK_sub : K_sp ⊆ {z : Spacetime3 | 0 < vorticityMag u z} := fun _ hz ↦
      (half_pos hb).trans_le hz.2
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
      ((continuousOn_spatialGrad_vorticityMag_aux hu).mono hK_sub)
    let C_slice : ℝ := (max M 0) ^ 2 * volume.real (closedBall (0 : Vec3) R)
    have h_t_bound : ∀ t ∈ Icc t₀ t₁,
        (∫⁻ a in Ioi b, ∫⁻ x in L_set t a,
          ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) ≤
        ENNReal.ofReal C_slice := fun t ht_m ↦ by
      let f_t : Vec3 → ℝ := fun x ↦ vorticityMag u (x, t)
      have hR_open : IsOpen (R_set t) :=
        ((continuousOn_spatialGrad_vorticityMag_aux hu).isOpen_inter_preimage
          (isOpen_lt continuous_const hcont_f) isOpen_Ioi).preimage
          (continuous_id.prodMk continuous_const)
      have hd_t : ∀ x ∈ R_set t, DifferentiableAt ℝ f_t x := fun x hx ↦ by
        have hcd : ContDiffAt ℝ ∞ f_t x := by
          change ContDiffAt ℝ ∞ (vorticityMag u ∘ fun y : Vec3 ↦ (y, t)) x
          exact (contDiffAt_vorticityMag_of_pos hu hx.1).comp x
            (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ fun _ : Vec3 ↦ t)).contDiffAt
        exact hcd.differentiableAt (by simp)
      have hjac_eq : ∀ x : Vec3, (fderiv ℝ f_t x).adjoint.normDet = ‖∇ f_t x‖ := fun x ↦ by
        rw [ContinuousLinearMap.normDet_adjoint_eq_norm, gradient, LinearIsometryEquiv.norm_map]
      have hsurj_t : ∀ x ∈ R_set t, Function.Surjective (fderiv ℝ f_t x) := fun x hx ↦ by
        have hpos : 0 < (fderiv ℝ f_t x).toLinearMap.adjoint.normDet := by
          change 0 < (fderiv ℝ f_t x).adjoint.normDet
          rw [hjac_eq]; exact hx.2
        exact LinearMap.normDet_adjoint_pos_iff.mp hpos
      let g : Vec3 → ℝ≥0∞ := fun x ↦
        if b < f_t x then ENNReal.ofReal ‖∇ f_t x‖ else 0
      have hg_meas : Measurable g := by
        have hgrad_m : Measurable (fun x : Vec3 ↦ ‖∇ f_t x‖) := by
          have heq : (fun x : Vec3 ↦ ‖∇ f_t x‖) = fun x ↦ ‖fderiv ℝ f_t x‖ := funext fun x ↦ by
            rw [gradient, LinearIsometryEquiv.norm_map]
          rw [heq]; exact continuous_norm.measurable.comp (measurable_fderiv ℝ f_t)
        exact (ENNReal.measurable_ofReal.comp hgrad_m).ite
          (isOpen_lt continuous_const
            (hcont_f.comp (continuous_id.prodMk continuous_const))).measurableSet
          measurable_const
      have hcoarea :=
        MeasureTheory.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
          hR_open.measurableSet.nullMeasurableSet hd_t hsurj_t hg_meas
      have hdim : Module.finrank ℝ Vec3 - Module.finrank ℝ ℝ = 2 := by
        simp [finrank_euclideanSpace]
      rw [hdim] at hcoarea
      calc
        (∫⁻ a in Ioi b, ∫⁻ x in L_set t a,
            ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2])
          = ∫⁻ a in Ioi b, ∫⁻ x in R_set t ∩ f_t ⁻¹' {a},
              ENNReal.ofReal ‖∇ f_t x‖ ∂μHE[2] :=
            setLIntegral_congr_fun measurableSet_Ioi fun a ha ↦ h_fiber_eq t a (hb.trans ha)
        _ ≤ ∫⁻ a : ℝ, ∫⁻ x in R_set t ∩ f_t ⁻¹' {a}, g x ∂μHE[2] := by
            rw [← lintegral_indicator measurableSet_Ioi]
            refine lintegral_mono fun a ↦ ?_
            by_cases ha : b < a
            · rw [indicator_of_mem ha]
              refine setLIntegral_mono' (hR_open.measurableSet.inter
                ((isClosed_singleton.preimage
                  (hcont_f.comp (continuous_id.prodMk continuous_const))).measurableSet))
                fun x hx ↦ ?_
              have hfx : b < f_t x := by
                have : f_t x = a := hx.2; linarith
              dsimp only [g]; split_ifs; rfl
            · rw [indicator_of_notMem ha]; exact bot_le
        _ = ∫⁻ x in R_set t, ENNReal.ofReal (fderiv ℝ f_t x).adjoint.normDet * g x := hcoarea.symm
        _ ≤ ∫⁻ x in closedBall (0 : Vec3) R, ENNReal.ofReal ((max M 0) ^ 2) := by
            rw [← lintegral_indicator hR_open.measurableSet,
              ← lintegral_indicator measurableSet_closedBall]
            refine lintegral_mono fun x ↦ ?_
            by_cases hxR : x ∈ R_set t
            · rw [indicator_of_mem hxR]
              dsimp only [g]
              split_ifs with hfx
              · have hx_ball : x ∈ closedBall (0 : Vec3) R := by
                  rw [mem_closedBall_zero_iff]; by_contra hgt
                  have hle := hR_dec x (not_le.mp hgt).le t ht_m
                  change f_t x ≤ b / 2 at hle; linarith
                rw [indicator_of_mem hx_ball, hjac_eq, ← ENNReal.ofReal_mul (norm_nonneg _)]
                refine ENNReal.ofReal_le_ofReal ?_
                have hmemK : (x, t) ∈ K_sp := ⟨⟨hx_ball, ht_m⟩, by change b / 2 ≤ f_t x; linarith⟩
                have hMK : ‖∇ f_t x‖ ≤ max M 0 := by
                  have h1 := hM (x, t) hmemK
                  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
                  exact h1.trans (le_max_left M 0)
                nlinarith [norm_nonneg (∇ f_t x)]
              · rw [mul_zero]; exact bot_le
            · rw [indicator_of_notMem hxR]; exact bot_le
        _ = ENNReal.ofReal C_slice := by
            rw [lintegral_const, Measure.restrict_apply_univ,
              ← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
              ← ENNReal.ofReal_mul (sq_nonneg _)]
            rfl
    have hswap : (∫⁻ a in Ioi b, ∫⁻ t in Icc t₀ t₁, ∫⁻ x in L_set t a,
        ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) =
        ∫⁻ t in Icc t₀ t₁, ∫⁻ a in Ioi b, ∫⁻ x in L_set t a,
          ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] := by
      have hm_f := measurable_regular_fiber_lintegral hu
      have hcongr_p : ∀ a ∈ Ioi b, ∀ t ∈ Icc t₀ t₁,
          (∫⁻ x in L_set t a, ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) =
          ∫⁻ x in R_set t ∩ (fun x ↦ vorticityMag u (x, t)) ⁻¹' {a},
            ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] :=
        fun a ha t _ ↦ h_fiber_eq t a (hb.trans ha)
      calc
        (∫⁻ a in Ioi b, ∫⁻ t in Icc t₀ t₁, ∫⁻ x in L_set t a,
            ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2])
          = ∫⁻ a in Ioi b, ∫⁻ t in Icc t₀ t₁,
              ∫⁻ x in R_set t ∩ (fun x ↦ vorticityMag u (x, t)) ⁻¹' {a},
                ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] :=
            setLIntegral_congr_fun measurableSet_Ioi fun a ha ↦
              setLIntegral_congr_fun measurableSet_Icc fun t ht_m ↦ hcongr_p a ha t ht_m
        _ = ∫⁻ t in Icc t₀ t₁, ∫⁻ a in Ioi b,
              ∫⁻ x in R_set t ∩ (fun x ↦ vorticityMag u (x, t)) ⁻¹' {a},
                ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] :=
            lintegral_lintegral_swap
              (μ := volume.restrict (Ioi b)) (ν := volume.restrict (Icc t₀ t₁))
              (measurable_swap_iff.mpr hm_f).aemeasurable
        _ = ∫⁻ t in Icc t₀ t₁, ∫⁻ a in Ioi b, ∫⁻ x in L_set t a,
              ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] :=
            setLIntegral_congr_fun measurableSet_Icc fun t ht_m ↦
              setLIntegral_congr_fun measurableSet_Ioi fun a ha ↦ (hcongr_p a ha t ht_m).symm
    rw [hswap]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Icc h_t_bound) ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top
  have hae_b := ae_lt_top'
    (by
      have hm_f := measurable_regular_fiber_lintegral hu
      have hcongr_a : ∀ a ∈ Ioi b,
          (∫⁻ t in Icc t₀ t₁, ∫⁻ x in L_set t a,
            ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) =
          ∫⁻ t in Icc t₀ t₁,
            ∫⁻ x in R_set t ∩ (fun x ↦ vorticityMag u (x, t)) ⁻¹' {a},
              ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] :=
        fun a ha ↦ setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ h_fiber_eq t a (hb.trans ha)
      exact ((measurable_swap_iff.mpr hm_f).lintegral_prod_right').aemeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha ↦ (hcongr_a a ha).symm))
    h_joint_lt_top.ne
  rw [ae_restrict_iff' measurableSet_Ioi] at hae_b
  filter_upwards [hae_b] with a ha_lt hab
  have ha_fin := ha_lt hab
  have ha_pos : 0 < a := hb.trans hab
  have hae_t : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      (∫⁻ x in L_set t a, ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) < ⊤ := by
    refine ae_lt_top' ?_ ha_fin.ne
    have hm_f := measurable_regular_fiber_lintegral hu
    have hcongr_t : ∀ t : ℝ,
        (∫⁻ x in L_set t a, ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) =
        ∫⁻ x in R_set t ∩ (fun x ↦ vorticityMag u (x, t)) ⁻¹' {a},
          ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] :=
      fun t ↦ h_fiber_eq t a ha_pos
    simp_rw [hcongr_t]
    exact (hm_f.comp (measurable_id.prodMk measurable_const)).aemeasurable
  have hinner_eq : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      ENNReal.ofReal (∫ x in L_set t a, ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) =
      ∫⁻ x in L_set t a, ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] := by
    filter_upwards [hae_t] with t ht_fin
    have hint_x : IntegrableOn (fun x : Vec3 ↦ ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖)
        (L_set t a) μHE[2] := by
      refine ⟨?_, ?_⟩
      · have hgrad_m : Measurable (fun x : Vec3 ↦ ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖) := by
          have heq : (fun x : Vec3 ↦ ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖) =
              fun x ↦ ‖fderiv ℝ (fun y ↦ vorticityMag u (y, t)) x‖ := funext fun x ↦ by
            rw [gradient, LinearIsometryEquiv.norm_map]
          rw [heq]
          exact continuous_norm.measurable.comp
            (measurable_fderiv ℝ (fun y ↦ vorticityMag u (y, t)))
        exact hgrad_m.aestronglyMeasurable
      · rw [hasFiniteIntegral_def]
        have heq_e : (∫⁻ x in L_set t a, ‖‖∇ (fun y ↦ vorticityMag u (y, t)) x‖‖ₑ ∂μHE[2]) =
            ∫⁻ x in L_set t a, ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] :=
          lintegral_congr fun x ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _)]
        rw [heq_e]; exact ht_fin
    exact ofReal_integral_eq_lintegral_ofReal hint_x (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hint_t : IntegrableOn
      (fun t : ℝ ↦ ∫ x in L_set t a, ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2])
      (Icc t₀ t₁) volume := by
    refine ⟨?_, ?_⟩
    · have heq_t : (fun t : ℝ ↦ ∫ x in L_set t a, ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) =
          fun t : ℝ ↦ (∫⁻ x in R_set t ∩ (fun x ↦ vorticityMag u (x, t)) ⁻¹' {a},
            ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]).toReal := by
        ext t
        have hgrad_m : Measurable (fun x : Vec3 ↦ ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖) := by
          have heq : (fun x : Vec3 ↦ ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖) =
              fun x ↦ ‖fderiv ℝ (fun y ↦ vorticityMag u (y, t)) x‖ := funext fun x ↦ by
            rw [gradient, LinearIsometryEquiv.norm_map]
          rw [heq]
          exact continuous_norm.measurable.comp
            (measurable_fderiv ℝ (fun y ↦ vorticityMag u (y, t)))
        rw [← h_fiber_eq t a ha_pos,
          integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
            hgrad_m.aestronglyMeasurable]
      rw [heq_t]
      exact ((measurable_regular_fiber_lintegral hu).comp
        (measurable_id.prodMk measurable_const)).ennreal_toReal.aestronglyMeasurable
    · rw [hasFiniteIntegral_def]
      have heq_e : (∫⁻ t in Icc t₀ t₁,
          ‖∫ x in L_set t a, ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]‖ₑ) =
          ∫⁻ t in Icc t₀ t₁, ∫⁻ x in L_set t a,
            ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] := by
        refine lintegral_congr_ae ?_
        filter_upwards [hinner_eq] with t ht_eq
        rw [← ofReal_norm,
          Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), ht_eq]
      rw [heq_e]; exact ha_fin
  rw [ofReal_integral_eq_lintegral_ofReal hint_t
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _),
    lintegral_congr_ae hinner_eq]
  exact setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ h_fiber_eq t a ha_pos

private lemma surface_layercake_lintegral {p t₀ t₁ : ℝ}
    {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u) (hdec : HasUniformVorticityDecayOn t₀ t₁ u) :
    (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (p - 2)) *
        ENNReal.ofReal (∫ t in Icc t₀ t₁, ∫ x in {x : Vec3 | vorticityMag u (x, t) = a},
          ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2])) =
      ∫⁻ z in spacetimeSlab t₀ t₁,
        ENNReal.ofReal (vorticityMag u z ^ (p - 2) *
          ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hcont_f := continuous_vorticityMag_aux hu2
  let R_set : ℝ → Set Vec3 := fun t ↦ {x : Vec3 |
    0 < vorticityMag u (x, t) ∧ 0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖}
  have hae_ofReal := ae_ofReal_integral_levelSet_eq_lintegral_regular_fiber hu hdec
  have h_coarea_t : ∀ t ∈ Icc t₀ t₁,
      (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (p - 2)) *
        ∫⁻ x in R_set t ∩ (fun x ↦ vorticityMag u (x, t)) ⁻¹' {a},
          ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) =
      ∫⁻ x : Vec3, ENNReal.ofReal (vorticityMag u (x, t) ^ (p - 2) *
        ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2) := fun t _ ↦ by
    let f_t : Vec3 → ℝ := fun x ↦ vorticityMag u (x, t)
    have hR_open : IsOpen (R_set t) :=
      ((continuousOn_spatialGrad_vorticityMag_aux hu).isOpen_inter_preimage
        (isOpen_lt continuous_const hcont_f) isOpen_Ioi).preimage
        (continuous_id.prodMk continuous_const)
    have hd_t : ∀ x ∈ R_set t, DifferentiableAt ℝ f_t x := fun x hx ↦ by
      have hcd : ContDiffAt ℝ ∞ f_t x := by
        change ContDiffAt ℝ ∞ (vorticityMag u ∘ fun y : Vec3 ↦ (y, t)) x
        exact (contDiffAt_vorticityMag_of_pos hu hx.1).comp x
          (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ fun _ : Vec3 ↦ t)).contDiffAt
      exact hcd.differentiableAt (by simp)
    have hjac_eq : ∀ x : Vec3, (fderiv ℝ f_t x).adjoint.normDet = ‖∇ f_t x‖ := fun x ↦ by
      rw [ContinuousLinearMap.normDet_adjoint_eq_norm, gradient, LinearIsometryEquiv.norm_map]
    have hsurj_t : ∀ x ∈ R_set t, Function.Surjective (fderiv ℝ f_t x) := fun x hx ↦ by
      have hpos : 0 < (fderiv ℝ f_t x).toLinearMap.adjoint.normDet := by
        change 0 < (fderiv ℝ f_t x).adjoint.normDet
        rw [hjac_eq]; exact hx.2
      exact LinearMap.normDet_adjoint_pos_iff.mp hpos
    let g : Vec3 → ℝ≥0∞ := fun x ↦
      if 0 < f_t x then ENNReal.ofReal (f_t x ^ (p - 2) * ‖∇ f_t x‖) else 0
    have hg_meas : Measurable g := by
      have hgrad_m : Measurable (fun x : Vec3 ↦ ‖∇ f_t x‖) := by
        have heq : (fun x : Vec3 ↦ ‖∇ f_t x‖) = fun x ↦ ‖fderiv ℝ f_t x‖ := funext fun x ↦ by
          rw [gradient, LinearIsometryEquiv.norm_map]
        rw [heq]; exact continuous_norm.measurable.comp (measurable_fderiv ℝ f_t)
      have hf_m : Measurable f_t :=
        (hcont_f.comp (continuous_id.prodMk continuous_const)).measurable
      exact (ENNReal.measurable_ofReal.comp ((hf_m.pow_const (p - 2)).mul hgrad_m)).ite
        (isOpen_lt continuous_const
          (hcont_f.comp (continuous_id.prodMk continuous_const))).measurableSet
        measurable_const
    have hcoarea :=
      MeasureTheory.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
        hR_open.measurableSet.nullMeasurableSet hd_t hsurj_t hg_meas
    have hdim : Module.finrank ℝ Vec3 - Module.finrank ℝ ℝ = 2 := by
      simp [finrank_euclideanSpace]
    rw [hdim] at hcoarea
    have h_lhs_eq : (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (p - 2)) *
        ∫⁻ x in R_set t ∩ f_t ⁻¹' {a}, ENNReal.ofReal ‖∇ f_t x‖ ∂μHE[2]) =
        ∫⁻ a : ℝ, ∫⁻ x in R_set t ∩ f_t ⁻¹' {a}, g x ∂μHE[2] := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun a ↦ ?_
      have hfib_m : MeasurableSet (R_set t ∩ f_t ⁻¹' {a}) :=
        hR_open.measurableSet.inter ((isClosed_singleton.preimage
          (hcont_f.comp (continuous_id.prodMk continuous_const))).measurableSet)
      by_cases ha : 0 < a
      · rw [indicator_of_mem ha, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun hfib_m fun x hx ↦ ?_
        have hfx : f_t x = a := hx.2
        have hfx_pos : 0 < f_t x := hfx ▸ ha
        dsimp only [g]
        split_ifs
        rw [hfx, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
      · rw [indicator_of_notMem ha, ← lintegral_indicator hfib_m]
        symm
        refine (lintegral_congr fun x ↦ ?_).trans (lintegral_zero (μ := μHE[2]))
        by_cases hx : x ∈ R_set t ∩ f_t ⁻¹' {a}
        · have hfx : f_t x = a := hx.2
          have hnot : ¬0 < f_t x := by linarith
          rw [indicator_of_mem hx]
          dsimp only [g]
          split_ifs
          rfl
        · exact indicator_of_notMem hx _
    rw [h_lhs_eq, ← hcoarea, ← lintegral_indicator hR_open.measurableSet]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxR : x ∈ R_set t
    · rw [indicator_of_mem hxR, hjac_eq]
      dsimp only [g, f_t]
      have hxR1 : 0 < vorticityMag u (x, t) := hxR.1
      split_ifs
      rw [← ENNReal.ofReal_mul (norm_nonneg _)]
      congr 1; ring
    · rw [indicator_of_notMem hxR]
      symm
      by_cases hf0 : 0 < f_t x
      · have hg0 : ‖∇ f_t x‖ = 0 := le_antisymm (not_lt.mp fun hg ↦ hxR ⟨hf0, hg⟩) (norm_nonneg _)
        change ENNReal.ofReal (f_t x ^ (p - 2) * ‖∇ f_t x‖ ^ 2) = 0
        rw [hg0, sq, mul_zero, mul_zero, ENNReal.ofReal_zero]
      · have hfeq0 : f_t x = 0 :=
          le_antisymm (not_lt.mp hf0)
            (by change 0 ≤ vorticityMag u (x, t); rw [vorticityMag_def]; exact norm_nonneg _)
        have hw0 : vorticity u (x, t) = 0 :=
          norm_eq_zero.mp (by rw [← vorticityMag_def]; exact hfeq0)
        have hfn : f_t = fun y ↦ ‖vorticity u (y, t)‖ :=
          funext fun y ↦ vorticityMag_def u (y, t)
        change ENNReal.ofReal (f_t x ^ (p - 2) * ‖∇ f_t x‖ ^ 2) = 0
        rw [hfn, gradient_norm_eq_zero_of_eq_zero (w := fun y ↦ vorticity u (y, t)) hw0,
          norm_zero, sq, mul_zero, mul_zero, ENNReal.ofReal_zero]
  calc
    (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (p - 2)) *
        ENNReal.ofReal (∫ t in Icc t₀ t₁, ∫ x in {x : Vec3 | vorticityMag u (x, t) = a},
          ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]))
      = ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (p - 2)) *
          ∫⁻ t in Icc t₀ t₁, ∫⁻ x in R_set t ∩ (fun x ↦ vorticityMag u (x, t)) ⁻¹' {a},
            ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae_ofReal] with a heq
        rw [heq]
    _ = ∫⁻ a in Ioi (0 : ℝ), ∫⁻ t in Icc t₀ t₁, ENNReal.ofReal (a ^ (p - 2)) *
          ∫⁻ x in R_set t ∩ (fun x ↦ vorticityMag u (x, t)) ⁻¹' {a},
            ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] :=
        setLIntegral_congr_fun measurableSet_Ioi fun a _ ↦
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ t in Icc t₀ t₁, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (p - 2)) *
          ∫⁻ x in R_set t ∩ (fun x ↦ vorticityMag u (x, t)) ⁻¹' {a},
            ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] := by
        have hm_joint : Measurable (Function.uncurry fun (a t : ℝ) ↦ ENNReal.ofReal (a ^ (p - 2)) *
            ∫⁻ x in R_set t ∩ (fun x ↦ vorticityMag u (x, t)) ⁻¹' {a},
              ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) := by
          have heq_f : (Function.uncurry fun (a t : ℝ) ↦ ENNReal.ofReal (a ^ (p - 2)) *
              ∫⁻ x in R_set t ∩ (fun x ↦ vorticityMag u (x, t)) ⁻¹' {a},
                ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) =
              fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ (p - 2)) *
                ∫⁻ x in {x : Vec3 | 0 < vorticityMag u (x, q.2) ∧
                    0 < ‖∇ (fun y ↦ vorticityMag u (y, q.2)) x‖} ∩
                    (fun x ↦ vorticityMag u (x, q.2)) ⁻¹' {q.1},
                  ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, q.2)) x‖ ∂μHE[2] :=
            funext fun ⟨a, t⟩ ↦ rfl
          rw [heq_f]
          exact (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const (p - 2))).mul
            (measurable_swap_iff.mpr (measurable_regular_fiber_lintegral hu))
        exact lintegral_lintegral_swap
          (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume.restrict (Icc t₀ t₁))
          hm_joint.aemeasurable
    _ = ∫⁻ t in Icc t₀ t₁, ∫⁻ x : Vec3,
          ENNReal.ofReal (vorticityMag u (x, t) ^ (p - 2) *
            ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2) :=
        setLIntegral_congr_fun measurableSet_Icc h_coarea_t
    _ = ∫⁻ z in spacetimeSlab t₀ t₁,
          ENNReal.ofReal (vorticityMag u z ^ (p - 2) *
            ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) := by
        have hm_amp : Measurable (fun z : Spacetime3 ↦ ENNReal.ofReal
            (vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2)) := by
          refine ENNReal.measurable_ofReal.comp
            (((hcont_f.measurable.pow_const (p - 2)).mul ?_))
          have hgrad_m : Measurable (fun z : Spacetime3 ↦
              ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖) := by
            have heq : (fun z : Spacetime3 ↦ ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖) =
                fun z ↦ ‖(fderiv ℝ (vorticityMag u) z).comp
                  (ContinuousLinearMap.inl ℝ Vec3 ℝ)‖ := funext fun z ↦ by
              rw [gradient, LinearIsometryEquiv.norm_map]
              congr 1; ext v
              by_cases hpos : 0 < vorticityMag u z
              · have hd := ((contDiffAt_vorticityMag_of_pos hu hpos).differentiableAt
                  (by simp)).hasFDerivAt
                have hc : HasFDerivAt (fun y : Vec3 ↦ (y, z.2))
                    (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
                  (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
                exact congr_arg (· v) (hd.comp z.1 hc).fderiv
              · have hf0 : vorticityMag u z = 0 :=
                  le_antisymm (not_lt.mp hpos) (by rw [vorticityMag_def]; exact norm_nonneg _)
                have hw0 : vorticity u (z.1, z.2) = 0 :=
                  norm_eq_zero.mp (by rw [← vorticityMag_def]; exact hf0)
                have h1 : ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1 = 0 := by
                  have hfn : (fun y ↦ vorticityMag u (y, z.2)) = fun y ↦ ‖vorticity u (y, z.2)‖ :=
                    funext fun y ↦ vorticityMag_def u (y, z.2)
                  rw [hfn]; exact gradient_norm_eq_zero_of_eq_zero hw0
                have h2 : fderiv ℝ (vorticityMag u) z = 0 := by
                  by_cases hd : DifferentiableAt ℝ (vorticityMag u) z
                  · have hmin : IsLocalMin (vorticityMag u) z :=
                      Eventually.of_forall fun q ↦ by
                        rw [hf0, vorticityMag_def]; exact norm_nonneg _
                    exact hmin.fderiv_eq_zero
                  · exact fderiv_zero_of_not_differentiableAt hd
                have h3 : fderiv ℝ (fun y ↦ vorticityMag u (y, z.2)) z.1 = 0 := by
                  have h := congr_arg (InnerProductSpace.toDual ℝ Vec3) h1
                  rw [gradient, LinearIsometryEquiv.apply_symm_apply, map_zero] at h
                  exact h
                rw [h3, h2, ContinuousLinearMap.zero_comp]
            rw [heq]
            exact continuous_norm.measurable.comp
              (((ContinuousLinearMap.compL ℝ Vec3 Spacetime3 ℝ).flip
                (ContinuousLinearMap.inl ℝ Vec3 ℝ)).continuous.measurable.comp
                (measurable_fderiv ℝ (vorticityMag u)))
          exact hgrad_m.pow_const 2
        rw [spacetimeSlab_def, Measure.volume_eq_prod, ← Measure.prod_restrict,
          Measure.restrict_univ, lintegral_prod_symm' _ hm_amp]

/-- **Weighted threshold reconstruction (`\label{thm:layercake}` in $[0, \infty]$)**:
for every $p > 1$, $\nu \ge 0$, and smooth decaying Navier–Stokes solution on $[t_0, t_1]$
($t_0 \le t_1$),
$\widehat{\mathfrak{Q}}_{p,I} = \int_0^\infty a^{p-2} \widehat{Q}_I(a)\,da =
\frac{\nu}{p-1}\iint_I f^p|\nabla\xi|^2 + \nu\iint_I f^{p-2}|\nabla f|^2$. -/
theorem weightedThresholdIntegral_eq_dissipativeLayerCake {ν p t₀ t₁ : ℝ}
    {u : Spacetime3 → Vec3} {pres : Spacetime3 → ℝ} (hp : 1 < p) (hν : 0 ≤ ν)
    (hns : IsSmoothNavierStokesOn ν t₀ t₁ u pres) (ht : t₀ ≤ t₁)
    (hdec : HasUniformVorticityDecayOn t₀ t₁ u) :
    weightedThresholdIntegral p u t₀ t₁ = dissipativeLayerCake ν p u t₀ t₁ := by
  have hu : ContDiff ℝ ∞ u := (isSmoothNavierStokesOn_iff.mp hns).1
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  let R_set : ℝ → Set Vec3 := fun t ↦ {x : Vec3 |
    0 < vorticityMag u (x, t) ∧ 0 < ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖}
  let L_set : ℝ → ℝ → Set Vec3 := fun t a ↦ {x : Vec3 | vorticityMag u (x, t) = a}
  have hae := ae_thresholdFunctional_eq hns ht hdec
  rw [weightedThresholdIntegral_def]
  have h1 : (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (p - 2) * thresholdFunctional u t₀ t₁ a)) =
      ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (p - 2) * thresholdDissipation ν u t₀ t₁ a) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with a ha
    rw [ha]
  have hsplit : ∀ a ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (a ^ (p - 2) * thresholdDissipation ν u t₀ t₁ a) =
        ENNReal.ofReal ν * (ENNReal.ofReal (a ^ (p - 2)) *
          ENNReal.ofReal (∫ z in superlevelSlab u t₀ t₁ a,
            vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z))) +
        ENNReal.ofReal ν * (ENNReal.ofReal (a ^ (p - 2)) *
          ENNReal.ofReal (∫ t in Icc t₀ t₁, ∫ x in L_set t a,
            ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2])) := fun a ha ↦ by
    have ha_nn : 0 ≤ a ^ (p - 2) := Real.rpow_nonneg (ha : 0 < a).le _
    have hd1_nn : 0 ≤ ∫ z in superlevelSlab u t₀ t₁ a,
        vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z) :=
      integral_nonneg fun z ↦ mul_nonneg (by rw [vorticityMag_def]; exact norm_nonneg _)
        (velGradNormSq_nonneg _)
    have hd2_nn : 0 ≤ ∫ t in Icc t₀ t₁, ∫ x in L_set t a,
        ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] :=
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
    rw [thresholdDissipation_def, mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    · rw [show a ^ (p - 2) * (ν * ∫ z in superlevelSlab u t₀ t₁ a,
            vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)) =
          ν * (a ^ (p - 2) * ∫ z in superlevelSlab u t₀ t₁ a,
            vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)) by ring,
        ENNReal.ofReal_mul hν, ENNReal.ofReal_mul ha_nn]
    · rw [show a ^ (p - 2) * (ν * ∫ t in Icc t₀ t₁, ∫ x in L_set t a,
            ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) =
          ν * (a ^ (p - 2) * ∫ t in Icc t₀ t₁, ∫ x in L_set t a,
            ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) by ring,
        ENNReal.ofReal_mul hν, ENNReal.ofReal_mul ha_nn]
  have hae_surf : (fun a : ℝ ↦ ENNReal.ofReal ν * (ENNReal.ofReal (a ^ (p - 2)) *
      ENNReal.ofReal (∫ t in Icc t₀ t₁, ∫ x in L_set t a,
        ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]))) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun a : ℝ ↦ ENNReal.ofReal ν * (ENNReal.ofReal (a ^ (p - 2)) *
        ∫⁻ t in Icc t₀ t₁, ∫⁻ x in R_set t ∩ (fun x ↦ vorticityMag u (x, t)) ⁻¹' {a},
          ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) := by
    filter_upwards [ae_ofReal_integral_levelSet_eq_lintegral_regular_fiber hu hdec] with a ha
    dsimp only [L_set, R_set]
    rw [ha]
  have hm_rhs : AEMeasurable (fun a : ℝ ↦ ENNReal.ofReal ν * (ENNReal.ofReal (a ^ (p - 2)) *
      ENNReal.ofReal (∫ t in Icc t₀ t₁, ∫ x in L_set t a,
        ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]))) (volume.restrict (Ioi (0 : ℝ))) := by
    have hm_fib : Measurable (fun a : ℝ ↦
        ∫⁻ t in Icc t₀ t₁, ∫⁻ x in R_set t ∩ (fun x ↦ vorticityMag u (x, t)) ⁻¹' {a},
          ENNReal.ofReal ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]) :=
      (measurable_swap_iff.mpr (measurable_regular_fiber_lintegral hu)).lintegral_prod_right'
    refine (((ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 2))).mul
      hm_fib).const_mul _).aemeasurable.congr hae_surf.symm
  rw [h1, setLIntegral_congr_fun measurableSet_Ioi hsplit, lintegral_add_right' _ hm_rhs,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    directional_layercake_lintegral hp hu hdec, surface_layercake_lintegral hu hdec,
    dissipativeLayerCake_def, ← mul_assoc, ← ENNReal.ofReal_mul hν, mul_one_div]

/-- **Weighted threshold reconstruction (`\label{thm:layercake}` in $\mathbb{R}$)**:
when $\nu > 0$ and the dissipative layer-cake integral is finite, the real-valued Bochner
weighted threshold integral $\int_0^\infty a^{p-2}\widehat{Q}_I(a)\,da$ equals
$\frac{\nu}{p-1}\iint_I f^p|\nabla\xi|^2 + \nu\iint_I f^{p-2}|\nabla f|^2$. -/
theorem weightedThresholdReal_eq_dissipativeLayerCakeReal {ν p t₀ t₁ : ℝ}
    {u : Spacetime3 → Vec3} {pres : Spacetime3 → ℝ} (hp : 1 < p) (hν : 0 < ν)
    (hns : IsSmoothNavierStokesOn ν t₀ t₁ u pres) (ht : t₀ ≤ t₁)
    (hdec : HasUniformVorticityDecayOn t₀ t₁ u)
    (hfin : dissipativeLayerCake ν p u t₀ t₁ ≠ ⊤) :
    weightedThresholdReal p u t₀ t₁ = dissipativeLayerCakeReal ν p u t₀ t₁ := by
  have hu : ContDiff ℝ ∞ u := (isSmoothNavierStokesOn_iff.mp hns).1
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hcont_f := continuous_vorticityMag_aux hu2
  have hae := ae_thresholdFunctional_eq hns ht hdec
  have hnonneg : ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ a ^ (p - 2) * thresholdFunctional u t₀ t₁ a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae] with a ha heq
    rw [heq, thresholdDissipation_def]
    have ha_nn : 0 ≤ a ^ (p - 2) := Real.rpow_nonneg (ha : 0 < a).le _
    have hd1 : 0 ≤ ∫ z in superlevelSlab u t₀ t₁ a,
        vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z) :=
      integral_nonneg fun z ↦ mul_nonneg (by rw [vorticityMag_def]; exact norm_nonneg _)
        (velGradNormSq_nonneg _)
    have hd2 : 0 ≤ ∫ t in Icc t₀ t₁, ∫ x in {x : Vec3 | vorticityMag u (x, t) = a},
        ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] :=
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
    exact mul_nonneg ha_nn (add_nonneg (mul_nonneg hν.le hd1) (mul_nonneg hν.le hd2))
  have haesm : AEStronglyMeasurable (fun a : ℝ ↦ a ^ (p - 2) * thresholdFunctional u t₀ t₁ a)
      (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 : (fun a : ℝ ↦ a ^ (p - 2) * thresholdFunctional u t₀ t₁ a)
        =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun a : ℝ ↦ a ^ (p - 2) * thresholdDissipation ν u t₀ t₁ a := by
      filter_upwards [hae] with a ha; rw [ha]
    refine AEStronglyMeasurable.congr ?_ h1.symm
    have h2 : (fun a : ℝ ↦ a ^ (p - 2) * thresholdDissipation ν u t₀ t₁ a)
        =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun a : ℝ ↦ (ENNReal.ofReal (a ^ (p - 2) * thresholdDissipation ν u t₀ t₁ a)).toReal := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      have ha_nn : 0 ≤ a ^ (p - 2) := Real.rpow_nonneg (ha : 0 < a).le _
      have hd1 : 0 ≤ ∫ z in superlevelSlab u t₀ t₁ a,
          vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z) :=
        integral_nonneg fun z ↦ mul_nonneg (by rw [vorticityMag_def]; exact norm_nonneg _)
          (velGradNormSq_nonneg _)
      have hd2 : 0 ≤ ∫ t in Icc t₀ t₁, ∫ x in {x : Vec3 | vorticityMag u (x, t) = a},
          ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] :=
        integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
      have hnn : 0 ≤ a ^ (p - 2) * thresholdDissipation ν u t₀ t₁ a := by
        rw [thresholdDissipation_def]
        exact mul_nonneg ha_nn (add_nonneg (mul_nonneg hν.le hd1) (mul_nonneg hν.le hd2))
      rw [ENNReal.toReal_ofReal hnn]
    refine AEStronglyMeasurable.congr ?_ h2.symm
    have h_eq_w : (fun a : ℝ ↦ ENNReal.ofReal (a ^ (p - 2) * thresholdDissipation ν u t₀ t₁ a))
        =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun a : ℝ ↦ ENNReal.ofReal (a ^ (p - 2) * thresholdFunctional u t₀ t₁ a) := by
      filter_upwards [hae] with a ha; rw [ha]
    have hm_w : Measurable
        (fun a : ℝ ↦ ENNReal.ofReal (a ^ (p - 2) * thresholdFunctional u t₀ t₁ a)) := by
      have hm_tf : Measurable (fun a : ℝ ↦ thresholdFunctional u t₀ t₁ a) := by
        rw [funext (thresholdFunctional_def u t₀ t₁)]
        have h_sup_m : Measurable (fun a : ℝ ↦
            ∫ z in superlevelSlab u t₀ t₁ a, stretchingRate u z * vorticityMag u z) := by
          have heq_s : (fun a : ℝ ↦ ∫ z in superlevelSlab u t₀ t₁ a,
              stretchingRate u z * vorticityMag u z) =
              fun a : ℝ ↦ ∫ z in spacetimeSlab t₀ t₁,
                (Ioi a).indicator (fun _ ↦ (1 : ℝ)) (vorticityMag u z) *
                  (stretchingRate u z * vorticityMag u z) := funext fun a ↦ by
            have hm_sup : MeasurableSet (superlevelSlab u t₀ t₁ a) := by
              have h_eq : superlevelSlab u t₀ t₁ a =
                  spacetimeSlab t₀ t₁ ∩ {z | a < vorticityMag u z} := by
                ext z; simp [superlevelSlab_def, spacetimeSlab_def]
              rw [h_eq]
              exact (MeasurableSet.univ.prod measurableSet_Icc).inter
                (isOpen_lt continuous_const hcont_f).measurableSet
            rw [← integral_indicator hm_sup, spacetimeSlab_def,
              ← integral_indicator (MeasurableSet.univ.prod measurableSet_Icc)]
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            by_cases hzt : z.2 ∈ Icc t₀ t₁
            · by_cases hza : a < vorticityMag u z
              · rw [indicator_of_mem (mem_superlevelSlab_iff.mpr ⟨hzt, hza⟩),
                  indicator_of_mem (show z ∈ univ ×ˢ Icc t₀ t₁ from ⟨trivial, hzt⟩),
                  indicator_of_mem hza, one_mul]
              · rw [indicator_of_notMem (fun hc ↦ hza (mem_superlevelSlab_iff.mp hc).2),
                  indicator_of_mem (show z ∈ univ ×ˢ Icc t₀ t₁ from ⟨trivial, hzt⟩),
                  indicator_of_notMem hza, zero_mul]
            · rw [indicator_of_notMem (fun hc ↦ hzt (mem_superlevelSlab_iff.mp hc).1),
                indicator_of_notMem (fun hc : z ∈ univ ×ˢ Icc t₀ t₁ ↦ hzt hc.2)]
          rw [heq_s]
          refine StronglyMeasurable.measurable ?_
          refine StronglyMeasurable.integral_prod_right ?_
          have hset_o : IsOpen {q : ℝ × Spacetime3 | q.1 < vorticityMag u q.2} :=
            isOpen_lt continuous_fst (hcont_f.comp continuous_snd)
          have hfn_eq : (Function.uncurry fun (a : ℝ) (z : Spacetime3) ↦
              (Ioi a).indicator (fun _ ↦ (1 : ℝ)) (vorticityMag u z) *
                (stretchingRate u z * vorticityMag u z)) =
              fun q : ℝ × Spacetime3 ↦
                {r : ℝ × Spacetime3 | r.1 < vorticityMag u r.2}.indicator (fun _ ↦ (1 : ℝ)) q *
                  (stretchingRate u q.2 * vorticityMag u q.2) := by
            funext ⟨a, z⟩
            simp only [Function.uncurry_apply_pair]
            congr 1
          rw [hfn_eq]
          have hm_str : Measurable
              (fun z : Spacetime3 ↦ stretchingRate u z * vorticityMag u z) := by
            have h_eq : (fun z : Spacetime3 ↦ stretchingRate u z * vorticityMag u z) =
                fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3,
                  vorticityDir u z i * strainTensor u z i j *
                    vorticityDir u z j * vorticityMag u z :=
              funext fun z ↦ by
                rw [stretchingRate_apply, Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
            rw [h_eq]
            refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
            have hm_dir : ∀ k : Fin 3, Measurable (fun z : Spacetime3 ↦ vorticityDir u z k) :=
              fun k ↦
                ((continuous_vorticityMag_aux hu2).measurable.inv).mul
                  ((proj k : Vec3 →L[ℝ] ℝ).measurable.comp
                    (contDiff_one_vorticity_aux hu2).continuous.measurable)
            have hm_str_ij : Measurable (fun z : Spacetime3 ↦ strainTensor u z i j) := by
              have h_s : (fun z : Spacetime3 ↦ strainTensor u z i j) =
                  fun z ↦ (1 / 2 : ℝ) * (fderiv ℝ (fun q : Spacetime3 ↦ u q i) z (single j 1, 0) +
                    fderiv ℝ (fun q : Spacetime3 ↦ u q j) z (single i 1, 0)) := funext fun z ↦ by
                rw [strainTensor_apply, spatialVelGrad_apply, gradient_apply_eq_fderiv,
                  spatialVelGrad_apply, gradient_apply_eq_fderiv]
                have hc : HasFDerivAt (fun y : Vec3 ↦ (y, z.2))
                    (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
                  (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
                have h1 : fderiv ℝ (fun y ↦ u (y, z.2) i) z.1 (single j 1) =
                    fderiv ℝ (fun q : Spacetime3 ↦ u q i) z (single j 1, 0) :=
                  congr_arg (· (single j 1))
                    (((((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hu).differentiable
                      (by simp) z).hasFDerivAt).comp z.1 hc).fderiv
                have h2 : fderiv ℝ (fun y ↦ u (y, z.2) j) z.1 (single i 1) =
                    fderiv ℝ (fun q : Spacetime3 ↦ u q j) z (single i 1, 0) :=
                  congr_arg (· (single i 1))
                    (((((proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hu).differentiable
                      (by simp) z).hasFDerivAt).comp z.1 hc).fderiv
                rw [h1, h2]
              rw [h_s]
              exact measurable_const.mul
                (((ContinuousLinearMap.apply ℝ ℝ (single j 1, 0)).continuous.measurable.comp
                  (measurable_fderiv ℝ (fun q : Spacetime3 ↦ u q i))).add
                  ((ContinuousLinearMap.apply ℝ ℝ (single i 1, 0)).continuous.measurable.comp
                    (measurable_fderiv ℝ (fun q : Spacetime3 ↦ u q j))))
            exact ((((hm_dir i).mul hm_str_ij).mul (hm_dir j)).mul hcont_f.measurable)
          exact ((measurable_const.indicator hset_o.measurableSet).mul
            (hm_str.comp measurable_snd)).stronglyMeasurable
        have h_end_m : ∀ t : ℝ, Measurable (fun a : ℝ ↦
            ∫ x : Vec3, posPart (vorticityMag u (x, t) - a)) := fun t ↦ by
          have hm_pair : StronglyMeasurable
              (Function.uncurry fun (a : ℝ) (x : Vec3) ↦ posPart (vorticityMag u (x, t) - a)) :=
            ((continuous_id.max continuous_const).comp
              ((hcont_f.comp (continuous_snd.prodMk continuous_const)).sub
                continuous_fst)).measurable.stronglyMeasurable
          exact hm_pair.integral_prod_right.measurable
        exact h_sup_m.sub ((h_end_m t₁).sub (h_end_m t₀))
      exact ENNReal.measurable_ofReal.comp ((measurable_id.pow_const (p - 2)).mul hm_tf)
    exact (hm_w.ennreal_toReal.aemeasurable.congr
      (h_eq_w.mono fun _ h ↦ congr_arg ENNReal.toReal h.symm)).aestronglyMeasurable
  rw [weightedThresholdReal_def,
    integral_eq_lintegral_of_nonneg_ae hnonneg haesm,
    ← weightedThresholdIntegral_def,
    weightedThresholdIntegral_eq_dissipativeLayerCake hp hν.le hns ht hdec,
    dissipativeLayerCake_def, dissipativeLayerCakeReal_def]
  rw [dissipativeLayerCake_def] at hfin
  obtain ⟨ht1, ht2⟩ := ENNReal.add_ne_top.mp hfin
  rw [ENNReal.toReal_add ht1 ht2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg hν.le (by linarith)), ENNReal.toReal_ofReal hν.le]
  have hopen : IsOpen {z : Spacetime3 | 0 < vorticityMag u z} := isOpen_lt continuous_const hcont_f
  have h_dir_int : (∫⁻ z in spacetimeSlab t₀ t₁, ENNReal.ofReal
      (vorticityMag u z ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) z))).toReal =
      ∫ z in spacetimeSlab t₀ t₁,
        vorticityMag u z ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) z) := by
    refine (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z ↦ mul_nonneg
        (Real.rpow_nonneg (by rw [vorticityMag_def]; exact norm_nonneg _) _)
        (velGradNormSq_nonneg _)) ?_).symm
    refine AEStronglyMeasurable.congr ?_
      (Eventually.of_forall fun z ↦ ENNReal.toReal_ofReal
        (mul_nonneg (Real.rpow_nonneg (by rw [vorticityMag_def]; exact norm_nonneg _) _)
          (velGradNormSq_nonneg _)))
    have hm1 : Measurable (fun z : Spacetime3 ↦
        vorticityMag u z ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) z)) := by
      have heq : (fun z : Spacetime3 ↦
          vorticityMag u z ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) z)) =
          fun z ↦ if z ∈ {w : Spacetime3 | 0 < vorticityMag u w} then
            vorticityMag u z ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) z)
          else 0 := funext fun z ↦ by
        simp only [mem_ofPred_eq]
        split_ifs with hp_z
        · rfl
        · have hf0 : vorticityMag u z = 0 :=
            le_antisymm (not_lt.mp hp_z) (by rw [vorticityMag_def]; exact norm_nonneg _)
          rw [hf0, Real.zero_rpow (by linarith : p ≠ 0), zero_mul]
      rw [heq]
      have hcont_dir : ContinuousOn (fun z : Spacetime3 ↦
          velGradNormSq (spatialVelGrad (vorticityDir u) z))
          {z : Spacetime3 | 0 < vorticityMag u z} := by
        have hω_cd := contDiff_one_vorticity_aux hu2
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
          exact (((hnsq.contDiffAt (x := w)).rpow contDiffAt_const hpos_sq).smul
            (hω_cd.contDiffAt (x := w)))
        refine hopen.continuousOn_iff.mpr fun z hz ↦ ?_
        have hdir_cd := hdir_cd_all z hz
        have hcomp_cont : ∀ (i j : Fin 3),
            ContinuousAt (fun w : Spacetime3 ↦ spatialVelGrad (vorticityDir u) w i j ^ 2) z :=
          fun i j ↦ by
            have hev : (fun w : Spacetime3 ↦ spatialVelGrad (vorticityDir u) w i j ^ 2) =ᶠ[𝓝 z]
                fun w ↦ (fderiv ℝ (fun q : Spacetime3 ↦ vorticityDir u q i) w
                  (single j 1, 0)) ^ 2 := by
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
            exact ((hpi_z.fderiv_right (m := 0) (by norm_num)).clm_apply
              contDiffAt_const).continuousAt.pow 2
        rw [show (fun w : Spacetime3 ↦ velGradNormSq (spatialVelGrad (vorticityDir u) w)) =
            fun w ↦ ∑ i : Fin 3, ∑ j : Fin 3, spatialVelGrad (vorticityDir u) w i j ^ 2 from
          funext fun _ ↦ velGradNormSq_apply _]
        simp only [Fin.sum_univ_three]
        exact ((((hcomp_cont 0 0).add (hcomp_cont 0 1)).add (hcomp_cont 0 2)).add
          (((hcomp_cont 1 0).add (hcomp_cont 1 1)).add (hcomp_cont 1 2))).add
          (((hcomp_cont 2 0).add (hcomp_cont 2 1)).add (hcomp_cont 2 2))
      exact measurable_ite_lc hopen
        ((hcont_f.continuousOn.rpow continuousOn_const fun _ h ↦ Or.inl (ne_of_gt h)).mul hcont_dir)
    exact (ENNReal.measurable_ofReal.comp hm1).ennreal_toReal.aestronglyMeasurable
  have h_amp_int : (∫⁻ z in spacetimeSlab t₀ t₁, ENNReal.ofReal
      (vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2)).toReal =
      ∫ z in spacetimeSlab t₀ t₁,
        vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 := by
    refine (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z ↦ mul_nonneg
        (Real.rpow_nonneg (by rw [vorticityMag_def]; exact norm_nonneg _) _)
        (sq_nonneg _)) ?_).symm
    refine AEStronglyMeasurable.congr ?_
      (Eventually.of_forall fun z ↦ ENNReal.toReal_ofReal
        (mul_nonneg (Real.rpow_nonneg (by rw [vorticityMag_def]; exact norm_nonneg _) _)
          (sq_nonneg _)))
    have hm2 : Measurable (fun z : Spacetime3 ↦
        vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) := by
      by_cases hp2 : p = 2
      · subst hp2
        simp only [sub_self, Real.rpow_zero, one_mul]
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
        exact measurable_ite_lc hopen ((continuousOn_spatialGrad_vorticityMag_aux hu).pow 2)
      · have hp2' : p - 2 ≠ 0 := sub_ne_zero.mpr hp2
        have heq : (fun z : Spacetime3 ↦
            vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) =
            fun z ↦ if z ∈ {w : Spacetime3 | 0 < vorticityMag u w} then
              vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2
            else 0 := funext fun z ↦ by
          simp only [mem_ofPred_eq]
          split_ifs with hp_z
          · rfl
          · have hf0 : vorticityMag u z = 0 :=
              le_antisymm (not_lt.mp hp_z) (by rw [vorticityMag_def]; exact norm_nonneg _)
            rw [hf0, Real.zero_rpow hp2', zero_mul]
        rw [heq]
        exact measurable_ite_lc hopen
          ((hcont_f.continuousOn.rpow continuousOn_const fun _ h ↦ Or.inl (ne_of_gt h)).mul
            ((continuousOn_spatialGrad_vorticityMag_aux hu).pow 2))
    exact (ENNReal.measurable_ofReal.comp hm2).ennreal_toReal.aestronglyMeasurable
  rw [h_dir_int, h_amp_int]

end Papers.arxiv_2605_01873
