module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Meng, Yuzhou Tian, Bing Xie, Meirong
   Zhang, "Characterization of Maximizers for Sums of the First Two Eigenvalues of
   Sturm-Liouville Operators", arXiv:2603.06019, https://arxiv.org/abs/2603.06019v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_06019/README.md.
-/

public import Papers.arxiv_2603_06019.AmbrosettiEquation
public import Papers.arxiv_2603_06019.Defs
public import Papers.arxiv_2603_06019.EigenvalueDerivative

import PaperLib.Analysis.Sobolev.Duality.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Attainment and Critical ODE System for `L^p` Maximizers (`1 < p < ∞`)

Proves unconditional attainment of `\check{\mathbf{M}}_p(r)` on the `L^p([0, 1])` sphere `S_p[r]`
for `1 < p < ∞` and `r > 0` by reflexivity and weak* spectral continuity, and constructs a
complete critical system witness `LpCriticalMaximizer p r` (`(E)`, `\label{se3p}`–`\label{H}`)
from the Euler–Lagrange variational equation and Sturm–Picone nodal theory.

## Main declarations

* `Papers.arxiv_2603_06019.exists_maximizer_potEigSum_lpSphere`
* `Papers.arxiv_2603_06019.exists_lpCriticalMaximizer`
* `Papers.arxiv_2603_06019.lpCriticalMaximizerOf`
* `Papers.arxiv_2603_06019.exists_lpCriticalMaximizer_two_one`
* `Papers.arxiv_2603_06019.lpCriticalMaximizer_periodic_ambrosetti`

## Source correspondence

* `sum-max-v1.tex`: Section 2.2 (`\label{Mrp}`, `(E)`,
  `\label{se3p}`–`\label{H}`, lines 470–517; `Remark a-p`, lines 532–575).

## Formalization notes

None.
-/

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace Papers.arxiv_2603_06019

public section

noncomputable section

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private instance instIsProbabilityMeasureIccEL :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩

private abbrev H10EL := TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2

/-! ### 1. Weak Sequential Compactness and Maximizer Attainment on `S_p[r]` -/

private lemma norm_le_of_tendsto_toWeakSpace {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {x : E} {r : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ r)
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    ‖x‖ ≤ r := by
  have hr_nn : 0 ≤ r := (norm_nonneg (u 0)).trans (hu 0)
  obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector'' (𝕜 := ℝ) x
  have hlim : Tendsto (fun n ↦ g (u n)) atTop (𝓝 (g x)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) g
  have hbd : ∀ n, g (u n) ≤ r := fun n ↦ by
    calc g (u n) ≤ ‖g (u n)‖ := le_abs_self _
      _ ≤ ‖g‖ * ‖u n‖ := g.le_opNorm (u n)
      _ ≤ 1 * r := mul_le_mul hg_norm (hu n) (norm_nonneg _) zero_le_one
      _ = r := one_mul r
  have hgx' : g x = ‖x‖ := by simpa using hgx
  rw [← hgx']
  exact le_of_tendsto' hlim hbd

private lemma radonMeasureOfLp_add {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q₁ q₂ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    radonMeasureOfLp (q₁ + q₂) = radonMeasureOfLp q₁ + radonMeasureOfLp q₂ := by
  ext s hs
  change (radonMeasureOfLp (q₁ + q₂)) s = (radonMeasureOfLp q₁ + radonMeasureOfLp q₂) s
  have hsub : Subtype.val '' s ⊆ Icc (0 : ℝ) 1 := Subtype.coe_image_subset _ _
  rw [RadonSignedMeasure.add_apply, radonMeasureOfLp_apply _ hs, radonMeasureOfLp_apply _ hs,
    radonMeasureOfLp_apply _ hs,
    ← integral_add ((integrableOn_of_lp q₁).mono_set hsub) ((integrableOn_of_lp q₂).mono_set hsub)]
  refine setIntegral_congr_ae (MeasurableSet.subtype_image measurableSet_Icc hs) ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_add q₁ q₂)] with t ht hts
  exact ht (hsub hts)

private lemma radonMeasureOfLp_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℝ)
    (q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    radonMeasureOfLp (c • q) = c • radonMeasureOfLp q := by
  ext s hs
  change (radonMeasureOfLp (c • q)) s = (c • radonMeasureOfLp q) s
  have hsub : Subtype.val '' s ⊆ Icc (0 : ℝ) 1 := Subtype.coe_image_subset _ _
  rw [RadonSignedMeasure.smul_apply, radonMeasureOfLp_apply _ hs, radonMeasureOfLp_apply _ hs,
    ← integral_const_mul]
  refine setIntegral_congr_ae (MeasurableSet.subtype_image measurableSet_Icc hs) ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_smul c q)] with t ht hts
  exact ht (hsub hts)

private lemma tendsto_toWeakDualIcc_of_tendsto_toWeakSpace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {q : ℕ → Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    {q₀ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (q n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) q₀))) :
    Tendsto (fun n ↦ ODE.toWeakDualIcc (radonMeasureOfLp (q n)))
      atTop (𝓝 (ODE.toWeakDualIcc (radonMeasureOfLp q₀))) := by
  rw [ODE.tendsto_toWeakDualIcc_iff]
  intro g
  let L_lin : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ODE.toWeakDualIcc (radonMeasureOfLp u) g
      map_add' := fun u₁ u₂ ↦ by
        rw [radonMeasureOfLp_add, ODE.toWeakDualIcc_add]; rfl
      map_smul' := fun c u ↦ by
        rw [radonMeasureOfLp_smul, ODE.toWeakDualIcc_smul, RingHom.id_apply]; rfl }
  let L : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ :=
    L_lin.mkContinuous ‖g‖ fun u ↦ by
      change |ODE.toWeakDualIcc (radonMeasureOfLp u) g| ≤ ‖g‖ * ‖u‖
      have hg_c : Continuous (fun t : ℝ ↦ g (Set.projIcc 0 1 zero_le_one t)) :=
        g.continuous.comp continuous_projIcc
      rw [toWeakDualIcc_radonMeasureOfLp_apply]
      calc |∫ t in Icc (0 : ℝ) 1, (u : ℝ → ℝ) t * g (Set.projIcc 0 1 zero_le_one t)|
          ≤ ∫ t in Icc (0 : ℝ) 1, |(u : ℝ → ℝ) t * g (Set.projIcc 0 1 zero_le_one t)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ t in Icc (0 : ℝ) 1, ‖g‖ * |(u : ℝ → ℝ) t| := by
            refine integral_mono_ae
              ((integrableOn_of_lp u).mul_continuousOn hg_c.continuousOn isCompact_Icc).norm
              ((integrableOn_of_lp u).norm.const_mul ‖g‖)
              (Eventually.of_forall fun t ↦ ?_)
            dsimp only
            rw [abs_mul, mul_comm, ← Real.norm_eq_abs (g _)]
            exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm _) (abs_nonneg _)
        _ = ‖g‖ * ‖radonMeasureOfLp u‖ := by
            rw [integral_const_mul, radonMeasureOfLp_def, ODE.norm_radonSignedMeasureOfIntegrable]
        _ ≤ ‖g‖ * ‖u‖ := mul_le_mul_of_nonneg_left (norm_radonMeasureOfLp_le u) (norm_nonneg g)
  have hlim := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) L
  simpa only [L, LinearMap.mkContinuous_apply, L_lin, LinearMap.coe_mk, AddHom.coe_mk,
    ODE.toWeakDualIcc_apply] using hlim

/-- **Existence of a nonpositive maximizer on `S_p[r]`** (`1 < p < ∞`, `r > 0`):
there exists `q_p ∈ S_p[r]` with `q_p ≤ 0` attaining `\check{\mathbf{M}}_p(r)`. -/
theorem exists_maximizer_potEigSum_lpSphere {p r : ℝ} (hp : 1 < p) (hr : 0 < r) :
    ∃ q : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1)),
      q ∈ lpSphere (ENNReal.ofReal p) r ∧ q ≤ 0 ∧
        potEigSum q = maxEigSumLp (ENNReal.ofReal p) r := by
  let P : ℝ≥0∞ := ENNReal.ofReal p
  have hp_fact : Fact (1 ≤ P) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have hp_lt : 1 < P := ENNReal.one_lt_ofReal.mpr hp
  have hp_top : P ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  obtain ⟨q_c, hqc_sph, hqc_le⟩ := exists_neg_const_mem_lpSphere P hr
  have hne : (potEigSum '' lpSphere P r).Nonempty := ⟨potEigSum q_c, q_c, hqc_sph, rfl⟩
  have hex_seq : ∀ n : ℕ, ∃ q ∈ lpSphere P r,
      maxEigSumLp P r - 1 / ((n : ℝ) + 1) < potEigSum q := fun n ↦ by
    have hlt : maxEigSumLp P r - 1 / ((n : ℝ) + 1) < sSup (potEigSum '' lpSphere P r) := by
      rw [← maxEigSumLp_def]; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨q, hq, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne hlt
    exact ⟨q, hq, hgt⟩
  choose q_seq hq_seq_sph hq_seq_gt using hex_seq
  have hbdd_range : IsBounded (range q_seq) := isBounded_iff_forall_norm_le.mpr
    ⟨r, by rintro _ ⟨n, rfl⟩; exact le_of_eq (mem_lpSphere_iff.mp (hq_seq_sph n))⟩
  have huc : UniformConvexSpace (Lp ℝ P (volume.restrict (Icc (0 : ℝ) 1))) :=
    MeasureTheory.Lp.uniformConvexSpace hp_lt hp_top
  have hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ P (volume.restrict (Icc (0 : ℝ) 1)))) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp := TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd_range
  obtain ⟨q₀, φ, hφ, hw⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (𝕜 := ℝ) (E := Lp ℝ P (volume.restrict (Icc (0 : ℝ) 1))) hcomp (fun n ↦ mem_range_self n)
  have hq₀_norm : ‖q₀‖ ≤ r := norm_le_of_tendsto_toWeakSpace
    (fun n ↦ le_of_eq (mem_lpSphere_iff.mp (hq_seq_sph (φ n)))) hw
  have hw_star := tendsto_toWeakDualIcc_of_tendsto_toWeakSpace hw
  have hpot_lim : Tendsto (fun n ↦ potEigSum (q_seq (φ n))) atTop (𝓝 (potEigSum q₀)) := by
    have h0 := ODE.tendsto_courantFischer_sturmForm_of_tendsto_weakDualIcc zero_lt_one hw_star 0
    have h1 := ODE.tendsto_courantFischer_sturmForm_of_tendsto_weakDualIcc zero_lt_one hw_star 1
    simpa only [potEigSum_of_one_le, mdeEigSum_def, ODE.mdeEigenvalue_def] using h0.add h1
  have hq₀_ge : maxEigSumLp P r ≤ potEigSum q₀ := by
    have hlb_lim : Tendsto (fun n ↦ maxEigSumLp P r - 1 / ((φ n : ℝ) + 1)) atTop
        (𝓝 (maxEigSumLp P r - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    rw [sub_zero] at hlb_lim
    exact le_of_tendsto_of_tendsto' hlb_lim hpot_lim fun n ↦ (hq_seq_gt (φ n)).le
  let q₁ : Lp ℝ P (volume.restrict (Icc (0 : ℝ) 1)) := -|q₀|
  have hq₁_le : q₁ ≤ q₀ := neg_le.mp (neg_le_abs q₀)
  have hq₁_np : q₁ ≤ 0 := neg_nonpos.mpr (abs_nonneg q₀)
  have hq₁_norm : ‖q₁‖ ≤ r := by
    have heq : ‖q₁‖ = ‖q₀‖ := by
      rw [norm_neg, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_abs q₀)]
      simp_rw [← Real.norm_eq_abs]
      rw [eLpNorm_norm (q₀ : ℝ → ℝ) (Lp.aestronglyMeasurable q₀)]
    exact heq.trans_le hq₀_norm
  rcases eq_or_lt_of_le (norm_nonneg q₁) with h0 | hpos
  · have hq₁_zero : q₁ = 0 := norm_eq_zero.mp h0.symm
    have hqc_le_q₀ : q_c ≤ q₀ := hqc_le.trans (hq₁_zero.symm.trans_le hq₁_le)
    refine ⟨q_c, hqc_sph, hqc_le, le_antisymm ?_ (hq₀_ge.trans (potEigSum_le_of_le hqc_le_q₀))⟩
    rw [maxEigSumLp_def]
    exact le_csSup (bddAbove_potEigSum_lpSphere (p := P) r) ⟨q_c, hqc_sph, rfl⟩
  · let c : ℝ := r / ‖q₁‖
    have hc_ge1 : 1 ≤ c := (one_le_div hpos).mpr hq₁_norm
    let q₂ : Lp ℝ P (volume.restrict (Icc (0 : ℝ) 1)) := c • q₁
    have hq₂_sph : q₂ ∈ lpSphere P r := by
      rw [mem_lpSphere_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hc_ge1)]
      exact div_mul_cancel₀ r hpos.ne'
    have hsmul_np : ∀ {a : ℝ}, 0 ≤ a → a • q₁ ≤ 0 := fun {a} ha ↦ by
      rw [← Lp.coeFn_le]
      filter_upwards [Lp.coeFn_smul a q₁, (Lp.coeFn_le q₁ 0).mpr hq₁_np,
        Lp.coeFn_zero ℝ P (volume.restrict (Icc (0 : ℝ) 1))] with t hs hle0 hz0
      rw [hs, Pi.smul_apply, smul_eq_mul, hz0, Pi.zero_apply]
      rw [hz0, Pi.zero_apply] at hle0
      exact mul_nonpos_of_nonneg_of_nonpos ha hle0
    have hq₂_np : q₂ ≤ 0 := hsmul_np (zero_le_one.trans hc_ge1)
    have hq₂_le_q₁ : q₂ ≤ q₁ := by
      have hsub : (c - 1) • q₁ ≤ 0 := hsmul_np (sub_nonneg.mpr hc_ge1)
      rwa [sub_smul, one_smul, sub_nonpos] at hsub
    refine ⟨q₂, hq₂_sph, hq₂_np, le_antisymm ?_
      (hq₀_ge.trans (potEigSum_le_of_le (hq₂_le_q₁.trans hq₁_le)))⟩
    rw [maxEigSumLp_def]
    exact le_csSup (bddAbove_potEigSum_lpSphere (p := P) r) ⟨q₂, hq₂_sph, rfl⟩

/-! ### 2. Pointwise Inversion of `|q|^{p-2} q = -u` and Global `C^2` ODE Extension -/

private lemma eq_neg_rpow_of_abs_rpow_mul_eq {p x u : ℝ} (hp : 1 < p) (hu : 0 ≤ u)
    (heq : |x| ^ (p - 2) * x = -u) :
    x = -(u ^ (conjExp p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hexp : conjExp p - 1 = 1 / (p - 1) := by
    rw [conjExp_def]; field_simp [hp1.ne']; ring
  rw [hexp]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [neg_zero] at heq
    rw [Real.zero_rpow (one_div_ne_zero hp1.ne'), neg_zero]
    by_contra hx0
    have habs_pos : 0 < |x| := abs_pos.mpr hx0
    have hmul_ne : |x| ^ (p - 2) * x ≠ 0 :=
      mul_ne_zero (Real.rpow_pos_of_pos habs_pos (p - 2)).ne' hx0
    exact hmul_ne heq
  · have hx_neg : x < 0 := by
      by_contra! hx_nn
      have hprod_nn : 0 ≤ |x| ^ (p - 2) * x :=
        mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _) hx_nn
      linarith
    have hnx_pos : 0 < -x := neg_pos.mpr hx_neg
    have hpow_eq : (-x) ^ (p - 1) = u := by
      have h1 : |x| ^ (p - 2) * x = -((-x) ^ (p - 1)) := by
        rw [abs_of_neg hx_neg, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hnx_pos.ne']
        ring
      linarith
    have hinv : -x = u ^ (1 / (p - 1)) := by
      rw [← hpow_eq, ← Real.rpow_mul hnx_pos.le, mul_one_div_cancel hp1.ne', Real.rpow_one]
    linarith

private lemma global_c2_extension_of_mdeSol {qCont y₀ dy₀ : ℝ → ℝ} {lam vel : ℝ}
    (hq_c : Continuous qCont) (hy₀_c : Continuous y₀)
    (_hy₀_0 : y₀ 0 = 0) (hy₀_1 : y₀ 1 = 0)
    (hsol : ODE.IsMeasureDiffEqSol 0 1
      (ODE.radonSignedMeasureOfIntegrable hq_c.continuousOn.integrableOn_Icc +
        lam • ODE.lebesgueIcc 0 1) 0 y₀ dy₀ 0 vel) :
    ∃ y_ext : ℝ → ℝ, ContDiff ℝ 2 y_ext ∧
      (∀ t ∈ Icc (0 : ℝ) 1, y_ext t = y₀ t) ∧
      y_ext 0 = 0 ∧ y_ext 1 = 0 ∧ deriv y_ext 0 = vel ∧
      (∀ t ∈ Icc (0 : ℝ) 1, deriv (deriv y_ext) t + lam * y_ext t + qCont t * y_ext t = 0) := by
  let F : ℝ → ℝ := fun t ↦ -((lam + qCont t) * y₀ t)
  have hF_c : Continuous F := by fun_prop
  let dy_ext : ℝ → ℝ := fun t ↦ vel + ∫ s in (0 : ℝ)..t, F s
  have hdy_deriv : ∀ t : ℝ, HasDerivAt dy_ext (F t) t := fun t ↦ by
    simpa [dy_ext] using (intervalIntegral.integral_hasDerivAt_right
      (hF_c.intervalIntegrable 0 t) (hF_c.stronglyMeasurableAtFilter volume (𝓝 t))
      hF_c.continuousAt).const_add vel
  have hdy_c1 : ContDiff ℝ 1 dy_ext := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hdy_deriv t).differentiableAt, by simp, ?_⟩
    rw [show deriv dy_ext = F from funext fun t ↦ (hdy_deriv t).deriv, contDiff_zero]
    exact hF_c
  let y_ext : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, dy_ext s
  have hy_deriv : ∀ t : ℝ, HasDerivAt y_ext (dy_ext t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right
      (hdy_c1.continuous.intervalIntegrable 0 t)
      (hdy_c1.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
      hdy_c1.continuous.continuousAt
  have hy_c2 : ContDiff ℝ 2 y_ext := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hy_deriv t).differentiableAt, by simp, ?_⟩
    rwa [show deriv y_ext = dy_ext from funext fun t ↦ (hy_deriv t).deriv]
  have hdy_eq_on : ∀ t ∈ Icc (0 : ℝ) 1, dy₀ t = dy_ext t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [hsol.2.2.2.1]; simp [dy_ext]
    · have hstep := hsol.dy_eq ⟨ht_pos, ht.2⟩
      have hmde_add : ODE.mdeIntegral
          (ODE.radonSignedMeasureOfIntegrable hq_c.continuousOn.integrableOn_Icc +
            lam • ODE.lebesgueIcc 0 1) y₀ (Icc 0 t) =
          (∫ s in (0 : ℝ)..t, qCont s * y₀ s) + lam * ∫ s in (0 : ℝ)..t, y₀ s := by
        rw [ODE.mdeIntegral_add _ _ hy₀_c.continuousOn measurableSet_Icc,
          ODE.mdeIntegral_smul, ODE.mdeIntegral_lebesgueIcc hy₀_c.continuousOn measurableSet_Icc,
          ODE.mdeIntegral_radonSignedMeasureOfIntegrable hq_c.continuousOn.integrableOn_Icc
            hy₀_c.continuousOn measurableSet_Icc,
          inter_eq_self_of_subset_right (Icc_subset_Icc_right ht.2),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1,
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
      have hint_comb : -((∫ s in (0 : ℝ)..t, qCont s * y₀ s) + lam * ∫ s in (0 : ℝ)..t, y₀ s) =
          ∫ s in (0 : ℝ)..t, F s := by
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add ((hq_c.fun_mul hy₀_c).intervalIntegrable 0 t)
            ((continuous_const.fun_mul hy₀_c).intervalIntegrable 0 t),
          ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp [F]; ring
      have hz0 : ∫ s in (0 : ℝ)..t, (0 : ℝ) = 0 := intervalIntegral.integral_zero
      change dy₀ t = vel - ODE.mdeIntegral _ y₀ (Icc 0 t) + ∫ s in (0 : ℝ)..t, (0 : ℝ) at hstep
      rw [hstep, hmde_add, hz0, add_zero]
      dsimp [dy_ext]
      linarith [hint_comb]
  have hy_eq_on : ∀ t ∈ Icc (0 : ℝ) 1, y_ext t = y₀ t := fun t ht ↦ by
    rw [hsol.y_eq ht, zero_add]
    dsimp [y_ext]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    exact (hdy_eq_on s ⟨hs.1, hs.2.trans ht.2⟩).symm
  refine ⟨y_ext, hy_c2, hy_eq_on, by simp [y_ext],
    (hy_eq_on 1 (right_mem_Icc.mpr zero_le_one)).trans hy₀_1,
    by rw [(hy_deriv 0).deriv]; simp [dy_ext], fun t ht ↦ ?_⟩
  have hd1 : deriv y_ext = dy_ext := funext fun s ↦ (hy_deriv s).deriv
  have hd2 : deriv (deriv y_ext) t = F t := by rw [hd1, (hdy_deriv t).deriv]
  rw [hd2, hy_eq_on t ht]
  dsimp [F]; ring

/-! ### 3. Construction of `LpCriticalMaximizer p r` (`1 < p < ∞`, `r > 0`) -/

private lemma sturmForm_smul_eigenvalue (μ : RadonSignedMeasure (Icc (0 : ℝ) 1))
    {u : H10EL} {lam : ℝ}
    (hu : ∀ v : H10EL, ODE.sturmForm zero_lt_one μ u v =
      lam * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ)
    (c : ℝ) (v : H10EL) :
    ODE.sturmForm zero_lt_one μ (c • u) v =
      lam * ⟪TauCeti.W1p0.valueL (c • u), TauCeti.W1p0.valueL v⟫_ℝ := by
  rw [← ODE.sturmFormL_apply, map_smul, smul_apply, smul_eq_mul, ODE.sturmFormL_apply, hu v,
    map_smul, real_inner_smul_left]
  ring

private lemma sturmForm_neg_eigenvalue (μ : RadonSignedMeasure (Icc (0 : ℝ) 1))
    {u : H10EL} {lam : ℝ}
    (hu : ∀ v : H10EL, ODE.sturmForm zero_lt_one μ u v =
      lam * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ) (v : H10EL) :
    ODE.sturmForm zero_lt_one μ (-u) v =
      lam * ⟪TauCeti.W1p0.valueL (-u), TauCeti.W1p0.valueL v⟫_ℝ := by
  have h := sturmForm_smul_eigenvalue μ hu (-1) v
  rwa [neg_one_smul] at h

private lemma ne_zero_of_norm_valueL_eq_one {u : H10EL}
    (hu : ‖TauCeti.W1p0.valueL u‖ = 1) : u ≠ 0 := by
  rintro rfl
  rw [map_zero, norm_zero] at hu
  exact zero_ne_one hu

private lemma integral_abs_rpow_eq_norm_rpow {p r : ℝ} (hp : 1 < p)
    {q_p : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))}
    (hqp_norm : ‖q_p‖ = r) :
    ∫ t in Icc (0 : ℝ) 1, |(q_p : ℝ → ℝ) t| ^ p = r ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hint : Integrable (fun t ↦ |(q_p : ℝ → ℝ) t| ^ p) (volume.restrict (Icc (0 : ℝ) 1)) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
      (Lp.memLp q_p).integrable_norm_rpow hp_ne0 hp_top
  have hint_nn : 0 ≤ ∫ t in Icc (0 : ℝ) 1, |(q_p : ℝ → ℝ) t| ^ p :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hlint : (∫⁻ t in Icc (0 : ℝ) 1, ‖(q_p : ℝ → ℝ) t‖ₑ ^ p) =
      ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1, |(q_p : ℝ → ℝ) t| ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    refine lintegral_congr fun t ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  rw [← hqp_norm, Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top
    (Lp.aestronglyMeasurable q_p), ENNReal.toReal_ofReal hp_pos.le, hlint,
    ENNReal.toReal_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
    ENNReal.rpow_one, ENNReal.toReal_ofReal hint_nn]

private lemma ae_eq_zero_and_pos_of_lagrangeMultiplier {p r Λ : ℝ} (hp : 1 < p) (hr : 0 < r)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {q_p : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))}
    (hqp_norm : ‖q_p‖ = r) (hqp_np : q_p ≤ 0)
    {U₀ : ℝ → ℝ} (hU₀_c : Continuous U₀) (hU₀_nn : ∀ t, 0 ≤ U₀ t)
    (hU₀_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < U₀ t)
    (hΛ_var : ∀ h : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1)),
      ∫ t in Icc (0 : ℝ) 1,
        (U₀ t + Λ * |(q_p : ℝ → ℝ) t| ^ (p - 2) * (q_p : ℝ → ℝ) t) * (h : ℝ → ℝ) t = 0) :
    0 < Λ ∧
      (fun t ↦ U₀ t + Λ * |(q_p : ℝ → ℝ) t| ^ (p - 2) * (q_p : ℝ → ℝ) t) =ᵐ[
        volume.restrict (Icc (0 : ℝ) 1)] 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hG_int : Integrable (fun t ↦ U₀ t + Λ * |(q_p : ℝ → ℝ) t| ^ (p - 2) * (q_p : ℝ → ℝ) t)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    have hq_int : Integrable (fun t ↦ |(q_p : ℝ → ℝ) t| ^ (p - 1))
        (volume.restrict (Icc (0 : ℝ) 1)) := by
      have h1 := (Lp.memLp q_p).integrable_norm_rpow hp_ne_zero hp_ne_top
      have hdom : Integrable (fun t ↦ (1 : ℝ) + |(q_p : ℝ → ℝ) t| ^ p)
          (volume.restrict (Icc (0 : ℝ) 1)) :=
        (integrable_const 1).add (by simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le]
          using h1)
      have hm : Measurable (fun t ↦ |(q_p : ℝ → ℝ) t| ^ (p - 1)) :=
        (continuous_abs.measurable.comp (Lp.stronglyMeasurable q_p).measurable).pow_const (p - 1)
      refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      rcases le_or_gt |(q_p : ℝ → ℝ) t| 1 with hle1 | hgt1
      · have hle : |(q_p : ℝ → ℝ) t| ^ (p - 1) ≤ 1 :=
          Real.rpow_le_one (abs_nonneg _) hle1 (sub_nonneg.mpr hp.le)
        linarith [Real.rpow_nonneg (abs_nonneg ((q_p : ℝ → ℝ) t)) p]
      · have hle : |(q_p : ℝ → ℝ) t| ^ (p - 1) ≤ |(q_p : ℝ → ℝ) t| ^ p :=
          Real.rpow_le_rpow_of_exponent_le hgt1.le (by linarith)
        linarith
    have hterm2 : Integrable (fun t ↦ Λ * |(q_p : ℝ → ℝ) t| ^ (p - 2) * (q_p : ℝ → ℝ) t)
        (volume.restrict (Icc (0 : ℝ) 1)) := by
      have hm : Measurable (fun t ↦ Λ * |(q_p : ℝ → ℝ) t| ^ (p - 2) * (q_p : ℝ → ℝ) t) :=
        ((measurable_const.mul ((continuous_abs.measurable.comp
          (Lp.stronglyMeasurable q_p).measurable).pow_const (p - 2))).mul
          (Lp.stronglyMeasurable q_p).measurable)
      refine (hq_int.const_mul |Λ|).mono' hm.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_rpow_of_nonneg (abs_nonneg _), abs_abs]
      by_cases h0 : (q_p : ℝ → ℝ) t = 0
      · rw [h0, abs_zero, mul_zero]; positivity
      · rw [mul_assoc, ← Real.rpow_add_one (abs_ne_zero.mpr h0), show p - 2 + 1 = p - 1 by ring]
    exact hU₀_c.continuousOn.integrableOn_Icc.add hterm2
  have hG_ae : (fun t ↦ U₀ t + Λ * |(q_p : ℝ → ℝ) t| ^ (p - 2) * (q_p : ℝ → ℝ) t) =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] 0 := by
    refine hG_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ ?_
    let h_ind : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1)) :=
      indicatorConstLp (ENNReal.ofReal p) hs
        (measure_ne_top (volume.restrict (Icc (0 : ℝ) 1)) s) (1 : ℝ)
    have h0 := hΛ_var h_ind
    have hcongr : ∫ t in Icc (0 : ℝ) 1,
        (U₀ t + Λ * |(q_p : ℝ → ℝ) t| ^ (p - 2) * (q_p : ℝ → ℝ) t) * (h_ind : ℝ → ℝ) t =
        ∫ t in s, (U₀ t + Λ * |(q_p : ℝ → ℝ) t| ^ (p - 2) * (q_p : ℝ → ℝ) t)
          ∂volume.restrict (Icc (0 : ℝ) 1) := by
      rw [← integral_indicator hs]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hs)
        (hμs := measure_ne_top (volume.restrict (Icc (0 : ℝ) 1)) s) (c := (1 : ℝ))] with t ht
      rw [ht]
      by_cases hts : t ∈ s <;> simp [hts]
    exact hcongr.symm.trans h0
  refine ⟨?_, hG_ae⟩
  have htest := hΛ_var q_p
  have hnorm_p := integral_abs_rpow_eq_norm_rpow hp hqp_norm
  have hsplit : (∫ t in Icc (0 : ℝ) 1,
      (U₀ t + Λ * |(q_p : ℝ → ℝ) t| ^ (p - 2) * (q_p : ℝ → ℝ) t) * (q_p : ℝ → ℝ) t) =
      (∫ t in Icc (0 : ℝ) 1, U₀ t * (q_p : ℝ → ℝ) t) + Λ * r ^ p := by
    have hint1 : Integrable (fun t ↦ U₀ t * (q_p : ℝ → ℝ) t)
        (volume.restrict (Icc (0 : ℝ) 1)) :=
      ((integrableOn_of_lp q_p).mul_continuousOn hU₀_c.continuousOn isCompact_Icc).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hint2 : Integrable (fun t ↦ Λ * |(q_p : ℝ → ℝ) t| ^ p)
        (volume.restrict (Icc (0 : ℝ) 1)) := by
      have h1 : Integrable (fun t ↦ |(q_p : ℝ → ℝ) t| ^ p)
          (volume.restrict (Icc (0 : ℝ) 1)) := by
        simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
          (Lp.memLp q_p).integrable_norm_rpow hp_ne_zero hp_ne_top
      exact h1.const_mul Λ
    have heq_fn : (fun t ↦
        (U₀ t + Λ * |(q_p : ℝ → ℝ) t| ^ (p - 2) * (q_p : ℝ → ℝ) t) * (q_p : ℝ → ℝ) t) =
        fun t ↦ U₀ t * (q_p : ℝ → ℝ) t + Λ * |(q_p : ℝ → ℝ) t| ^ p := by
      ext t
      by_cases h0 : (q_p : ℝ → ℝ) t = 0
      · rw [h0, abs_zero, Real.zero_rpow hp_pos.ne']; ring
      · have hpow : |(q_p : ℝ → ℝ) t| ^ (p - 2) * (q_p : ℝ → ℝ) t * (q_p : ℝ → ℝ) t =
            |(q_p : ℝ → ℝ) t| ^ p := by
          calc |(q_p : ℝ → ℝ) t| ^ (p - 2) * (q_p : ℝ → ℝ) t * (q_p : ℝ → ℝ) t
              = |(q_p : ℝ → ℝ) t| ^ (p - 2) * |(q_p : ℝ → ℝ) t| ^ (2 : ℝ) := by
                  rw [Real.rpow_two, sq_abs]; ring
            _ = |(q_p : ℝ → ℝ) t| ^ p := by
                  rw [← Real.rpow_add (abs_pos.mpr h0), show p - 2 + 2 = p by ring]
        linear_combination Λ * hpow
    rw [heq_fn, integral_add hint1 hint2, integral_const_mul, hnorm_p]
  have hqp_ae_np : (q_p : ℝ → ℝ) ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
    filter_upwards [(Lp.coeFn_le q_p 0).mpr hqp_np,
      Lp.coeFn_zero ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))] with t hle hz0
    rwa [hz0, Pi.zero_apply] at hle
  have hint_neg : ∫ t in Icc (0 : ℝ) 1, U₀ t * (q_p : ℝ → ℝ) t < 0 := by
    have hint1 : Integrable (fun t ↦ -(U₀ t * (q_p : ℝ → ℝ) t))
        (volume.restrict (Icc (0 : ℝ) 1)) :=
      (((integrableOn_of_lp q_p).mul_continuousOn hU₀_c.continuousOn isCompact_Icc).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)).neg
    have hnn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ -(U₀ t * (q_p : ℝ → ℝ) t) := by
      filter_upwards [hqp_ae_np] with t ht
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hU₀_nn t) ht)
    have hpos_int : 0 < ∫ t in Icc (0 : ℝ) 1, -(U₀ t * (q_p : ℝ → ℝ) t) := by
      rw [(integral_pos_iff_support_of_nonneg_ae hnn hint1)]
      by_contra hnull
      rw [not_lt, nonpos_iff_eq_zero] at hnull
      have hae0 : (fun t ↦ -(U₀ t * (q_p : ℝ → ℝ) t)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 :=
        ae_iff.mpr (by simpa [Function.support] using hnull)
      have hIoo_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 := by
        rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
        have hsub : {t : ℝ | t ∉ Ioo (0 : ℝ) 1} ∩ Icc 0 1 ⊆ ({0, 1} : Set ℝ) :=
          fun t ⟨h1, h2⟩ ↦ by
            rcases h2.1.eq_or_lt with rfl | hgt
            · simp
            · rcases h2.2.eq_or_lt with rfl | hlt
              · simp
              · exact absurd ⟨hgt, hlt⟩ h1
        exact measure_mono_null hsub (((Set.finite_singleton (1 : ℝ)).insert 0).measure_zero volume)
      have hqp_zero_ae : (q_p : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          (0 : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))) := by
        filter_upwards [hae0, hIoo_ae,
          Lp.coeFn_zero ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))] with t h0 htIoo hz0
        rw [hz0, Pi.zero_apply]
        exact (mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_left (hU₀_pos t htIoo).ne'
      have hqp_eq0 : q_p = 0 := Lp.ext hqp_zero_ae
      rw [hqp_eq0, norm_zero] at hqp_norm
      linarith
    rw [integral_neg] at hpos_int
    linarith
  exact pos_of_mul_pos_left (by linarith [htest, hsplit]) (Real.rpow_pos_of_pos hr p).le

private lemma exists_groundState_mde (μ_p : RadonSignedMeasure (Icc (0 : ℝ) 1)) :
    ∃ u₀ : H10EL,
      ‖TauCeti.W1p0.valueL u₀‖ = 1 ∧
      (∀ v : H10EL, ODE.sturmForm zero_lt_one μ_p u₀ v =
        ODE.mdeEigenvalue zero_lt_one μ_p 0 *
          ⟪TauCeti.W1p0.valueL u₀, TauCeti.W1p0.valueL v⟫_ℝ) ∧
      (∀ t : ℝ, ∀ ht : t ∈ Ioo (0 : ℝ) 1,
        0 < ODE.h10RepL zero_lt_one u₀ ⟨t, Ioo_subset_Icc_self ht⟩) := by
  obtain ⟨basis, eigvec, hval, heig, _, _⟩ := ODE.exists_mdeEigenbasis zero_lt_one μ_p
  have heig0_ne : eigvec 0 ≠ 0 :=
    ne_zero_of_norm_valueL_eq_one (by rw [hval 0]; exact basis.orthonormal.1 0)
  rcases ODE.mde_groundState_pos_or_neg_on_Ioo zero_lt_one μ_p heig0_ne (heig 0) with hpos | hneg
  · exact ⟨eigvec 0, by rw [hval 0]; exact basis.orthonormal.1 0, heig 0, hpos⟩
  · refine ⟨-eigvec 0,
      by rw [map_neg, norm_neg, hval 0]; exact basis.orthonormal.1 0,
      sturmForm_neg_eigenvalue μ_p (heig 0),
      fun t ht ↦ by rw [map_neg, ContinuousMap.neg_apply]; exact neg_pos.mpr (hneg t ht)⟩

private lemma exists_secondEigen_mde (μ_p : RadonSignedMeasure (Icc (0 : ℝ) 1)) :
    ∃ (u₁ : H10EL) (zvel₁ : ℝ) (dz₁ : ℝ → ℝ),
      ‖TauCeti.W1p0.valueL u₁‖ = 1 ∧
      (∀ v : H10EL, ODE.sturmForm zero_lt_one μ_p u₁ v =
        ODE.mdeEigenvalue zero_lt_one μ_p 1 *
          ⟪TauCeti.W1p0.valueL u₁, TauCeti.W1p0.valueL v⟫_ℝ) ∧
      0 < zvel₁ ∧
      ODE.IsMeasureDiffEqSol 0 1
        (μ_p + ODE.mdeEigenvalue zero_lt_one μ_p 1 • ODE.lebesgueIcc 0 1)
        0 (fun t ↦ ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) dz₁ 0 zvel₁ := by
  obtain ⟨basis, eigvec, hval, heig, _, _⟩ := ODE.exists_mdeEigenbasis zero_lt_one μ_p
  have heig1_ne : eigvec 1 ≠ 0 :=
    ne_zero_of_norm_valueL_eq_one (by rw [hval 1]; exact basis.orthonormal.1 1)
  obtain ⟨z₀, dy, hsol, _, hne_iff⟩ :=
    (ODE.sturmForm_eigenvalue_iff_isMeasureDiffEqSol zero_lt_one μ_p
      (ODE.mdeEigenvalue zero_lt_one μ_p 1) (eigvec 1)).mp (heig 1)
  rcases lt_or_gt_of_ne (hne_iff.mp heig1_ne) with hneg | hpos
  · have hsol_neg : ODE.IsMeasureDiffEqSol 0 1
        (μ_p + ODE.mdeEigenvalue zero_lt_one μ_p 1 • ODE.lebesgueIcc 0 1) 0
        (fun t ↦ ODE.h10RepL zero_lt_one (-eigvec 1) (Set.projIcc 0 1 zero_le_one t))
        (-dy) 0 (-z₀) := by
      refine ⟨hsol.continuousOn_y.neg.congr fun t _ ↦ by
          rw [map_neg, ContinuousMap.neg_apply, Pi.neg_apply],
        IntervalIntegrable.zero, fun t ht ↦ ?_, by simp [hsol.2.2.2.1], fun t ht ↦ ?_⟩
      · simp only [map_neg, ContinuousMap.neg_apply, zero_add, Pi.neg_apply,
          intervalIntegral.integral_neg]
        have h1 := hsol.y_eq ht; rw [zero_add] at h1; exact neg_inj.mpr h1.symm |>.symm
      · have h1 := hsol.dy_eq ht
        have hm : ODE.mdeIntegral
            (μ_p + ODE.mdeEigenvalue zero_lt_one μ_p 1 • ODE.lebesgueIcc 0 1)
            (fun s ↦ -(ODE.h10RepL zero_lt_one (eigvec 1) (Set.projIcc 0 1 zero_le_one s)))
            (Icc 0 t) =
            -ODE.mdeIntegral
              (μ_p + ODE.mdeEigenvalue zero_lt_one μ_p 1 • ODE.lebesgueIcc 0 1)
              (fun s ↦ ODE.h10RepL zero_lt_one (eigvec 1) (Set.projIcc 0 1 zero_le_one s))
              (Icc 0 t) := by
          have hs1 := ODE.mdeIntegral_smul_fun
            (μ_p + ODE.mdeEigenvalue zero_lt_one μ_p 1 • ODE.lebesgueIcc 0 1) (-1)
            (fun s ↦ ODE.h10RepL zero_lt_one (eigvec 1) (Set.projIcc 0 1 zero_le_one s))
            (Icc 0 t)
          rw [neg_one_smul, neg_one_mul] at hs1
          exact hs1
        simp only [Pi.neg_apply, map_neg, ContinuousMap.neg_apply]
        change dy t = z₀ - _ + ∫ s in (0 : ℝ)..t, (0 : ℝ) at h1
        change -dy t = -z₀ - _ + ∫ s in (0 : ℝ)..t, (0 : ℝ)
        rw [hm]
        rw [intervalIntegral.integral_zero] at h1 ⊢
        linarith
    exact ⟨-eigvec 1, -z₀, -dy,
      by rw [map_neg, norm_neg, hval 1]; exact basis.orthonormal.1 1,
      sturmForm_neg_eigenvalue μ_p (heig 1), neg_pos.mpr hneg, hsol_neg⟩
  · exact ⟨eigvec 1, z₀, dy, by rw [hval 1]; exact basis.orthonormal.1 1, heig 1, hpos, hsol⟩

private lemma c2_eigenmode_of_scaled_eigenvec
    {μ_p : RadonSignedMeasure (Icc (0 : ℝ) 1)} {qCont : ℝ → ℝ} (hqCont_c : Continuous qCont)
    (hμ_eq : μ_p = ODE.radonSignedMeasureOfIntegrable hqCont_c.continuousOn.integrableOn_Icc)
    {u : H10EL} {lam c : ℝ} (hc_pos : 0 < c) (hu_norm : ‖TauCeti.W1p0.valueL u‖ = 1)
    (hu_eq : ∀ v : H10EL, ODE.sturmForm zero_lt_one μ_p u v =
      lam * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ) :
    ∃ (y_ext : ℝ → ℝ) (vel : ℝ),
      ContDiff ℝ 2 y_ext ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        y_ext t = c * ODE.h10RepL zero_lt_one u (Set.projIcc 0 1 zero_le_one t)) ∧
      y_ext 0 = 0 ∧ y_ext 1 = 0 ∧ deriv y_ext 0 = vel ∧ vel ≠ 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, deriv (deriv y_ext) t + lam * y_ext t + qCont t * y_ext t = 0) ∧
      ∫ t in Icc (0 : ℝ) 1, y_ext t ^ 2 = c ^ 2 := by
  obtain ⟨vel, dy₀, hy₀_sol, _, hvel_ne_iff⟩ :=
    (ODE.sturmForm_eigenvalue_iff_isMeasureDiffEqSol zero_lt_one μ_p lam (c • u)).mp
      (sturmForm_smul_eigenvalue μ_p hu_eq c)
  have hvel_ne : vel ≠ 0 :=
    hvel_ne_iff.mp (smul_ne_zero hc_pos.ne' (ne_zero_of_norm_valueL_eq_one hu_norm))
  let y_Icc : ℝ → ℝ := fun t ↦ c * ODE.h10RepL zero_lt_one u (Set.projIcc 0 1 zero_le_one t)
  have hy_Icc_c : Continuous y_Icc :=
    continuous_const.mul ((ODE.h10RepL zero_lt_one u).continuous.comp continuous_projIcc)
  have hy_Icc_eq : y_Icc =
      fun t ↦ ODE.h10RepL zero_lt_one (c • u) (Set.projIcc 0 1 zero_le_one t) := by
    ext t; simp [y_Icc]
  have hy_Icc_0 : y_Icc 0 = 0 := by
    dsimp [y_Icc]
    rw [Set.projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one), ODE.h10RepL_left, mul_zero]
  have hy_Icc_1 : y_Icc 1 = 0 := by
    dsimp [y_Icc]
    rw [Set.projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one), ODE.h10RepL_right, mul_zero]
  obtain ⟨y_ext, hy_c2, hy_ext_eq, hy_bc0, hy_bc1, hdy_ext0, hy_ode⟩ :=
    global_c2_extension_of_mdeSol hqCont_c hy_Icc_c hy_Icc_0 hy_Icc_1
      (by rwa [← hμ_eq, hy_Icc_eq])
  have hl2 : ∫ t in Icc (0 : ℝ) 1, y_ext t ^ 2 = c ^ 2 := by
    have h1 : ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL u⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    rw [ODE.inner_valueL_eq_intervalIntegral_h10RepL zero_lt_one,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at h1
    calc ∫ t in Icc (0 : ℝ) 1, y_ext t ^ 2
        = ∫ t in Icc (0 : ℝ) 1,
            c ^ 2 * (ODE.h10RepL zero_lt_one u (Set.projIcc 0 1 zero_le_one t) *
              ODE.h10RepL zero_lt_one u (Set.projIcc 0 1 zero_le_one t)) :=
          setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
            rw [hy_ext_eq t ht]; dsimp [y_Icc]; ring
      _ = c ^ 2 * 1 := by rw [integral_const_mul, h1]
      _ = c ^ 2 := mul_one _
  exact ⟨y_ext, vel, hy_c2, hy_ext_eq, hy_bc0, hy_bc1, hdy_ext0, hvel_ne, hy_ode, hl2⟩

/-- **Unconditional existence of the `L^p` critical system** (`(E)`, `\label{se3p}`–`\label{H}`,
lines 470–517) for every `1 < p < ∞` and `r > 0`. -/
theorem exists_lpCriticalMaximizer {p r : ℝ} (hp : 1 < p) (hr : 0 < r) :
    Nonempty (LpCriticalMaximizer p r) := by
  have hp_fact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have hp_pos : 0 < p := zero_lt_one.trans hp
  obtain ⟨q_p, hqp_sph, hqp_np, hqp_max_eq⟩ := exists_maximizer_potEigSum_lpSphere hp hr
  have hqp_norm : ‖q_p‖ = r := mem_lpSphere_iff.mp hqp_sph
  have hqp_max : ∀ q ∈ lpSphere (ENNReal.ofReal p) r, potEigSum q ≤ potEigSum q_p :=
    fun q hq ↦ by
      rw [hqp_max_eq, maxEigSumLp_def]
      exact le_csSup (bddAbove_potEigSum_lpSphere (p := ENNReal.ofReal p) r) ⟨q, hq, rfl⟩
  obtain ⟨u₀, hu₀_norm, hu₀_eq, hu₀_pos⟩ := exists_groundState_mde (radonMeasureOfLp q_p)
  obtain ⟨u₁, zvel₁, dz₁, hu₁_norm, hu₁_eq, hzvel₁_pos, hu₁_mde⟩ :=
    exists_secondEigen_mde (radonMeasureOfLp q_p)
  have hu₁_ne : u₁ ≠ 0 := ne_zero_of_norm_valueL_eq_one hu₁_norm
  obtain ⟨⟨τ, hτ_mem, hu₁_τ⟩, _, hsign_u₁⟩ :=
    ODE.mde_second_eigenfunction_unique_zero zero_lt_one (radonMeasureOfLp q_p) hu₁_ne hu₁_eq
  obtain ⟨hu₁_pos_left, hu₁_neg_right⟩ := hsign_u₁ τ hτ_mem hu₁_τ hu₁_mde hzvel₁_pos
  obtain ⟨Λ, hΛ_var⟩ := exists_lagrangeMultiplier_of_isMaxOn_lpSphere hp hr
    hqp_sph hqp_max hu₀_norm hu₀_eq hu₁_norm hu₁_eq
  obtain ⟨hΛ_pos, hG_ae⟩ := ae_eq_zero_and_pos_of_lagrangeMultiplier
    (U₀ := fun t ↦ (ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2 +
      (ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2)
    hp hr hqp_norm hqp_np
    ((((ODE.h10RepL zero_lt_one u₀).continuous.comp continuous_projIcc).pow 2).add
      (((ODE.h10RepL zero_lt_one u₁).continuous.comp continuous_projIcc).pow 2))
    (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun t ht ↦ by
      rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
      have hy_pos := hu₀_pos t ht
      nlinarith [sq_nonneg (ODE.h10RepL zero_lt_one u₁ ⟨t, Ioo_subset_Icc_self ht⟩)])
    hΛ_var
  obtain ⟨μ_p, hμ_p_def⟩ : ∃ μ : RadonSignedMeasure (Icc (0 : ℝ) 1), μ = radonMeasureOfLp q_p :=
    ⟨radonMeasureOfLp q_p, rfl⟩
  rw [← hμ_p_def] at hu₀_eq hu₁_eq hu₁_mde
  obtain ⟨ξ, hξ_def⟩ : ∃ x : ℝ, x = ODE.mdeEigenvalue zero_lt_one μ_p 0 := ⟨_, rfl⟩
  obtain ⟨η, hη_def⟩ : ∃ x : ℝ, x = ODE.mdeEigenvalue zero_lt_one μ_p 1 := ⟨_, rfl⟩
  rw [← hξ_def] at hu₀_eq
  rw [← hη_def] at hu₁_eq hu₁_mde
  obtain ⟨c, hc_def⟩ : ∃ x : ℝ, x = Λ ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hc_pos : 0 < c := hc_def ▸ Real.rpow_pos_of_pos hΛ_pos _
  have hc_sq : c ^ 2 = Λ⁻¹ := by
    rw [hc_def, ← Real.rpow_two, ← Real.rpow_mul hΛ_pos.le,
      show -(1 / 2 : ℝ) * 2 = -1 by ring, Real.rpow_neg_one]
  obtain ⟨qCont, hqCont_def⟩ : ∃ f : ℝ → ℝ,
      f = fun t ↦ -(((c * ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2 +
        (c * ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2) ^
        (conjExp p - 1)) := ⟨_, rfl⟩
  have hqCont_c : Continuous qCont := by
    rw [hqCont_def]
    have hc0 :
        Continuous (fun t ↦ c * ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) :=
      continuous_const.mul ((ODE.h10RepL zero_lt_one u₀).continuous.comp continuous_projIcc)
    have hc1 :
        Continuous (fun t ↦ c * ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) :=
      continuous_const.mul ((ODE.h10RepL zero_lt_one u₁).continuous.comp continuous_projIcc)
    exact (((hc0.pow 2).add (hc1.pow 2)).rpow_const
      fun _ ↦ Or.inr (sub_nonneg.mpr (one_lt_conjExp hp).le)).neg
  have hqp_ae_qCont : (q_p : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] qCont := by
    filter_upwards [hG_ae] with t ht
    dsimp only [Pi.zero_apply] at ht
    have hrel : |(q_p : ℝ → ℝ) t| ^ (p - 2) * (q_p : ℝ → ℝ) t =
        -((c * ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2 +
          (c * ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2) := by
      have h1 : (c * ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2 +
          (c * ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2 =
          Λ⁻¹ * ((ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2 +
            (ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2) := by
        rw [← hc_sq]; ring
      rw [h1]; field_simp [hΛ_pos.ne']; linarith
    rw [hqCont_def]
    exact eq_neg_rpow_of_abs_rpow_mul_eq hp (add_nonneg (sq_nonneg _) (sq_nonneg _)) hrel
  have hμ_eq_qCont :
      μ_p = ODE.radonSignedMeasureOfIntegrable hqCont_c.continuousOn.integrableOn_Icc := by
    rw [hμ_p_def]
    ext s hs
    change (radonMeasureOfLp q_p) s =
      (ODE.radonSignedMeasureOfIntegrable hqCont_c.continuousOn.integrableOn_Icc) s
    rw [radonMeasureOfLp_apply q_p hs, ODE.radonSignedMeasureOfIntegrable_apply _ hs]
    refine setIntegral_congr_ae (MeasurableSet.subtype_image measurableSet_Icc hs) ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hqp_ae_qCont] with t ht hts
    exact ht (Subtype.coe_image_subset _ _ hts)
  obtain ⟨y_ext, a₀, hy_c2, hy_ext_eq, hy_bc0, hy_bc1, hdy_ext0, ha₀_ne, hy_ode, hl2_y⟩ :=
    c2_eigenmode_of_scaled_eigenvec hqCont_c hμ_eq_qCont hc_pos hu₀_norm hu₀_eq
  obtain ⟨z_ext, b₀, hz_c2, hz_ext_eq, hz_bc0, hz_bc1, hdz_ext0, _, hz_ode, hl2_z⟩ :=
    c2_eigenmode_of_scaled_eigenvec hqCont_c hμ_eq_qCont hc_pos hu₁_norm hu₁_eq
  have hy_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < y_ext t := fun t ht ↦ by
    rw [hy_ext_eq t (Ioo_subset_Icc_self ht),
      Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
    exact mul_pos hc_pos (hu₀_pos t ht)
  have hz_pos : ∀ t ∈ Ioo (0 : ℝ) τ, 0 < z_ext t := fun t ht ↦ by
    have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hτ_mem.2.le⟩
    rw [hz_ext_eq t htIcc, Set.projIcc_of_mem zero_le_one htIcc]
    exact mul_pos hc_pos (hu₁_pos_left t ht)
  have hz_neg : ∀ t ∈ Ioo τ (1 : ℝ), z_ext t < 0 := fun t ht ↦ by
    have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨hτ_mem.1.le.trans ht.1.le, ht.2.le⟩
    rw [hz_ext_eq t htIcc, Set.projIcc_of_mem zero_le_one htIcc]
    exact mul_neg_of_pos_of_neg hc_pos (hu₁_neg_right t ht)
  have ht2_ne : (2 : WithTop ℕ∞) ≠ 0 := by decide
  have ha₀_pos : 0 < a₀ := by
    have hd0 : HasDerivWithinAt y_ext a₀ (Ici 0) 0 := by
      rw [← hdy_ext0]; exact ((hy_c2.differentiable ht2_ne 0).hasDerivAt).hasDerivWithinAt
    have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp hd0).mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ⟨le_of_lt ht, ne_of_gt ht⟩)
    have ha₀_nn : 0 ≤ a₀ := ge_of_tendsto hsl (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [slope_def_field, hy_bc0, sub_zero, sub_zero]
      exact div_nonneg (hy_pos t ht).le ht.1.le)
    exact lt_of_le_of_ne ha₀_nn ha₀_ne.symm
  have hb₀_pos : 0 < b₀ := by
    have hd0 : HasDerivWithinAt z_ext b₀ (Ici 0) 0 := by
      rw [← hdz_ext0]; exact ((hz_c2.differentiable ht2_ne 0).hasDerivAt).hasDerivWithinAt
    have hb₀_eq : b₀ = c * zvel₁ := by
      have hd_mde := ODE.hasDerivWithinAt_right_at_left_of_isMeasureDiffEqSol zero_lt_one hu₁_mde
      have hz1_0 : ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one 0) = 0 := by
        rw [Set.projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one), ODE.h10RepL_left]
      rw [hz1_0, zero_mul, sub_zero] at hd_mde
      have hd_sc : HasDerivWithinAt z_ext (c * zvel₁) (Ici 0) 0 :=
        (hd_mde.const_mul c).congr_of_eventuallyEq
          (by filter_upwards [Icc_mem_nhdsGE zero_lt_one] with t ht; exact hz_ext_eq t ht)
          (hz_ext_eq 0 (left_mem_Icc.mpr zero_le_one))
      linarith [hd0.derivWithin (uniqueDiffWithinAt_Ici 0),
        hd_sc.derivWithin (uniqueDiffWithinAt_Ici 0)]
    rw [hb₀_eq]; exact mul_pos hc_pos hzvel₁_pos
  have hq_formula : ∀ t ∈ Icc (0 : ℝ) 1,
      qCont t = -((y_ext t ^ 2 + z_ext t ^ 2) ^ (conjExp p - 1)) := fun t ht ↦ by
    rw [hqCont_def]; dsimp only; rw [hy_ext_eq t ht, hz_ext_eq t ht]
  have hlpstar_norm :
      (∫ t in Icc (0 : ℝ) 1, (y_ext t ^ 2 + z_ext t ^ 2) ^ conjExp p) ^ (1 / conjExp p) =
        r ^ (p - 1) := by
    have hexp_prod : (conjExp p - 1) * p = conjExp p := by
      rw [conjExp_def]; field_simp [(sub_pos.mpr hp).ne']; ring
    have hint_eq : ∫ t in Icc (0 : ℝ) 1, (y_ext t ^ 2 + z_ext t ^ 2) ^ conjExp p = r ^ p := by
      rw [← integral_abs_rpow_eq_norm_rpow hp hqp_norm]
      refine integral_congr_ae ?_
      filter_upwards [hqp_ae_qCont, ae_restrict_mem measurableSet_Icc] with t ht htIcc
      rw [ht, hq_formula t htIcc, abs_neg,
        abs_of_nonneg (Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _),
        ← Real.rpow_mul (add_nonneg (sq_nonneg _) (sq_nonneg _)), hexp_prod]
    rw [hint_eq, ← Real.rpow_mul hr.le]
    congr 1
    rw [conjExp_def]
    field_simp [hp_pos.ne', (sub_pos.mpr hp).ne']
  have hham : ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv y_ext t) ^ 2 + (deriv z_ext t) ^ 2 + ξ * y_ext t ^ 2 + η * z_ext t ^ 2 -
        (1 / conjExp p) * (y_ext t ^ 2 + z_ext t ^ 2) ^ conjExp p = a₀ ^ 2 + b₀ ^ 2 := by
    intro t ht
    have hdy_w : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin y_ext (Icc 0 1) s = deriv y_ext s := fun s hs ↦
      ((hy_c2.differentiable ht2_ne s).hasDerivAt.hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc zero_lt_one s hs)
    have hdz_w : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin z_ext (Icc 0 1) s = deriv z_ext s := fun s hs ↦
      ((hz_c2.differentiable ht2_ne s).hasDerivAt.hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc zero_lt_one s hs)
    have hh := hamiltonian_eq_const_of_criticalSystem (ξ := ξ) (η := η) (one_lt_conjExp hp)
      hy_c2.contDiffOn hz_c2.contDiffOn hy_bc0 hz_bc0
      ((hdy_w 0 (left_mem_Icc.mpr zero_le_one)).trans hdy_ext0)
      ((hdz_w 0 (left_mem_Icc.mpr zero_le_one)).trans hdz_ext0)
      (fun s hs ↦ by
        have h1 := hy_ode s (Ioo_subset_Icc_self hs)
        rw [hq_formula s (Ioo_subset_Icc_self hs)] at h1; linarith)
      (fun s hs ↦ by
        have h1 := hz_ode s (Ioo_subset_Icc_self hs)
        rw [hq_formula s (Ioo_subset_Icc_self hs)] at h1; linarith)
      ht
    rwa [hdy_w t ht, hdz_w t ht] at hh
  exact ⟨{
    hp := hp
    hr := hr
    q := q_p
    qCont := qCont
    y := y_ext
    z := z_ext
    ξ := ξ
    η := η
    a := a₀
    b := b₀
    τ := τ
    hq_sph := hqp_sph
    hq_max := hqp_max_eq
    hq_ae := hqp_ae_qCont
    hξ_eq := hξ_def.trans (hμ_p_def ▸ rfl)
    hη_eq := hη_def.trans (hμ_p_def ▸ rfl)
    hy_contDiff := hy_c2
    hz_contDiff := hz_c2
    hy_bc0 := hy_bc0
    hy_bc1 := hy_bc1
    hz_bc0 := hz_bc0
    hz_bc1 := hz_bc1
    hy_ode := hy_ode
    hz_ode := hz_ode
    hq_formula := hq_formula
    hl2_eq := hl2_y.trans hl2_z.symm
    hlpstar_norm := hlpstar_norm
    hy_pos := hy_pos
    hτ_mem := hτ_mem
    hz_pos := hz_pos
    hz_neg := hz_neg
    ha_eq := hdy_ext0.symm
    ha_pos := ha₀_pos
    hb_eq := hdz_ext0.symm
    hb_pos := hb₀_pos
    hsum_eq := by rw [← hqp_max_eq, potEigSum_of_one_le, mdeEigSum_def, hξ_def, hη_def, hμ_p_def]
    hham := hham
  }⟩

/-- Canonical choice of an `L^p([0, 1])` critical maximizer (`1 < p < ∞`, `r > 0`). -/
def lpCriticalMaximizerOf {p r : ℝ} (hp : 1 < p) (hr : 0 < r) : LpCriticalMaximizer p r :=
  Classical.choice (exists_lpCriticalMaximizer hp hr)

/-- Concrete witness at `p = 2` and `r = 1` instantiating `exists_lpCriticalMaximizer`. -/
theorem exists_lpCriticalMaximizer_two_one :
    ∃ c : LpCriticalMaximizer 2 1,
      c.q ∈ lpSphere (ENNReal.ofReal 2) 1 ∧
      potEigSum c.q = maxEigSumLp (ENNReal.ofReal 2) 1 ∧
      0 < c.a ∧ 0 < c.b := by
  let c := lpCriticalMaximizerOf one_lt_two zero_lt_one
  exact ⟨c, c.hq_sph, c.hq_max, c.ha_pos, c.hb_pos⟩

/-- **`Remark a-p`** (`\label{a-p}`, lines 568–575): for any `L^p` critical maximizer
`c : LpCriticalMaximizer p r`, `u_p = c.uFun` is positive on `(0, 1)`, both `c.uFun` and `c.hFun`
extend `1`-periodically via `unitPeriodicExtend`, and `unitPeriodicExtend c.uFun` is a `C^2`
global periodic solution of the Ambrosetti-type ODE `\label{ueq}`. -/
theorem lpCriticalMaximizer_periodic_ambrosetti {p r : ℝ} (c : LpCriticalMaximizer p r) :
    (∀ t ∈ Ioo (0 : ℝ) 1, 0 < c.uFun t) ∧
      Function.Periodic (unitPeriodicExtend c.uFun) 1 ∧
      Function.Periodic (unitPeriodicExtend c.hFun) 1 ∧
      ContDiff ℝ 2 (unitPeriodicExtend c.uFun) ∧
      ∀ t : ℝ, deriv (deriv (unitPeriodicExtend c.uFun)) t -
        2 * (1 + 1 / conjExp p) * |unitPeriodicExtend c.uFun t| ^ conjExp p =
          unitPeriodicExtend c.hFun t := by
  have ht2_ne : (2 : WithTop ℕ∞) ≠ 0 := by decide
  have hy0' : derivWithin c.y (Icc (0 : ℝ) 1) 0 = c.a := by
    rw [((c.hy_contDiff.differentiable ht2_ne 0).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))]
    exact c.ha_eq.symm
  have hz0' : derivWithin c.z (Icc (0 : ℝ) 1) 0 = c.b := by
    rw [((c.hz_contDiff.differentiable ht2_ne 0).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))]
    exact c.hb_eq.symm
  have hres := periodicExtension_ambrosetti_of_criticalSystem
    (ξ := c.ξ) (η := c.η) (a := c.a) (b := c.b) (one_lt_conjExp c.hp)
    c.hy_contDiff.contDiffOn c.hz_contDiff.contDiffOn
    c.hy_bc0 c.hy_bc1 c.hz_bc0 c.hz_bc1 hy0' hz0'
    (fun t ht ↦ by
      have h1 := c.hy_ode t (Ioo_subset_Icc_self ht)
      rw [c.hq_formula t (Ioo_subset_Icc_self ht)] at h1
      linarith)
    (fun t ht ↦ by
      have h1 := c.hz_ode t (Ioo_subset_Icc_self ht)
      rw [c.hq_formula t (Ioo_subset_Icc_self ht)] at h1
      linarith)
  dsimp only at hres
  obtain ⟨hper, hcd, hode⟩ := hres
  have hu_eq : c.uFun = fun t ↦ c.y t ^ 2 + c.z t ^ 2 := funext c.uFun_def
  have hh_eq : c.hFun = fun t ↦
      2 * c.a ^ 2 + 2 * c.b ^ 2 - 4 * c.ξ * c.y t ^ 2 - 4 * c.η * c.z t ^ 2 :=
    funext c.hFun_def
  refine ⟨fun t ht ↦ ?_, ?_, periodic_unitPeriodicExtend c.hFun, ?_, ?_⟩
  · rw [c.uFun_def]
    linarith [sq_pos_of_pos (c.hy_pos t ht), sq_nonneg (c.z t)]
  · rw [hu_eq]
    exact hper
  · rw [hu_eq]
    exact hcd
  · rw [hu_eq, hh_eq]
    exact hode

end

end

end Papers.arxiv_2603_06019
