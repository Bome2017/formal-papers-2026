module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "Fast Convergence for
   Weighted Least Squares Estimates", arXiv:2605.00198, https://arxiv.org/abs/2605.00198.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00198.WeightsAndScales
public import PaperLib.Analysis.Asymptotics.RegularVariation

import Papers.arxiv_2605_00198.RegularVariationAux
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Independence.InfinitePi

/-!
# Section 5 Convergence Rates, Examples, and `β = 1` Criterion (`arXiv:2605.00198`)

Formalizes the main Section 5 scaling and asymptotic results of `arXiv:2605.00198` (Andrey
Sarantsev) under standard Lean axioms:
- `exists_cdfW_scaleB_eq_sq`: Section 5 Repaired Lemma (`sts-review.tex:445-449`), constructing an
  i.i.d. model with `√(scaleB gW t) = C t` for `t > 1` and `HasLaw (Z 0) (gaussianReal 0 1) P`.
- `example1_invCdfW_asymp`, `example1_scaleB_asymp`, `example1_sqrt_scaleB_asymp`: Example 1
  (`sts-review.tex:455-472`).
- `expInvWENN_eq_top_iff_neg_one_le_of_cdfW_asymp`: exact `β = 1` criterion `E[1/W] = ∞ ↔ -1 ≤ γ`
  under `cdfW gW u ~ c u |log u|^γ` (`sts-review.tex:480`, repairing `γ ≤ -1`).
- `example2_truncIntegralW_asymp`, `example2_scaleB_asymp`, `example2_scaleA_asymp`,
  `example2_sqrt_scaleA_asymp`: Example 2 (`sts-review.tex:482-494`).
- `example3_truncIntegralW_asymp`, `example3_scaleB_asymp`, `example3_scaleA_asymp`,
  `example3_sqrt_scaleA_asymp`: Repaired Example 3 (`γ > -1`, `sts-review.tex:496-508`).
- `scaleA_asymp_beta_one_gt_neg_one_log_log`, `scaleA_asymp_beta_one_eq_neg_one_log`: `β = 1`
  iterated-log `A(t)` asymptotics supporting Section 5 rate realizability.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_2605_00198

/-! ### 1. Asymptotic and Smooth-Density Infrastructure -/

lemma isEquivalent_rpow {α : Type*} {l : Filter α} {u v : α → ℝ} (huv : u ~[l] v)
    (hv : ∀ᶠ x in l, 0 < v x) (p : ℝ) :
    (fun x ↦ (u x) ^ p) ~[l] (fun x ↦ (v x) ^ p) := by
  have hu : ∀ᶠ x in l, 0 < u x := huv.eventually_pos hv
  have hdiv := (Asymptotics.isEquivalent_iff_tendsto_one (hv.mono fun _ h ↦ h.ne')).mp huv
  have hrpow : Tendsto (fun x ↦ (u x / v x) ^ p) l (𝓝 ((1 : ℝ) ^ p)) :=
    hdiv.rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hrpow
  refine Asymptotics.isEquivalent_of_tendsto_one (hrpow.congr' ?_)
  filter_upwards [hu, hv] with x hux hvx
  exact Real.div_rpow hux.le hvx.le p

private lemma isEquivalent_sqrt {α : Type*} {l : Filter α} {u v : α → ℝ} (huv : u ~[l] v)
    (hv : ∀ᶠ x in l, 0 < v x) :
    (fun x ↦ √(u x)) ~[l] (fun x ↦ √(v x)) := by
  simpa only [Real.sqrt_eq_rpow] using isEquivalent_rpow huv hv (1 / 2)

lemma isLittleO_log_rpow_nhdsGT_zero_neg {α : ℝ} (hα : 0 < α) (γ : ℝ) :
    Tendsto (fun u : ℝ ↦ u ^ α * |Real.log u| ^ γ) (𝓝[>] 0) (𝓝 0) := by
  have h0 := (isLittleO_log_rpow_rpow_atTop γ hα).tendsto_div_nhds_zero.comp
    tendsto_inv_nhdsGT_zero
  refine h0.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
  dsimp only [Function.comp_apply]
  rw [Real.log_inv, abs_of_neg (Real.log_neg hu.1 hu.2), Real.inv_rpow hu.1.le,
    div_inv_eq_mul, mul_comm]

private lemma tendsto_abs_log_nhdsGT_zero :
    Tendsto (fun u : ℝ ↦ |Real.log u|) (𝓝[>] 0) atTop := by
  refine (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
  exact (abs_of_neg (Real.log_neg hu.1 hu.2)).symm

lemma isRegularlyVaryingAtZero_rpow_mul_abs_log_log {β γ δ c : ℝ} (hc : 0 < c) :
    Asymptotics.IsRegularlyVaryingAtZero
      (fun u ↦ c * u ^ β * |Real.log u| ^ γ * (Real.log |Real.log u|) ^ δ) β := by
  refine ⟨?_, fun k hk ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with u hu
    have hlu : Real.log u < -1 := by
      simpa using Real.log_lt_log hu.1 hu.2
    have habs1 : 1 < |Real.log u| := by rw [abs_of_neg (by linarith)]; linarith
    exact mul_pos (mul_pos (mul_pos hc (Real.rpow_pos_of_pos hu.1 β))
      (Real.rpow_pos_of_pos (zero_lt_one.trans habs1) γ))
      (Real.rpow_pos_of_pos (Real.log_pos habs1) δ)
  · let e1 : ℝ := Real.exp (-1)
    have he1_pos : 0 < e1 := Real.exp_pos (-1)
    have hlt : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u ∧ u < e1 ∧ k * u < e1 := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min he1_pos (mul_pos (inv_pos.mpr hk) he1_pos))] with u hu
      exact ⟨hu.1, hu.2.trans_le (min_le_left _ _),
        (mul_lt_mul_of_pos_left (hu.2.trans_le (min_le_right _ _)) hk).trans_eq
          (by rw [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul])⟩
    have hlog_lim : Tendsto (fun u : ℝ ↦ |Real.log (k * u)| / |Real.log u|) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun u : ℝ ↦ 1 + Real.log k / Real.log u) (𝓝[>] 0) (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero)
      rw [add_zero] at h0
      refine h0.congr' (hlt.mono fun u ⟨hu0, hue1, hkue1⟩ ↦ ?_)
      have hu1 : u < 1 := hue1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
      have hku1 : k * u < 1 := hkue1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
      have hlu_neg : Real.log u < 0 := Real.log_neg hu0 hu1; dsimp only
      rw [abs_of_neg (Real.log_neg (mul_pos hk hu0) hku1), abs_of_neg hlu_neg, neg_div_neg_eq,
        Real.log_mul hk.ne' hu0.ne', add_div, div_self hlu_neg.ne, add_comm]
    have hll_top : Tendsto (fun u : ℝ ↦ Real.log |Real.log u|) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp tendsto_abs_log_nhdsGT_zero
    have hll_lim : Tendsto (fun u : ℝ ↦ Real.log |Real.log (k * u)| / Real.log |Real.log u|)
        (𝓝[>] 0) (𝓝 1) := by
      have hnum : Tendsto (fun u : ℝ ↦ Real.log (|Real.log (k * u)| / |Real.log u|))
          (𝓝[>] 0) (𝓝 0) := by
        simpa [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hlog_lim
      have h0 : Tendsto (fun u : ℝ ↦ 1 + Real.log (|Real.log (k * u)| / |Real.log u|) /
          Real.log |Real.log u|) (𝓝[>] 0) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hnum.div_atTop hll_top)
      refine h0.congr' (hlt.mono fun u ⟨hu0, hue1, hkue1⟩ ↦ ?_)
      have hlu_lt : Real.log u < -1 := by simpa [e1] using Real.log_lt_log hu0 hue1
      have hlku_lt : Real.log (k * u) < -1 := by
        simpa [e1] using Real.log_lt_log (mul_pos hk hu0) hkue1
      have hlu_pos : 0 < |Real.log u| := by rw [abs_of_neg (by linarith)]; linarith
      have hlku_pos : 0 < |Real.log (k * u)| := by rw [abs_of_neg (by linarith)]; linarith
      have hll_pos : 0 < Real.log |Real.log u| :=
        Real.log_pos (by rw [abs_of_neg (by linarith)]; linarith)
      dsimp only
      rw [Real.log_div hlku_pos.ne' hlu_pos.ne']
      field_simp [hll_pos.ne']; ring
    have hpow := ((tendsto_const_nhds (x := k ^ β)).mul
        (hlog_lim.rpow_const (Or.inl one_ne_zero) (p := γ))).mul
      (hll_lim.rpow_const (Or.inl one_ne_zero) (p := δ))
    rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one] at hpow
    refine hpow.congr' (hlt.mono fun u ⟨hu0, hue1, hkue1⟩ ↦ ?_)
    have hlu_lt : Real.log u < -1 := by simpa [e1] using Real.log_lt_log hu0 hue1
    have hlku_lt : Real.log (k * u) < -1 := by
      simpa [e1] using Real.log_lt_log (mul_pos hk hu0) hkue1
    have hlu_pos : 1 < |Real.log u| := by rw [abs_of_neg (by linarith)]; linarith
    have hlku_pos : 1 < |Real.log (k * u)| := by rw [abs_of_neg (by linarith)]; linarith
    have hll_pos : 0 < Real.log |Real.log u| := Real.log_pos hlu_pos
    have hllk_pos : 0 < Real.log |Real.log (k * u)| := Real.log_pos hlku_pos
    dsimp only
    rw [Real.mul_rpow hk.le hu0.le, Real.div_rpow (zero_lt_one.trans hlku_pos).le
      (zero_lt_one.trans hlu_pos).le, Real.div_rpow hllk_pos.le hll_pos.le]
    field_simp [hc.ne', (Real.rpow_pos_of_pos hu0 β).ne',
      (Real.rpow_pos_of_pos (zero_lt_one.trans hlu_pos) γ).ne',
      (Real.rpow_pos_of_pos hll_pos δ).ne']

lemma hasDerivAt_cdfW_witness {G gW : ℝ → ℝ}
    (hG_deriv : ∀ u > 0, HasDerivAt G (gW u) u) (hgW_cont : ContinuousOn gW (Ioi 0))
    (hgW_pos : ∀ w > 0, 0 < gW w) (hG_zero : Tendsto G (𝓝[>] 0) (𝓝 0))
    (hG_one : Tendsto G atTop (𝓝 1)) :
    IntegrableOn gW (Ioi 0) volume ∧ (∫ w in Ioi 0, gW w = 1) ∧
    (∫⁻ w in Ioi 0, ENNReal.ofReal (gW w) = 1) ∧ (∀ u > 0, cdfW gW u = G u) := by
  have hG_strict : StrictMonoOn G (Ioi 0) := strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun u hu ↦ (hG_deriv u hu).continuousAt.continuousWithinAt) fun u hu ↦ by
      rw [isOpen_Ioi.interior_eq] at hu; rw [(hG_deriv u hu).deriv]; exact hgW_pos u hu
  have hG_pos : ∀ u > 0, 0 < G u := fun u hu ↦
    (le_of_tendsto_of_tendsto hG_zero tendsto_const_nhds
      (mem_of_superset (Ioo_mem_nhdsGT (half_pos hu)) fun _ ha ↦
        hG_strict.monotoneOn ha.1 (half_pos hu) ha.2.le)).trans_lt
      (hG_strict (half_pos hu) hu (half_lt_self hu))
  have hG_le1 : ∀ u > 0, G u ≤ 1 := fun u hu ↦ le_of_tendsto_of_tendsto tendsto_const_nhds hG_one
    ((eventually_ge_atTop u).mono fun _ hv ↦ hG_strict.monotoneOn hu (hu.trans_le hv) hv)
  have hint_sub : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∫⁻ w in Ioc a b, ENNReal.ofReal (gW w) = ENNReal.ofReal (G b - G a) := fun a b ha hab ↦ by
    have hcont : ContinuousOn gW (Icc a b) := hgW_cont.mono fun _ hw ↦ ha.trans_le hw.1
    rw [← ofReal_integral_eq_lintegral_ofReal
        (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw ↦ (hgW_pos w (ha.trans hw.1)).le),
      ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w hw ↦ by
        rw [uIcc_of_le hab] at hw; exact hG_deriv w (ha.trans_le hw.1))
        (hcont.intervalIntegrable_of_Icc hab)]
  have hlint_Ioc : ∀ u > 0, ∫⁻ w in Ioc 0 u, ENNReal.ofReal (gW w) = ENNReal.ofReal (G u) := by
    intro u hu; let a : ℕ → ℝ := fun n ↦ u / ((n : ℝ) + 2)
    have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ div_pos hu (by positivity)
    have hunion : Ioc 0 u = ⋃ n : ℕ, Ioc (a n) u := by
      ext w; simp only [mem_Ioc, mem_iUnion]
      refine ⟨fun ⟨hw0, hwu⟩ ↦ ?_, fun ⟨n, hnw, hwu⟩ ↦ ⟨(ha_pos n).trans hnw, hwu⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (u / w); rw [div_lt_iff₀ hw0] at hn
      exact ⟨n, (div_lt_iff₀ (by positivity)).mpr (by nlinarith), hwu⟩
    have hmono : Monotone fun n : ℕ ↦ Ioc (a n) u := fun m n hmn ↦
      Ioc_subset_Ioc_left <| div_le_div_of_nonneg_left hu.le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 2)
    rw [hunion, setLIntegral_iUnion_of_directed (fun w ↦ ENNReal.ofReal (gW w)) hmono.directed_le,
      iSup_congr fun n : ℕ ↦ hint_sub (a n) u (ha_pos n) (div_lt_self hu (by linarith)).le]
    have ha_tend : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (2 : ℝ)))), Eventually.of_forall ha_pos⟩
    exact le_antisymm
      (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (by linarith [hG_pos (a n) (ha_pos n)]))
      (le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa using tendsto_const_nhds.sub (hG_zero.comp ha_tend)))
        (Eventually.of_forall fun n ↦ le_iSup (fun m : ℕ ↦ ENNReal.ofReal (G u - G (a m))) n))
  have hlint_Ioi : ∫⁻ w in Ioi 0, ENNReal.ofReal (gW w) = 1 := by
    have hunion : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc 0 ((n : ℝ) + 1) := by
      ext w; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      exact ⟨fun hw ↦ ⟨⌈w⌉₊, hw, by linarith [Nat.le_ceil w]⟩, fun ⟨_, hw, _⟩ ↦ hw⟩
    have hmono : Monotone fun n : ℕ ↦ Ioc (0 : ℝ) ((n : ℝ) + 1) := fun _ _ hmn ↦
      Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
    rw [hunion, setLIntegral_iUnion_of_directed (fun w ↦ ENNReal.ofReal (gW w)) hmono.directed_le,
      iSup_congr fun n : ℕ ↦ hlint_Ioc ((n : ℝ) + 1) (by positivity)]
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (G ((n : ℝ) + 1))) atTop (𝓝 1) :=
      ENNReal.ofReal_one ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (hG_one.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    exact le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_one ▸
        ENNReal.ofReal_le_ofReal (hG_le1 ((n : ℝ) + 1) (by positivity)))
      (le_of_tendsto hlim (Eventually.of_forall fun n ↦
        le_iSup (fun m : ℕ ↦ ENNReal.ofReal (G ((m : ℝ) + 1))) n))
  have hint_Ioi : IntegrableOn gW (Ioi 0) volume :=
    ⟨hgW_cont.aestronglyMeasurable measurableSet_Ioi, by
      rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦
        Real.eNorm_eq_ofReal (hgW_pos w hw).le, hlint_Ioi]; exact ENNReal.one_lt_top⟩
  have hint_eq : ∫ w in Ioi 0, gW w = 1 := ENNReal.ofReal_eq_one.mp <| by
    rwa [ofReal_integral_eq_lintegral_ofReal hint_Ioi
      (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw ↦ (hgW_pos w hw).le)]
  have hcdf : ∀ u > 0, cdfW gW u = G u := fun u hu ↦ by
    have h1 := hlint_Ioc u hu
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_Ioi.mono_set Ioc_subset_Ioi_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw ↦ (hgW_pos w hw.1).le),
      ← cdfW_eq_setIntegral (fun w hw ↦ (hgW_pos w hw).le) hint_Ioi hint_eq u] at h1
    have hres := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (cdfW_nonneg gW u),
      ENNReal.toReal_ofReal (hG_pos u hu).le] at hres
  exact ⟨hint_Ioi, hint_eq, hlint_Ioi, hcdf⟩

lemma exists_iid_witness_of_density (gW : ℝ → ℝ) (μ : ℝ)
    (hgW_cont : ContinuousOn gW (Ioi 0)) (hgW_pos : ∀ w > 0, 0 < gW w)
    (hgW_int : ∫⁻ w in Ioi 0, ENNReal.ofReal (gW w) = 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X W Z : ℕ → Ω → ℝ) (gZ : ℝ → ℝ),
      HasLaw (Z 0) (gaussianReal 0 1) P ∧
      IsBasicAssumption P (Z 0) (W 0) gZ gW ∧ IsIidSample P X W Z μ := by
  let gZ : ℝ → ℝ := gaussianPDFReal 0 1
  let μZ : Measure ℝ := volume.withDensity (fun z ↦ ENNReal.ofReal (gZ z))
  let μW : Measure ℝ := volume.withDensity (fun w ↦ if 0 < w then ENNReal.ofReal (gW w) else 0)
  have hgW_meas_enn : Measurable (fun w : ℝ ↦ if 0 < w then ENNReal.ofReal (gW w) else 0) :=
    (show (fun w : ℝ ↦ if 0 < w then ENNReal.ofReal (gW w) else 0) =
      fun w ↦ ENNReal.ofReal ((Ioi 0).piecewise gW 0 w) from
        funext fun w ↦ by by_cases hw : 0 < w <;> simp [Set.piecewise, hw]) ▸
      (hgW_cont.measurable_piecewise continuousOn_const measurableSet_Ioi).ennreal_ofReal
  have hμZ_eq : μZ = gaussianReal 0 1 := Measure.ext fun s hs ↦ by
    rw [gaussianReal_apply 0 one_ne_zero s, withDensity_apply _ hs]
    exact setLIntegral_congr_fun hs fun x _ ↦ by rw [gaussianPDF_def]
  have hμZ_prob : IsProbabilityMeasure μZ := by rw [hμZ_eq]; infer_instance
  have hμW_prob : IsProbabilityMeasure μW := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← hgW_int,
      ← lintegral_indicator measurableSet_Ioi]
    exact lintegral_congr fun w ↦ by by_cases hw : 0 < w <;> simp [hw]⟩
  have hμW_Iic : μW (Iic 0) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic,
      setLIntegral_eq_zero_iff measurableSet_Iic hgW_meas_enn]
    filter_upwards with w hw; simp [not_lt.mpr (mem_Iic.mp hw)]
  let Ω := ℕ → ℝ × ℝ; let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ μZ.prod μW)
  let Z : ℕ → Ω → ℝ := fun i ω ↦ (ω i).1
  let W : ℕ → Ω → ℝ := fun i ω ↦ if 0 < (ω i).2 then (ω i).2 else 1
  let X : ℕ → Ω → ℝ := fun i ω ↦ μ + √(W i ω) * Z i ω
  have hmZ : ∀ i, Measurable (Z i) := fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hmW : ∀ i, Measurable (W i) := fun i ↦ Measurable.ite
    (measurableSet_lt measurable_const (measurable_snd.comp (measurable_pi_apply i)))
    (measurable_snd.comp (measurable_pi_apply i)) measurable_const
  have hWpos : ∀ i ω, 0 < W i ω := fun i ω ↦ by
    dsimp only [W]; split_ifs with hw; exacts [hw, one_pos]
  have hm0 : Measurable (fun ω : Ω ↦ ω 0) := measurable_pi_apply 0
  have hm_snd : Measurable (fun ω : Ω ↦ (ω 0).2) := measurable_snd.comp hm0
  have hπ0 : HasLaw (fun ω : Ω ↦ ω 0) (μZ.prod μW) P :=
    (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ μZ.prod μW) 0).hasLaw
  have hZ0 : HasLaw (Z 0) μZ P := ⟨(hmZ 0).aemeasurable, by
    change P.map (Prod.fst ∘ fun ω : Ω ↦ ω 0) = μZ
    rw [← Measure.map_map measurable_fst hm0, hπ0.map_eq, Measure.map_fst_prod]; simp⟩
  have hW0_raw : HasLaw (fun ω : Ω ↦ (ω 0).2) μW P := ⟨hm_snd.aemeasurable, by
    change P.map (Prod.snd ∘ fun ω : Ω ↦ ω 0) = μW
    rw [← Measure.map_map measurable_snd hm0, hπ0.map_eq, Measure.map_snd_prod]; simp⟩
  have hW0_ae : W 0 =ᵐ[P] fun ω : Ω ↦ (ω 0).2 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) (by
      rw [← Measure.map_apply hm_snd measurableSet_Iic, hW0_raw.map_eq, hμW_Iic])
    simp only [mem_ofPred_eq, mem_preimage, mem_Iic, W] at hω ⊢
    by_contra hpos; exact hω (ite_eq_left_iff.mpr fun h ↦ absurd (not_le.mp hpos) h)
  have hW0 : HasLaw (W 0) μW P :=
    ⟨(hmW 0).aemeasurable, by rw [Measure.map_congr hW0_ae, hW0_raw.map_eq]⟩
  have hZW0_ae : (fun ω : Ω ↦ (Z 0 ω, W 0 ω)) =ᵐ[P] fun ω ↦ ω 0 :=
    hW0_ae.mono fun ω hω ↦ Prod.ext rfl hω
  have hZW0_law : HasLaw (fun ω : Ω ↦ (Z 0 ω, W 0 ω)) (μZ.prod μW) P :=
    ⟨((hmZ 0).prodMk (hmW 0)).aemeasurable, by rw [Measure.map_congr hZW0_ae, hπ0.map_eq]⟩
  have hZ0_gauss : HasLaw (Z 0) (gaussianReal 0 1) P := by rwa [← hμZ_eq]
  have hZ0_int : Integrable (Z 0) P :=
    (hZ0_gauss.map_eq ▸ (memLp_id_gaussianReal 1).integrable le_rfl :
      Integrable id (P.map (Z 0))).comp_measurable (hmZ 0)
  have hZ0_sq_int : Integrable (fun ω ↦ (Z 0 ω) ^ 2) P :=
    (hZ0_gauss.map_eq ▸ (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq :
      Integrable (fun x : ℝ ↦ x ^ 2) (P.map (Z 0))).comp_measurable (hmZ 0)
  have hZ0_sq_mean : ∫ ω, (Z 0 ω) ^ 2 ∂P = 1 := by
    have hvar : Var[id; gaussianReal 0 1] = (1 : ℝ≥0) :=
      variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simp only [id, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hvar
    rwa [← integral_map (hmZ 0).aemeasurable (continuous_pow 2).aestronglyMeasurable,
      hZ0_gauss.map_eq]
  have hm_pair : Measurable (fun p : ℝ × ℝ ↦ (p.1, if 0 < p.2 then p.2 else 1)) :=
    measurable_fst.prodMk (Measurable.ite
      (measurableSet_lt measurable_const measurable_snd) measurable_snd measurable_const)
  refine ⟨Ω, inferInstance, P, inferInstance, X, W, Z, gZ, hZ0_gauss, ?_, ?_⟩
  · exact (isBasicAssumption_def ..).mpr ⟨hmZ 0, hmW 0, hWpos 0,
      (indepFun_iff_hasLaw_prodMk_prod hZ0 hW0).mpr hZW0_law,
      by dsimp only [gZ]; rw [gaussianPDFReal_def]; fun_prop,
      fun z ↦ gaussianPDFReal_pos 0 1 z one_ne_zero, hZ0, hgW_cont, hgW_pos, hW0,
      hZ0_int, by rw [hZ0_gauss.integral_eq]; exact integral_id_gaussianReal,
      hZ0_sq_int, hZ0_sq_mean⟩
  · refine (isIidSample_def ..).mpr ⟨fun i ↦ ⟨hmZ i, hmW i⟩, hWpos, fun _ _ ↦ rfl, ?_, fun i ↦
      (Measure.identDistrib_eval_infinitePi (μZ.prod μW) i 0).comp hm_pair⟩
    exact (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μZ.prod μW)).comp
      (fun _ p ↦ (p.1, if 0 < p.2 then p.2 else 1)) (fun _ ↦ hm_pair)

private lemma strictMono_inv_rv {φ F : ℝ → ℝ} {a₀ b₀ ρ : ℝ} (hρ : 0 < ρ)
    (hφ_mono : StrictMonoOn φ (Ioi a₀)) (hF_gt : ∀ y > b₀, a₀ < F y)
    (hφF : ∀ y > b₀, φ (F y) = y) (hF_top : Tendsto F atTop atTop)
    (hφ_rv : Asymptotics.IsRegularlyVarying φ ρ) :
    Asymptotics.IsRegularlyVarying F ρ⁻¹ := by
  refine ⟨hF_top.eventually (eventually_gt_atTop 0), fun c hc ↦ ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  let L : ℝ := c ^ ρ⁻¹; have hL_pos : 0 < L := Real.rpow_pos_of_pos hc _
  let η : ℝ := min (1 / 2) (ε / (2 * L)); let r₁ : ℝ := (1 - η) * L; let r₂ : ℝ := (1 + η) * L
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (mul_pos two_pos hL_pos))
  have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hr₁_pos : 0 < r₁ := mul_pos (sub_pos.mpr hη_lt1) hL_pos
  have hr₂_pos : 0 < r₂ := mul_pos (by linarith) hL_pos
  have hr₁_pow : r₁ ^ ρ < c := by
    rw [Real.mul_rpow (sub_pos.mpr hη_lt1).le hL_pos.le, Real.rpow_inv_rpow hc.le hρ.ne']
    nlinarith [Real.rpow_lt_one (sub_pos.mpr hη_lt1).le (by linarith : 1 - η < 1) hρ]
  have hr₂_pow : c < r₂ ^ ρ := by
    rw [Real.mul_rpow (by linarith : 0 ≤ 1 + η) hL_pos.le, Real.rpow_inv_rpow hc.le hρ.ne']
    nlinarith [Real.one_lt_rpow (by linarith : 1 < 1 + η) hρ]
  obtain ⟨Y, hY⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (max (max 0 b₀) (b₀ / c))).and <|
    (hF_top.eventually (eventually_gt_atTop (max 0 (a₀ / r₁)))).and <|
    (((hφ_rv.tendsto_div hr₁_pos).comp hF_top).eventually (eventually_lt_nhds hr₁_pow)).and
    (((hφ_rv.tendsto_div hr₂_pos).comp hF_top).eventually (eventually_gt_nhds hr₂_pow))
  refine ⟨Y, fun y hy ↦ ?_⟩
  obtain ⟨hy_gt, hFy_gt, h1, h2⟩ := hY y hy
  have hy0 : 0 < y := ((le_max_left 0 b₀).trans (le_max_left _ _)).trans_lt hy_gt
  have hyb : b₀ < y := ((le_max_right 0 b₀).trans (le_max_left _ _)).trans_lt hy_gt
  have hcyb : b₀ < c * y := by linarith [(div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hy_gt)]
  have hFy_pos : 0 < F y := (le_max_left _ _).trans_lt hFy_gt
  have ha_r1 : a₀ < r₁ * F y := by
    linarith [(div_lt_iff₀ hr₁_pos).mp ((le_max_right _ _).trans_lt hFy_gt)]
  have ha_r2 : a₀ < r₂ * F y :=
    ha_r1.trans (mul_lt_mul_of_pos_right (by dsimp only [r₁, r₂]; nlinarith) hFy_pos)
  dsimp only [Function.comp_apply] at h1 h2
  rw [hφF y hyb, div_lt_iff₀ hy0] at h1; rw [hφF y hyb, lt_div_iff₀ hy0] at h2
  have hlow : r₁ * F y < F (c * y) := by_contra fun hle ↦
    absurd (hφ_mono.monotoneOn (hF_gt (c * y) hcyb) ha_r1 (not_lt.mp hle))
      (not_le.mpr (by rw [hφF (c * y) hcyb]; exact h1))
  have hhigh : F (c * y) < r₂ * F y := by_contra fun hle ↦
    absurd (hφ_mono.monotoneOn ha_r2 (hF_gt (c * y) hcyb) (not_lt.mp hle))
      (not_le.mpr (by rw [hφF (c * y) hcyb]; exact h2))
  have hηL : η * L < ε :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hL_pos.le).trans_lt
      (by rw [show (ε / (2 * L)) * L = ε / 2 by field_simp [hL_pos.ne']]; exact half_lt_self hε)
  rw [Real.dist_eq, abs_lt]; dsimp only [r₁, r₂] at hlow hhigh
  constructor <;> linarith [(lt_div_iff₀ hFy_pos).mpr hlow, (div_lt_iff₀ hFy_pos).mpr hhigh]

private lemma truncIntegralW_split {gW : ℝ → ℝ} {X t : ℝ} (hX : 0 ≤ X) (hXt : X ≤ t) :
    truncIntegralW gW t = truncIntegralW gW X + ∫ u in X..t, cdfW gW u⁻¹ := by
  have hG_int := integrableOn_cdfW_inv_Ioc gW t
  have hdisj : Disjoint (Ioc 0 X) (Ioc X t) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1.2
  rw [truncIntegralW_def, truncIntegralW_def, ← Ioc_union_Ioc_eq_Ioc hX hXt,
    setIntegral_union hdisj measurableSet_Ioc (hG_int.mono_set (Ioc_subset_Ioc_right hXt))
      (hG_int.mono_set (Ioc_subset_Ioc_left hX)), intervalIntegral.integral_of_le hXt]

private lemma intervalIntegrable_cdfW_inv {gW : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u ↦ cdfW gW u⁻¹) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    ((integrableOn_cdfW_inv_Ioc gW b).mono_set (Ioc_subset_Ioc_left ha))

/-! ### 2. Section 5 Repaired Lemma (`sts-review.tex:445-449`) -/

/-- Section 5, Repaired Lemma (`sts-review.tex:445-449`): for `C > 0` on `(1, ∞)` regularly
varying of index `α > 1/2` with continuous `C' > 0`, `C(1⁺) = 0`, `C(∞) = ∞`, builds an i.i.d.
model satisfying `HasLaw (Z 0) (gaussianReal 0 1) P`, `IsBasicAssumption`, and `IsIidSample`,
with `IsRegularlyVaryingAtZero (cdfW gW) (1 / (2 * α))` and `∀ t > 1, √(scaleB gW t) = C t`. -/
theorem exists_cdfW_scaleB_eq_sq (C C' : ℝ → ℝ) {α : ℝ} (hα : 1 / 2 < α) (μ : ℝ)
    (hC_pos : ∀ t > 1, 0 < C t) (hC_deriv : ∀ t > 1, HasDerivAt C (C' t) t)
    (hC'_pos : ∀ t > 1, 0 < C' t) (hC'_cont : ContinuousOn C' (Ioi 1))
    (hC_one : Tendsto C (𝓝[>] 1) (𝓝 0)) (hC_top : Tendsto C atTop atTop)
    (hC_rv : Asymptotics.IsRegularlyVarying C α) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X W Z : ℕ → Ω → ℝ) (gZ gW : ℝ → ℝ),
      HasLaw (Z 0) (gaussianReal 0 1) P ∧
      IsBasicAssumption P (Z 0) (W 0) gZ gW ∧
      IsIidSample P X W Z μ ∧
      0 < 1 / (2 * α) ∧ 1 / (2 * α) < 1 ∧
      Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) (1 / (2 * α)) ∧
      (∀ t > 1, √(scaleB gW t) = C t) ∧ (∀ t > 1, scaleB gW t = (C t) ^ 2) := by
  have h2α_pos : 0 < 2 * α := by linarith
  have hbeta_pos : 0 < 1 / (2 * α) := by positivity
  have hbeta_lt1 : 1 / (2 * α) < 1 := (div_lt_one h2α_pos).mpr (by linarith)
  let φ : ℝ → ℝ := fun t ↦ (C t) ^ 2; let φ' : ℝ → ℝ := fun t ↦ 2 * C t * C' t
  have hC_cont : ContinuousOn C (Ioi 1) :=
    fun t ht ↦ (hC_deriv t ht).continuousAt.continuousWithinAt
  have hφ_deriv : ∀ t > 1, HasDerivAt φ (φ' t) t := fun t ht ↦
    ((hC_deriv t ht).pow 2).congr_deriv (by dsimp only [φ']; ring)
  have hφ'_pos : ∀ t > 1, 0 < φ' t :=
    fun t ht ↦ mul_pos (mul_pos two_pos (hC_pos t ht)) (hC'_pos t ht)
  have hφ'_cont : ContinuousOn φ' (Ioi 1) := (continuousOn_const.mul hC_cont).mul hC'_cont
  have hφ_cont : ContinuousOn φ (Ioi 1) :=
    fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hφ_mono : StrictMonoOn φ (Ioi 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 1) hφ_cont fun t ht ↦ by
      rw [isOpen_Ioi.interior_eq] at ht; rw [(hφ_deriv t ht).deriv]; exact hφ'_pos t ht
  have hφ_pos : ∀ t > 1, 0 < φ t := fun t ht ↦ sq_pos_of_pos (hC_pos t ht)
  have hφ_one : Tendsto φ (𝓝[>] 1) (𝓝 0) := by simpa [φ] using hC_one.pow 2
  have hφ_top : Tendsto φ atTop atTop := (tendsto_pow_atTop (by norm_num)).comp hC_top
  have hφ_surj : ∀ y > 0, ∃ t > 1, φ t = y := fun y hy ↦ by
    obtain ⟨a, ha1, ha_lt⟩ :=
      (eventually_mem_nhdsWithin.and (hφ_one.eventually (eventually_lt_nhds hy))).exists
    obtain ⟨b, hba, hb_gt⟩ :=
      ((eventually_gt_atTop a).and (hφ_top.eventually (eventually_gt_atTop y))).exists
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hba.le
      (hφ_cont.mono fun _ hx ↦ ha1.trans_le hx.1) ⟨ha_lt.le, hb_gt.le⟩
    exact ⟨t, ha1.trans_le ht.1, hft⟩
  let F : ℝ → ℝ := fun y ↦ if hy : 0 < y then (hφ_surj y hy).choose else 2
  have hF_gt : ∀ {y : ℝ}, 0 < y → 1 < F y := fun {y} hy ↦ by
    dsimp only [F]; split_ifs; exact (hφ_surj y hy).choose_spec.1
  have hφF : ∀ {y : ℝ}, 0 < y → φ (F y) = y := fun {y} hy ↦ by
    dsimp only [F]; split_ifs; exact (hφ_surj y hy).choose_spec.2
  have hFφ : ∀ {t : ℝ}, 1 < t → F (φ t) = t := fun {t} ht ↦
    hφ_mono.injOn (hF_gt (hφ_pos t ht)) ht (hφF (hφ_pos t ht))
  have hF_mono : StrictMonoOn F (Ioi 0) := fun y₁ hy₁ y₂ hy₂ hy12 ↦ by_contra fun hle ↦ by
    have hmono := hφ_mono.monotoneOn (hF_gt hy₂) (hF_gt hy₁) (not_lt.mp hle)
    rw [hφF hy₁, hφF hy₂] at hmono; linarith
  have hF_one : Tendsto F (𝓝[>] 0) (𝓝 1) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let t₁ : ℝ := 1 + min (ε / 2) (1 / 2)
    have ht₁_gt1 : 1 < t₁ := by linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2)]
    filter_upwards [Ioo_mem_nhdsGT (hφ_pos t₁ ht₁_gt1)] with y hy
    have hFyt : F y < t₁ := by simpa [hFφ ht₁_gt1] using hF_mono hy.1 (hφ_pos t₁ ht₁_gt1) hy.2
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hF_gt hy.1))]
    dsimp only [t₁] at hFyt; linarith [min_le_left (ε / 2) (1 / 2)]
  have hF_top : Tendsto F atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    have ht1 : 1 < max M 2 := by linarith [le_max_right M 2]
    refine ⟨φ (max M 2), fun y hy ↦ (le_max_left M 2).trans ?_⟩
    simpa [hFφ ht1] using hF_mono.monotoneOn (hφ_pos _ ht1) ((hφ_pos _ ht1).trans_le hy) hy
  have hF_contAt : ∀ {y : ℝ}, 0 < y → ContinuousAt F y := fun {y} hy ↦ by
    rw [Metric.continuousAt_iff]; intro ε hε
    let t₁ : ℝ := max ((1 + F y) / 2) (F y - ε / 2); let t₂ : ℝ := F y + ε / 2
    have ht₁_gt1 : 1 < t₁ := lt_max_of_lt_left (by linarith [hF_gt hy])
    have ht₁_lt : t₁ < F y := max_lt (by linarith [hF_gt hy]) (by linarith)
    have ht₂_gt1 : 1 < t₂ := by dsimp only [t₂]; linarith [hF_gt hy]
    refine ⟨min (y - φ t₁) (φ t₂ - y), lt_min
      (sub_pos.mpr (by rw [← hφF hy]; exact hφ_mono ht₁_gt1 (hF_gt hy) ht₁_lt))
      (sub_pos.mpr (by
        rw [← hφF hy]; exact hφ_mono (hF_gt hy) ht₂_gt1 (by dsimp only [t₂]; linarith))),
      fun {z} hz ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hz ⊢
    have hz1 : φ t₁ < z := by linarith [(lt_min_iff.mp (by linarith [hz.1] : y - z < _)).1]
    have hz2 : z < φ t₂ := by linarith [(lt_min_iff.mp hz.2).2]
    have hz0 : 0 < z := (hφ_pos t₁ ht₁_gt1).trans hz1
    have hFz1 : t₁ < F z := by simpa [hFφ ht₁_gt1] using hF_mono (hφ_pos t₁ ht₁_gt1) hz0 hz1
    have hFz2 : F z < t₂ := by simpa [hFφ ht₂_gt1] using hF_mono hz0 (hφ_pos t₂ ht₂_gt1) hz2
    dsimp only [t₁, t₂] at hFz1 hFz2
    constructor <;> linarith [le_max_right ((1 + F y) / 2) (F y - ε / 2)]
  have hF_deriv : ∀ {y : ℝ}, 0 < y → HasDerivAt F (φ' (F y))⁻¹ y := fun {y} hy ↦
    HasDerivAt.of_local_left_inverse (hF_contAt hy) (hφ_deriv (F y) (hF_gt hy))
      (hφ'_pos (F y) (hF_gt hy)).ne' (mem_of_superset (Ioi_mem_nhds hy) fun _ hz ↦ hφF hz)
  let G : ℝ → ℝ := fun u ↦ (F u⁻¹)⁻¹
  let gW : ℝ → ℝ := fun u ↦ if 0 < u then (F u⁻¹ ^ 2)⁻¹ * (u ^ 2)⁻¹ * (φ' (F u⁻¹))⁻¹ else 0
  have hG_deriv : ∀ u > 0, HasDerivAt G (gW u) u := fun u hu ↦
    ((hasDerivAt_inv (zero_lt_one.trans (hF_gt (inv_pos.mpr hu))).ne').comp u
      ((hF_deriv (inv_pos.mpr hu)).comp u (hasDerivAt_inv hu.ne'))).congr_deriv
      (by simp only [gW, hu, ↓reduceIte]; ring)
  have hgW_pos : ∀ w > 0, 0 < gW w := fun w hw ↦ by
    simp only [gW, hw, ↓reduceIte]
    exact mul_pos (mul_pos (inv_pos.mpr (sq_pos_of_pos (zero_lt_one.trans
      (hF_gt (inv_pos.mpr hw))))) (inv_pos.mpr (sq_pos_of_pos hw)))
      (inv_pos.mpr (hφ'_pos _ (hF_gt (inv_pos.mpr hw))))
  have hgW_cont : ContinuousOn gW (Ioi 0) := by
    have hF_cont : ContinuousOn F (Ioi 0) :=
      fun _ hy ↦ (hF_contAt (mem_Ioi.mp hy)).continuousWithinAt
    have hFu : ContinuousOn (fun u : ℝ ↦ F u⁻¹) (Ioi 0) :=
      hF_cont.comp ((continuousOn_id : ContinuousOn (fun u : ℝ ↦ u) (Ioi 0)).inv₀
        fun _ hu ↦ (mem_Ioi.mp hu).ne') fun _ hu ↦ mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp hu))
    refine ContinuousOn.congr ((((hFu.pow 2).inv₀ fun _ hu ↦
      pow_ne_zero 2 (zero_lt_one.trans (hF_gt (inv_pos.mpr (mem_Ioi.mp hu)))).ne').mul
      (((continuousOn_id : ContinuousOn (fun u : ℝ ↦ u) (Ioi 0)).pow 2).inv₀ fun _ hu ↦
        pow_ne_zero 2 (mem_Ioi.mp hu).ne')).mul
      ((hφ'_cont.comp hFu fun _ hu ↦ mem_Ioi.mpr (hF_gt (inv_pos.mpr (mem_Ioi.mp hu)))).inv₀
        fun _ hu ↦ (hφ'_pos _ (hF_gt (inv_pos.mpr (mem_Ioi.mp hu)))).ne'))
      fun u hu ↦ by simp only [gW, mem_Ioi.mp hu, ↓reduceIte, Pi.mul_apply, Pi.inv_apply,
        Pi.pow_apply, Function.comp_apply, id_eq]
  have hG_zero : Tendsto G (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hF_top.comp tendsto_inv_nhdsGT_zero)
  have hG_one : Tendsto G atTop (𝓝 1) := by
    simpa [G, Function.comp_def] using
      (tendsto_inv₀ one_ne_zero).comp (hF_one.comp tendsto_inv_atTop_nhdsGT_zero)
  obtain ⟨_, _, hlint_Ioi, hcdf⟩ :=
    hasDerivAt_cdfW_witness hG_deriv hgW_cont hgW_pos hG_zero hG_one
  obtain ⟨Ω, hΩ, P, hP_prob, X, W, Z, gZ, hZ0_gauss, hbasic, hiid⟩ :=
    exists_iid_witness_of_density gW μ hgW_cont hgW_pos hlint_Ioi
  have hF_rv : Asymptotics.IsRegularlyVarying F (1 / (2 * α)) := by
    rw [one_div]; exact strictMono_inv_rv h2α_pos hφ_mono (fun _ hy ↦ hF_gt hy)
      (fun _ hy ↦ hφF hy) hF_top (by simpa [φ, sq, two_mul] using hC_rv.mul hC_rv)
  have hG_rv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) (1 / (2 * α)) := by
    simpa only [neg_neg] using
      (Asymptotics.isRegularlyVarying_iff_isRegularlyVaryingAtZero_inv.mp hF_rv.inv).congr
        (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ (hcdf u hu).symm)
  have hB_sq : ∀ t > 1, scaleB gW t = (C t) ^ 2 := fun t ht ↦ by
    have hφ_pos_t : 0 < (φ t)⁻¹ := inv_pos.mpr (hφ_pos t ht)
    have hcdf_eq : cdfW gW (φ t)⁻¹ = t⁻¹ := by
      rw [hcdf (φ t)⁻¹ hφ_pos_t]; dsimp only [G]; rw [inv_inv, hFφ ht]
    rw [scaleB_def, ← hcdf_eq, invCdfW_cdfW (fun _ hw ↦ hbasic.pos_gW hw) hbasic.integrableOn_gW
      hbasic.integral_gW hφ_pos_t.le, inv_inv]
  exact ⟨Ω, hΩ, P, hP_prob, X, W, Z, gZ, gW, hZ0_gauss, hbasic, hiid, hbeta_pos, hbeta_lt1,
    hG_rv, fun t ht ↦ by rw [hB_sq t ht, Real.sqrt_sq (hC_pos t ht).le], hB_sq⟩

/-! ### 3. Section 5 Examples 1, 2, Repaired Example 3, and Log-Log Asymptotics -/

private lemma invCdfW_asymp_of_cdfW_asymp_log_log {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW)
    {β : ℝ} (hβ : 0 < β) (γ δ : ℝ) {c : ℝ} (hc : 0 < c)
    (hG : cdfW gW ~[𝓝[>] 0]
      (fun u ↦ c * u ^ β * |Real.log u| ^ γ * (Real.log |Real.log u|) ^ δ)) :
    invCdfW gW ~[𝓝[>] 0]
      (fun v ↦ (c⁻¹ * β ^ γ) ^ β⁻¹ * v ^ β⁻¹ *
        |Real.log v| ^ (-γ / β) * (Real.log |Real.log v|) ^ (-δ / β)) := by
  let K₀ : ℝ := (c⁻¹ * β ^ γ) ^ β⁻¹
  have hK₀_pos : 0 < K₀ :=
    Real.rpow_pos_of_pos (mul_pos (inv_pos.mpr hc) (Real.rpow_pos_of_pos hβ γ)) _
  let H₀ : ℝ → ℝ := fun v ↦
    K₀ * v ^ β⁻¹ * |Real.log v| ^ (-γ / β) * (Real.log |Real.log v|) ^ (-δ / β)
  have h_e1 : ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < v ∧ v < Real.exp (-1) :=
    Ioo_mem_nhdsGT (Real.exp_pos (-1))
  have hH₀_pos : ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < H₀ v := h_e1.mono fun v hv ↦ by
    have hlv : Real.log v < -1 := by simpa using Real.log_lt_log hv.1 hv.2
    have habs : 1 < |Real.log v| := by rw [abs_of_neg (by linarith)]; linarith
    exact mul_pos (mul_pos (mul_pos hK₀_pos (Real.rpow_pos_of_pos hv.1 _))
      (Real.rpow_pos_of_pos (zero_lt_one.trans habs) _))
      (Real.rpow_pos_of_pos (Real.log_pos habs) _)
  have hH₀_tend0 : Tendsto H₀ (𝓝[>] 0) (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_nhdsGT_zero_neg (inv_pos.mpr hβ)
      (-γ / β + |(-δ / β)|)).const_mul K₀
    rw [mul_zero] at h0
    refine squeeze_zero' (hH₀_pos.mono fun _ h ↦ h.le) ?_ h0
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-Real.exp 1))] with v hv
    have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have hlv : Real.log v < -Real.exp 1 := by simpa using Real.log_lt_log hv.1 hv.2
    have habs : Real.exp 1 < |Real.log v| := by rw [abs_of_neg (by linarith)]; linarith
    have habs1 : 1 < |Real.log v| := hexp1.trans habs
    have hll1 : 1 < Real.log |Real.log v| :=
      (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) habs
    have hll_le : Real.log |Real.log v| ≤ |Real.log v| := Real.log_le_self (by positivity)
    have hpow_le : (Real.log |Real.log v|) ^ (-δ / β) ≤ |Real.log v| ^ |(-δ / β)| := by
      rcases le_or_gt 0 (-δ / β) with hnn | hneg
      · exact (Real.rpow_le_rpow (zero_lt_one.trans hll1).le hll_le hnn).trans
          (Real.rpow_le_rpow_of_exponent_le habs1.le (le_abs_self _))
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hll1.le hneg.le).trans
          (Real.one_le_rpow habs1.le (abs_nonneg _))
    dsimp only [H₀]
    rw [Real.rpow_add (by linarith [Real.exp_pos 1] : 0 < |Real.log v|)]
    calc K₀ * v ^ β⁻¹ * |Real.log v| ^ (-γ / β) * (Real.log |Real.log v|) ^ (-δ / β)
        ≤ K₀ * v ^ β⁻¹ * |Real.log v| ^ (-γ / β) * |Real.log v| ^ |(-δ / β)| :=
          mul_le_mul_of_nonneg_left hpow_le
            (mul_nonneg (mul_nonneg hK₀_pos.le (Real.rpow_nonneg hv.1.le _))
              (Real.rpow_nonneg (by positivity) _))
      _ = K₀ * (v ^ β⁻¹ * (|Real.log v| ^ (-γ / β) * |Real.log v| ^ |(-δ / β)|)) := by ring
  have hH₀_tend : Tendsto H₀ (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hH₀_tend0, hH₀_pos⟩
  have hlog_neg_atTop : Tendsto (fun v : ℝ ↦ -Real.log v) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hll_div : Tendsto (fun v : ℝ ↦ Real.log (Real.log (-Real.log v)) / (-Real.log v))
      (𝓝[>] 0) (𝓝 0) := by
    have htop : Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / x) atTop (𝓝 0) := by
      have h_eq : (fun x : ℝ ↦ Real.log (Real.log x) / x) =ᶠ[atTop]
          fun x ↦ (Real.log (Real.log x) / Real.log x) * (Real.log x / x) := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        field_simp [(Real.log_pos hx).ne']
      simpa only [mul_zero] using
        ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop).mul
          Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).congr' h_eq.symm
    exact htop.comp hlog_neg_atTop
  have hlog_H₀_eq : (fun v ↦ |Real.log (H₀ v)|) ~[𝓝[>] 0] (fun v ↦ β⁻¹ * |Real.log v|) := by
    have h1 : Tendsto (fun v ↦ 1 - β * Real.log K₀ / (-Real.log v) +
        γ * (Real.log (-Real.log v) / (-Real.log v)) +
        δ * (Real.log (Real.log (-Real.log v)) / (-Real.log v))) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_neg_atTop)).add
        (tendsto_const_nhds.mul
          (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog_neg_atTop))).add
        (tendsto_const_nhds.mul hll_div)
    refine Asymptotics.isEquivalent_of_tendsto_one (h1.congr' ?_)
    filter_upwards [h_e1, hH₀_pos,
      hH₀_tend0.eventually (eventually_lt_nhds (Real.exp_pos (-1)))] with v hv hHv0 hHve1
    have hlv_lt : Real.log v < -1 := by simpa using Real.log_lt_log hv.1 hv.2
    have hlv_neg : Real.log v < 0 := by linarith
    have hlv_pos : 1 < -Real.log v := by linarith
    have hllv_pos : 0 < Real.log (-Real.log v) := Real.log_pos hlv_pos
    have hHv1 : H₀ v < 1 := hHve1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
    have hl_eq : Real.log (H₀ v) =
        Real.log K₀ + β⁻¹ * Real.log v + (-γ / β) * Real.log (-Real.log v) +
          (-δ / β) * Real.log (Real.log (-Real.log v)) := by
      dsimp only [H₀]
      rw [abs_of_neg hlv_neg,
        Real.log_mul (mul_pos (mul_pos hK₀_pos (Real.rpow_pos_of_pos hv.1 _))
          (Real.rpow_pos_of_pos (zero_lt_one.trans hlv_pos) _)).ne'
          (Real.rpow_pos_of_pos hllv_pos _).ne',
        Real.log_mul (mul_pos hK₀_pos (Real.rpow_pos_of_pos hv.1 _)).ne'
          (Real.rpow_pos_of_pos (zero_lt_one.trans hlv_pos) _).ne',
        Real.log_mul hK₀_pos.ne' (Real.rpow_pos_of_pos hv.1 _).ne',
        Real.log_rpow hv.1, Real.log_rpow (zero_lt_one.trans hlv_pos), Real.log_rpow hllv_pos]
    dsimp only [Pi.div_apply]
    rw [abs_of_neg (Real.log_neg hHv0 hHv1), abs_of_neg hlv_neg, hl_eq]
    field_simp [hβ.ne', hlv_neg.ne]; ring
  have hpow_log_eq : (fun v ↦ |Real.log (H₀ v)| ^ γ) ~[𝓝[>] 0]
      (fun v ↦ β ^ (-γ) * |Real.log v| ^ γ) :=
    (isEquivalent_rpow hlog_H₀_eq (h_e1.mono fun v hv ↦ by
      have hlv : Real.log v < -1 := by simpa using Real.log_lt_log hv.1 hv.2
      exact mul_pos (inv_pos.mpr hβ) (abs_pos.mpr (by linarith))) γ).trans
      (Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun v ↦ by
        dsimp only; rw [Real.mul_rpow (inv_pos.mpr hβ).le (abs_nonneg _), Real.inv_rpow hβ.le,
          ← Real.rpow_neg hβ.le]))
  have hll_H₀_eq : (fun v ↦ Real.log |Real.log (H₀ v)|) ~[𝓝[>] 0]
      (fun v ↦ Real.log |Real.log v|) := by
    have hll_top : Tendsto (fun v : ℝ ↦ Real.log |Real.log v|) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp tendsto_abs_log_nhdsGT_zero
    have hlog_div : Tendsto (fun v : ℝ ↦ Real.log (|Real.log (H₀ v)| / |Real.log v|))
        (𝓝[>] 0) (𝓝 (Real.log β⁻¹)) := by
      have hlim := (Asymptotics.isEquivalent_iff_tendsto_one (h_e1.mono fun v hv ↦ by
        have hlv : Real.log v < -1 := by simpa using Real.log_lt_log hv.1 hv.2
        exact (mul_pos (inv_pos.mpr hβ) (abs_pos.mpr (by linarith))).ne')).mp hlog_H₀_eq
      have hratio : Tendsto (fun v : ℝ ↦ |Real.log (H₀ v)| / |Real.log v|)
          (𝓝[>] 0) (𝓝 β⁻¹) := by
        simpa using (hlim.const_mul β⁻¹).congr (fun v ↦ by
          dsimp only [Pi.div_apply]; field_simp [hβ.ne'])
      exact (Real.continuousAt_log (inv_pos.mpr hβ).ne').tendsto.comp hratio
    have h1 : Tendsto (fun v : ℝ ↦ 1 + Real.log (|Real.log (H₀ v)| / |Real.log v|) /
        Real.log |Real.log v|) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hlog_div.div_atTop hll_top)
    refine Asymptotics.isEquivalent_of_tendsto_one (h1.congr' ?_)
    filter_upwards [h_e1, hH₀_pos,
      hH₀_tend0.eventually (eventually_lt_nhds (Real.exp_pos (-1)))] with v hv hHv0 hHve1
    have hlv_lt : Real.log v < -1 := by simpa using Real.log_lt_log hv.1 hv.2
    have hlHv_lt : Real.log (H₀ v) < -1 := by simpa using Real.log_lt_log hHv0 hHve1
    have hlv_pos : 1 < |Real.log v| := by rw [abs_of_neg (by linarith)]; linarith
    have hlHv_pos : 1 < |Real.log (H₀ v)| := by rw [abs_of_neg (by linarith)]; linarith
    have hll_pos : 0 < Real.log |Real.log v| := Real.log_pos hlv_pos
    dsimp only [Pi.div_apply]
    rw [Real.log_div (zero_lt_one.trans hlHv_pos).ne' (zero_lt_one.trans hlv_pos).ne']
    field_simp [hll_pos.ne']; ring
  have hpow_ll_eq : (fun v ↦ (Real.log |Real.log (H₀ v)|) ^ δ) ~[𝓝[>] 0]
      (fun v ↦ (Real.log |Real.log v|) ^ δ) :=
    isEquivalent_rpow hll_H₀_eq (h_e1.mono fun v hv ↦ by
      have hlv : Real.log v < -1 := by simpa using Real.log_lt_log hv.1 hv.2
      exact Real.log_pos (by rw [abs_of_neg (by linarith)]; linarith)) δ
  have hpow_H₀_eq : (fun v ↦ c * (H₀ v) ^ β) =ᶠ[𝓝[>] 0]
      (fun v ↦ β ^ γ * v * |Real.log v| ^ (-γ) * (Real.log |Real.log v|) ^ (-δ)) := by
    filter_upwards [h_e1] with v hv
    have hlv : Real.log v < -1 := by simpa using Real.log_lt_log hv.1 hv.2
    have hll_nn : 0 ≤ Real.log |Real.log v| :=
      (Real.log_pos (by rw [abs_of_neg (by linarith)]; linarith)).le
    dsimp only [H₀]
    rw [Real.mul_rpow (mul_nonneg (mul_nonneg hK₀_pos.le (Real.rpow_nonneg hv.1.le _))
        (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg hll_nn _),
      Real.mul_rpow (mul_nonneg hK₀_pos.le (Real.rpow_nonneg hv.1.le _))
        (Real.rpow_nonneg (abs_nonneg _) _),
      Real.mul_rpow hK₀_pos.le (Real.rpow_nonneg hv.1.le _),
      Real.rpow_inv_rpow (mul_pos (inv_pos.mpr hc) (Real.rpow_pos_of_pos hβ γ)).le hβ.ne',
      Real.rpow_inv_rpow hv.1.le hβ.ne',
      ← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ (-γ) hβ.ne',
      ← Real.rpow_mul hll_nn, div_mul_cancel₀ (-δ) hβ.ne']
    field_simp [hc.ne']
  have hf₀_H₀ : (fun v ↦ c * (H₀ v) ^ β * |Real.log (H₀ v)| ^ γ *
      (Real.log |Real.log (H₀ v)|) ^ δ) ~[𝓝[>] 0] id := by
    refine (((hpow_H₀_eq.isEquivalent).mul hpow_log_eq).mul hpow_ll_eq).trans
      (Filter.EventuallyEq.isEquivalent ?_)
    filter_upwards [h_e1] with v hv
    have hlv : Real.log v < -1 := by simpa using Real.log_lt_log hv.1 hv.2
    have hlv_pos : 1 < |Real.log v| := by rw [abs_of_neg (by linarith)]; linarith
    have hll_pos : 0 < Real.log |Real.log v| := Real.log_pos hlv_pos
    dsimp only [Pi.mul_apply, id_eq]
    rw [show β ^ γ * v * |Real.log v| ^ (-γ) * (Real.log |Real.log v|) ^ (-δ) *
        (β ^ (-γ) * |Real.log v| ^ γ) * (Real.log |Real.log v|) ^ δ =
        (β ^ γ * β ^ (-γ)) * (|Real.log v| ^ (-γ) * |Real.log v| ^ γ) *
          ((Real.log |Real.log v|) ^ (-δ) * (Real.log |Real.log v|) ^ δ) * v by ring,
      ← Real.rpow_add hβ, add_neg_cancel, Real.rpow_zero,
      ← Real.rpow_add (zero_lt_one.trans hlv_pos), neg_add_cancel, Real.rpow_zero,
      ← Real.rpow_add hll_pos, neg_add_cancel, Real.rpow_zero]; ring
  have hG_rv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) β :=
    Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mpr
      ((Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp
        (isRegularlyVaryingAtZero_rpow_mul_abs_log_log hc)).of_isEquivalent
        (hG.comp_tendsto tendsto_inv_atTop_nhdsGT_zero))
  have hratio : Tendsto (fun v ↦ cdfW gW (H₀ v) / v) (𝓝[>] 0) (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      (eventually_mem_nhdsWithin.mono fun _ (hv : 0 < _) ↦ hv.ne')).mp
      ((hG.comp_tendsto hH₀_tend).trans hf₀_H₀)
  have hlim : ∀ {r : ℝ}, 0 < r →
      Tendsto (fun v ↦ cdfW gW (r * H₀ v) / v) (𝓝[>] 0) (𝓝 (r ^ β)) := fun {r} hr ↦ by
    have heq : (fun v ↦ cdfW gW (r * H₀ v) / cdfW gW (H₀ v) * (cdfW gW (H₀ v) / v)) =ᶠ[𝓝[>] 0]
        fun v ↦ cdfW gW (r * H₀ v) / v := by
      filter_upwards [hH₀_pos, self_mem_nhdsWithin,
        hH₀_tend.eventually hG_rv.eventually_ne_zero] with v _ _ hGv
      field_simp [hGv]
    simpa only [mul_one] using (((hG_rv.tendsto_div hr).comp hH₀_tend).mul hratio).congr' heq
  rw [Asymptotics.isEquivalent_iff_tendsto_one (hH₀_pos.mono fun _ h ↦ h.ne'),
    Metric.tendsto_nhds]; intro ε hε
  let η : ℝ := min (1 / 2) (ε / 2); let r₁ : ℝ := 1 - η; let r₂ : ℝ := 1 + η
  have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hr₁_pos : 0 < r₁ := sub_pos.mpr hη_lt1
  have hr₂_pos : 0 < r₂ := by
    dsimp only [r₂]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hε)]
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hH₀_pos,
    (hlim hr₁_pos).eventually (eventually_lt_nhds (Real.rpow_lt_one hr₁_pos.le
      (by dsimp only [r₁]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hε)]) hβ)),
    (hlim hr₂_pos).eventually (eventually_gt_nhds (Real.one_lt_rpow
      (by dsimp only [r₂]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hε)]) hβ))]
    with v hv hHv h1 h2
  have hG_inv : cdfW gW (invCdfW gW v) = v :=
    cdfW_invCdfW (fun _ hw ↦ hbasic.pos_gW hw) hbasic.integrableOn_gW hbasic.integral_gW
      hv.1.le hv.2
  have hstrict := cdfW_strictMonoOn (fun _ hw ↦ hbasic.pos_gW hw) hbasic.integrableOn_gW
    hbasic.integral_gW
  have hgW0 : ∀ w > 0, 0 ≤ gW w := fun _ hw ↦ (hbasic.pos_gW hw).le
  have hlow : r₁ * H₀ v < invCdfW gW v := by_contra fun hle ↦ by
    have := hstrict.monotoneOn
      (invCdfW_nonneg hgW0 hbasic.integrableOn_gW hbasic.integral_gW v)
      (mul_pos hr₁_pos hHv).le (not_lt.mp hle)
    rw [hG_inv] at this; exact not_le.mpr ((div_lt_one hv.1).mp h1) this
  have hhigh : invCdfW gW v < r₂ * H₀ v := by_contra fun hle ↦ by
    have := hstrict.monotoneOn (mul_pos hr₂_pos hHv).le
      (invCdfW_nonneg hgW0 hbasic.integrableOn_gW hbasic.integral_gW v) (not_lt.mp hle)
    rw [hG_inv] at this; exact not_le.mpr ((one_lt_div hv.1).mp h2) this
  dsimp only [Pi.div_apply]; rw [Real.dist_eq, abs_lt]
  have hdl : r₁ < invCdfW gW v / H₀ v := (lt_div_iff₀ hHv).mpr hlow
  have hdh : invCdfW gW v / H₀ v < r₂ := (div_lt_iff₀ hHv).mpr hhigh
  dsimp only [r₁, r₂] at hdl hdh
  constructor <;> linarith [(min_le_right (1 / 2 : ℝ) (ε / 2)).trans_lt (half_lt_self hε)]

/-- Asymptotic behavior of `scaleB gW` for `cdfW gW u ~ c u^β |log u|^γ (log |log u|)^δ`. -/
lemma scaleB_asymp_of_cdfW_asymp_log_log {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW)
    {β : ℝ} (hβ : 0 < β) (γ δ : ℝ) {c : ℝ} (hc : 0 < c)
    (hG : cdfW gW ~[𝓝[>] 0]
      (fun u ↦ c * u ^ β * |Real.log u| ^ γ * (Real.log |Real.log u|) ^ δ)) :
    scaleB gW ~[atTop]
      (fun t ↦ (c * β ^ (-γ)) ^ β⁻¹ * t ^ β⁻¹ * (Real.log t) ^ (γ / β) *
        (Real.log (Real.log t)) ^ (δ / β)) := by
  have hB : scaleB gW ~[atTop]
      (fun t ↦ ((c⁻¹ * β ^ γ) ^ β⁻¹ * (t⁻¹) ^ β⁻¹ * |Real.log t⁻¹| ^ (-γ / β) *
        (Real.log |Real.log t⁻¹|) ^ (-δ / β))⁻¹) :=
    (((invCdfW_asymp_of_cdfW_asymp_log_log hbasic hβ γ δ hc hG).comp_tendsto
      tendsto_inv_atTop_nhdsGT_zero).inv).congr_left
      (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.inv_apply, Function.comp_apply]; rw [scaleB_def])
  refine hB.trans (Filter.EventuallyEq.isEquivalent ?_)
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with t ht
  have hl_gt1 : 1 < Real.log t := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) ht
  have hl_pos : 0 < Real.log t := zero_lt_one.trans hl_gt1
  have hll_pos : 0 < Real.log (Real.log t) := Real.log_pos hl_gt1
  rw [mul_inv, mul_inv, mul_inv,
    ← Real.inv_rpow (mul_pos (inv_pos.mpr hc) (Real.rpow_pos_of_pos hβ γ)).le,
    mul_inv, inv_inv, ← Real.rpow_neg hβ.le,
    Real.inv_rpow (zero_lt_one.trans ((Real.one_lt_exp_iff.mpr one_pos).trans ht)).le, inv_inv,
    Real.log_inv, abs_neg, abs_of_pos hl_pos, ← Real.rpow_neg hl_pos.le,
    ← Real.rpow_neg hll_pos.le, neg_div, neg_neg, neg_div, neg_neg]

private lemma invCdfW_asymp_of_cdfW_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW)
    {β : ℝ} (hβ : 0 < β) (γ : ℝ) {c : ℝ} (hc : 0 < c)
    (hG : cdfW gW ~[𝓝[>] 0] (fun u ↦ c * u ^ β * |Real.log u| ^ γ)) :
    invCdfW gW ~[𝓝[>] 0] (fun v ↦ (c⁻¹ * β ^ γ) ^ β⁻¹ * v ^ β⁻¹ * |Real.log v| ^ (-γ / β)) := by
  have hG' : cdfW gW ~[𝓝[>] 0]
      (fun u ↦ c * u ^ β * |Real.log u| ^ γ * (Real.log |Real.log u|) ^ (0 : ℝ)) := by
    simpa [Real.rpow_zero] using hG
  simpa [Real.rpow_zero] using invCdfW_asymp_of_cdfW_asymp_log_log hbasic hβ γ 0 hc hG'

private lemma scaleB_asymp_of_cdfW_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW)
    {β : ℝ} (hβ : 0 < β) (γ : ℝ) {c : ℝ} (hc : 0 < c)
    (hG : cdfW gW ~[𝓝[>] 0] (fun u ↦ c * u ^ β * |Real.log u| ^ γ)) :
    scaleB gW ~[atTop] (fun t ↦ (c * β ^ (-γ)) ^ β⁻¹ * t ^ β⁻¹ * (Real.log t) ^ (γ / β)) := by
  have hG' : cdfW gW ~[𝓝[>] 0]
      (fun u ↦ c * u ^ β * |Real.log u| ^ γ * (Real.log |Real.log u|) ^ (0 : ℝ)) := by
    simpa [Real.rpow_zero] using hG
  simpa [Real.rpow_zero] using scaleB_asymp_of_cdfW_asymp_log_log hbasic hβ γ 0 hc hG'

/-- Section 5, Example 1 (`sts-review.tex:455-464`): asymptotic behavior of `invCdfW gW` when
`cdfW gW u ~ c * u ^ β * |log u| ^ γ` as `u → 0⁺` for `β > 0`. -/
theorem example1_invCdfW_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW)
    {β : ℝ} (hβ0 : 0 < β) (γ : ℝ) {c : ℝ} (hc : 0 < c)
    (hG : cdfW gW ~[𝓝[>] 0] (fun u ↦ c * u ^ β * |Real.log u| ^ γ)) :
    invCdfW gW ~[𝓝[>] 0] (fun v ↦ (c⁻¹ * β ^ γ) ^ β⁻¹ * v ^ β⁻¹ * |Real.log v| ^ (-γ / β)) :=
  invCdfW_asymp_of_cdfW_asymp hbasic hβ0 γ hc hG

/-- Section 5, Example 1 (`sts-review.tex:465-468`): asymptotic behavior of `scaleB gW` when
`cdfW gW u ~ c * u ^ β * |log u| ^ γ` as `u → 0⁺` for `β > 0`. -/
theorem example1_scaleB_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW)
    {β : ℝ} (hβ0 : 0 < β) (γ : ℝ) {c : ℝ} (hc : 0 < c)
    (hG : cdfW gW ~[𝓝[>] 0] (fun u ↦ c * u ^ β * |Real.log u| ^ γ)) :
    scaleB gW ~[atTop] (fun t ↦ (c * β ^ (-γ)) ^ β⁻¹ * t ^ β⁻¹ * (Real.log t) ^ (γ / β)) :=
  scaleB_asymp_of_cdfW_asymp hbasic hβ0 γ hc hG

/-- Section 5, Example 1 (`sts-review.tex:469-472`): asymptotic convergence rate
`√(scaleB gW t)`. -/
theorem example1_sqrt_scaleB_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW)
    {β : ℝ} (hβ0 : 0 < β) (γ : ℝ) {c : ℝ} (hc : 0 < c)
    (hG : cdfW gW ~[𝓝[>] 0] (fun u ↦ c * u ^ β * |Real.log u| ^ γ)) :
    (fun t ↦ √(scaleB gW t)) ~[atTop]
      (fun t ↦ √((c * β ^ (-γ)) ^ β⁻¹) * t ^ (1 / (2 * β)) * (Real.log t) ^ (γ / (2 * β))) := by
  have hK_pos : 0 < (c * β ^ (-γ)) ^ β⁻¹ :=
    Real.rpow_pos_of_pos (mul_pos hc (Real.rpow_pos_of_pos hβ0 (-γ))) _
  have hsqrt := isEquivalent_sqrt (example1_scaleB_asymp hbasic hβ0 γ hc hG)
    ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ mul_pos
      (mul_pos hK_pos (Real.rpow_pos_of_pos (zero_lt_one.trans ht) _))
      (Real.rpow_pos_of_pos (Real.log_pos ht) _))
  refine hsqrt.trans (Filter.EventuallyEq.isEquivalent ((eventually_gt_atTop (1 : ℝ)).mono
    fun t ht ↦ by
      have ht0 : 0 ≤ t := (zero_lt_one.trans ht).le; dsimp only
      rw [Real.sqrt_mul (mul_nonneg hK_pos.le (Real.rpow_nonneg ht0 _)),
        Real.sqrt_mul hK_pos.le, Real.sqrt_eq_rpow (t ^ β⁻¹),
        Real.sqrt_eq_rpow (Real.log t ^ (γ / β)), ← Real.rpow_mul ht0,
        ← Real.rpow_mul (Real.log_pos ht).le,
        show β⁻¹ * (1 / 2) = 1 / (2 * β) by ring, show γ / β * (1 / 2) = γ / (2 * β) by ring]))

private lemma cdfW_inv_log_log_asymp {gW : ℝ → ℝ} {c γ δ : ℝ}
    (hG : cdfW gW ~[𝓝[>] 0]
      (fun u ↦ c * u * |Real.log u| ^ γ * (Real.log |Real.log u|) ^ δ)) :
    (fun u ↦ cdfW gW u⁻¹) ~[atTop]
      (fun u ↦ c * u⁻¹ * (Real.log u) ^ γ * (Real.log (Real.log u)) ^ δ) :=
  (hG.comp_tendsto tendsto_inv_atTop_nhdsGT_zero).trans (Filter.EventuallyEq.isEquivalent
    ((eventually_gt_atTop (1 : ℝ)).mono fun u hu ↦ by
      dsimp only [Function.comp_apply]
      rw [Real.log_inv, abs_neg, abs_of_pos (Real.log_pos hu)]))

private lemma cdfW_inv_log_asymp {gW : ℝ → ℝ} {c γ : ℝ}
    (hG : cdfW gW ~[𝓝[>] 0] (fun u ↦ c * u * |Real.log u| ^ γ)) :
    (fun u ↦ cdfW gW u⁻¹) ~[atTop] (fun u ↦ c * u⁻¹ * (Real.log u) ^ γ) := by
  have hG' : cdfW gW ~[𝓝[>] 0]
      (fun u ↦ c * u * |Real.log u| ^ γ * (Real.log |Real.log u|) ^ (0 : ℝ)) := by
    simpa [Real.rpow_zero] using hG
  simpa [Real.rpow_zero] using cdfW_inv_log_log_asymp hG'

private lemma truncIntegralW_asymp_of_deriv {gW : ℝ → ℝ} {X₀ : ℝ} (hX₀_pos : 0 < X₀)
    {g F : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici X₀)) (hg_pos : ∀ u ≥ X₀, 0 < g u)
    (hF_deriv : ∀ u ≥ X₀, HasDerivAt F (g u) u) (hF_top : Tendsto F atTop atTop)
    (heq : (fun u ↦ cdfW gW u⁻¹) ~[atTop] g) :
    truncIntegralW gW ~[atTop] F := by
  have hg_int : ∀ a b : ℝ, X₀ ≤ a → a ≤ b → ∫ u in a..b, g u = F b - F a := fun a b ha hab ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ by rw [uIcc_of_le hab] at hu; exact hF_deriv u (ha.trans hu.1))
      ((hg_cont.mono fun _ (hx : _ ∈ Icc a b) ↦ ha.trans hx.1).intervalIntegrable_of_Icc hab)
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_ge_atTop X₀).mono fun u hu ↦ (hg_pos u hu).ne')).mp heq
  rw [Asymptotics.isEquivalent_iff_tendsto_one (hF_top.eventually_ne_atTop 0),
    Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := min (1 / 2) (ε / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hε)
  have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨X, hX⟩ := eventually_atTop.mp <| (eventually_ge_atTop X₀).and
    (hratio.eventually (Icc_mem_nhds (by linarith : 1 - η < 1) (by linarith : 1 < 1 + η)))
  have hXX₀ : X₀ ≤ X := (hX X le_rfl).1
  let C₀ : ℝ := truncIntegralW gW X; let M : ℝ := |C₀| + 2 * |F X|
  obtain ⟨T, hT⟩ := eventually_atTop.mp <| (eventually_ge_atTop X).and <|
    (hF_top.eventually (eventually_gt_atTop 0)).and (((tendsto_const_nhds (x := M)).div_atTop
      hF_top).eventually (eventually_lt_nhds (half_pos hε)))
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨hXt, hFt_pos, hMF⟩ := hT t ht
  have hsplit := truncIntegralW_split (gW := gW) (hX₀_pos.le.trans hXX₀) hXt
  have hint_G := intervalIntegrable_cdfW_inv (gW := gW) (hX₀_pos.le.trans hXX₀) hXt
  have hint_g : IntervalIntegrable g volume X t :=
    (hg_cont.mono (fun _ hu ↦ hXX₀.trans hu.1 : Icc X t ⊆ Ici X₀)).intervalIntegrable_of_Icc hXt
  have hlow_int : (1 - η) * (F t - F X) ≤ ∫ u in X..t, cdfW gW u⁻¹ := by
    rw [← hg_int X t hXX₀ hXt, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hXt (hint_g.const_mul _) hint_G fun u hu ↦
      (le_div_iff₀ (hg_pos u (hX u hu.1).1)).mp (hX u hu.1).2.1
  have hhigh_int : ∫ u in X..t, cdfW gW u⁻¹ ≤ (1 + η) * (F t - F X) := by
    rw [← hg_int X t hXX₀ hXt, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hXt hint_G (hint_g.const_mul _) fun u hu ↦
      (div_le_iff₀ (hg_pos u (hX u hu.1).1)).mp (hX u hu.1).2.2
  have hM_bd : ∀ r : ℝ, |r| ≤ 2 → |C₀ - r * F X| ≤ M := fun r hr ↦ (abs_sub _ _).trans <| by
    rw [abs_mul]; dsimp only [M]; linarith [mul_le_mul_of_nonneg_right hr (abs_nonneg (F X))]
  have h1 := (abs_le.mp (hM_bd (1 - η) (by rw [abs_of_pos (sub_pos.mpr hη_lt1)]; linarith))).1
  have h2 := (abs_le.mp (hM_bd (1 + η) (by rw [abs_of_pos (by linarith)]; linarith))).2
  dsimp only [C₀] at h1 h2
  have hdiv_low : 1 - η - M / F t ≤ truncIntegralW gW t / F t :=
    (le_div_iff₀ hFt_pos).mpr (by rw [sub_mul, div_mul_cancel₀ _ hFt_pos.ne']; linarith)
  have hdiv_high : truncIntegralW gW t / F t ≤ 1 + η + M / F t :=
    (div_le_iff₀ hFt_pos).mpr (by rw [add_mul, div_mul_cancel₀ _ hFt_pos.ne']; linarith)
  dsimp only [Pi.div_apply]; rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [min_le_right (1 / 2 : ℝ) (ε / 2),
    div_nonneg (by positivity : 0 ≤ M) hFt_pos.le]

private lemma log_scaleB_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW)
    {c : ℝ} (hc : 0 < c) (γ δ : ℝ)
    (hB : scaleB gW ~[atTop]
      (fun t ↦ c * t * (Real.log t) ^ γ * (Real.log (Real.log t)) ^ δ)) :
    (fun t ↦ Real.log (scaleB gW t)) ~[atTop] Real.log := by
  have hB_pos : ∀ᶠ t in atTop, 0 < scaleB gW t := (eventually_gt_atTop (1 : ℝ)).mono fun _ ht ↦
    scaleB_pos (fun _ hw ↦ hbasic.pos_gW hw) hbasic.integrableOn_gW hbasic.integral_gW ht
  have hlog_r : Tendsto (fun t ↦ Real.log (scaleB gW t /
      (c * t * (Real.log t) ^ γ * (Real.log (Real.log t)) ^ δ))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp
      ((Asymptotics.isEquivalent_iff_tendsto_one ((eventually_gt_atTop (Real.exp 1)).mono
        fun t ht ↦ by
          have hl1 : 1 < Real.log t := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) ht
          exact (mul_pos (mul_pos (mul_pos hc (zero_lt_one.trans ((Real.one_lt_exp_iff.mpr
            one_pos).trans ht))) (Real.rpow_pos_of_pos (zero_lt_one.trans hl1) γ))
            (Real.rpow_pos_of_pos (Real.log_pos hl1) δ)).ne')).mp hB)
  have hll_div : Tendsto (fun t : ℝ ↦ Real.log (Real.log (Real.log t)) / Real.log t)
      atTop (𝓝 0) := by
    have h1 : (fun t : ℝ ↦ Real.log (Real.log (Real.log t)) / Real.log t) =ᶠ[atTop]
        fun t ↦ (Real.log (Real.log (Real.log t)) / Real.log (Real.log t)) *
          (Real.log (Real.log t) / Real.log t) := by
      filter_upwards [eventually_gt_atTop (Real.exp 1)] with t ht
      have hl1 : 1 < Real.log t := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) ht
      field_simp [(Real.log_pos hl1).ne']
    simpa only [mul_zero] using (((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      Real.tendsto_log_atTop).comp Real.tendsto_log_atTop).mul
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        Real.tendsto_log_atTop)).congr' h1.symm
  have hnum : Tendsto (fun t ↦ (Real.log (scaleB gW t /
      (c * t * (Real.log t) ^ γ * (Real.log (Real.log t)) ^ δ)) + Real.log c) / Real.log t +
      γ * (Real.log (Real.log t) / Real.log t) +
      δ * (Real.log (Real.log (Real.log t)) / Real.log t)) atTop (𝓝 (0 + γ * 0 + δ * 0)) :=
    (((hlog_r.add tendsto_const_nhds).div_atTop Real.tendsto_log_atTop).add
      (tendsto_const_nhds.mul
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop))).add
      (tendsto_const_nhds.mul hll_div)
  have h1 : Tendsto (fun t ↦ 1 + (Real.log (scaleB gW t /
      (c * t * (Real.log t) ^ γ * (Real.log (Real.log t)) ^ δ)) + Real.log c +
      γ * Real.log (Real.log t) + δ * Real.log (Real.log (Real.log t))) / Real.log t)
      atTop (𝓝 1) := by
    rw [mul_zero, mul_zero, add_zero, add_zero] at hnum
    simpa [add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).add hnum).congr fun t ↦ by ring
  refine Asymptotics.isEquivalent_of_tendsto_one (h1.congr' ?_)
  filter_upwards [eventually_gt_atTop (Real.exp 1), hB_pos] with t ht hBt
  have ht0 : 0 < t := zero_lt_one.trans ((Real.one_lt_exp_iff.mpr one_pos).trans ht)
  have hl1 : 1 < Real.log t := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) ht
  have hl_pos : 0 < Real.log t := zero_lt_one.trans hl1
  have hll_pos : 0 < Real.log (Real.log t) := Real.log_pos hl1
  have hden_pos : 0 < c * t * (Real.log t) ^ γ * (Real.log (Real.log t)) ^ δ :=
    mul_pos (mul_pos (mul_pos hc ht0) (Real.rpow_pos_of_pos hl_pos γ))
      (Real.rpow_pos_of_pos hll_pos δ)
  have hlog_eq : Real.log (scaleB gW t) =
      Real.log (scaleB gW t / (c * t * (Real.log t) ^ γ * (Real.log (Real.log t)) ^ δ)) +
        Real.log c + Real.log t + γ * Real.log (Real.log t) +
        δ * Real.log (Real.log (Real.log t)) := by
    conv_lhs => rw [← div_mul_cancel₀ (scaleB gW t) hden_pos.ne']
    rw [Real.log_mul (div_pos hBt hden_pos).ne' hden_pos.ne',
      Real.log_mul (mul_pos (mul_pos hc ht0) (Real.rpow_pos_of_pos hl_pos γ)).ne'
        (Real.rpow_pos_of_pos hll_pos δ).ne',
      Real.log_mul (mul_pos hc ht0).ne' (Real.rpow_pos_of_pos hl_pos γ).ne',
      Real.log_mul hc.ne' ht0.ne', Real.log_rpow hl_pos, Real.log_rpow hll_pos]; ring
  dsimp only [Pi.div_apply]; rw [hlog_eq]; field_simp [hl_pos.ne']; ring

private lemma log_log_scaleB_asymp {B : ℝ → ℝ}
    (hlogB : (fun t ↦ Real.log (B t)) ~[atTop] Real.log) :
    (fun t ↦ Real.log (Real.log (B t))) ~[atTop] (fun t ↦ Real.log (Real.log t)) := by
  have hlog_r : Tendsto (fun t ↦ Real.log (Real.log (B t) / Real.log t)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Pi.div_apply, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp ((Asymptotics.isEquivalent_iff_tendsto_one
        ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ (Real.log_pos ht).ne')).mp hlogB)
  have hll_ratio : Tendsto (fun t ↦ Real.log (Real.log (B t)) / Real.log (Real.log t))
      atTop (𝓝 1) := by
    have h_lim : Tendsto (fun t ↦ 1 + Real.log (Real.log (B t) / Real.log t) /
        Real.log (Real.log t)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (hlog_r.div_atTop (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))
    refine h_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1),
      hlogB.eventually_pos ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ Real.log_pos ht)]
      with t ht hlt
    have hl_gt1 : 1 < Real.log t := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) ht
    have h_eq : Real.log (Real.log (B t)) =
        Real.log (Real.log t) + Real.log (Real.log (B t) / Real.log t) := by
      rw [← Real.log_mul (zero_lt_one.trans hl_gt1).ne'
        (div_pos hlt (zero_lt_one.trans hl_gt1)).ne',
        mul_div_cancel₀ _ (zero_lt_one.trans hl_gt1).ne']
    rw [h_eq, add_div, div_self (Real.log_pos hl_gt1).ne']
  exact Asymptotics.isEquivalent_of_tendsto_one hll_ratio

/-- Repaired `β = 1` criterion (`sts-review.tex:480`): when `cdfW gW u ~ c u |log u|^γ`,
`E[1/W] = ∞` (`expInvWENN P W = ⊤`) holds if and only if `-1 ≤ γ`. -/
theorem expInvWENN_eq_top_iff_neg_one_le_of_cdfW_asymp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW) {c : ℝ} (hc : 0 < c) (γ : ℝ)
    (hG : cdfW gW ~[𝓝[>] 0] (fun u ↦ c * u * |Real.log u| ^ γ)) :
    expInvWENN P W = ⊤ ↔ -1 ≤ γ := by
  rw [expInvWENN_eq_top_iff_tendsto_truncIntegralW hbasic.pos_W hbasic.measurable_W
    (weightMeasure_def gW ▸ hbasic.hasLaw_W)]
  have hG_inv := cdfW_inv_log_asymp hG
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one ((eventually_gt_atTop (1 : ℝ)).mono
    fun u hu ↦ (mul_pos (mul_pos hc (inv_pos.mpr (zero_lt_one.trans hu)))
      (Real.rpow_pos_of_pos (Real.log_pos hu) γ)).ne')).mp hG_inv
  constructor
  · intro hK_top
    by_contra hlt
    have hγ : γ < -1 := not_le.mp hlt
    have h1γ_neg : 1 + γ < 0 := by linarith
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp <| (eventually_ge_atTop (Real.exp 1)).and
      (hratio.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)))
    have hX₀_gt1 : 1 < X₀ := (Real.one_lt_exp_iff.mpr one_pos).trans_le (hX₀ X₀ le_rfl).1
    have hX₀_pos : 0 < X₀ := zero_lt_one.trans hX₀_gt1
    let C₀ : ℝ := (2 * c) / (-(1 + γ))
    have hC₀_pos : 0 < C₀ := div_pos (mul_pos two_pos hc) (by linarith)
    let M : ℝ := truncIntegralW gW X₀ + C₀ * (Real.log X₀) ^ (1 + γ)
    have hbd : ∀ t : ℝ, truncIntegralW gW t ≤ M := fun t ↦ by
      by_cases ht : t ≤ X₀
      · linarith [mono_truncIntegralW gW ht,
          mul_nonneg hC₀_pos.le (Real.rpow_nonneg (Real.log_pos hX₀_gt1).le (1 + γ))]
      · have hXt : X₀ ≤ t := le_of_not_ge ht
        have hsplit := truncIntegralW_split (gW := gW) hX₀_pos.le hXt
        have hint_G := intervalIntegrable_cdfW_inv (gW := gW) hX₀_pos.le hXt
        let g : ℝ → ℝ := fun u ↦ 2 * c * u⁻¹ * (Real.log u) ^ γ
        have hint_g : IntervalIntegrable g volume X₀ t :=
          ((continuousOn_const.mul ((continuousOn_id : ContinuousOn (fun u : ℝ ↦ u) (Icc X₀ t)).inv₀
            fun _ hu ↦ (hX₀_pos.trans_le hu.1).ne')).mul
            ((Real.continuousOn_log.mono fun _ (hu : _ ∈ Icc X₀ t) ↦
              (hX₀_pos.trans_le hu.1).ne').rpow_const fun _ hu ↦
              Or.inl (Real.log_pos (hX₀_gt1.trans_le hu.1)).ne')).intervalIntegrable_of_Icc hXt
        have hftc : ∫ u in X₀..t, g u =
            -C₀ * (Real.log t) ^ (1 + γ) - (-C₀ * (Real.log X₀) ^ (1 + γ)) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := g)
            (f := fun u : ℝ ↦ -C₀ * (Real.log u) ^ (1 + γ)) (fun u hu ↦ ?_) hint_g
          rw [uIcc_of_le hXt] at hu; have hu1 : 1 < u := hX₀_gt1.trans_le hu.1
          exact (((Real.hasDerivAt_rpow_const (p := 1 + γ)
            (Or.inl (Real.log_pos hu1).ne')).comp u (Real.hasDerivAt_log
              (hX₀_pos.trans_le hu.1).ne')).const_mul (-C₀)).congr_deriv (by
              dsimp only [g, C₀]; rw [show 1 + γ - 1 = γ by ring]
              field_simp [h1γ_neg.ne, (hX₀_pos.trans_le hu.1).ne'])
        have hmono_int : ∫ u in X₀..t, cdfW gW u⁻¹ ≤ ∫ u in X₀..t, g u :=
          intervalIntegral.integral_mono_on hXt hint_G hint_g fun u hu ↦ by
            have hden : 0 < c * u⁻¹ * (Real.log u) ^ γ := mul_pos
              (mul_pos hc (inv_pos.mpr (hX₀_pos.trans_le hu.1)))
              (Real.rpow_pos_of_pos (Real.log_pos (hX₀_gt1.trans_le hu.1)) γ)
            exact ((div_lt_iff₀ hden).mp (hX₀ u hu.1).2).le.trans_eq (by dsimp only [g]; ring)
        have ht1 : 1 < t := hX₀_gt1.trans_le hXt
        linarith [mul_nonneg hC₀_pos.le (Real.rpow_nonneg (Real.log_pos ht1).le (1 + γ))]
    obtain ⟨t, ht⟩ := (tendsto_atTop.mp hK_top (M + 1)).exists
    linarith [hbd t]
  · intro hγ
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp <| (eventually_ge_atTop (Real.exp 2)).and
      (hratio.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    have hX₀_pos : 0 < X₀ := (Real.exp_pos 2).trans_le (hX₀ X₀ le_rfl).1
    have hlX₀_gt1 : 1 < Real.log X₀ := by
      have h2 : 2 ≤ Real.log X₀ := (Real.log_exp 2) ▸ Real.log_le_log (Real.exp_pos 2)
        (hX₀ X₀ le_rfl).1
      linarith
    have h_low : ∀ t ≥ X₀,
        truncIntegralW gW X₀ + (c / 2) * (Real.log (Real.log t) - Real.log (Real.log X₀)) ≤
          truncIntegralW gW t := fun t ht ↦ by
      have hsplit := truncIntegralW_split (gW := gW) hX₀_pos.le ht
      let g : ℝ → ℝ := fun u ↦ (c / 2) * u⁻¹ * (Real.log u)⁻¹
      have hint_g : IntervalIntegrable g volume X₀ t :=
        ((continuousOn_const.mul ((continuousOn_id : ContinuousOn (fun u : ℝ ↦ u) (Icc X₀ t)).inv₀
          fun _ hu ↦ (hX₀_pos.trans_le hu.1).ne')).mul
          ((Real.continuousOn_log.mono fun _ (hu : _ ∈ Icc X₀ t) ↦
            (hX₀_pos.trans_le hu.1).ne').inv₀ fun _ hu ↦
            (zero_lt_one.trans (hlX₀_gt1.trans_le
              (Real.log_le_log hX₀_pos hu.1))).ne')).intervalIntegrable_of_Icc ht
      have hftc : ∫ u in X₀..t, g u =
          (c / 2) * (Real.log (Real.log t) - Real.log (Real.log X₀)) := by
        have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := g)
          (f := fun u : ℝ ↦ (c / 2) * Real.log (Real.log u)) (fun u hu ↦ by
            rw [uIcc_of_le ht] at hu
            have hu0 : 0 < u := hX₀_pos.trans_le hu.1
            have hlu1 : 1 < Real.log u := hlX₀_gt1.trans_le (Real.log_le_log hX₀_pos hu.1)
            exact (((Real.hasDerivAt_log (zero_lt_one.trans hlu1).ne').comp u
              (Real.hasDerivAt_log hu0.ne')).const_mul (c / 2)).congr_deriv (by
                dsimp only [g]; ring)) hint_g
        rw [hsub]; ring
      have hint_G := intervalIntegrable_cdfW_inv (gW := gW) hX₀_pos.le ht
      have hmono_int : ∫ u in X₀..t, g u ≤ ∫ u in X₀..t, cdfW gW u⁻¹ :=
        intervalIntegral.integral_mono_on ht hint_g hint_G fun u hu ↦ by
          have hu0 : 0 < u := hX₀_pos.trans_le hu.1
          have hlu_ge : 1 ≤ Real.log u := (hlX₀_gt1.le).trans (Real.log_le_log hX₀_pos hu.1)
          have hlu_pos : 0 < Real.log u := zero_lt_one.trans_le hlu_ge
          have hden : 0 < c * u⁻¹ * (Real.log u) ^ γ :=
            mul_pos (mul_pos hc (inv_pos.mpr hu0)) (Real.rpow_pos_of_pos hlu_pos γ)
          have hpow_le : (Real.log u) ^ (-1 : ℝ) ≤ (Real.log u) ^ γ :=
            Real.rpow_le_rpow_of_exponent_le hlu_ge hγ
          have h12 : (1 / 2 : ℝ) * (c * u⁻¹ * (Real.log u) ^ γ) ≤ cdfW gW u⁻¹ :=
            ((lt_div_iff₀ hden).mp (hX₀ u hu.1).2).le
          calc g u = (1 / 2 : ℝ) * (c * u⁻¹ * (Real.log u) ^ (-1 : ℝ)) := by
                dsimp only [g]; rw [Real.rpow_neg_one]; ring
            _ ≤ (1 / 2 : ℝ) * (c * u⁻¹ * (Real.log u) ^ γ) := by
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le
                  (mul_nonneg hc.le (inv_pos.mpr hu0).le)) (by norm_num)
            _ ≤ cdfW gW u⁻¹ := h12
      linarith
    have hlim_rhs : Tendsto (fun t ↦ truncIntegralW gW X₀ +
        (c / 2) * (Real.log (Real.log t) - Real.log (Real.log X₀))) atTop atTop :=
      ((tendsto_const_nhds (x := truncIntegralW gW X₀)).add_atTop
        ((((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).atTop_add
          (tendsto_const_nhds (x := -Real.log (Real.log X₀)))).const_mul_atTop
          (half_pos hc)))).congr (fun _ ↦ by dsimp only [Function.comp_apply]; ring)
    exact tendsto_atTop_mono' atTop (eventually_ge_atTop X₀ |>.mono h_low) hlim_rhs

private lemma tendsto_log_rpow_mul_log_log_atTop {p : ℝ} (hp : 0 < p) (δ : ℝ) :
    Tendsto (fun t : ℝ ↦ (Real.log t) ^ p * (Real.log (Real.log t)) ^ δ) atTop atTop := by
  have hy : Tendsto (fun y : ℝ ↦ y ^ p * (Real.log y) ^ δ) atTop atTop := by
    have h_eq : (fun y : ℝ ↦ y ^ p * (Real.log y) ^ δ) =ᶠ[atTop]
        fun y ↦ y ^ (p / 2) * (y ^ (p / 2) * (Real.log y) ^ δ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [← mul_assoc, ← Real.rpow_add hy, add_halves]
    have h_pos_fac : ∀ᶠ y in atTop, 1 ≤ y ^ (p / 2) * (Real.log y) ^ δ := by
      rcases le_or_gt 0 δ with hδ_nn | hδ_neg
      · filter_upwards [eventually_ge_atTop (max 1 (Real.exp 1))] with y hy
        have hy1 : 1 ≤ y := (le_max_left _ _).trans hy
        have hly1 : 1 ≤ Real.log y :=
          (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hy)
        nlinarith [Real.one_le_rpow hy1 (half_pos hp).le, Real.one_le_rpow hly1 hδ_nn]
      · have h_div := (isLittleO_log_rpow_rpow_atTop (-δ) (half_pos hp)).tendsto_div_nhds_zero
        filter_upwards [eventually_gt_atTop (Real.exp 1),
          h_div.eventually (eventually_lt_nhds one_pos)] with y hye hlt
        have hy_pos : 0 < y := (Real.exp_pos 1).trans hye
        have hly_ge1 : 1 ≤ Real.log y :=
          (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1) hye.le
        have hly_pos : 0 < Real.log y := zero_lt_one.trans_le hly_ge1
        have h_inv : (Real.log y) ^ (-δ) ≤ y ^ (p / 2) :=
          ((div_lt_one (Real.rpow_pos_of_pos hy_pos _)).mp hlt).le
        rw [show δ = -(-δ) by ring, Real.rpow_neg hly_pos.le, ← div_eq_mul_inv]
        exact (one_le_div (Real.rpow_pos_of_pos hly_pos (-δ))).mpr h_inv
    have hge : ∀ᶠ y in atTop, y ^ (p / 2) ≤ y ^ p * (Real.log y) ^ δ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), h_eq, h_pos_fac] with y hy heq hfac
      rw [heq]; exact le_mul_of_one_le_right (Real.rpow_nonneg hy.le _) hfac
    exact tendsto_atTop_mono' atTop hge (tendsto_rpow_atTop (half_pos hp))
  exact hy.comp Real.tendsto_log_atTop

private lemma truncIntegralW_asymp_beta_one_gt_neg_one_log_log {gW : ℝ → ℝ}
    {γ δ c : ℝ} (hγ : -1 < γ) (hc : 0 < c)
    (hG : cdfW gW ~[𝓝[>] 0]
      (fun u ↦ c * u * |Real.log u| ^ γ * (Real.log |Real.log u|) ^ δ)) :
    truncIntegralW gW ~[atTop]
      (fun t ↦ (c / (1 + γ)) * (Real.log t) ^ (1 + γ) * (Real.log (Real.log t)) ^ δ) := by
  have h1γ : 0 < 1 + γ := by linarith
  let X₀ : ℝ := Real.exp (Real.exp (2 * (|δ| / (1 + γ)) + 2))
  have hX₀_pos : 0 < X₀ := Real.exp_pos _
  let F : ℝ → ℝ := fun t ↦
    (c / (1 + γ)) * (Real.log t) ^ (1 + γ) * (Real.log (Real.log t)) ^ δ
  let g : ℝ → ℝ := fun u ↦
    (c * u⁻¹ * (Real.log u) ^ γ * (Real.log (Real.log u)) ^ δ) *
      (1 + (δ / (1 + γ)) / Real.log (Real.log u))
  have hlog_ge : ∀ u ≥ X₀, Real.exp (2 * (|δ| / (1 + γ)) + 2) ≤ Real.log u := fun u hu ↦ by
    simpa [X₀] using Real.log_le_log (Real.exp_pos _) hu
  have hll_ge : ∀ u ≥ X₀, 2 * (|δ| / (1 + γ)) + 2 ≤ Real.log (Real.log u) := fun u hu ↦ by
    simpa using Real.log_le_log (Real.exp_pos _) (hlog_ge u hu)
  have hll_pos : ∀ u ≥ X₀, 0 < Real.log (Real.log u) := fun u hu ↦ by
    linarith [hll_ge u hu, div_nonneg (abs_nonneg δ) h1γ.le]
  have hl_gt1 : ∀ u ≥ X₀, 1 < Real.log u := fun u hu ↦
    (Real.one_lt_exp_iff.mpr one_pos).trans
      ((Real.exp_lt_exp.mpr (by linarith [div_nonneg (abs_nonneg δ) h1γ.le] :
        (1 : ℝ) < 2 * (|δ| / (1 + γ)) + 2)).trans_le (hlog_ge u hu))
  have hfac_ge : ∀ u ≥ X₀, (1 / 2 : ℝ) ≤ 1 + (δ / (1 + γ)) / Real.log (Real.log u) := fun u hu ↦ by
    have hllp := hll_pos u hu
    have hbd : |(δ / (1 + γ)) / Real.log (Real.log u)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hllp, abs_div, abs_of_pos h1γ]
      exact (div_le_iff₀ hllp).mpr (by linarith [hll_ge u hu])
    linarith [(abs_le.mp hbd).1]
  have hg_cont : ContinuousOn g (Ici X₀) := by
    have h_u0 : ∀ u ∈ Ici X₀, u ≠ 0 := fun _ hu ↦ (hX₀_pos.trans_le hu).ne'
    have h_l : ContinuousOn Real.log (Ici X₀) := Real.continuousOn_log.mono h_u0
    have h_ll : ContinuousOn (fun u ↦ Real.log (Real.log u)) (Ici X₀) :=
      Real.continuousOn_log.comp h_l fun u hu ↦ (zero_lt_one.trans (hl_gt1 u hu)).ne'
    exact ((((continuousOn_const.mul ((continuousOn_id : ContinuousOn _ (Ici X₀)).inv₀ h_u0)).mul
      (h_l.rpow_const fun u hu ↦ Or.inl (zero_lt_one.trans (hl_gt1 u hu)).ne')).mul
      (h_ll.rpow_const fun u hu ↦ Or.inl (hll_pos u hu).ne')).mul
      (continuousOn_const.add (continuousOn_const.div h_ll fun u hu ↦ (hll_pos u hu).ne')))
  have hg_pos : ∀ u ≥ X₀, 0 < g u := fun u hu ↦
    mul_pos (mul_pos (mul_pos (mul_pos hc (inv_pos.mpr (hX₀_pos.trans_le hu)))
      (Real.rpow_pos_of_pos (zero_lt_one.trans (hl_gt1 u hu)) γ))
      (Real.rpow_pos_of_pos (hll_pos u hu) δ)) (by linarith [hfac_ge u hu])
  have hF_deriv : ∀ u ≥ X₀, HasDerivAt F (g u) u := fun u hu ↦ by
    have hu0 : 0 < u := hX₀_pos.trans_le hu
    have hl_pos : 0 < Real.log u := zero_lt_one.trans (hl_gt1 u hu)
    have hllp := hll_pos u hu
    have h1 := ((Real.hasDerivAt_rpow_const (p := 1 + γ) (Or.inl hl_pos.ne')).comp u
      (Real.hasDerivAt_log hu0.ne')).const_mul (c / (1 + γ))
    have h2 := (Real.hasDerivAt_rpow_const (p := δ) (Or.inl hllp.ne')).comp u
      ((Real.hasDerivAt_log hl_pos.ne').comp u (Real.hasDerivAt_log hu0.ne'))
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [g, Function.comp_apply]
    rw [show 1 + γ - 1 = γ by ring, Real.rpow_sub_one hllp.ne', Real.rpow_add hl_pos,
      Real.rpow_one]
    field_simp [hu0.ne', hl_pos.ne', hllp.ne', h1γ.ne']
  have hF_top : Tendsto F atTop atTop := by
    simpa [F, mul_assoc] using
      (tendsto_log_rpow_mul_log_log_atTop h1γ δ).const_mul_atTop (div_pos hc h1γ)
  have heq : (fun u ↦ cdfW gW u⁻¹) ~[atTop] g := by
    have h1 : Tendsto (fun u : ℝ ↦ 1 + (δ / (1 + γ)) / Real.log (Real.log u)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))
    have hfac : (fun u ↦ c * u⁻¹ * (Real.log u) ^ γ * (Real.log (Real.log u)) ^ δ) ~[atTop] g :=
      (((Asymptotics.IsEquivalent.refl (u := fun u ↦
        c * u⁻¹ * (Real.log u) ^ γ * (Real.log (Real.log u)) ^ δ)).mul
        (Asymptotics.isEquivalent_of_tendsto_one
          (h1.congr fun _ ↦ (div_one _).symm)).symm).congr_left
        (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; rw [mul_one]))
    exact (cdfW_inv_log_log_asymp hG).trans hfac
  exact truncIntegralW_asymp_of_deriv hX₀_pos hg_cont hg_pos hF_deriv hF_top heq

private lemma truncIntegralW_asymp_beta_one_eq_neg_one_log {gW : ℝ → ℝ}
    {δ c : ℝ} (hδ : -1 < δ) (hc : 0 < c)
    (hG : cdfW gW ~[𝓝[>] 0]
      (fun u ↦ c * u * |Real.log u| ^ (-1 : ℝ) * (Real.log |Real.log u|) ^ δ)) :
    truncIntegralW gW ~[atTop]
      (fun t ↦ (c / (1 + δ)) * (Real.log (Real.log t)) ^ (1 + δ)) := by
  have h1δ : 0 < 1 + δ := by linarith
  let X₀ : ℝ := Real.exp 2
  have hX₀_pos : 0 < X₀ := Real.exp_pos 2
  let F : ℝ → ℝ := fun t ↦ (c / (1 + δ)) * (Real.log (Real.log t)) ^ (1 + δ)
  let g : ℝ → ℝ := fun u ↦ c * u⁻¹ * (Real.log u) ^ (-1 : ℝ) * (Real.log (Real.log u)) ^ δ
  have hl_gt1 : ∀ u ≥ X₀, 1 < Real.log u := fun u hu ↦ by
    have h2 : 2 ≤ Real.log u := (Real.log_exp 2) ▸ Real.log_le_log hX₀_pos hu
    linarith
  have hll_pos : ∀ u ≥ X₀, 0 < Real.log (Real.log u) := fun u hu ↦ Real.log_pos (hl_gt1 u hu)
  have hg_cont : ContinuousOn g (Ici X₀) := by
    have h_u0 : ∀ u ∈ Ici X₀, u ≠ 0 := fun _ hu ↦ (hX₀_pos.trans_le hu).ne'
    have h_l : ContinuousOn Real.log (Ici X₀) := Real.continuousOn_log.mono h_u0
    have h_ll : ContinuousOn (fun u ↦ Real.log (Real.log u)) (Ici X₀) :=
      Real.continuousOn_log.comp h_l fun u hu ↦ (zero_lt_one.trans (hl_gt1 u hu)).ne'
    exact ((continuousOn_const.mul ((continuousOn_id : ContinuousOn _ (Ici X₀)).inv₀ h_u0)).mul
      (h_l.rpow_const fun u hu ↦ Or.inl (zero_lt_one.trans (hl_gt1 u hu)).ne')).mul
      (h_ll.rpow_const fun u hu ↦ Or.inl (hll_pos u hu).ne')
  have hg_pos : ∀ u ≥ X₀, 0 < g u := fun u hu ↦
    mul_pos (mul_pos (mul_pos hc (inv_pos.mpr (hX₀_pos.trans_le hu)))
      (Real.rpow_pos_of_pos (zero_lt_one.trans (hl_gt1 u hu)) (-1)))
      (Real.rpow_pos_of_pos (hll_pos u hu) δ)
  have hF_deriv : ∀ u ≥ X₀, HasDerivAt F (g u) u := fun u hu ↦ by
    have hu0 : 0 < u := hX₀_pos.trans_le hu
    have hl_pos : 0 < Real.log u := zero_lt_one.trans (hl_gt1 u hu)
    have hllp := hll_pos u hu
    refine (((Real.hasDerivAt_rpow_const (p := 1 + δ) (Or.inl hllp.ne')).comp u
      ((Real.hasDerivAt_log hl_pos.ne').comp u (Real.hasDerivAt_log hu0.ne'))).const_mul
      (c / (1 + δ))).congr_deriv ?_
    dsimp only [g]
    rw [show 1 + δ - 1 = δ by ring, Real.rpow_neg_one]
    field_simp [hu0.ne', hl_pos.ne', h1δ.ne']
  have hF_top : Tendsto F atTop atTop :=
    ((tendsto_rpow_atTop h1δ).comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).const_mul_atTop (div_pos hc h1δ)
  exact truncIntegralW_asymp_of_deriv hX₀_pos hg_cont hg_pos hF_deriv hF_top
    (cdfW_inv_log_log_asymp hG)

private lemma tendsto_atTop_of_isEquivalent {u v : ℝ → ℝ} (huv : u ~[atTop] v)
    (hv : Tendsto v atTop atTop) : Tendsto u atTop atTop := by
  have hdiv := (Asymptotics.isEquivalent_iff_tendsto_one (hv.eventually_ne_atTop 0)).mp huv
  have hle : ∀ᶠ x in atTop, (1 / 2 : ℝ) * v x ≤ u x := by
    filter_upwards [hv.eventually (eventually_gt_atTop (0 : ℝ)),
      hdiv.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with x hvx hx
    exact (lt_div_iff₀ hvx).mp hx |>.le
  exact tendsto_atTop_mono' atTop hle (hv.const_mul_atTop (by norm_num))

/-- `β = 1` scaling sequence `scaleA gW` and `expInvWENN = ⊤` for
`cdfW gW u ~ c u |log u|^γ (log |log u|)^δ` with `γ > -1`. -/
theorem scaleA_asymp_beta_one_gt_neg_one_log_log {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW)
    {γ δ c : ℝ} (hγ : -1 < γ) (hc : 0 < c)
    (hG : cdfW gW ~[𝓝[>] 0]
      (fun u ↦ c * u * |Real.log u| ^ γ * (Real.log |Real.log u|) ^ δ)) :
    scaleA gW ~[atTop]
      (fun t ↦ (c / (1 + γ)) * t * (Real.log t) ^ (1 + γ) * (Real.log (Real.log t)) ^ δ) ∧
    expInvWENN P W = ⊤ := by
  have h1γ : 0 < 1 + γ := by linarith
  have hB : scaleB gW ~[atTop]
      (fun t ↦ c * t * (Real.log t) ^ γ * (Real.log (Real.log t)) ^ δ) :=
    (scaleB_asymp_of_cdfW_asymp_log_log hbasic one_pos γ δ hc
      (by simpa only [Real.rpow_one] using hG)).trans
      (Filter.EventuallyEq.isEquivalent ((eventually_gt_atTop (1 : ℝ)).mono fun _ _ ↦ by
        simp only [inv_one, Real.rpow_one, Real.one_rpow, mul_one, div_one]))
  have hlogB := log_scaleB_asymp hbasic hc γ δ hB
  have hllB := log_log_scaleB_asymp hlogB
  have hK_eq := truncIntegralW_asymp_beta_one_gt_neg_one_log_log hγ hc hG
  have hK_B := hK_eq.comp_tendsto
    (tendsto_scaleB_atTop (fun _ hw ↦ hbasic.pos_gW hw) hbasic.integrableOn_gW hbasic.integral_gW)
  have hl_pow := isEquivalent_rpow hlogB
    ((eventually_gt_atTop (1 : ℝ)).mono fun _ ht ↦ Real.log_pos ht) (1 + γ)
  have hll_pow := isEquivalent_rpow hllB ((eventually_gt_atTop (Real.exp 1)).mono fun _ ht ↦
    Real.log_pos ((Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) ht)) δ
  have hA : scaleA gW ~[atTop]
      (fun t ↦ (c / (1 + γ)) * t * (Real.log t) ^ (1 + γ) * (Real.log (Real.log t)) ^ δ) := by
    refine (((Asymptotics.IsEquivalent.refl (u := id)).mul
      (hK_B.trans (((Asymptotics.IsEquivalent.refl (u := fun _ ↦ c / (1 + γ))).mul hl_pow).mul
        hll_pow))).congr_left (Eventually.of_forall fun t ↦ (scaleA_def gW t).symm)).trans
      (Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.mul_apply, id_eq]; ring))
  have hF_top : Tendsto (fun t ↦
      (c / (1 + γ)) * (Real.log t) ^ (1 + γ) * (Real.log (Real.log t)) ^ δ) atTop atTop := by
    simpa [mul_assoc] using
      (tendsto_log_rpow_mul_log_log_atTop h1γ δ).const_mul_atTop (div_pos hc h1γ)
  exact ⟨hA, (expInvWENN_eq_top_iff_tendsto_truncIntegralW hbasic.pos_W hbasic.measurable_W
    (weightMeasure_def gW ▸ hbasic.hasLaw_W)).mpr (tendsto_atTop_of_isEquivalent hK_eq hF_top)⟩

/-- `β = 1` scaling sequence `scaleA gW` and `expInvWENN = ⊤` for
`cdfW gW u ~ c u |log u|⁻¹ (log |log u|)^δ` with `δ > -1`. -/
theorem scaleA_asymp_beta_one_eq_neg_one_log {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW)
    {δ c : ℝ} (hδ : -1 < δ) (hc : 0 < c)
    (hG : cdfW gW ~[𝓝[>] 0]
      (fun u ↦ c * u * |Real.log u| ^ (-1 : ℝ) * (Real.log |Real.log u|) ^ δ)) :
    scaleA gW ~[atTop]
      (fun t ↦ (c / (1 + δ)) * t * (Real.log (Real.log t)) ^ (1 + δ)) ∧
    expInvWENN P W = ⊤ := by
  have h1δ : 0 < 1 + δ := by linarith
  have hB : scaleB gW ~[atTop]
      (fun t ↦ c * t * (Real.log t) ^ (-1 : ℝ) * (Real.log (Real.log t)) ^ δ) :=
    (scaleB_asymp_of_cdfW_asymp_log_log hbasic one_pos (-1) δ hc
      (by simpa only [Real.rpow_one] using hG)).trans
      (Filter.EventuallyEq.isEquivalent ((eventually_gt_atTop (1 : ℝ)).mono fun _ _ ↦ by
        simp only [inv_one, Real.rpow_one, Real.one_rpow, mul_one, div_one]))
  have hlogB := log_scaleB_asymp hbasic hc (-1) δ hB
  have hllB := log_log_scaleB_asymp hlogB
  have hK_eq := truncIntegralW_asymp_beta_one_eq_neg_one_log hδ hc hG
  have hK_B := hK_eq.comp_tendsto
    (tendsto_scaleB_atTop (fun _ hw ↦ hbasic.pos_gW hw) hbasic.integrableOn_gW hbasic.integral_gW)
  have hll_pow := isEquivalent_rpow hllB ((eventually_gt_atTop (Real.exp 1)).mono fun _ ht ↦
    Real.log_pos ((Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) ht)) (1 + δ)
  have hA : scaleA gW ~[atTop]
      (fun t ↦ (c / (1 + δ)) * t * (Real.log (Real.log t)) ^ (1 + δ)) := by
    refine (((Asymptotics.IsEquivalent.refl (u := id)).mul
      (hK_B.trans ((Asymptotics.IsEquivalent.refl (u := fun _ ↦ c / (1 + δ))).mul
        hll_pow))).congr_left (Eventually.of_forall fun t ↦ (scaleA_def gW t).symm)).trans
      (Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.mul_apply, id_eq]; ring))
  have hF_top : Tendsto (fun t ↦ (c / (1 + δ)) * (Real.log (Real.log t)) ^ (1 + δ))
      atTop atTop :=
    ((tendsto_rpow_atTop h1δ).comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).const_mul_atTop (div_pos hc h1δ)
  exact ⟨hA, (expInvWENN_eq_top_iff_tendsto_truncIntegralW hbasic.pos_W hbasic.measurable_W
    (weightMeasure_def gW ▸ hbasic.hasLaw_W)).mpr (tendsto_atTop_of_isEquivalent hK_eq hF_top)⟩

/-- Section 5, Example 2 (`sts-review.tex:482-485`): `truncIntegralW gW t ~ c * log (log t)`
when `cdfW gW u ~ c * u * |log u|⁻¹` as `u → 0⁺`. -/
theorem example2_truncIntegralW_asymp {gW : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hG : cdfW gW ~[𝓝[>] 0] (fun u ↦ c * u * |Real.log u| ^ (-1 : ℝ))) :
    truncIntegralW gW ~[atTop] (fun t ↦ c * Real.log (Real.log t)) := by
  have h0 := truncIntegralW_asymp_beta_one_eq_neg_one_log (δ := 0) (by norm_num) hc
    (by simpa only [Real.rpow_zero, mul_one] using hG)
  simpa only [add_zero, div_one, Real.rpow_one] using h0

/-- Section 5, Example 2 (`sts-review.tex:486`): `scaleB gW t ~ c * t * (log t)⁻¹`. -/
theorem example2_scaleB_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW) {c : ℝ} (hc : 0 < c)
    (hG : cdfW gW ~[𝓝[>] 0] (fun u ↦ c * u * |Real.log u| ^ (-1 : ℝ))) :
    scaleB gW ~[atTop] (fun t ↦ c * t * (Real.log t)⁻¹) :=
  (scaleB_asymp_of_cdfW_asymp hbasic one_pos (-1) hc
    (by simpa only [Real.rpow_one] using hG)).trans
    (Filter.EventuallyEq.isEquivalent ((eventually_gt_atTop (1 : ℝ)).mono fun _ _ ↦ by
      simp only [inv_one, Real.rpow_one, neg_neg, div_one, Real.rpow_neg_one, mul_one]))

/-- Section 5, Example 2 (`sts-review.tex:486-489`): `scaleA gW t ~ c * t * log (log t)`. -/
theorem example2_scaleA_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW) {c : ℝ} (hc : 0 < c)
    (hG : cdfW gW ~[𝓝[>] 0] (fun u ↦ c * u * |Real.log u| ^ (-1 : ℝ))) :
    scaleA gW ~[atTop] (fun t ↦ c * t * Real.log (Real.log t)) := by
  have h0 := (scaleA_asymp_beta_one_eq_neg_one_log hbasic (δ := 0) (by norm_num) hc
    (by simpa only [Real.rpow_zero, mul_one] using hG)).1
  simpa only [add_zero, div_one, Real.rpow_one] using h0

/-- Section 5, Example 2 (`sts-review.tex:490-493`):
`√(scaleA gW t) ~ √c * √(t * log (log t))`. -/
theorem example2_sqrt_scaleA_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW) {c : ℝ} (hc : 0 < c)
    (hG : cdfW gW ~[𝓝[>] 0] (fun u ↦ c * u * |Real.log u| ^ (-1 : ℝ))) :
    (fun t ↦ √(scaleA gW t)) ~[atTop] (fun t ↦ √c * √(t * Real.log (Real.log t))) := by
  have hsqrt := isEquivalent_sqrt (example2_scaleA_asymp hbasic hc hG)
    ((eventually_gt_atTop (Real.exp 1)).mono fun t ht ↦ mul_pos
      (mul_pos hc (zero_lt_one.trans ((Real.one_lt_exp_iff.mpr one_pos).trans ht)))
      (Real.log_pos ((Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) ht)))
  exact hsqrt.trans (Filter.EventuallyEq.isEquivalent
    (Eventually.of_forall fun t ↦ by dsimp only; rw [mul_assoc, Real.sqrt_mul hc.le]))

/-- Section 5, Repaired Example 3 (`sts-review.tex:496-499`, `γ > -1`):
`truncIntegralW gW t ~ (c / (1 + γ)) * (log t) ^ (1 + γ)`. -/
theorem example3_truncIntegralW_asymp {gW : ℝ → ℝ} {γ : ℝ} (hγ : -1 < γ) {c : ℝ} (hc : 0 < c)
    (hG : cdfW gW ~[𝓝[>] 0] (fun u ↦ c * u * |Real.log u| ^ γ)) :
    truncIntegralW gW ~[atTop] (fun t ↦ (c / (1 + γ)) * (Real.log t) ^ (1 + γ)) := by
  have h0 := truncIntegralW_asymp_beta_one_gt_neg_one_log_log (δ := 0) hγ hc
    (by simpa only [Real.rpow_zero, mul_one] using hG)
  simpa only [Real.rpow_zero, mul_one] using h0

/-- Section 5, Repaired Example 3 (`sts-review.tex:500`, `γ > -1`):
`scaleB gW t ~ c * t * (log t) ^ γ`. -/
theorem example3_scaleB_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW) (γ : ℝ) {c : ℝ} (hc : 0 < c)
    (hG : cdfW gW ~[𝓝[>] 0] (fun u ↦ c * u * |Real.log u| ^ γ)) :
    scaleB gW ~[atTop] (fun t ↦ c * t * (Real.log t) ^ γ) :=
  (scaleB_asymp_of_cdfW_asymp hbasic one_pos γ hc (by simpa only [Real.rpow_one] using hG)).trans
    (Filter.EventuallyEq.isEquivalent ((eventually_gt_atTop (1 : ℝ)).mono fun _ _ ↦ by
      simp only [inv_one, Real.rpow_one, Real.one_rpow, mul_one, div_one]))

/-- Section 5, Repaired Example 3 (`sts-review.tex:500-503`, `γ > -1`):
`scaleA gW t ~ (c / (1 + γ)) * t * (log t) ^ (1 + γ)`. -/
theorem example3_scaleA_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW) {γ : ℝ} (hγ : -1 < γ) {c : ℝ} (hc : 0 < c)
    (hG : cdfW gW ~[𝓝[>] 0] (fun u ↦ c * u * |Real.log u| ^ γ)) :
    scaleA gW ~[atTop] (fun t ↦ (c / (1 + γ)) * t * (Real.log t) ^ (1 + γ)) := by
  have h0 := (scaleA_asymp_beta_one_gt_neg_one_log_log hbasic (δ := 0) hγ hc
    (by simpa only [Real.rpow_zero, mul_one] using hG)).1
  simpa only [Real.rpow_zero, mul_one] using h0

/-- Section 5, Repaired Example 3 (`sts-review.tex:504-508`, `γ > -1`):
`√(scaleA gW t) ~ √(c / (1 + γ)) * t ^ (1 / 2) * (log t) ^ ((1 + γ) / 2)`. -/
theorem example3_sqrt_scaleA_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW) {γ : ℝ} (hγ : -1 < γ) {c : ℝ} (hc : 0 < c)
    (hG : cdfW gW ~[𝓝[>] 0] (fun u ↦ c * u * |Real.log u| ^ γ)) :
    (fun t ↦ √(scaleA gW t)) ~[atTop]
      (fun t ↦ √(c / (1 + γ)) * t ^ (1 / 2 : ℝ) * (Real.log t) ^ ((1 + γ) / 2)) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hsqrt := isEquivalent_sqrt (example3_scaleA_asymp hbasic hγ hc hG)
    ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ mul_pos
      (mul_pos (div_pos hc h1γ) (zero_lt_one.trans ht))
      (Real.rpow_pos_of_pos (Real.log_pos ht) (1 + γ)))
  refine hsqrt.trans (Filter.EventuallyEq.isEquivalent ((eventually_gt_atTop (1 : ℝ)).mono
    fun t ht ↦ by
      dsimp only; rw [Real.sqrt_mul (mul_nonneg (div_pos hc h1γ).le (zero_lt_one.trans ht).le),
        Real.sqrt_mul (div_pos hc h1γ).le, Real.sqrt_eq_rpow t,
        Real.sqrt_eq_rpow ((Real.log t) ^ (1 + γ)), ← Real.rpow_mul (Real.log_pos ht).le,
        show (1 + γ) * (1 / 2) = (1 + γ) / 2 by ring]))

end Papers.arxiv_2605_00198
