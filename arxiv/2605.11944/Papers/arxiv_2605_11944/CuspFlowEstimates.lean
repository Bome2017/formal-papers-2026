module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Debouchage, Xiaozhen Wang, Zhenjie
   Ren, Francois Buet-Golfouse, "Generative Transfer for Entropic Optimal Transport with Unknown
   Costs", arXiv:2605.11944, https://arxiv.org/abs/2605.11944. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.11944/README.md.
-/

public import Papers.arxiv_2605_11944.CuspVelocitySetup
public import Papers.arxiv_2605_11944.VariationalEnergy

import PaperLib.Analysis.ODE.NagumoViability
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Cusp Flow Reduction and Axis Log-Density Estimates

This module reduces the characteristic flow `flowU` of `cuspVelocityFields d hd` along the first
coordinate axis near `cuspShift • e₀` to a one-dimensional nonautonomous scalar ODE, derives exact
constancy and `s^{3/2}` upper bounds for `logμDensity`, evaluates `forcingZeta` and
`canonicalRateA` along the axis, and exports the quantitative estimates used in
`Counterexamples.lean`.

## Main declarations

- `Papers.«arxiv-2605.11944».cuspShift`, `Papers.«arxiv-2605.11944».cuspAxisDeriv`,
  `Papers.«arxiv-2605.11944».hasDerivAt_logμDensity_cusp_axis`,
  `Papers.«arxiv-2605.11944».cuspAxisDeriv_half_eq_zero`,
  `Papers.«arxiv-2605.11944».logμDensity_cusp_axis_eq_const_of_nonpos`,
  `Papers.«arxiv-2605.11944».logμDensity_cusp_axis_le_of_pos`,
  `Papers.«arxiv-2605.11944».forcingZeta_cusp_axis_eq`,
  `Papers.«arxiv-2605.11944».cusp_axis_mem_carrier`,
  `Papers.«arxiv-2605.11944».continuous_forcingZeta_cusp`,
  `Papers.«arxiv-2605.11944».canonicalRateA_cusp_eq_forcingZeta`.

## Source correspondence

- `main.tex`: Appendix C (`\label{lem:density_bounds}`,
  `\label{lem:score_time_lip}`) and Appendix F.2 (`\label{lem:forcing_regularity}`,
  `\label{prop:ab_stability}`).

## Formalization notes

- Quantitative support for the `C²` cusp counterexamples in `Counterexamples.lean` (see
  `Papers/arxiv-2605.11944/README.md`).
-/

public section
noncomputable section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_11944

private abbrev eVec0 {d : ℕ} (hd : 0 < d) : Euclid d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)

private lemma norm_eVec0 {d : ℕ} (hd : 0 < d) : ‖eVec0 hd‖ = 1 := by
  simp [eVec0, EuclideanSpace.single, PiLp.norm_single]

private lemma inner_eVec0_self {d : ℕ} (hd : 0 < d) : ⟪eVec0 hd, eVec0 hd⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eVec0 hd, one_pow]

private def clampQuarter (s : ℝ) : ℝ := max (-(1 / 4)) (min (1 / 4) s)

private lemma clampQuarter_mem (s : ℝ) : clampQuarter s ∈ Icc (-(1 / 4) : ℝ) (1 / 4) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampQuarter_eq_self {s : ℝ} (hs : |s| ≤ 1 / 4) : clampQuarter s = s := by
  have habs := abs_le.mp hs
  dsimp only [clampQuarter]
  rw [min_eq_right habs.2, max_eq_right habs.1]

private lemma abs_clampQuarter_sub_le (a b : ℝ) :
    |clampQuarter a - clampQuarter b| ≤ |a - b| := by
  have hmin : |min (1 / 4 : ℝ) a - min (1 / 4) b| ≤ |a - b| := by
    rcases le_total (1 / 4 : ℝ) a with ha | ha <;> rcases le_total (1 / 4 : ℝ) b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith)]
      exact (by linarith : 1 / 4 - b ≤ a - b).trans (le_abs_self _)
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), neg_sub]
      exact (by linarith : 1 / 4 - a ≤ -(a - b)).trans (neg_le_abs _)
    · rw [min_eq_right ha, min_eq_right hb]
  set u := min (1 / 4 : ℝ) a; set v := min (1 / 4 : ℝ) b
  have hmax : |max (-(1 / 4) : ℝ) u - max (-(1 / 4)) v| ≤ |u - v| := by
    rcases le_total (-(1 / 4) : ℝ) u with hu | hu <;>
      rcases le_total (-(1 / 4) : ℝ) v with hv | hv
    · rw [max_eq_right hu, max_eq_right hv]
    · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (by linarith)]
      exact (by linarith : u - -(1 / 4) ≤ u - v).trans (le_abs_self _)
    · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (by linarith), neg_sub]
      exact (by linarith : v - -(1 / 4) ≤ -(u - v)).trans (neg_le_abs _)
    · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
  exact hmax.trans hmin

private lemma cuspProfile_lip_on_quarter {x y : ℝ}
    (hx : x ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) (hy : y ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) :
    |cuspProfile x - cuspProfile y| ≤ |x - y| := by
  have h := (convex_Icc (-(1 / 4) : ℝ) (1 / 4)).norm_image_sub_le_of_norm_deriv_le (C := 1)
    (fun z _ ↦ (hasDerivAt_cuspProfile z).differentiableAt)
    (fun z hz ↦ by
      rw [(hasDerivAt_cuspProfile z).deriv, Real.norm_eq_abs, abs_of_nonneg (cuspDeriv1_nonneg z)]
      exact (cuspDeriv1_le_of_le_quarter hz.2).trans (by norm_num)) hy hx
  simpa only [Real.norm_eq_abs, one_mul] using h

private def cuspScalarRhs (τ s : ℝ) : ℝ :=
  switchPhi1 τ * cuspProfile (clampQuarter s) + switchPhi2 τ

private lemma continuous_cuspScalarRhs : Continuous (uncurry cuspScalarRhs) := by
  have hc : Continuous (fun s : ℝ ↦ clampQuarter s) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact ((contDiff_switchPhi1.continuous.comp continuous_fst).mul
    (contDiff_cuspProfile.continuous.comp (hc.comp continuous_snd))).add
    (contDiff_switchPhi2.continuous.comp continuous_fst)

private lemma cuspScalarRhs_lip (τ a b : ℝ) :
    ‖cuspScalarRhs τ a - cuspScalarRhs τ b‖ ≤ 1 * ‖a - b‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
  have hsub : cuspScalarRhs τ a - cuspScalarRhs τ b =
      switchPhi1 τ * (cuspProfile (clampQuarter a) - cuspProfile (clampQuarter b)) := by
    dsimp only [cuspScalarRhs]; ring
  rw [hsub, abs_mul, abs_of_nonneg (switchPhi1_nonneg τ)]
  exact (mul_le_mul (switchPhi1_le_one τ)
    ((cuspProfile_lip_on_quarter (clampQuarter_mem a) (clampQuarter_mem b)).trans
      (abs_clampQuarter_sub_le a b))
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private def cuspScalarFlow (t₀ s₀ τ : ℝ) : ℝ :=
  ODE.nonautFlow cuspScalarRhs 0 1 t₀ s₀ τ

private lemma cuspScalarFlow_init {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (s₀ : ℝ) :
    cuspScalarFlow t₀ s₀ t₀ = s₀ :=
  ODE.nonautFlow_init cuspScalarRhs ht₀ s₀

private lemma continuousOn_cuspScalarFlow {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (s₀ : ℝ) :
    ContinuousOn (cuspScalarFlow t₀ s₀) (Icc (0 : ℝ) 1) :=
  ODE.continuousOn_nonautFlow ht₀ continuous_cuspScalarRhs.continuousOn
    (fun r _ a b ↦ cuspScalarRhs_lip r a b) s₀

private lemma hasDerivAt_cuspScalarFlow {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (s₀ : ℝ)
    {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (cuspScalarFlow t₀ s₀) (cuspScalarRhs τ (cuspScalarFlow t₀ s₀ τ)) τ :=
  ODE.hasDerivAt_nonautFlow ht₀ continuous_cuspScalarRhs.continuousOn
    (fun r _ a b ↦ cuspScalarRhs_lip r a b) s₀ hτ

private lemma cuspScalarFlow_comp {t₀ s τ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) (s₀ : ℝ) :
    cuspScalarFlow s (cuspScalarFlow t₀ s₀ s) τ = cuspScalarFlow t₀ s₀ τ :=
  ODE.nonautFlow_comp ht₀ hs hτ continuous_cuspScalarRhs.continuousOn
    (fun r _ a b ↦ cuspScalarRhs_lip r a b) s₀

private lemma cuspScalarFlow_const_of_nonpos {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (ht₀_le : t₀ ≤ 5 / 12) {s₀ : ℝ} (hs0 : -(1 / 4) ≤ s₀) (hs1 : s₀ ≤ 0)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ_le : τ ≤ 5 / 12) :
    cuspScalarFlow t₀ s₀ τ = s₀ := by
  have hsub : Icc (min t₀ τ) (max t₀ τ) ⊆ Icc (0 : ℝ) 1 := fun r hr ↦
    ⟨(le_min ht₀.1 hτ.1).trans hr.1, hr.2.trans (max_le ht₀.2 hτ.2)⟩
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun r ↦ s₀ - cuspScalarFlow t₀ s₀ r)
    (f' := fun r ↦ 0 - cuspScalarRhs r (cuspScalarFlow t₀ s₀ r))
    (a := min t₀ τ) (b := max t₀ τ) (t₀ := t₀) (δ := 0) (K := 1) (ε := 0)
    ⟨min_le_left _ _, le_max_left _ _⟩
    (continuousOn_const.sub ((continuousOn_cuspScalarFlow ht₀ s₀).mono hsub))
    (fun r hr ↦ (hasDerivAt_const r s₀).sub (hasDerivAt_cuspScalarFlow ht₀ s₀
      ⟨lt_of_le_of_lt (le_min ht₀.1 hτ.1) hr.1, lt_of_lt_of_le hr.2 (max_le ht₀.2 hτ.2)⟩))
    (by simp [cuspScalarFlow_init ht₀ s₀])
    (fun r hr ↦ by
      have hr5 : r ≤ 5 / 12 := hr.2.le.trans (max_le ht₀_le hτ_le)
      have hclamp : clampQuarter s₀ = s₀ :=
        clampQuarter_eq_self (abs_le.mpr ⟨hs0, hs1.trans (by norm_num)⟩)
      have hrhs0 : cuspScalarRhs r s₀ = 0 := by
        dsimp only [cuspScalarRhs]
        rw [hclamp, switchPhi2_eq_zero hr5, cuspProfile_eq_zero_of_nonpos hs1, mul_zero, add_zero]
      rw [add_zero, ← hrhs0]
      exact cuspScalarRhs_lip r s₀ (cuspScalarFlow t₀ s₀ r))
    τ ⟨min_le_right _ _, le_max_right _ _⟩
  rw [gronwallBound_ε0_δ0] at hgr
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hgr)).symm

private lemma integral_switchPhi2_le {a b : ℝ} (hab : a ≤ b) :
    ∫ r in a..b, switchPhi2 r ≤ b - a := by
  have hle := intervalIntegral.integral_mono_on hab
    (contDiff_switchPhi2.continuous.intervalIntegrable a b)
    (intervalIntegrable_const (μ := volume)) fun r _ ↦ switchPhi2_le_one r
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
  exact hle

private lemma cuspScalarFlow_on_third_half {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (1 / 3 : ℝ) (1 / 2))
    (s₀ : ℝ) {τ : ℝ} (hτ : τ ∈ Icc (1 / 3 : ℝ) (1 / 2)) :
    cuspScalarFlow t₀ s₀ τ = s₀ + ∫ r in t₀..τ, switchPhi2 r := by
  have ht₀' : t₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hsub : uIcc t₀ τ ⊆ Icc (1 / 3 : ℝ) (1 / 2) := uIcc_subset_Icc ht₀ hτ
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := cuspScalarFlow t₀ s₀) (f' := switchPhi2)
    (fun r hr ↦ by
      have hr' := hsub hr
      refine (hasDerivAt_cuspScalarFlow ht₀' s₀
        ⟨by linarith [hr'.1], by linarith [hr'.2]⟩).congr_deriv ?_
      dsimp only [cuspScalarRhs]
      rw [switchPhi1_eq_zero hr'.1, zero_mul, zero_add])
    (contDiff_switchPhi2.continuous.intervalIntegrable t₀ τ)
  rw [cuspScalarFlow_init ht₀' s₀] at heval
  linarith

/-- Total axial displacement `∫_{1/3}^{1/2} switchPhi2 r dr` along the cusp flow. -/
def cuspShift : ℝ := ∫ r in (1 / 3 : ℝ)..(1 / 2), switchPhi2 r

/-- Nonnegativity of `cuspShift`. -/
theorem cuspShift_nonneg : 0 ≤ cuspShift :=
  intervalIntegral.integral_nonneg (by norm_num) fun r _ ↦ switchPhi2_nonneg r

/-- Upper bound `cuspShift ≤ 1 / 6`. -/
theorem cuspShift_le : cuspShift ≤ 1 / 6 :=
  (integral_switchPhi2_le (by norm_num)).trans_eq (by norm_num)

private lemma cuspScalarFlow_at_third {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (1 / 3 : ℝ) (1 / 2)) (s : ℝ) :
    cuspScalarFlow t₀ (cuspShift + s) (1 / 3) = s + ∫ r in t₀..(1 / 2), switchPhi2 r := by
  rw [cuspScalarFlow_on_third_half ht₀ (cuspShift + s) ⟨le_rfl, by norm_num⟩,
    intervalIntegral.integral_symm (1 / 3) t₀]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (contDiff_switchPhi2.continuous.intervalIntegrable (μ := volume) (1 / 3) t₀)
    (contDiff_switchPhi2.continuous.intervalIntegrable (μ := volume) t₀ (1 / 2))
  have hsh : cuspShift = ∫ r in (1 / 3 : ℝ)..(1 / 2), switchPhi2 r := rfl
  linarith

private lemma abs_cuspScalarFlow_lt_quarter {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (23 / 48 : ℝ) (1 / 2))
    {s : ℝ} (hs : s ∈ Icc (-(1 / 64) : ℝ) (1 / 64)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (1 / 2)) :
    |cuspScalarFlow t₀ (cuspShift + s) τ| < 1 / 4 := by
  have ht₀_3 : t₀ ∈ Icc (1 / 3 : ℝ) (1 / 2) := ⟨by linarith [ht₀.1], ht₀.2⟩
  have ht₀_01 : t₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hrem_nn : 0 ≤ ∫ r in t₀..(1 / 2), switchPhi2 r :=
    intervalIntegral.integral_nonneg ht₀.2 fun r _ ↦ switchPhi2_nonneg r
  have hrem_le : ∫ r in t₀..(1 / 2), switchPhi2 r ≤ 1 / 48 :=
    (integral_switchPhi2_le ht₀.2).trans (by linarith [ht₀.1])
  have hsh_nn := cuspShift_nonneg
  have hsh_le := cuspShift_le
  rcases le_total τ (1 / 3 : ℝ) with hle3 | hge3
  · have hτ3 : τ ∈ Icc (0 : ℝ) (1 / 3) := ⟨hτ.1, hle3⟩
    have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, by linarith [hτ.2]⟩
    have h3_01 : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [← cuspScalarFlow_comp ht₀_01 h3_01 hτ01 (cuspShift + s),
      cuspScalarFlow_at_third ht₀_3 s]
    set s₁ := s + ∫ r in t₀..(1 / 2), switchPhi2 r
    have heq_int : cuspScalarFlow (1 / 3) s₁ τ =
        s₁ + ∫ r in (1 / 3)..τ, cuspScalarRhs r (cuspScalarFlow (1 / 3) s₁ r) :=
      ODE.nonautFlow_eq_integral h3_01 continuous_cuspScalarRhs.continuousOn
        (fun r _ a b ↦ cuspScalarRhs_lip r a b) s₁ hτ01
    have hdiff : |cuspScalarFlow (1 / 3) s₁ τ - s₁| ≤ 1 / 48 := by
      rw [heq_int, add_sub_cancel_left, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / 16) fun r hr ↦ ?_).trans
        (by rw [abs_of_nonpos (by linarith [hle3])]; linarith [hτ.1])
      have hr' : r ∈ Icc (0 : ℝ) (1 / 3) := (uIcc_subset_Icc ⟨by norm_num, le_rfl⟩ hτ3)
        (uIoc_subset_uIcc hr)
      rw [Real.norm_eq_abs]
      dsimp only [cuspScalarRhs]
      rw [switchPhi2_eq_zero (by linarith [hr'.2]), add_zero, abs_mul,
        abs_of_nonneg (switchPhi1_nonneg r), abs_of_nonneg (cuspProfile_nonneg _)]
      exact (mul_le_mul (switchPhi1_le_one r)
        (cuspProfile_le_of_le_quarter (clampQuarter_mem _).2)
        (cuspProfile_nonneg _) zero_le_one).trans_eq (one_mul _)
    have habs_diff := abs_le.mp hdiff
    exact abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · have hτ3 : τ ∈ Icc (1 / 3 : ℝ) (1 / 2) := ⟨hge3, hτ.2⟩
    rw [cuspScalarFlow_on_third_half ht₀_3 (cuspShift + s) hτ3]
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      (contDiff_switchPhi2.continuous.intervalIntegrable (μ := volume) (1 / 3) t₀)
      (contDiff_switchPhi2.continuous.intervalIntegrable (μ := volume) t₀ (1 / 2))
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      (contDiff_switchPhi2.continuous.intervalIntegrable (μ := volume) (1 / 3) t₀)
      (contDiff_switchPhi2.continuous.intervalIntegrable (μ := volume) t₀ τ)
    have h3τ_nn : 0 ≤ ∫ r in (1 / 3)..τ, switchPhi2 r :=
      intervalIntegral.integral_nonneg hge3 fun r _ ↦ switchPhi2_nonneg r
    have h3τ_le : ∫ r in (1 / 3)..τ, switchPhi2 r ≤ 1 / 6 :=
      (integral_switchPhi2_le hge3).trans (by linarith [hτ.2])
    have hsh : cuspShift = ∫ r in (1 / 3 : ℝ)..(1 / 2), switchPhi2 r := rfl
    exact abs_lt.mpr ⟨by linarith [hadj1, hadj2, hsh, hs.1, h3τ_nn, hrem_nn],
      by linarith [hadj1, hadj2, hsh, hs.2, h3τ_le, hrem_le]⟩

private lemma flowU_cusp_axis {d : ℕ} (hd : 0 < d) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (23 / 48 : ℝ) (1 / 2))
    {s : ℝ} (hs : s ∈ Icc (-(1 / 64) : ℝ) (1 / 64)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (1 / 2)) :
    flowU (cuspVelocityFields d hd) t₀ τ ((cuspShift + s) • eVec0 hd) =
      (cuspScalarFlow t₀ (cuspShift + s) τ) • eVec0 hd := by
  set u := cuspVelocityFields d hd
  set x₀ := (cuspShift + s) • eVec0 hd
  have ht₀_half : t₀ ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht₀.1], ht₀.2⟩
  have ht₀_01 : t₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  obtain ⟨K, _, hbound⟩ := u.global_spatial_bound
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun r ↦ flowU u t₀ r x₀ - (cuspScalarFlow t₀ (cuspShift + s) r) • eVec0 hd)
    (f' := fun r ↦ u.u r (flowU u t₀ r x₀) -
      (cuspScalarRhs r (cuspScalarFlow t₀ (cuspShift + s) r)) • eVec0 hd)
    (a := 0) (b := 1 / 2) (t₀ := t₀) (δ := 0) (K := K) (ε := 0) ht₀_half
    (((ODE.continuousOn_nonautFlow ht₀_01 u.u_cont.continuousOn
      (fun r hr x y ↦ ((hbound r hr).1 x y).1) x₀).mono (t := Icc (0 : ℝ) (1 / 2))
      (fun r hr ↦ ⟨hr.1, by linarith [hr.2]⟩)).sub
      (((continuousOn_cuspScalarFlow ht₀_01 (cuspShift + s)).mono (t := Icc (0 : ℝ) (1 / 2))
        (fun r hr ↦ ⟨hr.1, by linarith [hr.2]⟩)).smul continuousOn_const))
    (fun r hr ↦ by
      have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, by linarith [hr.2]⟩
      have hd1 : HasDerivAt (fun τ ↦ flowU u t₀ τ x₀) (u.u r (flowU u t₀ r x₀)) r :=
        (hasDerivWithinAt_flowU u ht₀_01 (Ioo_subset_Icc_self hr01) x₀).hasDerivAt
          (Icc_mem_nhds hr01.1 hr01.2)
      have hd2 := (hasDerivAt_cuspScalarFlow ht₀_01 (cuspShift + s) hr01).smul_const (eVec0 hd)
      exact hd1.sub hd2)
    (by simp [flowU_self u ht₀_01 x₀, cuspScalarFlow_init ht₀_01 (cuspShift + s), x₀])
    (fun r hr ↦ by
      have hr_half : r ∈ Icc (0 : ℝ) (1 / 2) := Ioo_subset_Icc_self hr
      have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨hr_half.1, by linarith [hr_half.2]⟩
      set σ := cuspScalarFlow t₀ (cuspShift + s) r
      have hσ_lt := abs_cuspScalarFlow_lt_quarter ht₀ hs hr_half
      have hnorm_lt : ‖σ • eVec0 hd‖ < 1 / 4 := by
        rw [norm_smul, Real.norm_eq_abs, norm_eVec0 hd, mul_one]; exact hσ_lt
      have hinner : ⟪σ • eVec0 hd, eVec0 hd⟫_ℝ = σ := by
        rw [inner_smul_left, RCLike.conj_to_real, inner_eVec0_self hd, mul_one]
      have hu_eq : u.u r (σ • eVec0 hd) = (cuspScalarRhs r σ) • eVec0 hd := by
        dsimp only [u, cuspScalarRhs]
        rw [cuspVelocityFields_u_of_norm_lt_quarter hd r hnorm_lt, hinner,
          clampQuarter_eq_self hσ_lt.le]
      rw [add_zero, ← hu_eq]
      exact ((hbound r hr01).1 (flowU u t₀ r x₀) (σ • eVec0 hd)).1)
    τ hτ
  rw [gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

private lemma logμDensity_cusp_axis {d : ℕ} (hd : 0 < d)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (23 / 48 : ℝ) (1 / 2))
    {s : ℝ} (hs : s ∈ Icc (-(1 / 64) : ℝ) (1 / 64)) :
    logμDensity (cuspTransferAssumptions d hd) t₀ ((cuspShift + s) • eVec0 hd) =
      Real.log (((closedUnitBall d).vol.real Set.univ)⁻¹) -
        ∫ τ in (0 : ℝ)..(1 / 3),
          switchPhi1 τ * cuspDeriv1 (cuspScalarFlow t₀ (cuspShift + s) τ) := by
  set x₀ := (cuspShift + s) • eVec0 hd
  have ht₀_01 : t₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hμ0 : (cuspTransferAssumptions d hd).ref.μ0Density
      (flowU (cuspTransferAssumptions d hd).vel t₀ 0 x₀) =
      ((closedUnitBall d).vol.real Set.univ)⁻¹ := by
    rw [cuspTransferAssumptions_ref, cuspReferenceCoupling_mu0]
  rw [logμDensity_def, hμ0]
  congr 1
  set g : ℝ → ℝ := fun τ ↦
    divergence ((cuspTransferAssumptions d hd).vel.u (projIcc (0 : ℝ) 1 zero_le_one τ))
      (flowU (cuspTransferAssumptions d hd).vel t₀ τ x₀)
  have hdiv_half : ∀ τ ∈ Icc (0 : ℝ) (1 / 2),
      g τ = switchPhi1 τ * cuspDeriv1 (cuspScalarFlow t₀ (cuspShift + s) τ) := fun τ hτ ↦ by
    have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, by linarith [hτ.2]⟩
    have hdiv_eq : g τ = divergence ((cuspVelocityFields d hd).u τ)
        (flowU (cuspVelocityFields d hd) t₀ τ ((cuspShift + s) • eVec0 hd)) := by
      dsimp only [g]; rw [projIcc_of_mem zero_le_one hτ01]; rfl
    rw [hdiv_eq, flowU_cusp_axis hd ht₀ hs hτ]
    have hnorm : ‖(cuspScalarFlow t₀ (cuspShift + s) τ) • eVec0 hd‖ < 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, norm_eVec0 hd, mul_one]
      exact abs_cuspScalarFlow_lt_quarter ht₀ hs hτ
    rw [divergence_cusp_u_of_norm_lt_quarter hd τ hnorm, inner_smul_left,
      RCLike.conj_to_real, inner_eVec0_self hd, mul_one]
  have hg1 : EqOn g (fun τ ↦ switchPhi1 τ * cuspDeriv1 (cuspScalarFlow t₀ (cuspShift + s) τ))
      (uIcc 0 (1 / 3)) := fun τ hτ ↦ by
    rw [uIcc_of_le (by norm_num)] at hτ
    exact hdiv_half τ ⟨hτ.1, by linarith [hτ.2]⟩
  have hg2 : EqOn g (fun _ ↦ 0) (uIcc (1 / 3) t₀) := fun τ hτ ↦ by
    rw [uIcc_of_le (by linarith [ht₀.1])] at hτ
    rw [hdiv_half τ ⟨by linarith [hτ.1], hτ.2.trans ht₀.2⟩, switchPhi1_eq_zero hτ.1, zero_mul]
  have hc1 : ContinuousOn
      (fun τ ↦ switchPhi1 τ * cuspDeriv1 (cuspScalarFlow t₀ (cuspShift + s) τ))
      (uIcc 0 (1 / 3)) := by
    rw [uIcc_of_le (by norm_num)]
    exact contDiff_switchPhi1.continuous.continuousOn.mul
      (continuous_cuspDeriv1.comp_continuousOn
        ((continuousOn_cuspScalarFlow ht₀_01 (cuspShift + s)).mono
          (fun r hr ↦ ⟨hr.1, by linarith [hr.2]⟩)))
  have hint1 : IntervalIntegrable g volume 0 (1 / 3) :=
    (intervalIntegrable_congr (hg1.mono Set.uIoc_subset_uIcc)).mpr hc1.intervalIntegrable
  have hint2 : IntervalIntegrable g volume (1 / 3) t₀ :=
    (intervalIntegrable_congr (hg2.mono Set.uIoc_subset_uIcc)).mpr
      (intervalIntegrable_const (μ := volume))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_congr hg1, intervalIntegral.integral_congr hg2,
    intervalIntegral.integral_zero, add_zero]

/-- Constancy of `logμDensity` along the cusp axis for `s + ∫_{t₀}^{1/2} switchPhi2 ≤ 0`. -/
theorem logμDensity_cusp_axis_eq_const_of_nonpos {d : ℕ} (hd : 0 < d)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (23 / 48 : ℝ) (1 / 2))
    {s : ℝ} (hs : s ∈ Icc (-(1 / 64) : ℝ) (1 / 64))
    (hs1 : s + ∫ r in t₀..(1 / 2), switchPhi2 r ≤ 0) :
    logμDensity (cuspTransferAssumptions d hd) t₀
        ((cuspShift + s) • EuclideanSpace.single ⟨0, hd⟩ 1) =
      Real.log (((closedUnitBall d).vol.real Set.univ)⁻¹) := by
  rw [logμDensity_cusp_axis hd ht₀ hs]
  have ht₀_01 : t₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have ht₀_3 : t₀ ∈ Icc (1 / 3 : ℝ) (1 / 2) := ⟨by linarith [ht₀.1], ht₀.2⟩
  have h13_01 : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hrem_nn : 0 ≤ ∫ r in t₀..(1 / 2), switchPhi2 r :=
    intervalIntegral.integral_nonneg ht₀.2 fun r _ ↦ switchPhi2_nonneg r
  have hzero : ∫ τ in (0 : ℝ)..(1 / 3),
      switchPhi1 τ * cuspDeriv1 (cuspScalarFlow t₀ (cuspShift + s) τ) = 0 := by
    have heq : EqOn
        (fun τ ↦ switchPhi1 τ * cuspDeriv1 (cuspScalarFlow t₀ (cuspShift + s) τ))
        (fun _ ↦ 0) (uIcc 0 (1 / 3)) := fun τ hτ ↦ by
      rw [uIcc_of_le (by norm_num)] at hτ
      have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, by linarith [hτ.2]⟩
      dsimp only
      rw [← cuspScalarFlow_comp ht₀_01 h13_01 hτ01 (cuspShift + s),
        cuspScalarFlow_at_third ht₀_3 s,
        cuspScalarFlow_const_of_nonpos h13_01 (by norm_num) (by linarith [hs.1, hrem_nn]) hs1
          hτ01 (by linarith [hτ.2]),
        cuspDeriv1_eq_zero_of_nonpos hs1, mul_zero]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  rw [hzero, sub_zero]

/-- Explicit `s^{3/2}` drop of `logμDensity` on the positive side of the cusp axis. -/
theorem logμDensity_cusp_axis_le_of_pos {d : ℕ} (hd : 0 < d)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (23 / 48 : ℝ) (1 / 2))
    {s : ℝ} (hs : s ∈ Icc (-(1 / 64) : ℝ) (1 / 64))
    (hs1_pos : 0 < s + ∫ r in t₀..(1 / 2), switchPhi2 r) :
    let s₁ := s + ∫ r in t₀..(1 / 2), switchPhi2 r
    logμDensity (cuspTransferAssumptions d hd) t₀
        ((cuspShift + s) • EuclideanSpace.single ⟨0, hd⟩ 1) ≤
      Real.log (((closedUnitBall d).vol.real Set.univ)⁻¹) -
        (1 / 12 : ℝ) * s₁ * Real.sqrt ((1 / 2 : ℝ) * s₁) := by
  intro s₁
  rw [logμDensity_cusp_axis hd ht₀ hs]
  have ht₀_01 : t₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have ht₀_3 : t₀ ∈ Icc (1 / 3 : ℝ) (1 / 2) := ⟨by linarith [ht₀.1], ht₀.2⟩
  have h13_01 : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hrem_le : ∫ r in t₀..(1 / 2), switchPhi2 r ≤ 1 / 48 :=
    (integral_switchPhi2_le ht₀.2).trans (by linarith [ht₀.1])
  have hs1_le : s₁ ≤ 7 / 192 := by dsimp only [s₁]; linarith [hs.2]
  have hflow_eq : ∀ τ ∈ Icc (0 : ℝ) (1 / 3),
      cuspScalarFlow t₀ (cuspShift + s) τ = cuspScalarFlow (1 / 3) s₁ τ := fun τ hτ ↦ by
    rw [← cuspScalarFlow_comp ht₀_01 h13_01 ⟨hτ.1, by linarith [hτ.2]⟩ (cuspShift + s),
      cuspScalarFlow_at_third ht₀_3 s]
  have hσ_abs : ∀ τ ∈ Icc (0 : ℝ) (1 / 3), |cuspScalarFlow (1 / 3) s₁ τ| < 1 / 4 := fun τ hτ ↦ by
    rw [← hflow_eq τ hτ]
    exact abs_cuspScalarFlow_lt_quarter ht₀ hs ⟨hτ.1, by linarith [hτ.2]⟩
  have hσ_pos : ∀ τ ∈ Icc (0 : ℝ) (1 / 3), 0 < cuspScalarFlow (1 / 3) s₁ τ := fun τ hτ ↦ by
    by_contra hle; push Not at hle
    have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, by linarith [hτ.2]⟩
    have hconst := cuspScalarFlow_const_of_nonpos hτ01 (by linarith [hτ.2])
      (by linarith [(abs_lt.mp (hσ_abs τ hτ)).1]) hle h13_01 (by norm_num)
    have hcomp := cuspScalarFlow_comp h13_01 hτ01 h13_01 s₁
    rw [hconst, cuspScalarFlow_init h13_01 s₁] at hcomp
    linarith [hs1_pos]
  have hant : AntitoneOn (fun τ : ℝ ↦ Real.exp (-τ) * cuspScalarFlow (1 / 3) s₁ τ)
      (Icc (0 : ℝ) (1 / 3)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun r ↦ Real.exp (-r) *
        (cuspScalarRhs r (cuspScalarFlow (1 / 3) s₁ r) - cuspScalarFlow (1 / 3) s₁ r))
      (convex_Icc (0 : ℝ) (1 / 3))
      ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
        ((continuousOn_cuspScalarFlow h13_01 s₁).mono (fun r hr ↦ ⟨hr.1, by linarith [hr.2]⟩)))
      (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · rw [interior_Icc] at hr
      have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-r)) r := by
        simpa using (hasDerivAt_id r).neg.exp
      exact (hd1.mul (hasDerivAt_cuspScalarFlow h13_01 s₁
        ⟨hr.1, by linarith [hr.2]⟩)).hasDerivWithinAt.congr_deriv (by ring)
    · rw [interior_Icc] at hr
      have hr_cc : r ∈ Icc (0 : ℝ) (1 / 3) := Ioo_subset_Icc_self hr
      set y := cuspScalarFlow (1 / 3) s₁ r
      have hy0 : 0 < y := hσ_pos r hr_cc
      have hqp_le : cuspProfile y ≤ y :=
        cuspProfile_le_self_of_nonneg_of_le_quarter hy0.le (abs_lt.mp (hσ_abs r hr_cc)).2.le
      have hrhs_le : cuspScalarRhs r y ≤ y := by
        dsimp only [cuspScalarRhs]
        rw [clampQuarter_eq_self (hσ_abs r hr_cc).le, switchPhi2_eq_zero (by linarith [hr.2]),
          add_zero]
        exact ((mul_le_mul_of_nonneg_right (switchPhi1_le_one r)
          (cuspProfile_nonneg y)).trans_eq (one_mul _)).trans hqp_le
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hσ_lb : ∀ τ ∈ Icc (0 : ℝ) (1 / 3), (1 / 2 : ℝ) * s₁ ≤ cuspScalarFlow (1 / 3) s₁ τ :=
    fun τ hτ ↦ by
      have hmul := mul_le_mul_of_nonneg_left (hant hτ ⟨by norm_num, le_rfl⟩ hτ.2)
        (Real.exp_pos τ).le
      dsimp only at hmul
      rw [← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg, cuspScalarFlow_init h13_01 s₁,
        ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
      have h1 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by linarith [Real.add_one_le_exp (-1 / 3)]
      have hexp_lb : (1 / 2 : ℝ) ≤ Real.exp (τ - 1 / 3) :=
        (by norm_num : (1 / 2 : ℝ) ≤ 2 / 3).trans
          (h1.trans (Real.exp_le_exp.mpr (by linarith [hτ.1])))
      exact (mul_le_mul_of_nonneg_right hexp_lb hs1_pos.le).trans hmul
  set f : ℝ → ℝ := fun τ ↦ switchPhi1 τ * cuspDeriv1 (cuspScalarFlow t₀ (cuspShift + s) τ)
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) (1 / 3)) :=
    contDiff_switchPhi1.continuous.continuousOn.mul
      (continuous_cuspDeriv1.comp_continuousOn
        ((continuousOn_cuspScalarFlow ht₀_01 (cuspShift + s)).mono
          (fun r hr ↦ ⟨hr.1, by linarith [hr.2]⟩)))
  have hi1 : IntervalIntegrable f volume 0 (1 / 4) :=
    (hf_cont.mono (Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  have hi2 : IntervalIntegrable f volume (1 / 4) (1 / 3) :=
    (hf_cont.mono (Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc (by norm_num)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hint_pos : 0 ≤ ∫ τ in (1 / 4 : ℝ)..(1 / 3), f τ :=
    intervalIntegral.integral_nonneg (by norm_num) fun τ _ ↦
      mul_nonneg (switchPhi1_nonneg τ) (cuspDeriv1_nonneg _)
  have hint_main : (1 / 12 : ℝ) * s₁ * Real.sqrt ((1 / 2 : ℝ) * s₁) ≤
      ∫ τ in (0 : ℝ)..(1 / 4), f τ := by
    have hconst : (1 / 12 : ℝ) * s₁ * Real.sqrt ((1 / 2 : ℝ) * s₁) =
        ∫ _ in (0 : ℝ)..(1 / 4), ((1 / 3 : ℝ) * s₁ * Real.sqrt ((1 / 2 : ℝ) * s₁)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_const (μ := volume))
      hi1 fun τ hτ ↦ ?_
    have hτ3 : τ ∈ Icc (0 : ℝ) (1 / 3) := ⟨hτ.1, by linarith [hτ.2]⟩
    dsimp only [f]
    rw [switchPhi1_eq_one hτ.2, one_mul, hflow_eq τ hτ3]
    have hlb := hσ_lb τ hτ3
    have hy0 : 0 ≤ cuspScalarFlow (1 / 3) s₁ τ := (by positivity : (0 : ℝ) ≤ (1 / 2) * s₁).trans hlb
    rw [cuspDeriv1_of_nonneg hy0]
    calc (1 / 3 : ℝ) * s₁ * Real.sqrt ((1 / 2 : ℝ) * s₁)
        = (2 / 3 : ℝ) * ((1 / 2 : ℝ) * s₁) * Real.sqrt ((1 / 2 : ℝ) * s₁) := by ring
      _ ≤ (2 / 3 : ℝ) * cuspScalarFlow (1 / 3) s₁ τ * Real.sqrt (cuspScalarFlow (1 / 3) s₁ τ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlb (by norm_num)) (Real.sqrt_le_sqrt hlb)
            (Real.sqrt_nonneg _) (by positivity)
  change Real.log (((closedUnitBall d).vol.real Set.univ)⁻¹) - ∫ τ in (0 : ℝ)..(1 / 3), f τ ≤
    Real.log (((closedUnitBall d).vol.real Set.univ)⁻¹) -
      (1 / 12 : ℝ) * s₁ * Real.sqrt ((1 / 2 : ℝ) * s₁)
  linarith

/-- Directional derivative of `logμDensity (cuspTransferAssumptions d hd) t` along `e₀` at
`(cuspShift + s) • e₀`. -/
def cuspAxisDeriv (d : ℕ) (hd : 0 < d) (t s : ℝ) : ℝ :=
  ⟪gradient (logμDensity (cuspTransferAssumptions d hd) t) ((cuspShift + s) • eVec0 hd),
    eVec0 hd⟫_ℝ

/-- Unfolding identity for `cuspAxisDeriv`. -/
theorem cuspAxisDeriv_def (d : ℕ) (hd : 0 < d) (t s : ℝ) :
    cuspAxisDeriv d hd t s =
      ⟪gradient (logμDensity (cuspTransferAssumptions d hd) t)
        ((cuspShift + s) • EuclideanSpace.single ⟨0, hd⟩ 1),
        EuclideanSpace.single ⟨0, hd⟩ 1⟫_ℝ := by rfl

/-- Axial differentiability of
`r ↦ logμDensity (cuspTransferAssumptions d hd) t ((cuspShift + r) • e₀)`. -/
theorem hasDerivAt_logμDensity_cusp_axis {d : ℕ} (hd : 0 < d)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (fun r ↦ logμDensity (cuspTransferAssumptions d hd) t
        ((cuspShift + r) • EuclideanSpace.single ⟨0, hd⟩ 1))
      (cuspAxisDeriv d hd t s) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ (cuspShift + r) • eVec0 hd) (eVec0 hd) s :=
    (((hasDerivAt_id s).const_add cuspShift).smul_const (eVec0 hd)).congr_deriv
      (one_smul ℝ (eVec0 hd))
  have h2 := ((contDiff_one_logμDensity (cuspTransferAssumptions d hd) ht).differentiable
    one_ne_zero ((cuspShift + s) • eVec0 hd)).hasFDerivAt
  refine (h2.comp_hasDerivAt s h1).congr_deriv ?_
  rw [cuspAxisDeriv_def, gradient, InnerProductSpace.toDual_symm_apply]

/-- Vanishing of `cuspAxisDeriv d hd (1 / 2) s` for `s ∈ [-1/64, 0]`. -/
theorem cuspAxisDeriv_half_eq_zero {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : s ∈ Icc (-(1 / 64) : ℝ) 0) :
    cuspAxisDeriv d hd (1 / 2) s = 0 := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhalf' : (1 / 2 : ℝ) ∈ Icc (23 / 48 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hconst : ∀ r ∈ Icc (-(1 / 64) : ℝ) 0,
      logμDensity (cuspTransferAssumptions d hd) (1 / 2) ((cuspShift + r) • eVec0 hd) =
        Real.log (((closedUnitBall d).vol.real Set.univ)⁻¹) := fun r hr ↦
    logμDensity_cusp_axis_eq_const_of_nonpos hd hhalf' ⟨hr.1, hr.2.trans (by norm_num)⟩
      (by rw [intervalIntegral.integral_same, add_zero]; exact hr.2)
  have h1 := (hasDerivAt_logμDensity_cusp_axis hd hhalf s).hasDerivWithinAt
    (s := Icc (-(1 / 64) : ℝ) 0)
  have h2 := (hasDerivWithinAt_const s (Icc (-(1 / 64) : ℝ) 0)
    (Real.log (((closedUnitBall d).vol.real Set.univ)⁻¹))).congr hconst (hconst s hs)
  exact (uniqueDiffOn_Icc (by norm_num : -(1 / 64 : ℝ) < 0) s hs).eq_deriv _ h1 h2

/-- Evaluation of `forcingZeta (cuspTransferAssumptions d hd) t` along the cusp axis for
`t ∈ [23/48, 1/2]` and `s ∈ [-1/64, 1/64]`. -/
theorem forcingZeta_cusp_axis_eq {d : ℕ} (hd : 0 < d)
    {t : ℝ} (ht : t ∈ Icc (23 / 48 : ℝ) (1 / 2))
    {s : ℝ} (hs : s ∈ Icc (-(1 / 64) : ℝ) (1 / 64)) :
    forcingZeta (cuspTransferAssumptions d hd) t
        ((cuspShift + s) • EuclideanSpace.single ⟨0, hd⟩ 1) =
      -switchPhi2 t * cuspAxisDeriv d hd t s := by
  set x := (cuspShift + s) • eVec0 hd
  have hx_norm : ‖x‖ < 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, norm_eVec0 hd, mul_one]
    exact abs_lt.mpr ⟨by linarith [cuspShift_nonneg, hs.1], by linarith [cuspShift_le, hs.2]⟩
  have hφ1 : switchPhi1 t = 0 := switchPhi1_eq_zero (by linarith [ht.1])
  have hu : (cuspTransferAssumptions d hd).vel.u t x = switchPhi2 t • eVec0 hd := by
    rw [cuspTransferAssumptions_vel, cuspVelocityFields_u_of_norm_lt_quarter hd t hx_norm,
      hφ1, zero_mul, zero_add]
  have hdiv : divergence ((cuspTransferAssumptions d hd).vel.u t) x = 0 := by
    rw [cuspTransferAssumptions_vel, divergence_cusp_u_of_norm_lt_quarter hd t hx_norm,
      hφ1, zero_mul]
  rw [forcingZeta_def, hdiv, neg_zero, zero_sub, hu, inner_smul_left, RCLike.conj_to_real,
    real_inner_comm, cuspAxisDeriv_def]
  ring

/-- Membership of `(cuspShift + s) • e₀` in `(cuspTransferAssumptions d hd).Ω.carrier` for
`s ∈ [-1/64, 1/64]`. -/
theorem cusp_axis_mem_carrier {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : s ∈ Icc (-(1 / 64) : ℝ) (1 / 64)) :
    (cuspShift + s) • EuclideanSpace.single ⟨0, hd⟩ 1 ∈
      (cuspTransferAssumptions d hd).Ω.carrier := by
  rw [cuspTransferAssumptions_Omega d hd]
  change (cuspShift + s) • eVec0 hd ∈ Metric.closedBall (0 : Euclid d) 1
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, norm_eVec0 hd, mul_one]
  have habs : |cuspShift + s| < 1 :=
    abs_lt.mpr ⟨by linarith [cuspShift_nonneg, hs.1], by linarith [cuspShift_le, hs.2]⟩
  exact habs.le

/-- Continuity of `forcingZeta (cuspTransferAssumptions d hd) t` on `Euclid d`. -/
theorem continuous_forcingZeta_cusp {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Continuous (forcingZeta (cuspTransferAssumptions d hd) t) := by
  set A := cuspTransferAssumptions d hd
  have hfun : forcingZeta A t = fun x ↦
      -divergence (A.vel.u t) x - ⟪A.vel.u t x, gradient (logμDensity A t) x⟫_ℝ :=
    funext fun x ↦ forcingZeta_def A t x
  rw [hfun]
  have hdiv : Continuous (divergence (A.vel.u t)) :=
    (contDiff_divergence (A.vel.u_contDiff t ht)).continuous
  have hu : Continuous (A.vel.u t) := (A.vel.u_contDiff t ht).continuous
  have hg : Continuous (gradient (logμDensity A t)) :=
    (InnerProductSpace.toDual ℝ (Euclid d)).symm.continuous.comp
      ((contDiff_one_logμDensity A ht).continuous_fderiv one_ne_zero)
  exact hdiv.neg.sub (hu.inner hg)

/-- Under the product coupling `cuspPositiveCoupling hd t ht` and `v_t = 0`, the canonical
variational tilting rate `a_t` equals `forcingZeta (cuspTransferAssumptions d hd) t` everywhere on
`closedUnitBall d`. -/
theorem canonicalRateA_cusp_eq_forcingZeta {d : ℕ} (hd : 0 < d)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : Euclid d} (hx : x ∈ (closedUnitBall d).carrier) :
    canonicalRateA (cuspPositiveCoupling hd t ht)
      (forcingZeta (cuspTransferAssumptions d hd) t)
      (forcingEta (cuspTransferAssumptions d hd) t) x =
      forcingZeta (cuspTransferAssumptions d hd) t x := by
  set A := cuspTransferAssumptions d hd
  set C := cuspPositiveCoupling hd t ht
  set ζ := forcingZeta A t
  set η := forcingEta A t
  set B := (closedUnitBall d).carrier
  have hη0 : η = fun _ ↦ 0 := forcingEta_cusp_eq_zero hd t
  have hζ_cont : ContinuousOn ζ B := (continuous_forcingZeta_cusp hd ht).continuousOn
  have hη_cont : ContinuousOn η B := by rw [hη0]; exact continuousOn_const
  have hint_ζμ : ∫ z in B, ζ z * μDensity A t z = 0 := by
    have heq : EqOn (fun z ↦ ζ z * μDensity A t z)
        (fun z ↦ -divergence (fun w ↦ μDensity A t w • A.vel.u t w) z) B := fun z _ ↦ by
      dsimp only [ζ]
      rw [forcingZeta_eq_neg_divergence_div A ht z, div_mul_cancel₀ _ (μDensity_pos A t z).ne']
    rw [setIntegral_congr_fun (closedUnitBall d).measurableSet heq,
      MeasureTheory.integral_neg, neg_eq_zero]
    refine integral_divergence_eq_zero_of_tangent (closedUnitBall d)
      ((contDiff_one_μDensity A ht).smul ((A.vel.u_contDiff t ht).of_le (by norm_num)))
      fun z hz ↦ ?_
    have hz_mem := (closedUnitBall d).isCompact.isClosed.frontier_subset hz
    have hnorm : (1 / 2 : ℝ) ≤ ‖z‖ := by
      by_contra hlt; push Not at hlt
      exact hz.2 (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
        (by rw [Metric.mem_ball, dist_zero_right]; linarith))
    have hu0 : A.vel.u t z = 0 := by
      rw [cuspTransferAssumptions_vel, cuspVelocityFields_u_eq_zero_of_half_le hd t hnorm]
    have h0cone : (0 : Euclid d) ∈ tangentConeAt ℝ≥0 (closedUnitBall d).carrier z := by
      simpa using ODE.sub_mem_tangentConeAt_of_convex (closedUnitBall d).convex hz_mem hz_mem
    simp only [hu0, smul_zero, neg_zero]
    exact ⟨h0cone, h0cone⟩
  have hcompat : ∫ z in B, ζ z * C.μ z = ∫ y in B, η y * C.ν y := by
    have hCμ : C.μ = μDensity A t := by ext z; exact cuspPositiveCoupling_μ hd t ht z
    rw [hCμ, hint_ζμ, hη0]
    simp
  have hnorm_a : ∀ z ∈ B, ζ z + tiltingOpT C (fun _ ↦ 0) z = ζ z := fun z _ ↦ by
    rw [tiltingOpT_def]; simp
  have hnorm_b : ∀ y ∈ B, (0 : ℝ) + tiltingOpS C ζ y = η y := fun y _ ↦ by
    rw [zero_add, hη0, tiltingOpS_def]
    have heq : EqOn (fun z ↦ ζ z * condXGivenY C z y) (fun z ↦ ζ z * μDensity A t z) B :=
      fun z _ ↦ by
        dsimp only [C]
        rw [condXGivenY_def, cuspPositiveCoupling_pi, cuspPositiveCoupling_ν,
          mul_div_cancel_right₀ _ (νDensity_pos A t y).ne']
    rw [setIntegral_congr_fun (closedUnitBall d).measurableSet heq, hint_ζμ]
  obtain ⟨c_g, hga, hgb⟩ := (weakTiltingEnergy_minimal_iff_gauge C hζ_cont hη_cont hcompat
    hζ_cont continuousOn_const).2.mp ⟨hnorm_a, hnorm_b⟩
  obtain ⟨hb_int, _, _⟩ := canonicalRate_solves_normal_eq C hζ_cont hη_cont hcompat
  have hc0 : c_g = 0 := by
    have heq : EqOn (fun y ↦ canonicalRateB C ζ η y * C.ν y) (fun y ↦ c_g * νDensity A t y) B :=
      fun y hy ↦ by
        have hby := hgb y hy
        dsimp only [C] at hby ⊢
        rw [cuspPositiveCoupling_ν]
        have hby' : canonicalRateB (cuspPositiveCoupling hd t ht) ζ η y = c_g := by linarith
        rw [hby']
    rw [setIntegral_congr_fun (closedUnitBall d).measurableSet heq,
      MeasureTheory.integral_const_mul, ← cuspTransferAssumptions_Omega d hd,
      νDensity_mass_one A ht, mul_one] at hb_int
    exact hb_int
  have hxa := hga x hx
  linarith

end Papers.arxiv_2605_11944
