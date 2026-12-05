module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Idil Gözel, "Learning Suffers More Than the Policy Class Under Partial Observability: A
Closed-Form Analysis", arXiv:2608.07228 (v1), https://arxiv.org/abs/2608.07228. Original paper
copyright (c) 2026 Idil Gözel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2608_07228.ConvergenceRate

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-!
# Single-Mode Kernel Regularity and Bernstein Moment Remainders

This module collects the single-mode regularity, global quadratic remainder bounds, uniform
Bernstein moment remainder bounds, and local monotonicity and quadratic expansion of the exact
finite-sampling-period equilibrium condition `Φ_h(κ)` (`\eqref{eq:Phih}`, Appendix C
`\label{app:remainders}`) for Idil Gözel, *"Learning Suffers More Than the Policy Class Under
Partial Observability: A Closed-Form Analysis"* (`arXiv:2608.07228v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.07228».bernsteinEquilibriumPhi`, `bernsteinEquilibriumPhi_def`: exact
  finite-`h` equilibrium condition `Φ_h(κ)` for a finite Bernstein representing measure
  `μ : Measure ℝ≥0`.
* `Papers.«arxiv-2608.07228».continuous_unitMode_nnreal_of_mem`, `continuousOn_unitModeDeriv_Ioo`,
  `integrable_unitMode_nnreal`, `continuousOn_bernsteinEquilibriumPhi`: single-mode continuity,
  integrability, and continuity of `Φ_h`.
* `Papers.«arxiv-2608.07228».exists_global_unitModeM_quadratic_rem`,
  `exists_global_unitModeX_quadratic_rem`, `exists_uniform_bernsteinMhat_quadratic_rem`,
  `exists_uniform_bernsteinXhat_quadratic_rem`: global `O((γ h)²)` single-mode and uniform `O(h²)`
  Bernstein moment remainder bounds under finite second moment `∫ γ² dμ < ∞`.
* `Papers.«arxiv-2608.07228».strictMonoOn_bernsteinEquilibriumPhi_eventually`: local strict
  monotonicity of `Φ_h` near `χ(σ)` for small `h > 0`.
* `Papers.«arxiv-2608.07228».bernsteinFirstOrderPhiCoeff`, `bernsteinFirstOrderPhiCoeff_def`,
  `exists_bernsteinPhi_quadratic_rem`: first-order coefficient and uniform `O(h²)` expansion of
  `Φ_h(κ) / C₀²` on compact subintervals of `(0, 2)`.

## Source correspondence

* `\eqref{eq:Phih}`, `\label{app:remainders}` (`report.tex:1388–1460`):
  `bernsteinEquilibriumPhi`, `bernsteinEquilibriumPhi_def`,
  `exists_global_unitModeM_quadratic_rem`, `exists_global_unitModeX_quadratic_rem`,
  `exists_uniform_bernsteinMhat_quadratic_rem`, `exists_uniform_bernsteinXhat_quadratic_rem`,
  `strictMonoOn_bernsteinEquilibriumPhi_eventually`, `exists_bernsteinPhi_quadratic_rem`.
-/

public section

namespace Papers.arxiv_2608_07228

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal ENNReal

/-! ### Exact Equilibrium Condition `Φ_h` and Shared Single-Mode Regularity -/

/-- Exact finite-sampling-period equilibrium function `Φ_h(κ)` (`\eqref{eq:Phih}`) for a completely
monotone autocovariance represented by a finite Bernstein measure `μ : Measure ℝ≥0` (Appendix C). -/
noncomputable def bernsteinEquilibriumPhi (ρ q r : ℝ) (μ : Measure ℝ≥0) (s_e h κ : ℝ) : ℝ :=
  exactEquilibriumPhi ρ q r h κ (bernsteinMhat μ s_e κ h) (bernsteinXhat μ s_e κ h)

theorem bernsteinEquilibriumPhi_def (ρ q r : ℝ) (μ : Measure ℝ≥0) (s_e h κ : ℝ) :
    bernsteinEquilibriumPhi ρ q r μ s_e h κ =
      exactEquilibriumPhi ρ q r h κ (bernsteinMhat μ s_e κ h) (bernsteinXhat μ s_e κ h) := by rfl

/-- Continuity in the decay rate `γ : ℝ≥0` of the single-mode moment kernels `unitModeM` and
`unitModeX` for fixed `κ ∈ (0, 2)` and `h ≥ 0`. -/
theorem continuous_unitMode_nnreal_of_mem {κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2)
    (hh : 0 ≤ h) :
    Continuous (fun γ : ℝ≥0 ↦ unitModeM (γ : ℝ) κ h) ∧
    Continuous (fun γ : ℝ≥0 ↦ unitModeX (γ : ℝ) κ h) := by
  have hc_cross : Continuous (fun γ : ℝ≥0 ↦ unitModeCross (γ : ℝ) κ h) := by
    rw [show (fun γ : ℝ≥0 ↦ unitModeCross (γ : ℝ) κ h) =
        fun γ : ℝ≥0 ↦ unitPosProd ((γ : ℝ) * h) / (1 - (1 - κ) * Real.exp (-(γ : ℝ) * h)) from
      funext fun _ ↦ unitModeCross_eq_unitPosProd]
    refine (continuous_unitPosProd.comp (NNReal.continuous_coe.mul continuous_const)).div
      (continuous_const.sub (continuous_const.mul
        (Real.continuous_exp.comp (NNReal.continuous_coe.neg.mul continuous_const)))) fun γ ↦ ?_
    rw [show -(γ : ℝ) * h = -((γ : ℝ) * h) by ring]
    exact (one_sub_mul_exp_neg_pos hκ (mul_nonneg γ.2 hh)).ne'
  have hc_M : Continuous (fun γ : ℝ≥0 ↦ unitModeM (γ : ℝ) κ h) := by
    rw [show (fun γ : ℝ≥0 ↦ unitModeM (γ : ℝ) κ h) =
        fun γ : ℝ≥0 ↦ unitZeroLag ((γ : ℝ) * h) / (1 - (1 - κ) ^ 2) +
          2 * (1 - κ) * unitModeCross (γ : ℝ) κ h / (1 - (1 - κ) ^ 2) from funext fun γ ↦ by
      rw [unitModeM_eq_unitZeroLag_unitPosProd hκ, unitModeCross_eq_unitPosProd,
        ← mul_div_assoc, div_div, mul_comm (1 - (1 - κ) * Real.exp (-(γ : ℝ) * h))]]
    exact ((continuous_unitZeroLag.comp
      (NNReal.continuous_coe.mul continuous_const)).div_const _).add
      ((continuous_const.mul hc_cross).div_const _)
  exact ⟨hc_M, by
    rw [show (fun γ : ℝ≥0 ↦ unitModeX (γ : ℝ) κ h) =
        fun γ : ℝ≥0 ↦ (1 - κ) * unitModeM (γ : ℝ) κ h + unitModeCross (γ : ℝ) κ h from
      funext fun _ ↦ unitModeX_def _ _ _]
    exact (continuous_const.mul hc_M).add hc_cross⟩

/-- Continuity of the single-mode first-order `h`-derivatives `unitModeMDeriv` and `unitModeXDeriv`
on the stability interval `(0, 2)`. -/
theorem continuousOn_unitModeDeriv_Ioo :
    ContinuousOn unitModeMDeriv (Set.Ioo (0 : ℝ) 2) ∧
    ContinuousOn unitModeXDeriv (Set.Ioo (0 : ℝ) 2) := by
  have hM : ContinuousOn unitModeMDeriv (Set.Ioo (0 : ℝ) 2) := by
    rw [show unitModeMDeriv = fun κ ↦ -(1 / (3 * κ * (2 - κ)) + 2 * (1 - κ) / (κ ^ 3 * (2 - κ)))
      from funext unitModeMDeriv_def]
    exact ((continuousOn_const.div
        ((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id))
        fun κ (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) ↦
          mul_ne_zero (mul_ne_zero three_ne_zero hκ.1.ne') (sub_pos.mpr hκ.2).ne').add
      ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div
        ((continuousOn_id.pow 3).mul (continuousOn_const.sub continuousOn_id))
        fun κ (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) ↦
          mul_ne_zero (pow_ne_zero 3 hκ.1.ne') (sub_pos.mpr hκ.2).ne')).neg
  refine ⟨hM, ?_⟩
  rw [show unitModeXDeriv = fun κ ↦ (1 - κ) * unitModeMDeriv κ - 1 / κ ^ 2 from
    funext unitModeXDeriv_def]
  exact ((continuousOn_const.sub continuousOn_id).mul hM).sub
    (continuousOn_const.div (continuousOn_id.pow 2)
      fun κ (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) ↦ pow_ne_zero 2 hκ.1.ne')

/-- Integrability of the single-mode moment kernels `unitModeM` and `unitModeX` with respect to any
finite Bernstein measure `μ : Measure ℝ≥0` for `κ ∈ (0, 2)` and `h ≥ 0`. -/
theorem integrable_unitMode_nnreal (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    {κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) (hh : 0 ≤ h) :
    Integrable (fun γ : ℝ≥0 ↦ unitModeM (γ : ℝ) κ h) μ ∧
    Integrable (fun γ : ℝ≥0 ↦ unitModeX (γ : ℝ) κ h) μ :=
  ⟨Integrable.of_bound (continuous_unitMode_nnreal_of_mem hκ hh).1.aestronglyMeasurable
      (lemmaRBoundM κ + |1 / κ ^ 2|) (Filter.Eventually.of_forall fun γ ↦ by
        rw [Real.norm_eq_abs]
        have htri := abs_add_le (unitModeM (γ : ℝ) κ h - 1 / κ ^ 2) (1 / κ ^ 2)
        rw [sub_add_cancel] at htri
        exact htri.trans (add_le_add_left
          ((abs_unitModeM_sub_le γ.2 hκ hh).trans (min_le_right _ _)) _)),
   Integrable.of_bound (continuous_unitMode_nnreal_of_mem hκ hh).2.aestronglyMeasurable
      (lemmaRBoundX κ + |1 / κ ^ 2|) (Filter.Eventually.of_forall fun γ ↦ by
        rw [Real.norm_eq_abs]
        have htri := abs_add_le (unitModeX (γ : ℝ) κ h - 1 / κ ^ 2) (1 / κ ^ 2)
        rw [sub_add_cancel] at htri
        exact htri.trans (add_le_add_left
          ((abs_unitModeX_sub_le γ.2 hκ hh).trans (min_le_right _ _)) _))⟩

private noncomputable def uCrossD (γ κ h : ℝ) : ℝ :=
  -unitPosProd (γ * h) * Real.exp (-γ * h) / (1 - (1 - κ) * Real.exp (-γ * h)) ^ 2

private noncomputable def uMD (γ κ h : ℝ) : ℝ :=
  -(unitZeroLag (γ * h) * (2 - 2 * κ)) / (1 - (1 - κ) ^ 2) ^ 2 -
    2 * (1 + (1 - κ) ^ 2) / (1 - (1 - κ) ^ 2) ^ 2 * unitModeCross γ κ h +
    2 * (1 - κ) / (1 - (1 - κ) ^ 2) * uCrossD γ κ h

private noncomputable def uXD (γ κ h : ℝ) : ℝ :=
  -unitModeM γ κ h + (1 - κ) * uMD γ κ h + uCrossD γ κ h

private lemma hasDerivAt_uMode_kappa {γ κ h : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2)
    (hγ : 0 ≤ γ) (hh : 0 ≤ h) :
    HasDerivAt (fun t ↦ unitModeM γ t h) (uMD γ κ h) κ ∧
    HasDerivAt (fun t ↦ unitModeX γ t h) (uXD γ κ h) κ := by
  have hd_pos : 0 < 1 - (1 - κ) ^ 2 := by
    rw [show 1 - (1 - κ) ^ 2 = κ * (2 - κ) by ring]; exact mul_pos hκ.1 (sub_pos.mpr hκ.2)
  have hq_pos : 0 < 1 - (1 - κ) * Real.exp (-γ * h) := by
    rw [show -γ * h = -(γ * h) by ring]; exact one_sub_mul_exp_neg_pos hκ (mul_nonneg hγ hh)
  have h1m : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) κ := by
    simpa using (hasDerivAt_id κ).const_sub (1 : ℝ)
  have hd_der : HasDerivAt (fun t : ℝ ↦ 1 - (1 - t) ^ 2) (2 - 2 * κ) κ := by
    convert (hasDerivAt_const κ (1 : ℝ)).sub (h1m.pow 2) using 1; ring
  have hq_der : HasDerivAt (fun t : ℝ ↦ 1 - (1 - t) * Real.exp (-γ * h))
      (Real.exp (-γ * h)) κ := by
    convert (hasDerivAt_const κ (1 : ℝ)).sub (h1m.mul_const _) using 1; ring
  have hC_der : HasDerivAt (fun t ↦ unitModeCross γ t h) (uCrossD γ κ h) κ := by
    refine HasDerivAt.congr_of_eventuallyEq ?_
      (Filter.Eventually.of_forall fun _ ↦ unitModeCross_eq_unitPosProd)
    convert (hasDerivAt_const κ (unitPosProd (γ * h))).div hq_der hq_pos.ne' using 1
    rw [uCrossD]; ring
  have hM_der : HasDerivAt (fun t ↦ unitModeM γ t h) (uMD γ κ h) κ := by
    have ht1 : HasDerivAt (fun t : ℝ ↦ unitZeroLag (γ * h) / (1 - (1 - t) ^ 2))
        (-(unitZeroLag (γ * h) * (2 - 2 * κ)) / (1 - (1 - κ) ^ 2) ^ 2) κ := by
      convert (hasDerivAt_const κ _).div hd_der hd_pos.ne' using 1; ring
    have hr : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t) / (1 - (1 - t) ^ 2))
        (-(2 * (1 + (1 - κ) ^ 2)) / (1 - (1 - κ) ^ 2) ^ 2) κ := by
      convert ((h1m.const_mul (2 : ℝ)).div hd_der hd_pos.ne') using 1; ring
    have hsum : HasDerivAt (fun t : ℝ ↦ unitZeroLag (γ * h) / (1 - (1 - t) ^ 2) +
        2 * (1 - t) / (1 - (1 - t) ^ 2) * unitModeCross γ t h) (uMD γ κ h) κ := by
      convert ht1.add (hr.mul hC_der) using 1; rw [uMD]; ring
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hκ] with t ht
    rw [unitModeM_eq_unitZeroLag_unitPosProd ht, unitModeCross_eq_unitPosProd, div_mul_div_comm]
  refine ⟨hM_der, ?_⟩
  rw [show (fun t ↦ unitModeX γ t h) = fun t ↦ (1 - t) * unitModeM γ t h + unitModeCross γ t h
    from funext fun t ↦ unitModeX_def γ t h]
  convert (h1m.mul hM_der).add hC_der using 1; rw [uXD]; ring

private lemma uMode_uniform_const_bound {a b : ℝ} (ha : 0 < a) (hb : b < 2) :
    ∃ C > 0, ∀ κ ∈ Set.Icc a b, ∀ γ ≥ 0, ∀ h ≥ 0,
      |unitModeM γ κ h| ≤ C ∧ |unitModeX γ κ h| ≤ C ∧
      |uMD γ κ h| ≤ C ∧ |uXD γ κ h| ≤ C := by
  have hsub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 2 := fun κ hκ ↦ ⟨ha.trans_le hκ.1, hκ.2.trans_lt hb⟩
  have h2b : 0 < 2 - b := sub_pos.mpr hb
  let m : ℝ := min a (2 - b); have hm : 0 < m := lt_min ha h2b
  let d₀ : ℝ := a * (2 - b); have hd₀ : 0 < d₀ := mul_pos ha h2b
  let C : ℝ := 6 / d₀ + 16 / (d₀ * m) + 8 / m + 12 / d₀ ^ 2 +
    32 / (d₀ ^ 2 * m) + 16 / (d₀ * m ^ 2) + 8 / m ^ 2 + 1
  refine ⟨C, by dsimp [C]; positivity, fun κ hκ γ hγ h hh ↦ ?_⟩
  set u := γ * h; have hu : 0 ≤ u := mul_nonneg hγ hh
  have h1_Ioo : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hF_le : |unitZeroLag u| ≤ 6 := by
    have hb1 := (abs_unitModeM_sub_le hu h1_Ioo zero_le_one).trans (min_le_right _ _)
    rw [unitModeM_eq_unitZeroLag_unitPosProd h1_Ioo, lemmaRBoundM_def] at hb1; norm_num at hb1
    have htri := abs_add_le (unitZeroLag u - 1) 1; rw [sub_add_cancel, abs_one] at htri; linarith
  have hG_le : |unitPosProd u| ≤ 8 := by
    have hb1 := (abs_unitModeX_sub_le hu h1_Ioo zero_le_one).trans (min_le_right _ _)
    rw [unitModeX_def, unitModeCross_eq_unitPosProd, lemmaRBoundX_def, lemmaRBoundM_def]
      at hb1
    norm_num at hb1
    have htri := abs_add_le (unitPosProd u - 1) 1; rw [sub_add_cancel, abs_one] at htri; linarith
  have hκ_Ioo := hsub hκ
  have ha1 : |1 - κ| ≤ 1 := abs_le.mpr ⟨by linarith [hκ_Ioo.2], by linarith [hκ_Ioo.1]⟩
  have h2m2 : |2 - 2 * κ| ≤ 2 := abs_le.mpr ⟨by linarith [hκ_Ioo.2], by linarith [hκ_Ioo.1]⟩
  set eb := Real.exp (-u); have heb_pos : 0 < eb := Real.exp_pos (-u)
  have heb_le : eb ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set d := 1 - (1 - κ) ^ 2; set q := 1 - (1 - κ) * eb
  have hd_ge : d₀ ≤ d := by
    rw [show d = κ * (2 - κ) by dsimp [d]; ring]
    exact mul_le_mul hκ.1 (by linarith [hκ.2]) h2b.le hκ_Ioo.1.le
  have hd_pos : 0 < d := hd₀.trans_le hd_ge
  have hq_ge : m ≤ q := by
    have h1 : (1 - κ) * eb ≤ |1 - κ| :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) heb_pos.le).trans
        (mul_le_of_le_one_right (abs_nonneg _) heb_le)
    have hm_le : m ≤ min κ (2 - κ) :=
      le_min ((min_le_left _ _).trans hκ.1) ((min_le_right _ _).trans (by linarith [hκ.2]))
    have habs : |1 - κ| = 1 - min κ (2 - κ) := by
      by_cases hle : κ ≤ 1
      · rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]
      · push Not at hle; rw [abs_of_neg (by linarith), min_eq_right (by linarith)]; ring
    dsimp [q]; linarith
  have hq_pos : 0 < q := hm.trans_le hq_ge
  have hCr : |unitModeCross γ κ h| ≤ 8 / m := by
    rw [unitModeCross_eq_unitPosProd, show -γ * h = -u by ring, abs_div, abs_of_pos hq_pos]
    exact div_le_div₀ (by norm_num) hG_le hm hq_ge
  have hM : |unitModeM γ κ h| ≤ 6 / d₀ + 16 / (d₀ * m) := by
    rw [unitModeM_eq_unitZeroLag_unitPosProd hκ_Ioo, show -γ * h = -u by ring]
    have h1 := abs_add_le (unitZeroLag u / d) (2 * (1 - κ) * unitPosProd u / (d * q))
    simp only [abs_div, abs_mul, abs_two, abs_of_pos hd_pos, abs_of_pos hq_pos] at h1
    have hp1 := div_le_div₀ (by norm_num) hF_le hd₀ hd_ge
    have hp2 : 2 * |1 - κ| * |unitPosProd u| / (d * q) ≤ 16 / (d₀ * m) :=
      div_le_div₀ (by norm_num)
        (by have := mul_le_mul ha1 hG_le (abs_nonneg _) zero_le_one; linarith)
        (mul_pos hd₀ hm) (mul_le_mul hd_ge hq_ge hm.le hd_pos.le)
    linarith
  have hX : |unitModeX γ κ h| ≤ 6 / d₀ + 16 / (d₀ * m) + 8 / m := by
    rw [unitModeX_def]
    have h1 := abs_add_le ((1 - κ) * unitModeM γ κ h) (unitModeCross γ κ h)
    rw [abs_mul] at h1
    have := mul_le_mul ha1 hM (abs_nonneg _) zero_le_one; linarith
  have hCD : |uCrossD γ κ h| ≤ 8 / m ^ 2 := by
    rw [uCrossD, show -γ * h = -u by ring, abs_div, abs_mul, abs_neg, abs_of_pos heb_pos,
      abs_of_pos (sq_pos_of_pos hq_pos)]
    exact div_le_div₀ (by norm_num)
      ((mul_le_mul hG_le heb_le heb_pos.le (by norm_num)).trans_eq (mul_one 8))
      (sq_pos_of_pos hm) (pow_le_pow_left₀ hm.le hq_ge 2)
  have hMD : |uMD γ κ h| ≤ 12 / d₀ ^ 2 + 32 / (d₀ ^ 2 * m) + 16 / (d₀ * m ^ 2) := by
    rw [uMD]
    have h1 := abs_add_le (-(unitZeroLag u * (2 - 2 * κ)) / d ^ 2 -
      2 * (1 + (1 - κ) ^ 2) / d ^ 2 * unitModeCross γ κ h) (2 * (1 - κ) / d * uCrossD γ κ h)
    have h2 := abs_sub (-(unitZeroLag u * (2 - 2 * κ)) / d ^ 2)
      (2 * (1 + (1 - κ) ^ 2) / d ^ 2 * unitModeCross γ κ h)
    have h1p : |1 + (1 - κ) ^ 2| ≤ 2 := by
      rw [abs_of_pos (by positivity)]
      have : (1 - κ) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha1 2
      linarith
    simp only [abs_div, abs_mul, abs_neg, abs_two, abs_of_pos hd_pos,
      abs_of_pos (sq_pos_of_pos hd_pos)] at h1 h2
    have hp1 : |unitZeroLag u| * |2 - 2 * κ| / d ^ 2 ≤ 12 / d₀ ^ 2 :=
      div_le_div₀ (by norm_num)
        ((mul_le_mul hF_le h2m2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num))
        (sq_pos_of_pos hd₀) (pow_le_pow_left₀ hd₀.le hd_ge 2)
    have hp2 : 2 * |1 + (1 - κ) ^ 2| / d ^ 2 * |unitModeCross γ κ h| ≤ 32 / (d₀ ^ 2 * m) :=
      (mul_le_mul (div_le_div₀ (by norm_num) (by linarith : 2 * |1 + (1 - κ) ^ 2| ≤ 4)
          (sq_pos_of_pos hd₀) (pow_le_pow_left₀ hd₀.le hd_ge 2)) hCr (abs_nonneg _)
        (by positivity)).trans_eq (by rw [div_mul_div_comm]; ring)
    have hp3 : 2 * |1 - κ| / d * |uCrossD γ κ h| ≤ 16 / (d₀ * m ^ 2) :=
      (mul_le_mul (div_le_div₀ (by norm_num) (by linarith : 2 * |1 - κ| ≤ 2) hd₀ hd_ge) hCD
        (abs_nonneg _) (by positivity)).trans_eq (by rw [div_mul_div_comm]; ring)
    linarith
  have hXD : |uXD γ κ h| ≤ 6 / d₀ + 16 / (d₀ * m) + 12 / d₀ ^ 2 +
      32 / (d₀ ^ 2 * m) + 16 / (d₀ * m ^ 2) + 8 / m ^ 2 := by
    rw [uXD]
    have h1 := abs_add_le (-unitModeM γ κ h + (1 - κ) * uMD γ κ h) (uCrossD γ κ h)
    have h2 := abs_add_le (-unitModeM γ κ h) ((1 - κ) * uMD γ κ h)
    rw [abs_neg, abs_mul] at h2
    have := mul_le_mul ha1 hMD (abs_nonneg _) zero_le_one; linarith
  have hpos : 0 < 6 / d₀ ∧ 0 < 16 / (d₀ * m) ∧ 0 < 8 / m ∧ 0 < 12 / d₀ ^ 2 ∧
      0 < 32 / (d₀ ^ 2 * m) ∧ 0 < 16 / (d₀ * m ^ 2) ∧ 0 < 8 / m ^ 2 :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
     by positivity, by positivity⟩
  dsimp [C]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Continuity of the exact finite-`h` equilibrium function `bernsteinEquilibriumPhi` in `κ` on
any compact subinterval `[κ₁, κ₂] ⊂ (0, 2)` for `h ≥ 0`. -/
theorem continuousOn_bernsteinEquilibriumPhi (ρ q r s_e h : ℝ) (μ : Measure ℝ≥0)
    [IsFiniteMeasure μ] (hh : 0 ≤ h) {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : κ₂ < 2) :
    ContinuousOn (bernsteinEquilibriumPhi ρ q r μ s_e h) (Set.Icc κ₁ κ₂) := by
  have hsub : Set.Icc κ₁ κ₂ ⊆ Set.Ioo (0 : ℝ) 2 := fun κ hκ ↦
    ⟨hκ₁.trans_le hκ.1, hκ.2.trans_lt hκ₂⟩
  obtain ⟨C, _, hCb⟩ := uMode_uniform_const_bound hκ₁ hκ₂
  have hc_intM : ContinuousOn (fun κ ↦ ∫ γ : ℝ≥0, unitModeM (γ : ℝ) κ h ∂μ) (Set.Icc κ₁ κ₂) :=
    continuousOn_of_dominated
      (fun κ hκ ↦ (continuous_unitMode_nnreal_of_mem (hsub hκ) hh).1.aestronglyMeasurable)
      (fun κ hκ ↦ Filter.Eventually.of_forall fun γ ↦ by
        rw [Real.norm_eq_abs]; exact (hCb κ hκ γ γ.2 h hh).1)
      (integrable_const C) (Filter.Eventually.of_forall fun γ κ hκ ↦
        (hasDerivAt_uMode_kappa (hsub hκ) γ.2 hh).1.continuousAt.continuousWithinAt)
  have hc_intX : ContinuousOn (fun κ ↦ ∫ γ : ℝ≥0, unitModeX (γ : ℝ) κ h ∂μ) (Set.Icc κ₁ κ₂) :=
    continuousOn_of_dominated
      (fun κ hκ ↦ (continuous_unitMode_nnreal_of_mem (hsub hκ) hh).2.aestronglyMeasurable)
      (fun κ hκ ↦ Filter.Eventually.of_forall fun γ ↦ by
        rw [Real.norm_eq_abs]; exact (hCb κ hκ γ γ.2 h hh).2.1)
      (integrable_const C) (Filter.Eventually.of_forall fun γ κ hκ ↦
        (hasDerivAt_uMode_kappa (hsub hκ) γ.2 hh).2.continuousAt.continuousWithinAt)
  have hden : ∀ κ ∈ Set.Icc κ₁ κ₂, κ * (2 - κ) ≠ 0 := fun κ hκ ↦
    mul_ne_zero (hsub hκ).1.ne' (sub_pos.mpr (hsub hκ).2).ne'
  have hc_M : ContinuousOn (fun κ ↦ bernsteinMhat μ s_e κ h) (Set.Icc κ₁ κ₂) :=
    (hc_intM.add (continuousOn_const.div
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) hden)).congr
      fun _ _ ↦ bernsteinMhat_def _ _ _ _
  have hc_X : ContinuousOn (fun κ ↦ bernsteinXhat μ s_e κ h) (Set.Icc κ₁ κ₂) :=
    (hc_intX.add (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).div
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) hden)).congr
      fun _ _ ↦ bernsteinXhat_def _ _ _ _
  rw [show bernsteinEquilibriumPhi ρ q r μ s_e h = fun κ ↦
      κ * ((bernsteinMhat μ s_e κ h) ^ 2 - Real.exp (-ρ * h) * (bernsteinXhat μ s_e κ h) ^ 2) -
        Real.exp (-ρ * h) * κ ^ 2 * bernsteinMhat μ s_e κ h * bernsteinXhat μ s_e κ h -
        Real.exp (-ρ * h) * (q * h ^ 2 / r) *
          bernsteinMhat μ s_e κ h * bernsteinXhat μ s_e κ h from
    funext fun _ ↦ by rw [bernsteinEquilibriumPhi_def, exactEquilibriumPhi_def]]
  exact (((continuousOn_id.mul ((hc_M.pow 2).sub
    (continuousOn_const.mul (hc_X.pow 2)))).sub
    (((continuousOn_const.mul (continuousOn_id.pow 2)).mul hc_M).mul hc_X)).sub
    ((continuousOn_const.mul hc_M).mul hc_X))

/-! ### Global `O((γ h)²)` Single-Mode and Uniform `O(h²)` Bernstein Moment Remainders -/

private lemma global_quadratic_of_loc_and_slope {a b δ₀ C₁ S D : ℝ}
    (hδ₀ : 0 < δ₀) (hC₁ : 0 ≤ C₁) (hS : 0 ≤ S) (hD : 0 ≤ D)
    {f : ℝ → ℝ → ℝ → ℝ} {df : ℝ → ℝ}
    (hloc : ∀ κ ∈ Set.Icc a b, ∀ γ ≥ 0, ∀ h ≥ 0, γ * h ≤ δ₀ →
      |f γ κ h - (1 / κ ^ 2 + df κ * γ * h)| ≤ C₁ * (γ * h) ^ 2)
    (hsl : ∀ κ ∈ Set.Icc a b, ∀ γ ≥ 0, ∀ h ≥ 0, |f γ κ h - 1 / κ ^ 2| ≤ S * (γ * h))
    (hdf : ∀ κ ∈ Set.Icc a b, |df κ| ≤ D) :
    ∃ C ≥ 0, ∀ κ ∈ Set.Icc a b, ∀ γ ≥ 0, ∀ h ≥ 0,
      |f γ κ h - (1 / κ ^ 2 + df κ * γ * h)| ≤ C * (γ * h) ^ 2 := by
  refine ⟨max C₁ ((S + D) / δ₀), hC₁.trans (le_max_left _ _), fun κ hκ γ hγ h hh ↦ ?_⟩
  have hu_nn : 0 ≤ γ * h := mul_nonneg hγ hh
  by_cases hu : γ * h ≤ δ₀
  · exact (hloc κ hκ γ hγ h hh hu).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · push Not at hu
    have h1 : γ * h ≤ (γ * h) ^ 2 / δ₀ := by
      rw [le_div_iff₀ hδ₀, sq]; exact mul_le_mul_of_nonneg_left hu.le hu_nn
    calc |f γ κ h - (1 / κ ^ 2 + df κ * γ * h)|
        = |(f γ κ h - 1 / κ ^ 2) - df κ * (γ * h)| := by ring_nf
      _ ≤ |f γ κ h - 1 / κ ^ 2| + |df κ| * (γ * h) := by
          have := abs_sub (f γ κ h - 1 / κ ^ 2) (df κ * (γ * h))
          rwa [abs_mul, abs_of_nonneg hu_nn] at this
      _ ≤ (S + D) * (γ * h) := by
          have := mul_le_mul_of_nonneg_right (hdf κ hκ) hu_nn; linarith [hsl κ hκ γ hγ h hh]
      _ ≤ (S + D) * ((γ * h) ^ 2 / δ₀) := mul_le_mul_of_nonneg_left h1 (add_nonneg hS hD)
      _ = ((S + D) / δ₀) * (γ * h) ^ 2 := by ring
      _ ≤ max C₁ ((S + D) / δ₀) * (γ * h) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- Global `O((γ h)²)` remainder bound for `unitModeM` valid for all `γ ≥ 0` and `h ≥ 0`,
uniformly for `κ ∈ [a, b] ⊂ (0, 2)`. -/
theorem exists_global_unitModeM_quadratic_rem {a b : ℝ} (ha : 0 < a) (hb : b < 2) :
    ∃ C_M ≥ 0, ∀ κ ∈ Set.Icc a b, ∀ γ ≥ 0, ∀ h ≥ 0,
      |unitModeM γ κ h - (1 / κ ^ 2 + unitModeMDeriv κ * γ * h)| ≤ C_M * (γ * h) ^ 2 := by
  have hsub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 2 := fun κ hκ ↦ ⟨ha.trans_le hκ.1, hκ.2.trans_lt hb⟩
  have h2b : 0 < 2 - b := sub_pos.mpr hb
  obtain ⟨SM, hSM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_lemmaRSlopeM.mono hsub)
  obtain ⟨DM, hDM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_unitModeDeriv_Ioo.1.mono hsub)
  refine global_quadratic_of_loc_and_slope (δ₀ := min 1 (a / 4))
    (C₁ := 2 / (a * (2 - b)) + 96 / (a ^ 4 * (2 - b))) (S := max SM 0) (D := max DM 0)
    (lt_min one_pos (by linarith)) (by positivity) (le_max_right _ _) (le_max_right _ _)
    (fun κ hκ γ hγ h hh hu ↦ ?_) (fun κ hκ γ hγ h hh ↦ ?_) (fun κ hκ ↦ ?_)
  · have habs : |γ * h| ≤ min 1 (κ / 4) := by
      rw [abs_of_nonneg (mul_nonneg hγ hh)]
      exact hu.trans (min_le_min_left 1 (by linarith [hκ.1]))
    have hcoef : 2 / (κ * (2 - κ)) + 96 / (κ ^ 4 * (2 - κ)) ≤
        2 / (a * (2 - b)) + 96 / (a ^ 4 * (2 - b)) :=
      add_le_add (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul hκ.1 (by linarith [hκ.2]) h2b.le (hsub hκ).1.le))
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul (pow_le_pow_left₀ ha.le hκ.1 4) (by linarith [hκ.2]) h2b.le (by positivity)))
    rw [show 1 / κ ^ 2 + unitModeMDeriv κ * γ * h = 1 / κ ^ 2 + γ * h * unitModeMDeriv κ by ring]
    exact (abs_unitModeM_sub_linear_le (hsub hκ) habs).trans
      (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
  · exact ((abs_unitModeM_sub_le hγ (hsub hκ) hh).trans (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        ((by simpa [Real.norm_eq_abs] using hSM κ hκ : |lemmaRSlopeM κ| ≤ SM).trans
          (le_max_left _ _))) (mul_nonneg hγ hh))
  · exact (by simpa [Real.norm_eq_abs] using hDM κ hκ : |unitModeMDeriv κ| ≤ DM).trans
      (le_max_left _ _)

/-- Global `O((γ h)²)` remainder bound for `unitModeX` valid for all `γ ≥ 0` and `h ≥ 0`,
uniformly for `κ ∈ [a, b] ⊂ (0, 2)`. -/
theorem exists_global_unitModeX_quadratic_rem {a b : ℝ} (ha : 0 < a) (hb : b < 2) :
    ∃ C_X ≥ 0, ∀ κ ∈ Set.Icc a b, ∀ γ ≥ 0, ∀ h ≥ 0,
      |unitModeX γ κ h - (1 / κ ^ 2 + unitModeXDeriv κ * γ * h)| ≤ C_X * (γ * h) ^ 2 := by
  have hsub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 2 := fun κ hκ ↦ ⟨ha.trans_le hκ.1, hκ.2.trans_lt hb⟩
  have h2b : 0 < 2 - b := sub_pos.mpr hb
  obtain ⟨SX, hSX⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_lemmaRSlopeX.mono hsub)
  obtain ⟨DX, hDX⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_unitModeDeriv_Ioo.2.mono hsub)
  refine global_quadratic_of_loc_and_slope (δ₀ := min 1 (a / 4))
    (C₁ := 2 / (a * (2 - b)) + 96 / (a ^ 4 * (2 - b)) + 48 / a ^ 3)
    (S := max SX 0) (D := max DX 0)
    (lt_min one_pos (by linarith)) (by positivity) (le_max_right _ _) (le_max_right _ _)
    (fun κ hκ γ hγ h hh hu ↦ ?_) (fun κ hκ γ hγ h hh ↦ ?_) (fun κ hκ ↦ ?_)
  · have habs : |γ * h| ≤ min 1 (κ / 4) := by
      rw [abs_of_nonneg (mul_nonneg hγ hh)]
      exact hu.trans (min_le_min_left 1 (by linarith [hκ.1]))
    have hcoef : 2 / (κ * (2 - κ)) + 96 / (κ ^ 4 * (2 - κ)) + 48 / κ ^ 3 ≤
        2 / (a * (2 - b)) + 96 / (a ^ 4 * (2 - b)) + 48 / a ^ 3 :=
      add_le_add (add_le_add (div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul hκ.1 (by linarith [hκ.2]) h2b.le (hsub hκ).1.le))
          (div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul (pow_le_pow_left₀ ha.le hκ.1 4) (by linarith [hκ.2])
              h2b.le (by positivity))))
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ ha.le hκ.1 3))
    rw [show 1 / κ ^ 2 + unitModeXDeriv κ * γ * h = 1 / κ ^ 2 + γ * h * unitModeXDeriv κ by ring]
    exact (abs_unitModeX_sub_linear_le (hsub hκ) habs).trans
      (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
  · exact ((abs_unitModeX_sub_le hγ (hsub hκ) hh).trans (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        ((by simpa [Real.norm_eq_abs] using hSX κ hκ : |lemmaRSlopeX κ| ≤ SX).trans
          (le_max_left _ _))) (mul_nonneg hγ hh))
  · exact (by simpa [Real.norm_eq_abs] using hDX κ hκ : |unitModeXDeriv κ| ≤ DX).trans
      (le_max_left _ _)

/-- For a finite measure on `ℝ≥0`, finite second moment `∫ γ² dμ < ∞` implies finite first moment
`∫ γ dμ < ∞`. -/
theorem integrable_coe_of_sq {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (hM₂ : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ) ^ 2) μ) : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ)) μ :=
  ((integrable_const (1 : ℝ)).add hM₂).mono' NNReal.continuous_coe.aestronglyMeasurable
    (Filter.Eventually.of_forall fun γ ↦ by
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg γ)]
      nlinarith [sq_nonneg ((γ : ℝ) - 1)])

private lemma integral_unitMode_quadratic_rem (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hM₂ : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ) ^ 2) μ) {κ h C : ℝ}
    {u : ℝ → ℝ} {du : ℝ} (hu_int : Integrable (fun γ : ℝ≥0 ↦ u (γ : ℝ)) μ)
    (hbound : ∀ γ : ℝ≥0, |u (γ : ℝ) - (1 / κ ^ 2 + du * (γ : ℝ) * h)| ≤ C * ((γ : ℝ) * h) ^ 2) :
    |(∫ γ : ℝ≥0, u (γ : ℝ) ∂μ) - (μ.real Set.univ * (1 / κ ^ 2) +
        (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * du * h)| ≤ C * (∫ γ : ℝ≥0, (γ : ℝ) ^ 2 ∂μ) * h ^ 2 := by
  have hL := integrable_coe_of_sq hM₂
  have hlin : Integrable (fun γ : ℝ≥0 ↦ 1 / κ ^ 2 + du * (γ : ℝ) * h) μ :=
    (integrable_const _).add (by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hL.const_mul (du * h))
  rw [show (∫ γ : ℝ≥0, u (γ : ℝ) ∂μ) -
      (μ.real Set.univ * (1 / κ ^ 2) + (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * du * h) =
      ∫ γ : ℝ≥0, (u (γ : ℝ) - (1 / κ ^ 2 + du * (γ : ℝ) * h)) ∂μ by
    rw [integral_sub hu_int hlin, integral_add (integrable_const _)
        (by simpa [mul_assoc, mul_left_comm, mul_comm] using hL.const_mul (du * h)),
      integral_const, smul_eq_mul,
      show (∫ γ : ℝ≥0, du * (γ : ℝ) * h ∂μ) = (du * h) * ∫ γ : ℝ≥0, (γ : ℝ) ∂μ by
        rw [← integral_const_mul]; congr 1; ext γ; ring]; ring, ← Real.norm_eq_abs]
  calc ‖∫ γ : ℝ≥0, (u (γ : ℝ) - (1 / κ ^ 2 + du * (γ : ℝ) * h)) ∂μ‖
      ≤ ∫ γ : ℝ≥0, ‖u (γ : ℝ) - (1 / κ ^ 2 + du * (γ : ℝ) * h)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ γ : ℝ≥0, (C * h ^ 2) * (γ : ℝ) ^ 2 ∂μ :=
        integral_mono (hu_int.sub hlin).norm (hM₂.const_mul (C * h ^ 2)) fun γ ↦ by
          rw [Real.norm_eq_abs]; exact (hbound γ).trans_eq (by ring)
    _ = C * (∫ γ : ℝ≥0, (γ : ℝ) ^ 2 ∂μ) * h ^ 2 := by rw [integral_const_mul]; ring

/-- Uniform `O(h²)` remainder bound for `bernsteinMhat` on `[a, b] ⊂ (0, 2)` under finite second
moment `M₂ = ∫ γ² dμ < ∞`. -/
theorem exists_uniform_bernsteinMhat_quadratic_rem (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hM₂ : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ) ^ 2) μ) (s_e : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : b < 2) :
    ∃ C_M ≥ 0, ∀ κ ∈ Set.Icc a b, ∀ h ≥ 0,
      |bernsteinMhat μ s_e κ h - (scalingMomentM (μ.real Set.univ) s_e κ +
          (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * unitModeMDeriv κ * h)| ≤
        C_M * (∫ γ : ℝ≥0, (γ : ℝ) ^ 2 ∂μ) * h ^ 2 := by
  obtain ⟨C_M, hCM, hbound⟩ := exists_global_unitModeM_quadratic_rem ha hb
  refine ⟨C_M, hCM, fun κ hκ h hh ↦ ?_⟩
  have hκ_Ioo : κ ∈ Set.Ioo (0 : ℝ) 2 := ⟨ha.trans_le hκ.1, hκ.2.trans_lt hb⟩
  rw [show bernsteinMhat μ s_e κ h - (scalingMomentM (μ.real Set.univ) s_e κ +
        (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * unitModeMDeriv κ * h) =
      (∫ γ : ℝ≥0, unitModeM (γ : ℝ) κ h ∂μ) - (μ.real Set.univ * (1 / κ ^ 2) +
        (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * unitModeMDeriv κ * h) by
    rw [bernsteinMhat_def, scalingMomentM_def]; ring]
  exact integral_unitMode_quadratic_rem μ hM₂ (u := fun γ ↦ unitModeM γ κ h)
    (du := unitModeMDeriv κ) (integrable_unitMode_nnreal μ hκ_Ioo hh).1
    fun γ ↦ hbound κ hκ (γ : ℝ) γ.2 h hh

/-- Uniform `O(h²)` remainder bound for `bernsteinXhat` on `[a, b] ⊂ (0, 2)` under finite second
moment `M₂ = ∫ γ² dμ < ∞`. -/
theorem exists_uniform_bernsteinXhat_quadratic_rem (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hM₂ : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ) ^ 2) μ) (s_e : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : b < 2) :
    ∃ C_X ≥ 0, ∀ κ ∈ Set.Icc a b, ∀ h ≥ 0,
      |bernsteinXhat μ s_e κ h - (scalingMomentX (μ.real Set.univ) s_e κ +
          (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * unitModeXDeriv κ * h)| ≤
        C_X * (∫ γ : ℝ≥0, (γ : ℝ) ^ 2 ∂μ) * h ^ 2 := by
  obtain ⟨C_X, hCX, hbound⟩ := exists_global_unitModeX_quadratic_rem ha hb
  refine ⟨C_X, hCX, fun κ hκ h hh ↦ ?_⟩
  have hκ_Ioo : κ ∈ Set.Ioo (0 : ℝ) 2 := ⟨ha.trans_le hκ.1, hκ.2.trans_lt hb⟩
  rw [show bernsteinXhat μ s_e κ h - (scalingMomentX (μ.real Set.univ) s_e κ +
        (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * unitModeXDeriv κ * h) =
      (∫ γ : ℝ≥0, unitModeX (γ : ℝ) κ h ∂μ) - (μ.real Set.univ * (1 / κ ^ 2) +
        (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * unitModeXDeriv κ * h) by
    rw [bernsteinXhat_def, scalingMomentX_def, scalingMomentM_def]
    field_simp [hκ_Ioo.1.ne', (sub_pos.mpr hκ_Ioo.2).ne']; ring]
  exact integral_unitMode_quadratic_rem μ hM₂ (u := fun γ ↦ unitModeX γ κ h)
    (du := unitModeXDeriv κ) (integrable_unitMode_nnreal μ hκ_Ioo hh).2
    fun γ ↦ hbound κ hκ (γ : ℝ) γ.2 h hh

/-! ### Local Strict Monotonicity and Uniform `O(h²)` Expansion of `Φ_h` -/

/-- Local strict monotonicity of `bernsteinEquilibriumPhi` in `κ` on a neighborhood
`[χ(σ) - δ, χ(σ) + δ] ⊂ (0, 2)` eventually as `h → 0⁺`. -/
theorem strictMonoOn_bernsteinEquilibriumPhi_eventually
    {ρ q r s_e : ℝ} {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (hC₀ : 0 < μ.real Set.univ) (hse : 0 < s_e) :
    let σ := s_e / μ.real Set.univ
    ∃ δ > 0, Set.Icc (chiOfSigma σ - δ) (chiOfSigma σ + δ) ⊆ Set.Ioo (0 : ℝ) 2 ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ),
        StrictMonoOn (bernsteinEquilibriumPhi ρ q r μ s_e h)
          (Set.Icc (chiOfSigma σ - δ) (chiOfSigma σ + δ)) := by
  intro σ
  set C₀ := μ.real Set.univ; have hσ : 0 < σ := div_pos hse hC₀
  set χ := chiOfSigma σ; have hχ : χ ∈ Set.Ioo (0 : ℝ) 2 := chiOfSigma_mem_Ioo hσ
  let δ₀ : ℝ := min (χ / 2) ((2 - χ) / 2)
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hχ.1) (half_pos (sub_pos.mpr hχ.2))
  set a := χ - δ₀; set b := χ + δ₀
  have hsub₀ : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 2 := fun κ hκ ↦
    ⟨by linarith [hκ.1, hχ.1, min_le_left (χ / 2) ((2 - χ) / 2)],
     by linarith [hκ.2, hχ.2, min_le_right (χ / 2) ((2 - χ) / 2)]⟩
  have ha : 0 < a := (hsub₀ ⟨le_rfl, by linarith⟩).1
  have hb : b < 2 := (hsub₀ ⟨by linarith, le_rfl⟩).2
  obtain ⟨C, _, hCb⟩ := uMode_uniform_const_bound ha hb
  let S : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.Icc a b
  have hS_den : ∀ p ∈ S, ∀ γ : ℝ≥0,
      1 - (1 - p.2) ^ 2 ≠ 0 ∧ 1 - (1 - p.2) * Real.exp (-(γ : ℝ) * p.1) ≠ 0 := fun p hp γ ↦ by
    have hκ := hsub₀ hp.2
    refine ⟨by rw [show 1 - (1 - p.2) ^ 2 = p.2 * (2 - p.2) by ring]
               exact mul_ne_zero hκ.1.ne' (sub_pos.mpr hκ.2).ne', ?_⟩
    rw [show -(γ : ℝ) * p.1 = -((γ : ℝ) * p.1) by ring]
    exact (one_sub_mul_exp_neg_pos hκ (mul_nonneg γ.2 hp.1)).ne'
  have hc_γ : ∀ p ∈ S,
      Continuous (fun γ : ℝ≥0 ↦ uMD (γ : ℝ) p.2 p.1) ∧
      Continuous (fun γ : ℝ≥0 ↦ uXD (γ : ℝ) p.2 p.1) := fun p hp ↦ by
    have hcF : Continuous (fun γ : ℝ≥0 ↦ unitZeroLag ((γ : ℝ) * p.1)) :=
      continuous_unitZeroLag.comp (NNReal.continuous_coe.mul continuous_const)
    have hcG : Continuous (fun γ : ℝ≥0 ↦ unitPosProd ((γ : ℝ) * p.1)) :=
      continuous_unitPosProd.comp (NNReal.continuous_coe.mul continuous_const)
    have hcb : Continuous (fun γ : ℝ≥0 ↦ Real.exp (-(γ : ℝ) * p.1)) :=
      Real.continuous_exp.comp (NNReal.continuous_coe.neg.mul continuous_const)
    have hcq : Continuous (fun γ : ℝ≥0 ↦ 1 - (1 - p.2) * Real.exp (-(γ : ℝ) * p.1)) :=
      continuous_const.sub (continuous_const.mul hcb)
    have hcCr : Continuous (fun γ : ℝ≥0 ↦ unitModeCross (γ : ℝ) p.2 p.1) := by
      rw [show (fun γ : ℝ≥0 ↦ unitModeCross (γ : ℝ) p.2 p.1) =
          fun γ : ℝ≥0 ↦ unitPosProd ((γ : ℝ) * p.1) / (1 - (1 - p.2) * Real.exp (-(γ : ℝ) * p.1))
        from funext fun _ ↦ unitModeCross_eq_unitPosProd]
      exact hcG.div hcq fun γ ↦ (hS_den p hp γ).2
    have hcCD : Continuous (fun γ : ℝ≥0 ↦ uCrossD (γ : ℝ) p.2 p.1) :=
      (hcG.neg.mul hcb).div (hcq.pow 2) fun γ ↦ pow_ne_zero 2 (hS_den p hp γ).2
    have hcM : Continuous (fun γ : ℝ≥0 ↦ uMD (γ : ℝ) p.2 p.1) :=
      (((hcF.mul continuous_const).neg.div_const _).sub (continuous_const.mul hcCr)).add
        (continuous_const.mul hcCD)
    exact ⟨hcM, ((continuous_unitMode_nnreal_of_mem (hsub₀ hp.2) hp.1).1.neg.add
      (continuous_const.mul hcM)).add hcCD⟩
  have hc_int :
      ContinuousOn (fun p : ℝ × ℝ ↦ ∫ γ : ℝ≥0, unitModeM (γ : ℝ) p.2 p.1 ∂μ) S ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ∫ γ : ℝ≥0, unitModeX (γ : ℝ) p.2 p.1 ∂μ) S ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ∫ γ : ℝ≥0, uMD (γ : ℝ) p.2 p.1 ∂μ) S ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ∫ γ : ℝ≥0, uXD (γ : ℝ) p.2 p.1 ∂μ) S := by
    have hc_p : ∀ γ : ℝ≥0,
        ContinuousOn (fun p : ℝ × ℝ ↦ unitModeM (γ : ℝ) p.2 p.1) S ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ unitModeX (γ : ℝ) p.2 p.1) S ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ uMD (γ : ℝ) p.2 p.1) S ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ uXD (γ : ℝ) p.2 p.1) S := fun γ ↦ by
      have hF : ContinuousOn (fun p : ℝ × ℝ ↦ unitZeroLag ((γ : ℝ) * p.1)) S :=
        (continuous_unitZeroLag.comp (continuous_const.mul continuous_fst)).continuousOn
      have hG : ContinuousOn (fun p : ℝ × ℝ ↦ unitPosProd ((γ : ℝ) * p.1)) S :=
        (continuous_unitPosProd.comp (continuous_const.mul continuous_fst)).continuousOn
      have hb' : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-(γ : ℝ) * p.1)) S :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn
      have hd' : ContinuousOn (fun p : ℝ × ℝ ↦ 1 - (1 - p.2) ^ 2) S := by fun_prop
      have hq' : ContinuousOn (fun p : ℝ × ℝ ↦ 1 - (1 - p.2) * Real.exp (-(γ : ℝ) * p.1)) S := by
        fun_prop
      have hCr : ContinuousOn (fun p : ℝ × ℝ ↦ unitModeCross (γ : ℝ) p.2 p.1) S :=
        (hG.div hq' fun p hp ↦ (hS_den p hp γ).2).congr
          fun _ _ ↦ unitModeCross_eq_unitPosProd
      have hM : ContinuousOn (fun p : ℝ × ℝ ↦ unitModeM (γ : ℝ) p.2 p.1) S :=
        ((hF.div hd' fun p hp ↦ (hS_den p hp γ).1).add
          (((continuousOn_const.mul (continuousOn_const.sub continuousOn_snd)).mul hG).div
            (hd'.mul hq') fun p hp ↦ mul_ne_zero (hS_den p hp γ).1 (hS_den p hp γ).2)).congr
          fun p hp ↦ unitModeM_eq_unitZeroLag_unitPosProd (hsub₀ hp.2)
      have hX : ContinuousOn (fun p : ℝ × ℝ ↦ unitModeX (γ : ℝ) p.2 p.1) S :=
        (((continuousOn_const.sub continuousOn_snd).mul hM).add hCr).congr
          fun _ _ ↦ unitModeX_def _ _ _
      have hCD : ContinuousOn (fun p : ℝ × ℝ ↦ uCrossD (γ : ℝ) p.2 p.1) S :=
        (hG.neg.mul hb').div (hq'.pow 2) fun p hp ↦ pow_ne_zero 2 (hS_den p hp γ).2
      have hMD : ContinuousOn (fun p : ℝ × ℝ ↦ uMD (γ : ℝ) p.2 p.1) S :=
        (((hF.mul (continuousOn_const.sub (continuousOn_const.mul continuousOn_snd))).neg.div
            (hd'.pow 2) fun p hp ↦ pow_ne_zero 2 (hS_den p hp γ).1).sub
          (((continuousOn_const.mul (continuousOn_const.add
              ((continuousOn_const.sub continuousOn_snd).pow 2))).div
            (hd'.pow 2) fun p hp ↦ pow_ne_zero 2 (hS_den p hp γ).1).mul hCr)).add
          (((continuousOn_const.mul (continuousOn_const.sub continuousOn_snd)).div hd'
            fun p hp ↦ (hS_den p hp γ).1).mul hCD)
      exact ⟨hM, hX, hMD, (hM.neg.add ((continuousOn_const.sub continuousOn_snd).mul hMD)).add hCD⟩
    refine ⟨continuousOn_of_dominated
        (fun p hp ↦ (continuous_unitMode_nnreal_of_mem (hsub₀ hp.2) hp.1).1.aestronglyMeasurable)
        (fun p hp ↦ Filter.Eventually.of_forall fun γ ↦ by
          rw [Real.norm_eq_abs]; exact (hCb p.2 hp.2 γ γ.2 p.1 hp.1).1)
        (integrable_const C) (Filter.Eventually.of_forall fun γ ↦ (hc_p γ).1),
      continuousOn_of_dominated
        (fun p hp ↦ (continuous_unitMode_nnreal_of_mem (hsub₀ hp.2) hp.1).2.aestronglyMeasurable)
        (fun p hp ↦ Filter.Eventually.of_forall fun γ ↦ by
          rw [Real.norm_eq_abs]; exact (hCb p.2 hp.2 γ γ.2 p.1 hp.1).2.1)
        (integrable_const C) (Filter.Eventually.of_forall fun γ ↦ (hc_p γ).2.1),
      continuousOn_of_dominated (fun p hp ↦ (hc_γ p hp).1.aestronglyMeasurable)
        (fun p hp ↦ Filter.Eventually.of_forall fun γ ↦ by
          rw [Real.norm_eq_abs]; exact (hCb p.2 hp.2 γ γ.2 p.1 hp.1).2.2.1)
        (integrable_const C) (Filter.Eventually.of_forall fun γ ↦ (hc_p γ).2.2.1),
      continuousOn_of_dominated (fun p hp ↦ (hc_γ p hp).2.aestronglyMeasurable)
        (fun p hp ↦ Filter.Eventually.of_forall fun γ ↦ by
          rw [Real.norm_eq_abs]; exact (hCb p.2 hp.2 γ γ.2 p.1 hp.1).2.2.2)
        (integrable_const C) (Filter.Eventually.of_forall fun γ ↦ (hc_p γ).2.2.2)⟩
  let Mfn : ℝ × ℝ → ℝ := fun p ↦ bernsteinMhat μ s_e p.2 p.1
  let Xfn : ℝ × ℝ → ℝ := fun p ↦ bernsteinXhat μ s_e p.2 p.1
  let M'fn : ℝ × ℝ → ℝ := fun p ↦
    (∫ γ : ℝ≥0, uMD (γ : ℝ) p.2 p.1 ∂μ) - s_e * (2 - 2 * p.2) / (p.2 * (2 - p.2)) ^ 2
  let X'fn : ℝ × ℝ → ℝ := fun p ↦
    (∫ γ : ℝ≥0, uXD (γ : ℝ) p.2 p.1 ∂μ) +
      s_e * (-(p.2 * (2 - p.2)) - (1 - p.2) * (2 - 2 * p.2)) / (p.2 * (2 - p.2)) ^ 2
  let dPhi : ℝ × ℝ → ℝ := fun p ↦
    let β := Real.exp (-ρ * p.1)
    (Mfn p ^ 2 - β * Xfn p ^ 2) + p.2 * (2 * Mfn p * M'fn p - β * (2 * Xfn p * X'fn p)) -
      β * (2 * p.2) * Mfn p * Xfn p - β * p.2 ^ 2 * (M'fn p * Xfn p + Mfn p * X'fn p) -
      β * (q * p.1 ^ 2 / r) * (M'fn p * Xfn p + Mfn p * X'fn p)
  have hden2 : ∀ p ∈ S, p.2 * (2 - p.2) ≠ 0 := fun p hp ↦
    mul_ne_zero (hsub₀ hp.2).1.ne' (sub_pos.mpr (hsub₀ hp.2).2).ne'
  have hc_dPhi : ContinuousOn dPhi S := by
    have hcd : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 * (2 - p.2)) S :=
      continuousOn_snd.mul (continuousOn_const.sub continuousOn_snd)
    have hcM : ContinuousOn Mfn S :=
      (hc_int.1.add (continuousOn_const.div hcd hden2)).congr
        fun _ _ ↦ bernsteinMhat_def _ _ _ _
    have hcX : ContinuousOn Xfn S :=
      (hc_int.2.1.add (((continuousOn_const.sub continuousOn_snd).mul continuousOn_const).div
        hcd hden2)).congr fun _ _ ↦ bernsteinXhat_def _ _ _ _
    have hcM' : ContinuousOn M'fn S := hc_int.2.2.1.sub ((continuousOn_const.mul
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_snd))).div (hcd.pow 2)
      fun p hp ↦ pow_ne_zero 2 (hden2 p hp))
    have hcX' : ContinuousOn X'fn S := hc_int.2.2.2.add ((continuousOn_const.mul
      (hcd.neg.sub ((continuousOn_const.sub continuousOn_snd).mul
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_snd))))).div (hcd.pow 2)
      fun p hp ↦ pow_ne_zero 2 (hden2 p hp))
    have hcβ : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-ρ * p.1)) S :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn
    have hcq : ContinuousOn (fun p : ℝ × ℝ ↦ q * p.1 ^ 2 / r) S :=
      ((continuousOn_const.mul (continuousOn_fst.pow 2)).div_const r)
    dsimp [dPhi]
    exact (((((hcM.pow 2).sub (hcβ.mul (hcX.pow 2))).add (continuousOn_snd.mul
      (((continuousOn_const.mul hcM).mul hcM').sub
        (hcβ.mul ((continuousOn_const.mul hcX).mul hcX'))))).sub
      (((hcβ.mul (continuousOn_const.mul continuousOn_snd)).mul hcM).mul hcX)).sub
      ((hcβ.mul (continuousOn_snd.pow 2)).mul ((hcM'.mul hcX).add (hcM.mul hcX')))).sub
      ((hcβ.mul hcq).mul ((hcM'.mul hcX).add (hcM.mul hcX')))
  have hdPhi0 : dPhi (0, χ) = C₀ ^ 2 * normPhiDerivKappa σ χ := by
    have hχ0 := hχ.1.ne'; have h2χ := (sub_pos.mpr hχ.2).ne'
    have huMD0 : ∀ γ : ℝ≥0, uMD (γ : ℝ) χ 0 = -2 / χ ^ 3 := fun γ ↦ by
      rw [uMD, unitModeCross_eq_unitPosProd, uCrossD]
      simp only [mul_zero, Real.exp_zero, unitZeroLag_zero, unitPosProd_zero, mul_one,
        sub_sub_cancel, show 1 - (1 - χ) ^ 2 = χ * (2 - χ) by ring]; field_simp [hχ0, h2χ]; ring
    have huXD0 : ∀ γ : ℝ≥0, uXD (γ : ℝ) χ 0 = -2 / χ ^ 3 := fun γ ↦ by
      rw [uXD, unitModeM_zero_right, huMD0 γ, uCrossD]
      simp only [mul_zero, Real.exp_zero, unitPosProd_zero, mul_one, sub_sub_cancel]
      field_simp [hχ0]; ring
    have hM0 : Mfn (0, χ) = C₀ * normMomentM σ χ := by
      dsimp [Mfn, σ]; rw [bernsteinMhat_def, normMomentM_def]
      simp only [unitModeM_zero_right, integral_const, smul_eq_mul]
      change C₀ * (1 / χ ^ 2) + s_e / (χ * (2 - χ)) = C₀ * (1 / χ ^ 2 + s_e / C₀ / (χ * (2 - χ)))
      field_simp [hC₀.ne']
    have hX0 : Xfn (0, χ) = C₀ * normMomentX σ χ := by
      dsimp [Xfn, σ]; rw [bernsteinXhat_def, normMomentX_def, normMomentM_def]
      simp only [unitModeX_zero_right hχ0, integral_const, smul_eq_mul]
      change C₀ * (1 / χ ^ 2) + (1 - χ) * s_e / (χ * (2 - χ)) =
        C₀ * ((1 - χ) * (1 / χ ^ 2 + s_e / C₀ / (χ * (2 - χ))) + 1 / χ)
      field_simp [hC₀.ne', hχ0, h2χ]; ring
    have hM'0 : M'fn (0, χ) = C₀ * normMomentMDeriv σ χ := by
      dsimp [M'fn, σ]
      rw [show (fun γ : ℝ≥0 ↦ uMD (γ : ℝ) χ 0) = fun _ ↦ -2 / χ ^ 3 from funext huMD0,
        integral_const, smul_eq_mul, normMomentMDeriv_def]
      change C₀ * (-2 / χ ^ 3) - s_e * (2 - 2 * χ) / (χ * (2 - χ)) ^ 2 =
        C₀ * (-2 / χ ^ 3 - s_e / C₀ * (2 - 2 * χ) / (χ * (2 - χ)) ^ 2)
      field_simp [hC₀.ne', hχ0, h2χ]
    have hX'0 : X'fn (0, χ) = C₀ * normMomentXDeriv σ χ := by
      dsimp [X'fn, σ]
      rw [show (fun γ : ℝ≥0 ↦ uXD (γ : ℝ) χ 0) = fun _ ↦ -2 / χ ^ 3 from funext huXD0,
        integral_const, smul_eq_mul, normMomentXDeriv_def, normMomentM_def, normMomentMDeriv_def]
      change C₀ * (-2 / χ ^ 3) +
          s_e * (-(χ * (2 - χ)) - (1 - χ) * (2 - 2 * χ)) / (χ * (2 - χ)) ^ 2 =
        C₀ * (-(1 / χ ^ 2 + s_e / C₀ / (χ * (2 - χ))) +
          (1 - χ) * (-2 / χ ^ 3 - s_e / C₀ * (2 - 2 * χ) / (χ * (2 - χ)) ^ 2) - 1 / χ ^ 2)
      field_simp [hC₀.ne', hχ0, h2χ]; ring
    dsimp [dPhi]; rw [hM0, hX0, hM'0, hX'0, normPhiDerivKappa_def]
    simp only [mul_zero, Real.exp_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, zero_mul, sub_zero]; ring
  have hpos_nhds : ∀ᶠ p in 𝓝[S] (0, χ), 0 < dPhi p :=
    (hc_dPhi (0, χ) ⟨le_rfl, ⟨by linarith, by linarith⟩⟩).eventually (Ioi_mem_nhds (by
      rw [hdPhi0]; exact mul_pos (sq_pos_of_pos hC₀) (normPhiDerivKappa_chiOfSigma_pos hσ)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_nhds
  obtain ⟨ε, hε, hball⟩ := hpos_nhds
  let δ : ℝ := min (ε / 2) δ₀; have hδ : 0 < δ := lt_min (half_pos hε) hδ₀
  have hsub : Set.Icc (χ - δ) (χ + δ) ⊆ Set.Ioo (0 : ℝ) 2 :=
    (Set.Icc_subset_Icc (by linarith [min_le_right (ε / 2) δ₀])
      (by linarith [min_le_right (ε / 2) δ₀])).trans hsub₀
  refine ⟨δ, hδ, hsub, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with h hh
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuousOn_bernsteinEquilibriumPhi ρ q r s_e h μ hh.1.le
      (hsub ⟨le_rfl, by linarith⟩).1 (hsub ⟨by linarith, le_rfl⟩).2) fun κ hκ_int ↦ ?_
  rw [interior_Icc] at hκ_int
  have hκ_ab : κ ∈ Set.Ioo a b :=
    ⟨by linarith [hκ_int.1, min_le_right (ε / 2) δ₀],
     by linarith [hκ_int.2, min_le_right (ε / 2) δ₀]⟩
  have hκ_Ioo := hsub₀ (Set.Ioo_subset_Icc_self hκ_ab)
  have hκ0 := hκ_Ioo.1.ne'; have h2κ := (sub_pos.mpr hκ_Ioo.2).ne'
  have hp_mem : (h, κ) ∈ S := ⟨hh.1.le, Set.Ioo_subset_Icc_self hκ_ab⟩
  have hder_intM := hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds hκ_ab)
    (by filter_upwards [isOpen_Ioo.mem_nhds hκ_ab] with t ht
        exact (continuous_unitMode_nnreal_of_mem
          (hsub₀ (Set.Ioo_subset_Icc_self ht)) hh.1.le).1.aestronglyMeasurable)
    (integrable_unitMode_nnreal μ hκ_Ioo hh.1.le).1 (hc_γ (h, κ) hp_mem).1.aestronglyMeasurable
    (Filter.Eventually.of_forall fun γ t ht ↦ by
      rw [Real.norm_eq_abs]; exact (hCb t (Set.Ioo_subset_Icc_self ht) γ γ.2 h hh.1.le).2.2.1)
    (integrable_const C) (Filter.Eventually.of_forall fun γ t ht ↦
      (hasDerivAt_uMode_kappa (hsub₀ (Set.Ioo_subset_Icc_self ht)) γ.2 hh.1.le).1)
  have hder_intX := hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds hκ_ab)
    (by filter_upwards [isOpen_Ioo.mem_nhds hκ_ab] with t ht
        exact (continuous_unitMode_nnreal_of_mem
          (hsub₀ (Set.Ioo_subset_Icc_self ht)) hh.1.le).2.aestronglyMeasurable)
    (integrable_unitMode_nnreal μ hκ_Ioo hh.1.le).2 (hc_γ (h, κ) hp_mem).2.aestronglyMeasurable
    (Filter.Eventually.of_forall fun γ t ht ↦ by
      rw [Real.norm_eq_abs]; exact (hCb t (Set.Ioo_subset_Icc_self ht) γ γ.2 h hh.1.le).2.2.2)
    (integrable_const C) (Filter.Eventually.of_forall fun γ t ht ↦
      (hasDerivAt_uMode_kappa (hsub₀ (Set.Ioo_subset_Icc_self ht)) γ.2 hh.1.le).2)
  have hden_der : HasDerivAt (fun t : ℝ ↦ t * (2 - t)) (2 - 2 * κ) κ := by
    convert (hasDerivAt_id κ).mul ((hasDerivAt_id κ).const_sub (2 : ℝ)) using 1
    · ext t; simp
    · simp; ring
  have hM_der : HasDerivAt (fun t ↦ bernsteinMhat μ s_e t h) (M'fn (h, κ)) κ := by
    rw [show (fun t ↦ bernsteinMhat μ s_e t h) = fun t ↦ (∫ γ : ℝ≥0, unitModeM (γ : ℝ) t h ∂μ) +
      s_e / (t * (2 - t)) from funext fun t ↦ bernsteinMhat_def _ _ _ _]
    convert hder_intM.2.add ((hasDerivAt_const κ s_e).div hden_der (mul_ne_zero hκ0 h2κ)) using 1
    dsimp [M'fn]; ring
  have hX_der : HasDerivAt (fun t ↦ bernsteinXhat μ s_e t h) (X'fn (h, κ)) κ := by
    rw [show (fun t ↦ bernsteinXhat μ s_e t h) = fun t ↦ (∫ γ : ℝ≥0, unitModeX (γ : ℝ) t h ∂μ) +
      (1 - t) * s_e / (t * (2 - t)) from funext fun t ↦ bernsteinXhat_def _ _ _ _]
    have hnum : HasDerivAt (fun t : ℝ ↦ (1 - t) * s_e) (-s_e) κ := by
      simpa using ((hasDerivAt_id κ).const_sub (1 : ℝ)).mul_const s_e
    convert hder_intX.2.add (hnum.div hden_der (mul_ne_zero hκ0 h2κ)) using 1; dsimp [X'fn]; ring
  have hPhi_der : HasDerivAt (bernsteinEquilibriumPhi ρ q r μ s_e h) (dPhi (h, κ)) κ := by
    rw [show bernsteinEquilibriumPhi ρ q r μ s_e h = fun t ↦
      t * ((bernsteinMhat μ s_e t h) ^ 2 - Real.exp (-ρ * h) * (bernsteinXhat μ s_e t h) ^ 2) -
        Real.exp (-ρ * h) * t ^ 2 * bernsteinMhat μ s_e t h * bernsteinXhat μ s_e t h -
        Real.exp (-ρ * h) * (q * h ^ 2 / r) * bernsteinMhat μ s_e t h * bernsteinXhat μ s_e t h
      from funext fun t ↦ by rw [bernsteinEquilibriumPhi_def, exactEquilibriumPhi_def]]
    have ht1 := (hasDerivAt_id κ).mul
      ((hM_der.pow 2).sub ((hX_der.pow 2).const_mul (Real.exp (-ρ * h))))
    have ht2 := (((hasDerivAt_pow 2 κ).const_mul (Real.exp (-ρ * h))).mul hM_der).mul hX_der
    have ht3 := (hM_der.mul hX_der).const_mul (Real.exp (-ρ * h) * (q * h ^ 2 / r))
    convert (ht1.sub ht2).sub ht3 using 1
    · ext t; simp [Pi.sub_apply, Pi.mul_apply]; ring
    · dsimp [dPhi, Mfn, Xfn]; ring
  rw [hPhi_der.deriv]
  refine hball ?_ hp_mem; rw [Prod.dist_eq]
  exact max_lt (by rw [Real.dist_eq, sub_zero, abs_of_pos hh.1]; linarith [hh.2])
    (by rw [Real.dist_eq]
        have : |κ - χ| ≤ δ := abs_le.mpr ⟨by linarith [hκ_int.1], by linarith [hκ_int.2]⟩
        linarith [min_le_left (ε / 2) δ₀])

/-- First-order `h`-expansion coefficient of the normalized equilibrium function
`Φ_h(κ) / C₀²` at gain `κ`. -/
noncomputable def bernsteinFirstOrderPhiCoeff (σ ρ γ_bar κ : ℝ) : ℝ :=
  let M := normMomentM σ κ; let X := normMomentX σ κ
  ρ * (κ * X ^ 2 + κ ^ 2 * M * X) +
    γ_bar * (2 * κ * M * unitModeMDeriv κ - 2 * κ * X * unitModeXDeriv κ -
      κ ^ 2 * (unitModeMDeriv κ * X + M * unitModeXDeriv κ))

theorem bernsteinFirstOrderPhiCoeff_def (σ ρ γ_bar κ : ℝ) :
    bernsteinFirstOrderPhiCoeff σ ρ γ_bar κ =
      ρ * (κ * normMomentX σ κ ^ 2 + κ ^ 2 * normMomentM σ κ * normMomentX σ κ) +
        γ_bar * (2 * κ * normMomentM σ κ * unitModeMDeriv κ -
          2 * κ * normMomentX σ κ * unitModeXDeriv κ -
          κ ^ 2 * (unitModeMDeriv κ * normMomentX σ κ +
            normMomentM σ κ * unitModeXDeriv κ)) := by rfl

private lemma normBernsteinPhi_poly_rem_bound
    {κ ρ q r h M X m₁ x₁ rM rX rβ B : ℝ}
    (hr : 0 < r) (hκ_le : |κ| ≤ 2) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hB1 : 1 ≤ B)
    (hM_le : |M| ≤ B) (hX_le : |X| ≤ B) (hm₁_le : |m₁| ≤ B) (hx₁_le : |x₁| ≤ B)
    (hρ_le : |ρ| ≤ B) (hrM_le : |rM| ≤ B * h ^ 2) (hrX_le : |rX| ≤ B * h ^ 2)
    (hrβ_le : |rβ| ≤ B ^ 2 * h ^ 2) (hβ_le : |1 - ρ * h + rβ| ≤ 3) :
    let dM := h * m₁ + rM; let dX := h * x₁ + rX; let β := 1 - ρ * h + rβ
    |(κ * ((M + dM) ^ 2 - β * (X + dX) ^ 2) - β * κ ^ 2 * (M + dM) * (X + dX) -
        β * (q * h ^ 2 / r) * (M + dM) * (X + dX)) -
      ((κ * (M ^ 2 - X ^ 2) - κ ^ 2 * M * X) +
        h * (ρ * (κ * X ^ 2 + κ ^ 2 * M * X) +
          (2 * κ * M * m₁ - 2 * κ * X * x₁ - κ ^ 2 * (m₁ * X + M * x₁))))| ≤
      (200 * B ^ 4 + 3 * (|q| / r) * (3 * B) ^ 2) * h ^ 2 := by
  intro dM dX β
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hh_sq : h ^ 2 ≤ h := by simpa [sq] using mul_le_mul_of_nonneg_left hh1 hh0
  have hB2_le : B ^ 2 ≤ B ^ 4 := by
    have h1 : (1 : ℝ) ≤ B ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hB1 2
    exact (mul_one _).symm.trans_le
      ((mul_le_mul_of_nonneg_left h1 (sq_nonneg B)).trans_eq (by ring))
  have hB3_le : B ^ 3 ≤ B ^ 4 :=
    (mul_one _).symm.trans_le
      ((mul_le_mul_of_nonneg_left hB1 (pow_nonneg hB0 3)).trans_eq (by ring))
  have hdM_le : |dM| ≤ 2 * B * h := (abs_add_le (h * m₁) rM).trans (by
    rw [abs_mul, abs_of_nonneg hh0]
    have := mul_le_mul_of_nonneg_left hm₁_le hh0
    have := mul_le_mul_of_nonneg_left hh_sq hB0; linarith)
  have hdX_le : |dX| ≤ 2 * B * h := (abs_add_le (h * x₁) rX).trans (by
    rw [abs_mul, abs_of_nonneg hh0]
    have := mul_le_mul_of_nonneg_left hx₁_le hh0
    have := mul_le_mul_of_nonneg_left hh_sq hB0; linarith)
  have hBh_le : B * h ≤ B := mul_le_of_le_one_right hB0 hh1
  have hMhat_le : |M + dM| ≤ 3 * B := (abs_add_le M dM).trans (by linarith)
  have hXhat_le : |X + dX| ≤ 3 * B := (abs_add_le X dX).trans (by linarith)
  rw [show (κ * ((M + dM) ^ 2 - β * (X + dX) ^ 2) - β * κ ^ 2 * (M + dM) * (X + dX) -
        β * (q * h ^ 2 / r) * (M + dM) * (X + dX)) -
      ((κ * (M ^ 2 - X ^ 2) - κ ^ 2 * M * X) + h * (ρ * (κ * X ^ 2 + κ ^ 2 * M * X) +
          (2 * κ * M * m₁ - 2 * κ * X * x₁ - κ ^ 2 * (m₁ * X + M * x₁)))) =
      (κ * (2 * M * rM + dM ^ 2) - κ * (2 * X * rX + dX ^ 2) +
        κ * ρ * h * (2 * X * dX + dX ^ 2) - κ * rβ * (X + dX) ^ 2 -
        κ ^ 2 * (M * rX + X * rM + dM * dX) + κ ^ 2 * ρ * h * (M * dX + X * dM + dM * dX) -
        κ ^ 2 * rβ * (M + dM) * (X + dX)) - β * (q * h ^ 2 / r) * (M + dM) * (X + dX) by
    dsimp only [dM, dX, β]; ring]
  have hq_term : |β * (q * h ^ 2 / r) * (M + dM) * (X + dX)| ≤
      3 * (|q| / r) * (3 * B) ^ 2 * h ^ 2 := by
    simp only [abs_mul, abs_div, abs_of_nonneg (sq_nonneg h), abs_of_pos hr]
    calc |β| * (|q| * h ^ 2 / r) * |M + dM| * |X + dX|
        ≤ 3 * (|q| * h ^ 2 / r) * (3 * B) * (3 * B) := by gcongr
      _ = 3 * (|q| / r) * (3 * B) ^ 2 * h ^ 2 := by ring
  have h1 : |κ * (2 * M * rM + dM ^ 2)| ≤ 12 * B ^ 2 * h ^ 2 := by
    rw [abs_mul]
    have ha := abs_add_le (2 * M * rM) (dM ^ 2)
    simp only [abs_mul, abs_two, abs_pow] at ha
    have hb : 2 * |M| * |rM| ≤ 2 * B ^ 2 * h ^ 2 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hM_le zero_le_two) hrM_le (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hc : |dM| ^ 2 ≤ 4 * B ^ 2 * h ^ 2 :=
      (pow_le_pow_left₀ (abs_nonneg _) hdM_le 2).trans_eq (by ring)
    exact (mul_le_mul hκ_le (by linarith : |2 * M * rM + dM ^ 2| ≤ 6 * B ^ 2 * h ^ 2)
      (abs_nonneg _) zero_le_two).trans_eq (by ring)
  have h2 : |κ * (2 * X * rX + dX ^ 2)| ≤ 12 * B ^ 2 * h ^ 2 := by
    rw [abs_mul]
    have ha := abs_add_le (2 * X * rX) (dX ^ 2)
    simp only [abs_mul, abs_two, abs_pow] at ha
    have hb : 2 * |X| * |rX| ≤ 2 * B ^ 2 * h ^ 2 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hX_le zero_le_two) hrX_le (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hc : |dX| ^ 2 ≤ 4 * B ^ 2 * h ^ 2 :=
      (pow_le_pow_left₀ (abs_nonneg _) hdX_le 2).trans_eq (by ring)
    exact (mul_le_mul hκ_le (by linarith : |2 * X * rX + dX ^ 2| ≤ 6 * B ^ 2 * h ^ 2)
      (abs_nonneg _) zero_le_two).trans_eq (by ring)
  have h3 : |κ * ρ * h * (2 * X * dX + dX ^ 2)| ≤ 16 * B ^ 3 * h ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hh0]
    have ha := abs_add_le (2 * X * dX) (dX ^ 2); simp only [abs_mul, abs_two, abs_pow] at ha
    have hb : 2 * |X| * |dX| ≤ 4 * B ^ 2 * h :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hX_le zero_le_two) hdX_le (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hc : |dX| ^ 2 ≤ 4 * B ^ 2 * h ^ 2 :=
      (pow_le_pow_left₀ (abs_nonneg _) hdX_le 2).trans_eq (by ring)
    have hd : 4 * B ^ 2 * h ^ 2 ≤ 4 * B ^ 2 * h := mul_le_mul_of_nonneg_left hh_sq (by positivity)
    have : |2 * X * dX + dX ^ 2| ≤ 8 * B ^ 2 * h := by linarith
    calc |κ| * |ρ| * h * |2 * X * dX + dX ^ 2| ≤ 2 * B * h * (8 * B ^ 2 * h) := by gcongr
      _ = 16 * B ^ 3 * h ^ 2 := by ring
  have h4 : |κ * rβ * (X + dX) ^ 2| ≤ 18 * B ^ 4 * h ^ 2 := by
    rw [abs_mul, abs_mul, abs_pow]
    calc |κ| * |rβ| * |X + dX| ^ 2 ≤ 2 * (B ^ 2 * h ^ 2) * (3 * B) ^ 2 := by gcongr
      _ = 18 * B ^ 4 * h ^ 2 := by ring
  have h5 : |κ ^ 2 * (M * rX + X * rM + dM * dX)| ≤ 24 * B ^ 2 * h ^ 2 := by
    rw [abs_mul, abs_pow]
    have ha : |M * rX + X * rM + dM * dX| ≤ |M| * |rX| + |X| * |rM| + |dM| * |dX| := by
      linarith [abs_add_le (M * rX + X * rM) (dM * dX), abs_add_le (M * rX) (X * rM),
        (abs_mul M rX).le, (abs_mul X rM).le, (abs_mul dM dX).le]
    have : |M| * |rX| ≤ B ^ 2 * h ^ 2 :=
      (mul_le_mul hM_le hrX_le (abs_nonneg _) hB0).trans_eq (by ring)
    have : |X| * |rM| ≤ B ^ 2 * h ^ 2 :=
      (mul_le_mul hX_le hrM_le (abs_nonneg _) hB0).trans_eq (by ring)
    have : |dM| * |dX| ≤ 4 * B ^ 2 * h ^ 2 :=
      (mul_le_mul hdM_le hdX_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have : |M * rX + X * rM + dM * dX| ≤ 6 * B ^ 2 * h ^ 2 := by linarith
    calc |κ| ^ 2 * |M * rX + X * rM + dM * dX| ≤ 2 ^ 2 * (6 * B ^ 2 * h ^ 2) := by gcongr
      _ = 24 * B ^ 2 * h ^ 2 := by ring
  have h6 : |κ ^ 2 * ρ * h * (M * dX + X * dM + dM * dX)| ≤ 32 * B ^ 3 * h ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hh0]
    have ha : |M * dX + X * dM + dM * dX| ≤ |M| * |dX| + |X| * |dM| + |dM| * |dX| := by
      linarith [abs_add_le (M * dX + X * dM) (dM * dX), abs_add_le (M * dX) (X * dM),
        (abs_mul M dX).le, (abs_mul X dM).le, (abs_mul dM dX).le]
    have : |M| * |dX| ≤ 2 * B ^ 2 * h :=
      (mul_le_mul hM_le hdX_le (abs_nonneg _) hB0).trans_eq (by ring)
    have : |X| * |dM| ≤ 2 * B ^ 2 * h :=
      (mul_le_mul hX_le hdM_le (abs_nonneg _) hB0).trans_eq (by ring)
    have : |dM| * |dX| ≤ 4 * B ^ 2 * h ^ 2 :=
      (mul_le_mul hdM_le hdX_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have : 4 * B ^ 2 * h ^ 2 ≤ 4 * B ^ 2 * h := mul_le_mul_of_nonneg_left hh_sq (by positivity)
    have : |M * dX + X * dM + dM * dX| ≤ 8 * B ^ 2 * h := by linarith
    calc |κ| ^ 2 * |ρ| * h * |M * dX + X * dM + dM * dX|
        ≤ 2 ^ 2 * B * h * (8 * B ^ 2 * h) := by gcongr
      _ = 32 * B ^ 3 * h ^ 2 := by ring
  have h7' : |κ ^ 2 * rβ * (M + dM) * (X + dX)| ≤ 36 * B ^ 4 * h ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow]
    calc |κ| ^ 2 * |rβ| * |M + dM| * |X + dX|
        ≤ 2 ^ 2 * (B ^ 2 * h ^ 2) * (3 * B) * (3 * B) := by gcongr
      _ = 36 * B ^ 4 * h ^ 2 := by ring
  have hsum7 : ∀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ : ℝ,
      |t₁ - t₂ + t₃ - t₄ - t₅ + t₆ - t₇| ≤ |t₁| + |t₂| + |t₃| + |t₄| + |t₅| + |t₆| + |t₇| :=
    fun t₁ t₂ t₃ t₄ t₅ t₆ t₇ ↦ by
      linarith [abs_sub (t₁ - t₂ + t₃ - t₄ - t₅ + t₆) t₇,
        abs_add_le (t₁ - t₂ + t₃ - t₄ - t₅) t₆, abs_sub (t₁ - t₂ + t₃ - t₄) t₅,
        abs_sub (t₁ - t₂ + t₃) t₄, abs_add_le (t₁ - t₂) t₃, abs_sub t₁ t₂]
  have hB2h : B ^ 2 * h ^ 2 ≤ B ^ 4 * h ^ 2 := mul_le_mul_of_nonneg_right hB2_le (sq_nonneg h)
  have hB3h : B ^ 3 * h ^ 2 ≤ B ^ 4 * h ^ 2 := mul_le_mul_of_nonneg_right hB3_le (sq_nonneg h)
  have hB4h : 0 ≤ B ^ 4 * h ^ 2 := by positivity
  have hmain : |κ * (2 * M * rM + dM ^ 2) - κ * (2 * X * rX + dX ^ 2) +
      κ * ρ * h * (2 * X * dX + dX ^ 2) - κ * rβ * (X + dX) ^ 2 -
      κ ^ 2 * (M * rX + X * rM + dM * dX) + κ ^ 2 * ρ * h * (M * dX + X * dM + dM * dX) -
      κ ^ 2 * rβ * (M + dM) * (X + dX)| ≤ 200 * B ^ 4 * h ^ 2 :=
    (hsum7 _ _ _ _ _ _ _).trans (by linarith)
  exact ((abs_sub _ _).trans (add_le_add hmain hq_term)).trans_eq (by ring)

/-- Uniform `O(h²)` expansion of `bernsteinEquilibriumPhi ρ q r μ s_e h κ / C₀²` on any compact
subinterval `[a, b] ⊂ (0, 2)` under finite second moment `∫ γ² dμ < ∞`. -/
theorem exists_bernsteinPhi_quadratic_rem
    {ρ q r s_e a b : ℝ} {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (hC₀ : 0 < μ.real Set.univ) (hM₂ : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ) ^ 2) μ)
    (hρ : 0 ≤ ρ) (hr : 0 < r) (ha : 0 < a) (hb : b < 2) :
    let C₀ := μ.real Set.univ; let σ := s_e / C₀
    let γ_bar := (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) / C₀
    ∃ h₀ > 0, ∃ C_Δ ≥ 0, ∀ κ ∈ Set.Icc a b, ∀ h ∈ Set.Icc (0 : ℝ) h₀,
      |bernsteinEquilibriumPhi ρ q r μ s_e h κ / C₀ ^ 2 -
        (normLimitPhi σ κ + h * bernsteinFirstOrderPhiCoeff σ ρ γ_bar κ)| ≤ C_Δ * h ^ 2 := by
  intro C₀ σ γ_bar
  have hsub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 2 := fun κ hκ ↦ ⟨ha.trans_le hκ.1, hκ.2.trans_lt hb⟩
  obtain ⟨C_M, hCM, hM_quad⟩ := exists_uniform_bernsteinMhat_quadratic_rem μ hM₂ s_e ha hb
  obtain ⟨C_X, _, hX_quad⟩ := exists_uniform_bernsteinXhat_quadratic_rem μ hM₂ s_e ha hb
  let M₂ : ℝ := ∫ γ : ℝ≥0, (γ : ℝ) ^ 2 ∂μ
  have hM2_nn : 0 ≤ M₂ := integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨BM, hBM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun κ hκ ↦ (hasDerivAt_normMomentM (σ := σ) (hsub hκ)).continuousAt.continuousWithinAt)
  obtain ⟨BX, hBX⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun κ hκ ↦ (hasDerivAt_normMomentX (σ := σ) (hsub hκ)).continuousAt.continuousWithinAt)
  obtain ⟨BM1, hBM1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_unitModeDeriv_Ioo.1.mono hsub)
  obtain ⟨BX1, hBX1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_unitModeDeriv_Ioo.2.mono hsub)
  let C_mx : ℝ := max C_M C_X * M₂ / C₀
  let B : ℝ := max |BM| (max |BX| (max (|γ_bar| * |BM1|)
    (max (|γ_bar| * |BX1|) (max C_mx (max |ρ| 1)))))
  have hB1 : 1 ≤ B :=
    le_max_of_le_right <| le_max_of_le_right <| le_max_of_le_right <|
      le_max_of_le_right <| le_max_of_le_right <| le_max_right _ _
  let C_Δ : ℝ := 200 * B ^ 4 + 3 * (|q| / r) * (3 * B) ^ 2
  let h₀ : ℝ := min 1 (1 / (|ρ| + 1))
  refine ⟨h₀, lt_min one_pos (div_pos one_pos (by positivity)), C_Δ,
    by dsimp [C_Δ]; positivity, fun κ hκ h hh ↦ ?_⟩
  have hκ_Ioo := hsub hκ; have hh1 : h ≤ 1 := hh.2.trans (min_le_left _ _)
  have hρh : |-(ρ * h)| ≤ 1 := by
    rw [abs_neg, abs_mul, abs_of_nonneg hh.1]
    calc |ρ| * h ≤ (|ρ| + 1) * (1 / (|ρ| + 1)) :=
          mul_le_mul (by linarith) (hh.2.trans (min_le_right _ _)) hh.1 (by positivity)
      _ = 1 := by field_simp [(by positivity : |ρ| + 1 ≠ 0)]
  set M := normMomentM σ κ; set X := normMomentX σ κ
  set m₁ := γ_bar * unitModeMDeriv κ; set x₁ := γ_bar * unitModeXDeriv κ
  set rM := bernsteinMhat μ s_e κ h / C₀ - (M + h * m₁)
  set rX := bernsteinXhat μ s_e κ h / C₀ - (X + h * x₁)
  set rβ := Real.exp (-ρ * h) - (1 - ρ * h)
  have hM_le : |M| ≤ B :=
    ((by simpa [Real.norm_eq_abs] using hBM κ hκ : |M| ≤ BM).trans (le_abs_self _)).trans
      (le_max_left _ _)
  have hX_le : |X| ≤ B :=
    ((by simpa [Real.norm_eq_abs] using hBX κ hκ : |X| ≤ BX).trans (le_abs_self _)).trans
      (le_max_of_le_right (le_max_left _ _))
  have hm₁_le : |m₁| ≤ B := by
    have h1 : |unitModeMDeriv κ| ≤ |BM1| :=
      (by simpa [Real.norm_eq_abs] using hBM1 κ hκ : |unitModeMDeriv κ| ≤ BM1).trans
        (le_abs_self _)
    exact (by rw [show m₁ = γ_bar * unitModeMDeriv κ from rfl, abs_mul]
              exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _) : |m₁| ≤ |γ_bar| * |BM1|).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hx₁_le : |x₁| ≤ B := by
    have h1 : |unitModeXDeriv κ| ≤ |BX1| :=
      (by simpa [Real.norm_eq_abs] using hBX1 κ hκ : |unitModeXDeriv κ| ≤ BX1).trans
        (le_abs_self _)
    exact (by rw [show x₁ = γ_bar * unitModeXDeriv κ from rfl, abs_mul]
              exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _) : |x₁| ≤ |γ_bar| * |BX1|).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
  have hCmx_le : C_mx ≤ B := le_max_of_le_right <| le_max_of_le_right <|
    le_max_of_le_right <| le_max_of_le_right <| le_max_left _ _
  have hρ_le : |ρ| ≤ B := le_max_of_le_right <| le_max_of_le_right <|
    le_max_of_le_right <| le_max_of_le_right <| le_max_of_le_right <| le_max_left _ _
  have hrM_le : |rM| ≤ B * h ^ 2 := by
    rw [show rM = (bernsteinMhat μ s_e κ h -
        (scalingMomentM C₀ s_e κ + (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * unitModeMDeriv κ * h)) / C₀ by
      dsimp only [rM, M, m₁, γ_bar, σ]; rw [scalingMomentM_eq_mul_normMomentM hC₀.ne']
      dsimp only [C₀]; field_simp [hC₀.ne'], abs_div, abs_of_pos hC₀]
    exact (div_le_div_of_nonneg_right (hM_quad κ hκ h hh.1) hC₀.le).trans
      (((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hM2_nn) (sq_nonneg h)) hC₀.le).trans_eq
        (by dsimp [C_mx]; ring)).trans (mul_le_mul_of_nonneg_right hCmx_le (sq_nonneg h)))
  have hrX_le : |rX| ≤ B * h ^ 2 := by
    rw [show rX = (bernsteinXhat μ s_e κ h -
        (scalingMomentX C₀ s_e κ + (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * unitModeXDeriv κ * h)) / C₀ by
      dsimp only [rX, X, x₁, γ_bar, σ]; rw [scalingMomentX_eq_mul_normMomentX hC₀.ne']
      dsimp only [C₀]; field_simp [hC₀.ne'], abs_div, abs_of_pos hC₀]
    exact (div_le_div_of_nonneg_right (hX_quad κ hκ h hh.1) hC₀.le).trans
      (((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hM2_nn) (sq_nonneg h)) hC₀.le).trans_eq
        (by dsimp [C_mx]; ring)).trans (mul_le_mul_of_nonneg_right hCmx_le (sq_nonneg h)))
  have hrβ_le : |rβ| ≤ B ^ 2 * h ^ 2 :=
    ((show |rβ| ≤ ρ ^ 2 * h ^ 2 by
      rw [show rβ = Real.exp (-(ρ * h)) - 1 - -(ρ * h) by
        dsimp [rβ]; rw [show -ρ * h = -(ρ * h) by ring]; ring]
      simpa [neg_sq, mul_pow] using Real.abs_exp_sub_one_sub_id_le hρh).trans
      (mul_le_mul_of_nonneg_right
        (by rw [← sq_abs ρ]; exact pow_le_pow_left₀ (abs_nonneg _) hρ_le 2) (sq_nonneg h)))
  have hβ_eq : 1 - ρ * h + rβ = Real.exp (-ρ * h) := by dsimp [rβ]; ring
  have hpoly := normBernsteinPhi_poly_rem_bound (q := q) hr
    (by rw [abs_of_pos hκ_Ioo.1]; exact hκ_Ioo.2.le) hh.1 hh1 hB1 hM_le hX_le hm₁_le hx₁_le
    hρ_le hrM_le hrX_le hrβ_le (by
      rw [hβ_eq, abs_of_pos (Real.exp_pos _)]
      linarith [Real.exp_le_one_iff.mpr (by nlinarith [hρ, hh.1] : -ρ * h ≤ 0)])
  dsimp only at hpoly
  rw [show bernsteinEquilibriumPhi ρ q r μ s_e h κ / C₀ ^ 2 -
      (normLimitPhi σ κ + h * bernsteinFirstOrderPhiCoeff σ ρ γ_bar κ) =
      (κ * ((M + (h * m₁ + rM)) ^ 2 - (1 - ρ * h + rβ) * (X + (h * x₁ + rX)) ^ 2) -
        (1 - ρ * h + rβ) * κ ^ 2 * (M + (h * m₁ + rM)) * (X + (h * x₁ + rX)) -
        (1 - ρ * h + rβ) * (q * h ^ 2 / r) * (M + (h * m₁ + rM)) * (X + (h * x₁ + rX))) -
      ((κ * (M ^ 2 - X ^ 2) - κ ^ 2 * M * X) +
        h * (ρ * (κ * X ^ 2 + κ ^ 2 * M * X) +
          (2 * κ * M * m₁ - 2 * κ * X * x₁ - κ ^ 2 * (m₁ * X + M * x₁)))) by
    rw [bernsteinEquilibriumPhi_def, exactEquilibriumPhi_def, normLimitPhi_eq,
      bernsteinFirstOrderPhiCoeff_def, hβ_eq,
      show M + (h * m₁ + rM) = bernsteinMhat μ s_e κ h / C₀ by dsimp [rM]; ring,
      show X + (h * x₁ + rX) = bernsteinXhat μ s_e κ h / C₀ by dsimp [rX]; ring]
    dsimp only [M, X, m₁, x₁]; field_simp [hC₀.ne']]
  exact hpoly

end Papers.arxiv_2608_07228

end
