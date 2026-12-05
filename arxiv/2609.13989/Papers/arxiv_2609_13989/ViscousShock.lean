module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Lilu Sahu, "Well-posedness
   for a class of $n\times n$ hyperbolic systems and shock stability for the viscous
   approximation", arXiv:2609.13989, https://arxiv.org/abs/2609.13989. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_13989.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Existence and Uniqueness of Viscous Shock Profiles and Weighted Poincaré Inequality

Formalization of Section 5.1 of Rahul Barthwal & Lilu Sahu (2026), *"Well-posedness for a class
of $n\times n$ hyperbolic systems and shock stability for the viscous approximation"*,
`arXiv:2609.13989`:
1. Lemma 5.2 (`lem:existenceofviscouswave`): existence, strict antitonicity, $C^\infty$
   regularity, $\pm\infty$ limits, Rankine–Hugoniot ODEs, uniqueness up to translation, and
   state-space reconstruction `(5.3)`.
2. Kang–Vasseur weighted Poincaré inequality on $[0, 1]$ (`\cite{MR4195742}`, Lemma 2.9, `(5.9)`),
   its $C^1([0, 1])$ specialization, and sharpness for $g(z) = z - 1/2$.

## Main declarations

- `Papers.arxiv_2609_13989.fluxF1`, `viscosityB`, `shockSpeedRH`, `shockODEField`, `shockPhase`
- `Papers.arxiv_2609_13989.viscousWaveProfile`, `viscousWaveProfile_ode_first`,
  `viscousWaveProfile_ode_second`, `tendsto_viscousWaveProfile_atBot`,
  `tendsto_viscousWaveProfile_atTop`, `viscousWaveProfile_unique_up_to_shift`,
  `reconstructState_viscousWaveProfile_mem_stateSpaceU`
- `Papers.arxiv_2609_13989.weighted_poincare_zero_one`,
  `weighted_poincare_zero_one_of_contDiffOn_Icc`, `weighted_poincare_zero_one_sharp`

## Source correspondence

- `main.tex`: `(5.3)` (lines 2149-2153),
  `lem:existenceofviscouswave` (lines 2178-2187), `\cite{MR4195742}` Lemma 2.9 (lines 2192-2197).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level findings.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_13989

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-! ### 1. Autonomous Shock Vector Field and Separation-of-Variables Phase Integral -/

section ShockPhaseIntegral

/-- Scalar flux $f_1(w) = w^{k+1}$ from `(5.2)`. -/
def fluxF1 (k w : ℝ) : ℝ := w ^ (k + 1)

@[simp] theorem fluxF1_apply (k w : ℝ) : fluxF1 k w = w ^ (k + 1) := by simp [fluxF1]

/-- Nonlinear scalar diffusion $B(w) = \frac{k}{k+1} w^{k+1}$ from `(5.2)`. -/
def viscosityB (k w : ℝ) : ℝ := (k / (k + 1)) * w ^ (k + 1)

@[simp] theorem viscosityB_apply (k w : ℝ) :
    viscosityB k w = (k / (k + 1)) * w ^ (k + 1) := by simp [viscosityB]

/-- Rankine–Hugoniot shock speed $\sigma = \frac{f_1(W_-) - f_1(W_+)}{W_- - W_+}$. -/
def shockSpeedRH (k W_minus W_plus : ℝ) : ℝ :=
  (fluxF1 k W_minus - fluxF1 k W_plus) / (W_minus - W_plus)

@[simp] theorem shockSpeedRH_apply (k W_minus W_plus : ℝ) :
    shockSpeedRH k W_minus W_plus = (fluxF1 k W_minus - fluxF1 k W_plus) / (W_minus - W_plus) :=
  by simp [shockSpeedRH]

/-- Autonomous first-order viscous shock ODE vector field. -/
def shockODEField (k ε W_minus W_plus w : ℝ) : ℝ :=
  (fluxF1 k w - fluxF1 k W_minus - shockSpeedRH k W_minus W_plus * (w - W_minus)) /
    (ε * k * w ^ k)

@[simp] theorem shockODEField_apply (k ε W_minus W_plus w : ℝ) :
    shockODEField k ε W_minus W_plus w = (fluxF1 k w - fluxF1 k W_minus -
      shockSpeedRH k W_minus W_plus * (w - W_minus)) / (ε * k * w ^ k) := by simp [shockODEField]

private lemma contDiffOn_rpow_Ioi {n : ℕ∞ω} (p : ℝ) :
    ContDiffOn ℝ n (fun w : ℝ ↦ w ^ p) (Ioi 0) :=
  contDiffOn_id.rpow_const_of_ne fun _ hw ↦ ne_of_gt hw

/-- Derivative of `fluxF1 k` on `(0, ∞)`. -/
theorem hasDerivAt_fluxF1 {k w : ℝ} (hw : 0 < w) : HasDerivAt (fluxF1 k) ((k + 1) * w ^ k) w := by
  rw [show fluxF1 k = fun x : ℝ ↦ x ^ (k + 1) from funext (fluxF1_apply k)]
  simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := k + 1) (Or.inl hw.ne')

/-- Derivative of `viscosityB k` on `(0, ∞)`. -/
theorem hasDerivAt_viscosityB {k w : ℝ} (hk : 0 < k) (hw : 0 < w) :
    HasDerivAt (viscosityB k) (k * w ^ k) w := by
  rw [show viscosityB k = fun x : ℝ ↦ (k / (k + 1)) * fluxF1 k x by ext x; simp]
  have hval : (k / (k + 1)) * ((k + 1) * w ^ k) = k * w ^ k := by
    field_simp [(by linarith : k + 1 ≠ 0)]
  exact hval ▸ (hasDerivAt_fluxF1 hw).const_mul (k / (k + 1))

/-- Strict convexity of `fluxF1 k` on `[0, ∞)` when `k > 0`. -/
theorem strictConvexOn_fluxF1 {k : ℝ} (hk : 0 < k) : StrictConvexOn ℝ (Ici 0) (fluxF1 k) := by
  rw [show fluxF1 k = fun x : ℝ ↦ x ^ (k + 1) from funext (fluxF1_apply k)]
  exact strictConvexOn_rpow (by linarith : 1 < k + 1)

/-- Strict monotonicity of `fluxF1 k` on `(0, ∞)` when `k > 0`. -/
theorem strictMonoOn_fluxF1 {k : ℝ} (hk : 0 < k) : StrictMonoOn (fluxF1 k) (Ioi 0) :=
  fun _ hx _ _ hxy ↦ by simp only [fluxF1_apply]; exact Real.rpow_lt_rpow hx.le hxy (by linarith)

/-- Strict positivity of `shockSpeedRH` for `k > 0` and `0 < W_plus < W_minus`. -/
theorem shockSpeedRH_pos {k W_minus W_plus : ℝ} (hk : 0 < k) (hWp : 0 < W_plus)
    (hWm : W_plus < W_minus) : 0 < shockSpeedRH k W_minus W_plus :=
  div_pos (sub_pos.mpr (strictMonoOn_fluxF1 hk hWp (hWp.trans hWm) hWm)) (sub_pos.mpr hWm)

/-- Smoothness of `shockODEField` on `(0, ∞)`. -/
theorem contDiffOn_shockODEField (k ε W_minus W_plus : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (shockODEField k ε W_minus W_plus) (Ioi 0) := by
  have hnum : ContDiffOn ℝ n (fun w ↦ fluxF1 k w - fluxF1 k W_minus -
      shockSpeedRH k W_minus W_plus * (w - W_minus)) (Ioi 0) :=
    ((contDiffOn_rpow_Ioi (k + 1)).sub contDiffOn_const).sub
      (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const))
  rcases eq_or_ne (ε * k) 0 with hek | hek
  · rw [show shockODEField k ε W_minus W_plus = fun _ ↦ 0 by ext w; simp [hek]]
    exact contDiffOn_const
  · exact (hnum.div (contDiffOn_const.mul (contDiffOn_rpow_Ioi k)) fun _ hw ↦
      mul_ne_zero hek (Real.rpow_pos_of_pos hw k).ne').congr fun _ _ ↦ rfl

/-- Strict negativity of `shockODEField` on `(W_plus, W_minus)`. -/
theorem shockODEField_neg {k ε W_minus W_plus w : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hw : w ∈ Ioo W_plus W_minus) : shockODEField k ε W_minus W_plus w < 0 := by
  have hWm := hw.1.trans hw.2; have hw_pos := hWp.trans hw.1
  have hsec := (strictConvexOn_fluxF1 hk).secant_strict_mono
    hWp.le hw_pos.le (hWp.trans hWm).le hw.1.ne' hWm.ne' hw.2
  rw [div_lt_div_iff₀ (sub_pos.mpr hw.1) (sub_pos.mpr hWm)] at hsec
  have hmul : shockSpeedRH k W_minus W_plus * (W_minus - W_plus) =
      fluxF1 k W_minus - fluxF1 k W_plus := by
    rw [shockSpeedRH_apply, div_mul_cancel₀ _ (sub_pos.mpr hWm).ne']
  have hnum_neg : fluxF1 k w - fluxF1 k W_minus -
      shockSpeedRH k W_minus W_plus * (w - W_minus) < 0 := by
    have hlin : (fluxF1 k w - fluxF1 k W_minus) * (W_minus - W_plus) <
        (fluxF1 k W_minus - fluxF1 k W_plus) * (w - W_minus) := by nlinarith
    rw [← hmul] at hlin; nlinarith [sub_pos.mpr hWm]
  exact div_neg_of_neg_of_pos hnum_neg (mul_pos (mul_pos hε hk) (Real.rpow_pos_of_pos hw_pos k))

/-- Separation-of-variables phase integral $\Phi(w)$. -/
def shockPhase (k ε W_minus W_plus w : ℝ) : ℝ :=
  ∫ s in (W_minus + W_plus) / 2..w, (shockODEField k ε W_minus W_plus s)⁻¹

theorem shockPhase_apply (k ε W_minus W_plus w : ℝ) : shockPhase k ε W_minus W_plus w =
    ∫ s in (W_minus + W_plus) / 2..w, (shockODEField k ε W_minus W_plus s)⁻¹ := by
  simp [shockPhase]

/-- Midpoint normalization $\Phi((W_- + W_+)/2) = 0$. -/
theorem shockPhase_midpoint (k ε W_minus W_plus : ℝ) :
    shockPhase k ε W_minus W_plus ((W_minus + W_plus) / 2) = 0 := by simp [shockPhase_apply]

private lemma midpoint_mem_Ioo {W_minus W_plus : ℝ} (hWm : W_plus < W_minus) :
    (W_minus + W_plus) / 2 ∈ Ioo W_plus W_minus := ⟨by linarith, by linarith⟩

private lemma contDiffOn_inv_shockODEField {k ε W_plus : ℝ} (W_minus : ℝ)
    (hk : 0 < k) (hε : 0 < ε) (hWp : 0 < W_plus) {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun s ↦ (shockODEField k ε W_minus W_plus s)⁻¹) (Ioo W_plus W_minus) :=
  ((contDiffOn_shockODEField k ε W_minus W_plus).mono
    fun _ (hs : _ ∈ Ioo W_plus W_minus) ↦ hWp.trans hs.1).inv
    fun _ hs ↦ (shockODEField_neg hk hε hWp hs).ne

/-- Strict derivative $\Phi'(w) = (\mathrm{shockODEField}(w))^{-1}$ on `(W_plus, W_minus)`. -/
theorem hasStrictDerivAt_shockPhase {k ε W_minus W_plus w : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hw : w ∈ Ioo W_plus W_minus) :
    HasStrictDerivAt (shockPhase k ε W_minus W_plus)
      (shockODEField k ε W_minus W_plus w)⁻¹ w := by
  rw [show shockPhase k ε W_minus W_plus = fun x ↦ ∫ s in (W_minus + W_plus) / 2..x,
      (shockODEField k ε W_minus W_plus s)⁻¹ from funext (shockPhase_apply k ε W_minus W_plus)]
  have hcont := (contDiffOn_inv_shockODEField W_minus hk hε hWp (n := 0)).continuousOn
  have hsub := (convex_Ioo W_plus W_minus).ordConnected.uIcc_subset
    (midpoint_mem_Ioo (hw.1.trans hw.2)) hw
  have hsm := nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds hw.1 hw.2) ▸
    hcont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Ioo w
  exact intervalIntegral.integral_hasStrictDerivAt_right (hcont.mono hsub).intervalIntegrable hsm
    (hcont.continuousAt (Ioo_mem_nhds hw.1 hw.2))

/-- Pointwise derivative of `shockPhase` on `(W_plus, W_minus)`. -/
theorem hasDerivAt_shockPhase {k ε W_minus W_plus w : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hw : w ∈ Ioo W_plus W_minus) :
    HasDerivAt (shockPhase k ε W_minus W_plus) (shockODEField k ε W_minus W_plus w)⁻¹ w :=
  (hasStrictDerivAt_shockPhase hk hε hWp hw).hasDerivAt

/-- Pointwise `deriv` formula for `shockPhase` on `(W_plus, W_minus)`. -/
theorem deriv_shockPhase {k ε W_minus W_plus w : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hw : w ∈ Ioo W_plus W_minus) :
    deriv (shockPhase k ε W_minus W_plus) w = (shockODEField k ε W_minus W_plus w)⁻¹ :=
  (hasDerivAt_shockPhase hk hε hWp hw).deriv

/-- Smoothness $\Phi \in C^\infty((W_+, W_-))$. -/
theorem contDiffOn_shockPhase {k ε W_plus : ℝ} (W_minus : ℝ) (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) : ContDiffOn ℝ ∞ (shockPhase k ε W_minus W_plus) (Ioo W_plus W_minus) := by
  rw [contDiffOn_infty]; intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr fun w hw ↦
      (hasDerivAt_shockPhase hk hε hWp hw).continuousAt.continuousWithinAt
  | succ n _ =>
    rw [Nat.cast_add_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun w hw ↦ (hasDerivAt_shockPhase hk hε hWp hw).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, (contDiffOn_inv_shockODEField W_minus hk hε hWp (n := n)).congr
        fun w hw ↦ deriv_shockPhase hk hε hWp hw⟩

/-- Strict antitonicity of `shockPhase` on `(W_plus, W_minus)`. -/
theorem strictAntiOn_shockPhase {k ε W_plus : ℝ} (W_minus : ℝ) (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) : StrictAntiOn (shockPhase k ε W_minus W_plus) (Ioo W_plus W_minus) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo W_plus W_minus)
    (contDiffOn_shockPhase W_minus hk hε hWp).continuousOn ?_
  rw [interior_Ioo]; intro w hw; rw [deriv_shockPhase hk hε hWp hw]
  exact inv_lt_zero.mpr (shockODEField_neg hk hε hWp hw)

private lemma neg_shockODEField_le_of_num_le {k ε W_minus W_plus s M : ℝ} (hk : 0 < k)
    (hε : 0 < ε) (hWp : 0 < W_plus) (hs : s ∈ Ioo W_plus W_minus)
    (hnum : -(fluxF1 k s - fluxF1 k W_minus - shockSpeedRH k W_minus W_plus * (s - W_minus)) ≤ M) :
    -shockODEField k ε W_minus W_plus s ≤ M / (ε * k * W_plus ^ k) := by
  have hden := mul_pos (mul_pos hε hk) (Real.rpow_pos_of_pos (hWp.trans hs.1) k)
  have hneg := shockODEField_neg hk hε hWp hs; rw [shockODEField_apply] at hneg
  have hnum_pos : 0 < -(fluxF1 k s - fluxF1 k W_minus -
      shockSpeedRH k W_minus W_plus * (s - W_minus)) :=
    neg_pos.mpr ((div_neg_iff.mp hneg).resolve_left fun h ↦ by linarith [h.2, hden]).1
  have hWp_den := mul_pos (mul_pos hε hk) (Real.rpow_pos_of_pos hWp k)
  have hden_le := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hWp.le hs.1.le hk.le)
    (mul_pos hε hk).le
  rw [shockODEField_apply, ← neg_div]
  exact (div_le_div_of_nonneg_left hnum_pos.le hWp_den hden_le).trans
    (div_le_div_of_nonneg_right hnum hWp_den.le)

private lemma neg_shockODEField_le_left {k ε W_minus W_plus s : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hs : s ∈ Ioo W_plus W_minus) : -shockODEField k ε W_minus W_plus s ≤
      ((k + 1) * W_minus ^ k / (ε * k * W_plus ^ k)) * (W_minus - s) := by
  have hs_pos := hWp.trans hs.1; have hσ := shockSpeedRH_pos hk hWp (hs.1.trans hs.2)
  have hcont : ContinuousOn (fluxF1 k) (Icc s W_minus) := fun x hx ↦
    (hasDerivAt_fluxF1 (lt_of_lt_of_le hs_pos hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fluxF1 k) (fun x ↦ (k + 1) * x ^ k)
    hs.2 hcont fun x hx ↦ hasDerivAt_fluxF1 (hs_pos.trans hx.1)
  have hpow_le := Real.rpow_le_rpow (hs_pos.trans hc.1).le hc.2.le hk.le
  rw [eq_div_iff (sub_pos.mpr hs.2).ne'] at hslope
  have hdiff : fluxF1 k W_minus - fluxF1 k s ≤ (k + 1) * W_minus ^ k * (W_minus - s) := by
    nlinarith [mul_le_mul_of_nonneg_left hpow_le (by linarith : 0 ≤ k + 1), sub_pos.mpr hs.2]
  have hnum : -(fluxF1 k s - fluxF1 k W_minus - shockSpeedRH k W_minus W_plus * (s - W_minus)) ≤
      (k + 1) * W_minus ^ k * (W_minus - s) := by linarith [mul_nonneg hσ.le (sub_pos.mpr hs.2).le]
  simpa [div_mul_eq_mul_div] using neg_shockODEField_le_of_num_le hk hε hWp hs hnum

private lemma neg_shockODEField_le_right {k ε W_minus W_plus s : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hs : s ∈ Ioo W_plus W_minus) : -shockODEField k ε W_minus W_plus s ≤
      (shockSpeedRH k W_minus W_plus / (ε * k * W_plus ^ k)) * (s - W_plus) := by
  have hWm := hs.1.trans hs.2; have hf_lt := strictMonoOn_fluxF1 hk hWp (hWp.trans hs.1) hs.1
  have hmul : shockSpeedRH k W_minus W_plus * (W_minus - W_plus) =
      fluxF1 k W_minus - fluxF1 k W_plus := by
    rw [shockSpeedRH_apply, div_mul_cancel₀ _ (sub_pos.mpr hWm).ne']
  have hnum : -(fluxF1 k s - fluxF1 k W_minus - shockSpeedRH k W_minus W_plus * (s - W_minus)) ≤
      shockSpeedRH k W_minus W_plus * (s - W_plus) := by linarith
  simpa [div_mul_eq_mul_div] using neg_shockODEField_le_of_num_le hk hε hWp hs hnum

private lemma le_inv_mul_log_div_iff {c d₀ d y : ℝ} (hc : 0 < c) (hd₀ : 0 < d₀) (hd : 0 < d) :
    y ≤ c⁻¹ * Real.log (d₀ / d) ↔ d ≤ d₀ * Real.exp (-c * y) := by
  rw [← mul_le_mul_iff_right₀ hc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul,
    Real.le_log_iff_exp_le (div_pos hd₀ hd), le_div_iff₀ hd, mul_comm (Real.exp _),
    ← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, neg_mul]

/-- Left-state endpoint divergence $\lim_{w \uparrow W_-} \Phi(w) = -\infty$. -/
theorem tendsto_shockPhase_left {k ε W_minus W_plus : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) :
    Tendsto (shockPhase k ε W_minus W_plus) (𝓝[<] W_minus) atBot := by
  let w_mid := (W_minus + W_plus) / 2
  let c := (k + 1) * W_minus ^ k / (ε * k * W_plus ^ k)
  have hc : 0 < c := div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (hWp.trans hWm) k))
    (mul_pos (mul_pos hε hk) (Real.rpow_pos_of_pos hWp k))
  have hmid := midpoint_mem_Ioo hWm; have hd₀ := sub_pos.mpr hmid.2
  rw [tendsto_atBot]; intro B
  let δ := min (W_minus - w_mid) ((W_minus - w_mid) * Real.exp (-c * (-B)))
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self W_minus
    (lt_min hd₀ (mul_pos hd₀ (Real.exp_pos (-c * (-B))))))] with w hw
  have hmw : w_mid ≤ w := by
    linarith [hw.1, min_le_left (W_minus - w_mid) ((W_minus - w_mid) * Real.exp (-c * (-B)))]
  have hint_l : IntervalIntegrable (fun s ↦ (shockODEField k ε W_minus W_plus s)⁻¹)
      volume w_mid w := ((contDiffOn_inv_shockODEField W_minus hk hε hWp
        (n := 0)).continuousOn.mono (by rw [uIcc_of_le hmw]; exact fun s hs ↦
          ⟨lt_of_lt_of_le hmid.1 hs.1, lt_of_le_of_lt hs.2 hw.2⟩)).intervalIntegrable
  have hint_r : IntervalIntegrable (fun s ↦ -(c⁻¹ * (W_minus - s)⁻¹)) volume w_mid w :=
    (((ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) (by
      rw [uIcc_of_le hmw]; exact fun s hs ↦ (sub_pos.mpr (lt_of_le_of_lt hs.2 hw.2)).ne')
      ).const_mul c⁻¹).neg).intervalIntegrable
  have hlog_eq : (∫ s in w_mid..w, (W_minus - s)⁻¹) =
      Real.log ((W_minus - w_mid) / (W_minus - w)) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x ↦ x⁻¹) W_minus,
      integral_inv_of_pos (sub_pos.mpr hw.2) hd₀]
  have hphi : shockPhase k ε W_minus W_plus w ≤ -c⁻¹ * Real.log ((W_minus - w_mid) /
      (W_minus - w)) := by
    rw [shockPhase_apply, ← hlog_eq, neg_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hmw hint_l hint_r fun s hs ↦ ?_
    have hs_Ioo : s ∈ Ioo W_plus W_minus :=
      ⟨lt_of_lt_of_le hmid.1 hs.1, lt_of_le_of_lt hs.2 hw.2⟩
    rw [show (shockODEField k ε W_minus W_plus s)⁻¹ =
        -(-shockODEField k ε W_minus W_plus s)⁻¹ by rw [inv_neg, neg_neg], ← mul_inv]
    exact neg_le_neg (inv_anti₀ (neg_pos.mpr (shockODEField_neg hk hε hWp hs_Ioo))
      (neg_shockODEField_le_left hk hε hWp hs_Ioo))
  have hlog := (le_inv_mul_log_div_iff hc hd₀ (sub_pos.mpr hw.2)).mpr
    (by linarith [hw.1, min_le_right (W_minus - w_mid) ((W_minus - w_mid) * Real.exp (-c * (-B)))])
  linarith

/-- Right-state endpoint divergence $\lim_{w \downarrow W_+} \Phi(w) = +\infty$. -/
theorem tendsto_shockPhase_right {k ε W_minus W_plus : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) :
    Tendsto (shockPhase k ε W_minus W_plus) (𝓝[>] W_plus) atTop := by
  let w_mid := (W_minus + W_plus) / 2
  let c := shockSpeedRH k W_minus W_plus / (ε * k * W_plus ^ k)
  have hc : 0 < c := div_pos (shockSpeedRH_pos hk hWp hWm)
    (mul_pos (mul_pos hε hk) (Real.rpow_pos_of_pos hWp k))
  have hmid := midpoint_mem_Ioo hWm; have hd₀ := sub_pos.mpr hmid.1
  rw [tendsto_atTop]; intro B
  let δ := min (w_mid - W_plus) ((w_mid - W_plus) * Real.exp (-c * B))
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right W_plus
    (lt_min hd₀ (mul_pos hd₀ (Real.exp_pos (-c * B)))))] with w hw
  have hwm : w ≤ w_mid := by
    linarith [hw.2, min_le_left (w_mid - W_plus) ((w_mid - W_plus) * Real.exp (-c * B))]
  have hint_g : IntervalIntegrable (fun s ↦ (-shockODEField k ε W_minus W_plus s)⁻¹)
      volume w w_mid := (((contDiffOn_inv_shockODEField W_minus hk hε hWp
        (n := 0)).continuousOn.neg.mono (by rw [uIcc_of_le hwm]; exact fun s hs ↦
          ⟨lt_of_lt_of_le hw.1 hs.1, lt_of_le_of_lt hs.2 hmid.2⟩)).congr
        fun _ _ ↦ inv_neg).intervalIntegrable
  have hint_l : IntervalIntegrable (fun s ↦ c⁻¹ * (s - W_plus)⁻¹) volume w w_mid :=
    ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) (by
      rw [uIcc_of_le hwm]; exact fun s hs ↦ (sub_pos.mpr (lt_of_lt_of_le hw.1 hs.1)).ne')
      ).const_mul c⁻¹).intervalIntegrable
  have hlog_eq : (∫ s in w..w_mid, (s - W_plus)⁻¹) =
      Real.log ((w_mid - W_plus) / (w - W_plus)) := by
    rw [intervalIntegral.integral_comp_sub_right (fun x ↦ x⁻¹) W_plus,
      integral_inv_of_pos (sub_pos.mpr hw.1) hd₀]
  have hsymm : shockPhase k ε W_minus W_plus w =
      ∫ s in w..w_mid, (-shockODEField k ε W_minus W_plus s)⁻¹ := by
    rw [shockPhase_apply, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ inv_neg.symm
  have hphi : c⁻¹ * Real.log ((w_mid - W_plus) / (w - W_plus)) ≤
      shockPhase k ε W_minus W_plus w := by
    rw [hsymm, ← hlog_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hwm hint_l hint_g fun s hs ↦ ?_
    have hs_Ioo : s ∈ Ioo W_plus W_minus := ⟨lt_of_lt_of_le hw.1 hs.1, lt_of_le_of_lt hs.2 hmid.2⟩
    rw [← mul_inv]; exact inv_anti₀ (neg_pos.mpr (shockODEField_neg hk hε hWp hs_Ioo))
      (neg_shockODEField_le_right hk hε hWp hs_Ioo)
  have hlog := (le_inv_mul_log_div_iff hc hd₀ (sub_pos.mpr hw.1)).mpr
    (by linarith [hw.2, min_le_right (w_mid - W_plus) ((w_mid - W_plus) * Real.exp (-c * B))])
  linarith

/-- Surjectivity $\Phi((W_+, W_-)) = \mathbb{R}$ onto $\mathbb{R}$. -/
theorem surjOn_shockPhase {k ε W_minus W_plus : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) :
    SurjOn (shockPhase k ε W_minus W_plus) (Ioo W_plus W_minus) univ := by
  intro ξ _
  obtain ⟨a, ha_Ioo, ha_ge⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (midpoint_mem_Ioo hWm).1)
    ).and ((tendsto_atTop.mp (tendsto_shockPhase_right hk hε hWp hWm)) (ξ + 1))).exists
  obtain ⟨b, hb_Ioo, hb_le⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (midpoint_mem_Ioo hWm).2)
    ).and ((tendsto_atBot.mp (tendsto_shockPhase_left hk hε hWp hWm)) (ξ - 1))).exists
  have hcont := (contDiffOn_shockPhase W_minus hk hε hWp).continuousOn.mono
    fun s (hs : s ∈ Icc a b) ↦ ⟨lt_of_lt_of_le ha_Ioo.1 hs.1, lt_of_le_of_lt hs.2 hb_Ioo.2⟩
  obtain ⟨w, hw_ab, hw_eq⟩ := (intermediate_value_Ioo' (ha_Ioo.2.trans hb_Ioo.1).le hcont
    ⟨by linarith, by linarith⟩ : ξ ∈ shockPhase k ε W_minus W_plus '' Ioo a b)
  exact ⟨w, ⟨ha_Ioo.1.trans hw_ab.1, hw_ab.2.trans hb_Ioo.2⟩, hw_eq⟩

end ShockPhaseIntegral

/-! ### 2. Smooth Viscous Shock Profile and Uniqueness up to Translation (Lemma 5.2) -/

section ViscousWaveProfile

/-- Smooth viscous shock profile $\widetilde{W}^\epsilon = \Phi^{-1} : \mathbb{R} \to (W_+, W_-)$
from Lemma 5.2 (`lem:existenceofviscouswave`). -/
def viscousWaveProfile (k ε W_minus W_plus ξ : ℝ) : ℝ := by
  classical
  exact if h : ∃ w ∈ Ioo W_plus W_minus, shockPhase k ε W_minus W_plus w = ξ then h.choose
  else (W_minus + W_plus) / 2

theorem viscousWaveProfile_def (k ε W_minus W_plus ξ : ℝ) :
    viscousWaveProfile k ε W_minus W_plus ξ = by
      classical
      exact if h : ∃ w ∈ Ioo W_plus W_minus, shockPhase k ε W_minus W_plus w = ξ then h.choose
      else (W_minus + W_plus) / 2 := by simp [viscousWaveProfile]

private lemma viscousWaveProfile_spec {k ε W_minus W_plus : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) (ξ : ℝ) :
    viscousWaveProfile k ε W_minus W_plus ξ ∈ Ioo W_plus W_minus ∧
      shockPhase k ε W_minus W_plus (viscousWaveProfile k ε W_minus W_plus ξ) = ξ := by
  classical
  have hex : ∃ w ∈ Ioo W_plus W_minus, shockPhase k ε W_minus W_plus w = ξ :=
    surjOn_shockPhase hk hε hWp hWm (mem_univ ξ)
  rw [viscousWaveProfile_def, dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec

/-- Strict two-sided bounds $W_+ < \widetilde{W}^\epsilon(\xi) < W_-$. -/
theorem viscousWaveProfile_mem_Ioo {k ε W_minus W_plus : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) (ξ : ℝ) :
    viscousWaveProfile k ε W_minus W_plus ξ ∈ Ioo W_plus W_minus :=
  (viscousWaveProfile_spec hk hε hWp hWm ξ).1

/-- Right-inverse identity $\Phi(\widetilde{W}^\epsilon(\xi)) = \xi$. -/
theorem shockPhase_viscousWaveProfile {k ε W_minus W_plus : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) (ξ : ℝ) :
    shockPhase k ε W_minus W_plus (viscousWaveProfile k ε W_minus W_plus ξ) = ξ :=
  (viscousWaveProfile_spec hk hε hWp hWm ξ).2

/-- Left-inverse identity $\widetilde{W}^\epsilon(\Phi(w)) = w$ on $(W_+, W_-)$. -/
theorem viscousWaveProfile_shockPhase {k ε W_minus W_plus w : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hw : w ∈ Ioo W_plus W_minus) :
    viscousWaveProfile k ε W_minus W_plus (shockPhase k ε W_minus W_plus w) = w :=
  (strictAntiOn_shockPhase W_minus hk hε hWp).injOn
    (viscousWaveProfile_mem_Ioo hk hε hWp (hw.1.trans hw.2) _) hw
    (shockPhase_viscousWaveProfile hk hε hWp (hw.1.trans hw.2) _)

/-- Midpoint normalization $\widetilde{W}^\epsilon(0) = (W_- + W_+) / 2$. -/
theorem viscousWaveProfile_zero {k ε W_minus W_plus : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) :
    viscousWaveProfile k ε W_minus W_plus 0 = (W_minus + W_plus) / 2 := by
  simpa [shockPhase_midpoint] using viscousWaveProfile_shockPhase hk hε hWp (midpoint_mem_Ioo hWm)

/-- Strict antitonicity of $\widetilde{W}^\epsilon$ on $\mathbb{R}$. -/
theorem strictAnti_viscousWaveProfile {k ε W_minus W_plus : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) :
    StrictAnti (viscousWaveProfile k ε W_minus W_plus) := by
  intro ξ₁ ξ₂ hlt; by_contra hnot
  have hanti := (strictAntiOn_shockPhase W_minus hk hε hWp).antitoneOn
    (viscousWaveProfile_mem_Ioo hk hε hWp hWm ξ₁)
    (viscousWaveProfile_mem_Ioo hk hε hWp hWm ξ₂) (le_of_not_gt hnot)
  rw [shockPhase_viscousWaveProfile hk hε hWp hWm ξ₁,
    shockPhase_viscousWaveProfile hk hε hWp hWm ξ₂] at hanti; linarith

/-- Continuity of $\widetilde{W}^\epsilon$ on $\mathbb{R}$. -/
theorem continuous_viscousWaveProfile {k ε W_minus W_plus : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) :
    Continuous (viscousWaveProfile k ε W_minus W_plus) := by
  let negW : ℝ → ℝ := fun ξ ↦ -viscousWaveProfile k ε W_minus W_plus ξ
  have hmono : StrictMonoOn negW univ := fun _ _ _ _ hlt ↦
    neg_lt_neg (strictAnti_viscousWaveProfile hk hε hWp hWm hlt)
  have himg : negW '' univ = Ioo (-W_minus) (-W_plus) := by
    ext y; constructor
    · rintro ⟨ξ, _, rfl⟩; have hm := viscousWaveProfile_mem_Ioo hk hε hWp hWm ξ
      exact ⟨neg_lt_neg hm.2, neg_lt_neg hm.1⟩
    · intro hy; have hmy : -y ∈ Ioo W_plus W_minus := ⟨lt_neg.mp hy.2, neg_lt.mp hy.1⟩
      exact ⟨shockPhase k ε W_minus W_plus (-y), mem_univ _,
        by simp only [negW, viscousWaveProfile_shockPhase hk hε hWp hmy, neg_neg]⟩
  have hc_neg : Continuous negW := continuous_iff_continuousAt.mpr fun ξ ↦ by
    refine hmono.continuousAt_of_image_mem_nhds univ_mem ?_
    rw [himg]; have hm := viscousWaveProfile_mem_Ioo hk hε hWp hWm ξ
    exact Ioo_mem_nhds (neg_lt_neg hm.2) (neg_lt_neg hm.1)
  rw [show viscousWaveProfile k ε W_minus W_plus = fun ξ ↦ -negW ξ by ext ξ; simp [negW]]
  exact hc_neg.neg

/-- Strict derivative $(\widetilde{W}^\epsilon)'(\xi)$ of `viscousWaveProfile`. -/
theorem hasStrictDerivAt_viscousWaveProfile {k ε W_minus W_plus : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) (ξ : ℝ) :
    HasStrictDerivAt (viscousWaveProfile k ε W_minus W_plus)
      (shockODEField k ε W_minus W_plus (viscousWaveProfile k ε W_minus W_plus ξ)) ξ := by
  have hmem := viscousWaveProfile_mem_Ioo hk hε hWp hWm ξ
  have hinv := (hasStrictDerivAt_shockPhase hk hε hWp hmem).of_local_left_inverse
    (continuous_viscousWaveProfile hk hε hWp hWm).continuousAt
    (inv_ne_zero (shockODEField_neg hk hε hWp hmem).ne)
    (Eventually.of_forall (shockPhase_viscousWaveProfile hk hε hWp hWm))
  rwa [inv_inv] at hinv

/-- Pointwise derivative of `viscousWaveProfile`. -/
theorem hasDerivAt_viscousWaveProfile {k ε W_minus W_plus : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) (ξ : ℝ) :
    HasDerivAt (viscousWaveProfile k ε W_minus W_plus)
      (shockODEField k ε W_minus W_plus (viscousWaveProfile k ε W_minus W_plus ξ)) ξ :=
  (hasStrictDerivAt_viscousWaveProfile hk hε hWp hWm ξ).hasDerivAt

/-- Pointwise `deriv` formula for `viscousWaveProfile`. -/
theorem deriv_viscousWaveProfile {k ε W_minus W_plus : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) (ξ : ℝ) :
    deriv (viscousWaveProfile k ε W_minus W_plus) ξ =
      shockODEField k ε W_minus W_plus (viscousWaveProfile k ε W_minus W_plus ξ) :=
  (hasDerivAt_viscousWaveProfile hk hε hWp hWm ξ).deriv

/-- Strict negativity of $(\widetilde{W}^\epsilon)'(\xi)$ for all $\xi \in \mathbb{R}$. -/
theorem deriv_viscousWaveProfile_neg {k ε W_minus W_plus : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) (ξ : ℝ) :
    deriv (viscousWaveProfile k ε W_minus W_plus) ξ < 0 :=
  deriv_viscousWaveProfile hk hε hWp hWm ξ ▸
    shockODEField_neg hk hε hWp (viscousWaveProfile_mem_Ioo hk hε hWp hWm ξ)

/-- Smoothness $\widetilde{W}^\epsilon \in C^\infty(\mathbb{R})$. -/
theorem contDiff_viscousWaveProfile {k ε W_minus W_plus : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) :
    ContDiff ℝ ∞ (viscousWaveProfile k ε W_minus W_plus) := by
  rw [contDiff_infty]; intro n
  induction n with
  | zero => exact contDiff_zero.mpr (continuous_viscousWaveProfile hk hε hWp hWm)
  | succ n ih =>
    rw [Nat.cast_add_one, contDiff_succ_iff_deriv]
    refine ⟨fun ξ ↦ (hasDerivAt_viscousWaveProfile hk hε hWp hWm ξ).differentiableAt,
      fun h ↦ by simp at h, ?_⟩
    rw [show deriv (viscousWaveProfile k ε W_minus W_plus) =
        (shockODEField k ε W_minus W_plus) ∘ (viscousWaveProfile k ε W_minus W_plus) from
      funext (deriv_viscousWaveProfile hk hε hWp hWm)]
    exact (contDiffOn_shockODEField k ε W_minus W_plus).comp_contDiff ih
      fun ξ ↦ hWp.trans (viscousWaveProfile_mem_Ioo hk hε hWp hWm ξ).1

/-- First-order Rankine–Hugoniot profile ODE satisfied by $\widetilde{W}^\epsilon$. -/
theorem viscousWaveProfile_ode_first {k ε W_minus W_plus : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) (ξ : ℝ) :
    ε * deriv (viscosityB k ∘ viscousWaveProfile k ε W_minus W_plus) ξ =
      fluxF1 k (viscousWaveProfile k ε W_minus W_plus ξ) - fluxF1 k W_minus -
        shockSpeedRH k W_minus W_plus * (viscousWaveProfile k ε W_minus W_plus ξ - W_minus) := by
  have hw_pos := hWp.trans (viscousWaveProfile_mem_Ioo hk hε hWp hWm ξ).1
  have hcomp := (hasDerivAt_viscosityB hk hw_pos).comp ξ
    (hasDerivAt_viscousWaveProfile hk hε hWp hWm ξ)
  have hden := (mul_pos (mul_pos hε hk) (Real.rpow_pos_of_pos hw_pos k)).ne'
  rw [hcomp.deriv, shockODEField_apply]; field_simp [hden]

/-- Second-order viscous shock boundary-value ODE `(5.6)` for $\widetilde{W}^\epsilon$. -/
theorem viscousWaveProfile_ode_second {k ε W_minus W_plus : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) (ξ : ℝ) :
    -shockSpeedRH k W_minus W_plus * deriv (viscousWaveProfile k ε W_minus W_plus) ξ +
        deriv (fluxF1 k ∘ viscousWaveProfile k ε W_minus W_plus) ξ =
      ε * deriv (deriv (viscosityB k ∘ viscousWaveProfile k ε W_minus W_plus)) ξ := by
  have heq : deriv (viscosityB k ∘ viscousWaveProfile k ε W_minus W_plus) =
      fun x ↦ ((fluxF1 k ∘ viscousWaveProfile k ε W_minus W_plus) x - fluxF1 k W_minus -
        shockSpeedRH k W_minus W_plus * (viscousWaveProfile k ε W_minus W_plus x - W_minus)) / ε :=
    funext fun η ↦ by
      have h1 := viscousWaveProfile_ode_first hk hε hWp hWm η
      simp only [Function.comp_apply]; field_simp [hε.ne']; linarith
  have hW_pos := hWp.trans (viscousWaveProfile_mem_Ioo hk hε hWp hWm ξ).1
  have hdW := hasDerivAt_viscousWaveProfile hk hε hWp hWm ξ
  have hdF : HasDerivAt (fluxF1 k ∘ viscousWaveProfile k ε W_minus W_plus)
      (deriv (fluxF1 k ∘ viscousWaveProfile k ε W_minus W_plus) ξ) ξ :=
    ((hasDerivAt_fluxF1 hW_pos).comp ξ hdW).differentiableAt.hasDerivAt
  have hdLin : HasDerivAt (fun η ↦ shockSpeedRH k W_minus W_plus *
        (viscousWaveProfile k ε W_minus W_plus η - W_minus))
      (shockSpeedRH k W_minus W_plus * deriv (viscousWaveProfile k ε W_minus W_plus) ξ) ξ := by
    rw [deriv_viscousWaveProfile hk hε hWp hWm ξ]; exact (hdW.sub_const W_minus).const_mul _
  rw [heq, (((hdF.sub_const (fluxF1 k W_minus)).fun_sub hdLin).div_const ε).deriv]
  field_simp [hε.ne']; ring

/-- Upstream far-field limit $\lim_{\xi \to -\infty} \widetilde{W}^\epsilon(\xi) = W_-$. -/
theorem tendsto_viscousWaveProfile_atBot {k ε W_minus W_plus : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) :
    Tendsto (viscousWaveProfile k ε W_minus W_plus) atBot (𝓝 W_minus) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  let w₁ := max ((W_minus + W_plus) / 2) (W_minus - δ / 2)
  have hw₁ : w₁ ∈ Ioo W_plus W_minus :=
    ⟨lt_of_lt_of_le (midpoint_mem_Ioo hWm).1 (le_max_left _ _),
      max_lt (midpoint_mem_Ioo hWm).2 (by linarith)⟩
  rw [eventually_atBot]; refine ⟨shockPhase k ε W_minus W_plus w₁, fun ξ hξ ↦ ?_⟩
  have hge := (strictAnti_viscousWaveProfile hk hε hWp hWm).antitone hξ
  rw [viscousWaveProfile_shockPhase hk hε hWp hw₁] at hge; rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right ((W_minus + W_plus) / 2) (W_minus - δ / 2)],
    by linarith [(viscousWaveProfile_mem_Ioo hk hε hWp hWm ξ).2]⟩

/-- Downstream far-field limit $\lim_{\xi \to +\infty} \widetilde{W}^\epsilon(\xi) = W_+$. -/
theorem tendsto_viscousWaveProfile_atTop {k ε W_minus W_plus : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) :
    Tendsto (viscousWaveProfile k ε W_minus W_plus) atTop (𝓝 W_plus) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  let w₂ := min ((W_minus + W_plus) / 2) (W_plus + δ / 2)
  have hw₂ : w₂ ∈ Ioo W_plus W_minus :=
    ⟨lt_min (midpoint_mem_Ioo hWm).1 (by linarith),
      lt_of_le_of_lt (min_le_left _ _) (midpoint_mem_Ioo hWm).2⟩
  rw [eventually_atTop]; refine ⟨shockPhase k ε W_minus W_plus w₂, fun ξ hξ ↦ ?_⟩
  have hle := (strictAnti_viscousWaveProfile hk hε hWp hWm).antitone hξ
  rw [viscousWaveProfile_shockPhase hk hε hWp hw₂] at hle; rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(viscousWaveProfile_mem_Ioo hk hε hWp hWm ξ).1],
    by linarith [min_le_right ((W_minus + W_plus) / 2) (W_plus + δ / 2)]⟩

/-- Uniqueness up to translation (`lem:existenceofviscouswave`). -/
theorem viscousWaveProfile_unique_up_to_shift {k ε W_minus W_plus : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) {W : ℝ → ℝ}
    (hW_range : ∀ ξ, W ξ ∈ Ioo W_plus W_minus) (hW_diff : Differentiable ℝ W)
    (hBW_diff : Differentiable ℝ (deriv (viscosityB k ∘ W)))
    (hW_ode : ∀ ξ, -shockSpeedRH k W_minus W_plus * deriv W ξ + deriv (fluxF1 k ∘ W) ξ =
      ε * deriv (deriv (viscosityB k ∘ W)) ξ) (hW_bot : Tendsto W atBot (𝓝 W_minus)) :
    ∃ c : ℝ, ∀ ξ, W ξ = viscousWaveProfile k ε W_minus W_plus (ξ + c) := by
  let σ := shockSpeedRH k W_minus W_plus
  let Q : ℝ → ℝ := fun η ↦ -σ * W η + fluxF1 k (W η) - ε * deriv (viscosityB k ∘ W) η
  have hQ_deriv : ∀ η, HasDerivAt Q 0 η := fun η ↦ by
    have hdF : HasDerivAt (fluxF1 k ∘ W) (deriv (fluxF1 k ∘ W) η) η :=
      ((hasDerivAt_fluxF1 (hWp.trans (hW_range η).1)).comp η
        (hW_diff η).hasDerivAt).differentiableAt.hasDerivAt
    have h0 : -σ * deriv W η + deriv (fluxF1 k ∘ W) η -
        ε * deriv (deriv (viscosityB k ∘ W)) η = 0 := by linarith [hW_ode η]
    exact h0 ▸ ((hW_diff η).hasDerivAt.const_mul (-σ) |>.fun_add hdF).fun_sub
      ((hBW_diff η).hasDerivAt.const_mul ε)
  have hQ_const : ∀ η, Q η = Q 0 := fun η ↦ is_const_of_deriv_eq_zero
    (fun x ↦ (hQ_deriv x).differentiableAt) (fun x ↦ (hQ_deriv x).deriv) η 0
  let L : ℝ := (-σ * W_minus + fluxF1 k W_minus - Q 0) / ε
  have hdBW_lim : Tendsto (deriv (viscosityB k ∘ W)) atBot (𝓝 L) := by
    have heq : deriv (viscosityB k ∘ W) = fun η ↦ (-σ * W η + fluxF1 k (W η) - Q 0) / ε :=
      funext fun η ↦ by have := hQ_const η; dsimp only [Q] at this; field_simp [hε.ne']; linarith
    rw [heq]; have hFc := (hasDerivAt_fluxF1 (k := k) (hWp.trans hWm)).continuousAt
    exact (((tendsto_const_nhds.mul hW_bot).add (hFc.tendsto.comp hW_bot)).sub
      tendsto_const_nhds).div_const ε
  have hB_lim := (hasDerivAt_viscosityB hk (hWp.trans hWm)).continuousAt.tendsto.comp hW_bot
  have hB_diff_lim : Tendsto (fun η : ℝ ↦ (viscosityB k ∘ W) η - (viscosityB k ∘ W) (η - 1))
      atBot (𝓝 0) := by
    simpa using hB_lim.sub (hB_lim.comp (tendsto_atBot.mpr fun b ↦
      eventually_atBot.mpr ⟨b + 1, fun η hη ↦ by linarith⟩))
  have hL0 : L = 0 := by
    refine tendsto_nhds_unique ?_ hB_diff_lim
    rw [Metric.tendsto_nhds]; intro δ hδ
    obtain ⟨N, hN⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hdBW_lim δ hδ)
    refine eventually_atBot.mpr ⟨N, fun η hη ↦ ?_⟩
    have hBW_d : ∀ x : ℝ, HasDerivAt (viscosityB k ∘ W) (deriv (viscosityB k ∘ W) x) x :=
      fun x ↦ ((hasDerivAt_viscosityB hk (hWp.trans (hW_range x).1)).comp x
        (hW_diff x).hasDerivAt).differentiableAt.hasDerivAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (viscosityB k ∘ W)
      (deriv (viscosityB k ∘ W)) (by linarith : η - 1 < η)
      (fun x _ ↦ (hBW_d x).continuousAt.continuousWithinAt) fun x _ ↦ hBW_d x
    rw [show η - (η - 1) = (1 : ℝ) by ring, div_one] at hslope
    exact hslope ▸ hN c (hc.2.le.trans hη)
  have hQ0 : Q 0 = -σ * W_minus + fluxF1 k W_minus := by
    dsimp only [L] at hL0; linarith [(div_eq_zero_iff.mp hL0).resolve_right hε.ne']
  have hode1 : ∀ η, deriv W η = shockODEField k ε W_minus W_plus (W η) := fun η ↦ by
    have hw_pos := hWp.trans (hW_range η).1
    have hcomp := (hasDerivAt_viscosityB hk hw_pos).comp η (hW_diff η).hasDerivAt
    have hQη := (hQ_const η).trans hQ0
    have hden := (mul_pos (mul_pos hε hk) (Real.rpow_pos_of_pos hw_pos k)).ne'
    rw [shockODEField_apply]; dsimp only [Q, σ] at hQη; rw [hcomp.deriv] at hQη
    field_simp [hden]; linarith
  have hphase_deriv : ∀ η, HasDerivAt (shockPhase k ε W_minus W_plus ∘ W) 1 η := fun η ↦ by
    have hcomp := (hasDerivAt_shockPhase hk hε hWp (hW_range η)).comp η (hW_diff η).hasDerivAt
    have hval : (shockODEField k ε W_minus W_plus (W η))⁻¹ * deriv W η = 1 := by
      rw [hode1 η, inv_mul_cancel₀ (shockODEField_neg hk hε hWp (hW_range η)).ne]
    rwa [hval] at hcomp
  refine ⟨shockPhase k ε W_minus W_plus (W 0), fun ξ ↦ ?_⟩
  have hlin := is_const_of_deriv_eq_zero
    (fun x ↦ ((hphase_deriv x).sub (hasDerivAt_id x)).differentiableAt)
    (fun x ↦ by simpa using ((hphase_deriv x).sub (hasDerivAt_id x)).deriv) ξ 0
  have hξ : shockPhase k ε W_minus W_plus (W ξ) = ξ + shockPhase k ε W_minus W_plus (W 0) := by
    change shockPhase k ε W_minus W_plus (W ξ) - ξ =
      shockPhase k ε W_minus W_plus (W 0) - 0 at hlin; linarith
  rw [← hξ, viscousWaveProfile_shockPhase hk hε hWp (hW_range ξ)]

/-- State-space reconstruction `(5.3)` of `viscousWaveProfile` into `stateSpaceU`. -/
theorem reconstructState_viscousWaveProfile_mem_stateSpaceU {n : ℕ} (hn : 0 < n) {k ε c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {W_minus W_plus : ℝ} (hε : 0 < ε)
    (hWp : 0 < W_plus) (hWm : W_plus < W_minus) {θ : EuclideanSpace ℝ (Fin (n - 1))}
    (hθ : θ ∈ K) (hc_le : c ≤ W_plus / radialProfileV hn V θ ^ (1 / k)) (ξ : ℝ) :
    let w := viscousWaveProfile k ε W_minus W_plus ξ
    let U := reconstructState hn k V (w ^ k) θ
    U ∈ stateSpaceU hn c K ∧ V U = w ^ k ∧ ratioVec hn U = θ := by
  have hV' := (isAdmissibleVelocity_iff hn k c G K V).mp hV
  have hk := hV'.1; have hθG := hV'.2.2.2.2.2.2.1 hθ; have hg_pos := radialProfileV_pos hV hθG
  have hw_mem := viscousWaveProfile_mem_Ioo hk hε hWp hWm ξ
  have hw_pos := hWp.trans hw_mem.1; have hwk_pos := Real.rpow_pos_of_pos hw_pos k
  have hroot_pos := Real.rpow_pos_of_pos (div_pos hwk_pos hg_pos) (1 / k)
  have hdiv_rpow : (viscousWaveProfile k ε W_minus W_plus ξ ^ k / radialProfileV hn V θ) ^
      (1 / k) = viscousWaveProfile k ε W_minus W_plus ξ / radialProfileV hn V θ ^ (1 / k) := by
    rw [Real.div_rpow hwk_pos.le hg_pos.le, ← Real.rpow_mul hw_pos.le,
      mul_one_div_cancel hk.ne', Real.rpow_one]
  refine ⟨?_, V_reconstructState hV hwk_pos hθG, ?_⟩
  · rw [mem_stateSpaceU_iff, firstCoord_reconstructState, hdiv_rpow, reconstructState_def,
      ratioVec_conePoint hn hroot_pos.ne']
    exact ⟨hc_le.trans (div_le_div_of_nonneg_right hw_mem.1.le
      (Real.rpow_pos_of_pos hg_pos _).le), hθ⟩
  · rw [reconstructState_def, ratioVec_conePoint hn hroot_pos.ne']

end ViscousWaveProfile

/-! ### 3. Kang–Vasseur Weighted Poincaré Inequality on `[0, 1]` (`MR4195742` Lemma 2.9) -/

section WeightedPoincare

private lemma hasDerivAt_H_poincare {g : ℝ → ℝ} {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hg_cont : ContinuousOn g (Icc 0 1)) (hg_c1 : ContDiffOn ℝ 1 g (Ioo 0 1)) :
    let m := ∫ s in (0 : ℝ)..1, g s; let g0 : ℝ → ℝ := fun x ↦ g x - m
    let G : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, g0 s
    let w : ℝ → ℝ := fun x ↦ x * (1 - x); let w' : ℝ → ℝ := fun x ↦ 1 - 2 * x
    let H : ℝ → ℝ := fun x ↦ (w' x / w x) * G x ^ 2 - 2 * G x * g0 x
    HasDerivAt H (-2 * g0 z ^ 2 - (w' z / w z) ^ 2 * G z ^ 2 +
      2 * (w' z / w z) * G z * g0 z - (2 / w z) * G z ^ 2 - 2 * G z * deriv g z) z := by
  intro m g0 G w w' H
  have hg0_cont : ContinuousOn g0 (Icc 0 1) := hg_cont.sub continuousOn_const
  have hsub : uIcc (0 : ℝ) z ⊆ Icc 0 1 := by
    rw [uIcc_of_le hz.1.le]; exact Icc_subset_Icc_right hz.2.le
  have hsm := nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds hz.1 hz.2) ▸
    (hg0_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin (μ := volume)
      measurableSet_Ioo z
  have hG_deriv : HasDerivAt G (g0 z) z := intervalIntegral.integral_hasDerivAt_right
    (hg0_cont.mono hsub).intervalIntegrable hsm (hg0_cont.continuousAt (Icc_mem_nhds hz.1 hz.2))
  have hg0_deriv : HasDerivAt g0 (deriv g z) z := ((hg_c1.differentiableOn (by simp) z
    hz).differentiableAt (Ioo_mem_nhds hz.1 hz.2)).hasDerivAt.sub_const m
  have hw_pos : 0 < w z := mul_pos hz.1 (sub_pos.mpr hz.2)
  have hw_deriv : HasDerivAt w (w' z) z := ((hasDerivAt_id z).fun_mul
    ((hasDerivAt_const z 1).fun_sub (hasDerivAt_id z))).congr_deriv
    (by dsimp only [w']; simp only [id_eq]; ring)
  have hw'_deriv : HasDerivAt w' (-2) z :=
    ((hasDerivAt_const z 1).fun_sub ((hasDerivAt_id z).const_mul 2)).congr_deriv (by ring)
  have hcoeff : HasDerivAt (fun x ↦ w' x / w x) (-(w' z / w z) ^ 2 - 2 / w z) z :=
    (hw'_deriv.div hw_deriv hw_pos.ne').congr_deriv (by field_simp [hw_pos.ne']; ring)
  have hGsq : HasDerivAt (fun x ↦ G x ^ 2) (2 * G z * g0 z) z := by
    simpa [pow_one, mul_assoc] using (hG_deriv.fun_pow 2).congr_deriv (by ring)
  exact ((hcoeff.mul hGsq).sub ((hG_deriv.const_mul 2).mul hg0_deriv)).congr_deriv (by ring)

private lemma tendsto_H_poincare_zero {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 1)) :
    let m := ∫ s in (0 : ℝ)..1, g s; let g0 : ℝ → ℝ := fun x ↦ g x - m
    let G : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, g0 s
    let H : ℝ → ℝ := fun x ↦ ((1 - 2 * x) / (x * (1 - x))) * G x ^ 2 - 2 * G x * g0 x
    Tendsto H (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro m g0 G H
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont.sub continuousOn_const)
  let upper : ℝ → ℝ := fun x ↦ (|1 - 2 * x| / (1 - x)) * M ^ 2 * x + 2 * M ^ 2 * x
  have hbound : ∀ᶠ x in 𝓝[>] (0 : ℝ), ‖H x‖ ≤ upper x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hG_bound : ‖G x‖ ≤ M * x := by
      have hsub : ∀ s ∈ uIoc (0 : ℝ) x, ‖g0 s‖ ≤ M := fun s hs ↦ by
        rw [uIoc_of_le hx.1.le] at hs; exact hM s ⟨hs.1.le, hs.2.trans hx.2.le⟩
      simpa [G, sub_zero, abs_of_pos hx.1] using
        intervalIntegral.norm_integral_le_of_norm_le_const hsub
    have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
    have hgx := hM x ⟨hx.1.le, hx.2.le⟩; have hM_nn : 0 ≤ M := (norm_nonneg (g0 x)).trans hgx
    have h1 : (|1 - 2 * x| / (x * (1 - x))) * ‖G x‖ ^ 2 ≤
        (|1 - 2 * x| / (x * (1 - x))) * (M ^ 2 * x ^ 2) := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) hG_bound 2).trans_eq (by ring))
      (div_nonneg (abs_nonneg _) (mul_pos hx.1 h1mx).le)
    have h2 : 2 * ‖G x‖ * ‖g0 x‖ ≤ 2 * (M * x) * M := mul_le_mul
      (mul_le_mul_of_nonneg_left hG_bound (by norm_num)) hgx (norm_nonneg _)
      (mul_nonneg zero_le_two (mul_nonneg hM_nn hx.1.le))
    have hfrac : (|1 - 2 * x| / (x * (1 - x))) * (M ^ 2 * x ^ 2) =
        (|1 - 2 * x| / (1 - x)) * M ^ 2 * x := by field_simp [hx.1.ne', h1mx.ne']
    calc ‖H x‖ ≤ ‖((1 - 2 * x) / (x * (1 - x))) * G x ^ 2‖ + ‖2 * G x * g0 x‖ := norm_sub_le _ _
      _ = (|1 - 2 * x| / (x * (1 - x))) * ‖G x‖ ^ 2 + 2 * ‖G x‖ * ‖g0 x‖ := by
        simp only [norm_mul, norm_div, Real.norm_eq_abs, norm_pow,
          abs_of_pos hx.1, abs_of_pos h1mx, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      _ ≤ upper x := by dsimp only [upper]; linarith
  have hupper_lim : Tendsto upper (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt upper 0 :=
      (((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).abs.div
        (continuousAt_const.sub continuousAt_id) (by norm_num)).mul
        continuousAt_const |>.mul continuousAt_id).add (continuousAt_const.mul continuousAt_id)
    simpa [upper] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper_lim (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)

private lemma tendsto_integral_symmetric_subinterval {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    Tendsto (fun a : ℝ ↦ ∫ z in a..(1 - a), f z) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z in (0 : ℝ)..1, f z)) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ ∫ z in (0 : ℝ)..u, f z) (Icc 0 1) := by
    rw [← uIcc_of_le zero_le_one]
    exact intervalIntegral.continuousOn_primitive_interval' hf (by simp)
  have hsplit : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (∫ z in a..(1 - a), f z) = (∫ z in (0 : ℝ)..(1 - a), f z) - ∫ z in (0 : ℝ)..a, f z := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with a ha
    have h0a := hf.mono_set (by
      rw [uIcc_of_le ha.1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right (by linarith [ha.2]))
    have h0b := hf.mono_set (by
      rw [uIcc_of_le (by linarith [ha.2] : (0 : ℝ) ≤ 1 - a), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right (by linarith [ha.1]))
    exact (intervalIntegral.integral_interval_sub_left h0b h0a).symm
  have ha_tend : Tendsto (fun a : ℝ ↦ a) (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,
      eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun _ ha ↦ ⟨ha.1.le, ha.2.le⟩⟩
  have hb_lim : Tendsto (fun a : ℝ ↦ 1 - a) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  have hb_tend : Tendsto (fun a : ℝ ↦ 1 - a) (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb_lim, eventually_of_mem (Ioo_mem_nhdsGT one_pos)
      fun _ ha ↦ ⟨by linarith [ha.2], by linarith [ha.1]⟩⟩
  have hlim := ((hcont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hb_tend).sub
    ((hcont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp ha_tend)
  rw [intervalIntegral.integral_same, sub_zero] at hlim
  exact hlim.congr' (hsplit.mono fun _ h ↦ h.symm)

/-- Kang–Vasseur weighted Poincaré inequality (`\cite{MR4195742}`, Lemma 2.9, `(5.9)`). -/
theorem weighted_poincare_zero_one {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 1))
    (hg_c1 : ContDiffOn ℝ 1 g (Ioo 0 1))
    (hg_int : IntervalIntegrable (fun z ↦ z * (1 - z) * (deriv g z) ^ 2) volume 0 1) :
    ∫ z in (0 : ℝ)..1, (g z - ∫ s in (0 : ℝ)..1, g s) ^ 2 ≤
      (1 / 2 : ℝ) * ∫ z in (0 : ℝ)..1, z * (1 - z) * (deriv g z) ^ 2 := by
  let m := ∫ s in (0 : ℝ)..1, g s; let g0 : ℝ → ℝ := fun z ↦ g z - m
  let G : ℝ → ℝ := fun z ↦ ∫ s in (0 : ℝ)..z, g0 s
  let w : ℝ → ℝ := fun z ↦ z * (1 - z); let w' : ℝ → ℝ := fun z ↦ 1 - 2 * z
  let H : ℝ → ℝ := fun z ↦ (w' z / w z) * G z ^ 2 - 2 * G z * g0 z
  let H' : ℝ → ℝ := fun z ↦ -2 * g0 z ^ 2 - (w' z / w z) ^ 2 * G z ^ 2 +
    2 * (w' z / w z) * G z * g0 z - (2 / w z) * G z ^ 2 - 2 * G z * deriv g z
  have hg_int' : IntervalIntegrable g volume 0 1 :=
    (hg_cont.mono (uIcc_of_le zero_le_one).subset).intervalIntegrable
  have hg0_cont : ContinuousOn g0 (Icc 0 1) := hg_cont.sub continuousOn_const
  have hg0_int : IntervalIntegrable g0 volume 0 1 :=
    (hg0_cont.mono (uIcc_of_le zero_le_one).subset).intervalIntegrable
  have hg0_sq_int : IntervalIntegrable (fun z ↦ g0 z ^ 2) volume 0 1 :=
    ((hg0_cont.pow 2).mono (uIcc_of_le zero_le_one).subset).intervalIntegrable
  have hG_cont : ContinuousOn G (Icc 0 1) := by
    rw [← uIcc_of_le zero_le_one]
    exact intervalIntegral.continuousOn_primitive_interval' hg0_int (by simp)
  have hdg_cont : ContinuousOn (deriv g) (Ioo 0 1) := contDiffOn_zero.mp
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := (0 : ℕ∞)) isOpen_Ioo).mp
      (by simpa using hg_c1)).2.2
  have h_sub_ineq : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∫ z in a..(1 - a), g0 z ^ 2 ≤
      (1 / 2 : ℝ) * (∫ z in a..(1 - a), w z * (deriv g z) ^ 2) - (H (1 - a) - H a) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with a ha
    have hab : a ≤ 1 - a := by linarith [ha.2]
    have hsub_Ioo : Icc a (1 - a) ⊆ Ioo 0 1 := fun z hz ↦
      ⟨lt_of_lt_of_le ha.1 hz.1, lt_of_le_of_lt hz.2 (by linarith [ha.1])⟩
    have hsub_Icc := hsub_Ioo.trans Ioo_subset_Icc_self
    have hw_ne : ∀ z ∈ Icc a (1 - a), w z ≠ 0 := fun z hz ↦
      (mul_pos (hsub_Ioo hz).1 (sub_pos.mpr (hsub_Ioo hz).2)).ne'
    have hcw : ContinuousOn w (Icc a (1 - a)) :=
      continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
    have hcoeff : ContinuousOn (fun z ↦ w' z / w z) (Icc a (1 - a)) :=
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div hcw hw_ne
    have hG_sub := hG_cont.mono hsub_Icc; have hg0_sub := hg0_cont.mono hsub_Icc
    have hdg_sub := hdg_cont.mono hsub_Ioo
    have hH'_int : IntervalIntegrable H' volume a (1 - a) := by
      have hcont_H' : ContinuousOn H' (Icc a (1 - a)) :=
        ((((continuousOn_const.mul (hg0_sub.pow 2)).sub
          ((hcoeff.pow 2).mul (hG_sub.pow 2))).add
          (((continuousOn_const.mul hcoeff).mul hG_sub).mul hg0_sub)).sub
          ((continuousOn_const.div hcw hw_ne).mul (hG_sub.pow 2))).sub
          ((continuousOn_const.mul hG_sub).mul hdg_sub)
      rw [← uIcc_of_le hab] at hcont_H'; exact hcont_H'.intervalIntegrable
    have hrhs_int : IntervalIntegrable
        (fun z ↦ (1 / 2 : ℝ) * w z * (deriv g z) ^ 2 - g0 z ^ 2) volume a (1 - a) := by
      have hc : ContinuousOn (fun z ↦ (1 / 2 : ℝ) * w z * (deriv g z) ^ 2 - g0 z ^ 2)
          (Icc a (1 - a)) := ((continuousOn_const.mul hcw).mul (hdg_sub.pow 2)).sub
        (hg0_sub.pow 2)
      rw [← uIcc_of_le hab] at hc; exact hc.intervalIntegrable
    have hftc : (∫ z in a..(1 - a), H' z) = H (1 - a) - H a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz ↦ ?_) hH'_int
      rw [uIcc_of_le hab] at hz; exact hasDerivAt_H_poincare (hsub_Ioo hz) hg_cont hg_c1
    have hmono : (∫ z in a..(1 - a), H' z) ≤
        ∫ z in a..(1 - a), ((1 / 2 : ℝ) * w z * (deriv g z) ^ 2 - g0 z ^ 2) := by
      refine intervalIntegral.integral_mono_on hab hH'_int hrhs_int fun z hz ↦ ?_
      have hw_pos := mul_pos (hsub_Ioo hz).1 (sub_pos.mpr (hsub_Ioo hz).2)
      have hw_z : w z ≠ 0 := hw_pos.ne'
      have hid : (1 / 2 : ℝ) * w z * (deriv g z) ^ 2 - g0 z ^ 2 = (1 / 2 : ℝ) * w z *
          (deriv g z + 2 * G z / w z) ^ 2 + (g0 z - (w' z / w z) * G z) ^ 2 + H' z := by
        dsimp only [H']; field_simp [hw_z]; ring
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hw_pos.le)
        (sq_nonneg (deriv g z + 2 * G z / w z)), sq_nonneg (g0 z - (w' z / w z) * G z)]
    have hsplit_rhs : (∫ z in a..(1 - a), ((1 / 2 : ℝ) * w z * (deriv g z) ^ 2 - g0 z ^ 2)) =
        (1 / 2 : ℝ) * (∫ z in a..(1 - a), w z * (deriv g z) ^ 2) -
          ∫ z in a..(1 - a), g0 z ^ 2 := by
      have hw_int := (hg_int.mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact hsub_Icc)).const_mul (1 / 2 : ℝ)
      have hg0_ab := hg0_sq_int.mono_set
        (by rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact hsub_Icc)
      rw [show (fun z ↦ (1 / 2 : ℝ) * w z * (deriv g z) ^ 2 - g0 z ^ 2) =
          (fun z ↦ (1 / 2 : ℝ) * (w z * (deriv g z) ^ 2) - g0 z ^ 2) by ext z; ring,
        intervalIntegral.integral_sub hw_int hg0_ab, intervalIntegral.integral_const_mul]
    linarith
  have hH_1 : Tendsto (fun a : ℝ ↦ H (1 - a)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let g_rev : ℝ → ℝ := fun z ↦ g (1 - z)
    have hrev_cont : ContinuousOn g_rev (Icc 0 1) := hg_cont.comp
      (continuousOn_const.sub continuousOn_id) fun _ hz ↦ ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hm_rev : ∫ s in (0 : ℝ)..1, g_rev s = m := by
      dsimp only [g_rev, m]; rw [intervalIntegral.integral_comp_sub_left g 1]; norm_num
    have hG1 : G 1 = 0 := by
      dsimp only [G, g0]; rw [intervalIntegral.integral_sub hg_int' intervalIntegrable_const]
      simp [m]
    have hrev_lim := (tendsto_H_poincare_zero hrev_cont).neg; rw [neg_zero] at hrev_lim
    refine hrev_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    have hG_rev : (∫ s in (0 : ℝ)..a, (g_rev s - ∫ u in (0 : ℝ)..1, g_rev u)) = -G (1 - a) := by
      have heq : (fun s ↦ g_rev s - ∫ u in (0 : ℝ)..1, g_rev u) = fun s ↦ g0 (1 - s) := by
        ext s; simp only [hm_rev, g0, g_rev]
      rw [heq, intervalIntegral.integral_comp_sub_left g0 1 (a := (0 : ℝ)) (b := a), sub_zero]
      have h1 := hg0_int.mono_set (by
        rw [uIcc_of_le (by linarith [ha.2] : (0 : ℝ) ≤ 1 - a), uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_right (by linarith [ha.1]))
      have h2 := hg0_int.mono_set (by
        rw [uIcc_of_le (by linarith [ha.1] : 1 - a ≤ 1), uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_left (by linarith [ha.2]))
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      change G (1 - a) + ∫ s in (1 - a)..1, g0 s = G 1 at hadd; linarith [hG1]
    change -(((1 - 2 * a) / (a * (1 - a))) *
        (∫ s in (0 : ℝ)..a, (g_rev s - ∫ u in (0 : ℝ)..1, g_rev u)) ^ 2 -
        2 * (∫ s in (0 : ℝ)..a, (g_rev s - ∫ u in (0 : ℝ)..1, g_rev u)) *
          (g_rev a - ∫ u in (0 : ℝ)..1, g_rev u)) = H (1 - a)
    rw [hG_rev, hm_rev]; dsimp only [g_rev, H, w, w', g0]
    have hden : a * (1 - a) ≠ 0 := (mul_pos ha.1 (sub_pos.mpr ha.2)).ne'
    have hden' : (1 - a) * (1 - (1 - a)) ≠ 0 := by ring_nf at hden ⊢; exact hden
    field_simp [hden, hden']; ring
  have h_rhs_tend : Tendsto (fun a : ℝ ↦ (1 / 2 : ℝ) * (∫ z in a..(1 - a), w z * (deriv g z) ^ 2) -
      (H (1 - a) - H a)) (𝓝[>] (0 : ℝ))
      (𝓝 ((1 / 2 : ℝ) * ∫ z in (0 : ℝ)..1, w z * (deriv g z) ^ 2)) := by
    simpa only [sub_zero] using ((tendsto_integral_symmetric_subinterval hg_int).const_mul
      (1 / 2 : ℝ)).sub (hH_1.sub (tendsto_H_poincare_zero hg_cont))
  exact le_of_tendsto_of_tendsto (tendsto_integral_symmetric_subinterval hg0_sq_int)
    h_rhs_tend h_sub_ineq

/-- Specialization of `weighted_poincare_zero_one` to $g \in C^1([0, 1])$. -/
theorem weighted_poincare_zero_one_of_contDiffOn_Icc {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 1)) :
    ∫ z in (0 : ℝ)..1, (g z - ∫ s in (0 : ℝ)..1, g s) ^ 2 ≤
      (1 / 2 : ℝ) * ∫ z in (0 : ℝ)..1, z * (1 - z) * (deriv g z) ^ 2 := by
  have hg_c1 := hg.mono Ioo_subset_Icc_self
  have hg_int : IntervalIntegrable (fun z ↦ z * (1 - z) * (deriv g z) ^ 2) volume 0 1 := by
    have hud := uniqueDiffOn_Icc zero_lt_one
    have hd_cont : ContinuousOn (derivWithin g (Icc 0 1)) (Icc 0 1) := contDiffOn_zero.mp
      ((contDiffOn_succ_iff_derivWithin (n := (0 : ℕ∞)) hud).mp (by simpa using hg)).2.2
    have hcont_w : ContinuousOn (fun z ↦ z * (1 - z) * (derivWithin g (Icc 0 1) z) ^ 2)
        (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul (hd_cont.pow 2)
    refine hcont_w.intervalIntegrable.congr fun z hz ↦ ?_
    rw [uIoc_of_le zero_le_one] at hz
    rcases eq_or_lt_of_le hz.2 with rfl | hz1
    · simp
    · have hz_Ioo : z ∈ Ioo (0 : ℝ) 1 := ⟨hz.1, hz1⟩
      have hd := (hg_c1.differentiableOn (by simp) z hz_Ioo).differentiableAt
        (Ioo_mem_nhds hz_Ioo.1 hz_Ioo.2)
      rw [(hd.hasDerivAt.hasDerivWithinAt.derivWithin
        (hud z (Ioo_subset_Icc_self hz_Ioo))).trans hd.hasDerivAt.deriv.symm]
  exact weighted_poincare_zero_one hg.continuousOn hg_c1 hg_int

/-- Sharpness of `weighted_poincare_zero_one`: for $g(z) = z - 1/2$, both sides equal $1/12$. -/
theorem weighted_poincare_zero_one_sharp :
    let g : ℝ → ℝ := fun z ↦ z - 1 / 2
    (∫ z in (0 : ℝ)..1, (g z - ∫ s in (0 : ℝ)..1, g s) ^ 2) = 1 / 12 ∧
      ((1 / 2 : ℝ) * ∫ z in (0 : ℝ)..1, z * (1 - z) * (deriv g z) ^ 2) = 1 / 12 := by
  intro g
  have hm : (∫ s in (0 : ℝ)..1, g s) = 0 := by
    dsimp only [g]
    rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x) (1 / 2 : ℝ), integral_id]; norm_num
  have hlhs : (∫ z in (0 : ℝ)..1, (g z - ∫ s in (0 : ℝ)..1, g s) ^ 2) = 1 / 12 := by
    rw [hm]; dsimp only [g]; simp_rw [sub_zero]
    rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ 2) (1 / 2 : ℝ), integral_pow]
    norm_num
  have hrhs : ((1 / 2 : ℝ) * ∫ z in (0 : ℝ)..1, z * (1 - z) * (deriv g z) ^ 2) = 1 / 12 := by
    have hd : ∀ z : ℝ, deriv g z = 1 := fun z ↦ ((hasDerivAt_id z).sub_const (1 / 2 : ℝ)).deriv
    have hi1 : IntervalIntegrable (fun z : ℝ ↦ z) volume 0 1 := continuous_id.intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun z : ℝ ↦ z ^ 2) volume 0 1 :=
      (continuous_id.pow 2).intervalIntegrable 0 1
    simp_rw [hd, one_pow, mul_one,
      show (fun z : ℝ ↦ z * (1 - z)) = (fun z : ℝ ↦ z - z ^ 2) by ext z; ring]
    rw [intervalIntegral.integral_sub hi1 hi2, integral_id, integral_pow]; norm_num
  exact ⟨hlhs, hrhs⟩

end WeightedPoincare

end Papers.arxiv_2609_13989
