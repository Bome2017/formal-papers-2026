module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Karamehmedović, Faouzi Triki,
   "Accelerated Born series for high-frequency strong scattering by weakly non-radial media",
   arXiv:2610.23428, https://arxiv.org/abs/2610.23428. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23428.OneDimScattering

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Constant-Medium One-Dimensional Spectral Curve $\Lambda_0$

This module formalizes the explicit parametrization of the one-dimensional constant-medium
eigenvalue curve $\Lambda_0$ (`main.tex`, Section 2.1, lines 194--201) for the compact volume
potential operator `k ^ 2 • V_{q_0}(k)` on `L^2(0, L)` with contrast `q_0 > 0` and size
parameter `κ = k * L > 0`.

## Main declarations

- `constMediumCutoffTime`, `constMediumCutoffTime_pos`, `constMediumCutoffTime_mul_sinh`,
  `constMediumCutoffTime_unique`, `sq_mul_sinh_sq_le_one`,
  `le_constMediumCutoffTime_of_sq_mul_sinh_sq_le_one`: unique positive root `T > 0` of the
  transcendental cutoff equation `T * sinh(κ * T) = 1` and its quadratic inequality
  characterization `t^2 * sinh(κ * t)^2 ≤ 1`.
- `constMediumParamPlus`, `constMediumParamMinus`: the two parameter branches `S_+` and `S_-`
  for `t ∈ (0, T]`.
- `constMediumSpectralCurve1D`, `constMediumSpectralCurve1D_def`,
  `constMediumSpectralCurve1D_im_pos`: the curve `Λ_0 = {q_0 / (s^2 - 1) | s ∈ S_- ∪ S_+}` and
  strict upper-half-plane localization `0 < lam.im` on `Λ_0`.
- `mem_constMediumSpectralCurve1D_of_homogeneousHelmholtz1D`,
  `mem_constMediumSpectralCurve1D_of_spectrum`: every nontrivial solution of the constant-medium
  1D homogeneous Helmholtz eigenvalue problem and every nonzero spectral value of
  `k ^ 2 • V_{q_0}(k)` on `L^2(0, L)` lies on `constMediumSpectralCurve1D q₀ (k * L)`.

## Source correspondence

- `main.tex`:
  - Section 2.1 (`lines 194--201`): explicit parametrization of the constant-medium 1D
    eigenvalue curve `\Lambda_0`, parameter branches `S_\pm`, and transcendental cutoff
    `T \sinh(\kappa T) = 1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Interval

namespace Papers.arxiv_2610_23428

/-! ### Transcendental Cutoff Time `T * sinh(κ * T) = 1` -/

private lemma exists_pos_mul_sinh_eq_one {κ : ℝ} (hκ : 0 < κ) :
    ∃ T : ℝ, 0 < T ∧ T * Real.sinh (κ * T) = 1 := by
  let b : ℝ := max 1 (2 / κ)
  have hb_ge_one : 1 ≤ b := le_max_left 1 (2 / κ)
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb_ge_one
  have hκb_ge_two : 2 ≤ κ * b := by
    have hb_ge : 2 / κ ≤ b := le_max_right 1 (2 / κ)
    calc 2 = κ * (2 / κ) := by field_simp [hκ.ne']
      _ ≤ κ * b := mul_le_mul_of_nonneg_left hb_ge hκ.le
  have hsinh_ge_one : 1 ≤ Real.sinh (κ * b) := by
    have hκb_pos : 0 < κ * b := by positivity
    have hgt : κ * b < Real.sinh (κ * b) := by
      by_contra hle
      push Not at hle
      exact not_le_of_gt hκb_pos (Real.sinh_le_self_iff.mp hle)
    linarith
  have hb_val : 1 ≤ b * Real.sinh (κ * b) := by
    nlinarith
  have hcont : Continuous (fun t : ℝ ↦ t * Real.sinh (κ * t)) :=
    continuous_id.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id))
  have hmem : (1 : ℝ) ∈ Set.Icc ((0 : ℝ) * Real.sinh (κ * 0)) (b * Real.sinh (κ * b)) := by
    simp only [mul_zero, Real.sinh_zero, Set.mem_Icc]
    exact ⟨zero_le_one, hb_val⟩
  obtain ⟨T, hT_icc, hT_eq⟩ := intermediate_value_Icc hb_pos.le hcont.continuousOn hmem
  have hT_ne : T ≠ 0 := by
    intro h0
    dsimp only at hT_eq
    rw [h0, zero_mul] at hT_eq
    exact zero_ne_one hT_eq
  exact ⟨T, lt_of_le_of_ne hT_icc.1 hT_ne.symm, hT_eq⟩

/-- Unique positive cutoff time `T > 0` satisfying `T * Real.sinh (κ * T) = 1` for `κ > 0`
(and `0` for `κ ≤ 0`). -/
def constMediumCutoffTime (κ : ℝ) : ℝ :=
  if hκ : 0 < κ then Classical.choose (exists_pos_mul_sinh_eq_one hκ) else 0

/-- Positivity of `constMediumCutoffTime κ` for `0 < κ`. -/
theorem constMediumCutoffTime_pos {κ : ℝ} (hκ : 0 < κ) : 0 < constMediumCutoffTime κ := by
  unfold constMediumCutoffTime
  split_ifs
  exact (Classical.choose_spec (exists_pos_mul_sinh_eq_one hκ)).1

/-- Defining transcendental identity `T * sinh(κ * T) = 1` for `constMediumCutoffTime κ`. -/
theorem constMediumCutoffTime_mul_sinh {κ : ℝ} (hκ : 0 < κ) :
    constMediumCutoffTime κ * Real.sinh (κ * constMediumCutoffTime κ) = 1 := by
  unfold constMediumCutoffTime
  split_ifs
  exact (Classical.choose_spec (exists_pos_mul_sinh_eq_one hκ)).2

private lemma mul_sinh_strictMonoOn {κ : ℝ} (hκ : 0 < κ) :
    StrictMonoOn (fun t : ℝ ↦ t * Real.sinh (κ * t)) (Set.Ici 0) := by
  intro t₁ (ht₁ : 0 ≤ t₁) t₂ (ht₂ : 0 ≤ t₂) hlt
  have ht₂_pos : 0 < t₂ := lt_of_le_of_lt ht₁ hlt
  have hs₁ : 0 ≤ Real.sinh (κ * t₁) := Real.sinh_nonneg_iff.mpr (mul_nonneg hκ.le ht₁)
  have hs_lt : Real.sinh (κ * t₁) < Real.sinh (κ * t₂) :=
    Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hlt hκ)
  calc t₁ * Real.sinh (κ * t₁) ≤ t₂ * Real.sinh (κ * t₁) :=
        mul_le_mul_of_nonneg_right hlt.le hs₁
    _ < t₂ * Real.sinh (κ * t₂) :=
        mul_lt_mul_of_pos_left hs_lt ht₂_pos

/-- Uniqueness of the positive root of `T * sinh(κ * T) = 1`. -/
theorem constMediumCutoffTime_unique {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T)
    (heq : T * Real.sinh (κ * T) = 1) :
    T = constMediumCutoffTime κ := by
  refine (mul_sinh_strictMonoOn hκ).injOn hT.le (constMediumCutoffTime_pos hκ).le ?_
  rw [heq, constMediumCutoffTime_mul_sinh hκ]

/-- On `[0, T]`, `t ^ 2 * sinh(κ * t) ^ 2 ≤ 1`. -/
theorem sq_mul_sinh_sq_le_one {κ t : ℝ} (hκ : 0 < κ) (ht0 : 0 ≤ t)
    (htT : t ≤ constMediumCutoffTime κ) :
    t ^ 2 * Real.sinh (κ * t) ^ 2 ≤ 1 := by
  have hprod_nonneg : 0 ≤ t * Real.sinh (κ * t) :=
    mul_nonneg ht0 (Real.sinh_nonneg_iff.mpr (mul_nonneg hκ.le ht0))
  have hprod_le : t * Real.sinh (κ * t) ≤ 1 := by
    calc t * Real.sinh (κ * t)
        ≤ constMediumCutoffTime κ * Real.sinh (κ * constMediumCutoffTime κ) :=
          (mul_sinh_strictMonoOn hκ).monotoneOn ht0 (constMediumCutoffTime_pos hκ).le htT
      _ = 1 := constMediumCutoffTime_mul_sinh hκ
  have hsq : (t * Real.sinh (κ * t)) ^ 2 ≤ 1 ^ 2 := by nlinarith
  linarith [show t ^ 2 * Real.sinh (κ * t) ^ 2 = (t * Real.sinh (κ * t)) ^ 2 by ring]

/-- Converse bound: for `0 ≤ t` and `0 < κ`, `t ^ 2 * sinh(κ * t) ^ 2 ≤ 1` implies
`t ≤ constMediumCutoffTime κ`. -/
theorem le_constMediumCutoffTime_of_sq_mul_sinh_sq_le_one {κ t : ℝ} (hκ : 0 < κ) (ht0 : 0 ≤ t)
    (hsq : t ^ 2 * Real.sinh (κ * t) ^ 2 ≤ 1) :
    t ≤ constMediumCutoffTime κ := by
  have hprod_nonneg : 0 ≤ t * Real.sinh (κ * t) :=
    mul_nonneg ht0 (Real.sinh_nonneg_iff.mpr (mul_nonneg hκ.le ht0))
  have hprod_le : t * Real.sinh (κ * t) ≤ 1 := by
    have hsq' : (t * Real.sinh (κ * t)) ^ 2 ≤ 1 := by
      calc (t * Real.sinh (κ * t)) ^ 2 = t ^ 2 * Real.sinh (κ * t) ^ 2 := by ring
        _ ≤ 1 := hsq
    nlinarith
  by_contra hgt
  push Not at hgt
  have hlt := mul_sinh_strictMonoOn hκ (constMediumCutoffTime_pos hκ).le ht0 hgt
  dsimp only at hlt
  rw [constMediumCutoffTime_mul_sinh hκ] at hlt
  linarith

/-! ### Spectral Parameter Branches `S_±` and Curve `Λ_0` -/

/-- Upper parameter branch `S_+` for the constant-medium 1D spectral curve:
`(-cosh(κ t) + √(1 - t^2 sinh^2(κ t))) / sinh(κ t) + i t`. -/
def constMediumParamPlus (κ t : ℝ) : ℂ :=
  (((-Real.cosh (κ * t) + Real.sqrt (1 - t ^ 2 * Real.sinh (κ * t) ^ 2)) /
      Real.sinh (κ * t) : ℝ) : ℂ) +
    (t : ℂ) * Complex.I

/-- Lower parameter branch `S_-` for the constant-medium 1D spectral curve:
`(-cosh(κ t) - √(1 - t^2 sinh^2(κ t))) / sinh(κ t) + i t`. -/
def constMediumParamMinus (κ t : ℝ) : ℂ :=
  (((-Real.cosh (κ * t) - Real.sqrt (1 - t ^ 2 * Real.sinh (κ * t) ^ 2)) /
      Real.sinh (κ * t) : ℝ) : ℂ) +
    (t : ℂ) * Complex.I

/-- Explicit curve `\Lambda_0 = { q₀ / (s^2 - 1) | t ∈ (0, T], s ∈ {S_+(t), S_-(t)} }` in `ℂ`
on which all nonzero eigenvalues of the constant-medium 1D operator `k^2 V_{q₀}(k)` lie. -/
def constMediumSpectralCurve1D (q₀ κ : ℝ) : Set ℂ :=
  {lam : ℂ | ∃ t ∈ Set.Ioc 0 (constMediumCutoffTime κ),
    ∃ s ∈ ({constMediumParamPlus κ t, constMediumParamMinus κ t} : Set ℂ),
      lam = (q₀ : ℂ) / (s ^ 2 - 1)}

/-- Unfolding identity for `constMediumSpectralCurve1D`. -/
theorem constMediumSpectralCurve1D_def (q₀ κ : ℝ) (lam : ℂ) :
    lam ∈ constMediumSpectralCurve1D q₀ κ ↔
      ∃ t ∈ Set.Ioc 0 (constMediumCutoffTime κ),
        ∃ s ∈ ({constMediumParamPlus κ t, constMediumParamMinus κ t} : Set ℂ),
          lam = (q₀ : ℂ) / (s ^ 2 - 1) := by
  rw [constMediumSpectralCurve1D]
  rfl

private lemma constMediumParam_re_lt_zero {κ t : ℝ} (hκ : 0 < κ)
    (ht : t ∈ Set.Ioc 0 (constMediumCutoffTime κ)) {s : ℂ}
    (hs : s ∈ ({constMediumParamPlus κ t, constMediumParamMinus κ t} : Set ℂ)) :
    s.re < 0 ∧ s.im = t := by
  have hκt_pos : 0 < κ * t := mul_pos hκ ht.1
  have hsinh_pos : 0 < Real.sinh (κ * t) := by
    simpa only [Real.sinh_zero] using Real.sinh_lt_sinh.mpr hκt_pos
  have hdisc_nonneg : 0 ≤ 1 - t ^ 2 * Real.sinh (κ * t) ^ 2 :=
    sub_nonneg.mpr (sq_mul_sinh_sq_le_one hκ ht.1.le ht.2)
  have hdisc_le_one : 1 - t ^ 2 * Real.sinh (κ * t) ^ 2 ≤ 1 := by
    have : 0 ≤ t ^ 2 * Real.sinh (κ * t) ^ 2 := by positivity
    linarith
  have hsqrt_le_one : Real.sqrt (1 - t ^ 2 * Real.sinh (κ * t) ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr hdisc_le_one
  have hcosh_gt_one : 1 < Real.cosh (κ * t) := by
    have h1 : Real.cosh (κ * t) ^ 2 = 1 + Real.sinh (κ * t) ^ 2 := Real.cosh_sq' (κ * t)
    have h2 : 0 < Real.sinh (κ * t) ^ 2 := sq_pos_of_pos hsinh_pos
    have h3 : 0 < Real.cosh (κ * t) := Real.cosh_pos (κ * t)
    nlinarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl
  · refine ⟨?_, ?_⟩
    · simp only [constMediumParamPlus, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, mul_zero, Complex.ofReal_im, mul_one, sub_self, add_zero]
      exact div_neg_of_neg_of_pos (by linarith) hsinh_pos
    · simp only [constMediumParamPlus, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
  · refine ⟨?_, ?_⟩
    · simp only [constMediumParamMinus, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, mul_zero, Complex.ofReal_im, mul_one, sub_self, add_zero]
      have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - t ^ 2 * Real.sinh (κ * t) ^ 2) := Real.sqrt_nonneg _
      exact div_neg_of_neg_of_pos (by linarith) hsinh_pos
    · simp only [constMediumParamMinus, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]

/-- Every point on `constMediumSpectralCurve1D q₀ κ` for `0 < q₀` and `0 < κ` lies strictly in
the open upper half-plane `0 < lam.im`. -/
theorem constMediumSpectralCurve1D_im_pos {q₀ κ : ℝ} (hq₀ : 0 < q₀) (hκ : 0 < κ)
    {lam : ℂ} (hlam : lam ∈ constMediumSpectralCurve1D q₀ κ) :
    0 < lam.im := by
  obtain ⟨t, ht, s, hs, rfl⟩ := (constMediumSpectralCurve1D_def q₀ κ lam).mp hlam
  obtain ⟨hs_re, hs_im⟩ := constMediumParam_re_lt_zero hκ ht hs
  have hden_im : (s ^ 2 - 1).im < 0 := by
    have him : (s ^ 2 - 1).im = 2 * s.re * s.im := by
      simp only [sq, Complex.sub_im, Complex.mul_im, Complex.one_im, sub_zero]
      ring
    rw [him, hs_im]
    nlinarith [ht.1]
  rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.inv_im]
  have hns_pos : 0 < Complex.normSq (s ^ 2 - 1) := by
    refine Complex.normSq_pos.mpr fun h0 ↦ ?_
    rw [h0, Complex.zero_im] at hden_im
    exact lt_irrefl 0 hden_im
  exact mul_pos hq₀ (div_pos (neg_pos.mpr hden_im) hns_pos)

/-! ### Spectral Containment for Constant-Medium 1D Helmholtz Eigenvalues -/

private lemma exists_sq_eq_with_nonneg_im (w : ℂ) : ∃ s : ℂ, s ^ 2 = w ∧ 0 ≤ s.im := by
  let r : ℝ := Real.sqrt (w.re ^ 2 + w.im ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = w.re ^ 2 + w.im ^ 2 := Real.sq_sqrt (by positivity)
  have habs_le : |w.re| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w.im])
  have hsub_nonneg : 0 ≤ (r - w.re) / 2 := by
    have := (abs_le.mp habs_le).2
    linarith
  have hadd_nonneg : 0 ≤ (r + w.re) / 2 := by
    have := (abs_le.mp habs_le).1
    linarith
  let b : ℝ := Real.sqrt ((r - w.re) / 2)
  let a : ℝ := if 0 ≤ w.im then Real.sqrt ((r + w.re) / 2) else -Real.sqrt ((r + w.re) / 2)
  have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
  have hb_sq : b ^ 2 = (r - w.re) / 2 := Real.sq_sqrt hsub_nonneg
  have ha_sq : a ^ 2 = (r + w.re) / 2 := by
    dsimp only [a]
    split_ifs <;> simp only [neg_sq, Real.sq_sqrt hadd_nonneg]
  have hab_sq : (2 * a * b) ^ 2 = w.im ^ 2 := by
    calc (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
      _ = 4 * ((r + w.re) / 2) * ((r - w.re) / 2) := by rw [ha_sq, hb_sq]
      _ = r ^ 2 - w.re ^ 2 := by ring
      _ = w.im ^ 2 := by linarith
  have hab_eq : 2 * a * b = w.im := by
    by_cases him : 0 ≤ w.im
    · have ha_nonneg : 0 ≤ a := by
        dsimp only [a]; split_ifs; exact Real.sqrt_nonneg _
      have hprod_nonneg : 0 ≤ 2 * a * b := by positivity
      nlinarith
    · push Not at him
      have ha_nonpos : a ≤ 0 := by
        simp only [a, not_le.mpr him, ↓reduceIte, neg_nonpos]
        exact Real.sqrt_nonneg _
      have hprod_nonpos : 2 * a * b ≤ 0 := by nlinarith
      nlinarith
  let s : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hs_re : s.re = a := by simp [s]
  have hs_im : s.im = b := by simp [s]
  refine ⟨s, ?_, ?_⟩
  · apply Complex.ext
    · rw [sq, Complex.mul_re, hs_re, hs_im]; linarith
    · rw [sq, Complex.mul_im, hs_re, hs_im]; linarith
  · rw [hs_im]; exact hb_nonneg

private lemma const_on_Icc_of_deriv_eq_zero {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Set.Icc 0 L))
    (hf_deriv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt f 0 x) :
    f L = f 0 := by
  have hre_cont : ContinuousOn (fun x : ℝ ↦ (f x).re) (Set.Icc 0 L) :=
    Complex.continuous_re.comp_continuousOn hf_cont
  have him_cont : ContinuousOn (fun x : ℝ ↦ (f x).im) (Set.Icc 0 L) :=
    Complex.continuous_im.comp_continuousOn hf_cont
  have hre_diff : DifferentiableOn ℝ (fun x : ℝ ↦ (f x).re) (interior (Set.Icc 0 L)) := by
    rw [interior_Icc]
    intro x hx
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hf_deriv x hx)).differentiableAt
      |>.differentiableWithinAt
  have him_diff : DifferentiableOn ℝ (fun x : ℝ ↦ (f x).im) (interior (Set.Icc 0 L)) := by
    rw [interior_Icc]
    intro x hx
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hf_deriv x hx)).differentiableAt
      |>.differentiableWithinAt
  have hre_deriv : ∀ x ∈ interior (Set.Icc 0 L), deriv (fun t : ℝ ↦ (f t).re) x = 0 := by
    rw [interior_Icc]
    intro x hx
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hf_deriv x hx)).deriv
  have him_deriv : ∀ x ∈ interior (Set.Icc 0 L), deriv (fun t : ℝ ↦ (f t).im) x = 0 := by
    rw [interior_Icc]
    intro x hx
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hf_deriv x hx)).deriv
  have hre_anti := antitoneOn_of_deriv_nonpos (convex_Icc 0 L) hre_cont hre_diff
    (fun x hx ↦ (hre_deriv x hx).le)
  have hre_mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 L) hre_cont hre_diff
    (fun x hx ↦ (hre_deriv x hx).ge)
  have him_anti := antitoneOn_of_deriv_nonpos (convex_Icc 0 L) him_cont him_diff
    (fun x hx ↦ (him_deriv x hx).le)
  have him_mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 L) him_cont him_diff
    (fun x hx ↦ (him_deriv x hx).ge)
  have h0 : (0 : ℝ) ∈ Set.Icc 0 L := left_mem_Icc.mpr hL.le
  have hL_mem : L ∈ Set.Icc 0 L := right_mem_Icc.mpr hL.le
  apply Complex.ext
  · exact le_antisymm (hre_anti h0 hL_mem hL.le) (hre_mono h0 hL_mem hL.le)
  · exact le_antisymm (him_anti h0 hL_mem hL.le) (him_mono h0 hL_mem hL.le)

/-- Every nontrivial solution of the constant-medium 1D homogeneous Helmholtz eigenvalue problem
with `q(x) = q₀ > 0` has eigenvalue `lam` on `constMediumSpectralCurve1D q₀ (k * L)`. -/
theorem mem_constMediumSpectralCurve1D_of_homogeneousHelmholtz1D {k L q₀ : ℝ}
    (hk : 0 < k) (hL : 0 < L) (hq₀ : 0 < q₀) {lam : ℂ} (hlam : lam ≠ 0)
    {u : ℝ → ℂ} (hu : HomogeneousHelmholtz1D k L (fun _ ↦ q₀) lam u)
    (hu_ne : ∃ x ∈ Set.Icc 0 L, u x ≠ 0) :
    lam ∈ constMediumSpectralCurve1D q₀ (k * L) := by
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hq₀_ne : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀.ne'
  have hu0_ne : u 0 ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hne⟩ := hu_ne
    exact hne (homogeneousHelmholtz1D_eq_zero_of_zero_at_zero continuousOn_const hu h0 x hx)
  have hlam_im_pos : 0 < lam.im := by
    have hlhs_pos : 0 < k * (‖u 0‖ ^ 2 + ‖u L‖ ^ 2) := by
      have h0 : 0 < ‖u 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0_ne)
      positivity
    have hid := homogeneousHelmholtz1D_boundary_energy_identity continuousOn_const hlam hu
    have hint_nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, q₀ * ‖u x‖ ^ 2 :=
      intervalIntegral.integral_nonneg hL.le fun x _ ↦ mul_nonneg hq₀.le (sq_nonneg _)
    by_contra hle
    push Not at hle
    have hfac_nonpos : k ^ 2 * lam.im / Complex.normSq lam ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) hle)
        (Complex.normSq_nonneg lam)
    have hrhs_nonpos :
        (k ^ 2 * lam.im / Complex.normSq lam) * ∫ x in (0 : ℝ)..L, q₀ * ‖u x‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hfac_nonpos hint_nonneg
    linarith
  let w : ℂ := 1 + (q₀ : ℂ) / lam
  have hw_im_neg : w.im < 0 := by
    dsimp only [w]
    rw [Complex.add_im, Complex.one_im, zero_add, div_eq_mul_inv, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im]
    have hns_pos : 0 < Complex.normSq lam := Complex.normSq_pos.mpr hlam
    exact mul_neg_of_pos_of_neg hq₀
      (div_neg_of_neg_of_pos (neg_neg_of_pos hlam_im_pos) hns_pos)
  obtain ⟨s, hs_sq, hs_im_nonneg⟩ := exists_sq_eq_with_nonneg_im w
  have hs2_im : (s ^ 2).im = 2 * s.re * s.im := by
    simp only [sq, Complex.mul_im]; ring
  rw [hs_sq] at hs2_im
  have hs_im_pos : 0 < s.im := by
    refine lt_of_le_of_ne hs_im_nonneg fun h0 ↦ ?_
    rw [← h0, mul_zero] at hs2_im
    linarith
  have hs_re_neg : s.re < 0 := by nlinarith
  have hs_sub_one_ne : s ^ 2 - 1 ≠ 0 := by
    rw [hs_sq]; dsimp only [w]
    have h1 : (1 + (q₀ : ℂ) / lam) - 1 = (q₀ : ℂ) / lam := by ring
    rw [h1]
    exact div_ne_zero hq₀_ne hlam
  have hlam_eq : lam = (q₀ : ℂ) / (s ^ 2 - 1) := by
    have h1 : s ^ 2 - 1 = (q₀ : ℂ) / lam := by rw [hs_sq]; dsimp only [w]; ring
    rw [h1, div_div_cancel₀ hq₀_ne]
  -- Extract C^2 jet and solve u'' + k^2 s^2 u = 0 via integrating factors
  obtain ⟨_, hu_cd, hu_ode, hu_bc0, hu_bcL⟩ :=
    (homogeneousHelmholtz1D_def k L (fun _ ↦ q₀) lam u).mp hu
  obtain ⟨J, hzero, hjet_cont, hjet_deriv⟩ :=
    TauCeti.contDiffOn_Icc_iff_exists_continuous_jet.mp hu_cd
  have hJ0_within : ∀ x ∈ Set.Icc 0 L, HasDerivWithinAt (J 0) (J 1 x) (Set.Icc 0 L) x :=
    fun x hx ↦ TauCeti.hasDerivWithinAt_Icc_of_continuousOn
      (hjet_cont 0 (by norm_num)) (hjet_cont 1 (by norm_num)) (hjet_deriv 0 (by norm_num)) hx
  have hu_dw : ∀ x ∈ Set.Icc 0 L, derivWithin u (Set.Icc 0 L) x = J 1 x := fun x hx ↦
    ((hJ0_within x hx).congr hzero.symm (hzero hx).symm).derivWithin (uniqueDiffOn_Icc hL x hx)
  have hJ0_0 : J 0 0 = u 0 := hzero (left_mem_Icc.mpr hL.le)
  have hJ0_L : J 0 L = u L := hzero (right_mem_Icc.mpr hL.le)
  have hJ1_0 : J 1 0 = -Complex.I * (k : ℂ) * u 0 := by
    rw [← hu_dw 0 (left_mem_Icc.mpr hL.le)]
    calc derivWithin u (Set.Icc 0 L) 0 = -(-derivWithin u (Set.Icc 0 L) 0) := by ring
      _ = -(Complex.I * (k : ℂ) * u 0) := by rw [hu_bc0]
      _ = -Complex.I * (k : ℂ) * u 0 := by ring
  have hJ1_L : J 1 L = Complex.I * (k : ℂ) * u L := by
    rw [← hu_dw L (right_mem_Icc.mpr hL.le), hu_bcL]
  have hd2_eq := deriv_deriv_eq_jet_two hzero hjet_deriv
  let μ : ℂ := Complex.I * (k : ℂ) * s
  have hμ_sq : μ ^ 2 = -((k : ℂ) ^ 2 * s ^ 2) := by
    dsimp only [μ]
    calc (Complex.I * (k : ℂ) * s) ^ 2 = Complex.I ^ 2 * ((k : ℂ) ^ 2 * s ^ 2) := by ring
      _ = -((k : ℂ) ^ 2 * s ^ 2) := by rw [Complex.I_sq]; ring
  have hJ2_eq : ∀ x ∈ Set.Ioo 0 L, J 2 x = μ ^ 2 * J 0 x := by
    intro x hx
    have h1 := hu_ode x hx
    dsimp only [w] at hs_sq
    rw [hd2_eq x hx, ← hzero (Set.Ioo_subset_Icc_self hx), ← hs_sq] at h1
    rw [hμ_sq]
    linear_combination h1
  let P : ℝ → ℂ := fun x ↦ (J 1 x + μ * J 0 x) * Complex.exp (-μ * (x : ℂ))
  let Q : ℝ → ℂ := fun x ↦ (J 1 x - μ * J 0 x) * Complex.exp (μ * (x : ℂ))
  have hP_cont : ContinuousOn P (Set.Icc 0 L) :=
    ((hjet_cont 1 (by norm_num)).add (continuousOn_const.mul (hjet_cont 0 (by norm_num)))).mul
      (continuous_cexp_ik (-μ)).continuousOn
  have hQ_cont : ContinuousOn Q (Set.Icc 0 L) :=
    ((hjet_cont 1 (by norm_num)).sub (continuousOn_const.mul (hjet_cont 0 (by norm_num)))).mul
      (continuous_cexp_ik μ).continuousOn
  have hP_deriv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt P 0 x := by
    intro x hx
    have hd1 : HasDerivAt (fun t : ℝ ↦ J 1 t + μ * J 0 t) (J 2 x + μ * J 1 x) x :=
      (hjet_deriv 1 (by norm_num) x hx).add ((hjet_deriv 0 (by norm_num) x hx).const_mul μ)
    have hd2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-μ * (t : ℂ)))
        (-μ * Complex.exp (-μ * (x : ℂ))) x := hasDerivAt_cexp_mul_real (-μ) x
    convert hd1.mul hd2 using 1
    rw [hJ2_eq x hx]; ring
  have hQ_deriv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt Q 0 x := by
    intro x hx
    have hd1 : HasDerivAt (fun t : ℝ ↦ J 1 t - μ * J 0 t) (J 2 x - μ * J 1 x) x :=
      (hjet_deriv 1 (by norm_num) x hx).sub ((hjet_deriv 0 (by norm_num) x hx).const_mul μ)
    have hd2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (μ * (t : ℂ)))
        (μ * Complex.exp (μ * (x : ℂ))) x := hasDerivAt_cexp_mul_real μ x
    convert hd1.mul hd2 using 1
    rw [hJ2_eq x hx]; ring
  have hPL : P L = P 0 := const_on_Icc_of_deriv_eq_zero hL hP_cont hP_deriv
  have hQL : Q L = Q 0 := const_on_Icc_of_deriv_eq_zero hL hQ_cont hQ_deriv
  have heq1 : (s - 1) * u 0 = (s + 1) * u L * Complex.exp (-μ * (L : ℂ)) := by
    have h0 : P 0 = Complex.I * (k : ℂ) * ((s - 1) * u 0) := by
      dsimp only [P, μ]
      rw [hJ0_0, hJ1_0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      ring
    have hL_eq : P L = Complex.I * (k : ℂ) * ((s + 1) * u L * Complex.exp (-μ * (L : ℂ))) := by
      dsimp only [P, μ]
      rw [hJ0_L, hJ1_L]; ring
    rw [hL_eq, h0] at hPL
    exact (mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hk_ne) hPL).symm
  have heq2 : (s + 1) * u 0 = (s - 1) * u L * Complex.exp (μ * (L : ℂ)) := by
    have h0 : Q 0 = -Complex.I * (k : ℂ) * ((s + 1) * u 0) := by
      dsimp only [Q, μ]
      rw [hJ0_0, hJ1_0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      ring
    have hL_eq : Q L = -Complex.I * (k : ℂ) * ((s - 1) * u L * Complex.exp (μ * (L : ℂ))) := by
      dsimp only [Q, μ]
      rw [hJ0_L, hJ1_L]; ring
    rw [hL_eq, h0] at hQL
    exact (mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hk_ne) hQL).symm
  have huL_ne : u L ≠ 0 := by
    intro hL0
    rw [hL0, mul_zero, zero_mul] at heq1 heq2
    have hs1 : s - 1 = 0 := (mul_eq_zero.mp heq1).resolve_right hu0_ne
    have hs2 : s + 1 = 0 := (mul_eq_zero.mp heq2).resolve_right hu0_ne
    have htwo : (2 : ℂ) = 0 := by linear_combination hs2 - hs1
    norm_num at htwo
  have hsec : (s - 1) ^ 2 * Complex.exp (μ * (L : ℂ)) =
      (s + 1) ^ 2 * Complex.exp (-μ * (L : ℂ)) := by
    have hprod :
        ((s - 1) ^ 2 * Complex.exp (μ * (L : ℂ))) * (u 0 * u L) =
          ((s + 1) ^ 2 * Complex.exp (-μ * (L : ℂ))) * (u 0 * u L) := by
      calc ((s - 1) ^ 2 * Complex.exp (μ * (L : ℂ))) * (u 0 * u L)
          = ((s - 1) * u 0) * ((s - 1) * u L * Complex.exp (μ * (L : ℂ))) := by ring
        _ = ((s + 1) * u L * Complex.exp (-μ * (L : ℂ))) * ((s + 1) * u 0) := by
            rw [heq1, ← heq2]
        _ = ((s + 1) ^ 2 * Complex.exp (-μ * (L : ℂ))) * (u 0 * u L) := by ring
    exact mul_right_cancel₀ (mul_ne_zero hu0_ne huL_ne) hprod
  -- Take moduli squared of the secular equation
  let a : ℝ := s.re
  let t : ℝ := s.im
  let κ : ℝ := k * L
  have hκ_pos : 0 < κ := mul_pos hk hL
  have hμL_re : (μ * (L : ℂ)).re = -κ * t := by
    dsimp only [μ, κ, t]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnorm_exp_pos :
      Complex.normSq (Complex.exp (μ * (L : ℂ))) = Real.exp (-2 * κ * t) := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, hμL_re, ← Real.exp_nat_mul]
    congr 1; ring
  have hnorm_exp_neg :
      Complex.normSq (Complex.exp (-μ * (L : ℂ))) = Real.exp (2 * κ * t) := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, neg_mul, Complex.neg_re, hμL_re,
      ← Real.exp_nat_mul]
    congr 1; ring
  have hns_sub : Complex.normSq (s - 1) = (a - 1) ^ 2 + t ^ 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero, a, t]
    ring
  have hns_add : Complex.normSq (s + 1) = (a + 1) ^ 2 + t ^ 2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, add_zero, a, t]
    ring
  have hsec_ns := congrArg Complex.normSq hsec
  simp only [sq, Complex.normSq_mul, hns_sub, hnorm_exp_pos, hns_add, hnorm_exp_neg] at hsec_ns
  simp only [← sq] at hsec_ns
  have hsec_real :
      ((a - 1) ^ 2 + t ^ 2) * Real.exp (-κ * t) =
        ((a + 1) ^ 2 + t ^ 2) * Real.exp (κ * t) := by
    have hlhs_nonneg : 0 ≤ ((a - 1) ^ 2 + t ^ 2) * Real.exp (-κ * t) := by positivity
    have hrhs_nonneg : 0 ≤ ((a + 1) ^ 2 + t ^ 2) * Real.exp (κ * t) := by positivity
    have hsq_eq :
        (((a - 1) ^ 2 + t ^ 2) * Real.exp (-κ * t)) ^ 2 =
          (((a + 1) ^ 2 + t ^ 2) * Real.exp (κ * t)) ^ 2 := by
      have he1 : Real.exp (-κ * t) ^ 2 = Real.exp (-2 * κ * t) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have he2 : Real.exp (κ * t) ^ 2 = Real.exp (2 * κ * t) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      calc (((a - 1) ^ 2 + t ^ 2) * Real.exp (-κ * t)) ^ 2
          = ((a - 1) ^ 2 + t ^ 2) ^ 2 * Real.exp (-κ * t) ^ 2 := by ring
        _ = ((a - 1) ^ 2 + t ^ 2) ^ 2 * Real.exp (-2 * κ * t) := by rw [he1]
        _ = ((a + 1) ^ 2 + t ^ 2) ^ 2 * Real.exp (2 * κ * t) := hsec_ns
        _ = ((a + 1) ^ 2 + t ^ 2) ^ 2 * Real.exp (κ * t) ^ 2 := by rw [he2]
        _ = (((a + 1) ^ 2 + t ^ 2) * Real.exp (κ * t)) ^ 2 := by ring
    nlinarith
  have hquad_hyp :
      (a ^ 2 + 1 + t ^ 2) * Real.sinh (κ * t) + 2 * a * Real.cosh (κ * t) = 0 := by
    rw [Real.sinh_eq, Real.cosh_eq, ← neg_mul]
    linear_combination -(1 / 2 : ℝ) * hsec_real
  have hsq_sinh :
      (a * Real.sinh (κ * t) + Real.cosh (κ * t)) ^ 2 = 1 - t ^ 2 * Real.sinh (κ * t) ^ 2 := by
    have hcosh_id : Real.cosh (κ * t) ^ 2 - Real.sinh (κ * t) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq (κ * t)
    linear_combination Real.sinh (κ * t) * hquad_hyp + hcosh_id
  have hdisc_nonneg : 0 ≤ 1 - t ^ 2 * Real.sinh (κ * t) ^ 2 := by
    rw [← hsq_sinh]; exact sq_nonneg _
  have hsq_le_one : t ^ 2 * Real.sinh (κ * t) ^ 2 ≤ 1 := sub_nonneg.mp hdisc_nonneg
  have ht_le_T : t ≤ constMediumCutoffTime κ :=
    le_constMediumCutoffTime_of_sq_mul_sinh_sq_le_one hκ_pos hs_im_pos.le hsq_le_one
  have hκt_pos : 0 < κ * t := mul_pos hκ_pos hs_im_pos
  have hsinh_ne : Real.sinh (κ * t) ≠ 0 := Real.sinh_eq_zero.not.mpr hκt_pos.ne'
  let r : ℝ := Real.sqrt (1 - t ^ 2 * Real.sinh (κ * t) ^ 2)
  have hr_sq : r ^ 2 = 1 - t ^ 2 * Real.sinh (κ * t) ^ 2 := Real.sq_sqrt hdisc_nonneg
  have hlin_cases :
      a * Real.sinh (κ * t) + Real.cosh (κ * t) = r ∨
        a * Real.sinh (κ * t) + Real.cosh (κ * t) = -r := by
    have hfac :
        (a * Real.sinh (κ * t) + Real.cosh (κ * t) - r) *
          (a * Real.sinh (κ * t) + Real.cosh (κ * t) + r) = 0 := by
      linear_combination hsq_sinh - hr_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hs_eq : s = ((a : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [a, t]
  rw [constMediumSpectralCurve1D_def]
  refine ⟨t, ⟨hs_im_pos, ht_le_T⟩, s, ?_, hlam_eq⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hlin_cases with hplus | hminus
  · left
    have ha_eq : a = (-Real.cosh (κ * t) + r) / Real.sinh (κ * t) := by
      have : a * Real.sinh (κ * t) = -Real.cosh (κ * t) + r := by linear_combination hplus
      exact eq_div_of_mul_eq hsinh_ne this
    rw [hs_eq, ha_eq]
    rfl
  · right
    have ha_eq : a = (-Real.cosh (κ * t) - r) / Real.sinh (κ * t) := by
      have : a * Real.sinh (κ * t) = -Real.cosh (κ * t) - r := by linear_combination hminus
      exact eq_div_of_mul_eq hsinh_ne this
    rw [hs_eq, ha_eq]
    rfl

/-- Every nonzero spectral value of the constant-medium 1D operator `k ^ 2 • V_{q₀}(k)` on
`L^2(0, L)` lies on the explicit curve `constMediumSpectralCurve1D q₀ (k * L)`. -/
theorem mem_constMediumSpectralCurve1D_of_spectrum {k L q₀ : ℝ}
    (hk : 0 < k) (hL : 0 < L) (hq₀ : 0 < q₀) {lam : ℂ} (hlam : lam ≠ 0)
    (hlam_spec : lam ∈ spectrum ℂ
      ((k : ℂ) ^ 2 • volumePotential1D k L hk hL (fun _ ↦ (q₀ : ℂ))
        (memLp_top_const (q₀ : ℂ)))) :
    lam ∈ constMediumSpectralCurve1D q₀ (k * L) := by
  let T := (k : ℂ) ^ 2 • volumePotential1D k L hk hL (fun _ ↦ (q₀ : ℂ))
    (memLp_top_const (q₀ : ℂ))
  have hT_comp : IsCompactOperator T :=
    (isCompactOperator_volumePotential1D hk hL (memLp_top_const (q₀ : ℂ))).smul ((k : ℂ) ^ 2)
  obtain ⟨φ, hφ_ne, hφ_eig⟩ :=
    exists_eigenvector_of_mem_spectrum_of_isCompactOperator hT_comp hlam_spec hlam
  let g : ℝ → ℂ := fun y ↦ (k : ℂ) ^ 2 * ((q₀ : ℂ) / lam) * (φ : ℝ → ℂ) y
  let u : ℝ → ℂ := greenTransform1D k L g
  have hφ_int : IntervalIntegrable (φ : ℝ → ℂ) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    have h1 : IntegrableOn (φ : ℝ → ℂ) (domain1D L) volume := by
      simpa only [measure1D_def, IntegrableOn] using (Lp.memLp φ).integrable one_le_two
    rw [domain1D_def] at h1
    exact h1.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hg_int : IntervalIntegrable g volume 0 L :=
    hφ_int.const_mul ((k : ℂ) ^ 2 * ((q₀ : ℂ) / lam))
  have hu_cont : ContinuousOn u (Set.Icc 0 L) :=
    continuousOn_greenTransform1D_of_intervalIntegrable hL hg_int
  have hφ_ae_u : (φ : ℝ → ℂ) =ᵐ[measure1D L] u := by
    have h1 := volumePotential1D_ae_eq_greenTransform1D
      (a := fun _ ↦ (q₀ : ℂ)) hk hL (memLp_top_const (q₀ : ℂ)) (Lp.memLp φ)
    rw [Lp.toLp_coeFn] at h1
    have h2 := Lp.coeFn_smul lam φ
    have h3 := Lp.coeFn_smul ((k : ℂ) ^ 2)
      (volumePotential1D k L hk hL (fun _ ↦ (q₀ : ℂ)) (memLp_top_const (q₀ : ℂ)) φ)
    have heig_fn : ∀ x, (T φ : ℝ → ℂ) x = ((lam • φ : Lp ℂ 2 (measure1D L)) : ℝ → ℂ) x :=
      fun x ↦ congrFun (congrArg (fun f : Lp ℂ 2 (measure1D L) ↦ (f : ℝ → ℂ)) hφ_eig) x
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    have hx_eq := heig_fn x
    dsimp only [T] at hx_eq
    rw [smul_apply, hx3, Pi.smul_apply, smul_eq_mul, hx2, Pi.smul_apply, smul_eq_mul] at hx_eq
    have hmul : lam * (φ : ℝ → ℂ) x = lam * u x := by
      calc lam * (φ : ℝ → ℂ) x =
            (k : ℂ) ^ 2 *
              ((volumePotential1D k L hk hL (fun _ ↦ (q₀ : ℂ))
                (memLp_top_const (q₀ : ℂ)) φ : ℝ → ℂ) x) :=
            hx_eq.symm
        _ = (k : ℂ) ^ 2 * greenTransform1D k L (fun y ↦ (q₀ : ℂ) * (φ : ℝ → ℂ) y) x :=
            congrArg ((k : ℂ) ^ 2 * ·) hx1
        _ = lam * greenTransform1D k L g x := by
            rw [greenTransform1D_def, greenTransform1D_def,
              ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun y _ ↦ ?_
            dsimp only [g]
            field_simp [hlam]
    exact mul_left_cancel₀ hlam hmul
  have hu_mem : MemLp u 2 (measure1D L) := (Lp.memLp φ).ae_eq hφ_ae_u
  have hu_toLp : hu_mem.toLp u = φ := by
    rw [Lp.ext_iff]
    exact hu_mem.coeFn_toLp.trans hφ_ae_u.symm
  have hq₀_top : MemLp (fun _ : ℝ ↦ q₀) ⊤ (measure1D L) := memLp_top_const q₀
  have hq₀_ofReal : hq₀_top.ofReal = memLp_top_const (q₀ : ℂ) := Subsingleton.elim _ _
  have heig_u :
      ((k : ℂ) ^ 2 • volumePotential1D k L hk hL (fun _ ↦ (q₀ : ℂ)) hq₀_top.ofReal)
        (hu_mem.toLp u) = lam • (hu_mem.toLp u) := by
    rw [hq₀_ofReal, hu_toLp]
    exact hφ_eig
  have hhom : HomogeneousHelmholtz1D k L (fun _ ↦ q₀) lam u :=
    (eigen_volumePotential1D_iff hk hL hq₀_top continuousOn_const hlam hu_mem hu_cont).mp heig_u
  have hu_ne : ∃ x ∈ Set.Icc 0 L, u x ≠ 0 := by
    by_contra hall_zero
    push Not at hall_zero
    have hφ_zero : φ = 0 := by
      have hdom : ∀ᵐ x ∂measure1D L, x ∈ domain1D L := by
        rw [measure1D_def]; exact ae_restrict_mem (measurableSet_domain1D L)
      ext
      filter_upwards [hφ_ae_u, Lp.coeFn_zero ℂ 2 (measure1D L), hdom] with x hx h0 hxD
      have hx_icc : x ∈ Set.Icc 0 L := Set.Ioo_subset_Icc_self (mem_domain1D_iff.mp hxD)
      simp only [Pi.zero_apply] at h0
      rw [hx, hall_zero x hx_icc, h0]
    exact hφ_ne hφ_zero
  exact mem_constMediumSpectralCurve1D_of_homogeneousHelmholtz1D hk hL hq₀ hlam hhom hu_ne

end Papers.arxiv_2610_23428
