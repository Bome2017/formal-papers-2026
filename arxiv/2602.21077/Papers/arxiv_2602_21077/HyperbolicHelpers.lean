module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Constantin, Nicolas Gindrier, Otmar
   Scherzer, "Pressure beneath a periodic travelling water-wave in constant-vorticity flow over
   a flat bed", arXiv:2602.21077 (v3), https://arxiv.org/abs/2602.21077. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21077.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hyperbolic and Calculus Helpers for Rotational Water-Wave Dispersion and Pressure

Elementary monotonicity, positivity, and bijection properties of hyperbolic functions (`sinh`,
`cosh`, `tanh`), dispersion-branch functions, and threshold functions used in the analysis of
linearized periodic water waves with constant vorticity.

## Main declarations

- `sinh_pos_of_pos`, `cosh_pos`, `one_lt_cosh_of_ne_zero`, `tanh_pos_of_pos`, `tanh_lt_one`,
  `self_lt_sinh_of_pos`, `tanh_lt_self_of_pos`: positivity and elementary bounds for
  hyperbolic functions.
- `hasDerivAt_tanh`, `hasDerivAt_tanh_div_self`, `tanh_div_self_strictAntiOn`,
  `tanh_div_self_mem_Ioo`: derivative and strict decrease of `s ↦ tanh s / s` on `(0, ∞)`.
- `tanh_div_sub_tanh_pos`, `tanh_div_sub_tanh_strictAntiOn`, `exists_tanh_div_sub_tanh_eq`,
  `tanh_div_sub_tanh_bijOn`: strictly decreasing bijection `s ↦ tanh s / (s - tanh s)` from
  `(0, ∞)` onto `(0, ∞)`.
- `mul_cosh_sub_sinh_pos_of_pos`, `mul_cosh_sq_sub_sinh_pos_of_pos`,
  `add_sinh_div_add_mul_cosh_strictAntiOn`, `bedSurfaceVorticitySq_eq`,
  `stationaryVorticitySq_lt_bedSurfaceVorticitySq`: auxiliary hyperbolic inequalities and
  vorticity-threshold identities.
- `dispersionBranchPlus_pos`, `dispersionBranchMinus_neg`, `dispersionBranchPlus_strictMonoOn`,
  `dispersionBranchMinus_strictAntiOn`: sign and strict monotonicity of the quadratic dispersion
  branches on `(0, ∞)`.

## Source correspondence

- `\label{eqfc2}`: `dispersionBranchPlus_pos`, `dispersionBranchMinus_neg`,
  `dispersionBranchPlus_strictMonoOn`, `dispersionBranchMinus_strictAntiOn`.
- `\label{sec:sw}`: `tanh_div_sub_tanh_pos`, `tanh_div_sub_tanh_strictAntiOn`,
  `exists_tanh_div_sub_tanh_eq`, `tanh_div_sub_tanh_bijOn`.
- `\label{bol}`, `\label{sec:cas3dyn}`, `\label{sec:cas4dyn}`: `mul_cosh_sub_sinh_pos_of_pos`,
  `mul_cosh_sq_sub_sinh_pos_of_pos`, `add_sinh_div_add_mul_cosh_strictAntiOn`,
  `bedSurfaceVorticitySq_eq`, `stationaryVorticitySq_lt_bedSurfaceVorticitySq`.
-/

@[expose] public section

namespace Papers.arxiv_2602_21077

/-- For `s > 0`, `sinh s > 0`. -/
theorem sinh_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < Real.sinh s :=
  Real.sinh_pos_iff.mpr hs

/-- For all `s : ℝ`, `cosh s > 0`. -/
theorem cosh_pos (s : ℝ) : 0 < Real.cosh s :=
  Real.cosh_pos s

/-- For `s ≠ 0`, `1 < cosh s`. -/
theorem one_lt_cosh_of_ne_zero {s : ℝ} (hs : s ≠ 0) : 1 < Real.cosh s := by
  have h1 : 1 ≤ Real.cosh s := Real.one_le_cosh s
  refine lt_of_le_of_ne h1 ?_
  intro h
  have hsq : Real.cosh s ^ 2 - Real.sinh s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq s
  rw [← h] at hsq
  have hsinh : Real.sinh s = 0 := by nlinarith
  exact hs (Real.sinh_eq_zero.mp hsinh)

/-- For `s > 0`, `0 < tanh s`. -/
theorem tanh_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < Real.tanh s := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_of_pos hs) (cosh_pos s)

/-- For all `s : ℝ`, `tanh s < 1`. -/
theorem tanh_lt_one (s : ℝ) : Real.tanh s < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (cosh_pos s)]
  exact Real.sinh_lt_cosh s

/-- Derivative of `Real.tanh` at any `s : ℝ` is `(Real.cosh s)⁻¹ ^ 2`. -/
theorem hasDerivAt_tanh (s : ℝ) : HasDerivAt Real.tanh ((Real.cosh s)⁻¹ ^ 2) s := by
  have h1 : HasDerivAt (fun x ↦ Real.sinh x / Real.cosh x)
      ((Real.cosh s * Real.cosh s - Real.sinh s * Real.sinh s) / Real.cosh s ^ 2) s :=
    (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) (cosh_pos s).ne'
  have hfun : (fun x ↦ Real.sinh x / Real.cosh x) = Real.tanh := by
    ext x
    exact (Real.tanh_eq_sinh_div_cosh x).symm
  rw [hfun] at h1
  convert h1 using 1
  have hsq : Real.cosh s * Real.cosh s - Real.sinh s * Real.sinh s = 1 := by
    linear_combination Real.cosh_sq_sub_sinh_sq s
  rw [hsq, inv_pow, one_div]

/-- For `s > 0`, `s < sinh s`. -/
theorem self_lt_sinh_of_pos {s : ℝ} (hs : 0 < s) : s < Real.sinh s := by
  have h : StrictMonoOn (fun x ↦ Real.sinh x - x) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      have hd : HasDerivAt (fun t ↦ Real.sinh t - t) (Real.cosh x - 1) x :=
        (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      rw [hd.deriv]
      linarith [one_lt_cosh_of_ne_zero hx.ne']
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  have hlt := h h0 (le_of_lt hs) hs
  simp only [Real.sinh_zero, sub_self] at hlt
  linarith

/-- For `s > 0`, `s cosh s - sinh s > 0`. -/
theorem mul_cosh_sub_sinh_pos_of_pos {s : ℝ} (hs : 0 < s) :
    0 < s * Real.cosh s - Real.sinh s := by
  have h : StrictMonoOn (fun x ↦ x * Real.cosh x - Real.sinh x) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      have hd : HasDerivAt (fun t ↦ t * Real.cosh t - Real.sinh t) (x * Real.sinh x) x := by
        have hmul : HasDerivAt (fun t : ℝ ↦ t * Real.cosh t)
            (1 * Real.cosh x + x * Real.sinh x) x :=
          (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
        convert hmul.sub (Real.hasDerivAt_sinh x) using 1
        ring
      rw [hd.deriv]
      exact mul_pos hx (sinh_pos_of_pos hx)
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  have hlt := h h0 (le_of_lt hs) hs
  simp only [zero_mul, Real.sinh_zero, sub_self] at hlt
  exact hlt

/-- For `s > 0`, `tanh s < s`. -/
theorem tanh_lt_self_of_pos {s : ℝ} (hs : 0 < s) : Real.tanh s < s := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (cosh_pos s)]
  exact sub_pos.mp (mul_cosh_sub_sinh_pos_of_pos hs)

/-- For `0 ≤ s < 1`, `cosh s ≤ (1 - s ^ 2)⁻¹`. -/
theorem cosh_le_inv_one_sub_sq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Real.cosh s ≤ (1 - s ^ 2)⁻¹ := by
  have h1m : 0 < 1 - s := sub_pos.mpr hs1
  have h1p : 0 < 1 + s := by linarith
  have h1s2 : 0 < 1 - s ^ 2 := by nlinarith
  have hexp_neg : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  have hexp_pos : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hub_pos : Real.exp s ≤ (1 - s)⁻¹ := by
    rw [← inv_inv (Real.exp s), ← Real.exp_neg]
    exact inv_anti₀ h1m hexp_neg
  have hub_neg : Real.exp (-s) ≤ (1 + s)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ h1p hexp_pos
  rw [Real.cosh_eq]
  have hsum : ((1 - s)⁻¹ + (1 + s)⁻¹) / 2 = (1 - s ^ 2)⁻¹ := by
    rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
    have h1 : (1 - s)⁻¹ * (1 - s ^ 2) = 1 + s := by
      have : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
      rw [this, ← mul_assoc, inv_mul_cancel₀ h1m.ne', one_mul]
    have h2 : (1 + s)⁻¹ * (1 - s ^ 2) = 1 - s := by
      have : 1 - s ^ 2 = (1 + s) * (1 - s) := by ring
      rw [this, ← mul_assoc, inv_mul_cancel₀ h1p.ne', one_mul]
    have h3 : ((1 - s)⁻¹ + (1 + s)⁻¹) * (1 - s ^ 2) = 2 := by linear_combination h1 + h2
    calc
      (1 - s)⁻¹ + (1 + s)⁻¹ = ((1 - s)⁻¹ + (1 + s)⁻¹) * (1 - s ^ 2) * (1 - s ^ 2)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ h1s2.ne', mul_one]
      _ = (1 - s ^ 2)⁻¹ * 2 := by rw [h3]; ring
  linarith

/-- For `0 < s < 1`, `s * (1 - s ^ 2) < tanh s`. -/
theorem mul_one_sub_sq_lt_tanh {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    s * (1 - s ^ 2) < Real.tanh s := by
  have h1s2 : 0 < 1 - s ^ 2 := by nlinarith
  rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (cosh_pos s)]
  have hcosh : Real.cosh s ≤ (1 - s ^ 2)⁻¹ := cosh_le_inv_one_sub_sq (le_of_lt hs0) hs1
  have hsinh : s < Real.sinh s := self_lt_sinh_of_pos hs0
  calc
    s * (1 - s ^ 2) * Real.cosh s ≤ s * (1 - s ^ 2) * (1 - s ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left hcosh (mul_nonneg (le_of_lt hs0) (le_of_lt h1s2))
    _ = s := by rw [mul_assoc, mul_inv_cancel₀ h1s2.ne', mul_one]
    _ < Real.sinh s := hsinh

/-- For `s > 0`, `s * (cosh s)^2 - sinh s > 0`. -/
theorem mul_cosh_sq_sub_sinh_pos_of_pos {s : ℝ} (hs : 0 < s) :
    0 < s * Real.cosh s ^ 2 - Real.sinh s := by
  have h1 : 0 < s * Real.cosh s - Real.sinh s := mul_cosh_sub_sinh_pos_of_pos hs
  have h2 : 1 < Real.cosh s := one_lt_cosh_of_ne_zero hs.ne'
  have hc : 0 < Real.cosh s := cosh_pos s
  have h3 : s * Real.cosh s < s * Real.cosh s ^ 2 := by nlinarith [mul_pos hs hc]
  linarith

/-- Derivative of `s ↦ tanh s / s` at `s ≠ 0`. -/
theorem hasDerivAt_tanh_div_self {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun x ↦ Real.tanh x / x)
      ((s - Real.sinh s * Real.cosh s) / (s ^ 2 * Real.cosh s ^ 2)) s := by
  have hd : HasDerivAt (fun x : ℝ ↦ Real.tanh x / x)
      (((Real.cosh s)⁻¹ ^ 2 * s - Real.tanh s * 1) / s ^ 2) s :=
    (hasDerivAt_tanh s).div (hasDerivAt_id s) hs
  convert hd using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh s ≠ 0 := (cosh_pos s).ne'
  field_simp [hs, hc]

/-- For `s > 0`, `s - sinh s * cosh s < 0`. -/
theorem sub_sinh_mul_cosh_neg_of_pos {s : ℝ} (hs : 0 < s) :
    s - Real.sinh s * Real.cosh s < 0 := by
  have h1 : s < Real.sinh s := self_lt_sinh_of_pos hs
  have h2 : 1 < Real.cosh s := one_lt_cosh_of_ne_zero hs.ne'
  nlinarith [cosh_pos s]

/-- The function `s ↦ tanh s / s` is strictly decreasing on `(0, ∞)`. -/
theorem tanh_div_self_strictAntiOn :
    StrictAntiOn (fun s ↦ Real.tanh s / s) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (hasDerivAt_tanh_div_self hx.ne').continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_tanh_div_self hx.ne').deriv]
    exact div_neg_of_neg_of_pos (sub_sinh_mul_cosh_neg_of_pos hx)
      (mul_pos (sq_pos_of_pos hx) (sq_pos_of_pos (cosh_pos x)))

/-- For `s > 0`, `0 < tanh s / s < 1`. -/
theorem tanh_div_self_mem_Ioo {s : ℝ} (hs : 0 < s) :
    Real.tanh s / s ∈ Set.Ioo 0 1 :=
  ⟨div_pos (tanh_pos_of_pos hs) hs, (div_lt_one hs).mpr (tanh_lt_self_of_pos hs)⟩

/-- For `s > 0`, `tanh s / (s - tanh s) > 0`. -/
theorem tanh_div_sub_tanh_pos {s : ℝ} (hs : 0 < s) :
    0 < Real.tanh s / (s - Real.tanh s) :=
  div_pos (tanh_pos_of_pos hs) (sub_pos.mpr (tanh_lt_self_of_pos hs))

/-- The function `s ↦ tanh s / (s - tanh s)` is strictly decreasing on `(0, ∞)`. -/
theorem tanh_div_sub_tanh_strictAntiOn :
    StrictAntiOn (fun s ↦ Real.tanh s / (s - Real.tanh s)) (Set.Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  have ha0 : 0 < Real.tanh a / a := (tanh_div_self_mem_Ioo ha).1
  have ha1 : Real.tanh a / a < 1 := (tanh_div_self_mem_Ioo ha).2
  have hb0 : 0 < Real.tanh b / b := (tanh_div_self_mem_Ioo hb).1
  have hb1 : Real.tanh b / b < 1 := (tanh_div_self_mem_Ioo hb).2
  have hlt : Real.tanh b / b < Real.tanh a / a := tanh_div_self_strictAntiOn ha hb hab
  have ha_eq : Real.tanh a / (a - Real.tanh a) = (Real.tanh a / a) / (1 - Real.tanh a / a) := by
    field_simp [ha.ne']
  have hb_eq : Real.tanh b / (b - Real.tanh b) = (Real.tanh b / b) / (1 - Real.tanh b / b) := by
    field_simp [hb.ne']
  rw [ha_eq, hb_eq, div_lt_div_iff₀ (sub_pos.mpr hb1) (sub_pos.mpr ha1)]
  nlinarith

/-- For any `y > 0`, there exists `s > 0` such that `tanh s / (s - tanh s) = y`. -/
theorem exists_tanh_div_sub_tanh_eq {y : ℝ} (hy : 0 < y) :
    ∃ s > 0, Real.tanh s / (s - Real.tanh s) = y := by
  let f : ℝ → ℝ := fun s ↦ Real.tanh s / (s - Real.tanh s)
  have hcont : ContinuousOn f (Set.Ioi 0) := by
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.div (hasDerivAt_tanh s).continuousAt ?_ ?_
    · exact continuousAt_id.sub (hasDerivAt_tanh s).continuousAt
    · exact (sub_pos.mpr (tanh_lt_self_of_pos hs)).ne'
  let r : ℝ := 1 / Real.sqrt (2 * y + 4)
  have hr_pos : 0 < r := one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  let s₁ : ℝ := min (1 / 2) r
  have hs₁_pos : 0 < s₁ := lt_min (by norm_num) hr_pos
  have hs₁_lt1 : s₁ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlow : Real.tanh s₁ > s₁ * (1 - s₁ ^ 2) := mul_one_sub_sq_lt_tanh hs₁_pos hs₁_lt1
  have hden₁ : 0 < s₁ - Real.tanh s₁ := sub_pos.mpr (tanh_lt_self_of_pos hs₁_pos)
  have hden₁_ub : s₁ - Real.tanh s₁ < s₁ ^ 3 := by nlinarith
  have hs₁_sq_le : s₁ ^ 2 ≤ 1 / (2 * y + 4) := by
    have hle : s₁ ≤ r := min_le_right _ _
    have hsq : s₁ ^ 2 ≤ r ^ 2 := by nlinarith
    have hr_sq : r ^ 2 = 1 / (2 * y + 4) := by
      simp only [r, one_div, inv_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * y + 4)]
    linarith
  have hs₁_sq_le4 : s₁ ^ 2 ≤ 1 / 4 := by
    have hle : s₁ ≤ 1 / 2 := min_le_left _ _
    nlinarith
  have hy_lt_fs₁ : y < f s₁ := by
    have hnum_lb : 1 / 2 * s₁ < Real.tanh s₁ := by nlinarith
    have h1 : (1 / 2 * s₁) / s₁ ^ 3 < Real.tanh s₁ / (s₁ - Real.tanh s₁) := by
      rw [div_lt_div_iff₀ (pow_pos hs₁_pos 3) hden₁]
      nlinarith [pow_pos hs₁_pos 3]
    have h2 : y < (1 / 2 * s₁) / s₁ ^ 3 := by
      rw [lt_div_iff₀ (pow_pos hs₁_pos 3)]
      have hsq_mul : y * s₁ ^ 2 ≤ y * (1 / (2 * y + 4)) :=
        mul_le_mul_of_nonneg_left hs₁_sq_le (le_of_lt hy)
      have hy_div : y * (1 / (2 * y + 4)) < 1 / 2 := by
        rw [mul_one_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have hpow3 : s₁ ^ 3 = s₁ * s₁ ^ 2 := by ring
      rw [hpow3]
      nlinarith
    exact lt_trans h2 h1
  let s₂ : ℝ := max (s₁ + 1) (1 + 1 / y)
  have hs₁_lt_s₂ : s₁ < s₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hs₂_pos : 0 < s₂ := lt_trans hs₁_pos hs₁_lt_s₂
  have hfs₂_lt_y : f s₂ < y := by
    have hden₂ : 0 < s₂ - Real.tanh s₂ := sub_pos.mpr (tanh_lt_self_of_pos hs₂_pos)
    have hsub_gt : 1 / y < s₂ - Real.tanh s₂ := by
      have hle : 1 + 1 / y ≤ s₂ := le_max_right _ _
      linarith [tanh_lt_one s₂]
    have h1 : Real.tanh s₂ / (s₂ - Real.tanh s₂) < 1 / (1 / y) := by
      rw [div_lt_div_iff₀ hden₂ (one_div_pos.mpr hy)]
      nlinarith [tanh_lt_one s₂, one_div_pos.mpr hy]
    simpa [f] using h1
  have hmem : y ∈ Set.Icc (f s₂) (f s₁) := ⟨le_of_lt hfs₂_lt_y, le_of_lt hy_lt_fs₁⟩
  have hsub : Set.Icc s₁ s₂ ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le hs₁_pos hx.1
  obtain ⟨s, hs_mem, hfs⟩ := intermediate_value_Icc' (le_of_lt hs₁_lt_s₂) (hcont.mono hsub) hmem
  exact ⟨s, lt_of_lt_of_le hs₁_pos hs_mem.1, hfs⟩

/-- The map `s ↦ tanh s / (s - tanh s)` is a bijection from `(0, ∞)` onto `(0, ∞)`. -/
theorem tanh_div_sub_tanh_bijOn :
    Set.BijOn (fun s ↦ Real.tanh s / (s - Real.tanh s)) (Set.Ioi 0) (Set.Ioi 0) :=
  ⟨fun _ hs ↦ tanh_div_sub_tanh_pos hs, tanh_div_sub_tanh_strictAntiOn.injOn,
    fun _ hy ↦ by
      obtain ⟨s, hs, hfs⟩ := exists_tanh_div_sub_tanh_eq hy
      exact ⟨s, hs, hfs⟩⟩

/-- Algebraic identity equating `bedSurfaceVorticitySq δ` (`\eqref{bol}`) with the factored form
`stationaryVorticitySq δ * ((2π δ) * (cosh(2π δ) + 1)^2 / (2π δ + sinh(2π δ)))` (`\eqref{cl2}`). -/
theorem bedSurfaceVorticitySq_eq {δ : ℝ} (hδ : 0 < δ) :
    bedSurfaceVorticitySq δ =
      stationaryVorticitySq δ *
        ((2 * Real.pi * δ) * (Real.cosh (2 * Real.pi * δ) + 1) ^ 2 /
          (2 * Real.pi * δ + Real.sinh (2 * Real.pi * δ))) := by
  have hs : 0 < 2 * Real.pi * δ := mul_pos (mul_pos (by norm_num) Real.pi_pos) hδ
  rw [bedSurfaceVorticitySq_def, stationaryVorticitySq_def, Real.tanh_eq_sinh_div_cosh]
  set s := 2 * Real.pi * δ
  set C := Real.cosh s
  set S := Real.sinh s
  have hC : C ≠ 0 := (cosh_pos s).ne'
  have hsub : s * C - S ≠ 0 := (mul_cosh_sub_sinh_pos_of_pos hs).ne'
  have hadd : s + S ≠ 0 := (add_pos hs (sinh_pos_of_pos hs)).ne'
  have hsq : C ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq s
  have hden_eq : 1 + (C - 1) * (S / C / s) - C * (S / C / s) ^ 2 =
      ((s * C - S) * (s + S)) / (s ^ 2 * C) := by
    field_simp [hs.ne', hC]
    nlinarith
  have hnum_eq : (C + 1) ^ 2 * (S / C / s) = ((C + 1) ^ 2 * S) / (s * C) := by
    field_simp [hs.ne', hC]
  have hstat_eq : S / C / (s - S / C) = S / (s * C - S) := by
    field_simp [hC, hsub]
  rw [hden_eq, hnum_eq, hstat_eq]
  field_simp [hs.ne', hC, hsub, hadd]

/-- For all `δ > 0`, `stationaryVorticitySq δ < bedSurfaceVorticitySq δ`. -/
theorem stationaryVorticitySq_lt_bedSurfaceVorticitySq {δ : ℝ} (hδ : 0 < δ) :
    stationaryVorticitySq δ < bedSurfaceVorticitySq δ := by
  have hs : 0 < 2 * Real.pi * δ := mul_pos (mul_pos (by norm_num) Real.pi_pos) hδ
  rw [bedSurfaceVorticitySq_eq hδ]
  have hstat : 0 < stationaryVorticitySq δ := by
    rw [stationaryVorticitySq_def]
    exact tanh_div_sub_tanh_pos hs
  have hfac : 1 < (2 * Real.pi * δ) * (Real.cosh (2 * Real.pi * δ) + 1) ^ 2 /
      (2 * Real.pi * δ + Real.sinh (2 * Real.pi * δ)) := by
    rw [one_lt_div (add_pos hs (sinh_pos_of_pos hs))]
    have h1 : 0 < (2 * Real.pi * δ) * Real.cosh (2 * Real.pi * δ) ^ 2 -
        Real.sinh (2 * Real.pi * δ) := mul_cosh_sq_sub_sinh_pos_of_pos hs
    have hc : 0 < Real.cosh (2 * Real.pi * δ) := cosh_pos _
    nlinarith
  nlinarith

/-- The function `s ↦ (s + sinh s) / (s + s * cosh s)` is strictly decreasing on `(0, ∞)`. -/
theorem add_sinh_div_add_mul_cosh_strictAntiOn :
    StrictAntiOn (fun s ↦ (s + Real.sinh s) / (s + s * Real.cosh s)) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.div (continuousAt_id.add Real.continuous_sinh.continuousAt)
      (continuousAt_id.add (continuousAt_id.mul Real.continuous_cosh.continuousAt)) ?_
    exact (add_pos hx (mul_pos hx (cosh_pos x))).ne'
  · intro x hx
    rw [interior_Ioi] at hx
    have hnum : HasDerivAt (fun t ↦ t + Real.sinh t) (1 + Real.cosh x) x :=
      (hasDerivAt_id x).add (Real.hasDerivAt_sinh x)
    have hden : HasDerivAt (fun t ↦ t + t * Real.cosh t)
        (1 + (1 * Real.cosh x + x * Real.sinh x)) x :=
      (hasDerivAt_id x).add ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x))
    have hden_ne : x + x * Real.cosh x ≠ 0 := (add_pos hx (mul_pos hx (cosh_pos x))).ne'
    have hd : HasDerivAt (fun t : ℝ ↦ (t + Real.sinh t) / (t + t * Real.cosh t))
        (((1 + Real.cosh x) * (x + x * Real.cosh x) -
          (x + Real.sinh x) * (1 + (1 * Real.cosh x + x * Real.sinh x))) /
          (x + x * Real.cosh x) ^ 2) x :=
      hnum.div hden hden_ne
    rw [hd.deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (add_pos hx (mul_pos hx (cosh_pos x))))
    have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
    have hsub : 0 < Real.sinh x - x := sub_pos.mpr (self_lt_sinh_of_pos hx)
    have hc1 : 0 < Real.cosh x - 1 := sub_pos.mpr (one_lt_cosh_of_ne_zero hx.ne')
    have hs : 0 < Real.sinh x := sinh_pos_of_pos hx
    have hid : (1 + Real.cosh x) * (x + x * Real.cosh x) -
        (x + Real.sinh x) * (1 + (1 * Real.cosh x + x * Real.sinh x)) =
        -(x ^ 2 * Real.sinh x + (Real.cosh x - 1) * (Real.sinh x - x) + 2 * (Real.sinh x - x)) := by
      linear_combination x * hsq
    rw [hid]
    nlinarith [sq_pos_of_pos hx]

/-- For `s > 0`, `dispersionBranchPlus s ω > 0`. -/
theorem dispersionBranchPlus_pos {s : ℝ} (hs : 0 < s) (ω : ℝ) :
    0 < dispersionBranchPlus s ω := by
  rw [dispersionBranchPlus_def]
  have h1 : |ω * s / 2| < Real.sqrt ((ω * s) ^ 2 / 4 + s) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    nlinarith
  have h2 : ω * s / 2 ≤ |ω * s / 2| := le_abs_self (ω * s / 2)
  rw [show -(ω * s) / 2 = -(ω * s / 2) by ring]
  calc
    0 < Real.sqrt ((ω * s) ^ 2 / 4 + s) - |ω * s / 2| := sub_pos.mpr h1
    _ ≤ -(ω * s / 2) + Real.sqrt ((ω * s) ^ 2 / 4 + s) := by linarith

/-- For `s > 0`, `dispersionBranchMinus s ω < 0`. -/
theorem dispersionBranchMinus_neg {s : ℝ} (hs : 0 < s) (ω : ℝ) :
    dispersionBranchMinus s ω < 0 := by
  rw [dispersionBranchMinus_def]
  have h1 : |ω * s / 2| < Real.sqrt ((ω * s) ^ 2 / 4 + s) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    nlinarith
  have h2 : -(ω * s / 2) ≤ |ω * s / 2| := neg_le_abs (ω * s / 2)
  rw [show -(ω * s) / 2 = -(ω * s / 2) by ring]
  calc
    -(ω * s / 2) - Real.sqrt ((ω * s) ^ 2 / 4 + s) ≤
        |ω * s / 2| - Real.sqrt ((ω * s) ^ 2 / 4 + s) := by linarith
    _ < 0 := sub_neg.mpr h1

/-- For every `ω : ℝ`, `s ↦ dispersionBranchPlus s ω` is strictly increasing on `(0, ∞)`. -/
theorem dispersionBranchPlus_strictMonoOn (ω : ℝ) :
    StrictMonoOn (fun s ↦ dispersionBranchPlus s ω) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    have hfun : (fun t ↦ dispersionBranchPlus t ω) =
        fun t ↦ -(ω * t) / 2 + Real.sqrt ((ω * t) ^ 2 / 4 + t) := by
      ext t
      exact dispersionBranchPlus_def t ω
    rw [hfun]
    refine ContinuousAt.add ?_ ?_
    · exact ((continuousAt_const.mul continuousAt_id).neg).div_const 2
    · refine Real.continuous_sqrt.continuousAt.comp ?_
      exact (((continuousAt_const.mul continuousAt_id).pow 2).div_const 4).add continuousAt_id
  · intro s hs
    rw [interior_Ioi] at hs
    have hs0 : 0 < s := hs
    have hrad : 0 < (ω * s) ^ 2 / 4 + s := by nlinarith [sq_nonneg (ω * s)]
    have hinner : HasDerivAt (fun t : ℝ ↦ (ω * t) ^ 2 / 4 + t) (ω ^ 2 * s / 2 + 1) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ ω * t) ω s := by
        simpa using (hasDerivAt_id s).const_mul ω
      have h2 := h1.fun_pow 2
      have h3 : HasDerivAt (fun t : ℝ ↦ (ω * t) ^ 2 / 4 + t)
          ((2 : ℕ) * (ω * s) ^ (2 - 1) * ω / 4 + 1) s :=
        (h2.div_const 4).add (hasDerivAt_id s)
      convert h3 using 1
      ring
    have hsqrt := hinner.sqrt hrad.ne'
    have hlin : HasDerivAt (fun t : ℝ ↦ -(ω * t) / 2) (-ω / 2) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ ω * t) ω s := by
        simpa using (hasDerivAt_id s).const_mul ω
      convert (h1.neg).div_const 2 using 1
    have hd : HasDerivAt (fun t ↦ dispersionBranchPlus t ω)
        (-ω / 2 + (ω ^ 2 * s / 2 + 1) / (2 * Real.sqrt ((ω * s) ^ 2 / 4 + s))) s := by
      have hfun : (fun t ↦ dispersionBranchPlus t ω) =
          fun t ↦ -(ω * t) / 2 + Real.sqrt ((ω * t) ^ 2 / 4 + t) := by
        ext t
        exact dispersionBranchPlus_def t ω
      rw [hfun]
      exact hlin.add hsqrt
    rw [hd.deriv]
    have hsq_gt : (ω * Real.sqrt ((ω * s) ^ 2 / 4 + s)) ^ 2 < (ω ^ 2 * s / 2 + 1) ^ 2 := by
      have hsqrt_sq : Real.sqrt ((ω * s) ^ 2 / 4 + s) ^ 2 = (ω * s) ^ 2 / 4 + s :=
        Real.sq_sqrt (le_of_lt hrad)
      calc
        (ω * Real.sqrt ((ω * s) ^ 2 / 4 + s)) ^ 2 =
            ω ^ 2 * Real.sqrt ((ω * s) ^ 2 / 4 + s) ^ 2 := by ring
        _ = ω ^ 2 * ((ω * s) ^ 2 / 4 + s) := by rw [hsqrt_sq]
        _ < (ω ^ 2 * s / 2 + 1) ^ 2 := by nlinarith [sq_nonneg (ω ^ 2 * s)]
    have hpos_rhs : 0 < ω ^ 2 * s / 2 + 1 := by nlinarith [sq_nonneg ω]
    have habs : |ω * Real.sqrt ((ω * s) ^ 2 / 4 + s)| < ω ^ 2 * s / 2 + 1 := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_lt' hpos_rhs).mpr hsq_gt
    have hnum_pos : 0 < -ω * Real.sqrt ((ω * s) ^ 2 / 4 + s) + (ω ^ 2 * s / 2 + 1) := by
      have hneg : ω * Real.sqrt ((ω * s) ^ 2 / 4 + s) ≤
          |ω * Real.sqrt ((ω * s) ^ 2 / 4 + s)| :=
        le_abs_self (ω * Real.sqrt ((ω * s) ^ 2 / 4 + s))
      rw [show -ω * Real.sqrt ((ω * s) ^ 2 / 4 + s) =
        -(ω * Real.sqrt ((ω * s) ^ 2 / 4 + s)) by ring]
      calc
        0 < (ω ^ 2 * s / 2 + 1) - |ω * Real.sqrt ((ω * s) ^ 2 / 4 + s)| := sub_pos.mpr habs
        _ ≤ -(ω * Real.sqrt ((ω * s) ^ 2 / 4 + s)) + (ω ^ 2 * s / 2 + 1) := by linarith
    have h2sqrt : 0 < 2 * Real.sqrt ((ω * s) ^ 2 / 4 + s) :=
      mul_pos (by norm_num) (Real.sqrt_pos.mpr hrad)
    have hrew : -ω / 2 + (ω ^ 2 * s / 2 + 1) / (2 * Real.sqrt ((ω * s) ^ 2 / 4 + s)) =
        (-ω * Real.sqrt ((ω * s) ^ 2 / 4 + s) + (ω ^ 2 * s / 2 + 1)) /
          (2 * Real.sqrt ((ω * s) ^ 2 / 4 + s)) := by
      set R := Real.sqrt ((ω * s) ^ 2 / 4 + s)
      have hR : R ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
      rw [show -ω / 2 = (-ω * R) / (2 * R) by field_simp [hR], ← add_div]
    rw [hrew]
    exact div_pos hnum_pos h2sqrt

/-- For every `ω : ℝ`, `s ↦ dispersionBranchMinus s ω` is strictly decreasing on `(0, ∞)`. -/
theorem dispersionBranchMinus_strictAntiOn (ω : ℝ) :
    StrictAntiOn (fun s ↦ dispersionBranchMinus s ω) (Set.Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  have hpos := dispersionBranchPlus_strictMonoOn (-ω) ha hb hab
  dsimp only at hpos
  rw [dispersionBranchPlus_def, dispersionBranchPlus_def] at hpos
  rw [dispersionBranchMinus_def, dispersionBranchMinus_def]
  have hsqa : (-ω * a) ^ 2 / 4 + a = (ω * a) ^ 2 / 4 + a := by ring
  have hsqb : (-ω * b) ^ 2 / 4 + b = (ω * b) ^ 2 / 4 + b := by ring
  rw [hsqa, hsqb] at hpos
  have hnega : -(-ω * a) / 2 = ω * a / 2 := by ring
  have hnegb : -(-ω * b) / 2 = ω * b / 2 := by ring
  rw [hnega, hnegb] at hpos
  have ha_eq : -(ω * a) / 2 = -(ω * a / 2) := by ring
  have hb_eq : -(ω * b) / 2 = -(ω * b / 2) := by ring
  rw [ha_eq, hb_eq]
  linarith

end Papers.arxiv_2602_21077
