module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Besançon, Tung Quoc Le, "On the
   Iterate Convergence of AdaGrad for Generalized Smooth Convex Optimization",
   arXiv:2608.00482 (v1), https://arxiv.org/abs/2608.00482v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2608_00482.Smoothness

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Benchmark and Sharpness Test Functions for AdaGrad Convergence

Concrete convex test functions and sharpness witnesses used in the numerical illustrations and
assumption-sharpness discussion under standard Lean axioms:

- `segTestFun`: `f^{\mathrm{seg}}(x, y) = (\max(|x| - 1/2, 0))^4 + 2 y^4`, which is convex,
  `C^3`, has minimizer segment `[-1/2, 1/2] × {0}`, is `(L₀, L₁)` polynomially modifiable smooth,
  and is not `L`-smooth for any `L`.
- `coshTestFun`: `f^{\cosh}(x, y) = (\max(|x| - 1/2, 0))^4 + \cosh(2 y)`, which is convex,
  `C^2`, attains its global minimum, is `(L₀, L₁)` generalized smooth, and is not `(L₀, L₁)`
  polynomially modifiable smooth (hence not `L`-smooth for any `L`).
- `expNegFun`: `f(x) = \exp(-x)` on `ℝ¹`, which is convex, `(0, 1)`-smooth, has empty minimizer
  set, and drives the iterates of all three AdaGrad variants (`adaNorm`, `adaDiag`, `adaFull`) to
  `+∞` for every `δ > 0` and `η > 0`.

## Main declarations

- **Segment benchmark**: `segTestFun`, `segTestFun_def`, `convexOn_segTestFun`,
  `contDiff_segTestFun`, `argMinSet_segTestFun`, `nonempty_argMinSet_segTestFun`,
  `isPolyModifiableSmooth_segTestFun`, `not_isLSmooth_segTestFun`.
- **Hyperbolic cosine benchmark**: `coshTestFun`, `coshTestFun_def`, `convexOn_coshTestFun`,
  `contDiff_coshTestFun`, `nonempty_argMinSet_coshTestFun`, `exists_isL0L1GenSmooth_coshTestFun`,
  `not_isPolyModifiableSmooth_coshTestFun`, `not_isLSmooth_coshTestFun`.
- **Unattained-minimum divergence witness**: `expNegFun`, `expNegFun_def`, `convexOn_expNegFun`,
  `isL0L1GenSmooth_expNegFun`, `argMinSet_expNegFun`, `adaGradIter_fin1_eq_adaNorm`,
  `tendsto_adaGradIter_expNegFun`, `tendsto_adaNorm_expNegFun`.

## Source correspondence

Anchored to `adagrad_sequence_convergence.tex` (`arXiv:2608.00482v1`,
Sections 5 and 6):
- Section 5 test functions `f^{\mathrm{seg}}` and `f^{\cosh}`: `segTestFun`, `coshTestFun`.
- Section 6 divergence of AdaGrad iterates on `x ↦ \exp(-x)` when `\argmin f = \emptyset`:
  `expNegFun`, `adaGradIter_fin1_eq_adaNorm`, `tendsto_adaGradIter_expNegFun`,
  `tendsto_adaNorm_expNegFun`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_00482

/-! ### Benchmark and sharpness test functions (Sections 5 and 6) -/

/-! #### 1D building block `h(t) = (max (|t| - 1/2) 0) ^ 4` -/

private def flatQuartic1D (t : ℝ) : ℝ :=
  (max (|t| - 1 / 2) 0) ^ 4

private def flatQuartic1DDeriv1 (t : ℝ) : ℝ :=
  if t < -1 / 2 then 4 * (t + 1 / 2) ^ 3
  else if 1 / 2 < t then 4 * (t - 1 / 2) ^ 3
  else 0

private def flatQuartic1DDeriv2 (t : ℝ) : ℝ :=
  12 * (max (|t| - 1 / 2) 0) ^ 2

private def flatQuartic1DDeriv3 (t : ℝ) : ℝ :=
  if t < -1 / 2 then 24 * (t + 1 / 2)
  else if 1 / 2 < t then 24 * (t - 1 / 2)
  else 0

private theorem flatQuartic1D_eq_piecewise (t : ℝ) :
    flatQuartic1D t =
      if t < -1 / 2 then (t + 1 / 2) ^ 4
      else if 1 / 2 < t then (t - 1 / 2) ^ 4
      else 0 := by
  unfold flatQuartic1D
  split_ifs with h1 h2
  · rw [abs_of_neg (by linarith), max_eq_left (by linarith)]
    ring
  · rw [abs_of_pos (by linarith), max_eq_left (by linarith)]
  · have habs : |t| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [max_eq_right (by linarith)]
    norm_num

private theorem flatQuartic1DDeriv2_eq_piecewise (t : ℝ) :
    flatQuartic1DDeriv2 t =
      if t < -1 / 2 then 12 * (t + 1 / 2) ^ 2
      else if 1 / 2 < t then 12 * (t - 1 / 2) ^ 2
      else 0 := by
  unfold flatQuartic1DDeriv2
  split_ifs with h1 h2
  · rw [abs_of_neg (by linarith), max_eq_left (by linarith)]
    ring
  · rw [abs_of_pos (by linarith), max_eq_left (by linarith)]
  · have habs : |t| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [max_eq_right (by linarith)]
    norm_num

private theorem hasDerivAt_piecewise_zero_of_bound {φ : ℝ → ℝ} {a C : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hC : 0 ≤ C) (ha : φ a = 0)
    (hbound : ∀ h, |h| < 1 / 2 → |φ (a + h)| ≤ C * |h| ^ (k + 1)) :
    HasDerivAt φ 0 a := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hδ : 0 < min (1 / 2 : ℝ) (ε / (C + 1)) := by positivity
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ),
    self_mem_nhdsWithin] with h hh_ball hh_ne
  have hh_lt : |h| < min (1 / 2 : ℝ) (ε / (C + 1)) := by
    simpa [Real.dist_eq] using hh_ball
  have hh_half : |h| < 1 / 2 := (lt_min_iff.1 hh_lt).1
  have hh_eps : |h| < ε / (C + 1) := (lt_min_iff.1 hh_lt).2
  have hh1 : |h| ≤ 1 := by linarith
  rw [Real.dist_eq, sub_zero, smul_eq_mul, ha, sub_zero, abs_mul, abs_inv]
  have h1 := mul_le_mul_of_nonneg_left (hbound h hh_half) (inv_nonneg.2 (abs_nonneg h))
  have h2 : |h|⁻¹ * (C * |h| ^ (k + 1)) = C * |h| ^ k := by
    calc |h|⁻¹ * (C * |h| ^ (k + 1))
        = (|h|⁻¹ * |h|) * (C * |h| ^ k) := by rw [pow_succ']; ring
      _ = C * |h| ^ k := by rw [inv_mul_cancel₀ (abs_ne_zero.2 hh_ne), one_mul]
  have h3 : |h| ^ k ≤ |h| := by
    calc |h| ^ k ≤ |h| ^ 1 := pow_le_pow_of_le_one (abs_nonneg h) hh1 hk
      _ = |h| := pow_one _
  have h4 : C * |h| < ε := by
    have h5 : (C + 1) * |h| < ε := (lt_div_iff₀' (by linarith)).1 hh_eps
    nlinarith [abs_nonneg h]
  calc |h|⁻¹ * |φ (a + h)| ≤ C * |h| ^ k := h1.trans_eq h2
    _ ≤ C * |h| := mul_le_mul_of_nonneg_left h3 hC
    _ < ε := h4

private theorem hasDerivAt_flatQuartic1D (t : ℝ) :
    HasDerivAt flatQuartic1D (flatQuartic1DDeriv1 t) t := by
  rcases lt_trichotomy t (-1 / 2) with ht1 | rfl | ht1
  · have heq : flatQuartic1D =ᶠ[𝓝 t] fun s ↦ (s + 1 / 2) ^ 4 := by
      filter_upwards [gt_mem_nhds ht1] with s hs
      rw [flatQuartic1D_eq_piecewise, ite_eq_left_iff.mpr (absurd hs)]
    refine (((hasDerivAt_id t).add_const (1 / 2)).pow 4).congr_of_eventuallyEq heq |>.congr_deriv ?_
    unfold flatQuartic1DDeriv1
    rw [ite_eq_left_iff.mpr (absurd ht1)]
    simp only [id_eq]
    ring
  · unfold flatQuartic1DDeriv1
    simp only [lt_irrefl, ↓reduceIte, show ¬(1 / 2 : ℝ) < -1 / 2 by norm_num]
    refine hasDerivAt_piecewise_zero_of_bound (C := 1) (k := 3) (by omega) zero_le_one
      (by rw [flatQuartic1D_eq_piecewise]; norm_num) fun h hh ↦ ?_
    rw [flatQuartic1D_eq_piecewise]
    split_ifs with hs1 hs2
    · have : -1 / 2 + h + 1 / 2 = h := by ring
      rw [this, abs_pow, one_mul]
    · linarith [(abs_lt.1 hh).2]
    · simp only [abs_zero]
      positivity
  · rcases lt_trichotomy t (1 / 2) with ht2 | rfl | ht2
    · have heq : flatQuartic1D =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds ht1 ht2] with s hs
        rw [flatQuartic1D_eq_piecewise, ite_eq_right_iff.mpr (fun h ↦ by linarith [hs.1]),
          ite_eq_right_iff.mpr (fun h ↦ by linarith [hs.2])]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq |>.congr_deriv ?_
      unfold flatQuartic1DDeriv1
      rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_right_iff.mpr (fun h ↦ by linarith)]
    · unfold flatQuartic1DDeriv1
      simp only [show ¬(1 / 2 : ℝ) < -1 / 2 by norm_num, lt_irrefl, ↓reduceIte]
      refine hasDerivAt_piecewise_zero_of_bound (C := 1) (k := 3) (by omega) zero_le_one
        (by rw [flatQuartic1D_eq_piecewise]; norm_num) fun h hh ↦ ?_
      rw [flatQuartic1D_eq_piecewise]
      split_ifs with hs1 hs2
      · linarith [(abs_lt.1 hh).1]
      · have : 1 / 2 + h - 1 / 2 = h := by ring
        rw [this, abs_pow, one_mul]
      · simp only [abs_zero]
        positivity
    · have heq : flatQuartic1D =ᶠ[𝓝 t] fun s ↦ (s - 1 / 2) ^ 4 := by
        filter_upwards [lt_mem_nhds ht2] with s hs
        rw [flatQuartic1D_eq_piecewise, ite_eq_right_iff.mpr (fun h ↦ by linarith),
          ite_eq_left_iff.mpr (absurd hs)]
      refine ((((hasDerivAt_id t).sub_const (1 / 2)).pow 4).congr_of_eventuallyEq
        heq).congr_deriv ?_
      unfold flatQuartic1DDeriv1
      rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr (absurd ht2)]
      simp only [id_eq]
      ring

private theorem hasDerivAt_flatQuartic1DDeriv1 (t : ℝ) :
    HasDerivAt flatQuartic1DDeriv1 (flatQuartic1DDeriv2 t) t := by
  rcases lt_trichotomy t (-1 / 2) with ht1 | rfl | ht1
  · have heq : flatQuartic1DDeriv1 =ᶠ[𝓝 t] fun s ↦ 4 * (s + 1 / 2) ^ 3 := by
      filter_upwards [gt_mem_nhds ht1] with s hs
      unfold flatQuartic1DDeriv1
      rw [ite_eq_left_iff.mpr (absurd hs)]
    refine ((((hasDerivAt_id t).add_const (1 / 2)).pow 3).const_mul 4).congr_of_eventuallyEq
      heq |>.congr_deriv ?_
    rw [flatQuartic1DDeriv2_eq_piecewise, ite_eq_left_iff.mpr (absurd ht1)]
    simp only [id_eq]
    ring
  · rw [flatQuartic1DDeriv2_eq_piecewise]
    simp only [lt_irrefl, ↓reduceIte, show ¬(1 / 2 : ℝ) < -1 / 2 by norm_num]
    refine hasDerivAt_piecewise_zero_of_bound (C := 4) (k := 2) (by omega) (by norm_num)
      (by unfold flatQuartic1DDeriv1; norm_num) fun h hh ↦ ?_
    unfold flatQuartic1DDeriv1
    split_ifs with hs1 hs2
    · have : -1 / 2 + h + 1 / 2 = h := by ring
      rw [this, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    · linarith [(abs_lt.1 hh).2]
    · simp only [abs_zero]
      positivity
  · rcases lt_trichotomy t (1 / 2) with ht2 | rfl | ht2
    · have heq : flatQuartic1DDeriv1 =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds ht1 ht2] with s hs
        unfold flatQuartic1DDeriv1
        rw [ite_eq_right_iff.mpr (fun h ↦ by linarith [hs.1]),
          ite_eq_right_iff.mpr (fun h ↦ by linarith [hs.2])]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq |>.congr_deriv ?_
      rw [flatQuartic1DDeriv2_eq_piecewise, ite_eq_right_iff.mpr (fun h ↦ by linarith),
        ite_eq_right_iff.mpr (fun h ↦ by linarith)]
    · rw [flatQuartic1DDeriv2_eq_piecewise]
      simp only [show ¬(1 / 2 : ℝ) < -1 / 2 by norm_num, lt_irrefl, ↓reduceIte]
      refine hasDerivAt_piecewise_zero_of_bound (C := 4) (k := 2) (by omega) (by norm_num)
        (by unfold flatQuartic1DDeriv1; norm_num) fun h hh ↦ ?_
      unfold flatQuartic1DDeriv1
      split_ifs with hs1 hs2
      · linarith [(abs_lt.1 hh).1]
      · have : 1 / 2 + h - 1 / 2 = h := by ring
        rw [this, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      · simp only [abs_zero]
        positivity
    · have heq : flatQuartic1DDeriv1 =ᶠ[𝓝 t] fun s ↦ 4 * (s - 1 / 2) ^ 3 := by
        filter_upwards [lt_mem_nhds ht2] with s hs
        unfold flatQuartic1DDeriv1
        rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr (absurd hs)]
      refine ((((hasDerivAt_id t).sub_const (1 / 2)).pow 3).const_mul 4).congr_of_eventuallyEq
        heq |>.congr_deriv ?_
      rw [flatQuartic1DDeriv2_eq_piecewise, ite_eq_right_iff.mpr (fun h ↦ by linarith),
        ite_eq_left_iff.mpr (absurd ht2)]
      simp only [id_eq]
      ring

private theorem hasDerivAt_flatQuartic1DDeriv2 (t : ℝ) :
    HasDerivAt flatQuartic1DDeriv2 (flatQuartic1DDeriv3 t) t := by
  rcases lt_trichotomy t (-1 / 2) with ht1 | rfl | ht1
  · have heq : flatQuartic1DDeriv2 =ᶠ[𝓝 t] fun s ↦ 12 * (s + 1 / 2) ^ 2 := by
      filter_upwards [gt_mem_nhds ht1] with s hs
      rw [flatQuartic1DDeriv2_eq_piecewise, ite_eq_left_iff.mpr (absurd hs)]
    refine ((((hasDerivAt_id t).add_const (1 / 2)).pow 2).const_mul 12).congr_of_eventuallyEq
      heq |>.congr_deriv ?_
    unfold flatQuartic1DDeriv3
    rw [ite_eq_left_iff.mpr (absurd ht1)]
    simp only [id_eq]
    ring
  · unfold flatQuartic1DDeriv3
    simp only [lt_irrefl, ↓reduceIte, show ¬(1 / 2 : ℝ) < -1 / 2 by norm_num]
    refine hasDerivAt_piecewise_zero_of_bound (C := 12) (k := 1) (by omega) (by norm_num)
      (by rw [flatQuartic1DDeriv2_eq_piecewise]; norm_num) fun h hh ↦ ?_
    rw [flatQuartic1DDeriv2_eq_piecewise]
    split_ifs with hs1 hs2
    · have : -1 / 2 + h + 1 / 2 = h := by ring
      rw [this, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
    · linarith [(abs_lt.1 hh).2]
    · simp only [abs_zero]
      positivity
  · rcases lt_trichotomy t (1 / 2) with ht2 | rfl | ht2
    · have heq : flatQuartic1DDeriv2 =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds ht1 ht2] with s hs
        rw [flatQuartic1DDeriv2_eq_piecewise, ite_eq_right_iff.mpr (fun h ↦ by linarith [hs.1]),
          ite_eq_right_iff.mpr (fun h ↦ by linarith [hs.2])]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq |>.congr_deriv ?_
      unfold flatQuartic1DDeriv3
      rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_right_iff.mpr (fun h ↦ by linarith)]
    · unfold flatQuartic1DDeriv3
      simp only [show ¬(1 / 2 : ℝ) < -1 / 2 by norm_num, lt_irrefl, ↓reduceIte]
      refine hasDerivAt_piecewise_zero_of_bound (C := 12) (k := 1) (by omega) (by norm_num)
        (by rw [flatQuartic1DDeriv2_eq_piecewise]; norm_num) fun h hh ↦ ?_
      rw [flatQuartic1DDeriv2_eq_piecewise]
      split_ifs with hs1 hs2
      · linarith [(abs_lt.1 hh).1]
      · have : 1 / 2 + h - 1 / 2 = h := by ring
        rw [this, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
      · simp only [abs_zero]
        positivity
    · have heq : flatQuartic1DDeriv2 =ᶠ[𝓝 t] fun s ↦ 12 * (s - 1 / 2) ^ 2 := by
        filter_upwards [lt_mem_nhds ht2] with s hs
        rw [flatQuartic1DDeriv2_eq_piecewise, ite_eq_right_iff.mpr (fun h ↦ by linarith),
          ite_eq_left_iff.mpr (absurd hs)]
      refine ((((hasDerivAt_id t).sub_const (1 / 2)).pow 2).const_mul 12).congr_of_eventuallyEq
        heq |>.congr_deriv ?_
      unfold flatQuartic1DDeriv3
      rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr (absurd ht2)]
      simp only [id_eq]
      ring

private theorem continuous_flatQuartic1DDeriv3 : Continuous flatQuartic1DDeriv3 := by
  have heq : flatQuartic1DDeriv3 = fun t ↦
      24 * (max (t - 1 / 2) 0 - max (-t - 1 / 2) 0) := by
    ext t
    unfold flatQuartic1DDeriv3
    split_ifs with h1 h2
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  rw [heq]
  fun_prop

private theorem contDiff_three_flatQuartic1D : ContDiff ℝ 3 flatQuartic1D := by
  have hd1 : deriv flatQuartic1D = flatQuartic1DDeriv1 :=
    funext fun t ↦ (hasDerivAt_flatQuartic1D t).deriv
  have hd2 : deriv flatQuartic1DDeriv1 = flatQuartic1DDeriv2 :=
    funext fun t ↦ (hasDerivAt_flatQuartic1DDeriv1 t).deriv
  have hd3 : deriv flatQuartic1DDeriv2 = flatQuartic1DDeriv3 :=
    funext fun t ↦ (hasDerivAt_flatQuartic1DDeriv2 t).deriv
  have hc1 : ContDiff ℝ 1 flatQuartic1DDeriv2 := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun t ↦ (hasDerivAt_flatQuartic1DDeriv2 t).differentiableAt, by simp,
      by rw [hd3, contDiff_zero]; exact continuous_flatQuartic1DDeriv3⟩
  have hc2 : ContDiff ℝ 2 flatQuartic1DDeriv1 := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun t ↦ (hasDerivAt_flatQuartic1DDeriv1 t).differentiableAt, by simp, hd2 ▸ hc1⟩
  rw [show (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun t ↦ (hasDerivAt_flatQuartic1D t).differentiableAt, by simp, hd1 ▸ hc2⟩

private theorem convexOn_flatQuartic1D : ConvexOn ℝ univ flatQuartic1D := by
  refine convexOn_of_deriv2_nonneg' convex_univ
    (fun t _ ↦ (hasDerivAt_flatQuartic1D t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ by
      have hd1 : deriv flatQuartic1D = flatQuartic1DDeriv1 :=
        funext fun s ↦ (hasDerivAt_flatQuartic1D s).deriv
      rw [hd1]
      exact (hasDerivAt_flatQuartic1DDeriv1 t).differentiableAt.differentiableWithinAt)
    fun t _ ↦ ?_
  have hd1 : deriv flatQuartic1D = flatQuartic1DDeriv1 :=
    funext fun s ↦ (hasDerivAt_flatQuartic1D s).deriv
  rw [Function.iterate_succ_apply', Function.iterate_one, hd1,
    (hasDerivAt_flatQuartic1DDeriv1 t).deriv]
  unfold flatQuartic1DDeriv2
  positivity

private theorem flatQuartic1D_second_bound (t : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    flatQuartic1DDeriv2 t ≤ 12 * (3 / ℓ) ^ 2 + ℓ * |flatQuartic1DDeriv1 t| := by
  set u := max (|t| - 1 / 2) 0
  have hu_nn : 0 ≤ u := le_max_right _ _
  have h2 : flatQuartic1DDeriv2 t = 12 * u ^ 2 := rfl
  have h1 : |flatQuartic1DDeriv1 t| = 4 * u ^ 3 := by
    unfold flatQuartic1DDeriv1
    split_ifs with ht1 ht2
    · have hu : u = -(t + 1 / 2) := by
        dsimp only [u]; rw [abs_of_neg (by linarith), max_eq_left (by linarith)]; ring
      rw [hu, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        abs_of_neg (by linarith)]
    · have hu : u = t - 1 / 2 := by
        dsimp only [u]; rw [abs_of_pos (by linarith), max_eq_left (by linarith)]
      rw [hu, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        abs_of_pos (by linarith)]
    · have hu : u = 0 := by
        dsimp only [u]
        have : |t| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
        exact max_eq_right (by linarith)
      rw [hu]; norm_num
  rw [h2, h1]
  by_cases hu : u ≤ 3 / ℓ
  · have hsq : u ^ 2 ≤ (3 / ℓ) ^ 2 := pow_le_pow_left₀ hu_nn hu 2
    have hnn : 0 ≤ ℓ * (4 * u ^ 3) := by positivity
    linarith
  · push Not at hu
    have h3 : 3 ≤ ℓ * u := by
      have := (div_lt_iff₀ hℓ).1 hu
      linarith
    have hcub : 12 * u ^ 2 ≤ ℓ * (4 * u ^ 3) := by
      have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 4 * u ^ 2)
      linarith [show (ℓ * u) * (4 * u ^ 2) = ℓ * (4 * u ^ 3) by ring]
    have hnn : 0 ≤ 12 * (3 / ℓ) ^ 2 := by positivity
    linarith

/-! #### Benchmark function `f^{\mathrm{seg}}(x, y) = (max (|x| - 1/2) 0)^4 + 2 y^4` -/

/-- Planar benchmark objective `f^{\mathrm{seg}}(x, y) = (\max(|x| - 1/2, 0))⁴ + 2 y⁴`. -/
def segTestFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (max (|x 0| - 1 / 2) 0) ^ 4 + 2 * (x 1) ^ 4

theorem segTestFun_def (x : EuclideanSpace ℝ (Fin 2)) :
    segTestFun x = (max (|x 0| - 1 / 2) 0) ^ 4 + 2 * (x 1) ^ 4 := by
  rfl

/-- `segTestFun` is convex on `ℝ²`. -/
theorem convexOn_segTestFun : ConvexOn ℝ univ segTestFun := by
  have h1 : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ flatQuartic1D (x 0)) :=
    convexOn_flatQuartic1D.comp_linearMap (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2))
  have h2 : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * (x 1) ^ 4) := by
    have hpow4 : ConvexOn ℝ univ (fun r : ℝ ↦ r ^ 4) := (by decide : Even 4).convexOn_pow
    exact (hpow4.comp_linearMap (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2))).smul (by norm_num)
  exact h1.add h2

/-- `segTestFun` is `C³` on `ℝ²`. -/
theorem contDiff_segTestFun : ContDiff ℝ 3 segTestFun := by
  have h1 : ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin 2) ↦ flatQuartic1D (x 0)) :=
    contDiff_three_flatQuartic1D.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
  have h2 : ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * (x 1) ^ 4) :=
    contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 4)
  exact h1.add h2

/-- The global minimizer set of `segTestFun` is the closed segment `[-1/2, 1/2] × {0}`. -/
theorem argMinSet_segTestFun :
    argMinSet segTestFun =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ x 1 = 0} := by
  ext x
  rw [mem_argMinSet_iff, Set.mem_ofPred_eq, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]
  have hzero : segTestFun 0 = 0 := by
    simp [segTestFun]
  have hnn : ∀ y, 0 ≤ segTestFun y := fun y ↦ by
    unfold segTestFun
    positivity
  constructor
  · intro hmin
    have hle : segTestFun x ≤ 0 := hzero ▸ hmin 0
    have h1 : (max (|x 0| - 1 / 2) 0) ^ 4 = 0 := by
      have ha : 0 ≤ (max (|x 0| - 1 / 2) 0) ^ 4 := by positivity
      have hb : 0 ≤ 2 * (x 1) ^ 4 := by positivity
      unfold segTestFun at hle
      linarith
    have h2 : 2 * (x 1) ^ 4 = 0 := by
      have ha : 0 ≤ (max (|x 0| - 1 / 2) 0) ^ 4 := by positivity
      have hb : 0 ≤ 2 * (x 1) ^ 4 := by positivity
      unfold segTestFun at hle
      linarith
    have hx0 : |x 0| ≤ 1 / 2 := by
      have hmax0 : max (|x 0| - 1 / 2) 0 = 0 := by
        by_contra hne
        have hpos : 0 < (max (|x 0| - 1 / 2) 0) ^ 4 :=
          pow_pos (lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)) 4
        linarith
      have : |x 0| - 1 / 2 ≤ 0 := by linarith [le_max_left (|x 0| - 1 / 2) 0]
      linarith
    have hx1 : x 1 = 0 := by
      have hpow0 : (x 1) ^ 4 = 0 := by linarith
      exact (pow_eq_zero_iff (by norm_num : 4 ≠ 0)).1 hpow0
    exact ⟨mem_Icc.2 (abs_le.1 hx0), hx1⟩
  · rintro ⟨hx0, hx1⟩ y
    have hfx : segTestFun x = 0 := by
      unfold segTestFun
      have habs : |x 0| ≤ 1 / 2 := abs_le.2 (mem_Icc.1 hx0)
      rw [max_eq_right (by linarith), hx1]
      norm_num
    rw [hfx]
    exact hnn y

private theorem hasGradientAt_segTestFun (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt segTestFun
      (WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then flatQuartic1DDeriv1 (x 0) else 8 * (x 1) ^ 3)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ flatQuartic1D (z 0))
      (flatQuartic1DDeriv1 (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    have h := (hasDerivAt_flatQuartic1D (x 0)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    refine h.congr_fderiv ?_
    ext v; simp
  have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * (z 1) ^ 4)
      ((8 * (x 1) ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    have h1d : HasDerivAt (fun r : ℝ ↦ 2 * r ^ 4) (8 * (x 1) ^ 3) (x 1) := by
      refine (((hasDerivAt_id (x 1)).pow 4).const_mul 2).congr_deriv ?_
      simp only [id_eq]
      ring
    have h := h1d.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    refine h.congr_fderiv ?_
    ext v; simp
  refine (hd0.add hd1).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem hasFDerivAt_gradient_segTestFun (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (gradient segTestFun)
      (∑ i : Fin 2,
        (if i = 0 then flatQuartic1DDeriv2 (x 0) else 24 * (x 1) ^ 2) •
          ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single i (1 : ℝ)))) x := by
  have hgrad : gradient segTestFun = fun z ↦
      flatQuartic1DDeriv1 (z 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (8 * (z 1) ^ 3) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext z j
    rw [(hasGradientAt_segTestFun z).gradient]
    fin_cases j <;> simp
  rw [hgrad]
  have hd0 := ((hasDerivAt_flatQuartic1DDeriv1 (x 0)).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hd1_1d : HasDerivAt (fun r : ℝ ↦ 8 * r ^ 3) (24 * (x 1) ^ 2) (x 1) := by
    refine (((hasDerivAt_id (x 1)).pow 3).const_mul 8).congr_deriv ?_
    simp only [id_eq]
    ring
  have hd1 := (hd1_1d.comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  refine (hd0.add hd1).congr_fderiv ?_
  ext v j
  rw [Fin.sum_univ_two]
  fin_cases j <;> simp [ContinuousLinearMap.smulRight_apply, mul_comm]

/-- `segTestFun` is `(L₀, L₁)` polynomially modifiable smooth. -/
theorem isPolyModifiableSmooth_segTestFun : IsPolyModifiableSmooth segTestFun := by
  rw [isPolyModifiableSmooth_iff]
  have hC2 : ContDiff ℝ 2 segTestFun := contDiff_segTestFun.of_le (by norm_num)
  let P : Polynomial ℝ := Polynomial.C 216 * Polynomial.X ^ 2
  have hP_eval : ∀ s : ℝ, P.eval s = 216 * s ^ 2 := fun s ↦ by simp [P]
  refine ⟨hC2, fun k ↦ 1 / ((k : ℝ) + 1), P,
    fun k ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
    fun s _ ↦ by rw [hP_eval]; positivity,
    fun k ↦ ?_⟩
  rw [isL0L1GenSmooth_iff]
  refine ⟨hC2, fun x ↦ ?_⟩
  set ℓ := (1 : ℝ) / ((k : ℝ) + 1)
  have hℓ_pos : 0 < ℓ := by positivity
  rw [(hasFDerivAt_gradient_segTestFun x).fderiv, hP_eval (1 / ℓ)]
  set B := 216 * (1 / ℓ) ^ 2 + ℓ * ‖gradient segTestFun x‖
  refine norm_diagonal_clm_le (by positivity : 0 ≤ B) fun i ↦ ?_
  have hgrad_x := (hasGradientAt_segTestFun x).gradient
  have hnorm0 : |flatQuartic1DDeriv1 (x 0)| ≤ ‖gradient segTestFun x‖ := by
    have hsq : |flatQuartic1DDeriv1 (x 0)| ^ 2 ≤ ‖gradient segTestFun x‖ ^ 2 := by
      rw [hgrad_x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [↓reduceIte, Real.norm_eq_abs, show (1 : Fin 2) ≠ 0 by decide]
      linarith [sq_nonneg |8 * (x 1) ^ 3|]
    rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  have hnorm1 : |8 * (x 1) ^ 3| ≤ ‖gradient segTestFun x‖ := by
    have hsq : |8 * (x 1) ^ 3| ^ 2 ≤ ‖gradient segTestFun x‖ ^ 2 := by
      rw [hgrad_x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [↓reduceIte, Real.norm_eq_abs, show (1 : Fin 2) ≠ 0 by decide]
      linarith [sq_nonneg |flatQuartic1DDeriv1 (x 0)|]
    rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  fin_cases i
  · simp only [Fin.zero_eta, ↓reduceIte]
    rw [abs_of_nonneg (by unfold flatQuartic1DDeriv2; positivity)]
    have h0 := flatQuartic1D_second_bound (x 0) hℓ_pos
    have hconst : 12 * (3 / ℓ) ^ 2 ≤ 216 * (1 / ℓ) ^ 2 := by
      have : 12 * (3 / ℓ) ^ 2 = 108 * (1 / ℓ) ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg (1 / ℓ)]
    nlinarith
  · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    rw [abs_of_nonneg (by positivity)]
    by_cases hx1 : |x 1| ≤ 3 / ℓ
    · have hsq : (x 1) ^ 2 ≤ (3 / ℓ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx1 2
      have h1 : 24 * (x 1) ^ 2 ≤ 216 * (1 / ℓ) ^ 2 := by
        linarith [show 24 * (3 / ℓ) ^ 2 = 216 * (1 / ℓ) ^ 2 by ring]
      have hnn : 0 ≤ ℓ * ‖gradient segTestFun x‖ := by positivity
      linarith
    · push Not at hx1
      have h3 : 3 ≤ ℓ * |x 1| := by
        have := (div_lt_iff₀ hℓ_pos).1 hx1
        linarith
      have hcub : 24 * (x 1) ^ 2 ≤ ℓ * |8 * (x 1) ^ 3| := by
        rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
        have hsq_eq : (x 1) ^ 2 = |x 1| ^ 2 := (sq_abs (x 1)).symm
        rw [hsq_eq]
        have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 8 * |x 1| ^ 2)
        linarith [show (ℓ * |x 1|) * (8 * |x 1| ^ 2) = ℓ * (8 * |x 1| ^ 3) by ring]
      have hnn : 0 ≤ 216 * (1 / ℓ) ^ 2 := by positivity
      nlinarith

/-- `segTestFun` is not `L`-smooth for any `L : ℝ`. -/
theorem not_isLSmooth_segTestFun (L : ℝ) : ¬ IsLSmooth L segTestFun := by
  intro hL
  rw [isLSmooth_iff] at hL
  set t : ℝ := max 1 (L + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, t]
  have hlip := hL.2 x 0
  have hgrad_x := (hasGradientAt_segTestFun x).gradient
  have hgrad_0 := (hasGradientAt_segTestFun 0).gradient
  have hnorm_x : ‖x - 0‖ = t := by
    rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [x, Real.sqrt_sq ht_pos.le]
  have hnorm_g : ‖gradient segTestFun x - gradient segTestFun 0‖ = 8 * t ^ 3 := by
    rw [hgrad_x, hgrad_0, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hf0 : flatQuartic1DDeriv1 0 = 0 := by unfold flatQuartic1DDeriv1; norm_num
    simpa [x, hf0, abs_of_pos ht_pos] using Real.sqrt_sq (by positivity : 0 ≤ 8 * t ^ 3)
  rw [hnorm_x, hnorm_g] at hlip
  have ht1 : 1 ≤ t := le_max_left _ _
  have htL : L + 1 ≤ t := le_max_right _ _
  have hgt : L * t < 8 * t ^ 3 := by
    have hsq : 1 ≤ t ^ 2 := by nlinarith
    nlinarith
  linarith

/-! #### Benchmark function `f^{\cosh}(x, y) = (max (|x| - 1/2) 0)^4 + cosh(2 y)` -/

/-- Planar hyperbolic-cosine benchmark objective
`f^{\cosh}(x, y) = (\max(|x| - 1/2, 0))⁴ + \cosh(2 y)`. -/
def coshTestFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (max (|x 0| - 1 / 2) 0) ^ 4 + Real.cosh (2 * x 1)

theorem coshTestFun_def (x : EuclideanSpace ℝ (Fin 2)) :
    coshTestFun x = (max (|x 0| - 1 / 2) 0) ^ 4 + Real.cosh (2 * x 1) := by
  rfl

/-- `coshTestFun` is convex on `ℝ²`. -/
theorem convexOn_coshTestFun : ConvexOn ℝ univ coshTestFun := by
  have h1 : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ flatQuartic1D (x 0)) :=
    convexOn_flatQuartic1D.comp_linearMap (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2))
  have hcosh : ConvexOn ℝ univ Real.cosh := by
    have heq : Real.cosh = fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.exp t + Real.exp (-t)) := by
      ext t; rw [Real.cosh_eq]; ring
    rw [heq]
    have hneg : ConvexOn ℝ univ (fun t : ℝ ↦ Real.exp (-t)) :=
      convexOn_exp.comp_linearMap (-LinearMap.id)
    exact (convexOn_exp.add hneg).smul (by norm_num)
  have h2 : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cosh (2 * x 1)) := by
    simpa [Function.comp_def] using
      hcosh.comp_linearMap ((2 : ℝ) • EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2))
  exact h1.add h2

/-- `coshTestFun` is `C²` on `ℝ²`. -/
theorem contDiff_coshTestFun : ContDiff ℝ 2 coshTestFun := by
  have h1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ flatQuartic1D (x 0)) :=
    (contDiff_three_flatQuartic1D.of_le (by norm_num)).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
  have h2 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cosh (2 * x 1)) :=
    Real.contDiff_cosh.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  exact h1.add h2

/-- `coshTestFun` attains its global minimum (for instance at `0`). -/
theorem nonempty_argMinSet_coshTestFun : (argMinSet coshTestFun).Nonempty := by
  refine ⟨0, mem_argMinSet_iff.2 fun y ↦ ?_⟩
  have h0 : coshTestFun 0 = 1 := by
    simp [coshTestFun]
  rw [h0]
  unfold coshTestFun
  have ha : 0 ≤ (max (|y 0| - 1 / 2) 0) ^ 4 := by positivity
  have hb : 1 ≤ Real.cosh (2 * y 1) := Real.one_le_cosh (2 * y 1)
  linarith

private theorem hasGradientAt_coshTestFun (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt coshTestFun
      (WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then flatQuartic1DDeriv1 (x 0) else 2 * Real.sinh (2 * x 1))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ flatQuartic1D (z 0))
      (flatQuartic1DDeriv1 (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    have h := (hasDerivAt_flatQuartic1D (x 0)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    refine h.congr_fderiv ?_
    ext v; simp
  have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.cosh (2 * z 1))
      ((2 * Real.sinh (2 * x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    have h1d : HasDerivAt (fun r : ℝ ↦ Real.cosh (2 * r)) (2 * Real.sinh (2 * x 1)) (x 1) := by
      have hlin : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 (x 1) := by
        simpa using (hasDerivAt_id (x 1)).const_mul 2
      exact ((Real.hasDerivAt_cosh (2 * x 1)).comp (x 1) hlin).congr_deriv (mul_comm _ _)
    have h := h1d.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    refine h.congr_fderiv ?_
    ext v; simp
  refine (hd0.add hd1).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem hasFDerivAt_gradient_coshTestFun (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (gradient coshTestFun)
      (∑ i : Fin 2,
        (if i = 0 then flatQuartic1DDeriv2 (x 0) else 4 * Real.cosh (2 * x 1)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single i (1 : ℝ)))) x := by
  have hgrad : gradient coshTestFun = fun z ↦
      flatQuartic1DDeriv1 (z 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (2 * Real.sinh (2 * z 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext z j
    rw [(hasGradientAt_coshTestFun z).gradient]
    fin_cases j <;> simp
  rw [hgrad]
  have hd0 := ((hasDerivAt_flatQuartic1DDeriv1 (x 0)).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hd1_1d : HasDerivAt (fun r : ℝ ↦ 2 * Real.sinh (2 * r)) (4 * Real.cosh (2 * x 1)) (x 1) := by
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 (x 1) := by
      simpa using (hasDerivAt_id (x 1)).const_mul 2
    refine (((Real.hasDerivAt_sinh (2 * x 1)).comp (x 1) hlin).const_mul 2).congr_deriv ?_; ring
  have hd1 := (hd1_1d.comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  refine (hd0.add hd1).congr_fderiv ?_
  ext v j
  rw [Fin.sum_univ_two]
  fin_cases j <;> simp [ContinuousLinearMap.smulRight_apply, mul_comm]

/-- `coshTestFun` is `(L₀, L₁)` generalized smooth with `L₁ > 0` (e.g. `L₀ = 27`, `L₁ = 2`). -/
theorem exists_isL0L1GenSmooth_coshTestFun :
    ∃ L₀ L₁ : ℝ, 0 < L₁ ∧ IsL0L1GenSmooth L₀ L₁ coshTestFun := by
  refine ⟨27, 2, by norm_num, isL0L1GenSmooth_iff.2 ⟨contDiff_coshTestFun, fun x ↦ ?_⟩⟩
  rw [(hasFDerivAt_gradient_coshTestFun x).fderiv]
  set B := 27 + 2 * ‖gradient coshTestFun x‖
  refine norm_diagonal_clm_le (by positivity : 0 ≤ B) fun i ↦ ?_
  have hgrad_x := (hasGradientAt_coshTestFun x).gradient
  have hnorm0 : |flatQuartic1DDeriv1 (x 0)| ≤ ‖gradient coshTestFun x‖ := by
    have hsq : |flatQuartic1DDeriv1 (x 0)| ^ 2 ≤ ‖gradient coshTestFun x‖ ^ 2 := by
      rw [hgrad_x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [↓reduceIte, Real.norm_eq_abs, show (1 : Fin 2) ≠ 0 by decide]
      linarith [sq_nonneg |2 * Real.sinh (2 * x 1)|]
    rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  have hnorm1 : |2 * Real.sinh (2 * x 1)| ≤ ‖gradient coshTestFun x‖ := by
    have hsq : |2 * Real.sinh (2 * x 1)| ^ 2 ≤ ‖gradient coshTestFun x‖ ^ 2 := by
      rw [hgrad_x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [↓reduceIte, Real.norm_eq_abs, show (1 : Fin 2) ≠ 0 by decide]
      linarith [sq_nonneg |flatQuartic1DDeriv1 (x 0)|]
    rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  fin_cases i
  · simp only [Fin.zero_eta, ↓reduceIte]
    rw [abs_of_nonneg (by unfold flatQuartic1DDeriv2; positivity)]
    have h0 := flatQuartic1D_second_bound (x 0) (show (0 : ℝ) < 2 by norm_num)
    norm_num at h0
    linarith
  · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    rw [abs_of_nonneg (by positivity)]
    -- Since `cosh(t)^2 = 1 + sinh(t)^2 ≤ (1 + |sinh(t)|)^2`, `cosh(t) ≤ 1 + |sinh(t)|`, so
    -- `4 cosh(2 y) ≤ 4 + 2 * (2 |sinh(2 y)|) ≤ 27 + 2 * ‖∇ f(x)‖`!
    have hcs : Real.cosh (2 * x 1) ≤ 1 + |Real.sinh (2 * x 1)| := by
      have hsq : (Real.cosh (2 * x 1)) ^ 2 ≤ (1 + |Real.sinh (2 * x 1)|) ^ 2 := by
        have hid := Real.cosh_sq_sub_sinh_sq (2 * x 1)
        have hsqa : |Real.sinh (2 * x 1)| ^ 2 = (Real.sinh (2 * x 1)) ^ 2 := sq_abs _
        nlinarith [abs_nonneg (Real.sinh (2 * x 1))]
      nlinarith [Real.cosh_pos (2 * x 1), abs_nonneg (Real.sinh (2 * x 1))]
    have habs_mul : |2 * Real.sinh (2 * x 1)| = 2 * |Real.sinh (2 * x 1)| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [habs_mul] at hnorm1
    linarith

/-- `coshTestFun` is NOT `(L₀, L₁)` polynomially modifiable smooth because its Hessian-to-gradient
ratio along `(0, y)` approaches `2`, ruling out any `(L₀, L₁)`-smoothness with `L₁ < 2`. -/
theorem not_isPolyModifiableSmooth_coshTestFun : ¬ IsPolyModifiableSmooth coshTestFun := by
  intro hpoly
  rcases isPolyModifiableSmooth_iff.1 hpoly with ⟨_, ℓ, P, hℓ_pos, hℓ_tend, _, hsmooth⟩
  -- Choose `k` with `ℓ k < 1` (since `ℓ k → 0`).
  have hev : ∀ᶠ k in atTop, ℓ k < 1 :=
    (Metric.tendsto_nhds.1 hℓ_tend 1 zero_lt_one).mono fun k hk ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_pos (hℓ_pos k)] at hk
      exact hk
  obtain ⟨k, hk⟩ := hev.exists
  have hLk := (isL0L1GenSmooth_iff.1 (hsmooth k)).2
  set L₀ := P.eval (1 / ℓ k)
  -- Evaluate at `x = (0, y)` with `y > 0` large enough that `2 * cosh(2 y) > L₀`!
  set y : ℝ := max 1 (|L₀| + 1)
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, y]
  have hHx := hLk x
  have hf0 : flatQuartic1DDeriv1 0 = 0 := by unfold flatQuartic1DDeriv1; norm_num
  have hgrad_norm : ‖gradient coshTestFun x‖ = 2 * Real.sinh (2 * y) := by
    rw [(hasGradientAt_coshTestFun x).gradient, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [x, hf0, hy_pos.le]
  have hhess_lb : 4 * Real.cosh (2 * y) ≤ ‖fderiv ℝ (gradient coshTestFun) x‖ := by
    rw [(hasFDerivAt_gradient_coshTestFun x).fderiv]
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hle := ContinuousLinearMap.le_opNorm
      (∑ i : Fin 2,
        (if i = 0 then flatQuartic1DDeriv2 (x 0) else 4 * Real.cosh (2 * x 1)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single i (1 : ℝ)))) e₁
    have hnorm_e1 : ‖e₁‖ = 1 := by simp [e₁]
    have happly : (∑ i : Fin 2,
        (if i = 0 then flatQuartic1DDeriv2 (x 0) else 4 * Real.cosh (2 * x 1)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single i (1 : ℝ)))) e₁ =
        (4 * Real.cosh (2 * y)) • e₁ := by
      ext j
      rw [Fin.sum_univ_two]
      fin_cases j <;> simp [e₁, x, ContinuousLinearMap.smulRight_apply]
    rw [happly, norm_smul, hnorm_e1, mul_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at hle
    exact hle
  -- Now `4 * cosh(2 y) ≤ L₀ + ℓ k * (2 * sinh(2 y)) ≤ L₀ + 2 * cosh(2 y)`, so
  -- `2 * cosh(2 y) ≤ L₀`. Yet `2 * cosh(2 y) ≥ exp(2 y) > 2 y ≥ 2 * (|L₀| + 1) > L₀`!
  have hsinh_le_cosh : Real.sinh (2 * y) ≤ Real.cosh (2 * y) := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-(2 * y))]
  have hsinh_nn : 0 ≤ Real.sinh (2 * y) := Real.sinh_nonneg_iff.2 (by positivity)
  have hupper : 4 * Real.cosh (2 * y) ≤ L₀ + 2 * Real.cosh (2 * y) := by
    calc 4 * Real.cosh (2 * y) ≤ ‖fderiv ℝ (gradient coshTestFun) x‖ := hhess_lb
      _ ≤ L₀ + ℓ k * ‖gradient coshTestFun x‖ := hHx
      _ = L₀ + ℓ k * (2 * Real.sinh (2 * y)) := by rw [hgrad_norm]
      _ ≤ L₀ + 1 * (2 * Real.sinh (2 * y)) := by nlinarith
      _ ≤ L₀ + 2 * Real.cosh (2 * y) := by linarith
  have hexp_lb : 2 * y + 1 ≤ 2 * Real.cosh (2 * y) := by
    rw [Real.cosh_eq]
    have h1 := Real.add_one_le_exp (2 * y)
    have h2 := Real.exp_pos (-(2 * y))
    linarith
  have hyL : L₀ + 1 ≤ y :=
    (show L₀ + 1 ≤ |L₀| + 1 by linarith [le_abs_self L₀]).trans (le_max_right _ _)
  linarith

/-! #### Divergence witness `expNegFun(x) = exp(-x₀)` -/

/-- Exponential divergence witness `f(x) = \exp(-x₀)` on `ℝ¹`: convex, `(0, 1)`-smooth, and having
empty `argMinSet`. -/
def expNegFun (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (-(x 0))

/-- Definitional unfolding of `expNegFun`. -/
theorem expNegFun_def (x : EuclideanSpace ℝ (Fin 1)) :
    expNegFun x = Real.exp (-(x 0)) := by
  rfl

private theorem gradient_expNegFun (x : EuclideanSpace ℝ (Fin 1)) :
    gradient expNegFun x = EuclideanSpace.single 0 (-Real.exp (-(x 0))) := by
  have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-(x 0))) (x 0) := by
    simpa using (hasDerivAt_id (x 0)).neg.exp
  exact (hasGradientAt_fin1_comp (φ := fun r ↦ Real.exp (-r))
    (φ' := fun r ↦ -Real.exp (-r)) hd).gradient

/-- `expNegFun` is convex on `ℝ¹`. -/
theorem convexOn_expNegFun : ConvexOn ℝ univ expNegFun := by
  have heq : expNegFun = Real.exp ∘ (-(EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 1))) := by
    ext x; simp [expNegFun]
  rw [heq]
  exact convexOn_exp.comp_linearMap _

/-- `expNegFun` is `(0, 1)` generalized smooth. -/
theorem isL0L1GenSmooth_expNegFun : IsL0L1GenSmooth 0 1 expNegFun := by
  have hC2 : ContDiff ℝ 2 expNegFun :=
    Real.contDiff_exp.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.neg)
  rw [isL0L1GenSmooth_iff]
  refine ⟨hC2, fun x ↦ ?_⟩
  have hfun : gradient expNegFun =
      fun z : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single 0 (-Real.exp (-(z 0))) :=
    funext gradient_expNegFun
  have hd2 : HasDerivAt (fun r : ℝ ↦ -Real.exp (-r)) (Real.exp (-(x 0))) (x 0) := by
    simpa using ((hasDerivAt_id (x 0)).neg.exp).fun_neg
  rw [hfun, norm_fderiv_fin1_single (ψ := fun r ↦ -Real.exp (-r))
    (ψ' := fun r ↦ Real.exp (-r)) hd2]
  simp [abs_of_pos (Real.exp_pos (-(x 0)))]

/-- `expNegFun` has no global minimizer (`argMinSet expNegFun = ∅`). -/
theorem argMinSet_expNegFun : argMinSet expNegFun = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hmin := mem_argMinSet_iff.1 hx (WithLp.toLp 2 ![x 0 + 1])
  simp only [expNegFun, Matrix.cons_val_zero] at hmin
  have hlt : Real.exp (-(x 0 + 1)) < Real.exp (-(x 0)) :=
    Real.exp_lt_exp.2 (by linarith)
  linarith

private theorem adaGradGradMatrix_fin1_eq_adaNorm (variant : AdaGradVariant)
    (g : EuclideanSpace ℝ (Fin 1)) :
    adaGradGradMatrix variant g = adaGradGradMatrix .adaNorm g := by
  ext i j
  fin_cases i
  fin_cases j
  have hnorm : ‖g‖ ^ 2 = (g 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  cases variant with
  | adaNorm => rfl
  | adaDiag => simp [hnorm]
  | adaFull => simp [Matrix.vecMulVec_apply, sq, hnorm]

/-- On `ℝ¹` (`EuclideanSpace ℝ (Fin 1)`), all three AdaGrad variants (`adaNorm`, `adaDiag`, and
`adaFull`) generate identical iterate sequences. -/
theorem adaGradIter_fin1_eq_adaNorm (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin 1) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) (k : ℕ) :
    adaGradIter variant f δ η x₀ k = adaGradIter .adaNorm f δ η x₀ k := by
  suffices h : ∀ m : ℕ,
      adaGradIter variant f δ η x₀ m = adaGradIter .adaNorm f δ η x₀ m ∧
        adaGradAccumulator variant f δ η x₀ m = adaGradAccumulator .adaNorm f δ η x₀ m from
    (h k).1
  intro m
  induction m with
  | zero =>
    refine ⟨by rw [adaGradIter_zero, adaGradIter_zero], ?_⟩
    rw [adaGradAccumulator_eq, adaGradAccumulator_eq, Finset.sum_range_one, Finset.sum_range_one,
      adaGradIter_zero, adaGradIter_zero, adaGradGradMatrix_fin1_eq_adaNorm]
  | succ m ih =>
    have hprec : adaGradPrecond variant f δ η x₀ m = adaGradPrecond .adaNorm f δ η x₀ m := by
      rw [adaGradPrecond_eq, adaGradPrecond_eq, ih.2]
    have hiter : adaGradIter variant f δ η x₀ (m + 1) =
        adaGradIter .adaNorm f δ η x₀ (m + 1) := by
      rw [adaGradIter_succ, adaGradIter_succ, ih.1, hprec]
    refine ⟨hiter, ?_⟩
    rw [adaGradAccumulator_succ, adaGradAccumulator_succ, ih.2, hiter,
      adaGradGradMatrix_fin1_eq_adaNorm]

/-- **Divergence of `AdaNorm` on `exp(-x)` when `argmin f = ∅`.**
For every `δ > 0`, `η > 0`, and initial point `x₀`, the `AdaNorm` iterates satisfy
`(adaGradIter .adaNorm expNegFun δ η x₀ k) 0 → +∞` as `k → ∞`. -/
theorem tendsto_adaNorm_expNegFun {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (x₀ : EuclideanSpace ℝ (Fin 1)) :
    Tendsto (fun k ↦ (adaGradIter .adaNorm expNegFun δ η x₀ k) 0) atTop atTop := by
  let x := fun k ↦ (adaGradIter .adaNorm expNegFun δ η x₀ k) 0
  let S := fun k ↦ gradNormSqSum expNegFun (adaGradIter .adaNorm expNegFun δ η x₀) k
  have hgrad_norm : ∀ k, ‖gradient expNegFun (adaGradIter .adaNorm expNegFun δ η x₀ k)‖ =
      Real.exp (-(x k)) := fun k ↦ by
    rw [gradient_expNegFun]
    simp [x, abs_of_pos (Real.exp_pos _)]
  have h1_lin : ∀ v : EuclideanSpace ℝ (Fin 1),
      (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v = v := fun v ↦ by
    simp [Matrix.toEuclideanLin]
  have hstep : ∀ k,
      x (k + 1) = x k + η * Real.exp (-(x k)) / Real.sqrt (δ ^ 2 + S k) := fun k ↦ by
    change (adaGradIter .adaNorm expNegFun δ η x₀ (k + 1)) 0 = _
    rw [adaGradIter_succ, adaGradPrecond_adaNorm expNegFun hδ η x₀ k, map_smul,
      LinearMap.smul_apply, h1_lin, gradient_expNegFun]
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.ofLp_single, Pi.single_eq_same,
      smul_eq_mul, x, S]
    ring
  have hmono : Monotone x := monotone_nat_of_le_succ fun k ↦ by
    rw [hstep k]
    have hpos : 0 ≤ η * Real.exp (-(x k)) / Real.sqrt (δ ^ 2 + S k) := by
      have : 0 ≤ S k := gradNormSqSum_nonneg _ _ _
      positivity
    linarith
  -- Show `x` is unbounded above; combined with monotonicity this gives `Tendsto x atTop atTop`!
  rw [tendsto_atTop_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨M, hM⟩ := hnot
  -- Every `k` satisfies `x k ≤ M` (since `x` is monotone and cannot exceed `M` anywhere).
  have hle_M : ∀ k, x k ≤ M := fun k ↦ by
    obtain ⟨m, hkm, hxm⟩ := hM k
    exact (hmono hkm).trans hxm.le
  -- Consequently `e^{-M} ≤ e^{-x k} ≤ e^{-x 0}` for all `k`.
  have hx0_le : ∀ k, x 0 ≤ x k := fun k ↦ hmono (Nat.zero_le k)
  have hSk_le : ∀ k, S k ≤ ((k : ℝ) + 1) * Real.exp (-2 * x 0) := fun k ↦ by
    dsimp only [S]
    rw [gradNormSqSum_def]
    calc ∑ s ∈ Finset.range (k + 1),
            ‖gradient expNegFun (adaGradIter .adaNorm expNegFun δ η x₀ s)‖ ^ 2
        ≤ ∑ _s ∈ Finset.range (k + 1), Real.exp (-2 * x 0) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [hgrad_norm s, sq, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith [hx0_le s])
      _ = ((k : ℝ) + 1) * Real.exp (-2 * x 0) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
  set C := δ ^ 2 + Real.exp (-2 * x 0)
  have hC_pos : 0 < C := by positivity
  have hden_le : ∀ k, Real.sqrt (δ ^ 2 + S k) ≤ Real.sqrt C * Real.sqrt ((k : ℝ) + 1) := fun k ↦ by
    rw [← Real.sqrt_mul hC_pos.le]
    refine Real.sqrt_le_sqrt ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 := hSk_le k
    nlinarith [sq_nonneg δ]
  -- Lower bound each increment by `c / √(k + 1)` with `c = η * exp(-M) / √C > 0`:
  set c := η * Real.exp (-M) / Real.sqrt C
  have hc_pos : 0 < c := by positivity
  have hinc : ∀ k : ℕ, c / Real.sqrt ((k : ℝ) + 1) ≤ x (k + 1) - x k := fun k ↦ by
    rw [hstep k, add_sub_cancel_left]
    have hnum : η * Real.exp (-M) ≤ η * Real.exp (-(x k)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hle_M k])) hη.le
    have hden_pos : 0 < Real.sqrt (δ ^ 2 + S k) := by
      have : 0 ≤ S k := gradNormSqSum_nonneg _ _ _
      positivity
    calc c / Real.sqrt ((k : ℝ) + 1)
        = η * Real.exp (-M) / (Real.sqrt C * Real.sqrt ((k : ℝ) + 1)) := by
          simp only [c, div_div]
      _ ≤ η * Real.exp (-(x k)) / Real.sqrt (δ ^ 2 + S k) :=
          div_le_div₀ (by positivity) hnum hden_pos (hden_le k)
  -- Telescope from `0` to `N - 1`: `x N - x 0 ≥ ∑_{k<N} c / √(k+1) ≥ c * N / √N = c * √N`.
  have htelesc : ∀ N : ℕ, 0 < N → c * Real.sqrt N ≤ x N - x 0 := fun N hN ↦ by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hsum_eq : ∑ k ∈ Finset.range N, (x (k + 1) - x k) = x N - x 0 :=
      Finset.sum_range_sub x N
    have hsum_ge : ∑ k ∈ Finset.range N, (c / Real.sqrt N) ≤
        ∑ k ∈ Finset.range N, (x (k + 1) - x k) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_le : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hk
      have hdiv : c / Real.sqrt N ≤ c / Real.sqrt ((k : ℝ) + 1) :=
        div_le_div_of_nonneg_left hc_pos.le (by positivity) (Real.sqrt_le_sqrt hk_le)
      exact hdiv.trans (hinc k)
    rw [hsum_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ge
    have heq : (N : ℝ) * (c / Real.sqrt N) = c * Real.sqrt N := by
      have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      have hsn : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 hN_pos).ne'
      field_simp [hsn]
      linarith
    linarith
  -- Choose `N > ((M - x 0) / c + 1) ^ 2` to contradict `x N ≤ M`!
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (((M - x 0) / c + 1) ^ 2))
  have hN_pos : 0 < N := by
    have : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast (by linarith : (0 : ℝ) < N)
  have hN_gt : ((M - x 0) / c + 1) ^ 2 < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hsqrt_gt : (M - x 0) / c + 1 < Real.sqrt N := by
    have hnn : 0 ≤ (M - x 0) / c + 1 := by
      have : 0 ≤ M - x 0 := by linarith [hle_M 0]
      positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hN_gt
  have hmul_gt : M - x 0 < c * Real.sqrt N := by
    have := mul_lt_mul_of_pos_left hsqrt_gt hc_pos
    have hcancel : c * ((M - x 0) / c + 1) = M - x 0 + c := by
      field_simp [hc_pos.ne']
    linarith
  linarith [htelesc N hN_pos, hle_M N]

/-- **Divergence of all three AdaGrad variants (`adaNorm`, `adaDiag`, `adaFull`) on `exp(-x)` when
`argmin f = ∅`.**
For every `variant : AdaGradVariant`, `δ > 0`, `η > 0`, and initial point `x₀`, the iterates
satisfy `(adaGradIter variant expNegFun δ η x₀ k) 0 → +∞` as `k → ∞`. -/
theorem tendsto_adaGradIter_expNegFun (variant : AdaGradVariant) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (x₀ : EuclideanSpace ℝ (Fin 1)) :
    Tendsto (fun k ↦ (adaGradIter variant expNegFun δ η x₀ k) 0) atTop atTop := by
  simpa only [adaGradIter_fin1_eq_adaNorm variant] using tendsto_adaNorm_expNegFun hδ hη x₀

/-! #### Non-vacuity and smoothness-hierarchy corollaries -/

/-- `segTestFun` attains its global minimum (for instance at `0`). -/
theorem nonempty_argMinSet_segTestFun : (argMinSet segTestFun).Nonempty := by
  refine ⟨0, ?_⟩
  rw [argMinSet_segTestFun]
  simp only [Set.mem_ofPred_eq, PiLp.zero_apply, mem_Icc, and_true]
  constructor <;> norm_num

/-- `coshTestFun` is not `L`-smooth for any `L : ℝ`. -/
theorem not_isLSmooth_coshTestFun (L : ℝ) : ¬ IsLSmooth L coshTestFun :=
  fun hL ↦ not_isPolyModifiableSmooth_coshTestFun
    (isPolyModifiableSmooth_of_isLSmooth contDiff_coshTestFun hL)

end Papers.arxiv_2608_00482

end
