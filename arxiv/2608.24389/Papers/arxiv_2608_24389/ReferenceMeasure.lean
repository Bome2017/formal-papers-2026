module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bogdan, Bartłomiej Dyda, Antoni
   Szczukiewicz, "Critical fractional Hardy inequalities", arXiv:2608.24389v1,
   https://arxiv.org/abs/2608.24389v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bogdan, Bartłomiej Dyda, and Antoni
Szczukiewicz, "Critical fractional Hardy inequalities", arXiv:2608.24389v1 (2026),
https://arxiv.org/abs/2608.24389v1. Original paper copyright (c) 2026 Krzysztof Bogdan, Bartłomiej
Dyda, and Antoni Szczukiewicz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2608.24389/README.md.
-/

public import Papers.arxiv_2608_24389.Preliminaries
public import Papers.arxiv_2608_24389.GammaBeta
public import Papers.arxiv_2608_24389.Constants
public import Papers.arxiv_2608_24389.GroundState
public import Papers.arxiv_2608_24389.Criticality
public import Papers.arxiv_2608_24389.QuadraticCase
public import Papers.arxiv_2608_24389.PiecewiseKernels

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Section 5 Criticality Applications and the Role of the Reference Measure

Formalization of the Section 5 criticality corollaries for the piecewise homogeneous kernel family
`\nu_\alpha^{(\mathbf{a})}` and the Servadei–Valdinoci form, together with Section 5.3
(`\label{ss.uorm}`, truncation `T_n`, self-dominated convergence, and `L^2(\mathbb{R}, dx)` Hardy
inequalities for `\alpha \in (0, 1)`) from Bogdan, Dyda, and Szczukiewicz (*Critical fractional
Hardy inequalities*, `arXiv:2608.24389`).

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2608.24389»`:

- **Section 5 criticality corollaries**: `isCriticalHardyWeight_piecewiseNuAlpha`,
  `isCriticalHardyWeight_servadeiValdinoci`, `isCriticalHardyWeight_servadeiValdinoci_one`,
  `quadCritHardyWeight_servadeiValdinoci_balanced`, `isCriticalHardyWeight_servadeiValdinoci_sym`,
  `isCriticalHardyWeight_servadeiValdinoci_sym_pos`, and `servadeiValdinoci_hardy_inequality`.
- **Truncation and self-dominated convergence (Section 5.3)**: `truncation`, `truncation_def`,
  `abs_truncation_le`, `abs_truncation_le_nat`, `abs_truncation_sub_le`, `abs_truncation_mono`,
  `tendsto_truncation`, `continuous_truncation`, `measurable_truncation`,
  `quadDirichletForm_truncation_le`, `tendsto_quadDirichletForm_truncation`,
  `tendsto_lintegral_sq_truncation`, and `memLp_weightMeasure_truncation_of_memLp_volume`.
- **`L^2(\mathbb{R}, dx)` Hardy inequalities for `0 < α < 1`**:
  `hardy_inequality_volume_pos_neg_parts`, `hardy_inequality_volume_of_nonneg`,
  `hardy_inequality_volume_of_integrable`, and `fracLap_hardy_inequality_volume`.
- **Gaussian analysis and Section 5.3 counterexamples**:
  `gaussian_memLp_weightMeasure_of_lt_one`, `gaussian_not_memLp_weightMeasure_of_one_le`,
  `gaussian_quadDirichletForm_lt_top`, `gaussian_refutes_volume_hardy_of_gt_one`, and
  `exists_signed_weight_nonintegrable_in_L2_volume`.
- **Intended-domain joint non-vacuity**: `nonvacuity_fracLap_half`,
  `nonvacuity_servadeiValdinoci_half`, and `nonvacuity_servadeiValdinoci_three_halves`.

## Source correspondence

- `cHi-3-arXiv.tex` (`arXiv:2608.24389`):
  - Section 5.1 (lines 1487–1495): `isCriticalHardyWeight_piecewiseNuAlpha`.
  - Section 5.2 (`\label{ss.SV}`, lines 1534–1578): `isCriticalHardyWeight_servadeiValdinoci`,
    `isCriticalHardyWeight_servadeiValdinoci_one`,
    `quadCritHardyWeight_servadeiValdinoci_balanced`,
    `isCriticalHardyWeight_servadeiValdinoci_sym`, `servadeiValdinoci_hardy_inequality`.
  - Section 5.3 (`\label{ss.uorm}`, `\eqref{equation: hardy inequality V dx}`, lines 1617–1638):
    `truncation`, `tendsto_quadDirichletForm_truncation`, `tendsto_lintegral_sq_truncation`,
    `memLp_weightMeasure_truncation_of_memLp_volume`, `hardy_inequality_volume_pos_neg_parts`,
    `hardy_inequality_volume_of_nonneg`, `hardy_inequality_volume_of_integrable`,
    `fracLap_hardy_inequality_volume`, and the Gaussian/signed-weight analyses.

## Formalization notes

Two compiled-source discrepancies in Section 5.3 (`arXiv:2608.24389v1`, lines 1627–1636) are
verified by explicit Lean counterexamples and repaired statements in this module:

1. Line 1636 prints `\alpha \in (0, 1]` where `[1, 2)` is intended: for `\alpha \in (0, 1)`,
   `e^{-x^2}` belongs to `L^2(|x|^{-\alpha} dx)` (`gaussian_memLp_weightMeasure_of_lt_one`),
   whereas square integrability fails for `\alpha \ge 1`
   (`gaussian_not_memLp_weightMeasure_of_one_le`) and the `L^2(\mathbb{R}, dx)` Hardy inequality
   fails for `e^{-x^2}` when `\alpha \in (1, 2)` (`gaussian_refutes_volume_hardy_of_gt_one`).
2. In `\eqref{equation: hardy inequality V dx}` (lines 1627–1635), when `w_{k, 2, s, \beta}`
   changes sign across `0`, `|u|^2 w_{k, 2, s, \beta}` need not be Lebesgue integrable for general
   `u \in L^2(\mathbb{R}, dx)` (`exists_signed_weight_nonintegrable_in_L2_volume`). The repaired
   general statement separates positive and negative parts
   (`hardy_inequality_volume_pos_neg_parts`), reducing to the standard form when the weight is
   nonnegative (`hardy_inequality_volume_of_nonneg`) or when `|u|^2 w` is integrable
   (`hardy_inequality_volume_of_integrable`).
-/

@[expose] public section

namespace Papers.arxiv_2608_24389

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Section 5 criticality applications -/

/-- For `0 < α < 2`, `0 < r`, and `0 ≤ aPos, aNeg, aPM, aMP`, `quadCritHardyWeight` for
`piecewiseNuAlpha α aPos aNeg aPM aMP` at parameter `r` is a critical Hardy weight for `p = 2`. -/
theorem isCriticalHardyWeight_piecewiseNuAlpha {α r aPos aNeg aPM aMP : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hr : 0 < r)
    (hPos : 0 ≤ aPos) (hNeg : 0 ≤ aNeg) (hPM : 0 ≤ aPM) (hMP : 0 ≤ aMP) :
    IsCriticalHardyWeight (piecewiseNuAlpha α aPos aNeg aPM aMP) 2
      (quadCritHardyWeight α (piecewiseNuAlpha α aPos aNeg aPM aMP) r) := by
  have : IsHomogKernel α (piecewiseNuAlpha α aPos aNeg aPM aMP) :=
    isHomogKernel_piecewiseNuAlpha hPos hNeg hPM hMP
  exact isCriticalHardyWeight_quadCritHardyWeight hα₀ hα₂ hr

/-- For `0 < α < 2` and `0 < r`, `quadCritHardyWeight α (servadeiValdinociKernel α) r` is a
critical Hardy weight for `servadeiValdinociKernel α` with `p = 2`. -/
theorem isCriticalHardyWeight_servadeiValdinoci {α r : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hr : 0 < r) :
    IsCriticalHardyWeight (servadeiValdinociKernel α) 2
      (quadCritHardyWeight α (servadeiValdinociKernel α) r) := by
  have : IsHomogKernel α (servadeiValdinociKernel α) :=
    isHomogKernel_servadeiValdinociKernel hα₀ hα₂
  exact isCriticalHardyWeight_quadCritHardyWeight hα₀ hα₂ hr

/-- For `0 < α < 2`, `quadCritHardyWeight α (servadeiValdinociKernel α) 1` is a critical Hardy
weight for `servadeiValdinociKernel α` with `p = 2`. -/
theorem isCriticalHardyWeight_servadeiValdinoci_one {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    IsCriticalHardyWeight (servadeiValdinociKernel α) 2
      (quadCritHardyWeight α (servadeiValdinociKernel α) 1) :=
  isCriticalHardyWeight_servadeiValdinoci hα₀ hα₂ one_pos

/-- For `0 < α < 2` and all `x : ℝ`,
`quadCritHardyWeight α (servadeiValdinociKernel α) (svBalancedParam α) x =`
`svSymConst α * |x| ^ (-α)`. -/
theorem quadCritHardyWeight_servadeiValdinoci_balanced {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (x : ℝ) :
    quadCritHardyWeight α (servadeiValdinociKernel α) (svBalancedParam α) x =
      svSymConst α * |x| ^ (-α) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [quadCritHardyWeight_of_neg _ _ (svBalancedParam_pos α) hx, ← svConstMinus_def,
      svConstMinus_svBalancedParam_eq hα₀ hα₂, abs_of_neg hx, mul_comm]
  · rw [quadCritHardyWeight_zero, abs_zero, Real.zero_rpow (by linarith : -α ≠ 0), mul_zero]
  · rw [quadCritHardyWeight_of_pos _ _ (svBalancedParam_pos α) hx, ← svConstPlus_def,
      svConstPlus_svBalancedParam_eq hα₀ hα₂, abs_of_pos hx, mul_comm]

/-- For `0 < α < 2`, `x ↦ svSymConst α * |x| ^ (-α)` is a critical Hardy weight for
`servadeiValdinociKernel α` with `p = 2`. -/
theorem isCriticalHardyWeight_servadeiValdinoci_sym {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    IsCriticalHardyWeight (servadeiValdinociKernel α) 2 (fun x ↦ svSymConst α * |x| ^ (-α)) := by
  rw [show (fun x ↦ svSymConst α * |x| ^ (-α)) =
      quadCritHardyWeight α (servadeiValdinociKernel α) (svBalancedParam α) from
    funext fun x ↦ (quadCritHardyWeight_servadeiValdinoci_balanced hα₀ hα₂ x).symm]
  exact isCriticalHardyWeight_servadeiValdinoci hα₀ hα₂ (svBalancedParam_pos α)

/-- For `0 < α < 2` with `α ≠ 1`, `0 < svSymConst α` and `x ↦ svSymConst α * |x| ^ (-α)` is a
critical Hardy weight for `servadeiValdinociKernel α` with `p = 2`. -/
theorem isCriticalHardyWeight_servadeiValdinoci_sym_pos {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hα₁ : α ≠ 1) :
    0 < svSymConst α ∧
      IsCriticalHardyWeight (servadeiValdinociKernel α) 2 (fun x ↦ svSymConst α * |x| ^ (-α)) :=
  ⟨svSymConst_pos_of_ne_one hα₀ hα₂ hα₁, isCriticalHardyWeight_servadeiValdinoci_sym hα₀ hα₂⟩

/-- For `0 < α < 2` and measurable `u ∈ L^2(weightMeasure α)`,
`∫ (u x) ^ 2 * (svSymConst α * |x| ^ (-α)) ≤ servadeiValdinociForm α u` in `EReal`. -/
theorem servadeiValdinoci_hardy_inequality {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu : MemLp u 2 (weightMeasure α)) :
    ((∫ x, (u x) ^ 2 * (svSymConst α * |x| ^ (-α)) : ℝ) : EReal) ≤
      (servadeiValdinociForm α u : EReal) := by
  have : IsHomogKernel α (servadeiValdinociKernel α) :=
    isHomogKernel_servadeiValdinociKernel hα₀ hα₂
  rw [← quadDirichletForm_servadeiValdinociKernel hα₀ hα₂ hu_meas]
  simpa only [← quadCritHardyWeight_servadeiValdinoci_balanced hα₀ hα₂, quadCritHardyWeight_def]
    using quad_hardy_inequality (k := servadeiValdinociKernel α) hα₀ hα₂
      (by linarith) (by linarith) (svBalancedParam_pos α) hu_meas hu

/-! ### Section 5.3: Truncation and self-dominated convergence -/

/-- The truncation operator `T_n(x) := Real.sign x * min (max (|x| - n⁻¹) 0) n`. -/
noncomputable def truncation (n : ℕ) (x : ℝ) : ℝ :=
  Real.sign x * min (max (|x| - ((n : ℝ)⁻¹)) 0) (n : ℝ)

/-- Defining formula for `truncation`. -/
theorem truncation_def (n : ℕ) (x : ℝ) :
    truncation n x = Real.sign x * min (max (|x| - ((n : ℝ)⁻¹)) 0) (n : ℝ) := rfl

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_sub_le_iff]; constructor <;> rcases le_total a 0 with ha | ha <;>
    rcases le_total b 0 with hb | hb <;> simp only [max_eq_left, max_eq_right, ha, hb] <;>
    linarith [le_abs_self (a - b), neg_le_abs (a - b)]

private lemma truncation_rad_nonneg (n : ℕ) (r : ℝ) :
    0 ≤ min (max (r - ((n : ℝ)⁻¹)) 0) (n : ℝ) :=
  le_min (le_max_right _ _) (Nat.cast_nonneg n)

private lemma truncation_rad_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    min (max (r - ((n : ℝ)⁻¹)) 0) (n : ℝ) ≤ r :=
  (min_le_left _ _).trans (max_le (sub_le_self r (inv_nonneg.mpr (Nat.cast_nonneg n))) hr)

private lemma truncation_rad_sub_le (n : ℕ) (a b : ℝ) :
    |min (max (a - ((n : ℝ)⁻¹)) 0) (n : ℝ) - min (max (b - ((n : ℝ)⁻¹)) 0) (n : ℝ)| ≤ |a - b| := by
  have hmin : ∀ u v d : ℝ, |min u d - min v d| ≤ |u - v| := fun u v d ↦ by
    rw [abs_sub_le_iff]; constructor <;> rcases le_total u d with hu | hu <;>
      rcases le_total v d with hv | hv <;> simp only [min_eq_left, min_eq_right, hu, hv] <;>
      linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  calc _ ≤ |max (a - ((n : ℝ)⁻¹)) 0 - max (b - ((n : ℝ)⁻¹)) 0| := hmin _ _ _
    _ ≤ |(a - ((n : ℝ)⁻¹)) - (b - ((n : ℝ)⁻¹))| := abs_max_zero_sub_le _ _
    _ = |a - b| := by ring_nf

private lemma truncation_of_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    truncation n x = min (max (x - ((n : ℝ)⁻¹)) 0) (n : ℝ) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [truncation_def]
  · rw [truncation_def, Real.sign_of_pos hpos, one_mul, abs_of_pos hpos]

private lemma truncation_neg (n : ℕ) (x : ℝ) : truncation n (-x) = -truncation n x := by
  simp [truncation_def, Real.sign_neg, abs_neg]

private lemma abs_truncation_eq (n : ℕ) (x : ℝ) :
    |truncation n x| = min (max (|x| - ((n : ℝ)⁻¹)) 0) (n : ℝ) := by
  rcases le_total 0 x with hx | hx
  · rw [truncation_of_nonneg n hx, abs_of_nonneg (truncation_rad_nonneg n x), abs_of_nonneg hx]
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    rw [show truncation n x = -truncation n (-x) by rw [truncation_neg, neg_neg], abs_neg,
      truncation_of_nonneg n hnx, abs_of_nonneg (truncation_rad_nonneg n (-x)), abs_of_nonpos hx]

/-- Pointwise bound `|truncation n x| ≤ |x|` for all `n : ℕ` and `x : ℝ`. -/
theorem abs_truncation_le (n : ℕ) (x : ℝ) : |truncation n x| ≤ |x| := by
  rw [abs_truncation_eq]; exact truncation_rad_le (abs_nonneg x)

/-- Uniform bound `|T_n(x)| ≤ n`. -/
theorem abs_truncation_le_nat (n : ℕ) (x : ℝ) : |truncation n x| ≤ (n : ℝ) := by
  rw [abs_truncation_eq]; exact min_le_right _ _

/-- `1`-Lipschitz contraction `|truncation n x - truncation n y| ≤ |x - y|` for all `n : ℕ` and
`x, y : ℝ`. -/
theorem abs_truncation_sub_le (n : ℕ) (x y : ℝ) : |truncation n x - truncation n y| ≤ |x - y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [truncation_of_nonneg n hx, truncation_of_nonneg n hy]; exact truncation_rad_sub_le n x y
  · have hny : 0 ≤ -y := neg_nonneg.mpr hy
    rw [truncation_of_nonneg n hx,
      show truncation n y = -truncation n (-y) by rw [truncation_neg, neg_neg],
      truncation_of_nonneg n hny, sub_neg_eq_add,
      abs_of_nonneg (add_nonneg (truncation_rad_nonneg n x) (truncation_rad_nonneg n (-y))),
      abs_of_nonneg (by linarith : 0 ≤ x - y)]
    linarith [truncation_rad_le (n := n) hx, truncation_rad_le (n := n) hny]
  · rw [abs_sub_comm, abs_sub_comm x y]
    have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    rw [truncation_of_nonneg n hy,
      show truncation n x = -truncation n (-x) by rw [truncation_neg, neg_neg],
      truncation_of_nonneg n hnx, sub_neg_eq_add,
      abs_of_nonneg (add_nonneg (truncation_rad_nonneg n y) (truncation_rad_nonneg n (-x))),
      abs_of_nonneg (by linarith : 0 ≤ y - x)]
    linarith [truncation_rad_le (n := n) hy, truncation_rad_le (n := n) hnx]
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx; have hny : 0 ≤ -y := neg_nonneg.mpr hy
    have hdiff : truncation n x - truncation n y = -(truncation n (-x) - truncation n (-y)) := by
      rw [truncation_neg, truncation_neg]; ring
    rw [hdiff, abs_neg, truncation_of_nonneg n hnx, truncation_of_nonneg n hny,
      show |x - y| = |-x - -y| by rw [← abs_neg]; congr 1; ring]
    exact truncation_rad_sub_le n (-x) (-y)

/-- Monotonicity of `|T_n(x)|` in `n`. -/
theorem abs_truncation_mono {n m : ℕ} (hnm : n ≤ m) (x : ℝ) :
    |truncation n x| ≤ |truncation m x| := by
  rw [abs_truncation_eq, abs_truncation_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [truncation_rad_nonneg]
  · exact min_le_min (max_le_max (sub_le_sub_left
      (inv_anti₀ (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hnm)) |x|) le_rfl) (Nat.cast_le.mpr hnm)

/-- Pointwise convergence `truncation n x → x` as `n → ∞` for every `x : ℝ`. -/
theorem tendsto_truncation (x : ℝ) : Tendsto (fun n : ℕ ↦ truncation n x) atTop (𝓝 x) := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.sign x * max (|x| - ((n : ℝ)⁻¹)) 0) atTop (𝓝 x) := by
    have hsub : Tendsto (fun n : ℕ ↦ max (|x| - ((n : ℝ)⁻¹)) 0) atTop (𝓝 (max (|x| - 0) 0)) :=
      (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).max
        tendsto_const_nhds
    have hsign : Real.sign x * max (|x| - 0) 0 = x := by
      rw [sub_zero, max_eq_left (abs_nonneg x)]
      rcases lt_trichotomy x 0 with hx | rfl | hx <;>
        simp [*, Real.sign_of_neg, Real.sign_of_pos, abs_of_neg, abs_of_pos]
    have hm := hsub.const_mul (Real.sign x)
    rwa [hsign] at hm
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil |x|)] with n hn
  have hle : max (|x| - ((n : ℝ)⁻¹)) 0 ≤ (n : ℝ) :=
    max_le ((sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg n))).trans
      ((Nat.le_ceil |x|).trans (Nat.cast_le.mpr hn))) (Nat.cast_nonneg n)
  rw [truncation_def, min_eq_left hle]

/-- Continuity of `truncation n` (via `1`-Lipschitzness). -/
theorem continuous_truncation (n : ℕ) : Continuous (truncation n) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa [Real.dist_eq] using abs_truncation_sub_le n x y).continuous

/-- Borel measurability of `truncation n`. -/
@[fun_prop] theorem measurable_truncation (n : ℕ) : Measurable (truncation n) :=
  (continuous_truncation n).measurable

/-- Monotonicity `\mathcal{E}_k[T_n(u)] ≤ \mathcal{E}_k[u]` of the quadratic Dirichlet form
under truncation. -/
theorem quadDirichletForm_truncation_le (k : ℝ → ℝ → ℝ≥0∞) (n : ℕ) (u : ℝ → ℝ) :
    quadDirichletForm k (fun x ↦ truncation n (u x)) ≤ quadDirichletForm k u := by
  rw [quadDirichletForm_eq, quadDirichletForm_eq]
  refine mul_le_mul_of_nonneg_left (lintegral_mono fun x ↦ lintegral_mono fun y ↦
    mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le) zero_le
  rw [← sq_abs (truncation n (u x) - truncation n (u y)), ← sq_abs (u x - u y)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncation_sub_le n (u x) (u y)) 2

private lemma tendsto_mul_const_of_le_ennreal {a : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 L)) (hle : ∀ n, a n ≤ L) (c : ℝ≥0∞) :
    Tendsto (fun n ↦ a n * c) atTop (𝓝 (L * c)) := by
  by_cases hc : c = ⊤
  · subst hc
    by_cases hL : L = 0
    · subst hL
      have h0 : ∀ n, a n * ⊤ = 0 := fun n ↦ by rw [le_zero_iff.mp (hle n), zero_mul]
      simp [h0]
    · have hev : ∀ᶠ n in atTop, 0 < a n := ha.eventually (Ioi_mem_nhds (pos_iff_ne_zero.mpr hL))
      rw [ENNReal.mul_top hL]
      exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (ENNReal.mul_top hn.ne').symm)
  · exact ENNReal.Tendsto.mul_const ha (Or.inr hc)

/-- Convergence of the quadratic Dirichlet form under truncation: for any jointly measurable
kernel `k : ℝ → ℝ → ℝ≥0∞` and measurable `u : ℝ → ℝ`,
`quadDirichletForm k (fun x ↦ truncation n (u x)) → quadDirichletForm k u` as `n → ∞`. -/
theorem tendsto_quadDirichletForm_truncation {k : ℝ → ℝ → ℝ≥0∞}
    (hk : Measurable (Function.uncurry k)) {u : ℝ → ℝ} (hu : Measurable u) :
    Tendsto (fun n : ℕ ↦ quadDirichletForm k (fun x ↦ truncation n (u x))) atTop
      (𝓝 (quadDirichletForm k u)) := by
  let f : ℕ → ℝ × ℝ → ℝ≥0∞ := fun n p ↦
    ENNReal.ofReal ((truncation n (u p.1) - truncation n (u p.2)) ^ 2) * k p.1 p.2
  let fLim : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal ((u p.1 - u p.2) ^ 2) * k p.1 p.2
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    (ENNReal.measurable_ofReal.comp
      ((((measurable_truncation n).comp (hu.comp measurable_fst)).sub
        ((measurable_truncation n).comp (hu.comp measurable_snd))).pow_const 2)).mul hk
  have hfLim_meas : Measurable fLim :=
    (ENNReal.measurable_ofReal.comp
      (((hu.comp measurable_fst).sub (hu.comp measurable_snd)).pow_const 2)).mul hk
  have hsq_le : ∀ n (p : ℝ × ℝ),
      (truncation n (u p.1) - truncation n (u p.2)) ^ 2 ≤ (u p.1 - u p.2) ^ 2 := fun n p ↦ by
      rw [← sq_abs (truncation n (u p.1) - truncation n (u p.2)), ← sq_abs (u p.1 - u p.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncation_sub_le n (u p.1) (u p.2)) 2
  have hf_le : ∀ n p, f n p ≤ fLim p := fun n p ↦
    mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hsq_le n p)) zero_le
  have hf_lim : ∀ p, Tendsto (fun n ↦ f n p) atTop (𝓝 (fLim p)) := fun p ↦
    tendsto_mul_const_of_le_ennreal
      ((ENNReal.continuous_ofReal.tendsto _).comp
        (((tendsto_truncation (u p.1)).sub (tendsto_truncation (u p.2))).pow 2))
      (fun n ↦ ENNReal.ofReal_le_ofReal (hsq_le n p)) (k p.1 p.2)
  have hprod_eq : ∀ n, quadDirichletForm k (fun x ↦ truncation n (u x)) =
      2⁻¹ * ∫⁻ p : ℝ × ℝ, f n p := fun n ↦ by
    rw [quadDirichletForm_eq, Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ (hf_meas n).aemeasurable]
  have hprod_lim : quadDirichletForm k u = 2⁻¹ * ∫⁻ p : ℝ × ℝ, fLim p := by
    rw [quadDirichletForm_eq, Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ hfLim_meas.aemeasurable]
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫⁻ p : ℝ × ℝ, f n p) atTop
      (𝓝 (∫⁻ p : ℝ × ℝ, fLim p)) :=
    tendsto_of_le_liminf_of_limsup_le
      ((lintegral_congr fun p ↦ (hf_lim p).liminf_eq.symm).trans_le (lintegral_liminf_le hf_meas))
      (limsup_le_of_le (by isBoundedDefault)
        (Eventually.of_forall fun n ↦ lintegral_mono (hf_le n)))
  simp_rw [hprod_eq, hprod_lim]
  exact ENNReal.Tendsto.const_mul hlim_int (Or.inr (by simp))

/-- Monotone convergence `∫⁻ x, ENNReal.ofReal ((truncation n (u x)) ^ 2) ∂μ →`
`∫⁻ x, ENNReal.ofReal ((u x) ^ 2) ∂μ` as `n → ∞` for any measure `μ` on `ℝ` and measurable `u`. -/
theorem tendsto_lintegral_sq_truncation (μ : Measure ℝ) {u : ℝ → ℝ} (hu : Measurable u) :
    Tendsto (fun n : ℕ ↦ ∫⁻ x, ENNReal.ofReal ((truncation n (u x)) ^ 2) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal ((u x) ^ 2) ∂μ)) := by
  let g : ℕ → ℝ → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal ((truncation n (u x)) ^ 2)
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    ENNReal.measurable_ofReal.comp (((measurable_truncation n).comp hu).pow_const 2)
  have hg_mono : Monotone g := fun n m hnm x ↦ ENNReal.ofReal_le_ofReal <| by
    rw [← sq_abs (truncation n (u x)), ← sq_abs (truncation m (u x))]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncation_mono hnm (u x)) 2
  have hg_sup : ∀ x, ⨆ n : ℕ, g n x = ENNReal.ofReal ((u x) ^ 2) := fun x ↦
    tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ h ↦ hg_mono h x)
      ((ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_truncation (u x)).pow 2))
  have hsup : ⨆ n : ℕ, (∫⁻ x, g n x ∂μ) = ∫⁻ x, ENNReal.ofReal ((u x) ^ 2) ∂μ := by
    rw [← lintegral_iSup hg_meas hg_mono]; exact lintegral_congr hg_sup
  rw [← hsup]; exact tendsto_atTop_iSup fun _ _ h ↦ lintegral_mono (hg_mono h)

/-! ### Power-weight integrability helpers and `L^2(\mathbb{R}, dx)` Hardy inequalities -/

private lemma lintegral_const_mul_ofReal {μ : Measure ℝ} (c : ℝ≥0∞) {f : ℝ → ℝ}
    (hf : Measurable f) :
    ∫⁻ x, c * ENNReal.ofReal (f x) ∂μ = c * ∫⁻ x, ENNReal.ofReal (f x) ∂μ :=
  lintegral_const_mul c (ENNReal.measurable_ofReal.comp hf)

private lemma lintegral_mul_const_ofReal {μ : Measure ℝ} (c : ℝ≥0∞) {f : ℝ → ℝ}
    (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (f x) * c ∂μ = (∫⁻ x, ENNReal.ofReal (f x) ∂μ) * c :=
  lintegral_mul_const c (ENNReal.measurable_ofReal.comp hf)

private lemma integrableOn_even_neg {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x) {s t : Set ℝ}
    (hst : ∀ x, x ∈ t ↔ -x ∈ s) (hf : IntegrableOn f s volume) : IntegrableOn f t volume := by
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' s = t := Set.ext fun x ↦ (hst x).symm
  let m : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
  have hf' : IntegrableOn f s (Measure.map (fun x : ℝ ↦ -x) volume) := by
    rwa [Measure.map_neg_eq_self]
  have h := m.integrableOn_map_iff.mp hf'
  rw [hpre] at h
  exact h.congr (ae_of_all _ fun x ↦ heven x)

private lemma integrableOn_Icc_abs_rpow_neg {γ : ℝ} (hγ : γ < 1) :
    IntegrableOn (fun x : ℝ ↦ |x| ^ (-γ)) (Icc (-1 : ℝ) 1) volume := by
  have hpos : IntegrableOn (fun x : ℝ ↦ |x| ^ (-γ)) (Ioo (0 : ℝ) 1) volume :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith : -1 < -γ)).congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx.1]) measurableSet_Ioo
  have hneg : IntegrableOn (fun x : ℝ ↦ |x| ^ (-γ)) (Ioo (-1 : ℝ) 0) volume :=
    integrableOn_even_neg (fun x ↦ by simp [abs_neg])
      (fun x ↦ by simp only [mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith)
      hpos
  refine (hneg.union hpos).congr_set_ae <| ae_eq_set.mpr ⟨?_, ?_⟩
  · have hdiff : (Icc (-1 : ℝ) 1 : Set ℝ) \ (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1) ⊆ ({-1, 0, 1} : Set ℝ) := by
      intro x ⟨hx1, hx2⟩
      simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hx2
      simp only [mem_insert_iff, mem_singleton_iff]
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · left; linarith [hx1.1, hx2.1.resolve_right (not_le_of_gt hlt)]
      · right; left; rfl
      · right; right; linarith [hx1.2, hx2.2.resolve_left (not_le_of_gt hgt)]
    exact measure_mono_null hdiff ((Set.toFinite _).measure_zero volume)
  · have hsub : Ioo (-1 : ℝ) 0 ∪ Ioo 0 1 ⊆ Icc (-1 : ℝ) 1 :=
      union_subset (fun x hx ↦ ⟨hx.1.le, hx.2.le.trans zero_le_one⟩)
        (fun x hx ↦ ⟨by linarith [hx.1], hx.2.le⟩)
    rw [sdiff_eq_empty.mpr hsub, measure_empty]

private lemma integrableOn_compl_Icc_abs_rpow_neg_sub_one {α : ℝ} (hα₀ : 0 < α) :
    IntegrableOn (fun x : ℝ ↦ |x| ^ (-α - 1)) ((Icc (-1 : ℝ) 1)ᶜ) volume := by
  have hpos : IntegrableOn (fun x : ℝ ↦ |x| ^ (-α - 1)) (Ioi (1 : ℝ)) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) zero_lt_one).congr_fun
      (fun x hx ↦ by rw [abs_of_pos (zero_lt_one.trans hx)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ ↦ |x| ^ (-α - 1)) (Iio (-1 : ℝ)) volume :=
    integrableOn_even_neg (fun x ↦ by simp [abs_neg])
      (fun x ↦ by simp only [mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith) hpos
  have hcompl : (Icc (-1 : ℝ) 1)ᶜ = Iio (-1 : ℝ) ∪ Ioi 1 := by
    ext x; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  rw [hcompl]; exact hneg.union hpos

private lemma lintegral_Ioo_rpow_neg_eq_top {γ : ℝ} (hγ : 1 ≤ γ) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-γ)) = ⊤ := by
  by_contra hne
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-γ)) (Ioo (0 : ℝ) 1) volume :=
    ⟨(measurable_id.pow_const (-γ)).aestronglyMeasurable,
      lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦
        Real.eNorm_eq_ofReal (Real.rpow_nonneg hx.1.le _)) (lt_top_iff_ne_top.mpr hne)⟩
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hint]

private lemma integrable_exp_neg_mul_sq_local {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ Real.exp (-c * x ^ 2)) volume := by
  have hexp_pos : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_neg_Ioi 0).congr_fun (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  have hexp_neg : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Iio (0 : ℝ)) volume :=
    integrableOn_even_neg (fun x ↦ by simp [abs_neg])
      (fun x ↦ by simp only [mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith) hexp_pos
  have hexp_all : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) volume := by
    rw [← integrableOn_univ]
    refine (hexp_neg.union hexp_pos).congr_set_ae <| ae_eq_set.mpr ⟨?_, by simp⟩
    have hcompl : (univ : Set ℝ) \ (Iio 0 ∪ Ioi 0) = {0} := by
      ext x; rw [Set.mem_sdiff, mem_union, mem_Iio, mem_Ioi, mem_singleton_iff, ← ne_iff_lt_or_gt]
      simp
    rw [hcompl, Real.volume_singleton]
  refine (hexp_all.const_mul (Real.exp ((4 * c)⁻¹))).mono' (Real.continuous_exp.comp
    (continuous_const.mul (continuous_id.pow 2))).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ c * (|x| - (2 * c)⁻¹) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  have hident : -c * x ^ 2 - ((4 * c)⁻¹ + -|x|) = -(c * (|x| - (2 * c)⁻¹) ^ 2) := by
    rw [← sq_abs x]; field_simp [hc.ne']; ring
  linarith

/-- For `0 < α < 1`, `n : ℕ`, and measurable `u ∈ L^2(volume)`, the truncated function
`x ↦ truncation n (u x)` belongs to `L^2(weightMeasure α)`. -/
theorem memLp_weightMeasure_truncation_of_memLp_volume {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (n : ℕ) {u : ℝ → ℝ} (hu_meas : Measurable u) (hu : MemLp u 2 volume) :
    MemLp (fun x ↦ truncation n (u x)) 2 (weightMeasure α) := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
  refine memLp_weightMeasure_of_integrable two_pos ((measurable_truncation n).comp hu_meas) ?_
  have hsq_int : Integrable (fun x ↦ (u x) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using hu.integrable_sq
  have hmeas : Measurable (fun x ↦ |truncation n (u x)| ^ (2 : ℝ) * |x| ^ (-α)) :=
    ((continuous_abs.measurable.comp ((measurable_truncation n).comp hu_meas)).pow_const 2).mul
      (continuous_abs.measurable.pow_const (-α))
  rw [← integrableOn_univ, ← union_compl_self (Icc (-1 : ℝ) 1)]
  refine IntegrableOn.union ?_ ?_
  · refine ((integrableOn_Icc_abs_rpow_neg hα₁).const_mul ((n : ℝ) ^ 2)).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)), Real.rpow_two]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (abs_truncation_le_nat n (u x)) 2)
      (Real.rpow_nonneg (abs_nonneg _) _)
  · refine hsq_int.integrableOn.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    have hgt : 1 < |x| := by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
      rcases hx with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;>
        linarith
    have hrpow : |x| ^ (-α) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hgt.le (neg_nonpos.mpr hα₀.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)), Real.rpow_two]
    calc |truncation n (u x)| ^ 2 * |x| ^ (-α)
        ≤ |truncation n (u x)| ^ 2 * 1 := mul_le_mul_of_nonneg_left hrpow (sq_nonneg _)
      _ = |truncation n (u x)| ^ 2 := mul_one _
      _ ≤ (u x) ^ 2 := by
            rw [← sq_abs (u x)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncation_le n (u x)) 2

private lemma integrable_sq_mul_pos_neg {u w : ℝ → ℝ}
    (hint : Integrable (fun x ↦ (u x) ^ 2 * w x) volume) :
    Integrable (fun x ↦ (u x) ^ 2 * max (w x) 0) volume ∧
      Integrable (fun x ↦ (u x) ^ 2 * max (-w x) 0) volume ∧
      ∫ x, (u x) ^ 2 * w x =
        (∫ x, (u x) ^ 2 * max (w x) 0) - ∫ x, (u x) ^ 2 * max (-w x) 0 := by
  have hpos : Integrable (fun x ↦ (u x) ^ 2 * max (w x) 0) volume :=
    hint.pos_part.congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero])
  have hneg : Integrable (fun x ↦ (u x) ^ 2 * max (-w x) 0) volume :=
    hint.neg.pos_part.congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [Pi.neg_apply, ← mul_neg, mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero])
  refine ⟨hpos, hneg, ?_⟩
  rw [← integral_sub hpos hneg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rcases le_total 0 (w x) with hw | hw
  · rw [max_eq_left hw, max_eq_right (neg_nonpos.mpr hw), mul_zero, sub_zero]
  · rw [max_eq_right hw, max_eq_left (neg_nonneg.mpr hw), mul_zero, zero_sub, mul_neg, neg_neg]

private lemma ofReal_le_add_of_sub_ereal_le {a b : ℝ} {e : ℝ≥0∞} (hb : 0 ≤ b)
    (h : ((a - b : ℝ) : EReal) ≤ (e : EReal)) : ENNReal.ofReal a ≤ e + ENNReal.ofReal b := by
  by_cases he : e = ⊤
  · rw [he, top_add]; exact le_top
  · rw [← EReal.coe_ennreal_toReal he, EReal.coe_le_coe_iff] at h
    calc ENNReal.ofReal a ≤ ENNReal.ofReal (e.toReal + b) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal e.toReal + ENNReal.ofReal b := ENNReal.ofReal_add ENNReal.toReal_nonneg hb
      _ = e + ENNReal.ofReal b := by rw [ENNReal.ofReal_toReal he]

/-- Positive/negative-part `L^2(volume)` quadratic Hardy inequality: for `0 < α < 1`,
`-2 < β < 2 * α`, `0 < s`, `k ∈ K_\alpha`, and measurable `u ∈ L^2(volume)`,
`∫⁻ x, ENNReal.ofReal ((u x) ^ 2 * max (w x) 0) ≤ quadDirichletForm k u +`
`∫⁻ x, ENNReal.ofReal ((u x) ^ 2 * max (-w x) 0)` where `w = hardyWeight α k 2 s β`. -/
theorem hardy_inequality_volume_pos_neg_parts {α β s : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₁ : -2 < β) (hβ₂ : β < 2 * α) (hs : 0 < s)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu : MemLp u 2 volume) :
    ∫⁻ x, ENNReal.ofReal ((u x) ^ 2 * max (hardyWeight α k 2 s β x) 0) ≤
      quadDirichletForm k u +
        ∫⁻ x, ENNReal.ofReal ((u x) ^ 2 * max (-hardyWeight α k 2 s β x) 0) := by
  let w : ℝ → ℝ := hardyWeight α k 2 s β
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have hstep : ∀ n : ℕ,
      ∫⁻ x, ENNReal.ofReal ((truncation n (u x)) ^ 2 * max (w x) 0) ≤
        quadDirichletForm k u + ∫⁻ x, ENNReal.ofReal ((u x) ^ 2 * max (-w x) 0) := by
    intro n
    let un : ℝ → ℝ := fun x ↦ truncation n (u x)
    have hun_meas : Measurable un := (measurable_truncation n).comp hu_meas
    have hun_lp : MemLp un (ENNReal.ofReal (2 : ℝ)) (weightMeasure α) := by
      simpa using memLp_weightMeasure_truncation_of_memLp_volume hα₀ hα₁ n hu_meas hu
    have hhardy := hardy_inequality_of_memLp (k := k) hα₀ (by linarith : α < 2) hpq hβ₁ hβ₂ hβ₁
      hβ₂ hs hun_meas hun_lp
    have hint : Integrable (fun x ↦ (un x) ^ 2 * w x) volume := by
      simpa [Real.rpow_two, sq_abs] using
        integrable_abs_rpow_mul_hardyWeight_of_memLp (k := k) (s := s) (β := β) two_pos hun_meas
          hun_lp
    obtain ⟨hpos_int, hneg_int, hsplit⟩ := integrable_sq_mul_pos_neg hint
    have hrew : ∫ x, |un x| ^ (2 : ℝ) * w x =
        (∫ x, (un x) ^ 2 * max (w x) 0) - ∫ x, (un x) ^ 2 * max (-w x) 0 := by
      rw [← hsplit]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [Real.rpow_two, sq_abs])
    rw [hrew, ← quadDirichletForm_def] at hhardy
    have hnn_pos : ∀ x, 0 ≤ (un x) ^ 2 * max (w x) 0 := fun _ ↦
      mul_nonneg (sq_nonneg _) (le_max_right _ _)
    have hnn_neg : ∀ x, 0 ≤ (un x) ^ 2 * max (-w x) 0 := fun _ ↦
      mul_nonneg (sq_nonneg _) (le_max_right _ _)
    have hbound := ofReal_le_add_of_sub_ereal_le (integral_nonneg hnn_neg) hhardy
    rw [ofReal_integral_eq_lintegral_ofReal hpos_int (ae_of_all _ hnn_pos),
      ofReal_integral_eq_lintegral_ofReal hneg_int (ae_of_all _ hnn_neg)] at hbound
    refine hbound.trans (add_le_add (quadDirichletForm_truncation_le k n u) (lintegral_mono fun x ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (le_max_right _ _))))
    rw [← sq_abs (un x), ← sq_abs (u x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncation_le n (u x)) 2
  let μpos : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (max (w x) 0))
  have hdens_meas : Measurable (fun x ↦ ENNReal.ofReal (max (w x) 0)) :=
    ENNReal.measurable_ofReal.comp ((measurable_hardyWeight α k 2 s β).max measurable_const)
  have hrew : ∀ v : ℝ → ℝ, Measurable v →
      ∫⁻ x, ENNReal.ofReal ((v x) ^ 2) ∂μpos =
        ∫⁻ x, ENNReal.ofReal ((v x) ^ 2 * max (w x) 0) := fun v hv ↦ by
    have hv2 : Measurable (fun x ↦ ENNReal.ofReal ((v x) ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hv.pow_const 2)
    rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas hv2]
    refine lintegral_congr fun x ↦ ?_
    rw [Pi.mul_apply, mul_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hrew_n : ∀ n : ℕ,
      ∫⁻ x, ENNReal.ofReal ((truncation n (u x)) ^ 2) ∂μpos =
        ∫⁻ x, ENNReal.ofReal ((truncation n (u x)) ^ 2 * max (w x) 0) := fun n ↦
    hrew _ ((measurable_truncation n).comp hu_meas)
  have hlim : Tendsto (fun n : ℕ ↦ ∫⁻ x, ENNReal.ofReal ((truncation n (u x)) ^ 2 * max (w x) 0))
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal ((u x) ^ 2 * max (w x) 0))) := by
    simpa only [hrew_n, hrew u hu_meas] using tendsto_lintegral_sq_truncation μpos hu_meas
  exact le_of_tendsto hlim (Eventually.of_forall hstep)

/-- Nonnegative-weight `L^2(volume)` quadratic Hardy inequality: for `0 < α < 1`,
`-2 < β < 2 * α`, `0 < s`, `k ∈ K_\alpha` with `0 ≤ coeffPlus α k 2 s β` and
`0 ≤ coeffMinus α k 2 s β`, and measurable `u ∈ L^2(volume)`,
`∫⁻ x, ENNReal.ofReal ((u x) ^ 2 * hardyWeight α k 2 s β x) ≤ quadDirichletForm k u`. -/
theorem hardy_inequality_volume_of_nonneg {α β s : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₁ : -2 < β) (hβ₂ : β < 2 * α) (hs : 0 < s)
    (hpos : 0 ≤ coeffPlus α k 2 s β) (hneg : 0 ≤ coeffMinus α k 2 s β)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu : MemLp u 2 volume) :
    ∫⁻ x, ENNReal.ofReal ((u x) ^ 2 * hardyWeight α k 2 s β x) ≤ quadDirichletForm k u := by
  have hnn : ∀ x, 0 ≤ hardyWeight α k 2 s β x := fun x ↦ by
    rw [hardyWeight_def]; refine mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) ?_
    split_ifs <;> linarith
  have h := hardy_inequality_volume_pos_neg_parts (k := k) hα₀ hα₁ hβ₁ hβ₂ hs hu_meas hu
  simpa [fun x ↦ max_eq_left (hnn x), fun x ↦ max_eq_right (neg_nonpos.mpr (hnn x))] using h

/-- Signed-weight `L^2(volume)` quadratic Hardy inequality: for `0 < α < 1`, `-2 < β < 2 * α`,
`0 < s`, `k ∈ K_\alpha`, and measurable `u ∈ L^2(volume)` such that
`x ↦ (u x) ^ 2 * hardyWeight α k 2 s β x` is Lebesgue integrable,
`∫ x, (u x) ^ 2 * hardyWeight α k 2 s β x ≤ quadDirichletForm k u` in `EReal`. -/
theorem hardy_inequality_volume_of_integrable {α β s : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₁ : -2 < β) (hβ₂ : β < 2 * α) (hs : 0 < s)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu : MemLp u 2 volume)
    (hint : Integrable (fun x ↦ (u x) ^ 2 * hardyWeight α k 2 s β x) volume) :
    ((∫ x, (u x) ^ 2 * hardyWeight α k 2 s β x : ℝ) : EReal) ≤
      (quadDirichletForm k u : EReal) := by
  obtain ⟨hpos_int, hneg_int, hsplit⟩ := integrable_sq_mul_pos_neg hint
  have hbound := hardy_inequality_volume_pos_neg_parts (k := k) hα₀ hα₁ hβ₁ hβ₂ hs hu_meas hu
  rw [← ofReal_integral_eq_lintegral_ofReal hpos_int
        (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (le_max_right _ _)),
      ← ofReal_integral_eq_lintegral_ofReal hneg_int
        (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (le_max_right _ _))] at hbound
  by_cases hE : quadDirichletForm k u = ⊤
  · rw [hE]; exact le_top
  · rw [hsplit, ← EReal.coe_ennreal_toReal hE, EReal.coe_le_coe_iff]
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hE, ENNReal.ofReal_ne_top⟩) hbound
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (le_max_right _ _)),
      ENNReal.toReal_add hE ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (le_max_right _ _))]
      at htr
    linarith

/-- Fractional Laplacian quadratic Hardy inequality on `L^2(volume)`: for `0 < α < 1` and
measurable `u ∈ L^2(volume)`,
`∫⁻ x, ENNReal.ofReal ((u x) ^ 2 * (kappaDelta α ((1 - α) / 2) * |x| ^ (-α))) ≤`
`quadDirichletForm (fracLapKernel α) u`. -/
theorem fracLap_hardy_inequality_volume {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu : MemLp u 2 volume) :
    ∫⁻ x, ENNReal.ofReal ((u x) ^ 2 * (kappaDelta α ((1 - α) / 2) * |x| ^ (-α))) ≤
      quadDirichletForm (fracLapKernel α) u := by
  have hα₂ : α < 2 := by linarith
  have : IsHomogKernel α (fracLapKernel α) := isHomogKernel_fracLapKernel hα₀ hα₂
  have hκ_pos : 0 < kappaDelta α ((1 - α) / 2) := kappaDelta_half_pos hα₀ hα₂ hα₁.ne
  have hcP : coeffPlus α (fracLapKernel α) 2 1 (α - 1) = kappaDelta α ((1 - α) / 2) := by
    have h := coeffPlus_two_sq α (fracLapKernel α) zero_le_one ((α - 1) / 2)
    rw [one_pow, show 2 * ((α - 1) / 2) = α - 1 by ring] at h
    rw [h, constPlus_fracLapKernel_one hα₀ hα₂ (by linarith) (by linarith),
      show -((α - 1) / 2) = (1 - α) / 2 by ring]
  have hcM : coeffMinus α (fracLapKernel α) 2 1 (α - 1) = kappaDelta α ((1 - α) / 2) := by
    have h := coeffMinus_two_sq α (fracLapKernel α) zero_le_one ((α - 1) / 2)
    rw [one_pow, show 2 * ((α - 1) / 2) = α - 1 by ring] at h
    rw [h, constMinus_fracLapKernel_one hα₀ hα₂ (by linarith) (by linarith),
      show -((α - 1) / 2) = (1 - α) / 2 by ring]
  have hw_eq : ∀ x, hardyWeight α (fracLapKernel α) 2 1 (α - 1) x =
      kappaDelta α ((1 - α) / 2) * |x| ^ (-α) := fun x ↦ by
    have h := quadHardyWeight_fracLapKernel_one hα₀ hα₂ (by linarith : -1 < (α - 1) / 2)
      (by linarith : (α - 1) / 2 < α) x
    rw [quadHardyWeight_def, one_pow, show 2 * ((α - 1) / 2) = α - 1 by ring,
      show -((α - 1) / 2) = (1 - α) / 2 by ring] at h
    exact h
  simpa only [hw_eq] using hardy_inequality_volume_of_nonneg (k := fracLapKernel α) hα₀ hα₁
    (by linarith : -2 < α - 1) (by linarith : α - 1 < 2 * α) one_pos
    (hcP ▸ hκ_pos.le) (hcM ▸ hκ_pos.le) hu_meas hu

/-! ### Section 5.3: Gaussian analysis and compiled-source discrepancy counterexamples -/

/-- For `0 < α < 1`, the Gaussian `x ↦ Real.exp (-x ^ 2)` belongs to `L^2(weightMeasure α)`. -/
theorem gaussian_memLp_weightMeasure_of_lt_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    MemLp (fun x : ℝ ↦ Real.exp (-x ^ 2)) 2 (weightMeasure α) := by
  have hmeas : Measurable (fun x : ℝ ↦ Real.exp (-x ^ 2)) :=
    Real.continuous_exp.measurable.comp (measurable_id.pow_const 2).neg
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
  refine memLp_weightMeasure_of_integrable two_pos hmeas ?_
  have hprod_meas : Measurable (fun x : ℝ ↦ |Real.exp (-x ^ 2)| ^ (2 : ℝ) * |x| ^ (-α)) :=
    ((continuous_abs.measurable.comp hmeas).pow_const 2).mul
      (continuous_abs.measurable.pow_const (-α))
  rw [← integrableOn_univ, ← union_compl_self (Icc (-1 : ℝ) 1)]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_Icc_abs_rpow_neg hα₁).mono' hprod_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)), Real.rpow_two, sq_abs]
    have hle1 : (Real.exp (-x ^ 2)) ^ 2 ≤ 1 := by
      have he : Real.exp (-x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))
      nlinarith [Real.exp_pos (-x ^ 2)]
    simpa using mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg (abs_nonneg x) (-α))
  · refine (integrable_exp_neg_mul_sq_local two_pos).integrableOn.mono'
      hprod_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    have hgt : 1 < |x| := by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
      rcases hx with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;>
        linarith
    have hrpow : |x| ^ (-α) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hgt.le (neg_nonpos.mpr hα₀.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)), Real.rpow_two, sq_abs, ← Real.exp_nat_mul,
      show (2 : ℕ) * (-x ^ 2) = -2 * x ^ 2 by push_cast; ring]
    exact (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le).trans_eq (mul_one _)

private lemma lintegral_gaussian_sq_mul_abs_rpow_neg_eq_top {α : ℝ} (hα₁ : 1 ≤ α) :
    ∫⁻ x, ENNReal.ofReal ((Real.exp (-x ^ 2)) ^ 2 * |x| ^ (-α)) = ⊤ := by
  have hc_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  have hle : ENNReal.ofReal (Real.exp (-2)) *
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-α)) ≤
      ∫⁻ x, ENNReal.ofReal ((Real.exp (-x ^ 2)) ^ 2 * |x| ^ (-α)) := by
    rw [← lintegral_const_mul_ofReal (f := fun x : ℝ ↦ x ^ (-α)) _ (measurable_id.pow_const (-α))]
    refine le_trans (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_)
      (setLIntegral_le_lintegral _ _)
    rw [← ENNReal.ofReal_mul hc_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_pos hx.1]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx.1.le (-α))
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; nlinarith [hx.1, hx.2])
  rw [lintegral_Ioo_rpow_neg_eq_top hα₁, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hle
  exact top_unique hle

/-- For `1 ≤ α`, the Gaussian `x ↦ Real.exp (-x ^ 2)` does not belong to `L^2(weightMeasure α)`.
-/
theorem gaussian_not_memLp_weightMeasure_of_one_le {α : ℝ} (hα₁ : 1 ≤ α) :
    ¬ MemLp (fun x : ℝ ↦ Real.exp (-x ^ 2)) 2 (weightMeasure α) := by
  intro hu
  have hmeas : Measurable (fun x : ℝ ↦ Real.exp (-x ^ 2)) :=
    Real.continuous_exp.measurable.comp (measurable_id.pow_const 2).neg
  have hint := integrable_abs_rpow_mul_rpow_neg_of_memLp two_pos hmeas
    (by simpa using hu : MemLp (fun x : ℝ ↦ Real.exp (-x ^ 2)) (ENNReal.ofReal 2) (weightMeasure α))
  have hfin : ∫⁻ x, ENNReal.ofReal ((Real.exp (-x ^ 2)) ^ 2 * |x| ^ (-α)) < ⊤ :=
    lt_of_eq_of_lt (lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _)), Real.rpow_two, sq_abs]) hint.2
  rw [lintegral_gaussian_sq_mul_abs_rpow_neg_eq_top hα₁] at hfin
  exact lt_irrefl _ hfin

private lemma quadDirichletForm_lt_top_of_bound {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) {u M : ℝ → ℝ} (hu_meas : Measurable u) (hM_meas : Measurable M)
    (hM_nn : ∀ x, 0 ≤ M x) (hsq_int : Integrable (fun x ↦ (u x) ^ 2) volume)
    (hM_int : Integrable M volume)
    (hdiff : ∀ x h : ℝ, |h| ≤ 1 → (u x - u (x + h)) ^ 2 ≤ M x * h ^ 2) :
    quadDirichletForm k u < ⊤ := by
  obtain ⟨c, _, hbd⟩ := IsHomogKernel.bound_nu (α := α) (k := k)
  let g : ℝ → ℝ → ℝ≥0∞ := fun x h ↦
    ENNReal.ofReal ((u x - u (x + h)) ^ 2) * (ENNReal.ofReal |h|) ^ (-α - 1)
  have hg_meas : Measurable (Function.uncurry g) :=
    (ENNReal.measurable_ofReal.comp (((hu_meas.comp measurable_fst).sub
      (hu_meas.comp (measurable_fst.add measurable_snd))).pow_const 2)).mul
      ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_snd)).pow_const _)
  have hshift : ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((u x - u y) ^ 2) * nuAlpha α x y =
      ∫⁻ x, ∫⁻ h, g x h := by
    refine lintegral_congr fun x ↦ ?_
    rw [← lintegral_add_left_eq_self (fun y ↦ ENNReal.ofReal ((u x - u y) ^ 2) * nuAlpha α x y) x]
    exact lintegral_congr fun h ↦ by simp [g, nuAlpha_def, abs_neg]
  let S : Set ℝ := Icc (-1 : ℝ) 1
  have hsplit : ∫⁻ x, ∫⁻ h, g x h = (∫⁻ x, ∫⁻ h in S, g x h) + ∫⁻ x, ∫⁻ h in Sᶜ, g x h := by
    have h1 : ∀ x, ∫⁻ h, g x h = (∫⁻ h in S, g x h) + ∫⁻ h in Sᶜ, g x h := fun x ↦
      (lintegral_add_compl (g x) measurableSet_Icc).symm
    simp_rw [h1]
    exact lintegral_add_left (hg_meas.lintegral_prod_right' (ν := volume.restrict S)) _
  have hS_lt : ∫⁻ x, ∫⁻ h in S, g x h < ⊤ := by
    have hle : ∫⁻ x, ∫⁻ h in S, g x h ≤
        (∫⁻ x, ENNReal.ofReal (M x)) * ∫⁻ h in S, ENNReal.ofReal (|h| ^ (1 - α)) := by
      rw [← lintegral_mul_const_ofReal _ hM_meas]
      refine lintegral_mono fun x ↦ ?_
      rw [← lintegral_const_mul_ofReal _ (continuous_abs.measurable.pow_const (1 - α))]
      refine setLIntegral_mono' measurableSet_Icc fun h hh ↦ ?_
      rcases eq_or_ne h 0 with rfl | hne
      · simp [g]
      · have hpos : 0 < |h| := abs_pos.mpr hne
        have hexp : h ^ 2 * |h| ^ (-α - 1) = |h| ^ (1 - α) := by
          rw [← sq_abs h, ← Real.rpow_natCast |h| 2, ← Real.rpow_add hpos]; congr 1; push_cast; ring
        calc g x h ≤ ENNReal.ofReal (M x * h ^ 2) * (ENNReal.ofReal |h|) ^ (-α - 1) :=
              mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hdiff x h (abs_le.mpr hh)))
                zero_le
          _ = ENNReal.ofReal (M x) * ENNReal.ofReal (|h| ^ (1 - α)) := by
              rw [ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.ofReal_mul (mul_nonneg (hM_nn x)
                (sq_nonneg h)), mul_assoc, hexp, ENNReal.ofReal_mul (hM_nn x)]
    have hM_fin : ∫⁻ x, ENNReal.ofReal (M x) < ⊤ :=
      lt_of_eq_of_lt (lintegral_congr fun x ↦ (Real.eNorm_eq_ofReal (hM_nn x)).symm) hM_int.2
    have hI_fin : ∫⁻ h in S, ENNReal.ofReal (|h| ^ (1 - α)) < ⊤ := by
      have hint := integrableOn_Icc_abs_rpow_neg (γ := α - 1) (by linarith)
      refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Icc fun h _ ↦ ?_) hint.2
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg h) _), show -(α - 1) = 1 - α by ring]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top hM_fin hI_fin)
  have hSc_lt : ∫⁻ x, ∫⁻ h in Sᶜ, g x h < ⊤ := by
    rw [lintegral_lintegral_swap hg_meas.aemeasurable]
    let I2 : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal ((u x) ^ 2)
    have hI2_fin : I2 < ⊤ :=
      lt_of_eq_of_lt (lintegral_congr fun x ↦ (Real.eNorm_eq_ofReal (sq_nonneg _)).symm) hsq_int.2
    have hle : ∫⁻ h in Sᶜ, ∫⁻ x, g x h ≤
        (4 * I2) * ∫⁻ h in Sᶜ, ENNReal.ofReal (|h| ^ (-α - 1)) := by
      rw [← lintegral_const_mul_ofReal _ (continuous_abs.measurable.pow_const (-α - 1))]
      refine setLIntegral_mono' measurableSet_Icc.compl fun h hh ↦ ?_
      have hpos : 0 < |h| := abs_pos.mpr (by rintro rfl; exact hh ⟨by norm_num, by norm_num⟩)
      dsimp only [g]
      rw [lintegral_mul_const_ofReal (f := fun x ↦ (u x - u (x + h)) ^ 2) _
        ((hu_meas.sub (hu_meas.comp (measurable_id.add measurable_const))).pow_const 2),
        ENNReal.ofReal_rpow_of_pos hpos]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      calc ∫⁻ x, ENNReal.ofReal ((u x - u (x + h)) ^ 2)
          ≤ ∫⁻ x, (2 * ENNReal.ofReal ((u x) ^ 2) + 2 * ENNReal.ofReal ((u (x + h)) ^ 2)) :=
            lintegral_mono fun x ↦ by
              rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
                ← ENNReal.ofReal_mul zero_le_two,
                ← ENNReal.ofReal_add (mul_nonneg zero_le_two (sq_nonneg _))
                  (mul_nonneg zero_le_two (sq_nonneg _))]
              exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (u x + u (x + h))])
        _ = 2 * I2 + 2 * ∫⁻ x, ENNReal.ofReal ((u (x + h)) ^ 2) := by
            rw [lintegral_add_left (f := fun x ↦ 2 * ENNReal.ofReal ((u x) ^ 2))
                (measurable_const.mul (ENNReal.measurable_ofReal.comp (hu_meas.pow_const 2))),
              lintegral_const_mul_ofReal (f := fun x ↦ (u x) ^ 2) _ (hu_meas.pow_const 2),
              lintegral_const_mul_ofReal (f := fun x ↦ (u (x + h)) ^ 2) _
                ((hu_meas.comp (measurable_id.add measurable_const)).pow_const 2)]
        _ = 4 * I2 := by
            rw [lintegral_add_right_eq_self (fun x ↦ ENNReal.ofReal ((u x) ^ 2)) h]; ring
    have hIc_fin : ∫⁻ h in Sᶜ, ENNReal.ofReal (|h| ^ (-α - 1)) < ⊤ :=
      lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Icc.compl fun h _ ↦
        (Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg h) _)).symm)
        (integrableOn_compl_Icc_abs_rpow_neg_sub_one hα₀).2
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hI2_fin) hIc_fin)
  have hnu_lt : ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((u x - u y) ^ 2) * nuAlpha α x y < ⊤ := by
    rw [hshift, hsplit]; exact ENNReal.add_lt_top.mpr ⟨hS_lt, hSc_lt⟩
  have hform_le : quadDirichletForm k u ≤
      2⁻¹ * ENNReal.ofReal c * ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((u x - u y) ^ 2) * nuAlpha α x y := by
    rw [quadDirichletForm_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have houter : Measurable (fun x : ℝ ↦
        ∫⁻ y, ENNReal.ofReal ((u x - u y) ^ 2) * nuAlpha α x y) :=
      ((ENNReal.measurable_ofReal.comp (((hu_meas.comp measurable_fst).sub
        (hu_meas.comp measurable_snd)).pow_const 2)).mul
          (measurable_nuAlpha α)).lintegral_prod_right'
    rw [← lintegral_const_mul _ houter]
    refine lintegral_mono fun x ↦ ?_
    have hinner : Measurable (fun y : ℝ ↦ ENNReal.ofReal ((u x - u y) ^ 2) * nuAlpha α x y) :=
      (ENNReal.measurable_ofReal.comp ((measurable_const.sub hu_meas).pow_const 2)).mul
        ((measurable_nuAlpha α).comp (measurable_const.prodMk measurable_id))
    rw [← lintegral_const_mul _ hinner]
    exact lintegral_mono fun y ↦ by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hbd x y) zero_le
  exact lt_of_le_of_lt hform_le (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top) hnu_lt)

/-- For every `0 < α < 2` and `k ∈ K_\alpha`, the Gaussian `x ↦ e^{-x^2}` has finite quadratic
Dirichlet form `\mathcal{E}_k[e^{-x^2}] < ∞`. -/
theorem gaussian_quadDirichletForm_lt_top {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) :
    quadDirichletForm k (fun x : ℝ ↦ Real.exp (-x ^ 2)) < ⊤ := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2)
  let M : ℝ → ℝ := fun x ↦ 4 * Real.exp 1 * Real.exp (-(2⁻¹) * x ^ 2)
  have hg_meas : Measurable g :=
    Real.continuous_exp.measurable.comp (measurable_id.pow_const 2).neg
  have hM_meas : Measurable M :=
    measurable_const.mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.pow_const 2)))
  have hsq_int : Integrable (fun x ↦ (g x) ^ 2) volume :=
    (integrable_exp_neg_mul_sq_local two_pos).congr (ae_of_all _ fun x ↦ by
      dsimp only [g]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  have hM_int : Integrable M volume :=
    (integrable_exp_neg_mul_sq_local (by norm_num : (0 : ℝ) < 2⁻¹)).const_mul (4 * Real.exp 1)
  refine quadDirichletForm_lt_top_of_bound (k := k) hα₀ hα₂ hg_meas hM_meas
    (fun _ ↦ by positivity) hsq_int hM_int fun x h hh ↦ ?_
  let C : ℝ := 2 * Real.exp (1 / 2) * Real.exp (-x ^ 2 / 4)
  have hderiv : ∀ t ∈ uIcc x (x + h), HasDerivWithinAt g (-2 * t * Real.exp (-t ^ 2))
      (uIcc x (x + h)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * t) t := by
      convert (hasDerivAt_pow 2 t).neg using 1; ring
    have h2 : HasDerivAt g (Real.exp (-t ^ 2) * (-2 * t)) t := (Real.hasDerivAt_exp _).comp t h1
    rw [mul_comm] at h2; exact h2.hasDerivWithinAt
  have hbound : ∀ t ∈ uIcc x (x + h), ‖-2 * t * Real.exp (-t ^ 2)‖ ≤ C := fun t ht ↦ by
    have htx : |t - x| ≤ 1 := by
      have h1 : |t - x| ≤ |h| := by
        rcases mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      exact h1.trans hh
    have hsq_le : (t - x) ^ 2 ≤ 1 := by rw [← sq_abs (t - x)]; nlinarith [abs_nonneg (t - x)]
    have hquad : -t ^ 2 / 2 ≤ 1 / 2 - x ^ 2 / 4 := by nlinarith [sq_nonneg (2 * t - x)]
    have habs_t : |t| ≤ Real.exp (t ^ 2 / 2) :=
      (by nlinarith [sq_abs t, sq_nonneg (|t| - 1)] : |t| ≤ t ^ 2 / 2 + 1).trans
        (Real.add_one_le_exp _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
      abs_of_pos (Real.exp_pos _)]
    calc 2 * |t| * Real.exp (-t ^ 2) ≤ 2 * Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2) := by gcongr
      _ = 2 * Real.exp (-t ^ 2 / 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 2 * Real.exp (1 / 2 - x ^ 2 / 4) := by gcongr
      _ = C := by dsimp only [C]; rw [sub_eq_add_neg, Real.exp_add, mul_assoc, neg_div]
  have hmvt := (convex_uIcc x (x + h)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show x + h - x = h by ring, abs_sub_comm] at hmvt
  have hC_sq : C ^ 2 = M x := by
    dsimp only [C, M]
    have h1 : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h2 : (Real.exp (-x ^ 2 / 4)) ^ 2 = Real.exp (-(2⁻¹) * x ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc (2 * Real.exp (1 / 2) * Real.exp (-x ^ 2 / 4)) ^ 2
        = 4 * (Real.exp (1 / 2)) ^ 2 * (Real.exp (-x ^ 2 / 4)) ^ 2 := by ring
      _ = 4 * Real.exp 1 * Real.exp (-(2⁻¹) * x ^ 2) := by rw [h1, h2]
  calc (g x - g (x + h)) ^ 2 = |g x - g (x + h)| ^ 2 := (sq_abs _).symm
    _ ≤ (C * |h|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmvt 2
    _ = M x * h ^ 2 := by rw [mul_pow, hC_sq, sq_abs]

/-- For `1 < α < 2`, the Gaussian `x ↦ Real.exp (-x ^ 2)` has strictly smaller fractional
Laplacian quadratic form than its Hardy integral (which diverges to `⊤`). -/
theorem gaussian_refutes_volume_hardy_of_gt_one {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    quadDirichletForm (fracLapKernel α) (fun x : ℝ ↦ Real.exp (-x ^ 2)) <
      ∫⁻ x, ENNReal.ofReal
        ((Real.exp (-x ^ 2)) ^ 2 * (kappaDelta α ((1 - α) / 2) * |x| ^ (-α))) := by
  have hα₀ : 0 < α := by linarith
  have : IsHomogKernel α (fracLapKernel α) := isHomogKernel_fracLapKernel hα₀ hα₂
  have hκ_pos : 0 < kappaDelta α ((1 - α) / 2) := kappaDelta_half_pos hα₀ hα₂ hα₁.ne'
  have hRHS : ∫⁻ x, ENNReal.ofReal
      ((Real.exp (-x ^ 2)) ^ 2 * (kappaDelta α ((1 - α) / 2) * |x| ^ (-α))) = ⊤ := by
    have hrew : ∀ x, ENNReal.ofReal
        ((Real.exp (-x ^ 2)) ^ 2 * (kappaDelta α ((1 - α) / 2) * |x| ^ (-α))) =
        ENNReal.ofReal (kappaDelta α ((1 - α) / 2)) *
          ENNReal.ofReal ((Real.exp (-x ^ 2)) ^ 2 * |x| ^ (-α)) := fun x ↦ by
      rw [← ENNReal.ofReal_mul hκ_pos.le]; congr 1; ring
    simp_rw [hrew]
    rw [lintegral_const_mul_ofReal (f := fun x : ℝ ↦ (Real.exp (-x ^ 2)) ^ 2 * |x| ^ (-α)) _
      (((Real.continuous_exp.measurable.comp (measurable_id.pow_const 2).neg).pow_const 2).mul
        (continuous_abs.measurable.pow_const (-α))),
      lintegral_gaussian_sq_mul_abs_rpow_neg_eq_top hα₁.le,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hκ_pos).ne']
  rw [hRHS]; exact gaussian_quadDirichletForm_lt_top (k := fracLapKernel α) hα₀ hα₂

/-- At `α = 1 / 2`, `k = nuAlpha (1 / 2)`, and `β = -1 / 2`, there exist `s > 0` and measurable
`u ∈ L^2(volume)` such that `coeffPlus < 0 < coeffMinus`, both positive and negative parts of
`x ↦ (u x) ^ 2 * hardyWeight (1 / 2) (nuAlpha (1 / 2)) 2 s (-1 / 2) x` have infinite `lintegral`,
and the signed product is not Lebesgue integrable. -/
theorem exists_signed_weight_nonintegrable_in_L2_volume :
    ∃ (s : ℝ) (u : ℝ → ℝ),
      0 < s ∧ Measurable u ∧ MemLp u 2 volume ∧
        coeffPlus (1 / 2) (nuAlpha (1 / 2)) 2 s (-1 / 2) < 0 ∧
        0 < coeffMinus (1 / 2) (nuAlpha (1 / 2)) 2 s (-1 / 2) ∧
        (∫⁻ x, ENNReal.ofReal
          ((u x) ^ 2 * max (hardyWeight (1 / 2) (nuAlpha (1 / 2)) 2 s (-1 / 2) x) 0) = ⊤) ∧
        (∫⁻ x, ENNReal.ofReal
          ((u x) ^ 2 * max (-hardyWeight (1 / 2) (nuAlpha (1 / 2)) 2 s (-1 / 2) x) 0) = ⊤) ∧
        ¬ Integrable (fun x ↦ (u x) ^ 2 * hardyWeight (1 / 2) (nuAlpha (1 / 2)) 2 s (-1 / 2) x)
          volume := by
  let α : ℝ := 1 / 2; let ρ : ℝ := -1 / 4; let k : ℝ → ℝ → ℝ≥0∞ := nuAlpha α
  let A : ℝ := gammaPlus α k ρ + ∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal
  let B : ℝ := ∫ t in Ioi (0 : ℝ), t ^ ρ * (k 1 (-t)).toReal
  have hk_tr : ∀ t ∈ Ioi (0 : ℝ), (k 1 (-t)).toReal = (1 + t) ^ (-α - 1) := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith [mem_Ioi.mp ht]
    rw [show k 1 (-t) = nuAlpha α 1 (-t) from rfl,
      nuAlpha_of_ne α (by linarith [mem_Ioi.mp ht] : (1 : ℝ) ≠ -t),
      sub_neg_eq_add, abs_of_pos h1t, ENNReal.toReal_ofReal (Real.rpow_nonneg h1t.le _)]
  have hI0 : ∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal = 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hk_tr,
      integral_Ioi_one_add_rpow_neg (by norm_num : (0 : ℝ) < α)]; norm_num [α]
  have hgam_nn : 0 ≤ gammaPlus α k ρ := by
    convert gammaPlus_nonneg_of_eq (α := α) (p := 2) one_le_two k using 2; norm_num [α, ρ]
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have hB_pos : 0 < B := by
    have hB_eq : B = ProbabilityTheory.beta (3 / 4) (3 / 4) := by
      rw [show B = ∫ t in Ioi (0 : ℝ), t ^ ρ * (1 + t) ^ (-α - 1) from
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hk_tr t ht],
        integral_Ioi_rpow_mul_one_add_rpow_neg (by norm_num [ρ]) (by norm_num [α, ρ])]
      norm_num [α, ρ]
    exact hB_eq ▸ ProbabilityTheory.beta_pos (by norm_num) (by norm_num)
  let r : ℝ := A / B + B / A + 1
  have hr_pos : 0 < r := by positivity
  let s : ℝ := r ^ 2
  have hs_pos : 0 < s := sq_pos_of_pos hr_pos
  have hcP_neg : coeffPlus α k 2 s (-1 / 2) < 0 := by
    have h := coeffPlus_two_sq α k hr_pos.le ρ
    rw [show 2 * ρ = -1 / 2 by norm_num [ρ]] at h
    rw [h, constPlus_def]
    change A - r * B < 0
    rw [sub_lt_zero]
    exact (div_lt_iff₀ hB_pos).mp (by dsimp only [r]; linarith [div_pos hB_pos hA_pos])
  have hcM_pos : 0 < coeffMinus α k 2 s (-1 / 2) := by
    have h := coeffMinus_two_sq α k hr_pos.le ρ
    rw [show 2 * ρ = -1 / 2 by norm_num [ρ]] at h
    have hrefl : (fun x y ↦ k (-x) (-y)) = k := by ext x y; exact nuAlpha_neg α x y
    rw [h, constMinus_eq_constPlus_reflect, hrefl, constPlus_def]
    change 0 < A - r⁻¹ * B
    rw [sub_pos, inv_mul_eq_div, div_lt_iff₀ hr_pos]
    have h1 : B / A < r := by dsimp only [r]; linarith [div_pos hA_pos hB_pos]
    linarith [(div_lt_iff₀ hA_pos).mp h1]
  let u : ℝ → ℝ := fun x ↦ if |x| ≤ 1 then |x| ^ (-(1 / 3 : ℝ)) else 0
  have hu_meas : Measurable u :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      (continuous_abs.measurable.pow_const _) measurable_const
  have hu_lp : MemLp u 2 volume := by
    rw [memLp_two_iff_integrable_sq hu_meas.aestronglyMeasurable]
    refine ((integrableOn_Icc_abs_rpow_neg (by norm_num : (2 / 3 : ℝ) < 1)).integrable_indicator
      measurableSet_Icc).congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : |x| ≤ 1
    · rw [indicator_of_mem (abs_le.mp hx)]; dsimp only [u]; rw [ite_eq_left hx]
      rcases eq_or_ne x 0 with rfl | _
      · norm_num [Real.zero_rpow]
      · rw [← Real.rpow_natCast (|x| ^ _) 2, ← Real.rpow_mul (abs_nonneg x)]; congr 1; norm_num
    · rw [indicator_of_notMem (fun h ↦ hx (abs_le.mpr h))]; dsimp only [u]
      rw [ite_eq_right hx]; norm_num
  have hpos_top : ∫⁻ x, ENNReal.ofReal
      ((u x) ^ 2 * max (hardyWeight α k 2 s (-1 / 2) x) 0) = ⊤ := by
    have hle : ENNReal.ofReal (coeffMinus α k 2 s (-1 / 2)) *
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(7 / 6 : ℝ))) ≤
        ∫⁻ x, ENNReal.ofReal ((u x) ^ 2 * max (hardyWeight α k 2 s (-1 / 2) x) 0) := by
      have hneg_set : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(7 / 6 : ℝ))) =
          ∫⁻ x in Ioo (-1 : ℝ) 0, ENNReal.ofReal ((-x) ^ (-(7 / 6 : ℝ))) := by
        have hcomp :=
          (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
            (MeasurableEquiv.neg ℝ).measurableEmbedding
            (fun t ↦ ENNReal.ofReal (t ^ (-(7 / 6 : ℝ)))) (Ioo (0 : ℝ) 1)
        have hpre : Neg.neg ⁻¹' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0 := by
          ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
            constructor <;> linarith
        simpa [hpre] using hcomp.symm
      rw [hneg_set, ← lintegral_const_mul_ofReal (f := fun x : ℝ ↦ (-x) ^ (-(7 / 6 : ℝ))) _
        (measurable_id.neg.pow_const _)]
      refine le_trans (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_)
        (setLIntegral_le_lintegral _ _)
      have hnx : 0 < -x := neg_pos.mpr hx.2
      have habs : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le.trans zero_le_one⟩
      rw [← ENNReal.ofReal_mul hcM_pos.le]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hwx := hardyWeight_of_neg α k 2 s (-1 / 2) hx.2
      rw [max_eq_left (hwx ▸ mul_nonneg (Real.rpow_nonneg hnx.le _) hcM_pos.le), hwx]
      dsimp only [u]; rw [ite_eq_left habs, abs_of_neg hx.2, ← Real.rpow_natCast ((-x) ^ _) 2,
        ← Real.rpow_mul hnx.le, mul_comm ((-x) ^ (-α)), ← mul_assoc,
        mul_comm _ (coeffMinus α k 2 s (-1 / 2)), mul_assoc, ← Real.rpow_add hnx]
      congr 2; norm_num [α]
    rw [lintegral_Ioo_rpow_neg_eq_top (by norm_num : (1 : ℝ) ≤ 7 / 6),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcM_pos).ne'] at hle
    exact top_unique hle
  have hneg_top : ∫⁻ x, ENNReal.ofReal
      ((u x) ^ 2 * max (-hardyWeight α k 2 s (-1 / 2) x) 0) = ⊤ := by
    have hmcP_pos : 0 < -coeffPlus α k 2 s (-1 / 2) := neg_pos.mpr hcP_neg
    have hle : ENNReal.ofReal (-coeffPlus α k 2 s (-1 / 2)) *
        ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-(7 / 6 : ℝ))) ≤
        ∫⁻ x, ENNReal.ofReal ((u x) ^ 2 * max (-hardyWeight α k 2 s (-1 / 2) x) 0) := by
      rw [← lintegral_const_mul_ofReal (f := fun x : ℝ ↦ x ^ (-(7 / 6 : ℝ))) _
        (measurable_id.pow_const _)]
      refine le_trans (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_)
        (setLIntegral_le_lintegral _ _)
      have habs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩
      rw [← ENNReal.ofReal_mul hmcP_pos.le]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hwx : -hardyWeight α k 2 s (-1 / 2) x = x ^ (-α) * (-coeffPlus α k 2 s (-1 / 2)) := by
        rw [hardyWeight_of_pos α k 2 s (-1 / 2) hx.1, mul_neg]
      rw [max_eq_left (hwx ▸ mul_nonneg (Real.rpow_nonneg hx.1.le _) hmcP_pos.le), hwx]
      dsimp only [u]; rw [ite_eq_left habs, abs_of_pos hx.1, ← Real.rpow_natCast (x ^ _) 2,
        ← Real.rpow_mul hx.1.le, mul_comm (x ^ (-α)), ← mul_assoc,
        mul_comm _ (-coeffPlus α k 2 s (-1 / 2)), mul_assoc, ← Real.rpow_add hx.1]
      congr 2; norm_num [α]
    rw [lintegral_Ioo_rpow_neg_eq_top (by norm_num : (1 : ℝ) ≤ 7 / 6),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hmcP_pos).ne'] at hle
    exact top_unique hle
  have hnot_int : ¬ Integrable (fun x ↦ (u x) ^ 2 * hardyWeight α k 2 s (-1 / 2) x) volume := by
    intro hint
    have hfin : ∫⁻ x, ENNReal.ofReal
        ((u x) ^ 2 * max (hardyWeight α k 2 s (-1 / 2) x) 0) < ⊤ :=
      lt_of_eq_of_lt (lintegral_congr fun x ↦
        (Real.eNorm_eq_ofReal (mul_nonneg (sq_nonneg _) (le_max_right _ _))).symm)
        (integrable_sq_mul_pos_neg hint).1.2
    rw [hpos_top] at hfin; exact lt_irrefl _ hfin
  exact ⟨s, u, hs_pos, hu_meas, hu_lp, hcP_neg, hcM_pos, hpos_top, hneg_top, hnot_int⟩

/-! ### Intended-domain joint non-vacuity checks -/

private lemma integral_sq_mul_const_rpow_pos {α c : ℝ} (hc : 0 < c) {u : ℝ → ℝ}
    (hu_meas : Measurable u) (hu : MemLp u 2 (weightMeasure α))
    (hsupp : ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ x ∈ Ioo a b, 0 < u x) :
    0 < ∫ x, (u x) ^ 2 * (c * |x| ^ (-α)) := by
  have hint : Integrable (fun x ↦ (u x) ^ 2 * (c * |x| ^ (-α))) volume :=
    ((integrable_abs_rpow_mul_rpow_neg_of_memLp two_pos hu_meas
      (by simpa using hu : MemLp u (ENNReal.ofReal 2) (weightMeasure α))).const_mul c).congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [Real.rpow_two, sq_abs]; ring)
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦
    mul_nonneg (sq_nonneg _) (mul_nonneg hc.le (Real.rpow_nonneg (abs_nonneg _) _))) hint]
  obtain ⟨a, b, ha, hab, hpos⟩ := hsupp
  calc (0 : ℝ≥0∞) < volume (Ioo a b) := by simp [Real.volume_Ioo, sub_pos.mpr hab]
    _ ≤ volume _ := measure_mono fun x hx ↦ mul_ne_zero (pow_ne_zero 2 (hpos x hx).ne')
        (mul_ne_zero hc.ne' (Real.rpow_pos_of_pos (abs_pos.mpr (ha.trans hx.1).ne') (-α)).ne')

/-- Intended-domain joint non-vacuity for the fractional Laplacian at `α = 1 / 2` on the Gaussian
`u(x) = e^{-x^2}`. -/
theorem nonvacuity_fracLap_half :
    let u : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2)
    let w : ℝ → ℝ := fun x ↦ kappaDelta (1 / 2) ((1 - 1 / 2) / 2) * |x| ^ (-(1 / 2 : ℝ))
    IsHomogKernel (1 / 2) (fracLapKernel (1 / 2)) ∧
      IsIrreducibleKernel (1 / 2) (fracLapKernel (1 / 2)) ∧
      0 < kappaDelta (1 / 2) ((1 - 1 / 2) / 2) ∧
      IsCriticalHardyWeight (fracLapKernel (1 / 2)) 2 w ∧
      MemLp u 2 (weightMeasure (1 / 2)) ∧ MemLp u 2 volume ∧
      0 < ∫ x, (u x) ^ 2 * w x ∧
      ((∫ x, (u x) ^ 2 * w x : ℝ) : EReal) ≤ (quadDirichletForm (fracLapKernel (1 / 2)) u : EReal) ∧
      quadDirichletForm (fracLapKernel (1 / 2)) u < ⊤ := by
  have hα₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hα₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hα₂ : (1 / 2 : ℝ) < 2 := by norm_num
  have hhom : IsHomogKernel (1 / 2) (fracLapKernel (1 / 2)) := isHomogKernel_fracLapKernel hα₀ hα₂
  have hmeas : Measurable (fun x : ℝ ↦ Real.exp (-x ^ 2)) :=
    Real.continuous_exp.measurable.comp (measurable_id.pow_const 2).neg
  have hu_w := gaussian_memLp_weightMeasure_of_lt_one hα₀ hα₁
  have hu_v : MemLp (fun x : ℝ ↦ Real.exp (-x ^ 2)) 2 volume := by
    rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
    exact (integrable_exp_neg_mul_sq_local two_pos).congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  have hκ := kappaDelta_half_pos hα₀ hα₂ (by norm_num)
  exact ⟨hhom, isIrreducibleKernel_fracLapKernel hα₀ hα₂, hκ, isCriticalHardyWeight_fracLap hα₀ hα₂,
    hu_w, hu_v, integral_sq_mul_const_rpow_pos hκ hmeas hu_w
      ⟨1, 2, zero_lt_one, one_lt_two, fun _ _ ↦ Real.exp_pos _⟩,
    fracLap_hardy_inequality hα₀ hα₂ hmeas hu_w,
    gaussian_quadDirichletForm_lt_top (k := fracLapKernel (1 / 2)) hα₀ hα₂⟩

/-- Intended-domain joint non-vacuity for the Servadei–Valdinoci form at `α = 1 / 2` on the
Gaussian `u(x) = e^{-x^2}`. -/
theorem nonvacuity_servadeiValdinoci_half :
    let u : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2)
    let w : ℝ → ℝ := fun x ↦ svSymConst (1 / 2) * |x| ^ (-(1 / 2 : ℝ))
    IsHomogKernel (1 / 2) (servadeiValdinociKernel (1 / 2)) ∧
      IsIrreducibleKernel (1 / 2) (servadeiValdinociKernel (1 / 2)) ∧
      0 < svSymConst (1 / 2) ∧
      IsCriticalHardyWeight (servadeiValdinociKernel (1 / 2)) 2 w ∧
      MemLp u 2 (weightMeasure (1 / 2)) ∧ 0 < ∫ x, (u x) ^ 2 * w x ∧
      ((∫ x, (u x) ^ 2 * w x : ℝ) : EReal) ≤ (servadeiValdinociForm (1 / 2) u : EReal) ∧
      servadeiValdinociForm (1 / 2) u < ⊤ := by
  have hα₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hα₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hα₂ : (1 / 2 : ℝ) < 2 := by norm_num
  have hhom := isHomogKernel_servadeiValdinociKernel hα₀ hα₂
  have hmeas : Measurable (fun x : ℝ ↦ Real.exp (-x ^ 2)) :=
    Real.continuous_exp.measurable.comp (measurable_id.pow_const 2).neg
  have hu_w := gaussian_memLp_weightMeasure_of_lt_one hα₀ hα₁
  have hD := svSymConst_pos_of_ne_one hα₀ hα₂ (by norm_num)
  refine ⟨hhom, isIrreducibleKernel_servadeiValdinociKernel hα₀ hα₂, hD,
    isCriticalHardyWeight_servadeiValdinoci_sym hα₀ hα₂, hu_w,
    integral_sq_mul_const_rpow_pos hD hmeas hu_w
      ⟨1, 2, zero_lt_one, one_lt_two, fun _ _ ↦ Real.exp_pos _⟩,
    servadeiValdinoci_hardy_inequality hα₀ hα₂ hmeas hu_w, ?_⟩
  rw [← quadDirichletForm_servadeiValdinociKernel hα₀ hα₂ hmeas]
  exact gaussian_quadDirichletForm_lt_top (k := servadeiValdinociKernel (1 / 2)) hα₀ hα₂

/-- Intended-domain joint non-vacuity in the singular regime `α = 3 / 2 ∈ (1, 2)` for the
Servadei–Valdinoci form on the compactly supported tent
`u(x) = max (1 - |x - 2|) 0 ∈ C_c(ℝ \ {0})`. -/
theorem nonvacuity_servadeiValdinoci_three_halves :
    let u : ℝ → ℝ := fun x ↦ max (1 - |x - 2|) 0
    let w : ℝ → ℝ := fun x ↦ svSymConst (3 / 2) * |x| ^ (-(3 / 2 : ℝ))
    IsCompactlySupportedContinuousOn ({0}ᶜ) u ∧ MemLp u 2 (weightMeasure (3 / 2)) ∧
      0 < svSymConst (3 / 2) ∧
      IsCriticalHardyWeight (servadeiValdinociKernel (3 / 2)) 2 w ∧
      0 < ∫ x, (u x) ^ 2 * w x ∧
      ((∫ x, (u x) ^ 2 * w x : ℝ) : EReal) ≤ (servadeiValdinociForm (3 / 2) u : EReal) ∧
      servadeiValdinociForm (3 / 2) u < ⊤ := by
  have hα₀ : (0 : ℝ) < 3 / 2 := by norm_num
  have hα₂ : (3 / 2 : ℝ) < 2 := by norm_num
  have : IsHomogKernel (3 / 2) (servadeiValdinociKernel (3 / 2)) :=
    isHomogKernel_servadeiValdinociKernel hα₀ hα₂
  let u : ℝ → ℝ := fun x ↦ max (1 - |x - 2|) 0
  have hu_cont : Continuous u :=
    (continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const))).max
      continuous_const
  have hu_supp : Function.support u ⊆ Icc (1 : ℝ) 3 := fun x hx ↦ by
    have hlt : |x - 2| < 1 := by
      by_contra hge; push Not at hge; exact hx (max_eq_right (by linarith))
    have habs := abs_lt.mp hlt; exact ⟨by linarith, by linarith⟩
  have hu_tsupp : tsupport u ⊆ Icc (1 : ℝ) 3 := closure_minimal hu_supp isClosed_Icc
  have hu_cc : IsCompactlySupportedContinuousOn ({0}ᶜ) u :=
    ⟨hu_cont, IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport u) hu_tsupp,
      hu_tsupp.trans fun x hx ↦ by simp only [mem_compl_iff, mem_singleton_iff]; linarith [hx.1]⟩
  have hu_w : MemLp u 2 (weightMeasure (3 / 2)) :=
    memLp_weightMeasure_of_isCompactlySupportedContinuousOn 2 hu_cc
  have hD := svSymConst_pos_of_ne_one hα₀ hα₂ (by norm_num)
  have hsq_int : Integrable (fun x ↦ (u x) ^ 2) volume :=
    ((hu_cont.pow 2).integrableOn_Icc (a := 1) (b := 3)).integrable_of_forall_notMem_eq_zero
      fun x hx ↦ by
        have h0 : u x = 0 := by by_contra hne; exact hx (hu_supp hne)
        simp [h0]
  let M : ℝ → ℝ := (Icc (0 : ℝ) 4).indicator (fun _ ↦ (1 : ℝ))
  have hform_fin : servadeiValdinociForm (3 / 2) u < ⊤ := by
    rw [← quadDirichletForm_servadeiValdinociKernel hα₀ hα₂ hu_cont.measurable]
    refine quadDirichletForm_lt_top_of_bound (k := servadeiValdinociKernel (3 / 2)) (M := M) hα₀ hα₂
      hu_cont.measurable (measurable_const.indicator measurableSet_Icc)
      (fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x) hsq_int
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
      fun x h hh ↦ ?_
    by_cases hx : x ∈ Icc (0 : ℝ) 4
    · rw [show M x = 1 from indicator_of_mem hx _, one_mul]
      have hlip : |u x - u (x + h)| ≤ |h| :=
        calc |u x - u (x + h)|
            ≤ |(1 - |x - 2|) - (1 - |(x + h) - 2|)| := abs_max_zero_sub_le _ _
          _ = abs (|(x + h) - 2| - |x - 2|) := by ring_nf
          _ ≤ |((x + h) - 2) - (x - 2)| := abs_abs_sub_abs_le _ _
          _ = |h| := by ring_nf
      rw [← sq_abs (u x - u (x + h)), ← sq_abs h]
      exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
    · have h0x : u x = 0 := by
        by_contra hne; exact hx ⟨by linarith [(hu_supp hne).1], by linarith [(hu_supp hne).2]⟩
      have h0xh : u (x + h) = 0 := by
        by_contra hne; have hmem := hu_supp hne; have habs := abs_le.mp hh
        exact hx ⟨by linarith [hmem.1, habs.2], by linarith [hmem.2, habs.1]⟩
      rw [h0x, h0xh, sub_self, zero_pow two_ne_zero]
      exact mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x) (sq_nonneg h)
  exact ⟨hu_cc, hu_w, hD, isCriticalHardyWeight_servadeiValdinoci_sym hα₀ hα₂,
    integral_sq_mul_const_rpow_pos hD hu_cont.measurable hu_w ⟨3 / 2, 5 / 2, by norm_num,
      by norm_num, fun x hx ↦ lt_of_lt_of_le (by
        have habs : |x - 2| < 1 / 2 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        linarith) (le_max_left _ _)⟩,
    servadeiValdinoci_hardy_inequality hα₀ hα₂ hu_cont.measurable hu_w, hform_fin⟩

end Papers.arxiv_2608_24389
