module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Kuruc, David Levin, Pep Mulet, Juan
   Ruiz-Álvarez, Dionisio F. Yáñez, "Data-dependent approximation through RBF",
   arXiv:2603.23074, https://arxiv.org/abs/2603.23074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23074.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Data-Dependent Shape Parameters, Asymptotic Localization, and Smoothness Preservation

Formalization of Sections 1 and 2 of Kuruc, Levin, Mulet, Ruiz-Álvarez, and Yáñez
(`arXiv:2603.23074`), analyzing the rounded exponential filter $\psi$, the asymptotic behavior of
the adaptive shape parameter $\tilde{\varepsilon}_i$ and radial kernels in smooth and jump
regions (Proposition 2.1), smooth-node interpolation preservation under nail elimination, and
$C^\nu$ regularity preservation (Proposition 2.2).

## Main declarations

- `smoothnessIndicatorFilter_eq_one_of_lt`, `smoothnessIndicatorFilter_eq_zero_of_gt`,
  `smoothnessIndicatorFilter_mem_zero_one`, `smoothnessIndicatorFilter_zero`: exact threshold and
  binary range properties of $\psi(x) = \mathrm{round}(\exp(-(Cx)^t))$ (Section 2).
- `SmoothnessOrderP1`, `JumpLowerBoundP2`: asymptotic decay order $O(h^m)$ in smooth regions and
  $O(1)$ lower bound near discontinuities (Section 2, Properties P1 and P2).
- `adaptiveShapeParam_smooth_zone`, `adaptive_kernel_smooth_zone`,
  `adaptive_kernel_smooth_zone_lipschitz`, `adaptiveShapeParam_jump_zone`,
  `adaptive_kernel_jump_zone_zero`, `adaptive_kernel_jump_zone_tendsto`,
  `adaptive_kernel_jump_zone_of_support`, `adaptive_kernel_jump_zone`: asymptotic behavior of
  $\tilde{\varepsilon}_i$ and $\phi(r\tilde{\varepsilon}_i)$ in smooth and jump zones
  (Proposition 2.1).
- `tendsto_gaussianProfile_atTop`, `tendsto_imqProfile_atTop`,
  `tendsto_maternC2Profile_atTop`, `tendsto_maternC4Profile_atTop`,
  `tendsto_wendlandC2Profile_atTop`, `tendsto_wendlandC4Profile_atTop`: decay to $0$ as
  $r \to \infty$ for all six Table 1 kernels (Table 1).
- `nailFreeRbfInterpolant_interpolates_smooth_nodes`: preservation of interpolation at smooth
  nodes when localized jump kernels vanish at distinct centers (Section 2).
- `adaptiveRbfInterpolant_contDiff`, `nailFreeRbfInterpolant_contDiff`: $C^\nu$ regularity
  preservation (Proposition 2.2).

## Source correspondence

- `arXiv:2603.23074`: Section 1 (Table 1) and Section 2 (Properties P1–P2, Propositions 2.1 and
  2.2).
-/

namespace Papers.arxiv_2603_23074

open Filter Topology

public section

/-! ### Threshold and Range Properties of the Rounded Exponential Filter -/

/-- When `0 ≤ C * x` and `(C * x) ^ t < Real.log 2`, the rounded exponential filter evaluates to
`1` (Section 2). -/
theorem smoothnessIndicatorFilter_eq_one_of_lt {C t x : ℝ}
    (hCx : 0 ≤ C * x) (hlt : (C * x) ^ t < Real.log 2) :
    smoothnessIndicatorFilter C t x = 1 := by
  rw [smoothnessIndicatorFilter_def, round_eq_iff]
  have hnonneg : 0 ≤ (C * x) ^ t := Real.rpow_nonneg hCx t
  refine ⟨?_, ?_⟩
  · have hhalf : (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    have hlo : Real.exp (-Real.log 2) ≤ Real.exp (-(C * x) ^ t) :=
      Real.exp_le_exp.mpr (neg_le_neg (le_of_lt hlt))
    linarith
  · have hhi : Real.exp (-(C * x) ^ t) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (neg_nonpos.mpr hnonneg)
    rw [Real.exp_zero] at hhi
    linarith

/-- When `Real.log 2 < (C * x) ^ t`, the rounded exponential filter evaluates to `0`
(Section 2). -/
theorem smoothnessIndicatorFilter_eq_zero_of_gt {C t x : ℝ}
    (hgt : Real.log 2 < (C * x) ^ t) :
    smoothnessIndicatorFilter C t x = 0 := by
  rw [smoothnessIndicatorFilter_def, round_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · have hpos : 0 < Real.exp (-(C * x) ^ t) := Real.exp_pos _
    linarith
  · have hhalf : (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    have hhi : Real.exp (-(C * x) ^ t) < Real.exp (-Real.log 2) :=
      Real.exp_lt_exp.mpr (neg_lt_neg hgt)
    linarith

/-- For any `0 ≤ C * x`, the rounded exponential filter takes values in `{0, 1}` (Section 2). -/
theorem smoothnessIndicatorFilter_mem_zero_one {C t x : ℝ} (hCx : 0 ≤ C * x) :
    smoothnessIndicatorFilter C t x = 0 ∨ smoothnessIndicatorFilter C t x = 1 := by
  rcases lt_trichotomy ((C * x) ^ t) (Real.log 2) with hlt | heq | hgt
  · exact Or.inr (smoothnessIndicatorFilter_eq_one_of_lt hCx hlt)
  · right
    rw [smoothnessIndicatorFilter_def, round_eq_iff, heq, Real.exp_neg,
      Real.exp_log (by norm_num)]
    constructor <;> norm_num
  · exact Or.inl (smoothnessIndicatorFilter_eq_zero_of_gt hgt)

/-- Nonnegativity of `smoothnessIndicatorFilter` when `0 ≤ C * x`. -/
theorem smoothnessIndicatorFilter_nonneg {C t x : ℝ} (hCx : 0 ≤ C * x) :
    (0 : ℝ) ≤ (smoothnessIndicatorFilter C t x : ℝ) := by
  rcases smoothnessIndicatorFilter_mem_zero_one (t := t) hCx with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Nonnegativity of the adaptive shape parameter `ε̃` when `0 ≤ ε`, `0 < c`, and `0 ≤ C * I₀`. -/
theorem adaptiveShapeParam_nonneg {ε c C t I₀ : ℝ}
    (hε : 0 ≤ ε) (hc : 0 < c) (hCI : 0 ≤ C * I₀) :
    0 ≤ adaptiveShapeParam ε c C t I₀ := by
  rw [adaptiveShapeParam_def]
  have hψ : (0 : ℝ) ≤ (smoothnessIndicatorFilter C t I₀ : ℝ) :=
    smoothnessIndicatorFilter_nonneg hCI
  exact div_nonneg hε (by linarith)

/-- At a zero smoothness indicator `x = 0` with `0 < t`, the filter evaluates to `1`
(Section 2). -/
theorem smoothnessIndicatorFilter_zero (C : ℝ) {t : ℝ} (ht : 0 < t) :
    smoothnessIndicatorFilter C t 0 = 1 := by
  apply smoothnessIndicatorFilter_eq_one_of_lt
  · simp
  · rw [mul_zero, Real.zero_rpow (ne_of_gt ht)]
    exact Real.log_pos (by norm_num)

/-! ### Smoothness Indicator Properties P1–P2 and Proposition 2.1 -/

/-- Property P1 (Section 2): the smoothness indicator `I(h)` is nonnegative and decays
at order `O(h^m)` for sufficiently small fill distance `h > 0`. -/
def SmoothnessOrderP1 (I : ℝ → ℝ) (m : ℝ) : Prop :=
  ∃ K₁ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → 0 ≤ I h ∧ I h ≤ K₁ * h ^ m

/-- Characterization of `SmoothnessOrderP1`. -/
theorem smoothnessOrderP1_iff (I : ℝ → ℝ) (m : ℝ) :
    SmoothnessOrderP1 I m ↔
      ∃ K₁ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → 0 ≤ I h ∧ I h ≤ K₁ * h ^ m :=
  Iff.rfl

/-- Property P2 (Section 2): the smoothness indicator `I(h)` remains bounded away from
zero (`O(1)`) for sufficiently small fill distance `h > 0` near a discontinuity. -/
def JumpLowerBoundP2 (I : ℝ → ℝ) : Prop :=
  ∃ K₂ h₀ : ℝ, 0 < K₂ ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → K₂ ≤ I h

/-- Characterization of `JumpLowerBoundP2`. -/
theorem jumpLowerBoundP2_iff (I : ℝ → ℝ) :
    JumpLowerBoundP2 I ↔
      ∃ K₂ h₀ : ℝ, 0 < K₂ ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → K₂ ≤ I h :=
  Iff.rfl

/-- Smooth-zone behavior of `ψ` and `ε̃` (Proposition 2.1): under Property P1 with `1 < m` and
`0 < t`, for sufficiently small `h > 0` we have `ψ(I(h)) = 1` and `ε̃ = ε / (c + 1)`. -/
theorem adaptiveShapeParam_smooth_zone {I : ℝ → ℝ} {m t : ℝ}
    (hP1 : SmoothnessOrderP1 I m) (hm : 1 < m) (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      smoothnessIndicatorFilter (1 / h) t (I h) = 1 ∧
      ∀ ε c : ℝ, adaptiveShapeParam ε c (1 / h) t (I h) = ε / (c + 1) := by
  obtain ⟨K₁, h₀, hh₀, hbound⟩ := hP1
  set K : ℝ := max K₁ 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right K₁ 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  set B : ℝ := (Real.log 2) ^ (1 / t) / (2 * K)
  have hB : 0 < B := div_pos (Real.rpow_pos_of_pos hlog2 (1 / t)) (mul_pos (by norm_num) hK)
  refine ⟨min h₀ (B ^ (1 / (m - 1))), lt_min hh₀ (Real.rpow_pos_of_pos hB _), ?_⟩
  intro h hh hlt
  have hh_le : h ≤ h₀ := le_of_lt (lt_of_lt_of_le hlt (min_le_left _ _))
  obtain ⟨hI_nonneg, hI_le⟩ := hbound h hh hh_le
  have hCx : 0 ≤ (1 / h) * I h := mul_nonneg (one_div_nonneg.mpr (le_of_lt hh)) hI_nonneg
  have hpow_le : (1 / h) * I h ≤ K * h ^ (m - 1) := by
    have h1 : I h ≤ K * h ^ m :=
      le_trans hI_le
        (mul_le_mul_of_nonneg_right (le_max_left K₁ 1) (Real.rpow_nonneg (le_of_lt hh) m))
    calc
      (1 / h) * I h ≤ (1 / h) * (K * h ^ m) :=
        mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr (le_of_lt hh))
      _ = K * (h ^ (-1 : ℝ) * h ^ m) := by
        rw [Real.rpow_neg_one]
        ring
      _ = K * h ^ (-1 + m) := by rw [← Real.rpow_add hh]
      _ = K * h ^ (m - 1) := by ring_nf
  have hlt_B : h ^ (m - 1) < B := by
    have hh_lt : h < B ^ (1 / (m - 1)) := lt_of_lt_of_le hlt (min_le_right _ _)
    calc
      h ^ (m - 1) < (B ^ (1 / (m - 1))) ^ (m - 1) :=
        Real.rpow_lt_rpow (le_of_lt hh) hh_lt hm1
      _ = B := by
        rw [one_div]
        exact Real.rpow_inv_rpow (le_of_lt hB) (ne_of_gt hm1)
  have hprod_lt : K * h ^ (m - 1) < (Real.log 2) ^ (1 / t) := by
    calc
      K * h ^ (m - 1) < K * B := mul_lt_mul_of_pos_left hlt_B hK
      _ = (Real.log 2) ^ (1 / t) / 2 := by
        dsimp [B]
        field_simp [ne_of_gt hK]
      _ < (Real.log 2) ^ (1 / t) := half_lt_self (Real.rpow_pos_of_pos hlog2 (1 / t))
  have hfilter : smoothnessIndicatorFilter (1 / h) t (I h) = 1 := by
    apply smoothnessIndicatorFilter_eq_one_of_lt hCx
    calc
      ((1 / h) * I h) ^ t ≤ (K * h ^ (m - 1)) ^ t :=
        Real.rpow_le_rpow hCx hpow_le (le_of_lt ht)
      _ < ((Real.log 2) ^ (1 / t)) ^ t :=
        Real.rpow_lt_rpow (mul_nonneg (le_of_lt hK) (Real.rpow_nonneg (le_of_lt hh) _))
          hprod_lt ht
      _ = Real.log 2 := by
        rw [one_div]
        exact Real.rpow_inv_rpow (le_of_lt hlog2) (ne_of_gt ht)
  refine ⟨hfilter, fun ε c ↦ ?_⟩
  rw [adaptiveShapeParam_def, hfilter]
  norm_num

/-- Smooth-zone convergence `φ(r * ε̃) → φ(r * ε)` as `c → 0+` when `ψ(I₀) = 1`
(Proposition 2.1). -/
theorem adaptive_kernel_smooth_zone_of_filter {φ : ℝ → ℝ} {ε C t I₀ r : ℝ}
    (hfilter : smoothnessIndicatorFilter C t I₀ = 1) (hφ : ContinuousAt φ (r * ε)) :
    Tendsto (fun c ↦ φ (r * adaptiveShapeParam ε c C t I₀)) (𝓝[>] 0) (𝓝 (φ (r * ε))) := by
  have harg : Tendsto (fun c ↦ r * adaptiveShapeParam ε c C t I₀) (𝓝[>] 0) (𝓝 (r * ε)) := by
    have hdiv : Tendsto (fun c : ℝ ↦ ε / (c + 1)) (𝓝[>] 0) (𝓝 (ε / (0 + 1))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      exact tendsto_const_nhds.div (continuous_id.add continuous_const).continuousAt (by norm_num)
    rw [zero_add, div_one] at hdiv
    have hmul : Tendsto (fun c : ℝ ↦ r * (ε / (c + 1))) (𝓝[>] 0) (𝓝 (r * ε)) :=
      hdiv.const_mul r
    refine hmul.congr fun c ↦ ?_
    rw [adaptiveShapeParam_def, hfilter]
    norm_num
  exact hφ.tendsto.comp harg

/-- Smooth-zone convergence `φ(r * ε̃) → φ(r * ε)` as `c → 0+` under Property P1
(Proposition 2.1). -/
theorem adaptive_kernel_smooth_zone {I : ℝ → ℝ} {m t : ℝ}
    (hP1 : SmoothnessOrderP1 I m) (hm : 1 < m) (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      ∀ (φ : ℝ → ℝ) (ε r : ℝ), ContinuousAt φ (r * ε) →
        Tendsto (fun c ↦ φ (r * adaptiveShapeParam ε c (1 / h) t (I h)))
          (𝓝[>] 0) (𝓝 (φ (r * ε))) := by
  obtain ⟨δ, hδ, hzone⟩ := adaptiveShapeParam_smooth_zone hP1 hm ht
  exact ⟨δ, hδ, fun h hh hlt φ ε r hφ ↦
    adaptive_kernel_smooth_zone_of_filter (hzone h hh hlt).1 hφ⟩

/-- Explicit Lipschitz error bound `|φ(r * ε̃) - φ(r * ε)| ≤ K * |r * ε| * c / (c + 1)` in the
smooth zone (Proposition 2.1). -/
theorem adaptive_kernel_smooth_zone_lipschitz {φ : ℝ → ℝ} {K : NNReal}
    (hφ : LipschitzWith K φ) {ε c C t I₀ r : ℝ}
    (hfilter : smoothnessIndicatorFilter C t I₀ = 1) (hc : 0 < c) :
    |φ (r * adaptiveShapeParam ε c C t I₀) - φ (r * ε)| ≤
      (K : ℝ) * (|r * ε| * c / (c + 1)) := by
  rw [← Real.dist_eq]
  refine le_trans (hφ.dist_le_mul _ _) ?_
  gcongr
  rw [Real.dist_eq, adaptiveShapeParam_def, hfilter]
  have hc1 : c + 1 ≠ 0 := by linarith
  have hdiff : r * (ε / (c + (1 : ℤ))) - r * ε = -(r * ε * c / (c + 1)) := by
    push_cast
    field_simp [hc1]
    ring
  rw [hdiff, abs_neg, abs_div, abs_mul, abs_of_pos hc, abs_of_pos (by linarith : 0 < c + 1)]

/-- Jump-zone behavior of `ψ` and `ε̃` (Proposition 2.1): under Property P2 with `0 < t`, for
sufficiently small `h > 0` we have `ψ(I(h)) = 0` and `ε̃ = ε / c`. -/
theorem adaptiveShapeParam_jump_zone {I : ℝ → ℝ} {t : ℝ}
    (hP2 : JumpLowerBoundP2 I) (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      smoothnessIndicatorFilter (1 / h) t (I h) = 0 ∧
      ∀ ε c : ℝ, adaptiveShapeParam ε c (1 / h) t (I h) = ε / c := by
  obtain ⟨K₂, h₀, hK₂, hh₀, hbound⟩ := hP2
  set M : ℝ := max (Real.log 2) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  set B : ℝ := M ^ (1 / t)
  have hB : 0 < B := Real.rpow_pos_of_pos hM (1 / t)
  refine ⟨min h₀ (K₂ / (2 * B)), lt_min hh₀ (div_pos hK₂ (mul_pos (by norm_num) hB)), ?_⟩
  intro h hh hlt
  have hh_le : h ≤ h₀ := le_of_lt (lt_of_lt_of_le hlt (min_le_left _ _))
  have hI_ge : K₂ ≤ I h := hbound h hh hh_le
  have hh_lt : h < K₂ / (2 * B) := lt_of_lt_of_le hlt (min_le_right _ _)
  have hB_lt : B < (1 / h) * I h := by
    have h2Bh : h * (2 * B) < K₂ := (lt_div_iff₀ (mul_pos (by norm_num) hB)).mp hh_lt
    have hBh : B * h < K₂ := by linarith
    calc
      B < K₂ / h := (lt_div_iff₀ hh).mpr hBh
      _ = (1 / h) * K₂ := by ring
      _ ≤ (1 / h) * I h := mul_le_mul_of_nonneg_left hI_ge (one_div_nonneg.mpr (le_of_lt hh))
  have hfilter : smoothnessIndicatorFilter (1 / h) t (I h) = 0 := by
    apply smoothnessIndicatorFilter_eq_zero_of_gt
    calc
      Real.log 2 ≤ M := le_max_left _ 1
      _ = B ^ t := by
        dsimp [B]
        rw [one_div]
        exact (Real.rpow_inv_rpow (le_of_lt hM) (ne_of_gt ht)).symm
      _ < ((1 / h) * I h) ^ t := Real.rpow_lt_rpow (le_of_lt hB) hB_lt ht
  refine ⟨hfilter, fun ε c ↦ ?_⟩
  rw [adaptiveShapeParam_def, hfilter]
  simp

/-- At `r = 0`, evaluating any radial kernel at `0 * ε̃` gives `φ 0 * δ(0)` (Proposition 2.1). -/
theorem adaptive_kernel_jump_zone_zero (φ : ℝ → ℝ) (ε c C t I₀ : ℝ) :
    φ (0 * adaptiveShapeParam ε c C t I₀) = φ 0 * kroneckerDelta 0 := by
  simp

/-- At `0 < r` with `0 < ε` and `ψ(I₀) = 0`, if `φ(u) → 0` as `u → ∞`, then
`φ(r * ε̃) → δ(r)` as `c → 0+` (Proposition 2.1). -/
theorem adaptive_kernel_jump_zone_tendsto {φ : ℝ → ℝ} {ε C t I₀ r : ℝ}
    (hfilter : smoothnessIndicatorFilter C t I₀ = 0)
    (hr : 0 < r) (hε : 0 < ε) (hφ : Tendsto φ atTop (𝓝 0)) :
    Tendsto (fun c ↦ φ (r * adaptiveShapeParam ε c C t I₀))
      (𝓝[>] 0) (𝓝 (kroneckerDelta r)) := by
  rw [kroneckerDelta_of_ne_zero (ne_of_gt hr)]
  have harg : Tendsto (fun c ↦ r * adaptiveShapeParam ε c C t I₀) (𝓝[>] 0) atTop := by
    have hmul : Tendsto (fun c : ℝ ↦ (r * ε) * c⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (mul_pos hr hε)
    refine hmul.congr fun c ↦ ?_
    rw [adaptiveShapeParam_def, hfilter]
    simp [div_eq_mul_inv, mul_assoc]
  exact hφ.comp harg

/-- For compactly supported kernels vanishing on `[1, ∞)`, when `ψ(I₀) = 0` and `0 < c ≤ ε * r`,
we have exact equality `φ(r * ε̃) = δ(r)` (Proposition 2.1). -/
theorem adaptive_kernel_jump_zone_of_support {φ : ℝ → ℝ} {ε c C t I₀ r : ℝ}
    (hfilter : smoothnessIndicatorFilter C t I₀ = 0)
    (hφ : ∀ u : ℝ, 1 ≤ u → φ u = 0) (hc : 0 < c) (hcr : c ≤ ε * r) :
    φ (r * adaptiveShapeParam ε c C t I₀) = kroneckerDelta r := by
  have her : 0 < ε * r := lt_of_lt_of_le hc hcr
  have hr : r ≠ 0 := by
    intro hr0
    simp [hr0] at her
  rw [kroneckerDelta_of_ne_zero hr, adaptiveShapeParam_def, hfilter]
  simp only [Int.cast_zero, add_zero]
  apply hφ
  have h1 : 1 ≤ (ε * r) / c := (one_le_div hc).mpr hcr
  calc
    1 ≤ (ε * r) / c := h1
    _ = r * (ε / c) := by ring

/-- Combined jump-zone localization theorem under Property P2 (Proposition 2.1). -/
theorem adaptive_kernel_jump_zone {I : ℝ → ℝ} {t : ℝ}
    (hP2 : JumpLowerBoundP2 I) (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      ∀ (φ : ℝ → ℝ) (ε r : ℝ), 0 < r → 0 < ε → Tendsto φ atTop (𝓝 0) →
        Tendsto (fun c ↦ φ (r * adaptiveShapeParam ε c (1 / h) t (I h)))
          (𝓝[>] 0) (𝓝 (kroneckerDelta r)) := by
  obtain ⟨δ, hδ, hzone⟩ := adaptiveShapeParam_jump_zone hP2 ht
  exact ⟨δ, hδ, fun h hh hlt φ ε r hr hε hφ ↦
    adaptive_kernel_jump_zone_tendsto (hzone h hh hlt).1 hr hε hφ⟩

/-! ### Asymptotic Decay of the Six Table 1 RBF Profiles -/

/-- The Gaussian profile `φ_G(r) = exp(-r^2)` tends to `0` as `r → ∞` (Table 1). -/
theorem tendsto_gaussianProfile_atTop : Tendsto gaussianProfile atTop (𝓝 0) := by
  have hsq : Tendsto (fun r : ℝ ↦ r ^ (2 : ℕ)) atTop atTop :=
    tendsto_pow_atTop (by norm_num)
  have hneg : Tendsto (fun r : ℝ ↦ -r ^ (2 : ℕ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hsq
  refine (Real.tendsto_exp_atBot.comp hneg).congr fun r ↦ ?_
  exact (gaussianProfile_def r).symm

/-- The inverse multiquadric profile `φ_IMQ(r) = (1 + r^2)^(-1/2)` tends to `0` as `r → ∞`
(Table 1). -/
theorem tendsto_imqProfile_atTop : Tendsto imqProfile atTop (𝓝 0) := by
  have hsq : Tendsto (fun r : ℝ ↦ r ^ (2 : ℕ)) atTop atTop :=
    tendsto_pow_atTop (by norm_num)
  have h1 : Tendsto (fun r : ℝ ↦ 1 + r ^ (2 : ℕ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 hsq
  refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h1).congr fun r ↦ ?_
  exact (imqProfile_def r).symm

/-- The Matérn `C^2` profile `φ_M2(r) = exp(-r) * (1 + r)` tends to `0` as `r → ∞` (Table 1). -/
theorem tendsto_maternC2Profile_atTop : Tendsto maternC2Profile atTop (𝓝 0) := by
  have h0 : Tendsto (fun r : ℝ ↦ Real.exp (-r)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h1 : Tendsto (fun r : ℝ ↦ r ^ (1 : ℕ) * Real.exp (-r)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hsum : Tendsto (fun r : ℝ ↦ Real.exp (-r) + r ^ (1 : ℕ) * Real.exp (-r))
      atTop (𝓝 (0 + 0)) := h0.add h1
  rw [zero_add] at hsum
  refine hsum.congr fun r ↦ ?_
  rw [maternC2Profile_def]
  ring

/-- The Matérn `C^4` profile `φ_M4(r) = exp(-r) * (3 + 3r + r^2)` tends to `0` as `r → ∞`
(Table 1). -/
theorem tendsto_maternC4Profile_atTop : Tendsto maternC4Profile atTop (𝓝 0) := by
  have h0 : Tendsto (fun r : ℝ ↦ 3 * Real.exp (-r)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (3 : ℝ)
  have h1 : Tendsto (fun r : ℝ ↦ 3 * (r ^ (1 : ℕ) * Real.exp (-r))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (3 : ℝ)
  have h2 : Tendsto (fun r : ℝ ↦ r ^ (2 : ℕ) * Real.exp (-r)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have hsum : Tendsto
      (fun r : ℝ ↦ 3 * Real.exp (-r) + 3 * (r ^ (1 : ℕ) * Real.exp (-r)) +
        r ^ (2 : ℕ) * Real.exp (-r))
      atTop (𝓝 (0 + 0 + 0)) := (h0.add h1).add h2
  simp only [add_zero] at hsum
  refine hsum.congr fun r ↦ ?_
  rw [maternC4Profile_def]
  ring

/-- The Wendland `C^2` profile `φ_W2(r)` tends to `0` as `r → ∞` (Table 1). -/
theorem tendsto_wendlandC2Profile_atTop : Tendsto wendlandC2Profile atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact (wendlandC2Profile_of_one_le hr).symm

/-- The Wendland `C^4` profile `φ_W4(r)` tends to `0` as `r → ∞` (Table 1). -/
theorem tendsto_wendlandC4Profile_atTop : Tendsto wendlandC4Profile atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact (wendlandC4Profile_of_one_le hr).symm

/-! ### Smooth-Node Interpolation Preservation under Nail Elimination -/

/-- Nail-eliminated RBF interpolation `s̃_{f,X}` preserves the interpolation values `y_k` at all
smooth nodes (`ψ(I_k) = 1`) whenever `lam` solves the adaptive interpolation system and kernels
centered at nonsmooth nodes (`ψ(I_j) = 0`) vanish at distinct nodes `k ≠ j` (Section 2). -/
theorem nailFreeRbfInterpolant_interpolates_smooth_nodes
    {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (φ : ℝ → ℝ) (ε c C t : ℝ) (I : ι → ℝ) (x : ι → E) (lam y : ι → ℝ)
    (hfilter : ∀ i : ι,
      smoothnessIndicatorFilter C t (I i) = 0 ∨ smoothnessIndicatorFilter C t (I i) = 1)
    (hsolve : ∀ k : ι, adaptiveRbfInterpolant φ ε c C t I x lam (x k) = y k)
    (hvanish : ∀ j k : ι, smoothnessIndicatorFilter C t (I j) = 0 → k ≠ j →
      φ (adaptiveShapeParam ε c C t (I j) * ‖x k - x j‖) = 0)
    {k : ι} (hk : smoothnessIndicatorFilter C t (I k) = 1) :
    nailFreeRbfInterpolant φ ε c C t I x lam (x k) = y k := by
  rw [← hsolve k, nailFreeRbfInterpolant_def, adaptiveRbfInterpolant_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hfilter j with hj0 | hj1
  · have hkj : k ≠ j := by
      intro hEq
      subst hEq
      rw [hj0] at hk
      norm_num at hk
    rw [hj0, hvanish j k hj0 hkj]
    simp
  · rw [hj1]
    simp

/-- Specialization of `nailFreeRbfInterpolant_interpolates_smooth_nodes` to compactly supported
kernels vanishing on `[1, ∞)` (Section 2). -/
theorem nailFreeRbfInterpolant_interpolates_smooth_nodes_of_support
    {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (φ : ℝ → ℝ) (ε c C t : ℝ) (I : ι → ℝ) (x : ι → E) (lam y : ι → ℝ)
    (hCI : ∀ i : ι, 0 ≤ C * I i)
    (hφ : ∀ u : ℝ, 1 ≤ u → φ u = 0)
    (hc : 0 < c)
    (hsolve : ∀ k : ι, adaptiveRbfInterpolant φ ε c C t I x lam (x k) = y k)
    (hsep : ∀ j k : ι, smoothnessIndicatorFilter C t (I j) = 0 → k ≠ j →
      c ≤ ε * ‖x k - x j‖)
    {k : ι} (hk : smoothnessIndicatorFilter C t (I k) = 1) :
    nailFreeRbfInterpolant φ ε c C t I x lam (x k) = y k := by
  refine nailFreeRbfInterpolant_interpolates_smooth_nodes φ ε c C t I x lam y
    (fun i ↦ smoothnessIndicatorFilter_mem_zero_one (hCI i)) hsolve ?_ hk
  intro j k hj0 hkj
  have h1 := adaptive_kernel_jump_zone_of_support hj0 hφ hc (hsep j k hj0 hkj)
  have hne : ‖x k - x j‖ ≠ 0 := by
    have her : 0 < ε * ‖x k - x j‖ := lt_of_lt_of_le hc (hsep j k hj0 hkj)
    intro h0
    simp [h0] at her
  rw [kroneckerDelta_of_ne_zero hne, mul_comm] at h1
  exact h1

/-! ### Regularity Preservation (Proposition 2.2) -/

private theorem contDiff_radial_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {ν : WithTop ℕ∞} (hφ : ContDiff ℝ ν (fun z : E ↦ φ ‖z‖))
    {a : ℝ} (ha : 0 ≤ a) (x₀ : E) :
    ContDiff ℝ ν (fun z : E ↦ φ (a * ‖z - x₀‖)) := by
  have hlin : ContDiff ℝ ν (fun z : E ↦ a • (z - x₀)) :=
    (contDiff_id.sub contDiff_const).const_smul a
  have hcomp : ContDiff ℝ ν (fun z : E ↦ φ ‖a • (z - x₀)‖) := hφ.comp hlin
  have heq : (fun z : E ↦ φ (a * ‖z - x₀‖)) = (fun z : E ↦ φ ‖a • (z - x₀)‖) := by
    ext z
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  rw [heq]
  exact hcomp

/-- The data-dependent RBF interpolant `s̃` preserves `C^ν` regularity when `z ↦ φ ‖z‖` is `C^ν`
and the adaptive shape parameters are nonnegative (Section 2, Proposition 2.2). -/
theorem adaptiveRbfInterpolant_contDiff
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {ν : WithTop ℕ∞} (hφ : ContDiff ℝ ν (fun z : E ↦ φ ‖z‖))
    (ε c C t : ℝ) (I : ι → ℝ) (x : ι → E) (lam : ι → ℝ)
    (ha : ∀ i : ι, 0 ≤ adaptiveShapeParam ε c C t (I i)) :
    ContDiff ℝ ν (adaptiveRbfInterpolant φ ε c C t I x lam) := by
  have heq : adaptiveRbfInterpolant φ ε c C t I x lam =
      fun z : E ↦ ∑ i : ι, lam i • φ (adaptiveShapeParam ε c C t (I i) * ‖z - x i‖) := by
    ext z
    exact adaptiveRbfInterpolant_def φ ε c C t I x lam z
  rw [heq]
  exact ContDiff.sum fun i _ ↦ (contDiff_radial_shift hφ (ha i) (x i)).const_smul (lam i)

/-- The nail-eliminated data-dependent RBF interpolant `s̃_{f,X}` preserves `C^ν` regularity when
`z ↦ φ ‖z‖` is `C^ν` and the adaptive shape parameters are nonnegative (Proposition 2.2). -/
theorem nailFreeRbfInterpolant_contDiff
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {ν : WithTop ℕ∞} (hφ : ContDiff ℝ ν (fun z : E ↦ φ ‖z‖))
    (ε c C t : ℝ) (I : ι → ℝ) (x : ι → E) (lam : ι → ℝ)
    (ha : ∀ i : ι, 0 ≤ adaptiveShapeParam ε c C t (I i)) :
    ContDiff ℝ ν (nailFreeRbfInterpolant φ ε c C t I x lam) := by
  have heq : nailFreeRbfInterpolant φ ε c C t I x lam =
      fun z : E ↦ ∑ i : ι,
        (lam i * (smoothnessIndicatorFilter C t (I i) : ℝ)) •
          φ (adaptiveShapeParam ε c C t (I i) * ‖z - x i‖) := by
    ext z
    exact nailFreeRbfInterpolant_def φ ε c C t I x lam z
  rw [heq]
  exact ContDiff.sum fun i _ ↦
    (contDiff_radial_shift hφ (ha i) (x i)).const_smul
      (lam i * (smoothnessIndicatorFilter C t (I i) : ℝ))

end

end Papers.arxiv_2603_23074
