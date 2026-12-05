module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christina Giannitsi and José Madrid,
   "Exponential decay of threshold correlations for symmetric periodic functions",
   arXiv:2610.38135 (v1), https://arxiv.org/abs/2610.38135. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.MeasureTheory.Group.AddCircle
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Antipodal Waves, Threshold Correlation Sets, and Isolating Frequency Families

This module formalizes the foundational definitions, wave characterizations, motivating examples,
and symmetry properties from Sections 1.1--1.2 and Section 4 of Christina Giannitsi and José
Madrid, *"Exponential decay of threshold correlations for symmetric periodic functions"*
(`arXiv:2610.38135v1`):

1. **Unit-torus triangle wave**: `Papers.arxiv_2610_38135.triangleWave` on `UnitAddCircle`
   (`ℝ / ℤ`) and its real pullback `Papers.arxiv_2610_38135.triangleWaveReal`
   (`τ(t) = 1 - 4 ‖t‖_𝕋`), together with periodicity, evenness, half-period antiperiodicity,
   continuity, and bijectivity from `[0, 1 / 2]` onto `[-1, 1]`.
2. **Antipodal waves and intrinsic characterization**: `Papers.arxiv_2610_38135.IsAntipodalScale`
   and `Papers.arxiv_2610_38135.IsAntipodalWave` (`f = φ ∘ τ`), the six-property intrinsic
   characterization `Papers.arxiv_2610_38135.isAntipodalWave_iff` (and
   `Papers.arxiv_2610_38135.isAntipodalWave_iff'`), uniqueness of the scale representation on
   `[-1, 1]` (`Papers.arxiv_2610_38135.eq_scale_of_isAntipodalWave`,
   `Papers.arxiv_2610_38135.scale_eqOn_Icc`), and canonical torus descent
   `Papers.arxiv_2610_38135.torusEval`.
3. **Threshold radius and correlation quantities**: existence and uniqueness of the threshold
   radius `ρ_α ∈ (0, 1 / 4]` (`Papers.arxiv_2610_38135.thresholdRadius`), toroidal norm-arc
   characterizations (`Papers.arxiv_2610_38135.lt_torusEval_iff_norm_lt`,
   `Papers.arxiv_2610_38135.torusEval_lt_neg_iff_norm_sub_half_lt`), reciprocal-integer threshold
   equivalence (`Papers.arxiv_2610_38135.exists_thresholdRadius_inv_eq_natCast_iff`), and the
   positive/negative/combined threshold sets and extremal probabilities
   (`Papers.arxiv_2610_38135.posThresholdSet`, `Papers.arxiv_2610_38135.negThresholdSet`,
   `Papers.arxiv_2610_38135.thresholdSet`, `Papers.arxiv_2610_38135.thresholdProb`,
   `Papers.arxiv_2610_38135.minThresholdProb`).
4. **Canonical wave examples**: triangle, cosine, cubic smoothstep, and hyperbolic-tangent
   antipodal waves together with their explicit threshold-radius formulas.
5. **Isolating sets and odd-frequency symmetry**: `α`-isolating finite sets of positive integers
   (`Papers.arxiv_2610_38135.IsIsolating`, `Papers.arxiv_2610_38135.thresholdProb_of_isIsolating`)
   and half-turn interchange of positive and negative threshold sets for odd-frequency families
   (`Papers.arxiv_2610_38135.negThresholdSet_eq_vadd_half_of_forall_odd`,
   `Papers.arxiv_2610_38135.volume_posThresholdSet_eq_negThresholdSet_of_forall_odd`).

## Main declarations

* `Papers.arxiv_2610_38135.triangleWave`, `Papers.arxiv_2610_38135.triangleWaveReal`,
  `Papers.arxiv_2610_38135.bijOn_triangleWaveReal_Icc`
* `Papers.arxiv_2610_38135.IsAntipodalScale`, `Papers.arxiv_2610_38135.IsAntipodalWave`,
  `Papers.arxiv_2610_38135.isAntipodalWave_iff`, `Papers.arxiv_2610_38135.torusEval`
* `Papers.arxiv_2610_38135.thresholdRadius`, `Papers.arxiv_2610_38135.lt_torusEval_iff_norm_lt`,
  `Papers.arxiv_2610_38135.torusEval_lt_neg_iff_norm_sub_half_lt`
* `Papers.arxiv_2610_38135.posThresholdSet`, `Papers.arxiv_2610_38135.negThresholdSet`,
  `Papers.arxiv_2610_38135.thresholdSet`, `Papers.arxiv_2610_38135.thresholdProb`,
  `Papers.arxiv_2610_38135.freqSets`, `Papers.arxiv_2610_38135.minThresholdProb`
* `Papers.arxiv_2610_38135.cosineScale`, `Papers.arxiv_2610_38135.cosineWave`,
  `Papers.arxiv_2610_38135.cubicSmoothstepScale`, `Papers.arxiv_2610_38135.cubicSmoothstepWave`,
  `Papers.arxiv_2610_38135.tanhScale`, `Papers.arxiv_2610_38135.tanhWave`
* `Papers.arxiv_2610_38135.IsIsolating`, `Papers.arxiv_2610_38135.thresholdProb_of_isIsolating`,
  `Papers.arxiv_2610_38135.negThresholdSet_eq_vadd_half_of_forall_odd`,
  `Papers.arxiv_2610_38135.volume_posThresholdSet_eq_negThresholdSet_of_forall_odd`

## Source correspondence

* Section 1.1, triangle wave `τ` and `\label{def:antipodal-wave}`:
  `Papers.arxiv_2610_38135.triangleWave`, `Papers.arxiv_2610_38135.triangleWaveReal`,
  `Papers.arxiv_2610_38135.IsAntipodalScale`, `Papers.arxiv_2610_38135.IsAntipodalWave`.
* Section 1.1--1.2, threshold radius `ρ_α`, sets `S_α^+(A)`, `S_α^-(A)`, `S_α(A)`, and quantities
  `P_α(A)`, `F_α(n)`: `Papers.arxiv_2610_38135.thresholdRadius`,
  `Papers.arxiv_2610_38135.posThresholdSet`, `Papers.arxiv_2610_38135.negThresholdSet`,
  `Papers.arxiv_2610_38135.thresholdSet`, `Papers.arxiv_2610_38135.thresholdProb`,
  `Papers.arxiv_2610_38135.minThresholdProb`.
* Section 1.1, `\label{prop:wave-characterization}`:
  `Papers.arxiv_2610_38135.isAntipodalWave_iff`, `Papers.arxiv_2610_38135.isAntipodalWave_iff'`,
  `Papers.arxiv_2610_38135.eq_scale_of_isAntipodalWave`, `Papers.arxiv_2610_38135.scale_eqOn_Icc`,
  `Papers.arxiv_2610_38135.IsAntipodalWave.exists_scale_unique_on_Icc`.
* Section 1.1, `\label{tab:antipodal-wave-examples}`:
  `Papers.arxiv_2610_38135.isAntipodalWave_triangleWaveReal`,
  `Papers.arxiv_2610_38135.thresholdRadius_triangleWaveReal`,
  `Papers.arxiv_2610_38135.isAntipodalWave_cosineWave`,
  `Papers.arxiv_2610_38135.thresholdRadius_cosineWave`,
  `Papers.arxiv_2610_38135.thresholdRadius_cosineWave_cos_div`,
  `Papers.arxiv_2610_38135.isAntipodalWave_cubicSmoothstepWave`,
  `Papers.arxiv_2610_38135.thresholdRadius_cubicSmoothstepWave`,
  `Papers.arxiv_2610_38135.isAntipodalWave_tanhWave`,
  `Papers.arxiv_2610_38135.thresholdRadius_tanhWave`.
* Section 4, Definition 4.1 (`α`-isolating sets) and Remark 4.3 (odd-frequency symmetry):
  `Papers.arxiv_2610_38135.IsIsolating`, `Papers.arxiv_2610_38135.thresholdProb_of_isIsolating`,
  `Papers.arxiv_2610_38135.apply_mul_add_half_of_odd`,
  `Papers.arxiv_2610_38135.torusEval_nsmul_add_half_of_odd`,
  `Papers.arxiv_2610_38135.negThresholdSet_eq_vadd_half_of_forall_odd`,
  `Papers.arxiv_2610_38135.volume_posThresholdSet_eq_negThresholdSet_of_forall_odd`.
-/

public noncomputable section

open MeasureTheory Set
open scoped Pointwise Topology ENNReal

namespace Papers.arxiv_2610_38135

/-! ### Private arithmetic and torus norm helpers -/

private lemma norm_le_half_unitAddCircle (x : UnitAddCircle) : ‖x‖ ≤ 1 / 2 := by
  simpa using AddCircle.norm_le_half_period (p := (1 : ℝ)) one_ne_zero (x := x)

private lemma norm_coe_eq_abs_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ‖(t : UnitAddCircle)‖ = |t| :=
  (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using ht)

private lemma neg_half_unitAddCircle :
    -((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
  rw [neg_eq_iff_add_eq_zero, ← AddCircle.coe_add]
  norm_num [AddCircle.coe_period]

private lemma sub_half_eq_add_half_unitAddCircle (x : UnitAddCircle) :
    x - ((1 / 2 : ℝ) : UnitAddCircle) = x + ((1 / 2 : ℝ) : UnitAddCircle) := by
  rw [sub_eq_add_neg, neg_half_unitAddCircle]

private lemma norm_add_half_unitAddCircle (x : UnitAddCircle) :
    ‖x + ((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 - ‖x‖ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  set u : ℝ := t - round t
  have hu_abs : |u| ≤ 1 / 2 := by simpa [u] using abs_sub_round t
  have hcoe : (u : UnitAddCircle) = (t : UnitAddCircle) := by simp [u]
  rw [← hcoe, norm_coe_eq_abs_of_abs_le_half hu_abs]
  rcases le_or_gt u 0 with hu0 | hu0
  · have hsum_abs : |u + 1 / 2| ≤ 1 / 2 := by
      rw [abs_le] at hu_abs ⊢
      constructor <;> linarith
    rw [← AddCircle.coe_add, norm_coe_eq_abs_of_abs_le_half hsum_abs,
      abs_of_nonpos hu0, abs_of_nonneg (by linarith [(abs_le.mp hu_abs).1])]
    ring
  · have hdiff_abs : |u - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le] at hu_abs ⊢
      constructor <;> linarith
    have hshift : (u : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle) =
        ((u - 1 / 2 : ℝ) : UnitAddCircle) := by
      rw [← sub_half_eq_add_half_unitAddCircle, ← AddCircle.coe_sub]
    rw [hshift, norm_coe_eq_abs_of_abs_le_half hdiff_abs, abs_of_pos hu0,
      abs_of_nonpos (by linarith [(abs_le.mp hu_abs).2])]
    ring

private lemma nsmul_half_of_odd {a : ℕ} (ha : Odd a) :
    a • ((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
  obtain ⟨k, rfl⟩ := ha
  have htwo : 2 • ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    norm_num [AddCircle.coe_period]
  rw [add_nsmul, mul_comm 2 k, mul_nsmul', htwo, smul_zero, zero_add, one_nsmul]

private lemma volume_real_ball_unitAddCircle {x : UnitAddCircle} {r : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 2) :
    volume.real (Metric.ball x r) = 2 * r := by
  rw [measureReal_def, ← measure_congr AddCircle.closedBall_ae_eq_ball,
    AddCircle.volume_closedBall, min_eq_right (by linarith),
    ENNReal.toReal_ofReal (by positivity)]

private lemma strictMono_tanh : StrictMono Real.tanh := by
  intro x y hxy
  exact (Real.artanh_lt_artanh_iff
    ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩
    ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩).mp
      (by rwa [Real.artanh_tanh, Real.artanh_tanh])

private lemma continuous_tanh : Continuous Real.tanh := by
  have h : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

/-! ### Section 1.1: The triangle wave on `𝕋 = ℝ / ℤ` and `ℝ` -/

/-- The triangle wave `τ(x) = 1 - 4 ‖x‖` on the unit additive circle `𝕋 = ℝ / ℤ`. -/
def triangleWave (x : UnitAddCircle) : ℝ := 1 - 4 * ‖x‖

/-- Definitional unfolding of `triangleWave`. -/
theorem triangleWave_def (x : UnitAddCircle) : triangleWave x = 1 - 4 * ‖x‖ := by rfl

/-- Real pullback `τ(t) = 1 - 4 ‖t‖_𝕋` of the unit-period triangle wave. -/
def triangleWaveReal (t : ℝ) : ℝ := triangleWave (t : UnitAddCircle)

/-- Definitional unfolding of `triangleWaveReal`. -/
theorem triangleWaveReal_def (t : ℝ) : triangleWaveReal t = triangleWave (t : UnitAddCircle) := by
  rfl

/-- Explicit toroidal-norm formula for `triangleWaveReal`. -/
theorem triangleWaveReal_eq (t : ℝ) : triangleWaveReal t = 1 - 4 * ‖(t : UnitAddCircle)‖ := by rfl

@[simp, grind =]
theorem triangleWave_zero : triangleWave 0 = 1 := by
  simp [triangleWave]

@[simp, grind =]
theorem triangleWaveReal_zero : triangleWaveReal 0 = 1 := by
  simp [triangleWaveReal]

@[simp, grind =]
theorem triangleWaveReal_one : triangleWaveReal 1 = 1 := by
  rw [triangleWaveReal_def, AddCircle.coe_period, triangleWave_zero]

@[simp, grind =]
theorem triangleWave_neg (x : UnitAddCircle) : triangleWave (-x) = triangleWave x := by
  simp [triangleWave]

@[simp, grind =]
theorem triangleWaveReal_neg (t : ℝ) : triangleWaveReal (-t) = triangleWaveReal t := by
  rw [triangleWaveReal_def, AddCircle.coe_neg, triangleWave_neg, triangleWaveReal_def]

/-- Half-turn antiperiodicity `τ(x + 1 / 2) = -τ(x)` on `UnitAddCircle`. -/
@[grind =]
theorem triangleWave_add_half (x : UnitAddCircle) :
    triangleWave (x + ((1 / 2 : ℝ) : UnitAddCircle)) = -triangleWave x := by
  rw [triangleWave_def, triangleWave_def, norm_add_half_unitAddCircle]
  ring

@[simp]
theorem triangleWave_add_inv_two (x : UnitAddCircle) :
    triangleWave (x + ((2⁻¹ : ℝ) : UnitAddCircle)) = -triangleWave x := by
  simpa [one_div] using triangleWave_add_half x

/-- Half-turn subtraction antiperiodicity `τ(x - 1 / 2) = -τ(x)` on `UnitAddCircle`. -/
@[grind =]
theorem triangleWave_sub_half (x : UnitAddCircle) :
    triangleWave (x - ((1 / 2 : ℝ) : UnitAddCircle)) = -triangleWave x := by
  rw [sub_half_eq_add_half_unitAddCircle, triangleWave_add_half]

@[simp]
theorem triangleWave_sub_inv_two (x : UnitAddCircle) :
    triangleWave (x - ((2⁻¹ : ℝ) : UnitAddCircle)) = -triangleWave x := by
  simpa [one_div] using triangleWave_sub_half x

/-- Half-period antiperiodicity `τ(t + 1 / 2) = -τ(t)` on `ℝ`. -/
@[grind =]
theorem triangleWaveReal_add_half (t : ℝ) :
    triangleWaveReal (t + 1 / 2) = -triangleWaveReal t := by
  rw [triangleWaveReal_def, AddCircle.coe_add, triangleWave_add_half, triangleWaveReal_def]

@[simp]
theorem triangleWaveReal_add_inv_two (t : ℝ) :
    triangleWaveReal (t + 2⁻¹) = -triangleWaveReal t := by
  simpa [one_div] using triangleWaveReal_add_half t

/-- `triangleWaveReal` is `1`-periodic on `ℝ`. -/
theorem triangleWaveReal_periodic : Function.Periodic triangleWaveReal 1 := fun t ↦ by
  rw [triangleWaveReal_def, AddCircle.coe_add_period, triangleWaveReal_def]

/-- `triangleWaveReal` is an even function on `ℝ`. -/
theorem triangleWaveReal_even : Function.Even triangleWaveReal :=
  triangleWaveReal_neg

/-- `triangleWave` is continuous on `UnitAddCircle`. -/
@[continuity, fun_prop]
theorem continuous_triangleWave : Continuous triangleWave :=
  continuous_const.sub (continuous_const.mul continuous_norm)

/-- `triangleWaveReal` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_triangleWaveReal : Continuous triangleWaveReal :=
  continuous_triangleWave.comp (AddCircle.continuous_mk' 1)

/-- `triangleWave` takes values in `[-1, 1]`. -/
theorem triangleWave_mem_Icc (x : UnitAddCircle) : triangleWave x ∈ Icc (-1 : ℝ) 1 := by
  rw [triangleWave_def, mem_Icc]
  have h0 : 0 ≤ ‖x‖ := norm_nonneg x
  have h1 : ‖x‖ ≤ 1 / 2 := norm_le_half_unitAddCircle x
  constructor <;> linarith

/-- `triangleWaveReal` takes values in `[-1, 1]`. -/
theorem triangleWaveReal_mem_Icc (t : ℝ) : triangleWaveReal t ∈ Icc (-1 : ℝ) 1 :=
  triangleWave_mem_Icc (t : UnitAddCircle)

/-- On `[0, 1 / 2]`, `triangleWaveReal t` agrees with the affine function `1 - 4 * t`. -/
theorem triangleWaveReal_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    triangleWaveReal t = 1 - 4 * t := by
  rw [triangleWaveReal_eq, norm_coe_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩),
    abs_of_nonneg ht.1]

/-- At `t = 1 / 2`, the triangle wave evaluates to `-1`. -/
@[grind =]
theorem triangleWaveReal_half : triangleWaveReal (1 / 2) = -1 := by
  rw [triangleWaveReal_of_mem_Icc ⟨by norm_num, le_rfl⟩]
  ring

@[simp]
theorem triangleWaveReal_inv_two : triangleWaveReal 2⁻¹ = -1 := by
  simpa [one_div] using triangleWaveReal_half

/-- At `t = 1 / 4`, the triangle wave vanishes. -/
@[grind =]
theorem triangleWaveReal_quarter : triangleWaveReal (1 / 4) = 0 := by
  rw [triangleWaveReal_of_mem_Icc ⟨by norm_num, by norm_num⟩]
  ring

@[simp]
theorem triangleWaveReal_inv_four : triangleWaveReal 4⁻¹ = 0 := by
  simpa [one_div] using triangleWaveReal_quarter

/-- Right-inverse formula `τ((1 - s) / 4) = s` for every `s ∈ [-1, 1]`. -/
theorem triangleWaveReal_one_sub_div_four {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    triangleWaveReal ((1 - s) / 4) = s := by
  rw [triangleWaveReal_of_mem_Icc ⟨by linarith [hs.2], by linarith [hs.1]⟩]
  ring

/-- `triangleWaveReal` is strictly decreasing on `[0, 1 / 2]`. -/
theorem strictAntiOn_triangleWaveReal_Icc : StrictAntiOn triangleWaveReal (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rw [triangleWaveReal_of_mem_Icc hx, triangleWaveReal_of_mem_Icc hy]
  linarith

/-- `triangleWaveReal` maps `[0, 1 / 2]` bijectively onto `[-1, 1]`. -/
theorem bijOn_triangleWaveReal_Icc : BijOn triangleWaveReal (Icc 0 (1 / 2)) (Icc (-1) 1) :=
  ⟨fun _ _ ↦ triangleWaveReal_mem_Icc _,
    strictAntiOn_triangleWaveReal_Icc.injOn,
    fun s hs ↦ ⟨(1 - s) / 4, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      triangleWaveReal_one_sub_div_four hs⟩⟩

/-! ### Section 1.1: Antipodal scales, antipodal waves, characterization, and torus descent -/

/-- A scale profile `φ : ℝ → ℝ` on `[-1, 1]` for an antipodal wave: `φ` maps `[-1, 1]` into
`[-1, 1]`, is continuous and strictly increasing on `[-1, 1]`, is odd on `[-1, 1]`, and satisfies
`φ 1 = 1`. -/
def IsAntipodalScale (φ : ℝ → ℝ) : Prop :=
  MapsTo φ (Icc (-1) 1) (Icc (-1) 1) ∧
    ContinuousOn φ (Icc (-1) 1) ∧
    StrictMonoOn φ (Icc (-1) 1) ∧
    (∀ s ∈ Icc (-1) 1, φ (-s) = -φ s) ∧
    φ 1 = 1

/-- Definitional unfolding of `IsAntipodalScale`. -/
theorem isAntipodalScale_def (φ : ℝ → ℝ) :
    IsAntipodalScale φ =
      (MapsTo φ (Icc (-1) 1) (Icc (-1) 1) ∧
        ContinuousOn φ (Icc (-1) 1) ∧
        StrictMonoOn φ (Icc (-1) 1) ∧
        (∀ s ∈ Icc (-1) 1, φ (-s) = -φ s) ∧
        φ 1 = 1) := by rfl

@[simp, grind =]
theorem isAntipodalScale_iff {φ : ℝ → ℝ} :
    IsAntipodalScale φ ↔
      MapsTo φ (Icc (-1) 1) (Icc (-1) 1) ∧
        ContinuousOn φ (Icc (-1) 1) ∧
        StrictMonoOn φ (Icc (-1) 1) ∧
        (∀ s ∈ Icc (-1) 1, φ (-s) = -φ s) ∧
        φ 1 = 1 := by rfl

namespace IsAntipodalScale

theorem mapsTo {φ : ℝ → ℝ} (hφ : IsAntipodalScale φ) : MapsTo φ (Icc (-1) 1) (Icc (-1) 1) := by
  exact hφ.1

theorem continuousOn {φ : ℝ → ℝ} (hφ : IsAntipodalScale φ) : ContinuousOn φ (Icc (-1) 1) := by
  exact hφ.2.1

theorem strictMonoOn {φ : ℝ → ℝ} (hφ : IsAntipodalScale φ) : StrictMonoOn φ (Icc (-1) 1) := by
  exact hφ.2.2.1

theorem map_neg {φ : ℝ → ℝ} (hφ : IsAntipodalScale φ) {s : ℝ} (hs : s ∈ Icc (-1) 1) :
    φ (-s) = -φ s := by
  exact hφ.2.2.2.1 s hs

theorem map_one {φ : ℝ → ℝ} (hφ : IsAntipodalScale φ) : φ 1 = 1 := by
  exact hφ.2.2.2.2

theorem map_neg_one {φ : ℝ → ℝ} (hφ : IsAntipodalScale φ) : φ (-1) = -1 := by
  rw [hφ.map_neg ⟨by norm_num, le_rfl⟩, hφ.map_one]

theorem map_zero {φ : ℝ → ℝ} (hφ : IsAntipodalScale φ) : φ 0 = 0 := by
  have h0 := hφ.map_neg (s := 0) ⟨by norm_num, by norm_num⟩
  rw [neg_zero] at h0
  linarith

/-- Constructor deriving `MapsTo φ (Icc (-1) 1) (Icc (-1) 1)` automatically from monotonicity,
oddness on `[-1, 1]`, and `φ 1 = 1`. -/
theorem mk' {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Icc (-1) 1))
    (hmono : StrictMonoOn φ (Icc (-1) 1))
    (hodd : ∀ s ∈ Icc (-1) 1, φ (-s) = -φ s)
    (hone : φ 1 = 1) : IsAntipodalScale φ := by
  have hneg1 : φ (-1) = -1 := by rw [hodd 1 ⟨by norm_num, le_rfl⟩, hone]
  refine ⟨fun s hs ↦ ⟨?_, ?_⟩, hcont, hmono, hodd, hone⟩
  · rw [← hneg1]
    exact hmono.monotoneOn ⟨le_rfl, by norm_num⟩ hs hs.1
  · rw [← hone]
    exact hmono.monotoneOn hs ⟨by norm_num, le_rfl⟩ hs.2

/-- Every antipodal scale maps `[-1, 1]` bijectively onto `[-1, 1]`. -/
theorem bijOn {φ : ℝ → ℝ} (hφ : IsAntipodalScale φ) : BijOn φ (Icc (-1) 1) (Icc (-1) 1) := by
  refine ⟨hφ.mapsTo, hφ.strictMonoOn.injOn, ?_⟩
  have hivt := intermediate_value_Icc (a := (-1 : ℝ)) (b := 1) (by norm_num) hφ.continuousOn
  rwa [hφ.map_neg_one, hφ.map_one] at hivt

end IsAntipodalScale

/-- The class `𝒲` of antipodal waves: functions `f : ℝ → ℝ` of the form `f t = φ (τ t)` for an
antipodal scale `φ` on `[-1, 1]`, where `τ` is the unit-period triangle wave. -/
def IsAntipodalWave (f : ℝ → ℝ) : Prop :=
  ∃ φ : ℝ → ℝ, IsAntipodalScale φ ∧ ∀ t : ℝ, f t = φ (triangleWaveReal t)

/-- Definitional unfolding of `IsAntipodalWave`. -/
theorem isAntipodalWave_def (f : ℝ → ℝ) :
    IsAntipodalWave f =
      (∃ φ : ℝ → ℝ, IsAntipodalScale φ ∧ ∀ t : ℝ, f t = φ (triangleWaveReal t)) := by rfl

/-- Equivalence between `IsAntipodalWave` (with scale specified on `[-1, 1]`) and representation
by a globally continuous, globally strictly increasing, globally odd function `φ : ℝ → ℝ`. -/
theorem isAntipodalWave_iff_exists_global_scale {f : ℝ → ℝ} :
    IsAntipodalWave f ↔
      ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ Function.Odd φ ∧ φ 1 = 1 ∧
        (∀ s ∈ Icc (-1) 1, φ s ∈ Icc (-1) 1) ∧
        ∀ t : ℝ, f t = φ (triangleWaveReal t) := by
  constructor
  · rintro ⟨φ, hφ, hf⟩
    let clamp : ℝ → ℝ := fun s ↦ max (-1) (min 1 s)
    have hclamp_mem (s : ℝ) : clamp s ∈ Icc (-1) 1 :=
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hclamp_eq {s : ℝ} (hs : s ∈ Icc (-1) 1) : clamp s = s := by
      simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
    have hclamp_neg (s : ℝ) : clamp (-s) = -clamp s := by
      dsimp only [clamp]
      grind
    let ψ : ℝ → ℝ := fun s ↦ φ (clamp s) + (s - clamp s)
    have hψ_on {s : ℝ} (hs : s ∈ Icc (-1) 1) : ψ s = φ s := by
      simp [ψ, hclamp_eq hs]
    have hψ_lt {s : ℝ} (hs : s < -1) : ψ s = s := by
      have hc : clamp s = -1 := by
        simp [clamp, min_eq_right (by linarith : s ≤ 1), max_eq_left hs.le]
      rw [ (by rfl : ψ s = φ (clamp s) + (s - clamp s)), hc, hφ.map_neg_one]
      ring
    have hψ_gt {s : ℝ} (hs : 1 < s) : ψ s = s := by
      have hc : clamp s = 1 := by simp [clamp, min_eq_left hs.le]
      rw [(by rfl : ψ s = φ (clamp s) + (s - clamp s)), hc, hφ.map_one]
      ring
    refine ⟨ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hc_cont : Continuous clamp :=
        continuous_const.max (continuous_const.min continuous_id)
      exact (hφ.continuousOn.comp_continuous hc_cont hclamp_mem).add
        (continuous_id.sub hc_cont)
    · intro x y hxy
      rcases lt_or_ge x (-1) with hx1 | hx1
      · rw [hψ_lt hx1]
        rcases lt_or_ge y (-1) with hy1 | hy1
        · rwa [hψ_lt hy1]
        · rcases le_or_gt y 1 with hy2 | hy2
          · rw [hψ_on ⟨hy1, hy2⟩]
            exact hx1.trans_le (hφ.mapsTo ⟨hy1, hy2⟩).1
          · rwa [hψ_gt hy2]
      · rcases le_or_gt x 1 with hx2 | hx2
        · rw [hψ_on ⟨hx1, hx2⟩]
          rcases le_or_gt y 1 with hy2 | hy2
          · rw [hψ_on ⟨hx1.trans hxy.le, hy2⟩]
            exact hφ.strictMonoOn ⟨hx1, hx2⟩ ⟨hx1.trans hxy.le, hy2⟩ hxy
          · rw [hψ_gt hy2]
            exact (hφ.mapsTo ⟨hx1, hx2⟩).2.trans_lt hy2
        · rw [hψ_gt hx2, hψ_gt (hx2.trans hxy)]
          exact hxy
    · intro s
      dsimp only [ψ]
      rw [hclamp_neg, hφ.map_neg (hclamp_mem s)]
      ring
    · rw [hψ_on ⟨by norm_num, le_rfl⟩, hφ.map_one]
    · intro s hs
      rw [hψ_on hs]
      exact hφ.mapsTo hs
    · intro t
      rw [hf t, hψ_on (triangleWaveReal_mem_Icc t)]
  · rintro ⟨φ, hcont, hmono, hodd, hone, hmaps, hf⟩
    exact ⟨φ, ⟨hmaps, hcont.continuousOn, hmono.strictMonoOn _, fun s _ ↦ hodd s, hone⟩, hf⟩

namespace IsAntipodalWave

theorem mem_Icc {f : ℝ → ℝ} (hf : IsAntipodalWave f) (t : ℝ) : f t ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨φ, hφ, hft⟩ := hf
  rw [hft t]
  exact hφ.mapsTo (triangleWaveReal_mem_Icc t)

theorem periodic {f : ℝ → ℝ} (hf : IsAntipodalWave f) : Function.Periodic f 1 := by
  obtain ⟨φ, -, hft⟩ := hf
  intro t
  rw [hft (t + 1), triangleWaveReal_periodic t, ← hft t]

theorem even {f : ℝ → ℝ} (hf : IsAntipodalWave f) : Function.Even f := by
  obtain ⟨φ, -, hft⟩ := hf
  intro t
  rw [hft (-t), triangleWaveReal_neg, ← hft t]

theorem add_half {f : ℝ → ℝ} (hf : IsAntipodalWave f) (t : ℝ) : f (t + 1 / 2) = -f t := by
  obtain ⟨φ, hφ, hft⟩ := hf
  rw [hft (t + 1 / 2), triangleWaveReal_add_half, hφ.map_neg (triangleWaveReal_mem_Icc t), ← hft t]

theorem sub_half {f : ℝ → ℝ} (hf : IsAntipodalWave f) (t : ℝ) : f (t - 1 / 2) = -f t := by
  have h := hf.add_half (t - 1 / 2)
  rw [sub_add_cancel] at h
  linarith

theorem strictAntiOn {f : ℝ → ℝ} (hf : IsAntipodalWave f) : StrictAntiOn f (Icc 0 (1 / 2)) := by
  obtain ⟨φ, hφ, hft⟩ := hf
  intro x hx y hy hxy
  rw [hft x, hft y]
  exact hφ.strictMonoOn (triangleWaveReal_mem_Icc y) (triangleWaveReal_mem_Icc x)
    (strictAntiOn_triangleWaveReal_Icc hx hy hxy)

theorem apply_zero {f : ℝ → ℝ} (hf : IsAntipodalWave f) : f 0 = 1 := by
  obtain ⟨φ, hφ, hft⟩ := hf
  rw [hft 0, triangleWaveReal_zero, hφ.map_one]

theorem apply_quarter {f : ℝ → ℝ} (hf : IsAntipodalWave f) : f (1 / 4) = 0 := by
  obtain ⟨φ, hφ, hft⟩ := hf
  rw [hft (1 / 4), triangleWaveReal_quarter, hφ.map_zero]

theorem apply_half {f : ℝ → ℝ} (hf : IsAntipodalWave f) : f (1 / 2) = -1 := by
  have h := hf.add_half 0
  rw [zero_add, hf.apply_zero] at h
  exact h

theorem continuous {f : ℝ → ℝ} (hf : IsAntipodalWave f) : Continuous f := by
  obtain ⟨φ, hφ, hft⟩ := hf
  have hfeq : f = fun t ↦ φ (triangleWaveReal t) := funext hft
  rw [hfeq]
  exact hφ.continuousOn.comp_continuous continuous_triangleWaveReal triangleWaveReal_mem_Icc

/-- Every antipodal wave satisfies `f ‖(t : UnitAddCircle)‖ = f t` for all `t : ℝ`. -/
theorem apply_norm_coe {f : ℝ → ℝ} (hf : IsAntipodalWave f) (t : ℝ) :
    f ‖(t : UnitAddCircle)‖ = f t := by
  rw [UnitAddCircle.norm_eq]
  have habs : f |t - round t| = f (t - round t) := by
    rcases le_total 0 (t - round t) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, hf.even (t - round t)]
  rw [habs]
  simpa using hf.periodic.sub_int_mul_eq (x := t) (round t)

end IsAntipodalWave

/-- If `f t = φ (τ t)` for all `t : ℝ`, then `φ s = f ((1 - s) / 4)` for every `s ∈ [-1, 1]`. -/
theorem eq_scale_of_isAntipodalWave {f φ : ℝ → ℝ} (hf : ∀ t, f t = φ (triangleWaveReal t))
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : φ s = f ((1 - s) / 4) := by
  rw [hf ((1 - s) / 4), triangleWaveReal_one_sub_div_four hs]

/-- Uniqueness of the scale representation on `[-1, 1]`: any two functions `φ₁, φ₂` satisfying
`f = φ_i ∘ τ` agree on `[-1, 1]`. -/
theorem scale_eqOn_Icc {f φ₁ φ₂ : ℝ → ℝ}
    (h₁ : ∀ t, f t = φ₁ (triangleWaveReal t))
    (h₂ : ∀ t, f t = φ₂ (triangleWaveReal t)) : EqOn φ₁ φ₂ (Icc (-1) 1) :=
  fun _ hs ↦ (eq_scale_of_isAntipodalWave h₁ hs).trans (eq_scale_of_isAntipodalWave h₂ hs).symm

/-- Existence and uniqueness on `[-1, 1]` of the antipodal scale representing `f ∈ 𝒲`. -/
theorem IsAntipodalWave.exists_scale_unique_on_Icc {f : ℝ → ℝ} (hf : IsAntipodalWave f) :
    ∃ φ : ℝ → ℝ, IsAntipodalScale φ ∧ (∀ t, f t = φ (triangleWaveReal t)) ∧
      ∀ ψ : ℝ → ℝ, (∀ t, f t = ψ (triangleWaveReal t)) → EqOn ψ φ (Icc (-1) 1) := by
  obtain ⟨φ, hφ, hft⟩ := hf
  exact ⟨φ, hφ, hft, fun ψ hψ ↦ scale_eqOn_Icc hψ hft⟩

/-- Intrinsic six-property characterization of antipodal waves `f : ℝ → [-1, 1]` (`f ∈ 𝒲` if and
only if `f` is `1`-periodic, even, `1 / 2`-antiperiodic, strictly decreasing on `[0, 1 / 2]`,
normalized by `f 0 = 1`, and continuous; the range bound `f t ∈ [-1, 1]` is automatic). -/
theorem isAntipodalWave_iff' {f : ℝ → ℝ} :
    IsAntipodalWave f ↔
      Function.Periodic f 1 ∧
        Function.Even f ∧
        (∀ t, f (t + 1 / 2) = -f t) ∧
        StrictAntiOn f (Icc 0 (1 / 2)) ∧
        f 0 = 1 ∧
        Continuous f := by
  constructor
  · intro hf
    exact ⟨hf.periodic, hf.even, hf.add_half, hf.strictAntiOn, hf.apply_zero, hf.continuous⟩
  · rintro ⟨hper, heven, hanti, hstrict, hf0, hcont⟩
    let φ : ℝ → ℝ := fun s ↦ f ((1 - s) / 4)
    have hφ : IsAntipodalScale φ := by
      refine IsAntipodalScale.mk' ?_ ?_ ?_ ?_
      · exact (hcont.comp (by fun_prop)).continuousOn
      · intro x hx y hy hxy
        exact hstrict ⟨by linarith [hy.2], by linarith [hy.1]⟩
          ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
      · intro s _
        dsimp only [φ]
        have harg : (1 - -s) / 4 = -((1 - s) / 4) + 1 / 2 := by ring
        rw [harg, hanti, heven]
      · dsimp only [φ]
        norm_num [hf0]
    refine ⟨φ, hφ, fun t ↦ ?_⟩
    dsimp only [φ]
    rw [triangleWaveReal_eq, UnitAddCircle.norm_eq]
    have hsimp : (1 - (1 - 4 * |t - round t|)) / 4 = |t - round t| := by ring
    rw [hsimp]
    have habs : f |t - round t| = f (t - round t) := by
      rcases le_total 0 (t - round t) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, heven (t - round t)]
    rw [habs]
    simpa using (hper.sub_int_mul_eq (x := t) (round t)).symm

/-- Intrinsic characterization of antipodal waves `f : ℝ → [-1, 1]` including the explicit
codomain condition `∀ t, f t ∈ [-1, 1]`. -/
theorem isAntipodalWave_iff {f : ℝ → ℝ} :
    IsAntipodalWave f ↔
      (∀ t, f t ∈ Icc (-1 : ℝ) 1) ∧
        Function.Periodic f 1 ∧
        Function.Even f ∧
        (∀ t, f (t + 1 / 2) = -f t) ∧
        StrictAntiOn f (Icc 0 (1 / 2)) ∧
        f 0 = 1 ∧
        Continuous f :=
  ⟨fun hf ↦ ⟨hf.mem_Icc, isAntipodalWave_iff'.mp hf⟩, fun h ↦ isAntipodalWave_iff'.mpr h.2⟩

/-- Canonical descent of a real function `f : ℝ → ℝ` to the unit torus `𝕋 = ℝ / ℤ` via its
restriction to `[0, 1)`. Whenever `f` is `1`-periodic, `torusEval f (t : UnitAddCircle) = f t` for
every `t : ℝ`. -/
def torusEval (f : ℝ → ℝ) (x : UnitAddCircle) : ℝ := AddCircle.liftIco (1 : ℝ) 0 f x

/-- Definitional unfolding of `torusEval`. -/
theorem torusEval_def (f : ℝ → ℝ) (x : UnitAddCircle) :
    torusEval f x = AddCircle.liftIco (1 : ℝ) 0 f x := by rfl

/-- Any `1`-periodic function `f : ℝ → ℝ` descends cleanly to `UnitAddCircle` via `torusEval`. -/
theorem torusEval_coe_of_periodic {f : ℝ → ℝ} (hf : Function.Periodic f 1) (t : ℝ) :
    torusEval f (t : UnitAddCircle) = f t := by
  change f (AddCircle.equivIco (1 : ℝ) 0 (t : UnitAddCircle) : ℝ) = f t
  rw [AddCircle.coe_equivIco_mk_apply, div_one, mul_one, Int.fract]
  simpa using hf.sub_int_mul_eq (x := t) ⌊t⌋

@[simp, grind =]
theorem torusEval_coe {f : ℝ → ℝ} (hf : IsAntipodalWave f) (t : ℝ) :
    torusEval f (t : UnitAddCircle) = f t :=
  torusEval_coe_of_periodic hf.periodic t

/-- For an antipodal wave `f ∈ 𝒲`, `torusEval f x = f ‖x‖` at every torus point `x ∈ 𝕋`. -/
theorem torusEval_eq_apply_norm {f : ℝ → ℝ} (hf : IsAntipodalWave f) (x : UnitAddCircle) :
    torusEval f x = f ‖x‖ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [torusEval_coe hf, hf.apply_norm_coe]

/-- For an antipodal wave `f ∈ 𝒲`, `torusEval f` is continuous on `UnitAddCircle`. -/
@[fun_prop]
theorem continuous_torusEval {f : ℝ → ℝ} (hf : IsAntipodalWave f) : Continuous (torusEval f) :=
  AddCircle.liftIco_zero_continuous hf.periodic.eq.symm hf.continuous.continuousOn

/-- For an antipodal wave `f ∈ 𝒲`, `torusEval f x ∈ [-1, 1]` for every `x ∈ 𝕋`. -/
theorem torusEval_mem_Icc {f : ℝ → ℝ} (hf : IsAntipodalWave f) (x : UnitAddCircle) :
    torusEval f x ∈ Icc (-1 : ℝ) 1 := by
  rw [torusEval_eq_apply_norm hf]
  exact hf.mem_Icc ‖x‖

theorem torusEval_zero {f : ℝ → ℝ} (hf : IsAntipodalWave f) : torusEval f 0 = 1 := by
  rw [← AddCircle.coe_zero, torusEval_coe hf, hf.apply_zero]

theorem torusEval_neg {f : ℝ → ℝ} (hf : IsAntipodalWave f) (x : UnitAddCircle) :
    torusEval f (-x) = torusEval f x := by
  rw [torusEval_eq_apply_norm hf, torusEval_eq_apply_norm hf, norm_neg]

theorem torusEval_add_half {f : ℝ → ℝ} (hf : IsAntipodalWave f) (x : UnitAddCircle) :
    torusEval f (x + ((1 / 2 : ℝ) : UnitAddCircle)) = -torusEval f x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← AddCircle.coe_add, torusEval_coe hf, torusEval_coe hf, hf.add_half]

theorem torusEval_sub_half {f : ℝ → ℝ} (hf : IsAntipodalWave f) (x : UnitAddCircle) :
    torusEval f (x - ((1 / 2 : ℝ) : UnitAddCircle)) = -torusEval f x := by
  rw [sub_half_eq_add_half_unitAddCircle, torusEval_add_half hf]

/-! ### Section 1.1--1.2: Threshold radius `ρ_α` and level-set arc characterizations -/

/-- For an antipodal wave `f ∈ 𝒲` and threshold `0 ≤ α < 1`, there exists a unique
`ρ ∈ (0, 1 / 4]` such that `f ρ = α`. -/
theorem existsUnique_thresholdRadius {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) : ∃! ρ : ℝ, ρ ∈ Ioc (0 : ℝ) (1 / 4) ∧ f ρ = α := by
  have hivt : α ∈ Icc (f (1 / 4)) (f 0) := by
    rw [hf.apply_quarter, hf.apply_zero]
    exact ⟨hα₀, hα₁.le⟩
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ := intermediate_value_Icc' (a := (0 : ℝ)) (b := 1 / 4)
    (by norm_num) hf.continuous.continuousOn hivt
  have hρ_pos : 0 < ρ := by
    refine lt_of_le_of_ne hρ_mem.1 fun h0 ↦ ?_
    rw [← h0, hf.apply_zero] at hρ_eq
    linarith
  refine ⟨ρ, ⟨⟨hρ_pos, hρ_mem.2⟩, hρ_eq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  exact hf.strictAntiOn.injOn ⟨hy_mem.1.le, by linarith [hy_mem.2]⟩
    ⟨hρ_mem.1, by linarith [hρ_mem.2]⟩ (hy_eq.trans hρ_eq.symm)

/-- For `f ∈ 𝒲` and `0 ≤ α < 1`, `thresholdRadius f α` (`ρ_α`) is the unique point in
`(0, 1 / 4]` satisfying `f ρ_α = α` (defaulting to `0` outside this domain). -/
def thresholdRadius (f : ℝ → ℝ) (α : ℝ) : ℝ := by
  classical
  exact if h : IsAntipodalWave f ∧ 0 ≤ α ∧ α < 1 then
    (existsUnique_thresholdRadius h.1 h.2.1 h.2.2).choose
  else
    0

/-- Defining specification `ρ_α ∈ (0, 1 / 4] ∧ f ρ_α = α` of `thresholdRadius`. -/
theorem thresholdRadius_spec {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    thresholdRadius f α ∈ Ioc (0 : ℝ) (1 / 4) ∧ f (thresholdRadius f α) = α := by
  classical
  unfold thresholdRadius
  rw [dite_eq_left_of_eq_true (eq_true ⟨hf, hα₀, hα₁⟩)]
  exact (existsUnique_thresholdRadius hf hα₀ hα₁).choose_spec.1

theorem thresholdRadius_mem_Ioc {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) : thresholdRadius f α ∈ Ioc (0 : ℝ) (1 / 4) :=
  (thresholdRadius_spec hf hα₀ hα₁).1

theorem thresholdRadius_pos {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) : 0 < thresholdRadius f α :=
  (thresholdRadius_mem_Ioc hf hα₀ hα₁).1

theorem thresholdRadius_le_quarter {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) : thresholdRadius f α ≤ 1 / 4 :=
  (thresholdRadius_mem_Ioc hf hα₀ hα₁).2

theorem apply_thresholdRadius {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) : f (thresholdRadius f α) = α :=
  (thresholdRadius_spec hf hα₀ hα₁).2

/-- Uniqueness characterization of `thresholdRadius f α`. -/
theorem thresholdRadius_eq_iff {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α ρ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    thresholdRadius f α = ρ ↔ ρ ∈ Ioc (0 : ℝ) (1 / 4) ∧ f ρ = α := by
  constructor
  · rintro rfl
    exact thresholdRadius_spec hf hα₀ hα₁
  · intro hρ
    exact (existsUnique_thresholdRadius hf hα₀ hα₁).unique
      (thresholdRadius_spec hf hα₀ hα₁) hρ

/-- Left-inverse property of `thresholdRadius` on `(0, 1 / 4]`. -/
theorem eq_thresholdRadius_of_apply_eq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {ρ : ℝ}
    (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 4)) : thresholdRadius f (f ρ) = ρ := by
  have h0 : 0 ≤ f ρ := by
    rw [← hf.apply_quarter]
    exact hf.strictAntiOn.antitoneOn ⟨hρ.1.le, by linarith [hρ.2]⟩ ⟨by norm_num, by norm_num⟩ hρ.2
  have h1 : f ρ < 1 := by
    rw [← hf.apply_zero]
    exact hf.strictAntiOn ⟨le_rfl, by norm_num⟩ ⟨hρ.1.le, by linarith [hρ.2]⟩ hρ.1
  exact (thresholdRadius_eq_iff hf h0 h1).mpr ⟨hρ, rfl⟩

/-- At threshold `α = 0`, every antipodal wave has threshold radius `ρ_0 = 1 / 4`. -/
theorem thresholdRadius_zero {f : ℝ → ℝ} (hf : IsAntipodalWave f) :
    thresholdRadius f 0 = 1 / 4 := by
  have h := eq_thresholdRadius_of_apply_eq hf (ρ := 1 / 4) ⟨by norm_num, le_rfl⟩
  rwa [hf.apply_quarter] at h

/-- `thresholdRadius f` is strictly decreasing on `[0, 1)`. -/
theorem strictAntiOn_thresholdRadius {f : ℝ → ℝ} (hf : IsAntipodalWave f) :
    StrictAntiOn (thresholdRadius f) (Ico 0 1) := by
  intro α hα β hβ hαβ
  have hρα := thresholdRadius_mem_Ioc hf hα.1 hα.2
  have hρβ := thresholdRadius_mem_Ioc hf hβ.1 hβ.2
  by_contra! hle
  have hge := hf.strictAntiOn.antitoneOn
    ⟨hρα.1.le, by linarith [hρα.2]⟩ ⟨hρβ.1.le, by linarith [hρβ.2]⟩ hle
  rw [apply_thresholdRadius hf hα.1 hα.2, apply_thresholdRadius hf hβ.1 hβ.2] at hge
  linarith

/-- Positive threshold arc characterization on `𝕋`: `f(x) > α` if and only if `‖x‖ < ρ_α`. -/
theorem lt_torusEval_iff_norm_lt {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (x : UnitAddCircle) :
    α < torusEval f x ↔ ‖x‖ < thresholdRadius f α := by
  have hρ := thresholdRadius_mem_Ioc hf hα₀ hα₁
  conv_lhs => rw [torusEval_eq_apply_norm hf, ← apply_thresholdRadius hf hα₀ hα₁]
  exact hf.strictAntiOn.lt_iff_gt ⟨hρ.1.le, by linarith [hρ.2]⟩
    ⟨norm_nonneg x, norm_le_half_unitAddCircle x⟩

/-- Negative threshold arc characterization on `𝕋`: `f(x) < -α` if and only if
`‖x - 1 / 2‖ < ρ_α`. -/
theorem torusEval_lt_neg_iff_norm_sub_half_lt {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (x : UnitAddCircle) :
    torusEval f x < -α ↔ ‖x - ((1 / 2 : ℝ) : UnitAddCircle)‖ < thresholdRadius f α := by
  rw [← neg_lt_neg_iff, neg_neg, ← torusEval_sub_half hf, lt_torusEval_iff_norm_lt hf hα₀ hα₁]

/-- Variant of `torusEval_lt_neg_iff_norm_sub_half_lt` using `+ 1 / 2` in `UnitAddCircle`. -/
theorem torusEval_lt_neg_iff_norm_add_half_lt {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (x : UnitAddCircle) :
    torusEval f x < -α ↔ ‖x + ((1 / 2 : ℝ) : UnitAddCircle)‖ < thresholdRadius f α := by
  rw [← sub_half_eq_add_half_unitAddCircle, torusEval_lt_neg_iff_norm_sub_half_lt hf hα₀ hα₁]

/-- Real-line positive threshold characterization: `f t > α` if and only if
`‖(t : UnitAddCircle)‖ < ρ_α`. -/
theorem lt_apply_iff_norm_lt {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (t : ℝ) :
    α < f t ↔ ‖(t : UnitAddCircle)‖ < thresholdRadius f α := by
  rw [← torusEval_coe hf, lt_torusEval_iff_norm_lt hf hα₀ hα₁]

/-- Real-line negative threshold characterization: `f t < -α` if and only if
`‖(t : UnitAddCircle) - 1 / 2‖ < ρ_α`. -/
theorem apply_lt_neg_iff_norm_sub_half_lt {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (t : ℝ) :
    f t < -α ↔ ‖(t : UnitAddCircle) - ((1 / 2 : ℝ) : UnitAddCircle)‖ < thresholdRadius f α := by
  rw [← torusEval_coe hf, torusEval_lt_neg_iff_norm_sub_half_lt hf hα₀ hα₁]

/-- Pointwise reciprocal-integer characterization: `(ρ_α)⁻¹ = m` for `m : ℕ` if and only if
`4 ≤ m` and `α = f (1 / m)`. -/
theorem thresholdRadius_inv_eq_natCast_iff {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {m : ℕ} :
    (thresholdRadius f α)⁻¹ = (m : ℝ) ↔ 4 ≤ m ∧ α = f (1 / (m : ℝ)) := by
  constructor
  · intro hm
    have hρ := thresholdRadius_mem_Ioc hf hα₀ hα₁
    have h4 : (4 : ℝ) ≤ (m : ℝ) := by
      rw [← hm, le_inv_comm₀ (by norm_num) hρ.1]
      linarith [hρ.2]
    have hm4 : 4 ≤ m := by exact_mod_cast h4
    have hρ_eq : thresholdRadius f α = 1 / (m : ℝ) := by
      rw [← inv_inv (thresholdRadius f α), hm, one_div]
    exact ⟨hm4, by rw [← apply_thresholdRadius hf hα₀ hα₁, hρ_eq]⟩
  · rintro ⟨hm4, rfl⟩
    have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hmem : 1 / (m : ℝ) ∈ Ioc (0 : ℝ) (1 / 4) :=
      ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hm_real⟩
    rw [eq_thresholdRadius_of_apply_eq hf hmem, one_div, inv_inv]

/-- Whenever `(ρ_α)⁻¹ = m` for `m : ℕ`, necessarily `4 ≤ m`. -/
theorem four_le_of_thresholdRadius_inv_eq_natCast {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {m : ℕ} (hm : (thresholdRadius f α)⁻¹ = (m : ℝ)) : 4 ≤ m :=
  ((thresholdRadius_inv_eq_natCast_iff hf hα₀ hα₁).mp hm).1

/-- Equivalence between `ρ_α⁻¹ ∈ ℕ` (`1 ≤ m`) and `α = f (1 / m)` for some integer `m ≥ 4`. -/
theorem exists_one_le_thresholdRadius_inv_eq_natCast_iff {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) ↔
      ∃ m : ℕ, 4 ≤ m ∧ α = f (1 / (m : ℝ)) := by
  constructor
  · rintro ⟨m, -, hm⟩
    exact ⟨m, (thresholdRadius_inv_eq_natCast_iff hf hα₀ hα₁).mp hm⟩
  · rintro ⟨m, hm4, hα⟩
    exact ⟨m, by omega, (thresholdRadius_inv_eq_natCast_iff hf hα₀ hα₁).mpr ⟨hm4, hα⟩⟩

/-- Unqualified `ℕ` form of `exists_one_le_thresholdRadius_inv_eq_natCast_iff` (since `ρ_α > 0`
automatically rules out `m = 0`). -/
theorem exists_thresholdRadius_inv_eq_natCast_iff {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (∃ m : ℕ, (thresholdRadius f α)⁻¹ = (m : ℝ)) ↔
      ∃ m : ℕ, 4 ≤ m ∧ α = f (1 / (m : ℝ)) := by
  simp_rw [thresholdRadius_inv_eq_natCast_iff hf hα₀ hα₁]

/-! ### Section 1.1--1.2: Threshold sets `S_α^+`, `S_α^-`, `S_α` and probabilities `P_α`, `F_α` -/

/-- Simultaneous positive-threshold set `S_α^+(A) = {t ∈ 𝕋 | ∀ a ∈ A, f(at) > α}`. -/
def posThresholdSet (f : ℝ → ℝ) (α : ℝ) (A : Finset ℕ) : Set UnitAddCircle :=
  {t : UnitAddCircle | ∀ a ∈ A, α < torusEval f (a • t)}

/-- Simultaneous negative-threshold set `S_α^-(A) = {t ∈ 𝕋 | ∀ a ∈ A, f(at) < -α}`. -/
def negThresholdSet (f : ℝ → ℝ) (α : ℝ) (A : Finset ℕ) : Set UnitAddCircle :=
  {t : UnitAddCircle | ∀ a ∈ A, torusEval f (a • t) < -α}

/-- Combined common-threshold set `S_α(A) = S_α^+(A) ∪ S_α^-(A)`. -/
def thresholdSet (f : ℝ → ℝ) (α : ℝ) (A : Finset ℕ) : Set UnitAddCircle :=
  posThresholdSet f α A ∪ negThresholdSet f α A

/-- Normalized Lebesgue proportion `P_α(A) = m(S_α(A))` on the unit torus `𝕋`. -/
def thresholdProb (f : ℝ → ℝ) (α : ℝ) (A : Finset ℕ) : ℝ :=
  volume.real (thresholdSet f α A)

/-- The family of `n`-element subsets of positive integers `{1, 2, ...}`. -/
def freqSets (n : ℕ) : Set (Finset ℕ) :=
  {A : Finset ℕ | (∀ a ∈ A, 1 ≤ a) ∧ A.card = n}

/-- Extremal `n`-frequency threshold correlation `F_α(n) = inf {P_α(A) | A ⊂ ℕ_{≥ 1}, |A| = n}`. -/
def minThresholdProb (f : ℝ → ℝ) (α : ℝ) (n : ℕ) : ℝ :=
  sInf (thresholdProb f α '' {A : Finset ℕ | (∀ a ∈ A, 1 ≤ a) ∧ A.card = n})

theorem posThresholdSet_def (f : ℝ → ℝ) (α : ℝ) (A : Finset ℕ) :
    posThresholdSet f α A = {t : UnitAddCircle | ∀ a ∈ A, α < torusEval f (a • t)} := by rfl

theorem negThresholdSet_def (f : ℝ → ℝ) (α : ℝ) (A : Finset ℕ) :
    negThresholdSet f α A = {t : UnitAddCircle | ∀ a ∈ A, torusEval f (a • t) < -α} := by rfl

theorem thresholdSet_def (f : ℝ → ℝ) (α : ℝ) (A : Finset ℕ) :
    thresholdSet f α A = posThresholdSet f α A ∪ negThresholdSet f α A := by rfl

theorem thresholdProb_def (f : ℝ → ℝ) (α : ℝ) (A : Finset ℕ) :
    thresholdProb f α A = volume.real (thresholdSet f α A) := by rfl

theorem freqSets_def (n : ℕ) :
    freqSets n = {A : Finset ℕ | (∀ a ∈ A, 1 ≤ a) ∧ A.card = n} := by rfl

theorem minThresholdProb_def (f : ℝ → ℝ) (α : ℝ) (n : ℕ) :
    minThresholdProb f α n =
      sInf (thresholdProb f α '' {A : Finset ℕ | (∀ a ∈ A, 1 ≤ a) ∧ A.card = n}) := by rfl

theorem minThresholdProb_eq_sInf_freqSets (f : ℝ → ℝ) (α : ℝ) (n : ℕ) :
    minThresholdProb f α n = sInf (thresholdProb f α '' freqSets n) := by rfl

@[simp, grind =]
theorem mem_posThresholdSet_iff {f : ℝ → ℝ} {α : ℝ} {A : Finset ℕ} {t : UnitAddCircle} :
    t ∈ posThresholdSet f α A ↔ ∀ a ∈ A, α < torusEval f (a • t) := by rfl

@[simp, grind =]
theorem mem_negThresholdSet_iff {f : ℝ → ℝ} {α : ℝ} {A : Finset ℕ} {t : UnitAddCircle} :
    t ∈ negThresholdSet f α A ↔ ∀ a ∈ A, torusEval f (a • t) < -α := by rfl

theorem mem_thresholdSet_iff {f : ℝ → ℝ} {α : ℝ} {A : Finset ℕ} {t : UnitAddCircle} :
    t ∈ thresholdSet f α A ↔
      (∀ a ∈ A, α < torusEval f (a • t)) ∨ (∀ a ∈ A, torusEval f (a • t) < -α) := by rfl

@[simp, grind =]
theorem mem_freqSets_iff {n : ℕ} {A : Finset ℕ} :
    A ∈ freqSets n ↔ (∀ a ∈ A, 1 ≤ a) ∧ A.card = n := by rfl

/-- Toroidal norm-arc description of `S_α^+(A)`. -/
theorem posThresholdSet_eq_norm_lt {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (A : Finset ℕ) :
    posThresholdSet f α A = {t : UnitAddCircle | ∀ a ∈ A, ‖a • t‖ < thresholdRadius f α} := by
  ext t
  simp [lt_torusEval_iff_norm_lt hf hα₀ hα₁]

/-- Toroidal norm-arc description of `S_α^-(A)`. -/
theorem negThresholdSet_eq_norm_sub_half_lt {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (A : Finset ℕ) :
    negThresholdSet f α A = {t : UnitAddCircle |
      ∀ a ∈ A, ‖a • t - ((1 / 2 : ℝ) : UnitAddCircle)‖ < thresholdRadius f α} := by
  ext t
  simp [torusEval_lt_neg_iff_norm_sub_half_lt hf hα₀ hα₁]

/-- For `f ∈ 𝒲`, `posThresholdSet f α A` is open in `UnitAddCircle`. -/
theorem isOpen_posThresholdSet {f : ℝ → ℝ} (hf : IsAntipodalWave f) (α : ℝ) (A : Finset ℕ) :
    IsOpen (posThresholdSet f α A) := by
  have heq : posThresholdSet f α A = ⋂ a ∈ A, {t : UnitAddCircle | α < torusEval f (a • t)} := by
    ext t; simp
  rw [heq]
  exact A.finite_toSet.isOpen_biInter fun a _ ↦
    isOpen_lt continuous_const ((continuous_torusEval hf).comp (continuous_const_smul a))

/-- For `f ∈ 𝒲`, `negThresholdSet f α A` is open in `UnitAddCircle`. -/
theorem isOpen_negThresholdSet {f : ℝ → ℝ} (hf : IsAntipodalWave f) (α : ℝ) (A : Finset ℕ) :
    IsOpen (negThresholdSet f α A) := by
  have heq : negThresholdSet f α A = ⋂ a ∈ A, {t : UnitAddCircle | torusEval f (a • t) < -α} := by
    ext t; simp
  rw [heq]
  exact A.finite_toSet.isOpen_biInter fun a _ ↦
    isOpen_lt ((continuous_torusEval hf).comp (continuous_const_smul a)) continuous_const

/-- For `f ∈ 𝒲`, `thresholdSet f α A` is open in `UnitAddCircle`. -/
theorem isOpen_thresholdSet {f : ℝ → ℝ} (hf : IsAntipodalWave f) (α : ℝ) (A : Finset ℕ) :
    IsOpen (thresholdSet f α A) :=
  (isOpen_posThresholdSet hf α A).union (isOpen_negThresholdSet hf α A)

theorem measurableSet_posThresholdSet {f : ℝ → ℝ} (hf : IsAntipodalWave f) (α : ℝ) (A : Finset ℕ) :
    MeasurableSet (posThresholdSet f α A) :=
  (isOpen_posThresholdSet hf α A).measurableSet

theorem measurableSet_negThresholdSet {f : ℝ → ℝ} (hf : IsAntipodalWave f) (α : ℝ) (A : Finset ℕ) :
    MeasurableSet (negThresholdSet f α A) :=
  (isOpen_negThresholdSet hf α A).measurableSet

theorem measurableSet_thresholdSet {f : ℝ → ℝ} (hf : IsAntipodalWave f) (α : ℝ) (A : Finset ℕ) :
    MeasurableSet (thresholdSet f α A) :=
  (isOpen_thresholdSet hf α A).measurableSet

/-- For any `0 ≤ α` and nonempty frequency set `A`, `S_α^+(A)` and `S_α^-(A)` are disjoint. -/
theorem disjoint_posThresholdSet_negThresholdSet {f : ℝ → ℝ} {α : ℝ} (hα₀ : 0 ≤ α)
    {A : Finset ℕ} (hA : A.Nonempty) :
    Disjoint (posThresholdSet f α A) (negThresholdSet f α A) := by
  rw [Set.disjoint_left]
  intro t hpos hneg
  obtain ⟨a, ha⟩ := hA
  linarith [hpos a ha, hneg a ha]

/-- Additivity `P_α(A) = m(S_α^+(A)) + m(S_α^-(A))` for `f ∈ 𝒲`, `0 ≤ α`, and nonempty `A`. -/
theorem thresholdProb_eq_add {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ} (hα₀ : 0 ≤ α)
    {A : Finset ℕ} (hA : A.Nonempty) :
    thresholdProb f α A =
      volume.real (posThresholdSet f α A) + volume.real (negThresholdSet f α A) :=
  measureReal_union (disjoint_posThresholdSet_negThresholdSet hα₀ hA)
    (measurableSet_negThresholdSet hf α A)

@[simp]
theorem posThresholdSet_empty (f : ℝ → ℝ) (α : ℝ) : posThresholdSet f α ∅ = univ := by
  ext; simp

@[simp]
theorem negThresholdSet_empty (f : ℝ → ℝ) (α : ℝ) : negThresholdSet f α ∅ = univ := by
  ext; simp

theorem posThresholdSet_union (f : ℝ → ℝ) (α : ℝ) (A B : Finset ℕ) :
    posThresholdSet f α (A ∪ B) = posThresholdSet f α A ∩ posThresholdSet f α B := by
  ext t
  simp [or_imp, forall_and]

theorem negThresholdSet_union (f : ℝ → ℝ) (α : ℝ) (A B : Finset ℕ) :
    negThresholdSet f α (A ∪ B) = negThresholdSet f α A ∩ negThresholdSet f α B := by
  ext t
  simp [or_imp, forall_and]

theorem posThresholdSet_subset_of_subset {f : ℝ → ℝ} {α : ℝ} {A B : Finset ℕ} (hAB : A ⊆ B) :
    posThresholdSet f α B ⊆ posThresholdSet f α A :=
  fun _ ht a ha ↦ ht a (hAB ha)

theorem negThresholdSet_subset_of_subset {f : ℝ → ℝ} {α : ℝ} {A B : Finset ℕ} (hAB : A ⊆ B) :
    negThresholdSet f α B ⊆ negThresholdSet f α A :=
  fun _ ht a ha ↦ ht a (hAB ha)

/-- Dilation identity `S_α^+(K · B) = {t ∈ 𝕋 | K • t ∈ S_α^+(B)}` for `B.image (K * ·)`. -/
theorem posThresholdSet_image_mul (f : ℝ → ℝ) (α : ℝ) (K : ℕ) (B : Finset ℕ) :
    posThresholdSet f α (B.image (K * ·)) =
      {t : UnitAddCircle | K • t ∈ posThresholdSet f α B} := by
  ext t
  simp [mul_comm K, mul_nsmul']

/-- Dilation identity `S_α^-(K · B) = {t ∈ 𝕋 | K • t ∈ S_α^-(B)}` for `B.image (K * ·)`. -/
theorem negThresholdSet_image_mul (f : ℝ → ℝ) (α : ℝ) (K : ℕ) (B : Finset ℕ) :
    negThresholdSet f α (B.image (K * ·)) =
      {t : UnitAddCircle | K • t ∈ negThresholdSet f α B} := by
  ext t
  simp [mul_comm K, mul_nsmul']

theorem thresholdProb_nonneg (f : ℝ → ℝ) (α : ℝ) (A : Finset ℕ) : 0 ≤ thresholdProb f α A :=
  measureReal_nonneg

theorem thresholdProb_le_one (f : ℝ → ℝ) (α : ℝ) (A : Finset ℕ) : thresholdProb f α A ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq (by simp [measureReal_def])

/-- For every `n : ℕ`, `Finset.Icc 1 n` witnesses nonemptiness of `freqSets n`. -/
theorem nonempty_freqSets (n : ℕ) : (freqSets n).Nonempty :=
  ⟨Finset.Icc 1 n, fun _ ha ↦ (Finset.mem_Icc.mp ha).1, by simp⟩

/-- The set of probabilities over `freqSets n` is bounded below by `0`. -/
theorem bddBelow_image_thresholdProb (f : ℝ → ℝ) (α : ℝ) (n : ℕ) :
    BddBelow (thresholdProb f α '' freqSets n) :=
  ⟨0, by rintro _ ⟨A, -, rfl⟩; exact thresholdProb_nonneg f α A⟩

/-- Every `n`-element set `A` of positive integers satisfies `F_α(n) ≤ P_α(A)`. -/
theorem minThresholdProb_le_thresholdProb {f : ℝ → ℝ} {α : ℝ} {A : Finset ℕ} {n : ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a) (hcard : A.card = n) :
    minThresholdProb f α n ≤ thresholdProb f α A :=
  csInf_le (bddBelow_image_thresholdProb f α n) ⟨A, ⟨hA, hcard⟩, rfl⟩

/-- Greatest-lower-bound characterization of `minThresholdProb f α n`. -/
theorem le_minThresholdProb_iff {f : ℝ → ℝ} {α c : ℝ} {n : ℕ} :
    c ≤ minThresholdProb f α n ↔
      ∀ A : Finset ℕ, (∀ a ∈ A, 1 ≤ a) → A.card = n → c ≤ thresholdProb f α A := by
  rw [minThresholdProb_eq_sInf_freqSets,
    le_csInf_iff (bddBelow_image_thresholdProb f α n) ((nonempty_freqSets n).image _)]
  constructor
  · intro h A hA hcard
    exact h _ ⟨A, ⟨hA, hcard⟩, rfl⟩
  · rintro h _ ⟨A, ⟨hA, hcard⟩, rfl⟩
    exact h A hA hcard

/-- Existence of an almost-minimizing `n`-frequency set within `ε > 0` of `F_α(n)`. -/
theorem exists_thresholdProb_lt_add {f : ℝ → ℝ} {α ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ A : Finset ℕ, (∀ a ∈ A, 1 ≤ a) ∧ A.card = n ∧
      thresholdProb f α A < minThresholdProb f α n + ε := by
  obtain ⟨y, ⟨A, ⟨hA, hcard⟩, rfl⟩, hy⟩ :=
    exists_lt_of_csInf_lt ((nonempty_freqSets n).image (thresholdProb f α))
      (lt_add_of_pos_right (minThresholdProb f α n) hε)
  exact ⟨A, hA, hcard, hy⟩

theorem minThresholdProb_nonneg (f : ℝ → ℝ) (α : ℝ) (n : ℕ) :
    0 ≤ minThresholdProb f α n :=
  le_minThresholdProb_iff.mpr fun A _ _ ↦ thresholdProb_nonneg f α A

theorem minThresholdProb_le_one (f : ℝ → ℝ) (α : ℝ) (n : ℕ) :
    minThresholdProb f α n ≤ 1 := by
  obtain ⟨A, hA, hcard⟩ := nonempty_freqSets n
  exact (minThresholdProb_le_thresholdProb hA hcard).trans (thresholdProb_le_one f α A)

/-- General formula expressing `thresholdRadius f α` via the inverse of its antipodal scale `φ`
on `[-1, 1]`. -/
theorem thresholdRadius_of_isAntipodalScale {f φ : ℝ → ℝ} (hφ : IsAntipodalScale φ)
    (hf : ∀ t, f t = φ (triangleWaveReal t)) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    thresholdRadius f α = (1 - Function.invFunOn φ (Icc (-1) 1) α) / 4 := by
  have hwf : IsAntipodalWave f := ⟨φ, hφ, hf⟩
  have hinv := hφ.bijOn.invOn_invFunOn
  have hα_mem : α ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hα₁.le⟩
  set s : ℝ := Function.invFunOn φ (Icc (-1) 1) α
  have hs_mem : s ∈ Icc (-1 : ℝ) 1 := hφ.bijOn.surjOn.mapsTo_invFunOn hα_mem
  have hφs : φ s = α := hinv.2 hα_mem
  have hs0 : 0 ≤ s := by
    by_contra! hlt
    have := hφ.strictMonoOn hs_mem ⟨by norm_num, by norm_num⟩ hlt
    rw [hφs, hφ.map_zero] at this
    linarith
  have hs1 : s < 1 := by
    refine lt_of_le_of_ne hs_mem.2 fun h1 ↦ ?_
    rw [h1, hφ.map_one] at hφs
    linarith
  refine (thresholdRadius_eq_iff hwf hα₀ hα₁).mpr ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [hf, triangleWaveReal_one_sub_div_four hs_mem, hφs]

/-! ### Section 1.1, Table 1: Canonical examples of antipodal waves -/

/-- The identity map is an antipodal scale on `[-1, 1]`. -/
theorem isAntipodalScale_id : IsAntipodalScale id :=
  IsAntipodalScale.mk' continuousOn_id strictMonoOn_id (fun _ _ ↦ rfl) rfl

/-- The triangle wave `τ(t) = 1 - 4 ‖t‖_𝕋` is an antipodal wave. -/
theorem isAntipodalWave_triangleWaveReal : IsAntipodalWave triangleWaveReal :=
  ⟨id, isAntipodalScale_id, fun _ ↦ rfl⟩

/-- Explicit threshold radius `ρ_α = (1 - α) / 4` for the triangle wave. -/
theorem thresholdRadius_triangleWaveReal {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    thresholdRadius triangleWaveReal α = (1 - α) / 4 := by
  refine (thresholdRadius_eq_iff isAntipodalWave_triangleWaveReal hα₀ hα₁).mpr
    ⟨⟨by linarith, by linarith⟩, ?_⟩
  exact triangleWaveReal_one_sub_div_four ⟨by linarith, hα₁.le⟩

/-- Antipodal scale `φ(s) = sin(π s / 2)` generating the cosine wave. -/
def cosineScale (s : ℝ) : ℝ :=
  Real.sin (Real.pi * s / 2)

/-- Unit-period cosine wave `f(t) = cos(2 π t)`. -/
def cosineWave (t : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * t)

theorem cosineScale_def (s : ℝ) : cosineScale s = Real.sin (Real.pi * s / 2) := by rfl

theorem cosineWave_def (t : ℝ) : cosineWave t = Real.cos (2 * Real.pi * t) := by rfl

/-- `cosineScale` (`s ↦ sin(π s / 2)`) is an antipodal scale on `[-1, 1]`. -/
theorem isAntipodalScale_cosineScale : IsAntipodalScale cosineScale := by
  refine IsAntipodalScale.mk' (by unfold cosineScale; fun_prop) ?_ ?_ ?_
  · intro x hx y hy hxy
    have hpi : 0 < Real.pi := Real.pi_pos
    exact Real.strictMonoOn_sin
      ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
      (by nlinarith)
  · intro s _
    simp [cosineScale, mul_neg, neg_div]
  · simp [cosineScale]

/-- Representation `cos(2 π t) = sin(π τ(t) / 2)` of the cosine wave via the triangle wave. -/
theorem cosineWave_eq_comp_triangleWaveReal (t : ℝ) :
    cosineWave t = cosineScale (triangleWaveReal t) := by
  rw [cosineWave_def, cosineScale_def, triangleWaveReal_eq]
  have harg : Real.pi * (1 - 4 * ‖(t : UnitAddCircle)‖) / 2 =
      Real.pi / 2 - 2 * Real.pi * ‖(t : UnitAddCircle)‖ := by ring
  rw [harg, Real.sin_pi_div_two_sub, UnitAddCircle.norm_eq]
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  rw [← abs_of_nonneg h2pi, ← abs_mul, Real.cos_abs, abs_of_nonneg h2pi]
  have hsub : 2 * Real.pi * (t - round t) = 2 * Real.pi * t - round t * (2 * Real.pi) := by ring
  rw [hsub]
  exact (Real.cos_periodic.sub_int_mul_eq (round t)).symm

/-- The unit-period cosine wave `cos(2 π t)` is an antipodal wave. -/
theorem isAntipodalWave_cosineWave : IsAntipodalWave cosineWave :=
  ⟨cosineScale, isAntipodalScale_cosineScale, cosineWave_eq_comp_triangleWaveReal⟩

/-- Explicit threshold radius `ρ_α = arccos(α) / (2 π)` for the cosine wave (`0 ≤ α < 1`). -/
theorem thresholdRadius_cosineWave {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    thresholdRadius cosineWave α = Real.arccos α / (2 * Real.pi) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have harc_pos : 0 < Real.arccos α := Real.arccos_pos.mpr hα₁
  have harc_le : Real.arccos α ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hα₀
  refine (thresholdRadius_eq_iff isAntipodalWave_cosineWave hα₀ hα₁).mpr ⟨⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_iff₀ hpi]
    linarith
  · rw [cosineWave_def, mul_div_cancel₀ _ hpi.ne', Real.cos_arccos (by linarith) hα₁.le]

/-- At threshold `α = 0`, the cosine wave has threshold radius `1 / 4`. -/
theorem thresholdRadius_cosineWave_zero : thresholdRadius cosineWave 0 = 1 / 4 :=
  thresholdRadius_zero isAntipodalWave_cosineWave

/-- For every integer `m ≥ 4`, the reciprocal cosine threshold `α = cos(2 π / m)` has threshold
radius `ρ_α = 1 / m`. -/
theorem thresholdRadius_cosineWave_cos_div {m : ℕ} (hm : 4 ≤ m) :
    thresholdRadius cosineWave (Real.cos (2 * Real.pi / m)) = 1 / (m : ℝ) := by
  have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmem : 1 / (m : ℝ) ∈ Ioc (0 : ℝ) (1 / 4) :=
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hm_real⟩
  have hcos : cosineWave (1 / (m : ℝ)) = Real.cos (2 * Real.pi / m) := by
    rw [cosineWave_def, mul_one_div]
  rw [← hcos]
  exact eq_thresholdRadius_of_apply_eq isAntipodalWave_cosineWave hmem

/-- Cubic smoothstep scale `φ(s) = (3 s - s^3) / 2` on `[-1, 1]`. -/
def cubicSmoothstepScale (s : ℝ) : ℝ :=
  (3 * s - s ^ 3) / 2

/-- Cubic smoothstep antipodal wave `f(t) = (3 τ(t) - τ(t)^3) / 2`. -/
def cubicSmoothstepWave (t : ℝ) : ℝ :=
  cubicSmoothstepScale (triangleWaveReal t)

theorem cubicSmoothstepScale_def (s : ℝ) : cubicSmoothstepScale s = (3 * s - s ^ 3) / 2 := by rfl

theorem cubicSmoothstepWave_def (t : ℝ) :
    cubicSmoothstepWave t = cubicSmoothstepScale (triangleWaveReal t) := by rfl

/-- `cubicSmoothstepScale` is an antipodal scale on `[-1, 1]`. -/
theorem isAntipodalScale_cubicSmoothstepScale : IsAntipodalScale cubicSmoothstepScale := by
  refine IsAntipodalScale.mk' (by unfold cubicSmoothstepScale; fun_prop) ?_ ?_ ?_
  · intro x hx y hy hxy
    rw [cubicSmoothstepScale_def, cubicSmoothstepScale_def]
    have h1 : 0 < (1 - x) * (1 + y) := mul_pos (by linarith [hx.2, hy.2]) (by linarith [hx.1])
    have h2 : 0 ≤ (1 + x) * (1 - y) := mul_nonneg (by linarith [hx.1]) (by linarith [hy.2])
    have h3 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h4 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hfac : (3 * y - y ^ 3) - (3 * x - x ^ 3) =
        (y - x) * ((1 - x ^ 2) + (1 - y ^ 2) + ((1 - x) * (1 + y) + (1 + x) * (1 - y)) / 2) := by
      ring
    linarith [mul_pos (sub_pos.mpr hxy) (by linarith :
      0 < (1 - x ^ 2) + (1 - y ^ 2) + ((1 - x) * (1 + y) + (1 + x) * (1 - y)) / 2)]
  · intro s _
    rw [cubicSmoothstepScale_def, cubicSmoothstepScale_def]
    ring
  · rw [cubicSmoothstepScale_def]
    norm_num

/-- The cubic smoothstep wave `(3 τ(t) - τ(t)^3) / 2` is an antipodal wave. -/
theorem isAntipodalWave_cubicSmoothstepWave : IsAntipodalWave cubicSmoothstepWave :=
  ⟨cubicSmoothstepScale, isAntipodalScale_cubicSmoothstepScale, fun _ ↦ rfl⟩

/-- Threshold radius `ρ_α = (1 - φ⁻¹(α)) / 4` of `cubicSmoothstepWave` via `Function.invFunOn`. -/
theorem thresholdRadius_cubicSmoothstepWave {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    thresholdRadius cubicSmoothstepWave α =
      (1 - Function.invFunOn cubicSmoothstepScale (Icc (-1) 1) α) / 4 :=
  thresholdRadius_of_isAntipodalScale isAntipodalScale_cubicSmoothstepScale (fun _ ↦ rfl) hα₀ hα₁

/-- Pointwise inverse characterization of `thresholdRadius cubicSmoothstepWave α`: if
`s ∈ [-1, 1]` satisfies `(3 s - s^3) / 2 = α`, then `ρ_α = (1 - s) / 4`. -/
theorem thresholdRadius_cubicSmoothstepWave_of_scale_eq {α s : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hs : s ∈ Icc (-1 : ℝ) 1) (hφs : cubicSmoothstepScale s = α) :
    thresholdRadius cubicSmoothstepWave α = (1 - s) / 4 := by
  rw [thresholdRadius_cubicSmoothstepWave hα₀ hα₁]
  have hinv := isAntipodalScale_cubicSmoothstepScale.bijOn.invOn_invFunOn.1 hs
  rw [hφs] at hinv
  rw [hinv]

/-- Hyperbolic-tangent antipodal scale `φ_c(s) = tanh(c s) / tanh(c)`. -/
def tanhScale (c : ℝ) (s : ℝ) : ℝ :=
  Real.tanh (c * s) / Real.tanh c

/-- Hyperbolic-tangent antipodal wave `f_c(t) = tanh(c τ(t)) / tanh(c)`. -/
def tanhWave (c : ℝ) (t : ℝ) : ℝ :=
  Real.tanh (c * triangleWaveReal t) / Real.tanh c

theorem tanhScale_def (c s : ℝ) : tanhScale c s = Real.tanh (c * s) / Real.tanh c := by rfl

theorem tanhWave_def (c t : ℝ) :
    tanhWave c t = Real.tanh (c * triangleWaveReal t) / Real.tanh c := by rfl

/-- For `c > 0`, `tanhScale c` (`s ↦ tanh(c s) / tanh(c)`) is an antipodal scale on `[-1, 1]`. -/
theorem isAntipodalScale_tanhScale {c : ℝ} (hc : 0 < c) : IsAntipodalScale (tanhScale c) := by
  have htc : 0 < Real.tanh c := by
    simpa [Real.tanh_zero] using strictMono_tanh hc
  refine IsAntipodalScale.mk' ?_ ?_ ?_ ?_
  · exact ((continuous_tanh.comp (continuous_const.mul continuous_id)).div_const _).continuousOn
  · intro x _ y _ hxy
    exact div_lt_div_of_pos_right (strictMono_tanh (mul_lt_mul_of_pos_left hxy hc)) htc
  · intro s _
    simp [tanhScale, mul_neg, neg_div]
  · simp [tanhScale, div_self htc.ne']

/-- For `c > 0`, `tanhWave c` (`t ↦ tanh(c τ(t)) / tanh(c)`) is an antipodal wave. -/
theorem isAntipodalWave_tanhWave {c : ℝ} (hc : 0 < c) : IsAntipodalWave (tanhWave c) :=
  ⟨tanhScale c, isAntipodalScale_tanhScale hc, fun _ ↦ rfl⟩

/-- Explicit threshold radius `ρ_α = 1 / 4 - artanh(α tanh(c)) / (4 c)` for `tanhWave c`
(`c > 0`, `0 ≤ α < 1`). -/
theorem thresholdRadius_tanhWave {c α : ℝ} (hc : 0 < c) (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    thresholdRadius (tanhWave c) α = 1 / 4 - Real.artanh (α * Real.tanh c) / (4 * c) := by
  have htc_pos : 0 < Real.tanh c := by simpa [Real.tanh_zero] using strictMono_tanh hc
  have htc_lt : Real.tanh c < 1 := Real.tanh_lt_one c
  set u : ℝ := α * Real.tanh c
  have hu0 : 0 ≤ u := mul_nonneg hα₀ htc_pos.le
  have hu_lt_tc : u < Real.tanh c := by simpa [u] using mul_lt_mul_of_pos_right hα₁ htc_pos
  have hu_mem : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hu_lt_tc.trans htc_lt⟩
  have hart_nonneg : 0 ≤ Real.artanh u := Real.artanh_nonneg hu0
  have hart_lt_c : Real.artanh u < c := by
    have h := (Real.artanh_lt_artanh_iff hu_mem ⟨Real.neg_one_lt_tanh c, htc_lt⟩).mpr hu_lt_tc
    rwa [Real.artanh_tanh] at h
  have h4c : 0 < 4 * c := by positivity
  set ρ : ℝ := 1 / 4 - Real.artanh u / (4 * c)
  have hρ_pos : 0 < ρ := by
    refine sub_pos.mpr ?_
    rw [div_lt_iff₀ h4c]
    linarith
  have hρ_le : ρ ≤ 1 / 4 := sub_le_self _ (div_nonneg hart_nonneg h4c.le)
  refine (thresholdRadius_eq_iff (isAntipodalWave_tanhWave hc) hα₀ hα₁).mpr ⟨⟨hρ_pos, hρ_le⟩, ?_⟩
  have hτ : triangleWaveReal ρ = Real.artanh u / c := by
    rw [triangleWaveReal_of_mem_Icc ⟨hρ_pos.le, by linarith⟩]
    dsimp only [ρ]
    field_simp [hc.ne']
    ring
  rw [tanhWave_def, hτ, mul_div_cancel₀ _ hc.ne', Real.tanh_artanh hu_mem,
    mul_div_cancel_right₀ α htc_pos.ne']

/-! ### Section 4: `α`-isolating frequency sets and odd-frequency antipodal symmetry -/

/-- A finite set `B ⊂ ℕ` of positive integers is `α`-isolating for `f` if `1 ∈ B`,
`S_α^+(B) = {t ∈ 𝕋 | ‖t‖ < ρ_α / max B}`, and `S_α^-(B) = ∅`. -/
def IsIsolating (f : ℝ → ℝ) (α : ℝ) (B : Finset ℕ) : Prop :=
  (∀ b ∈ B, 1 ≤ b) ∧
    1 ∈ B ∧
    posThresholdSet f α B =
      {t : UnitAddCircle | ‖t‖ < thresholdRadius f α / ((B.sup id : ℕ) : ℝ)} ∧
    negThresholdSet f α B = ∅

theorem isIsolating_def (f : ℝ → ℝ) (α : ℝ) (B : Finset ℕ) :
    IsIsolating f α B =
      ((∀ b ∈ B, 1 ≤ b) ∧
        1 ∈ B ∧
        posThresholdSet f α B =
          {t : UnitAddCircle | ‖t‖ < thresholdRadius f α / ((B.sup id : ℕ) : ℝ)} ∧
        negThresholdSet f α B = ∅) := by rfl

@[simp, grind =]
theorem isIsolating_iff {f : ℝ → ℝ} {α : ℝ} {B : Finset ℕ} :
    IsIsolating f α B ↔
      (∀ b ∈ B, 1 ≤ b) ∧
        1 ∈ B ∧
        posThresholdSet f α B =
          {t : UnitAddCircle | ‖t‖ < thresholdRadius f α / ((B.sup id : ℕ) : ℝ)} ∧
        negThresholdSet f α B = ∅ := by rfl

namespace IsIsolating

theorem one_le {f : ℝ → ℝ} {α : ℝ} {B : Finset ℕ} (hB : IsIsolating f α B) : ∀ b ∈ B, 1 ≤ b := by
  exact hB.1

theorem one_mem {f : ℝ → ℝ} {α : ℝ} {B : Finset ℕ} (hB : IsIsolating f α B) : 1 ∈ B := by
  exact hB.2.1

theorem posThresholdSet_eq {f : ℝ → ℝ} {α : ℝ} {B : Finset ℕ} (hB : IsIsolating f α B) :
    posThresholdSet f α B =
      {t : UnitAddCircle | ‖t‖ < thresholdRadius f α / ((B.sup id : ℕ) : ℝ)} := by
  exact hB.2.2.1

theorem negThresholdSet_eq {f : ℝ → ℝ} {α : ℝ} {B : Finset ℕ} (hB : IsIsolating f α B) :
    negThresholdSet f α B = ∅ := by
  exact hB.2.2.2

theorem nonempty {f : ℝ → ℝ} {α : ℝ} {B : Finset ℕ} (hB : IsIsolating f α B) : B.Nonempty :=
  ⟨1, hB.one_mem⟩

theorem one_le_sup {f : ℝ → ℝ} {α : ℝ} {B : Finset ℕ} (hB : IsIsolating f α B) :
    1 ≤ B.sup id :=
  Finset.le_sup (f := id) hB.one_mem

/-- For an `α`-isolating set `B`, `B.sup id` agrees with `B.max' hB.nonempty`. -/
theorem sup_eq_max' {f : ℝ → ℝ} {α : ℝ} {B : Finset ℕ} (hB : IsIsolating f α B) :
    B.sup id = B.max' hB.nonempty := by
  rw [Finset.max'_eq_sup', Finset.sup'_eq_sup]

/-- `Finset.max'` formulation of `IsIsolating.posThresholdSet_eq`. -/
theorem posThresholdSet_eq_max' {f : ℝ → ℝ} {α : ℝ} {B : Finset ℕ} (hB : IsIsolating f α B) :
    posThresholdSet f α B =
      {t : UnitAddCircle | ‖t‖ < thresholdRadius f α / (B.max' hB.nonempty : ℝ)} := by
  rw [← hB.sup_eq_max', hB.posThresholdSet_eq]

end IsIsolating

/-- For any `α`-isolating set `B`, the threshold probability is `P_α(B) = 2 ρ_α / max B`. -/
theorem thresholdProb_of_isIsolating {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {B : Finset ℕ} (hB : IsIsolating f α B) :
    thresholdProb f α B = 2 * thresholdRadius f α / ((B.sup id : ℕ) : ℝ) := by
  have hρ_pos : 0 < thresholdRadius f α := thresholdRadius_pos hf hα₀ hα₁
  have hρ_le : thresholdRadius f α ≤ 1 / 4 := thresholdRadius_le_quarter hf hα₀ hα₁
  have hN_ge : (1 : ℝ) ≤ ((B.sup id : ℕ) : ℝ) := by exact_mod_cast hB.one_le_sup
  set r : ℝ := thresholdRadius f α / ((B.sup id : ℕ) : ℝ)
  have hr₀ : 0 ≤ r := div_nonneg hρ_pos.le (by positivity)
  have hr₁ : r ≤ 1 / 2 := (div_le_self hρ_pos.le hN_ge).trans (by linarith)
  have hball : {t : UnitAddCircle | ‖t‖ < r} = Metric.ball (0 : UnitAddCircle) r := by
    ext t; simp [Metric.mem_ball, dist_zero_right]
  rw [thresholdProb_def, thresholdSet_def, hB.posThresholdSet_eq, hB.negThresholdSet_eq,
    union_empty, hball, volume_real_ball_unitAddCircle hr₀ hr₁, mul_div_assoc]

/-- `Finset.max'` formulation of `thresholdProb_of_isIsolating`. -/
theorem thresholdProb_of_isIsolating_max' {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {B : Finset ℕ} (hB : IsIsolating f α B) :
    thresholdProb f α B = 2 * thresholdRadius f α / (B.max' hB.nonempty : ℝ) := by
  rw [← hB.sup_eq_max', thresholdProb_of_isIsolating hf hα₀ hα₁ hB]

/-- Odd-frequency real half-period identity `f (a * (t + 1 / 2)) = -f (a * t)` for `f ∈ 𝒲`. -/
theorem apply_mul_add_half_of_odd {f : ℝ → ℝ} (hf : IsAntipodalWave f) {a : ℕ} (ha : Odd a)
    (t : ℝ) : f ((a : ℝ) * (t + 1 / 2)) = -f ((a : ℝ) * t) := by
  obtain ⟨k, rfl⟩ := ha
  have harg : ((2 * k + 1 : ℕ) : ℝ) * (t + 1 / 2) =
      ((2 * k + 1 : ℕ) : ℝ) * t + 1 / 2 + (k : ℤ) * 1 := by
    push_cast
    ring
  rw [harg, hf.periodic.int_mul k, hf.add_half]

/-- Odd-frequency torus half-turn identity `f(a • (x + 1 / 2)) = -f(a • x)` on `UnitAddCircle`. -/
theorem torusEval_nsmul_add_half_of_odd {f : ℝ → ℝ} (hf : IsAntipodalWave f) {a : ℕ} (ha : Odd a)
    (x : UnitAddCircle) :
    torusEval f (a • (x + ((1 / 2 : ℝ) : UnitAddCircle))) = -torusEval f (a • x) := by
  rw [smul_add, nsmul_half_of_odd ha, torusEval_add_half hf]

/-- When every `a ∈ A` is odd, shifting by `1 / 2` sends `S_α^+(A)` into `S_α^-(A)` iff `x` lies
in `S_α^+(A)`. -/
theorem mem_negThresholdSet_iff_add_half_mem_posThresholdSet {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    (α : ℝ) {A : Finset ℕ} (hA : ∀ a ∈ A, Odd a) (x : UnitAddCircle) :
    x + ((1 / 2 : ℝ) : UnitAddCircle) ∈ negThresholdSet f α A ↔ x ∈ posThresholdSet f α A := by
  simp only [mem_negThresholdSet_iff, mem_posThresholdSet_iff]
  refine forall₂_congr fun a ha ↦ ?_
  rw [torusEval_nsmul_add_half_of_odd hf (hA a ha), neg_lt_neg_iff]

/-- Dual pointwise equivalence: when every `a ∈ A` is odd, `x + 1 / 2 ∈ S_α^+(A)` iff
`x ∈ S_α^-(A)`. -/
theorem mem_posThresholdSet_iff_add_half_mem_negThresholdSet {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    (α : ℝ) {A : Finset ℕ} (hA : ∀ a ∈ A, Odd a) (x : UnitAddCircle) :
    x + ((1 / 2 : ℝ) : UnitAddCircle) ∈ posThresholdSet f α A ↔ x ∈ negThresholdSet f α A := by
  simp only [mem_posThresholdSet_iff, mem_negThresholdSet_iff]
  refine forall₂_congr fun a ha ↦ ?_
  rw [torusEval_nsmul_add_half_of_odd hf (hA a ha), lt_neg]

/-- When every frequency in `A` is odd, translation by `1 / 2 ∈ 𝕋` maps `S_α^+(A)` onto
`S_α^-(A)`. -/
theorem negThresholdSet_eq_vadd_half_of_forall_odd {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    (α : ℝ) {A : Finset ℕ} (hA : ∀ a ∈ A, Odd a) :
    ((1 / 2 : ℝ) : UnitAddCircle) +ᵥ posThresholdSet f α A = negThresholdSet f α A := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    dsimp only
    rw [vadd_eq_add, add_comm]
    exact (mem_negThresholdSet_iff_add_half_mem_posThresholdSet hf α hA x).mpr hx
  · intro hy
    refine ⟨y + ((1 / 2 : ℝ) : UnitAddCircle),
      (mem_posThresholdSet_iff_add_half_mem_negThresholdSet hf α hA y).mpr hy, ?_⟩
    dsimp only
    rw [vadd_eq_add, add_comm, add_assoc, ← sub_half_eq_add_half_unitAddCircle, sub_self, add_zero]

/-- Dual translation identity `1 / 2 +ᵥ S_α^-(A) = S_α^+(A)` when every `a ∈ A` is odd. -/
theorem posThresholdSet_eq_vadd_half_of_forall_odd {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    (α : ℝ) {A : Finset ℕ} (hA : ∀ a ∈ A, Odd a) :
    ((1 / 2 : ℝ) : UnitAddCircle) +ᵥ negThresholdSet f α A = posThresholdSet f α A := by
  rw [← negThresholdSet_eq_vadd_half_of_forall_odd hf α hA, vadd_vadd,
    ← sub_half_eq_add_half_unitAddCircle, sub_self, zero_vadd]

/-- Translation by `1 / 2 ∈ 𝕋` maps `S_α^+(A)` bijectively onto `S_α^-(A)` when every `a ∈ A`
is odd. -/
theorem bijOn_add_half_posThresholdSet_negThresholdSet {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    (α : ℝ) {A : Finset ℕ} (hA : ∀ a ∈ A, Odd a) :
    BijOn (fun x : UnitAddCircle ↦ x + ((1 / 2 : ℝ) : UnitAddCircle))
      (posThresholdSet f α A) (negThresholdSet f α A) := by
  refine ⟨fun x hx ↦ (mem_negThresholdSet_iff_add_half_mem_posThresholdSet hf α hA x).mpr hx,
    (add_left_injective _).injOn, fun y hy ↦ ?_⟩
  refine ⟨y + ((1 / 2 : ℝ) : UnitAddCircle),
    (mem_posThresholdSet_iff_add_half_mem_negThresholdSet hf α hA y).mpr hy, ?_⟩
  dsimp only
  rw [add_assoc, ← sub_half_eq_add_half_unitAddCircle, sub_self, add_zero]

/-- `ℝ≥0∞`-measure symmetry `m(S_α^+(A)) = m(S_α^-(A))` when every `a ∈ A` is odd. -/
theorem volume_ennreal_posThresholdSet_eq_negThresholdSet_of_forall_odd {f : ℝ → ℝ}
    (hf : IsAntipodalWave f) (α : ℝ) {A : Finset ℕ} (hA : ∀ a ∈ A, Odd a) :
    volume (posThresholdSet f α A) = volume (negThresholdSet f α A) := by
  rw [← negThresholdSet_eq_vadd_half_of_forall_odd hf α hA, measure_vadd]

/-- Normalized Lebesgue symmetry `m(S_α^+(A)) = m(S_α^-(A))` when every `a ∈ A` is odd. -/
theorem volume_posThresholdSet_eq_negThresholdSet_of_forall_odd {f : ℝ → ℝ}
    (hf : IsAntipodalWave f) (α : ℝ) {A : Finset ℕ} (hA : ∀ a ∈ A, Odd a) :
    volume.real (posThresholdSet f α A) = volume.real (negThresholdSet f α A) := by
  simp [measureReal_def, volume_ennreal_posThresholdSet_eq_negThresholdSet_of_forall_odd hf α hA]

/-- For a nonempty set `A` of odd frequencies and `0 ≤ α`, `P_α(A) = 2 m(S_α^+(A))`. -/
theorem thresholdProb_eq_two_mul_of_forall_odd {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) {A : Finset ℕ} (hne : A.Nonempty) (hodd : ∀ a ∈ A, Odd a) :
    thresholdProb f α A = 2 * volume.real (posThresholdSet f α A) := by
  rw [thresholdProb_eq_add hf hα₀ hne,
    ← volume_posThresholdSet_eq_negThresholdSet_of_forall_odd hf α hodd, two_mul]

end Papers.arxiv_2610_38135
