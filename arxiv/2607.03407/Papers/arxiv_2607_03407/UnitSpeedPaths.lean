module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Valyou, Jeremy Brandman, Sanghyun
   Lee, "Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi
   approach", arXiv:2607.03407 (v1), https://arxiv.org/abs/2607.03407v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_03407.TransportModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Piecewise-$C^1$ Arc-Length Geometric Paths

Formalization of piecewise-$C^1$ arc-length parameterized geometric paths in `ℝ²`, including
constructors for trivial, straight-line, prefix-truncated, and concatenated paths, segment heading
identities, interval integrability of the unit tangent velocity, the fundamental theorem of
calculus along a path, and the Euclidean chord-length bound from
Jonathan Valyou, Jeremy Brandman, and Sanghyun Lee,
*Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi approach*
(`arXiv:2607.03407v1`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_03407.UnitSpeedPath`: piecewise-$C^1$ arc-length path structure on
  `Ω ⊆ EuclideanSpace ℝ (Fin 2)` with parameter interval `[0, len]`, heading angle `angle`, and
  finite breakpoint set `breaks`.
- `Papers.arxiv_2607_03407.UnitSpeedPath.trivial`: constant zero-length path (`_len`, `_curve`,
  `_angle`, `_breaks`, `_start`, `_endpoint`).
- `Papers.arxiv_2607_03407.UnitSpeedPath.straightAngle`,
  `Papers.arxiv_2607_03407.UnitSpeedPath.polarUnitVec_straightAngle`,
  `Papers.arxiv_2607_03407.UnitSpeedPath.straightAngle_sub_smul_polarUnitVec`,
  `Papers.arxiv_2607_03407.UnitSpeedPath.straight`: straight-line arc-length path (`_len`,
  `_curve`, `_angle`, `_breaks`, `_start`, `_endpoint`, `_sub_smul_len`, `_sub_smul_curve`).
- `Papers.arxiv_2607_03407.UnitSpeedPath.take`: prefix truncation (`_len`, `_curve`, `_angle`,
  `_breaks`, `_start`, `_endpoint`).
- `Papers.arxiv_2607_03407.UnitSpeedPath.concat`: concatenation of compatible paths (`_len`,
  `_curve_left`, `_curve_right`, `_curve_add`, `_angle_left`, `_angle_right`, `_breaks`, `_start`,
  `_endpoint`).
- `Papers.arxiv_2607_03407.UnitSpeedPath.aestronglyMeasurable_of_continuousAt_off_finset`,
  `Papers.arxiv_2607_03407.UnitSpeedPath.intervalIntegrable_polarUnitVec`,
  `Papers.arxiv_2607_03407.UnitSpeedPath.integral_polarUnitVec_eq_sub`,
  `Papers.arxiv_2607_03407.UnitSpeedPath.norm_sub_le_len`: measurability off a finite set,
  interval integrability of the tangent vector, tangent FTC, and chord-length bound.

## Source correspondence

Anchored to `SpringerJournal/revision_v1_nocolor_nocomments.tex`
(`arXiv:2607.03407v1`): geometric admissible paths and arc-length parameterization underlying
Sections 2.3–2.5 (`\label{sec:mrt}`, `\eqref{eqn:unc-hj}`).

## Formalization Notes

None.
-/

public section

open InnerProductSpace ProbabilityTheory

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2607_03407

/-- A piecewise-$C^1$ arc-length parameterized path in `Ω ⊆ EuclideanSpace ℝ (Fin 2)` with
parameter interval `[0, len]`, heading angle `angle`, and finite breakpoint set `breaks`. -/
@[ext]
structure UnitSpeedPath (Ω : Set (EuclideanSpace ℝ (Fin 2))) where
  /-- Arc length of the path. -/
  len : ℝ
  /-- Nonnegativity of the arc length. -/
  len_nonneg : 0 ≤ len
  /-- Spatial curve parameterized by arc length on `[0, len]`. -/
  curve : ℝ → EuclideanSpace ℝ (Fin 2)
  /-- Heading angle along the curve. -/
  angle : ℝ → ℝ
  /-- Continuity of `curve` on `[0, len]`. -/
  continuousOn_curve : ContinuousOn curve (Icc 0 len)
  /-- Domain containment along `[0, len]`. -/
  mem_domain : ∀ s ∈ Icc 0 len, curve s ∈ Ω
  /-- Finite set of interior parameter breakpoints. -/
  breaks : Finset ℝ
  /-- Unit-speed tangent condition `curve'(s) = polarUnitVec (angle s)` off `breaks`. -/
  hasDerivAt_off_breaks :
    ∀ s ∈ Ioo 0 len \ (breaks : Set ℝ), HasDerivAt curve (polarUnitVec (angle s)) s
  /-- Continuity of `angle` off `breaks`. -/
  continuousAt_angle_off_breaks :
    ∀ s ∈ Ioo 0 len \ (breaks : Set ℝ), ContinuousAt angle s

namespace UnitSpeedPath

section Constructors

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Constant zero-length `Papers.arxiv_2607_03407.UnitSpeedPath` at a point `x ∈ Ω`. -/
noncomputable def trivial (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Ω) : UnitSpeedPath Ω where
  len := 0
  len_nonneg := le_rfl
  curve _ := x
  angle _ := 0
  continuousOn_curve := continuousOn_const
  mem_domain _ _ := hx
  breaks := ∅
  hasDerivAt_off_breaks s hs := by simp at hs
  continuousAt_angle_off_breaks s hs := by simp at hs

/-- Arc length of `Papers.arxiv_2607_03407.UnitSpeedPath.trivial` is `0`. -/
@[simp, grind =]
lemma trivial_len (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Ω) :
    (trivial x hx).len = 0 := by rfl

/-- Spatial curve of `Papers.arxiv_2607_03407.UnitSpeedPath.trivial` is constant `x`. -/
@[simp, grind =]
lemma trivial_curve (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Ω) (s : ℝ) :
    (trivial x hx).curve s = x := by rfl

/-- Heading angle of `Papers.arxiv_2607_03407.UnitSpeedPath.trivial` is constant `0`. -/
@[simp, grind =]
lemma trivial_angle (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Ω) (s : ℝ) :
    (trivial x hx).angle s = 0 := by rfl

/-- Breakpoint set of `Papers.arxiv_2607_03407.UnitSpeedPath.trivial` is empty. -/
@[simp, grind =]
lemma trivial_breaks (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Ω) :
    (trivial x hx).breaks = ∅ := by rfl

/-- Starting point of `Papers.arxiv_2607_03407.UnitSpeedPath.trivial` is `x`. -/
@[grind =]
lemma trivial_start (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Ω) :
    (trivial x hx).curve 0 = x := by rfl

/-- Endpoint of `Papers.arxiv_2607_03407.UnitSpeedPath.trivial` is `x`. -/
lemma trivial_endpoint (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Ω) :
    (trivial x hx).curve (trivial x hx).len = x := by rfl

/-- Heading angle from `x₀` to `x₁` (chosen as `0` when `x₁ = x₀`). -/
noncomputable def straightAngle (x₀ x₁ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if h : x₁ = x₀ then 0
  else
    have hu : ‖‖x₁ - x₀‖⁻¹ • (x₁ - x₀)‖ = 1 := by
      have hpos : 0 < ‖x₁ - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    (exists_polarUnitVec_eq_of_norm_eq_one hu).choose

/-- Unit direction vector of `Papers.arxiv_2607_03407.UnitSpeedPath.straightAngle x₀ x₁` when
`x₁ ≠ x₀`. -/
lemma polarUnitVec_straightAngle {x₀ x₁ : EuclideanSpace ℝ (Fin 2)} (h : x₁ ≠ x₀) :
    polarUnitVec (straightAngle x₀ x₁) = ‖x₁ - x₀‖⁻¹ • (x₁ - x₀) := by
  have hpos : 0 < ‖x₁ - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hu : ‖‖x₁ - x₀‖⁻¹ • (x₁ - x₀)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  rw [straightAngle, dite_eq_right h]
  exact (exists_polarUnitVec_eq_of_norm_eq_one hu).choose_spec.2

/-- Moving backward from `x` along `polarUnitVec θ` by `δ > 0` yields a straight heading angle whose
unit direction equals `polarUnitVec θ`. -/
lemma straightAngle_sub_smul_polarUnitVec (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    polarUnitVec (straightAngle (x - δ • polarUnitVec θ) x) = polarUnitVec θ := by
  have hdiff : x - (x - δ • polarUnitVec θ) = δ • polarUnitVec θ :=
    sub_sub_cancel x (δ • polarUnitVec θ)
  have hnorm : ‖δ • polarUnitVec θ‖ = δ := by
    rw [norm_smul, Real.norm_of_nonneg hδ.le, norm_polarUnitVec, mul_one]
  have hne : x ≠ x - δ • polarUnitVec θ := sub_ne_zero.mp (by
    intro h0
    have hn : ‖x - (x - δ • polarUnitVec θ)‖ = 0 := by rw [h0, norm_zero]
    rw [hdiff, hnorm] at hn
    exact hδ.ne' hn)
  rw [polarUnitVec_straightAngle hne, hdiff, hnorm, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]

/-- Straight-line arc-length `Papers.arxiv_2607_03407.UnitSpeedPath` from `x₀` to `x₁` when
`segment ℝ x₀ x₁ ⊆ Ω`. -/
noncomputable def straight (x₀ x₁ : EuclideanSpace ℝ (Fin 2))
    (hseg : segment ℝ x₀ x₁ ⊆ Ω) : UnitSpeedPath Ω where
  len := ‖x₁ - x₀‖
  len_nonneg := norm_nonneg _
  curve s := x₀ + (s / ‖x₁ - x₀‖) • (x₁ - x₀)
  angle _ := straightAngle x₀ x₁
  continuousOn_curve :=
    (continuous_const.add ((continuous_id.div_const _).smul continuous_const)).continuousOn
  mem_domain s hs := by
    apply hseg
    rw [segment_eq_image_lineMap]
    refine ⟨s / ‖x₁ - x₀‖, ?_, by
      simp only [AffineMap.lineMap_apply_module, smul_sub, sub_smul, one_smul]
      abel⟩
    by_cases h0 : ‖x₁ - x₀‖ = 0
    · simp [h0]
    · have hpos : 0 < ‖x₁ - x₀‖ := (norm_nonneg _).lt_of_ne' h0
      exact ⟨div_nonneg hs.1 hpos.le, (div_le_one hpos).mpr hs.2⟩
  breaks := ∅
  hasDerivAt_off_breaks s hs := by
    have hlen_pos : 0 < ‖x₁ - x₀‖ := hs.1.1.trans hs.1.2
    have hne : x₁ ≠ x₀ := fun heq ↦ by
      rw [heq, sub_self, norm_zero] at hlen_pos
      exact lt_irrefl 0 hlen_pos
    rw [show (fun σ : ℝ ↦ x₀ + (σ / ‖x₁ - x₀‖) • (x₁ - x₀)) =
        fun σ : ℝ ↦ x₀ + σ • polarUnitVec (straightAngle x₀ x₁) by
      ext σ i
      rw [polarUnitVec_straightAngle hne, smul_smul, div_eq_mul_inv]]
    simpa only [one_smul] using
      ((hasDerivAt_id' s).smul_const (polarUnitVec (straightAngle x₀ x₁))).const_add x₀
  continuousAt_angle_off_breaks _ _ := continuousAt_const

/-- Arc length of `Papers.arxiv_2607_03407.UnitSpeedPath.straight` is `‖x₁ - x₀‖`. -/
@[simp, grind =]
lemma straight_len (x₀ x₁ : EuclideanSpace ℝ (Fin 2)) (hseg : segment ℝ x₀ x₁ ⊆ Ω) :
    (straight x₀ x₁ hseg).len = ‖x₁ - x₀‖ := by rfl

/-- Spatial curve evaluation for `Papers.arxiv_2607_03407.UnitSpeedPath.straight`. -/
lemma straight_curve (x₀ x₁ : EuclideanSpace ℝ (Fin 2)) (hseg : segment ℝ x₀ x₁ ⊆ Ω) (s : ℝ) :
    (straight x₀ x₁ hseg).curve s = x₀ + (s / ‖x₁ - x₀‖) • (x₁ - x₀) := by rfl

/-- Heading angle of `Papers.arxiv_2607_03407.UnitSpeedPath.straight` equals
`Papers.arxiv_2607_03407.UnitSpeedPath.straightAngle`. -/
@[simp, grind =]
lemma straight_angle (x₀ x₁ : EuclideanSpace ℝ (Fin 2)) (hseg : segment ℝ x₀ x₁ ⊆ Ω) (s : ℝ) :
    (straight x₀ x₁ hseg).angle s = straightAngle x₀ x₁ := by rfl

/-- Breakpoint set of `Papers.arxiv_2607_03407.UnitSpeedPath.straight` is empty. -/
@[simp, grind =]
lemma straight_breaks (x₀ x₁ : EuclideanSpace ℝ (Fin 2)) (hseg : segment ℝ x₀ x₁ ⊆ Ω) :
    (straight x₀ x₁ hseg).breaks = ∅ := by rfl

/-- Starting point of `Papers.arxiv_2607_03407.UnitSpeedPath.straight` is `x₀`. -/
@[simp, grind =]
lemma straight_start (x₀ x₁ : EuclideanSpace ℝ (Fin 2)) (hseg : segment ℝ x₀ x₁ ⊆ Ω) :
    (straight x₀ x₁ hseg).curve 0 = x₀ := by
  simp [straight_curve]

/-- Endpoint of `Papers.arxiv_2607_03407.UnitSpeedPath.straight` is `x₁`. -/
lemma straight_endpoint (x₀ x₁ : EuclideanSpace ℝ (Fin 2)) (hseg : segment ℝ x₀ x₁ ⊆ Ω) :
    (straight x₀ x₁ hseg).curve (straight x₀ x₁ hseg).len = x₁ := by
  rw [straight_len, straight_curve]
  by_cases h : x₁ = x₀
  · simp [h]
  · rw [div_self (norm_pos_iff.mpr (sub_ne_zero.mpr h)).ne', one_smul, add_sub_cancel]

/-- Length of the straight path from `x - δ • polarUnitVec θ` to `x` for `0 ≤ δ`. -/
lemma straight_sub_smul_len (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hseg : segment ℝ (x - δ • polarUnitVec θ) x ⊆ Ω) :
    (straight (x - δ • polarUnitVec θ) x hseg).len = δ := by
  rw [straight_len, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hδ, norm_polarUnitVec, mul_one]

/-- Curve formula for the straight path from `x - δ • polarUnitVec θ` to `x` for `0 < δ`. -/
lemma straight_sub_smul_curve (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hseg : segment ℝ (x - δ • polarUnitVec θ) x ⊆ Ω) (s : ℝ) :
    (straight (x - δ • polarUnitVec θ) x hseg).curve s = x - (δ - s) • polarUnitVec θ := by
  rw [straight_curve, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hδ.le, norm_polarUnitVec,
    mul_one, smul_smul, div_mul_cancel₀ _ hδ.ne', sub_smul, sub_eq_add_neg, sub_eq_add_neg]
  abel

/-- Prefix truncation of `γ` on `[0, t]` for `0 ≤ t ≤ γ.len`. -/
noncomputable def take (γ : UnitSpeedPath Ω) (t : ℝ) (ht₀ : 0 ≤ t) (htlen : t ≤ γ.len) :
    UnitSpeedPath Ω where
  len := t
  len_nonneg := ht₀
  curve := γ.curve
  angle := γ.angle
  continuousOn_curve := γ.continuousOn_curve.mono (Icc_subset_Icc_right htlen)
  mem_domain s hs := γ.mem_domain s ⟨hs.1, hs.2.trans htlen⟩
  breaks := γ.breaks
  hasDerivAt_off_breaks s hs :=
    γ.hasDerivAt_off_breaks s ⟨⟨hs.1.1, hs.1.2.trans_le htlen⟩, hs.2⟩
  continuousAt_angle_off_breaks s hs :=
    γ.continuousAt_angle_off_breaks s ⟨⟨hs.1.1, hs.1.2.trans_le htlen⟩, hs.2⟩

/-- Arc length of a truncated path `γ.take t ht₀ htlen` is `t`. -/
@[simp, grind =]
lemma take_len (γ : UnitSpeedPath Ω) (t : ℝ) (ht₀ : 0 ≤ t) (htlen : t ≤ γ.len) :
    (γ.take t ht₀ htlen).len = t := by rfl

/-- Spatial curve of a truncated path `γ.take t ht₀ htlen` agrees with `γ.curve`. -/
@[simp, grind =]
lemma take_curve (γ : UnitSpeedPath Ω) (t : ℝ) (ht₀ : 0 ≤ t) (htlen : t ≤ γ.len) (s : ℝ) :
    (γ.take t ht₀ htlen).curve s = γ.curve s := by rfl

/-- Heading angle of a truncated path `γ.take t ht₀ htlen` agrees with `γ.angle`. -/
@[simp, grind =]
lemma take_angle (γ : UnitSpeedPath Ω) (t : ℝ) (ht₀ : 0 ≤ t) (htlen : t ≤ γ.len) (s : ℝ) :
    (γ.take t ht₀ htlen).angle s = γ.angle s := by rfl

/-- Breakpoint set of a truncated path `γ.take t ht₀ htlen` equals `γ.breaks`. -/
@[simp, grind =]
lemma take_breaks (γ : UnitSpeedPath Ω) (t : ℝ) (ht₀ : 0 ≤ t) (htlen : t ≤ γ.len) :
    (γ.take t ht₀ htlen).breaks = γ.breaks := by rfl

/-- Starting point of a truncated path `γ.take t ht₀ htlen` equals `γ.curve 0`. -/
@[grind =]
lemma take_start (γ : UnitSpeedPath Ω) (t : ℝ) (ht₀ : 0 ≤ t) (htlen : t ≤ γ.len) :
    (γ.take t ht₀ htlen).curve 0 = γ.curve 0 := by rfl

/-- Endpoint of a truncated path `γ.take t ht₀ htlen` equals `γ.curve t`. -/
lemma take_endpoint (γ : UnitSpeedPath Ω) (t : ℝ) (ht₀ : 0 ≤ t) (htlen : t ≤ γ.len) :
    (γ.take t ht₀ htlen).curve (γ.take t ht₀ htlen).len = γ.curve t := by rfl

private lemma concat_left_notMem {γ₁ : UnitSpeedPath Ω} {B : Finset ℝ} {s : ℝ}
    (hnot : s ∉ ((insert γ₁.len (γ₁.breaks ∪ B) : Finset ℝ) : Set ℝ)) :
    s ∉ (γ₁.breaks : Set ℝ) := by
  classical
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union, not_or] at hnot
  exact hnot.2.1

private lemma concat_right_mem {γ₁ γ₂ : UnitSpeedPath Ω} {s : ℝ}
    (hs : s ∈ Ioo 0 (γ₁.len + γ₂.len)) (hgt : γ₁.len < s)
    (hnot : s ∉ ((insert γ₁.len (γ₁.breaks ∪ γ₂.breaks.image (fun t ↦ γ₁.len + t)) :
      Finset ℝ) : Set ℝ)) :
    s - γ₁.len ∈ Ioo 0 γ₂.len \ (γ₂.breaks : Set ℝ) := by
  classical
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finset.mem_image, not_or,
    not_exists, not_and] at hnot
  exact ⟨⟨sub_pos.mpr hgt, sub_lt_iff_lt_add'.mpr hs.2⟩,
    fun hbr ↦ hnot.2.2 (s - γ₁.len) hbr (add_sub_cancel γ₁.len s)⟩

/-- Concatenation of two matching paths `γ₁` and `γ₂` satisfying
`γ₁.curve γ₁.len = γ₂.curve 0`. -/
noncomputable def concat (γ₁ γ₂ : UnitSpeedPath Ω) (hjoin : γ₁.curve γ₁.len = γ₂.curve 0) :
    UnitSpeedPath Ω := by
  classical
  exact
    { len := γ₁.len + γ₂.len
      len_nonneg := add_nonneg γ₁.len_nonneg γ₂.len_nonneg
      curve := fun s ↦ if s ≤ γ₁.len then γ₁.curve s else γ₂.curve (s - γ₁.len)
      angle := fun s ↦ if s ≤ γ₁.len then γ₁.angle s else γ₂.angle (s - γ₁.len)
      continuousOn_curve := by
        have hc1 : ContinuousOn
            (fun s ↦ if s ≤ γ₁.len then γ₁.curve s else γ₂.curve (s - γ₁.len))
            (Icc 0 γ₁.len) := γ₁.continuousOn_curve.congr fun s hs ↦ by simp [hs.2]
        have hc2 : ContinuousOn
            (fun s ↦ if s ≤ γ₁.len then γ₁.curve s else γ₂.curve (s - γ₁.len))
            (Icc γ₁.len (γ₁.len + γ₂.len)) := by
          refine (γ₂.continuousOn_curve.comp (continuous_id.sub continuous_const).continuousOn
            fun s (hs : s ∈ Icc γ₁.len (γ₁.len + γ₂.len)) ↦
              ⟨sub_nonneg.mpr hs.1, sub_le_iff_le_add'.mpr hs.2⟩).congr fun s hs ↦ ?_
          rcases hs.1.eq_or_lt with rfl | hgt
          · simp [hjoin]
          · simp [not_le.mpr hgt]
        rw [← Icc_union_Icc_eq_Icc γ₁.len_nonneg (le_add_of_nonneg_right γ₂.len_nonneg)]
        exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
      mem_domain s hs := by
        by_cases hle : s ≤ γ₁.len
        · simpa [hle] using γ₁.mem_domain s ⟨hs.1, hle⟩
        · simpa [hle] using γ₂.mem_domain (s - γ₁.len)
            ⟨sub_nonneg.mpr (not_le.mp hle).le, sub_le_iff_le_add'.mpr hs.2⟩
      breaks := insert γ₁.len (γ₁.breaks ∪ γ₂.breaks.image (fun t ↦ γ₁.len + t))
      hasDerivAt_off_breaks s hs := by
        rcases lt_trichotomy s γ₁.len with hlt | heq | hgt
        · simpa [hlt.le] using (γ₁.hasDerivAt_off_breaks s ⟨⟨hs.1.1, hlt⟩,
            concat_left_notMem hs.2⟩).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun u hu ↦ by simp [hu.le])
        · have h2 := hs.2
          simp only [Finset.mem_coe, Finset.mem_insert, not_or] at h2
          exact absurd heq h2.1
        · have hd2 := γ₂.hasDerivAt_off_breaks (s - γ₁.len) (concat_right_mem hs.1 hgt hs.2)
          simpa [not_le.mpr hgt] using (by
            simpa only [Function.comp_def, one_smul] using
              hd2.scomp s ((hasDerivAt_id' s).sub_const γ₁.len) :
            HasDerivAt (fun u ↦ γ₂.curve (u - γ₁.len))
              (polarUnitVec (γ₂.angle (s - γ₁.len))) s).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun u hu ↦ by simp [not_le.mpr hu])
      continuousAt_angle_off_breaks s hs := by
        rcases lt_trichotomy s γ₁.len with hlt | heq | hgt
        · exact (γ₁.continuousAt_angle_off_breaks s ⟨⟨hs.1.1, hlt⟩,
            concat_left_notMem hs.2⟩).congr
            (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun u hu ↦ by simp [hu.le])
        · have h2 := hs.2
          simp only [Finset.mem_coe, Finset.mem_insert, not_or] at h2
          exact absurd heq h2.1
        · have hc2 := γ₂.continuousAt_angle_off_breaks (s - γ₁.len)
            (concat_right_mem hs.1 hgt hs.2)
          exact (ContinuousAt.comp (g := γ₂.angle) (f := fun u : ℝ ↦ u - γ₁.len) hc2
            (by fun_prop)).congr
            (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun u hu ↦ by simp [not_le.mpr hu]) }

/-- Arc length of a concatenated path `γ₁.concat γ₂ hjoin` is `γ₁.len + γ₂.len`. -/
@[simp, grind =]
lemma concat_len (γ₁ γ₂ : UnitSpeedPath Ω) (hjoin : γ₁.curve γ₁.len = γ₂.curve 0) :
    (γ₁.concat γ₂ hjoin).len = γ₁.len + γ₂.len := by rfl

/-- Left-prefix evaluation of `(γ₁.concat γ₂ hjoin).curve` for `s ≤ γ₁.len`. -/
lemma concat_curve_left (γ₁ γ₂ : UnitSpeedPath Ω) (hjoin : γ₁.curve γ₁.len = γ₂.curve 0)
    {s : ℝ} (hs : s ≤ γ₁.len) : (γ₁.concat γ₂ hjoin).curve s = γ₁.curve s := by
  change (if s ≤ γ₁.len then γ₁.curve s else γ₂.curve (s - γ₁.len)) = γ₁.curve s
  simp [hs]

/-- Right-suffix evaluation of `(γ₁.concat γ₂ hjoin).curve` for `γ₁.len ≤ s`. -/
lemma concat_curve_right (γ₁ γ₂ : UnitSpeedPath Ω) (hjoin : γ₁.curve γ₁.len = γ₂.curve 0)
    {s : ℝ} (hs : γ₁.len ≤ s) : (γ₁.concat γ₂ hjoin).curve s = γ₂.curve (s - γ₁.len) := by
  change (if s ≤ γ₁.len then γ₁.curve s else γ₂.curve (s - γ₁.len)) = γ₂.curve (s - γ₁.len)
  rcases hs.eq_or_lt with rfl | hgt
  · simp [hjoin]
  · simp [not_le.mpr hgt]

/-- Shifted right-suffix evaluation `(γ₁.concat γ₂ hjoin).curve (γ₁.len + s) = γ₂.curve s` for
`0 ≤ s`. -/
lemma concat_curve_add (γ₁ γ₂ : UnitSpeedPath Ω) (hjoin : γ₁.curve γ₁.len = γ₂.curve 0)
    {s : ℝ} (hs : 0 ≤ s) : (γ₁.concat γ₂ hjoin).curve (γ₁.len + s) = γ₂.curve s := by
  rw [concat_curve_right γ₁ γ₂ hjoin (le_add_of_nonneg_right hs), add_sub_cancel_left]

/-- Left-prefix evaluation of `(γ₁.concat γ₂ hjoin).angle` for `s ≤ γ₁.len`. -/
lemma concat_angle_left (γ₁ γ₂ : UnitSpeedPath Ω) (hjoin : γ₁.curve γ₁.len = γ₂.curve 0)
    {s : ℝ} (hs : s ≤ γ₁.len) : (γ₁.concat γ₂ hjoin).angle s = γ₁.angle s := by
  change (if s ≤ γ₁.len then γ₁.angle s else γ₂.angle (s - γ₁.len)) = γ₁.angle s
  simp [hs]

/-- Right-suffix evaluation of `(γ₁.concat γ₂ hjoin).angle` for `γ₁.len < s`. -/
lemma concat_angle_right (γ₁ γ₂ : UnitSpeedPath Ω) (hjoin : γ₁.curve γ₁.len = γ₂.curve 0)
    {s : ℝ} (hs : γ₁.len < s) : (γ₁.concat γ₂ hjoin).angle s = γ₂.angle (s - γ₁.len) := by
  change (if s ≤ γ₁.len then γ₁.angle s else γ₂.angle (s - γ₁.len)) = γ₂.angle (s - γ₁.len)
  simp [not_le.mpr hs]

/-- Breakpoint set of a concatenated path `γ₁.concat γ₂ hjoin`. -/
lemma concat_breaks (γ₁ γ₂ : UnitSpeedPath Ω) (hjoin : γ₁.curve γ₁.len = γ₂.curve 0) :
    (γ₁.concat γ₂ hjoin).breaks =
      insert γ₁.len (γ₁.breaks ∪ γ₂.breaks.image (fun t ↦ γ₁.len + t)) := by rfl

/-- Starting point of a concatenated path `γ₁.concat γ₂ hjoin` equals `γ₁.curve 0`. -/
@[simp, grind =]
lemma concat_start (γ₁ γ₂ : UnitSpeedPath Ω) (hjoin : γ₁.curve γ₁.len = γ₂.curve 0) :
    (γ₁.concat γ₂ hjoin).curve 0 = γ₁.curve 0 :=
  concat_curve_left γ₁ γ₂ hjoin γ₁.len_nonneg

/-- Endpoint of a concatenated path `γ₁.concat γ₂ hjoin` equals `γ₂.curve γ₂.len`. -/
lemma concat_endpoint (γ₁ γ₂ : UnitSpeedPath Ω) (hjoin : γ₁.curve γ₁.len = γ₂.curve 0) :
    (γ₁.concat γ₂ hjoin).curve (γ₁.concat γ₂ hjoin).len = γ₂.curve γ₂.len := by
  rw [concat_len, concat_curve_add γ₁ γ₂ hjoin γ₂.len_nonneg]

end Constructors

section PathIntegral

/-- A function `g : ℝ → E` that is continuous at every point of `Ioo a b \ B` for a finite set
`B : Finset ℝ` is `AEStronglyMeasurable` with respect to `volume.restrict (Icc a b)`. -/
lemma aestronglyMeasurable_of_continuousAt_off_finset
    {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {a b : ℝ}
    (B : Finset ℝ) (hg : ∀ s ∈ Ioo a b \ (B : Set ℝ), ContinuousAt g s) :
    AEStronglyMeasurable g (volume.restrict (Icc a b)) := by
  let U : Set ℝ := Ioo a b \ (B : Set ℝ)
  have hU_meas : AEStronglyMeasurable g (volume.restrict U) :=
    (continuousOn_of_forall_continuousAt hg).aestronglyMeasurable
      (isOpen_Ioo.sdiff B.finite_toSet.isClosed).measurableSet
  have hdiff_null : volume (Icc a b \ U) = 0 :=
    measure_mono_null (fun s hs ↦ by
      by_cases hsB : s ∈ (B : Set ℝ)
      · exact Or.inl hsB
      · right
        rcases hs.1.1.eq_or_lt with rfl | ha
        · exact Or.inl rfl
        · rcases hs.1.2.eq_or_lt with rfl | hb
          · exact Or.inr rfl
          · exact absurd ⟨⟨ha, hb⟩, hsB⟩ hs.2)
      ((B.finite_toSet.union (Set.toFinite {a, b})).countable.measure_zero volume)
  have h_ae : (U : Set ℝ) =ᵐ[volume] Icc a b := by
    rw [MeasureTheory.ae_eq_set]
    exact ⟨measure_mono_null
      (Set.sdiff_eq_empty.mpr (Set.sdiff_subset.trans Ioo_subset_Icc_self)).subset (by simp),
      hdiff_null⟩
  rwa [← Measure.restrict_congr_set h_ae]

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- The unit tangent velocity `s ↦ polarUnitVec (γ.angle s)` is interval integrable on
`[0, γ.len]`. -/
theorem intervalIntegrable_polarUnitVec (γ : UnitSpeedPath Ω) :
    IntervalIntegrable (fun s ↦ polarUnitVec (γ.angle s)) volume 0 γ.len := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le γ.len_nonneg]
  have hmeas := aestronglyMeasurable_of_continuousAt_off_finset γ.breaks
    fun s hs ↦ continuous_polarUnitVec.continuousAt.comp (γ.continuousAt_angle_off_breaks s hs)
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
  filter_upwards with s
  rw [norm_polarUnitVec]

/-- Fundamental theorem of calculus along a piecewise-$C^1$
`Papers.arxiv_2607_03407.UnitSpeedPath`:
`∫ s in 0..γ.len, polarUnitVec (γ.angle s) = γ.curve γ.len - γ.curve 0`. -/
theorem integral_polarUnitVec_eq_sub (γ : UnitSpeedPath Ω) :
    ∫ s in (0 : ℝ)..γ.len, polarUnitVec (γ.angle s) = γ.curve γ.len - γ.curve 0 := by
  refine integral_eq_of_hasDerivAt_off_countable γ.curve (fun s ↦ polarUnitVec (γ.angle s))
    γ.breaks.countable_toSet (by simpa only [uIcc_of_le γ.len_nonneg] using γ.continuousOn_curve)
    ?_ γ.intervalIntegrable_polarUnitVec
  intro s hs
  rw [min_eq_left γ.len_nonneg, max_eq_right γ.len_nonneg] at hs
  exact γ.hasDerivAt_off_breaks s hs

/-- Arc-length distance bound: the Euclidean chord length between endpoints of a
`Papers.arxiv_2607_03407.UnitSpeedPath` does not exceed its arc length `γ.len`. -/
theorem norm_sub_le_len (γ : UnitSpeedPath Ω) : ‖γ.curve γ.len - γ.curve 0‖ ≤ γ.len := by
  rw [← γ.integral_polarUnitVec_eq_sub]
  have hle := intervalIntegral.norm_integral_le_of_norm_le γ.len_nonneg
    (Eventually.of_forall fun s _ ↦ (norm_polarUnitVec (γ.angle s)).le)
    (intervalIntegrable_const (μ := volume))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] using hle

end PathIntegral

end UnitSpeedPath

end Papers.arxiv_2607_03407
