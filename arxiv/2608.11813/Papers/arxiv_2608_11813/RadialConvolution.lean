module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung-Soo Byun, Yong-Woo Lee, Eui Yoo,
   "Confinement transitions in half-space constrained Riesz gases", arXiv:2608.11813 (v1),
   https://arxiv.org/abs/2608.11813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.MeasureTheory.Integral.SphereSlice
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Radial Convolution Monotonicity (Lemma 4.2)

Formalizes Lemma 4.2 (`lem:convolution`) of *Confinement transitions in half-space constrained
Riesz gases* (`arXiv:2608.11813v1`): the convolution of two measurable, radially symmetric,
radially non-increasing functions on `ℝ^d` is radially symmetric and radially non-increasing.

The proof uses orthogonal invariance via Householder reflections (`Submodule.reflection`),
coordinate slicing (`MeasureTheory.euclideanSpaceSuccEquiv`) into 1D intervals, nullity of spheres
(`Measure.addHaar_sphere`), and the two-function layer-cake formula
(`TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter`).

## Main declarations

- `Papers.«arxiv-2608.11813».IsRadiallySymmetric`, `Papers.«arxiv-2608.11813».IsRadiallyAntitone`:
  radial symmetry and radial non-increasing predicates on `EuclideanSpace ℝ (Fin d)`.
- `Papers.«arxiv-2608.11813».volume_ball_inter_ball_symm`,
  `Papers.«arxiv-2608.11813».volume_ball_inter_ball_antitone`,
  `Papers.«arxiv-2608.11813».volume_closedBall_inter_closedBall_antitone`,
  `Papers.«arxiv-2608.11813».volume_sub_preimage_inter_antitone`: ball and superlevel-set
  intersection volume monotonicity.
- `Papers.«arxiv-2608.11813».lintegral_radialConvolution_symm`,
  `Papers.«arxiv-2608.11813».lintegral_radialConvolution_antitone`,
  `Papers.«arxiv-2608.11813».lintegral_radialConvolution_le_zero`: extended nonnegative (`ℝ≥0∞`)
  radial convolution monotonicity.
- `Papers.«arxiv-2608.11813».lem_convolution`,
  `Papers.«arxiv-2608.11813».lem_convolution_radial_symm`,
  `Papers.«arxiv-2608.11813».lem_convolution_radial_antitone`,
  `Papers.«arxiv-2608.11813».lem_convolution_le_zero`: Lemma 4.2 (`lem:convolution`).
- `Papers.«arxiv-2608.11813».integrable_radialConvolution`,
  `Papers.«arxiv-2608.11813».integral_radialConvolution_symm`,
  `Papers.«arxiv-2608.11813».integral_radialConvolution_antitone`,
  `Papers.«arxiv-2608.11813».integral_radialConvolution_le_zero`: Bochner integral corollaries.

## Source correspondence

- `main.tex` (`arXiv:2608.11813v1`):
  Lemma 4.2 (`\label{lem:convolution}`, lines 1583–1594).
-/

public section

namespace Papers.arxiv_2608_11813

open MeasureTheory Set Metric
open scoped ENNReal

/-! ### Section 1: Radial symmetry and radial monotonicity predicates -/

/-- A function on `ℝ^d` is radially symmetric if its value depends only on the Euclidean norm. -/
def IsRadiallySymmetric {d : ℕ} {β : Type*} (φ : EuclideanSpace ℝ (Fin d) → β) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ = ‖y‖ → φ x = φ y

/-- Definitional characterization of `IsRadiallySymmetric`. -/
theorem isRadiallySymmetric_iff {d : ℕ} {β : Type*} (φ : EuclideanSpace ℝ (Fin d) → β) :
    IsRadiallySymmetric φ ↔ ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ = ‖y‖ → φ x = φ y :=
  Iff.rfl

/-- Constant functions are radially symmetric. -/
@[simp]
theorem isRadiallySymmetric_const {d : ℕ} {β : Type*} (c : β) :
    IsRadiallySymmetric (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) :=
  fun _ _ _ ↦ rfl

/-- Applying radial symmetry to vectors of equal norm. -/
theorem IsRadiallySymmetric.eq_of_norm_eq {d : ℕ} {β : Type*} {φ : EuclideanSpace ℝ (Fin d) → β}
    (hφ : IsRadiallySymmetric φ) {x y : EuclideanSpace ℝ (Fin d)} (h : ‖x‖ = ‖y‖) : φ x = φ y :=
  hφ x y h

/-- Radially symmetric functions are even: `φ (-x) = φ x`. -/
theorem IsRadiallySymmetric.neg {d : ℕ} {β : Type*} {φ : EuclideanSpace ℝ (Fin d) → β}
    (hφ : IsRadiallySymmetric φ) (x : EuclideanSpace ℝ (Fin d)) : φ (-x) = φ x :=
  hφ (-x) x (norm_neg x)

/-- Post-composition preserves radial symmetry. -/
theorem IsRadiallySymmetric.comp {d : ℕ} {β γ : Type*} {φ : EuclideanSpace ℝ (Fin d) → β}
    (hφ : IsRadiallySymmetric φ) (g : β → γ) : IsRadiallySymmetric (g ∘ φ) :=
  fun x y h ↦ congrArg g (hφ x y h)

/-- A function on `ℝ^d` is radially non-increasing if `‖x‖ ≤ ‖y‖` implies `φ y ≤ φ x`. -/
def IsRadiallyAntitone {d : ℕ} {β : Type*} [LE β] (φ : EuclideanSpace ℝ (Fin d) → β) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ ‖y‖ → φ y ≤ φ x

/-- Definitional characterization of `IsRadiallyAntitone`. -/
theorem isRadiallyAntitone_iff {d : ℕ} {β : Type*} [LE β] (φ : EuclideanSpace ℝ (Fin d) → β) :
    IsRadiallyAntitone φ ↔ ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ ‖y‖ → φ y ≤ φ x :=
  Iff.rfl

/-- Constant functions into a preorder are radially non-increasing. -/
@[simp]
theorem isRadiallyAntitone_const {d : ℕ} {β : Type*} [Preorder β] (c : β) :
    IsRadiallyAntitone (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) :=
  fun _ _ _ ↦ le_rfl

/-- Applying radial antitonicity to vectors ordered by norm. -/
theorem IsRadiallyAntitone.le_of_norm_le {d : ℕ} {β : Type*} [LE β]
    {φ : EuclideanSpace ℝ (Fin d) → β} (hφ : IsRadiallyAntitone φ)
    {x y : EuclideanSpace ℝ (Fin d)} (h : ‖x‖ ≤ ‖y‖) : φ y ≤ φ x :=
  hφ x y h

/-- A radially non-increasing function achieves its global maximum at the origin. -/
theorem IsRadiallyAntitone.le_zero {d : ℕ} {β : Type*} [LE β]
    {φ : EuclideanSpace ℝ (Fin d) → β} (hφ : IsRadiallyAntitone φ)
    (x : EuclideanSpace ℝ (Fin d)) : φ x ≤ φ 0 :=
  hφ 0 x (by simp)

/-- Every radially non-increasing function into a partial order is radially symmetric. -/
theorem IsRadiallyAntitone.isRadiallySymmetric {d : ℕ} {β : Type*} [PartialOrder β]
    {φ : EuclideanSpace ℝ (Fin d) → β} (hφ : IsRadiallyAntitone φ) : IsRadiallySymmetric φ :=
  fun x y h ↦ le_antisymm (hφ y x h.ge) (hφ x y h.le)

/-- Radially non-increasing functions into a partial order are even. -/
theorem IsRadiallyAntitone.neg {d : ℕ} {β : Type*} [PartialOrder β]
    {φ : EuclideanSpace ℝ (Fin d) → β} (hφ : IsRadiallyAntitone φ)
    (x : EuclideanSpace ℝ (Fin d)) : φ (-x) = φ x :=
  hφ.isRadiallySymmetric.neg x

/-- Post-composition with a monotone map preserves radial antitonicity. -/
theorem IsRadiallyAntitone.comp_monotone {d : ℕ} {β γ : Type*} [Preorder β] [Preorder γ]
    {φ : EuclideanSpace ℝ (Fin d) → β} {g : β → γ}
    (hg : Monotone g) (hφ : IsRadiallyAntitone φ) : IsRadiallyAntitone (g ∘ φ) :=
  fun x y h ↦ hg (hφ x y h)

/-! ### Section 2: Ball-intersection and superlevel-set volume monotonicity -/

private lemma min_sub_max_interval_eq {R₁ R₂ a : ℝ} (ha : 0 ≤ a) :
    min (a + R₁) R₂ - max (a - R₁) (-R₂) = min (2 * R₁) (min (2 * R₂) (R₁ + R₂ - a)) := by
  apply le_antisymm
  · refine le_min ?_ (le_min ?_ ?_)
    · linarith [min_le_left (a + R₁) R₂, le_max_left (a - R₁) (-R₂)]
    · linarith [min_le_right (a + R₁) R₂, le_max_right (a - R₁) (-R₂)]
    · linarith [min_le_right (a + R₁) R₂, le_max_left (a - R₁) (-R₂)]
  · rcases le_total (a + R₁) R₂ with h₁ | h₁ <;> rcases le_total (a - R₁) (-R₂) with h₂ | h₂
    · rw [min_eq_left h₁, max_eq_right h₂]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
    · rw [min_eq_left h₁, max_eq_left h₂]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h₁, max_eq_right h₂]
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
    · rw [min_eq_right h₁, max_eq_left h₂]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))

private lemma volume_Ioo_shift_inter_anti {R₁ R₂ a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) :
    volume (Ioo (a₂ - R₁) (a₂ + R₁) ∩ Ioo (-R₂) R₂) ≤
      volume (Ioo (a₁ - R₁) (a₁ + R₁) ∩ Ioo (-R₂) R₂) := by
  rw [Ioo_inter_Ioo, Ioo_inter_Ioo, Real.volume_Ioo, Real.volume_Ioo]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [min_sub_max_interval_eq (ha₁.trans ha), min_sub_max_interval_eq ha₁]
  gcongr

private noncomputable def axisVec (m : ℕ) (a : ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin m)), a))

private lemma norm_axisVec_of_nonneg (m : ℕ) {a : ℝ} (ha : 0 ≤ a) : ‖axisVec m a‖ = a := by
  have hsq : ‖axisVec m a‖ ^ 2 = a ^ 2 := by
    rw [axisVec, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]; simp
  nlinarith [norm_nonneg (axisVec m a)]

private noncomputable def splitEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ EuclideanSpace ℝ (Fin m) × ℝ :=
  (euclideanSpaceSuccEquiv m).toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).symm

private lemma measurePreserving_splitEquiv_symm (m : ℕ) :
    MeasurePreserving (splitEquiv m).symm volume volume :=
  (measurePreserving_euclideanSpaceSuccEquiv_symm m).comp
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin m)) ℝ)

private lemma mem_ball_axisVec_iff (m : ℕ) (yhat : EuclideanSpace ℝ (Fin m)) (t a r : ℝ) :
    (splitEquiv m).symm (yhat, t) ∈ ball (axisVec m a) r ↔
      ‖yhat‖ < r ∧ t ∈ Ioo (a - Real.sqrt (r ^ 2 - ‖yhat‖ ^ 2))
        (a + Real.sqrt (r ^ 2 - ‖yhat‖ ^ 2)) := by
  rw [mem_ball, dist_eq_norm, mem_Ioo]
  set v := (splitEquiv m).symm (yhat, t) - axisVec m a
  have hv : ‖v‖ ^ 2 = ‖yhat‖ ^ 2 + (t - a) ^ 2 := by
    change ‖(euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 (yhat, t)) -
      (euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin m)), a))‖ ^ 2 = _
    rw [← map_sub, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]; simp
  constructor
  · intro hlt
    have hr : 0 < r := lt_of_le_of_lt (norm_nonneg v) hlt
    have hv_sq : ‖v‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg v]
    have hy : ‖yhat‖ < r := by
      have : ‖yhat‖ ^ 2 < r ^ 2 := by nlinarith [sq_nonneg (t - a)]
      nlinarith [norm_nonneg yhat]
    have habs : |t - a| < Real.sqrt (r ^ 2 - ‖yhat‖ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    rw [abs_sub_lt_iff] at habs
    exact ⟨hy, by linarith, by linarith⟩
  · rintro ⟨hy, ht₁, ht₂⟩
    have hr : 0 < r := lt_of_le_of_lt (norm_nonneg yhat) hy
    have hdiff : 0 ≤ r ^ 2 - ‖yhat‖ ^ 2 := by nlinarith [norm_nonneg yhat]
    have habs : |t - a| < Real.sqrt (r ^ 2 - ‖yhat‖ ^ 2) :=
      abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have hta_sq : (t - a) ^ 2 < r ^ 2 - ‖yhat‖ ^ 2 := by
      have h1 : |t - a| ^ 2 < (Real.sqrt (r ^ 2 - ‖yhat‖ ^ 2)) ^ 2 := by
        nlinarith [abs_nonneg (t - a), Real.sqrt_nonneg (r ^ 2 - ‖yhat‖ ^ 2)]
      rwa [sq_abs, Real.sq_sqrt hdiff] at h1
    nlinarith [norm_nonneg v]

/-- Orthogonal invariance of `volume (ball x r₁ ∩ ball 0 r₂)` in `ℝ^d`. -/
theorem volume_ball_inter_ball_symm {d : ℕ} (r₁ r₂ : ℝ) :
    IsRadiallySymmetric (fun x : EuclideanSpace ℝ (Fin d) ↦ volume (ball x r₁ ∩ ball 0 r₂)) := by
  intro x₁ x₂ hnorm
  dsimp only
  let T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ℝ ∙ (x₁ - x₂))ᗮ.reflection
  have hTx : T x₁ = x₂ := Submodule.reflection_sub hnorm
  have hpre : T ⁻¹' (ball x₂ r₁ ∩ ball 0 r₂) = ball x₁ r₁ ∩ ball 0 r₂ := by
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_ball]
    rw [← hTx, T.isometry.dist_eq,
      show dist (T y) 0 = dist y 0 by simpa only [map_zero] using T.isometry.dist_eq y 0]
  rw [← hpre]
  exact T.measurePreserving.measure_preimage_equiv (f := T.toMeasurableEquiv) _

private lemma volume_ball_axisVec_inter_anti (m : ℕ) (r₁ r₂ : ℝ) {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) :
    volume (ball (axisVec m a₂) r₁ ∩ ball 0 r₂) ≤
      volume (ball (axisVec m a₁) r₁ ∩ ball 0 r₂) := by
  have hvol (a : ℝ) :
      volume (ball (axisVec m a) r₁ ∩ ball 0 r₂) =
        ∫⁻ yhat : EuclideanSpace ℝ (Fin m),
          volume {t : ℝ | (splitEquiv m).symm (yhat, t) ∈ ball (axisVec m a) r₁ ∩ ball 0 r₂} := by
    have hmeas : MeasurableSet
        ((splitEquiv m).symm ⁻¹' (ball (axisVec m a) r₁ ∩ ball 0 r₂)) :=
      (isOpen_ball.inter isOpen_ball).measurableSet.preimage (splitEquiv m).symm.measurable
    rw [← (measurePreserving_splitEquiv_symm m).measure_preimage_equiv (f := (splitEquiv m).symm),
      Measure.volume_eq_prod, Measure.prod_apply hmeas]
    rfl
  rw [hvol a₂, hvol a₁]
  refine lintegral_mono fun yhat ↦ ?_
  have hslice (a : ℝ) :
      {t : ℝ | (splitEquiv m).symm (yhat, t) ∈ ball (axisVec m a) r₁ ∩ ball 0 r₂} =
        if ‖yhat‖ < r₁ ∧ ‖yhat‖ < r₂ then
          Ioo (a - Real.sqrt (r₁ ^ 2 - ‖yhat‖ ^ 2)) (a + Real.sqrt (r₁ ^ 2 - ‖yhat‖ ^ 2)) ∩
            Ioo (-Real.sqrt (r₂ ^ 2 - ‖yhat‖ ^ 2)) (Real.sqrt (r₂ ^ 2 - ‖yhat‖ ^ 2))
        else ∅ := by
    have h0 : axisVec m 0 = 0 := by simp [axisVec]
    ext t
    simp only [mem_ofPred_eq, mem_inter_iff]
    rw [mem_ball_axisVec_iff, ← h0, mem_ball_axisVec_iff]
    split_ifs with h
    · simp [h]
    · simp only [mem_empty_iff_false, iff_false]; rintro ⟨⟨h₁, _⟩, ⟨h₂, _⟩⟩; exact h ⟨h₁, h₂⟩
  rw [hslice a₂, hslice a₁]
  split_ifs
  · exact volume_Ioo_shift_inter_anti ha₁ ha
  · exact le_rfl

/-- Ball-intersection volume `x ↦ volume (ball x r₁ ∩ ball 0 r₂)` is radially non-increasing. -/
theorem volume_ball_inter_ball_antitone {d : ℕ} (r₁ r₂ : ℝ) :
    IsRadiallyAntitone (fun x : EuclideanSpace ℝ (Fin d) ↦ volume (ball x r₁ ∩ ball 0 r₂)) := by
  cases d with
  | zero => intro x₁ x₂ _; dsimp only; rw [Subsingleton.elim x₂ x₁]
  | succ m =>
    intro x₁ x₂ hle
    have h1 := volume_ball_inter_ball_symm (d := m + 1) r₁ r₂ x₁ (axisVec m ‖x₁‖)
      (norm_axisVec_of_nonneg m (norm_nonneg x₁)).symm
    have h2 := volume_ball_inter_ball_symm (d := m + 1) r₁ r₂ x₂ (axisVec m ‖x₂‖)
      (norm_axisVec_of_nonneg m (norm_nonneg x₂)).symm
    dsimp only at h1 h2 ⊢
    rw [h1, h2]
    exact volume_ball_axisVec_inter_anti m r₁ r₂ (norm_nonneg x₁) hle

private lemma volume_closedBall_inter_eq_ball (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1)))
    (r₁ r₂ : ℝ) :
    volume (closedBall x r₁ ∩ closedBall 0 r₂) = volume (ball x r₁ ∩ ball 0 r₂) := by
  apply le_antisymm
  · have hsub : closedBall x r₁ ∩ closedBall 0 r₂ ⊆
        (ball x r₁ ∩ ball 0 r₂) ∪ (sphere x r₁ ∪ sphere 0 r₂) := by
      intro y ⟨hy₁, hy₂⟩
      rw [mem_closedBall] at hy₁ hy₂
      rcases hy₁.eq_or_lt with h₁ | h₁
      · exact Or.inr (Or.inl h₁)
      · rcases hy₂.eq_or_lt with h₂ | h₂
        · exact Or.inr (Or.inr h₂)
        · exact Or.inl ⟨h₁, h₂⟩
    calc
      volume (closedBall x r₁ ∩ closedBall 0 r₂)
        ≤ volume ((ball x r₁ ∩ ball 0 r₂) ∪ (sphere x r₁ ∪ sphere 0 r₂)) := measure_mono hsub
      _ ≤ volume (ball x r₁ ∩ ball 0 r₂) + (volume (sphere x r₁) + volume (sphere 0 r₂)) :=
          (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
      _ = volume (ball x r₁ ∩ ball 0 r₂) := by
          rw [Measure.addHaar_sphere, Measure.addHaar_sphere, add_zero, add_zero]
  · exact measure_mono (inter_subset_inter ball_subset_closedBall ball_subset_closedBall)

/-- Closed-ball intersection volume `x ↦ volume (closedBall x r₁ ∩ closedBall 0 r₂)` is radially
non-increasing. -/
theorem volume_closedBall_inter_closedBall_antitone {d : ℕ} (r₁ r₂ : ℝ) :
    IsRadiallyAntitone
      (fun x : EuclideanSpace ℝ (Fin d) ↦ volume (closedBall x r₁ ∩ closedBall 0 r₂)) := by
  cases d with
  | zero => intro x₁ x₂ _; dsimp only; rw [Subsingleton.elim x₂ x₁]
  | succ m =>
    intro x₁ x₂ hle
    dsimp only
    rw [volume_closedBall_inter_eq_ball, volume_closedBall_inter_eq_ball]
    exact volume_ball_inter_ball_antitone r₁ r₂ x₁ x₂ hle

private lemma radially_downward_closed_cases {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ ⦃x y : EuclideanSpace ℝ (Fin d)⦄, ‖x‖ ≤ ‖y‖ → y ∈ S → x ∈ S) :
    S = ∅ ∨ S = univ ∨
      ∃ r : ℝ, ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆ S ∧ S ⊆ closedBall 0 r := by
  by_cases hne : S.Nonempty
  · by_cases hall : S = univ
    · exact Or.inr (Or.inl hall)
    · refine Or.inr (Or.inr ?_)
      obtain ⟨z₀, hz₀⟩ := nonempty_compl.mpr hall
      have hbdd : BddAbove (norm '' S) := ⟨‖z₀‖, by
        rintro _ ⟨y, hy, rfl⟩; by_contra hgt; exact hz₀ (hS (le_of_not_ge hgt) hy)⟩
      refine ⟨sSup (norm '' S), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [mem_ball_zero_iff, lt_csSup_iff hbdd (hne.image norm)] at hx
        obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := hx
        exact hS hxy.le hy
      · rw [mem_closedBall_zero_iff]; exact le_csSup hbdd ⟨x, hx, rfl⟩
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)

/-- If `S₁, S₂ ⊆ ℝ^d` are radially downward-closed, then `x ↦ volume ((fun y ↦ x - y) ⁻¹' S₁ ∩ S₂)`
is radially non-increasing. -/
theorem volume_sub_preimage_inter_antitone {d : ℕ} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₁ : ∀ ⦃x y : EuclideanSpace ℝ (Fin d)⦄, ‖x‖ ≤ ‖y‖ → y ∈ S₁ → x ∈ S₁)
    (hS₂ : ∀ ⦃x y : EuclideanSpace ℝ (Fin d)⦄, ‖x‖ ≤ ‖y‖ → y ∈ S₂ → x ∈ S₂) :
    IsRadiallyAntitone
      (fun x : EuclideanSpace ℝ (Fin d) ↦ volume ((fun y ↦ x - y) ⁻¹' S₁ ∩ S₂)) := by
  cases d with
  | zero => intro x₁ x₂ _; dsimp only; rw [Subsingleton.elim x₂ x₁]
  | succ m =>
    rcases radially_downward_closed_cases hS₁ with rfl | rfl | ⟨r₁, h₁_low, h₁_hi⟩
    · intro x₁ x₂ _; simp
    · intro x₁ x₂ _; simp
    · rcases radially_downward_closed_cases hS₂ with rfl | rfl | ⟨r₂, h₂_low, h₂_hi⟩
      · intro x₁ x₂ _; simp
      · intro x₁ x₂ _
        dsimp only
        rw [inter_univ, inter_univ]
        have hvol (x : EuclideanSpace ℝ (Fin (m + 1))) :
            volume ((fun y ↦ x - y) ⁻¹' S₁) = volume S₁ :=
          (volume.measurePreserving_sub_left x).measure_preimage_equiv
            (f := MeasurableEquiv.subLeft x) S₁
        rw [hvol x₁, hvol x₂]
      · have heq (x : EuclideanSpace ℝ (Fin (m + 1))) :
            volume ((fun y ↦ x - y) ⁻¹' S₁ ∩ S₂) = volume (ball x r₁ ∩ ball 0 r₂) := by
          have hsub₁ : ball x r₁ ⊆ (fun y ↦ x - y) ⁻¹' S₁ := fun y hy ↦
            h₁_low (by rw [mem_ball_zero_iff, norm_sub_rev]; rwa [mem_ball, dist_eq_norm] at hy)
          have hsub₂ : (fun y ↦ x - y) ⁻¹' S₁ ⊆ closedBall x r₁ := fun y hy ↦ by
            have hy' := h₁_hi hy
            rw [mem_closedBall_zero_iff, norm_sub_rev] at hy'
            rwa [mem_closedBall, dist_eq_norm]
          exact le_antisymm
            ((measure_mono (inter_subset_inter hsub₂ h₂_hi)).trans_eq
              (volume_closedBall_inter_eq_ball m x r₁ r₂))
            (measure_mono (inter_subset_inter hsub₁ h₂_low))
        intro x₁ x₂ hle
        dsimp only
        rw [heq x₁, heq x₂]
        exact volume_ball_inter_ball_antitone r₁ r₂ x₁ x₂ hle

/-! ### Section 3: Lemma 4.2 (`lem:convolution`) and Bochner integral corollaries -/

/-- The convolution of two radially symmetric `ℝ≥0∞`-valued functions is radially symmetric. -/
theorem lintegral_radialConvolution_symm {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hφ : IsRadiallySymmetric φ) (hψ : IsRadiallySymmetric ψ) :
    IsRadiallySymmetric (fun x ↦ ∫⁻ y, φ (x - y) * ψ y) := by
  intro x₁ x₂ hnorm
  dsimp only
  let T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ℝ ∙ (x₁ - x₂))ᗮ.reflection
  have hTx : T x₁ = x₂ := Submodule.reflection_sub hnorm
  rw [← T.measurePreserving.lintegral_comp_emb T.toMeasurableEquiv.measurableEmbedding
    (fun y ↦ φ (x₂ - y) * ψ y)]
  exact lintegral_congr fun y ↦ by
    rw [hφ (x₁ - y) (x₂ - T y) (by rw [← hTx, ← map_sub, T.norm_map]),
      hψ y (T y) (T.norm_map y).symm]

/-- Extended nonnegative (`ℝ≥0∞`) version of Lemma 4.2 (`lem:convolution`). -/
theorem lintegral_radialConvolution_antitone {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hφ_anti : IsRadiallyAntitone φ) (hψ_anti : IsRadiallyAntitone ψ) :
    IsRadiallyAntitone (fun x ↦ ∫⁻ y, φ (x - y) * ψ y) := by
  intro x₁ x₂ hle
  dsimp only
  have hmeas_shift (x : EuclideanSpace ℝ (Fin d)) : AEMeasurable (fun y ↦ φ (x - y)) volume :=
    (hφ_meas.comp (measurable_const.sub measurable_id)).aemeasurable
  rw [TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter volume
        (hmeas_shift x₂) hψ_meas.aemeasurable,
      TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter volume
        (hmeas_shift x₁) hψ_meas.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun s _ ↦
    setLIntegral_mono' measurableSet_Ioi fun t _ ↦
      volume_sub_preimage_inter_antitone
        (S₁ := {z | ENNReal.ofReal t < φ z}) (S₂ := {z | ENNReal.ofReal s < ψ z})
        (fun u v huv hv ↦ lt_of_lt_of_le hv (hφ_anti u v huv))
        (fun u v huv hv ↦ lt_of_lt_of_le hv (hψ_anti u v huv)) x₁ x₂ hle

/-- At the origin, `∫⁻ y, φ (0 - y) * ψ y = ∫⁻ y, φ y * ψ y` when `φ` is radially symmetric. -/
theorem lintegral_radialConvolution_zero {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hφ : IsRadiallySymmetric φ) : ∫⁻ y, φ (0 - y) * ψ y = ∫⁻ y, φ y * ψ y :=
  lintegral_congr fun y ↦ by rw [zero_sub, hφ.neg]

/-- Extended nonnegative maximum at the origin: `(φ * ψ)(x) ≤ (φ * ψ)(0) = ∫⁻ y, φ y * ψ y`. -/
theorem lintegral_radialConvolution_le_zero {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hφ_anti : IsRadiallyAntitone φ) (hψ_anti : IsRadiallyAntitone ψ)
    (x : EuclideanSpace ℝ (Fin d)) : ∫⁻ y, φ (x - y) * ψ y ≤ ∫⁻ y, φ y * ψ y := by
  rw [← lintegral_radialConvolution_zero hφ_anti.isRadiallySymmetric]
  exact (lintegral_radialConvolution_antitone hφ_meas hψ_meas hφ_anti hψ_anti).le_zero x

/-- **Lemma 4.2 (`lem:convolution`, radial symmetry)** for the `.toReal` convolution. -/
theorem lem_convolution_radial_symm {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hφ : IsRadiallySymmetric φ) (hψ : IsRadiallySymmetric ψ) :
    IsRadiallySymmetric (fun x ↦ (∫⁻ y, φ (x - y) * ψ y).toReal) :=
  (lintegral_radialConvolution_symm hφ hψ).comp ENNReal.toReal

/-- **Lemma 4.2 (`lem:convolution`, radial antitonicity)** for finite convolutions. -/
theorem lem_convolution_radial_antitone {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hφ_anti : IsRadiallyAntitone φ) (hψ_anti : IsRadiallyAntitone ψ)
    (hfin : ∀ x, (∫⁻ y, φ (x - y) * ψ y) ≠ ⊤) :
    IsRadiallyAntitone (fun x ↦ (∫⁻ y, φ (x - y) * ψ y).toReal) :=
  fun x₁ x₂ hle ↦ ENNReal.toReal_mono (hfin x₁)
    (lintegral_radialConvolution_antitone hφ_meas hψ_meas hφ_anti hψ_anti x₁ x₂ hle)

/-- **Lemma 4.2 (`lem:convolution`)**: finite convolution of measurable radially non-increasing
functions on `ℝ^d` is radially symmetric and radially non-increasing. -/
theorem lem_convolution {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hφ_anti : IsRadiallyAntitone φ) (hψ_anti : IsRadiallyAntitone ψ)
    (hfin : ∀ x, (∫⁻ y, φ (x - y) * ψ y) ≠ ⊤) :
    IsRadiallySymmetric (fun x ↦ (∫⁻ y, φ (x - y) * ψ y).toReal) ∧
      IsRadiallyAntitone (fun x ↦ (∫⁻ y, φ (x - y) * ψ y).toReal) :=
  have hanti := lem_convolution_radial_antitone hφ_meas hψ_meas hφ_anti hψ_anti hfin
  ⟨hanti.isRadiallySymmetric, hanti⟩

/-- Real-valued maximum at the origin from Lemma 4.2: `(φ * ψ)(x) ≤ (φ * ψ)(0)`. -/
theorem lem_convolution_le_zero {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hφ_anti : IsRadiallyAntitone φ) (hψ_anti : IsRadiallyAntitone ψ)
    (hfin0 : (∫⁻ y, φ y * ψ y) ≠ ⊤) (x : EuclideanSpace ℝ (Fin d)) :
    (∫⁻ y, φ (x - y) * ψ y).toReal ≤ (∫⁻ y, φ y * ψ y).toReal :=
  ENNReal.toReal_mono hfin0
    (lintegral_radialConvolution_le_zero hφ_meas hψ_meas hφ_anti hψ_anti x)

/-- Integrability of `y ↦ φ (x - y) * ψ y` follows from integrability at `x = 0` for nonnegative,
measurable, radially non-increasing functions `φ, ψ : ℝ^d → ℝ`. -/
theorem integrable_radialConvolution {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hφ_nn : ∀ y, 0 ≤ φ y) (hψ_nn : ∀ y, 0 ≤ ψ y)
    (hφ_anti : IsRadiallyAntitone φ) (hψ_anti : IsRadiallyAntitone ψ)
    (hint0 : Integrable (fun y ↦ φ y * ψ y)) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ φ (x - y) * ψ y) := by
  refine ⟨((hφ_meas.comp (measurable_const.sub measurable_id)).mul hψ_meas).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ mul_nonneg (hφ_nn _) (hψ_nn _))]
  have hle := lintegral_radialConvolution_le_zero
    hφ_meas.ennreal_ofReal hψ_meas.ennreal_ofReal
    (fun u v h ↦ ENNReal.ofReal_le_ofReal (hφ_anti u v h))
    (fun u v h ↦ ENNReal.ofReal_le_ofReal (hψ_anti u v h)) x
  have hfin0 : (∫⁻ y, ENNReal.ofReal (φ y * ψ y)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ mul_nonneg (hφ_nn _) (hψ_nn _))).mp
      hint0.hasFiniteIntegral
  simp_rw [ENNReal.ofReal_mul (hφ_nn _)] at hfin0 ⊢
  exact hle.trans_lt hfin0

/-- Radial symmetry of the Bochner convolution `x ↦ ∫ y, φ (x - y) * ψ y`. -/
theorem integral_radialConvolution_symm {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsRadiallySymmetric φ) (hψ : IsRadiallySymmetric ψ) :
    IsRadiallySymmetric (fun x ↦ ∫ y, φ (x - y) * ψ y) := by
  intro x₁ x₂ hnorm
  dsimp only
  let T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ℝ ∙ (x₁ - x₂))ᗮ.reflection
  have hTx : T x₁ = x₂ := Submodule.reflection_sub hnorm
  rw [← T.measurePreserving.integral_comp' (f := T.toMeasurableEquiv) (fun y ↦ φ (x₂ - y) * ψ y)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [LinearIsometryEquiv.coe_toMeasurableEquiv]
  rw [hφ (x₁ - y) (x₂ - T y) (by rw [← hTx, ← map_sub, T.norm_map]),
    hψ y (T y) (T.norm_map y).symm]

/-- Bochner integral version of Lemma 4.2: `x ↦ ∫ y, φ (x - y) * ψ y` is radially non-increasing
for nonnegative measurable radially non-increasing functions integrable at the origin. -/
theorem integral_radialConvolution_antitone {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hφ_nn : ∀ y, 0 ≤ φ y) (hψ_nn : ∀ y, 0 ≤ ψ y)
    (hφ_anti : IsRadiallyAntitone φ) (hψ_anti : IsRadiallyAntitone ψ)
    (hint0 : Integrable (fun y ↦ φ y * ψ y)) :
    IsRadiallyAntitone (fun x ↦ ∫ y, φ (x - y) * ψ y) := by
  intro x₁ x₂ hle
  dsimp only
  have hmeas (x : EuclideanSpace ℝ (Fin d)) :
      AEStronglyMeasurable (fun y ↦ φ (x - y) * ψ y) volume :=
    ((hφ_meas.comp (measurable_const.sub measurable_id)).mul hψ_meas).aestronglyMeasurable
  have hnn (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ᵐ[volume] fun y ↦ φ (x - y) * ψ y :=
    ae_of_all _ fun y ↦ mul_nonneg (hφ_nn _) (hψ_nn _)
  rw [integral_eq_lintegral_of_nonneg_ae (hnn x₂) (hmeas x₂),
      integral_eq_lintegral_of_nonneg_ae (hnn x₁) (hmeas x₁)]
  have hfin_x₁ : (∫⁻ y, ENNReal.ofReal (φ (x₁ - y) * ψ y)) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (hnn x₁)).mp
      (integrable_radialConvolution hφ_meas hψ_meas hφ_nn hψ_nn hφ_anti hψ_anti
        hint0 x₁).hasFiniteIntegral).ne
  simp_rw [ENNReal.ofReal_mul (hφ_nn _)] at hfin_x₁ ⊢
  exact ENNReal.toReal_mono hfin_x₁
    (lintegral_radialConvolution_antitone hφ_meas.ennreal_ofReal hψ_meas.ennreal_ofReal
      (fun u v h ↦ ENNReal.ofReal_le_ofReal (hφ_anti u v h))
      (fun u v h ↦ ENNReal.ofReal_le_ofReal (hψ_anti u v h)) x₁ x₂ hle)

/-- At the origin, `∫ y, φ (-y) * ψ y = ∫ y, φ y * ψ y` when `φ` is radially symmetric. -/
theorem integral_radialConvolution_zero {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsRadiallySymmetric φ) : ∫ y, φ (-y) * ψ y = ∫ y, φ y * ψ y :=
  integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hφ.neg])

/-- Bochner integral maximum at the origin from Lemma 4.2:
`∫ y, φ (x - y) * ψ y ≤ ∫ y, φ y * ψ y` (which equals `∫ y, φ (-y) * ψ y`). -/
theorem integral_radialConvolution_le_zero {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hφ_nn : ∀ y, 0 ≤ φ y) (hψ_nn : ∀ y, 0 ≤ ψ y)
    (hφ_anti : IsRadiallyAntitone φ) (hψ_anti : IsRadiallyAntitone ψ)
    (hint0 : Integrable (fun y ↦ φ y * ψ y)) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, φ (x - y) * ψ y ≤ ∫ y, φ y * ψ y := by
  have h0 : ∫ y, φ (0 - y) * ψ y = ∫ y, φ y * ψ y := by
    simpa only [zero_sub] using integral_radialConvolution_zero (ψ := ψ) hφ_anti.isRadiallySymmetric
  rw [← h0]
  exact (integral_radialConvolution_antitone hφ_meas hψ_meas hφ_nn hψ_nn hφ_anti hψ_anti
    hint0).le_zero x

end Papers.arxiv_2608_11813
