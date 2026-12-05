module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Ford, "Quantitative Stability,
   Coercivity and Uniqueness of Optimal Transport Plans", arXiv:2609.35574,
   https://arxiv.org/abs/2609.35574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35574.Defs
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Local Subgradient Oscillation and the Fenchel Gap

This module formalizes the local subgradient oscillation $D_\eta\phi(x) =
\mathrm{diam}\,\partial\phi(\overline{B}_\eta(x))$ (`body.tex` eq. (2.2)), its monotonicity,
diameter bounds, affine/translation invariance, upper semicontinuity and Borel measurability,
together with the extended-nonnegative Fenchel--Young remainder
$G_\phi(x, y) = \phi(x) + \phi^*(y) - \langle x, y\rangle \in [0, \infty]$ and Lemma 2.4 in Lean
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35574.subgradOsc`: local subgradient diameter
  $D_\eta\phi(x) = \mathrm{diam}\,\partial\phi(\overline{B}_\eta(x))$, with monotonicity, bounded
  range, affine/translation invariance, upper semicontinuity, measurability, and integrability.
- `Papers.arxiv_2609_35574.efenchelGap`, `Papers.arxiv_2609_35574.fenchelGap`:
  extended-nonnegative and real Fenchel--Young gaps $G_\phi(x, y)$, with subdifferential zero-locus
  characterization and Borel measurability.
- `Papers.arxiv_2609_35574.norm_sub_le_subgradOsc_add_efenchelGap_div`,
  `Papers.arxiv_2609_35574.norm_sub_le_subgradOsc_add_fenchelGap_div`: Lemma 2.4.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_35574

/-! ### 1. Local Subgradient Oscillation $D_\eta\phi(x)$ -/

/-- Local subgradient oscillation $D_\eta\phi(x) :=
\mathrm{diam}\,\partial\phi(\overline{B}_\eta(x))$ (`body.tex` eq. (2.2)). -/
def subgradOsc {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Metric.diam (TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin d)))
    (fun z ↦ (φ z : EReal)) (Metric.closedBall x η))

/-- Definitional unfolding of `subgradOsc`. -/
theorem subgradOsc_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    subgradOsc φ η x =
      Metric.diam (TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (φ z : EReal)) (Metric.closedBall x η)) := by rfl

/-- Nonnegativity of `subgradOsc`. -/
@[simp]
theorem subgradOsc_nonneg {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ subgradOsc φ η x := by
  exact Metric.diam_nonneg

private theorem convex_epigraph_coe_of_convexOn_univ {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | (φ p.1 : EReal) ≤ p.2} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  rw [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
  have hx₁' : φ x₁ ≤ r₁ := EReal.coe_le_coe_iff.mp hx₁
  have hx₂' : φ x₂ ≤ r₂ := EReal.coe_le_coe_iff.mp hx₂
  exact EReal.coe_le_coe_iff.mpr ((hφ.2 trivial trivial ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left hx₁' ha) (mul_le_mul_of_nonneg_left hx₂' hb)))

/-- Global continuity of any globally convex real-valued function on $\mathbb{R}^d$. -/
theorem continuous_of_convexOn_univ {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    Continuous φ := by
  have hcont := (TauCeti.convexOn_toReal (convex_epigraph_coe_of_convexOn_univ hφ)
    (fun _ ↦ EReal.coe_ne_bot _)).continuousOn_interior
  have hdom : {x : EuclideanSpace ℝ (Fin d) | (φ x : EReal) ≠ ⊤} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _
  rw [hdom, interior_univ, continuousOn_univ] at hcont
  simpa using hcont

private theorem isCompact_subdifferential_graph_closedBall {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    IsCompact {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      z.1 ∈ Metric.closedBall x R ∧
      z.2 ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun u ↦ (φ u : EReal)) z.1} := by
  refine TauCeti.isCompact_setOf_mem_subdifferential
    (convex_epigraph_coe_of_convexOn_univ hφ) (fun _ ↦ EReal.coe_ne_bot _)
    (isCompact_closedBall x R) ?_
  simp

private theorem isCompact_subgradientImage_closedBall {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (x : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    IsCompact (TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) (Metric.closedBall x η)) := by
  refine TauCeti.isCompact_subgradientImage
    (convex_epigraph_coe_of_convexOn_univ hφ) (fun _ ↦ EReal.coe_ne_bot _)
    (isCompact_closedBall x η) ?_
  simp

/-- Any two subgradients at points in $\overline{B}_\eta(x)$ of a globally convex function $\phi$
have distance at most `subgradOsc φ η x`. -/
theorem norm_sub_le_subgradOsc {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) {η : ℝ} {x z₁ z₂ y₁ y₂ : EuclideanSpace ℝ (Fin d)}
    (hz₁ : z₁ ∈ Metric.closedBall x η) (hz₂ : z₂ ∈ Metric.closedBall x η)
    (hy₁ : y₁ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) z₁)
    (hy₂ : y₂ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) z₂) :
    ‖y₁ - y₂‖ ≤ subgradOsc φ η x := by
  rw [← dist_eq_norm, subgradOsc]
  exact Metric.dist_le_diam_of_mem (isCompact_subgradientImage_closedBall hφ x η).isBounded
    ((TauCeti.mem_subgradientImage_iff (innerₗ (EuclideanSpace ℝ (Fin d)))).mpr ⟨z₁, hz₁, hy₁⟩)
    ((TauCeti.mem_subgradientImage_iff (innerₗ (EuclideanSpace ℝ (Fin d)))).mpr ⟨z₂, hz₂, hy₂⟩)

/-- Monotonicity of `subgradOsc φ η x` in the radius $\eta$ for globally convex $\phi$. -/
theorem subgradOsc_mono {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    subgradOsc φ η₁ x ≤ subgradOsc φ η₂ x := by
  exact Metric.diam_mono
    (TauCeti.subgradientImage_mono (innerₗ (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall_subset_closedBall hη))
    (isCompact_subgradientImage_closedBall hφ x η₂).isBounded

/-- If $\partial\phi(\mathbb{R}^d) \subseteq Y$ for bounded $Y$, then $D_\eta\phi(x) \le D_Y$. -/
theorem subgradOsc_le_diam {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Bornology.IsBounded Y)
    (hsub : TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) Set.univ ⊆ Y)
    (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    subgradOsc φ η x ≤ Metric.diam Y := by
  exact Metric.diam_mono
    ((TauCeti.subgradientImage_mono (innerₗ (EuclideanSpace ℝ (Fin d)))
      (Set.subset_univ _)).trans hsub)
    hY

/-- Adding an affine function $\langle \cdot, c\rangle + b$ leaves `subgradOsc` unchanged. -/
theorem subgradOsc_add_affine {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (b η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    subgradOsc (fun z ↦ φ z + (⟪z, c⟫ + b)) η x = subgradOsc φ η x := by
  rw [subgradOsc, subgradOsc]
  have hfn : (fun z : EuclideanSpace ℝ (Fin d) ↦ ((φ z + (⟪z, c⟫ + b) : ℝ) : EReal)) =
      fun z ↦ (φ z : EReal) + (((innerₗ (EuclideanSpace ℝ (Fin d)) z c + b : ℝ) : EReal)) := by
    ext z
    simp [EReal.coe_add]
  rw [hfn, TauCeti.subgradientImage_add_affine (innerₗ (EuclideanSpace ℝ (Fin d)))]
  have hisom : Isometry (fun y : EuclideanSpace ℝ (Fin d) ↦ y + c) :=
    Isometry.of_dist_eq fun y₁ y₂ ↦ by simp [dist_eq_norm]
  have himg : (· - c) ⁻¹' TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (φ z : EReal)) (Metric.closedBall x η) =
      (· + c) '' TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (φ z : EReal)) (Metric.closedBall x η) := by
    ext y
    constructor
    · intro hy
      exact ⟨y - c, hy, sub_add_cancel y c⟩
    · rintro ⟨w, hw, rfl⟩
      simpa [add_sub_cancel_right] using hw
  rw [himg, hisom.diam_image]

/-- Subtracting $\langle \cdot, c\rangle$ leaves `subgradOsc` unchanged. -/
theorem subgradOsc_sub_inner {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    subgradOsc (fun z ↦ φ z - ⟪z, c⟫) η x = subgradOsc φ η x := by
  have h : (fun z ↦ φ z - ⟪z, c⟫) = fun z ↦ φ z + (⟪z, -c⟫ + 0) := by
    ext z
    simp [sub_eq_add_neg]
  rw [h, subgradOsc_add_affine]

/-- Domain translation compatibility `subgradOsc (φ ∘ (· + a)) η x = subgradOsc φ η (x + a)`. -/
theorem subgradOsc_comp_add_right {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    subgradOsc (fun z ↦ φ (z + a)) η x = subgradOsc φ η (x + a) := by
  rw [subgradOsc, subgradOsc]
  congr 1
  ext y
  simp only [TauCeti.mem_subgradientImage_iff (innerₗ (EuclideanSpace ℝ (Fin d))),
    TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ (Fin d))),
    innerₗ_apply_apply, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨z, hz, hy⟩
    refine ⟨z + a, by rw [add_sub_add_right_eq_sub]; exact hz, fun x' ↦ ?_⟩
    have h := hy (x' - a)
    have hsub : x' - a - z = x' - (z + a) := by abel
    have hx'_eq : x' - a + a = x' := sub_add_cancel x' a
    rwa [hsub, hx'_eq] at h
  · rintro ⟨w, hw, hy⟩
    refine ⟨w - a, ?_, fun x' ↦ ?_⟩
    · have hsub : w - a - x = w - (x + a) := by abel
      rwa [hsub]
    · have h := hy (x' + a)
      have hsub : x' + a - w = x' - (w - a) := by abel
      have hw_eq : w - a + a = w := sub_add_cancel w a
      rwa [hw_eq, ← hsub]

/-- Upper semicontinuity of $x \mapsto D_\eta\phi(x)$ for any globally convex $\phi : \mathbb{R}^d
\to \mathbb{R}$ and $\eta : \mathbb{R}$. -/
theorem upperSemicontinuous_subgradOsc {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (η : ℝ) :
    UpperSemicontinuous (subgradOsc φ η) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro a
  by_cases hη : η < 0
  · have hzero : ∀ x, subgradOsc φ η x = 0 := fun x ↦ by
      rw [subgradOsc, Metric.closedBall_eq_empty.mpr hη,
        TauCeti.subgradientImage_empty (innerₗ (EuclideanSpace ℝ (Fin d))), Metric.diam_empty]
    have hset : subgradOsc φ η ⁻¹' Set.Iio a = if 0 < a then Set.univ else ∅ := by
      ext x; simp [hzero]
    rw [hset]
    split_ifs <;> simp
  push Not at hη
  rw [Metric.isOpen_iff]
  intro x₀ hx₀
  rw [Set.mem_preimage, Set.mem_Iio] at hx₀
  let b : ℝ := (subgradOsc φ η x₀ + a) / 2
  have hb_eq : b = (subgradOsc φ η x₀ + a) / 2 := rfl
  have hb_nonneg : 0 ≤ b := by linarith [subgradOsc_nonneg φ η x₀]
  have hb_gt : subgradOsc φ η x₀ < b := by linarith
  have hb_lt : b < a := by linarith
  let GK := {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
    z.1 ∈ Metric.closedBall x₀ (η + 1) ∧
    z.2 ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun u ↦ (φ u : EReal)) z.1}
  have hGK : IsCompact GK := isCompact_subdifferential_graph_closedBall hφ x₀ (η + 1)
  let S := (GK ×ˢ GK) ∩ {p | b ≤ dist p.1.2 p.2.2}
  have hS_cpt : IsCompact S := (hGK.prod hGK).inter_right
    (isClosed_le continuous_const (continuous_fst.snd.dist continuous_snd.snd))
  let f : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p ↦ max (dist p.1.1 x₀) (dist p.2.1 x₀)
  have hf_cont : Continuous f :=
    (continuous_fst.fst.dist continuous_const).max (continuous_snd.fst.dist continuous_const)
  have hf_gt : ∀ p ∈ S, η < f p := by
    rintro ⟨⟨z₁, y₁⟩, ⟨z₂, y₂⟩⟩ ⟨⟨⟨_, hy₁⟩, ⟨_, hy₂⟩⟩, hb_le⟩
    rw [Set.mem_ofPred_eq] at hb_le
    dsimp only at hy₁ hy₂ hb_le
    by_contra hle
    push Not at hle
    have hz₁ : z₁ ∈ Metric.closedBall x₀ η :=
      Metric.mem_closedBall.mpr ((le_max_left _ _).trans hle)
    have hz₂ : z₂ ∈ Metric.closedBall x₀ η :=
      Metric.mem_closedBall.mpr ((le_max_right _ _).trans hle)
    have hbd := norm_sub_le_subgradOsc hφ hz₁ hz₂ hy₁ hy₂
    rw [← dist_eq_norm] at hbd
    linarith
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    rw [Set.mem_preimage, Set.mem_Iio]
    refine lt_of_le_of_lt ?_ hb_lt
    rw [subgradOsc]
    refine Metric.diam_le_of_forall_dist_le hb_nonneg ?_
    intro y₁ h₁ y₂ h₂
    obtain ⟨z₁, hz₁, hy₁⟩ :=
      (TauCeti.mem_subgradientImage_iff (innerₗ (EuclideanSpace ℝ (Fin d)))).mp h₁
    obtain ⟨z₂, hz₂, hy₂⟩ :=
      (TauCeti.mem_subgradientImage_iff (innerₗ (EuclideanSpace ℝ (Fin d)))).mp h₂
    by_contra hgt
    push Not at hgt
    have hz₁K : z₁ ∈ Metric.closedBall x₀ (η + 1) := by
      rw [Metric.mem_closedBall] at hz₁ ⊢
      rw [Metric.mem_ball] at hx
      linarith [dist_triangle z₁ x x₀]
    have hz₂K : z₂ ∈ Metric.closedBall x₀ (η + 1) := by
      rw [Metric.mem_closedBall] at hz₂ ⊢
      rw [Metric.mem_ball] at hx
      linarith [dist_triangle z₂ x x₀]
    have hmem : ((z₁, y₁), (z₂, y₂)) ∈ S := ⟨⟨⟨hz₁K, hy₁⟩, ⟨hz₂K, hy₂⟩⟩, hgt.le⟩
    rw [hS_empty] at hmem
    exact hmem
  · obtain ⟨p₀, hp₀, hp₀_min⟩ := hS_cpt.exists_isMinOn hS_ne hf_cont.continuousOn
    have hδ₀ : 0 < f p₀ - η := sub_pos.mpr (hf_gt p₀ hp₀)
    refine ⟨min 1 ((f p₀ - η) / 2), lt_min zero_lt_one (half_pos hδ₀), fun x hx ↦ ?_⟩
    rw [Set.mem_preimage, Set.mem_Iio]
    refine lt_of_le_of_lt ?_ hb_lt
    rw [subgradOsc]
    refine Metric.diam_le_of_forall_dist_le hb_nonneg ?_
    intro y₁ h₁ y₂ h₂
    obtain ⟨z₁, hz₁, hy₁⟩ :=
      (TauCeti.mem_subgradientImage_iff (innerₗ (EuclideanSpace ℝ (Fin d)))).mp h₁
    obtain ⟨z₂, hz₂, hy₂⟩ :=
      (TauCeti.mem_subgradientImage_iff (innerₗ (EuclideanSpace ℝ (Fin d)))).mp h₂
    by_contra hgt
    push Not at hgt
    rw [Metric.mem_ball] at hx
    have hx1 : dist x x₀ < 1 := hx.trans_le (min_le_left _ _)
    have hx2 : dist x x₀ < (f p₀ - η) / 2 := hx.trans_le (min_le_right _ _)
    have hz₁_lt : dist z₁ x₀ < f p₀ := by
      rw [Metric.mem_closedBall] at hz₁
      linarith [dist_triangle z₁ x x₀]
    have hz₂_lt : dist z₂ x₀ < f p₀ := by
      rw [Metric.mem_closedBall] at hz₂
      linarith [dist_triangle z₂ x x₀]
    have hz₁K : z₁ ∈ Metric.closedBall x₀ (η + 1) := by
      rw [Metric.mem_closedBall] at hz₁ ⊢
      linarith [dist_triangle z₁ x x₀]
    have hz₂K : z₂ ∈ Metric.closedBall x₀ (η + 1) := by
      rw [Metric.mem_closedBall] at hz₂ ⊢
      linarith [dist_triangle z₂ x x₀]
    have hmem : ((z₁, y₁), (z₂, y₂)) ∈ S := ⟨⟨⟨hz₁K, hy₁⟩, ⟨hz₂K, hy₂⟩⟩, hgt.le⟩
    have hmin : f p₀ ≤ f ((z₁, y₁), (z₂, y₂)) := hp₀_min hmem
    have hmax_lt : f ((z₁, y₁), (z₂, y₂)) < f p₀ := max_lt hz₁_lt hz₂_lt
    exact hmax_lt.not_ge hmin

/-- Borel measurability of `subgradOsc φ η` for globally convex $\phi$. -/
theorem measurable_subgradOsc {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (η : ℝ) :
    Measurable (subgradOsc φ η) :=
  (upperSemicontinuous_subgradOsc hφ η).measurable

/-- Integrability of `x ↦ subgradOsc φ η x ^ q` ($q \ge 0$) against any finite measure when
$\partial\phi(\mathbb{R}^d) \subseteq Y$ for bounded $Y$. -/
theorem integrable_subgradOsc_rpow {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y)
    (hsub : TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) Set.univ ⊆ Y)
    (η : ℝ) {q : ℝ} (hq : 0 ≤ q) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] :
    Integrable (fun x ↦ subgradOsc φ η x ^ q) μ := by
  refine Integrable.of_bound
    ((measurable_subgradOsc hφ η).pow_const q).aestronglyMeasurable (Metric.diam Y ^ q)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (subgradOsc_nonneg φ η x) q)]
  exact Real.rpow_le_rpow (subgradOsc_nonneg φ η x) (subgradOsc_le_diam hY hsub η x) hq

/-! ### 2. The Fenchel Gap and Lemma 2.4 -/

/-- Extended-nonnegative Fenchel--Young gap
$G_\phi(x, y) := \phi(x) + \phi^*(y) - \langle x, y\rangle \in [0, \infty]$ (`body.tex:334`),
mapping $\phi^*(y) = +\infty$ faithfully to $\top \in \mathbb{R}_{\ge 0}^\infty$. -/
def efenchelGap {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ((φ x : EReal) +
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (fun z ↦ (φ z : EReal)) y -
    (⟪x, y⟫ : EReal)).toENNReal

/-- Real-valued Fenchel--Young gap `(efenchelGap φ x y).toReal` for finite-gap evaluations. -/
def fenchelGap {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (efenchelGap φ x y).toReal

/-- Nonnegativity of `fenchelGap`. -/
@[simp]
theorem fenchelGap_nonneg {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ fenchelGap φ x y :=
  ENNReal.toReal_nonneg

/-- Coercion of `fenchelGap` back to `ℝ≥0∞` when `efenchelGap φ x y ≠ ⊤`. -/
theorem ofReal_fenchelGap {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hfin : efenchelGap φ x y ≠ ⊤) :
    ENNReal.ofReal (fenchelGap φ x y) = efenchelGap φ x y :=
  ENNReal.ofReal_toReal hfin

/-- `efenchelGap φ x y = ⊤` iff $\phi^*(y) = \top$. -/
theorem efenchelGap_eq_top_iff {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    efenchelGap φ x y = ⊤ ↔
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (φ z : EReal)) y = ⊤ := by
  rw [efenchelGap, EReal.toENNReal_eq_top_iff]
  have hnbot : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) y ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ (EuclideanSpace ℝ (Fin d)))
      (x := x) (EReal.coe_ne_top (φ x)) y
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
    (fun z ↦ (φ z : EReal)) y) ⊤ with htop | hntop
  · simp [htop]
  · lift TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) y to ℝ using ⟨hntop, hnbot⟩ with r
    simp [← EReal.coe_add, ← EReal.coe_sub]

/-- Explicit `ENNReal.ofReal` formula for `efenchelGap` when $\phi^*(y) \ne \top$. -/
theorem efenchelGap_eq_ofReal {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)}
    (hy : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) y ≠ ⊤) :
    efenchelGap φ x y =
      ENNReal.ofReal (φ x + (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (φ z : EReal)) y).toReal - ⟪x, y⟫) := by
  have hnbot : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) y ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ (EuclideanSpace ℝ (Fin d)))
      (x := x) (EReal.coe_ne_top (φ x)) y
  rw [efenchelGap]
  lift TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
    (fun z ↦ (φ z : EReal)) y to ℝ using ⟨hy, hnbot⟩ with r
  simp [← EReal.coe_add, ← EReal.coe_sub]

/-- Explicit real formula for `fenchelGap` when $\phi^*(y) \ne \top$. -/
theorem fenchelGap_eq_add_toReal_sub {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)}
    (hy : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) y ≠ ⊤) :
    fenchelGap φ x y =
      φ x + (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (φ z : EReal)) y).toReal - ⟪x, y⟫ := by
  have hle := TauCeti.le_toReal_add_toReal_fenchelConjugate
    (innerₗ (EuclideanSpace ℝ (Fin d))) (f := fun z ↦ (φ z : EReal))
    (x := x) (y := y) (EReal.coe_ne_top (φ x)) hy
  rw [fenchelGap, efenchelGap_eq_ofReal hy, ENNReal.toReal_ofReal]
  simpa [innerₗ_apply_apply] using sub_nonneg.mpr hle

/-- Equality $G_\phi(x, y) = 0$ holds if and only if $y \in \partial\phi(x)$ (`body.tex:336`). -/
theorem efenchelGap_eq_zero_iff {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    efenchelGap φ x y = 0 ↔
      y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (φ z : EReal)) x := by
  rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ (EuclideanSpace ℝ (Fin d)))]
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
    (fun z ↦ (φ z : EReal)) y) ⊤ with htop | hntop
  · rw [(efenchelGap_eq_top_iff φ x y).mpr htop, htop]
    simp
  · have hnbot : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (φ z : EReal)) y ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ (EuclideanSpace ℝ (Fin d)))
        (x := x) (EReal.coe_ne_top (φ x)) y
    have hge : ⟪x, y⟫ ≤ φ x + (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (φ z : EReal)) y).toReal := by
      have h := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (f := fun z ↦ (φ z : EReal)) (x := x) (y := y) (EReal.coe_ne_top _) hntop
      simpa [innerₗ_apply_apply] using h
    rw [efenchelGap_eq_ofReal hntop]
    set c := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) y with hc_def
    have hc_coe : ((c.toReal : ℝ) : EReal) = c := EReal.coe_toReal hntop hnbot
    rw [ENNReal.ofReal_eq_zero, ← hc_coe, ← EReal.coe_add, innerₗ_apply_apply,
      EReal.coe_eq_coe_iff]
    exact ⟨fun h ↦ le_antisymm (sub_nonpos.mp h) hge, fun h ↦ sub_nonpos.mpr h.le⟩

/-- Joint Borel measurability of `(x, y) ↦ efenchelGap φ x y` when $\phi$ is continuous. -/
theorem measurable_efenchelGap {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      efenchelGap φ p.1 p.2) := by
  have hm_conj : Measurable
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (fun z ↦ (φ z : EReal))) :=
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (fun z ↦ (φ z : EReal))).measurable
  have hm_ereal : Measurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (φ p.1 - ⟪p.1, p.2⟫ : ℝ)) :=
    ((hφ.comp continuous_fst).sub (continuous_fst.inner continuous_snd)).measurable
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      efenchelGap φ p.1 p.2) =
    fun p ↦ (((φ p.1 - ⟪p.1, p.2⟫ : ℝ) : EReal) +
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (φ z : EReal)) p.2).toENNReal := by
    ext ⟨x, y⟩
    rw [efenchelGap]
    congr 1
    have hnbot : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (φ z : EReal)) y ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ (EuclideanSpace ℝ (Fin d)))
        (x := x) (EReal.coe_ne_top (φ x)) y
    rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) y) ⊤ with htop | hntop
    · simp [htop, -EReal.coe_sub]
    · lift TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (φ z : EReal)) y to ℝ using ⟨hntop, hnbot⟩ with r
      simp [← EReal.coe_add, ← EReal.coe_sub]
      ring
  rw [heq]
  exact ((measurable_coe_real_ereal.comp hm_ereal).add
    (hm_conj.comp measurable_snd)).ereal_toENNReal

/-- Joint Borel measurability of `(x, y) ↦ fenchelGap φ x y` when $\phi$ is continuous. -/
theorem measurable_fenchelGap {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      fenchelGap φ p.1 p.2) :=
  (measurable_efenchelGap hφ).ennreal_toReal

/-- **Lemma 2.4 (`\label{lem: Fenchel bound distance}`, extended-nonnegative form).** Let
$\phi : \mathbb{R}^d \to \mathbb{R}$ be convex. For every $(x, y) \in \mathbb{R}^d \times
\mathbb{R}^d$, every $g \in \partial\phi(x)$, and every $\eta > 0$,
$\|y - g\| \le D_\eta\phi(x) + G_\phi(x, y) / \eta$. -/
theorem norm_sub_le_subgradOsc_add_efenchelGap_div {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {x : EuclideanSpace ℝ (Fin d)} (y : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d)}
    (hg : g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) x)
    {η : ℝ} (hη : 0 < η) :
    ENNReal.ofReal ‖y - g‖ ≤
      ENNReal.ofReal (subgradOsc φ η x) + efenchelGap φ x y / ENNReal.ofReal η := by
  rcases eq_or_ne (efenchelGap φ x y) ⊤ with htop | hntop
  · rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, add_top]
    exact le_top
  have hy_ntop : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) y ≠ ⊤ :=
    fun h ↦ hntop ((efenchelGap_eq_top_iff φ x y).mpr h)
  rw [efenchelGap_eq_ofReal hy_ntop,
    ← ENNReal.ofReal_div_of_pos hη,
    ← ENNReal.ofReal_add (subgradOsc_nonneg φ η x)
      (div_nonneg (by rw [← fenchelGap_eq_add_toReal_sub hy_ntop]; exact fenchelGap_nonneg φ x y)
        hη.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← fenchelGap_eq_add_toReal_sub hy_ntop]
  by_cases hyg : y = g
  · subst hyg
    simp [sub_self, add_nonneg (subgradOsc_nonneg φ η x)
      (div_nonneg (fenchelGap_nonneg φ x y) hη.le)]
  have hnorm_pos : 0 < ‖y - g‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyg)
  let u : EuclideanSpace ℝ (Fin d) := (‖y - g‖⁻¹) • (y - g)
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  let x₁ : EuclideanSpace ℝ (Fin d) := x + η • u
  have hx₁_ball : x₁ ∈ Metric.closedBall x η := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp [x₁, norm_smul, abs_of_pos hη, hu_norm]
  have hx₁_int : x₁ ∈ interior {z : EuclideanSpace ℝ (Fin d) | (φ z : EReal) ≠ ⊤} := by
    simp
  obtain ⟨y₁, hy₁⟩ := TauCeti.nonempty_subdifferential_of_mem_interior
    (convex_epigraph_coe_of_convexOn_univ hφ) (fun _ ↦ EReal.coe_ne_bot _) hx₁_int
  have hx_ball : x ∈ Metric.closedBall x η := Metric.mem_closedBall_self hη.le
  have hy₁_osc : ‖g - y₁‖ ≤ subgradOsc φ η x := norm_sub_le_subgradOsc hφ hx_ball hx₁_ball hg hy₁
  have hfy₁ : φ x₁ + ⟪x - x₁, y₁⟫ ≤ φ x := by
    have h := (TauCeti.mem_subdifferential_coe_iff
      (innerₗ (EuclideanSpace ℝ (Fin d))) φ).mp hy₁ x
    rw [inner_sub_left]
    simpa [innerₗ_apply_apply] using h
  have hfy : ⟪x₁, y⟫ - φ x₁ ≤
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (φ z : EReal)) y).toReal := by
    have h := TauCeti.le_toReal_add_toReal_fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin d))) (f := fun z ↦ (φ z : EReal)) (x := x₁) (y := y)
      (EReal.coe_ne_top _) hy_ntop
    dsimp only [innerₗ_apply_apply, EReal.toReal_coe] at h
    linarith
  have hgap_ge : ⟪x₁ - x, y - y₁⟫ ≤ fenchelGap φ x y := by
    rw [fenchelGap_eq_add_toReal_sub hy_ntop]
    have hinner : ⟪x₁ - x, y - y₁⟫ = ⟪x₁, y⟫ - ⟪x, y⟫ + ⟪x - x₁, y₁⟫ := by
      simp [inner_sub_left, inner_sub_right]
      ring
    linarith
  have hstep : (‖y - g‖ - ‖g - y₁‖) * η ≤ ⟪x₁ - x, y - y₁⟫ := by
    have hx₁_sub : x₁ - x = η • u := by simp [x₁]
    have hy_decomp : y - y₁ = (y - g) + (g - y₁) := by abel
    have huy : ⟪u, y - g⟫ = ‖y - g‖ := by
      simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hnorm_pos.ne']
    have hug : -‖g - y₁‖ ≤ ⟪u, g - y₁⟫ := by
      have hcs := abs_real_inner_le_norm u (g - y₁)
      rw [hu_norm, one_mul] at hcs
      exact neg_le_of_abs_le hcs
    rw [mul_comm, hx₁_sub, hy_decomp, real_inner_smul_left, inner_add_right, huy]
    exact mul_le_mul_of_nonneg_left (by linarith) hη.le
  have hdiv : ‖y - g‖ - ‖g - y₁‖ ≤ fenchelGap φ x y / η :=
    (le_div_iff₀ hη).mpr (hstep.trans hgap_ge)
  linarith

/-- **Lemma 2.4 (`\label{lem: Fenchel bound distance}`, real form).** For convex
$\phi : \mathbb{R}^d \to \mathbb{R}$, $g \in \partial\phi(x)$, $\eta > 0$, and finite
`efenchelGap φ x y ≠ ⊤`, $\|y - g\| \le D_\eta\phi(x) + G_\phi(x, y) / \eta$. -/
theorem norm_sub_le_subgradOsc_add_fenchelGap_div {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {x y g : EuclideanSpace ℝ (Fin d)}
    (hg : g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) x)
    {η : ℝ} (hη : 0 < η) (hfin : efenchelGap φ x y ≠ ⊤) :
    ‖y - g‖ ≤ subgradOsc φ η x + fenchelGap φ x y / η := by
  have h := norm_sub_le_subgradOsc_add_efenchelGap_div hφ y hg hη
  rw [← ofReal_fenchelGap hfin, ← ENNReal.ofReal_div_of_pos hη,
    ← ENNReal.ofReal_add (subgradOsc_nonneg φ η x)
      (div_nonneg (fenchelGap_nonneg φ x y) hη.le),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (subgradOsc_nonneg φ η x)
      (div_nonneg (fenchelGap_nonneg φ x y) hη.le))] at h
  exact h

end Papers.arxiv_2609_35574
