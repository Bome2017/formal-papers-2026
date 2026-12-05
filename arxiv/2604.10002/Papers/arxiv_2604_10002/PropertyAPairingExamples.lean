module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Lakzian, "A generalization of the
   inverse mapping theorem in infinite dimensions", arXiv:2604.10002 (v1),
   https://arxiv.org/abs/2604.10002. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10002.PropertyAScales
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Pairing Property and Discontinuous Examples for Property A

This module formalizes under standard Lean axioms the Euclidean-product pairing theorems for
Property $\mathsf{A}$, the pairing counterexample without invertible derivative on the second
factor, and the one-dimensional jump-discontinuity analysis from Section 1.1 of
`arXiv:2604.10002v1`.

## Main declarations

- **Symmetric pairing lemmas (`WithLp 2` products)**:
  - Pointwise: `HasStrongPropAAt.prod_withLp`, `HasPropAAt.prod_withLp`,
    `HasWeaklyContPropAAt.prod_withLp`, `HasQNEPropAAt.prod_withLp`,
    `HasWeakPropAAt.prod_withLp`.
  - On all scales: `HasStrongPropAOnAllScales.prod_withLp`, `HasPropAOnAllScales.prod_withLp`,
    `HasWeaklyContPropAOnAllScales.prod_withLp`, `HasQNEPropAOnAllScales.prod_withLp`,
    `HasWeakPropAOnAllScales.prod_withLp`.
  - Locally uniformly on all scales: `HasStrongPropALocallyUniformly.prod_withLp`,
    `HasPropALocallyUniformly.prod_withLp`, `HasWeaklyContPropALocallyUniformly.prod_withLp`,
    `HasQNEPropALocallyUniformly.prod_withLp`, `HasWeakPropALocallyUniformly.prod_withLp`.
  - Pairing with a continuously differentiable map with invertible derivative:
    - Pointwise: `ContDiffOn.hasStrongPropAAt_prod_withLp`, `ContDiffOn.hasPropAAt_prod_withLp`,
      `ContDiffOn.hasWeaklyContPropAAt_prod_withLp`, `ContDiffOn.hasQNEPropAAt_prod_withLp`,
      `ContDiffOn.hasWeakPropAAt_prod_withLp`.
    - Locally uniformly on all scales:
      `ContDiffOn.hasStrongPropALocallyUniformly_prod_withLp`,
      `ContDiffOn.hasPropALocallyUniformly_prod_withLp`,
      `ContDiffOn.hasWeaklyContPropALocallyUniformly_prod_withLp`,
      `ContDiffOn.hasQNEPropALocallyUniformly_prod_withLp`,
      `ContDiffOn.hasWeakPropALocallyUniformly_prod_withLp`.
    - On all scales: `ContDiffOn.hasStrongPropAOnAllScales_prod_withLp`,
      `ContDiffOn.hasPropAOnAllScales_prod_withLp`,
      `ContDiffOn.hasWeaklyContPropAOnAllScales_prod_withLp`,
      `ContDiffOn.hasQNEPropAOnAllScales_prod_withLp`,
      `ContDiffOn.hasWeakPropAOnAllScales_prod_withLp`.
- **Pairing counterexample**: `exists_counterexample_pair_without_invertible_deriv`.
- **Jump-discontinuity analysis and repaired discontinuous witness**:
  `paperStepExample`, `paperStepExample_def`, `paperStepExample_apply`,
  `mapsTo_newtonStep_paperStepExample`, `fixedPointsOn_newtonStep_paperStepExample_eq_empty`,
  `not_hasWeakPropAAt_paperStepExample`, `repairedDiscontExample`, `repairedDiscontExample_def`,
  `repairedDiscontExample_apply`, `repairedDiscontExample_injective`,
  `not_continuousAt_repairedDiscontExample`, `repairedDiscontExample_hasQNELinAAt`,
  `repairedDiscontExample_hasWeakLinAAt`.

## Source correspondence

- Lemma 1.3 (`\label{lem:pair}`):
  - Item (1) (pointwise pairing): `HasStrongPropAAt.prod_withLp`, `HasPropAAt.prod_withLp`,
    `HasWeaklyContPropAAt.prod_withLp`, `HasQNEPropAAt.prod_withLp`, `HasWeakPropAAt.prod_withLp`,
    `ContDiffOn.hasStrongPropAAt_prod_withLp`, `ContDiffOn.hasPropAAt_prod_withLp`,
    `ContDiffOn.hasWeaklyContPropAAt_prod_withLp`, `ContDiffOn.hasQNEPropAAt_prod_withLp`, and
    `ContDiffOn.hasWeakPropAAt_prod_withLp`.
  - Item (2) (all-scales and locally-uniform pairing):
    `HasStrongPropAOnAllScales.prod_withLp`, `HasPropAOnAllScales.prod_withLp`,
    `HasWeaklyContPropAOnAllScales.prod_withLp`, `HasQNEPropAOnAllScales.prod_withLp`,
    `HasWeakPropAOnAllScales.prod_withLp`, `HasStrongPropALocallyUniformly.prod_withLp`,
    `HasPropALocallyUniformly.prod_withLp`, `HasWeaklyContPropALocallyUniformly.prod_withLp`,
    `HasQNEPropALocallyUniformly.prod_withLp`, `HasWeakPropALocallyUniformly.prod_withLp`,
    `ContDiffOn.hasStrongPropAOnAllScales_prod_withLp`,
    `ContDiffOn.hasPropAOnAllScales_prod_withLp`,
    `ContDiffOn.hasWeaklyContPropAOnAllScales_prod_withLp`,
    `ContDiffOn.hasQNEPropAOnAllScales_prod_withLp`,
    `ContDiffOn.hasWeakPropAOnAllScales_prod_withLp`,
    `ContDiffOn.hasStrongPropALocallyUniformly_prod_withLp`,
    `ContDiffOn.hasPropALocallyUniformly_prod_withLp`,
    `ContDiffOn.hasWeaklyContPropALocallyUniformly_prod_withLp`,
    `ContDiffOn.hasQNEPropALocallyUniformly_prod_withLp`, and
    `ContDiffOn.hasWeakPropALocallyUniformly_prod_withLp`.
- Example 1 (`\label{ex:dis-cont}`): `paperStepExample`, `mapsTo_newtonStep_paperStepExample`,
  `fixedPointsOn_newtonStep_paperStepExample_eq_empty`, and `repairedDiscontExample`.

## Statement adjustments

- Lemma 1.3 (`\label{lem:pair}`) omits invertibility of $D f^2$ when pairing $f^1$ with a $C^1$
  map $f^2$: `exists_counterexample_pair_without_invertible_deriv` shows that $f^1 = \mathrm{id}$
  and $f^2 = 0$ on $\mathbb{R}$ fail even weak Property $\mathsf{A}$ at $(0, 0)$.
- Example 1 (`\label{ex:dis-cont}`) checks target values near $0$ rather than near
  $h_a(a) = -c / 2$: `not_hasWeakPropAAt_paperStepExample` proves that $h_a$ fails weak Property
  $\mathsf{A}$ at $a$ for every $c > 0$, while `repairedDiscontExample` exhibits a genuine
  discontinuous bijection (onto its range) satisfying linear quasi-nonexpansive and weak Property
  $\mathsf{A}$ at $0$.
-/

@[expose] public section

open Bornology Filter Function Metric Set Topology

namespace Papers.arxiv_2604_10002

/-! ### Pairing property on Euclidean products -/

section PairingProperty

private lemma withLp2_dist_prod_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (x y : WithLp 2 (E₁ × E₂)) :
    ‖x - y‖ = √(‖x.ofLp.1 - y.ofLp.1‖ ^ 2 + ‖x.ofLp.2 - y.ofLp.2‖ ^ 2) := by
  rw [WithLp.prod_norm_eq_of_L2]
  rfl

private lemma withLp2_norm_sub_symm {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (x₁ z₁ : E₁) (x₂ z₂ : E₂) :
    ‖(WithLp.equiv 2 (E₁ × E₂)).symm (x₁, x₂) - (WithLp.equiv 2 (E₁ × E₂)).symm (z₁, z₂)‖ =
      √(‖x₁ - z₁‖ ^ 2 + ‖x₂ - z₂‖ ^ 2) :=
  withLp2_dist_prod_le _ _

private def withLp2MapPair {E₁ F₁ E₂ F₂ : Type*} (f₁ : E₁ → F₁) (f₂ : E₂ → F₂) :
    WithLp 2 (E₁ × E₂) → WithLp 2 (F₁ × F₂) :=
  fun x ↦ (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)

private def withLp2A {E₁ F₁ E₂ F₂ : Type*} (A₁ : F₁ → E₁) (A₂ : F₂ → E₂) :
    WithLp 2 (F₁ × F₂) → WithLp 2 (E₁ × E₂) :=
  fun y ↦ (WithLp.equiv 2 (E₁ × E₂)).symm (A₁ y.ofLp.1, A₂ y.ofLp.2)

private lemma withLp2_newtonStep {E₁ F₁ E₂ F₂ : Type*} [AddCommGroup E₁] [AddCommGroup F₁]
    [AddCommGroup E₂] [AddCommGroup F₂] (f₁ : E₁ → F₁) (f₂ : E₂ → F₂) (A₁ : F₁ → E₁)
    (A₂ : F₂ → E₂) (y : WithLp 2 (F₁ × F₂)) (x : WithLp 2 (E₁ × E₂)) :
    newtonStep (withLp2MapPair f₁ f₂) (withLp2A A₁ A₂) y x =
      (WithLp.equiv 2 (E₁ × E₂)).symm
        (newtonStep f₁ A₁ y.ofLp.1 x.ofLp.1, newtonStep f₂ A₂ y.ofLp.2 x.ofLp.2) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
    simp [newtonStep_apply, withLp2MapPair, withLp2A]

private lemma mem_ball_fst_snd_of_withLp2 {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [NormedAddCommGroup F₂] {y : WithLp 2 (F₁ × F₂)} {w₁ : F₁} {w₂ : F₂} {s₁ s₂ : ℝ}
    (hy : y ∈ ball ((WithLp.equiv 2 (F₁ × F₂)).symm (w₁, w₂)) (min s₁ s₂)) :
    y.ofLp.1 ∈ ball w₁ s₁ ∧ y.ofLp.2 ∈ ball w₂ s₂ := by
  rw [mem_ball, dist_eq_norm, withLp2_dist_prod_le] at hy
  change √(‖y.ofLp.1 - w₁‖ ^ 2 + ‖y.ofLp.2 - w₂‖ ^ 2) < min s₁ s₂ at hy
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    have h1 : ‖y.ofLp.1 - w₁‖ ≤ √(‖y.ofLp.1 - w₁‖ ^ 2 + ‖y.ofLp.2 - w₂‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    exact h1.trans_lt (hy.trans_le (min_le_left _ _))
  · rw [mem_ball, dist_eq_norm]
    have h2 : ‖y.ofLp.2 - w₂‖ ≤ √(‖y.ofLp.1 - w₁‖ ^ 2 + ‖y.ofLp.2 - w₂‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    exact h2.trans_lt (hy.trans_le (min_le_right _ _))

private lemma mapsTo_newtonStep_prod_withLp {E₁ F₁ E₂ F₂ : Type*} [AddCommGroup E₁]
    [AddCommGroup F₁] [AddCommGroup E₂] [AddCommGroup F₂] {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    {A₁ : F₁ → E₁} {A₂ : F₂ → E₂} {y : WithLp 2 (F₁ × F₂)} {C₁ : Set E₁} {C₂ : Set E₂}
    (hm₁ : MapsTo (newtonStep f₁ A₁ y.ofLp.1) C₁ C₁)
    (hm₂ : MapsTo (newtonStep f₂ A₂ y.ofLp.2) C₂ C₂) :
    MapsTo (newtonStep (withLp2MapPair f₁ f₂) (withLp2A A₁ A₂) y)
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (C₁ ×ˢ C₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (C₁ ×ˢ C₂)) := by
  rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁ : x₁ ∈ C₁, hx₂ : x₂ ∈ C₂⟩, rfl⟩
  refine ⟨(newtonStep f₁ A₁ y.ofLp.1 x₁, newtonStep f₂ A₂ y.ofLp.2 x₂),
    ⟨hm₁ hx₁, hm₂ hx₂⟩, ?_⟩
  exact (withLp2_newtonStep f₁ f₂ A₁ A₂ y ((WithLp.equiv 2 (E₁ × E₂)).symm (x₁, x₂))).symm

private lemma withLp2_product_witnessBase {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] {U₁ : Set E₁} {a : E₁} {s₁ : ℝ} {C₁ : Set E₁} {A₁ : F₁ → E₁}
    (hb₁ : IsPropAWitnessBase U₁ a s₁ C₁ A₁) {U₂ : Set E₂} {b : E₂} {s₂ : ℝ} {C₂ : Set E₂}
    {A₂ : F₂ → E₂} (hb₂ : IsPropAWitnessBase U₂ b s₂ C₂ A₂) :
    IsPropAWitnessBase ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm (a, b)) (min s₁ s₂)
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (C₁ ×ˢ C₂)) (withLp2A A₁ A₂) := by
  let e := (WithLp.equiv 2 (E₁ × E₂)).symm
  let eH : (E₁ × E₂) ≃ₜ WithLp 2 (E₁ × E₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toHomeomorph
  have heH_eq : (eH : E₁ × E₂ → WithLp 2 (E₁ × E₂)) = e := rfl
  refine ⟨lt_min hb₁.1 hb₂.1, image_mono (prod_mono hb₁.2.1 hb₂.2.1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← heH_eq, eH.isClosed_image]
    exact hb₁.2.2.1.prod hb₂.2.2.1
  · obtain ⟨M₁, hM₁⟩ := hb₁.2.2.2.1.subset_closedBall a
    obtain ⟨M₂, hM₂⟩ := hb₂.2.2.2.1.subset_closedBall b
    refine isBounded_iff_forall_norm_le.mpr ⟨‖a‖ + M₁ + ‖b‖ + M₂ + 1, ?_⟩
    rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁ : x₁ ∈ C₁, hx₂ : x₂ ∈ C₂⟩, rfl⟩
    rw [WithLp.prod_norm_eq_of_L2]
    change √(‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) ≤ ‖a‖ + M₁ + ‖b‖ + M₂ + 1
    have hx₁' : ‖x₁‖ ≤ ‖a‖ + M₁ := by
      have := mem_closedBall.mp (hM₁ hx₁)
      rw [dist_eq_norm] at this
      linarith [norm_sub_norm_le x₁ a]
    have hx₂' : ‖x₂‖ ≤ ‖b‖ + M₂ := by
      have := mem_closedBall.mp (hM₂ hx₂)
      rw [dist_eq_norm] at this
      linarith [norm_sub_norm_le x₂ b]
    have hsq : √(‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) ≤ ‖x₁‖ + ‖x₂‖ := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [norm_nonneg x₁, norm_nonneg x₂]
    linarith
  · exact (hb₁.2.2.2.2.1.prod hb₂.2.2.2.2.1).linear_image
      (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toLinearMap
  · rw [← heH_eq, ← eH.image_interior, interior_prod_eq]
    exact ⟨(a, b), ⟨hb₁.2.2.2.2.2.1, hb₂.2.2.2.2.2.1⟩, rfl⟩
  · have hA1 : Continuous fun y : WithLp 2 (F₁ × F₂) ↦ A₁ y.ofLp.1 :=
      hb₁.2.2.2.2.2.2.1.comp (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 F₁ F₂))
    have hA2 : Continuous fun y : WithLp 2 (F₁ × F₂) ↦ A₂ y.ofLp.2 :=
      hb₂.2.2.2.2.2.2.1.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 F₁ F₂))
    exact (WithLp.prod_continuous_toLp 2 E₁ E₂).comp (hA1.prodMk hA2)
  · intro y₁ y₂ h
    have h1 : A₁ y₁.ofLp.1 = A₁ y₂.ofLp.1 := congrArg (fun p : WithLp 2 (E₁ × E₂) ↦ p.ofLp.1) h
    have h2 : A₂ y₁.ofLp.2 = A₂ y₂.ofLp.2 := congrArg (fun p : WithLp 2 (E₁ × E₂) ↦ p.ofLp.2) h
    exact WithLp.ofLp_injective 2 (Prod.ext (hb₁.2.2.2.2.2.2.2.1 h1) (hb₂.2.2.2.2.2.2.2.1 h2))
  · exact WithLp.ofLp_injective 2 (Prod.ext hb₁.2.2.2.2.2.2.2.2 hb₂.2.2.2.2.2.2.2.2)

private lemma hasStrongPropAWitness_prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] {U₁ : Set E₁} {U₂ : Set E₂} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    {a : E₁} {b : E₂} {s₁ s₂ : ℝ} {C₁ : Set E₁} {C₂ : Set E₂} {A₁ : F₁ → E₁} {A₂ : F₂ → E₂}
    (h₁ : HasStrongPropAWitness U₁ f₁ a s₁ C₁ A₁)
    (h₂ : HasStrongPropAWitness U₂ f₂ b s₂ C₂ A₂) :
    HasStrongPropAWitness ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      (withLp2MapPair f₁ f₂) ((WithLp.equiv 2 (E₁ × E₂)).symm (a, b)) (min s₁ s₂)
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (C₁ ×ˢ C₂)) (withLp2A A₁ A₂) := by
  refine ⟨withLp2_product_witnessBase h₁.1 h₂.1, fun y hy ↦ ?_⟩
  obtain ⟨hy1, hy2⟩ := mem_ball_fst_snd_of_withLp2 hy
  rcases h₁.2 y.ofLp.1 hy1 with ⟨hm₁, K₁, hK₁, hL₁⟩
  rcases h₂.2 y.ofLp.2 hy2 with ⟨hm₂, K₂, hK₂, hL₂⟩
  refine ⟨mapsTo_newtonStep_prod_withLp hm₁ hm₂, max K₁ K₂, max_lt hK₁ hK₂, ?_⟩
  refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
  rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁ : x₁ ∈ C₁, hx₂ : x₂ ∈ C₂⟩, rfl⟩
    _ ⟨⟨z₁, z₂⟩, ⟨hz₁ : z₁ ∈ C₁, hz₂ : z₂ ∈ C₂⟩, rfl⟩
  rw [withLp2_newtonStep, withLp2_newtonStep, dist_eq_norm, dist_eq_norm, withLp2_norm_sub_symm,
    withLp2_norm_sub_symm]
  change √(‖newtonStep f₁ A₁ y.ofLp.1 x₁ - newtonStep f₁ A₁ y.ofLp.1 z₁‖ ^ 2 +
      ‖newtonStep f₂ A₂ y.ofLp.2 x₂ - newtonStep f₂ A₂ y.ofLp.2 z₂‖ ^ 2) ≤
    ((max K₁ K₂ : NNReal) : ℝ) * √(‖x₁ - z₁‖ ^ 2 + ‖x₂ - z₂‖ ^ 2)
  have h1 : ‖newtonStep f₁ A₁ y.ofLp.1 x₁ - newtonStep f₁ A₁ y.ofLp.1 z₁‖ ≤
      ((max K₁ K₂ : NNReal) : ℝ) * ‖x₁ - z₁‖ := by
    have := hL₁.dist_le_mul x₁ hx₁ z₁ hz₁
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (le_max_left K₁ K₂)) (norm_nonneg _))
  have h2 : ‖newtonStep f₂ A₂ y.ofLp.2 x₂ - newtonStep f₂ A₂ y.ofLp.2 z₂‖ ≤
      ((max K₁ K₂ : NNReal) : ℝ) * ‖x₂ - z₂‖ := by
    have := hL₂.dist_le_mul x₂ hx₂ z₂ hz₂
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (le_max_right K₁ K₂)) (norm_nonneg _))
  rw [← Real.sqrt_sq (NNReal.coe_nonneg (max K₁ K₂)), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have hsq1 := sq_le_sq'
    (by linarith [norm_nonneg (newtonStep f₁ A₁ y.ofLp.1 x₁ - newtonStep f₁ A₁ y.ofLp.1 z₁)]) h1
  have hsq2 := sq_le_sq'
    (by linarith [norm_nonneg (newtonStep f₂ A₂ y.ofLp.2 x₂ - newtonStep f₂ A₂ y.ofLp.2 z₂)]) h2
  have hring : ((max K₁ K₂ : NNReal) : ℝ) ^ 2 * (‖x₁ - z₁‖ ^ 2 + ‖x₂ - z₂‖ ^ 2) =
      (((max K₁ K₂ : NNReal) : ℝ) * ‖x₁ - z₁‖) ^ 2 +
        (((max K₁ K₂ : NNReal) : ℝ) * ‖x₂ - z₂‖) ^ 2 := by ring
  linarith

private lemma hasPropAWitness_prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] {U₁ : Set E₁} {U₂ : Set E₂} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    {a : E₁} {b : E₂} {s₁ s₂ : ℝ} {C₁ : Set E₁} {C₂ : Set E₂} {A₁ : F₁ → E₁} {A₂ : F₂ → E₂}
    (h₁ : HasPropAWitness U₁ f₁ a s₁ C₁ A₁) (h₂ : HasPropAWitness U₂ f₂ b s₂ C₂ A₂) :
    HasPropAWitness ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      (withLp2MapPair f₁ f₂) ((WithLp.equiv 2 (E₁ × E₂)).symm (a, b)) (min s₁ s₂)
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (C₁ ×ˢ C₂)) (withLp2A A₁ A₂) := by
  refine ⟨withLp2_product_witnessBase h₁.1 h₂.1, fun y hy ↦ ?_⟩
  obtain ⟨hy1, hy2⟩ := mem_ball_fst_snd_of_withLp2 hy
  rcases h₁.2 y.ofLp.1 hy1 with ⟨hm₁, hNE₁⟩
  rcases h₂.2 y.ofLp.2 hy2 with ⟨hm₂, hNE₂⟩
  refine ⟨mapsTo_newtonStep_prod_withLp hm₁ hm₂, isNonexpansiveOn_iff.mpr ?_⟩
  rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁ : x₁ ∈ C₁, hx₂ : x₂ ∈ C₂⟩, rfl⟩
    _ ⟨⟨z₁, z₂⟩, ⟨hz₁ : z₁ ∈ C₁, hz₂ : z₂ ∈ C₂⟩, rfl⟩
  rw [withLp2_newtonStep, withLp2_newtonStep, withLp2_norm_sub_symm, withLp2_norm_sub_symm]
  change √(‖newtonStep f₁ A₁ y.ofLp.1 x₁ - newtonStep f₁ A₁ y.ofLp.1 z₁‖ ^ 2 +
      ‖newtonStep f₂ A₂ y.ofLp.2 x₂ - newtonStep f₂ A₂ y.ofLp.2 z₂‖ ^ 2) ≤
    √(‖x₁ - z₁‖ ^ 2 + ‖x₂ - z₂‖ ^ 2)
  have h1 := isNonexpansiveOn_iff.mp hNE₁ hx₁ hz₁
  have h2 := isNonexpansiveOn_iff.mp hNE₂ hx₂ hz₂
  refine Real.sqrt_le_sqrt ?_
  have hs1 := sq_le_sq'
    (by linarith [norm_nonneg (newtonStep f₁ A₁ y.ofLp.1 x₁ - newtonStep f₁ A₁ y.ofLp.1 z₁)]) h1
  have hs2 := sq_le_sq'
    (by linarith [norm_nonneg (newtonStep f₂ A₂ y.ofLp.2 x₂ - newtonStep f₂ A₂ y.ofLp.2 z₂)]) h2
  exact add_le_add hs1 hs2

private lemma isWeakWeakContinuousOn_withLp2A {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {A₁ : F₁ → E₁} {A₂ : F₂ → E₂}
    (hA₁ : IsWeakWeakContinuousOn univ A₁) (hA₂ : IsWeakWeakContinuousOn univ A₂) :
    IsWeakWeakContinuousOn univ (withLp2A A₁ A₂) := by
  let proj₁ : WithLp 2 (F₁ × F₂) →L[ℝ] F₁ :=
    (ContinuousLinearMap.fst ℝ F₁ F₂).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ F₁ F₂).toContinuousLinearMap
  let proj₂ : WithLp 2 (F₁ × F₂) →L[ℝ] F₂ :=
    (ContinuousLinearMap.snd ℝ F₁ F₂).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ F₁ F₂).toContinuousLinearMap
  let inl₁ : E₁ →L[ℝ] WithLp 2 (E₁ × E₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E₁ E₂)
  let inr₂ : E₂ →L[ℝ] WithLp 2 (E₁ × E₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ E₁ E₂)
  have h1 : IsWeakWeakContinuousOn univ (fun y ↦ inl₁ (A₁ (proj₁ y))) :=
    (ContinuousLinearMap.isWeakWeakContinuousOn inl₁ univ).comp
      (hA₁.comp (ContinuousLinearMap.isWeakWeakContinuousOn proj₁ univ)
        (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have h2 : IsWeakWeakContinuousOn univ (fun y ↦ inr₂ (A₂ (proj₂ y))) :=
    (ContinuousLinearMap.isWeakWeakContinuousOn inr₂ univ).comp
      (hA₂.comp (ContinuousLinearMap.isWeakWeakContinuousOn proj₂ univ)
        (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have heq : withLp2A A₁ A₂ = fun y ↦ inl₁ (A₁ (proj₁ y)) + inr₂ (A₂ (proj₂ y)) := by
    ext y
    exact WithLp.ofLp_injective 2 (Prod.ext (by simp [withLp2A, proj₁, inl₁, inr₂])
      (by simp [withLp2A, proj₂, inl₁, inr₂]))
  rw [heq]
  exact h1.add h2

private lemma hasWeaklyContPropAWitness_prod_withLp {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {U₁ : Set E₁} {U₂ : Set E₂} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂} {a : E₁} {b : E₂}
    {s₁ s₂ : ℝ} {C₁ : Set E₁} {C₂ : Set E₂} {A₁ : F₁ → E₁} {A₂ : F₂ → E₂}
    (h₁ : HasWeaklyContPropAWitness U₁ f₁ a s₁ C₁ A₁)
    (h₂ : HasWeaklyContPropAWitness U₂ f₂ b s₂ C₂ A₂) :
    HasWeaklyContPropAWitness ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      (withLp2MapPair f₁ f₂) ((WithLp.equiv 2 (E₁ × E₂)).symm (a, b)) (min s₁ s₂)
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (C₁ ×ˢ C₂)) (withLp2A A₁ A₂) :=
  ⟨hasPropAWitness_prod_withLp h₁.1 h₂.1, isWeakWeakContinuousOn_withLp2A h₁.2 h₂.2⟩

private lemma mem_fixedPointsOn_fst_snd_of_withLp2 {E₁ F₁ E₂ F₂ : Type*} [AddCommGroup E₁]
    [AddCommGroup F₁] [AddCommGroup E₂] [AddCommGroup F₂] {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    {A₁ : F₁ → E₁} {A₂ : F₂ → E₂} {y : WithLp 2 (F₁ × F₂)} {C₁ : Set E₁} {C₂ : Set E₂}
    {p : WithLp 2 (E₁ × E₂)}
    (hp : p ∈ fixedPointsOn ((WithLp.equiv 2 (E₁ × E₂)).symm '' (C₁ ×ˢ C₂))
      (newtonStep (withLp2MapPair f₁ f₂) (withLp2A A₁ A₂) y)) :
    p.ofLp.1 ∈ fixedPointsOn C₁ (newtonStep f₁ A₁ y.ofLp.1) ∧
      p.ofLp.2 ∈ fixedPointsOn C₂ (newtonStep f₂ A₂ y.ofLp.2) := by
  rcases mem_fixedPointsOn_iff.mp hp with
    ⟨⟨⟨p₁, p₂⟩, ⟨hp₁C : p₁ ∈ C₁, hp₂C : p₂ ∈ C₂⟩, hp_eq⟩, hp_fix⟩
  rw [← hp_eq] at hp_fix ⊢
  refine ⟨mem_fixedPointsOn_iff.mpr ⟨hp₁C, congrArg (fun q : WithLp 2 (E₁ × E₂) ↦ q.ofLp.1) hp_fix⟩,
    mem_fixedPointsOn_iff.mpr ⟨hp₂C, congrArg (fun q : WithLp 2 (E₁ × E₂) ↦ q.ofLp.2) hp_fix⟩⟩

private lemma qne_newtonStep_prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup F₁] [NormedAddCommGroup E₂] [NormedAddCommGroup F₂]
    {f₁ : E₁ → F₁} {f₂ : E₂ → F₂} {A₁ : F₁ → E₁} {A₂ : F₂ → E₂} {y : WithLp 2 (F₁ × F₂)}
    {C₁ : Set E₁} {C₂ : Set E₂}
    (hQ₁ : (fixedPointsOn C₁ (newtonStep f₁ A₁ y.ofLp.1)).Nonempty ∧
      IsQuasiNonexpansiveOn C₁ (newtonStep f₁ A₁ y.ofLp.1))
    (hQ₂ : (fixedPointsOn C₂ (newtonStep f₂ A₂ y.ofLp.2)).Nonempty ∧
      IsQuasiNonexpansiveOn C₂ (newtonStep f₂ A₂ y.ofLp.2)) :
    (fixedPointsOn ((WithLp.equiv 2 (E₁ × E₂)).symm '' (C₁ ×ˢ C₂))
      (newtonStep (withLp2MapPair f₁ f₂) (withLp2A A₁ A₂) y)).Nonempty ∧
      IsQuasiNonexpansiveOn ((WithLp.equiv 2 (E₁ × E₂)).symm '' (C₁ ×ˢ C₂))
        (newtonStep (withLp2MapPair f₁ f₂) (withLp2A A₁ A₂) y) := by
  have hne : (fixedPointsOn ((WithLp.equiv 2 (E₁ × E₂)).symm '' (C₁ ×ˢ C₂))
      (newtonStep (withLp2MapPair f₁ f₂) (withLp2A A₁ A₂) y)).Nonempty := by
    rcases hQ₁.1 with ⟨p₁, hp₁⟩
    rcases hQ₂.1 with ⟨p₂, hp₂⟩
    refine ⟨(WithLp.equiv 2 (E₁ × E₂)).symm (p₁, p₂), mem_fixedPointsOn_iff.mpr
      ⟨⟨(p₁, p₂), ⟨(mem_fixedPointsOn_iff.mp hp₁).1, (mem_fixedPointsOn_iff.mp hp₂).1⟩, rfl⟩,
      ?_⟩⟩
    change newtonStep (withLp2MapPair f₁ f₂) (withLp2A A₁ A₂) y _ = _
    rw [withLp2_newtonStep]
    exact WithLp.ofLp_injective 2
      (Prod.ext (mem_fixedPointsOn_iff.mp hp₁).2 (mem_fixedPointsOn_iff.mp hp₂).2)
  refine ⟨hne, isQuasiNonexpansiveOn_iff.mpr ⟨hne, ?_⟩⟩
  rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁ : x₁ ∈ C₁, hx₂ : x₂ ∈ C₂⟩, rfl⟩ p hp
  obtain ⟨hp1_fix, hp2_fix⟩ := mem_fixedPointsOn_fst_snd_of_withLp2 hp
  rw [withLp2_newtonStep, withLp2_dist_prod_le, withLp2_dist_prod_le]
  change √(‖newtonStep f₁ A₁ y.ofLp.1 x₁ - p.ofLp.1‖ ^ 2 +
      ‖newtonStep f₂ A₂ y.ofLp.2 x₂ - p.ofLp.2‖ ^ 2) ≤
    √(‖x₁ - p.ofLp.1‖ ^ 2 + ‖x₂ - p.ofLp.2‖ ^ 2)
  have h1 := (isQuasiNonexpansiveOn_iff.mp hQ₁.2).2 hx₁ hp1_fix
  have h2 := (isQuasiNonexpansiveOn_iff.mp hQ₂.2).2 hx₂ hp2_fix
  refine Real.sqrt_le_sqrt ?_
  have hs1 := sq_le_sq' (by linarith [norm_nonneg (newtonStep f₁ A₁ y.ofLp.1 x₁ - p.ofLp.1)]) h1
  have hs2 := sq_le_sq' (by linarith [norm_nonneg (newtonStep f₂ A₂ y.ofLp.2 x₂ - p.ofLp.2)]) h2
  exact add_le_add hs1 hs2

private lemma hasQNEPropAWitness_prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] {U₁ : Set E₁} {U₂ : Set E₂} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    {a : E₁} {b : E₂} {s₁ s₂ : ℝ} {C₁ : Set E₁} {C₂ : Set E₂} {A₁ : F₁ → E₁} {A₂ : F₂ → E₂}
    (h₁ : HasQNEPropAWitness U₁ f₁ a s₁ C₁ A₁) (h₂ : HasQNEPropAWitness U₂ f₂ b s₂ C₂ A₂) :
    HasQNEPropAWitness ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      (withLp2MapPair f₁ f₂) ((WithLp.equiv 2 (E₁ × E₂)).symm (a, b)) (min s₁ s₂)
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (C₁ ×ˢ C₂)) (withLp2A A₁ A₂) := by
  refine ⟨withLp2_product_witnessBase h₁.1 h₂.1, fun y hy ↦ ?_⟩
  obtain ⟨hy1, hy2⟩ := mem_ball_fst_snd_of_withLp2 hy
  rcases h₁.2 y.ofLp.1 hy1 with ⟨hm₁, hQ₁⟩
  rcases h₂.2 y.ofLp.2 hy2 with ⟨hm₂, hQ₂⟩
  exact ⟨mapsTo_newtonStep_prod_withLp hm₁ hm₂, qne_newtonStep_prod_withLp hQ₁ hQ₂⟩

private lemma hasWeakPropAWitness_prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] {U₁ : Set E₁} {U₂ : Set E₂} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    {a : E₁} {b : E₂} {s₁ s₂ : ℝ} {C₁ : Set E₁} {C₂ : Set E₂} {A₁ : F₁ → E₁} {A₂ : F₂ → E₂}
    (h₁ : HasWeakPropAWitness U₁ f₁ a s₁ C₁ A₁) (h₂ : HasWeakPropAWitness U₂ f₂ b s₂ C₂ A₂) :
    HasWeakPropAWitness ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      (withLp2MapPair f₁ f₂) ((WithLp.equiv 2 (E₁ × E₂)).symm (a, b)) (min s₁ s₂)
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (C₁ ×ˢ C₂)) (withLp2A A₁ A₂) := by
  refine ⟨withLp2_product_witnessBase h₁.1 h₂.1, fun y hy ↦ ?_⟩
  obtain ⟨hy1, hy2⟩ := mem_ball_fst_snd_of_withLp2 hy
  rcases h₁.2 y.ofLp.1 hy1 with ⟨hm₁, hd₁⟩
  rcases h₂.2 y.ofLp.2 hy2 with ⟨hm₂, hd₂⟩
  refine ⟨mapsTo_newtonStep_prod_withLp hm₁ hm₂, ?_⟩
  rcases hd₁ with hemp₁ | hQ₁
  · refine Or.inl (eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_)
    have hp1 := (mem_fixedPointsOn_fst_snd_of_withLp2 hp).1
    rw [hemp₁] at hp1
    exact hp1
  · rcases hd₂ with hemp₂ | hQ₂
    · refine Or.inl (eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_)
      have hp2 := (mem_fixedPointsOn_fst_snd_of_withLp2 hp).2
      rw [hemp₂] at hp2
      exact hp2
    · exact Or.inr (qne_newtonStep_prod_withLp hQ₁ hQ₂)

/-- Symmetric pairing for strong Property $\mathsf{A}$: if $f^1$ has strong Property $\mathsf{A}$
at $a \in U_1$ and $f^2$ has strong Property $\mathsf{A}$ at $b \in U_2$, then $(f^1, f^2)$ on
`WithLp 2 (E₁ × E₂)` has strong Property $\mathsf{A}$ at $(a, b)$. -/
theorem HasStrongPropAAt.prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] {U₁ : Set E₁} {U₂ : Set E₂} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    {a : E₁} {b : E₂} (h₁ : HasStrongPropAAt U₁ f₁ a) (h₂ : HasStrongPropAAt U₂ f₂ b) :
    HasStrongPropAAt ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦ (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2))
      ((WithLp.equiv 2 (E₁ × E₂)).symm (a, b)) := by
  rcases h₁ with ⟨s₁, C₁, A₁, hW₁⟩
  rcases h₂ with ⟨s₂, C₂, A₂, hW₂⟩
  exact ⟨min s₁ s₂, (WithLp.equiv 2 (E₁ × E₂)).symm '' (C₁ ×ˢ C₂), withLp2A A₁ A₂,
    hasStrongPropAWitness_prod_withLp hW₁ hW₂⟩

/-- Symmetric pairing for nonexpansive Property $\mathsf{A}$ on `WithLp 2` products. -/
theorem HasPropAAt.prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] {U₁ : Set E₁} {U₂ : Set E₂} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    {a : E₁} {b : E₂} (h₁ : HasPropAAt U₁ f₁ a) (h₂ : HasPropAAt U₂ f₂ b) :
    HasPropAAt ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦ (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2))
      ((WithLp.equiv 2 (E₁ × E₂)).symm (a, b)) := by
  rcases h₁ with ⟨s₁, C₁, A₁, hW₁⟩
  rcases h₂ with ⟨s₂, C₂, A₂, hW₂⟩
  exact ⟨min s₁ s₂, (WithLp.equiv 2 (E₁ × E₂)).symm '' (C₁ ×ˢ C₂), withLp2A A₁ A₂,
    hasPropAWitness_prod_withLp hW₁ hW₂⟩

/-- Symmetric pairing for weakly-continuous Property $\mathsf{A}$ on `WithLp 2` products. -/
theorem HasWeaklyContPropAAt.prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {U₁ : Set E₁} {U₂ : Set E₂}
    {f₁ : E₁ → F₁} {f₂ : E₂ → F₂} {a : E₁} {b : E₂} (h₁ : HasWeaklyContPropAAt U₁ f₁ a)
    (h₂ : HasWeaklyContPropAAt U₂ f₂ b) :
    HasWeaklyContPropAAt ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦ (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2))
      ((WithLp.equiv 2 (E₁ × E₂)).symm (a, b)) := by
  rcases h₁ with ⟨s₁, C₁, A₁, hW₁⟩
  rcases h₂ with ⟨s₂, C₂, A₂, hW₂⟩
  exact ⟨min s₁ s₂, (WithLp.equiv 2 (E₁ × E₂)).symm '' (C₁ ×ˢ C₂), withLp2A A₁ A₂,
    hasWeaklyContPropAWitness_prod_withLp hW₁ hW₂⟩

/-- Symmetric pairing for quasi-nonexpansive Property $\mathsf{A}$ on `WithLp 2` products. -/
theorem HasQNEPropAAt.prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] {U₁ : Set E₁} {U₂ : Set E₂} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    {a : E₁} {b : E₂} (h₁ : HasQNEPropAAt U₁ f₁ a) (h₂ : HasQNEPropAAt U₂ f₂ b) :
    HasQNEPropAAt ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦ (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2))
      ((WithLp.equiv 2 (E₁ × E₂)).symm (a, b)) := by
  rcases h₁ with ⟨s₁, C₁, A₁, hW₁⟩
  rcases h₂ with ⟨s₂, C₂, A₂, hW₂⟩
  exact ⟨min s₁ s₂, (WithLp.equiv 2 (E₁ × E₂)).symm '' (C₁ ×ˢ C₂), withLp2A A₁ A₂,
    hasQNEPropAWitness_prod_withLp hW₁ hW₂⟩

/-- Symmetric pairing for weak Property $\mathsf{A}$ on `WithLp 2` products. -/
theorem HasWeakPropAAt.prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] {U₁ : Set E₁} {U₂ : Set E₂} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    {a : E₁} {b : E₂} (h₁ : HasWeakPropAAt U₁ f₁ a) (h₂ : HasWeakPropAAt U₂ f₂ b) :
    HasWeakPropAAt ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦ (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2))
      ((WithLp.equiv 2 (E₁ × E₂)).symm (a, b)) := by
  rcases h₁ with ⟨s₁, C₁, A₁, hW₁⟩
  rcases h₂ with ⟨s₂, C₂, A₂, hW₂⟩
  exact ⟨min s₁ s₂, (WithLp.equiv 2 (E₁ × E₂)).symm '' (C₁ ×ˢ C₂), withLp2A A₁ A₂,
    hasWeakPropAWitness_prod_withLp hW₁ hW₂⟩

private lemma onAllScales_prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {U₁ R₁ : Set E₁} {U₂ R₂ : Set E₂}
    {P₁ : E₁ → ℝ → Set E₁ → (F₁ → E₁) → Prop}
    {P₂ : E₂ → ℝ → Set E₂ → (F₂ → E₂) → Prop}
    {P₁₂ : WithLp 2 (E₁ × E₂) → ℝ → Set (WithLp 2 (E₁ × E₂)) →
      (WithLp 2 (F₁ × F₂) → WithLp 2 (E₁ × E₂)) → Prop}
    (hpair : ∀ {a b s₁ s₂ C₁ C₂ A₁ A₂}, P₁ a s₁ C₁ A₁ → P₂ b s₂ C₂ A₂ →
      P₁₂ ((WithLp.equiv 2 (E₁ × E₂)).symm (a, b)) (min s₁ s₂)
        ((WithLp.equiv 2 (E₁ × E₂)).symm '' (C₁ ×ˢ C₂)) (withLp2A A₁ A₂))
    (h₁ : R₁ ⊆ U₁ ∧ ∀ a ∈ R₁, ∀ V₁ : Set E₁, IsOpen V₁ → a ∈ V₁ → V₁ ⊆ U₁ →
      ∃ s₁ C₁ A₁, C₁ ⊆ V₁ ∧ P₁ a s₁ C₁ A₁)
    (h₂ : R₂ ⊆ U₂ ∧ ∀ b ∈ R₂, ∀ V₂ : Set E₂, IsOpen V₂ → b ∈ V₂ → V₂ ⊆ U₂ →
      ∃ s₂ C₂ A₂, C₂ ⊆ V₂ ∧ P₂ b s₂ C₂ A₂) :
    (WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ R₂) ⊆
      (WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂) ∧
      ∀ p ∈ (WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ R₂),
        ∀ V : Set (WithLp 2 (E₁ × E₂)), IsOpen V → p ∈ V →
          V ⊆ (WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂) →
          ∃ s C A, C ⊆ V ∧ P₁₂ p s C A := by
  let e := (WithLp.equiv 2 (E₁ × E₂)).symm
  have he_cont : Continuous e := WithLp.prod_continuous_toLp 2 E₁ E₂
  refine ⟨image_mono (prod_mono h₁.1 h₂.1), ?_⟩
  rintro _ ⟨⟨a, b⟩, ⟨haR : a ∈ R₁, hbR : b ∈ R₂⟩, rfl⟩ V hV habV hVU
  have hpre_open : IsOpen (e ⁻¹' V) := hV.preimage he_cont
  obtain ⟨V₁, V₂, hV₁, hV₂, haV₁, hbV₂, hprod_sub⟩ :=
    isOpen_prod_iff.mp hpre_open a b habV
  have hprod_U : V₁ ×ˢ V₂ ⊆ U₁ ×ˢ U₂ := fun q hq ↦ by
    have heqV : e q ∈ V := hprod_sub hq
    rcases hVU heqV with ⟨q', hq'U, hq'eq⟩
    exact e.injective hq'eq ▸ hq'U
  have hV₁U : V₁ ⊆ U₁ := fun z hz ↦ by
    have hmem : (z, b) ∈ V₁ ×ˢ V₂ := ⟨hz, hbV₂⟩
    exact (hprod_U hmem).1
  have hV₂U : V₂ ⊆ U₂ := fun w hw ↦ by
    have hmem : (a, w) ∈ V₁ ×ˢ V₂ := ⟨haV₁, hw⟩
    exact (hprod_U hmem).2
  obtain ⟨s₁, C₁, A₁, hC₁V₁, hW₁⟩ := h₁.2 a haR V₁ hV₁ haV₁ hV₁U
  obtain ⟨s₂, C₂, A₂, hC₂V₂, hW₂⟩ := h₂.2 b hbR V₂ hV₂ hbV₂ hV₂U
  refine ⟨min s₁ s₂, e '' (C₁ ×ˢ C₂), withLp2A A₁ A₂, ?_, hpair hW₁ hW₂⟩
  rintro _ ⟨⟨z, w⟩, ⟨hzC : z ∈ C₁, hwC : w ∈ C₂⟩, rfl⟩
  have hmem : (z, w) ∈ V₁ ×ˢ V₂ := ⟨hC₁V₁ hzC, hC₂V₂ hwC⟩
  exact hprod_sub hmem

/-- Symmetric pairing for strong Property $\mathsf{A}$ on all scales on `WithLp 2` products. -/
theorem HasStrongPropAOnAllScales.prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] {U₁ R₁ : Set E₁} {U₂ R₂ : Set E₂} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    (h₁ : HasStrongPropAOnAllScales U₁ R₁ f₁) (h₂ : HasStrongPropAOnAllScales U₂ R₂ f₂) :
    HasStrongPropAOnAllScales
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ R₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦ (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  onAllScales_prod_withLp hasStrongPropAWitness_prod_withLp h₁ h₂

/-- Symmetric pairing for nonexpansive Property $\mathsf{A}$ on all scales on `WithLp 2`
products. -/
theorem HasPropAOnAllScales.prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] {U₁ R₁ : Set E₁} {U₂ R₂ : Set E₂} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    (h₁ : HasPropAOnAllScales U₁ R₁ f₁) (h₂ : HasPropAOnAllScales U₂ R₂ f₂) :
    HasPropAOnAllScales
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ R₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦ (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  onAllScales_prod_withLp hasPropAWitness_prod_withLp h₁ h₂

/-- Symmetric pairing for weakly-continuous Property $\mathsf{A}$ on all scales on `WithLp 2`
products. -/
theorem HasWeaklyContPropAOnAllScales.prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {U₁ R₁ : Set E₁}
    {U₂ R₂ : Set E₂} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    (h₁ : HasWeaklyContPropAOnAllScales U₁ R₁ f₁)
    (h₂ : HasWeaklyContPropAOnAllScales U₂ R₂ f₂) :
    HasWeaklyContPropAOnAllScales
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ R₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦ (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  onAllScales_prod_withLp hasWeaklyContPropAWitness_prod_withLp h₁ h₂

/-- Symmetric pairing for quasi-nonexpansive Property $\mathsf{A}$ on all scales on `WithLp 2`
products. -/
theorem HasQNEPropAOnAllScales.prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] {U₁ R₁ : Set E₁} {U₂ R₂ : Set E₂} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    (h₁ : HasQNEPropAOnAllScales U₁ R₁ f₁) (h₂ : HasQNEPropAOnAllScales U₂ R₂ f₂) :
    HasQNEPropAOnAllScales
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ R₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦ (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  onAllScales_prod_withLp hasQNEPropAWitness_prod_withLp h₁ h₂

/-- Symmetric pairing for weak Property $\mathsf{A}$ on all scales on `WithLp 2` products. -/
theorem HasWeakPropAOnAllScales.prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] {U₁ R₁ : Set E₁} {U₂ R₂ : Set E₂} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    (h₁ : HasWeakPropAOnAllScales U₁ R₁ f₁) (h₂ : HasWeakPropAOnAllScales U₂ R₂ f₂) :
    HasWeakPropAOnAllScales
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ R₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦ (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  onAllScales_prod_withLp hasWeakPropAWitness_prod_withLp h₁ h₂

private lemma prod_scale_le_factor {m κ r d c η : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hmc : m ≤ c * η) (hc : 0 ≤ c) (hd_upper : d ≤ κ * r) {dᵢ : ℝ} (hd_lower : η * r ≤ dᵢ) :
    (m / κ) * d ≤ c * dᵢ := by
  calc
    (m / κ) * d ≤ (m / κ) * (κ * r) :=
        mul_le_mul_of_nonneg_left hd_upper (div_nonneg hm hκ.le)
    _ = m * r := by
        have := hκ.ne'
        field_simp
    _ ≤ (c * η) * r := mul_le_mul_of_nonneg_right hmc hr
    _ = c * (η * r) := by ring
    _ ≤ c * dᵢ := mul_le_mul_of_nonneg_left hd_lower hc

private def isLocallyUniformlyFor {E F : Type*} [NormedAddCommGroup E] (U R : Set E)
    (W : E → ℝ → Set E → (F → E) → Prop) : Prop :=
  R ⊆ U ∧ ∀ x ∈ U, ∃ U_x, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
    ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
      ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
        W a s C A ∧ closedBall a (β * diam C) ⊆ C ∧
          α * diam C ≤ s ∧ η * r ≤ diam C ∧ diam C ≤ γ * r

private lemma locallyUniformly_prod_withLp {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
    {U₁ R₁ : Set E₁} {U₂ R₂ : Set E₂}
    {W₁ : E₁ → ℝ → Set E₁ → (F₁ → E₁) → Prop}
    {W₂ : E₂ → ℝ → Set E₂ → (F₂ → E₂) → Prop}
    {W₁₂ : WithLp 2 (E₁ × E₂) → ℝ → Set (WithLp 2 (E₁ × E₂)) →
      (WithLp 2 (F₁ × F₂) → WithLp 2 (E₁ × E₂)) → Prop}
    (hbase₁ : ∀ {a s₁ C₁ A₁}, W₁ a s₁ C₁ A₁ → IsPropAWitnessBase U₁ a s₁ C₁ A₁)
    (hbase₂ : ∀ {b s₂ C₂ A₂}, W₂ b s₂ C₂ A₂ → IsPropAWitnessBase U₂ b s₂ C₂ A₂)
    (hpair : ∀ {a b s₁ s₂ C₁ C₂ A₁ A₂}, W₁ a s₁ C₁ A₁ → W₂ b s₂ C₂ A₂ →
      W₁₂ ((WithLp.equiv 2 (E₁ × E₂)).symm (a, b)) (min s₁ s₂)
        ((WithLp.equiv 2 (E₁ × E₂)).symm '' (C₁ ×ˢ C₂)) (withLp2A A₁ A₂))
    (h₁ : isLocallyUniformlyFor U₁ R₁ W₁) (h₂ : isLocallyUniformlyFor U₂ R₂ W₂) :
    isLocallyUniformlyFor
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ R₂)) W₁₂ := by
  let e := (WithLp.equiv 2 (E₁ × E₂)).symm
  let eH : (E₁ × E₂) ≃ₜ WithLp 2 (E₁ × E₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toHomeomorph
  have heH_eq : (eH : E₁ × E₂ → WithLp 2 (E₁ × E₂)) = e := rfl
  refine ⟨image_mono (prod_mono h₁.1 h₂.1), fun p hp ↦ ?_⟩
  rcases hp with ⟨⟨x₁, x₂⟩, ⟨hx₁ : x₁ ∈ U₁, hx₂ : x₂ ∈ U₂⟩, rfl⟩
  obtain ⟨U₁x, hU₁x, hx₁U, hU₁xU, α₁, hα₁, β₁, hβ₁, η₁, hη₁, γ₁, hγ₁, r₁, hr₁, hηγ₁, hall₁⟩ :=
    h₁.2 x₁ hx₁
  obtain ⟨U₂x, hU₂x, hx₂U, hU₂xU, α₂, hα₂, β₂, hβ₂, η₂, hη₂, γ₂, hγ₂, r₂, hr₂, hηγ₂, hall₂⟩ :=
    h₂.2 x₂ hx₂
  let Ux : Set (WithLp 2 (E₁ × E₂)) := e '' (U₁x ×ˢ U₂x)
  let κ : ℝ := √(γ₁ ^ 2 + γ₂ ^ 2)
  let α : ℝ := min (α₁ * η₁) (α₂ * η₂) / κ
  let β : ℝ := min (β₁ * η₁) (β₂ * η₂) / κ
  let η : ℝ := max η₁ η₂
  let r₀ : ℝ := min r₁ r₂
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by positivity)
  have hle_γ₁_κ : γ₁ ≤ κ := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hle_γ₂_κ : γ₂ ≤ κ := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  refine ⟨Ux, (heH_eq ▸ eH.isOpen_image).mpr (hU₁x.prod hU₂x), ⟨(x₁, x₂), ⟨hx₁U, hx₂U⟩, rfl⟩,
    image_mono (prod_mono hU₁xU hU₂xU), α, by dsimp [α]; positivity,
    β, by dsimp [β]; positivity, η, by dsimp [η]; positivity,
    κ, hκ_pos, r₀, lt_min hr₁ hr₂,
    max_le (hηγ₁.trans hle_γ₁_κ) (hηγ₂.trans hle_γ₂_κ), fun p ⟨hpUx, hpR⟩ r hr ↦ ?_⟩
  rcases hpUx with ⟨⟨a, b⟩, ⟨haU : a ∈ U₁x, hbU : b ∈ U₂x⟩, rfl⟩
  rcases hpR with ⟨⟨a', b'⟩, ⟨haR' : a' ∈ R₁, hbR' : b' ∈ R₂⟩, heq_ab⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e.injective heq_ab)
  obtain ⟨s₁, C₁, A₁, hW₁, hball₁, hs₁, hηr₁, hγr₁⟩ :=
    hall₁ a' ⟨haU, haR'⟩ r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
  obtain ⟨s₂, C₂, A₂, hW₂, hball₂, hs₂, hηr₂, hγr₂⟩ :=
    hall₂ b' ⟨hbU, hbR'⟩ r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
  let C : Set (WithLp 2 (E₁ × E₂)) := e '' (C₁ ×ˢ C₂)
  have hb₁ : IsPropAWitnessBase U₁ a' s₁ C₁ A₁ := hbase₁ hW₁
  have hb₂ : IsPropAWitnessBase U₂ b' s₂ C₂ A₂ := hbase₂ hW₂
  have hb_prod := withLp2_product_witnessBase hb₁ hb₂
  have hdiam_C_upper : diam C ≤ √((diam C₁) ^ 2 + (diam C₂) ^ 2) := by
    refine diam_le_of_forall_dist_le (Real.sqrt_nonneg _) ?_
    rintro _ ⟨⟨z₁, z₂⟩, ⟨hz₁ : z₁ ∈ C₁, hz₂ : z₂ ∈ C₂⟩, rfl⟩
      _ ⟨⟨w₁, w₂⟩, ⟨hw₁ : w₁ ∈ C₁, hw₂ : w₂ ∈ C₂⟩, rfl⟩
    rw [dist_eq_norm, withLp2_norm_sub_symm]
    have hd1 : ‖z₁ - w₁‖ ≤ diam C₁ :=
      dist_eq_norm z₁ w₁ ▸ dist_le_diam_of_mem hb₁.2.2.2.1 hz₁ hw₁
    have hd2 : ‖z₂ - w₂‖ ≤ diam C₂ :=
      dist_eq_norm z₂ w₂ ▸ dist_le_diam_of_mem hb₂.2.2.2.1 hz₂ hw₂
    refine Real.sqrt_le_sqrt (add_le_add
      (sq_le_sq' (by linarith [norm_nonneg (z₁ - w₁)]) hd1)
      (sq_le_sq' (by linarith [norm_nonneg (z₂ - w₂)]) hd2))
  have hdiam_C_lower1 : diam C₁ ≤ diam C := by
    refine diam_le_of_forall_dist_le diam_nonneg fun z₁ hz₁ w₁ hw₁ ↦ ?_
    have h1 : e (z₁, b') ∈ C := ⟨(z₁, b'), ⟨hz₁, hb₂.mem_C⟩, rfl⟩
    have h2 : e (w₁, b') ∈ C := ⟨(w₁, b'), ⟨hw₁, hb₂.mem_C⟩, rfl⟩
    have heq : dist (e (z₁, b')) (e (w₁, b')) = dist z₁ w₁ := by
      rw [dist_eq_norm, dist_eq_norm, withLp2_norm_sub_symm]
      simp [Real.sqrt_sq (norm_nonneg _)]
    rw [← heq]
    exact dist_le_diam_of_mem hb_prod.2.2.2.1 h1 h2
  have hdiam_C_lower2 : diam C₂ ≤ diam C := by
    refine diam_le_of_forall_dist_le diam_nonneg fun z₂ hz₂ w₂ hw₂ ↦ ?_
    have h1 : e (a', z₂) ∈ C := ⟨(a', z₂), ⟨hb₁.mem_C, hz₂⟩, rfl⟩
    have h2 : e (a', w₂) ∈ C := ⟨(a', w₂), ⟨hb₁.mem_C, hw₂⟩, rfl⟩
    have heq : dist (e (a', z₂)) (e (a', w₂)) = dist z₂ w₂ := by
      rw [dist_eq_norm, dist_eq_norm, withLp2_norm_sub_symm]
      simp [Real.sqrt_sq (norm_nonneg _)]
    rw [← heq]
    exact dist_le_diam_of_mem hb_prod.2.2.2.1 h1 h2
  have hdiam_C_γr : diam C ≤ κ * r := by
    refine hdiam_C_upper.trans ?_
    rw [← Real.sqrt_sq hr.1.le, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hsq1 : diam C₁ ^ 2 ≤ (γ₁ * r) ^ 2 :=
      sq_le_sq' (by linarith [diam_nonneg (s := C₁)]) hγr₁
    have hsq2 : diam C₂ ^ 2 ≤ (γ₂ * r) ^ 2 :=
      sq_le_sq' (by linarith [diam_nonneg (s := C₂)]) hγr₂
    linarith [show (γ₁ ^ 2 + γ₂ ^ 2) * r ^ 2 = (γ₁ * r) ^ 2 + (γ₂ * r) ^ 2 by ring]
  refine ⟨min s₁ s₂, C, withLp2A A₁ A₂, hpair hW₁ hW₂, ?_, ?_, ?_, hdiam_C_γr⟩
  · intro q hq
    rw [mem_closedBall, dist_eq_norm, withLp2_dist_prod_le] at hq
    change √(‖q.ofLp.1 - a'‖ ^ 2 + ‖q.ofLp.2 - b'‖ ^ 2) ≤ β * diam C at hq
    have hq1_le : dist q.ofLp.1 a' ≤ β₁ * diam C₁ := by
      rw [dist_eq_norm]
      have h1 : ‖q.ofLp.1 - a'‖ ≤ √(‖q.ofLp.1 - a'‖ ^ 2 + ‖q.ofLp.2 - b'‖ ^ 2) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
      exact (h1.trans hq).trans (prod_scale_le_factor hκ_pos hr.1.le
        (le_min (by positivity) (by positivity)) (min_le_left _ _) hβ₁.le hdiam_C_γr hηr₁)
    have hq2_le : dist q.ofLp.2 b' ≤ β₂ * diam C₂ := by
      rw [dist_eq_norm]
      have h2 : ‖q.ofLp.2 - b'‖ ≤ √(‖q.ofLp.1 - a'‖ ^ 2 + ‖q.ofLp.2 - b'‖ ^ 2) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
      exact (h2.trans hq).trans (prod_scale_le_factor hκ_pos hr.1.le
        (le_min (by positivity) (by positivity)) (min_le_right _ _) hβ₂.le hdiam_C_γr hηr₂)
    exact ⟨(q.ofLp.1, q.ofLp.2), ⟨hball₁ hq1_le, hball₂ hq2_le⟩,
      WithLp.ofLp_injective 2 (Prod.ext rfl rfl)⟩
  · exact le_min
      ((prod_scale_le_factor hκ_pos hr.1.le (le_min (by positivity) (by positivity))
        (min_le_left _ _) hα₁.le hdiam_C_γr hηr₁).trans hs₁)
      ((prod_scale_le_factor hκ_pos hr.1.le (le_min (by positivity) (by positivity))
        (min_le_right _ _) hα₂.le hdiam_C_γr hηr₂).trans hs₂)
  · rw [show η * r = max (η₁ * r) (η₂ * r) from max_mul_of_nonneg η₁ η₂ hr.1.le]
    exact max_le (hηr₁.trans hdiam_C_lower1) (hηr₂.trans hdiam_C_lower2)

/-- Symmetric pairing for strong Property $\mathsf{A}$ locally uniformly on all scales on
`WithLp 2` products. -/
theorem HasStrongPropALocallyUniformly.prod_withLp {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
    {U₁ R₁ : Set E₁} {U₂ R₂ : Set E₂} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    (h₁ : HasStrongPropALocallyUniformly U₁ R₁ f₁)
    (h₂ : HasStrongPropALocallyUniformly U₂ R₂ f₂) :
    HasStrongPropALocallyUniformly
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ R₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦
        (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  hasStrongPropALocallyUniformly_iff.mpr (locallyUniformly_prod_withLp
    (fun h ↦ (hasStrongPropAWitness_iff.mp h).1)
    (fun h ↦ (hasStrongPropAWitness_iff.mp h).1)
    hasStrongPropAWitness_prod_withLp
    (hasStrongPropALocallyUniformly_iff.mp h₁)
    (hasStrongPropALocallyUniformly_iff.mp h₂))

/-- Symmetric pairing for nonexpansive Property $\mathsf{A}$ locally uniformly on all scales on
`WithLp 2` products. -/
theorem HasPropALocallyUniformly.prod_withLp {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
    {U₁ R₁ : Set E₁} {U₂ R₂ : Set E₂} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    (h₁ : HasPropALocallyUniformly U₁ R₁ f₁)
    (h₂ : HasPropALocallyUniformly U₂ R₂ f₂) :
    HasPropALocallyUniformly
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ R₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦
        (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  hasPropALocallyUniformly_iff.mpr (locallyUniformly_prod_withLp
    (fun h ↦ (hasPropAWitness_iff.mp h).1)
    (fun h ↦ (hasPropAWitness_iff.mp h).1)
    hasPropAWitness_prod_withLp
    (hasPropALocallyUniformly_iff.mp h₁)
    (hasPropALocallyUniformly_iff.mp h₂))

/-- Symmetric pairing for weakly-continuous Property $\mathsf{A}$ locally uniformly on all scales
on `WithLp 2` products. -/
theorem HasWeaklyContPropALocallyUniformly.prod_withLp {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {U₁ R₁ : Set E₁} {U₂ R₂ : Set E₂} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    (h₁ : HasWeaklyContPropALocallyUniformly U₁ R₁ f₁)
    (h₂ : HasWeaklyContPropALocallyUniformly U₂ R₂ f₂) :
    HasWeaklyContPropALocallyUniformly
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ R₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦
        (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  hasWeaklyContPropALocallyUniformly_iff.mpr (locallyUniformly_prod_withLp
    (fun h ↦ (hasPropAWitness_iff.mp (hasWeaklyContPropAWitness_iff.mp h).1).1)
    (fun h ↦ (hasPropAWitness_iff.mp (hasWeaklyContPropAWitness_iff.mp h).1).1)
    hasWeaklyContPropAWitness_prod_withLp
    (hasWeaklyContPropALocallyUniformly_iff.mp h₁)
    (hasWeaklyContPropALocallyUniformly_iff.mp h₂))

/-- Symmetric pairing for quasi-nonexpansive Property $\mathsf{A}$ locally uniformly on all scales
on `WithLp 2` products. -/
theorem HasQNEPropALocallyUniformly.prod_withLp {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
    {U₁ R₁ : Set E₁} {U₂ R₂ : Set E₂} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    (h₁ : HasQNEPropALocallyUniformly U₁ R₁ f₁)
    (h₂ : HasQNEPropALocallyUniformly U₂ R₂ f₂) :
    HasQNEPropALocallyUniformly
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ R₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦
        (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  hasQNEPropALocallyUniformly_iff.mpr (locallyUniformly_prod_withLp
    (fun h ↦ (hasQNEPropAWitness_iff.mp h).1)
    (fun h ↦ (hasQNEPropAWitness_iff.mp h).1)
    hasQNEPropAWitness_prod_withLp
    (hasQNEPropALocallyUniformly_iff.mp h₁)
    (hasQNEPropALocallyUniformly_iff.mp h₂))

/-- Symmetric pairing for weak Property $\mathsf{A}$ locally uniformly on all scales on `WithLp 2`
products. -/
theorem HasWeakPropALocallyUniformly.prod_withLp {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
    {U₁ R₁ : Set E₁} {U₂ R₂ : Set E₂} {f₁ : E₁ → F₁} {f₂ : E₂ → F₂}
    (h₁ : HasWeakPropALocallyUniformly U₁ R₁ f₁)
    (h₂ : HasWeakPropALocallyUniformly U₂ R₂ f₂) :
    HasWeakPropALocallyUniformly
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ R₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦
        (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  hasWeakPropALocallyUniformly_iff.mpr (locallyUniformly_prod_withLp
    (fun h ↦ (hasWeakPropAWitness_iff.mp h).1)
    (fun h ↦ (hasWeakPropAWitness_iff.mp h).1)
    hasWeakPropAWitness_prod_withLp
    (hasWeakPropALocallyUniformly_iff.mp h₁)
    (hasWeakPropALocallyUniformly_iff.mp h₂))

private lemma hasStrongLinAWitness_of_contDiffOn {E₂ F₂ : Type*} [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [Nontrivial E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {U₂ : Set E₂} (hU₂ : IsOpen U₂) {f₂ : E₂ → F₂} (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (hinv₂ : ∀ z ∈ U₂, ∃ e : E₂ ≃L[ℝ] F₂, (e : E₂ →L[ℝ] F₂) = fderiv ℝ f₂ z) {b : E₂}
    (hb : b ∈ U₂) : ∃ s₂ C₂ A₂, HasStrongLinAWitness U₂ f₂ b s₂ C₂ A₂ := by
  have h₂_loc := hasStrongLinALocallyUniformly_iff.mp
    (ContDiffOn.hasStrongLinALocallyUniformly hU₂ hf₂ hinv₂)
  obtain ⟨Ux, -, hbUx, -, α, -, β, -, η, -, γ, -, r₀, hr₀, -, hall⟩ := h₂_loc.2 b hb
  obtain ⟨s₂, C₂, A₂, hW₂, -, -, -, -⟩ := hall b ⟨hbUx, hb⟩ r₀ ⟨hr₀, le_rfl⟩
  exact ⟨s₂, C₂, A₂, hW₂⟩

/-- Pairing a map satisfying strong Property $\mathsf{A}$ at $a \in U_1$ with a `ContDiffOn ℝ 1`
map on an open set $U_2$ having invertible derivative everywhere yields strong Property $\mathsf{A}$
at $(a, b)$ on `WithLp 2 (E₁ × E₂)`. -/
theorem ContDiffOn.hasStrongPropAAt_prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [Nontrivial E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {U₁ : Set E₁} {U₂ : Set E₂}
    (hU₂ : IsOpen U₂) {f₁ : E₁ → F₁} {f₂ : E₂ → F₂} {a : E₁} {b : E₂}
    (h₁ : HasStrongPropAAt U₁ f₁ a) (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (hinv₂ : ∀ z ∈ U₂, ∃ e : E₂ ≃L[ℝ] F₂, (e : E₂ →L[ℝ] F₂) = fderiv ℝ f₂ z) (hb : b ∈ U₂) :
    HasStrongPropAAt ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦ (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2))
      ((WithLp.equiv 2 (E₁ × E₂)).symm (a, b)) := by
  obtain ⟨s₂, C₂, A₂, hW₂⟩ := hasStrongLinAWitness_of_contDiffOn hU₂ hf₂ hinv₂ hb
  exact h₁.prod_withLp ⟨s₂, C₂, A₂, hW₂.hasStrongPropAWitness⟩

/-- Pairing a map satisfying nonexpansive Property $\mathsf{A}$ at $a \in U_1$ with a
`ContDiffOn ℝ 1` map on an open set $U_2$ having invertible derivative everywhere yields
Property $\mathsf{A}$ at $(a, b)$ on `WithLp 2 (E₁ × E₂)`. -/
theorem ContDiffOn.hasPropAAt_prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [Nontrivial E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {U₁ : Set E₁} {U₂ : Set E₂}
    (hU₂ : IsOpen U₂) {f₁ : E₁ → F₁} {f₂ : E₂ → F₂} {a : E₁} {b : E₂}
    (h₁ : HasPropAAt U₁ f₁ a) (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (hinv₂ : ∀ z ∈ U₂, ∃ e : E₂ ≃L[ℝ] F₂, (e : E₂ →L[ℝ] F₂) = fderiv ℝ f₂ z) (hb : b ∈ U₂) :
    HasPropAAt ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦ (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2))
      ((WithLp.equiv 2 (E₁ × E₂)).symm (a, b)) := by
  obtain ⟨s₂, C₂, A₂, hW₂⟩ := hasStrongLinAWitness_of_contDiffOn hU₂ hf₂ hinv₂ hb
  exact h₁.prod_withLp ⟨s₂, C₂, A₂, hW₂.hasStrongPropAWitness.hasPropAWitness⟩

/-- Pairing a map satisfying weakly-continuous Property $\mathsf{A}$ at $a \in U_1$ with a
`ContDiffOn ℝ 1` map on an open set $U_2$ having invertible derivative everywhere yields
weakly-continuous Property $\mathsf{A}$ at $(a, b)$ on `WithLp 2 (E₁ × E₂)`. -/
theorem ContDiffOn.hasWeaklyContPropAAt_prod_withLp {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [Nontrivial E₂] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] {U₁ : Set E₁} {U₂ : Set E₂} (hU₂ : IsOpen U₂) {f₁ : E₁ → F₁}
    {f₂ : E₂ → F₂} {a : E₁} {b : E₂} (h₁ : HasWeaklyContPropAAt U₁ f₁ a)
    (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (hinv₂ : ∀ z ∈ U₂, ∃ e : E₂ ≃L[ℝ] F₂, (e : E₂ →L[ℝ] F₂) = fderiv ℝ f₂ z) (hb : b ∈ U₂) :
    HasWeaklyContPropAAt ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦ (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2))
      ((WithLp.equiv 2 (E₁ × E₂)).symm (a, b)) := by
  obtain ⟨s₂, C₂, A₂, hW₂⟩ := hasStrongLinAWitness_of_contDiffOn hU₂ hf₂ hinv₂ hb
  exact h₁.prod_withLp
    (hasWeaklyContPropAAt_iff.mpr ⟨s₂, C₂, A₂, hW₂.hasLinAWitness.hasWeaklyContPropAWitness⟩)

/-- Pairing a map satisfying quasi-nonexpansive Property $\mathsf{A}$ at $a \in U_1$ with a
`ContDiffOn ℝ 1` map on an open subset $U_2$ of a complete nontrivial space $E_2$ having invertible
derivative everywhere yields quasi-nonexpansive Property $\mathsf{A}$ at $(a, b)$. -/
theorem ContDiffOn.hasQNEPropAAt_prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [Nontrivial E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {U₁ : Set E₁} {U₂ : Set E₂} (hU₂ : IsOpen U₂) {f₁ : E₁ → F₁} {f₂ : E₂ → F₂} {a : E₁}
    {b : E₂} (h₁ : HasQNEPropAAt U₁ f₁ a) (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (hinv₂ : ∀ z ∈ U₂, ∃ e : E₂ ≃L[ℝ] F₂, (e : E₂ →L[ℝ] F₂) = fderiv ℝ f₂ z) (hb : b ∈ U₂) :
    HasQNEPropAAt ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦ (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2))
      ((WithLp.equiv 2 (E₁ × E₂)).symm (a, b)) := by
  obtain ⟨s₂, C₂, A₂, hW₂⟩ := hasStrongLinAWitness_of_contDiffOn hU₂ hf₂ hinv₂ hb
  exact h₁.prod_withLp ⟨s₂, C₂, A₂, hW₂.hasStrongPropAWitness.hasQNEPropAWitness⟩

/-- Pairing a map satisfying weak Property $\mathsf{A}$ at $a \in U_1$ with a `ContDiffOn ℝ 1`
map on an open subset $U_2$ of a complete nontrivial space $E_2$ having invertible derivative
everywhere yields weak Property $\mathsf{A}$ at $(a, b)$. -/
theorem ContDiffOn.hasWeakPropAAt_prod_withLp {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [Nontrivial E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {U₁ : Set E₁} {U₂ : Set E₂} (hU₂ : IsOpen U₂) {f₁ : E₁ → F₁} {f₂ : E₂ → F₂} {a : E₁}
    {b : E₂} (h₁ : HasWeakPropAAt U₁ f₁ a) (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (hinv₂ : ∀ z ∈ U₂, ∃ e : E₂ ≃L[ℝ] F₂, (e : E₂ →L[ℝ] F₂) = fderiv ℝ f₂ z) (hb : b ∈ U₂) :
    HasWeakPropAAt ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦ (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2))
      ((WithLp.equiv 2 (E₁ × E₂)).symm (a, b)) := by
  obtain ⟨s₂, C₂, A₂, hW₂⟩ := hasStrongLinAWitness_of_contDiffOn hU₂ hf₂ hinv₂ hb
  exact h₁.prod_withLp
    ⟨s₂, C₂, A₂, hW₂.hasStrongPropAWitness.hasQNEPropAWitness.hasWeakPropAWitness⟩

private lemma hasWeaklyContPropALocallyUniformly_of_hasStrongLinALocallyUniformly {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U R : Set E} {f : E → F} (h : HasStrongLinALocallyUniformly U R f) :
    HasWeaklyContPropALocallyUniformly U R f := by
  rcases hasStrongLinALocallyUniformly_iff.mp h with ⟨hRU, hloc⟩
  refine hasWeaklyContPropALocallyUniformly_iff.mpr ⟨hRU, fun x hx ↦ ?_⟩
  obtain ⟨Ux, hUx, hxU, hUxU, α, hα, β, hβ, η, hη, γ, hγ, r₀, hr₀, hηγ, hall⟩ := hloc x hx
  refine ⟨Ux, hUx, hxU, hUxU, α, hα, β, hβ, η, hη, γ, hγ, r₀, hr₀, hηγ, fun a ha r hr ↦ ?_⟩
  obtain ⟨s, C, A, hW, hball, hs, hηr, hγr⟩ := hall a ha r hr
  exact ⟨s, C, A, hW.hasLinAWitness.hasWeaklyContPropAWitness, hball, hs, hηr, hγr⟩

/-- If $f^1$ satisfies strong Property $\mathsf{A}$ locally uniformly on all scales on
$R_1 \subseteq U_1$ and $f^2$ is `ContDiffOn ℝ 1` with invertible derivative everywhere on an open
set $U_2$, then $(f^1, f^2)$ satisfies strong Property $\mathsf{A}$ locally uniformly on all scales
on $R_1 \times_2 U_2 \subseteq U_1 \times_2 U_2$. -/
theorem ContDiffOn.hasStrongPropALocallyUniformly_prod_withLp {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [Nontrivial E₂] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] {U₁ R₁ : Set E₁} {U₂ : Set E₂} (hU₂ : IsOpen U₂) {f₁ : E₁ → F₁}
    {f₂ : E₂ → F₂} (h₁ : HasStrongPropALocallyUniformly U₁ R₁ f₁) (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (hinv₂ : ∀ z ∈ U₂, ∃ e : E₂ ≃L[ℝ] F₂, (e : E₂ →L[ℝ] F₂) = fderiv ℝ f₂ z) :
    HasStrongPropALocallyUniformly
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦
        (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  h₁.prod_withLp
    (ContDiffOn.hasStrongLinALocallyUniformly hU₂ hf₂ hinv₂).hasStrongPropALocallyUniformly

/-- If $f^1$ satisfies nonexpansive Property $\mathsf{A}$ locally uniformly on all scales on
$R_1 \subseteq U_1$ and $f^2$ is `ContDiffOn ℝ 1` with invertible derivative everywhere on an open
set $U_2$, then $(f^1, f^2)$ satisfies nonexpansive Property $\mathsf{A}$ locally uniformly on all
scales on $R_1 \times_2 U_2 \subseteq U_1 \times_2 U_2$. -/
theorem ContDiffOn.hasPropALocallyUniformly_prod_withLp {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [Nontrivial E₂] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] {U₁ R₁ : Set E₁} {U₂ : Set E₂} (hU₂ : IsOpen U₂) {f₁ : E₁ → F₁}
    {f₂ : E₂ → F₂} (h₁ : HasPropALocallyUniformly U₁ R₁ f₁) (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (hinv₂ : ∀ z ∈ U₂, ∃ e : E₂ ≃L[ℝ] F₂, (e : E₂ →L[ℝ] F₂) = fderiv ℝ f₂ z) :
    HasPropALocallyUniformly
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦
        (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  h₁.prod_withLp
    (ContDiffOn.hasStrongLinALocallyUniformly hU₂ hf₂
      hinv₂).hasStrongPropALocallyUniformly.hasPropALocallyUniformly

/-- If $f^1$ satisfies weakly-continuous Property $\mathsf{A}$ locally uniformly on all scales on
$R_1 \subseteq U_1$ and $f^2$ is `ContDiffOn ℝ 1` with invertible derivative everywhere on an open
set $U_2$, then $(f^1, f^2)$ satisfies weakly-continuous Property $\mathsf{A}$ locally uniformly on
all scales on $R_1 \times_2 U_2 \subseteq U_1 \times_2 U_2$. -/
theorem ContDiffOn.hasWeaklyContPropALocallyUniformly_prod_withLp {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [Nontrivial E₂] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] {U₁ R₁ : Set E₁} {U₂ : Set E₂} (hU₂ : IsOpen U₂) {f₁ : E₁ → F₁}
    {f₂ : E₂ → F₂} (h₁ : HasWeaklyContPropALocallyUniformly U₁ R₁ f₁)
    (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (hinv₂ : ∀ z ∈ U₂, ∃ e : E₂ ≃L[ℝ] F₂, (e : E₂ →L[ℝ] F₂) = fderiv ℝ f₂ z) :
    HasWeaklyContPropALocallyUniformly
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦
        (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  h₁.prod_withLp (hasWeaklyContPropALocallyUniformly_of_hasStrongLinALocallyUniformly
    (ContDiffOn.hasStrongLinALocallyUniformly hU₂ hf₂ hinv₂))

/-- If $f^1$ satisfies quasi-nonexpansive Property $\mathsf{A}$ locally uniformly on all scales on
$R_1 \subseteq U_1$ and $f^2$ is `ContDiffOn ℝ 1` with invertible derivative everywhere on an open
subset $U_2$ of a complete nontrivial space $E_2$, then $(f^1, f^2)$ satisfies quasi-nonexpansive
Property $\mathsf{A}$ locally uniformly on all scales on
$R_1 \times_2 U_2 \subseteq U_1 \times_2 U_2$. -/
theorem ContDiffOn.hasQNEPropALocallyUniformly_prod_withLp {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [Nontrivial E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {U₁ R₁ : Set E₁} {U₂ : Set E₂} (hU₂ : IsOpen U₂)
    {f₁ : E₁ → F₁} {f₂ : E₂ → F₂} (h₁ : HasQNEPropALocallyUniformly U₁ R₁ f₁)
    (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (hinv₂ : ∀ z ∈ U₂, ∃ e : E₂ ≃L[ℝ] F₂, (e : E₂ →L[ℝ] F₂) = fderiv ℝ f₂ z) :
    HasQNEPropALocallyUniformly
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦
        (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  h₁.prod_withLp
    (ContDiffOn.hasStrongLinALocallyUniformly hU₂ hf₂
      hinv₂).hasStrongPropALocallyUniformly.hasQNEPropALocallyUniformly

/-- If $f^1$ satisfies weak Property $\mathsf{A}$ locally uniformly on all scales on
$R_1 \subseteq U_1$ and $f^2$ is `ContDiffOn ℝ 1` with invertible derivative everywhere on an open
subset $U_2$ of a complete nontrivial space $E_2$, then $(f^1, f^2)$ satisfies weak Property
$\mathsf{A}$ locally uniformly on all scales on $R_1 \times_2 U_2 \subseteq U_1 \times_2 U_2$. -/
theorem ContDiffOn.hasWeakPropALocallyUniformly_prod_withLp {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [Nontrivial E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {U₁ R₁ : Set E₁} {U₂ : Set E₂} (hU₂ : IsOpen U₂)
    {f₁ : E₁ → F₁} {f₂ : E₂ → F₂} (h₁ : HasWeakPropALocallyUniformly U₁ R₁ f₁)
    (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (hinv₂ : ∀ z ∈ U₂, ∃ e : E₂ ≃L[ℝ] F₂, (e : E₂ →L[ℝ] F₂) = fderiv ℝ f₂ z) :
    HasWeakPropALocallyUniformly
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦
        (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  h₁.prod_withLp
    (ContDiffOn.hasStrongLinALocallyUniformly hU₂ hf₂
      hinv₂).hasStrongPropALocallyUniformly.hasQNEPropALocallyUniformly.hasWeakPropALocallyUniformly

/-- If $f^1$ satisfies strong Property $\mathsf{A}$ on all scales on $R_1 \subseteq U_1$ and $f^2$
is `ContDiffOn ℝ 1` with invertible derivative everywhere on an open set $U_2$, then $(f^1, f^2)$
satisfies strong Property $\mathsf{A}$ on all scales on
$R_1 \times_2 U_2 \subseteq U_1 \times_2 U_2$. -/
theorem ContDiffOn.hasStrongPropAOnAllScales_prod_withLp {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [Nontrivial E₂] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] {U₁ R₁ : Set E₁} {U₂ : Set E₂} (hU₂ : IsOpen U₂) {f₁ : E₁ → F₁}
    {f₂ : E₂ → F₂} (h₁ : HasStrongPropAOnAllScales U₁ R₁ f₁) (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (hinv₂ : ∀ z ∈ U₂, ∃ e : E₂ ≃L[ℝ] F₂, (e : E₂ →L[ℝ] F₂) = fderiv ℝ f₂ z) :
    HasStrongPropAOnAllScales
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦
        (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  h₁.prod_withLp
    (ContDiffOn.hasStrongLinAOnAllScales hU₂ hf₂ hinv₂).hasStrongPropAOnAllScales

/-- If $f^1$ satisfies nonexpansive Property $\mathsf{A}$ on all scales on $R_1 \subseteq U_1$ and
$f^2$ is `ContDiffOn ℝ 1` with invertible derivative everywhere on an open set $U_2$, then
$(f^1, f^2)$ satisfies nonexpansive Property $\mathsf{A}$ on all scales on
$R_1 \times_2 U_2 \subseteq U_1 \times_2 U_2$. -/
theorem ContDiffOn.hasPropAOnAllScales_prod_withLp {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [Nontrivial E₂] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] {U₁ R₁ : Set E₁} {U₂ : Set E₂} (hU₂ : IsOpen U₂) {f₁ : E₁ → F₁}
    {f₂ : E₂ → F₂} (h₁ : HasPropAOnAllScales U₁ R₁ f₁) (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (hinv₂ : ∀ z ∈ U₂, ∃ e : E₂ ≃L[ℝ] F₂, (e : E₂ →L[ℝ] F₂) = fderiv ℝ f₂ z) :
    HasPropAOnAllScales
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦
        (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  h₁.prod_withLp
    (ContDiffOn.hasStrongLinAOnAllScales hU₂ hf₂
      hinv₂).hasStrongPropAOnAllScales.hasPropAOnAllScales

/-- If $f^1$ satisfies weakly-continuous Property $\mathsf{A}$ on all scales on $R_1 \subseteq U_1$
and $f^2$ is `ContDiffOn ℝ 1` with invertible derivative everywhere on an open set $U_2$, then
$(f^1, f^2)$ satisfies weakly-continuous Property $\mathsf{A}$ on all scales on
$R_1 \times_2 U_2 \subseteq U_1 \times_2 U_2$. -/
theorem ContDiffOn.hasWeaklyContPropAOnAllScales_prod_withLp {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [Nontrivial E₂] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] {U₁ R₁ : Set E₁} {U₂ : Set E₂} (hU₂ : IsOpen U₂) {f₁ : E₁ → F₁}
    {f₂ : E₂ → F₂} (h₁ : HasWeaklyContPropAOnAllScales U₁ R₁ f₁) (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (hinv₂ : ∀ z ∈ U₂, ∃ e : E₂ ≃L[ℝ] F₂, (e : E₂ →L[ℝ] F₂) = fderiv ℝ f₂ z) :
    HasWeaklyContPropAOnAllScales
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦
        (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  h₁.prod_withLp
    (ContDiffOn.hasStrongLinAOnAllScales hU₂ hf₂
      hinv₂).hasLinAOnAllScales.hasWeaklyContPropAOnAllScales

/-- If $f^1$ satisfies quasi-nonexpansive Property $\mathsf{A}$ on all scales on $R_1 \subseteq U_1$
and $f^2$ is `ContDiffOn ℝ 1` with invertible derivative everywhere on an open subset $U_2$ of a
complete nontrivial space $E_2$, then $(f^1, f^2)$ satisfies quasi-nonexpansive Property
$\mathsf{A}$ on all scales on $R_1 \times_2 U_2 \subseteq U_1 \times_2 U_2$. -/
theorem ContDiffOn.hasQNEPropAOnAllScales_prod_withLp {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [Nontrivial E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {U₁ R₁ : Set E₁} {U₂ : Set E₂} (hU₂ : IsOpen U₂)
    {f₁ : E₁ → F₁} {f₂ : E₂ → F₂} (h₁ : HasQNEPropAOnAllScales U₁ R₁ f₁)
    (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (hinv₂ : ∀ z ∈ U₂, ∃ e : E₂ ≃L[ℝ] F₂, (e : E₂ →L[ℝ] F₂) = fderiv ℝ f₂ z) :
    HasQNEPropAOnAllScales
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦
        (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  h₁.prod_withLp
    (ContDiffOn.hasStrongLinAOnAllScales hU₂ hf₂
      hinv₂).hasStrongPropAOnAllScales.hasQNEPropAOnAllScales

/-- If $f^1$ satisfies weak Property $\mathsf{A}$ on all scales on $R_1 \subseteq U_1$ and $f^2$ is
`ContDiffOn ℝ 1` with invertible derivative everywhere on an open subset $U_2$ of a complete
nontrivial space $E_2$, then $(f^1, f^2)$ satisfies weak Property $\mathsf{A}$ on all scales on
$R_1 \times_2 U_2 \subseteq U_1 \times_2 U_2$. -/
theorem ContDiffOn.hasWeakPropAOnAllScales_prod_withLp {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [Nontrivial E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {U₁ R₁ : Set E₁} {U₂ : Set E₂} (hU₂ : IsOpen U₂)
    {f₁ : E₁ → F₁} {f₂ : E₂ → F₂} (h₁ : HasWeakPropAOnAllScales U₁ R₁ f₁)
    (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (hinv₂ : ∀ z ∈ U₂, ∃ e : E₂ ≃L[ℝ] F₂, (e : E₂ →L[ℝ] F₂) = fderiv ℝ f₂ z) :
    HasWeakPropAOnAllScales
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (E₁ × E₂)).symm '' (R₁ ×ˢ U₂))
      (fun x : WithLp 2 (E₁ × E₂) ↦
        (WithLp.equiv 2 (F₁ × F₂)).symm (f₁ x.ofLp.1, f₂ x.ofLp.2)) :=
  h₁.prod_withLp
    (ContDiffOn.hasStrongLinAOnAllScales hU₂ hf₂
      hinv₂).hasStrongPropAOnAllScales.hasQNEPropAOnAllScales.hasWeakPropAOnAllScales

/-- Counterexample to pairing without invertible derivative on the second factor: for
$f^1 = \mathrm{id} : \mathbb{R} \to \mathbb{R}$ (which satisfies strong linear Property $\mathsf{A}$
locally uniformly on all scales) and $f^2 = 0 : \mathbb{R} \to \mathbb{R}$ (which is continuously
differentiable with non-invertible derivative $0$), the product map
$(x_1, x_2) \mapsto (x_1, 0)$ on `WithLp 2 (ℝ × ℝ)` fails even weak Property $\mathsf{A}$ at
$(0, 0)$. -/
theorem exists_counterexample_pair_without_invertible_deriv :
    HasStrongLinALocallyUniformly univ univ (id : ℝ → ℝ) ∧
      ContDiffOn ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) univ ∧
      ¬ HasWeakPropAAt univ
        (fun x : WithLp 2 (ℝ × ℝ) ↦ (WithLp.equiv 2 (ℝ × ℝ)).symm (x.ofLp.1, 0)) 0 := by
  let F : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) :=
    fun x ↦ (WithLp.equiv 2 (ℝ × ℝ)).symm (x.ofLp.1, 0)
  refine ⟨ContDiffOn.hasStrongLinALocallyUniformly isOpen_univ contDiff_id.contDiffOn
    fun a _ ↦ ⟨ContinuousLinearEquiv.refl ℝ ℝ, ?_⟩, contDiff_const.contDiffOn, ?_⟩
  · ext
    simp
  · rintro ⟨s, C, A, hbase, hstep⟩
    have hF0 : F 0 = 0 := WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
    let y : WithLp 2 (ℝ × ℝ) := (WithLp.equiv 2 (ℝ × ℝ)).symm (0, s / 2)
    have hy_ball : y ∈ ball (F 0) s := by
      rw [hF0, mem_ball, dist_zero_right, WithLp.prod_norm_eq_of_L2]
      change √(‖(0 : ℝ)‖ ^ 2 + ‖s / 2‖ ^ 2) < s
      rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _),
        Real.norm_eq_abs, abs_of_pos (half_pos hbase.1)]
      exact half_lt_self hbase.1
    rcases hstep y hy_ball with ⟨hmaps, _⟩
    have hFcont : Continuous F :=
      (WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
        ((continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ)).prodMk continuous_const)
    have hTcont : Continuous (newtonStep F A y) :=
      continuous_id.sub (hbase.2.2.2.2.2.2.1.comp (hFcont.sub continuous_const))
    have hCcomp : IsCompact C := isCompact_of_isClosed_isBounded hbase.2.2.1 hbase.2.2.2.1
    obtain ⟨p, -, hpfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn hCcomp
      hbase.2.2.2.2.1 hbase.nonempty_C hTcont.continuousOn hmaps
    have hFp : F p = y :=
      (isFixedPt_newtonStep_iff hbase.2.2.2.2.2.2.2.1 hbase.2.2.2.2.2.2.2.2).mp hpfix
    have h2 : (F p).ofLp.2 = y.ofLp.2 := congrArg (fun q : WithLp 2 (ℝ × ℝ) ↦ q.ofLp.2) hFp
    have hval : (0 : ℝ) = s / 2 := by simpa [F, y] using h2
    linarith [hbase.1]

end PairingProperty

/-! ### Jump-discontinuity analysis and repaired discontinuous witness -/

section DiscontExamples

/-- The one-dimensional jump-step map $h_a(x) = x - a - c / 2$ for $x \le a$ and
$h_a(x) = x - a + c / 2$ for $x > a$. -/
noncomputable def paperStepExample (a c x : ℝ) : ℝ :=
  if x ≤ a then x - a - c / 2 else x - a + c / 2

/-- Definitional equality for `paperStepExample`. -/
theorem paperStepExample_def (a c : ℝ) :
    paperStepExample a c = fun x ↦ if x ≤ a then x - a - c / 2 else x - a + c / 2 := rfl

/-- Evaluation formula for `paperStepExample`. -/
@[simp, grind =]
theorem paperStepExample_apply (a c x : ℝ) :
    paperStepExample a c x = if x ≤ a then x - a - c / 2 else x - a + c / 2 := rfl

/-- For $|y| \le c / 2$, `newtonStep (paperStepExample a c) id y` maps $[a - c, a + c]$ into
itself. -/
theorem mapsTo_newtonStep_paperStepExample {a c y : ℝ} (hy : |y| ≤ c / 2) :
    MapsTo (newtonStep (paperStepExample a c) id y)
      (Icc (a - c) (a + c)) (Icc (a - c) (a + c)) := by
  intro x _
  have hy1 : -c / 2 ≤ y := by linarith [abs_le.mp hy]
  have hy2 : y ≤ c / 2 := by linarith [abs_le.mp hy]
  simp only [newtonStep_apply, id_eq, paperStepExample_apply]
  split_ifs with hx <;> exact ⟨by linarith, by linarith⟩

/-- For $|y| < c / 2$, `newtonStep (paperStepExample a c) id y` has no fixed points in
$[a - c, a + c]$. -/
theorem fixedPointsOn_newtonStep_paperStepExample_eq_empty {a c y : ℝ} (hy : |y| < c / 2) :
    fixedPointsOn (Icc (a - c) (a + c)) (newtonStep (paperStepExample a c) id y) = ∅ := by
  ext x
  simp only [mem_fixedPointsOn_iff, IsFixedPt, newtonStep_apply, id_eq, paperStepExample_apply,
    mem_empty_iff_false, iff_false, not_and]
  intro _ hfix
  have hy1 : -c / 2 < y := by linarith [abs_lt.mp hy]
  have hy2 : y < c / 2 := by linarith [abs_lt.mp hy]
  split_ifs at hfix <;> linarith

/-- For $c > 0$ and $a \in \mathbb{R}$, `paperStepExample a c` fails weak Property $\mathsf{A}$ at
$a$: at the target value $y = h_a(a) = -c / 2 \in B_s(h_a(a))$, $a \in C$ is a fixed point of
$\tilde{h}_{y, A}$, while for $x = a + \eta \in C$ with $\eta > 0$ sufficiently small,
$|\tilde{h}_{y, A}(x) - a| \to |A(c)| > 0$ whereas $|x - a| = \eta \to 0$, contradicting
quasi-nonexpansiveness. -/
theorem not_hasWeakPropAAt_paperStepExample (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ¬ HasWeakPropAAt univ (paperStepExample a c) a := by
  rintro ⟨s, C, A, hbase, hstep⟩
  have hy0 : paperStepExample a c a ∈ ball (paperStepExample a c a) s := mem_ball_self hbase.1
  rcases hstep (paperStepExample a c a) hy0 with ⟨_, hdisj⟩
  have ha_fix : a ∈
      fixedPointsOn C (newtonStep (paperStepExample a c) A (paperStepExample a c a)) := by
    refine mem_fixedPointsOn_iff.mpr ⟨hbase.mem_C, ?_⟩
    rw [IsFixedPt, newtonStep_apply, sub_self, hbase.2.2.2.2.2.2.2.2, sub_zero]
  rcases hdisj with hemp | hQNE
  · rw [hemp] at ha_fix
    exact ha_fix
  · have hAc_ne : A c ≠ 0 := fun h0 ↦
      hc.ne' (hbase.2.2.2.2.2.2.2.1 (h0.trans hbase.2.2.2.2.2.2.2.2.symm))
    have hAc_pos : 0 < |A c| := abs_pos.mpr hAc_ne
    have hcontA : ContinuousAt A c := hbase.2.2.2.2.2.2.1.continuousAt
    rw [Metric.continuousAt_iff] at hcontA
    obtain ⟨δA, hδA_pos, hδA⟩ := hcontA (|A c| / 3) (by positivity)
    obtain ⟨δC, hδC_pos, hballC⟩ := Metric.isOpen_iff.mp isOpen_interior a hbase.2.2.2.2.2.1
    let η : ℝ := min (min (δA / 2) (δC / 2)) (|A c| / 4)
    have hη_pos : 0 < η := lt_min (lt_min (half_pos hδA_pos) (half_pos hδC_pos)) (by positivity)
    let x : ℝ := a + η
    have hxC : x ∈ C := by
      refine interior_subset (hballC ?_)
      rw [mem_ball, dist_eq_norm, Real.norm_eq_abs]
      have hlt_δC : η < δC :=
        ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδC_pos)
      simpa [x, abs_of_pos hη_pos] using hlt_δC
    have hqne := (isQuasiNonexpansiveOn_iff.mp hQNE.2).2 hxC ha_fix
    have hxa : a < x := lt_add_of_pos_right a hη_pos
    have hnot : ¬ x ≤ a := not_le_of_gt hxa
    have hdiff_f : paperStepExample a c x - paperStepExample a c a = η + c := by
      simp only [paperStepExample_apply, hnot, ↓reduceIte, le_rfl, x]
      ring
    have hA_near : dist (A (η + c)) (A c) < |A c| / 3 := by
      refine hδA ?_
      rw [dist_eq_norm, Real.norm_eq_abs, add_sub_cancel_right, abs_of_pos hη_pos]
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδA_pos)
    rw [Real.dist_eq] at hA_near
    have hAc_sub : |A c| - |A (η + c)| < |A c| / 3 :=
      (abs_sub_abs_le_abs_sub (A c) (A (η + c))).trans_lt
        (by rw [abs_sub_comm]; exact hA_near)
    have hstep_norm : ‖newtonStep (paperStepExample a c) A (paperStepExample a c a) x - a‖ =
        |η - A (η + c)| := by
      rw [newtonStep_apply, hdiff_f, Real.norm_eq_abs]
      congr 1
      dsimp [x]
      ring
    have hlower : |A (η + c)| - η ≤ |η - A (η + c)| := by
      have := abs_sub_abs_le_abs_sub (A (η + c)) η
      rw [abs_sub_comm, abs_of_pos hη_pos] at this
      exact this
    have hupper : |η - A (η + c)| ≤ η := by
      rw [← hstep_norm]
      simpa [Real.norm_eq_abs, x, abs_of_pos hη_pos] using hqne
    have hη_le : η ≤ |A c| / 4 := min_le_right _ _
    linarith

/-- Repaired injective discontinuous map $g : \mathbb{R} \to \mathbb{R}$ defined by $g(x) = x$ for
$x < 1$ and $g(x) = x + 1 / 8$ for $x \ge 1$, which is discontinuous at $1$ and satisfies linear
quasi-nonexpansive and weak Property $\mathsf{A}$ at $0$ on $C = [-2, 2]$. -/
noncomputable def repairedDiscontExample (x : ℝ) : ℝ :=
  if x < 1 then x else x + 1 / 8

/-- Definitional equality for `repairedDiscontExample`. -/
theorem repairedDiscontExample_def :
    repairedDiscontExample = fun x : ℝ ↦ if x < 1 then x else x + 1 / 8 := rfl

/-- Evaluation formula for `repairedDiscontExample`. -/
@[simp, grind =]
theorem repairedDiscontExample_apply (x : ℝ) :
    repairedDiscontExample x = if x < 1 then x else x + 1 / 8 := rfl

/-- `repairedDiscontExample` is injective on $\mathbb{R}$. -/
theorem repairedDiscontExample_injective : Injective repairedDiscontExample := by
  intro x₁ x₂ h
  simp only [repairedDiscontExample_apply] at h
  split_ifs at h <;> linarith

/-- `repairedDiscontExample` is discontinuous at $x = 1$. -/
theorem not_continuousAt_repairedDiscontExample : ¬ ContinuousAt repairedDiscontExample 1 := by
  intro hcont
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, h⟩ := hcont (1 / 16) (by norm_num)
  let x : ℝ := 1 - min (δ / 2) (1 / 2)
  have hx_lt : x < 1 := by
    dsimp [x]
    linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2)]
  have hdist : dist x 1 < δ := by
    rw [Real.dist_eq]
    have hnonneg : 0 ≤ min (δ / 2) (1 / 2) := le_min (half_pos hδ).le (by norm_num)
    dsimp [x]
    rw [show 1 - min (δ / 2) (1 / 2) - 1 = -min (δ / 2) (1 / 2) by ring, abs_neg,
      abs_of_nonneg hnonneg]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hlt := h hdist
  have hnot1 : ¬ (1 : ℝ) < 1 := lt_irrefl 1
  rw [Real.dist_eq, repairedDiscontExample_apply, repairedDiscontExample_apply] at hlt
  simp only [hx_lt, hnot1, ↓reduceIte] at hlt
  have hmin : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have habs := abs_lt.mp hlt
  dsimp [x] at habs
  linarith

/-- `repairedDiscontExample` satisfies linear quasi-nonexpansive Property $\mathsf{A}$ at $0$
with $s = 1 / 2$, $C = [-2, 2]$, and $A = \mathrm{id}$. -/
theorem repairedDiscontExample_hasQNELinAAt :
    HasQNELinAAt univ repairedDiscontExample 0 := by
  refine ⟨1 / 2, Icc (-2 : ℝ) 2, ContinuousLinearMap.id ℝ ℝ,
    ⟨by norm_num, subset_univ _, isClosed_Icc, isBounded_Icc (-2) 2, convex_Icc (-2) 2,
      ?_, ContinuousLinearMap.continuous _, injective_id, rfl⟩, fun y hy ↦ ?_⟩
  · rw [interior_Icc]
    exact ⟨by norm_num, by norm_num⟩
  · have h0_lt : (0 : ℝ) < 1 := zero_lt_one
    simp only [repairedDiscontExample_apply, h0_lt, ↓reduceIte, mem_ball, dist_zero_right,
      Real.norm_eq_abs] at hy
    have hy1 : -1 / 2 < y := by linarith [abs_lt.mp hy]
    have hy2 : y < 1 / 2 := by linarith [abs_lt.mp hy]
    have hmaps : MapsTo (newtonStep repairedDiscontExample (ContinuousLinearMap.id ℝ ℝ) y)
        (Icc (-2) 2) (Icc (-2) 2) := by
      intro x _
      simp only [newtonStep_apply, ContinuousLinearMap.coe_id', id_eq,
        repairedDiscontExample_apply]
      split_ifs with hx <;> exact ⟨by linarith, by linarith⟩
    have hy_lt1 : y < 1 := by linarith
    have hy_fix : y ∈ fixedPointsOn (Icc (-2) 2)
        (newtonStep repairedDiscontExample (ContinuousLinearMap.id ℝ ℝ) y) := by
      refine mem_fixedPointsOn_iff.mpr ⟨⟨by linarith, by linarith⟩, ?_⟩
      simp only [IsFixedPt, newtonStep_apply, ContinuousLinearMap.coe_id', id_eq,
        repairedDiscontExample_apply, hy_lt1, ↓reduceIte]
      ring
    refine ⟨hmaps, ⟨y, hy_fix⟩, isQuasiNonexpansiveOn_iff.mpr ⟨⟨y, hy_fix⟩, fun x _ p hp ↦ ?_⟩⟩
    have hpy : p = y := by
      have hfixp := (mem_fixedPointsOn_iff.mp hp).2
      simp only [IsFixedPt, newtonStep_apply, ContinuousLinearMap.coe_id', id_eq,
        repairedDiscontExample_apply] at hfixp
      split_ifs at hfixp <;> linarith
    subst hpy
    simp only [newtonStep_apply, ContinuousLinearMap.coe_id', id_eq,
      repairedDiscontExample_apply]
    split_ifs with hx
    · have heq : x - (x - p) - p = 0 := by ring
      rw [heq, norm_zero]
      exact norm_nonneg _
    · have hx1 : 1 ≤ x := not_lt.mp hx
      have heq : x - (x + 1 / 8 - p) - p = -1 / 8 := by ring
      rw [heq, Real.norm_eq_abs, Real.norm_eq_abs]
      norm_num
      rw [abs_of_nonneg (by linarith)]
      linarith

/-- `repairedDiscontExample` satisfies linear weak Property $\mathsf{A}$ at $0$. -/
theorem repairedDiscontExample_hasWeakLinAAt :
    HasWeakLinAAt univ repairedDiscontExample 0 :=
  let ⟨s, C, A, hW⟩ := repairedDiscontExample_hasQNELinAAt
  ⟨s, C, A, hW.hasWeakLinAWitness⟩

end DiscontExamples

end Papers.arxiv_2604_10002
