

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Piersanti, "On the feasible set of a
   membrane shell under confinement. Smooth inactive admissible displacements are dense",
   arXiv:2609.09570v1, https://arxiv.org/abs/2609.09570v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Sobolev.Trace.Strip

import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.W1p.Translation
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Flat-Strip Poincaré Inequality, Coordinate Swap, and Graph Distance Comparison

This module formalizes the Lipschitz-graph distance comparison, the coordinate swap isomorphism
between `EuclideanSpace ℝ (Fin 2)` and `WithLp 2 (ℝ × ℝ)`, the curved and rectangular strip
domains, and the flat-strip Poincaré inequality on `(-ε, τ) × I`.

## Main declarations

- **Graph distance comparison (Part `(iii)`)**:
  - `Papers.arxiv_2609_09570.graphSet`: the graph $\{(x', f(x')) : x' \in \mathbb{R}\}$ in
    $\mathbb{R}^2$.
  - `Papers.arxiv_2609_09570.dist_graphSet_ge_and_le`: two-sided comparison
    $(s - f(x')) / (2 \max\{L, 1\}) \le \mathrm{dist}(p, \Gamma) \le s - f(x')$, covering all
    Lipschitz bounds $L \ge 0$ uniformly.
  - `Papers.arxiv_2609_09570.dist_graphSet_ge_and_le_of_lipschitzWith`: `LipschitzWith`
    specialization.
- **Coordinate isomorphism and strip domains**:
  - `Papers.arxiv_2609_09570.euclid2EquivProd`: linear isometric equivalence
    `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ)` mapping $p \mapsto (p_1, p_0)$, with
    `Papers.arxiv_2609_09570.measurePreserving_euclid2EquivProd` and
    `Papers.arxiv_2609_09570.measurePreserving_euclid2EquivProd_symm`.
  - `Papers.arxiv_2609_09570.curvedStrip`, `Papers.arxiv_2609_09570.curvedStripOpens`,
    `Papers.arxiv_2609_09570.curvedSubgraph`, `Papers.arxiv_2609_09570.curvedSubgraphOpens`:
    curved strip $S_\tau = \{(x', s) : f(x') < s < f(x') + \tau\}$ and open subgraph
    $\{s < f(x') + \tau\}$.
  - `Papers.arxiv_2609_09570.rectStrip`, `Papers.arxiv_2609_09570.rectStripOpens`,
    `Papers.arxiv_2609_09570.rectStrip_mono_left`,
    `Papers.arxiv_2609_09570.rectStrip_mono_right`: flat rectangular strip $(a, b) \times I$ in
    `WithLp 2 (ℝ × ℝ)`.
- **Flat strip Poincaré inequality**:
  - `Papers.arxiv_2609_09570.integral_sq_le_tau_sq_mul_integral_partial_sq_flatStrip`: for any open
    $I \subseteq \mathbb{R}$, $\varepsilon, \tau > 0$, and
    $w \in H^1((-\varepsilon, \tau) \times I)$ vanishing a.e. on $(-\varepsilon, 0) \times I$,
    $\int_{(0,\tau) \times I} |w|^2 \le \tau^2 \int_{(0,\tau) \times I} |\partial_t w|^2$.

## Source correspondence

- Part (iii), graph-distance comparison (lines 137–159): `Papers.arxiv_2609_09570.graphSet`,
  `Papers.arxiv_2609_09570.dist_graphSet_ge_and_le`,
  `Papers.arxiv_2609_09570.dist_graphSet_ge_and_le_of_lipschitzWith`.
- Part (iv), flat strip estimate (lines 202–207):
  `Papers.arxiv_2609_09570.integral_sq_le_tau_sq_mul_integral_partial_sq_flatStrip`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_09570

open Filter MeasureTheory Set TopologicalSpace Topology TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Part 1: Distance comparison to a Lipschitz graph -/

section GraphDistance

/-- The graph `{(x', f x') | x' ∈ ℝ}` inside `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def graphSet (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 = f (p 0)}

/-- Unfolding lemma for `Papers.arxiv_2609_09570.graphSet`. -/
theorem graphSet_def (f : ℝ → ℝ) :
    graphSet f = {p : EuclideanSpace ℝ (Fin 2) | p 1 = f (p 0)} :=
  rfl

@[simp, grind =]
theorem mem_graphSet (f : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ graphSet f ↔ p 1 = f (p 0) :=
  Iff.rfl

private theorem dist_fin2_apply_le (p q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |p i - q i| ≤ dist p q := by
  rw [dist_eq_norm]
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (p - q) i

/-- Two-sided comparison between the Euclidean distance to a Lipschitz graph `graphSet f` and the
vertical distance `p 1 - f (p 0)` above the graph, valid uniformly via `2 * max L 1`. -/
theorem dist_graphSet_ge_and_le {L : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : 0 ≤ p 1 - f (p 0)) :
    (p 1 - f (p 0)) / (2 * max L 1) ≤ Metric.infDist p (graphSet f) ∧
      Metric.infDist p (graphSet f) ≤ p 1 - f (p 0) := by
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p 0, f (p 0)]
  have hq : q ∈ graphSet f := by simp [q]
  have hne : (graphSet f).Nonempty := ⟨q, hq⟩
  have hupper : Metric.infDist p (graphSet f) ≤ p 1 - f (p 0) := by
    refine (Metric.infDist_le_dist_of_mem hq).trans_eq ?_
    rw [dist_eq_norm]
    have hsq : ‖p - q‖ ^ 2 = (p 1 - f (p 0)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [q, Real.norm_eq_abs, sq_abs]
    have hnn : 0 ≤ ‖p - q‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖p - q‖ - (p 1 - f (p 0)))]
  refine ⟨?_, hupper⟩
  refine (Metric.le_infDist hne).2 fun y hy ↦ ?_
  have hy1 : y 1 = f (y 0) := (mem_graphSet f y).1 hy
  set g := p 1 - f (p 0)
  set M := max L 1
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have h1 : f (y 0) - f (p 0) ≤ L * |p 0 - y 0| :=
    (le_abs_self _).trans (by simpa only [abs_sub_comm] using hf (p 0) (y 0))
  have h2 : L * |p 0 - y 0| ≤ M * |p 0 - y 0| :=
    mul_le_mul_of_nonneg_right (le_max_left L 1) (abs_nonneg _)
  have hdiff : g - M * |p 0 - y 0| ≤ p 1 - y 1 := by linarith
  by_cases hcase : g / (2 * M) ≤ |p 0 - y 0|
  · exact hcase.trans (dist_fin2_apply_le p y 0)
  · rw [not_le] at hcase
    have hmul : M * |p 0 - y 0| < g / 2 := by
      calc M * |p 0 - y 0| < M * (g / (2 * M)) := mul_lt_mul_of_pos_left hcase hM0
        _ = g / 2 := by field_simp [hM0.ne']
    have hhalf : g / (2 * M) ≤ g / 2 :=
      div_le_div_of_nonneg_left hp zero_lt_two (by linarith [le_max_right L 1])
    have hpy : g / 2 < p 1 - y 1 := by linarith
    exact hhalf.trans (hpy.le.trans ((le_abs_self _).trans (dist_fin2_apply_le p y 1)))

/-- `LipschitzWith` specialization of `Papers.arxiv_2609_09570.dist_graphSet_ge_and_le`. -/
theorem dist_graphSet_ge_and_le_of_lipschitzWith {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzWith L f) (p : EuclideanSpace ℝ (Fin 2)) (hp : 0 ≤ p 1 - f (p 0)) :
    (p 1 - f (p 0)) / (2 * max (L : ℝ) 1) ≤ Metric.infDist p (graphSet f) ∧
      Metric.infDist p (graphSet f) ≤ p 1 - f (p 0) :=
  dist_graphSet_ge_and_le (fun x y ↦ by simpa only [Real.dist_eq] using hf.dist_le_mul x y) p hp

end GraphDistance

/-! ### Part 2: Coordinate isomorphism and strip domains -/

section CoordinatesAndStrips

/-- The linear isometric equivalence swapping coordinates from `EuclideanSpace ℝ (Fin 2)` to
`WithLp 2 (ℝ × ℝ)` via `p ↦ (p 1, p 0)`, so that `fst` is the vertical coordinate `s = p 1` and
`snd` is the horizontal coordinate `x' = p 0`. -/
@[expose] def euclid2EquivProd : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toFun p := WithLp.toLp 2 (p 1, p 0)
  invFun z := WithLp.toLp 2 ![z.snd, z.fst]
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv z := by apply (WithLp.ext_iff 2).2; ext <;> rfl
  map_add' p q := by apply (WithLp.ext_iff 2).2; ext <;> rfl
  map_smul' c p := by apply (WithLp.ext_iff 2).2; ext <;> rfl
  norm_map' p := by
    have hsq : ‖WithLp.toLp 2 (p 1, p 0)‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

@[simp]
theorem euclid2EquivProd_apply (p : EuclideanSpace ℝ (Fin 2)) :
    euclid2EquivProd p = WithLp.toLp 2 (p 1, p 0) :=
  rfl

@[simp]
theorem euclid2EquivProd_symm_apply (z : WithLp 2 (ℝ × ℝ)) :
    euclid2EquivProd.symm z = WithLp.toLp 2 ![z.snd, z.fst] :=
  rfl

/-- `Papers.arxiv_2609_09570.euclid2EquivProd` preserves Lebesgue measure. -/
theorem measurePreserving_euclid2EquivProd :
    MeasurePreserving euclid2EquivProd volume volume :=
  euclid2EquivProd.measurePreserving

/-- The inverse of `Papers.arxiv_2609_09570.euclid2EquivProd` preserves Lebesgue measure. -/
theorem measurePreserving_euclid2EquivProd_symm :
    MeasurePreserving euclid2EquivProd.symm volume volume :=
  euclid2EquivProd.symm.measurePreserving

/-- The curved strip `{p | f (p 0) < p 1 ∧ p 1 < f (p 0) + τ}` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def curvedStrip (f : ℝ → ℝ) (τ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | f (p 0) < p 1 ∧ p 1 < f (p 0) + τ}

/-- Unfolding lemma for `Papers.arxiv_2609_09570.curvedStrip`. -/
theorem curvedStrip_def (f : ℝ → ℝ) (τ : ℝ) :
    curvedStrip f τ = {p : EuclideanSpace ℝ (Fin 2) | f (p 0) < p 1 ∧ p 1 < f (p 0) + τ} :=
  rfl

@[simp, grind =]
theorem mem_curvedStrip (f : ℝ → ℝ) (τ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ curvedStrip f τ ↔ f (p 0) < p 1 ∧ p 1 < f (p 0) + τ :=
  Iff.rfl

/-- The open curved strip `curvedStrip f τ` as an element of `Opens (EuclideanSpace ℝ (Fin 2))`. -/
@[expose] def curvedStripOpens (f : ℝ → ℝ) (hf : Continuous f) (τ : ℝ) :
    Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨curvedStrip f τ,
    (isOpen_lt (hf.comp (PiLp.continuous_apply 2 _ 0)) (PiLp.continuous_apply 2 _ 1)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 1)
        ((hf.comp (PiLp.continuous_apply 2 _ 0)).add continuous_const))⟩

/-- The underlying set of `Papers.arxiv_2609_09570.curvedStripOpens` is
`Papers.arxiv_2609_09570.curvedStrip`. -/
theorem coe_curvedStripOpens (f : ℝ → ℝ) (hf : Continuous f) (τ : ℝ) :
    (curvedStripOpens f hf τ : Set (EuclideanSpace ℝ (Fin 2))) = curvedStrip f τ :=
  rfl

@[simp]
theorem mem_curvedStripOpens (f : ℝ → ℝ) (hf : Continuous f) (τ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ curvedStripOpens f hf τ ↔ f (p 0) < p 1 ∧ p 1 < f (p 0) + τ :=
  Iff.rfl

/-- The open subgraph `{p | p 1 < f (p 0) + τ}` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def curvedSubgraph (f : ℝ → ℝ) (τ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 < f (p 0) + τ}

/-- Unfolding lemma for `Papers.arxiv_2609_09570.curvedSubgraph`. -/
theorem curvedSubgraph_def (f : ℝ → ℝ) (τ : ℝ) :
    curvedSubgraph f τ = {p : EuclideanSpace ℝ (Fin 2) | p 1 < f (p 0) + τ} :=
  rfl

@[simp, grind =]
theorem mem_curvedSubgraph (f : ℝ → ℝ) (τ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ curvedSubgraph f τ ↔ p 1 < f (p 0) + τ :=
  Iff.rfl

/-- The open subgraph `curvedSubgraph f τ` as an element of `Opens (EuclideanSpace ℝ (Fin 2))`. -/
@[expose] def curvedSubgraphOpens (f : ℝ → ℝ) (hf : Continuous f) (τ : ℝ) :
    Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨curvedSubgraph f τ,
    isOpen_lt (PiLp.continuous_apply 2 _ 1)
      ((hf.comp (PiLp.continuous_apply 2 _ 0)).add continuous_const)⟩

/-- The underlying set of `Papers.arxiv_2609_09570.curvedSubgraphOpens` is
`Papers.arxiv_2609_09570.curvedSubgraph`. -/
theorem coe_curvedSubgraphOpens (f : ℝ → ℝ) (hf : Continuous f) (τ : ℝ) :
    (curvedSubgraphOpens f hf τ : Set (EuclideanSpace ℝ (Fin 2))) = curvedSubgraph f τ :=
  rfl

@[simp]
theorem mem_curvedSubgraphOpens (f : ℝ → ℝ) (hf : Continuous f) (τ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ curvedSubgraphOpens f hf τ ↔ p 1 < f (p 0) + τ :=
  Iff.rfl

/-- The rectangular strip `(a, b) × I` in `WithLp 2 (ℝ × ℝ)`. -/
@[expose] def rectStrip (a b : ℝ) (I : Set ℝ) : Set (WithLp 2 (ℝ × ℝ)) :=
  {z | a < z.fst ∧ z.fst < b ∧ z.snd ∈ I}

/-- Unfolding lemma for `Papers.arxiv_2609_09570.rectStrip`. -/
theorem rectStrip_def (a b : ℝ) (I : Set ℝ) :
    rectStrip a b I = {z : WithLp 2 (ℝ × ℝ) | a < z.fst ∧ z.fst < b ∧ z.snd ∈ I} :=
  rfl

@[simp, grind =]
theorem mem_rectStrip (a b : ℝ) (I : Set ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    z ∈ rectStrip a b I ↔ a < z.fst ∧ z.fst < b ∧ z.snd ∈ I :=
  Iff.rfl

/-- The open rectangular strip `rectStrip a b I` as an element of `Opens (WithLp 2 (ℝ × ℝ))`. -/
@[expose] def rectStripOpens (a b : ℝ) (I : Opens ℝ) : Opens (WithLp 2 (ℝ × ℝ)) :=
  ⟨rectStrip a b I,
    (isOpen_lt continuous_const (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst).inter
      ((isOpen_lt (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst continuous_const).inter
        (I.isOpen.preimage (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd))⟩

/-- The underlying set of `Papers.arxiv_2609_09570.rectStripOpens` is
`Papers.arxiv_2609_09570.rectStrip`. -/
theorem coe_rectStripOpens (a b : ℝ) (I : Opens ℝ) :
    (rectStripOpens a b I : Set (WithLp 2 (ℝ × ℝ))) = rectStrip a b I :=
  rfl

@[simp]
theorem mem_rectStripOpens (a b : ℝ) (I : Opens ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    z ∈ rectStripOpens a b I ↔ a < z.fst ∧ z.fst < b ∧ z.snd ∈ (I : Set ℝ) :=
  Iff.rfl

/-- On `⊤ : Opens ℝ`, `Papers.arxiv_2609_09570.rectStripOpens` coincides with
`TauCeti.normalStrip`. -/
theorem rectStripOpens_top (a b : ℝ) :
    rectStripOpens a b ⊤ = normalStrip a b := by
  ext z
  simp [mem_normalStrip]

/-- Monotonicity of `Papers.arxiv_2609_09570.rectStrip` in the left endpoint. -/
theorem rectStrip_mono_left {a₁ a₂ b : ℝ} {I : Set ℝ} (ha : a₂ ≤ a₁) :
    rectStrip a₁ b I ⊆ rectStrip a₂ b I := fun _ hz ↦
  ⟨ha.trans_lt hz.1, hz.2.1, hz.2.2⟩

/-- Monotonicity of `Papers.arxiv_2609_09570.rectStrip` in the right endpoint. -/
theorem rectStrip_mono_right {a b₁ b₂ : ℝ} {I : Set ℝ} (hb : b₁ ≤ b₂) :
    rectStrip a b₁ I ⊆ rectStrip a b₂ I := fun _ hz ↦
  ⟨hz.1, hz.2.1.trans_le hb, hz.2.2⟩

end CoordinatesAndStrips

/-! ### Part 3: Core flat strip Poincaré inequality -/

section FlatStripPoincare

private theorem sq_intervalIntegral_le_sub_mul_intervalIntegral_sq {h : ℝ → ℝ} {a t : ℝ}
    (hat : a ≤ t) (hc : ContinuousOn h (Icc a t)) :
    (∫ r in a..t, h r) ^ 2 ≤ (t - a) * ∫ r in a..t, (h r) ^ 2 := by
  rcases eq_or_lt_of_le hat with rfl | hlt
  · simp
  let L := t - a
  let A := ∫ r in a..t, h r
  have hi1 : IntervalIntegrable h volume a t := hc.intervalIntegrable_of_Icc hat
  have hi2 : IntervalIntegrable (fun r ↦ (h r) ^ 2) volume a t :=
    (hc.pow 2).intervalIntegrable_of_Icc hat
  have hnonneg : 0 ≤ ∫ r in a..t, (L * h r - A) ^ 2 :=
    intervalIntegral.integral_nonneg hat fun _ _ ↦ sq_nonneg _
  have hexpand : (fun r ↦ (L * h r - A) ^ 2) =
      fun r ↦ L ^ 2 * (h r) ^ 2 - (2 * L * A) * h r + A ^ 2 := by
    ext r
    ring
  rw [hexpand, intervalIntegral.integral_add
      ((hi2.const_mul _).sub (hi1.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub (hi2.const_mul _) (hi1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnonneg
  have hL : 0 < L := sub_pos.2 hlt
  nlinarith

private theorem integrableOn_rectStrip_iff_prod {a b : ℝ} {I : Set ℝ}
    {φ : WithLp 2 (ℝ × ℝ) → ℝ} :
    IntegrableOn φ (rectStrip a b I) volume ↔
      Integrable (fun p : ℝ × ℝ ↦ φ (WithLp.toLp 2 p))
        ((volume.restrict (Ioo a b)).prod (volume.restrict I)) := by
  have hpre : WithLp.toLp 2 ⁻¹' rectStrip a b I = Ioo a b ×ˢ I := by
    ext ⟨t, x'⟩
    simp [mem_rectStrip, and_assoc]
  have hp := (WithLp.volume_preserving_toLp ℝ ℝ).integrableOn_comp_preimage
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding (f := φ) (s := rectStrip a b I)
  rw [hpre] at hp
  simpa only [IntegrableOn, Function.comp_def, Measure.volume_eq_prod, Measure.prod_restrict]
    using hp.symm

private theorem setIntegral_rectStrip_eq_integral_prod {a b : ℝ} {I : Set ℝ}
    (φ : WithLp 2 (ℝ × ℝ) → ℝ) :
    ∫ z in rectStrip a b I, φ z =
      ∫ p : ℝ × ℝ, φ (WithLp.toLp 2 p)
        ∂((volume.restrict (Ioo a b)).prod (volume.restrict I)) := by
  have hpre : WithLp.toLp 2 ⁻¹' rectStrip a b I = Ioo a b ×ˢ I := by
    ext ⟨t, x'⟩
    simp [mem_rectStrip, and_assoc]
  have hcoord := (WithLp.volume_preserving_toLp ℝ ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding φ (rectStrip a b I)
  rw [hpre] at hcoord
  simpa only [Measure.volume_eq_prod, Measure.prod_restrict] using hcoord.symm

/-- Step (a): Flat strip Poincaré inequality for a `C¹` function vanishing on a bottom layer
`(0, s₀) × I`. -/
private theorem integral_sq_le_tau_sq_mul_integral_partial_sq_of_contDiffOn
    (I : Opens ℝ) {s₀ τ : ℝ} (hs₀ : 0 < s₀) (hsτ : s₀ < τ) {g : WithLp 2 (ℝ × ℝ) → ℝ}
    (hg : ContDiffOn ℝ 1 g (rectStrip 0 τ I))
    (hg0 : ∀ z ∈ rectStrip 0 s₀ I, g z = 0)
    (hL2g : IntegrableOn (fun z ↦ (g z) ^ 2) (rectStrip 0 τ I) volume)
    (hL2dg : IntegrableOn (fun z ↦ (fderiv ℝ g z (WithLp.toLp 2 (1, 0))) ^ 2)
      (rectStrip 0 τ I) volume) :
    ∫ z in rectStrip 0 τ I, (g z) ^ 2 ≤
      τ ^ 2 * ∫ z in rectStrip 0 τ I, (fderiv ℝ g z (WithLp.toLp 2 (1, 0))) ^ 2 := by
  have hτ : 0 < τ := hs₀.trans hsτ
  let e₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  let G : ℝ × ℝ → ℝ := fun p ↦ g (WithLp.toLp 2 p)
  let DG : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ g (WithLp.toLp 2 p) e₁
  have hGprod : Integrable (fun p ↦ (G p) ^ 2)
      ((volume.restrict (Ioo 0 τ)).prod (volume.restrict (I : Set ℝ))) :=
    integrableOn_rectStrip_iff_prod.1 hL2g
  have hDGprod : Integrable (fun p ↦ (DG p) ^ 2)
      ((volume.restrict (Ioo 0 τ)).prod (volume.restrict (I : Set ℝ))) :=
    integrableOn_rectStrip_iff_prod.1 hL2dg
  let a := s₀ / 2
  have ha0 : 0 < a := half_pos hs₀
  have has₀ : a < s₀ := half_lt_self hs₀
  have hline : ∀ x' ∈ (I : Set ℝ),
      Integrable (fun t ↦ (G (t, x')) ^ 2) (volume.restrict (Ioo 0 τ)) →
      Integrable (fun t ↦ (DG (t, x')) ^ 2) (volume.restrict (Ioo 0 τ)) →
      ∫ t in Ioo 0 τ, (G (t, x')) ^ 2 ≤ τ ^ 2 * ∫ r in Ioo 0 τ, (DG (r, x')) ^ 2 := by
    intro x' hx' hGt hDGt
    have hpt : ∀ t ∈ Ioo 0 τ, (G (t, x')) ^ 2 ≤ τ * ∫ r in Ioo 0 τ, (DG (r, x')) ^ 2 := by
      intro t ht
      by_cases hta : t ≤ a
      · have hzero : G (t, x') = 0 := hg0 _ ⟨ht.1, hta.trans_lt has₀, hx'⟩
        rw [hzero, sq, mul_zero]
        exact mul_nonneg hτ.le (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
      · rw [not_le] at hta
        have hsub : Icc a t ⊆ Ioo 0 τ := fun r hr ↦
          ⟨ha0.trans_le hr.1, hr.2.trans_lt ht.2⟩
        have hpath : Continuous fun r : ℝ ↦ WithLp.toLp 2 (r, x') :=
          (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.comp
            (continuous_id.prodMk continuous_const)
        have hderiv : ∀ r ∈ Icc a t, HasDerivAt (fun s ↦ G (s, x')) (DG (r, x')) r := by
          intro r hr
          have hr_mem : WithLp.toLp 2 (r, x') ∈ rectStrip 0 τ I :=
            ⟨(hsub hr).1, (hsub hr).2, hx'⟩
          have hg_at : DifferentiableAt ℝ g (WithLp.toLp 2 (r, x')) :=
            (hg.contDiffAt ((rectStripOpens 0 τ I).isOpen.mem_nhds hr_mem)).differentiableAt
              one_ne_zero
          have hp_at : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (s, x')) e₁ r :=
            ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt).comp_hasDerivAt r
              ((hasDerivAt_id r).prodMk (hasDerivAt_const r x'))
          exact hg_at.hasFDerivAt.comp_hasDerivAt r hp_at
        have hcDG : ContinuousOn (fun r ↦ DG (r, x')) (Icc a t) := by
          intro r hr
          have hr_mem : WithLp.toLp 2 (r, x') ∈ rectStrip 0 τ I :=
            ⟨(hsub hr).1, (hsub hr).2, hx'⟩
          have hfc : ContinuousAt (fun z ↦ fderiv ℝ g z e₁) (WithLp.toLp 2 (r, x')) :=
            ((hg.contDiffAt ((rectStripOpens 0 τ I).isOpen.mem_nhds hr_mem)).continuousAt_fderiv
              one_ne_zero).clm_apply continuousAt_const
          have hpc : ContinuousAt (fun s : ℝ ↦ WithLp.toLp 2 (s, x')) r :=
            hpath.continuousAt
          exact (hfc.comp (x := r) hpc).continuousWithinAt
        have hftc : ∫ r in a..t, DG (r, x') = G (t, x') - G (a, x') :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦
            hderiv r (uIcc_of_le hta.le ▸ hr)) (hcDG.intervalIntegrable_of_Icc hta.le)
        have ha_zero : G (a, x') = 0 := hg0 _ ⟨ha0, has₀, hx'⟩
        rw [ha_zero, sub_zero] at hftc
        have hcs : (G (t, x')) ^ 2 ≤ (t - a) * ∫ r in a..t, (DG (r, x')) ^ 2 := by
          rw [← hftc]
          exact sq_intervalIntegral_le_sub_mul_intervalIntegral_sq hta.le hcDG
        have hmono_int : ∫ r in a..t, (DG (r, x')) ^ 2 ≤ ∫ r in Ioo 0 τ, (DG (r, x')) ^ 2 := by
          rw [intervalIntegral.integral_of_le hta.le]
          refine setIntegral_mono_set hDGt (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun r hr ↦ ⟨lt_trans ha0 hr.1, hr.2.trans_lt ht.2⟩)
        have hta_le : t - a ≤ τ := by linarith [ht.2]
        have hint_nn : 0 ≤ ∫ r in Ioo 0 τ, (DG (r, x')) ^ 2 :=
          setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
        calc (G (t, x')) ^ 2 ≤ (t - a) * ∫ r in a..t, (DG (r, x')) ^ 2 := hcs
          _ ≤ (t - a) * ∫ r in Ioo 0 τ, (DG (r, x')) ^ 2 :=
              mul_le_mul_of_nonneg_left hmono_int (by linarith)
          _ ≤ τ * ∫ r in Ioo 0 τ, (DG (r, x')) ^ 2 :=
              mul_le_mul_of_nonneg_right hta_le hint_nn
    have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 τ)) :=
      Real.isFiniteMeasure_restrict_Ioo 0 τ
    have hconst_int : Integrable (fun _ : ℝ ↦ τ * ∫ r in Ioo 0 τ, (DG (r, x')) ^ 2)
        (volume.restrict (Ioo 0 τ)) := integrable_const _
    calc ∫ t in Ioo 0 τ, (G (t, x')) ^ 2
        ≤ ∫ _t in Ioo 0 τ, τ * ∫ r in Ioo 0 τ, (DG (r, x')) ^ 2 :=
          integral_mono_ae hGt hconst_int ((ae_restrict_iff' measurableSet_Ioo).2
            (Eventually.of_forall hpt))
      _ = (volume.real (Ioo 0 τ)) * (τ * ∫ r in Ioo 0 τ, (DG (r, x')) ^ 2) := by
          rw [integral_const, smul_eq_mul, measureReal_restrict_apply MeasurableSet.univ,
            univ_inter]
      _ = τ ^ 2 * ∫ r in Ioo 0 τ, (DG (r, x')) ^ 2 := by
          simp only [Real.volume_real_Ioo, sub_zero, max_eq_left hτ.le]
          ring
  have houter : ∫ x' in (I : Set ℝ), ∫ t in Ioo 0 τ, (G (t, x')) ^ 2 ≤
      ∫ x' in (I : Set ℝ), τ ^ 2 * ∫ r in Ioo 0 τ, (DG (r, x')) ^ 2 := by
    refine integral_mono_ae hGprod.integral_prod_right (hDGprod.integral_prod_right.const_mul _) ?_
    filter_upwards [ae_restrict_mem I.isOpen.measurableSet, hGprod.prod_left_ae,
      hDGprod.prod_left_ae] with x' hx' hGt hDGt
    exact hline x' hx' hGt hDGt
  rw [integral_const_mul, ← integral_prod_symm _ hGprod, ← integral_prod_symm _ hDGprod] at houter
  dsimp only [G, DG, e₁] at houter
  rw [setIntegral_rectStrip_eq_integral_prod (fun z ↦ (g z) ^ 2),
    setIntegral_rectStrip_eq_integral_prod (fun z ↦ (fderiv ℝ g z e₁) ^ 2)]
  exact houter

/-- Smooth 1D cutoff equal to `0` on `(-∞, s / 4]` and `1` on `[s / 2, ∞)` for `0 < s`. -/
private theorem exists_flat_cutoff_below {s : ℝ} (hs : 0 < s) :
    ∃ (ψ : WithLp 2 (ℝ × ℝ) → ℝ) (M : ℝ),
      ContDiff ℝ ∞ ψ ∧ 0 ≤ M ∧ (∀ z, |ψ z| ≤ M) ∧ (∀ z, ‖∇ ψ z‖ ≤ M) ∧
      (∀ z, z.fst ≤ s / 4 → ψ z = 0) ∧ (∀ z, s / 2 ≤ z.fst → ψ z = 1) := by
  obtain ⟨μ, hμc, hμanti, hμnn, hμ0, hμ1, _⟩ :=
    exists_contDiff_antitone_cutoff (a := s / 4) (b := s / 2) (v := 1)
      (by linarith) zero_le_one
  let χ : ℝ → ℝ := fun t ↦ 1 - μ t
  have hχc : ContDiff ℝ ∞ χ := contDiff_const.sub hμc
  have hχ0 : ∀ t ≤ s / 4, χ t = 0 := fun t ht ↦ by simp [χ, hμ1 t ht]
  have hχ1 : ∀ t, s / 2 ≤ t → χ t = 1 := fun t ht ↦ by simp [χ, hμ0 t ht]
  have hχb : ∀ t, |χ t| ≤ 1 := fun t ↦ by
    have hμle : μ t ≤ 1 := by
      rcases le_total t (s / 4) with ht | ht
      · exact (hμ1 t ht).le
      · exact (hμanti ht).trans (hμ1 (s / 4) le_rfl).le
    rw [abs_le]
    refine ⟨?_, ?_⟩ <;> linarith [hμnn t]
  have hsupp : HasCompactSupport (deriv χ) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := s / 4) (b := s / 2)) fun t ht ↦ ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · have hev : χ =ᶠ[𝓝 t] fun _ ↦ 0 :=
        eventually_of_mem (Iio_mem_nhds ht) fun r hr ↦ hχ0 r hr.le
      rw [hev.deriv_eq, deriv_const]
    · have hev : χ =ᶠ[𝓝 t] fun _ ↦ 1 :=
        eventually_of_mem (Ioi_mem_nhds ht) fun r hr ↦ hχ1 r hr.le
      rw [hev.deriv_eq, deriv_const]
  obtain ⟨C, hC⟩ := (hχc.continuous_deriv (by simp)).bounded_above_of_compact_support hsupp
  let ψ : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ χ z.fst
  have hψc : ContDiff ℝ ∞ ψ := hχc.comp (WithLp.fstL 2 ℝ ℝ ℝ).contDiff
  have hM : 0 ≤ max |C| 1 := le_trans zero_le_one (le_max_right _ _)
  have hgrad : ∀ z, ‖∇ ψ z‖ ≤ |C| := fun z ↦ by
    have hfd : HasFDerivAt ψ ((deriv χ z.fst) • (WithLp.fstL 2 ℝ ℝ ℝ)) z :=
      ((hχc.differentiable (by simp) z.fst).hasDerivAt).comp_hasFDerivAt z
        (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt
    rw [norm_gradient_eq_norm_fderiv, hfd.fderiv, norm_smul, Real.norm_eq_abs]
    have h1 : |deriv χ z.fst| ≤ |C| := (hC z.fst).trans (le_abs_self _)
    have h2 : ‖WithLp.fstL 2 ℝ ℝ ℝ‖ ≤ 1 := WithLp.norm_fstL_le_one 2 ℝ ℝ ℝ
    exact (mul_le_mul h1 h2 (norm_nonneg _) (abs_nonneg _)).trans_eq (mul_one _)
  exact ⟨ψ, max |C| 1, hψc, hM, fun z ↦ (hχb z.fst).trans (le_max_right _ _),
    fun z ↦ (hgrad z).trans (le_max_left _ _), fun z hz ↦ hχ0 z.fst hz,
    fun z hz ↦ hχ1 z.fst hz⟩

private noncomputable def innerE1Lp (Ω : Opens (WithLp 2 (ℝ × ℝ))) :
    W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × ℝ)))) :=
  ((innerSL ℝ (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))).compLpL 2
      (volume.restrict (Ω : Set (WithLp 2 (ℝ × ℝ))))).comp
    W1p.gradientL

private theorem norm_sq_innerE1Lp_eq (Ω : Opens (WithLp 2 (ℝ × ℝ))) (u : W1p volume Ω 2) :
    ‖innerE1Lp Ω u‖ ^ 2 =
      ∫ z in (Ω : Set (WithLp 2 (ℝ × ℝ))),
        (⟪W1p.gradient u z, WithLp.toLp 2 (1, 0)⟫_ℝ) ^ 2 := by
  let e₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [(innerSL ℝ e₁).coeFn_compLpL (W1p.gradient u)] with z hz
  dsimp only [innerE1Lp, ContinuousLinearMap.comp_apply]
  rw [W1p.gradientL_apply, hz, innerSL_apply_apply, real_inner_comm, Real.norm_eq_abs, sq_abs]

private theorem integrable_sq_inner_e1 {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    {V : Set (WithLp 2 (ℝ × ℝ))} (hV : V ⊆ (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (u : W1p volume Ω 2) :
    Integrable (fun z ↦ (⟪W1p.gradient u z, WithLp.toLp 2 (1, 0)⟫_ℝ) ^ 2)
      (volume.restrict V) := by
  let e₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  have hu_int : Integrable (fun z ↦ ‖W1p.gradient u z‖ ^ 2) (volume.restrict V) :=
    (Lp.memLp (W1p.gradient u)).norm.integrable_sq.mono_measure (Measure.restrict_mono hV le_rfl)
  refine hu_int.mono'
    ((((Lp.memLp (W1p.gradient u)).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hV le_rfl)).inner
      aestronglyMeasurable_const).pow 2) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_pow, sq_abs]
  have hcs := abs_real_inner_le_norm (W1p.gradient u z) e₁
  have he1 : ‖e₁‖ = 1 := by simp [e₁]
  rw [he1, mul_one] at hcs
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2

/-- Step (b): Flat strip Poincaré inequality on `(0, τ) × I` for `w₀ ∈ W^{1,2}` vanishing a.e.
on `(0, s) × I` with `0 < s < τ`. -/
private theorem integral_sq_le_tau_sq_mul_integral_partial_sq_of_vanish_layer
    (I : Opens ℝ) {s τ : ℝ} (hs : 0 < s) (hsτ : s < τ)
    (w₀ : W1p volume (rectStripOpens 0 τ I) 2)
    (hw₀ : ∀ᵐ z ∂(volume.restrict (rectStrip 0 s I)), W1p.value w₀ z = 0) :
    ∫ z in rectStrip 0 τ I, (W1p.value w₀ z) ^ 2 ≤
      τ ^ 2 * ∫ z in rectStrip 0 τ I, (⟪W1p.gradient w₀ z, WithLp.toLp 2 (1, 0)⟫_ℝ) ^ 2 := by
  let e₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  let Ω := rectStripOpens 0 τ I
  rw [← coe_rectStripOpens 0 τ I]
  obtain ⟨ψ, M, hψc, hM, hψM, hgradM, hψ0, hψ1⟩ := exists_flat_cutoff_below hs
  let T : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 :=
    W1p.contDiffSMulL ψ hψc hM (fun z _ ↦ hψM z) (fun z _ ↦ hgradM z)
  have hTw₀ : T w₀ = w₀ := by
    refine W1p.ext_value (Lp.ext ?_)
    have hw₀' : ∀ᵐ z ∂volume, z ∈ rectStrip 0 s I → W1p.value w₀ z = 0 :=
      (ae_restrict_iff' (rectStripOpens 0 s I).isOpen.measurableSet).1 hw₀
    filter_upwards [W1p.value_contDiffSMul_ae (mu := volume) (Omega := Ω) (p := 2)
        hψc hM (fun z _ ↦ hψM z) (fun z _ ↦ hgradM z) w₀,
      ae_restrict_of_ae hw₀', ae_restrict_mem Ω.isOpen.measurableSet] with z hz1 hz2 hzΩ
    rw [W1p.contDiffSMulL_apply, hz1, smul_eq_mul]
    by_cases hzs : z.fst < s
    · rw [hz2 ⟨hzΩ.1, hzs, hzΩ.2.2⟩, mul_zero]
    · rw [not_lt] at hzs
      rw [hψ1 z (by linarith), one_mul]
  obtain ⟨v, f, hf, hvf, hv_lim⟩ :=
    Wkp.exists_contDiffOn_approximation (mu := volume) (Omega := Ω) (p := 2)
      (by norm_num) 1 (w₀ : Wkp volume Ω 2 1)
  let u : ℕ → W1p volume Ω 2 := fun n ↦ Wkp.firstOrderL 0 (v n)
  have hu_lim : Tendsto u atTop (𝓝 w₀) := by
    have h0 : Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 0
        (w₀ : Wkp volume Ω 2 1) = w₀ :=
      (Wkp.firstOrderL_apply 0 _).trans (Wkp.firstOrder_zero _)
    simpa only [u, Function.comp_def, h0] using
      ((Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 0).continuous.tendsto _).comp hv_lim
  have hTu_lim : Tendsto (fun n ↦ T (u n)) atTop (𝓝 w₀) := by
    simpa only [Function.comp_def, hTw₀] using (T.continuous.tendsto w₀).comp hu_lim
  have hineq : ∀ n,
      ∫ z in (Ω : Set (WithLp 2 (ℝ × ℝ))), (W1p.value (T (u n)) z) ^ 2 ≤
        τ ^ 2 * ∫ z in (Ω : Set (WithLp 2 (ℝ × ℝ))),
          (⟪W1p.gradient (T (u n)) z, e₁⟫_ℝ) ^ 2 := by
    intro n
    let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ ψ z * f n z
    have hg1 : ContDiffOn ℝ 1 g (rectStrip 0 τ I) := (hψc.contDiffOn.mul (hf n)).of_le (by simp)
    have hval_eq : W1p.value (T (u n)) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × ℝ)))] g := by
      have huf : W1p.value (u n) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × ℝ)))] f n := by
        have h1 : W1p.value (u n) = Wkp.value 1 (v n) :=
          (congrArg W1p.value (Wkp.firstOrderL_apply 0 (v n))).trans (Wkp.value_firstOrder 0 (v n))
        simpa only [h1] using hvf n
      filter_upwards [W1p.value_contDiffSMul_ae (mu := volume) (Omega := Ω) (p := 2)
          hψc hM (fun z _ ↦ hψM z) (fun z _ ↦ hgradM z) (u n), huf] with z hz1 hz2
      rw [W1p.contDiffSMulL_apply, hz1, smul_eq_mul, hz2]
    have hgrad_eq : ∀ᵐ z ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × ℝ))),
        ⟪W1p.gradient (T (u n)) z, e₁⟫_ℝ = fderiv ℝ g z e₁ := by
      have hdiff : ∀ z ∈ (Ω : Set (WithLp 2 (ℝ × ℝ))), DifferentiableAt ℝ g z := fun z hz ↦
        (hg1.differentiableOn one_ne_zero z hz).differentiableAt (Ω.isOpen.mem_nhds hz)
      have hweak := ((W1p.hasWeakFDerivOn (T (u n))).congr_ae hval_eq).ae_eq_fderiv
        ((hg1.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).locallyIntegrableOn
          Ω.isOpen.measurableSet) hdiff
      filter_upwards [hweak] with z hz
      rw [← innerSL_apply_apply ℝ (W1p.gradient (T (u n)) z) e₁, hz]
    have hL2g : IntegrableOn (fun z ↦ (g z) ^ 2) (rectStrip 0 τ I) volume := by
      rw [← coe_rectStripOpens 0 τ I]
      refine (Lp.memLp (W1p.value (T (u n)))).integrable_sq.congr ?_
      filter_upwards [hval_eq] with z hz
      simp [hz]
    have hL2dg : IntegrableOn (fun z ↦ (fderiv ℝ g z e₁) ^ 2) (rectStrip 0 τ I) volume := by
      rw [← coe_rectStripOpens 0 τ I]
      refine (integrable_sq_inner_e1 Subset.rfl (T (u n))).congr ?_
      filter_upwards [hgrad_eq] with z hz
      simp [hz, e₁]
    have hg0 : ∀ z ∈ rectStrip 0 (s / 4) I, g z = 0 := fun z hz ↦ by
      simp [g, hψ0 z hz.2.1.le]
    have hstepa := integral_sq_le_tau_sq_mul_integral_partial_sq_of_contDiffOn I
      (by positivity : 0 < s / 4) (by linarith) hg1 hg0 hL2g hL2dg
    rw [← coe_rectStripOpens 0 τ I] at hstepa
    refine (integral_congr_ae (hval_eq.mono fun z hz ↦ by simp [hz])).le.trans
      (hstepa.trans_eq ?_)
    congr 1
    exact integral_congr_ae (hgrad_eq.mono fun z hz ↦ by simp [hz, e₁])
  have hcL : Continuous fun w : W1p volume Ω 2 ↦
      ∫ z in (Ω : Set (WithLp 2 (ℝ × ℝ))), (W1p.value w z) ^ 2 := by
    have heq : (fun w : W1p volume Ω 2 ↦
        ∫ z in (Ω : Set (WithLp 2 (ℝ × ℝ))), (W1p.value w z) ^ 2) =
        fun w : W1p volume Ω 2 ↦ ‖W1p.valueL w‖ ^ 2 := funext fun w ↦ by
      rw [W1p.valueL_apply, W1p.integral_value_sq_eq_norm_value_sq]
    rw [heq]
    exact W1p.valueL.continuous.norm.pow 2
  have hcR : Continuous fun w : W1p volume Ω 2 ↦
      τ ^ 2 * ∫ z in (Ω : Set (WithLp 2 (ℝ × ℝ))), (⟪W1p.gradient w z, e₁⟫_ℝ) ^ 2 := by
    have heq : (fun w : W1p volume Ω 2 ↦
        τ ^ 2 * ∫ z in (Ω : Set (WithLp 2 (ℝ × ℝ))), (⟪W1p.gradient w z, e₁⟫_ℝ) ^ 2) =
        fun w : W1p volume Ω 2 ↦ τ ^ 2 * ‖innerE1Lp Ω w‖ ^ 2 := funext fun w ↦ by
      congr 1
      exact (norm_sq_innerE1Lp_eq Ω w).symm
    rw [heq]
    exact continuous_const.mul ((innerE1Lp Ω).continuous.norm.pow 2)
  exact le_of_tendsto_of_tendsto' (hcL.continuousAt.tendsto.comp hTu_lim)
    (hcR.continuousAt.tendsto.comp hTu_lim) hineq

/-- Generic `L²` translation limit helper for restricting a zero-extended `L²(Ω)` class back to
an open `V` shifted inside `Ω`. -/
private theorem tendsto_restrict_translateLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω V : Opens (WithLp 2 (ℝ × ℝ))} (hVΩ : V ≤ Ω) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hmaps : ∀ s ∈ Ioo 0 (min ε τ),
      MapsTo (· + WithLp.toLp 2 (-s, 0)) (V : Set (WithLp 2 (ℝ × ℝ)))
        (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (f : Lp F 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × ℝ)))))
    (fTrans : ∀ s ∈ Ioo 0 (min ε τ), Lp F 2 (volume.restrict (V : Set (WithLp 2 (ℝ × ℝ)))))
    (hfTrans : ∀ s (hs : s ∈ Ioo 0 (min ε τ)),
      fTrans s hs =ᵐ[volume.restrict (V : Set (WithLp 2 (ℝ × ℝ)))]
        fun z ↦ f (z + WithLp.toLp 2 (-s, 0))) :
    Tendsto (fun s ↦ if hs : s ∈ Ioo 0 (min ε τ) then fTrans s hs else 0) (𝓝[>] 0)
      (𝓝 (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
        (by simpa only [one_smul] using Measure.restrict_mono (SetLike.coe_subset_coe.2 hVΩ) le_rfl)
        f)) := by
  let h : ℝ → WithLp 2 (ℝ × ℝ) := fun s ↦ WithLp.toLp 2 (-s, 0)
  have hΩ_meas : NullMeasurableSet (Ω : Set (WithLp 2 (ℝ × ℝ))) volume :=
    Ω.isOpen.measurableSet.nullMeasurableSet
  have hV_sub : (V : Set (WithLp 2 (ℝ × ℝ))) ⊆ univ := subset_univ _
  have hV_le : volume.restrict (V : Set (WithLp 2 (ℝ × ℝ))) ≤
      (1 : ENNReal) • volume.restrict (univ : Set (WithLp 2 (ℝ × ℝ))) := by
    simpa only [one_smul] using Measure.restrict_mono_set volume hV_sub
  let inst_haar :
      ((volume : Measure (WithLp 2 (ℝ × ℝ))).restrict (univ : Set _)).IsAddRightInvariant := by
    rw [Measure.restrict_univ]
    infer_instance
  let E_f := extendByZeroLpₗᵢ ℝ volume hΩ_meas (subset_univ _) f
  let R_f : Lp F 2 (volume.restrict (univ : Set (WithLp 2 (ℝ × ℝ)))) →L[ℝ]
      Lp F 2 (volume.restrict (V : Set (WithLp 2 (ℝ × ℝ)))) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hV_le
  have hh0 : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous h := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.comp
      (continuous_neg.prodMk continuous_const)
    have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h00 : h 0 = 0 := by
      apply (WithLp.ext_iff 2).2
      ext <;> simp [h]
    simpa only [h00] using ht
  have htend : Tendsto (fun s ↦ R_f ((volume.restrict (univ : Set _)).translateLp 2 (h s) E_f))
      (𝓝[>] 0) (𝓝 (R_f E_f)) :=
    (R_f.continuous.tendsto E_f).comp
      (Measure.tendsto_translateLp_of_tendsto (by norm_num) hh0 tendsto_const_nhds)
  have hlim_eq : R_f E_f = Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
      (by simpa only [one_smul] using Measure.restrict_mono (SetLike.coe_subset_coe.2 hVΩ) le_rfl)
      f := by
    apply Lp.ext
    have hext := (coeFn_extendByZeroLpₗᵢ ℝ hΩ_meas (subset_univ _) f).filter_mono
      (ae_mono (Measure.restrict_mono_set volume hV_sub))
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul _ _ E_f, hext,
      Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
        (by simpa only [one_smul] using Measure.restrict_mono (SetLike.coe_subset_coe.2 hVΩ) le_rfl)
        f,
      ae_restrict_mem V.isOpen.measurableSet] with z hz1 hz2 hz3 hzV
    rw [hz1, hz2, indicator_of_mem (hVΩ hzV), hz3]
  rw [hlim_eq] at htend
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε hτ)] with s hs
  simp only [hs, ↓reduceDIte]
  apply Lp.ext
  have htr := Measure.coeFn_translateLp (mu := volume.restrict (univ : Set _)) (p := 2) (h s) E_f
  have hext := (measurePreserving_add_right (volume.restrict (univ : Set _))
    (h s)).quasiMeasurePreserving.ae_eq_comp
    (coeFn_extendByZeroLpₗᵢ ℝ hΩ_meas (subset_univ _) f)
  have hcomb := (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hV_le
    (((volume.restrict (univ : Set _)).translateLp 2 (h s)) E_f)).trans
    ((htr.trans hext).filter_mono (ae_mono (Measure.restrict_mono_set volume hV_sub)))
  filter_upwards [hcomb, hfTrans s hs, ae_restrict_mem V.isOpen.measurableSet] with z hz1 hz2 hzV
  dsimp only [Function.comp_apply, R_f] at hz1 ⊢
  rw [hz1, indicator_of_mem (hmaps s hs hzV), hz2]

/-- **Flat strip Poincaré inequality.** For any open `I : Opens ℝ`, `ε > 0`, `τ > 0`, and
`w ∈ W^{1,2}((-ε, τ) × I)` vanishing almost everywhere on `(-ε, 0) × I`, the squared `L²` norm on
`(0, τ) × I` is at most `τ²` times the squared `L²` norm of the vertical partial derivative on
`(0, τ) × I`. -/
theorem integral_sq_le_tau_sq_mul_integral_partial_sq_flatStrip
    (I : Opens ℝ) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (w : W1p volume (rectStripOpens (-ε) τ I) 2)
    (hw : ∀ᵐ z ∂(volume.restrict (rectStrip (-ε) 0 I)), W1p.value w z = 0) :
    ∫ z in rectStrip 0 τ I, (W1p.value w z) ^ 2 ≤
      τ ^ 2 * ∫ z in rectStrip 0 τ I, (⟪W1p.gradient w z, WithLp.toLp 2 (1, 0)⟫_ℝ) ^ 2 := by
  let Ω := rectStripOpens (-ε) τ I
  let V := rectStripOpens 0 τ I
  let e₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  have hVΩ : V ≤ Ω := rectStrip_mono_left (by linarith)
  let h : ℝ → WithLp 2 (ℝ × ℝ) := fun s ↦ WithLp.toLp 2 (-s, 0)
  have hmaps : ∀ s ∈ Ioo 0 (min ε τ),
      MapsTo (· + h s) (V : Set (WithLp 2 (ℝ × ℝ))) (Ω : Set (WithLp 2 (ℝ × ℝ))) :=
    fun s hs z hz ↦ by
      have hsε : s < ε := hs.2.trans_le (min_le_left _ _)
      refine ⟨?_, ?_, ?_⟩
      · simp only [WithLp.add_fst, h, WithLp.toLp_fst]; linarith [hz.1]
      · simp only [WithLp.add_fst, h, WithLp.toLp_fst]; linarith [hz.2.1, hs.1]
      · simp only [WithLp.add_snd, h, WithLp.toLp_snd, add_zero]; exact hz.2.2
  let wTrans : ∀ s ∈ Ioo 0 (min ε τ), W1p volume V 2 := fun s hs ↦
    W1p.translate (hmaps s hs) w
  have hineq : ∀ (s : ℝ) (hs : s ∈ Ioo 0 (min ε τ)),
      ∫ z in rectStrip 0 τ I, (W1p.value (wTrans s hs) z) ^ 2 ≤
        τ ^ 2 * ∫ z in rectStrip 0 τ I, (⟪W1p.gradient (wTrans s hs) z, e₁⟫_ℝ) ^ 2 := by
    intro s hs
    have hsτ : s < τ := hs.2.trans_le (min_le_right _ _)
    have hvan : ∀ᵐ z ∂volume.restrict (rectStrip 0 s I), W1p.value (wTrans s hs) z = 0 := by
      have h0sV : rectStrip 0 s I ⊆ (V : Set (WithLp 2 (ℝ × ℝ))) := rectStrip_mono_right hsτ.le
      have hval := ae_restrict_of_ae_restrict_of_subset h0sV
        (W1p.value_translate_ae (hmaps s hs) w)
      have hw' : ∀ᵐ z ∂volume, z ∈ rectStrip (-ε) 0 I → W1p.value w z = 0 :=
        (ae_restrict_iff' (rectStripOpens (-ε) 0 I).isOpen.measurableSet).1 hw
      have hw'' := (measurePreserving_add_right (volume : Measure (WithLp 2 (ℝ × ℝ)))
        (h s)).quasiMeasurePreserving.ae hw'
      filter_upwards [hval, ae_restrict_of_ae hw'',
        ae_restrict_mem (rectStripOpens 0 s I).isOpen.measurableSet] with z hz1 hz2 hzs
      rw [hz1]
      refine hz2 ⟨?_, ?_, ?_⟩
      · simp only [WithLp.add_fst, h, WithLp.toLp_fst]
        linarith [hzs.1, hs.2.trans_le (min_le_left _ _)]
      · simp only [WithLp.add_fst, h, WithLp.toLp_fst]; linarith [hzs.2.1]
      · simp only [WithLp.add_snd, h, WithLp.toLp_snd, add_zero]; exact hzs.2.2
    exact integral_sq_le_tau_sq_mul_integral_partial_sq_of_vanish_layer I hs.1 hsτ
      (wTrans s hs) hvan
  have hval_tend := tendsto_restrict_translateLp hVΩ hε hτ hmaps (W1p.value w)
    (fun s hs ↦ W1p.value (wTrans s hs)) (fun s hs ↦ W1p.value_translate_ae (hmaps s hs) w)
  have hgrad_tend := tendsto_restrict_translateLp hVΩ hε hτ hmaps (W1p.gradient w)
    (fun s hs ↦ W1p.gradient (wTrans s hs)) (fun s hs ↦ W1p.gradient_translate_ae (hmaps s hs) w)
  have hlhs_tend : Tendsto (fun s ↦ ‖if hs : s ∈ Ioo 0 (min ε τ) then
      W1p.value (wTrans s hs) else 0‖ ^ 2) (𝓝[>] 0)
      (𝓝 (∫ z in rectStrip 0 τ I, (W1p.value w z) ^ 2)) := by
    have hcont : Continuous (fun x : Lp ℝ 2 (volume.restrict (V : Set (WithLp 2 (ℝ × ℝ)))) ↦
        ‖x‖ ^ 2) := continuous_norm.pow 2
    have hnorm := hcont.continuousAt.tendsto.comp hval_tend
    have hres : ‖W1p.value (W1p.restrictL hVΩ w)‖ ^ 2 =
        ∫ z in rectStrip 0 τ I, (W1p.value w z) ^ 2 := by
      rw [← W1p.integral_value_sq_eq_norm_value_sq]
      conv_rhs => rw [← coe_rectStripOpens 0 τ I]
      exact integral_congr_ae ((W1p.value_restrictL_ae hVΩ w).mono fun z hz ↦ by
        dsimp only; rw [hz])
    simpa only [Function.comp_def, ← W1p.value_restrictL hVΩ w, hres] using hnorm
  let Q : Lp (WithLp 2 (ℝ × ℝ)) 2 (volume.restrict (V : Set (WithLp 2 (ℝ × ℝ)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (V : Set (WithLp 2 (ℝ × ℝ)))) :=
    (innerSL ℝ e₁).compLpL 2 (volume.restrict (V : Set (WithLp 2 (ℝ × ℝ))))
  have hQ_eq (u : W1p volume V 2) : Q (W1p.gradient u) = innerE1Lp V u := by
    dsimp only [Q, innerE1Lp, ContinuousLinearMap.comp_apply]
    rw [W1p.gradientL_apply]
  have hrhs_tend : Tendsto (fun s ↦ τ ^ 2 * ‖Q (if hs : s ∈ Ioo 0 (min ε τ) then
      W1p.gradient (wTrans s hs) else 0)‖ ^ 2) (𝓝[>] 0)
      (𝓝 (τ ^ 2 * ∫ z in rectStrip 0 τ I, (⟪W1p.gradient w z, e₁⟫_ℝ) ^ 2)) := by
    have hcont : Continuous (fun x :
        Lp (WithLp 2 (ℝ × ℝ)) 2 (volume.restrict (V : Set (WithLp 2 (ℝ × ℝ)))) ↦
        τ ^ 2 * ‖Q x‖ ^ 2) :=
      continuous_const.mul ((Q.continuous.norm).pow 2)
    have hnorm := hcont.continuousAt.tendsto.comp hgrad_tend
    have hres : ‖Q (W1p.gradient (W1p.restrictL hVΩ w))‖ ^ 2 =
        ∫ z in rectStrip 0 τ I, (⟪W1p.gradient w z, e₁⟫_ℝ) ^ 2 := by
      rw [hQ_eq, norm_sq_innerE1Lp_eq V (W1p.restrictL hVΩ w)]
      conv_rhs => rw [← coe_rectStripOpens 0 τ I]
      exact integral_congr_ae ((W1p.gradient_restrictL_ae hVΩ w).mono fun z hz ↦ by
        dsimp only; rw [hz])
    simpa only [Function.comp_def, ← W1p.gradient_restrictL hVΩ w, hres] using hnorm
  have hev : ∀ᶠ s in 𝓝[>] 0,
      ‖if hs : s ∈ Ioo 0 (min ε τ) then W1p.value (wTrans s hs) else 0‖ ^ 2 ≤
        τ ^ 2 * ‖Q (if hs : s ∈ Ioo 0 (min ε τ) then
          W1p.gradient (wTrans s hs) else 0)‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε hτ)] with s hs
    simp only [hs, ↓reduceDIte]
    rw [← W1p.integral_value_sq_eq_norm_value_sq, hQ_eq, norm_sq_innerE1Lp_eq V (wTrans s hs)]
    have hs_ineq := hineq s hs
    rwa [← coe_rectStripOpens 0 τ I] at hs_ineq
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend hev

end FlatStripPoincare

end Papers.arxiv_2609_09570
