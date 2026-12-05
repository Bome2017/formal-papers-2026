module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario Santilli,
"When all parallel sets of a C^1-hypersurface are nowhere C^1-regular",
arXiv:2604.26764 (v1), https://arxiv.org/abs/2604.26764.
Original paper copyright (c) 2026 Mario Santilli, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2604.26764/README.md.
-/

public import PaperLib.Geometry.Convex.SmoothBody
public import Papers.arxiv_2604_26764.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2604_26764.Hypersurface
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Geometry and Baire Category Genericity of $C^1$-Regular Convex Bodies

This module develops the smooth boundary geometry, Hausdorff-metric Baire category structure,
Schneider's genericity theorem on the failure of the inner uniform ball condition, and the
one-dimensional interval counterexample for $C^1$-regular convex bodies in $\mathbb{R}^n$:

- **Equivalence of $C^1$-regularity and smoothness** (`isC1Regular_iff_isSmooth`),
  **$C^1$-boundary of the interior** (`hasC1Boundary_interior_of_isC1Regular`), and
  **interior parallel-set identity**
  (`parallelSet_compl_eq_interiorParallelSet_interior`) for $1 \le n$.
- **Outer-parallel approximation, dense $G_\delta$ topology, and Baire space**
  (`isSmooth_add_closedBall`, `isC1Regular_add_closedBall`,
  `dense_setOf_isC1Regular`, `isOpen_setOf_nonempty_interior`,
  `isGδ_setOf_isC1Regular`, `instBaireSpaceSubtypeIsC1Regular`,
  `instNonemptySubtypeIsC1Regular`).
- **Schneider's Baire category theorem ($2 \le n$)**
  (`eventually_residual_c1Regular_not_hasInnerUniformBallCondition`,
  `eventually_residual_convexBody_isC1Regular_and_not_hasInnerUniformBallCondition`).
- **One-dimensional counterexample ($n = 1$)**
  (`exists_pos_isC1Hypersurface_parallelSet_compl_fin_one`,
  `not_eventually_residual_c1Regular_parallelSet_isNowhereC1Regular_fin_one`).

## Main declarations

- `isC1Regular_iff_isSmooth`: equivalence `IsC1Regular K ↔ K.IsSmooth` for $1 \le n$.
- `hasC1Boundary_interior_of_isC1Regular`: `HasC1Boundary (interior K)` for
  $C^1$-regular convex bodies.
- `parallelSet_compl_eq_interiorParallelSet_interior`: identification of
  $\delta_{\mathbb{R}^n \setminus K}^{-1}(r)$ with `interiorParallelSet (interior K) r`.
- `isSmooth_add_closedBall`, `isC1Regular_add_closedBall`,
  `dense_setOf_isC1Regular`, `isOpen_setOf_nonempty_interior`,
  `isGδ_setOf_isC1Regular`: outer-parallel smoothing and dense $G_\delta$ topology.
- `instBaireSpaceSubtypeIsC1Regular`, `instNonemptySubtypeIsC1Regular`:
  `BaireSpace` and `Nonempty` instances on `{K // IsC1Regular K}` for `NeZero n`.
- `eventually_residual_c1Regular_not_hasInnerUniformBallCondition`,
  `eventually_residual_convexBody_isC1Regular_and_not_hasInnerUniformBallCondition`:
  Baire-generic failure of the inner uniform ball condition in dimensions $2 \le n$.
- `exists_pos_isC1Hypersurface_parallelSet_compl_fin_one`,
  `not_eventually_residual_c1Regular_parallelSet_isNowhereC1Regular_fin_one`:
  one-dimensional refutation when $n = 1$.

## Source correspondence

- `Level_sets_that_are_nowhere_regular.tex` (`arXiv:2604.26764v1`):
  - Section 1 (lines 83–87) and Section 2, Corollary 2.8 (`\label{cor 2}`, lines 216–221):
    `isC1Regular_iff_isSmooth`, `hasC1Boundary_interior_of_isC1Regular`,
    `parallelSet_compl_eq_interiorParallelSet_interior`,
    `instBaireSpaceSubtypeIsC1Regular`,
    `eventually_residual_c1Regular_not_hasInnerUniformBallCondition`,
    `eventually_residual_convexBody_isC1Regular_and_not_hasInnerUniformBallCondition`,
    `exists_pos_isC1Hypersurface_parallelSet_compl_fin_one`,
    `not_eventually_residual_c1Regular_parallelSet_isNowhereC1Regular_fin_one`.

## Formalization notes

- In the unnumbered second theorem of Section 1 (lines 85–87) and Corollary 2.8 (`\label{cor 2}`,
  lines 216–221) of `arXiv:2604.26764v1`, the ambient dimension restriction $2 \le n$ is omitted:
  for $n = 1$, every convex body $K \subseteq \mathbb{R}^1$ with nonempty interior is a
  nondegenerate compact interval $[a, b]$ ($a < b$), so for $0 < r < (b - a) / 2$ the parallel set
  $\delta_{\mathbb{R}^1 \setminus K}^{-1}(r) = \{a + r, b - r\}$ is a nonempty $0$-dimensional
  $C^1$-hypersurface (`exists_pos_isC1Hypersurface_parallelSet_compl_fin_one`,
  `not_eventually_residual_c1Regular_parallelSet_isNowhereC1Regular_fin_one`). The
  generic failure of the inner uniform ball condition holds in dimensions $2 \le n$
  (`eventually_residual_c1Regular_not_hasInnerUniformBallCondition`).
-/

public section

namespace Papers.arxiv_2604_26764

open ConvexBody Filter Set
open scoped ContDiff NNReal Pointwise RealInnerProductSpace Topology

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Shared Geometric and Topological Helpers -/

section Helpers

private lemma coe_singleton_add {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [IsTopologicalAddGroup V] (v : V) (K : ConvexBody V) :
    ((singleton v + K : ConvexBody V) : Set V) = (Homeomorph.addLeft v) '' (K : Set V) := by
  rw [coe_add, coe_singleton, Set.singleton_add]; rfl

private lemma ne_zero_of_norm_eq_one {E : Type*} [SeminormedAddCommGroup E] {u : E}
    (hu : ‖u‖ = 1) : u ≠ 0 := by
  intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu

private lemma notMem_interior_of_forall_inner_le {n : ℕ} {S : Set (Euc n)} {x u : Euc n}
    (hu : ‖u‖ = 1) (hle : ∀ z ∈ S, ⟪u, z⟫ ≤ ⟪u, x⟫) :
    x ∉ interior S := by
  intro hx_int
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  have hmem : x + (δ / 2) • u ∈ S := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), hu, mul_one]
    linarith
  have h1 := hle _ hmem
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at h1
  linarith

private lemma exists_unit_mem_submodule {n : ℕ} {W : Submodule ℝ (Euc n)}
    (hpos : 0 < Module.finrank ℝ W) :
    ∃ e : Euc n, e ∈ W ∧ ‖e‖ = 1 := by
  have _ : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  have hw₀_ne : (w₀ : Euc n) ≠ 0 := fun h ↦ hw₀ (Subtype.ext h)
  refine ⟨‖(w₀ : Euc n)‖⁻¹ • (w₀ : Euc n), W.smul_mem _ w₀.2, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]

private lemma mem_of_tendsto_of_tendsto_convexBody {n : ℕ} {Kseq : ℕ → ConvexBody (Euc n)}
    {K : ConvexBody (Euc n)} {xseq : ℕ → Euc n} {x : Euc n}
    (hx_tend : Tendsto xseq atTop (𝓝 x)) (hK_tend : Tendsto Kseq atTop (𝓝 K))
    (hmem : ∀ k, xseq k ∈ (Kseq k : Set (Euc n))) :
    x ∈ (K : Set (Euc n)) := by
  rw [K.isClosed.mem_iff_infDist_zero K.nonempty]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
  rw [zero_add]
  obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp hx_tend (ε / 2) (half_pos hε)
  obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp hK_tend (ε / 2) (half_pos hε)
  let k := max k₁ k₂
  have hinf : Metric.infDist (xseq k) (K : Set (Euc n)) ≤ ε / 2 :=
    (Metric.infDist_le_hausdorffDist_of_mem (hmem k) hausdorffEDist_ne_top).trans
      (hk₂ k (le_max_right k₁ k₂)).le
  calc Metric.infDist x (K : Set (Euc n))
      ≤ Metric.infDist (xseq k) (K : Set (Euc n)) + dist x (xseq k) :=
        Metric.infDist_le_infDist_add_dist
    _ = Metric.infDist (xseq k) (K : Set (Euc n)) + dist (xseq k) x := by rw [dist_comm x]
    _ ≤ ε / 2 + ε / 2 := add_le_add hinf (hk₁ k (le_max_left k₁ k₂)).le
    _ = ε := add_halves ε

end Helpers

/-! ### Part 1: Equivalence `IsC1Regular ↔ IsSmooth`, `HasC1Boundary`, and Interior Parallel Sets -/

section SmoothEquivalence

private lemma isSmooth_singleton_add {n : ℕ} (v : Euc n) {K : ConvexBody (Euc n)}
    (hK : K.IsSmooth) : (singleton v + K).IsSmooth := by
  have hcoe : ((singleton v + K : ConvexBody (Euc n)) : Set (Euc n)) =
      (Homeomorph.addLeft v) '' (K : Set (Euc n)) := coe_singleton_add v K
  have hInt : (interior ((singleton v + K : ConvexBody (Euc n)) : Set (Euc n))).Nonempty := by
    rw [hcoe, ← (Homeomorph.addLeft v).image_interior]
    exact hK.nonempty_interior.image _
  refine isSmooth_iff.mpr ⟨hInt, fun x hx ↦ ?_⟩
  have hx_fr : x - v ∈ frontier (K : Set (Euc n)) := by
    rw [hcoe, ← (Homeomorph.addLeft v).image_frontier] at hx
    rcases hx with ⟨y, hy, rfl⟩
    simpa [Homeomorph.addLeft] using hy
  have hiff : ∀ u : Euc n, (singleton v + K).IsOuterNormal x u ↔ K.IsOuterNormal (x - v) u := by
    intro u
    rw [isOuterNormal_iff, isOuterNormal_iff]
    refine ⟨fun ⟨_, hu, hle⟩ ↦ ⟨hx_fr, hu, fun y hy ↦ ?_⟩,
      fun ⟨_, hu, hle⟩ ↦ ⟨hx, hu, fun z hz ↦ ?_⟩⟩
    · have hvy : v + y ∈ ((singleton v + K : ConvexBody (Euc n)) : Set (Euc n)) := by
        rw [coe_singleton_add]; exact ⟨y, hy, rfl⟩
      have h1 := hle (v + y) hvy
      rw [inner_add_right] at h1; rw [inner_sub_right]; linarith
    · change z ∈ ((singleton v + K : ConvexBody (Euc n)) : Set (Euc n)) at hz
      rw [coe_singleton_add] at hz
      rcases hz with ⟨y, hy, rfl⟩
      have h1 := hle y hy
      change ⟪u, v + y⟫ ≤ ⟪u, x⟫
      rw [inner_sub_right] at h1; rw [inner_add_right]; linarith
  obtain ⟨u₀, hu₀, huniq⟩ := hK.existsUnique_isOuterNormal hx_fr
  exact ⟨u₀, (hiff u₀).mpr hu₀, fun u hu ↦ huniq u ((hiff u).mp hu)⟩

private lemma smooth_origin_gauge_hasFDerivAt {n : ℕ} {K₀ : ConvexBody (Euc n)} (hK₀ : K₀.IsSmooth)
    (h0 : (0 : Euc n) ∈ interior (K₀ : Set (Euc n))) :
    let g : Euc n → ℝ := gauge (K₀ : Set (Euc n))
    let p : Euc n → Euc n := fun x ↦ (g x)⁻¹ • x
    let u : Euc n → Euc n := fun x ↦ K₀.outerNormal hK₀ (p x)
    let L : Euc n → (Euc n →L[ℝ] ℝ) := fun x ↦ (⟪u x, p x⟫)⁻¹ • innerSL ℝ (u x)
    ContinuousOn L ({0}ᶜ : Set (Euc n)) ∧
      (∀ x : Euc n, x ≠ 0 → HasFDerivAt g (L x) x) ∧
      (∀ x : Euc n, x ≠ 0 → L x x = g x) := by
  intro g p u L
  have hnhds : (K₀ : Set (Euc n)) ∈ 𝓝 (0 : Euc n) := mem_interior_iff_mem_nhds.mp h0
  obtain ⟨δ₀, hδ₀_pos, hball₀⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : Euc n) h0
  have hg_pos : ∀ {x : Euc n}, x ≠ 0 → 0 < g x := fun hx ↦ (K₀.gauge_pos_iff h0).mpr hx
  have hp_fr : ∀ {x : Euc n}, x ≠ 0 → p x ∈ frontier (K₀ : Set (Euc n)) := by
    intro x hx
    have hgx := hg_pos hx
    rw [← gauge_eq_one_iff_mem_frontier K₀.convex hnhds]
    change gauge (K₀ : Set (Euc n)) ((g x)⁻¹ • x) = 1
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hgx.le), smul_eq_mul, inv_mul_cancel₀ hgx.ne']
  have hup_pos : ∀ {x : Euc n}, x ≠ 0 → 0 < ⟪u x, p x⟫ := by
    intro x hx
    have hu_out : K₀.IsOuterNormal (p x) (u x) := K₀.isOuterNormal_outerNormal hK₀ (hp_fr hx)
    have hmem : (δ₀ / 2) • u x ∈ (K₀ : Set (Euc n)) := by
      refine interior_subset (hball₀ ?_)
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        hu_out.norm_eq_one, mul_one]; linarith
    have hle := hu_out.inner_le hmem
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu_out.norm_eq_one] at hle; linarith
  have hL_self : ∀ x : Euc n, x ≠ 0 → L x x = g x := by
    intro x hx
    have hgx := hg_pos hx
    have hup := (hup_pos hx).ne'
    change (⟪u x, p x⟫)⁻¹ * ⟪u x, x⟫ = g x
    have hux : g x * ⟪u x, p x⟫ = ⟪u x, x⟫ := by
      dsimp [p]
      rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hgx.ne', one_mul]
    rw [← hux]; field_simp [hup]
  have hL_le : ∀ x : Euc n, x ≠ 0 → ∀ y : Euc n, L x y ≤ g y := by
    intro x hx y
    by_cases hy : y = 0
    · subst hy; simp [g]
    · have hgy := hg_pos hy
      have hup := hup_pos hx
      have hy_mem : p y ∈ (K₀ : Set (Euc n)) :=
        K₀.isClosed.closure_eq ▸ frontier_subset_closure (hp_fr hy)
      have hinner_le : ⟪u x, p y⟫ ≤ ⟪u x, p x⟫ := K₀.inner_le_outerNormal hK₀ (hp_fr hx) hy_mem
      have hy_eq : y = g y • p y := (smul_inv_smul₀ hgy.ne' y).symm
      change (⟪u x, p x⟫)⁻¹ * ⟪u x, y⟫ ≤ g y
      have huy : ⟪u x, y⟫ = g y * ⟪u x, p y⟫ := by
        conv_lhs => rw [hy_eq]
        rw [real_inner_smul_right]
      rw [huy, inv_mul_le_iff₀ hup, mul_comm (⟪u x, p x⟫)]
      exact mul_le_mul_of_nonneg_left hinner_le hgy.le
  have hg_cont : Continuous g := continuous_gauge K₀.convex hnhds
  have hp_cont : ContinuousOn p ({0}ᶜ : Set (Euc n)) :=
    (hg_cont.continuousOn.inv₀ fun _ hx ↦ (hg_pos hx).ne').smul continuousOn_id
  have hu_cont : ContinuousOn u ({0}ᶜ : Set (Euc n)) :=
    (K₀.continuousOn_outerNormal hK₀).comp hp_cont fun _ hx ↦ hp_fr hx
  have hL_cont : ContinuousOn L ({0}ᶜ : Set (Euc n)) :=
    ((hu_cont.inner hp_cont).inv₀ fun _ hx ↦ (hup_pos hx).ne').smul
      ((innerSL ℝ (E := Euc n)).continuous.comp_continuousOn hu_cont)
  refine ⟨hL_cont, fun x hx ↦ ?_, hL_self⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc_pos
  have hL_at : ContinuousAt L x :=
    (hL_cont x hx).continuousAt (isOpen_compl_singleton.mem_nhds hx)
  have hadd : Tendsto (fun h : Euc n ↦ x + h) (𝓝 0) (𝓝 (x + 0)) :=
    tendsto_const_nhds.add tendsto_id
  rw [add_zero] at hadd
  have hnorm_tend : Tendsto (fun h : Euc n ↦ ‖L (x + h) - L x‖) (𝓝 0) (𝓝 ‖L x - L x‖) :=
    ((hL_at.tendsto.comp hadd).sub tendsto_const_nhds).norm
  rw [sub_self, norm_zero] at hnorm_tend
  filter_upwards [hadd.eventually (isOpen_compl_singleton.mem_nhds hx),
    hnorm_tend.eventually (gt_mem_nhds hc_pos)] with h hxh hnorm_lt
  have hlow : 0 ≤ g (x + h) - g x - L x h := by
    have h1 := hL_le x hx (x + h)
    rw [map_add, hL_self x hx] at h1; linarith
  have hhigh : g (x + h) - g x - L x h ≤ ‖L (x + h) - L x‖ * ‖h‖ := by
    have h1 := hL_le (x + h) hxh x
    have h3 : L (x + h) x + L (x + h) h = g (x + h) := by rw [← map_add, hL_self (x + h) hxh]
    have h4 : g (x + h) - g x - L x h ≤ (L (x + h) - L x) h := by
      change g (x + h) - g x - L x h ≤ L (x + h) h - L x h; linarith
    exact h4.trans ((le_abs_self _).trans ((L (x + h) - L x).le_opNorm h))
  rw [Real.norm_of_nonneg hlow]
  exact hhigh.trans (mul_le_mul_of_nonneg_right hnorm_lt.le (norm_nonneg h))

private lemma frontier_interior_eq_frontier {n : ℕ} {K : ConvexBody (Euc n)}
    (hInt : (interior (K : Set (Euc n))).Nonempty) :
    frontier (interior (K : Set (Euc n))) = frontier (K : Set (Euc n)) := by
  have hcl : closure (interior (K : Set (Euc n))) = (K : Set (Euc n)) := by
    rw [K.convex.closure_interior_eq_closure_of_nonempty_interior hInt, K.isClosed.closure_eq]
  rw [frontier, frontier, hcl, K.isClosed.closure_eq, interior_interior]

private lemma isSmooth_of_isC1Regular {n : ℕ} {K : ConvexBody (Euc n)} (hK : IsC1Regular K) :
    K.IsSmooth := by
  have hInt : (interior (K : Set (Euc n))).Nonempty := hK.nonempty_interior
  have ⟨c₀, hc₀⟩ := hInt
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c₀ hc₀
  refine isSmooth_iff.mpr ⟨hInt, fun a ha ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := K.exists_isOuterNormal hInt ha
  obtain ⟨ν, hν_norm, -, hν_cone⟩ :=
    hK.isC1Hypersurface_frontier.isLocalC1Hypersurface.exists_unit_federerNormalCone ha
  have hmem_cone : ∀ u : Euc n, K.IsOuterNormal a u →
      u ∈ Metric.federerNormalCone (frontier (K : Set (Euc n))) a := by
    intro u hu
    have hproj : a ∈ Metric.metricProjSet (frontier (K : Set (Euc n))) (a + u) := by
      rw [Metric.mem_metricProjSet_iff_inner_le_norm_sq]
      refine ⟨ha, fun q hq ↦ ?_⟩
      have hqK : q ∈ (K : Set (Euc n)) := K.isClosed.closure_eq ▸ frontier_subset_closure hq
      have hle : ⟪u, q - a⟫ ≤ 0 := by rw [inner_sub_right]; linarith [hu.inner_le hqK]
      rw [add_sub_cancel_left]; nlinarith [sq_nonneg ‖q - a‖]
    simpa using Metric.sub_mem_federerNormalCone_of_mem_metricProjSet hproj
  have hsign : ∀ u : Euc n, K.IsOuterNormal a u → ⟪u, c₀ - a⟫ < 0 := by
    intro u hu
    have hmem : c₀ + (δ / 2) • u ∈ (K : Set (Euc n)) := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hu.norm_eq_one, mul_one]; linarith
    have hle := hu.inner_le hmem
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu.norm_eq_one] at hle
    rw [inner_sub_right]; linarith
  have hpm : ∀ u : Euc n, K.IsOuterNormal a u → u = ν ∨ u = -ν := by
    intro u hu
    have hu_span : u ∈ (ℝ ∙ ν : Submodule ℝ (Euc n)) := by
      have h1 := hmem_cone u hu; rwa [hν_cone] at h1
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu_span
    have ht_abs : |t| = 1 := by
      have h1 := hu.norm_eq_one
      rwa [norm_smul, hν_norm, mul_one, Real.norm_eq_abs] at h1
    rcases eq_or_eq_neg_of_abs_eq ht_abs with rfl | rfl
    · exact Or.inl (one_smul ℝ ν)
    · exact Or.inr (neg_one_smul ℝ ν)
  refine ⟨u₀, hu₀, fun u hu ↦ ?_⟩
  have hs_u := hsign u hu
  have hs_u₀ := hsign u₀ hu₀
  rcases hpm u hu with rfl | rfl <;> rcases hpm u₀ hu₀ with rfl | rfl
  · rfl
  · rw [inner_neg_left] at hs_u₀; linarith
  · rw [inner_neg_left] at hs_u; linarith
  · rfl

/-- For $1 \le n$, a convex body $K \subseteq \mathbb{R}^n$ is $C^1$-regular
(`IsC1Regular`) if and only if it is smooth (`ConvexBody.IsSmooth`), meaning that $K$
has nonempty interior and every boundary point admits a unique outer unit normal. -/
theorem isC1Regular_iff_isSmooth {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} :
    IsC1Regular K ↔ K.IsSmooth := by
  refine ⟨isSmooth_of_isC1Regular, fun hK ↦ ?_⟩
  have hInt : (interior (K : Set (Euc n))).Nonempty := hK.nonempty_interior
  have ⟨c₀, hc₀⟩ := hInt
  let K₀ : ConvexBody (Euc n) := singleton (-c₀) + K
  have hK₀ : K₀.IsSmooth := isSmooth_singleton_add (-c₀) hK
  have hK₀_coe : (K₀ : Set (Euc n)) = (Homeomorph.addLeft (-c₀)) '' (K : Set (Euc n)) :=
    coe_singleton_add (-c₀) K
  have h0 : (0 : Euc n) ∈ interior (K₀ : Set (Euc n)) := by
    rw [hK₀_coe, ← (Homeomorph.addLeft (-c₀)).image_interior]
    exact ⟨c₀, hc₀, neg_add_cancel c₀⟩
  have hnhds : (K₀ : Set (Euc n)) ∈ 𝓝 (0 : Euc n) := mem_interior_iff_mem_nhds.mp h0
  let g : Euc n → ℝ := gauge (K₀ : Set (Euc n))
  obtain ⟨hL_cont, hg_deriv, hL_self⟩ := smooth_origin_gauge_hasFDerivAt hK₀ h0
  have hg_cd : ContDiffOn ℝ 1 g ({0}ᶜ : Set (Euc n)) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_compl_singleton]
    exact ⟨fun x hx ↦ (hg_deriv x hx).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr (hL_cont.congr fun x hx ↦ (hg_deriv x hx).fderiv)⟩
  let U : Set (Euc n) := {c₀}ᶜ
  let φ : Euc n → ℝ := fun z ↦ g (z - c₀)
  have hφ_cd : ContDiffOn ℝ 1 φ U :=
    hg_cd.comp (contDiff_id.sub contDiff_const).contDiffOn fun _ hz ↦ sub_ne_zero.mpr hz
  have hφ_grad : ∀ z ∈ U, gradient φ z ≠ 0 := by
    intro z hz hzero
    have hzc : z - c₀ ≠ 0 := sub_ne_zero.mpr hz
    have hfd := (hg_deriv (z - c₀) hzc).comp z ((hasFDerivAt_id z).sub_const c₀)
    have h1 : ⟪gradient φ z, z - c₀⟫ = fderiv ℝ φ z (z - c₀) := inner_gradient_left
    have hfd_val : fderiv ℝ φ z (z - c₀) = g (z - c₀) := by
      have hcomp := hfd.fderiv
      change (fderiv ℝ (g ∘ fun x : Euc n ↦ id x - c₀) z) (z - c₀) = g (z - c₀)
      rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        hL_self (z - c₀) hzc]
    rw [hzero, inner_zero_left, hfd_val] at h1
    exact ((K₀.gauge_pos_iff h0).mpr hzc).ne h1
  have hfr_eq : frontier (K : Set (Euc n)) = U ∩ {z : Euc n | φ z = 1} := by
    have hfr₀ : frontier (K₀ : Set (Euc n)) =
        (Homeomorph.addLeft (-c₀)) '' frontier (K : Set (Euc n)) := by
      rw [hK₀_coe, ← (Homeomorph.addLeft (-c₀)).image_frontier]
    ext z
    have hz_fr : z ∈ frontier (K : Set (Euc n)) ↔ z - c₀ ∈ frontier (K₀ : Set (Euc n)) := by
      rw [hfr₀]
      refine ⟨fun hz ↦ ⟨z, hz, by change -c₀ + z = z - c₀; abel⟩, ?_⟩
      rintro ⟨y, hy, hyz⟩
      change -c₀ + y = z - c₀ at hyz
      have hy_eq : y = z := by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using congrArg (c₀ + ·) hyz
      exact hy_eq ▸ hy
    rw [hz_fr, ← gauge_eq_one_iff_mem_frontier K₀.convex hnhds]
    simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_ofPred_eq, U, φ, g]
    refine ⟨fun h1 ↦ ⟨fun hzc ↦ ?_, h1⟩, fun ⟨_, h1⟩ ↦ h1⟩
    rw [hzc, sub_self, gauge_zero] at h1
    exact zero_ne_one h1
  have hloc : IsLocalC1Hypersurface (frontier (K : Set (Euc n))) :=
    hfr_eq ▸ isLocalC1Hypersurface_inter_levelSet_of_contDiffOn_gradient_ne_zero
      isOpen_compl_singleton hφ_cd hφ_grad 1
  have hne : (frontier (K : Set (Euc n))).Nonempty := by
    let e₀ : Euc n := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he₀_norm : ‖e₀‖ = 1 := by dsimp [e₀]; rw [PiLp.norm_single, norm_one]
    have he₀_ne : e₀ ≠ 0 := ne_zero_of_norm_eq_one he₀_norm
    have hge₀ : 0 < g e₀ := (K₀.gauge_pos_iff h0).mpr he₀_ne
    refine ⟨c₀ + (g e₀)⁻¹ • e₀, ?_⟩
    rw [hfr_eq]
    refine ⟨?_, ?_⟩
    · simp only [U, mem_compl_iff, mem_singleton_iff, add_eq_left]
      exact smul_ne_zero (inv_ne_zero hge₀.ne') he₀_ne
    · change gauge (K₀ : Set (Euc n)) ((c₀ + (g e₀)⁻¹ • e₀) - c₀) = 1
      rw [add_sub_cancel_left, gauge_smul_of_nonneg (inv_nonneg.mpr hge₀.le), smul_eq_mul]
      exact inv_mul_cancel₀ hge₀.ne'
  exact isC1Regular_iff.mpr ⟨hInt, isC1Hypersurface_iff.mpr ⟨hne, hloc⟩⟩

/-- For any $C^1$-regular convex body $K \subseteq \mathbb{R}^n$, its open interior
$\mathrm{Int}(K)$ has $C^1$-boundary (`HasC1Boundary`). -/
theorem hasC1Boundary_interior_of_isC1Regular {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : IsC1Regular K) :
    HasC1Boundary (interior (K : Set (EuclideanSpace ℝ (Fin n)))) := by
  let Ω : Set (Euc n) := interior (K : Set (Euc n))
  have hcl : closure Ω = (K : Set (Euc n)) := by
    rw [K.convex.closure_interior_eq_closure_of_nonempty_interior hK.nonempty_interior,
      K.isClosed.closure_eq]
  have hfr : frontier Ω = frontier (K : Set (Euc n)) :=
    frontier_interior_eq_frontier hK.nonempty_interior
  have hloc : IsLocalC1Hypersurface (frontier Ω) :=
    hfr.symm ▸ hK.isC1Hypersurface_frontier.isLocalC1Hypersurface
  rw [hasC1Boundary_iff]
  intro a ha
  obtain ⟨U, Z, σ, hU, haU, hsrc, htgt, hdim, hσ, hσsymm, himg⟩ :=
    isLocalC1Hypersurface_iff_surjective_diffeomorph.mp hloc a ha
  have himgU : σ '' U = Set.univ := by rw [← hsrc, σ.image_source_eq_target, htgt]
  have hZort_fin : Module.finrank ℝ Zᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal Z
    rw [finrank_euclideanSpace_fin] at hsum; omega
  obtain ⟨e, he_mem, he_norm⟩ := exists_unit_mem_submodule (by omega : 0 < Module.finrank ℝ Zᗮ)
  have he_ne : e ≠ 0 := ne_zero_of_norm_eq_one he_norm
  have hZ_eq : Z = (ℝ ∙ e)ᗮ := by
    have hspan_eq : ℝ ∙ e = Zᗮ := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he_mem))
      (by rw [finrank_span_singleton he_ne, hZort_fin])
    rw [hspan_eq, Submodule.orthogonal_orthogonal]
  have hmem_fr_iff : ∀ v : Euc n, (ℝ ∙ v)ᗮ = Z → ∀ x ∈ U, x ∈ frontier Ω ↔ ⟪v, σ x⟫ = 0 := by
    intro v hvZ x hxU
    have hZ_iff : σ x ∈ (Z : Set (Euc n)) ↔ ⟪v, σ x⟫ = 0 := by
      rw [← hvZ, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
        real_inner_comm]
    rw [← hZ_iff, ← himg]
    exact ⟨fun hxfr ↦ mem_image_of_mem σ ⟨hxU, hxfr⟩,
      fun ⟨y, ⟨hyU, hyfr⟩, hyx⟩ ↦ (σ.injOn (hsrc ▸ hyU) (hsrc ▸ hxU) hyx) ▸ hyfr⟩
  have hsymm_in_U : ∀ y : Euc n, σ.symm y ∈ U ∧ σ (σ.symm y) = y := fun y ↦
    ⟨hsrc ▸ σ.map_target (htgt ▸ mem_univ y), σ.right_inv (htgt ▸ mem_univ y)⟩
  have hdisj_Ω : Disjoint Ω (closure Ω)ᶜ := disjoint_compl_right.mono_left subset_closure
  have hsub_of_ne : ∀ v : Euc n, (ℝ ∙ v)ᗮ = Z →
      ((σ.symm '' {y : Euc n | 0 < ⟪v, y⟫}) ∩ Ω).Nonempty →
      σ.symm '' {y : Euc n | 0 < ⟪v, y⟫} ⊆ Ω := by
    intro v hvZ hne_inter
    have hpre : IsPreconnected (σ.symm '' {y : Euc n | 0 < ⟪v, y⟫}) :=
      ((convex_Ioi (0 : ℝ)).linear_preimage (innerSL ℝ v).toLinearMap).isPreconnected.image _
        hσsymm.continuous.continuousOn
    refine hpre.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
      hdisj_Ω ?_ hne_inter
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hyU, hy_eq⟩ := hsymm_in_U y
    have hy_pos : 0 < ⟪v, y⟫ := hy
    have hnfr : σ.symm y ∉ frontier Ω := fun hfr_mem ↦
      hy_pos.ne' (hy_eq ▸ (hmem_fr_iff v hvZ _ hyU).mp hfr_mem)
    rw [isOpen_interior.frontier_eq, Set.mem_sdiff, not_and_or, not_not] at hnfr
    exact hnfr.symm
  let Upos : Set (Euc n) := σ.symm '' {y : Euc n | 0 < ⟪e, y⟫}
  let Uneg : Set (Euc n) := σ.symm '' {y : Euc n | 0 < ⟪-e, y⟫}
  have he_neg_span : (ℝ ∙ (-e))ᗮ = Z := by
    ext y; rw [hZ_eq]; simp [Submodule.mem_orthogonal_singleton_iff_inner_left]
  have hU_decomp : ∀ x ∈ U, x ∈ frontier Ω ∨ x ∈ Upos ∨ x ∈ Uneg := by
    intro x hxU
    rcases lt_trichotomy ⟪e, σ x⟫ 0 with hlt | heq | hgt
    · exact Or.inr (Or.inr ⟨σ x, by change 0 < ⟪-e, σ x⟫; rw [inner_neg_left]; linarith,
        σ.left_inv (hsrc ▸ hxU)⟩)
    · exact Or.inl ((hmem_fr_iff e hZ_eq.symm x hxU).mpr heq)
    · exact Or.inr (Or.inl ⟨σ x, hgt, σ.left_inv (hsrc ▸ hxU)⟩)
  have hnot_both : ¬ (Upos ⊆ Ω ∧ Uneg ⊆ Ω) := by
    rintro ⟨h1, h2⟩
    have hU_sub_K : U ⊆ (K : Set (Euc n)) := fun x hxU ↦ by
      rw [← hcl]
      rcases hU_decomp x hxU with hxfr | hxpos | hxneg
      · exact hxfr.1
      · exact subset_closure (h1 hxpos)
      · exact subset_closure (h2 hxneg)
    exact ha.2 (by simpa [Ω] using interior_maximal hU_sub_K hU haU)
  have hbuild : ∀ v : Euc n, ‖v‖ = 1 → (ℝ ∙ v)ᗮ = Z →
      σ.symm '' {y : Euc n | 0 < ⟪v, y⟫} ⊆ Ω →
      Disjoint (σ.symm '' {y : Euc n | 0 < ⟪-v, y⟫}) Ω →
      ∃ (U' : Set (Euc n)) (e' : Euc n) (σ' : OpenPartialHomeomorph (Euc n) (Euc n)),
        IsOpen U' ∧ a ∈ U' ∧ σ'.source = U' ∧ ‖e'‖ = 1 ∧
        ContDiffOn ℝ 1 σ' U' ∧ ContDiffOn ℝ 1 σ'.symm (σ' '' U') ∧
        σ' '' (U' ∩ Ω) = {y ∈ σ' '' U' | 0 < ⟪e', y⟫} ∧
        σ' '' (U' ∩ frontier Ω) = {y ∈ σ' '' U' | ⟪e', y⟫ = 0} := by
    intro v hv hvZ hv_sub hv_disj
    refine ⟨U, v, σ, hU, haU, hsrc, hv, hσ, himgU.symm ▸ hσsymm.contDiffOn, ?_, ?_⟩
    · rw [himgU]; ext y
      simp only [mem_image, mem_inter_iff, mem_ofPred_eq, mem_univ, true_and]
      refine ⟨?_, fun hy ↦ ⟨σ.symm y, ⟨(hsymm_in_U y).1, hv_sub ⟨y, hy, rfl⟩⟩, (hsymm_in_U y).2⟩⟩
      rintro ⟨x, ⟨hxU, hxΩ⟩, rfl⟩
      rcases lt_trichotomy ⟪v, σ x⟫ 0 with hlt | heq | hgt
      · exfalso
        have hxneg : x ∈ σ.symm '' {y : Euc n | 0 < ⟪-v, y⟫} :=
          ⟨σ x, by change 0 < ⟪-v, σ x⟫; rw [inner_neg_left]; linarith, σ.left_inv (hsrc ▸ hxU)⟩
        exact Set.disjoint_left.mp hv_disj hxneg hxΩ
      · exact (((hmem_fr_iff v hvZ x hxU).mpr heq).2 (by simpa [Ω] using hxΩ)).elim
      · exact hgt
    · rw [himgU, himg, ← hvZ]; ext y
      simp [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
  obtain ⟨x₀, hx₀U, hx₀Ω⟩ := mem_closure_iff.mp ha.1 U hU haU
  rcases hU_decomp x₀ hx₀U with hfr₀ | hpos₀ | hneg₀
  · exact (hfr₀.2 (by simpa [Ω] using hx₀Ω)).elim
  · have hpos_sub := hsub_of_ne e hZ_eq.symm ⟨x₀, hpos₀, hx₀Ω⟩
    refine hbuild e he_norm hZ_eq.symm hpos_sub ?_
    rw [Set.disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    exact fun hneg_ne ↦ hnot_both ⟨hpos_sub, hsub_of_ne (-e) he_neg_span hneg_ne⟩
  · have hneg_sub := hsub_of_ne (-e) he_neg_span ⟨x₀, hneg₀, hx₀Ω⟩
    refine hbuild (-e) (by rw [norm_neg, he_norm]) he_neg_span hneg_sub ?_
    rw [neg_neg, Set.disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    exact fun hpos_ne ↦ hnot_both ⟨hsub_of_ne e hZ_eq.symm hpos_ne, hneg_sub⟩

private lemma exists_mem_frontier_segment {n : ℕ} {K : ConvexBody (Euc n)} {p q : Euc n}
    (hp : p ∈ interior (K : Set (Euc n))) (hq : q ∉ (K : Set (Euc n))) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • p + t • q ∈ frontier (K : Set (Euc n)) := by
  let γ : ℝ → Euc n := fun t ↦ (1 - t) • p + t • q
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t ∈ (K : Set (Euc n))}
  have hT_closed : IsClosed T := isClosed_Icc.inter (K.isClosed.preimage hγ_cont)
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using interior_subset hp⟩
  have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup T
  have ht₀_mem : t₀ ∈ T := hT_closed.csSup_mem ⟨0, h0T⟩ hT_bdd
  have ht₀_lt : t₀ < 1 := ht₀_mem.1.2.lt_of_ne fun h1 ↦ hq (by simpa [γ, h1] using ht₀_mem.2)
  refine ⟨t₀, ht₀_mem.1, subset_closure ht₀_mem.2, fun hγ_int ↦ ?_⟩
  obtain ⟨ε, hε_pos, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_interior.preimage hγ_cont) t₀ hγ_int
  let δ : ℝ := min (ε / 2) ((1 - t₀) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (by linarith)
  have ht_mem : t₀ + δ ∈ T := by
    refine ⟨⟨by linarith [ht₀_mem.1.1], by linarith [min_le_right (ε / 2) ((1 - t₀) / 2)]⟩, ?_⟩
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε_pos)
  linarith [le_csSup hT_bdd ht_mem]

/-- For $1 \le n$, any convex body $K \subseteq \mathbb{R}^n$ with nonempty interior, and $r > 0$,
the level set $\{x \in \mathbb{R}^n \mid d(x, \mathbb{R}^n \setminus K) = r\}$ coincides with the
interior parallel set `interiorParallelSet (interior K) r`. -/
theorem parallelSet_compl_eq_interiorParallelSet_interior {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hInt : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    {r : ℝ} (hr : 0 < r) :
    {x : EuclideanSpace ℝ (Fin n) |
      Metric.infDist x ((K : Set (EuclideanSpace ℝ (Fin n)))ᶜ) = r} =
      interiorParallelSet (interior (K : Set (EuclideanSpace ℝ (Fin n)))) r := by
  obtain ⟨R, hR_pos, hR_bdd⟩ := K.isBounded.exists_pos_norm_le
  let e₀ : Euc n := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hy₀_compl : (R + 1) • e₀ ∈ (K : Set (Euc n))ᶜ := fun hmem ↦ by
    have hle := hR_bdd _ hmem
    rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one] at hle
    linarith
  have hKc_ne : ((K : Set (Euc n))ᶜ).Nonempty := ⟨(R + 1) • e₀, hy₀_compl⟩
  have ⟨c₀, hc₀⟩ := hInt
  obtain ⟨_, _, hz_fr₀⟩ := exists_mem_frontier_segment hc₀ hy₀_compl
  have hfr_ne : (frontier (K : Set (Euc n))).Nonempty := ⟨_, hz_fr₀⟩
  ext x
  rw [Set.mem_ofPred_eq, mem_interiorParallelSet_iff,
    frontier_interior_eq_frontier hInt]
  by_cases hx : x ∈ interior (K : Set (Euc n))
  · simp only [hx, true_and]
    suffices h : Metric.infDist x ((K : Set (Euc n))ᶜ) = Metric.infDist x (frontier (K : Set _)) by
      rw [h]
    refine le_antisymm ?_ ((Metric.le_infDist hKc_ne).mpr fun y hy ↦ ?_)
    · rw [← Metric.infDist_closure, closure_compl]
      exact Metric.infDist_le_infDist_of_subset (fun _ hz ↦ hz.2) hfr_ne
    · obtain ⟨t, ht, hz_fr⟩ := exists_mem_frontier_segment hx hy
      refine (Metric.infDist_le_dist_of_mem hz_fr).trans ?_
      have hdiff : x - ((1 - t) • x + t • y) = t • (x - y) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm]
      exact mul_le_of_le_one_left dist_nonneg ht.2
  · simp only [hx, false_and, iff_false]
    have hx_cl : x ∈ closure ((K : Set (Euc n))ᶜ) := by rwa [closure_compl]
    rw [← Metric.infDist_closure, Metric.infDist_zero_of_mem hx_cl]
    exact hr.ne

end SmoothEquivalence

/-! ### Part 2: Outer-Parallel Approximation, Dense $G_\delta$, and `BaireSpace` -/

section DenseGDeltaAndBaire

private lemma closedBall_sub_subset_of_closedBall_subset_of_dist_le {n : ℕ}
    {K L : ConvexBody (Euc n)} {c : Euc n} {ρ δ : ℝ} (hδ : 0 ≤ δ) (hδρ : δ ≤ ρ)
    (hsub : Metric.closedBall c ρ ⊆ (K : Set (Euc n))) (hdist : dist K L ≤ δ) :
    Metric.closedBall c (ρ - δ) ⊆ (L : Set (Euc n)) := by
  have hρ : 0 ≤ ρ := hδ.trans hδρ
  have hsub_nn : 0 ≤ ρ - δ := sub_nonneg.mpr hδρ
  have hball_sum :
      closedBall c (ρ - δ) hsub_nn + closedBall (0 : Euc n) δ hδ = closedBall c ρ hρ := by
    rw [eq_iff_supportFun_eq]; ext f
    rw [supportFun_add, supportFun_closedBall, supportFun_closedBall, supportFun_closedBall,
      map_zero]; ring
  have hKL : K ≤ L + closedBall (0 : Euc n) δ hδ := by
    rw [← SetLike.coe_subset_coe, coe_add, coe_closedBall]
    intro x hx
    obtain ⟨y, hy, hxy⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
    have hxy_le : dist x y ≤ δ :=
      hxy ▸ (Metric.infDist_le_hausdorffDist_of_mem hx hausdorffEDist_ne_top).trans hdist
    refine ⟨y, hy, x - y, ?_, add_sub_cancel y x⟩
    rwa [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  have hsub_le : closedBall c ρ hρ ≤ K := SetLike.coe_subset_coe.mp (by rwa [coe_closedBall])
  have hle : closedBall c (ρ - δ) hsub_nn + closedBall (0 : Euc n) δ hδ ≤
      L + closedBall (0 : Euc n) δ hδ := by
    rw [hball_sum]; exact hsub_le.trans hKL
  have hres :=
    SetLike.coe_subset_coe.mpr ((add_le_add_iff_right (closedBall (0 : Euc n) δ hδ)).mp hle)
  rwa [coe_closedBall] at hres

private lemma isOpen_setOf_mem_interior {n : ℕ} (c : Euc n) :
    IsOpen {K : ConvexBody (Euc n) | c ∈ interior (K : Set (Euc n))} := by
  rw [Metric.isOpen_iff]
  intro K hcK
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior c hcK
  have hcl_sub : Metric.closedBall c (r / 2) ⊆ (K : Set (Euc n)) :=
    ((Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_ball).trans interior_subset
  refine ⟨r / 4, by positivity, fun L hLK ↦ ?_⟩
  have hdist : dist K L ≤ r / 4 := by rw [dist_comm]; exact (Metric.mem_ball.mp hLK).le
  have hsub := closedBall_sub_subset_of_closedBall_subset_of_dist_le (by positivity)
    (by linarith) hcl_sub hdist
  rw [show r / 2 - r / 4 = r / 4 by ring] at hsub
  exact interior_maximal (Metric.ball_subset_closedBall.trans hsub) Metric.isOpen_ball
    (Metric.mem_ball_self (by positivity))

/-- Every outer-parallel body $K + \overline{B}(0, \rho)$ ($\rho > 0$) of a convex body
$K \subseteq \mathbb{R}^n$ is smooth (`ConvexBody.IsSmooth`). -/
theorem isSmooth_add_closedBall {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) {ρ : ℝ} (hρ : 0 < ρ) :
    (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ hρ.le).IsSmooth := by
  let L : ConvexBody (Euc n) := K + closedBall (0 : Euc n) ρ hρ.le
  have hball_sub : ∀ p ∈ (K : Set (Euc n)), Metric.ball p ρ ⊆ (L : Set (Euc n)) := by
    intro p hp z hz
    refine ⟨p, hp, z - p, ?_, add_sub_cancel p z⟩
    rw [coe_closedBall, Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hz).le
  obtain ⟨p₀, hp₀⟩ := K.nonempty
  have hInt : (interior (L : Set (Euc n))).Nonempty :=
    ⟨p₀, interior_maximal (hball_sub p₀ hp₀) Metric.isOpen_ball (Metric.mem_ball_self hρ)⟩
  refine isSmooth_iff.mpr ⟨hInt, fun x hx ↦ ?_⟩
  have hxL : x ∈ (L : Set (Euc n)) := L.isClosed.closure_eq ▸ frontier_subset_closure hx
  obtain ⟨p, hp, w, hw, rfl⟩ := Set.mem_add.mp hxL
  have hw_le : ‖w‖ ≤ ρ := by rwa [coe_closedBall, Metric.mem_closedBall, dist_zero_right] at hw
  have hw_eq : ‖w‖ = ρ := by
    refine hw_le.antisymm (not_lt.mp fun hlt ↦ hx.2 ?_)
    exact interior_maximal (hball_sub p hp) Metric.isOpen_ball
      (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
  obtain ⟨u₁, hu₁⟩ := L.exists_isOuterNormal hInt hx
  have huniq : ∀ u : Euc n, L.IsOuterNormal (p + w) u → u = ρ⁻¹ • w := by
    intro u hu
    have hyL : p + ρ • u ∈ (L : Set (Euc n)) := by
      refine ⟨p, hp, ρ • u, ?_, rfl⟩
      rw [coe_closedBall, Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hρ.le, hu.norm_eq_one, mul_one]
    have hge : ρ ≤ ⟪u, w⟫ := by
      have h1 := hu.inner_le hyL
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hu.norm_eq_one] at h1; linarith
    have hle : ⟪u, w⟫ ≤ ρ := by
      calc ⟪u, w⟫ ≤ ‖u‖ * ‖w‖ := real_inner_le_norm u w
        _ = ρ := by rw [hu.norm_eq_one, hw_eq, one_mul]
    have huw : ⟪u, w⟫ = ρ := le_antisymm hle hge
    have hdiff : ‖ρ • u - w‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hρ.le, hu.norm_eq_one, mul_one, hw_eq,
        real_inner_smul_left, huw]; ring
    rw [← sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff)), inv_smul_smul₀ hρ.ne']
  exact ⟨u₁, hu₁, fun u hu ↦ (huniq u hu).trans (huniq u₁ hu₁).symm⟩

/-- For $1 \le n$ and $\rho > 0$, every outer-parallel body $K + \overline{B}(0, \rho)$ of a convex
body $K \subseteq \mathbb{R}^n$ is $C^1$-regular (`IsC1Regular`). -/
theorem isC1Regular_add_closedBall {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) {ρ : ℝ} (hρ : 0 < ρ) :
    IsC1Regular (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ hρ.le) :=
  (isC1Regular_iff_isSmooth hn).mpr (isSmooth_add_closedBall K hρ)

/-- For $1 \le n$, the set of $C^1$-regular convex bodies is dense in
`ConvexBody (EuclideanSpace ℝ (Fin n))` under the Hausdorff metric. -/
theorem dense_setOf_isC1Regular {n : ℕ} (hn : 1 ≤ n) :
    Dense {K : ConvexBody (EuclideanSpace ℝ (Fin n)) | IsC1Regular K} := by
  rw [Metric.dense_iff]
  intro K ε hε
  have hρ : 0 < ε / 2 := half_pos hε
  let B : ConvexBody (Euc n) := closedBall (0 : Euc n) (ε / 2) hρ.le
  refine ⟨K + B, ?_, isC1Regular_add_closedBall hn K hρ⟩
  rw [Metric.mem_ball]
  have hB0 : dist B (0 : ConvexBody (Euc n)) ≤ ε / 2 := by
    rw [← hausdorffDist_coe]
    refine Metric.hausdorffDist_le_of_mem_dist hρ.le (fun z hz ↦ ⟨0, rfl, ?_⟩) ?_
    · rwa [coe_closedBall, Metric.mem_closedBall] at hz
    · rintro _ rfl
      exact ⟨0, by rw [coe_closedBall]; exact Metric.mem_closedBall_self hρ.le, by simp [hρ.le]⟩
  calc dist (K + B) K = dist (K + B) (K + 0) := by rw [add_zero]
    _ ≤ dist K K + dist B 0 := dist_add_add_le K B K 0
    _ = dist B 0 := by rw [dist_self, zero_add]
    _ ≤ ε / 2 := hB0
    _ < ε := half_lt_self hε

/-- The set of convex bodies in $\mathbb{R}^n$ with nonempty interior is open in the Hausdorff
metric topology. -/
theorem isOpen_setOf_nonempty_interior {n : ℕ} :
    IsOpen {K : ConvexBody (EuclideanSpace ℝ (Fin n)) |
      (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty} := by
  have heq : {K : ConvexBody (Euc n) | (interior (K : Set (Euc n))).Nonempty} =
      ⋃ c : Euc n, {K : ConvexBody (Euc n) | c ∈ interior (K : Set (Euc n))} := by
    ext K; simp [Set.Nonempty]
  rw [heq]
  exact isOpen_iUnion isOpen_setOf_mem_interior

private def multiNormalSet {n : ℕ} (m : ℕ) : Set (ConvexBody (Euc n)) :=
  {K : ConvexBody (Euc n) |
    ∃ x ∈ (K : Set (Euc n)), ∃ u₁ u₂ : Euc n,
      ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ 1 / ((m : ℝ) + 1) ≤ ‖u₁ - u₂‖ ∧
      (∀ y ∈ (K : Set (Euc n)), ⟪u₁, y⟫ ≤ ⟪u₁, x⟫) ∧
      (∀ y ∈ (K : Set (Euc n)), ⟪u₂, y⟫ ≤ ⟪u₂, x⟫)}

private lemma inner_le_of_tendsto_convexBody {n : ℕ} {Kseq : ℕ → ConvexBody (Euc n)}
    {K : ConvexBody (Euc n)} {xseq vseq : ℕ → Euc n} {x₀ v₀ : Euc n}
    (hK_tend : Tendsto Kseq atTop (𝓝 K)) (hx_tend : Tendsto xseq atTop (𝓝 x₀))
    (hv_tend : Tendsto vseq atTop (𝓝 v₀))
    (hle : ∀ k, ∀ y ∈ (Kseq k : Set (Euc n)), ⟪vseq k, y⟫ ≤ ⟪vseq k, xseq k⟫) :
    ∀ y ∈ (K : Set (Euc n)), ⟪v₀, y⟫ ≤ ⟪v₀, x₀⟫ := by
  intro y hy
  have hy_approx : ∀ k, ∃ yk ∈ (Kseq k : Set (Euc n)), dist y yk ≤ dist K (Kseq k) := by
    intro k
    obtain ⟨yk, hyk, hdist⟩ := (Kseq k).isCompact.exists_infDist_eq_dist (Kseq k).nonempty y
    refine ⟨yk, hyk, ?_⟩
    rw [← hdist]
    exact Metric.infDist_le_hausdorffDist_of_mem hy (hausdorffEDist_ne_top (K := K) (L := Kseq k))
  choose yseq hyseq hydist using hy_approx
  have hy_tend : Tendsto yseq atTop (𝓝 y) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hK_tend ε hε
    exact ⟨k₀, fun k hk ↦ by
      rw [dist_comm]; exact (hydist k).trans_lt (by simpa [dist_comm] using hk₀ k hk)⟩
  exact le_of_tendsto_of_tendsto (hv_tend.inner hy_tend) (hv_tend.inner hx_tend)
    (Eventually.of_forall fun k ↦ hle k (yseq k) (hyseq k))

private lemma isClosed_multiNormalSet {n : ℕ} (m : ℕ) :
    IsClosed (multiNormalSet (n := n) m) := by
  rw [← isSeqClosed_iff_isClosed]
  intro Kseq K hmem hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let K' : ℕ → ConvexBody (Euc n) := fun k ↦ Kseq (k + N)
  have hlim' : Tendsto K' atTop (𝓝 K) := hlim.comp (tendsto_add_atTop_nat N)
  have hmem' : ∀ k, ∃ x ∈ (K' k : Set (Euc n)), ∃ u₁ u₂ : Euc n,
      ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ 1 / ((m : ℝ) + 1) ≤ ‖u₁ - u₂‖ ∧
      (∀ y ∈ (K' k : Set (Euc n)), ⟪u₁, y⟫ ≤ ⟪u₁, x⟫) ∧
      (∀ y ∈ (K' k : Set (Euc n)), ⟪u₂, y⟫ ≤ ⟪u₂, x⟫) := fun k ↦ hmem (k + N)
  choose x hx u₁ u₂ hu₁ hu₂ hsep hle₁ hle₂ using hmem'
  obtain ⟨M, _, hM_bdd⟩ := K.isBounded.exists_pos_norm_le
  have hx_bdd : ∀ k, x k ∈ Metric.closedBall (0 : Euc n) (M + 1) := by
    intro k
    obtain ⟨z, hz, hxz⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty (x k)
    have hdist_le : dist (x k) z ≤ 1 := by
      rw [← hxz]
      exact (Metric.infDist_le_hausdorffDist_of_mem (hx k)
        (hausdorffEDist_ne_top (K := K' k) (L := K))).trans
        (hN (k + N) (Nat.le_add_left N k)).le
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖x k‖ = ‖(x k - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖x k - z‖ + ‖z‖ := norm_add_le _ _
      _ = dist (x k) z + ‖z‖ := by rw [dist_eq_norm]
      _ ≤ 1 + M := add_le_add hdist_le (hM_bdd z hz)
      _ = M + 1 := add_comm 1 M
  obtain ⟨x₀, _, φ₁, hφ₁, hx_t₁⟩ :=
    (isCompact_closedBall (0 : Euc n) (M + 1)).tendsto_subseq hx_bdd
  obtain ⟨u₁₀, hu₁₀_sph, φ₂, hφ₂, hu₁_t₂⟩ :=
    (isCompact_sphere (0 : Euc n) 1).tendsto_subseq fun k ↦
      show u₁ (φ₁ k) ∈ Metric.sphere (0 : Euc n) 1 by
        rw [Metric.mem_sphere, dist_zero_right]; exact hu₁ (φ₁ k)
  obtain ⟨u₂₀, hu₂₀_sph, φ₃, hφ₃, hu₂_tend⟩ :=
    (isCompact_sphere (0 : Euc n) 1).tendsto_subseq fun k ↦
      show u₂ (φ₁ (φ₂ k)) ∈ Metric.sphere (0 : Euc n) 1 by
        rw [Metric.mem_sphere, dist_zero_right]; exact hu₂ (φ₁ (φ₂ k))
  let ψ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ (φ₃ k))
  have hψ_mono : StrictMono ψ := hφ₁.comp (hφ₂.comp hφ₃)
  have hx_tend : Tendsto (fun k ↦ x (ψ k)) atTop (𝓝 x₀) :=
    hx_t₁.comp (hφ₂.comp hφ₃).tendsto_atTop
  have hu₁_tend : Tendsto (fun k ↦ u₁ (ψ k)) atTop (𝓝 u₁₀) :=
    hu₁_t₂.comp hφ₃.tendsto_atTop
  have hKψ_tend : Tendsto (fun k ↦ K' (ψ k)) atTop (𝓝 K) :=
    hlim'.comp hψ_mono.tendsto_atTop
  refine ⟨x₀, mem_of_tendsto_of_tendsto_convexBody hx_tend hKψ_tend (fun k ↦ hx (ψ k)),
    u₁₀, u₂₀,
    by rw [Metric.mem_sphere, dist_zero_right] at hu₁₀_sph; exact hu₁₀_sph,
    by rw [Metric.mem_sphere, dist_zero_right] at hu₂₀_sph; exact hu₂₀_sph,
    le_of_tendsto_of_tendsto tendsto_const_nhds ((hu₁_tend.sub hu₂_tend).norm)
      (Eventually.of_forall fun k ↦ hsep (ψ k)),
    inner_le_of_tendsto_convexBody hKψ_tend hx_tend hu₁_tend (fun k ↦ hle₁ (ψ k)),
    inner_le_of_tendsto_convexBody hKψ_tend hx_tend hu₂_tend (fun k ↦ hle₂ (ψ k))⟩

/-- For $1 \le n$, the set of $C^1$-regular convex bodies is a $G_\delta$ subset of
`ConvexBody (EuclideanSpace ℝ (Fin n))`. -/
theorem isGδ_setOf_isC1Regular {n : ℕ} (hn : 1 ≤ n) :
    IsGδ {K : ConvexBody (EuclideanSpace ℝ (Fin n)) | IsC1Regular K} := by
  have heq : {K : ConvexBody (Euc n) | IsC1Regular K} =
      {K : ConvexBody (Euc n) | (interior (K : Set (Euc n))).Nonempty} ∩
        ⋂ m : ℕ, (multiNormalSet (n := n) m)ᶜ := by
    ext K
    rw [mem_ofPred_eq, isC1Regular_iff_isSmooth hn, isSmooth_iff, mem_inter_iff, mem_ofPred_eq,
      mem_iInter]
    refine and_congr_right fun hInt ↦
      ⟨fun huniq m ⟨x, hxK, u₁, u₂, hu₁, hu₂, hsep, hle₁, hle₂⟩ ↦ ?_,
        fun hno x hx_fr ↦ ?_⟩
    · have hx_fr : x ∈ frontier (K : Set (Euc n)) :=
        ⟨subset_closure hxK, notMem_interior_of_forall_inner_le hu₁ hle₁⟩
      obtain ⟨u₀, _, hu₀_uniq⟩ := huniq x hx_fr
      have heq₁ : u₁ = u₀ := hu₀_uniq u₁ (isOuterNormal_iff.mpr ⟨hx_fr, hu₁, hle₁⟩)
      have heq₂ : u₂ = u₀ := hu₀_uniq u₂ (isOuterNormal_iff.mpr ⟨hx_fr, hu₂, hle₂⟩)
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      rw [heq₁, heq₂, sub_self, norm_zero] at hsep; linarith
    · obtain ⟨u₀, hu₀⟩ := K.exists_isOuterNormal hInt hx_fr
      refine ⟨u₀, hu₀, fun u hu ↦ ?_⟩
      by_contra hne
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      exact hno m ⟨x, hu.mem, u, u₀, hu.norm_eq_one, hu₀.norm_eq_one,
        by simpa [Nat.cast_add, Nat.cast_one] using hm.le,
        fun y hy ↦ hu.inner_le hy, fun y hy ↦ hu₀.inner_le hy⟩
  rw [heq]
  exact isOpen_setOf_nonempty_interior.isGδ.inter
    (.iInter_of_isOpen fun m ↦ (isClosed_multiNormalSet m).isOpen_compl)

/-- For positive dimension `NeZero n`, the subspace of $C^1$-regular convex bodies in
$\mathbb{R}^n$ is a Baire space under the Hausdorff metric topology. -/
instance instBaireSpaceSubtypeIsC1Regular {n : ℕ} [NeZero n] :
    BaireSpace {K : ConvexBody (EuclideanSpace ℝ (Fin n)) // IsC1Regular K} :=
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  (isGδ_setOf_isC1Regular hn).baireSpace_of_dense (dense_setOf_isC1Regular hn)

/-- For positive dimension `NeZero n`, the subspace of $C^1$-regular convex bodies in
$\mathbb{R}^n$ is nonempty (witnessed by the closed unit ball $\overline{B}(0, 1)$). -/
instance instNonemptySubtypeIsC1Regular {n : ℕ} [NeZero n] :
    Nonempty {K : ConvexBody (EuclideanSpace ℝ (Fin n)) // IsC1Regular K} :=
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  ⟨⟨closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one, by
    rw [← zero_add (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one)]
    exact isC1Regular_add_closedBall hn (0 : ConvexBody (EuclideanSpace ℝ (Fin n))) zero_lt_one⟩⟩

end DenseGDeltaAndBaire

/-! ### Part 3: Schneider's Baire Category Theorem ($2 \le n$) -/

section SchneiderGenericity

private noncomputable def radHalf (k : ℕ) : ℝ := 1 / (2 * ((k : ℝ) + 1))
private noncomputable def radFull (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
private lemma radHalf_pos (k : ℕ) : 0 < radHalf k := by unfold radHalf; positivity
private lemma radFull_pos (k : ℕ) : 0 < radFull k := by unfold radFull; positivity
private lemma radHalf_add_radHalf (k : ℕ) : radHalf k + radHalf k = radFull k := by
  unfold radHalf radFull; have hne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]; ring

private def innerBallLocus {n : ℕ} (q : ℕ → Euc n) (p : ℕ × ℕ × ℕ) :
    Set {K : ConvexBody (Euc n) // (interior (K : Set (Euc n))).Nonempty} :=
  {K | (Metric.closedBall (q p.1) (radHalf p.2.1) ∩ frontier (K.1 : Set (Euc n))).Nonempty ∧
    ∀ x ∈ Metric.ball (q p.1) (radFull p.2.1) ∩ frontier (K.1 : Set (Euc n)),
      ∃ c : Euc n, Metric.closedBall c (radFull p.2.2) ⊆ (K.1 : Set (Euc n)) ∧
        ‖x - c‖ = radFull p.2.2}

private lemma mem_iUnion_innerBallLocus_of_hasInnerUniformBallCondition {n : ℕ} (hn : 1 ≤ n)
    {q : ℕ → Euc n} (hq : DenseRange q)
    (K : {K : ConvexBody (Euc n) // (interior (K : Set (Euc n))).Nonempty})
    {W : Set ↥(frontier (K.1 : Set (Euc n)))} (hW_open : IsOpen W) (hW_ne : W.Nonempty)
    (hball : HasInnerUniformBallCondition
      (interior (K.1 : Set (Euc n))) (Subtype.val '' W)) :
    ∃ p : ℕ × ℕ × ℕ, K ∈ innerBallLocus q p := by
  obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hW_open
  obtain ⟨w₀, hw₀⟩ := hW_ne
  obtain ⟨ε, hε_pos, hV_ball⟩ := Metric.isOpen_iff.mp hV_open w₀.1 hw₀
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε_pos)
  have hk_lt : radFull k < ε / 2 := by unfold radFull; simpa [Nat.cast_add, Nat.cast_one] using hk
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hq w₀.1 (radHalf k) (radHalf_pos k)
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ :=
    (hasInnerUniformBallCondition_iff_sphere hn).mp hball
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hρ_pos
  have hr_le : radFull m ≤ ρ := by
    unfold radFull
    exact (show 1 / ((m : ℝ) + 1) < ρ by simpa [Nat.cast_add, Nat.cast_one] using hm).le
  refine ⟨(j, k, m), ⟨⟨w₀.1, Metric.mem_closedBall.mpr hj.le, w₀.2⟩, fun x ⟨hx_ball, hx_fr⟩ ↦ ?_⟩⟩
  have hx_in_V : x ∈ V := hV_ball <| by
    rw [Metric.mem_ball] at hx_ball ⊢
    have hhalf_lt : radHalf k < radFull k := by linarith [radHalf_pos k, radHalf_add_radHalf k]
    calc dist x w₀.1 ≤ dist x (q j) + dist (q j) w₀.1 := dist_triangle _ _ _
      _ = dist x (q j) + dist w₀.1 (q j) := by rw [dist_comm (q j)]
      _ < radFull k + radHalf k := add_lt_add hx_ball hj
      _ < ε / 2 + ε / 2 := add_lt_add hk_lt (hhalf_lt.trans hk_lt)
      _ = ε := add_halves ε
  obtain ⟨c₀, hc₀_sub, hxc₀⟩ := hρ_ball x ⟨⟨x, hx_fr⟩, hx_in_V, rfl⟩
  have hc₀_cl : Metric.closedBall c₀ ρ ⊆ (K.1 : Set (Euc n)) := by
    rw [← closure_ball c₀ hρ_pos.ne']
    exact (closure_mono (hc₀_sub.trans interior_subset)).trans K.1.isClosed.closure_eq.subset
  have hr_pos : 0 < radFull m := radFull_pos m
  let c : Euc n := x + (radFull m / ρ) • (c₀ - x)
  have hxc : ‖x - c‖ = radFull m := by
    have hdiff : x - c = (radFull m / ρ) • (x - c₀) := by
      dsimp [c]; rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← smul_neg, neg_sub]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hρ_pos.le), hxc₀,
      div_mul_cancel₀ _ hρ_pos.ne']
  refine ⟨c, fun z hz ↦ hc₀_cl ?_, hxc⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
  have hcc₀ : c - c₀ = (1 - radFull m / ρ) • (x - c₀) := by
    dsimp [c]; rw [sub_smul, one_smul, smul_sub, smul_sub]; abel
  have hcc₀_norm : ‖c - c₀‖ = ρ - radFull m := by
    have h1 : 0 ≤ 1 - radFull m / ρ := sub_nonneg.mpr ((div_le_one hρ_pos).mpr hr_le)
    rw [hcc₀, norm_smul, Real.norm_of_nonneg h1, hxc₀, sub_mul, one_mul,
      div_mul_cancel₀ _ hρ_pos.ne']
  calc ‖z - c₀‖ = ‖(z - c) + (c - c₀)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖z - c‖ + ‖c - c₀‖ := norm_add_le _ _
    _ ≤ radFull m + (ρ - radFull m) := add_le_add hz hcc₀_norm.le
    _ = ρ := add_sub_cancel _ ρ

private lemma exists_frontier_seq_tendsto {n : ℕ} {Kseq : ℕ → ConvexBody (Euc n)}
    {K : ConvexBody (Euc n)} (hlim : Tendsto Kseq atTop (𝓝 K))
    (hInt : (interior (K : Set (Euc n))).Nonempty)
    {x : Euc n} (hx_fr : x ∈ frontier (K : Set (Euc n))) :
    ∃ (idx : ℕ → ℕ) (wseq : ℕ → Euc n),
      (∀ ν, ν ≤ idx ν) ∧ Tendsto wseq atTop (𝓝 x) ∧
      ∀ ν, wseq ν ∈ frontier (Kseq (idx ν) : Set (Euc n)) := by
  obtain ⟨z₀, hz₀⟩ := hInt
  have hxK : x ∈ (K : Set (Euc n)) := K.isClosed.closure_eq ▸ frontier_subset_closure hx_fr
  let s : ℕ → ℝ := fun ν ↦ 1 / (2 * ((ν : ℝ) + 1))
  let pPt : ℕ → Euc n := fun ν ↦ z₀ + (1 - s ν) • (x - z₀)
  let qPt : ℕ → Euc n := fun ν ↦ z₀ + (1 + s ν) • (x - z₀)
  have hs_pos : ∀ ν, 0 < s ν := fun _ ↦ by positivity
  have hs_le : ∀ ν, s ν ≤ 1 / 2 := fun ν ↦
    one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) ν])
  have hp_int : ∀ ν, pPt ν ∈ interior (K : Set (Euc n)) := by
    intro ν
    have hcomb : pPt ν = s ν • z₀ + (1 - s ν) • x := by
      dsimp [pPt]; rw [smul_sub, sub_smul, one_smul, sub_smul, one_smul]; abel
    exact hcomb ▸ K.convex.combo_interior_self_mem_interior hz₀ hxK (hs_pos ν)
      (by linarith [hs_le ν]) (by ring)
  have hq_notMem : ∀ ν, qPt ν ∉ (K : Set (Euc n)) := by
    intro ν hqK
    have h1_pos : 0 < 1 + s ν := by linarith [hs_pos ν]
    have hx_comb : x = (1 - (1 + s ν)⁻¹) • z₀ + (1 + s ν)⁻¹ • qPt ν := by
      dsimp [qPt]; rw [smul_add, inv_smul_smul₀ h1_pos.ne', sub_smul, one_smul]; abel
    have hcoeff_pos : 0 < 1 - (1 + s ν)⁻¹ :=
      sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith [hs_pos ν]))
    exact hx_fr.2 (hx_comb ▸ K.convex.combo_interior_self_mem_interior hz₀ hqK hcoeff_pos
      (inv_nonneg.mpr h1_pos.le) (sub_add_cancel 1 _))
  have hex_idx : ∀ ν : ℕ, ∃ i : ℕ, ν ≤ i ∧
      pPt ν ∈ interior (Kseq i : Set (Euc n)) ∧ qPt ν ∉ (Kseq i : Set (Euc n)) := by
    intro ν
    have hev_p := hlim.eventually ((isOpen_setOf_mem_interior (pPt ν)).mem_nhds (hp_int ν))
    have hd_pos : 0 < Metric.infDist (qPt ν) (K : Set (Euc n)) :=
      (K.isClosed.notMem_iff_infDist_pos K.nonempty).mp (hq_notMem ν)
    have hev_q : ∀ᶠ i in atTop, qPt ν ∉ (Kseq i : Set (Euc n)) := by
      filter_upwards [Metric.tendsto_nhds.mp hlim _ hd_pos] with i hi hq_in
      have hle : Metric.infDist (qPt ν) (K : Set (Euc n)) ≤ dist (Kseq i) K :=
        Metric.infDist_le_hausdorffDist_of_mem hq_in (hausdorffEDist_ne_top (K := Kseq i) (L := K))
      linarith
    exact (eventually_ge_atTop ν |>.and (hev_p.and hev_q)).exists
  choose idx hidx_ge hidx_p hidx_q using hex_idx
  choose tseq htseq hw_fr using fun ν ↦ exists_mem_frontier_segment (hidx_p ν) (hidx_q ν)
  let wseq : ℕ → Euc n := fun ν ↦ (1 - tseq ν) • pPt ν + tseq ν • qPt ν
  have hw_dist : ∀ ν, ‖wseq ν - x‖ ≤ s ν * ‖x - z₀‖ := by
    intro ν
    have hdiff : wseq ν - x = ((2 * tseq ν - 1) * s ν) • (x - z₀) := by
      dsimp [wseq, pPt, qPt]
      calc (1 - tseq ν) • (z₀ + (1 - s ν) • (x - z₀)) +
              tseq ν • (z₀ + (1 + s ν) • (x - z₀)) - x
          = ((1 - tseq ν) + tseq ν) • z₀ +
              ((1 - tseq ν) * (1 - s ν) + tseq ν * (1 + s ν)) • (x - z₀) - x := by
            rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, add_smul]; abel
        _ = (1 : ℝ) • z₀ + (1 + (2 * tseq ν - 1) * s ν) • (x - z₀) - x := by
            rw [show (1 - tseq ν) + tseq ν = (1 : ℝ) by ring,
              show (1 - tseq ν) * (1 - s ν) + tseq ν * (1 + s ν) =
                1 + (2 * tseq ν - 1) * s ν by ring]
        _ = ((2 * tseq ν - 1) * s ν) • (x - z₀) := by rw [one_smul, add_smul, one_smul]; abel
    have habs : |(2 * tseq ν - 1) * s ν| ≤ s ν := by
      rw [abs_mul, abs_of_pos (hs_pos ν)]
      exact mul_le_of_le_one_left (hs_pos ν).le
        (abs_le.mpr ⟨by linarith [(htseq ν).1], by linarith [(htseq ν).2]⟩)
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
  refine ⟨idx, wseq, hidx_ge, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, hw_fr⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / (‖x - z₀‖ + 1) by positivity)
  refine ⟨N, fun ν hν ↦ ?_⟩
  have hs_lt : s ν < ε / (‖x - z₀‖ + 1) := by
    have h1 : s ν ≤ 1 / ((ν : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) ν])
    have h2 : 1 / ((ν : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hν 1)
    exact (h1.trans h2).trans_lt (by simpa [Nat.cast_add, Nat.cast_one] using hN)
  rw [dist_eq_norm]
  calc ‖wseq ν - x‖ ≤ s ν * ‖x - z₀‖ := hw_dist ν
    _ ≤ s ν * (‖x - z₀‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (hs_pos ν).le
    _ < (ε / (‖x - z₀‖ + 1)) * (‖x - z₀‖ + 1) := mul_lt_mul_of_pos_right hs_lt (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma isClosed_innerBallLocus {n : ℕ} (q : ℕ → Euc n) (p : ℕ × ℕ × ℕ) :
    IsClosed (innerBallLocus q p) := by
  rw [← isSeqClosed_iff_isClosed]
  intro Kseq K hA hlim
  have hlim_val : Tendsto (fun i ↦ (Kseq i).1) atTop (𝓝 K.1) :=
    (continuous_subtype_val.tendsto K).comp hlim
  refine ⟨?_, ?_⟩
  · choose xseq hx_ball hx_fr using fun i ↦ (hA i).1
    obtain ⟨x₀, hx₀_ball, φ, hφ_mono, hx_tend⟩ :=
      (isCompact_closedBall (q p.1) (radHalf p.2.1)).tendsto_subseq hx_ball
    have hKφ : Tendsto (fun k ↦ (Kseq (φ k)).1) atTop (𝓝 K.1) :=
      hlim_val.comp hφ_mono.tendsto_atTop
    have hx₀_K : x₀ ∈ (K.1 : Set (Euc n)) :=
      mem_of_tendsto_of_tendsto_convexBody hx_tend hKφ fun k ↦
        (Kseq (φ k)).1.isClosed.closure_eq ▸ frontier_subset_closure (hx_fr (φ k))
    have hx₀_nint : x₀ ∉ interior (K.1 : Set (Euc n)) := by
      intro hx₀_int
      obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
      have hcl_sub : Metric.closedBall x₀ (η / 2) ⊆ (K.1 : Set (Euc n)) :=
        ((Metric.closedBall_subset_ball (half_lt_self hη_pos)).trans hη_ball).trans interior_subset
      obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp hx_tend (η / 4) (by positivity)
      obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp hKφ (η / 4) (by positivity)
      let k := max k₁ k₂
      have hdist : dist K.1 (Kseq (φ k)).1 ≤ η / 4 := by
        rw [dist_comm]; exact (hk₂ k (le_max_right k₁ k₂)).le
      have hsub := closedBall_sub_subset_of_closedBall_subset_of_dist_le (by positivity)
        (by linarith) hcl_sub hdist
      rw [show η / 2 - η / 4 = η / 4 by ring] at hsub
      exact (hx_fr (φ k)).2 (interior_maximal (Metric.ball_subset_closedBall.trans hsub)
        Metric.isOpen_ball (hk₁ k (le_max_left k₁ k₂)))
    exact ⟨x₀, hx₀_ball, subset_closure hx₀_K, hx₀_nint⟩
  · rintro x ⟨hx_ball, hx_fr⟩
    obtain ⟨idx, wseq, hidx_ge, hw_tend, hw_fr⟩ :=
      exists_frontier_seq_tendsto hlim_val K.2 hx_fr
    have hidx_lim : Tendsto (fun ν ↦ (Kseq (idx ν)).1) atTop (𝓝 K.1) :=
      hlim_val.comp (tendsto_atTop_mono hidx_ge tendsto_id)
    obtain ⟨ν₀, hν₀⟩ := ((hw_tend.eventually (Metric.isOpen_ball.mem_nhds hx_ball)).and
      (hw_tend.eventually (Metric.ball_mem_nhds x zero_lt_one))).exists_forall_of_atTop
    choose cseq hc_sub hc_norm using fun k ↦
      (hA (idx (k + ν₀))).2 (wseq (k + ν₀))
        ⟨(hν₀ (k + ν₀) (Nat.le_add_left ν₀ k)).1, hw_fr (k + ν₀)⟩
    have hc_bdd : ∀ k, cseq k ∈ Metric.closedBall x (radFull p.2.2 + 1) := by
      intro k
      have hwx : ‖wseq (k + ν₀) - x‖ ≤ 1 := by
        simpa [dist_eq_norm] using (hν₀ (k + ν₀) (Nat.le_add_left ν₀ k)).2.le
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖cseq k - x‖ = ‖(wseq (k + ν₀) - x) - (wseq (k + ν₀) - cseq k)‖ := by congr 1; abel
        _ ≤ ‖wseq (k + ν₀) - x‖ + ‖wseq (k + ν₀) - cseq k‖ := norm_sub_le _ _
        _ ≤ 1 + radFull p.2.2 := by linarith [hc_norm k]
        _ = radFull p.2.2 + 1 := add_comm 1 _
    obtain ⟨c₀, _, ψ, hψ_mono, hc_tend⟩ :=
      (isCompact_closedBall x (radFull p.2.2 + 1)).tendsto_subseq hc_bdd
    have hwψ_tend : Tendsto (fun k ↦ wseq (ψ k + ν₀)) atTop (𝓝 x) :=
      (hw_tend.comp (tendsto_add_atTop_nat ν₀)).comp hψ_mono.tendsto_atTop
    have hKψ_tend : Tendsto (fun k ↦ (Kseq (idx (ψ k + ν₀))).1) atTop (𝓝 K.1) :=
      (hidx_lim.comp (tendsto_add_atTop_nat ν₀)).comp hψ_mono.tendsto_atTop
    have hxc₀ : ‖x - c₀‖ = radFull p.2.2 :=
      tendsto_nhds_unique ((hwψ_tend.sub hc_tend).norm)
        (tendsto_const_nhds.congr fun k ↦ (hc_norm (ψ k)).symm)
    refine ⟨c₀, fun y hy ↦ ?_, hxc₀⟩
    have hy_seq_tend : Tendsto (fun k ↦ (y - c₀) + cseq (ψ k)) atTop (𝓝 ((y - c₀) + c₀)) :=
      tendsto_const_nhds.add hc_tend
    rw [sub_add_cancel] at hy_seq_tend
    refine mem_of_tendsto_of_tendsto_convexBody hy_seq_tend hKψ_tend fun k ↦ hc_sub (ψ k) ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    simpa [add_sub_cancel_right] using hy

private lemma not_exists_closedBall_touching_pimple {n : ℕ} (hn : 2 ≤ n)
    {K : ConvexBody (Euc n)} {x₀ u : Euc n} (hu : K.IsOuterNormal x₀ u) {δ r : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) {c : Euc n}
    (hc_sub : Metric.closedBall c r ⊆ convexHull ℝ ((K : Set (Euc n)) ∪ {x₀ + δ • u}))
    (hpc : ‖(x₀ + δ • u) - c‖ = r) : False := by
  let pStar : Euc n := x₀ + δ • u
  have hu_ne : u ≠ 0 := ne_zero_of_norm_eq_one hu.norm_eq_one
  have hort_pos : 0 < Module.finrank ℝ (ℝ ∙ u)ᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin] at hsum; omega
  obtain ⟨w, hw_mem, hw_norm⟩ := exists_unit_mem_submodule hort_pos
  have huw : ⟪u, w⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw_mem
  have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm, huw]
  obtain ⟨M, _, hM_bdd⟩ := K.isBounded.exists_pos_norm_le
  let R : ℝ := M + ‖x₀‖ + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg x₀, ‹0 < M›]
  have hK_diam : ∀ y ∈ (K : Set (Euc n)), ‖y - x₀‖ ≤ R := fun y hy ↦
    (norm_sub_le y x₀).trans (by dsimp [R]; linarith [hM_bdd y hy])
  have hv_supp : ∀ s : ℝ, |s| = δ → ∀ z ∈ convexHull ℝ ((K : Set (Euc n)) ∪ {pStar}),
      ⟪R • u + s • w, z⟫ ≤ ⟪R • u + s • w, pStar⟫ := by
    intro s hs
    let v : Euc n := R • u + s • w
    refine convexHull_min ?_ ((convex_Iic ⟪v, pStar⟫).linear_preimage (innerSL ℝ v).toLinearMap)
    rintro y (hyK | rfl)
    · change ⟪v, y⟫ ≤ ⟪v, pStar⟫
      rw [← sub_nonpos, ← inner_sub_right]
      have hyp : y - pStar = (y - x₀) - δ • u := by dsimp [pStar]; abel
      have hexpand : ⟪v, (y - x₀) - δ • u⟫ =
          R * ⟪u, y - x₀⟫ - R * δ + s * ⟪w, y - x₀⟫ := by
        dsimp [v]
        rw [inner_sub_right, inner_add_left, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hu.norm_eq_one, hwu]; ring
      rw [hyp, hexpand]
      have hu_nonpos : ⟪u, y - x₀⟫ ≤ 0 := by rw [inner_sub_right]; linarith [hu.inner_le hyK]
      have hsw_le : s * ⟪w, y - x₀⟫ ≤ δ * R :=
        (le_abs_self _).trans <| (abs_mul s _).le.trans <| by
          rw [hs]
          exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w _) hδ.le).trans
            (by rw [hw_norm, one_mul]; exact mul_le_mul_of_nonneg_left (hK_diam y hyK) hδ.le)
      nlinarith
    · change ⟪v, pStar⟫ ≤ ⟪v, pStar⟫; exact le_rfl
  have hv_align : ∀ v : Euc n, v ≠ 0 →
      (∀ z ∈ convexHull ℝ ((K : Set (Euc n)) ∪ {pStar}), ⟪v, z⟫ ≤ ⟪v, pStar⟫) →
      r • v = ‖v‖ • (pStar - c) := by
    intro v hv_ne hv_le
    have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hz_mem : c + (r / ‖v‖) • v ∈ convexHull ℝ ((K : Set (Euc n)) ∪ {pStar}) := hc_sub <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr.le hvn_pos.le), div_mul_cancel₀ r hvn_pos.ne']
    have h1 := hv_le _ hz_mem
    have hge : r * ‖v‖ ≤ ⟪v, pStar - c⟫ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
      have hdiv : (r / ‖v‖) * ‖v‖ ^ 2 = r * ‖v‖ := by field_simp [hvn_pos.ne']
      rw [inner_sub_right]; linarith
    have hpc' : ‖pStar - c‖ = r := hpc
    have hsq_le : ‖r • v - ‖v‖ • (pStar - c)‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hr.le,
        Real.norm_of_nonneg hvn_pos.le, hpc', real_inner_smul_left, real_inner_smul_right]
      calc (r * ‖v‖) ^ 2 - 2 * (r * (‖v‖ * ⟪v, pStar - c⟫)) + (‖v‖ * r) ^ 2
          = 2 * (r * ‖v‖) * (r * ‖v‖ - ⟪v, pStar - c⟫) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))))
  let vPos : Euc n := R • u + δ • w
  let vNeg : Euc n := R • u + (-δ) • w
  have hvPos_sq : ‖vPos‖ ^ 2 = R ^ 2 + δ ^ 2 := by
    dsimp [vPos]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hR_pos.le,
      Real.norm_of_nonneg hδ.le, hu.norm_eq_one, hw_norm, real_inner_smul_left,
      real_inner_smul_right, huw]; ring
  have hvNeg_sq : ‖vNeg‖ ^ 2 = R ^ 2 + δ ^ 2 := by
    dsimp [vNeg]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hR_pos.le,
      Real.norm_eq_abs, abs_neg, abs_of_pos hδ, hu.norm_eq_one, hw_norm,
      real_inner_smul_left, real_inner_smul_right, huw]; ring
  have hnorms_eq : ‖vPos‖ = ‖vNeg‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hvPos_sq.trans hvNeg_sq.symm)
  have hvPos_ne : vPos ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hvPos_sq; nlinarith
  have hvNeg_ne : vNeg ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hvNeg_sq; nlinarith
  have heqPos := hv_align vPos hvPos_ne (hv_supp δ (abs_of_pos hδ))
  have heqNeg := hv_align vNeg hvNeg_ne (hv_supp (-δ) (by rw [abs_neg, abs_of_pos hδ]))
  rw [← hnorms_eq] at heqNeg
  have hv_eq : vPos = vNeg := smul_right_injective (Euc n) hr.ne' (heqPos.trans heqNeg.symm)
  have hinner_w := congrArg (⟪w, ·⟫) hv_eq
  dsimp [vPos, vNeg] at hinner_w
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, hwu, real_inner_self_eq_norm_sq, hw_norm] at hinner_w
  linarith

private lemma isNowhereDense_innerBallLocus {n : ℕ} (hn : 2 ≤ n) (q : ℕ → Euc n)
    (p : ℕ × ℕ × ℕ) : IsNowhereDense (innerBallLocus q p) := by
  rw [IsClosed.isNowhereDense_iff (isClosed_innerBallLocus q p), eq_empty_iff_forall_notMem]
  intro K hK_int
  have hK_mem : K ∈ innerBallLocus q p := interior_subset hK_int
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK_int)
  obtain ⟨x₀, hx₀_ball, hx₀_fr⟩ := hK_mem.1
  obtain ⟨u, hu⟩ := K.1.exists_isOuterNormal K.2 hx₀_fr
  let δ : ℝ := min ε (radHalf p.2.1) / 2
  have hmin_pos : 0 < min ε (radHalf p.2.1) := lt_min hε_pos (radHalf_pos p.2.1)
  have hδ_pos : 0 < δ := half_pos hmin_pos
  have hδ_lt_ε : δ < ε := (half_lt_self hmin_pos).trans_le (min_le_left _ _)
  have hδ_lt_rad : δ < radHalf p.2.1 := (half_lt_self hmin_pos).trans_le (min_le_right _ _)
  let pStar : Euc n := x₀ + δ • u
  let Anc : TopologicalSpace.NonemptyCompacts (Euc n) :=
    ⟨⟨(K.1 : Set (Euc n)) ∪ {pStar}, K.1.isCompact.union isCompact_singleton⟩,
      K.1.nonempty.mono subset_union_left⟩
  let P : ConvexBody (Euc n) := Anc.convexHullBody
  have hK_sub_P : (K.1 : Set (Euc n)) ⊆ (P : Set (Euc n)) :=
    subset_union_left.trans (subset_convexHull ℝ _)
  have hpStar_mem : pStar ∈ (P : Set (Euc n)) := subset_convexHull ℝ _ (Or.inr rfl)
  have hP_int : (interior (P : Set (Euc n))).Nonempty := K.2.mono (interior_mono hK_sub_P)
  have hP_sub_add : (P : Set (Euc n)) ⊆ (K.1 : Set (Euc n)) + Metric.closedBall (0 : Euc n) δ := by
    refine convexHull_min ?_ (K.1.convex.add (convex_closedBall 0 δ))
    rintro z (hzK | rfl)
    · exact ⟨z, hzK, 0, Metric.mem_closedBall_self hδ_pos.le, add_zero z⟩
    · refine ⟨x₀, hu.mem, δ • u, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hδ_pos.le,
        hu.norm_eq_one, mul_one]
  have hdist_PK : dist P K.1 ≤ δ := by
    rw [← hausdorffDist_coe]
    refine Metric.hausdorffDist_le_of_mem_dist hδ_pos.le ?_
      (fun y hy ↦ ⟨y, hK_sub_P hy, by simpa using hδ_pos.le⟩)
    intro z hz
    obtain ⟨y, hy, b, hb, rfl⟩ := Set.mem_add.mp (hP_sub_add hz)
    exact ⟨y, hy, by simpa [Metric.mem_closedBall, dist_eq_norm] using hb⟩
  have hP_in_A :
      (⟨P, hP_int⟩ : {M : ConvexBody (Euc n) // (interior (M : Set (Euc n))).Nonempty}) ∈
      innerBallLocus q p :=
    hε_ball (by rw [Metric.mem_ball, Subtype.dist_eq]; exact hdist_PK.trans_lt hδ_lt_ε)
  have hpStar_ball : pStar ∈ Metric.ball (q p.1) (radFull p.2.1) := by
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hx₀_ball
    have hpx₀ : dist pStar x₀ = δ := by
      dsimp [pStar]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_pos.le,
        hu.norm_eq_one, mul_one]
    calc dist pStar (q p.1) ≤ dist pStar x₀ + dist x₀ (q p.1) := dist_triangle _ _ _
      _ = δ + dist x₀ (q p.1) := by rw [hpx₀]
      _ < radHalf p.2.1 + radHalf p.2.1 := add_lt_add_of_lt_of_le hδ_lt_rad hx₀_ball
      _ = radFull p.2.1 := radHalf_add_radHalf p.2.1
  have hu_le_P : ∀ z ∈ (P : Set (Euc n)), ⟪u, z⟫ ≤ ⟪u, pStar⟫ := by
    refine convexHull_min ?_ ((convex_Iic ⟪u, pStar⟫).linear_preimage (innerSL ℝ u).toLinearMap)
    rintro z (hzK | rfl)
    · change ⟪u, z⟫ ≤ ⟪u, pStar⟫
      simp only [pStar, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hu.norm_eq_one]
      linarith [hu.inner_le hzK]
    · change ⟪u, pStar⟫ ≤ ⟪u, pStar⟫; exact le_rfl
  have hpStar_fr : pStar ∈ frontier (P : Set (Euc n)) :=
    ⟨subset_closure hpStar_mem, notMem_interior_of_forall_inner_le hu.norm_eq_one hu_le_P⟩
  obtain ⟨c, hc_sub, hpc⟩ := hP_in_A.2 pStar ⟨hpStar_ball, hpStar_fr⟩
  exact not_exists_closedBall_touching_pimple hn hu hδ_pos (radFull_pos p.2.2) hc_sub hpc

private lemma isOpen_and_dense_compl_innerBallLocus {n : ℕ} (hn : 2 ≤ n)
    (q : ℕ → Euc n) (p : ℕ × ℕ × ℕ) :
    let U₀ : Set (ConvexBody (Euc n)) := {K | (interior (K : Set (Euc n))).Nonempty}
    let V : Set (ConvexBody (Euc n)) := Subtype.val '' ((innerBallLocus q p)ᶜ : Set ↥U₀)
    IsOpen V ∧ Dense V := by
  intro U₀ V
  have hn1 : 1 ≤ n := by omega
  have hU₀_open : IsOpen U₀ := isOpen_setOf_nonempty_interior
  have hU₀_dense : Dense U₀ :=
    (dense_setOf_isC1Regular hn1).mono fun _ hK ↦ IsC1Regular.nonempty_interior hK
  have hcompl_dense : Dense ((innerBallLocus q p)ᶜ : Set ↥U₀) :=
    interior_eq_empty_iff_dense_compl.mp
      ((IsClosed.isNowhereDense_iff (isClosed_innerBallLocus q p)).mp
        (isNowhereDense_innerBallLocus hn q p))
  refine ⟨hU₀_open.isOpenMap_subtype_val _ (isClosed_innerBallLocus q p).isOpen_compl, ?_⟩
  rw [Metric.dense_iff]
  intro K ε hε
  obtain ⟨K₁, hK₁_ball, hK₁_U₀⟩ := Metric.dense_iff.mp hU₀_dense K (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂_ball, hK₂_compl⟩ :=
    Metric.dense_iff.mp hcompl_dense ⟨K₁, hK₁_U₀⟩ (ε / 2) (half_pos hε)
  refine ⟨K₂.1, ?_, K₂, hK₂_compl, rfl⟩
  rw [Metric.mem_ball] at hK₁_ball hK₂_ball ⊢
  rw [Subtype.dist_eq] at hK₂_ball
  calc dist K₂.1 K ≤ dist K₂.1 K₁ + dist K₁ K := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hK₂_ball hK₁_ball
    _ = ε := add_halves ε

/-- **Schneider's Baire category theorem for $C^1$-regular convex bodies ($2 \le n$)**: for a
residual set of $C^1$-regular convex bodies $K \subseteq \mathbb{R}^n$, the open interior
$\mathrm{Int}(K)$ fails to satisfy an inner uniform ball condition on every nonempty relatively
open subset $W \subseteq \partial K$. -/
theorem eventually_residual_c1Regular_not_hasInnerUniformBallCondition {n : ℕ} (hn : 2 ≤ n) :
    ∀ᶠ K : {K : ConvexBody (EuclideanSpace ℝ (Fin n)) // IsC1Regular K} in residual _,
      ∀ W : Set ↥(frontier (K.1 : Set (EuclideanSpace ℝ (Fin n)))),
        IsOpen W → W.Nonempty →
          ¬ HasInnerUniformBallCondition
            (interior (K.1 : Set (EuclideanSpace ℝ (Fin n)))) (Subtype.val '' W) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq (Euc n)
  let U₀ : Set (ConvexBody (Euc n)) := {K | (interior (K : Set (Euc n))).Nonempty}
  have hS_dense : Dense {K : ConvexBody (Euc n) | IsC1Regular K} := dense_setOf_isC1Regular hn1
  let V : ℕ × ℕ × ℕ → Set (ConvexBody (Euc n)) :=
    fun p ↦ Subtype.val '' ((innerBallLocus q p)ᶜ : Set ↥U₀)
  let Sreg := {K : ConvexBody (Euc n) // IsC1Regular K}
  have hpre_res : ∀ p : ℕ × ℕ × ℕ,
      ((Subtype.val : Sreg → ConvexBody (Euc n)) ⁻¹' V p) ∈ residual Sreg := by
    intro p
    obtain ⟨hVp_open, hVp_dense⟩ := isOpen_and_dense_compl_innerBallLocus hn q p
    refine residual_of_dense_open (hVp_open.preimage continuous_subtype_val) ?_
    rw [dense_iff_inter_open]
    intro O hO hO_ne
    obtain ⟨O', hO'_open, rfl⟩ := isOpen_induced_iff.mp hO
    obtain ⟨K₀, hK₀_O'⟩ := hO_ne
    have hOV_ne : (O' ∩ V p).Nonempty := hVp_dense.inter_open_nonempty O' hO'_open ⟨K₀.1, hK₀_O'⟩
    obtain ⟨M, ⟨hM_O', hM_V⟩, hM_reg⟩ :=
      hS_dense.inter_open_nonempty (O' ∩ V p) (hO'_open.inter hVp_open) hOV_ne
    exact ⟨⟨M, hM_reg⟩, hM_O', hM_V⟩
  have hall : ∀ᶠ K : Sreg in residual Sreg, ∀ p : ℕ × ℕ × ℕ, K.1 ∈ V p :=
    eventually_countable_forall.mpr hpre_res
  refine hall.mono fun K hKV W hW_open hW_ne hball ↦ ?_
  obtain ⟨p, hp⟩ := mem_iUnion_innerBallLocus_of_hasInnerUniformBallCondition hn1 hq_dense
    ⟨K.1, K.2.nonempty_interior⟩ hW_open hW_ne hball
  obtain ⟨K', hK'_notMem, hK'_eq⟩ := hKV p
  have hK_eq : K' = ⟨K.1, K.2.nonempty_interior⟩ := Subtype.ext hK'_eq
  exact hK'_notMem (hK_eq ▸ hp)

/-- **Ambient Hausdorff-space form of Schneider's genericity theorem ($2 \le n$)**: for a residual
set of convex bodies $K \subseteq \mathbb{R}^n$, $K$ is $C^1$-regular and $\mathrm{Int}(K)$ fails
to satisfy an inner uniform ball condition on every nonempty relatively open subset of
$\partial K$. -/
theorem eventually_residual_convexBody_isC1Regular_and_not_hasInnerUniformBallCondition
    {n : ℕ} (hn : 2 ≤ n) :
    ∀ᶠ K : ConvexBody (EuclideanSpace ℝ (Fin n)) in residual _,
      IsC1Regular K ∧
        ∀ W : Set ↥(frontier (K : Set (EuclideanSpace ℝ (Fin n)))),
          IsOpen W → W.Nonempty →
            ¬ HasInnerUniformBallCondition
              (interior (K : Set (EuclideanSpace ℝ (Fin n)))) (Subtype.val '' W) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq (Euc n)
  let U₀ : Set (ConvexBody (Euc n)) := {K | (interior (K : Set (Euc n))).Nonempty}
  let V : ℕ × ℕ × ℕ → Set (ConvexBody (Euc n)) :=
    fun p ↦ Subtype.val '' ((innerBallLocus q p)ᶜ : Set ↥U₀)
  have hV_res : ∀ p : ℕ × ℕ × ℕ, V p ∈ residual (ConvexBody (Euc n)) := fun p ↦
    let ⟨hVp_open, hVp_dense⟩ := isOpen_and_dense_compl_innerBallLocus hn q p
    residual_of_dense_open hVp_open hVp_dense
  have hreg_res : {K : ConvexBody (Euc n) | IsC1Regular K} ∈ residual (ConvexBody (Euc n)) :=
    residual_of_dense_Gδ (isGδ_setOf_isC1Regular hn1) (dense_setOf_isC1Regular hn1)
  have hall_V : ∀ᶠ K : ConvexBody (Euc n) in residual (ConvexBody (Euc n)),
      ∀ p : ℕ × ℕ × ℕ, K ∈ V p :=
    eventually_countable_forall.mpr hV_res
  refine (Filter.eventually_and.mpr ⟨hreg_res, hall_V⟩).mono fun K ⟨hK_reg, hKV⟩ ↦ ⟨hK_reg, ?_⟩
  intro W hW_open hW_ne hball
  obtain ⟨p, hp⟩ := mem_iUnion_innerBallLocus_of_hasInnerUniformBallCondition hn1 hq_dense
    ⟨K, hK_reg.nonempty_interior⟩ hW_open hW_ne hball
  obtain ⟨K', hK'_notMem, hK'_eq⟩ := hKV p
  have hK_eq : K' = ⟨K, hK_reg.nonempty_interior⟩ := Subtype.ext hK'_eq
  exact hK'_notMem (hK_eq ▸ hp)

end SchneiderGenericity

/-! ### Part 4: One-Dimensional Counterexample ($n = 1$) -/

section DimensionOneCounterexample

private noncomputable def finOneEquivReal : Euc 1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 fun _ ↦ t
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖x 0‖ = ‖x‖; symm
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]

private lemma infDist_compl_Icc_of_mem_Ioo {a b t : ℝ} (hat : a < t) (htb : t < b) :
    Metric.infDist t (Set.Icc a b)ᶜ = min (t - a) (b - t) := by
  have hne : ((Set.Icc a b)ᶜ : Set ℝ).Nonempty := ⟨b + 1, fun h ↦ by linarith [h.2]⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · by_cases hle : t - a ≤ b - t
    · rw [min_eq_left hle]
      have hmem : a - ε ∈ (Set.Icc a b)ᶜ := fun h ↦ by linarith [h.1]
      exact (Metric.infDist_le_dist_of_mem hmem).trans_eq <| by
        rw [Real.dist_eq, show t - (a - ε) = t - a + ε by ring, abs_of_pos (by linarith)]
    · rw [min_eq_right (le_of_not_ge hle)]
      have hmem : b + ε ∈ (Set.Icc a b)ᶜ := fun h ↦ by linarith [h.2]
      exact (Metric.infDist_le_dist_of_mem hmem).trans_eq <| by
        rw [Real.dist_eq, show t - (b + ε) = -(b - t + ε) by ring, abs_neg,
          abs_of_pos (by linarith)]
  · refine (Metric.le_infDist hne).mpr fun s hs ↦ ?_
    rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hs; rw [Real.dist_eq]
    rcases hs with hsa | hbs
    · exact (min_le_left _ _).trans ((by linarith : t - a ≤ t - s).trans (le_abs_self _))
    · exact (min_le_right _ _).trans ((by linarith : b - t ≤ -(t - s)).trans (neg_le_abs _))

private lemma isC1Hypersurface_pair_fin_one {p₁ p₂ : Euc 1} (hp_ne : p₁ ≠ p₂) :
    IsC1Hypersurface ({p₁, p₂} : Set (Euc 1)) := by
  rw [isC1Hypersurface_iff]
  refine ⟨⟨p₁, Or.inl rfl⟩, isLocalC1Hypersurface_iff.mpr fun z hz ↦ ?_⟩
  let d : ℝ := dist p₁ p₂
  have hd_pos : 0 < d := dist_pos.mpr hp_ne
  let U : Set (Euc 1) := Metric.ball z d
  let σ : OpenPartialHomeomorph (Euc 1) (Euc 1) :=
    ((Homeomorph.addLeft (-z)).toOpenPartialHomeomorph).restrOpen U Metric.isOpen_ball
  have hUz : U ∩ {p₁, p₂} = {z} := by
    ext y
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, U, Metric.mem_ball]
    refine ⟨?_, fun h ↦ by subst h; exact ⟨by simpa using hd_pos, by simpa using hz⟩⟩
    rintro ⟨hyd, rfl | rfl⟩ <;> rcases hz with rfl | rfl
    · rfl
    · simp [d] at hyd
    · simp [d, dist_comm] at hyd
    · rfl
  have hσ_cd : ContDiffOn ℝ 1 σ U :=
    ((contDiff_const.add contDiff_id).contDiffOn).congr fun _ _ ↦ rfl
  have hσ_symm_cd : ContDiffOn ℝ 1 σ.symm (σ '' U) :=
    ((contDiff_const.add contDiff_id).contDiffOn).congr fun _ _ ↦ rfl
  have hσ_img : σ '' (U ∩ {p₁, p₂}) = ((⊥ : Submodule ℝ (Euc 1)) : Set (Euc 1)) ∩ (σ '' U) := by
    rw [hUz, image_singleton]
    have hσz : σ z = 0 := neg_add_cancel z
    rw [hσz]; ext y
    simp only [mem_singleton_iff, mem_inter_iff, SetLike.mem_coe, Submodule.mem_bot, mem_image]
    exact ⟨fun hy ↦ ⟨hy, z, Metric.mem_ball_self hd_pos, hy ▸ hσz⟩, fun h ↦ h.1⟩
  exact ⟨U, ⊥, σ, Metric.isOpen_ball, Metric.mem_ball_self hd_pos, by simp [σ], by simp,
    hσ_cd, hσ_symm_cd, hσ_img⟩

/-- In ambient dimension $n = 1$, every convex body $K \subseteq \mathbb{R}^1$ with nonempty
interior admits a radius $r > 0$ (specifically $r = (b - a) / 4$ when $K = [a, b]$ with $a < b$)
for which $\{x \in \mathbb{R}^1 \mid d(x, \mathbb{R}^1 \setminus K) = r\}$ is a two-point
$0$-dimensional $C^1$-hypersurface. -/
theorem exists_pos_isC1Hypersurface_parallelSet_compl_fin_one
    (K : ConvexBody (EuclideanSpace ℝ (Fin 1)))
    (hInt : (interior (K : Set (EuclideanSpace ℝ (Fin 1)))).Nonempty) :
    ∃ r > 0,
      IsC1Hypersurface
        {x : EuclideanSpace ℝ (Fin 1) |
          Metric.infDist x ((K : Set (EuclideanSpace ℝ (Fin 1)))ᶜ) = r} := by
  let I : Set ℝ := finOneEquivReal '' (K : Set (Euc 1))
  have hI_cpt : IsCompact I := K.isCompact.image finOneEquivReal.continuous
  have hI_ne : I.Nonempty := K.nonempty.image finOneEquivReal
  have hI_conv : Convex ℝ I := K.convex.linear_image finOneEquivReal.toLinearMap
  let a : ℝ := sInf I
  let b : ℝ := sSup I
  have hab_le : a ≤ b := csInf_le hI_cpt.bddBelow (hI_cpt.sSup_mem hI_ne)
  have hI_eq : I = Set.Icc a b :=
    Subset.antisymm (fun _ ht ↦ ⟨csInf_le hI_cpt.bddBelow ht, le_csSup hI_cpt.bddAbove ht⟩)
      (segment_eq_Icc hab_le ▸
        hI_conv.segment_subset (hI_cpt.sInf_mem hI_ne) (hI_cpt.sSup_mem hI_ne))
  obtain ⟨c₀, hc₀⟩ := hInt
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_ball⟩ := Metric.isOpen_iff.mp isOpen_interior c₀ hc₀
  have hpert : ∀ s : ℝ, |s| < ρ₀ → finOneEquivReal c₀ + s ∈ Set.Icc a b := by
    intro s hs
    rw [← hI_eq]
    refine ⟨finOneEquivReal.symm (finOneEquivReal c₀ + s), interior_subset (hρ₀_ball ?_),
      LinearIsometryEquiv.apply_symm_apply _ _⟩
    rw [Metric.mem_ball, ← finOneEquivReal.dist_map, LinearIsometryEquiv.apply_symm_apply,
      Real.dist_eq, add_sub_cancel_left]
    exact hs
  have hab_lt : a < b := by
    have htNeg := hpert (-(ρ₀ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hρ₀_pos)]; linarith)
    have htPos := hpert (ρ₀ / 2) (by rw [abs_of_pos (half_pos hρ₀_pos)]; linarith)
    linarith [htNeg.1, htPos.2]
  let r : ℝ := (b - a) / 4
  have hr_pos : 0 < r := by dsimp [r]; linarith
  let p₁ : Euc 1 := finOneEquivReal.symm (a + r)
  let p₂ : Euc 1 := finOneEquivReal.symm (b - r)
  have hset_eq : {x : Euc 1 | Metric.infDist x ((K : Set (Euc 1))ᶜ) = r} = {p₁, p₂} := by
    have himg_compl : finOneEquivReal '' ((K : Set (Euc 1))ᶜ) = (Set.Icc a b)ᶜ :=
      hI_eq ▸ finOneEquivReal.toEquiv.image_compl (K : Set (Euc 1))
    ext x
    have hinf_eq : Metric.infDist x ((K : Set (Euc 1))ᶜ) =
        Metric.infDist (finOneEquivReal x) (Set.Icc a b)ᶜ := by
      rw [← himg_compl, Metric.infDist_image finOneEquivReal.isometry]
    simp only [mem_ofPred_eq, hinf_eq, mem_insert_iff, mem_singleton_iff]
    have hp_iff : (x = p₁ ∨ x = p₂) ↔ (finOneEquivReal x = a + r ∨ finOneEquivReal x = b - r) := by
      dsimp [p₁, p₂]; refine ⟨by rintro (rfl | rfl) <;> simp, ?_⟩
      rintro (h | h)
      · exact Or.inl (finOneEquivReal.injective (by simpa using h))
      · exact Or.inr (finOneEquivReal.injective (by simpa using h))
    rw [hp_iff]; set t := finOneEquivReal x
    by_cases ht : t ∈ Set.Ioo a b
    · rw [infDist_compl_Icc_of_mem_Ioo ht.1 ht.2]
      refine ⟨fun hmin ↦ ?_, ?_⟩
      · have h1 : r ≤ t - a := hmin ▸ min_le_left _ _
        have h2 : r ≤ b - t := hmin ▸ min_le_right _ _
        rcases min_cases (t - a) (b - t) with ⟨heq, _⟩ | ⟨heq, _⟩
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      · rintro (ht_eq | ht_eq) <;> rw [ht_eq]
        · exact (min_eq_left (by dsimp [r]; linarith)).trans (by ring)
        · exact (min_eq_right (by dsimp [r]; linarith)).trans (by ring)
    · refine ⟨fun hinf ↦ ?_, ?_⟩
      · rw [← Metric.infDist_closure,
          Metric.infDist_zero_of_mem (by rwa [closure_compl, interior_Icc, mem_compl_iff])] at hinf
        linarith
      · rintro (ht_eq | ht_eq) <;> rw [ht_eq] at ht
        · exact (ht ⟨by linarith, by dsimp [r]; linarith⟩).elim
        · exact (ht ⟨by dsimp [r]; linarith, by linarith⟩).elim
  have hp_ne : p₁ ≠ p₂ := fun heq ↦ by
    have h := congrArg finOneEquivReal heq
    simp only [p₁, p₂, LinearIsometryEquiv.apply_symm_apply] at h; dsimp [r] at h; linarith
  exact ⟨r, hr_pos, hset_eq ▸ isC1Hypersurface_pair_fin_one hp_ne⟩

/-- In ambient dimension $n = 1$, it is **not** true for a residual set of $C^1$-regular convex
bodies $K \subseteq \mathbb{R}^1$ that $\{x \in \mathbb{R}^1 \mid d(x, \mathbb{R}^1 \setminus K)
= r\}$ is nowhere $C^1$-regular for all $r > 0$. -/
theorem not_eventually_residual_c1Regular_parallelSet_isNowhereC1Regular_fin_one :
    ¬ ∀ᶠ K : {K : ConvexBody (EuclideanSpace ℝ (Fin 1)) // IsC1Regular K} in residual _,
      ∀ r > 0,
        IsNowhereC1Regular
          {x : EuclideanSpace ℝ (Fin 1) |
            Metric.infDist x ((K.1 : Set (EuclideanSpace ℝ (Fin 1)))ᶜ) = r} := by
  intro hev
  obtain ⟨K, hK⟩ := (dense_of_mem_residual hev).nonempty
  obtain ⟨r, hr_pos, hC1⟩ :=
    exists_pos_isC1Hypersurface_parallelSet_compl_fin_one K.1 K.2.nonempty_interior
  have hnowhere := isNowhereC1Regular_iff.mp (hK r hr_pos) Set.univ isOpen_univ
  rw [univ_inter] at hnowhere
  exact hnowhere hC1

end DimensionOneCounterexample

end Papers.arxiv_2604_26764

end
