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

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Papers.arxiv_2609_09570.StripPoincare

/-!
# Boundary-Layer Poincaré Inequality on Bounded Lipschitz Domains

This module defines the boundary layer strip $\omega^\delta$ of an open subset
$\omega \subseteq \mathbb{R}^2$ and formalizes the boundary-layer Poincaré inequality (Part `(iv)`
of the density proof for confined linearly elastic elliptic membrane shells).

## Main declarations

- **Boundary layer strip $\omega^\delta$**:
  - `Papers.arxiv_2609_09570.boundaryStrip`:
    $\{y \in \omega : \mathrm{dist}(y, \partial\omega) < \delta\}$.
  - `Papers.arxiv_2609_09570.boundaryStrip_def`, `Papers.arxiv_2609_09570.mem_boundaryStrip`,
    `Papers.arxiv_2609_09570.isOpen_boundaryStrip`,
    `Papers.arxiv_2609_09570.measurableSet_boundaryStrip`,
    `Papers.arxiv_2609_09570.boundaryStrip_subset`, `Papers.arxiv_2609_09570.boundaryStrip_mono`.
  - `Papers.arxiv_2609_09570.frontier_nonempty_of_isBounded_nonempty`: nonemptiness of
    $\partial\omega$ for nonempty bounded open $\omega \subseteq \mathbb{R}^2$.
  - `Papers.arxiv_2609_09570.infDist_frontier_pos_of_mem`,
    `Papers.arxiv_2609_09570.eventually_notMem_boundaryStrip`: strict positivity of
    $\mathrm{dist}(y, \partial\omega)$ on bounded $\omega$ and eventual exit from shrinking strips
    $\omega^{c/(k+1)}$.
- **Boundary-layer Poincaré inequality (Part `(iv)`)**:
  - `Papers.arxiv_2609_09570.exists_boundaryLayer_poincare`: existence of $\delta_0 > 0$,
    $K \ge 1$, and $C > 0$ such that every $u \in H^1_0(\omega)$ and $0 < \delta \le \delta_0$
    satisfy $\int_{\omega^\delta} |u|^2 \le C \delta^2 \int_{\omega^{K\delta}} |\nabla u|^2$.

## Source correspondence

- Part (iv), boundary cover and boundary-layer Poincaré inequality (lines 161–215 of `paper.tex`):
  `Papers.arxiv_2609_09570.boundaryStrip`,
  `Papers.arxiv_2609_09570.exists_boundaryLayer_poincare`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace Topology TauCeti
open scoped ENNReal NNReal

noncomputable section

namespace Papers.arxiv_2609_09570

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Boundary layer strips -/

section BoundaryStrip

/-- The boundary layer strip $\{y \in \omega : \mathrm{dist}(y, \partial\omega) < \delta\}$ for an
open set `ω` in `ℝ²`. -/
def boundaryStrip (ω : Opens ℝ²) (δ : ℝ) : Set ℝ² :=
  {y ∈ (ω : Set ℝ²) | Metric.infDist y (frontier (ω : Set ℝ²)) < δ}

/-- Unfolding lemma for `Papers.arxiv_2609_09570.boundaryStrip`. -/
theorem boundaryStrip_def (ω : Opens ℝ²) (δ : ℝ) :
    boundaryStrip ω δ = {y ∈ (ω : Set ℝ²) | Metric.infDist y (frontier (ω : Set ℝ²)) < δ} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2609_09570.boundaryStrip`. -/
@[simp, grind =]
theorem mem_boundaryStrip (ω : Opens ℝ²) (δ : ℝ) (y : ℝ²) :
    y ∈ boundaryStrip ω δ ↔ y ∈ (ω : Set ℝ²) ∧ Metric.infDist y (frontier (ω : Set ℝ²)) < δ :=
  Iff.rfl

/-- The boundary layer strip `boundaryStrip ω δ` is open in `ℝ²`. -/
theorem isOpen_boundaryStrip (ω : Opens ℝ²) (δ : ℝ) : IsOpen (boundaryStrip ω δ) :=
  ω.isOpen.inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)

/-- The boundary layer strip `boundaryStrip ω δ` is measurable. -/
theorem measurableSet_boundaryStrip (ω : Opens ℝ²) (δ : ℝ) : MeasurableSet (boundaryStrip ω δ) :=
  (isOpen_boundaryStrip ω δ).measurableSet

/-- Every boundary layer strip `boundaryStrip ω δ` is a subset of `ω`. -/
theorem boundaryStrip_subset (ω : Opens ℝ²) (δ : ℝ) : boundaryStrip ω δ ⊆ (ω : Set ℝ²) :=
  fun _ hy ↦ hy.1

/-- Monotonicity of `boundaryStrip ω δ` with respect to the width `δ`. -/
theorem boundaryStrip_mono (ω : Opens ℝ²) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    boundaryStrip ω δ₁ ⊆ boundaryStrip ω δ₂ :=
  fun _ hy ↦ ⟨hy.1, hy.2.trans_le hδ⟩

/-- Every nonempty bounded open subset of `ℝ²` has a nonempty topological frontier. -/
theorem frontier_nonempty_of_isBounded_nonempty {ω : Opens ℝ²}
    (hω : Bornology.IsBounded (ω : Set ℝ²)) (hne : (ω : Set ℝ²).Nonempty) :
    (frontier (ω : Set ℝ²)).Nonempty := by
  by_contra hfr
  rw [not_nonempty_iff_eq_empty] at hfr
  have hcl : IsClosed (ω : Set ℝ²) := by
    refine isClosed_of_closure_subset fun x hx ↦ ?_
    by_contra hxω
    have hx_int : x ∉ interior (ω : Set ℝ²) := by
      simpa only [ω.isOpen.interior_eq] using hxω
    have hx_fr : x ∈ frontier (ω : Set ℝ²) := ⟨hx, hx_int⟩
    rw [hfr] at hx_fr
    exact hx_fr
  have hclopen : IsClopen (ω : Set ℝ²) := ⟨hcl, ω.isOpen⟩
  rcases isClopen_iff.1 hclopen with h_empty | h_univ
  · exact hne.ne_empty h_empty
  · obtain ⟨R, hR⟩ := hω.subset_closedBall (0 : ℝ²)
    let p : ℝ² := WithLp.toLp 2 ![max R 0 + 1, 0]
    have hp : p ∈ Metric.closedBall (0 : ℝ²) R := hR (h_univ.symm ▸ mem_univ p)
    rw [Metric.mem_closedBall, dist_zero_right] at hp
    have hnorm : ‖p‖ = max R 0 + 1 := by
      have hsq : ‖p‖ ^ 2 = (max R 0 + 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [p, Real.norm_eq_abs, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    linarith [le_max_left R 0]

/-- Every point of a bounded open subset `ω` of `ℝ²` lies at strictly positive distance from
`frontier (ω : Set ℝ²)`. -/
theorem infDist_frontier_pos_of_mem {ω : Opens ℝ²}
    (hω : Bornology.IsBounded (ω : Set ℝ²)) {y : ℝ²} (hy : y ∈ (ω : Set ℝ²)) :
    0 < Metric.infDist y (frontier (ω : Set ℝ²)) := by
  have hfr_ne : (frontier (ω : Set ℝ²)).Nonempty :=
    frontier_nonempty_of_isBounded_nonempty hω ⟨y, hy⟩
  have hy_not_fr : y ∉ frontier (ω : Set ℝ²) := by
    intro hmem
    have hy_int : y ∈ interior (ω : Set ℝ²) := by
      rwa [ω.isOpen.interior_eq]
    exact hmem.2 hy_int
  exact (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).1 hy_not_fr

/-- Every point `y ∈ ω` of a bounded open set `ω ⊆ ℝ²` eventually lies outside the shrinking
boundary strips `boundaryStrip ω (c / (k + 1))`. -/
theorem eventually_notMem_boundaryStrip {ω : Opens ℝ²}
    (hω : Bornology.IsBounded (ω : Set ℝ²)) (c : ℝ) {y : ℝ²} (hy : y ∈ (ω : Set ℝ²)) :
    ∀ᶠ k : ℕ in atTop, y ∉ boundaryStrip ω (c / (k + 1 : ℝ)) := by
  have hd : 0 < Metric.infDist y (frontier (ω : Set ℝ²)) :=
    infDist_frontier_pos_of_mem hω hy
  have ht : Tendsto (fun k : ℕ ↦ c / (k + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with k hk hmem
  exact hk.not_ge ((mem_boundaryStrip ω _ y).1 hmem).2.le

end BoundaryStrip

/-! ### Part (iv): Local chart geometry and boundary-layer Poincaré inequality -/

section BoundaryLayerPoincare

private def chartAffine (C : BoundaryGraphChart 2) : ℝ² ≃ᵃⁱ[ℝ] ℝ² :=
  C.rotation.symm.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ ℝ² C.center)

private def chartProfile (C : BoundaryGraphChart 2) : ℝ → ℝ :=
  fun x' ↦ C.profile (WithLp.toLp 2 ![x'])

private def chartBand (C : BoundaryGraphChart 2) (r₀ : ℝ) : Set ℝ² :=
  chartAffine C ''
    {p : ℝ² | p 0 ∈ Ioo (-r₀) r₀ ∧ chartProfile C (p 0) - r₀ < p 1 ∧
      p 1 < chartProfile C (p 0) + r₀}

private def localCurvedStrip (C : BoundaryGraphChart 2) (r₀ τ : ℝ) : Set ℝ² :=
  chartAffine C ''
    {p : ℝ² | p 0 ∈ Ioo (-r₀) r₀ ∧ chartProfile C (p 0) < p 1 ∧
      p 1 < chartProfile C (p 0) + τ}

private lemma chartAffine_apply (C : BoundaryGraphChart 2) (p : ℝ²) :
    chartAffine C p = C.fromCoord p := by
  simpa [chartAffine, vadd_eq_add] using (C.fromCoord_apply p).symm

private lemma chartAffine_symm_apply (C : BoundaryGraphChart 2) (y : ℝ²) :
    (chartAffine C).symm y = C.toCoord y := by
  rw [(chartAffine C).symm_apply_eq, chartAffine_apply, C.fromCoord_toCoord]

private lemma norm_fin1_eq_abs (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq

private lemma tangentialCoord_fin2_eq (p : ℝ²) :
    tangentialCoord p = WithLp.toLp 2 ![p 0] := by
  ext i
  fin_cases i
  simp

private lemma verticalCoord_fin2_eq (p : ℝ²) : verticalCoord p = p 1 := by
  rw [verticalCoord_apply_of_pos (by omega)]
  rfl

private lemma chartProfile_tangentialCoord (C : BoundaryGraphChart 2) (p : ℝ²) :
    C.profile (tangentialCoord p) = chartProfile C (p 0) := by
  rw [tangentialCoord_fin2_eq]
  rfl

private lemma chartProfile_zero {C : BoundaryGraphChart 2} (h0 : C.profile 0 = 0) :
    chartProfile C 0 = 0 := by
  have hz : WithLp.toLp 2 ![(0 : ℝ)] = (0 : EuclideanSpace ℝ (Fin 1)) := by
    ext i
    fin_cases i
    simp
  simpa only [chartProfile, hz] using h0

private lemma lipschitzWith_chartProfile {C : BoundaryGraphChart 2} {M : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 1), |C.profile a - C.profile b| ≤ M * ‖a - b‖) :
    LipschitzWith M.toNNReal (chartProfile C) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal M hM, Real.dist_eq, Real.dist_eq]
  refine (hlip (WithLp.toLp 2 ![x]) (WithLp.toLp 2 ![y])).trans_eq ?_
  rw [norm_fin1_eq_abs]
  simp

private lemma abs_chartProfile_le {C : BoundaryGraphChart 2} {M : ℝ} (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 1), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (x : ℝ) : |chartProfile C x| ≤ M * |x| := by
  have hz : WithLp.toLp 2 ![(0 : ℝ)] = (0 : EuclideanSpace ℝ (Fin 1)) := by
    ext i
    fin_cases i
    simp
  have h1 := hlip (WithLp.toLp 2 ![x]) 0
  rw [h0, sub_zero, sub_zero, norm_fin1_eq_abs] at h1
  simpa only [chartProfile, PiLp.toLp_apply, Matrix.cons_val_zero] using h1

private lemma mem_boundaryCylinder_of_band {C : BoundaryGraphChart 2} {r₀ M : ℝ}
    (hM : 0 < M) (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 1), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    {p : ℝ²} (hp0 : p 0 ∈ Ioo (-r₀) r₀)
    (hlo : chartProfile C (p 0) - r₀ < p 1) (hhi : p 1 < chartProfile C (p 0) + r₀) :
    p ∈ boundaryCylinder 2 r₀ M := by
  have hr₀ : 0 < r₀ := by linarith [hp0.1, hp0.2]
  rw [mem_boundaryCylinder]
  refine ⟨?_, ?_⟩
  · rw [norm_fin1_eq_abs, tangentialCoord_apply]
    exact abs_lt.2 hp0
  · rw [verticalCoord_fin2_eq]
    have hdiff : |p 1 - chartProfile C (p 0)| < r₀ :=
      abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    have hprof : |chartProfile C (p 0)| ≤ M * r₀ :=
      (abs_chartProfile_le h0 hlip (p 0)).trans
        (mul_le_mul_of_nonneg_left (abs_lt.2 hp0).le hM.le)
    have htri : |p 1| ≤ |p 1 - chartProfile C (p 0)| + |chartProfile C (p 0)| := by
      have h1 := abs_add_le (p 1 - chartProfile C (p 0)) (chartProfile C (p 0))
      simpa only [sub_add_cancel] using h1
    have hmul : (M + 1) * r₀ < (2 * M + 2) * r₀ :=
      mul_lt_mul_of_pos_right (by linarith) hr₀
    linarith

private lemma isOpen_affineImage_strip (R : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (I : Opens ℝ) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    IsOpen (R '' {p : ℝ² | p 0 ∈ (I : Set ℝ) ∧ g₁ (p 0) < p 1 ∧ p 1 < g₂ (p 0)}) := by
  have hpre : IsOpen {p : ℝ² | p 0 ∈ (I : Set ℝ) ∧ g₁ (p 0) < p 1 ∧ p 1 < g₂ (p 0)} :=
    (I.isOpen.preimage (PiLp.continuous_apply 2 _ 0)).inter
      ((isOpen_lt (hg₁.comp (PiLp.continuous_apply 2 _ 0))
          (PiLp.continuous_apply 2 _ 1)).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ 1)
          (hg₂.comp (PiLp.continuous_apply 2 _ 0))))
  have himg : R '' {p : ℝ² | p 0 ∈ (I : Set ℝ) ∧ g₁ (p 0) < p 1 ∧ p 1 < g₂ (p 0)} =
      R.symm ⁻¹' {p : ℝ² | p 0 ∈ (I : Set ℝ) ∧ g₁ (p 0) < p 1 ∧ p 1 < g₂ (p 0)} := by
    ext y
    exact ⟨fun ⟨p, hp, hp_eq⟩ ↦ by simpa [← hp_eq] using hp,
      fun hy ↦ ⟨R.symm y, hy, R.apply_symm_apply y⟩⟩
  rw [himg]
  exact hpre.preimage R.symm.continuous

private lemma center_mem_chartBand {C : BoundaryGraphChart 2} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (h0 : C.profile 0 = 0) : C.center ∈ chartBand C r₀ := by
  refine ⟨0, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · simp [hr₀]
  · simp [hr₀]
  · simp [chartProfile_zero h0, hr₀]
  · simp [chartProfile_zero h0, hr₀]
  · simp [chartAffine_apply, C.fromCoord_apply]

private lemma omega_inter_chartBand_eq {ω : Opens ℝ²} {C : BoundaryGraphChart 2} {r₀ M : ℝ}
    (hM : 0 < M) (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 1), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M (ω : Set ℝ²)) :
    (ω : Set ℝ²) ∩ chartBand C r₀ = localCurvedStrip C r₀ r₀ := by
  ext y
  constructor
  · rintro ⟨hyω, ⟨p, ⟨hp0, hplo, hphi⟩, rfl⟩⟩
    have hcyl : p ∈ boundaryCylinder 2 r₀ M :=
      mem_boundaryCylinder_of_band hM h0 hlip hp0 hplo hphi
    have hm : p ∈ C.toCoord '' (ω : Set ℝ²) ∩ boundaryCylinder 2 r₀ M := by
      refine ⟨⟨chartAffine C p, hyω, ?_⟩, hcyl⟩
      rw [← chartAffine_symm_apply C (chartAffine C p), (chartAffine C).symm_apply_apply]
    rw [(BoundaryGraphChart.matchesCylinder_iff.1 hmatch).1, mem_ofPred_eq] at hm
    have hlt : chartProfile C (p 0) < p 1 := by
      rw [← chartProfile_tangentialCoord C p, ← verticalCoord_fin2_eq p]
      exact hm.2
    exact ⟨p, ⟨hp0, hlt, hphi⟩, rfl⟩
  · rintro ⟨p, ⟨hp0, hlt, hphi⟩, rfl⟩
    have hlo : chartProfile C (p 0) - r₀ < p 1 := by linarith
    have hcyl : p ∈ boundaryCylinder 2 r₀ M :=
      mem_boundaryCylinder_of_band hM h0 hlip hp0 hlo hphi
    have hm : p ∈ {q | q ∈ boundaryCylinder 2 r₀ M ∧
        C.profile (tangentialCoord q) < verticalCoord q} := by
      refine ⟨hcyl, ?_⟩
      rw [chartProfile_tangentialCoord, verticalCoord_fin2_eq]
      exact hlt
    rw [← (BoundaryGraphChart.matchesCylinder_iff.1 hmatch).1, mem_inter_iff,
      C.mem_image_toCoord, ← chartAffine_apply] at hm
    exact ⟨hm.1, ⟨p, ⟨hp0, hlo, hphi⟩, rfl⟩⟩

private lemma frontier_inter_chartBand_eq {ω : Opens ℝ²} {C : BoundaryGraphChart 2} {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 1), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M (ω : Set ℝ²)) :
    frontier (ω : Set ℝ²) ∩ chartBand C r₀ =
      chartAffine C '' {p : ℝ² | p 0 ∈ Ioo (-r₀) r₀ ∧ p 1 = chartProfile C (p 0)} := by
  ext y
  constructor
  · rintro ⟨hyfr, ⟨p, ⟨hp0, hplo, hphi⟩, rfl⟩⟩
    have hcyl : p ∈ boundaryCylinder 2 r₀ M :=
      mem_boundaryCylinder_of_band hM h0 hlip hp0 hplo hphi
    have hm : p ∈ C.toCoord '' frontier (ω : Set ℝ²) ∩ boundaryCylinder 2 r₀ M := by
      refine ⟨⟨chartAffine C p, hyfr, ?_⟩, hcyl⟩
      rw [← chartAffine_symm_apply C (chartAffine C p), (chartAffine C).symm_apply_apply]
    rw [(BoundaryGraphChart.matchesCylinder_iff.1 hmatch).2, mem_ofPred_eq] at hm
    have heq : p 1 = chartProfile C (p 0) := by
      rw [← chartProfile_tangentialCoord C p, ← verticalCoord_fin2_eq p]
      exact hm.2
    exact ⟨p, ⟨hp0, heq⟩, rfl⟩
  · rintro ⟨p, ⟨hp0, heq⟩, rfl⟩
    have hlo : chartProfile C (p 0) - r₀ < p 1 := by linarith
    have hhi : p 1 < chartProfile C (p 0) + r₀ := by linarith
    have hcyl : p ∈ boundaryCylinder 2 r₀ M :=
      mem_boundaryCylinder_of_band hM h0 hlip hp0 hlo hhi
    have hm : p ∈ {q | q ∈ boundaryCylinder 2 r₀ M ∧
        verticalCoord q = C.profile (tangentialCoord q)} := by
      refine ⟨hcyl, ?_⟩
      rw [chartProfile_tangentialCoord, verticalCoord_fin2_eq]
      exact heq
    rw [← (BoundaryGraphChart.matchesCylinder_iff.1 hmatch).2, mem_inter_iff,
      C.mem_image_toCoord, ← chartAffine_apply] at hm
    exact ⟨hm.1, ⟨p, ⟨hp0, hlo, hhi⟩, rfl⟩⟩

private lemma localCurvedStrip_subset_boundaryStrip {ω : Opens ℝ²} {C : BoundaryGraphChart 2}
    {r₀ M τ : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 1), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M (ω : Set ℝ²)) (hτr : τ ≤ r₀) :
    localCurvedStrip C r₀ τ ⊆ boundaryStrip ω τ := by
  have hω_eq := omega_inter_chartBand_eq hM h0 hlip hmatch
  have hfr_eq := frontier_inter_chartBand_eq hr₀ hM h0 hlip hmatch
  rintro y ⟨p, ⟨hp0, hlt, hhi⟩, rfl⟩
  have hyω : chartAffine C p ∈ (ω : Set ℝ²) := by
    have hmem : chartAffine C p ∈ localCurvedStrip C r₀ r₀ :=
      ⟨p, ⟨hp0, hlt, hhi.trans_le (by linarith)⟩, rfl⟩
    rw [← hω_eq] at hmem
    exact hmem.1
  let q : ℝ² := WithLp.toLp 2 ![p 0, chartProfile C (p 0)]
  have hq_fr : chartAffine C q ∈ frontier (ω : Set ℝ²) := by
    have hmem : chartAffine C q ∈
        chartAffine C '' {r : ℝ² | r 0 ∈ Ioo (-r₀) r₀ ∧ r 1 = chartProfile C (r 0)} :=
      ⟨q, ⟨by simpa [q] using hp0, by simp [q]⟩, rfl⟩
    rw [← hfr_eq] at hmem
    exact hmem.1
  refine ⟨hyω, (Metric.infDist_le_dist_of_mem hq_fr).trans_lt ?_⟩
  rw [(chartAffine C).isometry.dist_eq p q, dist_eq_norm]
  have hsq : ‖p - q‖ ^ 2 = (p 1 - chartProfile C (p 0)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [q, Real.norm_eq_abs, sq_abs]
  have hnorm : ‖p - q‖ = p 1 - chartProfile C (p 0) :=
    (sq_eq_sq₀ (norm_nonneg _) (by linarith)).1 hsq
  linarith

private lemma setIntegral_biUnion_finset_le {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (t : Finset ι)
    {s : ι → Set X} (hs_meas : ∀ j ∈ t, MeasurableSet (s j))
    (hf_int : ∀ j ∈ t, IntegrableOn f (s j) μ) :
    ∫ x in ⋃ j ∈ t, s j, f x ∂μ ≤ ∑ j ∈ t, ∫ x in s j, f x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t' hat IH =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hs_meas hf_int
    have hB_meas : MeasurableSet (⋃ j ∈ t', s j) :=
      Finset.measurableSet_biUnion t' hs_meas.2
    have hB_int : IntegrableOn f (⋃ j ∈ t', s j) μ :=
      integrableOn_finset_iUnion.2 hf_int.2
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat, ← union_sdiff_self,
      setIntegral_union disjoint_sdiff_self_right (hB_meas.diff hs_meas.1) hf_int.1
        (hB_int.mono_set sdiff_subset)]
    refine add_le_add le_rfl ?_
    exact (setIntegral_mono_set hB_int (Eventually.of_forall hf_nn)
      (Eventually.of_forall (sdiff_subset (s := ⋃ j ∈ t', s j) (t := s a)))).trans
        (IH hs_meas.2 hf_int.2)

private lemma boundaryStrip_subset_biUnion_localCurvedStrip {ω : Opens ℝ²}
    {r₀ M lam δ : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (hlam : 0 < lam)
    (hfr_ne : (frontier (ω : Set ℝ²)).Nonempty) (hfr_cpt : IsCompact (frontier (ω : Set ℝ²)))
    {C_ch : frontier (ω : Set ℝ²) → BoundaryGraphChart 2}
    (hC_zero : ∀ z, (C_ch z).profile 0 = 0)
    (hC_lip : ∀ z, ∀ a b : EuclideanSpace ℝ (Fin 1),
      |(C_ch z).profile a - (C_ch z).profile b| ≤ M * ‖a - b‖)
    (hC_match : ∀ z, (C_ch z).MatchesCylinder r₀ M (ω : Set ℝ²))
    {t : Finset (frontier (ω : Set ℝ²))}
    (hleb : ∀ z ∈ frontier (ω : Set ℝ²),
      ∃ j : t, Metric.ball z lam ⊆ chartBand (C_ch j.1) r₀)
    (hδ_lam : δ < lam) :
    let K := 2 * max M 1
    boundaryStrip ω δ ⊆ ⋃ j ∈ t, localCurvedStrip (C_ch j) r₀ (K * δ) := by
  intro K y hy
  have hK_pos : 0 < K := by
    have h1 : (1 : ℝ) ≤ max M 1 := le_max_right M 1
    linarith
  obtain ⟨hyω, hy_dist⟩ := (mem_boundaryStrip ω δ y).1 hy
  obtain ⟨z, hzfr, hz_eq⟩ := hfr_cpt.exists_infDist_eq_dist hfr_ne y
  have hyz_lt : dist y z < lam := by
    rw [← hz_eq]
    exact hy_dist.trans hδ_lam
  obtain ⟨⟨j, hjt⟩, hball⟩ := hleb z hzfr
  have hz_U : z ∈ chartBand (C_ch j) r₀ := hball (Metric.mem_ball_self hlam)
  have hy_U : y ∈ chartBand (C_ch j) r₀ := hball (by simpa [Metric.mem_ball] using hyz_lt)
  have hy_local : y ∈ localCurvedStrip (C_ch j) r₀ r₀ := by
    rw [← omega_inter_chartBand_eq hM (hC_zero j) (hC_lip j) (hC_match j)]
    exact ⟨hyω, hy_U⟩
  rcases hy_local with ⟨p, ⟨hp0, hp_gt, _⟩, rfl⟩
  have hz_graph :
      z ∈ chartAffine (C_ch j) ''
        {q : ℝ² | q 0 ∈ Ioo (-r₀) r₀ ∧ q 1 = chartProfile (C_ch j) (q 0)} := by
    rw [← frontier_inter_chartBand_eq hr₀ hM (hC_zero j) (hC_lip j) (hC_match j)]
    exact ⟨hzfr, hz_U⟩
  rcases hz_graph with ⟨q, ⟨_, hq1⟩, rfl⟩
  have hcomp := dist_graphSet_ge_and_le_of_lipschitzWith
    (lipschitzWith_chartProfile hM.le (hC_lip j)) p (by linarith)
  have hq_mem : q ∈ graphSet (chartProfile (C_ch j)) := (mem_graphSet _ _).2 hq1
  have hdist_lt : Metric.infDist p (graphSet (chartProfile (C_ch j))) < δ := by
    calc Metric.infDist p (graphSet (chartProfile (C_ch j))) ≤ dist p q :=
          Metric.infDist_le_dist_of_mem hq_mem
      _ = dist (chartAffine (C_ch j) p) (chartAffine (C_ch j) q) :=
          ((chartAffine (C_ch j)).isometry.dist_eq p q).symm
      _ < δ := by rwa [← hz_eq]
  have hdiv_lt : (p 1 - chartProfile (C_ch j) (p 0)) / K < δ := by
    have hcoe : (M.toNNReal : ℝ) = M := Real.coe_toNNReal M hM.le
    have hK_eq : 2 * max (M.toNNReal : ℝ) 1 = K := by simp [K, hcoe]
    rw [← hK_eq]
    exact hcomp.1.trans_lt hdist_lt
  have hlt_Kδ : p 1 < chartProfile (C_ch j) (p 0) + K * δ := by
    have hmul := (div_lt_iff₀ hK_pos).1 hdiv_lt
    linarith
  exact mem_iUnion₂.mpr ⟨j, hjt, ⟨p, ⟨hp0, hp_gt, hlt_Kδ⟩, rfl⟩⟩

/-- **Part (iv): Boundary-layer Poincaré inequality.**
For every bounded Lipschitz domain `ω ⊆ ℝ²`, there exist constants `δ₀ > 0`, `K ≥ 1`, and `C > 0`
such that for all `0 < δ ≤ δ₀` and all `u ∈ H¹₀(ω)`,
`∫ y in boundaryStrip ω δ, (W1p.value (u : W1p volume ω 2) y) ^ 2 ≤`
`C * δ ^ 2 * ∫ y in boundaryStrip ω (K * δ), ‖W1p.gradient (u : W1p volume ω 2) y‖ ^ 2`. -/
theorem exists_boundaryLayer_poincare {ω : Opens ℝ²}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²)) :
    ∃ δ₀ K C : ℝ, 0 < δ₀ ∧ 1 ≤ K ∧ 0 < C ∧
      ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ → ∀ (u : W1p0 volume ω 2),
        ∫ y in boundaryStrip ω δ, (W1p.value (u : W1p volume ω 2) y) ^ 2 ≤
          C * δ ^ 2 * ∫ y in boundaryStrip ω (K * δ),
            ‖W1p.gradient (u : W1p volume ω 2) y‖ ^ 2 := by
  by_cases hne : (ω : Set ℝ²).Nonempty
  · rw [isBoundedLipschitzDomain_iff] at hω
    rcases hω with ⟨hbdd, r₀, M, hLip⟩
    rw [hasLipschitzBoundary_iff] at hLip
    rcases hLip with ⟨_, hr₀, hM, _, hcharts⟩
    have hfr_ne : (frontier (ω : Set ℝ²)).Nonempty :=
      frontier_nonempty_of_isBounded_nonempty hbdd hne
    have hfr_cpt : IsCompact (frontier (ω : Set ℝ²)) :=
      hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    choose C_ch hC_cent hC_zero hC_lip hC_match using
      fun z : frontier (ω : Set ℝ²) ↦ hcharts z.1 z.2
    have hU_open : ∀ z : frontier (ω : Set ℝ²), IsOpen (chartBand (C_ch z) r₀) := fun z ↦
      isOpen_affineImage_strip (chartAffine (C_ch z)) ⟨Ioo (-r₀) r₀, isOpen_Ioo⟩
        ((lipschitzWith_chartProfile hM.le (hC_lip z)).continuous.sub continuous_const)
        ((lipschitzWith_chartProfile hM.le (hC_lip z)).continuous.add continuous_const)
    have hcov_fr : frontier (ω : Set ℝ²) ⊆ ⋃ z : frontier (ω : Set ℝ²), chartBand (C_ch z) r₀ :=
      fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, by
        simpa only [hC_cent ⟨z, hz⟩] using center_mem_chartBand hr₀ (hC_zero ⟨z, hz⟩)⟩
    obtain ⟨t, ht_cov⟩ := hfr_cpt.elim_finite_subcover
      (fun z : frontier (ω : Set ℝ²) ↦ chartBand (C_ch z) r₀) hU_open hcov_fr
    have ht_cov' : frontier (ω : Set ℝ²) ⊆ ⋃ j : t, chartBand (C_ch j.1) r₀ := by
      intro z hz
      rcases mem_iUnion₂.mp (ht_cov hz) with ⟨j, hjt, hjz⟩
      exact mem_iUnion.mpr ⟨⟨j, hjt⟩, hjz⟩
    obtain ⟨lam, hlam_pos, hleb⟩ := lebesgue_number_lemma_of_metric hfr_cpt
      (fun j : t ↦ hU_open j.1) ht_cov'
    have ht_ne : t.Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hfr_ne
      obtain ⟨⟨j, hjt⟩, _⟩ := hleb z₀ hz₀
      exact ⟨j, hjt⟩
    let K : ℝ := 2 * max M 1
    have hK_ge_one : 1 ≤ K := by
      have h1 : (1 : ℝ) ≤ max M 1 := le_max_right M 1
      linarith
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge_one
    let δ₀ : ℝ := min (lam / 2) (r₀ / K)
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hlam_pos) (div_pos hr₀ hK_pos)
    let C : ℝ := (t.card : ℝ) * K ^ 2
    have hC_pos : 0 < C := by
      have hcard : (0 : ℝ) < t.card := Nat.cast_pos.mpr ht_ne.card_pos
      positivity
    refine ⟨δ₀, K, C, hδ₀_pos, hK_ge_one, hC_pos, fun δ hδ hδ₀ u ↦ ?_⟩
    have hKδ_pos : 0 < K * δ := mul_pos hK_pos hδ
    have hKδ_le : K * δ ≤ r₀ := by
      calc K * δ ≤ K * δ₀ := mul_le_mul_of_nonneg_left hδ₀ hK_pos.le
        _ ≤ K * (r₀ / K) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le
        _ = r₀ := mul_div_cancel₀ r₀ hK_pos.ne'
    have hcover : boundaryStrip ω δ ⊆ ⋃ j ∈ t, localCurvedStrip (C_ch j) r₀ (K * δ) :=
      boundaryStrip_subset_biUnion_localCurvedStrip hr₀ hM hlam_pos hfr_ne hfr_cpt
        hC_zero hC_lip hC_match hleb
        (hδ₀.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hlam_pos)))
    have hlocal : ∀ j ∈ t,
        ∫ y in localCurvedStrip (C_ch j) r₀ (K * δ),
            (W1p.value (u : W1p volume ω 2) y) ^ 2 ≤
          (K * δ) ^ 2 * ∫ y in localCurvedStrip (C_ch j) r₀ (K * δ),
            ‖W1p.gradient (u : W1p volume ω 2) y‖ ^ 2 := fun j _ ↦
      localCurvedStrip_poincare u (chartAffine (C_ch j)) ⟨Ioo (-r₀) r₀, isOpen_Ioo⟩
        (lipschitzWith_chartProfile hM.le (hC_lip j)) hr₀ hr₀ hKδ_pos hKδ_le
        (omega_inter_chartBand_eq hM (hC_zero j) (hC_lip j) (hC_match j))
    let fval : ℝ² → ℝ := fun y ↦ (W1p.value (u : W1p volume ω 2) y) ^ 2
    let fgrad : ℝ² → ℝ := fun y ↦ ‖W1p.gradient (u : W1p volume ω 2) y‖ ^ 2
    have hS_sub : ∀ j ∈ t, localCurvedStrip (C_ch j) r₀ (K * δ) ⊆ boundaryStrip ω (K * δ) :=
      fun j _ ↦ localCurvedStrip_subset_boundaryStrip hr₀ hM (hC_zero j) (hC_lip j)
        (hC_match j) hKδ_le
    have hS_open : ∀ j ∈ t, IsOpen (localCurvedStrip (C_ch j) r₀ (K * δ)) := fun j _ ↦
      isOpen_affineImage_strip (chartAffine (C_ch j)) ⟨Ioo (-r₀) r₀, isOpen_Ioo⟩
        (lipschitzWith_chartProfile hM.le (hC_lip j)).continuous
        ((lipschitzWith_chartProfile hM.le (hC_lip j)).continuous.add continuous_const)
    have hfval_ω : IntegrableOn fval (ω : Set ℝ²) volume :=
      (Lp.memLp (W1p.value (u : W1p volume ω 2))).integrable_sq
    have hfval_S : ∀ j ∈ t, IntegrableOn fval (localCurvedStrip (C_ch j) r₀ (K * δ)) volume :=
      fun j hj ↦ IntegrableOn.mono_set hfval_ω
        ((hS_sub j hj).trans (boundaryStrip_subset ω (K * δ)))
    have hfval_union : IntegrableOn fval
        (⋃ j ∈ t, localCurvedStrip (C_ch j) r₀ (K * δ)) volume :=
      integrableOn_finset_iUnion.2 hfval_S
    have hfgrad_strip : IntegrableOn fgrad (boundaryStrip ω (K * δ)) volume :=
      IntegrableOn.mono_set ((Lp.memLp (W1p.gradient (u : W1p volume ω 2))).norm.integrable_sq)
        (boundaryStrip_subset ω (K * δ))
    have h1 : ∫ y in boundaryStrip ω δ, fval y ≤
        ∫ y in ⋃ j ∈ t, localCurvedStrip (C_ch j) r₀ (K * δ), fval y :=
      setIntegral_mono_set hfval_union (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall hcover)
    have h2 : ∫ y in ⋃ j ∈ t, localCurvedStrip (C_ch j) r₀ (K * δ), fval y ≤
        ∑ j ∈ t, ∫ y in localCurvedStrip (C_ch j) r₀ (K * δ), fval y :=
      setIntegral_biUnion_finset_le (fun _ ↦ sq_nonneg _) t
        (fun j hj ↦ (hS_open j hj).measurableSet) hfval_S
    have h3 : ∑ j ∈ t, ∫ y in localCurvedStrip (C_ch j) r₀ (K * δ), fval y ≤
        ∑ j ∈ t, (K * δ) ^ 2 * ∫ y in localCurvedStrip (C_ch j) r₀ (K * δ), fgrad y :=
      Finset.sum_le_sum hlocal
    have h4 : ∑ j ∈ t, (K * δ) ^ 2 * ∫ y in localCurvedStrip (C_ch j) r₀ (K * δ), fgrad y ≤
        ∑ _j ∈ t, (K * δ) ^ 2 * ∫ y in boundaryStrip ω (K * δ), fgrad y := by
      refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact setIntegral_mono_set hfgrad_strip (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (hS_sub j hj))
    have h5 : ∑ _j ∈ t, (K * δ) ^ 2 * ∫ y in boundaryStrip ω (K * δ), fgrad y =
        C * δ ^ 2 * ∫ y in boundaryStrip ω (K * δ), fgrad y := by
      rw [Finset.sum_const, nsmul_eq_mul]
      dsimp only [C]
      ring
    exact h1.trans (h2.trans (h3.trans (h4.trans_eq h5)))
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨1, 1, 1, zero_lt_one, le_rfl, zero_lt_one, fun δ _ _ u ↦ ?_⟩
    have hstrip : boundaryStrip ω δ = ∅ :=
      eq_empty_of_subset_empty ((boundaryStrip_subset ω δ).trans_eq hne)
    rw [hstrip, setIntegral_empty]
    have hnn : 0 ≤ ∫ y in boundaryStrip ω (1 * δ), ‖W1p.gradient (u : W1p volume ω 2) y‖ ^ 2 :=
      setIntegral_nonneg (measurableSet_boundaryStrip ω _) fun _ _ ↦ sq_nonneg _
    positivity

end BoundaryLayerPoincare

end Papers.arxiv_2609_09570
