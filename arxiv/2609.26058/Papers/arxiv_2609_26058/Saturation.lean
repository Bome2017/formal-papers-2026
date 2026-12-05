module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26058.Defs
public import Papers.arxiv_2609_26058.PolygonCriterion
public import PaperLib.Geometry.Polygon.Convex.Basic

import Papers.arxiv_2609_26058.PerronDeflation
import PaperLib.LinearAlgebra.Matrix.Substochastic
import PaperLib.Geometry.Convex.Polar
import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Boundary Saturation, Branching Monotonicity, and Normalized Minimizers

This module formalizes boundary saturation, vertex branching, and minimal normalized invariant
polygons from Section 2 of *A proof of the Karpelevič theorem via invariant polygons*
(`arXiv:2609.26058`):

* **Saturation and boundary contact (`thm:saturation`)**: `extremalPolygonSpec_conj`,
  `face_boundary_convexComb`, and `saturation_of_extremalPolygonSpec`.
* **Counting vertex images (`thm:branching`)**: `vertexFixedCount`, `vertexBranchCount`, and
  `branching_theorem`.
* **Normalized minimizers**: `IsNormalizedInvariantPolygon`, `IsMinBranchAreaPolygon`,
  `exists_isMinBranchAreaPolygon`, and `eq_of_subcut_isMinBranchAreaPolygon`.

All declarations live under `namespace Papers.arxiv_2609_26058` and hold under standard Lean
axioms.
-/

@[expose] public section

open scoped ComplexConjugate Pointwise RealInnerProductSpace
open Matrix Module

namespace Papers.arxiv_2609_26058

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Conjugation Symmetry, Face Rule, and Saturation -/

private lemma isPolytope_extremePoints_finite' {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} (hpoly : Convex.IsPolytope P) : (P.extremePoints ℝ).Finite := by
  obtain ⟨S, hS⟩ := Convex.isPolytope_iff.mp hpoly
  exact S.finite_toSet.subset (hS ▸ extremePoints_convexHull_subset)

private lemma isPolytope_eq_convexHull_extremePoints' {P : Set ℂ} (hpoly : Convex.IsPolytope P) :
    P = convexHull ℝ (P.extremePoints ℝ) := by
  have hcl := closure_convexHull_extremePoints hpoly.isCompact hpoly.convex
  rwa [((isPolytope_extremePoints_finite' hpoly).isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq,
    eq_comm] at hcl

private lemma nontrivial_of_nonempty_interior {P : Set ℂ} (hint : (interior P).Nonempty) :
    P.Nontrivial := by
  obtain ⟨c, hc⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hc)
  refine ⟨c, interior_subset hc, c + ((r / 2 : ℝ) : ℂ), interior_subset (hball (by
    simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]; linarith)), fun h ↦ ?_⟩
  have hr0 := congrArg Complex.re (show ((r / 2 : ℝ) : ℂ) = 0 by linear_combination -h)
  simp at hr0; linarith

private lemma exists_convexHull_weights {n : ℕ} (v : Fin n → ℂ) {z : ℂ}
    (hz : z ∈ convexHull ℝ (Set.range v)) :
    ∃ a : Fin n → ℝ, (∀ j, 0 ≤ a j) ∧ (∑ j, a j = 1) ∧
      ∑ j : Fin n, (a j : ℂ) * v j = z := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hz
  obtain ⟨t, c, hc_nn, hc_sum, hcomb⟩ := hz
  refine ⟨fun j ↦ if j ∈ t then c j else 0,
    fun j ↦ by dsimp only; split_ifs with hj; exacts [hc_nn j hj, le_rfl], by simp [hc_sum], ?_⟩
  rw [← hcomb, Finset.affineCombination_eq_linear_combination _ _ _ hc_sum]
  calc ∑ j : Fin n, ((if j ∈ t then c j else 0 : ℝ) : ℂ) * v j
      = ∑ j : Fin n, (if j ∈ t then (c j : ℂ) * v j else 0) :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    _ = ∑ j ∈ t, (c j : ℂ) * v j := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ j ∈ t, c j • v j := Finset.sum_congr rfl fun j _ ↦ (Complex.real_smul).symm

private lemma smul_convexHull_subset_of_row_comb {S : Set ℂ} {μ : ℂ}
    (hstep : ∀ x ∈ S, μ * x ∈ convexHull ℝ S) :
    (μ • convexHull ℝ S) ⊆ convexHull ℝ S := by
  let T : ℂ →ₗ[ℝ] ℂ := Algebra.lmul ℝ ℂ μ
  have himg : μ • convexHull ℝ S = T '' convexHull ℝ S := by
    ext z; simp [Set.mem_smul_set, T]
  rw [himg, T.image_convexHull]
  exact convexHull_min (fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ hstep x hx) (convex_convexHull ℝ S)

private lemma extremePoints_image_linearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (P : Set E) :
    (e '' P).extremePoints ℝ = e '' P.extremePoints ℝ := by
  ext y; constructor
  · intro hy; obtain ⟨x, hxP, rfl⟩ := extremePoints_subset hy
    rw [mem_extremePoints_iff_left] at hy
    refine ⟨x, ⟨hxP, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hx⟩ ↦ e.injective (hy.2 (e x₁)
      ⟨x₁, hx₁, rfl⟩ (e x₂) ⟨x₂, hx₂, rfl⟩ ⟨a, b, ha, hb, hab, by
        rw [← hx, map_add, map_smul, map_smul]⟩)⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_extremePoints_iff_left] at hx ⊢
    refine ⟨Set.mem_image_of_mem e hx.1, fun y₁ ⟨x₁, hx₁, hy₁⟩ y₂ ⟨x₂, hx₂, hy₂⟩
      ⟨a, b, ha, hb, hab, hy⟩ ↦ ?_⟩
    subst hy₁ hy₂
    exact congrArg e (hx.2 x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, e.injective (by
      rw [map_add, map_smul, map_smul, hy])⟩)

private lemma finRotate_ne_self {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : finRotate N i ≠ i := by
  obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  subst hm; intro h; have hval := congrArg Fin.val h; rw [coe_finRotate] at hval
  split_ifs at hval with h1
  · subst h1; simp at hval; omega
  · omega

/-- Complex conjugation preserves `ExtremalPolygonSpec`. -/
theorem extremalPolygonSpec_conj {N : ℕ} {ζ : ℂ} (h : ExtremalPolygonSpec N ζ) :
    ExtremalPolygonSpec N (conj ζ) := by
  rcases h with ⟨him, hnorm0, hnorm1, ⟨P, hP_poly, hP_int, hP_inv, hP_card⟩, hmin, hmax⟩
  let e : ℂ ≃ₗ[ℝ] ℂ := Complex.conjCLE.toLinearEquiv
  have he_apply : ∀ z : ℂ, e z = conj z := fun z ↦ Complex.conjCLE_apply z
  have hconj_image : ∀ (μ : ℂ) (Q : Set ℂ),
      ((conj μ) • (e '' Q)) ⊆ (e '' Q) ↔ (μ • Q) ⊆ Q := fun μ Q ↦ ⟨by
    rintro hsub _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hw_eq⟩ := hsub ⟨e z, ⟨z, hz, rfl⟩, rfl⟩
    have heq : w = μ * z := by
      have := congrArg conj ((he_apply w).symm.trans hw_eq)
      simpa [smul_eq_mul, he_apply, map_mul] using this
    change μ * z ∈ Q; exact heq ▸ hw, by
    rintro hsub _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨μ * z, hsub ⟨z, hz, rfl⟩, by simp [smul_eq_mul, he_apply, map_mul]⟩⟩
  have he_ext : ∀ Q : Set ℂ, ((e '' Q).extremePoints ℝ).ncard = (Q.extremePoints ℝ).ncard :=
    fun Q ↦ by rw [extremePoints_image_linearEquiv, Set.ncard_image_of_injective _ e.injective]
  have he_int : ∀ Q : Set ℂ, (interior (e '' Q)).Nonempty ↔ (interior Q).Nonempty := fun Q ↦ by
    rw [show interior (e '' Q) = Complex.conjCLE.toHomeomorph '' interior Q from
      (Complex.conjCLE.toHomeomorph.image_interior Q).symm]
    exact Set.image_nonempty
  have he_nt : ∀ Q : Set ℂ, (e '' Q).Nontrivial ↔ Q.Nontrivial := fun Q ↦
    ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hab⟩ ↦ ⟨x, hx, y, hy, fun h ↦ hab (congrArg e h)⟩,
      fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩,
        fun h ↦ hxy (e.injective h)⟩⟩
  have hconj_conj : ∀ Q : Set ℂ, e '' (e '' Q) = Q := fun Q ↦ by
    ext z; simp only [Set.mem_image, he_apply]
    exact ⟨fun ⟨_, ⟨x, hx, hxw⟩, hwz⟩ ↦ (by rw [← hwz, ← hxw, Complex.conj_conj] : x = z) ▸ hx,
      fun hz ↦ ⟨conj z, ⟨z, hz, rfl⟩, Complex.conj_conj z⟩⟩
  refine ⟨by simpa using him, by simpa using hnorm0, by simpa using hnorm1,
    ⟨e '' P, hP_poly.image_linearMap e.toLinearMap, (he_int P).mpr hP_int,
      (hconj_image ζ P).mpr hP_inv, (he_ext P).trans hP_card⟩, ?_, ?_⟩
  · intro Q hQ_poly hQ_int hQ_inv
    rw [← hconj_conj Q] at hQ_inv; rw [← he_ext Q]
    exact hmin (e '' Q) (hQ_poly.image_linearMap e.toLinearMap) ((he_int Q).mpr hQ_int)
      ((hconj_image ζ (e '' Q)).mp hQ_inv)
  · intro t ht Q hQ_nt hQ_poly hQ_inv
    have hQ_inv' : ((conj ((t : ℂ) * ζ)) • Q) ⊆ Q := by
      simpa [map_mul, Complex.conj_ofReal] using hQ_inv
    rw [← hconj_conj Q] at hQ_inv'; rw [← he_ext Q]
    exact hmax t ht (e '' Q) ((he_nt Q).mpr hQ_nt) (hQ_poly.image_linearMap e.toLinearMap)
      ((hconj_image ((t : ℂ) * ζ) (e '' Q)).mp hQ_inv')

/-- **Face rule**: a convex combination of vertices of a strictly positively convex polygon
in `ℂ` that lies on `frontier (poly.hull ℝ)` uses only the two endpoints of a single edge, and
hence belongs to that edge. -/
theorem face_boundary_convexComb {N : ℕ} {o : Orientation ℝ ℂ (Fin 2)}
    {poly : Polygon ℂ N} (h : poly.IsStrictlyPosConvex o)
    {w : Fin N → ℝ} (hw_nn : ∀ k, 0 ≤ w k) (hw_sum : ∑ k, w k = 1)
    (hfront : (∑ k, w k • poly k) ∈ frontier (poly.hull ℝ)) :
    ∃ i : Fin N, (∑ k, w k • poly k) ∈ poly.edgeSet ℝ i ∧
      ∀ k, 0 < w k → k = i ∨ k = finRotate N i := by
  have hn3 : 3 ≤ N := h.three_le
  obtain ⟨i, hi⟩ := mem_edge_of_convexComb_frontier h hw_nn hw_sum hfront
  refine ⟨i, ?_, hi⟩
  have hne : i ≠ finRotate N i := (finRotate_ne_self (by omega : 2 ≤ N) i).symm
  have hsub : ∀ k : Fin N, k ∉ ({i, finRotate N i} : Finset (Fin N)) → w k = 0 := fun k hk ↦ by
    have hk' : k ≠ i ∧ k ≠ finRotate N i := by simpa using hk
    by_contra hk0
    rcases hi k (lt_of_le_of_ne (hw_nn k) (Ne.symm hk0)) with rfl | rfl <;> simp at hk'
  have hsum2 : w i + w (finRotate N i) = 1 := by
    rw [← Finset.sum_pair hne, Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ hsub k hk,
      hw_sum]
  have hvec2 : ∑ k : Fin N, w k • poly k =
      w i • poly i + w (finRotate N i) • poly (finRotate N i) := by
    rw [← Finset.sum_pair (f := fun k ↦ w k • poly k) hne]
    exact (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by rw [hsub k hk, zero_smul]).symm
  rw [Polygon.edgeSet, affineSegment_eq_segment, hvec2]
  exact ⟨w i, w (finRotate N i), hw_nn i, hw_nn (finRotate N i), hsum2, rfl⟩

private lemma not_extremePoints_of_mem_interior' {P : Set ℂ} {c : ℂ}
    (hc : c ∈ interior P) : c ∉ P.extremePoints ℝ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hc)
  intro hce
  have hlt : ‖((r / 2 : ℝ) : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  have hx1 : c + ((r / 2 : ℝ) : ℂ) ∈ P := interior_subset (hball (by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hlt))
  have hx2 : c - ((r / 2 : ℝ) : ℂ) ∈ P := interior_subset (hball (by
    simpa only [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hlt))
  have hseg : c ∈ openSegment ℝ (c + ((r / 2 : ℝ) : ℂ)) (c - ((r / 2 : ℝ) : ℂ)) :=
    ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, by
      simp only [Complex.real_smul]; push_cast; ring⟩
  have hx1_eq := (mem_extremePoints_iff_left.mp hce).2 _ hx1 _ hx2 hseg
  have hr0 := congrArg Complex.re (show ((r / 2 : ℝ) : ℂ) = 0 by linear_combination hx1_eq)
  simp at hr0; linarith

private lemma saturation_vertex_part {N : ℕ} {ζ : ℂ} (hext : ExtremalPolygonSpec N ζ)
    {P : Set ℂ} (hpoly : Convex.IsPolytope P) (hint : (interior P).Nonempty)
    (hinv : (ζ • P) ⊆ P) (hcard : (P.extremePoints ℝ).ncard ≤ N) :
    (P.extremePoints ℝ).ncard = N ∧
    (∀ v ∈ P.extremePoints ℝ, ζ * v ∈ frontier P) := by
  classical
  have hn3 : 3 ≤ N := extremalPolygonSpec_three_le hext
  have : NeZero N := ⟨by omega⟩
  have hcard_eq : (P.extremePoints ℝ).ncard = N :=
    le_antisymm hcard (hext.2.2.2.2.1 P hpoly hint hinv)
  refine ⟨hcard_eq, ?_⟩
  obtain ⟨poly, hsp, hhull, _, _⟩ :=
    exists_isStrictlyPosConvex_polygon_of_isPolytope hpoly hint hcard_eq.symm
  have h0_int : (0 : ℂ) ∈ interior P :=
    zero_mem_interior_of_nonreal_polytope hext.1 hext.2.1 hext.2.2.1.le
      (nontrivial_of_nonempty_interior hint) hpoly hinv
  have hvset_eq : P.extremePoints ℝ = poly.vertexSet := hhull ▸ hsp.extremePoints_hull
  have hpoly_ne0 : ∀ i : Fin N, poly i ≠ 0 := fun i h0 ↦
    not_extremePoints_of_mem_interior' h0_int (h0 ▸ hvset_eq ▸ poly.apply_mem_vertexSet i)
  intro v₀ hv₀; by_contra hnot_front
  have hζv₀_mem : ζ * v₀ ∈ P := hinv ⟨v₀, extremePoints_subset hv₀, rfl⟩
  have hζv₀_int : ζ * v₀ ∈ interior P := by
    rw [frontier, hpoly.isCompact.isClosed.closure_eq] at hnot_front
    by_contra hnot_int; exact hnot_front ⟨hζv₀_mem, hnot_int⟩
  have hv₀_range : v₀ ∈ Set.range poly := by rwa [← Polygon.vertexSet_def, ← hvset_eq]
  obtain ⟨i₀, hi₀_eq⟩ := hv₀_range
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
    (isOpen_interior.mem_nhds (hi₀_eq ▸ hζv₀_int))
  let s : ℂ := ∑ j : Fin N, poly j
  let M_norm : ℝ := ‖(N : ℂ) * (ζ * poly i₀) - s‖ + 1
  let ε : ℝ := min (1 / (4 * (N : ℝ))) (δ / (4 * M_norm))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hε_pos : 0 < ε := by positivity
  have hNε_le : (N : ℝ) * ε ≤ 1 / 4 := by
    calc (N : ℝ) * ε ≤ (N : ℝ) * (1 / (4 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hN_pos.le
      _ = 1 / 4 := by field_simp [hN_pos.ne']
  have h1_Nε_pos : 0 < 1 - (N : ℝ) * ε := by linarith
  let w : ℂ := (ζ * poly i₀ - (ε : ℂ) * s) / ((1 - (N : ℝ) * ε : ℝ) : ℂ)
  have hw_dist : dist w (ζ * poly i₀) < δ := by
    have hdenC : (1 - (N : ℂ) * (ε : ℂ)) ≠ 0 := by exact_mod_cast h1_Nε_pos.ne'
    have hdiff : w - ζ * poly i₀ =
        ((ε / (1 - (N : ℝ) * ε) : ℝ) : ℂ) * ((N : ℂ) * (ζ * poly i₀) - s) := by
      dsimp [w]; push_cast
      rw [div_sub' hdenC, div_mul_eq_mul_div, div_eq_div_iff hdenC hdenC]; ring
    rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hε_pos.le h1_Nε_pos.le)]
    have hdiv_le : ε / (1 - (N : ℝ) * ε) ≤ (4 / 3) * ε := by
      rw [div_le_iff₀ h1_Nε_pos]; nlinarith [hNε_le, hε_pos]
    calc (ε / (1 - (N : ℝ) * ε)) * ‖(N : ℂ) * (ζ * poly i₀) - s‖
        ≤ ((4 / 3) * ε) * M_norm :=
          mul_le_mul hdiv_le (by dsimp [M_norm]; linarith) (norm_nonneg _) (by positivity)
      _ ≤ ((4 / 3) * (δ / (4 * M_norm))) * M_norm := by gcongr; exact min_le_right _ _
      _ = δ / 3 := by field_simp [show M_norm ≠ 0 by positivity]
      _ < δ := by linarith
  have hhull_range : P = convexHull ℝ (Set.range poly) := by
    rw [← hhull, Polygon.hull_def, Polygon.vertexSet_def]
  have hrep_other : ∀ i : Fin N, ∃ a : Fin N → ℝ, (∀ j, 0 ≤ a j) ∧ (∑ j, a j = 1) ∧
      ∑ j : Fin N, (a j : ℂ) * poly j = ζ * poly i := fun i ↦ exists_convexHull_weights poly
    (hhull_range ▸ hinv ⟨poly i, hhull ▸ poly.apply_mem_hull ℝ i, rfl⟩)
  obtain ⟨c', hc'_nn, hc'_sum, hw_eq⟩ :=
    exists_convexHull_weights poly (hhull_range ▸ interior_subset (hball hw_dist))
  let a₀ : Fin N → ℝ := fun j ↦ (1 - (N : ℝ) * ε) * c' j + ε
  have ha₀_pos : ∀ j, 0 < a₀ j := fun j ↦
    add_pos_of_nonneg_of_pos (mul_nonneg h1_Nε_pos.le (hc'_nn j)) hε_pos
  have ha₀_sum : ∑ j : Fin N, a₀ j = 1 := by
    simp only [a₀, Finset.sum_add_distrib, ← Finset.mul_sum, hc'_sum, mul_one,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have ha₀_eq : ∑ j : Fin N, (a₀ j : ℂ) * poly j = ζ * poly i₀ := by
    calc ∑ j : Fin N, (a₀ j : ℂ) * poly j
        = ((1 - (N : ℝ) * ε : ℝ) : ℂ) * ∑ j : Fin N, (c' j : ℂ) * poly j +
            (ε : ℂ) * ∑ j : Fin N, poly j := by
          simp only [a₀, Complex.ofReal_add, Complex.ofReal_mul, add_mul,
            Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      _ = ((1 - (N : ℝ) * ε : ℝ) : ℂ) * w + (ε : ℂ) * s := by rw [hw_eq]
      _ = ζ * poly i₀ := by
          rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h1_Nε_pos.ne'), sub_add_cancel]
  choose a_other ha_other_nn ha_other_sum ha_other_eq using hrep_other
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ if i = i₀ then a₀ j else a_other i j
  have hA_stoch : A ∈ Matrix.rowStochastic ℝ (Fin N) :=
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ by
      dsimp [A]; split_ifs; exacts [(ha₀_pos j).le, ha_other_nn i j],
      fun i ↦ by dsimp [A]; split_ifs; exacts [ha₀_sum, ha_other_sum i]⟩
  have hAv : (A.map Complex.ofReal) *ᵥ poly.vertices = ζ • poly.vertices := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, A]
    split_ifs with hi
    · subst hi; exact ha₀_eq
    · exact ha_other_eq i
  have hA_irr : A.IsIrreducible := by
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr (by omega)
    rw [Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph
      (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hA_stoch)]
    by_contra hnot_sc
    rw [Digraph.isStronglyConnected_iff_forall_reflTransGen] at hnot_sc
    push Not at hnot_sc
    obtain ⟨c, d, hd_not⟩ := hnot_sc
    let I : Set (Fin N) := {k : Fin N | Relation.ReflTransGen A.supportDigraph.Adj c k}
    let F_I : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ i ∈ I)
    let S_I : Finset ℂ := F_I.image poly; let P_I : Set ℂ := convexHull ℝ (S_I : Set ℂ)
    have hP_I_poly : Convex.IsPolytope P_I := Convex.isPolytope_convexHull_finset S_I
    have hP_I_inv : (ζ • P_I) ⊆ P_I := by
      refine smul_convexHull_subset_of_row_comb fun w hw ↦ ?_
      obtain ⟨i, hi_filt, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      have hiI : i ∈ I := (Finset.mem_filter.mp hi_filt).2
      have hrow := congrFun hAv i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hrow
      have hA_zero : ∀ j, j ∉ F_I → A i j = 0 := fun j hj ↦
        le_antisymm (not_lt.mp fun hp ↦ hj (Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, Relation.ReflTransGen.tail hiI ((Matrix.supportDigraph_adj A i j).mpr
            hp)⟩)) (Matrix.nonneg_of_mem_rowStochastic hA_stoch)
      rw [show ζ * poly i = ∑ j : Fin N, A i j • poly j from hrow.symm,
        ← Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by rw [hA_zero j hj, zero_smul]]
      exact (convex_convexHull ℝ (S_I : Set ℂ)).sum_mem
        (fun j _ ↦ Matrix.nonneg_of_mem_rowStochastic hA_stoch)
        ((Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hA_zero j hj).trans
          (Matrix.sum_row_of_mem_rowStochastic hA_stoch i))
        fun j hj ↦ subset_convexHull ℝ (S_I : Set ℂ)
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem poly hj))
    have hP_I_nt : P_I.Nontrivial := by
      have hpc : poly c ∈ P_I := subset_convexHull ℝ (S_I : Set ℂ)
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem poly
          (Finset.mem_filter.mpr ⟨Finset.mem_univ c, Relation.ReflTransGen.refl⟩)))
      refine ⟨poly c, hpc, ζ * poly c, hP_I_inv ⟨poly c, hpc, rfl⟩, fun heq ↦ ?_⟩
      have hζ1 : ζ = 1 := mul_right_cancel₀ (hpoly_ne0 c) (by simpa using heq.symm)
      exact hext.1 (by simp [hζ1])
    have hP_I_int : (interior P_I).Nonempty := ⟨0,
      zero_mem_interior_of_nonreal_polytope hext.1 hext.2.1 hext.2.2.1.le
        hP_I_nt hP_I_poly hP_I_inv⟩
    have h1 := Set.ncard_le_ncard
      (extremePoints_convexHull_subset (𝕜 := ℝ) (A := (S_I : Set ℂ))) S_I.finite_toSet
    change (P_I.extremePoints ℝ).ncard ≤ (S_I : Set ℂ).ncard at h1
    rw [Set.ncard_coe_finset] at h1
    have h3 : F_I.card < (Finset.univ : Finset (Fin N)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
        fun heq ↦ hd_not (Finset.mem_filter.mp (heq ▸ Finset.mem_univ d)).2⟩)
    have hmin := hext.2.2.2.2.1 P_I hP_I_poly hP_I_int hP_I_inv
    have h2 : S_I.card ≤ F_I.card := Finset.card_image_le
    simp only [Finset.card_fin] at h3; omega
  obtain ⟨π, ⟨hπ_pos, hπ_sum, hπA⟩, -⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hA_stoch hA_irr
  obtain ⟨u, hu_nn, hB_irr, hr0, hr1⟩ :=
    exists_pos_vec_perron_deflation hA_stoch hA_irr hπ_pos hπ_sum hπA
      ⟨i₀, fun j ↦ by simp [A, ha₀_pos j]⟩
  obtain ⟨-, -, h, -, -, hC_stoch, -, -, -, -, -, hmult_CA, -⟩ :=
    perron_deflation hA_stoch hA_irr hπ_pos hπ_sum hπA hu_nn hB_irr hr0 hr1
  let r : ℝ := 1 - π ⬝ᵥ u
  let D := Matrix.diagonal h; let C := r⁻¹ • (D⁻¹ * (A - Matrix.vecMulVec u π) * D)
  have hζ_eig : (A.map Complex.ofReal).charpoly.IsRoot ζ := by
    rw [← Matrix.charpoly_toLin' (A.map Complex.ofReal),
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, fun h0 ↦ hpoly_ne0 0 (congrFun h0 0)⟩
    rw [Module.End.mem_eigenspace_iff]; simpa [Matrix.toLin'_apply] using hAv
  have hC_root : (C.map Complex.ofReal).charpoly.IsRoot (ζ / (r : ℂ)) := by
    rw [← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero,
      hmult_CA ζ (fun h1 ↦ hext.1 (by simp [h1])) (fun hr ↦ hext.1 (by simp [hr])),
      Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero]
    exact hζ_eig
  obtain ⟨Q, hQ_nt, hQ_poly, hQ_inv, hQ_card⟩ :=
    (mem_karpelevicSet_iff_exists_polytope (by omega : 2 ≤ N)).mp
      (mem_karpelevicSet_iff_isRoot_charpoly.mpr ⟨C, hC_stoch, hC_root⟩)
  have hQ_inv' : (((r⁻¹ : ℝ) : ℂ) * ζ) • Q ⊆ Q := by
    rwa [show ((r⁻¹ : ℝ) : ℂ) * ζ = ζ / (r : ℂ) from by rw [Complex.ofReal_inv, div_eq_inv_mul]]
  have hlt := hext.2.2.2.2.2 r⁻¹ ((one_lt_inv₀ hr0).mpr hr1) Q hQ_nt hQ_poly hQ_inv'
  omega

private lemma inner_conj_mul_eq (ζ x y : ℂ) :
    inner ℝ x (conj ζ * y) = inner ℝ (ζ * x) y := by
  simp only [Complex.inner, map_mul]; congr 1; ring

private lemma saturation_side_contact_of_isStrictlyPosConvex {N : ℕ} {ζ : ℂ}
    (hext : ExtremalPolygonSpec N ζ) {P : Set ℂ} (hpoly : Convex.IsPolytope P)
    (hint : (interior P).Nonempty) (hinv : (ζ • P) ⊆ P)
    {poly : Polygon ℂ N} (hsp : poly.IsStrictlyPosConvex Complex.orientation)
    (hhull : poly.hull ℝ = P) (i : Fin N) : ((poly.edgeSet ℝ i) ∩ (ζ • P)).Nonempty := by
  classical
  have hn3 : 3 ≤ N := hsp.three_le
  have h0_int : (0 : ℂ) ∈ interior P :=
    zero_mem_interior_of_nonreal_polytope hext.1 hext.2.1 hext.2.2.1.le
      (nontrivial_of_nonempty_interior hint) hpoly hinv
  let n : Fin N → ℂ := fun k ↦ -(Complex.I * poly.edgeVec k)
  let c : Fin N → ℝ := fun k ↦ inner ℝ (n k) (poly k)
  have harea_eq : ∀ (k : Fin N) (x : ℂ),
      Complex.orientation.areaForm (poly.edgeVec k) (x -ᵥ poly k) =
        c k - inner ℝ (n k) x := fun k x ↦ by
    have h1 : Complex.orientation.areaForm (poly.edgeVec k) (x -ᵥ poly k) =
        inner ℝ (Complex.I * poly.edgeVec k) (x - poly k) := by
      have hrot := Complex.orientation.inner_rightAngleRotation_left (poly.edgeVec k) (x - poly k)
      rw [Complex.rightAngleRotation] at hrot; exact hrot.symm
    rw [h1, show Complex.I * poly.edgeVec k = -n k from (neg_neg _).symm,
      inner_neg_left, inner_sub_right]
    dsimp [c]; ring
  have hc_pos : ∀ k : Fin N, 0 < c k := fun k ↦ by
    have h0_hull : (0 : ℂ) ∈ interior (poly.hull ℝ) := hhull ▸ h0_int
    rw [hsp.interior_hull_eq_iInter_openEdgeHalfPlane, Set.mem_iInter] at h0_hull
    have h0_pos := Polygon.mem_openEdgeHalfPlane_iff.mp (h0_hull k)
    rw [harea_eq k 0, inner_zero_right, sub_zero] at h0_pos; exact h0_pos
  let a : Fin N → ℂ := fun k ↦ (c k)⁻¹ • n k
  have hP_polar_a : P = InnerProductSpace.oneSidedPolar (Set.range a) := by
    rw [← hhull, hsp.hull_eq_iInter_closedEdgeHalfPlane]; ext x
    simp only [Set.mem_iInter, Polygon.mem_closedEdgeHalfPlane_iff,
      InnerProductSpace.mem_oneSidedPolar, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff]
    refine forall_congr' fun k ↦ ?_
    rw [harea_eq k x, sub_nonneg, show a k = (c k)⁻¹ • n k from rfl, real_inner_smul_left,
      inv_mul_le_iff₀ (hc_pos k), mul_one]
  let P_body : ConvexBody ℂ :=
    ⟨P, hpoly.convex, hpoly.isCompact, ⟨0, interior_subset h0_int⟩⟩
  let P_polar : ConvexBody ℂ := P_body.polarBody h0_int
  let Q_conv := convexHull ℝ (Set.range a)
  have hQ_poly : Convex.IsPolytope Q_conv := by
    rw [show Q_conv = convexHull ℝ ((Finset.univ.image a : Finset ℂ) : Set ℂ) from by
      simp [Q_conv, Finset.coe_image]]
    exact Convex.isPolytope_convexHull_finset _
  have h0_conv_a : (0 : ℂ) ∈ Q_conv := by
    by_contra h0Q
    obtain ⟨f, u, hfu_lt, hfu_gt⟩ :=
      geometric_hahn_banach_point_closed hQ_poly.convex hQ_poly.isCompact.isClosed h0Q
    have hu_pos : 0 < u := by simpa using hfu_lt
    let x : ℂ := (InnerProductSpace.toDual ℝ ℂ).symm f
    have hfx_pos : ∀ k : Fin N, 0 < inner ℝ (a k) x := fun k ↦ by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      linarith [hfu_gt (a k) (subset_convexHull ℝ _ ⟨k, rfl⟩)]
    have hx_ne : x ≠ 0 := fun hx0 ↦ by
      have h0 := hfx_pos ⟨0, by omega⟩; rw [hx0, inner_zero_right] at h0; exact lt_irrefl 0 h0
    have hray : ∀ t : ℝ, 0 ≤ t → t • (-x) ∈ P := fun t ht ↦ by
      rw [hP_polar_a, InnerProductSpace.mem_oneSidedPolar]
      rintro _ ⟨k, rfl⟩; rw [real_inner_smul_right, inner_neg_right]; nlinarith [(hfx_pos k).le]
    obtain ⟨R, _, hP_bdd⟩ := hpoly.isBounded.exists_pos_norm_le
    have hnorm := hP_bdd (((R + 1) / ‖x‖) • (-x)) (hray ((R + 1) / ‖x‖) (by positivity))
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_neg,
      div_mul_cancel₀ (R + 1) (norm_ne_zero_iff.mpr hx_ne)] at hnorm; linarith
  have hP_polar_eq : (P_polar : Set ℂ) = Q_conv := by
    rw [ConvexBody.coe_polarBody P_body h0_int, show (P_body : Set ℂ) = P from rfl,
      hP_polar_a, InnerProductSpace.oneSidedPolar_oneSidedPolar]
    have hcl : convexHull ℝ (insert (0 : ℂ) (Set.range a)) = Q_conv :=
      Set.Subset.antisymm (convexHull_min (Set.insert_subset h0_conv_a (subset_convexHull ℝ _))
        (convex_convexHull ℝ _)) (convexHull_mono (Set.subset_insert _ _))
    rw [hcl, hQ_poly.isCompact.isClosed.closure_eq]
  have hPp_inv : (conj ζ • (P_polar : Set ℂ)) ⊆ (P_polar : Set ℂ) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [ConvexBody.coe_polarBody, InnerProductSpace.mem_oneSidedPolar] at hy ⊢
    intro x hx; change inner ℝ x (conj ζ * y) ≤ 1; rw [inner_conj_mul_eq]
    exact hy (ζ * x) (hinv ⟨x, hx, rfl⟩)
  have hrange_le : (Set.range a).ncard ≤ N := by
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by simp)
  have hsub_ext : (P_polar : Set ℂ).extremePoints ℝ ⊆ Set.range a :=
    hP_polar_eq ▸ extremePoints_convexHull_subset
  obtain ⟨hPp_card_eq, hPp_front⟩ := saturation_vertex_part (extremalPolygonSpec_conj hext)
    (hP_polar_eq ▸ hQ_poly) ⟨0, P_body.zero_mem_interior_polarBody h0_int⟩ hPp_inv
    ((Set.ncard_le_ncard hsub_ext (Set.finite_range a)).trans hrange_le)
  have ha_ext : ∀ k : Fin N, a k ∈ (P_polar : Set ℂ).extremePoints ℝ := fun k ↦ by
    rw [Set.eq_of_subset_of_ncard_le hsub_ext (hrange_le.trans hPp_card_eq.symm.le)
      (Set.finite_range a)]
    exact Set.mem_range_self k
  have hfront_ai : conj ζ * a i ∈ frontier (P_polar : Set ℂ) := hPp_front (a i) (ha_ext i)
  have hex_x : ∃ x ∈ P, inner ℝ x (conj ζ * a i) = 1 := by
    by_contra hnot; push Not at hnot
    have hb_mem := hPp_inv ⟨a i, extremePoints_subset (ha_ext i), rfl⟩
    rw [ConvexBody.coe_polarBody, InnerProductSpace.mem_oneSidedPolar] at hb_mem
    obtain ⟨x₀, hx₀P, hx₀_max⟩ := hpoly.isCompact.exists_isMaxOn ⟨0, interior_subset h0_int⟩
      (continuous_id.inner continuous_const :
        Continuous (fun x : ℂ ↦ inner ℝ x (conj ζ * a i))).continuousOn
    set M := inner ℝ x₀ (conj ζ * a i)
    have hM_lt1 : M < 1 := lt_of_le_of_ne (hb_mem x₀ hx₀P) (hnot x₀ hx₀P)
    obtain ⟨R, hR_pos, hP_bdd⟩ := hpoly.isBounded.exists_pos_norm_le
    let δ : ℝ := (1 - M) / (2 * R)
    have hball_sub : Metric.ball (conj ζ * a i) δ ⊆ (P_polar : Set ℂ) := fun y hy ↦ by
      rw [ConvexBody.coe_polarBody, InnerProductSpace.mem_oneSidedPolar]; intro x hx
      have hdist : ‖y - conj ζ * a i‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hrem : inner ℝ x (y - conj ζ * a i) ≤ R * δ := (real_inner_le_norm _ _).trans
        (mul_le_mul (hP_bdd x hx) hdist.le (norm_nonneg _) hR_pos.le)
      calc inner ℝ x y = inner ℝ x (conj ζ * a i) + inner ℝ x (y - conj ζ * a i) := by
            rw [← inner_add_right, add_sub_cancel]
        _ ≤ M + R * δ := add_le_add (hx₀_max hx) hrem
        _ = (M + 1) / 2 := by dsimp [δ]; field_simp [hR_pos.ne']; ring
        _ ≤ 1 := by linarith
    exact hfront_ai.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (Metric.ball_mem_nhds _ (div_pos (sub_pos.mpr hM_lt1) (by positivity))) hball_sub))
  obtain ⟨x, hxP, hx_eq⟩ := hex_x
  refine ⟨ζ * x, ?_, ⟨x, hxP, rfl⟩⟩
  have hζx_hull : ζ * x ∈ convexHull ℝ (Set.range poly) := by
    rw [← Polygon.vertexSet_def, ← Polygon.hull_def, hhull]; exact hinv ⟨x, hxP, rfl⟩
  obtain ⟨w', hw'_nn, hw'_sum, hζx_eq⟩ := exists_convexHull_weights poly hζx_hull
  have hζx_smul : ∑ k : Fin N, w' k • poly k = ζ * x := by simpa [Complex.real_smul] using hζx_eq
  have harea_z : Complex.orientation.areaForm (poly.edgeVec i) ((ζ * x) -ᵥ poly i) = 0 := by
    rw [harea_eq i (ζ * x)]
    have h1 : inner ℝ (a i) (ζ * x) = 1 := by rw [real_inner_comm, ← inner_conj_mul_eq]; exact hx_eq
    have h2 : inner ℝ (n i) (ζ * x) = c i := by
      rwa [show a i = (c i)⁻¹ • n i from rfl, real_inner_smul_left,
        inv_mul_eq_iff_eq_mul₀ (hc_pos i).ne', mul_one] at h1
    linarith
  let φ : ℂ →ᵃ[ℝ] ℝ := AffineMap.mk'
    (fun z ↦ Complex.orientation.areaForm (poly.edgeVec i) (z -ᵥ poly i))
    (Complex.orientation.areaForm (poly.edgeVec i)) (poly i) fun z ↦ by simp
  have hφ_0 : ∑ k : Fin N, w' k * φ (poly k) = 0 := by
    rw [← harea_z]; change _ = φ (ζ * x)
    rw [← hζx_smul, ← Finset.affineCombination_eq_linear_combination _ _ _ hw'_sum,
      Finset.map_affineCombination _ _ _ hw'_sum,
      Finset.affineCombination_eq_linear_combination _ _ _ hw'_sum]
    simp [smul_eq_mul]
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (hw'_nn k) (Polygon.mem_closedEdgeHalfPlane_iff.mp
      (hsp.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i k))).mp hφ_0
  have hsupp : ∀ k : Fin N, k ∉ ({i, finRotate N i} : Finset (Fin N)) → w' k = 0 := fun k hk ↦ by
    have hk' : k ≠ i ∧ k ≠ finRotate N i := by simpa using hk
    exact (mul_eq_zero.mp (hall_zero k (Finset.mem_univ k))).resolve_right
      (Polygon.mem_openEdgeHalfPlane_iff.mp (hsp.vertex_mem_openEdgeHalfPlane i k hk'.1 hk'.2)).ne'
  have hne : i ≠ finRotate N i := (finRotate_ne_self (by omega : 2 ≤ N) i).symm
  have hsum2 : w' i + w' (finRotate N i) = 1 := by
    rw [← Finset.sum_pair hne, Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ hsupp k hk,
      hw'_sum]
  have hvec2 : ζ * x = w' i • poly i + w' (finRotate N i) • poly (finRotate N i) := by
    rw [← hζx_smul, ← Finset.sum_pair (f := fun k ↦ w' k • poly k) hne]
    exact (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
      rw [hsupp k hk, zero_smul]).symm
  rw [Polygon.edgeSet, affineSegment_eq_segment, hvec2]
  exact ⟨w' i, w' (finRotate N i), hw'_nn i, hw'_nn (finRotate N i), hsum2, rfl⟩

/-- **Saturation theorem** (`thm:saturation`): under `ExtremalPolygonSpec N ζ`, every
`ζ`-invariant polygon `P` with at most `N` vertices has exactly `N` vertices, maps every vertex
into `frontier P`, and meets every side of `P` inside `ζ • P`. -/
theorem saturation_of_extremalPolygonSpec {N : ℕ} {ζ : ℂ}
    (hext : ExtremalPolygonSpec N ζ) {P : Set ℂ} (hpoly : Convex.IsPolytope P)
    (hint : (interior P).Nonempty) (hinv : (ζ • P) ⊆ P)
    (hcard : (P.extremePoints ℝ).ncard ≤ N) :
    (P.extremePoints ℝ).ncard = N ∧
    (∀ v ∈ P.extremePoints ℝ, ζ * v ∈ frontier P) ∧
    (∀ (o : Orientation ℝ ℂ (Fin 2)) (poly : Polygon ℂ N),
      poly.IsStrictlyPosConvex o → poly.hull ℝ = P →
      ∀ i : Fin N, ((poly.edgeSet ℝ i) ∩ (ζ • P)).Nonempty) := by
  obtain ⟨hcard_eq, hfront⟩ := saturation_vertex_part hext hpoly hint hinv hcard
  refine ⟨hcard_eq, hfront, fun o poly hsp hhull i ↦ ?_⟩
  rcases Orientation.eq_or_eq_neg o Complex.orientation (by simp [Complex.finrank_real_complex])
    with rfl | rfl
  · exact saturation_side_contact_of_isStrictlyPosConvex hext hpoly hint hinv hsp hhull i
  · have hsp_rev : poly.reverse.IsStrictlyPosConvex Complex.orientation := by
      simpa using (Polygon.isStrictlyPosConvex_reverse_neg_orientation_iff (-Complex.orientation)
        poly).mpr hsp
    obtain ⟨z, hz_edge, hz_img⟩ := saturation_side_contact_of_isStrictlyPosConvex
      hext hpoly hint hinv hsp_rev (by simpa using hhull) (-(finRotate N i))
    have hedge_eq : poly.reverse.edgeSet ℝ (-(finRotate N i)) = poly.edgeSet ℝ i := by
      rw [Polygon.edgeSet, Polygon.edgeSet, affineSegment_eq_segment, affineSegment_eq_segment,
        Polygon.reverse_apply, Polygon.reverse_apply, Fin.finRotate_neg_finRotate]
      simp only [neg_neg, segment_symm]
    exact ⟨z, hedge_eq ▸ hz_edge, hz_img⟩

/-! ### Section 3: Counting Vertex Images and Branching Theorem -/

/-- The count $d_T(P) = |\{v \in \mathrm{ext}(P) : T v \in \mathrm{ext}(P)\}|$ of vertices mapped
by `T` to vertices of `P`. -/
noncomputable def vertexFixedCount {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ[ℝ] E) (P : Set E) : ℕ :=
  ({v ∈ P.extremePoints ℝ | T v ∈ P.extremePoints ℝ}).ncard

/-- Definitional unfolding of `vertexFixedCount`. -/
theorem vertexFixedCount_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ[ℝ] E) (P : Set E) :
    vertexFixedCount T P = ({v ∈ P.extremePoints ℝ | T v ∈ P.extremePoints ℝ}).ncard :=
  rfl

/-- The branch count $b_T(P) = |\mathrm{ext}(P)| - d_T(P)$ of vertices mapped by `T` to
non-vertices of `P`. -/
noncomputable def vertexBranchCount {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ[ℝ] E) (P : Set E) : ℕ :=
  (P.extremePoints ℝ).ncard - vertexFixedCount T P

/-- Definitional unfolding of `vertexBranchCount`. -/
theorem vertexBranchCount_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ[ℝ] E) (P : Set E) :
    vertexBranchCount T P = (P.extremePoints ℝ).ncard - vertexFixedCount T P :=
  rfl

/-- For any polytope `P`, `vertexFixedCount T P ≤ (P.extremePoints ℝ).ncard`. -/
theorem vertexFixedCount_le_ncard {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ[ℝ] E) {P : Set E} (hP : Convex.IsPolytope P) :
    vertexFixedCount T P ≤ (P.extremePoints ℝ).ncard :=
  Set.ncard_le_ncard (fun _ hv ↦ hv.1) (isPolytope_extremePoints_finite' hP)

/-- For any polytope `P`, `vertexFixedCount T P + vertexBranchCount T P` equals
`(P.extremePoints ℝ).ncard`. -/
theorem vertexFixedCount_add_vertexBranchCount {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ[ℝ] E) {P : Set E} (hP : Convex.IsPolytope P) :
    vertexFixedCount T P + vertexBranchCount T P = (P.extremePoints ℝ).ncard :=
  Nat.add_sub_of_le (vertexFixedCount_le_ncard T hP)

/-- Nonzero scaling preserves `vertexFixedCount`. -/
theorem vertexFixedCount_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ[ℝ] E) {c : ℝ} (hc : c ≠ 0) (P : Set E) :
    vertexFixedCount T (c • P) = vertexFixedCount T P := by
  let e : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E c hc
  have he_img : c • P = e '' P := by ext x; simp [Set.mem_smul_set, e]
  have he_set : {v ∈ (c • P).extremePoints ℝ | T v ∈ (c • P).extremePoints ℝ} =
      e '' {v ∈ P.extremePoints ℝ | T v ∈ P.extremePoints ℝ} := by
    rw [he_img, extremePoints_image_linearEquiv]; ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, w, hw, hw_eq⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      have hw_eq' : e w = T (c • x) := hw_eq
      rw [T.map_smul c x] at hw_eq'
      exact e.injective hw_eq' ▸ hw
    · rintro ⟨x, ⟨hx, hTx⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, T x, hTx, (T.map_smul c x).symm⟩
  rw [vertexFixedCount_def, vertexFixedCount_def, he_set,
    Set.ncard_image_of_injective _ e.injective]

/-- Nonzero scaling preserves `vertexBranchCount`. -/
theorem vertexBranchCount_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ[ℝ] E) {c : ℝ} (hc : c ≠ 0) (P : Set E) :
    vertexBranchCount T (c • P) = vertexBranchCount T P := by
  let e : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E c hc
  have he_img : c • P = e '' P := by ext x; simp [Set.mem_smul_set, e]
  rw [vertexBranchCount_def, vertexBranchCount_def, vertexFixedCount_smul T hc,
    he_img, extremePoints_image_linearEquiv, Set.ncard_image_of_injective _ e.injective]

/-- **Branching theorem** (`thm:branching`): in any real vector space, if `T` is injective
linear and polytopes `P, Q` satisfy `T '' P ⊆ Q ⊆ P`, `|ext Q| = |ext P|`, and
`ext Q ⊆ ext P ∪ T '' ext P`, then `Q` is `T`-invariant and `b_T(Q) ≤ b_T(P)`. -/
theorem branching_theorem {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ[ℝ] E) (hT_inj : Function.Injective T)
    {P Q : Set E} (hP : Convex.IsPolytope P) (hQ : Convex.IsPolytope Q)
    (hTP : T '' P ⊆ Q) (hQP : Q ⊆ P)
    (hcard : (Q.extremePoints ℝ).ncard = (P.extremePoints ℝ).ncard)
    (hvert : Q.extremePoints ℝ ⊆ P.extremePoints ℝ ∪ (T '' P.extremePoints ℝ)) :
    T '' Q ⊆ Q ∧ vertexBranchCount T Q ≤ vertexBranchCount T P := by
  refine ⟨(Set.image_mono hQP).trans hTP, ?_⟩
  let V := P.extremePoints ℝ; let W := Q.extremePoints ℝ
  have hV_fin := isPolytope_extremePoints_finite' hP
  have hW_fin := isPolytope_extremePoints_finite' hQ
  let R := V \ W; let U := W \ V
  have hVW : W.ncard = V.ncard := hcard
  have hRU_card : R.ncard = U.ncard := by
    have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard V W hV_fin
    have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard W V hW_fin
    rw [Set.inter_comm W V] at h2
    change (V ∩ W).ncard + R.ncard = V.ncard at h1
    change (V ∩ W).ncard + U.ncard = W.ncard at h2
    omega
  have hold_mem : ∀ v ∈ V, v ∈ Q → v ∈ W := fun v hv hvQ ↦ by
    rw [mem_extremePoints_iff_left] at hv ⊢
    exact ⟨hvQ, fun x₁ hx₁ x₂ hx₂ hx ↦ hv.2 x₁ (hQP hx₁) x₂ (hQP hx₂) hx⟩
  let E_set : Set E := {v ∈ V | T v ∈ V}; let S : Set E := {v ∈ V | T v ∈ U}
  have hE_fin : E_set.Finite := hV_fin.subset (fun _ hv ↦ hv.1)
  have hS_fin : S.Finite := hV_fin.subset (fun _ hv ↦ hv.1)
  have hTS_eq : T '' S = U := by
    ext u
    refine ⟨fun ⟨v, hvS, hv⟩ ↦ hv ▸ hvS.2, fun huU ↦ ?_⟩
    rcases hvert huU.1 with huV | ⟨v, hvV, rfl⟩
    · exact (huU.2 huV).elim
    · exact ⟨v, ⟨hvV, huU⟩, rfl⟩
  have hSR_card : S.ncard = R.ncard := by
    rw [hRU_card, ← hTS_eq, Set.ncard_image_of_injective _ hT_inj]
  have hES_disj : Disjoint E_set S := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext v; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hvV⟩, _, hvU⟩; exact hvU.2 hvV
  have hsub_W : (E_set \ R) ∪ (S \ R) ⊆ {w ∈ W | T w ∈ W} := by
    rintro v (⟨hvE, hvR⟩ | ⟨hvS, hvR⟩)
    · have hvW : v ∈ W := by_contra fun h ↦ hvR ⟨hvE.1, h⟩
      exact ⟨hvW, hold_mem (T v) hvE.2 (hTP ⟨v, extremePoints_subset hvE.1, rfl⟩)⟩
    · have hvW : v ∈ W := by_contra fun h ↦ hvR ⟨hvS.1, h⟩
      exact ⟨hvW, hvS.2.1⟩
  have hfixed_Q : E_set.ncard ≤ vertexFixedCount T Q := by
    have hE_split := Set.ncard_inter_add_ncard_sdiff_eq_ncard E_set R hE_fin
    have hS_split := Set.ncard_inter_add_ncard_sdiff_eq_ncard S R hS_fin
    have hER_SR_le : (E_set ∩ R).ncard + (S ∩ R).ncard ≤ R.ncard := by
      rw [← Set.ncard_union_eq (hES_disj.mono Set.inter_subset_left Set.inter_subset_left)
        (hE_fin.inter_of_left R) (hS_fin.inter_of_left R)]
      exact Set.ncard_le_ncard (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
        hV_fin.sdiff
    have hunion_le : (E_set \ R).ncard + (S \ R).ncard ≤ vertexFixedCount T Q := by
      rw [vertexFixedCount_def, ← Set.ncard_union_eq
        (hES_disj.mono Set.sdiff_subset Set.sdiff_subset) hE_fin.sdiff hS_fin.sdiff]
      exact Set.ncard_le_ncard hsub_W (hW_fin.subset fun _ hw ↦ hw.1)
    omega
  rw [vertexBranchCount_def, vertexBranchCount_def, hcard]
  exact Nat.sub_le_sub_left hfixed_Q V.ncard

/-! ### Section 4: Normalized Minimizers and Proper Subcut Uniqueness -/

/-- A normalized `ζ`-invariant `N`-gon: a polytope `P ⊆ ℂ` with nonempty interior, `N` vertices,
satisfying `ζ • P ⊆ P`, contained in the closed unit disk, and attaining norm `1` at an extreme
point. -/
def IsNormalizedInvariantPolygon (N : ℕ) (ζ : ℂ) (P : Set ℂ) : Prop :=
  Convex.IsPolytope P ∧ (interior P).Nonempty ∧ (ζ • P) ⊆ P ∧
  (P.extremePoints ℝ).ncard = N ∧
  (∀ z ∈ P, ‖z‖ ≤ 1) ∧ ∃ v ∈ P.extremePoints ℝ, ‖v‖ = 1

/-- Definitional unfolding of `IsNormalizedInvariantPolygon`. -/
theorem isNormalizedInvariantPolygon_def (N : ℕ) (ζ : ℂ) (P : Set ℂ) :
    IsNormalizedInvariantPolygon N ζ P ↔
      Convex.IsPolytope P ∧ (interior P).Nonempty ∧ (ζ • P) ⊆ P ∧
      (P.extremePoints ℝ).ncard = N ∧
      (∀ z ∈ P, ‖z‖ ≤ 1) ∧ ∃ v ∈ P.extremePoints ℝ, ‖v‖ = 1 :=
  Iff.rfl

/-- A normalized invariant `N`-gon minimizing `vertexBranchCount` among all invariant `N`-gons
and minimizing Lebesgue area among all normalized invariant `N`-gons with that minimal branch
count. -/
def IsMinBranchAreaPolygon (N : ℕ) (ζ : ℂ) (P : Set ℂ) : Prop :=
  IsNormalizedInvariantPolygon N ζ P ∧
  (∀ Q : Set ℂ, Convex.IsPolytope Q → (interior Q).Nonempty → (ζ • Q) ⊆ Q →
    (Q.extremePoints ℝ).ncard = N →
    vertexBranchCount (Algebra.lmul ℝ ℂ ζ) P ≤ vertexBranchCount (Algebra.lmul ℝ ℂ ζ) Q) ∧
  (∀ Q : Set ℂ, IsNormalizedInvariantPolygon N ζ Q →
    vertexBranchCount (Algebra.lmul ℝ ℂ ζ) Q = vertexBranchCount (Algebra.lmul ℝ ℂ ζ) P →
    MeasureTheory.volume.real P ≤ MeasureTheory.volume.real Q)

/-- Definitional unfolding of `IsMinBranchAreaPolygon`. -/
theorem isMinBranchAreaPolygon_def (N : ℕ) (ζ : ℂ) (P : Set ℂ) :
    IsMinBranchAreaPolygon N ζ P ↔
      IsNormalizedInvariantPolygon N ζ P ∧
      (∀ Q : Set ℂ, Convex.IsPolytope Q → (interior Q).Nonempty → (ζ • Q) ⊆ Q →
        (Q.extremePoints ℝ).ncard = N →
        vertexBranchCount (Algebra.lmul ℝ ℂ ζ) P ≤ vertexBranchCount (Algebra.lmul ℝ ℂ ζ) Q) ∧
      (∀ Q : Set ℂ, IsNormalizedInvariantPolygon N ζ Q →
        vertexBranchCount (Algebra.lmul ℝ ℂ ζ) Q = vertexBranchCount (Algebra.lmul ℝ ℂ ζ) P →
        MeasureTheory.volume.real P ≤ MeasureTheory.volume.real Q) :=
  Iff.rfl

private lemma exists_vertex_tuple_of_ncard {P : Set ℂ} {N : ℕ}
    (hpoly : Convex.IsPolytope P) (hcard : (P.extremePoints ℝ).ncard = N) :
    ∃ v : Fin N → ℂ, Set.range v = P.extremePoints ℝ ∧ convexHull ℝ (Set.range v) = P := by
  classical
  have hfin := isPolytope_extremePoints_finite' hpoly
  let S : Finset ℂ := hfin.toFinset
  have hS_eq : (S : Set ℂ) = P.extremePoints ℝ := hfin.coe_toFinset
  have hS_card : Fintype.card S = N := by
    rw [Fintype.card_coe, ← Set.ncard_coe_finset S, hS_eq]; exact hcard
  let e : Fin N ≃ S := (Fintype.equivFinOfCardEq hS_card).symm
  let v : Fin N → ℂ := fun i ↦ (e i).1
  have hrange : Set.range v = P.extremePoints ℝ := by
    rw [← hS_eq]; ext x; simp only [Set.mem_range, v, SetLike.mem_coe]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  exact ⟨v, hrange, by rw [hrange, ← isPolytope_eq_convexHull_extremePoints' hpoly]⟩

private lemma exists_normalized_of_invariant {N : ℕ} {ζ : ℂ} {P : Set ℂ}
    (hpoly : Convex.IsPolytope P) (hint : (interior P).Nonempty) (hinv : (ζ • P) ⊆ P)
    (hcard : (P.extremePoints ℝ).ncard = N) :
    ∃ c : ℝ, 0 < c ∧ IsNormalizedInvariantPolygon N ζ (c • P) ∧
      vertexBranchCount (Algebra.lmul ℝ ℂ ζ) (c • P) =
        vertexBranchCount (Algebra.lmul ℝ ℂ ζ) P := by
  classical
  have hV_fin := isPolytope_extremePoints_finite' hpoly
  let S : Finset ℂ := hV_fin.toFinset
  have hS_eq : (S : Set ℂ) = P.extremePoints ℝ := hV_fin.coe_toFinset
  have hS_ne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have hP0 : P = ∅ := by
      rw [isPolytope_eq_convexHull_extremePoints' hpoly, ← hS_eq, h, Finset.coe_empty,
        convexHull_empty]
    obtain ⟨x, hx⟩ := hint; rw [hP0, interior_empty] at hx; exact hx
  obtain ⟨v₀, hv₀S, hv₀_max⟩ := S.exists_max_image (fun v ↦ ‖v‖) hS_ne
  have hS_nt : (S : Set ℂ).Nontrivial := by
    by_contra hnot; rw [Set.not_nontrivial_iff] at hnot
    exact (nontrivial_of_nonempty_interior hint).not_subsingleton
      (by rwa [isPolytope_eq_convexHull_extremePoints' hpoly, ← hS_eq, hnot.convex.convexHull_eq])
  have hv₀_pos : 0 < ‖v₀‖ := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hS_nt
    by_cases hx0 : x = 0
    · exact lt_of_lt_of_le (norm_pos_iff.mpr fun hy0 ↦ hxy (hx0.trans hy0.symm))
        (hv₀_max y (Finset.mem_coe.mp hy))
    · exact lt_of_lt_of_le (norm_pos_iff.mpr hx0) (hv₀_max x (Finset.mem_coe.mp hx))
  let c : ℝ := ‖v₀‖⁻¹; have hc_pos : 0 < c := inv_pos.mpr hv₀_pos
  let e : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.smulOfNeZero ℝ ℂ c hc_pos.ne'
  have he_img : c • P = e '' P := by ext x; simp [Set.mem_smul_set, e]
  have hP_ball : ∀ z ∈ P, ‖z‖ ≤ ‖v₀‖ := fun z hz ↦ by
    have hP_sub : P ⊆ Metric.closedBall (0 : ℂ) ‖v₀‖ := by
      rw [isPolytope_eq_convexHull_extremePoints' hpoly, ← hS_eq]
      exact convexHull_min (fun x hx ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hv₀_max x (Finset.mem_coe.mp hx))
        (convex_closedBall (0 : ℂ) ‖v₀‖)
    simpa [Metric.mem_closedBall, dist_zero_right] using hP_sub hz
  refine ⟨c, hc_pos, ⟨he_img ▸ hpoly.image_linearMap e.toLinearMap, ?_, ?_, ?_, ?_,
    c • v₀, ?_, ?_⟩, vertexBranchCount_smul _ hc_pos.ne' P⟩
  · have hh : c • P = (Homeomorph.smulOfNeZero c hc_pos.ne') '' P := by
      ext z; simp [Set.mem_smul_set]
    rw [hh, ← (Homeomorph.smulOfNeZero c hc_pos.ne').image_interior]; exact hint.image _
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨ζ * x, hinv ⟨x, hx, rfl⟩, by simp only [smul_eq_mul, Complex.real_smul]; ring⟩
  · rw [he_img, extremePoints_image_linearEquiv, Set.ncard_image_of_injective _ e.injective, hcard]
  · intro z hz; obtain ⟨x, hx, rfl⟩ := hz
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, show c = ‖v₀‖⁻¹ from rfl,
      inv_mul_le_iff₀ hv₀_pos, mul_one]
    exact hP_ball x hx
  · rw [he_img, extremePoints_image_linearEquiv]; exact ⟨v₀, hS_eq ▸ Finset.mem_coe.mpr hv₀S, rfl⟩
  · rw [norm_smul, Real.norm_of_nonneg hc_pos.le, show c = ‖v₀‖⁻¹ from rfl,
      inv_mul_cancel₀ hv₀_pos.ne']

private lemma isCompact_normalized_tuples {N : ℕ} {ζ : ℂ} (hext : ExtremalPolygonSpec N ζ) :
    let Ω : Set (Fin N → ℂ) :=
      {v : Fin N → ℂ | (∀ i, ‖v i‖ ≤ 1) ∧ (∃ i, ‖v i‖ = 1) ∧
        (ζ • convexHull ℝ (Set.range v) ⊆ convexHull ℝ (Set.range v))}
    IsCompact Ω ∧
    ∀ v ∈ Ω, IsNormalizedInvariantPolygon N ζ (convexHull ℝ (Set.range v)) ∧
      (convexHull ℝ (Set.range v)).extremePoints ℝ = Set.range v ∧ Function.Injective v := by
  classical
  intro Ω
  let S₀ : Set (Fin N → ℂ) := Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) 1
  have hS₀_cpt : IsCompact S₀ := isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1
  let R : Set (Matrix (Fin N) (Fin N) ℝ) := (Matrix.rowStochastic ℝ (Fin N) : Set _)
  have hR_closed : IsClosed R := by
    rw [show R =
        (⋂ i : Fin N, ⋂ j : Fin N, (fun A : Matrix (Fin N) (Fin N) ℝ ↦ A i j) ⁻¹' Set.Ici 0) ∩
        (⋂ i : Fin N, (fun A : Matrix (Fin N) (Fin N) ℝ ↦ ∑ j, A i j) ⁻¹' {1}) from by
      ext A; simp [R, Matrix.mem_rowStochastic_iff_sum]]
    exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_Ici.preimage (continuous_id.matrix_elem i j)).inter
      (isClosed_iInter fun i ↦ isClosed_singleton.preimage
        (continuous_finsetSum _ fun j _ ↦ continuous_id.matrix_elem i j))
  have hR_cpt : IsCompact R :=
    (isCompact_Icc.matrix (m := Fin N) (n := Fin N)).of_isClosed_subset hR_closed
      fun A hA i j ↦ ⟨Matrix.nonneg_of_mem_rowStochastic hA, Matrix.le_one_of_mem_rowStochastic hA⟩
  let Z : Set ((Fin N → ℂ) × Matrix (Fin N) (Fin N) ℝ) :=
    {p ∈ S₀ ×ˢ R | (p.2.map Complex.ofReal) *ᵥ p.1 = ζ • p.1}
  have hZ_closed : IsClosed {p : (Fin N → ℂ) × Matrix (Fin N) (Fin N) ℝ |
      (p.2.map Complex.ofReal) *ᵥ p.1 = ζ • p.1} := by
    refine isClosed_eq (continuous_pi fun i ↦ ?_)
      (continuous_pi fun i ↦ continuous_const.mul ((continuous_apply i).comp continuous_fst))
    rw [show (fun p : (Fin N → ℂ) × Matrix (Fin N) (Fin N) ℝ ↦
        (p.2.map Complex.ofReal *ᵥ p.1) i) =
        fun p ↦ ∑ j : Fin N, (p.2 i j : ℂ) * p.1 j from by
      ext p; simp [Matrix.mulVec, dotProduct]]
    exact continuous_finsetSum _ fun j _ ↦ (Complex.continuous_ofReal.comp
      ((continuous_id.matrix_elem i j).comp continuous_snd)).mul
      ((continuous_apply j).comp continuous_fst)
  have hZ_cpt : IsCompact Z := (hS₀_cpt.prod hR_cpt).inter_right hZ_closed
  let S₁ : Set (Fin N → ℂ) := ⋃ i : Fin N, {v : Fin N → ℂ | ‖v i‖ = 1}
  have hS₁_closed : IsClosed S₁ := isClosed_iUnion_of_finite fun i ↦
    isClosed_eq (continuous_norm.comp (continuous_apply i)) continuous_const
  have hΩ_eq : Ω = Prod.fst '' Z ∩ S₁ := by
    ext v
    simp only [Ω, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_image, Prod.exists,
      exists_and_right, exists_eq_right, Z, S₀, R, S₁, Set.mem_prod, Set.mem_univ_pi,
      Metric.mem_closedBall, dist_zero_right, Set.mem_iUnion, SetLike.mem_coe]
    constructor
    · rintro ⟨hv1, hv_norm, hv_inv⟩
      refine ⟨?_, hv_norm⟩
      choose a ha_nn ha_sum ha_eq using fun i : Fin N ↦
        exists_convexHull_weights v (hv_inv ⟨v i, subset_convexHull ℝ _ ⟨i, rfl⟩, rfl⟩)
      exact ⟨Matrix.of a, ⟨hv1, Matrix.mem_rowStochastic_iff_sum.mpr ⟨ha_nn, ha_sum⟩⟩,
        funext fun i ↦ by simpa [Matrix.mulVec, dotProduct] using ha_eq i⟩
    · rintro ⟨⟨A, ⟨hv1, hA⟩, hAv⟩, hv_norm⟩
      refine ⟨hv1, hv_norm, smul_convexHull_subset_of_row_comb fun _ ⟨i, hi⟩ ↦ ?_⟩
      have hrow := congrFun hAv i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hrow
      rw [← hi, ← hrow]
      exact (convex_convexHull ℝ (Set.range v)).sum_mem
        (fun j _ ↦ Matrix.nonneg_of_mem_rowStochastic hA)
        (Matrix.sum_row_of_mem_rowStochastic hA i)
        fun j _ ↦ subset_convexHull ℝ (Set.range v) ⟨j, rfl⟩
  have hΩ_cpt : IsCompact Ω := hΩ_eq ▸ (hZ_cpt.image continuous_fst).inter_right hS₁_closed
  refine ⟨hΩ_cpt, fun v ⟨hv1, hv_norm, hv_inv⟩ ↦ ?_⟩
  let P : Set ℂ := convexHull ℝ (Set.range v)
  have hP_poly : Convex.IsPolytope P := by
    rw [show P = convexHull ℝ ((Finset.univ.image v : Finset ℂ) : Set ℂ) from by
      simp [P, Finset.coe_image]]
    exact Convex.isPolytope_convexHull_finset _
  have hP_nt : P.Nontrivial := by
    obtain ⟨i, hi⟩ := hv_norm
    have hvi_ne0 : v i ≠ 0 := norm_ne_zero_iff.mp (by rw [hi]; exact one_ne_zero)
    have hvi_mem : v i ∈ P := subset_convexHull ℝ _ ⟨i, rfl⟩
    refine ⟨v i, hvi_mem, ζ * v i, hv_inv ⟨v i, hvi_mem, rfl⟩, fun heq ↦ ?_⟩
    have hζ1 : ζ = 1 := mul_right_cancel₀ hvi_ne0 (by simpa using heq.symm)
    exact hext.1 (by simp [hζ1])
  have hP_int : (interior P).Nonempty := ⟨0,
    zero_mem_interior_of_nonreal_polytope hext.1 hext.2.1 hext.2.2.1.le hP_nt hP_poly hv_inv⟩
  have hsub_range : P.extremePoints ℝ ⊆ Set.range v := extremePoints_convexHull_subset
  have hrange_le : (Set.range v).ncard ≤ N := by
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by simp)
  have hcard_eq : (P.extremePoints ℝ).ncard = N := le_antisymm
    ((Set.ncard_le_ncard hsub_range (Set.finite_range v)).trans hrange_le)
    (hext.2.2.2.2.1 P hP_poly hP_int hv_inv)
  have hext_eq : P.extremePoints ℝ = Set.range v :=
    Set.eq_of_subset_of_ncard_le hsub_range (by omega) (Set.finite_range v)
  have hv_inj : Function.Injective v := by
    have hcard_im : (Finset.univ.image v).card = (Finset.univ : Finset (Fin N)).card := by
      have hr : (Set.range v).ncard = N := by rw [← hext_eq, hcard_eq]
      simpa [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset] using hr
    have hinj := Finset.card_image_iff.mp hcard_im
    exact fun i j hij ↦
      hinj (Finset.mem_coe.mpr (Finset.mem_univ i)) (Finset.mem_coe.mpr (Finset.mem_univ j)) hij
  have hball_P : ∀ z ∈ P, ‖z‖ ≤ 1 := fun z hz ↦ by
    have hsub : P ⊆ Metric.closedBall (0 : ℂ) 1 :=
      convexHull_min (by rintro _ ⟨i, rfl⟩; simpa using hv1 i) (convex_closedBall 0 1)
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub hz
  obtain ⟨i, hi⟩ := hv_norm
  exact ⟨⟨hP_poly, hP_int, hv_inv, hcard_eq, hball_P, v i,
    by rw [hext_eq]; exact Set.mem_range_self i, hi⟩, hext_eq, hv_inj⟩

private lemma eq_smul_of_areaForm_eq_zero {u w : ℂ} (hu : u ≠ 0)
    (h : Complex.orientation.areaForm u w = 0) :
    w = ((conj u * w).re / ‖u‖ ^ 2) • u := by
  have him : (conj u * w).im = 0 := by simpa [Complex.areaForm] using h
  have hprod : conj u * w = ((conj u * w).re : ℂ) := Complex.ext rfl him
  have hu2 : (‖u‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hu2C : ((‖u‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu2
  apply mul_left_cancel₀ hu2C
  calc ((‖u‖ ^ 2 : ℝ) : ℂ) * w = (u * conj u) * w := by
        rw [mul_comm u, Complex.conj_mul', Complex.ofReal_pow]
    _ = u * (conj u * w) := mul_assoc _ _ _
    _ = ((conj u * w).re : ℂ) * u := by conv_lhs => rw [hprod, mul_comm]
    _ = ((‖u‖ ^ 2 : ℝ) : ℂ) * (((conj u * w).re / ‖u‖ ^ 2) • u) := by
        simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow]
        field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)]

private lemma not_extreme_of_sub_eq_smul {P : Set ℂ} {a b d : ℂ}
    (ha_ext : a ∈ P.extremePoints ℝ) (hb_ext : b ∈ P.extremePoints ℝ)
    (hd_ext : d ∈ P.extremePoints ℝ) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    {c : ℝ} (hc : d - a = c • (b - a)) : False := by
  have ha := extremePoints_subset ha_ext; have hb := extremePoints_subset hb_ext
  have hd := extremePoints_subset hd_ext
  have hc' : d - a = (c : ℂ) * (b - a) := by simpa [Complex.real_smul] using hc
  have hc0 : c ≠ 0 := fun h0 ↦ had (sub_eq_zero.mp (by rw [hc, h0, zero_smul])).symm
  have hc1 : c ≠ 1 := fun h1 ↦ hbd (by
    have : d - a = b - a := by rw [hc, h1, one_smul]
    linear_combination -this)
  rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos
  · have h1c : 1 - c ≠ 0 := by linarith
    have h1cC : (1 - (c : ℂ)) ≠ 0 := by exact_mod_cast h1c
    have hcomb : a = (1 / (1 - c)) • d + ((-c) / (1 - c)) • b := by
      apply mul_left_cancel₀ h1cC
      simp only [Complex.real_smul]; push_cast; field_simp [h1cC]; linear_combination -hc'
    exact had ((mem_extremePoints_iff_left.mp ha_ext).2 d hd b hb
      ⟨1 / (1 - c), (-c) / (1 - c), div_pos one_pos (by linarith),
        div_pos (neg_pos.mpr hc_neg) (by linarith), by field_simp [h1c]; ring, hcomb.symm⟩).symm
  · rcases lt_or_gt_of_ne hc1 with hc_lt1 | hc_gt1
    · have hcomb : d = (1 - c) • a + c • b := by
        simp only [Complex.real_smul]; push_cast; linear_combination hc'
      exact had ((mem_extremePoints_iff_left.mp hd_ext).2 a ha b hb
        ⟨1 - c, c, sub_pos.mpr hc_lt1, hc_pos, by ring, hcomb.symm⟩)
    · have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0
      have hcomb : b = (1 - c⁻¹) • a + c⁻¹ • d := by
        apply mul_left_cancel₀ hcC
        simp only [Complex.real_smul]; push_cast; field_simp [hcC]; linear_combination -hc'
      exact hab ((mem_extremePoints_iff_left.mp hb_ext).2 a ha d hd
        ⟨1 - c⁻¹, c⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ hc_gt1), inv_pos.mpr hc_pos,
          by ring, hcomb.symm⟩)

/-- **Existence of normalized branch-and-area minimizer** (`L391–398`): under
`ExtremalPolygonSpec N ζ`, there exists a normalized `ζ`-invariant `N`-gon minimizing
`vertexBranchCount` among all invariant `N`-gons and minimizing area among normalized minimizers
of `vertexBranchCount`. -/
theorem exists_isMinBranchAreaPolygon {N : ℕ} {ζ : ℂ} (hext : ExtremalPolygonSpec N ζ) :
    ∃ P : Set ℂ, IsMinBranchAreaPolygon N ζ P := by
  classical
  have hn3 : 3 ≤ N := extremalPolygonSpec_three_le hext
  let Ω : Set (Fin N → ℂ) :=
    {v : Fin N → ℂ | (∀ i, ‖v i‖ ≤ 1) ∧ (∃ i, ‖v i‖ = 1) ∧
      (ζ • convexHull ℝ (Set.range v) ⊆ convexHull ℝ (Set.range v))}
  obtain ⟨hΩ_cpt, hΩ_prop⟩ := isCompact_normalized_tuples hext
  let T : ℂ →ₗ[ℝ] ℂ := Algebra.lmul ℝ ℂ ζ
  have hT_apply : ∀ z : ℂ, T z = ζ * z := fun z ↦ LinearMap.mul_apply' ζ z
  have hΩ_ne : Ω.Nonempty := by
    obtain ⟨P₀, hP₀_poly, hP₀_int, hP₀_inv, hP₀_card⟩ := hext.2.2.2.1
    obtain ⟨c, _, ⟨hQ_poly, _, hQ_inv, hQ_card, hQ_ball, hQ_v⟩, _⟩ :=
      exists_normalized_of_invariant hP₀_poly hP₀_int hP₀_inv hP₀_card
    obtain ⟨v, hrange, hhull⟩ := exists_vertex_tuple_of_ncard hQ_poly hQ_card
    obtain ⟨w, hw_ext, hw_norm⟩ := hQ_v
    obtain ⟨i₀, hi₀⟩ := hrange ▸ hw_ext
    refine ⟨v, fun i ↦ hQ_ball (v i) (extremePoints_subset (hrange ▸ Set.mem_range_self i)),
      ⟨i₀, hi₀ ▸ hw_norm⟩, ?_⟩
    rw [hhull]; exact hQ_inv
  have hfixed_eq : ∀ v ∈ Ω,
      vertexFixedCount T (convexHull ℝ (Set.range v)) =
        (Finset.univ.filter fun i : Fin N ↦ ∃ j : Fin N, ζ * v i = v j).card := by
    intro v hv; obtain ⟨_, hext_eq, hv_inj⟩ := hΩ_prop v hv
    rw [vertexFixedCount_def, hext_eq]
    have himg : {w ∈ Set.range v | T w ∈ Set.range v} =
        v '' (Finset.univ.filter fun i : Fin N ↦ ∃ j : Fin N, ζ * v i = v j) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_range, hT_apply]
      exact ⟨fun ⟨⟨i, hi⟩, j, hj⟩ ↦ ⟨i, ⟨j, by rw [hi, hj]⟩, hi⟩,
        fun ⟨i, ⟨j, hj⟩, hi⟩ ↦ ⟨⟨i, hi⟩, j, by rw [← hi, hj]⟩⟩
    rw [himg, Set.ncard_image_of_injective _ hv_inj, Set.ncard_coe_finset]
  let b_set : Set ℕ := (fun v : Fin N → ℂ ↦ vertexBranchCount T (convexHull ℝ (Set.range v))) '' Ω
  have hb_ne : b_set.Nonempty := hΩ_ne.image _
  let b_min : ℕ := Nat.find hb_ne
  have hb_mem : b_min ∈ b_set := Nat.find_spec hb_ne
  have hb_min_le : ∀ v ∈ Ω, b_min ≤ vertexBranchCount T (convexHull ℝ (Set.range v)) :=
    fun v hv ↦ Nat.find_min' hb_ne ⟨v, hv, rfl⟩
  let d_req : ℕ := N - b_min
  let Ω_b : Set (Fin N → ℂ) :=
    {v ∈ Ω | vertexBranchCount T (convexHull ℝ (Set.range v)) ≤ b_min}
  have hΩ_b_closed : IsClosed {v : Fin N → ℂ |
      d_req ≤ (Finset.univ.filter fun i : Fin N ↦ ∃ j : Fin N, ζ * v i = v j).card} := by
    have heq : {v : Fin N → ℂ |
        d_req ≤ (Finset.univ.filter fun i : Fin N ↦ ∃ j : Fin N, ζ * v i = v j).card} =
        ⋃ S : {S : Finset (Fin N) // S.card = d_req}, ⋃ f : S.1 → Fin N,
          {v : Fin N → ℂ | ∀ i : S.1, ζ * v i.1 = v (f i)} := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun hle ↦ ?_, fun ⟨⟨S, hS_card⟩, f, hf⟩ ↦ ?_⟩
      · obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hle
        choose f hf using fun i : S ↦ (Finset.mem_filter.mp (hS_sub i.2)).2
        exact ⟨⟨S, hS_card⟩, f, hf⟩
      · rw [← hS_card]
        exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, f ⟨i, hi⟩, hf ⟨i, hi⟩⟩
    rw [heq]
    refine isClosed_iUnion_of_finite fun S ↦ isClosed_iUnion_of_finite fun f ↦ ?_
    rw [show {v : Fin N → ℂ | ∀ i : S.1, ζ * v i.1 = v (f i)} =
        ⋂ i : S.1, {v : Fin N → ℂ | ζ * v i.1 = v (f i)} from by ext v; simp]
    exact isClosed_iInter fun i ↦ isClosed_eq
      (continuous_const.mul (continuous_apply i.1)) (continuous_apply (f i))
  have hΩ_b_eq : Ω_b = Ω ∩ {v : Fin N → ℂ |
      d_req ≤ (Finset.univ.filter fun i : Fin N ↦ ∃ j : Fin N, ζ * v i = v j).card} := by
    ext v; simp only [Ω_b, Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine and_congr_right fun hv ↦ ?_
    obtain ⟨hnorm, _, _⟩ := hΩ_prop v hv
    rw [vertexBranchCount_def, hnorm.2.2.2.1, hfixed_eq v hv]; omega
  have hΩ_b_cpt : IsCompact Ω_b := hΩ_b_eq ▸ hΩ_cpt.inter_right hΩ_b_closed
  let Ω_ord : Set (Fin N → ℂ) :=
    {v ∈ Ω_b | (⟨v⟩ : Polygon ℂ N).IsStrictlyPosConvex Complex.orientation}
  have hΩ_ord_eq : Ω_ord = Ω_b ∩
      ⋂ (i : Fin N) (k : Fin N) (_ : k ≠ i) (_ : k ≠ finRotate N i),
        {v : Fin N → ℂ | 0 ≤ Complex.orientation.areaForm (v (finRotate N i) - v i)
          (v k - v i)} := by
    ext v; simp only [Ω_ord, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    refine and_congr_right fun hv_b ↦ ?_
    obtain ⟨_, hext_eq, hv_inj⟩ := hΩ_prop v hv_b.1
    refine ⟨fun hsp i k hki hkj ↦
      (Polygon.mem_openEdgeHalfPlane_iff.mp (hsp.vertex_mem_openEdgeHalfPlane i k hki hkj)).le,
      fun hle ↦ ⟨hn3, fun i k hki hkj ↦ ?_⟩⟩
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
    refine lt_of_le_of_ne (hle i k hki hkj) (fun heq0 ↦ ?_)
    have hne_rot : finRotate N i ≠ i := finRotate_ne_self (by omega : 2 ≤ N) i
    have hne_vec : v (finRotate N i) - v i ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne_rot (hv_inj h))
    have hv_ext_mem : ∀ m : Fin N, v m ∈ (convexHull ℝ (Set.range v)).extremePoints ℝ :=
      fun m ↦ by rw [hext_eq]; exact Set.mem_range_self m
    exact not_extreme_of_sub_eq_smul (hv_ext_mem i) (hv_ext_mem (finRotate N i)) (hv_ext_mem k)
      (fun h ↦ hne_rot.symm (hv_inj h)) (fun h ↦ hki.symm (hv_inj h))
      (fun h ↦ hkj.symm (hv_inj h)) (eq_smul_of_areaForm_eq_zero hne_vec heq0.symm)
  have harea_pair_cont : Continuous (fun p : ℂ × ℂ ↦ Complex.orientation.areaForm p.1 p.2) := by
    simp only [Complex.areaForm]
    exact Complex.continuous_im.comp
      ((Complex.continuous_conj.comp continuous_fst).mul continuous_snd)
  have hΩ_ord_closed : IsClosed (⋂ (i : Fin N) (k : Fin N) (_ : k ≠ i) (_ : k ≠ finRotate N i),
      {v : Fin N → ℂ | 0 ≤ Complex.orientation.areaForm (v (finRotate N i) - v i)
        (v k - v i)}) := by
    refine isClosed_iInter fun i ↦ isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_le continuous_const ?_
    change Continuous ((fun p : ℂ × ℂ ↦ Complex.orientation.areaForm p.1 p.2) ∘
      fun v : Fin N → ℂ ↦ (v (finRotate N i) - v i, v k - v i))
    exact harea_pair_cont.comp (((continuous_apply (finRotate N i)).sub (continuous_apply i)).prodMk
      ((continuous_apply k).sub (continuous_apply i)))
  have hΩ_ord_cpt : IsCompact Ω_ord := hΩ_ord_eq ▸ hΩ_b_cpt.inter_right hΩ_ord_closed
  have hΩ_ord_ne : Ω_ord.Nonempty := by
    obtain ⟨v₀, hv₀_om, hv₀_eq⟩ := hb_mem
    obtain ⟨hnorm₀, hext₀, _⟩ := hΩ_prop v₀ hv₀_om
    obtain ⟨poly, hsp, hhull, _, _⟩ :=
      exists_isStrictlyPosConvex_polygon_of_isPolytope hnorm₀.1 hnorm₀.2.1 hnorm₀.2.2.2.1.symm
    have hv_range : Set.range poly.vertices = Set.range v₀ := by
      rw [← Polygon.vertexSet_def, ← hsp.extremePoints_hull, hhull, hext₀]
    have hhull_eq : convexHull ℝ (Set.range poly.vertices) = convexHull ℝ (Set.range v₀) := by
      rw [hv_range]
    have hv_om : poly.vertices ∈ Ω := by
      refine ⟨fun i ↦ hnorm₀.2.2.2.2.1 (poly i) (by
        rw [← hhull]; exact poly.apply_mem_hull ℝ i), ?_, ?_⟩
      · obtain ⟨w, hw_ext, hw_norm⟩ := hnorm₀.2.2.2.2.2
        rw [hext₀, ← hv_range] at hw_ext; obtain ⟨i, hi⟩ := hw_ext; exact ⟨i, hi ▸ hw_norm⟩
      · rw [hhull_eq]; exact hnorm₀.2.2.1
    exact ⟨poly.vertices, ⟨hv_om, le_of_eq (by rw [hhull_eq]; exact hv₀_eq)⟩, hsp⟩
  let areaFn : (Fin N → ℂ) → ℝ := fun v ↦ (⟨v⟩ : Polygon ℂ N).signedArea Complex.orientation
  have harea_cont : Continuous areaFn := by
    have hfun : areaFn = fun v : Fin N → ℂ ↦ 2⁻¹ * ∑ i : Fin N,
        Complex.orientation.areaForm (v i - 0) (v (finRotate N i) - 0) := by
      ext v; simp only [areaFn, Polygon.signedArea_eq_shoelaceAt _ (0 : ℂ), Polygon.shoelaceAt_def,
        vsub_eq_sub]
    rw [hfun]
    have hterm : ∀ i : Fin N, Continuous fun v : Fin N → ℂ ↦
        Complex.orientation.areaForm (v i - 0) (v (finRotate N i) - 0) := fun i ↦ by
      change Continuous ((fun p : ℂ × ℂ ↦ Complex.orientation.areaForm p.1 p.2) ∘
        fun v : Fin N → ℂ ↦ (v i - 0, v (finRotate N i) - 0))
      exact harea_pair_cont.comp (((continuous_apply i).sub continuous_const).prodMk
        ((continuous_apply (finRotate N i)).sub continuous_const))
    exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦ hterm i)
  obtain ⟨v_star, hv_star_mem, hv_star_min⟩ :=
    hΩ_ord_cpt.exists_isMinOn hΩ_ord_ne harea_cont.continuousOn
  let P_star : Set ℂ := convexHull ℝ (Set.range v_star)
  obtain ⟨hP_star_norm, _, _⟩ := hΩ_prop v_star hv_star_mem.1.1
  have hb_star_eq : vertexBranchCount T P_star = b_min :=
    le_antisymm hv_star_mem.1.2 (hb_min_le v_star hv_star_mem.1.1)
  refine ⟨P_star, hP_star_norm, ?_, ?_⟩
  · intro Q hQ_poly hQ_int hQ_inv hQ_card
    obtain ⟨c, _, hnorm_cQ, hbranch_cQ⟩ :=
      exists_normalized_of_invariant hQ_poly hQ_int hQ_inv hQ_card
    rw [← hbranch_cQ, hb_star_eq]
    obtain ⟨v, hrange, hhull⟩ := exists_vertex_tuple_of_ncard hnorm_cQ.1 hnorm_cQ.2.2.2.1
    obtain ⟨w, hw_ext, hw_norm⟩ := hnorm_cQ.2.2.2.2.2
    obtain ⟨i₀, hi₀⟩ := hrange ▸ hw_ext
    have hv_om : v ∈ Ω := ⟨fun i ↦ hnorm_cQ.2.2.2.2.1 (v i)
      (extremePoints_subset (hrange ▸ Set.mem_range_self i)), ⟨i₀, hi₀ ▸ hw_norm⟩,
      by rw [hhull]; exact hnorm_cQ.2.2.1⟩
    have hle := hb_min_le v hv_om
    rwa [hhull] at hle
  · intro Q hQ_norm hQ_branch
    obtain ⟨polyQ, hspQ, hhullQ, _, _⟩ :=
      exists_isStrictlyPosConvex_polygon_of_isPolytope hQ_norm.1 hQ_norm.2.1 hQ_norm.2.2.2.1.symm
    have hhull_eq : convexHull ℝ (Set.range polyQ.vertices) = Q := by
      rw [← Polygon.vertexSet_def, ← Polygon.hull_def]; exact hhullQ
    have hvQ_om : polyQ.vertices ∈ Ω := by
      refine ⟨fun i ↦ hQ_norm.2.2.2.2.1 (polyQ i) (by
        rw [← hhullQ]; exact polyQ.apply_mem_hull ℝ i), ?_, ?_⟩
      · obtain ⟨w, hw_ext, hw_norm⟩ := hQ_norm.2.2.2.2.2
        rw [← hhullQ, hspQ.extremePoints_hull, Polygon.vertexSet_def] at hw_ext
        obtain ⟨i, hi⟩ := hw_ext; exact ⟨i, hi ▸ hw_norm⟩
      · rw [hhull_eq]; exact hQ_norm.2.2.1
    have hle_area := hv_star_min ⟨⟨hvQ_om, by rw [hhull_eq, hQ_branch, hb_star_eq]⟩, hspQ⟩
    have hvol_star : MeasureTheory.volume.real P_star = areaFn v_star := by
      rw [show P_star = (⟨v_star⟩ : Polygon ℂ N).hull ℝ from by
        rw [Polygon.hull_def, Polygon.vertexSet_def]]
      exact volume_real_hull_eq_signedArea_complex hv_star_mem.2
    have hvol_Q : MeasureTheory.volume.real Q = areaFn polyQ.vertices := by
      rw [← hhullQ, volume_real_hull_eq_signedArea_complex hspQ]
    rw [hvol_star, hvol_Q]; exact hle_area

/-- **Proper subcut uniqueness** (`L399–406`): if `P` satisfies `IsMinBranchAreaPolygon N ζ P`
(with `ζ ≠ 0`) and `Q` is a polytope satisfying `ζ • P ⊆ Q ⊆ P`, `|ext Q| = N`,
`ext Q ⊆ ext P ∪ ζ • ext P`, and containing a unit-norm extreme point of `P`, then `Q = P`. -/
theorem eq_of_subcut_isMinBranchAreaPolygon {N : ℕ} {ζ : ℂ} (hζ : ζ ≠ 0) {P Q : Set ℂ}
    (hmin : IsMinBranchAreaPolygon N ζ P) (hQ_poly : Convex.IsPolytope Q)
    (hTP : (ζ • P) ⊆ Q) (hQP : Q ⊆ P) (hQ_card : (Q.extremePoints ℝ).ncard = N)
    (hQ_vert : Q.extremePoints ℝ ⊆ P.extremePoints ℝ ∪ (ζ • P.extremePoints ℝ))
    (hunit : ∃ v ∈ P.extremePoints ℝ, ‖v‖ = 1 ∧ v ∈ Q) :
    Q = P := by
  let T : ℂ →ₗ[ℝ] ℂ := Algebra.lmul ℝ ℂ ζ
  have hT_apply : ∀ z : ℂ, T z = ζ * z := fun z ↦ LinearMap.mul_apply' ζ z
  have hT_inj : Function.Injective T := fun x y hxy ↦
    mul_left_cancel₀ hζ (by rwa [← hT_apply x, ← hT_apply y])
  have hT_img : ∀ S : Set ℂ, T '' S = ζ • S := fun S ↦ by
    ext z; simp [Set.mem_smul_set, hT_apply]
  have hbranch := branching_theorem T hT_inj hmin.1.1 hQ_poly (hT_img P ▸ hTP) hQP
    (hQ_card.trans hmin.1.2.2.2.1.symm) (hT_img (P.extremePoints ℝ) ▸ hQ_vert)
  have hQ_inv : (ζ • Q) ⊆ Q := hT_img Q ▸ hbranch.1
  have hQ_int : (interior Q).Nonempty := by
    have hhomeo : (ζ • P) = (Homeomorph.mulLeft₀ ζ hζ) '' P := by
      ext z; simp only [Set.mem_smul_set, Set.mem_image, smul_eq_mul]; rfl
    have himg_int : ((Homeomorph.mulLeft₀ ζ hζ) '' interior P).Nonempty := hmin.1.2.1.image _
    rw [(Homeomorph.mulLeft₀ ζ hζ).image_interior, ← hhomeo] at himg_int
    exact himg_int.mono (interior_mono hTP)
  have hbranch_eq : vertexBranchCount T Q = vertexBranchCount T P :=
    le_antisymm hbranch.2 (hmin.2.1 Q hQ_poly hQ_int hQ_inv hQ_card)
  obtain ⟨v, hv_ext, hv_norm, hvQ⟩ := hunit
  have hvQ_ext : v ∈ Q.extremePoints ℝ := by
    rw [mem_extremePoints_iff_left] at hv_ext ⊢
    exact ⟨hvQ, fun x₁ hx₁ x₂ hx₂ hx ↦ hv_ext.2 x₁ (hQP hx₁) x₂ (hQP hx₂) hx⟩
  have hvol_le : MeasureTheory.volume.real P ≤ MeasureTheory.volume.real Q :=
    hmin.2.2 Q ⟨hQ_poly, hQ_int, hQ_inv, hQ_card, fun z hz ↦ hmin.1.2.2.2.2.1 z (hQP hz),
      v, hvQ_ext, hv_norm⟩ hbranch_eq
  by_contra hne
  have hdiff_ne : (P \ Q).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hne (Set.Subset.antisymm hQP hemp)
  obtain ⟨x, hxP, hxQ⟩ := hdiff_ne
  obtain ⟨y, hy_int⟩ := hmin.1.2.1
  let U : Set ℂ := interior P \ Q
  have hU_open : IsOpen U := isOpen_interior.sdiff hQ_poly.isCompact.isClosed
  have hU_ne : U.Nonempty := by
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) • y + t • x) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hopen : IsOpen ((fun t : ℝ ↦ (1 - t) • y + t • x) ⁻¹' Qᶜ) :=
      hQ_poly.isCompact.isClosed.isOpen_compl.preimage hcont
    obtain ⟨δ, _, hball⟩ := Metric.mem_nhds_iff.mp
      (hopen.mem_nhds (x := (1 : ℝ)) (by simpa using hxQ))
    let t : ℝ := max (1 / 2) (1 - δ / 2)
    have ht0 : 0 < t := lt_max_of_lt_left (by norm_num)
    have ht1 : t < 1 := max_lt (by norm_num) (by linarith)
    have ht_ball : t ∈ Metric.ball (1 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht1)]
      linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]
    exact ⟨(1 - t) • y + t • x,
      hmin.1.1.convex.combo_interior_self_mem_interior hy_int hxP (sub_pos.mpr ht1) ht0.le
        (by ring), hball ht_ball⟩
  have hU_pos : 0 < MeasureTheory.volume U := hU_open.measure_pos MeasureTheory.volume hU_ne
  have hP_lt_top : MeasureTheory.volume P < ⊤ := hmin.1.1.isCompact.measure_lt_top
  have hQ_lt_top : MeasureTheory.volume Q < ⊤ := (MeasureTheory.measure_mono hQP).trans_lt hP_lt_top
  have hdisj : Disjoint Q U := Set.disjoint_left.mpr fun _ hzQ hzU ↦ hzU.2 hzQ
  have hvol_sum : MeasureTheory.volume Q + MeasureTheory.volume U ≤ MeasureTheory.volume P := by
    rw [← MeasureTheory.measure_union hdisj hU_open.measurableSet]
    exact MeasureTheory.measure_mono (Set.union_subset hQP (Set.sdiff_subset.trans interior_subset))
  have hreal_lt : MeasureTheory.volume.real Q < MeasureTheory.volume.real P :=
    ENNReal.toReal_strict_mono hP_lt_top.ne
      (lt_of_lt_of_le (ENNReal.lt_add_right hQ_lt_top.ne hU_pos.ne') hvol_sum)
  linarith

end Papers.arxiv_2609_26058
