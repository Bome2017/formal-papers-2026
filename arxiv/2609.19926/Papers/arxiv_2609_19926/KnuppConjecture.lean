module

/- Source paper attribution (adapted work):
Title: Validating Hexahedra through their Boundaries
Authors: Paul Zhang
Source: arXiv:2609.19926 (v1), https://arxiv.org/abs/2609.19926v1
Copyright: Copyright (c) 2026 Paul Zhang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2609_19926.Preliminaries
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.LevelSetSeparation

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Regularity of the Jacobian Zero Locus and Proof of Knupp's Conjecture

This module formalizes the main theoretical results of Zhang's *Validating Hexahedra through
their Boundaries*:

1. **Zero set of the Jacobian determinant (`zeroSet F`)**: under strict boundary positivity
   `J > 0` on `∂Q`, the zero set `Z = {p ∈ Q | J(p) = 0}` is a compact subset of the open cube
   `(0, 1)^3`.
2. **Lemma 1 (`fderiv_jacobianDet_ne_zero_of_mem_zeroSet`, `isEmbeddedSubmanifold_zeroSet`,
   `exists_bounded_open_frontier_eq_connectedComponentIn_zeroSet`,
   `exists_min_max_x_on_connectedComponentIn_zeroSet`)**: `∇J(p) ≠ 0` for every `p ∈ Z`, so `Z`
   and each connected component `S` of `Z` are compact `2`-dimensional `C^∞` embedded submanifolds
   of `ℝ^3` bounding a nonempty bounded open region `Ω`; at points `p_min, p_max ∈ S` minimizing
   and maximizing the `x`-coordinate on `S`, `∂_y J` and `∂_z J` vanish while
   `∂_x J(p_min) * ∂_x J(p_max) < 0`.
3. **Sub-lemma 2a (`linearIndependent_partialVec_pair_of_mem_zeroSet`)**: at every `r ∈ Z`, any
   two columns of `DF(r)` are linearly independent over `ℝ`.
4. **Sub-lemma 2b (`kappa_ne_zero_of_mem_zeroSet`)**: at every `r ∈ Z`,
   `κ(r) = det([∂_y F(r) | ∂_z F(r) | ∂_y ∂_z F(r)]) ≠ 0`.
5. **Lemma 2 (`partialJacDet_zero_mul_pos_of_connectedComponentIn`)**: along any connected
   component `S` of `Z`, `∂_x J` has one fixed nonzero sign at all points where
   `∂_y J = ∂_z J = 0`.
6. **Theorem 1 (`knupp_conjecture`)**: if `F : ℝ^3 → ℝ^3` is a trilinear hexahedral map with
   `J(p) > 0` for all `p ∈ ∂Q`, then `Z = ∅` and `J(p) > 0` for all `p ∈ Q`, so `F` defines a
   valid hexahedron.

## Main declarations

* `Papers.arxiv_2609_19926.zeroSet`: the zero locus `{p ∈ unitCube | jacobianDet F p = 0}`.
* `Papers.arxiv_2609_19926.fderiv_jacobianDet_ne_zero_of_mem_zeroSet`,
  `Papers.arxiv_2609_19926.gradient_jacobianDet_ne_zero_of_mem_zeroSet`,
  `Papers.arxiv_2609_19926.isEmbeddedSubmanifold_zeroSet`,
  `Papers.arxiv_2609_19926.isEmbeddedSubmanifold_connectedComponentIn_zeroSet`,
  `Papers.arxiv_2609_19926.exists_bounded_open_frontier_eq_connectedComponentIn_zeroSet`,
  `Papers.arxiv_2609_19926.exists_min_max_x_on_connectedComponentIn_zeroSet`: Lemma 1.
* `Papers.arxiv_2609_19926.linearIndependent_partialVec_pair_of_mem_zeroSet`: Sub-lemma 2a.
* `Papers.arxiv_2609_19926.kappa_ne_zero_of_mem_zeroSet`: Sub-lemma 2b.
* `Papers.arxiv_2609_19926.partialJacDet_zero_mul_pos_of_connectedComponentIn`: Lemma 2.
* `Papers.arxiv_2609_19926.zeroSet_eq_empty_of_frontier_pos`,
  `Papers.arxiv_2609_19926.knupp_conjecture`: Theorem 1 (Knupp's conjecture).

## Source correspondence

* `\label{lemma-1}`,
  `\label{web-equation-31}`: `zeroSet`, `zeroSet_subset_interior_unitCube`, `zeroSet_eq_interior`,
  `isCompact_zeroSet`, `fderiv_jacobianDet_ne_zero_of_mem_zeroSet`,
  `gradient_jacobianDet_ne_zero_of_mem_zeroSet`, `isEmbeddedSubmanifold_zeroSet`,
  `isEmbeddedSubmanifold_connectedComponentIn_zeroSet`,
  `exists_bounded_open_frontier_eq_connectedComponentIn_zeroSet`,
  `exists_min_max_x_on_connectedComponentIn_zeroSet`.
* `\label{lemma-2a}`, `\label{fixed-x-slice-expansion}`:
  `linearIndependent_partialVec_pair_of_mem_zeroSet`.
* `\label{lemma-2b}`, `\label{web-equation-43}`:
  `kappa_ne_zero_of_mem_zeroSet`.
* `\label{lemma-2}`,
  `\label{web-equation-48}`: `partialJacDet_zero_mul_pos_of_connectedComponentIn`.
* `\label{thm:knupp-conjecture}`,
  `\label{sec:knupp-proof}`: `zeroSet_eq_empty_of_frontier_pos`, `knupp_conjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19926

open InnerProductSpace Matrix Module Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### 1. Zero Set of the Jacobian Determinant -/

/-- The zero locus $Z = \{p \in Q \mid J(p) = 0\}$ of the Jacobian determinant on the unit
cube $Q = [0, 1]^3$. -/
@[expose] def zeroSet (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p ∈ unitCube | jacobianDet F p = 0}

lemma zeroSet_def (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    zeroSet F = {p ∈ unitCube | jacobianDet F p = 0} := rfl

@[simp, grind =] lemma mem_zeroSet_iff
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ zeroSet F ↔ p ∈ unitCube ∧ jacobianDet F p = 0 := Iff.rfl

/-- Under strict boundary positivity $J > 0$ on $\partial Q$, every zero of $J$ in $Q$ lies in
the open cube $(0, 1)^3$. -/
theorem zeroSet_subset_interior_unitCube
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hpos : ∀ p ∈ frontier unitCube, 0 < jacobianDet F p) :
    zeroSet F ⊆ interior unitCube := by
  intro p hp
  by_contra hp_not_int
  have hp_fr : p ∈ frontier unitCube := by
    rw [frontier, isClosed_unitCube.closure_eq]
    exact ⟨hp.1, hp_not_int⟩
  linarith [hpos p hp_fr, hp.2]

/-- Under strict boundary positivity $J > 0$ on $\partial Q$, $Z = \{p \in (0, 1)^3 \mid
J(p) = 0\}$. -/
theorem zeroSet_eq_interior
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hpos : ∀ p ∈ frontier unitCube, 0 < jacobianDet F p) :
    zeroSet F = {p ∈ interior unitCube | jacobianDet F p = 0} :=
  Subset.antisymm
    (fun _ hp ↦ ⟨zeroSet_subset_interior_unitCube hpos hp, hp.2⟩)
    (fun _ ⟨hp_int, hp_J⟩ ↦ ⟨interior_subset hp_int, hp_J⟩)

/-- For any trilinear hexahedral map $F$, the zero set $Z = \{p \in Q \mid J(p) = 0\}$ is
compact. -/
theorem isCompact_zeroSet
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) :
    IsCompact (zeroSet F) := by
  have h_eq : zeroSet F = unitCube ∩ (jacobianDet F) ⁻¹' {0} := by
    ext p; simp [zeroSet_def]
  rw [h_eq]
  exact isCompact_unitCube.inter_right
    (isClosed_singleton.preimage hF.contDiff_jacobianDet.continuous)

/-! ### 2. Lemma 1: Regularity and Enclosure of Connected Components of $Z$ -/

/-- **Lemma 1 (regularity, gradient form)**: Under strict boundary positivity $J > 0$ on
$\partial Q$, $\nabla J(p) \ne 0$ for every $p \in Z$. -/
theorem gradient_jacobianDet_ne_zero_of_mem_zeroSet
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (hpos : ∀ p ∈ frontier unitCube, 0 < jacobianDet F p)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ zeroSet F) :
    gradient (jacobianDet F) p ≠ 0 := by
  intro hgrad
  have hp_int : p ∈ interior unitCube := zeroSet_subset_interior_unitCube hpos hp
  obtain ⟨i, hi_oo, hp_sq, hplan⟩ :=
    exists_planar_coordSquare_of_mem_interior hF hp_int hp.2 hgrad
  have hperim : ∀ q ∈ coordSquarePerimeter i (p i), 0 < jacobianDet F q := fun q hq ↦
    hpos q (coordSquarePerimeter_subset_frontier_unitCube i (p i) hq)
  have hJ_pos : 0 < jacobianDet F p :=
    jacobianDet_pos_on_coordSquare_of_isPlanarSet hF ⟨hi_oo.1.le, hi_oo.2.le⟩ hplan hperim p hp_sq
  linarith [hp.2]

/-- **Lemma 1 (regularity, Fréchet derivative form)**: Under strict boundary positivity $J > 0$
on $\partial Q$, $DF_J(p) \ne 0$ for every $p \in Z$. -/
theorem fderiv_jacobianDet_ne_zero_of_mem_zeroSet
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (hpos : ∀ p ∈ frontier unitCube, 0 < jacobianDet F p)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ zeroSet F) :
    fderiv ℝ (jacobianDet F) p ≠ 0 := by
  intro hfderiv
  apply gradient_jacobianDet_ne_zero_of_mem_zeroSet hF hpos hp
  exact gradient_jacobianDet_eq_zero_iff.mpr (fderiv_jacobianDet_eq_zero_iff.mp hfderiv)

/-- **Lemma 1 (submanifold structure of $Z$)**: Under strict boundary positivity $J > 0$ on
$\partial Q$, $Z$ is a $2$-dimensional $C^\infty$ embedded submanifold of $\mathbb{R}^3$. -/
theorem isEmbeddedSubmanifold_zeroSet
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (hpos : ∀ p ∈ frontier unitCube, 0 < jacobianDet F p) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ 2 (zeroSet F) := by
  rw [zeroSet_eq_interior hpos]
  have hdim3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hsub := Manifold.isEmbeddedSubmanifold_setOf_mem_and_eq_of_fderiv_ne_zero
    (by omega : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))
    isOpen_interior (by simp : (1 : ℕ∞ω) ≤ ∞) hF.contDiff_jacobianDet.contDiffOn
    fun y hy hyJ ↦ fderiv_jacobianDet_ne_zero_of_mem_zeroSet hF hpos ⟨interior_subset hy, hyJ⟩
  simpa only [hdim3] using hsub

/-- **Lemma 1 (submanifold structure of components)**: Each connected component $S$ of $Z$ is a
$2$-dimensional $C^\infty$ embedded submanifold of $\mathbb{R}^3$. -/
theorem isEmbeddedSubmanifold_connectedComponentIn_zeroSet
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (hpos : ∀ p ∈ frontier unitCube, 0 < jacobianDet F p)
    (p₀ : EuclideanSpace ℝ (Fin 3)) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ 2
      (connectedComponentIn (zeroSet F) p₀) :=
  (isEmbeddedSubmanifold_zeroSet hF hpos).connectedComponentIn p₀

/-- **Lemma 1 (Jordan–Brouwer enclosure)**: Under strict boundary positivity $J > 0$ on
$\partial Q$, each connected component $S$ of $Z$ is the boundary of a nonempty bounded open
region $\Omega \subset \mathbb{R}^3$. -/
theorem exists_bounded_open_frontier_eq_connectedComponentIn_zeroSet
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (hpos : ∀ p ∈ frontier unitCube, 0 < jacobianDet F p)
    {p₀ : EuclideanSpace ℝ (Fin 3)} (hp₀ : p₀ ∈ zeroSet F) :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)),
      IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
      frontier Ω = connectedComponentIn (zeroSet F) p₀ := by
  have hZ_eq := zeroSet_eq_interior hpos
  have hZ_comp : IsCompact {y ∈ interior unitCube | jacobianDet F y = 0} :=
    hZ_eq ▸ isCompact_zeroSet hF
  have hp₀' : p₀ ∈ {y ∈ interior unitCube | jacobianDet F y = 0} := hZ_eq ▸ hp₀
  obtain ⟨Ω, -, hΩ_open, hΩ_ne, hΩ_bdd, hfrΩ, -⟩ :=
    Manifold.exists_bounded_open_frontier_eq_connectedComponentIn
      (by simp) isOpen_interior (by simp : (1 : ℕ∞ω) ≤ ∞)
      hF.contDiff_jacobianDet.contDiffOn hZ_comp
      (fun y hy hyJ ↦ fderiv_jacobianDet_ne_zero_of_mem_zeroSet hF hpos ⟨interior_subset hy, hyJ⟩)
      hp₀'
  exact ⟨Ω, hΩ_open, hΩ_ne, hΩ_bdd, by rwa [← hZ_eq] at hfrΩ⟩

/-- **Lemma 1 (extreme $x$-points and opposite $\partial_x J$ signs)**: On any connected
component $S$ of $Z$ containing $p_0 \in Z$, there exist points $p_{\min}, p_{\max} \in S$
minimizing and maximizing the $x$-coordinate on $S$, at which $\partial_y J$ and $\partial_z J$
vanish and $\partial_x J(p_{\min}) \, \partial_x J(p_{\max}) < 0$. -/
theorem exists_min_max_x_on_connectedComponentIn_zeroSet
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (hpos : ∀ p ∈ frontier unitCube, 0 < jacobianDet F p)
    {p₀ : EuclideanSpace ℝ (Fin 3)} (hp₀ : p₀ ∈ zeroSet F) :
    ∃ p_min p_max : EuclideanSpace ℝ (Fin 3),
      p_min ∈ connectedComponentIn (zeroSet F) p₀ ∧
      p_max ∈ connectedComponentIn (zeroSet F) p₀ ∧
      IsMinOn (fun p ↦ p 0) (connectedComponentIn (zeroSet F) p₀) p_min ∧
      IsMaxOn (fun p ↦ p 0) (connectedComponentIn (zeroSet F) p₀) p_max ∧
      (partialJacDet F 1 p_min = 0 ∧ partialJacDet F 2 p_min = 0) ∧
      (partialJacDet F 1 p_max = 0 ∧ partialJacDet F 2 p_max = 0) ∧
      partialJacDet F 0 p_min * partialJacDet F 0 p_max < 0 := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) := connectedComponentIn (zeroSet F) p₀
  have hS_comp : IsCompact S :=
    Manifold.isCompact_connectedComponentIn_of_isCompact (isCompact_zeroSet hF) p₀
  have hS_ne : S.Nonempty := ⟨p₀, mem_connectedComponentIn hp₀⟩
  have hx_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) :=
    PiLp.continuous_apply 2 _ 0
  obtain ⟨p_min, hp_min_S, hmin⟩ := hS_comp.exists_isMinOn hS_ne hx_cont.continuousOn
  obtain ⟨p_max, hp_max_S, hmax⟩ := hS_comp.exists_isMaxOn hS_ne hx_cont.continuousOn
  let ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hv_ne : ℓ v ≠ 0 := by simp [ℓ, v]
  have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ hv_ne (by simp [h0])
  have hZ_eq := zeroSet_eq_interior hpos
  have hZ_comp : IsCompact {y ∈ interior unitCube | jacobianDet F y = 0} :=
    hZ_eq ▸ isCompact_zeroSet hF
  have hp₀' : p₀ ∈ {y ∈ interior unitCube | jacobianDet F y = 0} := hZ_eq ▸ hp₀
  obtain ⟨hker_min, hker_max, hmul⟩ :=
    Manifold.fderiv_ker_eq_and_mul_lt_zero_of_isMinOn_isMaxOn_connectedComponentIn
      (p_min := p_min) (p_max := p_max)
      (by simp) isOpen_interior (by simp : (1 : ℕ∞ω) ≤ ∞)
      hF.contDiff_jacobianDet.contDiffOn hZ_comp
      (fun y hy hyJ ↦ fderiv_jacobianDet_ne_zero_of_mem_zeroSet hF hpos ⟨interior_subset hy, hyJ⟩)
      hp₀' hℓ_ne (by rwa [← hZ_eq]) (by rwa [← hZ_eq]) (by rwa [← hZ_eq]) (by rwa [← hZ_eq]) hv_ne
  have hker_vanish : ∀ {p : EuclideanSpace ℝ (Fin 3)},
      LinearMap.ker (fderiv ℝ (jacobianDet F) p).toLinearMap = LinearMap.ker ℓ.toLinearMap →
      partialJacDet F 1 p = 0 ∧ partialJacDet F 2 p = 0 := by
    intro p hker
    have he1 : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈
        LinearMap.ker (fderiv ℝ (jacobianDet F) p).toLinearMap := by
      rw [hker, LinearMap.mem_ker]; simp [ℓ]
    have he2 : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈
        LinearMap.ker (fderiv ℝ (jacobianDet F) p).toLinearMap := by
      rw [hker, LinearMap.mem_ker]; simp [ℓ]
    exact ⟨LinearMap.mem_ker.mp he1, LinearMap.mem_ker.mp he2⟩
  exact ⟨p_min, p_max, hp_min_S, hp_max_S, hmin, hmax,
    hker_vanish hker_min, hker_vanish hker_max, hmul⟩

/-! ### 3. Sub-lemma 2a and Sub-lemma 2b -/

private lemma inner_eq_sum_three (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

private lemma isPlanarSet_of_subset_vadd_span_dependent
    {p₀ u v w : EuclideanSpace ℝ (Fin 3)} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hdep : ¬ LinearIndependent ℝ ![u, v, w])
    (hS : ∀ y ∈ S, y - p₀ ∈ Submodule.span ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 3)))) :
    IsPlanarSet S := by
  have hdet : det3 u v w = 0 := det3_eq_zero_iff_not_linearIndependent.mpr hdep
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r (c : Fin 3) ↦ match c with | 0 => u r | 1 => v r | 2 => w r
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (show Mᵀ.det = 0 by rw [Matrix.det_transpose]; exact hdet)
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 c
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hc_ne (congrArg WithLp.ofLp h0)
  let n : EuclideanSpace ℝ (Fin 3) := ‖v₀‖⁻¹ • v₀
  have hn_norm : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  have horth_col : ∀ col : Fin 3,
      ⟪match col with | 0 => u | 1 => v | 2 => w, v₀⟫_ℝ = 0 := fun col ↦ by
    have hrow := congrFun hc_mul col
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      Pi.zero_apply] at hrow
    rw [inner_eq_sum_three]; fin_cases col <;> simpa [M, v₀] using hrow
  have hu_n : ⟪u, n⟫_ℝ = 0 := by rw [inner_smul_right, horth_col 0, mul_zero]
  have hv_n : ⟪v, n⟫_ℝ = 0 := by rw [inner_smul_right, horth_col 1, mul_zero]
  have hw_n : ⟪w, n⟫_ℝ = 0 := by rw [inner_smul_right, horth_col 2, mul_zero]
  rw [isPlanarSet_iff_exists_unit_normal]
  refine ⟨p₀, n, hn_norm, fun y hy ↦ ?_⟩
  have hspan : Submodule.span ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 3))) ≤ (ℝ ∙ n)ᗮ := by
    rw [Submodule.span_le]; intro z hz
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    rcases hz with rfl | rfl | rfl <;> assumption
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hspan (hS y hy))

private lemma mem_span_triple_comb {u v w : EuclideanSpace ℝ (Fin 3)} (s t : ℝ) :
    s • u + t • v + (s * t) • w ∈
      Submodule.span ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 3))) :=
  Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma isPlanarSet_coordSquare_zero_of_dep
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsTrilinearHexMap F)
    {p : EuclideanSpace ℝ (Fin 3)}
    (hdep : ¬ LinearIndependent ℝ ![partialVec F 1 p, partialVec F 2 p, mixedPartialVec F 1 2 p]) :
    IsPlanarSet (F '' coordSquare 0 (p 0)) := by
  refine isPlanarSet_of_subset_vadd_span_dependent (p₀ := F p) hdep ?_
  rintro _ ⟨q, ⟨_, hq0⟩, rfl⟩
  rw [show q = vec3 (p 0) (p 1 + (q 1 - p 1)) (p 2 + (q 2 - p 2)) by
      rw [ext_vec3]; simp only [vec3_zero, vec3_one, vec3_two]; exact ⟨hq0, by ring, by ring⟩,
    hF.slice_zero_expansion p (q 1 - p 1) (q 2 - p 2)]
  convert mem_span_triple_comb (q 1 - p 1) (q 2 - p 2) using 1; abel

private lemma isPlanarSet_coordSquare_one_of_dep
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsTrilinearHexMap F)
    {p : EuclideanSpace ℝ (Fin 3)}
    (hdep : ¬ LinearIndependent ℝ ![partialVec F 0 p, partialVec F 2 p, mixedPartialVec F 0 2 p]) :
    IsPlanarSet (F '' coordSquare 1 (p 1)) := by
  refine isPlanarSet_of_subset_vadd_span_dependent (p₀ := F p) hdep ?_
  rintro _ ⟨q, ⟨_, hq1⟩, rfl⟩
  rw [show q = vec3 (p 0 + (q 0 - p 0)) (p 1) (p 2 + (q 2 - p 2)) by
      rw [ext_vec3]; simp only [vec3_zero, vec3_one, vec3_two]; exact ⟨by ring, hq1, by ring⟩,
    hF.slice_one_expansion p (q 0 - p 0) (q 2 - p 2)]
  convert mem_span_triple_comb (q 0 - p 0) (q 2 - p 2) using 1; abel

private lemma isPlanarSet_coordSquare_two_of_dep
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsTrilinearHexMap F)
    {p : EuclideanSpace ℝ (Fin 3)}
    (hdep : ¬ LinearIndependent ℝ ![partialVec F 0 p, partialVec F 1 p, mixedPartialVec F 0 1 p]) :
    IsPlanarSet (F '' coordSquare 2 (p 2)) := by
  refine isPlanarSet_of_subset_vadd_span_dependent (p₀ := F p) hdep ?_
  rintro _ ⟨q, ⟨_, hq2⟩, rfl⟩
  rw [show q = vec3 (p 0 + (q 0 - p 0)) (p 1 + (q 1 - p 1)) (p 2) by
      rw [ext_vec3]; simp only [vec3_zero, vec3_one, vec3_two]; exact ⟨by ring, by ring, hq2⟩,
    hF.slice_two_expansion p (q 0 - p 0) (q 1 - p 1)]
  convert mem_span_triple_comb (q 0 - p 0) (q 1 - p 1) using 1; abel

private lemma not_linearIndependent_triple_of_pair
    {u v w : EuclideanSpace ℝ (Fin 3)} (hdep : ¬ LinearIndependent ℝ ![u, v]) :
    ¬ LinearIndependent ℝ ![u, v, w] := by
  intro hli
  apply hdep
  have hcomp := hli.comp (![0, 1] : Fin 2 → Fin 3) fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have heq : (![u, v, w] ∘ (![0, 1] : Fin 2 → Fin 3)) = ![u, v] := by
    ext i; fin_cases i <;> rfl
  rwa [heq] at hcomp

private lemma not_linearIndependent_swap
    {u v : EuclideanSpace ℝ (Fin 3)} (hdep : ¬ LinearIndependent ℝ ![u, v]) :
    ¬ LinearIndependent ℝ ![v, u] := by
  intro hli
  apply hdep
  have hcomp := hli.comp (![1, 0] : Fin 2 → Fin 2) fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have heq : (![v, u] ∘ (![1, 0] : Fin 2 → Fin 2)) = ![u, v] := by
    ext i; fin_cases i <;> rfl
  rwa [heq] at hcomp

private lemma jacobianDet_pos_of_isPlanarSet_coordSquare
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (hpos : ∀ p ∈ frontier unitCube, 0 < jacobianDet F p)
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ unitCube) (i : Fin 3)
    (hplan : IsPlanarSet (F '' coordSquare i (r i))) :
    0 < jacobianDet F r :=
  jacobianDet_pos_on_coordSquare_of_isPlanarSet hF (hr i) hplan
    (fun q hq ↦ hpos q (coordSquarePerimeter_subset_frontier_unitCube i (r i) hq))
    r ⟨hr, rfl⟩

/-- **Sub-lemma 2a**: Under strict boundary positivity $J > 0$ on $\partial Q$, any two distinct
columns of $DF(r)$ are linearly independent over $\mathbb{R}$ at every $r \in Z$. -/
theorem linearIndependent_partialVec_pair_of_mem_zeroSet
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (hpos : ∀ p ∈ frontier unitCube, 0 < jacobianDet F p)
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ zeroSet F) {i j : Fin 3} (hij : i ≠ j) :
    LinearIndependent ℝ ![partialVec F i r, partialVec F j r] := by
  by_contra hdep
  have hJ_pos : 0 < jacobianDet F r := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact jacobianDet_pos_of_isPlanarSet_coordSquare hF hpos hr.1 2
        (isPlanarSet_coordSquare_two_of_dep hF (not_linearIndependent_triple_of_pair hdep))
    · exact jacobianDet_pos_of_isPlanarSet_coordSquare hF hpos hr.1 1
        (isPlanarSet_coordSquare_one_of_dep hF (not_linearIndependent_triple_of_pair hdep))
    · exact jacobianDet_pos_of_isPlanarSet_coordSquare hF hpos hr.1 2
        (isPlanarSet_coordSquare_two_of_dep hF
          (not_linearIndependent_triple_of_pair (not_linearIndependent_swap hdep)))
    · exact absurd rfl hij
    · exact jacobianDet_pos_of_isPlanarSet_coordSquare hF hpos hr.1 0
        (isPlanarSet_coordSquare_zero_of_dep hF (not_linearIndependent_triple_of_pair hdep))
    · exact jacobianDet_pos_of_isPlanarSet_coordSquare hF hpos hr.1 1
        (isPlanarSet_coordSquare_one_of_dep hF
          (not_linearIndependent_triple_of_pair (not_linearIndependent_swap hdep)))
    · exact jacobianDet_pos_of_isPlanarSet_coordSquare hF hpos hr.1 0
        (isPlanarSet_coordSquare_zero_of_dep hF
          (not_linearIndependent_triple_of_pair (not_linearIndependent_swap hdep)))
    · exact absurd rfl hij
  linarith [hr.2]

/-- **Sub-lemma 2b**: Under strict boundary positivity $J > 0$ on $\partial Q$,
$\kappa(r) = \det([V(r) \mid W(r) \mid C(r)]) \ne 0$ for every $r \in Z$. -/
theorem kappa_ne_zero_of_mem_zeroSet
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (hpos : ∀ p ∈ frontier unitCube, 0 < jacobianDet F p)
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ zeroSet F) :
    det3 (partialVec F 1 r) (partialVec F 2 r) (mixedPartialVec F 1 2 r) ≠ 0 := by
  intro hκ
  have hdep := det3_eq_zero_iff_not_linearIndependent.mp hκ
  have hJ_pos := jacobianDet_pos_of_isPlanarSet_coordSquare hF hpos hr.1 0
    (isPlanarSet_coordSquare_zero_of_dep hF hdep)
  linarith [hr.2]

/-! ### 4. Lemma 2: Constant Nonzero Sign of $\partial_x J$ at $\partial_y J = \partial_z J = 0$ -/

private lemma continuous_det3_comp {X : Type*} [TopologicalSpace X]
    {u v w : X → EuclideanSpace ℝ (Fin 3)}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun x ↦ det3 (u x) (v x) (w x)) := by
  have hc : ∀ (f : X → EuclideanSpace ℝ (Fin 3)), Continuous f → ∀ i : Fin 3,
      Continuous (fun x ↦ f x i) := fun _ hf i ↦ (PiLp.continuous_apply 2 _ i).comp hf
  rw [show (fun x ↦ det3 (u x) (v x) (w x)) = fun x ↦
      u x 0 * (v x 1 * w x 2 - v x 2 * w x 1) + u x 1 * (v x 2 * w x 0 - v x 0 * w x 2) +
        u x 2 * (v x 0 * w x 1 - v x 1 * w x 0) from
    funext fun x ↦ det3_eq_coords (u x) (v x) (w x)]
  exact (((hc u hu 0).mul (((hc v hv 1).mul (hc w hw 2)).sub ((hc v hv 2).mul (hc w hw 1)))).add
    ((hc u hu 1).mul (((hc v hv 2).mul (hc w hw 0)).sub ((hc v hv 0).mul (hc w hw 2))))).add
    ((hc u hu 2).mul (((hc v hv 0).mul (hc w hw 1)).sub ((hc v hv 1).mul (hc w hw 0))))

private lemma same_sign_on_connectedComponentIn
    {Z : Set (EuclideanSpace ℝ (Fin 3))} {p₀ p q : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ connectedComponentIn Z p₀) (hq : q ∈ connectedComponentIn Z p₀)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg_cont : ContinuousOn g (connectedComponentIn Z p₀))
    (hg_ne : ∀ r ∈ connectedComponentIn Z p₀, g r ≠ 0) :
    0 < g p * g q := by
  rcases lt_or_gt_of_ne (hg_ne p hp) with hgp | hgp <;>
    rcases lt_or_gt_of_ne (hg_ne q hq) with hgq | hgq
  · exact mul_pos_of_neg_of_neg hgp hgq
  · obtain ⟨r, hr, hr0⟩ := isPreconnected_connectedComponentIn.intermediate_value
      hp hq hg_cont ⟨hgp.le, hgq.le⟩
    exact absurd hr0 (hg_ne r hr)
  · obtain ⟨r, hr, hr0⟩ := isPreconnected_connectedComponentIn.intermediate_value
      hq hp hg_cont ⟨hgq.le, hgp.le⟩
    exact absurd hr0 (hg_ne r hr)
  · exact mul_pos hgp hgq

/-- **Lemma 2**: Under strict boundary positivity $J > 0$ on $\partial Q$, let $S$ be a connected
component of $Z$. For any $p, q \in S$ satisfying
$\partial_y J(p) = \partial_z J(p) = 0$ and $\partial_y J(q) = \partial_z J(q) = 0$, we have
$\partial_x J(p) \, \partial_x J(q) > 0$. -/
theorem partialJacDet_zero_mul_pos_of_connectedComponentIn
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (hpos : ∀ p ∈ frontier unitCube, 0 < jacobianDet F p)
    {p₀ p q : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ connectedComponentIn (zeroSet F) p₀)
    (hq : q ∈ connectedComponentIn (zeroSet F) p₀)
    (hpy : partialJacDet F 1 p = 0) (hpz : partialJacDet F 2 p = 0)
    (hqy : partialJacDet F 1 q = 0) (hqz : partialJacDet F 2 q = 0) :
    0 < partialJacDet F 0 p * partialJacDet F 0 q := by
  set S : Set (EuclideanSpace ℝ (Fin 3)) := connectedComponentIn (zeroSet F) p₀
  have hS_sub : S ⊆ zeroSet F := connectedComponentIn_subset (zeroSet F) p₀
  let κ : EuclideanSpace ℝ (Fin 3) → ℝ := fun r ↦
    det3 (partialVec F 1 r) (partialVec F 2 r) (mixedPartialVec F 1 2 r)
  let α : EuclideanSpace ℝ (Fin 3) → ℝ := fun r ↦
    det3 (partialVec F 0 r) (partialVec F 2 r) (mixedPartialVec F 1 2 r) / κ r
  let β : EuclideanSpace ℝ (Fin 3) → ℝ := fun r ↦
    det3 (partialVec F 1 r) (partialVec F 0 r) (mixedPartialVec F 1 2 r) / κ r
  have hκ_ne : ∀ r ∈ zeroSet F, κ r ≠ 0 := fun r hr ↦ kappa_ne_zero_of_mem_zeroSet hF hpos hr
  have hU_lincomb : ∀ r ∈ zeroSet F,
      partialVec F 0 r = α r • partialVec F 1 r + β r • partialVec F 2 r := by
    intro r hr
    have hVW := linearIndependent_partialVec_pair_of_mem_zeroSet hF hpos hr
      (by decide : (1 : Fin 3) ≠ 2)
    have hUVW_dep : ¬ LinearIndependent ℝ
        ![partialVec F 0 r, partialVec F 1 r, partialVec F 2 r] := by
      rw [← det3_eq_zero_iff_not_linearIndependent, ← jacobianDet_eq_det3]; exact hr.2
    rw [Fintype.not_linearIndependent_iff] at hUVW_dep
    obtain ⟨g, hg_sum, i, hgi⟩ := hUVW_dep
    rw [Fin.sum_univ_three] at hg_sum
    change g 0 • partialVec F 0 r + g 1 • partialVec F 1 r + g 2 • partialVec F 2 r = 0 at hg_sum
    have hg0 : g 0 ≠ 0 := by
      intro h0; rw [h0, zero_smul, zero_add] at hg_sum
      have hvw_rel := Fintype.linearIndependent_iff.mp hVW ![g 1, g 2]
        (by rw [Fin.sum_univ_two]; exact hg_sum)
      fin_cases i <;> [exact hgi h0; exact hgi (hvw_rel 0); exact hgi (hvw_rel 1)]
    let a : ℝ := -g 1 / g 0; let b : ℝ := -g 2 / g 0
    have hU_ab : partialVec F 0 r = a • partialVec F 1 r + b • partialVec F 2 r := by
      ext k
      have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) hg_sum
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hk ⊢
      dsimp [a, b]; field_simp [hg0]; linarith
    have hα_eq : α r = a := by
      dsimp [α, κ]
      rw [det3_zero_two_mixed_eq_mul hU_ab, mul_div_cancel_right₀ a (hκ_ne r hr)]
    have hβ_eq : β r = b := by
      dsimp [β, κ]
      rw [det3_one_zero_mixed_eq_mul hU_ab, mul_div_cancel_right₀ b (hκ_ne r hr)]
    rwa [hα_eq, hβ_eq]
  have hα_ne : ∀ r ∈ zeroSet F, α r ≠ 0 := by
    intro r hr hα0
    have hUW := linearIndependent_partialVec_pair_of_mem_zeroSet hF hpos hr
      (by decide : (0 : Fin 3) ≠ 2)
    have hU_eq := hU_lincomb r hr
    rw [hα0, zero_smul, zero_add] at hU_eq
    have hsum0 : ∑ j : Fin 2, (![1, -β r] j) • ![partialVec F 0 r, partialVec F 2 r] j = 0 := by
      rw [Fin.sum_univ_two]
      change (1 : ℝ) • partialVec F 0 r + (-β r) • partialVec F 2 r = 0
      rw [hU_eq]; module
    have hrel := Fintype.linearIndependent_iff.mp hUW ![1, -β r] hsum0 0
    norm_num at hrel
  have hβ_ne : ∀ r ∈ zeroSet F, β r ≠ 0 := by
    intro r hr hβ0
    have hUV := linearIndependent_partialVec_pair_of_mem_zeroSet hF hpos hr
      (by decide : (0 : Fin 3) ≠ 1)
    have hU_eq := hU_lincomb r hr
    rw [hβ0, zero_smul, add_zero] at hU_eq
    have hsum0 : ∑ j : Fin 2, (![1, -α r] j) • ![partialVec F 0 r, partialVec F 1 r] j = 0 := by
      rw [Fin.sum_univ_two]
      change (1 : ℝ) • partialVec F 0 r + (-α r) • partialVec F 1 r = 0
      rw [hU_eq]; module
    have hrel := Fintype.linearIndependent_iff.mp hUV ![1, -α r] hsum0 0
    norm_num at hrel
  have hPV_cont : ∀ c : Fin 3, Continuous (partialVec F c) := fun c ↦
    (contDiff_partialVec hF.contDiff c).continuous
  have hC_cont : Continuous (mixedPartialVec F 1 2) :=
    (contDiff_partialVec (contDiff_partialVec hF.contDiff 2) 1).continuous
  have hκ_cont : Continuous κ := continuous_det3_comp (hPV_cont 1) (hPV_cont 2) hC_cont
  have hα_cont : ContinuousOn α S :=
    (continuous_det3_comp (hPV_cont 0) (hPV_cont 2) hC_cont).continuousOn.div
      hκ_cont.continuousOn fun r hr ↦ hκ_ne r (hS_sub hr)
  have hβ_cont : ContinuousOn β S :=
    (continuous_det3_comp (hPV_cont 1) (hPV_cont 0) hC_cont).continuousOn.div
      hκ_cont.continuousOn fun r hr ↦ hκ_ne r (hS_sub hr)
  have hα_sign : 0 < α p * α q :=
    same_sign_on_connectedComponentIn hp hq hα_cont fun r hr ↦ hα_ne r (hS_sub hr)
  have hβ_sign : 0 < β p * β q :=
    same_sign_on_connectedComponentIn hp hq hβ_cont fun r hr ↦ hβ_ne r (hS_sub hr)
  have hκ_sign : 0 < κ p * κ q :=
    same_sign_on_connectedComponentIn hp hq hκ_cont.continuousOn fun r hr ↦ hκ_ne r (hS_sub hr)
  have hJp : partialJacDet F 0 p = -2 * α p * β p * κ p :=
    partialJacDet_zero_eq_neg_two_mul hF (hU_lincomb p (hS_sub hp)) hpy hpz
  have hJq : partialJacDet F 0 q = -2 * α q * β q * κ q :=
    partialJacDet_zero_eq_neg_two_mul hF (hU_lincomb q (hS_sub hq)) hqy hqz
  rw [hJp, hJq]
  have hprod : 0 < (α p * α q) * (β p * β q) * (κ p * κ q) :=
    mul_pos (mul_pos hα_sign hβ_sign) hκ_sign
  linarith

/-! ### 5. Theorem 1: Proof of Knupp's Conjecture -/

/-- Under strict boundary positivity $J > 0$ on $\partial Q$, the Jacobian determinant has no
zeros in $Q$. -/
theorem zeroSet_eq_empty_of_frontier_pos
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (hpos : ∀ p ∈ frontier unitCube, 0 < jacobianDet F p) :
    zeroSet F = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p₀ hp₀
  obtain ⟨p_min, p_max, hp_min, hp_max, -, -, ⟨hminy, hminz⟩, ⟨hmaxy, hmaxz⟩, h_opp⟩ :=
    exists_min_max_x_on_connectedComponentIn_zeroSet hF hpos hp₀
  have h_same := partialJacDet_zero_mul_pos_of_connectedComponentIn
    hF hpos hp_min hp_max hminy hminz hmaxy hmaxz
  linarith

/-- **Theorem 1 (Knupp's conjecture)**: Let $F : \mathbb{R}^3 \to \mathbb{R}^3$ be a trilinear
hexahedral map on the unit cube $Q = [0, 1]^3$. If $J(p) > 0$ for all $p \in \partial Q$, then
$J(p) > 0$ for all $p \in Q$, i.e., $F$ defines a valid hexahedron. -/
theorem knupp_conjecture
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (hpos : ∀ p ∈ frontier unitCube, 0 < jacobianDet F p) :
    IsValidHexahedron F := by
  rw [isValidHexahedron_iff]
  intro p hp
  have hZ_empty := zeroSet_eq_empty_of_frontier_pos hF hpos
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    (1 - t) • (0 : EuclideanSpace ℝ (Fin 3)) + t • p
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ unitCube := fun t ht ↦
    convex_unitCube (fun _ ↦ ⟨le_rfl, zero_le_one⟩) hp
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_ne : ∀ t ∈ Icc (0 : ℝ) 1, jacobianDet F (γ t) ≠ 0 := by
    intro t ht h0
    have htZ : γ t ∈ zeroSet F := ⟨hγ_mem t ht, h0⟩
    rw [hZ_empty] at htZ
    exact htZ
  have hγ0_pos : 0 < jacobianDet F (γ 0) := by
    have h0_eq : γ 0 = 0 := by simp [γ]
    rw [h0_eq]
    exact hpos 0 (mem_frontier_unitCube_iff.mpr ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, 0, Or.inl rfl⟩)
  have hγ1_eq : γ 1 = p := by simp [γ]
  have hγ_cont : Continuous (fun t : ℝ ↦ jacobianDet F (γ t)) :=
    hF.contDiff_jacobianDet.continuous.comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  by_contra hle
  push Not at hle
  rw [← hγ1_eq] at hle
  obtain ⟨t, ht, ht0⟩ := isPreconnected_Icc.intermediate_value
    ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ hγ_cont.continuousOn ⟨hle, hγ0_pos.le⟩
  exact hγ_ne t ht ht0

end Papers.arxiv_2609_19926
