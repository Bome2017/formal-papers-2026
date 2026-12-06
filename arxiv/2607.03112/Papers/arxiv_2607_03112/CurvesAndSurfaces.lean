module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthijs Ebbens, Jie Lu, Alexander
   Munteanu, "Dimension Reduction for Curves: Simplified and Generalized", arXiv:2607.03112,
   https://arxiv.org/abs/2607.03112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03112.SubspaceEmbedding
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.LocallyFinite

/-!
# Polygonal Curves and Piecewise Linear Surfaces

This module formalizes the geometric objects of Sections 2, 3, and 4 of Ebbens, Lu, and Munteanu
(*Dimension Reduction for Curves: Simplified and Generalized*, arXiv:2607.03112):

- `PolygonalCurve d m`: continuous piecewise affine curves `σ : [0, 1] → ℝ^d` with `m` vertices
  at monotone knots `0 = s₁ ≤ ... ≤ s_m = 1` (Section 2).
- `PiecewiseLinearSurface d γ m`: continuous functions `σ : [0, 1]^γ → ℝ^d` whose images are
  covered by `m` linear pieces lying in `≤ γ`-dimensional affine subspaces of `ℝ^d` (Section 2).
- The `4`-sparse vertex representation of pairwise difference vectors `p - q` for polygonal curves
  (Section 3.1).
- The Carathéodory `(γ + 1)`-vertex representation on a `γ`-dimensional affine subspace and the
  refined `2(γ + 1)`-dimensional pairwise-piece subspace representation for piecewise linear
  surfaces (Section 4.1).

## Main definitions

* `Papers.arxiv_2607_03112.PolygonalCurve`: polygonal curve in `ℝ^d` with `m` vertices.
* `Papers.arxiv_2607_03112.PolygonalCurve.vertex`: the `i`-th vertex `σ(s_i)`.
* `Papers.arxiv_2607_03112.PolygonalCurve.map`: linear projection of a polygonal curve.
* `Papers.arxiv_2607_03112.PolygonalCurve.ofVertices`: piecewise linear curve interpolating a
  given vertex sequence on uniform knots.
* `Papers.arxiv_2607_03112.vertexMatrix`: `d × (n m)` matrix of all curve vertices.
* `Papers.arxiv_2607_03112.PiecewiseLinearSurface`: `γ`-dimensional piecewise linear surface
  in `ℝ^d` with `m` linear pieces.
* `Papers.arxiv_2607_03112.piecePairSubspace`: linear subspace of dimension `≤ 2(γ + 1)`
  containing all differences `p - q` between pieces `a` and `b`.

## Main results

* `Papers.arxiv_2607_03112.PolygonalCurve.apply_segment_eq`: exact affine segment formula
  from Section 2 (`main.tex:229`).
* `Papers.arxiv_2607_03112.polygonalCurve_sub_mem_kSparse`: every difference `σ_i(r) - σ_j(s)`
  equals `A x` for a `4`-sparse vector `x ∈ Ψ_4`.
* `Papers.arxiv_2607_03112.caratheodory_affineSubspace_representation`: Carathéodory
  `(γ + 1)`-vertex convex combination on a `γ`-dimensional affine subspace.
* `Papers.arxiv_2607_03112.surface_sub_mem_piecePairSubspace`: every difference `σ(r) - τ(s)`
  lies in one of the `m²` linear subspaces `piecePairSubspace σ τ a b` of dimension `≤ 2(γ + 1)`.
-/

public section

open Set Finset

namespace Papers.arxiv_2607_03112

/-! ### Polygonal curves -/

/-- A **polygonal curve** in `ℝ^d` with complexity `m ≥ 1`: a continuous curve
`σ : [0, 1] → ℝ^d` with monotone knots `0 = s₀ ≤ s₁ ≤ ... ≤ s_{m-1} = 1` that is affine on each
consecutive segment `[s_i, s_{i+1}]` (and constant when `m = 1`). -/
@[ext]
structure PolygonalCurve (d m : ℕ) where
  /-- The underlying continuous parameterization `[0, 1] → ℝ^d`. -/
  toFun : unitInterval → EuclideanSpace ℝ (Fin d)
  /-- Continuity of the curve. -/
  continuous_toFun : Continuous toFun
  /-- Positive vertex complexity `m ≥ 1`. -/
  pos_complexity : 0 < m
  /-- Monotone knot sequence `0 = s₀ ≤ ... ≤ s_{m-1} = 1`. -/
  knots : Fin m → unitInterval
  /-- Monotonicity of knots. -/
  knots_mono : Monotone knots
  /-- The first knot is `0`. -/
  knots_zero : knots ⟨0, pos_complexity⟩ = 0
  /-- When `m ≥ 2`, the last knot is `1`. -/
  knots_last : 1 < m → knots ⟨m - 1, Nat.sub_lt pos_complexity one_pos⟩ = 1
  /-- When `m = 1`, the curve is constant at its single vertex. -/
  const_of_one : m = 1 → ∀ r : unitInterval, toFun r = toFun (knots ⟨0, pos_complexity⟩)
  /-- On every consecutive knot interval `[s_i, s_{i+1}]`, the curve is the affine straight-line
  segment between `σ(s_i)` and `σ(s_{i+1})`. -/
  segment_affine : ∀ (i : ℕ) (hi : i + 1 < m) (r : unitInterval),
    knots ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ r → r ≤ knots ⟨i + 1, hi⟩ →
    ∃ lam : ℝ, lam ∈ Set.Icc (0 : ℝ) 1 ∧
      (r : ℝ) = (1 - lam) * (knots ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ) +
        lam * (knots ⟨i + 1, hi⟩ : ℝ) ∧
      toFun r = (1 - lam) • toFun (knots ⟨i, Nat.lt_of_succ_lt hi⟩) +
        lam • toFun (knots ⟨i + 1, hi⟩)

attribute [nolint defsWithUnderscore] PolygonalCurve.toFun PolygonalCurve.knots

namespace PolygonalCurve

/-- The `i`-th vertex `v_i = σ(s_i)` of a polygonal curve `σ`. -/
@[nolint defsWithUnderscore]
def vertex {d m : ℕ} (σ : PolygonalCurve d m) (i : Fin m) : EuclideanSpace ℝ (Fin d) :=
  σ.toFun (σ.knots i)

theorem vertex_def {d m : ℕ} (σ : PolygonalCurve d m) (i : Fin m) :
    σ.vertex i = σ.toFun (σ.knots i) := by
  rfl

theorem toFun_zero {d m : ℕ} (σ : PolygonalCurve d m) :
    σ.toFun 0 = σ.vertex ⟨0, σ.pos_complexity⟩ := by
  rw [vertex, σ.knots_zero]

/-- On any non-degenerate knot interval `s_i < s_{i+1}`, `σ` satisfies the exact affine segment
formula `σ(r) = (1 - (r - s_i) / (s_{i+1} - s_i)) • v_i + ((r - s_i) / (s_{i+1} - s_i)) • v_{i+1}`
from Section 2 (`main.tex:229`). -/
theorem apply_segment_eq {d m : ℕ} (σ : PolygonalCurve d m) {i : ℕ} (hi : i + 1 < m)
    {r : unitInterval} (hlo : σ.knots ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ r)
    (hhi : r ≤ σ.knots ⟨i + 1, hi⟩)
    (hlt : (σ.knots ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ) < (σ.knots ⟨i + 1, hi⟩ : ℝ)) :
    let si : ℝ := σ.knots ⟨i, Nat.lt_of_succ_lt hi⟩
    let si1 : ℝ := σ.knots ⟨i + 1, hi⟩
    let t : ℝ := ((r : ℝ) - si) / (si1 - si)
    σ.toFun r = (1 - t) • σ.vertex ⟨i, Nat.lt_of_succ_lt hi⟩ + t • σ.vertex ⟨i + 1, hi⟩ := by
  dsimp only
  obtain ⟨lam, _, hreq, hfeq⟩ := σ.segment_affine i hi r hlo hhi
  have hden : (σ.knots ⟨i + 1, hi⟩ : ℝ) - (σ.knots ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ) ≠ 0 :=
    sub_ne_zero.2 hlt.ne'
  have hlam : lam = ((r : ℝ) - (σ.knots ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ)) /
      ((σ.knots ⟨i + 1, hi⟩ : ℝ) - (σ.knots ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ)) := by
    rw [eq_div_iff hden]
    linarith
  simpa only [vertex, ← hlam] using hfeq

/-- Image of a polygonal curve under a linear map `f : ℝ^d →ₗ[ℝ] ℝ^t`. -/
@[nolint defsWithUnderscore]
def map {d t m : ℕ} (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))
    (σ : PolygonalCurve d m) : PolygonalCurve t m where
  toFun := fun r => f (σ.toFun r)
  continuous_toFun := f.continuous_of_finiteDimensional.comp σ.continuous_toFun
  pos_complexity := σ.pos_complexity
  knots := σ.knots
  knots_mono := σ.knots_mono
  knots_zero := σ.knots_zero
  knots_last := σ.knots_last
  const_of_one := fun h r => by rw [σ.const_of_one h r]
  segment_affine := fun i hi r hlo hhi => by
    obtain ⟨lam, hlam, hreq, hfeq⟩ := σ.segment_affine i hi r hlo hhi
    exact ⟨lam, hlam, hreq, by rw [hfeq, map_add, map_smul, map_smul]⟩

@[simp]
theorem map_toFun {d t m : ℕ} (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))
    (σ : PolygonalCurve d m) (r : unitInterval) :
    (σ.map f).toFun r = f (σ.toFun r) := by
  rfl

theorem map_toFun_eq_comp {d t m : ℕ} (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))
    (σ : PolygonalCurve d m) :
    (σ.map f).toFun = f ∘ σ.toFun := by
  rfl

@[simp]
theorem map_vertex {d t m : ℕ} (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))
    (σ : PolygonalCurve d m) (i : Fin m) :
    (σ.map f).vertex i = f (σ.vertex i) := by
  rfl

/-- Every point `r ∈ [0, 1]` lies in some consecutive knot interval `[s_i, s_{i+1}]` for `m ≥ 2`. -/
theorem exists_mem_knot_interval {d m : ℕ} (σ : PolygonalCurve d m) (hm : 1 < m)
    (r : unitInterval) :
    ∃ (i : ℕ) (hi : i + 1 < m),
      σ.knots ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ r ∧ r ≤ σ.knots ⟨i + 1, hi⟩ := by
  let S : Finset ℕ := (Finset.range m).filter fun k =>
    ∃ hk : k < m, σ.knots ⟨k, hk⟩ ≤ r
  have h0S : 0 ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 σ.pos_complexity, σ.pos_complexity, ?_⟩
    rw [σ.knots_zero]
    exact r.2.1
  set k : ℕ := S.max' ⟨0, h0S⟩
  have hkS : k ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  obtain ⟨hk_lt, hk_le⟩ := (Finset.mem_filter.1 hkS).2
  by_cases hlast : k + 1 < m
  · refine ⟨k, hlast, hk_le, ?_⟩
    by_contra hlt
    push Not at hlt
    have hk1S : k + 1 ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hlast, hlast, hlt.le⟩
    have hle : k + 1 ≤ k := Finset.le_max' S (k + 1) hk1S
    omega
  · -- `k = m - 1`, so `σ.knots ⟨m - 1, _⟩ = 1 ≤ r`, hence `r = 1`.
    have hk_eq : k = m - 1 := by omega
    have hhi : m - 2 + 1 < m := by omega
    have hlast_eq : (⟨m - 2 + 1, hhi⟩ : Fin m) = ⟨m - 1, Nat.sub_lt σ.pos_complexity one_pos⟩ := by
      ext; dsimp only; omega
    have hr1 : r = 1 := by
      have h1 : (1 : unitInterval) ≤ r := by
        rw [← σ.knots_last hm]
        have hkfin : (⟨m - 1, Nat.sub_lt σ.pos_complexity one_pos⟩ : Fin m) = ⟨k, hk_lt⟩ :=
          Fin.ext hk_eq.symm
        rw [hkfin]
        exact hk_le
      exact le_antisymm r.2.2 h1
    refine ⟨m - 2, hhi, ?_, ?_⟩
    · rw [hr1]; exact (σ.knots ⟨m - 2, Nat.lt_of_succ_lt hhi⟩).2.2
    · rw [hlast_eq, σ.knots_last hm, hr1]

/-- Every point `σ(r)` on a polygonal curve `σ` is a convex combination of two vertices of `σ`. -/
theorem exists_convex_pair {d m : ℕ} (σ : PolygonalCurve d m) (r : unitInterval) :
    ∃ (i j : Fin m) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 ∧
      σ.toFun r = (1 - lam) • σ.vertex i + lam • σ.vertex j := by
  by_cases hm : 1 < m
  · obtain ⟨i, hi, hlo, hhi⟩ := σ.exists_mem_knot_interval hm r
    obtain ⟨lam, hlam, _, hfeq⟩ := σ.segment_affine i hi r hlo hhi
    exact ⟨⟨i, Nat.lt_of_succ_lt hi⟩, ⟨i + 1, hi⟩, lam, hlam, hfeq⟩
  · have hm1 : m = 1 := by have := σ.pos_complexity; omega
    refine ⟨⟨0, σ.pos_complexity⟩, ⟨0, σ.pos_complexity⟩, 0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
    simp [vertex, σ.const_of_one hm1 r]

/-! ### Canonical polygonal curve from a vertex sequence -/

/-- Helper evaluation for uniform-knot piecewise linear interpolation of `v : Fin m → ℝ^d`. -/
private noncomputable def evalVertices {d m : ℕ} (hm : 2 ≤ m)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) (r : unitInterval) : EuclideanSpace ℝ (Fin d) :=
  let u : ℝ := (r : ℝ) * ((m - 1 : ℕ) : ℝ)
  let i : ℕ := min (Nat.floor u) (m - 2)
  let t : ℝ := u - (i : ℝ)
  (1 - t) • v ⟨i, by omega⟩ + t • v ⟨i + 1, by omega⟩

private theorem evalVertices_eq_segment {d m : ℕ} (hm : 2 ≤ m)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : i + 1 < m) {r : unitInterval}
    (hlo : (i : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ (r : ℝ))
    (hhi : (r : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) :
    let t : ℝ := (r : ℝ) * ((m - 1 : ℕ) : ℝ) - (i : ℝ)
    evalVertices hm v r = (1 - t) • v ⟨i, Nat.lt_of_succ_lt hi⟩ + t • v ⟨i + 1, hi⟩ := by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  set u : ℝ := (r : ℝ) * ((m - 1 : ℕ) : ℝ)
  have hu_lo : (i : ℝ) ≤ u := (div_le_iff₀ hm1_pos).1 hlo
  have hu_hi : u ≤ (i : ℝ) + 1 := by
    have := (le_div_iff₀ hm1_pos).1 hhi
    push_cast at this
    exact this
  rcases lt_or_eq_of_le hu_hi with hlt | heq
  · have hfl : Nat.floor u = i := (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) i])).2
      ⟨hu_lo, hlt⟩
    have hmin : min (Nat.floor u) (m - 2) = i := by rw [hfl]; omega
    simp only [evalVertices, u, hmin]
  · have hfl : Nat.floor u = i + 1 := by
      rw [heq]
      exact_mod_cast Nat.floor_natCast (i + 1)
    by_cases hi2 : i + 1 ≤ m - 2
    · have hmin : min (Nat.floor u) (m - 2) = i + 1 := by rw [hfl]; omega
      dsimp only [evalVertices]
      change (1 - (u - (min (Nat.floor u) (m - 2) : ℕ))) • v ⟨min (Nat.floor u) (m - 2), _⟩ +
          (u - (min (Nat.floor u) (m - 2) : ℕ)) • v ⟨min (Nat.floor u) (m - 2) + 1, _⟩ =
        (1 - (u - (i : ℝ))) • v ⟨i, Nat.lt_of_succ_lt hi⟩ + (u - (i : ℝ)) • v ⟨i + 1, hi⟩
      have hsub1 : (u - ((i + 1 : ℕ) : ℝ)) = 0 := by rw [heq]; push_cast; ring
      have hsub2 : (u - (i : ℝ)) = 1 := by rw [heq]; ring
      simp only [hmin, hsub1, hsub2, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
    · have hi_eq : i = m - 2 := by omega
      have hmin : min (Nat.floor u) (m - 2) = i := by rw [hfl]; omega
      simp only [evalVertices, u, hmin]

private theorem continuous_evalVertices {d m : ℕ} (hm : 2 ≤ m)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    Continuous (evalVertices hm v) := by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  let K : Fin (m - 1) → Set unitInterval := fun j =>
    {r : unitInterval | (j.1 : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ (r : ℝ) ∧
      (r : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)}
  have hK_closed : ∀ j : Fin (m - 1), IsClosed (K j) := fun j =>
    (isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)
  have hK_cover : ⋃ j : Fin (m - 1), K j = Set.univ := by
    ext r
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, K, Set.mem_ofPred_eq]
    set u : ℝ := (r : ℝ) * ((m - 1 : ℕ) : ℝ)
    have hu0 : 0 ≤ u := mul_nonneg r.2.1 hm1_pos.le
    have hu1 : u ≤ ((m - 1 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_right r.2.2 hm1_pos.le
      linarith
    let j : ℕ := min (Nat.floor u) (m - 2)
    have hj_lt : j < m - 1 := by omega
    refine ⟨⟨j, hj_lt⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hm1_pos]
      have h1 : (j : ℝ) ≤ (Nat.floor u : ℝ) := Nat.cast_le.2 (min_le_left _ _)
      exact h1.trans (Nat.floor_le hu0)
    · rw [le_div_iff₀ hm1_pos]
      change u ≤ ((j + 1 : ℕ) : ℝ)
      by_cases hfl : Nat.floor u ≤ m - 2
      · have hj_eq : j = Nat.floor u := min_eq_left hfl
        rw [hj_eq]
        push_cast
        exact (Nat.lt_floor_add_one u).le
      · have hj_eq : j = m - 2 := min_eq_right (by omega)
        rw [hj_eq]
        have hcast : (((m - 2 + 1 : ℕ) : ℝ)) = ((m - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show m - 2 + 1 = m - 1 by omega)
        rw [hcast]
        exact hu1
  have hK_cont : ∀ j : Fin (m - 1), ContinuousOn (evalVertices hm v) (K j) := fun j => by
    have hj : j.1 + 1 < m := by omega
    have hcont_seg : Continuous (fun r : unitInterval =>
        (1 - ((r : ℝ) * ((m - 1 : ℕ) : ℝ) - (j.1 : ℝ))) • v ⟨j.1, Nat.lt_of_succ_lt hj⟩ +
        ((r : ℝ) * ((m - 1 : ℕ) : ℝ) - (j.1 : ℝ)) • v ⟨j.1 + 1, hj⟩) := by
      have ht : Continuous (fun r : unitInterval =>
          (r : ℝ) * ((m - 1 : ℕ) : ℝ) - (j.1 : ℝ)) :=
        (continuous_subtype_val.mul continuous_const).sub continuous_const
      exact ((continuous_const.sub ht).smul continuous_const).add (ht.smul continuous_const)
    refine hcont_seg.continuousOn.congr fun r hr => ?_
    exact evalVertices_eq_segment hm v hj hr.1 hr.2
  exact (locallyFinite_of_finite K).continuous hK_cover hK_closed hK_cont

/-- Construct a canonical polygonal curve in `ℝ^d` interpolating `v : Fin m → ℝ^d` (`m ≥ 2`) on
uniformly spaced knots `s_i = i / (m - 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def ofVertices {d m : ℕ} (hm : 2 ≤ m)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) : PolygonalCurve d m where
  toFun := evalVertices hm v
  continuous_toFun := continuous_evalVertices hm v
  pos_complexity := by omega
  knots := fun i => ⟨(i.1 : ℝ) / ((m - 1 : ℕ) : ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.2 (by omega)) (Nat.cast_nonneg _)⟩
  knots_mono := fun i j hij => by
    change (i.1 : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) / ((m - 1 : ℕ) : ℝ)
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 hij) (Nat.cast_nonneg _)
  knots_zero := by ext; simp
  knots_last := fun _ => by
    ext
    have hm1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp [div_self hm1]
  const_of_one := fun h => by omega
  segment_affine := fun i hi r hlo hhi => by
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hlo' : (i : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ (r : ℝ) := hlo
    have hhi' : (r : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := hhi
    set lam : ℝ := (r : ℝ) * ((m - 1 : ℕ) : ℝ) - (i : ℝ)
    refine ⟨lam, ⟨?_, ?_⟩, ?_, ?_⟩
    · linarith [(div_le_iff₀ hm1_pos).1 hlo']
    · have := (le_div_iff₀ hm1_pos).1 hhi'
      push_cast at this
      linarith
    · change (r : ℝ) = (1 - lam) * ((i : ℝ) / ((m - 1 : ℕ) : ℝ)) +
        lam * (((i + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ))
      dsimp only [lam]
      push_cast
      field_simp [hm1_pos.ne']
      ring
    · have h1 := evalVertices_eq_segment hm v hi hlo' hhi'
      have hle_step : (i : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hm1_pos.le
      let ri : unitInterval := ⟨(i : ℝ) / ((m - 1 : ℕ) : ℝ),
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        div_le_one_of_le₀ (Nat.cast_le.2 (by omega)) (Nat.cast_nonneg _)⟩
      let ri1 : unitInterval := ⟨((i + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ),
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        div_le_one_of_le₀ (Nat.cast_le.2 (by omega)) (Nat.cast_nonneg _)⟩
      have hvi : evalVertices hm v ri = v ⟨i, Nat.lt_of_succ_lt hi⟩ := by
        have hseg := evalVertices_eq_segment hm v hi (r := ri) (le_refl _) hle_step
        have hzero : (i : ℝ) / ((m - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) - (i : ℝ) = 0 := by
          field_simp [hm1_pos.ne']; ring
        simpa [ri, hzero] using hseg
      have hvi1 : evalVertices hm v ri1 = v ⟨i + 1, hi⟩ := by
        have hseg := evalVertices_eq_segment hm v hi (r := ri1) hle_step (le_refl _)
        have hone : ((i : ℝ) + 1) / ((m - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) - (i : ℝ) = 1 := by
          field_simp [hm1_pos.ne']; ring
        simpa [ri1, hone] using hseg
      change evalVertices hm v r = (1 - lam) • evalVertices hm v ri + lam • evalVertices hm v ri1
      rw [hvi, hvi1]
      exact h1

@[simp]
theorem ofVertices_vertex {d m : ℕ} (hm : 2 ≤ m)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    (ofVertices hm v).vertex i = v i := by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  by_cases hi : i.1 + 1 < m
  · have hle_step : (i.1 : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.1) hm1_pos.le
    let ri : unitInterval := ⟨(i.1 : ℝ) / ((m - 1 : ℕ) : ℝ),
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (Nat.cast_le.2 (by omega)) (Nat.cast_nonneg _)⟩
    have hseg := evalVertices_eq_segment hm v hi (r := ri) (le_refl _) hle_step
    have hzero : (i.1 : ℝ) / ((m - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) - (i.1 : ℝ) = 0 := by
      field_simp [hm1_pos.ne']; ring
    simpa [vertex, ofVertices, ri, hzero] using hseg
  · have hi_eq : i.1 = m - 1 := by omega
    have hhi : m - 2 + 1 < m := by omega
    have hle_step : ((m - 2 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) ≤
        ((m - 2 + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (m - 2)) hm1_pos.le
    let rlast : unitInterval := ⟨((m - 2 + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ),
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (Nat.cast_le.2 (by omega)) (Nat.cast_nonneg _)⟩
    have hseg := evalVertices_eq_segment hm v hhi (r := rlast) hle_step (le_refl _)
    have hone : ((m - 2 + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) - ((m - 2 : ℕ) : ℝ) =
        1 := by
      push_cast; field_simp [hm1_pos.ne']; ring
    have heq_fin : (⟨m - 2 + 1, hhi⟩ : Fin m) = i := by ext; dsimp only; omega
    have hcast : ((i.1 : ℝ) / ((m - 1 : ℕ) : ℝ)) =
        (((m - 2 + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
      congr 1; exact_mod_cast (show i.1 = m - 2 + 1 by omega)
    change evalVertices hm v ⟨(i.1 : ℝ) / ((m - 1 : ℕ) : ℝ), _⟩ = v i
    have hpt : (⟨(i.1 : ℝ) / ((m - 1 : ℕ) : ℝ),
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        div_le_one_of_le₀ (Nat.cast_le.2 (by omega)) (Nat.cast_nonneg _)⟩ : unitInterval) =
        rlast := by
      ext; exact hcast
    rw [hpt, hseg, hone]
    simp [heq_fin]

@[simp]
theorem ofVertices_knots_val {d m : ℕ} (hm : 2 ≤ m)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    ((ofVertices hm v).knots i : ℝ) = (i.1 : ℝ) / ((m - 1 : ℕ) : ℝ) := by
  rfl

theorem ofVertices_strictMono_knots {d m : ℕ} (hm : 2 ≤ m)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    StrictMono (ofVertices hm v).knots := by
  intro i j hij
  change ((ofVertices hm v).knots i : ℝ) < ((ofVertices hm v).knots j : ℝ)
  rw [ofVertices_knots_val, ofVertices_knots_val]
  exact div_lt_div_of_pos_right (Nat.cast_lt.2 hij) (Nat.cast_pos.2 (by omega))

end PolygonalCurve

/-! ### `4`-sparse representation of curve difference vectors (Section 3.1) -/

/-- The `d × (n * m)` matrix whose columns are all vertices `(σ i).vertex a` of a family of `n`
polygonal curves of complexity `m` in `ℝ^d`. -/
@[nolint defsWithUnderscore]
def vertexMatrix {d n m : ℕ} (σ : Fin n → PolygonalCurve d m) :
    Matrix (Fin d) (Fin (n * m)) ℝ :=
  Matrix.of fun coord col =>
    let p := finProdFinEquiv.symm col
    (σ p.1).vertex p.2 coord

theorem vertexMatrix_single {d n m : ℕ} (σ : Fin n → PolygonalCurve d m)
    (i : Fin n) (a : Fin m) :
    (vertexMatrix σ).toEuclideanLin (EuclideanSpace.single (finProdFinEquiv (i, a)) 1) =
      (σ i).vertex a := by
  ext coord
  simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, vertexMatrix,
    Matrix.of_apply, EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply]

/-- Every difference vector `σ_i(r) - σ_j(s)` between points on two polygonal curves in a family
`σ₁, …, σ_n` of complexity `m` can be written as `A x` for a `4`-sparse vector `x ∈ Ψ_4`, where
`A = vertexMatrix σ` (Section 3.1, `main.tex:310-316`). -/
theorem polygonalCurve_sub_mem_kSparse {d n m : ℕ} (σ : Fin n → PolygonalCurve d m)
    (i j : Fin n) (r s : unitInterval) :
    ∃ x ∈ kSparse (n * m) 4,
      (σ i).toFun r - (σ j).toFun s = (vertexMatrix σ).toEuclideanLin x := by
  classical
  obtain ⟨a₁, a₂, lam, _, hr⟩ := (σ i).exists_convex_pair r
  obtain ⟨b₁, b₂, mu, _, hs⟩ := (σ j).exists_convex_pair s
  let c₁ : Fin (n * m) := finProdFinEquiv (i, a₁)
  let c₂ : Fin (n * m) := finProdFinEquiv (i, a₂)
  let c₃ : Fin (n * m) := finProdFinEquiv (j, b₁)
  let c₄ : Fin (n * m) := finProdFinEquiv (j, b₂)
  let x : EuclideanSpace ℝ (Fin (n * m)) :=
    (1 - lam) • EuclideanSpace.single c₁ 1 + lam • EuclideanSpace.single c₂ 1 -
    (1 - mu) • EuclideanSpace.single c₃ 1 - mu • EuclideanSpace.single c₄ 1
  refine ⟨x, ?_, ?_⟩
  · -- The support of `x` is contained in `{c₁, c₂, c₃, c₄}`, hence has cardinality `≤ 4`.
    have hsub : (Finset.univ.filter fun c : Fin (n * m) => x c ≠ 0) ⊆
        ({c₁, c₂, c₃, c₄} : Finset _) := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      apply hc
      simp [x, EuclideanSpace.single, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]
    rw [mem_kSparse_iff]
    calc (Finset.univ.filter fun c : Fin (n * m) => x c ≠ 0).card
        ≤ ({c₁, c₂, c₃, c₄} : Finset _).card := Finset.card_le_card hsub
      _ ≤ 4 := by
          calc ({c₁, c₂, c₃, c₄} : Finset _).card
              ≤ ({c₂, c₃, c₄} : Finset _).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({c₃, c₄} : Finset _).card + 1 + 1 := by
                linarith [Finset.card_insert_le c₂ {c₃, c₄}]
            _ ≤ ({c₄} : Finset _).card + 1 + 1 + 1 := by
                linarith [Finset.card_insert_le c₃ {c₄}]
            _ = 4 := by simp
  · rw [hr, hs]
    simp only [x, map_sub, map_add, map_smul, c₁, c₂, c₃, c₄, vertexMatrix_single]
    abel

/-! ### Piecewise linear surfaces and pairwise-piece subspaces -/

/-- A **`γ`-dimensional piecewise linear surface** in `ℝ^d` with `m` linear pieces: a continuous
map `σ : [0, 1]^γ → ℝ^d` whose image is covered by `m` affine subspaces of direction dimension at
most `γ` (Section 2, `main.tex:234`). -/
@[ext]
structure PiecewiseLinearSurface (d γ m : ℕ) where
  /-- The underlying continuous parameterization `[0, 1]^γ → ℝ^d`. -/
  toFun : (Fin γ → unitInterval) → EuclideanSpace ℝ (Fin d)
  /-- Continuity of the surface. -/
  continuous_toFun : Continuous toFun
  /-- The `m` affine subspaces containing the `m` linear pieces of `σ`. -/
  pieceAff : Fin m → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))
  /-- Each linear piece lies in an affine subspace of dimension at most `γ`. -/
  pieceAff_finrank : ∀ a : Fin m, Module.finrank ℝ (pieceAff a).direction ≤ γ
  /-- The image of `σ` is covered by the `m` linear pieces. -/
  range_subset_pieces :
    Set.range toFun ⊆ ⋃ a : Fin m, (pieceAff a : Set (EuclideanSpace ℝ (Fin d)))

attribute [nolint defsWithUnderscore] PiecewiseLinearSurface.toFun PiecewiseLinearSurface.pieceAff

namespace PiecewiseLinearSurface

/-- Image of a piecewise linear surface under a linear map `f : ℝ^d →ₗ[ℝ] ℝ^t`. -/
@[nolint defsWithUnderscore]
noncomputable def map {d t γ m : ℕ} (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))
    (σ : PiecewiseLinearSurface d γ m) : PiecewiseLinearSurface t γ m where
  toFun := fun r => f (σ.toFun r)
  continuous_toFun := f.continuous_of_finiteDimensional.comp σ.continuous_toFun
  pieceAff := fun a => (σ.pieceAff a).map f.toAffineMap
  pieceAff_finrank := fun a => by
    rw [AffineSubspace.map_direction]
    exact (Submodule.finrank_map_le f (σ.pieceAff a).direction).trans (σ.pieceAff_finrank a)
  range_subset_pieces := by
    rintro _ ⟨r, rfl⟩
    have hr := σ.range_subset_pieces ⟨r, rfl⟩
    simp only [Set.mem_iUnion, SetLike.mem_coe] at hr ⊢
    obtain ⟨a, ha⟩ := hr
    exact ⟨a, AffineSubspace.mem_map_of_mem f.toAffineMap ha⟩

@[simp]
theorem map_toFun {d t γ m : ℕ} (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))
    (σ : PiecewiseLinearSurface d γ m) (r : Fin γ → unitInterval) :
    (σ.map f).toFun r = f (σ.toFun r) := by
  rfl

theorem map_toFun_eq_comp {d t γ m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin t))
    (σ : PiecewiseLinearSurface d γ m) :
    (σ.map f).toFun = f ∘ σ.toFun := by
  rfl

end PiecewiseLinearSurface

/-- Every polygonal curve with `m` vertices defines a `1`-dimensional piecewise linear surface
with `m` pieces. -/
@[nolint defsWithUnderscore]
noncomputable def PolygonalCurve.toSurface {d m : ℕ} (σ : PolygonalCurve d m) :
    PiecewiseLinearSurface d 1 m where
  toFun := fun r => σ.toFun (r 0)
  continuous_toFun := σ.continuous_toFun.comp (continuous_apply 0)
  pieceAff := fun a =>
    if h : a.1 + 1 < m then
      affineSpan ℝ ({σ.vertex a, σ.vertex ⟨a.1 + 1, h⟩} : Set (EuclideanSpace ℝ (Fin d)))
    else
      affineSpan ℝ ({σ.vertex a} : Set (EuclideanSpace ℝ (Fin d)))
  pieceAff_finrank := fun a => by
    generalize hA : (if h : a.1 + 1 < m then
      affineSpan ℝ ({σ.vertex a, σ.vertex ⟨a.1 + 1, h⟩} : Set (EuclideanSpace ℝ (Fin d)))
    else
      affineSpan ℝ ({σ.vertex a} : Set (EuclideanSpace ℝ (Fin d)))) = A
    by_cases h : a.1 + 1 < m
    · have hA' : A = affineSpan ℝ ({σ.vertex a, σ.vertex ⟨a.1 + 1, h⟩} :
          Set (EuclideanSpace ℝ (Fin d))) := by
        rw [← hA]; simp [h]
      subst hA'
      rw [direction_affineSpan]
      have hsub : vectorSpan ℝ ({σ.vertex a, σ.vertex ⟨a.1 + 1, h⟩} :
          Set (EuclideanSpace ℝ (Fin d))) ≤
          LinearMap.range (LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin d))
            (σ.vertex ⟨a.1 + 1, h⟩ - σ.vertex a)) := by
        rw [vectorSpan_pair, Submodule.span_singleton_le_iff_mem]
        refine ⟨-1, ?_⟩
        simp [vsub_eq_sub]
      calc Module.finrank ℝ
              (vectorSpan ℝ ({σ.vertex a, σ.vertex ⟨a.1 + 1, h⟩} : Set (EuclideanSpace ℝ (Fin d))))
          ≤ Module.finrank ℝ (LinearMap.range (LinearMap.toSpanSingleton ℝ
              (EuclideanSpace ℝ (Fin d)) (σ.vertex ⟨a.1 + 1, h⟩ - σ.vertex a))) :=
            Submodule.finrank_mono hsub
        _ ≤ Module.finrank ℝ ℝ := LinearMap.finrank_range_le _
        _ = 1 := Module.finrank_self ℝ
    · have hA' : A = affineSpan ℝ ({σ.vertex a} : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [← hA]; simp [h]
      subst hA'
      rw [direction_affineSpan, vectorSpan_singleton]
      simp
  range_subset_pieces := by
    rintro _ ⟨r, rfl⟩
    simp only [Set.mem_iUnion, SetLike.mem_coe]
    by_cases hm : 1 < m
    · obtain ⟨i, hi, hlo, hhi⟩ := σ.exists_mem_knot_interval hm (r 0)
      obtain ⟨lam, _, _, hfeq⟩ := σ.segment_affine i hi (r 0) hlo hhi
      refine ⟨⟨i, Nat.lt_of_succ_lt hi⟩, ?_⟩
      simp only [hi, ↓reduceDIte]
      have hmem1 : σ.vertex ⟨i, Nat.lt_of_succ_lt hi⟩ ∈
          affineSpan ℝ ({σ.vertex ⟨i, Nat.lt_of_succ_lt hi⟩, σ.vertex ⟨i + 1, hi⟩} :
            Set (EuclideanSpace ℝ (Fin d))) :=
        subset_affineSpan ℝ _ (by simp)
      have hmem2 : σ.vertex ⟨i + 1, hi⟩ ∈
          affineSpan ℝ ({σ.vertex ⟨i, Nat.lt_of_succ_lt hi⟩, σ.vertex ⟨i + 1, hi⟩} :
            Set (EuclideanSpace ℝ (Fin d))) :=
        subset_affineSpan ℝ _ (by simp)
      have hcomb : (1 - lam) • σ.vertex ⟨i, Nat.lt_of_succ_lt hi⟩ + lam • σ.vertex ⟨i + 1, hi⟩ =
          AffineMap.lineMap (σ.vertex ⟨i, Nat.lt_of_succ_lt hi⟩) (σ.vertex ⟨i + 1, hi⟩) lam := by
        rw [AffineMap.lineMap_apply_module]
      rw [hfeq]
      change (1 - lam) • σ.vertex ⟨i, Nat.lt_of_succ_lt hi⟩ + lam • σ.vertex ⟨i + 1, hi⟩ ∈ _
      rw [hcomb]
      exact AffineMap.lineMap_mem lam hmem1 hmem2
    · have hm1 : m = 1 := by have := σ.pos_complexity; omega
      refine ⟨⟨0, σ.pos_complexity⟩, ?_⟩
      have hnot : ¬ (0 + 1 < m) := by omega
      simp only [hnot, ↓reduceDIte]
      rw [σ.const_of_one hm1 (r 0)]
      exact subset_affineSpan ℝ _ (by simp [PolygonalCurve.vertex])

/-- The linear subspace of `ℝ^d` spanned by an affine subspace `A`. -/
@[nolint defsWithUnderscore]
noncomputable def affineLinearSpan {d : ℕ} (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ (A : Set (EuclideanSpace ℝ (Fin d)))

theorem mem_affineLinearSpan_of_mem {d : ℕ} {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ A) : p ∈ affineLinearSpan A :=
  Submodule.subset_span hp

/-- An affine subspace of direction dimension `≤ γ` spans a linear subspace of dimension
`≤ γ + 1` (Section 4.1, `main.tex:376`). -/
theorem finrank_affineLinearSpan_le {d : ℕ} (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    Module.finrank ℝ (affineLinearSpan A) ≤ Module.finrank ℝ A.direction + 1 := by
  rcases Set.eq_empty_or_nonempty (A : Set (EuclideanSpace ℝ (Fin d))) with hA | ⟨p₀, hp₀⟩
  · rw [affineLinearSpan, hA, Submodule.span_empty, finrank_bot]
    exact Nat.zero_le _
  · let L₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      LinearMap.range (LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin d)) p₀)
    have hL₀ : Module.finrank ℝ L₀ ≤ 1 :=
      (LinearMap.finrank_range_le _).trans_eq (Module.finrank_self ℝ)
    have hle : affineLinearSpan A ≤ L₀ ⊔ A.direction := by
      rw [affineLinearSpan, Submodule.span_le]
      intro p hp
      have hdiff : p - p₀ ∈ A.direction := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hp hp₀
      have hp₀_mem : p₀ ∈ L₀ := ⟨1, by simp⟩
      have heq : p = p₀ + (p - p₀) := by abel
      rw [heq]
      exact Submodule.add_mem_sup hp₀_mem hdiff
    have hsup : Module.finrank ℝ (L₀ ⊔ A.direction : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ≤
        Module.finrank ℝ L₀ + Module.finrank ℝ A.direction := by
      have := Submodule.finrank_sup_add_finrank_inf_eq L₀ A.direction
      omega
    calc Module.finrank ℝ (affineLinearSpan A)
        ≤ Module.finrank ℝ (L₀ ⊔ A.direction : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
          Submodule.finrank_mono hle
      _ ≤ Module.finrank ℝ L₀ + Module.finrank ℝ A.direction := hsup
      _ ≤ 1 + Module.finrank ℝ A.direction := Nat.add_le_add_right hL₀ _
      _ = Module.finrank ℝ A.direction + 1 := Nat.add_comm _ _

/-- The linear subspace containing all difference vectors `p - q` with `p ∈ pieceAff a` of `σ`
and `q ∈ pieceAff b` of `τ`. -/
@[nolint defsWithUnderscore]
noncomputable def piecePairSubspace {d γ m : ℕ} (σ τ : PiecewiseLinearSurface d γ m) (a b : Fin m) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  affineLinearSpan (σ.pieceAff a) ⊔ affineLinearSpan (τ.pieceAff b)

/-- Each pairwise-piece linear subspace `piecePairSubspace σ τ a b` has dimension at most
`2 * (γ + 1)` (Section 4.1, `main.tex:376-378`). -/
theorem finrank_piecePairSubspace_le {d γ m : ℕ}
    (σ τ : PiecewiseLinearSurface d γ m) (a b : Fin m) :
    Module.finrank ℝ (piecePairSubspace σ τ a b) ≤ 2 * (γ + 1) := by
  have ha : Module.finrank ℝ (affineLinearSpan (σ.pieceAff a)) ≤ γ + 1 :=
    (finrank_affineLinearSpan_le _).trans (Nat.add_le_add_right (σ.pieceAff_finrank a) 1)
  have hb : Module.finrank ℝ (affineLinearSpan (τ.pieceAff b)) ≤ γ + 1 :=
    (finrank_affineLinearSpan_le _).trans (Nat.add_le_add_right (τ.pieceAff_finrank b) 1)
  have hsup : Module.finrank ℝ (piecePairSubspace σ τ a b) ≤
      Module.finrank ℝ (affineLinearSpan (σ.pieceAff a)) +
        Module.finrank ℝ (affineLinearSpan (τ.pieceAff b)) := by
    have := Submodule.finrank_sup_add_finrank_inf_eq
      (affineLinearSpan (σ.pieceAff a)) (affineLinearSpan (τ.pieceAff b))
    exact Nat.le_of_add_right_le this.le
  omega

/-- Every difference vector `σ(r) - τ(s)` between points on two `γ`-dimensional piecewise linear
surfaces with `m` pieces lies in `piecePairSubspace σ τ a b` for some `a, b : Fin m`. -/
theorem surface_sub_mem_piecePairSubspace {d γ m : ℕ}
    (σ τ : PiecewiseLinearSurface d γ m) (r s : Fin γ → unitInterval) :
    ∃ a b : Fin m, σ.toFun r - τ.toFun s ∈ piecePairSubspace σ τ a b := by
  have hr := σ.range_subset_pieces ⟨r, rfl⟩
  have hs := τ.range_subset_pieces ⟨s, rfl⟩
  simp only [Set.mem_iUnion, SetLike.mem_coe] at hr hs
  obtain ⟨a, ha⟩ := hr
  obtain ⟨b, hb⟩ := hs
  refine ⟨a, b, ?_⟩
  have hp : σ.toFun r ∈ piecePairSubspace σ τ a b :=
    Submodule.mem_sup_left (mem_affineLinearSpan_of_mem ha)
  have hq : τ.toFun s ∈ piecePairSubspace σ τ a b :=
    Submodule.mem_sup_right (mem_affineLinearSpan_of_mem hb)
  exact Submodule.sub_mem _ hp hq

/-! ### Carathéodory representation on a `γ`-dimensional affine subspace (Section 4.1) -/

/-- **Carathéodory representation on a `γ`-dimensional affine subspace** (`main.tex:368`):
every point `p` in the convex hull of a vertex set `V` contained in a `γ`-dimensional affine
subspace `A` is a convex combination of at most `γ + 1` vertices in `V`. -/
theorem caratheodory_affineSubspace_representation {d γ : ℕ}
    {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hdim : Module.finrank ℝ A.direction ≤ γ)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hVA : V ⊆ (A : Set (EuclideanSpace ℝ (Fin d))))
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ convexHull ℝ V) :
    ∃ (T : Finset (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d) → ℝ),
      (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ V ∧
      T.card ≤ γ + 1 ∧
      (∀ v ∈ T, 0 ≤ w v) ∧
      (∑ v ∈ T, w v = 1) ∧
      (∑ v ∈ T, w v • v = p) := by
  classical
  rw [convexHull_eq_union] at hp
  simp only [Set.mem_iUnion] at hp
  obtain ⟨T, hTV, hind, hpT⟩ := hp
  have hcard : T.card ≤ γ + 1 := by
    have hle1 : Fintype.card T ≤
        Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : T → EuclideanSpace ℝ (Fin d)))) + 1 :=
      hind.card_le_finrank_succ
    have hrange : Set.range ((↑) : T → EuclideanSpace ℝ (Fin d)) ⊆
        (A : Set (EuclideanSpace ℝ (Fin d))) := by
      rintro _ ⟨x, rfl⟩
      exact hVA (hTV x.2)
    have hvspan : vectorSpan ℝ (Set.range ((↑) : T → EuclideanSpace ℝ (Fin d))) ≤ A.direction := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact AffineSubspace.vsub_mem_direction (hrange hx) (hrange hy)
    have hfin : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : T → EuclideanSpace ℝ (Fin d)))) ≤
        γ :=
      (Submodule.finrank_mono hvspan).trans hdim
    simpa only [Fintype.card_coe] using hle1.trans (Nat.add_le_add_right hfin 1)
  rw [Finset.convexHull_eq] at hpT
  obtain ⟨w, hw0, hw1, hwp⟩ := hpT
  refine ⟨T, w, hTV, hcard, hw0, hw1, ?_⟩
  rw [Finset.centerMass_eq_of_sum_1 T id hw1] at hwp
  exact hwp

end Papers.arxiv_2607_03112
