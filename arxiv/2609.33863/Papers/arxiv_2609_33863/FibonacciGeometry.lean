module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykhailo Koreshkov, Maryna Nesterenko,
   "Interactive Torus Parametrization of the One-Dimensional Fibonacci Quasicrystal",
   arXiv:2609.33863, https://arxiv.org/abs/2609.33863. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Geometry and Coordinate Transform of the 1D Fibonacci Quasicrystal

This module formalizes the Euclidean cut-and-project geometry of the one-dimensional Fibonacci
quasicrystal on `EuclideanSpace ℝ (Fin 2)` from `main.tex`
(Sections 2 and 4): the metallic-mean family, the orthogonal physical and internal basis vectors
`fibPhysVec` and `fibIntVec`, the explicit coordinate isomorphism between torus coordinates
`(x, y)` and `(u, v)`, the Voronoi projection window `fibWindow`, the planar integer lattice
`fibLattice`, the two-tile staircase dichotomy with symbolic `ab`-word generation, and the exact
characterization of boundary lattice hits at the singular parameter `(1/2, 1/2)`.

## Main declarations

- `metallicMean`, `metallicMean_one`, `metallicMean_pos`, `metallicMean_sq`,
  `irrational_metallicMean`, `irrational_inv_goldenRatio`: metallic-mean parameters and
  irrationality of `Real.goldenRatio⁻¹`.
- `fibPhysVec`, `fibIntVec`, `inner_fibPhysVec_fibIntVec`, `norm_sq_fibPhysVec`,
  `norm_sq_fibIntVec`, `one_add_inv_goldenRatio_sq`, `norm_sq_fibPhysVec_pos`: orthogonal basis
  along the physical and internal lines.
- `uvToXY`, `xyToUV`, `uvToXY_ofLp_zero`, `uvToXY_ofLp_one`, `xyToUV_fst`, `xyToUV_snd`,
  `xyToUV_uvToXY`, `uvToXY_xyToUV`, `fibCoordEquiv`: explicit coordinate transformation and
  continuous linear equivalence `(ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)`.
- `fibPhysSubspace`, `fibIntSubspace`, `fibIntSubspace_eq_orthogonal`, `unitInfCube`, `fibWindow`,
  `mem_fibWindow_iff`, `neg_fibWindow_eq`, `isOpen_fibWindow`, `bornology_isBounded_fibWindow`,
  `nonempty_interior_fibWindow`, `frontier_fibWindow`, `volume_frontier_fibWindow`: subspaces,
  projections, and regularity of the symmetric Voronoi window.
- `fibLattice`, `instIsZLatticeFibLattice`, `injective_starProjection_fibPhysSubspace_fibLattice`,
  `denseRange_starProjection_fibIntSubspace_fibLattice`, `fibLattice_disjoint_frontier_fibWindow`:
  cut-and-project regularity properties of `ℤ²`.
- `inHalfOpenStrip`, `fib_staircase_next_step`, `fibTileAt`, `fibStepSeq`, `fibStepSeqUV`,
  `fibStepSeqUV_eq`, `fibTileAt_zero_ne_half`, `fibStepSeq_zero_ne_half`,
  `fib_half_half_boundary_iff`: two-tile staircase, `u`-translation invariance vs. `v`-sensitivity,
  and boundary characterization at `(1/2, 1/2)`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`\label{sec:fibonacci}`, lines 229–265): metallic means, `fibPhysVec`, `fibIntVec`,
  Voronoi window `fibWindow`, lattice `fibLattice`, two-tile staircase.
- Section 4 (`\label{sec:software}`, lines 362, 378–401, 450–464): Eq. `\label{eq:coord_transform}`
  (`uvToXY`, `xyToUV`, `fibCoordEquiv`), `u`-invariance vs. `v`-sensitivity (`fig:fibonacci-phys`,
  `fig:fibonacci-int`), and the singular point `(1/2, 1/2)` (`fig:fibonacci-interface`).

## Formalization Notes

- `main.tex` line 382 states `\|e_{\mathrm{phys}}\|^2 = \|e_{\mathrm{int}}\|^2 = 1 + \tau^{-2} =
  2 + \tau^{-1}`. Because `\tau^2 = \tau + 1` implies `\tau^{-2} = 1 - \tau^{-1}`, the exact value
  is `1 + \tau^{-2} = 2 - \tau^{-1} ≠ 2 + \tau^{-1}` (`one_add_inv_goldenRatio_sq` and
  `one_add_inv_goldenRatio_sq_ne_two_add`).
-/

@[expose] public section

open Filter MeasureTheory Module Set Submodule
open scoped InnerProductSpace Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2609_33863

/-! ### Generalized metallic means and the golden ratio -/

/-- The generalized metallic mean `((m : ℝ) + √((m : ℝ) ^ 2 + 4)) / 2`, the positive root of
`x ^ 2 = m * x + 1`. -/
noncomputable def metallicMean (m : ℕ) : ℝ :=
  ((m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 4)) / 2

/-- At `m = 1`, the metallic mean equals the golden ratio `Real.goldenRatio`. -/
@[simp]
theorem metallicMean_one : metallicMean 1 = Real.goldenRatio := by
  rw [metallicMean, Real.goldenRatio]; norm_num

/-- Every metallic mean `metallicMean m` is strictly positive. -/
theorem metallicMean_pos (m : ℕ) : 0 < metallicMean m := by
  have hsq : 0 < Real.sqrt ((m : ℝ) ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  rw [metallicMean]; linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Each metallic mean satisfies the characteristic quadratic equation `x ^ 2 = m * x + 1`. -/
theorem metallicMean_sq (m : ℕ) : metallicMean m ^ 2 = (m : ℝ) * metallicMean m + 1 := by
  rw [metallicMean]
  have hsq : Real.sqrt ((m : ℝ) ^ 2 + 4) ^ 2 = (m : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  linear_combination hsq / 4

/-- For every `m ≥ 1`, `metallicMean m` is irrational. -/
theorem irrational_metallicMean {m : ℕ} (hm : 1 ≤ m) : Irrational (metallicMean m) := by
  have hnsq : ¬ IsSquare (m ^ 2 + 4) := by
    rintro ⟨k, hk⟩
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rcases le_or_gt k 2 with hk2 | hk3 <;> [interval_cases k <;> omega; nlinarith]
    · have hk_gt : m < k := by nlinarith
      have hk_lt : k < m + 1 := by nlinarith
      omega
  have hirr : Irrational (Real.sqrt ((m ^ 2 + 4 : ℕ) : ℝ)) :=
    irrational_sqrt_natCast_iff.2 hnsq
  convert (hirr.ratCast_add (m : ℚ)).ratCast_mul
    (show (1 / 2 : ℚ) ≠ 0 by norm_num) using 1
  rw [metallicMean]; push_cast; ring

/-- The inverse golden ratio `Real.goldenRatio⁻¹` is irrational. -/
theorem irrational_inv_goldenRatio : Irrational Real.goldenRatio⁻¹ :=
  Real.goldenRatio_irrational.inv
/-- `Real.goldenRatio⁻¹` is strictly positive. -/
theorem inv_goldenRatio_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.2 Real.goldenRatio_pos
/-- `Real.goldenRatio⁻¹` is strictly less than `1`. -/
theorem inv_goldenRatio_lt_one : Real.goldenRatio⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

private lemma int_add_int_mul_inv_goldenRatio_eq_zero {a b : ℤ}
    (h : (a : ℝ) + (b : ℝ) * Real.goldenRatio⁻¹ = 0) : a = 0 ∧ b = 0 := by
  set τi : ℝ := Real.goldenRatio⁻¹
  have hirr : Irrational τi := irrational_inv_goldenRatio
  have hb : b = 0 := by
    by_contra hb0
    have hrat : (((-a : ℚ) / (b : ℚ) : ℚ) : ℝ) = τi := by
      push_cast; have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.2 hb0
      field_simp [hbR]; linarith
    exact hirr.ne_rat (-a / b : ℚ) hrat.symm
  subst hb; exact ⟨by simpa using h, rfl⟩

private lemma inner_fin2_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]

/-! ### Orthogonal basis vectors in `EuclideanSpace ℝ (Fin 2)` -/

/-- Basis vector `e_phys = (1, τ⁻¹)` spanning the physical line. -/
noncomputable def fibPhysVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, Real.goldenRatio⁻¹]
/-- Basis vector `e_int = (-τ⁻¹, 1)` spanning the orthogonal internal line. -/
noncomputable def fibIntVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.goldenRatio⁻¹, 1]

/-- First coordinate of `fibPhysVec`. -/
@[simp] theorem fibPhysVec_ofLp_zero : fibPhysVec.ofLp 0 = 1 := rfl
/-- Second coordinate of `fibPhysVec`. -/
@[simp] theorem fibPhysVec_ofLp_one : fibPhysVec.ofLp 1 = Real.goldenRatio⁻¹ := rfl
/-- First coordinate of `fibIntVec`. -/
@[simp] theorem fibIntVec_ofLp_zero : fibIntVec.ofLp 0 = -Real.goldenRatio⁻¹ := rfl
/-- Second coordinate of `fibIntVec`. -/
@[simp] theorem fibIntVec_ofLp_one : fibIntVec.ofLp 1 = 1 := rfl

/-- `fibPhysVec` and `fibIntVec` are orthogonal in `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_fibPhysVec_fibIntVec : ⟪fibPhysVec, fibIntVec⟫_ℝ = 0 := by
  rw [inner_fin2_eq]; simp

/-- Squared Euclidean norm of `fibPhysVec`. -/
theorem norm_sq_fibPhysVec : ‖fibPhysVec‖ ^ 2 = 1 + Real.goldenRatio⁻¹ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hpos : 0 ≤ 1 + Real.sqrt 5 := by positivity
  simp [Real.norm_eq_abs, abs_of_nonneg hpos]

/-- Squared Euclidean norm of `fibIntVec`. -/
theorem norm_sq_fibIntVec : ‖fibIntVec‖ ^ 2 = 1 + Real.goldenRatio⁻¹ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hpos : 0 ≤ 1 + Real.sqrt 5 := by positivity
  simp [Real.norm_eq_abs, abs_of_nonneg hpos]; ring

/-- Exact value `1 + τ⁻² = 2 - τ⁻¹` (correcting the sign in the source text). -/
theorem one_add_inv_goldenRatio_sq : 1 + Real.goldenRatio⁻¹ ^ 2 = 2 - Real.goldenRatio⁻¹ := by
  rw [Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq]; ring

/-- Discrepancy witness: `1 + τ⁻² ≠ 2 + τ⁻¹` since `τ⁻¹ > 0`. -/
theorem one_add_inv_goldenRatio_sq_ne_two_add :
    1 + Real.goldenRatio⁻¹ ^ 2 ≠ 2 + Real.goldenRatio⁻¹ := by
  rw [one_add_inv_goldenRatio_sq]; linarith [inv_goldenRatio_pos]

/-- Strict positivity of `‖fibPhysVec‖ ^ 2`. -/
theorem norm_sq_fibPhysVec_pos : 0 < ‖fibPhysVec‖ ^ 2 := by rw [norm_sq_fibPhysVec]; positivity
/-- Strict positivity of `‖fibIntVec‖ ^ 2`. -/
theorem norm_sq_fibIntVec_pos : 0 < ‖fibIntVec‖ ^ 2 := by rw [norm_sq_fibIntVec]; positivity

/-- `fibPhysVec` is nonzero. -/
theorem fibPhysVec_ne_zero : fibPhysVec ≠ 0 := by
  intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; simp at h0
/-- `fibIntVec` is nonzero. -/
theorem fibIntVec_ne_zero : fibIntVec ≠ 0 := by
  intro h; have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h; simp at h1

/-! ### Explicit coordinate transformation `(u, v) ↔ (x, y)` -/

/-- Map from `(u, v)` to ambient coordinates `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def uvToXY (u v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (u / ‖fibPhysVec‖ ^ 2) • fibPhysVec + (v / ‖fibIntVec‖ ^ 2) • fibIntVec

/-- Map from ambient coordinates `p = (x, y)` to projection coordinates `(u, v)`. -/
noncomputable def xyToUV (p : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (⟪p, fibPhysVec⟫_ℝ, ⟪p, fibIntVec⟫_ℝ)

/-- Explicit first coordinate of `uvToXY u v`. -/
theorem uvToXY_ofLp_zero (u v : ℝ) :
    (uvToXY u v).ofLp 0 = (1 / (1 + Real.goldenRatio⁻¹ ^ 2)) * (u - Real.goldenRatio⁻¹ * v) := by
  rw [uvToXY, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    fibPhysVec_ofLp_zero, fibIntVec_ofLp_zero, norm_sq_fibPhysVec, norm_sq_fibIntVec]; ring

/-- Explicit second coordinate of `uvToXY u v`. -/
theorem uvToXY_ofLp_one (u v : ℝ) :
    (uvToXY u v).ofLp 1 = (1 / (1 + Real.goldenRatio⁻¹ ^ 2)) * (Real.goldenRatio⁻¹ * u + v) := by
  rw [uvToXY, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    fibPhysVec_ofLp_one, fibIntVec_ofLp_one, norm_sq_fibPhysVec, norm_sq_fibIntVec]; ring

/-- Explicit first component `u = x + τ⁻¹ y` of `xyToUV p`. -/
theorem xyToUV_fst (p : EuclideanSpace ℝ (Fin 2)) :
    (xyToUV p).1 = p.ofLp 0 + Real.goldenRatio⁻¹ * p.ofLp 1 := by
  change ⟪p, fibPhysVec⟫_ℝ = _; rw [inner_fin2_eq, fibPhysVec_ofLp_zero, fibPhysVec_ofLp_one]; ring

/-- Explicit second component `v = -τ⁻¹ x + y` of `xyToUV p`. -/
theorem xyToUV_snd (p : EuclideanSpace ℝ (Fin 2)) :
    (xyToUV p).2 = -Real.goldenRatio⁻¹ * p.ofLp 0 + p.ofLp 1 := by
  change ⟪p, fibIntVec⟫_ℝ = _; rw [inner_fin2_eq, fibIntVec_ofLp_zero, fibIntVec_ofLp_one]; ring

/-- `xyToUV` is a left inverse to `uvToXY`. -/
@[simp]
theorem xyToUV_uvToXY (u v : ℝ) : xyToUV (uvToXY u v) = (u, v) := by
  have hne : (1 + Real.goldenRatio⁻¹ ^ 2 : ℝ) ≠ 0 := by positivity
  ext
  · rw [xyToUV_fst, uvToXY_ofLp_zero, uvToXY_ofLp_one]; field_simp [hne]; ring
  · rw [xyToUV_snd, uvToXY_ofLp_zero, uvToXY_ofLp_one]; field_simp [hne]; ring

/-- `uvToXY` is a left inverse to `xyToUV`. -/
@[simp]
theorem uvToXY_xyToUV (p : EuclideanSpace ℝ (Fin 2)) :
    uvToXY (xyToUV p).1 (xyToUV p).2 = p := by
  have hne : (1 + Real.goldenRatio⁻¹ ^ 2 : ℝ) ≠ 0 := by positivity
  ext i; fin_cases i
  · change (uvToXY (xyToUV p).1 (xyToUV p).2).ofLp 0 = p.ofLp 0
    rw [uvToXY_ofLp_zero, xyToUV_fst, xyToUV_snd]; field_simp [hne]; ring
  · change (uvToXY (xyToUV p).1 (xyToUV p).2).ofLp 1 = p.ofLp 1
    rw [uvToXY_ofLp_one, xyToUV_fst, xyToUV_snd]; field_simp [hne]; ring

/-- Continuous linear equivalence `(ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)` realizing the
coordinate change between `(u, v)` and `(x, y)`. -/
noncomputable def fibCoordEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ({ toFun := fun uv ↦ uvToXY uv.1 uv.2
     invFun := xyToUV
     left_inv := fun uv ↦ xyToUV_uvToXY uv.1 uv.2
     right_inv := uvToXY_xyToUV
     map_add' := fun a b ↦ by
       simp only [uvToXY, Prod.fst_add, Prod.snd_add, add_div, add_smul]; abel
     map_smul' := fun c a ↦ by
       simp only [uvToXY, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
         mul_div_assoc, smul_add, smul_smul] } :
    (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toContinuousLinearEquiv

/-- Forward evaluation of `fibCoordEquiv`. -/
@[simp] theorem fibCoordEquiv_apply (uv : ℝ × ℝ) : fibCoordEquiv uv = uvToXY uv.1 uv.2 := rfl
/-- Inverse evaluation of `fibCoordEquiv`. -/
@[simp] theorem fibCoordEquiv_symm_apply (p : EuclideanSpace ℝ (Fin 2)) :
    fibCoordEquiv.symm p = xyToUV p := rfl

/-! ### Physical and internal subspaces, Voronoi window, and `ℤ²` lattice -/

/-- The 1D physical subspace `ℝ ⋅ fibPhysVec ⊂ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fibPhysSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ {fibPhysVec}
/-- The 1D internal subspace `ℝ ⋅ fibIntVec ⊂ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fibIntSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ {fibIntVec}

/-- The internal subspace is the orthogonal complement of the physical subspace. -/
theorem fibIntSubspace_eq_orthogonal : fibIntSubspace = fibPhysSubspaceᗮ := by
  have hle : fibIntSubspace ≤ fibPhysSubspaceᗮ := by
    rw [fibIntSubspace, Submodule.span_le, Set.singleton_subset_iff]
    intro u hu; rcases Submodule.mem_span_singleton.1 hu with ⟨t, rfl⟩
    rw [inner_smul_left, inner_fibPhysVec_fibIntVec, mul_zero]
  have hfin_phys : Module.finrank ℝ fibPhysSubspace = 1 := finrank_span_singleton fibPhysVec_ne_zero
  have hfin_int : Module.finrank ℝ fibIntSubspace = 1 := finrank_span_singleton fibIntVec_ne_zero
  have hsum := Submodule.finrank_add_finrank_orthogonal fibPhysSubspace
  have hfin_amb : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

private lemma starProjection_span_singleton {v x : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    (Submodule.span ℝ {v}).starProjection x = (⟪x, v⟫_ℝ / ‖v‖ ^ 2) • v := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) fun w hw ↦ ?_
  rcases Submodule.mem_span_singleton.1 hw with ⟨t, rfl⟩
  rw [inner_sub_left, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  have hne : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  field_simp [hne]; ring

/-- Explicit formula for orthogonal projection onto `fibPhysSubspace`. -/
theorem starProjection_fibPhysSubspace_apply (x : EuclideanSpace ℝ (Fin 2)) :
    fibPhysSubspace.starProjection x = (⟪x, fibPhysVec⟫_ℝ / ‖fibPhysVec‖ ^ 2) • fibPhysVec :=
  starProjection_span_singleton fibPhysVec_ne_zero

/-- Explicit formula for orthogonal projection onto `fibIntSubspace`. -/
theorem starProjection_fibIntSubspace_apply (x : EuclideanSpace ℝ (Fin 2)) :
    fibIntSubspace.starProjection x = (⟪x, fibIntVec⟫_ℝ / ‖fibIntVec‖ ^ 2) • fibIntVec :=
  starProjection_span_singleton fibIntVec_ne_zero

/-- Inner product with `fibIntVec` is preserved by orthogonal projection onto `fibIntSubspace`. -/
theorem inner_orthogonalProjectionOnto_fibIntSubspace (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪(fibIntSubspace.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin 2)), fibIntVec⟫_ℝ =
      ⟪x, fibIntVec⟫_ℝ := by
  rw [Submodule.coe_orthogonalProjectionOnto_apply, starProjection_fibIntSubspace_apply,
    inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  have hne : ‖fibIntVec‖ ≠ 0 := norm_ne_zero_iff.2 fibIntVec_ne_zero
  field_simp [hne]

/-- The open Voronoi cell `{x ∈ ℝ² | ‖x‖_∞ < 1/2}` of the origin in `ℤ²`. -/
def unitInfCube : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, |x.ofLp i| < 1 / 2}

/-- The Fibonacci quasicrystal window `W = π_int(unitInfCube)` inside `fibIntSubspace`. -/
noncomputable def fibWindow : Set fibIntSubspace :=
  fibIntSubspace.orthogonalProjectionOnto '' unitInfCube

private noncomputable def fibIntCoordEquiv : fibIntSubspace ≃L[ℝ] ℝ :=
  ({ toFun := fun w ↦ ⟪(w : EuclideanSpace ℝ (Fin 2)), fibIntVec⟫_ℝ
     invFun := fun t ↦
       ⟨(t / ‖fibIntVec‖ ^ 2) • fibIntVec, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
     left_inv := fun w ↦ by
       obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 w.2; ext i
       have hne : ‖fibIntVec‖ ^ 2 ≠ 0 := norm_sq_fibIntVec_pos.ne'
       have hinner : ⟪(w : EuclideanSpace ℝ (Fin 2)), fibIntVec⟫_ℝ = t * ‖fibIntVec‖ ^ 2 := by
         rw [← ht, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
       dsimp only; rw [hinner, mul_div_cancel_right₀ _ hne, ht]
     right_inv := fun t ↦ by
       have hne : ‖fibIntVec‖ ≠ 0 := norm_ne_zero_iff.2 fibIntVec_ne_zero
       simp only [inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
       field_simp [hne]
     map_add' := fun w₁ w₂ ↦ by simp [inner_add_left]
     map_smul' := fun c w ↦ by simp [inner_smul_left] } :
    fibIntSubspace ≃ₗ[ℝ] ℝ).toContinuousLinearEquiv

private lemma fibIntCoordEquiv_apply (w : fibIntSubspace) :
    fibIntCoordEquiv w = ⟪(w : EuclideanSpace ℝ (Fin 2)), fibIntVec⟫_ℝ := rfl

/-- Membership characterization of the Fibonacci window `fibWindow`. -/
@[simp, grind =]
theorem mem_fibWindow_iff (w : fibIntSubspace) :
    w ∈ fibWindow ↔
      |⟪(w : EuclideanSpace ℝ (Fin 2)), fibIntVec⟫_ℝ| < (1 + Real.goldenRatio⁻¹) / 2 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [inner_orthogonalProjectionOnto_fibIntSubspace, inner_fin2_eq, fibIntVec_ofLp_zero,
      fibIntVec_ofLp_one, mul_one]
    have hx0 : |x.ofLp 0| < 1 / 2 := hx 0
    have hx1 : |x.ofLp 1| < 1 / 2 := hx 1
    have hτ : 0 < Real.goldenRatio⁻¹ := inv_goldenRatio_pos
    calc |x.ofLp 0 * -Real.goldenRatio⁻¹ + x.ofLp 1|
        ≤ |x.ofLp 0 * -Real.goldenRatio⁻¹| + |x.ofLp 1| := abs_add_le _ _
      _ = |x.ofLp 0| * Real.goldenRatio⁻¹ + |x.ofLp 1| := by
          rw [abs_mul, abs_neg, abs_of_pos hτ]
      _ < (1 / 2) * Real.goldenRatio⁻¹ + 1 / 2 := by nlinarith
      _ = (1 + Real.goldenRatio⁻¹) / 2 := by ring
  · intro hw
    set v : ℝ := ⟪(w : EuclideanSpace ℝ (Fin 2)), fibIntVec⟫_ℝ
    have hden : 0 < 1 + Real.goldenRatio⁻¹ := by linarith [inv_goldenRatio_pos]
    let x : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![-v / (1 + Real.goldenRatio⁻¹), v / (1 + Real.goldenRatio⁻¹)]
    refine ⟨x, fun i ↦ ?_, fibIntCoordEquiv.injective ?_⟩
    · fin_cases i
      · change |-v / (1 + Real.goldenRatio⁻¹)| < 1 / 2
        rw [neg_div, abs_neg, abs_div, abs_of_pos hden, div_lt_iff₀ hden]; linarith
      · change |v / (1 + Real.goldenRatio⁻¹)| < 1 / 2
        rw [abs_div, abs_of_pos hden, div_lt_iff₀ hden]; linarith
    · rw [fibIntCoordEquiv_apply, inner_orthogonalProjectionOnto_fibIntSubspace, inner_fin2_eq,
        fibIntVec_ofLp_zero, fibIntVec_ofLp_one]
      have hne : (1 + Real.goldenRatio⁻¹ : ℝ) ≠ 0 := hden.ne'
      change (-v / (1 + Real.goldenRatio⁻¹)) * -Real.goldenRatio⁻¹ +
        (v / (1 + Real.goldenRatio⁻¹)) * 1 = v
      field_simp [hne]; ring

/-- The Fibonacci window `fibWindow` is symmetric about the origin. -/
theorem neg_fibWindow_eq : -fibWindow = fibWindow := by ext w; simp [Set.mem_neg]

private lemma fibWindow_eq_preimage :
    fibWindow = fibIntCoordEquiv ⁻¹'
      Set.Ioo (-((1 + Real.goldenRatio⁻¹) / 2)) ((1 + Real.goldenRatio⁻¹) / 2) := by
  ext w; rw [mem_fibWindow_iff, Set.mem_preimage, Set.mem_Ioo, fibIntCoordEquiv_apply, abs_lt]

/-- `fibWindow` is open in `fibIntSubspace`. -/
theorem isOpen_fibWindow : IsOpen fibWindow := by
  rw [fibWindow_eq_preimage]; exact isOpen_Ioo.preimage fibIntCoordEquiv.continuous

/-- `fibWindow` is bounded in `fibIntSubspace`. -/
theorem bornology_isBounded_fibWindow : Bornology.IsBounded fibWindow := by
  rw [fibWindow_eq_preimage]
  have hb := Metric.isBounded_Ioo (-((1 + Real.goldenRatio⁻¹) / 2)) ((1 + Real.goldenRatio⁻¹) / 2)
  have himg : fibIntCoordEquiv ⁻¹'
      Set.Ioo (-((1 + Real.goldenRatio⁻¹) / 2)) ((1 + Real.goldenRatio⁻¹) / 2) =
      fibIntCoordEquiv.symm ''
        Set.Ioo (-((1 + Real.goldenRatio⁻¹) / 2)) ((1 + Real.goldenRatio⁻¹) / 2) := by
    ext w; simp [Set.mem_image, fibIntCoordEquiv.symm_apply_eq]
  rw [himg]; exact fibIntCoordEquiv.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hb

/-- `fibWindow` has nonempty interior in `fibIntSubspace`. -/
theorem nonempty_interior_fibWindow : (interior fibWindow).Nonempty := by
  rw [isOpen_fibWindow.interior_eq]
  refine ⟨0, (mem_fibWindow_iff 0).2 ?_⟩
  simp only [Submodule.coe_zero, inner_zero_left, abs_zero]; linarith [inv_goldenRatio_pos]

private lemma frontier_fibWindow_eq_preimage :
    frontier fibWindow = fibIntCoordEquiv ⁻¹'
      {-((1 + Real.goldenRatio⁻¹) / 2), (1 + Real.goldenRatio⁻¹) / 2} := by
  have hr : -((1 + Real.goldenRatio⁻¹) / 2) < (1 + Real.goldenRatio⁻¹) / 2 := by
    linarith [inv_goldenRatio_pos]
  rw [fibWindow_eq_preimage]
  change frontier (fibIntCoordEquiv.toHomeomorph ⁻¹' _) = fibIntCoordEquiv.toHomeomorph ⁻¹' _
  rw [← fibIntCoordEquiv.toHomeomorph.preimage_frontier, frontier_Ioo hr]

/-- Explicit description of the topological frontier of `fibWindow` in `fibIntSubspace`. -/
theorem frontier_fibWindow :
    frontier fibWindow =
      {w : fibIntSubspace |
        |⟪(w : EuclideanSpace ℝ (Fin 2)), fibIntVec⟫_ℝ| = (1 + Real.goldenRatio⁻¹) / 2} := by
  rw [frontier_fibWindow_eq_preimage]
  ext w
  simp only [Set.mem_preimage, fibIntCoordEquiv_apply, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_ofPred_eq, abs_eq
      (show (0 : ℝ) ≤ (1 + Real.goldenRatio⁻¹) / 2 by linarith [inv_goldenRatio_pos]),
    or_comm, eq_comm]

/-- The frontier of `fibWindow` has measure zero in `fibIntSubspace`. -/
theorem volume_frontier_fibWindow : MeasureTheory.volume (frontier fibWindow) = 0 := by
  have hfin : (frontier fibWindow).Finite := by
    rw [frontier_fibWindow_eq_preimage]
    exact (by simp : ({-((1 + Real.goldenRatio⁻¹) / 2),
      (1 + Real.goldenRatio⁻¹) / 2} : Set ℝ).Finite).preimage fibIntCoordEquiv.injective.injOn
  have : Nontrivial fibIntSubspace := ⟨⟨⟨fibIntVec, Submodule.subset_span rfl⟩, 0,
    fun h ↦ fibIntVec_ne_zero (congrArg Subtype.val h)⟩⟩
  exact hfin.measure_zero MeasureTheory.volume

/-- The standard square lattice `ℤ² ⊂ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fibLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))

private lemma fibLattice_eq_toBasis :
    fibLattice = Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) := by
  rw [fibLattice, OrthonormalBasis.coe_toBasis]

/-- Discrete topology on `fibLattice`. -/
instance instDiscreteTopologyFibLattice : DiscreteTopology fibLattice := by
  rw [fibLattice_eq_toBasis]; infer_instance

/-- `fibLattice` is a full `ℤ`-lattice in `EuclideanSpace ℝ (Fin 2)`. -/
instance instIsZLatticeFibLattice : IsZLattice ℝ fibLattice := by
  refine ⟨?_⟩; rw [fibLattice_eq_toBasis]
  exact IsZLattice.span_top (K := ℝ)
    (L := Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis))

/-- Explicit integer-coordinate characterization of membership in `fibLattice`. -/
theorem mem_fibLattice_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ fibLattice ↔ ∃ m n : ℤ, x = WithLp.toLp 2 ![(m : ℝ), (n : ℝ)] := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [fibLattice_eq_toBasis, b.mem_span_iff_repr_mem ℤ]
  constructor
  · intro hx; obtain ⟨m, hm⟩ := hx 0; obtain ⟨n, hn⟩ := hx 1; refine ⟨m, n, ?_⟩
    ext i; fin_cases i <;> [simpa [b] using hm.symm; simpa [b] using hn.symm]
  · rintro ⟨m, n, rfl⟩ i; fin_cases i <;> [exact ⟨m, by simp [b]⟩; exact ⟨n, by simp [b]⟩]

/-- The physical projection is injective on `fibLattice`. -/
theorem injective_starProjection_fibPhysSubspace_fibLattice :
    Function.Injective
      (fun x : fibLattice ↦ fibPhysSubspace.starProjection (x : EuclideanSpace ℝ (Fin 2))) := by
  intro x y hxy
  have hsub : fibPhysSubspace.starProjection ((x - y : fibLattice) : EuclideanSpace ℝ (Fin 2)) =
      0 := by simp [hxy]
  obtain ⟨m, n, hmn⟩ := (mem_fibLattice_iff _).1 (x - y).2
  rw [starProjection_fibPhysSubspace_apply, smul_eq_zero] at hsub
  have hzero : ⟪(x - y : fibLattice).1, fibPhysVec⟫_ℝ = 0 := by
    rcases hsub with hdiv | hv
    · exact (div_eq_zero_iff.1 hdiv).resolve_right norm_sq_fibPhysVec_pos.ne'
    · exact absurd hv fibPhysVec_ne_zero
  rw [hmn, inner_fin2_eq, fibPhysVec_ofLp_zero, fibPhysVec_ofLp_one] at hzero
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hzero
  obtain ⟨hm0, hn0⟩ := int_add_int_mul_inv_goldenRatio_eq_zero hzero
  have hdiff : ((x - y : fibLattice) : EuclideanSpace ℝ (Fin 2)) = 0 := by
    rw [hmn, hm0, hn0]; ext i; fin_cases i <;> simp
  exact sub_eq_zero.1 (Subtype.ext hdiff)

/-- The internal projection of `fibLattice` has dense range in `fibIntSubspace`. -/
theorem denseRange_starProjection_fibIntSubspace_fibLattice :
    DenseRange
      (fun x : fibLattice ↦
        fibIntSubspace.orthogonalProjectionOnto (x : EuclideanSpace ℝ (Fin 2))) := by
  have hirr : Irrational ((-Real.goldenRatio⁻¹) / 1) := by
    simpa using irrational_inv_goldenRatio.neg
  have hdenseR := dense_addSubgroupClosure_pair_iff.2 hirr
  have hsub : (AddSubgroup.closure {-Real.goldenRatio⁻¹, 1} : Set ℝ) ⊆
      Set.range (fun x : fibLattice ↦ fibIntCoordEquiv
        (fibIntSubspace.orthogonalProjectionOnto (x : EuclideanSpace ℝ (Fin 2)))) := by
    intro r hr
    have hcls : r ∈ AddSubgroup.zmultiples (-Real.goldenRatio⁻¹) ⊔ AddSubgroup.zmultiples 1 := by
      rw [AddSubgroup.zmultiples_eq_closure, AddSubgroup.zmultiples_eq_closure,
        ← AddSubgroup.closure_union, Set.singleton_union, Set.insert_eq]; exact hr
    rcases AddSubgroup.mem_sup.1 hcls with ⟨a, ha, b, hb, rfl⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 ha
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hb
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(m : ℝ), (n : ℝ)]
    refine ⟨⟨p, (mem_fibLattice_iff p).2 ⟨m, n, rfl⟩⟩, ?_⟩
    dsimp only
    rw [fibIntCoordEquiv_apply, inner_orthogonalProjectionOnto_fibIntSubspace, inner_fin2_eq,
      fibIntVec_ofLp_zero, fibIntVec_ofLp_one]
    simp [p, zsmul_eq_mul]
  have hcomp : fibIntCoordEquiv.symm ∘ (fun x : fibLattice ↦ fibIntCoordEquiv
      (fibIntSubspace.orthogonalProjectionOnto (x : EuclideanSpace ℝ (Fin 2)))) =
      (fun x : fibLattice ↦
        fibIntSubspace.orthogonalProjectionOnto (x : EuclideanSpace ℝ (Fin 2))) := by
    ext x; simp
  rw [← hcomp]
  exact fibIntCoordEquiv.symm.surjective.denseRange.comp (hdenseR.mono hsub)
    fibIntCoordEquiv.symm.continuous

/-- No point of `fibLattice` projects onto the boundary `frontier fibWindow`. -/
theorem fibLattice_disjoint_frontier_fibWindow :
    Disjoint
      (fibIntSubspace.orthogonalProjectionOnto '' (fibLattice : Set (EuclideanSpace ℝ (Fin 2))))
      (frontier fibWindow) := by
  rw [Set.disjoint_left]
  rintro w ⟨x, hxL, rfl⟩ hfr
  rw [frontier_fibWindow, Set.mem_ofPred_eq, inner_orthogonalProjectionOnto_fibIntSubspace] at hfr
  obtain ⟨m, n, rfl⟩ := (mem_fibLattice_iff x).1 hxL
  rw [inner_fin2_eq, fibIntVec_ofLp_zero, fibIntVec_ofLp_one] at hfr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hfr
  have hpos : (0 : ℝ) ≤ (1 + Real.goldenRatio⁻¹) / 2 := by linarith [inv_goldenRatio_pos]
  rcases (abs_eq hpos).1 hfr with hplus | hminus
  · have hq : ((2 * n - 1 : ℤ) : ℝ) + ((-(2 * m + 1) : ℤ) : ℝ) * Real.goldenRatio⁻¹ = 0 := by
      push_cast; linear_combination 2 * hplus
    obtain ⟨_, hm⟩ := int_add_int_mul_inv_goldenRatio_eq_zero hq; omega
  · have hq : ((2 * n + 1 : ℤ) : ℝ) + ((-(2 * m - 1) : ℤ) : ℝ) * Real.goldenRatio⁻¹ = 0 := by
      push_cast; linear_combination 2 * hminus
    obtain ⟨_, hm⟩ := int_add_int_mul_inv_goldenRatio_eq_zero hq; omega

/-! ### Two-tile staircase dichotomy, symbolic `ab`-word, and singular point `(1/2, 1/2)` -/

/-- Membership of `(m, n)` in the half-open strip `[-(1+τ⁻¹)/2, (1+τ⁻¹)/2)` shifted by `v`. -/
def inHalfOpenStrip (v : ℝ) (m n : ℤ) : Prop :=
  -(1 + Real.goldenRatio⁻¹) / 2 ≤ -(m : ℝ) * Real.goldenRatio⁻¹ + (n : ℝ) + v ∧
    -(m : ℝ) * Real.goldenRatio⁻¹ + (n : ℝ) + v < (1 + Real.goldenRatio⁻¹) / 2

/-- Physical projection of a horizontal lattice step `(1, 0)` (long tile `a`). -/
noncomputable def fibStepPhysHoriz : EuclideanSpace ℝ (Fin 2) :=
  fibPhysSubspace.starProjection (WithLp.toLp 2 ![1, 0])
/-- Physical projection of a vertical lattice step `(0, 1)` (short tile `b`). -/
noncomputable def fibStepPhysVert : EuclideanSpace ℝ (Fin 2) :=
  fibPhysSubspace.starProjection (WithLp.toLp 2 ![0, 1])

private lemma norm_starProjection_fibPhysVec (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fibPhysSubspace.starProjection x‖ =
      |⟪x, fibPhysVec⟫_ℝ| / Real.sqrt (1 + Real.goldenRatio⁻¹ ^ 2) := by
  rw [starProjection_fibPhysSubspace_apply, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos norm_sq_fibPhysVec_pos]
  have hne : ‖fibPhysVec‖ ≠ 0 := norm_ne_zero_iff.2 fibPhysVec_ne_zero
  rw [show (|⟪x, fibPhysVec⟫_ℝ| / ‖fibPhysVec‖ ^ 2) * ‖fibPhysVec‖ =
    |⟪x, fibPhysVec⟫_ℝ| / ‖fibPhysVec‖ by field_simp [hne],
    ← Real.sqrt_sq (norm_nonneg fibPhysVec), norm_sq_fibPhysVec]

/-- Exact length `1 / √(1 + τ⁻²)` of the long tile `fibStepPhysHoriz`. -/
theorem norm_fibStepPhysHoriz :
    ‖fibStepPhysHoriz‖ = 1 / Real.sqrt (1 + Real.goldenRatio⁻¹ ^ 2) := by
  have hinner : ⟪WithLp.toLp 2 ![(1 : ℝ), 0], fibPhysVec⟫_ℝ = 1 := by
    rw [inner_fin2_eq, fibPhysVec_ofLp_zero, fibPhysVec_ofLp_one]; simp
  rw [fibStepPhysHoriz, norm_starProjection_fibPhysVec, hinner, abs_one]

/-- Exact length `τ⁻¹ / √(1 + τ⁻²)` of the short tile `fibStepPhysVert`. -/
theorem norm_fibStepPhysVert :
    ‖fibStepPhysVert‖ = Real.goldenRatio⁻¹ / Real.sqrt (1 + Real.goldenRatio⁻¹ ^ 2) := by
  have hinner : ⟪WithLp.toLp 2 ![(0 : ℝ), 1], fibPhysVec⟫_ℝ = Real.goldenRatio⁻¹ := by
    rw [inner_fin2_eq, fibPhysVec_ofLp_zero, fibPhysVec_ofLp_one]; simp
  rw [fibStepPhysVert, norm_starProjection_fibPhysVec, hinner, abs_of_pos inv_goldenRatio_pos]

/-- The ratio of long-tile length to short-tile length equals the golden ratio `τ`. -/
theorem fibStepPhys_norm_ratio : ‖fibStepPhysHoriz‖ / ‖fibStepPhysVert‖ = Real.goldenRatio := by
  rw [norm_fibStepPhysHoriz, norm_fibStepPhysVert]
  have hpos : 0 < Real.sqrt (1 + Real.goldenRatio⁻¹ ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp [hpos.ne', inv_goldenRatio_pos.ne']

/-- Two-tile staircase dichotomy: from `(m, n)` in `inHalfOpenStrip v`, exactly one of `(m + 1, n)`
or `(m, n + 1)` remains in the strip. -/
theorem fib_staircase_next_step {v : ℝ} {m n : ℤ} (h : inHalfOpenStrip v m n) :
    ((Real.goldenRatio⁻¹ - 1) / 2 ≤ -(m : ℝ) * Real.goldenRatio⁻¹ + (n : ℝ) + v ∧
        inHalfOpenStrip v (m + 1) n ∧ ¬ inHalfOpenStrip v m (n + 1) ∧
        fibPhysSubspace.starProjection
          (WithLp.toLp 2 ![(m + 1 : ℝ), (n : ℝ)] - WithLp.toLp 2 ![(m : ℝ), (n : ℝ)]) =
          fibStepPhysHoriz) ∨
      (-(m : ℝ) * Real.goldenRatio⁻¹ + (n : ℝ) + v < (Real.goldenRatio⁻¹ - 1) / 2 ∧
        inHalfOpenStrip v m (n + 1) ∧ ¬ inHalfOpenStrip v (m + 1) n ∧
        fibPhysSubspace.starProjection
          (WithLp.toLp 2 ![(m : ℝ), (n + 1 : ℝ)] - WithLp.toLp 2 ![(m : ℝ), (n : ℝ)]) =
          fibStepPhysVert) := by
  set s : ℝ := -(m : ℝ) * Real.goldenRatio⁻¹ + (n : ℝ) + v
  have hs_lo := h.1; have hs_hi := h.2
  have hτ_pos := inv_goldenRatio_pos; have hτ_lt := inv_goldenRatio_lt_one
  rcases le_or_gt ((Real.goldenRatio⁻¹ - 1) / 2) s with hs | hs
  · refine Or.inl ⟨hs, ⟨by push_cast; linarith, by push_cast; linarith⟩, fun hb ↦ ?_, ?_⟩
    · have hlt := hb.2; push_cast at hlt; linarith
    · congr 1; ext i; fin_cases i <;> simp
  · refine Or.inr ⟨hs, ⟨by push_cast; linarith, by push_cast; linarith⟩, fun hb ↦ ?_, ?_⟩
    · have hge := hb.1; push_cast at hge; linarith
    · congr 1; ext i; fin_cases i <;> simp

/-- Tile selector (`true` = long `a` / horizontal step, `false` = short `b` / vertical step). -/
noncomputable def fibTileAt (v : ℝ) (m n : ℤ) : Bool := by
  classical
  exact decide ((Real.goldenRatio⁻¹ - 1) / 2 ≤ -(m : ℝ) * Real.goldenRatio⁻¹ + (n : ℝ) + v)

/-- `fibTileAt v m n = true` iff `(m, n)` takes a horizontal (long) step. -/
theorem fibTileAt_eq_true_iff (v : ℝ) (m n : ℤ) :
    fibTileAt v m n = true ↔
      (Real.goldenRatio⁻¹ - 1) / 2 ≤ -(m : ℝ) * Real.goldenRatio⁻¹ + (n : ℝ) + v := by
  classical
  exact decide_eq_true_iff

/-- `fibTileAt v m n = false` iff `(m, n)` takes a vertical (short) step. -/
theorem fibTileAt_eq_false_iff (v : ℝ) (m n : ℤ) :
    fibTileAt v m n = false ↔
      -(m : ℝ) * Real.goldenRatio⁻¹ + (n : ℝ) + v < (Real.goldenRatio⁻¹ - 1) / 2 := by
  classical
  simp [fibTileAt]

/-- Single staircase step in `ℤ × ℤ` at internal parameter `v`. -/
noncomputable def fibStep (v : ℝ) (p : ℤ × ℤ) : ℤ × ℤ :=
  if fibTileAt v p.1 p.2 then (p.1 + 1, p.2) else (p.1, p.2 + 1)

/-- Symbolic staircase path in `ℤ × ℤ` starting from `(0, 0)`. -/
noncomputable def fibStepSeq (v : ℝ) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | k + 1 => fibStep v (fibStepSeq v k)

/-- Symbolic `ab`-word (`true` for `a`, `false` for `b`) generated along `fibStepSeq v`. -/
noncomputable def fibWord (v : ℝ) (k : ℕ) : Bool :=
  fibTileAt v (fibStepSeq v k).1 (fibStepSeq v k).2

/-- Every point on `fibStepSeq v` stays in `inHalfOpenStrip v` whenever `(0, 0)` does. -/
theorem fibStepSeq_mem_strip {v : ℝ} (hv : inHalfOpenStrip v 0 0) (k : ℕ) :
    inHalfOpenStrip v (fibStepSeq v k).1 (fibStepSeq v k).2 := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    rcases fib_staircase_next_step ih with ⟨hge, hnext, _, _⟩ | ⟨hlt, hnext, _, _⟩
    · simpa [fibStepSeq, fibStep, (fibTileAt_eq_true_iff _ _ _).2 hge] using hnext
    · simpa [fibStepSeq, fibStep, (fibTileAt_eq_false_iff _ _ _).2 hlt] using hnext

/-- Internal projection coordinate of `(m, n) + uvToXY u v` depends only on `v`. -/
theorem inner_lattice_add_uvToXY_fibIntVec (u v : ℝ) (m n : ℤ) :
    ⟪WithLp.toLp 2 ![(m : ℝ), (n : ℝ)] + uvToXY u v, fibIntVec⟫_ℝ =
      -(m : ℝ) * Real.goldenRatio⁻¹ + (n : ℝ) + v := by
  rw [inner_add_left, inner_fin2_eq, fibIntVec_ofLp_zero, fibIntVec_ofLp_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  rw [show ⟪uvToXY u v, fibIntVec⟫_ℝ = v from congrArg Prod.snd (xyToUV_uvToXY u v)]; ring

/-- Tile selector defined directly from the `(u, v)`-shifted lattice projection onto `fibIntVec`. -/
noncomputable def fibTileAtUV (u v : ℝ) (m n : ℤ) : Bool := by
  classical
  exact decide ((Real.goldenRatio⁻¹ - 1) / 2 ≤
    ⟪WithLp.toLp 2 ![(m : ℝ), (n : ℝ)] + uvToXY u v, fibIntVec⟫_ℝ)

/-- Staircase path generated directly from the `(u, v)`-shifted lattice. -/
noncomputable def fibStepSeqUV (u v : ℝ) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | k + 1 =>
    let p := fibStepSeqUV u v k
    if fibTileAtUV u v p.1 p.2 then (p.1 + 1, p.2) else (p.1, p.2 + 1)

/-- The `(u, v)`-staircase equals `fibStepSeq v` for every `u : ℝ`. -/
theorem fibStepSeqUV_eq (u v : ℝ) : fibStepSeqUV u v = fibStepSeq v := by
  have htile : ∀ m n : ℤ, fibTileAtUV u v m n = fibTileAt v m n := fun m n ↦ by
    classical
    simp [fibTileAtUV, fibTileAt, inner_lattice_add_uvToXY_fibIntVec]
  funext k; induction k with
  | zero => rfl
  | succ k ih => simp only [fibStepSeqUV, fibStepSeq, fibStep, ih, htile]

/-- Shifting `u` at fixed `v` leaves `fibStepSeqUV` invariant. -/
theorem fibStepSeqUV_u_invariant (u₁ u₂ v : ℝ) : fibStepSeqUV u₁ v = fibStepSeqUV u₂ v := by
  rw [fibStepSeqUV_eq, fibStepSeqUV_eq]

/-- At `v = 0` and `(1, 0)`, the tile is short (`false`). -/
theorem fibTileAt_zero_one_zero : fibTileAt 0 1 0 = false := by
  rw [fibTileAt_eq_false_iff]
  have hgt : (1 / 2 : ℝ) < Real.goldenRatio⁻¹ :=
    one_div (2 : ℝ) ▸ (inv_lt_inv₀ (by norm_num) Real.goldenRatio_pos).2 Real.goldenRatio_lt_two
  simp only [Int.cast_one, Int.cast_zero, neg_mul, one_mul, add_zero]; linarith

/-- At `v = 1 / 2` and `(1, 0)`, the tile is long (`true`). -/
theorem fibTileAt_half_one_zero : fibTileAt (1 / 2) 1 0 = true := by
  rw [fibTileAt_eq_true_iff]
  have hsqrt : Real.sqrt 5 < 7 / 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hle : Real.goldenRatio⁻¹ ≤ 2 / 3 := by rw [Real.inv_goldenRatio, Real.goldenConj]; linarith
  simp only [Int.cast_one, Int.cast_zero, neg_mul, one_mul, add_zero]; linarith

/-- Changing `v` from `0` to `1 / 2` flips the tile at `(1, 0)`. -/
theorem fibTileAt_zero_ne_half : fibTileAt 0 1 0 ≠ fibTileAt (1 / 2) 1 0 := by
  rw [fibTileAt_zero_one_zero, fibTileAt_half_one_zero]; decide

/-- The first two steps at `v = 0` end at `(1, 1)`. -/
theorem fibStepSeq_zero_two : fibStepSeq 0 2 = (1, 1) := by
  have h0 : fibTileAt 0 0 0 = true := (fibTileAt_eq_true_iff 0 0 0).2 (by
    simp only [Int.cast_zero, neg_zero, zero_mul, add_zero]; linarith [inv_goldenRatio_lt_one])
  simp only [fibStepSeq, fibStep, h0, ↓reduceIte, zero_add, fibTileAt_zero_one_zero,
    Bool.false_eq_true]

/-- The first two steps at `v = 1 / 2` end at `(2, 0)`. -/
theorem fibStepSeq_half_two : fibStepSeq (1 / 2) 2 = (2, 0) := by
  have h0 : fibTileAt (1 / 2) 0 0 = true := (fibTileAt_eq_true_iff (1 / 2) 0 0).2 (by
    simp only [Int.cast_zero, neg_zero, zero_mul, zero_add]; linarith [inv_goldenRatio_lt_one])
  simp only [fibStepSeq, fibStep, h0, ↓reduceIte, zero_add, fibTileAt_half_one_zero]; decide

/-- Changing `v` from `0` to `1 / 2` produces distinct staircase sequences. -/
theorem fibStepSeq_zero_ne_half : fibStepSeq 0 ≠ fibStepSeq (1 / 2) := by
  intro h; have h2 := congrFun h 2
  rw [fibStepSeq_zero_two, fibStepSeq_half_two] at h2; norm_num at h2

/-- Singular-point boundary characterization at `(x, y) = (1/2, 1/2)`: the shifted lattice point
`(m + 1/2, n + 1/2)` projects onto `∂W` iff `(m, n) = (-1, 0)` or `(m, n) = (0, -1)`. -/
theorem fib_half_half_boundary_iff (m n : ℤ) :
    |-((m : ℝ) + 1 / 2) * Real.goldenRatio⁻¹ + ((n : ℝ) + 1 / 2)| =
        (1 + Real.goldenRatio⁻¹) / 2 ↔
      (m = -1 ∧ n = 0) ∨ (m = 0 ∧ n = -1) := by
  set τi : ℝ := Real.goldenRatio⁻¹
  have hpos : (0 : ℝ) ≤ (1 + τi) / 2 := by linarith [inv_goldenRatio_pos]
  constructor
  · intro h
    rcases (abs_eq hpos).1 h with hplus | hminus
    · obtain ⟨hn, _⟩ := int_add_int_mul_inv_goldenRatio_eq_zero (a := n) (b := -(m + 1))
        (by push_cast; linear_combination hplus)
      exact Or.inl ⟨by omega, hn⟩
    · obtain ⟨hn1, _⟩ := int_add_int_mul_inv_goldenRatio_eq_zero (a := n + 1) (b := -m)
        (by push_cast; linear_combination hminus)
      exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [show -((-1 : ℤ) + 1 / 2 : ℝ) * τi + ((0 : ℤ) + 1 / 2 : ℝ) = (1 + τi) / 2 by
        push_cast; ring, abs_of_nonneg hpos]
    · rw [show -((0 : ℤ) + 1 / 2 : ℝ) * τi + ((-1 : ℤ) + 1 / 2 : ℝ) = -((1 + τi) / 2) by
        push_cast; ring, abs_neg, abs_of_nonneg hpos]

end Papers.arxiv_2609_33863
