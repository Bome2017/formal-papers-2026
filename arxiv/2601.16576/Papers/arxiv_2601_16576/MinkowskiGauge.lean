module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. Geremew, V. S. T. Long,
   N. M. Nam, and A. Solano-Herrera, "Solving Regularized Multifacility Location
   Problems with Unknown Number of Centers via Difference-of-Convex Optimization",
   arXiv:2601.16576 (v1), https://arxiv.org/abs/2601.16576. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2601_16576/README.md. -/

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Frobenius Matrix Carriers, Euclidean Projections, Polar Sets, and Minkowski Gauges

Foundational Euclidean and Frobenius matrix spaces, nearest-point projections onto convex sets,
one-sided polar sets, set maximum norms, and Minkowski gauge properties for regularized
multifacility location problems on finite-dimensional Euclidean spaces (`arXiv:2601.16576v1`).

## Main declarations

* Carriers and coordinate maps: `Papers.arxiv_2601_16576.EuclideanMatrix`,
  `Papers.arxiv_2601_16576.norm_sq_euclideanMatrix`,
  `Papers.arxiv_2601_16576.norm_euclideanMatrix`,
  `Papers.arxiv_2601_16576.inner_euclideanMatrix`,
  `Papers.arxiv_2601_16576.norm_row_le_norm`, `Papers.arxiv_2601_16576.toMatrix`,
  `Papers.arxiv_2601_16576.frobenius_norm_toMatrix`, `Papers.arxiv_2601_16576.vec1Equiv`,
  `Papers.arxiv_2601_16576.mat1`.
* Euclidean projection, polar set, and set norm:
  `Papers.arxiv_2601_16576.infDist_eq_sInf_norm_sub`,
  `Papers.arxiv_2601_16576.euclideanProjSet`, `Papers.arxiv_2601_16576.euclideanProj`,
  `Papers.arxiv_2601_16576.existsUnique_mem_euclideanProjSet`,
  `Papers.arxiv_2601_16576.euclideanProj_mem`,
  `Papers.arxiv_2601_16576.norm_sub_euclideanProj_eq_infDist`,
  `Papers.arxiv_2601_16576.euclideanProjSet_eq_singleton`,
  `Papers.arxiv_2601_16576.mem_euclideanProjSet_iff_inner_le`,
  `Papers.arxiv_2601_16576.euclideanProj_eq_iff_inner_le`,
  `Papers.arxiv_2601_16576.norm_euclideanProj_sub_sq_le_inner`,
  `Papers.arxiv_2601_16576.lipschitzWith_euclideanProj`,
  `Papers.arxiv_2601_16576.polarSet`, `Papers.arxiv_2601_16576.setMaxNorm`.
* Minkowski gauge and benchmark bodies: `Papers.arxiv_2601_16576.gauge_eq_sInf_nonneg`,
  `Papers.arxiv_2601_16576.gauge_smul_nonneg`, `Papers.arxiv_2601_16576.gauge_add_le_add`,
  `Papers.arxiv_2601_16576.gauge_eq_zero_iff_eq_zero`,
  `Papers.arxiv_2601_16576.gauge_pos_iff_ne_zero`,
  `Papers.arxiv_2601_16576.abs_gauge_sub_gauge_le_polarNorm`,
  `Papers.arxiv_2601_16576.lipschitzWith_gauge_polarNorm`,
  `Papers.arxiv_2601_16576.continuous_gauge`, `Papers.arxiv_2601_16576.convexOn_univ_gauge`,
  `Papers.arxiv_2601_16576.mem_frontier_iff_gauge_eq_one`,
  `Papers.arxiv_2601_16576.mem_iff_gauge_le_one`,
  `Papers.arxiv_2601_16576.mem_interior_iff_gauge_lt_one`,
  `Papers.arxiv_2601_16576.isGreatest_inner_polarSet_gauge`,
  `Papers.arxiv_2601_16576.gauge_eq_sSup_inner_polarSet`,
  `Papers.arxiv_2601_16576.gauge_div_polarNorm_le_norm`,
  `Papers.arxiv_2601_16576.norm_le_setMaxNorm_mul_gauge`,
  `Papers.arxiv_2601_16576.gauge_le_mul_norms_gauge_neg`,
  `Papers.arxiv_2601_16576.unitInterval1D`.

## Source correspondence

* `\label{gauge}`: `Papers.arxiv_2601_16576.gauge_eq_sInf_nonneg`.
* `\label{def_v1}`: `Papers.arxiv_2601_16576.infDist_eq_sInf_norm_sub`,
  `Papers.arxiv_2601_16576.euclideanProjSet`, `Papers.arxiv_2601_16576.euclideanProj`.
* `\label{lemmarho0}`: `Papers.arxiv_2601_16576.gauge_smul_nonneg`,
  `Papers.arxiv_2601_16576.gauge_add_le_add`,
  `Papers.arxiv_2601_16576.gauge_eq_zero_iff_eq_zero`,
  `Papers.arxiv_2601_16576.abs_gauge_sub_gauge_le_polarNorm`,
  `Papers.arxiv_2601_16576.lipschitzWith_gauge_polarNorm`,
  `Papers.arxiv_2601_16576.mem_frontier_iff_gauge_eq_one`,
  `Papers.arxiv_2601_16576.isGreatest_inner_polarSet_gauge`,
  `Papers.arxiv_2601_16576.gauge_div_polarNorm_le_norm`,
  `Papers.arxiv_2601_16576.norm_le_setMaxNorm_mul_gauge`,
  `Papers.arxiv_2601_16576.gauge_le_mul_norms_gauge_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_16576

open Set Filter
open scoped InnerProductSpace Pointwise Topology NNReal

/-! ### 1. Euclidean and Frobenius matrix carriers -/

section Carriers

/-- Space of `k × d` real configuration matrices as `ℓ₂`-products of `k` rows in `ℝ^d`. -/
abbrev EuclideanMatrix (k d : ℕ) : Type :=
  PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d))

/-- Squared norm of `X : EuclideanMatrix k d` as the sum of squared row norms. -/
theorem norm_sq_euclideanMatrix {k d : ℕ} (X : EuclideanMatrix k d) :
    ‖X‖ ^ 2 = ∑ ℓ : Fin k, ‖X ℓ‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) X

/-- Norm of `X : EuclideanMatrix k d` as the square root of the sum of squared row norms. -/
theorem norm_euclideanMatrix {k d : ℕ} (X : EuclideanMatrix k d) :
    ‖X‖ = Real.sqrt (∑ ℓ : Fin k, ‖X ℓ‖ ^ 2) := PiLp.norm_eq_of_L2 X

/-- Inner product on `EuclideanMatrix k d` as the sum of row inner products. -/
theorem inner_euclideanMatrix {k d : ℕ} (X Y : EuclideanMatrix k d) :
    ⟪X, Y⟫_ℝ = ∑ ℓ : Fin k, ⟪X ℓ, Y ℓ⟫_ℝ := PiLp.inner_apply X Y

/-- Each row of `X : EuclideanMatrix k d` has Euclidean norm at most `‖X‖`. -/
theorem norm_row_le_norm {k d : ℕ} (X : EuclideanMatrix k d) (ℓ : Fin k) : ‖X ℓ‖ ≤ ‖X‖ :=
  PiLp.norm_apply_le X ℓ

/-- Linear equivalence identifying `EuclideanMatrix k d` with `Matrix (Fin k) (Fin d) ℝ`. -/
def toMatrix {k d : ℕ} : EuclideanMatrix k d ≃ₗ[ℝ] Matrix (Fin k) (Fin d) ℝ where
  toFun X := Matrix.of fun ℓ j ↦ X ℓ j
  invFun M := WithLp.toLp 2 fun ℓ ↦ WithLp.toLp 2 fun j ↦ M ℓ j
  map_add' _ _ := by ext ℓ j; rfl
  map_smul' _ _ := by ext ℓ j; rfl
  left_inv _ := by ext ℓ j; rfl
  right_inv _ := by ext ℓ j; rfl

@[simp, grind =] theorem toMatrix_apply {k d : ℕ} (X : EuclideanMatrix k d) (ℓ : Fin k)
    (j : Fin d) : toMatrix X ℓ j = X ℓ j := by rfl
@[simp, grind =] theorem toMatrix_symm_apply {k d : ℕ} (M : Matrix (Fin k) (Fin d) ℝ) (ℓ : Fin k)
    (j : Fin d) : toMatrix.symm M ℓ j = M ℓ j := by rfl

section FrobeniusNorm
open scoped Matrix.Norms.Frobenius

/-- Under the Frobenius matrix norm, `toMatrix` is norm-preserving. -/
theorem frobenius_norm_toMatrix {k d : ℕ} (X : EuclideanMatrix k d) : ‖toMatrix X‖ = ‖X‖ := by
  rw [Matrix.frobenius_norm_def, norm_euclideanMatrix, Real.sqrt_eq_rpow]
  congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [toMatrix_apply, Real.rpow_two]

end FrobeniusNorm

/-- Isometric linear equivalence between `ℝ` and `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def vec1Equiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 (fun _ ↦ x)
  invFun v := v 0
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  left_inv _ := rfl
  right_inv v := by ext i; rw [Fin.eq_zero i]
  norm_map' x := by rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

theorem vec1Equiv_def (x : ℝ) : vec1Equiv x = WithLp.toLp 2 (fun _ ↦ x) := by rfl
@[simp, grind =] theorem vec1Equiv_apply (x : ℝ) (i : Fin 1) : vec1Equiv x i = x := by rfl
@[simp, grind =] theorem vec1Equiv_symm_apply (v : EuclideanSpace ℝ (Fin 1)) :
    vec1Equiv.symm v = v 0 := by rfl

/-- The Euclidean norm of `vec1Equiv x` equals `|x|`. -/
@[grind =] theorem norm_vec1Equiv (x : ℝ) : ‖vec1Equiv x‖ = |x| := by
  rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

/-- The Euclidean inner product of `vec1Equiv x` and `vec1Equiv y` equals `x * y`. -/
@[grind =] theorem inner_vec1Equiv (x y : ℝ) : ⟪vec1Equiv x, vec1Equiv y⟫_ℝ = x * y := by
  rw [LinearIsometryEquiv.inner_map_map, real_inner_eq_re_inner, RCLike.inner_apply,
    conj_trivial, RCLike.re_to_real, mul_comm]

/-- Construction of a `k × 1` configuration in `EuclideanMatrix k 1` from `k` scalar coordinates. -/
noncomputable def mat1 {k : ℕ} (v : Fin k → ℝ) : EuclideanMatrix k 1 :=
  WithLp.toLp 2 (fun ℓ ↦ vec1Equiv (v ℓ))

theorem mat1_def {k : ℕ} (v : Fin k → ℝ) : mat1 v = WithLp.toLp 2 (fun ℓ ↦ vec1Equiv (v ℓ)) :=
  by rfl
@[simp, grind =] theorem mat1_apply {k : ℕ} (v : Fin k → ℝ) (ℓ : Fin k) :
    mat1 v ℓ = vec1Equiv (v ℓ) := by rfl

/-- Squared Frobenius norm of a one-dimensional configuration `mat1 v`. -/
theorem norm_sq_mat1 {k : ℕ} (v : Fin k → ℝ) : ‖mat1 v‖ ^ 2 = ∑ ℓ : Fin k, (v ℓ) ^ 2 := by
  rw [norm_sq_euclideanMatrix]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [mat1_apply, norm_vec1Equiv, sq_abs]

/-- Frobenius inner product of two one-dimensional configurations `mat1 u` and `mat1 v`. -/
theorem inner_mat1 {k : ℕ} (u v : Fin k → ℝ) : ⟪mat1 u, mat1 v⟫_ℝ = ∑ ℓ : Fin k, u ℓ * v ℓ := by
  rw [inner_euclideanMatrix]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [mat1_apply, mat1_apply, inner_vec1Equiv]

end Carriers

/-! ### 2. Distance, Euclidean projection, polar set, set max norm, and Minkowski gauge -/

section Projection
variable {d : ℕ}

/-- Distance `Metric.infDist x Ω` to nonempty `Ω` as the infimum of `‖x - w‖` over `w ∈ Ω`. -/
theorem infDist_eq_sInf_norm_sub {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Ω.Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist x Ω = sInf ((fun w ↦ ‖x - w‖) '' Ω) := by
  simpa only [dist_eq_norm] using ((Metric.isGLB_infDist (x := x) hΩ).csInf_eq (hΩ.image _)).symm

/-- Set of Euclidean nearest-point projections of `x` onto `Ω`. -/
def euclideanProjSet (x : EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ω ∈ Ω | ‖x - ω‖ = Metric.infDist x Ω}

theorem euclideanProjSet_def (x : EuclideanSpace ℝ (Fin d)) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    euclideanProjSet x Ω = {ω ∈ Ω | ‖x - ω‖ = Metric.infDist x Ω} := by rfl
@[simp, grind =] theorem mem_euclideanProjSet_iff {x ω : EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    ω ∈ euclideanProjSet x Ω ↔ ω ∈ Ω ∧ ‖x - ω‖ = Metric.infDist x Ω := by rfl

/-- Nearest-point Euclidean projection onto `Ω`, choosing from `euclideanProjSet x Ω` or `0`. -/
noncomputable def euclideanProj (x : EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) := by
  classical exact if h : (euclideanProjSet x Ω).Nonempty then h.some else 0

private lemma euclideanProj_mem_of_nonempty {x : EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : (euclideanProjSet x Ω).Nonempty) :
    euclideanProj x Ω ∈ euclideanProjSet x Ω := by
  classical unfold euclideanProj; split_ifs; exact h.some_mem

/-- Variational obtuse-angle characterization of `euclideanProjSet` onto a convex set `Ω`. -/
theorem mem_euclideanProjSet_iff_inner_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Ω) {x ω : EuclideanSpace ℝ (Fin d)} :
    ω ∈ euclideanProjSet x Ω ↔ ω ∈ Ω ∧ ∀ y ∈ Ω, ⟪x - ω, y - ω⟫_ℝ ≤ 0 := by
  rw [mem_euclideanProjSet_iff]; refine and_congr_right fun hω ↦ ?_
  rw [Metric.infDist_eq_iInf]; simp_rw [dist_eq_norm]
  exact norm_eq_iInf_iff_real_inner_le_zero hconv hω

private lemma subsingleton_euclideanProjSet {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Ω) (x : EuclideanSpace ℝ (Fin d)) :
    (euclideanProjSet x Ω).Subsingleton := by
  intro ω₁ h₁ ω₂ h₂
  rw [mem_euclideanProjSet_iff_inner_le hconv] at h₁ h₂
  have hle₁ : ⟪x - ω₁, ω₂ - ω₁⟫_ℝ ≤ 0 := h₁.2 ω₂ h₂.1
  have hle₂ : ⟪ω₂ - x, ω₂ - ω₁⟫_ℝ ≤ 0 := by
    have := h₂.2 ω₁ h₁.1
    rwa [← neg_sub x ω₂, ← neg_sub ω₁ ω₂, inner_neg_left, inner_neg_right, neg_neg]
  have hsq : ‖ω₂ - ω₁‖ ^ 2 ≤ 0 := by
    have heq : ‖ω₂ - ω₁‖ ^ 2 = ⟪x - ω₁, ω₂ - ω₁⟫_ℝ + ⟪ω₂ - x, ω₂ - ω₁⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_left]; congr 1; abel
    linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))).symm

section ClosedConvex
variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Existence and uniqueness of the Euclidean projection onto a nonempty closed convex set `Ω`. -/
theorem existsUnique_mem_euclideanProjSet (hne : Ω.Nonempty) (hcl : IsClosed Ω)
    (hconv : Convex ℝ Ω) (x : EuclideanSpace ℝ (Fin d)) :
    ∃! ω, ω ∈ euclideanProjSet x Ω := by
  obtain ⟨ω, hω, hdist⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv x
  have hmem : ω ∈ euclideanProjSet x Ω := by
    rw [mem_euclideanProjSet_iff, Metric.infDist_eq_iInf]; simp_rw [dist_eq_norm]; exact ⟨hω, hdist⟩
  exact ⟨ω, hmem, fun ω' hω' ↦ subsingleton_euclideanProjSet hconv x hω' hmem⟩

/-- For nonempty closed convex `Ω`, `euclideanProj x Ω` belongs to `euclideanProjSet x Ω`. -/
theorem euclideanProj_mem_euclideanProjSet (hne : Ω.Nonempty) (hcl : IsClosed Ω)
    (hconv : Convex ℝ Ω) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanProj x Ω ∈ euclideanProjSet x Ω :=
  euclideanProj_mem_of_nonempty (existsUnique_mem_euclideanProjSet hne hcl hconv x).exists

/-- For nonempty closed convex `Ω`, `euclideanProj x Ω` lies in `Ω`. -/
theorem euclideanProj_mem (hne : Ω.Nonempty) (hcl : IsClosed Ω) (hconv : Convex ℝ Ω)
    (x : EuclideanSpace ℝ (Fin d)) : euclideanProj x Ω ∈ Ω :=
  (euclideanProj_mem_euclideanProjSet hne hcl hconv x).1

/-- For nonempty closed convex `Ω`, `euclideanProj x Ω` attains `Metric.infDist x Ω`. -/
theorem norm_sub_euclideanProj_eq_infDist (hne : Ω.Nonempty) (hcl : IsClosed Ω)
    (hconv : Convex ℝ Ω) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - euclideanProj x Ω‖ = Metric.infDist x Ω :=
  (euclideanProj_mem_euclideanProjSet hne hcl hconv x).2

/-- For nonempty closed convex `Ω`, `euclideanProjSet x Ω = {euclideanProj x Ω}`. -/
theorem euclideanProjSet_eq_singleton (hne : Ω.Nonempty) (hcl : IsClosed Ω)
    (hconv : Convex ℝ Ω) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanProjSet x Ω = {euclideanProj x Ω} := by
  have hp := euclideanProj_mem_euclideanProjSet hne hcl hconv x
  ext ω; exact ⟨fun hω ↦ mem_singleton_iff.mpr (subsingleton_euclideanProjSet hconv x hω hp),
    fun hω ↦ (mem_singleton_iff.mp hω) ▸ hp⟩

/-- Obtuse-angle characterization of `euclideanProj x Ω` on nonempty closed convex `Ω`. -/
theorem euclideanProj_eq_iff_inner_le (hne : Ω.Nonempty) (hcl : IsClosed Ω)
    (hconv : Convex ℝ Ω) {x ω : EuclideanSpace ℝ (Fin d)} :
    ω = euclideanProj x Ω ↔ ω ∈ Ω ∧ ∀ y ∈ Ω, ⟪x - ω, y - ω⟫_ℝ ≤ 0 := by
  rw [← mem_singleton_iff, ← euclideanProjSet_eq_singleton hne hcl hconv x,
    mem_euclideanProjSet_iff_inner_le hconv]

/-- Firm nonexpansiveness of the Euclidean projection onto a nonempty closed convex set `Ω`. -/
theorem norm_euclideanProj_sub_sq_le_inner (hne : Ω.Nonempty) (hcl : IsClosed Ω)
    (hconv : Convex ℝ Ω) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖euclideanProj x Ω - euclideanProj y Ω‖ ^ 2 ≤
      ⟪x - y, euclideanProj x Ω - euclideanProj y Ω⟫_ℝ := by
  set px := euclideanProj x Ω; set py := euclideanProj y Ω
  have hx := ((mem_euclideanProjSet_iff_inner_le hconv).mp
    (euclideanProj_mem_euclideanProjSet hne hcl hconv x)).2 py (euclideanProj_mem hne hcl hconv y)
  have hy := ((mem_euclideanProjSet_iff_inner_le hconv).mp
    (euclideanProj_mem_euclideanProjSet hne hcl hconv y)).2 px (euclideanProj_mem hne hcl hconv x)
  have heq : ‖px - py‖ ^ 2 - ⟪x - y, px - py⟫_ℝ = ⟪x - px, py - px⟫_ℝ + ⟪y - py, px - py⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← inner_sub_left, ← neg_sub px py, inner_neg_right]
    have hvec : (px - py) - (x - y) = (y - py) - (x - px) := by abel
    rw [hvec, inner_sub_left]; ring
  linarith

/-- Nonexpansiveness in norm of `euclideanProj · Ω` on a nonempty closed convex set `Ω`. -/
theorem norm_euclideanProj_sub_le (hne : Ω.Nonempty) (hcl : IsClosed Ω)
    (hconv : Convex ℝ Ω) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖euclideanProj x Ω - euclideanProj y Ω‖ ≤ ‖x - y‖ := by
  set dxy := euclideanProj x Ω - euclideanProj y Ω
  rcases eq_or_lt_of_le (norm_nonneg dxy) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · have hmul : ‖dxy‖ * ‖dxy‖ ≤ ‖x - y‖ * ‖dxy‖ := by
      simpa only [sq] using
        (norm_euclideanProj_sub_sq_le_inner hne hcl hconv x y).trans (real_inner_le_norm _ dxy)
    exact le_of_mul_le_mul_right hmul hpos

/-- The Euclidean projection onto a nonempty closed convex set `Ω` is `1`-Lipschitz. -/
theorem lipschitzWith_euclideanProj (hne : Ω.Nonempty) (hcl : IsClosed Ω) (hconv : Convex ℝ Ω) :
    LipschitzWith 1 (fun z ↦ euclideanProj z Ω) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      norm_euclideanProj_sub_le hne hcl hconv x y

end ClosedConvex
end Projection

section PolarAndSetMaxNorm
variable {d : ℕ}

/-- Polar set `{v | ∀ x ∈ F, ⟪v, x⟫_ℝ ≤ 1}` of `F ⊆ EuclideanSpace ℝ (Fin d)`. -/
def polarSet (F : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∀ x ∈ F, ⟪v, x⟫_ℝ ≤ 1}

theorem polarSet_def (F : Set (EuclideanSpace ℝ (Fin d))) :
    polarSet F = {v | ∀ x ∈ F, ⟪v, x⟫_ℝ ≤ 1} := by rfl
@[simp, grind =] theorem mem_polarSet_iff {F : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d)} : v ∈ polarSet F ↔ ∀ x ∈ F, ⟪v, x⟫_ℝ ≤ 1 := by rfl
/-- The origin always belongs to `polarSet F`. -/
theorem zero_mem_polarSet (F : Set (EuclideanSpace ℝ (Fin d))) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ polarSet F := by simp

/-- The polar set `polarSet F` is always nonempty. -/
theorem nonempty_polarSet (F : Set (EuclideanSpace ℝ (Fin d))) : (polarSet F).Nonempty :=
  ⟨0, zero_mem_polarSet F⟩

/-- The polar set `polarSet F` is closed. -/
theorem isClosed_polarSet (F : Set (EuclideanSpace ℝ (Fin d))) : IsClosed (polarSet F) := by
  have heq : polarSet F = ⋂ x ∈ F, {v : EuclideanSpace ℝ (Fin d) | ⟪v, x⟫_ℝ ≤ 1} := by ext v; simp
  exact heq ▸ isClosed_biInter fun x _ ↦ isClosed_le (by fun_prop) continuous_const

/-- The polar set `polarSet F` is convex. -/
theorem convex_polarSet (F : Set (EuclideanSpace ℝ (Fin d))) : Convex ℝ (polarSet F) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab x hx
  calc ⟪a • v₁ + b • v₂, x⟫_ℝ = a * ⟪v₁, x⟫_ℝ + b * ⟪v₂, x⟫_ℝ := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hv₁ x hx) ha)
        (mul_le_mul_of_nonneg_left (hv₂ x hx) hb)
    _ = 1 := by linear_combination hab

/-- If `0 ∈ interior F`, then `polarSet F` is bounded. -/
theorem isBounded_polarSet {F : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) : Bornology.IsBounded (polarSet F) := by
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  refine (Metric.isBounded_closedBall (x := 0) (r := 1 / r)).subset fun v hv ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases eq_or_ne v 0 with rfl | hv_ne
  · rw [norm_zero]; positivity
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hyF : (r / ‖v‖) • v ∈ F := hr_sub <| by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hr_pos hnv), div_mul_cancel₀ _ hnv.ne']
    have hvy : ⟪v, (r / ‖v‖) • v⟫_ℝ ≤ 1 := hv _ hyF
    have hval : ⟪v, (r / ‖v‖) • v⟫_ℝ = r * ‖v‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq]; field_simp [hnv.ne']
    rw [le_div_iff₀' hr_pos]; linarith

/-- If `0 ∈ interior F`, then `polarSet F` is compact. -/
theorem isCompact_polarSet {F : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) : IsCompact (polarSet F) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_polarSet F) (isBounded_polarSet h0)

/-- If `F` is bounded, then `0` lies in the interior of `polarSet F`. -/
theorem zero_mem_interior_polarSet {F : Set (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded F) : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (polarSet F) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  let M : ℝ := max R 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  refine mem_interior.mpr ⟨Metric.ball 0 (1 / M), fun v hv x hx ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (one_div_pos.mpr hM)⟩
  rw [Metric.mem_ball, dist_zero_right] at hv
  have hx' : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx
  calc ⟪v, x⟫_ℝ ≤ ‖v‖ * ‖x‖ := real_inner_le_norm v x
    _ ≤ (1 / M) * M := mul_le_mul hv.le (hx'.trans (le_max_left R 1))
        (norm_nonneg _) (one_div_nonneg.mpr hM.le)
    _ = 1 := one_div_mul_cancel hM.ne'

/-- Supremum of `‖x‖` over `x ∈ S`. -/
noncomputable def setMaxNorm (S : Set (EuclideanSpace ℝ (Fin d))) : ℝ := sSup ((fun x ↦ ‖x‖) '' S)

theorem setMaxNorm_def (S : Set (EuclideanSpace ℝ (Fin d))) :
    setMaxNorm S = sSup ((fun x ↦ ‖x‖) '' S) := by rfl

private lemma bddAbove_image_norm {S : Set (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded S) : BddAbove ((fun x ↦ ‖x‖) '' S) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  refine ⟨R, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx

/-- Every point of a bounded set `S` has norm at most `setMaxNorm S`. -/
theorem norm_le_setMaxNorm {S : Set (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded S) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) :
    ‖x‖ ≤ setMaxNorm S := le_csSup (bddAbove_image_norm hb) ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `setMaxNorm S` for a nonempty bounded set `S`. -/
theorem setMaxNorm_le_iff {S : Set (EuclideanSpace ℝ (Fin d))}
    (hne : S.Nonempty) (hb : Bornology.IsBounded S) {c : ℝ} :
    setMaxNorm S ≤ c ↔ ∀ x ∈ S, ‖x‖ ≤ c := by
  rw [setMaxNorm, csSup_le_iff (bddAbove_image_norm hb) (hne.image _), forall_mem_image]

/-- For a nonempty set `S`, `setMaxNorm S` is nonnegative. -/
theorem setMaxNorm_nonneg {S : Set (EuclideanSpace ℝ (Fin d))} (hne : S.Nonempty) :
    0 ≤ setMaxNorm S := by
  by_cases hb : Bornology.IsBounded S
  · obtain ⟨x, hx⟩ := hne; exact (norm_nonneg x).trans (norm_le_setMaxNorm hb hx)
  · have hnbdd : ¬ BddAbove ((fun x ↦ ‖x‖) '' S) := fun ⟨C, hC⟩ ↦
      hb ((Metric.isBounded_closedBall (x := 0) (r := C)).subset fun x hx ↦ by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hC ⟨x, hx, rfl⟩)
    rw [setMaxNorm, Real.sSup_of_not_bddAbove hnbdd]

/-- In positive dimension, any bounded set `S` with `0 ∈ interior S` has `0 < setMaxNorm S`. -/
theorem setMaxNorm_pos [NeZero d] {S : Set (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded S) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior S) :
    0 < setMaxNorm S := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, Nat.pos_of_neZero d⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hx_norm : ‖(r / 2) • e₀‖ = r / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos), he₀, mul_one]
  have hxS : (r / 2) • e₀ ∈ S := hr_sub <| by
    rw [Metric.mem_ball, dist_zero_right, hx_norm]; linarith
  exact (half_pos hr_pos).trans_le (hx_norm ▸ norm_le_setMaxNorm hb hxS)

end PolarAndSetMaxNorm

section MinkowskiGauge
variable {d : ℕ} {F : Set (EuclideanSpace ℝ (Fin d))}

/-- When `0 ∈ F`, `gauge F x` agrees with `sInf {r : ℝ | 0 ≤ r ∧ x ∈ r • F}`. -/
theorem gauge_eq_sInf_nonneg (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ F)
    (x : EuclideanSpace ℝ (Fin d)) : gauge F x = sInf {r : ℝ | 0 ≤ r ∧ x ∈ r • F} := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hleast : IsLeast {r : ℝ | 0 ≤ r ∧ (0 : EuclideanSpace ℝ (Fin d)) ∈ r • F} 0 :=
      ⟨⟨le_rfl, ⟨0, h0, smul_zero (0 : ℝ)⟩⟩, fun _ hr ↦ hr.1⟩
    rw [gauge_zero, hleast.csInf_eq]
  · rw [gauge_def]; congr 1; ext r; simp only [mem_ofPred_eq, mem_Ioi]
    refine ⟨fun ⟨hr, hmem⟩ ↦ ⟨hr.le, hmem⟩, fun ⟨hr, hmem⟩ ↦ ⟨hr.lt_of_ne' fun hr0 ↦ hx ?_, hmem⟩⟩
    subst hr0; exact mem_singleton_iff.mp (zero_smul_set_subset F hmem)

/-- Nonnegative homogeneity of `gauge F`: `gauge F (α • x) = α * gauge F x` for `0 ≤ α`. -/
theorem gauge_smul_nonneg {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin d)) :
    gauge F (α • x) = α * gauge F x := by rw [gauge_smul_of_nonneg hα, smul_eq_mul]

/-- Subadditivity of `gauge F` for a convex set `F` with `0 ∈ interior F`. -/
theorem gauge_add_le_add (hFconv : Convex ℝ F) (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) : gauge F (x₁ + x₂) ≤ gauge F x₁ + gauge F x₂ :=
  gauge_add_le hFconv (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hF0)) x₁ x₂

/-- Point-separating zero locus of `gauge F` for a compact set `F` with `0 ∈ interior F`. -/
theorem gauge_eq_zero_iff_eq_zero (hFc : IsCompact F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) {x : EuclideanSpace ℝ (Fin d)} :
    gauge F x = 0 ↔ x = 0 :=
  gauge_eq_zero (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hF0))
    ((NormedSpace.isVonNBounded_iff ℝ).mpr hFc.isBounded)

/-- Strict positivity of `gauge F x` away from `0` for compact `F` with `0 ∈ interior F`. -/
theorem gauge_pos_iff_ne_zero (hFc : IsCompact F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) {x : EuclideanSpace ℝ (Fin d)} :
    0 < gauge F x ↔ x ≠ 0 :=
  gauge_pos (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hF0))
    ((NormedSpace.isVonNBounded_iff ℝ).mpr hFc.isBounded)

/-- Continuity of `gauge F` for convex `F` with `0 ∈ interior F`. -/
theorem continuous_gauge (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) : Continuous (gauge F) :=
  _root_.continuous_gauge hFconv (mem_interior_iff_mem_nhds.mp hF0)

/-- Convexity of `gauge F` on `Set.univ` for convex `F` with `0 ∈ interior F`. -/
theorem convexOn_univ_gauge (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) : ConvexOn ℝ Set.univ (gauge F) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦
    (gauge_add_le_add hFconv hF0 (a • x) (b • y)).trans_eq
      (by rw [gauge_smul_nonneg ha, gauge_smul_nonneg hb, smul_eq_mul, smul_eq_mul])⟩

/-- Boundary characterization `x ∈ frontier F ↔ gauge F x = 1` for convex `F`, `0 ∈ interior F`. -/
theorem mem_frontier_iff_gauge_eq_one (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ frontier F ↔ gauge F x = 1 :=
  (gauge_eq_one_iff_mem_frontier hFconv (mem_interior_iff_mem_nhds.mp hF0)).symm

/-- Interior characterization `x ∈ interior F ↔ gauge F x < 1` for convex `F`, `0 ∈ interior F`. -/
theorem mem_interior_iff_gauge_lt_one (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ interior F ↔ gauge F x < 1 :=
  (gauge_lt_one_iff_mem_interior hFconv (mem_interior_iff_mem_nhds.mp hF0)).symm

/-- Sublevel characterization `x ∈ F ↔ gauge F x ≤ 1` for compact convex `F`, `0 ∈ interior F`. -/
theorem mem_iff_gauge_le_one (hFc : IsCompact F) (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ F ↔ gauge F x ≤ 1 := by
  rw [gauge_le_one_iff_mem_closure hFconv (mem_interior_iff_mem_nhds.mp hF0),
    hFc.isClosed.closure_eq]

/-- Support-function formula: `gauge F x` is the greatest value of `⟪v, x⟫_ℝ` on `polarSet F`. -/
theorem isGreatest_inner_polarSet_gauge (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) (x : EuclideanSpace ℝ (Fin d)) :
    IsGreatest ((fun v ↦ ⟪v, x⟫_ℝ) '' polarSet F) (gauge F x) := by
  have habs : Absorbent ℝ F := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hF0)
  refine ⟨?_, ?_⟩
  · rcases (gauge_nonneg (s := F) x).eq_or_lt with h0 | hpos
    · exact ⟨0, zero_mem_polarSet F, by dsimp only; rw [inner_zero_left, ← h0]⟩
    · set γ := gauge F x; set z : EuclideanSpace ℝ (Fin d) := γ⁻¹ • x
      have hz_not_int : z ∉ interior F := by
        rw [mem_interior_iff_gauge_lt_one hFconv hF0,
          gauge_smul_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
        exact lt_irrefl 1
      obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hFconv.interior isOpen_interior hz_not_int
      have hfz_pos : 0 < f z := by simpa only [map_zero] using hf 0 hF0
      let w := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
      have hw : ∀ u, ⟪w, u⟫_ℝ = f u := fun u ↦
        InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := u) (y := f)
      refine ⟨(f z)⁻¹ • w, mem_polarSet_iff.mpr fun y hy ↦ ?_, ?_⟩
      · rw [real_inner_smul_left, hw, inv_mul_le_iff₀ hfz_pos, mul_one]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have h1ε : 0 < 1 + ε / f z := by positivity
        have hy_int : (1 + ε / f z)⁻¹ • y ∈ interior F := by
          rw [mem_interior_iff_gauge_lt_one hFconv hF0,
            gauge_smul_nonneg (inv_nonneg.mpr h1ε.le), inv_mul_lt_iff₀ h1ε, mul_one]
          exact (gauge_le_one_of_mem hy).trans_lt (lt_add_of_pos_right 1 (div_pos hε hfz_pos))
        have hlt := hf _ hy_int
        rw [map_smul, smul_eq_mul, inv_mul_lt_iff₀ h1ε] at hlt
        have hcalc : (1 + ε / f z) * f z = f z + ε := by field_simp [hfz_pos.ne']
        linarith
      · have hx_eq : x = γ • z := by simp [z, smul_smul, mul_inv_cancel₀ hpos.ne']
        dsimp only; rw [real_inner_smul_left, hx_eq, real_inner_smul_right, hw]
        field_simp [hfz_pos.ne']
  · rintro _ ⟨v, hv, rfl⟩
    refine le_csInf habs.gauge_set_nonempty ?_; rintro r ⟨hr, y, hy, rfl⟩
    calc ⟪v, r • y⟫_ℝ = r * ⟪v, y⟫_ℝ := real_inner_smul_right v y r
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left (hv y hy) hr.le
      _ = r := mul_one r

/-- Supremum formula `gauge F x = sSup ((fun v ↦ ⟪v, x⟫_ℝ) '' polarSet F)`. -/
theorem gauge_eq_sSup_inner_polarSet (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) (x : EuclideanSpace ℝ (Fin d)) :
    gauge F x = sSup ((fun v ↦ ⟪v, x⟫_ℝ) '' polarSet F) :=
  (isGreatest_inner_polarSet_gauge hFconv hF0 x).csSup_eq.symm

/-- Upper bound `gauge F x ≤ setMaxNorm (polarSet F) * ‖x‖` for convex `F` with `0 ∈ interior F`. -/
theorem gauge_le_polarNorm_mul_norm (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) (x : EuclideanSpace ℝ (Fin d)) :
    gauge F x ≤ setMaxNorm (polarSet F) * ‖x‖ := by
  obtain ⟨⟨v, hv, hvx⟩, _⟩ := isGreatest_inner_polarSet_gauge hFconv hF0 x
  exact hvx.symm.trans_le <| (real_inner_le_norm v x).trans <|
    mul_le_mul_of_nonneg_right (norm_le_setMaxNorm (isBounded_polarSet hF0) hv) (norm_nonneg x)

/-- Sharp Lipschitz bound `|gauge F x - gauge F y| ≤ setMaxNorm (polarSet F) * ‖x - y‖`. -/
theorem abs_gauge_sub_gauge_le_polarNorm (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) (x y : EuclideanSpace ℝ (Fin d)) :
    |gauge F x - gauge F y| ≤ setMaxNorm (polarSet F) * ‖x - y‖ := by
  rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩
  · have h1 : gauge F x ≤ gauge F y + gauge F (x - y) := by
      simpa only [add_sub_cancel] using gauge_add_le_add hFconv hF0 y (x - y)
    linarith [gauge_le_polarNorm_mul_norm hFconv hF0 (x - y)]
  · have h2 : gauge F y ≤ gauge F x + gauge F (y - x) := by
      simpa only [add_sub_cancel] using gauge_add_le_add hFconv hF0 x (y - x)
    have hbd := gauge_le_polarNorm_mul_norm hFconv hF0 (y - x)
    rw [norm_sub_rev] at hbd; linarith

/-- `LipschitzWith` formulation of `abs_gauge_sub_gauge_le_polarNorm`. -/
theorem lipschitzWith_gauge_polarNorm (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) :
    LipschitzWith (Real.toNNReal (setMaxNorm (polarSet F))) (gauge F) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ (setMaxNorm_nonneg (nonempty_polarSet F)), Real.dist_eq, dist_eq_norm]
    exact abs_gauge_sub_gauge_le_polarNorm hFconv hF0 x y

/-- Lower comparison `gauge F x / setMaxNorm (polarSet F) ≤ ‖x‖` in positive dimension. -/
theorem gauge_div_polarNorm_le_norm [NeZero d] (hFc : IsCompact F) (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) (x : EuclideanSpace ℝ (Fin d)) :
    gauge F x / setMaxNorm (polarSet F) ≤ ‖x‖ := by
  rw [div_le_iff₀ (setMaxNorm_pos (isBounded_polarSet hF0) (zero_mem_interior_polarSet
    hFc.isBounded)), mul_comm]
  exact gauge_le_polarNorm_mul_norm hFconv hF0 x

/-- Upper norm bound `‖x‖ ≤ setMaxNorm F * gauge F x` for compact convex `F`, `0 ∈ interior F`. -/
theorem norm_le_setMaxNorm_mul_gauge (hFc : IsCompact F) (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ setMaxNorm F * gauge F x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hg_pos : 0 < gauge F x := (gauge_pos_iff_ne_zero hFc hF0).mpr hx
    have hz_mem : (gauge F x)⁻¹ • x ∈ F := by
      rw [mem_iff_gauge_le_one hFc hFconv hF0, gauge_smul_nonneg (inv_nonneg.mpr hg_pos.le),
        inv_mul_cancel₀ hg_pos.ne']
    have hnorm := norm_le_setMaxNorm hFc.isBounded hz_mem
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg_pos),
      inv_mul_le_iff₀ hg_pos, mul_comm (gauge F x)] at hnorm

/-- Asymmetry bound `gauge F x ≤ setMaxNorm F * setMaxNorm (polarSet F) * gauge F (-x)`. -/
theorem gauge_le_mul_norms_gauge_neg (hFc : IsCompact F) (hFconv : Convex ℝ F)
    (hF0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior F) (x : EuclideanSpace ℝ (Fin d)) :
    gauge F x ≤ setMaxNorm F * setMaxNorm (polarSet F) * gauge F (-x) := by
  have h1 : gauge F x ≤ setMaxNorm (polarSet F) * ‖-x‖ := by
    simpa only [norm_neg] using gauge_le_polarNorm_mul_norm hFconv hF0 x
  calc gauge F x ≤ setMaxNorm (polarSet F) * ‖-x‖ := h1
    _ ≤ setMaxNorm (polarSet F) * (setMaxNorm F * gauge F (-x)) :=
      mul_le_mul_of_nonneg_left (norm_le_setMaxNorm_mul_gauge hFc hFconv hF0 (-x))
        (setMaxNorm_nonneg (nonempty_polarSet F))
    _ = setMaxNorm F * setMaxNorm (polarSet F) * gauge F (-x) := by ring

end MinkowskiGauge

section Benchmarks

private lemma isCompact_unitClosedBall {d : ℕ} :
    IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := isCompact_closedBall 0 1

private lemma convex_unitClosedBall {d : ℕ} :
    Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := convex_closedBall 0 1

private lemma zero_mem_interior_unitClosedBall {d : ℕ} :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall,
    Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩

private lemma gauge_unitClosedBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    gauge (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) x = ‖x‖ := by
  rw [gauge_closedBall zero_le_one, div_one]

/-- The Euclidean closed unit ball is self-polar. -/
theorem polarSet_unitClosedBall {d : ℕ} :
    polarSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  ext v; simp only [mem_polarSet_iff, Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun hv ↦ ?_, fun hv x hx ↦ (real_inner_le_norm v x).trans (by nlinarith [norm_nonneg x])⟩
  rcases eq_or_ne v 0 with rfl | hne
  · simp
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hne
    have hle := hv (‖v‖⁻¹ • v) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne'])
    rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hnv.ne'] at hle

/-- In positive dimension, `setMaxNorm` of the Euclidean closed unit ball is `1`. -/
theorem setMaxNorm_unitClosedBall {d : ℕ} [NeZero d] :
    setMaxNorm (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [setMaxNorm_le_iff ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isBounded_closedBall]
    intro x hx; simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  · let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, Nat.pos_of_neZero d⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    simpa only [he₀] using norm_le_setMaxNorm Metric.isBounded_closedBall
      (show e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 by simp [he₀])

/-- One-dimensional symmetric unit interval `[-1, 1]` embedded in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def unitInterval1D : Set (EuclideanSpace ℝ (Fin 1)) :=
  vec1Equiv '' Set.Icc (-1 : ℝ) 1

theorem unitInterval1D_def : unitInterval1D = vec1Equiv '' Set.Icc (-1 : ℝ) 1 := by rfl

/-- In one dimension, `unitInterval1D` coincides with the closed unit ball. -/
theorem unitInterval1D_eq_unitClosedBall :
    unitInterval1D = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  ext v; simp only [unitInterval1D, mem_image, mem_Icc, Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ by rwa [norm_vec1Equiv, abs_le], fun hv ↦ ?_⟩
  have hv_eq : vec1Equiv (v 0) = v := vec1Equiv.apply_symm_apply v
  exact ⟨v 0, by rwa [← abs_le, ← norm_vec1Equiv, hv_eq], hv_eq⟩

/-- Compactness of `unitInterval1D`. -/
theorem isCompact_unitInterval1D : IsCompact unitInterval1D :=
  unitInterval1D_eq_unitClosedBall ▸ isCompact_unitClosedBall

/-- Convexity of `unitInterval1D`. -/
theorem convex_unitInterval1D : Convex ℝ unitInterval1D :=
  unitInterval1D_eq_unitClosedBall ▸ convex_unitClosedBall

/-- The origin belongs to `interior unitInterval1D`. -/
theorem zero_mem_interior_unitInterval1D :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior unitInterval1D :=
  unitInterval1D_eq_unitClosedBall ▸ zero_mem_interior_unitClosedBall

/-- The Minkowski gauge of `unitInterval1D` at `vec1Equiv x` is `|x|`. -/
@[simp] theorem gauge_unitInterval1D_vec1 (x : ℝ) : gauge unitInterval1D (vec1Equiv x) = |x| := by
  rw [unitInterval1D_eq_unitClosedBall, gauge_unitClosedBall, norm_vec1Equiv]

/-- `unitInterval1D` is self-polar. -/
theorem polarSet_unitInterval1D : polarSet unitInterval1D = unitInterval1D := by
  rw [unitInterval1D_eq_unitClosedBall, polarSet_unitClosedBall]

/-- `setMaxNorm unitInterval1D = 1`. -/
theorem setMaxNorm_unitInterval1D : setMaxNorm unitInterval1D = 1 := by
  rw [unitInterval1D_eq_unitClosedBall, setMaxNorm_unitClosedBall]

/-- Explicit clamping formula for the Euclidean projection onto `unitInterval1D`. -/
theorem euclideanProj_unitInterval1D_vec1 (x : ℝ) :
    euclideanProj (vec1Equiv x) unitInterval1D = vec1Equiv (max (-1) (min 1 x)) := by
  symm
  rw [euclideanProj_eq_iff_inner_le ⟨0, interior_subset zero_mem_interior_unitInterval1D⟩
    isCompact_unitInterval1D.isClosed convex_unitInterval1D]
  set p : ℝ := max (-1) (min 1 x)
  refine ⟨⟨p, ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, rfl⟩, ?_⟩
  rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
  rw [← map_sub, ← map_sub, inner_vec1Equiv]
  rcases lt_trichotomy x (-1) with hx_lt | rfl | hx_gt
  · rw [show p = -1 from max_eq_left ((min_le_right 1 x).trans hx_lt.le)]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · rw [show p = -1 by simp [p]]; ring_nf; linarith
  · rcases le_or_gt x 1 with hx_le | hx_gt1
    · rw [show p = x by simp only [p, min_eq_right hx_le, max_eq_right hx_gt.le]]; simp
    · have hp : p = 1 := by
        simp only [p, min_eq_left hx_gt1.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      rw [hp]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

end Benchmarks

end Papers.arxiv_2601_16576
