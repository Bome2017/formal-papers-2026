module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eungyu Woo, Donghoon Shin, "Exact
   Algorithms for Minimum Steiner Point Trees", arXiv:2608.00795,
   https://arxiv.org/abs/2608.00795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00795.ConvexBody
public import Papers.arxiv_2608_00795.Flatness
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import CslibFrontier.Foundations.Analysis.Lattice.Minimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A Convex and Lattice Geometry (Lemmas 21, 22, and 23)

This module proves the pure convex-geometric and lattice-geometric foundations of Appendix A of
Woo and Shin (*Exact Algorithms for Minimum Steiner Point Trees with Bounded Edge Length*,
`arXiv:2608.00795`):

* **Determinant lower bound & rational matrix rounding**: `abs_det_ge_of_lower_bound` (via Haar
  measure volume comparison) and `roundMatrixRat` / `frobNorm_roundMatrix_sub_le`.
* **Orthogonal residual & affine-span extraction**: `projResidual`, `orthog_residual_norm_sq`,
  `full_dim_of_orthonormal_residuals` (full-dimensionality certificate), and
  `exists_orthogonal_completion` (Gram–Schmidt orthogonal extension `Q`).
* **Lemma 21 geometry (`thin_dimension_reduction_geom`, `main.tex:695–727`)**: thin rational
  ellipsoid `B = Q̃⁻ᵀ diag(L I_k, ε I_{r-k})`, containment `C ⊆ x₀ + B B₂^r`, determinant bound
  `|det B| ≤ 2^r L^{r-1} ε`, Minkowski's first theorem
  (`ZLattice.exists_ne_zero_mem_norm_le_covolume_rpow`), shortest nonzero vector `a` with
  `4 ‖Bᵀ a‖₂ ≤ 1`, and width `u - ℓ ≤ 1/2`.
* **Lemma 22 geometry (`rational_normalization_geom`, `main.tex:745–769`)**: upper-triangular
  back-substitution inverse bound `‖V⁻¹ y‖₂ ≤ r^{r-1} ‖y‖₂`, standard simplex sandwiching
  `c + (2 r^r)⁻¹ B₂^r ⊆ T(C) ⊆ c + 2√r B₂^r`, entrywise rational rounding `G`, Hahn–Banach
  support-function perturbation `c + (4 r^r)⁻¹ B₂^r ⊆ S(C) ⊆ c + 3√r B₂^r`, and nonsingularity
  of `G`.
* **Lemma 23 geometry (`diffBody`, `polarBody`, `minkowskiGauge`, `main.tex:779–788`)**:
  difference body `D = S(C) - S(C)`, polar body `D*`, well-centered Euclidean bounds
  `(6√r)⁻¹ B₂^r ⊆ D* ⊆ 2 r^r B₂^r`, gauge identity `‖G⁻ᵀ a‖_{D*} = dirWidth C a`, and
  unconditional existence of a shortest nonzero lattice vector under any well-centered symmetric
  convex gauge (`exists_shortest_lattice_vector`).

All proofs are unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_00795

open scoped Matrix Pointwise

/-! ## Determinant Lower Bound and Entrywise Rational Matrix Rounding -/

/-- If `M : Matrix (Fin r) (Fin r) ℝ` satisfies `c * ‖v‖₂ ≤ ‖M v‖₂` for all `v` (`c > 0`), then
`M` is nonsingular and `c ^ r ≤ |det M|`. -/
theorem abs_det_ge_of_lower_bound {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ v : Fin r → ℝ, c * euclidNorm v ≤ euclidNorm (M.mulVec v)) :
    IsUnit M.det ∧ c ^ r ≤ |M.det| := by
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have h0 : euclidNorm (M.mulVec v) = 0 := by
      have : M.mulVec v = 0 := hv
      rw [this, euclidNorm_zero]
    have h1 := hlow v
    rw [h0] at h1
    have h2 : euclidNorm v = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 hc) (euclidNorm_nonneg v)
    exact (euclidNorm_eq_zero_iff v).mp h2
  have hunit : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hv_ne (hinj (by simpa [Matrix.mulVecLin_apply] using hv0))
  refine ⟨hunit, ?_⟩
  -- Volume comparison on `EuclideanSpace ℝ (Fin r)` via `addHaar_image_linearMap`.
  let E := EuclideanSpace ℝ (Fin r)
  let eEquiv : (Fin r → ℝ) ≃ₗ[ℝ] E := (EuclideanSpace.equiv (Fin r) ℝ).symm
  let f : E →ₗ[ℝ] E := eEquiv.toLinearMap.comp (M⁻¹.mulVecLin.comp eEquiv.symm.toLinearMap)
  have hf_det : LinearMap.det f = M.det⁻¹ := by
    have h1 : LinearMap.det f = LinearMap.det M⁻¹.mulVecLin :=
      LinearMap.det_conj M⁻¹.mulVecLin eEquiv
    have h2 : M⁻¹.mulVecLin = Matrix.toLin' M⁻¹ :=
      LinearMap.ext fun v ↦ by simp [Matrix.toLin'_apply]
    rw [h1, h2, LinearMap.det_toLin', Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hf_sub : f '' Metric.closedBall (0 : E) 1 ⊆ Metric.closedBall (0 : E) c⁻¹ := by
    rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
    let v : Fin r → ℝ := M⁻¹.mulVec (eEquiv.symm w)
    have hMv : M.mulVec v = eEquiv.symm w := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
    have h1 : c * euclidNorm v ≤ euclidNorm (eEquiv.symm w) := by
      rw [← hMv]; exact hlow v
    have hnorm_fw : ‖f w‖ = euclidNorm v := by
      change ‖WithLp.toLp 2 v‖ = euclidNorm v
      exact (euclidNorm_eq_piLp_norm v).symm
    have hnorm_w : euclidNorm (eEquiv.symm w) = ‖w‖ := by
      rw [euclidNorm_eq_piLp_norm]; rfl
    rw [hnorm_fw]
    rw [hnorm_w] at h1
    calc euclidNorm v ≤ ‖w‖ / c := (le_div_iff₀' hc).mpr h1
      _ ≤ 1 / c := div_le_div_of_nonneg_right hw hc.le
      _ = c⁻¹ := one_div c
  let μ : MeasureTheory.Measure E := MeasureTheory.volume
  have hmeas_le : μ (f '' Metric.closedBall (0 : E) 1) ≤ μ (Metric.closedBall (0 : E) c⁻¹) :=
    MeasureTheory.measure_mono hf_sub
  rw [MeasureTheory.Measure.addHaar_image_linearMap μ f (Metric.closedBall (0 : E) 1),
    hf_det] at hmeas_le
  have hball_smul : Metric.closedBall (0 : E) c⁻¹ = c⁻¹ • Metric.closedBall (0 : E) 1 := by
    ext w
    simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
    constructor
    · intro hw
      refine ⟨c • w, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
        calc c * ‖w‖ ≤ c * c⁻¹ := mul_le_mul_of_nonneg_left hw hc.le
          _ = 1 := mul_inv_cancel₀ hc.ne'
      · rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    · rintro ⟨u, hu, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
      calc c⁻¹ * ‖u‖ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left hu (inv_pos.mpr hc).le
        _ = c⁻¹ := mul_one _
  have hmeas_rhs : μ (Metric.closedBall (0 : E) c⁻¹) =
      ENNReal.ofReal (|c⁻¹| ^ r) * μ (Metric.closedBall (0 : E) 1) := by
    rw [hball_smul, MeasureTheory.Measure.addHaar_smul, finrank_euclideanSpace_fin]
    congr 1
    rw [abs_pow, ENNReal.ofReal_pow (abs_nonneg _)]
  rw [hmeas_rhs] at hmeas_le
  have hpos : 0 < μ (Metric.closedBall (0 : E) 1) :=
    lt_of_lt_of_le (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr one_pos))
      (MeasureTheory.measure_mono Metric.ball_subset_closedBall)
  have hne_top : μ (Metric.closedBall (0 : E) 1) ≠ ⊤ :=
    (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have hofReal : ENNReal.ofReal |M.det⁻¹| ≤ ENNReal.ofReal (|c⁻¹| ^ r) := by
    by_contra hlt
    push Not at hlt
    have hstrict := ENNReal.mul_lt_mul_right hpos.ne' hne_top hlt
    rw [mul_comm (μ _), mul_comm (μ _)] at hstrict
    exact not_lt_of_ge hmeas_le hstrict
  have hreal : |M.det⁻¹| ≤ |c⁻¹| ^ r :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal
  rw [abs_inv, abs_of_pos (inv_pos.mpr hc), inv_pow] at hreal
  have hdet_pos : 0 < |M.det| := abs_pos.mpr (isUnit_iff_ne_zero.mp hunit)
  have hcr_pos : 0 < c ^ r := pow_pos hc r
  exact (inv_le_inv₀ hdet_pos hcr_pos).mp hreal

/-- Entrywise rational rounding of a real matrix `M` to denominator `N`: `(⌊N * M i j⌋ : ℚ) / N`. -/
noncomputable def roundMatrixRat {r : ℕ} (N : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of fun i j ↦ (⌊(N : ℝ) * M i j⌋ : ℚ) / (N : ℚ)

/-- Real matrix corresponding to `roundMatrixRat N M`. -/
noncomputable def roundMatrix {r : ℕ} (N : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  (roundMatrixRat N M).map Rat.cast

/-- Formula relating `roundMatrix` and `roundMatrixRat`. -/
theorem roundMatrix_eq_map {r : ℕ} (N : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) :
    roundMatrix N M = (roundMatrixRat N M).map Rat.cast := by rfl

/-- Frobenius norm error bound for entrywise rational rounding to denominator `N ≥ 1`. -/
theorem frobNorm_roundMatrix_sub_le {r : ℕ} {N : ℕ} (hN : 1 ≤ N) (M : Matrix (Fin r) (Fin r) ℝ) :
    frobNorm (roundMatrix N M - M) ≤ (r : ℝ) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hentry : ∀ i j : Fin r, |(roundMatrix N M - M) i j| ≤ 1 / (N : ℝ) := fun i j ↦ by
    simp only [roundMatrix, roundMatrixRat, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply,
      Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    have hfl1 : (⌊(N : ℝ) * M i j⌋ : ℝ) ≤ (N : ℝ) * M i j := Int.floor_le _
    have hfl2 : (N : ℝ) * M i j - 1 < (⌊(N : ℝ) * M i j⌋ : ℝ) := Int.sub_one_lt_floor _
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hN_pos]
      have : (-(1 / (N : ℝ)) + M i j) * (N : ℝ) = (N : ℝ) * M i j - 1 := by
        field_simp [hN_pos.ne']; ring
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hN_pos]
      have : (1 / (N : ℝ) + M i j) * (N : ℝ) = (N : ℝ) * M i j + 1 := by
        field_simp [hN_pos.ne']; ring
      linarith
  have hsq : (frobNorm (roundMatrix N M - M)) ^ 2 ≤ ((r : ℝ) / (N : ℝ)) ^ 2 := by
    rw [frobNorm_sq]
    calc ∑ i : Fin r, ∑ j : Fin r, ((roundMatrix N M - M) i j) ^ 2
        ≤ ∑ _i : Fin r, ∑ _j : Fin r, (1 / (N : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2
      _ = ((r : ℝ) / (N : ℝ)) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  nlinarith [frobNorm_nonneg (roundMatrix N M - M), div_nonneg (Nat.cast_nonneg r) hN_pos.le]

/-! ## Orthogonal Projections, Full-Dimensionality, and Orthogonal Extensions -/

/-- Orthogonal projection residual `v - ∑_{j < k} ⟨u_j, v⟩ u_j` of `v : Fin r → ℝ` against an
orthonormal list `u : Fin k → (Fin r → ℝ)`. -/
def projResidual {r k : ℕ} (u : Fin k → (Fin r → ℝ)) (v : Fin r → ℝ) : Fin r → ℝ :=
  fun i ↦ v i - ∑ j : Fin k, (∑ m : Fin r, u j m * v m) * u j i

/-- Coordinate formula for `projResidual`. -/
theorem projResidual_apply {r k : ℕ} (u : Fin k → (Fin r → ℝ)) (v : Fin r → ℝ) (i : Fin r) :
    projResidual u v i = v i - ∑ j : Fin k, (∑ m : Fin r, u j m * v m) * u j i := by rfl

/-- Orthonormality predicate for a family `u : Fin k → (Fin r → ℝ)`. -/
def IsOrthonormalVecs {r k : ℕ} (u : Fin k → (Fin r → ℝ)) : Prop :=
  ∀ i j : Fin k, (∑ m : Fin r, u i m * u j m) = if i = j then 1 else 0

/-- Characterization of `IsOrthonormalVecs`. -/
theorem isOrthonormalVecs_iff {r k : ℕ} (u : Fin k → (Fin r → ℝ)) :
    IsOrthonormalVecs u ↔
      ∀ i j : Fin k, (∑ m : Fin r, u i m * u j m) = if i = j then 1 else 0 := by rfl

/-- Pythagoras identity for `projResidual` against an orthonormal family `u`. -/
theorem euclidNorm_sq_projResidual {r k : ℕ} {u : Fin k → (Fin r → ℝ)}
    (hu : IsOrthonormalVecs u) (v : Fin r → ℝ) :
    (euclidNorm (projResidual u v)) ^ 2 =
      (euclidNorm v) ^ 2 - ∑ j : Fin k, (∑ m : Fin r, u j m * v m) ^ 2 := by
  let c : Fin k → ℝ := fun j ↦ ∑ m : Fin r, u j m * v m
  have h1 : (euclidNorm (projResidual u v)) ^ 2 =
      ∑ i : Fin r, ((v i) ^ 2 - 2 * v i * (∑ j : Fin k, c j * u j i) +
        (∑ j : Fin k, c j * u j i) ^ 2) := by
    rw [euclidNorm_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [projResidual, c]; ring
  rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← euclidNorm_sq v]
  have hcross : ∑ i : Fin r, 2 * v i * (∑ j : Fin k, c j * u j i) = 2 * ∑ j : Fin k, (c j) ^ 2 := by
    have ha : ∀ i, 2 * v i * (∑ j : Fin k, c j * u j i) = ∑ j : Fin k, 2 * c j * (u j i * v i) :=
      fun i ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [ha]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    change 2 * c j * c j = 2 * (c j) ^ 2
    ring
  have hsq : ∑ i : Fin r, (∑ j : Fin k, c j * u j i) ^ 2 = ∑ j : Fin k, (c j) ^ 2 := by
    have hexp : ∀ i : Fin r, (∑ j : Fin k, c j * u j i) ^ 2 =
        ∑ j₁ : Fin k, ∑ j₂ : Fin k, c j₁ * c j₂ * (u j₁ i * u j₂ i) := fun i ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner : ∀ j₂ : Fin k,
        (∑ i : Fin r, c j₁ * c j₂ * (u j₁ i * u j₂ i)) =
          c j₁ * c j₂ * (if j₁ = j₂ then 1 else 0) := fun j₂ ↦ by
      rw [← Finset.mul_sum, hu j₁ j₂]
    simp_rw [hinner]
    rw [Finset.sum_eq_single j₁]
    · simp [sq]
    · intro j₂ _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ j₁) h
  rw [hcross, hsq]
  ring

/-- `projResidual u v` is orthogonal to every `u j` when `u` is orthonormal. -/
theorem dot_projResidual_eq_zero {r k : ℕ} {u : Fin k → (Fin r → ℝ)}
    (hu : IsOrthonormalVecs u) (v : Fin r → ℝ) (j : Fin k) :
    ∑ i : Fin r, u j i * projResidual u v i = 0 := by
  simp only [projResidual, mul_sub]
  rw [Finset.sum_sub_distrib]
  have h2 : ∑ i : Fin r, u j i * (∑ l : Fin k, (∑ m : Fin r, u l m * v m) * u l i) =
      ∑ i : Fin r, u j i * v i := by
    have hexp : ∀ i, u j i * (∑ l : Fin k, (∑ m : Fin r, u l m * v m) * u l i) =
        ∑ l : Fin k, (∑ m : Fin r, u l m * v m) * (u j i * u l i) := fun i ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ l : Fin k,
        (∑ i : Fin r, (∑ m : Fin r, u l m * v m) * (u j i * u l i)) =
          (∑ m : Fin r, u l m * v m) * (if j = l then 1 else 0) := fun l ↦ by
      rw [← Finset.mul_sum, hu j l]
    simp_rw [hinner]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · intro h; exact absurd (Finset.mem_univ j) h
  linarith

/-- Extending an orthonormal family `u : Fin k → (Fin r → ℝ)` (`k ≤ r`) to an `r × r` orthogonal
matrix `Q` (`Qᵀ * Q = 1`) whose first `k` columns are `u`. -/
theorem exists_orthogonal_completion {r k : ℕ} (hk : k ≤ r) {u : Fin k → (Fin r → ℝ)}
    (hu : IsOrthonormalVecs u) :
    ∃ Q : Matrix (Fin r) (Fin r) ℝ,
      Qᵀ * Q = 1 ∧
      ∀ j : Fin k, ∀ i : Fin r, Q i ⟨j.val, by omega⟩ = u j i := by
  classical
  let v : Fin r → EuclideanSpace ℝ (Fin r) := fun idx ↦
    if h : idx.val < k then WithLp.toLp 2 (u ⟨idx.val, h⟩) else 0
  let s : Set (Fin r) := {idx | idx.val < k}
  have hv_ortho : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i.val < k := hi
    have hj' : j.val < k := hj
    have hvi : v i = WithLp.toLp 2 (u ⟨i.val, hi'⟩) := by simp [v, hi']
    have hvj : v j = WithLp.toLp 2 (u ⟨j.val, hj'⟩) := by simp [v, hj']
    simp only [Set.domRestrict_apply, hvi, hvj, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hcomm : ∑ m : Fin r, (WithLp.toLp 2 (u ⟨j.val, hj'⟩)).ofLp m *
        (WithLp.toLp 2 (u ⟨i.val, hi'⟩)).ofLp m =
        ∑ m : Fin r, u ⟨i.val, hi'⟩ m * u ⟨j.val, hj'⟩ m :=
      Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [hcomm, hu ⟨i.val, hi'⟩ ⟨j.val, hj'⟩]
    by_cases hij : i = j
    · subst hij; simp
    · have hne1 : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Subtype.val h)
      have hne2 : (⟨i.val, hi'⟩ : Fin k) ≠ ⟨j.val, hj'⟩ := fun h ↦
        hij (Fin.ext (congrArg (fun x : Fin k ↦ x.val) h))
      simp [hne1, hne2]
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  let Q : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ (b j).ofLp i
  refine ⟨Q, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ∑ m : Fin r, Qᵀ i m * Q m j = @inner ℝ _ _ (b j) (b i) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [Q, RCLike.inner_apply]
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal j i]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  · intro j i
    have hmem : (⟨j.val, by omega⟩ : Fin r) ∈ s := j.isLt
    have hbj := hb ⟨j.val, by omega⟩ hmem
    simp only [Q, Matrix.of_apply, hbj, v, j.isLt, ↓reduceDIte]

/-- Full-dimensionality certificate (`main.tex:696`): if `C` is convex and contains `x₀` plus `r`
points `x j` whose residuals against an orthonormal family `u` satisfy `⟨u_i, x_j - x₀⟩ = 0` for
`j < i` and `⟨u_i, x_i - x₀⟩ > 0`, then `C` has nonempty interior. -/
theorem full_dim_of_orthonormal_residuals {r : ℕ} (hr : 1 ≤ r) {C : Set (Fin r → ℝ)}
    (hconv : Convex ℝ C) {x₀ : Fin r → ℝ} (hx₀ : x₀ ∈ C)
    {x : Fin r → (Fin r → ℝ)} (hx : ∀ j, x j ∈ C)
    {u : Fin r → (Fin r → ℝ)}
    (hupper : ∀ i j : Fin r, j < i → ∑ m, u i m * (x j m - x₀ m) = 0)
    (hdiag : ∀ i : Fin r, 0 < ∑ m, u i m * (x i m - x₀ m)) :
    (interior C).Nonempty := by
  let A : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun m j ↦ x j m - x₀ m
  let U : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i m ↦ u i m
  let UA : Matrix (Fin r) (Fin r) ℝ := U * A
  have hUA_tri : UA.BlockTriangular id := by
    intro i j hij
    change ∑ m : Fin r, u i m * (x j m - x₀ m) = 0
    exact hupper i j hij
  have hUA_det_pos : 0 < UA.det := by
    rw [Matrix.det_of_isUpperTriangular hUA_tri]
    exact Finset.prod_pos fun i _ ↦ hdiag i
  have hA_unit : IsUnit A.det := by
    have hmul : U.det * A.det = UA.det := (Matrix.det_mul U A).symm
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at hmul; linarith
  -- Map the open simplex inball into `C` via `y ↦ x₀ + A y`.
  let rad : ℝ := 1 / ((r : ℝ) + Real.sqrt (r : ℝ))
  let c : Fin r → ℝ := fun _ ↦ rad
  have hrad_pos : 0 < rad :=
    div_pos one_pos (by have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr; positivity)
  let V : Set (Fin r → ℝ) := {z | euclidNorm (A⁻¹.mulVec (z - x₀) - c) < rad}
  have hV_open : IsOpen V := by
    have hcont : Continuous (fun z : Fin r → ℝ ↦ euclidNorm (A⁻¹.mulVec (z - x₀) - c)) := by
      have hlin : Continuous (fun z : Fin r → ℝ ↦ A⁻¹.mulVec (z - x₀) - c) :=
        continuous_pi fun i ↦ by
          simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
          exact (continuous_finsetSum _ fun j _ ↦
            continuous_const.mul ((continuous_apply j).sub continuous_const)).sub continuous_const
      have hnorm : Continuous (fun y : Fin r → ℝ ↦ euclidNorm y) := by
        simp_rw [euclidNorm_eq_piLp_norm]
        exact continuous_norm.comp (EuclideanSpace.equiv (Fin r) ℝ).symm.continuous_toFun
      exact hnorm.comp hlin
    exact isOpen_lt hcont continuous_const
  have hV_sub : V ⊆ C := by
    intro z hz
    let y : Fin r → ℝ := A⁻¹.mulVec (z - x₀)
    have hy_in : y ∈ euclidBall c rad := mem_euclidBall_iff.mpr (le_of_lt hz)
    obtain ⟨hy_nn, hy_sum⟩ := stdSimplex_contains_inball hr y hy_in
    let pts : Fin (r + 1) → (Fin r → ℝ) := Fin.cons x₀ x
    let w : Fin (r + 1) → ℝ := Fin.cons (1 - ∑ j, y j) y
    have hmem : ∑ idx : Fin (r + 1), w idx • pts idx ∈ C := by
      refine hconv.sum_mem (fun idx _ ↦ ?_) ?_ (fun idx _ ↦ ?_)
      · refine Fin.cases (by simp [w]; linarith) (fun j ↦ by simp [w, hy_nn j]) idx
      · rw [Fin.sum_univ_succ]; simp [w]
      · refine Fin.cases (by simp [pts, hx₀]) (fun j ↦ by simp [pts, hx j]) idx
    have heq : ∑ idx : Fin (r + 1), w idx • pts idx = z := by
      have hAy : A.mulVec y = z - x₀ := by
        dsimp only [y]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_unit, Matrix.one_mulVec]
      ext m
      rw [Finset.sum_apply, Fin.sum_univ_succ]
      simp only [w, pts, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      have hsub : (∑ j : Fin r, (x j m - x₀ m) * y j) = z m - x₀ m := by
        simpa [A, Matrix.mulVec, dotProduct] using congrFun hAy m
      have hre : (∑ j : Fin r, (x j m - x₀ m) * y j) =
          (∑ j : Fin r, y j * x j m) - (∑ j : Fin r, y j) * x₀ m := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    rwa [heq] at hmem
  refine ⟨x₀ + A.mulVec c, interior_maximal hV_sub hV_open ?_⟩
  change euclidNorm (A⁻¹.mulVec (x₀ + A.mulVec c - x₀) - c) < rad
  rw [add_sub_cancel_left, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_unit,
    Matrix.one_mulVec, sub_self, euclidNorm_zero]
  exact hrad_pos

/-! ## Lemma 21 Geometry: Thin Rational Ellipsoid and Minkowski Reduction -/

/-- Pure geometric core of Lemma 21 (`lemthindimensionreduction`, `main.tex:695–727`):
given an orthogonal matrix `Q` whose first `k < r` columns span `lin(C - C)` (`C ⊆ B₂(a₀, R_out)`,
`x₀ ∈ C`), the rationally rounded thin ellipsoid `B = Q̃⁻ᵀ diag(L I_k, ε I_{r-k})` contains
`C - x₀`, and Minkowski's first theorem guarantees a primitive integer vector `a` with
`4 ‖Bᵀ a‖₂ ≤ 1`, hence `dirWidth C a ≤ 1/2`. -/
theorem thin_dimension_reduction_geom {r k : ℕ} (hr : 1 ≤ r) (hk : k < r)
    {C : Set (Fin r → ℝ)} (hcomp : IsCompact C) {a₀ x₀ : Fin r → ℝ} {Rout : ℝ}
    (hball : C ⊆ euclidBall a₀ Rout) (hx₀ : x₀ ∈ C)
    (Q : Matrix (Fin r) (Fin r) ℝ) (hQ : Qᵀ * Q = 1)
    (hvanish : ∀ x ∈ C, ∀ j : Fin r, k ≤ j.val → (Qᵀ.mulVec (x - x₀)) j = 0) :
    let R : ℝ := (2 * Nat.ceil Rout + 1 : ℕ)
    let L : ℝ := 4 * R
    let ε : ℝ := (16 * (r : ℝ) * L)⁻¹ ^ r
    let N : ℕ := Nat.ceil (4 * (r : ℝ) * R / ε) + 1
    let Qt : Matrix (Fin r) (Fin r) ℝ := roundMatrix N Q
    let diagB : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal fun j : Fin r ↦ if j.val < k then L else ε
    let B : Matrix (Fin r) (Fin r) ℝ := Qt⁻¹ᵀ * diagB
    IsUnit Qt.det ∧ IsUnit B.det ∧
      (∀ x ∈ C, euclidNorm (B⁻¹.mulVec (x - x₀)) < 1) ∧
      (∃ a : Fin r → ℤ, IsPrimitive a ∧
        4 * euclidNorm (Bᵀ.mulVec (fun i ↦ (a i : ℝ))) ≤ 1) ∧
      (∀ a : Fin r → ℤ, 4 * euclidNorm (Bᵀ.mulVec (fun i ↦ (a i : ℝ))) ≤ 1 →
        dirWidth C a ≤ 1 / 2) := by
  classical
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  intro R L ε N Qt diagB B
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hR_ge1 : (1 : ℝ) ≤ R := by
    dsimp only [R]; exact_mod_cast Nat.le_add_left 1 (2 * Nat.ceil Rout)
  have hR_pos : 0 < R := by linarith
  have hL_ge4 : 4 ≤ L := by dsimp only [L]; linarith
  have hL_pos : 0 < L := by linarith
  have hbase_ge : 64 ≤ 16 * (r : ℝ) * L := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 64 := by
    dsimp only [ε]
    have h1 : (16 * (r : ℝ) * L)⁻¹ ≤ 1 / 64 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hbase_ge
    exact (pow_le_of_le_one (by positivity) (by linarith) (by omega)).trans h1
  have hN_pos : 1 ≤ N := Nat.le_add_left 1 _
  have hN_gt : 4 * (r : ℝ) * R / ε < (N : ℝ) := by
    have h1 := Nat.le_ceil (4 * (r : ℝ) * R / ε)
    have h2 : (Nat.ceil (4 * (r : ℝ) * R / ε) : ℝ) < (N : ℝ) := by
      dsimp only [N]; push_cast; linarith
    linarith
  -- Step 1: Frobenius error `‖Qt - Q‖_F < ε / (4 R) < 1/2`.
  have hfrob_lt : frobNorm (Qt - Q) < ε / (4 * R) := by
    have h1 := frobNorm_roundMatrix_sub_le hN_pos Q
    have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have h2 : (r : ℝ) / (N : ℝ) < ε / (4 * R) := by
      rw [div_lt_div_iff₀ hN_rpos (by positivity)]
      have h3 := (div_lt_iff₀ hε_pos).mp hN_gt
      linarith
    exact lt_of_le_of_lt h1 h2
  have hfrob_half : frobNorm (Qt - Q) < 1 / 2 := by
    have h1 : ε / (4 * R) ≤ 1 / 256 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  -- Orthogonality of `Q` preserves `euclidNorm`.
  have hQ_norm : ∀ v : Fin r → ℝ, euclidNorm (Q.mulVec v) = euclidNorm v := fun v ↦ by
    have hsq : (euclidNorm (Q.mulVec v)) ^ 2 = (euclidNorm v) ^ 2 := by
      rw [euclidNorm_sq, euclidNorm_sq]
      have hdot : (∑ i, (Q.mulVec v i) ^ 2) = dotProduct (Q.mulVec v) (Q.mulVec v) := by
        simp [dotProduct, sq]
      rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
      simp [dotProduct, sq]
    nlinarith [euclidNorm_nonneg (Q.mulVec v), euclidNorm_nonneg v]
  have hQ_unit : IsUnit Q.det := by
    have h := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at h; exact zero_ne_one h
  have hQQ_T : Q * Qᵀ = 1 := by
    have hinv : Q⁻¹ = Qᵀ := Matrix.inv_eq_left_inv hQ
    rw [← hinv, Matrix.mul_nonsing_inv Q hQ_unit]
  have hQT_norm : ∀ v : Fin r → ℝ, euclidNorm (Qᵀ.mulVec v) = euclidNorm v := fun v ↦ by
    have hsq : (euclidNorm (Qᵀ.mulVec v)) ^ 2 = (euclidNorm v) ^ 2 := by
      rw [euclidNorm_sq, euclidNorm_sq]
      have hdot : (∑ i, (Qᵀ.mulVec v i) ^ 2) = dotProduct (Qᵀ.mulVec v) (Qᵀ.mulVec v) := by
        simp [dotProduct, sq]
      rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hQQ_T, Matrix.one_mulVec]
      simp [dotProduct, sq]
    nlinarith [euclidNorm_nonneg (Qᵀ.mulVec v), euclidNorm_nonneg v]
  -- Step 2: Lower bound `‖Qt v‖₂ ≥ (1/2) ‖v‖₂`, so `IsUnit Qt.det` and `(1/2)^r ≤ |det Qt|`.
  have hQt_low : ∀ v : Fin r → ℝ, (1 / 2 : ℝ) * euclidNorm v ≤ euclidNorm (Qt.mulVec v) := by
    intro v
    have htri : euclidNorm (Q.mulVec v) ≤
        euclidNorm (Qt.mulVec v) + euclidNorm ((Qt - Q).mulVec v) := by
      have hsub : Q.mulVec v = Qt.mulVec v - (Qt - Q).mulVec v := by
        rw [Matrix.sub_mulVec]; ext i; simp
      rw [hsub]
      calc euclidNorm (Qt.mulVec v - (Qt - Q).mulVec v)
          = euclidNorm (Qt.mulVec v + -((Qt - Q).mulVec v)) := by rw [sub_eq_add_neg]
        _ ≤ euclidNorm (Qt.mulVec v) + euclidNorm (-((Qt - Q).mulVec v)) := euclidNorm_add_le _ _
        _ = euclidNorm (Qt.mulVec v) + euclidNorm ((Qt - Q).mulVec v) := by rw [euclidNorm_neg]
    have herr : euclidNorm ((Qt - Q).mulVec v) ≤ (1 / 2 : ℝ) * euclidNorm v := by
      calc euclidNorm ((Qt - Q).mulVec v)
          ≤ frobNorm (Qt - Q) * euclidNorm v := euclidNorm_mulVec_le_frobNorm _ _
        _ ≤ (1 / 2 : ℝ) * euclidNorm v :=
            mul_le_mul_of_nonneg_right hfrob_half.le (euclidNorm_nonneg v)
    rw [hQ_norm v] at htri
    linarith
  obtain ⟨hQt_unit, hQt_det_ge⟩ := abs_det_ge_of_lower_bound Qt (by norm_num) hQt_low
  -- Step 3: `IsUnit B.det` and explicit `B⁻¹ = diagB⁻¹ * Qtᵀ`.
  have hdiag_unit : IsUnit diagB.det := by
    rw [Matrix.det_diagonal]
    refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
    split_ifs <;> positivity
  have hB_unit : IsUnit B.det := by
    dsimp only [B]
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv]
    exact (isUnit_iff_ne_zero.mpr (by
      rw [Ring.inverse_eq_inv']
      exact inv_ne_zero (isUnit_iff_ne_zero.mp hQt_unit))).mul hdiag_unit
  let diagBinv : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.diagonal fun j : Fin r ↦ if j.val < k then L⁻¹ else ε⁻¹
  have hB_inv : B⁻¹ = diagBinv * Qtᵀ := by
    refine Matrix.inv_eq_left_inv ?_
    have h1 : diagBinv * diagB = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h1 h2
      · exact inv_mul_cancel₀ hL_pos.ne'
      · exact inv_mul_cancel₀ hε_pos.ne'
      · rfl
    have h2 : Qtᵀ * Qt⁻¹ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul Qt hQt_unit, Matrix.transpose_one]
    calc (diagBinv * Qtᵀ) * (Qt⁻¹ᵀ * diagB)
        = diagBinv * (Qtᵀ * Qt⁻¹ᵀ) * diagB := by simp [Matrix.mul_assoc]
      _ = diagBinv * diagB := by rw [h2, Matrix.mul_one]
      _ = 1 := h1
  -- Step 4: Containment `∀ x ∈ C, euclidNorm (B⁻¹ (x - x₀)) < 1`.
  have hcontain : ∀ x ∈ C, euclidNorm (B⁻¹.mulVec (x - x₀)) < 1 := by
    intro x hx
    have hdist_R : euclidNorm (x - x₀) ≤ R := by
      have hx1 : euclidNorm (x - a₀) ≤ Rout := mem_euclidBall_iff.mp (hball hx)
      have hx0 : euclidNorm (x₀ - a₀) ≤ Rout := mem_euclidBall_iff.mp (hball hx₀)
      have htri : euclidNorm (x - x₀) ≤ 2 * Rout := by
        calc euclidNorm (x - x₀)
            ≤ euclidNorm (x - a₀) + euclidNorm (a₀ - x₀) := euclidNorm_sub_le x a₀ x₀
          _ = euclidNorm (x - a₀) + euclidNorm (x₀ - a₀) := by rw [euclidNorm_sub_comm a₀ x₀]
          _ ≤ Rout + Rout := add_le_add hx1 hx0
          _ = 2 * Rout := by ring
      have hceil : Rout ≤ (Nat.ceil Rout : ℝ) := Nat.le_ceil Rout
      dsimp only [R]; push_cast; linarith
    have hfrob_T : frobNorm (Qt - Q)ᵀ = frobNorm (Qt - Q) := by
      have hsq : (frobNorm (Qt - Q)ᵀ) ^ 2 = (frobNorm (Qt - Q)) ^ 2 := by
        rw [frobNorm_sq, frobNorm_sq, Finset.sum_comm]
        rfl
      nlinarith [frobNorm_nonneg (Qt - Q)ᵀ, frobNorm_nonneg (Qt - Q)]
    have herr_vec : euclidNorm ((Qt - Q)ᵀ.mulVec (x - x₀)) ≤ ε / 4 := by
      calc euclidNorm ((Qt - Q)ᵀ.mulVec (x - x₀))
          ≤ frobNorm (Qt - Q)ᵀ * euclidNorm (x - x₀) := euclidNorm_mulVec_le_frobNorm _ _
        _ = frobNorm (Qt - Q) * euclidNorm (x - x₀) := by rw [hfrob_T]
        _ ≤ (ε / (4 * R)) * R :=
          mul_le_mul hfrob_lt.le hdist_R (euclidNorm_nonneg _) (by positivity)
        _ = ε / 4 := by field_simp [hR_pos.ne']
    have hQtT_vec : euclidNorm (Qtᵀ.mulVec (x - x₀)) ≤ (3 / 2 : ℝ) * R := by
      have hsplit : Qtᵀ.mulVec (x - x₀) = Qᵀ.mulVec (x - x₀) + (Qt - Q)ᵀ.mulVec (x - x₀) := by
        rw [Matrix.transpose_sub, Matrix.sub_mulVec]; ext i; simp
      rw [hsplit]
      calc euclidNorm (Qᵀ.mulVec (x - x₀) + (Qt - Q)ᵀ.mulVec (x - x₀))
          ≤ euclidNorm (Qᵀ.mulVec (x - x₀)) + euclidNorm ((Qt - Q)ᵀ.mulVec (x - x₀)) :=
            euclidNorm_add_le _ _
        _ = euclidNorm (x - x₀) + euclidNorm ((Qt - Q)ᵀ.mulVec (x - x₀)) := by rw [hQT_norm]
        _ ≤ R + ε / 4 := add_le_add hdist_R herr_vec
        _ ≤ (3 / 2 : ℝ) * R := by linarith
    have hsq_lt : (euclidNorm (B⁻¹.mulVec (x - x₀))) ^ 2 < 1 := by
      rw [hB_inv, ← Matrix.mulVec_mulVec, euclidNorm_sq]
      have hsplit_sum :
          (∑ j : Fin r, ((diagBinv.mulVec (Qtᵀ.mulVec (x - x₀))) j) ^ 2) =
            (∑ j : Fin r, if j.val < k then (L⁻¹ * (Qtᵀ.mulVec (x - x₀)) j) ^ 2 else 0) +
            (∑ j : Fin r, if k ≤ j.val then (ε⁻¹ * (Qtᵀ.mulVec (x - x₀)) j) ^ 2 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [diagBinv, Matrix.mulVec_diagonal]
        by_cases hj : j.val < k
        · have hnot : ¬(k ≤ j.val) := by omega
          simp [hj, hnot]
        · have hge : k ≤ j.val := by omega
          simp [hj, hge]
      rw [hsplit_sum]
      have hpart1 : (∑ j : Fin r, if j.val < k then (L⁻¹ * (Qtᵀ.mulVec (x - x₀)) j) ^ 2 else 0) ≤
          9 / 64 := by
        calc _ ≤ ∑ j : Fin r, (L⁻¹) ^ 2 * ((Qtᵀ.mulVec (x - x₀)) j) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ by
                split_ifs
                · rw [mul_pow]
                · positivity
          _ = (L⁻¹) ^ 2 * (euclidNorm (Qtᵀ.mulVec (x - x₀))) ^ 2 := by
              rw [← Finset.mul_sum, euclidNorm_sq]
          _ ≤ (L⁻¹) ^ 2 * ((3 / 2 : ℝ) * R) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (euclidNorm_nonneg _) hQtT_vec 2) (by positivity)
          _ = 9 / 64 := by dsimp only [L]; field_simp [hR_pos.ne']; ring
      have hpart2 : (∑ j : Fin r, if k ≤ j.val then (ε⁻¹ * (Qtᵀ.mulVec (x - x₀)) j) ^ 2 else 0) ≤
          1 / 16 := by
        calc _ ≤ ∑ j : Fin r, (ε⁻¹) ^ 2 * (((Qt - Q)ᵀ.mulVec (x - x₀)) j) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ by
                split_ifs with hj
                · have hq0 := hvanish x hx j hj
                  have heq : (Qtᵀ.mulVec (x - x₀)) j = ((Qt - Q)ᵀ.mulVec (x - x₀)) j := by
                    rw [Matrix.transpose_sub, Matrix.sub_mulVec, Pi.sub_apply, hq0, sub_zero]
                  rw [heq, mul_pow]
                · positivity
          _ = (ε⁻¹) ^ 2 * (euclidNorm ((Qt - Q)ᵀ.mulVec (x - x₀))) ^ 2 := by
              rw [← Finset.mul_sum, euclidNorm_sq]
          _ ≤ (ε⁻¹) ^ 2 * (ε / 4) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (euclidNorm_nonneg _) herr_vec 2) (by positivity)
          _ = 1 / 16 := by field_simp [hε_pos.ne']; ring
      linarith
    nlinarith [euclidNorm_nonneg (B⁻¹.mulVec (x - x₀))]
  -- Step 5: Determinant bound `|det B| ≤ (1 / (8 r))^r` and Minkowski first theorem.
  have hdetB_le : |B.det| ≤ (1 / (8 * (r : ℝ))) ^ r := by
    have hdiag_det : |diagB.det| ≤ L ^ (r - 1) * ε := by
      rw [Matrix.det_diagonal, Finset.abs_prod]
      have hprod_split : (∏ j : Fin r, |if j.val < k then L else ε|) ≤ L ^ (r - 1) * ε := by
        let jLast : Fin r := ⟨r - 1, by omega⟩
        have hlast : ¬(jLast.val < k) := by dsimp [jLast]; omega
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jLast)]
        simp only [hlast, ↓reduceIte, abs_of_pos hε_pos]
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ hε_pos.le
        calc ∏ j ∈ Finset.univ.erase jLast, |if j.val < k then L else ε|
            ≤ ∏ _j ∈ Finset.univ.erase jLast, L := by
              refine Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ ?_
              split_ifs
              · rw [abs_of_pos hL_pos]
              · rw [abs_of_pos hε_pos]; linarith
          _ = L ^ (r - 1) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ jLast),
                Finset.card_univ, Fintype.card_fin]
      exact hprod_split
    have hBdet : |B.det| = |Qt.det|⁻¹ * |diagB.det| := by
      dsimp only [B]
      rw [Matrix.det_mul, abs_mul, Matrix.det_transpose, Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv', abs_inv]
    have hQt_inv : |Qt.det|⁻¹ ≤ 2 ^ r := by
      have h1 : (1 / 2 : ℝ) ^ r ≤ |Qt.det| := hQt_det_ge
      rw [one_div, inv_pow] at h1
      have h2 := (inv_le_inv₀ (abs_pos.mpr (isUnit_iff_ne_zero.mp hQt_unit)) (by positivity)).mpr h1
      rwa [inv_inv] at h2
    calc |B.det| = |Qt.det|⁻¹ * |diagB.det| := hBdet
      _ ≤ 2 ^ r * (L ^ (r - 1) * ε) :=
          mul_le_mul hQt_inv hdiag_det (abs_nonneg _) (by positivity)
      _ ≤ 2 ^ r * (L ^ r * ε) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hε_pos.le) (by positivity)
          exact pow_le_pow_right₀ (by linarith) (Nat.sub_le r 1)
      _ = (1 / (8 * (r : ℝ))) ^ r := by
          dsimp only [ε]
          rw [← mul_pow, ← mul_pow]
          congr 1
          field_simp [hL_pos.ne', hr_pos.ne']
          ring
  have hminkowski : ∃ a : Fin r → ℤ, IsPrimitive a ∧
      4 * euclidNorm (Bᵀ.mulVec (fun i ↦ (a i : ℝ))) ≤ 1 := by
    let eBT : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) :=
      LinearEquiv.ofLinearMap Bᵀ.mulVecLin B⁻¹ᵀ.mulVecLin
        (LinearMap.ext fun v ↦ by
          simp [Matrix.nonsing_inv_mul B hB_unit])
        (LinearMap.ext fun v ↦ by
          simp [Matrix.mul_nonsing_inv B hB_unit])
    let bR : Module.Basis (Fin r) ℝ (Fin r → ℝ) := (Pi.basisFun ℝ (Fin r)).map eBT
    have hbR_apply : ∀ j : Fin r, bR j = Bᵀ.mulVec (Pi.single j 1) := fun j ↦ by
      simp [bR, eBT, Pi.basisFun_apply]
    let Lat : Submodule ℤ (Fin r → ℝ) := Submodule.span ℤ (Set.range bR)
    have : DiscreteTopology Lat := inferInstance
    have : IsZLattice ℝ Lat := ⟨ZSpan.span_top bR⟩
    let fZ : (Fin r → ℤ) →ₗ[ℤ] Lat :=
      { toFun := fun z ↦ ⟨∑ j : Fin r, z j • bR j,
            Submodule.sum_mem _ fun j _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
        map_add' := fun z₁ z₂ ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
        map_smul' := fun c z ↦ Subtype.ext (by simp [Finset.smul_sum, mul_smul]) }
    have hfZ_inj : Function.Injective fZ := fun z₁ z₂ h ↦ by
      have h1 : ∑ j : Fin r, (z₁ j : ℝ) • bR j = ∑ j : Fin r, (z₂ j : ℝ) • bR j := by
        have hv := congrArg Subtype.val h
        simpa [fZ, Int.cast_smul_eq_zsmul] using hv
      ext j
      have h2 := congrArg (fun x ↦ bR.repr x j) h1
      have h3 : (z₁ j : ℝ) = (z₂ j : ℝ) := by
        simpa [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using h2
      exact_mod_cast h3
    have hfZ_surj : Function.Surjective fZ := fun ⟨x, hx⟩ ↦ by
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      rcases hx with ⟨z, rfl⟩
      exact ⟨z, Subtype.ext rfl⟩
    let bZ : Module.Basis (Fin r) ℤ Lat :=
      (Pi.basisFun ℤ (Fin r)).map (LinearEquiv.ofBijective fZ ⟨hfZ_inj, hfZ_surj⟩)
    have hbZ_coe : ∀ j : Fin r, (bZ j : Fin r → ℝ) = bR j := fun j ↦ by
      simp only [bZ, Module.Basis.map_apply, Pi.basisFun_apply]
      change (∑ l : Fin r, (Pi.single j (1 : ℤ) : Fin r → ℤ) l • bR l) = bR j
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl; simp [Pi.single_eq_of_ne hl]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hcov : ZLattice.covolume Lat = |B.det| := by
      rw [ZLattice.covolume_eq_det Lat bZ]
      have hmat : Matrix.of ((↑) ∘ bZ) = B := by
        ext i j
        simp only [Matrix.of_apply, Function.comp_apply, hbZ_coe, hbR_apply,
          Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [Pi.single_eq_of_ne hl]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hmat]
    obtain ⟨v, hvL, hv_ne, hv_norm⟩ := ZLattice.exists_ne_zero_mem_norm_le_covolume_rpow Lat
    rw [Fintype.card_fin, hcov] at hv_norm
    rw [Submodule.mem_span_range_iff_exists_fun] at hvL
    rcases hvL with ⟨a₀, ha₀_eq⟩
    have hv_eq : v = Bᵀ.mulVec (fun i ↦ (a₀ i : ℝ)) := by
      rw [← ha₀_eq]
      ext m
      simp only [Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, hbR_apply,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro l _ hl; simp [Pi.single_eq_of_ne hl]
      · intro h; exact absurd (Finset.mem_univ j) h
    have ha₀_ne : a₀ ≠ 0 := by
      intro h0; apply hv_ne; rw [hv_eq, h0]
      have hzero : (fun _ : Fin r ↦ ((0 : ℤ) : ℝ)) = 0 := by ext; simp
      rw [show (fun i : Fin r ↦ ((0 : Fin r → ℤ) i : ℝ)) = 0 from hzero, Matrix.mulVec_zero]
    obtain ⟨g, a, hg_pos, ha_prim, hmul⟩ := exists_primitive_scaling ha₀_ne
    refine ⟨a, ha_prim, ?_⟩
    have hscale : euclidNorm (Bᵀ.mulVec (fun i ↦ (a₀ i : ℝ))) =
        (g : ℝ) * euclidNorm (Bᵀ.mulVec (fun i ↦ (a i : ℝ))) := by
      have hvec : Bᵀ.mulVec (fun i ↦ (a₀ i : ℝ)) = (g : ℝ) • Bᵀ.mulVec (fun i ↦ (a i : ℝ)) := by
        ext m
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hmul j]; push_cast; ring
      rw [hvec, euclidNorm_smul, abs_of_pos (Nat.cast_pos.mpr hg_pos)]
    have hnorm_euclid : euclidNorm v ≤ Real.sqrt (r : ℝ) * ‖v‖ := by
      have hsq : (euclidNorm v) ^ 2 ≤ (Real.sqrt (r : ℝ) * ‖v‖) ^ 2 := by
        rw [euclidNorm_sq, mul_pow, Real.sq_sqrt hr_pos.le]
        calc ∑ i : Fin r, (v i) ^ 2
            ≤ ∑ _i : Fin r, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i) 2
          _ = (r : ℝ) * ‖v‖ ^ 2 := by simp
      nlinarith [euclidNorm_nonneg v, mul_nonneg (Real.sqrt_nonneg (r : ℝ)) (norm_nonneg v)]
    have hrpow_le : |B.det| ^ ((r : ℝ)⁻¹) ≤ 1 / (8 * (r : ℝ)) := by
      calc |B.det| ^ ((r : ℝ)⁻¹)
          ≤ ((1 / (8 * (r : ℝ))) ^ r) ^ ((r : ℝ)⁻¹) :=
            Real.rpow_le_rpow (abs_nonneg _) hdetB_le (by positivity)
        _ = 1 / (8 * (r : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_inv_cancel₀ hr_pos.ne', Real.rpow_one]
    have hv_euclid : euclidNorm v ≤ 1 / 8 := by
      have h1 : euclidNorm v ≤ Real.sqrt (r : ℝ) * (1 / (8 * (r : ℝ))) :=
        hnorm_euclid.trans (mul_le_mul_of_nonneg_left (hv_norm.trans hrpow_le) (Real.sqrt_nonneg _))
      have hsq : Real.sqrt (r : ℝ) ≤ (r : ℝ) := by
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        nlinarith [Real.sq_sqrt hr_pos.le, Real.sqrt_nonneg (r : ℝ)]
      have h2 : Real.sqrt (r : ℝ) * (1 / (8 * (r : ℝ))) ≤ 1 / 8 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
      exact h1.trans h2
    have hg_ge : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    rw [hv_eq, hscale] at hv_euclid
    nlinarith [euclidNorm_nonneg (Bᵀ.mulVec (fun i ↦ (a i : ℝ)))]
  refine ⟨hQt_unit, hB_unit, hcontain, hminkowski, ?_⟩
  intro a ha_bound
  refine dirWidth_le_of_bound hcomp ⟨x₀, hx₀⟩ a fun x₁ hx₁ x₂ hx₂ ↦ ?_
  let y₁ : Fin r → ℝ := B⁻¹.mulVec (x₁ - x₀)
  let y₂ : Fin r → ℝ := B⁻¹.mulVec (x₂ - x₀)
  have hBdiff : B.mulVec (y₁ - y₂) = x₁ - x₂ := by
    dsimp only [y₁, y₂]
    rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_unit,
      Matrix.one_mulVec]
    ext i; simp
  have hdot : ∑ i, (a i : ℝ) * (x₁ i - x₂ i) =
      ∑ i, (Bᵀ.mulVec (fun j ↦ (a j : ℝ))) i * (y₁ i - y₂ i) := by
    have h1 : dotProduct (fun j ↦ (a j : ℝ)) (x₁ - x₂) =
        dotProduct (Bᵀ.mulVec (fun j ↦ (a j : ℝ))) (y₁ - y₂) := by
      rw [← hBdiff, Matrix.dotProduct_mulVec]
      have hvec : Matrix.vecMul (fun j ↦ (a j : ℝ)) B = Bᵀ.mulVec (fun j ↦ (a j : ℝ)) := by
        ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [hvec]
    exact h1
  rw [hdot]
  have hcs : ∑ i, (Bᵀ.mulVec (fun j ↦ (a j : ℝ))) i * (y₁ i - y₂ i) ≤
      euclidNorm (Bᵀ.mulVec (fun j ↦ (a j : ℝ))) * euclidNorm (y₁ - y₂) := by
    have hinner := real_inner_le_norm (WithLp.toLp 2 (Bᵀ.mulVec (fun j ↦ (a j : ℝ))))
      (WithLp.toLp 2 (y₁ - y₂))
    rw [← euclidNorm_eq_piLp_norm, ← euclidNorm_eq_piLp_norm] at hinner
    simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using hinner
  have hy_norm : euclidNorm (y₁ - y₂) ≤ 2 := by
    have h1 : euclidNorm (y₁ - y₂) ≤ euclidNorm y₁ + euclidNorm y₂ := by
      calc euclidNorm (y₁ - y₂) = euclidNorm (y₁ + -y₂) := by rw [sub_eq_add_neg]
        _ ≤ euclidNorm y₁ + euclidNorm (-y₂) := euclidNorm_add_le _ _
        _ = euclidNorm y₁ + euclidNorm y₂ := by rw [euclidNorm_neg]
    linarith [hcontain x₁ hx₁, hcontain x₂ hx₂]
  have hprod : euclidNorm (Bᵀ.mulVec (fun j ↦ (a j : ℝ))) * euclidNorm (y₁ - y₂) ≤
      (1 / 4 : ℝ) * 2 :=
    mul_le_mul (by linarith) hy_norm (euclidNorm_nonneg _) (by norm_num)
  linarith

end Papers.arxiv_2608_00795
