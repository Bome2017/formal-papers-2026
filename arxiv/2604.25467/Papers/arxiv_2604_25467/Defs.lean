module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchen Zhu, Zhengyang Huang, Yuqi Xu,
   Peijin Li, "Subspace Optimization for Efficient Federated Learning under Heterogeneous Data",
   arXiv:2604.25467 (v1), https://arxiv.org/abs/2604.25467v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.Probability.ProductMeasure

/-!
# Definitions, Projector Geometry, and Standing Assumptions for SSF

Core subspace projection geometry, federated objective definitions, and standing assumptions
(`ass:A1`--`ass:A3`) for Subspace-SCAFFOLD (SSF).

## Main declarations

* Subspace projections: `subspaceRatio`, `projMat`, `xProj`, `xRes`, orthogonality,
  contraction, and expectation identities for orthonormal projection matrices
  `P : Matrix (Fin r) (Fin d) ℝ`.
* Problem setup & assumptions: `globalObjective`, `globalGrad`, `HasClientLipschitzGrad`
  (`ass:A1`), `IsStochasticGradOracle` (`ass:A2`), `IsRandomSubspaceProjector` (`ass:A3`),
  and global smoothness `hasLipschitzGrad_globalObjective`.

## Source correspondence

* `method.tex` (`sec:method`): Equations (1)--(4). Algorithm 1 (`method.tex:67, 75, 100`) lists
  `clients S` alongside `i = 0, ..., N - 1` and `\frac{1}{N} \sum_i`, matching the full-client
  (`S = N`) formulation over `Fin N` analyzed throughout `sec:theory`.
* `theory.tex` (`sec:theory`): Assumptions `\label{ass:A1}`, `\label{ass:A3}`
  and Section `\label{sec:notation}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2604_25467

/-! ### 1. Subspace ratio and projection geometry -/

section ProjectorGeometry

/-- Subspace compression ratio `ρ := r / d`. -/
def subspaceRatio (r d : ℕ) : ℝ := (r : ℝ) / d

/-- Definitional expansion of `subspaceRatio`. -/
theorem subspaceRatio_def (r d : ℕ) : subspaceRatio r d = (r : ℝ) / d := by rfl

/-- Nonnegativity of `subspaceRatio`. -/
theorem subspaceRatio_nonneg (r d : ℕ) : 0 ≤ subspaceRatio r d := by
  rw [subspaceRatio_def]
  positivity

/-- Positivity of `subspaceRatio` when `0 < r` and `0 < d`. -/
theorem subspaceRatio_pos {r d : ℕ} (hr : 0 < r) (hd : 0 < d) : 0 < subspaceRatio r d := by
  rw [subspaceRatio_def]
  positivity

/-- `subspaceRatio r d ≤ 1` when `r ≤ d` and `0 < d`. -/
theorem subspaceRatio_le_one {r d : ℕ} (hrd : r ≤ d) (hd : 0 < d) :
    subspaceRatio r d ≤ 1 := by
  rw [subspaceRatio_def, div_le_one (Nat.cast_pos.2 hd)]
  exact Nat.cast_le.2 hrd

/-- Associated orthogonal projector matrix `𝒫 := Pᵀ * P` in `ℝ^{d × d}`. -/
def projMat {d r : ℕ} (P : Matrix (Fin r) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Pᵀ * P

/-- Definitional expansion of `projMat`. -/
theorem projMat_def {d r : ℕ} (P : Matrix (Fin r) (Fin d) ℝ) : projMat P = Pᵀ * P := by rfl

/-- Projected coordinates `x_proj := P x ∈ ℝ^r`. -/
def xProj {d r : ℕ} (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin r) :=
  P.toEuclideanLin x

/-- Definitional expansion of `xProj`. -/
theorem xProj_def {d r : ℕ} (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    xProj P x = P.toEuclideanLin x := by rfl

/-- Residual orthogonal component `x_res := x - Pᵀ (P x) ∈ ℝ^d`. -/
def xRes {d r : ℕ} (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x - Pᵀ.toEuclideanLin (xProj P x)

/-- Definitional expansion of `xRes`. -/
theorem xRes_def {d r : ℕ} (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    xRes P x = x - Pᵀ.toEuclideanLin (xProj P x) := by rfl

/-- Matrix-product compatibility for `Matrix.toEuclideanLin`. -/
theorem mul_toEuclideanLin {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

/-- Identity-matrix action of `Matrix.toEuclideanLin`. -/
theorem one_toEuclideanLin {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin x = x := by
  ext i
  exact congrFun (Matrix.one_mulVec x.ofLp) i

/-- Adjointness of `A.toEuclideanLin` and `Aᵀ.toEuclideanLin` in real Euclidean space. -/
theorem inner_toEuclideanLin_left_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫ = ⟪x, Aᵀ.toEuclideanLin y⟫ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- `Pᵀ.IsOrthonormalCols` is equivalent to `P * Pᵀ = 1`. -/
theorem isOrthonormalCols_transpose_iff {d r : ℕ} (P : Matrix (Fin r) (Fin d) ℝ) :
    Pᵀ.IsOrthonormalCols ↔ P * Pᵀ = 1 := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]

/-- An orthonormal-row matrix `P` (`P * Pᵀ = 1`) has spectral norm at most `1`. -/
theorem spectralNorm_le_one_of_isOrthonormalCols {d r : ℕ} {P : Matrix (Fin r) (Fin d) ℝ}
    (hP : Pᵀ.IsOrthonormalCols) : Matrix.spectralNorm P ≤ 1 := by
  simpa only [Matrix.spectralNorm_transpose] using hP.spectralNorm_le_one

/-- `‖P x‖ ≤ ‖x‖` when `P` has spectral norm at most `1`. -/
theorem norm_toEuclideanLin_le_of_spectralNorm_le_one {d r : ℕ} {P : Matrix (Fin r) (Fin d) ℝ}
    (hP : Matrix.spectralNorm P ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    ‖P.toEuclideanLin x‖ ≤ ‖x‖ :=
  (Matrix.norm_toEuclideanLin_le_spectralNorm P x).trans (by nlinarith [norm_nonneg x])

/-- `‖xProj P x‖ ≤ ‖x‖` when `Pᵀ.IsOrthonormalCols`. -/
theorem norm_xProj_le {d r : ℕ} {P : Matrix (Fin r) (Fin d) ℝ}
    (hP : Pᵀ.IsOrthonormalCols) (x : EuclideanSpace ℝ (Fin d)) : ‖xProj P x‖ ≤ ‖x‖ :=
  norm_toEuclideanLin_le_of_spectralNorm_le_one (spectralNorm_le_one_of_isOrthonormalCols hP) x

/-- `Pᵀ (xProj P x) = (projMat P) x`. -/
theorem transpose_toEuclideanLin_xProj {d r : ℕ} (P : Matrix (Fin r) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Pᵀ.toEuclideanLin (xProj P x) = (projMat P).toEuclideanLin x := by
  rw [xProj_def, projMat_def, mul_toEuclideanLin]

/-- `xRes P x = (1 - projMat P) x`. -/
theorem xRes_eq_one_sub_projMat {d r : ℕ} (P : Matrix (Fin r) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    xRes P x = (1 - projMat P).toEuclideanLin x := by
  rw [xRes_def, transpose_toEuclideanLin_xProj, map_sub, LinearMap.sub_apply, one_toEuclideanLin]

/-- Ambient reconstruction identity `Pᵀ (xProj P x) + xRes P x = x`. -/
@[simp]
theorem transpose_xProj_add_xRes {d r : ℕ} (P : Matrix (Fin r) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Pᵀ.toEuclideanLin (xProj P x) + xRes P x = x := by
  rw [xRes_def, add_sub_cancel]

/-- Isometric lifting norm identity `‖Pᵀ z‖ = ‖z‖` for `Pᵀ.IsOrthonormalCols`. -/
theorem norm_transpose_toEuclideanLin {d r : ℕ} {P : Matrix (Fin r) (Fin d) ℝ}
    (hP : Pᵀ.IsOrthonormalCols) (z : EuclideanSpace ℝ (Fin r)) :
    ‖Pᵀ.toEuclideanLin z‖ = ‖z‖ :=
  hP.norm_toEuclideanLin z

/-- `(projMat P).toEuclideanLin` equals the orthogonal projection onto
`range Pᵀ.toEuclideanLin`. -/
theorem toEuclideanLin_projMat_eq_starProjection {d r : ℕ} {P : Matrix (Fin r) (Fin d) ℝ}
    (hP : Pᵀ.IsOrthonormalCols) :
    LinearMap.toContinuousLinearMap (projMat P).toEuclideanLin =
      (LinearMap.range Pᵀ.toEuclideanLin).starProjection := by
  simpa only [projMat_def, Matrix.transpose_transpose] using
    hP.toEuclideanLin_mul_transpose_eq_starProjection

/-- `(1 - projMat P).toEuclideanLin` equals the orthogonal projection onto
`(range Pᵀ.toEuclideanLin)ᗮ`. -/
theorem toEuclideanLin_one_sub_projMat_eq_starProjection {d r : ℕ} {P : Matrix (Fin r) (Fin d) ℝ}
    (hP : Pᵀ.IsOrthonormalCols) :
    LinearMap.toContinuousLinearMap (1 - projMat P).toEuclideanLin =
      (LinearMap.range Pᵀ.toEuclideanLin)ᗮ.starProjection := by
  simpa only [projMat_def, Matrix.transpose_transpose] using
    hP.toEuclideanLin_one_sub_mul_transpose_eq_starProjection

/-- Contraction property `‖(projMat P) v‖ ≤ ‖v‖` for `Pᵀ.IsOrthonormalCols`. -/
theorem norm_projMat_le {d r : ℕ} {P : Matrix (Fin r) (Fin d) ℝ}
    (hP : Pᵀ.IsOrthonormalCols) (v : EuclideanSpace ℝ (Fin d)) :
    ‖(projMat P).toEuclideanLin v‖ ≤ ‖v‖ := by
  have hsp : Matrix.spectralNorm (projMat P) ≤ 1 := by
    simpa only [projMat_def, Matrix.transpose_transpose] using
      hP.spectralNorm_mul_transpose_self_le_one
  exact norm_toEuclideanLin_le_of_spectralNorm_le_one hsp v

/-- Contraction property `‖(1 - projMat P) v‖ ≤ ‖v‖` for `Pᵀ.IsOrthonormalCols`. -/
theorem norm_one_sub_projMat_le {d r : ℕ} {P : Matrix (Fin r) (Fin d) ℝ}
    (hP : Pᵀ.IsOrthonormalCols) (v : EuclideanSpace ℝ (Fin d)) :
    ‖(1 - projMat P).toEuclideanLin v‖ ≤ ‖v‖ := by
  have hsp : Matrix.spectralNorm (1 - projMat P) ≤ 1 := by
    simpa only [projMat_def, Matrix.transpose_transpose] using
      hP.spectralNorm_one_sub_mul_transpose_self_le_one
  exact norm_toEuclideanLin_le_of_spectralNorm_le_one hsp v

/-- Symmetry `⟪(projMat P) u, v⟫ = ⟪u, (projMat P) v⟫`. -/
theorem inner_projMat_left {d r : ℕ} (P : Matrix (Fin r) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪(projMat P).toEuclideanLin u, v⟫ = ⟪u, (projMat P).toEuclideanLin v⟫ := by
  rw [projMat_def, mul_toEuclideanLin, mul_toEuclideanLin, inner_toEuclideanLin_left_transpose,
    Matrix.transpose_transpose, ← inner_toEuclideanLin_left_transpose,
    inner_toEuclideanLin_left_transpose]

/-- Quadratic identity `‖P v‖ ^ 2 = ⟪v, (projMat P) v⟫`. -/
theorem norm_xProj_sq_eq_inner_projMat {d r : ℕ} (P : Matrix (Fin r) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖xProj P v‖ ^ 2 = ⟪v, (projMat P).toEuclideanLin v⟫ := by
  rw [xProj_def, projMat_def, mul_toEuclideanLin, ← real_inner_self_eq_norm_sq,
    inner_toEuclideanLin_left_transpose]

/-- Idempotency `(projMat P) ((projMat P) v) = (projMat P) v` when `Pᵀ.IsOrthonormalCols`. -/
theorem projMat_projMat {d r : ℕ} {P : Matrix (Fin r) (Fin d) ℝ}
    (hP : Pᵀ.IsOrthonormalCols) (v : EuclideanSpace ℝ (Fin d)) :
    (projMat P).toEuclideanLin ((projMat P).toEuclideanLin v) = (projMat P).toEuclideanLin v := by
  rw [projMat_def, ← mul_toEuclideanLin, Matrix.mul_assoc, ← Matrix.mul_assoc P Pᵀ P,
    (isOrthonormalCols_transpose_iff P).1 hP, Matrix.one_mul]

/-- Norm squared of `(projMat P) v` equals `⟪v, (projMat P) v⟫`. -/
theorem norm_projMat_sq_eq_inner {d r : ℕ} {P : Matrix (Fin r) (Fin d) ℝ}
    (hP : Pᵀ.IsOrthonormalCols) (v : EuclideanSpace ℝ (Fin d)) :
    ‖(projMat P).toEuclideanLin v‖ ^ 2 = ⟪v, (projMat P).toEuclideanLin v⟫ := by
  rw [← real_inner_self_eq_norm_sq, inner_projMat_left, projMat_projMat hP]

/-- Orthogonality between `(1 - projMat P) u` and `(projMat P) v`. -/
theorem inner_one_sub_projMat_projMat {d r : ℕ} {P : Matrix (Fin r) (Fin d) ℝ}
    (hP : Pᵀ.IsOrthonormalCols) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪(1 - projMat P).toEuclideanLin u, (projMat P).toEuclideanLin v⟫ = 0 := by
  rw [map_sub, LinearMap.sub_apply, one_toEuclideanLin, inner_sub_left, inner_projMat_left,
    projMat_projMat hP, sub_self]

/-- Pythagorean norm-squared split for complementary subspace components. -/
theorem norm_one_sub_projMat_add_projMat_sq {d r : ℕ} {P : Matrix (Fin r) (Fin d) ℝ}
    (hP : Pᵀ.IsOrthonormalCols) (u v : EuclideanSpace ℝ (Fin d)) :
    ‖(1 - projMat P).toEuclideanLin u + (projMat P).toEuclideanLin v‖ ^ 2 =
      ‖(1 - projMat P).toEuclideanLin u‖ ^ 2 + ‖(projMat P).toEuclideanLin v‖ ^ 2 := by
  rw [norm_add_sq_real, inner_one_sub_projMat_projMat hP u v, mul_zero, add_zero]

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Joint continuity of `(M, v) ↦ M.toEuclideanLin v`. -/
theorem continuous_toEuclideanLin_prod {m n : ℕ} :
    Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      p.1.toEuclideanLin p.2) := by
  have hfun : (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
        p.1.toEuclideanLin p.2) =
      WithLp.toLp 2 ∘ (fun p i ↦ ∑ j : Fin n, p.1 i j * p.2.ofLp j) := by
    ext p i
    rfl
  rw [hfun]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  refine continuous_sum_finset Finset.univ _ fun j _ ↦ ?_
  have hM : Continuous (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) := by
    change Continuous (fun M : Fin m → Fin n → ℝ ↦ M i j)
    exact (continuous_apply j).comp (continuous_apply i)
  have h1 : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      p.1 i j) := hM.comp continuous_fst
  have h2 : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      p.2.ofLp j) :=
    (continuous_apply j).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp continuous_snd)
  exact h1.mul h2

/-- Joint continuity of `(P, v) ↦ Pᵀ.toEuclideanLin v`. -/
theorem continuous_transpose_toEuclideanLin_prod {d r : ℕ} :
    Continuous (fun p : Matrix (Fin r) (Fin d) ℝ × EuclideanSpace ℝ (Fin r) ↦
      p.1ᵀ.toEuclideanLin p.2) := by
  refine continuous_toEuclideanLin_prod.comp (Continuous.prodMk ?_ continuous_snd)
  have hT : Continuous (fun P : Matrix (Fin r) (Fin d) ℝ ↦ Pᵀ) := by
    change Continuous (fun P : Fin r → Fin d → ℝ ↦ fun j i ↦ P i j)
    exact continuous_pi fun j ↦ continuous_pi fun i ↦
      (continuous_apply j).comp (continuous_apply i)
  exact hT.comp continuous_fst

/-- Joint continuity of `(P, v) ↦ xProj P v`. -/
theorem continuous_xProj_prod {d r : ℕ} :
    Continuous (fun p : Matrix (Fin r) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      xProj p.1 p.2) :=
  continuous_toEuclideanLin_prod

/-- Continuous action of `M ↦ M.toEuclideanLin v` in product topology on matrices. -/
theorem continuous_matrix_toEuclideanLin_apply {m n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M.toEuclideanLin v) :=
  continuous_toEuclideanLin_prod.comp (continuous_id.prodMk continuous_const)

/-- Continuous action of `P ↦ (projMat P).toEuclideanLin v`. -/
theorem continuous_projMat_apply {d r : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun P : Matrix (Fin r) (Fin d) ℝ ↦ (projMat P).toEuclideanLin v) := by
  refine (continuous_matrix_toEuclideanLin_apply v).comp ?_
  have hfun : projMat =
      fun (P : Matrix (Fin r) (Fin d) ℝ) i j ↦ ∑ k : Fin r, P k i * P k j := by
    ext P i j
    simp [projMat_def, Matrix.mul_apply]
  rw [hfun]
  have hE : ∀ k c, Continuous (fun P : Matrix (Fin r) (Fin d) ℝ ↦ P k c) := fun k c ↦ by
    change Continuous (fun P : Fin r → Fin d → ℝ ↦ P k c)
    exact (continuous_apply c).comp (continuous_apply k)
  change Continuous (fun P : Matrix (Fin r) (Fin d) ℝ ↦ fun i j ↦ ∑ k : Fin r, P k i * P k j)
  exact continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_sum_finset Finset.univ _ fun k _ ↦ (hE k i).mul (hE k j)

/-- Continuous action of `P ↦ xRes P v`. -/
theorem continuous_xRes_apply {d r : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun P : Matrix (Fin r) (Fin d) ℝ ↦ xRes P v) := by
  have heq : (fun P : Matrix (Fin r) (Fin d) ℝ ↦ xRes P v) =
      fun P ↦ v - (projMat P).toEuclideanLin v := funext fun P ↦ by
    rw [xRes_eq_one_sub_projMat, map_sub, LinearMap.sub_apply, one_toEuclideanLin]
  rw [heq]
  exact continuous_const.sub (continuous_projMat_apply v)

end ProjectorGeometry

/-! ### 2. Global objective and standing assumptions (`ass:A1`--`ass:A3`) -/

section Assumptions

/-- Global federated objective `F(x) = (1 / N) ∑ i, F_i(x)`. -/
def globalObjective {d N : ℕ} (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, F i x

/-- Definitional expansion of `globalObjective`. -/
theorem globalObjective_def {d N : ℕ} (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    globalObjective F x = (N : ℝ)⁻¹ * ∑ i : Fin N, F i x := by rfl

/-- Global objective gradient `∇F(x) = (1 / N) ∑ i, ∇F_i(x)`. -/
def globalGrad {d N : ℕ}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, gradF i x

/-- Definitional expansion of `globalGrad`. -/
theorem globalGrad_def {d N : ℕ}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    globalGrad gradF x = (N : ℝ)⁻¹ • ∑ i : Fin N, gradF i x := by rfl

/-- Assumption A1 (`ass:A1`): each client loss `F i` has `L`-Lipschitz gradient `gradF i`. -/
def HasClientLipschitzGrad {d N : ℕ} (L : ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin N, TauCeti.HasLipschitzGrad L (F i) (gradF i)

/-- Definitional expansion of `HasClientLipschitzGrad`. -/
theorem hasClientLipschitzGrad_def {d N : ℕ} (L : ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    HasClientLipschitzGrad L F gradF =
      ∀ i : Fin N, TauCeti.HasLipschitzGrad L (F i) (gradF i) := by rfl

/-- Equational characterization of `HasClientLipschitzGrad`. -/
@[simp]
theorem hasClientLipschitzGrad_iff {d N : ℕ} {L : ℝ}
    {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    HasClientLipschitzGrad L F gradF ↔
      ∀ i : Fin N, TauCeti.HasLipschitzGrad L (F i) (gradF i) := Iff.rfl

/-- Under Assumption A1 (`0 < N`), the average objective `globalObjective F` also has
`L`-Lipschitz gradient `globalGrad gradF`. -/
theorem hasLipschitzGrad_globalObjective {d N : ℕ} (hN : 0 < N) {L : ℝ}
    {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad L F gradF) :
    TauCeti.HasLipschitzGrad L (globalObjective F) (globalGrad gradF) := by
  have hL0 : 0 ≤ L := (hA1 ⟨0, hN⟩).nonneg
  have hN_nn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  refine ⟨hL0, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum : HasFDerivAt (fun z ↦ ∑ i : Fin N, F i z)
        (∑ i : Fin N, innerSL ℝ (gradF i x)) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (hA1 i).hasFDerivAt x
    have hsmul := hsum.const_mul (N : ℝ)⁻¹
    have hlin : (N : ℝ)⁻¹ • ∑ i : Fin N, innerSL ℝ (gradF i x) =
        innerSL ℝ (globalGrad gradF x) := by
      ext v
      simp only [smul_apply, sum_apply, innerSL_apply_apply,
        smul_eq_mul, globalGrad_def, real_inner_smul_left, sum_inner]
    have hobj : globalObjective F = fun y ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, F i y :=
      funext (globalObjective_def F)
    rw [hobj, ← hlin]
    exact hsmul
  · rw [globalGrad_def, globalGrad_def, ← smul_sub, norm_smul, Real.norm_of_nonneg hN_nn,
      ← Finset.sum_sub_distrib]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (gradF i x - gradF i y)‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖gradF i x - gradF i y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hN_nn
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, L * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hA1 i).lipschitz x y) hN_nn
      _ = L * ‖x - y‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
          field_simp [hN_ne]

/-- Assumption A2 (`ass:A2`): single-client unbiased stochastic gradient oracle with bounded
variance `σ ^ 2`. -/
def IsStochasticGradOracle {d : ℕ} {Ωs : Type*} [MeasurableSpace Ωs]
    (gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ωs) : Prop :=
  0 ≤ σ ∧ StronglyMeasurable (Function.uncurry g) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), MemLp (g x) 2 μ) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), ∫ ξ, g x ξ ∂μ = gradFi x) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), ∫ ξ, ‖g x ξ - gradFi x‖ ^ 2 ∂μ ≤ σ ^ 2)

/-- Definitional expansion of `IsStochasticGradOracle`. -/
theorem isStochasticGradOracle_def {d : ℕ} {Ωs : Type*} [MeasurableSpace Ωs]
    (gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ωs) :
    IsStochasticGradOracle gradFi σ g μ =
      (0 ≤ σ ∧ StronglyMeasurable (Function.uncurry g) ∧
        (∀ x : EuclideanSpace ℝ (Fin d), MemLp (g x) 2 μ) ∧
        (∀ x : EuclideanSpace ℝ (Fin d), ∫ ξ, g x ξ ∂μ = gradFi x) ∧
        (∀ x : EuclideanSpace ℝ (Fin d), ∫ ξ, ‖g x ξ - gradFi x‖ ^ 2 ∂μ ≤ σ ^ 2)) := by rfl

/-- Equational characterization of `IsStochasticGradOracle`. -/
@[simp]
theorem isStochasticGradOracle_iff {d : ℕ} {Ωs : Type*} [MeasurableSpace Ωs]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    {μ : Measure Ωs} :
    IsStochasticGradOracle gradFi σ g μ ↔
      0 ≤ σ ∧ StronglyMeasurable (Function.uncurry g) ∧
        (∀ x : EuclideanSpace ℝ (Fin d), MemLp (g x) 2 μ) ∧
        (∀ x : EuclideanSpace ℝ (Fin d), ∫ ξ, g x ξ ∂μ = gradFi x) ∧
        (∀ x : EuclideanSpace ℝ (Fin d), ∫ ξ, ‖g x ξ - gradFi x‖ ^ 2 ∂μ ≤ σ ^ 2) := Iff.rfl

theorem IsStochasticGradOracle.nonneg {d : ℕ} {Ωs : Type*} [MeasurableSpace Ωs]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)} {μ : Measure Ωs}
    (h : IsStochasticGradOracle gradFi σ g μ) : 0 ≤ σ := h.1

theorem IsStochasticGradOracle.stronglyMeasurable {d : ℕ} {Ωs : Type*} [MeasurableSpace Ωs]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)} {μ : Measure Ωs}
    (h : IsStochasticGradOracle gradFi σ g μ) : StronglyMeasurable (Function.uncurry g) := h.2.1

theorem IsStochasticGradOracle.memLp {d : ℕ} {Ωs : Type*} [MeasurableSpace Ωs]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)} {μ : Measure Ωs}
    (h : IsStochasticGradOracle gradFi σ g μ) (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (g x) 2 μ := h.2.2.1 x

theorem IsStochasticGradOracle.integral_eq {d : ℕ} {Ωs : Type*} [MeasurableSpace Ωs]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)} {μ : Measure Ωs}
    (h : IsStochasticGradOracle gradFi σ g μ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ, g x ξ ∂μ = gradFi x := h.2.2.2.1 x

theorem IsStochasticGradOracle.variance_le {d : ℕ} {Ωs : Type*} [MeasurableSpace Ωs]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)} {μ : Measure Ωs}
    (h : IsStochasticGradOracle gradFi σ g μ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ, ‖g x ξ - gradFi x‖ ^ 2 ∂μ ≤ σ ^ 2 := h.2.2.2.2 x

/-- Assumption A3 (`ass:A3`): shared random orthonormal projector `P : Ω → Matrix (Fin r) (Fin d) ℝ`
satisfying `P ω * (P ω)ᵀ = I_r` and `E[(P ω)ᵀ * P ω] = (r / d) I_d`. -/
def IsRandomSubspaceProjector (r d : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Ω → Matrix (Fin r) (Fin d) ℝ) (prob : Measure Ω) : Prop :=
  Measurable P ∧
    (∀ ω : Ω, (P ω)ᵀ.IsOrthonormalCols) ∧
    ∀ v : EuclideanSpace ℝ (Fin d),
      ∫ ω, (projMat (P ω)).toEuclideanLin v ∂prob = subspaceRatio r d • v

/-- Definitional expansion of `IsRandomSubspaceProjector`. -/
theorem isRandomSubspaceProjector_def (r d : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Ω → Matrix (Fin r) (Fin d) ℝ) (prob : Measure Ω) :
    IsRandomSubspaceProjector r d P prob =
      (Measurable P ∧
        (∀ ω : Ω, (P ω)ᵀ.IsOrthonormalCols) ∧
        ∀ v : EuclideanSpace ℝ (Fin d),
          ∫ ω, (projMat (P ω)).toEuclideanLin v ∂prob = subspaceRatio r d • v) := by rfl

/-- Equational characterization of `IsRandomSubspaceProjector`. -/
@[simp]
theorem isRandomSubspaceProjector_iff {r d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} {prob : Measure Ω} :
    IsRandomSubspaceProjector r d P prob ↔
      Measurable P ∧
        (∀ ω : Ω, (P ω)ᵀ.IsOrthonormalCols) ∧
        ∀ v : EuclideanSpace ℝ (Fin d),
          ∫ ω, (projMat (P ω)).toEuclideanLin v ∂prob = subspaceRatio r d • v := Iff.rfl

theorem IsRandomSubspaceProjector.measurable {r d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} {prob : Measure Ω}
    (h : IsRandomSubspaceProjector r d P prob) : Measurable P := h.1

theorem IsRandomSubspaceProjector.isOrthonormalCols {r d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} {prob : Measure Ω}
    (h : IsRandomSubspaceProjector r d P prob) (ω : Ω) :
    (P ω)ᵀ.IsOrthonormalCols := h.2.1 ω

theorem IsRandomSubspaceProjector.integral_projMat {r d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} {prob : Measure Ω}
    (h : IsRandomSubspaceProjector r d P prob) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, (projMat (P ω)).toEuclideanLin v ∂prob = subspaceRatio r d • v := h.2.2 v

/-- Integrability of `ω ↦ (projMat (P ω)).toEuclideanLin v` under `IsRandomSubspaceProjector`. -/
theorem integrable_projMat_apply {r d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} {prob : Measure Ω} [IsFiniteMeasure prob]
    (hP : IsRandomSubspaceProjector r d P prob) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ (projMat (P ω)).toEuclideanLin v) prob := by
  have hsm : AEStronglyMeasurable (fun ω ↦ (projMat (P ω)).toEuclideanLin v) prob :=
    ((continuous_projMat_apply v).measurable.comp hP.1).aestronglyMeasurable
  exact (integrable_const ‖v‖).mono' hsm
    (Eventually.of_forall fun ω ↦ norm_projMat_le (hP.2.1 ω) v)

/-- Expected projected squared norm `E[‖(projMat P) v‖ ^ 2] = (r / d) * ‖v‖ ^ 2`. -/
theorem integral_norm_projMat_sq {r d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} {prob : Measure Ω} [IsFiniteMeasure prob]
    (hP : IsRandomSubspaceProjector r d P prob) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖(projMat (P ω)).toEuclideanLin v‖ ^ 2 ∂prob = subspaceRatio r d * ‖v‖ ^ 2 := by
  have hcongr : (fun ω ↦ ‖(projMat (P ω)).toEuclideanLin v‖ ^ 2) =
      fun ω ↦ ⟪v, (projMat (P ω)).toEuclideanLin v⟫ :=
    funext fun ω ↦ norm_projMat_sq_eq_inner (hP.2.1 ω) v
  rw [hcongr, integral_inner (integrable_projMat_apply hP v) v, hP.2.2 v,
    real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- Expected projected coordinates norm `E[‖P v‖ ^ 2] = (r / d) * ‖v‖ ^ 2`. -/
theorem integral_norm_xProj_sq {r d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} {prob : Measure Ω} [IsFiniteMeasure prob]
    (hP : IsRandomSubspaceProjector r d P prob) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖xProj (P ω) v‖ ^ 2 ∂prob = subspaceRatio r d * ‖v‖ ^ 2 := by
  have hcongr : (fun ω ↦ ‖xProj (P ω) v‖ ^ 2) =
      fun ω ↦ ‖(projMat (P ω)).toEuclideanLin v‖ ^ 2 := by
    ext ω
    rw [norm_xProj_sq_eq_inner_projMat, norm_projMat_sq_eq_inner (hP.2.1 ω)]
  rw [hcongr, integral_norm_projMat_sq hP v]

/-- Expected orthogonal-complement squared norm `E[‖(1 - projMat P) v‖ ^ 2] = (1 - ρ) ‖v‖ ^ 2`. -/
theorem integral_norm_one_sub_projMat_sq {r d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} {prob : Measure Ω} [IsProbabilityMeasure prob]
    (hP : IsRandomSubspaceProjector r d P prob) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖(1 - projMat (P ω)).toEuclideanLin v‖ ^ 2 ∂prob =
      (1 - subspaceRatio r d) * ‖v‖ ^ 2 := by
  have hsplit : (fun ω ↦ ‖(1 - projMat (P ω)).toEuclideanLin v‖ ^ 2) =
      fun ω ↦ ‖v‖ ^ 2 - ‖(projMat (P ω)).toEuclideanLin v‖ ^ 2 := by
    ext ω
    have hpyth := norm_one_sub_projMat_add_projMat_sq (hP.2.1 ω) v v
    have hsum : (1 - projMat (P ω)).toEuclideanLin v + (projMat (P ω)).toEuclideanLin v = v := by
      rw [map_sub, LinearMap.sub_apply, one_toEuclideanLin, sub_add_cancel]
    rw [hsum] at hpyth
    linarith
  have hi_v : Integrable (fun _ : Ω ↦ ‖v‖ ^ 2) prob := integrable_const _
  have hi_p : Integrable (fun ω ↦ ‖(projMat (P ω)).toEuclideanLin v‖ ^ 2) prob := by
    have hcongr : (fun ω ↦ ‖(projMat (P ω)).toEuclideanLin v‖ ^ 2) =
        fun ω ↦ ⟪v, (projMat (P ω)).toEuclideanLin v⟫ :=
      funext fun ω ↦ norm_projMat_sq_eq_inner (hP.2.1 ω) v
    rw [hcongr]
    exact (integrable_projMat_apply hP v).const_inner (𝕜 := ℝ) v
  rw [hsplit, integral_sub hi_v hi_p, integral_const, probReal_univ, one_smul,
    integral_norm_projMat_sq hP v]
  ring

end Assumptions

end Papers.arxiv_2604_25467

end
