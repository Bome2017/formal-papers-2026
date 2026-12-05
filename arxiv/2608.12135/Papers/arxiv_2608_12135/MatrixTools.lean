module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Xin Wang, "The Min-Rains
   Relative Entropy Is Not Tight for Exact PPT Entanglement Distillation", arXiv:2608.12135,
   https://arxiv.org/abs/2608.12135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix, Projection, Partial Transpose, and Norm Tools

This module provides finite-dimensional complex matrix infrastructure used throughout the
formalization of *The Min-Rains Relative Entropy Is Not Tight for Exact PPT Entanglement
Distillation* (`arXiv:2608.12135`).

## Main definitions

* `Papers.arxiv_2608_12135.IsOrthProj`: orthogonal projection predicate
  `P.IsHermitian ∧ P * P = P`.
* `Papers.arxiv_2608_12135.supportProj`: canonical orthogonal projection onto the support
  (range) of a finite complex matrix.
* `Papers.arxiv_2608_12135.partialTranspose`: partial transpose on the second subsystem `B`
  of a bipartite operator on `α × β`.
* `Papers.arxiv_2608_12135.posSemidef_trace_eq_ofReal_re`: reality of traces of positive
  semidefinite matrices.
* `Papers.arxiv_2608_12135.bipartiteKron` and `Papers.arxiv_2608_12135.bipartitePow`:
  bipartite tensor product and `n`-fold bipartite tensor power preserving the `A : B` partition.

## Main results

* `Papers.arxiv_2608_12135.supportProj_mul_self` and
  `Papers.arxiv_2608_12135.supportProj_kronecker`: canonical properties and tensor
  compatibility of support projections.
* `Papers.arxiv_2608_12135.trace_partialTranspose_mul_partialTranspose`: trace-pairing
  invariance under partial transpose.
* `Papers.arxiv_2608_12135.partialTranspose_bipartitePow` and
  `Papers.arxiv_2608_12135.supportProj_bipartitePow`: compatibility of bipartite tensor powers
  with partial transpose and support projections.
-/

public section

namespace Papers.arxiv_2608_12135

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ### Reindexing helpers -/

section Reindex

variable {ι κ : Type*}

/-- Positive semidefiniteness is invariant under simultaneous coordinate reindexing. -/
theorem posSemidef_reindex_iff (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    (reindex e e A).PosSemidef ↔ A.PosSemidef := by
  refine ⟨fun h => ?_, fun h => h.submatrix e.symm⟩
  have h' : (reindex e e A).submatrix e e = A := by
    ext i j; simp [reindex_apply]
  exact h' ▸ h.submatrix e

/-- Loewner order is invariant under simultaneous coordinate reindexing. -/
theorem reindex_le_reindex_iff (e : ι ≃ κ) (A B : Matrix ι ι ℂ) :
    reindex e e A ≤ reindex e e B ↔ A ≤ B := by
  rw [Matrix.le_iff, Matrix.le_iff]
  have hsub : reindex e e B - reindex e e A = reindex e e (B - A) := by
    ext i j; simp [reindex_apply]
  rw [hsub, posSemidef_reindex_iff]

/-- Trace is invariant under simultaneous coordinate reindexing. -/
theorem trace_reindex [Fintype ι] [Fintype κ] (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    (reindex e e A).trace = A.trace := by
  simpa only [Matrix.trace, diag_apply, reindex_apply, submatrix_apply] using
    e.symm.sum_comp fun i : ι => A i i

/-- Reindexing commutes with conjugate transpose. -/
theorem reindex_conjTranspose (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    (reindex e e A)ᴴ = reindex e e Aᴴ := by
  ext i j; simp [reindex_apply, conjTranspose_apply]

/-- Hermitianness is invariant under simultaneous coordinate reindexing. -/
theorem isHermitian_reindex_iff (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    (reindex e e A).IsHermitian ↔ A.IsHermitian := by
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrFun h (e i)) (e j)
    simpa [reindex_apply, conjTranspose_apply] using hij
  · intro h
    rw [IsHermitian, reindex_conjTranspose, h.eq]

/-- Reindexing preserves density matrices. -/
theorem isDensityMatrix_reindex_iff [Fintype ι] [Fintype κ] (e : ι ≃ κ) (ρ : Matrix ι ι ℂ) :
    Cslib.Quantum.IsDensityMatrix (reindex e e ρ) ↔ Cslib.Quantum.IsDensityMatrix ρ := by
  constructor
  · intro h
    exact ⟨(posSemidef_reindex_iff e ρ).mp h.posSemidef, by
      rw [← trace_reindex e ρ]; exact h.trace_eq_one⟩
  · intro h
    exact ⟨(posSemidef_reindex_iff e ρ).mpr h.posSemidef, by
      rw [trace_reindex e ρ]; exact h.trace_eq_one⟩

/-- The `ℓ²` operator norm is invariant under simultaneous coordinate reindexing. -/
theorem l2_opNorm_reindex [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    ‖reindex e e A‖ = ‖A‖ := by
  let U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ :=
    { toFun := fun v => WithLp.toLp 2 (v.ofLp ∘ e.symm)
      invFun := fun w => WithLp.toLp 2 (w.ofLp ∘ e)
      left_inv := fun v => by ext i; simp
      right_inv := fun w => by ext k; simp
      map_add' := fun v₁ v₂ => by ext k; rfl
      map_smul' := fun c v => by ext k; rfl
      norm_map' := fun v => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        simpa [Function.comp] using e.symm.sum_comp (fun i => ‖v.ofLp i‖ ^ 2) }
  have hconj : Matrix.toEuclideanCLM (𝕜 := ℂ) (reindex e e A) =
      U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((Matrix.toEuclideanCLM (𝕜 := ℂ) A).comp
          U.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext v k
    simp only [ContinuousLinearMap.comp_apply, reindex_apply, U]
    change ∑ x : κ, A (e.symm k) (e.symm x) * v.ofLp x =
      ∑ j : ι, A (e.symm k) j * v.ofLp (e j)
    simpa using e.symm.sum_comp (fun j => A (e.symm k) j * v.ofLp (e j))
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM, hconj]
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) A
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v => ?_
    change ‖U (T (U.symm v))‖ ≤ ‖T‖ * ‖v‖
    rw [U.norm_map]
    simpa only [U.symm.norm_map] using T.le_opNorm (U.symm v)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
    have hw : ‖T w‖ = ‖U (T (U.symm (U w)))‖ := by
      rw [U.symm_apply_apply, U.norm_map]
    rw [hw, ← U.norm_map w]
    exact (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (T.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)).le_opNorm (U w)

/-- The trace norm is invariant under simultaneous coordinate reindexing. -/
theorem traceNorm_reindex [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    (reindex e e A).traceNorm = A.traceNorm := by
  let F := reindexStarAlgEquiv ℂ ℂ e
  let H := CFC.sqrt (Aᴴ * A)
  have hH : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hroot : CFC.sqrt ((reindex e e A)ᴴ * reindex e e A) = reindex e e H := by
    apply CFC.sqrt_unique _ ((posSemidef_reindex_iff e H).mpr hH).nonneg
    change F H * F H = F Aᴴ * F A
    rw [← map_mul, ← map_mul]
    exact congrArg F (CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg)
  unfold Matrix.traceNorm
  rw [hroot, trace_reindex]

end Reindex

/-! ### Positive semidefinite trace monotonicity -/

section PosSemidefTrace

variable {ι : Type*} [Fintype ι]

/-- The real trace of the product of two positive semidefinite matrices is nonnegative. -/
theorem re_trace_mul_nonneg_of_posSemidef {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re :=
  (Complex.nonneg_iff.mp (hA.trace_mul_nonneg hB)).1

/-- The real trace pairing with a positive semidefinite matrix is monotone in the Loewner order. -/
theorem re_trace_mul_mono_left {A B C : Matrix ι ι ℂ}
    (hAB : A ≤ B) (hC : C.PosSemidef) : (A * C).trace.re ≤ (B * C).trace.re := by
  have h := re_trace_mul_nonneg_of_posSemidef (Matrix.le_iff.mp hAB) hC
  rw [sub_mul, trace_sub, Complex.sub_re] at h
  linarith

/-- If `A ≤ B` and `0 ≤ C`, then `Tr(C A) ≤ Tr(C B)` in real parts. -/
theorem re_trace_mul_mono_right {A B C : Matrix ι ι ℂ}
    (hAB : A ≤ B) (hC : C.PosSemidef) : (C * A).trace.re ≤ (C * B).trace.re := by
  rw [trace_mul_comm C A, trace_mul_comm C B]
  exact re_trace_mul_mono_left hAB hC

/-- For positive semidefinite `A`, `A.trace.im = 0`. -/
theorem posSemidef_trace_im_eq_zero {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A.trace.im = 0 :=
  (Complex.nonneg_iff.mp hA.trace_nonneg).2.symm

/-- For positive semidefinite `A`, `0 ≤ A.trace.re`. -/
theorem posSemidef_trace_re_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    0 ≤ A.trace.re :=
  (Complex.nonneg_iff.mp hA.trace_nonneg).1

/-- For positive semidefinite `A`, `A.trace = (A.trace.re : ℂ)`. -/
theorem posSemidef_trace_eq_ofReal_re {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A.trace = (A.trace.re : ℂ) :=
  Complex.ext rfl (posSemidef_trace_im_eq_zero hA)

/-- For positive semidefinite `A` and `B`, `(A * B).trace.im = 0`. -/
theorem posSemidef_trace_mul_im_eq_zero {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A * B).trace.im = 0 :=
  (Complex.nonneg_iff.mp (hA.trace_mul_nonneg hB)).2.symm

end PosSemidefTrace

/-! ### Orthogonal projections and support projections -/

section Projections

variable {ι κ : Type*}

/-- An orthogonal projection on `ℂ^ι`: a Hermitian idempotent matrix. -/
structure IsOrthProj [Fintype ι] (P : Matrix ι ι ℂ) : Prop where
  /-- An orthogonal projection is Hermitian. -/
  isHermitian : P.IsHermitian
  /-- An orthogonal projection is idempotent. -/
  mul_self : P * P = P

/-- Every orthogonal projection is positive semidefinite. -/
theorem IsOrthProj.posSemidef [Fintype ι] {P : Matrix ι ι ℂ} (hP : IsOrthProj P) :
    P.PosSemidef := by
  have h : P = Pᴴ * P := by rw [hP.isHermitian.eq, hP.mul_self]
  exact h ▸ posSemidef_conjTranspose_mul_self P

/-- Every orthogonal projection satisfies `0 ≤ P`. -/
theorem IsOrthProj.nonneg [Fintype ι] {P : Matrix ι ι ℂ} (hP : IsOrthProj P) :
    (0 : Matrix ι ι ℂ) ≤ P :=
  hP.posSemidef.nonneg

/-- The complement `1 - P` of an orthogonal projection is an orthogonal projection. -/
theorem IsOrthProj.one_sub [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : IsOrthProj P) :
    IsOrthProj (1 - P) := by
  refine ⟨isHermitian_one.sub hP.isHermitian, ?_⟩
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hP.mul_self]
  abel

/-- Every orthogonal projection satisfies `P ≤ 1`. -/
theorem IsOrthProj.le_one [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : IsOrthProj P) :
    P ≤ 1 :=
  Matrix.le_iff.mpr hP.one_sub.posSemidef

/-- The identity matrix is an orthogonal projection. -/
theorem isOrthProj_one [Fintype ι] [DecidableEq ι] : IsOrthProj (1 : Matrix ι ι ℂ) :=
  ⟨isHermitian_one, Matrix.one_mul 1⟩

/-- The Kronecker product of orthogonal projections is an orthogonal projection. -/
theorem IsOrthProj.kronecker [Fintype ι] [Fintype κ] {P : Matrix ι ι ℂ} {Q : Matrix κ κ ℂ}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q) : IsOrthProj (P ⊗ₖ Q) := by
  refine ⟨?_, ?_⟩
  · rw [IsHermitian, conjTranspose_kronecker, hP.isHermitian.eq, hQ.isHermitian.eq]
  · rw [← mul_kronecker_mul, hP.mul_self, hQ.mul_self]

/-- Simultaneous reindexing preserves orthogonal projections. -/
theorem IsOrthProj.reindex [Fintype ι] [Fintype κ] {P : Matrix ι ι ℂ}
    (hP : IsOrthProj P) (e : ι ≃ κ) : IsOrthProj (reindex e e P) := by
  classical
  refine ⟨(isHermitian_reindex_iff e P).mpr hP.isHermitian, ?_⟩
  change reindexStarAlgEquiv ℂ ℂ e P * reindexStarAlgEquiv ℂ ℂ e P = reindexStarAlgEquiv ℂ ℂ e P
  rw [← map_mul, hP.mul_self]

/-- Every eigenvalue of an orthogonal projection is `0` or `1`. -/
theorem IsOrthProj.eigenvalues_eq_zero_or_one [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsOrthProj P) (i : ι) :
    hP.isHermitian.eigenvalues i = 0 ∨ hP.isHermitian.eigenvalues i = 1 := by
  have hv := hP.isHermitian.mulVec_eigenvectorBasis i
  let v := (hP.isHermitian.eigenvectorBasis i : EuclideanSpace ℂ ι).ofLp
  let lam : ℝ := hP.isHermitian.eigenvalues i
  have hv' : P *ᵥ v = (lam : ℂ) • v := by
    simpa [v, lam, Complex.real_smul] using hv
  have h1 : P *ᵥ (P *ᵥ v) = P *ᵥ v := by rw [mulVec_mulVec, hP.mul_self]
  have h2 : P *ᵥ (P *ᵥ v) = ((lam : ℂ) * (lam : ℂ)) • v := by
    rw [hv', mulVec_smul, hv', smul_smul]
  have h3 : (((lam : ℂ) * (lam : ℂ) - (lam : ℂ)) • v) = 0 := by
    rw [sub_smul, ← h2, h1, hv', sub_self]
  have hv0 : v ≠ 0 := by
    intro hz
    have hn := hP.isHermitian.eigenvectorBasis.norm_eq_one i
    have hvz : (hP.isHermitian.eigenvectorBasis i : EuclideanSpace ℂ ι) = 0 :=
      WithLp.ofLp_injective 2 hz
    rw [hvz, norm_zero] at hn
    norm_num at hn
  have hscal : (lam : ℂ) * (lam : ℂ) - (lam : ℂ) = 0 := (smul_eq_zero.mp h3).resolve_right hv0
  have hreal : lam * (lam - 1) = 0 := by
    have : ((lam * (lam - 1) : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination hscal
    exact Complex.ofReal_eq_zero.mp this
  rcases mul_eq_zero.mp hreal with h0 | h1'
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1')

/-- A nonzero orthogonal projection has real trace at least `1`. -/
theorem IsOrthProj.one_le_trace_re_of_ne_zero [Fintype ι] {P : Matrix ι ι ℂ}
    (hP : IsOrthProj P) (hne : P ≠ 0) : 1 ≤ P.trace.re := by
  classical
  have htr := hP.isHermitian.trace_eq_sum_eigenvalues
  have hre : P.trace.re = ∑ i : ι, hP.isHermitian.eigenvalues i := by
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Complex.ofReal_re (hP.isHermitian.eigenvalues i)
  have hex : ∃ i : ι, hP.isHermitian.eigenvalues i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [hP.isHermitian.spectral_theorem]
    have hdiag : diagonal (RCLike.ofReal ∘ hP.isHermitian.eigenvalues : ι → ℂ) = 0 := by
      ext i j; by_cases hij : i = j <;> simp [hij, hall]
    rw [hdiag, map_zero]
  obtain ⟨i₀, hi₀⟩ := hex
  have hi₀1 : hP.isHermitian.eigenvalues i₀ = 1 :=
    (hP.eigenvalues_eq_zero_or_one i₀).resolve_left hi₀
  rw [hre]
  calc (1 : ℝ) = hP.isHermitian.eigenvalues i₀ := hi₀1.symm
    _ ≤ ∑ i : ι, hP.isHermitian.eigenvalues i :=
        Finset.single_le_sum (fun i _ => hP.posSemidef.eigenvalues_nonneg i) (mem_univ i₀)

/-- A nonzero orthogonal projection has strictly positive real trace. -/
theorem IsOrthProj.trace_re_pos_of_ne_zero [Fintype ι] {P : Matrix ι ι ℂ}
    (hP : IsOrthProj P) (hne : P ≠ 0) : 0 < P.trace.re :=
  lt_of_lt_of_le zero_lt_one (hP.one_le_trace_re_of_ne_zero hne)

/-- The canonical orthogonal projection onto the support (range) of a complex matrix `ρ`. -/
noncomputable def supportProj [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.toEuclideanLin.symm
    ((LinearMap.range ρ.toEuclideanLin).starProjection.toLinearMap)

private theorem starProjection_congr [Fintype ι]
    {K₁ K₂ : Submodule ℂ (EuclideanSpace ℂ ι)} (h : K₁ = K₂) :
    K₁.starProjection = K₂.starProjection := by
  subst h; rfl

private theorem starProjection_eq_zero_iff_mem_orth [Fintype ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (x : EuclideanSpace ℂ ι) :
    K.starProjection x = 0 ↔ x ∈ Kᗮ := by
  rw [← Kᗮ.starProjection_eq_self_iff, Submodule.starProjection_orthogonal]
  simp only [sub_apply, ContinuousLinearMap.id_apply, sub_eq_self]

private theorem isSymmetric_toEuclideanLin_of_isHermitian [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : A.toEuclideanLin.IsSymmetric := by
  intro x y
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]

/-- `supportProj ρ` acts as the orthogonal projection onto `range ρ.toEuclideanLin`. -/
theorem toEuclideanLin_supportProj [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    (supportProj ρ).toEuclideanLin =
      (LinearMap.range ρ.toEuclideanLin).starProjection.toLinearMap :=
  LinearEquiv.apply_symm_apply _ _

/-- The support projection of any matrix is an orthogonal projection. -/
theorem isOrthProj_supportProj [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    IsOrthProj (supportProj ρ) := by
  let K := LinearMap.range ρ.toEuclideanLin
  constructor
  · apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin_supportProj]
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [LinearMap.adjoint_inner_right]
    exact K.starProjection_isSymmetric y x
  · apply Matrix.toEuclideanLin.injective
    change Matrix.toLpLin 2 2 (supportProj ρ * supportProj ρ) = (supportProj ρ).toEuclideanLin
    rw [Matrix.toLpLin_mul_same]
    change (supportProj ρ).toEuclideanLin.comp (supportProj ρ).toEuclideanLin =
      (supportProj ρ).toEuclideanLin
    rw [toEuclideanLin_supportProj]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    exact K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem v)

/-- `supportProj ρ` fixes `ρ` on the left: `supportProj ρ * ρ = ρ`. -/
theorem supportProj_mul_self [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    supportProj ρ * ρ = ρ := by
  apply Matrix.toEuclideanLin.injective
  change Matrix.toLpLin 2 2 (supportProj ρ * ρ) = ρ.toEuclideanLin
  rw [Matrix.toLpLin_mul_same]
  change (supportProj ρ).toEuclideanLin.comp ρ.toEuclideanLin = ρ.toEuclideanLin
  rw [toEuclideanLin_supportProj]
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  exact (LinearMap.range ρ.toEuclideanLin).starProjection_eq_self_iff.mpr
    (LinearMap.mem_range_self _ v)

/-- For Hermitian `ρ`, `ρ * supportProj ρ = ρ`. -/
theorem self_mul_supportProj [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    ρ * supportProj ρ = ρ := by
  have h := congrArg conjTranspose (supportProj_mul_self ρ)
  rw [conjTranspose_mul, hρ.eq, (isOrthProj_supportProj ρ).isHermitian.eq] at h
  exact h

/-- For Hermitian `ρ`, `supportProj ρ` and `ρ` have the exact same kernel. -/
theorem supportProj_mulVec_eq_zero_iff [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) (v : ι → ℂ) :
    supportProj ρ *ᵥ v = 0 ↔ ρ *ᵥ v = 0 := by
  let x : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hmul (M : Matrix ι ι ℂ) : M *ᵥ v = 0 ↔ M.toEuclideanLin x = 0 :=
    ⟨fun h => WithLp.ofLp_injective 2 h, fun h => congrArg WithLp.ofLp h⟩
  rw [hmul, hmul, toEuclideanLin_supportProj]
  change (LinearMap.range ρ.toEuclideanLin).starProjection x = 0 ↔ ρ.toEuclideanLin x = 0
  rw [starProjection_eq_zero_iff_mem_orth]
  have hsym := isSymmetric_toEuclideanLin_of_isHermitian hρ
  constructor
  · intro hx
    have hself : inner ℂ (ρ.toEuclideanLin x) (ρ.toEuclideanLin x) = 0 := by
      have hmem : ρ.toEuclideanLin (ρ.toEuclideanLin x) ∈ LinearMap.range ρ.toEuclideanLin :=
        LinearMap.mem_range_self _ _
      have h0 : inner ℂ (ρ.toEuclideanLin (ρ.toEuclideanLin x)) x = 0 := hx _ hmem
      have hadj : inner ℂ (ρ.toEuclideanLin (ρ.toEuclideanLin x)) x =
          inner ℂ (ρ.toEuclideanLin x) (ρ.toEuclideanLin x) := hsym (ρ.toEuclideanLin x) x
      rw [← hadj]
      exact h0
    exact inner_self_eq_zero.mp hself
  · intro hx u hu
    rcases hu with ⟨y, rfl⟩
    rw [hsym y x, hx, inner_zero_right]

/-- The support projection of an orthogonal projection is itself. -/
theorem supportProj_eq_self_of_isOrthProj [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsOrthProj P) : supportProj P = P := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_supportProj]
  apply LinearMap.ext
  intro x
  have hsym := isSymmetric_toEuclideanLin_of_isHermitian hP.isHermitian
  have hidem : ∀ y, P.toEuclideanLin (P.toEuclideanLin y) = P.toEuclideanLin y := fun y => by
    apply WithLp.ofLp_injective 2
    change P *ᵥ (P *ᵥ y.ofLp) = P *ᵥ y.ofLp
    rw [mulVec_mulVec, hP.mul_self]
  have h1 : P.toEuclideanLin x ∈ LinearMap.range P.toEuclideanLin :=
    LinearMap.mem_range_self _ x
  have h2 : x - P.toEuclideanLin x ∈ (LinearMap.range P.toEuclideanLin)ᗮ := by
    rintro _ ⟨y, rfl⟩
    rw [inner_sub_right, hsym y (P.toEuclideanLin x), hidem x, hsym y x, sub_self]
  have hsplit : x = P.toEuclideanLin x + (x - P.toEuclideanLin x) := by abel
  calc (LinearMap.range P.toEuclideanLin).starProjection x
      = (LinearMap.range P.toEuclideanLin).starProjection (P.toEuclideanLin x) +
        (LinearMap.range P.toEuclideanLin).starProjection (x - P.toEuclideanLin x) := by
          conv_lhs => rw [hsplit]
          exact map_add _ _ _
    _ = P.toEuclideanLin x + 0 := by
          rw [Submodule.starProjection_eq_self_iff.mpr h1,
            (starProjection_eq_zero_iff_mem_orth _ _).mpr h2]
    _ = P.toEuclideanLin x := add_zero _

/-- Uniqueness of the support projection: an orthogonal projection `P` equals `supportProj ρ`
iff it has the same kernel as Hermitian `ρ`. -/
theorem supportProj_eq_iff_ker_eq [Fintype ι] [DecidableEq ι] {ρ P : Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) (hP : IsOrthProj P) :
    supportProj ρ = P ↔ ∀ v : ι → ℂ, P *ᵥ v = 0 ↔ ρ *ᵥ v = 0 := by
  constructor
  · rintro rfl v
    exact supportProj_mulVec_eq_zero_iff hρ v
  · intro hker
    have hrange : LinearMap.range ρ.toEuclideanLin = LinearMap.range P.toEuclideanLin := by
      have hperp : (LinearMap.range ρ.toEuclideanLin)ᗮ = (LinearMap.range P.toEuclideanLin)ᗮ := by
        ext x
        rw [← starProjection_eq_zero_iff_mem_orth, ← starProjection_eq_zero_iff_mem_orth]
        have hp1 : (LinearMap.range ρ.toEuclideanLin).starProjection x =
            (supportProj ρ).toEuclideanLin x := by
          rw [toEuclideanLin_supportProj]; rfl
        have hp2 : (LinearMap.range P.toEuclideanLin).starProjection x =
            (supportProj P).toEuclideanLin x := by
          rw [toEuclideanLin_supportProj]; rfl
        rw [hp1, hp2, supportProj_eq_self_of_isOrthProj hP]
        have hm (M : Matrix ι ι ℂ) : M.toEuclideanLin x = 0 ↔ M *ᵥ x.ofLp = 0 :=
          ⟨fun h => congrArg WithLp.ofLp h, fun h => WithLp.ofLp_injective 2 h⟩
        rw [hm, hm, supportProj_mulVec_eq_zero_iff hρ, hker]
      rw [← Submodule.orthogonal_orthogonal (LinearMap.range ρ.toEuclideanLin),
        ← Submodule.orthogonal_orthogonal (LinearMap.range P.toEuclideanLin), hperp]
    rw [← supportProj_eq_self_of_isOrthProj hP]
    unfold supportProj
    rw [starProjection_congr hrange]

/-- Nonzero scalar multiples have the same support projection. -/
theorem supportProj_smul_of_ne_zero [Fintype ι] [DecidableEq ι] {c : ℂ} (hc : c ≠ 0)
    (ρ : Matrix ι ι ℂ) : supportProj (c • ρ) = supportProj ρ := by
  unfold supportProj
  have hrange : LinearMap.range (c • ρ).toEuclideanLin = LinearMap.range ρ.toEuclideanLin := by
    ext y
    simp only [LinearMap.mem_range, map_smul, LinearMap.smul_apply]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨c • x, by rw [map_smul]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨c⁻¹ • x, by rw [map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩
  rw [starProjection_congr hrange]

/-- Every density matrix has a nonzero support projection. -/
theorem supportProj_ne_zero_of_isDensityMatrix [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) : supportProj ρ ≠ 0 := by
  intro hz
  have h1 := supportProj_mul_self ρ
  rw [hz, Matrix.zero_mul] at h1
  have ht := hρ.trace_eq_one
  rw [← h1, trace_zero] at ht
  exact zero_ne_one ht

/-- Simultaneous coordinate reindexing commutes with `supportProj`. -/
theorem supportProj_reindex [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    supportProj (reindex e e ρ) = reindex e e (supportProj ρ) := by
  rw [supportProj_eq_iff_ker_eq ((isHermitian_reindex_iff e ρ).mpr hρ)
    ((isOrthProj_supportProj ρ).reindex e)]
  intro v
  have hre (M : Matrix ι ι ℂ) :
      reindex e e M *ᵥ v = 0 ↔ M *ᵥ (v ∘ e) = 0 := by
    constructor
    · intro h
      funext i
      have hi := congrFun h (e i)
      simp only [mulVec, dotProduct, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
        Pi.zero_apply] at hi ⊢
      have hsum : ∑ x : κ, M i (e.symm x) * v x = ∑ j : ι, M i j * v (e j) := by
        simpa using e.symm.sum_comp (fun j => M i j * v (e j))
      simpa [Function.comp] using hsum.symm.trans hi
    · intro h
      funext k
      have hk := congrFun h (e.symm k)
      simp only [mulVec, dotProduct, reindex_apply, submatrix_apply, Pi.zero_apply,
        Function.comp] at hk ⊢
      have hsum : ∑ x : κ, M (e.symm k) (e.symm x) * v x =
          ∑ j : ι, M (e.symm k) j * v (e j) := by
        simpa using e.symm.sum_comp (fun j => M (e.symm k) j * v (e j))
      exact hsum.trans hk
  rw [hre, hre, supportProj_mulVec_eq_zero_iff hρ]

/-- Any positive semidefinite matrix dominates a positive scalar multiple of its support
projection. -/
private theorem exists_pos_smul_supportProj_le {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    ∃ c : ℝ, 0 < c ∧ (c : ℂ) • supportProj A ≤ A := by
  by_cases h0 : ∀ i : α, hA.isHermitian.eigenvalues i = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    have hAz : A = 0 := by
      rw [hA.isHermitian.spectral_theorem]
      have hd : diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues : α → ℂ) = 0 := by
        ext i j; by_cases hij : i = j <;> simp [hij, h0]
      rw [hd, map_zero]
    have hPz : supportProj A = 0 := by
      rw [hAz]; unfold supportProj; simp
    rw [hPz, hAz, smul_zero]
  · push Not at h0
    let s := Finset.univ.filter (fun i : α => 0 < hA.isHermitian.eigenvalues i)
    have hs : s.Nonempty := by
      obtain ⟨i, hi⟩ := h0
      exact ⟨i, Finset.mem_filter.mpr
        ⟨mem_univ i, lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm hi)⟩⟩
    let c : ℝ := s.inf' hs hA.isHermitian.eigenvalues
    have hc : 0 < c := (Finset.lt_inf'_iff hs).mpr fun i hi => (Finset.mem_filter.mp hi).2
    refine ⟨c, hc, ?_⟩
    let U := hA.isHermitian.eigenvectorUnitary
    let D : Matrix α α ℂ := diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues)
    let Dp : Matrix α α ℂ := diagonal fun i =>
      if hA.isHermitian.eigenvalues i = 0 then (0 : ℂ) else 1
    have hPspec : supportProj A = Unitary.conjStarAlgAut ℂ _ U Dp := by
      have hDp_proj : IsOrthProj (Unitary.conjStarAlgAut ℂ _ U Dp) := by
        constructor
        · rw [IsHermitian, Unitary.conjStarAlgAut_apply, conjTranspose_mul,
            conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose]
          have hDpH : Dpᴴ = Dp := by
            rw [diagonal_conjTranspose]
            congr 1; funext i
            by_cases hi : hA.isHermitian.eigenvalues i = 0 <;> simp [hi]
          rw [hDpH, Matrix.mul_assoc]
        · rw [← map_mul]
          have hDp2 : Dp * Dp = Dp := by
            rw [diagonal_mul_diagonal]
            congr 1; funext i; by_cases hi : hA.isHermitian.eigenvalues i = 0 <;> simp [hi]
          rw [hDp2]
      rw [supportProj_eq_iff_ker_eq hA.isHermitian hDp_proj]
      intro w
      let w' := (U : Matrix α α ℂ)ᴴ *ᵥ w
      have hU_mul : ∀ M : Matrix α α ℂ,
          (Unitary.conjStarAlgAut ℂ _ U M) *ᵥ w = 0 ↔ M *ᵥ w' = 0 := by
        intro M
        rw [Unitary.conjStarAlgAut_apply]
        change ((U : Matrix α α ℂ) * M * (U : Matrix α α ℂ)ᴴ) *ᵥ w = 0 ↔ M *ᵥ w' = 0
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
        constructor
        · intro h
          have h' := congrArg ((U : Matrix α α ℂ)ᴴ *ᵥ ·) h
          rw [mulVec_mulVec, show (U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ) = 1 from
            Unitary.coe_star_mul_self U, one_mulVec, mulVec_zero] at h'
          exact h'
        · intro h; rw [h, mulVec_zero]
      have hAspec : A = Unitary.conjStarAlgAut ℂ _ U D := hA.isHermitian.spectral_theorem
      rw [hU_mul Dp, hAspec, hU_mul D]
      constructor <;> intro h <;> funext i
      · have hi := congrFun h i
        simp only [D, Dp, mulVec_diagonal, Pi.zero_apply, Function.comp_apply,
          Complex.coe_algebraMap] at hi ⊢
        by_cases he : hA.isHermitian.eigenvalues i = 0
        · simp [he]
        · simp only [he, ↓reduceIte, one_mul] at hi; rw [hi, mul_zero]
      · have hi := congrFun h i
        simp only [D, Dp, mulVec_diagonal, Pi.zero_apply, Function.comp_apply,
          Complex.coe_algebraMap] at hi ⊢
        by_cases he : hA.isHermitian.eigenvalues i = 0
        · simp [he]
        · simp only [he, ↓reduceIte, one_mul]
          exact (mul_eq_zero.mp hi).resolve_left (Complex.ofReal_ne_zero.mpr he)
    rw [hPspec, Matrix.le_iff]
    have hAspec : A = Unitary.conjStarAlgAut ℂ _ U D := hA.isHermitian.spectral_theorem
    have hdiff : A - (c : ℂ) • Unitary.conjStarAlgAut ℂ _ U Dp =
        Unitary.conjStarAlgAut ℂ _ U (D - (c : ℂ) • Dp) := by
      conv_lhs => rw [hAspec]
      rw [map_sub, map_smul]
    rw [hdiff, Unitary.conjStarAlgAut_apply]
    have hDdiff : (D - (c : ℂ) • Dp).PosSemidef := by
      have heq : D - (c : ℂ) • Dp = diagonal (fun i =>
          ((hA.isHermitian.eigenvalues i -
            if hA.isHermitian.eigenvalues i = 0 then 0 else c : ℝ) : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          by_cases he : hA.isHermitian.eigenvalues i = 0 <;> simp [D, Dp, he]
        · simp [D, Dp, hij]
      rw [heq, posSemidef_diagonal_iff]
      intro i
      rw [Complex.zero_le_real]
      by_cases he : hA.isHermitian.eigenvalues i = 0
      · simp [he]
      · simp only [he, ↓reduceIte, sub_nonneg]
        have hpos : 0 < hA.isHermitian.eigenvalues i :=
          lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm he)
        have hmem : i ∈ s := Finset.mem_filter.mpr ⟨mem_univ i, hpos⟩
        exact Finset.inf'_le hA.isHermitian.eigenvalues hmem
    simpa only [Unitary.coe_star, star_eq_conjTranspose] using
      hDdiff.mul_mul_conjTranspose_same (U : Matrix α α ℂ)

/-- For positive semidefinite matrices,
`supportProj (ρ ⊗ₖ σ) = supportProj ρ ⊗ₖ supportProj σ`. -/
theorem supportProj_kronecker [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    supportProj (ρ ⊗ₖ σ) = supportProj ρ ⊗ₖ supportProj σ := by
  have hP := isOrthProj_supportProj ρ
  have hQ := isOrthProj_supportProj σ
  rw [supportProj_eq_iff_ker_eq (hρ.kronecker hσ).isHermitian (hP.kronecker hQ)]
  intro v
  constructor
  · intro hv
    have hmul : (ρ ⊗ₖ σ) *ᵥ v = ((ρ ⊗ₖ σ) * (supportProj ρ ⊗ₖ supportProj σ)) *ᵥ v := by
      rw [← mul_kronecker_mul, self_mul_supportProj hρ.isHermitian,
        self_mul_supportProj hσ.isHermitian]
    rw [hmul, ← mulVec_mulVec, hv, mulVec_zero]
  · intro hv
    have hq : star v ⬝ᵥ ((ρ ⊗ₖ σ) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    obtain ⟨c₁, hc₁, hle₁⟩ := exists_pos_smul_supportProj_le hρ
    obtain ⟨c₂, hc₂, hle₂⟩ := exists_pos_smul_supportProj_le hσ
    have hprod_le : ((c₁ * c₂ : ℝ) : ℂ) • (supportProj ρ ⊗ₖ supportProj σ) ≤ ρ ⊗ₖ σ := by
      have h1 : (((c₁ : ℂ) • supportProj ρ) ⊗ₖ ((c₂ : ℂ) • supportProj σ)) ≤ ρ ⊗ₖ σ := by
        rw [Matrix.le_iff]
        have hdecomp : ρ ⊗ₖ σ - ((c₁ : ℂ) • supportProj ρ) ⊗ₖ ((c₂ : ℂ) • supportProj σ) =
            (ρ - (c₁ : ℂ) • supportProj ρ) ⊗ₖ σ +
              ((c₁ : ℂ) • supportProj ρ) ⊗ₖ (σ - (c₂ : ℂ) • supportProj σ) := by
          ext p q; simp [kroneckerMap_apply]; ring
        rw [hdecomp]
        exact ((Matrix.le_iff.mp hle₁).kronecker hσ).add
          ((hP.posSemidef.smul hc₁.le).kronecker (Matrix.le_iff.mp hle₂))
      have hsm : ((c₁ : ℂ) • supportProj ρ) ⊗ₖ ((c₂ : ℂ) • supportProj σ) =
          ((c₁ * c₂ : ℝ) : ℂ) • (supportProj ρ ⊗ₖ supportProj σ) := by
        ext p q; simp [kroneckerMap_apply]; ring
      rwa [hsm] at h1
    have hnonneg := (Matrix.le_iff.mp hprod_le).dotProduct_mulVec_nonneg v
    rw [sub_mulVec, dotProduct_sub, hq, zero_sub, neg_nonneg, smul_mulVec, dotProduct_smul]
      at hnonneg
    have hPQ_nn := (hP.kronecker hQ).posSemidef.dotProduct_mulVec_nonneg v
    have hPQ_re := (Complex.nonneg_iff.mp hPQ_nn).1
    have hPQ_im := (Complex.nonneg_iff.mp hPQ_nn).2
    have hmul_le : (((c₁ * c₂ : ℝ) : ℂ) •
        (star v ⬝ᵥ ((supportProj ρ ⊗ₖ supportProj σ) *ᵥ v))).re ≤ 0 :=
      (Complex.le_def.mp hnonneg).1
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hmul_le
    have hre0 : (star v ⬝ᵥ ((supportProj ρ ⊗ₖ supportProj σ) *ᵥ v)).re = 0 := by
      nlinarith [mul_pos hc₁ hc₂]
    have hdot0 : star v ⬝ᵥ ((supportProj ρ ⊗ₖ supportProj σ) *ᵥ v) = 0 :=
      Complex.ext hre0 hPQ_im.symm
    exact ((hP.kronecker hQ).posSemidef.dotProduct_mulVec_zero_iff).mp hdot0

end Projections

/-! ### Partial transpose on the second subsystem -/

section PartialTranspose

variable {α β : Type*}

/-- The partial transpose on the second subsystem `β` of a bipartite matrix on `α × β`:
`(partialTranspose X) (a, b) (a', b') = X (a, b') (a', b)`. -/
@[expose] def partialTranspose (X : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  fun p q => X (p.1, q.2) (q.1, p.2)

@[simp] theorem partialTranspose_apply (X : Matrix (α × β) (α × β) ℂ) (a a' : α) (b b' : β) :
    partialTranspose X (a, b) (a', b') = X (a, b') (a', b) :=
  rfl

/-- Partial transpose is an involution. -/
@[simp] theorem partialTranspose_partialTranspose (X : Matrix (α × β) (α × β) ℂ) :
    partialTranspose (partialTranspose X) = X := by
  ext ⟨a, b⟩ ⟨a', b'⟩; rfl

@[simp] theorem partialTranspose_zero :
    partialTranspose (0 : Matrix (α × β) (α × β) ℂ) = 0 := by
  ext ⟨a, b⟩ ⟨a', b'⟩; rfl

@[simp] theorem partialTranspose_one [DecidableEq α] [DecidableEq β] :
    partialTranspose (1 : Matrix (α × β) (α × β) ℂ) = 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [partialTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb, eq_comm]

@[simp] theorem partialTranspose_add (X Y : Matrix (α × β) (α × β) ℂ) :
    partialTranspose (X + Y) = partialTranspose X + partialTranspose Y := by
  ext ⟨a, b⟩ ⟨a', b'⟩; rfl

@[simp] theorem partialTranspose_sub (X Y : Matrix (α × β) (α × β) ℂ) :
    partialTranspose (X - Y) = partialTranspose X - partialTranspose Y := by
  ext ⟨a, b⟩ ⟨a', b'⟩; rfl

@[simp] theorem partialTranspose_neg (X : Matrix (α × β) (α × β) ℂ) :
    partialTranspose (-X) = -partialTranspose X := by
  ext ⟨a, b⟩ ⟨a', b'⟩; rfl

@[simp] theorem partialTranspose_smul (c : ℂ) (X : Matrix (α × β) (α × β) ℂ) :
    partialTranspose (c • X) = c • partialTranspose X := by
  ext ⟨a, b⟩ ⟨a', b'⟩; rfl

theorem partialTranspose_real_smul (c : ℝ) (X : Matrix (α × β) (α × β) ℂ) :
    partialTranspose (c • X) = c • partialTranspose X := by
  ext ⟨a, b⟩ ⟨a', b'⟩; rfl

theorem partialTranspose_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (α × β) (α × β) ℂ) :
    partialTranspose (∑ i ∈ s, f i) = ∑ i ∈ s, partialTranspose (f i) := by
  ext ⟨a, b⟩ ⟨a', b'⟩; simp [partialTranspose]

/-- Partial transpose commutes with conjugate transpose. -/
theorem partialTranspose_conjTranspose (X : Matrix (α × β) (α × β) ℂ) :
    partialTranspose Xᴴ = (partialTranspose X)ᴴ := by
  ext ⟨a, b⟩ ⟨a', b'⟩; rfl

/-- Partial transpose preserves Hermitianness. -/
theorem isHermitian_partialTranspose {X : Matrix (α × β) (α × β) ℂ} (hX : X.IsHermitian) :
    (partialTranspose X).IsHermitian := by
  rw [IsHermitian, ← partialTranspose_conjTranspose, hX.eq]

/-- Partial transpose of a Kronecker product transposes the second factor. -/
theorem partialTranspose_kronecker (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    partialTranspose (A ⊗ₖ B) = A ⊗ₖ Bᵀ := by
  ext ⟨a, b⟩ ⟨a', b'⟩; rfl

/-- Partial transpose preserves the trace. -/
theorem trace_partialTranspose [Fintype α] [Fintype β] (X : Matrix (α × β) (α × β) ℂ) :
    (partialTranspose X).trace = X.trace := by
  simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type, partialTranspose_apply]

/-- Partial transpose preserves the trace inner product `Tr(X * Y)`. -/
theorem trace_partialTranspose_mul_partialTranspose [Fintype α] [Fintype β]
    (X Y : Matrix (α × β) (α × β) ℂ) :
    (partialTranspose X * partialTranspose Y).trace = (X * Y).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    partialTranspose_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ b : β, ∑ a' : α, ∑ b' : β, X (a, b') (a', b) * Y (a', b) (a, b')
      = ∑ b : β, ∑ b' : β, ∑ a' : α, X (a, b') (a', b) * Y (a', b) (a, b') :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b' : β, ∑ b : β, ∑ a' : α, X (a, b') (a', b) * Y (a', b) (a, b') := Finset.sum_comm
    _ = ∑ b' : β, ∑ a' : α, ∑ b : β, X (a, b') (a', b) * Y (a', b) (a, b') :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Partial transpose preserves the Hilbert–Schmidt inner product `Tr(Xᴴ * Y)`. -/
theorem trace_conjTranspose_partialTranspose_mul [Fintype α] [Fintype β]
    (X Y : Matrix (α × β) (α × β) ℂ) :
    ((partialTranspose X)ᴴ * partialTranspose Y).trace = (Xᴴ * Y).trace := by
  rw [← partialTranspose_conjTranspose, trace_partialTranspose_mul_partialTranspose]

/-- Partial transpose as a `ℂ`-linear map. -/
@[expose] def partialTransposeLinearMap (α β : Type*) :
    Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix (α × β) (α × β) ℂ where
  toFun := partialTranspose
  map_add' := partialTranspose_add
  map_smul' := partialTranspose_smul

@[simp] theorem partialTransposeLinearMap_apply (X : Matrix (α × β) (α × β) ℂ) :
    partialTransposeLinearMap α β X = partialTranspose X :=
  rfl

/-- Partial transpose commutes with bipartite coordinate reindexing `eA × eB`. -/
theorem partialTranspose_reindex_prod {α' β' : Type*} (eA : α ≃ α') (eB : β ≃ β')
    (X : Matrix (α × β) (α × β) ℂ) :
    partialTranspose (reindex (eA.prodCongr eB) (eA.prodCongr eB) X) =
      reindex (eA.prodCongr eB) (eA.prodCongr eB) (partialTranspose X) := by
  ext ⟨a', b'⟩ ⟨a'', b''⟩
  rfl

end PartialTranspose

/-! ### Bipartite tensor products and `n`-fold bipartite tensor powers -/

section BipartiteTensor

variable {α₁ β₁ α₂ β₂ α β : Type*}

/-- Canonical equivalence reordering `(α₁ × α₂) × (β₁ × β₂)` to `(α₁ × β₁) × (α₂ × β₂)`. -/
@[expose] def bipartiteReorderEquiv (α₁ β₁ α₂ β₂ : Type*) :
    (α₁ × α₂) × (β₁ × β₂) ≃ (α₁ × β₁) × (α₂ × β₂) where
  toFun := fun ((a₁, a₂), (b₁, b₂)) => ((a₁, b₁), (a₂, b₂))
  invFun := fun ((a₁, b₁), (a₂, b₂)) => ((a₁, a₂), (b₁, b₂))
  left_inv := fun ((_, _), (_, _)) => rfl
  right_inv := fun ((_, _), (_, _)) => rfl

/-- Bipartite tensor product of `P` on `A₁ B₁` and `Q` on `A₂ B₂`, regrouped into the bipartite
cut `(A₁ A₂) : (B₁ B₂)`. -/
@[expose] def bipartiteKron (P : Matrix (α₁ × β₁) (α₁ × β₁) ℂ)
    (Q : Matrix (α₂ × β₂) (α₂ × β₂) ℂ) :
    Matrix ((α₁ × α₂) × (β₁ × β₂)) ((α₁ × α₂) × (β₁ × β₂)) ℂ :=
  reindex (bipartiteReorderEquiv α₁ β₁ α₂ β₂).symm (bipartiteReorderEquiv α₁ β₁ α₂ β₂).symm
    (P ⊗ₖ Q)

@[simp] theorem bipartiteKron_apply (P : Matrix (α₁ × β₁) (α₁ × β₁) ℂ)
    (Q : Matrix (α₂ × β₂) (α₂ × β₂) ℂ) (a₁ a₁' : α₁) (a₂ a₂' : α₂) (b₁ b₁' : β₁) (b₂ b₂' : β₂) :
    bipartiteKron P Q ((a₁, a₂), (b₁, b₂)) ((a₁', a₂'), (b₁', b₂')) =
      P (a₁, b₁) (a₁', b₁') * Q (a₂, b₂) (a₂', b₂') :=
  rfl

/-- Partial transpose distributes strictly over `bipartiteKron`. -/
theorem partialTranspose_bipartiteKron (P : Matrix (α₁ × β₁) (α₁ × β₁) ℂ)
    (Q : Matrix (α₂ × β₂) (α₂ × β₂) ℂ) :
    partialTranspose (bipartiteKron P Q) =
      bipartiteKron (partialTranspose P) (partialTranspose Q) := by
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩; rfl

theorem bipartiteKron_mul [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    (P₁ P₂ : Matrix (α₁ × β₁) (α₁ × β₁) ℂ) (Q₁ Q₂ : Matrix (α₂ × β₂) (α₂ × β₂) ℂ) :
    bipartiteKron P₁ Q₁ * bipartiteKron P₂ Q₂ = bipartiteKron (P₁ * P₂) (Q₁ * Q₂) := by
  classical
  unfold bipartiteKron
  change reindexStarAlgEquiv ℂ ℂ _ (P₁ ⊗ₖ Q₁) * reindexStarAlgEquiv ℂ ℂ _ (P₂ ⊗ₖ Q₂) =
    reindexStarAlgEquiv ℂ ℂ _ ((P₁ * P₂) ⊗ₖ (Q₁ * Q₂))
  rw [← map_mul, ← mul_kronecker_mul]

theorem bipartiteKron_one [DecidableEq α₁] [DecidableEq β₁] [DecidableEq α₂] [DecidableEq β₂] :
    bipartiteKron (1 : Matrix (α₁ × β₁) (α₁ × β₁) ℂ) (1 : Matrix (α₂ × β₂) (α₂ × β₂) ℂ) = 1 := by
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
  simp only [bipartiteKron_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases ha₁ : a₁ = a₁' <;> by_cases hb₁ : b₁ = b₁' <;>
    by_cases ha₂ : a₂ = a₂' <;> by_cases hb₂ : b₂ = b₂' <;>
    simp [ha₁, hb₁, ha₂, hb₂]

theorem trace_bipartiteKron [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    (P : Matrix (α₁ × β₁) (α₁ × β₁) ℂ) (Q : Matrix (α₂ × β₂) (α₂ × β₂) ℂ) :
    (bipartiteKron P Q).trace = P.trace * Q.trace := by
  classical
  unfold bipartiteKron
  rw [trace_reindex, trace_kronecker]

theorem posSemidef_bipartiteKron [Finite α₁] [Finite β₁] [Finite α₂] [Finite β₂]
    {P : Matrix (α₁ × β₁) (α₁ × β₁) ℂ} {Q : Matrix (α₂ × β₂) (α₂ × β₂) ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : (bipartiteKron P Q).PosSemidef := by
  classical
  let := Fintype.ofFinite α₁
  let := Fintype.ofFinite β₁
  let := Fintype.ofFinite α₂
  let := Fintype.ofFinite β₂
  exact (posSemidef_reindex_iff _ _).mpr (hP.kronecker hQ)

theorem IsOrthProj.bipartiteKron [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    {P : Matrix (α₁ × β₁) (α₁ × β₁) ℂ} {Q : Matrix (α₂ × β₂) (α₂ × β₂) ℂ}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q) : IsOrthProj (bipartiteKron P Q) :=
  (hP.kronecker hQ).reindex _

theorem bipartiteKron_le_bipartiteKron [Finite α₁] [Finite β₁] [Finite α₂] [Finite β₂]
    {P E : Matrix (α₁ × β₁) (α₁ × β₁) ℂ} {Q F : Matrix (α₂ × β₂) (α₂ × β₂) ℂ}
    (hP : P.PosSemidef) (hPE : P ≤ E) (hQ : Q.PosSemidef) (hQF : Q ≤ F) :
    bipartiteKron P Q ≤ bipartiteKron E F := by
  classical
  have hF : F.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hQ.nonneg.trans hQF)
  rw [Matrix.le_iff]
  have hdecomp : bipartiteKron E F - bipartiteKron P Q =
      bipartiteKron (E - P) F + bipartiteKron P (F - Q) := by
    ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
    change bipartiteKron E F _ _ - bipartiteKron P Q _ _ =
      bipartiteKron (E - P) F _ _ + bipartiteKron P (F - Q) _ _
    simp only [bipartiteKron_apply, Matrix.sub_apply]
    ring
  rw [hdecomp]
  exact (posSemidef_bipartiteKron (Matrix.le_iff.mp hPE) hF).add
    (posSemidef_bipartiteKron hP (Matrix.le_iff.mp hQF))

/-- The `n`-fold bipartite tensor power `X^{⊗ n}` on `(Fin n → α) × (Fin n → β)`. -/
@[expose] def bipartitePow (X : Matrix (α × β) (α × β) ℂ) (n : ℕ) :
    Matrix ((Fin n → α) × (Fin n → β)) ((Fin n → α) × (Fin n → β)) ℂ :=
  fun p q => ∏ i : Fin n, X (p.1 i, p.2 i) (q.1 i, q.2 i)

@[simp] theorem bipartitePow_apply (X : Matrix (α × β) (α × β) ℂ) (n : ℕ)
    (a a' : Fin n → α) (b b' : Fin n → β) :
    bipartitePow X n (a, b) (a', b') = ∏ i : Fin n, X (a i, b i) (a' i, b' i) :=
  rfl

/-- Partial transpose commutes definitionally with `bipartitePow`. -/
theorem partialTranspose_bipartitePow (X : Matrix (α × β) (α × β) ℂ) (n : ℕ) :
    partialTranspose (bipartitePow X n) = bipartitePow (partialTranspose X) n :=
  rfl

private def finArrowProdEquiv (α β : Type*) (n : ℕ) :
    (Fin n → α × β) ≃ (Fin n → α) × (Fin n → β) where
  toFun := fun p => (fun i => (p i).1, fun i => (p i).2)
  invFun := fun q i => (q.1 i, q.2 i)
  left_inv := fun _ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

theorem bipartitePow_mul [Fintype α] [Fintype β] (X Y : Matrix (α × β) (α × β) ℂ) (n : ℕ) :
    bipartitePow X n * bipartitePow Y n = bipartitePow (X * Y) n := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.mul_apply, bipartitePow_apply, Fintype.sum_prod_type]
  have heq : (∑ x : Fin n → α, ∑ y : Fin n → β,
      (∏ i : Fin n, X (a i, b i) (x i, y i)) * ∏ i : Fin n, Y (x i, y i) (a' i, b' i)) =
      ∑ p : Fin n → α × β, ∏ i : Fin n, X (a i, b i) (p i) * Y (p i) (a' i, b' i) := by
    rw [← Fintype.sum_prod_type']
    refine ((finArrowProdEquiv α β n).sum_comp fun q : (Fin n → α) × (Fin n → β) =>
      (∏ i : Fin n, X (a i, b i) (q.1 i, q.2 i)) *
        ∏ i : Fin n, Y (q.1 i, q.2 i) (a' i, b' i)).symm.trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [Finset.prod_mul_distrib, finArrowProdEquiv]
  rw [heq]
  have hps : ∑ p : Fin n → α × β, ∏ i : Fin n, (fun i (q : α × β) =>
      X (a i, b i) q * Y q (a' i, b' i)) i (p i) =
      ∏ i : Fin n, ∑ q : α × β, X (a i, b i) q * Y q (a' i, b' i) :=
    (Fintype.prod_sum fun i (q : α × β) => X (a i, b i) q * Y q (a' i, b' i)).symm
  rw [hps]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]

theorem bipartitePow_conjTranspose (X : Matrix (α × β) (α × β) ℂ) (n : ℕ) :
    (bipartitePow X n)ᴴ = bipartitePow Xᴴ n := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [conjTranspose_apply, bipartitePow_apply, Complex.star_def, map_prod]

theorem bipartitePow_one [DecidableEq α] [DecidableEq β] (n : ℕ) :
    bipartitePow (1 : Matrix (α × β) (α × β) ℂ) n = 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [bipartitePow_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : a = a' ∧ b = b'
  · rcases h with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin n, ¬ (a i = a' i ∧ b i = b' i) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem bipartitePow_zero (X : Matrix (α × β) (α × β) ℂ) :
    bipartitePow X 0 = 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  have ha : a = a' := Subsingleton.elim a a'
  have hb : b = b' := Subsingleton.elim b b'
  subst ha; subst hb
  simp [bipartitePow_apply]

theorem trace_bipartitePow [Fintype α] [Fintype β] (X : Matrix (α × β) (α × β) ℂ) (n : ℕ) :
    (bipartitePow X n).trace = X.trace ^ n := by
  simp only [Matrix.trace, diag_apply, bipartitePow_apply, Fintype.sum_prod_type]
  have heq : (∑ a : Fin n → α, ∑ b : Fin n → β, ∏ i : Fin n, X (a i, b i) (a i, b i)) =
      ∑ p : Fin n → α × β, ∏ i : Fin n, X (p i) (p i) := by
    rw [← Fintype.sum_prod_type']
    exact ((finArrowProdEquiv α β n).sum_comp
      (fun q : (Fin n → α) × (Fin n → β) => ∏ i : Fin n, X (q.1 i, q.2 i) (q.1 i, q.2 i))).symm
  rw [heq]
  have hps : ∑ p : Fin n → α × β, ∏ i : Fin n, (fun (_ : Fin n) (q : α × β) => X q q) i (p i) =
      ∏ _i : Fin n, ∑ q : α × β, X q q :=
    (Fintype.prod_sum fun (_ : Fin n) (q : α × β) => X q q).symm
  rw [hps, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Fintype.sum_prod_type]

/-- Equivalence splitting `Fin (m + n) → γ` into `(Fin m → γ) × (Fin n → γ)`. -/
@[expose] def finAddArrowEquiv (γ : Type*) (m n : ℕ) :
    (Fin (m + n) → γ) ≃ (Fin m → γ) × (Fin n → γ) :=
  ((Equiv.arrowCongr finSumFinEquiv (Equiv.refl γ)).symm).trans (Equiv.sumArrowEquivProdArrow _ _ _)

/-- Equivalence relating `Fin 1 → γ` to `γ`. -/
@[expose] def finOneArrowEquiv (γ : Type*) : (Fin 1 → γ) ≃ γ :=
  Equiv.funUnique (Fin 1) γ

/-- `bipartitePow X 1` is `X` reindexed by `finOneArrowEquiv`. -/
theorem bipartitePow_one_reindex (X : Matrix (α × β) (α × β) ℂ) :
    reindex ((finOneArrowEquiv α).prodCongr (finOneArrowEquiv β))
      ((finOneArrowEquiv α).prodCongr (finOneArrowEquiv β)) (bipartitePow X 1) = X := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [reindex_apply, bipartitePow_apply, finOneArrowEquiv]

/-- `bipartitePow X (m + n)` reindexes to `bipartiteKron (bipartitePow X m) (bipartitePow X n)`. -/
theorem bipartitePow_add_reindex (X : Matrix (α × β) (α × β) ℂ) (m n : ℕ) :
    reindex ((finAddArrowEquiv α m n).prodCongr (finAddArrowEquiv β m n))
      ((finAddArrowEquiv α m n).prodCongr (finAddArrowEquiv β m n))
      (bipartitePow X (m + n)) =
      bipartiteKron (bipartitePow X m) (bipartitePow X n) := by
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
  simp only [reindex_apply, submatrix_apply, bipartitePow_apply, bipartiteKron_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply]
  rw [← finSumFinEquiv.prod_comp]
  rw [Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [finAddArrowEquiv]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp [finAddArrowEquiv]

/-- Positive semidefiniteness is preserved by `bipartitePow`. -/
theorem posSemidef_bipartitePow [Finite α] [Finite β] {X : Matrix (α × β) (α × β) ℂ}
    (hX : X.PosSemidef) (n : ℕ) : (bipartitePow X n).PosSemidef := by
  classical
  induction n with
  | zero =>
    rw [bipartitePow_zero]
    exact PosSemidef.one
  | succ n ih =>
    have h1 : (bipartitePow X 1).PosSemidef := by
      rw [← posSemidef_reindex_iff ((finOneArrowEquiv α).prodCongr (finOneArrowEquiv β)),
        bipartitePow_one_reindex]
      exact hX
    rw [← posSemidef_reindex_iff ((finAddArrowEquiv α n 1).prodCongr (finAddArrowEquiv β n 1)),
      bipartitePow_add_reindex]
    exact posSemidef_bipartiteKron ih h1

/-- Orthogonal projections are preserved by `bipartitePow`. -/
theorem IsOrthProj.bipartitePow [Fintype α] [Fintype β]
    {P : Matrix (α × β) (α × β) ℂ} (hP : IsOrthProj P) (n : ℕ) :
    IsOrthProj (bipartitePow P n) :=
  ⟨by rw [IsHermitian, bipartitePow_conjTranspose, hP.isHermitian.eq],
    by rw [bipartitePow_mul, hP.mul_self]⟩

/-- Density matrices are preserved by `bipartitePow`. -/
theorem isDensityMatrix_bipartitePow [Fintype α] [Fintype β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) (n : ℕ) :
    Cslib.Quantum.IsDensityMatrix (bipartitePow ρ n) :=
  ⟨posSemidef_bipartitePow hρ.posSemidef n, by rw [trace_bipartitePow, hρ.trace_eq_one, one_pow]⟩

/-- `bipartitePow` of a nonzero orthogonal projection is nonzero. -/
theorem bipartitePow_ne_zero [Fintype α] [Fintype β]
    {P : Matrix (α × β) (α × β) ℂ} (hP : IsOrthProj P) (hne : P ≠ 0) (n : ℕ) :
    bipartitePow P n ≠ 0 := by
  intro hz
  have ht := congrArg Matrix.trace hz
  rw [trace_bipartitePow, trace_zero] at ht
  have htr0 : P.trace = 0 := eq_zero_of_pow_eq_zero ht
  have hpos := hP.trace_re_pos_of_ne_zero hne
  rw [htr0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- `supportProj` commutes with `bipartiteKron`. -/
theorem supportProj_bipartiteKron [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq α₂] [DecidableEq β₂]
    {ρ : Matrix (α₁ × β₁) (α₁ × β₁) ℂ} {σ : Matrix (α₂ × β₂) (α₂ × β₂) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    supportProj (bipartiteKron ρ σ) = bipartiteKron (supportProj ρ) (supportProj σ) := by
  unfold bipartiteKron
  rw [supportProj_reindex _ (hρ.kronecker hσ).isHermitian, supportProj_kronecker hρ hσ]

/-- `supportProj` commutes with `bipartitePow`. -/
theorem supportProj_bipartitePow [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) (n : ℕ) :
    supportProj (bipartitePow ρ n) = bipartitePow (supportProj ρ) n := by
  induction n with
  | zero =>
    rw [bipartitePow_zero, bipartitePow_zero]
    exact supportProj_eq_self_of_isOrthProj isOrthProj_one
  | succ n ih =>
    have h1 : supportProj (bipartitePow ρ 1) = bipartitePow (supportProj ρ) 1 := by
      let e := (finOneArrowEquiv α).prodCongr (finOneArrowEquiv β)
      have hl : reindex e e (supportProj (bipartitePow ρ 1)) = supportProj ρ := by
        rw [← supportProj_reindex e (posSemidef_bipartitePow hρ 1).isHermitian,
          bipartitePow_one_reindex]
      have hr : reindex e e (bipartitePow (supportProj ρ) 1) = supportProj ρ :=
        bipartitePow_one_reindex (supportProj ρ)
      exact (reindex e e).injective (hl.trans hr.symm)
    let e := (finAddArrowEquiv α n 1).prodCongr (finAddArrowEquiv β n 1)
    apply (reindex e e).injective
    rw [← supportProj_reindex e (posSemidef_bipartitePow hρ (n + 1)).isHermitian,
      bipartitePow_add_reindex, bipartitePow_add_reindex,
      supportProj_bipartiteKron (posSemidef_bipartitePow hρ n) (posSemidef_bipartitePow hρ 1),
      ih, h1]

end BipartiteTensor

end Papers.arxiv_2608_12135
