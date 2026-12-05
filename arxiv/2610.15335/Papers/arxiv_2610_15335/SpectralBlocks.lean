module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Li, Qihang Wang, "Convergence of cyclic
   steepest descent for quadratics with two distinct eigenvalues", arXiv:2610.15335 (v2),
   https://arxiv.org/abs/2610.15335. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SteepestDescent.Quadratic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Spectral Block Decomposition and Exact Ratio Dynamics for Two-Spectrum CSD

Formalization under standard Lean axioms of the spectral-block framework, block-update laws,
persistence of mixed eigenspace components, exact cycle-boundary ratio recurrence, and a concrete
non-diagonal four-dimensional multiplicity-$(2, 2)$ benchmark for cyclic steepest descent (CSD) on
strictly convex quadratics whose Hessian has two distinct eigenvalues.

## Main declarations

- **Orthogonal projector matrices**: `IsOrthogonalProjMatrix`,
  `IsOrthogonalProjMatrix.euclideanLin_idem`,
  `IsOrthogonalProjMatrix.inner_euclideanLin_eq_norm_sq`,
  `IsOrthogonalProjMatrix.norm_euclideanLin_le`, `IsOrthogonalProjMatrix.one_sub`,
  `IsOrthogonalProjMatrix.trace_eq_rank`, `isOrthogonalProjMatrix_iff_exists_starProjection`,
  `matrix_rank_ne_zero_iff`, `matrix_rank_ne_zero_iff_exists_euclideanLin_ne_zero`.
- **Two-spectrum Hessian decomposition and spectral equivalence**: `IsTwoSpectrumDecomp`,
  `IsTwoSpectrumDecomp.of_proj_compl`, `IsTwoSpectrumDecomp.norm_sq_eq_add_proj_sq`,
  `IsTwoSpectrumDecomp.norm_le_sqrt_two_mul_max_proj`, `IsTwoSpectrumDecomp.rayleigh_bounds`,
  `IsTwoSpectrumDecomp.posDef`, `IsTwoSpectrumDecomp.inv_eq`,
  `IsTwoSpectrumDecomp.norm_csdError_sq_eq`, `IsTwoSpectrumDecomp.norm_csdGrad_bounds`,
  `lagrangeProjLow`, `lagrangeProjHigh`, `IsTwoSpectrumDecomp.eq_lagrangeProjLow`,
  `IsTwoSpectrumDecomp.eq_lagrangeProjHigh`, `IsTwoSpectrumDecomp.range_euclideanLin_P`,
  `IsTwoSpectrumDecomp.range_euclideanLin_Q`, `IsTwoSpectrumDecomp.eigenvalues_eq_pair`,
  `isTwoSpectrumDecomp_of_two_eigenvalues`.
- **Block ratio, Rayleigh parameter, block update, persistence, and ratio recurrence**:
  `blockRatio`, `blockRayleigh`, `csdCycleRatio`, `csdCycleRayleigh`,
  `quadExactStepsize_eq_inv_blockRayleigh`, `blockRayleigh_mem_Ioo`, `blockRayleigh_sub_low`,
  `high_sub_blockRayleigh`, `csdGrad_proj_P_cycle_offset`, `csdGrad_proj_Q_cycle_offset`,
  `lem_block_update`, `csdGrad_proj_P_ne_zero`, `csdGrad_proj_Q_ne_zero`, `csdCycleRatio_succ`,
  `csdCycleRatio_succ_rpow`, `log_csdCycleRatio_eq_pow`, `abs_log_csdCycleRatio_eq_pow`.
- **Non-diagonal four-dimensional multiplicity-$(2, 2)$ benchmark**: `bench4ProjLow`,
  `bench4ProjHigh`, `bench4Hessian`, `bench4Rhs`, `isTwoSpectrumDecomp_bench4`,
  `bench4Hessian_offDiag_ne_zero`, `bench4ProjLow_rank`, `bench4ProjHigh_rank`.

## Source correspondence

Anchored to `arXiv:2610.15335v2` (`main.tex`):
- Section 2 (Eqs. (2)–(4)): connected to `Optimization.quadExactStepsize`,
  `Optimization.cyclicSteepestDescent`, `Optimization.csdGrad`, and `Optimization.csdError`.
- Eq. (5): `IsOrthogonalProjMatrix`, `IsTwoSpectrumDecomp`, `lagrangeProjLow`, `lagrangeProjHigh`,
  `IsTwoSpectrumDecomp.eigenvalues_eq_pair`, and `isTwoSpectrumDecomp_of_two_eigenvalues`.
- Eq. (6): `blockRatio`, `blockRayleigh`, `csdCycleRatio`, `csdCycleRayleigh`,
  `quadExactStepsize_eq_inv_blockRayleigh`, and `blockRayleigh_mem_Ioo`.
- Lemma 2.1 and Eq. (7): `csdGrad_proj_P_cycle_offset`, `csdGrad_proj_Q_cycle_offset`, and
  `lem_block_update`.
- Section 3 (Eqs. (9)–(10)): `blockRayleigh_sub_low`, `high_sub_blockRayleigh`,
  `csdGrad_proj_P_ne_zero`, `csdGrad_proj_Q_ne_zero`, `csdCycleRatio_succ`,
  `csdCycleRatio_succ_rpow`, `log_csdCycleRatio_succ`, `log_csdCycleRatio_eq_pow`, and
  `abs_log_csdCycleRatio_eq_pow`.
-/

@[expose] public section

namespace Papers.arxiv_2610_15335

open Optimization
open scoped Matrix

section OrthogonalProjectorMatrices

/-! ### Orthogonal projector matrices and Hilbert-space bridges -/

variable {ι : Type*} [Fintype ι]

private theorem euclideanLin_injective_matrix {A B : Matrix ι ι ℝ}
    (h : ∀ x : EuclideanSpace ℝ ι, euclideanLin A x = euclideanLin B x) : A = B := by
  classical
  have hlin : Matrix.toEuclideanLin A = Matrix.toEuclideanLin B := by
    rw [← euclideanLin_eq_toEuclideanLin, ← euclideanLin_eq_toEuclideanLin]
    exact LinearMap.ext h
  exact Matrix.toEuclideanLin.injective hlin

/-- Real symmetric idempotent matrix predicate (`Pᵀ = P` and `P * P = P`). -/
def IsOrthogonalProjMatrix (P : Matrix ι ι ℝ) : Prop := P.IsSymm ∧ P * P = P

theorem isOrthogonalProjMatrix_def (P : Matrix ι ι ℝ) :
    IsOrthogonalProjMatrix P = (P.IsSymm ∧ P * P = P) := rfl

@[simp, grind =] theorem isOrthogonalProjMatrix_iff {P : Matrix ι ι ℝ} :
    IsOrthogonalProjMatrix P ↔ P.IsSymm ∧ P * P = P := Iff.rfl

theorem IsOrthogonalProjMatrix.isSymm {P : Matrix ι ι ℝ} (hP : IsOrthogonalProjMatrix P) :
    P.IsSymm := hP.1
theorem IsOrthogonalProjMatrix.mul_self {P : Matrix ι ι ℝ} (hP : IsOrthogonalProjMatrix P) :
    P * P = P := hP.2
theorem IsOrthogonalProjMatrix.isHermitian {P : Matrix ι ι ℝ} (hP : IsOrthogonalProjMatrix P) :
    P.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hP.isSymm.eq]

/-- Idempotence of `euclideanLin P` on `EuclideanSpace ℝ ι` for an orthogonal projector `P`. -/
theorem IsOrthogonalProjMatrix.euclideanLin_idem {P : Matrix ι ι ℝ}
    (hP : IsOrthogonalProjMatrix P) (x : EuclideanSpace ℝ ι) :
    euclideanLin P (euclideanLin P x) = euclideanLin P x := by
  rw [← euclideanLin_mul_apply, hP.mul_self]

/-- Self-adjointness identity `⟨x, Px⟩ = ‖Px‖²` for an orthogonal projector matrix `P`. -/
theorem IsOrthogonalProjMatrix.inner_euclideanLin_eq_norm_sq {P : Matrix ι ι ℝ}
    (hP : IsOrthogonalProjMatrix P) (x : EuclideanSpace ℝ ι) :
    inner ℝ x (euclideanLin P x) = ‖euclideanLin P x‖ ^ 2 := by
  calc inner ℝ x (euclideanLin P x)
      = inner ℝ x (euclideanLin P (euclideanLin P x)) := by rw [hP.euclideanLin_idem]
    _ = inner ℝ (euclideanLin P x) (euclideanLin P x) :=
          inner_euclideanLin_symm hP.isSymm x (euclideanLin P x)
    _ = ‖euclideanLin P x‖ ^ 2 := real_inner_self_eq_norm_sq (euclideanLin P x)

private theorem IsOrthogonalProjMatrix.inner_self_sub_eq_zero {P : Matrix ι ι ℝ}
    (hP : IsOrthogonalProjMatrix P) (x : EuclideanSpace ℝ ι) :
    inner ℝ (euclideanLin P x) (x - euclideanLin P x) = 0 := by
  rw [inner_sub_right, real_inner_comm x (euclideanLin P x), hP.inner_euclideanLin_eq_norm_sq,
    real_inner_self_eq_norm_sq, sub_self]

/-- Norm contractivity `‖Px‖ ≤ ‖x‖` of an orthogonal projector matrix on `EuclideanSpace ℝ ι`. -/
theorem IsOrthogonalProjMatrix.norm_euclideanLin_le {P : Matrix ι ι ℝ}
    (hP : IsOrthogonalProjMatrix P) (x : EuclideanSpace ℝ ι) : ‖euclideanLin P x‖ ≤ ‖x‖ := by
  have hsq : ‖x‖ ^ 2 = ‖euclideanLin P x‖ ^ 2 + ‖x - euclideanLin P x‖ ^ 2 := by
    calc ‖x‖ ^ 2 = ‖euclideanLin P x + (x - euclideanLin P x)‖ ^ 2 := by rw [add_sub_cancel]
      _ = ‖euclideanLin P x‖ ^ 2 + 2 * inner ℝ (euclideanLin P x) (x - euclideanLin P x) +
            ‖x - euclideanLin P x‖ ^ 2 := norm_add_sq_real _ _
      _ = ‖euclideanLin P x‖ ^ 2 + ‖x - euclideanLin P x‖ ^ 2 := by
            rw [hP.inner_self_sub_eq_zero x]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [sq_nonneg ‖x - euclideanLin P x‖])

/-- The complementary matrix `1 - P` of an orthogonal projector `P` is an orthogonal projector. -/
theorem IsOrthogonalProjMatrix.one_sub [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : IsOrthogonalProjMatrix P) : IsOrthogonalProjMatrix (1 - P) := by
  refine ⟨Matrix.isSymm_one.sub hP.isSymm, ?_⟩
  rw [sub_mul, mul_sub, mul_sub, mul_one, mul_one, one_mul, hP.mul_self, sub_self, sub_zero]

/-- Equivalence between `IsOrthogonalProjMatrix P` and agreement of `euclideanLin P` with the
Hilbert-space `Submodule.starProjection` onto a submodule of `EuclideanSpace ℝ ι`. -/
theorem isOrthogonalProjMatrix_iff_exists_starProjection {P : Matrix ι ι ℝ} :
    IsOrthogonalProjMatrix P ↔
      ∃ U : Submodule ℝ (EuclideanSpace ℝ ι),
        ∀ x : EuclideanSpace ℝ ι, euclideanLin P x = U.starProjection x := by
  refine ⟨fun hP ↦ ⟨LinearMap.range (euclideanLin P), fun x ↦ ?_⟩, fun ⟨U, hU⟩ ↦ ⟨?_, ?_⟩⟩
  · symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨x, rfl⟩ ?_
    rintro _ ⟨z, rfl⟩
    rw [inner_sub_left, inner_euclideanLin_symm hP.isSymm (euclideanLin P x) z,
      inner_euclideanLin_symm hP.isSymm x z, hP.euclideanLin_idem, sub_self]
  · have h_adj : ∀ x y : EuclideanSpace ℝ ι,
        inner ℝ (euclideanLin Pᵀ x) y = inner ℝ (euclideanLin P x) y := fun x y ↦ by
      calc
        inner ℝ (euclideanLin Pᵀ x) y
            = dotProduct (Pᵀ.mulVec x.ofLp) y.ofLp := inner_euclideanLin_left Pᵀ x y
        _ = dotProduct (P.vecMul x.ofLp) y.ofLp := by rw [Matrix.mulVec_transpose]
        _ = dotProduct x.ofLp (P.mulVec y.ofLp) := (Matrix.dotProduct_mulVec x.ofLp P y.ofLp).symm
        _ = inner ℝ x (euclideanLin P y) := (inner_euclideanLin_right P x y).symm
        _ = inner ℝ x (U.starProjection y) := by rw [hU y]
        _ = inner ℝ (U.starProjection x) y := (U.inner_starProjection_left_eq_right x y).symm
        _ = inner ℝ (euclideanLin P x) y := by rw [← hU x]
    exact euclideanLin_injective_matrix fun x ↦ ext_inner_right ℝ (h_adj x)
  · refine euclideanLin_injective_matrix fun x ↦ ?_
    rw [euclideanLin_mul_apply, hU x, hU (U.starProjection x),
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem U x)]

/-- A real matrix over a finite index type has nonzero rank if and only if it is nonzero. -/
theorem matrix_rank_ne_zero_iff {P : Matrix ι ι ℝ} : P.rank ≠ 0 ↔ P ≠ 0 := by
  refine not_congr ?_
  change Module.finrank ℝ (LinearMap.range P.mulVecLin) = 0 ↔ P = 0
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  classical
  ext i j
  have hcol := congrFun (DFunLike.congr_fun h0 (Pi.single j 1)) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using hcol

/-- A real matrix over a finite index type has nonzero rank if and only if `euclideanLin P` acts
nontrivially on at least one vector in `EuclideanSpace ℝ ι`. -/
theorem matrix_rank_ne_zero_iff_exists_euclideanLin_ne_zero {P : Matrix ι ι ℝ} :
    P.rank ≠ 0 ↔ ∃ x : EuclideanSpace ℝ ι, euclideanLin P x ≠ 0 := by
  rw [matrix_rank_ne_zero_iff]
  refine ⟨fun hP ↦ ?_, fun ⟨x, hx⟩ h0 ↦ hx (by simp [h0])⟩
  by_contra! hall
  exact hP (euclideanLin_injective_matrix fun x ↦ by simp [hall x])

/-- The trace of an orthogonal projector matrix equals its matrix rank cast to `ℝ`. -/
theorem IsOrthogonalProjMatrix.trace_eq_rank {P : Matrix ι ι ℝ} (hP : IsOrthogonalProjMatrix P) :
    P.trace = (P.rank : ℝ) := by
  classical
  have hH : P.IsHermitian := hP.isHermitian
  have heig : ∀ i : ι, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := fun i ↦ by
    have hv_ne : (hH.eigenvectorBasis i).ofLp ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.mpr (hH.eigenvectorBasis.orthonormal.ne_zero i)
    have hmul := hH.mulVec_eigenvectorBasis i
    have hmul2 : P *ᵥ (P *ᵥ (hH.eigenvectorBasis i).ofLp) =
        (hH.eigenvalues i * hH.eigenvalues i) • (hH.eigenvectorBasis i).ofLp := by
      rw [hmul, Matrix.mulVec_smul, hmul, smul_smul]
    rw [Matrix.mulVec_mulVec, hP.mul_self, hmul] at hmul2
    have hsub : (hH.eigenvalues i * hH.eigenvalues i - hH.eigenvalues i) •
        (hH.eigenvectorBasis i).ofLp = 0 := by rw [sub_smul, hmul2, sub_self]
    rcases smul_eq_zero.mp hsub with hscalar | hvec
    · rcases mul_eq_zero.mp (by linarith : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0)
        with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    · exact (hv_ne hvec).elim
  rw [hH.trace_eq_sum_eigenvalues, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases heig i with h0 | h1
  · simp [h0]
  · simp [h1]

end OrthogonalProjectorMatrices

section LagrangeProjectors

variable {ι : Type*} [DecidableEq ι]

/-- Lagrange-interpolated projector `(b - a)⁻¹ • (b • 1 - A)` onto the lower eigenspace `a`. -/
noncomputable def lagrangeProjLow (A : Matrix ι ι ℝ) (a b : ℝ) : Matrix ι ι ℝ :=
  (b - a)⁻¹ • (b • 1 - A)
theorem lagrangeProjLow_def (A : Matrix ι ι ℝ) (a b : ℝ) :
    lagrangeProjLow A a b = (b - a)⁻¹ • (b • 1 - A) := rfl

/-- Lagrange-interpolated projector `(b - a)⁻¹ • (A - a • 1)` onto the upper eigenspace `b`. -/
noncomputable def lagrangeProjHigh (A : Matrix ι ι ℝ) (a b : ℝ) : Matrix ι ι ℝ :=
  (b - a)⁻¹ • (A - a • 1)
theorem lagrangeProjHigh_def (A : Matrix ι ι ℝ) (a b : ℝ) :
    lagrangeProjHigh A a b = (b - a)⁻¹ • (A - a • 1) := rfl

end LagrangeProjectors

section TwoSpectrumDecomposition

/-! ### Two-spectrum Hessian decomposition and spectral theorem equivalence -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two-spectrum decomposition `A = a • P + b • Q` of a real symmetric positive-definite Hessian
with distinct eigenvalues `0 < a < b` and complementary nonzero orthogonal projectors `P, Q`. -/
def IsTwoSpectrumDecomp (A P Q : Matrix ι ι ℝ) (a b : ℝ) : Prop :=
  0 < a ∧ a < b ∧ IsOrthogonalProjMatrix P ∧ IsOrthogonalProjMatrix Q ∧
    P.rank ≠ 0 ∧ Q.rank ≠ 0 ∧ P + Q = 1 ∧ P * Q = 0 ∧ A = a • P + b • Q

theorem isTwoSpectrumDecomp_def (A P Q : Matrix ι ι ℝ) (a b : ℝ) :
    IsTwoSpectrumDecomp A P Q a b =
      (0 < a ∧ a < b ∧ IsOrthogonalProjMatrix P ∧ IsOrthogonalProjMatrix Q ∧
        P.rank ≠ 0 ∧ Q.rank ≠ 0 ∧ P + Q = 1 ∧ P * Q = 0 ∧ A = a • P + b • Q) := rfl

@[simp, grind =] theorem isTwoSpectrumDecomp_iff {A P Q : Matrix ι ι ℝ} {a b : ℝ} :
    IsTwoSpectrumDecomp A P Q a b ↔
      0 < a ∧ a < b ∧ IsOrthogonalProjMatrix P ∧ IsOrthogonalProjMatrix Q ∧
        P.rank ≠ 0 ∧ Q.rank ≠ 0 ∧ P + Q = 1 ∧ P * Q = 0 ∧ A = a • P + b • Q := Iff.rfl

namespace IsTwoSpectrumDecomp

variable {A P Q : Matrix ι ι ℝ} {a b : ℝ}

theorem ha_pos (h : IsTwoSpectrumDecomp A P Q a b) : 0 < a := h.1
theorem hab (h : IsTwoSpectrumDecomp A P Q a b) : a < b := h.2.1
theorem hb_pos (h : IsTwoSpectrumDecomp A P Q a b) : 0 < b := lt_trans h.ha_pos h.hab
theorem hba_pos (h : IsTwoSpectrumDecomp A P Q a b) : 0 < b - a := sub_pos.mpr h.hab
theorem hP (h : IsTwoSpectrumDecomp A P Q a b) : IsOrthogonalProjMatrix P := h.2.2.1
theorem hQ (h : IsTwoSpectrumDecomp A P Q a b) : IsOrthogonalProjMatrix Q := h.2.2.2.1
theorem rank_P_ne_zero (h : IsTwoSpectrumDecomp A P Q a b) : P.rank ≠ 0 := h.2.2.2.2.1
theorem rank_Q_ne_zero (h : IsTwoSpectrumDecomp A P Q a b) : Q.rank ≠ 0 := h.2.2.2.2.2.1
theorem add_eq_one (h : IsTwoSpectrumDecomp A P Q a b) : P + Q = 1 := h.2.2.2.2.2.2.1
theorem mul_eq_zero (h : IsTwoSpectrumDecomp A P Q a b) : P * Q = 0 := h.2.2.2.2.2.2.2.1
theorem eq_smul_add (h : IsTwoSpectrumDecomp A P Q a b) : A = a • P + b • Q := h.2.2.2.2.2.2.2.2
theorem P_ne_zero (h : IsTwoSpectrumDecomp A P Q a b) : P ≠ 0 :=
  matrix_rank_ne_zero_iff.mp h.rank_P_ne_zero
theorem Q_ne_zero (h : IsTwoSpectrumDecomp A P Q a b) : Q ≠ 0 :=
  matrix_rank_ne_zero_iff.mp h.rank_Q_ne_zero

/-- Constructor for `IsTwoSpectrumDecomp` from a nonzero orthogonal projector `P` and its nonzero
complement `Q = 1 - P`. -/
theorem of_proj_compl (ha : 0 < a) (hab : a < b) (hP : IsOrthogonalProjMatrix P)
    (hQ_eq : Q = 1 - P) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hA : A = a • P + b • Q) :
    IsTwoSpectrumDecomp A P Q a b := by
  refine ⟨ha, hab, hP, hQ_eq ▸ hP.one_sub, matrix_rank_ne_zero_iff.mpr hP0,
    matrix_rank_ne_zero_iff.mpr hQ0, by rw [hQ_eq, add_sub_cancel], ?_, hA⟩
  rw [hQ_eq, mul_sub, mul_one, hP.mul_self, sub_self]

/-- Reversed mutual annihilation `Q * P = 0`. -/
theorem mul_QP_eq_zero (h : IsTwoSpectrumDecomp A P Q a b) : Q * P = 0 := by
  rw [← h.hQ.isSymm.eq, ← h.hP.isSymm.eq, ← Matrix.transpose_mul, h.mul_eq_zero,
    Matrix.transpose_zero]

/-- Rank-sum identity `P.rank + Q.rank = Fintype.card ι`. -/
theorem rank_add_rank (h : IsTwoSpectrumDecomp A P Q a b) : P.rank + Q.rank = Fintype.card ι := by
  have htr : (P + Q).trace = (1 : Matrix ι ι ℝ).trace := congrArg Matrix.trace h.add_eq_one
  rw [Matrix.trace_add, h.hP.trace_eq_rank, h.hQ.trace_eq_rank, Matrix.trace_one] at htr
  exact_mod_cast htr

theorem euclideanLin_P_Q (h : IsTwoSpectrumDecomp A P Q a b) (x : EuclideanSpace ℝ ι) :
    euclideanLin P (euclideanLin Q x) = 0 := by
  rw [← euclideanLin_mul_apply, h.mul_eq_zero, euclideanLin_zero, LinearMap.zero_apply]

theorem euclideanLin_Q_P (h : IsTwoSpectrumDecomp A P Q a b) (x : EuclideanSpace ℝ ι) :
    euclideanLin Q (euclideanLin P x) = 0 := by
  rw [← euclideanLin_mul_apply, h.mul_QP_eq_zero, euclideanLin_zero, LinearMap.zero_apply]

/-- Vector resolution of the identity `Px + Qx = x` on `EuclideanSpace ℝ ι`. -/
theorem proj_add_proj (h : IsTwoSpectrumDecomp A P Q a b) (x : EuclideanSpace ℝ ι) :
    euclideanLin P x + euclideanLin Q x = x := by
  rw [← LinearMap.add_apply, ← euclideanLin_add, h.add_eq_one, euclideanLin_one, LinearMap.id_apply]

/-- Mutual Euclidean orthogonality `⟨Px, Qy⟩ = 0` of the two spectral blocks. -/
theorem inner_proj_orthog (h : IsTwoSpectrumDecomp A P Q a b) (x y : EuclideanSpace ℝ ι) :
    inner ℝ (euclideanLin P x) (euclideanLin Q y) = 0 := by
  rw [← inner_euclideanLin_symm h.hP.isSymm x (euclideanLin Q y), h.euclideanLin_P_Q,
    inner_zero_right]

/-- Pythagorean norm decomposition `‖x‖² = ‖Px‖² + ‖Qx‖²` across the two spectral blocks. -/
theorem norm_sq_eq_add_proj_sq (h : IsTwoSpectrumDecomp A P Q a b) (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ‖euclideanLin P x‖ ^ 2 + ‖euclideanLin Q x‖ ^ 2 := by
  calc ‖x‖ ^ 2 = ‖euclideanLin P x + euclideanLin Q x‖ ^ 2 := by rw [h.proj_add_proj x]
    _ = ‖euclideanLin P x‖ ^ 2 + 2 * inner ℝ (euclideanLin P x) (euclideanLin Q x) +
          ‖euclideanLin Q x‖ ^ 2 := norm_add_sq_real _ _
    _ = ‖euclideanLin P x‖ ^ 2 + ‖euclideanLin Q x‖ ^ 2 := by rw [h.inner_proj_orthog x x]; ring

theorem eq_zero_iff_proj_eq_zero (h : IsTwoSpectrumDecomp A P Q a b) (x : EuclideanSpace ℝ ι) :
    x = 0 ↔ euclideanLin P x = 0 ∧ euclideanLin Q x = 0 :=
  ⟨fun hx ↦ by simp [hx], fun ⟨hPx, hQx⟩ ↦ by rw [← h.proj_add_proj x, hPx, hQx, add_zero]⟩

theorem max_proj_norm_le (h : IsTwoSpectrumDecomp A P Q a b) (x : EuclideanSpace ℝ ι) :
    max ‖euclideanLin P x‖ ‖euclideanLin Q x‖ ≤ ‖x‖ :=
  max_le (h.hP.norm_euclideanLin_le x) (h.hQ.norm_euclideanLin_le x)

/-- Block-norm upper bound `‖x‖ ≤ √2 * max ‖Px‖ ‖Qx‖`. -/
theorem norm_le_sqrt_two_mul_max_proj (h : IsTwoSpectrumDecomp A P Q a b)
    (x : EuclideanSpace ℝ ι) : ‖x‖ ≤ Real.sqrt 2 * max ‖euclideanLin P x‖ ‖euclideanLin Q x‖ := by
  set M := max ‖euclideanLin P x‖ ‖euclideanLin Q x‖
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  have hP_le : ‖euclideanLin P x‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  have hQ_le : ‖euclideanLin Q x‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 2 * M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), h.norm_sq_eq_add_proj_sq x]; linarith
  exact (sq_le_sq₀ (norm_nonneg x) (mul_nonneg (Real.sqrt_nonneg 2) hM)).mp hsq

/-- Spectral action `Ax = a • Px + b • Qx` on `EuclideanSpace ℝ ι`. -/
theorem euclideanLin_apply (h : IsTwoSpectrumDecomp A P Q a b) (x : EuclideanSpace ℝ ι) :
    euclideanLin A x = a • euclideanLin P x + b • euclideanLin Q x := by
  rw [h.eq_smul_add, euclideanLin_add, euclideanLin_smul, euclideanLin_smul]; rfl

theorem euclideanLin_P_A (h : IsTwoSpectrumDecomp A P Q a b) (x : EuclideanSpace ℝ ι) :
    euclideanLin P (euclideanLin A x) = a • euclideanLin P x := by
  rw [h.euclideanLin_apply, map_add, map_smul, map_smul, h.hP.euclideanLin_idem,
    h.euclideanLin_P_Q, smul_zero, add_zero]
theorem euclideanLin_A_P (h : IsTwoSpectrumDecomp A P Q a b) (x : EuclideanSpace ℝ ι) :
    euclideanLin A (euclideanLin P x) = a • euclideanLin P x := by
  rw [h.euclideanLin_apply, h.hP.euclideanLin_idem, h.euclideanLin_Q_P, smul_zero, add_zero]
theorem euclideanLin_Q_A (h : IsTwoSpectrumDecomp A P Q a b) (x : EuclideanSpace ℝ ι) :
    euclideanLin Q (euclideanLin A x) = b • euclideanLin Q x := by
  rw [h.euclideanLin_apply, map_add, map_smul, map_smul, h.euclideanLin_Q_P,
    h.hQ.euclideanLin_idem, smul_zero, zero_add]
theorem euclideanLin_A_Q (h : IsTwoSpectrumDecomp A P Q a b) (x : EuclideanSpace ℝ ι) :
    euclideanLin A (euclideanLin Q x) = b • euclideanLin Q x := by
  rw [h.euclideanLin_apply, h.euclideanLin_P_Q, h.hQ.euclideanLin_idem, smul_zero, zero_add]

/-- Quadratic-form expansion `⟨x, Ax⟩ = a ‖Px‖² + b ‖Qx‖²`. -/
theorem inner_euclideanLin_eq (h : IsTwoSpectrumDecomp A P Q a b) (x : EuclideanSpace ℝ ι) :
    inner ℝ x (euclideanLin A x) = a * ‖euclideanLin P x‖ ^ 2 + b * ‖euclideanLin Q x‖ ^ 2 := by
  rw [h.euclideanLin_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    h.hP.inner_euclideanLin_eq_norm_sq, h.hQ.inner_euclideanLin_eq_norm_sq]

/-- Sharp Rayleigh sandwich `a ‖x‖² ≤ ⟨x, Ax⟩ ≤ b ‖x‖²` for a two-spectrum Hessian. -/
theorem rayleigh_bounds (h : IsTwoSpectrumDecomp A P Q a b) (x : EuclideanSpace ℝ ι) :
    a * ‖x‖ ^ 2 ≤ inner ℝ x (euclideanLin A x) ∧ inner ℝ x (euclideanLin A x) ≤ b * ‖x‖ ^ 2 := by
  rw [h.inner_euclideanLin_eq x, h.norm_sq_eq_add_proj_sq x]
  exact ⟨by nlinarith [h.hab, sq_nonneg ‖euclideanLin P x‖, sq_nonneg ‖euclideanLin Q x‖],
    by nlinarith [h.hab, sq_nonneg ‖euclideanLin P x‖, sq_nonneg ‖euclideanLin Q x‖]⟩

theorem isSymm (h : IsTwoSpectrumDecomp A P Q a b) : A.IsSymm :=
  h.eq_smul_add ▸ (h.hP.isSymm.smul a).add (h.hQ.isSymm.smul b)

/-- Strict positive definiteness `A.PosDef` of a two-spectrum Hessian. -/
theorem posDef (h : IsTwoSpectrumDecomp A P Q a b) : A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, h.isSymm.eq],
    fun v hv ↦ ?_⟩
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hx : x ≠ 0 := fun hx0 ↦ hv (congrArg WithLp.ofLp hx0)
  have hpos : 0 < a * ‖x‖ ^ 2 := mul_pos h.ha_pos (sq_pos_of_pos (norm_pos_iff.mpr hx))
  have hray := (h.rayleigh_bounds x).1
  rw [inner_euclideanLin_right] at hray
  simpa [x] using lt_of_lt_of_le hpos hray

/-- Explicit spectral inverse formula `A⁻¹ = a⁻¹ • P + b⁻¹ • Q`. -/
theorem inv_eq (h : IsTwoSpectrumDecomp A P Q a b) : A⁻¹ = a⁻¹ • P + b⁻¹ • Q := by
  have hmul : A * (a⁻¹ • P + b⁻¹ • Q) = 1 := by
    rw [h.eq_smul_add, add_mul, mul_add, mul_add]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, h.hP.mul_self, h.mul_eq_zero,
      h.mul_QP_eq_zero, h.hQ.mul_self, smul_zero, add_zero, zero_add,
      inv_mul_cancel₀ h.ha_pos.ne', inv_mul_cancel₀ h.hb_pos.ne', one_smul]
    exact h.add_eq_one
  calc A⁻¹ = A⁻¹ * (A * (a⁻¹ • P + b⁻¹ • Q)) := by rw [hmul, Matrix.mul_one]
    _ = (A⁻¹ * A) * (a⁻¹ • P + b⁻¹ • Q) := (Matrix.mul_assoc _ _ _).symm
    _ = a⁻¹ • P + b⁻¹ • Q := by
          rw [Matrix.nonsing_inv_mul A (isUnit_det_of_posDef h.posDef), Matrix.one_mul]

theorem euclideanLin_inv_apply (h : IsTwoSpectrumDecomp A P Q a b) (x : EuclideanSpace ℝ ι) :
    euclideanLin A⁻¹ x = a⁻¹ • euclideanLin P x + b⁻¹ • euclideanLin Q x := by
  rw [h.inv_eq, euclideanLin_add, euclideanLin_smul, euclideanLin_smul]; rfl
theorem proj_P_csdError (h : IsTwoSpectrumDecomp A P Q a b) (c : EuclideanSpace ℝ ι)
    (m : ℕ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    euclideanLin P (csdError A c m x₀ k) = a⁻¹ • euclideanLin P (csdGrad A c m x₀ k) := by
  rw [csdError_eq_euclideanLin_inv_csdGrad h.posDef, h.euclideanLin_inv_apply, map_add, map_smul,
    map_smul, h.hP.euclideanLin_idem, h.euclideanLin_P_Q, smul_zero, add_zero]
theorem proj_Q_csdError (h : IsTwoSpectrumDecomp A P Q a b) (c : EuclideanSpace ℝ ι)
    (m : ℕ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    euclideanLin Q (csdError A c m x₀ k) = b⁻¹ • euclideanLin Q (csdGrad A c m x₀ k) := by
  rw [csdError_eq_euclideanLin_inv_csdGrad h.posDef, h.euclideanLin_inv_apply, map_add, map_smul,
    map_smul, h.euclideanLin_Q_P, h.hQ.euclideanLin_idem, smul_zero, zero_add]

/-- Squared CSD error norm `‖e_k‖² = (a⁻¹)² ‖P g_k‖² + (b⁻¹)² ‖Q g_k‖²`. -/
theorem norm_csdError_sq_eq (h : IsTwoSpectrumDecomp A P Q a b) (c : EuclideanSpace ℝ ι)
    (m : ℕ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    ‖csdError A c m x₀ k‖ ^ 2 =
      a⁻¹ ^ 2 * ‖euclideanLin P (csdGrad A c m x₀ k)‖ ^ 2 +
        b⁻¹ ^ 2 * ‖euclideanLin Q (csdGrad A c m x₀ k)‖ ^ 2 := by
  rw [h.norm_sq_eq_add_proj_sq (csdError A c m x₀ k), h.proj_P_csdError, h.proj_Q_csdError,
    norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.ha_pos.le),
    Real.norm_of_nonneg (inv_nonneg.mpr h.hb_pos.le), mul_pow, mul_pow]

/-- Operator norm sandwich `a ‖x‖ ≤ ‖Ax‖ ≤ b ‖x‖` for a two-spectrum Hessian. -/
theorem norm_euclideanLin_bounds (h : IsTwoSpectrumDecomp A P Q a b) (x : EuclideanSpace ℝ ι) :
    a * ‖x‖ ≤ ‖euclideanLin A x‖ ∧ ‖euclideanLin A x‖ ≤ b * ‖x‖ := by
  have hAx_sq : ‖euclideanLin A x‖ ^ 2 =
      a ^ 2 * ‖euclideanLin P x‖ ^ 2 + b ^ 2 * ‖euclideanLin Q x‖ ^ 2 := by
    rw [h.norm_sq_eq_add_proj_sq (euclideanLin A x), h.euclideanLin_P_A, h.euclideanLin_Q_A,
      norm_smul, norm_smul, Real.norm_of_nonneg h.ha_pos.le, Real.norm_of_nonneg h.hb_pos.le,
      mul_pow, mul_pow]
  have hab_sq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ h.ha_pos.le h.hab.le 2
  have hlow_sq : (a * ‖x‖) ^ 2 ≤ ‖euclideanLin A x‖ ^ 2 := by
    rw [mul_pow, h.norm_sq_eq_add_proj_sq x, hAx_sq]; nlinarith [sq_nonneg ‖euclideanLin Q x‖]
  have hhigh_sq : ‖euclideanLin A x‖ ^ 2 ≤ (b * ‖x‖) ^ 2 := by
    rw [mul_pow, h.norm_sq_eq_add_proj_sq x, hAx_sq]; nlinarith [sq_nonneg ‖euclideanLin P x‖]
  exact ⟨(sq_le_sq₀ (mul_nonneg h.ha_pos.le (norm_nonneg x)) (norm_nonneg _)).mp hlow_sq,
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h.hb_pos.le (norm_nonneg x))).mp hhigh_sq⟩

/-- Norm comparability `a ‖e_k‖ ≤ ‖g_k‖ ≤ b ‖e_k‖` between CSD error and gradient iterates. -/
theorem norm_csdGrad_bounds (h : IsTwoSpectrumDecomp A P Q a b) (c : EuclideanSpace ℝ ι)
    (m : ℕ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    a * ‖csdError A c m x₀ k‖ ≤ ‖csdGrad A c m x₀ k‖ ∧
      ‖csdGrad A c m x₀ k‖ ≤ b * ‖csdError A c m x₀ k‖ := by
  rw [csdGrad_eq_euclideanLin_csdError h.posDef]; exact h.norm_euclideanLin_bounds _

theorem eq_lagrangeProjLow (h : IsTwoSpectrumDecomp A P Q a b) : P = lagrangeProjLow A a b := by
  rw [lagrangeProjLow_def, ← h.add_eq_one, h.eq_smul_add, smul_add]
  have hsub : b • P + b • Q - (a • P + b • Q) = (b - a) • P := by rw [sub_smul]; abel
  rw [hsub, inv_smul_smul₀ h.hba_pos.ne']
theorem eq_lagrangeProjHigh (h : IsTwoSpectrumDecomp A P Q a b) : Q = lagrangeProjHigh A a b := by
  rw [lagrangeProjHigh_def, ← h.add_eq_one, h.eq_smul_add, smul_add]
  have hsub : a • P + b • Q - (a • P + a • Q) = (b - a) • Q := by rw [sub_smul]; abel
  rw [hsub, inv_smul_smul₀ h.hba_pos.ne']

/-- Identification of `LinearMap.range (euclideanLin P)` with the `a`-eigenspace of `A`. -/
theorem range_euclideanLin_P (h : IsTwoSpectrumDecomp A P Q a b) :
    LinearMap.range (euclideanLin P) = Module.End.eigenspace (euclideanLin A) a := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩; exact Module.End.mem_eigenspace_iff.mpr (h.euclideanLin_A_P x)
  · intro x hx
    have hQAx : euclideanLin Q (euclideanLin A x) = a • euclideanLin Q x := by
      rw [Module.End.mem_eigenspace_iff.mp hx, map_smul]
    rw [h.euclideanLin_Q_A] at hQAx
    have hsub : (b - a) • euclideanLin Q x = 0 := by rw [sub_smul, hQAx, sub_self]
    have hQx : euclideanLin Q x = 0 := (smul_eq_zero.mp hsub).resolve_left h.hba_pos.ne'
    refine ⟨x, ?_⟩
    conv_rhs => rw [← h.proj_add_proj x, hQx, add_zero]

/-- Identification of `LinearMap.range (euclideanLin Q)` with the `b`-eigenspace of `A`. -/
theorem range_euclideanLin_Q (h : IsTwoSpectrumDecomp A P Q a b) :
    LinearMap.range (euclideanLin Q) = Module.End.eigenspace (euclideanLin A) b := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩; exact Module.End.mem_eigenspace_iff.mpr (h.euclideanLin_A_Q x)
  · intro x hx
    have hPAx : euclideanLin P (euclideanLin A x) = b • euclideanLin P x := by
      rw [Module.End.mem_eigenspace_iff.mp hx, map_smul]
    rw [h.euclideanLin_P_A] at hPAx
    have hsub : (b - a) • euclideanLin P x = 0 := by rw [sub_smul, ← hPAx, sub_self]
    have hPx : euclideanLin P x = 0 := (smul_eq_zero.mp hsub).resolve_left h.hba_pos.ne'
    refine ⟨x, ?_⟩
    conv_rhs => rw [← h.proj_add_proj x, hPx, zero_add]

/-- The set of eigenvalues of `euclideanLin A` under `IsTwoSpectrumDecomp A P Q a b` is `{a, b}`. -/
theorem eigenvalues_eq_pair (h : IsTwoSpectrumDecomp A P Q a b) :
    {μ : ℝ | Module.End.HasEigenvalue (euclideanLin A) μ} = {a, b} := by
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hAv : euclideanLin A v = μ • v := hv.apply_eq_smul
    by_contra! hne
    obtain ⟨hne_a, hne_b⟩ := hne
    have hPv : euclideanLin P v = 0 := by
      have h1 : euclideanLin P (euclideanLin A v) = μ • euclideanLin P v := by rw [hAv, map_smul]
      rw [h.euclideanLin_P_A] at h1
      exact (smul_eq_zero.mp (by rw [sub_smul, ← h1, sub_self] : (μ - a) • euclideanLin P v = 0)
        |>.resolve_left (sub_ne_zero.mpr hne_a))
    have hQv : euclideanLin Q v = 0 := by
      have h1 : euclideanLin Q (euclideanLin A v) = μ • euclideanLin Q v := by rw [hAv, map_smul]
      rw [h.euclideanLin_Q_A] at h1
      exact (smul_eq_zero.mp (by rw [sub_smul, ← h1, sub_self] : (μ - b) • euclideanLin Q v = 0)
        |>.resolve_left (sub_ne_zero.mpr hne_b))
    exact hv.2 ((h.eq_zero_iff_proj_eq_zero v).mpr ⟨hPv, hQv⟩)
  · rcases hμ with rfl | rfl
    · obtain ⟨x, hx⟩ :=
        (matrix_rank_ne_zero_iff_exists_euclideanLin_ne_zero (P := P)).mp h.rank_P_ne_zero
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (h.euclideanLin_A_P x), hx⟩
    · obtain ⟨x, hx⟩ :=
        (matrix_rank_ne_zero_iff_exists_euclideanLin_ne_zero (P := Q)).mp h.rank_Q_ne_zero
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (h.euclideanLin_A_Q x), hx⟩

end IsTwoSpectrumDecomp

/-- Spectral theorem converse: every real symmetric matrix `A` whose set of eigenvalues on
`EuclideanSpace ℝ ι` is `{a, b}` with `0 < a < b` admits the canonical two-spectrum decomposition
`IsTwoSpectrumDecomp A (lagrangeProjLow A a b) (lagrangeProjHigh A a b) a b`. -/
theorem isTwoSpectrumDecomp_of_two_eigenvalues {A : Matrix ι ι ℝ} {a b : ℝ}
    (hSymm : A.IsSymm) (ha : 0 < a) (hab : a < b)
    (hSpec : {μ : ℝ | Module.End.HasEigenvalue (euclideanLin A) μ} = {a, b}) :
    IsTwoSpectrumDecomp A (lagrangeProjLow A a b) (lagrangeProjHigh A a b) a b := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hP_symm : (lagrangeProjLow A a b).IsSymm :=
    ((Matrix.isSymm_one.smul b).sub hSymm).smul (b - a)⁻¹
  have hQ_compl : lagrangeProjHigh A a b = 1 - lagrangeProjLow A a b := by
    refine eq_sub_of_add_eq' ?_
    rw [lagrangeProjLow_def, lagrangeProjHigh_def, ← smul_add]
    have hlin : b • (1 : Matrix ι ι ℝ) - A + (A - a • 1) = (b - a) • 1 := by rw [sub_smul]; abel
    rw [hlin, inv_smul_smul₀ hba]
  have hA_decomp : A = a • lagrangeProjLow A a b + b • lagrangeProjHigh A a b := by
    rw [lagrangeProjLow_def, lagrangeProjHigh_def, smul_comm a, smul_comm b, ← smul_add]
    have hlin : a • (b • (1 : Matrix ι ι ℝ) - A) + b • (A - a • 1) = (b - a) • A := by
      rw [smul_sub, smul_sub, smul_smul, smul_smul, mul_comm a b, sub_smul]; abel
    rw [hlin, inv_smul_smul₀ hba]
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hSymm.eq]
  have hP_lin : ∀ x : EuclideanSpace ℝ ι,
      euclideanLin (lagrangeProjLow A a b) x = (b - a)⁻¹ • (b • x - euclideanLin A x) := fun x ↦ by
    rw [lagrangeProjLow_def, euclideanLin_smul, euclideanLin_sub, euclideanLin_smul,
      euclideanLin_one]; rfl
  have hQ_lin : ∀ x : EuclideanSpace ℝ ι,
      euclideanLin (lagrangeProjHigh A a b) x =
        (b - a)⁻¹ • (euclideanLin A x - a • x) := fun x ↦ by
    rw [lagrangeProjHigh_def, euclideanLin_smul, euclideanLin_sub, euclideanLin_smul,
      euclideanLin_one]; rfl
  have hP_idem_basis : ∀ j : ι,
      euclideanLin (lagrangeProjLow A a b)
          (euclideanLin (lagrangeProjLow A a b) (hH.eigenvectorBasis j)) =
        euclideanLin (lagrangeProjLow A a b) (hH.eigenvectorBasis j) := fun j ↦ by
    set vj : EuclideanSpace ℝ ι := hH.eigenvectorBasis j
    have hvj_ne : vj ≠ 0 := hH.eigenvectorBasis.orthonormal.ne_zero j
    have hAvj : euclideanLin A vj = hH.eigenvalues j • vj :=
      WithLp.ofLp_injective 2 (by simpa [vj] using hH.mulVec_eigenvectorBasis j)
    have hmem : hH.eigenvalues j ∈ {μ : ℝ | Module.End.HasEigenvalue (euclideanLin A) μ} :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hAvj, hvj_ne⟩
    rw [hSpec] at hmem
    rcases hmem with heq_a | heq_b
    · have hPvj : euclideanLin (lagrangeProjLow A a b) vj = vj := by
        rw [hP_lin vj, hAvj, heq_a, ← sub_smul, inv_smul_smul₀ hba]
      rw [hPvj]; exact hPvj
    · have hPvj : euclideanLin (lagrangeProjLow A a b) vj = 0 := by
        rw [hP_lin vj, hAvj, Set.mem_singleton_iff.mp heq_b, sub_self, smul_zero]
      rw [hPvj, map_zero]
  have hP_mul : lagrangeProjLow A a b * lagrangeProjLow A a b = lagrangeProjLow A a b := by
    refine euclideanLin_injective_matrix fun x ↦ ?_
    rw [euclideanLin_mul_apply, ← hH.eigenvectorBasis.sum_repr x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, hP_idem_basis j]
  have ha_eig : Module.End.HasEigenvalue (euclideanLin A) a := by
    have hmem : a ∈ ({a, b} : Set ℝ) := Set.mem_insert a {b}
    rwa [← hSpec] at hmem
  have hb_eig : Module.End.HasEigenvalue (euclideanLin A) b := by
    have hmem : b ∈ ({a, b} : Set ℝ) := Set.mem_insert_of_mem a rfl
    rwa [← hSpec] at hmem
  have hP0 : lagrangeProjLow A a b ≠ 0 := by
    obtain ⟨u, hu⟩ := ha_eig.exists_hasEigenvector
    have hPu : euclideanLin (lagrangeProjLow A a b) u = u := by
      rw [hP_lin u, hu.apply_eq_smul, ← sub_smul, inv_smul_smul₀ hba]
    exact fun h0 ↦ hu.2 (by rw [← hPu, h0, euclideanLin_zero, LinearMap.zero_apply])
  have hQ0 : lagrangeProjHigh A a b ≠ 0 := by
    obtain ⟨w, hw⟩ := hb_eig.exists_hasEigenvector
    have hQw : euclideanLin (lagrangeProjHigh A a b) w = w := by
      rw [hQ_lin w, hw.apply_eq_smul, ← sub_smul, inv_smul_smul₀ hba]
    exact fun h0 ↦ hw.2 (by rw [← hQw, h0, euclideanLin_zero, LinearMap.zero_apply])
  exact IsTwoSpectrumDecomp.of_proj_compl ha hab ⟨hP_symm, hP_mul⟩ hQ_compl hP0 hQ0 hA_decomp

end TwoSpectrumDecomposition

section BlockDynamicsAndRatioRecurrence

/-! ### Block ratio, Rayleigh parameter, block update, persistence, and ratio recurrence -/

variable {ι : Type*} [Fintype ι]

/-- Ratio `r(g) = ‖P g‖ / ‖Q g‖` of the Euclidean norms of the lower and upper spectral blocks. -/
noncomputable def blockRatio (P Q : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) : ℝ :=
  ‖euclideanLin P g‖ / ‖euclideanLin Q g‖

theorem blockRatio_def (P Q : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    blockRatio P Q g = ‖euclideanLin P g‖ / ‖euclideanLin Q g‖ := rfl

/-- Two-block Rayleigh quotient `μ(g) = (a ‖P g‖² + b ‖Q g‖²) / (‖P g‖² + ‖Q g‖²)`. -/
noncomputable def blockRayleigh (P Q : Matrix ι ι ℝ) (a b : ℝ) (g : EuclideanSpace ℝ ι) : ℝ :=
  (a * ‖euclideanLin P g‖ ^ 2 + b * ‖euclideanLin Q g‖ ^ 2) /
    (‖euclideanLin P g‖ ^ 2 + ‖euclideanLin Q g‖ ^ 2)

theorem blockRayleigh_def (P Q : Matrix ι ι ℝ) (a b : ℝ) (g : EuclideanSpace ℝ ι) :
    blockRayleigh P Q a b g =
      (a * ‖euclideanLin P g‖ ^ 2 + b * ‖euclideanLin Q g‖ ^ 2) /
        (‖euclideanLin P g‖ ^ 2 + ‖euclideanLin Q g‖ ^ 2) := rfl

/-- Cycle-boundary spectral block ratio `r_ℓ = ‖P g_{mℓ}‖ / ‖Q g_{mℓ}‖` along CSD. -/
noncomputable def csdCycleRatio (P Q A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (ℓ : ℕ) : ℝ := blockRatio P Q (csdGrad A c m x₀ (m * ℓ))

theorem csdCycleRatio_def (P Q A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (ℓ : ℕ) :
    csdCycleRatio P Q A c m x₀ ℓ = blockRatio P Q (csdGrad A c m x₀ (m * ℓ)) := rfl

@[simp, grind =] theorem csdCycleRatio_zero (P Q A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) :
    csdCycleRatio P Q A c m x₀ 0 = blockRatio P Q (quadGrad A c x₀) := by simp [csdCycleRatio_def]

/-- Cycle-boundary Rayleigh parameter `μ_ℓ` along CSD. -/
noncomputable def csdCycleRayleigh (P Q : Matrix ι ι ℝ) (a b : ℝ) (A : Matrix ι ι ℝ)
    (c : EuclideanSpace ℝ ι) (m : ℕ) (x₀ : EuclideanSpace ℝ ι) (ℓ : ℕ) : ℝ :=
  blockRayleigh P Q a b (csdGrad A c m x₀ (m * ℓ))

theorem csdCycleRayleigh_def (P Q : Matrix ι ι ℝ) (a b : ℝ) (A : Matrix ι ι ℝ)
    (c : EuclideanSpace ℝ ι) (m : ℕ) (x₀ : EuclideanSpace ℝ ι) (ℓ : ℕ) :
    csdCycleRayleigh P Q a b A c m x₀ ℓ = blockRayleigh P Q a b (csdGrad A c m x₀ (m * ℓ)) := rfl

@[simp, grind =] theorem csdCycleRayleigh_zero (P Q : Matrix ι ι ℝ) (a b : ℝ) (A : Matrix ι ι ℝ)
    (c : EuclideanSpace ℝ ι) (m : ℕ) (x₀ : EuclideanSpace ℝ ι) :
    csdCycleRayleigh P Q a b A c m x₀ 0 = blockRayleigh P Q a b (quadGrad A c x₀) := by
  simp [csdCycleRayleigh_def]

theorem blockRatio_pos {P Q : Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι}
    (hu : euclideanLin P g ≠ 0) (hv : euclideanLin Q g ≠ 0) : 0 < blockRatio P Q g :=
  div_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)

/-- Strict interior Rayleigh bounds `a < blockRayleigh P Q a b g < b` for nonzero blocks. -/
theorem blockRayleigh_mem_Ioo {P Q : Matrix ι ι ℝ} {a b : ℝ} (hab : a < b)
    {g : EuclideanSpace ℝ ι} (hu : euclideanLin P g ≠ 0) (hv : euclideanLin Q g ≠ 0) :
    a < blockRayleigh P Q a b g ∧ blockRayleigh P Q a b g < b := by
  have hu2 : 0 < ‖euclideanLin P g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hv2 : 0 < ‖euclideanLin Q g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hden : 0 < ‖euclideanLin P g‖ ^ 2 + ‖euclideanLin Q g‖ ^ 2 := add_pos hu2 hv2
  rw [blockRayleigh_def, lt_div_iff₀ hden, div_lt_iff₀ hden]
  exact ⟨by nlinarith, by nlinarith⟩

theorem blockRayleigh_pos {P Q : Matrix ι ι ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {g : EuclideanSpace ℝ ι} (hu : euclideanLin P g ≠ 0) (hv : euclideanLin Q g ≠ 0) :
    0 < blockRayleigh P Q a b g := lt_trans ha (blockRayleigh_mem_Ioo hab hu hv).1

/-- Rational expression `(a r² + b) / (r² + 1)` for `blockRayleigh` whenever `Q g ≠ 0`. -/
theorem blockRayleigh_eq_of_blockRatio {P Q : Matrix ι ι ℝ} (a b : ℝ) {g : EuclideanSpace ℝ ι}
    (hv : euclideanLin Q g ≠ 0) :
    blockRayleigh P Q a b g = (a * blockRatio P Q g ^ 2 + b) / (blockRatio P Q g ^ 2 + 1) := by
  have hv_ne : ‖euclideanLin Q g‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hsum_ne : ‖euclideanLin P g‖ ^ 2 + ‖euclideanLin Q g‖ ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv_ne)).ne'
  have hr1_ne : (‖euclideanLin P g‖ / ‖euclideanLin Q g‖) ^ 2 + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one).ne'
  rw [blockRayleigh_def, blockRatio_def]; field_simp [hv_ne, hsum_ne, hr1_ne]

/-- Lower Rayleigh gap identity `μ - a = (b - a) / (r² + 1)` whenever `Q g ≠ 0`. -/
theorem blockRayleigh_sub_low {P Q : Matrix ι ι ℝ} (a b : ℝ) {g : EuclideanSpace ℝ ι}
    (hv : euclideanLin Q g ≠ 0) :
    blockRayleigh P Q a b g - a = (b - a) / (blockRatio P Q g ^ 2 + 1) := by
  have hr1_ne : blockRatio P Q g ^ 2 + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one).ne'
  rw [blockRayleigh_eq_of_blockRatio a b hv]; field_simp [hr1_ne]; ring

/-- Upper Rayleigh gap identity `b - μ = (b - a) r² / (r² + 1)` whenever `Q g ≠ 0`. -/
theorem high_sub_blockRayleigh {P Q : Matrix ι ι ℝ} (a b : ℝ) {g : EuclideanSpace ℝ ι}
    (hv : euclideanLin Q g ≠ 0) :
    b - blockRayleigh P Q a b g =
      (b - a) * blockRatio P Q g ^ 2 / (blockRatio P Q g ^ 2 + 1) := by
  have hr1_ne : blockRatio P Q g ^ 2 + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one).ne'
  rw [blockRayleigh_eq_of_blockRatio a b hv]; field_simp [hr1_ne]; ring

theorem blockRayleigh_sub_low_div {P Q : Matrix ι ι ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {g : EuclideanSpace ℝ ι} (hv : euclideanLin Q g ≠ 0) :
    (blockRayleigh P Q a b g - a) / blockRayleigh P Q a b g =
      (b - a) / (a * blockRatio P Q g ^ 2 + b) := by
  have hr1_ne : blockRatio P Q g ^ 2 + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one).ne'
  have harb_ne : a * blockRatio P Q g ^ 2 + b ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _)) (lt_trans ha hab)).ne'
  rw [blockRayleigh_sub_low a b hv, blockRayleigh_eq_of_blockRatio a b hv]
  field_simp [hr1_ne, harb_ne]

theorem high_sub_blockRayleigh_div {P Q : Matrix ι ι ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {g : EuclideanSpace ℝ ι} (hv : euclideanLin Q g ≠ 0) :
    (b - blockRayleigh P Q a b g) / blockRayleigh P Q a b g =
      (b - a) * blockRatio P Q g ^ 2 / (a * blockRatio P Q g ^ 2 + b) := by
  have hr1_ne : blockRatio P Q g ^ 2 + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one).ne'
  have harb_ne : a * blockRatio P Q g ^ 2 + b ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _)) (lt_trans ha hab)).ne'
  rw [high_sub_blockRayleigh a b hv, blockRayleigh_eq_of_blockRatio a b hv]
  field_simp [hr1_ne, harb_ne]

section WithDecidableEq

variable [DecidableEq ι] {A P Q : Matrix ι ι ℝ} {a b : ℝ}

/-- Exact steepest-descent stepsize as `1 / blockRayleigh P Q a b g` for any `g ≠ 0`. -/
theorem quadExactStepsize_eq_inv_blockRayleigh (h : IsTwoSpectrumDecomp A P Q a b)
    {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) :
    quadExactStepsize A g = 1 / blockRayleigh P Q a b g := by
  rw [quadExactStepsize_of_ne_zero A hg, real_inner_self_eq_norm_sq,
    h.norm_sq_eq_add_proj_sq g, h.inner_euclideanLin_eq g, blockRayleigh_def, one_div_div]

theorem euclideanLin_P_id_sub_smul_pow (h : IsTwoSpectrumDecomp A P Q a b) (α : ℝ) (j : ℕ)
    (g : EuclideanSpace ℝ ι) :
    euclideanLin P
        (((LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ ι) - α • euclideanLin A) ^ j) g) =
      (1 - α * a) ^ j • euclideanLin P g := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smul_apply, map_sub, map_smul, h.euclideanLin_P_A, ih, smul_smul, smul_smul,
        ← sub_smul, pow_succ']
      congr 1; ring

theorem euclideanLin_Q_id_sub_smul_pow (h : IsTwoSpectrumDecomp A P Q a b) (α : ℝ) (j : ℕ)
    (g : EuclideanSpace ℝ ι) :
    euclideanLin Q
        (((LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ ι) - α • euclideanLin A) ^ j) g) =
      (1 - α * b) ^ j • euclideanLin Q g := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smul_apply, map_sub, map_smul, h.euclideanLin_Q_A, ih, smul_smul, smul_smul,
        ← sub_smul, pow_succ']
      congr 1; ring

section TrajectoryUpdates

variable {c : EuclideanSpace ℝ ι} {m : ℕ} {x₀ : EuclideanSpace ℝ ι}

/-- Intra-cycle update of the lower spectral block `P g_{mℓ + i}` for `0 ≤ i ≤ m`. -/
theorem csdGrad_proj_P_cycle_offset (h : IsTwoSpectrumDecomp A P Q a b) (hm : 0 < m)
    {ℓ i : ℕ} (hi : i ≤ m) (hu : euclideanLin P (csdGrad A c m x₀ (m * ℓ)) ≠ 0)
    (hv : euclideanLin Q (csdGrad A c m x₀ (m * ℓ)) ≠ 0) :
    euclideanLin P (csdGrad A c m x₀ (m * ℓ + i)) =
      ((csdCycleRayleigh P Q a b A c m x₀ ℓ - a) /
        csdCycleRayleigh P Q a b A c m x₀ ℓ) ^ i •
        euclideanLin P (csdGrad A c m x₀ (m * ℓ)) := by
  have hg : csdGrad A c m x₀ (m * ℓ) ≠ 0 := fun hg0 ↦ hu (by simp [hg0])
  have hμ_ne : csdCycleRayleigh P Q a b A c m x₀ ℓ ≠ 0 :=
    (blockRayleigh_pos h.ha_pos h.hab hu hv).ne'
  rw [csdGrad_cycle_pow hm ℓ hi, euclideanLin_P_id_sub_smul_pow h,
    quadExactStepsize_eq_inv_blockRayleigh h hg, ← csdCycleRayleigh_def]
  congr 2; field_simp [hμ_ne]

/-- Intra-cycle update of the upper spectral block `Q g_{mℓ + i}` for `0 ≤ i ≤ m`. -/
theorem csdGrad_proj_Q_cycle_offset (h : IsTwoSpectrumDecomp A P Q a b) (hm : 0 < m)
    {ℓ i : ℕ} (hi : i ≤ m) (hu : euclideanLin P (csdGrad A c m x₀ (m * ℓ)) ≠ 0)
    (hv : euclideanLin Q (csdGrad A c m x₀ (m * ℓ)) ≠ 0) :
    euclideanLin Q (csdGrad A c m x₀ (m * ℓ + i)) =
      ((-1 : ℝ) ^ i * ((b - csdCycleRayleigh P Q a b A c m x₀ ℓ) /
        csdCycleRayleigh P Q a b A c m x₀ ℓ) ^ i) •
        euclideanLin Q (csdGrad A c m x₀ (m * ℓ)) := by
  have hg : csdGrad A c m x₀ (m * ℓ) ≠ 0 := fun hg0 ↦ hu (by simp [hg0])
  have hμ_ne : csdCycleRayleigh P Q a b A c m x₀ ℓ ≠ 0 :=
    (blockRayleigh_pos h.ha_pos h.hab hu hv).ne'
  rw [csdGrad_cycle_pow hm ℓ hi, euclideanLin_Q_id_sub_smul_pow h,
    quadExactStepsize_eq_inv_blockRayleigh h hg, ← csdCycleRayleigh_def, ← mul_pow]
  congr 2; field_simp [hμ_ne]; ring

/-- Full-cycle spectral block update law across cycle `ℓ`:
`P g_{m(ℓ+1)} = ((μ_ℓ - a) / μ_ℓ)^m P g_{mℓ}` and
`Q g_{m(ℓ+1)} = (-1)^m ((b - μ_ℓ) / μ_ℓ)^m Q g_{mℓ}`. -/
theorem lem_block_update (h : IsTwoSpectrumDecomp A P Q a b) {ℓ : ℕ}
    (hu : euclideanLin P (csdGrad A c m x₀ (m * ℓ)) ≠ 0)
    (hv : euclideanLin Q (csdGrad A c m x₀ (m * ℓ)) ≠ 0) :
    euclideanLin P (csdGrad A c m x₀ (m * (ℓ + 1))) =
      ((csdCycleRayleigh P Q a b A c m x₀ ℓ - a) /
        csdCycleRayleigh P Q a b A c m x₀ ℓ) ^ m •
        euclideanLin P (csdGrad A c m x₀ (m * ℓ)) ∧
      euclideanLin Q (csdGrad A c m x₀ (m * (ℓ + 1))) =
        ((-1 : ℝ) ^ m * ((b - csdCycleRayleigh P Q a b A c m x₀ ℓ) /
          csdCycleRayleigh P Q a b A c m x₀ ℓ) ^ m) •
          euclideanLin Q (csdGrad A c m x₀ (m * ℓ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.mul_succ]
    exact ⟨csdGrad_proj_P_cycle_offset h hm le_rfl hu hv,
      csdGrad_proj_Q_cycle_offset h hm le_rfl hu hv⟩

private theorem csdGrad_proj_cycle_ne_zero (h : IsTwoSpectrumDecomp A P Q a b)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0)
    (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0) (ℓ : ℕ) :
    euclideanLin P (csdGrad A c m x₀ (m * ℓ)) ≠ 0 ∧
      euclideanLin Q (csdGrad A c m x₀ (m * ℓ)) ≠ 0 := by
  induction ℓ with
  | zero => simpa using ⟨hu0, hv0⟩
  | succ ℓ ih =>
      obtain ⟨hu, hv⟩ := ih
      obtain ⟨hupdP, hupdQ⟩ := lem_block_update h hu hv
      obtain ⟨hμ_gt, hμ_lt⟩ := blockRayleigh_mem_Ioo h.hab hu hv
      have hμ_pos : 0 < csdCycleRayleigh P Q a b A c m x₀ ℓ := lt_trans h.ha_pos hμ_gt
      have hmP : (csdCycleRayleigh P Q a b A c m x₀ ℓ - a) /
          csdCycleRayleigh P Q a b A c m x₀ ℓ ≠ 0 := (div_pos (sub_pos.mpr hμ_gt) hμ_pos).ne'
      have hmQ : (b - csdCycleRayleigh P Q a b A c m x₀ ℓ) /
          csdCycleRayleigh P Q a b A c m x₀ ℓ ≠ 0 := (div_pos (sub_pos.mpr hμ_lt) hμ_pos).ne'
      exact ⟨hupdP ▸ smul_ne_zero (pow_ne_zero m hmP) hu,
        hupdQ ▸ smul_ne_zero (mul_ne_zero (pow_ne_zero m (by norm_num)) (pow_ne_zero m hmQ)) hv⟩

/-- Persistence of a nonzero lower spectral block `P g_k ≠ 0` across all iterations (`0 < m`). -/
theorem csdGrad_proj_P_ne_zero (h : IsTwoSpectrumDecomp A P Q a b) (hm : 0 < m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (k : ℕ) : euclideanLin P (csdGrad A c m x₀ k) ≠ 0 := by
  obtain ⟨hu, hv⟩ := csdGrad_proj_cycle_ne_zero h hu0 hv0 (k / m)
  obtain ⟨hμ_gt, _⟩ := blockRayleigh_mem_Ioo h.hab hu hv
  have hmP : (csdCycleRayleigh P Q a b A c m x₀ (k / m) - a) /
      csdCycleRayleigh P Q a b A c m x₀ (k / m) ≠ 0 :=
    (div_pos (sub_pos.mpr hμ_gt) (lt_trans h.ha_pos hμ_gt)).ne'
  rw [(Nat.div_add_mod k m).symm, csdGrad_proj_P_cycle_offset h hm (Nat.mod_lt k hm).le hu hv]
  exact smul_ne_zero (pow_ne_zero (k % m) hmP) hu

/-- Persistence of a nonzero upper spectral block `Q g_k ≠ 0` across all iterations (`0 < m`). -/
theorem csdGrad_proj_Q_ne_zero (h : IsTwoSpectrumDecomp A P Q a b) (hm : 0 < m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (k : ℕ) : euclideanLin Q (csdGrad A c m x₀ k) ≠ 0 := by
  obtain ⟨hu, hv⟩ := csdGrad_proj_cycle_ne_zero h hu0 hv0 (k / m)
  obtain ⟨hμ_gt, hμ_lt⟩ := blockRayleigh_mem_Ioo h.hab hu hv
  have hmQ : (b - csdCycleRayleigh P Q a b A c m x₀ (k / m)) /
      csdCycleRayleigh P Q a b A c m x₀ (k / m) ≠ 0 :=
    (div_pos (sub_pos.mpr hμ_lt) (lt_trans h.ha_pos hμ_gt)).ne'
  rw [(Nat.div_add_mod k m).symm, csdGrad_proj_Q_cycle_offset h hm (Nat.mod_lt k hm).le hu hv]
  exact smul_ne_zero (mul_ne_zero (pow_ne_zero (k % m) (by norm_num)) (pow_ne_zero (k % m) hmQ)) hv

theorem csdGrad_ne_zero_of_mixed (h : IsTwoSpectrumDecomp A P Q a b) (hm : 0 < m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (k : ℕ) : csdGrad A c m x₀ k ≠ 0 :=
  fun hgk ↦ csdGrad_proj_P_ne_zero h hm hu0 hv0 k (by simp [hgk])

theorem csdError_ne_zero_of_mixed (h : IsTwoSpectrumDecomp A P Q a b) (hm : 0 < m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (k : ℕ) : csdError A c m x₀ k ≠ 0 := by
  intro hek; apply csdGrad_ne_zero_of_mixed h hm hu0 hv0 k
  rw [csdGrad_eq_euclideanLin_csdError h.posDef, hek, map_zero]

theorem norm_csdError_pos_of_mixed (h : IsTwoSpectrumDecomp A P Q a b) (hm : 0 < m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (k : ℕ) : 0 < ‖csdError A c m x₀ k‖ :=
  norm_pos_iff.mpr (csdError_ne_zero_of_mixed h hm hu0 hv0 k)

theorem norm_csdGrad_pos_of_mixed (h : IsTwoSpectrumDecomp A P Q a b) (hm : 0 < m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (k : ℕ) : 0 < ‖csdGrad A c m x₀ k‖ :=
  norm_pos_iff.mpr (csdGrad_ne_zero_of_mixed h hm hu0 hv0 k)

theorem csdCycleRatio_pos_of_mixed (h : IsTwoSpectrumDecomp A P Q a b) (hm : 0 < m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (ℓ : ℕ) : 0 < csdCycleRatio P Q A c m x₀ ℓ :=
  blockRatio_pos (csdGrad_proj_P_ne_zero h hm hu0 hv0 (m * ℓ))
    (csdGrad_proj_Q_ne_zero h hm hu0 hv0 (m * ℓ))

/-- Exact integer-power cycle-boundary ratio recurrence `r_{ℓ+1} = r_ℓ ^ (1 - 2m)`. -/
theorem csdCycleRatio_succ (h : IsTwoSpectrumDecomp A P Q a b) (hm : 0 < m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (ℓ : ℕ) : csdCycleRatio P Q A c m x₀ (ℓ + 1) =
      (csdCycleRatio P Q A c m x₀ ℓ) ^ (1 - 2 * (m : ℤ)) := by
  have hu := csdGrad_proj_P_ne_zero h hm hu0 hv0 (m * ℓ)
  have hv := csdGrad_proj_Q_ne_zero h hm hu0 hv0 (m * ℓ)
  obtain ⟨hupdP, hupdQ⟩ := lem_block_update h hu hv
  set r := csdCycleRatio P Q A c m x₀ ℓ
  have hr_pos : 0 < r := blockRatio_pos hu hv
  set t := (b - a) / (a * r ^ 2 + b)
  have ht_pos : 0 < t :=
    div_pos h.hba_pos (add_pos_of_nonneg_of_pos (mul_nonneg h.ha_pos.le (sq_nonneg r)) h.hb_pos)
  have hmP_eq : (csdCycleRayleigh P Q a b A c m x₀ ℓ - a) /
      csdCycleRayleigh P Q a b A c m x₀ ℓ = t := blockRayleigh_sub_low_div h.ha_pos h.hab hv
  have hmQ_eq : (b - csdCycleRayleigh P Q a b A c m x₀ ℓ) /
      csdCycleRayleigh P Q a b A c m x₀ ℓ = t * r ^ 2 := by
    rw [csdCycleRayleigh_def, high_sub_blockRayleigh_div h.ha_pos h.hab hv, ← csdCycleRatio_def]
    ring
  have hnormP : ‖euclideanLin P (csdGrad A c m x₀ (m * (ℓ + 1)))‖ =
      t ^ m * ‖euclideanLin P (csdGrad A c m x₀ (m * ℓ))‖ := by
    rw [hupdP, hmP_eq, norm_smul, Real.norm_of_nonneg (pow_nonneg ht_pos.le m)]
  have hnormQ : ‖euclideanLin Q (csdGrad A c m x₀ (m * (ℓ + 1)))‖ =
      t ^ m * r ^ (2 * m) * ‖euclideanLin Q (csdGrad A c m x₀ (m * ℓ))‖ := by
    rw [hupdQ, hmQ_eq, norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (pow_nonneg (mul_nonneg ht_pos.le (sq_nonneg r)) m), mul_pow, ← pow_mul]
  have htm_ne : t ^ m ≠ 0 := pow_ne_zero m ht_pos.ne'
  have hr2m_ne : r ^ (2 * m) ≠ 0 := pow_ne_zero (2 * m) hr_pos.ne'
  have hv_norm_ne : ‖euclideanLin Q (csdGrad A c m x₀ (m * ℓ))‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hquot : csdCycleRatio P Q A c m x₀ (ℓ + 1) = r / r ^ (2 * m) := by
    rw [csdCycleRatio_def, blockRatio_def, hnormP, hnormQ]
    change _ = (‖euclideanLin P (csdGrad A c m x₀ (m * ℓ))‖ /
      ‖euclideanLin Q (csdGrad A c m x₀ (m * ℓ))‖) / r ^ (2 * m)
    field_simp [htm_ne, hr2m_ne, hv_norm_ne]
  have hexp : (1 - 2 * (m : ℤ)) = (1 : ℤ) - ((2 * m : ℕ) : ℤ) := by push_cast; ring
  rw [hquot, hexp, zpow_sub₀ hr_pos.ne', zpow_one, zpow_natCast]

/-- Real-power (`rpow`) form `r_{ℓ+1} = r_ℓ ^ (1 - 2m)` of the cycle-boundary ratio recurrence. -/
theorem csdCycleRatio_succ_rpow (h : IsTwoSpectrumDecomp A P Q a b) (hm : 0 < m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (ℓ : ℕ) : csdCycleRatio P Q A c m x₀ (ℓ + 1) =
      (csdCycleRatio P Q A c m x₀ ℓ) ^ (1 - 2 * (m : ℝ)) := by
  have hexp : (1 - 2 * (m : ℝ)) = ((1 - 2 * (m : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_intCast, csdCycleRatio_succ h hm hu0 hv0 ℓ]

theorem log_csdCycleRatio_succ (h : IsTwoSpectrumDecomp A P Q a b) (hm : 0 < m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (ℓ : ℕ) : Real.log (csdCycleRatio P Q A c m x₀ (ℓ + 1)) =
      (1 - 2 * (m : ℝ)) * Real.log (csdCycleRatio P Q A c m x₀ ℓ) := by
  rw [csdCycleRatio_succ_rpow h hm hu0 hv0 ℓ,
    Real.log_rpow (csdCycleRatio_pos_of_mixed h hm hu0 hv0 ℓ)]

/-- Closed-form logarithmic ratio evolution `log r_ℓ = (1 - 2m)^ℓ log r_0`. -/
theorem log_csdCycleRatio_eq_pow (h : IsTwoSpectrumDecomp A P Q a b) (hm : 0 < m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (ℓ : ℕ) : Real.log (csdCycleRatio P Q A c m x₀ ℓ) =
      (1 - 2 * (m : ℝ)) ^ ℓ * Real.log (csdCycleRatio P Q A c m x₀ 0) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => rw [log_csdCycleRatio_succ h hm hu0 hv0 ℓ, ih, pow_succ']; ring

/-- Closed-form absolute logarithmic ratio expansion `|log r_ℓ| = (2m - 1)^ℓ |log r_0|`. -/
theorem abs_log_csdCycleRatio_eq_pow (h : IsTwoSpectrumDecomp A P Q a b) (hm : 0 < m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (ℓ : ℕ) : |Real.log (csdCycleRatio P Q A c m x₀ ℓ)| =
      (2 * (m : ℝ) - 1) ^ ℓ * |Real.log (csdCycleRatio P Q A c m x₀ 0)| := by
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have habs : |1 - 2 * (m : ℝ)| = 2 * (m : ℝ) - 1 := by rw [abs_of_nonpos (by linarith)]; ring
  rw [log_csdCycleRatio_eq_pow h hm hu0 hv0 ℓ, abs_mul, abs_pow, habs]

end TrajectoryUpdates

end WithDecidableEq

end BlockDynamicsAndRatioRecurrence

section BenchmarkFin4

/-! ### Non-diagonal four-dimensional multiplicity-(2, 2) benchmark carrier (`Fin 4`) -/

/-- Orthogonal projector onto `span {(1, 1, 0, 0), (0, 0, 1, 1)}` in `ℝ⁴`, with entries `1 / 2` on
`{0, 1} × {0, 1}` and `{2, 3} × {2, 3}` and `0` elsewhere. -/
noncomputable def bench4ProjLow : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦ if i.val / 2 = j.val / 2 then (1 / 2 : ℝ) else 0
theorem bench4ProjLow_def :
    bench4ProjLow =
      Matrix.of fun i j : Fin 4 ↦ if i.val / 2 = j.val / 2 then (1 / 2 : ℝ) else 0 := rfl

/-- Complementary orthogonal projector `1 - bench4ProjLow` in `ℝ⁴`. -/
noncomputable def bench4ProjHigh : Matrix (Fin 4) (Fin 4) ℝ := 1 - bench4ProjLow
theorem bench4ProjHigh_def : bench4ProjHigh = 1 - bench4ProjLow := rfl

/-- Non-diagonal four-dimensional two-spectrum Hessian `2 • bench4ProjLow + 5 • bench4ProjHigh`. -/
noncomputable def bench4Hessian : Matrix (Fin 4) (Fin 4) ℝ :=
  (2 : ℝ) • bench4ProjLow + (5 : ℝ) • bench4ProjHigh
theorem bench4Hessian_def :
    bench4Hessian = (2 : ℝ) • bench4ProjLow + (5 : ℝ) • bench4ProjHigh := rfl

/-- Benchmark linear right-hand side `(1, 0, 0, 1) ∈ EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def bench4Rhs : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(1 : ℝ), 0, 0, 1]
theorem bench4Rhs_def : bench4Rhs = WithLp.toLp 2 ![(1 : ℝ), 0, 0, 1] := rfl

theorem isOrthogonalProjMatrix_bench4ProjLow : IsOrthogonalProjMatrix bench4ProjLow := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> norm_num [bench4ProjLow_def], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [bench4ProjLow_def, Matrix.mul_apply, Fin.sum_univ_four]
theorem isOrthogonalProjMatrix_bench4ProjHigh : IsOrthogonalProjMatrix bench4ProjHigh :=
  bench4ProjHigh_def ▸ isOrthogonalProjMatrix_bench4ProjLow.one_sub

/-- Two-spectrum decomposition witness for `bench4Hessian` with eigenvalues `2 < 5` and
multiplicity-$(2, 2)$ projectors `bench4ProjLow` and `bench4ProjHigh`. -/
theorem isTwoSpectrumDecomp_bench4 :
    IsTwoSpectrumDecomp bench4Hessian bench4ProjLow bench4ProjHigh 2 5 := by
  refine IsTwoSpectrumDecomp.of_proj_compl (by norm_num) (by norm_num)
    isOrthogonalProjMatrix_bench4ProjLow bench4ProjHigh_def ?_ ?_ bench4Hessian_def
  · intro h0; have h00 : bench4ProjLow 0 0 = 0 := by rw [h0]; rfl
    norm_num [bench4ProjLow_def] at h00
  · intro h0; have h00 : bench4ProjHigh 0 0 = 0 := by rw [h0]; rfl
    norm_num [bench4ProjHigh_def, bench4ProjLow_def] at h00

/-- Off-diagonal coupling `bench4Hessian 0 1 = -3 / 2 ≠ 0`, witnessing strict non-diagonality. -/
theorem bench4Hessian_offDiag_ne_zero : bench4Hessian 0 1 ≠ 0 := by
  norm_num [bench4Hessian_def, bench4ProjHigh_def, bench4ProjLow_def]

/-- Exact multiplicity `bench4ProjLow.rank = 2` of the lower eigenspace `a = 2`. -/
theorem bench4ProjLow_rank : bench4ProjLow.rank = 2 := by
  have htr : (bench4ProjLow.rank : ℝ) = (2 : ℕ) := by
    rw [← isOrthogonalProjMatrix_bench4ProjLow.trace_eq_rank]
    norm_num [Matrix.trace, Fin.sum_univ_four, bench4ProjLow_def]
  exact Nat.cast_injective htr

/-- Exact multiplicity `bench4ProjHigh.rank = 2` of the upper eigenspace `b = 5`. -/
theorem bench4ProjHigh_rank : bench4ProjHigh.rank = 2 := by
  have htr : (bench4ProjHigh.rank : ℝ) = (2 : ℕ) := by
    rw [← isOrthogonalProjMatrix_bench4ProjHigh.trace_eq_rank]
    norm_num [Matrix.trace, Fin.sum_univ_four, bench4ProjHigh_def, bench4ProjLow_def]
  exact Nat.cast_injective htr

theorem bench4_projLow_grad_zero_ne_zero :
    euclideanLin bench4ProjLow (quadGrad bench4Hessian bench4Rhs 0) ≠ 0 := by
  intro h0
  have hcoord : (euclideanLin bench4ProjLow (quadGrad bench4Hessian bench4Rhs 0)).ofLp 0 = 0 := by
    rw [h0]; rfl
  norm_num [quadGrad_zero, euclideanLin_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    bench4ProjLow_def, bench4Rhs_def] at hcoord

theorem bench4_projHigh_grad_zero_ne_zero :
    euclideanLin bench4ProjHigh (quadGrad bench4Hessian bench4Rhs 0) ≠ 0 := by
  intro h0
  have hcoord : (euclideanLin bench4ProjHigh (quadGrad bench4Hessian bench4Rhs 0)).ofLp 0 = 0 := by
    rw [h0]; rfl
  norm_num [quadGrad_zero, euclideanLin_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    bench4ProjHigh_def, bench4ProjLow_def, bench4Rhs_def] at hcoord

end BenchmarkFin4

end Papers.arxiv_2610_15335
