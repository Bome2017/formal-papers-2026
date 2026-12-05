module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Palitta, Mirjeta Pasha, "A Sketched
   Generalized Krylov Subspace Method for Large-Scale Regularization", arXiv:2606.18073 (v1),
   https://arxiv.org/abs/2606.18073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.GeneralTikhonov
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-Form Tikhonov Regularization and Generalized Krylov Subspaces

Exact-arithmetic variational and projection framework for general-form Tikhonov regularization
and the Generalized Krylov Subspace (GKS) method:

1. **General-form Tikhonov objective, stacked least-squares equivalence, gradient, and normal
   equations**: `tikhonovVal`, `gradTikhonov`, `tikhonovMinimizer`, stacked least-squares identity,
   and global optimality equivalence via `Matrix.isMinOn_genTikhonovObj_iff_normal_eq` and
   `Matrix.genTikhonovSol`.
2. **Thin QR factorizations and QR-reduced projected Tikhonov equivalence**: `IsThinQR`, unitary
   residual splitting, and equivalence between the full projected Tikhonov problem and its thin-QR
   compressed counterpart.
3. **Orthogonal complement projector, MGS reorthogonalization, rank-1 thin QR update, and cheap
   stopping criterion**: `orthoProjCompl`, idempotence `P_k^2 = P_k`, exact-arithmetic gradient
   orthogonality `V_kᵀ r_{k+1} = 0`, MGS loss ratio `reorthLossRatio`, rank-1 thin QR column-append
   update (`isThinQR_rankOneUpdate`), and `‖x_{k+1} - x_k‖ = ‖y_{k+1} - [y_k; 0]‖`.
4. **Exact-arithmetic GKS iteration**: Krylov initialization `gksInitSubspace`, inductive basis and
   iterate recurrences (`gksBasis`, `gksProjectedSol`, `gksIterate`, `gksGrad`), and column
   orthonormality along non-degenerate iterations.

## Main declarations

- `Papers.«arxiv-2606.18073».tikhonovVal`, `Papers.«arxiv-2606.18073».gradTikhonov`,
  `Papers.«arxiv-2606.18073».tikhonovMinimizer`, `Papers.«arxiv-2606.18073».tikhonovVal_eq_stacked`,
  `Papers.«arxiv-2606.18073».isMinOn_tikhonovVal_iff_grad_eq_zero`,
  `Papers.«arxiv-2606.18073».isMinOn_tikhonovVal_iff_eq_minimizer`.
- `Papers.«arxiv-2606.18073».IsThinQR`, `Papers.«arxiv-2606.18073».projected_tikhonovVal_eq_qr`,
  `Papers.«arxiv-2606.18073».isMinOn_projected_tikhonovVal_iff_qr`.
- `Papers.«arxiv-2606.18073».transpose_mul_gradTikhonov_eq_zero_of_isMinOn`,
  `Papers.«arxiv-2606.18073».orthoProjCompl`, `Papers.«arxiv-2606.18073».reorthLossRatio`,
  `Papers.«arxiv-2606.18073».appendCol`, `Papers.«arxiv-2606.18073».appendVec`,
  `Papers.«arxiv-2606.18073».borderUpperTriangular`,
  `Papers.«arxiv-2606.18073».isThinQR_rankOneUpdate`,
  `Papers.«arxiv-2606.18073».norm_appendCol_sub_eq`.
- `Papers.«arxiv-2606.18073».gksInitSubspace`, `Papers.«arxiv-2606.18073».gksBasis`,
  `Papers.«arxiv-2606.18073».gksProjectedSol`, `Papers.«arxiv-2606.18073».gksIterate`,
  `Papers.«arxiv-2606.18073».gksGrad`,
  `Papers.«arxiv-2606.18073».gksBasis_isUnitaryCols_and_grad_orth`.

## Source correspondence

- `Current_GKSpreprint.tex` (`arXiv:2606.18073v1`), Section 1
  (Eqs. (1)–(2)) and Section 2.1 (Eq. (3), Eq. (10), Algorithm 1).
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2606_18073

/-! ### 1. General-Form Tikhonov Objective, Gradient, and Normal Equations -/

section TikhonovObjective

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]

/-- General-form Tikhonov objective `‖A x - b‖₂² + lam * ‖L x‖₂²` on `EuclideanSpace ℝ n`. -/
noncomputable def tikhonovVal (A : Matrix m n ℝ) (L : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (lam : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖L.toEuclideanLin x‖ ^ 2

/-- Definitional expansion of `tikhonovVal`. -/
theorem tikhonovVal_def (A : Matrix m n ℝ) (L : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (lam : ℝ) (x : EuclideanSpace ℝ n) :
    tikhonovVal A L b lam x = ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖L.toEuclideanLin x‖ ^ 2 := rfl

/-- At `lam = 0`, `tikhonovVal` reduces to the unregularized least-squares residual norm squared. -/
@[simp, grind =]
theorem tikhonovVal_zero_param (A : Matrix m n ℝ) (L : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    tikhonovVal A L b 0 x = ‖A.toEuclideanLin x - b‖ ^ 2 := by
  simp [tikhonovVal]

/-- Evaluating `tikhonovVal` at `x = 0` yields `‖b‖₂²`. -/
@[simp, grind =]
theorem tikhonovVal_at_zero (A : Matrix m n ℝ) (L : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (lam : ℝ) :
    tikhonovVal A L b lam 0 = ‖b‖ ^ 2 := by
  simp [tikhonovVal]

/-- Nonnegativity of `tikhonovVal` whenever `0 ≤ lam`. -/
theorem tikhonovVal_nonneg (A : Matrix m n ℝ) (L : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ n) :
    0 ≤ tikhonovVal A L b lam x := by
  rw [tikhonovVal_def]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hlam (sq_nonneg _))

/-- Bridge between Euclidean norm squared and `PaperLib.Matrix.vecL2NormSq`. -/
theorem norm_sq_eq_vecL2NormSq_ofLp {k : Type*} [Fintype k] (v : EuclideanSpace ℝ k) :
    ‖v‖ ^ 2 = PaperLib.Matrix.vecL2NormSq v.ofLp := by
  rw [EuclideanSpace.norm_sq_eq, PaperLib.Matrix.vecL2NormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ Real.norm_eq_abs (v.ofLp i) ▸ sq_abs (v.ofLp i)

/-- Stacked least-squares reformulation of `tikhonovVal` for `0 ≤ lam`:
`‖A x - b‖₂² + lam * ‖L x‖₂² = ‖[A; √lam L] x - [b; 0]‖₂²`. -/
theorem tikhonovVal_eq_stacked (A : Matrix m n ℝ) (L : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ n) :
    let stacked : Matrix (m ⊕ p) n ℝ :=
      Matrix.of fun ij k ↦ Sum.elim (fun i ↦ A i k) (fun j ↦ Real.sqrt lam * L j k) ij
    tikhonovVal A L b lam x =
      ‖stacked.toEuclideanLin x - WithLp.toLp 2 (Sum.elim b.ofLp 0)‖ ^ 2 := by
  intro stacked
  rw [tikhonovVal_def, norm_sq_eq_vecL2NormSq_ofLp, norm_sq_eq_vecL2NormSq_ofLp,
    norm_sq_eq_vecL2NormSq_ofLp, PaperLib.Matrix.vecL2NormSq_def, PaperLib.Matrix.vecL2NormSq_def,
    PaperLib.Matrix.vecL2NormSq_def, Fintype.sum_sum_type, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (stacked.toEuclideanLin x - WithLp.toLp 2 (Sum.elim b.ofLp 0)).ofLp (Sum.inl i) =
        (A *ᵥ x.ofLp - b.ofLp) i := by
      simp [stacked, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hi]
    exact rfl
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (stacked.toEuclideanLin x - WithLp.toLp 2 (Sum.elim b.ofLp 0)).ofLp (Sum.inr j) =
        Real.sqrt lam * (L *ᵥ x.ofLp) j := by
      simp [stacked, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hj, mul_pow, Real.sq_sqrt hlam]
    exact rfl

/-- Exact scaling bridge from `tikhonovVal` to `Matrix.genTikhonovObj` at `μ = lam⁻¹`. -/
theorem tikhonovVal_eq_two_mul_lam_mul_genTikhonovObj (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) {lam : ℝ} (hlam : lam ≠ 0) (x : EuclideanSpace ℝ n) :
    tikhonovVal A L b lam x =
      2 * lam * Matrix.genTikhonovObj A L b.ofLp 0 lam⁻¹ x.ofLp := by
  rw [tikhonovVal_def, Matrix.genTikhonovObj_def, norm_sq_eq_vecL2NormSq_ofLp,
    norm_sq_eq_vecL2NormSq_ofLp, sub_zero]
  have hA : (A.toEuclideanLin x - b).ofLp = A *ᵥ x.ofLp - b.ofLp := rfl
  have hL : (L.toEuclideanLin x).ofLp = L *ᵥ x.ofLp := rfl
  rw [hA, hL]
  field_simp [hlam]

/-- Half-gradient `Aᵀ (A x - b) + lam * Lᵀ (L x)` of the Tikhonov functional at `x`. -/
noncomputable def gradTikhonov [DecidableEq m] [DecidableEq p]
    (A : Matrix m n ℝ) (L : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (lam : ℝ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  Aᵀ.toEuclideanLin (A.toEuclideanLin x - b) + lam • Lᵀ.toEuclideanLin (L.toEuclideanLin x)

/-- Definitional expansion of `gradTikhonov`. -/
theorem gradTikhonov_def [DecidableEq m] [DecidableEq p]
    (A : Matrix m n ℝ) (L : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (lam : ℝ) (x : EuclideanSpace ℝ n) :
    gradTikhonov A L b lam x =
      Aᵀ.toEuclideanLin (A.toEuclideanLin x - b) + lam • Lᵀ.toEuclideanLin (L.toEuclideanLin x) :=
  rfl

/-- Vanishing of `gradTikhonov` is equivalent to the general-form Tikhonov normal equations
`(Aᵀ * A + lam • (Lᵀ * L)) *ᵥ x = Aᵀ *ᵥ b`. -/
theorem gradTikhonov_eq_zero_iff_normal [DecidableEq m] [DecidableEq p]
    (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (lam : ℝ) (x : EuclideanSpace ℝ n) :
    gradTikhonov A L b lam x = 0 ↔
      (Aᵀ * A + lam • (Lᵀ * L)) *ᵥ x.ofLp = Aᵀ *ᵥ b.ofLp := by
  have hcoord : (gradTikhonov A L b lam x).ofLp =
      (Aᵀ * A + lam • (Lᵀ * L)) *ᵥ x.ofLp - Aᵀ *ᵥ b.ofLp := by
    have hgrad_ofLp : (gradTikhonov A L b lam x).ofLp =
        Aᵀ *ᵥ (A *ᵥ x.ofLp - b.ofLp) + lam • (Lᵀ *ᵥ (L *ᵥ x.ofLp)) := rfl
    rw [hgrad_ofLp, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    abel
  constructor
  · intro h0
    have h0' : (gradTikhonov A L b lam x).ofLp = 0 := congrArg WithLp.ofLp h0
    rw [hcoord, sub_eq_zero] at h0'
    exact h0'
  · intro hnorm
    exact WithLp.ofLp_injective 2 (by rw [hcoord, hnorm, sub_self]; rfl)

/-- Global minimization of `tikhonovVal` on `EuclideanSpace ℝ n` is equivalent to vanishing of the
Tikhonov gradient (`0 ≤ lam`, with no kernel assumption). -/
theorem isMinOn_tikhonovVal_iff_grad_eq_zero [DecidableEq m] [DecidableEq p]
    (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) {lam : ℝ} (hlam : 0 ≤ lam) (xStar : EuclideanSpace ℝ n) :
    IsMinOn (tikhonovVal A L b lam) Set.univ xStar ↔ gradTikhonov A L b lam xStar = 0 := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp only [gradTikhonov_def, zero_smul, add_zero]
    have h0 := Matrix.isMinOn_genTikhonovObj_iff_normal_eq A (0 : Matrix p n ℝ) b.ofLp 0
      (zero_le_one : (0 : ℝ) ≤ 1) xStar.ofLp
    have hobj : ∀ y : EuclideanSpace ℝ n,
        tikhonovVal A L b 0 y =
          2 * Matrix.genTikhonovObj A (0 : Matrix p n ℝ) b.ofLp 0 1 y.ofLp := by
      intro y
      rw [tikhonovVal_zero_param, Matrix.genTikhonovObj_def, norm_sq_eq_vecL2NormSq_ofLp]
      have hA : (A.toEuclideanLin y - b).ofLp = A *ᵥ y.ofLp - b.ofLp := rfl
      rw [hA]; simp
    have hmin_iff : IsMinOn (tikhonovVal A L b 0) Set.univ xStar ↔
        IsMinOn (Matrix.genTikhonovObj A (0 : Matrix p n ℝ) b.ofLp 0 1) Set.univ xStar.ofLp := by
      simp only [isMinOn_univ_iff]
      refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
      · have hy := h (WithLp.toLp 2 y)
        rw [hobj, hobj] at hy
        linarith
      · rw [hobj, hobj]
        linarith [h y.ofLp]
    rw [hmin_iff, h0]
    simp only [Matrix.genTikhonovNormal_def, one_smul, Matrix.transpose_zero, Matrix.zero_mul,
      add_zero, Matrix.genTikhonovRHS_def, Matrix.mulVec_zero]
    constructor
    · intro hnorm
      exact WithLp.ofLp_injective 2 <| by
        change Aᵀ *ᵥ (A *ᵥ xStar.ofLp - b.ofLp) = 0
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec xStar.ofLp Aᵀ A, hnorm, sub_self]
    · intro hg
      have hg' : Aᵀ *ᵥ (A *ᵥ xStar.ofLp - b.ofLp) = 0 := congrArg WithLp.ofLp hg
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec xStar.ofLp Aᵀ A, sub_eq_zero] at hg'
      exact hg'
  · have hμ : 0 ≤ lam⁻¹ := inv_nonneg.mpr hpos.le
    have h0 := Matrix.isMinOn_genTikhonovObj_iff_normal_eq A L b.ofLp 0 hμ xStar.ofLp
    have hmin_iff : IsMinOn (tikhonovVal A L b lam) Set.univ xStar ↔
        IsMinOn (Matrix.genTikhonovObj A L b.ofLp 0 lam⁻¹) Set.univ xStar.ofLp := by
      simp only [isMinOn_univ_iff]
      refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
      · have hy := h (WithLp.toLp 2 y)
        rw [tikhonovVal_eq_two_mul_lam_mul_genTikhonovObj A L b hpos.ne',
          tikhonovVal_eq_two_mul_lam_mul_genTikhonovObj A L b hpos.ne'] at hy
        exact (mul_le_mul_iff_of_pos_left (by positivity)).mp hy
      · rw [tikhonovVal_eq_two_mul_lam_mul_genTikhonovObj A L b hpos.ne',
          tikhonovVal_eq_two_mul_lam_mul_genTikhonovObj A L b hpos.ne']
        exact mul_le_mul_of_nonneg_left (h y.ofLp) (by positivity)
    rw [hmin_iff, h0, gradTikhonov_eq_zero_iff_normal]
    simp only [Matrix.genTikhonovNormal_def, Matrix.genTikhonovRHS_def, Matrix.mulVec_zero,
      add_zero]
    constructor
    · intro hnorm
      have hscaled := congrArg (fun v : n → ℝ ↦ lam • v) hnorm
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, smul_smul,
        mul_inv_cancel₀ hpos.ne', one_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul,
        ← Matrix.smul_mulVec, ← Matrix.add_mulVec] at hscaled
      exact hscaled
    · intro hnorm
      have hscaled := congrArg (fun v : n → ℝ ↦ lam⁻¹ • v) hnorm
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, smul_smul,
        inv_mul_cancel₀ hpos.ne', one_smul, ← Matrix.smul_mulVec, ← Matrix.add_mulVec] at hscaled
      exact hscaled

/-- Closed-form global minimizer `(Aᵀ A + lam Lᵀ L)⁻¹ Aᵀ b` of `tikhonovVal` on `EuclideanSpace ℝ n`
via `Matrix.genTikhonovSol` at `μ = lam⁻¹`. -/
noncomputable def tikhonovMinimizer (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (lam : ℝ) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (Matrix.genTikhonovSol A L b.ofLp 0 lam⁻¹)

/-- Definitional expansion of `tikhonovMinimizer`. -/
theorem tikhonovMinimizer_def (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (lam : ℝ) :
    tikhonovMinimizer A L b lam = WithLp.toLp 2 (Matrix.genTikhonovSol A L b.ofLp 0 lam⁻¹) :=
  rfl

/-- Under `Matrix.HasJointTrivialKernel A L` and `0 < lam`, `x` minimizes `tikhonovVal` globally if
and only if `x = tikhonovMinimizer A L b lam`. -/
theorem isMinOn_tikhonovVal_iff_eq_minimizer {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    (hker : Matrix.HasJointTrivialKernel A L) (b : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ n) :
    IsMinOn (tikhonovVal A L b lam) Set.univ x ↔ x = tikhonovMinimizer A L b lam := by
  have hsol := Matrix.isMinOn_genTikhonovObj_iff_eq_sol hker (inv_pos.mpr hlam) b.ofLp 0 x.ofLp
  have hmin_iff : IsMinOn (tikhonovVal A L b lam) Set.univ x ↔
      IsMinOn (Matrix.genTikhonovObj A L b.ofLp 0 lam⁻¹) Set.univ x.ofLp := by
    simp only [isMinOn_univ_iff]
    refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
    · have hy := h (WithLp.toLp 2 y)
      rw [tikhonovVal_eq_two_mul_lam_mul_genTikhonovObj A L b hlam.ne',
        tikhonovVal_eq_two_mul_lam_mul_genTikhonovObj A L b hlam.ne'] at hy
      exact (mul_le_mul_iff_of_pos_left (by positivity)).mp hy
    · rw [tikhonovVal_eq_two_mul_lam_mul_genTikhonovObj A L b hlam.ne',
        tikhonovVal_eq_two_mul_lam_mul_genTikhonovObj A L b hlam.ne']
      exact mul_le_mul_of_nonneg_left (h y.ofLp) (by positivity)
  rw [hmin_iff, hsol, tikhonovMinimizer_def]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 h, fun h ↦ congrArg WithLp.ofLp h⟩

/-- The Tikhonov gradient vanishes at `tikhonovMinimizer A L b lam` when `HasJointTrivialKernel A L`
and `0 < lam`. -/
theorem gradTikhonov_tikhonovMinimizer_eq_zero [DecidableEq m] [DecidableEq p]
    {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    (hker : Matrix.HasJointTrivialKernel A L) (b : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : 0 < lam) :
    gradTikhonov A L b lam (tikhonovMinimizer A L b lam) = 0 :=
  (isMinOn_tikhonovVal_iff_grad_eq_zero A L b hlam.le _).mp
    ((isMinOn_tikhonovVal_iff_eq_minimizer hker b hlam _).mpr rfl)

/-- Global optimality inequality for `tikhonovMinimizer`. -/
theorem tikhonovVal_le_of_jointTrivialKernel {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    (hker : Matrix.HasJointTrivialKernel A L) (b : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ n) :
    tikhonovVal A L b lam (tikhonovMinimizer A L b lam) ≤ tikhonovVal A L b lam x :=
  isMinOn_univ_iff.mp ((isMinOn_tikhonovVal_iff_eq_minimizer hker b hlam _).mpr rfl) x

end TikhonovObjective

/-! ### 2. Thin QR Factorizations and QR-Compressed Projected Tikhonov Problem -/

section ThinQRAndProjected

/-- Skinny/thin QR factorization `M = Q * R` with orthonormal columns `Q.IsUnitaryCols` and
upper-triangular `R : Matrix (Fin d) (Fin d) ℝ`. -/
def IsThinQR {m : Type*} [Fintype m] {d : ℕ}
    (M : Matrix m (Fin d) ℝ) (Q : Matrix m (Fin d) ℝ) (R : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  M = Q * R ∧ Q.IsUnitaryCols ∧ R.IsUpperTriangular

/-- Definitional expansion of `IsThinQR`. -/
theorem isThinQR_def {m : Type*} [Fintype m] {d : ℕ}
    (M : Matrix m (Fin d) ℝ) (Q : Matrix m (Fin d) ℝ) (R : Matrix (Fin d) (Fin d) ℝ) :
    IsThinQR M Q R ↔ M = Q * R ∧ Q.IsUnitaryCols ∧ R.IsUpperTriangular := Iff.rfl

/-- Simplification lemma for `IsThinQR`. -/
@[simp, grind =]
theorem isThinQR_iff {m : Type*} [Fintype m] {d : ℕ}
    {M : Matrix m (Fin d) ℝ} {Q : Matrix m (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ} :
    IsThinQR M Q R ↔ M = Q * R ∧ Q.IsUnitaryCols ∧ R.IsUpperTriangular := Iff.rfl

private lemma toEuclideanLin_mul_eq {m r p : Type*} [Fintype r] [Fintype p]
    [DecidableEq r] [DecidableEq p] (A : Matrix m r ℝ) (B : Matrix r p ℝ)
    (x : EuclideanSpace ℝ p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])

private lemma dotProduct_mulVec_left {m r : Type*} [Fintype m] [Fintype r]
    (Q : Matrix m r ℝ) (z : r → ℝ) (w : m → ℝ) :
    (Q *ᵥ z) ⬝ᵥ w = z ⬝ᵥ (Qᵀ *ᵥ w) := by
  rw [Matrix.mulVec_transpose, dotProduct_comm (Q *ᵥ z) w, Matrix.dotProduct_mulVec]
  exact dotProduct_comm _ _

private lemma norm_toEuclideanLin_of_isUnitaryCols {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] {Q : Matrix m r ℝ} (hQ : Q.IsUnitaryCols) (z : EuclideanSpace ℝ r) :
    ‖Q.toEuclideanLin z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hQtQ : Qᵀ * Q = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isUnitaryCols_iff.mp hQ
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  change (Q *ᵥ z.ofLp) ⬝ᵥ (Q *ᵥ z.ofLp) = z.ofLp ⬝ᵥ z.ofLp
  rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]

/-- Pythagorean residual splitting for a matrix `Q : Matrix m r ℝ` with orthonormal columns
(`Q.IsUnitaryCols`): `‖Q z - b‖₂² = ‖z - Qᵀ b‖₂² + ‖(I - Q Qᵀ) b‖₂²`. -/
theorem norm_mul_sub_sq_eq_of_isUnitaryCols {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r] {Q : Matrix m r ℝ} (hQ : Q.IsUnitaryCols)
    (z : EuclideanSpace ℝ r) (b : EuclideanSpace ℝ m) :
    ‖Q.toEuclideanLin z - b‖ ^ 2 =
      ‖z - Qᵀ.toEuclideanLin b‖ ^ 2 + ‖(1 - Q * Qᵀ).toEuclideanLin b‖ ^ 2 := by
  have horth : ⟪Q.toEuclideanLin (z - Qᵀ.toEuclideanLin b),
      (1 - Q * Qᵀ).toEuclideanLin b⟫_ℝ = 0 := by
    have hQ0 : Qᵀ * (1 - Q * Qᵀ) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        show Qᵀ * Q = Qᴴ * Q from by rw [Matrix.conjTranspose_eq_transpose_of_trivial],
        Matrix.isUnitaryCols_iff.mp hQ, Matrix.one_mul, sub_self]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change (Q *ᵥ (z - Qᵀ.toEuclideanLin b).ofLp) ⬝ᵥ ((1 - Q * Qᵀ) *ᵥ b.ofLp) = 0
    rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, hQ0, Matrix.zero_mulVec, dotProduct_zero]
  have hsplit : Q.toEuclideanLin z - b =
      Q.toEuclideanLin (z - Qᵀ.toEuclideanLin b) - (1 - Q * Qᵀ).toEuclideanLin b := by
    rw [map_sub, ← toEuclideanLin_mul_eq]
    exact WithLp.ofLp_injective 2 <| by
      change Q *ᵥ z.ofLp - b.ofLp =
        Q *ᵥ z.ofLp - (Q * Qᵀ) *ᵥ b.ofLp - (1 - Q * Qᵀ) *ᵥ b.ofLp
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
  have hpyth := norm_sub_sq_real (Q.toEuclideanLin (z - Qᵀ.toEuclideanLin b))
    ((1 - Q * Qᵀ).toEuclideanLin b)
  rw [horth, mul_zero, sub_zero] at hpyth
  rw [hsplit, hpyth, norm_toEuclideanLin_of_isUnitaryCols hQ]

/-- **QR-compressed projected Tikhonov objective identity**: given `A * V = Q_A * R_A` and
`L * V = Q_L * R_L` with `Q_A.IsUnitaryCols` and `Q_L.IsUnitaryCols`, the projected Tikhonov
objective equals the thin-QR compressed Tikhonov objective plus `‖(I - Q_A Q_Aᵀ) b‖₂²`. -/
theorem projected_tikhonovVal_eq_qr {m n p d : Type*} [Fintype m] [Fintype n] [Fintype p]
    [Fintype d] [DecidableEq m] [DecidableEq d]
    (A : Matrix m n ℝ) (L : Matrix p n ℝ) (V : Matrix n d ℝ)
    (Q_A : Matrix m d ℝ) (R_A : Matrix d d ℝ) (Q_L : Matrix p d ℝ) (R_L : Matrix d d ℝ)
    (hAV : A * V = Q_A * R_A) (hQA : Q_A.IsUnitaryCols)
    (hLV : L * V = Q_L * R_L) (hQL : Q_L.IsUnitaryCols)
    (b : EuclideanSpace ℝ m) (lam : ℝ) (y : EuclideanSpace ℝ d) :
    tikhonovVal (A * V) (L * V) b lam y =
      tikhonovVal R_A R_L (Q_Aᵀ.toEuclideanLin b) lam y +
        ‖(1 - Q_A * Q_Aᵀ).toEuclideanLin b‖ ^ 2 := by
  rw [tikhonovVal_def, tikhonovVal_def, hAV, hLV, toEuclideanLin_mul_eq, toEuclideanLin_mul_eq,
    norm_mul_sub_sq_eq_of_isUnitaryCols hQA, norm_toEuclideanLin_of_isUnitaryCols hQL]
  ring

/-- Minimizing the full projected Tikhonov objective over `y` is equivalent to minimizing the
thin-QR compressed objective `tikhonovVal R_A R_L (Q_Aᵀ b) lam y`. -/
theorem isMinOn_projected_tikhonovVal_iff_qr {m n p d : Type*} [Fintype m] [Fintype n] [Fintype p]
    [Fintype d] [DecidableEq m] [DecidableEq d]
    (A : Matrix m n ℝ) (L : Matrix p n ℝ) (V : Matrix n d ℝ)
    (Q_A : Matrix m d ℝ) (R_A : Matrix d d ℝ) (Q_L : Matrix p d ℝ) (R_L : Matrix d d ℝ)
    (hAV : A * V = Q_A * R_A) (hQA : Q_A.IsUnitaryCols)
    (hLV : L * V = Q_L * R_L) (hQL : Q_L.IsUnitaryCols)
    (b : EuclideanSpace ℝ m) (lam : ℝ) (yStar : EuclideanSpace ℝ d) :
    IsMinOn (tikhonovVal (A * V) (L * V) b lam) Set.univ yStar ↔
      IsMinOn (tikhonovVal R_A R_L (Q_Aᵀ.toEuclideanLin b) lam) Set.univ yStar := by
  simp only [isMinOn_univ_iff]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · have hy := h y
    rw [projected_tikhonovVal_eq_qr A L V Q_A R_A Q_L R_L hAV hQA hLV hQL,
      projected_tikhonovVal_eq_qr A L V Q_A R_A Q_L R_L hAV hQA hLV hQL] at hy
    linarith
  · rw [projected_tikhonovVal_eq_qr A L V Q_A R_A Q_L R_L hAV hQA hLV hQL,
      projected_tikhonovVal_eq_qr A L V Q_A R_A Q_L R_L hAV hQA hLV hQL]
    linarith [h y]

end ThinQRAndProjected

/-! ### 3. Gradient Orthogonality, Orthogonal Projector, Rank-1 QR Update & Stopping Criterion -/

section ProjectorAndUpdates

/-- **Exact-arithmetic gradient orthogonality**: if `y` minimizes the projected Tikhonov objective
`tikhonovVal (A * V) (L * V) b lam` (`0 ≤ lam`), then `Vᵀ (gradTikhonov A L b lam (V y)) = 0`. -/
theorem transpose_mul_gradTikhonov_eq_zero_of_isMinOn {m n p d : Type*} [Fintype m] [Fintype n]
    [Fintype p] [Fintype d] [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq d]
    (A : Matrix m n ℝ) (L : Matrix p n ℝ) (V : Matrix n d ℝ) (b : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : 0 ≤ lam) {y : EuclideanSpace ℝ d}
    (hy : IsMinOn (tikhonovVal (A * V) (L * V) b lam) Set.univ y) :
    Vᵀ.toEuclideanLin (gradTikhonov A L b lam (V.toEuclideanLin y)) = 0 := by
  have hg := (isMinOn_tikhonovVal_iff_grad_eq_zero (A * V) (L * V) b hlam y).mp hy
  have hrel : Vᵀ.toEuclideanLin (gradTikhonov A L b lam (V.toEuclideanLin y)) =
      gradTikhonov (A * V) (L * V) b lam y := by
    rw [gradTikhonov_def, gradTikhonov_def, map_add, map_smul, ← toEuclideanLin_mul_eq Vᵀ Aᵀ,
      ← toEuclideanLin_mul_eq Vᵀ Lᵀ, toEuclideanLin_mul_eq A V y, toEuclideanLin_mul_eq L V y,
      Matrix.transpose_mul, Matrix.transpose_mul]
  rw [hrel, hg]

/-- Orthogonal complement projector `P = I_n - V Vᵀ` onto `range(V)⊥`. -/
def orthoProjCompl {n d : Type*} [Fintype d] [DecidableEq n] (V : Matrix n d ℝ) :
    Matrix n n ℝ :=
  1 - V * Vᵀ

/-- Definitional expansion of `orthoProjCompl`. -/
theorem orthoProjCompl_def {n d : Type*} [Fintype d] [DecidableEq n] (V : Matrix n d ℝ) :
    orthoProjCompl V = 1 - V * Vᵀ := rfl

/-- Symmetry `(I - V Vᵀ)ᵀ = I - V Vᵀ` of `orthoProjCompl`. -/
@[simp, grind =]
theorem orthoProjCompl_transpose {n d : Type*} [Fintype d] [DecidableEq n]
    (V : Matrix n d ℝ) :
    (orthoProjCompl V)ᵀ = orthoProjCompl V := by
  rw [orthoProjCompl_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Idempotence `P² = P` of `orthoProjCompl V` when `V.IsUnitaryCols` (explaining why single and
double MGS reorthogonalization coincide in exact arithmetic). -/
theorem orthoProjCompl_mul_self_of_isUnitaryCols {n d : Type*} [Fintype n] [Fintype d]
    [DecidableEq n] [DecidableEq d] {V : Matrix n d ℝ} (hV : V.IsUnitaryCols) :
    orthoProjCompl V * orthoProjCompl V = orthoProjCompl V := by
  have hVtV : Vᵀ * V = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isUnitaryCols_iff.mp hV
  calc orthoProjCompl V * orthoProjCompl V
      = (1 - V * Vᵀ) * (1 - V * Vᵀ) := rfl
    _ = 1 - V * Vᵀ - V * Vᵀ + V * (Vᵀ * V) * Vᵀ := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul]
        simp only [Matrix.mul_assoc]; abel
    _ = 1 - V * Vᵀ := by rw [hVtV, Matrix.mul_one]; abel

/-- Annihilation `Vᵀ P = 0` when `V.IsUnitaryCols`. -/
theorem transpose_mul_orthoProjCompl_of_isUnitaryCols {n d : Type*} [Fintype n] [Fintype d]
    [DecidableEq n] [DecidableEq d] {V : Matrix n d ℝ} (hV : V.IsUnitaryCols) :
    Vᵀ * orthoProjCompl V = 0 := by
  have hVtV : Vᵀ * V = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isUnitaryCols_iff.mp hV
  rw [orthoProjCompl_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hVtV,
    Matrix.one_mul, sub_self]

/-- Single-pass reorthogonalization annihilates components in `range(V)` when `V.IsUnitaryCols`. -/
theorem transpose_mul_orthoProjCompl_toEuclideanLin_eq_zero {n d : Type*} [Fintype n] [Fintype d]
    [DecidableEq n] [DecidableEq d] {V : Matrix n d ℝ} (hV : V.IsUnitaryCols)
    (r : EuclideanSpace ℝ n) :
    Vᵀ.toEuclideanLin ((orthoProjCompl V).toEuclideanLin r) = 0 := by
  rw [← toEuclideanLin_mul_eq, transpose_mul_orthoProjCompl_of_isUnitaryCols hV, map_zero,
    LinearMap.zero_apply]

/-- If `Vᵀ r = 0`, then `(I - V Vᵀ) r = r`. -/
theorem orthoProjCompl_toEuclideanLin_eq_self_of_transpose_eq_zero {n d : Type*} [Fintype n]
    [Fintype d] [DecidableEq n] (V : Matrix n d ℝ) {r : EuclideanSpace ℝ n}
    (hr : Vᵀ.toEuclideanLin r = 0) :
    (orthoProjCompl V).toEuclideanLin r = r := by
  refine WithLp.ofLp_injective 2 ?_
  change (1 - V * Vᵀ) *ᵥ r.ofLp = r.ofLp
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  have hr' : Vᵀ *ᵥ r.ofLp = 0 := congrArg WithLp.ofLp hr
  rw [hr', Matrix.mulVec_zero, sub_zero]

/-- Reorthogonalization loss ratio `‖Vᵀ (P r)‖₂ / ‖P r‖₂` (`0` in exact arithmetic when
`V.IsUnitaryCols`). -/
noncomputable def reorthLossRatio {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n]
    (V : Matrix n d ℝ) (r : EuclideanSpace ℝ n) : ℝ :=
  ‖Vᵀ.toEuclideanLin ((orthoProjCompl V).toEuclideanLin r)‖ /
    ‖(orthoProjCompl V).toEuclideanLin r‖

/-- Definitional expansion of `reorthLossRatio`. -/
theorem reorthLossRatio_def {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n]
    (V : Matrix n d ℝ) (r : EuclideanSpace ℝ n) :
    reorthLossRatio V r =
      ‖Vᵀ.toEuclideanLin ((orthoProjCompl V).toEuclideanLin r)‖ /
        ‖(orthoProjCompl V).toEuclideanLin r‖ := rfl

/-- In exact arithmetic, `reorthLossRatio V r = 0` whenever `V.IsUnitaryCols`. -/
theorem reorthLossRatio_eq_zero_of_isUnitaryCols {n d : Type*} [Fintype n] [Fintype d]
    [DecidableEq n] [DecidableEq d] {V : Matrix n d ℝ} (hV : V.IsUnitaryCols)
    (r : EuclideanSpace ℝ n) :
    reorthLossRatio V r = 0 := by
  rw [reorthLossRatio_def, transpose_mul_orthoProjCompl_toEuclideanLin_eq_zero hV, norm_zero,
    zero_div]

/-- Append one column `v : EuclideanSpace ℝ m` to `M : Matrix m (Fin d) ℝ` to form
`[M, v] : Matrix m (Fin (d + 1)) ℝ`. -/
def appendCol {m : Type*} {d : ℕ} (M : Matrix m (Fin d) ℝ) (v : EuclideanSpace ℝ m) :
    Matrix m (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (v.ofLp i) (fun k ↦ M i k) j

/-- Definitional expansion of `appendCol`. -/
theorem appendCol_def {m : Type*} {d : ℕ} (M : Matrix m (Fin d) ℝ) (v : EuclideanSpace ℝ m) :
    appendCol M v = Matrix.of fun i j ↦ Fin.lastCases (v.ofLp i) (fun k ↦ M i k) j := rfl

@[simp, grind =]
theorem appendCol_castSucc {m : Type*} {d : ℕ} (M : Matrix m (Fin d) ℝ) (v : EuclideanSpace ℝ m)
    (i : m) (k : Fin d) :
    appendCol M v i k.castSucc = M i k := by
  simp [appendCol]

@[simp, grind =]
theorem appendCol_last {m : Type*} {d : ℕ} (M : Matrix m (Fin d) ℝ) (v : EuclideanSpace ℝ m)
    (i : m) :
    appendCol M v i (Fin.last d) = v.ofLp i := by
  simp [appendCol]

/-- Left multiplication distributes over column append: `A * [M, v] = [A * M, A v]`. -/
theorem mul_appendCol {m n : Type*} [Fintype n] [DecidableEq n] {d : ℕ} (A : Matrix m n ℝ)
    (M : Matrix n (Fin d) ℝ) (v : EuclideanSpace ℝ n) :
    A * appendCol M v = appendCol (A * M) (A.toEuclideanLin v) := by
  ext i j
  refine Fin.lastCases ?_ ?_ j
  · simp [Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  · intro k
    simp [Matrix.mul_apply]

/-- Append a scalar entry `α` to `y : EuclideanSpace ℝ (Fin d)` to form `[y; α]`. -/
noncomputable def appendVec {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.lastCases α (fun k ↦ y.ofLp k))

@[simp, grind =]
theorem appendVec_castSucc {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) (k : Fin d) :
    (appendVec y α).ofLp k.castSucc = y.ofLp k := by
  simp [appendVec]

@[simp, grind =]
theorem appendVec_last {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    (appendVec y α).ofLp (Fin.last d) = α := by
  simp [appendVec]

/-- Action of `[M, v]` on `[y; α]` equals `M y + α • v`. -/
theorem appendCol_toEuclideanLin_appendVec {m : Type*} {d : ℕ}
    (M : Matrix m (Fin d) ℝ) (v : EuclideanSpace ℝ m)
    (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    (appendCol M v).toEuclideanLin (appendVec y α) = M.toEuclideanLin y + α • v := by
  ext i
  change ∑ j : Fin (d + 1), appendCol M v i j * (appendVec y α).ofLp j =
    (∑ k : Fin d, M i k * y.ofLp k) + α * v.ofLp i
  rw [Fin.sum_univ_castSucc]
  simp [mul_comm]

/-- Appending a unit vector `v` orthogonal to `range(V)` preserves `IsUnitaryCols`. -/
theorem isUnitaryCols_appendCol {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ}
    {V : Matrix n (Fin d) ℝ}
    (hV : V.IsUnitaryCols) {v : EuclideanSpace ℝ n} (horth : Vᵀ.toEuclideanLin v = 0)
    (hnorm : ‖v‖ = 1) :
    (appendCol V v).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff]
  ext a c
  have hVtV : ∀ i j : Fin d, (Vᵀ * V) i j = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    intro i j
    have h := congrFun (congrFun (Matrix.isUnitaryCols_iff.mp hV) i) j
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have horth_coord : ∀ k : Fin d, ∑ i : n, V i k * v.ofLp i = 0 := fun k ↦ by
    have hk := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp k) horth
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hk
  have hv_sq : ∑ i : n, v.ofLp i * v.ofLp i = 1 := by
    have hn2 : ‖v‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hn2
    simpa [Real.norm_eq_abs, sq] using hn2
  refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ c
  · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hv_sq
  · intro jk
    rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (by simp; omega))]
    simp [Matrix.mul_apply, mul_comm, horth_coord jk]
  · intro ik
    rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (by simp; omega))]
    simp [Matrix.mul_apply, horth_coord ik]
  · intro ik jk
    have h0 := hVtV jk ik
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h0

/-- **Cheap GKS stopping criterion identity**: when `V_{k+1} = [V_k, v]` has orthonormal columns,
`‖V_{k+1} y_{k+1} - V_k y_k‖₂ = ‖y_{k+1} - [y_k; 0]‖₂`. -/
theorem norm_appendCol_sub_eq {n : Type*} [Fintype n] {d : ℕ} (V : Matrix n (Fin d) ℝ)
    (v : EuclideanSpace ℝ n) (hV : (appendCol V v).IsUnitaryCols)
    (y_next : EuclideanSpace ℝ (Fin (d + 1))) (y_prev : EuclideanSpace ℝ (Fin d)) :
    ‖(appendCol V v).toEuclideanLin y_next - V.toEuclideanLin y_prev‖ =
      ‖y_next - appendVec y_prev 0‖ := by
  have h0 : V.toEuclideanLin y_prev = (appendCol V v).toEuclideanLin (appendVec y_prev 0) := by
    rw [appendCol_toEuclideanLin_appendVec, zero_smul, add_zero]
  rw [h0, ← map_sub]
  exact norm_toEuclideanLin_of_isUnitaryCols hV (y_next - appendVec y_prev 0)

/-- Border an upper-triangular `d × d` matrix `R` by a column `p` and diagonal scalar `ρ` to form
`[[R, p], [0ᵀ, ρ]] : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ`. -/
def borderUpperTriangular {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases ρ (fun _ ↦ 0) j)
      (fun ik ↦ Fin.lastCases (p.ofLp ik) (fun jk ↦ R ik jk) j) i

@[simp, grind =]
theorem borderUpperTriangular_last_last {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    borderUpperTriangular R p ρ (Fin.last d) (Fin.last d) = ρ := by
  simp [borderUpperTriangular]

@[simp, grind =]
theorem borderUpperTriangular_last_castSucc {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (jk : Fin d) :
    borderUpperTriangular R p ρ (Fin.last d) jk.castSucc = 0 := by
  simp [borderUpperTriangular]

@[simp, grind =]
theorem borderUpperTriangular_castSucc_last {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (ik : Fin d) :
    borderUpperTriangular R p ρ ik.castSucc (Fin.last d) = p.ofLp ik := by
  simp [borderUpperTriangular]

@[simp, grind =]
theorem borderUpperTriangular_castSucc_castSucc {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (ik jk : Fin d) :
    borderUpperTriangular R p ρ ik.castSucc jk.castSucc = R ik jk := by
  simp [borderUpperTriangular]

/-- Bordering an upper-triangular matrix preserves upper triangularity. -/
theorem isUpperTriangular_borderUpperTriangular {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.IsUpperTriangular) (p : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    (borderUpperTriangular R p ρ).IsUpperTriangular := by
  intro i j hij
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · exact absurd hij (lt_irrefl _)
  · exact borderUpperTriangular_last_castSucc R p ρ _
  · rename_i ik
    have hlt : (d : ℕ) < (ik : ℕ) := hij
    omega
  · rename_i ik jk
    rw [borderUpperTriangular_castSucc_castSucc]
    exact hR (Fin.lt_def.mpr hij)

/-- Multiplication of `[Q, q]` by `borderUpperTriangular R p ρ` equals `[Q * R, Q p + ρ • q]`. -/
theorem appendCol_mul_borderUpperTriangular {m : Type*} {d : ℕ}
    (Q : Matrix m (Fin d) ℝ) (q : EuclideanSpace ℝ m)
    (R : Matrix (Fin d) (Fin d) ℝ) (p : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    appendCol Q q * borderUpperTriangular R p ρ =
      appendCol (Q * R) (Q.toEuclideanLin p + ρ • q) := by
  ext i j
  refine Fin.lastCases ?_ ?_ j
  · simp only [Matrix.mul_apply, appendCol_last, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_castSucc]
    simp [mul_comm]
  · intro jk
    simp only [Matrix.mul_apply, appendCol_castSucc]
    rw [Fin.sum_univ_castSucc]
    simp

/-- **Incremental rank-1 thin QR update**: given `IsThinQR (M * V) Q R`, setting `w = M v`,
`p = Qᵀ w`, `r_perp = w - Q p`, `ρ = ‖r_perp‖`, and `q_new = ρ⁻¹ • r_perp` (for `r_perp ≠ 0`)
yields `IsThinQR (M * [V, v]) [Q, q_new] [[R, p], [0ᵀ, ρ]]`. -/
theorem isThinQR_rankOneUpdate {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {d : ℕ}
    {M : Matrix m n ℝ} {V : Matrix n (Fin d) ℝ} {Q : Matrix m (Fin d) ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hQR : IsThinQR (M * V) Q R) (v : EuclideanSpace ℝ n)
    (hr : M.toEuclideanLin v - Q.toEuclideanLin (Qᵀ.toEuclideanLin (M.toEuclideanLin v)) ≠ 0) :
    let w := M.toEuclideanLin v
    let p := Qᵀ.toEuclideanLin w
    let r_perp := w - Q.toEuclideanLin p
    let ρ := ‖r_perp‖
    let q_new := ρ⁻¹ • r_perp
    IsThinQR (M * appendCol V v) (appendCol Q q_new) (borderUpperTriangular R p ρ) := by
  intro w p r_perp ρ q_new
  obtain ⟨hMV, hQ, hR⟩ := hQR
  have hρ : 0 < ρ := norm_pos_iff.mpr hr
  have horth_r : Qᵀ.toEuclideanLin r_perp = 0 := by
    have hQtQ : Qᵀ * Q = 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.isUnitaryCols_iff.mp hQ
    rw [show r_perp = w - Q.toEuclideanLin p from rfl, map_sub, ← toEuclideanLin_mul_eq Qᵀ Q, hQtQ,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, sub_self]
  have horth_q : Qᵀ.toEuclideanLin q_new = 0 := by
    simp [q_new, horth_r]
  have hnorm_q : ‖q_new‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ), inv_mul_cancel₀ hρ.ne']
  have hrecon : Q.toEuclideanLin p + ρ • q_new = w := by
    rw [show q_new = ρ⁻¹ • r_perp from rfl, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    simp [r_perp]
  refine ⟨?_, isUnitaryCols_appendCol hQ horth_q hnorm_q,
    isUpperTriangular_borderUpperTriangular hR p ρ⟩
  rw [mul_appendCol, hMV, appendCol_mul_borderUpperTriangular, hrecon]

/-- **Incremental right-hand side update**: `[Q, q_new]ᵀ b = [Qᵀ b; ⟪q_new, b⟫]`. -/
theorem appendCol_transpose_toEuclideanLin {m : Type*} [Fintype m] [DecidableEq m] {d : ℕ}
    (Q : Matrix m (Fin d) ℝ) (q_new b : EuclideanSpace ℝ m) :
    (appendCol Q q_new)ᵀ.toEuclideanLin b =
      appendVec (Qᵀ.toEuclideanLin b) ⟪q_new, b⟫_ℝ := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      mul_comm]
  · intro k
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

end ProjectorAndUpdates

/-! ### 4. Exact-Arithmetic GKS Iteration -/

section GKSIteration

/-- Standard GKS initial Krylov subspace `𝒦_ℓ(Aᵀ A, Aᵀ b)` via `Module.End.krylovSubspace`. -/
noncomputable def gksInitSubspace {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ℓ : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ n) :=
  Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin (Aᵀ.toEuclideanLin b) ℓ

section GKSRecurrence

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]
  (A : Matrix m n ℝ) (L : Matrix p n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)

/-- Single exact-arithmetic GKS step given current basis `V_k : Matrix n (Fin d) ℝ`:
computes `y_k = tikhonovMinimizer (A * V_k) (L * V_k) b lam`, `x_k = V_k y_k`,
`r_{k+1} = gradTikhonov A L b lam x_k`, `p_{k+1} = (I - V_k V_kᵀ) r_{k+1}`, and normalized new
column `v_{k+1} = ‖p_{k+1}‖⁻¹ • p_{k+1}`. -/
noncomputable def gksNextCol {d : ℕ} (V : Matrix n (Fin d) ℝ) : EuclideanSpace ℝ n :=
  let y := tikhonovMinimizer (A * V) (L * V) b lam
  let r := gradTikhonov A L b lam (V.toEuclideanLin y)
  let p_orth := (orthoProjCompl V).toEuclideanLin r
  (‖p_orth‖)⁻¹ • p_orth

/-- Equation lemma for `gksNextCol`. -/
theorem gksNextCol_def {d : ℕ} (V : Matrix n (Fin d) ℝ) :
    gksNextCol A L b lam V =
      (‖(orthoProjCompl V).toEuclideanLin
        (gradTikhonov A L b lam
          (V.toEuclideanLin (tikhonovMinimizer (A * V) (L * V) b lam)))‖)⁻¹ •
        (orthoProjCompl V).toEuclideanLin
          (gradTikhonov A L b lam
            (V.toEuclideanLin (tikhonovMinimizer (A * V) (L * V) b lam))) := rfl

/-- Sequence of exact-arithmetic GKS basis matrices `V_k : Matrix n (Fin (ℓ + k)) ℝ`. -/
noncomputable def gksBasis {ℓ : ℕ} (V₀ : Matrix n (Fin ℓ) ℝ) :
    (k : ℕ) → Matrix n (Fin (ℓ + k)) ℝ
  | 0 => V₀
  | k + 1 => appendCol (gksBasis V₀ k) (gksNextCol A L b lam (gksBasis V₀ k))

/-- Base step equation for `gksBasis`. -/
@[simp]
theorem gksBasis_zero {ℓ : ℕ} (V₀ : Matrix n (Fin ℓ) ℝ) :
    gksBasis A L b lam V₀ 0 = V₀ := rfl

/-- Inductive step equation for `gksBasis`. -/
@[simp]
theorem gksBasis_succ {ℓ : ℕ} (V₀ : Matrix n (Fin ℓ) ℝ) (k : ℕ) :
    gksBasis A L b lam V₀ (k + 1) =
      appendCol (gksBasis A L b lam V₀ k) (gksNextCol A L b lam (gksBasis A L b lam V₀ k)) := rfl

/-- Projected Tikhonov coefficient vector `y_k^{GKS} ∈ ℝ^{ℓ + k}` at step `k`. -/
noncomputable def gksProjectedSol {ℓ : ℕ} (V₀ : Matrix n (Fin ℓ) ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin (ℓ + k)) :=
  tikhonovMinimizer (A * gksBasis A L b lam V₀ k) (L * gksBasis A L b lam V₀ k) b lam

/-- Equation lemma for `gksProjectedSol`. -/
theorem gksProjectedSol_def {ℓ : ℕ} (V₀ : Matrix n (Fin ℓ) ℝ) (k : ℕ) :
    gksProjectedSol A L b lam V₀ k =
      tikhonovMinimizer (A * gksBasis A L b lam V₀ k) (L * gksBasis A L b lam V₀ k) b lam := rfl

/-- GKS iterate `x_k^{GKS} = V_k y_k^{GKS}` at step `k`. -/
noncomputable def gksIterate {ℓ : ℕ} (V₀ : Matrix n (Fin ℓ) ℝ) (k : ℕ) :
    EuclideanSpace ℝ n :=
  (gksBasis A L b lam V₀ k).toEuclideanLin (gksProjectedSol A L b lam V₀ k)

/-- Equation lemma for `gksIterate`. -/
theorem gksIterate_def {ℓ : ℕ} (V₀ : Matrix n (Fin ℓ) ℝ) (k : ℕ) :
    gksIterate A L b lam V₀ k =
      (gksBasis A L b lam V₀ k).toEuclideanLin (gksProjectedSol A L b lam V₀ k) := rfl

/-- GKS Tikhonov gradient `r_{k+1}^{GKS} = gradTikhonov A L b lam x_k^{GKS}` at step `k`. -/
noncomputable def gksGrad {ℓ : ℕ} (V₀ : Matrix n (Fin ℓ) ℝ) (k : ℕ) :
    EuclideanSpace ℝ n :=
  gradTikhonov A L b lam (gksIterate A L b lam V₀ k)

/-- Equation lemma for `gksGrad`. -/
theorem gksGrad_def {ℓ : ℕ} (V₀ : Matrix n (Fin ℓ) ℝ) (k : ℕ) :
    gksGrad A L b lam V₀ k =
      gradTikhonov A L b lam (gksIterate A L b lam V₀ k) := rfl

omit [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p] in
/-- Injective column-map preservation of `Matrix.HasJointTrivialKernel`: if `ker(A) ∩ ker(L) = {0}`
and `V.mulVec` is injective, then `ker(A * V) ∩ ker(L * V) = {0}`. -/
theorem hasJointTrivialKernel_mul_of_mulVec_injective {r : Type*} [Fintype r]
    {A : Matrix m n ℝ} {L : Matrix p n ℝ} (hker : Matrix.HasJointTrivialKernel A L)
    {V : Matrix n r ℝ} (hV : Function.Injective V.mulVec) :
    Matrix.HasJointTrivialKernel (A * V) (L * V) := by
  intro y hAV hLV
  rw [← Matrix.mulVec_mulVec] at hAV hLV
  have hVy0 : V *ᵥ y = 0 := hker (V *ᵥ y) hAV hLV
  exact hV (hVy0.trans (Matrix.mulVec_zero V).symm)

/-- **Exact-arithmetic GKS column orthonormality and gradient orthogonality**:
under `HasJointTrivialKernel A L`, `0 < lam`, `V₀.IsUnitaryCols`, and non-breakdown
(`∀ j < k, gksGrad A L b lam V₀ j ≠ 0`), at step `k` the basis `gksBasis A L b lam V₀ k` has
orthonormal columns and `gksGrad A L b lam V₀ k` is automatically orthogonal to `V_k`. -/
theorem gksBasis_isUnitaryCols_and_grad_orth {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    (hker : Matrix.HasJointTrivialKernel A L) (b : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : 0 < lam) {ℓ : ℕ} {V₀ : Matrix n (Fin ℓ) ℝ}
    (hV₀ : V₀.IsUnitaryCols) (k : ℕ)
    (hnb : ∀ j < k, gksGrad A L b lam V₀ j ≠ 0) :
    (gksBasis A L b lam V₀ k).IsUnitaryCols ∧
      (gksBasis A L b lam V₀ k)ᵀ.toEuclideanLin (gksGrad A L b lam V₀ k) = 0 ∧
      (orthoProjCompl (gksBasis A L b lam V₀ k)).toEuclideanLin (gksGrad A L b lam V₀ k) =
        gksGrad A L b lam V₀ k := by
  induction k with
  | zero =>
    have hker₀ : Matrix.HasJointTrivialKernel (A * V₀) (L * V₀) :=
      hasJointTrivialKernel_mul_of_mulVec_injective hker hV₀.mulVec_injective
    have ymin := (isMinOn_tikhonovVal_iff_eq_minimizer hker₀ b hlam _).mpr rfl
    have horth := transpose_mul_gradTikhonov_eq_zero_of_isMinOn A L V₀ b hlam.le ymin
    refine ⟨hV₀, horth, ?_⟩
    exact orthoProjCompl_toEuclideanLin_eq_self_of_transpose_eq_zero V₀ horth
  | succ k ih =>
    obtain ⟨hVk, horthk, hprojk⟩ := ih fun j hj ↦ hnb j (Nat.lt_succ_of_lt hj)
    have hrk : gksGrad A L b lam V₀ k ≠ 0 := hnb k (Nat.lt_succ_self k)
    have hp_eq : (orthoProjCompl (gksBasis A L b lam V₀ k)).toEuclideanLin
        (gksGrad A L b lam V₀ k) = gksGrad A L b lam V₀ k := hprojk
    have hp_ne : (orthoProjCompl (gksBasis A L b lam V₀ k)).toEuclideanLin
        (gksGrad A L b lam V₀ k) ≠ 0 := by
      rw [hp_eq]
      exact hrk
    have hnorm_next : ‖gksNextCol A L b lam (gksBasis A L b lam V₀ k)‖ = 1 := by
      dsimp only [gksNextCol, gksGrad, gksIterate, gksProjectedSol] at hp_ne ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp_ne)),
        inv_mul_cancel₀ (norm_pos_iff.mpr hp_ne).ne']
    have horth_next : (gksBasis A L b lam V₀ k)ᵀ.toEuclideanLin
        (gksNextCol A L b lam (gksBasis A L b lam V₀ k)) = 0 := by
      dsimp only [gksNextCol, gksGrad, gksIterate, gksProjectedSol] at horthk hp_eq ⊢
      rw [map_smul, hp_eq, horthk, smul_zero]
    have hVsucc : (gksBasis A L b lam V₀ (k + 1)).IsUnitaryCols :=
      isUnitaryCols_appendCol hVk horth_next hnorm_next
    have hkersucc : Matrix.HasJointTrivialKernel
        (A * gksBasis A L b lam V₀ (k + 1)) (L * gksBasis A L b lam V₀ (k + 1)) :=
      hasJointTrivialKernel_mul_of_mulVec_injective hker hVsucc.mulVec_injective
    have ymin := (isMinOn_tikhonovVal_iff_eq_minimizer hkersucc b hlam _).mpr rfl
    have horth_succ := transpose_mul_gradTikhonov_eq_zero_of_isMinOn
      A L (gksBasis A L b lam V₀ (k + 1)) b hlam.le ymin
    exact ⟨hVsucc, horth_succ,
      orthoProjCompl_toEuclideanLin_eq_self_of_transpose_eq_zero _ horth_succ⟩

end GKSRecurrence

end GKSIteration

end Papers.arxiv_2606_18073
