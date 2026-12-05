module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyun Tang, Kim-Chuan Toh, "A
   preconditioned augmented Lagrangian method for solving semidefinite programming problems",
   arXiv:2605.17089, https://arxiv.org/abs/2605.17089. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BurerMonteiro.FactorizedSDP
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Matrix.PosDef

/-!
# Core Definitions for the Preconditioned Augmented Lagrangian Method for SDP

This module defines the semidefinite programming formulations, factorized and preconditioned
augmented Lagrangian subproblems, algorithmic recurrences, convergence assumptions, and KKT
residual quantities for the preconditioned augmented Lagrangian method (PALM) of Tang and Toh
(`arXiv:2605.17089`), stated on the canonical Hilbert spaces `Matrix.SymmFrobenius`,
`ProperCone.psdCone`, `EuclideanSpace`, and `WithLp 2` products.

## Main declarations

- `Papers.arxiv_2605_17089.factorMatrix`: low-rank factorization map $R \mapsto R R^\top$ into
  `Matrix.SymmFrobenius ι`, landing in `ProperCone.psdCone ι`.
- `Papers.arxiv_2605_17089.sdpConstraintMap`: continuous linear map
  $\mathcal{A}(X)_i = \langle A_i, X \rangle$ from a family of symmetric constraint matrices.
- `Papers.arxiv_2605_17089.symmMulVec`, `Papers.arxiv_2605_17089.weightedNormSq`:
  symmetric matrix-vector action $W v$ and weighted squared Euclidean norm
  $\lVert v \rVert_W^2 = \langle v, W v \rangle$.
- `Papers.arxiv_2605_17089.SdpgPrimalSpace`, `Papers.arxiv_2605_17089.SdpgDualSpace`,
  `Papers.arxiv_2605_17089.sdpgConeSet`, `Papers.arxiv_2605_17089.sdpgExtendedObj`,
  `Papers.arxiv_2605_17089.sdpgLinearOp`, `Papers.arxiv_2605_17089.sdpgRhs`:
  product-space reformulation of the general SDP.
- `Papers.arxiv_2605_17089.palmSubproblemObj`, `Papers.arxiv_2605_17089.sdpgSlackAlmObj`,
  `Papers.arxiv_2605_17089.sdpgReducedAlmObj`, `Papers.arxiv_2605_17089.palmgSubproblemObj`:
  augmented Lagrangian subproblem objectives.
- `Papers.arxiv_2605_17089.IsPALMSequence`, `Papers.arxiv_2605_17089.IsPALMGSequence`:
  iterate recurrences for Algorithms 1 and 2.
- `Papers.arxiv_2605_17089.HasSDPGFeasible`,
  `Papers.arxiv_2605_17089.HasSummableSubproblemAccuracy`,
  `Papers.arxiv_2605_17089.kktResidual`: feasibility, inexact subproblem accuracy, and KKT
  residual for convergence analysis.
- `Papers.arxiv_2605_17089.dualSlack`, `Papers.arxiv_2605_17089.pfeas`,
  `Papers.arxiv_2605_17089.dfeas`, `Papers.arxiv_2605_17089.comp`,
  `Papers.arxiv_2605_17089.pdgap`: dual slack matrix and practical KKT/duality-gap residuals.

## Source correspondence

Compiled source `SDPF+.tex` (`arXiv:2605.17089`):
- Section 1: `sdpFeasibleSet`, `sdprFeasibleSet`, `factorMatrix`,
  `sdpConstraintMap`.
- Section 2.2: `symmMulVec`, `weightedNormSq`,
  `palmSubproblemObj`, `IsPALMSequence`.
- Section 2.3: `sdpgFeasibleSet`, `sdpgSlackAlmObj`,
  `sdpgReducedAlmObj`, `palmgSubproblemObj`, `IsPALMGSequence`.
- Section 2.4: `sdpgConeSet`,
  `sdpgExtendedObj`, `sdpgLinearOp`, `sdpgRhs`, `HasSDPGFeasible`,
  `HasSummableSubproblemAccuracy`, `kktResidual`.
- Section 3:
  `dualSlack`, `pfeas`, `dfeas`, `comp`, `pdgap`.

## Formalization Notes

In `HasSummableSubproblemAccuracy` (`\label{optALMsub}`, `SDPF+.tex:534`), the adjoint operator
$\mathcal{A}^*$ is restored in front of $W^k(\mathcal{A}(X^{k+1})-b)$ to match the gradient of
`\label{SDPGALMsub}` and step `\label{lamsatis}` of Appendix A; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_17089

open scoped InnerProductSpace Matrix Pointwise

/-! ### Low-rank factorization and symmetric constraint maps -/

section FactorMatrix

variable {ι τ : Type*} [Fintype τ]

/-- The symmetric positive semidefinite matrix $R R^\top \in \mathbb{S}^\iota$ associated with a
low-rank factor $R \in \mathbb{R}^{\iota \times \tau}$. -/
def factorMatrix (R : Matrix ι τ ℝ) : Matrix.SymmFrobenius ι :=
  Matrix.SymmFrobenius.ofIsSymm (R * Rᵀ) (by simp [Matrix.IsSymm, Matrix.transpose_mul])

/-- Definitional unfolding of `factorMatrix`. -/
theorem factorMatrix_def (R : Matrix ι τ ℝ) :
    factorMatrix R = Matrix.SymmFrobenius.ofIsSymm (R * Rᵀ)
      (by simp [Matrix.IsSymm, Matrix.transpose_mul]) := by rfl

@[simp] theorem toMatrix_factorMatrix (R : Matrix ι τ ℝ) :
    (factorMatrix R).toMatrix = R * Rᵀ := by
  rw [factorMatrix_def, Matrix.SymmFrobenius.toMatrix_ofIsSymm]

/-- Every factorized matrix $R R^\top$ belongs to the positive semidefinite cone
$\mathbb{S}^\iota_+$. -/
theorem factorMatrix_mem_psdCone [Fintype ι] (R : Matrix ι τ ℝ) :
    factorMatrix R ∈ ProperCone.psdCone ι := by
  rw [ProperCone.mem_psdCone_iff, Matrix.SymmFrobenius.posSemidef_toMatrix_iff]
  intro v
  rw [toMatrix_factorMatrix, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.ofLp_toLp, dotProduct_comm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose]
  exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _

end FactorMatrix

section SymmOne

variable {ι : Type*} [DecidableEq ι]

/-- The symmetric identity matrix $I_\iota \in \mathbb{S}^\iota$. -/
def symmOne : Matrix.SymmFrobenius ι :=
  Matrix.SymmFrobenius.ofIsSymm (1 : Matrix ι ι ℝ) Matrix.isSymm_one

/-- Definitional unfolding of `symmOne`. -/
theorem symmOne_def :
    (symmOne : Matrix.SymmFrobenius ι) =
      Matrix.SymmFrobenius.ofIsSymm (1 : Matrix ι ι ℝ) Matrix.isSymm_one := by rfl

@[simp] theorem toMatrix_symmOne :
    (symmOne : Matrix.SymmFrobenius ι).toMatrix = (1 : Matrix ι ι ℝ) := by
  rw [symmOne_def, Matrix.SymmFrobenius.toMatrix_ofIsSymm]

end SymmOne

section ConstraintMap

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The linear constraint map $\mathcal{A} : \mathbb{S}^\iota \to \mathbb{R}^\kappa$ given by
$\mathcal{A}(X)_i = \langle A_i, X \rangle_F$ for a family of symmetric matrices $A_i$. -/
noncomputable def sdpConstraintMap (A : κ → Matrix.SymmFrobenius ι) :
    Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ WithLp.toLp 2 (fun i ↦ ⟪A i, X⟫_ℝ)
      map_add' := fun X Y ↦ by ext i; simp [inner_add_right]
      map_smul' := fun r X ↦ by ext i; simp [inner_smul_right] }

/-- Definitional unfolding of `sdpConstraintMap`. -/
theorem sdpConstraintMap_def (A : κ → Matrix.SymmFrobenius ι) (X : Matrix.SymmFrobenius ι) :
    sdpConstraintMap A X = WithLp.toLp 2 (fun i ↦ ⟪A i, X⟫_ℝ) := by rfl

@[simp] theorem sdpConstraintMap_apply (A : κ → Matrix.SymmFrobenius ι)
    (X : Matrix.SymmFrobenius ι) (i : κ) :
    (sdpConstraintMap A X).ofLp i = ⟪A i, X⟫_ℝ := by rfl

/-- Bridge from `sdpConstraintMap` to `Optimization.sdpLinearMap` on underlying matrices. -/
theorem sdpConstraintMap_ofLp_eq_sdpLinearMap (A : κ → Matrix.SymmFrobenius ι)
    (X : Matrix.SymmFrobenius ι) :
    (sdpConstraintMap A X).ofLp =
      Optimization.sdpLinearMap (fun i ↦ (A i).toMatrix) X.toMatrix := by
  ext i
  rw [sdpConstraintMap_apply, Matrix.SymmFrobenius.inner_eq_trace_mul,
    Optimization.sdpLinearMap_def]

/-- Exact formula for the Hilbert-space adjoint $\mathcal{A}^*(\lambda) = \sum_i \lambda_i A_i$. -/
theorem sdpConstraintMap_adjoint_apply (A : κ → Matrix.SymmFrobenius ι)
    (lam : EuclideanSpace ℝ κ) :
    (sdpConstraintMap A).adjoint lam = ∑ i : κ, lam.ofLp i • A i := by
  apply ext_inner_right ℝ
  intro X
  rw [ContinuousLinearMap.adjoint_inner_left, sum_inner]
  simp only [real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, sdpConstraintMap_apply, mul_comm]

/-- Underlying matrix of `(sdpConstraintMap A).adjoint lam` equals `Optimization.sdpAdjoint`. -/
theorem toMatrix_sdpConstraintMap_adjoint (A : κ → Matrix.SymmFrobenius ι)
    (lam : EuclideanSpace ℝ κ) :
    ((sdpConstraintMap A).adjoint lam).toMatrix =
      Optimization.sdpAdjoint (fun i ↦ (A i).toMatrix) lam.ofLp := by
  rw [sdpConstraintMap_adjoint_apply, map_sum, Optimization.sdpAdjoint_def]
  simp

/-- Every continuous linear map $\mathcal{A} : \mathbb{S}^\iota \to \mathbb{R}^\kappa$ is
represented by the symmetric constraint matrices $A_i = \mathcal{A}^*(e_i)$. -/
theorem eq_sdpConstraintMap_adjoint_single [DecidableEq κ]
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) :
    A = sdpConstraintMap (fun i ↦ A.adjoint (EuclideanSpace.single i 1)) := by
  ext X i
  rw [sdpConstraintMap_apply, ContinuousLinearMap.adjoint_inner_left,
    EuclideanSpace.inner_single_left]
  simp

end ConstraintMap

section WeightedNorm

variable {κ : Type*} [Fintype κ]

/-- Euclidean action $v \mapsto W v$ of a symmetric matrix $W \in \mathbb{S}^\kappa$ on
`EuclideanSpace ℝ κ`. -/
def symmMulVec (W : Matrix.SymmFrobenius κ) (v : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (W.toMatrix *ᵥ v.ofLp)

/-- Definitional unfolding of `symmMulVec`. -/
theorem symmMulVec_def (W : Matrix.SymmFrobenius κ) (v : EuclideanSpace ℝ κ) :
    symmMulVec W v = WithLp.toLp 2 (W.toMatrix *ᵥ v.ofLp) := by rfl

@[simp] theorem symmMulVec_ofLp (W : Matrix.SymmFrobenius κ) (v : EuclideanSpace ℝ κ) :
    (symmMulVec W v).ofLp = W.toMatrix *ᵥ v.ofLp := by rfl

/-- `symmMulVec W` agrees with `Matrix.toEuclideanLin W.toMatrix`. -/
theorem symmMulVec_eq_toEuclideanLin [DecidableEq κ] (W : Matrix.SymmFrobenius κ)
    (v : EuclideanSpace ℝ κ) :
    symmMulVec W v = Matrix.toEuclideanLin W.toMatrix v := by
  apply WithLp.ofLp_injective
  rw [symmMulVec_ofLp, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  ext i
  simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Weighted squared Euclidean norm $\lVert v \rVert_W^2 = \langle v, W v \rangle$ induced by a
symmetric matrix $W \in \mathbb{S}^\kappa$. -/
noncomputable def weightedNormSq (W : Matrix.SymmFrobenius κ) (v : EuclideanSpace ℝ κ) : ℝ :=
  ⟪v, symmMulVec W v⟫_ℝ

/-- Definitional unfolding of `weightedNormSq`. -/
theorem weightedNormSq_def (W : Matrix.SymmFrobenius κ) (v : EuclideanSpace ℝ κ) :
    weightedNormSq W v = ⟪v, symmMulVec W v⟫_ℝ := by rfl

/-- Dot-product formula $\lVert v \rVert_W^2 = v^\top (W v)$. -/
theorem weightedNormSq_eq_dotProduct (W : Matrix.SymmFrobenius κ) (v : EuclideanSpace ℝ κ) :
    weightedNormSq W v = v.ofLp ⬝ᵥ (W.toMatrix *ᵥ v.ofLp) := by
  rw [weightedNormSq_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, symmMulVec_ofLp,
    dotProduct_comm]

/-- If $W \succeq \sigma I_\kappa$ in the Loewner order, then
$\sigma \lVert v \rVert_2^2 \le \lVert v \rVert_W^2$. -/
theorem mul_norm_sq_le_weightedNormSq [DecidableEq κ] {W : Matrix.SymmFrobenius κ} {σ : ℝ}
    (hW : (W.toMatrix - σ • (1 : Matrix κ κ ℝ)).PosSemidef) (v : EuclideanSpace ℝ κ) :
    σ * ‖v‖ ^ 2 ≤ weightedNormSq W v := by
  have hnonneg : 0 ≤ star v.ofLp ⬝ᵥ ((W.toMatrix - σ • (1 : Matrix κ κ ℝ)) *ᵥ v.ofLp) :=
    hW.dotProduct_mulVec_nonneg v.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hnonneg
  have hnorm : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  rw [hnorm] at hnonneg
  rw [weightedNormSq_eq_dotProduct]
  linarith

omit [Fintype κ] in
/-- If $W \succeq \sigma I_\kappa$ with $\sigma > 0$, then $W$ is positive definite. -/
theorem posDef_of_loewner_ge [Finite κ] [DecidableEq κ] {W : Matrix.SymmFrobenius κ} {σ : ℝ}
    (hσ : 0 < σ) (hW : (W.toMatrix - σ • (1 : Matrix κ κ ℝ)).PosSemidef) :
    W.toMatrix.PosDef := by
  have : Fintype κ := Fintype.ofFinite κ
  rw [Matrix.SymmFrobenius.posDef_toMatrix_iff]
  intro v hv
  have hpos : 0 < σ * ‖v‖ ^ 2 := mul_pos hσ (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have hle := mul_norm_sq_le_weightedNormSq hW v
  rw [weightedNormSq_def, symmMulVec_def] at hle
  linarith

/-- If $W = V^\top V$, then $\lVert v \rVert_W^2 = \lVert V v \rVert_2^2$. -/
theorem weightedNormSq_eq_norm_sq_mul {W : Matrix.SymmFrobenius κ} {V : Matrix κ κ ℝ}
    (hV : Vᵀ * V = W.toMatrix) (v : EuclideanSpace ℝ κ) :
    weightedNormSq W v = ‖WithLp.toLp 2 (V *ᵥ v.ofLp)‖ ^ 2 := by
  rw [weightedNormSq_eq_dotProduct, ← hV, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

end WeightedNorm

/-! ### SDP feasible sets and product-space reformulation -/

section ProblemFormulations

/-- Primal product Hilbert space $\mathbb{X} = \mathbb{S}^\iota \times \mathbb{R}^\rho$ equipped
with the Euclidean product inner product and norm. -/
abbrev SdpgPrimalSpace (ι ρ : Type*) :=
  WithLp 2 (Matrix.SymmFrobenius ι × EuclideanSpace ℝ ρ)

/-- Dual product Hilbert space $\mathbb{Y} = \mathbb{R}^\kappa \times \mathbb{R}^\rho$ equipped
with the Euclidean product inner product and norm. -/
abbrev SdpgDualSpace (κ ρ : Type*) :=
  WithLp 2 (EuclideanSpace ℝ κ × EuclideanSpace ℝ ρ)

section FeasibleSets

variable {ι κ : Type*} [Fintype ι]

/-- Feasible set of the standard-form SDP: $\{X \in \mathbb{S}^\iota_+ : \mathcal{A}(X) = b\}$. -/
def sdpFeasibleSet (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ)
    (b : EuclideanSpace ℝ κ) : Set (Matrix.SymmFrobenius ι) :=
  {X | A X = b ∧ X ∈ ProperCone.psdCone ι}

/-- Definitional unfolding of `sdpFeasibleSet`. -/
theorem sdpFeasibleSet_def (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ)
    (b : EuclideanSpace ℝ κ) :
    sdpFeasibleSet A b = {X | A X = b ∧ X ∈ ProperCone.psdCone ι} := by rfl

@[simp] theorem mem_sdpFeasibleSet_iff {A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ}
    {b : EuclideanSpace ℝ κ} {X : Matrix.SymmFrobenius ι} :
    X ∈ sdpFeasibleSet A b ↔ A X = b ∧ X ∈ ProperCone.psdCone ι := by rfl

/-- Feasible set of the Burer–Monteiro factorized SDP:
$\{R \in \mathbb{R}^{\iota \times \tau} : \mathcal{A}(R R^\top) = b\}$. -/
def sdprFeasibleSet (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ)
    (b : EuclideanSpace ℝ κ) (τ : Type*) [Fintype τ] : Set (Matrix ι τ ℝ) :=
  {R | A (factorMatrix R) = b}

/-- Definitional unfolding of `sdprFeasibleSet`. -/
theorem sdprFeasibleSet_def (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ)
    (b : EuclideanSpace ℝ κ) (τ : Type*) [Fintype τ] :
    sdprFeasibleSet A b τ = {R | A (factorMatrix R) = b} := by rfl

@[simp] theorem mem_sdprFeasibleSet_iff {τ : Type*} [Fintype τ]
    {A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ}
    {b : EuclideanSpace ℝ κ} {R : Matrix ι τ ℝ} :
    R ∈ sdprFeasibleSet A b τ ↔ A (factorMatrix R) = b := by rfl

/-- For `sdpConstraintMap A`, `sdprFeasibleSet` coincides with `Optimization.bmManifold`. -/
theorem sdprFeasibleSet_eq_bmManifold [Fintype κ] {τ : Type*} [Fintype τ]
    (A : κ → Matrix.SymmFrobenius ι) (b : EuclideanSpace ℝ κ) :
    sdprFeasibleSet (sdpConstraintMap A) b τ =
      Optimization.bmManifold (fun i ↦ (A i).toMatrix) b.ofLp τ := by
  ext R
  simp only [mem_sdprFeasibleSet_iff, Optimization.mem_bmManifold_iff]
  constructor
  · intro h
    have h' := congrArg WithLp.ofLp h
    rwa [sdpConstraintMap_ofLp_eq_sdpLinearMap, toMatrix_factorMatrix] at h'
  · intro h
    apply WithLp.ofLp_injective
    rwa [sdpConstraintMap_ofLp_eq_sdpLinearMap, toMatrix_factorMatrix]

/-- Feasible set of the general SDP:
$\{X \in \mathbb{S}^\iota_+ : \mathcal{A}(X) = b,\; \mathcal{B}(X) \in \mathcal{P}\}$. -/
def sdpgFeasibleSet {ρ : Type*} (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ)
    (b : EuclideanSpace ℝ κ) (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ)
    (P : Set (EuclideanSpace ℝ ρ)) : Set (Matrix.SymmFrobenius ι) :=
  {X | A X = b ∧ B X ∈ P ∧ X ∈ ProperCone.psdCone ι}

/-- Definitional unfolding of `sdpgFeasibleSet`. -/
theorem sdpgFeasibleSet_def {ρ : Type*} (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ)
    (b : EuclideanSpace ℝ κ) (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ)
    (P : Set (EuclideanSpace ℝ ρ)) :
    sdpgFeasibleSet A b B P = {X | A X = b ∧ B X ∈ P ∧ X ∈ ProperCone.psdCone ι} := by rfl

@[simp] theorem mem_sdpgFeasibleSet_iff {ρ : Type*}
    {A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ}
    {b : EuclideanSpace ℝ κ} {B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ}
    {P : Set (EuclideanSpace ℝ ρ)} {X : Matrix.SymmFrobenius ι} :
    X ∈ sdpgFeasibleSet A b B P ↔ A X = b ∧ B X ∈ P ∧ X ∈ ProperCone.psdCone ι := by rfl

end FeasibleSets

section GeneralFormulation

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- Coupled linear constraint operator $\mathcal{H}(X, y) = (\mathcal{A}(X), \mathcal{B}(X) - y)$
from $\mathbb{X}$ to $\mathbb{Y}$. -/
noncomputable def sdpgLinearOp
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) :
    SdpgPrimalSpace ι ρ →L[ℝ] SdpgDualSpace κ ρ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (A (WithLp.fst z), B (WithLp.fst z) - WithLp.snd z)
      map_add' := fun z₁ z₂ ↦ by
        apply WithLp.ofLp_injective
        ext <;> simp [map_add, sub_add_sub_comm]
      map_smul' := fun r z ↦ by
        apply WithLp.ofLp_injective
        ext <;> simp [map_smul, smul_sub] }

/-- Definitional unfolding of `sdpgLinearOp`. -/
theorem sdpgLinearOp_def
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (z : SdpgPrimalSpace ι ρ) :
    sdpgLinearOp A B z = WithLp.toLp 2 (A (WithLp.fst z), B (WithLp.fst z) - WithLp.snd z) := by
  rfl

@[simp] theorem sdpgLinearOp_fst
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (z : SdpgPrimalSpace ι ρ) :
    WithLp.fst (sdpgLinearOp A B z) = A (WithLp.fst z) := by rfl

@[simp] theorem sdpgLinearOp_snd
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (z : SdpgPrimalSpace ι ρ) :
    WithLp.snd (sdpgLinearOp A B z) = B (WithLp.fst z) - WithLp.snd z := by rfl

/-- Exact adjoint formula $\mathcal{H}^*(\lambda, \mu) = (\mathcal{A}^*(\lambda) +
\mathcal{B}^*(\mu), -\mu)$. -/
theorem sdpgLinearOp_adjoint_apply
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (γ : SdpgDualSpace κ ρ) :
    (sdpgLinearOp A B).adjoint γ =
      WithLp.toLp 2 (A.adjoint (WithLp.fst γ) + B.adjoint (WithLp.snd γ), -WithLp.snd γ) := by
  apply ext_inner_right ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪WithLp.fst γ, WithLp.fst (sdpgLinearOp A B z)⟫_ℝ +
      ⟪WithLp.snd γ, WithLp.snd (sdpgLinearOp A B z)⟫_ℝ =
    ⟪A.adjoint (WithLp.fst γ) + B.adjoint (WithLp.snd γ), WithLp.fst z⟫_ℝ +
      ⟪-WithLp.snd γ, WithLp.snd z⟫_ℝ
  simp only [sdpgLinearOp_fst, sdpgLinearOp_snd, inner_add_left, inner_sub_right,
    inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  ring

end GeneralFormulation

section ConeAndExtendedObj

variable {ι ρ : Type*} [Fintype ι]

/-- The product constraint set $\mathcal{Q} = \mathbb{S}^\iota_+ \times \mathcal{P} \subset
\mathbb{X}$. -/
def sdpgConeSet (P : Set (EuclideanSpace ℝ ρ)) : Set (SdpgPrimalSpace ι ρ) :=
  {z | WithLp.fst z ∈ ProperCone.psdCone ι ∧ WithLp.snd z ∈ P}

/-- Definitional unfolding of `sdpgConeSet`. -/
theorem sdpgConeSet_def (P : Set (EuclideanSpace ℝ ρ)) :
    (sdpgConeSet P : Set (SdpgPrimalSpace ι ρ)) =
      {z | WithLp.fst z ∈ ProperCone.psdCone ι ∧ WithLp.snd z ∈ P} := by rfl

@[simp] theorem mem_sdpgConeSet_iff {P : Set (EuclideanSpace ℝ ρ)}
    {z : SdpgPrimalSpace ι ρ} :
    z ∈ sdpgConeSet P ↔ WithLp.fst z ∈ ProperCone.psdCone ι ∧ WithLp.snd z ∈ P := by rfl

/-- Extended-real objective
$g(X, y) = f(X) + \delta_{\mathbb{S}^\iota_+}(X) + \delta_\mathcal{P}(y)$ on $\mathbb{X}$. -/
noncomputable def sdpgExtendedObj (f : Matrix.SymmFrobenius ι → ℝ)
    (P : Set (EuclideanSpace ℝ ρ)) (z : SdpgPrimalSpace ι ρ) : EReal :=
  (f (WithLp.fst z) : EReal) +
    Optimization.erealIndicator (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι))
      (WithLp.fst z) +
    Optimization.erealIndicator P (WithLp.snd z)

/-- Definitional unfolding of `sdpgExtendedObj`. -/
theorem sdpgExtendedObj_def (f : Matrix.SymmFrobenius ι → ℝ)
    (P : Set (EuclideanSpace ℝ ρ)) (z : SdpgPrimalSpace ι ρ) :
    sdpgExtendedObj f P z =
      (f (WithLp.fst z) : EReal) +
        Optimization.erealIndicator (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι))
          (WithLp.fst z) +
        Optimization.erealIndicator P (WithLp.snd z) := by rfl

/-- The extended-real objective equals $f(X) + \delta_\mathcal{Q}(z)$. -/
theorem sdpgExtendedObj_eq_add_indicator_coneSet (f : Matrix.SymmFrobenius ι → ℝ)
    (P : Set (EuclideanSpace ℝ ρ)) (z : SdpgPrimalSpace ι ρ) :
    sdpgExtendedObj f P z =
      (f (WithLp.fst z) : EReal) + Optimization.erealIndicator (sdpgConeSet P) z := by
  rw [sdpgExtendedObj_def]
  by_cases hX : WithLp.fst z ∈ ProperCone.psdCone ι
  · by_cases hy : WithLp.snd z ∈ P
    · have hz : z ∈ sdpgConeSet P := ⟨hX, hy⟩
      simp [hX, hy, hz]
    · have hz : z ∉ sdpgConeSet P := fun h ↦ hy h.2
      simp [hX, hy, hz]
  · have hz : z ∉ sdpgConeSet P := fun h ↦ hX h.1
    by_cases hy : WithLp.snd z ∈ P <;> simp [hX, hy, hz]

@[simp] theorem sdpgExtendedObj_of_mem {f : Matrix.SymmFrobenius ι → ℝ}
    {P : Set (EuclideanSpace ℝ ρ)} {z : SdpgPrimalSpace ι ρ} (hz : z ∈ sdpgConeSet P) :
    sdpgExtendedObj f P z = (f (WithLp.fst z) : EReal) := by
  rw [sdpgExtendedObj_eq_add_indicator_coneSet, Optimization.erealIndicator_of_mem hz, add_zero]

@[simp] theorem sdpgExtendedObj_of_notMem {f : Matrix.SymmFrobenius ι → ℝ}
    {P : Set (EuclideanSpace ℝ ρ)} {z : SdpgPrimalSpace ι ρ} (hz : z ∉ sdpgConeSet P) :
    sdpgExtendedObj f P z = ⊤ := by
  rw [sdpgExtendedObj_eq_add_indicator_coneSet, Optimization.erealIndicator_of_notMem hz,
    EReal.coe_add_top]

/-- `sdpgExtendedObj` never takes the value $\bot$. -/
theorem sdpgExtendedObj_ne_bot (f : Matrix.SymmFrobenius ι → ℝ)
    (P : Set (EuclideanSpace ℝ ρ)) (z : SdpgPrimalSpace ι ρ) :
    sdpgExtendedObj f P z ≠ ⊥ := by
  by_cases hz : z ∈ sdpgConeSet P <;> simp [hz]

end ConeAndExtendedObj

section RhsAndResidualNorm

/-- Right-hand side vector $c = (b, 0) \in \mathbb{Y}$ of the reformulated problem. -/
def sdpgRhs {κ ρ : Type*} (b : EuclideanSpace ℝ κ) : SdpgDualSpace κ ρ :=
  WithLp.toLp 2 (b, 0)

/-- Definitional unfolding of `sdpgRhs`. -/
theorem sdpgRhs_def {κ ρ : Type*} (b : EuclideanSpace ℝ κ) :
    (sdpgRhs b : SdpgDualSpace κ ρ) = WithLp.toLp 2 (b, 0) := by rfl

@[simp] theorem sdpgRhs_fst {κ ρ : Type*} (b : EuclideanSpace ℝ κ) :
    WithLp.fst (sdpgRhs b : SdpgDualSpace κ ρ) = b := by rfl

@[simp] theorem sdpgRhs_snd {κ ρ : Type*} (b : EuclideanSpace ℝ κ) :
    WithLp.snd (sdpgRhs b : SdpgDualSpace κ ρ) = 0 := by rfl

/-- Norm squared of the primal residual $\lVert \mathcal{H}(X, y) - c \rVert_2^2 =
\lVert \mathcal{A}(X) - b \rVert_2^2 + \lVert \mathcal{B}(X) - y \rVert_2^2$. -/
theorem norm_sdpgLinearOp_sub_sdpgRhs_sq {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ)
    (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ)
    (z : SdpgPrimalSpace ι ρ) :
    ‖sdpgLinearOp A B z - sdpgRhs b‖ ^ 2 =
      ‖A (WithLp.fst z) - b‖ ^ 2 + ‖B (WithLp.fst z) - WithLp.snd z‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp

end RhsAndResidualNorm

end ProblemFormulations

/-! ### ALM subproblem objectives, algorithmic recurrences, and convergence assumptions -/

section SubproblemsAndIterates

/-- Preconditioned ALM subproblem objective for the standard-form SDP (Algorithm 1, Step 2):
$f(R R^\top) - \langle \lambda, \mathcal{A}(R R^\top) - b \rangle +
\frac{\beta}{2} \lVert \mathcal{A}(R R^\top) - b \rVert_W^2$. -/
noncomputable def palmSubproblemObj {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (f : Matrix.SymmFrobenius ι → ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (W : Matrix.SymmFrobenius κ) (β : ℝ) (lam : EuclideanSpace ℝ κ) (R : Matrix ι τ ℝ) : ℝ :=
  f (factorMatrix R) - ⟪lam, A (factorMatrix R) - b⟫_ℝ +
    (β / 2) * weightedNormSq W (A (factorMatrix R) - b)

/-- Definitional unfolding of `palmSubproblemObj`. -/
theorem palmSubproblemObj_def {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (f : Matrix.SymmFrobenius ι → ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (W : Matrix.SymmFrobenius κ) (β : ℝ) (lam : EuclideanSpace ℝ κ) (R : Matrix ι τ ℝ) :
    palmSubproblemObj f A b W β lam R =
      f (factorMatrix R) - ⟪lam, A (factorMatrix R) - b⟫_ℝ +
        (β / 2) * weightedNormSq W (A (factorMatrix R) - b) := by rfl

/-- Recurrence predicate for Algorithm 1 (Preconditioned ALM for the standard-form SDP):
$\lambda^{k+1} = \lambda^k - \beta W^k (\mathcal{A}(R^{k+1}(R^{k+1})^\top) - b)$. -/
def IsPALMSequence {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ)
    (b : EuclideanSpace ℝ κ) (β : ℝ) (W : ℕ → Matrix.SymmFrobenius κ)
    (R : ℕ → Matrix ι τ ℝ) (lam : ℕ → EuclideanSpace ℝ κ) : Prop :=
  ∀ k : ℕ, lam (k + 1) =
    lam k - β • symmMulVec (W k) (A (factorMatrix (R (k + 1))) - b)

/-- Definitional unfolding of `IsPALMSequence`. -/
theorem isPALMSequence_def {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ)
    (b : EuclideanSpace ℝ κ) (β : ℝ) (W : ℕ → Matrix.SymmFrobenius κ)
    (R : ℕ → Matrix ι τ ℝ) (lam : ℕ → EuclideanSpace ℝ κ) :
    IsPALMSequence A b β W R lam =
      ∀ k : ℕ, lam (k + 1) =
        lam k - β • symmMulVec (W k) (A (factorMatrix (R (k + 1))) - b) := by rfl

/-- Finite part of the slack-variable ALM subproblem objective for the general SDP:
$f(X) - \langle \mu, \mathcal{B}(X) - y \rangle + \frac{\beta}{2} \lVert \mathcal{B}(X) - y
\rVert_2^2$ (for $y \in \mathcal{P}$). -/
noncomputable def sdpgSlackAlmObj {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (f : Matrix.SymmFrobenius ι → ℝ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (β : ℝ) (mu : EuclideanSpace ℝ ρ)
    (X : Matrix.SymmFrobenius ι) (y : EuclideanSpace ℝ ρ) : ℝ :=
  f X - ⟪mu, B X - y⟫_ℝ + (β / 2) * ‖B X - y‖ ^ 2

/-- Definitional unfolding of `sdpgSlackAlmObj`. -/
theorem sdpgSlackAlmObj_def {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (f : Matrix.SymmFrobenius ι → ℝ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (β : ℝ) (mu : EuclideanSpace ℝ ρ)
    (X : Matrix.SymmFrobenius ι) (y : EuclideanSpace ℝ ρ) :
    sdpgSlackAlmObj f B β mu X y =
      f X - ⟪mu, B X - y⟫_ℝ + (β / 2) * ‖B X - y‖ ^ 2 := by rfl

/-- Reduced ALM subproblem objective obtained after minimizing out $y \in \mathcal{P}$:
$f(X) + \frac{\beta}{2} \mathrm{dist}(\mathcal{B}(X) - \mu / \beta, \mathcal{P})^2 -
\frac{\lVert \mu \rVert_2^2}{2 \beta}$. -/
noncomputable def sdpgReducedAlmObj {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (f : Matrix.SymmFrobenius ι → ℝ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (P : Set (EuclideanSpace ℝ ρ))
    (β : ℝ) (mu : EuclideanSpace ℝ ρ) (X : Matrix.SymmFrobenius ι) : ℝ :=
  f X + (β / 2) * Metric.infDist (B X - β⁻¹ • mu) P ^ 2 - ‖mu‖ ^ 2 / (2 * β)

/-- Definitional unfolding of `sdpgReducedAlmObj`. -/
theorem sdpgReducedAlmObj_def {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (f : Matrix.SymmFrobenius ι → ℝ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (P : Set (EuclideanSpace ℝ ρ))
    (β : ℝ) (mu : EuclideanSpace ℝ ρ) (X : Matrix.SymmFrobenius ι) :
    sdpgReducedAlmObj f B P β mu X =
      f X + (β / 2) * Metric.infDist (B X - β⁻¹ • mu) P ^ 2 - ‖mu‖ ^ 2 / (2 * β) := by rfl

/-- Preconditioned ALM subproblem objective for the general SDP (Algorithm 2, Step 2). -/
noncomputable def palmgSubproblemObj {ι κ ρ τ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
    [Fintype τ] (f : Matrix.SymmFrobenius ι → ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (P : Set (EuclideanSpace ℝ ρ))
    (W : Matrix.SymmFrobenius κ) (β₁ β₂ : ℝ) (lam : EuclideanSpace ℝ κ)
    (mu : EuclideanSpace ℝ ρ) (R : Matrix ι τ ℝ) : ℝ :=
  f (factorMatrix R) - ⟪lam, A (factorMatrix R) - b⟫_ℝ +
    (β₁ / 2) * weightedNormSq W (A (factorMatrix R) - b) +
    (β₂ / 2) * Metric.infDist (B (factorMatrix R) - β₂⁻¹ • mu) P ^ 2 -
    ‖mu‖ ^ 2 / (2 * β₂)

/-- Definitional unfolding of `palmgSubproblemObj`. -/
theorem palmgSubproblemObj_def {ι κ ρ τ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
    [Fintype τ] (f : Matrix.SymmFrobenius ι → ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (P : Set (EuclideanSpace ℝ ρ))
    (W : Matrix.SymmFrobenius κ) (β₁ β₂ : ℝ) (lam : EuclideanSpace ℝ κ)
    (mu : EuclideanSpace ℝ ρ) (R : Matrix ι τ ℝ) :
    palmgSubproblemObj f A b B P W β₁ β₂ lam mu R =
      f (factorMatrix R) - ⟪lam, A (factorMatrix R) - b⟫_ℝ +
        (β₁ / 2) * weightedNormSq W (A (factorMatrix R) - b) +
        (β₂ / 2) * Metric.infDist (B (factorMatrix R) - β₂⁻¹ • mu) P ^ 2 -
        ‖mu‖ ^ 2 / (2 * β₂) := by rfl

/-- Primal iterate pair $z^k = (R^k (R^k)^\top, y^k) \in \mathbb{X}$. -/
def palmgPrimalIterate {ι ρ τ : Type*} [Fintype τ]
    (R : ℕ → Matrix ι τ ℝ) (y : ℕ → EuclideanSpace ℝ ρ) (k : ℕ) :
    SdpgPrimalSpace ι ρ :=
  WithLp.toLp 2 (factorMatrix (R k), y k)

/-- Definitional unfolding of `palmgPrimalIterate`. -/
theorem palmgPrimalIterate_def {ι ρ τ : Type*} [Fintype τ]
    (R : ℕ → Matrix ι τ ℝ) (y : ℕ → EuclideanSpace ℝ ρ) (k : ℕ) :
    palmgPrimalIterate R y k = WithLp.toLp 2 (factorMatrix (R k), y k) := by rfl

@[simp] theorem palmgPrimalIterate_fst {ι ρ τ : Type*} [Fintype τ]
    (R : ℕ → Matrix ι τ ℝ) (y : ℕ → EuclideanSpace ℝ ρ) (k : ℕ) :
    WithLp.fst (palmgPrimalIterate R y k) = factorMatrix (R k) := by rfl

@[simp] theorem palmgPrimalIterate_snd {ι ρ τ : Type*} [Fintype τ]
    (R : ℕ → Matrix ι τ ℝ) (y : ℕ → EuclideanSpace ℝ ρ) (k : ℕ) :
    WithLp.snd (palmgPrimalIterate R y k) = y k := by rfl

/-- Dual iterate pair $\gamma^k = (\lambda^k, \mu^k) \in \mathbb{Y}$. -/
def palmgDualIterate {κ ρ : Type*}
    (lam : ℕ → EuclideanSpace ℝ κ) (mu : ℕ → EuclideanSpace ℝ ρ) (k : ℕ) :
    SdpgDualSpace κ ρ :=
  WithLp.toLp 2 (lam k, mu k)

/-- Definitional unfolding of `palmgDualIterate`. -/
theorem palmgDualIterate_def {κ ρ : Type*}
    (lam : ℕ → EuclideanSpace ℝ κ) (mu : ℕ → EuclideanSpace ℝ ρ) (k : ℕ) :
    palmgDualIterate lam mu k = WithLp.toLp 2 (lam k, mu k) := by rfl

@[simp] theorem palmgDualIterate_fst {κ ρ : Type*}
    (lam : ℕ → EuclideanSpace ℝ κ) (mu : ℕ → EuclideanSpace ℝ ρ) (k : ℕ) :
    WithLp.fst (palmgDualIterate lam mu k) = lam k := by rfl

@[simp] theorem palmgDualIterate_snd {κ ρ : Type*}
    (lam : ℕ → EuclideanSpace ℝ κ) (mu : ℕ → EuclideanSpace ℝ ρ) (k : ℕ) :
    WithLp.snd (palmgDualIterate lam mu k) = mu k := by rfl

end SubproblemsAndIterates

section AssumptionsAndKKT

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- Recurrence predicate for Algorithm 2 (Preconditioned ALM for the general SDP):
for every iteration $k$, the slack variable $y^{k+1}$ is the projection onto $\mathcal{P}$ and the
multipliers $\lambda^{k+1}, \mu^{k+1}$ follow the preconditioned dual updates. -/
def IsPALMGSequence {τ : Type*} [Fintype τ]
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (P : Set (EuclideanSpace ℝ ρ))
    (β₁ β₂ : ℝ) (W : ℕ → Matrix.SymmFrobenius κ)
    (R : ℕ → Matrix ι τ ℝ) (y : ℕ → EuclideanSpace ℝ ρ)
    (lam : ℕ → EuclideanSpace ℝ κ) (mu : ℕ → EuclideanSpace ℝ ρ) : Prop :=
  ∀ k : ℕ,
    y (k + 1) = Optimization.metricProj P (B (factorMatrix (R (k + 1))) - β₂⁻¹ • mu k) ∧
    lam (k + 1) = lam k -
      β₁ • symmMulVec (W k) (A (factorMatrix (R (k + 1))) - b) ∧
    mu (k + 1) = β₂ • (Optimization.metricProj P (B (factorMatrix (R (k + 1))) - β₂⁻¹ • mu k) -
      (B (factorMatrix (R (k + 1))) - β₂⁻¹ • mu k))

/-- Definitional unfolding of `IsPALMGSequence`. -/
theorem isPALMGSequence_def {τ : Type*} [Fintype τ]
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (P : Set (EuclideanSpace ℝ ρ))
    (β₁ β₂ : ℝ) (W : ℕ → Matrix.SymmFrobenius κ)
    (R : ℕ → Matrix ι τ ℝ) (y : ℕ → EuclideanSpace ℝ ρ)
    (lam : ℕ → EuclideanSpace ℝ κ) (mu : ℕ → EuclideanSpace ℝ ρ) :
    IsPALMGSequence A b B P β₁ β₂ W R y lam mu =
      ∀ k : ℕ,
        y (k + 1) = Optimization.metricProj P (B (factorMatrix (R (k + 1))) - β₂⁻¹ • mu k) ∧
        lam (k + 1) = lam k -
          β₁ • symmMulVec (W k) (A (factorMatrix (R (k + 1))) - b) ∧
        mu (k + 1) = β₂ • (Optimization.metricProj P
            (B (factorMatrix (R (k + 1))) - β₂⁻¹ • mu k) -
          (B (factorMatrix (R (k + 1))) - β₂⁻¹ • mu k)) := by rfl

/-- Feasibility assumption (Assumption 1): the reformulated general SDP has a feasible point
$z^* \in \mathcal{Q}$ satisfying $\mathcal{H}(z^*) = c$. -/
def HasSDPGFeasible
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ)
    (P : Set (EuclideanSpace ℝ ρ)) : Prop :=
  ∃ zStar ∈ sdpgConeSet P, sdpgLinearOp A B zStar = sdpgRhs b

/-- Definitional unfolding of `HasSDPGFeasible`. -/
theorem hasSDPGFeasible_def
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ)
    (P : Set (EuclideanSpace ℝ ρ)) :
    HasSDPGFeasible A b B P =
      ∃ zStar ∈ sdpgConeSet P, sdpgLinearOp A B zStar = sdpgRhs b := by rfl

/-- Feasibility of the reformulated problem is equivalent to nonemptiness of `sdpgFeasibleSet`. -/
theorem hasSDPGFeasible_iff_nonempty
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ)
    (P : Set (EuclideanSpace ℝ ρ)) :
    HasSDPGFeasible A b B P ↔ (sdpgFeasibleSet A b B P).Nonempty := by
  rw [hasSDPGFeasible_def]
  constructor
  · rintro ⟨z, ⟨hX, hy⟩, hH⟩
    have h1 : A (WithLp.fst z) = b := by
      simpa using congrArg WithLp.fst hH
    have h2 : B (WithLp.fst z) - WithLp.snd z = 0 := by
      simpa using congrArg WithLp.snd hH
    refine ⟨WithLp.fst z, h1, ?_, hX⟩
    rwa [sub_eq_zero.mp h2]
  · rintro ⟨X, hA, hB, hX⟩
    refine ⟨WithLp.toLp 2 (X, B X), ⟨hX, hB⟩, ?_⟩
    apply WithLp.ofLp_injective
    ext i
    · change (WithLp.fst (sdpgLinearOp A B (WithLp.toLp 2 (X, B X)))).ofLp i =
        (WithLp.fst (sdpgRhs b : SdpgDualSpace κ ρ)).ofLp i
      simp [hA]
    · change (WithLp.snd (sdpgLinearOp A B (WithLp.toLp 2 (X, B X)))).ofLp i =
        (WithLp.snd (sdpgRhs b : SdpgDualSpace κ ρ)).ofLp i
      simp

/-- Subproblem stationarity gradient term at iterate $k$ in Assumption 2 (with the adjoint
$\mathcal{A}^*$ restored in front of $W^k(\mathcal{A}(X^{k+1}) - b)$). -/
noncomputable def palmgSubproblemGrad (f : Matrix.SymmFrobenius ι → ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (P : Set (EuclideanSpace ℝ ρ))
    (W : Matrix.SymmFrobenius κ) (β₁ β₂ : ℝ) (lam : EuclideanSpace ℝ κ)
    (mu : EuclideanSpace ℝ ρ) (X : Matrix.SymmFrobenius ι) : Matrix.SymmFrobenius ι :=
  gradient f X - A.adjoint lam +
    β₁ • A.adjoint (symmMulVec W (A X - b)) +
    β₂ • B.adjoint (B X - β₂⁻¹ • mu - Optimization.metricProj P (B X - β₂⁻¹ • mu))

/-- Definitional unfolding of `palmgSubproblemGrad`. -/
theorem palmgSubproblemGrad_def (f : Matrix.SymmFrobenius ι → ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (P : Set (EuclideanSpace ℝ ρ))
    (W : Matrix.SymmFrobenius κ) (β₁ β₂ : ℝ) (lam : EuclideanSpace ℝ κ)
    (mu : EuclideanSpace ℝ ρ) (X : Matrix.SymmFrobenius ι) :
    palmgSubproblemGrad f A b B P W β₁ β₂ lam mu X =
      gradient f X - A.adjoint lam +
        β₁ • A.adjoint (symmMulVec W (A X - b)) +
        β₂ • B.adjoint (B X - β₂⁻¹ • mu - Optimization.metricProj P (B X - β₂⁻¹ • mu)) := by rfl

/-- Summable inexact subproblem stationarity assumption (Assumption 2, with the adjoint
$\mathcal{A}^*$ restored in front of $W^k(\mathcal{A}(X^{k+1}) - b)$). -/
def HasSummableSubproblemAccuracy {τ : Type*} [Fintype τ] (f : Matrix.SymmFrobenius ι → ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (P : Set (EuclideanSpace ℝ ρ))
    (β₁ β₂ : ℝ) (W : ℕ → Matrix.SymmFrobenius κ)
    (R : ℕ → Matrix ι τ ℝ) (lam : ℕ → EuclideanSpace ℝ κ)
    (mu : ℕ → EuclideanSpace ℝ ρ) (ε : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < ε k) ∧ Summable ε ∧
    ∀ k : ℕ,
      Metric.infDist (0 : Matrix.SymmFrobenius ι)
        (Optimization.erealSubdifferential
            (Optimization.erealIndicator (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι)))
            (factorMatrix (R (k + 1))) +
          {palmgSubproblemGrad f A b B P (W k) β₁ β₂ (lam k) (mu k) (factorMatrix (R (k + 1)))}) <
        ε k

/-- Definitional unfolding of `HasSummableSubproblemAccuracy`. -/
theorem hasSummableSubproblemAccuracy_def {τ : Type*} [Fintype τ]
    (f : Matrix.SymmFrobenius ι → ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (P : Set (EuclideanSpace ℝ ρ))
    (β₁ β₂ : ℝ) (W : ℕ → Matrix.SymmFrobenius κ)
    (R : ℕ → Matrix ι τ ℝ) (lam : ℕ → EuclideanSpace ℝ κ)
    (mu : ℕ → EuclideanSpace ℝ ρ) (ε : ℕ → ℝ) :
    HasSummableSubproblemAccuracy f A b B P β₁ β₂ W R lam mu ε =
      ((∀ k : ℕ, 0 < ε k) ∧ Summable ε ∧
        ∀ k : ℕ,
          Metric.infDist (0 : Matrix.SymmFrobenius ι)
            (Optimization.erealSubdifferential
                (Optimization.erealIndicator
                  (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι)))
                (factorMatrix (R (k + 1))) +
              {palmgSubproblemGrad f A b B P (W k) β₁ β₂ (lam k) (mu k)
                (factorMatrix (R (k + 1)))}) <
            ε k) := by rfl

/-- Combined KKT residual appearing in the convergence theorem:
$\max\{\mathrm{dist}(\partial_z g(z) - \mathcal{H}^*(\gamma), 0),\;
\lVert \mathcal{H}(z) - c \rVert_2\}$. -/
noncomputable def kktResidual (f : Matrix.SymmFrobenius ι → ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (P : Set (EuclideanSpace ℝ ρ))
    (z : SdpgPrimalSpace ι ρ) (γ : SdpgDualSpace κ ρ) : ℝ :=
  max
    (Metric.infDist (0 : SdpgPrimalSpace ι ρ)
      (Optimization.erealSubdifferential (sdpgExtendedObj f P) z -
        {(sdpgLinearOp A B).adjoint γ}))
    ‖sdpgLinearOp A B z - sdpgRhs b‖

/-- Definitional unfolding of `kktResidual`. -/
theorem kktResidual_def (f : Matrix.SymmFrobenius ι → ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (P : Set (EuclideanSpace ℝ ρ))
    (z : SdpgPrimalSpace ι ρ) (γ : SdpgDualSpace κ ρ) :
    kktResidual f A b B P z γ =
      max
        (Metric.infDist (0 : SdpgPrimalSpace ι ρ)
          (Optimization.erealSubdifferential (sdpgExtendedObj f P) z -
            {(sdpgLinearOp A B).adjoint γ}))
        ‖sdpgLinearOp A B z - sdpgRhs b‖ := by rfl

/-- `kktResidual` is always nonnegative. -/
theorem kktResidual_nonneg (f : Matrix.SymmFrobenius ι → ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ) (P : Set (EuclideanSpace ℝ ρ))
    (z : SdpgPrimalSpace ι ρ) (γ : SdpgDualSpace κ ρ) :
    0 ≤ kktResidual f A b B P z γ :=
  le_max_of_le_right (norm_nonneg _)

end AssumptionsAndKKT

/-! ### Practical KKT residuals and duality gap (Section 3) -/

section PracticalResiduals

/-- Dual slack matrix $S = \nabla f(X) - \mathcal{A}^*(\lambda) - \mathcal{B}^*(\mu)$. -/
noncomputable def dualSlack {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
    (f : Matrix.SymmFrobenius ι → ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ)
    (X : Matrix.SymmFrobenius ι) (lam : EuclideanSpace ℝ κ)
    (mu : EuclideanSpace ℝ ρ) : Matrix.SymmFrobenius ι :=
  gradient f X - A.adjoint lam - B.adjoint mu

/-- Definitional unfolding of `dualSlack`. -/
theorem dualSlack_def {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
    (f : Matrix.SymmFrobenius ι → ℝ)
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ)
    (X : Matrix.SymmFrobenius ι) (lam : EuclideanSpace ℝ κ)
    (mu : EuclideanSpace ℝ ρ) :
    dualSlack f A B X lam mu = gradient f X - A.adjoint lam - B.adjoint mu := by rfl

/-- Relative primal feasibility residual:
$\max\{\lVert \mathcal{A}(X) - b \rVert_2 / (1 + \lVert b \rVert_2),\;
\lVert \mathcal{B}(X) - y \rVert_2 / (1 + \lVert \mathcal{B}(X) \rVert_2)\}$. -/
noncomputable def pfeas {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ)
    (X : Matrix.SymmFrobenius ι) (y : EuclideanSpace ℝ ρ) : ℝ :=
  max (‖A X - b‖ / (1 + ‖b‖)) (‖B X - y‖ / (1 + ‖B X‖))

/-- Definitional unfolding of `pfeas`. -/
theorem pfeas_def {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ)
    (X : Matrix.SymmFrobenius ι) (y : EuclideanSpace ℝ ρ) :
    pfeas A b B X y = max (‖A X - b‖ / (1 + ‖b‖)) (‖B X - y‖ / (1 + ‖B X‖)) := by rfl

/-- Relative dual feasibility residual:
$\lVert \Pi_{\mathbb{S}^\iota_+}(-S) \rVert_F / (1 + \lVert S \rVert_F)$. -/
noncomputable def dfeas {ι : Type*} [Fintype ι] (S : Matrix.SymmFrobenius ι) : ℝ :=
  ‖(ProperCone.psdCone ι).proj (-S)‖ / (1 + ‖S‖)

/-- Definitional unfolding of `dfeas`. -/
theorem dfeas_def {ι : Type*} [Fintype ι] (S : Matrix.SymmFrobenius ι) :
    dfeas S = ‖(ProperCone.psdCone ι).proj (-S)‖ / (1 + ‖S‖) := by rfl

/-- Relative complementarity residual:
$|\langle X, S \rangle_F| / (1 + \lVert \nabla f(X) \rVert_F)$. -/
noncomputable def comp {ι : Type*} [Fintype ι] (f : Matrix.SymmFrobenius ι → ℝ)
    (X S : Matrix.SymmFrobenius ι) : ℝ :=
  |⟪X, S⟫_ℝ| / (1 + ‖gradient f X‖)

/-- Definitional unfolding of `comp`. -/
theorem comp_def {ι : Type*} [Fintype ι] (f : Matrix.SymmFrobenius ι → ℝ)
    (X S : Matrix.SymmFrobenius ι) :
    comp f X S = |⟪X, S⟫_ℝ| / (1 + ‖gradient f X‖) := by rfl

/-- Relative primal-dual gap for a linear SDP with cost matrix $C \in \mathbb{S}^\iota$:
$|\langle \lambda, b \rangle - \langle C, X \rangle_F| /
(1 + |\langle \lambda, b \rangle| + |\langle C, X \rangle_F|)$. -/
noncomputable def pdgap {ι κ : Type*} [Fintype ι] [Fintype κ] (C X : Matrix.SymmFrobenius ι)
    (b lam : EuclideanSpace ℝ κ) : ℝ :=
  |⟪lam, b⟫_ℝ - ⟪C, X⟫_ℝ| / (1 + |⟪lam, b⟫_ℝ| + |⟪C, X⟫_ℝ|)

/-- Definitional unfolding of `pdgap`. -/
theorem pdgap_def {ι κ : Type*} [Fintype ι] [Fintype κ] (C X : Matrix.SymmFrobenius ι)
    (b lam : EuclideanSpace ℝ κ) :
    pdgap C X b lam = |⟪lam, b⟫_ℝ - ⟪C, X⟫_ℝ| / (1 + |⟪lam, b⟫_ℝ| + |⟪C, X⟫_ℝ|) := by rfl

end PracticalResiduals

end Papers.arxiv_2605_17089
