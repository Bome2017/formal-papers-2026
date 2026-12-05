module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Lazzarino, Katherine J. Pearce,
   Nathaniel Pritchard, "Efficient error estimators for Generalized Nyström", arXiv:2601.11493,
   https://arxiv.org/abs/2601.11493. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.GeneralizedNystrom
public import Papers.arxiv_2601_11493.Preliminaries

/-!
# Leave-Pair-Out (LPO) and Leave-Twins-Out (LTO) Error Estimators for Generalized Nyström

This module formalizes Section 3.1 (The LPO and LTO formulas) of Lazzarino, Pearce, and Pritchard,
*Efficient error estimators for Generalized Nyström* (`arXiv:2601.11493v1`), inside
`namespace Papers.arxiv_2601_11493`:

1. **Leave-Pair-Out (LPO) and Leave-Twins-Out (LTO) definitions**: leave-pair-out approximation
   `genNystromLeavePair`, naive estimators `naiveLPO` and `naiveLTO`, fast entrywise-reciprocal
   estimators `fastLPO` and `fastLTO`, Frobenius-norm formulations `fastLPOFrob` and `fastLTOFrob`,
   and the exact identities `fastLPO_eq_fastLPOFrob` and `fastLTO_eq_fastLTOFrob`.
2. **Banachiewicz block inversion and rank-one inverse downdates**: $2 \times 2$ block matrix
   inversion `banachiewicz_inv_fromBlocks`, arbitrary-index `(ℓ, j)` rank-one inverse downdate
   `inv_sub_rankOne_eq_dropRowCol_inv` (expressed via `Matrix.pinv` and `Function.Bijective` on
   `dropRowCol H ℓ j` since `{k : Fin s // k ≠ ℓ}` and `{k : Fin s // k ≠ j}` are distinct
   subtypes when `ℓ ≠ j`), minor invertibility characterization
   `isUnit_dropRowCol_iff_inv_apply_ne_zero`, diagonal specializations
   `isUnit_dropRowCol_self_iff_inv_apply_ne_zero` and `inv_sub_rankOne_diag`, and the last-index
   specialization `inv_sub_rankOne_last`.
3. **Replicate rank-one downdate, oblique projection, and LPO/LTO equivalences**: replicate update
   `genNystromLeavePair_eq_sub_rankOne`, oblique projection `obliqueProj` and its idempotence and
   range-preservation properties (`obliqueProj_mul_self`,
   `obliqueProj_mul_right_sketch_of_mulVec_injective`, `sub_obliqueProj_mulVec_sketch_col`),
   scalar residual evaluation `conjTranspose_sketch_mul_sub_genNystromLeavePair_mul_sketch`, and
   the main LPO/LTO equivalences `naiveLPO_eq_fastLPO`, `naiveLPO_eq_fastLPOFrob`,
   `naiveLPO_eq_fastLPO_of_isUnit_dropRowCol`, `naiveLTO_eq_fastLTO`, `naiveLTO_eq_fastLTOFrob`,
   and `naiveLTO_eq_fastLTO_of_isUnit_dropRowCol`.
4. **Constructive disproof witnesses for Section 3.1 source discrepancies**:
   `exists_invertible_naiveLTO_ne_fastLTO_and_naiveLPO_ne_fastLPO` and
   `exists_invertible_diag_nonzero_naiveLPO_ne_fastLPO`.

## Main declarations

- `Papers.arxiv_2601_11493.genNystromLeavePair`,
  `Papers.arxiv_2601_11493.naiveLPO`, `Papers.arxiv_2601_11493.naiveLTO`,
  `Papers.arxiv_2601_11493.fastLPO`, `Papers.arxiv_2601_11493.fastLPOFrob`,
  `Papers.arxiv_2601_11493.fastLTO`, `Papers.arxiv_2601_11493.fastLTOFrob`.
- `Papers.arxiv_2601_11493.banachiewicz_inv_fromBlocks`,
  `Papers.arxiv_2601_11493.inv_sub_rankOne_eq_dropRowCol_inv`,
  `Papers.arxiv_2601_11493.isUnit_dropRowCol_iff_inv_apply_ne_zero`,
  `Papers.arxiv_2601_11493.isUnit_dropRowCol_self_iff_inv_apply_ne_zero`,
  `Papers.arxiv_2601_11493.inv_sub_rankOne_diag`,
  `Papers.arxiv_2601_11493.inv_sub_rankOne_last`.
- `Papers.arxiv_2601_11493.genNystromLeavePair_eq_sub_rankOne`,
  `Papers.arxiv_2601_11493.obliqueProj`, `Papers.arxiv_2601_11493.obliqueProj_mul_self`,
  `Papers.arxiv_2601_11493.obliqueProj_mul_right_sketch_of_mulVec_injective`,
  `Papers.arxiv_2601_11493.sub_obliqueProj_mulVec_sketch_col`,
  `Papers.arxiv_2601_11493.conjTranspose_sketch_mul_sub_genNystromLeavePair_mul_sketch`,
  `Papers.arxiv_2601_11493.naiveLPO_eq_fastLPO`,
  `Papers.arxiv_2601_11493.naiveLPO_eq_fastLPOFrob`,
  `Papers.arxiv_2601_11493.naiveLPO_eq_fastLPO_of_isUnit_dropRowCol`,
  `Papers.arxiv_2601_11493.naiveLTO_eq_fastLTO`,
  `Papers.arxiv_2601_11493.naiveLTO_eq_fastLTOFrob`,
  `Papers.arxiv_2601_11493.naiveLTO_eq_fastLTO_of_isUnit_dropRowCol`.
- `Papers.arxiv_2601_11493.exists_invertible_naiveLTO_ne_fastLTO_and_naiveLPO_ne_fastLPO`,
  `Papers.arxiv_2601_11493.exists_invertible_diag_nonzero_naiveLPO_ne_fastLPO`.

## Source correspondence

Corresponds to `main_r.tex` (`arXiv:2601.11493v1`), Section 3.1:
- Leave-pair-out approximation: `genNystromLeavePair`, `genNystromLeavePair_def`,
  `genNystromLeavePair_zero`, `genNystromLeavePair_conjTranspose`.
- Eqs. (3.1) `\label{eq:NaiveLPO}` and (3.2) `\label{eq:NaiveLTO}`: `naiveLPO`, `naiveLPO_def`,
  `naiveLPO_zero`, `naiveLPO_nonneg`, `naiveLTO`, `naiveLTO_def`, `naiveLTO_zero`,
  `naiveLTO_nonneg`.
- Eqs. (3.3) `\label{eq:replicateLPO}` and (3.13) `\label{eq:replicateLTO}`: `fastLPO`,
  `fastLPO_def`, `fastLPO_zero`, `fastLPO_nonneg`, `fastLPOFrob`, `fastLPOFrob_def`,
  `fastLPOFrob_zero`, `fastLPOFrob_nonneg`, `fastLPO_eq_fastLPOFrob`, `fastLTO`, `fastLTO_def`,
  `fastLTO_zero`, `fastLTO_nonneg`, `fastLTOFrob`, `fastLTOFrob_def`, `fastLTOFrob_zero`,
  `fastLTOFrob_nonneg`, `fastLTO_eq_fastLTOFrob`.
- Eq. (3.5) `\label{eq:Inversion-pairs}`: `banachiewicz_inv_fromBlocks`.
- Eq. (3.6) `\label{eq:finalInversion-pairs}` and arbitrary-index generalization:
  `inv_sub_rankOne_eq_dropRowCol_inv`, `isUnit_dropRowCol_iff_inv_apply_ne_zero`,
  `isUnit_dropRowCol_self_iff_inv_apply_ne_zero`, `inv_sub_rankOne_diag`,
  `inv_sub_rankOne_last`.
- Eq. (3.8) `\label{eq:Xrs-pairs}`: `genNystromLeavePair_eq_sub_rankOne`.
- Eqs. (3.9) `\label{eq:replicateFirst}`, (3.10) `\label{eq:replicateSecond}`, and oblique
  projection: `obliqueProj`, `obliqueProj_def`, `obliqueProj_mul_self`,
  `obliqueProj_mul_right_sketch_of_mulVec_injective`, `sub_obliqueProj_mulVec_sketch_col`,
  `conjTranspose_sketch_mul_sub_genNystromLeavePair_mul_sketch`.
- Main LPO and LTO replicate identities (repaired with minor-invertibility hypotheses):
  `naiveLPO_eq_fastLPO`, `naiveLPO_eq_fastLPOFrob`, `naiveLPO_eq_fastLPO_of_isUnit_dropRowCol`,
  `naiveLTO_eq_fastLTO`, `naiveLTO_eq_fastLTOFrob`, `naiveLTO_eq_fastLTO_of_isUnit_dropRowCol`.

## Formalization Notes

Two hypothesis omissions in Section 3.1 (`arXiv:2601.11493v1`) are documented and disproved
constructively under standard Lean axioms:
1. In Section 3.1 (paragraphs `\label{subsec:pairs}` and `\label{subsec:twins}`, Eqs. (3.3),
   (3.5), (3.6), and (3.13): `\label{eq:replicateLPO}`, and `\label{eq:replicateLTO}`), the
   source assumes only that
   the square core matrix `H = Φᴴ * A * Ω` is invertible (`IsUnit H`), and applies Banachiewicz
   inversion to the `(s - 1) × (s - 1)` submatrices `dropRowCol H ℓ j` without assuming that
   those submatrices are invertible (equivalently, `(H⁻¹) j ℓ ≠ 0`). When `H` is invertible but
   some diagonal entry `(H⁻¹) j j = 0`, `dropRowCol H j j` is singular and both `naiveLTO = fastLTO`
   and `naiveLPO = fastLPO` fail, even when `A` is symmetric and invertible with `Ω = Φ = I₂`
   (witnessed by `exists_invertible_naiveLTO_ne_fastLTO_and_naiveLPO_ne_fastLPO`).
2. Even when `H` is invertible and all diagonal entries `(H⁻¹) j j` are nonzero (so
   `naiveLTO = fastLTO` holds), `naiveLPO = fastLPO` still fails if an off-diagonal entry
   `(H⁻¹) j ℓ = 0` (`j ≠ ℓ`), because `dropRowCol H ℓ j` is then singular (witnessed on `Fin 2`
   by `exists_invertible_diag_nonzero_naiveLPO_ne_fastLPO`). Requiring `(H⁻¹) j ℓ ≠ 0` for all
   `j, ℓ` (equivalently, invertibility of every submatrix `dropRowCol H ℓ j`) restores exact
   equality (`naiveLPO_eq_fastLPO`, `naiveLPO_eq_fastLPO_of_isUnit_dropRowCol`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2601_11493

/-! ### 1. Leave-Pair-Out (LPO) and Leave-Twins-Out (LTO) definitions -/

section LPOAndLTODefs

/-- The **leave-pair-out generalized Nyström approximation** obtained by removing right sample
vector `j` from `Ω` and left sample vector `ℓ` from `Φ`. -/
noncomputable def genNystromLeavePair {m n : Type*} {r s : ℕ} {R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n]
    (A : Matrix m n R) (Ω : Matrix n (Fin s) R) (Φ : Matrix m (Fin r) R)
    (ℓ : Fin r) (j : Fin s) : Matrix m n R :=
  Matrix.genNystromApprox A (dropCol Ω j) (dropCol Φ ℓ)

/-- Definitional expansion of `genNystromLeavePair`. -/
theorem genNystromLeavePair_def {m n : Type*} {r s : ℕ} {R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n]
    (A : Matrix m n R) (Ω : Matrix n (Fin s) R) (Φ : Matrix m (Fin r) R)
    (ℓ : Fin r) (j : Fin s) :
    genNystromLeavePair A Ω Φ ℓ j =
      Matrix.genNystromApprox A (dropCol Ω j) (dropCol Φ ℓ) := rfl

/-- The leave-pair-out generalized Nyström approximation of the zero matrix is zero. -/
@[simp, grind =] theorem genNystromLeavePair_zero {m n : Type*} {r s : ℕ} {R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n]
    (Ω : Matrix n (Fin s) R) (Φ : Matrix m (Fin r) R) (ℓ : Fin r) (j : Fin s) :
    genNystromLeavePair (0 : Matrix m n R) Ω Φ ℓ j = 0 := by
  rw [genNystromLeavePair_def, Matrix.genNystromApprox_zero]

/-- Conjugate transposition intertwines `genNystromLeavePair` by swapping the sketch matrices and
left-out indices: `(genNystromLeavePair A Ω Φ ℓ j)ᴴ = genNystromLeavePair Aᴴ Φ Ω j ℓ`. -/
theorem genNystromLeavePair_conjTranspose {m n : Type*} {r s : ℕ} {R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n]
    (A : Matrix m n R) (Ω : Matrix n (Fin s) R) (Φ : Matrix m (Fin r) R)
    (ℓ : Fin r) (j : Fin s) :
    (genNystromLeavePair A Ω Φ ℓ j)ᴴ = genNystromLeavePair Aᴴ Φ Ω j ℓ := by
  rw [genNystromLeavePair_def, genNystromLeavePair_def, Matrix.genNystromApprox_conjTranspose]

/-- The **naive Leave-Pair-Out (LPO) error estimator** for generalized Nyström:
`s⁻¹ * √(∑ j, ∑ ℓ, ‖φ_ℓ^* (A - genNystromLeavePair A Ω Φ ℓ j) ω_j‖ ^ 2)`. -/
noncomputable def naiveLPO {m n : Type*} {s : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (Ω : Matrix n (Fin s) 𝕜) (Φ : Matrix m (Fin s) 𝕜) : ℝ :=
  (s : ℝ)⁻¹ * Real.sqrt (∑ j : Fin s, ∑ ℓ : Fin s,
    ‖(star (fun i ↦ Φ i ℓ)) ⬝ᵥ
      ((A - genNystromLeavePair A Ω Φ ℓ j) *ᵥ (fun k ↦ Ω k j))‖ ^ 2)

/-- Definitional expansion of `naiveLPO`. -/
theorem naiveLPO_def {m n : Type*} {s : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (Ω : Matrix n (Fin s) 𝕜) (Φ : Matrix m (Fin s) 𝕜) :
    naiveLPO A Ω Φ =
      (s : ℝ)⁻¹ * Real.sqrt (∑ j : Fin s, ∑ ℓ : Fin s,
        ‖(star (fun i ↦ Φ i ℓ)) ⬝ᵥ
          ((A - genNystromLeavePair A Ω Φ ℓ j) *ᵥ (fun k ↦ Ω k j))‖ ^ 2) := rfl

/-- The naive LPO estimator vanishes on the zero matrix. -/
@[simp, grind =] theorem naiveLPO_zero {m n : Type*} {s : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] [Fintype m] [Fintype n]
    (Ω : Matrix n (Fin s) 𝕜) (Φ : Matrix m (Fin s) 𝕜) :
    naiveLPO (0 : Matrix m n 𝕜) Ω Φ = 0 := by
  rw [naiveLPO_def]
  simp

/-- `naiveLPO` is always nonnegative. -/
theorem naiveLPO_nonneg {m n : Type*} {s : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (Ω : Matrix n (Fin s) 𝕜) (Φ : Matrix m (Fin s) 𝕜) :
    0 ≤ naiveLPO A Ω Φ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg s)) (Real.sqrt_nonneg _)

/-- The **naive Leave-Twins-Out (LTO) error estimator** for generalized Nyström:
`√(s⁻¹ * ∑ j, ‖φ_j^* (A - genNystromLeavePair A Ω Φ j j) ω_j‖ ^ 2)`. -/
noncomputable def naiveLTO {m n : Type*} {s : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (Ω : Matrix n (Fin s) 𝕜) (Φ : Matrix m (Fin s) 𝕜) : ℝ :=
  Real.sqrt ((s : ℝ)⁻¹ * ∑ j : Fin s,
    ‖(star (fun i ↦ Φ i j)) ⬝ᵥ
      ((A - genNystromLeavePair A Ω Φ j j) *ᵥ (fun k ↦ Ω k j))‖ ^ 2)

/-- Definitional expansion of `naiveLTO`. -/
theorem naiveLTO_def {m n : Type*} {s : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (Ω : Matrix n (Fin s) 𝕜) (Φ : Matrix m (Fin s) 𝕜) :
    naiveLTO A Ω Φ =
      Real.sqrt ((s : ℝ)⁻¹ * ∑ j : Fin s,
        ‖(star (fun i ↦ Φ i j)) ⬝ᵥ
          ((A - genNystromLeavePair A Ω Φ j j) *ᵥ (fun k ↦ Ω k j))‖ ^ 2) := rfl

/-- The naive LTO estimator vanishes on the zero matrix. -/
@[simp, grind =] theorem naiveLTO_zero {m n : Type*} {s : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] [Fintype m] [Fintype n]
    (Ω : Matrix n (Fin s) 𝕜) (Φ : Matrix m (Fin s) 𝕜) :
    naiveLTO (0 : Matrix m n 𝕜) Ω Φ = 0 := by
  rw [naiveLTO_def]
  simp

/-- `naiveLTO` is always nonnegative. -/
theorem naiveLTO_nonneg {m n : Type*} {s : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (Ω : Matrix n (Fin s) 𝕜) (Φ : Matrix m (Fin s) 𝕜) :
    0 ≤ naiveLTO A Ω Φ :=
  Real.sqrt_nonneg _

private lemma matrix_inv_zero_fin {s : ℕ} {𝕜 : Type*} [Field 𝕜] :
    ((0 : Matrix (Fin s) (Fin s) 𝕜)⁻¹) = 0 := by
  cases s with
  | zero => ext i; exact Fin.elim0 i
  | succ k =>
      refine Matrix.nonsing_inv_apply_not_isUnit _ ?_
      rw [Matrix.det_zero]
      exact not_isUnit_zero

/-- The **fast Leave-Pair-Out (LPO) error formula** evaluated from the entrywise reciprocals
of `H⁻¹`: `s⁻¹ * √(∑ j, ∑ ℓ, ‖((H⁻¹) j ℓ)⁻¹‖ ^ 2)`. -/
noncomputable def fastLPO {s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin s) (Fin s) 𝕜) : ℝ :=
  (s : ℝ)⁻¹ * Real.sqrt (∑ j : Fin s, ∑ ℓ : Fin s, ‖((H⁻¹) j ℓ)⁻¹‖ ^ 2)

/-- Definitional expansion of `fastLPO`. -/
theorem fastLPO_def {s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin s) (Fin s) 𝕜) :
    fastLPO H =
      (s : ℝ)⁻¹ * Real.sqrt (∑ j : Fin s, ∑ ℓ : Fin s, ‖((H⁻¹) j ℓ)⁻¹‖ ^ 2) := rfl

/-- The fast LPO formula vanishes on the zero matrix. -/
@[simp, grind =] theorem fastLPO_zero {s : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    fastLPO (0 : Matrix (Fin s) (Fin s) 𝕜) = 0 := by
  rw [fastLPO_def, matrix_inv_zero_fin]
  simp

/-- `fastLPO` is always nonnegative. -/
theorem fastLPO_nonneg {s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin s) (Fin s) 𝕜) :
    0 ≤ fastLPO H :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg s)) (Real.sqrt_nonneg _)

/-- The **Frobenius-norm fast Leave-Pair-Out (LPO) formula**:
`s⁻¹ * ‖Matrix.of (fun j ℓ ↦ ((H⁻¹) j ℓ)⁻¹)‖_F`. -/
noncomputable def fastLPOFrob {s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin s) (Fin s) 𝕜) : ℝ :=
  open scoped Matrix.Norms.Frobenius in
  (s : ℝ)⁻¹ * ‖Matrix.of (fun j ℓ : Fin s ↦ ((H⁻¹) j ℓ)⁻¹)‖

/-- Definitional expansion of `fastLPOFrob`. -/
theorem fastLPOFrob_def {s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin s) (Fin s) 𝕜) :
    fastLPOFrob H =
      (open scoped Matrix.Norms.Frobenius in
        (s : ℝ)⁻¹ * ‖Matrix.of (fun j ℓ : Fin s ↦ ((H⁻¹) j ℓ)⁻¹)‖) := rfl

/-- The Frobenius-norm fast LPO formula vanishes on the zero matrix. -/
@[simp, grind =] theorem fastLPOFrob_zero {s : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    fastLPOFrob (0 : Matrix (Fin s) (Fin s) 𝕜) = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [fastLPOFrob_def, matrix_inv_zero_fin]
  have hzero : Matrix.of (fun j ℓ : Fin s ↦ (((0 : Matrix (Fin s) (Fin s) 𝕜) j ℓ)⁻¹)) = 0 := by
    ext j ℓ; simp
  rw [hzero, norm_zero, mul_zero]

/-- `fastLPOFrob` is always nonnegative. -/
theorem fastLPOFrob_nonneg {s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin s) (Fin s) 𝕜) :
    0 ≤ fastLPOFrob H := by
  open scoped Matrix.Norms.Frobenius in
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg s)) (norm_nonneg _)

/-- Equivalence between the entrywise-sum and Frobenius-norm forms of the fast LPO formula. -/
theorem fastLPO_eq_fastLPOFrob {s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin s) (Fin s) 𝕜) :
    fastLPO H = fastLPOFrob H := by
  open scoped Matrix.Norms.Frobenius in
  rw [fastLPO_def, fastLPOFrob_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Matrix.of_apply]

/-- The **fast Leave-Twins-Out (LTO) error formula** evaluated from the diagonal reciprocals
of `H⁻¹`: `√(s⁻¹ * ∑ j, ‖((H⁻¹) j j)⁻¹‖ ^ 2)`. -/
noncomputable def fastLTO {s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin s) (Fin s) 𝕜) : ℝ :=
  Real.sqrt ((s : ℝ)⁻¹ * ∑ j : Fin s, ‖((H⁻¹) j j)⁻¹‖ ^ 2)

/-- Definitional expansion of `fastLTO`. -/
theorem fastLTO_def {s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin s) (Fin s) 𝕜) :
    fastLTO H = Real.sqrt ((s : ℝ)⁻¹ * ∑ j : Fin s, ‖((H⁻¹) j j)⁻¹‖ ^ 2) := rfl

/-- The fast LTO formula vanishes on the zero matrix. -/
@[simp, grind =] theorem fastLTO_zero {s : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    fastLTO (0 : Matrix (Fin s) (Fin s) 𝕜) = 0 := by
  rw [fastLTO_def, matrix_inv_zero_fin]
  simp

/-- `fastLTO` is always nonnegative. -/
theorem fastLTO_nonneg {s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin s) (Fin s) 𝕜) :
    0 ≤ fastLTO H :=
  Real.sqrt_nonneg _

/-- The **Frobenius-norm fast Leave-Twins-Out (LTO) formula**:
`√(s⁻¹) * ‖Matrix.diagonal (fun j ↦ ((H⁻¹) j j)⁻¹)‖_F`. -/
noncomputable def fastLTOFrob {s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin s) (Fin s) 𝕜) : ℝ :=
  open scoped Matrix.Norms.Frobenius in
  Real.sqrt ((s : ℝ)⁻¹) * ‖Matrix.diagonal (fun j : Fin s ↦ ((H⁻¹) j j)⁻¹)‖

/-- Definitional expansion of `fastLTOFrob`. -/
theorem fastLTOFrob_def {s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin s) (Fin s) 𝕜) :
    fastLTOFrob H =
      (open scoped Matrix.Norms.Frobenius in
        Real.sqrt ((s : ℝ)⁻¹) * ‖Matrix.diagonal (fun j : Fin s ↦ ((H⁻¹) j j)⁻¹)‖) := rfl

/-- The Frobenius-norm fast LTO formula vanishes on the zero matrix. -/
@[simp, grind =] theorem fastLTOFrob_zero {s : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    fastLTOFrob (0 : Matrix (Fin s) (Fin s) 𝕜) = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [fastLTOFrob_def, matrix_inv_zero_fin]
  have hzero : Matrix.diagonal (fun j : Fin s ↦ (((0 : Matrix (Fin s) (Fin s) 𝕜) j j)⁻¹)) = 0 := by
    ext j ℓ; simp
  rw [hzero, norm_zero, mul_zero]

/-- `fastLTOFrob` is always nonnegative. -/
theorem fastLTOFrob_nonneg {s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin s) (Fin s) 𝕜) :
    0 ≤ fastLTOFrob H := by
  open scoped Matrix.Norms.Frobenius in
  exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

/-- Equivalence between the entrywise-sum and Frobenius-norm forms of the fast LTO formula. -/
theorem fastLTO_eq_fastLTOFrob {s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (H : Matrix (Fin s) (Fin s) 𝕜) :
    fastLTO H = fastLTOFrob H := by
  open scoped Matrix.Norms.Frobenius in
  rw [fastLTO_def, fastLTOFrob_def,
    Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg s)),
    Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro ℓ _ hℓ
    simp [hℓ.symm]
  · intro h; exact absurd (Finset.mem_univ j) h

end LPOAndLTODefs

/-! ### 2. Banachiewicz block inversion and rank-one inverse downdates -/

section BlockInversionAndDowndates

/-- **Banachiewicz $2 \times 2$ block matrix inversion formula.** For a block matrix
`Matrix.fromBlocks H₁₁ H₁₂ H₂₁ H₂₂` with `IsUnit H₁₁` and invertible Schur complement
`S := H₂₂ - H₂₁ * H₁₁⁻¹ * H₁₂`, the full block matrix is a unit and its inverse is given by
the standard block-LDU inverse formula. -/
theorem banachiewicz_inv_fromBlocks {p q 𝕜 : Type*} [CommRing 𝕜]
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (H₁₁ : Matrix p p 𝕜) (H₁₂ : Matrix p q 𝕜) (H₂₁ : Matrix q p 𝕜) (H₂₂ : Matrix q q 𝕜)
    (h₁₁ : IsUnit H₁₁) (hS : IsUnit (H₂₂ - H₂₁ * H₁₁⁻¹ * H₁₂)) :
    let S := H₂₂ - H₂₁ * H₁₁⁻¹ * H₁₂
    IsUnit (Matrix.fromBlocks H₁₁ H₁₂ H₂₁ H₂₂) ∧
      (Matrix.fromBlocks H₁₁ H₁₂ H₂₁ H₂₂)⁻¹ =
        Matrix.fromBlocks
          (H₁₁⁻¹ + H₁₁⁻¹ * H₁₂ * S⁻¹ * H₂₁ * H₁₁⁻¹)
          (-H₁₁⁻¹ * H₁₂ * S⁻¹)
          (-S⁻¹ * H₂₁ * H₁₁⁻¹)
          S⁻¹ := by
  intro S
  have hdet₁ : IsUnit H₁₁.det := (Matrix.isUnit_iff_isUnit_det H₁₁).mp h₁₁
  have hdetS : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have h11_mul : H₁₁ * H₁₁⁻¹ = 1 := Matrix.mul_nonsing_inv H₁₁ hdet₁
  have hS_mul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdetS
  let H := Matrix.fromBlocks H₁₁ H₁₂ H₂₁ H₂₂
  let B := Matrix.fromBlocks
    (H₁₁⁻¹ + H₁₁⁻¹ * H₁₂ * S⁻¹ * H₂₁ * H₁₁⁻¹)
    (-H₁₁⁻¹ * H₁₂ * S⁻¹)
    (-S⁻¹ * H₂₁ * H₁₁⁻¹)
    S⁻¹
  have hHB : H * B = 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · calc H₁₁ * (H₁₁⁻¹ + H₁₁⁻¹ * H₁₂ * S⁻¹ * H₂₁ * H₁₁⁻¹) + H₁₂ * (-S⁻¹ * H₂₁ * H₁₁⁻¹)
          = H₁₁ * H₁₁⁻¹ + (H₁₁ * H₁₁⁻¹) * H₁₂ * S⁻¹ * H₂₁ * H₁₁⁻¹ -
              H₁₂ * S⁻¹ * H₂₁ * H₁₁⁻¹ := by
            simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
              sub_eq_add_neg]
        _ = 1 + H₁₂ * S⁻¹ * H₂₁ * H₁₁⁻¹ - H₁₂ * S⁻¹ * H₂₁ * H₁₁⁻¹ := by
            rw [h11_mul, Matrix.one_mul]
        _ = 1 := add_sub_cancel_right _ _
    · calc H₁₁ * (-H₁₁⁻¹ * H₁₂ * S⁻¹) + H₁₂ * S⁻¹
          = -((H₁₁ * H₁₁⁻¹) * H₁₂ * S⁻¹) + H₁₂ * S⁻¹ := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(H₁₂ * S⁻¹) + H₁₂ * S⁻¹ := by rw [h11_mul, Matrix.one_mul]
        _ = 0 := neg_add_cancel _
    · calc H₂₁ * (H₁₁⁻¹ + H₁₁⁻¹ * H₁₂ * S⁻¹ * H₂₁ * H₁₁⁻¹) + H₂₂ * (-S⁻¹ * H₂₁ * H₁₁⁻¹)
          = H₂₁ * H₁₁⁻¹ - (H₂₂ - H₂₁ * H₁₁⁻¹ * H₁₂) * S⁻¹ * H₂₁ * H₁₁⁻¹ := by
            simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
              Matrix.mul_assoc]
            abel
        _ = H₂₁ * H₁₁⁻¹ - (S * S⁻¹) * H₂₁ * H₁₁⁻¹ := rfl
        _ = H₂₁ * H₁₁⁻¹ - H₂₁ * H₁₁⁻¹ := by rw [hS_mul, Matrix.one_mul]
        _ = 0 := sub_self _
    · calc H₂₁ * (-H₁₁⁻¹ * H₁₂ * S⁻¹) + H₂₂ * S⁻¹
          = (H₂₂ - H₂₁ * H₁₁⁻¹ * H₁₂) * S⁻¹ := by
            simp only [Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
            abel
        _ = S * S⁻¹ := rfl
        _ = 1 := hS_mul
  have hdet_prod : H.det * B.det = 1 := by rw [← Matrix.det_mul, hHB, Matrix.det_one]
  have hH_det : IsUnit H.det := IsUnit.of_mul_eq_one B.det (mul_comm H.det B.det ▸ hdet_prod)
  exact ⟨(Matrix.isUnit_iff_isUnit_det H).mpr hH_det, Matrix.inv_eq_right_inv hHB⟩

private lemma dropRowCol_invCandidate_spec {s : ℕ} {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    {H : Matrix (Fin s) (Fin s) 𝕜} (hH : IsUnit H) {ℓ j : Fin s} (hjℓ : (H⁻¹) j ℓ ≠ 0) :
    let P : Matrix (Fin s) (Fin s) 𝕜 :=
      H⁻¹ - ((H⁻¹) j ℓ)⁻¹ • (H⁻¹ * Matrix.single ℓ j 1 * H⁻¹)
    let G : Matrix {k : Fin s // k ≠ j} {k : Fin s // k ≠ ℓ} 𝕜 :=
      (colMask 𝕜 j)ᴴ * P * colMask 𝕜 ℓ
    colMask 𝕜 j * G * (colMask 𝕜 ℓ)ᴴ = P ∧
      dropRowCol H ℓ j * G = 1 ∧
      G * dropRowCol H ℓ j = 1 := by
  intro P G
  let Mⱼ : Matrix (Fin s) {k : Fin s // k ≠ j} 𝕜 := colMask 𝕜 j
  let Mₗ : Matrix (Fin s) {k : Fin s // k ≠ ℓ} 𝕜 := colMask 𝕜 ℓ
  let H_sub : Matrix {k : Fin s // k ≠ ℓ} {k : Fin s // k ≠ j} 𝕜 := dropRowCol H ℓ j
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hHH_inv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hdet
  have hH_invH : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hdet
  have hR₁_apply : ∀ a b : Fin s,
      (H⁻¹ * Matrix.single ℓ j (1 : 𝕜) * H⁻¹) a b = (H⁻¹) a ℓ * (H⁻¹) j b := fun a b ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Finset.sum_eq_single ℓ]
      · simp
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ ℓ) h
    · intro y _ hy
      have h0 : (H⁻¹ * Matrix.single ℓ j (1 : 𝕜)) a y = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun x _ ↦ by simp [hy.symm]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hP_row : ∀ b : Fin s, P j b = 0 := fun b ↦ by
    simp only [P, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hR₁_apply, inv_mul_cancel_left₀ hjℓ, sub_self]
  have hP_col : ∀ a : Fin s, P a ℓ = 0 := fun a ↦ by
    simp only [P, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hR₁_apply, mul_comm ((H⁻¹) a ℓ) ((H⁻¹) j ℓ), inv_mul_cancel_left₀ hjℓ, sub_self]
  have hsingle_P : Matrix.single j j (1 : 𝕜) * P = 0 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    by_cases ha : a = j
    · subst ha
      rw [Finset.sum_eq_single a]
      · simp [hP_row b]
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    · exact Finset.sum_eq_zero fun x _ ↦ by simp [Ne.symm ha]
  have hP_single : P * Matrix.single ℓ ℓ (1 : 𝕜) = 0 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    by_cases hb : b = ℓ
    · subst hb
      rw [Finset.sum_eq_single b]
      · simp [hP_col a]
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ b) h
    · exact Finset.sum_eq_zero fun x _ ↦ by simp [Ne.symm hb]
  have hMG : Mⱼ * G * Mₗᴴ = P := by
    calc Mⱼ * (Mⱼᴴ * P * Mₗ) * Mₗᴴ
        = (Mⱼ * Mⱼᴴ) * P * (Mₗ * Mₗᴴ) := by simp only [Matrix.mul_assoc]
      _ = (1 - Matrix.single j j 1) * P * (1 - Matrix.single ℓ ℓ 1) := by
            rw [colMask_mul_conjTranspose_colMask, colMask_mul_conjTranspose_colMask]
      _ = (P - Matrix.single j j 1 * P) * (1 - Matrix.single ℓ ℓ 1) := by
            rw [Matrix.sub_mul, Matrix.one_mul]
      _ = P - P * Matrix.single ℓ ℓ 1 := by
            rw [hsingle_P, sub_zero, Matrix.mul_sub, Matrix.mul_one]
      _ = P := by rw [hP_single, sub_zero]
  have hHsub_eq : H_sub = Mₗᴴ * H * Mⱼ :=
    (conjTranspose_colMask_mul_mul_colMask 𝕜 H ℓ j).symm
  have hMₗ_single : Mₗᴴ * Matrix.single ℓ j (1 : 𝕜) = 0 := by
    ext a' b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxℓ : x = ℓ
    · subst hxℓ; simp [Mₗ, Ne.symm a'.2]
    · simp [Ne.symm hxℓ]
  have hsingle_Mⱼ : Matrix.single ℓ j (1 : 𝕜) * Mⱼ = 0 := by
    ext a b'
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hyj : y = j
    · subst hyj; simp [Mⱼ, Ne.symm b'.2]
    · simp [Ne.symm hyj]
  have hMHP : Mₗᴴ * (H * P) = Mₗᴴ := by
    have hHP : H * P = 1 - ((H⁻¹) j ℓ)⁻¹ • (Matrix.single ℓ j 1 * H⁻¹) := by
      calc H * (H⁻¹ - ((H⁻¹) j ℓ)⁻¹ • (H⁻¹ * Matrix.single ℓ j 1 * H⁻¹))
          = H * H⁻¹ - ((H⁻¹) j ℓ)⁻¹ • ((H * H⁻¹) * Matrix.single ℓ j 1 * H⁻¹) := by
              simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
        _ = 1 - ((H⁻¹) j ℓ)⁻¹ • (Matrix.single ℓ j 1 * H⁻¹) := by
              rw [hHH_inv, Matrix.one_mul]
    rw [hHP, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      hMₗ_single, Matrix.zero_mul, smul_zero, sub_zero]
  have hPHM : (P * H) * Mⱼ = Mⱼ := by
    have hPH : P * H = 1 - ((H⁻¹) j ℓ)⁻¹ • (H⁻¹ * Matrix.single ℓ j 1) := by
      calc (H⁻¹ - ((H⁻¹) j ℓ)⁻¹ • (H⁻¹ * Matrix.single ℓ j 1 * H⁻¹)) * H
          = H⁻¹ * H - ((H⁻¹) j ℓ)⁻¹ • (H⁻¹ * Matrix.single ℓ j 1 * (H⁻¹ * H)) := by
              simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = 1 - ((H⁻¹) j ℓ)⁻¹ • (H⁻¹ * Matrix.single ℓ j 1) := by
              rw [hH_invH, Matrix.mul_one]
    rw [hPH, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
      hsingle_Mⱼ, Matrix.mul_zero, smul_zero, sub_zero]
  have hG_eq : G = Mⱼᴴ * P * Mₗ := rfl
  have hHG : H_sub * G = 1 := by
    calc H_sub * G
        = Mₗᴴ * (H * (Mⱼ * Mⱼᴴ) * P) * Mₗ := by
            rw [hHsub_eq, hG_eq]
            simp only [Matrix.mul_assoc]
      _ = Mₗᴴ * (H * (1 - Matrix.single j j 1) * P) * Mₗ := by
            rw [colMask_mul_conjTranspose_colMask]
      _ = Mₗᴴ * (H * P - H * (Matrix.single j j 1 * P)) * Mₗ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = Mₗᴴ * (H * P) * Mₗ := by rw [hsingle_P, Matrix.mul_zero, sub_zero]
      _ = Mₗᴴ * Mₗ := by rw [hMHP]
      _ = 1 := conjTranspose_colMask_mul_colMask 𝕜 ℓ
  have hGH : G * H_sub = 1 := by
    calc G * H_sub
        = Mⱼᴴ * (P * (Mₗ * Mₗᴴ) * H) * Mⱼ := by
            rw [hHsub_eq, hG_eq]
            simp only [Matrix.mul_assoc]
      _ = Mⱼᴴ * (P * (1 - Matrix.single ℓ ℓ 1) * H) * Mⱼ := by
            rw [colMask_mul_conjTranspose_colMask]
      _ = Mⱼᴴ * (P * H - (P * Matrix.single ℓ ℓ 1) * H) * Mⱼ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = Mⱼᴴ * ((P * H) * Mⱼ) := by rw [hP_single, Matrix.zero_mul, sub_zero, Matrix.mul_assoc]
      _ = Mⱼᴴ * Mⱼ := by rw [hPHM]
      _ = 1 := conjTranspose_colMask_mul_colMask 𝕜 j
  exact ⟨hMG, hHG, hGH⟩

/-- **Arbitrary-index `(ℓ, j)` rank-one inverse downdate formula.** If
`H : Matrix (Fin s) (Fin s) 𝕜` is a unit and `(H⁻¹) j ℓ ≠ 0`, then `dropRowCol H ℓ j` has
bijective `mulVec` action and `H⁻¹ - ((H⁻¹) j ℓ)⁻¹ • (H⁻¹ * Matrix.single ℓ j 1 * H⁻¹)`
equals `colMask 𝕜 j * (dropRowCol H ℓ j).pinv * (colMask 𝕜 ℓ)ᴴ`. -/
theorem inv_sub_rankOne_eq_dropRowCol_inv {s : ℕ} {𝕜 : Type*}
    [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜]
    {H : Matrix (Fin s) (Fin s) 𝕜} (hH : IsUnit H) {ℓ j : Fin s} (hjℓ : (H⁻¹) j ℓ ≠ 0) :
    Function.Bijective (dropRowCol H ℓ j).mulVec ∧
      H⁻¹ - ((H⁻¹) j ℓ)⁻¹ • (H⁻¹ * Matrix.single ℓ j 1 * H⁻¹) =
        colMask 𝕜 j * (dropRowCol H ℓ j).pinv * (colMask 𝕜 ℓ)ᴴ := by
  let P : Matrix (Fin s) (Fin s) 𝕜 :=
    H⁻¹ - ((H⁻¹) j ℓ)⁻¹ • (H⁻¹ * Matrix.single ℓ j 1 * H⁻¹)
  let G : Matrix {k : Fin s // k ≠ j} {k : Fin s // k ≠ ℓ} 𝕜 :=
    (colMask 𝕜 j)ᴴ * P * colMask 𝕜 ℓ
  obtain ⟨hMG, hHG, hGH⟩ := dropRowCol_invCandidate_spec hH hjℓ
  have hbij : Function.Bijective (dropRowCol H ℓ j).mulVec := by
    refine Function.bijective_iff_has_inverse.mpr ⟨G.mulVec, fun v ↦ ?_, fun w ↦ ?_⟩
    · rw [Matrix.mulVec_mulVec, hGH, Matrix.one_mulVec]
    · rw [Matrix.mulVec_mulVec, hHG, Matrix.one_mulVec]
  have hpinv : (dropRowCol H ℓ j).pinv = G := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [hHG, Matrix.one_mul]
    · rw [hGH, Matrix.one_mul]
    · rw [hHG]
      exact Matrix.isHermitian_one
    · rw [hGH]
      exact Matrix.isHermitian_one
  refine ⟨hbij, ?_⟩
  rw [hpinv]
  exact hMG.symm

/-- For an invertible square matrix `H : Matrix (Fin s) (Fin s) 𝕜`, the submatrix `dropRowCol H ℓ j`
has bijective `mulVec` action if and only if `(H⁻¹) j ℓ ≠ 0`. -/
theorem isUnit_dropRowCol_iff_inv_apply_ne_zero {s : ℕ} {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    {H : Matrix (Fin s) (Fin s) 𝕜} (hH : IsUnit H) (ℓ j : Fin s) :
    Function.Bijective (dropRowCol H ℓ j).mulVec ↔ (H⁻¹) j ℓ ≠ 0 := by
  refine ⟨fun hbij hjℓ ↦ ?_, fun hjℓ ↦ ?_⟩
  · have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
    have hHH_inv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hdet
    let v : Fin s → 𝕜 := fun b ↦ (H⁻¹) b ℓ
    let v' : {k : Fin s // k ≠ j} → 𝕜 := fun k ↦ v k.1
    have hMv : colMask 𝕜 j *ᵥ v' = v := by
      ext i
      rw [mulVec_colMask_apply]
      split_ifs with hi
      · rfl
      · push Not at hi
        subst hi
        exact hjℓ.symm
    have hHv : ∀ i : Fin s, (H *ᵥ v) i = if i = ℓ then 1 else 0 := fun i ↦ by
      rw [Matrix.mulVec, dotProduct]
      change (H * H⁻¹) i ℓ = if i = ℓ then 1 else 0
      rw [hHH_inv, Matrix.one_apply]
    have hsub_zero : dropRowCol H ℓ j *ᵥ v' = 0 := by
      ext a'
      rw [← conjTranspose_colMask_mul_mul_colMask 𝕜 H ℓ j, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hMv, conjTranspose_colMask_mulVec_apply, hHv a'.1]
      simp [a'.2]
    have hv'_zero : v' = 0 := hbij.1 (hsub_zero.trans (Matrix.mulVec_zero _).symm)
    have hv_zero : v = 0 := by
      rw [← hMv, hv'_zero, Matrix.mulVec_zero]
    have h1 : (H *ᵥ v) ℓ = 0 := by rw [hv_zero, Matrix.mulVec_zero, Pi.zero_apply]
    rw [hHv ℓ] at h1
    simp at h1
  · let P : Matrix (Fin s) (Fin s) 𝕜 :=
      H⁻¹ - ((H⁻¹) j ℓ)⁻¹ • (H⁻¹ * Matrix.single ℓ j 1 * H⁻¹)
    let G : Matrix {k : Fin s // k ≠ j} {k : Fin s // k ≠ ℓ} 𝕜 :=
      (colMask 𝕜 j)ᴴ * P * colMask 𝕜 ℓ
    obtain ⟨_, hHG, hGH⟩ := dropRowCol_invCandidate_spec hH hjℓ
    refine Function.bijective_iff_has_inverse.mpr ⟨G.mulVec, fun v ↦ ?_, fun w ↦ ?_⟩
    · rw [Matrix.mulVec_mulVec, hGH, Matrix.one_mulVec]
    · rw [Matrix.mulVec_mulVec, hHG, Matrix.one_mulVec]

/-- For an invertible square matrix `H : Matrix (Fin s) (Fin s) 𝕜`, the principal submatrix
`dropRowCol H j j` is a unit if and only if `(H⁻¹) j j ≠ 0`. -/
theorem isUnit_dropRowCol_self_iff_inv_apply_ne_zero {s : ℕ} {𝕜 : Type*}
    [Field 𝕜] [StarRing 𝕜]
    {H : Matrix (Fin s) (Fin s) 𝕜} (hH : IsUnit H) (j : Fin s) :
    IsUnit (dropRowCol H j j) ↔ (H⁻¹) j j ≠ 0 := by
  rw [← isUnit_dropRowCol_iff_inv_apply_ne_zero hH j j]
  refine ⟨fun hunit ↦ ?_, fun hbij ↦ ?_⟩
  · have hdet : IsUnit (dropRowCol H j j).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    refine Function.bijective_iff_has_inverse.mpr
      ⟨(dropRowCol H j j)⁻¹.mulVec, fun v ↦ ?_, fun w ↦ ?_⟩
    · rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · exact Matrix.mulVec_injective_iff_isUnit.mp hbij.1

/-- Diagonal specialization of `inv_sub_rankOne_eq_dropRowCol_inv`: if `IsUnit H` and
`(H⁻¹) j j ≠ 0`, then `IsUnit (dropRowCol H j j)` and
`H⁻¹ - ((H⁻¹) j j)⁻¹ • (H⁻¹ * Matrix.single j j 1 * H⁻¹)` equals
`colMask 𝕜 j * (dropRowCol H j j)⁻¹ * (colMask 𝕜 j)ᴴ`. -/
theorem inv_sub_rankOne_diag {s : ℕ} {𝕜 : Type*}
    [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜]
    {H : Matrix (Fin s) (Fin s) 𝕜} (hH : IsUnit H) {j : Fin s} (hjj : (H⁻¹) j j ≠ 0) :
    IsUnit (dropRowCol H j j) ∧
      H⁻¹ - ((H⁻¹) j j)⁻¹ • (H⁻¹ * Matrix.single j j 1 * H⁻¹) =
        colMask 𝕜 j * (dropRowCol H j j)⁻¹ * (colMask 𝕜 j)ᴴ := by
  obtain ⟨_, heq⟩ := inv_sub_rankOne_eq_dropRowCol_inv hH hjj
  have hunit : IsUnit (dropRowCol H j j) :=
    (isUnit_dropRowCol_self_iff_inv_apply_ne_zero hH j).mpr hjj
  rw [Matrix.IsUnit.pinv_eq_inv hunit] at heq
  exact ⟨hunit, heq⟩

/-- Last-index specialization of `inv_sub_rankOne_eq_dropRowCol_inv` to `s = r + 1` and
`ℓ = j = Fin.last r`. -/
theorem inv_sub_rankOne_last {r : ℕ} {𝕜 : Type*}
    [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜]
    {H : Matrix (Fin (r + 1)) (Fin (r + 1)) 𝕜} (hH : IsUnit H)
    (hlast : (H⁻¹) (Fin.last r) (Fin.last r) ≠ 0) :
    IsUnit (dropRowCol H (Fin.last r) (Fin.last r)) ∧
      H⁻¹ - ((H⁻¹) (Fin.last r) (Fin.last r))⁻¹ •
          (H⁻¹ * Matrix.single (Fin.last r) (Fin.last r) 1 * H⁻¹) =
        colMask 𝕜 (Fin.last r) * (dropRowCol H (Fin.last r) (Fin.last r))⁻¹ *
          (colMask 𝕜 (Fin.last r))ᴴ :=
  inv_sub_rankOne_diag hH hlast

end BlockInversionAndDowndates

/-! ### 3. Replicate rank-one downdate, oblique projection, and LPO/LTO equivalences -/

section ReplicateAndProjection

/-- **Rank-one downdate formula for leave-pair-out generalized Nyström replicates.** If
`H := Φᴴ * A * Ω` is a unit and `(H⁻¹) j ℓ ≠ 0`, then
`genNystromLeavePair A Ω Φ ℓ j` equals
`Matrix.genNystromApprox A Ω Φ - ((H⁻¹) j ℓ)⁻¹ • Matrix.vecMulVec (t ℓ) (star (z j))`
where `t a i := (A * Ω * H⁻¹) i a` and `z b k := (Aᴴ * Φ * (H⁻¹)ᴴ) k b`. -/
theorem genNystromLeavePair_eq_sub_rankOne {m n : Type*} {s : ℕ} {𝕜 : Type*}
    [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (Ω : Matrix n (Fin s) 𝕜) (Φ : Matrix m (Fin s) 𝕜)
    (hH : IsUnit (Φᴴ * A * Ω)) {ℓ j : Fin s} (hjℓ : ((Φᴴ * A * Ω)⁻¹) j ℓ ≠ 0) :
    let H := Φᴴ * A * Ω
    let t : Fin s → m → 𝕜 := fun a i ↦ (A * Ω * H⁻¹) i a
    let z : Fin s → n → 𝕜 := fun b k ↦ (Aᴴ * Φ * (H⁻¹)ᴴ) k b
    genNystromLeavePair A Ω Φ ℓ j =
      Matrix.genNystromApprox A Ω Φ - ((H⁻¹) j ℓ)⁻¹ • Matrix.vecMulVec (t ℓ) (star (z j)) := by
  intro H t z
  obtain ⟨_, hinv_sub⟩ := inv_sub_rankOne_eq_dropRowCol_inv hH hjℓ
  have hsub : (dropCol Φ ℓ)ᴴ * A * dropCol Ω j = dropRowCol H ℓ j :=
    (dropRowCol_conjTranspose_mul_mul Φ A Ω ℓ j).symm
  have hvec :
      (A * Ω) * (H⁻¹ * Matrix.single ℓ j 1 * H⁻¹) * (Φᴴ * A) =
        Matrix.vecMulVec (t ℓ) (star (z j)) := by
    ext i k
    have hconj : ∀ x : n, star (z j x) = (H⁻¹ * Φᴴ * A) j x := fun x ↦ by
      have hM : (Aᴴ * Φ * (H⁻¹)ᴴ)ᴴ = H⁻¹ * Φᴴ * A := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
          ← Matrix.mul_assoc]
      simpa [z, Matrix.conjTranspose_apply] using congr_fun₂ hM j x
    have hleft : (A * Ω * H⁻¹ * Matrix.single ℓ j (1 : 𝕜)) i j = t ℓ i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single ℓ]
      · simp [t]
      · intro a _ ha; simp [ha.symm]
      · intro h; exact absurd (Finset.mem_univ ℓ) h
    have hleft_ne : ∀ y : Fin s, y ≠ j →
        (A * Ω * H⁻¹ * Matrix.single ℓ j (1 : 𝕜)) i y = 0 := fun y hy ↦ by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun a _ ↦ by simp [hy.symm]
    have hassoc :
        (A * Ω) * (H⁻¹ * Matrix.single ℓ j (1 : 𝕜) * H⁻¹) * (Φᴴ * A) =
          (A * Ω * H⁻¹ * Matrix.single ℓ j (1 : 𝕜)) * (H⁻¹ * Φᴴ * A) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_apply]
    calc ∑ y : Fin s,
          (A * Ω * H⁻¹ * Matrix.single ℓ j (1 : 𝕜)) i y * (H⁻¹ * Φᴴ * A) y k
        = (A * Ω * H⁻¹ * Matrix.single ℓ j (1 : 𝕜)) i j * (H⁻¹ * Φᴴ * A) j k := by
            rw [Finset.sum_eq_single j]
            · intro y _ hy; rw [hleft_ne y hy, zero_mul]
            · intro h; exact absurd (Finset.mem_univ j) h
      _ = t ℓ i * star (z j k) := by rw [hleft, hconj k]
      _ = Matrix.vecMulVec (t ℓ) (star (z j)) i k := rfl
  calc genNystromLeavePair A Ω Φ ℓ j
      = Matrix.genNystromApprox A (dropCol Ω j) (dropCol Φ ℓ) :=
          genNystromLeavePair_def A Ω Φ ℓ j
    _ = (A * (Ω * colMask 𝕜 j)) * (dropRowCol H ℓ j).pinv * ((Φ * colMask 𝕜 ℓ)ᴴ * A) := by
          rw [Matrix.genNystromApprox_def, hsub, mul_colMask_eq_dropCol, mul_colMask_eq_dropCol]
    _ = (A * Ω) * (colMask 𝕜 j * (dropRowCol H ℓ j).pinv * (colMask 𝕜 ℓ)ᴴ) * (Φᴴ * A) := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = (A * Ω) * (H⁻¹ - ((H⁻¹) j ℓ)⁻¹ • (H⁻¹ * Matrix.single ℓ j 1 * H⁻¹)) * (Φᴴ * A) := by
          rw [← hinv_sub]
    _ = (A * Ω) * H⁻¹ * (Φᴴ * A) -
          ((H⁻¹) j ℓ)⁻¹ • ((A * Ω) * (H⁻¹ * Matrix.single ℓ j 1 * H⁻¹) * (Φᴴ * A)) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = (A * Ω) * H.pinv * (Φᴴ * A) -
          ((H⁻¹) j ℓ)⁻¹ • Matrix.vecMulVec (t ℓ) (star (z j)) := by
          rw [Matrix.IsUnit.pinv_eq_inv hH, hvec]
    _ = Matrix.genNystromApprox A Ω Φ -
          ((H⁻¹) j ℓ)⁻¹ • Matrix.vecMulVec (t ℓ) (star (z j)) := by
          rw [Matrix.genNystromApprox_def]

/-- The **oblique projection** `(A * Ω) * (Φᴴ * A * Ω)⁺ * Φᴴ` onto the range of `A * Ω` along
the nullspace of `Φᴴ`. -/
noncomputable def obliqueProj {m n : Type*} {r s : ℕ} {R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n]
    (A : Matrix m n R) (Ω : Matrix n (Fin s) R) (Φ : Matrix m (Fin r) R) : Matrix m m R :=
  (A * Ω) * (Φᴴ * A * Ω).pinv * Φᴴ

/-- Definitional expansion of `obliqueProj`. -/
theorem obliqueProj_def {m n : Type*} {r s : ℕ} {R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n]
    (A : Matrix m n R) (Ω : Matrix n (Fin s) R) (Φ : Matrix m (Fin r) R) :
    obliqueProj A Ω Φ = (A * Ω) * (Φᴴ * A * Ω).pinv * Φᴴ := rfl

/-- `obliqueProj A Ω Φ` is idempotent:
`obliqueProj A Ω Φ * obliqueProj A Ω Φ = obliqueProj A Ω Φ`. -/
theorem obliqueProj_mul_self {m n : Type*} {r s : ℕ} {R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n]
    (A : Matrix m n R) (Ω : Matrix n (Fin s) R) (Φ : Matrix m (Fin r) R) :
    obliqueProj A Ω Φ * obliqueProj A Ω Φ = obliqueProj A Ω Φ := by
  rw [obliqueProj_def]
  calc ((A * Ω) * (Φᴴ * A * Ω).pinv * Φᴴ) * ((A * Ω) * (Φᴴ * A * Ω).pinv * Φᴴ)
      = (A * Ω) * ((Φᴴ * A * Ω).pinv * (Φᴴ * A * Ω) * (Φᴴ * A * Ω).pinv) * Φᴴ := by
          simp only [Matrix.mul_assoc]
    _ = (A * Ω) * (Φᴴ * A * Ω).pinv * Φᴴ := by
          rw [Matrix.pinv_mul_self_mul_pinv]

/-- When `Φᴴ * A * Ω` has injective `mulVec` action, `obliqueProj A Ω Φ` acts as the identity on
`A * Ω`. -/
theorem obliqueProj_mul_right_sketch_of_mulVec_injective {m n : Type*} {r s : ℕ} {R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n]
    (A : Matrix m n R) (Ω : Matrix n (Fin s) R) (Φ : Matrix m (Fin r) R)
    (hH : Function.Injective (Φᴴ * A * Ω).mulVec) :
    obliqueProj A Ω Φ * (A * Ω) = A * Ω := by
  let H : Matrix (Fin r) (Fin s) R := Φᴴ * A * Ω
  have hH_unit : IsUnit (Hᴴ * H) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective H).mpr hH
  have hH_det : IsUnit (Hᴴ * H).det := (Matrix.isUnit_iff_isUnit_det _).mp hH_unit
  rw [obliqueProj_def, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Φᴴ A Ω,
    Matrix.pinv_eq_of_mulVec_injective hH, Matrix.mul_assoc (Hᴴ * H)⁻¹ Hᴴ H,
    Matrix.nonsing_inv_mul (Hᴴ * H) hH_det, Matrix.mul_one]

/-- When `Φᴴ * A * Ω` has injective `mulVec` action, `(1 - obliqueProj A Ω Φ)` annihilates every
column of `A * Ω`. -/
theorem sub_obliqueProj_mulVec_sketch_col {m n : Type*} {r s : ℕ} {R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n R) (Ω : Matrix n (Fin s) R) (Φ : Matrix m (Fin r) R)
    (hH : Function.Injective (Φᴴ * A * Ω).mulVec) (j : Fin s) :
    (1 - obliqueProj A Ω Φ) *ᵥ (fun i ↦ (A * Ω) i j) = 0 := by
  have hcol : (fun i ↦ (A * Ω) i j) = (A * Ω) *ᵥ Pi.single j 1 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hmul : obliqueProj A Ω Φ *ᵥ ((A * Ω) *ᵥ Pi.single j 1) = (A * Ω) *ᵥ Pi.single j 1 := by
    rw [Matrix.mulVec_mulVec, obliqueProj_mul_right_sketch_of_mulVec_injective A Ω Φ hH]
  rw [hcol, Matrix.sub_mulVec, Matrix.one_mulVec, hmul, sub_self]

/-- **Core scalar residual identity for LPO and LTO.** If `H := Φᴴ * A * Ω` is a unit and
`(H⁻¹) j ℓ ≠ 0`, then
`(star φ_ℓ) ⬝ᵥ ((A - genNystromLeavePair A Ω Φ ℓ j) *ᵥ ω_j) = ((H⁻¹) j ℓ)⁻¹`. -/
theorem conjTranspose_sketch_mul_sub_genNystromLeavePair_mul_sketch
    {m n : Type*} {s : ℕ} {𝕜 : Type*}
    [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (Ω : Matrix n (Fin s) 𝕜) (Φ : Matrix m (Fin s) 𝕜)
    (hH : IsUnit (Φᴴ * A * Ω)) {ℓ j : Fin s} (hjℓ : ((Φᴴ * A * Ω)⁻¹) j ℓ ≠ 0) :
    (star (fun i ↦ Φ i ℓ)) ⬝ᵥ
        ((A - genNystromLeavePair A Ω Φ ℓ j) *ᵥ (fun k ↦ Ω k j)) =
      (((Φᴴ * A * Ω)⁻¹) j ℓ)⁻¹ := by
  classical
  let H : Matrix (Fin s) (Fin s) 𝕜 := Φᴴ * A * Ω
  let t : Fin s → m → 𝕜 := fun a i ↦ (A * Ω * H⁻¹) i a
  let z : Fin s → n → 𝕜 := fun b k ↦ (Aᴴ * Φ * (H⁻¹)ᴴ) k b
  let φ : m → 𝕜 := fun i ↦ Φ i ℓ
  let ω : n → 𝕜 := fun k ↦ Ω k j
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hH_inj : Function.Injective H.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hH
  have hres₀ : (A - Matrix.genNystromApprox A Ω Φ) *ᵥ ω = 0 := by
    have hsplit : A - Matrix.genNystromApprox A Ω Φ = (1 - obliqueProj A Ω Φ) * A := by
      rw [Matrix.sub_mul, Matrix.one_mul, obliqueProj_def, Matrix.genNystromApprox_def]
      simp only [Matrix.mul_assoc]
    have hAω : A *ᵥ ω = fun i ↦ (A * Ω) i j := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, ω]
    rw [hsplit, ← Matrix.mulVec_mulVec, hAω]
    exact sub_obliqueProj_mulVec_sketch_col A Ω Φ hH_inj j
  have hz_dot : star (z j) ⬝ᵥ ω = 1 := by
    have hconj : ∀ k : n, star (z j k) = (H⁻¹ * Φᴴ * A) j k := fun k ↦ by
      have hM : (Aᴴ * Φ * (H⁻¹)ᴴ)ᴴ = H⁻¹ * Φᴴ * A := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
          ← Matrix.mul_assoc]
      simpa [z, Matrix.conjTranspose_apply] using congr_fun₂ hM j k
    rw [dotProduct]
    calc ∑ k : n, star (z j k) * ω k
        = ∑ k : n, (H⁻¹ * Φᴴ * A) j k * Ω k j :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hconj k]
      _ = (H⁻¹ * Φᴴ * A * Ω) j j := by rw [← Matrix.mul_apply]
      _ = (H⁻¹ * H) j j := by simp only [H, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul H hdet, Matrix.one_apply_eq]
  have hφ_dot : star φ ⬝ᵥ t ℓ = 1 := by
    rw [dotProduct]
    calc ∑ i : m, star (φ i) * t ℓ i
        = ∑ i : m, (Φᴴ) ℓ i * (A * Ω * H⁻¹) i ℓ := rfl
      _ = (Φᴴ * (A * Ω * H⁻¹)) ℓ ℓ := by rw [← Matrix.mul_apply]
      _ = (H * H⁻¹) ℓ ℓ := by simp only [H, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv H hdet, Matrix.one_apply_eq]
  have hvec_ω : Matrix.vecMulVec (t ℓ) (star (z j)) *ᵥ ω = t ℓ := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    calc ∑ k : n, (t ℓ i * star (z j k)) * ω k
        = t ℓ i * ∑ k : n, star (z j k) * ω k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = t ℓ i * 1 := by
            change t ℓ i * (star (z j) ⬝ᵥ ω) = t ℓ i * 1
            rw [hz_dot]
      _ = t ℓ i := mul_one _
  rw [genNystromLeavePair_eq_sub_rankOne A Ω Φ hH hjℓ, sub_sub_eq_add_sub,
    add_sub_right_comm, Matrix.add_mulVec, hres₀, zero_add, Matrix.smul_mulVec, hvec_ω,
    dotProduct_smul, hφ_dot, smul_eq_mul, mul_one]

/-- **Equivalence between naive and fast Leave-Pair-Out (LPO) error estimators.** When
`H := Φᴴ * A * Ω` is a unit and every entry `(H⁻¹) j ℓ` is nonzero,
`naiveLPO A Ω Φ = fastLPO H`. -/
theorem naiveLPO_eq_fastLPO {m n : Type*} {s : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (Ω : Matrix n (Fin s) 𝕜) (Φ : Matrix m (Fin s) 𝕜)
    (hH : IsUnit (Φᴴ * A * Ω))
    (hinv : ∀ j ℓ : Fin s, ((Φᴴ * A * Ω)⁻¹) j ℓ ≠ 0) :
    naiveLPO A Ω Φ = fastLPO (Φᴴ * A * Ω) := by
  rw [naiveLPO_def, fastLPO_def]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [conjTranspose_sketch_mul_sub_genNystromLeavePair_mul_sketch A Ω Φ hH (hinv j ℓ)]

/-- **Equivalence between naive and Frobenius-norm fast Leave-Pair-Out (LPO) estimators.** -/
theorem naiveLPO_eq_fastLPOFrob {m n : Type*} {s : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (Ω : Matrix n (Fin s) 𝕜) (Φ : Matrix m (Fin s) 𝕜)
    (hH : IsUnit (Φᴴ * A * Ω))
    (hinv : ∀ j ℓ : Fin s, ((Φᴴ * A * Ω)⁻¹) j ℓ ≠ 0) :
    naiveLPO A Ω Φ = fastLPOFrob (Φᴴ * A * Ω) :=
  (naiveLPO_eq_fastLPO A Ω Φ hH hinv).trans (fastLPO_eq_fastLPOFrob (Φᴴ * A * Ω))

/-- **Equivalence between naive and fast LPO estimators under submatrix invertibility.** When
`H := Φᴴ * A * Ω` is a unit and every submatrix `dropRowCol H ℓ j` has bijective `mulVec` action,
`naiveLPO A Ω Φ = fastLPO H`. -/
theorem naiveLPO_eq_fastLPO_of_isUnit_dropRowCol {m n : Type*} {s : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (Ω : Matrix n (Fin s) 𝕜) (Φ : Matrix m (Fin s) 𝕜)
    (hH : IsUnit (Φᴴ * A * Ω))
    (hdrop : ∀ ℓ j : Fin s, Function.Bijective (dropRowCol (Φᴴ * A * Ω) ℓ j).mulVec) :
    naiveLPO A Ω Φ = fastLPO (Φᴴ * A * Ω) :=
  naiveLPO_eq_fastLPO A Ω Φ hH fun j ℓ ↦
    (isUnit_dropRowCol_iff_inv_apply_ne_zero hH ℓ j).mp (hdrop ℓ j)

/-- **Equivalence between naive and fast Leave-Twins-Out (LTO) error estimators.** When
`H := Φᴴ * A * Ω` is a unit and every diagonal entry `(H⁻¹) j j` is nonzero,
`naiveLTO A Ω Φ = fastLTO H`. -/
theorem naiveLTO_eq_fastLTO {m n : Type*} {s : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (Ω : Matrix n (Fin s) 𝕜) (Φ : Matrix m (Fin s) 𝕜)
    (hH : IsUnit (Φᴴ * A * Ω))
    (hinv : ∀ j : Fin s, ((Φᴴ * A * Ω)⁻¹) j j ≠ 0) :
    naiveLTO A Ω Φ = fastLTO (Φᴴ * A * Ω) := by
  rw [naiveLTO_def, fastLTO_def]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [conjTranspose_sketch_mul_sub_genNystromLeavePair_mul_sketch A Ω Φ hH (hinv j)]

/-- **Equivalence between naive and Frobenius-norm fast Leave-Twins-Out (LTO) estimators.** -/
theorem naiveLTO_eq_fastLTOFrob {m n : Type*} {s : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (Ω : Matrix n (Fin s) 𝕜) (Φ : Matrix m (Fin s) 𝕜)
    (hH : IsUnit (Φᴴ * A * Ω))
    (hinv : ∀ j : Fin s, ((Φᴴ * A * Ω)⁻¹) j j ≠ 0) :
    naiveLTO A Ω Φ = fastLTOFrob (Φᴴ * A * Ω) :=
  (naiveLTO_eq_fastLTO A Ω Φ hH hinv).trans (fastLTO_eq_fastLTOFrob (Φᴴ * A * Ω))

/-- **Equivalence between naive and fast LTO estimators under principal submatrix invertibility.**
When `H := Φᴴ * A * Ω` is a unit and every principal submatrix `dropRowCol H j j` is a unit,
`naiveLTO A Ω Φ = fastLTO H`. -/
theorem naiveLTO_eq_fastLTO_of_isUnit_dropRowCol {m n : Type*} {s : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (Ω : Matrix n (Fin s) 𝕜) (Φ : Matrix m (Fin s) 𝕜)
    (hH : IsUnit (Φᴴ * A * Ω))
    (hdrop : ∀ j : Fin s, IsUnit (dropRowCol (Φᴴ * A * Ω) j j)) :
    naiveLTO A Ω Φ = fastLTO (Φᴴ * A * Ω) :=
  naiveLTO_eq_fastLTO A Ω Φ hH fun j ↦
    (isUnit_dropRowCol_self_iff_inv_apply_ne_zero hH j).mp (hdrop j)

end ReplicateAndProjection

/-! ### 4. Constructive disproof witnesses for Section 3.1 source discrepancies -/

section Section31ErrataWitnesses

private lemma pinv_of_subsingleton {p q : Type*} [Fintype p] [Fintype q]
    (p₀ : p) (q₀ : q) (hp : ∀ x : p, x = p₀) (hq : ∀ y : q, y = q₀)
    (M : Matrix p q ℝ) :
    M.pinv = Matrix.of fun _ _ ↦ (M p₀ q₀)⁻¹ := by
  let G : Matrix q p ℝ := Matrix.of fun _ _ ↦ (M p₀ q₀)⁻¹
  have hsum_p : ∀ f : p → ℝ, ∑ x : p, f x = f p₀ := fun f ↦
    Finset.sum_eq_single p₀ (fun x _ hx ↦ absurd (hp x) hx) (fun h ↦ absurd (Finset.mem_univ p₀) h)
  have hsum_q : ∀ f : q → ℝ, ∑ y : q, f y = f q₀ := fun f ↦
    Finset.sum_eq_single q₀ (fun y _ hy ↦ absurd (hq y) hy) (fun h ↦ absurd (Finset.mem_univ q₀) h)
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [hsum_q, hsum_p, hp a, hq b]
    by_cases h : M p₀ q₀ = 0
    · simp [h]
    · rw [mul_inv_cancel₀ h, one_mul]
  · ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [hsum_q, hsum_p]
    by_cases h : M p₀ q₀ = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h, one_mul]
  · ext a b
    rw [hp a, hp b]
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply]
  · ext a b
    rw [hq a, hq b]
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply]

private def otherFinTwo (j : Fin 2) : {k : Fin 2 // k ≠ j} :=
  if hj : j = 0 then ⟨1, by rw [hj]; decide⟩
  else ⟨0, by intro h; exact hj (by omega)⟩

@[simp] private lemma otherFinTwo_zero_val : (otherFinTwo 0).1 = 1 := rfl

@[simp] private lemma otherFinTwo_one_val : (otherFinTwo 1).1 = 0 := rfl

private lemma eq_otherFinTwo {j : Fin 2} (x : {k : Fin 2 // k ≠ j}) :
    x = otherFinTwo j := by
  obtain ⟨k, hk⟩ := x
  fin_cases j <;> fin_cases k
  · exact absurd rfl hk
  · rfl
  · rfl
  · exact absurd rfl hk

private lemma genNystromLeavePair_fin_two_apply
    (A Ω Φ : Matrix (Fin 2) (Fin 2) ℝ) (ℓ j i k : Fin 2) :
    genNystromLeavePair A Ω Φ ℓ j i k =
      (A * Ω) i (otherFinTwo j).1 *
        ((Φᴴ * A * Ω) (otherFinTwo ℓ).1 (otherFinTwo j).1)⁻¹ *
        (Φᴴ * A) (otherFinTwo ℓ).1 k := by
  let p₀ := otherFinTwo ℓ
  let q₀ := otherFinTwo j
  have hpinv : ((dropCol Φ ℓ)ᴴ * A * dropCol Ω j).pinv =
      Matrix.of fun _ _ ↦ (((dropCol Φ ℓ)ᴴ * A * dropCol Ω j) p₀ q₀)⁻¹ :=
    pinv_of_subsingleton p₀ q₀ eq_otherFinTwo eq_otherFinTwo _
  have hmat : (dropCol Φ ℓ)ᴴ * A * dropCol Ω j = dropRowCol (Φᴴ * A * Ω) ℓ j :=
    (dropRowCol_conjTranspose_mul_mul Φ A Ω ℓ j).symm
  have hmid : ((dropCol Φ ℓ)ᴴ * A * dropCol Ω j) p₀ q₀ = (Φᴴ * A * Ω) p₀.1 q₀.1 := by
    rw [hmat, dropRowCol_apply]
  have hleft : (A * dropCol Ω j) i q₀ = (A * Ω) i q₀.1 := by
    simp [Matrix.mul_apply]
  have hright : ((dropCol Φ ℓ)ᴴ * A) p₀ k = (Φᴴ * A) p₀.1 k := by
    simp [Matrix.mul_apply]
  rw [genNystromLeavePair_def, Matrix.genNystromApprox_def, hpinv, Matrix.mul_apply,
    Finset.sum_eq_single_of_mem p₀ (Finset.mem_univ p₀)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem q₀ (Finset.mem_univ q₀)]
    · simp only [Matrix.of_apply, hmid, hleft, hright]
      rfl
    · intro y _ hy; exact absurd (eq_otherFinTwo y) hy
  · intro x _ hx; exact absurd (eq_otherFinTwo x) hx

/-- **Constructive counterexample showing `IsUnit (Φᴴ * A * Ω)` alone does not imply
`naiveLTO = fastLTO` or `naiveLPO = fastLPO`.** On `Fin 2` over `ℝ` with `A = !![1, 1; 1, 0]`
and `Ω = Φ = 1`, `A` is symmetric and invertible and `H = Φᴴ * A * Ω = A` is invertible, yet
`(H⁻¹) 0 0 = 0`, giving `naiveLTO A Ω Φ = 1 ≠ √(1 / 2) = fastLTO H` and
`naiveLPO A Ω Φ = 1 ≠ (1 / 2) * √3 = fastLPO H`. -/
theorem exists_invertible_naiveLTO_ne_fastLTO_and_naiveLPO_ne_fastLPO :
    ∃ (A Ω Φ : Matrix (Fin 2) (Fin 2) ℝ),
      A.IsSymm ∧ IsUnit A ∧ IsUnit Ω ∧ IsUnit Φ ∧ IsUnit (Φᴴ * A * Ω) ∧
        naiveLTO A Ω Φ ≠ fastLTO (Φᴴ * A * Ω) ∧
        naiveLPO A Ω Φ ≠ fastLPO (Φᴴ * A * Ω) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1
  let Ω : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Φ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A_inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 0 else if i = 1 ∧ j = 1 then -1 else 1
  have hA_symm : A.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAA_inv : A * A_inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, A_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_invA : A_inv * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, A_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_unit : IsUnit A := ⟨⟨A, A_inv, hAA_inv, hA_invA⟩, rfl⟩
  have hH_eq : Φᴴ * A * Ω = A := by simp [Φ, Ω]
  have hH_unit : IsUnit (Φᴴ * A * Ω) := by rw [hH_eq]; exact hA_unit
  have hH_inv : (Φᴴ * A * Ω)⁻¹ = A_inv := by
    rw [hH_eq]
    exact Matrix.inv_eq_right_inv hAA_inv
  have hpair : ∀ ℓ j : Fin 2,
      ‖(star (fun i ↦ Φ i ℓ)) ⬝ᵥ
        ((A - genNystromLeavePair A Ω Φ ℓ j) *ᵥ (fun k ↦ Ω k j))‖ ^ 2 = 1 := by
    intro ℓ j
    have hdot : (star (fun i ↦ Φ i ℓ)) ⬝ᵥ
        ((A - genNystromLeavePair A Ω Φ ℓ j) *ᵥ (fun k ↦ Ω k j)) =
        A ℓ j - genNystromLeavePair A Ω Φ ℓ j ℓ j := by
      fin_cases ℓ <;> fin_cases j <;>
        simp [Φ, Ω, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hdot, genNystromLeavePair_fin_two_apply]
    simp only [Φ, Ω, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    fin_cases ℓ <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, otherFinTwo_zero_val, otherFinTwo_one_val] <;>
      simp [A]
  have hlto_naive : naiveLTO A Ω Φ = 1 := by
    rw [naiveLTO_def]
    simp_rw [hpair]
    norm_num
  have hlto_fast : fastLTO (Φᴴ * A * Ω) = Real.sqrt (1 / 2) := by
    rw [fastLTO_def, hH_inv, Fin.sum_univ_two]
    simp [A_inv]
  have hlpo_naive : naiveLPO A Ω Φ = 1 := by
    rw [naiveLPO_def]
    simp_rw [hpair]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hlpo_fast : fastLPO (Φᴴ * A * Ω) = (2 : ℝ)⁻¹ * Real.sqrt 3 := by
    rw [fastLPO_def, hH_inv, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [A_inv]
    norm_num
  refine ⟨A, Ω, Φ, hA_symm, hA_unit, isUnit_one, isUnit_one, hH_unit, ?_, ?_⟩
  · rw [hlto_naive, hlto_fast]
    intro h
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · rw [hlpo_naive, hlpo_fast]
    intro h
    have hsq := congrArg (· ^ 2) h
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- **Constructive counterexample showing diagonal nonzeroness of `H⁻¹` suffices for
`naiveLTO = fastLTO` but not for `naiveLPO = fastLPO`.** On `Fin 2` over `ℝ` with `A = 1`,
`Φ = 1`, and `Ω = !![1, 0; 5, 1]`, `H = Φᴴ * A * Ω = Ω` is invertible with `(H⁻¹) j j = 1 ≠ 0`
for all `j`, so `naiveLTO A Ω Φ = fastLTO H`, yet `(H⁻¹) 0 1 = 0` causes
`naiveLPO A Ω Φ = 13 / 5 ≠ (1 / 2) * √(51 / 25) = fastLPO H`. -/
theorem exists_invertible_diag_nonzero_naiveLPO_ne_fastLPO :
    ∃ (A Ω Φ : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit A ∧ IsUnit Ω ∧ IsUnit Φ ∧ IsUnit (Φᴴ * A * Ω) ∧
        (∀ j : Fin 2, ((Φᴴ * A * Ω)⁻¹) j j ≠ 0) ∧
        naiveLTO A Ω Φ = fastLTO (Φᴴ * A * Ω) ∧
        naiveLPO A Ω Φ ≠ fastLPO (Φᴴ * A * Ω) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Φ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 1 ∧ j = 0 then 5 else if i = j then 1 else 0
  let Ω_inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 1 ∧ j = 0 then -5 else if i = j then 1 else 0
  have hΩΩ_inv : Ω * Ω_inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ω, Ω_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hΩ_invΩ : Ω_inv * Ω = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ω, Ω_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hΩ_unit : IsUnit Ω := ⟨⟨Ω, Ω_inv, hΩΩ_inv, hΩ_invΩ⟩, rfl⟩
  have hH_eq : Φᴴ * A * Ω = Ω := by simp [Φ, A]
  have hH_unit : IsUnit (Φᴴ * A * Ω) := by rw [hH_eq]; exact hΩ_unit
  have hH_inv : (Φᴴ * A * Ω)⁻¹ = Ω_inv := by
    rw [hH_eq]
    exact Matrix.inv_eq_right_inv hΩΩ_inv
  have hdiag : ∀ j : Fin 2, ((Φᴴ * A * Ω)⁻¹) j j ≠ 0 := fun j ↦ by
    rw [hH_inv]
    fin_cases j <;> simp [Ω_inv]
  have hlto : naiveLTO A Ω Φ = fastLTO (Φᴴ * A * Ω) :=
    naiveLTO_eq_fastLTO A Ω Φ hH_unit hdiag
  have hpair : ∀ ℓ j : Fin 2,
      (star (fun i ↦ Φ i ℓ)) ⬝ᵥ
        ((A - genNystromLeavePair A Ω Φ ℓ j) *ᵥ (fun k ↦ Ω k j)) =
        if ℓ = 0 ∧ j = 0 then 1
        else if ℓ = 1 ∧ j = 0 then 5
        else if ℓ = 0 ∧ j = 1 then -(1 / 5 : ℝ)
        else 1 := by
    intro ℓ j
    have hdot : (star (fun i ↦ Φ i ℓ)) ⬝ᵥ
        ((A - genNystromLeavePair A Ω Φ ℓ j) *ᵥ (fun k ↦ Ω k j)) =
        Ω ℓ j - ∑ k : Fin 2, genNystromLeavePair A Ω Φ ℓ j ℓ k * Ω k j := by
      fin_cases ℓ <;> fin_cases j <;>
        simp [Φ, A, Ω, dotProduct, Matrix.mulVec, Fin.sum_univ_two] <;> ring
    rw [hdot, Fin.sum_univ_two, genNystromLeavePair_fin_two_apply,
      genNystromLeavePair_fin_two_apply]
    simp only [Φ, A, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    fin_cases ℓ <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, otherFinTwo_zero_val, otherFinTwo_one_val,
        Matrix.one_apply] <;>
      simp [Ω]
  have hlpo_naive : naiveLPO A Ω Φ = (2 : ℝ)⁻¹ * Real.sqrt (676 / 25) := by
    rw [naiveLPO_def]
    simp_rw [hpair]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  have hlpo_fast : fastLPO (Φᴴ * A * Ω) = (2 : ℝ)⁻¹ * Real.sqrt (51 / 25) := by
    rw [fastLPO_def, hH_inv, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Ω_inv]
    norm_num
  refine ⟨A, Ω, Φ, isUnit_one, hΩ_unit, isUnit_one, hH_unit, hdiag, hlto, ?_⟩
  rw [hlpo_naive, hlpo_fast]
  intro h
  have hsq := congrArg (· ^ 2) h
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end Section31ErrataWitnesses

end Papers.arxiv_2601_11493
