module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Nourozi, Mohsen Moradi, Roxana
   Smarandache, David G. M. Mitchell, "Lifted-Product QLDPC Codes in the Polynomial Domain",
   arXiv:2609.01305 (v1), https://arxiv.org/abs/2609.01305. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumCode.LiftedProduct
public import Papers.arxiv_2609_01305.Preliminaries

/-!
# Lifted-Product Construction and CSS Orthogonality

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Section IV-A, Section IV-B, and Theorem 1 of Vahid Nourozi, Mohsen Moradi, Roxana Smarandache, and
David G. M. Mitchell, *Lifted-Product QLDPC Codes in the Polynomial Domain* (`arXiv:2609.01305v1`,
`ITW.tex`), together with structural symmetry properties of
symmetric lifted-product codes.

## Main declarations

- **Section IV-A (Ring-homomorphism and conjugate-compatibility properties of lifting)**:
  `Papers.arxiv_2609_01305.liftPoly_add`, `Papers.arxiv_2609_01305.liftPoly_mul`,
  `Papers.arxiv_2609_01305.IsConjugateCompatible`,
  `Papers.arxiv_2609_01305.isConjugateCompatible_def`,
  `Papers.arxiv_2609_01305.isConjugateCompatible_liftPoly`,
  `Papers.arxiv_2609_01305.liftPoly_polyConj`.
- **Section IV-B (Lifted-product polynomial and binary parity-check matrices)**:
  `Papers.arxiv_2609_01305.lpBlockCheckX`, `Papers.arxiv_2609_01305.lpBlockCheckZ`,
  `Papers.arxiv_2609_01305.lpBlockCheckX_def`, `Papers.arxiv_2609_01305.lpBlockCheckZ_def`,
  `Papers.arxiv_2609_01305.lpCheckX`, `Papers.arxiv_2609_01305.lpCheckZ`,
  `Papers.arxiv_2609_01305.lpCheckX_def`, `Papers.arxiv_2609_01305.lpCheckZ_def`,
  `Papers.arxiv_2609_01305.lpCheckX_eq_fromCols_kroneckerReindex`,
  `Papers.arxiv_2609_01305.lpCheckZ_eq_fromCols_kroneckerReindex`,
  `Papers.arxiv_2609_01305.lpBinaryBlockCheckXWith`,
  `Papers.arxiv_2609_01305.lpBinaryBlockCheckZWith`,
  `Papers.arxiv_2609_01305.lpBinaryBlockCheckX`,
  `Papers.arxiv_2609_01305.lpBinaryBlockCheckZ`,
  `Papers.arxiv_2609_01305.lpBinaryCheckXWith`,
  `Papers.arxiv_2609_01305.lpBinaryCheckZWith`,
  `Papers.arxiv_2609_01305.lpBinaryCheckX`, `Papers.arxiv_2609_01305.lpBinaryCheckZ`,
  `Papers.arxiv_2609_01305.lpBinaryCheckX_def`, `Papers.arxiv_2609_01305.lpBinaryCheckZ_def`.
- **Section IV-C (Polynomial-domain and binary LP orthogonality, CSS codes, and symmetry)**:
  `Papers.arxiv_2609_01305.lpBlockCheckX_mul_matConjTranspose_lpBlockCheckZ`,
  `Papers.arxiv_2609_01305.lpCheckX_mul_matConjTranspose_lpCheckZ`,
  `Papers.arxiv_2609_01305.lpBinaryBlockCheckXWith_mul_transpose_eq_zero`,
  `Papers.arxiv_2609_01305.lpBinaryCheckXWith_mul_transpose_eq_zero`,
  `Papers.arxiv_2609_01305.lpCSSCodeWith`,
  `Papers.arxiv_2609_01305.lpBinaryBlockCheckX_mul_transpose_eq_zero`,
  `Papers.arxiv_2609_01305.lpBinaryCheckX_mul_transpose_eq_zero`,
  `Papers.arxiv_2609_01305.lpCSSCode`,
  `Papers.arxiv_2609_01305.rank_lpBinaryCheckX_le`,
  `Papers.arxiv_2609_01305.rank_lpBinaryCheckZ_le`,
  `Papers.arxiv_2609_01305.le_logicalQubits_lpCSSCode`,
  `Papers.arxiv_2609_01305.rank_lpBinaryCheckX_symm_eq_rank_lpBinaryCheckZ`,
  `Papers.arxiv_2609_01305.distX_lpCSSCode_symm_eq_distZ`,
  `Papers.arxiv_2609_01305.minDist_lpCSSCode_symm_eq_distX`.

## Source correspondence

- `ITW.tex` (`arXiv:2609.01305v1`):
  - Section IV-A:
    - Lemma 2: `liftPoly_add`, `liftPoly_mul` (together with
      `liftPolyMatrix_add`, `liftPolyMatrix_mul`, `liftPolyBlockMatrix_add`,
      `liftPolyBlockMatrix_mul` in `Preliminaries.lean`).
    - Definition 9: `IsConjugateCompatible`,
      `isConjugateCompatible_def`.
    - Lemma 3: `isConjugateCompatible_liftPoly`,
      `liftPoly_polyConj` (together with `liftPolyMatrix_matConjTranspose` and
      `liftPolyBlockMatrix_matConjTranspose` in `Preliminaries.lean`).
  - Section IV-B:
    - Equations (1)--(2): `lpBlockCheckX`,
      `lpBlockCheckZ`, `lpCheckX`, `lpCheckZ`, `lpCheckX_eq_fromCols_kroneckerReindex`,
      `lpCheckZ_eq_fromCols_kroneckerReindex`, `lpBinaryBlockCheckXWith`,
      `lpBinaryBlockCheckZWith`, `lpBinaryBlockCheckX`, `lpBinaryBlockCheckZ`,
      `lpBinaryCheckXWith`, `lpBinaryCheckZWith`, `lpBinaryCheckX`, `lpBinaryCheckZ`.
  - Section IV-C:
    - Equation (3): `lpBlockCheckX_mul_matConjTranspose_lpBlockCheckZ`,
      `lpCheckX_mul_matConjTranspose_lpCheckZ`.
    - Theorem 1: `lpBinaryBlockCheckXWith_mul_transpose_eq_zero`,
      `lpBinaryCheckXWith_mul_transpose_eq_zero`, `lpCSSCodeWith`,
      `lpBinaryBlockCheckX_mul_transpose_eq_zero`, `lpBinaryCheckX_mul_transpose_eq_zero`,
      `lpCSSCode`.
    - Symmetric lifted-product balance (`B₁ = B₂`):
      `rank_lpBinaryCheckX_symm_eq_rank_lpBinaryCheckZ`, `distX_lpCSSCode_symm_eq_distZ`,
      `minDist_lpCSSCode_symm_eq_distX`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_01305

open Matrix PaperLib
open scoped Kronecker

/-! ### Section IV-A: Lifting Map and the Conjugate-Compatibility Condition -/

/-- Circulant lifting `liftPoly L` is additive: `L_L(p + q) = L_L(p) + L_L(q)`. -/
theorem liftPoly_add {L : ℕ} (p q : QuotRing L) :
    liftPoly L (p + q) = liftPoly L p + liftPoly L q :=
  map_add (liftPoly L) p q

/-- Circulant lifting `liftPoly L` is multiplicative: `L_L(p * q) = L_L(p) * L_L(q)`. -/
theorem liftPoly_mul {L : ℕ} (p q : QuotRing L) :
    liftPoly L (p * q) = liftPoly L p * liftPoly L q :=
  map_mul (liftPoly L) p q

/-- A lifting map `Φ : QuotRing L → Matrix (Fin L) (Fin L) (ZMod 2)` is conjugate-compatible if
`Φ(p*) = Φ(p)ᵀ` for every `p : QuotRing L`. -/
abbrev IsConjugateCompatible {L : ℕ}
    (Φ : QuotRing L → Matrix (Fin L) (Fin L) (ZMod 2)) : Prop :=
  TauCeti.IsConjugateCompatible Φ

/-- Unfolding characterization of `IsConjugateCompatible`. -/
theorem isConjugateCompatible_def {L : ℕ}
    (Φ : QuotRing L → Matrix (Fin L) (Fin L) (ZMod 2)) :
    IsConjugateCompatible Φ ↔ ∀ p : QuotRing L, Φ (polyConj L p) = (Φ p)ᵀ :=
  Iff.rfl

/-- For `L ≠ 0`, standard circulant lifting `liftPoly L` is conjugate-compatible. -/
theorem isConjugateCompatible_liftPoly (L : ℕ) [NeZero L] :
    IsConjugateCompatible (liftPoly L) :=
  TauCeti.isConjugateCompatible_circLift L

/-- Pointwise conjugate-compatibility identity `L_L(p*) = L_L(p)ᵀ` for `p : QuotRing L`
(`L ≠ 0`). -/
theorem liftPoly_polyConj {L : ℕ} [NeZero L] (p : QuotRing L) :
    liftPoly L (polyConj L p) = (liftPoly L p)ᵀ :=
  isConjugateCompatible_liftPoly L p

/-! ### Section IV-B: Lifted-Product Polynomial and Binary Check Matrices -/

/-- Block-indexed polynomial-domain lifted-product X-type check matrix
`B_X = [B₁ ⊗ I_{n₂} | I_{m₁} ⊗ B₂*]`. -/
noncomputable abbrev lpBlockCheckX {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq m₁] [DecidableEq n₂]
    (B₁ : Matrix m₁ n₁ (QuotRing L))
    (B₂ : Matrix m₂ n₂ (QuotRing L)) :
    Matrix (m₁ × n₂) ((n₁ × n₂) ⊕ (m₁ × m₂)) (QuotRing L) :=
  TauCeti.lpBlockCheckX B₁ B₂

/-- Block-indexed polynomial-domain lifted-product Z-type check matrix
`B_Z = [I_{n₁} ⊗ B₂ | B₁* ⊗ I_{m₂}]`. -/
noncomputable abbrev lpBlockCheckZ {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq n₁] [DecidableEq m₂]
    (B₁ : Matrix m₁ n₁ (QuotRing L))
    (B₂ : Matrix m₂ n₂ (QuotRing L)) :
    Matrix (n₁ × m₂) ((n₁ × n₂) ⊕ (m₁ × m₂)) (QuotRing L) :=
  TauCeti.lpBlockCheckZ B₁ B₂

/-- Defining equation `lpBlockCheckX B₁ B₂ = [B₁ ⊗ I_{n₂} | I_{m₁} ⊗ B₂*]`. -/
theorem lpBlockCheckX_def {L : ℕ} {m₁ n₁ m₂ n₂ : Type*} [DecidableEq m₁] [DecidableEq n₂]
    (B₁ : Matrix m₁ n₁ (QuotRing L))
    (B₂ : Matrix m₂ n₂ (QuotRing L)) :
    lpBlockCheckX B₁ B₂ =
      Matrix.fromCols
        (B₁ ⊗ₖ (1 : Matrix n₂ n₂ (QuotRing L)))
        ((1 : Matrix m₁ m₁ (QuotRing L)) ⊗ₖ matConjTranspose B₂) :=
  TauCeti.lpBlockCheckX_def B₁ B₂

/-- Defining equation `lpBlockCheckZ B₁ B₂ = [I_{n₁} ⊗ B₂ | B₁* ⊗ I_{m₂}]`. -/
theorem lpBlockCheckZ_def {L : ℕ} {m₁ n₁ m₂ n₂ : Type*} [DecidableEq n₁] [DecidableEq m₂]
    (B₁ : Matrix m₁ n₁ (QuotRing L))
    (B₂ : Matrix m₂ n₂ (QuotRing L)) :
    lpBlockCheckZ B₁ B₂ =
      Matrix.fromCols
        ((1 : Matrix n₁ n₁ (QuotRing L)) ⊗ₖ B₂)
        (matConjTranspose B₁ ⊗ₖ (1 : Matrix m₂ m₂ (QuotRing L))) :=
  TauCeti.lpBlockCheckZ_def B₁ B₂

/-- Canonically `Fin`-reindexed `(m₁ * n₂) × (n₁ * n₂ + m₁ * m₂)` polynomial-domain lifted-product
X-type check matrix `B_X` over `QuotRing L`. -/
noncomputable abbrev lpCheckX {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    Matrix (Fin (m₁ * n₂)) (Fin (n₁ * n₂ + m₁ * m₂)) (QuotRing L) :=
  TauCeti.lpCheckX B₁ B₂

/-- Canonically `Fin`-reindexed `(n₁ * m₂) × (n₁ * n₂ + m₁ * m₂)` polynomial-domain lifted-product
Z-type check matrix `B_Z` over `QuotRing L`. -/
noncomputable abbrev lpCheckZ {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    Matrix (Fin (n₁ * m₂)) (Fin (n₁ * n₂ + m₁ * m₂)) (QuotRing L) :=
  TauCeti.lpCheckZ B₁ B₂

/-- Defining equation for `lpCheckX` as a reindexing of `lpBlockCheckX`. -/
theorem lpCheckX_def {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    lpCheckX B₁ B₂ =
      Matrix.reindex finProdFinEquiv
        ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)
        (lpBlockCheckX B₁ B₂) :=
  TauCeti.lpCheckX_def B₁ B₂

/-- Defining equation for `lpCheckZ` as a reindexing of `lpBlockCheckZ`. -/
theorem lpCheckZ_def {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    lpCheckZ B₁ B₂ =
      Matrix.reindex finProdFinEquiv
        ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)
        (lpBlockCheckZ B₁ B₂) :=
  TauCeti.lpCheckZ_def B₁ B₂

/-- Decomposition of `lpCheckX B₁ B₂` as horizontal block concatenation of `Fin`-reindexed
Kronecker products `[B₁ ⊗ I_{n₂} | I_{m₁} ⊗ B₂*]`. -/
theorem lpCheckX_eq_fromCols_kroneckerReindex {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    lpCheckX B₁ B₂ =
      Matrix.reindex (Equiv.refl _) finSumFinEquiv
        (Matrix.fromCols
          (Matrix.kroneckerReindex B₁ (1 : Matrix (Fin n₂) (Fin n₂) (QuotRing L)))
          (Matrix.kroneckerReindex (1 : Matrix (Fin m₁) (Fin m₁) (QuotRing L))
            (matConjTranspose B₂))) :=
  TauCeti.lpCheckX_eq_fromCols_kroneckerReindex B₁ B₂

/-- Decomposition of `lpCheckZ B₁ B₂` as horizontal block concatenation of `Fin`-reindexed
Kronecker products `[I_{n₁} ⊗ B₂ | B₁* ⊗ I_{m₂}]`. -/
theorem lpCheckZ_eq_fromCols_kroneckerReindex {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    lpCheckZ B₁ B₂ =
      Matrix.reindex (Equiv.refl _) finSumFinEquiv
        (Matrix.fromCols
          (Matrix.kroneckerReindex (1 : Matrix (Fin n₁) (Fin n₁) (QuotRing L)) B₂)
          (Matrix.kroneckerReindex (matConjTranspose B₁)
            (1 : Matrix (Fin m₂) (Fin m₂) (QuotRing L)))) :=
  TauCeti.lpCheckZ_eq_fromCols_kroneckerReindex B₁ B₂

/-- Block-lifted binary X-type parity-check matrix `Φ(B_X)` along `Φ`. -/
noncomputable abbrev lpBinaryBlockCheckXWith {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq m₁] [DecidableEq n₂]
    (Φ : QuotRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix m₁ n₁ (QuotRing L))
    (B₂ : Matrix m₂ n₂ (QuotRing L)) :
    Matrix ((m₁ × n₂) × Fin L) (((n₁ × n₂) ⊕ (m₁ × m₂)) × Fin L) (ZMod 2) :=
  TauCeti.lpBinaryBlockCheckXWith Φ B₁ B₂

/-- Block-lifted binary Z-type parity-check matrix `Φ(B_Z)` along `Φ`. -/
noncomputable abbrev lpBinaryBlockCheckZWith {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq n₁] [DecidableEq m₂]
    (Φ : QuotRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix m₁ n₁ (QuotRing L))
    (B₂ : Matrix m₂ n₂ (QuotRing L)) :
    Matrix ((n₁ × m₂) × Fin L) (((n₁ × n₂) ⊕ (m₁ × m₂)) × Fin L) (ZMod 2) :=
  TauCeti.lpBinaryBlockCheckZWith Φ B₁ B₂

/-- Standard block-circulant lifted binary X-type parity-check matrix `L_L(B_X)`. -/
noncomputable abbrev lpBinaryBlockCheckX {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq m₁] [DecidableEq n₂]
    (B₁ : Matrix m₁ n₁ (QuotRing L))
    (B₂ : Matrix m₂ n₂ (QuotRing L)) :
    Matrix ((m₁ × n₂) × Fin L) (((n₁ × n₂) ⊕ (m₁ × m₂)) × Fin L) (ZMod 2) :=
  TauCeti.lpBinaryBlockCheckX B₁ B₂

/-- Standard block-circulant lifted binary Z-type parity-check matrix `L_L(B_Z)`. -/
noncomputable abbrev lpBinaryBlockCheckZ {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq n₁] [DecidableEq m₂]
    (B₁ : Matrix m₁ n₁ (QuotRing L))
    (B₂ : Matrix m₂ n₂ (QuotRing L)) :
    Matrix ((n₁ × m₂) × Fin L) (((n₁ × n₂) ⊕ (m₁ × m₂)) × Fin L) (ZMod 2) :=
  TauCeti.lpBinaryBlockCheckZ B₁ B₂

/-- Flattened `(m₁ * n₂ * L) × ((n₁ * n₂ + m₁ * m₂) * L)` binary X-type parity-check matrix
lifted along `Φ`. -/
noncomputable abbrev lpBinaryCheckXWith {L m₁ n₁ m₂ n₂ : ℕ}
    (Φ : QuotRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    Matrix (Fin (m₁ * n₂ * L)) (Fin ((n₁ * n₂ + m₁ * m₂) * L)) (ZMod 2) :=
  TauCeti.lpBinaryCheckXWith Φ B₁ B₂

/-- Flattened `(n₁ * m₂ * L) × ((n₁ * n₂ + m₁ * m₂) * L)` binary Z-type parity-check matrix
lifted along `Φ`. -/
noncomputable abbrev lpBinaryCheckZWith {L m₁ n₁ m₂ n₂ : ℕ}
    (Φ : QuotRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    Matrix (Fin (n₁ * m₂ * L)) (Fin ((n₁ * n₂ + m₁ * m₂) * L)) (ZMod 2) :=
  TauCeti.lpBinaryCheckZWith Φ B₁ B₂

/-- Flattened `(m₁ * n₂ * L) × ((n₁ * n₂ + m₁ * m₂) * L)` binary X-type parity-check matrix
`H_X = L_L(B_X)`. -/
noncomputable abbrev lpBinaryCheckX {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    Matrix (Fin (m₁ * n₂ * L)) (Fin ((n₁ * n₂ + m₁ * m₂) * L)) (ZMod 2) :=
  TauCeti.lpBinaryCheckX B₁ B₂

/-- Flattened `(n₁ * m₂ * L) × ((n₁ * n₂ + m₁ * m₂) * L)` binary Z-type parity-check matrix
`H_Z = L_L(B_Z)`. -/
noncomputable abbrev lpBinaryCheckZ {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    Matrix (Fin (n₁ * m₂ * L)) (Fin ((n₁ * n₂ + m₁ * m₂) * L)) (ZMod 2) :=
  TauCeti.lpBinaryCheckZ B₁ B₂

/-- Defining equation `H_X = L_L(B_X)`. -/
theorem lpBinaryCheckX_def {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    lpBinaryCheckX B₁ B₂ = liftPolyMatrix (lpCheckX B₁ B₂) :=
  TauCeti.lpBinaryCheckX_def B₁ B₂

/-- Defining equation `H_Z = L_L(B_Z)`. -/
theorem lpBinaryCheckZ_def {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    lpBinaryCheckZ B₁ B₂ = liftPolyMatrix (lpCheckZ B₁ B₂) :=
  TauCeti.lpBinaryCheckZ_def B₁ B₂

/-! ### Section IV-C: Conditional and Unconditional LP Orthogonality -/

/-- Polynomial-domain lifted-product orthogonality `B_X * B_Z* = 0` on block-indexed check
matrices over `QuotRing L` (`L ≠ 0`). -/
theorem lpBlockCheckX_mul_matConjTranspose_lpBlockCheckZ
    {L : ℕ} [NeZero L] {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (B₁ : Matrix m₁ n₁ (QuotRing L))
    (B₂ : Matrix m₂ n₂ (QuotRing L)) :
    lpBlockCheckX B₁ B₂ * matConjTranspose (lpBlockCheckZ B₁ B₂) = 0 :=
  TauCeti.lpBlockCheckX_mul_matConjTranspose_lpBlockCheckZ B₁ B₂

/-- Polynomial-domain lifted-product orthogonality `B_X * B_Z* = 0` on `Fin`-indexed check
matrices over `QuotRing L` (`L ≠ 0`). -/
theorem lpCheckX_mul_matConjTranspose_lpCheckZ
    {L m₁ n₁ m₂ n₂ : ℕ} [NeZero L]
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    lpCheckX B₁ B₂ * matConjTranspose (lpCheckZ B₁ B₂) = 0 :=
  TauCeti.lpCheckX_mul_matConjTranspose_lpCheckZ B₁ B₂

/-- Conditional polynomial-domain lifted-product CSS orthogonality for block-indexed matrices
lifted along any conjugate-compatible ring homomorphism `Φ` (`L ≠ 0`). -/
theorem lpBinaryBlockCheckXWith_mul_transpose_eq_zero
    {L : ℕ} [NeZero L] {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (Φ : QuotRing L →+* Matrix (Fin L) (Fin L) (ZMod 2))
    (hΦ : IsConjugateCompatible Φ)
    (B₁ : Matrix m₁ n₁ (QuotRing L))
    (B₂ : Matrix m₂ n₂ (QuotRing L)) :
    lpBinaryBlockCheckXWith Φ B₁ B₂ * (lpBinaryBlockCheckZWith Φ B₁ B₂)ᵀ = 0 :=
  TauCeti.lpBinaryBlockCheckXWith_mul_transpose_eq_zero Φ hΦ B₁ B₂

/-- Conditional polynomial-domain lifted-product CSS orthogonality `H_X^Φ (H_Z^Φ)ᵀ = 0` for
flattened `Fin`-indexed matrices lifted along any conjugate-compatible ring homomorphism `Φ`
(`L ≠ 0`). -/
theorem lpBinaryCheckXWith_mul_transpose_eq_zero
    {L m₁ n₁ m₂ n₂ : ℕ} [NeZero L]
    (Φ : QuotRing L →+* Matrix (Fin L) (Fin L) (ZMod 2))
    (hΦ : IsConjugateCompatible Φ)
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    lpBinaryCheckXWith Φ B₁ B₂ * (lpBinaryCheckZWith Φ B₁ B₂)ᵀ = 0 :=
  TauCeti.lpBinaryCheckXWith_mul_transpose_eq_zero Φ hΦ B₁ B₂

/-- Binary CSS quantum code constructed from `B₁` and `B₂` via any conjugate-compatible ring
homomorphism `Φ` (`L ≠ 0`). -/
noncomputable abbrev lpCSSCodeWith
    {L m₁ n₁ m₂ n₂ : ℕ} [NeZero L]
    (Φ : QuotRing L →+* Matrix (Fin L) (Fin L) (ZMod 2))
    (hΦ : IsConjugateCompatible Φ)
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    CSSCode ((n₁ * n₂ + m₁ * m₂) * L) (m₁ * n₂ * L) (n₁ * m₂ * L) :=
  TauCeti.lpCSSCodeWith Φ hΦ B₁ B₂

/-- Unconditional CSS orthogonality for standard block-circulant lifted check matrices (`L ≠ 0`).
-/
theorem lpBinaryBlockCheckX_mul_transpose_eq_zero
    {L : ℕ} [NeZero L] {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (B₁ : Matrix m₁ n₁ (QuotRing L))
    (B₂ : Matrix m₂ n₂ (QuotRing L)) :
    lpBinaryBlockCheckX B₁ B₂ * (lpBinaryBlockCheckZ B₁ B₂)ᵀ = 0 :=
  TauCeti.lpBinaryBlockCheckX_mul_transpose_eq_zero B₁ B₂

/-- Unconditional CSS orthogonality `H_X * H_Zᵀ = 0` for flattened lifted-product check matrices
under standard circulant lifting `liftPoly L` (`L ≠ 0`). -/
theorem lpBinaryCheckX_mul_transpose_eq_zero
    {L m₁ n₁ m₂ n₂ : ℕ} [NeZero L]
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    lpBinaryCheckX B₁ B₂ * (lpBinaryCheckZ B₁ B₂)ᵀ = 0 :=
  TauCeti.lpBinaryCheckX_mul_transpose_eq_zero B₁ B₂

/-- Binary lifted-product CSS quantum code `(H_X, H_Z)` constructed from polynomial base matrices
`B₁` and `B₂` under standard circulant lifting (`L ≠ 0`). -/
noncomputable abbrev lpCSSCode
    {L m₁ n₁ m₂ n₂ : ℕ} [NeZero L]
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    CSSCode ((n₁ * n₂ + m₁ * m₂) * L) (m₁ * n₂ * L) (n₁ * m₂ * L) :=
  TauCeti.lpCSSCode B₁ B₂

/-- The rank of `lpBinaryCheckX B₁ B₂` is at most its row count `m₁ * n₂ * L`. -/
theorem rank_lpBinaryCheckX_le
    {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    (lpBinaryCheckX B₁ B₂).rank ≤ m₁ * n₂ * L := by
  simpa using Matrix.rank_le_card_height (lpBinaryCheckX B₁ B₂)

/-- The rank of `lpBinaryCheckZ B₁ B₂` is at most its row count `n₁ * m₂ * L`. -/
theorem rank_lpBinaryCheckZ_le
    {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    (lpBinaryCheckZ B₁ B₂).rank ≤ n₁ * m₂ * L := by
  simpa using Matrix.rank_le_card_height (lpBinaryCheckZ B₁ B₂)

/-- Lower bound on the number of encoded logical qubits of `lpCSSCode B₁ B₂` from row-count
bounds on the X and Z parity-check matrices. -/
theorem le_logicalQubits_lpCSSCode
    {L m₁ n₁ m₂ n₂ : ℕ} [NeZero L]
    (B₁ : Matrix (Fin m₁) (Fin n₁) (QuotRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (QuotRing L)) :
    (n₁ * n₂ + m₁ * m₂ - m₁ * n₂ - n₁ * m₂) * L ≤ logicalQubits (lpCSSCode B₁ B₂) := by
  rw [logicalQubits_eq]
  have hX := rank_lpBinaryCheckX_le B₁ B₂
  have hZ := rank_lpBinaryCheckZ_le B₁ B₂
  change (n₁ * n₂ + m₁ * m₂ - m₁ * n₂ - n₁ * m₂) * L ≤
    (n₁ * n₂ + m₁ * m₂) * L - (lpBinaryCheckX B₁ B₂).rank - (lpBinaryCheckZ B₁ B₂).rank
  have hdist : (n₁ * n₂ + m₁ * m₂ - m₁ * n₂ - n₁ * m₂) * L =
      (n₁ * n₂ + m₁ * m₂) * L - m₁ * n₂ * L - n₁ * m₂ * L := by
    rw [Nat.sub_mul, Nat.sub_mul]
  omega

/-! ### Symmetry of Symmetric Lifted-Product Codes (`B₁ = B₂`) -/

private def symmRowEquiv (m n L : ℕ) : Fin (n * m * L) ≃ Fin (m * n * L) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr
      (finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin n) (Fin m)).trans finProdFinEquiv))
      (Equiv.refl (Fin L))).trans finProdFinEquiv)

private def symmColEquiv (m n L : ℕ) : Equiv.Perm (Fin ((n * n + m * m) * L)) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr
      (finSumFinEquiv.symm.trans
        ((Equiv.sumCongr
          (finProdFinEquiv.symm.trans
            ((Equiv.prodComm (Fin n) (Fin n)).trans finProdFinEquiv))
          (finProdFinEquiv.symm.trans
            ((Equiv.prodComm (Fin m) (Fin m)).trans finProdFinEquiv))).trans
          finSumFinEquiv))
      (Equiv.refl (Fin L))).trans finProdFinEquiv)

private lemma symmColEquiv_involutive (m n L : ℕ) (c : Fin ((n * n + m * m) * L)) :
    symmColEquiv m n L (symmColEquiv m n L c) = c := by
  obtain ⟨⟨c₀, v⟩, rfl⟩ := finProdFinEquiv.surjective c
  obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective c₀
  · obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp [symmColEquiv]
  · obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp [symmColEquiv]

private lemma lpBinaryCheckZ_symm_eq_submatrix {L m n : ℕ}
    (B : Matrix (Fin m) (Fin n) (QuotRing L)) :
    lpBinaryCheckZ B B =
      (lpBinaryCheckX B B).submatrix (symmRowEquiv m n L) (symmColEquiv m n L) := by
  ext r c
  obtain ⟨⟨r₀, u⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective r₀
  obtain ⟨⟨c₀, v⟩, rfl⟩ := finProdFinEquiv.surjective c
  obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective c₀
  · obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp [symmRowEquiv, symmColEquiv]
  · obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp [symmRowEquiv, symmColEquiv]

private lemma lpBinaryCheckX_symm_eq_submatrix {L m n : ℕ}
    (B : Matrix (Fin m) (Fin n) (QuotRing L)) :
    lpBinaryCheckX B B =
      (lpBinaryCheckZ B B).submatrix (symmRowEquiv m n L).symm (symmColEquiv m n L) := by
  ext r c
  rw [Matrix.submatrix_apply, lpBinaryCheckZ_symm_eq_submatrix, Matrix.submatrix_apply,
    Equiv.apply_symm_apply, symmColEquiv_involutive]

private lemma hammingNorm_comp_equiv {N : ℕ} (e : Equiv.Perm (Fin N)) (x : Fin N → ZMod 2) :
    hammingNorm (x ∘ e) = hammingNorm x := by
  simp only [hammingNorm]
  refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩)
  · simpa using hi
  · simpa using hj

/-- For any symmetric lifted-product construction (`B₁ = B₂ = B`), the X and Z binary parity-check
matrices are permutation-equivalent and therefore have equal rank. -/
theorem rank_lpBinaryCheckX_symm_eq_rank_lpBinaryCheckZ {L m n : ℕ}
    (B : Matrix (Fin m) (Fin n) (QuotRing L)) :
    (lpBinaryCheckX B B).rank = (lpBinaryCheckZ B B).rank := by
  rw [lpBinaryCheckZ_symm_eq_submatrix]
  have hsub :
      (lpBinaryCheckX B B).submatrix (symmRowEquiv m n L) (symmColEquiv m n L) =
        Matrix.reindex (symmRowEquiv m n L).symm (symmColEquiv m n L).symm
          (lpBinaryCheckX B B) := by
    ext r c
    simp [Matrix.reindex_apply]
  rw [hsub, Matrix.rank_reindex]

/-- For any symmetric lifted-product CSS code (`B₁ = B₂ = B`, `L ≠ 0`), the X-type and Z-type
minimum distances coincide: `d_X = d_Z`. -/
theorem distX_lpCSSCode_symm_eq_distZ {L m n : ℕ} [NeZero L]
    (B : Matrix (Fin m) (Fin n) (QuotRing L)) :
    distX (lpCSSCode B B) = distZ (lpCSSCode B B) := by
  let eR := symmRowEquiv m n L
  let eC := symmColEquiv m n L
  have hZX : lpBinaryCheckZ B B = (lpBinaryCheckX B B).submatrix eR eC :=
    lpBinaryCheckZ_symm_eq_submatrix B
  have hXZ : lpBinaryCheckX B B = (lpBinaryCheckZ B B).submatrix eR.symm eC :=
    lpBinaryCheckX_symm_eq_submatrix B
  have heC_inv : ∀ c, eC (eC c) = c := symmColEquiv_involutive m n L
  have hmulVec : ∀ x : Fin ((n * n + m * m) * L) → ZMod 2,
      lpBinaryCheckZ B B *ᵥ x = 0 ↔ lpBinaryCheckX B B *ᵥ (x ∘ eC) = 0 := by
    intro x
    constructor
    · intro hx
      ext r
      have hr := congrFun hx (eR.symm r)
      simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Pi.zero_apply] at hr ⊢
      rw [hZX] at hr
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at hr
      rw [← hr]
      refine (Equiv.sum_comp eC fun c ↦ lpBinaryCheckX B B r c * x (eC c)).symm.trans ?_
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp [heC_inv c]
    · intro hx
      ext r
      have hr := congrFun hx (eR r)
      simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Pi.zero_apply] at hr ⊢
      rw [hZX]
      simp only [Matrix.submatrix_apply]
      rw [← hr]
      calc ∑ c, lpBinaryCheckX B B (eR r) (eC c) * x c
          = ∑ c, lpBinaryCheckX B B (eR r) (eC c) * x (eC (eC c)) :=
            Finset.sum_congr rfl fun c _ ↦ by rw [heC_inv c]
        _ = ∑ c, lpBinaryCheckX B B (eR r) c * x (eC c) :=
            Equiv.sum_comp eC fun c ↦ lpBinaryCheckX B B (eR r) c * x (eC c)
  have hvecMul : ∀ x : Fin ((n * n + m * m) * L) → ZMod 2,
      (∃ a, a ᵥ* lpBinaryCheckX B B = x) ↔ (∃ b, b ᵥ* lpBinaryCheckZ B B = x ∘ eC) := by
    intro x
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a ∘ eR, ?_⟩
      ext c
      simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Function.comp_apply, hZX,
        Matrix.submatrix_apply]
      exact Equiv.sum_comp eR fun r ↦ a r * lpBinaryCheckX B B r (eC c)
    · rintro ⟨b, hb⟩
      refine ⟨b ∘ eR.symm, ?_⟩
      ext c
      have hc := congrFun hb (eC c)
      simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Function.comp_apply,
        heC_inv c] at hc ⊢
      rw [← hc, hXZ]
      simp only [Matrix.submatrix_apply]
      exact (Equiv.sum_comp eR.symm fun r ↦ b r * lpBinaryCheckZ B B r (eC c)).trans rfl
  change (lpCSSCode B B).distX = (lpCSSCode B B).distZ
  rw [TauCeti.CSSCode.distX_def, TauCeti.CSSCode.distZ_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, TauCeti.CSSCode.mem_codeX_iff, TauCeti.CSSCode.mem_stabX_iff,
    TauCeti.CSSCode.mem_codeZ_iff, TauCeti.CSSCode.mem_stabZ_iff, TauCeti.lpCSSCode_checkX,
    TauCeti.lpCSSCode_checkZ]
  constructor
  · rintro ⟨x, hxCode, hxStab, hwt⟩
    refine ⟨x ∘ eC, (hmulVec x).mp hxCode, fun h ↦ hxStab ((hvecMul x).mpr h), ?_⟩
    rw [hammingNorm_comp_equiv, hwt]
  · rintro ⟨z, hzCode, hzStab, hwt⟩
    have hzz : (z ∘ eC) ∘ eC = z := by
      ext c
      exact congrArg z (heC_inv c)
    refine ⟨z ∘ eC, (hmulVec (z ∘ eC)).mpr (by rwa [hzz]), fun h ↦ hzStab ?_, ?_⟩
    · have h' := (hvecMul (z ∘ eC)).mp h
      rwa [hzz] at h'
    · rw [hammingNorm_comp_equiv, hwt]

/-- For any symmetric lifted-product CSS code (`B₁ = B₂ = B`, `L ≠ 0`), the quantum minimum
distance equals the X-distance (and the Z-distance): `d = d_X = d_Z`. -/
theorem minDist_lpCSSCode_symm_eq_distX {L m n : ℕ} [NeZero L]
    (B : Matrix (Fin m) (Fin n) (QuotRing L)) :
    minDist (lpCSSCode B B) = distX (lpCSSCode B B) := by
  rw [minDist_eq, ← distX_lpCSSCode_symm_eq_distZ B, min_self]

end Papers.arxiv_2609_01305
