module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Andrea Zecchi, Claudio Sanavio,
   Luca Cappelli, Simona Perotto, Alessandro Roggero, Sauro Succi, "Block encoding of sparse
   matrices with a periodic diagonal structure", arXiv:2602.10589 (v1),
   https://arxiv.org/abs/2602.10589v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10589.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.LinearCombinationUnitaries

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Multi-Qubit Block Encoding, Elementary Quantum Gates, and the LCU Framework

This module develops the algebraic Kronecker and block-extraction identities, sub-normalization
operator-norm bounds (`eq:be_definition`), elementary single-qubit and controlled quantum gates
(`eq:unitary_phase_V`, `eq:UA_general`), and the Linear Combination of Unitaries (LCU) framework
(`eq:299`–`eq:314`) from Sections 1–3 of Zecchi et al., *Block encoding of sparse matrices with a
periodic diagonal structure* (`arXiv:2602.10589v1`), bridging canonical `PaperLib` carriers in
`QuantumInformation`.

## Main declarations

- `Papers.arxiv_2602_10589.qubitKron_mul`, `Papers.arxiv_2602_10589.qubitKron_mem_unitaryGroup`,
  `Papers.arxiv_2602_10589.topLeftBlock_qubitKron`,
  `Papers.arxiv_2602_10589.topLeftBlock_ancilla_sandwich`: algebraic Kronecker and top-left
  ancilla-`0` block laws.
- `Papers.arxiv_2602_10589.isBlockEncoding_iff`,
  `Papers.arxiv_2602_10589.isApproxBlockEncoding_iff`,
  `Papers.arxiv_2602_10589.IsBlockEncoding.opNorm_toEuclideanLin_le`,
  `Papers.arxiv_2602_10589.IsBlockEncoding.norm_toEuclideanLin_mulVec_le`,
  `Papers.arxiv_2602_10589.IsBlockEncoding.opNorm_inv_smul_le_one`,
  `Papers.arxiv_2602_10589.IsApproxBlockEncoding.opNorm_toEuclideanLin_le`: canonical
  block-encoding characterizations and $\ell^2$ sub-normalization bounds (`eq:be_definition`).
- `Papers.arxiv_2602_10589.hadamardMat_mem_unitaryGroup`,
  `Papers.arxiv_2602_10589.phaseGateMat_mem_unitaryGroup`,
  `Papers.arxiv_2602_10589.lift1Qubit_mem_unitaryGroup`,
  `Papers.arxiv_2602_10589.ctrl0Gate_mem_unitaryGroup`,
  `Papers.arxiv_2602_10589.ctrl1Gate_mem_unitaryGroup`: single-qubit Hadamard and phase gates
  and controlled-unitary gates with unitarity proofs.
- `Papers.arxiv_2602_10589.lcuSelect`, `Papers.arxiv_2602_10589.lcuOperator`,
  `Papers.arxiv_2602_10589.IsLcuPrep`,
  `Papers.arxiv_2602_10589.isLcuPrep_iff_isLcuStatePrep`,
  `Papers.arxiv_2602_10589.isBlockEncoding_lcuOperator`,
  `Papers.arxiv_2602_10589.isBlockEncoding_lcuBlockEncodings`,
  `Papers.arxiv_2602_10589.isApproxBlockEncoding_lcuBlockEncodings`,
  `Papers.arxiv_2602_10589.exists_lcuPrepUnitary`: LCU `SELECT` and `PREP† · SELECT · PREP`
  circuits, exact and approximate nested block encodings, and state-preparation existence
  (`eq:299`–`eq:314`).

## Source correspondence

- `main.tex` (`arXiv:2602.10589v1`):
  - Section 1: `isBlockEncoding_iff`, `isApproxBlockEncoding_iff`,
    `IsBlockEncoding.opNorm_toEuclideanLin_le`, `IsBlockEncoding.norm_toEuclideanLin_mulVec_le`,
    `IsBlockEncoding.opNorm_inv_smul_le_one`, `IsApproxBlockEncoding.opNorm_toEuclideanLin_le`
  - Section 2:
    `hadamardMat_mem_unitaryGroup`, `phaseGateMat_mem_unitaryGroup`,
    `ctrl0Gate_mem_unitaryGroup`, `ctrl1Gate_mem_unitaryGroup`
  - Section 3 (`\label{sec:be_sparse}`, Equations (23)–(26)): `lcuSelect`, `lcuOperator`,
    `IsLcuPrep`, `isBlockEncoding_lcuOperator`, `isBlockEncoding_lcuBlockEncodings`,
    `isApproxBlockEncoding_lcuBlockEncodings`, `exists_lcuPrepUnitary`

## Formalization Notes

None in this module; see `Papers/arxiv_2602_10589/ErrataWitnesses.lean` and
`Papers/arxiv_2602_10589/README.md` for source notes in later sections.
-/

@[expose] public section

namespace Papers.arxiv_2602_10589

open scoped Matrix Kronecker InnerProductSpace Matrix.Norms.L2Operator
open PaperLib

/-! ### 1. Algebraic Kronecker and top-left block laws -/

/-- Identity law for `qubitKron`. -/
@[simp]
theorem qubitKron_one_one {m n : ℕ} {R : Type*} [MulZeroOneClass R] :
    qubitKron (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R)
      (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) = 1 := by
  rw [qubitKron_def, Matrix.kroneckerReindex_one_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]

/-- Mixed-product law for `qubitKron` over a commutative semiring. -/
theorem qubitKron_mul {m n : ℕ} {R : Type*} [CommSemiring R]
    (A₁ A₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R)
    (B₁ B₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    qubitKron (A₁ * A₂) (B₁ * B₂) = qubitKron A₁ B₁ * qubitKron A₂ B₂ := by
  rw [qubitKron_def, Matrix.kroneckerReindex_mul, qubitKron_def, qubitKron_def]
  exact (Matrix.submatrix_mul_equiv _ _ _ (finCongr (pow_add 2 m n)) _).symm

/-- Left additivity of `qubitKron`. -/
theorem qubitKron_add_left {m n : ℕ} {R : Type*} [Distrib R]
    (A₁ A₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R)
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    qubitKron (A₁ + A₂) B = qubitKron A₁ B + qubitKron A₂ B := by
  ext i j
  simp [qubitKron_def, Matrix.reindex_apply, Matrix.kroneckerReindex_add_left]

/-- Right additivity of `qubitKron`. -/
theorem qubitKron_add_right {m n : ℕ} {R : Type*} [Distrib R]
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R)
    (B₁ B₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    qubitKron A (B₁ + B₂) = qubitKron A B₁ + qubitKron A B₂ := by
  ext i j
  simp [qubitKron_def, Matrix.reindex_apply, Matrix.kroneckerReindex_add_right]

/-- Left scalar multiplication distributes out of `qubitKron`. -/
theorem smul_qubitKron {m n : ℕ} {R S : Type*} [Mul S] [SMul R S] [IsScalarTower R S S]
    (c : R) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) S)
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) S) :
    qubitKron (c • A) B = c • qubitKron A B := by
  ext i j
  simp [qubitKron_def, Matrix.reindex_apply, Matrix.smul_kroneckerReindex]

/-- Right scalar multiplication distributes out of `qubitKron`. -/
theorem qubitKron_smul {m n : ℕ} {R S : Type*} [Mul S] [SMul R S] [SMulCommClass R S S]
    (c : R) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) S)
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) S) :
    qubitKron A (c • B) = c • qubitKron A B := by
  ext i j
  simp [qubitKron_def, Matrix.reindex_apply, Matrix.kroneckerReindex_smul]

/-- Conjugate transpose distributes across `qubitKron` over `ℂ`. -/
theorem qubitKron_conjTranspose {m n : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (qubitKron A B)ᴴ = qubitKron Aᴴ Bᴴ := by
  ext i j
  simp [qubitKron_def, Matrix.reindex_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerReindex_apply]

/-- The Kronecker product `qubitKron A B` of two unitary matrices is unitary. -/
theorem qubitKron_mem_unitaryGroup {m n : ℕ}
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} {B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    qubitKron A B ∈ Matrix.unitaryGroup (Fin (2 ^ (m + n))) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, qubitKron_conjTranspose,
    ← qubitKron_mul]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hA hB
  rw [hA, hB, qubitKron_one_one]

/-- Top-left block of `qubitKron A B` equals `A 0 0 • B`. -/
@[simp]
theorem topLeftBlock_qubitKron (m n : ℕ) {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    topLeftBlock m n (qubitKron A B) =
      A ⟨0, Nat.two_pow_pos m⟩ ⟨0, Nat.two_pow_pos m⟩ • B := by
  ext i j
  simp

/-- Top-left block commutes with matrix addition. -/
theorem topLeftBlock_add (m n : ℕ) {R : Type*} [Add R]
    (U V : Matrix (Fin (2 ^ (m + n))) (Fin (2 ^ (m + n))) R) :
    topLeftBlock m n (U + V) = topLeftBlock m n U + topLeftBlock m n V := by
  ext i j
  rfl

/-- Top-left block commutes with scalar multiplication. -/
theorem topLeftBlock_smul (m n : ℕ) {R S : Type*} [SMul R S]
    (c : R) (U : Matrix (Fin (2 ^ (m + n))) (Fin (2 ^ (m + n))) S) :
    topLeftBlock m n (c • U) = c • topLeftBlock m n U := by
  ext i j
  rfl

/-- Top-left block of `(qubitKron A 1) * U * (qubitKron B 1)` expands as a double sum over
ancilla indices `a, b : Fin (2 ^ m)`. -/
theorem topLeftBlock_ancilla_sandwich (m n : ℕ)
    (A B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (U : Matrix (Fin (2 ^ (m + n))) (Fin (2 ^ (m + n))) ℂ) (i j : Fin (2 ^ n)) :
    topLeftBlock m n (qubitKron A 1 * U * qubitKron B 1) i j =
      ∑ a : Fin (2 ^ m), ∑ b : Fin (2 ^ m),
        A ⟨0, Nat.two_pow_pos m⟩ a *
          U ((qubitSplitEquiv m n).symm (a, i)) ((qubitSplitEquiv m n).symm (b, j)) *
          B b ⟨0, Nat.two_pow_pos m⟩ := by
  rw [topLeftBlock_apply, Matrix.mul_apply]
  have hsum1 :
      (∑ k : Fin (2 ^ (m + n)),
        (qubitKron A (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * U)
          ((qubitSplitEquiv m n).symm (⟨0, Nat.two_pow_pos m⟩, i)) k *
        qubitKron B (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) k
          ((qubitSplitEquiv m n).symm (⟨0, Nat.two_pow_pos m⟩, j))) =
      ∑ p : Fin (2 ^ m) × Fin (2 ^ n),
        (qubitKron A (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * U)
          ((qubitSplitEquiv m n).symm (⟨0, Nat.two_pow_pos m⟩, i))
          ((qubitSplitEquiv m n).symm p) *
        qubitKron B (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          ((qubitSplitEquiv m n).symm p)
          ((qubitSplitEquiv m n).symm (⟨0, Nat.two_pow_pos m⟩, j)) :=
    (Equiv.sum_comp (qubitSplitEquiv m n).symm _).symm
  rw [hsum1, Fintype.sum_prod_type]
  have hb : ∀ b : Fin (2 ^ m),
      (∑ l : Fin (2 ^ n),
        (qubitKron A (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * U)
          ((qubitSplitEquiv m n).symm (⟨0, Nat.two_pow_pos m⟩, i))
          ((qubitSplitEquiv m n).symm (b, l)) *
        qubitKron B (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          ((qubitSplitEquiv m n).symm (b, l))
          ((qubitSplitEquiv m n).symm (⟨0, Nat.two_pow_pos m⟩, j))) =
      (qubitKron A (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * U)
        ((qubitSplitEquiv m n).symm (⟨0, Nat.two_pow_pos m⟩, i))
        ((qubitSplitEquiv m n).symm (b, j)) *
        B b ⟨0, Nat.two_pow_pos m⟩ := by
    intro b
    refine (Finset.sum_eq_single j (fun l _ hlj ↦ ?_)
      (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_
    · rw [qubitKron_apply_symm, Matrix.one_apply_ne hlj, mul_zero, mul_zero]
    · rw [qubitKron_apply_symm, Matrix.one_apply_eq, mul_one]
  simp_rw [hb]
  have ha : ∀ b : Fin (2 ^ m),
      (qubitKron A (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * U)
        ((qubitSplitEquiv m n).symm (⟨0, Nat.two_pow_pos m⟩, i))
        ((qubitSplitEquiv m n).symm (b, j)) =
      ∑ a : Fin (2 ^ m),
        A ⟨0, Nat.two_pow_pos m⟩ a *
          U ((qubitSplitEquiv m n).symm (a, i)) ((qubitSplitEquiv m n).symm (b, j)) := by
    intro b
    rw [Matrix.mul_apply]
    have hsum2 :
        (∑ k : Fin (2 ^ (m + n)),
          qubitKron A (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
            ((qubitSplitEquiv m n).symm (⟨0, Nat.two_pow_pos m⟩, i)) k *
          U k ((qubitSplitEquiv m n).symm (b, j))) =
        ∑ p : Fin (2 ^ m) × Fin (2 ^ n),
          qubitKron A (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
            ((qubitSplitEquiv m n).symm (⟨0, Nat.two_pow_pos m⟩, i))
            ((qubitSplitEquiv m n).symm p) *
          U ((qubitSplitEquiv m n).symm p) ((qubitSplitEquiv m n).symm (b, j)) :=
      (Equiv.sum_comp (qubitSplitEquiv m n).symm _).symm
    rw [hsum2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine (Finset.sum_eq_single i (fun l _ hli ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
    · rw [qubitKron_apply_symm, Matrix.one_apply_ne hli.symm, mul_zero, zero_mul]
    · rw [qubitKron_apply_symm, Matrix.one_apply_eq, mul_one]
  simp_rw [ha]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul]

/-! ### 2. Canonical carrier bridges and sub-normalization bounds (`eq:be_definition`) -/

/-- Unfolding characterization of `IsBlockEncoding` (`eq:be_definition`), bridging
`QuantumInformation.IsUnitaryBlockEncoding`. -/
theorem isBlockEncoding_iff (m n : ℕ) (α : ℝ)
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (U : Matrix (Fin (2 ^ (m + n))) (Fin (2 ^ (m + n))) ℂ) :
    IsBlockEncoding m n α A U ↔
      0 < α ∧
        U ∈ Matrix.unitaryGroup (Fin (2 ^ (m + n))) ℂ ∧
        topLeftBlock m n U = ((1 / α : ℝ) : ℂ) • A := by
  have h1 :
      QuantumInformation.IsUnitaryBlockEncoding
          (U.reindex (qubitSplitEquiv m n) (qubitSplitEquiv m n))
          (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)) A α ↔
        0 < α ∧
          U ∈ Matrix.unitaryGroup (Fin (2 ^ (m + n))) ℂ ∧
          topLeftBlock m n U = ((1 / α : ℝ) : ℂ) • A := by
    rw [QuantumInformation.isUnitaryBlockEncoding_iff,
      QuantumInformation.reindex_mem_unitaryGroup_iff]
    simp only [one_div]
    rfl
  exact h1

/-- Unfolding characterization of `IsApproxBlockEncoding`, bridging
`QuantumInformation.IsBlockEncoding`. -/
theorem isApproxBlockEncoding_iff (m n : ℕ) (α ε : ℝ)
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (U : Matrix (Fin (2 ^ (m + n))) (Fin (2 ^ (m + n))) ℂ) :
    IsApproxBlockEncoding m n α ε A U ↔
      0 ≤ α ∧ 0 ≤ ε ∧
        U ∈ Matrix.unitaryGroup (Fin (2 ^ (m + n))) ℂ ∧
        ‖A - (α : ℂ) • topLeftBlock m n U‖ ≤ ε := by
  have h1 :
      QuantumInformation.IsBlockEncoding (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)) α ε
          (U.reindex (qubitSplitEquiv m n) (qubitSplitEquiv m n)) A ↔
        0 ≤ α ∧ 0 ≤ ε ∧
          U ∈ Matrix.unitaryGroup (Fin (2 ^ (m + n))) ℂ ∧
          ‖A - (α : ℂ) • topLeftBlock m n U‖ ≤ ε := by
    rw [QuantumInformation.isBlockEncoding_iff, QuantumInformation.reindex_mem_unitaryGroup_iff]
    rfl
  exact h1

/-- Operator-norm form of the sub-normalization bound (`eq:be_definition`):
$\|A\|_{\mathrm{op}} \le \alpha$. -/
theorem IsBlockEncoding.opNorm_toEuclideanLin_le {m n : ℕ} {α : ℝ}
    {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {U : Matrix (Fin (2 ^ (m + n))) (Fin (2 ^ (m + n))) ℂ}
    (h : IsBlockEncoding m n α A U) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ ≤ α :=
  h.l2_opNorm_le

/-- Vector form of the sub-normalization bound (`eq:be_definition`):
$\|A v\|_2 \le \alpha \|v\|_2$ for every $v \in \ell^2(\mathrm{Fin}(2^n), \mathbb{C})$. -/
theorem IsBlockEncoding.norm_toEuclideanLin_mulVec_le {m n : ℕ} {α : ℝ}
    {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {U : Matrix (Fin (2 ^ (m + n))) (Fin (2 ^ (m + n))) ℂ}
    (h : IsBlockEncoding m n α A U) (v : EuclideanSpace ℂ (Fin (2 ^ n))) :
    ‖Matrix.toEuclideanLin A v‖ ≤ α * ‖v‖ :=
  (A.l2_opNorm_mulVec v).trans
    (mul_le_mul_of_nonneg_right h.opNorm_toEuclideanLin_le (norm_nonneg v))

/-- Normalized block bound (`eq:be_definition`, `main.tex` line 78):
$\|A / \alpha\|_{\mathrm{op}} \le 1$. -/
theorem IsBlockEncoding.opNorm_inv_smul_le_one {m n : ℕ} {α : ℝ}
    {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {U : Matrix (Fin (2 ^ (m + n))) (Fin (2 ^ (m + n))) ℂ}
    (h : IsBlockEncoding m n α A U) :
    ‖((1 / α : ℝ) : ℂ) • A‖ ≤ 1 := by
  have hblk := QuantumInformation.l2_opNorm_topLeftBlock_le_one h.mem_unitaryGroup
    (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m))
  rwa [h.topLeftBlock_eq, ← one_div] at hblk

/-- Approximate block-encoding sub-normalization bound:
$\|A\|_{\mathrm{op}} \le \alpha + \varepsilon$. -/
theorem IsApproxBlockEncoding.opNorm_toEuclideanLin_le {m n : ℕ} {α ε : ℝ}
    {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {U : Matrix (Fin (2 ^ (m + n))) (Fin (2 ^ (m + n))) ℂ}
    (h : IsApproxBlockEncoding m n α ε A U) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ ≤ α + ε :=
  h.l2_opNorm_le

/-! ### 3. Elementary single-qubit and controlled quantum gates -/

/-- Definitional identification of `hadamardMat` with `QuantumInformation.hadamardMat`. -/
theorem hadamardMat_def : hadamardMat = QuantumInformation.hadamardMat :=
  rfl

/-- Conjugate transpose of `hadamardMat` equals `hadamardMat` itself. -/
@[simp]
theorem hadamardMat_conjTranspose : hadamardMatᴴ = hadamardMat :=
  QuantumInformation.hadamardMat_isHermitian.eq

/-- The Hadamard gate squares to the $2 \times 2$ identity matrix: $H^2 = I$. -/
theorem hadamardMat_mul_self : hadamardMat * hadamardMat = 1 :=
  QuantumInformation.hadamardMat_mul_self

/-- The Hadamard gate `hadamardMat` lies in `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem hadamardMat_mem_unitaryGroup : hadamardMat ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  QuantumInformation.hadamardMat_mem_unitaryGroup

/-- Phase gates compose additively: $P(\theta_1) P(\theta_2) = P(\theta_1 + \theta_2)$. -/
theorem phaseGateMat_mul (θ₁ θ₂ : ℝ) :
    phaseGateMat θ₁ * phaseGateMat θ₂ = phaseGateMat (θ₁ + θ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add, mul_add]

/-- Conjugate transpose of $P(\theta)$ equals $P(-\theta)$. -/
@[simp]
theorem phaseGateMat_conjTranspose (θ : ℝ) :
    (phaseGateMat θ)ᴴ = phaseGateMat (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, ← Complex.exp_conj, mul_comm]

/-- Every single-qubit phase gate `phaseGateMat θ` lies in `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem phaseGateMat_mem_unitaryGroup (θ : ℝ) :
    phaseGateMat θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, phaseGateMat_conjTranspose,
    phaseGateMat_mul, add_neg_cancel]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Lifting a $2 \times 2$ unitary matrix onto `Fin (2 ^ 1)` preserves unitarity. -/
theorem lift1Qubit_mem_unitaryGroup {G : Matrix (Fin 2) (Fin 2) ℂ}
    (hG : G ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    lift1Qubit G ∈ Matrix.unitaryGroup (Fin (2 ^ 1)) ℂ :=
  (QuantumInformation.reindex_mem_unitaryGroup_iff (finCongr (pow_one 2)).symm G).mpr hG

/-- Block entry evaluation of `ctrl0Gate U₀ U₁`. -/
@[simp, grind =]
theorem ctrl0Gate_apply_zero_zero {n : ℕ}
    (U₀ U₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (i j : Fin (2 ^ n)) :
    ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (0, i))
      ((qubitSplitEquiv 1 n).symm (0, j)) = U₀ i j := by
  rw [ctrl0Gate_def, Matrix.add_apply, qubitKron_apply_symm, qubitKron_apply_symm]
  simp only [Matrix.single_apply, Fin.isValue, and_self, ↓reduceIte, one_mul, one_ne_zero,
    zero_mul, add_zero]

@[simp, grind =]
theorem ctrl0Gate_apply_zero_one {n : ℕ}
    (U₀ U₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (i j : Fin (2 ^ n)) :
    ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (0, i))
      ((qubitSplitEquiv 1 n).symm (1, j)) = 0 := by
  have h01 : (0 : Fin (2 ^ 1)) ≠ 1 := by decide
  rw [ctrl0Gate_def, Matrix.add_apply, qubitKron_apply_symm, qubitKron_apply_symm]
  simp [h01, h01.symm]

@[simp, grind =]
theorem ctrl0Gate_apply_one_zero {n : ℕ}
    (U₀ U₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (i j : Fin (2 ^ n)) :
    ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (1, i))
      ((qubitSplitEquiv 1 n).symm (0, j)) = 0 := by
  have h01 : (0 : Fin (2 ^ 1)) ≠ 1 := by decide
  rw [ctrl0Gate_def, Matrix.add_apply, qubitKron_apply_symm, qubitKron_apply_symm]
  simp [h01, h01.symm]

@[simp, grind =]
theorem ctrl0Gate_apply_one_one {n : ℕ}
    (U₀ U₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (i j : Fin (2 ^ n)) :
    ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (1, i))
      ((qubitSplitEquiv 1 n).symm (1, j)) = U₁ i j := by
  have h01 : (0 : Fin (2 ^ 1)) ≠ 1 := by decide
  rw [ctrl0Gate_def, Matrix.add_apply, qubitKron_apply_symm, qubitKron_apply_symm]
  simp [h01]

/-- `ctrl0Gate U₀ U₁` is unitary whenever `U₀` and `U₁` are unitary. -/
theorem ctrl0Gate_mem_unitaryGroup {n : ℕ}
    {U₀ U₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h₀ : U₀ ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (h₁ : U₁ ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    ctrl0Gate U₀ U₁ ∈ Matrix.unitaryGroup (Fin (2 ^ (1 + n))) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at h₀ h₁ ⊢
  ext p q
  obtain ⟨⟨a, i⟩, rfl⟩ := (qubitSplitEquiv 1 n).symm.surjective p
  obtain ⟨⟨b, j⟩, rfl⟩ := (qubitSplitEquiv 1 n).symm.surjective q
  rw [Matrix.mul_apply]
  have hsum :
      (∑ k : Fin (2 ^ (1 + n)),
        ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (a, i)) k *
          (ctrl0Gate U₀ U₁)ᴴ k ((qubitSplitEquiv 1 n).symm (b, j))) =
      ∑ r : Fin (2 ^ 1) × Fin (2 ^ n),
        ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (a, i)) ((qubitSplitEquiv 1 n).symm r) *
          (ctrl0Gate U₀ U₁)ᴴ ((qubitSplitEquiv 1 n).symm r) ((qubitSplitEquiv 1 n).symm (b, j)) :=
    (Equiv.sum_comp (qubitSplitEquiv 1 n).symm
      (fun k ↦ ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (a, i)) k *
        (ctrl0Gate U₀ U₁)ᴴ k ((qubitSplitEquiv 1 n).symm (b, j)))).symm
  have hsum2 : ∀ f : Fin (2 ^ 1) → ℂ, (∑ x : Fin (2 ^ 1), f x) = f 0 + f 1 := by
    intro f
    rw [← Equiv.sum_comp (finCongr (pow_one 2)).symm f, Fin.sum_univ_two]
    rfl
  rw [hsum, Fintype.sum_prod_type, hsum2]
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq]
  have h00 : ∀ x y, ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (0, x))
      ((qubitSplitEquiv 1 n).symm (0, y)) = U₀ x y := ctrl0Gate_apply_zero_zero U₀ U₁
  have h01 : ∀ x y, ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (0, x))
      ((qubitSplitEquiv 1 n).symm (1, y)) = 0 := ctrl0Gate_apply_zero_one U₀ U₁
  have h10 : ∀ x y, ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (1, x))
      ((qubitSplitEquiv 1 n).symm (0, y)) = 0 := ctrl0Gate_apply_one_zero U₀ U₁
  have h11 : ∀ x y, ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (1, x))
      ((qubitSplitEquiv 1 n).symm (1, y)) = U₁ x y := ctrl0Gate_apply_one_one U₀ U₁
  rcases a with ⟨_ | _ | a, ha⟩ <;> rcases b with ⟨_ | _ | b, hb⟩
  · change ∑ y, ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (0, i))
        ((qubitSplitEquiv 1 n).symm (0, y)) *
      star (ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (0, j))
        ((qubitSplitEquiv 1 n).symm (0, y))) +
      ∑ y, ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (0, i))
        ((qubitSplitEquiv 1 n).symm (1, y)) *
      star (ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (0, j))
        ((qubitSplitEquiv 1 n).symm (1, y))) =
      if (0 : Fin (2 ^ 1)) = 0 ∧ i = j then 1 else 0
    simp only [h00, h01, mul_zero, star_zero, Finset.sum_const_zero, add_zero, true_and]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congr_fun (congr_fun h₀ i) j
  · change ∑ y, ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (0, i))
        ((qubitSplitEquiv 1 n).symm (0, y)) *
      star (ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (1, j))
        ((qubitSplitEquiv 1 n).symm (0, y))) +
      ∑ y, ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (0, i))
        ((qubitSplitEquiv 1 n).symm (1, y)) *
      star (ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (1, j))
        ((qubitSplitEquiv 1 n).symm (1, y))) =
      if (0 : Fin (2 ^ 1)) = 1 ∧ i = j then 1 else 0
    simp [h00, h01, h10, h11]
  · omega
  · change ∑ y, ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (1, i))
        ((qubitSplitEquiv 1 n).symm (0, y)) *
      star (ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (0, j))
        ((qubitSplitEquiv 1 n).symm (0, y))) +
      ∑ y, ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (1, i))
        ((qubitSplitEquiv 1 n).symm (1, y)) *
      star (ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (0, j))
        ((qubitSplitEquiv 1 n).symm (1, y))) =
      if (1 : Fin (2 ^ 1)) = 0 ∧ i = j then 1 else 0
    simp [h00, h01, h10, h11]
  · change ∑ y, ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (1, i))
        ((qubitSplitEquiv 1 n).symm (0, y)) *
      star (ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (1, j))
        ((qubitSplitEquiv 1 n).symm (0, y))) +
      ∑ y, ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (1, i))
        ((qubitSplitEquiv 1 n).symm (1, y)) *
      star (ctrl0Gate U₀ U₁ ((qubitSplitEquiv 1 n).symm (1, j))
        ((qubitSplitEquiv 1 n).symm (1, y))) =
      if (1 : Fin (2 ^ 1)) = 1 ∧ i = j then 1 else 0
    simp only [h10, h11, mul_zero, star_zero, Finset.sum_const_zero, zero_add, true_and]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congr_fun (congr_fun h₁ i) j
  · omega
  · omega
  · omega
  · omega

/-- `ctrl1Gate U` is unitary whenever `U` is unitary. -/
theorem ctrl1Gate_mem_unitaryGroup {n : ℕ}
    {U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    ctrl1Gate U ∈ Matrix.unitaryGroup (Fin (2 ^ (1 + n))) ℂ :=
  ctrl0Gate_mem_unitaryGroup (Submonoid.one_mem _) hU

/-! ### 4. Linear Combination of Unitaries (LCU) framework (`eq:299`–`eq:314`) -/

/-- Multi-qubit LCU `SELECT` unitary (`eq:309`):
$\mathrm{SELECT} = \sum_{j = 0}^{2^a - 1} |j\rangle\langle j| \otimes U_j$. -/
def lcuSelect (a n : ℕ)
    (U : Fin (2 ^ a) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ (a + n))) (Fin (2 ^ (a + n))) ℂ :=
  ∑ j : Fin (2 ^ a), qubitKron (Matrix.single j j 1) (U j)

/-- Block-entry evaluation of `lcuSelect`. -/
@[simp, grind =]
theorem lcuSelect_apply_symm (a n : ℕ)
    (U : Fin (2 ^ a) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (b₁ b₂ : Fin (2 ^ a)) (i j : Fin (2 ^ n)) :
    lcuSelect a n U ((qubitSplitEquiv a n).symm (b₁, i)) ((qubitSplitEquiv a n).symm (b₂, j)) =
      if b₁ = b₂ then U b₁ i j else 0 := by
  simp only [lcuSelect, Matrix.sum_apply, qubitKron_apply_symm, Matrix.single_apply]
  by_cases h : b₁ = b₂
  · subst h
    refine (Finset.sum_eq_single b₁ (fun c _ hc ↦ ?_)
      (fun hb ↦ absurd (Finset.mem_univ b₁) hb)).trans ?_
    · simp [hc]
    · simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hc : c = b₁
    · subst hc
      simp [h]
    · simp [hc]

private theorem reindex_qubitKron (a n : ℕ)
    (A : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ)
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (qubitKron A B).reindex (qubitSplitEquiv a n) (qubitSplitEquiv a n) = A ⊗ₖ B := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

private theorem reindex_mul_equiv {α β 𝕜 : Type*} [Fintype α] [Fintype β]
    [NonUnitalNonAssocSemiring 𝕜] (e : α ≃ β) (M N : Matrix α α 𝕜) :
    (M * N).reindex e e = M.reindex e e * N.reindex e e := by
  ext p q
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e.symm (fun k ↦ M (e.symm p) k * N k (e.symm q))).symm

private theorem reindex_lcuSelect (a n : ℕ)
    (U : Fin (2 ^ a) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (lcuSelect a n U).reindex (qubitSplitEquiv a n) (qubitSplitEquiv a n) =
      QuantumInformation.lcuSelect U := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

/-- `lcuSelect a n U` is unitary whenever each branch `U j` is unitary. -/
theorem lcuSelect_mem_unitaryGroup (a n : ℕ)
    {U : Fin (2 ^ a) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hU : ∀ j : Fin (2 ^ a), U j ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    lcuSelect a n U ∈ Matrix.unitaryGroup (Fin (2 ^ (a + n))) ℂ := by
  rw [← QuantumInformation.reindex_mem_unitaryGroup_iff (qubitSplitEquiv a n), reindex_lcuSelect]
  exact QuantumInformation.lcuSelect_mem_unitaryGroup hU

/-- Complete LCU block-encoding circuit (`eq:313`):
$(\mathrm{PREP}^\dagger \otimes I) \, \mathrm{SELECT} \, (\mathrm{PREP} \otimes I)$. -/
def lcuOperator (a n : ℕ)
    (PREP : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ)
    (U : Fin (2 ^ a) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ (a + n))) (Fin (2 ^ (a + n))) ℂ :=
  qubitKron PREPᴴ 1 * lcuSelect a n U * qubitKron PREP 1

private theorem reindex_lcuOperator (a n : ℕ)
    (PREP : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ)
    (U : Fin (2 ^ a) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (lcuOperator a n PREP U).reindex (qubitSplitEquiv a n) (qubitSplitEquiv a n) =
      QuantumInformation.lcuCircuit PREP U := by
  rw [lcuOperator, reindex_mul_equiv, reindex_mul_equiv, reindex_qubitKron, reindex_lcuSelect,
    reindex_qubitKron, QuantumInformation.lcuCircuit_def]

/-- Predicate asserting that `PREP` prepares the square-root LCU state
$\mathrm{PREP}|0\rangle = \sum_{j = 0}^{2^a - 1} \sqrt{w_j / \alpha} |j\rangle$
(`eq:305`). -/
def IsLcuPrep (a : ℕ) (w : Fin (2 ^ a) → ℝ) (α : ℝ)
    (PREP : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ) : Prop :=
  0 < α ∧
    (∀ j, 0 ≤ w j) ∧
    (∑ j : Fin (2 ^ a), w j) = α ∧
    PREP ∈ Matrix.unitaryGroup (Fin (2 ^ a)) ℂ ∧
    ∀ j : Fin (2 ^ a), PREP j ⟨0, Nat.two_pow_pos a⟩ = (Real.sqrt (w j / α) : ℂ)

/-- Equivalence between `IsLcuPrep` and `QuantumInformation.IsLcuStatePrep`. -/
theorem isLcuPrep_iff_isLcuStatePrep (a : ℕ) (w : Fin (2 ^ a) → ℝ) (α : ℝ)
    (PREP : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ) :
    IsLcuPrep a w α PREP ↔
      QuantumInformation.IsLcuStatePrep ⟨0, Nat.two_pow_pos a⟩ w α PREP :=
  Iff.rfl

/-- Main LCU block-encoding theorem (`eq:313`): if `PREP` prepares the weights `w` summing to
$\alpha > 0$ and each `U j` is unitary, then `lcuOperator a n PREP U` is an exact
$(\alpha, a)$-block encoding of $\sum_{j} w_j U_j$. -/
theorem isBlockEncoding_lcuOperator (a n : ℕ)
    {w : Fin (2 ^ a) → ℝ} {α : ℝ}
    {PREP : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ}
    {U : Fin (2 ^ a) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hprep : IsLcuPrep a w α PREP)
    (hU : ∀ j : Fin (2 ^ a), U j ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    IsBlockEncoding a n α
      (∑ j : Fin (2 ^ a), (w j : ℂ) • U j)
      (lcuOperator a n PREP U) := by
  have h1 :
      IsBlockEncoding a n α
          (∑ j : Fin (2 ^ a), (w j : ℂ) • U j)
          (lcuOperator a n PREP U) =
        QuantumInformation.IsUnitaryBlockEncoding
          ((lcuOperator a n PREP U).reindex (qubitSplitEquiv a n) (qubitSplitEquiv a n))
          (⟨0, Nat.two_pow_pos a⟩ : Fin (2 ^ a))
          (∑ j : Fin (2 ^ a), (w j : ℂ) • U j) α := rfl
  rw [h1, reindex_lcuOperator]
  exact QuantumInformation.isUnitaryBlockEncoding_lcu hprep hU

private theorem reindex_kronecker_one_right {ι κ₁ κ₂ : Type*}
    [DecidableEq κ₁] [DecidableEq κ₂]
    (P : Matrix ι ι ℂ) (e : κ₁ ≃ κ₂) :
    (P ⊗ₖ (1 : Matrix κ₁ κ₁ ℂ)).reindex
        ((Equiv.refl ι).prodCongr e) ((Equiv.refl ι).prodCongr e) =
      P ⊗ₖ (1 : Matrix κ₂ κ₂ ℂ) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

private theorem reindex_lcuSelect_system {ι κ₁ κ₂ : Type*} [DecidableEq ι]
    (W : ι → Matrix κ₁ κ₁ ℂ) (e : κ₁ ≃ κ₂) :
    (QuantumInformation.lcuSelect W).reindex
        ((Equiv.refl ι).prodCongr e) ((Equiv.refl ι).prodCongr e) =
      QuantumInformation.lcuSelect (fun j ↦ (W j).reindex e e) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private theorem lcuCircuit_reindex_system (a b n : ℕ)
    (PREP : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ)
    (W : Fin (2 ^ a) → Matrix (Fin (2 ^ (b + n))) (Fin (2 ^ (b + n))) ℂ) :
    QuantumInformation.lcuCircuit PREP
        (fun j ↦ (W j).reindex (qubitSplitEquiv b n) (qubitSplitEquiv b n)) =
      (QuantumInformation.lcuCircuit PREP W).reindex
        ((Equiv.refl _).prodCongr (qubitSplitEquiv b n))
        ((Equiv.refl _).prodCongr (qubitSplitEquiv b n)) := by
  rw [QuantumInformation.lcuCircuit_def, QuantumInformation.lcuCircuit_def,
    reindex_mul_equiv, reindex_mul_equiv, reindex_kronecker_one_right,
    reindex_lcuSelect_system, reindex_kronecker_one_right]

private theorem qubitSplitEquiv_symm_val (x y : ℕ) (p : Fin (2 ^ x) × Fin (2 ^ y)) :
    ((qubitSplitEquiv x y).symm p : ℕ) = (p.2 : ℕ) + 2 ^ y * (p.1 : ℕ) := by
  have hdef : qubitSplitEquiv x y = (finCongr (pow_add 2 x y)).trans finProdFinEquiv.symm := rfl
  rw [hdef]
  simp [finProdFinEquiv]

private theorem qubitSplitEquiv_fst_val (x y : ℕ) (z : Fin (2 ^ (x + y))) :
    ((qubitSplitEquiv x y z).1 : ℕ) = (z : ℕ) / 2 ^ y := by
  have hdef : qubitSplitEquiv x y = (finCongr (pow_add 2 x y)).trans finProdFinEquiv.symm := rfl
  rw [hdef]
  simp [finProdFinEquiv]

private theorem qubitSplitEquiv_snd_val (x y : ℕ) (z : Fin (2 ^ (x + y))) :
    ((qubitSplitEquiv x y z).2 : ℕ) = (z : ℕ) % 2 ^ y := by
  have hdef : qubitSplitEquiv x y = (finCongr (pow_add 2 x y)).trans finProdFinEquiv.symm := rfl
  rw [hdef]
  simp [finProdFinEquiv]

private theorem nestedQubitEquiv_index_eq (a b n : ℕ) (ab : Fin (2 ^ (a + b))) (i : Fin (2 ^ n)) :
    finCongr (congrArg (2 ^ ·) (add_assoc a b n))
        ((qubitSplitEquiv (a + b) n).symm (ab, i)) =
      (qubitSplitEquiv a (b + n)).symm
        ((qubitSplitEquiv a b ab).1,
          (qubitSplitEquiv b n).symm ((qubitSplitEquiv a b ab).2, i)) := by
  apply Fin.ext
  have hlhs :
      ((finCongr (congrArg (2 ^ ·) (add_assoc a b n))
          ((qubitSplitEquiv (a + b) n).symm (ab, i)) :
        Fin (2 ^ (a + (b + n)))) : ℕ) = (i : ℕ) + 2 ^ n * (ab : ℕ) := by
    simpa using qubitSplitEquiv_symm_val (a + b) n (ab, i)
  have hrhs :
      (((qubitSplitEquiv a (b + n)).symm
          ((qubitSplitEquiv a b ab).1,
            (qubitSplitEquiv b n).symm ((qubitSplitEquiv a b ab).2, i)) :
          Fin (2 ^ (a + (b + n)))) : ℕ) =
        ((i : ℕ) + 2 ^ n * ((ab : ℕ) % 2 ^ b)) + 2 ^ (b + n) * ((ab : ℕ) / 2 ^ b) := by
    rw [qubitSplitEquiv_symm_val, qubitSplitEquiv_symm_val,
      qubitSplitEquiv_fst_val, qubitSplitEquiv_snd_val]
  rw [hlhs, hrhs]
  set k : ℕ := ab.val
  have hdiv : k % 2 ^ b + 2 ^ b * (k / 2 ^ b) = k := Nat.mod_add_div _ _
  calc
    (i : ℕ) + 2 ^ n * k
      = (i : ℕ) + 2 ^ n * (k % 2 ^ b + 2 ^ b * (k / 2 ^ b)) := by rw [hdiv]
    _ = ((i : ℕ) + 2 ^ n * (k % 2 ^ b)) + 2 ^ (b + n) * (k / 2 ^ b) := by
          rw [pow_add]
          ring

private theorem nestedQubitEquiv_reindex (a b n : ℕ)
    (M : Matrix (Fin (2 ^ (a + (b + n)))) (Fin (2 ^ (a + (b + n)))) ℂ) :
    (M.reindex (finCongr (congrArg (2 ^ ·) (add_assoc a b n))).symm
        (finCongr (congrArg (2 ^ ·) (add_assoc a b n))).symm).reindex
        (qubitSplitEquiv (a + b) n) (qubitSplitEquiv (a + b) n) =
      (((M.reindex (qubitSplitEquiv a (b + n)) (qubitSplitEquiv a (b + n))).reindex
        ((Equiv.refl _).prodCongr (qubitSplitEquiv b n))
        ((Equiv.refl _).prodCongr (qubitSplitEquiv b n))).reindex
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).reindex
        ((qubitSplitEquiv a b).symm.prodCongr (Equiv.refl _))
        ((qubitSplitEquiv a b).symm.prodCongr (Equiv.refl _)) := by
  ext ⟨ab, i⟩ ⟨ab', j⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.symm_symm, Prod.map_apply, Equiv.refl_apply]
  congr 1 <;> exact nestedQubitEquiv_index_eq a b n _ _

private theorem qubitSplitEquiv_zero_pair (a b : ℕ) :
    (qubitSplitEquiv a b) ⟨0, Nat.two_pow_pos (a + b)⟩ =
      (⟨0, Nat.two_pow_pos a⟩, ⟨0, Nat.two_pow_pos b⟩) := by
  ext
  · simp [qubitSplitEquiv_fst_val]
  · simp [qubitSplitEquiv_snd_val]

/-- Nested LCU of $(1, b)$-block encodings (`fig:lc_circuit`, `fig:lc_additional`, `eq:368`):
if each $W_j \in \mathrm{U}(2^{b+n})$ is a $(1, b)$-block encoding of $A_j$, then
`lcuOperator a (b + n) PREP W` reindexed onto `Fin (2 ^ ((a + b) + n))` is an
$(\alpha, a + b)$-block encoding of $\sum_j w_j A_j$. -/
theorem isBlockEncoding_lcuBlockEncodings (a b n : ℕ)
    {w : Fin (2 ^ a) → ℝ} {α : ℝ}
    {PREP : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ}
    {A : Fin (2 ^ a) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {W : Fin (2 ^ a) → Matrix (Fin (2 ^ (b + n))) (Fin (2 ^ (b + n))) ℂ}
    (hprep : IsLcuPrep a w α PREP)
    (hW : ∀ j : Fin (2 ^ a), IsBlockEncoding b n 1 (A j) (W j)) :
    IsBlockEncoding (a + b) n α
      (∑ j : Fin (2 ^ a), (w j : ℂ) • A j)
      (Matrix.reindex (finCongr (congrArg (2 ^ ·) (add_assoc a b n))).symm
        (finCongr (congrArg (2 ^ ·) (add_assoc a b n))).symm
        (lcuOperator a (b + n) PREP W)) := by
  have hnested := QuantumInformation.isUnitaryBlockEncoding_lcuBlockEncodings_one hprep hW
  rw [lcuCircuit_reindex_system, ← reindex_lcuOperator] at hnested
  let eAnc : Fin (2 ^ (a + b)) × Fin (2 ^ n) ≃ (Fin (2 ^ a) × Fin (2 ^ b)) × Fin (2 ^ n) :=
    (qubitSplitEquiv a b).prodCongr (Equiv.refl _)
  have hbe :
      IsBlockEncoding (a + b) n α
          (∑ j : Fin (2 ^ a), (w j : ℂ) • A j)
          (Matrix.reindex (finCongr (congrArg (2 ^ ·) (add_assoc a b n))).symm
            (finCongr (congrArg (2 ^ ·) (add_assoc a b n))).symm
            (lcuOperator a (b + n) PREP W)) =
        QuantumInformation.IsUnitaryBlockEncoding
          ((Matrix.reindex (finCongr (congrArg (2 ^ ·) (add_assoc a b n))).symm
            (finCongr (congrArg (2 ^ ·) (add_assoc a b n))).symm
            (lcuOperator a (b + n) PREP W)).reindex
              (qubitSplitEquiv (a + b) n) (qubitSplitEquiv (a + b) n))
          (⟨0, Nat.two_pow_pos (a + b)⟩ : Fin (2 ^ (a + b)))
          (∑ j : Fin (2 ^ a), (w j : ℂ) • A j) α := rfl
  rw [hbe, nestedQubitEquiv_reindex, QuantumInformation.isUnitaryBlockEncoding_iff]
  refine ⟨hnested.pos_alpha,
    (QuantumInformation.reindex_mem_unitaryGroup_iff eAnc.symm _).mpr hnested.mem_unitaryGroup, ?_⟩
  ext i j
  have htop := congrFun (congrFun hnested.topLeftBlock_eq i) j
  simp only [QuantumInformation.topLeftBlock_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.symm_symm,
    Prod.map_apply, Equiv.refl_apply, Equiv.prodAssoc_apply,
    qubitSplitEquiv_zero_pair] at htop ⊢
  exact htop

/-- Nested LCU of approximate $(1, \varepsilon_j)$-block encodings:
if each $W_j \in \mathrm{U}(2^{b+n})$ is a $(1, b, \varepsilon_j)$-approximate block encoding of
$A_j$, then `lcuOperator a (b + n) PREP W` reindexed onto `Fin (2 ^ ((a + b) + n))` is an
$(\alpha, a + b, \sum_j w_j \varepsilon_j)$-approximate block encoding of $\sum_j w_j A_j$. -/
theorem isApproxBlockEncoding_lcuBlockEncodings (a b n : ℕ)
    {w ε : Fin (2 ^ a) → ℝ} {α : ℝ}
    {PREP : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ}
    {A : Fin (2 ^ a) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {W : Fin (2 ^ a) → Matrix (Fin (2 ^ (b + n))) (Fin (2 ^ (b + n))) ℂ}
    (hprep : IsLcuPrep a w α PREP)
    (hW : ∀ j : Fin (2 ^ a), IsApproxBlockEncoding b n 1 (ε j) (A j) (W j)) :
    IsApproxBlockEncoding (a + b) n α (∑ j : Fin (2 ^ a), w j * ε j)
      (∑ j : Fin (2 ^ a), (w j : ℂ) • A j)
      (Matrix.reindex (finCongr (congrArg (2 ^ ·) (add_assoc a b n))).symm
        (finCongr (congrArg (2 ^ ·) (add_assoc a b n))).symm
        (lcuOperator a (b + n) PREP W)) := by
  have hnested := QuantumInformation.isBlockEncoding_lcuBlockEncodings hprep hW
  rw [lcuCircuit_reindex_system, ← reindex_lcuOperator,
    QuantumInformation.isBlockEncoding_iff] at hnested
  rcases hnested with ⟨hscale, herr_nonneg, hunit, herr⟩
  let eAnc : Fin (2 ^ (a + b)) × Fin (2 ^ n) ≃ (Fin (2 ^ a) × Fin (2 ^ b)) × Fin (2 ^ n) :=
    (qubitSplitEquiv a b).prodCongr (Equiv.refl _)
  have hbe :
      IsApproxBlockEncoding (a + b) n α (∑ j : Fin (2 ^ a), w j * ε j)
          (∑ j : Fin (2 ^ a), (w j : ℂ) • A j)
          (Matrix.reindex (finCongr (congrArg (2 ^ ·) (add_assoc a b n))).symm
            (finCongr (congrArg (2 ^ ·) (add_assoc a b n))).symm
            (lcuOperator a (b + n) PREP W)) =
        QuantumInformation.IsBlockEncoding
          (⟨0, Nat.two_pow_pos (a + b)⟩ : Fin (2 ^ (a + b))) α (∑ j : Fin (2 ^ a), w j * ε j)
          ((Matrix.reindex (finCongr (congrArg (2 ^ ·) (add_assoc a b n))).symm
            (finCongr (congrArg (2 ^ ·) (add_assoc a b n))).symm
            (lcuOperator a (b + n) PREP W)).reindex
              (qubitSplitEquiv (a + b) n) (qubitSplitEquiv (a + b) n))
          (∑ j : Fin (2 ^ a), (w j : ℂ) • A j) := rfl
  rw [hbe, nestedQubitEquiv_reindex, QuantumInformation.isBlockEncoding_iff]
  refine ⟨by simpa using hscale, herr_nonneg,
    (QuantumInformation.reindex_mem_unitaryGroup_iff eAnc.symm _).mpr hunit, ?_⟩
  set M_nested :=
    (((lcuOperator a (b + n) PREP W).reindex
      (qubitSplitEquiv a (b + n)) (qubitSplitEquiv a (b + n))).reindex
      ((Equiv.refl _).prodCongr (qubitSplitEquiv b n))
      ((Equiv.refl _).prodCongr (qubitSplitEquiv b n))).reindex
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
  have htop_eq :
      QuantumInformation.topLeftBlock (⟨0, Nat.two_pow_pos (a + b)⟩ : Fin (2 ^ (a + b)))
          (M_nested.reindex ((qubitSplitEquiv a b).symm.prodCongr (Equiv.refl _))
            ((qubitSplitEquiv a b).symm.prodCongr (Equiv.refl _))) =
        QuantumInformation.topLeftBlock
          (⟨0, Nat.two_pow_pos a⟩, ⟨0, Nat.two_pow_pos b⟩) M_nested := by
    ext i j
    simp only [QuantumInformation.topLeftBlock_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.symm_symm,
      Prod.map_apply, Equiv.refl_apply, qubitSplitEquiv_zero_pair]
  rw [htop_eq]
  simpa using herr

/-- Constructive existence of a unitary state-preparation matrix `PREP` (`eq:305`) for any
non-negative LCU weights `w` summing to $\alpha > 0$, realized via a real Householder reflection
mapping $e_0$ to the unit vector $u_j = \sqrt{w_j / \alpha}$. -/
theorem exists_lcuPrepUnitary (a : ℕ) {w : Fin (2 ^ a) → ℝ} {α : ℝ}
    (hα : 0 < α) (hw : ∀ j, 0 ≤ w j) (hsum : (∑ j : Fin (2 ^ a), w j) = α) :
    ∃ PREP : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ, IsLcuPrep a w α PREP := by
  exact QuantumInformation.exists_isLcuStatePrep ⟨0, Nat.two_pow_pos a⟩ w α hα hw hsum

/-- Concrete non-vacuity witness for `IsLcuPrep`: the $1$-qubit Hadamard gate prepares
uniform weights $(1/2, 1/2)$ summing to $\alpha = 1$. -/
theorem isLcuPrep_hadamard_witness :
    IsLcuPrep 1 (fun _ : Fin (2 ^ 1) ↦ (1 / 2 : ℝ)) 1 (lift1Qubit hadamardMat) := by
  refine ⟨zero_lt_one, fun _ ↦ by norm_num, ?_,
    lift1Qubit_mem_unitaryGroup hadamardMat_mem_unitaryGroup, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · intro j
    have hsqrt : Real.sqrt ((1 / 2 : ℝ) / 1) = (Real.sqrt 2)⁻¹ := by
      rw [div_one, one_div, Real.sqrt_inv]
    rw [hsqrt, Complex.ofReal_inv]
    rcases j with ⟨_ | _ | j, hj⟩
    · change lift1Qubit hadamardMat 0 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      rw [lift1Qubit_apply_zero_zero, hadamardMat_def, QuantumInformation.hadamardMat_apply]
      simp
    · change lift1Qubit hadamardMat 1 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      rw [lift1Qubit_apply_one_zero, hadamardMat_def, QuantumInformation.hadamardMat_apply]
      simp
    · omega

/-- Concrete non-vacuity witness for `IsBlockEncoding`: `lift1Qubit hadamardMat` is an exact
$(\sqrt{2}, 1)$-block encoding of the $1 \times 1$ identity matrix on $0$ working qubits. -/
theorem isBlockEncoding_hadamard_witness :
    IsBlockEncoding 1 0 (Real.sqrt 2) (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ)
      (lift1Qubit hadamardMat) := by
  rw [isBlockEncoding_iff]
  refine ⟨Real.sqrt_pos.mpr (by norm_num),
    lift1Qubit_mem_unitaryGroup hadamardMat_mem_unitaryGroup, ?_⟩
  ext i j
  have hi : i = 0 := Fin.ext (by omega)
  have hj : j = 0 := Fin.ext (by omega)
  subst hi hj
  have htop : topLeftBlock 1 0 (lift1Qubit hadamardMat) 0 0 =
      lift1Qubit hadamardMat 0 0 := rfl
  rw [htop, lift1Qubit_apply_zero_zero, hadamardMat_def, QuantumInformation.hadamardMat_apply]
  simp [Complex.ofReal_inv]

end Papers.arxiv_2602_10589
