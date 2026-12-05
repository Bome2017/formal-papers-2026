module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sicheng Zhou and Kai Zhang,
"Binary Expansion Group Intersection Network", arXiv:2603.24763 (v1),
https://arxiv.org/abs/2603.24763v1. Original paper copyright (c) 2026 Sicheng Zhou and Kai Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.ApproximateRankBounds
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.Order.Star.Real

/-!
# The Hadamard Prism and Schur--Banachiewicz Generalized Inverse

This module formalizes the linear-algebraic and Boolean-Fourier foundations of the Binary Expansion
Group Intersection Network (`arXiv:2603.24763v1`):

1. **Most-significant-bit indexing and Sylvester Hadamard characters**: the canonical MSB-first
   bijection `Matrix.bitVecEquiv` between bit tuples `Fin p → Fin 2` and `Fin (2 ^ p)`, the
   head-bit half-split equivalence `Matrix.finPowSuccSplitEquiv`, and the character identities
   expressing `Matrix.sylvesterMatrix p` as the Walsh--Hadamard character table
   $(-1)^{\sum_j \Lambda_j \Lambda'_j}$ on $(\mathbb{Z}_2)^p$ together with its block recursion.
2. **The Hadamard prism**: the linear operator `Matrix.hadamardPrism` mapping
   $y \in \mathbb{R}^{2^p}$ to $\eta_p(y) = 2^{-p} H_p \mathrm{diag}(H_p y) H_p$, its spectral
   diagonalization by `Matrix.sylvesterMatrix`, its positive-semidefiniteness criterion, its
   $(\mathbb{Z}_2)^p$ XOR group-circulant entry formula
   $\eta_p(y)_{\Lambda_1, \Lambda_2} = y_{\Lambda_1 + \Lambda_2}$, and its $2 \times 2$ block
   recursion on stacked vectors `Matrix.stackPowVec`.
3. **Block-diagonal Moore--Penrose pseudoinverses and the Schur--Banachiewicz generalized
   inverse**: preservation of symmetry under `Matrix.pinv`, block-diagonal Moore--Penrose
   pseudoinverses `Matrix.pinv_fromBlocks_zero`, equivalence between off-diagonal vanishing of
   `S.pinv` and off-diagonal vanishing of a symmetric $2 \times 2$ block matrix `S`, and the
   Schur--Banachiewicz generalized inverse `Matrix.schurBanachiewiczInv`, including its symmetry and
   its reflexive `{1,2}`-inverse property for positive-semidefinite block matrices without
   invertibility assumptions.

## Main declarations

- `Papers.arxiv_2603_24763.bitVecEquiv`, `Papers.arxiv_2603_24763.val_bitVecEquiv`,
  `Papers.arxiv_2603_24763.finPowSuccSplitEquiv`,
  `Papers.arxiv_2603_24763.bitVecEquiv_cons_zero`,
  `Papers.arxiv_2603_24763.bitVecEquiv_cons_one`: MSB-first bit-tuple bijection
  `(Fin p → Fin 2) ≃ Fin (2 ^ p)` and head-bit block splitting.
- `Papers.arxiv_2603_24763.sylvesterMatrix_bitVecEquiv_apply`,
  `Papers.arxiv_2603_24763.sylvesterMatrix_bitVecEquiv_add_left`,
  `Papers.arxiv_2603_24763.sylvesterMatrix_submatrix_finPowSuccSplitEquiv`: Walsh--Hadamard
  character formula, multiplicativity on $(\mathbb{Z}_2)^p$, and head-bit $2 \times 2$ block
  decomposition.
- `Papers.arxiv_2603_24763.hadamardPrism`, `Papers.arxiv_2603_24763.hadamardPrismLinearMap`,
  `Papers.arxiv_2603_24763.isSymm_hadamardPrism`,
  `Papers.arxiv_2603_24763.hadamardPrism_mul_sylvesterMatrix`,
  `Papers.arxiv_2603_24763.sylvesterMatrix_mul_hadamardPrism_mul_sylvesterMatrix`,
  `Papers.arxiv_2603_24763.hadamardPrism_mulVec_col`,
  `Papers.arxiv_2603_24763.posSemidef_hadamardPrism_iff`: the Hadamard prism operator and its
  spectral theory.
- `Papers.arxiv_2603_24763.hadamardPrism_bitVecEquiv_apply`,
  `Papers.arxiv_2603_24763.hadamardPrism_diag`, `Papers.arxiv_2603_24763.stackPowVec`,
  `Papers.arxiv_2603_24763.hadamardPrism_stackPowVec`: XOR group-circulant entry identity and
  $2 \times 2$ block recursion of the Hadamard prism.
- `Papers.arxiv_2603_24763.isSymm_pinv`, `Papers.arxiv_2603_24763.pinv_fromBlocks_zero`,
  `Papers.arxiv_2603_24763.pinv_fromBlocks_toBlocks₁₂_eq_zero_iff`: symmetry and
  block-diagonality calculus for the Moore--Penrose pseudoinverse over $\mathbb{R}$.
- `Papers.arxiv_2603_24763.schurBanachiewiczInv`,
  `Papers.arxiv_2603_24763.toBlocks₂₂_schurBanachiewiczInv`,
  `Papers.arxiv_2603_24763.isSymm_schurBanachiewiczInv`,
  `Papers.arxiv_2603_24763.mul_schurBanachiewiczInv_mul_self_of_posSemidef`,
  `Papers.arxiv_2603_24763.isReflexiveInverse_schurBanachiewiczInv_of_posSemidef`:
  the Schur--Banachiewicz generalized inverse and its positive-semidefinite reflexive-inverse
  properties.

## Source correspondence

Corresponds to `BEGIN2026.tex` (`arXiv:2603.24763v1`):
- Notation (`\label{eq:power}`, lines 50--73): `bitVecEquiv`, `bitVecEquiv_zero`,
  `bitVecEquiv_snoc`, `val_bitVecEquiv`, `bitVecEquiv_zero_vec`, `bitVecEquiv_symm_zero`,
  `finPowSuccSplitEquiv`, `bitVecEquiv_cons_zero`, `bitVecEquiv_cons_one`,
  `sylvesterMatrix_bitVecEquiv_apply`, `sylvesterMatrix_bitVecEquiv_add_left`,
  `sylvesterMatrix_bitVecEquiv_zero_left`, `sylvesterMatrix_bitVecEquiv_zero_right`,
  `sylvesterMatrix_submatrix_finPowSuccSplitEquiv`.
- Section 2.1, Definition of the Schur--Banachiewicz generalized inverse (`\label{eq:sbinv}`,
  lines 182--193) and algebraic half of `\label{cor:begin}` (lines 197--205): `isSymm_pinv`,
  `pinv_fromBlocks_zero`, `pinv_fromBlocks_toBlocks₁₂_eq_zero_iff`, `schurBanachiewiczInv`,
  `schurBanachiewiczInv_def`, `toBlocks₁₁_schurBanachiewiczInv`,
  `toBlocks₁₂_schurBanachiewiczInv`, `toBlocks₂₁_schurBanachiewiczInv`,
  `toBlocks₂₂_schurBanachiewiczInv`, `isSymm_schurBanachiewiczInv`,
  `mul_schurBanachiewiczInv_mul_self_of_posSemidef`,
  `isReflexiveInverse_schurBanachiewiczInv_of_posSemidef`.
- Section 2.3, The Hadamard prism (`\label{eq:hp}`, lines 239--266):
  `hadamardPrism`, `hadamardPrism_def`, `hadamardPrismLinearMap`,
  `hadamardPrismLinearMap_apply`, `hadamardPrism_zero`, `hadamardPrism_add`,
  `hadamardPrism_smul`, `isSymm_hadamardPrism`, `hadamardPrism_mul_sylvesterMatrix`,
  `sylvesterMatrix_mul_hadamardPrism_mul_sylvesterMatrix`, `hadamardPrism_mulVec_col`,
  `posSemidef_hadamardPrism_iff`, `hadamardPrism_bitVecEquiv_apply`, `hadamardPrism_diag`,
  `stackPowVec`, `stackPowVec_def`, `stackPowVec_finPowSuccSplitEquiv_inl`,
  `stackPowVec_finPowSuccSplitEquiv_inr`, `hadamardPrism_stackPowVec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_24763

open Matrix
open scoped Matrix

/-! ### 1. MSB-first bit-tuple bijection and Sylvester Hadamard character formulas -/

section BitVecIndexing

/-- Most-significant-bit-first bijection `(Fin p → Fin 2) ≃ Fin (2 ^ p)` compatible with the
recursive Kronecker construction of `Matrix.sylvesterMatrix`. -/
def bitVecEquiv : (p : ℕ) → (Fin p → Fin 2) ≃ Fin (2 ^ p)
  | 0 =>
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ Fin.elim0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun i ↦ Fin.ext (Nat.lt_one_iff.mp i.isLt).symm }
  | p + 1 =>
      ((Fin.snocEquiv fun _ : Fin (p + 1) ↦ Fin 2).symm.trans (Equiv.prodComm _ _)).trans
        (((bitVecEquiv p).prodCongr (Equiv.refl (Fin 2))).trans
          (finProdFinEquiv.trans (finCongr (Nat.pow_succ 2 p).symm)))

/-- On `0` bits, `Matrix.bitVecEquiv 0` sends the unique empty tuple to `0 : Fin 1`. -/
@[grind =]
theorem bitVecEquiv_zero (Λ : Fin 0 → Fin 2) : bitVecEquiv 0 Λ = 0 :=
  rfl

private lemma finProdFinEquiv_symm_bitVecEquiv_snoc (p : ℕ) (Λ : Fin p → Fin 2) (b : Fin 2) :
    finProdFinEquiv.symm (bitVecEquiv (p + 1) (Fin.snoc Λ b) : Fin (2 ^ p * 2)) =
      (bitVecEquiv p Λ, b) := by
  refine finProdFinEquiv.symm_apply_eq.mpr ?_
  ext
  simp [bitVecEquiv]

/-- Appending a least-significant bit `b` shifts the numeric value of `Matrix.bitVecEquiv` by
`2 * (bitVecEquiv p Λ).val + b.val`. -/
theorem bitVecEquiv_snoc (p : ℕ) (Λ : Fin p → Fin 2) (b : Fin 2) :
    (bitVecEquiv (p + 1) (Fin.snoc Λ b)).val = 2 * (bitVecEquiv p Λ).val + b.val := by
  simp only [bitVecEquiv, Equiv.trans_apply, Fin.snocEquiv_symm_apply, Fin.snoc_last,
    Fin.init_snoc, Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, finCongr_apply, Fin.val_cast]
  change b.val + 2 * (bitVecEquiv p Λ).val = 2 * (bitVecEquiv p Λ).val + b.val
  ring

/-- Explicit binary expansion of `Matrix.bitVecEquiv p Λ` with most-significant bit at index `0`:
`(bitVecEquiv p Λ).val = ∑ j : Fin p, (Λ j).val * 2 ^ (p - 1 - j.val)`. -/
theorem val_bitVecEquiv (p : ℕ) (Λ : Fin p → Fin 2) :
    (bitVecEquiv p Λ).val = ∑ j : Fin p, (Λ j).val * 2 ^ (p - 1 - j.val) := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [← Fin.snoc_init_self Λ, bitVecEquiv_snoc, ih (Fin.init Λ), Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last,
        Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp : p - i.val = (p - 1 - i.val) + 1 := by omega
      rw [hexp, pow_succ]
      ring

/-- `Matrix.bitVecEquiv p` maps the all-zero bit vector to `0 : Fin (2 ^ p)`. -/
@[simp, grind =]
theorem bitVecEquiv_zero_vec (p : ℕ) : bitVecEquiv p 0 = 0 := by
  ext
  simp [val_bitVecEquiv]

/-- The inverse of `Matrix.bitVecEquiv p` maps `0 : Fin (2 ^ p)` to the all-zero bit vector. -/
@[simp, grind =]
theorem bitVecEquiv_symm_zero (p : ℕ) : (bitVecEquiv p).symm 0 = 0 :=
  (bitVecEquiv p).symm_apply_eq.mpr (bitVecEquiv_zero_vec p).symm

/-- Equivalence splitting `Fin (2 ^ (d + 1))` into its lower half `0 .. 2 ^ d - 1` and upper half
`2 ^ d .. 2 ^ (d + 1) - 1`. -/
def finPowSuccSplitEquiv (d : ℕ) : Fin (2 ^ d) ⊕ Fin (2 ^ d) ≃ Fin (2 ^ (d + 1)) :=
  finSumFinEquiv.trans (finCongr (by ring))

/-- Definitional formula for `Matrix.finPowSuccSplitEquiv`. -/
theorem finPowSuccSplitEquiv_def (d : ℕ) :
    finPowSuccSplitEquiv d = finSumFinEquiv.trans (finCongr (by ring)) :=
  rfl

/-- Numeric value of `Matrix.finPowSuccSplitEquiv d` on the left summand `Sum.inl i`. -/
@[simp, grind =]
theorem val_finPowSuccSplitEquiv_inl (d : ℕ) (i : Fin (2 ^ d)) :
    (finPowSuccSplitEquiv d (Sum.inl i)).val = i.val := by
  simp [finPowSuccSplitEquiv]

/-- Numeric value of `Matrix.finPowSuccSplitEquiv d` on the right summand `Sum.inr i`. -/
@[simp, grind =]
theorem val_finPowSuccSplitEquiv_inr (d : ℕ) (i : Fin (2 ^ d)) :
    (finPowSuccSplitEquiv d (Sum.inr i)).val = 2 ^ d + i.val := by
  simp [finPowSuccSplitEquiv, Nat.add_comm]

/-- Prepending a leading `0` bit maps into the first half of `Fin (2 ^ (d + 1))` under
`Matrix.finPowSuccSplitEquiv`. -/
theorem bitVecEquiv_cons_zero (d : ℕ) (Λ : Fin d → Fin 2) :
    bitVecEquiv (d + 1) (Fin.cons 0 Λ) = finPowSuccSplitEquiv d (Sum.inl (bitVecEquiv d Λ)) := by
  ext
  rw [val_bitVecEquiv, Fin.sum_univ_succ, val_finPowSuccSplitEquiv_inl, val_bitVecEquiv]
  simp only [Fin.cons_zero, Fin.val_zero, zero_mul, zero_add, Fin.cons_succ, Fin.val_succ,
    Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : d - (j.val + 1) = d - 1 - j.val := by omega
  rw [hsub]

/-- Prepending a leading `1` bit maps into the second half of `Fin (2 ^ (d + 1))` under
`Matrix.finPowSuccSplitEquiv`. -/
theorem bitVecEquiv_cons_one (d : ℕ) (Λ : Fin d → Fin 2) :
    bitVecEquiv (d + 1) (Fin.cons 1 Λ) = finPowSuccSplitEquiv d (Sum.inr (bitVecEquiv d Λ)) := by
  ext
  rw [val_bitVecEquiv, Fin.sum_univ_succ, val_finPowSuccSplitEquiv_inr, val_bitVecEquiv]
  simp only [Fin.cons_zero, Fin.val_one, one_mul, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
    Fin.cons_succ, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : d - (j.val + 1) = d - 1 - j.val := by omega
  rw [hsub]

private lemma neg_one_pow_val_mul_eq_ite (b₁ b₂ : Fin 2) :
    (if b₁ = 1 ∧ b₂ = 1 then (-1 : ℝ) else 1) = (-1 : ℝ) ^ (b₁.val * b₂.val) := by
  fin_cases b₁ <;> fin_cases b₂ <;> norm_num

/-- **Walsh--Hadamard character formula**: indexed via `Matrix.bitVecEquiv`, the
$(\Lambda, \Lambda')$ entry of `Matrix.sylvesterMatrix p` equals
$(-1)^{\sum_{j} \Lambda_j \Lambda'_j}$. -/
theorem sylvesterMatrix_bitVecEquiv_apply (p : ℕ) (Λ Λ' : Fin p → Fin 2) :
    sylvesterMatrix p (bitVecEquiv p Λ) (bitVecEquiv p Λ') =
      (-1 : ℝ) ^ (∑ j : Fin p, (Λ j).val * (Λ' j).val) := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [← Fin.snoc_init_self Λ, ← Fin.snoc_init_self Λ', sylvesterMatrix_succ_apply,
        finProdFinEquiv_symm_bitVecEquiv_snoc, finProdFinEquiv_symm_bitVecEquiv_snoc]
      simp only [ih (Fin.init Λ) (Fin.init Λ'), neg_one_pow_val_mul_eq_ite, ← pow_add,
        Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma neg_one_pow_add_fin_two_mul (a b c : Fin 2) :
    (-1 : ℝ) ^ ((a + b).val * c.val) =
      (-1 : ℝ) ^ (a.val * c.val) * (-1 : ℝ) ^ (b.val * c.val) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num

/-- Character multiplicativity in the first argument: for bit vectors
$\Lambda_1, \Lambda_2, \Lambda' \in (\mathbb{Z}_2)^p$,
$H_p(\Lambda_1 + \Lambda_2, \Lambda') = H_p(\Lambda_1, \Lambda') \, H_p(\Lambda_2, \Lambda')$. -/
theorem sylvesterMatrix_bitVecEquiv_add_left (p : ℕ) (Λ₁ Λ₂ Λ' : Fin p → Fin 2) :
    sylvesterMatrix p (bitVecEquiv p (Λ₁ + Λ₂)) (bitVecEquiv p Λ') =
      sylvesterMatrix p (bitVecEquiv p Λ₁) (bitVecEquiv p Λ') *
        sylvesterMatrix p (bitVecEquiv p Λ₂) (bitVecEquiv p Λ') := by
  simp only [sylvesterMatrix_bitVecEquiv_apply, ← Finset.prod_pow_eq_pow_sum, Pi.add_apply,
    neg_one_pow_add_fin_two_mul, Finset.prod_mul_distrib]

/-- The row of `Matrix.sylvesterMatrix p` indexed by the zero bit vector is identically `1`. -/
theorem sylvesterMatrix_bitVecEquiv_zero_left (p : ℕ) (Λ' : Fin p → Fin 2) :
    sylvesterMatrix p (bitVecEquiv p 0) (bitVecEquiv p Λ') = 1 := by
  rw [sylvesterMatrix_bitVecEquiv_apply]
  simp

/-- The column of `Matrix.sylvesterMatrix p` indexed by the zero bit vector is identically `1`. -/
theorem sylvesterMatrix_bitVecEquiv_zero_right (p : ℕ) (Λ : Fin p → Fin 2) :
    sylvesterMatrix p (bitVecEquiv p Λ) (bitVecEquiv p 0) = 1 := by
  rw [sylvesterMatrix_bitVecEquiv_apply]
  simp

/-- Reindexing `Matrix.sylvesterMatrix (d + 1)` by the head-bit half-split
`Matrix.finPowSuccSplitEquiv d` yields the block matrix
$\begin{pmatrix} H_d & H_d \\ H_d & -H_d \end{pmatrix}$. -/
theorem sylvesterMatrix_submatrix_finPowSuccSplitEquiv (d : ℕ) :
    (sylvesterMatrix (d + 1)).submatrix (finPowSuccSplitEquiv d) (finPowSuccSplitEquiv d) =
      fromBlocks (sylvesterMatrix d) (sylvesterMatrix d)
        (sylvesterMatrix d) (-sylvesterMatrix d) := by
  ext (i | i) (k | k)
  · obtain ⟨Λ₁, rfl⟩ := (bitVecEquiv d).surjective i
    obtain ⟨Λ₂, rfl⟩ := (bitVecEquiv d).surjective k
    simp only [submatrix_apply, ← bitVecEquiv_cons_zero, sylvesterMatrix_bitVecEquiv_apply,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, mul_zero, zero_add, Fin.cons_succ,
      fromBlocks_apply₁₁]
  · obtain ⟨Λ₁, rfl⟩ := (bitVecEquiv d).surjective i
    obtain ⟨Λ₂, rfl⟩ := (bitVecEquiv d).surjective k
    simp only [submatrix_apply, ← bitVecEquiv_cons_zero, ← bitVecEquiv_cons_one,
      sylvesterMatrix_bitVecEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, zero_mul,
      zero_add, Fin.cons_succ, fromBlocks_apply₁₂]
  · obtain ⟨Λ₁, rfl⟩ := (bitVecEquiv d).surjective i
    obtain ⟨Λ₂, rfl⟩ := (bitVecEquiv d).surjective k
    simp only [submatrix_apply, ← bitVecEquiv_cons_one, ← bitVecEquiv_cons_zero,
      sylvesterMatrix_bitVecEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, mul_zero,
      zero_add, Fin.cons_succ, fromBlocks_apply₂₁]
  · obtain ⟨Λ₁, rfl⟩ := (bitVecEquiv d).surjective i
    obtain ⟨Λ₂, rfl⟩ := (bitVecEquiv d).surjective k
    rw [submatrix_apply, fromBlocks_apply₂₂, Matrix.neg_apply, ← bitVecEquiv_cons_one,
      ← bitVecEquiv_cons_one, sylvesterMatrix_bitVecEquiv_apply, sylvesterMatrix_bitVecEquiv_apply,
      Fin.sum_univ_succ]
    simp [pow_add]

end BitVecIndexing

/-! ### 2. The Hadamard Prism -/

section HadamardPrism

/-- The **Hadamard prism** $\eta_p(y) = 2^{-p} H_p \, \mathrm{diag}(H_p y) \, H_p$ associated with a
vector $y \in \mathbb{R}^{2^p}$. -/
noncomputable def hadamardPrism (p : ℕ) (y : Fin (2 ^ p) → ℝ) :
    Matrix (Fin (2 ^ p)) (Fin (2 ^ p)) ℝ :=
  ((2 : ℝ) ^ p)⁻¹ • (sylvesterMatrix p * diagonal (sylvesterMatrix p *ᵥ y) * sylvesterMatrix p)

/-- Definitional expansion of `Matrix.hadamardPrism`. -/
theorem hadamardPrism_def (p : ℕ) (y : Fin (2 ^ p) → ℝ) :
    hadamardPrism p y =
      ((2 : ℝ) ^ p)⁻¹ •
        (sylvesterMatrix p * diagonal (sylvesterMatrix p *ᵥ y) * sylvesterMatrix p) :=
  rfl

/-- `Matrix.hadamardPrism p` maps the zero vector to the zero matrix. -/
@[simp, grind =]
theorem hadamardPrism_zero (p : ℕ) : hadamardPrism p 0 = 0 := by
  simp [hadamardPrism]

/-- Additivity of `Matrix.hadamardPrism p`. -/
theorem hadamardPrism_add (p : ℕ) (y₁ y₂ : Fin (2 ^ p) → ℝ) :
    hadamardPrism p (y₁ + y₂) = hadamardPrism p y₁ + hadamardPrism p y₂ := by
  have hdiag :
      diagonal (sylvesterMatrix p *ᵥ y₁ + sylvesterMatrix p *ᵥ y₂) =
        diagonal (sylvesterMatrix p *ᵥ y₁) + diagonal (sylvesterMatrix p *ᵥ y₂) :=
    (diagonal_add (sylvesterMatrix p *ᵥ y₁) (sylvesterMatrix p *ᵥ y₂)).symm
  rw [hadamardPrism_def, hadamardPrism_def, hadamardPrism_def, mulVec_add, hdiag,
    Matrix.mul_add, Matrix.add_mul, smul_add]

/-- Real scalar homogeneity of `Matrix.hadamardPrism p`. -/
theorem hadamardPrism_smul (p : ℕ) (c : ℝ) (y : Fin (2 ^ p) → ℝ) :
    hadamardPrism p (c • y) = c • hadamardPrism p y := by
  rw [hadamardPrism_def, hadamardPrism_def, mulVec_smul, diagonal_smul, Matrix.mul_smul,
    Matrix.smul_mul, smul_comm]

/-- The Hadamard prism $\eta_p : \mathbb{R}^{2^p} \to M_{2^p \times 2^p}(\mathbb{R})$ bundled as an
$\mathbb{R}$-linear map. -/
noncomputable def hadamardPrismLinearMap (p : ℕ) :
    (Fin (2 ^ p) → ℝ) →ₗ[ℝ] Matrix (Fin (2 ^ p)) (Fin (2 ^ p)) ℝ where
  toFun := hadamardPrism p
  map_add' := hadamardPrism_add p
  map_smul' := hadamardPrism_smul p

/-- Applying `Matrix.hadamardPrismLinearMap p` evaluates `Matrix.hadamardPrism p`. -/
@[simp, grind =]
theorem hadamardPrismLinearMap_apply (p : ℕ) (y : Fin (2 ^ p) → ℝ) :
    hadamardPrismLinearMap p y = hadamardPrism p y :=
  rfl

/-- Every Hadamard prism matrix `Matrix.hadamardPrism p y` is symmetric. -/
theorem isSymm_hadamardPrism (p : ℕ) (y : Fin (2 ^ p) → ℝ) :
    (hadamardPrism p y).IsSymm := by
  rw [IsSymm, hadamardPrism, transpose_smul, transpose_mul, transpose_mul, diagonal_transpose,
    (isSymm_sylvesterMatrix p).eq, Matrix.mul_assoc]

/-- Right-multiplying `Matrix.hadamardPrism p y` by `Matrix.sylvesterMatrix p` yields
$H_p \, \mathrm{diag}(H_p y)$. -/
theorem hadamardPrism_mul_sylvesterMatrix (p : ℕ) (y : Fin (2 ^ p) → ℝ) :
    hadamardPrism p y * sylvesterMatrix p =
      sylvesterMatrix p * diagonal (sylvesterMatrix p *ᵥ y) := by
  have hpow : ((2 ^ p : ℕ) : ℝ) = (2 : ℝ) ^ p := Nat.cast_pow 2 p
  have hne : (2 : ℝ) ^ p ≠ 0 := pow_ne_zero p two_ne_zero
  calc hadamardPrism p y * sylvesterMatrix p
      = ((2 : ℝ) ^ p)⁻¹ •
          (sylvesterMatrix p * diagonal (sylvesterMatrix p *ᵥ y) *
            (sylvesterMatrix p * sylvesterMatrix p)) := by
        rw [hadamardPrism, Matrix.smul_mul, Matrix.mul_assoc]
    _ = ((2 : ℝ) ^ p)⁻¹ •
          ((2 : ℝ) ^ p • (sylvesterMatrix p * diagonal (sylvesterMatrix p *ᵥ y))) := by
        rw [sylvesterMatrix_mul_self, hpow, Matrix.mul_smul, Matrix.mul_one]
    _ = sylvesterMatrix p * diagonal (sylvesterMatrix p *ᵥ y) := inv_smul_smul₀ hne _

/-- Two-sided Walsh--Hadamard diagonalization of `Matrix.hadamardPrism`:
$H_p \, \eta_p(y) \, H_p = 2^p \, \mathrm{diag}(H_p y)$. -/
theorem sylvesterMatrix_mul_hadamardPrism_mul_sylvesterMatrix (p : ℕ) (y : Fin (2 ^ p) → ℝ) :
    sylvesterMatrix p * hadamardPrism p y * sylvesterMatrix p =
      ((2 : ℝ) ^ p) • diagonal (sylvesterMatrix p *ᵥ y) := by
  have hpow : ((2 ^ p : ℕ) : ℝ) = (2 : ℝ) ^ p := Nat.cast_pow 2 p
  rw [Matrix.mul_assoc, hadamardPrism_mul_sylvesterMatrix, ← Matrix.mul_assoc,
    sylvesterMatrix_mul_self, hpow, Matrix.smul_mul, Matrix.one_mul]

/-- Each column of `Matrix.sylvesterMatrix p` is an eigenvector of `Matrix.hadamardPrism p y` with
eigenvalue $(H_p y)_k$. -/
theorem hadamardPrism_mulVec_col (p : ℕ) (y : Fin (2 ^ p) → ℝ) (k : Fin (2 ^ p)) :
    hadamardPrism p y *ᵥ (fun i ↦ sylvesterMatrix p i k) =
      (sylvesterMatrix p *ᵥ y) k • (fun i ↦ sylvesterMatrix p i k) := by
  ext i
  change (hadamardPrism p y * sylvesterMatrix p) i k =
    (sylvesterMatrix p *ᵥ y) k * sylvesterMatrix p i k
  rw [hadamardPrism_mul_sylvesterMatrix, mul_diagonal, mul_comm]

/-- Spectral positive-semidefiniteness criterion: `Matrix.hadamardPrism p y` is positive
semidefinite if and only if every coordinate of the Walsh--Hadamard transform
`sylvesterMatrix p *ᵥ y` is nonnegative. -/
theorem posSemidef_hadamardPrism_iff (p : ℕ) (y : Fin (2 ^ p) → ℝ) :
    (hadamardPrism p y).PosSemidef ↔ ∀ k : Fin (2 ^ p), 0 ≤ (sylvesterMatrix p *ᵥ y) k := by
  have hH : (sylvesterMatrix p)ᴴ = sylvesterMatrix p := by
    rw [conjTranspose_eq_transpose_of_trivial, (isSymm_sylvesterMatrix p).eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcongr : (sylvesterMatrix p * hadamardPrism p y * sylvesterMatrix p).PosSemidef := by
      simpa only [hH, Matrix.mul_assoc] using h.mul_mul_conjTranspose_same (sylvesterMatrix p)
    rw [sylvesterMatrix_mul_hadamardPrism_mul_sylvesterMatrix] at hcongr
    have hdiag : (diagonal (sylvesterMatrix p *ᵥ y)).PosSemidef := by
      have hsmul := hcongr.smul (inv_nonneg.mpr (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) p))
      rwa [inv_smul_smul₀ (pow_ne_zero p two_ne_zero)] at hsmul
    exact posSemidef_diagonal_iff.mp hdiag
  · have hdiag : (diagonal (sylvesterMatrix p *ᵥ y)).PosSemidef := posSemidef_diagonal_iff.mpr h
    have hcongr :
        (sylvesterMatrix p * diagonal (sylvesterMatrix p *ᵥ y) * sylvesterMatrix p).PosSemidef := by
      simpa only [hH, Matrix.mul_assoc] using hdiag.mul_mul_conjTranspose_same (sylvesterMatrix p)
    exact hcongr.smul (inv_nonneg.mpr (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) p))

/-- **XOR group-circulant entry formula**: in the MSB-first bit-tuple coordinates of
`Matrix.bitVecEquiv`, the $(\Lambda_1, \Lambda_2)$ entry of `Matrix.hadamardPrism p y` is
$y_{\Lambda_1 + \Lambda_2}$ where addition is coordinatewise in $(\mathbb{Z}_2)^p$. -/
theorem hadamardPrism_bitVecEquiv_apply (p : ℕ) (y : Fin (2 ^ p) → ℝ)
    (Λ₁ Λ₂ : Fin p → Fin 2) :
    hadamardPrism p y (bitVecEquiv p Λ₁) (bitVecEquiv p Λ₂) =
      y (bitVecEquiv p (Λ₁ + Λ₂)) := by
  have hsym (a b : Fin (2 ^ p)) : sylvesterMatrix p a b = sylvesterMatrix p b a := by
    simpa only [transpose_apply] using congrFun (congrFun (isSymm_sylvesterMatrix p).eq b) a
  have hprod (k : Fin (2 ^ p)) :
      sylvesterMatrix p (bitVecEquiv p Λ₁) k * sylvesterMatrix p k (bitVecEquiv p Λ₂) =
        sylvesterMatrix p (bitVecEquiv p (Λ₁ + Λ₂)) k := by
    obtain ⟨Λ', rfl⟩ := (bitVecEquiv p).surjective k
    rw [hsym (bitVecEquiv p Λ') (bitVecEquiv p Λ₂), ← sylvesterMatrix_bitVecEquiv_add_left]
  have horth (m : Fin (2 ^ p)) :
      ∑ k : Fin (2 ^ p), sylvesterMatrix p (bitVecEquiv p (Λ₁ + Λ₂)) k * sylvesterMatrix p k m =
        if bitVecEquiv p (Λ₁ + Λ₂) = m then (2 : ℝ) ^ p else 0 := by
    change (sylvesterMatrix p * sylvesterMatrix p) (bitVecEquiv p (Λ₁ + Λ₂)) m = _
    rw [sylvesterMatrix_mul_self, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    split_ifs <;> ring
  have hsum :
      (sylvesterMatrix p * diagonal (sylvesterMatrix p *ᵥ y) * sylvesterMatrix p)
          (bitVecEquiv p Λ₁) (bitVecEquiv p Λ₂) =
        (2 : ℝ) ^ p * y (bitVecEquiv p (Λ₁ + Λ₂)) := by
    rw [Matrix.mul_apply]
    simp only [mul_diagonal, mulVec_apply]
    calc ∑ k : Fin (2 ^ p),
            sylvesterMatrix p (bitVecEquiv p Λ₁) k *
              (∑ m : Fin (2 ^ p), sylvesterMatrix p k m * y m) *
              sylvesterMatrix p k (bitVecEquiv p Λ₂)
        = ∑ k : Fin (2 ^ p), ∑ m : Fin (2 ^ p),
            y m * ((sylvesterMatrix p (bitVecEquiv p Λ₁) k *
              sylvesterMatrix p k (bitVecEquiv p Λ₂)) * sylvesterMatrix p k m) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
      _ = ∑ m : Fin (2 ^ p), y m *
            ∑ k : Fin (2 ^ p),
              sylvesterMatrix p (bitVecEquiv p (Λ₁ + Λ₂)) k * sylvesterMatrix p k m := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp_rw [hprod, ← Finset.mul_sum]
      _ = ∑ m : Fin (2 ^ p),
            y m * (if bitVecEquiv p (Λ₁ + Λ₂) = m then (2 : ℝ) ^ p else 0) := by
          simp_rw [horth]
      _ = (2 : ℝ) ^ p * y (bitVecEquiv p (Λ₁ + Λ₂)) := by
          simp [mul_comm]
  rw [hadamardPrism_def, Matrix.smul_apply, hsum, smul_eq_mul,
    inv_mul_cancel_left₀ (pow_ne_zero p two_ne_zero)]

private lemma add_self_fin_two (b : Fin 2) : b + b = 0 := by
  fin_cases b <;> rfl

/-- Every diagonal entry of `Matrix.hadamardPrism p y` equals `y 0`. -/
@[simp, grind =]
theorem hadamardPrism_diag (p : ℕ) (y : Fin (2 ^ p) → ℝ) (i : Fin (2 ^ p)) :
    hadamardPrism p y i i = y 0 := by
  obtain ⟨Λ, rfl⟩ := (bitVecEquiv p).surjective i
  have hself : Λ + Λ = 0 := funext fun j ↦ add_self_fin_two (Λ j)
  rw [hadamardPrism_bitVecEquiv_apply, hself, bitVecEquiv_zero_vec]

/-- Stacks two vectors $y_1, y_2 \in \mathbb{R}^{2^d}$ into a single vector in
$\mathbb{R}^{2^{d+1}}$ via `Matrix.finPowSuccSplitEquiv d`. -/
def stackPowVec {d : ℕ} (y₁ y₂ : Fin (2 ^ d) → ℝ) : Fin (2 ^ (d + 1)) → ℝ :=
  Sum.elim y₁ y₂ ∘ (finPowSuccSplitEquiv d).symm

/-- Definitional expansion of `Matrix.stackPowVec`. -/
theorem stackPowVec_def {d : ℕ} (y₁ y₂ : Fin (2 ^ d) → ℝ) :
    stackPowVec y₁ y₂ = Sum.elim y₁ y₂ ∘ (finPowSuccSplitEquiv d).symm :=
  rfl

/-- Evaluating `Matrix.stackPowVec y₁ y₂` on the first half of `Fin (2 ^ (d + 1))` returns `y₁`. -/
@[simp, grind =]
theorem stackPowVec_finPowSuccSplitEquiv_inl {d : ℕ} (y₁ y₂ : Fin (2 ^ d) → ℝ)
    (i : Fin (2 ^ d)) :
    stackPowVec y₁ y₂ (finPowSuccSplitEquiv d (Sum.inl i)) = y₁ i := by
  simp [stackPowVec]

/-- Evaluating `Matrix.stackPowVec y₁ y₂` on the second half of `Fin (2 ^ (d + 1))` returns `y₂`. -/
@[simp, grind =]
theorem stackPowVec_finPowSuccSplitEquiv_inr {d : ℕ} (y₁ y₂ : Fin (2 ^ d) → ℝ)
    (i : Fin (2 ^ d)) :
    stackPowVec y₁ y₂ (finPowSuccSplitEquiv d (Sum.inr i)) = y₂ i := by
  simp [stackPowVec]

private lemma cons_add_cons_fin_two {d : ℕ} (a₁ a₂ : Fin 2) (Λ₁ Λ₂ : Fin d → Fin 2) :
    (Fin.cons a₁ Λ₁ : Fin (d + 1) → Fin 2) + Fin.cons a₂ Λ₂ =
      Fin.cons (a₁ + a₂) (Λ₁ + Λ₂) := by
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp

/-- **Block recursion of the Hadamard prism**: for $y_1, y_2 \in \mathbb{R}^{2^d}$, reindexing
$\eta_{d+1}(y_1, y_2)$ along `Matrix.finPowSuccSplitEquiv d` yields
$\begin{pmatrix} \eta_d(y_1) & \eta_d(y_2) \\ \eta_d(y_2) & \eta_d(y_1) \end{pmatrix}$. -/
theorem hadamardPrism_stackPowVec (d : ℕ) (y₁ y₂ : Fin (2 ^ d) → ℝ) :
    (hadamardPrism (d + 1) (stackPowVec y₁ y₂)).submatrix
        (finPowSuccSplitEquiv d) (finPowSuccSplitEquiv d) =
      fromBlocks (hadamardPrism d y₁) (hadamardPrism d y₂)
        (hadamardPrism d y₂) (hadamardPrism d y₁) := by
  ext (i₁ | i₁) (i₂ | i₂)
  · obtain ⟨Λ₁, rfl⟩ := (bitVecEquiv d).surjective i₁
    obtain ⟨Λ₂, rfl⟩ := (bitVecEquiv d).surjective i₂
    rw [submatrix_apply, fromBlocks_apply₁₁, ← bitVecEquiv_cons_zero, ← bitVecEquiv_cons_zero,
      hadamardPrism_bitVecEquiv_apply, cons_add_cons_fin_two, add_zero, bitVecEquiv_cons_zero,
      stackPowVec_finPowSuccSplitEquiv_inl, hadamardPrism_bitVecEquiv_apply]
  · obtain ⟨Λ₁, rfl⟩ := (bitVecEquiv d).surjective i₁
    obtain ⟨Λ₂, rfl⟩ := (bitVecEquiv d).surjective i₂
    rw [submatrix_apply, fromBlocks_apply₁₂, ← bitVecEquiv_cons_zero, ← bitVecEquiv_cons_one,
      hadamardPrism_bitVecEquiv_apply, cons_add_cons_fin_two, zero_add, bitVecEquiv_cons_one,
      stackPowVec_finPowSuccSplitEquiv_inr, hadamardPrism_bitVecEquiv_apply]
  · obtain ⟨Λ₁, rfl⟩ := (bitVecEquiv d).surjective i₁
    obtain ⟨Λ₂, rfl⟩ := (bitVecEquiv d).surjective i₂
    rw [submatrix_apply, fromBlocks_apply₂₁, ← bitVecEquiv_cons_one, ← bitVecEquiv_cons_zero,
      hadamardPrism_bitVecEquiv_apply, cons_add_cons_fin_two, add_zero, bitVecEquiv_cons_one,
      stackPowVec_finPowSuccSplitEquiv_inr, hadamardPrism_bitVecEquiv_apply]
  · obtain ⟨Λ₁, rfl⟩ := (bitVecEquiv d).surjective i₁
    obtain ⟨Λ₂, rfl⟩ := (bitVecEquiv d).surjective i₂
    have hone : (1 : Fin 2) + 1 = 0 := rfl
    rw [submatrix_apply, fromBlocks_apply₂₂, ← bitVecEquiv_cons_one, ← bitVecEquiv_cons_one,
      hadamardPrism_bitVecEquiv_apply, cons_add_cons_fin_two, hone, bitVecEquiv_cons_zero,
      stackPowVec_finPowSuccSplitEquiv_inl, hadamardPrism_bitVecEquiv_apply]

end HadamardPrism

/-! ### 3. Block-diagonal `pinv` calculus and the Schur--Banachiewicz generalized inverse -/

section SchurBanachiewicz

/-- The Moore--Penrose pseudoinverse of a real symmetric matrix is symmetric. -/
theorem isSymm_pinv {m : Type*} [Fintype m] {A : Matrix m m ℝ} (hA : A.IsSymm) :
    A.pinv.IsSymm := by
  have h := pinv_conjTranspose A
  rwa [conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial, hA.eq,
    eq_comm] at h

/-- The Moore--Penrose pseudoinverse of a block-diagonal real matrix `fromBlocks P 0 0 Q` is
`fromBlocks P.pinv 0 0 Q.pinv`. -/
theorem pinv_fromBlocks_zero {l r : Type*} [Fintype l] [Fintype r]
    (P : Matrix l l ℝ) (Q : Matrix r r ℝ) :
    (fromBlocks P (0 : Matrix l r ℝ) (0 : Matrix r l ℝ) Q).pinv =
      fromBlocks P.pinv 0 0 Q.pinv := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact (isHermitian_mul_pinv P).fromBlocks conjTranspose_zero (isHermitian_mul_pinv Q)
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact (isHermitian_pinv_mul P).fromBlocks conjTranspose_zero (isHermitian_pinv_mul Q)

/-- For a symmetric $2 \times 2$ block matrix `S = fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂` over $\mathbb{R}$,
the upper-right block of `S.pinv` vanishes if and only if `S₁₂ = 0`. -/
theorem pinv_fromBlocks_toBlocks₁₂_eq_zero_iff {l r : Type*} [Fintype l] [Fintype r]
    {S₁₁ : Matrix l l ℝ} {S₁₂ : Matrix l r ℝ} {S₂₂ : Matrix r r ℝ}
    (h₁₁ : S₁₁.IsSymm) (h₂₂ : S₂₂.IsSymm) :
    (fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂).pinv.toBlocks₁₂ = 0 ↔ S₁₂ = 0 := by
  refine ⟨fun h₁₂ ↦ ?_, fun h₁₂ ↦ ?_⟩
  · let S := fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂
    have hS : S.IsSymm := by
      simp [S, IsSymm, fromBlocks_transpose, h₁₁.eq, h₂₂.eq]
    have hW : S.pinv.IsSymm := isSymm_pinv hS
    have h₂₁ : S.pinv.toBlocks₂₁ = 0 := by
      ext i j
      have hij := congrFun (congrFun hW.eq (Sum.inl j)) (Sum.inr i)
      have h0 := congrFun (congrFun h₁₂ j) i
      exact hij.trans h0
    have hblocks : S.pinv = fromBlocks S.pinv.toBlocks₁₁ 0 0 S.pinv.toBlocks₂₂ := by
      conv_lhs => rw [← fromBlocks_toBlocks S.pinv]
      rw [h₁₂, h₂₁]
    have hpinv := congrArg Matrix.pinv hblocks
    rw [pinv_pinv, pinv_fromBlocks_zero] at hpinv
    simpa [S] using congrArg toBlocks₁₂ hpinv
  · subst h₁₂
    rw [transpose_zero, pinv_fromBlocks_zero, toBlocks_fromBlocks₁₂]

/-- The **Schur--Banachiewicz generalized inverse** of a symmetric $2 \times 2$ block matrix
`fromBlocks A F Fᵀ D` with respect to the `(1,1)` block `A` and its generalized Schur complement
`S = D - Fᵀ * A.pinv * F`:
$$
  \Omega = \begin{pmatrix}
    A^+ + A^+ F S^+ F^\top A^+ & -A^+ F S^+ \\
    -S^+ F^\top A^+ & S^+
  \end{pmatrix}.
$$ -/
noncomputable def schurBanachiewiczInv {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (F : Matrix m n ℝ) (D : Matrix n n ℝ) :
    Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  let S := genSchurComplement₁₁ F Fᵀ D A.pinv
  fromBlocks
    (A.pinv + A.pinv * F * S.pinv * Fᵀ * A.pinv)
    (-(A.pinv * F * S.pinv))
    (-(S.pinv * Fᵀ * A.pinv))
    S.pinv

/-- Definitional expansion of `Matrix.schurBanachiewiczInv`. -/
theorem schurBanachiewiczInv_def {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (F : Matrix m n ℝ) (D : Matrix n n ℝ) :
    schurBanachiewiczInv A F D =
      let S := genSchurComplement₁₁ F Fᵀ D A.pinv
      fromBlocks
        (A.pinv + A.pinv * F * S.pinv * Fᵀ * A.pinv)
        (-(A.pinv * F * S.pinv))
        (-(S.pinv * Fᵀ * A.pinv))
        S.pinv :=
  rfl

/-- Upper-left `(1,1)` block of `Matrix.schurBanachiewiczInv`. -/
@[simp, grind =]
theorem toBlocks₁₁_schurBanachiewiczInv {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (F : Matrix m n ℝ) (D : Matrix n n ℝ) :
    (schurBanachiewiczInv A F D).toBlocks₁₁ =
      A.pinv + A.pinv * F * (genSchurComplement₁₁ F Fᵀ D A.pinv).pinv * Fᵀ * A.pinv :=
  rfl

/-- Upper-right `(1,2)` block of `Matrix.schurBanachiewiczInv`. -/
@[simp, grind =]
theorem toBlocks₁₂_schurBanachiewiczInv {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (F : Matrix m n ℝ) (D : Matrix n n ℝ) :
    (schurBanachiewiczInv A F D).toBlocks₁₂ =
      -(A.pinv * F * (genSchurComplement₁₁ F Fᵀ D A.pinv).pinv) :=
  rfl

/-- Lower-left `(2,1)` block of `Matrix.schurBanachiewiczInv`. -/
@[simp, grind =]
theorem toBlocks₂₁_schurBanachiewiczInv {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (F : Matrix m n ℝ) (D : Matrix n n ℝ) :
    (schurBanachiewiczInv A F D).toBlocks₂₁ =
      -((genSchurComplement₁₁ F Fᵀ D A.pinv).pinv * Fᵀ * A.pinv) :=
  rfl

/-- Lower-right `(2,2)` block of `Matrix.schurBanachiewiczInv`, equal to the Moore--Penrose
pseudoinverse of the generalized Schur complement `D - Fᵀ * A.pinv * F`. -/
@[simp, grind =]
theorem toBlocks₂₂_schurBanachiewiczInv {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (F : Matrix m n ℝ) (D : Matrix n n ℝ) :
    (schurBanachiewiczInv A F D).toBlocks₂₂ =
      (genSchurComplement₁₁ F Fᵀ D A.pinv).pinv :=
  rfl

/-- If `A` and `D` are symmetric, then `schurBanachiewiczInv A F D` is symmetric. -/
theorem isSymm_schurBanachiewiczInv {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} (F : Matrix m n ℝ) {D : Matrix n n ℝ}
    (hA : A.IsSymm) (hD : D.IsSymm) :
    (schurBanachiewiczInv A F D).IsSymm := by
  let S := genSchurComplement₁₁ F Fᵀ D A.pinv
  have hApinv : A.pinv.IsSymm := isSymm_pinv hA
  have hS : S.IsSymm := by
    rw [IsSymm, transpose_genSchurComplement₁₁, transpose_transpose, hD.eq, hApinv.eq]
  have hSpinv : S.pinv.IsSymm := isSymm_pinv hS
  rw [IsSymm, schurBanachiewiczInv_def]
  change (fromBlocks (A.pinv + A.pinv * F * S.pinv * Fᵀ * A.pinv) (-(A.pinv * F * S.pinv))
      (-(S.pinv * Fᵀ * A.pinv)) S.pinv)ᵀ =
    fromBlocks (A.pinv + A.pinv * F * S.pinv * Fᵀ * A.pinv) (-(A.pinv * F * S.pinv))
      (-(S.pinv * Fᵀ * A.pinv)) S.pinv
  rw [fromBlocks_transpose]
  simp only [transpose_add, transpose_neg, transpose_mul, transpose_transpose, hApinv.eq,
    hSpinv.eq, Matrix.mul_assoc]

/-- For a positive-semidefinite block matrix `fromBlocks A F Fᵀ D`, the off-diagonal block `F`
satisfies `A * A.pinv * F = F`. -/
theorem mul_pinv_mul_eq_of_posSemidef {m n : Type*} [Fintype m]
    {A : Matrix m m ℝ} {F : Matrix m n ℝ} {D : Matrix n n ℝ}
    (h : (fromBlocks A F Fᵀ D).PosSemidef) :
    A * A.pinv * F = F := by
  have hH : (fromBlocks A F Fᴴ D).PosSemidef := by
    rwa [conjTranspose_eq_transpose_of_trivial]
  have hA : A.IsSymm := by
    have hAH := (isHermitian_fromBlocks_iff.mp hH.isHermitian).1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hAH
  have hApinvH : A.pinv.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact isSymm_pinv hA
  exact hH.mul_eq_of_mul_eq hApinvH (mul_pinv_mul_self A)

/-- For a positive-semidefinite block matrix `fromBlocks A F Fᵀ D`, the lower-left off-diagonal
block `Fᵀ` lies in the row space of `A`: `(Fᵀ * A.pinv) * A = Fᵀ`. -/
theorem transpose_mul_pinv_mul_eq_of_posSemidef {m n : Type*} [Fintype m]
    {A : Matrix m m ℝ} {F : Matrix m n ℝ} {D : Matrix n n ℝ}
    (h : (fromBlocks A F Fᵀ D).PosSemidef) :
    Fᵀ * A.pinv * A = Fᵀ := by
  have hH : (fromBlocks A F Fᴴ D).PosSemidef := by
    rwa [conjTranspose_eq_transpose_of_trivial]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hH.conjTranspose_mul_eq_of_mul_eq (mul_pinv_mul_self A)

private lemma schurBanachiewiczInv_eq_blockUpperShear_mul_blockLowerShear
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (F : Matrix m n ℝ) (D : Matrix n n ℝ) :
    schurBanachiewiczInv A F D =
      blockUpperShear (-(A.pinv * F)) *
        fromBlocks A.pinv 0 0 (genSchurComplement₁₁ F Fᵀ D A.pinv).pinv *
        blockLowerShear (-(Fᵀ * A.pinv)) := by
  simp [schurBanachiewiczInv, blockUpperShear_def, blockLowerShear_def, fromBlocks_multiply,
    Matrix.mul_assoc]

private lemma fromBlocks_eq_blockLowerShear_mul_blockUpperShear_of_posSemidef
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℝ} {F : Matrix m n ℝ} {D : Matrix n n ℝ}
    (h : (fromBlocks A F Fᵀ D).PosSemidef) :
    fromBlocks A F Fᵀ D =
      blockLowerShear (Fᵀ * A.pinv) *
        fromBlocks A 0 0 (genSchurComplement₁₁ F Fᵀ D A.pinv) *
        blockUpperShear (A.pinv * F) :=
  fromBlocks_eq_blockLowerShear_mul_blockUpperShear₁₁ D
    (transpose_mul_pinv_mul_eq_of_posSemidef h) (mul_pinv_mul_eq_of_posSemidef h)

/-- For a positive-semidefinite block matrix `M = fromBlocks A F Fᵀ D`, the Schur--Banachiewicz
generalized inverse `Ω = schurBanachiewiczInv A F D` is an inner `{1}`-inverse satisfying
`M * Ω * M = M`. -/
theorem mul_schurBanachiewiczInv_mul_self_of_posSemidef {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {F : Matrix m n ℝ} {D : Matrix n n ℝ}
    (h : (fromBlocks A F Fᵀ D).PosSemidef) :
    fromBlocks A F Fᵀ D * schurBanachiewiczInv A F D * fromBlocks A F Fᵀ D =
      fromBlocks A F Fᵀ D := by
  classical
  let S := genSchurComplement₁₁ F Fᵀ D A.pinv
  let L := blockLowerShear (Fᵀ * A.pinv)
  let L' := blockLowerShear (-(Fᵀ * A.pinv))
  let U := blockUpperShear (A.pinv * F)
  let U' := blockUpperShear (-(A.pinv * F))
  have hM : fromBlocks A F Fᵀ D = L * fromBlocks A 0 0 S * U :=
    fromBlocks_eq_blockLowerShear_mul_blockUpperShear_of_posSemidef h
  have hΩ : schurBanachiewiczInv A F D = U' * fromBlocks A.pinv 0 0 S.pinv * L' :=
    schurBanachiewiczInv_eq_blockUpperShear_mul_blockLowerShear A F D
  have hUU' : U * U' = 1 := by
    dsimp only [U, U']
    rw [← blockUpperShear_add, add_neg_cancel, blockUpperShear_zero]
  have hL'L : L' * L = 1 := by
    dsimp only [L, L']
    rw [← blockLowerShear_add, neg_add_cancel, blockLowerShear_zero]
  have hdiag :
      fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) S *
          fromBlocks A.pinv 0 0 S.pinv *
          fromBlocks A 0 0 S =
        fromBlocks A 0 0 S := by
    simp [fromBlocks_multiply]
  rw [hΩ]
  conv_lhs =>
    rw [hM]
  calc (L * fromBlocks A 0 0 S * U) * (U' * fromBlocks A.pinv 0 0 S.pinv * L') *
          (L * fromBlocks A 0 0 S * U)
      = L * fromBlocks A 0 0 S * (U * U') * fromBlocks A.pinv 0 0 S.pinv *
          (L' * L) * fromBlocks A 0 0 S * U := by
        simp only [Matrix.mul_assoc]
    _ = L * (fromBlocks A 0 0 S * fromBlocks A.pinv 0 0 S.pinv * fromBlocks A 0 0 S) * U := by
        rw [hUU', hL'L, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = L * fromBlocks A 0 0 S * U := by rw [hdiag]
    _ = fromBlocks A F Fᵀ D := hM.symm

/-- For a positive-semidefinite block matrix `M = fromBlocks A F Fᵀ D`, the Schur--Banachiewicz
generalized inverse `schurBanachiewiczInv A F D` is a reflexive Penrose `{1,2}`-inverse of `M`. -/
theorem isReflexiveInverse_schurBanachiewiczInv_of_posSemidef {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {F : Matrix m n ℝ} {D : Matrix n n ℝ}
    (h : (fromBlocks A F Fᵀ D).PosSemidef) :
    IsReflexiveInverse (fromBlocks A F Fᵀ D) (schurBanachiewiczInv A F D) := by
  classical
  refine ⟨mul_schurBanachiewiczInv_mul_self_of_posSemidef h, ?_⟩
  let S := genSchurComplement₁₁ F Fᵀ D A.pinv
  let L := blockLowerShear (Fᵀ * A.pinv)
  let L' := blockLowerShear (-(Fᵀ * A.pinv))
  let U := blockUpperShear (A.pinv * F)
  let U' := blockUpperShear (-(A.pinv * F))
  have hM : fromBlocks A F Fᵀ D = L * fromBlocks A 0 0 S * U :=
    fromBlocks_eq_blockLowerShear_mul_blockUpperShear_of_posSemidef h
  have hΩ : schurBanachiewiczInv A F D = U' * fromBlocks A.pinv 0 0 S.pinv * L' :=
    schurBanachiewiczInv_eq_blockUpperShear_mul_blockLowerShear A F D
  have hUUL : U * U' = 1 := by
    dsimp only [U, U']
    rw [← blockUpperShear_add, add_neg_cancel, blockUpperShear_zero]
  have hLL' : L' * L = 1 := by
    dsimp only [L, L']
    rw [← blockLowerShear_add, neg_add_cancel, blockLowerShear_zero]
  have hdiag :
      fromBlocks A.pinv (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) S.pinv *
          fromBlocks A 0 0 S *
          fromBlocks A.pinv 0 0 S.pinv =
        fromBlocks A.pinv 0 0 S.pinv := by
    simp [fromBlocks_multiply]
  rw [hM]
  conv_lhs =>
    rw [hΩ]
  calc (U' * fromBlocks A.pinv 0 0 S.pinv * L') * (L * fromBlocks A 0 0 S * U) *
          (U' * fromBlocks A.pinv 0 0 S.pinv * L')
      = U' * fromBlocks A.pinv 0 0 S.pinv * (L' * L) * fromBlocks A 0 0 S *
          (U * U') * fromBlocks A.pinv 0 0 S.pinv * L' := by
        simp only [Matrix.mul_assoc]
    _ = U' * (fromBlocks A.pinv 0 0 S.pinv * fromBlocks A 0 0 S *
          fromBlocks A.pinv 0 0 S.pinv) * L' := by
        rw [hLL', hUUL, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = U' * fromBlocks A.pinv 0 0 S.pinv * L' := by rw [hdiag]
    _ = schurBanachiewiczInv A F D := hΩ.symm

end SchurBanachiewicz

end Papers.arxiv_2603_24763
