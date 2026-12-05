module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew A. Herman, Stephen Doro,
   "Statistics of a multi-factor function from its Fourier transform", arXiv:2605.02248,
   https://arxiv.org/abs/2605.02248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02248.FourierTransform
public import Mathlib.LinearAlgebra.Matrix.Circulant

import Mathlib.Tactic.FinCases

/-!
# Circulant Matrices, Subtraction Tables, and the Index Annihilation Theorem

Formalizes Sections 2.6, 2.7, 3.1, and 3.2 of Matthew A. Herman and Stephen Doro,
*Statistics of a multi-factor function from its Fourier transform* (`arXiv:2605.02248`), under
standard Lean axioms:

1. **Circulant permutation basis and generalized circulant matrices** (`zmodShiftMatrix`,
   `multiFactorShiftBasis`, `circMatrix`), Kronecker factorization
   $\boldsymbol{P}_G^k = \bigotimes_{\ell=1}^n \boldsymbol{P}_{\mathbb{Z}_{N_\ell}}^{k_\ell}$,
   basis expansion $\boldsymbol{C}_{\boldsymbol{f}} = \sum_k f_k \boldsymbol{P}_G^k$, row/column
   and product formulas, single-factor specialization, and $\mathbb{Z}_2^n$ symmetry and
   $2 \times 2$ block decomposition.
2. **Subtraction tables and circulant convolution** (`subtractionTable`), the Latin-square
   uniqueness property, $\mathbb{Z}_2^n$ addition-table symmetry, matrix-vector convolution
   $\boldsymbol{f} \ast \boldsymbol{g} = \boldsymbol{C}_{\boldsymbol{f}} \boldsymbol{g}$,
   autoconvolution power law
   $\boldsymbol{C}_{\ast^m \boldsymbol{f}} = \boldsymbol{C}_{\boldsymbol{f}}^m$,
   and the currying linear operator (`convCurryLM`).
3. **Moments in the Fourier domain and Index Annihilation**
   (`generalMoment_eq_dotProduct_iterConv`, `variance_eq_sum_erase_zero`, the
   $\mathbb{Z}_3 \times \mathbb{Z}_2$ 10-term example `z3z2_rawMoment_three`,
   `circMatrix_pow_apply`, `generalMoment_eq_circMatrix_pow_diag`,
   `generalMoment_eq_sum_annihilating`, `rawMoment_eq_sum_annihilating`,
   `centralMoment_eq_sum_annihilating`, $m = 1, 2$ implications, and recursive moment-pair
   identities).

## Main declarations

* `Papers.arxiv_2605_02248.zmodShiftMatrix`, `Papers.arxiv_2605_02248.multiFactorShiftBasis`:
  single-factor and multi-factor circulant permutation matrices.
* `Papers.arxiv_2605_02248.circMatrix`, `Papers.arxiv_2605_02248.subtractionTable`,
  `Papers.arxiv_2605_02248.convCurryLM`: generalized circulant matrices, group subtraction
  tables, and the convolution currying operator.
* `Papers.arxiv_2605_02248.generalMoment_eq_dotProduct_iterConv`,
  `Papers.arxiv_2605_02248.generalMoment_eq_dotProduct_iterConv_forwardDFT`:
  Fourier-domain $m$-th general moment via iterated autoconvolution.
* `Papers.arxiv_2605_02248.generalMoment_eq_sum_annihilating`,
  `Papers.arxiv_2605_02248.generalMoment_eq_sum_annihilating_forwardDFT`,
  `Papers.arxiv_2605_02248.centralMoment_eq_sum_annihilating`:
  $m$-Coefficient / Index Annihilation Theorem and central-moment specialization.

## Source correspondence

* `Statistics_multi-factor_fnc_from_Fourier_transform_arXiv.tex`:
  - Section 2.6, `\label{Def:CircMatrix_generalExample_Z2n}`
    (lines 278–359): `zmodShiftMatrix`, `multiFactorShiftBasis`, `circMatrix`,
    `circMatrix_eq_sum_multiFactorShiftBasis`, `circMatrix_mul_apply_sum_add`,
    `circMatrix_transpose_zmodTwo`, `circMatrix_zmodTwo_fromBlocks`.
  - Section 2.6.2,
    `\label{Def:C_f<-->A_G}` (lines 362–390): `subtractionTable`,
    `circMatrix_eq_map_subtractionTable`, `subtractionTable_row_existsUnique`,
    `subtractionTable_col_existsUnique`, `subtractionTable_zmodTwo_eq_add`.
  - Section 2.7, Remark 4 (lines 392–408):
    `circularConv_eq_circMatrix_mulVec`, `circMatrix_circularConv`, `circMatrix_iterConv`,
    `convCurryLM`.
  - Section 3.1,
    `\label{Eq:variance_|fj|^2}` (lines 411–457): `generalMoment_eq_dotProduct_iterConv`,
    `variance_eq_groupNorm_sq_diminished`, `variance_eq_sum_erase_zero`.
  - Section 3.1.2, `\label{ThmEq:mthMoment_mu}`
    (lines 460–553): `z3z2_rawMoment_three`, `circMatrix_pow_apply`,
    `generalMoment_eq_circMatrix_pow_diag`, `generalMoment_eq_sum_annihilating`,
    `multiFactorGroup_sum_eq_zero_iff`, `centralMoment_eq_sum_annihilating`.
  - Section 3.2 (`\label{Sec:ComputationalComplexity}`, lines 556–571):
    `iterConv_succ_eq_circMatrix_mulVec`, `generalMoment_two_mul_sub_one_eq_dotProduct`,
    `generalMoment_two_mul_eq_dotProduct`.

## Formalization Notes

* In Section 3.1.2 (line 527), for $m = 2$, the reduction
  $\sum_{j \in G} \hat{f}_j^{(a)} \hat{f}_{-j}^{(a)} = \sum_{j \in G} |\hat{f}_j^{(a)}|^2$
  for real-valued $\boldsymbol{f}$ implicitly requires $a \in \mathbb{R}$ (`star a = a`), since
  $(\hat{f}_0^{(a)})^2 = (\mu - a)^2 \ne |\mu - a|^2$ for non-real $a \in \mathbb{C} \setminus
  \mathbb{R}$ (verified by `generalMoment_two_complex_shift_ne_norm_sq`).
-/

public section

open scoped BigOperators Kronecker Matrix

namespace Papers.arxiv_2605_02248

/-! ### Section 2.6: Circulant Permutation Basis and Generalized Circulant Matrices -/

section CirculantBasis

/-- Basic circulant permutation matrix $\boldsymbol{P}_{\mathbb{Z}_N} =
(\boldsymbol{e}_1, \ldots, \boldsymbol{e}_{N-1}, \boldsymbol{e}_0)$ on $\mathbb{Z}_N$. -/
def zmodShiftMatrix (N : ℕ) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun i j ↦ if i - j = 1 then 1 else 0

theorem zmodShiftMatrix_def (N : ℕ) :
    zmodShiftMatrix N = Matrix.of fun i j ↦ if i - j = 1 then 1 else 0 := by rfl

@[simp, grind =]
theorem zmodShiftMatrix_apply (N : ℕ) (i j : ZMod N) :
    zmodShiftMatrix N i j = if i - j = 1 then 1 else 0 := by rfl

/-- The $j$-th column of `zmodShiftMatrix N` is the shifted standard basis vector
$\boldsymbol{e}_{j + 1}$. -/
theorem zmodShiftMatrix_col (N : ℕ) (j : ZMod N) :
    (fun i ↦ zmodShiftMatrix N i j) = stdBasis (j + 1) := by
  ext i
  rw [zmodShiftMatrix_apply]
  by_cases hi : i = j + 1
  · subst hi; simp
  · have hsub : i - j ≠ 1 := fun h ↦ hi (by rw [← h]; ring)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsub), stdBasis_of_ne hi]

/-- Explicit entry formula for powers of `zmodShiftMatrix N`:
$(\boldsymbol{P}_{\mathbb{Z}_N}^k)_{i, j} = \mathbf{1}_{i - j = k}$. -/
theorem zmodShiftMatrix_pow_apply (N : ℕ) [NeZero N] (k : ℕ) (i j : ZMod N) :
    (zmodShiftMatrix N ^ k) i j = if i - j = (k : ZMod N) then 1 else 0 := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply, sub_eq_zero]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hsum : (∑ l : ZMod N, (zmodShiftMatrix N ^ k) i l * zmodShiftMatrix N l j) =
        (zmodShiftMatrix N ^ k) i (j + 1) * zmodShiftMatrix N (j + 1) j := by
      refine Finset.sum_eq_single (j + 1) ?_ (fun hm ↦ absurd (Finset.mem_univ _) hm)
      intro l _ hl
      have hne : l - j ≠ 1 := fun h ↦ hl (by rw [← h]; ring)
      simp [hne]
    rw [hsum, ih, zmodShiftMatrix_apply]
    have h1 : j + 1 - j = (1 : ZMod N) := by ring
    have heq : i - (j + 1) = (k : ZMod N) ↔ i - j = (k : ZMod N) + 1 :=
      ⟨fun h ↦ by rw [← h]; ring,
       fun h ↦ by rw [← add_sub_cancel_right (k : ZMod N) 1, ← h]; ring⟩
    simp [h1, Nat.cast_succ, heq]

/-- Residue-indexed entry formula for `(zmodShiftMatrix N ^ k.val) i j`. -/
theorem zmodShiftMatrix_pow_val_apply (N : ℕ) [NeZero N] (k i j : ZMod N) :
    (zmodShiftMatrix N ^ k.val) i j = if i - j = k then 1 else 0 := by
  rw [zmodShiftMatrix_pow_apply, ZMod.natCast_zmod_val]

/-- The $N$-th power of `zmodShiftMatrix N` is the identity matrix. -/
@[simp]
theorem zmodShiftMatrix_pow_card (N : ℕ) [NeZero N] : zmodShiftMatrix N ^ N = 1 := by
  ext i j
  rw [zmodShiftMatrix_pow_apply, ZMod.natCast_self]
  simp [Matrix.one_apply, sub_eq_zero]

/-- Multi-factor circulant permutation basis matrix
$\boldsymbol{P}_G^k = \bigotimes_{\ell=1}^n \boldsymbol{P}_{\mathbb{Z}_{N_\ell}}^{k_\ell}$ on
$G = \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$. -/
def multiFactorShiftBasis {n : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)]
    (k : MultiFactorGroup N) : Matrix (MultiFactorGroup N) (MultiFactorGroup N) ℂ :=
  Matrix.of fun i j ↦ ∏ ℓ : Fin n, (zmodShiftMatrix (N ℓ) ^ (k ℓ).val) (i ℓ) (j ℓ)

theorem multiFactorShiftBasis_def {n : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)]
    (k : MultiFactorGroup N) :
    multiFactorShiftBasis k =
      Matrix.of fun i j ↦ ∏ ℓ : Fin n, (zmodShiftMatrix (N ℓ) ^ (k ℓ).val) (i ℓ) (j ℓ) := by rfl

@[simp, grind =]
theorem multiFactorShiftBasis_apply {n : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)]
    (k i j : MultiFactorGroup N) :
    multiFactorShiftBasis k i j = if i - j = k then 1 else 0 := by
  rw [multiFactorShiftBasis_def, Matrix.of_apply]
  have hterm : ∀ ℓ : Fin n,
      (zmodShiftMatrix (N ℓ) ^ (k ℓ).val) (i ℓ) (j ℓ) = if i ℓ - j ℓ = k ℓ then 1 else 0 :=
    fun ℓ ↦ zmodShiftMatrix_pow_val_apply (N ℓ) (k ℓ) (i ℓ) (j ℓ)
  simp_rw [hterm]
  by_cases h : i - j = k
  · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd h hc)]
    refine Finset.prod_eq_one fun ℓ _ ↦ ?_
    have hℓ : i ℓ - j ℓ = k ℓ := by rw [← multiFactorGroup_sub_apply]; exact congr_fun h ℓ
    simp [hℓ]
  · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h)]
    have hex : ∃ ℓ : Fin n, i ℓ - j ℓ ≠ k ℓ := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨ℓ, hℓ⟩
    exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [hℓ])

/-- Kronecker product factorization of `multiFactorShiftBasis` along the leading factor:
$\boldsymbol{P}_G^k = \boldsymbol{P}_{\mathbb{Z}_{M_0}}^{k_0} \otimes
\boldsymbol{P}_{G'}^{k'}$. -/
theorem multiFactorShiftBasis_succ_eq_kronecker {m : ℕ} (M : Fin (m + 1) → ℕ)
    [hM : ∀ ℓ, NeZero (M ℓ)] (k : MultiFactorGroup M) :
    have htail : ∀ ℓ : Fin m, NeZero (M ℓ.succ) := fun ℓ ↦ hM ℓ.succ
    multiFactorShiftBasis k =
      Matrix.reindex (Fin.consEquiv fun ℓ ↦ ZMod (M ℓ)) (Fin.consEquiv fun ℓ ↦ ZMod (M ℓ))
        ((zmodShiftMatrix (M 0) ^ (k 0).val) ⊗ₖ
          @multiFactorShiftBasis m (fun ℓ ↦ M ℓ.succ) htail (fun ℓ ↦ k ℓ.succ)) := by
  ext i j
  simp only [multiFactorShiftBasis_def, Matrix.of_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Fin.consEquiv_symm_apply, Matrix.kronecker_apply]
  rw [Fin.prod_univ_succ]
  rfl

/-- The zeroth multi-factor shift basis matrix is the identity matrix. -/
@[simp]
theorem multiFactorShiftBasis_zero {n : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)] :
    multiFactorShiftBasis (0 : MultiFactorGroup N) = 1 := by
  ext i j; simp [Matrix.one_apply, sub_eq_zero]

/-- Multiplicativity of the multi-factor circulant permutation basis:
$\boldsymbol{P}_G^a \boldsymbol{P}_G^b = \boldsymbol{P}_G^{a \oplus b}$. -/
theorem multiFactorShiftBasis_mul {n : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)]
    (a b : MultiFactorGroup N) :
    multiFactorShiftBasis a * multiFactorShiftBasis b = multiFactorShiftBasis (a + b) := by
  ext i j
  rw [Matrix.mul_apply]
  have hsum : (∑ l : MultiFactorGroup N,
      multiFactorShiftBasis a i l * multiFactorShiftBasis b l j) =
      multiFactorShiftBasis a i (b + j) * multiFactorShiftBasis b (b + j) j := by
    refine Finset.sum_eq_single (b + j) ?_ (fun hm ↦ absurd (Finset.mem_univ _) hm)
    intro l _ hl
    have hne : l - j ≠ b := fun h ↦ hl (by rw [← h]; abel)
    simp [hne]
  have heq : i - (b + j) = a ↔ i - j = a + b :=
    ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [← add_sub_cancel_right a b, ← h]; abel⟩
  rw [hsum, multiFactorShiftBasis_apply, multiFactorShiftBasis_apply, multiFactorShiftBasis_apply]
  simp [heq]

/-- The family $\{\boldsymbol{P}_G^k\}_{k \in G}$ is linearly independent over $\mathbb{C}$. -/
theorem multiFactorShiftBasis_linearIndependent {n : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)] :
    LinearIndependent ℂ (multiFactorShiftBasis (N := N)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h0 := congr_arg (fun M : Matrix (MultiFactorGroup N) (MultiFactorGroup N) ℂ ↦ M k 0) hc
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, multiFactorShiftBasis_apply,
    sub_zero, Matrix.zero_apply] at h0
  rw [Finset.sum_eq_single k] at h0
  · simpa using h0
  · intro l _ hl; simp [Ne.symm hl]
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

end CirculantBasis

section GeneralizedCirculant

/-- Generalized circulant matrix $\boldsymbol{C}_{\boldsymbol{f}}(i, j) = f_{i \ominus j}$
associated with $\boldsymbol{f} : G \to \mathbb{C}$, wrapping `Matrix.circulant`. -/
def circMatrix {G : Type*} [Sub G] (f : G → ℂ) : Matrix G G ℂ :=
  Matrix.circulant f

theorem circMatrix_def {G : Type*} [Sub G] (f : G → ℂ) :
    circMatrix f = Matrix.circulant f := by rfl

@[simp, grind =]
theorem circMatrix_apply {G : Type*} [Sub G] (f : G → ℂ) (i j : G) :
    circMatrix f i j = f (i - j) := by rfl

/-- Basis expansion of a multi-factor circulant matrix:
$\boldsymbol{C}_{\boldsymbol{f}} = \sum_{k \in G} f_k \boldsymbol{P}_G^k$. -/
theorem circMatrix_eq_sum_multiFactorShiftBasis {n : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)]
    (f : MultiFactorGroup N → ℂ) :
    circMatrix f = ∑ k : MultiFactorGroup N, f k • multiFactorShiftBasis k := by
  ext i j
  simp only [circMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    multiFactorShiftBasis_apply]
  rw [Finset.sum_eq_single (i - j)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro hmem; exact absurd (Finset.mem_univ (i - j)) hmem

/-- Single-factor basis expansion on $\mathbb{Z}_N$:
$\boldsymbol{C}_{\boldsymbol{f}} = \sum_{k \in \mathbb{Z}_N} f_k \boldsymbol{P}_{\mathbb{Z}_N}^k$.
-/
theorem circMatrix_zmod_eq_sum_pow (N : ℕ) [NeZero N] (f : ZMod N → ℂ) :
    circMatrix f = ∑ k : ZMod N, f k • zmodShiftMatrix N ^ k.val := by
  ext i j
  simp only [circMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    zmodShiftMatrix_pow_val_apply]
  rw [Finset.sum_eq_single (i - j)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro hmem; exact absurd (Finset.mem_univ (i - j)) hmem

/-- The $j$-th column of `circMatrix f` is the circulant shift $\mathcal{S}_j \boldsymbol{f}$. -/
theorem circMatrix_col {G : Type*} [AddCommGroup G] (f : G → ℂ) (j : G) :
    (fun i ↦ circMatrix f i j) = circulantShift j f := by
  ext i; rw [circMatrix_apply, circulantShift_apply]

/-- The $i$-th row of `circMatrix f` is $\mathcal{S}_i \boldsymbol{f}_\ominus$. -/
theorem circMatrix_row {G : Type*} [AddCommGroup G] (f : G → ℂ) (i : G) :
    (fun j ↦ circMatrix f i j) = circulantShift i (negOrder f) := by
  ext j; rw [circMatrix_apply, circulantShift_apply, negOrder_apply, neg_sub]

/-- Every diagonal entry of `circMatrix f` equals $f_0$. -/
theorem circMatrix_diag {G : Type*} [AddCommGroup G] (f : G → ℂ) (i : G) :
    circMatrix f i i = f 0 := by
  rw [circMatrix_apply, sub_self]

/-- Entrywise dot-product formula for the product of two circulant matrices:
$(\boldsymbol{C}_{\boldsymbol{f}} \boldsymbol{C}_{\boldsymbol{g}})_{i, j} =
\langle\!\langle \mathcal{S}_i \boldsymbol{f}_\ominus, \mathcal{S}_j \boldsymbol{g}
\rangle\!\rangle$. -/
theorem circMatrix_mul_apply_dotProduct {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) (i j : G) :
    (circMatrix f * circMatrix g) i j =
      circulantShift i (negOrder f) ⬝ᵥ circulantShift j g := by
  rw [Matrix.mul_apply, dotProduct]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [circMatrix_apply, circMatrix_apply, circulantShift_apply, negOrder_apply, neg_sub,
    circulantShift_apply]

/-- Explicit index-sum formula for
$(\boldsymbol{C}_{\boldsymbol{f}} \boldsymbol{C}_{\boldsymbol{g}})_{i, j}$. -/
theorem circMatrix_mul_apply_sum {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) (i j : G) :
    (circMatrix f * circMatrix g) i j = ∑ l : G, f (i - l) * g (l - j) := by
  rw [Matrix.mul_apply]; rfl

/-- Pairwise-sum representation of
$(\boldsymbol{C}_{\boldsymbol{f}} \boldsymbol{C}_{\boldsymbol{g}})_{i, j}$:
$\sum_{p + q = i - j} f_p g_q$. -/
theorem circMatrix_mul_apply_sum_add {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f g : G → ℂ) (i j : G) :
    (circMatrix f * circMatrix g) i j =
      ∑ p : G, ∑ q : G, if p + q = i - j then f p * g q else 0 := by
  rw [circMatrix_mul_apply_sum]
  have hinner : ∀ p : G,
      (∑ q : G, if p + q = i - j then f p * g q else 0) = f p * g (i - j - p) := by
    intro p
    rw [Finset.sum_eq_single (i - j - p)]
    · have hp : p + (i - j - p) = i - j := by abel
      simp [hp]
    · intro q _ hq
      have hne : p + q ≠ i - j := fun h ↦ hq (eq_sub_of_add_eq' h)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hinner]
  refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun l ↦ ?_
  simp only [Equiv.subLeft_apply]
  congr 2; abel

end GeneralizedCirculant

section BinaryHypercubeCirculant

private lemma zmodTwo_neg_eq (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

private lemma zmodTwo_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, zmodTwo_neg_eq]

private lemma zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- On the binary hypercube $\mathbb{Z}_2^n$, every element equals its own additive inverse, so
every circulant matrix is symmetric. -/
theorem circMatrix_transpose_zmodTwo {n : ℕ}
    (f : MultiFactorGroup (fun _ : Fin n ↦ 2) → ℂ) :
    (circMatrix f)ᵀ = circMatrix f := by
  ext i j
  simp only [Matrix.transpose_apply, circMatrix_apply]
  congr 1; ext ℓ
  simp [zmodTwo_sub_eq_add, add_comm]

/-- Equivalence splitting $\mathbb{Z}_2^{m+1}$ into two copies of $\mathbb{Z}_2^m$ according to
the leading binary coordinate. -/
def zmodTwoSumEquiv (m : ℕ) :
    MultiFactorGroup (fun _ : Fin (m + 1) ↦ 2) ≃
      MultiFactorGroup (fun _ : Fin m ↦ 2) ⊕ MultiFactorGroup (fun _ : Fin m ↦ 2) where
  toFun i := if i 0 = 0 then Sum.inl (fun ℓ ↦ i ℓ.succ) else Sum.inr (fun ℓ ↦ i ℓ.succ)
  invFun :=
    Sum.elim (Fin.cons (α := fun _ : Fin (m + 1) ↦ ZMod 2) 0)
      (Fin.cons (α := fun _ : Fin (m + 1) ↦ ZMod 2) 1)
  left_inv i := by
    have hv : i 0 = 0 ∨ i 0 = 1 := zmodTwo_eq_zero_or_one (i 0)
    rcases hv with h0 | h1
    · simp only [h0, ↓reduceIte, Sum.elim_inl]
      ext ℓ; exact Fin.cases (by simp [h0]) (fun _ ↦ rfl) ℓ
    · have hne : (1 : ZMod 2) ≠ 0 := by decide
      simp only [h1, hne, ↓reduceIte, Sum.elim_inr]
      ext ℓ; exact Fin.cases (by simp [h1]) (fun _ ↦ rfl) ℓ
  right_inv x := by
    rcases x with x | x
    · simp
    · simp only [Sum.elim_inr, Fin.cons_zero, Fin.cons_succ]
      have hne : (1 : ZMod 2) ≠ 0 := by decide
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

@[simp]
theorem zmodTwoSumEquiv_symm_inl {m : ℕ} (x : MultiFactorGroup (fun _ : Fin m ↦ 2)) :
    (zmodTwoSumEquiv m).symm (Sum.inl x) =
      Fin.cons (α := fun _ : Fin (m + 1) ↦ ZMod 2) 0 x := by rfl

@[simp]
theorem zmodTwoSumEquiv_symm_inr {m : ℕ} (x : MultiFactorGroup (fun _ : Fin m ↦ 2)) :
    (zmodTwoSumEquiv m).symm (Sum.inr x) =
      Fin.cons (α := fun _ : Fin (m + 1) ↦ ZMod 2) 1 x := by rfl

/-- Macro $2 \times 2$ block decomposition of a circulant matrix on $\mathbb{Z}_2^{m+1}$ into
`Matrix.fromBlocks A B B A`. -/
theorem circMatrix_zmodTwo_fromBlocks {m : ℕ}
    (f : MultiFactorGroup (fun _ : Fin (m + 1) ↦ 2) → ℂ) :
    let e := zmodTwoSumEquiv m
    let A := circMatrix (fun i' : MultiFactorGroup (fun _ : Fin m ↦ 2) ↦ f (Fin.cons 0 i'))
    let B := circMatrix (fun i' : MultiFactorGroup (fun _ : Fin m ↦ 2) ↦ f (Fin.cons 1 i'))
    Matrix.reindex e e (circMatrix f) = Matrix.fromBlocks A B B A := by
  intro e A B
  ext x y
  rcases x with i' | i' <;> rcases y with j' | j' <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      circMatrix_apply, e, zmodTwoSumEquiv_symm_inl, zmodTwoSumEquiv_symm_inr]
  · congr 1; ext ℓ; refine Fin.cases (by simp) (fun _ ↦ rfl) ℓ
  · congr 1; ext ℓ; refine Fin.cases (by simp) (fun _ ↦ rfl) ℓ
  · congr 1; ext ℓ; refine Fin.cases (by simp) (fun _ ↦ rfl) ℓ
  · congr 1; ext ℓ; refine Fin.cases (by simp) (fun _ ↦ rfl) ℓ

/-- Kronecker-block decomposition of a circulant matrix on $\mathbb{Z}_2^{m+1}$ along the
leading factor: $\boldsymbol{I}_2 \otimes \boldsymbol{A} + \boldsymbol{P}_{\mathbb{Z}_2} \otimes
\boldsymbol{B}$. -/
theorem circMatrix_zmodTwo_kronecker {m : ℕ}
    (f : MultiFactorGroup (fun _ : Fin (m + 1) ↦ 2) → ℂ) :
    let A := circMatrix (fun i' : MultiFactorGroup (fun _ : Fin m ↦ 2) ↦ f (Fin.cons 0 i'))
    let B := circMatrix (fun i' : MultiFactorGroup (fun _ : Fin m ↦ 2) ↦ f (Fin.cons 1 i'))
    Matrix.reindex (Fin.consEquiv fun _ ↦ ZMod 2).symm
        (Fin.consEquiv fun _ ↦ ZMod 2).symm (circMatrix f) =
      (1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ A + zmodShiftMatrix 2 ⊗ₖ B := by
  intro A B
  ext ⟨b₁, i'⟩ ⟨b₂, j'⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Fin.consEquiv_apply,
    Matrix.add_apply, Matrix.kronecker_apply, Matrix.one_apply, zmodShiftMatrix_apply,
    circMatrix_apply, A, B]
  have hsub : Fin.cons (α := fun _ : Fin (m + 1) ↦ ZMod 2) b₁ i' - Fin.cons b₂ j' =
      Fin.cons (b₁ - b₂) (i' - j') := by
    ext ℓ; refine Fin.cases (by simp) (fun _ ↦ rfl) ℓ
  rw [hsub]
  by_cases h : b₁ = b₂
  · have hsub0 : b₁ - b₂ = 0 := sub_eq_zero.mpr h
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rw [hsub0, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
      ite_eq_right_iff.mpr (fun hn ↦ absurd hn h01), one_mul, zero_mul, add_zero]
  · have hx : b₁ - b₂ = 0 ∨ b₁ - b₂ = 1 := zmodTwo_eq_zero_or_one (b₁ - b₂)
    have hsub1 : b₁ - b₂ = 1 := hx.resolve_left (fun hz ↦ h (sub_eq_zero.mp hz))
    rw [hsub1, ite_eq_right_iff.mpr (fun hn ↦ absurd hn h),
      ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), zero_mul, one_mul, zero_add]

end BinaryHypercubeCirculant

/-! ### Sections 2.6.2 & 2.7: Subtraction Tables and Convolution via Circulant Powers -/

section SubtractionTables

/-- Index subtraction table $\boldsymbol{\mathcal{A}}_G(i, j) = i \ominus j$ associated with a
group $G$. -/
def subtractionTable (G : Type*) [Sub G] : Matrix G G G :=
  Matrix.of fun i j ↦ i - j

theorem subtractionTable_def (G : Type*) [Sub G] :
    subtractionTable G = Matrix.of fun i j ↦ i - j := by rfl

@[simp, grind =]
theorem subtractionTable_apply (G : Type*) [Sub G] (i j : G) :
    subtractionTable G i j = i - j := by rfl

/-- Mapping each entry $k$ of $\boldsymbol{\mathcal{A}}_G$ to $f_k$ yields the generalized
circulant matrix $\boldsymbol{C}_{\boldsymbol{f}}$. -/
theorem circMatrix_eq_map_subtractionTable {G : Type*} [Sub G] (f : G → ℂ) :
    circMatrix f = (subtractionTable G).map f := by
  ext i j; rfl

/-- Latin-square row property: every element $k \in G$ occurs uniquely in each row of
$\boldsymbol{\mathcal{A}}_G$. -/
theorem subtractionTable_row_existsUnique {G : Type*} [AddCommGroup G] (i k : G) :
    ∃! j : G, subtractionTable G i j = k := by
  refine ⟨i - k, by simp, fun j hj ↦ ?_⟩
  simp only [subtractionTable_apply] at hj; rw [← hj]; abel

/-- Latin-square column property: every element $k \in G$ occurs uniquely in each column of
$\boldsymbol{\mathcal{A}}_G$. -/
theorem subtractionTable_col_existsUnique {G : Type*} [AddCommGroup G] (j k : G) :
    ∃! i : G, subtractionTable G i j = k := by
  refine ⟨k + j, by simp, fun i hi ↦ ?_⟩
  simp only [subtractionTable_apply] at hi; rw [← hi]; abel

/-- On $\mathbb{Z}_2^n$, the subtraction table is symmetric:
$\boldsymbol{\mathcal{A}}_{\mathbb{Z}_2^n}^\top = \boldsymbol{\mathcal{A}}_{\mathbb{Z}_2^n}$. -/
theorem subtractionTable_zmodTwo_transpose {n : ℕ} :
    (subtractionTable (MultiFactorGroup (fun _ : Fin n ↦ 2)))ᵀ =
      subtractionTable (MultiFactorGroup (fun _ : Fin n ↦ 2)) := by
  ext i j ℓ; simp [zmodTwo_sub_eq_add, add_comm]

/-- On $\mathbb{Z}_2^n$, the subtraction table coincides with the addition table:
$\boldsymbol{\mathcal{A}}_{\mathbb{Z}_2^n}(i, j) = i \oplus j$. -/
theorem subtractionTable_zmodTwo_eq_add {n : ℕ}
    (i j : MultiFactorGroup (fun _ : Fin n ↦ 2)) :
    subtractionTable (MultiFactorGroup (fun _ : Fin n ↦ 2)) i j = i + j := by
  ext ℓ; simp [zmodTwo_sub_eq_add]

end SubtractionTables

section CirculantConvolution

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Circular convolution realized as circulant matrix-vector multiplication:
$\boldsymbol{f} \ast \boldsymbol{g} = \boldsymbol{C}_{\boldsymbol{f}} \boldsymbol{g}$. -/
theorem circularConv_eq_circMatrix_mulVec (f g : G → ℂ) :
    circularConv f g = circMatrix f *ᵥ g := by
  ext i; simp [circularConv_apply, Matrix.mulVec, dotProduct]

/-- Symmetric form of circulant matrix-vector convolution:
$\boldsymbol{f} \ast \boldsymbol{g} = \boldsymbol{C}_{\boldsymbol{g}} \boldsymbol{f}$. -/
theorem circularConv_eq_circMatrix_mulVec_comm (f g : G → ℂ) :
    circularConv f g = circMatrix g *ᵥ f := by
  rw [circularConv_comm, circularConv_eq_circMatrix_mulVec]

/-- Product of circulant matrices corresponds to circular convolution:
$\boldsymbol{C}_{\boldsymbol{f} \ast \boldsymbol{g}} =
\boldsymbol{C}_{\boldsymbol{f}} \boldsymbol{C}_{\boldsymbol{g}}$. -/
theorem circMatrix_circularConv (f g : G → ℂ) :
    circMatrix (circularConv f g) = circMatrix f * circMatrix g := by
  rw [circMatrix_def, circMatrix_def, circMatrix_def, circularConv_eq_circMatrix_mulVec,
    circMatrix_def, Matrix.circulant_mul]

/-- Iterated autoconvolution corresponds to matrix powers of the circulant matrix:
$\boldsymbol{C}_{\ast^m \boldsymbol{f}} = \boldsymbol{C}_{\boldsymbol{f}}^m$. -/
theorem circMatrix_iterConv [DecidableEq G] (m : ℕ) (f : G → ℂ) :
    circMatrix (iterConv m f) = circMatrix f ^ m := by
  induction m with
  | zero =>
    rw [iterConv_zero, circMatrix_def, stdBasis_eq_piSingle, pow_zero,
      Matrix.circulant_single_one]
  | succ m ih =>
    rw [iterConv_succ, circMatrix_circularConv, ih, pow_succ]

/-- Convolution currying linear operator sending $\boldsymbol{f} \in L(G)$ to the linear
endomorphism $\boldsymbol{g} \mapsto \boldsymbol{C}_{\boldsymbol{f}} \boldsymbol{g} =
\boldsymbol{f} \ast \boldsymbol{g}$. -/
noncomputable def convCurryLM : (G → ℂ) →ₗ[ℂ] ((G → ℂ) →ₗ[ℂ] (G → ℂ)) where
  toFun f := Matrix.mulVecLin (circMatrix f)
  map_add' f g := by ext h i; simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by ext h i; simp [Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum]

@[simp, grind =]
theorem convCurryLM_apply (f g : G → ℂ) :
    convCurryLM f g = circularConv f g := by
  change Matrix.mulVecLin (circMatrix f) g = circularConv f g
  rw [Matrix.mulVecLin_apply, circularConv_eq_circMatrix_mulVec]

end CirculantConvolution

/-! ### Sections 3.1 & 3.2: Moments in the Fourier Domain and Index Annihilation -/

section FourierMomentsChar

variable {G : Type*} [AddCommGroup G] [Fintype G]

private lemma card_complex_ne_zero : (Fintype.card G : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

private lemma dotProduct_stdBasis_zero_right (g : G → ℂ) : g ⬝ᵥ stdBasis 0 = g 0 := by
  classical
  rw [dotProduct, stdBasis_eq_piSingle]
  simp [Pi.single_apply]

private lemma dotProduct_stdBasis_zero_left (g : G → ℂ) : stdBasis 0 ⬝ᵥ g = g 0 := by
  classical
  rw [dotProduct, stdBasis_eq_piSingle]
  simp [Pi.single_apply]

/-- The $m$-th general moment of $\boldsymbol{f}$ about $a \in \mathbb{C}$ expressed in the
character-Fourier domain via iterated autoconvolutions:
$\mu_m^{(a)}(\boldsymbol{f}) =
\langle\!\langle \ast^{m-p} \hat{\boldsymbol{f}}^{(a)},
\ast^p \hat{\boldsymbol{f}}^{(a)}_\ominus \rangle\!\rangle$
for any $0 \le p \le m$. -/
theorem generalMoment_eq_dotProduct_iterConv (m p : ℕ) (hp : p ≤ m) (a : ℂ) (f : G → ℂ) :
    generalMoment m a f =
      iterConv (m - p) (diminishedTransform a (charForwardDFT f)) ⬝ᵥ
        iterConv p (negOrder (diminishedTransform a (charForwardDFT f))) := by
  have hsplit : generalMoment m a f =
      (Fintype.card G : ℂ)⁻¹ * (((f - a • allOnes) ^ (m - p)) ⬝ᵥ ((f - a • allOnes) ^ p)) := by
    rw [generalMoment_def]
    congr 1; rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.smul_apply, allOnes_apply, smul_eq_mul, mul_one,
      ← pow_add, Nat.sub_add_cancel hp]
  rw [hsplit, dotProduct_eq_card_mul_charForwardDFT,
    inv_mul_cancel_left₀ (card_complex_ne_zero (G := G)),
    charForwardDFT_pow, charForwardDFT_pow, charForwardDFT_sub_const, negOrder_iterConv]

/-- Fourier-pair form of `generalMoment_eq_dotProduct_iterConv` for `IsCharFourierPair`. -/
theorem generalMoment_eq_dotProduct_iterConv_of_charPair (m p : ℕ) (hp : p ≤ m) (a : ℂ)
    {f : G → ℂ} {fHat : AddChar G ℂ → ℂ} (hpair : IsCharFourierPair f fHat) :
    generalMoment m a f =
      iterConv (m - p) (diminishedTransform a fHat) ⬝ᵥ
        iterConv p (negOrder (diminishedTransform a fHat)) := by
  rw [(isCharFourierPair_iff f fHat).mp hpair]
  exact generalMoment_eq_dotProduct_iterConv m p hp a f

/-- Base case $m = 0, p = 0$: the autoconvolution dot product equals $1 = \mu_0^{(a)}$. -/
theorem generalMoment_zero_from_iterConv (a : ℂ) (f : G → ℂ) :
    iterConv 0 (diminishedTransform a (charForwardDFT f)) ⬝ᵥ
        iterConv 0 (negOrder (diminishedTransform a (charForwardDFT f))) = 1 := by
  rw [iterConv_zero, iterConv_zero, dotProduct_stdBasis_zero_right, stdBasis_self]

/-- Base case $m = 1, p = 0$: the autoconvolution dot product equals $\mu - a$. -/
theorem generalMoment_one_from_iterConv_zero (a : ℂ) (f : G → ℂ) :
    iterConv 1 (diminishedTransform a (charForwardDFT f)) ⬝ᵥ
        iterConv 0 (negOrder (diminishedTransform a (charForwardDFT f))) = mean f - a := by
  rw [iterConv_one, iterConv_zero, dotProduct_stdBasis_zero_right, diminishedTransform_zero_apply,
    charForwardDFT_zero_eq_mean]

/-- Base case $m = 1, p = 1$: the symmetric autoconvolution dot product equals $\mu - a$. -/
theorem generalMoment_one_from_iterConv_one (a : ℂ) (f : G → ℂ) :
    iterConv 0 (diminishedTransform a (charForwardDFT f)) ⬝ᵥ
        iterConv 1 (negOrder (diminishedTransform a (charForwardDFT f))) = mean f - a := by
  rw [iterConv_zero, iterConv_one, dotProduct_stdBasis_zero_left, negOrder_apply, neg_zero,
    diminishedTransform_zero_apply, charForwardDFT_zero_eq_mean]

/-- Variance from the mean-diminished character Fourier norm:
$\sigma^2(\boldsymbol{f}) = \|\hat{\boldsymbol{f}}^{(\mu)}\|^2$. -/
theorem variance_eq_groupNorm_sq_diminished (f : G → ℂ) :
    variance f = groupNorm (diminishedTransform (mean f) (charForwardDFT f)) ^ 2 := by
  have hgn : groupNorm (f - mean f • allOnes) ^ 2 = ∑ i : G, ‖f i - mean f‖ ^ 2 := by
    rw [groupNorm_sq]; refine Finset.sum_congr rfl fun i _ ↦ by simp
  rw [variance_def, ← hgn, groupNorm_sq_eq_card_mul_charForwardDFT, charForwardDFT_sub_const]
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_mul_cancel_left₀ hcard]

section VarianceSumChar

/-- Variance expressed as the sum of squared non-DC Fourier magnitudes:
$\sigma^2(\boldsymbol{f}) = \sum_{\chi \neq 0} |\hat{f}_\chi|^2$. -/
theorem variance_eq_sum_erase_zero [DecidableEq (AddChar G ℂ)] (f : G → ℂ) :
    variance f = ∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ), ‖charForwardDFT f χ‖ ^ 2 := by
  rw [variance_eq_groupNorm_sq_diminished, groupNorm_sq,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : AddChar G ℂ)),
    diminishedTransform_mean_charForwardDFT_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
    zero_add]
  refine Finset.sum_congr rfl fun χ hχ ↦ ?_
  rw [diminishedTransform_ne_zero_apply _ _ (Finset.ne_of_mem_erase hχ)]

/-- Fourier-pair form of `variance_eq_sum_erase_zero` for `IsCharFourierPair`. -/
theorem variance_eq_sum_erase_zero_of_charPair [DecidableEq (AddChar G ℂ)]
    {f : G → ℂ} {fHat : AddChar G ℂ → ℂ} (hpair : IsCharFourierPair f fHat) :
    variance f = ∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ), ‖fHat χ‖ ^ 2 := by
  rw [(isCharFourierPair_iff f fHat).mp hpair]
  exact variance_eq_sum_erase_zero f

end VarianceSumChar

end FourierMomentsChar

section FourierMomentsMultiFactor

variable {n : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)]

/-- The $m$-th general moment expressed via iterated autoconvolution of `forwardDFT`. -/
theorem generalMoment_eq_dotProduct_iterConv_forwardDFT (m p : ℕ) (hp : p ≤ m) (a : ℂ)
    (f : MultiFactorGroup N → ℂ) :
    generalMoment m a f =
      iterConv (m - p) (diminishedTransform a (forwardDFT f)) ⬝ᵥ
        iterConv p (negOrder (diminishedTransform a (forwardDFT f))) := by
  rw [generalMoment_eq_dotProduct_iterConv m p hp a f]
  have hconv : ∀ k : ℕ, ∀ h : AddChar (MultiFactorGroup N) ℂ → ℂ, ∀ g : MultiFactorGroup N → ℂ,
      (∀ j, g j = h (multiFactorDualEquiv j)) →
      ∀ j, iterConv k g j = iterConv k h (multiFactorDualEquiv j) := by
    intro k
    induction k with
    | zero =>
      intro h g _ j
      rw [iterConv_zero, iterConv_zero]
      by_cases hj : j = 0
      · subst hj; simp
      · have hχ : multiFactorDualEquiv j ≠ 0 :=
          fun hz ↦ hj (multiFactorDualEquiv.injective (hz.trans (map_zero _).symm))
        rw [stdBasis_of_ne hj, stdBasis_of_ne hχ]
    | succ k ih =>
      intro h g hgh j
      rw [iterConv_succ, iterConv_succ, circularConv_apply, circularConv_apply]
      refine Fintype.sum_equiv multiFactorDualEquiv.toEquiv _ _ fun l ↦ ?_
      have heq : multiFactorDualEquiv (j - l) =
          multiFactorDualEquiv j - multiFactorDualEquiv.toEquiv l := map_sub _ _ _
      rw [ih h g hgh (j - l), hgh l, heq]; rfl
  have h1 : ∀ j, diminishedTransform a (forwardDFT f) j =
      diminishedTransform a (charForwardDFT f) (multiFactorDualEquiv j) := by
    intro j
    by_cases hj : j = 0
    · subst hj
      rw [map_zero, diminishedTransform_zero_apply, diminishedTransform_zero_apply,
        forwardDFT_zero_eq_mean, charForwardDFT_zero_eq_mean]
    · have hχ : multiFactorDualEquiv j ≠ 0 :=
        fun hz ↦ hj (multiFactorDualEquiv.injective (hz.trans (map_zero _).symm))
      rw [diminishedTransform_ne_zero_apply _ _ hj, diminishedTransform_ne_zero_apply _ _ hχ,
        forwardDFT_eq_charForwardDFT]
  have h2 : ∀ j, negOrder (diminishedTransform a (forwardDFT f)) j =
      negOrder (diminishedTransform a (charForwardDFT f)) (multiFactorDualEquiv j) := by
    intro j; rw [negOrder_apply, negOrder_apply, h1 (-j), map_neg]
  rw [dotProduct, dotProduct]
  symm
  refine Fintype.sum_equiv multiFactorDualEquiv.toEquiv _ _ fun j ↦ ?_
  rw [hconv (m - p) _ _ h1 j, hconv p _ _ h2 j]; rfl

/-- Fourier-pair form of `generalMoment_eq_dotProduct_iterConv_forwardDFT` for `IsFourierPair`. -/
theorem generalMoment_eq_dotProduct_iterConv_of_pair (m p : ℕ) (hp : p ≤ m) (a : ℂ)
    {f fHat : MultiFactorGroup N → ℂ} (hpair : IsFourierPair f fHat) :
    generalMoment m a f =
      iterConv (m - p) (diminishedTransform a fHat) ⬝ᵥ
        iterConv p (negOrder (diminishedTransform a fHat)) := by
  rw [(isFourierPair_iff f fHat).mp hpair]
  exact generalMoment_eq_dotProduct_iterConv_forwardDFT m p hp a f

/-- Base case $m = 0, p = 0$ for `forwardDFT`. -/
theorem generalMoment_zero_from_iterConv_forwardDFT (a : ℂ) (f : MultiFactorGroup N → ℂ) :
    iterConv 0 (diminishedTransform a (forwardDFT f)) ⬝ᵥ
        iterConv 0 (negOrder (diminishedTransform a (forwardDFT f))) = 1 := by
  rw [iterConv_zero, iterConv_zero, dotProduct_stdBasis_zero_right, stdBasis_self]

/-- Base case $m = 1, p = 0$ for `forwardDFT`. -/
theorem generalMoment_one_from_iterConv_zero_forwardDFT (a : ℂ) (f : MultiFactorGroup N → ℂ) :
    iterConv 1 (diminishedTransform a (forwardDFT f)) ⬝ᵥ
        iterConv 0 (negOrder (diminishedTransform a (forwardDFT f))) = mean f - a := by
  rw [iterConv_one, iterConv_zero, dotProduct_stdBasis_zero_right, diminishedTransform_zero_apply,
    forwardDFT_zero_eq_mean]

/-- Base case $m = 1, p = 1$ for `forwardDFT`. -/
theorem generalMoment_one_from_iterConv_one_forwardDFT (a : ℂ) (f : MultiFactorGroup N → ℂ) :
    iterConv 0 (diminishedTransform a (forwardDFT f)) ⬝ᵥ
        iterConv 1 (negOrder (diminishedTransform a (forwardDFT f))) = mean f - a := by
  rw [iterConv_zero, iterConv_one, dotProduct_stdBasis_zero_left, negOrder_apply, neg_zero,
    diminishedTransform_zero_apply, forwardDFT_zero_eq_mean]

/-- Variance from the mean-diminished multidimensional `forwardDFT` norm:
$\sigma^2(\boldsymbol{f}) = \|\hat{\boldsymbol{f}}^{(\mu)}\|^2$. -/
theorem variance_eq_groupNorm_sq_diminished_forwardDFT (f : MultiFactorGroup N → ℂ) :
    variance f = groupNorm (diminishedTransform (mean f) (forwardDFT f)) ^ 2 := by
  have hgn : groupNorm (f - mean f • allOnes) ^ 2 =
      ∑ i : MultiFactorGroup N, ‖f i - mean f‖ ^ 2 := by
    rw [groupNorm_sq]; refine Finset.sum_congr rfl fun i _ ↦ by simp
  rw [variance_def, ← hgn, groupNorm_sq_eq_card_mul_forwardDFT, forwardDFT_sub_const]
  have hcard : (Fintype.card (MultiFactorGroup N) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_mul_cancel_left₀ hcard]

/-- Variance as the sum of squared non-DC `forwardDFT` magnitudes:
$\sigma^2(\boldsymbol{f}) = \sum_{j \in G \setminus \{0\}} |\hat{f}_j|^2$. -/
theorem variance_eq_sum_erase_zero_forwardDFT (f : MultiFactorGroup N → ℂ) :
    variance f = ∑ j ∈ Finset.univ.erase (0 : MultiFactorGroup N), ‖forwardDFT f j‖ ^ 2 := by
  rw [variance_eq_groupNorm_sq_diminished_forwardDFT, groupNorm_sq,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : MultiFactorGroup N)),
    diminishedTransform_mean_forwardDFT_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [diminishedTransform_ne_zero_apply _ _ (Finset.ne_of_mem_erase hj)]

/-- Fourier-pair form of `variance_eq_sum_erase_zero_forwardDFT` for `IsFourierPair`. -/
theorem variance_eq_sum_erase_zero_of_pair {f fHat : MultiFactorGroup N → ℂ}
    (hpair : IsFourierPair f fHat) :
    variance f = ∑ j ∈ Finset.univ.erase (0 : MultiFactorGroup N), ‖fHat j‖ ^ 2 := by
  rw [(isFourierPair_iff f fHat).mp hpair]
  exact variance_eq_sum_erase_zero_forwardDFT f

end FourierMomentsMultiFactor

section IndexAnnihilation

/-- Entrywise expansion of the $m$-th power of a generalized circulant matrix:
$(\boldsymbol{C}_{\boldsymbol{g}}^m)_{k, l} =
\sum_{j_1 + \cdots + j_m = k - l} g_{j_1} \cdots g_{j_m}$. -/
theorem circMatrix_pow_apply {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (g : H → ℂ) (m : ℕ) (k l : H) :
    (circMatrix g ^ m) k l =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m → H ↦ ∑ q, j q = k - l), ∏ q, g (j q) := by
  induction m generalizing k with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hkl : k = l
    · subst hkl
      simp
    · have hne : (0 : H) ≠ k - l := fun h ↦ hkl (sub_eq_zero.mp h.symm)
      simp [hkl, hne]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [circMatrix_apply, ih]
    let e : (Fin (m + 1) → H) ≃ H × (Fin m → H) :=
      (Fin.consEquiv (fun _ : Fin (m + 1) ↦ H)).symm
    have hsplit :
        (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) → H ↦ ∑ q, j q = k - l), ∏ q, g (j q)) =
          ∑ r : H, ∑ j' ∈ Finset.univ.filter (fun j' : Fin m → H ↦ ∑ q, j' q = r - l),
            g (k - r) * ∏ q, g (j' q) := by
      calc (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) → H ↦ ∑ q, j q = k - l),
              ∏ q, g (j q))
          = ∑ j : Fin (m + 1) → H, if ∑ q, j q = k - l then ∏ q, g (j q) else 0 := by
              rw [Finset.sum_filter]
        _ = ∑ p : H × (Fin m → H),
              if p.1 + ∑ q, p.2 q = k - l then g p.1 * ∏ q, g (p.2 q) else 0 := by
              refine Fintype.sum_equiv e
                (fun j ↦ if ∑ q, j q = k - l then ∏ q, g (j q) else 0)
                (fun p ↦ if p.1 + ∑ q, p.2 q = k - l then g p.1 * ∏ q, g (p.2 q) else 0)
                fun j ↦ ?_
              simp only [e, Fin.consEquiv_symm_apply, Fin.sum_univ_succ, Fin.prod_univ_succ]
              rfl
        _ = ∑ a : H, ∑ j' : Fin m → H,
              if a + ∑ q, j' q = k - l then g a * ∏ q, g (j' q) else 0 := Fintype.sum_prod_type _
        _ = ∑ r : H, ∑ j' : Fin m → H,
              if (k - r) + ∑ q, j' q = k - l then g (k - r) * ∏ q, g (j' q) else 0 := by
              refine (Fintype.sum_equiv (Equiv.subLeft k)
                (fun r ↦ ∑ j' : Fin m → H,
                  if (k - r) + ∑ q, j' q = k - l then g (k - r) * ∏ q, g (j' q) else 0)
                (fun a ↦ ∑ j' : Fin m → H,
                  if a + ∑ q, j' q = k - l then g a * ∏ q, g (j' q) else 0)
                fun r ↦ rfl).symm
        _ = ∑ r : H, ∑ j' ∈ Finset.univ.filter (fun j' : Fin m → H ↦ ∑ q, j' q = r - l),
              g (k - r) * ∏ q, g (j' q) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun j' _ ↦ ?_
              have heq : ((k - r) + ∑ q, j' q = k - l) ↔ (∑ q, j' q = r - l) :=
                ⟨fun h ↦ by calc ∑ q, j' q = (k - r) + ∑ q, j' q - (k - r) := by abel
                  _ = (k - l) - (k - r) := by rw [h]
                  _ = r - l := by abel,
                 fun h ↦ by calc (k - r) + ∑ q, j' q = (k - r) + (r - l) := by rw [h]
                  _ = k - l := by abel⟩
              simp [heq]
    rw [hsplit]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]

private lemma dotProduct_iterConv_eq_circMatrix_pow_zero {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] (g : H → ℂ) (m p : ℕ) (hp : p ≤ m) :
    iterConv (m - p) g ⬝ᵥ iterConv p (negOrder g) = (circMatrix g ^ m) 0 0 := by
  have hcol : ∀ l : H, iterConv (m - p) g l = (circMatrix g ^ (m - p)) l 0 := fun l ↦ by
    rw [← circMatrix_iterConv, circMatrix_apply, sub_zero]
  have hrow : ∀ l : H, iterConv p (negOrder g) l = (circMatrix g ^ p) 0 l := fun l ↦ by
    rw [← negOrder_iterConv, ← circMatrix_iterConv, circMatrix_apply, zero_sub, negOrder_apply]
  calc iterConv (m - p) g ⬝ᵥ iterConv p (negOrder g)
      = ∑ l : H, (circMatrix g ^ p) 0 l * (circMatrix g ^ (m - p)) l 0 := by
          rw [dotProduct]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [hcol l, hrow l, mul_comm]
    _ = ((circMatrix g ^ p) * (circMatrix g ^ (m - p))) 0 0 := (Matrix.mul_apply).symm
    _ = (circMatrix g ^ (p + (m - p))) 0 0 := by rw [← pow_add]
    _ = (circMatrix g ^ m) 0 0 := by rw [Nat.add_sub_of_le hp]

section CharAnnihilation

/-- Diagonal circulant-power representation of the $m$-th general moment:
$\mu_m^{(a)}(\boldsymbol{f}) = (\boldsymbol{C}_{\hat{\boldsymbol{f}}^{(a)}}^m)_{\chi, \chi}$
for any $\chi \in \widehat{G}$. -/
theorem generalMoment_eq_circMatrix_pow_diag {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq (AddChar G ℂ)] (m : ℕ) (a : ℂ) (f : G → ℂ) (χ : AddChar G ℂ) :
    generalMoment m a f =
      (circMatrix (diminishedTransform a (charForwardDFT f)) ^ m) χ χ := by
  let g := diminishedTransform a (charForwardDFT f)
  rw [generalMoment_eq_dotProduct_iterConv m 0 (Nat.zero_le m) a f, iterConv_zero,
    dotProduct_stdBasis_zero_right, Nat.sub_zero]
  change iterConv m g 0 = (circMatrix g ^ m) χ χ
  rw [← circMatrix_iterConv, circMatrix_apply, sub_self]

/-- Fourier-pair form of `generalMoment_eq_circMatrix_pow_diag` for `IsCharFourierPair`. -/
theorem generalMoment_eq_circMatrix_pow_diag_of_charPair {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq (AddChar G ℂ)] (m : ℕ) (a : ℂ) {f : G → ℂ} {fHat : AddChar G ℂ → ℂ}
    (hpair : IsCharFourierPair f fHat) (χ : AddChar G ℂ) :
    generalMoment m a f = (circMatrix (diminishedTransform a fHat) ^ m) χ χ := by
  rw [(isCharFourierPair_iff f fHat).mp hpair]
  exact generalMoment_eq_circMatrix_pow_diag m a f χ

/-- The $m$-Coefficient / Index Annihilation Theorem for general finite abelian groups:
for $m \ge 1$,
$\mu_m^{(a)}(\boldsymbol{f}) = \sum_{\chi_1 + \cdots + \chi_m = 0}
\hat{f}^{(a)}_{\chi_1} \cdots \hat{f}^{(a)}_{\chi_m}$. -/
theorem generalMoment_eq_sum_annihilating {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq (AddChar G ℂ)] {m : ℕ} (hm : 1 ≤ m) (a : ℂ) (f : G → ℂ) :
    generalMoment m a f =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m → AddChar G ℂ ↦ ∑ q, j q = 0),
        ∏ q, diminishedTransform a (charForwardDFT f) (j q) := by
  rw [generalMoment_eq_dotProduct_iterConv m 1 hm a f,
    dotProduct_iterConv_eq_circMatrix_pow_zero _ m 1 hm, circMatrix_pow_apply, sub_zero]

/-- Fourier-pair form of `generalMoment_eq_sum_annihilating` for `IsCharFourierPair`. -/
theorem generalMoment_eq_sum_annihilating_of_charPair {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq (AddChar G ℂ)] {m : ℕ} (hm : 1 ≤ m) (a : ℂ) {f : G → ℂ}
    {fHat : AddChar G ℂ → ℂ} (hpair : IsCharFourierPair f fHat) :
    generalMoment m a f =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m → AddChar G ℂ ↦ ∑ q, j q = 0),
        ∏ q, diminishedTransform a fHat (j q) := by
  rw [(isCharFourierPair_iff f fHat).mp hpair]
  exact generalMoment_eq_sum_annihilating hm a f

end CharAnnihilation

section MultiFactorAnnihilation

variable {n : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)]

/-- Multi-factor `forwardDFT` form of `generalMoment_eq_circMatrix_pow_diag`. -/
theorem generalMoment_eq_circMatrix_pow_diag_forwardDFT (m : ℕ) (a : ℂ)
    (f : MultiFactorGroup N → ℂ) (k : MultiFactorGroup N) :
    generalMoment m a f =
      (circMatrix (diminishedTransform a (forwardDFT f)) ^ m) k k := by
  let g := diminishedTransform a (forwardDFT f)
  rw [generalMoment_eq_dotProduct_iterConv_forwardDFT m 0 (Nat.zero_le m) a f, iterConv_zero,
    dotProduct_stdBasis_zero_right, Nat.sub_zero]
  change iterConv m g 0 = (circMatrix g ^ m) k k
  rw [← circMatrix_iterConv, circMatrix_apply, sub_self]

/-- Multi-factor `IsFourierPair` form of `generalMoment_eq_circMatrix_pow_diag`. -/
theorem generalMoment_eq_circMatrix_pow_diag_of_pair (m : ℕ) (a : ℂ)
    {f fHat : MultiFactorGroup N → ℂ} (hpair : IsFourierPair f fHat)
    (k : MultiFactorGroup N) :
    generalMoment m a f = (circMatrix (diminishedTransform a fHat) ^ m) k k := by
  rw [(isFourierPair_iff f fHat).mp hpair]
  exact generalMoment_eq_circMatrix_pow_diag_forwardDFT m a f k

/-- The $m$-Coefficient / Index Annihilation Theorem for multi-factor groups using
`forwardDFT`. -/
theorem generalMoment_eq_sum_annihilating_forwardDFT {m : ℕ} (hm : 1 ≤ m) (a : ℂ)
    (f : MultiFactorGroup N → ℂ) :
    generalMoment m a f =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m → MultiFactorGroup N ↦ ∑ q, j q = 0),
        ∏ q, diminishedTransform a (forwardDFT f) (j q) := by
  rw [generalMoment_eq_dotProduct_iterConv_forwardDFT m 1 hm a f,
    dotProduct_iterConv_eq_circMatrix_pow_zero _ m 1 hm, circMatrix_pow_apply, sub_zero]

/-- Multi-factor `IsFourierPair` form of `generalMoment_eq_sum_annihilating_forwardDFT`. -/
theorem generalMoment_eq_sum_annihilating_of_pair {m : ℕ} (hm : 1 ≤ m) (a : ℂ)
    {f fHat : MultiFactorGroup N → ℂ} (hpair : IsFourierPair f fHat) :
    generalMoment m a f =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m → MultiFactorGroup N ↦ ∑ q, j q = 0),
        ∏ q, diminishedTransform a fHat (j q) := by
  rw [(isFourierPair_iff f fHat).mp hpair]
  exact generalMoment_eq_sum_annihilating_forwardDFT hm a f

omit [∀ ℓ, NeZero (N ℓ)] in
/-- Componentwise characterization of multi-factor index annihilation: an $m$-tuple of
$n$-tuples sums to $0$ in $G = \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$ iff it sums to $0$
modulo $N_\ell$ in every coordinate $\ell$. -/
theorem multiFactorGroup_sum_eq_zero_iff {m : ℕ} (j : Fin m → MultiFactorGroup N) :
    (∑ q : Fin m, j q = 0) ↔ ∀ ℓ : Fin n, ∑ q : Fin m, j q ℓ = 0 := by
  simp [funext_iff, Finset.sum_apply]

end MultiFactorAnnihilation

end IndexAnnihilation

section AnnihilationImplications

private lemma sum_filter_finTwo_eq_sum_neg {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] (g : H → ℂ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin 2 → H ↦ ∑ q, j q = 0), ∏ q, g (j q)) =
      ∑ x : H, g x * g (-x) := by
  rw [Finset.sum_filter]
  let e : (Fin 2 → H) ≃ H × H :=
    { toFun := fun j ↦ (j 0, j 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun j ↦ by ext q; fin_cases q <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hpair : (∑ j : Fin 2 → H, if ∑ q, j q = 0 then ∏ q, g (j q) else 0) =
      ∑ x₁ : H, ∑ x₂ : H, if x₁ + x₂ = 0 then g x₁ * g x₂ else 0 := by
    refine (Fintype.sum_equiv e
      (fun j ↦ if ∑ q, j q = 0 then ∏ q, g (j q) else 0)
      (fun p ↦ if p.1 + p.2 = 0 then g p.1 * g p.2 else 0)
      fun j ↦ ?_).trans
      (Fintype.sum_prod_type fun p : H × H ↦ if p.1 + p.2 = 0 then g p.1 * g p.2 else 0)
    simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_two, Fin.prod_univ_two]
  rw [hpair]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.sum_eq_single (-x₁)]
  · simp
  · intro x₂ _ hx₂
    have hne : x₁ + x₂ ≠ 0 := fun h ↦ hx₂ (eq_neg_of_add_eq_zero_right h)
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma sum_filter_annihilating_of_zero {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] {g g0 : H → ℂ} (h0 : g 0 = 0) (hrest : ∀ x, x ≠ 0 → g x = g0 x) (m : ℕ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin m → H ↦ ∑ q, j q = 0), ∏ q, g (j q)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m → H ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
        ∏ q, g0 (j q) := by
  have hsub : Finset.univ.filter (fun j : Fin m → H ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0) ⊆
      Finset.univ.filter (fun j : Fin m → H ↦ ∑ q, j q = 0) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.prod_congr rfl fun q _ ↦ hrest (j q) (hj.1 q)
  · intro j hj hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hj hnot
    have hex : ∃ q, j q = 0 := by
      by_contra hall; push Not at hall; exact hnot hall hj
    rcases hex with ⟨q, hq⟩
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [hq, h0])

private lemma star_mean_of_star_eq {G : Type*} [Fintype G] {f : G → ℂ} (hf : star f = f) :
    star (mean f) = mean f := by
  rw [mean_def, star_mul', star_inv₀, star_natCast, star_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ congr_fun hf i

section CharImplications

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- First-moment re-derivation from the Index Annihilation Theorem:
$\mu_1^{(a)}(\boldsymbol{f}) = \hat{f}_0^{(a)} = \mu(\boldsymbol{f}) - a$. -/
theorem generalMoment_one_from_annihilating (a : ℂ) (f : G → ℂ) :
    generalMoment 1 a f = diminishedTransform a (charForwardDFT f) 0 := by
  classical
  rw [generalMoment_eq_sum_annihilating (le_refl 1) a f]
  have hfilt : Finset.univ.filter (fun j : Fin 1 → AddChar G ℂ ↦ ∑ q, j q = 0) =
      {fun _ ↦ 0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_one,
      Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun q ↦ by fin_cases q; exact h, fun h ↦ by rw [h]⟩
  rw [hfilt, Finset.sum_singleton, Fin.prod_univ_one]

/-- Second-moment re-derivation from the Index Annihilation Theorem:
$\mu_2^{(a)}(\boldsymbol{f}) = \sum_{\chi \in \widehat{G}}
\hat{f}_\chi^{(a)} \hat{f}_{-\chi}^{(a)}$. -/
theorem generalMoment_two_eq_sum_neg (a : ℂ) (f : G → ℂ) :
    generalMoment 2 a f =
      ∑ χ : AddChar G ℂ,
        diminishedTransform a (charForwardDFT f) χ *
          diminishedTransform a (charForwardDFT f) (-χ) := by
  classical
  rw [generalMoment_eq_sum_annihilating (by decide : 1 ≤ 2) a f]
  exact sum_filter_finTwo_eq_sum_neg (diminishedTransform a (charForwardDFT f))

/-- When $\boldsymbol{f}$ and the center $a$ are both real-valued (`star f = f` and `star a = a`),
conjugate symmetry reduces $\mu_2^{(a)}(\boldsymbol{f})$ to
$\sum_{\chi \in \widehat{G}} |\hat{f}_\chi^{(a)}|^2$. -/
theorem generalMoment_two_eq_sum_norm_sq_of_star_eq {a : ℂ} {f : G → ℂ} (hf : star f = f)
    (ha : star a = a) :
    generalMoment 2 a f =
      ∑ χ : AddChar G ℂ, (‖diminishedTransform a (charForwardDFT f) χ‖ : ℂ) ^ 2 := by
  rw [generalMoment_two_eq_sum_neg]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  have hneg : diminishedTransform a (charForwardDFT f) (-χ) =
      star (diminishedTransform a (charForwardDFT f) χ) := by
    by_cases hχ : χ = 0
    · subst hχ
      rw [neg_zero, diminishedTransform_zero_apply, charForwardDFT_zero_eq_mean, star_sub,
        star_mean_of_star_eq hf, ha]
    · have hnχ : -χ ≠ 0 := neg_ne_zero.mpr hχ
      rw [diminishedTransform_ne_zero_apply _ _ hnχ, diminishedTransform_ne_zero_apply _ _ hχ]
      have hns := congr_fun (negOrder_charForwardDFT_of_star_eq hf) χ
      simpa [negOrder_apply, Pi.star_apply] using hns
  rw [hneg, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Counterexample showing `star a = a` is necessary in
`generalMoment_two_eq_sum_norm_sq_of_star_eq`: for $G = \mathbb{Z}_1$, $\boldsymbol{f} = 0$
(real-valued), and $a = \mathfrak{i}$, $\mu_2^{(\mathfrak{i})}(\boldsymbol{f}) = -1 \ne 1 =
\sum_\chi |\hat{f}_\chi^{(\mathfrak{i})}|^2$. -/
theorem generalMoment_two_complex_shift_ne_norm_sq :
    generalMoment 2 Complex.I (0 : ZMod 1 → ℂ) ≠
      ∑ χ : AddChar (ZMod 1) ℂ,
        (‖diminishedTransform Complex.I (charForwardDFT (0 : ZMod 1 → ℂ)) χ‖ : ℂ) ^ 2 := by
  classical
  have hL : generalMoment 2 Complex.I (0 : ZMod 1 → ℂ) = -1 := by
    simp [generalMoment_def, Complex.I_sq]
  have hsub : Subsingleton (AddChar (ZMod 1) ℂ) :=
    ⟨fun χ₁ χ₂ ↦ by
      ext x; rw [Subsingleton.elim x (0 : ZMod 1), χ₁.map_zero_eq_one, χ₂.map_zero_eq_one]⟩
  have h0 : (Finset.univ : Finset (AddChar (ZMod 1) ℂ)) = {0} := by
    ext χ; simp [Subsingleton.elim χ 0]
  have hdft0 : charForwardDFT (0 : ZMod 1 → ℂ) 0 = 0 := by
    rw [charForwardDFT_zero_eq_mean, mean_def]; simp
  have hR : (∑ χ : AddChar (ZMod 1) ℂ,
      (‖diminishedTransform Complex.I (charForwardDFT (0 : ZMod 1 → ℂ)) χ‖ : ℂ) ^ 2) = 1 := by
    rw [h0, Finset.sum_singleton, diminishedTransform_zero_apply, hdft0, zero_sub, norm_neg,
      Complex.norm_I, Complex.ofReal_one, one_pow]
  rw [hL, hR]; norm_num

/-- Raw-moment specialization ($a = 0$) of the Index Annihilation Theorem for general finite
abelian groups ($m \ge 1$). -/
theorem rawMoment_eq_sum_annihilating [DecidableEq (AddChar G ℂ)] {m : ℕ} (hm : 1 ≤ m)
    (f : G → ℂ) :
    rawMoment m f =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m → AddChar G ℂ ↦ ∑ q, j q = 0),
        ∏ q, charForwardDFT f (j q) := by
  rw [rawMoment_eq_generalMoment_zero, generalMoment_eq_sum_annihilating hm 0 f]
  simp_rw [diminishedTransform_zero_param]

/-- Central-moment specialization ($a = \mu$) of the Index Annihilation Theorem for general finite
abelian groups ($m \ge 1$): only non-DC coefficients contribute. -/
theorem centralMoment_eq_sum_annihilating [DecidableEq (AddChar G ℂ)] {m : ℕ} (hm : 1 ≤ m)
    (f : G → ℂ) :
    centralMoment m f =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin m → AddChar G ℂ ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
        ∏ q, charForwardDFT f (j q) := by
  rw [centralMoment_eq_generalMoment_mean, generalMoment_eq_sum_annihilating hm (mean f) f]
  exact sum_filter_annihilating_of_zero (diminishedTransform_mean_charForwardDFT_zero f)
    (fun χ hχ ↦ diminishedTransform_ne_zero_apply _ _ hχ) m

/-- Fourier-pair form of `centralMoment_eq_sum_annihilating` for `IsCharFourierPair`. -/
theorem centralMoment_eq_sum_annihilating_of_charPair [DecidableEq (AddChar G ℂ)] {m : ℕ}
    (hm : 1 ≤ m) {f : G → ℂ} {fHat : AddChar G ℂ → ℂ} (hpair : IsCharFourierPair f fHat) :
    centralMoment m f =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin m → AddChar G ℂ ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
        ∏ q, fHat (j q) := by
  rw [(isCharFourierPair_iff f fHat).mp hpair]
  exact centralMoment_eq_sum_annihilating hm f

end CharImplications

section MultiFactorImplications

variable {n : ℕ} {N : Fin n → ℕ} [∀ ℓ, NeZero (N ℓ)]

/-- Multi-factor `forwardDFT` second-moment re-derivation from the Index Annihilation Theorem:
$\mu_2^{(a)}(\boldsymbol{f}) = \sum_{j \in G} \hat{f}_j^{(a)} \hat{f}_{-j}^{(a)}$. -/
theorem generalMoment_two_eq_sum_neg_forwardDFT (a : ℂ) (f : MultiFactorGroup N → ℂ) :
    generalMoment 2 a f =
      ∑ j : MultiFactorGroup N,
        diminishedTransform a (forwardDFT f) j *
          diminishedTransform a (forwardDFT f) (-j) := by
  rw [generalMoment_eq_sum_annihilating_forwardDFT (by decide : 1 ≤ 2) a f]
  exact sum_filter_finTwo_eq_sum_neg (diminishedTransform a (forwardDFT f))

/-- Multi-factor `forwardDFT` version of `generalMoment_two_eq_sum_norm_sq_of_star_eq`. -/
theorem generalMoment_two_eq_sum_norm_sq_forwardDFT_of_star_eq {a : ℂ}
    {f : MultiFactorGroup N → ℂ} (hf : star f = f) (ha : star a = a) :
    generalMoment 2 a f =
      ∑ j : MultiFactorGroup N, (‖diminishedTransform a (forwardDFT f) j‖ : ℂ) ^ 2 := by
  rw [generalMoment_two_eq_sum_neg_forwardDFT]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hneg : diminishedTransform a (forwardDFT f) (-j) =
      star (diminishedTransform a (forwardDFT f) j) := by
    by_cases hj : j = 0
    · subst hj
      rw [neg_zero, diminishedTransform_zero_apply, forwardDFT_zero_eq_mean, star_sub,
        star_mean_of_star_eq hf, ha]
    · have hnj : -j ≠ 0 := neg_ne_zero.mpr hj
      rw [diminishedTransform_ne_zero_apply _ _ hnj, diminishedTransform_ne_zero_apply _ _ hj]
      have hns := congr_fun (negOrder_forwardDFT_of_star_eq hf) j
      simpa [negOrder_apply, Pi.star_apply] using hns
  rw [hneg, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Multi-factor `forwardDFT` raw-moment specialization ($a = 0$, $m \ge 1$). -/
theorem rawMoment_eq_sum_annihilating_forwardDFT {m : ℕ} (hm : 1 ≤ m)
    (f : MultiFactorGroup N → ℂ) :
    rawMoment m f =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m → MultiFactorGroup N ↦ ∑ q, j q = 0),
        ∏ q, forwardDFT f (j q) := by
  rw [rawMoment_eq_generalMoment_zero, generalMoment_eq_sum_annihilating_forwardDFT hm 0 f]
  simp_rw [diminishedTransform_zero_param]

/-- Multi-factor `forwardDFT` central-moment specialization ($a = \mu$, $m \ge 1$). -/
theorem centralMoment_eq_sum_annihilating_forwardDFT {m : ℕ} (hm : 1 ≤ m)
    (f : MultiFactorGroup N → ℂ) :
    centralMoment m f =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin m → MultiFactorGroup N ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
        ∏ q, forwardDFT f (j q) := by
  rw [centralMoment_eq_generalMoment_mean,
    generalMoment_eq_sum_annihilating_forwardDFT hm (mean f) f]
  exact sum_filter_annihilating_of_zero (diminishedTransform_mean_forwardDFT_zero f)
    (fun j hj ↦ diminishedTransform_ne_zero_apply _ _ hj) m

/-- Multi-factor `IsFourierPair` central-moment specialization ($a = \mu$, $m \ge 1$). -/
theorem centralMoment_eq_sum_annihilating_of_pair {m : ℕ} (hm : 1 ≤ m)
    {f fHat : MultiFactorGroup N → ℂ} (hpair : IsFourierPair f fHat) :
    centralMoment m f =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin m → MultiFactorGroup N ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0),
        ∏ q, fHat (j q) := by
  rw [(isFourierPair_iff f fHat).mp hpair]
  exact centralMoment_eq_sum_annihilating_forwardDFT hm f

end MultiFactorImplications

end AnnihilationImplications

section Z3Z2Example

/-- The two-factor group $\mathbb{Z}_3 \times \mathbb{Z}_2$ of cardinality $6$. -/
abbrev z3z2Group : Type := MultiFactorGroup ![3, 2]

local instance instNeZeroZ3Z2 (ℓ : Fin 2) : NeZero (![3, 2] ℓ) := by
  fin_cases ℓ <;> exact ⟨by decide⟩

local instance instNeZeroProdZ3Z2 : NeZero (∏ ℓ : Fin 2, ![3, 2] ℓ) := ⟨by decide⟩

private lemma z3z2_prod_eq : (∏ ℓ : Fin 2, ![3, 2] ℓ) = 6 := by decide

private def z3z2FinEquiv : Fin (∏ ℓ : Fin 2, ![3, 2] ℓ) ≃ Fin 6 :=
  finCongr z3z2_prod_eq

private def z3z2Equiv : z3z2Group ≃ Fin 6 :=
  (mixedRadixEquiv ![3, 2]).trans z3z2FinEquiv

private def mkZ3Z2 (x : ZMod 3) (y : ZMod 2) : z3z2Group
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

private def z3z2OfFin (k : Fin 6) : z3z2Group :=
  z3z2Equiv.symm k

private lemma z3z2OfFin_eq_mkZ3Z2 (k : Fin 6) :
    z3z2OfFin k = mkZ3Z2 (((k : ℕ) / 2 : ℕ) : ZMod 3) (((k : ℕ) % 2 : ℕ) : ZMod 2) := by
  rw [z3z2OfFin, Equiv.symm_apply_eq]
  apply Fin.ext
  simp only [z3z2Equiv, z3z2FinEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  rw [mixedRadixEquiv_val, Fin.sum_univ_two]
  have hf0 : (Finset.univ.filter fun l : Fin 2 ↦ (0 : Fin 2) < l) = {1} := by decide
  have hf1 : (Finset.univ.filter fun l : Fin 2 ↦ (1 : Fin 2) < l) = ∅ := by decide
  rw [hf0, hf1, Finset.prod_singleton, Finset.prod_empty, mul_one]
  simp only [mkZ3Z2, Matrix.cons_val_one, Matrix.cons_val_zero,
    ZMod.val_natCast_of_lt (show (k : ℕ) / 2 < 3 by omega),
    ZMod.val_natCast_of_lt (show (k : ℕ) % 2 < 2 by omega)]
  omega

private lemma mixedRadix_symm_eq_z3z2OfFin (k : Fin 6) :
    (mixedRadixEquiv ![3, 2]).symm (z3z2FinEquiv.symm k) = z3z2OfFin k := rfl

/-- Index annihilation verification $4 \oplus 5 \oplus 5 = 0$ in
$\mathbb{Z}_3 \times \mathbb{Z}_2$ under the mixed-radix correspondence. -/
theorem z3z2_annihilation_example :
    (mixedRadixEquiv ![3, 2]).symm 4 + (mixedRadixEquiv ![3, 2]).symm 5 +
      (mixedRadixEquiv ![3, 2]).symm 5 = 0 := by
  have h4 : (4 : Fin (∏ ℓ : Fin 2, ![3, 2] ℓ)) = z3z2FinEquiv.symm 4 := Fin.ext (by decide)
  have h5 : (5 : Fin (∏ ℓ : Fin 2, ![3, 2] ℓ)) = z3z2FinEquiv.symm 5 := Fin.ext (by decide)
  rw [h4, h5, mixedRadix_symm_eq_z3z2OfFin 4, mixedRadix_symm_eq_z3z2OfFin 5,
    z3z2OfFin_eq_mkZ3Z2 4, z3z2OfFin_eq_mkZ3Z2 5]
  ext ℓ
  fin_cases ℓ <;> decide

private def z3z2SubIdx (a b : Fin 6) : Fin 6 :=
  ⟨((a : ℕ) / 2 + 3 - (b : ℕ) / 2) % 3 * 2 + (((a : ℕ) % 2 + 2 - (b : ℕ) % 2) % 2), by omega⟩

private lemma z3z2OfFin_sub (a b : Fin 6) :
    z3z2OfFin a - z3z2OfFin b = z3z2OfFin (z3z2SubIdx a b) := by
  rw [z3z2OfFin_eq_mkZ3Z2 a, z3z2OfFin_eq_mkZ3Z2 b, z3z2OfFin_eq_mkZ3Z2 (z3z2SubIdx a b)]
  ext ℓ
  fin_cases ℓ
  · change (((a : ℕ) / 2 : ℕ) : ZMod 3) - (((b : ℕ) / 2 : ℕ) : ZMod 3) =
      (((z3z2SubIdx a b : ℕ) / 2 : ℕ) : ZMod 3)
    have hdiv : (z3z2SubIdx a b : ℕ) / 2 = ((a : ℕ) / 2 + 3 - (b : ℕ) / 2) % 3 := by
      simp [z3z2SubIdx]; omega
    have hrhs : (((z3z2SubIdx a b : ℕ) / 2 : ℕ) : ZMod 3) =
        (((a : ℕ) / 2 : ℕ) : ZMod 3) - (((b : ℕ) / 2 : ℕ) : ZMod 3) := by
      have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
      rw [hdiv, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, h3, add_zero]
    exact hrhs.symm
  · change (((a : ℕ) % 2 : ℕ) : ZMod 2) - (((b : ℕ) % 2 : ℕ) : ZMod 2) =
      (((z3z2SubIdx a b : ℕ) % 2 : ℕ) : ZMod 2)
    have hmod : (z3z2SubIdx a b : ℕ) % 2 = ((a : ℕ) % 2 + 2 - (b : ℕ) % 2) % 2 := by
      simp [z3z2SubIdx]
    have hrhs : (((z3z2SubIdx a b : ℕ) % 2 : ℕ) : ZMod 2) =
        (((a : ℕ) % 2 : ℕ) : ZMod 2) - (((b : ℕ) % 2 : ℕ) : ZMod 2) := by
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [hmod, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, h2, add_zero]
    exact hrhs.symm

private lemma z3z2OfFin_neg (a : Fin 6) :
    -z3z2OfFin a = z3z2OfFin (z3z2SubIdx 0 a) := by
  have hz : z3z2OfFin 0 = 0 := by
    rw [z3z2OfFin_eq_mkZ3Z2 0]
    ext ℓ; fin_cases ℓ <;> decide
  rw [← zero_sub, ← hz, z3z2OfFin_sub]

/-- Exact 10-term expansion of the third raw moment $\mu'_3(\boldsymbol{f})$ on
$\mathbb{Z}_3 \times \mathbb{Z}_2$ in terms of the mixed-radix `forwardDFT` coefficients. -/
theorem z3z2_rawMoment_three (f : z3z2Group → ℂ) :
    let h : Fin (∏ ℓ : Fin 2, ![3, 2] ℓ) → ℂ :=
      fun k ↦ forwardDFT f ((mixedRadixEquiv ![3, 2]).symm k)
    rawMoment 3 f =
      h 0 ^ 3 + h 2 ^ 3 + h 4 ^ 3 +
        3 * (h 0 * h 1 ^ 2 + h 2 * h 3 ^ 2 + h 4 * h 5 ^ 2) +
        6 * (h 0 * h 2 * h 4 + h 1 * h 3 * h 4 + h 1 * h 2 * h 5 + h 0 * h 3 * h 5) := by
  intro h
  let h' : Fin 6 → ℂ := fun k ↦ forwardDFT f (z3z2OfFin k)
  have hcast : ∀ k : Fin 6, h (z3z2FinEquiv.symm k) = h' k := fun _ ↦ rfl
  have h0 : h 0 = h' 0 := by rw [← hcast 0]; exact congrArg h (Fin.ext (by decide))
  have h1 : h 1 = h' 1 := by rw [← hcast 1]; exact congrArg h (Fin.ext (by decide))
  have h2 : h 2 = h' 2 := by rw [← hcast 2]; exact congrArg h (Fin.ext (by decide))
  have h3 : h 3 = h' 3 := by rw [← hcast 3]; exact congrArg h (Fin.ext (by decide))
  have h4 : h 4 = h' 4 := by rw [← hcast 4]; exact congrArg h (Fin.ext (by decide))
  have h5 : h 5 = h' 5 := by rw [← hcast 5]; exact congrArg h (Fin.ext (by decide))
  rw [h0, h1, h2, h3, h4, h5]
  have hr : rawMoment 3 f =
      ∑ i : z3z2Group, (∑ j : z3z2Group, forwardDFT f (i - j) * forwardDFT f j) *
        forwardDFT f (-i) := by
    rw [rawMoment_eq_generalMoment_zero,
      generalMoment_eq_dotProduct_iterConv_forwardDFT 3 1 (by decide) 0 f,
      diminishedTransform_zero_param, iterConv_succ, iterConv_one, iterConv_one, dotProduct]
    simp only [circularConv_apply, negOrder_apply]
  rw [hr]
  have hsum :
      (∑ i : z3z2Group, (∑ j : z3z2Group, forwardDFT f (i - j) * forwardDFT f j) *
        forwardDFT f (-i)) =
      ∑ a : Fin 6, (∑ b : Fin 6, h' (z3z2SubIdx a b) * h' b) * h' (z3z2SubIdx 0 a) := by
    refine Fintype.sum_equiv z3z2Equiv
      (fun i : z3z2Group ↦ (∑ j : z3z2Group, forwardDFT f (i - j) * forwardDFT f j) *
        forwardDFT f (-i))
      (fun a : Fin 6 ↦ (∑ b : Fin 6, h' (z3z2SubIdx a b) * h' b) * h' (z3z2SubIdx 0 a))
      fun i ↦ ?_
    obtain ⟨a, rfl⟩ := z3z2Equiv.symm.surjective i
    simp only [Equiv.apply_symm_apply]
    congr 1
    · refine Fintype.sum_equiv z3z2Equiv
        (fun j : z3z2Group ↦ forwardDFT f (z3z2Equiv.symm a - j) * forwardDFT f j)
        (fun b : Fin 6 ↦ h' (z3z2SubIdx a b) * h' b)
        fun j ↦ ?_
      obtain ⟨b, rfl⟩ := z3z2Equiv.symm.surjective j
      simp only [Equiv.apply_symm_apply]
      change forwardDFT f (z3z2OfFin a - z3z2OfFin b) * forwardDFT f (z3z2OfFin b) =
        h' (z3z2SubIdx a b) * h' b
      rw [z3z2OfFin_sub]
    · change forwardDFT f (-z3z2OfFin a) = h' (z3z2SubIdx 0 a)
      rw [z3z2OfFin_neg]
  rw [hsum]
  simp only [Fin.sum_univ_six, z3z2SubIdx]
  norm_num
  ring

end Z3Z2Example

section ComputationalComplexity

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Recursive matrix-vector realization of $(k+1)$-fold autoconvolution:
$\ast^{k+1} \boldsymbol{g} = \boldsymbol{C}_{\boldsymbol{g}}^k \boldsymbol{g}$. -/
theorem iterConv_succ_eq_circMatrix_mulVec [DecidableEq G] (k : ℕ) (g : G → ℂ) :
    iterConv (k + 1) g = (circMatrix g ^ k) *ᵥ g := by
  rw [iterConv_succ, circularConv_eq_circMatrix_mulVec, circMatrix_iterConv]

/-- Recursive matrix-vector realization of $k$-fold autoconvolution for $k \ge 1$:
$\ast^k \boldsymbol{g} = \boldsymbol{C}_{\boldsymbol{g}}^{k-1} \boldsymbol{g}$. -/
theorem iterConv_eq_circMatrix_pow_mulVec [DecidableEq G] {k : ℕ} (hk : 1 ≤ k) (g : G → ℂ) :
    iterConv k g = (circMatrix g ^ (k - 1)) *ᵥ g := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  exact iterConv_succ_eq_circMatrix_mulVec m g

/-- Odd-degree moment formula for the $(2k - 1, 2k)$ moment pair ($k \ge 1$):
$\mu_{2k-1}^{(a)}(\boldsymbol{f}) =
\langle\!\langle \ast^k \hat{\boldsymbol{f}}^{(a)},
\ast^{k-1} \hat{\boldsymbol{f}}^{(a)}_\ominus \rangle\!\rangle$. -/
theorem generalMoment_two_mul_sub_one_eq_dotProduct {k : ℕ} (hk : 1 ≤ k) (a : ℂ) (f : G → ℂ) :
    generalMoment (2 * k - 1) a f =
      iterConv k (diminishedTransform a (charForwardDFT f)) ⬝ᵥ
        iterConv (k - 1) (negOrder (diminishedTransform a (charForwardDFT f))) := by
  have hle : k - 1 ≤ 2 * k - 1 := by omega
  rw [generalMoment_eq_dotProduct_iterConv (2 * k - 1) (k - 1) hle a f]
  have hdiff : 2 * k - 1 - (k - 1) = k := by omega
  rw [hdiff]

/-- Even-degree moment formula for the $(2k - 1, 2k)$ moment pair:
$\mu_{2k}^{(a)}(\boldsymbol{f}) =
\langle\!\langle \ast^k \hat{\boldsymbol{f}}^{(a)},
\ast^k \hat{\boldsymbol{f}}^{(a)}_\ominus \rangle\!\rangle$. -/
theorem generalMoment_two_mul_eq_dotProduct (k : ℕ) (a : ℂ) (f : G → ℂ) :
    generalMoment (2 * k) a f =
      iterConv k (diminishedTransform a (charForwardDFT f)) ⬝ᵥ
        iterConv k (negOrder (diminishedTransform a (charForwardDFT f))) := by
  rw [generalMoment_eq_dotProduct_iterConv (2 * k) k (by omega) a f]
  have hdiff : 2 * k - k = k := by omega
  rw [hdiff]

/-- Multi-factor `forwardDFT` odd-degree moment formula for the $(2k - 1, 2k)$ pair
($k \ge 1$). -/
theorem generalMoment_two_mul_sub_one_eq_dotProduct_forwardDFT {n : ℕ} {N : Fin n → ℕ}
    [∀ ℓ, NeZero (N ℓ)] {k : ℕ} (hk : 1 ≤ k) (a : ℂ) (f : MultiFactorGroup N → ℂ) :
    generalMoment (2 * k - 1) a f =
      iterConv k (diminishedTransform a (forwardDFT f)) ⬝ᵥ
        iterConv (k - 1) (negOrder (diminishedTransform a (forwardDFT f))) := by
  have hle : k - 1 ≤ 2 * k - 1 := by omega
  rw [generalMoment_eq_dotProduct_iterConv_forwardDFT (2 * k - 1) (k - 1) hle a f]
  have hdiff : 2 * k - 1 - (k - 1) = k := by omega
  rw [hdiff]

/-- Multi-factor `forwardDFT` even-degree moment formula for the $(2k - 1, 2k)$ pair. -/
theorem generalMoment_two_mul_eq_dotProduct_forwardDFT {n : ℕ} {N : Fin n → ℕ}
    [∀ ℓ, NeZero (N ℓ)] (k : ℕ) (a : ℂ) (f : MultiFactorGroup N → ℂ) :
    generalMoment (2 * k) a f =
      iterConv k (diminishedTransform a (forwardDFT f)) ⬝ᵥ
        iterConv k (negOrder (diminishedTransform a (forwardDFT f))) := by
  rw [generalMoment_eq_dotProduct_iterConv_forwardDFT (2 * k) k (by omega) a f]
  have hdiff : 2 * k - k = k := by omega
  rw [hdiff]

end ComputationalComplexity

end Papers.arxiv_2605_02248
