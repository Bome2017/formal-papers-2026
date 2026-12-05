module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Horvat, Alen Orbanić, Iztok Kavkler,
   "Completing the rank identity for Hadamard powers of Euclidean distance matrices",
   arXiv:2607.09671v1, https://arxiv.org/abs/2607.09671v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09671.KernelFactorisation

import Mathlib.Algebra.Order.Star.Real

/-!
# Weighted Gram Matrices, Block Positivity, and Nonsingularity of `M`

Positivity and invertibility of the degree blocks `M^{(k)}` and the universal kernel matrix `M`
for Hadamard natural powers of Euclidean distance matrices, together with the explicit
anti-diagonal determinant evaluation in dimension `d = 1`.

## Main declarations

* **Weighted Gram matrices**:
  `Papers.«arxiv-2607.09671».weightedGram`,
  `Papers.«arxiv-2607.09671».weightedGram_transpose`,
  `Papers.«arxiv-2607.09671».weightedGram_isSymm`,
  `Papers.«arxiv-2607.09671».weightedGram_eq_transpose_mul_diagonal_mul`,
  `Papers.«arxiv-2607.09671».weightedGram_posSemidef`,
  `Papers.«arxiv-2607.09671».weightedGram_posSemidef_of_pos`.
* **Block positivity and nonsingularity of `M`**:
  `Papers.«arxiv-2607.09671».pbMatrix_eq_weightedGram`,
  `Papers.«arxiv-2607.09671».pbMatrix_posSemidef`,
  `Papers.«arxiv-2607.09671».negOnePow_mul_blockCoeff`,
  `Papers.«arxiv-2607.09671».negOnePow_mul_blockCoeff_nonneg`,
  `Papers.«arxiv-2607.09671».negOnePow_mul_blockCoeff_pos`,
  `Papers.«arxiv-2607.09671».negOnePow_mul_blockCoeff_self`,
  `Papers.«arxiv-2607.09671».pbMatrix_self_eq_diagonal`,
  `Papers.«arxiv-2607.09671».pbMatrix_self_posDef`,
  `Papers.«arxiv-2607.09671».negOnePow_smul_blockKernelMatrix_eq`,
  `Papers.«arxiv-2607.09671».negOnePow_smul_blockKernelMatrix_posDef`,
  `Papers.«arxiv-2607.09671».isUnit_blockKernelMatrix`,
  `Papers.«arxiv-2607.09671».det_blockKernelMatrix_ne_zero`,
  `Papers.«arxiv-2607.09671».det_kernelMatrix_ne_zero`,
  `Papers.«arxiv-2607.09671».isUnit_kernelMatrix`,
  `Papers.«arxiv-2607.09671».mulVec_injective_kernelMatrix`.
* **One-dimensional specialisation (`d = 1`)**:
  `Papers.«arxiv-2607.09671».oneDimHomogIdx`,
  `Papers.«arxiv-2607.09671».oneDimHomogIdx_unique`,
  `Papers.«arxiv-2607.09671».oneDimBasisEquiv`,
  `Papers.«arxiv-2607.09671».antiDiagBinomMatrix`,
  `Papers.«arxiv-2607.09671».kernelMatrix_one_eq_submatrix`,
  `Papers.«arxiv-2607.09671».kernelMatrix_one_reindex_eq`,
  `Papers.«arxiv-2607.09671».blockKernelMatrix_one_apply`,
  `Papers.«arxiv-2607.09671».det_kernelMatrix_one_eq_prod`,
  `Papers.«arxiv-2607.09671».det_antiDiagBinomMatrix_eq_prod`,
  `Papers.«arxiv-2607.09671».det_kernelMatrix_one_pos`.

## Source correspondence

* `paper.tex`:
  - Section 3.4 (`\label{sec:nonsingular}`):
    - Lemma `\label{lem:gram}`: `Papers.«arxiv-2607.09671».weightedGram_isSymm`,
      `Papers.«arxiv-2607.09671».weightedGram_eq_transpose_mul_diagonal_mul`,
      `Papers.«arxiv-2607.09671».weightedGram_posSemidef`,
      `Papers.«arxiv-2607.09671».weightedGram_posSemidef_of_pos`.
    - Lemma `\label{lem:block-positive}`: `Papers.«arxiv-2607.09671».pbMatrix_posSemidef`,
      `Papers.«arxiv-2607.09671».negOnePow_mul_blockCoeff_pos`,
      `Papers.«arxiv-2607.09671».pbMatrix_self_posDef`,
      `Papers.«arxiv-2607.09671».negOnePow_smul_blockKernelMatrix_posDef`,
      `Papers.«arxiv-2607.09671».det_kernelMatrix_ne_zero`,
      `Papers.«arxiv-2607.09671».isUnit_kernelMatrix`.
    - One-dimensional anti-diagonal reduction (`d = 1`):
      `Papers.«arxiv-2607.09671».oneDimBasisEquiv`,
      `Papers.«arxiv-2607.09671».antiDiagBinomMatrix`,
      `Papers.«arxiv-2607.09671».kernelMatrix_one_reindex_eq`,
      `Papers.«arxiv-2607.09671».det_kernelMatrix_one_eq_prod`,
      `Papers.«arxiv-2607.09671».det_kernelMatrix_one_pos`.
-/

public section

namespace Papers.arxiv_2607_09671

open scoped Matrix

section WeightedGram

/-- Weighted Gram matrix `P_{\alpha,\beta} = \sum_{\rho \in I} w_\rho u_\rho(\alpha) u_\rho(\beta)`
associated to weights `w : I → ℝ` and vectors `u : I → J → ℝ`. -/
noncomputable def weightedGram {I J : Type*} [Fintype I] (w : I → ℝ) (u : I → J → ℝ) :
    Matrix J J ℝ :=
  Matrix.of fun α β ↦ ∑ ρ : I, w ρ * u ρ α * u ρ β

theorem weightedGram_def {I J : Type*} [Fintype I] (w : I → ℝ) (u : I → J → ℝ) :
    weightedGram w u = Matrix.of fun α β ↦ ∑ ρ : I, w ρ * u ρ α * u ρ β :=
  (rfl)

@[simp]
theorem weightedGram_apply {I J : Type*} [Fintype I] (w : I → ℝ) (u : I → J → ℝ) (α β : J) :
    weightedGram w u α β = ∑ ρ : I, w ρ * u ρ α * u ρ β :=
  (rfl)

/-- Every weighted Gram matrix equals its transpose. -/
theorem weightedGram_transpose {I J : Type*} [Fintype I] (w : I → ℝ) (u : I → J → ℝ) :
    (weightedGram w u)ᵀ = weightedGram w u := by
  ext α β
  rw [Matrix.transpose_apply, weightedGram_apply, weightedGram_apply]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  ring

/-- Every weighted Gram matrix is symmetric. -/
theorem weightedGram_isSymm {I J : Type*} [Fintype I] (w : I → ℝ) (u : I → J → ℝ) :
    (weightedGram w u).IsSymm :=
  weightedGram_transpose w u

/-- Factorisation `P = U^T \mathrm{diag}(w) U` of a weighted Gram matrix. -/
theorem weightedGram_eq_transpose_mul_diagonal_mul {I J : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (u : I → J → ℝ) :
    weightedGram w u = (Matrix.of u)ᵀ * Matrix.diagonal w * Matrix.of u := by
  ext α β
  rw [weightedGram_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]
  ring

/-- A weighted Gram matrix with nonnegative weights is positive semidefinite. -/
theorem weightedGram_posSemidef {I J : Type*} [Fintype I] [Finite J] {w : I → ℝ}
    (hw : ∀ ρ, 0 ≤ w ρ) (u : I → J → ℝ) :
    (weightedGram w u).PosSemidef := by
  classical
  rw [weightedGram_eq_transpose_mul_diagonal_mul]
  have hdiag : (Matrix.diagonal w).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hw
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.conjTranspose_mul_mul_same (Matrix.of u)

/-- A weighted Gram matrix with strictly positive weights is positive semidefinite. -/
theorem weightedGram_posSemidef_of_pos {I J : Type*} [Fintype I] [Finite J] {w : I → ℝ}
    (hw : ∀ ρ, 0 < w ρ) (u : I → J → ℝ) :
    (weightedGram w u).PosSemidef :=
  weightedGram_posSemidef (fun ρ ↦ (hw ρ).le) u

end WeightedGram

section BlockPositivity

/-- Expresses each valid block summand `pbMatrix d k b` (`b ≤ k`, `b % 2 = k % 2`) as a weighted
Gram matrix with multinomial weights `(ρ.1.multinomial : ℝ)`. -/
theorem pbMatrix_eq_weightedGram {d k b : ℕ} (hb : b ≤ k) (hmod : b % 2 = k % 2) :
    pbMatrix d k b =
      weightedGram (fun ρ : HomogIdx d b ↦ (ρ.1.multinomial : ℝ))
        (fun ρ : HomogIdx d b ↦ fun α : HomogIdx d k ↦
          (halvesMultinomial d ((k - b) / 2) α.1 ρ.1 : ℝ)) := by
  ext α β
  rw [pbMatrix_apply_of_mem hb hmod, weightedGram_apply]

/-- Every Gram block `pbMatrix d k b` is positive semidefinite. -/
theorem pbMatrix_posSemidef (d k b : ℕ) : (pbMatrix d k b).PosSemidef := by
  by_cases h : b ≤ k ∧ b % 2 = k % 2
  · rw [pbMatrix_eq_weightedGram h.1 h.2]
    exact weightedGram_posSemidef (fun ρ ↦ Nat.cast_nonneg _) _
  · rw [pbMatrix_apply_of_not h]
    exact Matrix.PosSemidef.zero

/-- For valid indices (`k ≤ n`, `b ≤ k`, `b % 2 = k % 2`), scaling `blockCoeff n k b` by `(-1)^k`
cancels the alternating sign to give a positive trinomial coefficient times `2^b`. -/
theorem negOnePow_mul_blockCoeff {n k b : ℕ} (hk : k ≤ n) (hb : b ≤ k) (hmod : b % 2 = k % 2) :
    (-1 : ℝ) ^ k * blockCoeff n k b =
      (trinomialCoeff ((k - b) / 2) b ((2 * n - k - b) / 2) : ℝ) * (2 : ℝ) ^ b := by
  rw [blockCoeff_of_mem hk hb hmod]
  have heven : Even (k + b) := Nat.even_iff.mpr (by omega)
  have hneg : (-1 : ℝ) ^ k * (-2 : ℝ) ^ b = (2 : ℝ) ^ b := by
    rw [show (-2 : ℝ) = (-1 : ℝ) * 2 by norm_num, mul_pow, ← mul_assoc, ← pow_add,
      heven.neg_one_pow, one_mul]
  rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ k) _, mul_assoc, hneg]

/-- Every scaled block coefficient `(-1)^k * blockCoeff n k b` is nonnegative. -/
theorem negOnePow_mul_blockCoeff_nonneg (n k b : ℕ) :
    0 ≤ (-1 : ℝ) ^ k * blockCoeff n k b := by
  by_cases h : k ≤ n ∧ b ≤ k ∧ b % 2 = k % 2
  · rw [negOnePow_mul_blockCoeff h.1 h.2.1 h.2.2]
    positivity
  · rw [blockCoeff_of_not h, mul_zero]

/-- For valid indices (`k ≤ n`, `b ≤ k`, `b % 2 = k % 2`), `(-1)^k * blockCoeff n k b` is strictly
positive. -/
theorem negOnePow_mul_blockCoeff_pos {n k b : ℕ} (hk : k ≤ n) (hb : b ≤ k)
    (hmod : b % 2 = k % 2) :
    0 < (-1 : ℝ) ^ k * blockCoeff n k b := by
  rw [negOnePow_mul_blockCoeff hk hb hmod]
  have htri : 0 < trinomialCoeff ((k - b) / 2) b ((2 * n - k - b) / 2) :=
    trinomialCoeff_pos _ _ _
  positivity

/-- The top `b = k` scaled block coefficient equals `(n.choose k : ℝ) * 2^k` for `k ≤ n`. -/
theorem negOnePow_mul_blockCoeff_self {n k : ℕ} (hk : k ≤ n) :
    (-1 : ℝ) ^ k * blockCoeff n k k = (n.choose k : ℝ) * (2 : ℝ) ^ k := by
  rw [negOnePow_mul_blockCoeff hk le_rfl rfl, Nat.sub_self, Nat.zero_div]
  have hsub : (2 * n - k - k) / 2 = n - k := by omega
  have htri : trinomialCoeff 0 k (n - k) = n.choose k := by
    rw [trinomialCoeff_eq_factorial_div, Nat.choose_eq_factorial_div_factorial hk]
    have hsum : 0 + k + (n - k) = n := by omega
    rw [hsum, Nat.factorial_zero, one_mul]
  rw [hsub, htri]

/-- The top Gram block `pbMatrix d k k` is the diagonal matrix of multinomial coefficients. -/
theorem pbMatrix_self_eq_diagonal (d k : ℕ) :
    pbMatrix d k k = Matrix.diagonal fun α : HomogIdx d k ↦ (α.1.multinomial : ℝ) := by
  ext α β
  rw [pbMatrix_apply_of_mem le_rfl rfl, Nat.sub_self, Nat.zero_div, Matrix.diagonal_apply]
  simp only [halvesMultinomial_zero]
  by_cases h : α = β
  · subst h
    rw [ite_eq_left rfl, Finset.sum_eq_single α]
    · simp
    · intro ρ _ hne
      have hne' : α.1 ≠ ρ.1 := fun heq ↦ hne (Subtype.ext heq).symm
      simp [hne']
    · intro hnot
      exact absurd (Finset.mem_univ α) hnot
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    by_cases hα : α.1 = ρ.1
    · have hβ : β.1 ≠ ρ.1 := fun heq ↦ h (Subtype.ext (hα.trans heq.symm))
      simp [hβ]
    · simp [hα]

/-- The top Gram block `pbMatrix d k k` is positive definite. -/
theorem pbMatrix_self_posDef (d k : ℕ) : (pbMatrix d k k).PosDef := by
  rw [pbMatrix_self_eq_diagonal, Matrix.posDef_diagonal_iff]
  intro α
  rw [Nat.cast_pos, Finsupp.multinomial_eq]
  exact Nat.multinomial_pos _ _

/-- Expanding `(-1)^k • blockKernelMatrix d n k` as a linear combination of `pbMatrix d k b`. -/
theorem negOnePow_smul_blockKernelMatrix_eq (d n k : ℕ) :
    (-1 : ℝ) ^ k • blockKernelMatrix d n k =
      ∑ b ∈ Finset.range (k + 1), ((-1 : ℝ) ^ k * blockCoeff n k b) • pbMatrix d k b := by
  rw [blockKernelMatrix_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [smul_smul]

/-- For every `k ≤ n`, `(-1)^k • blockKernelMatrix d n k` is positive definite. -/
theorem negOnePow_smul_blockKernelMatrix_posDef (d : ℕ) {n k : ℕ} (hk : k ≤ n) :
    ((-1 : ℝ) ^ k • blockKernelMatrix d n k).PosDef := by
  rw [negOnePow_smul_blockKernelMatrix_eq, Finset.sum_range_succ]
  have hpsd : (∑ b ∈ Finset.range k,
      ((-1 : ℝ) ^ k * blockCoeff n k b) • pbMatrix d k b).PosSemidef := by
    refine Finset.sum_induction _
      (fun M : Matrix (HomogIdx d k) (HomogIdx d k) ℝ ↦ M.PosSemidef)
      (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun b _ ↦ ?_
    exact (pbMatrix_posSemidef d k b).smul (negOnePow_mul_blockCoeff_nonneg n k b)
  have hpd : (((-1 : ℝ) ^ k * blockCoeff n k k) • pbMatrix d k k).PosDef :=
    (pbMatrix_self_posDef d k).smul (negOnePow_mul_blockCoeff_pos hk le_rfl rfl)
  exact Matrix.PosDef.posSemidef_add hpsd hpd

/-- Every degree block `blockKernelMatrix d n k` (`k ≤ n`) is invertible. -/
theorem isUnit_blockKernelMatrix (d : ℕ) {n k : ℕ} (hk : k ≤ n) :
    IsUnit (blockKernelMatrix d n k) := by
  have hpos : ((-1 : ℝ) ^ k • blockKernelMatrix d n k).PosDef :=
    negOnePow_smul_blockKernelMatrix_posDef d hk
  have hu : IsUnit (((-1 : ℝˣ) ^ k) • blockKernelMatrix d n k) := by
    simpa [Units.smul_def] using hpos.isUnit
  exact (isUnit_smul_iff ((-1 : ℝˣ) ^ k) (blockKernelMatrix d n k)).mp hu

/-- Every degree block `blockKernelMatrix d n k` (`k ≤ n`) has nonzero determinant. -/
theorem det_blockKernelMatrix_ne_zero (d : ℕ) {n k : ℕ} (hk : k ≤ n) :
    (blockKernelMatrix d n k).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact isUnit_blockKernelMatrix d hk

/-- The universal kernel matrix `kernelMatrix d n` has nonzero determinant. -/
theorem det_kernelMatrix_ne_zero (d n : ℕ) : (kernelMatrix d n).det ≠ 0 := by
  rw [det_kernelMatrix_eq_card]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (det_blockKernelMatrix_ne_zero d le_rfl)) ?_
  refine pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_)
  exact det_blockKernelMatrix_ne_zero d k.isLt.le

/-- The universal kernel matrix `kernelMatrix d n` is invertible. -/
theorem isUnit_kernelMatrix (d n : ℕ) : IsUnit (kernelMatrix d n) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_kernelMatrix_ne_zero d n

/-- Left multiplication by `kernelMatrix d n` is injective. -/
theorem mulVec_injective_kernelMatrix (d n : ℕ) :
    Function.Injective (kernelMatrix d n).mulVec :=
  Matrix.mulVec_injective_of_isUnit (isUnit_kernelMatrix d n)

end BlockPositivity

section OneDimensional

/-- The unique multi-index of homogeneous degree `m` in dimension `d = 1`. -/
noncomputable def oneDimHomogIdx (m : ℕ) : HomogIdx 1 m :=
  ⟨Finsupp.single 0 m, Finsupp.degree_single 0 m⟩

@[simp]
theorem oneDimHomogIdx_coe (m : ℕ) : (oneDimHomogIdx m).1 = Finsupp.single 0 m :=
  (rfl)

/-- Every `α : HomogIdx 1 m` equals `oneDimHomogIdx m`. -/
theorem oneDimHomogIdx_unique {m : ℕ} (α : HomogIdx 1 m) : α = oneDimHomogIdx m := by
  refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
  fin_cases i
  have hdeg := α.2
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ by simpa using hj),
    Fin.sum_univ_one] at hdeg
  simpa using hdeg

/-- Equivalence between `BasisIdx 1 n` and `Fin (2 * n + 1)` ordering the one-dimensional basis as
`1, t, ..., t^{2n}`. -/
noncomputable def oneDimBasisEquiv (n : ℕ) : BasisIdx 1 n ≃ Fin (2 * n + 1) where
  toFun
    | .blockA k _ => ⟨k.1, by omega⟩
    | .blockB _ => ⟨n, by omega⟩
    | .blockC k _ => ⟨2 * n - k.1, by omega⟩
  invFun a :=
    if h1 : a.1 < n then .blockA ⟨a.1, h1⟩ (oneDimHomogIdx a.1)
    else if h2 : a.1 = n then .blockB (oneDimHomogIdx n)
    else .blockC ⟨2 * n - a.1, by omega⟩ (oneDimHomogIdx (2 * n - a.1))
  left_inv x := by
    cases x with
    | blockA k α =>
      have hk : k.1 < n := k.isLt
      dsimp only
      rw [dite_eq_left hk]
      exact congrArg (BasisIdx.blockA k) (oneDimHomogIdx_unique α).symm
    | blockB α =>
      dsimp only
      rw [dite_eq_right (lt_irrefl n), dite_eq_left rfl]
      exact congrArg BasisIdx.blockB (oneDimHomogIdx_unique α).symm
    | blockC k α =>
      have hk_lt : k.1 < n := k.isLt
      dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      have hk_eq : (⟨2 * n - (2 * n - k.1), by omega⟩ : Fin n) = k :=
        Fin.ext (by dsimp only; omega)
      have hsub : ∀ {k₁ k₂ : Fin n}, k₁ = k₂ →
          ∀ (α₁ : HomogIdx 1 k₁) (α₂ : HomogIdx 1 k₂),
            BasisIdx.blockC k₁ α₁ = BasisIdx.blockC k₂ α₂ := by
        rintro k₁ k₂ rfl α₁ α₂
        rw [oneDimHomogIdx_unique α₁, oneDimHomogIdx_unique α₂]
      exact hsub hk_eq _ α
  right_inv a := by
    have ha : a.1 < 2 * n + 1 := a.isLt
    dsimp only
    split_ifs with h1 h2
    · exact Fin.ext rfl
    · exact Fin.ext h2.symm
    · exact Fin.ext (by dsimp only; omega)

@[simp]
theorem oneDimBasisEquiv_blockA {n : ℕ} (k : Fin n) (α : HomogIdx 1 k) :
    oneDimBasisEquiv n (.blockA k α) = ⟨k.1, by omega⟩ :=
  (rfl)

@[simp]
theorem oneDimBasisEquiv_blockB {n : ℕ} (α : BlockBIdx 1 n) :
    oneDimBasisEquiv n (.blockB α) = ⟨n, by omega⟩ :=
  (rfl)

@[simp]
theorem oneDimBasisEquiv_blockC {n : ℕ} (k : Fin n) (α : HomogIdx 1 k) :
    oneDimBasisEquiv n (.blockC k α) = ⟨2 * n - k.1, by omega⟩ :=
  (rfl)

private lemma basisFun_one_eq_X_pow (n : ℕ) (i : BasisIdx 1 n) :
    basisFun 1 n i = MvPolynomial.X 0 ^ (oneDimBasisEquiv n i).1 := by
  have hnorm : normSqPoly 1 = MvPolynomial.X 0 ^ 2 := by
    rw [normSqPoly_def, Fin.sum_univ_one]
  have hmon : ∀ m (α : HomogIdx 1 m),
      MvPolynomial.monomial α.1 (1 : ℝ) = MvPolynomial.X 0 ^ m := by
    intro m α
    rw [oneDimHomogIdx_unique α, oneDimHomogIdx_coe, MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_single_index (h := fun j e ↦ MvPolynomial.X j ^ e) (pow_zero _)]
  cases i with
  | blockA k α =>
    rw [basisFun_blockA, basisPoly_def, pow_zero, one_mul, hmon k.1 α, oneDimBasisEquiv_blockA]
  | blockB α =>
    rw [basisFun_blockB, basisPoly_def, pow_zero, one_mul, hmon n α, oneDimBasisEquiv_blockB]
  | blockC k α =>
    rw [basisFun_blockC, basisPoly_def, hnorm, hmon k.1 α, ← pow_mul, ← pow_add,
      oneDimBasisEquiv_blockC]
    have hk : k.1 < n := k.isLt
    have hexp : 2 * (n - k.1) + k.1 = 2 * n - k.1 := by omega
    rw [hexp]

/-- Under `oneDimBasisEquiv n`, the basis function indexed by `a : Fin (2 * n + 1)` is `X 0 ^ a`. -/
theorem basisFun_oneDimBasisEquiv_symm (n : ℕ) (a : Fin (2 * n + 1)) :
    basisFun 1 n ((oneDimBasisEquiv n).symm a) = MvPolynomial.X 0 ^ a.1 := by
  rw [basisFun_one_eq_X_pow, Equiv.apply_symm_apply]

/-- The `(2 * n + 1) × (2 * n + 1)` anti-diagonal binomial matrix with `(a, 2 * n - a)` entry
`(-1)^a * (2 * n).choose a`. -/
noncomputable def antiDiagBinomMatrix (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  Matrix.of fun a b ↦
    if a.1 + b.1 = 2 * n then (-1 : ℝ) ^ a.1 * ((2 * n).choose a.1 : ℝ) else 0

theorem antiDiagBinomMatrix_def (n : ℕ) :
    antiDiagBinomMatrix n = Matrix.of fun a b ↦
      if a.1 + b.1 = 2 * n then (-1 : ℝ) ^ a.1 * ((2 * n).choose a.1 : ℝ) else 0 :=
  (rfl)

@[simp]
theorem antiDiagBinomMatrix_apply (n : ℕ) (a b : Fin (2 * n + 1)) :
    antiDiagBinomMatrix n a b =
      if a.1 + b.1 = 2 * n then (-1 : ℝ) ^ a.1 * ((2 * n).choose a.1 : ℝ) else 0 :=
  (rfl)

/-- In dimension `d = 1`, `kernelMatrix 1 n` is the pullback of `antiDiagBinomMatrix n` along
`oneDimBasisEquiv n`. -/
theorem kernelMatrix_one_eq_submatrix (n : ℕ) :
    kernelMatrix 1 n =
      (antiDiagBinomMatrix n).submatrix (oneDimBasisEquiv n) (oneDimBasisEquiv n) := by
  symm
  refine eq_kernelMatrix_of_kernelPoly_eq Nat.zero_lt_one _ ?_
  have hsq : kernelSqPoly 1 = (inlVar 1 0 - inrVar 1 0) ^ 2 := by
    rw [kernelSqPoly_def, normSqPoly_def, xyInnerPoly_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp_rw [map_pow, inlMap_X, inrMap_X]
    ring
  have hpow : kernelPoly 1 n = (inlVar 1 0 - inrVar 1 0) ^ (2 * n) := by
    rw [kernelPoly_def, hsq, ← pow_mul]
  rw [hpow, sub_pow, ← Fin.sum_univ_eq_sum_range]
  have hbin : (∑ a : Fin (2 * n + 1),
      (-1 : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) ^ (a.1 + 2 * n) * inlVar 1 0 ^ a.1 *
        inrVar 1 0 ^ (2 * n - a.1) * ↑((2 * n).choose a.1)) =
      ∑ a : Fin (2 * n + 1), ∑ b : Fin (2 * n + 1),
        antiDiagBinomMatrix n a b • (inlVar 1 0 ^ a.1 * inrVar 1 0 ^ b.1) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    let b₀ : Fin (2 * n + 1) := ⟨2 * n - a.1, by omega⟩
    rw [Finset.sum_eq_single b₀]
    · have hsum : a.1 + b₀.1 = 2 * n := by simp [b₀]; omega
      rw [antiDiagBinomMatrix_apply, ite_eq_left hsum]
      have hneg : (-1 : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) ^ (a.1 + 2 * n) = (-1) ^ a.1 := by
        rw [pow_add, pow_mul, neg_one_pow_two, one_pow, mul_one]
      rw [hneg, MvPolynomial.smul_eq_C_mul, map_mul, map_pow, map_neg, map_one, map_natCast]
      have hb₀ : b₀.1 = 2 * n - a.1 := rfl
      rw [hb₀]
      ring
    · intro b _ hne
      have hne' : a.1 + b.1 ≠ 2 * n := fun heq ↦ hne (Fin.ext (by simp [b₀]; omega))
      rw [antiDiagBinomMatrix_apply, ite_eq_right hne', zero_smul]
    · intro hnot
      exact absurd (Finset.mem_univ b₀) hnot
  rw [hbin, Fintype.sum_equiv (oneDimBasisEquiv n).symm _ (fun i : BasisIdx 1 n ↦
    ∑ j : BasisIdx 1 n,
      (antiDiagBinomMatrix n).submatrix (oneDimBasisEquiv n) (oneDimBasisEquiv n) i j •
        (inlMap 1 (basisFun 1 n i) * inrMap 1 (basisFun 1 n j))) (fun a ↦ ?_)]
  rw [Fintype.sum_equiv (oneDimBasisEquiv n).symm _ (fun j : BasisIdx 1 n ↦
    (antiDiagBinomMatrix n).submatrix (oneDimBasisEquiv n) (oneDimBasisEquiv n)
      ((oneDimBasisEquiv n).symm a) j •
      (inlMap 1 (basisFun 1 n ((oneDimBasisEquiv n).symm a)) *
        inrMap 1 (basisFun 1 n j))) (fun b ↦ ?_)]
  · rw [Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      basisFun_oneDimBasisEquiv_symm, basisFun_oneDimBasisEquiv_symm,
      map_pow, map_pow, inlMap_X, inrMap_X]

/-- Reindexing `kernelMatrix 1 n` by `oneDimBasisEquiv n` yields `antiDiagBinomMatrix n`. -/
theorem kernelMatrix_one_reindex_eq (n : ℕ) :
    (kernelMatrix 1 n).reindex (oneDimBasisEquiv n) (oneDimBasisEquiv n) =
      antiDiagBinomMatrix n := by
  rw [kernelMatrix_one_eq_submatrix, Matrix.reindex_apply, Matrix.submatrix_submatrix]
  ext a b
  simp

/-- In dimension `d = 1`, each degree block `blockKernelMatrix 1 n k` (`k ≤ n`) is the `1 × 1`
matrix with entry `(-1)^k * (2 * n).choose k`. -/
theorem blockKernelMatrix_one_apply {n k : ℕ} (hk : k ≤ n) (α β : HomogIdx 1 k) :
    blockKernelMatrix 1 n k α β = (-1 : ℝ) ^ k * ((2 * n).choose k : ℝ) := by
  rcases lt_or_eq_of_le hk with hlt | hkeq
  · let k' : Fin n := ⟨k, hlt⟩
    rw [← kernelMatrix_blockA_blockC_self 1 n (k := k') α β, kernelMatrix_one_eq_submatrix,
      Matrix.submatrix_apply]
    simp only [oneDimBasisEquiv_blockA, oneDimBasisEquiv_blockC, antiDiagBinomMatrix_apply]
    rw [ite_eq_left (by omega)]
  · subst hkeq
    rw [← kernelMatrix_blockB_blockB 1 k α β, kernelMatrix_one_eq_submatrix,
      Matrix.submatrix_apply]
    simp only [oneDimBasisEquiv_blockB, antiDiagBinomMatrix_apply]
    rw [ite_eq_left (by omega)]

/-- Determinant formula for `kernelMatrix 1 n`:
`\det M = \prod_{a=0}^{2n} \binom{2n}{a}`. -/
theorem det_kernelMatrix_one_eq_prod (n : ℕ) :
    (kernelMatrix 1 n).det = ∏ a : Fin (2 * n + 1), ((2 * n).choose a.1 : ℝ) := by
  rw [det_kernelMatrix 1 n Nat.zero_lt_one, blockACard_one]
  have hdet_blk : ∀ k (hk : k ≤ n),
      (blockKernelMatrix 1 n k).det = (-1 : ℝ) ^ k * ((2 * n).choose k : ℝ) := by
    intro k hk
    have hcard : Fintype.card (HomogIdx 1 k) = 1 := by
      rw [card_homogIdx 1 k Nat.zero_lt_one, dimH_one]
    rw [Matrix.det_eq_elem_of_card_eq_one hcard (oneDimHomogIdx k),
      blockKernelMatrix_one_apply hk]
  rw [hdet_blk n le_rfl]
  have hprod_neg : (∏ k : Fin n, (blockKernelMatrix 1 n k.1).det) ^ 2 =
      (∏ k : Fin n, ((2 * n).choose k.1 : ℝ)) ^ 2 := by
    have h1 : (∏ k : Fin n, (blockKernelMatrix 1 n k.1).det) =
        (∏ k : Fin n, (-1 : ℝ) ^ k.1) * (∏ k : Fin n, ((2 * n).choose k.1 : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      exact hdet_blk k.1 k.isLt.le
    rw [h1, mul_pow, ← Finset.prod_pow]
    have hones : (∏ k : Fin n, ((-1 : ℝ) ^ k.1) ^ 2) = 1 := by
      refine Finset.prod_eq_one fun k _ ↦ ?_
      rw [← pow_mul, mul_comm, pow_mul, neg_one_pow_two, one_pow]
    rw [hones, one_mul]
  rw [hprod_neg]
  have hsign : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * ((2 * n).choose n : ℝ)) =
      ((2 * n).choose n : ℝ) := by
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [hsign]
  have hrhs : (∏ a : Fin (2 * n + 1), ((2 * n).choose a.1 : ℝ)) =
      (∏ k : Fin n, ((2 * n).choose k.1 : ℝ)) * ((2 * n).choose n : ℝ) *
        (∏ k : Fin n, ((2 * n).choose k.1 : ℝ)) := by
    rw [Fintype.prod_equiv (oneDimBasisEquiv n).symm
      (fun a : Fin (2 * n + 1) ↦ ((2 * n).choose a.1 : ℝ))
      (fun i : BasisIdx 1 n ↦ ((2 * n).choose (oneDimBasisEquiv n i).1 : ℝ))
      (fun a ↦ by rw [Equiv.apply_symm_apply])]
    rw [Fintype.prod_equiv (BasisIdx.sumEquiv 1 n)
      (fun i : BasisIdx 1 n ↦ ((2 * n).choose (oneDimBasisEquiv n i).1 : ℝ))
      (fun x ↦ ((2 * n).choose (oneDimBasisEquiv n ((BasisIdx.sumEquiv 1 n).symm x)).1 : ℝ))
      (fun _ ↦ by simp)]
    simp only [Fintype.prod_sum_type, Fintype.prod_sigma, BasisIdx.sumEquiv_symm_inl,
      BasisIdx.sumEquiv_symm_inr_inl, BasisIdx.sumEquiv_symm_inr_inr]
    have hA : (∏ k : Fin n, ∏ α : HomogIdx 1 k,
        ((2 * n).choose (oneDimBasisEquiv n (.blockA k α)).1 : ℝ)) =
        ∏ k : Fin n, ((2 * n).choose k.1 : ℝ) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Finset.prod_eq_single (oneDimHomogIdx k)]
      · simp
      · intro α _ hne
        exact absurd (oneDimHomogIdx_unique α) hne
      · intro hnot
        exact absurd (Finset.mem_univ (oneDimHomogIdx k)) hnot
    have hB : (∏ α : HomogIdx 1 n,
        ((2 * n).choose (oneDimBasisEquiv n (.blockB α)).1 : ℝ)) =
        ((2 * n).choose n : ℝ) := by
      rw [Finset.prod_eq_single (oneDimHomogIdx n)]
      · simp
      · intro α _ hne
        exact absurd (oneDimHomogIdx_unique α) hne
      · intro hnot
        exact absurd (Finset.mem_univ (oneDimHomogIdx n)) hnot
    have hC : (∏ k : Fin n, ∏ α : HomogIdx 1 k,
        ((2 * n).choose (oneDimBasisEquiv n (.blockC k α)).1 : ℝ)) =
        ∏ k : Fin n, ((2 * n).choose k.1 : ℝ) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Finset.prod_eq_single (oneDimHomogIdx k)]
      · simp [Nat.choose_symm (by omega : k.1 ≤ 2 * n)]
      · intro α _ hne
        exact absurd (oneDimHomogIdx_unique α) hne
      · intro hnot
        exact absurd (Finset.mem_univ (oneDimHomogIdx k)) hnot
    rw [hA, hB, hC, mul_assoc]
  rw [hrhs]
  ring

/-- Determinant of the anti-diagonal binomial matrix `antiDiagBinomMatrix n`. -/
theorem det_antiDiagBinomMatrix_eq_prod (n : ℕ) :
    (antiDiagBinomMatrix n).det = ∏ a : Fin (2 * n + 1), ((2 * n).choose a.1 : ℝ) := by
  rw [← kernelMatrix_one_reindex_eq n, Matrix.det_reindex_self, det_kernelMatrix_one_eq_prod]

/-- In dimension `d = 1`, `det (kernelMatrix 1 n)` is strictly positive. -/
theorem det_kernelMatrix_one_pos (n : ℕ) : 0 < (kernelMatrix 1 n).det := by
  rw [det_kernelMatrix_one_eq_prod]
  refine Finset.prod_pos fun a _ ↦ ?_
  rw [Nat.cast_pos]
  exact Nat.choose_pos (by omega)

end OneDimensional

end Papers.arxiv_2607_09671
