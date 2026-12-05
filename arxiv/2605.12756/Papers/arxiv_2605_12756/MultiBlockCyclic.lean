module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehang Du, Hangfeng He, Weijie Su,
   "Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization",
   arXiv:2605.12756 (v1), https://arxiv.org/abs/2605.12756. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12756.FactorConstruction
public import Papers.arxiv_2605_12756.CirculantSymmetry
public import Papers.arxiv_2605_12756.GroupOrbits

/-!
# Optimal Embeddings for Multi-Block Cyclic-Shift Groups

Formalization of `\label{thm:multi_block_cyclic}` (`main.tex`,
`arXiv:2605.12756`): optimal factor structure and convex reduction for multi-block cyclic-shift
target distribution matrices $Y = [Y_1 \mid \cdots \mid Y_{n_{\mathrm{blk}}}]$.

## Main declarations

- **Block-circulant targets & permutation invariance**: `blockCirculantTargetMatrix`,
  `blockCirculantTargetMatrix_def`, `blockCirculantTargetMatrix_apply_finProdFinEquiv`,
  `isGroupOrbitBlock_circulantTargetMatrix`, `isMultiBlockGroupOrbit_blockCirculantTargetMatrix`,
  `nuclearNorm_submatrix_id_equiv`, `submatrix_id_equiv_mul_transpose`.
- **Reduced convex problem**: `convex_blockCirculantBall`,
  `convexOn_sum_crossEntropyLoss_softmax`.
- **Main theorem & converse**: `optimal_embeddings_multi_block_cyclic`,
  `optimal_embeddings_multi_block_cyclic_permuted`,
  `exists_isGlobalMinimizer_multiBlockCyclic_of_reduced`, `multiBlockCyclic_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.12756`):
- `\label{thm:multi_block_cyclic}`, `\label{pf:multi_block_cyclic}`:
  `blockCirculantTargetMatrix`, `convex_blockCirculantBall`,
  `convexOn_sum_crossEntropyLoss_softmax`, `optimal_embeddings_multi_block_cyclic`,
  `optimal_embeddings_multi_block_cyclic_permuted`,
  `exists_isGlobalMinimizer_multiBlockCyclic_of_reduced`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open Matrix
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius MatrixOrder

/-! ### 1. Multi-Block Circulant Target Matrices and Column-Equivalence Invariance -/

section BlockCirculantTargets

/-- Multi-block circulant matrix `[C_0 | ⋯ | C_{nBlk-1}] : Matrix (Fin m) (Fin (nBlk * m)) ℝ`
whose `b`-th block is `circulantTargetMatrix (y b)`. -/
def blockCirculantTargetMatrix {nBlk m : ℕ} (y : Fin nBlk → Fin m → ℝ) :
    Matrix (Fin m) (Fin (nBlk * m)) ℝ :=
  Matrix.of fun i k ↦
    let p := finProdFinEquiv.symm k
    circulantTargetMatrix (y p.1) i p.2

/-- Definitional expansion of `blockCirculantTargetMatrix`. -/
lemma blockCirculantTargetMatrix_def {nBlk m : ℕ} (y : Fin nBlk → Fin m → ℝ) :
    blockCirculantTargetMatrix y =
      Matrix.of fun i k ↦
        let p := finProdFinEquiv.symm k
        circulantTargetMatrix (y p.1) i p.2 :=
  rfl

@[simp, grind =]
lemma blockCirculantTargetMatrix_apply_finProdFinEquiv {nBlk m : ℕ}
    (y : Fin nBlk → Fin m → ℝ) (i : Fin m) (b : Fin nBlk) (j : Fin m) :
    blockCirculantTargetMatrix y i (finProdFinEquiv (b, j)) =
      circulantTargetMatrix (y b) i j := by
  have heq : finProdFinEquiv.symm (finProdFinEquiv (b, j)) = (b, j) :=
    finProdFinEquiv.symm_apply_apply (b, j)
  change (let p := finProdFinEquiv.symm (finProdFinEquiv (b, j))
    circulantTargetMatrix (y p.1) i p.2) = circulantTargetMatrix (y b) i j
  rw [heq]

/-- For `[NeZero m]`, `circulantTargetMatrix y₀` is a `Multiplicative (Fin m)`-orbit block under
cyclic shifts `t • i = Multiplicative.toAdd t + i`. -/
theorem isGroupOrbitBlock_circulantTargetMatrix {m : ℕ} [NeZero m] {y₀ : Fin m → ℝ}
    (hy₀ : Finset.univ.IsSimplexWeightOn y₀) :
    IsGroupOrbitBlock (Multiplicative (Fin m)) y₀ (circulantTargetMatrix y₀) := by
  have hsub :
      (orbitMatrix (G := Multiplicative (Fin m)) y₀).submatrix id Multiplicative.ofAdd =
        circulantTargetMatrix y₀ := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, orbitMatrix_apply, permActionVec_apply,
      circulantTargetMatrix_apply]
    have hj : (Multiplicative.ofAdd j)⁻¹ • i = i - j := by
      change (-Multiplicative.toAdd (Multiplicative.ofAdd j)) +ᵥ i = i - j
      rw [toAdd_ofAdd, vadd_eq_add, add_comm, ← sub_eq_add_neg]
    rw [hj]
  rw [← hsub, isGroupOrbitBlock_submatrix_equiv]
  exact isGroupOrbitBlock_orbitMatrix (Multiplicative (Fin m)) hy₀

/-- Reindexing `blockCirculantTargetMatrix y` along `∑ _ : Fin nBlk, m = nBlk * m` exhibits it
as a multi-block cyclic group-orbit matrix (`IsMultiBlockGroupOrbit`). -/
theorem isMultiBlockGroupOrbit_blockCirculantTargetMatrix {nBlk m : ℕ} [NeZero m]
    {y : Fin nBlk → Fin m → ℝ} (hy : ∀ b : Fin nBlk, Finset.univ.IsSimplexWeightOn (y b)) :
    IsMultiBlockGroupOrbit (fun _ : Fin nBlk ↦ Multiplicative (Fin m)) (fun _ ↦ m) y
      ((blockCirculantTargetMatrix y).submatrix id
        (finCongr (by simp : ∑ _ : Fin nBlk, m = nBlk * m))) := by
  intro b
  have hslice : blockSlice (fun _ ↦ m)
      ((blockCirculantTargetMatrix y).submatrix id
        (finCongr (by simp : ∑ _ : Fin nBlk, m = nBlk * m))) b =
      circulantTargetMatrix (y b) := by
    ext i j
    simp only [blockSlice_apply, Matrix.submatrix_apply, id_eq, finCongr_apply]
    have hval : Fin.cast (by simp : ∑ _ : Fin nBlk, m = nBlk * m)
        (finSigmaFinEquiv ⟨b, j⟩) = finProdFinEquiv (b, j) := by
      ext; simp [finSigmaFinEquiv_apply, finProdFinEquiv, mul_comm, add_comm]
    rw [hval, blockCirculantTargetMatrix_apply_finProdFinEquiv]
  rw [hslice]
  exact isGroupOrbitBlock_circulantTargetMatrix (hy b)

/-- Column reindexing by an equivalence `e : ι' ≃ ι` preserves `Matrix.nuclearNorm`, proved via
multiplication on the right by the transpose of the permutation matrix `P_e`. -/
theorem nuclearNorm_submatrix_id_equiv {α ι ι' : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (A : Matrix α ι ℝ) (e : ι' ≃ ι) :
    nuclearNorm (A.submatrix id e) = nuclearNorm A := by
  let P : Matrix ι' ι ℝ := Matrix.of fun k' k ↦ if e k' = k then 1 else 0
  have hP : Pᵀ * P = 1 := by
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm k₁)]
    · by_cases h : k₁ = k₂ <;> simp [h]
    · intro k' _ hk'
      have hne : e k' ≠ k₁ := fun h ↦ hk' (e.symm_apply_eq.mpr h.symm).symm
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hAP : A * Pᵀ = A.submatrix id e := by
    ext i k'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply,
      Matrix.submatrix_apply, id_eq]
    rw [Finset.sum_eq_single (e k')]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [← hAP]
  exact nuclearNorm_mul_transpose_of_transpose_mul_self hP A

/-- Column reindexing by an equivalence `e : ι' ≃ ι` leaves `A * Aᵀ` unchanged. -/
theorem submatrix_id_equiv_mul_transpose {α ι ι' : Type*} [Fintype ι] [Fintype ι']
    (A : Matrix α ι ℝ) (e : ι' ≃ ι) :
    (A.submatrix id e) * (A.submatrix id e)ᵀ = A * Aᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

end BlockCirculantTargets

/-! ### 2. Convexity of the Reduced Block-Circulant Optimization Problem -/

section ReducedConvexity

/-- The nuclear-norm sublevel set
`{z : Fin nBlk → Fin m → ℝ | nuclearNorm (blockCirculantTargetMatrix z) ≤ B}` is convex. -/
theorem convex_blockCirculantBall (nBlk m : ℕ) (B : ℝ) :
    Convex ℝ
      {z : Fin nBlk → Fin m → ℝ | nuclearNorm (blockCirculantTargetMatrix z) ≤ B} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
  have hlin : blockCirculantTargetMatrix (a • z₁ + b • z₂) =
      a • blockCirculantTargetMatrix z₁ + b • blockCirculantTargetMatrix z₂ := by
    ext i k; simp [blockCirculantTargetMatrix_def, circulantTargetMatrix_apply]
  rw [hlin]
  calc
    nuclearNorm (a • blockCirculantTargetMatrix z₁ + b • blockCirculantTargetMatrix z₂)
        ≤ nuclearNorm (a • blockCirculantTargetMatrix z₁) +
            nuclearNorm (b • blockCirculantTargetMatrix z₂) := nuclearNorm_add_le _ _
    _ = a * nuclearNorm (blockCirculantTargetMatrix z₁) +
          b * nuclearNorm (blockCirculantTargetMatrix z₂) := by
        rw [nuclearNorm_smul, nuclearNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * B + b * B :=
        add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)
    _ = B := by rw [← add_mul, hab, one_mul]

/-- The multi-block reduced cross-entropy objective
`z ↦ ∑ b : Fin nBlk, crossEntropyLoss (Finset.univ.softmax (z b)) (y b)` is convex on
`Set.univ` whenever every `y b` is a simplex weight. -/
theorem convexOn_sum_crossEntropyLoss_softmax {nBlk m : ℕ} {y : Fin nBlk → Fin m → ℝ}
    (hy : ∀ b : Fin nBlk, Finset.univ.IsSimplexWeightOn (y b)) :
    ConvexOn ℝ Set.univ
      (fun z : Fin nBlk → Fin m → ℝ ↦
        ∑ b : Fin nBlk, crossEntropyLoss (Finset.univ.softmax (z b)) (y b)) := by
  have hfun :
      (fun z : Fin nBlk → Fin m → ℝ ↦
        ∑ b : Fin nBlk, crossEntropyLoss (Finset.univ.softmax (z b)) (y b)) =
      ∑ b ∈ (Finset.univ : Finset (Fin nBlk)), fun z : Fin nBlk → Fin m → ℝ ↦
        crossEntropyLoss (Finset.univ.softmax (z b)) (y b) := by
    ext z; rw [Finset.sum_apply]
  rw [hfun]
  have hterm (b : Fin nBlk) :
      ConvexOn ℝ Set.univ (fun z : Fin nBlk → Fin m → ℝ ↦
        crossEntropyLoss (Finset.univ.softmax (z b)) (y b)) := by
    let L : (Fin nBlk → Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun z ↦ z b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (convexOn_crossEntropyLoss_softmax (hy b)).comp_linearMap L
  refine Finset.induction_on (Finset.univ : Finset (Fin nBlk))
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩ fun b s hbs ih ↦ ?_
  rw [Finset.sum_insert hbs]; exact (hterm b).add ih

end ReducedConvexity

/-! ### 3. Multi-Block Cyclic Symmetrization Helpers and Main Theorem -/

section MultiBlockCyclicTheorem

private lemma layerPeeledObj_blockCirculantTargetMatrix {nBlk m d : ℕ}
    {y z : Fin nBlk → Fin m → ℝ} {W : Matrix (Fin m) (Fin d) ℝ}
    {H : Matrix (Fin d) (Fin (nBlk * m)) ℝ} (hWH : W * H = blockCirculantTargetMatrix z) :
    layerPeeledObj (blockCirculantTargetMatrix y) W H =
      (m : ℝ) * ∑ b : Fin nBlk, crossEntropyLoss (Finset.univ.softmax (z b)) (y b) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [layerPeeledObj_def, crossEntropyLoss_def]
  · have _ : NeZero m := ⟨hm.ne'⟩
    rw [layerPeeledObj_def, hWH]
    simp_rw [softmaxCols_apply]
    have hcol_equiv (w : Fin nBlk → Fin m → ℝ) (k : Fin (nBlk * m)) :
        (fun i ↦ blockCirculantTargetMatrix w i k) =
          fun i ↦ circulantTargetMatrix (w (finProdFinEquiv.symm k).1) i
            (finProdFinEquiv.symm k).2 := by
      ext i; conv_lhs => rw [← finProdFinEquiv.apply_symm_apply k]
      rw [blockCirculantTargetMatrix_apply_finProdFinEquiv]
    rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin nBlk × Fin m ↦
        crossEntropyLoss (Finset.univ.softmax (fun i ↦ circulantTargetMatrix (z p.1) i p.2))
          (fun i ↦ circulantTargetMatrix (y p.1) i p.2))
      fun k ↦ by rw [hcol_equiv z k, hcol_equiv y k], Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hcol (j : Fin m) :
        crossEntropyLoss (Finset.univ.softmax (fun i ↦ circulantTargetMatrix (z b) i j))
          (fun i ↦ circulantTargetMatrix (y b) i j) =
          crossEntropyLoss (Finset.univ.softmax (z b)) (y b) := by
      simpa only [Function.comp_def, Equiv.subRight_apply, circulantTargetMatrix_apply] using
        crossEntropyLoss_softmax_comp_equiv (Equiv.subRight j) (z b) (y b)
    simp_rw [hcol, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma norm_mul_le_sqrt_mul {m d n : ℕ} {E_W E_H : ℝ}
    {W : Matrix (Fin m) (Fin d) ℝ} {H : Matrix (Fin d) (Fin n) ℝ}
    (hfeas : IsFeasiblePair E_W E_H W H) :
    ‖W‖ * ‖H‖ ≤ Real.sqrt (E_W * E_H) := by
  have hsq : (‖W‖ * ‖H‖) ^ 2 ≤ E_W * E_H := by
    rw [mul_pow]
    exact mul_le_mul hfeas.1 hfeas.2 (sq_nonneg _) (le_trans (sq_nonneg _) hfeas.1)
  exact Real.le_sqrt_of_sq_le hsq

private lemma blockCirculantAverage_submatrix_symm_eq {nBlk m : ℕ} [NeZero m]
    (Z : Matrix (Fin m) (Fin (nBlk * m)) ℝ) :
    let Zprod := Z.submatrix id finProdFinEquiv
    let zAlign : Fin nBlk → Fin m → Fin m → ℝ := fun b j i ↦ Zprod (i + j) (b, j)
    let q : Fin nBlk → Fin m → ℝ := fun b ↦ (m : ℝ)⁻¹ • ∑ j : Fin m, zAlign b j
    (blockCirculantAverage Zprod).submatrix id finProdFinEquiv.symm =
      blockCirculantTargetMatrix q := by
  intro Zprod zAlign q
  ext r k
  conv_lhs => rw [← finProdFinEquiv.apply_symm_apply k]
  conv_rhs => rw [← finProdFinEquiv.apply_symm_apply k]
  set p := finProdFinEquiv.symm k
  rw [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply,
    blockCirculantTargetMatrix_apply_finProdFinEquiv, circulantTargetMatrix_apply,
    blockCirculantAverage_apply]
  simp only [q, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.subLeft p.2) _ _ fun t ↦ ?_
  simp only [Equiv.subLeft_apply, zAlign]
  have h1 : (r - p.2) + (p.2 - t) = r - t := by abel
  rw [h1]

private lemma layerPeeledObj_eq_sum_ceSoftmaxFun_aligned {nBlk m d : ℕ} [NeZero m]
    (y : Fin nBlk → Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin (nBlk * m)) ℝ) :
    let Zprod := (W * H).submatrix id finProdFinEquiv
    let zAlign : Fin nBlk → Fin m → Fin m → ℝ := fun b j i ↦ Zprod (i + j) (b, j)
    layerPeeledObj (blockCirculantTargetMatrix y) W H =
      ∑ b : Fin nBlk, ∑ j : Fin m, ceSoftmaxFun (y b) (zAlign b j) := by
  intro Zprod zAlign
  rw [layerPeeledObj_def]; simp_rw [softmaxCols_apply]
  have hterm (k : Fin (nBlk * m)) :
      crossEntropyLoss (Finset.univ.softmax (fun i ↦ (W * H) i k))
        (fun i ↦ blockCirculantTargetMatrix y i k) =
        ceSoftmaxFun (y (finProdFinEquiv.symm k).1)
          (zAlign (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
    set p := finProdFinEquiv.symm k
    have hk : k = finProdFinEquiv p := (finProdFinEquiv.apply_symm_apply k).symm
    have hZ : (fun i ↦ (W * H) i k) = zAlign p.1 p.2 ∘ Equiv.subRight p.2 := by
      ext i; simp only [zAlign, Zprod, Function.comp_apply, Equiv.subRight_apply,
        Matrix.submatrix_apply, id_eq, sub_add_cancel, ← hk]
    have hY : (fun i ↦ blockCirculantTargetMatrix y i k) = y p.1 ∘ Equiv.subRight p.2 := by
      ext i; conv_lhs => rw [hk, blockCirculantTargetMatrix_apply_finProdFinEquiv]
      rw [circulantTargetMatrix_apply]; rfl
    rw [hZ, hY, crossEntropyLoss_softmax_comp_equiv, ceSoftmaxFun_def, crossEntropyLoss_def]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin nBlk × Fin m ↦
      ceSoftmaxFun (y p.1) (zAlign p.1 p.2)) hterm, Fintype.sum_prod_type]

private lemma blockCirculantSymm_bounds {nBlk m d : ℕ} [NeZero m]
    {y : Fin nBlk → Fin m → ℝ} (hy_simp : ∀ b : Fin nBlk, Finset.univ.IsSimplexWeightOn (y b))
    {E_W E_H : ℝ} {W : Matrix (Fin m) (Fin d) ℝ} {H : Matrix (Fin d) (Fin (nBlk * m)) ℝ}
    (hfeas : IsFeasiblePair E_W E_H W H) :
    let Zprod := (W * H).submatrix id finProdFinEquiv
    let zAlign : Fin nBlk → Fin m → Fin m → ℝ := fun b j i ↦ Zprod (i + j) (b, j)
    let q : Fin nBlk → Fin m → ℝ := fun b ↦ (m : ℝ)⁻¹ • ∑ j : Fin m, zAlign b j
    nuclearNorm (blockCirculantTargetMatrix q) ≤ Real.sqrt (E_W * E_H) ∧
      (m : ℝ) * ∑ b : Fin nBlk, crossEntropyLoss (Finset.univ.softmax (q b)) (y b) ≤
        layerPeeledObj (blockCirculantTargetMatrix y) W H := by
  intro Zprod zAlign q
  have hm : 0 < m := NeZero.pos m
  have hnn : nuclearNorm (blockCirculantTargetMatrix q) ≤ Real.sqrt (E_W * E_H) := by
    calc
      nuclearNorm (blockCirculantTargetMatrix q)
          = nuclearNorm ((blockCirculantAverage Zprod).submatrix id finProdFinEquiv.symm) := by
            rw [blockCirculantAverage_submatrix_symm_eq (W * H)]
      _ = nuclearNorm (blockCirculantAverage Zprod) := nuclearNorm_submatrix_id_equiv _ _
      _ ≤ nuclearNorm Zprod := nuclearNorm_blockCirculantAverage_le Zprod
      _ = nuclearNorm (W * H) := nuclearNorm_submatrix_id_equiv (W * H) finProdFinEquiv
      _ ≤ ‖W‖ * ‖H‖ := nuclearNorm_mul_le_frobenius W H
      _ ≤ Real.sqrt (E_W * E_H) := norm_mul_le_sqrt_mul hfeas
  refine ⟨hnn, ?_⟩
  rw [layerPeeledObj_eq_sum_ceSoftmaxFun_aligned y W H, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  change (m : ℝ) * ceSoftmaxFun (y b) (q b) ≤ ∑ j : Fin m, ceSoftmaxFun (y b) (zAlign b j)
  exact mul_ceSoftmaxFun_average_le_sum hm hm (hy_simp b).2 (zAlign b)

private lemma frobenius_sq_of_svd {p q r : ℕ} {A : Matrix (Fin p) (Fin q) ℝ}
    {U : Matrix (Fin p) (Fin r) ℝ} {V : Matrix (Fin q) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hA : A = U * Matrix.diagonal σ * Vᵀ) :
    ‖A‖ ^ 2 = ∑ i : Fin r, σ i ^ 2 := by
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_eq_trace_transpose_mul]
  calc (Aᵀ * A).trace
      = (V * Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal σ * Vᵀ).trace := by
        conv_lhs => rw [hA]
        simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    _ = (Vᵀ * (V * (Matrix.diagonal σ * Matrix.diagonal σ))).trace := by
        rw [hU, Matrix.mul_one, trace_mul_comm _ Vᵀ, Matrix.mul_assoc]
    _ = (Matrix.diagonal (fun i ↦ σ i * σ i)).trace := by
        rw [← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    _ = ∑ i : Fin r, σ i ^ 2 := by simp [Matrix.trace_diagonal, sq]

private lemma norm_submatrix_id_equiv {α ι ι' : Type*} [Fintype α] [Fintype ι] [Fintype ι']
    (A : Matrix α ι ℝ) (e : ι' ≃ ι) :
    ‖A.submatrix id e‖ = ‖A‖ := by
  have hsq : ‖A.submatrix id e‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
    exact Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg A), hsq]

private lemma mul_submatrix_id_equiv {m d n : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin n) ℝ) (e : Fin n ≃ Fin n) :
    W * (H.submatrix id e) = (W * H).submatrix id e := by
  ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]

private lemma isFeasiblePair_submatrix_id_equiv {m d n : ℕ} {E_W E_H : ℝ}
    {W : Matrix (Fin m) (Fin d) ℝ} {H : Matrix (Fin d) (Fin n) ℝ} (e : Fin n ≃ Fin n) :
    IsFeasiblePair E_W E_H W (H.submatrix id e) ↔ IsFeasiblePair E_W E_H W H := by
  simp only [isFeasiblePair_iff, norm_submatrix_id_equiv]

private lemma layerPeeledObj_submatrix_id_equiv {m d n : ℕ}
    (Y : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin n) ℝ) (e : Fin n ≃ Fin n) :
    layerPeeledObj (Y.submatrix id e) W H =
      layerPeeledObj Y W (H.submatrix id e.symm) := by
  rw [layerPeeledObj_def, layerPeeledObj_def, mul_submatrix_id_equiv]
  refine Fintype.sum_equiv e _ _ fun j ↦ ?_
  simp only [softmaxCols_apply, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]

private lemma isGlobalMinimizer_submatrix_id_equiv {m d n : ℕ}
    (Y : Matrix (Fin m) (Fin n) ℝ) (E_W E_H : ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ) (e : Fin n ≃ Fin n) :
    IsGlobalMinimizer (Y.submatrix id e) E_W E_H W H ↔
      IsGlobalMinimizer Y E_W E_H W (H.submatrix id e.symm) := by
  rw [isGlobalMinimizer_iff, isGlobalMinimizer_iff, isFeasiblePair_submatrix_id_equiv]
  refine and_congr_right fun _ ↦ ⟨fun h W' H' hfeas' ↦ ?_, fun h W' H' hfeas' ↦ ?_⟩
  · have hle := h W' (H'.submatrix id e) ((isFeasiblePair_submatrix_id_equiv e).mpr hfeas')
    rw [layerPeeledObj_submatrix_id_equiv, layerPeeledObj_submatrix_id_equiv] at hle
    simpa [Matrix.submatrix_submatrix] using hle
  · have hle :=
      h W' (H'.submatrix id e.symm) ((isFeasiblePair_submatrix_id_equiv e.symm).mpr hfeas')
    rw [← layerPeeledObj_submatrix_id_equiv, ← layerPeeledObj_submatrix_id_equiv Y W' H' e] at hle
    exact hle

private lemma hasActiveConstraints_submatrix_id_equiv {m d n : ℕ}
    (Y : Matrix (Fin m) (Fin n) ℝ) (E_W E_H : ℝ) (e : Fin n ≃ Fin n) :
    HasActiveConstraints (Y.submatrix id e) E_W E_H d ↔
      HasActiveConstraints Y E_W E_H d := by
  simp only [hasActiveConstraints_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h W H hmin ↦ ?_, fun h W H hmin ↦ ?_⟩
  · have hmin' : IsGlobalMinimizer (Y.submatrix id e) E_W E_H W (H.submatrix id e) := by
      rw [isGlobalMinimizer_submatrix_id_equiv]
      simpa [Matrix.submatrix_submatrix] using hmin
    simpa [norm_submatrix_id_equiv] using h W (H.submatrix id e) hmin'
  · rw [isGlobalMinimizer_submatrix_id_equiv] at hmin
    simpa [norm_submatrix_id_equiv] using h W (H.submatrix id e.symm) hmin

/-- **Optimal Embeddings for Multi-Block Cyclic-Shift Groups** (`\label{thm:multi_block_cyclic}`):
in `\label{thm:multi_block_cyclic}` (`main.tex:1054-1071`, proved at `main.tex:1325-1365`), each
cyclic block $Y_i$ is indexed in canonical cyclic-shift order
$(Y_i)_{:,j} = \Pi^{j-1} \boldsymbol{y}_i$ (`blockCirculantTargetMatrix y`; see
`optimal_embeddings_multi_block_cyclic_permuted` for arbitrary column permutations). If `y` is a
family of `nBlk` simplex distributions on `Fin m` with at least one nonuniform block, `m ≤ d`,
and `HasActiveConstraints` holds for `blockCirculantTargetMatrix y`, then at any global
minimizer `(WStar, HStar)` the logit matrix `ZStar = WStar * HStar` is block-circulant with
generating vectors `zStar` solving the reduced convex problem over the block-circulant nuclear-norm
ball, `WStar * WStarᵀ = √(E_W / E_H) • CFC.sqrt (ZStar * ZStarᵀ)`, and
`CFC.sqrt (ZStar * ZStarᵀ)` is circulant. -/
theorem optimal_embeddings_multi_block_cyclic {nBlk m d : ℕ} {y : Fin nBlk → Fin m → ℝ}
    (hy_simp : ∀ b : Fin nBlk, Finset.univ.IsSimplexWeightOn (y b))
    (hy_ne : ∃ b : Fin nBlk, IsNonuniformDist (y b)) (hmd : m ≤ d) {E_W E_H : ℝ}
    (hact : HasActiveConstraints (blockCirculantTargetMatrix y) E_W E_H d)
    {WStar : Matrix (Fin m) (Fin d) ℝ} {HStar : Matrix (Fin d) (Fin (nBlk * m)) ℝ}
    (hmin : IsGlobalMinimizer (blockCirculantTargetMatrix y) E_W E_H WStar HStar) :
    let ZStar := WStar * HStar
    ∃ zStar : Fin nBlk → Fin m → ℝ,
      ZStar = blockCirculantTargetMatrix zStar ∧
      (nuclearNorm (blockCirculantTargetMatrix zStar) ≤ Real.sqrt (E_W * E_H) ∧
        ∀ z : Fin nBlk → Fin m → ℝ,
          nuclearNorm (blockCirculantTargetMatrix z) ≤ Real.sqrt (E_W * E_H) →
            (∑ b : Fin nBlk, crossEntropyLoss (Finset.univ.softmax (zStar b)) (y b)) ≤
              ∑ b : Fin nBlk, crossEntropyLoss (Finset.univ.softmax (z b)) (y b)) ∧
      WStar * WStarᵀ = Real.sqrt (E_W / E_H) • CFC.sqrt (ZStar * ZStarᵀ) ∧
      IsCirculantMatrix (CFC.sqrt (ZStar * ZStarᵀ)) := by
  classical
  intro ZStar
  obtain ⟨b₀, hb₀⟩ := hy_ne
  have hnBlk : 0 < nBlk := b₀.pos
  have hm2 : 2 ≤ m := two_le_of_isNonuniformDist hb₀
  have hm : 0 < m := Nat.lt_of_lt_of_le (by omega) hm2
  have _ : NeZero m := ⟨hm.ne'⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨hEW, hEH, hact_eq⟩ := hasActiveConstraints_iff.mp hact
  let Y := blockCirculantTargetMatrix y
  let Zprod : Matrix (Fin m) (Fin nBlk × Fin m) ℝ := ZStar.submatrix id finProdFinEquiv
  let zAlign : Fin nBlk → Fin m → Fin m → ℝ := fun b j i ↦ Zprod (i + j) (b, j)
  let q : Fin nBlk → Fin m → ℝ := fun b ↦ (m : ℝ)⁻¹ • ∑ j : Fin m, zAlign b j
  obtain ⟨hq_nn, hq_le⟩ := blockCirculantSymm_bounds hy_simp hmin.1
  obtain ⟨Wtilde, Htilde, hfeas_tilde, hWH_tilde⟩ :=
    exists_feasiblePair_of_nuclearNorm_le_of_le_rows (blockCirculantTargetMatrix q) hmd hEW hEH
      hq_nn
  have heq_obj :
      ∑ b : Fin nBlk, (m : ℝ) * ceSoftmaxFun (y b) (q b) =
        ∑ b : Fin nBlk, ∑ j : Fin m, ceSoftmaxFun (y b) (zAlign b j) := by
    have hge := hmin.2 Wtilde Htilde hfeas_tilde
    have h1 : layerPeeledObj Y WStar HStar =
        ∑ b : Fin nBlk, ∑ j : Fin m, ceSoftmaxFun (y b) (zAlign b j) :=
      layerPeeledObj_eq_sum_ceSoftmaxFun_aligned y WStar HStar
    have h2 : layerPeeledObj Y Wtilde Htilde =
        ∑ b : Fin nBlk, (m : ℝ) * ceSoftmaxFun (y b) (q b) := by
      rw [layerPeeledObj_blockCirculantTargetMatrix hWH_tilde, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [ceSoftmaxFun_def, crossEntropyLoss_def]
    have hle : ∑ b : Fin nBlk, (m : ℝ) * ceSoftmaxFun (y b) (q b) ≤
        ∑ b : Fin nBlk, ∑ j : Fin m, ceSoftmaxFun (y b) (zAlign b j) := by
      rw [← Finset.mul_sum]
      have hq' : (m : ℝ) * ∑ b : Fin nBlk, ceSoftmaxFun (y b) (q b) ≤
          layerPeeledObj Y WStar HStar := by
        simpa only [ceSoftmaxFun_def, crossEntropyLoss_def] using hq_le
      exact hq'.trans_eq h1
    linarith
  have hblk_eq (b : Fin nBlk) :
      ∑ j : Fin m, ceSoftmaxFun (y b) (zAlign b j) =
        (m : ℝ) * ceSoftmaxFun (y b) ((m : ℝ)⁻¹ • ∑ j : Fin m, zAlign b j) := by
    have hdiff_nn : ∀ b' ∈ (Finset.univ : Finset (Fin nBlk)),
        0 ≤ (∑ j : Fin m, ceSoftmaxFun (y b') (zAlign b' j)) -
          (m : ℝ) * ceSoftmaxFun (y b') (q b') :=
      fun b' _ ↦ sub_nonneg.mpr (mul_ceSoftmaxFun_average_le_sum hm hm (hy_simp b').2 (zAlign b'))
    have hsum_zero :
        ∑ b' : Fin nBlk, ((∑ j : Fin m, ceSoftmaxFun (y b') (zAlign b' j)) -
          (m : ℝ) * ceSoftmaxFun (y b') (q b')) = 0 := by
      rw [Finset.sum_sub_distrib, heq_obj, sub_self]
    exact sub_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hsum_zero b (Finset.mem_univ b))
  have hdecomp : ∀ b : Fin nBlk, ∃ z₀ ∈ zeroSumSubspace m,
      ∀ j : Fin m, ∃ β : ℝ, zAlign b j = z₀ + fun _ ↦ β :=
    fun b ↦ eq_add_const_of_sum_ceSoftmaxFun_eq hm hm (hy_simp b).2 (zAlign b) (hblk_eq b)
  choose z₀ hz₀_mem hz₀_shift using hdecomp
  choose β hβ using hz₀_shift
  let NStar : Matrix (Fin m) (Fin (nBlk * m)) ℝ := blockCirculantTargetMatrix z₀
  let βVec : Fin (nBlk * m) → ℝ :=
    fun k ↦ β (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have hZStar_split : ZStar = NStar + Matrix.vecMulVec (fun _ ↦ 1) βVec := by
    ext i k
    obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    have hi : ZStar i (finProdFinEquiv (b, j)) = zAlign b j (i - j) := by
      simp only [zAlign, Zprod, Matrix.submatrix_apply, id_eq, sub_add_cancel]
    rw [Matrix.add_apply, Matrix.vecMulVec_apply, one_mul, hi, hβ b j]
    have hβ_eq : βVec (finProdFinEquiv (b, j)) = β b j := by
      simp only [βVec, finProdFinEquiv.symm_apply_apply]
    rw [hβ_eq]
    simp [NStar, circulantTargetMatrix_apply]
  have hN_col_sum : ∀ k : Fin (nBlk * m), ∑ i : Fin m, NStar i k = 0 := fun k ↦ by
    obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    have hcol : ∑ i : Fin m, NStar i (finProdFinEquiv (b, j)) = ∑ i : Fin m, z₀ b (i - j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [NStar, circulantTargetMatrix_apply]
    rw [hcol]
    exact (Fintype.sum_equiv (Equiv.subRight j) (fun i ↦ z₀ b (i - j))
      (fun i ↦ z₀ b i) fun _ ↦ rfl).trans ((mem_zeroSumSubspace_iff).mp (hz₀_mem b))
  have hβ_zero : βVec = 0 := by
    by_contra hβ_ne
    have hlt_nn : nuclearNorm NStar < nuclearNorm ZStar := by
      rw [hZStar_split]
      exact nuclearNorm_lt_nuclearNorm_add_const_vecMulVec hm hN_col_sum hβ_ne
    have hZStar_nn : nuclearNorm ZStar ≤ Real.sqrt (E_W * E_H) :=
      (nuclearNorm_mul_le_frobenius WStar HStar).trans (norm_mul_le_sqrt_mul hmin.1)
    have hN_rank : NStar.rank ≤ d :=
      le_trans (by simpa using NStar.rank_le_card_height) hmd
    obtain ⟨W', H', hWH', hW'_lt, hH'_lt⟩ :=
      exists_feasiblePair_of_nuclearNorm_lt NStar hN_rank hEW hEH (hlt_nn.trans_le hZStar_nn)
    have hobj' : layerPeeledObj Y W' H' = layerPeeledObj Y WStar HStar := by
      rw [layerPeeledObj_def, layerPeeledObj_def, hWH']
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcol : (fun i ↦ ZStar i k) = fun i ↦ NStar i k + βVec k := by
        ext i; rw [hZStar_split, Matrix.add_apply, Matrix.vecMulVec_apply, one_mul]
      simp only [softmaxCols_apply]; rw [hcol, crossEntropyLoss_softmax_add_const]
    have hmin' : IsGlobalMinimizer Y E_W E_H W' H' :=
      ⟨⟨hW'_lt.le, hH'_lt.le⟩, fun W'' H'' h'' ↦ hobj'.symm ▸ hmin.2 W'' H'' h''⟩
    linarith [(hact_eq W' H' hmin').1]
  have hZStar_eq : ZStar = blockCirculantTargetMatrix z₀ := by
    rw [hZStar_split, hβ_zero]; ext i k; simp [NStar]
  have hZStar_nn : nuclearNorm (blockCirculantTargetMatrix z₀) ≤ Real.sqrt (E_W * E_H) := by
    rw [← hZStar_eq]
    exact (nuclearNorm_mul_le_frobenius WStar HStar).trans (norm_mul_le_sqrt_mul hmin.1)
  have hred_min : ∀ z : Fin nBlk → Fin m → ℝ,
      nuclearNorm (blockCirculantTargetMatrix z) ≤ Real.sqrt (E_W * E_H) →
        (∑ b : Fin nBlk, crossEntropyLoss (Finset.univ.softmax (z₀ b)) (y b)) ≤
          ∑ b : Fin nBlk, crossEntropyLoss (Finset.univ.softmax (z b)) (y b) := by
    intro z hz
    obtain ⟨Wz, Hz, hfeas_z, hWHz⟩ :=
      exists_feasiblePair_of_nuclearNorm_le_of_le_rows (blockCirculantTargetMatrix z) hmd hEW hEH hz
    have hle_obj := hmin.2 Wz Hz hfeas_z
    rw [layerPeeledObj_blockCirculantTargetMatrix hZStar_eq,
      layerPeeledObj_blockCirculantTargetMatrix hWHz] at hle_obj
    exact le_of_mul_le_mul_left hle_obj hm_pos
  obtain ⟨hW_sat, hH_sat⟩ := hact_eq WStar HStar hmin
  have hW_ne : WStar ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hW_sat; linarith
  have hH_ne : HStar ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hH_sat; linarith
  have hnn_eq : nuclearNorm ZStar = ‖WStar‖ * ‖HStar‖ := by
    refine le_antisymm (nuclearNorm_mul_le_frobenius WStar HStar) ?_
    by_contra hlt; push Not at hlt
    have hprod_eq : ‖WStar‖ * ‖HStar‖ = Real.sqrt (E_W * E_H) := by
      have hW_sqrt : ‖WStar‖ = Real.sqrt E_W := by rw [← hW_sat, Real.sqrt_sq (norm_nonneg _)]
      have hH_sqrt : ‖HStar‖ = Real.sqrt E_H := by rw [← hH_sat, Real.sqrt_sq (norm_nonneg _)]
      rw [hW_sqrt, hH_sqrt, ← Real.sqrt_mul hEW.le]
    have hZ_rank : ZStar.rank ≤ d := le_trans (by simpa using ZStar.rank_le_card_height) hmd
    obtain ⟨W', H', hWH', hW'_lt, hH'_lt⟩ :=
      exists_feasiblePair_of_nuclearNorm_lt ZStar hZ_rank hEW hEH (hprod_eq ▸ hlt)
    have hmin' : IsGlobalMinimizer Y E_W E_H W' H' :=
      ⟨⟨hW'_lt.le, hH'_lt.le⟩, fun W'' H'' h'' ↦ by
        rw [layerPeeledObj_eq_of_mul_eq Y hWH']; exact hmin.2 W'' H'' h''⟩
    linarith [(hact_eq W' H' hmin').1]
  obtain ⟨U₀, V₀, Q, σW, σH, k, hk, hU₀, hV₀, hQ, hσH, hσW, hW_svd, hH_svd, hWH_svd⟩ :=
    exists_compactSVD_of_nuclearNorm_mul_eq_frobenius hW_ne hH_ne hnn_eq
  have hk_eq : k = Real.sqrt (E_W / E_H) := by
    have hW_tr := frobenius_sq_of_svd hU₀ hQ hW_svd
    have hH_tr := frobenius_sq_of_svd hQ hV₀ hH_svd
    have hW_kH : ‖WStar‖ ^ 2 = k ^ 2 * ‖HStar‖ ^ 2 := by
      rw [hW_tr, hH_tr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hσW i, mul_pow]
    rw [hW_sat, hH_sat] at hW_kH
    have hk_sq : k ^ 2 = E_W / E_H := (eq_div_iff hEH.ne').mpr hW_kH.symm
    rw [← hk_sq, Real.sqrt_sq hk.le]
  have hWWt : WStar * WStarᵀ = k • (U₀ * Matrix.diagonal (fun i ↦ σW i * σH i) * U₀ᵀ) := by
    have hdiag : Matrix.diagonal (fun i ↦ σW i * σW i) =
        k • Matrix.diagonal (fun i ↦ σW i * σH i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, hσW i]; ring
      · simp [hij]
    calc WStar * WStarᵀ
        = U₀ * (Matrix.diagonal σW * (Qᵀ * Q) * Matrix.diagonal σW) * U₀ᵀ := by
          conv_lhs => rw [hW_svd]
          simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
      _ = U₀ * Matrix.diagonal (fun i ↦ σW i * σW i) * U₀ᵀ := by
          rw [hQ, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = k • (U₀ * Matrix.diagonal (fun i ↦ σW i * σH i) * U₀ᵀ) := by
          rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
  let Vprod : Matrix (Fin nBlk × Fin m) (Fin (WStar * HStar).rank) ℝ :=
    V₀.submatrix finProdFinEquiv id
  have hVprod : Vprodᵀ * Vprod = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Vprod, Matrix.submatrix_apply, id_eq]
    rw [Fintype.sum_equiv finProdFinEquiv _ (fun r ↦ V₀ r i * V₀ r j) fun _ ↦ rfl]
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hV₀ i) j
  have hZprod : Zprod = U₀ * Matrix.diagonal (fun i ↦ σW i * σH i) * Vprodᵀ := by
    ext r p
    change (WStar * HStar) r (finProdFinEquiv p) =
      (U₀ * Matrix.diagonal (fun i ↦ σW i * σH i) * Vprodᵀ) r p
    conv_lhs => rw [hWH_svd]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Vprod, Matrix.submatrix_apply, id_eq]
  have hblk : ∀ b : Fin nBlk, ∃ a, (fun r c ↦ Zprod r (b, c)) = Matrix.circulant a :=
    fun b ↦ ⟨z₀ b, by
      ext r c; simp only [Zprod, Matrix.submatrix_apply, id_eq, hZStar_eq,
        blockCirculantTargetMatrix_apply_finProdFinEquiv, circulantTargetMatrix_def]⟩
  have hσ_nn : ∀ i, 0 ≤ σW i * σH i := fun i ↦ by
    rw [hσW i]; exact mul_nonneg (mul_nonneg hk.le (hσH i).le) (hσH i).le
  obtain ⟨hU_sqrt, b_circ, hb_circ⟩ := svd_factor_symmetry_block hblk hU₀ hVprod hσ_nn hZprod
  rw [submatrix_id_equiv_mul_transpose ZStar finProdFinEquiv] at hU_sqrt hb_circ
  refine ⟨z₀, hZStar_eq, ⟨hZStar_nn, hred_min⟩, ?_, b_circ, hb_circ⟩
  rw [hWWt, hk_eq, hU_sqrt]

/-- **Column-permuted multi-block cyclic-shift corollary** (`\label{thm:multi_block_cyclic}`):
for an arbitrary column permutation `e : Fin (nBlk * m) ≃ Fin (nBlk * m)` of
`blockCirculantTargetMatrix y` (for instance, permuting columns within each cyclic block), any
global minimizer `(WStar, HStar)` for `(blockCirculantTargetMatrix y).submatrix id e` satisfies
`WStar * HStar = (blockCirculantTargetMatrix zStar).submatrix id e` where `zStar` solves the same
reduced convex problem, `WStar * WStarᵀ = √(E_W / E_H) • CFC.sqrt (ZStar * ZStarᵀ)`, and
`CFC.sqrt (ZStar * ZStarᵀ)` is circulant. -/
theorem optimal_embeddings_multi_block_cyclic_permuted {nBlk m d : ℕ}
    {y : Fin nBlk → Fin m → ℝ} (e : Fin (nBlk * m) ≃ Fin (nBlk * m))
    (hy_simp : ∀ b : Fin nBlk, Finset.univ.IsSimplexWeightOn (y b))
    (hy_ne : ∃ b : Fin nBlk, IsNonuniformDist (y b)) (hmd : m ≤ d) {E_W E_H : ℝ}
    (hact : HasActiveConstraints ((blockCirculantTargetMatrix y).submatrix id e) E_W E_H d)
    {WStar : Matrix (Fin m) (Fin d) ℝ} {HStar : Matrix (Fin d) (Fin (nBlk * m)) ℝ}
    (hmin : IsGlobalMinimizer ((blockCirculantTargetMatrix y).submatrix id e)
      E_W E_H WStar HStar) :
    let ZStar := WStar * HStar
    ∃ zStar : Fin nBlk → Fin m → ℝ,
      ZStar = (blockCirculantTargetMatrix zStar).submatrix id e ∧
      (nuclearNorm (blockCirculantTargetMatrix zStar) ≤ Real.sqrt (E_W * E_H) ∧
        ∀ z : Fin nBlk → Fin m → ℝ,
          nuclearNorm (blockCirculantTargetMatrix z) ≤ Real.sqrt (E_W * E_H) →
            (∑ b : Fin nBlk, crossEntropyLoss (Finset.univ.softmax (zStar b)) (y b)) ≤
              ∑ b : Fin nBlk, crossEntropyLoss (Finset.univ.softmax (z b)) (y b)) ∧
      WStar * WStarᵀ = Real.sqrt (E_W / E_H) • CFC.sqrt (ZStar * ZStarᵀ) ∧
      IsCirculantMatrix (CFC.sqrt (ZStar * ZStarᵀ)) := by
  intro ZStar
  have hact₀ : HasActiveConstraints (blockCirculantTargetMatrix y) E_W E_H d :=
    (hasActiveConstraints_submatrix_id_equiv (blockCirculantTargetMatrix y) E_W E_H e).mp hact
  have hmin₀ : IsGlobalMinimizer (blockCirculantTargetMatrix y) E_W E_H
      WStar (HStar.submatrix id e.symm) :=
    (isGlobalMinimizer_submatrix_id_equiv (blockCirculantTargetMatrix y)
      E_W E_H WStar HStar e).mp hmin
  obtain ⟨zStar, hZ₀, hred, hWWt, hcirc⟩ :=
    optimal_embeddings_multi_block_cyclic hy_simp hy_ne hmd hact₀ hmin₀
  have hZ_sub : ZStar.submatrix id e.symm = blockCirculantTargetMatrix zStar := by
    rw [← mul_submatrix_id_equiv]; exact hZ₀
  have hZ_eq : ZStar = (blockCirculantTargetMatrix zStar).submatrix id e := by
    have h := congrArg (fun M ↦ M.submatrix id e) hZ_sub
    simpa [Matrix.submatrix_submatrix] using h
  have hZZt : (WStar * (HStar.submatrix id e.symm)) * (WStar * (HStar.submatrix id e.symm))ᵀ =
      ZStar * ZStarᵀ := by
    rw [mul_submatrix_id_equiv]
    exact submatrix_id_equiv_mul_transpose ZStar e.symm
  rw [hZZt] at hWWt hcirc
  exact ⟨zStar, hZ_eq, hred, hWWt, hcirc⟩

/-- **Converse / reduction attainment (`\label{thm:multi_block_cyclic}`)**: any solution `zStar`
to the reduced convex problem over `{z | nuclearNorm (blockCirculantTargetMatrix z) ≤ √(E_W E_H)}`
lifts via balanced SVD factorization to a global minimizer `(WStar, HStar)` of the original
nonconvex problem with `WStar * HStar = blockCirculantTargetMatrix zStar`. -/
theorem exists_isGlobalMinimizer_multiBlockCyclic_of_reduced {nBlk m d : ℕ}
    {y : Fin nBlk → Fin m → ℝ} (hy_simp : ∀ b : Fin nBlk, Finset.univ.IsSimplexWeightOn (y b))
    (hmd : m ≤ d) {E_W E_H : ℝ} (hEW : 0 < E_W) (hEH : 0 < E_H)
    {zStar : Fin nBlk → Fin m → ℝ}
    (hz_norm : nuclearNorm (blockCirculantTargetMatrix zStar) ≤ Real.sqrt (E_W * E_H))
    (hz_min : ∀ z : Fin nBlk → Fin m → ℝ,
      nuclearNorm (blockCirculantTargetMatrix z) ≤ Real.sqrt (E_W * E_H) →
        (∑ b : Fin nBlk, crossEntropyLoss (Finset.univ.softmax (zStar b)) (y b)) ≤
          ∑ b : Fin nBlk, crossEntropyLoss (Finset.univ.softmax (z b)) (y b)) :
    ∃ (WStar : Matrix (Fin m) (Fin d) ℝ) (HStar : Matrix (Fin d) (Fin (nBlk * m)) ℝ),
      IsGlobalMinimizer (blockCirculantTargetMatrix y) E_W E_H WStar HStar ∧
        WStar * HStar = blockCirculantTargetMatrix zStar := by
  obtain ⟨WStar, HStar, hfeas, hWH⟩ :=
    exists_feasiblePair_of_nuclearNorm_le_of_le_rows (blockCirculantTargetMatrix zStar) hmd hEW hEH
      hz_norm
  refine ⟨WStar, HStar, ⟨hfeas, fun W' H' hfeas' ↦ ?_⟩, hWH⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [layerPeeledObj_def, crossEntropyLoss_def]
  · have _ : NeZero m := ⟨hm.ne'⟩
    obtain ⟨hq'_nn, hq'_le⟩ := blockCirculantSymm_bounds hy_simp hfeas'
    let Zprod' := (W' * H').submatrix id finProdFinEquiv
    let q' : Fin nBlk → Fin m → ℝ := fun b ↦ (m : ℝ)⁻¹ • ∑ j : Fin m, fun i ↦ Zprod' (i + j) (b, j)
    have hmul :
        (m : ℝ) * ∑ b : Fin nBlk, crossEntropyLoss (Finset.univ.softmax (zStar b)) (y b) ≤
          (m : ℝ) * ∑ b : Fin nBlk, crossEntropyLoss (Finset.univ.softmax (q' b)) (y b) :=
      mul_le_mul_of_nonneg_left (hz_min q' hq'_nn) (Nat.cast_nonneg m)
    rw [← layerPeeledObj_blockCirculantTargetMatrix hWH] at hmul
    exact hmul.trans hq'_le

end MultiBlockCyclicTheorem

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete 2-block `m = 2, d = 2` non-vacuity witness satisfying all hypotheses of
`optimal_embeddings_multi_block_cyclic`: Block 0 is the one-hot distribution `(1, 0)` and
Block 1 is the uniform distribution `(1/2, 1/2)`. -/
theorem multiBlockCyclic_witness :
    let y : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![(1 : ℝ) / 2, 1 / 2] ]
    HasActiveConstraints (blockCirculantTargetMatrix y) 1 1 2 ∧
      ∃ (WStar : Matrix (Fin 2) (Fin 2) ℝ) (HStar : Matrix (Fin 2) (Fin (2 * 2)) ℝ),
        IsGlobalMinimizer (blockCirculantTargetMatrix y) 1 1 WStar HStar ∧
          let ZStar := WStar * HStar
          ∃ zStar : Fin 2 → Fin 2 → ℝ,
            ZStar = blockCirculantTargetMatrix zStar ∧
              WStar * WStarᵀ = Real.sqrt (1 / 1) • CFC.sqrt (ZStar * ZStarᵀ) ∧
              IsCirculantMatrix (CFC.sqrt (ZStar * ZStarᵀ)) := by
  intro y
  have hy_simp : ∀ b : Fin 2, Finset.univ.IsSimplexWeightOn (y b) := fun b ↦ by
    fin_cases b <;> refine ⟨fun i _ ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [y]
    · simp [y, Fin.sum_univ_two]
    · fin_cases i <;> norm_num [y]
    · simp [y, Fin.sum_univ_two]; norm_num
  have hy_ne : ∃ b : Fin 2, IsNonuniformDist (y b) := ⟨0, hy_simp 0, 0, 1, by norm_num [y]⟩
  have hY_col : ∀ k : Fin (2 * 2),
      Finset.univ.IsSimplexWeightOn (fun i ↦ blockCirculantTargetMatrix y i k) := fun k ↦ by
    have hk := (finProdFinEquiv.apply_symm_apply k).symm
    set p := finProdFinEquiv.symm k
    have hcol : (fun i ↦ blockCirculantTargetMatrix y i k) = fun i ↦ y p.1 (i - p.2) := by
      ext i
      conv_lhs => rw [hk, blockCirculantTargetMatrix_apply_finProdFinEquiv]
      rfl
    rw [hcol]
    refine ⟨fun i _ ↦ (hy_simp p.1).1 _ (Finset.mem_univ _), ?_⟩
    exact (Fintype.sum_equiv (Equiv.subRight p.2) (fun i ↦ y p.1 (i - p.2))
      (y p.1) fun _ ↦ rfl).trans (hy_simp p.1).2
  have hnr : IsNonRealizable (blockCirculantTargetMatrix y) 1 1 2 :=
    isNonRealizable_of_exists_entry_le_zero
      ⟨1, finProdFinEquiv (0, 0), by
        rw [blockCirculantTargetMatrix_apply_finProdFinEquiv, circulantTargetMatrix_apply]
        norm_num [y]⟩ 1 1 2
  have hact : HasActiveConstraints (blockCirculantTargetMatrix y) 1 1 2 :=
    hasActiveConstraints_of_isNonRealizable le_rfl hY_col zero_lt_one zero_lt_one hnr
  obtain ⟨WStar, HStar, hmin⟩ :=
    exists_isGlobalMinimizer 2 (blockCirculantTargetMatrix y) zero_le_one zero_le_one
  obtain ⟨zStar, hZ, -, hWWt, hcirc⟩ :=
    optimal_embeddings_multi_block_cyclic hy_simp hy_ne le_rfl hact hmin
  exact ⟨hact, WStar, HStar, hmin, zStar, hZ, hWWt, hcirc⟩

end Witness

end Papers.arxiv_2605_12756
