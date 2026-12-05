module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Zeyu Bian, Kaiyue Wen, Beining Wu,
   Siyu Chen, Tianhao Wang, Zhiyuan Li, "Towards Understanding Momentum Acceleration in
   River-Valley Loss Landscape", arXiv:2609.30957 (v1), https://arxiv.org/abs/2609.30957.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2609_30957.MatrixStability
public import Papers.arxiv_2609_30957.RiverGeometry
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# $2d \times 2d$ Sharp-Direction Lyapunov Operators

This module provides the $2d \times 2d$ orthogonal basis matrices $\boldsymbol{O}$,
$\boldsymbol{V}(w)$, block-diagonal Lyapunov matrix $\boldsymbol{P}(w)$, ambient Lyapunov weight
$\widetilde{\boldsymbol{P}}(w)$, and transition matrix $\boldsymbol{T}(w)$ used in
`lem: sharp direction` (`tex/appendix/momentum_lemmas.tex:832-1096`).
-/

public section

namespace Papers.arxiv_2609_30957

open Filter Matrix Metric Set
open scoped ContDiff Matrix.Norms.L2Operator RealInnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Stacked $2d$-Dimensional Vectors and Matrices -/

/-- Canonical equivalence `Fin (2 * d) ≃ Fin d ⊕ Fin d` splitting a `2d`-vector into top and
bottom `d`-blocks. -/
def finTwoMulEquivSum (d : ℕ) : Fin (2 * d) ≃ Fin d ⊕ Fin d :=
  (finCongr (two_mul d)).trans finSumFinEquiv.symm

/-- Canonical equivalence `Fin (2 * d) ≃ Fin d × Fin 2` grouping coordinates into `d` pairs. -/
def finTwoMulEquivProd (d : ℕ) : Fin (2 * d) ≃ Fin d × Fin 2 :=
  (finProdFinEquiv.trans (finCongr (mul_comm d 2))).symm

/-- Equivalence `Fin d ⊕ Fin d ≃ Fin d × Fin 2` reordering top/bottom blocks into `2 × 2`
coordinate pairs. -/
def sumEquivProd (d : ℕ) : Fin d ⊕ Fin d ≃ Fin d × Fin 2 where
  toFun s := match s with | Sum.inl i => (i, 0) | Sum.inr i => (i, 1)
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv s := by cases s <;> simp
  right_inv p := by rcases p with ⟨i, a⟩; fin_cases a <;> rfl

/-- Stack two vectors `x, y : EuclideanSpace ℝ (Fin d)` into `EuclideanSpace ℝ (Fin (2 * d))`. -/
noncomputable def stackVec {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (2 * d)) :=
  WithLp.toLp 2 (fun i : Fin (2 * d) ↦ Sum.elim x y (finTwoMulEquivSum d i))

theorem stackVec_def {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    stackVec x y =
      WithLp.toLp 2 (fun i : Fin (2 * d) ↦ Sum.elim x y (finTwoMulEquivSum d i)) := by
  rfl

@[simp]
theorem stackVec_apply {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (i : Fin (2 * d)) :
    stackVec x y i = Sum.elim x y (finTwoMulEquivSum d i) := by
  rfl

/-- Extract the top `d` coordinates of `z : EuclideanSpace ℝ (Fin (2 * d))`. -/
noncomputable def unstackTop {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 * d))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ z ((finTwoMulEquivSum d).symm (Sum.inl i)))

/-- Extract the bottom `d` coordinates of `z : EuclideanSpace ℝ (Fin (2 * d))`. -/
noncomputable def unstackBot {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 * d))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ z ((finTwoMulEquivSum d).symm (Sum.inr i)))

@[simp]
theorem stackVec_unstack {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 * d))) :
    stackVec (unstackTop z) (unstackBot z) = z := by
  ext i
  simp only [stackVec, unstackTop, unstackBot, WithLp.ofLp_toLp]
  cases h : finTwoMulEquivSum d i with
  | inl j => rw [Sum.elim_inl, ← h, Equiv.symm_apply_apply]
  | inr j => rw [Sum.elim_inr, ← h, Equiv.symm_apply_apply]

@[simp]
theorem unstackTop_stackVec {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    unstackTop (stackVec x y) = x := by
  ext i; simp [stackVec, unstackTop]

@[simp]
theorem unstackBot_stackVec {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    unstackBot (stackVec x y) = y := by
  ext i; simp [stackVec, unstackBot]

theorem norm_stackVec_sq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ‖stackVec x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp only [stackVec, WithLp.ofLp_toLp]
  rw [(finTwoMulEquivSum d).sum_comp (fun s ↦ Sum.elim x y s ^ 2), Fintype.sum_sum_type]
  simp

theorem norm_unstack_le {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 * d))) :
    ‖unstackTop z‖ ≤ ‖z‖ ∧ ‖unstackBot z‖ ≤ ‖z‖ := by
  have hsq : ‖z‖ ^ 2 = ‖unstackTop z‖ ^ 2 + ‖unstackBot z‖ ^ 2 := by
    simpa only [stackVec_unstack] using norm_stackVec_sq (unstackTop z) (unstackBot z)
  exact ⟨le_of_sq_le_sq (by nlinarith [sq_nonneg ‖unstackBot z‖]) (norm_nonneg z),
    le_of_sq_le_sq (by nlinarith [sq_nonneg ‖unstackTop z‖]) (norm_nonneg z)⟩

/-- Construct a `2d × 2d` matrix from four `d × d` blocks via `finTwoMulEquivSum d`. -/
noncomputable def blockTwoMat {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  Matrix.of fun i j ↦
    match finTwoMulEquivSum d i, finTwoMulEquivSum d j with
    | Sum.inl r, Sum.inl c => A r c
    | Sum.inl r, Sum.inr c => B r c
    | Sum.inr r, Sum.inl c => C r c
    | Sum.inr r, Sum.inr c => D r c

theorem blockTwoMat_def {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℝ) :
    blockTwoMat A B C D =
      Matrix.of fun i j ↦
        match finTwoMulEquivSum d i, finTwoMulEquivSum d j with
        | Sum.inl r, Sum.inl c => A r c
        | Sum.inl r, Sum.inr c => B r c
        | Sum.inr r, Sum.inl c => C r c
        | Sum.inr r, Sum.inr c => D r c := by
  rfl

@[simp]
theorem blockTwoMat_apply {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin (2 * d)) :
    blockTwoMat A B C D i j =
      match finTwoMulEquivSum d i, finTwoMulEquivSum d j with
      | Sum.inl r, Sum.inl c => A r c
      | Sum.inl r, Sum.inr c => B r c
      | Sum.inr r, Sum.inl c => C r c
      | Sum.inr r, Sum.inr c => D r c := by
  rfl

theorem blockTwoMat_mul_toEuclideanLin {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (blockTwoMat A B C D).toEuclideanLin (stackVec x y) =
      stackVec (A.toEuclideanLin x + B.toEuclideanLin y)
        (C.toEuclideanLin x + D.toEuclideanLin y) := by
  ext i
  change ∑ j : Fin (2 * d), blockTwoMat A B C D i j * (stackVec x y) j = _
  rw [← (finTwoMulEquivSum d).symm.sum_comp (fun j ↦ blockTwoMat A B C D i j * (stackVec x y) j),
    Fintype.sum_sum_type]
  simp only [blockTwoMat, stackVec, Matrix.of_apply, Equiv.apply_symm_apply, Sum.elim_inl,
    Sum.elim_inr, WithLp.ofLp_toLp]
  cases hi : finTwoMulEquivSum d i with
  | inl r =>
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  | inr r =>
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

theorem blockTwoMat_transpose {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℝ) :
    (blockTwoMat A B C D)ᵀ = blockTwoMat Aᵀ Cᵀ Bᵀ Dᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, blockTwoMat, Matrix.of_apply]
  cases finTwoMulEquivSum d i <;> cases finTwoMulEquivSum d j <;> rfl

theorem blockTwoMat_mul {d : ℕ} (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin d) (Fin d) ℝ) :
    blockTwoMat A₁ B₁ C₁ D₁ * blockTwoMat A₂ B₂ C₂ D₂ =
      blockTwoMat (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext i j
  rw [Matrix.mul_apply,
    ← (finTwoMulEquivSum d).symm.sum_comp (fun k ↦ blockTwoMat A₁ B₁ C₁ D₁ i k *
      blockTwoMat A₂ B₂ C₂ D₂ k j),
    Fintype.sum_sum_type]
  simp only [blockTwoMat, Matrix.of_apply, Equiv.apply_symm_apply, Matrix.add_apply,
    Matrix.mul_apply]
  cases finTwoMulEquivSum d i <;> cases finTwoMulEquivSum d j <;> simp

theorem blockTwoMat_one {d : ℕ} :
    blockTwoMat (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 1 = 1 := by
  ext i j
  simp only [blockTwoMat, Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply]
  cases hi : finTwoMulEquivSum d i <;> cases hj : finTwoMulEquivSum d j <;>
    simp [← (finTwoMulEquivSum d).injective.eq_iff, hi, hj]

/-- Construct a `2d × 2d` matrix block-diagonal along `Fin d × Fin 2` via
`finTwoMulEquivProd d`. -/
noncomputable def blockProdMat {d : ℕ} (B : Fin d → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  Matrix.of fun i j ↦
    let p := finTwoMulEquivProd d i
    let q := finTwoMulEquivProd d j
    if p.1 = q.1 then B p.1 p.2 q.2 else 0

theorem blockProdMat_isSymm {d : ℕ} {B : Fin d → Matrix (Fin 2) (Fin 2) ℝ}
    (hB : ∀ k : Fin d, (B k).IsSymm) : (blockProdMat B).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, blockProdMat, Matrix.of_apply]
  rcases eq_or_ne (finTwoMulEquivProd d i).1 (finTwoMulEquivProd d j).1 with h | h
  · simp [h, (hB _).apply]
  · simp [h, h.symm]

theorem blockProdMat_mul {d : ℕ} (B₁ B₂ : Fin d → Matrix (Fin 2) (Fin 2) ℝ) :
    blockProdMat B₁ * blockProdMat B₂ = blockProdMat (fun k ↦ B₁ k * B₂ k) := by
  ext i j
  rw [Matrix.mul_apply,
    ← (finTwoMulEquivProd d).symm.sum_comp (fun x ↦ blockProdMat B₁ i x * blockProdMat B₂ x j),
    Fintype.sum_prod_type]
  simp only [blockProdMat, Matrix.of_apply, Equiv.apply_symm_apply]
  set pi := finTwoMulEquivProd d i
  set pj := finTwoMulEquivProd d j
  rw [Finset.sum_eq_single pi.1 (fun k _ hk ↦ by simp [hk.symm]) (fun hm ↦ by simp at hm)]
  by_cases h : pi.1 = pj.1
  · simp [h, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [h]

theorem blockProdMat_transpose {d : ℕ} (B : Fin d → Matrix (Fin 2) (Fin 2) ℝ) :
    (blockProdMat B)ᵀ = blockProdMat (fun k ↦ (B k)ᵀ) := by
  ext i j
  simp only [Matrix.transpose_apply, blockProdMat, Matrix.of_apply]
  rcases eq_or_ne (finTwoMulEquivProd d i).1 (finTwoMulEquivProd d j).1 with h | h
  · simp [h]
  · simp [h, h.symm]

theorem blockProdMat_one {d : ℕ} :
    blockProdMat (fun _ : Fin d ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  ext i j
  simp only [blockProdMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [Matrix.one_apply, hij, ↓reduceIte, ite_eq_right_iff]
    intro h1
    have h2 : (finTwoMulEquivProd d i).2 ≠ (finTwoMulEquivProd d j).2 := fun h2 ↦
      hij ((finTwoMulEquivProd d).injective (Prod.ext h1 h2))
    simp [h2]

theorem blockProdMat_add {d : ℕ} (B₁ B₂ : Fin d → Matrix (Fin 2) (Fin 2) ℝ) :
    blockProdMat B₁ + blockProdMat B₂ = blockProdMat (fun k ↦ B₁ k + B₂ k) := by
  ext i j
  simp only [Matrix.add_apply, blockProdMat, Matrix.of_apply]
  split_ifs <;> simp

theorem blockProdMat_sub {d : ℕ} (B₁ B₂ : Fin d → Matrix (Fin 2) (Fin 2) ℝ) :
    blockProdMat B₁ - blockProdMat B₂ = blockProdMat (fun k ↦ B₁ k - B₂ k) := by
  ext i j
  simp only [Matrix.sub_apply, blockProdMat, Matrix.of_apply]
  split_ifs <;> simp

private lemma blockProdMat_row_sum {d : ℕ} (B : Fin d → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin (2 * d) → ℝ) (k : Fin d) (a : Fin 2) :
    (∑ j : Fin (2 * d), blockProdMat B ((finTwoMulEquivProd d).symm (k, a)) j * x j) =
      ∑ b : Fin 2, B k a b * x ((finTwoMulEquivProd d).symm (k, b)) := by
  rw [← (finTwoMulEquivProd d).symm.sum_comp
      (fun j ↦ blockProdMat B ((finTwoMulEquivProd d).symm (k, a)) j * x j),
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by
    simp [blockProdMat, Matrix.of_apply, Equiv.apply_symm_apply, hk'.symm])
    (fun hm ↦ by simp at hm)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [blockProdMat, Matrix.of_apply]

private lemma dotProduct_blockProdMat_mulVec {d : ℕ} (B : Fin d → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin (2 * d) → ℝ) :
    star x ⬝ᵥ blockProdMat B *ᵥ x =
      ∑ k : Fin d, (fun a : Fin 2 ↦ x ((finTwoMulEquivProd d).symm (k, a))) ⬝ᵥ
        (B k *ᵥ fun a : Fin 2 ↦ x ((finTwoMulEquivProd d).symm (k, a))) := by
  simp only [dotProduct, Matrix.mulVec, star_trivial]
  rw [← (finTwoMulEquivProd d).symm.sum_comp (fun r ↦ x r * ∑ j, blockProdMat B r j * x j),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [blockProdMat_row_sum]

/-- A `blockProdMat` whose `2 × 2` blocks are `PosSemidef` is `PosSemidef`. -/
theorem blockProdMat_posSemidef {d : ℕ} {B : Fin d → Matrix (Fin 2) (Fin 2) ℝ}
    (hB : ∀ k : Fin d, (B k).PosSemidef) : (blockProdMat B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (blockProdMat_isSymm fun k ↦ (hB k).isHermitian.isSymm))
    fun x ↦ ?_
  rw [dotProduct_blockProdMat_mulVec]
  exact Finset.sum_nonneg fun k _ ↦ (hB k).dotProduct_mulVec_nonneg _

/-- A `blockProdMat` whose `2 × 2` blocks are `PosDef` is `PosDef`. -/
theorem blockProdMat_posDef {d : ℕ} {B : Fin d → Matrix (Fin 2) (Fin 2) ℝ}
    (hB : ∀ k : Fin d, (B k).PosDef) : (blockProdMat B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (blockProdMat_isSymm fun k ↦ (hB k).isHermitian.isSymm))
    fun x hx ↦ ?_
  have hne : ∃ k : Fin d, (fun a : Fin 2 ↦ x ((finTwoMulEquivProd d).symm (k, a))) ≠ 0 := by
    by_contra! hz
    apply hx; ext i
    have h := congrFun (hz (finTwoMulEquivProd d i).1) (finTwoMulEquivProd d i).2
    simpa using h
  obtain ⟨k₀, hk₀⟩ := hne
  rw [dotProduct_blockProdMat_mulVec]
  exact Finset.sum_pos' (fun k _ ↦ (hB k).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨k₀, Finset.mem_univ k₀, (hB k₀).dotProduct_mulVec_pos hk₀⟩

/-- `l2_opNorm` bound for `blockProdMat B` in terms of the maximum block operator norm. -/
theorem l2_opNorm_blockProdMat_le {d : ℕ} {B : Fin d → Matrix (Fin 2) (Fin 2) ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ k : Fin d, ‖B k‖ ≤ M) :
    ‖blockProdMat B‖ ≤ M := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hM (norm_nonneg x))
  let blk : Fin d → EuclideanSpace ℝ (Fin 2) := fun k ↦
    WithLp.toLp 2 fun a : Fin 2 ↦ x ((finTwoMulEquivProd d).symm (k, a))
  have hx_sq : ‖x‖ ^ 2 = ∑ k : Fin d, ‖blk k‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rw [← (finTwoMulEquivProd d).symm.sum_comp (fun i ↦ x i ^ 2), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]
  have hAx_sq : ‖(blockProdMat B).toEuclideanLin x‖ ^ 2 =
      ∑ k : Fin d, ‖(B k).toEuclideanLin (blk k)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rw [← (finTwoMulEquivProd d).symm.sum_comp (fun i ↦ ((blockProdMat B).toEuclideanLin x) i ^ 2),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [blockProdMat_row_sum B x k a]
  change ‖(blockProdMat B).toEuclideanLin x‖ ^ 2 ≤ (M * ‖x‖) ^ 2
  rw [hAx_sq, mul_pow, hx_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk_bd : ‖(B k).toEuclideanLin (blk k)‖ ≤ M * ‖blk k‖ := by
    have hb := ((Matrix.toEuclideanLin (𝕜 := ℝ)).trans
      LinearMap.toContinuousLinearMap (B k)).le_opNorm (blk k)
    rw [← Matrix.l2_opNorm_def] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hk_bd 2

/-- Fixed permutation matrix `O ∈ ℝ^{2d × 2d}` mapping pair index `(i, 0/1)` to top/bottom
coordinates. -/
noncomputable def orthO (d : ℕ) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  let e : Fin (2 * d) ≃ Fin (2 * d) :=
    (finTwoMulEquivProd d).trans ((sumEquivProd d).symm.trans (finTwoMulEquivSum d).symm)
  Matrix.of fun i j ↦ if i = e j then 1 else 0

theorem orthO_transpose_mul (d : ℕ) : (orthO d)ᵀ * orthO d = 1 := by
  let e : Fin (2 * d) ≃ Fin (2 * d) :=
    (finTwoMulEquivProd d).trans ((sumEquivProd d).symm.trans (finTwoMulEquivSum d).symm)
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  change ∑ i : Fin (2 * d), (if i = e j then (1 : ℝ) else 0) * (if i = e k then 1 else 0) = _
  rw [Finset.sum_eq_single (e j) (fun i _ hi ↦ by simp [hi]) (fun hm ↦ by simp at hm)]
  simp only [↓reduceIte, one_mul, e.injective.eq_iff]

theorem orthO_mul_transpose (d : ℕ) : orthO d * (orthO d)ᵀ = 1 := by
  let e : Fin (2 * d) ≃ Fin (2 * d) :=
    (finTwoMulEquivProd d).trans ((sumEquivProd d).symm.trans (finTwoMulEquivSum d).symm)
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  change ∑ j : Fin (2 * d), (if i = e j then (1 : ℝ) else 0) * (if k = e j then 1 else 0) = _
  rw [Finset.sum_eq_single (e.symm i) (fun j _ hj ↦ by
    have hij : i ≠ e j := fun h ↦ hj (by rw [h, Equiv.symm_apply_apply])
    simp [hij]) (fun hm ↦ by simp at hm)]
  simp [eq_comm (a := i)]

theorem orthO_conj_blockProdMat {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℝ)
    (P : Fin d → Matrix (Fin 2) (Fin 2) ℝ)
    (h00 : ∀ i j, A i j = if i = j then P i 0 0 else 0)
    (h01 : ∀ i j, B i j = if i = j then P i 0 1 else 0)
    (h10 : ∀ i j, C i j = if i = j then P i 1 0 else 0)
    (h11 : ∀ i j, D i j = if i = j then P i 1 1 else 0) :
    (orthO d)ᵀ * blockTwoMat A B C D * orthO d = blockProdMat P := by
  let e : Fin (2 * d) ≃ Fin (2 * d) :=
    (finTwoMulEquivProd d).trans ((sumEquivProd d).symm.trans (finTwoMulEquivSum d).symm)
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  have hinner : ∀ x : Fin (2 * d),
      (∑ k : Fin (2 * d), (orthO d)ᵀ i k * blockTwoMat A B C D k x) =
        blockTwoMat A B C D (e i) x := fun x ↦ by
    rw [Finset.sum_eq_single (e i) (fun k _ hk ↦ by
      simp only [e, Equiv.trans_apply] at hk
      simp [orthO, Matrix.transpose_apply, Matrix.of_apply, hk])
      (fun hm ↦ by simp at hm)]
    simp [orthO, Matrix.transpose_apply, Matrix.of_apply, e]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (e j) (fun x _ hx ↦ by
    simp only [e, Equiv.trans_apply] at hx
    simp [orthO, Matrix.of_apply, hx]) (fun hm ↦ by simp at hm)]
  simp only [orthO, Matrix.of_apply, e, ↓reduceIte, mul_one, blockTwoMat, blockProdMat]
  have hei : finTwoMulEquivSum d (e i) = (sumEquivProd d).symm (finTwoMulEquivProd d i) := by
    simp [e]
  have hej : finTwoMulEquivSum d (e j) = (sumEquivProd d).symm (finTwoMulEquivProd d j) := by
    simp [e]
  rw [hei, hej]
  rcases hpi : finTwoMulEquivProd d i with ⟨i₁, a₁⟩
  rcases hpj : finTwoMulEquivProd d j with ⟨j₁, a₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> simp [sumEquivProd, h00, h01, h10, h11]

/-! ### 3. Hessian Eigenbasis Orthogonal Matrix and $2d \times 2d$ Lyapunov Matrices -/

/-- Orthogonal matrix `U(w) ∈ ℝ^{d × d}` whose columns are the decreasing-eigenvalue orthonormal
eigenvectors of `hessianOp R.L w`. -/
noncomputable def hessEigOrth {d : ℕ} (R : RiverValleyLandscape d)
    (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  let b := (hessianOp_isSymmetric R.L_contDiff_two w).eigenvectorBasis finrank_euclideanSpace_fin
  Matrix.of fun i j ↦ b j i

theorem hessEigOrth_transpose_mul {d : ℕ} (R : RiverValleyLandscape d)
    (w : EuclideanSpace ℝ (Fin d)) :
    (hessEigOrth R w)ᵀ * hessEigOrth R w = 1 := by
  let b := (hessianOp_isSymmetric R.L_contDiff_two w).eigenvectorBasis finrank_euclideanSpace_fin
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have horth : ⟪b i, b j⟫ = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij; simp [b.orthonormal.1 i]
    · simp [hij, b.orthonormal.2 hij]
  simpa [hessEigOrth, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using horth

theorem hessEigOrth_mul_transpose {d : ℕ} (R : RiverValleyLandscape d)
    (w : EuclideanSpace ℝ (Fin d)) :
    hessEigOrth R w * (hessEigOrth R w)ᵀ = 1 :=
  mul_eq_one_comm.mp (hessEigOrth_transpose_mul R w)

/-- Orthogonal $2d \times 2d$ matrix $\boldsymbol{V}(w) = \mathrm{diag}(U(w), U(w))$. -/
noncomputable def stepVMatrix {d : ℕ} (R : RiverValleyLandscape d)
    (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  blockTwoMat (hessEigOrth R w) 0 0 (hessEigOrth R w)

theorem stepVMatrix_transpose_mul {d : ℕ} (R : RiverValleyLandscape d)
    (w : EuclideanSpace ℝ (Fin d)) :
    (stepVMatrix R w)ᵀ * stepVMatrix R w = 1 := by
  rw [stepVMatrix, blockTwoMat_transpose, blockTwoMat_mul, Matrix.transpose_zero]
  simp [hessEigOrth_transpose_mul R w, blockTwoMat_one]

theorem stepVMatrix_mul_transpose {d : ℕ} (R : RiverValleyLandscape d)
    (w : EuclideanSpace ℝ (Fin d)) :
    stepVMatrix R w * (stepVMatrix R w)ᵀ = 1 := by
  rw [stepVMatrix, blockTwoMat_transpose, blockTwoMat_mul, Matrix.transpose_zero]
  simp [hessEigOrth_mul_transpose R w, blockTwoMat_one]

private lemma fin_ne_last_of_lt {d : ℕ} (i : Fin d) (hi : (i : ℕ) < d - 1) :
    i ≠ ⟨d - 1, by omega⟩ := fun h ↦ by
  have := congrArg Fin.val h; dsimp at this; omega

private lemma eigenvector_inner_v_d_eq_zero {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hw : w ∈ R.U) (i : Fin d) (hi : (i : ℕ) < d - 1) :
    ⟪((hessianOp_isSymmetric R.L_contDiff_two w).eigenvectorBasis
        finrank_euclideanSpace_fin) i, R.v_d w⟫ = 0 := by
  have hT := hessianOp_isSymmetric R.L_contDiff_two w
  set hn : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  set b := hT.eigenvectorBasis hn; set lam := hT.eigenvalues hn
  set m : Fin d := ⟨d - 1, by have := R.hd; omega⟩
  have hmul : lam i * ⟪b i, R.v_d w⟫ = lam m * ⟪b i, R.v_d w⟫ := by
    have hv_eig : hessianOp R.L w (R.v_d w) = lam m • R.v_d w := by
      simpa only [hessianEigenvalue_def] using R.v_d_eig w hw
    have hs := hT (b i) (R.v_d w)
    change ⟪(hessianOp R.L w : Euc d →ₗ[ℝ] _) (b i), R.v_d w⟫ =
      ⟪b i, hessianOp R.L w (R.v_d w)⟫ at hs
    rwa [hT.apply_eigenvectorBasis hn i, hv_eig, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real] at hs
  have hle_i := hT.eigenvalues_antitone hn (Fin.mk_le_mk.mpr (by omega) : i ≤ ⟨d - 2, by
    have := R.hd; omega⟩)
  have heigs := R.item2_eigs w hw; simp only [hessianEigenvalue_def] at heigs
  exact (mul_eq_zero.mp (by linarith : (lam i - lam m) * ⟪b i, R.v_d w⟫ = 0)).resolve_left
    (by linarith [(abs_lt.mp heigs.2.2).2, heigs.2.1, R.γ_pos, R.γ_flat_nonneg])

private lemma sharpProj_eigenvectorBasis {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hw : w ∈ R.U) (i : Fin d) :
    let b := (hessianOp_isSymmetric R.L_contDiff_two w).eigenvectorBasis
      finrank_euclideanSpace_fin
    sharpProj R.v_d w (b i) = if (i : ℕ) < d - 1 then b i else 0 := by
  intro b
  have hT := hessianOp_isSymmetric R.L_contDiff_two w
  set hn : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  set m : Fin d := ⟨d - 1, by have := R.hd; omega⟩
  have hv_single : R.v_d w = ⟪b m, R.v_d w⟫ • b m := by
    nth_rw 1 [(b.sum_repr (R.v_d w)).symm]
    rw [Finset.sum_eq_single m (fun j _ hj ↦ by
        have hjlt : (j : ℕ) < d - 1 := by
          have := j.isLt; have hne : (j : ℕ) ≠ d - 1 := fun h ↦ hj (Fin.ext h); omega
        rw [b.repr_apply_apply, eigenvector_inner_v_d_eq_zero R hw j hjlt, zero_smul])
      (fun hm ↦ absurd (Finset.mem_univ m) hm), b.repr_apply_apply]
  have hsq1 : ⟪b m, R.v_d w⟫ ^ 2 = 1 := by
    have hnorm := congrArg (‖·‖ ^ 2) hv_single
    rw [R.v_d_unit w hw, one_pow, norm_smul, Real.norm_eq_abs, b.orthonormal.1 m, mul_one,
      sq_abs] at hnorm
    exact hnorm.symm
  split_ifs with hi
  · rw [sharpProj_apply_of_norm_eq_one (R.v_d_unit w hw), real_inner_comm,
      eigenvector_inner_v_d_eq_zero R hw i hi, zero_smul, sub_zero]
  · have him : i = m := Fin.ext (by have := i.isLt; dsimp [m]; omega)
    subst him
    rw [sharpProj_apply_of_norm_eq_one (R.v_d_unit w hw), hv_single, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, b.orthonormal.1 m, one_pow, mul_one,
      smul_smul, ← sq, hsq1, one_smul, sub_self]

theorem hessEigOrth_sharpProj_conj {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) :
    let U := hessEigOrth R w
    let P_s := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (sharpProj R.v_d w)
    let H := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (hessianOp R.L w)
    Uᵀ * P_s * U = Matrix.diagonal (fun i : Fin d ↦ if (i : ℕ) < d - 1 then 1 else 0) ∧
      Uᵀ * (P_s * H * P_s) * U = Matrix.diagonal
        (fun i : Fin d ↦ if (i : ℕ) < d - 1 then
          hessianEigenvalue R.L R.L_contDiff_two w i else 0) := by
  intro U P_s H
  have hT := hessianOp_isSymmetric R.L_contDiff_two w
  set hn : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  let b := hT.eigenvectorBasis hn
  have hUcol : ∀ j : Fin d, U.toEuclideanLin (EuclideanSpace.single j 1) = b j := fun j ↦ by
    ext i; simp [U, hessEigOrth, b, Matrix.toLpLin_apply]
  have hU_inner : ∀ (A : Euc d →L[ℝ] Euc d) (i j : Fin d),
      (Uᵀ * (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm A * U) i j = ⟪b i, A (b j)⟫ := fun A i j ↦ by
    have hcol : ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm A * U).toEuclideanLin
        (EuclideanSpace.single j 1) = A (b j) := by
      rw [Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply, hUcol j]
      exact DFunLike.congr_fun
        ((Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply A) (b j)
    have hmul : (Uᵀ * ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm A * U)) i j =
        ∑ r : Fin d, b i r * (((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm A * U).toEuclideanLin
          (EuclideanSpace.single j 1)) r := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [U, hessEigOrth, Matrix.transpose_apply, Matrix.of_apply, b]
      congr 1
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply]
    rw [Matrix.mul_assoc, hmul, hcol, PiLp.inner_apply]
    simp [RCLike.inner_apply, conj_trivial, mul_comm]
  refine ⟨?_, ?_⟩
  · ext i j
    rw [hU_inner (sharpProj R.v_d w) i j, sharpProj_eigenvectorBasis R hw j, Matrix.diagonal_apply]
    by_cases hij : i = j <;> by_cases hj : (j : ℕ) < d - 1
    · subst hij
      simp only [hj, ↓reduceIte]
      change ⟪b i, b i⟫ = 1
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    · subst hij; simp [hj]
    · simp only [hij, hj, ↓reduceIte]
      change ⟪b i, b j⟫ = 0
      exact b.orthonormal.2 hij
    · simp [hij, hj]
  · ext i j
    have hmap : ((P_s * H * P_s) : Matrix (Fin d) (Fin d) ℝ) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
          ((sharpProj R.v_d w).comp ((hessianOp R.L w).comp (sharpProj R.v_d w))) := by
      rw [← (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply (P_s * H * P_s)]
      congr 1
      ext v k
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) (P_s * H * P_s) v) k =
        (sharpProj R.v_d w (hessianOp R.L w (sharpProj R.v_d w v))) k
      rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_mul 2 2 2, Matrix.toLpLin_mul 2 2 2]
      simp only [LinearMap.comp_apply, P_s, H, ← Matrix.toEuclideanCLM_apply,
        (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply]
    rw [hmap, hU_inner _ i j, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      sharpProj_eigenvectorBasis R hw j, Matrix.diagonal_apply]
    by_cases hij : i = j <;> by_cases hj : (j : ℕ) < d - 1
    · subst hij
      have heig_i := hT.apply_eigenvectorBasis hn i
      change (hessianOp R.L w) (b i) = hT.eigenvalues hn i • b i at heig_i
      simp only [hj, ↓reduceIte]
      rw [heig_i, map_smul, show sharpProj R.v_d w (b i) = b i by
          simpa [hj] using sharpProj_eigenvectorBasis R hw i,
        inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one,
        hessianEigenvalue_def]
    · subst hij; simp [hj]
    · have heig_j := hT.apply_eigenvectorBasis hn j
      change (hessianOp R.L w) (b j) = hT.eigenvalues hn j • b j at heig_j
      simp only [hij, hj, ↓reduceIte]
      rw [heig_j, map_smul, show sharpProj R.v_d w (b j) = b j by
          simpa [hj] using sharpProj_eigenvectorBasis R hw j,
        inner_smul_right, b.orthonormal.2 hij, mul_zero]
    · simp [hij, hj]

/-- $2d \times 2d$ matrix representation of $\boldsymbol{T}(w)$ on `Fin (2 * d)`
(`tex/appendix/momentum_lemmas.tex:832-835`). -/
noncomputable def sharpStepTMatrix {d : ℕ} (R : RiverValleyLandscape d) (β η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  let P_s := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (sharpProj R.v_d w)
  let H := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (hessianOp R.L w)
  let S := P_s * H * P_s
  blockTwoMat (β • P_s) ((1 - β) • P_s) (-(η * β) • S) (P_s - (η * (1 - β)) • S)

/-- $2 \times 2$ block-diagonal Lyapunov matrix $\boldsymbol{P}(w) \in \mathbb{R}^{2d \times 2d}$
(`tex/appendix/momentum_lemmas.tex:904`). -/
noncomputable def stepPMatrix {d : ℕ} (R : RiverValleyLandscape d) (β η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  blockProdMat fun i : Fin d ↦
    if (i : ℕ) < d - 1 then
      lyapPMatrix β η (hessianEigenvalue R.L R.L_contDiff_two w i)
    else 1

/-- Ambient Lyapunov weight $\widetilde{\boldsymbol{P}}(w) =
\boldsymbol{V}(w)\boldsymbol{O}\boldsymbol{P}(w)\boldsymbol{O}^\top\boldsymbol{V}(w)^\top$
(`tex/appendix/momentum_lemmas.tex:1030`). -/
noncomputable def tildePMatrix {d : ℕ} (R : RiverValleyLandscape d) (β η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  stepVMatrix R w * orthO d * stepPMatrix R β η w * (orthO d)ᵀ * (stepVMatrix R w)ᵀ

theorem sharpStepTMatrix_def {d : ℕ} (R : RiverValleyLandscape d) (β η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    sharpStepTMatrix R β η w =
      let P_s := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (sharpProj R.v_d w)
      let H := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (hessianOp R.L w)
      let S := P_s * H * P_s
      blockTwoMat (β • P_s) ((1 - β) • P_s) (-(η * β) • S)
        (P_s - (η * (1 - β)) • S) := by
  rfl

theorem stepPMatrix_def {d : ℕ} (R : RiverValleyLandscape d) (β η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    stepPMatrix R β η w =
      blockProdMat fun i : Fin d ↦
        if (i : ℕ) < d - 1 then
          lyapPMatrix β η (hessianEigenvalue R.L R.L_contDiff_two w i)
        else 1 := by
  rfl

theorem tildePMatrix_def {d : ℕ} (R : RiverValleyLandscape d) (β η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    tildePMatrix R β η w =
      stepVMatrix R w * orthO d * stepPMatrix R β η w * (orthO d)ᵀ *
        (stepVMatrix R w)ᵀ := by
  rfl

private lemma sharpStepTMatrix_block_conj {d : ℕ} (R : RiverValleyLandscape d) (β η : ℝ)
    {w : Euc d} (hw : w ∈ R.U) :
    (stepVMatrix R w * orthO d)ᵀ * sharpStepTMatrix R β η w * (stepVMatrix R w * orthO d) =
      blockProdMat fun i : Fin d ↦
        if (i : ℕ) < d - 1 then
          stepTMatrix β η (hessianEigenvalue R.L R.L_contDiff_two w i)
        else 0 := by
  let U := hessEigOrth R w
  let P_s := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (sharpProj R.v_d w)
  let H := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (hessianOp R.L w)
  let S := P_s * H * P_s
  obtain ⟨hPU, hSU⟩ := hessEigOrth_sharpProj_conj R hw
  have hVconj : (stepVMatrix R w)ᵀ * sharpStepTMatrix R β η w * stepVMatrix R w =
      blockTwoMat (β • (Uᵀ * P_s * U)) ((1 - β) • (Uᵀ * P_s * U))
        (-(η * β) • (Uᵀ * S * U)) (Uᵀ * P_s * U - (η * (1 - β)) • (Uᵀ * S * U)) := by
    simp only [stepVMatrix, sharpStepTMatrix, blockTwoMat_transpose, Matrix.transpose_zero,
      blockTwoMat_mul, Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_self, add_zero, zero_add,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
    rfl
  calc (stepVMatrix R w * orthO d)ᵀ * sharpStepTMatrix R β η w * (stepVMatrix R w * orthO d)
      = (orthO d)ᵀ * ((stepVMatrix R w)ᵀ * sharpStepTMatrix R β η w * stepVMatrix R w) *
          orthO d := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (orthO d)ᵀ * blockTwoMat
          (β • Matrix.diagonal (fun i : Fin d ↦ if (i : ℕ) < d - 1 then 1 else 0))
          ((1 - β) • Matrix.diagonal (fun i : Fin d ↦ if (i : ℕ) < d - 1 then 1 else 0))
          (-(η * β) • Matrix.diagonal (fun i : Fin d ↦ if (i : ℕ) < d - 1 then
            hessianEigenvalue R.L R.L_contDiff_two w i else 0))
          (Matrix.diagonal (fun i : Fin d ↦ if (i : ℕ) < d - 1 then 1 else 0) -
            (η * (1 - β)) • Matrix.diagonal (fun i : Fin d ↦ if (i : ℕ) < d - 1 then
              hessianEigenvalue R.L R.L_contDiff_two w i else 0)) * orthO d := by
        rw [hVconj, hPU, hSU]
    _ = blockProdMat fun i : Fin d ↦
          if (i : ℕ) < d - 1 then
            stepTMatrix β η (hessianEigenvalue R.L R.L_contDiff_two w i)
          else 0 := by
        refine orthO_conj_blockProdMat _ _ _ _ _ ?_ ?_ ?_ ?_
        · intro i j
          simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij
            by_cases hi : (i : ℕ) < d - 1 <;>
              simp only [hi, ↓reduceIte, stepTMatrix_00, Matrix.zero_apply] <;> ring
          · simp [hij]
        · intro i j
          simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij
            by_cases hi : (i : ℕ) < d - 1 <;>
              simp only [hi, ↓reduceIte, stepTMatrix_01, Matrix.zero_apply] <;> ring
          · simp [hij]
        · intro i j
          simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij
            by_cases hi : (i : ℕ) < d - 1 <;>
              simp only [hi, ↓reduceIte, stepTMatrix_10, Matrix.zero_apply] <;> ring
          · simp [hij]
        · intro i j
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij
            by_cases hi : (i : ℕ) < d - 1 <;>
              simp only [hi, ↓reduceIte, stepTMatrix_11, Matrix.zero_apply] <;> ring
          · simp [hij]

private lemma sharpEigenvalue_bounds {d : ℕ} (R : RiverValleyLandscape d)
    {β η : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : η ∈ intervalI1 β R.γ_max R.κ)
    {w : Euc d} (hw : w ∈ R.U) {i : Fin d} (hi : (i : ℕ) < d - 1) :
    let lam := hessianEigenvalue R.L R.L_contDiff_two w i
    0 < R.κ ∧ R.κ ≤ 1 ∧ R.γ ≤ lam ∧ lam ≤ R.γ_max ∧
      R.κ ^ (1 / 16 : ℝ) ≤ η * lam ∧
      η * lam ≤ (2 * (1 + β) - R.κ ^ (1 / 16 : ℝ)) / (1 - β) ∧
      η * lam < 2 * (1 + β) / (1 - β) := by
  intro lam
  obtain ⟨_, hgmax, hκ0⟩ := R.pos_of_mem_U hw
  have hκ1 := R.κ_le_one hw
  have heigs := R.item2_eigs w hw
  have h_le : i ≤ ⟨d - 2, by have := R.hd; omega⟩ := Fin.mk_le_mk.mpr (by omega)
  have h_ge : ⟨0, by have := R.hd; omega⟩ ≤ i := Fin.mk_le_mk.mpr (Nat.zero_le _)
  have hlam_ge : R.γ ≤ lam := by
    have h1 := hessianEigenvalue_antitone R.L R.L_contDiff_two w h_le
    linarith [heigs.2.1, R.γ_flat_nonneg]
  have hlam_le : lam ≤ R.γ_max :=
    (hessianEigenvalue_antitone R.L R.L_contDiff_two w h_ge).trans heigs.1
  rw [intervalI1_def, Set.mem_Ioo] at hη
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hη_pos : 0 < η := lt_trans (div_pos (Real.rpow_pos_of_pos hκ0 _) hgmax) hη.1
  have hη_low : R.κ ^ (1 / 16 : ℝ) ≤ η * lam := by
    have h1 : R.κ ^ (1 / 32 : ℝ) * (R.γ / R.γ_max) ≤ η * lam := by
      have hdiv : R.κ ^ (1 / 32 : ℝ) / R.γ_max * R.γ =
          R.κ ^ (1 / 32 : ℝ) * (R.γ / R.γ_max) := by ring
      rw [← hdiv]
      exact mul_le_mul hη.1.le hlam_ge R.γ_pos.le hη_pos.le
    have h2 : R.κ ^ (1 / 32 : ℝ) ≤ R.γ / R.γ_max := (le_div_iff₀ hgmax).mpr R.item2_scales.2.2.1
    have h3 : R.κ ^ (1 / 16 : ℝ) ≤ R.κ ^ (1 / 32 : ℝ) * R.κ ^ (1 / 32 : ℝ) := by
      rw [← Real.rpow_add hκ0]; norm_num
    exact h3.trans ((mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hκ0.le _)).trans h1)
  have hη_high : η * lam ≤ (2 * (1 + β) - R.κ ^ (1 / 16 : ℝ)) / (1 - β) := by
    have hnum_pos : 0 < 2 * (1 + β) - R.κ ^ (1 / 16 : ℝ) := by
      have hk16 : R.κ ^ (1 / 16 : ℝ) ≤ 1 := Real.rpow_le_one hκ0.le hκ1 (by norm_num)
      linarith
    have hmul : η * R.γ_max ≤ (2 * (1 + β) - R.κ ^ (1 / 16 : ℝ)) / (1 - β) := by
      rw [le_div_iff₀ h1mb]
      have h2 := (lt_div_iff₀ (mul_pos h1mb hgmax)).mp hη.2
      nlinarith
    exact (mul_le_mul_of_nonneg_left hlam_le hη_pos.le).trans hmul
  have hη_lt : η * lam < 2 * (1 + β) / (1 - β) :=
    hη_high.trans_lt (div_lt_div_of_pos_right (by linarith [Real.rpow_pos_of_pos hκ0 (1 / 16 : ℝ)])
      h1mb)
  exact ⟨hκ0, hκ1, hlam_ge, hlam_le, hη_low, hη_high, hη_lt⟩

/-- Positive definiteness and Loewner dominance `1 ⪯ stepPMatrix R β η w`
(`tex/appendix/momentum_lemmas.tex:1053`). -/
theorem stepPMatrix_posDef_and_sub_one {d : ℕ} (R : RiverValleyLandscape d)
    {β η : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : η ∈ intervalI1 β R.γ_max R.κ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) :
    (stepPMatrix R β η w).PosDef ∧ (stepPMatrix R β η w - 1).PosSemidef := by
  refine ⟨blockProdMat_posDef fun i ↦ ?_, ?_⟩
  · split_ifs with hi
    · obtain ⟨hκ0, _, _, _, hlow, _, hlt⟩ := sharpEigenvalue_bounds R hβ0 hβ1 hη hw hi
      exact lyapPMatrix_posDef hβ0 hβ1 (lt_of_lt_of_le (Real.rpow_pos_of_pos hκ0 _) hlow) hlt
    · exact Matrix.PosDef.one
  · rw [stepPMatrix, ← blockProdMat_one, blockProdMat_sub]
    refine blockProdMat_posSemidef fun i ↦ ?_
    split_ifs with hi
    · obtain ⟨hκ0, _, _, _, hlow, _, hlt⟩ := sharpEigenvalue_bounds R hβ0 hβ1 hη hw hi
      exact lyapPMatrix_sub_one_posSemidef hβ0 hβ1
        (lt_of_lt_of_le (Real.rpow_pos_of_pos hκ0 _) hlow) hlt
    · rw [sub_self]; exact Matrix.PosSemidef.zero

/-- Operator norm bound on `stepPMatrix` (`tex/appendix/momentum_lemmas.tex:1024-1026`). -/
theorem l2_opNorm_stepPMatrix_le {d : ℕ} (R : RiverValleyLandscape d)
    {β η : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : η ∈ intervalI1 β R.γ_max R.κ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) :
    ‖stepPMatrix R β η w‖ ≤ (16 / (1 - β) ^ 3 + 6) * R.κ ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨_, _, hκ0⟩ := R.pos_of_mem_U hw
  have hκ1 := R.κ_le_one hw
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hk_ge : 1 ≤ R.κ ^ (-(1 / 8 : ℝ)) := by
    rw [Real.rpow_neg hκ0.le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos hκ0 _) |>.mpr
      (Real.rpow_le_one hκ0.le hκ1 (by norm_num))
  have hM_nn : 0 ≤ (16 / (1 - β) ^ 3 + 6) * R.κ ^ (-(1 / 8 : ℝ)) := by positivity
  refine l2_opNorm_blockProdMat_le hM_nn fun i ↦ ?_
  split_ifs with hi
  · obtain ⟨hκ0', hκ1', _, _, hlow, hhigh, _⟩ := sharpEigenvalue_bounds R hβ0 hβ1 hη hw hi
    exact l2_opNorm_lyapPMatrix_le hβ0 hβ1 hκ0' hκ1' hlow hhigh
  · refine Matrix.l2_opNorm_one_le.trans ?_
    have hcoeff : 1 ≤ 16 / (1 - β) ^ 3 + 6 := by nlinarith [show 0 ≤ 16 / (1 - β) ^ 3 by positivity]
    nlinarith

/-- Positive definiteness, Loewner dominance `1 ⪯ tildePMatrix`, and operator norm bound for
`tildePMatrix`. -/
theorem tildePMatrix_properties {d : ℕ} (R : RiverValleyLandscape d)
    {β η : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : η ∈ intervalI1 β R.γ_max R.κ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) :
    (tildePMatrix R β η w).PosDef ∧
      (tildePMatrix R β η w - 1).PosSemidef ∧
      ‖tildePMatrix R β η w‖ ≤ (16 / (1 - β) ^ 3 + 6) * R.κ ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨hP_pd, hP_sub⟩ := stepPMatrix_posDef_and_sub_one R hβ0 hβ1 hη hw
  let Q := stepVMatrix R w * orthO d
  have hQtQ : Qᵀ * Q = 1 := by
    calc Qᵀ * Q = (orthO d)ᵀ * ((stepVMatrix R w)ᵀ * stepVMatrix R w) * orthO d := by
          simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [stepVMatrix_transpose_mul, Matrix.mul_one, orthO_transpose_mul]
  have hQQt : Q * Qᵀ = 1 := by
    calc Q * Qᵀ = stepVMatrix R w * (orthO d * (orthO d)ᵀ) * (stepVMatrix R w)ᵀ := by
          simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [orthO_mul_transpose, Matrix.mul_one, stepVMatrix_mul_transpose]
  have hQ_vec_inj : Function.Injective Q.vecMul := fun x y hxy ↦ by
    have h := congrArg (· ᵥ* Qᵀ) hxy
    simpa [Matrix.vecMul_vecMul, hQQt] using h
  have hQ_eq : tildePMatrix R β η w = Q * stepPMatrix R β η w * Qᵀ := by
    simp only [tildePMatrix, Q, Matrix.transpose_mul, Matrix.mul_assoc]
  have h_pd : (tildePMatrix R β η w).PosDef := by
    rw [hQ_eq]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP_pd.mul_mul_conjTranspose_same hQ_vec_inj
  have h_sub : (tildePMatrix R β η w - 1).PosSemidef := by
    have hid : tildePMatrix R β η w - 1 = Q * (stepPMatrix R β η w - 1) * Qᵀ := by
      rw [hQ_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQQt]
    rw [hid]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP_sub.mul_mul_conjTranspose_same Q
  have h_norm : ‖tildePMatrix R β η w‖ ≤ (16 / (1 - β) ^ 3 + 6) * R.κ ^ (-(1 / 8 : ℝ)) := by
    have hQ_le : ‖Q‖ ≤ 1 := by
      have hsq : ‖Q‖ * ‖Q‖ ≤ 1 := by
        rw [← Matrix.l2_opNorm_conjTranspose_mul_self Q,
          Matrix.conjTranspose_eq_transpose_of_trivial, hQtQ]
        exact Matrix.l2_opNorm_one_le
      nlinarith [norm_nonneg Q]
    have hQt_le : ‖Qᵀ‖ ≤ 1 := by
      rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    rw [hQ_eq]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
    have hP_le := l2_opNorm_stepPMatrix_le R hβ0 hβ1 hη hw
    have hP_nn : 0 ≤ (16 / (1 - β) ^ 3 + 6) * R.κ ^ (-(1 / 8 : ℝ)) :=
      (norm_nonneg (stepPMatrix R β η w)).trans hP_le
    calc ‖Q‖ * ‖stepPMatrix R β η w‖ * ‖Qᵀ‖
        ≤ 1 * ((16 / (1 - β) ^ 3 + 6) * R.κ ^ (-(1 / 8 : ℝ))) * 1 := by gcongr
      _ = (16 / (1 - β) ^ 3 + 6) * R.κ ^ (-(1 / 8 : ℝ)) := by ring
  exact ⟨h_pd, h_sub, h_norm⟩

/-- Schur stability and discrete Lyapunov identity for `sharpStepTMatrix` and `tildePMatrix`
(`tex/appendix/momentum_lemmas.tex:1048-1055, 1080-1096`). -/
theorem sharpStepTMatrix_stein_and_schur {d : ℕ} (R : RiverValleyLandscape d)
    {β η : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : η ∈ intervalI1 β R.γ_max R.κ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) :
    Matrix.steinLinearMap (sharpStepTMatrix R β η w) (tildePMatrix R β η w) = 1 ∧
      (sharpStepTMatrix R β η w).IsSchurStable ∧
      tildePMatrix R β η w = Matrix.steinSeries (sharpStepTMatrix R β η w) 1 := by
  let Q := stepVMatrix R w * orthO d
  let B := blockProdMat fun i : Fin d ↦
    if (i : ℕ) < d - 1 then
      stepTMatrix β η (hessianEigenvalue R.L R.L_contDiff_two w i)
    else 0
  have hQtQ : Qᵀ * Q = 1 := by
    calc Qᵀ * Q = (orthO d)ᵀ * ((stepVMatrix R w)ᵀ * stepVMatrix R w) * orthO d := by
          simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [stepVMatrix_transpose_mul, Matrix.mul_one, orthO_transpose_mul]
  have hQQt : Q * Qᵀ = 1 := by
    calc Q * Qᵀ = stepVMatrix R w * (orthO d * (orthO d)ᵀ) * (stepVMatrix R w)ᵀ := by
          simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [orthO_mul_transpose, Matrix.mul_one, stepVMatrix_mul_transpose]
  have hT_blk : Qᵀ * sharpStepTMatrix R β η w * Q = B := sharpStepTMatrix_block_conj R β η hw
  have hT_eq : sharpStepTMatrix R β η w = Q * B * Qᵀ := by
    calc sharpStepTMatrix R β η w
        = (Q * Qᵀ) * sharpStepTMatrix R β η w * (Q * Qᵀ) := by
          rw [hQQt, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᵀ * sharpStepTMatrix R β η w * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * B * Qᵀ := by rw [hT_blk]
  have hP_eq : tildePMatrix R β η w = Q * stepPMatrix R β η w * Qᵀ := by
    simp only [tildePMatrix, Q, Matrix.transpose_mul, Matrix.mul_assoc]
  have hstein : Matrix.steinLinearMap (sharpStepTMatrix R β η w) (tildePMatrix R β η w) = 1 := by
    rw [Matrix.steinLinearMap_apply, hT_eq, hP_eq]
    have hconj : (Q * B * Qᵀ)ᵀ * (Q * stepPMatrix R β η w * Qᵀ) * (Q * B * Qᵀ) =
        Q * (Bᵀ * stepPMatrix R β η w * B) * Qᵀ := by
      calc (Q * B * Qᵀ)ᵀ * (Q * stepPMatrix R β η w * Qᵀ) * (Q * B * Qᵀ)
          = Q * Bᵀ * (Qᵀ * Q) * stepPMatrix R β η w * (Qᵀ * Q) * B * Qᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = Q * (Bᵀ * stepPMatrix R β η w * B) * Qᵀ := by
            rw [hQtQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hconj, show Bᵀ * stepPMatrix R β η w * B = blockProdMat (fun i : Fin d ↦
        if (i : ℕ) < d - 1 then
          (stepTMatrix β η (hessianEigenvalue R.L R.L_contDiff_two w i))ᵀ *
            lyapPMatrix β η (hessianEigenvalue R.L R.L_contDiff_two w i) *
            stepTMatrix β η (hessianEigenvalue R.L R.L_contDiff_two w i)
        else 0) by
      dsimp [B, stepPMatrix]
      rw [blockProdMat_transpose, blockProdMat_mul, blockProdMat_mul]
      congr 1; funext k; split_ifs with hk <;> simp]
    have hlyap : ∀ k : Fin d,
        (if (k : ℕ) < d - 1 then
          (stepTMatrix β η (hessianEigenvalue R.L R.L_contDiff_two w k))ᵀ *
            lyapPMatrix β η (hessianEigenvalue R.L R.L_contDiff_two w k) *
            stepTMatrix β η (hessianEigenvalue R.L R.L_contDiff_two w k)
        else 0) =
        (if (k : ℕ) < d - 1 then
          lyapPMatrix β η (hessianEigenvalue R.L R.L_contDiff_two w k)
        else 1) - 1 := fun k ↦ by
      split_ifs with hk
      · obtain ⟨hκ0, _, _, _, hlow, _, hlt⟩ := sharpEigenvalue_bounds R hβ0 hβ1 hη hw hk
        have hx0 : 0 < η * hessianEigenvalue R.L R.L_contDiff_two w k :=
          lt_of_lt_of_le (Real.rpow_pos_of_pos hκ0 _) hlow
        have h := stepTMatrix_lyapunov_eq hβ1.ne hx0.ne' (lyapD_pos hβ1 hlt).ne'
        rw [sub_eq_iff_eq_add] at h; rw [h]; abel
      · simp
    simp_rw [hlyap, ← blockProdMat_sub, blockProdMat_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQQt, ← stepPMatrix, sub_sub_cancel]
  have hschur : (sharpStepTMatrix R β η w).IsSchurStable := by
    rw [Matrix.isSchurStable_iff_exists_posDef_steinLinearMap]
    exact ⟨tildePMatrix R β η w, 1,
      (tildePMatrix_properties R hβ0 hβ1 hη hw).1, Matrix.PosDef.one, hstein⟩
  exact ⟨hstein, hschur, hschur.eq_steinSeries_of_steinLinearMap_eq hstein⟩

end Papers.arxiv_2609_30957
