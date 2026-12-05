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

public import Papers.arxiv_2605_12756.RectDiag

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Weyl's Inequality and Nuclear–Frobenius Equality

Matrix inequalities and equality characterizations on top of `RectDiag`,
`PaperLib.Analysis.Matrix.{NuclearNorm,OrthogonalProcrustes}`, and
`TauCeti.Analysis.Matrix.Eigenvalues.Basic`:

1. Weyl's additive eigenvalue inequalities (`weyl_eigenvalues₀_add_le_sum`,
   `weyl_sum_le_eigenvalues₀_add`) and strict nuclear-norm increase under nonzero constant
   rank-one column shifts of zero-column-sum matrices
   (`nuclearNorm_lt_nuclearNorm_add_const_vecMulVec`).
2. Nuclear–Frobenius submultiplicativity (`nuclearNorm_mul_le_frobenius`), full-SVD
   equality characterization (`nuclearNorm_mul_eq_frobenius_iff`), and compact-SVD factor
   alignment (`exists_compactSVD_of_nuclearNorm_mul_eq_frobenius`).

## Main declarations

* `weyl_eigenvalues₀_add_le_sum`, `weyl_sum_le_eigenvalues₀_add`,
  `eigenvalues₀_le_eigenvalues₀_add_of_posSemidef`,
  `nuclearNorm_lt_nuclearNorm_add_const_vecMulVec`.
* `nuclearNorm_mul_le_frobenius`, `nuclearNorm_mul_eq_frobenius_iff`,
  `exists_compactSVD_of_nuclearNorm_mul_eq_frobenius`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.12756`):
* `\label{lem:weyl_inequality}`: `weyl_eigenvalues₀_add_le_sum`,
  `weyl_sum_le_eigenvalues₀_add`.
* Step 3 of `\label{thm:single_block_cyclic}`:
  `nuclearNorm_lt_nuclearNorm_add_const_vecMulVec`.
* `\label{lem:nuclear_frobenius_combined}`: `nuclearNorm_mul_le_frobenius`,
  `nuclearNorm_mul_eq_frobenius_iff`,
  `exists_compactSVD_of_nuclearNorm_mul_eq_frobenius`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open Matrix
open scoped Matrix InnerProductSpace ComplexOrder

/-! ### 1. Weyl's Inequality and Strict Nuclear-Norm Increase under Constant Column Shift -/

section WeylAndStep3

/-- **Weyl's additive eigenvalue inequality (upper bound)** for Hermitian matrices
(`Eigenvalues.Basic` wrapper): if `(i : ℕ) + j ≤ k`, then
`(hA.add hB).eigenvalues₀ k ≤ hA.eigenvalues₀ i + hB.eigenvalues₀ j`. -/
theorem weyl_eigenvalues₀_add_le_sum {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j k : Fin (Fintype.card ι)} (hk : (i : ℕ) + j ≤ k) :
    (hA.add hB).eigenvalues₀ k ≤ hA.eigenvalues₀ i + hB.eigenvalues₀ j :=
  hA.eigenvalues₀_add_le hB hk

/-- **Weyl's additive eigenvalue inequality (lower bound)** for Hermitian matrices
(`Eigenvalues.Basic` wrapper): if `(k : ℕ) + Fintype.card ι ≤ i + j + 1`, then
`hA.eigenvalues₀ i + hB.eigenvalues₀ j ≤ (hA.add hB).eigenvalues₀ k`. -/
theorem weyl_sum_le_eigenvalues₀_add {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j k : Fin (Fintype.card ι)} (hk : (k : ℕ) + Fintype.card ι ≤ i + j + 1) :
    hA.eigenvalues₀ i + hB.eigenvalues₀ j ≤ (hA.add hB).eigenvalues₀ k :=
  hA.le_eigenvalues₀_add hB hk

/-- Adding a positive semidefinite matrix never decreases any sorted eigenvalue of a Hermitian
matrix. -/
theorem eigenvalues₀_le_eigenvalues₀_add_of_posSemidef {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.PosSemidef)
    (i : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ i ≤ (hA.add hB.isHermitian).eigenvalues₀ i := by
  have hpos : 0 < Fintype.card ι := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let j : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt hpos one_pos⟩
  have hweyl := weyl_sum_le_eigenvalues₀_add hA hB.isHermitian (i := i) (j := j) (k := i) (by
    dsimp [j]; omega)
  linarith [hB.eigenvalues₀_nonneg j]

/-- **Strict nuclear-norm increase under nonzero constant rank-one shift**: if `0 < m`,
`N : Matrix (Fin m) (Fin n) ℝ` has zero column sums (`∀ j, ∑ i, N i j = 0`), and `β : Fin n → ℝ`
is nonzero, then `nuclearNorm N < nuclearNorm (N + Matrix.vecMulVec (fun _ ↦ 1) β)`. -/
theorem nuclearNorm_lt_nuclearNorm_add_const_vecMulVec {m n : ℕ} (hm : 0 < m)
    {N : Matrix (Fin m) (Fin n) ℝ} (hN : ∀ j, ∑ i, N i j = 0)
    {β : Fin n → ℝ} (hβ : β ≠ 0) :
    nuclearNorm N < nuclearNorm (N + Matrix.vecMulVec (fun _ ↦ 1) β) := by
  let Z := N + Matrix.vecMulVec (fun _ ↦ 1) β
  have hZZ : Zᵀ * Z = Nᵀ * N + (m : ℝ) • Matrix.vecMulVec β β := by
    ext j₁ j₂
    simp only [Z, transpose_add, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, transpose_apply, Matrix.vecMulVec_apply, one_mul]
    simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin m, β j₁ * N i j₂ = 0 := by rw [← Finset.mul_sum, hN j₂, mul_zero]
    have h2 : ∑ i : Fin m, N i j₁ * β j₂ = 0 := by rw [← Finset.sum_mul, hN j₁, zero_mul]
    have h3 : ∑ _i : Fin m, β j₁ * β j₂ = (m : ℝ) * (β j₁ * β j₂) := by simp
    rw [h1, h2, h3]
    ring
  have hGN : (Nᵀ * N).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self N
  have hGβ : ((m : ℝ) • Matrix.vecMulVec β β).PosSemidef := by
    let v : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ β j
    have hv : Matrix.vecMulVec β β = vᴴ * v := by
      ext j₁ j₂
      simp [v, Matrix.mul_apply, Matrix.vecMulVec_apply]
    rw [hv]
    exact (posSemidef_conjTranspose_mul_self v).smul (Nat.cast_nonneg m)
  have hle_sv : ∀ i : Fin n,
      (toEuclideanLin N).singularValues i ≤ (toEuclideanLin Z).singularValues i := fun i ↦ by
    have h1 := sq_singularValues_eq_eigenvalues₀_transpose_mul_self N i
    have h2 := sq_singularValues_eq_eigenvalues₀_transpose_mul_self Z i
    have heig := eigenvalues₀_le_eigenvalues₀_add_of_posSemidef hGN.isHermitian hGβ ⟨i.1, by simp⟩
    have h2' : (toEuclideanLin Z).singularValues i ^ 2 =
        (hGN.isHermitian.add hGβ.isHermitian).eigenvalues₀ ⟨i.1, by simp⟩ := by
      rw [h2]; congr 1
    have hsq_le : (toEuclideanLin N).singularValues i ^ 2 ≤
        (toEuclideanLin Z).singularValues i ^ 2 := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using h1.symm ▸ h2' ▸ heig
    exact (sq_le_sq₀ ((toEuclideanLin N).singularValues_nonneg _)
      ((toEuclideanLin Z).singularValues_nonneg _)).mp hsq_le
  have hβ_sum_pos : 0 < (m : ℝ) * ∑ j : Fin n, β j ^ 2 := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, β j₀ ≠ 0 := Function.ne_iff.mp hβ
    have hs_pos : 0 < ∑ j : Fin n, β j ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (β j)) (Finset.mem_univ j₀))
    exact mul_pos (Nat.cast_pos.mpr hm) hs_pos
  have hsum_sq_lt :
      ∑ i : Fin n, (toEuclideanLin N).singularValues i ^ 2 <
        ∑ i : Fin n, (toEuclideanLin Z).singularValues i ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    have hN_sq : ∑ i : Fin n, (toEuclideanLin N).singularValues i ^ 2 = (Nᵀ * N).trace := by
      rw [← frobenius_norm_sq_eq_trace_transpose_mul_self,
        frobenius_norm_sq_eq_sum_sq_singularValues]
      exact Fintype.sum_equiv (finCongr (Fintype.card_fin n)).symm _ _ fun _ ↦ rfl
    open scoped Matrix.Norms.Frobenius in
    have hZ_sq : ∑ i : Fin n, (toEuclideanLin Z).singularValues i ^ 2 = (Zᵀ * Z).trace := by
      rw [← frobenius_norm_sq_eq_trace_transpose_mul_self,
        frobenius_norm_sq_eq_sum_sq_singularValues]
      exact Fintype.sum_equiv (finCongr (Fintype.card_fin n)).symm _ _ fun _ ↦ rfl
    rw [hN_sq, hZ_sq, hZZ, trace_add, trace_smul, smul_eq_mul]
    have htrβ : (Matrix.vecMulVec β β).trace = ∑ j : Fin n, β j ^ 2 := by
      simp [Matrix.trace, Matrix.vecMulVec_apply, sq]
    rw [htrβ]
    linarith
  obtain ⟨j, hj⟩ : ∃ j : Fin n,
      (toEuclideanLin N).singularValues j < (toEuclideanLin Z).singularValues j := by
    by_contra hnot
    push Not at hnot
    have hge : ∑ i : Fin n, (toEuclideanLin Z).singularValues i ^ 2 ≤
        ∑ i : Fin n, (toEuclideanLin N).singularValues i ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀
        ((toEuclideanLin Z).singularValues_nonneg _) (hnot i) 2
    linarith
  have hsum_lt : ∑ i : Fin n, (toEuclideanLin N).singularValues i <
      ∑ i : Fin n, (toEuclideanLin Z).singularValues i :=
    Finset.sum_lt_sum (fun i _ ↦ hle_sv i) ⟨j, Finset.mem_univ j, hj⟩
  rw [nuclearNorm_eq_sum_singularValues, nuclearNorm_eq_sum_singularValues]
  refine (Fintype.sum_equiv (finCongr (Fintype.card_fin n)).symm _ _ fun _ ↦ rfl).symm.trans_lt ?_
  exact hsum_lt.trans_eq
    (Fintype.sum_equiv (finCongr (Fintype.card_fin n)).symm _ _ fun _ ↦ rfl)

end WeylAndStep3

/-! ### 2. Nuclear–Frobenius Inequality and Equality Characterization -/

section NuclearFrobenius

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_transpose_le {m d n : Type*} [Fintype m] [Fintype d]
    [Fintype n] [DecidableEq n] {B : Matrix m n ℝ}
    (hB : @Norm.norm (Matrix m n ℝ) instL2OpNormedAddCommGroup.toNorm B ≤ 1)
    (H : Matrix d n ℝ) : ‖B * Hᵀ‖ ≤ ‖H‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
    frobenius_norm_sq_eq_trace_transpose_mul_self]
  have h1 : ((B * Hᵀ)ᵀ * (B * Hᵀ)).trace =
      ∑ j : d, ‖B.toEuclideanLin (WithLp.toLp 2 (fun k ↦ H j k))‖ ^ 2 := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, toLpLin_apply, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq]
  have h2 : (Hᵀ * H).trace = ∑ j : d, ‖WithLp.toLp 2 (fun k ↦ H j k)‖ ^ 2 := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← sq]
    exact Finset.sum_comm
  rw [h1, h2]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let v := WithLp.toLp 2 (fun k : n ↦ H j k)
  have hle : ‖B.toEuclideanLin v‖ ≤ ‖v‖ := by
    have hop := ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) B).le_opNorm v
    change ‖B.toEuclideanLin v‖ ≤
      @Norm.norm (Matrix m n ℝ) instL2OpNormedAddCommGroup.toNorm B * ‖v‖ at hop
    exact hop.trans (mul_le_of_le_one_left (norm_nonneg v) hB)
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

open scoped Matrix.Norms.Frobenius in
/-- **Nuclear–Frobenius submultiplicativity**: for any conformable real matrices `W` and `H`,
`nuclearNorm (W * H) ≤ ‖W‖ * ‖H‖` under `Matrix.Norms.Frobenius`. -/
theorem nuclearNorm_mul_le_frobenius {m d n : Type*} [Fintype m] [Fintype d] [Fintype n]
    [DecidableEq n] (W : Matrix m d ℝ) (H : Matrix d n ℝ) :
    nuclearNorm (W * H) ≤ ‖W‖ * ‖H‖ := by
  obtain ⟨B, hB_op, hB_tr⟩ := exists_polar_factor_trace_eq (W * H)
  have htr : ⟪B * Hᵀ, W⟫_ℝ = nuclearNorm (W * H) := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, transpose_transpose, Matrix.mul_assoc, trace_mul_comm H,
      Matrix.mul_assoc Bᵀ, hB_tr]
  calc nuclearNorm (W * H)
      = ⟪B * Hᵀ, W⟫_ℝ := htr.symm
    _ ≤ ‖B * Hᵀ‖ * ‖W‖ := real_inner_le_norm _ _
    _ ≤ ‖H‖ * ‖W‖ := mul_le_mul_of_nonneg_right (frobenius_norm_mul_transpose_le hB_op H)
        (norm_nonneg W)
    _ = ‖W‖ * ‖H‖ := mul_comm _ _

open scoped Matrix.Norms.Frobenius in
private lemma exists_ordered_compactSVD_of_nuclearNorm_mul_eq_frobenius {m d n : ℕ}
    {W : Matrix (Fin m) (Fin d) ℝ} {H : Matrix (Fin d) (Fin n) ℝ}
    (hW : W ≠ 0) (hH : H ≠ 0) (heq : nuclearNorm (W * H) = ‖W‖ * ‖H‖) :
    ∃ (U₀ : Matrix (Fin m) (Fin (W * H).rank) ℝ)
      (V₀ : Matrix (Fin n) (Fin (W * H).rank) ℝ)
      (Q : Matrix (Fin d) (Fin (W * H).rank) ℝ)
      (σW σH : Fin (W * H).rank → ℝ) (k : ℝ),
      0 < k ∧ U₀ᵀ * U₀ = 1 ∧ V₀ᵀ * V₀ = 1 ∧ Qᵀ * Q = 1 ∧
      (∀ i, 0 < σH i) ∧ Antitone σH ∧ (∀ i, σW i = k * σH i) ∧
      W = U₀ * Matrix.diagonal σW * Qᵀ ∧
      H = Q * Matrix.diagonal σH * V₀ᵀ ∧
      W * H = U₀ * Matrix.diagonal (fun i ↦ σW i * σH i) * V₀ᵀ := by
  set r := (W * H).rank
  obtain ⟨U_r, Q_r, σ_WH, hUr, hQr, hσ_WH, hWH_svd⟩ := exists_compactSVD_pos (W * H)
  let B : Matrix (Fin m) (Fin n) ℝ := U_r * Q_rᵀ
  have hB_op : @Norm.norm (Matrix (Fin m) (Fin n) ℝ) instL2OpNormedAddCommGroup.toNorm B ≤ 1 :=
    l2_opNorm_mul_transpose_le_one_of_transpose_mul_self hUr hQr
  have hB_tr : (Bᵀ * (W * H)).trace = nuclearNorm (W * H) :=
    trace_transpose_mul_of_svd hUr hQr (fun i ↦ (hσ_WH i).le) hWH_svd
  have hBH_tr : ⟪B * Hᵀ, W⟫_ℝ = ‖W‖ * ‖H‖ := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, transpose_transpose, Matrix.mul_assoc, trace_mul_comm H,
      Matrix.mul_assoc Bᵀ, hB_tr, heq]
  have hBH_le : ‖B * Hᵀ‖ ≤ ‖H‖ := frobenius_norm_mul_transpose_le hB_op H
  have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW
  have hH_pos : 0 < ‖H‖ := norm_pos_iff.mpr hH
  have hBH_eq : ‖B * Hᵀ‖ = ‖H‖ := by
    refine le_antisymm hBH_le ?_
    have hcs : ‖W‖ * ‖H‖ ≤ ‖W‖ * ‖B * Hᵀ‖ :=
      (hBH_tr ▸ real_inner_le_norm (B * Hᵀ) W).trans_eq (mul_comm _ _)
    exact le_of_mul_le_mul_left hcs hW_pos
  let k : ℝ := ‖W‖ / ‖H‖
  have hk : 0 < k := div_pos hW_pos hH_pos
  have hW_eq : W = k • (B * Hᵀ) := by
    refine sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))
    rw [norm_sub_sq_real, real_inner_comm, frobenius_inner_smul_left, conj_trivial, norm_smul,
      Real.norm_of_nonneg hk.le, hBH_tr, hBH_eq]
    have hsq : k * ‖H‖ = ‖W‖ := div_mul_cancel₀ _ hH_pos.ne'
    nlinarith
  let P : Matrix (Fin n) (Fin n) ℝ := Q_r * Q_rᵀ
  have hPT : Pᵀ = P := by rw [transpose_mul, transpose_transpose]
  have hPP : P * P = P := by
    dsimp [P]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q_rᵀ Q_r, hQr, Matrix.one_mul]
  have hHP_norm : ‖H * P‖ ^ 2 = ‖H‖ ^ 2 := by
    have h1 : ‖H * P‖ ^ 2 = (H * P * Hᵀ).trace := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
      calc ((H * P)ᵀ * (H * P)).trace
          = (P * (Hᵀ * H * P)).trace := by simp only [transpose_mul, hPT, Matrix.mul_assoc]
        _ = ((Hᵀ * H * P) * P).trace := trace_mul_comm P _
        _ = (Hᵀ * (H * (P * P))).trace := by simp only [Matrix.mul_assoc]
        _ = (Hᵀ * (H * P)).trace := by rw [hPP]
        _ = (H * P * Hᵀ).trace := by rw [trace_mul_comm, Matrix.mul_assoc]
    have h2 : ‖B * Hᵀ‖ ^ 2 = (H * P * Hᵀ).trace := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_mul, transpose_transpose]
      calc ((H * Bᵀ) * (B * Hᵀ)).trace
          = (H * (Q_r * (U_rᵀ * U_r) * Q_rᵀ) * Hᵀ).trace := by
            simp only [B, transpose_mul, transpose_transpose, Matrix.mul_assoc]
        _ = (H * P * Hᵀ).trace := by rw [hUr, Matrix.mul_one]
    rw [h1, ← h2, hBH_eq]
  have hH_res : H - H * P = 0 := by
    refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
    have hsq : ‖H - H * P‖ ^ 2 = ‖H‖ ^ 2 - ‖H * P‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
        frobenius_norm_sq_eq_trace_transpose_mul_self]
      have h1 : ‖H * P‖ ^ 2 = (H * P * Hᵀ).trace := by
        rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
        calc ((H * P)ᵀ * (H * P)).trace
            = (P * (Hᵀ * H * P)).trace := by simp only [transpose_mul, hPT, Matrix.mul_assoc]
          _ = ((Hᵀ * H * P) * P).trace := trace_mul_comm P _
          _ = (Hᵀ * (H * (P * P))).trace := by simp only [Matrix.mul_assoc]
          _ = (Hᵀ * (H * P)).trace := by rw [hPP]
          _ = (H * P * Hᵀ).trace := by rw [trace_mul_comm, Matrix.mul_assoc]
      have hid : (H - H * P)ᵀ * (H - H * P) = Hᵀ * H - P * (Hᵀ * H) - (Hᵀ * H) * P +
          P * (Hᵀ * H) * P := by
        rw [transpose_sub, transpose_mul, hPT, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
        simp only [Matrix.mul_assoc]; abel
      have htr1 : (P * (Hᵀ * H)).trace = (H * P * Hᵀ).trace := by
        rw [← Matrix.mul_assoc, trace_mul_comm (P * Hᵀ) H, ← Matrix.mul_assoc H P Hᵀ]
      have htr2 : ((Hᵀ * H) * P).trace = (H * P * Hᵀ).trace := by
        rw [Matrix.mul_assoc Hᵀ H P, trace_mul_comm Hᵀ]
      have htr3 : (P * (Hᵀ * H) * P).trace = (H * P * Hᵀ).trace := by
        rw [trace_mul_comm _ P, ← Matrix.mul_assoc P P, hPP, htr1]
      rw [hid, trace_add, trace_sub, trace_sub, htr1, htr2, htr3, ← h1]; ring
    rw [hsq, hHP_norm, sub_self]
  have hH_eq : H = (H * Q_r) * Q_rᵀ := by
    have h0 := sub_eq_zero.mp hH_res
    simpa only [P, Matrix.mul_assoc] using h0
  let M : Matrix (Fin d) (Fin r) ℝ := H * Q_r
  have hr_d : r ≤ d := (Matrix.rank_mul_le_right W H).trans (by simpa using H.rank_le_card_height)
  have hM_rank : M.rank = r := by
    refine le_antisymm (by simpa using M.rank_le_card_width) ?_
    have hr_H : r ≤ H.rank := Matrix.rank_mul_le_right W H
    have hH_M : H.rank ≤ M.rank := by
      conv_lhs => rw [hH_eq]
      exact Matrix.rank_mul_le_left M Q_rᵀ
    exact hr_H.trans hH_M
  let D_raw := canonicalThinSVD M
  have hD_raw := isOrderedThinSVD_canonicalThinSVD M
  let D_M := D_raw.castRank (min_eq_right hr_d)
  have hD_M : D_M.IsCompactSVD M := hD_raw.1.castRank (min_eq_right hr_d)
  let Q := D_M.U
  let O := D_M.V
  let σH := D_M.s
  have hQ : Qᵀ * Q = 1 := isOrthonormalCols_iff.mp hD_M.1
  have hO : Oᵀ * O = 1 := isOrthonormalCols_iff.mp hD_M.2.1
  have hσH_pos : ∀ i : Fin r, 0 < σH i := fun i ↦ by
    change 0 < D_raw.s (Fin.cast (min_eq_right hr_d).symm i)
    rw [hD_raw.singularValues_pos_iff_lt_rank, hM_rank]
    exact i.isLt
  have hσH_anti : Antitone σH := fun i j hij ↦ hD_raw.2 hij
  have hM_eq : M = Q * Matrix.diagonal σH * Oᵀ := hD_M.2.2.2
  let U₀ : Matrix (Fin m) (Fin r) ℝ := U_r * O
  let V₀ : Matrix (Fin n) (Fin r) ℝ := Q_r * O
  let σW : Fin r → ℝ := fun i ↦ k * σH i
  have hW_out : W = U₀ * Matrix.diagonal σW * Qᵀ := by
    calc W = k • (U_r * Q_rᵀ * Hᵀ) := by simpa only [B, Matrix.mul_assoc] using hW_eq
      _ = k • (U_r * Mᵀ) := by simp only [M, transpose_mul, Matrix.mul_assoc]
      _ = k • (U_r * (O * Matrix.diagonal σH * Qᵀ)) := by
            rw [hM_eq, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
            simp only [Matrix.mul_assoc]
      _ = U₀ * Matrix.diagonal σW * Qᵀ := by
            have hdiag : Matrix.diagonal σW = k • Matrix.diagonal σH := by
              ext a b; by_cases hab : a = b <;> simp [hab, σW]
            rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
            simp only [U₀, Matrix.mul_assoc]
  have hH_out : H = Q * Matrix.diagonal σH * V₀ᵀ := by
    calc H = M * Q_rᵀ := hH_eq
      _ = Q * Matrix.diagonal σH * V₀ᵀ := by
            rw [hM_eq]
            simp only [V₀, transpose_mul, Matrix.mul_assoc]
  refine ⟨U₀, V₀, Q, σW, σH, k, hk, ?_, ?_, hQ, hσH_pos, hσH_anti, fun _ ↦ rfl, hW_out,
    hH_out, ?_⟩
  · calc U₀ᵀ * U₀ = Oᵀ * (U_rᵀ * U_r) * O := by simp only [U₀, transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUr, Matrix.mul_one, hO]
  · calc V₀ᵀ * V₀ = Oᵀ * (Q_rᵀ * Q_r) * O := by simp only [V₀, transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hQr, Matrix.mul_one, hO]
  · calc W * H = (U₀ * Matrix.diagonal σW * Qᵀ) * (Q * Matrix.diagonal σH * V₀ᵀ) := by
            rw [hW_out, hH_out]
      _ = U₀ * (Matrix.diagonal σW * (Qᵀ * Q) * Matrix.diagonal σH) * V₀ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U₀ * Matrix.diagonal (fun i ↦ σW i * σH i) * V₀ᵀ := by
            rw [hQ, Matrix.mul_one, Matrix.diagonal_mul_diagonal]

open scoped Matrix.Norms.Frobenius in
/-- **Compact-SVD factor alignment at Nuclear–Frobenius equality**: when `W ≠ 0`, `H ≠ 0`, and
`nuclearNorm (W * H) = ‖W‖ * ‖H‖`, `W` and `H` share a common orthonormal inner factor `Q` of
width `r = (W * H).rank` with strictly positive proportional singular values `σW i = k * σH i`. -/
theorem exists_compactSVD_of_nuclearNorm_mul_eq_frobenius {m d n : ℕ}
    {W : Matrix (Fin m) (Fin d) ℝ} {H : Matrix (Fin d) (Fin n) ℝ}
    (hW : W ≠ 0) (hH : H ≠ 0) (heq : nuclearNorm (W * H) = ‖W‖ * ‖H‖) :
    ∃ (U₀ : Matrix (Fin m) (Fin (W * H).rank) ℝ)
      (V₀ : Matrix (Fin n) (Fin (W * H).rank) ℝ)
      (Q : Matrix (Fin d) (Fin (W * H).rank) ℝ)
      (σW σH : Fin (W * H).rank → ℝ) (k : ℝ),
      0 < k ∧ U₀ᵀ * U₀ = 1 ∧ V₀ᵀ * V₀ = 1 ∧ Qᵀ * Q = 1 ∧
      (∀ i, 0 < σH i) ∧ (∀ i, σW i = k * σH i) ∧
      W = U₀ * Matrix.diagonal σW * Qᵀ ∧
      H = Q * Matrix.diagonal σH * V₀ᵀ ∧
      W * H = U₀ * Matrix.diagonal (fun i ↦ σW i * σH i) * V₀ᵀ := by
  obtain ⟨U₀, V₀, Q, σW, σH, k, hk, hU₀, hV₀, hQ, hσH_pos, -, hσW, hW_eq, hH_eq, hWH_eq⟩ :=
    exists_ordered_compactSVD_of_nuclearNorm_mul_eq_frobenius hW hH heq
  exact ⟨U₀, V₀, Q, σW, σH, k, hk, hU₀, hV₀, hQ, hσH_pos, hσW, hW_eq, hH_eq, hWH_eq⟩

open scoped Matrix.Norms.Frobenius in
/-- **Nuclear–Frobenius equality characterization**: for nonzero real matrices `W` (`m × d`) and
`H` (`d × n`), `nuclearNorm (W * H) = ‖W‖ * ‖H‖` if and only if `W` and `H` share the inner
orthogonal factor `V` in full SVDs, have the same rank `r`, and have proportional singular
values `s_i(W) = k * s_i(H)` (`0 < k`). -/
theorem nuclearNorm_mul_eq_frobenius_iff {m d n : ℕ}
    {W : Matrix (Fin m) (Fin d) ℝ} {H : Matrix (Fin d) (Fin n) ℝ}
    (hW : W ≠ 0) (hH : H ≠ 0) :
    nuclearNorm (W * H) = ‖W‖ * ‖H‖ ↔
      ∃ (r : ℕ) (k : ℝ) (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin d) (Fin d) ℝ)
        (Q : Matrix (Fin n) (Fin n) ℝ) (sW : Fin (min m d) → ℝ) (sH : Fin (min d n) → ℝ),
        0 < k ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ Qᵀ * Q = 1 ∧
        (∀ i, 0 ≤ sW i) ∧ Antitone sW ∧ (∀ i, 0 ≤ sH i) ∧ Antitone sH ∧
        W = U * rectDiag sW * Vᵀ ∧ H = V * rectDiag sH * Qᵀ ∧
        W.rank = r ∧ H.rank = r ∧
        ∀ i : Fin r,
          (toEuclideanLin W).singularValues i = k * (toEuclideanLin H).singularValues i := by
  constructor
  · intro heq
    let r : ℕ := (W * H).rank
    obtain ⟨U₀, V₀, Q₀, σW, σH, k, hk, hU₀, hV₀, hQ₀, hσH_pos, hσH_anti, hσW, hW_eq, hH_eq, -⟩ :=
      exists_ordered_compactSVD_of_nuclearNorm_mul_eq_frobenius hW hH heq
    have hrm : r ≤ m := rank_le_of_transpose_mul_self_eq_one hU₀
    have hrd : r ≤ d := rank_le_of_transpose_mul_self_eq_one hQ₀
    have hrn : r ≤ n := rank_le_of_transpose_mul_self_eq_one hV₀
    obtain ⟨U, hU, hUsub⟩ := exists_orthogonal_extension hrm hU₀
    obtain ⟨V, hV, hVsub⟩ := exists_orthogonal_extension hrd hQ₀
    obtain ⟨Q, hQ, hQsub⟩ := exists_orthogonal_extension hrn hV₀
    let sW : Fin (min m d) → ℝ := fun i ↦ if h : i.1 < r then σW ⟨i.1, h⟩ else 0
    let sH : Fin (min d n) → ℝ := fun i ↦ if h : i.1 < r then σH ⟨i.1, h⟩ else 0
    have hsW_nn : ∀ i, 0 ≤ sW i := fun i ↦ by
      dsimp [sW]; split_ifs with h
      · rw [hσW ⟨i.1, h⟩]; exact mul_nonneg hk.le (hσH_pos ⟨i.1, h⟩).le
      · exact le_rfl
    have hsH_nn : ∀ i, 0 ≤ sH i := fun i ↦ by
      dsimp [sH]; split_ifs with h
      · exact (hσH_pos ⟨i.1, h⟩).le
      · exact le_rfl
    have hsH_anti : Antitone sH := fun i j hij ↦ by
      dsimp [sH]
      by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
      · rw [dite_eq_left hi, dite_eq_left hj]; exact hσH_anti hij
      · rw [dite_eq_left hi, dite_eq_right hj]; exact (hσH_pos ⟨i.1, hi⟩).le
      · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hij) hj) hi
      · rw [dite_eq_right hi, dite_eq_right hj]
    have hsW_anti : Antitone sW := fun i j hij ↦ by
      dsimp [sW]
      by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
      · rw [dite_eq_left hi, dite_eq_left hj, hσW ⟨i.1, hi⟩, hσW ⟨j.1, hj⟩]
        exact mul_le_mul_of_nonneg_left (hσH_anti hij) hk.le
      · rw [dite_eq_left hi, dite_eq_right hj, hσW ⟨i.1, hi⟩]
        exact mul_nonneg hk.le (hσH_pos ⟨i.1, hi⟩).le
      · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hij) hj) hi
      · rw [dite_eq_right hi, dite_eq_right hj]
    have hW_full : W = U * rectDiag sW * Vᵀ := by
      rw [mul_rectDiag_mul_transpose_of_submatrix hrm hrd U V σW, hUsub, hVsub]
      exact hW_eq
    have hH_full : H = V * rectDiag sH * Qᵀ := by
      rw [mul_rectDiag_mul_transpose_of_submatrix hrd hrn V Q σH, hVsub, hQsub]
      exact hH_eq
    have hW_rank : W.rank = r := by
      have hthin := ((isFullSVD_iff_rectDiag U V sW W).mpr
        ⟨hU, hV, hsW_nn, hsW_anti, hW_full⟩).toOrderedThinSVD
      rw [← hthin.card_pos_eq_rank]
      have hfilt :
          (Finset.univ.filter fun i : Fin (min m d) ↦
            0 < (⟨U, sW, V⟩ : FullSVD m d).toThin.s i) =
          Finset.univ.filter fun i : Fin (min m d) ↦ i.1 < r := by
        ext i
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, FullSVD.toThin_s, sW]
        by_cases h : i.1 < r
        · rw [dite_eq_left h]
          exact iff_of_true (by rw [hσW ⟨i.1, h⟩]; exact mul_pos hk (hσH_pos _)) h
        · rw [dite_eq_right h]; simp [h]
      rw [hfilt, Fin.card_filter_val_lt, min_eq_right (le_min hrm hrd)]
    have hH_rank : H.rank = r := by
      have hthin := ((isFullSVD_iff_rectDiag V Q sH H).mpr
        ⟨hV, hQ, hsH_nn, hsH_anti, hH_full⟩).toOrderedThinSVD
      rw [← hthin.card_pos_eq_rank]
      have hfilt :
          (Finset.univ.filter fun i : Fin (min d n) ↦
            0 < (⟨V, sH, Q⟩ : FullSVD d n).toThin.s i) =
          Finset.univ.filter fun i : Fin (min d n) ↦ i.1 < r := by
        ext i
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, FullSVD.toThin_s, sH]
        by_cases h : i.1 < r
        · rw [dite_eq_left h]; exact iff_of_true (hσH_pos _) h
        · rw [dite_eq_right h]; simp [h]
      rw [hfilt, Fin.card_filter_val_lt, min_eq_right (le_min hrd hrn)]
    refine ⟨r, k, U, V, Q, sW, sH, hk, hU, hV, hQ, hsW_nn, hsW_anti, hsH_nn, hsH_anti,
      hW_full, hH_full, hW_rank, hH_rank, fun i ↦ ?_⟩
    have hiW : i.1 < min m d := lt_of_lt_of_le i.2 (le_min hrm hrd)
    have hiH : i.1 < min d n := lt_of_lt_of_le i.2 (le_min hrd hrn)
    rw [singularValues_eq_of_rectDiag hU hV hsW_nn hsW_anti hW_full ⟨i.1, hiW⟩,
      singularValues_eq_of_rectDiag hV hQ hsH_nn hsH_anti hH_full ⟨i.1, hiH⟩]
    simp only [sW, sH, i.2, ↓reduceDIte]
    exact hσW i
  · rintro ⟨r, k, U, V, Q, sW, sH, hk, hU, hV, hQ, hsW_nn, hsW_anti, hsH_nn, hsH_anti,
      hW_full, hH_full, hW_rank, hH_rank, hprop⟩
    have hrW : r ≤ min m d := by
      rw [← hW_rank]
      exact le_min (by simpa using W.rank_le_card_height) (by simpa using W.rank_le_card_width)
    have hrH : r ≤ min d n := by
      rw [← hH_rank]
      exact le_min (by simpa using H.rank_le_card_height) (by simpa using H.rank_le_card_width)
    have hrmn : r ≤ min m n :=
      le_min (hrW.trans (min_le_left m d)) (hrH.trans (min_le_right d n))
    have hrd : r ≤ d := hrW.trans (min_le_right m d)
    have hsW_eq : ∀ i : Fin (min m d), sW i = (toEuclideanLin W).singularValues i := fun i ↦
      (singularValues_eq_of_rectDiag hU hV hsW_nn hsW_anti hW_full i).symm
    have hsH_eq : ∀ i : Fin (min d n), sH i = (toEuclideanLin H).singularValues i := fun i ↦
      (singularValues_eq_of_rectDiag hV hQ hsH_nn hsH_anti hH_full i).symm
    have hsW_zero : ∀ j : Fin (min m d), r ≤ j.1 → sW j = 0 := fun j hj ↦ by
      rw [hsW_eq j, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← rank_eq_finrank_range_toEuclideanLin, hW_rank]
      exact hj
    let sWH : Fin (min m n) → ℝ := fun j ↦
      if j.1 < r then k * (toEuclideanLin H).singularValues j ^ 2 else 0
    have hrect_mul : rectDiag sW * rectDiag sH = rectDiag sWH := by
      ext i j
      rw [Matrix.mul_apply]
      by_cases hij : i.1 = j.1
      · rw [rectDiag_apply_same hij]
        by_cases hir : i.1 < r
        · have hid : i.1 < d := lt_of_lt_of_le hir hrd
          rw [Finset.sum_eq_single ⟨i.1, hid⟩]
          · rw [rectDiag_apply_same (i := i) (j := ⟨i.1, hid⟩) rfl,
              rectDiag_apply_same (i := ⟨i.1, hid⟩) (j := j) hij, hsW_eq, hsH_eq]
            simp only [sWH, hir, ↓reduceIte]
            have hp := hprop ⟨i.1, hir⟩
            dsimp at hp
            rw [hp]; ring
          · intro t _ ht
            have hne : i.1 ≠ t.1 := fun e ↦ ht (Fin.ext e.symm)
            rw [rectDiag_apply_ne hne, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp only [sWH, hir, ↓reduceIte]
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          by_cases hit : i.1 = t.1
          · rw [rectDiag_apply_same (i := i) (j := t) hit,
              hsW_zero ⟨i.1, Nat.lt_min.2 ⟨i.2, hit ▸ t.2⟩⟩ (Nat.le_of_not_lt hir), zero_mul]
          · rw [rectDiag_apply_ne hit, zero_mul]
      · rw [rectDiag_apply_ne hij]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        by_cases hit : i.1 = t.1
        · have htj : t.1 ≠ j.1 := fun e ↦ hij (hit.trans e)
          rw [rectDiag_apply_ne htj, mul_zero]
        · rw [rectDiag_apply_ne hit, zero_mul]
    have hWH_eq : W * H = U * rectDiag sWH * Qᵀ := by
      calc W * H = (U * rectDiag sW * Vᵀ) * (V * rectDiag sH * Qᵀ) := by rw [hW_full, hH_full]
        _ = U * (rectDiag sW * (Vᵀ * V) * rectDiag sH) * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = U * rectDiag sWH * Qᵀ := by rw [hV, Matrix.mul_one, hrect_mul]
    have hsWH_nn : ∀ j, 0 ≤ sWH j := fun j ↦ by
      dsimp [sWH]; split_ifs
      · exact mul_nonneg hk.le (sq_nonneg _)
      · exact le_rfl
    have hnn_WH :
        nuclearNorm (W * H) = k * ∑ i : Fin r, (toEuclideanLin H).singularValues i ^ 2 := by
      rw [hWH_eq, nuclearNorm_mul_transpose_of_transpose_mul_self hQ,
        nuclearNorm_mul_left_of_transpose_mul_self hU, nuclearNorm_rectDiag hsWH_nn]
      rw [← Finset.sum_filter_of_ne (p := fun j : Fin (min m n) ↦ j.1 < r)
        (fun j _ hj ↦ by by_contra hlt; exact hj (by simp [sWH, hlt]))]
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
        (fun i _ ↦ ⟨Fin.castLE hrmn i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩,
          Fin.ext rfl⟩)
        (fun j hj ↦ by simp [sWH, (Finset.mem_filter.mp hj).2])
    have hH_frob_sq : ‖H‖ ^ 2 = ∑ i : Fin r, (toEuclideanLin H).singularValues i ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq_singularValues]
      rw [← Finset.sum_filter_of_ne (p := fun j : Fin (Fintype.card (Fin n)) ↦ j.1 < r)
        (fun j _ hj ↦ by
          by_contra hlt
          have h0 : (toEuclideanLin H).singularValues j = 0 := by
            rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
              ← rank_eq_finrank_range_toEuclideanLin, hH_rank]
            exact Nat.le_of_not_lt hlt
          exact hj (by simp [h0]))]
      refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
        (fun i _ ↦ ⟨⟨i.1, by simp [lt_of_lt_of_le i.2 (hrH.trans (min_le_right d n))]⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hW_frob_sq : ‖W‖ ^ 2 = k ^ 2 * ‖H‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq_singularValues, hH_frob_sq, Finset.mul_sum]
      rw [← Finset.sum_filter_of_ne (p := fun j : Fin (Fintype.card (Fin d)) ↦ j.1 < r)
        (fun j _ hj ↦ by
          by_contra hlt
          have h0 : (toEuclideanLin W).singularValues j = 0 := by
            rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
              ← rank_eq_finrank_range_toEuclideanLin, hW_rank]
            exact Nat.le_of_not_lt hlt
          exact hj (by simp [h0]))]
      refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
        (fun i _ ↦ ⟨⟨i.1, by simp [lt_of_lt_of_le i.2 hrd]⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
        (fun j hj ↦ by
          have hjr : j.1 < r := (Finset.mem_filter.mp hj).2
          have hp := hprop ⟨j.1, hjr⟩
          dsimp at hp
          rw [hp]; ring)
    have hW_frob : ‖W‖ = k * ‖H‖ :=
      (sq_eq_sq₀ (norm_nonneg W) (mul_nonneg hk.le (norm_nonneg H))).mp (by
        rw [mul_pow, hW_frob_sq])
    rw [hnn_WH, hW_frob, mul_assoc, ← sq, hH_frob_sq]

end NuclearFrobenius


end Papers.arxiv_2605_12756
