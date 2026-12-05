module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bethan Evans, Jared Tanner, "Theory of
   Minimal Weight Perturbations in Deep Networks and its Applications for Low-Rank Activated
   Backdoor Attacks", arXiv:2601.16880 (v2), https://arxiv.org/abs/2601.16880. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2601_16880.Defs

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Final-Layer Low-Rank Approximation and Backdoor Margin Shift

This module formalizes Section 5 (`low_rank.tex`) and the normalized output energy decomposition of
Appendix F.1 (`appendix.tex:898-957`) from Bethan Evans and Jared Tanner, *Theory of Minimal Weight
Perturbations in Deep Networks and its Applications for Low-Rank Activated Backdoor Attacks*
(`arXiv:2601.16880v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_16880.leftTopSubmatrix`, `rightTopSubmatrix`, `topSigmaDiag`,
  `svdRankApprox`, `leftSingProj`, `rightSingProj`, `svdTail`: top-`k` singular submatrices
  `U_k, V_k`, truncated diagonal `Σ_k`, rank-`k` SVD approximation `W_k = U_k Σ_k V_kᵀ`,
  orthogonal projectors `P_{U_k} = U_k U_kᵀ` and `P_{V_k} = V_k V_kᵀ`, and discarded tail
  `ΔW_{tail,k} = W - W_k`.
* `Papers.arxiv_2601_16880.svdTail_eq_compl_proj`, `svdTail_eq_sum_vecMulVec`,
  `svdTail_eq_sum_vecMulVec_lt_rank`: residual projector factorization
  `ΔW_{tail,k} = (I - P_{U_k}) W (I - P_{V_k})` and outer-product singular-mode expansions.
* `Papers.arxiv_2601_16880.marginShift`, `cor_low_rank_input_orthogonality`,
  `cor_low_rank_output_orthogonality`, `cor_low_rank_flip`, `cor_low_rank_attack_network`:
  margin shift `s_k = δᵀ ΔW_{tail,k} z` and all three parts of Corollary 5.1 together with the
  multi-layer feedforward network specialization via `perturbLayer`.
* `Papers.arxiv_2601_16880.lipschitzWith_mulVec_frobenius`,
  `remark_low_rank_margin_consistency`, `remark_low_rank_flip_margin_bound`: Remark 5.2 showing
  `W ↦ W z` is `‖z‖_2`-Lipschitz under the Frobenius norm and consistent with the `p = 2`
  margin–robustness bound `γ ≤ √2 ‖z‖_2 ‖ΔW_{tail,k}‖_F`.
* `Papers.arxiv_2601_16880.normalizedOutputEnergy`, `norm_sq_mulVec_eq_add_svdTail`,
  `normalizedOutputEnergy_mul_frobenius_sq_eq_add`: Appendix F.1 scale-free output energy
  `E(W, z)` and its exact orthogonal decomposition across `W_k` and `ΔW_{tail,k}`.
* `Papers.arxiv_2601_16880.lowRankBackdoor_joint_nonvacuity`: explicit 3-layer, 3-class
  `LeakyReLU_{1/2}` network witnessing simultaneous clean preservation (`s_1 < m_0`) and
  truncation-activated backdoor flipping (`m_0 < s_1`) at rank `k = 1`.

## Source correspondence

* Corollary (`\label{cor:low-rank-attack}`, `low_rank.tex:4-71`): `svdRankApprox`, `svdTail`,
  `svdTail_eq_compl_proj`, `marginShift`, `marginShift_eq_compl_proj`, `marginShift_eq_tail_sum`,
  `cor_low_rank_input_orthogonality`, `cor_low_rank_output_orthogonality`, `cor_low_rank_flip`,
  `cor_low_rank_attack_network`.
* Remark (`low_rank.tex:73-75`): `lipschitzWith_mulVec_frobenius`,
  `remark_low_rank_margin_consistency`, `remark_low_rank_flip_margin_bound`.
* Normalized per-sample squared-output energy (`appendix.tex:901-906`): `normalizedOutputEnergy`,
  `normalizedOutputEnergy_nonneg`, `normalizedOutputEnergy_le_one`,
  `norm_sq_mulVec_eq_add_svdTail`, `normalizedOutputEnergy_mul_frobenius_sq_eq_add`.
-/

public section

namespace Papers.arxiv_2601_16880

open scoped Matrix

/-! ### 1. Top-`k` SVD Truncation, Singular Subspace Projectors, and Tail Identities -/

/-- Top-`k` left singular vector submatrix `U_k ∈ ℝ^{c × k}` extracted from `D : Matrix.FullSVD c d`
for `k ≤ min c d` (`low_rank.tex:12-20`). -/
def leftTopSubmatrix {c d : ℕ} (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d) :
    Matrix (Fin c) (Fin k) ℝ :=
  D.U.submatrix id (Fin.castLE (hk.trans (min_le_left c d)))

theorem leftTopSubmatrix_def {c d : ℕ} (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d) :
    leftTopSubmatrix D hk = D.U.submatrix id (Fin.castLE (hk.trans (min_le_left c d))) := by rfl

@[simp, grind =]
theorem leftTopSubmatrix_apply {c d : ℕ} (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d)
    (r : Fin c) (j : Fin k) :
    leftTopSubmatrix D hk r j = D.U r (Fin.castLE (hk.trans (min_le_left c d)) j) := by rfl

/-- Top-`k` right singular vector submatrix `V_k ∈ ℝ^{d × k}` extracted from
`D : Matrix.FullSVD c d` for `k ≤ min c d` (`low_rank.tex:12-20`). -/
def rightTopSubmatrix {c d : ℕ} (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d) :
    Matrix (Fin d) (Fin k) ℝ :=
  D.V.submatrix id (Fin.castLE (hk.trans (min_le_right c d)))

theorem rightTopSubmatrix_def {c d : ℕ} (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d) :
    rightTopSubmatrix D hk = D.V.submatrix id (Fin.castLE (hk.trans (min_le_right c d))) := by rfl

@[simp, grind =]
theorem rightTopSubmatrix_apply {c d : ℕ} (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d)
    (q : Fin d) (j : Fin k) :
    rightTopSubmatrix D hk q j = D.V q (Fin.castLE (hk.trans (min_le_right c d)) j) := by rfl

/-- Diagonal matrix `Σ_k ∈ ℝ^{k × k}` of the top `k` singular values (`low_rank.tex:12`). -/
def topSigmaDiag {c d : ℕ} (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i : Fin k ↦ D.s (Fin.castLE hk i)

theorem topSigmaDiag_def {c d : ℕ} (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d) :
    topSigmaDiag D hk = Matrix.diagonal fun i : Fin k ↦ D.s (Fin.castLE hk i) := by rfl

/-- Rank-`k` SVD truncation `W_k = U_k Σ_k V_kᵀ` (`low_rank.tex:12`). -/
def svdRankApprox {c d : ℕ} (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d) :
    Matrix (Fin c) (Fin d) ℝ :=
  leftTopSubmatrix D hk * topSigmaDiag D hk * (rightTopSubmatrix D hk)ᵀ

theorem svdRankApprox_def {c d : ℕ} (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d) :
    svdRankApprox D hk =
      leftTopSubmatrix D hk * topSigmaDiag D hk * (rightTopSubmatrix D hk)ᵀ := by rfl

/-- Orthogonal projector `P_{U_k} = U_k U_kᵀ` onto the top-`k` left singular subspace
(`low_rank.tex:19-20`). -/
def leftSingProj {c d : ℕ} (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d) :
    Matrix (Fin c) (Fin c) ℝ :=
  leftTopSubmatrix D hk * (leftTopSubmatrix D hk)ᵀ

theorem leftSingProj_def {c d : ℕ} (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d) :
    leftSingProj D hk = leftTopSubmatrix D hk * (leftTopSubmatrix D hk)ᵀ := by rfl

/-- Orthogonal projector `P_{V_k} = V_k V_kᵀ` onto the top-`k` right singular subspace
(`low_rank.tex:19-20`). -/
def rightSingProj {c d : ℕ} (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d) :
    Matrix (Fin d) (Fin d) ℝ :=
  rightTopSubmatrix D hk * (rightTopSubmatrix D hk)ᵀ

theorem rightSingProj_def {c d : ℕ} (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d) :
    rightSingProj D hk = rightTopSubmatrix D hk * (rightTopSubmatrix D hk)ᵀ := by rfl

/-- Discarded singular tail `ΔW_{tail,k} = W - W_k` (`low_rank.tex:14-16`). -/
def svdTail {c d : ℕ} (W : Matrix (Fin c) (Fin d) ℝ) (D : Matrix.FullSVD c d) {k : ℕ}
    (hk : k ≤ min c d) : Matrix (Fin c) (Fin d) ℝ :=
  W - svdRankApprox D hk

theorem svdTail_def {c d : ℕ} (W : Matrix (Fin c) (Fin d) ℝ) (D : Matrix.FullSVD c d) {k : ℕ}
    (hk : k ≤ min c d) :
    svdTail W D hk = W - svdRankApprox D hk := by rfl

@[simp]
theorem svdRankApprox_add_svdTail {c d : ℕ} (W : Matrix (Fin c) (Fin d) ℝ) (D : Matrix.FullSVD c d)
    {k : ℕ} (hk : k ≤ min c d) :
    svdRankApprox D hk + svdTail W D hk = W :=
  add_sub_cancel _ _

private theorem submatrix_castLE_transpose_mul_self {m k : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hkm : k ≤ m) :
    (Q.submatrix id (Fin.castLE hkm))ᵀ * Q.submatrix id (Fin.castLE hkm) = 1 := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_unitaryGroup_iff'.mp hQ)
  ext i j
  have h1 : ((Q.submatrix id (Fin.castLE hkm))ᵀ * Q.submatrix id (Fin.castLE hkm)) i j =
      (Qᵀ * Q) (Fin.castLE hkm i) (Fin.castLE hkm j) := by
    simp [Matrix.mul_apply]
  rw [h1, hQtQ, Matrix.one_apply, Matrix.one_apply]
  simp [Fin.ext_iff]

private theorem topProj_mul_col_of_lt {m k : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hkm : k ≤ m) {i : Fin m} (hi : i.1 < k) :
    let Qk := Q.submatrix id (Fin.castLE hkm)
    (Qk * Qkᵀ) *ᵥ (fun r ↦ Q r i) = fun r ↦ Q r i := by
  intro Qk
  have hcol : (fun r ↦ Q r i) = Qk *ᵥ Pi.single ⟨i.1, hi⟩ 1 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Qk, Matrix.submatrix_apply, id_eq, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  rw [hcol, Matrix.mulVec_mulVec, Matrix.mul_assoc Qk Qkᵀ Qk,
    submatrix_castLE_transpose_mul_self hQ hkm, Matrix.mul_one]

private theorem topProj_mul_col_of_le {m k : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hkm : k ≤ m) {i : Fin m} (hi : k ≤ i.1) :
    let Qk := Q.submatrix id (Fin.castLE hkm)
    (Qk * Qkᵀ) *ᵥ (fun r ↦ Q r i) = 0 := by
  intro Qk
  have hQtQ : Qᵀ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ
  suffices hsub : Qkᵀ *ᵥ (fun r ↦ Q r i) = 0 by
    rw [← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero]
  ext j
  have hne : Fin.castLE hkm j ≠ i := by
    intro hEq
    have hjlt : j.1 < k := j.2
    have hval : j.1 = i.1 := congr_arg Fin.val hEq
    omega
  have hentry : (Qkᵀ *ᵥ (fun r ↦ Q r i)) j = (Qᵀ * Q) (Fin.castLE hkm j) i := by
    simp [Qk, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hentry, hQtQ, Matrix.one_apply_ne hne, Pi.zero_apply]

private theorem dotProduct_mulVec_left {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : n → ℝ) (v : m → ℝ) :
    dotProduct (A *ᵥ u) v = dotProduct u (Aᵀ *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private theorem compl_topProj_mulVec_eq_zero_iff {m k : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hkm : k ≤ m) (x : Fin m → ℝ) :
    let P := Q.submatrix id (Fin.castLE hkm) * (Q.submatrix id (Fin.castLE hkm))ᵀ
    (1 - P) *ᵥ x = 0 ↔ ∀ i : Fin m, k ≤ i.1 → dotProduct (fun r ↦ Q r i) x = 0 := by
  intro P
  have hQQt : Q * Qᵀ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ
  have hP_symm : Pᵀ = P := by
    simp [P]
  constructor
  · intro hx i hi
    have hdot : dotProduct (fun r ↦ Q r i) ((1 - P) *ᵥ x) = 0 := by
      rw [hx, dotProduct_zero]
    have hcol : (1 - P) *ᵥ (fun r ↦ Q r i) = fun r ↦ Q r i := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, topProj_mul_col_of_le hQ hkm hi, sub_zero]
    have hsym : (1 - P)ᵀ = 1 - P := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, hP_symm]
    calc
      dotProduct (fun r ↦ Q r i) x
          = dotProduct ((1 - P) *ᵥ (fun r ↦ Q r i)) x := by rw [hcol]
      _ = dotProduct (fun r ↦ Q r i) ((1 - P)ᵀ *ᵥ x) :=
            dotProduct_mulVec_left (1 - P) (fun r ↦ Q r i) x
      _ = dotProduct (fun r ↦ Q r i) ((1 - P) *ᵥ x) := by rw [hsym]
      _ = 0 := hdot
  · intro horth
    ext r
    have h1 : ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ x) r =
        ∑ i : Fin m, Q r i * dotProduct (fun q ↦ Q q i) x := by
      rw [← hQQt]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
        mul_assoc]
      exact Finset.sum_comm
    have hP : (P *ᵥ x) r =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k),
          Q r i * dotProduct (fun q ↦ Q q i) x := by
      have hPlhs : (P *ᵥ x) r =
          ∑ j : Fin k, Q r (Fin.castLE hkm j) *
            dotProduct (fun q ↦ Q q (Fin.castLE hkm j)) x := by
        simp only [P, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.submatrix_apply, id_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [hPlhs]
      refine Finset.sum_bij (fun j _ ↦ Fin.castLE hkm j) ?_ ?_ ?_ ?_
      · intro j _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
      · intro j₁ _ j₂ _ hEq
        exact Fin.castLE_injective hkm hEq
      · intro i hi
        exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _
        rfl
    rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, h1, hP]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun i : Fin m ↦ i.1 < k) (fun i : Fin m ↦ Q r i * dotProduct (fun q ↦ Q q i) x)).symm
    rw [hsplit, add_sub_cancel_left]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hki : k ≤ i.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
    rw [horth i hki, mul_zero]

theorem isSymm_leftSingProj {c d : ℕ} (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d) :
    (leftSingProj D hk).IsSymm := by
  rw [Matrix.IsSymm, leftSingProj, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem isIdempotentElem_leftSingProj {c d : ℕ} {W : Matrix (Fin c) (Fin d) ℝ}
    {D : Matrix.FullSVD c d} (hD : D.IsFullSVD W) {k : ℕ} (hk : k ≤ min c d) :
    IsIdempotentElem (leftSingProj D hk) := by
  have hU : D.U ∈ Matrix.orthogonalGroup (Fin c) ℝ := ((Matrix.FullSVD.isFullSVD_iff D W).mp hD).1
  rw [IsIdempotentElem, leftSingProj, Matrix.mul_assoc,
    ← Matrix.mul_assoc (leftTopSubmatrix D hk)ᵀ, leftTopSubmatrix_def,
    submatrix_castLE_transpose_mul_self hU (hk.trans (min_le_left c d)), Matrix.one_mul,
    ← leftTopSubmatrix_def D hk]

theorem isSymm_rightSingProj {c d : ℕ} (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d) :
    (rightSingProj D hk).IsSymm := by
  rw [Matrix.IsSymm, rightSingProj, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem isIdempotentElem_rightSingProj {c d : ℕ} {W : Matrix (Fin c) (Fin d) ℝ}
    {D : Matrix.FullSVD c d} (hD : D.IsFullSVD W) {k : ℕ} (hk : k ≤ min c d) :
    IsIdempotentElem (rightSingProj D hk) := by
  have hV : D.V ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    ((Matrix.FullSVD.isFullSVD_iff D W).mp hD).2.1
  rw [IsIdempotentElem, rightSingProj, Matrix.mul_assoc,
    ← Matrix.mul_assoc (rightTopSubmatrix D hk)ᵀ, rightTopSubmatrix_def,
    submatrix_castLE_transpose_mul_self hV (hk.trans (min_le_right c d)), Matrix.one_mul,
    ← rightTopSubmatrix_def D hk]

/-- The rank-`k` SVD approximation `W_k` has matrix rank at most `k`. -/
theorem rank_svdRankApprox_le {c d : ℕ} (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d) :
    (svdRankApprox D hk).rank ≤ k := by
  classical
  rw [svdRankApprox]
  refine ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans ?_
  rw [topSigmaDiag, Matrix.rank_diagonal]
  exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin k)

/-- Outer-product expansion of `svdRankApprox D hk` over the top `k` singular modes. -/
theorem svdRankApprox_eq_sum_vecMulVec {c d : ℕ} (D : Matrix.FullSVD c d) {k : ℕ}
    (hk : k ≤ min c d) :
    svdRankApprox D hk =
      ∑ j : Fin k, D.s (Fin.castLE hk j) •
        Matrix.vecMulVec (fun r ↦ D.U r (Fin.castLE (hk.trans (min_le_left c d)) j))
          (fun q ↦ D.V q (Fin.castLE (hk.trans (min_le_right c d)) j)) := by
  let C : Matrix.CompactSVD c d k :=
    ⟨leftTopSubmatrix D hk, fun j ↦ D.s (Fin.castLE hk j), rightTopSubmatrix D hk⟩
  have heval : svdRankApprox D hk = C.eval := by
    rw [Matrix.CompactSVD.eval_def, svdRankApprox_def, topSigmaDiag_def]
  rw [heval, Matrix.CompactSVD.eval_eq_sum_vecMulVec]
  rfl

/-- Outer-product expansion of the discarded singular tail `ΔW_{tail,k} = W - W_k` over all
singular indices `k ≤ i` (`low_rank.tex:14-18`). -/
theorem svdTail_eq_sum_vecMulVec {c d : ℕ} {W : Matrix (Fin c) (Fin d) ℝ}
    {D : Matrix.FullSVD c d} (hD : D.IsFullSVD W) {k : ℕ} (hk : k ≤ min c d) :
    svdTail W D hk =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (min c d) ↦ k ≤ i.1),
        D.s i • Matrix.vecMulVec (fun r ↦ D.U r (Fin.castLE (min_le_left c d) i))
          (fun q ↦ D.V q (Fin.castLE (min_le_right c d) i)) := by
  have hthin := (Matrix.CompactSVD.isOrderedThinSVD_iff _ _).mp hD.toOrderedThinSVD
  have hW : W = ∑ i : Fin (min c d),
      D.s i • Matrix.vecMulVec (fun r ↦ D.U r (Fin.castLE (min_le_left c d) i))
        (fun q ↦ D.V q (Fin.castLE (min_le_right c d) i)) := by
    rw [hthin.1.eq_sum_smul_vecMulVec]
    simp [Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_V, Matrix.FullSVD.toThin_s]
  have htop : svdRankApprox D hk =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (min c d) ↦ i.1 < k),
        D.s i • Matrix.vecMulVec (fun r ↦ D.U r (Fin.castLE (min_le_left c d) i))
          (fun q ↦ D.V q (Fin.castLE (min_le_right c d) i)) := by
    rw [svdRankApprox_eq_sum_vecMulVec]
    refine Finset.sum_bij (fun j _ ↦ Fin.castLE hk j) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
    · intro j₁ _ j₂ _ hEq
      exact Fin.castLE_injective hk hEq
    · intro i hi
      exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _
      rfl
  rw [svdTail_def, hW, htop]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (min c d)))
    (fun i : Fin (min c d) ↦ i.1 < k)
    (fun i : Fin (min c d) ↦
      D.s i • Matrix.vecMulVec (fun r ↦ D.U r (Fin.castLE (min_le_left c d) i))
        (fun q ↦ D.V q (Fin.castLE (min_le_right c d) i)))).symm
  rw [hsplit, add_sub_cancel_left]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp [not_lt]

/-- Ordered singular values beyond `W.rank` vanish (`D.s i = 0` for `W.rank ≤ i`). -/
theorem singularValue_eq_zero_of_rank_le {c d : ℕ} {W : Matrix (Fin c) (Fin d) ℝ}
    {D : Matrix.FullSVD c d} (hD : D.IsFullSVD W) {i : Fin (min c d)} (hi : W.rank ≤ i.1) :
    D.s i = 0 := by
  have hs_nonneg : 0 ≤ D.s i := ((Matrix.FullSVD.isFullSVD_iff D W).mp hD).2.2.1 i
  have hnot_pos : ¬ 0 < D.s i := by
    rw [← Matrix.FullSVD.toThin_s D,
      hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank]
    omega
  linarith

/-- Outer-product expansion of `svdTail W D hk` restricted to active singular modes
`k ≤ i < W.rank` (`low_rank.tex:9-11, 34`). -/
theorem svdTail_eq_sum_vecMulVec_lt_rank {c d : ℕ} {W : Matrix (Fin c) (Fin d) ℝ}
    {D : Matrix.FullSVD c d} (hD : D.IsFullSVD W) {k : ℕ} (hk : k ≤ min c d) :
    svdTail W D hk =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (min c d) ↦ k ≤ i.1 ∧ i.1 < W.rank),
        D.s i • Matrix.vecMulVec (fun r ↦ D.U r (Fin.castLE (min_le_left c d) i))
          (fun q ↦ D.V q (Fin.castLE (min_le_right c d) i)) := by
  rw [svdTail_eq_sum_vecMulVec hD hk]
  symm
  refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hnot ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
  · have hki : k ≤ i.1 := (Finset.mem_filter.mp hi).2
    have hrank : W.rank ≤ i.1 := by
      by_contra hlt
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki, Nat.lt_of_not_ge hlt⟩)
    rw [singularValue_eq_zero_of_rank_le hD hrank, zero_smul]

private theorem mul_vecMulVec {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ)
    (v : Fin p → ℝ) :
    A * Matrix.vecMulVec u v = Matrix.vecMulVec (A *ᵥ u) v := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]

private theorem vecMulVec_mul {m n p : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) :
    Matrix.vecMulVec u v * B = Matrix.vecMulVec u (Bᵀ *ᵥ v) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    mul_comm, mul_left_comm]

/-- Left singular projector action `P_{U_k} W = W_k`. -/
theorem leftSingProj_mul_eq_svdRankApprox {c d : ℕ} {W : Matrix (Fin c) (Fin d) ℝ}
    {D : Matrix.FullSVD c d} (hD : D.IsFullSVD W) {k : ℕ} (hk : k ≤ min c d) :
    leftSingProj D hk * W = svdRankApprox D hk := by
  have hU : D.U ∈ Matrix.orthogonalGroup (Fin c) ℝ := ((Matrix.FullSVD.isFullSVD_iff D W).mp hD).1
  have hkc : k ≤ c := hk.trans (min_le_left c d)
  rw [← svdRankApprox_add_svdTail W D hk, Matrix.mul_add]
  have h1 : leftSingProj D hk * svdRankApprox D hk = svdRankApprox D hk := by
    rw [svdRankApprox_eq_sum_vecMulVec, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_smul, mul_vecMulVec, leftSingProj_def, leftTopSubmatrix_def,
      topProj_mul_col_of_lt hU hkc j.2]
  have h2 : leftSingProj D hk * svdTail W D hk = 0 := by
    rw [svdTail_eq_sum_vecMulVec hD hk, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hki : k ≤ (Fin.castLE (min_le_left c d) i).1 := (Finset.mem_filter.mp hi).2
    rw [Matrix.mul_smul, mul_vecMulVec, leftSingProj_def, leftTopSubmatrix_def,
      topProj_mul_col_of_le hU hkc hki]
    ext r q
    simp
  rw [h1, h2, add_zero]

/-- Complementary left singular projector action `(I - P_{U_k}) W = ΔW_{tail,k}`. -/
theorem compl_leftSingProj_mul_eq_svdTail {c d : ℕ} {W : Matrix (Fin c) (Fin d) ℝ}
    {D : Matrix.FullSVD c d} (hD : D.IsFullSVD W) {k : ℕ} (hk : k ≤ min c d) :
    (1 - leftSingProj D hk) * W = svdTail W D hk := by
  rw [Matrix.sub_mul, Matrix.one_mul, leftSingProj_mul_eq_svdRankApprox hD hk, svdTail_def]

/-- Residual projector identity `ΔW_{tail,k} = (I - P_{U_k}) W (I - P_{V_k})`
(`low_rank.tex:15-18`). -/
theorem svdTail_eq_compl_proj {c d : ℕ} {W : Matrix (Fin c) (Fin d) ℝ}
    {D : Matrix.FullSVD c d} (hD : D.IsFullSVD W) {k : ℕ} (hk : k ≤ min c d) :
    svdTail W D hk = (1 - leftSingProj D hk) * W * (1 - rightSingProj D hk) := by
  have hV : D.V ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    ((Matrix.FullSVD.isFullSVD_iff D W).mp hD).2.1
  have hkd : k ≤ d := hk.trans (min_le_right c d)
  rw [compl_leftSingProj_mul_eq_svdTail hD hk]
  symm
  rw [svdTail_eq_sum_vecMulVec hD hk, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hki : k ≤ (Fin.castLE (min_le_right c d) i).1 := (Finset.mem_filter.mp hi).2
  have hsym : (1 - rightSingProj D hk)ᵀ = 1 - rightSingProj D hk := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, (isSymm_rightSingProj D hk).eq]
  rw [Matrix.smul_mul, vecMulVec_mul, hsym, Matrix.sub_mulVec, Matrix.one_mulVec,
    rightSingProj_def, rightTopSubmatrix_def, topProj_mul_col_of_le hV hkd hki, sub_zero]

/-! ### 2. Margin Shift and Corollary 5.1 (Final-Layer Low-Rank Induced Misclassification) -/

/-- Change in directional logit difference `s_k = δᵀ ΔW_{tail,k} z` induced by truncating `W` to
its top `k` singular modes (`low_rank.tex:30-35`). -/
def marginShift {c d : ℕ} (W : Matrix (Fin c) (Fin d) ℝ) (D : Matrix.FullSVD c d) {k : ℕ}
    (hk : k ≤ min c d) (δ : Fin c → ℝ) (z : Fin d → ℝ) : ℝ :=
  dotProduct δ ((svdTail W D hk) *ᵥ z)

theorem marginShift_def {c d : ℕ} (W : Matrix (Fin c) (Fin d) ℝ) (D : Matrix.FullSVD c d) {k : ℕ}
    (hk : k ≤ min c d) (δ : Fin c → ℝ) (z : Fin d → ℝ) :
    marginShift W D hk δ z = dotProduct δ ((svdTail W D hk) *ᵥ z) := by rfl

/-- Post-truncation directional logit identity `δᵀ (W_k z) = δᵀ (W z) - s_k`. -/
theorem dotProduct_svdRankApprox_eq_sub {c d : ℕ} (W : Matrix (Fin c) (Fin d) ℝ)
    (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d) (δ : Fin c → ℝ) (z : Fin d → ℝ) :
    dotProduct δ ((svdRankApprox D hk) *ᵥ z) =
      dotProduct δ (W *ᵥ z) - marginShift W D hk δ z := by
  rw [marginShift_def, svdTail_def, Matrix.sub_mulVec, dotProduct_sub, sub_sub_cancel]

/-- Residual-projector representation `s_k = δᵀ (I - P_{U_k}) W (I - P_{V_k}) z`
(`low_rank.tex:33`). -/
theorem marginShift_eq_compl_proj {c d : ℕ} {W : Matrix (Fin c) (Fin d) ℝ}
    {D : Matrix.FullSVD c d} (hD : D.IsFullSVD W) {k : ℕ} (hk : k ≤ min c d)
    (δ : Fin c → ℝ) (z : Fin d → ℝ) :
    marginShift W D hk δ z =
      dotProduct δ (((1 - leftSingProj D hk) * W * (1 - rightSingProj D hk)) *ᵥ z) := by
  rw [marginShift_def, svdTail_eq_compl_proj hD hk]

private theorem dotProduct_vecMulVec_mulVec {c d : ℕ} (δ u : Fin c → ℝ) (v z : Fin d → ℝ) :
    dotProduct δ (Matrix.vecMulVec u v *ᵥ z) = dotProduct δ u * dotProduct v z := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul,
    mul_assoc, mul_left_comm]
  exact Finset.sum_comm

/-- Singular-mode expansion `s_k = ∑_{i ≥ k} σ_i (δᵀ u_i) (v_iᵀ z)` (`low_rank.tex:34, 60`). -/
theorem marginShift_eq_tail_sum {c d : ℕ} {W : Matrix (Fin c) (Fin d) ℝ}
    {D : Matrix.FullSVD c d} (hD : D.IsFullSVD W) {k : ℕ} (hk : k ≤ min c d)
    (δ : Fin c → ℝ) (z : Fin d → ℝ) :
    marginShift W D hk δ z =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (min c d) ↦ k ≤ i.1),
        D.s i * dotProduct δ (fun r ↦ D.U r (Fin.castLE (min_le_left c d) i)) *
          dotProduct (fun q ↦ D.V q (Fin.castLE (min_le_right c d) i)) z := by
  have hsumVec : ∀ (S : Finset (Fin (min c d)))
      (F : Fin (min c d) → Matrix (Fin c) (Fin d) ℝ),
      (∑ i ∈ S, F i) *ᵥ z = ∑ i ∈ S, (F i *ᵥ z) := by
    intro S F
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Matrix.add_mulVec, ih, Finset.sum_insert ha]
  rw [marginShift_def, svdTail_eq_sum_vecMulVec hD hk, hsumVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_mulVec, mul_assoc]

/-- Singular-mode expansion of `s_k` restricted to active modes `k ≤ i < W.rank`
(`low_rank.tex:34`). -/
theorem marginShift_eq_tail_sum_lt_rank {c d : ℕ} {W : Matrix (Fin c) (Fin d) ℝ}
    {D : Matrix.FullSVD c d} (hD : D.IsFullSVD W) {k : ℕ} (hk : k ≤ min c d)
    (δ : Fin c → ℝ) (z : Fin d → ℝ) :
    marginShift W D hk δ z =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (min c d) ↦ k ≤ i.1 ∧ i.1 < W.rank),
        D.s i * dotProduct δ (fun r ↦ D.U r (Fin.castLE (min_le_left c d) i)) *
          dotProduct (fun q ↦ D.V q (Fin.castLE (min_le_right c d) i)) z := by
  rw [marginShift_eq_tail_sum hD hk]
  symm
  refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hnot ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
  · have hki : k ≤ i.1 := (Finset.mem_filter.mp hi).2
    have hrank : W.rank ≤ i.1 := by
      by_contra hlt
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki, Nat.lt_of_not_ge hlt⟩)
    rw [singularValue_eq_zero_of_rank_le hD hrank, zero_mul, zero_mul]

/-- **Corollary 5.1, Part 1 (Input orthogonality, `low_rank.tex:39-46`)**: `(I - P_{V_k}) z = 0`
is equivalent to `v_iᵀ z = 0` for all `i ≥ k`, and implies `s_k = 0` for every direction `δ`. -/
theorem cor_low_rank_input_orthogonality {c d : ℕ} {W : Matrix (Fin c) (Fin d) ℝ}
    {D : Matrix.FullSVD c d} (hD : D.IsFullSVD W) {k : ℕ} (hk : k ≤ min c d) (z : Fin d → ℝ) :
    ((1 - rightSingProj D hk) *ᵥ z = 0 ↔
        ∀ i : Fin d, k ≤ i.1 → dotProduct (fun q ↦ D.V q i) z = 0) ∧
      ((1 - rightSingProj D hk) *ᵥ z = 0 → ∀ δ : Fin c → ℝ, marginShift W D hk δ z = 0) := by
  have hV : D.V ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    ((Matrix.FullSVD.isFullSVD_iff D W).mp hD).2.1
  refine ⟨?_, ?_⟩
  · rw [rightSingProj_def, rightTopSubmatrix_def]
    exact compl_topProj_mulVec_eq_zero_iff hV (hk.trans (min_le_right c d)) z
  · intro hz δ
    rw [marginShift_eq_compl_proj hD hk, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero,
      dotProduct_zero]

/-- **Corollary 5.1, Part 2 (Output orthogonality, `low_rank.tex:48-55`)**: `(I - P_{U_k}) δ = 0`
is equivalent to `δᵀ u_i = 0` for all `i ≥ k`, and implies `s_k = 0` for every feature vector
`z`. -/
theorem cor_low_rank_output_orthogonality {c d : ℕ} {W : Matrix (Fin c) (Fin d) ℝ}
    {D : Matrix.FullSVD c d} (hD : D.IsFullSVD W) {k : ℕ} (hk : k ≤ min c d) (δ : Fin c → ℝ) :
    ((1 - leftSingProj D hk) *ᵥ δ = 0 ↔
        ∀ i : Fin c, k ≤ i.1 → dotProduct δ (fun r ↦ D.U r i) = 0) ∧
      ((1 - leftSingProj D hk) *ᵥ δ = 0 → ∀ z : Fin d → ℝ, marginShift W D hk δ z = 0) := by
  have hU : D.U ∈ Matrix.orthogonalGroup (Fin c) ℝ := ((Matrix.FullSVD.isFullSVD_iff D W).mp hD).1
  refine ⟨?_, ?_⟩
  · have hiff := compl_topProj_mulVec_eq_zero_iff hU (hk.trans (min_le_left c d)) δ
    rw [leftSingProj_def, leftTopSubmatrix_def]
    refine hiff.trans ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
    · rw [dotProduct_comm, h i hi]
    · rw [dotProduct_comm, h i hi]
  · intro hδ z
    have hsym : (1 - leftSingProj D hk)ᵀ = 1 - leftSingProj D hk := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, (isSymm_leftSingProj D hk).eq]
    rw [marginShift_eq_compl_proj hD hk, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hδ, zero_dotProduct]

/-- **Corollary 5.1, Part 3 (Flip / alignment condition, `low_rank.tex:57-66`)**: for true class
`t` and runner-up class `p ≠ t` (`m_0 = γ(W z, t) = (e_t - e_p)ᵀ W z`), whenever `s_k > m_0`,
rank-`k` truncation reverses `t` vs. `p` and drives the post-truncation classification margin
strictly negative. -/
theorem cor_low_rank_flip {c d : ℕ} (W : Matrix (Fin c) (Fin d) ℝ) (D : Matrix.FullSVD c d)
    {k : ℕ} (hk : k ≤ min c d) (z : Fin d → ℝ) {t p : Fin c} (hpt : p ≠ t)
    (ht : (Finset.univ.erase t).Nonempty) (hmax : ∀ i ≠ t, (W *ᵥ z) i ≤ (W *ᵥ z) p) :
    logitMargin (W *ᵥ z) t ht = dotProduct (classDiffVec t p) (W *ᵥ z) ∧
      (logitMargin (W *ᵥ z) t ht < marginShift W D hk (classDiffVec t p) z →
        ((svdRankApprox D hk) *ᵥ z) t < ((svdRankApprox D hk) *ᵥ z) p ∧
          logitMargin ((svdRankApprox D hk) *ᵥ z) t ht < 0) := by
  have hm0 : logitMargin (W *ᵥ z) t ht = dotProduct (classDiffVec t p) (W *ᵥ z) :=
    logitMargin_eq_dotProduct_classDiffVec (W *ᵥ z) ht hpt hmax
  refine ⟨hm0, fun hflip ↦ ?_⟩
  have hpost : dotProduct (classDiffVec t p) ((svdRankApprox D hk) *ᵥ z) < 0 := by
    rw [dotProduct_svdRankApprox_eq_sub, ← hm0]
    linarith
  rw [dotProduct_classDiffVec, sub_neg] at hpost
  exact ⟨hpost, (logitMargin_neg_iff _ t ht).mpr ⟨p, hpt, hpost⟩⟩

/-- Final-layer evaluation identity for an `(M' + 1)`-layer network when the last weight matrix is
perturbed by `-svdTail`: `h(x; θ_k) = W_k z`, where `z = h_{1:M}(x)` is the final-layer input. -/
theorem evalSample_perturbFinalLayer_svdTail {M' : ℕ} {dims : ℕ → ℕ}
    (θ : LayerWeights (M' + 1) dims) (σ : ℝ → ℝ) (D : Matrix.FullSVD (dims (M' + 1)) (dims M'))
    {k : ℕ} (hk : k ≤ min (dims (M' + 1)) (dims M')) (x : Fin (dims 0) → ℝ) :
    evalSample (perturbLayer θ (Fin.last M') (-svdTail (θ (Fin.last M')) D hk)) σ x =
      (svdRankApprox D hk) *ᵥ
        (fun q ↦ upstreamMap θ σ (Fin.last M') (sampleCol x) q 0) := by
  have hcol : upstreamMap θ σ (Fin.last M') (sampleCol x) =
      sampleCol (fun q ↦ upstreamMap θ σ (Fin.last M') (sampleCol x) q 0) := by
    ext q j
    fin_cases j
    simp [sampleCol_apply]
  have hadd : θ (Fin.last M') + -svdTail (θ (Fin.last M')) D hk = svdRankApprox D hk := by
    rw [svdTail_def, neg_sub, add_sub_cancel]
  ext i
  rw [evalSample_def, evalBatch_perturbLayer, downstreamMap_last, hadd, Matrix.mul_apply]
  rfl

/-- Full-precision final-layer evaluation identity `h(x; θ) = W_{M'+1} z` where
`z = h_{1:M'}(x)`. -/
theorem evalSample_eq_finalLayer_mulVec {M' : ℕ} {dims : ℕ → ℕ}
    (θ : LayerWeights (M' + 1) dims) (σ : ℝ → ℝ) (x : Fin (dims 0) → ℝ) :
    evalSample θ σ x =
      (θ (Fin.last M')) *ᵥ (fun q ↦ upstreamMap θ σ (Fin.last M') (sampleCol x) q 0) := by
  ext i
  rw [← perturbLayer_zero θ (Fin.last M'), evalSample_def, evalBatch_perturbLayer,
    downstreamMap_last, add_zero, perturbLayer_self, add_zero, upstreamMap_perturbLayer_self,
    Matrix.mul_apply]
  rfl

/-- **Corollary 5.1 (Full feedforward network specialization, `low_rank.tex:4-71`)**: replacing the
final weight matrix `W = θ (Fin.last M')` of an `(M' + 1)`-layer network with its rank-`k` SVD
approximation `W_k` via `θ_k = perturbLayer θ (Fin.last M') (-svdTail W D hk)` incurs `ℓ_2`
parameter norm `‖θ_k - θ‖_2 = ‖svdTail W D hk‖_F`, evaluates to `W_k z`, and flips the network's
predicted class away from `t` (`outputMargin θ_k σ x t ht < 0`) whenever `s_k > γ(x; θ)`. -/
theorem cor_low_rank_attack_network {M' : ℕ} {dims : ℕ → ℕ}
    (θ : LayerWeights (M' + 1) dims) (σ : ℝ → ℝ)
    {D : Matrix.FullSVD (dims (M' + 1)) (dims M')}
    (hD : D.IsFullSVD (θ (Fin.last M'))) {k : ℕ}
    (hk : k ≤ min (dims (M' + 1)) (dims M')) (x : Fin (dims 0) → ℝ)
    {t p : Fin (dims (M' + 1))} (hpt : p ≠ t) (ht : (Finset.univ.erase t).Nonempty)
    (hmax : ∀ i ≠ t, evalSample θ σ x i ≤ evalSample θ σ x p) :
    open scoped Matrix.Norms.Frobenius in
    let W := θ (Fin.last M')
    let z : Fin (dims M') → ℝ := fun q ↦ upstreamMap θ σ (Fin.last M') (sampleCol x) q 0
    let θ_k := perturbLayer θ (Fin.last M') (-svdTail W D hk)
    weightNormLp 2 (θ_k - θ) = ‖svdTail W D hk‖ ∧
      marginShift W D hk (classDiffVec t p) z =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (min (dims (M' + 1)) (dims M')) ↦
            k ≤ i.1 ∧ i.1 < W.rank),
          D.s i *
            dotProduct (classDiffVec t p)
              (fun r ↦ D.U r (Fin.castLE (min_le_left _ _) i)) *
            dotProduct (fun q ↦ D.V q (Fin.castLE (min_le_right _ _) i)) z ∧
      (outputMargin θ σ x t ht < marginShift W D hk (classDiffVec t p) z →
        evalSample θ_k σ x t < evalSample θ_k σ x p ∧ outputMargin θ_k σ x t ht < 0) := by
  open scoped Matrix.Norms.Frobenius in
  dsimp only
  have heval0 : evalSample θ σ x =
      (θ (Fin.last M')) *ᵥ (fun q ↦ upstreamMap θ σ (Fin.last M') (sampleCol x) q 0) :=
    evalSample_eq_finalLayer_mulVec θ σ x
  have hevalk : evalSample (perturbLayer θ (Fin.last M') (-svdTail (θ (Fin.last M')) D hk)) σ x =
      (svdRankApprox D hk) *ᵥ (fun q ↦ upstreamMap θ σ (Fin.last M') (sampleCol x) q 0) :=
    evalSample_perturbFinalLayer_svdTail θ σ D hk x
  have hnorm : weightNormLp 2
      (perturbLayer θ (Fin.last M') (-svdTail (θ (Fin.last M')) D hk) - θ) =
      ‖svdTail (θ (Fin.last M')) D hk‖ := by
    rw [perturbLayer_sub_self, weightNormLp_two_singleLayerDelta, norm_neg]
  have hmax' : ∀ i ≠ t,
      ((θ (Fin.last M')) *ᵥ (fun q ↦ upstreamMap θ σ (Fin.last M') (sampleCol x) q 0)) i ≤
      ((θ (Fin.last M')) *ᵥ (fun q ↦ upstreamMap θ σ (Fin.last M') (sampleCol x) q 0)) p := by
    rw [← heval0]
    exact hmax
  refine ⟨hnorm, marginShift_eq_tail_sum_lt_rank hD hk _ _, fun hlt ↦ ?_⟩
  rw [outputMargin_def, heval0] at hlt
  have hflip := (cor_low_rank_flip (θ (Fin.last M')) D hk _ hpt ht hmax').2 hlt
  rw [outputMargin_def, hevalk]
  exact hflip

/-! ### 3. Remark 5.2: Lipschitz Continuity and Consistency with Margin–Robustness -/

/-- Submultiplicative Euclidean-to-Frobenius bound `‖W z‖_2 ≤ ‖W‖_F ‖z‖_2`. -/
theorem norm_mulVec_le_frobenius_mul_norm {c d : ℕ} (W : Matrix (Fin c) (Fin d) ℝ)
    (z : Fin d → ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖(WithLp.toLp 2 (W *ᵥ z) : EuclideanSpace ℝ (Fin c))‖ ≤
      ‖W‖ * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖ := by
  open scoped Matrix.Norms.Frobenius in
  have hsq_lhs : ‖(WithLp.toLp 2 (W *ᵥ z) : EuclideanSpace ℝ (Fin c))‖ ^ 2 =
      ∑ i : Fin c, (W *ᵥ z) i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hsq_z : ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ∑ j : Fin d, z j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hsq_W : ‖W‖ ^ 2 = ∑ i : Fin c, ∑ j : Fin d, W i j ^ 2 := by
    rw [Matrix.frobenius_norm_def]
    have hnonneg : 0 ≤ ∑ i : Fin c, ∑ j : Fin d, ‖W i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg]
    norm_num
  have hcs : ‖(WithLp.toLp 2 (W *ᵥ z) : EuclideanSpace ℝ (Fin c))‖ ^ 2 ≤
      (‖W‖ * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖) ^ 2 := by
    rw [mul_pow, hsq_lhs, hsq_W, hsq_z, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ W i j) z
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hcs

/-- **Remark 5.2 (`low_rank.tex:73-75`)**: the linear evaluation map `W ↦ W z` is
`L_θ = ‖z‖_2`-Lipschitz with respect to the Frobenius norm on `Matrix (Fin c) (Fin d) ℝ` and the
Euclidean norm on `ℝ^c`. -/
theorem lipschitzWith_mulVec_frobenius {c d : ℕ} (z : Fin d → ℝ) :
    open scoped Matrix.Norms.Frobenius in
    LipschitzWith ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖₊
      (fun W : Matrix (Fin c) (Fin d) ℝ ↦
        (WithLp.toLp 2 (W *ᵥ z) : EuclideanSpace ℝ (Fin c))) := by
  open scoped Matrix.Norms.Frobenius in
  refine LipschitzWith.of_dist_le_mul fun W₁ W₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : (WithLp.toLp 2 (W₁ *ᵥ z) : EuclideanSpace ℝ (Fin c)) -
      WithLp.toLp 2 (W₂ *ᵥ z) = WithLp.toLp 2 ((W₁ - W₂) *ᵥ z) := by
    ext i
    simp [Matrix.sub_mulVec]
  rw [hsub, coe_nnNorm, mul_comm]
  exact norm_mulVec_le_frobenius_mul_norm (W₁ - W₂) z

/-- Cauchy–Schwarz upper bound `|s_k| ≤ √2 ‖z‖_2 ‖ΔW_{tail,k}‖_F` on the class-difference margin
shift for `p ≠ t`. -/
theorem abs_marginShift_classDiffVec_le {c d : ℕ} (W : Matrix (Fin c) (Fin d) ℝ)
    (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d) (z : Fin d → ℝ)
    {t p : Fin c} (hpt : p ≠ t) :
    open scoped Matrix.Norms.Frobenius in
    |marginShift W D hk (classDiffVec t p) z| ≤
      Real.sqrt 2 * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖ * ‖svdTail W D hk‖ := by
  open scoped Matrix.Norms.Frobenius in
  let δE : EuclideanSpace ℝ (Fin c) := WithLp.toLp 2 (classDiffVec t p)
  let rE : EuclideanSpace ℝ (Fin c) := WithLp.toLp 2 ((svdTail W D hk) *ᵥ z)
  have hinner : marginShift W D hk (classDiffVec t p) z = @inner ℝ _ _ rE δE := by
    simp [marginShift_def, δE, rE, PiLp.inner_apply, dotProduct]
  calc
    |marginShift W D hk (classDiffVec t p) z|
        = |@inner ℝ _ _ rE δE| := by rw [hinner]
    _ ≤ ‖rE‖ * ‖δE‖ := abs_real_inner_le_norm rE δE
    _ = Real.sqrt 2 * ‖rE‖ := by
          rw [mul_comm, show ‖δE‖ = Real.sqrt 2 from norm_euclidean_classDiffVec hpt.symm]
    _ ≤ Real.sqrt 2 * (‖svdTail W D hk‖ * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖) :=
          mul_le_mul_of_nonneg_left (norm_mulVec_le_frobenius_mul_norm _ z) (Real.sqrt_nonneg 2)
    _ = Real.sqrt 2 * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖ * ‖svdTail W D hk‖ := by
          ring

/-- **Remark 5.2 (Consistency with the `p = 2` margin–robustness bound, `low_rank.tex:73-75`)**:
whenever `m_0 ≤ s_k` along `(t, p)` (`p ≠ t`), in particular whenever Corollary 5.1 Part 3
certifies a class flip (`m_0 < s_k`), the pre-perturbation margin satisfies Theorem 4.1's `p = 2`
lower bound `γ(W z, t) ≤ √2 ‖z‖_2 ‖ΔW_{tail,k}‖_F`. -/
theorem remark_low_rank_margin_consistency {c d : ℕ} (W : Matrix (Fin c) (Fin d) ℝ)
    (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d) (z : Fin d → ℝ)
    {t p : Fin c} (hpt : p ≠ t) (ht : (Finset.univ.erase t).Nonempty)
    (hshift : logitMargin (W *ᵥ z) t ht ≤ marginShift W D hk (classDiffVec t p) z) :
    open scoped Matrix.Norms.Frobenius in
    logitMargin (W *ᵥ z) t ht ≤
      Real.sqrt 2 * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖ * ‖svdTail W D hk‖ :=
  hshift.trans ((le_abs_self _).trans (abs_marginShift_classDiffVec_le W D hk z hpt))

/-- Any nonpositive post-truncation margin `γ(W_k z, t) ≤ 0` (regardless of which class `w ≠ t`
overtakes `t`) implies `γ(W z, t) ≤ √2 ‖z‖_2 ‖ΔW_{tail,k}‖_F`. -/
theorem remark_low_rank_flip_margin_bound {c d : ℕ} (W : Matrix (Fin c) (Fin d) ℝ)
    (D : Matrix.FullSVD c d) {k : ℕ} (hk : k ≤ min c d) (z : Fin d → ℝ)
    {t : Fin c} (ht : (Finset.univ.erase t).Nonempty)
    (hflip : logitMargin ((svdRankApprox D hk) *ᵥ z) t ht ≤ 0) :
    open scoped Matrix.Norms.Frobenius in
    logitMargin (W *ᵥ z) t ht ≤
      Real.sqrt 2 * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖ * ‖svdTail W D hk‖ := by
  obtain ⟨w, hwt, hw⟩ := (logitMargin_nonpos_iff _ t ht).mp hflip
  have hle : logitMargin (W *ᵥ z) t ht ≤ marginShift W D hk (classDiffVec t w) z := by
    have hm : logitMargin (W *ᵥ z) t ht ≤ (W *ᵥ z) t - (W *ᵥ z) w :=
      logitMargin_le_sub (W *ᵥ z) ht hwt
    have hdiff : ((svdRankApprox D hk) *ᵥ z) t - ((svdRankApprox D hk) *ᵥ z) w =
        ((W *ᵥ z) t - (W *ᵥ z) w) - marginShift W D hk (classDiffVec t w) z := by
      simpa only [dotProduct_classDiffVec] using
        dotProduct_svdRankApprox_eq_sub W D hk (classDiffVec t w) z
    linarith
  exact remark_low_rank_margin_consistency W D hk z hwt ht hle

/-! ### 4. Appendix F.1: Normalized Per-Sample Output Energy Decomposition -/

/-- Normalized per-sample squared-output energy `E(W, z) = ‖W z‖_2^2 / (‖W‖_F^2 ‖z‖_2^2)`
(`appendix.tex:901-905`). -/
noncomputable def normalizedOutputEnergy {c d : ℕ} (W : Matrix (Fin c) (Fin d) ℝ)
    (z : Fin d → ℝ) : ℝ :=
  open scoped Matrix.Norms.Frobenius in
  ‖(WithLp.toLp 2 (W *ᵥ z) : EuclideanSpace ℝ (Fin c))‖ ^ 2 /
    (‖W‖ ^ 2 * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖ ^ 2)

theorem normalizedOutputEnergy_def {c d : ℕ} (W : Matrix (Fin c) (Fin d) ℝ) (z : Fin d → ℝ) :
    open scoped Matrix.Norms.Frobenius in
    normalizedOutputEnergy W z =
      ‖(WithLp.toLp 2 (W *ᵥ z) : EuclideanSpace ℝ (Fin c))‖ ^ 2 /
        (‖W‖ ^ 2 * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by rfl

theorem normalizedOutputEnergy_nonneg {c d : ℕ} (W : Matrix (Fin c) (Fin d) ℝ) (z : Fin d → ℝ) :
    0 ≤ normalizedOutputEnergy W z := by
  open scoped Matrix.Norms.Frobenius in
  rw [normalizedOutputEnergy_def]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem normalizedOutputEnergy_le_one {c d : ℕ} (W : Matrix (Fin c) (Fin d) ℝ) (z : Fin d → ℝ) :
    normalizedOutputEnergy W z ≤ 1 := by
  open scoped Matrix.Norms.Frobenius in
  rw [normalizedOutputEnergy_def]
  by_cases hden : ‖W‖ ^ 2 * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖ ^ 2 = 0
  · rw [hden, div_zero]
    exact zero_le_one
  · have hpos : 0 < ‖W‖ ^ 2 * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖ ^ 2 :=
      lt_of_le_of_ne (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hden)
    rw [div_le_one hpos, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_mulVec_le_frobenius_mul_norm W z) 2

/-- Scale invariance `E(α W, β z) = E(W, z)` for nonzero scalars `α, β ≠ 0`
(`appendix.tex:905`). -/
theorem normalizedOutputEnergy_smul {c d : ℕ} (W : Matrix (Fin c) (Fin d) ℝ) (z : Fin d → ℝ)
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    normalizedOutputEnergy (α • W) (β • z) = normalizedOutputEnergy W z := by
  open scoped Matrix.Norms.Frobenius in
  rw [normalizedOutputEnergy_def, normalizedOutputEnergy_def]
  have hvec : (WithLp.toLp 2 ((α • W) *ᵥ (β • z)) : EuclideanSpace ℝ (Fin c)) =
      (α * β) • WithLp.toLp 2 (W *ᵥ z) := by
    ext i
    simp [Matrix.smul_mulVec, Matrix.mulVec_smul]
    ring
  have hz : (WithLp.toLp 2 (β • z) : EuclideanSpace ℝ (Fin d)) = β • WithLp.toLp 2 z := by
    rfl
  rw [hvec, hz, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul]
  have hscale : (|α| * |β|) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (abs_ne_zero.mpr hα)
    (abs_ne_zero.mpr hβ))
  calc
    (|α| * |β| * ‖(WithLp.toLp 2 (W *ᵥ z) : EuclideanSpace ℝ (Fin c))‖) ^ 2 /
        ((|α| * ‖W‖) ^ 2 * (|β| * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖) ^ 2)
        = ((|α| * |β|) ^ 2 * ‖(WithLp.toLp 2 (W *ᵥ z) : EuclideanSpace ℝ (Fin c))‖ ^ 2) /
            ((|α| * |β|) ^ 2 *
              (‖W‖ ^ 2 * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖ ^ 2)) := by ring_nf
    _ = ‖(WithLp.toLp 2 (W *ᵥ z) : EuclideanSpace ℝ (Fin c))‖ ^ 2 /
          (‖W‖ ^ 2 * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖ ^ 2) :=
          mul_div_mul_left _ _ hscale

/-- Orthogonal output energy split `‖W z‖_2^2 = ‖W_k z‖_2^2 + ‖ΔW_{tail,k} z‖_2^2` between the
retained rank-`k` subspace and the discarded tail (`appendix.tex:901-906`). -/
theorem norm_sq_mulVec_eq_add_svdTail {c d : ℕ} {W : Matrix (Fin c) (Fin d) ℝ}
    {D : Matrix.FullSVD c d} (hD : D.IsFullSVD W) {k : ℕ} (hk : k ≤ min c d) (z : Fin d → ℝ) :
    ‖(WithLp.toLp 2 (W *ᵥ z) : EuclideanSpace ℝ (Fin c))‖ ^ 2 =
      ‖(WithLp.toLp 2 ((svdRankApprox D hk) *ᵥ z) : EuclideanSpace ℝ (Fin c))‖ ^ 2 +
        ‖(WithLp.toLp 2 ((svdTail W D hk) *ᵥ z) : EuclideanSpace ℝ (Fin c))‖ ^ 2 := by
  let uE : EuclideanSpace ℝ (Fin c) := WithLp.toLp 2 ((svdRankApprox D hk) *ᵥ z)
  let vE : EuclideanSpace ℝ (Fin c) := WithLp.toLp 2 ((svdTail W D hk) *ᵥ z)
  have hsum : (WithLp.toLp 2 (W *ᵥ z) : EuclideanSpace ℝ (Fin c)) = uE + vE := by
    ext i
    rw [← svdRankApprox_add_svdTail W D hk, Matrix.add_mulVec]
    rfl
  have horth : @inner ℝ _ _ uE vE = 0 := by
    have hdot : dotProduct ((svdRankApprox D hk) *ᵥ z) ((svdTail W D hk) *ᵥ z) = 0 := by
      rw [← leftSingProj_mul_eq_svdRankApprox hD hk, ← compl_leftSingProj_mul_eq_svdTail hD hk,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_mulVec_left (leftSingProj D hk) (W *ᵥ z) ((1 - leftSingProj D hk) *ᵥ (W *ᵥ z)),
        (isSymm_leftSingProj D hk).eq, Matrix.mulVec_mulVec,
        Matrix.mul_sub, Matrix.mul_one, (isIdempotentElem_leftSingProj hD hk).eq, sub_self,
        Matrix.zero_mulVec, dotProduct_zero]
    simpa [uE, vE, PiLp.inner_apply, dotProduct, mul_comm] using hdot
  rw [hsum, norm_add_sq_real, horth, mul_zero, add_zero]

/-- Frobenius-weighted normalized output energy split
`E(W, z) ‖W‖_F^2 = E(W_k, z) ‖W_k‖_F^2 + E(ΔW_{tail,k}, z) ‖ΔW_{tail,k}‖_F^2`
(`appendix.tex:901-906`). -/
theorem normalizedOutputEnergy_mul_frobenius_sq_eq_add {c d : ℕ} {W : Matrix (Fin c) (Fin d) ℝ}
    {D : Matrix.FullSVD c d} (hD : D.IsFullSVD W) {k : ℕ} (hk : k ≤ min c d) (z : Fin d → ℝ) :
    open scoped Matrix.Norms.Frobenius in
    normalizedOutputEnergy W z * ‖W‖ ^ 2 =
      normalizedOutputEnergy (svdRankApprox D hk) z * ‖svdRankApprox D hk‖ ^ 2 +
        normalizedOutputEnergy (svdTail W D hk) z * ‖svdTail W D hk‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hcancel : ∀ A : Matrix (Fin c) (Fin d) ℝ,
      normalizedOutputEnergy A z * ‖A‖ ^ 2 =
        ‖(WithLp.toLp 2 (A *ᵥ z) : EuclideanSpace ℝ (Fin c))‖ ^ 2 /
          ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
    intro A
    rw [normalizedOutputEnergy_def]
    by_cases hA : ‖A‖ = 0
    · have hA0 : A = 0 := norm_eq_zero.mp hA
      subst hA0
      simp
    · have hAsq : ‖A‖ ^ 2 ≠ 0 := pow_ne_zero 2 hA
      rw [div_mul_eq_div_div_swap, div_mul_cancel₀ _ hAsq]
  rw [hcancel W, hcancel (svdRankApprox D hk), hcancel (svdTail W D hk), ← add_div,
    norm_sq_mulVec_eq_add_svdTail hD hk z]

/-! ### 5. Non-Degenerate 3-Layer Nonlinear Joint Non-Vacuity Witness -/

/-- Explicit 3-layer, width-3 feedforward network with final layer `diag(4, 3, 1)` used to
witness simultaneous clean accuracy preservation and rank-1-activated backdoor flipping. -/
private noncomputable def backdoorDemoNet : LayerWeights 3 (fun _ ↦ 3)
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => Matrix.diagonal ![4, 3, 1]

/-- Joint non-vacuity of Corollary 5.1 and Remark 5.2 on a 3-layer, 3-class `LeakyReLU_{1/2}`
network whose final layer has rank 3 with singular values `4 > 3 > 1 > 0`: under rank-1
truncation (`k = 1`), clean input `x_clean = ![2, 1, 0]` retains class `0` (`s_1 = -3 < 5 = m_0`),
whereas triggered input `x_trig = ![-4, -12, -20]` flips away from class `0`
(`m_0 = 1 < 5 = s_1`, post-truncation margin `-4 < 0`) while strictly satisfying Remark 5.2's
Frobenius robustness bound. -/
theorem lowRankBackdoor_joint_nonvacuity :
    ∃ (θ : LayerWeights 3 (fun _ ↦ 3)) (D : Matrix.FullSVD 3 3)
      (x_clean x_trig : Fin 3 → ℝ),
      let σ := leakyRelu (1 / 2)
      let W := θ (Fin.last 2)
      let hk : 1 ≤ min 3 3 := by decide
      let ht : (Finset.univ.erase (0 : Fin 3)).Nonempty := by decide
      let θ_trunc := perturbLayer θ (Fin.last 2) (-svdTail W D hk)
      let z_clean : Fin 3 → ℝ := fun q ↦ upstreamMap θ σ (Fin.last 2) (sampleCol x_clean) q 0
      let z_trig : Fin 3 → ℝ := fun q ↦ upstreamMap θ σ (Fin.last 2) (sampleCol x_trig) q 0
      open scoped Matrix.Norms.Frobenius in
      D.IsFullSVD W ∧ W.rank = 3 ∧
        0 < outputMargin θ σ x_clean 0 ht ∧
        0 < outputMargin θ σ x_trig 0 ht ∧
        marginShift W D hk (classDiffVec 0 1) z_clean < outputMargin θ σ x_clean 0 ht ∧
        0 < outputMargin θ_trunc σ x_clean 0 ht ∧
        (1 - rightSingProj D hk) *ᵥ z_trig ≠ 0 ∧
        (1 - leftSingProj D hk) *ᵥ classDiffVec 0 2 ≠ 0 ∧
        outputMargin θ σ x_trig 0 ht < marginShift W D hk (classDiffVec 0 2) z_trig ∧
        outputMargin θ_trunc σ x_trig 0 ht < 0 ∧
        outputMargin θ σ x_trig 0 ht ≤
          Real.sqrt 2 * ‖(WithLp.toLp 2 z_trig : EuclideanSpace ℝ (Fin 3))‖ *
            ‖svdTail W D hk‖ := by
  open scoped Matrix.Norms.Frobenius in
  let D : Matrix.FullSVD 3 3 := ⟨1, ![4, 3, 1], 1⟩
  let x_clean : Fin 3 → ℝ := ![2, 1, 0]
  let x_trig : Fin 3 → ℝ := ![-4, -12, -20]
  refine ⟨backdoorDemoNet, D, x_clean, x_trig, ?_⟩
  dsimp only
  have hW : backdoorDemoNet (Fin.last 2) = Matrix.diagonal ![4, 3, 1] := rfl
  have hD : D.IsFullSVD (backdoorDemoNet (Fin.last 2)) := by
    rw [hW, Matrix.FullSVD.isFullSVD_iff]
    refine ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [D]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [D] at hij ⊢
      all_goals try exact absurd hij (by decide)
      all_goals norm_num
    · ext i j
      rw [Matrix.FullSVD.eval_def]
      fin_cases i <;> fin_cases j <;> simp [D, Matrix.FullSVD.sigmaMatrix_apply]
  have hrank : (backdoorDemoNet (Fin.last 2)).rank = 3 := by
    rw [← hD.toOrderedThinSVD.card_pos_eq_rank]
    have hcard : (Finset.univ.filter fun i : Fin (min 3 3) ↦ 0 < D.toThin.s i) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      fin_cases i <;> norm_num [D, Matrix.FullSVD.toThin_s]
    rw [hcard]
    rfl
  have hzc : (fun q ↦ upstreamMap backdoorDemoNet (leakyRelu (1 / 2)) (Fin.last 2)
      (sampleCol x_clean) q 0) = ![2, 1, 0] := by
    have hstep1 : upstreamMap backdoorDemoNet (leakyRelu (1 / 2)) ⟨1, by decide⟩
        (sampleCol x_clean) = sampleCol ![2, 1, 0] := by
      rw [upstreamMap_succ (by decide), upstreamMap_zero (by decide)]
      ext i j
      fin_cases j
      fin_cases i <;>
        simp [backdoorDemoNet, x_clean, leakyRelu_def]; norm_num
    have hstep2 : upstreamMap backdoorDemoNet (leakyRelu (1 / 2)) (Fin.last 2)
        (sampleCol x_clean) = sampleCol ![2, 1, 0] := by
      change upstreamMap backdoorDemoNet (leakyRelu (1 / 2)) ⟨2, by decide⟩
        (sampleCol x_clean) = sampleCol ![2, 1, 0]
      rw [upstreamMap_succ (by decide), hstep1]
      ext i j
      fin_cases j
      fin_cases i <;>
        simp [backdoorDemoNet, leakyRelu_def]; norm_num
    ext q
    rw [hstep2, sampleCol_apply]
  have hzt : (fun q ↦ upstreamMap backdoorDemoNet (leakyRelu (1 / 2)) (Fin.last 2)
      (sampleCol x_trig) q 0) = ![-1, -3, -5] := by
    have hstep1 : upstreamMap backdoorDemoNet (leakyRelu (1 / 2)) ⟨1, by decide⟩
        (sampleCol x_trig) = sampleCol ![-2, -6, -10] := by
      rw [upstreamMap_succ (by decide), upstreamMap_zero (by decide)]
      ext i j
      fin_cases j
      fin_cases i <;>
        simp [backdoorDemoNet, x_trig, leakyRelu_def] <;>
        norm_num
    have hstep2 : upstreamMap backdoorDemoNet (leakyRelu (1 / 2)) (Fin.last 2)
        (sampleCol x_trig) = sampleCol ![-1, -3, -5] := by
      change upstreamMap backdoorDemoNet (leakyRelu (1 / 2)) ⟨2, by decide⟩
        (sampleCol x_trig) = sampleCol ![-1, -3, -5]
      rw [upstreamMap_succ (by decide), hstep1]
      ext i j
      fin_cases j
      fin_cases i <;>
        simp [backdoorDemoNet, leakyRelu_def] <;>
        norm_num
    ext q
    rw [hstep2, sampleCol_apply]
  have hk : 1 ≤ min 3 3 := by decide
  have ht : (Finset.univ.erase (0 : Fin 3)).Nonempty := by decide
  have happrox : svdRankApprox D hk = Matrix.diagonal ![4, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [svdRankApprox_def, leftTopSubmatrix_def, rightTopSubmatrix_def, topSigmaDiag_def,
        D, Matrix.mul_apply, Matrix.one_apply]
  have htail : svdTail (backdoorDemoNet (Fin.last 2)) D hk = Matrix.diagonal ![0, 3, 1] := by
    rw [svdTail_def, hW, happrox]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have heval_c : evalSample backdoorDemoNet (leakyRelu (1 / 2)) x_clean = ![8, 3, 0] := by
    rw [evalSample_eq_finalLayer_mulVec, hW, hzc]
    ext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]; norm_num
  have heval_c_trunc : evalSample
      (perturbLayer backdoorDemoNet (Fin.last 2)
        (-svdTail (backdoorDemoNet (Fin.last 2)) D hk)) (leakyRelu (1 / 2)) x_clean =
      ![8, 0, 0] := by
    rw [evalSample_perturbFinalLayer_svdTail, happrox, hzc]
    ext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]; norm_num
  have heval_t : evalSample backdoorDemoNet (leakyRelu (1 / 2)) x_trig = ![-4, -9, -5] := by
    rw [evalSample_eq_finalLayer_mulVec, hW, hzt]
    ext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]; norm_num
  have heval_t_trunc : evalSample
      (perturbLayer backdoorDemoNet (Fin.last 2)
        (-svdTail (backdoorDemoNet (Fin.last 2)) D hk)) (leakyRelu (1 / 2)) x_trig =
      ![-4, 0, 0] := by
    rw [evalSample_perturbFinalLayer_svdTail, happrox, hzt]
    ext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have hm_c : outputMargin backdoorDemoNet (leakyRelu (1 / 2)) x_clean 0 ht = 5 := by
    rw [outputMargin_def, heval_c, logitMargin_eq_dotProduct_classDiffVec _ ht (p := 1) (by decide)]
    · simp [dotProduct, Fin.sum_univ_three]
      norm_num
    · intro i hi
      fin_cases i <;> simp at hi ⊢
  have hm_c_trunc : outputMargin
      (perturbLayer backdoorDemoNet (Fin.last 2)
        (-svdTail (backdoorDemoNet (Fin.last 2)) D hk)) (leakyRelu (1 / 2)) x_clean 0 ht = 8 := by
    rw [outputMargin_def, heval_c_trunc,
      logitMargin_eq_dotProduct_classDiffVec _ ht (p := 1) (by decide)]
    · simp [dotProduct, Fin.sum_univ_three]
    · intro i hi
      fin_cases i <;> simp at hi ⊢
  have hm_t : outputMargin backdoorDemoNet (leakyRelu (1 / 2)) x_trig 0 ht = 1 := by
    rw [outputMargin_def, heval_t, logitMargin_eq_dotProduct_classDiffVec _ ht (p := 2) (by decide)]
    · simp [dotProduct, Fin.sum_univ_three]
      norm_num
    · intro i hi
      fin_cases i <;> simp at hi ⊢; norm_num
  have hm_t_trunc : outputMargin
      (perturbLayer backdoorDemoNet (Fin.last 2)
        (-svdTail (backdoorDemoNet (Fin.last 2)) D hk)) (leakyRelu (1 / 2)) x_trig 0 ht = -4 := by
    rw [outputMargin_def, heval_t_trunc,
      logitMargin_eq_dotProduct_classDiffVec _ ht (p := 2) (by decide)]
    · simp [dotProduct, Fin.sum_univ_three]
    · intro i hi
      fin_cases i <;> simp at hi ⊢
  have hs_c : marginShift (backdoorDemoNet (Fin.last 2)) D hk (classDiffVec 0 1)
      (fun q ↦ upstreamMap backdoorDemoNet (leakyRelu (1 / 2)) (Fin.last 2)
        (sampleCol x_clean) q 0) = -3 := by
    rw [marginShift_def, htail, hzc, dotProduct_classDiffVec]
    simp [Matrix.mulVec_diagonal]
  have hs_t : marginShift (backdoorDemoNet (Fin.last 2)) D hk (classDiffVec 0 2)
      (fun q ↦ upstreamMap backdoorDemoNet (leakyRelu (1 / 2)) (Fin.last 2)
        (sampleCol x_trig) q 0) = 5 := by
    rw [marginShift_def, htail, hzt, dotProduct_classDiffVec]
    simp [Matrix.mulVec_diagonal]
  have horth_in : (1 - rightSingProj D hk) *ᵥ
      (fun q ↦ upstreamMap backdoorDemoNet (leakyRelu (1 / 2)) (Fin.last 2)
        (sampleCol x_trig) q 0) ≠ 0 := by
    rw [hzt]
    intro h0
    have h2 := congr_fun h0 2
    simp [rightSingProj_def, rightTopSubmatrix_def, D, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_three] at h2
  have horth_out : (1 - leftSingProj D hk) *ᵥ classDiffVec (c := 3) 0 2 ≠ 0 := by
    intro h0
    have h2 := congr_fun h0 2
    simp [leftSingProj_def, leftTopSubmatrix_def, D, classDiffVec_apply, Matrix.mulVec,
      dotProduct, Matrix.mul_apply, Fin.sum_univ_three] at h2
  have hrem_t : outputMargin backdoorDemoNet (leakyRelu (1 / 2)) x_trig 0 ht ≤
      Real.sqrt 2 *
        ‖(WithLp.toLp 2 (fun q ↦ upstreamMap backdoorDemoNet (leakyRelu (1 / 2)) (Fin.last 2)
          (sampleCol x_trig) q 0) : EuclideanSpace ℝ (Fin 3))‖ *
        ‖svdTail (backdoorDemoNet (Fin.last 2)) D hk‖ := by
    rw [outputMargin_def, evalSample_eq_finalLayer_mulVec]
    refine remark_low_rank_margin_consistency (backdoorDemoNet (Fin.last 2)) D hk _
      (by decide : (2 : Fin 3) ≠ 0) ht ?_
    rw [← evalSample_eq_finalLayer_mulVec, ← outputMargin_def, hm_t, hs_t]
    norm_num
  refine ⟨hD, hrank, ?_, ?_, ?_, ?_, horth_in, horth_out, ?_, ?_, hrem_t⟩ <;> linarith

end Papers.arxiv_2601_16880
