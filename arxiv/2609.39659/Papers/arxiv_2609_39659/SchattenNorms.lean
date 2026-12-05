module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Aouichaoui, Eun-Young Lee, "A
   Grassmann formula for the spectral order of matrices", arXiv:2609.39659,
   https://arxiv.org/abs/2609.39659. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39659.BlockPinching
public import Papers.arxiv_2609_39659.FamilyTraceEqualities

import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge

/-!
# Schatten $p$-Norms and the Spectral Order: Theorem 3.1 (Section 3, Part II)

This module formalizes Theorem 3.1 and equation `(3.1)` of Mohamed Amine Aouichaoui and
Eun-Young Lee, *"A Grassmann formula for
the spectral order of matrices"* (`arXiv:2609.39659`), together with the weak majorization,
unitarily invariant norm, Schatten $p$-norm, and operator-norm comparison inequalities `(1.1)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39659

open Filter Matrix Set Submodule Topology
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Polynomial

variable {n ι : Type*} {𝕜 : Type*} [RCLike 𝕜]

/-! ### 2. Row Square-Root Matrix $T$, Gram Matrix $H = T^* T$, and Norm Chain `(3.1)` -/

section NormChain

variable [Fintype n] [DecidableEq n]

/-- The $n \times n(m+1)$ row block matrix
$T = \begin{pmatrix} A_0^{1/2} & \cdots & A_m^{1/2} \end{pmatrix}$ in the proof of Theorem 3.1
(Section 3, line 342). -/
def rowSqrtMatrix (A : ℕ → Matrix n n 𝕜) (m : ℕ) : Matrix n (n × Fin (m + 1)) 𝕜 :=
  Matrix.of fun i (j, k) ↦ CFC.sqrt (A k.1) i j

theorem rowSqrtMatrix_def (A : ℕ → Matrix n n 𝕜) (m : ℕ) :
    rowSqrtMatrix A m = Matrix.of fun i (j, k) ↦ CFC.sqrt (A k.1) i j := by
  rfl

@[simp]
theorem rowSqrtMatrix_apply (A : ℕ → Matrix n n 𝕜) (m : ℕ) (i : n) (p : n × Fin (m + 1)) :
    rowSqrtMatrix A m i p = CFC.sqrt (A p.2.1) i p.1 := by
  rfl

/-- The $n(m+1) \times n(m+1)$ Gram matrix $H = T^{\mathrm{H}} T$ in the proof of Theorem 3.1
(Section 3, line 343). -/
def gramSqrtMatrix (A : ℕ → Matrix n n 𝕜) (m : ℕ) :
    Matrix (n × Fin (m + 1)) (n × Fin (m + 1)) 𝕜 :=
  (rowSqrtMatrix A m)ᴴ * rowSqrtMatrix A m

theorem gramSqrtMatrix_def (A : ℕ → Matrix n n 𝕜) (m : ℕ) :
    gramSqrtMatrix A m = (rowSqrtMatrix A m)ᴴ * rowSqrtMatrix A m := by
  rfl

theorem posSemidef_gramSqrtMatrix (A : ℕ → Matrix n n 𝕜) (m : ℕ) :
    (gramSqrtMatrix A m).PosSemidef :=
  posSemidef_conjTranspose_mul_self (rowSqrtMatrix A m)

/-- The $(k, l)$-block of $H = T^{\mathrm{H}} T$ is $A_k^{1/2} A_l^{1/2}$
(Section 3, lines 343, 364). -/
theorem gramSqrtMatrix_block (A : ℕ → Matrix n n 𝕜)
    (m : ℕ) (k l : Fin (m + 1)) (i j : n) :
    gramSqrtMatrix A m (i, k) (j, l) = (CFC.sqrt (A k.1) * CFC.sqrt (A l.1)) i j := by
  have hk : (CFC.sqrt (A k.1)).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A k.1))).isHermitian
  simp only [gramSqrtMatrix_def, Matrix.mul_apply, conjTranspose_apply, rowSqrtMatrix_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← conjTranspose_apply, hk.eq]

@[simp]
theorem gramSqrtMatrix_apply (A : ℕ → Matrix n n 𝕜) (m : ℕ) (p q : n × Fin (m + 1)) :
    gramSqrtMatrix A m p q = (CFC.sqrt (A p.2.1) * CFC.sqrt (A q.2.1)) p.1 q.1 := by
  exact gramSqrtMatrix_block A m p.2 q.2 p.1 q.1

/-- In the proof of Theorem 3.1 (Section 3, line 346),
$T T^{\mathrm{H}} = S = \sum_{j=0}^m A_j$. -/
theorem rowSqrtMatrix_mul_conjTranspose {A : ℕ → Matrix n n 𝕜}
    (m : ℕ) (hA : ∀ j ≤ m, (A j).PosSemidef) :
    rowSqrtMatrix A m * (rowSqrtMatrix A m)ᴴ = ∑ k : Fin (m + 1), A k.1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_herm : (CFC.sqrt (A k.1)).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A k.1))).isHermitian
  have hk_sq : CFC.sqrt (A k.1) * CFC.sqrt (A k.1) = A k.1 :=
    CFC.sqrt_mul_sqrt_self (A k.1) (hA k.1 (Nat.le_of_lt_succ k.2)).nonneg
  rw [← hk_sq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [conjTranspose_apply, rowSqrtMatrix_apply]
  rw [← conjTranspose_apply, hk_herm.eq]

/-- In the proof of Theorem 3.1 (Section 3, line 350),
$\mathcal{E}_m(H) = L = A_0 \oplus \cdots \oplus A_m$. -/
theorem blockPinch_gramSqrtMatrix {A : ℕ → Matrix n n 𝕜}
    (m : ℕ) (hA : ∀ j ≤ m, (A j).PosSemidef) :
    blockPinch (gramSqrtMatrix A m) = blockDiagonal (fun k : Fin (m + 1) ↦ A k.1) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hkl : k = l
  · subst hkl
    simp [blockPinch_apply,
      CFC.sqrt_mul_sqrt_self (A k.1) (hA k.1 (Nat.le_of_lt_succ k.2)).nonneg,
      blockDiagonal_apply]
  · simp [blockPinch_apply, blockDiagonal_apply, hkl]

/-- For any rectangular matrix $T \in \mathbb{M}_{m_1, m_2}(\mathbb{K})$ and
$i \in \mathrm{Fin}|m_2|$, the $i$-th singular value of $T^{\mathrm{H}} T$ equals the square of the
$i$-th singular value of $T$. -/
theorem singularValues_toEuclideanLin_conjTranspose_mul_self
    {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    (T : Matrix m₁ m₂ 𝕜) (i : Fin (Fintype.card m₂)) :
    (Tᴴ * T).toEuclideanLin.singularValues i = (T.toEuclideanLin.singularValues i) ^ 2 := by
  classical
  have hTT : (Tᴴ * T).PosSemidef := posSemidef_conjTranspose_mul_self T
  have hT := isSymmetric_toEuclideanLin_iff.mpr hTT.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hb (k : Fin (Fintype.card m₂)) :
      (LinearMap.adjoint T.toEuclideanLin ∘ₗ T.toEuclideanLin) (b k) =
        (hTT.isHermitian.eigenvalues₀ k : 𝕜) • b k := by
    have hLin :
        LinearMap.adjoint T.toEuclideanLin ∘ₗ T.toEuclideanLin = (Tᴴ * T).toEuclideanLin := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin, toEuclideanLin, toEuclideanLin,
        toLpLin_mul_same]
    rw [hLin]
    exact hT.apply_eigenvectorBasis finrank_euclideanSpace k
  rw [singularValues_toEuclideanLin_of_posSemidef hTT i,
    T.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b
      hTT.isHermitian.eigenvalues₀_antitone hb i]

/-- For any rectangular matrix $T \in \mathbb{M}_{m_1, m_2}(\mathbb{K})$ and $0 < p$,
$\|T^{\mathrm{H}} T\|_p = \|T\|_{2p}^2$. -/
theorem schattenNorm_conjTranspose_mul_self
    {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    (T : Matrix m₁ m₂ 𝕜) {p : ℝ} (hp : 0 < p) :
    schattenNorm p (Tᴴ * T) = schattenNorm (2 * p) T ^ 2 := by
  have hnonneg :
      0 ≤ ∑ i : Fin (Fintype.card m₂), (T.toEuclideanLin.singularValues i) ^ (2 * p) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (T.toEuclideanLin.singularValues_nonneg i) _
  rw [schattenNorm_def, schattenNorm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul hnonneg]
  have hexp : 1 / (2 * p) * ((2 : ℕ) : ℝ) = 1 / p := by
    push_cast
    field_simp [hp.ne']
  rw [hexp]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [singularValues_toEuclideanLin_conjTranspose_mul_self T i, ← Real.rpow_natCast,
    ← Real.rpow_mul (T.toEuclideanLin.singularValues_nonneg i)]
  push_cast
  rfl

/-- For any rectangular matrix $T \in \mathbb{M}_{m_1, m_2}(\mathbb{K})$ and $0 < p$,
$\|T^{\mathrm{H}} T\|_p = \|T T^{\mathrm{H}}\|_p$. -/
theorem schattenNorm_conjTranspose_mul_self_eq_mul_conjTranspose_self
    {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (T : Matrix m₁ m₂ 𝕜) {p : ℝ} (hp : 0 < p) :
    schattenNorm p (Tᴴ * T) = schattenNorm p (T * Tᴴ) := by
  have h2p : 0 < 2 * p := by positivity
  have h1 := schattenNorm_conjTranspose_mul_self T hp
  have h2 := schattenNorm_conjTranspose_mul_self Tᴴ hp
  rw [conjTranspose_conjTranspose] at h2
  rw [h1, h2, schattenNorm_conjTranspose h2p T]

/-- In the proof of Theorem 3.1 (Section 3, line 358), $\|H\|_p = \|S\|_p$. -/
theorem schattenNorm_gramSqrtMatrix_eq_schattenNorm_sum
    {A : ℕ → Matrix n n 𝕜} (m : ℕ) (hA : ∀ j ≤ m, (A j).PosSemidef) {p : ℝ} (hp : 0 < p) :
    schattenNorm p (gramSqrtMatrix A m) = schattenNorm p (∑ k : Fin (m + 1), A k.1) := by
  rw [gramSqrtMatrix_def,
    schattenNorm_conjTranspose_mul_self_eq_mul_conjTranspose_self (rowSqrtMatrix A m) hp,
    rowSqrtMatrix_mul_conjTranspose m hA]

omit [Fintype n] [DecidableEq n] in
private lemma posSemidef_blockDiagonal [Finite n] [Finite ι] [DecidableEq ι]
    {M : ι → Matrix n n 𝕜} (hM : ∀ k, (M k).PosSemidef) :
    (blockDiagonal M).PosSemidef := by
  cases nonempty_fintype n
  cases nonempty_fintype ι
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_blockDiagonal fun k ↦ (hM k).isHermitian) fun x ↦ ?_
  have hsum :
      star x ⬝ᵥ blockDiagonal M *ᵥ x =
        ∑ k : ι, star (fun i : n ↦ x (i, k)) ⬝ᵥ M k *ᵥ (fun i : n ↦ x (i, k)) := by
    simp only [dotProduct, mulVec, blockDiagonal_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [Finset.sum_comm, Finset.sum_eq_single k]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp
    · intro l _ hlk
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hlk.symm]
    · simp
  rw [hsum]
  exact Finset.sum_nonneg fun k _ ↦ (hM k).dotProduct_mulVec_nonneg _

/-- For positive semidefinite blocks $M_k \in \mathbb{M}_n^+$ and $0 < p$,
$\|\bigoplus_k M_k\|_p^p = \sum_k \|M_k\|_p^p$. -/
theorem schattenNorm_rpow_blockDiagonal_eq_sum [Fintype ι] [DecidableEq ι]
    {M : ι → Matrix n n 𝕜} (hM : ∀ k, (M k).PosSemidef) {p : ℝ} (hp : 0 < p) :
    schattenNorm p (blockDiagonal M) ^ p = ∑ k : ι, schattenNorm p (M k) ^ p := by
  rw [schattenNorm_rpow_eq_re_trace_cfc_of_posSemidef (posSemidef_blockDiagonal hM) hp,
    cfc_blockDiagonal (fun k ↦ (hM k).isHermitian), Matrix.trace_blockDiagonal, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦
    (schattenNorm_rpow_eq_re_trace_cfc_of_posSemidef (hM k) hp).symm

/-- Equation in the proof of Theorem 3.1 (Section 3, line 353):
$$\|L\|_p^p = \|C_m\|_p^p + \sum_{j=0}^{m-1} \|D_{j+1}\|_p^p.$$ -/
theorem schattenNorm_rpow_familyJoinSeq_add_sum_familyMeetSeq
    {A : ℕ → Matrix n n 𝕜} (m : ℕ) (hA : ∀ j ≤ m, (A j).PosSemidef) {p : ℝ} (hp : 0 < p) :
    schattenNorm p (familyJoinSeq A m) ^ p +
        ∑ j : Fin m, schattenNorm p (familyMeetSeq A (j.1 + 1)) ^ p =
      schattenNorm p (blockDiagonal (fun k : Fin (m + 1) ↦ A k.1)) ^ p := by
  have htr := congrArg RCLike.re
    (trace_cfc_familyJoinSeq_add_sum_trace_cfc_familyMeetSeq
      m (fun j hj ↦ (hA j hj).isHermitian) (fun t : ℝ ↦ t ^ p))
  rw [map_add, map_sum, map_sum] at htr
  rw [schattenNorm_rpow_eq_re_trace_cfc_of_posSemidef (posSemidef_familyJoinSeq m hA) hp,
    schattenNorm_rpow_blockDiagonal_eq_sum
      (fun k : Fin (m + 1) ↦ hA k.1 (Nat.le_of_lt_succ k.2)) hp]
  have hD :
      (∑ j : Fin m, schattenNorm p (familyMeetSeq A (j.1 + 1)) ^ p) =
        ∑ j : Fin m, RCLike.re (cfc (fun t : ℝ ↦ t ^ p) (familyMeetSeq A (j.1 + 1))).trace :=
    Finset.sum_congr rfl fun j _ ↦
      schattenNorm_rpow_eq_re_trace_cfc_of_posSemidef
        (posSemidef_familyMeetSeq (j.1 + 1) fun k hk ↦ hA k (le_trans hk j.2)) hp
  have hL :
      (∑ k : Fin (m + 1), schattenNorm p (A k.1) ^ p) =
        ∑ k : Fin (m + 1), RCLike.re (cfc (fun t : ℝ ↦ t ^ p) (A k.1)).trace :=
    Finset.sum_congr rfl fun k _ ↦
      schattenNorm_rpow_eq_re_trace_cfc_of_posSemidef (hA k.1 (Nat.le_of_lt_succ k.2)) hp
  rw [hD, hL, htr]

/-- **Norm chain `(3.1)`** (`\label{eq:norm-chain}`, Section 3, lines 355–359):
For $A_0, \dots, A_m \in \mathbb{M}_n^+$ and $1 \le p < \infty$,
$$\|C_m\|_p \le \|L\|_p = \|\mathcal{E}_m(H)\|_p \le \|H\|_p = \|S\|_p.$$ -/
theorem schattenNorm_chain_familyJoinSeq
    {A : ℕ → Matrix n n 𝕜} (m : ℕ) (hA : ∀ j ≤ m, (A j).PosSemidef) {p : ℝ} (hp : 1 ≤ p) :
    schattenNorm p (familyJoinSeq A m) ≤
        schattenNorm p (blockDiagonal (fun k : Fin (m + 1) ↦ A k.1)) ∧
      schattenNorm p (blockDiagonal (fun k : Fin (m + 1) ↦ A k.1)) =
        schattenNorm p (blockPinch (gramSqrtMatrix A m)) ∧
      schattenNorm p (blockPinch (gramSqrtMatrix A m)) ≤
        schattenNorm p (gramSqrtMatrix A m) ∧
      schattenNorm p (gramSqrtMatrix A m) =
        schattenNorm p (∑ k : Fin (m + 1), A k.1) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpow_le :
      schattenNorm p (familyJoinSeq A m) ^ p ≤
        schattenNorm p (blockDiagonal (fun k : Fin (m + 1) ↦ A k.1)) ^ p := by
    rw [← schattenNorm_rpow_familyJoinSeq_add_sum_familyMeetSeq m hA hp0]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (schattenNorm_nonneg p _) p)
  have hCL :
      schattenNorm p (familyJoinSeq A m) ≤
        schattenNorm p (blockDiagonal (fun k : Fin (m + 1) ↦ A k.1)) := by
    calc schattenNorm p (familyJoinSeq A m)
        = (schattenNorm p (familyJoinSeq A m) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (schattenNorm_nonneg p _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ (schattenNorm p (blockDiagonal (fun k : Fin (m + 1) ↦ A k.1)) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (schattenNorm_nonneg p _) p) hpow_le
            (one_div_pos.mpr hp0).le
      _ = schattenNorm p (blockDiagonal (fun k : Fin (m + 1) ↦ A k.1)) := by
          rw [← Real.rpow_mul (schattenNorm_nonneg p _), mul_one_div_cancel hp0.ne', Real.rpow_one]
  exact ⟨hCL, by rw [blockPinch_gramSqrtMatrix m hA],
    schattenNorm_blockPinch_le hp (gramSqrtMatrix A m),
    schattenNorm_gramSqrtMatrix_eq_schattenNorm_sum m hA hp0⟩

/-- For $A_0, \dots, A_m \in \mathbb{M}_n^+$ and $1 \le p < \infty$,
$\|C_m\|_p \le \|\sum_{j=0}^m A_j\|_p$. -/
theorem schattenNorm_familyJoinSeq_le_schattenNorm_sum
    {A : ℕ → Matrix n n 𝕜} (m : ℕ) (hA : ∀ j ≤ m, (A j).PosSemidef) {p : ℝ} (hp : 1 ≤ p) :
    schattenNorm p (familyJoinSeq A m) ≤ schattenNorm p (∑ k : Fin (m + 1), A k.1) := by
  rcases schattenNorm_chain_familyJoinSeq m hA hp with ⟨h1, h2, h3, h4⟩
  linarith

end NormChain

private lemma exists_twoMatrix_fam [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ fam : ℕ → Matrix n n 𝕜,
      (∀ k ≤ 1, (fam k).PosSemidef) ∧
        familyJoinSeq fam 1 = spectralJoin A B ∧
        (∑ k : Fin 2, fam k.1) = A + B ∧
        fam 0 = A ∧ fam 1 = B := by
  refine ⟨fun k ↦ if k = 0 then A else B, fun k _ ↦ ?_, ?_, ?_, by simp, by simp⟩
  · dsimp only
    split_ifs <;> assumption
  · simp [familyJoinSeq_succ, familyJoinSeq_zero]
  · simp [Fin.sum_univ_two]

/-! ### 3. Orthogonal Ranges, Spectral Projections `(373)–(374)`, and Theorem 3.1 -/

section Theorem31

variable [Fintype n]

private lemma mul_eq_zero_symm_of_isHermitian {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A * B = 0) :
    B * A = 0 := by
  rw [← hB.eq, ← hA.eq, ← conjTranspose_mul, hAB, conjTranspose_zero]

variable [DecidableEq n]

private lemma add_pow_succ_of_mul_eq_zero {A B : Matrix n n 𝕜}
    (hAB : A * B = 0) (hBA : B * A = 0) :
    ∀ k : ℕ, (A + B) ^ (k + 1) = A ^ (k + 1) + B ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    have hpowA : A ^ (k + 1) * B = 0 := by
      rw [pow_succ, Matrix.mul_assoc, hAB, Matrix.mul_zero]
    have hpowB : B ^ (k + 1) * A = 0 := by
      rw [pow_succ, Matrix.mul_assoc, hBA, Matrix.mul_zero]
    calc (A + B) ^ (k + 2)
        = (A + B) ^ (k + 1) * (A + B) := pow_succ (A + B) (k + 1)
      _ = (A ^ (k + 1) + B ^ (k + 1)) * (A + B) := by
          rw [add_pow_succ_of_mul_eq_zero hAB hBA k]
      _ = (A ^ (k + 1) * A + B ^ (k + 1) * A) + (A ^ (k + 1) * B + B ^ (k + 1) * B) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
      _ = A ^ (k + 2) + B ^ (k + 2) := by
          rw [hpowA, hpowB, add_zero, zero_add, ← pow_succ, ← pow_succ]

private lemma aeval_add_of_mul_eq_zero {A B : Matrix n n 𝕜}
    (hAB : A * B = 0) (hBA : B * A = 0) (q : ℝ[X]) :
    Polynomial.aeval (A + B) q + (algebraMap ℝ (Matrix n n 𝕜)) (q.eval 0) =
      Polynomial.aeval A q + Polynomial.aeval B q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, map_add, map_add, map_add, map_add]
    calc Polynomial.aeval (A + B) p + Polynomial.aeval (A + B) q +
          ((algebraMap ℝ (Matrix n n 𝕜)) (p.eval 0) + (algebraMap ℝ (Matrix n n 𝕜)) (q.eval 0))
        = (Polynomial.aeval (A + B) p + (algebraMap ℝ (Matrix n n 𝕜)) (p.eval 0)) +
          (Polynomial.aeval (A + B) q + (algebraMap ℝ (Matrix n n 𝕜)) (q.eval 0)) := by abel
      _ = (Polynomial.aeval A p + Polynomial.aeval B p) +
          (Polynomial.aeval A q + Polynomial.aeval B q) := by rw [hp, hq]
      _ = (Polynomial.aeval A p + Polynomial.aeval A q) +
          (Polynomial.aeval B p + Polynomial.aeval B q) := by abel
  | monomial d c =>
    cases d with
    | zero =>
      simp
    | succ k =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, zero_pow (Nat.succ_ne_zero k), mul_zero,
        map_zero, add_zero, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X_pow, add_pow_succ_of_mul_eq_zero hAB hBA k, Matrix.mul_add]

private lemma aeval_mul_of_mul_eq_zero {A B : Matrix n n 𝕜}
    (hAB : A * B = 0) (q : ℝ[X]) :
    Polynomial.aeval A q * B = (algebraMap ℝ (Matrix n n 𝕜)) (q.eval 0) * B := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.eval_add, map_add, Matrix.add_mul, hp, hq]
  | monomial d c =>
    cases d with
    | zero =>
      simp
    | succ k =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, zero_pow (Nat.succ_ne_zero k), mul_zero,
        map_zero, Matrix.zero_mul, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        pow_succ, Matrix.mul_assoc, Matrix.mul_assoc, hAB, Matrix.mul_zero, Matrix.mul_zero]

private lemma mul_aeval_of_mul_eq_zero {A B : Matrix n n 𝕜}
    (hAB : A * B = 0) (q : ℝ[X]) :
    A * Polynomial.aeval B q = A * (algebraMap ℝ (Matrix n n 𝕜)) (q.eval 0) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.eval_add, map_add, Matrix.mul_add, hp, hq]
  | monomial d c =>
    cases d with
    | zero =>
      simp
    | succ k =>
      have halg : ∀ Z : Matrix n n 𝕜,
          (algebraMap ℝ (Matrix n n 𝕜)) c * Z = (c : 𝕜) • Z := fun Z ↦ by
        ext i j
        simp [Algebra.algebraMap_eq_smul_one]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, zero_pow (Nat.succ_ne_zero k), mul_zero,
        map_zero, Matrix.mul_zero, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        halg, Matrix.mul_smul, pow_succ', ← Matrix.mul_assoc, hAB, Matrix.zero_mul, smul_zero]

/-- If $A, B \in \mathbb{M}_n^{\mathrm{h}}$ satisfy $A B = 0$, then for every
$f : \mathbb{R} \to \mathbb{R}$ with $f(0) = 0$,
$\mathrm{cfc}\,f\,(A + B) = \mathrm{cfc}\,f\,A + \mathrm{cfc}\,f\,B$. -/
theorem cfc_add_of_mul_eq_zero {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A * B = 0)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    cfc f (A + B) = cfc f A + cfc f B := by
  classical
  have hBA := mul_eq_zero_symm_of_isHermitian hA hB hAB
  set s : Finset ℝ :=
    insert 0 ((A + B).finite_real_spectrum.toFinset ∪
      A.finite_real_spectrum.toFinset ∪ B.finite_real_spectrum.toFinset)
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id (s := (s : Set ℝ))) ht
  have hq0 : q.eval 0 = 0 := (hq 0 (Finset.mem_insert_self 0 _)).trans hf0
  have h1 : cfc f (A + B) = Polynomial.aeval (A + B) q := by
    rw [← cfc_polynomial q (A + B) (hA.add hB).isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have h2 : cfc f A = Polynomial.aeval A q := by
    rw [← cfc_polynomial q A hA.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have h3 : cfc f B = Polynomial.aeval B q := by
    rw [← cfc_polynomial q B hB.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have haeval := aeval_add_of_mul_eq_zero hAB hBA q
  rw [hq0, map_zero, add_zero] at haeval
  rw [h1, h2, h3, haeval]

/-- If $A, B \in \mathbb{M}_n^{\mathrm{h}}$ satisfy $A B = 0$, then for every
$f, g : \mathbb{R} \to \mathbb{R}$ with $f(0) = 0$ and $g(0) = 0$,
$(\mathrm{cfc}\,f\,A) (\mathrm{cfc}\,g\,B) = 0$. -/
theorem cfc_mul_cfc_of_mul_eq_zero {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A * B = 0)
    {f g : ℝ → ℝ} (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    cfc f A * cfc g B = 0 := by
  classical
  set sA : Finset ℝ := insert 0 A.finite_real_spectrum.toFinset
  set qA : ℝ[X] := Lagrange.interpolate sA id f
  have hqA : ∀ t ∈ sA, qA.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id (s := (sA : Set ℝ))) ht
  have hqA0 : qA.eval 0 = 0 := (hqA 0 (Finset.mem_insert_self 0 _)).trans hf0
  have hcfcA : cfc f A = Polynomial.aeval A qA := by
    rw [← cfc_polynomial qA A hA.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hqA t (by simp [sA, ht])).symm
  have hcfAB : cfc f A * B = 0 := by
    rw [hcfcA, aeval_mul_of_mul_eq_zero hAB qA, hqA0, map_zero, Matrix.zero_mul]
  set sB : Finset ℝ := insert 0 B.finite_real_spectrum.toFinset
  set qB : ℝ[X] := Lagrange.interpolate sB id g
  have hqB : ∀ t ∈ sB, qB.eval t = g t := fun t ht ↦
    Lagrange.eval_interpolate_at_node g (Set.injOn_id (s := (sB : Set ℝ))) ht
  have hqB0 : qB.eval 0 = 0 := (hqB 0 (Finset.mem_insert_self 0 _)).trans hg0
  have hcfcB : cfc g B = Polynomial.aeval B qB := by
    rw [← cfc_polynomial qB B hB.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hqB t (by simp [sB, ht])).symm
  rw [hcfcB, mul_aeval_of_mul_eq_zero hcfAB qB, hqB0, map_zero, Matrix.mul_zero]

/-- For orthogonal projections $P, Q$ with $P Q = 0$, $P \vee Q = P + Q$. -/
theorem projJoin_eq_add_of_mul_eq_zero {P Q : Matrix n n 𝕜}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P * Q = 0) :
    projJoin P Q = P + Q := by
  have hQP : Q * P = 0 := mul_eq_zero_symm_of_isHermitian hP.isHermitian hQ.isHermitian hPQ
  have hPQ_proj : IsStarProjection (P + Q) := by
    rw [isStarProjection_iff']
    refine ⟨?_, (hP.isHermitian.add hQ.isHermitian).eq⟩
    calc (P + Q) * (P + Q)
        = (P * P + Q * P) + (P * Q + Q * Q) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
      _ = P + Q := by
          rw [hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq, hPQ, hQP, add_zero, zero_add]
  have hrange : matRange P ⊔ matRange Q = matRange (P + Q) := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · intro y hy
        rw [mem_matRange_iff] at hy ⊢
        rcases hy with ⟨x, rfl⟩
        refine ⟨P.toEuclideanLin x, ?_⟩
        rw [show (P + Q).toEuclideanLin (P.toEuclideanLin x) =
          (((P + Q) * P).toEuclideanLin x) by simp [toEuclideanLin, toLpLin_mul_same],
          Matrix.add_mul, hP.isIdempotentElem.eq, hQP, add_zero]
      · intro y hy
        rw [mem_matRange_iff] at hy ⊢
        rcases hy with ⟨x, rfl⟩
        refine ⟨Q.toEuclideanLin x, ?_⟩
        rw [show (P + Q).toEuclideanLin (Q.toEuclideanLin x) =
          (((P + Q) * Q).toEuclideanLin x) by simp [toEuclideanLin, toLpLin_mul_same],
          Matrix.add_mul, hPQ, zero_add, hQ.isIdempotentElem.eq]
    · intro y hy
      rw [mem_matRange_iff] at hy
      rcases hy with ⟨x, rfl⟩
      rw [map_add, LinearMap.add_apply]
      exact Submodule.add_mem_sup (mem_matRange_iff.mpr ⟨x, rfl⟩) (mem_matRange_iff.mpr ⟨x, rfl⟩)
  rw [projJoin_def, hrange, subspaceProj_matRange_of_isStarProjection hPQ_proj]

/-- If $M \in \mathbb{M}_n^+$ is positive semidefinite and $t < 0$, then $E_M(t) = I_n$. -/
theorem spectralProj_of_posSemidef_of_lt_zero {M : Matrix n n 𝕜} (hM : M.PosSemidef)
    {t : ℝ} (ht : t < 0) :
    spectralProj M t = 1 := by
  rw [spectralProj_def]
  have h1 : cfc (Set.indicator (Set.Ioi t) (1 : ℝ → ℝ)) M = cfc (fun _ : ℝ ↦ (1 : ℝ)) M := by
    refine cfc_congr fun x hx ↦ ?_
    have hx0 : 0 ≤ x := by
      rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      rcases hx with ⟨i, rfl⟩
      exact hM.eigenvalues_nonneg i
    exact Set.indicator_of_mem (Set.mem_Ioi.mpr (lt_of_lt_of_le ht hx0)) _
  rw [h1, cfc_const_one ℝ M hM.isHermitian.isSelfAdjoint]

/-- If $A, B \in \mathbb{M}_n^{\mathrm{h}}$ satisfy $A B = 0$ and $0 \le t$, then
$E_{A+B}(t) = E_A(t) + E_B(t)$ and $E_A(t) E_B(t) = 0$. -/
theorem spectralProj_add_of_mul_eq_zero {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A * B = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    spectralProj (A + B) t = spectralProj A t + spectralProj B t ∧
      spectralProj A t * spectralProj B t = 0 := by
  have hf0 : Set.indicator (Set.Ioi t) (1 : ℝ → ℝ) 0 = 0 :=
    Set.indicator_of_notMem (by simp [ht]) _
  exact ⟨by simp only [spectralProj_def, cfc_add_of_mul_eq_zero hA hB hAB hf0],
    by simp only [spectralProj_def, cfc_mul_cfc_of_mul_eq_zero hA hB hAB hf0 hf0]⟩

/-- If $A, B \in \mathbb{M}_n^+$ satisfy $A B = 0$, then $A \vee B = A + B$ and $A \wedge B = 0$. -/
theorem spectralJoin_eq_add_of_mul_eq_zero {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A * B = 0) :
    spectralJoin A B = A + B := by
  rw [eq_iff_forall_spectralProj_eq (isHermitian_spectralJoin A B)
    (hA.isHermitian.add hB.isHermitian)]
  intro t
  rcases lt_or_ge t 0 with ht | ht
  · rw [spectralProj_of_posSemidef_of_lt_zero (posSemidef_spectralJoin hA hB) ht,
      spectralProj_of_posSemidef_of_lt_zero (hA.add hB) ht]
  · rcases spectralProj_add_of_mul_eq_zero hA.isHermitian hB.isHermitian hAB ht with ⟨hadd, hmul⟩
    rw [spectralProj_spectralJoin hA.isHermitian hB.isHermitian t, hadd,
      projJoin_eq_add_of_mul_eq_zero (isStarProjection_spectralProj A t)
        (isStarProjection_spectralProj B t) hmul]

/-- Finite-family spectral projection additivity (Section 3, equations `(373)–(374)`):
if $A_0, \dots, A_m \in \mathbb{M}_n^+$ satisfy $A_i A_j = 0$ for all $i \ne j$, then for every
$m : \mathbb{N}$,
$$C_m = \sum_{k : \mathrm{Fin}(m+1)} A_k,$$
and for every $t \ge 0$,
$$E_{\sum_k A_k}(t) = \sum_{k : \mathrm{Fin}(m+1)} E_{A_k}(t) = E_{C_m}(t).$$ -/
theorem familyJoinSeq_eq_sum_of_pairwise_mul_eq_zero {A : ℕ → Matrix n n 𝕜}
    (m : ℕ) (hA : ∀ j ≤ m, (A j).PosSemidef)
    (horth : ∀ i j : Fin (m + 1), i ≠ j → A i.1 * A j.1 = 0) :
    familyJoinSeq A m = ∑ k : Fin (m + 1), A k.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hAm : ∀ j ≤ m, (A j).PosSemidef := fun j hj ↦ hA j (Nat.le_succ_of_le hj)
    have horth_m : ∀ i j : Fin (m + 1), i ≠ j → A i.1 * A j.1 = 0 := fun i j hij ↦
      horth i.castSucc j.castSucc (Fin.castSucc_inj.not.mpr hij)
    have ihm := ih hAm horth_m
    have hmul : familyJoinSeq A m * A (m + 1) = 0 := by
      rw [ihm, Matrix.sum_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact horth i.castSucc (Fin.last (m + 1)) (Fin.castSucc_ne_last i)
    rw [familyJoinSeq_succ, Fin.sum_univ_castSucc]
    dsimp only [Fin.val_castSucc, Fin.val_last]
    rw [← ihm]
    exact spectralJoin_eq_add_of_mul_eq_zero
      (posSemidef_familyJoinSeq m hAm) (hA (m + 1) le_rfl) hmul

/-- Equation `(373)–(374)` in the proof of Theorem 3.1 (Section 3, lines 371–375):
when $A_i A_j = 0$ for $i \ne j$ and $t \ge 0$,
$$E_S(t) = \sum_{k : \mathrm{Fin}(m+1)} E_{A_k}(t) = E_{C_m}(t).$$ -/
theorem spectralProj_sum_eq_sum_of_pairwise_mul_eq_zero {A : ℕ → Matrix n n 𝕜}
    (m : ℕ) (hA : ∀ j ≤ m, (A j).PosSemidef)
    (horth : ∀ i j : Fin (m + 1), i ≠ j → A i.1 * A j.1 = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    spectralProj (∑ k : Fin (m + 1), A k.1) t =
      ∑ k : Fin (m + 1), spectralProj (A k.1) t ∧
    spectralProj (familyJoinSeq A m) t =
      ∑ k : Fin (m + 1), spectralProj (A k.1) t := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hAm : ∀ j ≤ m, (A j).PosSemidef := fun j hj ↦ hA j (Nat.le_succ_of_le hj)
    have horth_m : ∀ i j : Fin (m + 1), i ≠ j → A i.1 * A j.1 = 0 := fun i j hij ↦
      horth i.castSucc j.castSucc (Fin.castSucc_inj.not.mpr hij)
    have ihm := (ih hAm horth_m).1
    have hCeq := familyJoinSeq_eq_sum_of_pairwise_mul_eq_zero (m + 1) hA horth
    have hmul : (∑ k : Fin (m + 1), A k.1) * A (m + 1) = 0 := by
      rw [Matrix.sum_mul]
      refine Finset.sum_eq_zero fun i _ ↦
        horth i.castSucc (Fin.last (m + 1)) (Fin.castSucc_ne_last i)
    have hsum_psd : (∑ k : Fin (m + 1), A k.1).PosSemidef :=
      posSemidef_sum _ fun k _ ↦ hAm k.1 (Nat.le_of_lt_succ k.2)
    have hadd := (spectralProj_add_of_mul_eq_zero hsum_psd.isHermitian
      (hA (m + 1) le_rfl).isHermitian hmul ht).1
    have h1 :
        spectralProj (∑ k : Fin (m + 2), A k.1) t =
          ∑ k : Fin (m + 2), spectralProj (A k.1) t := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := m + 1)]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [hadd, ihm]
    exact ⟨h1, by rw [hCeq, h1]⟩

/-- **Theorem 3.1, first equivalence** (`\label{thm:schatten}`, Section 3, lines 327–335):
Let $A_0, \dots, A_m \in \mathbb{M}_n^+$, $C_m = \bigvee_{j=0}^m A_j$,
$S = \sum_{j=0}^m A_j$, and $1 < p < \infty$. Then
$$\|C_m\|_p = \|S\|_p \iff \forall i j : \mathrm{Fin}(m+1),\, i \ne j \to A_i A_j = 0.$$ -/
theorem schattenNorm_familyJoinSeq_eq_schattenNorm_sum_iff_pairwise_mul_eq_zero
    {A : ℕ → Matrix n n 𝕜} (m : ℕ) (hA : ∀ j ≤ m, (A j).PosSemidef) {p : ℝ} (hp : 1 < p) :
    schattenNorm p (familyJoinSeq A m) = schattenNorm p (∑ k : Fin (m + 1), A k.1) ↔
      ∀ i j : Fin (m + 1), i ≠ j → A i.1 * A j.1 = 0 := by
  refine ⟨fun heq i j hij ↦ ?_, fun horth ↦ ?_⟩
  · rcases schattenNorm_chain_familyJoinSeq m hA hp.le with ⟨h1, h2, h3, h4⟩
    have hpinch_eq :
        schattenNorm p (blockPinch (gramSqrtMatrix A m)) =
          schattenNorm p (gramSqrtMatrix A m) := by
      linarith
    have hH_eq :
        gramSqrtMatrix A m = blockPinch (gramSqrtMatrix A m) :=
      (schattenNorm_blockPinch_eq_iff hp (gramSqrtMatrix A m)).mp hpinch_eq
    have hsqrt_zero : CFC.sqrt (A i.1) * CFC.sqrt (A j.1) = 0 := by
      ext r s
      have hentry := congrFun (congrFun hH_eq (r, i)) (s, j)
      simpa [gramSqrtMatrix_block A m i j r s, blockPinch_apply, hij] using hentry
    calc A i.1 * A j.1
        = (CFC.sqrt (A i.1) * CFC.sqrt (A i.1)) * (CFC.sqrt (A j.1) * CFC.sqrt (A j.1)) := by
          rw [CFC.sqrt_mul_sqrt_self (A i.1) (hA i.1 (Nat.le_of_lt_succ i.2)).nonneg,
            CFC.sqrt_mul_sqrt_self (A j.1) (hA j.1 (Nat.le_of_lt_succ j.2)).nonneg]
      _ = CFC.sqrt (A i.1) * (CFC.sqrt (A i.1) * CFC.sqrt (A j.1)) * CFC.sqrt (A j.1) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [hsqrt_zero, Matrix.mul_zero, Matrix.zero_mul]
  · rw [familyJoinSeq_eq_sum_of_pairwise_mul_eq_zero m hA horth]

/-- **Theorem 3.1, second equivalence** (`\label{thm:schatten}`, Section 3, line 336):
For $A_0, \dots, A_m \in \mathbb{M}_n^+$,
$$C_m = \sum_{k=0}^m A_k \iff \forall i j : \mathrm{Fin}(m+1),\, i \ne j \to A_i A_j = 0.$$ -/
theorem familyJoinSeq_eq_sum_iff_pairwise_mul_eq_zero
    {A : ℕ → Matrix n n 𝕜} (m : ℕ) (hA : ∀ j ≤ m, (A j).PosSemidef) :
    familyJoinSeq A m = (∑ k : Fin (m + 1), A k.1) ↔
      ∀ i j : Fin (m + 1), i ≠ j → A i.1 * A j.1 = 0 := by
  refine ⟨fun hEq ↦ ?_, familyJoinSeq_eq_sum_of_pairwise_mul_eq_zero m hA⟩
  have hnorm : schattenNorm 2 (familyJoinSeq A m) = schattenNorm 2 (∑ k : Fin (m + 1), A k.1) := by
    rw [hEq]
  exact (schattenNorm_familyJoinSeq_eq_schattenNorm_sum_iff_pairwise_mul_eq_zero
    m hA one_lt_two).mp hnorm

/-- **Theorem 3.1, norm-equality vs matrix-equality equivalence** (`\label{thm:schatten}`,
Section 3, lines 332–336):
For $A_0, \dots, A_m \in \mathbb{M}_n^+$ and $1 < p < \infty$,
$$\|C_m\|_p = \left\|\sum_{k=0}^m A_k\right\|_p \iff C_m = \sum_{k=0}^m A_k.$$ -/
theorem schattenNorm_familyJoinSeq_eq_schattenNorm_sum_iff_familyJoinSeq_eq_sum
    {A : ℕ → Matrix n n 𝕜} (m : ℕ) (hA : ∀ j ≤ m, (A j).PosSemidef) {p : ℝ} (hp : 1 < p) :
    schattenNorm p (familyJoinSeq A m) = schattenNorm p (∑ k : Fin (m + 1), A k.1) ↔
      familyJoinSeq A m = ∑ k : Fin (m + 1), A k.1 :=
  (schattenNorm_familyJoinSeq_eq_schattenNorm_sum_iff_pairwise_mul_eq_zero m hA hp).trans
    (familyJoinSeq_eq_sum_iff_pairwise_mul_eq_zero m hA).symm

/-- **Two-matrix specialization of Theorem 3.1 and equation `(1.1)`**:
For $A, B \in \mathbb{M}_n^+$ and $1 \le p < \infty$,
$\|A \vee B\|_p \le \|A + B\|_p$, and for $1 < p < \infty$,
$$\|A \vee B\|_p = \|A + B\|_p \iff A B = 0 \iff A \vee B = A + B.$$ -/
theorem schattenNorm_spectralJoin_le_schattenNorm_add
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) {p : ℝ} (hp : 1 ≤ p) :
    schattenNorm p (spectralJoin A B) ≤ schattenNorm p (A + B) := by
  rcases exists_twoMatrix_fam hA hB with ⟨fam, hfam, hC, hS, -, -⟩
  simpa only [hC, hS] using schattenNorm_familyJoinSeq_le_schattenNorm_sum 1 hfam hp

theorem schattenNorm_spectralJoin_eq_schattenNorm_add_iff_mul_eq_zero
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) {p : ℝ} (hp : 1 < p) :
    schattenNorm p (spectralJoin A B) = schattenNorm p (A + B) ↔ A * B = 0 := by
  rcases exists_twoMatrix_fam hA hB with ⟨fam, hfam, hC, hS, h0, h1⟩
  have heq :=
    schattenNorm_familyJoinSeq_eq_schattenNorm_sum_iff_pairwise_mul_eq_zero 1 hfam hp
  rw [hC, hS] at heq
  refine heq.trans ⟨fun h ↦ ?_, fun hAB i j hij ↦ ?_⟩
  · simpa [h0, h1] using h 0 1 (by decide)
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [h0, h1] using hAB
    · simpa [h0, h1] using mul_eq_zero_symm_of_isHermitian hA.isHermitian hB.isHermitian hAB
    · exact (hij rfl).elim

/-- Taking $p \to \infty$ gives the operator-norm inequality $\|A \vee B\| \le \|A + B\|$
for $A, B \in \mathbb{M}_n^+$ (Section 1, equation `(1.1)`). -/
theorem l2_opNorm_spectralJoin_le_l2_opNorm_add
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ‖spectralJoin A B‖ ≤ ‖A + B‖ := by
  refine le_of_tendsto_of_tendsto
    (tendsto_schattenNorm_atTop (spectralJoin A B))
    (tendsto_schattenNorm_atTop (A + B)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
  exact schattenNorm_spectralJoin_le_schattenNorm_add hA hB hp

end Theorem31

/-! ### 4. Weak Majorization and Unitarily Invariant Norm Inequalities `(1.1)` -/

section WeakMajorization

variable [Fintype n] [DecidableEq n]

private lemma prefixSum_eigenvalues₀_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {X : Matrix α α 𝕜} (hX : X.IsHermitian) (e : β ≃ α) (r : ℕ) :
    TauCeti.prefixSum r (hX.submatrix e).eigenvalues₀ = TauCeti.prefixSum r hX.eigenvalues₀ := by
  have hchar : (X.submatrix e e).charpoly = X.charpoly := by
    simpa [Matrix.reindex_apply] using Matrix.charpoly_reindex e.symm X
  have hlist :
      List.ofFn (hX.submatrix e).eigenvalues₀ = List.ofFn hX.eigenvalues₀ := by
    rw [← (hX.submatrix e).sort_roots_charpoly_eq_eigenvalues₀,
      ← hX.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  have hcard : Fintype.card β = Fintype.card α := Fintype.card_congr e
  rcases le_or_gt r (Fintype.card α) with hr | hr
  · have hr' : r ≤ Fintype.card β := hcard.symm ▸ hr
    rw [TauCeti.prefixSum_eq_sum_castLE hr', TauCeti.prefixSum_eq_sum_castLE hr]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 : j.1 < Fintype.card β := lt_of_lt_of_le j.2 hr'
    have hj2 : j.1 < Fintype.card α := lt_of_lt_of_le j.2 hr
    have hget := congrArg (fun l : List ℝ ↦ l[j.1]?) hlist
    simpa [hj1, hj2, Fin.castLE] using hget
  · rw [TauCeti.prefixSum_of_le (hcard ▸ hr.le), TauCeti.prefixSum_of_le hr.le]
    have hsum := congrArg List.sum hlist
    simpa only [List.sum_ofFn] using hsum

private lemma eigenvalues₀_eq_of_eq {α : Type*} [Fintype α] [DecidableEq α]
    {X Y : Matrix α α 𝕜} (hXY : X = Y) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    hX.eigenvalues₀ = hY.eigenvalues₀ := by
  subst hXY
  rfl

/-- **Finite-family weak majorization inequality**:
for $A_0, \dots, A_m \in \mathbb{M}_n^+$, $C_m = \bigvee_{j=0}^m A_j$ is weakly majorized by
$S = \sum_{j=0}^m A_j$, i.e., $\sigma(C_m) \prec_w \sigma(S)$. -/
theorem isWeaklyMajorizedBy_singularValues_familyJoinSeq_sum
    {A : ℕ → Matrix n n 𝕜} (m : ℕ) (hA : ∀ j ≤ m, (A j).PosSemidef) :
    TauCeti.IsWeaklyMajorizedBy
      (fun i : Fin (Fintype.card n) ↦ (familyJoinSeq A m).toEuclideanLin.singularValues i)
      (fun i : Fin (Fintype.card n) ↦
        (∑ k : Fin (m + 1), A k.1).toEuclideanLin.singularValues i) := by
  let C : Matrix n n 𝕜 := familyJoinSeq A m
  let S : Matrix n n 𝕜 := ∑ k : Fin (m + 1), A k.1
  let M : Matrix (n × Fin (m + 1)) (n × Fin (m + 1)) 𝕜 :=
    blockDiagonal (familyJoinMeetBlock A m)
  let L : Matrix (n × Fin (m + 1)) (n × Fin (m + 1)) 𝕜 :=
    blockDiagonal (fun k : Fin (m + 1) ↦ A k.1)
  let H : Matrix (n × Fin (m + 1)) (n × Fin (m + 1)) 𝕜 := gramSqrtMatrix A m
  let T : Matrix n (n × Fin (m + 1)) 𝕜 := rowSqrtMatrix A m
  have hC : C.PosSemidef := posSemidef_familyJoinSeq m hA
  have hS : S.PosSemidef := posSemidef_sum _ fun k _ ↦ hA k.1 (Nat.le_of_lt_succ k.2)
  have hM_blk : ∀ k : Fin (m + 1), (familyJoinMeetBlock A m k).PosSemidef := by
    intro k
    induction k using Fin.cases with
    | zero => simpa using hC
    | succ j =>
      simpa using posSemidef_familyMeetSeq (j.1 + 1) fun t ht ↦ hA t (le_trans ht j.2)
  have hM_psd : M.PosSemidef := posSemidef_blockDiagonal hM_blk
  have hL_psd : L.PosSemidef :=
    posSemidef_blockDiagonal fun k : Fin (m + 1) ↦ hA k.1 (Nat.le_of_lt_succ k.2)
  have hH_psd : H.PosSemidef := posSemidef_gramSqrtMatrix A m
  refine ⟨fun _ _ hij ↦ C.toEuclideanLin.singularValues_antitone hij,
    fun _ _ hij ↦ S.toEuclideanLin.singularValues_antitone hij,
    fun _ ↦ C.toEuclideanLin.singularValues_nonneg _,
    fun _ ↦ S.toEuclideanLin.singularValues_nonneg _, fun k ↦ ?_⟩
  let r : ℕ := min k (Fintype.card n)
  have hrn : r ≤ Fintype.card n := min_le_right k (Fintype.card n)
  have hcard_le : Fintype.card n ≤ Fintype.card (n × Fin (m + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
  have hrM : r ≤ Fintype.card (n × Fin (m + 1)) := hrn.trans hcard_le
  let hCsym := isSymmetric_toEuclideanLin_iff.mpr hC.isHermitian
  let b := hCsym.eigenvectorBasis finrank_euclideanSpace
  let f₀ : n ↪ n × Fin (m + 1) := ⟨fun i ↦ (i, 0), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  let emb : EuclideanSpace 𝕜 n →ₗᵢ[𝕜] EuclideanSpace 𝕜 (n × Fin (m + 1)) :=
    LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f₀
  let u : Fin r → EuclideanSpace 𝕜 (n × Fin (m + 1)) :=
    fun j ↦ emb (b (Fin.castLE hrn j))
  have hu_ortho : Orthonormal 𝕜 u := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [u]
    rw [emb.inner_map_map, orthonormal_iff_ite.mp b.orthonormal]
    simp [Fin.ext_iff]
  have hu_inner (j : Fin r) :
      RCLike.re ⟪u j, M.toEuclideanLin (u j)⟫_𝕜 =
        C.toEuclideanLin.singularValues (Fin.castLE hrn j) := by
    have hsub : M.submatrix f₀ f₀ = C := by
      ext i₁ i₂
      change M (i₁, 0) (i₂, 0) = C i₁ i₂
      simp [M, blockDiagonal_apply, C]
    have hre : RCLike.re ⟪u j, M.toEuclideanLin (u j)⟫_𝕜 =
        RCLike.re ⟪M.toEuclideanLin (u j), u j⟫_𝕜 := by
      rw [← inner_conj_symm, RCLike.conj_re]
    rw [hre]
    dsimp only [u, emb]
    rw [Matrix.inner_toEuclideanLin_piLpExtendByZero M f₀, hsub]
    have heig : C.toEuclideanLin (b (Fin.castLE hrn j)) =
        (hC.isHermitian.eigenvalues₀ (Fin.castLE hrn j) : 𝕜) • b (Fin.castLE hrn j) :=
      hCsym.apply_eigenvectorBasis finrank_euclideanSpace (Fin.castLE hrn j)
    rw [heig, inner_smul_left, orthonormal_iff_ite.mp b.orthonormal,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one,
      RCLike.conj_ofReal, RCLike.ofReal_re,
      singularValues_toEuclideanLin_of_posSemidef hC (Fin.castLE hrn j)]
  have h1 :
      TauCeti.prefixSum k (fun i : Fin (Fintype.card n) ↦ C.toEuclideanLin.singularValues i) ≤
        M.toEuclideanLin.kyFanSum r := by
    rw [← TauCeti.prefixSum_min k, TauCeti.prefixSum_eq_sum_castLE hrn]
    calc ∑ j : Fin r, C.toEuclideanLin.singularValues (Fin.castLE hrn j)
        = ∑ j : Fin r, RCLike.re ⟪u j, M.toEuclideanLin (u j)⟫_𝕜 :=
          Finset.sum_congr rfl fun j _ ↦ (hu_inner j).symm
      _ ≤ M.toEuclideanLin.kyFanSum (Fintype.card (Fin r)) :=
          M.toEuclideanLin.sum_re_inner_apply_le_kyFanSum u u hu_ortho hu_ortho
      _ = M.toEuclideanLin.kyFanSum r := by rw [Fintype.card_fin]
  have h2 : M.toEuclideanLin.kyFanSum r = TauCeti.prefixSum r hM_psd.isHermitian.eigenvalues₀ := by
    rw [LinearMap.kyFanSum_def, ← Fin.sum_univ_eq_sum_range, TauCeti.prefixSum_eq_sum_castLE hrM]
    exact Finset.sum_congr rfl fun j _ ↦
      singularValues_toEuclideanLin_of_posSemidef hM_psd (Fin.castLE hrM j)
  have hML : hM_psd.isHermitian.eigenvalues₀ = hL_psd.isHermitian.eigenvalues₀ :=
    (unitarilyEquiv_iff_eigenvalues₀_eq hM_psd.isHermitian hL_psd.isHermitian).mp
      (unitarilyEquiv_blockDiagonal_familyJoinMeetBlock m fun j hj ↦ (hA j hj).isHermitian)
  have h3 :
      TauCeti.prefixSum r hL_psd.isHermitian.eigenvalues₀ ≤
        TauCeti.prefixSum r hH_psd.isHermitian.eigenvalues₀ := by
    let e : (Σ _ : Fin (m + 1), n) ≃ n × Fin (m + 1) :=
      { toFun := fun ⟨k, i⟩ ↦ (i, k)
        invFun := fun (i, k) ↦ ⟨k, i⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun (_, _) ↦ rfl }
    let H' : Matrix (Σ _ : Fin (m + 1), n) (Σ _ : Fin (m + 1), n) 𝕜 := H.submatrix e e
    have hH'_herm : H'.IsHermitian := hH_psd.isHermitian.submatrix e
    have hdiag_eq : Matrix.diagSigmaBlock H' = L.submatrix e e := by
      ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
      simp only [Matrix.diagSigmaBlock_apply, H', Matrix.submatrix_apply, e, Equiv.coe_fn_mk]
      by_cases hk : k₁ = k₂
      · subst hk
        simp [L, blockDiagonal_apply, H,
          CFC.sqrt_mul_sqrt_self (A k₁.1) (hA k₁.1 (Nat.le_of_lt_succ k₁.2)).nonneg]
      · simp [L, blockDiagonal_apply, hk]
    have hmaj := (hH'_herm.eigenvalues₀_diagSigmaBlock_majorizedBy (fun _ ↦ n)).weaklySubmajorizedBy
    have hps := TauCeti.weaklySubmajorizedBy_def.mp hmaj r
    rw [TauCeti.decSort_eq_self_of_antitone hH'_herm.diagSigmaBlock.eigenvalues₀_antitone,
      TauCeti.decSort_eq_self_of_antitone hH'_herm.eigenvalues₀_antitone] at hps
    have hLe_herm : (L.submatrix e e).IsHermitian := hL_psd.isHermitian.submatrix e
    rw [eigenvalues₀_eq_of_eq hdiag_eq hH'_herm.diagSigmaBlock hLe_herm,
      prefixSum_eigenvalues₀_submatrix_equiv hL_psd.isHermitian e r,
      prefixSum_eigenvalues₀_submatrix_equiv hH_psd.isHermitian e r] at hps
    exact hps
  have h4 :
      TauCeti.prefixSum r hH_psd.isHermitian.eigenvalues₀ =
        TauCeti.prefixSum k (fun i : Fin (Fintype.card n) ↦
          S.toEuclideanLin.singularValues i) := by
    rw [TauCeti.prefixSum_eq_sum_castLE hrM, ← TauCeti.prefixSum_min k,
      TauCeti.prefixSum_eq_sum_castLE hrn]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hH_sv : hH_psd.isHermitian.eigenvalues₀ (Fin.castLE hrM j) =
        H.toEuclideanLin.singularValues (Fin.castLE hrM j) :=
      (singularValues_toEuclideanLin_of_posSemidef hH_psd (Fin.castLE hrM j)).symm
    have hH_T : H.toEuclideanLin.singularValues (Fin.castLE hrM j) =
        (T.toEuclideanLin.singularValues (Fin.castLE hrM j)) ^ 2 := by
      rw [show H = Tᴴ * T from gramSqrtMatrix_def A m,
        singularValues_toEuclideanLin_conjTranspose_mul_self T (Fin.castLE hrM j)]
    have hT_adj : T.toEuclideanLin.singularValues (Fin.castLE hrM j) =
        (Tᴴ).toEuclideanLin.singularValues (Fin.castLE hrn j) := by
      rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
      rfl
    have hS_T : (Tᴴ).toEuclideanLin.singularValues (Fin.castLE hrn j) ^ 2 =
        S.toEuclideanLin.singularValues (Fin.castLE hrn j) := by
      rw [← singularValues_toEuclideanLin_conjTranspose_mul_self Tᴴ (Fin.castLE hrn j),
        conjTranspose_conjTranspose, show T * Tᴴ = S from rowSqrtMatrix_mul_conjTranspose m hA]
    rw [hH_sv, hH_T, hT_adj, hS_T]
  exact h1.trans (h2 ▸ hML ▸ h3.trans h4.le)

/-- **Unitarily invariant norm inequality for finite families**:
for $A_0, \dots, A_m \in \mathbb{M}_n^+$ and every unitarily invariant seminorm $N$,
$$N(C_m) \le N\left(\sum_{k=0}^m A_k\right).$$ -/
theorem unitarilyInvariantSeminorm_familyJoinSeq_le_sum
    {A : ℕ → Matrix n n 𝕜} (m : ℕ) (hA : ∀ j ≤ m, (A j).PosSemidef)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)) :
    N (familyJoinSeq A m).toEuclideanLin ≤ N (∑ k : Fin (m + 1), A k.1).toEuclideanLin := by
  have hwm := isWeaklyMajorizedBy_singularValues_familyJoinSeq_sum m hA
  have hwm' : TauCeti.IsWeaklyMajorizedBy
      (fun i : Fin (min (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))
          (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) ↦
        (familyJoinSeq A m).toEuclideanLin.singularValues i)
      (fun i : Fin (min (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))
          (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) ↦
        (∑ k : Fin (m + 1), A k.1).toEuclideanLin.singularValues i) :=
    ⟨fun _ _ hij ↦ (familyJoinSeq A m).toEuclideanLin.singularValues_antitone hij,
     fun _ _ hij ↦ (∑ k : Fin (m + 1), A k.1).toEuclideanLin.singularValues_antitone hij,
     fun _ ↦ (familyJoinSeq A m).toEuclideanLin.singularValues_nonneg _,
     fun _ ↦ (∑ k : Fin (m + 1), A k.1).toEuclideanLin.singularValues_nonneg _,
     fun k ↦ by
       simpa only [TauCeti.prefixSum_eq_sum_range, min_self, finrank_euclideanSpace] using
         hwm.prefixSum_le k⟩
  rw [N.map_eq_gauge_singularValues, N.map_eq_gauge_singularValues]
  exact hwm'.apply_le N.isSymmetricGauge_gauge

/-- **Equation `(1.1)` (`\label{eq:known-comparison}`, singular-value weak majorization)**:
for $A, B \in \mathbb{M}_n^+$, $A \vee B \prec_w A + B$. -/
theorem isWeaklyMajorizedBy_singularValues_spectralJoin_add
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    TauCeti.IsWeaklyMajorizedBy
      (fun i : Fin (Fintype.card n) ↦ (spectralJoin A B).toEuclideanLin.singularValues i)
      (fun i : Fin (Fintype.card n) ↦ (A + B).toEuclideanLin.singularValues i) := by
  rcases exists_twoMatrix_fam hA hB with ⟨fam, hfam, hC, hS, -, -⟩
  simpa only [hC, hS] using isWeaklyMajorizedBy_singularValues_familyJoinSeq_sum 1 hfam

/-- **Equation `(1.1)` (`\label{eq:known-comparison}`, eigenvalue weak majorization)**:
for $A, B \in \mathbb{M}_n^+$, $\lambda(A \vee B) \prec_w \lambda(A + B)$. -/
theorem isWeaklyMajorizedBy_eigenvalues₀_spectralJoin_add
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    TauCeti.IsWeaklyMajorizedBy
      (posSemidef_spectralJoin hA hB).isHermitian.eigenvalues₀
      (hA.add hB).isHermitian.eigenvalues₀ := by
  simpa only [singularValues_toEuclideanLin_of_posSemidef (posSemidef_spectralJoin hA hB),
    singularValues_toEuclideanLin_of_posSemidef (hA.add hB)] using
    isWeaklyMajorizedBy_singularValues_spectralJoin_add hA hB

/-- **Equation `(1.1)` (`\label{eq:known-comparison}`, unitarily invariant norm inequality)**:
for $A, B \in \mathbb{M}_n^+$ and every unitarily invariant seminorm $N$,
$\|A \vee B\| \le \|A + B\|$. -/
theorem unitarilyInvariantSeminorm_spectralJoin_le_add
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)) :
    N (spectralJoin A B).toEuclideanLin ≤ N (A + B).toEuclideanLin := by
  rcases exists_twoMatrix_fam hA hB with ⟨fam, hfam, hC, hS, -, -⟩
  simpa only [hC, hS] using unitarilyInvariantSeminorm_familyJoinSeq_le_sum 1 hfam N

end WeakMajorization

end Papers.arxiv_2609_39659

end
