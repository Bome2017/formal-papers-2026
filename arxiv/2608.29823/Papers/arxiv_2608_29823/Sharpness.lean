/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen-Cung, Binh T. Nguyen,
   "Inertia-Sensitive Kreiss Bounds for $J$-Selfadjoint Matrices", arXiv:2608.29823 (v1),
   https://arxiv.org/abs/2608.29823. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29823.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Sharpness of the Inertia Factor

Formalizes Section 5 of `arXiv:2608.29823v1` (*Inertia-Sensitive Kreiss
Bounds for $J$-Selfadjoint Matrices*): the core nilpotent construction,
exclusion of sublinear inertia bounds, and the full minimal
polynomial degree extension.

## Main declarations

- `Papers.arxiv_2608_29823.jordanShift`, `Papers.arxiv_2608_29823.reversalSymmetry`,
  `Papers.arxiv_2608_29823.sharpnessCoreMatrix`, `Papers.arxiv_2608_29823.paddedMatrix`,
  `Papers.arxiv_2608_29823.paddedSymmetry`
- `Papers.arxiv_2608_29823.sharpness`
- `Papers.arxiv_2608_29823.no_sublinear_inertia`
- `Papers.arxiv_2608_29823.distinctContractionDiag`,
  `Papers.arxiv_2608_29823.fullDegreeMatrix`, `Papers.arxiv_2608_29823.fullDegreeSymmetry`
- `Papers.arxiv_2608_29823.sharpness_full_degree`,
  `Papers.arxiv_2608_29823.exists_seq_sublinear_inertia_full_degree`

## Source correspondence

- `main.tex` (`arXiv:2608.29823v1`):
  - : `sharpness`, `tendsto_sharpnessCoreMatrix_ratio`,
    `tendsto_paddedMatrix_ratio`.
  - : `no_sublinear_inertia`.
  - : `sharpness_full_degree`,
    `exists_seq_sublinear_inertia_full_degree`, `tendsto_fullDegreeMatrix_ratio`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Polynomial
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2608_29823

/-! ### Core Definitions: Nilpotent Jordan Shift, Reversal Symmetry, and Scaled Shift -/
/-- The $n \times n$ nilpotent Jordan shift matrix $S_n$ with $(S_n)_{i,j} = 1$ if $j = i + 1$
and $0$ otherwise. -/
@[expose] def jordanShift (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦ if j.val = i.val + 1 then 1 else 0
/-- Definitional expansion of `jordanShift`. -/
theorem jordanShift_def (n : ℕ) :
    jordanShift n = Matrix.of fun i j : Fin n ↦ if j.val = i.val + 1 then 1 else 0 := rfl
@[simp] theorem jordanShift_apply (n : ℕ) (i j : Fin n) :
    jordanShift n i j = if j.val = i.val + 1 then 1 else 0 := rfl

/-- The $(2q + 1) \times (2q + 1)$ reversal matrix $J_q$ with $(J_q)_{i,j} = 1$ if
$i + j + 1 = 2q + 1$ and $0$ otherwise. -/
@[expose] def reversalSymmetry (q : ℕ) : Matrix (Fin (2 * q + 1)) (Fin (2 * q + 1)) ℂ :=
  Matrix.of fun i j : Fin (2 * q + 1) ↦ if i.val + j.val + 1 = 2 * q + 1 then 1 else 0
/-- Definitional expansion of `reversalSymmetry`. -/
theorem reversalSymmetry_def (q : ℕ) : reversalSymmetry q =
    Matrix.of fun i j : Fin (2 * q + 1) ↦ if i.val + j.val + 1 = 2 * q + 1 then 1 else 0 := rfl
@[simp] theorem reversalSymmetry_apply (q : ℕ) (i j : Fin (2 * q + 1)) :
    reversalSymmetry q i j = if i.val + j.val + 1 = 2 * q + 1 then 1 else 0 := rfl

/-- The scaling factor $\alpha_n := n^3$. -/
@[expose] def sharpnessScale (n : ℕ) : ℝ := (n : ℝ) ^ 3
/-- Definitional expansion of `sharpnessScale`. -/
theorem sharpnessScale_def (n : ℕ) : sharpnessScale n = (n : ℝ) ^ 3 := rfl

/-- The core scaled nilpotent shift $A_q := \alpha_{2q+1} S_{2q+1}$ of dimension $2q + 1$. -/
@[expose] def sharpnessCoreMatrix (q : ℕ) : Matrix (Fin (2 * q + 1)) (Fin (2 * q + 1)) ℂ :=
  ((sharpnessScale (2 * q + 1) : ℂ)) • jordanShift (2 * q + 1)
/-- Definitional expansion of `sharpnessCoreMatrix`. -/
theorem sharpnessCoreMatrix_def (q : ℕ) :
    sharpnessCoreMatrix q = ((sharpnessScale (2 * q + 1) : ℂ)) • jordanShift (2 * q + 1) := rfl

/-! ### Fundamental Symmetry and Inertia of $J_q$ -/
/-- The $(2q + 1) \times (2q + 1)$ reversal matrix $J_q$ is a fundamental symmetry. -/
theorem isFundamentalSymmetry_reversalSymmetry (q : ℕ) :
    IsFundamentalSymmetry (reversalSymmetry q) := by
  refine ⟨by ext i j; have := i.isLt; have := j.isLt
             simp only [Matrix.conjTranspose_apply, reversalSymmetry_apply]
             split_ifs <;> first | omega | simp, ?_⟩
  ext i k; have hi := i.isLt; have hk := k.isLt
  simp only [Matrix.mul_apply, reversalSymmetry_apply, Matrix.one_apply]
  let j0 : Fin (2 * q + 1) := ⟨2 * q - i.val, by omega⟩
  rw [Finset.sum_eq_single_of_mem j0 (Finset.mem_univ j0)]
  · rw [ite_eq_left (by dsimp [j0]; omega), one_mul]; by_cases hik : i = k
    · subst hik; simp [show j0.val + i.val = 2 * q by dsimp [j0]; omega]
    · simp [hik, show j0.val + k.val ≠ 2 * q by dsimp [j0]; omega]
  · intro j _ hj
    simp [show i.val + j.val ≠ 2 * q from fun h ↦ hj (Fin.ext (by dsimp [j0]; omega))]
private noncomputable def basisVec (n : ℕ) (a : Fin n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (Pi.single a (1 : ℂ))
private lemma inner_basisVec {n : ℕ} (a b : Fin n) :
    ⟪basisVec n a, basisVec n b⟫_ℂ = if a = b then 1 else 0 := by
  simp only [basisVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    Pi.single_apply]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · by_cases hab : a = b <;> simp [hab]
  · intro k _ hk; simp [hk]
private lemma norm_basisVec {n : ℕ} (a : Fin n) : ‖basisVec n a‖ = 1 := by
  have h := inner_basisVec a a; rw [inner_self_eq_norm_sq_to_K] at h; simp only [ite_true] at h
  have hsq : ‖basisVec n a‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h)
  nlinarith [norm_nonneg (basisVec n a)]
private lemma reversal_mulVec_basisVec (q : ℕ) (a : Fin (2 * q + 1)) :
    Matrix.toEuclideanLin (reversalSymmetry q) (basisVec (2 * q + 1) a) =
      basisVec (2 * q + 1) ⟨2 * q - a.val, by omega⟩ := by
  have := a.isLt; ext k; have := k.isLt; change ((reversalSymmetry q) *ᵥ (Pi.single a (1 : ℂ))) k =
    (Pi.single (⟨2 * q - a.val, by omega⟩ : Fin (2 * q + 1)) (1 : ℂ) : Fin (2 * q + 1) → ℂ) k
  simp only [Matrix.mulVec, dotProduct, reversalSymmetry_apply, Pi.single_apply]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · simp [Fin.ext_iff, show k.val + a.val = 2 * q ↔ k.val = 2 * q - a.val by omega]
  · intro l _ hl; simp [hl]
private lemma reversal_eigenspace_finrank {q d : ℕ}
    (v : Fin d → EuclideanSpace ℂ (Fin (2 * q + 1))) (w : Fin d → ℝ) (hw : ∀ i, 0 < w i)
    (horth : ∀ i j, ⟪v i, v j⟫_ℂ = if i = j then (w i : ℂ) else 0) (ε : ℝ)
    (heig : ∀ j, Matrix.toEuclideanLin (reversalSymmetry q) (v j) = (ε : ℂ) • v j) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = d ∧ ∀ x ∈ Submodule.span ℂ (Set.range v),
      x ≠ 0 → (⟪x, Matrix.toEuclideanLin (reversalSymmetry q) x⟫_ℂ).re = ε * ‖x‖ ^ 2 := by
  refine ⟨?_, fun x hx _ ↦ ?_⟩
  · simpa using finrank_span_eq_card (Fintype.linearIndependent_iff.mpr
      fun (c : Fin d → ℂ) (hc : ∑ j, c j • v j = 0) i ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin (2 * q + 1)) ↦ ⟪v i, x⟫_ℂ) hc
      simp only [inner_sum, inner_smul_right, horth, inner_zero_right, eq_comm (a := i),
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ] at h0
      exact (mul_eq_zero.mp h0).resolve_right (Complex.ofReal_ne_zero.mpr (hw i).ne'))
  · have hJx : Matrix.toEuclideanLin (reversalSymmetry q) x = (ε : ℂ) • x :=
      Submodule.span_induction (by rintro _ ⟨j, rfl⟩; exact heig j) (by simp)
        (fun _ _ _ _ u w ↦ by rw [map_add, u, w, smul_add])
        (fun _ _ _ u ↦ by rw [map_smul, u, smul_comm]) hx
    rw [hJx, inner_smul_right, inner_self_eq_norm_sq_to_K, sq, ← mul_assoc]
    simp [Complex.mul_re]; ring
/-- The negative inertia index of $J_q$ is $q$. -/
theorem negInertia_reversalSymmetry (q : ℕ) : negInertia (reversalSymmetry q) = q := by
  have hJ := isFundamentalSymmetry_reversalSymmetry q
  have hrev (a : ℕ) (ha : a < 2 * q + 1) :
      (⟨2 * q - (2 * q - a), by omega⟩ : Fin (2 * q + 1)) = ⟨a, ha⟩ := Fin.ext (by dsimp; omega)
  have hneg := reversal_eigenspace_finrank (q := q)
    (fun j : Fin q ↦ basisVec _ ⟨j.val, by omega⟩ - basisVec _ ⟨2 * q - j.val, by omega⟩)
    (fun _ ↦ 2) (fun _ ↦ by norm_num) (fun i j ↦ by
      have hi_lt := i.isLt; have hj_lt := j.isLt
      simp only [inner_sub_left, inner_sub_right, inner_basisVec, Fin.ext_iff]
      by_cases hij : i = j
      · subst hij; simp only [ite_true]; split_ifs <;> first | omega | norm_num
      · simp only [Fin.val_ne_of_ne hij, ite_false]; split_ifs <;> first | omega | norm_num)
    (-1) (fun j ↦ by
      have hj_lt := j.isLt; simp only [map_sub, reversal_mulVec_basisVec, Complex.ofReal_neg,
        Complex.ofReal_one, neg_one_smul, hrev j.val (by omega)]; abel)
  have hpos := reversal_eigenspace_finrank (q := q)
    (fun j : Fin (q + 1) ↦ if h : j.val < q then basisVec _ ⟨j.val, by omega⟩ +
      basisVec _ ⟨2 * q - j.val, by omega⟩ else basisVec _ ⟨q, by omega⟩)
    (fun i ↦ if i.val < q then 2 else 1) (fun i ↦ by split_ifs <;> norm_num) (fun i j ↦ by
      have hi_lt := i.isLt; have hj_lt := j.isLt
      by_cases hi : i.val < q <;> by_cases hj : j.val < q <;>
        simp only [hi, hj, dite_eq_left, dite_eq_right, not_false_eq_true, inner_add_left,
          inner_add_right, inner_basisVec, Fin.ext_iff]
      · by_cases hij : i = j
        · subst hij; simp only [ite_true]; split_ifs <;> first | omega | norm_num
        · simp only [Fin.val_ne_of_ne hij, ite_false]; split_ifs <;> first | omega | norm_num
      · split_ifs <;> first | omega | norm_num
      · split_ifs <;> first | omega | norm_num
      · simp [show i = j by ext; omega])
    1 (fun j ↦ by
      have hj_lt := j.isLt; split_ifs with h
      · simp only [map_add, reversal_mulVec_basisVec, Complex.ofReal_one, one_smul,
          hrev j.val (by omega)]; exact add_comm _ _
      · simp only [reversal_mulVec_basisVec, Complex.ofReal_one, one_smul]
        congr 1; ext; dsimp; omega)
  have htot := posInertia_add_negInertia_of_isFundamentalSymmetry hJ
  have h1 := hneg.1 ▸ finrank_le_negInertia_of_isFundamentalSymmetry hJ _ fun x hx hx0 ↦ by
    rw [hneg.2 x hx hx0]; nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hx0)]
  have h2 := hpos.1 ▸ finrank_le_posInertia_of_isFundamentalSymmetry hJ _ fun x hx hx0 ↦ by
    rw [hpos.2 x hx hx0]; nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hx0)]
  simp only [Fintype.card_fin] at htot; omega
/-- The positive inertia index of $J_q$ is $q + 1$. -/
theorem posInertia_reversalSymmetry (q : ℕ) : posInertia (reversalSymmetry q) = q + 1 := by
  have htot := posInertia_add_negInertia_of_isFundamentalSymmetry
    (isFundamentalSymmetry_reversalSymmetry q)
  have hneg := negInertia_reversalSymmetry q; simp only [Fintype.card_fin] at htot; omega

/-! ### $J_q$-Selfadjointness and Powers of $S_n$ and $A_q$ -/
/-- The nilpotent Jordan shift $S_{2q+1}$ is $J_q$-selfadjoint. -/
theorem isJSelfadjoint_jordanShift (q : ℕ) :
    IsJSelfadjoint (reversalSymmetry q) (jordanShift (2 * q + 1)) := by
  rw [isJSelfadjoint_def]; ext i k; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    jordanShift_apply, reversalSymmetry_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases hi : 1 ≤ i.val
  · rw [Finset.sum_eq_single_of_mem ⟨i.val - 1, by omega⟩ (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem ⟨2 * q - i.val, by omega⟩ (Finset.mem_univ _)]
    · dsimp only; split_ifs <;> first | omega | simp
    · intro l _ hl; have : l.val ≠ 2 * q - i.val := fun h ↦ hl (Fin.ext (by dsimp; omega))
      split_ifs <;> first | omega | simp
    · intro l _ hl; have : l.val ≠ i.val - 1 := fun h ↦ hl (Fin.ext (by dsimp; omega))
      split_ifs <;> first | omega | simp
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero] <;> intro l _ <;> split_ifs <;> first | omega | simp
/-- The core matrix $A_q = \alpha_{2q+1} S_{2q+1}$ is $J_q$-selfadjoint. -/
theorem isJSelfadjoint_sharpnessCoreMatrix (q : ℕ) :
    IsJSelfadjoint (reversalSymmetry q) (sharpnessCoreMatrix q) := by
  have hJ := isJSelfadjoint_jordanShift q; rw [isJSelfadjoint_def] at hJ ⊢
  simp [sharpnessCoreMatrix_def, Matrix.conjTranspose_smul, hJ]
/-- Entrywise formula for $(S_n)^k$: $((S_n)^k)_{i,j} = 1$ iff $j = i + k$. -/
theorem jordanShift_pow_apply (n k : ℕ) (i j : Fin n) :
    ((jordanShift n) ^ k) i j = if j.val = i.val + k then 1 else 0 := by
  induction k generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply, add_zero]; split_ifs <;> simp_all [Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]; by_cases hlt : i.val + k < n
    · rw [Finset.sum_eq_single_of_mem (⟨i.val + k, hlt⟩ : Fin n) (Finset.mem_univ _)]
      · rw [ih, jordanShift_apply]; dsimp only; split_ifs <;> first | omega | simp
      · intro l _ hl; rw [ih]; simp [show l.val ≠ i.val + k from fun h ↦ hl (Fin.ext h)]
    · simp [ih, show ∀ l : Fin n, l.val ≠ i.val + k by intro l; omega,
        show j.val ≠ i.val + (k + 1) by omega]
/-- Nilpotency of the Jordan shift: $(S_n)^n = 0$. -/
theorem jordanShift_pow_self (n : ℕ) : (jordanShift n) ^ n = 0 := by
  ext i j; rw [jordanShift_pow_apply]; simp [show j.val ≠ i.val + n by omega]
/-- For $n \ge 1$, the $(n - 1)$-st power $(S_n)^{n-1}$ is nonzero. -/
theorem jordanShift_pow_pred_ne_zero {n : ℕ} (hn : 1 ≤ n) : (jordanShift n) ^ (n - 1) ≠ 0 := by
  intro h; have h0 := congr_fun (congr_fun h ⟨0, by omega⟩) ⟨n - 1, by omega⟩
  rw [jordanShift_pow_apply] at h0; simp at h0
/-- Power formula $A_q^k = \alpha_{2q+1}^k S_{2q+1}^k$. -/
theorem sharpnessCoreMatrix_pow (q k : ℕ) : (sharpnessCoreMatrix q) ^ k =
    ((sharpnessScale (2 * q + 1) ^ k : ℝ) : ℂ) • (jordanShift (2 * q + 1)) ^ k := by
  rw [sharpnessCoreMatrix_def, smul_pow, Complex.ofReal_pow]
private lemma norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ :=
  Matrix.l2_opNorm_def A ▸
    ContinuousLinearMap.le_opNorm (LinearMap.toContinuousLinearMap A.toEuclideanLin) x
private lemma jordanShift_pow_toEuclideanLin_apply (n k : ℕ) (x : EuclideanSpace ℂ (Fin n))
    (i : Fin n) : (((jordanShift n) ^ k).toEuclideanLin x).ofLp i =
      if h : i.val + k < n then x.ofLp ⟨i.val + k, h⟩ else 0 := by
  change (((jordanShift n) ^ k) *ᵥ x.ofLp) i = _
  simp only [Matrix.mulVec, dotProduct, jordanShift_pow_apply]; by_cases h : i.val + k < n
  · rw [Finset.sum_eq_single_of_mem (⟨i.val + k, h⟩ : Fin n) (Finset.mem_univ _)]
    · simp [h]
    · intro j _ hj; simp [show j.val ≠ i.val + k from fun he ↦ hj (Fin.ext he)]
  · simp [h, show ∀ j : Fin n, j.val ≠ i.val + k by intro j; omega]
/-- For $k < n$, the spectral norm of $S_n^k$ equals $1$. -/
theorem l2_opNorm_jordanShift_pow {n k : ℕ} (hk : k < n) : ‖(jordanShift n) ^ k‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖((jordanShift n) ^ k).toEuclideanLin x‖ ≤ 1 * ‖x‖
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hterm (i : Fin n) : ‖(((jordanShift n) ^ k).toEuclideanLin x).ofLp i‖ ^ 2 =
        if i.val + k < n then ‖x.ofLp ⟨(i.val + k) % n, Nat.mod_lt _ (by omega)⟩‖ ^ 2 else 0 := by
      rw [jordanShift_pow_toEuclideanLin_apply]; split_ifs with h
      · rw [show (⟨i.val + k, h⟩ : Fin n) = ⟨(i.val + k) % n, Nat.mod_lt _ (by omega)⟩ from
          Fin.ext (Nat.mod_eq_of_lt h).symm]
      · simp
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_filter]
    exact Finset.sum_le_sum_of_injOn (fun i : Fin n ↦ ⟨(i.val + k) % n, Nat.mod_lt _ (by omega)⟩)
      (fun i₁ h₁ i₂ h₂ heq ↦ Fin.ext <| by
        have hv : (i₁.val + k) % n = (i₂.val + k) % n := congrArg Fin.val heq
        rw [Nat.mod_eq_of_lt (Finset.mem_filter.mp h₁).2,
          Nat.mod_eq_of_lt (Finset.mem_filter.mp h₂).2] at hv; omega)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ sq_nonneg _)
  · have hk0 : 0 < n := Nat.zero_lt_of_lt hk
    have hSe : ((jordanShift n) ^ k).toEuclideanLin (basisVec n ⟨k, hk⟩) =
        basisVec n ⟨0, hk0⟩ := by
      ext i; rw [jordanShift_pow_toEuclideanLin_apply]; by_cases hi0 : i.val = 0
      · simp [show i = ⟨0, hk0⟩ from Fin.ext hi0, hk, basisVec]
      · split_ifs with h <;> simp [basisVec, Fin.ext_iff, hi0]
    have hle := norm_basisVec ⟨0, hk0⟩ ▸ hSe ▸
      norm_toEuclideanLin_le ((jordanShift n) ^ k) (basisVec n ⟨k, hk⟩)
    rwa [norm_basisVec, mul_one] at hle
/-- For $k < 2q + 1$, $\lVert A_q^k \rVert_2 = \alpha_{2q+1}^k$. -/
theorem l2_opNorm_sharpnessCoreMatrix_pow {q k : ℕ} (hk : k < 2 * q + 1) :
    ‖(sharpnessCoreMatrix q) ^ k‖ = sharpnessScale (2 * q + 1) ^ k := by
  rw [sharpnessCoreMatrix_pow, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by unfold sharpnessScale; positivity), l2_opNorm_jordanShift_pow hk, mul_one]
/-- For $q \ge 1$, $\mathcal{M}(A_q) = \alpha_{2q+1}^{2q}$. -/
theorem maxPowerGrowth_sharpnessCoreMatrix {q : ℕ} (hq : 1 ≤ q) :
    maxPowerGrowth (sharpnessCoreMatrix q) =
      ENNReal.ofReal (sharpnessScale (2 * q + 1) ^ (2 * q)) := by
  rw [maxPowerGrowth_def]; refine le_antisymm (iSup_le fun k ↦ ?_) ?_
  · by_cases hk : k < 2 * q + 1
    · rw [l2_opNorm_sharpnessCoreMatrix_pow hk, sharpnessScale_def]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ ?_ (by omega : k ≤ 2 * q))
      have : (3 : ℝ) ≤ (2 * q + 1 : ℕ) := by exact_mod_cast (by omega)
      nlinarith [sq_nonneg ((2 * q + 1 : ℕ) : ℝ)]
    · rw [← Nat.add_sub_of_le (by omega : 2 * q + 1 ≤ k), pow_add, sharpnessCoreMatrix_pow,
        jordanShift_pow_self]; simp
  · exact (ENNReal.ofReal_le_ofReal (by rw [l2_opNorm_sharpnessCoreMatrix_pow (by omega)])).trans
      (le_iSup (fun k : ℕ ↦ ENNReal.ofReal ‖(sharpnessCoreMatrix q) ^ k‖) (2 * q))

/-! ### Resolvent Expansion, Spectrum, and Minimal Polynomial -/
private lemma nilpotent_resolvent_right_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {m : ℕ} (hm : A ^ m = 0) {z : ℂ} (hz : z ≠ 0) :
    (z • (1 : Matrix ι ι ℂ) - A) * (∑ k ∈ Finset.range m, (z ^ (k + 1))⁻¹ • A ^ k) = 1 := by
  simp only [sub_mul, Finset.mul_sum, smul_mul_assoc, one_mul, mul_smul_comm]
  rw [Finset.sum_congr rfl fun k _ ↦ show (z ^ (k + 1))⁻¹ • (z • A ^ k - A * A ^ k) =
      (z ^ k)⁻¹ • A ^ k - (z ^ (k + 1))⁻¹ • A ^ (k + 1) by
    rw [smul_sub, smul_smul, pow_succ', mul_inv, mul_right_comm, inv_mul_cancel₀ hz, one_mul,
      ← pow_succ'], Finset.sum_range_sub' (fun k ↦ (z ^ k)⁻¹ • A ^ k) m]; simp [hm]
private lemma spectrum_eq_singleton_zero_of_pow_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℂ} {m : ℕ} (hm : A ^ m = 0) : spectrum ℂ A = {0} := by
  ext z; simp only [Set.mem_singleton_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  refine ⟨fun hnu ↦ by_contra fun hz ↦ hnu ⟨⟨z • 1 - A, _, nilpotent_resolvent_right_inv hm hz,
    mul_eq_one_comm.mp (nilpotent_resolvent_right_inv hm hz)⟩, rfl⟩, ?_⟩
  rintro rfl hu; simp only [zero_smul, zero_sub, IsUnit.neg_iff] at hu
  exact not_isUnit_zero (hm ▸ hu.pow m)
/-- The spectrum of $A_q$ is $\{0\}$. -/
theorem spectrum_sharpnessCoreMatrix (q : ℕ) : spectrum ℂ (sharpnessCoreMatrix q) = {0} :=
  spectrum_eq_singleton_zero_of_pow_eq_zero (m := 2 * q + 1)
    (by rw [sharpnessCoreMatrix_pow, jordanShift_pow_self, smul_zero])
/-- Explicit finite resolvent expansion
$(zI - A_q)^{-1} = \sum_{k=0}^{n-1} \alpha_n^k z^{-k-1} S_n^k$ for $z \ne 0$. -/
theorem sharpnessCoreMatrix_resolvent_eq (q : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (z • (1 : Matrix (Fin (2 * q + 1)) (Fin (2 * q + 1)) ℂ) - sharpnessCoreMatrix q)⁻¹ =
      ∑ k ∈ Finset.range (2 * q + 1),
        (((sharpnessScale (2 * q + 1) ^ k : ℝ) : ℂ) * (z ^ (k + 1))⁻¹) •
          (jordanShift (2 * q + 1)) ^ k := by
  refine Matrix.inv_eq_right_inv ?_
  rw [show (∑ k ∈ Finset.range (2 * q + 1), (((sharpnessScale (2 * q + 1) ^ k : ℝ) : ℂ) *
      (z ^ (k + 1))⁻¹) • (jordanShift (2 * q + 1)) ^ k) =
      ∑ k ∈ Finset.range (2 * q + 1), (z ^ (k + 1))⁻¹ • (sharpnessCoreMatrix q) ^ k from
    Finset.sum_congr rfl fun k _ ↦ by
      rw [sharpnessCoreMatrix_pow, smul_smul, mul_comm ((z ^ (k + 1))⁻¹)]]
  exact nilpotent_resolvent_right_inv
    (by rw [sharpnessCoreMatrix_pow, jordanShift_pow_self, smul_zero]) hz
private lemma dvd_X_pow_eq_X_pow {p : Polynomial ℂ} {n : ℕ} (hmonic : p.Monic)
    (hdvd : p ∣ Polynomial.X ^ n) : p = Polynomial.X ^ p.natDegree := by
  induction n generalizing p with
  | zero =>
    have hd := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one (by simpa using hdvd))
    rw [hd, pow_zero]; exact Polynomial.eq_one_of_monic_natDegree_zero hmonic hd
  | succ n ih =>
    by_cases hX : (Polynomial.X : Polynomial ℂ) ∣ p
    · rcases hX with ⟨q, rfl⟩; have hq := Polynomial.monic_X.of_mul_monic_left hmonic
      rw [pow_succ'] at hdvd; rw [Polynomial.natDegree_X_mul hq.ne_zero, pow_succ']; congr 1
      exact ih hq ((mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp hdvd)
    · exact ih hmonic ((isCoprime_comm.mp (Polynomial.irreducible_X.coprime_iff_not_dvd.mpr
        hX)).dvd_of_dvd_mul_right (by rwa [pow_succ] at hdvd))
/-- The minimal polynomial of $A_q$ is $x^{2q+1}$. -/
theorem minpoly_sharpnessCoreMatrix (q : ℕ) :
    minpoly ℂ (sharpnessCoreMatrix q) = Polynomial.X ^ (2 * q + 1) := by
  set n := 2 * q + 1; have hdvd : minpoly ℂ (sharpnessCoreMatrix q) ∣ Polynomial.X ^ n :=
    minpoly.dvd ℂ _ (by simp [n, sharpnessCoreMatrix_pow, jordanShift_pow_self])
  have hform := dvd_X_pow_eq_X_pow (minpoly.monic (Algebra.IsIntegral.isIntegral _)) hdvd
  refine hform.trans (congrArg (Polynomial.X ^ ·) (le_antisymm
    (by simpa using Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero n Polynomial.X_ne_zero))
    (by_contra fun hlt ↦ ?_)))
  have ha := hform ▸ minpoly.aeval ℂ (sharpnessCoreMatrix q); rw [map_pow, Polynomial.aeval_X] at ha
  have hp0 : (sharpnessCoreMatrix q) ^ (n - 1) = 0 := by
    rw [← Nat.add_sub_of_le (by omega : (minpoly ℂ (sharpnessCoreMatrix q)).natDegree ≤ n - 1),
      pow_add, ha, zero_mul]
  rw [sharpnessCoreMatrix_pow, smul_eq_zero] at hp0
  exact hp0.elim (fun hsc ↦ pow_ne_zero _ (by unfold sharpnessScale; positivity :
      (0 : ℝ) < sharpnessScale n).ne' (Complex.ofReal_eq_zero.mp hsc))
    (jordanShift_pow_pred_ne_zero (by omega : 1 ≤ n))
/-- The minimal polynomial degree of $A_q$ is $2q + 1$. -/
theorem minpolyDeg_sharpnessCoreMatrix (q : ℕ) :
    minpolyDeg (sharpnessCoreMatrix q) = 2 * q + 1 := by
  rw [minpolyDeg_def, minpoly_sharpnessCoreMatrix, Polynomial.natDegree_X_pow]
/-- The effective dimension $\nu_{J_q}(A_q)$ equals $2q + 1$. -/
theorem effectiveDim_sharpnessCoreMatrix (q : ℕ) :
    effectiveDim (reversalSymmetry q) (sharpnessCoreMatrix q) = 2 * q + 1 := by
  rw [effectiveDim_def, minpolyDeg_sharpnessCoreMatrix, negInertia_reversalSymmetry]
  simp only [Fintype.card_fin]; omega

/-! ### Four-Range Upper Bound, Reverse Lower Bound, and Asymptotic Ratio -/
private lemma geom_sum_le_inv_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ l ∈ Finset.range n, x ^ l ≤ (1 - x)⁻¹ := by
  have h1 : (∑ l ∈ Finset.range n, x ^ l) * (1 - x) = 1 - x ^ n := by
    induction n with | zero => simp | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith [pow_nonneg hx0 n]
private noncomputable def fnAux (n : ℕ) (r : ℝ) : ℝ := (r - 1) / r ^ n
private noncomputable def cnAux (n : ℕ) : ℝ := ((n - 1 : ℝ) ^ (n - 1)) / (n : ℝ) ^ n
private noncomputable def fnSumAux (n : ℕ) (r : ℝ) : ℝ :=
  fnAux n r * ∑ l ∈ Finset.range n, (r / sharpnessScale n) ^ l
private noncomputable def deltaSeq (n : ℕ) : ℝ :=
  max (2 / (sharpnessScale n - 2)) (max (Real.exp 1 * (n : ℝ) ^ 2 / (2 : ℝ) ^ (n - 1))
    (Real.exp 1 * (n : ℝ) ^ 2 / sharpnessScale n ^ (n - 1)))
private noncomputable def rnAux (n : ℕ) : ℝ := (n : ℝ) / ((n : ℝ) - 1)
private noncomputable def etaSeq (n : ℕ) : ℝ := rnAux n / (sharpnessScale n - rnAux n)
private lemma pow_eq_pow_pred_mul {α : Type*} [Monoid α] (a : α) {n : ℕ} (hn : 1 ≤ n) :
    a ^ n = a ^ (n - 1) * a := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
private lemma scale_ge_27 {n : ℕ} (hn : 3 ≤ n) : (27 : ℝ) ≤ sharpnessScale n := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [sharpnessScale_def]; nlinarith [sq_nonneg ((n : ℝ) - 3)]
private lemma cnAux_pos {n : ℕ} (hn : 2 ≤ n) : 0 < cnAux n := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold cnAux; exact div_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)
private lemma rnAux_le_three_halves {n : ℕ} (hn : 3 ≤ n) : rnAux n ≤ 3 / 2 := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold rnAux; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
private lemma etaSeq_le_half {n : ℕ} (hn : 3 ≤ n) : etaSeq n ≤ 1 / 2 := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have := scale_ge_27 hn; have := rnAux_le_three_halves hn
  unfold etaSeq; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
private lemma poly_nonneg_identity (n : ℕ) (hn : 2 ≤ n) (x : ℝ) :
    (1 - x) ^ 2 * ∑ j ∈ Finset.range (n - 1), ((j + 1 : ℝ) * x ^ j) =
      1 - (n : ℝ) * x ^ (n - 1) + ((n - 1 : ℝ)) * x ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp; ring
  | succ k hk ih =>
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast (by omega : k - 1 + 1 = k)
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, Finset.sum_range_succ, mul_add, ih]
    simp only [hcast, Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.cast_add, Nat.cast_one, pow_succ',
      show x ^ k = x * x ^ (k - 1) by rw [← pow_succ', show k - 1 + 1 = k by omega]]; ring
private lemma fnAux_le_cnAux {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) : fnAux n r ≤ cnAux n := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hnn := pow_eq_pow_pred_mul (n : ℝ) (by omega : 1 ≤ n)
  have hrn := pow_eq_pow_pred_mul r (by omega : 1 ≤ n)
  have hn1n := pow_eq_pow_pred_mul ((n : ℝ) - 1) (by omega : 1 ≤ n)
  unfold fnAux cnAux; rw [hnn, div_le_div_iff₀ (by positivity) (by positivity)]
  let x : ℝ := n / (((n : ℝ) - 1) * r)
  have hnonneg : 0 ≤ (1 - (n : ℝ) * x ^ (n - 1) + ((n : ℝ) - 1) * x ^ n) *
      (((n : ℝ) - 1) ^ (n - 1) * r ^ n) :=
    mul_nonneg ((poly_nonneg_identity n hn x).symm.trans_ge (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ by unfold x; positivity))) (by positivity)
  rw [show (1 - (n : ℝ) * x ^ (n - 1) + ((n : ℝ) - 1) * x ^ n) *
      (((n : ℝ) - 1) ^ (n - 1) * r ^ n) =
      ((n : ℝ) - 1) ^ (n - 1) * r ^ n - (r - 1) * ((n : ℝ) ^ (n - 1) * n) by
    dsimp only [x]; rw [div_pow, div_pow, mul_pow, mul_pow, hrn, hnn, hn1n]
    field_simp [hn1_pos.ne', hr.ne']; ring] at hnonneg
  linarith
private lemma cnAux_ge_inv_exp_mul {n : ℕ} (hn : 2 ≤ n) : 1 / (Real.exp 1 * n) ≤ cnAux n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hbase : 1 + (((n - 1 : ℕ) : ℝ))⁻¹ = n / ((n : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hn1_pos.ne']; ring
  have hpow : (Real.exp 1)⁻¹ ≤ ((n : ℝ) - 1) ^ (n - 1) / (n : ℝ) ^ (n - 1) := by
    rw [← div_pow, ← inv_div, inv_pow]
    exact inv_anti₀ (by positivity) (hbase ▸ Real.one_add_inv_pow_le_exp)
  have hdiv := div_le_div_of_nonneg_right hpow hn_pos.le
  rw [div_div, ← pow_eq_pow_pred_mul (n : ℝ) (by omega)] at hdiv
  exact (by field_simp [Real.exp_ne_zero, hn_pos.ne'] :
    1 / (Real.exp 1 * n) = (Real.exp 1)⁻¹ / n).trans_le hdiv
private lemma bound_via_cnAux {n : ℕ} (hn : 3 ≤ n) {F B D : ℝ} (hB : 0 ≤ B)
    (hFB : F ≤ B) (hD : Real.exp 1 * n * B ≤ D) (hD_le : D ≤ deltaSeq n) :
    F ≤ (1 + deltaSeq n) * cnAux n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : B ≤ D * cnAux n := (by field_simp [Real.exp_ne_zero, hn_pos.ne'] :
      B = (Real.exp 1 * n * B) * (1 / (Real.exp 1 * n))).trans_le
    (mul_le_mul hD (cnAux_ge_inv_exp_mul (by omega)) (by positivity) (le_trans (by positivity) hD))
  exact (hFB.trans h1).trans (mul_le_mul_of_nonneg_right (by linarith) (cnAux_pos (by omega)).le)
private lemma fnSumAux_le_one_add_delta {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 1 < r) :
    fnSumAux n r ≤ (1 + deltaSeq n) * cnAux n := by
  have hn2 : 2 ≤ n := by omega
  have hα := scale_ge_27 hn; have hα_pos : 0 < sharpnessScale n := by positivity
  unfold fnSumAux; by_cases hr2 : r ≤ 2
  · have hsum := (Finset.sum_le_sum fun l _ ↦ pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hr2 hα_pos.le) l).trans
      (geom_sum_le_inv_one_sub (by positivity) (by rw [div_lt_one hα_pos]; linarith) n)
    have h1 := mul_le_mul (fnAux_le_cnAux hn2 (one_pos.trans hr)) hsum
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (cnAux_pos hn2).le
    have hδ : 2 / (sharpnessScale n - 2) ≤ deltaSeq n := le_max_left _ _
    have heq : (1 - 2 / sharpnessScale n)⁻¹ = 1 + 2 / (sharpnessScale n - 2) := by
      field_simp [hα_pos.ne', show sharpnessScale n - 2 ≠ 0 by linarith]; ring
    exact h1.trans ((mul_le_mul_of_nonneg_left (by linarith) (cnAux_pos hn2).le).trans_eq
      (mul_comm _ _))
  · push Not at hr2; have hf_le : fnAux n r ≤ (r ^ (n - 1))⁻¹ := by
      unfold fnAux; rw [pow_eq_pow_pred_mul r (by omega), div_le_iff₀ (by positivity),
        ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]; linarith
    have hsum_le (M : ℝ) (hM : ∀ l < n, (r / sharpnessScale n) ^ l ≤ M) :
        ∑ l ∈ Finset.range n, (r / sharpnessScale n) ^ l ≤ n * M :=
      (Finset.sum_le_sum fun l hl ↦ hM l (Finset.mem_range.mp hl)).trans_eq (by simp)
    by_cases hr_full : r ≤ sharpnessScale n
    · have hB1 : (r ^ (n - 1))⁻¹ * (n * 1 : ℝ) ≤ n / (2 : ℝ) ^ (n - 1) :=
        (mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hr2.le _))
          le_rfl (by positivity) (by positivity)).trans_eq
          (by rw [mul_one, div_eq_mul_inv, mul_comm])
      exact bound_via_cnAux hn (by positivity) ((mul_le_mul hf_le (hsum_le 1 fun _ _ ↦
          pow_le_one₀ (by positivity) (div_le_one_of_le₀ hr_full hα_pos.le))
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans hB1)
        (le_of_eq (by field_simp [pow_ne_zero (n - 1) (by norm_num : (2 : ℝ) ≠ 0)]))
        (le_max_of_le_right (le_max_left _ _))
    · push Not at hr_full; have hB2 : (r ^ (n - 1))⁻¹ * (n * (r / sharpnessScale n) ^ (n - 1)) =
          n / sharpnessScale n ^ (n - 1) := by
        rw [div_pow]; field_simp [show r ≠ 0 by linarith, hα_pos.ne']
      exact bound_via_cnAux hn (by positivity) ((mul_le_mul hf_le
        (hsum_le ((r / sharpnessScale n) ^ (n - 1)) fun l hl ↦
          pow_le_pow_right₀ ((one_le_div hα_pos).mpr hr_full.le) (by omega))
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans_eq hB2)
        (le_of_eq (by field_simp [pow_ne_zero (n - 1) hα_pos.ne']))
        (le_max_of_le_right (le_max_right _ _))
private lemma norm_resolvent_part_le (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ n) {z : ℂ} (hz : 0 < ‖z‖) :
    ‖∑ k ∈ Finset.range m,
      (((sharpnessScale n ^ k : ℝ) : ℂ) * (z ^ (k + 1))⁻¹) • (jordanShift n) ^ k‖ ≤
    sharpnessScale n ^ (n - 1) * (‖z‖ ^ n)⁻¹ *
      ∑ l ∈ Finset.range m, (‖z‖ / sharpnessScale n) ^ (n - m + l) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun k ↦
      sharpnessScale n ^ k / ‖z‖ ^ (k + 1)) fun k hk ↦ ?_).trans_eq ?_)
  · have hk' : k < n := by have hmem := Finset.mem_range.mp hk; omega
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by unfold sharpnessScale; positivity), norm_inv, norm_pow,
      l2_opNorm_jordanShift_pow hk', mul_one, div_eq_mul_inv]
  · rw [← Finset.sum_range_reflect (fun k ↦ sharpnessScale n ^ k / ‖z‖ ^ (k + 1)) m,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_; have := Finset.mem_range.mp hl
    have hα_pos : 0 < sharpnessScale n := by unfold sharpnessScale; positivity
    rw [show sharpnessScale n ^ (n - 1) = sharpnessScale n ^ (m - 1 - l) *
        sharpnessScale n ^ (n - m + l) by rw [← pow_add]; congr 1; omega,
      show ‖z‖ ^ n = ‖z‖ ^ (m - 1 - l + 1) * ‖z‖ ^ (n - m + l) by rw [← pow_add]; congr 1; omega,
      div_pow]; field_simp [hα_pos.ne', hz.ne']
private lemma discreteKreiss_sharpnessCoreMatrix_le {q : ℕ} (hq : 1 ≤ q) :
    discreteKreiss (sharpnessCoreMatrix q) ≤ ENNReal.ofReal ((1 + deltaSeq (2 * q + 1)) *
      sharpnessScale (2 * q + 1) ^ (2 * q) * cnAux (2 * q + 1)) := by
  rw [discreteKreiss_def]; refine iSup_le fun ⟨z, hz⟩ ↦ ENNReal.ofReal_le_ofReal ?_
  set n := 2 * q + 1; set r := ‖z‖; have hz1 : 1 < r := hz
  have h1 : (r - 1) * ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - sharpnessCoreMatrix q)⁻¹‖ ≤
      sharpnessScale n ^ (2 * q) * fnSumAux n r := by
    rw [sharpnessCoreMatrix_resolvent_eq q (norm_ne_zero_iff.mp (by linarith))]
    refine (mul_le_mul_of_nonneg_left (norm_resolvent_part_le n n (by omega) le_rfl (by linarith))
      (by linarith)).trans_eq ?_
    simp only [Nat.sub_self, zero_add, show n - 1 = 2 * q by omega]; unfold fnSumAux fnAux; ring
  exact (h1.trans (mul_le_mul_of_nonneg_left (fnSumAux_le_one_add_delta (by omega) hz)
    (by unfold sharpnessScale; positivity))).trans_eq (by ring)
private lemma discreteKreiss_sharpnessCoreMatrix_ge {q : ℕ} (hq : 1 ≤ q) :
    ENNReal.ofReal ((1 - etaSeq (2 * q + 1)) *
      sharpnessScale (2 * q + 1) ^ (2 * q) * cnAux (2 * q + 1)) ≤
      discreteKreiss (sharpnessCoreMatrix q) := by
  set n := 2 * q + 1; have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
  have hrn_gt1 : 1 < rnAux n := by unfold rnAux; rw [one_lt_div (by linarith)]; linarith
  have hrn_le := rnAux_le_three_halves (by omega : 3 ≤ n)
  have hα := scale_ge_27 (show 3 ≤ n by omega); have hα_pos : 0 < sharpnessScale n := by positivity
  let z : ℂ := (rnAux n : ℂ)
  have hz : ‖z‖ = rnAux n := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  let err : Matrix (Fin n) (Fin n) ℂ := ∑ k ∈ Finset.range (2 * q),
    (((sharpnessScale n ^ k : ℝ) : ℂ) * (z ^ (k + 1))⁻¹) • (jordanShift n) ^ k
  have herr : ‖err‖ ≤ etaSeq n * (sharpnessScale n ^ (2 * q) * (rnAux n ^ n)⁻¹) := by
    refine (norm_resolvent_part_le n (2 * q) (by omega) (by omega) (by linarith)).trans ?_
    simp only [hz, show n - 1 = 2 * q by omega, show n - 2 * q = 1 by omega,
      add_comm 1, pow_succ', ← Finset.mul_sum, mul_comm (etaSeq n)]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub
      (by positivity) (by rw [div_lt_one hα_pos]; linarith) (2 * q)) (by positivity)).trans_eq
      (by unfold etaSeq; field_simp [hα_pos.ne', show sharpnessScale n - rnAux n ≠ 0 by linarith]))
      (by positivity)
  have hrev : (1 - etaSeq n) * (sharpnessScale n ^ (2 * q) * (rnAux n ^ n)⁻¹) ≤
      ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - sharpnessCoreMatrix q)⁻¹‖ := by
    have hinv : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - sharpnessCoreMatrix q)⁻¹ =
        err + (((sharpnessScale n ^ (2 * q) : ℝ) : ℂ) * (z ^ n)⁻¹) • (jordanShift n) ^ (2 * q) :=
      (sharpnessCoreMatrix_resolvent_eq q (norm_ne_zero_iff.mp (by linarith))).trans
        (Finset.sum_range_succ _ (2 * q))
    have htri := norm_sub_le ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - sharpnessCoreMatrix q)⁻¹) err
    rw [hinv, add_sub_cancel_left, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by unfold sharpnessScale; positivity), norm_inv, norm_pow, hz,
      l2_opNorm_jordanShift_pow (by omega : 2 * q < n), mul_one, ← hinv] at htri
    linarith
  rw [show (1 - etaSeq n) * sharpnessScale n ^ (2 * q) * cnAux n =
      (rnAux n - 1) * ((1 - etaSeq n) * (sharpnessScale n ^ (2 * q) * (rnAux n ^ n)⁻¹)) by
    unfold rnAux cnAux; rw [div_pow, inv_div,
      show ((n : ℝ) - 1) ^ n = ((n : ℝ) - 1) ^ (n - 1) * ((n : ℝ) - 1) from
        pow_eq_pow_pred_mul _ (by omega)]
    field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]; ring,
    discreteKreiss_def]
  refine (ENNReal.ofReal_le_ofReal ?_).trans (le_iSup (fun w : {w : ℂ // 1 < ‖w‖} ↦
    ENNReal.ofReal ((‖w.1‖ - 1) * ‖(w.1 • 1 - sharpnessCoreMatrix q)⁻¹‖)) ⟨z, by rwa [hz]⟩)
  dsimp only; rw [hz]; exact mul_le_mul_of_nonneg_left hrev (by linarith)
/-- For $q \ge 1$, the discrete Kreiss constant $\mathcal{K}(A_q)$ is finite. -/
theorem discreteKreiss_sharpnessCoreMatrix_ne_top {q : ℕ} (hq : 1 ≤ q) :
    discreteKreiss (sharpnessCoreMatrix q) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (discreteKreiss_sharpnessCoreMatrix_le hq)
/-- For $q \ge 1$, $\mathcal{K}(A_q) \ge 1$. -/
theorem one_le_discreteKreiss_sharpnessCoreMatrix {q : ℕ} (hq : 1 ≤ q) :
    1 ≤ discreteKreiss (sharpnessCoreMatrix q) := by
  rw [← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_le_ofReal ?_).trans (discreteKreiss_sharpnessCoreMatrix_ge hq)
  set n := 2 * q + 1; have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
  have hα := scale_ge_27 (show 3 ≤ n by omega); have heta := etaSeq_le_half (show 3 ≤ n by omega)
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (27 : ℝ) * n ≤ sharpnessScale n ^ (2 * q) :=
    (by rw [sharpnessScale_def]; nlinarith [sq_nonneg ((n : ℝ) - 3), sq_nonneg ((n : ℝ) ^ 2)] :
      (27 : ℝ) * n ≤ sharpnessScale n ^ 2).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have hcn : 1 / (3 * n : ℝ) ≤ cnAux n :=
    (one_div_le_one_div_of_le (by positivity) (by nlinarith)).trans
      (cnAux_ge_inv_exp_mul (by omega))
  have h9 : (27 * n : ℝ) * (1 / (3 * n : ℝ)) = 9 := by
    field_simp [show (n : ℝ) ≠ 0 by linarith]; norm_num
  nlinarith [mul_le_mul hpow hcn (by positivity) (by positivity)]
private lemma nat_cube_le_two_pow_pred {n : ℕ} (hn : 12 ≤ n) : n ^ 3 ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show k + 1 - 1 = (k - 1) + 1 by omega]
    have : 3 * k ^ 2 + 3 * k + 1 ≤ k ^ 3 := by nlinarith
    have h2 : 2 ^ ((k - 1) + 1) = 2 ^ (k - 1) + 2 ^ (k - 1) := by ring
    linarith [show (k + 1) ^ 3 = k ^ 3 + (3 * k ^ 2 + 3 * k + 1) by ring]
private lemma tendsto_exp_nsq_div {f : ℕ → ℝ} (N : ℕ) (hf : ∀ n, N ≤ n → (n : ℝ) ^ 3 ≤ f n) :
    Tendsto (fun n : ℕ ↦ Real.exp 1 * (n : ℝ) ^ 2 / f n) atTop (𝓝 0) :=
  squeeze_zero' (eventually_ge_atTop (max N 1) |>.mono fun n hn ↦ div_nonneg (by positivity)
      (le_trans (by positivity) (hf n (le_of_max_le_left hn))))
    (eventually_ge_atTop (max N 1) |>.mono fun n hn ↦
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (hf n (le_of_max_le_left hn))).trans_eq (by field_simp [hn_pos.ne']))
    (tendsto_const_nhds (x := Real.exp 1).div_atTop tendsto_natCast_atTop_atTop)
private lemma tendsto_div_scale_sub_zero {g : ℕ → ℝ} (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    (hg0 : ∀ n, 3 ≤ n → 0 ≤ g n) (hgc : ∀ n, 3 ≤ n → g n ≤ c) :
    Tendsto (fun n : ℕ ↦ g n / (sharpnessScale n - g n)) atTop (𝓝 0) :=
  squeeze_zero' (eventually_ge_atTop 3 |>.mono fun n hn ↦
      div_nonneg (hg0 n hn) (by linarith [hgc n hn, scale_ge_27 hn]))
    (eventually_ge_atTop 3 |>.mono fun n hn ↦ by
      have hn_r : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have := hgc n hn; exact div_le_div₀ hc0 this (by linarith [scale_ge_27 hn]) (by
        rw [sharpnessScale_def]; nlinarith [sq_nonneg ((n : ℝ) - 3)]))
    (tendsto_const_nhds (x := c).div_atTop tendsto_natCast_atTop_atTop)
private lemma tendsto_exp_mul_nat_mul_cnAux :
    Tendsto (fun n : ℕ ↦ Real.exp 1 * n * cnAux n) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp 1 / (1 + 1 / ((n - 1 : ℕ) : ℝ)) ^ (n - 1))
      atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := Real.exp 1)).div
      ((Real.tendsto_one_add_div_pow_exp 1).comp (tendsto_atTop_atTop.mpr fun b ↦
        ⟨b + 1, fun n (hn : b + 1 ≤ n) ↦ by omega⟩ : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop))
      (Real.exp_ne_zero 1)
    rw [div_self (Real.exp_ne_zero 1)] at h1
    exact h1.congr fun n ↦ by simp [Function.comp_def, one_div]
  refine hlim.congr' ?_; filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  unfold cnAux; rw [pow_eq_pow_pred_mul (n : ℝ) (by omega), Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_one, show 1 + 1 / ((n : ℝ) - 1) = n / ((n : ℝ) - 1) by field_simp [hn1_pos.ne']; ring,
    div_pow]; field_simp [hn_pos.ne', hn1_pos.ne']
private lemma tendsto_one_add_mul_cnAux_inv {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (s : ℝ) :
    Tendsto (fun q : ℕ ↦ ((1 + s * f (2 * q + 1)) *
      (Real.exp 1 * ((2 * q + 1 : ℕ) : ℝ) * cnAux (2 * q + 1)))⁻¹) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ ↦ (1 + s * f n) * (Real.exp 1 * n * cnAux n)) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add (hf.const_mul s)).mul tendsto_exp_mul_nat_mul_cnAux
  have h2 := (hlim.comp (tendsto_atTop_atTop.mpr fun b ↦
    ⟨b, fun q (hq : b ≤ q) ↦ by omega⟩ : Tendsto (fun q : ℕ ↦ 2 * q + 1) atTop atTop)).inv₀
    (by norm_num)
  rwa [inv_one] at h2
/-- The asymptotic sharpness limit for $A_q$:
$\mathcal{M}(A_q) / (e (2q + 1) \mathcal{K}(A_q)) \to 1$ as $q \to \infty$. -/
theorem tendsto_sharpnessCoreMatrix_ratio :
    Tendsto (fun q : ℕ ↦ (maxPowerGrowth (sharpnessCoreMatrix q)).toReal /
      (Real.exp 1 * (2 * (q : ℝ) + 1) * (discreteKreiss (sharpnessCoreMatrix q)).toReal))
      atTop (𝓝 1) := by
  have hdelta : Tendsto deltaSeq atTop (𝓝 0) :=
    (show (0 : ℝ) = max 0 (max 0 0) by simp) ▸ Tendsto.max
      (tendsto_div_scale_sub_zero 2 (by norm_num) le_rfl (fun _ _ ↦ by norm_num) (fun _ _ ↦ le_rfl))
      (Tendsto.max (tendsto_exp_nsq_div 12 fun n hn ↦ by exact_mod_cast nat_cube_le_two_pow_pred hn)
        (tendsto_exp_nsq_div 3 fun n hn ↦ (by simp [sharpnessScale] :
          (n : ℝ) ^ 3 = sharpnessScale n ^ 1).trans_le
            (pow_le_pow_right₀ (by linarith [scale_ge_27 hn]) (by omega))))
  have heta_lim : Tendsto etaSeq atTop (𝓝 0) := tendsto_div_scale_sub_zero (3 / 2) (by norm_num)
    (by norm_num) (fun n hn ↦ by
      unfold rnAux; exact div_nonneg (by positivity)
        (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n))))
    (fun _ hn ↦ rnAux_le_three_halves hn)
  let r : ℕ → ℝ := fun q ↦ (maxPowerGrowth (sharpnessCoreMatrix q)).toReal /
    (Real.exp 1 * (2 * (q : ℝ) + 1) * (discreteKreiss (sharpnessCoreMatrix q)).toReal)
  have hb : ∀ᶠ q : ℕ in atTop,
      ((1 + 1 * deltaSeq (2 * q + 1)) * (Real.exp 1 * ((2 * q + 1 : ℕ) : ℝ) *
        cnAux (2 * q + 1)))⁻¹ ≤ r q ∧
      r q ≤ ((1 + (-1) * etaSeq (2 * q + 1)) * (Real.exp 1 * ((2 * q + 1 : ℕ) : ℝ) *
        cnAux (2 * q + 1)))⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with q hq
    set n := 2 * q + 1; set K := (discreteKreiss (sharpnessCoreMatrix q)).toReal
    have hα := scale_ge_27 (show 3 ≤ n by omega); have := cnAux_pos (show 2 ≤ n by omega)
    have hδ : 0 ≤ deltaSeq n := le_trans (div_nonneg (by norm_num) (by linarith)) (le_max_left _ _)
    have heta := etaSeq_le_half (show 3 ≤ n by omega); have h1m : 0 < 1 - etaSeq n := by linarith
    have hK_pos : 0 < K := ENNReal.toReal_pos
      (zero_lt_one.trans_le (one_le_discreteKreiss_sharpnessCoreMatrix hq)).ne'
      (discreteKreiss_sharpnessCoreMatrix_ne_top hq)
    have hK_le := (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (discreteKreiss_sharpnessCoreMatrix_le hq)).trans_eq (ENNReal.toReal_ofReal (by positivity))
    have hK_ge := (ENNReal.toReal_ofReal (by positivity)).symm.trans_le (ENNReal.toReal_mono
      (discreteKreiss_sharpnessCoreMatrix_ne_top hq) (discreteKreiss_sharpnessCoreMatrix_ge hq))
    have hpre : 0 < Real.exp 1 * (2 * (q : ℝ) + 1) := by positivity
    dsimp only [r]; rw [maxPowerGrowth_sharpnessCoreMatrix hq, ENNReal.toReal_ofReal
      (by positivity), show (n : ℝ) = 2 * (q : ℝ) + 1 by dsimp [n]; push_cast; ring,
      one_mul, neg_one_mul, ← sub_eq_add_neg]
    refine ⟨?_, ?_⟩
    · rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, one_le_div (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hK_le hpre.le]
    · rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hK_ge hpre.le]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_one_add_mul_cnAux_inv hdelta 1)
    (tendsto_one_add_mul_cnAux_inv heta_lim (-1)) (hb.mono fun _ h ↦ h.1) (hb.mono fun _ h ↦ h.2)

/-! ### Block-Diagonal Helpers and Zero-Padded Extensions -/
private lemma l2_opNorm_fromBlocks_zero {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (D : Matrix m₁ m₁ ℂ) (L : Matrix m₂ m₂ ℂ) :
    ‖Matrix.fromBlocks D 0 0 L‖ = max ‖D‖ ‖L‖ := by
  set M := Matrix.fromBlocks D 0 0 L; refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    change ‖M.toEuclideanLin x‖ ≤ max ‖D‖ ‖L‖ * ‖x‖
    let x₁ : EuclideanSpace ℂ m₁ := WithLp.toLp 2 (x.ofLp ∘ Sum.inl)
    let x₂ : EuclideanSpace ℂ m₂ := WithLp.toLp 2 (x.ofLp ∘ Sum.inr)
    have hx : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; rfl
    have hMx :
        ‖M.toEuclideanLin x‖ ^ 2 = ‖D.toEuclideanLin x₁‖ ^ 2 + ‖L.toEuclideanLin x₂‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, show (M.toEuclideanLin x).ofLp =
        Sum.elim (D *ᵥ x₁.ofLp) (L *ᵥ x₂.ofLp) by
          change M *ᵥ x.ofLp = _; simp [M, Matrix.fromBlocks_mulVec, x₁, x₂]]; rfl
    have hD := (norm_toEuclideanLin_le D x₁).trans
      (mul_le_mul_of_nonneg_right (le_max_left ‖D‖ ‖L‖) (norm_nonneg x₁))
    have hL := (norm_toEuclideanLin_le L x₂).trans
      (mul_le_mul_of_nonneg_right (le_max_right ‖D‖ ‖L‖) (norm_nonneg x₂))
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_; rw [mul_pow, hx, hMx]
    nlinarith [norm_nonneg (D.toEuclideanLin x₁), norm_nonneg (L.toEuclideanLin x₂),
      norm_nonneg x₁, norm_nonneg x₂]
  · rw [Matrix.l2_opNorm_def D]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M)
      fun v ↦ ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [EuclideanSpace.norm_sq_eq,
        Fintype.sum_sum_type, M, Matrix.toEuclideanLin, Matrix.fromBlocks_mulVec])).trans
        ((norm_toEuclideanLin_le M (WithLp.toLp (2 : ENNReal) (Sum.elim v.ofLp 0))).trans_eq
          (by simp [EuclideanSpace.norm_eq, Fintype.sum_sum_type]))
  · rw [Matrix.l2_opNorm_def L]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M)
      fun v ↦ ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [EuclideanSpace.norm_sq_eq,
        Fintype.sum_sum_type, M, Matrix.toEuclideanLin, Matrix.fromBlocks_mulVec])).trans
        ((norm_toEuclideanLin_le M (WithLp.toLp (2 : ENNReal) (Sum.elim 0 v.ofLp))).trans_eq
          (by simp [EuclideanSpace.norm_eq, Fintype.sum_sum_type]))
private lemma negInertia_fromBlocks_one {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (J : Matrix m m ℂ) :
    negInertia (Matrix.fromBlocks J 0 0 (1 : Matrix n n ℂ)) = negInertia J := by
  let M := Matrix.fromBlocks (J + 1) 0 0 ((2 : ℂ) • (1 : Matrix n n ℂ))
  rw [negInertia_def, negInertia_def, show Matrix.fromBlocks J 0 0 (1 : Matrix n n ℂ) + 1 = M by
    ext (i | i) (j | j) <;> simp [M, Matrix.one_apply]; split_ifs <;> ring]
  refine (LinearEquiv.ofBijective ({
    toFun := fun x ↦ ⟨WithLp.toLp 2 (Sum.elim x.1.ofLp (0 : n → ℂ)), LinearMap.mem_ker.mpr (by
      have hx : (J + 1) *ᵥ x.1.ofLp = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp x.2)
      ext (i | j)
      · simpa [M, Matrix.toEuclideanLin, Matrix.fromBlocks_mulVec] using congr_fun hx i
      · simp [M, Matrix.toEuclideanLin, Matrix.fromBlocks_mulVec])⟩
    map_add' := fun _ _ ↦ Subtype.ext (by ext (i | i) <;> simp)
    map_smul' := fun _ _ ↦ Subtype.ext (by ext (i | i) <;> simp) } :
      LinearMap.ker (Matrix.toEuclideanLin (J + 1)) →ₗ[ℂ] LinearMap.ker M.toEuclideanLin)
    ⟨fun _ _ h ↦ Subtype.ext (by ext i; exact congrArg (fun v ↦ v.1.ofLp (Sum.inl i)) h),
     fun ⟨y, hy⟩ ↦ by
       have hy' : M *ᵥ y.ofLp = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hy)
       have hinr (j : n) : y.ofLp (Sum.inr j) = 0 := by
         simpa [M, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
           smul_eq_mul] using congr_fun hy' (Sum.inr j)
       refine ⟨⟨WithLp.toLp 2 (y.ofLp ∘ Sum.inl), LinearMap.mem_ker.mpr (by
         ext i; have hr := congr_fun hy' (Sum.inl i)
         simp only [M, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Sum.elim_inl,
           Pi.zero_apply] at hr; exact hr)⟩,
         Subtype.ext (by ext (i | j) <;> simp [hinr])⟩⟩).finrank_eq.symm
private lemma isJSelfadjoint_fromBlocks_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {J A : Matrix m m ℂ} {D : Matrix n n ℂ} (hA : IsJSelfadjoint J A) (hD : D.IsHermitian) :
    IsJSelfadjoint (Matrix.fromBlocks J 0 0 (1 : Matrix n n ℂ)) (Matrix.fromBlocks A 0 0 D) := by
  rw [isJSelfadjoint_def] at hA ⊢; rw [show (Matrix.fromBlocks A 0 0 D)ᴴ =
    Matrix.fromBlocks Aᴴ 0 0 Dᴴ by ext (i | i) (j | j) <;> simp, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]; simp [hA, hD.eq]
private lemma resolvent_fromBlocks_zero {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (D : Matrix n n ℂ) {z : ℂ}
    (hzA : z ∉ spectrum ℂ A) (hzD : z ∉ spectrum ℂ D) :
    (z • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) - Matrix.fromBlocks A 0 0 D)⁻¹ =
      Matrix.fromBlocks ((z • 1 - A)⁻¹) 0 0 ((z • 1 - D)⁻¹) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not,
    Matrix.isUnit_iff_isUnit_det] at hzA hzD
  rw [show z • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) - Matrix.fromBlocks A 0 0 D =
      Matrix.fromBlocks (z • 1 - A) 0 0 (z • 1 - D) by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]]
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.fromBlocks_multiply]
  simp [Matrix.mul_nonsing_inv _ hzA, Matrix.mul_nonsing_inv _ hzD]
private lemma maxPowerGrowth_fromBlocks_zero_sharpness {q : ℕ} (hq : 1 ≤ q) {m : Type*}
    [Fintype m] [DecidableEq m] (D : Matrix m m ℂ) (hD : ∀ k : ℕ, ‖D ^ k‖ ≤ 1) :
    maxPowerGrowth (Matrix.fromBlocks (sharpnessCoreMatrix q) 0 0 D) =
      maxPowerGrowth (sharpnessCoreMatrix q) := by
  rw [maxPowerGrowth_sharpnessCoreMatrix hq, maxPowerGrowth_def]; refine le_antisymm ?_ ?_
  · refine iSup_le fun k ↦ ?_; rw [Matrix.fromBlocks_diagonal_pow, l2_opNorm_fromBlocks_zero]
    have hle : ENNReal.ofReal ‖(sharpnessCoreMatrix q) ^ k‖ ≤
        ENNReal.ofReal (sharpnessScale (2 * q + 1) ^ (2 * q)) := by
      rw [← maxPowerGrowth_sharpnessCoreMatrix hq, maxPowerGrowth_def]
      exact le_iSup (fun k : ℕ ↦ ENNReal.ofReal ‖(sharpnessCoreMatrix q) ^ k‖) k
    exact max_rec' (fun x ↦ ENNReal.ofReal x ≤ _) hle (ENNReal.ofReal_le_ofReal ((hD k).trans
      (one_le_pow₀ (by linarith [scale_ge_27 (show 3 ≤ 2 * q + 1 by omega)]))))
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (le_iSup (fun k : ℕ ↦
      ENNReal.ofReal ‖Matrix.fromBlocks (sharpnessCoreMatrix q) 0 0 D ^ k‖) (2 * q))
    rw [Matrix.fromBlocks_diagonal_pow, l2_opNorm_fromBlocks_zero,
      l2_opNorm_sharpnessCoreMatrix_pow (by omega)]; exact le_max_left _ _
private lemma diagonal_resolvent_data {m : Type*} [Fintype m] [DecidableEq m] (d : m → ℂ)
    (hd : ∀ j, ‖d j‖ < 1) {z : ℂ} (hz : 1 ≤ ‖z‖) : z ∉ spectrum ℂ (Matrix.diagonal d) ∧
      (z • (1 : Matrix m m ℂ) - Matrix.diagonal d)⁻¹ = Matrix.diagonal fun j ↦ (z - d j)⁻¹ := by
  have hmul : (z • (1 : Matrix m m ℂ) - Matrix.diagonal d) *
      Matrix.diagonal (fun j ↦ (z - d j)⁻¹) = 1 := by
    rw [show z • (1 : Matrix m m ℂ) - Matrix.diagonal d = Matrix.diagonal fun j ↦ z - d j by
      ext i j; by_cases h : i = j <;> simp [h], Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs with h
    · subst h; exact mul_inv_cancel₀ fun h0 ↦
        by linarith [hd i, congrArg norm (sub_eq_zero.mp h0)]
    · rfl
  refine ⟨fun hmem ↦ ?_, Matrix.inv_eq_right_inv hmul⟩
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hmem
  exact hmem ⟨⟨_, _, hmul, mul_eq_one_comm.mp hmul⟩, rfl⟩
private lemma discreteKreiss_fromBlocks_diagonal_sharpness {q : ℕ} (hq : 1 ≤ q) {m : Type*}
    [Fintype m] [DecidableEq m] (d : m → ℂ) (hd : ∀ j, ‖d j‖ < 1) :
    discreteKreiss (Matrix.fromBlocks (sharpnessCoreMatrix q) 0 0 (Matrix.diagonal d)) =
      discreteKreiss (sharpnessCoreMatrix q) := by
  have hzA (z : ℂ) (hz : 1 < ‖z‖) : z ∉ spectrum ℂ (sharpnessCoreMatrix q) := by
    rw [spectrum_sharpnessCoreMatrix]; exact norm_ne_zero_iff.mp (by linarith)
  have h1 := one_le_discreteKreiss_sharpnessCoreMatrix hq; rw [discreteKreiss_def] at h1 ⊢
  refine le_antisymm (iSup_le fun ⟨z, hz⟩ ↦ ?_) (iSup_le fun ⟨z, hz⟩ ↦ ?_)
  · rcases diagonal_resolvent_data d hd hz.le with ⟨hzD, hres⟩
    rw [resolvent_fromBlocks_zero _ _ (hzA z hz) hzD, hres, l2_opNorm_fromBlocks_zero,
      Matrix.l2_opNorm_diagonal]
    refine max_rec' (fun x ↦ ENNReal.ofReal ((‖z‖ - 1) * x) ≤ _) (le_iSup (fun w :
      {w : ℂ // 1 < ‖w‖} ↦ ENNReal.ofReal ((‖w.1‖ - 1) * ‖(w.1 • 1 - sharpnessCoreMatrix q)⁻¹‖))
      ⟨z, hz⟩) ?_
    have hdiag : ‖fun j : m ↦ (z - d j)⁻¹‖ ≤ (‖z‖ - 1)⁻¹ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ by
        rw [norm_inv]; exact inv_anti₀ (by linarith)
          (by linarith [hd j, norm_sub_norm_le z (d j)])
    exact (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hdiag (by linarith)).trans_eq
      (mul_inv_cancel₀ (by linarith)))).trans (ENNReal.ofReal_one ▸ h1)
  · refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by linarith))).trans
      (le_iSup (fun w : {w : ℂ // 1 < ‖w‖} ↦ ENNReal.ofReal ((‖w.1‖ - 1) * ‖(w.1 • 1 -
        Matrix.fromBlocks (sharpnessCoreMatrix q) 0 0 (Matrix.diagonal d))⁻¹‖)) ⟨z, hz⟩)
    rw [resolvent_fromBlocks_zero _ _ (hzA z hz) (diagonal_resolvent_data d hd hz.le).1,
      l2_opNorm_fromBlocks_zero]; exact le_max_left _ _
private lemma tendsto_ratio_of_eq {m : ℕ → Type*} [∀ q, Fintype (m q)] [∀ q, DecidableEq (m q)]
    (M : ∀ q, Matrix (m q) (m q) ℂ)
    (hM : ∀ q, 1 ≤ q → maxPowerGrowth (M q) = maxPowerGrowth (sharpnessCoreMatrix q))
    (hK : ∀ q, 1 ≤ q → discreteKreiss (M q) = discreteKreiss (sharpnessCoreMatrix q)) :
    Tendsto (fun q : ℕ ↦ (maxPowerGrowth (M q)).toReal /
      (Real.exp 1 * (2 * (q : ℝ) + 1) * (discreteKreiss (M q)).toReal)) atTop (𝓝 1) :=
  tendsto_sharpnessCoreMatrix_ratio.congr'
    (by filter_upwards [eventually_ge_atTop 1] with q hq; rw [hM q hq, hK q hq])

/-- The zero-padded extension $A_{q,N} := A_q \oplus 0_{N-(2q+1)}$ of dimension $N \ge 2q + 1$. -/
@[expose] def paddedMatrix (q N : ℕ) : Matrix (Fin (2 * q + 1) ⊕ Fin (N - (2 * q + 1)))
    (Fin (2 * q + 1) ⊕ Fin (N - (2 * q + 1))) ℂ :=
  Matrix.fromBlocks (sharpnessCoreMatrix q) 0 0 0
/-- Definitional expansion of `paddedMatrix`. -/
theorem paddedMatrix_def (q N : ℕ) :
    paddedMatrix q N = Matrix.fromBlocks (sharpnessCoreMatrix q) 0 0 0 := rfl

/-- The zero-padded fundamental symmetry $J_{q,N} := J_q \oplus I_{N-(2q+1)}$. -/
@[expose] def paddedSymmetry (q N : ℕ) : Matrix (Fin (2 * q + 1) ⊕ Fin (N - (2 * q + 1)))
    (Fin (2 * q + 1) ⊕ Fin (N - (2 * q + 1))) ℂ :=
  Matrix.fromBlocks (reversalSymmetry q) 0 0 1
/-- Definitional expansion of `paddedSymmetry`. -/
theorem paddedSymmetry_def (q N : ℕ) :
    paddedSymmetry q N = Matrix.fromBlocks (reversalSymmetry q) 0 0 1 := rfl
/-- The zero-padded symmetry $J_{q,N} = J_q \oplus I$ is a fundamental symmetry. -/
theorem isFundamentalSymmetry_paddedSymmetry (q N : ℕ) :
    IsFundamentalSymmetry (paddedSymmetry q N) := by
  have hJ := isFundamentalSymmetry_reversalSymmetry q
  refine ⟨?_, by rw [paddedSymmetry_def, Matrix.fromBlocks_multiply]; simp [hJ.2]⟩
  ext (i | i) (j | j) <;> simp [paddedSymmetry_def, Matrix.one_apply, eq_comm]
  have h := congrArg (starRingEnd ℂ) (congr_fun (congr_fun hJ.1 j) i)
  simpa [Matrix.conjTranspose_apply, RCLike.star_def] using h
/-- The negative inertia index of $J_{q,N}$ equals $q$. -/
theorem negInertia_paddedSymmetry (q N : ℕ) : negInertia (paddedSymmetry q N) = q :=
  (negInertia_fromBlocks_one (reversalSymmetry q)).trans (negInertia_reversalSymmetry q)
/-- The zero-padded matrix $A_{q,N} = A_q \oplus 0$ is $J_{q,N}$-selfadjoint. -/
theorem isJSelfadjoint_paddedMatrix (q N : ℕ) :
    IsJSelfadjoint (paddedSymmetry q N) (paddedMatrix q N) :=
  isJSelfadjoint_fromBlocks_one (isJSelfadjoint_sharpnessCoreMatrix q) Matrix.isHermitian_zero
/-- The spectrum of $A_{q,N}$ equals $\{0\}$. -/
theorem spectrum_paddedMatrix (q N : ℕ) : spectrum ℂ (paddedMatrix q N) = {0} := by
  refine spectrum_eq_singleton_zero_of_pow_eq_zero (m := 2 * q + 1) ?_
  rw [paddedMatrix_def, Matrix.fromBlocks_diagonal_pow, sharpnessCoreMatrix_pow,
    jordanShift_pow_self, smul_zero, zero_pow (by omega : 2 * q + 1 ≠ 0), Matrix.fromBlocks_zero]
/-- For $q \ge 1$, $\mathcal{M}(A_{q,N}) = \mathcal{M}(A_q)$. -/
theorem maxPowerGrowth_paddedMatrix {q N : ℕ} (hq : 1 ≤ q) :
    maxPowerGrowth (paddedMatrix q N) = maxPowerGrowth (sharpnessCoreMatrix q) :=
  maxPowerGrowth_fromBlocks_zero_sharpness hq 0 fun k ↦ by
    cases k with
    | zero =>
      rw [pow_zero, show (1 : Matrix _ _ ℂ) = Matrix.diagonal fun _ ↦ 1 by
        ext i j; simp [Matrix.one_apply], Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ norm_one.le
    | succ _ => simp
/-- For $q \ge 1$, $\mathcal{K}(A_{q,N}) = \mathcal{K}(A_q)$. -/
theorem discreteKreiss_paddedMatrix {q N : ℕ} (hq : 1 ≤ q) :
    discreteKreiss (paddedMatrix q N) = discreteKreiss (sharpnessCoreMatrix q) := by
  rw [paddedMatrix_def, show (0 : Matrix (Fin (N - (2 * q + 1))) (Fin (N - (2 * q + 1))) ℂ) =
    Matrix.diagonal 0 by ext i j; simp]
  exact discreteKreiss_fromBlocks_diagonal_sharpness hq _ fun _ ↦ by simp
/-- For any sequence $N : \mathbb{N} \to \mathbb{N}$,
$\mathcal{M}(A_{q,N(q)}) / (e (2q + 1) \mathcal{K}(A_{q,N(q)})) \to 1$ as $q \to \infty$. -/
theorem tendsto_paddedMatrix_ratio {N : ℕ → ℕ} :
    Tendsto (fun q : ℕ ↦ (maxPowerGrowth (paddedMatrix q (N q))).toReal /
      (Real.exp 1 * (2 * (q : ℝ) + 1) * (discreteKreiss (paddedMatrix q (N q))).toReal))
      atTop (𝓝 1) := tendsto_ratio_of_eq _ (fun _ hq ↦ maxPowerGrowth_paddedMatrix hq)
  (fun _ hq ↦ discreteKreiss_paddedMatrix hq)
/-- Core sharpness construction and zero-padded extension: for every
$q \ge 1$ and $n = 2q + 1$, there exist a fundamental symmetry $J_q \in \mathbb{C}^{n \times n}$
with $\mathrm{ind}_-(J_q) = q$ and a $J_q$-selfadjoint matrix $A_q \in \mathbb{C}^{n \times n}$
with $\sigma(A_q) = \{0\}$, $d(A_q) = n$, $\nu_{J_q}(A_q) = n$, and
$\mathcal{M}(A_q) / (e n \mathcal{K}(A_q)) \to 1$ as $q \to \infty$; moreover, for every
$N \ge n$, this pair extends to dimension $N$ preserving $\mathcal{M}$ and $\mathcal{K}$, so
$\mathcal{M}(A_{q, N(q)}) / (e (2q + 1) \mathcal{K}(A_{q, N(q)})) \to 1$ for every sequence
$N(q) \ge 2q + 1$. -/
theorem sharpness :
    ∃ (J : ∀ q : ℕ, Matrix (Fin (2 * q + 1)) (Fin (2 * q + 1)) ℂ)
      (A : ∀ q : ℕ, Matrix (Fin (2 * q + 1)) (Fin (2 * q + 1)) ℂ)
      (ι : ℕ → ℕ → Type) (_ : ∀ q N, Fintype (ι q N)) (_ : ∀ q N, DecidableEq (ι q N))
      (JN : ∀ q N, Matrix (ι q N) (ι q N) ℂ) (AN : ∀ q N, Matrix (ι q N) (ι q N) ℂ),
      (∀ q : ℕ, 1 ≤ q →
        IsFundamentalSymmetry (J q) ∧ negInertia (J q) = q ∧ IsJSelfadjoint (J q) (A q) ∧
        spectrum ℂ (A q) = {0} ∧ minpolyDeg (A q) = 2 * q + 1 ∧
        effectiveDim (J q) (A q) = 2 * q + 1) ∧
      Tendsto (fun q : ℕ ↦ (maxPowerGrowth (A q)).toReal /
        (Real.exp 1 * (2 * (q : ℝ) + 1) * (discreteKreiss (A q)).toReal))
        atTop (𝓝 1) ∧
      (∀ q N : ℕ, 1 ≤ q → 2 * q + 1 ≤ N →
        Fintype.card (ι q N) = N ∧ IsFundamentalSymmetry (JN q N) ∧
        negInertia (JN q N) = q ∧ IsJSelfadjoint (JN q N) (AN q N) ∧
        spectrum ℂ (AN q N) = {0} ∧
        maxPowerGrowth (AN q N) = maxPowerGrowth (A q) ∧
        discreteKreiss (AN q N) = discreteKreiss (A q)) ∧
      (∀ N : ℕ → ℕ, (∀ q : ℕ, 1 ≤ q → 2 * q + 1 ≤ N q) →
        Tendsto (fun q : ℕ ↦ (maxPowerGrowth (AN q (N q))).toReal /
          (Real.exp 1 * (2 * (q : ℝ) + 1) * (discreteKreiss (AN q (N q))).toReal))
          atTop (𝓝 1)) :=
  ⟨reversalSymmetry, sharpnessCoreMatrix,
    fun q N ↦ Fin (2 * q + 1) ⊕ Fin (N - (2 * q + 1)), fun _ _ ↦ inferInstance,
    fun _ _ ↦ inferInstance, paddedSymmetry, paddedMatrix,
    fun q _ ↦ ⟨isFundamentalSymmetry_reversalSymmetry q, negInertia_reversalSymmetry q,
      isJSelfadjoint_sharpnessCoreMatrix q, spectrum_sharpnessCoreMatrix q,
      minpolyDeg_sharpnessCoreMatrix q, effectiveDim_sharpnessCoreMatrix q⟩,
    tendsto_sharpnessCoreMatrix_ratio,
    fun q N hq _ ↦ ⟨by simp; omega, isFundamentalSymmetry_paddedSymmetry q N,
      negInertia_paddedSymmetry q N, isJSelfadjoint_paddedMatrix q N,
      spectrum_paddedMatrix q N, maxPowerGrowth_paddedMatrix hq,
      discreteKreiss_paddedMatrix hq⟩,
    fun _ _ ↦ tendsto_paddedMatrix_ratio⟩

/-! ### No Sublinear Inertia Bound -/
/-- Exclusion of sublinear inertia bounds: there do not exist
a constant $C > 0$ and a function $g : \mathbb{N} \to (0, \infty)$ with $g(r) = o(r)$ as
$r \to \infty$ such that
$\mathcal{M}(A) \le C \, g(\min\{\mathrm{ind}_-(J), \mathrm{ind}_+(J)\}) \, \mathcal{K}(A)$
for every fundamental symmetry $J$ and every $J$-selfadjoint matrix $A$ with
$\sigma(A) \subset \overline{\mathbb{D}}$. -/
theorem no_sublinear_inertia : ¬ ∃ (C : ℝ) (g : ℕ → ℝ),
    0 < C ∧ (∀ r : ℕ, 0 < g r) ∧ Tendsto (fun r : ℕ ↦ g r / (r : ℝ)) atTop (𝓝 0) ∧
    ∀ (N : ℕ) (J A : Matrix (Fin N) (Fin N) ℂ),
      IsFundamentalSymmetry J → IsJSelfadjoint J A → spectrum ℂ A ⊆ Metric.closedBall 0 1 →
      maxPowerGrowth A ≤
        ENNReal.ofReal (C * g (min (negInertia J) (posInertia J))) * discreteKreiss A := by
  rintro ⟨C, g, hC, hg, hg_sub, hbound⟩
  refine zero_ne_one (tendsto_nhds_unique (squeeze_zero'
    (Eventually.of_forall fun _ ↦ by positivity) ?_
    (by simpa using (tendsto_const_nhds (x := C / (2 * Real.exp 1))).mul hg_sub))
    tendsto_sharpnessCoreMatrix_ratio)
  filter_upwards [eventually_ge_atTop 1] with q hq
  set K := (discreteKreiss (sharpnessCoreMatrix q)).toReal
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hK_pos : 0 < K := ENNReal.toReal_pos
    (zero_lt_one.trans_le (one_le_discreteKreiss_sharpnessCoreMatrix hq)).ne'
    (discreteKreiss_sharpnessCoreMatrix_ne_top hq)
  have hinst := hbound (2 * q + 1) (reversalSymmetry q) (sharpnessCoreMatrix q)
    (isFundamentalSymmetry_reversalSymmetry q) (isJSelfadjoint_sharpnessCoreMatrix q)
    (by rw [spectrum_sharpnessCoreMatrix]; simp)
  rw [negInertia_reversalSymmetry, posInertia_reversalSymmetry, min_eq_left (by omega)] at hinst
  refine (div_le_div_of_nonneg_right ((ENNReal.toReal_mono (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (discreteKreiss_sharpnessCoreMatrix_ne_top hq)) hinst).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by have := hg q; positivity)]))
    (by positivity)).trans ?_
  rw [show (C * g q * K) / (Real.exp 1 * (2 * (q : ℝ) + 1) * K) =
    (C * g q) / (Real.exp 1 * (2 * (q : ℝ) + 1)) by field_simp [hK_pos.ne', Real.exp_ne_zero],
    show C / (2 * Real.exp 1) * (g q / (q : ℝ)) = (C * g q) / (Real.exp 1 * (2 * q)) by ring]
  exact div_le_div_of_nonneg_left (by have := hg q; positivity) (by positivity)
    (by nlinarith [Real.exp_pos 1])

/-! ### Sharpness with Full Minimal-Polynomial Degree -/
private noncomputable def eigVal (m : ℕ) (j : Fin m) : ℝ := (j.val + 1 : ℝ) / (m + 1 : ℝ)
private lemma norm_eigVal_complex (m : ℕ) (j : Fin m) :
    ‖(((j.val + 1 : ℝ) / (m + 1 : ℝ)) : ℂ)‖ = eigVal m j := by
  have hcast : ((j.val + 1 : ℝ) / (m + 1 : ℝ) : ℂ) = (eigVal m j : ℂ) := by
    unfold eigVal; push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold eigVal; positivity)]

/-- The $m \times m$ diagonal Hermitian contraction
$D_m = \mathrm{diag}(\lambda_1, \dots, \lambda_m)$ with distinct eigenvalues
$\lambda_j = (j + 1)/(m + 1) \in (0, 1)$. -/
@[expose] noncomputable def distinctContractionDiag (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal fun j : Fin m ↦ (((j.val + 1 : ℝ) / (m + 1 : ℝ)) : ℂ)
/-- Definitional expansion of `distinctContractionDiag`. -/
theorem distinctContractionDiag_def (m : ℕ) : distinctContractionDiag m =
    Matrix.diagonal fun j : Fin m ↦ (((j.val + 1 : ℝ) / (m + 1 : ℝ)) : ℂ) := rfl

/-- The full-degree matrix $\widehat{A}_{q,N} := A_q \oplus D_{N-(2q+1)}$. -/
@[expose] noncomputable def fullDegreeMatrix (q N : ℕ) :
    Matrix (Fin (2 * q + 1) ⊕ Fin (N - (2 * q + 1)))
      (Fin (2 * q + 1) ⊕ Fin (N - (2 * q + 1))) ℂ :=
  Matrix.fromBlocks (sharpnessCoreMatrix q) 0 0 (distinctContractionDiag (N - (2 * q + 1)))
/-- Definitional expansion of `fullDegreeMatrix`. -/
theorem fullDegreeMatrix_def (q N : ℕ) : fullDegreeMatrix q N =
    Matrix.fromBlocks (sharpnessCoreMatrix q) 0 0 (distinctContractionDiag (N - (2 * q + 1))) :=
  rfl

/-- The full-degree fundamental symmetry $\widehat{J}_{q,N} := J_q \oplus I_{N-(2q+1)}$. -/
@[expose] def fullDegreeSymmetry (q N : ℕ) : Matrix (Fin (2 * q + 1) ⊕ Fin (N - (2 * q + 1)))
    (Fin (2 * q + 1) ⊕ Fin (N - (2 * q + 1))) ℂ :=
  Matrix.fromBlocks (reversalSymmetry q) 0 0 1
/-- Definitional expansion of `fullDegreeSymmetry`. -/
theorem fullDegreeSymmetry_def (q N : ℕ) :
    fullDegreeSymmetry q N = Matrix.fromBlocks (reversalSymmetry q) 0 0 1 := rfl
/-- The full-degree symmetry $\widehat{J}_{q,N} = J_q \oplus I$ is a fundamental symmetry. -/
theorem isFundamentalSymmetry_fullDegreeSymmetry (q N : ℕ) :
    IsFundamentalSymmetry (fullDegreeSymmetry q N) := isFundamentalSymmetry_paddedSymmetry q N
/-- The negative inertia index of $\widehat{J}_{q,N}$ equals $q$. -/
theorem negInertia_fullDegreeSymmetry (q N : ℕ) : negInertia (fullDegreeSymmetry q N) = q :=
  negInertia_paddedSymmetry q N
/-- The full-degree matrix $\widehat{A}_{q,N}$ is $\widehat{J}_{q,N}$-selfadjoint. -/
theorem isJSelfadjoint_fullDegreeMatrix (q N : ℕ) :
    IsJSelfadjoint (fullDegreeSymmetry q N) (fullDegreeMatrix q N) :=
  isJSelfadjoint_fromBlocks_one (isJSelfadjoint_sharpnessCoreMatrix q)
    (Matrix.isHermitian_diagonal_iff.mpr fun j ↦ by
      have hcast : (((j.val + 1 : ℝ) / ((N - (2 * q + 1) : ℕ) + 1 : ℝ)) : ℂ) =
          (eigVal (N - (2 * q + 1)) j : ℂ) := by unfold eigVal; push_cast; rfl
      change IsSelfAdjoint (((j.val + 1 : ℝ) / ((N - (2 * q + 1) : ℕ) + 1 : ℝ)) : ℂ)
      rw [hcast, IsSelfAdjoint, RCLike.star_def, Complex.conj_ofReal])
/-- The spectrum of $\widehat{A}_{q,N}$ lies in the open unit disk $\mathbb{D}$. -/
theorem spectrum_fullDegreeMatrix_subset_ball (q N : ℕ) :
    spectrum ℂ (fullDegreeMatrix q N) ⊆ Metric.ball 0 1 := by
  intro z hz; by_contra hball; simp only [Metric.mem_ball, dist_zero_right, not_lt] at hball
  have hzA : z ∉ spectrum ℂ (sharpnessCoreMatrix q) := by
    rw [spectrum_sharpnessCoreMatrix]; exact norm_ne_zero_iff.mp (by linarith)
  have hzD : z ∉ spectrum ℂ (distinctContractionDiag (N - (2 * q + 1))) :=
    (diagonal_resolvent_data _ (fun j ↦ by
      rw [norm_eigVal_complex]; unfold eigVal; rw [div_lt_one (by positivity)]
      exact_mod_cast Nat.succ_lt_succ j.isLt) hball).1
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] at hz hzA hzD
  exact hz (by rw [show z • (1 : Matrix (Fin (2 * q + 1) ⊕ Fin (N - (2 * q + 1))) _ ℂ) -
      fullDegreeMatrix q N = Matrix.fromBlocks (z • 1 - sharpnessCoreMatrix q) 0 0
        (z • 1 - distinctContractionDiag _) by
      ext (i | i) (j | j) <;> simp [fullDegreeMatrix_def, Matrix.one_apply],
      Matrix.det_fromBlocks_zero₁₂]; exact (not_not.mp hzA).mul (not_not.mp hzD))
private lemma aeval_fromBlocks_zero {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (D : Matrix n n ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval (Matrix.fromBlocks A 0 0 D) p =
      Matrix.fromBlocks (Polynomial.aeval A p) 0 0 (Polynomial.aeval D p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ ihp ihq => simp [map_add, ihp, ihq, Matrix.fromBlocks_add]
  | monomial k c => simp only [Polynomial.aeval_monomial, Matrix.fromBlocks_diagonal_pow,
      Algebra.algebraMap_eq_smul_one]; ext (i | i) (j | j) <;> simp
private lemma aeval_diagonal {m : Type*} [Fintype m] [DecidableEq m] (d : m → ℂ)
    (p : Polynomial ℂ) :
    Polynomial.aeval (Matrix.diagonal d) p = Matrix.diagonal fun i ↦ p.eval (d i) := by
  induction p using Polynomial.induction_on' with
  | add _ _ ihp ihq => simp [map_add, ihp, ihq, Matrix.diagonal_add]
  | monomial k c =>
    ext i j; simp only [Polynomial.aeval_monomial, Matrix.diagonal_pow,
      Algebra.algebraMap_eq_smul_one, Matrix.diagonal_apply, Polynomial.eval_monomial]
    by_cases h : i = j <;> simp [h]
/-- The minimal polynomial degree of $\widehat{A}_{q,N}$ equals the full dimension $N$
for $N \ge 2q + 1$. -/
theorem minpolyDeg_fullDegreeMatrix {q N : ℕ} (hN : 2 * q + 1 ≤ N) :
    minpolyDeg (fullDegreeMatrix q N) = N := by
  set m := N - (2 * q + 1)
  have hpos (j : Fin m) : 0 < eigVal m j := by unfold eigVal; positivity
  have hinj : Function.Injective (eigVal m) := fun i j hij ↦
    Fin.ext <| by exact_mod_cast add_right_cancel ((div_left_inj₀ (by positivity)).mp hij)
  let Q : Polynomial ℂ := ∏ j : Fin m, (Polynomial.X - Polynomial.C (eigVal m j : ℂ))
  let P : Polynomial ℂ := Polynomial.X ^ (2 * q + 1) * Q
  have hQ : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP : P.Monic := (Polynomial.monic_X_pow _).mul hQ
  have haeval_P : Polynomial.aeval (fullDegreeMatrix q N) P = 0 := by
    rw [fullDegreeMatrix_def, aeval_fromBlocks_zero,
      show Polynomial.aeval (sharpnessCoreMatrix q) P = 0 by
        simp [P, map_mul, sharpnessCoreMatrix_pow, jordanShift_pow_self],
      show Polynomial.aeval (distinctContractionDiag m) P = 0 by
        rw [distinctContractionDiag_def, aeval_diagonal]; ext i j
        simp only [Matrix.diagonal_apply, Matrix.zero_apply]; split_ifs with hij
        · subst hij; simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_prod,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero]
          exact Or.inr (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [eigVal]))
        · rfl, Matrix.fromBlocks_zero]
  let M := minpoly ℂ (fullDegreeMatrix q N)
  have haeval_M : Polynomial.aeval (fullDegreeMatrix q N) M = 0 := minpoly.aeval ℂ _
  rw [fullDegreeMatrix_def, aeval_fromBlocks_zero] at haeval_M
  have hcop {a b : ℂ} (hab : a ≠ b) : IsCoprime (Polynomial.X - C a) (Polynomial.X - C b) :=
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr hab))
  have hMeqP : M = P := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hP
    (minpoly.monic (Algebra.IsIntegral.isIntegral _))
    ((IsCoprime.prod_right fun j _ ↦ IsCoprime.pow_left (by
        simpa using hcop (Ne.symm (Complex.ofReal_ne_zero.mpr (hpos j).ne')))).mul_dvd
      (minpoly_sharpnessCoreMatrix q ▸ minpoly.dvd ℂ _
        (by ext i j; exact congr_fun (congr_fun haeval_M (Sum.inl i)) (Sum.inl j)))
      (Finset.prod_dvd_of_coprime
        (fun i _ j _ hij ↦ hcop (Complex.ofReal_injective.ne (hinj.ne hij)))
        fun j _ ↦ Polynomial.dvd_iff_isRoot.mpr <| by
          simpa [distinctContractionDiag_def, aeval_diagonal, eigVal] using
            congr_fun (congr_fun haeval_M (Sum.inr j)) (Sum.inr j)))
    (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℂ _ haeval_P) hP.ne_zero)
  rw [minpolyDeg_def, show minpoly ℂ (fullDegreeMatrix q N) = P from hMeqP,
    Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hQ.ne_zero,
    Polynomial.natDegree_X_pow, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦
      Polynomial.monic_X_sub_C _]; simp; omega
/-- For $N \ge 2q + 1$, $\nu_{\widehat{J}_{q,N}}(\widehat{A}_{q,N}) = 2q + 1$. -/
theorem effectiveDim_fullDegreeMatrix {q N : ℕ} (hN : 2 * q + 1 ≤ N) :
    effectiveDim (fullDegreeSymmetry q N) (fullDegreeMatrix q N) = 2 * q + 1 := by
  rw [effectiveDim_def, minpolyDeg_fullDegreeMatrix hN, negInertia_fullDegreeSymmetry]
  simp only [Fintype.card_sum, Fintype.card_fin]; omega
/-- For $q \ge 1$, $\mathcal{M}(\widehat{A}_{q,N}) = \mathcal{M}(A_q)$. -/
theorem maxPowerGrowth_fullDegreeMatrix {q N : ℕ} (hq : 1 ≤ q) :
    maxPowerGrowth (fullDegreeMatrix q N) = maxPowerGrowth (sharpnessCoreMatrix q) :=
  maxPowerGrowth_fromBlocks_zero_sharpness hq _ fun k ↦ by
    rw [distinctContractionDiag_def, Matrix.diagonal_pow, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg zero_le_one]; intro j
    rw [Pi.pow_apply, norm_pow, norm_eigVal_complex]
    exact pow_le_one₀ (by unfold eigVal; positivity) (by
      unfold eigVal; rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_succ j.isLt.le)
/-- For $q \ge 1$, $\mathcal{K}(\widehat{A}_{q,N}) = \mathcal{K}(A_q)$. -/
theorem discreteKreiss_fullDegreeMatrix {q N : ℕ} (hq : 1 ≤ q) :
    discreteKreiss (fullDegreeMatrix q N) = discreteKreiss (sharpnessCoreMatrix q) := by
  rw [fullDegreeMatrix_def, distinctContractionDiag_def]
  exact discreteKreiss_fromBlocks_diagonal_sharpness hq _ fun j ↦ by
    rw [norm_eigVal_complex]; unfold eigVal
    rw [div_lt_one (by positivity)]; exact_mod_cast Nat.succ_lt_succ j.isLt
/-- For any sequence $N : \mathbb{N} \to \mathbb{N}$,
$\mathcal{M}(\widehat{A}_{q,N(q)}) / (e (2q + 1) \mathcal{K}(\widehat{A}_{q,N(q)})) \to 1$
as $q \to \infty$. -/
theorem tendsto_fullDegreeMatrix_ratio {N : ℕ → ℕ} :
    Tendsto (fun q : ℕ ↦ (maxPowerGrowth (fullDegreeMatrix q (N q))).toReal /
      (Real.exp 1 * (2 * (q : ℝ) + 1) * (discreteKreiss (fullDegreeMatrix q (N q))).toReal))
      atTop (𝓝 1) := tendsto_ratio_of_eq _ (fun _ hq ↦ maxPowerGrowth_fullDegreeMatrix hq)
  (fun _ hq ↦ discreteKreiss_fullDegreeMatrix hq)
/-- Full-degree sharpness corollary: for every $q \ge 1$
and $N \ge 2q + 1$, there exist a fundamental symmetry $\widehat{J}_{q,N} \in \mathbb{C}^{N
\times N}$ with $\mathrm{ind}_-(\widehat{J}_{q,N}) = q$ and a $\widehat{J}_{q,N}$-selfadjoint
matrix $\widehat{A}_{q,N} \in \mathbb{C}^{N \times N}$ with
$\sigma(\widehat{A}_{q,N}) \subset \mathbb{D}$, $d(\widehat{A}_{q,N}) = N$,
$\nu_{\widehat{J}_{q,N}}(\widehat{A}_{q,N}) = 2q + 1$, and
$\mathcal{M}(\widehat{A}_{q,N(q)}) / (e (2q + 1) \mathcal{K}(\widehat{A}_{q,N(q)})) \to 1$
as $q \to \infty$ for every sequence $N(q) \ge 2q + 1$. -/
theorem sharpness_full_degree :
    ∃ (ι : ℕ → ℕ → Type) (_ : ∀ q N, Fintype (ι q N)) (_ : ∀ q N, DecidableEq (ι q N))
      (Jhat : ∀ q N, Matrix (ι q N) (ι q N) ℂ)
      (Ahat : ∀ q N, Matrix (ι q N) (ι q N) ℂ),
      (∀ q N : ℕ, 1 ≤ q → 2 * q + 1 ≤ N →
        Fintype.card (ι q N) = N ∧ IsFundamentalSymmetry (Jhat q N) ∧
        negInertia (Jhat q N) = q ∧ IsJSelfadjoint (Jhat q N) (Ahat q N) ∧
        spectrum ℂ (Ahat q N) ⊆ Metric.ball 0 1 ∧
        minpolyDeg (Ahat q N) = N ∧
        effectiveDim (Jhat q N) (Ahat q N) = 2 * q + 1) ∧
      (∀ N : ℕ → ℕ, (∀ q : ℕ, 1 ≤ q → 2 * q + 1 ≤ N q) →
        Tendsto (fun q : ℕ ↦ (maxPowerGrowth (Ahat q (N q))).toReal /
          (Real.exp 1 * (2 * (q : ℝ) + 1) * (discreteKreiss (Ahat q (N q))).toReal))
          atTop (𝓝 1)) :=
  ⟨fun q N ↦ Fin (2 * q + 1) ⊕ Fin (N - (2 * q + 1)), fun _ _ ↦ inferInstance,
    fun _ _ ↦ inferInstance, fullDegreeSymmetry, fullDegreeMatrix,
    fun q N _ hN ↦ ⟨by simp; omega, isFundamentalSymmetry_fullDegreeSymmetry q N,
      negInertia_fullDegreeSymmetry q N, isJSelfadjoint_fullDegreeMatrix q N,
      spectrum_fullDegreeMatrix_subset_ball q N, minpolyDeg_fullDegreeMatrix hN,
      effectiveDim_fullDegreeMatrix hN⟩,
    fun _ _ ↦ tendsto_fullDegreeMatrix_ratio⟩

/-- Sublinear-inertia full-degree sharpness sequence:
there exists a sequence $N : \mathbb{N} \to \mathbb{N}$ with $N(q) \ge 2q + 1$ and
$q / N(q) \to 0$ as $q \to \infty$ (specifically $N(q) = (q + 1)^2$) such that the full-degree
constructions $\widehat{J}_{q,N(q)}$ and $\widehat{A}_{q,N(q)}$ have negative inertia $q$,
spectrum in $\mathbb{D}$, minimal polynomial degree $N(q)$, effective dimension $2q + 1$, and
asymptotic Kreiss sharpness ratio $1$. -/
theorem exists_seq_sublinear_inertia_full_degree :
    ∃ N : ℕ → ℕ,
      (∀ q : ℕ, 1 ≤ q → 2 * q + 1 ≤ N q) ∧
      Tendsto (fun q : ℕ ↦ (q : ℝ) / (N q : ℝ)) atTop (𝓝 0) ∧
      (∀ q : ℕ, 1 ≤ q →
        Fintype.card (Fin (2 * q + 1) ⊕ Fin (N q - (2 * q + 1))) = N q ∧
        IsFundamentalSymmetry (fullDegreeSymmetry q (N q)) ∧
        negInertia (fullDegreeSymmetry q (N q)) = q ∧
        IsJSelfadjoint (fullDegreeSymmetry q (N q)) (fullDegreeMatrix q (N q)) ∧
        spectrum ℂ (fullDegreeMatrix q (N q)) ⊆ Metric.ball 0 1 ∧
        minpolyDeg (fullDegreeMatrix q (N q)) = N q ∧
        effectiveDim (fullDegreeSymmetry q (N q)) (fullDegreeMatrix q (N q)) = 2 * q + 1) ∧
      Tendsto (fun q : ℕ ↦ (maxPowerGrowth (fullDegreeMatrix q (N q))).toReal /
        (Real.exp 1 * (2 * (q : ℝ) + 1) * (discreteKreiss (fullDegreeMatrix q (N q))).toReal))
        atTop (𝓝 1) := by
  let N : ℕ → ℕ := fun q ↦ (q + 1) ^ 2
  have hN : ∀ q : ℕ, 1 ≤ q → 2 * q + 1 ≤ N q := fun q _ ↦ by dsimp [N]; nlinarith
  refine ⟨N, hN, ?_, ?_, tendsto_fullDegreeMatrix_ratio⟩
  · refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (eventually_ge_atTop 1 |>.mono fun q hq ↦ ?_)
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    dsimp [N]; push_cast
    rw [div_le_div_iff₀ (by positivity) hq_pos]
    nlinarith
  · exact fun q hq ↦ ⟨by have := hN q hq; simp; omega,
      isFundamentalSymmetry_fullDegreeSymmetry q (N q),
      negInertia_fullDegreeSymmetry q (N q),
      isJSelfadjoint_fullDegreeMatrix q (N q),
      spectrum_fullDegreeMatrix_subset_ball q (N q),
      minpolyDeg_fullDegreeMatrix (hN q hq),
      effectiveDim_fullDegreeMatrix (hN q hq)⟩

end Papers.arxiv_2608_29823
