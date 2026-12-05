module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithanya Rayudu, Jun Takahashi, "Spectral
   gap of Lee-Yang Hamiltonians", arXiv:2607.10765 (v1), https://arxiv.org/abs/2607.10765v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2607_10765.Defs

import PaperLib.Analysis.Matrix.SchattenDuhamel
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Papers.arxiv_2607_10765.OperatorNorms
import Papers.arxiv_2607_10765.PauliAlgebra
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Tracial Matrix Hölder Inequality and Moment Bounds

This module formalizes the multi-operator interleaved tracial matrix Hölder inequality and the
unit modulus bounds on the exact and Trotterized one- and two-insertion moments and correlators
for `arXiv:2607.10765v1`.

## Main declarations

* `Papers.arxiv_2607_10765.schattenNorm_rpow_of_posSemidef`,
  `Papers.arxiv_2607_10765.schattenNorm_natCast_of_posSemidef`,
  `Papers.arxiv_2607_10765.schattenNorm_natCast_pow_eq_re_trace`: Schatten norm power laws for
  positive semidefinite matrices.
* `Papers.arxiv_2607_10765.norm_trace_interleaved_rpow_le`,
  `Papers.arxiv_2607_10765.norm_trace_interleaved_pow_le`,
  `Papers.arxiv_2607_10765.norm_trace_interleaved_pow_same_le`: generalized multi-operator
  interleaved tracial Hölder inequalities for real and natural exponents.
* `Papers.arxiv_2607_10765.posDef_trotterStep`,
  `Papers.arxiv_2607_10765.re_trace_trotterStep_pow_pos`,
  `Papers.arxiv_2607_10765.trace_trotterStep_pow_ne_zero`: positivity and nonzero trace of
  powers of the Trotter step operator.
* `Papers.arxiv_2607_10765.norm_exactMomentOne_le`,
  `Papers.arxiv_2607_10765.norm_exactMomentTwo_le`,
  `Papers.arxiv_2607_10765.norm_trotterMomentOne_le`,
  `Papers.arxiv_2607_10765.norm_trotterMomentTwo_le`,
  `Papers.arxiv_2607_10765.norm_exactCorr_le`,
  `Papers.arxiv_2607_10765.norm_trotterCorr_le`: modulus bounds `≤ 1` on exact and Trotterized
  moments and `≤ 2` on connected correlators.

## Source correspondence

* `fact:tracial_holder`, `eq:schatten_holder` (`main.tex:550-570`):
  `norm_trace_interleaved_rpow_le`, `norm_trace_interleaved_pow_le`.
* `lem:moment_bounds` (`main.tex:592-618`): `norm_exactMomentOne_le`,
  `norm_exactMomentTwo_le`, `norm_trotterMomentOne_le`, `norm_trotterMomentTwo_le`,
  `norm_exactCorr_le`, `norm_trotterCorr_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator
open scoped MatrixOrder

namespace Papers.arxiv_2607_10765

section TracialHolder

private theorem rpow_zero_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.PosSemidef) :
    B ^ (0 : ℝ) = 1 := by
  rw [CFC.rpow_eq_cfc_real hB.nonneg]
  have hcongr : cfc (fun x : ℝ ↦ x ^ (0 : ℝ)) B = cfc (fun _ : ℝ ↦ (1 : ℝ)) B := by
    refine cfc_congr fun x _ ↦ Real.rpow_zero x
  rw [hcongr]
  exact cfc_const_one ℝ B

private theorem rpow_rpow_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.PosSemidef) {b p : ℝ} (hb : 0 < b) (hp : 0 < p) :
    (B ^ b) ^ p = B ^ (b * p) := by
  have hBb : (B ^ b).PosSemidef := Matrix.posSemidef_rpow B b
  rw [CFC.rpow_eq_cfc_real hBb.nonneg, CFC.rpow_eq_cfc_real hB.nonneg,
    CFC.rpow_eq_cfc_real hB.nonneg]
  have hcomp : cfc ((fun x : ℝ ↦ x ^ p) ∘ (fun x : ℝ ↦ x ^ b)) B =
      cfc (fun x : ℝ ↦ x ^ p) (cfc (fun x : ℝ ↦ x ^ b) B) := by
    refine cfc_comp' (fun x : ℝ ↦ x ^ p) (fun x : ℝ ↦ x ^ b) B ?_ ?_
    · exact (Real.continuous_rpow_const hp.le).continuousOn
    · exact (Real.continuous_rpow_const hb.le).continuousOn
  rw [← hcomp]
  refine cfc_congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hB.nonneg hx
  exact (Real.rpow_mul hx0 b p).symm

/-- For a positive semidefinite matrix `B` and `b, p > 0`,
`schattenNorm p (B ^ b) = (schattenNorm (b * p) B) ^ b`. -/
theorem schattenNorm_rpow_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.PosSemidef) {b p : ℝ} (hb : 0 < b) (hp : 0 < p) :
    Matrix.schattenNorm p (B ^ b) = (Matrix.schattenNorm (b * p) B) ^ b := by
  have hBb : (B ^ b).PosSemidef := Matrix.posSemidef_rpow B b
  have hBbp : (B ^ (b * p)).PosSemidef := Matrix.posSemidef_rpow B (b * p)
  have hre : 0 ≤ RCLike.re ((B ^ (b * p)).trace) :=
    (RCLike.le_iff_re_im.mp hBbp.trace_nonneg).1
  rw [Matrix.schattenNorm_eq_re_trace_rpow p (B ^ b), Matrix.abs_of_posSemidef hBb,
    rpow_rpow_of_posSemidef hB hb hp,
    Matrix.schattenNorm_eq_re_trace_rpow (b * p) B, Matrix.abs_of_posSemidef hB,
    ← Real.rpow_mul hre]
  congr 1
  field_simp [hb.ne', hp.ne']

/-- For a positive semidefinite matrix `B` and `M : ℕ`,
`schattenNorm M B = ((B ^ M).trace.re) ^ (1 / (M : ℝ))`. -/
theorem schattenNorm_natCast_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.PosSemidef) (M : ℕ) :
    Matrix.schattenNorm (M : ℝ) B = ((B ^ M).trace.re) ^ (1 / (M : ℝ)) := by
  rw [Matrix.schattenNorm_eq_re_trace_rpow (M : ℝ) B, Matrix.abs_of_posSemidef hB,
    CFC.rpow_natCast B M hB.nonneg]
  rfl

/-- For a positive semidefinite matrix `B` and `M ≥ 1`,
`(schattenNorm M B) ^ M = (B ^ M).trace.re`. -/
theorem schattenNorm_natCast_pow_eq_re_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.PosSemidef) {M : ℕ} (hM : 1 ≤ M) :
    (Matrix.schattenNorm (M : ℝ) B) ^ M = (B ^ M).trace.re := by
  have hBM : (B ^ M).PosSemidef := by
    rw [← CFC.rpow_natCast B M hB.nonneg]
    exact Matrix.posSemidef_rpow B (M : ℝ)
  have hre : 0 ≤ (B ^ M).trace.re := (RCLike.le_iff_re_im.mp hBM.trace_nonneg).1
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [schattenNorm_natCast_of_posSemidef hB M, ← Real.rpow_natCast,
    ← Real.rpow_mul hre, one_div_mul_cancel hM0, Real.rpow_one]

private theorem norm_list_prod_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix ι ι ℂ)) :
    ‖L.prod‖ ≤ (L.map fun X ↦ ‖X‖).prod := by
  induction L with
  | nil => simpa using Matrix.l2_opNorm_one_le (n := ι) (𝕜 := ℂ)
  | cons X Xs ih =>
    simp only [List.prod_cons, List.map_cons]
    exact (norm_mul_le X Xs.prod).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg X))

private theorem list_map_finRange_prod_eq {α : Type*} [CommMonoid α] (k : ℕ) (f : Fin k → α) :
    ((List.finRange k).map f).prod = ∏ j : Fin k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
      Function.comp_def, Fin.prod_univ_succ]
    rw [ih (fun j ↦ f j.succ)]

private theorem schattenNorm_interleaved_rpow_aux {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (k : ℕ) (A : Fin k → Matrix ι ι ℂ) (B : Fin k → Matrix ι ι ℂ)
      (_hB : ∀ j, (B j).PosSemidef) (b : Fin k → ℝ) (_hb : ∀ j, 0 ≤ b j)
      (_hs : 0 < ∑ j, b j) {N : ℝ} (_hN : 0 < N),
      Matrix.schattenNorm (N / ∑ j, b j) ((List.finRange k).map fun j ↦ A j * B j ^ b j).prod ≤
        (∏ j : Fin k, ‖A j‖) * ∏ j : Fin k, (Matrix.schattenNorm N (B j)) ^ (b j)
  | 0, _, _, _, b, _, hs, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hs
    exact absurd hs (lt_irrefl 0)
  | k + 1, A, B, hB, b, hb, hs, N, hN => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    simp only [Function.comp_def]
    rw [Fin.sum_univ_succ] at hs ⊢
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    set rest : Matrix ι ι ℂ :=
      ((List.finRange k).map fun j ↦ A j.succ * B j.succ ^ b j.succ).prod
    set s' : ℝ := ∑ j : Fin k, b j.succ
    have hs'_nonneg : 0 ≤ s' := Finset.sum_nonneg fun j _ ↦ hb j.succ
    rcases eq_or_lt_of_le (hb 0) with hb0 | hb0
    · have hs'_pos : 0 < s' := by linarith
      rw [← hb0, zero_add, Real.rpow_zero, one_mul, rpow_zero_of_posSemidef (hB 0), mul_one]
      have h1 := Matrix.schattenNorm_mul_le_l2_opNorm_mul (div_pos hN hs'_pos) (A 0) rest
      have h2 := schattenNorm_interleaved_rpow_aux k (fun j ↦ A j.succ) (fun j ↦ B j.succ)
        (fun j ↦ hB j.succ) (fun j ↦ b j.succ) (fun j ↦ hb j.succ) hs'_pos hN
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq ?_)
      ring
    · rcases eq_or_lt_of_le hs'_nonneg with hs'0 | hs'_pos
      · have hall : ∀ j : Fin k, b j.succ = 0 := fun j ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hb i.succ).mp hs'0.symm j
            (Finset.mem_univ j)
        have hrest_eq : rest = ((List.finRange k).map fun j ↦ A j.succ).prod := by
          dsimp only [rest]
          congr 1
          refine List.map_congr_left fun j _ ↦ ?_
          rw [hall j, rpow_zero_of_posSemidef (hB j.succ), mul_one]
        have hrest_norm : ‖rest‖ ≤ ∏ j : Fin k, ‖A j.succ‖ := by
          rw [hrest_eq]
          refine (norm_list_prod_le _).trans_eq ?_
          rw [List.map_map]
          exact list_map_finRange_prod_eq k (fun j ↦ ‖A j.succ‖)
        have hBprod_eq :
            ∏ j : Fin k, (Matrix.schattenNorm N (B j.succ)) ^ (b j.succ) = 1 := by
          refine Finset.prod_eq_one fun j _ ↦ ?_
          rw [hall j, Real.rpow_zero]
        rw [← hs'0, add_zero, hBprod_eq, mul_one]
        have h1 := Matrix.schattenNorm_mul_le_mul_l2_opNorm (div_pos hN hb0)
          (A 0 * B 0 ^ b 0) rest
        have h2 := Matrix.schattenNorm_mul_le_l2_opNorm_mul (div_pos hN hb0) (A 0) (B 0 ^ b 0)
        have h3 : Matrix.schattenNorm (N / b 0) (B 0 ^ b 0) =
            (Matrix.schattenNorm N (B 0)) ^ b 0 := by
          rw [schattenNorm_rpow_of_posSemidef (hB 0) hb0 (div_pos hN hb0),
            mul_div_cancel₀ N hb0.ne']
        rw [h3] at h2
        calc
          Matrix.schattenNorm (N / b 0) ((A 0 * B 0 ^ b 0) * rest)
              ≤ Matrix.schattenNorm (N / b 0) (A 0 * B 0 ^ b 0) * ‖rest‖ := h1
          _ ≤ (‖A 0‖ * (Matrix.schattenNorm N (B 0)) ^ b 0) * ∏ j : Fin k, ‖A j.succ‖ :=
              mul_le_mul h2 hrest_norm (norm_nonneg rest)
                (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Matrix.schattenNorm_nonneg _ _) _))
          _ = (‖A 0‖ * ∏ j : Fin k, ‖A j.succ‖) * (Matrix.schattenNorm N (B 0)) ^ b 0 := by ring
      · have hp : 0 < N / b 0 := div_pos hN hb0
        have hq : 0 < N / s' := div_pos hN hs'_pos
        have hr : 0 < N / (b 0 + s') := div_pos hN hs
        have hpqr : 1 / (N / (b 0 + s')) = 1 / (N / b 0) + 1 / (N / s') := by
          field_simp [hN.ne', hb0.ne', hs'_pos.ne']
        have h1 := Matrix.schattenNorm_mul_le hp hq hr hpqr (A 0 * B 0 ^ b 0) rest
        have h2 := Matrix.schattenNorm_mul_le_l2_opNorm_mul hp (A 0) (B 0 ^ b 0)
        have h3 : Matrix.schattenNorm (N / b 0) (B 0 ^ b 0) =
            (Matrix.schattenNorm N (B 0)) ^ b 0 := by
          rw [schattenNorm_rpow_of_posSemidef (hB 0) hb0 hp, mul_div_cancel₀ N hb0.ne']
        rw [h3] at h2
        have h4 := schattenNorm_interleaved_rpow_aux k (fun j ↦ A j.succ) (fun j ↦ B j.succ)
          (fun j ↦ hB j.succ) (fun j ↦ b j.succ) (fun j ↦ hb j.succ) hs'_pos hN
        calc
          Matrix.schattenNorm (N / (b 0 + s')) ((A 0 * B 0 ^ b 0) * rest)
              ≤ Matrix.schattenNorm (N / b 0) (A 0 * B 0 ^ b 0) *
                  Matrix.schattenNorm (N / s') rest := h1
          _ ≤ (‖A 0‖ * (Matrix.schattenNorm N (B 0)) ^ b 0) *
                  ((∏ j : Fin k, ‖A j.succ‖) *
                    ∏ j : Fin k, (Matrix.schattenNorm N (B j.succ)) ^ (b j.succ)) :=
              mul_le_mul h2 h4 (Matrix.schattenNorm_nonneg _ _)
                (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Matrix.schattenNorm_nonneg _ _) _))
          _ = (‖A 0‖ * ∏ j : Fin k, ‖A j.succ‖) *
                  ((Matrix.schattenNorm N (B 0)) ^ b 0 *
                    ∏ j : Fin k, (Matrix.schattenNorm N (B j.succ)) ^ (b j.succ)) := by ring

private theorem interleaved_reassoc {M : Type*} [Monoid M] :
    ∀ (k : ℕ) (A : Fin (k + 1) → M) (X : Fin k → M),
      A 0 * ((List.finRange k).map fun j ↦ X j * A j.succ).prod =
        ((List.finRange k).map fun j ↦ A j.castSucc * X j).prod * A (Fin.last k)
  | 0, A, _ => by simp
  | k + 1, A, X => by
    have ih := interleaved_reassoc k (A ∘ Fin.succ) (X ∘ Fin.succ)
    dsimp only [Function.comp_def] at ih
    calc
      A 0 * ((List.finRange (k + 1)).map fun j ↦ X j * A j.succ).prod
          = (A 0 * X 0) * (A (Fin.succ 0) *
              ((List.finRange k).map fun j ↦ X j.succ * A j.succ.succ).prod) := by
            rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
            simp only [Function.comp_def, mul_assoc]
      _ = (A 0 * X 0) *
              (((List.finRange k).map fun j ↦ A j.castSucc.succ * X j.succ).prod *
                A (Fin.last k).succ) := by rw [ih]
      _ = ((List.finRange (k + 1)).map fun j ↦ A j.castSucc * X j).prod * A (Fin.last (k + 1)) := by
            rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
            simp only [Function.comp_def, Fin.castSucc_zero, ← Fin.castSucc_succ, Fin.succ_last,
              mul_assoc]

/-- **Tracial matrix Hölder inequality**:
for operators `A_0, ..., A_k`, positive semidefinite `B_0, ..., B_{k-1}`, and exponents
`b_0, ..., b_{k-1} ≥ 0` with `N = ∑ j, b j > 0`,
`‖Tr(A_0 B_0^{b_0} A_1 ⋯ B_{k-1}^{b_{k-1}} A_k)‖ ≤ (∏ i, ‖A_i‖) * ∏ j, ‖B_j‖_N^{b_j}`. -/
theorem norm_trace_interleaved_rpow_le {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (A : Fin (k + 1) → Matrix ι ι ℂ) (B : Fin k → Matrix ι ι ℂ)
    (hB : ∀ j, (B j).PosSemidef) (b : Fin k → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hN : 0 < ∑ j, b j) :
    let N := ∑ j, b j
    ‖(A 0 * ((List.finRange k).map fun j ↦ B j ^ b j * A j.succ).prod).trace‖ ≤
      (∏ i : Fin (k + 1), ‖A i‖) * ∏ j : Fin k, (Matrix.schattenNorm N (B j)) ^ (b j) := by
  intro N
  rw [interleaved_reassoc k A (fun j ↦ B j ^ b j)]
  have h1 := Matrix.norm_trace_le_schattenNorm_one
    (((List.finRange k).map fun j ↦ A j.castSucc * B j ^ b j).prod * A (Fin.last k))
  have h2 := Matrix.schattenNorm_mul_le_mul_l2_opNorm zero_lt_one
    ((List.finRange k).map fun j ↦ A j.castSucc * B j ^ b j).prod (A (Fin.last k))
  have h3 := schattenNorm_interleaved_rpow_aux k (fun j ↦ A j.castSucc) B hB b hb hN hN
  have hN1 : N / ∑ j, b j = 1 := div_self hN.ne'
  rw [hN1] at h3
  have hA_prod : ∏ i : Fin (k + 1), ‖A i‖ =
      (∏ j : Fin k, ‖A j.castSucc‖) * ‖A (Fin.last k)‖ :=
    Fin.prod_univ_castSucc (fun i ↦ ‖A i‖)
  rw [hA_prod]
  calc
    ‖(((List.finRange k).map fun j ↦ A j.castSucc * B j ^ b j).prod * A (Fin.last k)).trace‖
        ≤ Matrix.schattenNorm 1
            (((List.finRange k).map fun j ↦ A j.castSucc * B j ^ b j).prod * A (Fin.last k)) := h1
    _ ≤ Matrix.schattenNorm 1
            ((List.finRange k).map fun j ↦ A j.castSucc * B j ^ b j).prod *
            ‖A (Fin.last k)‖ := h2
    _ ≤ ((∏ j : Fin k, ‖A j.castSucc‖) *
            ∏ j : Fin k, (Matrix.schattenNorm N (B j)) ^ (b j)) * ‖A (Fin.last k)‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ = (∏ j : Fin k, ‖A j.castSucc‖) * ‖A (Fin.last k)‖ *
            ∏ j : Fin k, (Matrix.schattenNorm N (B j)) ^ (b j) := by ring

/-- Integer-power specialization of `norm_trace_interleaved_rpow_le` for exponents `m : Fin k → ℕ`
with `M = ∑ j, m j > 0`. -/
theorem norm_trace_interleaved_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (A : Fin (k + 1) → Matrix ι ι ℂ) (B : Fin k → Matrix ι ι ℂ)
    (hB : ∀ j, (B j).PosSemidef) (m : Fin k → ℕ) (hm : 0 < ∑ j, m j) :
    let M : ℕ := ∑ j, m j
    ‖(A 0 * ((List.finRange k).map fun j ↦ B j ^ m j * A j.succ).prod).trace‖ ≤
      (∏ i : Fin (k + 1), ‖A i‖) * ∏ j : Fin k, (Matrix.schattenNorm (M : ℝ) (B j)) ^ m j := by
  intro M
  let b : Fin k → ℝ := fun j ↦ (m j : ℝ)
  have hb : ∀ j, 0 ≤ b j := fun j ↦ Nat.cast_nonneg (m j)
  have hsum : ∑ j, b j = (M : ℝ) := by simp [b, M, Nat.cast_sum]
  have hN : 0 < ∑ j, b j := by rw [hsum]; exact Nat.cast_pos.mpr hm
  have hmain := norm_trace_interleaved_rpow_le A B hB b hb hN
  dsimp only at hmain
  rw [hsum] at hmain
  have hL : ((List.finRange k).map fun j ↦ B j ^ b j * A j.succ) =
      ((List.finRange k).map fun j ↦ B j ^ m j * A j.succ) := by
    refine List.map_congr_left fun j _ ↦ ?_
    rw [show B j ^ b j = B j ^ m j from CFC.rpow_natCast (B j) (m j) (hB j).nonneg]
  have hR : ∏ j : Fin k, (Matrix.schattenNorm (M : ℝ) (B j)) ^ (b j) =
      ∏ j : Fin k, (Matrix.schattenNorm (M : ℝ) (B j)) ^ m j := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact Real.rpow_natCast _ _
  rwa [hL, hR] at hmain

/-- Common-base integer-power tracial Hölder inequality: when every interleaved positive
semidefinite factor is a power `R ^ m j` with `∑ j, m j = M ≥ 1`, the Schatten product simplifies
to `Re Tr(R ^ M)`. -/
theorem norm_trace_interleaved_pow_same_le {ι : Type*} [Fintype ι] [DecidableEq ι] {k M : ℕ}
    (A : Fin (k + 1) → Matrix ι ι ℂ) (R : Matrix ι ι ℂ) (hR : R.PosSemidef)
    (m : Fin k → ℕ) (hM : 1 ≤ M) (hm : ∑ j, m j = M) :
    ‖(A 0 * ((List.finRange k).map fun j ↦ R ^ m j * A j.succ).prod).trace‖ ≤
      (∏ i : Fin (k + 1), ‖A i‖) * (R ^ M).trace.re := by
  have hm_pos : 0 < ∑ j, m j := by omega
  have h := norm_trace_interleaved_pow_le A (fun _ ↦ R) (fun _ ↦ hR) m hm_pos
  dsimp only at h
  rw [hm] at h
  have hprod : ∏ j : Fin k, (Matrix.schattenNorm (M : ℝ) R) ^ m j = (R ^ M).trace.re := by
    rw [Finset.prod_pow_eq_pow_sum, hm, schattenNorm_natCast_pow_eq_re_trace hR hM]
  rwa [hprod] at h

end TracialHolder

section MomentBounds

variable {n : ℕ}

private theorem exp_neg_real_smul_eq_rpow {H : QubitMat n} (hH : H.IsHermitian) (s : ℝ) :
    (NormedSpace.exp (-H)) ^ s = NormedSpace.exp (-(s : ℂ) • H) := by
  have hP : (NormedSpace.exp (-H)).PosDef := hH.neg.posDef_exp
  rw [Matrix.PosDef.rpow_eq_exp_smul_cfc_log hP s, hH.neg.cfc_log_exp]
  congr 1
  ext a b
  simp [Complex.real_smul]

/-- Exact one-insertion moment bound `‖G_1‖ ≤ 1`. -/
theorem norm_exactMomentOne_le (sys : TwoQubitSystem n) {h β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (Fin n)) :
    ‖exactMomentOne sys h β S‖ ≤ 1 := by
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · have hz : partitionFn sys h 0 = (Fintype.card (Fin n → Bool) : ℂ) := by
      rw [partitionFn_def]
      simp
    have hZ_norm : ‖partitionFn sys h 0‖ = (Fintype.card (Fin n → Bool) : ℝ) := by
      rw [hz, Complex.norm_natCast]
    have htr_le : ‖(pauliZProd S).trace‖ ≤ (Fintype.card (Fin n → Bool) : ℝ) := by
      have h1 := Matrix.norm_trace_le_schattenNorm_one (pauliZProd S)
      have h2 := Matrix.schattenNorm_le_card_rpow_mul_l2_opNorm zero_lt_one (pauliZProd S)
      rw [div_one, Real.rpow_one, norm_pauliZProd, mul_one] at h2
      exact h1.trans h2
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin n → Bool) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [exactMomentOne_def, exactExpectation_def, thermalState_def]
    simp only [Complex.ofReal_zero, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.smul_mul,
      one_mul, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_inv, hZ_norm]
    rw [← div_eq_inv_mul, div_le_one hcard_pos]
    exact htr_le
  · let H := fieldHamiltonian sys h
    let B := NormedSpace.exp (-H)
    have hH : H.IsHermitian := isHermitian_fieldHamiltonian sys h
    have hB : B.PosSemidef := hH.neg.posDef_exp.posSemidef
    have hB_pow : B ^ β = NormedSpace.exp (-(β : ℂ) • H) := exp_neg_real_smul_eq_rpow hH β
    have hmoment : exactMomentOne sys h β S =
        (partitionFn sys h β)⁻¹ * (pauliZProd S * B ^ β).trace := by
      rw [exactMomentOne_def, exactExpectation_def, thermalState_def, hB_pow]
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      rw [Matrix.trace_mul_comm]
    let A : Fin 2 → QubitMat n := ![pauliZProd S, 1]
    let Bs : Fin 1 → QubitMat n := ![B]
    let b : Fin 1 → ℝ := ![β]
    have hBs : ∀ j, (Bs j).PosSemidef := fun j ↦ by fin_cases j; exact hB
    have hb_nonneg : ∀ j, 0 ≤ b j := fun j ↦ by fin_cases j; exact hβ_pos.le
    have hsum : ∑ j, b j = β := by simp [b]
    have hsum_pos : 0 < ∑ j, b j := by rw [hsum]; exact hβ_pos
    have hholder := norm_trace_interleaved_rpow_le A Bs hBs b hb_nonneg hsum_pos
    dsimp only at hholder
    rw [hsum] at hholder
    have hLHS : (A 0 * ((List.finRange 1).map fun j ↦ Bs j ^ b j * A j.succ).prod) =
        pauliZProd S * B ^ β := by
      simp [A, Bs, b, List.finRange_succ]
    have hA_prod : ∏ i : Fin 2, ‖A i‖ ≤ 1 := by
      rw [Fin.prod_univ_two]
      simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, norm_pauliZProd, one_mul]
      exact Matrix.l2_opNorm_one_le
    have hB_schatten : ∏ j : Fin 1, (Matrix.schattenNorm β (Bs j)) ^ (b j) =
        (partitionFn sys h β).re := by
      simp only [Fin.prod_univ_one, Bs, b, Matrix.cons_val_zero]
      have hBβ : (B ^ β).PosSemidef := Matrix.posSemidef_rpow B β
      have hre_nonneg : 0 ≤ RCLike.re ((B ^ β).trace) :=
        (RCLike.le_iff_re_im.mp hBβ.trace_nonneg).1
      rw [Matrix.schattenNorm_eq_re_trace_rpow β B, Matrix.abs_of_posSemidef hB,
        ← Real.rpow_mul hre_nonneg, one_div_mul_cancel hβ_pos.ne', Real.rpow_one,
        hB_pow, partitionFn_def]
      rfl
    rw [hLHS, hB_schatten] at hholder
    have htrace_le : ‖(pauliZProd S * B ^ β).trace‖ ≤ (partitionFn sys h β).re :=
      hholder.trans (mul_le_of_le_one_left (re_partitionFn_pos sys h β).le hA_prod)
    have hZ_pos : 0 < ‖partitionFn sys h β‖ :=
      norm_pos_iff.mpr (partitionFn_ne_zero sys h β)
    rw [hmoment, norm_mul, norm_inv, ← div_eq_inv_mul, div_le_one hZ_pos]
    exact htrace_le.trans (Complex.re_le_norm _)

/-- Exact two-insertion moment bound `‖G_2(t)‖ ≤ 1` for `t ∈ [0, β]`. -/
theorem norm_exactMomentTwo_le (sys : TwoQubitSystem n) {h β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (Fin n)) {t : ℝ} (ht : t ∈ Set.Icc 0 β) :
    ‖exactMomentTwo sys h β S t‖ ≤ 1 := by
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    have hz : partitionFn sys h 0 = (1 : QubitMat n).trace := by
      rw [partitionFn_def]
      simp
    rw [exactMomentTwo_def, exactTwoPoint_eq_inv_trace]
    simp only [Complex.ofReal_zero, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
      sub_zero]
    rw [pauliZProd_mul_self, ← hz, inv_mul_cancel₀ (partitionFn_ne_zero sys h 0), norm_one]
  · let H := fieldHamiltonian sys h
    let B := NormedSpace.exp (-H)
    have hH : H.IsHermitian := isHermitian_fieldHamiltonian sys h
    have hB : B.PosSemidef := hH.neg.posDef_exp.posSemidef
    have hBt : B ^ t = NormedSpace.exp (-(t : ℂ) • H) := exp_neg_real_smul_eq_rpow hH t
    have hBbt : B ^ (β - t) = NormedSpace.exp (-((β - t : ℝ) : ℂ) • H) :=
      exp_neg_real_smul_eq_rpow hH (β - t)
    have hBβ : B ^ β = NormedSpace.exp (-(β : ℂ) • H) := exp_neg_real_smul_eq_rpow hH β
    have hmoment : exactMomentTwo sys h β S t =
        (partitionFn sys h β)⁻¹ * (pauliZProd S * B ^ t * pauliZProd S * B ^ (β - t)).trace := by
      rw [exactMomentTwo_def, exactTwoPoint_eq_inv_trace, hBt, hBbt]
    let A : Fin 3 → QubitMat n := ![pauliZProd S, pauliZProd S, 1]
    let Bs : Fin 2 → QubitMat n := ![B, B]
    let b : Fin 2 → ℝ := ![t, β - t]
    have hBs : ∀ j, (Bs j).PosSemidef := fun j ↦ by fin_cases j <;> exact hB
    have hb_nonneg : ∀ j, 0 ≤ b j := fun j ↦ by
      fin_cases j
      · exact ht.1
      · exact sub_nonneg.mpr ht.2
    have hsum : ∑ j, b j = β := by simp [b]
    have hsum_pos : 0 < ∑ j, b j := by rw [hsum]; exact hβ_pos
    have hholder := norm_trace_interleaved_rpow_le A Bs hBs b hb_nonneg hsum_pos
    dsimp only at hholder
    rw [hsum] at hholder
    have hLHS : (A 0 * ((List.finRange 2).map fun j ↦ Bs j ^ b j * A j.succ).prod) =
        pauliZProd S * B ^ t * pauliZProd S * B ^ (β - t) := by
      simp [A, Bs, b, List.finRange_succ, Matrix.mul_assoc]
    have hA_prod : ∏ i : Fin 3, ‖A i‖ ≤ 1 := by
      rw [Fin.prod_univ_three]
      simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        norm_pauliZProd, one_mul]
      exact Matrix.l2_opNorm_one_le
    have hsch_pow : (Matrix.schattenNorm β B) ^ β = (partitionFn sys h β).re := by
      have hBβ_psd : (B ^ β).PosSemidef := Matrix.posSemidef_rpow B β
      have hre_nonneg : 0 ≤ RCLike.re ((B ^ β).trace) :=
        (RCLike.le_iff_re_im.mp hBβ_psd.trace_nonneg).1
      rw [Matrix.schattenNorm_eq_re_trace_rpow β B, Matrix.abs_of_posSemidef hB,
        ← Real.rpow_mul hre_nonneg, one_div_mul_cancel hβ_pos.ne', Real.rpow_one,
        hBβ, partitionFn_def]
      rfl
    have hsch_pos : 0 < Matrix.schattenNorm β B := by
      by_contra hle
      have hzero : Matrix.schattenNorm β B = 0 :=
        le_antisymm (not_lt.mp hle) (Matrix.schattenNorm_nonneg β B)
      rw [hzero, Real.zero_rpow hβ_pos.ne'] at hsch_pow
      exact (re_partitionFn_pos sys h β).ne hsch_pow
    have hB_schatten : ∏ j : Fin 2, (Matrix.schattenNorm β (Bs j)) ^ (b j) =
        (partitionFn sys h β).re := by
      rw [Fin.prod_univ_two]
      simp only [Bs, b, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← Real.rpow_add hsch_pos, add_sub_cancel, hsch_pow]
    rw [hLHS, hB_schatten] at hholder
    have htrace_le : ‖(pauliZProd S * B ^ t * pauliZProd S * B ^ (β - t)).trace‖ ≤
        (partitionFn sys h β).re :=
      hholder.trans (mul_le_of_le_one_left (re_partitionFn_pos sys h β).le hA_prod)
    have hZ_pos : 0 < ‖partitionFn sys h β‖ :=
      norm_pos_iff.mpr (partitionFn_ne_zero sys h β)
    rw [hmoment, norm_mul, norm_inv, ← div_eq_inv_mul, div_le_one hZ_pos]
    exact htrace_le.trans (Complex.re_le_norm _)

private noncomputable def trotterConjOp (sys : TwoQubitSystem n) (ε h : ℝ) : QubitMat n :=
  trotterHalfStep sys ε * NormedSpace.exp ((ε * h / 2 : ℂ) • totalZ n)

private noncomputable def trotterConjOpInv (sys : TwoQubitSystem n) (ε h : ℝ) : QubitMat n :=
  NormedSpace.exp (-((ε * h / 2 : ℂ) • totalZ n)) * trotterHalfStepInv sys ε

private theorem trotterConjOp_mul_inv (sys : TwoQubitSystem n) (ε h : ℝ) :
    trotterConjOp sys ε h * trotterConjOpInv sys ε h = 1 := by
  rw [trotterConjOp, trotterConjOpInv]
  calc
    trotterHalfStep sys ε * NormedSpace.exp ((ε * h / 2 : ℂ) • totalZ n) *
        (NormedSpace.exp (-((ε * h / 2 : ℂ) • totalZ n)) * trotterHalfStepInv sys ε)
        = trotterHalfStep sys ε *
            (NormedSpace.exp ((ε * h / 2 : ℂ) • totalZ n) *
              NormedSpace.exp (-((ε * h / 2 : ℂ) • totalZ n))) * trotterHalfStepInv sys ε := by
          simp only [mul_assoc]
    _ = trotterHalfStep sys ε * 1 * trotterHalfStepInv sys ε := by
          rw [Matrix.exp_mul_exp_neg]
    _ = 1 := by rw [mul_one, trotterHalfStep_mul_inv]

private theorem trotterConjOpInv_mul (sys : TwoQubitSystem n) (ε h : ℝ) :
    trotterConjOpInv sys ε h * trotterConjOp sys ε h = 1 := by
  rw [trotterConjOp, trotterConjOpInv]
  calc
    NormedSpace.exp (-((ε * h / 2 : ℂ) • totalZ n)) * trotterHalfStepInv sys ε *
        (trotterHalfStep sys ε * NormedSpace.exp ((ε * h / 2 : ℂ) • totalZ n))
        = NormedSpace.exp (-((ε * h / 2 : ℂ) • totalZ n)) *
            (trotterHalfStepInv sys ε * trotterHalfStep sys ε) *
            NormedSpace.exp ((ε * h / 2 : ℂ) • totalZ n) := by
          simp only [mul_assoc]
    _ = NormedSpace.exp (-((ε * h / 2 : ℂ) • totalZ n)) * 1 *
            NormedSpace.exp ((ε * h / 2 : ℂ) • totalZ n) := by
          rw [trotterHalfStepInv_mul]
    _ = 1 := by rw [mul_one, Matrix.exp_neg_mul_exp]

private theorem isHermitian_exp_half_totalZ (n : ℕ) (ε h : ℝ) :
    (NormedSpace.exp ((ε * h / 2 : ℂ) • totalZ n)).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, Complex.star_def,
    show (ε * h / 2 : ℂ) = ((ε * h / 2 : ℝ) : ℂ) from by push_cast; rfl,
    Complex.conj_ofReal, (totalZ_isHermitian n).eq]

private theorem trotterStep_eq_conjOp_mul_conjTranspose (sys : TwoQubitSystem n) (ε h : ℝ) :
    trotterStep sys ε h = trotterConjOp sys ε h * (trotterConjOp sys ε h)ᴴ := by
  let : NormedAlgebra ℚ (QubitMat n) := TauCeti.normedAlgebraRatOfReal
  let D := NormedSpace.exp ((ε * h / 2 : ℂ) • totalZ n)
  have hDD : D * D = fieldStepOp n ε h := by
    dsimp only [D]
    rw [fieldStepOp_def, ← NormedSpace.exp_add_smul]
    congr 2
    ring
  rw [trotterConjOp, Matrix.conjTranspose_mul, (isHermitian_exp_half_totalZ n ε h).eq,
    trotterStep_def]
  calc
    trotterHalfStep sys ε * fieldStepOp n ε h * (trotterHalfStep sys ε)ᴴ
        = trotterHalfStep sys ε * (D * D) * (trotterHalfStep sys ε)ᴴ := by rw [← hDD]
    _ = trotterHalfStep sys ε * D * (D * (trotterHalfStep sys ε)ᴴ) := by
          simp only [mul_assoc]

/-- `trotterStep sys ε h` is positive definite for all `sys`, `ε`, and `h`. -/
theorem posDef_trotterStep (sys : TwoQubitSystem n) (ε h : ℝ) :
    (trotterStep sys ε h).PosDef := by
  rw [trotterStep_eq_conjOp_mul_conjTranspose]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · let y : (Fin n → Bool) → ℂ := (trotterConjOp sys ε h)ᴴ *ᵥ x
    have hy : y ≠ 0 := by
      intro hy0
      apply hx
      have hid : (trotterConjOpInv sys ε h)ᴴ * (trotterConjOp sys ε h)ᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, trotterConjOp_mul_inv, Matrix.conjTranspose_one]
      calc
        x = (1 : QubitMat n) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = ((trotterConjOpInv sys ε h)ᴴ * (trotterConjOp sys ε h)ᴴ) *ᵥ x := by rw [hid]
        _ = (trotterConjOpInv sys ε h)ᴴ *ᵥ y := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hy0, Matrix.mulVec_zero]
    have hdot : star x ⬝ᵥ (trotterConjOp sys ε h * (trotterConjOp sys ε h)ᴴ) *ᵥ x =
        star y ⬝ᵥ y := by
      calc
        star x ⬝ᵥ (trotterConjOp sys ε h * (trotterConjOp sys ε h)ᴴ) *ᵥ x
            = star x ⬝ᵥ trotterConjOp sys ε h *ᵥ y := by rw [Matrix.mulVec_mulVec]
        _ = (star x ᵥ* trotterConjOp sys ε h) ⬝ᵥ y := Matrix.dotProduct_mulVec _ _ _
        _ = star y ⬝ᵥ y := by
              rw [show star y = star x ᵥ* trotterConjOp sys ε h by
                simp only [y, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]
    rw [hdot]
    exact Matrix.dotProduct_star_self_pos_iff.mpr hy

private theorem posDef_conj_gram (sys : TwoQubitSystem n) (ε h : ℝ) :
    ((trotterConjOp sys ε h)ᴴ * trotterConjOp sys ε h).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · let y : (Fin n → Bool) → ℂ := trotterConjOp sys ε h *ᵥ x
    have hy : y ≠ 0 := by
      intro hy0
      apply hx
      calc
        x = (1 : QubitMat n) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (trotterConjOpInv sys ε h * trotterConjOp sys ε h) *ᵥ x := by
              rw [trotterConjOpInv_mul]
        _ = trotterConjOpInv sys ε h *ᵥ y := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hy0, Matrix.mulVec_zero]
    have hdot : star x ⬝ᵥ ((trotterConjOp sys ε h)ᴴ * trotterConjOp sys ε h) *ᵥ x =
        star y ⬝ᵥ y := by
      calc
        star x ⬝ᵥ ((trotterConjOp sys ε h)ᴴ * trotterConjOp sys ε h) *ᵥ x
            = star x ⬝ᵥ (trotterConjOp sys ε h)ᴴ *ᵥ y := by rw [Matrix.mulVec_mulVec]
        _ = (star x ᵥ* (trotterConjOp sys ε h)ᴴ) ⬝ᵥ y := Matrix.dotProduct_mulVec _ _ _
        _ = star y ⬝ᵥ y := by rw [← Matrix.star_mulVec]
    rw [hdot]
    exact Matrix.dotProduct_star_self_pos_iff.mpr hy

private theorem trotterStep_pow_eq_conj (sys : TwoQubitSystem n) (ε h : ℝ) (M : ℕ) :
    let P := trotterConjOp sys ε h
    let Pinv := trotterConjOpInv sys ε h
    let R := Pᴴ * P
    trotterStep sys ε h ^ M = P * R ^ M * Pinv := by
  intro P Pinv R
  induction M with
  | zero =>
    simp only [pow_zero, Matrix.mul_one]
    exact (trotterConjOp_mul_inv sys ε h).symm
  | succ m ih =>
    have h1 : trotterStep sys ε h = P * R * Pinv := by
      rw [trotterStep_eq_conjOp_mul_conjTranspose]
      calc
        P * Pᴴ = P * Pᴴ * (P * Pinv) := by rw [trotterConjOp_mul_inv, mul_one]
        _ = P * (Pᴴ * P) * Pinv := by simp only [mul_assoc]
    rw [pow_succ', ih, h1]
    calc
      (P * R * Pinv) * (P * R ^ m * Pinv)
          = P * R * (Pinv * P) * R ^ m * Pinv := by simp only [mul_assoc]
      _ = P * R * 1 * R ^ m * Pinv := by rw [trotterConjOpInv_mul]
      _ = P * (R * R ^ m) * Pinv := by simp only [mul_one, mul_assoc]
      _ = P * R ^ (m + 1) * Pinv := by rw [← pow_succ']

private theorem conjPauliZProd_eq_conj (sys : TwoQubitSystem n) (S : Finset (Fin n)) (ε h : ℝ) :
    conjPauliZProd sys S ε = trotterConjOp sys ε h * pauliZProd S * trotterConjOpInv sys ε h := by
  have hcomm : Commute (NormedSpace.exp ((ε * h / 2 : ℂ) • totalZ n)) (pauliZProd S) :=
    ((commute_totalZ_pauliZProd S).smul_left _).exp_left
  rw [conjPauliZProd_def, trotterConjOp, trotterConjOpInv]
  calc
    trotterHalfStep sys ε * pauliZProd S * trotterHalfStepInv sys ε
        = trotterHalfStep sys ε *
            (pauliZProd S * (NormedSpace.exp ((ε * h / 2 : ℂ) • totalZ n) *
              NormedSpace.exp (-((ε * h / 2 : ℂ) • totalZ n)))) * trotterHalfStepInv sys ε := by
          rw [Matrix.exp_mul_exp_neg, mul_one]
    _ = trotterHalfStep sys ε *
            (NormedSpace.exp ((ε * h / 2 : ℂ) • totalZ n) * pauliZProd S *
              NormedSpace.exp (-((ε * h / 2 : ℂ) • totalZ n))) * trotterHalfStepInv sys ε := by
          rw [← mul_assoc (pauliZProd S), ← hcomm.eq, mul_assoc]
    _ = trotterHalfStep sys ε * NormedSpace.exp ((ε * h / 2 : ℂ) • totalZ n) * pauliZProd S *
            (NormedSpace.exp (-((ε * h / 2 : ℂ) • totalZ n)) * trotterHalfStepInv sys ε) := by
          simp only [mul_assoc]

private theorem trace_conj_eq {X : QubitMat n} (sys : TwoQubitSystem n) (ε h : ℝ) :
    (trotterConjOp sys ε h * X * trotterConjOpInv sys ε h).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, trotterConjOpInv_mul, Matrix.one_mul]

private theorem re_trace_pow_pos_of_posDef {R : QubitMat n} (hR : R.PosDef) (M : ℕ) :
    0 < (R ^ M).trace.re := by
  let : NormedAlgebra ℚ (QubitMat n) := TauCeti.normedAlgebraRatOfReal
  let K := cfc Real.log R
  have hK : K.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSelfAdjoint]
    exact IsSelfAdjoint.cfc
  have hR_exp : R = NormedSpace.exp K := hR.exp_cfc_log.symm
  have hpow : R ^ M = NormedSpace.exp ((M : ℝ) • K) := by
    rw [hR_exp, ← NormedSpace.exp_nsmul, Nat.cast_smul_eq_nsmul]
  rw [hpow]
  exact Matrix.re_trace_exp_pos (hK.smul (IsSelfAdjoint.all (M : ℝ)))

/-- For every `sys`, `ε`, `h`, and `M`, `(trotterStep sys ε h ^ M).trace.re > 0`. -/
theorem re_trace_trotterStep_pow_pos (sys : TwoQubitSystem n) (ε h : ℝ) (M : ℕ) :
    0 < (trotterStep sys ε h ^ M).trace.re := by
  rw [trotterStep_pow_eq_conj, trace_conj_eq]
  exact re_trace_pow_pos_of_posDef (posDef_conj_gram sys ε h) M

/-- For every `sys`, `ε`, `h`, and `M`, `(trotterStep sys ε h ^ M).trace ≠ 0`. -/
theorem trace_trotterStep_pow_ne_zero (sys : TwoQubitSystem n) (ε h : ℝ) (M : ℕ) :
    (trotterStep sys ε h ^ M).trace ≠ 0 :=
  fun hz ↦ (re_trace_trotterStep_pow_pos sys ε h M).ne' (by simp [hz])

/-- Trotterized one-insertion moment bound `‖G_{1,ε}‖ ≤ 1`. -/
theorem norm_trotterMomentOne_le (sys : TwoQubitSystem n) (S : Finset (Fin n)) (ε h : ℝ)
    {M : ℕ} (hM : 1 ≤ M) :
    ‖trotterMomentOne sys S ε h M‖ ≤ 1 := by
  let P := trotterConjOp sys ε h
  let Pinv := trotterConjOpInv sys ε h
  let R := Pᴴ * P
  have hR_def : R.PosDef := posDef_conj_gram sys ε h
  have hR : R.PosSemidef := hR_def.posSemidef
  have hnum : (conjPauliZProd sys S ε * trotterStep sys ε h ^ M).trace =
      (pauliZProd S * R ^ M).trace := by
    rw [conjPauliZProd_eq_conj sys S ε h, trotterStep_pow_eq_conj sys ε h M]
    have hassoc : (P * pauliZProd S * Pinv) * (P * R ^ M * Pinv) =
        P * (pauliZProd S * R ^ M) * Pinv := by
      calc
        (P * pauliZProd S * Pinv) * (P * R ^ M * Pinv)
            = P * pauliZProd S * (Pinv * P) * R ^ M * Pinv := by simp only [mul_assoc]
        _ = P * (pauliZProd S * R ^ M) * Pinv := by
              rw [trotterConjOpInv_mul, mul_one]; simp only [mul_assoc]
    rw [hassoc, trace_conj_eq]
  have hden : (trotterStep sys ε h ^ M).trace = (R ^ M).trace := by
    rw [trotterStep_pow_eq_conj sys ε h M, trace_conj_eq]
  let A : Fin 2 → QubitMat n := ![pauliZProd S, 1]
  let m : Fin 1 → ℕ := ![M]
  have hholder := norm_trace_interleaved_pow_same_le A R hR m hM (by simp [m])
  have hLHS : (A 0 * ((List.finRange 1).map fun j ↦ R ^ m j * A j.succ).prod) =
      pauliZProd S * R ^ M := by
    simp [A, m, List.finRange_succ]
  have hA_prod : ∏ i : Fin 2, ‖A i‖ ≤ 1 := by
    rw [Fin.prod_univ_two]
    simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, norm_pauliZProd, one_mul]
    exact Matrix.l2_opNorm_one_le
  rw [hLHS] at hholder
  have hre_pos : 0 < (R ^ M).trace.re := re_trace_pow_pos_of_posDef hR_def M
  have hnum_le : ‖(pauliZProd S * R ^ M).trace‖ ≤ (R ^ M).trace.re :=
    hholder.trans (mul_le_of_le_one_left hre_pos.le hA_prod)
  have hden_pos : 0 < ‖(R ^ M).trace‖ :=
    norm_pos_iff.mpr fun hz ↦ hre_pos.ne' (by simp [hz])
  rw [trotterMomentOne_def, hnum, hden, norm_div, div_le_one hden_pos]
  exact hnum_le.trans (Complex.re_le_norm _)

/-- Trotterized two-insertion moment bound `‖G_{2,ε}(k)‖ ≤ 1`. -/
theorem norm_trotterMomentTwo_le (sys : TwoQubitSystem n) (S : Finset (Fin n)) (ε h : ℝ)
    {M k : ℕ} (hM : 1 ≤ M) (hk : k ≤ M) :
    ‖trotterMomentTwo sys S ε h M k‖ ≤ 1 := by
  let P := trotterConjOp sys ε h
  let Pinv := trotterConjOpInv sys ε h
  let R := Pᴴ * P
  have hR_def : R.PosDef := posDef_conj_gram sys ε h
  have hR : R.PosSemidef := hR_def.posSemidef
  have hnum : (conjPauliZProd sys S ε * trotterStep sys ε h ^ k * conjPauliZProd sys S ε *
      trotterStep sys ε h ^ (M - k)).trace =
      (pauliZProd S * R ^ k * pauliZProd S * R ^ (M - k)).trace := by
    rw [conjPauliZProd_eq_conj sys S ε h, trotterStep_pow_eq_conj sys ε h k,
      trotterStep_pow_eq_conj sys ε h (M - k)]
    have hassoc : (P * pauliZProd S * Pinv) * (P * R ^ k * Pinv) * (P * pauliZProd S * Pinv) *
        (P * R ^ (M - k) * Pinv) =
        P * (pauliZProd S * R ^ k * pauliZProd S * R ^ (M - k)) * Pinv := by
      calc
        (P * pauliZProd S * Pinv) * (P * R ^ k * Pinv) * (P * pauliZProd S * Pinv) *
            (P * R ^ (M - k) * Pinv)
            = P * pauliZProd S * (Pinv * P) * R ^ k * (Pinv * P) * pauliZProd S *
                (Pinv * P) * R ^ (M - k) * Pinv := by simp only [mul_assoc]
        _ = P * (pauliZProd S * R ^ k * pauliZProd S * R ^ (M - k)) * Pinv := by
              rw [trotterConjOpInv_mul, mul_one, mul_one, mul_one]; simp only [mul_assoc]
    rw [hassoc, trace_conj_eq]
  have hden : (trotterStep sys ε h ^ M).trace = (R ^ M).trace := by
    rw [trotterStep_pow_eq_conj sys ε h M, trace_conj_eq]
  let A : Fin 3 → QubitMat n := ![pauliZProd S, pauliZProd S, 1]
  let m : Fin 2 → ℕ := ![k, M - k]
  have hm_sum : ∑ j, m j = M := by
    simp only [m, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Nat.add_sub_cancel' hk
  have hholder := norm_trace_interleaved_pow_same_le A R hR m hM hm_sum
  have hLHS : (A 0 * ((List.finRange 2).map fun j ↦ R ^ m j * A j.succ).prod) =
      pauliZProd S * R ^ k * pauliZProd S * R ^ (M - k) := by
    simp [A, m, List.finRange_succ, Matrix.mul_assoc]
  have hA_prod : ∏ i : Fin 3, ‖A i‖ ≤ 1 := by
    rw [Fin.prod_univ_three]
    simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      norm_pauliZProd, one_mul]
    exact Matrix.l2_opNorm_one_le
  rw [hLHS] at hholder
  have hre_pos : 0 < (R ^ M).trace.re := re_trace_pow_pos_of_posDef hR_def M
  have hnum_le : ‖(pauliZProd S * R ^ k * pauliZProd S * R ^ (M - k)).trace‖ ≤
      (R ^ M).trace.re :=
    hholder.trans (mul_le_of_le_one_left hre_pos.le hA_prod)
  have hden_pos : 0 < ‖(R ^ M).trace‖ :=
    norm_pos_iff.mpr fun hz ↦ hre_pos.ne' (by simp [hz])
  rw [trotterMomentTwo_def, hnum, hden, norm_div, div_le_one hden_pos]
  exact hnum_le.trans (Complex.re_le_norm _)

/-- Exact connected two-point correlator bound `‖f_S(t)‖ ≤ 2` for `t ∈ [0, β]`. -/
theorem norm_exactCorr_le (sys : TwoQubitSystem n) {h β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (Fin n)) {t : ℝ} (ht : t ∈ Set.Icc 0 β) :
    ‖exactCorr sys h β S t‖ ≤ 2 := by
  rw [exactCorr_eq_momentSub]
  have h1 := norm_exactMomentOne_le sys (h := h) hβ S
  have h2 := norm_exactMomentTwo_le sys (h := h) hβ S ht
  calc
    ‖exactMomentTwo sys h β S t - (exactMomentOne sys h β S) ^ 2‖
        ≤ ‖exactMomentTwo sys h β S t‖ + ‖(exactMomentOne sys h β S) ^ 2‖ := norm_sub_le _ _
    _ = ‖exactMomentTwo sys h β S t‖ + ‖exactMomentOne sys h β S‖ ^ 2 := by rw [norm_pow]
    _ ≤ 1 + 1 ^ 2 := add_le_add h2 (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    _ = 2 := by norm_num

/-- Trotterized connected two-point correlator bound `‖f_{S,ε}(k)‖ ≤ 2` for `1 ≤ k ≤ M - 1`. -/
theorem norm_trotterCorr_le (sys : TwoQubitSystem n) (S : Finset (Fin n)) (ε h : ℝ)
    {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M - 1) :
    ‖trotterCorr sys S ε h M k‖ ≤ 2 := by
  have hM1 : 1 ≤ M := by omega
  have hk_le : k ≤ M := by omega
  rw [trotterCorr_eq_momentSub hk1 hkM]
  have h1 := norm_trotterMomentOne_le sys S ε h hM1
  have h2 := norm_trotterMomentTwo_le sys S ε h hM1 hk_le
  calc
    ‖trotterMomentTwo sys S ε h M k - (trotterMomentOne sys S ε h M) ^ 2‖
        ≤ ‖trotterMomentTwo sys S ε h M k‖ + ‖(trotterMomentOne sys S ε h M) ^ 2‖ :=
          norm_sub_le _ _
    _ = ‖trotterMomentTwo sys S ε h M k‖ + ‖trotterMomentOne sys S ε h M‖ ^ 2 := by rw [norm_pow]
    _ ≤ 1 + 1 ^ 2 := add_le_add h2 (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    _ = 2 := by norm_num

end MomentBounds

end Papers.arxiv_2607_10765
