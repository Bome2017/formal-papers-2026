module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jang Soo Kim, Victor Reiner, and
Laura Schoenzeit, "Note on adjacency spectra for twice punctured hypercubes",
arXiv:2608.27887 (v1), https://arxiv.org/abs/2608.27887v1. Original paper copyright (c) 2026
Jang Soo Kim, Victor Reiner, and Laura Schoenzeit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/
public import PaperLib.Combinatorics.Krawtchouk.Basic
public import PaperLib.LinearAlgebra.Matrix.KacMatrix
public import Mathlib.Basic.Real.Sign

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Kac Characteristic Polynomials, Dodgson Condensation, and Sign Alternation

This module formalizes Section 4 and Remarks 8–9
of Jang Soo Kim, Victor Reiner, and Laura Schoenzeit, *Note on adjacency spectra for twice
punctured hypercubes* (`arXiv:2608.27887v1`): the sign alternation $\mathrm{sign}(M(x_m)) = (-1)^m$
for $0 \le m < n / 2$, the Krawtchouk identity, and the signed injective word proof.

## Main declarations (all in `namespace Papers.arxiv_2608_27887`)
- **Kac eigenvalues, $K, L, M, L_k$, and Dodgson condensation**: `kacRoot`, `kacRoot_sub`,
  `kacCharpoly`, `puncturedKacCharpoly`, `twicePuncturedKacCharpoly`, `leadingKacCharpoly`,
  `leadingKacCharpoly_self`, `leadingKacCharpoly_succ_self`,
  `kacCharpoly_mul_twicePuncturedKacCharpoly`,
  `derivative_kacCharpoly_mul_twicePuncturedKacCharpoly`,
  `eval_derivative_kacCharpoly_mul_twicePuncturedKacCharpoly`,
  `sign_eval_derivative_kacCharpoly_mul_twicePuncturedKacCharpoly`,
  `eval_derivative_kacCharpoly_kacRoot`, `sign_eval_derivative_kacCharpoly_kacRoot`.
- **Evaluations, finite difference, parity, and sign alternation**:
  `leadingKacCharpoly_add_two`, `leadingKacCharpoly_succ`, `eval_leadingKacCharpoly_kacRoot`,
  `eval_puncturedKacCharpoly_kacRoot`, `sign_eval_puncturedKacCharpoly_kacRoot`,
  `puncturedKacCharpoly_comp_add_shift`, `eval_derivative_puncturedKacCharpoly_add_succ`,
  `leadingKacCharpoly_comp_neg_X`, `puncturedKacCharpoly_comp_neg_X`,
  `twicePuncturedKacCharpoly_comp_neg_X`, `eval_derivative_puncturedKacCharpoly_kacRoot`,
  `sign_eval_derivative_puncturedKacCharpoly_kacRoot`,
  `sign_eval_twicePuncturedKacCharpoly_kacRoot`,
  `pos_neg_one_pow_mul_eval_twicePuncturedKacCharpoly_kacRoot`.
- **Krawtchouk generating polynomial and signed injective words**: `krawtchoukGenPoly`,
  `krawtchoukVal`, `krawtchoukGenPoly_eq_sum`, `krawtchoukVal_eq_krawtchouk_coeff`,
  `krawtchoukVal_one_half_eq_tauCeti`, `eval_leadingKacCharpoly_kacRoot_eq_krawtchoukVal`,
  `kacLetterSign`, `sum_kacLetterSign`, `kacWordWeight`, `kacSignedWordSum`,
  `kacRoot_mul_kacSignedWordSum`, `kacSignedWordSum_eq_eval_leadingKacCharpoly`,
  `kacSignedWordSum_self`.

## Source correspondence
Corresponds to `hypercube_spectra.tex` (`arXiv:2608.27887v1`):
- Characteristic polynomials (lines 555–559), Section 4 (`\label{sec:ChatGPT-proof}`, lines
  659–727), condensation, and `\label{eq:sign-relations}`: `kacRoot`, `kacCharpoly`,
  `puncturedKacCharpoly`, `twicePuncturedKacCharpoly`, `leadingKacCharpoly`,
  `kacCharpoly_mul_twicePuncturedKacCharpoly`,
  `derivative_kacCharpoly_mul_twicePuncturedKacCharpoly`,
  `eval_derivative_kacCharpoly_mul_twicePuncturedKacCharpoly`,
  `sign_eval_derivative_kacCharpoly_mul_twicePuncturedKacCharpoly`,
  `eval_derivative_kacCharpoly_kacRoot`, `sign_eval_derivative_kacCharpoly_kacRoot`.
- Lemma 5 (`\label{lem:L-at-root-sign-calculations}`, lines 728–778),
  `\label{eq:Laplace-expansion-at-roots}`:
  `leadingKacCharpoly_add_two`, `leadingKacCharpoly_succ`, `eval_leadingKacCharpoly_add_two`,
  `eval_leadingKacCharpoly_succ`, `eval_leadingKacCharpoly_kacRoot`,
  `eval_puncturedKacCharpoly_kacRoot`, `sign_eval_puncturedKacCharpoly_kacRoot`.
- Lemma 6 (`\label{lem:Lprime-at-root-sign-calculations}`, lines 782–831),
  `\label{eq:the-desired-sign-alternation}`:
  `puncturedKacCharpoly_comp_add_shift`, `eval_derivative_puncturedKacCharpoly_add_succ`,
  `leadingKacCharpoly_comp_neg_X`, `puncturedKacCharpoly_comp_neg_X`,
  `twicePuncturedKacCharpoly_comp_neg_X`, `derivative_puncturedKacCharpoly_comp_neg_X`,
  `eval_derivative_puncturedKacCharpoly_kacRoot_sub`,
  `eval_derivative_puncturedKacCharpoly_kacRoot`,
  `sign_eval_derivative_puncturedKacCharpoly_kacRoot`,
  `sign_eval_twicePuncturedKacCharpoly_kacRoot`,
  `pos_neg_one_pow_mul_eval_twicePuncturedKacCharpoly_kacRoot` (and `_of_lt_half` variants).
- Remarks 8–9 (`\label{eq:general-Krawtchouk-generating-function}`, lines 855–935),
  `\label{eq:rewritten-word-recurrence}`:
  `krawtchoukGenPoly`, `krawtchoukVal`, `krawtchoukGenPoly_eq_sum`,
  `krawtchoukVal_eq_krawtchouk_coeff`, `krawtchoukVal_one_half_eq_tauCeti`,
  `eval_leadingKacCharpoly_kacRoot_eq_krawtchoukVal`, `kacLetterSign`, `sum_kacLetterSign`,
  `kacWordWeight`, `kacSignedWordSum`, `kacRoot_mul_kacSignedWordSum`,
  `kacSignedWordSum_eq_eval_leadingKacCharpoly`, `kacSignedWordSum_self`.

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2608_27887
open Finset Matrix Polynomial
/-! ### 1. Private Arithmetic, Sign, and Product-Derivative Helpers -/
section PrivateHelpers
private lemma real_sign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb,
      Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]; norm_num
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb,
      Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]; norm_num
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb,
      Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]; norm_num
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb)]; norm_num
private lemma real_sign_neg_one_pow (m : ℕ) : Real.sign ((-1 : ℝ) ^ m) = (-1 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, real_sign_mul, ih, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0), ← pow_succ]
private lemma real_sign_neg_one_pow_mul_pos {r : ℝ} (m : ℕ) (hr : 0 < r) :
    Real.sign ((-1 : ℝ) ^ m * r) = (-1 : ℝ) ^ m := by
  rw [real_sign_mul, real_sign_neg_one_pow, Real.sign_of_pos hr, mul_one]
private lemma neg_one_pow_mul_self_real (m : ℕ) : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
private lemma prod_fin_succ_eq_factorial (m : ℕ) :
    (∏ k : Fin m, (((k : ℕ) + 1 : ℕ) : ℝ)) = (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ]; push_cast; ring
private lemma prod_fin_sub_eq_factorial (m : ℕ) :
    (∏ k : Fin m, ((m - (k : ℕ) : ℕ) : ℝ)) = (m.factorial : ℝ) := by
  rw [← Equiv.prod_comp Fin.revPerm, ← prod_fin_succ_eq_factorial]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  congr 1; simp only [Fin.revPerm_apply, Fin.val_rev]; omega
private lemma prod_Ico_sub_eq_neg_one_pow_factorial {N m : ℕ} (hm : m < N) :
    (∏ j ∈ Finset.Ico (m + 1) N, ((m : ℝ) - (j : ℝ))) =
      (-1 : ℝ) ^ (N - 1 - m) * ((N - 1 - m).factorial : ℝ) := by
  have hbij : (∏ j ∈ Finset.Ico (m + 1) N, ((m : ℝ) - (j : ℝ))) =
      ∏ k ∈ Finset.range (N - 1 - m), (-(((k + 1 : ℕ) : ℝ))) := by
    refine Finset.prod_bij (fun j _ ↦ j - (m + 1)) ?_ ?_ ?_ ?_
    · intro j hj; have hj' := Finset.mem_Ico.mp hj; exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      have h₁ := (Finset.mem_Ico.mp hj₁).1; have h₂ := (Finset.mem_Ico.mp hj₂).1; omega
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      exact ⟨m + 1 + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      have hj' := (Finset.mem_Ico.mp hj).1; have hnat : j - (m + 1) + 1 = j - m := by omega
      rw [hnat, Nat.cast_sub (by omega), neg_sub]
  have hneg : (∏ k ∈ Finset.range (N - 1 - m), (-(((k + 1 : ℕ) : ℝ)))) =
      (∏ _k ∈ Finset.range (N - 1 - m), (-1 : ℝ)) *
        ∏ k ∈ Finset.range (N - 1 - m), ((k + 1 : ℕ) : ℝ) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [hbij, hneg, Finset.prod_const, Finset.card_range,
    ← Fin.prod_univ_eq_prod_range (fun k ↦ ((k + 1 : ℕ) : ℝ)), prod_fin_succ_eq_factorial]
private lemma prod_range_erase_sub {N m : ℕ} (hm : m < N) :
    (∏ j ∈ (Finset.range N).erase m, ((m : ℝ) - (j : ℝ))) =
      (-1 : ℝ) ^ (N - 1 - m) * (m.factorial : ℝ) * ((N - 1 - m).factorial : ℝ) := by
  have hunion : (Finset.range N).erase m = Finset.range m ∪ Finset.Ico (m + 1) N := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range m) (Finset.Ico (m + 1) N) := by
    rw [Finset.disjoint_left]; intro j hj₁ hj₂
    have h₁ := Finset.mem_range.mp hj₁; have h₂ := (Finset.mem_Ico.mp hj₂).1; omega
  have hleft : (∏ j ∈ Finset.range m, ((m : ℝ) - (j : ℝ))) = (m.factorial : ℝ) := by
    rw [← Fin.prod_univ_eq_prod_range (fun j ↦ (m : ℝ) - (j : ℝ)) m, ← prod_fin_sub_eq_factorial]
    exact Finset.prod_congr rfl fun k _ ↦ (Nat.cast_sub k.isLt.le).symm
  rw [hunion, Finset.prod_union hdisj, hleft, prod_Ico_sub_eq_neg_one_pow_factorial hm]; ring
private lemma eval_derivative_prod_range_sub_C {N m : ℕ} (f : ℕ → ℝ) (hm : m < N) :
    (∏ j ∈ Finset.range N, (X - C (f j))).derivative.eval (f m) =
      ∏ j ∈ (Finset.range N).erase m, (f m - f j) := by
  rw [Polynomial.derivative_prod_finset]
  change (evalRingHom (f m)) _ = _; rw [map_sum, Finset.sum_eq_single m]
  · change Polynomial.eval (f m) _ = _
    rw [derivative_X_sub_C, mul_one, Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp
  · intro i _ him; change Polynomial.eval (f m) _ = 0
    rw [derivative_X_sub_C, mul_one, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨him.symm, Finset.mem_range.mpr hm⟩) (by simp)
  · intro hmem; exact absurd (Finset.mem_range.mpr hm) hmem
private lemma card_filter_val_lt {n m : ℕ} (hm : m ≤ n) :
    #(Finset.univ.filter fun a : Fin n ↦ (a : ℕ) < m) = m := by
  have hmap : (Finset.univ.filter fun a : Fin n ↦ (a : ℕ) < m).map Fin.valEmbedding =
      Finset.range m := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx hm⟩, hx, rfl⟩⟩
  rw [← Finset.card_map Fin.valEmbedding, hmap, Finset.card_range]
private lemma card_filter_not_val_lt {n m : ℕ} (hm : m ≤ n) :
    #(Finset.univ.filter fun a : Fin n ↦ ¬(a : ℕ) < m) = n - m := by
  have hsdiff : (Finset.univ.filter fun a : Fin n ↦ ¬(a : ℕ) < m) =
      Finset.univ \ (Finset.univ.filter fun a : Fin n ↦ (a : ℕ) < m) := by ext a; simp
  rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, card_filter_val_lt hm]
private lemma lt_of_lt_half_real {n m : ℕ} (hm : (m : ℝ) < (n : ℝ) / 2) : 2 * m < n := by
  have h2 : ((2 * m : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
  exact Nat.cast_lt.mp h2
private lemma neg_two_pow_mul_neg_one_pow {n r k : ℕ} (h : n + r = 2 * r + k) :
    (-2 : ℝ) ^ n * (-1 : ℝ) ^ r = (-1 : ℝ) ^ k * (2 : ℝ) ^ n := by
  have hneg2 : (-2 : ℝ) ^ n = (-1 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; congr 1; ring
  have hs : (-1 : ℝ) ^ n * (-1 : ℝ) ^ r = (-1 : ℝ) ^ k := by
    rw [← pow_add, h, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hneg2, mul_right_comm, hs]
end PrivateHelpers

/-! ### 2. Kac Eigenvalues, Characteristic Polynomials $K, L, M, L_k$, and Dodgson Condensation -/
section CharpolysAndCondensation
/-- The `m`-th Kac eigenvalue $x_m = n - 2m \in \mathbb{R}$. -/
def kacRoot (n m : ℕ) : ℝ := (n : ℝ) - 2 * (m : ℝ)
theorem kacRoot_def (n m : ℕ) : kacRoot n m = (n : ℝ) - 2 * (m : ℝ) := rfl
@[simp, grind =] theorem kacRoot_eq (n m : ℕ) : kacRoot n m = (n : ℝ) - 2 * (m : ℝ) := rfl
/-- Reflection symmetry $x_{n - m} = -x_m$ of Kac eigenvalues for $m \le n$. -/
theorem kacRoot_sub {n m : ℕ} (hm : m ≤ n) : kacRoot n (n - m) = -kacRoot n m := by
  simp only [kacRoot_eq, Nat.cast_sub hm]; ring
/-- Characteristic polynomial $K(X) \in \mathbb{R}[X]$ of `Matrix.kacMatrixTranspose ℝ n`. -/
noncomputable def kacCharpoly (n : ℕ) : ℝ[X] := (kacMatrixTranspose ℝ n).charpoly
theorem kacCharpoly_def (n : ℕ) : kacCharpoly n = (kacMatrixTranspose ℝ n).charpoly := rfl
/-- Characteristic polynomial $L(X) \in \mathbb{R}[X]$ of `Matrix.trailingKacSubmatrix ℝ n`. -/
noncomputable def puncturedKacCharpoly (n : ℕ) : ℝ[X] := (trailingKacSubmatrix ℝ n).charpoly
theorem puncturedKacCharpoly_def (n : ℕ) :
    puncturedKacCharpoly n = (trailingKacSubmatrix ℝ n).charpoly := rfl
/-- Characteristic polynomial $M(X) \in \mathbb{R}[X]$ of `Matrix.interiorKacSubmatrix ℝ n`. -/
noncomputable def twicePuncturedKacCharpoly (n : ℕ) : ℝ[X] := (interiorKacSubmatrix ℝ n).charpoly
theorem twicePuncturedKacCharpoly_def (n : ℕ) :
    twicePuncturedKacCharpoly n = (interiorKacSubmatrix ℝ n).charpoly := rfl
/-- Characteristic polynomial $L_k(X) \in \mathbb{R}[X]$ of `Matrix.leadingKacSubmatrix ℝ n k`. -/
noncomputable def leadingKacCharpoly (n k : ℕ) : ℝ[X] := (leadingKacSubmatrix ℝ n k).charpoly
theorem leadingKacCharpoly_def (n k : ℕ) :
    leadingKacCharpoly n k = (leadingKacSubmatrix ℝ n k).charpoly := rfl
/-- The `n × n` leading Kac characteristic polynomial $L_n(X)$ equals $L(X)$. -/
theorem leadingKacCharpoly_self (n : ℕ) : leadingKacCharpoly n n = puncturedKacCharpoly n := by
  rw [leadingKacCharpoly_def, puncturedKacCharpoly_def, charpoly_trailingKacSubmatrix]
/-- At full size `k = n + 1`, `leadingKacCharpoly n (n + 1)` equals `kacCharpoly n`. -/
theorem leadingKacCharpoly_succ_self (n : ℕ) : leadingKacCharpoly n (n + 1) = kacCharpoly n := by
  rw [leadingKacCharpoly_def, kacCharpoly_def, leadingKacSubmatrix_succ_self]
/-- `Matrix.kacMatrix ℝ n` and its transpose share the characteristic polynomial `kacCharpoly n`. -/
theorem charpoly_kacMatrix_eq_kacCharpoly (n : ℕ) : (kacMatrix ℝ n).charpoly = kacCharpoly n := by
  rw [kacCharpoly_def, ← transpose_kacMatrix, charpoly_transpose]
/-- Every Kac characteristic polynomial `kacCharpoly n` is monic. -/
theorem monic_kacCharpoly (n : ℕ) : (kacCharpoly n).Monic := Matrix.charpoly_monic _
/-- Every punctured Kac characteristic polynomial `puncturedKacCharpoly n` is monic. -/
theorem monic_puncturedKacCharpoly (n : ℕ) : (puncturedKacCharpoly n).Monic := charpoly_monic _
/-- Every twice-punctured Kac characteristic polynomial `twicePuncturedKacCharpoly n` is monic. -/
theorem monic_twicePuncturedKacCharpoly (n : ℕ) : (twicePuncturedKacCharpoly n).Monic :=
  charpoly_monic _
/-- Every leading Kac characteristic polynomial `leadingKacCharpoly n k` is monic. -/
theorem monic_leadingKacCharpoly (n k : ℕ) : (leadingKacCharpoly n k).Monic := charpoly_monic _
@[simp, grind =] theorem natDegree_kacCharpoly (n : ℕ) : (kacCharpoly n).natDegree = n + 1 := by
  rw [kacCharpoly_def, charpoly_natDegree_eq_dim, Fintype.card_fin]
@[simp, grind =] theorem natDegree_puncturedKacCharpoly (n : ℕ) :
    (puncturedKacCharpoly n).natDegree = n := by
  rw [puncturedKacCharpoly_def, charpoly_natDegree_eq_dim, Fintype.card_fin]
@[simp, grind =] theorem natDegree_twicePuncturedKacCharpoly (n : ℕ) :
    (twicePuncturedKacCharpoly n).natDegree = n - 1 := by
  rw [twicePuncturedKacCharpoly_def, charpoly_natDegree_eq_dim, Fintype.card_fin]
@[simp, grind =] theorem natDegree_leadingKacCharpoly (n k : ℕ) :
    (leadingKacCharpoly n k).natDegree = k := by
  rw [leadingKacCharpoly_def, charpoly_natDegree_eq_dim, Fintype.card_fin]
/-- Factorization of `kacCharpoly n` over `Fin (n + 1)` into linear factors. -/
theorem kacCharpoly_eq_prod (n : ℕ) : kacCharpoly n = ∏ m : Fin (n + 1), (X - C (kacRoot n m)) := by
  rw [kacCharpoly_def, charpoly_kacMatrixTranspose]; rfl
/-- Factorization of `kacCharpoly n` over `Finset.range (n + 1)`. -/
theorem kacCharpoly_eq_prod_range (n : ℕ) :
    kacCharpoly n = ∏ m ∈ Finset.range (n + 1), (X - C (kacRoot n m)) := by
  rw [kacCharpoly_eq_prod]; exact Fin.prod_univ_eq_prod_range (fun m ↦ X - C (kacRoot n m)) (n + 1)
/-- Every `kacRoot n m` with `m ≤ n` is a root of `kacCharpoly n`. -/
theorem eval_kacCharpoly_kacRoot {n m : ℕ} (hm : m ≤ n) :
    (kacCharpoly n).eval (kacRoot n m) = 0 := by
  rw [kacCharpoly_eq_prod_range, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) (by simp)
private lemma isTridiagonal_charmatrix {R : Type*} [CommRing R] {m : ℕ}
    {B : Matrix (Fin m) (Fin m) R} (hB : B.IsTridiagonal) : (charmatrix B).IsTridiagonal := by
  rw [isTridiagonal_iff]; intro i j hij
  have hne : i ≠ j := by rintro rfl; omega
  rw [charmatrix_apply_ne _ _ _ hne, hB i j hij, map_zero, neg_zero]
private lemma submatrix_charmatrix {R : Type*} [CommRing R] {m k : ℕ}
    (B : Matrix (Fin m) (Fin m) R) {f : Fin k → Fin m} (hf : Function.Injective f) :
    (charmatrix B).submatrix f f = charmatrix (B.submatrix f f) := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp [charmatrix_apply_eq]
  · rw [submatrix_apply, charmatrix_apply_ne _ _ _ (hf.ne hij), charmatrix_apply_ne _ _ _ hij,
      submatrix_apply]
/-- **Dodgson condensation identity for Kac characteristic polynomials.** For `1 ≤ n`,
$K(X) M(X) = L(X)^2 - (n!)^2$. -/
theorem kacCharpoly_mul_twicePuncturedKacCharpoly {n : ℕ} (hn : 1 ≤ n) :
    kacCharpoly n * twicePuncturedKacCharpoly n =
      puncturedKacCharpoly n ^ 2 - C ((n.factorial : ℝ) ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set B := kacMatrixTranspose ℝ (m + 1)
  have hdj := (isTridiagonal_charmatrix
    (isTridiagonal_kacMatrixTranspose (R := ℝ) (m + 1))).det_interiorCore_mul_det
  have hcore : Matrix.interiorCore (charmatrix B) =
      charmatrix (interiorKacSubmatrix ℝ (m + 1)) := by
    rw [← interiorCore_kacMatrixTranspose]
    exact submatrix_charmatrix B (fun _ _ h ↦ Fin.castSucc_inj.mp (Fin.succ_inj.mp h))
  have hlast : (charmatrix B).submatrix (Fin.last (m + 1)).succAbove
      (Fin.last (m + 1)).succAbove = charmatrix (leadingKacSubmatrix ℝ (m + 1) (m + 1)) := by
    have hfn : (Fin.last (m + 1)).succAbove = Fin.castLE (Nat.le_succ (m + 1)) := by
      ext i; simp [Fin.succAbove_last]
    rw [hfn, submatrix_charmatrix _ (Fin.castLE_injective _), submatrix_castLE_kacMatrixTranspose]
  have hzero : (charmatrix B).submatrix (0 : Fin (m + 2)).succAbove
      (0 : Fin (m + 2)).succAbove = charmatrix (trailingKacSubmatrix ℝ (m + 1)) := by
    have hfn : (0 : Fin (m + 2)).succAbove = Fin.succ := funext Fin.zero_succAbove
    rw [hfn, submatrix_charmatrix _ (Fin.succ_injective _), ← trailingKacSubmatrix_def]
  have hprod : (∏ k : Fin (m + 1), charmatrix B k.castSucc k.succ) *
      (∏ k : Fin (m + 1), charmatrix B k.succ k.castSucc) = C (((m + 1).factorial : ℝ) ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    have hpair : (∏ k : Fin (m + 1),
        charmatrix B k.castSucc k.succ * charmatrix B k.succ k.castSucc) =
        ∏ k : Fin (m + 1), C (((m + 1 - (k : ℕ) : ℕ) : ℝ) * (((k : ℕ) + 1 : ℕ) : ℝ)) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hne1 : k.castSucc ≠ k.succ := fun h ↦ by have hv := congrArg Fin.val h; simp at hv
      rw [charmatrix_apply_ne _ _ _ hne1, charmatrix_apply_ne _ _ _ hne1.symm]
      dsimp only [B]; rw [kacMatrixTranspose_apply, kacMatrixTranspose_apply]
      simp only [Fin.val_castSucc, Fin.val_succ, ↓reduceIte]
      have hne2 : ¬(k : ℕ) + 1 + 1 = (k : ℕ) := by omega
      simp only [hne2, ↓reduceIte, neg_mul_neg, ← map_mul]
    rw [hpair, ← map_prod, Finset.prod_mul_distrib, prod_fin_sub_eq_factorial,
      prod_fin_succ_eq_factorial, sq]
  change (Matrix.interiorCore (charmatrix B)).det * (charmatrix B).det = _ at hdj
  rw [hcore, hlast, hzero, hprod] at hdj
  change twicePuncturedKacCharpoly (m + 1) * kacCharpoly (m + 1) =
    (leadingKacSubmatrix ℝ (m + 1) (m + 1)).charpoly * puncturedKacCharpoly (m + 1) -
      C (((m + 1).factorial : ℝ) ^ 2) at hdj
  rw [← charpoly_trailingKacSubmatrix, ← puncturedKacCharpoly_def, ← sq, mul_comm] at hdj
  exact hdj
/-- Differentiated Dodgson identity: for `1 ≤ n`, $K'(X) M(X) + K(X) M'(X) = 2 L(X) L'(X)$. -/
theorem derivative_kacCharpoly_mul_twicePuncturedKacCharpoly {n : ℕ} (hn : 1 ≤ n) :
    (kacCharpoly n).derivative * twicePuncturedKacCharpoly n +
        kacCharpoly n * (twicePuncturedKacCharpoly n).derivative =
      2 * puncturedKacCharpoly n * (puncturedKacCharpoly n).derivative := by
  have hd := congrArg Polynomial.derivative (kacCharpoly_mul_twicePuncturedKacCharpoly hn)
  rw [derivative_mul, derivative_sub, derivative_pow, derivative_C, sub_zero] at hd
  rw [hd]; simp only [Nat.cast_ofNat, C_ofNat, Nat.add_one_sub_one, pow_one]
/-- Evaluating at $x_m$ (`1 ≤ n`, `m ≤ n`) gives $K'(x_m) M(x_m) = 2 L(x_m) L'(x_m)$. -/
theorem eval_derivative_kacCharpoly_mul_twicePuncturedKacCharpoly {n m : ℕ}
    (hn : 1 ≤ n) (hm : m ≤ n) :
    (kacCharpoly n).derivative.eval (kacRoot n m) *
        (twicePuncturedKacCharpoly n).eval (kacRoot n m) =
      2 * (puncturedKacCharpoly n).eval (kacRoot n m) *
        (puncturedKacCharpoly n).derivative.eval (kacRoot n m) := by
  have he := congrArg (Polynomial.eval (kacRoot n m))
    (derivative_kacCharpoly_mul_twicePuncturedKacCharpoly hn)
  simp only [eval_add, eval_mul, eval_ofNat] at he
  rw [eval_kacCharpoly_kacRoot hm, zero_mul, add_zero] at he; exact he
/-- Sign relation $\mathrm{sign}\, K'(x_m) \cdot \mathrm{sign}\, M(x_m) =
\mathrm{sign}\, L(x_m) \cdot \mathrm{sign}\, L'(x_m)$ for `1 ≤ n` and `m ≤ n`. -/
theorem sign_eval_derivative_kacCharpoly_mul_twicePuncturedKacCharpoly {n m : ℕ}
    (hn : 1 ≤ n) (hm : m ≤ n) :
    Real.sign ((kacCharpoly n).derivative.eval (kacRoot n m)) *
        Real.sign ((twicePuncturedKacCharpoly n).eval (kacRoot n m)) =
      Real.sign ((puncturedKacCharpoly n).eval (kacRoot n m)) *
        Real.sign ((puncturedKacCharpoly n).derivative.eval (kacRoot n m)) := by
  have hs := congrArg Real.sign
    (eval_derivative_kacCharpoly_mul_twicePuncturedKacCharpoly hn hm)
  rw [real_sign_mul, mul_assoc, real_sign_mul, Real.sign_of_pos (by norm_num : (0 : ℝ) < 2),
    one_mul, real_sign_mul] at hs; exact hs
/-- Explicit factorial formula $K'(x_m) = (-1)^m 2^n m! (n - m)!$ for `m ≤ n`. -/
theorem eval_derivative_kacCharpoly_kacRoot {n m : ℕ} (hm : m ≤ n) :
    (kacCharpoly n).derivative.eval (kacRoot n m) =
      (-1 : ℝ) ^ m * (2 : ℝ) ^ n * (m.factorial : ℝ) * ((n - m).factorial : ℝ) := by
  have hlt : m < n + 1 := Nat.lt_succ_of_le hm
  rw [kacCharpoly_eq_prod_range, eval_derivative_prod_range_sub_C (kacRoot n) hlt]
  have hterm : ∀ j ∈ (Finset.range (n + 1)).erase m,
      kacRoot n m - kacRoot n j = (-2 : ℝ) * ((m : ℝ) - (j : ℝ)) := fun j _ ↦ by
    simp only [kacRoot_eq]; ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_range.mpr hlt), Finset.card_range,
    Nat.add_sub_cancel, prod_range_erase_sub hlt, Nat.add_sub_cancel]
  have hpow := neg_two_pow_mul_neg_one_pow (n := n) (r := n - m) (k := m) (by omega)
  linear_combination (m.factorial : ℝ) * ((n - m).factorial : ℝ) * hpow
/-- Alternating sign $\mathrm{sign}\, K'(x_m) = (-1)^m$ at every Kac eigenvalue (`m ≤ n`). -/
theorem sign_eval_derivative_kacCharpoly_kacRoot {n m : ℕ} (hm : m ≤ n) :
    Real.sign ((kacCharpoly n).derivative.eval (kacRoot n m)) = (-1 : ℝ) ^ m := by
  rw [eval_derivative_kacCharpoly_kacRoot hm, mul_assoc ((-1 : ℝ) ^ m), mul_assoc ((-1 : ℝ) ^ m)]
  exact real_sign_neg_one_pow_mul_pos m (by positivity)
end CharpolysAndCondensation

/-! ### 3. Laplace Recurrence and Punctured Kac Evaluations $L_k(x_m)$ and $L(x_m)$ -/
section PuncturedEvaluations
@[simp, grind =] theorem leadingKacCharpoly_zero (n : ℕ) : leadingKacCharpoly n 0 = 1 := by
  rw [leadingKacCharpoly_def, charpoly_leadingKacSubmatrix_zero]
@[simp, grind =] theorem leadingKacCharpoly_one (n : ℕ) : leadingKacCharpoly n 1 = X := by
  rw [leadingKacCharpoly_def, charpoly_leadingKacSubmatrix_one]
/-- Three-term Laplace recurrence $L_{k+2}(X) = X L_{k+1}(X) - (k + 1)(n - k) L_k(X)$. -/
theorem leadingKacCharpoly_add_two (n k : ℕ) :
    leadingKacCharpoly n (k + 2) = X * leadingKacCharpoly n (k + 1) -
      C (((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) * leadingKacCharpoly n k := by
  rw [leadingKacCharpoly_def, charpoly_leadingKacSubmatrix_add_two,
    ← leadingKacCharpoly_def, ← leadingKacCharpoly_def]
/-- Shifted Laplace recurrence $L_{k+1}(X) = X L_k(X) - k(n - k + 1) L_{k-1}(X)$ (`1 ≤ k ≤ n`). -/
theorem leadingKacCharpoly_succ {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    leadingKacCharpoly n (k + 1) = X * leadingKacCharpoly n k -
      C ((k : ℝ) * ((n - k + 1 : ℕ) : ℝ)) * leadingKacCharpoly n (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hsub : n - (j + 1) + 1 = n - j := by omega
  simpa [hsub] using leadingKacCharpoly_add_two n j
/-- Laplace recurrence for `leadingKacCharpoly` evaluated at `kacRoot n m`. -/
theorem eval_leadingKacCharpoly_add_two (n m k : ℕ) :
    (leadingKacCharpoly n (k + 2)).eval (kacRoot n m) =
      kacRoot n m * (leadingKacCharpoly n (k + 1)).eval (kacRoot n m) -
        ((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) * (leadingKacCharpoly n k).eval (kacRoot n m) := by
  rw [leadingKacCharpoly_add_two]; simp [mul_assoc]
/-- Shifted Laplace recurrence for `leadingKacCharpoly` at `kacRoot n m` (`1 ≤ k ≤ n`). -/
theorem eval_leadingKacCharpoly_succ {n m k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (leadingKacCharpoly n (k + 1)).eval (kacRoot n m) =
      kacRoot n m * (leadingKacCharpoly n k).eval (kacRoot n m) -
        (k : ℝ) * ((n - k + 1 : ℕ) : ℝ) * (leadingKacCharpoly n (k - 1)).eval (kacRoot n m) := by
  rw [leadingKacCharpoly_succ hk1 hkn]; simp [mul_assoc]
/-- **Evaluation of $L_k(x_m)$ via Kac eigenpolynomial coefficients.** For `k ≤ n` and `m ≤ n`,
$L_k(x_m) = k! c_{m,k}$ where $(1 - X)^m (1 + X)^{n - m} = \sum_{k=0}^n c_{m,k} X^k$. -/
theorem eval_leadingKacCharpoly_kacRoot {n m k : ℕ} (hk : k ≤ n) (hm : m ≤ n) :
    (leadingKacCharpoly n k).eval (kacRoot n m) =
      (k.factorial : ℝ) * (Polynomial.kacEigenPoly ℝ n m).coeff k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [Polynomial.coeff_kacEigenPoly_one hm]
  | more j ih0 ih1 =>
    have hj1 : j + 1 ≤ n := by omega
    have hj0 : j ≤ n := by omega
    rw [eval_leadingKacCharpoly_add_two, ih1 hj1, ih0 hj0, kacRoot_eq]
    have hrec := Polynomial.coeff_kacEigenPoly_rec (R := ℝ) (n := n) (m := m) (k := j + 1) hj1 hm
    have hsub : n - (j + 1) + 1 = n - j := by omega
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsub] at hrec
    rw [Nat.factorial_succ (j + 1), Nat.factorial_succ j]; push_cast at hrec ⊢
    linear_combination -((j : ℝ) + 1) * (j.factorial : ℝ) * hrec
/-- **Punctured Kac evaluation at Kac eigenvalues.** For `m ≤ n`, $L(x_m) = (-1)^m n!$. -/
theorem eval_puncturedKacCharpoly_kacRoot {n m : ℕ} (hm : m ≤ n) :
    (puncturedKacCharpoly n).eval (kacRoot n m) = (-1 : ℝ) ^ m * (n.factorial : ℝ) := by
  rw [← leadingKacCharpoly_self, eval_leadingKacCharpoly_kacRoot le_rfl hm,
    Polynomial.coeff_kacEigenPoly_self hm, mul_comm]
/-- Sign $\mathrm{sign}\, L(x_m) = (-1)^m$ for `m ≤ n`. -/
theorem sign_eval_puncturedKacCharpoly_kacRoot {n m : ℕ} (hm : m ≤ n) :
    Real.sign ((puncturedKacCharpoly n).eval (kacRoot n m)) = (-1 : ℝ) ^ m := by
  rw [eval_puncturedKacCharpoly_kacRoot hm]
  exact real_sign_neg_one_pow_mul_pos m (Nat.cast_pos.mpr (Nat.factorial_pos n))
end PuncturedEvaluations

/-! ### 4. Finite Difference, Parity, Derivative Formula for $L'(x_m)$, and Sign Alternation -/
section DerivativeAndSignAlternation
private lemma coeff_comp_C_sub_two_X {p : ℝ[X]} {n : ℕ} (hp : p.Monic) (hd : p.natDegree = n)
    (a : ℝ) :
    (p.comp (C a - 2 * X)).natDegree = n ∧ (p.comp (C a - 2 * X)).coeff n = (-2 : ℝ) ^ n := by
  have hlin : (C a - 2 * X : ℝ[X]) = C (-2 : ℝ) * X + C a := by
    ext k; simp [coeff_X, coeff_C]; split_ifs <;> ring
  have hqdeg : (C a - 2 * X : ℝ[X]).natDegree = 1 := by rw [hlin]; compute_degree!
  have hqlc : (C a - 2 * X : ℝ[X]).leadingCoeff = -2 := by
    rw [← coeff_natDegree, hqdeg, hlin]; simp
  have hcdeg : (p.comp (C a - 2 * X)).natDegree = n := by rw [natDegree_comp, hd, hqdeg, mul_one]
  have hlc : (p.comp (C a - 2 * X)).leadingCoeff = (-2 : ℝ) ^ n := by
    rw [leadingCoeff_comp (by rw [hqdeg]; exact one_ne_zero), hp.leadingCoeff, hd, hqlc, one_mul]
  rw [← coeff_natDegree, hcdeg] at hlc
  exact ⟨hcdeg, hlc⟩
/-- **Finite-difference identity for `puncturedKacCharpoly`.** For every `n : ℕ`,
$L(n - 2X) + L(n - 2 - 2X) = 2 (-2)^n \prod_{j=0}^{n-1} (X - j)$. -/
theorem puncturedKacCharpoly_comp_add_shift (n : ℕ) :
    (puncturedKacCharpoly n).comp (C (n : ℝ) - 2 * X) +
        (puncturedKacCharpoly n).comp (C ((n : ℝ) - 2) - 2 * X) =
      C (2 * (-2 : ℝ) ^ n) * ∏ j ∈ Finset.range n, (X - C (j : ℝ)) := by
  obtain ⟨hd₁, hc₁⟩ := coeff_comp_C_sub_two_X (monic_puncturedKacCharpoly n)
    (natDegree_puncturedKacCharpoly n) (n : ℝ)
  obtain ⟨hd₂, hc₂⟩ := coeff_comp_C_sub_two_X (monic_puncturedKacCharpoly n)
    (natDegree_puncturedKacCharpoly n) ((n : ℝ) - 2)
  let P : ℝ[X] := ∏ j ∈ Finset.range n, (X - C (j : ℝ))
  have hPmon : P.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (j : ℝ)
  have hPdeg : P.natDegree = n := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic (s := Finset.range n) (f := fun j : ℕ ↦ X - C (j : ℝ))
      (fun j _ ↦ monic_X_sub_C (j : ℝ))]
    simp_rw [natDegree_X_sub_C]; simp
  set D : ℝ[X] := (puncturedKacCharpoly n).comp (C (n : ℝ) - 2 * X) +
    (puncturedKacCharpoly n).comp (C ((n : ℝ) - 2) - 2 * X) - C (2 * (-2 : ℝ) ^ n) * P
  have hDdeg : D.degree < n := by
    rw [degree_lt_iff_coeff_zero]; intro k hkn
    change ((puncturedKacCharpoly n).comp (C (n : ℝ) - 2 * X) +
      (puncturedKacCharpoly n).comp (C ((n : ℝ) - 2) - 2 * X) -
      C (2 * (-2 : ℝ) ^ n) * P).coeff k = 0
    rw [coeff_sub, coeff_add, coeff_C_mul]
    rcases eq_or_lt_of_le hkn with hkeq | hlt
    · subst k
      have hkP : P.coeff n = 1 := by
        have hlc := hPmon.leadingCoeff; rw [← coeff_natDegree, hPdeg] at hlc; exact hlc
      rw [hc₁, hc₂, hkP]; ring
    · rw [coeff_eq_zero_of_natDegree_lt (hd₁.trans_lt hlt),
        coeff_eq_zero_of_natDegree_lt (hd₂.trans_lt hlt),
        coeff_eq_zero_of_natDegree_lt (hPdeg.trans_lt hlt)]; ring
  have hDeval : ∀ i : Fin n, D.eval ((i : ℕ) : ℝ) = 0 := fun i ↦ by
    have hroot1 : (n : ℝ) - 2 * ((i : ℕ) : ℝ) = kacRoot n i := rfl
    have hroot2 : (n : ℝ) - 2 - 2 * ((i : ℕ) : ℝ) = kacRoot n ((i : ℕ) + 1) := by
      simp only [kacRoot_eq, Nat.cast_add, Nat.cast_one]; ring
    have hP0 : P.eval ((i : ℕ) : ℝ) = 0 := by
      dsimp only [P]; rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr i.isLt) (by simp)
    simp only [D, eval_sub, eval_add, eval_comp, eval_C, eval_mul, eval_X, eval_ofNat,
      hroot1, hroot2, eval_puncturedKacCharpoly_kacRoot i.isLt.le,
      eval_puncturedKacCharpoly_kacRoot i.isLt, hP0, mul_zero, sub_zero, pow_succ]; ring
  have hD0 : D = 0 := by
    by_contra hD
    have hnd : D.natDegree < Fintype.card (Fin n) := by
      rw [Fintype.card_fin]; exact (natDegree_lt_iff_degree_lt hD).mpr hDdeg
    exact hD (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero D
      (fun i j hij ↦ Fin.ext (Nat.cast_injective hij)) hDeval hnd)
  exact sub_eq_zero.mp hD0
/-- **Adjacent root sum for $L'$.** For `m < n`,
$L'(x_m) + L'(x_{m+1}) = (-1)^m 2^n m! (n - 1 - m)!$. -/
theorem eval_derivative_puncturedKacCharpoly_add_succ {n m : ℕ} (hm : m < n) :
    (puncturedKacCharpoly n).derivative.eval (kacRoot n m) +
        (puncturedKacCharpoly n).derivative.eval (kacRoot n (m + 1)) =
      (-1 : ℝ) ^ m * (2 : ℝ) ^ n * (m.factorial : ℝ) * ((n - 1 - m).factorial : ℝ) := by
  have hd := congrArg (fun q : ℝ[X] ↦ q.derivative.eval (m : ℝ))
    (puncturedKacCharpoly_comp_add_shift n)
  have hd_lin : ∀ a : ℝ, (C a - 2 * X : ℝ[X]).derivative = -2 := fun a ↦ by simp
  simp only [derivative_add, derivative_comp, hd_lin, derivative_C_mul, eval_add, eval_mul,
    eval_comp, eval_C, eval_sub, eval_neg, eval_ofNat, eval_X] at hd
  rw [eval_derivative_prod_range_sub_C (fun j : ℕ ↦ (j : ℝ)) hm, prod_range_erase_sub hm] at hd
  have hr1 : (n : ℝ) - 2 * (m : ℝ) = kacRoot n m := rfl
  have hr2 : (n : ℝ) - 2 - 2 * (m : ℝ) = kacRoot n (m + 1) := by
    simp only [kacRoot_eq, Nat.cast_add, Nat.cast_one]; ring
  have hpow := neg_two_pow_mul_neg_one_pow (n := n) (r := n - 1 - m) (k := m + 1) (by omega)
  rw [pow_succ (-1 : ℝ) m] at hpow; rw [hr1, hr2] at hd
  linear_combination (-1 / 2 : ℝ) * hd - (m.factorial : ℝ) * ((n - 1 - m).factorial : ℝ) * hpow
/-- Parity symmetry $L_k(-X) = (-1)^k L_k(X)$ of `leadingKacCharpoly`. -/
theorem leadingKacCharpoly_comp_neg_X (n k : ℕ) :
    (leadingKacCharpoly n k).comp (-X) = (-1) ^ k * leadingKacCharpoly n k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more j ih0 ih1 =>
    rw [leadingKacCharpoly_add_two, sub_comp, mul_comp, mul_comp, X_comp, C_comp, ih1, ih0,
      pow_succ (-1 : ℝ[X]) (j + 1), pow_succ (-1 : ℝ[X]) j]; ring
/-- Parity symmetry $K(-X) = (-1)^{n+1} K(X)$ of `kacCharpoly`. -/
theorem kacCharpoly_comp_neg_X (n : ℕ) :
    (kacCharpoly n).comp (-X) = (-1) ^ (n + 1) * kacCharpoly n := by
  rw [← leadingKacCharpoly_succ_self, leadingKacCharpoly_comp_neg_X]
/-- Parity symmetry $L(-X) = (-1)^n L(X)$ of `puncturedKacCharpoly`. -/
theorem puncturedKacCharpoly_comp_neg_X (n : ℕ) :
    (puncturedKacCharpoly n).comp (-X) = (-1) ^ n * puncturedKacCharpoly n := by
  rw [← leadingKacCharpoly_self, leadingKacCharpoly_comp_neg_X]
/-- Parity symmetry $M(-X) = (-1)^{n-1} M(X)$ of `twicePuncturedKacCharpoly`. -/
theorem twicePuncturedKacCharpoly_comp_neg_X (n : ℕ) :
    (twicePuncturedKacCharpoly n).comp (-X) = (-1) ^ (n - 1) * twicePuncturedKacCharpoly n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : twicePuncturedKacCharpoly 0 = 1 := by
      rw [twicePuncturedKacCharpoly_def]
      have : IsEmpty (Fin (0 - 1)) := by dsimp; infer_instance
      exact charpoly_isEmpty
    simp [h0]
  · have hcond := congrArg (fun p : ℝ[X] ↦ p.comp (-X))
      (kacCharpoly_mul_twicePuncturedKacCharpoly hn)
    rw [mul_comp, sub_comp, pow_comp, C_comp, kacCharpoly_comp_neg_X,
      puncturedKacCharpoly_comp_neg_X] at hcond
    have hsq : ((-1 : ℝ[X]) ^ n * puncturedKacCharpoly n) ^ 2 = puncturedKacCharpoly n ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul]
    have hpow : (-1 : ℝ[X]) ^ (n + 1) = (-1 : ℝ[X]) ^ (n - 1) := by
      have hn2 : n + 1 = (n - 1) + 2 := by omega
      rw [hn2, pow_add, neg_one_sq, mul_one]
    rw [hsq, ← kacCharpoly_mul_twicePuncturedKacCharpoly hn, hpow] at hcond
    have h1 : (-1 : ℝ[X]) ^ (n - 1) * (-1 : ℝ[X]) ^ (n - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hmul : kacCharpoly n * (twicePuncturedKacCharpoly n).comp (-X) =
        kacCharpoly n * ((-1) ^ (n - 1) * twicePuncturedKacCharpoly n) := by
      linear_combination (-1 : ℝ[X]) ^ (n - 1) * hcond -
        kacCharpoly n * (twicePuncturedKacCharpoly n).comp (-X) * h1
    exact mul_left_cancel₀ (monic_kacCharpoly n).ne_zero hmul
/-- Parity symmetry $L'(-X) = (-1)^{n+1} L'(X)$ of `(puncturedKacCharpoly n).derivative`. -/
theorem derivative_puncturedKacCharpoly_comp_neg_X (n : ℕ) :
    (puncturedKacCharpoly n).derivative.comp (-X) =
      (-1) ^ (n + 1) * (puncturedKacCharpoly n).derivative := by
  have hd := congrArg Polynomial.derivative (puncturedKacCharpoly_comp_neg_X n)
  have hd_neg : ((-1 : ℝ[X]) ^ n * puncturedKacCharpoly n).derivative =
      (-1 : ℝ[X]) ^ n * (puncturedKacCharpoly n).derivative := by
    have hc : (-1 : ℝ[X]) ^ n = C ((-1 : ℝ) ^ n) := by simp
    rw [hc, derivative_C_mul]
  rw [derivative_comp, derivative_neg, derivative_X, hd_neg] at hd
  rw [pow_succ (-1 : ℝ[X]) n]; linear_combination -hd
/-- Reflection symmetry $L'(x_{n - m}) = (-1)^{n+1} L'(x_m)$ for `m ≤ n`. -/
theorem eval_derivative_puncturedKacCharpoly_kacRoot_sub {n m : ℕ} (hm : m ≤ n) :
    (puncturedKacCharpoly n).derivative.eval (kacRoot n (n - m)) =
      (-1 : ℝ) ^ (n + 1) * (puncturedKacCharpoly n).derivative.eval (kacRoot n m) := by
  rw [kacRoot_sub hm]
  simpa using congrArg (Polynomial.eval (kacRoot n m))
    (derivative_puncturedKacCharpoly_comp_neg_X n)
/-- Reflection symmetry $M(x_{n - m}) = (-1)^{n-1} M(x_m)$ for `m ≤ n`. -/
theorem eval_twicePuncturedKacCharpoly_kacRoot_sub {n m : ℕ} (hm : m ≤ n) :
    (twicePuncturedKacCharpoly n).eval (kacRoot n (n - m)) =
      (-1 : ℝ) ^ (n - 1) * (twicePuncturedKacCharpoly n).eval (kacRoot n m) := by
  rw [kacRoot_sub hm]
  simpa using congrArg (Polynomial.eval (kacRoot n m)) (twicePuncturedKacCharpoly_comp_neg_X n)
/-- **Explicit positive-sum formula for $L'(x_m)$.** For `2 * m < n`,
$L'(x_m) = (-1)^m 2^{n-1} \sum_{j=m}^{n-m-1} j! (n - 1 - j)!$. -/
theorem eval_derivative_puncturedKacCharpoly_kacRoot {n m : ℕ} (hm : 2 * m < n) :
    (puncturedKacCharpoly n).derivative.eval (kacRoot n m) = (-1 : ℝ) ^ m * (2 : ℝ) ^ (n - 1) *
      ∑ j ∈ Finset.Icc m (n - m - 1), (j.factorial : ℝ) * ((n - 1 - j).factorial : ℝ) := by
  let f : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * (puncturedKacCharpoly n).derivative.eval (kacRoot n j)
  have hmn : m ≤ n - m := by omega
  have htel : (∑ j ∈ Finset.Ico m (n - m), (f j - f (j + 1))) = f m - f (n - m) := by
    simpa [sub_eq_add_neg, add_comm] using Finset.sum_Ico_sub (fun j ↦ -f j) hmn
  have hstep : ∀ j ∈ Finset.Ico m (n - m),
      f j - f (j + 1) = (2 : ℝ) ^ n * ((j.factorial : ℝ) * ((n - 1 - j).factorial : ℝ)) := by
    intro j hj
    have hj_lt : j < n := by have := (Finset.mem_Ico.mp hj).2; omega
    have hadj := eval_derivative_puncturedKacCharpoly_add_succ hj_lt
    have hdiff : f j - f (j + 1) = (-1 : ℝ) ^ j *
        ((puncturedKacCharpoly n).derivative.eval (kacRoot n j) +
          (puncturedKacCharpoly n).derivative.eval (kacRoot n (j + 1))) := by
      dsimp only [f]; rw [pow_succ]; ring
    rw [hdiff, hadj, ← mul_assoc ((-1 : ℝ) ^ j), ← mul_assoc ((-1 : ℝ) ^ j),
      ← mul_assoc ((-1 : ℝ) ^ j), neg_one_pow_mul_self_real, one_mul, mul_assoc]
  have hIco : Finset.Ico m (n - m) = Finset.Icc m (n - m - 1) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, hIco] at htel
  have hsym : f m - f (n - m) =
      2 * (-1 : ℝ) ^ m * (puncturedKacCharpoly n).derivative.eval (kacRoot n m) := by
    dsimp only [f]; rw [eval_derivative_puncturedKacCharpoly_kacRoot_sub (by omega)]
    have hexp : (-1 : ℝ) ^ (n - m) * (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ m) := by
      have heq : (n - m) + (n + 1) = 2 * (n - m) + (m + 1) := by omega
      rw [← pow_add, heq, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_succ]; ring
    linear_combination -(puncturedKacCharpoly n).derivative.eval (kacRoot n m) * hexp
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    have hn1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn1, pow_succ']
  rw [hsym, h2n] at htel
  have hmul := congrArg ((-1 : ℝ) ^ m * ·) htel
  have hlhs : (-1 : ℝ) ^ m *
      (2 * (-1 : ℝ) ^ m * (puncturedKacCharpoly n).derivative.eval (kacRoot n m)) =
      2 * (puncturedKacCharpoly n).derivative.eval (kacRoot n m) :=
    (by ring : _ = 2 * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * _).trans
      (by rw [neg_one_pow_mul_self_real, mul_one])
  rw [hlhs] at hmul; linarith
/-- Real half-range wrapper for `eval_derivative_puncturedKacCharpoly_kacRoot`. -/
theorem eval_derivative_puncturedKacCharpoly_kacRoot_of_lt_half {n m : ℕ}
    (hm : (m : ℝ) < (n : ℝ) / 2) :
    (puncturedKacCharpoly n).derivative.eval (kacRoot n m) = (-1 : ℝ) ^ m * (2 : ℝ) ^ (n - 1) *
      ∑ j ∈ Finset.Icc m (n - m - 1), (j.factorial : ℝ) * ((n - 1 - j).factorial : ℝ) :=
  eval_derivative_puncturedKacCharpoly_kacRoot (lt_of_lt_half_real hm)
/-- Alternating sign $\mathrm{sign}\, L'(x_m) = (-1)^m$ for `2 * m < n`. -/
theorem sign_eval_derivative_puncturedKacCharpoly_kacRoot {n m : ℕ} (hm : 2 * m < n) :
    Real.sign ((puncturedKacCharpoly n).derivative.eval (kacRoot n m)) = (-1 : ℝ) ^ m := by
  rw [eval_derivative_puncturedKacCharpoly_kacRoot hm, mul_assoc]
  have hne : (Finset.Icc m (n - m - 1)).Nonempty := ⟨m, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hsum_pos : 0 < ∑ j ∈ Finset.Icc m (n - m - 1),
      (j.factorial : ℝ) * ((n - 1 - j).factorial : ℝ) :=
    Finset.sum_pos (fun j _ ↦ mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos j))
      (Nat.cast_pos.mpr (Nat.factorial_pos (n - 1 - j)))) hne
  exact real_sign_neg_one_pow_mul_pos m (mul_pos (by positivity) hsum_pos)
/-- Real half-range wrapper for `sign_eval_derivative_puncturedKacCharpoly_kacRoot`. -/
theorem sign_eval_derivative_puncturedKacCharpoly_kacRoot_of_lt_half {n m : ℕ}
    (hm : (m : ℝ) < (n : ℝ) / 2) :
    Real.sign ((puncturedKacCharpoly n).derivative.eval (kacRoot n m)) = (-1 : ℝ) ^ m :=
  sign_eval_derivative_puncturedKacCharpoly_kacRoot (lt_of_lt_half_real hm)
/-- **Sign alternation of $M(x_m)$ on positive Kac eigenvalues.** For `2 * m < n`,
$\mathrm{sign}\, M(x_m) = (-1)^m$. -/
theorem sign_eval_twicePuncturedKacCharpoly_kacRoot {n m : ℕ} (hm : 2 * m < n) :
    Real.sign ((twicePuncturedKacCharpoly n).eval (kacRoot n m)) = (-1 : ℝ) ^ m := by
  have hn : 1 ≤ n := by omega
  have hmn : m ≤ n := by omega
  have hrel := sign_eval_derivative_kacCharpoly_mul_twicePuncturedKacCharpoly hn hmn
  rw [sign_eval_derivative_kacCharpoly_kacRoot hmn,
    sign_eval_puncturedKacCharpoly_kacRoot hmn,
    sign_eval_derivative_puncturedKacCharpoly_kacRoot hm,
    neg_one_pow_mul_self_real] at hrel
  have hmul := congrArg ((-1 : ℝ) ^ m * ·) hrel
  rw [← mul_assoc, neg_one_pow_mul_self_real, one_mul, mul_one] at hmul; exact hmul
/-- Real half-range wrapper for `sign_eval_twicePuncturedKacCharpoly_kacRoot`. -/
theorem sign_eval_twicePuncturedKacCharpoly_kacRoot_of_lt_half {n m : ℕ}
    (hm : (m : ℝ) < (n : ℝ) / 2) :
    Real.sign ((twicePuncturedKacCharpoly n).eval (kacRoot n m)) = (-1 : ℝ) ^ m :=
  sign_eval_twicePuncturedKacCharpoly_kacRoot (lt_of_lt_half_real hm)
/-- Strict positivity $(-1)^m M(x_m) > 0$ for `2 * m < n`. -/
theorem pos_neg_one_pow_mul_eval_twicePuncturedKacCharpoly_kacRoot {n m : ℕ} (hm : 2 * m < n) :
    0 < (-1 : ℝ) ^ m * (twicePuncturedKacCharpoly n).eval (kacRoot n m) := by
  have hs := sign_eval_twicePuncturedKacCharpoly_kacRoot hm
  have hne : (twicePuncturedKacCharpoly n).eval (kacRoot n m) ≠ 0 := fun h0 ↦ by
    rw [h0, Real.sign_zero] at hs; exact pow_ne_zero m (by norm_num) hs.symm
  rw [← hs]; exact Real.sign_mul_pos_of_ne_zero _ hne
/-- Real half-range wrapper for `pos_neg_one_pow_mul_eval_twicePuncturedKacCharpoly_kacRoot`. -/
theorem pos_neg_one_pow_mul_eval_twicePuncturedKacCharpoly_kacRoot_of_lt_half {n m : ℕ}
    (hm : (m : ℝ) < (n : ℝ) / 2) :
    0 < (-1 : ℝ) ^ m * (twicePuncturedKacCharpoly n).eval (kacRoot n m) :=
  pos_neg_one_pow_mul_eval_twicePuncturedKacCharpoly_kacRoot (lt_of_lt_half_real hm)
/-- Sharpness of `2 * m < n` in `sign_eval_twicePuncturedKacCharpoly_kacRoot`: at `n = 2`,
`m = 1` (`2 * m = n`), $M(x_1) = 0$ and $\mathrm{sign}(M(x_1)) = 0 \ne (-1)^1$. -/
theorem eval_twicePuncturedKacCharpoly_two_one :
    (twicePuncturedKacCharpoly 2).eval (kacRoot 2 1) = 0 ∧
      Real.sign ((twicePuncturedKacCharpoly 2).eval (kacRoot 2 1)) ≠ (-1 : ℝ) ^ 1 := by
  have hsub := eval_twicePuncturedKacCharpoly_kacRoot_sub (n := 2) (m := 1) (by decide)
  have h0 : (twicePuncturedKacCharpoly 2).eval (kacRoot 2 1) = 0 := by
    norm_num [kacRoot_eq] at hsub ⊢; linarith
  exact ⟨h0, by rw [h0, Real.sign_zero]; norm_num⟩
end DerivativeAndSignAlternation

/-! ### 5. Krawtchouk Generating Function and Leading Kac Evaluations -/
section KrawtchoukRelation
/-- Generating polynomial $(1 - \frac{1 - p}{p} X)^m (1 + X)^{n - m} \in \mathbb{R}[X]$ for the
general Krawtchouk polynomials $K_k(m; p, n)$. -/
noncomputable def krawtchoukGenPoly (p : ℝ) (n m : ℕ) : ℝ[X] :=
  (1 - C ((1 - p) / p) * X) ^ m * (1 + X) ^ (n - m)
theorem krawtchoukGenPoly_def (p : ℝ) (n m : ℕ) :
    krawtchoukGenPoly p n m = (1 - C ((1 - p) / p) * X) ^ m * (1 + X) ^ (n - m) := rfl
/-- Normalized Krawtchouk value $K_k(m; p, n) = \binom{n}{k}^{-1} [X^k] G_{p,n,m}(X)$. -/
noncomputable def krawtchoukVal (k m : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  (krawtchoukGenPoly p n m).coeff k / (n.choose k : ℝ)
theorem krawtchoukVal_def (k m : ℕ) (p : ℝ) (n : ℕ) :
    krawtchoukVal k m p n = (krawtchoukGenPoly p n m).coeff k / (n.choose k : ℝ) := rfl
/-- At $p = 1/2$, `krawtchoukGenPoly (1 / 2) n m` coincides with `kacEigenPoly ℝ n m`. -/
theorem krawtchoukGenPoly_one_half (n m : ℕ) :
    krawtchoukGenPoly (1 / 2) n m = kacEigenPoly ℝ n m := by
  rw [krawtchoukGenPoly_def, kacEigenPoly_def]
  have hp : ((1 : ℝ) - 1 / 2) / (1 / 2) = 1 := by norm_num
  rw [hp, map_one, one_mul]
private lemma krawtchoukGenPoly_eq_sum_coeff {n m : ℕ} {p : ℝ} (hm : m ≤ n) (hp : p ≠ 0) :
    krawtchoukGenPoly p n m =
      ∑ k ∈ Finset.range (n + 1), C (Krawtchouk.coeff (1 / p) (1 - p) p k m n) * X ^ k := by
  have hgen := Krawtchouk.genFun_eq_sum (R := ℝ[X]) (C (1 / p)) (C (1 - p)) (C p) X hm
  rw [Krawtchouk.genFun_def] at hgen
  have hq : C (1 / p) * C p * (X : ℝ[X]) = X := by
    rw [← map_mul, one_div_mul_cancel hp, map_one, one_mul]
  have hp' : C (1 / p) * C (1 - p) = (C ((1 - p) / p) : ℝ[X]) := by
    rw [← map_mul, one_div_mul_eq_div]
  rw [hq, hp', mul_comm, ← krawtchoukGenPoly_def] at hgen; rw [hgen]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Krawtchouk.map_coeff (C : ℝ →+* ℝ[X]), mul_comm]
/-- Bridge to `Krawtchouk.coeff`: for `k ≤ n`, `m ≤ n`, and `p ≠ 0`,
`krawtchoukVal k m p n = Krawtchouk.coeff (1 / p) (1 - p) p k m n / (n.choose k : ℝ)`. -/
theorem krawtchoukVal_eq_krawtchouk_coeff {n m k : ℕ} {p : ℝ}
    (hk : k ≤ n) (hm : m ≤ n) (hp : p ≠ 0) :
    krawtchoukVal k m p n = Krawtchouk.coeff (1 / p) (1 - p) p k m n / (n.choose k : ℝ) := by
  have hc := congrArg (fun q : ℝ[X] ↦ q.coeff k) (krawtchoukGenPoly_eq_sum_coeff hm hp)
  rw [finsetSum_coeff, Finset.sum_eq_single k] at hc
  · simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one] at hc; rw [krawtchoukVal_def, hc]
  · intro i _ hik; simp [hik.symm]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hmem
/-- **Generating function expansion of Krawtchouk polynomials.** For `m ≤ n` and `p ≠ 0`,
$(1 - \frac{1 - p}{p} X)^m (1 + X)^{n - m} = \sum_{k=0}^n \binom{n}{k} K_k(m; p, n) X^k$. -/
theorem krawtchoukGenPoly_eq_sum {n m : ℕ} {p : ℝ} (hm : m ≤ n) (hp : p ≠ 0) :
    (1 - C ((1 - p) / p) * X) ^ m * (1 + X) ^ (n - m) =
      ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℝ) * krawtchoukVal k m p n) * X ^ k := by
  rw [← krawtchoukGenPoly_def, krawtchoukGenPoly_eq_sum_coeff hm hp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkle).ne'
  rw [krawtchoukVal_eq_krawtchouk_coeff hkle hm hp, mul_div_cancel₀ _ hch]
/-- Direct bridge from `krawtchoukVal k m (1 / 2) n` to `TauCeti.krawtchouk 2 n k m`. -/
theorem krawtchoukVal_one_half_eq_tauCeti (n m k : ℕ) :
    krawtchoukVal k m (1 / 2) n = (TauCeti.krawtchouk 2 n k m : ℝ) / (n.choose k : ℝ) := by
  rw [krawtchoukVal_def, krawtchoukGenPoly_one_half, kacEigenPoly_def]; congr 1
  have htc := TauCeti.coeff_krawtchouk_generating 2 n k m
  have hpz : ((1 + ((2 : ℕ) - 1 : Polynomial ℤ) * X) ^ (n - m) * (1 - X) ^ m : Polynomial ℤ) =
      (1 - X) ^ m * (1 + X) ^ (n - m) := by norm_num; ring
  rw [hpz] at htc
  have hcast := congrArg (Int.castRingHom ℝ) htc
  rw [← Polynomial.coeff_map (Int.castRingHom ℝ)] at hcast; simpa using hcast
end KrawtchoukRelation

/-- **Leading Kac evaluations via binary Krawtchouk polynomials.** For `k ≤ n` and `m ≤ n`,
$L_k(n - 2m) = \frac{n!}{(n - k)!} K_k(m; \frac{1}{2}, n)$. -/
theorem eval_leadingKacCharpoly_kacRoot_eq_krawtchoukVal {n m k : ℕ} (hk : k ≤ n) (hm : m ≤ n) :
    (leadingKacCharpoly n k).eval (kacRoot n m) =
      ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) *
        krawtchoukVal k m (1 / 2) n := by
  rw [eval_leadingKacCharpoly_kacRoot hk hm, krawtchoukVal_def,
    krawtchoukGenPoly_one_half]
  have hchoose : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hch_ne : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hnk_ne : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos (n - k)).ne'
  rw [← hchoose, mul_div_cancel_right₀ _ hnk_ne, mul_div_assoc', mul_assoc,
    mul_div_cancel_left₀ _ hch_ne]

/-! ### 6. Combinatorial Proof via Signed Injective Words -/
section SignedWords
/-- Sign $\epsilon(a) \in \{-1, +1\}$ on `Fin n` (`-1` for `a.val < m`, `+1` otherwise). -/
def kacLetterSign {n : ℕ} (m : ℕ) (a : Fin n) : ℝ := if (a : ℕ) < m then -1 else 1
theorem kacLetterSign_def {n : ℕ} (m : ℕ) (a : Fin n) :
    kacLetterSign m a = if (a : ℕ) < m then -1 else 1 := rfl
@[simp, grind =] theorem kacLetterSign_sq {n : ℕ} (m : ℕ) (a : Fin n) :
    kacLetterSign m a ^ 2 = 1 := by rw [kacLetterSign_def]; split_ifs <;> norm_num
@[simp, grind =] theorem kacLetterSign_mul_self {n : ℕ} (m : ℕ) (a : Fin n) :
    kacLetterSign m a * kacLetterSign m a = 1 := by rw [← sq, kacLetterSign_sq]
/-- Total letter sign $\sum_{a \in \mathrm{Fin}\, n} \epsilon(a) = n - 2m = x_m$ for `m ≤ n`. -/
theorem sum_kacLetterSign {n m : ℕ} (hm : m ≤ n) :
    (∑ a : Fin n, kacLetterSign m a) = kacRoot n m := by
  simp_rw [kacLetterSign_def]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, card_filter_val_lt hm,
    card_filter_not_val_lt hm, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hm, kacRoot_eq]; ring
/-- Product weight $\mathrm{wt}(w) = \prod_i \epsilon(w_i)$ of `w : Fin k ↪ Fin n`. -/
def kacWordWeight {n k : ℕ} (m : ℕ) (w : Fin k ↪ Fin n) : ℝ := ∏ i : Fin k, kacLetterSign m (w i)
theorem kacWordWeight_def {n k : ℕ} (m : ℕ) (w : Fin k ↪ Fin n) :
    kacWordWeight m w = ∏ i : Fin k, kacLetterSign m (w i) := rfl
/-- Total signed word weight $A_k = \sum_{w : \mathrm{Fin}\, k \hookrightarrow \mathrm{Fin}\, n}
\mathrm{wt}(w)$ over all injective words of length `k` in `Fin n`. -/
noncomputable def kacSignedWordSum (n m k : ℕ) : ℝ := ∑ w : Fin k ↪ Fin n, kacWordWeight m w
theorem kacSignedWordSum_def (n m k : ℕ) :
    kacSignedWordSum n m k = ∑ w : Fin k ↪ Fin n, kacWordWeight m w := rfl
@[simp, grind =] theorem kacSignedWordSum_zero (n m : ℕ) : kacSignedWordSum n m 0 = 1 := by
  rw [kacSignedWordSum_def]; simp [kacWordWeight_def]
/-- Length-one signed word sum $A_1 = x_m$ for `m ≤ n`. -/
theorem kacSignedWordSum_one {n m : ℕ} (hm : m ≤ n) :
    kacSignedWordSum n m 1 = kacRoot n m := by
  rw [kacSignedWordSum_def, ← sum_kacLetterSign hm]
  refine Fintype.sum_equiv Equiv.embeddingUnique _ _ fun w ↦ ?_
  rw [kacWordWeight_def, Fin.prod_univ_one]; rfl
private lemma insertNth_injective_of_not_mem {n j : ℕ} (pos : Fin (j + 1)) (v : Fin j ↪ Fin n)
    {a : Fin n} (ha : a ∉ Set.range v) : Function.Injective (pos.insertNth a v) := by
  intro x y hxy
  rcases Fin.eq_self_or_eq_succAbove pos x with hx | ⟨i₁, hx⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove pos y with hy | ⟨i₂, hy⟩
  · rw [hx, hy]
  · rw [hx, hy, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hxy
    exact absurd ⟨i₂, hxy.symm⟩ ha
  · rw [hx, hy, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at hxy
    exact absurd ⟨i₁, hxy⟩ ha
  · rw [hx, hy, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at hxy
    rw [hx, hy, v.injective hxy]
private def insertWord {n j : ℕ} (pos : Fin (j + 1)) (v : Fin j ↪ Fin n) {a : Fin n}
    (ha : a ∉ Set.range v) : Fin (j + 1) ↪ Fin n :=
  ⟨pos.insertNth a v, insertNth_injective_of_not_mem pos v ha⟩
private lemma lastCases_injective_of_not_mem {n j : ℕ} (w : Fin (j + 1) ↪ Fin n)
    {a : Fin n} (ha : a ∉ Set.range w) : Function.Injective (Fin.lastCases a w) := by
  intro x y
  refine Fin.lastCases ?_ (fun i₁ ↦ ?_) x <;> refine Fin.lastCases ?_ (fun i₂ ↦ ?_) y
  · intro _; rfl
  · intro h; simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
    exact absurd ⟨i₂, h.symm⟩ ha
  · intro h; simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
    exact absurd ⟨i₁, h⟩ ha
  · intro h; simp only [Fin.lastCases_castSucc] at h; rw [w.injective h]
private lemma sum_not_mem_range_eq_kacSignedWordSum_succ (n m j : ℕ) :
    (∑ p ∈ (Finset.univ : Finset ((Fin (j + 1) ↪ Fin n) × Fin n)).filter
        (fun p ↦ p.2 ∉ Set.range p.1),
      kacWordWeight m p.1 * kacLetterSign m p.2) = kacSignedWordSum n m (j + 2) := by
  classical
  rw [kacSignedWordSum_def]; symm
  refine Finset.sum_bij
    (fun (w' : Fin (j + 2) ↪ Fin n) _ ↦ (Fin.castSuccEmb.trans w', w' (Fin.last (j + 1))))
    ?_ ?_ ?_ ?_
  · intro w' _; rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun ⟨i, hi⟩ ↦ (Fin.castSucc_lt_last i).ne (w'.injective hi)⟩
  · intro w₁ _ w₂ _ heq
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
    exact DFunLike.ext _ _ fun x ↦ Fin.lastCases h2 (fun i ↦ DFunLike.congr_fun h1 i) x
  · intro p hp
    have ha : p.2 ∉ Set.range p.1 := (Finset.mem_filter.mp hp).2
    let w' : Fin (j + 2) ↪ Fin n := ⟨Fin.lastCases p.2 p.1, lastCases_injective_of_not_mem p.1 ha⟩
    refine ⟨w', Finset.mem_univ _, Prod.ext ?_ (by simp [w'])⟩
    exact DFunLike.ext _ _ fun i ↦ by simp [w']
  · intro w' _; rw [kacWordWeight_def, kacWordWeight_def, Fin.prod_univ_castSucc]; rfl
private lemma sum_mem_range_eq_mul_kacSignedWordSum (n m j : ℕ) :
    (∑ p ∈ (Finset.univ : Finset ((Fin (j + 1) ↪ Fin n) × Fin n)).filter
        (fun p ↦ p.2 ∈ Set.range p.1),
      kacWordWeight m p.1 * kacLetterSign m p.2) =
      ((j + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) * kacSignedWordSum n m j := by
  classical
  let S : Finset (Fin (j + 1) × (Fin j ↪ Fin n) × Fin n) :=
    (Finset.univ : Finset (Fin (j + 1))) ×ˢ
      ((Finset.univ : Finset ((Fin j ↪ Fin n) × Fin n)).filter fun va ↦ va.2 ∉ Set.range va.1)
  have hmemS {t : Fin (j + 1) × (Fin j ↪ Fin n) × Fin n} (ht : t ∈ S) :
      t.2.2 ∉ Set.range t.2.1 := (Finset.mem_filter.mp (Finset.mem_product.mp ht).2).2
  have hbij : (∑ p ∈ (Finset.univ : Finset ((Fin (j + 1) ↪ Fin n) × Fin n)).filter
        (fun p ↦ p.2 ∈ Set.range p.1),
      kacWordWeight m p.1 * kacLetterSign m p.2) = ∑ t ∈ S, kacWordWeight m t.2.1 := by
    symm
    refine Finset.sum_bij (fun t ht ↦ (insertWord t.1 t.2.1 (hmemS ht), t.2.2)) ?_ ?_ ?_ ?_
    · intro t _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, ⟨t.1, by simp [insertWord]⟩⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have hw := congrArg Prod.fst heq; have ha := congrArg Prod.snd heq; dsimp only at hw ha
      have hpos_val : insertWord t₁.1 t₁.2.1 (hmemS ht₁) t₁.1 =
          insertWord t₁.1 t₁.2.1 (hmemS ht₁) t₂.1 := by
        rw [DFunLike.congr_fun hw t₂.1]; simp [insertWord, ha]
      have hpos : t₁.1 = t₂.1 := (insertWord t₁.1 t₁.2.1 (hmemS ht₁)).injective hpos_val
      have hv : t₁.2.1 = t₂.2.1 := DFunLike.ext _ _ fun i ↦ by
        have hi := DFunLike.congr_fun hw (t₁.1.succAbove i)
        simp only [insertWord, Function.Embedding.coeFn_mk, hpos,
          Fin.insertNth_apply_succAbove] at hi; exact hi
      exact Prod.ext hpos (Prod.ext hv ha)
    · intro p hp
      obtain ⟨pos, hpos⟩ := (Finset.mem_filter.mp hp).2
      let v : Fin j ↪ Fin n := (Fin.succAboveEmb pos).trans p.1
      have hva : p.2 ∉ Set.range v := fun ⟨i, hi⟩ ↦
        Fin.succAbove_ne pos i (p.1.injective (hi.trans hpos.symm))
      have htS : (pos, v, p.2) ∈ S := Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva⟩⟩
      refine ⟨(pos, v, p.2), htS, Prod.ext (DFunLike.ext _ _ fun x ↦ ?_) rfl⟩
      rcases Fin.eq_self_or_eq_succAbove pos x with rfl | ⟨i, rfl⟩ <;> simp [insertWord, hpos, v]
    · intro t _
      rw [kacWordWeight_def, kacWordWeight_def, Fin.prod_univ_succAbove _ t.1]
      simp only [insertWord, Function.Embedding.coeFn_mk, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
      rw [mul_right_comm, kacLetterSign_mul_self, one_mul]
  rw [hbij, Finset.sum_product]; dsimp only
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]; congr 1
  rw [← Finset.univ_product_univ, Finset.sum_filter, Finset.sum_product,
    kacSignedWordSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsdiff : ((Finset.univ : Finset (Fin n)).filter fun a ↦ a ∉ Set.range v) =
      Finset.univ \ Finset.univ.map v := by ext a; simp
  rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
/-- **Combinatorial word recurrence.** For `1 ≤ k ≤ n` and `m ≤ n`,
$x_m A_k = A_{k+1} + k (n - k + 1) A_{k-1}$. -/
theorem kacRoot_mul_kacSignedWordSum {n m k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hm : m ≤ n) :
    kacRoot n m * kacSignedWordSum n m k = kacSignedWordSum n m (k + 1) +
      (k : ℝ) * ((n - k + 1 : ℕ) : ℝ) * kacSignedWordSum n m (k - 1) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hsub : n - (j + 1) + 1 = n - j := by omega
  have hprod : kacRoot n m * kacSignedWordSum n m (j + 1) =
      ∑ p : (Fin (j + 1) ↪ Fin n) × Fin n, kacWordWeight m p.1 * kacLetterSign m p.2 := by
    rw [← sum_kacLetterSign hm, kacSignedWordSum_def, mul_comm, Finset.sum_mul_sum,
      ← Finset.univ_product_univ, Finset.sum_product]
  rw [hprod]
  change (∑ p ∈ (Finset.univ : Finset ((Fin (j + 1) ↪ Fin n) × Fin n)),
      kacWordWeight m p.1 * kacLetterSign m p.2) = _
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset ((Fin (j + 1) ↪ Fin n) × Fin n)) (fun p ↦ p.2 ∈ Set.range p.1),
    sum_mem_range_eq_mul_kacSignedWordSum n m j, sum_not_mem_range_eq_kacSignedWordSum_succ,
    Nat.add_sub_cancel, hsub, add_comm]
/-- **Equality of signed word sums and leading Kac evaluations.** For `k ≤ n` and `m ≤ n`,
$A_k = L_k(x_m)$. -/
theorem kacSignedWordSum_eq_eval_leadingKacCharpoly {n m k : ℕ} (hk : k ≤ n) (hm : m ≤ n) :
    kacSignedWordSum n m k = (leadingKacCharpoly n k).eval (kacRoot n m) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [kacSignedWordSum_one hm]
  | more j ih0 ih1 =>
    have hrec := kacRoot_mul_kacSignedWordSum (k := j + 1) (Nat.succ_pos j) (by omega) hm
    have hsub : n - (j + 1) + 1 = n - j := by omega
    rw [hsub, Nat.add_sub_cancel] at hrec
    rw [eval_leadingKacCharpoly_add_two, ← ih1 (by omega), ← ih0 (by omega)]; linarith
/-- **Combinatorial evaluation of $A_n$ via `Equiv.Perm (Fin n)`.** For `m ≤ n`, $A_n = (-1)^m n!$.
-/
theorem kacSignedWordSum_self {n m : ℕ} (hm : m ≤ n) :
    kacSignedWordSum n m n = (-1 : ℝ) ^ m * (n.factorial : ℝ) := by
  have hprod_all : (∏ a : Fin n, kacLetterSign m a) = (-1 : ℝ) ^ m := by
    simp_rw [kacLetterSign_def]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, card_filter_val_lt hm,
      one_pow, mul_one]
  have hperm : (∑ w : Fin n ↪ Fin n, kacWordWeight m w) =
      ∑ σ : Equiv.Perm (Fin n), kacWordWeight m σ.toEmbedding :=
    Fintype.sum_equiv (Equiv.embeddingEquivOfFinite (Fin n)) _ _ fun w ↦ by congr 1
  have hwt : ∀ σ : Equiv.Perm (Fin n), kacWordWeight m σ.toEmbedding = (-1 : ℝ) ^ m := fun σ ↦ by
    rw [kacWordWeight_def]; change (∏ i : Fin n, kacLetterSign m (σ i)) = (-1 : ℝ) ^ m
    rw [Equiv.prod_comp σ, hprod_all]
  rw [kacSignedWordSum_def, hperm]; simp_rw [hwt]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_comm]
end SignedWords
end Papers.arxiv_2608_27887
