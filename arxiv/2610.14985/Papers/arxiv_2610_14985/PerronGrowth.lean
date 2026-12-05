module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "Hilbert functions over the
   exterior algebra and f-vectors in higher rank II: Generalizing Linusson's count to sumsets of
   f-vectors", arXiv:2610.14985, https://arxiv.org/abs/2610.14985. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14985.Basic
public import Papers.arxiv_2610_14985.TransferMatrix
public import Papers.arxiv_2610_14985.CountingTheorems
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perron–Frobenius Theory, Linear Recurrences, Exponential Asymptotics, and Root Thresholds

This module establishes the spectral and asymptotic theory of the constant-gap transfer matrices
$T_n(\delta)$ and $T'_n(\delta)$ for Jan Snellman's paper *"Hilbert functions over the exterior
algebra and $f$-vectors in higher rank II: Generalizing Linusson's count to sumsets of
$f$-vectors"* (`arXiv:2610.14985`): irreducibility and primitivity for $\delta \ge 1$ (consequences
of `lem-transfer-support`), block-triangular characteristic-polynomial and Perron-root reduction of
$T'_n(\delta)$ to its principal block on $\{1, \dots, n\}$, the Cayley–Hamilton linear recurrence
and $r$-th root growth rate for all $\delta \ge 0$ (`prop-recurrence`), the shortened recurrence
at $\delta \ge 1$ from singularity at $0$ (`mex-recurrences`), failure of $a_r \sim K \lambda^r$ at
$\delta = 0$ (`rem-recurrence-not-asymptotic`), quantitative exponential asymptotics
$a_r = K \lambda^r + O(\varrho^r)$ for $\delta \ge 1$ (`prop-growth-constant`), and the exact
Perron-root thresholds $\delta \ge n + 1$ and $\delta \ge n - 1$ (`prop-perron-threshold`).

## Main declarations

- `transferMatReal`, `transferProperMatReal`, `transferProperBlockReal`, `constGapCount`,
  `constGapProperCount`: real-cast transfer matrices and constant-gap counts (`eq:def-ar`).
- `isIrreducible_transferMatReal`, `isPrimitive_transferMatReal`,
  `isIrreducible_transferProperBlockReal`, `isPrimitive_transferProperBlockReal`,
  `not_isIrreducible_transferProperMatReal`: digraph irreducibility and primitivity
  (`lem-transfer-support`).
- `charpoly_transferProperMat_map`, `perronRoot_transferProperMatReal_eq_block`,
  `charpoly_transferMat_zero_map`, `charpoly_transferProperMat_zero_map`,
  `transferMat_row_zero_eq_uVec`, `transferMat_row_one_eq_uVec`, `X_dvd_charpoly_transferMat`:
  block-triangular characteristic polynomials, Perron-root reduction, and singularity of
  $T_n(\delta)$ for $\delta \ge 1$ (`prop-recurrence`, `mex-recurrences`).
- `constGapCount_recurrence`, `constGapCount_short_recurrence`, `constGapProperCount_recurrence`,
  `tendsto_constGapCount_rpow`, `tendsto_constGapProperCount_rpow`: Cayley–Hamilton and shortened
  recurrences and $r$-th root limits (`prop-recurrence`, `mex-recurrences`).
- `perronRoot_transferMatReal_zero`, `perronRoot_transferProperBlockReal_zero`,
  `add_one_le_constGapCount_zero`, `not_exists_asymptotic_const_at_zero`: $\delta = 0$
  counterexample to $a_r \sim K \lambda^r$ (`rem-recurrence-not-asymptotic`).
- `constGapCount_asymptotic`, `constGapProperCount_asymptotic`: positive-gap exponential
  asymptotic $a_r = K \lambda^r + O(\varrho^r)$ (`prop-growth-constant`).
- `perronRoot_transferMatReal_eq_card_FSet`, `perronRoot_transferMatReal_lt_card_FSet`,
  `perronRoot_transferMatReal_eq_card_FSet_iff`,
  `perronRoot_transferProperMatReal_eq_card_SProper`,
  `perronRoot_transferProperMatReal_lt_card_SProper`,
  `perronRoot_transferProperMatReal_eq_card_SProper_iff`: exact Perron-root thresholds
  (`prop-perron-threshold`).

## Source correspondence

- Compiled TeX: `exterior-convex_article2_arxiv.tex`
  (`arXiv:2610.14985`).
-  (digraph consequences): `isIrreducible_transferMatReal`,
  `isPrimitive_transferMatReal`, `isIrreducible_transferProperBlockReal`,
  `isPrimitive_transferProperBlockReal`, `not_isIrreducible_transferProperMatReal`.
-  (`eq:def-ar`): `constGapCount`, `constGapProperCount`,
  `charpoly_transferProperMat_map`, `perronRoot_transferProperMatReal_eq_block`,
  `constGapCount_recurrence`, `constGapProperCount_recurrence`, `tendsto_constGapCount_rpow`,
  `tendsto_constGapProperCount_rpow`.
- : `perronRoot_transferMatReal_zero`,
  `add_one_le_constGapCount_zero`, `not_exists_asymptotic_const_at_zero`.
-  (`eq:growth-constant`): `constGapCount_asymptotic`,
  `constGapProperCount_asymptotic`.
-  (zero-gap characteristic polynomials and shortened recurrence for
  $\delta \ge 1$): `charpoly_transferMat_zero_map`, `charpoly_transferProperMat_zero_map`,
  `transferMat_row_zero_eq_uVec`, `transferMat_row_one_eq_uVec`, `X_dvd_charpoly_transferMat`,
  `constGapCount_short_recurrence`.
-  (`eq:perron-threshold`, `eq:perron-threshold-pr`):
  `perronRoot_transferMatReal_eq_card_FSet`, `perronRoot_transferMatReal_lt_card_FSet`,
  `perronRoot_transferMatReal_eq_card_FSet_iff`,
  `perronRoot_transferProperMatReal_eq_card_SProper`,
  `perronRoot_transferProperMatReal_lt_card_SProper`,
  `perronRoot_transferProperMatReal_eq_card_SProper_iff`.
-/

namespace Papers.arxiv_2610_14985

open Filter Matrix Polynomial
open scoped Asymptotics ENNReal NNReal Topology

public section

/-! ### Section 1: Real-Cast Transfer Matrices and Constant-Gap Counts -/

/-- The transfer matrix $T_n(\delta)$ with entries cast to `ℝ`. -/
noncomputable def transferMatReal (n δ : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  (transferMat n δ).map (Nat.cast : ℕ → ℝ)

/-- Definitional formula for `transferMatReal`. -/
lemma transferMatReal_def (n δ : ℕ) :
    transferMatReal n δ = (transferMat n δ).map (Nat.cast : ℕ → ℝ) := by rfl

/-- Entry evaluation of `transferMatReal`. -/
@[simp]
lemma transferMatReal_apply (n δ : ℕ) (i j : Fin (n + 2)) :
    transferMatReal n δ i j = (transferMat n δ i j : ℝ) := by rfl

/-- The proper transfer matrix $T'_n(\delta)$ with entries cast to `ℝ`. -/
noncomputable def transferProperMatReal (n δ : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  (transferProperMat n δ).map (Nat.cast : ℕ → ℝ)

/-- Definitional formula for `transferProperMatReal`. -/
lemma transferProperMatReal_def (n δ : ℕ) :
    transferProperMatReal n δ = (transferProperMat n δ).map (Nat.cast : ℕ → ℝ) := by rfl

/-- Entry evaluation of `transferProperMatReal`. -/
@[simp]
lemma transferProperMatReal_apply (n δ : ℕ) (i j : Fin (n + 2)) :
    transferProperMatReal n δ i j = (transferProperMat n δ i j : ℝ) := by rfl

/-- The principal block of $T'_n(\delta)$ on $\{1, \dots, n\}$ with entries cast to `ℝ`. -/
noncomputable def transferProperBlockReal (n δ : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (transferProperBlock n δ).map (Nat.cast : ℕ → ℝ)

/-- Definitional formula for `transferProperBlockReal`. -/
lemma transferProperBlockReal_def (n δ : ℕ) :
    transferProperBlockReal n δ = (transferProperBlock n δ).map (Nat.cast : ℕ → ℝ) := by rfl

/-- Entry evaluation of `transferProperBlockReal`. -/
@[simp]
lemma transferProperBlockReal_apply (n δ : ℕ) (k k' : Fin n) :
    transferProperBlockReal n δ k k' = (transferProperBlock n δ k k' : ℝ) := by rfl

/-- The constant-gap improper count $a_r = |\mathrm{FF}(n; 0, \delta, \dots, (r - 1)\delta)|$
(`eq:def-ar`). -/
noncomputable def constGapCount (n δ r : ℕ) : ℕ :=
  (FFSet n (constShift r δ)).card

/-- Definitional formula for `constGapCount`. -/
lemma constGapCount_def (n δ r : ℕ) :
    constGapCount n δ r = (FFSet n (constShift r δ)).card := by rfl

/-- The constant-gap proper count $a'_r = |\mathrm{FF}_{\mathrm{pr}}(n; 0, \delta, \dots,
(r - 1)\delta)|$ (`prop-recurrence`). -/
noncomputable def constGapProperCount (n δ r : ℕ) : ℕ :=
  (FFProper n (constShift r δ)).card

/-- Definitional formula for `constGapProperCount`. -/
lemma constGapProperCount_def (n δ r : ℕ) :
    constGapProperCount n δ r = (FFProper n (constShift r δ)).card := by rfl

private lemma map_natCast_pow {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (M : Matrix ι ι ℕ) (k : ℕ) :
    (M.map (Nat.cast : ℕ → R)) ^ k = (M ^ k).map (Nat.cast : ℕ → R) := by
  induction k with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

private lemma constGapCount_cast_eq {R : Type*} [Semiring R] (n δ : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (constGapCount n δ r : R) =
      ∑ j : Fin (n + 2),
        ((fun i ↦ (uVec n i : R)) ᵥ* ((transferMat n δ).map (Nat.cast : ℕ → R)) ^ (r - 1)) j := by
  rw [constGapCount_def, card_FFSet_eq_transferProd n hr (constShift_monotone r δ),
    transferProd_constShift, dotProduct_onesVec, map_natCast_pow]
  simp only [vecMul, dotProduct, Matrix.map_apply, Nat.cast_sum, Nat.cast_mul]

private lemma constGapProperCount_cast_eq {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n)
    (δ : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (constGapProperCount n δ r : R) =
      ∑ j : Fin (n + 2),
        ((fun i ↦ (uProperVec n i : R)) ᵥ*
          ((transferProperMat n δ).map (Nat.cast : ℕ → R)) ^ (r - 1)) j := by
  have h := card_FFProper_eq_transferProperProd hn hr (constShift_monotone r δ)
  rw [constGapProperCount_def, h.1, h.2, transferProperProd_constShift, dotProduct_onesVec,
    map_natCast_pow]
  simp only [vecMul, dotProduct, Matrix.map_apply, Nat.cast_sum, Nat.cast_mul]

private lemma constGapProperCount_block_cast_eq {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n)
    (δ : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (constGapProperCount n δ r : R) =
      ∑ k' : Fin n,
        ((fun k ↦ (uProperBlock n k : R)) ᵥ*
          ((transferProperBlock n δ).map (Nat.cast : ℕ → R)) ^ (r - 1)) k' := by
  have h := card_FFProper_eq_transferProperProd hn hr (constShift_monotone r δ)
  have hblk : constGapProperCount n δ r =
      (uProperBlock n ᵥ* transferProperBlock n δ ^ (r - 1)) ⬝ᵥ onesBlock n := by
    rw [constGapProperCount_def, h.1, h.2, transferProperProd_constShift, uProperVec_def,
      transferProperMat_def, uProperVecGen_vecMul_pow_dot_ones, transferProperBlock_def]
    congr 1; ext k'; simp [vecMul, dotProduct, uProperBlock_apply, uProperVec_def]
  rw [hblk, dotProduct_onesBlock, map_natCast_pow]
  simp only [vecMul, dotProduct, Matrix.map_apply, Nat.cast_sum, Nat.cast_mul]

/-! ### Section 2: Digraph Irreducibility and Primitivity (`lem-transfer-support`) -/

private lemma isIrreducible_of_up_and_step_down {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hnn : ∀ i j, 0 ≤ A i j)
    (hup : ∀ i : Fin m, 0 < A i ⟨m - 1, by omega⟩)
    (hstep : ∀ j : Fin m, (hj : j.val + 1 < m) → 0 < A ⟨j.val + 1, hj⟩ j) :
    A.IsIrreducible := by
  rw [isIrreducible_iff_forall_transGen hnn]
  let last : Fin m := ⟨m - 1, by omega⟩
  have hdown : ∀ d : ℕ, ∀ j : Fin m, d = m - 1 - j.val →
      Relation.ReflTransGen A.supportDigraph.Adj last j := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hjeq : j = last := Fin.ext (by dsimp [last]; omega)
      subst hjeq; exact .refl
    | succ d ih =>
      intro j hj
      let j1 : Fin m := ⟨j.val + 1, by omega⟩
      exact (ih j1 (by dsimp [j1]; omega)).tail (hstep j (by omega))
  intro i j
  exact Relation.TransGen.head' (hup i) (hdown (m - 1 - j.val) j rfl)

private lemma transferMatReal_pos_iff (n δ : ℕ) (i j : Fin (n + 2)) :
    0 < transferMatReal n δ i j ↔ rowTau i - (δ : ℤ) ≤ rowTau j := by
  rw [transferMatReal_apply, Nat.cast_pos, transferMat_pos_iff]

private lemma transferProperBlockReal_pos_iff (n δ : ℕ) (k k' : Fin n) :
    0 < transferProperBlockReal n δ k k' ↔ (k.val : ℤ) - (δ : ℤ) ≤ (k'.val : ℤ) := by
  rw [transferProperBlockReal_apply, Nat.cast_pos, transferProperBlock_pos_iff]

/-- For every $\delta \ge 1$, the transfer matrix $T_n(\delta)$ is irreducible
(`lem-transfer-support`). -/
theorem isIrreducible_transferMatReal (n : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) :
    (transferMatReal n δ).IsIrreducible :=
  isIrreducible_of_up_and_step_down (by omega : 1 ≤ n + 2) (fun _ _ ↦ Nat.cast_nonneg _)
    (fun i ↦ (transferMatReal_pos_iff n δ i _).mpr (by simp only [rowTau_apply]; omega))
    (fun j hj ↦ (transferMatReal_pos_iff n δ ⟨j.val + 1, hj⟩ j).mpr
      (by simp only [rowTau_apply]; omega))

/-- For every $\delta \ge 1$, the transfer matrix $T_n(\delta)$ is primitive
(`lem-transfer-support`). -/
theorem isPrimitive_transferMatReal (n : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) :
    (transferMatReal n δ).IsPrimitive :=
  isPrimitive_of_isIrreducible_of_pos_diag (isIrreducible_transferMatReal n hδ)
    ⟨0, (transferMatReal_pos_iff n δ 0 0).mpr (by omega)⟩

/-- For $n \ge 1$ and $\delta \ge 1$, the proper principal block of $T'_n(\delta)$ on
$\{1, \dots, n\}$ is irreducible (`lem-transfer-support`). -/
theorem isIrreducible_transferProperBlockReal {n δ : ℕ} (hn : 1 ≤ n) (hδ : 1 ≤ δ) :
    (transferProperBlockReal n δ).IsIrreducible :=
  isIrreducible_of_up_and_step_down hn (fun _ _ ↦ Nat.cast_nonneg _)
    (fun k ↦ (transferProperBlockReal_pos_iff n δ k _).mpr (by dsimp; omega))
    (fun k hk ↦ (transferProperBlockReal_pos_iff n δ ⟨k.val + 1, hk⟩ k).mpr (by dsimp; omega))

/-- For $n \ge 1$ and $\delta \ge 1$, the proper principal block of $T'_n(\delta)$ on
$\{1, \dots, n\}$ is primitive (`lem-transfer-support`). -/
theorem isPrimitive_transferProperBlockReal {n δ : ℕ} (hn : 1 ≤ n) (hδ : 1 ≤ δ) :
    (transferProperBlockReal n δ).IsPrimitive :=
  isPrimitive_of_isIrreducible_of_pos_diag (isIrreducible_transferProperBlockReal hn hδ)
    ⟨⟨0, hn⟩, (transferProperBlockReal_pos_iff n δ ⟨0, hn⟩ ⟨0, hn⟩).mpr (by omega)⟩

/-- On the full index set $\{-1, 0, \dots, n\}$, the proper transfer matrix $T'_n(\delta)$ is
reducible for every $n, \delta \ge 0$ because its first two columns vanish
(`lem-transfer-support`). -/
theorem not_isIrreducible_transferProperMatReal (n δ : ℕ) :
    ¬ (transferProperMatReal n δ).IsIrreducible := by
  intro hirr
  have h00 := ((isIrreducible_iff_forall_transGen (fun _ _ ↦ Nat.cast_nonneg _)).mp hirr) 0 0
  obtain ⟨i, _, hi0⟩ := Relation.TransGen.tail'_iff.mp h00
  have hpos : 0 < transferProperMatReal n δ i 0 := hi0
  rw [transferProperMatReal_apply, transferProperMat_col_zero, Nat.cast_zero] at hpos
  exact lt_irrefl 0 hpos

/-! ### Section 3: Block-Triangular Characteristic Polynomials and Perron-Root Reduction -/

private def finAddTwoEquiv (n : ℕ) : Fin (n + 2) ≃ Fin 2 ⊕ Fin n where
  toFun i := if h : i.val < 2 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 2, by omega⟩
  invFun := Sum.elim (fun a ↦ ⟨a.val, by omega⟩) properIdx
  left_inv i := by
    dsimp only
    split_ifs with h
    · exact Fin.ext rfl
    · exact Fin.ext (by dsimp only [Sum.elim_inr]; rw [properIdx_val]; dsimp only; omega)
  right_inv x := by
    cases x with
    | inl a => simp [a.isLt]
    | inr k => simp

/-- Block-triangular characteristic-polynomial factorization for $T'_n(\delta)$ over any
commutative ring $R$: $\chi_{T'_n(\delta)}(X) = X^2 \cdot \chi_{\mathrm{block}(T'_n(\delta))}(X)$
(`prop-recurrence`). -/
theorem charpoly_transferProperMat_map {R : Type*} [CommRing R] (n δ : ℕ) :
    ((transferProperMat n δ).map (Nat.cast : ℕ → R)).charpoly =
      Polynomial.X ^ 2 * ((transferProperBlock n δ).map (Nat.cast : ℕ → R)).charpoly := by
  let e := finAddTwoEquiv n
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) R := (transferProperMat n δ).map (Nat.cast : ℕ → R)
  let B : Matrix (Fin n) (Fin n) R := (transferProperBlock n δ).map (Nat.cast : ℕ → R)
  let M₁₂ : Matrix (Fin 2) (Fin n) R := fun a k ↦ M (e.symm (Sum.inl a)) (properIdx k)
  have hcol : ∀ (i : Fin (n + 2)) (b : Fin 2), M i (e.symm (Sum.inl b)) = 0 := by
    intro i b
    fin_cases b
    · change (transferProperMat n δ i 0 : R) = 0
      rw [transferProperMat_col_zero, Nat.cast_zero]
    · have h1 : e.symm (Sum.inl (1 : Fin 2)) = (1 : Fin (n + 2)) :=
        Fin.ext (by simp [e, finAddTwoEquiv])
      change (transferProperMat n δ i (e.symm (Sum.inl 1)) : R) = 0
      rw [h1, transferProperMat_col_one, Nat.cast_zero]
  have hblock : Matrix.reindex e e M =
      Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) R) M₁₂ 0 B := by
    ext x y
    cases x with
    | inl a =>
      cases y with
      | inl b => simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hcol _ b
      | inr k => rfl
    | inr k =>
      cases y with
      | inl b => simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hcol _ b
      | inr k' =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
          M, B, e, finAddTwoEquiv, Equiv.coe_fn_symm_mk, Sum.elim_inr, Matrix.map_apply,
          transferProperBlock_apply]
  rw [← Matrix.charpoly_reindex e M, hblock, Matrix.charpoly_fromBlocks_zero₂₁,
    Matrix.charpoly_zero, Fintype.card_fin]

/-- The Perron root of $T'_n(\delta)$ coincides with the Perron root of its principal block on
$\{1, \dots, n\}$ (`prop-recurrence`). -/
theorem perronRoot_transferProperMatReal_eq_block (n δ : ℕ) :
    (transferProperMatReal n δ).perronRoot = (transferProperBlockReal n δ).perronRoot := by
  rw [Matrix.perronRoot_def, Matrix.perronRoot_def]
  congr 1
  let AC : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := (transferProperMatReal n δ).map Complex.ofReal
  let BC : Matrix (Fin n) (Fin n) ℂ := (transferProperBlockReal n δ).map Complex.ofReal
  have hAC : AC = (transferProperMat n δ).map (Nat.cast : ℕ → ℂ) := by
    ext i j; simp only [AC, Matrix.map_apply, transferProperMatReal_apply, Complex.ofReal_natCast]
  have hBC : BC = (transferProperBlock n δ).map (Nat.cast : ℕ → ℂ) := by
    ext k k'
    simp only [BC, Matrix.map_apply, transferProperBlockReal_apply, Complex.ofReal_natCast]
  have hcp : AC.charpoly = Polynomial.X ^ 2 * BC.charpoly := by
    rw [hAC, hBC]; exact charpoly_transferProperMat_map n δ
  have hspec : spectrum ℂ AC = insert (0 : ℂ) (spectrum ℂ BC) := by
    ext z
    simp only [Set.mem_insert_iff, Matrix.mem_spectrum_iff_isRoot_charpoly, hcp,
      Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      mul_eq_zero, sq_eq_zero_iff]
  have hq : quasispectrum ℂ AC = quasispectrum ℂ BC := by
    rw [quasispectrum_eq_spectrum_union_zero, quasispectrum_eq_spectrum_union_zero, hspec]
    ext z; simp
  change spectralRadius ℂ AC = spectralRadius ℂ BC
  rw [spectralRadius, spectralRadius, hq]

private lemma charpoly_of_upperTriangular_diag_one {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) R}
    (hupper : ∀ i j : Fin m, j < i → A i j = 0) (hdiag : ∀ i : Fin m, A i i = 1) :
    A.charpoly = (Polynomial.X - 1) ^ m := by
  have hbt : A.BlockTriangular id := fun i j h ↦ hupper i j h
  rw [hbt.charpoly, Finset.image_id]
  have hterm : ∀ a : Fin m, (A.toSquareBlock id a).charpoly = Polynomial.X - 1 := by
    intro a
    let : Unique {i : Fin m // id i = a} :=
      ⟨⟨⟨a, rfl⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext hx⟩
    rw [Matrix.charpoly, Matrix.det_unique]
    change (Matrix.charmatrix (A.toSquareBlock id a)) default default = Polynomial.X - 1
    have hval : (default : {i : Fin m // id i = a}).1 = a := rfl
    rw [Matrix.charmatrix_apply_eq, Matrix.toSquareBlock_def, Matrix.of_apply, hval, hdiag a,
      map_one]
  simp [hterm]

private lemma transferMat_zero_upper (n : ℕ) {i j : Fin (n + 2)} (h : j < i) :
    transferMat n 0 i j = 0 := by
  have hnot : ¬ 0 < transferMat n 0 i j := by
    rw [transferMat_pos_iff]
    simp only [rowTau_apply, Nat.cast_zero, sub_zero]
    have hlt : j.val < i.val := h
    omega
  omega

private lemma transferMat_zero_diag (n : ℕ) (i : Fin (n + 2)) :
    transferMat n 0 i i = 1 := by
  rw [transferMat_apply, Finset.sum_eq_single i]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [rowTau_apply]; omega) h), jointDistMat_def]
    exact jointDistMatGen_diag_eq_one le_rfl i
  · intro j _ hji
    split_ifs with hlt
    · have hgt : i.val < j.val := by
        rw [rowTau_apply] at hlt
        have hne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
        omega
      rw [jointDistMat_def]; exact jointDistMatGen_eq_zero_of_lt hgt
    · rfl
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma transferProperBlock_zero_upper (n : ℕ) {k k' : Fin n} (h : k' < k) :
    transferProperBlock n 0 k k' = 0 := by
  have hnot : ¬ 0 < transferProperBlock n 0 k k' := by
    rw [transferProperBlock_pos_iff]
    have hlt : k'.val < k.val := h
    omega
  omega

private lemma transferProperBlock_zero_diag (n : ℕ) (k : Fin n) :
    transferProperBlock n 0 k k = 1 := by
  rw [transferProperBlock_apply, transferProperMat_apply, Finset.sum_eq_single (properIdx k)]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [rowTau_apply]; omega) h),
      jointDistProperMat_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [properIdx_val]; omega) h), jointDistMat_def]
    exact jointDistMatGen_diag_eq_one le_rfl (properIdx k)
  · intro j _ hjk
    split_ifs with hlt
    · have hgt : (properIdx k).val < j.val := by
        rw [rowTau_apply] at hlt
        have hne : j.val ≠ (properIdx k).val := fun h ↦ hjk (Fin.ext h)
        omega
      rw [jointDistProperMat_apply]
      split_ifs
      · rw [jointDistMat_def]; exact jointDistMatGen_eq_zero_of_lt hgt
      · rfl
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- At $\delta = 0$, the characteristic polynomial of $T_n(0)$ over any commutative ring $R$ is
$(X - 1)^{n + 2}$ (`rem-recurrence-not-asymptotic`, `mex-recurrences`). -/
theorem charpoly_transferMat_zero_map {R : Type*} [CommRing R] (n : ℕ) :
    ((transferMat n 0).map (Nat.cast : ℕ → R)).charpoly = (Polynomial.X - 1) ^ (n + 2) :=
  charpoly_of_upperTriangular_diag_one
    (fun _ _ h ↦ by rw [Matrix.map_apply, transferMat_zero_upper n h, Nat.cast_zero])
    (fun i ↦ by rw [Matrix.map_apply, transferMat_zero_diag n i, Nat.cast_one])

/-- At $\delta = 0$, the characteristic polynomial of $T'_n(0)$ over any commutative ring $R$ is
$X^2 (X - 1)^n$ (`mex-recurrences`). -/
theorem charpoly_transferProperMat_zero_map {R : Type*} [CommRing R] (n : ℕ) :
    ((transferProperMat n 0).map (Nat.cast : ℕ → R)).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X - 1) ^ n := by
  rw [charpoly_transferProperMat_map]
  congr 1
  exact charpoly_of_upperTriangular_diag_one
    (fun _ _ h ↦ by rw [Matrix.map_apply, transferProperBlock_zero_upper n h, Nat.cast_zero])
    (fun k ↦ by rw [Matrix.map_apply, transferProperBlock_zero_diag n k, Nat.cast_one])

/-! ### Section 4: Cayley–Hamilton Recurrence and Growth Rate (`prop-recurrence`) -/

private lemma cayleyHamilton_vecMul_recurrence {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    (u : Fin m → ℤ) {a : ℕ → ℤ} (ha : ∀ r ≥ 1, a r = ∑ j : Fin m, (u ᵥ* M ^ (r - 1)) j)
    {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ Finset.range (m + 1), M.charpoly.coeff k * a (r + k) = 0 := by
  have hdeg : M.charpoly.natDegree = m := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hch : ∑ k ∈ Finset.range (m + 1), M.charpoly.coeff k • M ^ k = 0 := by
    have h0 : Polynomial.aeval M M.charpoly = 0 := Matrix.aeval_self_charpoly M
    rwa [Polynomial.aeval_eq_sum_range, hdeg] at h0
  have hmul : M ^ (r - 1) * (∑ k ∈ Finset.range (m + 1), M.charpoly.coeff k • M ^ k) = 0 := by
    rw [hch, Matrix.mul_zero]
  have hsum : ∑ j : Fin m,
      (u ᵥ* (M ^ (r - 1) * ∑ k ∈ Finset.range (m + 1), M.charpoly.coeff k • M ^ k)) j = 0 := by
    rw [hmul]; simp
  rw [Finset.mul_sum] at hsum
  calc ∑ k ∈ Finset.range (m + 1), M.charpoly.coeff k * a (r + k)
      = ∑ k ∈ Finset.range (m + 1),
          M.charpoly.coeff k * ∑ j : Fin m, (u ᵥ* M ^ (r - 1 + k)) j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ha (r + k) (by omega), show r + k - 1 = r - 1 + k by omega]
    _ = ∑ k ∈ Finset.range (m + 1),
          ∑ j : Fin m, (u ᵥ* (M ^ (r - 1) * (M.charpoly.coeff k • M ^ k))) j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mul_smul, ← pow_add, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul]
    _ = ∑ j : Fin m,
          ∑ k ∈ Finset.range (m + 1), (u ᵥ* (M ^ (r - 1) * (M.charpoly.coeff k • M ^ k))) j :=
        Finset.sum_comm
    _ = ∑ j : Fin m,
          (u ᵥ* ∑ k ∈ Finset.range (m + 1), (M ^ (r - 1) * (M.charpoly.coeff k • M ^ k))) j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [vecMul, dotProduct, Matrix.sum_apply, Finset.mul_sum]
        exact Finset.sum_comm
    _ = 0 := hsum

/-- **Proposition `prop-recurrence`** (improper linear recurrence): for all $n, \delta \ge 0$ and
$r \ge 1$, the constant-gap count $a_r$ satisfies the linear recurrence determined by the
characteristic polynomial of $T_n(\delta)$. -/
theorem constGapCount_recurrence (n δ r : ℕ) (hr : 1 ≤ r) :
    let P := ((transferMat n δ).map (Nat.cast : ℕ → ℤ)).charpoly
    ∑ k ∈ Finset.range (n + 3), P.coeff k * (constGapCount n δ (r + k) : ℤ) = 0 :=
  cayleyHamilton_vecMul_recurrence ((transferMat n δ).map (Nat.cast : ℕ → ℤ))
    (fun i ↦ (uVec n i : ℤ)) (fun _ h ↦ constGapCount_cast_eq (R := ℤ) n δ h) hr

/-- **Proposition `prop-recurrence`** (proper linear recurrence): for all $n \ge 1$, $\delta \ge 0$,
and $r \ge 1$, the constant-gap proper count $a'_r$ satisfies the linear recurrence determined by
the characteristic polynomial of $T'_n(\delta)$. -/
theorem constGapProperCount_recurrence {n : ℕ} (hn : 1 ≤ n) (δ r : ℕ) (hr : 1 ≤ r) :
    let P' := ((transferProperMat n δ).map (Nat.cast : ℕ → ℤ)).charpoly
    ∑ k ∈ Finset.range (n + 3), P'.coeff k * (constGapProperCount n δ (r + k) : ℤ) = 0 :=
  cayleyHamilton_vecMul_recurrence ((transferProperMat n δ).map (Nat.cast : ℕ → ℤ))
    (fun i ↦ (uProperVec n i : ℤ)) (fun _ h ↦ constGapProperCount_cast_eq (R := ℤ) hn δ h) hr

/-- Row $\tau = -1$ (index `0`) of $T_n(\delta)$ equals $\boldsymbol{u}_n$ (`mex-recurrences`). -/
theorem transferMat_row_zero_eq_uVec (n δ : ℕ) : transferMat n δ 0 = uVec n := by
  ext i'
  rw [transferMat_apply, uVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact ite_eq_left_iff.mpr fun h ↦ absurd (by rw [rowTau_apply, Fin.val_zero]; omega) h

/-- For $\delta \ge 1$, row $\tau = 0$ (index `1`) of $T_n(\delta)$ equals $\boldsymbol{u}_n$
(`mex-recurrences`). -/
theorem transferMat_row_one_eq_uVec (n : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) :
    transferMat n δ 1 = uVec n := by
  ext i'
  rw [transferMat_apply, uVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact ite_eq_left_iff.mpr fun h ↦ absurd (by
    rw [rowTau_apply, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
    omega) h

/-- For $\delta \ge 1$, $T_n(\delta)$ has identical first two rows, so $X$ divides its
characteristic polynomial over any commutative ring $R$ (`mex-recurrences`). -/
theorem X_dvd_charpoly_transferMat {R : Type*} [CommRing R] (n : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) :
    Polynomial.X ∣ ((transferMat n δ).map (Nat.cast : ℕ → R)).charpoly := by
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) R := (transferMat n δ).map (Nat.cast : ℕ → R)
  have hrow : M 0 = M 1 := by
    ext j
    simp only [M, Matrix.map_apply]
    have h0 : transferMat n δ 0 j = uVec n j := congrFun (transferMat_row_zero_eq_uVec n δ) j
    have h1 : transferMat n δ 1 j = uVec n j :=
      congrFun (transferMat_row_one_eq_uVec n hδ) j
    rw [h0, h1]
  have hdet : M.det = 0 := Matrix.det_zero_of_row_eq (Fin.zero_ne_one (n := n)) hrow
  have hcoeff0 : M.charpoly.coeff 0 = 0 := by
    have heval : M.charpoly.eval 0 = 0 := by
      rw [Matrix.eval_charpoly]
      have hsub : Matrix.scalar (Fin (n + 2)) (0 : R) - M = -M := by
        simp [Matrix.scalar_apply]
      rw [hsub, Matrix.det_neg, hdet, mul_zero]
    rwa [Polynomial.coeff_zero_eq_eval_zero]
  exact Polynomial.X_dvd_iff.mpr hcoeff0

/-- **Example `mex-recurrences`** (shortened recurrence for $\delta \ge 1$): since $X$ divides the
characteristic polynomial $P(X)$ of $T_n(\delta)$, the quotient $Q(X) = P(X) / X$ of degree
$n + 1$ annihilates $(a_r)_{r \ge 1}$. -/
theorem constGapCount_short_recurrence (n : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) {r : ℕ} (hr : 1 ≤ r) :
    let P := ((transferMat n δ).map (Nat.cast : ℕ → ℤ)).charpoly
    let Q := P /ₘ Polynomial.X
    ∑ k ∈ Finset.range (n + 2), Q.coeff k * (constGapCount n δ (r + k) : ℤ) = 0 := by
  intro P Q
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ := (transferMat n δ).map (Nat.cast : ℕ → ℤ)
  have hdvd : Polynomial.X ∣ P := X_dvd_charpoly_transferMat (R := ℤ) n hδ
  have hmon : (Polynomial.X : ℤ[X]).Monic := Polynomial.monic_X
  have hPQ : Polynomial.X * Q = P := by
    have hmod : P %ₘ Polynomial.X = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr hdvd
    have hadd := Polynomial.modByMonic_add_div P Polynomial.X
    rwa [hmod, zero_add] at hadd
  have hdegP : P.natDegree = n + 2 := by
    simp [P, Matrix.charpoly_natDegree_eq_dim]
  have hdegQ : Q.natDegree = n + 1 := by
    dsimp [Q]
    rw [Polynomial.natDegree_divByMonic P hmon, hdegP, Polynomial.natDegree_X]
    omega
  have hMQ : M * (∑ k ∈ Finset.range (n + 2), Q.coeff k • M ^ k) = 0 := by
    have haevalQ : ∑ k ∈ Finset.range (n + 2), Q.coeff k • M ^ k = Polynomial.aeval M Q := by
      rw [Polynomial.aeval_eq_sum_range, hdegQ]
    rw [haevalQ]
    calc M * Polynomial.aeval M Q
        = Polynomial.aeval M Polynomial.X * Polynomial.aeval M Q := by rw [Polynomial.aeval_X]
      _ = Polynomial.aeval M (Polynomial.X * Q) := (map_mul _ _ _).symm
      _ = Polynomial.aeval M P := by rw [hPQ]
      _ = 0 := Matrix.aeval_self_charpoly M
  have hmul : M ^ (r - 1) * (M * ∑ k ∈ Finset.range (n + 2), Q.coeff k • M ^ k) = 0 := by
    rw [hMQ, Matrix.mul_zero]
  have he0 : (fun i : Fin (n + 2) ↦ (uVec n i : ℤ)) =
      Pi.single (0 : Fin (n + 2)) (1 : ℤ) ᵥ* M := by
    ext j
    simp only [Matrix.single_vecMul, Pi.smul_apply, smul_eq_mul, one_mul, Matrix.row_apply,
      M, Matrix.map_apply]
    exact congrArg Nat.cast (congrFun (transferMat_row_zero_eq_uVec n δ).symm j)
  have hsum : ∑ j : Fin (n + 2),
      (Pi.single (0 : Fin (n + 2)) (1 : ℤ) ᵥ*
        (M ^ (r - 1) * (M * ∑ k ∈ Finset.range (n + 2), Q.coeff k • M ^ k))) j = 0 := by
    rw [hmul]
    simp
  calc ∑ k ∈ Finset.range (n + 2), Q.coeff k * (constGapCount n δ (r + k) : ℤ)
      = ∑ k ∈ Finset.range (n + 2), Q.coeff k *
          ∑ j : Fin (n + 2), (Pi.single (0 : Fin (n + 2)) (1 : ℤ) ᵥ* M ^ (r + k)) j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [constGapCount_cast_eq (R := ℤ) n δ (by omega : 1 ≤ r + k), he0, Matrix.vecMul_vecMul]
        have hpow : M * M ^ (r + k - 1) = M ^ (r + k) := by
          rw [← pow_succ', show r + k - 1 + 1 = r + k by omega]
        rw [hpow]
    _ = ∑ k ∈ Finset.range (n + 2), ∑ j : Fin (n + 2),
          (Pi.single (0 : Fin (n + 2)) (1 : ℤ) ᵥ*
            (M ^ (r - 1) * (M * (Q.coeff k • M ^ k)))) j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul,
          ← Matrix.mul_assoc, ← pow_succ, ← pow_add,
          show r - 1 + 1 + k = r + k by omega]
    _ = ∑ j : Fin (n + 2), ∑ k ∈ Finset.range (n + 2),
          (Pi.single (0 : Fin (n + 2)) (1 : ℤ) ᵥ*
            (M ^ (r - 1) * (M * (Q.coeff k • M ^ k)))) j := Finset.sum_comm
    _ = ∑ j : Fin (n + 2),
          (Pi.single (0 : Fin (n + 2)) (1 : ℤ) ᵥ*
            (M ^ (r - 1) * (M * ∑ k ∈ Finset.range (n + 2), Q.coeff k • M ^ k))) j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [vecMul, dotProduct, Matrix.sum_apply, Finset.mul_sum]
        exact Finset.sum_comm
    _ = 0 := hsum

private lemma tendsto_const_rpow_inv {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℕ ↦ c ^ ((r : ℝ)⁻¹)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun r : ℕ ↦ ((r : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hrpow : Tendsto (fun r : ℕ ↦ c ^ ((r : ℝ)⁻¹)) atTop (𝓝 (c ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hc.ne').tendsto.comp hinv
  simpa only [Real.rpow_zero] using hrpow

private lemma tendsto_vecMul_pow_sum_rpow {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    {a : ℕ → ℝ} (ha : ∀ r ≥ 1, a r = ∑ j, (u ᵥ* A ^ (r - 1)) j) :
    Tendsto (fun r : ℕ ↦ a r ^ ((r : ℝ)⁻¹)) atTop (𝓝 A.perronRoot) := by
  let : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let AC : Matrix ι ι ℂ := A.map Complex.ofReal
  rw [Matrix.perronRoot_eq_gelfandRadius A]
  have hgelf : Tendsto (fun k : ℕ ↦ ‖AC ^ k‖ ^ ((k : ℝ)⁻¹)) atTop (𝓝 (gelfandRadius AC)) :=
    tendsto_gelfandRadius AC
  set uMin : ℝ := Finset.univ.inf' Finset.univ_nonempty u
  set uMax : ℝ := Finset.univ.sup' Finset.univ_nonempty u
  have huMin_pos : 0 < uMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hu i
  have huMax_pos : 0 < uMax := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (hu i₀).trans_le (Finset.le_sup' u (Finset.mem_univ i₀))
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrow_eq : ∀ k : ℕ, ∀ i : ι,
      ∑ j : ι, (‖((A ^ k).map Complex.ofReal) i j‖₊ : ℝ) = ∑ j : ι, (A ^ k) i j := fun k i ↦
    Finset.sum_congr rfl fun j _ ↦ by
      rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real,
        Real.norm_of_nonneg (pow_apply_nonneg hA k i j)]
  have hnorm_le_sum : ∀ k : ℕ, ‖AC ^ k‖ ≤ ∑ i : ι, ∑ j : ι, (A ^ k) i j := fun k ↦ by
    rw [map_ofReal_pow_eq, Matrix.linfty_opNorm_def]
    have hSnn : 0 ≤ ∑ i : ι, ∑ j : ι, (A ^ k) i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ pow_apply_nonneg hA k i j
    let Snn : ℝ≥0 := ⟨∑ i : ι, ∑ j : ι, (A ^ k) i j, hSnn⟩
    change ((Finset.univ.sup fun i : ι ↦
      ∑ j : ι, ‖((A ^ k).map Complex.ofReal) i j‖₊ : ℝ≥0) : ℝ) ≤ (Snn : ℝ)
    rw [NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, hrow_eq k i]
    exact Finset.single_le_sum (f := fun x : ι ↦ ∑ j : ι, (A ^ k) x j)
      (fun x _ ↦ Finset.sum_nonneg fun j _ ↦ pow_apply_nonneg hA k x j) (Finset.mem_univ i)
  have hsum_le_norm : ∀ k : ℕ,
      ∑ i : ι, ∑ j : ι, (A ^ k) i j ≤ (Fintype.card ι : ℝ) * ‖AC ^ k‖ := fun k ↦ by
    have hrow_le : ∀ i : ι, ∑ j : ι, (A ^ k) i j ≤ ‖AC ^ k‖ := fun i ↦ by
      rw [map_ofReal_pow_eq, Matrix.linfty_opNorm_def, ← hrow_eq k i, ← NNReal.coe_sum]
      exact_mod_cast Finset.le_sup (f := fun x : ι ↦
        ∑ j : ι, ‖((A ^ k).map Complex.ofReal) x j‖₊) (Finset.mem_univ i)
    calc ∑ i : ι, ∑ j : ι, (A ^ k) i j
        ≤ ∑ _i : ι, ‖AC ^ k‖ := Finset.sum_le_sum fun i _ ↦ hrow_le i
      _ = (Fintype.card ι : ℝ) * ‖AC ^ k‖ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsand : ∀ r ≥ 1,
      uMin * ‖AC ^ (r - 1)‖ ≤ a r ∧ a r ≤ (uMax * (Fintype.card ι : ℝ)) * ‖AC ^ (r - 1)‖ := by
    intro r hr
    have ha_rw : a r = ∑ i : ι, u i * ∑ j : ι, (A ^ (r - 1)) i j := by
      rw [ha r hr]; simp only [vecMul, dotProduct, Finset.mul_sum]; exact Finset.sum_comm
    have hrow_nn : ∀ i : ι, 0 ≤ ∑ j : ι, (A ^ (r - 1)) i j := fun i ↦
      Finset.sum_nonneg fun j _ ↦ pow_apply_nonneg hA (r - 1) i j
    constructor
    · calc uMin * ‖AC ^ (r - 1)‖
          ≤ uMin * ∑ i : ι, ∑ j : ι, (A ^ (r - 1)) i j :=
            mul_le_mul_of_nonneg_left (hnorm_le_sum (r - 1)) huMin_pos.le
        _ = ∑ i : ι, uMin * ∑ j : ι, (A ^ (r - 1)) i j := Finset.mul_sum _ _ _
        _ ≤ ∑ i : ι, u i * ∑ j : ι, (A ^ (r - 1)) i j :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (Finset.inf'_le u (Finset.mem_univ i)) (hrow_nn i)
        _ = a r := ha_rw.symm
    · calc a r = ∑ i : ι, u i * ∑ j : ι, (A ^ (r - 1)) i j := ha_rw
        _ ≤ ∑ i : ι, uMax * ∑ j : ι, (A ^ (r - 1)) i j :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (Finset.le_sup' u (Finset.mem_univ i)) (hrow_nn i)
        _ = uMax * ∑ i : ι, ∑ j : ι, (A ^ (r - 1)) i j := (Finset.mul_sum _ _ _).symm
        _ ≤ uMax * ((Fintype.card ι : ℝ) * ‖AC ^ (r - 1)‖) :=
            mul_le_mul_of_nonneg_left (hsum_le_norm (r - 1)) huMax_pos.le
        _ = (uMax * (Fintype.card ι : ℝ)) * ‖AC ^ (r - 1)‖ := by ring
  have hshift : Tendsto (fun r : ℕ ↦ ‖AC ^ (r - 1)‖ ^ ((r : ℝ)⁻¹))
      atTop (𝓝 (gelfandRadius AC)) := by
    have hbase : Tendsto (fun r : ℕ ↦ ‖AC ^ (r - 1)‖ ^ (((r - 1 : ℕ) : ℝ)⁻¹))
        atTop (𝓝 (gelfandRadius AC)) := hgelf.comp (tendsto_sub_atTop_nat 1)
    have hexp : Tendsto (fun r : ℕ ↦ ((r - 1 : ℕ) : ℝ) / (r : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun r : ℕ ↦ (1 : ℝ) - ((r : ℝ)⁻¹)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with r hr
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hr, Nat.cast_one, sub_div, div_self hr0, one_div]
    have hpow : Tendsto
        (fun r : ℕ ↦ (‖AC ^ (r - 1)‖ ^ (((r - 1 : ℕ) : ℝ)⁻¹)) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)))
        atTop (𝓝 ((gelfandRadius AC) ^ (1 : ℝ))) :=
      hbase.rpow hexp (Or.inr zero_lt_one)
    rw [Real.rpow_one] at hpow
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with r hr
    have hm0 : ((r - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Real.rpow_mul (norm_nonneg _),
      show ((r - 1 : ℕ) : ℝ)⁻¹ * (((r - 1 : ℕ) : ℝ) / (r : ℝ)) = (r : ℝ)⁻¹ by field_simp [hm0]]
  have hlo : Tendsto (fun r : ℕ ↦ (uMin * ‖AC ^ (r - 1)‖) ^ ((r : ℝ)⁻¹))
      atTop (𝓝 (gelfandRadius AC)) := by
    have hprod := (tendsto_const_rpow_inv huMin_pos).mul hshift
    rw [one_mul] at hprod
    exact hprod.congr fun r ↦ (Real.mul_rpow huMin_pos.le (norm_nonneg _)).symm
  have hhi : Tendsto (fun r : ℕ ↦ ((uMax * (Fintype.card ι : ℝ)) * ‖AC ^ (r - 1)‖) ^ ((r : ℝ)⁻¹))
      atTop (𝓝 (gelfandRadius AC)) := by
    have hc2 : 0 < uMax * (Fintype.card ι : ℝ) := mul_pos huMax_pos hcard_pos
    have hprod := (tendsto_const_rpow_inv hc2).mul hshift
    rw [one_mul] at hprod
    exact hprod.congr fun r ↦ (Real.mul_rpow hc2.le (norm_nonneg _)).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (by
      filter_upwards [eventually_ge_atTop 1] with r hr
      exact Real.rpow_le_rpow (mul_nonneg huMin_pos.le (norm_nonneg _)) (hsand r hr).1
        (inv_nonneg.mpr (Nat.cast_nonneg r)))
    (by
      filter_upwards [eventually_ge_atTop 1] with r hr
      exact Real.rpow_le_rpow
        ((mul_nonneg huMin_pos.le (norm_nonneg _)).trans (hsand r hr).1)
        (hsand r hr).2 (inv_nonneg.mpr (Nat.cast_nonneg r)))

/-- **Proposition `prop-recurrence`** (improper exponential growth rate): for all $n, \delta \ge 0$,
$a_r^{1/r} \to \lambda(T_n(\delta))$. -/
theorem tendsto_constGapCount_rpow (n δ : ℕ) :
    Tendsto (fun r : ℕ ↦ ((constGapCount n δ r : ℝ) ^ ((r : ℝ)⁻¹)))
      atTop (𝓝 (transferMatReal n δ).perronRoot) :=
  tendsto_vecMul_pow_sum_rpow (fun _ _ ↦ Nat.cast_nonneg _)
    (fun i ↦ Nat.cast_pos.mpr (uVec_pos n i))
    (fun _ hr ↦ constGapCount_cast_eq (R := ℝ) n δ hr)

/-- **Proposition `prop-recurrence`** (proper exponential growth rate): for all $n \ge 1$ and
$\delta \ge 0$, $(a'_r)^{1/r} \to \lambda(T'_n(\delta))$. -/
theorem tendsto_constGapProperCount_rpow {n : ℕ} (hn : 1 ≤ n) (δ : ℕ) :
    Tendsto (fun r : ℕ ↦ ((constGapProperCount n δ r : ℝ) ^ ((r : ℝ)⁻¹)))
      atTop (𝓝 (transferProperMatReal n δ).perronRoot) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [perronRoot_transferProperMatReal_eq_block n δ]
  exact tendsto_vecMul_pow_sum_rpow (fun _ _ ↦ Nat.cast_nonneg _)
    (fun k ↦ Nat.cast_pos.mpr (uProperBlock_pos n k))
    (fun _ hr ↦ constGapProperCount_block_cast_eq (R := ℝ) hn δ hr)

/-! ### Section 5: Zero-Gap Counterexample (`rem-recurrence-not-asymptotic`) -/

private lemma perronRoot_eq_one_of_charpoly_eq_X_sub_one_pow {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hcp : A.charpoly = (Polynomial.X - 1) ^ m) :
    A.perronRoot = 1 := by
  rw [Matrix.perronRoot_def]
  have hcpC : (A.map Complex.ofReal).charpoly = (Polynomial.X - 1) ^ m := by
    have hmap : A.map Complex.ofReal = A.map Complex.ofRealHom := rfl
    rw [hmap, Matrix.charpoly_map A Complex.ofRealHom, hcp]; simp
  have hspec : spectrum ℂ (A.map Complex.ofReal) = {(1 : ℂ)} := by
    ext z
    simp only [Set.mem_singleton_iff, Matrix.mem_spectrum_iff_isRoot_charpoly, hcpC,
      Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, pow_eq_zero_iff (by omega : m ≠ 0), sub_eq_zero]
  rw [spectralRadius, quasispectrum_eq_spectrum_union_zero, hspec, iSup_union]
  simp

/-- At $\delta = 0$, the Perron root of $T_n(0)$ equals $1$ (`rem-recurrence-not-asymptotic`). -/
theorem perronRoot_transferMatReal_zero (n : ℕ) :
    (transferMatReal n 0).perronRoot = 1 :=
  perronRoot_eq_one_of_charpoly_eq_X_sub_one_pow (by omega : 1 ≤ n + 2)
    (charpoly_transferMat_zero_map (R := ℝ) n)

/-- At $\delta = 0$ and $n \ge 1$, the Perron root of the proper principal block of $T'_n(0)$
equals $1$ (`mex-recurrences`, `prop-perron-threshold`). -/
theorem perronRoot_transferProperBlockReal_zero {n : ℕ} (hn : 1 ≤ n) :
    (transferProperBlockReal n 0).perronRoot = 1 :=
  perronRoot_eq_one_of_charpoly_eq_X_sub_one_pow hn
    (charpoly_of_upperTriangular_diag_one
      (fun _ _ h ↦ by rw [transferProperBlockReal_apply, transferProperBlock_zero_upper n h,
        Nat.cast_zero])
      (fun k ↦ by rw [transferProperBlockReal_apply, transferProperBlock_zero_diag n k,
        Nat.cast_one]))

/-- Linear lower bound $r + 1 \le |\mathrm{FF}(n; 0, \dots, 0)|$ at $\delta = 0$
(`rem-recurrence-not-asymptotic`). -/
theorem add_one_le_constGapCount_zero (n r : ℕ) :
    r + 1 ≤ constGapCount n 0 r := by
  classical
  let g : ℕ → (ℤ →₀ ℤ) := fun k ↦
    sumsetMap (constShift r 0)
      (fun i : Fin r ↦ if i.val < k then fVec (⊤ : LowerSet (Finset (Fin n))) else 0)
  have hg_mem : ∀ k ∈ Finset.range (r + 1), g k ∈ FFSet n (constShift r 0) := by
    intro k _
    rw [mem_FFSet_iff]
    refine ⟨fun i : Fin r ↦ if i.val < k then fVec (⊤ : LowerSet (Finset (Fin n))) else 0,
      fun i ↦ ?_, rfl⟩
    dsimp only
    split_ifs
    · exact mem_FSet_iff.mpr ⟨⊤, rfl⟩
    · exact mem_FSet_iff.mpr ⟨⊥, fVec_bot n⟩
  have hg_eval : ∀ k ≤ r, g k 0 = (k : ℤ) := by
    intro k hk
    have h0 : g k 0 = ∑ i : Fin r, if i.val < k then (1 : ℤ) else 0 := by
      simp only [g, sumsetMap_apply, constShift_apply, mul_zero, Nat.cast_zero, sub_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs
      · simpa using fVec_top_apply_natCast n 0
      · rfl
    rw [h0, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun i : Fin r ↦ i.val < k).card = (Finset.range k).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro m hm
        have hmk : m < k := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
    rw [hcard, Finset.card_range]
  have hg_inj : Set.InjOn g (Finset.range (r + 1) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 := hg_eval k₁ (by simp only [Finset.mem_coe, Finset.mem_range] at hk₁; omega)
    have h2 := hg_eval k₂ (by simp only [Finset.mem_coe, Finset.mem_range] at hk₂; omega)
    have h0 : g k₁ 0 = g k₂ 0 := congrArg (fun f : ℤ →₀ ℤ ↦ f 0) heq
    omega
  calc r + 1 = (Finset.range (r + 1)).card := (Finset.card_range (r + 1)).symm
    _ = ((Finset.range (r + 1)).image g).card := (Finset.card_image_of_injOn hg_inj).symm
    _ ≤ (FFSet n (constShift r 0)).card := Finset.card_le_card (Finset.image_subset_iff.mpr hg_mem)
    _ = constGapCount n 0 r := rfl

/-- **Remark `rem-recurrence-not-asymptotic`**: at $\delta = 0$, there is no constant $K$ with
$a_r \sim K \lambda^r$. -/
theorem not_exists_asymptotic_const_at_zero (n : ℕ) :
    ¬ ∃ K : ℝ, Tendsto
      (fun r : ℕ ↦ (constGapCount n 0 r : ℝ) / (K * (transferMatReal n 0).perronRoot ^ r))
      atTop (𝓝 1) := by
  rintro ⟨K, hK⟩
  simp only [perronRoot_transferMatReal_zero, one_pow, mul_one] at hK
  rcases lt_trichotomy K 0 with hKneg | rfl | hKpos
  · obtain ⟨r, hr⟩ := (hK.eventually (Ioi_mem_nhds zero_lt_one)).exists
    have hpos : (0 : ℝ) < (constGapCount n 0 r : ℝ) := by
      have h1 : (r + 1 : ℝ) ≤ (constGapCount n 0 r : ℝ) := by
        exact_mod_cast add_one_le_constGapCount_zero n r
      linarith
    have hneg : (constGapCount n 0 r : ℝ) / K < 0 := div_neg_of_pos_of_neg hpos hKneg
    linarith
  · simp only [div_zero] at hK
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hK
    norm_num at h01
  · have hev : ∀ᶠ r : ℕ in atTop, (constGapCount n 0 r : ℝ) / K < 2 :=
      hK.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨R, hR⟩ := hev
    let r : ℕ := max R (Nat.ceil (2 * K))
    have hlt := hR r (le_max_left _ _)
    have hge1 : (r + 1 : ℝ) ≤ (constGapCount n 0 r : ℝ) := by
      exact_mod_cast add_one_le_constGapCount_zero n r
    have hge2 : 2 * K ≤ (r : ℝ) :=
      (Nat.le_ceil (2 * K)).trans (by exact_mod_cast le_max_right R (Nat.ceil (2 * K)))
    have hge3 : 2 < (constGapCount n 0 r : ℝ) / K := by rw [lt_div_iff₀ hKpos]; linarith
    linarith

/-! ### Section 6: Positive-Gap Exponential Asymptotics (`prop-growth-constant`) -/

private lemma exists_asymptotic_of_isPrimitive {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsPrimitive) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    {a : ℕ → ℝ} (ha : ∀ r ≥ 1, a r = ∑ j, (u ᵥ* A ^ (r - 1)) j) :
    let lam := A.perronRoot
    ∃ K > 0, ∃ ϱ ∈ Set.Ico (0 : ℝ) lam,
      (fun r : ℕ ↦ a r - K * lam ^ r) =O[atTop] (fun r : ℕ ↦ ϱ ^ r) ∧
      Tendsto (fun r : ℕ ↦ a r / (K * lam ^ r)) atTop (𝓝 1) := by
  intro lam
  obtain ⟨r0, hr0_pos, hr0_eq, v, w, hv, hw, _, ρ, hρ, C, hC, _, _, _, _, _, _, hexp, _⟩ :=
    hA.exists_perronProjection_exp_bound
  have hlam_eq : lam = r0 := hr0_eq.symm
  have hlam_pos : 0 < lam := hlam_eq ▸ hr0_pos
  set S : ℝ := ∑ i : ι, ∑ j : ι, u i * (v i * w j)
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i _ ↦ Finset.sum_pos
      (fun j _ ↦ mul_pos (hu i) (mul_pos (hv i) (hw j))) Finset.univ_nonempty)
      Finset.univ_nonempty
  set K : ℝ := lam⁻¹ * S
  have hK_pos : 0 < K := mul_pos (inv_pos.mpr hlam_pos) hS_pos
  set ϱ : ℝ := ρ * lam
  have hϱ_pos : 0 < ϱ := mul_pos hρ.1 hlam_pos
  have hϱ_mem : ϱ ∈ Set.Ico (0 : ℝ) lam := ⟨hϱ_pos.le, by nlinarith [hρ.2]⟩
  set Usum : ℝ := ∑ i : ι, u i
  set M : ℝ := C * (Fintype.card ι : ℝ) * Usum * ϱ⁻¹
  have hbound : ∀ r ≥ 2, |a r - K * lam ^ r| ≤ M * ϱ ^ r := by
    intro r hr
    set m : ℕ := r - 1
    have hrm : r = m + 1 := by omega
    have hpow_entry : ∀ i j : ι, (A ^ m) i j = lam ^ m * ((lam⁻¹ • A) ^ m) i j := fun i j ↦ by
      rw [_root_.smul_pow, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hlam_pos.ne', one_pow, one_mul]
    have hK_pow : K * lam ^ r = lam ^ m * S := by
      rw [hrm, pow_succ']; dsimp [K]; field_simp [hlam_pos.ne']
    have ha_rw : a r = lam ^ m * ∑ i : ι, ∑ j : ι, u i * ((lam⁻¹ • A) ^ m) i j := by
      rw [ha r (by omega), Finset.mul_sum]
      calc ∑ j : ι, (u ᵥ* A ^ m) j
          = ∑ i : ι, ∑ j : ι, u i * (A ^ m) i j := by
            simp only [vecMul, dotProduct]; exact Finset.sum_comm
        _ = ∑ i : ι, lam ^ m * ∑ j : ι, u i * ((lam⁻¹ • A) ^ m) i j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [hpow_entry i j]; ring
    have hdiff : a r - K * lam ^ r =
        lam ^ m * ∑ i : ι, ∑ j : ι, u i * (((lam⁻¹ • A) ^ m) i j - v i * w j) := by
      rw [ha_rw, hK_pow, ← mul_sub]; congr 1; dsimp [S]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hentry := (hexp m (by omega)).2
    have habs : |a r - K * lam ^ r| ≤
        lam ^ m * (Usum * ((Fintype.card ι : ℝ) * (C * ρ ^ m))) := by
      rw [hdiff, abs_mul, abs_of_nonneg (pow_nonneg hlam_pos.le m)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam_pos.le m)
      calc |∑ i : ι, ∑ j : ι, u i * (((lam⁻¹ • A) ^ m) i j - v i * w j)|
          ≤ ∑ i : ι, |∑ j : ι, u i * (((lam⁻¹ • A) ^ m) i j - v i * w j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : ι, ∑ j : ι, |u i * (((lam⁻¹ • A) ^ m) i j - v i * w j)| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : ι, ∑ _j : ι, u i * (C * ρ ^ m) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_of_pos (hu i)]
            refine mul_le_mul_of_nonneg_left ?_ (hu i).le
            simpa only [← hlam_eq, Matrix.vecMulVec_apply] using hentry i j
        _ = Usum * ((Fintype.card ι : ℝ) * (C * ρ ^ m)) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Usum]
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have heq_rhs : lam ^ m * (Usum * ((Fintype.card ι : ℝ) * (C * ρ ^ m))) = M * ϱ ^ r := by
      rw [hrm, pow_succ', show ϱ ^ m = ρ ^ m * lam ^ m by rw [mul_pow]]
      dsimp [M]; field_simp [hϱ_pos.ne']
    linarith
  refine ⟨K, hK_pos, ϱ, hϱ_mem, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound M ?_
    filter_upwards [eventually_ge_atTop 2] with r hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hϱ_pos.le r)]
    exact hbound r hr
  · have hsub0 : Tendsto (fun r : ℕ ↦ a r / (K * lam ^ r) - 1) atTop (𝓝 0) := by
      have hdom : Tendsto (fun r : ℕ ↦ (M / K) * ρ ^ r) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul (M / K)
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_ge_atTop 2] with r hr
      have hden_pos : 0 < K * lam ^ r := mul_pos hK_pos (pow_pos hlam_pos r)
      rw [Real.norm_eq_abs, show a r / (K * lam ^ r) - 1 = (a r - K * lam ^ r) / (K * lam ^ r) by
        field_simp [hden_pos.ne'], abs_div, abs_of_pos hden_pos]
      calc |a r - K * lam ^ r| / (K * lam ^ r)
          ≤ (M * ϱ ^ r) / (K * lam ^ r) := div_le_div_of_nonneg_right (hbound r hr) hden_pos.le
        _ = (M / K) * ρ ^ r := by
          dsimp [ϱ]; rw [mul_pow]; field_simp [hK_pos.ne', (pow_pos hlam_pos r).ne']
    simpa only [sub_add_cancel, zero_add] using hsub0.add (tendsto_const_nhds (x := (1 : ℝ)))

/-- **Proposition `prop-growth-constant`** (improper positive-gap asymptotic): for every $n \ge 0$
and $\delta \ge 1$, there exist $K > 0$ and $\varrho \in [0, \lambda)$ such that
$a_r = K \lambda^r + O(\varrho^r)$ and $a_r / (K \lambda^r) \to 1$. -/
theorem constGapCount_asymptotic (n : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) :
    let lam := (transferMatReal n δ).perronRoot
    ∃ K > 0, ∃ ϱ ∈ Set.Ico (0 : ℝ) lam,
      (fun r : ℕ ↦ (constGapCount n δ r : ℝ) - K * lam ^ r) =O[atTop] (fun r : ℕ ↦ ϱ ^ r) ∧
      Tendsto (fun r : ℕ ↦ (constGapCount n δ r : ℝ) / (K * lam ^ r)) atTop (𝓝 1) :=
  exists_asymptotic_of_isPrimitive (isPrimitive_transferMatReal n hδ)
    (fun i ↦ Nat.cast_pos.mpr (uVec_pos n i))
    (fun _ hr ↦ constGapCount_cast_eq (R := ℝ) n δ hr)

/-- **Proposition `prop-growth-constant`** (proper positive-gap asymptotic): for every $n \ge 1$
and $\delta \ge 1$, there exist $K > 0$ and $\varrho \in [0, \lambda_{\mathrm{pr}})$ such that
$a'_r = K \lambda_{\mathrm{pr}}^r + O(\varrho^r)$ and
$a'_r / (K \lambda_{\mathrm{pr}}^r) \to 1$. -/
theorem constGapProperCount_asymptotic {n δ : ℕ} (hn : 1 ≤ n) (hδ : 1 ≤ δ) :
    let lam := (transferProperMatReal n δ).perronRoot
    ∃ K > 0, ∃ ϱ ∈ Set.Ico (0 : ℝ) lam,
      (fun r : ℕ ↦ (constGapProperCount n δ r : ℝ) - K * lam ^ r) =O[atTop]
        (fun r : ℕ ↦ ϱ ^ r) ∧
      Tendsto (fun r : ℕ ↦ (constGapProperCount n δ r : ℝ) / (K * lam ^ r)) atTop (𝓝 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  dsimp only
  rw [perronRoot_transferProperMatReal_eq_block n δ]
  exact exists_asymptotic_of_isPrimitive (isPrimitive_transferProperBlockReal hn hδ)
    (fun k ↦ Nat.cast_pos.mpr (uProperBlock_pos n k))
    (fun _ hr ↦ constGapProperCount_block_cast_eq (R := ℝ) hn δ hr)

/-! ### Section 7: Exact Perron-Root Thresholds (`prop-perron-threshold`) -/

private lemma two_le_card_FSet (n : ℕ) : 2 ≤ (FSet n).card := by
  have h0 : (0 : ℤ →₀ ℤ) ∈ FSet n := mem_FSet_iff.mpr ⟨⊥, fVec_bot n⟩
  have h1 : fVec (⊤ : LowerSet (Finset (Fin n))) ∈ FSet n := mem_FSet_iff.mpr ⟨⊤, rfl⟩
  have hne : (0 : ℤ →₀ ℤ) ≠ fVec (⊤ : LowerSet (Finset (Fin n))) := by
    intro h
    have hv := congrArg (fun f : ℤ →₀ ℤ ↦ f 0) h
    have htop0 : fVec (⊤ : LowerSet (Finset (Fin n))) 0 = 1 := by
      simpa using fVec_top_apply_natCast n 0
    simp [htop0] at hv
  exact Finset.card_pair hne ▸
    Finset.card_le_card (Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr h1))

private lemma sum_uProperBlock {n : ℕ} (hn : 1 ≤ n) :
    ∑ k : Fin n, uProperBlock n k = (SProper n).card := by
  rw [← sum_uProperVec hn,
    sum_fin_add_two_eq_sum_properIdx (uProperVec n)
      (by rw [uProperVec_def]; exact uProperVecGen_zero n n)
      (by rw [uProperVec_def]; exact uProperVecGen_one n n)]
  simp only [uProperBlock_apply]

private lemma two_le_card_SProper {n : ℕ} (hn : 2 ≤ n) : 2 ≤ (SProper n).card := by
  let s1 : ℤ →₀ ℤ := fVec (fullSkeleton n 1)
  let s2 : ℤ →₀ ℤ := fVec (fullSkeleton n 2)
  have hs1 : s1 ∈ SProper n := by
    rw [mem_SProper_iff]
    exact ⟨mem_FSet_iff.mpr ⟨fullSkeleton n 1, rfl⟩,
      by simpa [s1] using fVec_fullSkeleton_apply_natCast n 1 0,
      by simpa [s1] using fVec_fullSkeleton_apply_natCast n 1 1⟩
  have hs2 : s2 ∈ SProper n := by
    rw [mem_SProper_iff]
    exact ⟨mem_FSet_iff.mpr ⟨fullSkeleton n 2, rfl⟩,
      by simpa [s2] using fVec_fullSkeleton_apply_natCast n 2 0,
      by simpa [s2] using fVec_fullSkeleton_apply_natCast n 2 1⟩
  have hne : s1 ≠ s2 := by
    intro h
    have hv := congrArg (fun f : ℤ →₀ ℤ ↦ f 2) h
    have h1 : s1 2 = 0 := by simpa [s1] using fVec_fullSkeleton_apply_natCast n 1 2
    have h2 : s2 2 = (n.choose 2 : ℤ) := by
      simpa [s2] using fVec_fullSkeleton_apply_natCast n 2 2
    have hpos : 0 < n.choose 2 := Nat.choose_pos hn
    omega
  exact Finset.card_pair hne ▸
    Finset.card_le_card (Finset.insert_subset hs1 (Finset.singleton_subset_iff.mpr hs2))

private lemma perronRoot_lt_of_rowSum_le_of_exists_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {c : ℝ}
    (hle : ∀ i, ∑ j, A i j ≤ c) (hlt : ∃ i, ∑ j, A i j < c) :
    A.perronRoot < c := by
  obtain ⟨r, _, hr_eq, _, w, _, hw, _, hAw, _⟩ := hA.exists_normalized_perron_eigenvectors
  rw [mulVec_transpose, hr_eq] at hAw
  have hw_sum_pos : 0 < ∑ i, w i := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  obtain ⟨i₀, hi₀⟩ := hlt
  have hsum_lt : A.perronRoot * ∑ i, w i < c * ∑ i, w i := by
    calc A.perronRoot * ∑ i, w i
        = (w ᵥ* A) ⬝ᵥ (fun _ ↦ (1 : ℝ)) := by
          rw [hAw, smul_dotProduct, smul_eq_mul]; simp [dotProduct]
      _ = w ⬝ᵥ (A *ᵥ (fun _ ↦ (1 : ℝ))) := (dotProduct_mulVec w A _).symm
      _ = ∑ i, w i * ∑ j, A i j := by simp [dotProduct, mulVec]
      _ < ∑ i, w i * c := Finset.sum_lt_sum
          (fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hw i).le)
          ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hi₀ (hw i₀)⟩
      _ = c * ∑ i, w i := by rw [← Finset.sum_mul, mul_comm]
  exact lt_of_mul_lt_mul_right hsum_lt hw_sum_pos.le

/-- **Proposition `prop-perron-threshold`** (improper saturation): for $\delta \ge n + 1$,
$\lambda(T_n(\delta)) = |\mathcal{F}_n|$ (`eq:perron-threshold`). -/
theorem perronRoot_transferMatReal_eq_card_FSet {n δ : ℕ} (hδ : n + 1 ≤ δ) :
    (transferMatReal n δ).perronRoot = ((FSet n).card : ℝ) := by
  have hirr := isIrreducible_transferMatReal n (by omega : 1 ≤ δ)
  have hsat : transferMat n δ = Matrix.vecMulVec (onesVec n) (uVec n) := by
    rw [transferMat_def, uVec_def]; exact transferMatGen_eq_of_ge hδ
  have heig : transferMatReal n δ *ᵥ (fun _ ↦ (1 : ℝ)) =
      ((FSet n).card : ℝ) • (fun _ ↦ (1 : ℝ)) := by
    ext i
    simp only [mulVec, dotProduct, transferMatReal_apply, hsat, Matrix.vecMulVec_apply,
      onesVec_apply, one_mul, mul_one, Pi.smul_apply, smul_eq_mul, ← Nat.cast_sum, sum_uVec]
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr (Nat.cast_nonneg _)
    (fun _ ↦ one_pos) heig

/-- **Proposition `prop-perron-threshold`** (strict inequality below improper threshold): for
$\delta \le n$, $\lambda(T_n(\delta)) < |\mathcal{F}_n|$. -/
theorem perronRoot_transferMatReal_lt_card_FSet {n δ : ℕ} (hδ : δ ≤ n) :
    (transferMatReal n δ).perronRoot < ((FSet n).card : ℝ) := by
  rcases Nat.eq_zero_or_pos δ with rfl | hδ_pos
  · rw [perronRoot_transferMatReal_zero]
    have h2 : (2 : ℝ) ≤ ((FSet n).card : ℝ) := by exact_mod_cast two_le_card_FSet n
    linarith
  · have hirr := isIrreducible_transferMatReal n hδ_pos
    have hsat : transferMat n (n + 1) = Matrix.vecMulVec (onesVec n) (uVec n) := by
      rw [transferMat_def, uVec_def]; exact transferMatGen_eq_of_ge le_rfl
    have hle_entry : ∀ i j : Fin (n + 2), transferMat n δ i j ≤ uVec n j := fun i j ↦ by
      have hm := transferMat_mono (n := n) (by omega : δ ≤ n + 1) i j
      simpa only [hsat, Matrix.vecMulVec_apply, onesVec_apply, one_mul] using hm
    have hrow_le : ∀ i : Fin (n + 2), ∑ j, transferMatReal n δ i j ≤ ((FSet n).card : ℝ) := by
      intro i; rw [← sum_uVec n]; simp only [transferMatReal_apply]
      exact_mod_cast Finset.sum_le_sum fun j _ ↦ hle_entry i j
    have hlast_zero : transferMat n δ (Fin.last (n + 1)) 0 = 0 := by
      have hnot : ¬ 0 < transferMat n δ (Fin.last (n + 1)) 0 := by
        rw [transferMat_pos_iff]; simp only [rowTau_apply, Fin.val_last, Fin.val_zero]; omega
      omega
    have hrow_lt : ∑ j, transferMatReal n δ (Fin.last (n + 1)) j < ((FSet n).card : ℝ) := by
      rw [← sum_uVec n]; simp only [transferMatReal_apply]
      exact_mod_cast Finset.sum_lt_sum (fun j _ ↦ hle_entry _ j)
        ⟨0, Finset.mem_univ 0, by rw [hlast_zero, uVec_zero]; norm_num⟩
    exact perronRoot_lt_of_rowSum_le_of_exists_lt hirr hrow_le ⟨Fin.last (n + 1), hrow_lt⟩

/-- **Proposition `prop-perron-threshold`** (improper exact threshold equivalence):
$\lambda(T_n(\delta)) = |\mathcal{F}_n| \iff \delta \ge n + 1$. -/
theorem perronRoot_transferMatReal_eq_card_FSet_iff (n δ : ℕ) :
    (transferMatReal n δ).perronRoot = ((FSet n).card : ℝ) ↔ n + 1 ≤ δ :=
  ⟨fun heq ↦ by
      by_contra hlt
      exact (perronRoot_transferMatReal_lt_card_FSet (by omega : δ ≤ n)).ne heq,
    perronRoot_transferMatReal_eq_card_FSet⟩

/-- **Proposition `prop-perron-threshold`** (proper saturation): for $n \ge 1$ and
$\delta \ge n - 1$, $\lambda(T'_n(\delta)) = |S_n|$ (`eq:perron-threshold-pr`). -/
theorem perronRoot_transferProperMatReal_eq_card_SProper {n δ : ℕ} (hn : 1 ≤ n)
    (hδ : n - 1 ≤ δ) :
    (transferProperMatReal n δ).perronRoot = ((SProper n).card : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [perronRoot_transferProperMatReal_eq_block n δ]
  have hirr : (transferProperBlockReal n δ).IsIrreducible := by
    by_cases hn1 : n = 1
    · subst hn1
      rw [isIrreducible_iff_forall_transGen (A := transferProperBlockReal 1 δ)
        (fun _ _ ↦ Nat.cast_nonneg _)]
      intro i j; fin_cases i; fin_cases j
      exact Relation.TransGen.single ((transferProperBlockReal_pos_iff 1 δ 0 0).mpr (by omega))
    · exact isIrreducible_transferProperBlockReal hn (by omega : 1 ≤ δ)
  have hsat : transferProperBlock n δ = Matrix.vecMulVec (onesBlock n) (uProperBlock n) := by
    ext k k'
    rw [transferProperBlock_def, transferProperBlockGen_eq_of_ge hδ]
    simp [Matrix.vecMulVec_apply, uProperBlock_apply, uProperVec_def]
  have heig : transferProperBlockReal n δ *ᵥ (fun _ ↦ (1 : ℝ)) =
      ((SProper n).card : ℝ) • (fun _ ↦ (1 : ℝ)) := by
    ext k
    simp only [mulVec, dotProduct, transferProperBlockReal_apply, hsat, Matrix.vecMulVec_apply,
      onesBlock_apply, one_mul, mul_one, Pi.smul_apply, smul_eq_mul, ← Nat.cast_sum,
      sum_uProperBlock hn]
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr (Nat.cast_nonneg _)
    (fun _ ↦ one_pos) heig

/-- **Proposition `prop-perron-threshold`** (strict inequality below proper threshold): for
$\delta + 1 < n$, $\lambda(T'_n(\delta)) < |S_n|$. -/
theorem perronRoot_transferProperMatReal_lt_card_SProper {n δ : ℕ} (hδ : δ + 1 < n) :
    (transferProperMatReal n δ).perronRoot < ((SProper n).card : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  rw [perronRoot_transferProperMatReal_eq_block n δ]
  rcases Nat.eq_zero_or_pos δ with rfl | hδ_pos
  · rw [perronRoot_transferProperBlockReal_zero hn1]
    have h2 : (2 : ℝ) ≤ ((SProper n).card : ℝ) := by exact_mod_cast two_le_card_SProper hn2
    linarith
  · have hirr := isIrreducible_transferProperBlockReal hn1 hδ_pos
    have hle_entry : ∀ k k' : Fin n, transferProperBlock n δ k k' ≤ uProperBlock n k' := by
      intro k k'
      have hm := transferProperMatGen_mono (n := n) (p := n) (by omega : δ ≤ n - 1)
        (properIdx k) (properIdx k')
      have hsat : transferProperBlockGen n n (n - 1) k k' = uProperBlockGen n n k' := by
        rw [transferProperBlockGen_eq_of_ge le_rfl]
        simp [Matrix.vecMulVec_apply]
      rw [transferProperBlock_apply, transferProperMat_def]
      rw [transferProperBlockGen_apply, uProperBlockGen_apply] at hsat
      exact hm.trans_eq (by simpa only [uProperBlock_apply, uProperVec_def] using hsat)
    have hrow_le : ∀ k : Fin n,
        ∑ k', transferProperBlockReal n δ k k' ≤ ((SProper n).card : ℝ) := by
      intro k; rw [← sum_uProperBlock hn1]; simp only [transferProperBlockReal_apply]
      exact_mod_cast Finset.sum_le_sum fun k' _ ↦ hle_entry k k'
    let kLast : Fin n := ⟨n - 1, by omega⟩
    let kZero : Fin n := ⟨0, hn1⟩
    have hzero : transferProperBlock n δ kLast kZero = 0 := by
      have hnot : ¬ 0 < transferProperBlock n δ kLast kZero := by
        rw [transferProperBlock_pos_iff]; dsimp [kLast, kZero]; omega
      omega
    have hrow_lt : ∑ k', transferProperBlockReal n δ kLast k' < ((SProper n).card : ℝ) := by
      rw [← sum_uProperBlock hn1]; simp only [transferProperBlockReal_apply]
      exact_mod_cast Finset.sum_lt_sum (fun k' _ ↦ hle_entry kLast k')
        ⟨kZero, Finset.mem_univ kZero, by rw [hzero]; exact uProperBlock_pos n kZero⟩
    exact perronRoot_lt_of_rowSum_le_of_exists_lt hirr hrow_le ⟨kLast, hrow_lt⟩

/-- **Proposition `prop-perron-threshold`** (proper exact threshold equivalence): for $n \ge 1$,
$\lambda(T'_n(\delta)) = |S_n| \iff \delta \ge n - 1$. -/
theorem perronRoot_transferProperMatReal_eq_card_SProper_iff {n : ℕ} (hn : 1 ≤ n) (δ : ℕ) :
    (transferProperMatReal n δ).perronRoot = ((SProper n).card : ℝ) ↔ n - 1 ≤ δ :=
  ⟨fun heq ↦ by
      by_contra hlt
      exact (perronRoot_transferProperMatReal_lt_card_SProper (by omega : δ + 1 < n)).ne heq,
    perronRoot_transferProperMatReal_eq_card_SProper hn⟩

end

end Papers.arxiv_2610_14985
