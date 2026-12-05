module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Pedon, "Analytical properties of
   $q$-metallic numbers", arXiv:2604.19898 (v2), https://arxiv.org/abs/2604.19898. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# `q`-Metallic Polynomials, Root Simplicity, Ren's Bounds, and Dominant Singularities

This module formalizes Section 2.2 (`R_n`, `P_n`, `Q_n` and Ren's convergence-radius inequality)
and Section 5 of Emmanuel Pedon, *Analytical properties of `q`-metallic
numbers* (`arXiv:2604.19898v2`). All results are proved under standard Lean axioms.

## Source correspondence

* `q-metallic_AX_2026-09-24.tex` (`arXiv:2604.19898v2`):
  - `\label{sec-metallicdef}` (`\eqref{defRn}`, `\eqref{defPn}`, `\eqref{Pn(q)}`, `\eqref{Qn(q)}`,
    `\eqref{rhon}`, L512–552) and `\eqref{Pn(q)2}` (L738–745).
  - `\label{sec-asymptotics}` & `\label{lem-dominant}` (L1119–1231).

## Formalization notes

Companion discrepancy witnesses for Lemma 5.1 (`n = 2, 3`) are formalized in `SmallMetallicRoots`:

* `\eqref{delta}` (L1196) prints `/ 4` in place of `/ 2` (`deltaSilverLiteral_sq_ne`).
* Lemma 5.1(3) (L1160–1161, L1211–1212) includes extra factors of `3` in `z` and reverses the
  conjugate sign relative to `\eqref{q1bronze}` (`zBronzeLiteral_cubic_ne`, `q3Literal_erratum`).
-/

public section

namespace Papers.arxiv_2604_19898

open scoped Polynomial

private theorem finset_sum_coeff (s : Finset ℕ) (f : ℕ → ℤ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := map_sum (Polynomial.lcoeff ℤ k) f s

private theorem coeff_Icc_single {a b k : ℕ} (c : ℕ → ℤ) :
    (∑ j ∈ Finset.Icc a b, (Polynomial.C (c j) * Polynomial.X ^ j : ℤ[X])).coeff k =
      if a ≤ k ∧ k ≤ b then c k else 0 := by
  rw [finset_sum_coeff]; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_Icc]

private theorem norm_eq_one_of_cyc {z : ℂ} (h : 1 - z + z ^ 2 = 0) : ‖z‖ = 1 := by
  have hz3 : z ^ 3 = -1 := by linear_combination (1 + z) * h
  have hn3 : ‖z‖ ^ 3 = 1 ^ 3 := by rw [← norm_pow, hz3, norm_neg, norm_one, one_pow]
  exact (pow_left_inj₀ (norm_nonneg z) zero_le_one (by norm_num)).mp hn3

private theorem cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [show (1 / 2 : ℂ) = ((2 : ℕ)⁻¹ : ℂ) by norm_num]
  exact Complex.cpow_nat_inv_pow w two_ne_zero

private theorem aeval_ofNat_eq (z : ℂ) (n : ℕ) [n.AtLeastTwo] :
    Polynomial.aeval z (OfNat.ofNat n : ℤ[X]) = OfNat.ofNat n := by
  simpa only [eq_intCast] using map_ofNat (Polynomial.aeval z : ℤ[X] →ₐ[ℤ] ℂ) n

private theorem ofReal_sqrt_sq (n : ℕ) [n.AtLeastTwo] :
    (Real.sqrt (OfNat.ofNat n) : ℂ) ^ 2 = OfNat.ofNat n := by
  have hnn : (0 : ℝ) ≤ OfNat.ofNat n := by
    change (0 : ℝ) ≤ ((OfNat.ofNat n : ℕ) : ℝ); exact Nat.cast_nonneg _
  rw [← Complex.ofReal_pow, Real.sq_sqrt hnn]; norm_cast

/-! ### `q`-Metallic Polynomials in `ℤ[X]` -/

/-- The polynomial `q`-integer `[n]_X = ∑_{i=0}^{n-1} X^i` in `ℤ[X]`. -/
noncomputable def qIntPoly (n : ℕ) : ℤ[X] := QAnalogue.polyQInt ℤ n

/-- Definitional unfolding of `qIntPoly`. -/
theorem qIntPoly_def (n : ℕ) : qIntPoly n = QAnalogue.polyQInt ℤ n := by rfl

/-- Explicit geometric-sum form of `qIntPoly`. -/
theorem qIntPoly_eq_sum (n : ℕ) : qIntPoly n = ∑ i ∈ Finset.range n, Polynomial.X ^ i := by
  rw [qIntPoly_def, QAnalogue.polyQInt_def, QAnalogue.qInt_def]

@[simp, grind =] theorem qIntPoly_zero : qIntPoly 0 = 0 := by
  rw [qIntPoly_def, QAnalogue.polyQInt_zero]

@[simp, grind =] theorem qIntPoly_one : qIntPoly 1 = 1 := by
  rw [qIntPoly_def, QAnalogue.polyQInt_one]

/-- Right recurrence `[n + 1]_X = [n]_X + X^n`. -/
theorem qIntPoly_succ (n : ℕ) : qIntPoly (n + 1) = qIntPoly n + Polynomial.X ^ n := by
  rw [qIntPoly_def, qIntPoly_def, QAnalogue.polyQInt_succ]

/-- Left recurrence `[n + 1]_X = 1 + X [n]_X`. -/
theorem qIntPoly_succ' (n : ℕ) : qIntPoly (n + 1) = 1 + Polynomial.X * qIntPoly n := by
  rw [qIntPoly_def, qIntPoly_def, QAnalogue.polyQInt_def, QAnalogue.polyQInt_def,
    QAnalogue.qInt_succ']

/-- Coefficient formula for `qIntPoly`. -/
theorem coeff_qIntPoly (n k : ℕ) : (qIntPoly n).coeff k = if k < n then 1 else 0 := by
  rw [qIntPoly_eq_sum, finset_sum_coeff]
  simp only [Polynomial.coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]

/-- Telescoping identity `(1 - X) [n]_X = 1 - X^n` in `ℤ[X]`. -/
theorem one_sub_X_mul_qIntPoly (n : ℕ) : (1 - Polynomial.X) * qIntPoly n = 1 - Polynomial.X ^ n :=
  QAnalogue.one_sub_mul_qInt (Polynomial.X : ℤ[X]) n

@[simp, grind =] theorem aeval_qIntPoly {A : Type*} [Ring A] [Algebra ℤ A] (z : A) (n : ℕ) :
    Polynomial.aeval z (qIntPoly n) = QAnalogue.qInt z n := QAnalogue.aeval_polyQInt z n

/-- The `q`-metallic polynomial `R_n(X) = X [n]_X + (X^n + 1)(X - 1)` in `ℤ[X]`. -/
noncomputable def qMetallicR (n : ℕ) : ℤ[X] :=
  Polynomial.X * qIntPoly n + (Polynomial.X ^ n + 1) * (Polynomial.X - 1)

/-- Definitional unfolding of `qMetallicR`. -/
theorem qMetallicR_def (n : ℕ) :
    qMetallicR n = Polynomial.X * qIntPoly n + (Polynomial.X ^ n + 1) * (Polynomial.X - 1) := by
  rfl

/-- Explicit `n = 1` formula `R_1(X) = -1 + X + X^2`. -/
theorem qMetallicR_one : qMetallicR 1 = -1 + Polynomial.X + Polynomial.X ^ 2 := by
  rw [qMetallicR_def, qIntPoly_one]; ring

/-- Explicit `n = 2` formula `R_2(X) = -1 + 2X + X^3`. -/
theorem qMetallicR_two : qMetallicR 2 = -1 + 2 * Polynomial.X + Polynomial.X ^ 3 := by
  rw [qMetallicR_def, qIntPoly_succ, qIntPoly_one]; ring

/-- Constant term of `R_n` for `n ≥ 1`. -/
theorem coeff_qMetallicR_zero {n : ℕ} (hn : 1 ≤ n) : (qMetallicR n).coeff 0 = -1 := by
  simp [qMetallicR_def, Polynomial.mul_coeff_zero, eq_comm (a := (0 : ℕ)), show n ≠ 0 by omega]

private theorem coeff_qMetallicR {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (qMetallicR n).coeff k = if k = 0 then -1 else if k = 1 then if n = 1 then 1 else 2
      else if k < n then 1 else if k = n + 1 then 1 else 0 := by
  have h1 : (Polynomial.X * qIntPoly n).coeff k = if 1 ≤ k ∧ k ≤ n then 1 else 0 := by
    cases k with | zero => simp | succ m => rw [Polynomial.coeff_X_mul, coeff_qIntPoly]; simp
  have h2 : ((Polynomial.X ^ n + 1) * (Polynomial.X - 1 : ℤ[X])).coeff k =
      (if k = n + 1 then (1 : ℤ) else 0) + (if k = 1 then 1 else 0) -
        (if k = n then 1 else 0) - (if k = 0 then 1 else 0) := by
    rw [show (Polynomial.X ^ n + 1) * (Polynomial.X - 1 : ℤ[X]) =
      Polynomial.X ^ (n + 1) + Polynomial.X - Polynomial.X ^ n - 1 by ring]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one, eq_comm (a := (1 : ℕ))]
  rw [qMetallicR_def, Polynomial.coeff_add, h1, h2]; split_ifs <;> omega

/-- Explicit expansion of `R_n(X)` for `n ≥ 2`. -/
theorem qMetallicR_eq_sum {n : ℕ} (hn : 2 ≤ n) :
    qMetallicR n = -1 + 2 * Polynomial.X + (∑ j ∈ Finset.Ico 2 n, Polynomial.X ^ j) +
        Polynomial.X ^ (n + 1) := by
  ext k; rw [coeff_qMetallicR (by omega) k, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow, finset_sum_coeff]
  simp only [Polynomial.coeff_X_pow, Finset.sum_ite_eq, Finset.mem_Ico, show n ≠ 1 by omega,
    ↓reduceIte]; split_ifs <;> omega

/-- Exact degree of `R_n` for `n ≥ 1`. -/
theorem natDegree_qMetallicR {n : ℕ} (hn : 1 ≤ n) : (qMetallicR n).natDegree = n + 1 :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_qMetallicR hn k]; split_ifs <;> first | rfl | omega)
    (by rw [coeff_qMetallicR hn (n + 1)]; split_ifs <;> omega)

/-- `R_n` is monic for all `n ≥ 1`. -/
theorem monic_qMetallicR {n : ℕ} (hn : 1 ≤ n) : (qMetallicR n).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_qMetallicR hn, coeff_qMetallicR hn]
  split_ifs <;> omega

/-- The `q`-metallic discriminant polynomial `P_n(X) = R_n(X)^2 + 4X` in `ℤ[X]`. -/
noncomputable def qMetallicP (n : ℕ) : ℤ[X] := qMetallicR n ^ 2 + 4 * Polynomial.X

/-- Definitional unfolding of `qMetallicP`. -/
theorem qMetallicP_def (n : ℕ) : qMetallicP n = qMetallicR n ^ 2 + 4 * Polynomial.X := by rfl

/-- Constant term of `P_n` for `n ≥ 1`. -/
theorem coeff_qMetallicP_zero {n : ℕ} (hn : 1 ≤ n) : (qMetallicP n).coeff 0 = 1 := by
  simp [qMetallicP_def, sq, Polynomial.mul_coeff_zero, coeff_qMetallicR_zero hn]

/-- The reduced `q`-metallic polynomial `Q_n(X) = [n+1]_X^2 - X [2n-1]_X + 2 X^n` in `ℤ[X]`. -/
noncomputable def qMetallicQ (n : ℕ) : ℤ[X] :=
  qIntPoly (n + 1) ^ 2 - Polynomial.X * qIntPoly (2 * n - 1) + 2 * Polynomial.X ^ n

/-- Definitional unfolding of `qMetallicQ`. -/
theorem qMetallicQ_def (n : ℕ) : qMetallicQ n =
    qIntPoly (n + 1) ^ 2 - Polynomial.X * qIntPoly (2 * n - 1) + 2 * Polynomial.X ^ n := by rfl

/-- Explicit `n = 1` formula `Q_1(X) = 1 + 3X + X^2`. -/
theorem qMetallicQ_one : qMetallicQ 1 = 1 + 3 * Polynomial.X + Polynomial.X ^ 2 := by
  rw [qMetallicQ_def, show 1 + 1 = 2 by rfl, show 2 * 1 - 1 = 1 by rfl, qIntPoly_succ 1,
    qIntPoly_one]; ring

/-- Explicit `n = 2` formula `Q_2(X) = 1 + X + 4X^2 + X^3 + X^4`. -/
theorem qMetallicQ_two : qMetallicQ 2 =
    1 + Polynomial.X + 4 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  rw [qMetallicQ_def, show 2 * 2 - 1 = 3 by rfl, qIntPoly_succ 2, qIntPoly_succ 1, qIntPoly_one]
  ring

/-- Explicit `n = 3` formula `Q_3(X) = 1 + X + 2X^2 + 5X^3 + 2X^4 + X^5 + X^6`. -/
theorem qMetallicQ_three : qMetallicQ 3 = 1 + Polynomial.X + 2 * Polynomial.X ^ 2 +
    5 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  rw [qMetallicQ_def, show 2 * 3 - 1 = 5 by rfl, qIntPoly_succ 4, qIntPoly_succ 3,
    qIntPoly_succ 2, qIntPoly_succ 1, qIntPoly_one]; ring

/-- Constant term of `Q_n` for `n ≥ 1`. -/
theorem coeff_qMetallicQ_zero {n : ℕ} (hn : 1 ≤ n) : (qMetallicQ n).coeff 0 = 1 := by
  simp [qMetallicQ_def, sq, Polynomial.mul_coeff_zero, coeff_qIntPoly, eq_comm (a := (0 : ℕ)),
    show n ≠ 0 by omega]

/-- Fundamental factorization `P_n(X) = (1 - X + X^2) Q_n(X)` in `ℤ[X]` for `n ≥ 1`. -/
theorem qMetallicP_eq_mul_qMetallicQ {n : ℕ} (hn : 1 ≤ n) :
    qMetallicP n = (1 - Polynomial.X + Polynomial.X ^ 2) * qMetallicQ n := by
  refine mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr fun h : (1 : ℤ[X]) = Polynomial.X ↦ by
    simpa using congr_arg (Polynomial.eval 0) h)) ?_
  have hR : (1 - Polynomial.X) * qMetallicR n = Polynomial.X * (1 - Polynomial.X ^ n) -
      (Polynomial.X ^ n + 1) * (1 - Polynomial.X) ^ 2 := by
    rw [qMetallicR_def, mul_add, ← mul_assoc, mul_comm (1 - Polynomial.X) Polynomial.X, mul_assoc,
      one_sub_X_mul_qIntPoly]; ring
  have h1 : (1 - Polynomial.X) ^ 2 * qIntPoly (n + 1) ^ 2 = (1 - Polynomial.X ^ (n + 1)) ^ 2 := by
    rw [← mul_pow, one_sub_X_mul_qIntPoly]
  have h2 : (1 - Polynomial.X) ^ 2 * (Polynomial.X * qIntPoly (2 * n - 1)) =
      Polynomial.X * (1 - Polynomial.X) * (1 - Polynomial.X ^ (2 * n - 1)) := by
    rw [← one_sub_X_mul_qIntPoly (2 * n - 1)]; ring
  have hp2 : (Polynomial.X : ℤ[X]) * Polynomial.X ^ (2 * n - 1) = (Polynomial.X ^ n) ^ 2 := by
    rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega, pow_mul']
  calc (1 - Polynomial.X) ^ 2 * qMetallicP n
      = ((1 - Polynomial.X) * qMetallicR n) ^ 2 + 4 * Polynomial.X * (1 - Polynomial.X) ^ 2 := by
        rw [qMetallicP_def]; ring
    _ = (Polynomial.X * (1 - Polynomial.X ^ n) -
          (Polynomial.X ^ n + 1) * (1 - Polynomial.X) ^ 2) ^ 2 +
          4 * Polynomial.X * (1 - Polynomial.X) ^ 2 := by rw [hR]
    _ = (1 - Polynomial.X + Polynomial.X ^ 2) * ((1 - Polynomial.X ^ (n + 1)) ^ 2 -
          Polynomial.X * (1 - Polynomial.X) * (1 - Polynomial.X ^ (2 * n - 1)) +
          2 * (1 - Polynomial.X) ^ 2 * Polynomial.X ^ n) := by
        rw [pow_succ' Polynomial.X n]
        linear_combination -(1 - Polynomial.X + Polynomial.X ^ 2) * (1 - Polynomial.X) * hp2
    _ = (1 - Polynomial.X) ^ 2 * ((1 - Polynomial.X + Polynomial.X ^ 2) * qMetallicQ n) := by
        rw [qMetallicQ_def]; linear_combination (1 - Polynomial.X + Polynomial.X ^ 2) * (h2 - h1)

private theorem coeff_qIntPoly_sq (n k : ℕ) :
    (qIntPoly (n + 1) ^ 2).coeff k = if k ≤ n then (k : ℤ) + 1
      else if k ≤ 2 * n then ((2 * n + 1 - k : ℕ) : ℤ) else 0 := by
  rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (qIntPoly (n + 1)).coeff a * (qIntPoly (n + 1)).coeff b)]
  simp_rw [coeff_qIntPoly, Nat.lt_succ_iff]
  split_ifs with hk1 hk2
  · have hsum : (∑ i ∈ Finset.range (k + 1),
        (if i ≤ n then (1 : ℤ) else 0) * (if k - i ≤ n then 1 else 0)) =
        ∑ _ ∈ Finset.range (k + 1), (1 : ℤ) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have := Finset.mem_range.mp hi; simp [show i ≤ n by omega, show k - i ≤ n by omega]
    rw [hsum]; simp
  · have hsum : (∑ i ∈ Finset.range (k + 1),
        (if i ≤ n then (1 : ℤ) else 0) * (if k - i ≤ n then 1 else 0)) =
        ∑ i ∈ Finset.range (k + 1), if i ∈ Finset.Icc (k - n) n then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [Finset.mem_Icc]; split_ifs <;> omega
    have hfilt : (Finset.range (k + 1)).filter (· ∈ Finset.Icc (k - n) n) =
        Finset.Icc (k - n) n := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hsum, ← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    congr 1; omega
  · exact Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> first | rfl | omega

/-- Exact coefficient formula for `Q_n` when `n ≥ 1`. -/
theorem coeff_qMetallicQ {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (qMetallicQ n).coeff k = if k = 0 then 1 else if k < n then (k : ℤ)
      else if k = n then (n : ℤ) + 2 else if k < 2 * n then ((2 * n - k : ℕ) : ℤ)
      else if k = 2 * n then 1 else 0 := by
  have hx : (Polynomial.X * qIntPoly (2 * n - 1)).coeff k =
      if 1 ≤ k ∧ k < 2 * n then 1 else 0 := by
    cases k with
    | zero => simp
    | succ m => rw [Polynomial.coeff_X_mul, coeff_qIntPoly]; simp; omega
  have hxn : (2 * Polynomial.X ^ n : ℤ[X]).coeff k = if k = n then 2 else 0 := by
    rw [Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]; split_ifs <;> simp
  rw [qMetallicQ_def, Polynomial.coeff_add, Polynomial.coeff_sub, coeff_qIntPoly_sq, hx, hxn]
  split_ifs <;> omega

/-- Expanded sum representation `\eqref{Qn(q)}` of `Q_n(X)` for `n ≥ 1`. -/
theorem qMetallicQ_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    qMetallicQ n =
      1 + (∑ j ∈ Finset.Icc 1 (n - 1), (Polynomial.C (j : ℤ) * Polynomial.X ^ j)) +
        Polynomial.C ((n : ℤ) + 2) * Polynomial.X ^ n +
        (∑ j ∈ Finset.Icc 1 (n - 1), (Polynomial.C ((n - j : ℕ) : ℤ) * Polynomial.X ^ (n + j))) +
        Polynomial.X ^ (2 * n) := by
  have hsh : ∀ k, (∑ j ∈ Finset.Icc 1 (n - 1), (Polynomial.C ((n - j : ℕ) : ℤ) *
      Polynomial.X ^ (n + j))).coeff k = if 1 + n ≤ k ∧ k ≤ n - 1 + n then
        ((n - (k - n) : ℕ) : ℤ) else 0 := fun k ↦ by
    rw [finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    split_ifs with hk
    · rw [Finset.sum_eq_single (k - n) (fun _ _ h ↦ ite_eq_right (by omega))
        (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h), ite_eq_left (by omega)]
    · exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by have := Finset.mem_Icc.mp hj; omega)
  ext k; rw [coeff_qMetallicQ hn k, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one, coeff_Icc_single,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hsh k, Polynomial.coeff_X_pow]
  split_ifs <;> omega

/-- Exact degree of `Q_n` for `n ≥ 1`. -/
theorem natDegree_qMetallicQ {n : ℕ} (hn : 1 ≤ n) : (qMetallicQ n).natDegree = 2 * n :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_qMetallicQ hn k]; split_ifs <;> first | rfl | omega)
    (by rw [coeff_qMetallicQ hn (2 * n)]; split_ifs <;> omega)

/-- `Q_n` is monic for all `n ≥ 1`. -/
theorem monic_qMetallicQ {n : ℕ} (hn : 1 ≤ n) : (qMetallicQ n).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_qMetallicQ hn,
    coeff_qMetallicQ hn (2 * n)]; split_ifs <;> omega

private theorem monic_cyc : (1 - Polynomial.X + Polynomial.X ^ 2 : ℤ[X]).Monic := by
  rw [show (1 - Polynomial.X + Polynomial.X ^ 2 : ℤ[X]) = Polynomial.X ^ 2 + (-Polynomial.X + 1)
    by ring]
  exact Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2) (by compute_degree!)

/-- Exact degree of `P_n` for `n ≥ 1`. -/
theorem natDegree_qMetallicP {n : ℕ} (hn : 1 ≤ n) : (qMetallicP n).natDegree = 2 * n + 2 := by
  have h2 : (1 - Polynomial.X + Polynomial.X ^ 2 : ℤ[X]).natDegree = 2 := by compute_degree!
  rw [qMetallicP_eq_mul_qMetallicQ hn, monic_cyc.natDegree_mul (monic_qMetallicQ hn), h2,
    natDegree_qMetallicQ hn]; ring

/-- `P_n` is monic for all `n ≥ 1`. -/
theorem monic_qMetallicP {n : ℕ} (hn : 1 ≤ n) : (qMetallicP n).Monic := by
  rw [qMetallicP_eq_mul_qMetallicQ hn]; exact monic_cyc.mul (monic_qMetallicQ hn)

private theorem coeff_qMetallicP_of_mul {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (qMetallicP n).coeff k = (qMetallicQ n).coeff k -
      (if 1 ≤ k then (qMetallicQ n).coeff (k - 1) else 0) +
      (if 2 ≤ k then (qMetallicQ n).coeff (k - 2) else 0) := by
  rw [qMetallicP_eq_mul_qMetallicQ hn, show (1 - Polynomial.X + Polynomial.X ^ 2 : ℤ[X]) *
      qMetallicQ n = qMetallicQ n - Polynomial.X * qMetallicQ n +
      Polynomial.X * (Polynomial.X * qMetallicQ n) by ring, Polynomial.coeff_add,
    Polynomial.coeff_sub]
  rcases k with _ | _ | m <;> simp [Polynomial.coeff_X_mul]

/-- Explicit expansion `\eqref{Pn(q)2}` of `P_n(X)` for `n ≥ 3`. -/
theorem qMetallicP_eq_sum {n : ℕ} (hn : 3 ≤ n) :
    qMetallicP n = 1 + 2 * Polynomial.X ^ 2 +
        (∑ j ∈ Finset.Icc 3 (n - 1), (Polynomial.C ((j - 1 : ℕ) : ℤ) * Polynomial.X ^ j)) +
        Polynomial.C ((n : ℤ) + 1) * Polynomial.X ^ n +
        Polynomial.C ((n : ℤ) - 4) * Polynomial.X ^ (n + 1) +
        Polynomial.C ((n : ℤ) + 1) * Polynomial.X ^ (n + 2) +
        (∑ j ∈ Finset.Icc (n + 3) (2 * n - 1),
          (Polynomial.C ((2 * n - j + 1 : ℕ) : ℤ) * Polynomial.X ^ j)) +
        2 * Polynomial.X ^ (2 * n) + Polynomial.X ^ (2 * n + 2) := by
  have hn1 : 1 ≤ n := by omega
  ext k; rw [coeff_qMetallicP_of_mul hn1 k]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
    coeff_Icc_single (fun j : ℕ ↦ ((j - 1 : ℕ) : ℤ)),
    coeff_Icc_single (fun j : ℕ ↦ ((2 * n - j + 1 : ℕ) : ℤ)), coeff_qMetallicQ hn1]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ (3 ≤ k ∧ k < n) ∨ k = n ∨ k = n + 1 ∨ k = n + 2 ∨
      (n + 3 ≤ k ∧ k < 2 * n) ∨ k = 2 * n ∨ k = 2 * n + 1 ∨ k = 2 * n + 2 ∨ 2 * n + 2 < k by
      omega) with rfl | rfl | rfl | ⟨_, _⟩ | rfl | rfl | rfl | ⟨_, _⟩ | rfl | rfl | rfl | hk <;>
    · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      omega

/-- Palindromicity of `Q_n` for `n ≥ 1`. -/
theorem coeff_qMetallicQ_palindromic {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj : j ≤ 2 * n) :
    (qMetallicQ n).coeff (2 * n - j) = (qMetallicQ n).coeff j := by
  rw [coeff_qMetallicQ hn (2 * n - j), coeff_qMetallicQ hn j]; split_ifs <;> omega

/-- Palindromicity of `P_n` for `n ≥ 1`. -/
theorem coeff_qMetallicP_palindromic {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj : j ≤ 2 * n + 2) :
    (qMetallicP n).coeff (2 * n + 2 - j) = (qMetallicP n).coeff j := by
  rw [coeff_qMetallicP_of_mul hn (2 * n + 2 - j), coeff_qMetallicP_of_mul hn j]
  have hQ0 : ∀ m, 2 * n < m → (qMetallicQ n).coeff m = 0 := fun m hm ↦ by
    rw [coeff_qMetallicQ hn]; repeat (rw [ite_eq_right (by omega)])
  have hp : ∀ k ≤ 2 * n, (qMetallicQ n).coeff (2 * n - k) = (qMetallicQ n).coeff k :=
    fun _ hk ↦ coeff_qMetallicQ_palindromic hn hk
  have hp0 : (qMetallicQ n).coeff (2 * n) = (qMetallicQ n).coeff 0 := by
    simpa using hp 0 (by omega)
  have hp1 : (qMetallicQ n).coeff (2 * n - 1) = (qMetallicQ n).coeff 1 := hp 1 (by omega)
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 * n + 1 ∨ j = 2 * n + 2 ∨ (2 ≤ j ∧ j ≤ 2 * n) by omega) with
    rfl | rfl | rfl | rfl | ⟨_, _⟩
  · simp [hQ0 (2 * n + 2) (by omega), hQ0 (2 * n + 1) (by omega), hp0]
  · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
    rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega, show 2 * n + 1 - 1 = 2 * n by omega,
      show 2 * n + 1 - 2 = 2 * n - 1 by omega, hQ0 (2 * n + 1) (by omega), hp1, hp0]; ring
  · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
    rw [show 2 * n + 2 - (2 * n + 1) = 1 by omega, show 2 * n + 1 - 1 = 2 * n by omega,
      show 2 * n + 1 - 2 = 2 * n - 1 by omega, hQ0 (2 * n + 1) (by omega), hp1, hp0]; ring
  · simp [hQ0 (2 * n + 2) (by omega), hQ0 (2 * n + 1) (by omega), hp0]
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), show 2 * n + 2 - j - 1 = 2 * n - (j - 1) by omega,
      show 2 * n + 2 - j - 2 = 2 * n - j by omega, show 2 * n + 2 - j = 2 * n - (j - 2) by omega,
      hp (j - 2) (by omega), hp (j - 1) (by omega), hp j (by omega)]; ring

/-! ### Complex Evaluations, Symmetries, Simplicity, and Dominant Roots -/

/-- Complex evaluation of `Q_n` at `z : ℂ`. -/
noncomputable def evalQ (n : ℕ) (z : ℂ) : ℂ := Polynomial.aeval z (qMetallicQ n)

/-- Definitional unfolding of `evalQ`. -/
theorem evalQ_def (n : ℕ) (z : ℂ) : evalQ n z = Polynomial.aeval z (qMetallicQ n) := by rfl

/-- Complex evaluation of `P_n` at `z : ℂ`. -/
noncomputable def evalP (n : ℕ) (z : ℂ) : ℂ := Polynomial.aeval z (qMetallicP n)

/-- Definitional unfolding of `evalP`. -/
theorem evalP_def (n : ℕ) (z : ℂ) : evalP n z = Polynomial.aeval z (qMetallicP n) := by rfl

/-- Evaluation of the factorization `P_n(z) = (1 - z + z^2) Q_n(z)`. -/
theorem evalP_eq_mul_evalQ {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    evalP n z = (1 - z + z ^ 2) * evalQ n z := by
  rw [evalP_def, evalQ_def, qMetallicP_eq_mul_qMetallicQ hn, map_mul]; simp

/-- Constant value `Q_n(0) = 1` for `n ≥ 1`. -/
theorem evalQ_zero {n : ℕ} (hn : 1 ≤ n) : evalQ n 0 = 1 := by
  rw [evalQ_def, Polynomial.aeval_def, Polynomial.eval₂_at_zero, eq_intCast,
    coeff_qMetallicQ_zero hn, Int.cast_one]

/-- Evaluation `Q_n(1) = n^2 + 4` for `n ≥ 1`. -/
theorem evalQ_one {n : ℕ} (hn : 1 ≤ n) : evalQ n 1 = (n : ℂ) ^ 2 + 4 := by
  rw [evalQ_def, qMetallicQ_def, map_add, map_sub, map_pow, map_mul, map_mul, aeval_qIntPoly,
    aeval_qIntPoly, QAnalogue.qInt_one_left, QAnalogue.qInt_one_left, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub (by omega)]
  simp only [map_ofNat, Polynomial.aeval_X, Polynomial.aeval_X_pow, one_pow, mul_one]
  push_cast; ring

/-- Conjugation symmetry `Q_n(\bar{z}) = \overline{Q_n(z)}`. -/
theorem evalQ_conj (n : ℕ) (z : ℂ) : evalQ n (starRingEnd ℂ z) = starRingEnd ℂ (evalQ n z) := by
  rw [evalQ_def, evalQ_def, Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private theorem eval_palindromic_inv_mul {p : ℤ[X]} {d : ℕ} (hdeg : p.natDegree ≤ d)
    (hpal : ∀ j ≤ d, p.coeff (d - j) = p.coeff j) {z : ℂ} (hz : z ≠ 0) :
    z ^ d * Polynomial.aeval z⁻¹ p = Polynomial.aeval z p := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  simp only [zsmul_eq_mul]
  rw [Finset.sum_congr rfl fun i hi ↦ by
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_left_comm, show z ^ d * (z⁻¹) ^ i = z ^ (d - i) by
      rw [show z ^ d = z ^ (d - i) * z ^ i by rw [← pow_add, Nat.sub_add_cancel hid], mul_assoc,
        ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one], ← hpal i hid]]
  exact Finset.sum_range_reflect (fun i ↦ (p.coeff i : ℂ) * z ^ i) (d + 1)

/-- Reciprocal identity `z^{2n} Q_n(z⁻¹) = Q_n(z)` for `z ≠ 0` and `n ≥ 1`. -/
theorem evalQ_inv_mul {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    z ^ (2 * n) * evalQ n z⁻¹ = evalQ n z :=
  eval_palindromic_inv_mul (natDegree_qMetallicQ hn).le
    (fun _ ↦ coeff_qMetallicQ_palindromic hn) hz

/-- Reciprocal root symmetry `Q_n(z) = 0 ↔ Q_n(z⁻¹) = 0` for `z ≠ 0` and `n ≥ 1`. -/
theorem evalQ_eq_zero_iff_inv {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    evalQ n z = 0 ↔ evalQ n z⁻¹ = 0 := by
  rw [← evalQ_inv_mul hn hz, mul_eq_zero]; simp [pow_ne_zero (2 * n) hz]

/-- Conjugation root symmetry `Q_n(z) = 0 ↔ Q_n(\bar{z}) = 0`. -/
theorem evalQ_eq_zero_iff_conj (n : ℕ) (z : ℂ) :
    evalQ n z = 0 ↔ evalQ n (starRingEnd ℂ z) = 0 := by rw [evalQ_conj, map_eq_zero]

/-- Reciprocal identity `z^{2n+2} P_n(z⁻¹) = P_n(z)` for `z ≠ 0` and `n ≥ 1`. -/
theorem evalP_inv_mul {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    z ^ (2 * n + 2) * evalP n z⁻¹ = evalP n z :=
  eval_palindromic_inv_mul (natDegree_qMetallicP hn).le
    (fun _ ↦ coeff_qMetallicP_palindromic hn) hz

/-- Key factorization `(1 + s^2)^2 Q_n(-s^2)` for all `n ≥ 1` and `s : ℂ`. -/
theorem evalQ_neg_sq_mul {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    (1 + s ^ 2) ^ 2 * evalQ n (-s ^ 2) =
      ((s ^ 2 - s + 1) * (-s ^ 2) ^ n + (s ^ 2 + s + 1)) *
        ((s ^ 2 + s + 1) * (-s ^ 2) ^ n + (s ^ 2 - s + 1)) := by
  rw [evalQ_def, qMetallicQ_def, map_add, map_sub, map_pow, map_mul, map_mul, aeval_qIntPoly,
    aeval_qIntPoly]; simp only [map_ofNat, Polynomial.aeval_X, Polynomial.aeval_X_pow]
  have h1 : (1 + s ^ 2) * QAnalogue.qInt (-s ^ 2) (n + 1) = 1 - (-s ^ 2) ^ (n + 1) := by
    simpa [sub_neg_eq_add] using QAnalogue.one_sub_mul_qInt (-s ^ 2) (n + 1)
  have h2 : (1 + s ^ 2) * QAnalogue.qInt (-s ^ 2) (2 * n - 1) = 1 - (-s ^ 2) ^ (2 * n - 1) := by
    simpa [sub_neg_eq_add] using QAnalogue.one_sub_mul_qInt (-s ^ 2) (2 * n - 1)
  have hp2 : (-s ^ 2) * (-s ^ 2) ^ (2 * n - 1) = ((-s ^ 2) ^ n) ^ 2 := by
    rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega, pow_mul']
  rw [show (1 + s ^ 2) ^ 2 * (QAnalogue.qInt (-s ^ 2) (n + 1) ^ 2 -
      (-s ^ 2) * QAnalogue.qInt (-s ^ 2) (2 * n - 1) + 2 * (-s ^ 2) ^ n) =
    ((1 + s ^ 2) * QAnalogue.qInt (-s ^ 2) (n + 1)) ^ 2 + s ^ 2 * (1 + s ^ 2) *
      ((1 + s ^ 2) * QAnalogue.qInt (-s ^ 2) (2 * n - 1)) +
      2 * (1 + s ^ 2) ^ 2 * (-s ^ 2) ^ n by ring, h1, h2, pow_succ' (-s ^ 2) n]
  linear_combination (1 + s ^ 2) * hp2

private theorem norm_sq_add_sub_id (s : ℂ) :
    ‖s ^ 2 + s + 1‖ ^ 2 - ‖s ^ 2 - s + 1‖ ^ 2 = 4 * (1 + ‖s‖ ^ 2) * s.re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, sq, Complex.mul_re, Complex.mul_im]; ring

private theorem norm_sq_add_id (s : ℂ) :
    ‖s ^ 2 + s + 1‖ ^ 2 = 4 * s.re ^ 2 + 2 * (1 + ‖s‖ ^ 2) * s.re + (1 - ‖s‖ ^ 2 + ‖s‖ ^ 4) := by
  have h1 : ‖s‖ ^ 4 = (s.re ^ 2 + s.im ^ 2) ^ 2 := by
    rw [show ‖s‖ ^ 4 = (‖s‖ ^ 2) ^ 2 by ring, Complex.sq_norm, Complex.normSq_apply]; ring
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply, h1]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, sq, Complex.mul_re,
    Complex.mul_im]; ring

private theorem exists_neg_sq_Fp {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hqz : evalQ n z = 0) :
    ∃ s : ℂ, s ^ 2 = -z ∧ (s ^ 2 - s + 1) * (-s ^ 2) ^ n + (s ^ 2 + s + 1) = 0 := by
  set s₀ : ℂ := (-z) ^ ((2 : ℕ)⁻¹ : ℂ)
  have hs₀ : s₀ ^ 2 = -z := Complex.cpow_nat_inv_pow (-z) two_ne_zero
  rcases mul_eq_zero.mp (by rw [← evalQ_neg_sq_mul hn s₀, hs₀, neg_neg, hqz, mul_zero] :
      ((s₀ ^ 2 - s₀ + 1) * (-s₀ ^ 2) ^ n + (s₀ ^ 2 + s₀ + 1)) *
      ((s₀ ^ 2 + s₀ + 1) * (-s₀ ^ 2) ^ n + (s₀ ^ 2 - s₀ + 1)) = 0) with h | h
  · exact ⟨s₀, hs₀, h⟩
  · exact ⟨-s₀, by rw [neg_sq, hs₀], by linear_combination h⟩

/-- `Q_n` has no roots on the unit circle `‖z‖ = 1` for `n ≥ 1`. -/
theorem evalQ_ne_zero_of_norm_eq_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ = 1) :
    evalQ n z ≠ 0 := by
  intro hqz; by_cases hz1 : z = 1
  · subst hz1; rw [evalQ_one hn] at hqz; have hre := congr_arg Complex.re hqz
    simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re, sq, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hre; nlinarith
  · obtain ⟨s, hs, hFp⟩ := exists_neg_sq_Fp hn hqz
    have hns : ‖s‖ = 1 := by
      have : ‖s‖ ^ 2 = 1 := by rw [← norm_pow, hs, norm_neg, hz]
      nlinarith [norm_nonneg s]
    have heq : ‖s ^ 2 + s + 1‖ = ‖s ^ 2 - s + 1‖ := by
      rw [show s ^ 2 + s + 1 = -((s ^ 2 - s + 1) * (-s ^ 2) ^ n) by linear_combination hFp,
        norm_neg, norm_mul, norm_pow, norm_neg, norm_pow, hns, one_pow, one_pow, mul_one]
    have hdiff := norm_sq_add_sub_id s; rw [heq, sub_self, hns] at hdiff
    have hsre : s.re = 0 := by linarith
    have hsim : s.im ^ 2 = 1 := by
      have hsq := Complex.sq_norm_sub_sq_re s; rw [hns, hsre] at hsq; linarith
    have hsr : s = (s.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hsre]
    exact hz1 (by
      have hsimC : (s.im : ℂ) ^ 2 = 1 := by exact_mod_cast hsim
      rw [show z = -s ^ 2 by rw [hs, neg_neg], hsr, mul_pow, Complex.I_sq, hsimC]; ring)

/-- The cyclotomic factor `1 - z + z^2` never shares a root with `Q_n` for `n ≥ 1`. -/
theorem evalQ_ne_zero_of_cyclotomic {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : 1 - z + z ^ 2 = 0) :
    evalQ n z ≠ 0 := evalQ_ne_zero_of_norm_eq_one hn (norm_eq_one_of_cyc hz)

private theorem deriv_evalQ_eq_zero_absurd {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs0 : s ≠ 0)
    (hs1 : ‖s‖ ≠ 1) (hFp : (s ^ 2 - s + 1) * (-s ^ 2) ^ n + (s ^ 2 + s + 1) = 0)
    (hfp : (2 * s - 1) * (-s ^ 2) ^ n +
      (s ^ 2 - s + 1) * ((n : ℂ) * (-s ^ 2) ^ (n - 1) * (-2 * s)) + (2 * s + 1) = 0) :
    False := by
  have hcyc : s ^ 2 - s + 1 ≠ 0 := fun h ↦ hs1 (norm_eq_one_of_cyc (by linear_combination h))
  have hpow_mul : (-s ^ 2) ^ (n - 1) * (-2 * s) * s = 2 * (-s ^ 2) ^ n := by
    rw [show (-s ^ 2) ^ (n - 1) * (-2 * s) * s = 2 * ((-s ^ 2) * (-s ^ 2) ^ (n - 1)) by ring,
      ← pow_succ', Nat.sub_add_cancel hn]
  have halg : -2 * ((n : ℂ) * (s ^ 4 + s ^ 2 + 1) + s * (s ^ 2 - 1)) = 0 := by
    have hF1 : (s ^ 2 - s + 1) * (-s ^ 2) ^ n = -(s ^ 2 + s + 1) := by linear_combination hFp
    have hmul : s * (2 * s - 1) * ((s ^ 2 - s + 1) * (-s ^ 2) ^ n) +
        (n : ℂ) * (s ^ 2 - s + 1) ^ 2 * ((-s ^ 2) ^ (n - 1) * (-2 * s) * s) +
        s * (2 * s + 1) * (s ^ 2 - s + 1) = 0 := by linear_combination s * (s ^ 2 - s + 1) * hfp
    rw [hpow_mul, mul_comm 2 ((-s ^ 2) ^ n),
      show (n : ℂ) * (s ^ 2 - s + 1) ^ 2 * ((-s ^ 2) ^ n * 2) =
        2 * (n : ℂ) * (s ^ 2 - s + 1) * ((s ^ 2 - s + 1) * (-s ^ 2) ^ n) by ring, hF1] at hmul
    linear_combination hmul
  set t : ℂ := s - s⁻¹
  have ht_eq : (n : ℂ) * (t ^ 2 + 3) + t = 0 := by
    rw [show (n : ℂ) * (t ^ 2 + 3) + t = ((n : ℂ) * (s ^ 4 + s ^ 2 + 1) +
      s * (s ^ 2 - 1)) / s ^ 2 by simp only [t]; field_simp; ring,
      show (n : ℂ) * (s ^ 4 + s ^ 2 + 1) + s * (s ^ 2 - 1) = 0 by linear_combination halg / (-2),
      zero_div]
  have hnorm_eq : ‖s ^ 2 + s + 1‖ = ‖s‖ ^ (2 * n) * ‖s ^ 2 - s + 1‖ := by
    rw [show s ^ 2 + s + 1 = -((s ^ 2 - s + 1) * (-s ^ 2) ^ n) by linear_combination hFp,
      norm_neg, norm_mul, norm_pow, norm_neg, norm_pow, ← pow_mul, mul_comm 2 n, mul_comm]
  have hdiff : 4 * (1 + ‖s‖ ^ 2) * s.re = (‖s‖ ^ (4 * n) - 1) * ‖s ^ 2 - s + 1‖ ^ 2 := by
    rw [← norm_sq_add_sub_id s, hnorm_eq, mul_pow, ← pow_mul, show 2 * n * 2 = 4 * n by ring]; ring
  have hcyc_pos : 0 < ‖s ^ 2 - s + 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hcyc)
  have hsn : 0 < (‖s‖ ^ 2 - 1) * s.re := by
    rcases lt_or_gt_of_ne hs1 with hlt | hgt
    · have := pow_lt_one₀ (norm_nonneg s) hlt (by omega : 4 * n ≠ 0)
      exact mul_pos_of_neg_of_neg (by nlinarith [norm_nonneg s]) (by nlinarith [norm_nonneg s])
    · have := one_lt_pow₀ hgt (by omega : 4 * n ≠ 0)
      exact mul_pos (by nlinarith [norm_nonneg s]) (by nlinarith [norm_nonneg s])
  have htre : 0 < t.re := by
    rw [show t.re = ((‖s‖ ^ 2 - 1) * s.re) / ‖s‖ ^ 2 by
      simp only [t, Complex.sub_re, Complex.inv_re, Complex.normSq_eq_norm_sq]; field_simp]
    exact div_pos hsn (sq_pos_of_pos (norm_pos_iff.mpr hs0))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have htim : t.im = 0 := by
    have him := congr_arg Complex.im ht_eq
    simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      Complex.im_ofNat, add_zero, zero_mul, sq, Complex.zero_im] at him
    exact (mul_eq_zero.mp (by linarith : t.im * (2 * (n : ℝ) * t.re + 1) = 0)).resolve_right
      (by positivity)
  have hre := congr_arg Complex.re ht_eq
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.re_ofNat, zero_mul, sub_zero, sq, Complex.zero_re, htim, mul_zero] at hre
  nlinarith [sq_nonneg t.re]

/-- Every complex root of `Q_n` is simple for `n ≥ 1`. -/
theorem deriv_evalQ_ne_zero_of_evalQ_eq_zero {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : evalQ n z = 0) : deriv (evalQ n) z ≠ 0 := by
  intro hdz
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, evalQ_zero hn] at hz; norm_num at hz
  have hznorm : ‖z‖ ≠ 1 := fun h1 ↦ evalQ_ne_zero_of_norm_eq_one hn h1 hz
  obtain ⟨s, hs, hFp⟩ := exists_neg_sq_Fp hn hz
  have hzs : z = -s ^ 2 := by linear_combination hs
  have hs_ne0 : s ≠ 0 := fun h ↦ hz0 (by rw [hzs, h]; simp)
  have hs_norm : ‖s‖ ≠ 1 := fun h ↦ hznorm (by rw [hzs, norm_neg, norm_pow, h, one_pow])
  let Fp : ℂ → ℂ := fun w ↦ (w ^ 2 - w + 1) * (-w ^ 2) ^ n + (w ^ 2 + w + 1)
  let Fm : ℂ → ℂ := fun w ↦ (w ^ 2 + w + 1) * (-w ^ 2) ^ n + (w ^ 2 - w + 1)
  have hFm : Fm s ≠ 0 := fun h ↦ by
    rcases mul_eq_zero.mp (by linear_combination h - hFp : 2 * s * ((-s ^ 2) ^ n - 1) = 0) with
      h2s | hpow
    · exact hs_ne0 (by linear_combination h2s / 2)
    · exact hznorm ((pow_eq_one_iff_of_nonneg (norm_nonneg z) (Nat.ne_of_gt hn)).mp
        (by rw [← norm_pow, hzs, sub_eq_zero.mp hpow, norm_one]))
  have hd_evalQ : HasDerivAt (evalQ n) 0 (-s ^ 2) := by
    have ha := Polynomial.hasDerivAt_aeval (q := qMetallicQ n) (-s ^ 2)
    rw [show (fun x : ℂ ↦ Polynomial.aeval x (qMetallicQ n)) = evalQ n from funext (evalQ_def n)]
      at ha
    rwa [show Polynomial.aeval (-s ^ 2) (Polynomial.derivative (qMetallicQ n)) = 0 by
      rw [← ha.deriv, ← hzs, hdz]] at ha
  have hd_sq : HasDerivAt (fun w : ℂ ↦ -w ^ 2) (-2 * s) s := by
    simpa [two_mul, id_eq] using ((hasDerivAt_id s).fun_pow 2).fun_neg
  have hd_lhs : HasDerivAt (fun w : ℂ ↦ (1 + w ^ 2) ^ 2 * evalQ n (-w ^ 2)) 0 s := by
    have hpre : HasDerivAt (fun w : ℂ ↦ (1 + w ^ 2) ^ 2) (2 * (1 + s ^ 2) * (2 * s)) s := by
      simpa [id_eq] using (((hasDerivAt_id s).fun_pow 2).const_add 1).fun_pow 2
    simpa [show evalQ n (-s ^ 2) = 0 by rwa [← hzs], Function.comp_def] using
      hpre.fun_mul (hd_evalQ.comp s hd_sq)
  have hd1 : HasDerivAt (fun w : ℂ ↦ w ^ 2 - w + 1) (2 * s - 1) s := by
    simpa [id_eq] using (((hasDerivAt_id s).fun_pow 2).fun_sub (hasDerivAt_id s)).add_const 1
  have hd2 : HasDerivAt (fun w : ℂ ↦ w ^ 2 + w + 1) (2 * s + 1) s := by
    simpa [id_eq] using (((hasDerivAt_id s).fun_pow 2).fun_add (hasDerivAt_id s)).add_const 1
  let fp : ℂ := (2 * s - 1) * (-s ^ 2) ^ n +
    (s ^ 2 - s + 1) * ((n : ℂ) * (-s ^ 2) ^ (n - 1) * (-2 * s)) + (2 * s + 1)
  have hd_rhs : HasDerivAt (fun w : ℂ ↦ Fp w * Fm w) (fp * Fm s) s := by
    convert ((hd1.fun_mul (hd_sq.fun_pow n)).fun_add hd2).fun_mul
      ((hd2.fun_mul (hd_sq.fun_pow n)).fun_add hd1) using 1
    change fp * Fm s = fp * Fm s + Fp s * _; rw [show Fp s = 0 from hFp, zero_mul, add_zero]
  rw [show (fun w : ℂ ↦ (1 + w ^ 2) ^ 2 * evalQ n (-w ^ 2)) = fun w : ℂ ↦ Fp w * Fm w from
    funext (evalQ_neg_sq_mul hn)] at hd_lhs
  exact deriv_evalQ_eq_zero_absurd hn hs_ne0 hs_norm hFp
    ((mul_eq_zero.mp (hd_rhs.deriv.symm.trans hd_lhs.deriv)).resolve_right hFm)

/-- Every complex root of `P_n` is simple for `n ≥ 1`. -/
theorem deriv_evalP_ne_zero_of_evalP_eq_zero {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : evalP n z = 0) : deriv (evalP n) z ≠ 0 := by
  have hdQ : HasDerivAt (evalQ n) (deriv (evalQ n) z) z := by
    have ha := Polynomial.hasDerivAt_aeval (q := qMetallicQ n) z
    rw [show (fun w : ℂ ↦ Polynomial.aeval w (qMetallicQ n)) = evalQ n from funext (evalQ_def n)]
      at ha; rwa [ha.deriv]
  have hdC : HasDerivAt (fun w : ℂ ↦ 1 - w + w ^ 2) (-1 + 2 * z) z := by
    simpa [id_eq, two_mul] using ((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)).fun_add
      ((hasDerivAt_id z).fun_pow 2)
  have hdP : HasDerivAt (evalP n)
      ((-1 + 2 * z) * evalQ n z + (1 - z + z ^ 2) * deriv (evalQ n) z) z := by
    rw [show evalP n = fun w ↦ (1 - w + w ^ 2) * evalQ n w from funext (evalP_eq_mul_evalQ hn)]
    exact hdC.fun_mul hdQ
  rw [hdP.deriv]; rw [evalP_eq_mul_evalQ hn] at hz
  rcases mul_eq_zero.mp hz with hcyc | hq
  · have hcne : -1 + 2 * z ≠ 0 := fun h ↦ by
      rw [show z = 1 / 2 by linear_combination h / 2] at hcyc; norm_num at hcyc
    rw [hcyc, zero_mul, add_zero]; exact mul_ne_zero hcne (evalQ_ne_zero_of_cyclotomic hn hcyc)
  · rw [hq, mul_zero, zero_add]
    exact mul_ne_zero (fun hc ↦ evalQ_ne_zero_of_cyclotomic hn hc hq)
      (deriv_evalQ_ne_zero_of_evalQ_eq_zero hn hq)

/-- Finite set of complex roots of `Q_n`. -/
noncomputable def qRoots (n : ℕ) : Finset ℂ :=
  ((qMetallicQ n).map (algebraMap ℤ ℂ)).roots.toFinset

/-- Definitional unfolding of `qRoots`. -/
theorem qRoots_def (n : ℕ) : qRoots n = ((qMetallicQ n).map (algebraMap ℤ ℂ)).roots.toFinset := by
  rfl

@[simp, grind =]
theorem mem_qRoots_iff {n : ℕ} (hn : 1 ≤ n) {z : ℂ} : z ∈ qRoots n ↔ evalQ n z = 0 := by
  rw [qRoots_def, Multiset.mem_toFinset,
    Polynomial.mem_roots ((monic_qMetallicQ hn).map (algebraMap ℤ ℂ)).ne_zero,
    Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, evalQ_def]

/-- `Q_n` has at least one complex root for every `n ≥ 1`. -/
theorem qRoots_nonempty {n : ℕ} (hn : 1 ≤ n) : (qRoots n).Nonempty := by
  have hcard : ((qMetallicQ n).map (algebraMap ℤ ℂ)).roots.card = 2 * n := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, (monic_qMetallicQ hn).natDegree_map,
      natDegree_qMetallicQ hn]
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [hcard]; omega)
  exact ⟨z, Multiset.mem_toFinset.mpr hz⟩

/-- Minimum modulus `ρ_n` among the complex roots of `Q_n` (`0` when `n = 0`). -/
noncomputable def qMetallicRadius (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then ((qRoots n).image (fun z : ℂ ↦ ‖z‖)).min' ((qRoots_nonempty hn).image _)
  else 0

/-- Definitional unfolding of `qMetallicRadius`. -/
theorem qMetallicRadius_def (n : ℕ) : qMetallicRadius n =
    if hn : 1 ≤ n then ((qRoots n).image (fun z : ℂ ↦ ‖z‖)).min' ((qRoots_nonempty hn).image _)
    else 0 := by rfl

/-- Dominant roots of `Q_n`: the roots of minimal modulus `ρ_n`. -/
noncomputable def dominantRoots (n : ℕ) : Finset ℂ :=
  (qRoots n).filter (fun z ↦ ‖z‖ = qMetallicRadius n)

/-- Definitional unfolding of `dominantRoots`. -/
theorem dominantRoots_def (n : ℕ) :
    dominantRoots n = (qRoots n).filter (fun z ↦ ‖z‖ = qMetallicRadius n) := by rfl

@[simp, grind =]
theorem mem_dominantRoots_iff {n : ℕ} (hn : 1 ≤ n) {z : ℂ} :
    z ∈ dominantRoots n ↔ evalQ n z = 0 ∧ ‖z‖ = qMetallicRadius n := by
  rw [dominantRoots_def, Finset.mem_filter, mem_qRoots_iff hn]

/-- There is at least one dominant root of `Q_n` for every `n ≥ 1`. -/
theorem dominantRoots_nonempty {n : ℕ} (hn : 1 ≤ n) : (dominantRoots n).Nonempty := by
  obtain ⟨z, hz, hnorm⟩ := Finset.mem_image.mp (show qMetallicRadius n ∈ (qRoots n).image
    (fun z : ℂ ↦ ‖z‖) by rw [qMetallicRadius_def, dite_eq_left hn]; exact Finset.min'_mem _ _)
  exact ⟨z, Finset.mem_filter.mpr ⟨hz, hnorm⟩⟩

/-- Minimality of `qMetallicRadius n` among all roots of `Q_n`. -/
theorem qMetallicRadius_le_norm_of_evalQ_eq_zero {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : evalQ n z = 0) : qMetallicRadius n ≤ ‖z‖ := by
  rw [qMetallicRadius_def, dite_eq_left hn]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ((mem_qRoots_iff hn).mpr hz))

/-- Positivity `0 < ρ_n` for all `n ≥ 1`. -/
theorem qMetallicRadius_pos {n : ℕ} (hn : 1 ≤ n) : 0 < qMetallicRadius n := by
  obtain ⟨z, hz⟩ := dominantRoots_nonempty hn
  obtain ⟨hq, hnorm⟩ := (mem_dominantRoots_iff hn).mp hz
  rw [← hnorm]; exact norm_pos_iff.mpr fun h ↦ by rw [h, evalQ_zero hn] at hq; norm_num at hq

/-- Ren's upper bound `ρ_n < 1` for all `n ≥ 1`. -/
theorem qMetallicRadius_lt_one {n : ℕ} (hn : 1 ≤ n) : qMetallicRadius n < 1 := by
  obtain ⟨z, hz⟩ := qRoots_nonempty hn; have hq := (mem_qRoots_iff hn).mp hz
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, evalQ_zero hn] at hq; norm_num at hq
  rcases lt_or_gt_of_ne (fun h1 ↦ evalQ_ne_zero_of_norm_eq_one hn h1 hq) with hlt | hgt
  · exact lt_of_le_of_lt (qMetallicRadius_le_norm_of_evalQ_eq_zero hn hq) hlt
  · exact lt_of_le_of_lt (qMetallicRadius_le_norm_of_evalQ_eq_zero hn
      ((evalQ_eq_zero_iff_inv hn hz0).mp hq)) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt)

/-- Neither `P_n` nor `Q_n` vanishes on the open disk `‖z‖ < ρ_n` for `n ≥ 1`. -/
theorem evalP_ne_zero_of_norm_lt_qMetallicRadius {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : ‖z‖ < qMetallicRadius n) : evalP n z ≠ 0 ∧ evalQ n z ≠ 0 := by
  have hq : evalQ n z ≠ 0 := fun h ↦
    not_lt_of_ge (qMetallicRadius_le_norm_of_evalQ_eq_zero hn h) hz
  have hlt1 : ‖z‖ < 1 := lt_trans hz (qMetallicRadius_lt_one hn)
  have hcyc : 1 - z + z ^ 2 ≠ 0 := fun h ↦ by linarith [norm_eq_one_of_cyc h]
  exact ⟨by rw [evalP_eq_mul_evalQ hn]; exact mul_ne_zero hcyc hq, hq⟩

/-- Spectral gap above `ρ_n`: there exists `R₁ ∈ (ρ_n, 1]` such that `P_n` has no zeros other
than `dominantRoots n` in the open disk `‖z‖ < R₁`. -/
theorem exists_radius_gt_qMetallicRadius_no_other_roots {n : ℕ} (hn : 1 ≤ n) :
    ∃ R₁ > qMetallicRadius n, R₁ ≤ 1 ∧
      ∀ z : ℂ, z ∉ dominantRoots n → ‖z‖ < R₁ → evalP n z ≠ 0 := by
  let S : Finset ℂ := (qRoots n).filter (fun z ↦ qMetallicRadius n < ‖z‖)
  have hS_ne : S.Nonempty := by
    obtain ⟨z, hz⟩ := dominantRoots_nonempty hn
    obtain ⟨hq, hnorm⟩ := (mem_dominantRoots_iff hn).mp hz
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, evalQ_zero hn] at hq; norm_num at hq
    have hgt1 : 1 < ‖z⁻¹‖ := by
      rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr hz0), hnorm]; exact qMetallicRadius_lt_one hn
    exact ⟨z⁻¹, Finset.mem_filter.mpr ⟨(mem_qRoots_iff hn).mpr
      ((evalQ_eq_zero_iff_inv hn hz0).mp hq), lt_trans (qMetallicRadius_lt_one hn) hgt1⟩⟩
  let m : ℝ := (S.image (fun z : ℂ ↦ ‖z‖)).min' (hS_ne.image _)
  have hm_gt : qMetallicRadius n < m := by
    obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp
      (Finset.min'_mem (S.image (fun z : ℂ ↦ ‖z‖)) (hS_ne.image (fun z : ℂ ↦ ‖z‖)))
    rw [show m = ‖w‖ from hw_eq.symm]; exact (Finset.mem_filter.mp hw).2
  let R₁ : ℝ := min 1 ((qMetallicRadius n + m) / 2)
  refine ⟨R₁, lt_min (qMetallicRadius_lt_one hn) (by linarith), min_le_left _ _, fun z hz_nd ↦ ?_⟩
  intro hz_lt hP; have hz1 : ‖z‖ < 1 := lt_of_lt_of_le hz_lt (min_le_left _ _)
  rw [evalP_eq_mul_evalQ hn] at hP
  have hQ0 : evalQ n z = 0 := (mul_eq_zero.mp hP).resolve_left fun hc ↦ by
    linarith [norm_eq_one_of_cyc hc]
  have hzS : z ∈ S := Finset.mem_filter.mpr
    ⟨(mem_qRoots_iff hn).mpr hQ0, lt_of_le_of_ne (qMetallicRadius_le_norm_of_evalQ_eq_zero hn hQ0)
      fun heq ↦ hz_nd ((mem_dominantRoots_iff hn).mpr ⟨hQ0, heq.symm⟩)⟩
  have hm_le : m ≤ ‖z‖ := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hzS)
  linarith [lt_of_le_of_lt (min_le_right 1 ((qMetallicRadius n + m) / 2)) (by linarith :
    (qMetallicRadius n + m) / 2 < m)]

private theorem sqrt_gt_of_sq_gt {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 < x) : a < Real.sqrt x :=
  (Real.sqrt_sq ha) ▸ Real.sqrt_lt_sqrt (sq_nonneg a) h

private theorem sqrt_lt_of_lt_sq {x b : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (h : x < b ^ 2) :
    Real.sqrt x < b := (Real.sqrt_sq hb) ▸ Real.sqrt_lt_sqrt hx h

/-- Ren's strict lower bound `(3 - √5) / 2 < ρ_n` for all `n ≥ 2`. -/
theorem ren_strict_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    (3 - Real.sqrt 5) / 2 < qMetallicRadius n := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨z, hz⟩ := dominantRoots_nonempty hn1
  obtain ⟨hq, hnorm⟩ := (mem_dominantRoots_iff hn1).mp hz
  rw [← hnorm]; by_contra hle; push Not at hle
  have hsqrt5 : (11 / 5 : ℝ) < Real.sqrt 5 := sqrt_gt_of_sq_gt (by norm_num) (by norm_num)
  have hz_lt : ‖z‖ < 2 / 5 := by linarith
  obtain ⟨s, hs, hFp⟩ := exists_neg_sq_Fp hn1 hq
  set u : ℝ := ‖s‖; have hu_nn : 0 ≤ u := norm_nonneg s
  have hu2 : u ^ 2 = ‖z‖ := by rw [show u ^ 2 = ‖s ^ 2‖ by rw [norm_pow], hs, norm_neg]
  have hu_lt : u < 2 / 3 := by nlinarith
  have hnorm_eq : ‖s ^ 2 + s + 1‖ ^ 2 = u ^ (4 * n) * ‖s ^ 2 - s + 1‖ ^ 2 := by
    rw [show s ^ 2 + s + 1 = -((s ^ 2 - s + 1) * (-s ^ 2) ^ n) by linear_combination hFp,
      norm_neg, norm_mul, mul_pow, norm_pow, norm_neg, norm_pow, ← pow_mul, ← pow_mul,
      show 2 * (n * 2) = 4 * n by ring, mul_comm]
  have h_lhs : (27 : ℝ) / 100 < ‖s ^ 2 + s + 1‖ ^ 2 := by
    rw [norm_sq_add_id s, show 4 * s.re ^ 2 + 2 * (1 + u ^ 2) * s.re + (1 - u ^ 2 + u ^ 4) =
      (2 * s.re + (1 + u ^ 2) / 2) ^ 2 + (3 / 4) * (1 - u ^ 2) ^ 2 by ring]
    nlinarith [sq_nonneg (2 * s.re + (1 + u ^ 2) / 2)]
  have h_pow : u ^ (4 * n) ≤ u ^ 8 := pow_le_pow_of_le_one hu_nn (by linarith) (by omega)
  have hu8 : u ^ 8 < 16 / 625 := by
    have h1 : u ^ 4 < 4 / 25 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring]; nlinarith
    rw [show u ^ 8 = (u ^ 4) ^ 2 by ring]; nlinarith [sq_nonneg (u ^ 2)]
  have htri : ‖s ^ 2 - s + 1‖ ^ 2 < 5 := by
    have h1 := norm_add_le (s ^ 2 - s) 1; have h2 := norm_sub_le (s ^ 2) s
    rw [norm_one] at h1; rw [norm_pow] at h2; nlinarith [norm_nonneg (s ^ 2 - s + 1)]
  have h_rhs : u ^ (4 * n) * ‖s ^ 2 - s + 1‖ ^ 2 < 27 / 100 := by
    have := mul_le_mul_of_nonneg_right h_pow (sq_nonneg ‖s ^ 2 - s + 1‖)
    nlinarith [pow_nonneg hu_nn 8, sq_nonneg ‖s ^ 2 - s + 1‖]
  linarith

/-- Characterize `qMetallicRadius n` and `dominantRoots n` from a finite root set `S`. -/
theorem qMetallicRadius_eq_of_roots {n : ℕ} (hn : 1 ≤ n) {S : Finset ℂ}
    (hS : ∀ z : ℂ, evalQ n z = 0 ↔ z ∈ S) {r : ℝ}
    (hex : ∃ z ∈ S, ‖z‖ = r) (hmin : ∀ z ∈ S, r ≤ ‖z‖) :
    qMetallicRadius n = r ∧ dominantRoots n = S.filter (fun z ↦ ‖z‖ = r) := by
  have hqS : qRoots n = S := by ext z; rw [mem_qRoots_iff hn, hS]
  obtain ⟨z₀, hz₀S, hz₀r⟩ := hex; obtain ⟨z₁, hz₁⟩ := dominantRoots_nonempty hn
  obtain ⟨hq₁, hnorm₁⟩ := (mem_dominantRoots_iff hn).mp hz₁
  have hrad : qMetallicRadius n = r := le_antisymm
    (hz₀r ▸ qMetallicRadius_le_norm_of_evalQ_eq_zero hn ((hS z₀).mpr hz₀S))
    (hnorm₁ ▸ hmin z₁ ((hS z₁).mp hq₁))
  exact ⟨hrad, by rw [dominantRoots_def, hqS, hrad]⟩

end Papers.arxiv_2604_19898
