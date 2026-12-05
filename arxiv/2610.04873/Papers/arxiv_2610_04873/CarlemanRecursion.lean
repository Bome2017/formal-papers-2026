module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip J. Elias, Qiyu Sun, Nader Motee,
   "From Hamilton-Jacobi-Bellman to Riccati via Carleman: The Scalar Case", arXiv:2610.04873
   (v1), https://arxiv.org/abs/2610.04873. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2610_04873.LiftedEquiv
public import Papers.arxiv_2610_04873.Stability

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Recursive Solution of the Lifted Riccati Equation and Finite-Section Exactness

This module formalizes Theorem 2 (`\ref{HJBcoefficient.thm}`) and the finite-section objects and
exactness results from Section 4 and Appendix A.3 of `arXiv:2610.04873v1` (`2026-10-04`): solving
the infinite-dimensional lifted Riccati-type equation degree-by-degree via Al'brekht's recursion
starting from the positive scalar Riccati root $\pi_2 = r g_0^{-2}(f_1 + \sqrt{\Delta})$, proving
existence and uniqueness of the positive-diagonal Toeplitz solution and equality with half the
Maclaurin coefficients of `hjbValueDeriv`, and proving finite-section exactness for the $N \times N$
truncated Riccati matrix.

This formalization uses only standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.04873».carlemanPiSol`: recursive Toeplitz coefficients $\pi_{m+2}$.
* `Papers.«arxiv-2610.04873».piCoeff_liftedRiccatiMatrix_carlemanPi_eq`,
  `Papers.«arxiv-2610.04873».liftedRiccatiQuadEq_pos_iff_eq_carlemanPiSol`,
  `Papers.«arxiv-2610.04873».thm_HJBcoefficient`: explicit degree-wise Riccati expansion and
  Theorem 2.
* `Papers.«arxiv-2610.04873».carlemanStateFin`, `Papers.«arxiv-2610.04873».carlemanPiFin`,
  `Papers.«arxiv-2610.04873».carlemanGFin`, `Papers.«arxiv-2610.04873».carlemanFFin`,
  `Papers.«arxiv-2610.04873».carlemanAbarFin`, `Papers.«arxiv-2610.04873».carlemanQFin`,
  `Papers.«arxiv-2610.04873».piCoeffFin`, `Papers.«arxiv-2610.04873».liftedUFin`,
  `Papers.«arxiv-2610.04873».liftedFeedbackFin`: finite-section vectors, matrices, and feedbacks.
* `Papers.«arxiv-2610.04873».liftedUFin_eq_sum`,
  `Papers.«arxiv-2610.04873».liftedUFin_carlemanPiSol_eq_taylor`,
  `Papers.«arxiv-2610.04873».liftedFeedbackFin_eq_sum`,
  `Papers.«arxiv-2610.04873».finiteSection_riccati_exactness`: finite-section formulas and
  truncation exactness.

## Source correspondence

* `root.tex`, Section 4 (`\label{sec:finitesection}`) and
  Appendix A.3 (`\label{app:proofThm2}`):
  - Theorem `\ref{HJBcoefficient.thm}`
    (`\eqref{HJBcoefficient.thm.eq1}`–`\eqref{HJBcoefficient.thm.eq2}`):
    `carlemanPiSol`, `piCoeff_liftedRiccatiMatrix_carlemanPi_eq`,
    `liftedRiccatiQuadEq_pos_iff_eq_carlemanPiSol`, `thm_HJBcoefficient`.
  - `\eqref{PiN.def}`, `\eqref{UN.def}`, `\eqref{eqn:V_N}` and finite-section exactness:
    `carlemanStateFin`, `carlemanPiFin`, `carlemanGFin`, `carlemanFFin`, `carlemanAbarFin`,
    `carlemanQFin`, `liftedUFin`, `liftedFeedbackFin`, `liftedUFin_eq_sum`,
    `liftedUFin_carlemanPiSol_eq_taylor`, `liftedFeedbackFin_eq_sum`,
    `finiteSection_riccati_exactness`.

## Formalization notes

None.
-/

public section

open Filter Matrix SequenceSpace Set Topology

namespace Papers.arxiv_2610_04873

section Recursion

/-- Recursive Toeplitz coefficients `π_{m+2}` solving the lifted Riccati equation with positive
initial entry `π_2 = r g_0⁻² (f_1 + √Δ)` (0-indexed: `carlemanPiSol f g q r m` is `π_{m+2}`). -/
noncomputable def carlemanPiSol (f g q : ℝ → ℝ) (r : ℝ) : ℕ → ℝ :=
  Nat.lt_wfRel.wf.fix fun k rec ↦
    match k with
    | 0 => r * (taylorCoeff g 0)⁻¹ ^ 2 * (taylorCoeff f 1 + Real.sqrt (hamDelta f g q r))
    | m + 1 =>
      let pi : ℕ → ℝ := fun i ↦ if hi : i < m + 1 then rec i hi else 0
      (2 * Real.sqrt (hamDelta f g q r))⁻¹ *
        (taylorCoeff q (m + 3) +
          2 * ∑ k ∈ Finset.range (m + 1),
            (taylorCoeff f (m + 2 - k) -
              taylorCoeff g 0 * taylorCoeff g (m + 1 - k) * pi 0 / r) * pi k -
          r⁻¹ * ∑ n ∈ Finset.Ico 1 (m + 1),
            ∑ j ∈ Finset.range (n + 1),
            ∑ j' ∈ Finset.range (m + 1 - n + 1),
              taylorCoeff g (n - j) * taylorCoeff g (m + 1 - n - j') * pi j * pi j')

theorem carlemanPiSol_zero (f g q : ℝ → ℝ) (r : ℝ) :
    carlemanPiSol f g q r 0 =
      r * (taylorCoeff g 0)⁻¹ ^ 2 * (taylorCoeff f 1 + Real.sqrt (hamDelta f g q r)) := by
  rw [carlemanPiSol, WellFounded.fix_eq]

theorem carlemanPiSol_succ (f g q : ℝ → ℝ) (r : ℝ) (m : ℕ) :
    carlemanPiSol f g q r (m + 1) =
      (2 * Real.sqrt (hamDelta f g q r))⁻¹ *
        (taylorCoeff q (m + 3) +
          2 * ∑ k ∈ Finset.range (m + 1),
            (taylorCoeff f (m + 2 - k) -
              taylorCoeff g 0 * taylorCoeff g (m + 1 - k) *
                carlemanPiSol f g q r 0 / r) *
              carlemanPiSol f g q r k -
          r⁻¹ * ∑ n ∈ Finset.Ico 1 (m + 1),
            ∑ j ∈ Finset.range (n + 1),
            ∑ j' ∈ Finset.range (m + 1 - n + 1),
              taylorCoeff g (n - j) * taylorCoeff g (m + 1 - n - j') *
                carlemanPiSol f g q r j * carlemanPiSol f g q r j') := by
  conv_lhs => rw [carlemanPiSol, WellFounded.fix_eq]
  dsimp only
  split_ifs with h0
  · congr 2
    · congr 1
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m + 1 := Finset.mem_range.1 hk
      split_ifs
      rfl
    · congr 1
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_ge : 1 ≤ n := (Finset.mem_Ico.1 hn).1
      have hn_lt : n < m + 1 := (Finset.mem_Ico.1 hn).2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m + 1 := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) hn_lt
      refine Finset.sum_congr rfl fun j' hj' ↦ ?_
      have hj'm : j' < m + 1 := by
        have h1 : j' ≤ m + 1 - n := Nat.le_of_lt_succ (Finset.mem_range.1 hj')
        omega
      split_ifs
      rfl
  · exfalso; exact h0 (Nat.succ_pos m)

theorem two_mul_carlemanPiSol_zero_eq_riccatiRootPos (f g q : ℝ → ℝ) (r : ℝ) :
    2 * carlemanPiSol f g q r 0 = riccatiRootPos f g q r := by
  rw [carlemanPiSol_zero, riccatiRootPos_def]
  ring

theorem carlemanPiSol_zero_pos {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0) :
    0 < carlemanPiSol f g q r 0 := by
  have hpos := (riccatiRootPos_pos_and_riccatiRootNeg_neg (f := f) (g := g) (q := q)
    hr hq2 hg0).1
  rw [← two_mul_carlemanPiSol_zero_eq_riccatiRootPos] at hpos
  linarith

/-- Explicit degree-`m` algebraic expansion of the `m`-th anti-diagonal sum of
`liftedRiccatiMatrix f g q r (carlemanPi π)`. -/
theorem piCoeff_liftedRiccatiMatrix_carlemanPi_eq
    (f g q : ℝ → ℝ) (r : ℝ) (π : ℕ → ℝ) (m : ℕ) :
    piCoeff (liftedRiccatiMatrix f g q r (carlemanPi π)) m =
      2 * ∑ k ∈ Finset.range (m + 1), carlemanF f (m - k) * π k +
        taylorCoeff q (m + 2) -
        r⁻¹ * ∑ n ∈ Finset.range (m + 1),
          ∑ j ∈ Finset.range (n + 1),
          ∑ j' ∈ Finset.range (m - n + 1),
          carlemanG g (n - j) * carlemanG g (m - n - j') * π j * π j' := by
  rw [piCoeff_def]
  simp only [liftedRiccatiMatrix_def, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ i ∈ Finset.range (m + 1),
      if m - i = 0 then matrixTransform (carlemanPi π) (carlemanF f) i else 0) =
      matrixTransform (carlemanPi π) (carlemanF f) m := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro i hi hne
      have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
      simp [show m - i ≠ 0 by omega]
    · exact fun hm ↦ (hm (Finset.mem_range.2 (Nat.lt_succ_self m))).elim
  have h2 : (∑ i ∈ Finset.range (m + 1),
      if i = 0 then matrixTransform (carlemanPi π) (carlemanF f) (m - i) else 0) =
      matrixTransform (carlemanPi π) (carlemanF f) m := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hne; simp [hne]
    · exact fun h0 ↦ (h0 (Finset.mem_range.2 (Nat.succ_pos m))).elim
  have h3 : (∑ i ∈ Finset.range (m + 1), carlemanQ q i (m - i)) = taylorCoeff q (m + 2) := by
    rw [← piCoeff_def, piCoeff_carlemanQ]
  have hF : matrixTransform (carlemanPi π) (carlemanF f) m =
      ∑ k ∈ Finset.range (m + 1), carlemanF f (m - k) * π k := by
    rw [matrixTransform_carlemanPi_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hquad :
      (∑ n ∈ Finset.range (m + 1),
          r⁻¹ * matrixTransform (carlemanPi π) (carlemanG g) n *
            matrixTransform (carlemanPi π) (carlemanG g) (m - n)) =
        r⁻¹ * ∑ n ∈ Finset.range (m + 1),
          ∑ j ∈ Finset.range (n + 1),
          ∑ j' ∈ Finset.range (m - n + 1),
          carlemanG g (n - j) * carlemanG g (m - n - j') * π j * π j' := by
    simp_rw [mul_assoc r⁻¹, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [matrixTransform_carlemanPi_eq_sum_range, matrixTransform_carlemanPi_eq_sum_range,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j' _ ↦ by ring
  rw [h1, h2, h3, hF, hquad]
  ring

private noncomputable def carlemanPiStepRhs (f g q : ℝ → ℝ) (r : ℝ)
    (π : ℕ → ℝ) (m : ℕ) : ℝ :=
  taylorCoeff q (m + 3) +
    2 * ∑ k ∈ Finset.range (m + 1),
      (taylorCoeff f (m + 2 - k) -
        taylorCoeff g 0 * taylorCoeff g (m + 1 - k) * π 0 / r) * π k -
    r⁻¹ * ∑ n ∈ Finset.Ico 1 (m + 1),
      ∑ j ∈ Finset.range (n + 1),
      ∑ j' ∈ Finset.range (m + 1 - n + 1),
        taylorCoeff g (n - j) * taylorCoeff g (m + 1 - n - j') * π j * π j'

private lemma carlemanPiStepRhs_congr {f g q : ℝ → ℝ} {r : ℝ} {π₁ π₂ : ℕ → ℝ} {m : ℕ}
    (h : ∀ j < m + 1, π₁ j = π₂ j) :
    carlemanPiStepRhs f g q r π₁ m = carlemanPiStepRhs f g q r π₂ m := by
  dsimp only [carlemanPiStepRhs]
  rw [h 0 (Nat.succ_pos m)]
  have hs1 :
      (∑ k ∈ Finset.range (m + 1),
        (taylorCoeff f (m + 2 - k) -
          taylorCoeff g 0 * taylorCoeff g (m + 1 - k) * π₂ 0 / r) * π₁ k) =
        ∑ k ∈ Finset.range (m + 1),
          (taylorCoeff f (m + 2 - k) -
            taylorCoeff g 0 * taylorCoeff g (m + 1 - k) * π₂ 0 / r) * π₂ k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.mem_range.1 hk)]
  have hs2 :
      (∑ n ∈ Finset.Ico 1 (m + 1),
        ∑ j ∈ Finset.range (n + 1),
        ∑ j' ∈ Finset.range (m + 1 - n + 1),
          taylorCoeff g (n - j) * taylorCoeff g (m + 1 - n - j') * π₁ j * π₁ j') =
        ∑ n ∈ Finset.Ico 1 (m + 1),
        ∑ j ∈ Finset.range (n + 1),
        ∑ j' ∈ Finset.range (m + 1 - n + 1),
          taylorCoeff g (n - j) * taylorCoeff g (m + 1 - n - j') * π₂ j * π₂ j' := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_ge : 1 ≤ n := (Finset.mem_Ico.1 hn).1
    have hnm : n < m + 1 := (Finset.mem_Ico.1 hn).2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m + 1 := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) hnm
    refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    have hj'm : j' < m + 1 := by
      have h1 : j' ≤ m + 1 - n := Nat.le_of_lt_succ (Finset.mem_range.1 hj')
      omega
    rw [h j hjm, h j' hj'm]
  rw [hs1, hs2]

private lemma piCoeff_liftedRiccatiMatrix_carlemanPi_succ_eq
    (f g q : ℝ → ℝ) (r : ℝ) (π : ℕ → ℝ) (m : ℕ) :
    piCoeff (liftedRiccatiMatrix f g q r (carlemanPi π)) (m + 1) =
      2 * (taylorCoeff f 1 - r⁻¹ * taylorCoeff g 0 ^ 2 * π 0) * π (m + 1) +
        carlemanPiStepRhs f g q r π m := by
  rw [piCoeff_liftedRiccatiMatrix_carlemanPi_eq]
  have hF_split :
      (∑ k ∈ Finset.range (m + 2), carlemanF f (m + 1 - k) * π k) =
        (∑ k ∈ Finset.range (m + 1), taylorCoeff f (m + 2 - k) * π k) +
          taylorCoeff f 1 * π (m + 1) := by
    rw [Finset.sum_range_succ, Nat.sub_self, carlemanF_def, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    rw [carlemanF_def, show m + 1 - k + 1 = m + 2 - k by omega]
  let S : ℕ → ℝ := fun n ↦
    ∑ j ∈ Finset.range (n + 1),
    ∑ j' ∈ Finset.range (m + 1 - n + 1),
      carlemanG g (n - j) * carlemanG g (m + 1 - n - j') * π j * π j'
  have hS_split :
      (∑ n ∈ Finset.range (m + 2), S n) =
        S 0 + S (m + 1) + ∑ n ∈ Finset.Ico 1 (m + 1), S n := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    have hshift : (∑ k ∈ Finset.range m, S (1 + k)) = ∑ k ∈ Finset.range m, S (k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]
    rw [hshift]
    ring
  have hS0 : S 0 =
      (∑ k ∈ Finset.range (m + 1),
        taylorCoeff g 0 * taylorCoeff g (m + 1 - k) * π 0 * π k) +
        taylorCoeff g 0 ^ 2 * π 0 * π (m + 1) := by
    dsimp [S]
    simp only [carlemanG_def]
    conv_lhs => rw [Finset.sum_singleton, Nat.sub_zero, Finset.sum_range_succ, Nat.sub_self]
    ring
  have hSm : S (m + 1) =
      (∑ k ∈ Finset.range (m + 1),
        taylorCoeff g 0 * taylorCoeff g (m + 1 - k) * π 0 * π k) +
        taylorCoeff g 0 ^ 2 * π 0 * π (m + 1) := by
    dsimp [S]
    simp only [Nat.sub_self, carlemanG_def]
    conv_lhs => rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (0 + 1 : ℕ) = 1 from rfl, Finset.sum_range_one, Nat.sub_zero]; ring
    · rw [show (0 + 1 : ℕ) = 1 from rfl, Finset.sum_range_one, Nat.sub_self]; ring
  have hIco :
      (∑ n ∈ Finset.Ico 1 (m + 1), S n) =
        ∑ n ∈ Finset.Ico 1 (m + 1),
        ∑ j ∈ Finset.range (n + 1),
        ∑ j' ∈ Finset.range (m + 1 - n + 1),
          taylorCoeff g (n - j) * taylorCoeff g (m + 1 - n - j') * π j * π j' :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by simp [carlemanG_def]
  have hcomb :
      2 * ∑ k ∈ Finset.range (m + 1), taylorCoeff f (m + 2 - k) * π k -
          r⁻¹ * (2 * ∑ k ∈ Finset.range (m + 1),
            taylorCoeff g 0 * taylorCoeff g (m + 1 - k) * π 0 * π k) =
        2 * ∑ k ∈ Finset.range (m + 1),
          (taylorCoeff f (m + 2 - k) -
            taylorCoeff g 0 * taylorCoeff g (m + 1 - k) * π 0 / r) * π k := by
    rw [← mul_assoc r⁻¹ 2, mul_comm r⁻¹ 2, mul_assoc 2 r⁻¹, ← mul_sub, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_mul_inv]; ring
  rw [hF_split, hS_split, hS0, hSm, hIco, show m + 1 + 2 = m + 3 by omega]
  dsimp only [carlemanPiStepRhs]
  linarith [hcomb]

/-- Finite-prefix characterization of `carlemanPiSol`: for any `N ≥ 1`, the first `N`
anti-diagonal sums of `liftedRiccatiMatrix f g q r (carlemanPi π)` vanish with `0 < π 0`
if and only if `π m = carlemanPiSol f g q r m` for all `m < N`. -/
theorem piCoeff_liftedRiccatiMatrix_eq_zero_iff_prefix {f g q : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) (π : ℕ → ℝ) :
    (0 < π 0 ∧ ∀ m < N, piCoeff (liftedRiccatiMatrix f g q r (carlemanPi π)) m = 0) ↔
      ∀ m < N, π m = carlemanPiSol f g q r m := by
  have hΔ : 0 < hamDelta f g q r := hamDelta_pos hr hq2 hg0
  have h2Δ : 2 * Real.sqrt (hamDelta f g q r) ≠ 0 :=
    (mul_pos two_pos (Real.sqrt_pos.2 hΔ)).ne'
  have hpole :
      taylorCoeff f 1 - r⁻¹ * taylorCoeff g 0 ^ 2 * carlemanPiSol f g q r 0 =
        -Real.sqrt (hamDelta f g q r) := by
    have hcl := closedLoopPole_riccatiRootPos (f := f) (g := g) (q := q) hr.ne' hg0
    rw [← two_mul_carlemanPiSol_zero_eq_riccatiRootPos] at hcl
    have heq : taylorCoeff f 1 - r⁻¹ * taylorCoeff g 0 ^ 2 * carlemanPiSol f g q r 0 =
        taylorCoeff f 1 - taylorCoeff g 0 ^ 2 / (2 * r) * (2 * carlemanPiSol f g q r 0) := by
      rw [div_eq_mul_inv, mul_inv]; ring
    exact heq.trans hcl
  have h0_iff :
      (0 < π 0 ∧ piCoeff (liftedRiccatiMatrix f g q r (carlemanPi π)) 0 = 0) ↔
        π 0 = carlemanPiSol f g q r 0 := by
    have hpi0 : piCoeff (liftedRiccatiMatrix f g q r (carlemanPi π)) 0 =
        scalarRiccatiResidual f g q r (2 * π 0) := by
      rw [piCoeff_def, Finset.sum_range_one, Nat.sub_zero]
      exact (liftedRiccatiMatrix_zero_zero f g q r π).1
    rw [hpi0, scalarRiccatiResidual_eq_zero_iff hr.ne' hg0 hΔ.le,
      ← two_mul_carlemanPiSol_zero_eq_riccatiRootPos]
    have hneg : riccatiRootNeg f g q r < 0 :=
      (riccatiRootPos_pos_and_riccatiRootNeg_neg hr hq2 hg0).2
    have hpos : 0 < carlemanPiSol f g q r 0 := carlemanPiSol_zero_pos hr hq2 hg0
    constructor
    · rintro ⟨hπ0, h2 | h2⟩ <;> linarith
    · intro hπ0; exact ⟨hπ0 ▸ hpos, Or.inl (by rw [hπ0])⟩
  have hsol_step : ∀ k : ℕ, carlemanPiSol f g q r (k + 1) =
      (2 * Real.sqrt (hamDelta f g q r))⁻¹ *
        carlemanPiStepRhs f g q r (carlemanPiSol f g q r) k := fun k ↦
    carlemanPiSol_succ f g q r k
  constructor
  · rintro ⟨hπ0, hzero⟩ m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | k
      · exact h0_iff.1 ⟨hπ0, hzero 0 hN⟩
      · have hk0 : 0 < k + 1 := Nat.succ_pos k
        have hπ_0 : π 0 = carlemanPiSol f g q r 0 := ih 0 hk0 (lt_trans hk0 hm)
        have hstep := piCoeff_liftedRiccatiMatrix_carlemanPi_succ_eq f g q r π k
        rw [hzero (k + 1) hm, hπ_0, hpole] at hstep
        have hmul : (2 * Real.sqrt (hamDelta f g q r)) * π (k + 1) =
            carlemanPiStepRhs f g q r π k := by linarith
        have hlin : π (k + 1) =
            (2 * Real.sqrt (hamDelta f g q r))⁻¹ * carlemanPiStepRhs f g q r π k := by
          rw [← hmul, ← mul_assoc, inv_mul_cancel₀ h2Δ, one_mul]
        rw [hlin, hsol_step k, carlemanPiStepRhs_congr (fun j hj ↦ ih j hj (lt_trans hj hm))]
  · intro heq
    have hπ_0 : π 0 = carlemanPiSol f g q r 0 := heq 0 hN
    refine ⟨(h0_iff.2 hπ_0).1, fun m hm ↦ ?_⟩
    rcases m with _ | k
    · exact (h0_iff.2 hπ_0).2
    · rw [piCoeff_liftedRiccatiMatrix_carlemanPi_succ_eq, hπ_0, hpole, heq (k + 1) hm,
        hsol_step k, carlemanPiStepRhs_congr (fun j hj ↦ heq j (lt_trans hj hm))]
      let B : ℝ := carlemanPiStepRhs f g q r (carlemanPiSol f g q r) k
      have hmul : (2 * Real.sqrt (hamDelta f g q r)) *
          (2 * Real.sqrt (hamDelta f g q r))⁻¹ = 1 := mul_inv_cancel₀ h2Δ
      change 2 * -Real.sqrt (hamDelta f g q r) *
          ((2 * Real.sqrt (hamDelta f g q r))⁻¹ * B) + B = 0
      linear_combination -B * hmul

/-- Under `0 < r`, `0 < q_2`, and `g_0 ≠ 0`, a sequence `π` solves `liftedRiccatiQuadEq f g q r π`
with `0 < π 0` if and only if `π = carlemanPiSol f g q r`. -/
theorem liftedRiccatiQuadEq_pos_iff_eq_carlemanPiSol {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0) (π : ℕ → ℝ) :
    (0 < π 0 ∧ liftedRiccatiQuadEq f g q r π) ↔ π = carlemanPiSol f g q r := by
  rw [liftedRiccatiQuadEq_iff]
  constructor
  · rintro ⟨hπ0, hquad⟩
    ext m
    exact (piCoeff_liftedRiccatiMatrix_eq_zero_iff_prefix hr hq2 hg0
      (Nat.succ_pos m) π).1 ⟨hπ0, fun k _ ↦ hquad k⟩ m (Nat.lt_succ_self m)
  · rintro rfl
    refine ⟨carlemanPiSol_zero_pos hr hq2 hg0, fun m ↦ ?_⟩
    exact ((piCoeff_liftedRiccatiMatrix_eq_zero_iff_prefix hr hq2 hg0
      (Nat.succ_pos m) (carlemanPiSol f g q r)).2 (fun _ _ ↦ rfl)).2 m (Nat.lt_succ_self m)

private lemma eventually_nonneg_q_nhds {q : ℝ → ℝ}
    (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0) (hq2 : 0 < taylorCoeff q 2) (hq_an : AnalyticAt ℝ q 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), 0 ≤ q s := by
  let q₂ : ℝ → ℝ := dslope (dslope q 0) 0
  have hq₂_an : AnalyticAt ℝ q₂ 0 := (hq_an.dslope 0).dslope 0
  have hq₂_0 : q₂ 0 = taylorCoeff q 2 := by
    change dslope (dslope q 0) 0 0 = taylorCoeff q 2
    rw [← taylorCoeff_zero (dslope (dslope q 0) 0), taylorCoeff_dslope, taylorCoeff_dslope]
  have hq₂_pos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < q₂ s :=
    hq₂_an.continuousAt.eventually (by rw [hq₂_0]; exact Ioi_mem_nhds hq2)
  filter_upwards [hq₂_pos] with s hs
  have h1 : s * dslope q 0 s = q s := by
    simpa [sub_zero, hq0, smul_eq_mul] using sub_smul_dslope q 0 s
  have h2 : s * q₂ s = dslope q 0 s := by
    simpa [q₂, sub_zero, dslope_same, hq1, smul_eq_mul] using sub_smul_dslope (dslope q 0) 0 s
  have hsq : q s = s ^ 2 * q₂ s := by rw [← h1, ← h2]; ring
  rw [hsq]
  exact mul_nonneg (sq_nonneg s) hs.le

/-- Recursive solution of the lifted Riccati equation: under the standing assumptions at the origin
(`0 < r`, `f 0 = 0`, `q 0 = 0`, `q' 0 = 0`, `0 < q_2`, `g_0 ≠ 0`, and `f, g, q` analytic at `0`),
the lifted Riccati-type equation `liftedRiccatiQuadEq f g q r π` has a unique solution with
`0 < π 0`, given explicitly by `carlemanPiSol f g q r`, and for all `m : ℕ` we have
`2 * carlemanPiSol f g q r m = hjbCoeff f g q r (m + 1)`. -/
theorem thm_HJBcoefficient {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0) :
    (∃! π : ℕ → ℝ, 0 < π 0 ∧ liftedRiccatiQuadEq f g q r π) ∧
      0 < carlemanPiSol f g q r 0 ∧
      liftedRiccatiQuadEq f g q r (carlemanPiSol f g q r) ∧
      carlemanPiSol f g q r 0 =
        r * (taylorCoeff g 0)⁻¹ ^ 2 * (taylorCoeff f 1 + Real.sqrt (hamDelta f g q r)) ∧
      (∀ m : ℕ, carlemanPiSol f g q r (m + 1) =
        (2 * Real.sqrt (hamDelta f g q r))⁻¹ *
          (taylorCoeff q (m + 3) +
            2 * ∑ k ∈ Finset.range (m + 1),
              (taylorCoeff f (m + 2 - k) -
                taylorCoeff g 0 * taylorCoeff g (m + 1 - k) *
                  carlemanPiSol f g q r 0 / r) *
                carlemanPiSol f g q r k -
            r⁻¹ * ∑ n ∈ Finset.Ico 1 (m + 1),
              ∑ j ∈ Finset.range (n + 1),
              ∑ j' ∈ Finset.range (m + 1 - n + 1),
                taylorCoeff g (n - j) * taylorCoeff g (m + 1 - n - j') *
                  carlemanPiSol f g q r j * carlemanPiSol f g q r j')) ∧
      (∀ m : ℕ, 2 * carlemanPiSol f g q r m = hjbCoeff f g q r (m + 1)) := by
  have hsol := (liftedRiccatiQuadEq_pos_iff_eq_carlemanPiSol (f := f) (g := g) (q := q)
    hr hq2 hg0 (carlemanPiSol f g q r)).2 rfl
  have hexu : ∃! π : ℕ → ℝ, 0 < π 0 ∧ liftedRiccatiQuadEq f g q r π := by
    refine ⟨carlemanPiSol f g q r, hsol, fun π hπ ↦ ?_⟩
    exact (liftedRiccatiQuadEq_pos_iff_eq_carlemanPiSol hr hq2 hg0 π).1 hπ
  have hg0' : g 0 ≠ 0 := by simpa using hg0
  have hW_an : AnalyticAt ℝ (hjbValueDeriv f g q r) 0 :=
    analyticAt_hjbValueDeriv hr hf0 hq0 hq1 hq2 hg0 hf hg hq
  have hW0 : hjbValueDeriv f g q r 0 = 0 := hjbValueDeriv_at_zero r hf0
  have hq_nn : ∀ᶠ x in 𝓝 0, 0 ≤ q x := eventually_nonneg_q_nhds hq0 hq1 hq2 hq
  have hg_ne : ∀ᶠ x in 𝓝 0, g x ≠ 0 := hg.continuousAt.eventually_ne hg0'
  have hW_hjb : ∀ᶠ x in 𝓝 0, hjbResidual f g q r (hjbValueDeriv f g q r) x = 0 := by
    filter_upwards [hq_nn, hg_ne] with x hqx hgx
    exact hjbResidual_hjbValueDeriv_eq_zero hr hf0 hq0 hq1
      hf.differentiableAt hg.differentiableAt hq.differentiableAt hqx hgx
  have hconv : liftedRiccatiQuadEq f g q r
      (fun k ↦ taylorCoeff (hjbValueDeriv f g q r) (k + 1) / 2) :=
    cor_U_converse_analytic hf0 hq0 hq1 hW0 hf hg hq hW_an hW_hjb
  have hdW : deriv (hjbValueDeriv f g q r) 0 = riccatiRootPos f g q r :=
    (hasDerivAt_hjbValueDeriv_zero r hf0 hq0 hq1 hg0' hf hg hq).deriv
  have hpos_v : 0 < taylorCoeff (hjbValueDeriv f g q r) (0 + 1) / 2 := by
    rw [zero_add, taylorCoeff_one, hdW]
    exact half_pos (riccatiRootPos_pos_and_riccatiRootNeg_neg hr hq2 hg0).1
  have heq_sol :
      (fun k ↦ taylorCoeff (hjbValueDeriv f g q r) (k + 1) / 2) = carlemanPiSol f g q r :=
    (liftedRiccatiQuadEq_pos_iff_eq_carlemanPiSol hr hq2 hg0 _).1 ⟨hpos_v, hconv⟩
  refine ⟨hexu, hsol.1, hsol.2, carlemanPiSol_zero f g q r, carlemanPiSol_succ f g q r,
    fun m ↦ ?_⟩
  have hm := congrFun heq_sol m
  rw [← hm, hjbCoeff_def]
  ring

end Recursion

section FiniteSection

/-- Finite-section Carleman state vector `Ψ_N(x) = [x, x^2, ..., x^N]ᵀ`. -/
def carlemanStateFin (N : ℕ) (x : ℝ) : Fin N → ℝ :=
  fun i ↦ x ^ (i.1 + 1)

theorem carlemanStateFin_def (N : ℕ) (x : ℝ) : carlemanStateFin N x = fun i ↦ x ^ (i.1 + 1) := (rfl)

@[simp]
theorem carlemanStateFin_apply (N : ℕ) (x : ℝ) (i : Fin N) :
    carlemanStateFin N x i = x ^ (i.1 + 1) := (rfl)

theorem carlemanStateFin_zero (N : ℕ) (i : Fin N) : carlemanStateFin N 0 i = 0 := by simp

theorem carlemanStateFin_eq_carlemanState (N : ℕ) (x : ℝ) (i : Fin N) :
    carlemanStateFin N x i = carlemanState x i.1 := by
  rw [carlemanStateFin_apply, carlemanState_def]

/-- Finite-section lower-triangular Toeplitz matrix `Π_N` of size `N × N`. -/
def carlemanPiFin (N : ℕ) (π : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j.1 ≤ i.1 then π (i.1 - j.1) else 0

theorem carlemanPiFin_def (N : ℕ) (π : ℕ → ℝ) :
    carlemanPiFin N π = Matrix.of fun i j ↦ if j.1 ≤ i.1 then π (i.1 - j.1) else 0 := (rfl)

@[simp]
theorem carlemanPiFin_apply (N : ℕ) (π : ℕ → ℝ) (i j : Fin N) :
    carlemanPiFin N π i j = if j.1 ≤ i.1 then π (i.1 - j.1) else 0 := (rfl)

theorem carlemanPiFin_apply_le (N : ℕ) (π : ℕ → ℝ) {i j : Fin N} (h : j.1 ≤ i.1) :
    carlemanPiFin N π i j = π (i.1 - j.1) := by simp [h]

theorem carlemanPiFin_apply_gt (N : ℕ) (π : ℕ → ℝ) {i j : Fin N} (h : i.1 < j.1) :
    carlemanPiFin N π i j = 0 := by simp [h.not_ge]

theorem carlemanPiFin_eq_carlemanPi (N : ℕ) (π : ℕ → ℝ) (i j : Fin N) :
    carlemanPiFin N π i j = carlemanPi π i.1 j.1 := by
  rw [carlemanPiFin_apply, carlemanPi_def, lowerTriangularToeplitz_def]

/-- Truncated input coefficient vector `g_N = [g_0, ..., g_{N-1}]ᵀ`. -/
noncomputable def carlemanGFin (N : ℕ) (g : ℝ → ℝ) : Fin N → ℝ :=
  fun i ↦ taylorCoeff g i.1

theorem carlemanGFin_def (N : ℕ) (g : ℝ → ℝ) : carlemanGFin N g = fun i ↦ taylorCoeff g i.1 := (rfl)

@[simp]
theorem carlemanGFin_apply (N : ℕ) (g : ℝ → ℝ) (i : Fin N) :
    carlemanGFin N g i = taylorCoeff g i.1 := (rfl)

theorem carlemanGFin_eq_carlemanG (N : ℕ) (g : ℝ → ℝ) (i : Fin N) :
    carlemanGFin N g i = carlemanG g i.1 := by
  rw [carlemanGFin_apply, carlemanG_def]

/-- Truncated drift coefficient vector `f_N = [f_1, ..., f_N]ᵀ`. -/
noncomputable def carlemanFFin (N : ℕ) (f : ℝ → ℝ) : Fin N → ℝ :=
  fun i ↦ carlemanF f i.1

theorem carlemanFFin_def (N : ℕ) (f : ℝ → ℝ) : carlemanFFin N f = fun i ↦ carlemanF f i.1 := (rfl)

@[simp]
theorem carlemanFFin_apply (N : ℕ) (f : ℝ → ℝ) (i : Fin N) :
    carlemanFFin N f i = carlemanF f i.1 := (rfl)

/-- Truncated rank-1 matrix `Ā_N = f_N e₁ᵀ` of size `N × N`. -/
noncomputable def carlemanAbarFin (N : ℕ) (f : ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j.1 = 0 then carlemanF f i.1 else 0

theorem carlemanAbarFin_def (N : ℕ) (f : ℝ → ℝ) :
    carlemanAbarFin N f = Matrix.of fun i j ↦ if j.1 = 0 then carlemanF f i.1 else 0 := (rfl)

@[simp]
theorem carlemanAbarFin_apply (N : ℕ) (f : ℝ → ℝ) (i j : Fin N) :
    carlemanAbarFin N f i j = if j.1 = 0 then carlemanF f i.1 else 0 := (rfl)

theorem carlemanAbarFin_eq_carlemanAbar (N : ℕ) (f : ℝ → ℝ) (i j : Fin N) :
    carlemanAbarFin N f i j = carlemanAbar f i.1 j.1 := by
  rw [carlemanAbarFin_apply, carlemanAbar_def]

/-- Truncated symmetric tridiagonal cost matrix `Q_N` of size `N × N`. -/
noncomputable def carlemanQFin (N : ℕ) (q : ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ carlemanQ q i.1 j.1

theorem carlemanQFin_def (N : ℕ) (q : ℝ → ℝ) :
    carlemanQFin N q = Matrix.of fun i j ↦ carlemanQ q i.1 j.1 := (rfl)

@[simp]
theorem carlemanQFin_apply (N : ℕ) (q : ℝ → ℝ) (i j : Fin N) :
    carlemanQFin N q i j = carlemanQ q i.1 j.1 := (rfl)

/-- Anti-diagonal sum `∑_{i+j=m} M_{i,j}` of an `N × N` matrix `M`. -/
def piCoeffFin (N : ℕ) (M : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i.1 + j.1 = m then M i j else 0

theorem piCoeffFin_def (N : ℕ) (M : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) :
    piCoeffFin N M m = ∑ i : Fin N, ∑ j : Fin N, if i.1 + j.1 = m then M i j else 0 := (rfl)

private lemma sum_fin_eq_sum_range {N : ℕ} (F : Fin N → ℝ) :
    ∑ i : Fin N, F i = ∑ k ∈ Finset.range N, if hk : k < N then F ⟨k, hk⟩ else 0 := by
  refine Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_range.2 i.2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, Finset.mem_range.1 hk⟩, Finset.mem_univ _, rfl⟩) ?_
  intro i _; split_ifs <;> first | rfl | exact absurd i.2 ‹_›

theorem piCoeffFin_eq_piCoeff {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (P : ℕ → ℕ → ℝ)
    (hMP : ∀ i j : Fin N, M i j = P i.1 j.1) {m : ℕ} (hm : m < N) :
    piCoeffFin N M m = piCoeff P m := by
  rw [piCoeffFin_def, piCoeff_def]
  have hinner : ∀ i : Fin N,
      (∑ j : Fin N, if i.1 + j.1 = m then M i j else 0) =
        if i.1 ≤ m then P i.1 (m - i.1) else 0 := fun i ↦ by
    by_cases him : i.1 ≤ m
    · let j₀ : Fin N := ⟨m - i.1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · have heq : i.1 + j₀.1 = m := by dsimp [j₀]; omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h,
          ite_eq_left_iff.mpr fun h ↦ absurd him h, hMP i j₀]
      · intro j _ hne
        have hne_val : j.1 ≠ m - i.1 := fun h ↦ hne (Fin.ext h)
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      · exact fun hj0 ↦ (hj0 (Finset.mem_univ j₀)).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h him]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  simp_rw [hinner]
  rw [sum_fin_eq_sum_range]
  have hterm : ∀ k ∈ Finset.range N,
      (if hk : k < N then (if k ≤ m then P k (m - k) else 0) else 0) =
        if k ≤ m then P k (m - k) else 0 := fun k hk ↦
    dite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.1 hk) h
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : Finset.filter (fun i ↦ i ≤ m) (Finset.range N) = Finset.range (m + 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]

/-- Finite-section value gradient approximation `U_N(x) = 2 Ψ_N(x)ᵀ Π_N e₁`. -/
def liftedUFin (N : ℕ) (π : ℕ → ℝ) (x : ℝ) : ℝ :=
  2 * ∑ i : Fin N, carlemanStateFin N x i *
    ∑ j : Fin N, carlemanPiFin N π i j * (if j.1 = 0 then 1 else 0)

theorem liftedUFin_def (N : ℕ) (π : ℕ → ℝ) (x : ℝ) :
    liftedUFin N π x =
      2 * ∑ i : Fin N, carlemanStateFin N x i *
        ∑ j : Fin N, carlemanPiFin N π i j * (if j.1 = 0 then 1 else 0) := (rfl)

@[simp]
theorem liftedUFin_zero (N : ℕ) (π : ℕ → ℝ) : liftedUFin N π 0 = 0 := by simp [liftedUFin_def]

/-- Finite-section feedback approximation `u_N(x) = -r⁻¹ Ψ_N(x)ᵀ Π_N g_N`. -/
noncomputable def liftedFeedbackFin (N : ℕ) (π : ℕ → ℝ) (g : ℝ → ℝ) (r x : ℝ) : ℝ :=
  -r⁻¹ * ∑ i : Fin N, carlemanStateFin N x i *
    ∑ j : Fin N, carlemanPiFin N π i j * carlemanGFin N g j

theorem liftedFeedbackFin_def (N : ℕ) (π : ℕ → ℝ) (g : ℝ → ℝ) (r x : ℝ) :
    liftedFeedbackFin N π g r x =
      -r⁻¹ * ∑ i : Fin N, carlemanStateFin N x i *
        ∑ j : Fin N, carlemanPiFin N π i j * carlemanGFin N g j := (rfl)

@[simp]
theorem liftedFeedbackFin_zero (N : ℕ) (π : ℕ → ℝ) (g : ℝ → ℝ) (r : ℝ) :
    liftedFeedbackFin N π g r 0 = 0 := by simp [liftedFeedbackFin_def]

/-- Truncated sum formula `U_N(x) = ∑_{k=0}^{N-1} 2 π_k x^{k+1}`. -/
theorem liftedUFin_eq_sum (N : ℕ) (π : ℕ → ℝ) (x : ℝ) :
    liftedUFin N π x = ∑ k ∈ Finset.range N, 2 * π k * x ^ (k + 1) := by
  rw [liftedUFin_def, Finset.mul_sum, sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.1 hk
  split_ifs
  let i : Fin N := ⟨k, hkN⟩
  let j₀ : Fin N := ⟨0, Nat.zero_lt_of_lt hkN⟩
  have hinner :
      (∑ j : Fin N, carlemanPiFin N π i j * (if j.1 = 0 then (1 : ℝ) else 0)) = π k := by
    rw [Finset.sum_eq_single j₀]
    · simp [j₀, i]
    · intro j _ hne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hne, mul_zero]
    · exact fun hj0 ↦ (hj0 (Finset.mem_univ j₀)).elim
  change 2 * (carlemanStateFin N x i *
    ∑ j : Fin N, carlemanPiFin N π i j * (if j.1 = 0 then (1 : ℝ) else 0)) = _
  rw [hinner, carlemanStateFin_apply]; ring

/-- `liftedUFin N (carlemanPiSol f g q r) x` is the degree-`N` Maclaurin polynomial of
`hjbValueDeriv f g q r` (since `hjbCoeff f g q r 0 = 0`). -/
theorem liftedUFin_carlemanPiSol_eq_taylor {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0)
    (N : ℕ) (x : ℝ) :
    liftedUFin N (carlemanPiSol f g q r) x =
      ∑ k ∈ Finset.range N, hjbCoeff f g q r (k + 1) * x ^ (k + 1) := by
  rw [liftedUFin_eq_sum]
  have hcoeff := (thm_HJBcoefficient hr hf0 hq0 hq1 hq2 hg0 hf hg hq).2.2.2.2.2
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hcoeff k]

private lemma carlemanPiFin_mulVec_eq {N : ℕ} (π c : ℕ → ℝ) (i : Fin N) :
    (carlemanPiFin N π *ᵥ fun j : Fin N ↦ c j.1) i =
      matrixTransform (carlemanPi π) c i.1 := by
  rw [Matrix.mulVec, dotProduct, sum_fin_eq_sum_range,
    (isLowerTriangularMatrix_carlemanPi π).matrixTransform_apply]
  have hterm : ∀ j : ℕ,
      (if hj : j < N then carlemanPiFin N π i ⟨j, hj⟩ * c j else 0) =
        if j ≤ i.1 then carlemanPi π i.1 j * c j else 0 := fun j ↦ by
    split_ifs with hjN hji hji'
    · rw [carlemanPiFin_eq_carlemanPi]
    · rw [carlemanPiFin_eq_carlemanPi, carlemanPi_def,
        lowerTriangularToeplitz_apply_gt _ (lt_of_not_ge hji), zero_mul]
    · exfalso; exact hjN (lt_of_le_of_lt hji' i.2)
    · rfl
  simp_rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ Nat.lt_succ_of_le h.2, fun h ↦ ⟨lt_of_lt_of_le h i.2, Nat.le_of_lt_succ h⟩⟩

/-- Truncated feedback sum `u_N(x) = -r⁻¹ ∑_{i=0}^{N-1} (Π g)_i x^{i+1}`. -/
theorem liftedFeedbackFin_eq_sum (N : ℕ) (π : ℕ → ℝ) (g : ℝ → ℝ) (r x : ℝ) :
    liftedFeedbackFin N π g r x =
      -r⁻¹ * ∑ i ∈ Finset.range N, liftedControlVec π g i * x ^ (i + 1) := by
  rw [liftedFeedbackFin_def, sum_fin_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.1 hk
  split_ifs
  let i : Fin N := ⟨k, hkN⟩
  have hm : (∑ j : Fin N, carlemanPiFin N π i j * carlemanGFin N g j) =
      liftedControlVec π g k := by
    simpa [Matrix.mulVec, dotProduct, carlemanGFin_apply, carlemanG_def,
      liftedControlVec_def] using carlemanPiFin_mulVec_eq (N := N) π (carlemanG g) i
  change carlemanStateFin N x i *
    (∑ j : Fin N, carlemanPiFin N π i j * carlemanGFin N g j) = _
  rw [hm, carlemanStateFin_apply]; ring

/-- Entrywise equality between the `N × N` finite-section Riccati matrix and the top-left
`N × N` block of `liftedRiccatiMatrix f g q r (carlemanPi π)`. -/
theorem finiteSection_riccatiMatrix_entry (f g q : ℝ → ℝ) (r : ℝ) (N : ℕ) (π : ℕ → ℝ)
    (i j : Fin N) :
    (carlemanPiFin N π * carlemanAbarFin N f +
        (carlemanAbarFin N f)ᵀ * (carlemanPiFin N π)ᵀ +
        carlemanQFin N q -
        r⁻¹ • Matrix.vecMulVec (carlemanPiFin N π *ᵥ carlemanGFin N g)
          (carlemanPiFin N π *ᵥ carlemanGFin N g)) i j =
      liftedRiccatiMatrix f g q r (carlemanPi π) i.1 j.1 := by
  have hPiF : ∀ p s : Fin N,
      (carlemanPiFin N π * carlemanAbarFin N f) p s =
        if s.1 = 0 then matrixTransform (carlemanPi π) (carlemanF f) p.1 else 0 := fun p s ↦ by
    rw [Matrix.mul_apply]
    by_cases hs : s.1 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
      simpa [Matrix.mulVec, dotProduct, carlemanAbarFin_apply, hs] using
        carlemanPiFin_mulVec_eq (N := N) π (carlemanF f) p
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
      simp [carlemanAbarFin_apply, hs]
  have hPiG : ∀ p : Fin N,
      (carlemanPiFin N π *ᵥ carlemanGFin N g) p =
        matrixTransform (carlemanPi π) (carlemanG g) p.1 := fun p ↦ by
    simpa [carlemanGFin_def, carlemanG_def] using
      carlemanPiFin_mulVec_eq (N := N) π (carlemanG g) p
  have htr : ((carlemanAbarFin N f)ᵀ * (carlemanPiFin N π)ᵀ) i j =
      (carlemanPiFin N π * carlemanAbarFin N f) j i := by
    rw [← Matrix.transpose_mul, Matrix.transpose_apply]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, carlemanQFin_apply, htr, hPiF, hPiG]
  rw [liftedRiccatiMatrix_def]; ring

theorem carlemanPiFin_eq_iff (N : ℕ) (π₁ π₂ : ℕ → ℝ) :
    carlemanPiFin N π₁ = carlemanPiFin N π₂ ↔ ∀ m < N, π₁ m = π₂ m := by
  constructor
  · intro heq m hm
    have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦
      M ⟨m, hm⟩ ⟨0, Nat.zero_lt_of_lt hm⟩) heq
    simpa [carlemanPiFin_apply] using hij
  · intro h; ext i j; simp only [carlemanPiFin_apply]
    split_ifs with hij
    · exact h (i.1 - j.1) (by omega)
    · rfl

/-- **Finite-section exactness**: for any `N ≥ 1`, the `N × N` finite-section Riccati matrix
`R_N` agrees entry-by-entry with the top-left `N × N` submatrix of `liftedRiccatiMatrix`, and
its first `N` anti-diagonal sums vanish with `0 < π_N 0` if and only if the truncated Toeplitz
coefficients agree with `carlemanPiSol f g q r` for all `m < N` (equivalently
`carlemanPiFin N π_N = carlemanPiFin N (carlemanPiSol f g q r)`). -/
theorem finiteSection_riccati_exactness {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) (π_N : ℕ → ℝ) :
    let R_N := carlemanPiFin N π_N * carlemanAbarFin N f +
      (carlemanAbarFin N f)ᵀ * (carlemanPiFin N π_N)ᵀ +
      carlemanQFin N q -
      r⁻¹ • Matrix.vecMulVec (carlemanPiFin N π_N *ᵥ carlemanGFin N g)
        (carlemanPiFin N π_N *ᵥ carlemanGFin N g)
    (∀ i j : Fin N, R_N i j = liftedRiccatiMatrix f g q r (carlemanPi π_N) i.1 j.1) ∧
      ((0 < π_N 0 ∧ ∀ m < N, piCoeffFin N R_N m = 0) ↔
        ∀ m < N, π_N m = carlemanPiSol f g q r m) ∧
      ((0 < π_N 0 ∧ ∀ m < N, piCoeffFin N R_N m = 0) ↔
        carlemanPiFin N π_N = carlemanPiFin N (carlemanPiSol f g q r)) := by
  intro R_N
  have hentry := finiteSection_riccatiMatrix_entry f g q r N π_N
  have hanti : ∀ m < N,
      piCoeffFin N R_N m = piCoeff (liftedRiccatiMatrix f g q r (carlemanPi π_N)) m :=
    fun m hm ↦ piCoeffFin_eq_piCoeff R_N (liftedRiccatiMatrix f g q r (carlemanPi π_N)) hentry hm
  have hiff :
      (0 < π_N 0 ∧ ∀ m < N, piCoeffFin N R_N m = 0) ↔
        ∀ m < N, π_N m = carlemanPiSol f g q r m :=
    (and_congr_right fun _ ↦ forall₂_congr fun m hm ↦ by rw [hanti m hm]).trans
      (piCoeff_liftedRiccatiMatrix_eq_zero_iff_prefix hr hq2 hg0 hN π_N)
  exact ⟨hentry, hiff, hiff.trans (carlemanPiFin_eq_iff N π_N (carlemanPiSol f g q r)).symm⟩

end FiniteSection

end Papers.arxiv_2610_04873
