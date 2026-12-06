module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Vinet, Alexei Zhedanov, "Morse momentum
   wavefunctions and rational functions", arXiv:2606.24401 (v1),
   https://arxiv.org/abs/2606.24401. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2606_24401.BidiagonalEigen

/-!
# Generalized Eigenvalue Problem and Bispectral Pencils for Morse Rational Functions

This module formalizes the degree-variable generalized eigenvalue problem (GEVP) for the
rational factors $R_n(p)$ of the momentum-space Morse bound states, including the
cleared-denominator recurrence, the interior quotient relation, the sharp $n = 0$ boundary
equation, the rectangular $N \times (N + 1)$ and boundary-augmented $(N + 1) \times (N + 1)$
tridiagonal matrix pencils, and explicit counterexamples witnessing the boundary-division and
truncation obstructions for a square tridiagonal truncation, all proved under standard Lean
axioms.

## Main declarations

* Cleared-denominator and interior component GEVP equations and sharp $n = 0$ boundary law:
  `Papers.«arxiv-2606.24401».gevpTilde_component`,
  `Papers.«arxiv-2606.24401».gevp_component`,
  `Papers.«arxiv-2606.24401».gevp_boundary_zero`.
* Rectangular and boundary-augmented square tridiagonal matrix pencils:
  `Papers.«arxiv-2606.24401».gevpJ1Rect`,
  `Papers.«arxiv-2606.24401».gevpJ2Rect`,
  `Papers.«arxiv-2606.24401».gevp_rect_pencil`,
  `Papers.«arxiv-2606.24401».gevp_rect_pencil_boundState`,
  `Papers.«arxiv-2606.24401».gevp_rect_pencil_of_ne_zero`,
  `Papers.«arxiv-2606.24401».gevpJ1Square`,
  `Papers.«arxiv-2606.24401».gevpJ2Square`,
  `Papers.«arxiv-2606.24401».gevp_boundary_augmented_square_pencil`,
  `Papers.«arxiv-2606.24401».gevp_boundary_augmented_square_pencil_boundState`,
  `Papers.«arxiv-2606.24401».gevp_boundary_augmented_square_pencil_of_lt_sub_half_ne`,
  `Papers.«arxiv-2606.24401».gevp_boundary_augmented_square_pencil_morseBoundCount`,
  `Papers.«arxiv-2606.24401».gevp_boundary_augmented_square_pencil_of_ne_zero`.
* Boundary-denominator vanishing and square-truncation obstruction theorems:
  `Papers.«arxiv-2606.24401».erratum_gevp_denominator_vanishes_zero`,
  `Papers.«arxiv-2606.24401».erratum_gevp_denominator_vanishes_int`,
  `Papers.«arxiv-2606.24401».erratum_gevp_truncation_false`,
  `Papers.«arxiv-2606.24401».erratum_no_square_tridiagonal_pencil_of_ne_zero`,
  `Papers.«arxiv-2606.24401».erratum_no_square_tridiagonal_pencil`,
  `Papers.«arxiv-2606.24401».erratum_no_square_tridiagonal_pencil_matrix`.
-/

public section

namespace Papers.arxiv_2606_24401

noncomputable section

open Finset Polynomial
open scoped Matrix Nat

/-! ### 1. Component GEVP Identities and Sharp $n = 0$ Boundary Equation -/

private lemma morseRationalR_eq_sum_chiBasis_of_le (g : ℂ) {m M : ℕ} (hm : m ≤ M) (p : ℂ) :
    morseRationalR g m p =
      ∑ k ∈ Finset.range (M + 1), morseCoeffA g m k * chiBasis g k p := by
  rw [morseRationalR_eq_sum_chiBasis]
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hm 1)) ?_
  intro k _ hkm
  have hlt : m < k := by rw [Finset.mem_range] at hkm; omega
  rw [morseCoeffA_eq_zero_of_lt g hlt, zero_mul]

private lemma mul_chiBasis_succ (g p : ℂ) (k : ℕ)
    (hk : -Complex.I * p - g + 3 / 2 + (k : ℂ) ≠ 0) :
    (-Complex.I * p) * chiBasis g (k + 1) p =
      chiBasis g k p + (g - ((k : ℂ) + 1) - 1 / 2) * chiBasis g (k + 1) p := by
  have hstep :
      (-Complex.I * p - g + 3 / 2 + (k : ℂ)) * chiBasis g (k + 1) p = chiBasis g k p := by
    rw [chiBasis_apply, chiBasis_apply, ascPochhammer_succ_eval, mul_inv, mul_left_comm,
      mul_inv_cancel₀ hk, mul_one]
  calc (-Complex.I * p) * chiBasis g (k + 1) p
      = (-Complex.I * p - g + 3 / 2 + (k : ℂ)) * chiBasis g (k + 1) p +
          (g - ((k : ℂ) + 1) - 1 / 2) * chiBasis g (k + 1) p := by ring
    _ = chiBasis g k p + (g - ((k : ℂ) + 1) - 1 / 2) * chiBasis g (k + 1) p := by rw [hstep]

private lemma neg_I_mul_sum_chiBasis (g p : ℂ) (n : ℕ) (d : ℕ → ℂ)
    (hd0 : d 0 = 0) (hdtop : d (n + 2) = 0)
    (hp : ∀ j < n + 1, -Complex.I * p - g + 3 / 2 + (j : ℂ) ≠ 0) :
    (-Complex.I * p) * ∑ k ∈ Finset.range (n + 2), d k * chiBasis g k p =
      ∑ k ∈ Finset.range (n + 2),
        (d (k + 1) + (g - (k : ℂ) - 1 / 2) * d k) * chiBasis g k p := by
  have hsplit :
      (-Complex.I * p) * ∑ k ∈ Finset.range (n + 2), d k * chiBasis g k p =
        ∑ k ∈ Finset.range (n + 1),
          d (k + 1) * ((-Complex.I * p) * chiBasis g (k + 1) p) := by
    rw [Finset.sum_range_succ', hd0, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hstep :
      ∑ k ∈ Finset.range (n + 1),
          d (k + 1) * ((-Complex.I * p) * chiBasis g (k + 1) p) =
        ∑ k ∈ Finset.range (n + 1), d (k + 1) * chiBasis g k p +
          ∑ k ∈ Finset.range (n + 1),
            (g - ((k : ℂ) + 1) - 1 / 2) * d (k + 1) * chiBasis g (k + 1) p := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [mul_chiBasis_succ g p k (hp k (Finset.mem_range.mp hk))]
    ring
  have h1 :
      ∑ k ∈ Finset.range (n + 2), d (k + 1) * chiBasis g k p =
        ∑ k ∈ Finset.range (n + 1), d (k + 1) * chiBasis g k p := by
    rw [Finset.sum_range_succ, hdtop, zero_mul, add_zero]
  have h2 :
      ∑ k ∈ Finset.range (n + 2), (g - (k : ℂ) - 1 / 2) * d k * chiBasis g k p =
        ∑ k ∈ Finset.range (n + 1),
          (g - ((k : ℂ) + 1) - 1 / 2) * d (k + 1) * chiBasis g (k + 1) p := by
    rw [Finset.sum_range_succ', hd0, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  rw [hsplit, hstep, ← h1, ← h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma ascPochhammer_succ_left_eval' (n : ℕ) (x : ℂ) :
    (ascPochhammer ℂ (n + 1)).eval x = x * (ascPochhammer ℂ n).eval (x + 1) := by
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

private lemma ascPochhammer_eval_shift_zero_right (x : ℂ) (r : ℕ) :
    (ascPochhammer ℂ (r + 2)).eval x =
      (ascPochhammer ℂ r).eval x * (x + (r : ℂ)) * (x + (r : ℂ) + 1) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]; push_cast; ring

private lemma ascPochhammer_eval_shift_one_mid (x : ℂ) (r : ℕ) :
    (ascPochhammer ℂ (r + 2)).eval (x - 1) =
      (x - 1) * (ascPochhammer ℂ r).eval x * (x + (r : ℂ)) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_left_eval',
    show x - 1 + 1 = x by ring]
  push_cast; ring

private lemma ascPochhammer_eval_shift_two_left (x : ℂ) (r : ℕ) :
    (ascPochhammer ℂ (r + 2)).eval (x - 2) =
      (x - 2) * (x - 1) * (ascPochhammer ℂ r).eval x := by
  rw [ascPochhammer_succ_left_eval', ascPochhammer_succ_left_eval',
    show x - 2 + 1 = x - 1 by ring, show x - 1 + 1 = x by ring]
  ring

private lemma morseCoeffA_recurrence_mul (g : ℂ) (n k : ℕ) :
    2 * ((k : ℂ) + 1) * morseCoeffA g n (k + 1) =
      ((k : ℂ) - (n : ℂ)) * ((k : ℂ) + (n : ℂ) + 1 - 2 * g) * morseCoeffA g n k := by
  rw [morseCoeffA_recurrence]
  have hk : 2 * ((k : ℂ) + 1) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)
  calc 2 * ((k : ℂ) + 1) *
        (((k : ℂ) - (n : ℂ)) * ((k : ℂ) + (n : ℂ) + 1 - 2 * g) / (2 * ((k : ℂ) + 1)) *
          morseCoeffA g n k)
      = ((k : ℂ) - (n : ℂ)) * ((k : ℂ) + (n : ℂ) + 1 - 2 * g) *
          ((2 * ((k : ℂ) + 1)) / (2 * ((k : ℂ) + 1))) * morseCoeffA g n k := by ring
    _ = _ := by rw [div_self hk, mul_one]

private lemma two_mul_morseCoeffA_one (g : ℂ) (n : ℕ) :
    2 * morseCoeffA g n 1 = (-(n : ℂ)) * ((n : ℂ) + 1 - 2 * g) := by
  have h0 := morseCoeffA_recurrence_mul g n 0
  simp only [Nat.cast_zero, zero_add, mul_one, morseCoeffA_zero, zero_sub] at h0
  exact h0

private lemma eight_mul_morseCoeffA_two (g : ℂ) (n : ℕ) :
    8 * morseCoeffA g n 2 =
      (-(n : ℂ)) * (-(n : ℂ) + 1) * ((n : ℂ) + 1 - 2 * g) * ((n : ℂ) + 2 - 2 * g) := by
  have h1 := morseCoeffA_recurrence_mul g n 1
  simp only [Nat.cast_one] at h1
  have h0 := two_mul_morseCoeffA_one g n
  calc 8 * morseCoeffA g n 2
      = 2 * (2 * (1 + 1) * morseCoeffA g n (1 + 1)) := by ring
    _ = (1 - (n : ℂ)) * (1 + (n : ℂ) + 1 - 2 * g) * (2 * morseCoeffA g n 1) := by
        rw [h1]; ring
    _ = _ := by rw [h0]; ring

private def gevpEtaSum (g : ℂ) (n k : ℕ) : ℂ :=
  gevpEta1Tilde g n * morseCoeffA g (n + 1) k +
    gevpEta2Tilde g n * (if n = 0 then 0 else morseCoeffA g (n - 1) k) +
    gevpEta0Tilde g n * morseCoeffA g n k

private def gevpXiSum (g : ℂ) (n k : ℕ) : ℂ :=
  gevpXi1Tilde g n * morseCoeffA g (n + 1) k +
    gevpXi2Tilde g n * (if n = 0 then 0 else morseCoeffA g (n - 1) k) +
    gevpXi0Tilde g n * morseCoeffA g n k

private lemma gevpXiSum_zero (g : ℂ) (n : ℕ) : gevpXiSum g n 0 = 0 := by
  cases n with
  | zero =>
    simp only [gevpXiSum, gevpXi1Tilde_apply, gevpXi2Tilde_apply, gevpXi0Tilde_apply,
      morseCoeffA_zero, ↓reduceIte, mul_zero, add_zero]
    ring
  | succ m =>
    simp only [gevpXiSum, gevpXi1Tilde_apply, gevpXi2Tilde_apply, gevpXi0Tilde_apply,
      morseCoeffA_zero, Nat.succ_ne_zero, ↓reduceIte]
    push_cast; ring

private lemma gevpXiSum_top (g : ℂ) (n : ℕ) : gevpXiSum g n (n + 2) = 0 := by
  have h1 : morseCoeffA g (n + 1) (n + 2) = 0 := morseCoeffA_eq_zero_of_lt g (by omega)
  have h0 : morseCoeffA g n (n + 2) = 0 := morseCoeffA_eq_zero_of_lt g (by omega)
  have hm : (if n = 0 then 0 else morseCoeffA g (n - 1) (n + 2)) = 0 := by
    split_ifs with h
    · rfl
    · exact morseCoeffA_eq_zero_of_lt g (by omega)
  simp only [gevpXiSum, h1, h0, hm, mul_zero, add_zero]

private lemma gevpEtaSum_eq_shift_zero (g : ℂ) (k : ℕ) :
    gevpEtaSum g 0 k = gevpXiSum g 0 (k + 1) + (g - (k : ℂ) - 1 / 2) * gevpXiSum g 0 k := by
  match k with
  | 0 =>
    simp only [gevpEtaSum, gevpXiSum, gevpEta1Tilde_apply, gevpEta2Tilde_apply,
      gevpEta0Tilde_apply, gevpXi1Tilde_apply, gevpXi2Tilde_apply, gevpXi0Tilde_apply,
      morseCoeffA_zero, morseCoeffA_recurrence, ↓reduceIte]
    norm_num; ring
  | 1 =>
    have hA12 : morseCoeffA g 1 2 = 0 := morseCoeffA_eq_zero_of_lt g (by omega)
    have hA01 : morseCoeffA g 0 1 = 0 := morseCoeffA_eq_zero_of_lt g (by omega)
    have hA02 : morseCoeffA g 0 2 = 0 := morseCoeffA_eq_zero_of_lt g (by omega)
    simp only [gevpEtaSum, gevpXiSum, gevpEta1Tilde_apply, gevpEta2Tilde_apply,
      gevpEta0Tilde_apply, gevpXi1Tilde_apply, gevpXi2Tilde_apply, gevpXi0Tilde_apply,
      ↓reduceIte, hA12, hA01, hA02, mul_zero, add_zero, zero_add]
    rw [morseCoeffA_recurrence, morseCoeffA_zero]; norm_num; ring
  | r + 2 =>
    have h1a : morseCoeffA g 1 (r + 2) = 0 := morseCoeffA_eq_zero_of_lt g (by omega)
    have h1b : morseCoeffA g 1 (r + 3) = 0 := morseCoeffA_eq_zero_of_lt g (by omega)
    have h0a : morseCoeffA g 0 (r + 2) = 0 := morseCoeffA_eq_zero_of_lt g (by omega)
    have h0b : morseCoeffA g 0 (r + 3) = 0 := morseCoeffA_eq_zero_of_lt g (by omega)
    simp only [gevpEtaSum, gevpXiSum, ↓reduceIte, h1a, h1b, h0a, h0b, mul_zero, add_zero]

private lemma gevpEtaSum_eq_shift (g : ℂ) (n k : ℕ) :
    gevpEtaSum g n k = gevpXiSum g n (k + 1) + (g - (k : ℂ) - 1 / 2) * gevpXiSum g n k := by
  cases n with
  | zero => exact gevpEtaSum_eq_shift_zero g k
  | succ m =>
    have hk1 : 2 * ((k : ℂ) + 1) ≠ 0 :=
      mul_ne_zero two_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)
    cases k with
    | zero =>
      refine mul_left_cancel₀ two_ne_zero ?_
      simp only [gevpEtaSum, gevpXiSum, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one,
        morseCoeffA_zero, Nat.cast_zero, zero_add, sub_zero]
      have h2a := two_mul_morseCoeffA_one g (m + 2)
      have h2b := two_mul_morseCoeffA_one g m
      have h2c := two_mul_morseCoeffA_one g (m + 1)
      have hL :
          2 * (gevpEta1Tilde g (m + 1) * 1 + gevpEta2Tilde g (m + 1) * 1 +
              gevpEta0Tilde g (m + 1) * 1) =
            gevpXi1Tilde g (m + 1) * (2 * morseCoeffA g (m + 2) 1) +
              gevpXi2Tilde g (m + 1) * (2 * morseCoeffA g m 1) +
              gevpXi0Tilde g (m + 1) * (2 * morseCoeffA g (m + 1) 1) +
              2 * (g - 1 / 2) * (gevpXi1Tilde g (m + 1) * 1 + gevpXi2Tilde g (m + 1) * 1 +
                gevpXi0Tilde g (m + 1) * 1) := by
        rw [h2a, h2b, h2c]
        simp only [gevpEta1Tilde_apply, gevpEta2Tilde_apply, gevpEta0Tilde_apply,
          gevpXi1Tilde_apply, gevpXi2Tilde_apply, gevpXi0Tilde_apply]
        push_cast; ring
      linear_combination hL
    | succ k' =>
      cases k' with
      | zero =>
        refine mul_left_cancel₀ (by norm_num : (8 : ℂ) ≠ 0) ?_
        simp only [gevpEtaSum, gevpXiSum, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
        have h1a := two_mul_morseCoeffA_one g (m + 2)
        have h1b := two_mul_morseCoeffA_one g m
        have h1c := two_mul_morseCoeffA_one g (m + 1)
        have h2a := eight_mul_morseCoeffA_two g (m + 2)
        have h2b := eight_mul_morseCoeffA_two g m
        have h2c := eight_mul_morseCoeffA_two g (m + 1)
        have hsum :
            4 * (gevpEta1Tilde g (m + 1) * (2 * morseCoeffA g (m + 2) 1) +
                  gevpEta2Tilde g (m + 1) * (2 * morseCoeffA g m 1) +
                  gevpEta0Tilde g (m + 1) * (2 * morseCoeffA g (m + 1) 1)) -
                (gevpXi1Tilde g (m + 1) * (8 * morseCoeffA g (m + 2) 2) +
                  gevpXi2Tilde g (m + 1) * (8 * morseCoeffA g m 2) +
                  gevpXi0Tilde g (m + 1) * (8 * morseCoeffA g (m + 1) 2)) -
                4 * (g - ((1 : ℕ) : ℂ) - 1 / 2) *
                  (gevpXi1Tilde g (m + 1) * (2 * morseCoeffA g (m + 2) 1) +
                    gevpXi2Tilde g (m + 1) * (2 * morseCoeffA g m 1) +
                    gevpXi0Tilde g (m + 1) * (2 * morseCoeffA g (m + 1) 1)) = 0 := by
          rw [h1a, h1b, h1c, h2a, h2b, h2c]
          simp only [gevpEta1Tilde_apply, gevpEta2Tilde_apply, gevpEta0Tilde_apply,
            gevpXi1Tilde_apply, gevpXi2Tilde_apply, gevpXi0Tilde_apply]
          push_cast; ring
        linear_combination hsum
      | succ r =>
        refine mul_left_cancel₀ hk1 ?_
        simp only [gevpEtaSum, gevpXiSum, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
        have hm1 := morseCoeffA_recurrence_mul g (m + 2) (r + 2)
        have hm2 := morseCoeffA_recurrence_mul g m (r + 2)
        have hm0 := morseCoeffA_recurrence_mul g (m + 1) (r + 2)
        let x : ℂ := -((m : ℂ))
        let y : ℂ := (m : ℂ) + 3 - 2 * g
        let P : ℂ := (ascPochhammer ℂ r).eval x * (ascPochhammer ℂ r).eval y
        let F : ℂ := P / (((r + 2)! : ℕ) : ℂ) * (1 / 2 : ℂ) ^ (r + 2)
        have hA2 :
            morseCoeffA g (m + 2) (r + 2) =
              (x - 2) * (x - 1) * (y + (r : ℂ)) * (y + (r : ℂ) + 1) * F := by
          rw [morseCoeffA_apply, show -((m + 2 : ℕ) : ℂ) = x - 2 by dsimp [x]; push_cast; ring,
            show ((m + 2 : ℕ) : ℂ) + 1 - 2 * g = y by dsimp [y]; push_cast; ring,
            ascPochhammer_eval_shift_two_left, ascPochhammer_eval_shift_zero_right]
          dsimp [F, P]; ring
        have hA1 :
            morseCoeffA g (m + 1) (r + 2) =
              (x - 1) * (x + (r : ℂ)) * (y - 1) * (y + (r : ℂ)) * F := by
          rw [morseCoeffA_apply, show -((m + 1 : ℕ) : ℂ) = x - 1 by dsimp [x]; push_cast; ring,
            show ((m + 1 : ℕ) : ℂ) + 1 - 2 * g = y - 1 by dsimp [y]; push_cast; ring,
            ascPochhammer_eval_shift_one_mid, ascPochhammer_eval_shift_one_mid]
          dsimp [F, P]; ring
        have hA0 :
            morseCoeffA g m (r + 2) =
              (x + (r : ℂ)) * (x + (r : ℂ) + 1) * (y - 2) * (y - 1) * F := by
          rw [morseCoeffA_apply, show -((m : ℕ) : ℂ) = x by rfl,
            show ((m : ℕ) : ℂ) + 1 - 2 * g = y - 2 by dsimp [y]; ring,
            ascPochhammer_eval_shift_zero_right, ascPochhammer_eval_shift_two_left]
          dsimp [F, P]; ring
        have hRHS :
            2 * (((r + 2 : ℕ) : ℂ) + 1) *
                (gevpXi1Tilde g (m + 1) * morseCoeffA g (m + 2) (r + 3) +
                  gevpXi2Tilde g (m + 1) * morseCoeffA g m (r + 3) +
                  gevpXi0Tilde g (m + 1) * morseCoeffA g (m + 1) (r + 3) +
                  (g - ((r + 2 : ℕ) : ℂ) - 1 / 2) *
                    (gevpXi1Tilde g (m + 1) * morseCoeffA g (m + 2) (r + 2) +
                      gevpXi2Tilde g (m + 1) * morseCoeffA g m (r + 2) +
                      gevpXi0Tilde g (m + 1) * morseCoeffA g (m + 1) (r + 2))) =
              gevpXi1Tilde g (m + 1) *
                  ((((r + 2 : ℕ) : ℂ) - ((m + 2 : ℕ) : ℂ)) *
                    (((r + 2 : ℕ) : ℂ) + ((m + 2 : ℕ) : ℂ) + 1 - 2 * g) *
                    morseCoeffA g (m + 2) (r + 2)) +
                gevpXi2Tilde g (m + 1) *
                  ((((r + 2 : ℕ) : ℂ) - (m : ℂ)) *
                    (((r + 2 : ℕ) : ℂ) + (m : ℂ) + 1 - 2 * g) *
                    morseCoeffA g m (r + 2)) +
                gevpXi0Tilde g (m + 1) *
                  ((((r + 2 : ℕ) : ℂ) - ((m + 1 : ℕ) : ℂ)) *
                    (((r + 2 : ℕ) : ℂ) + ((m + 1 : ℕ) : ℂ) + 1 - 2 * g) *
                    morseCoeffA g (m + 1) (r + 2)) +
                2 * (((r + 2 : ℕ) : ℂ) + 1) * (g - ((r + 2 : ℕ) : ℂ) - 1 / 2) *
                  (gevpXi1Tilde g (m + 1) * morseCoeffA g (m + 2) (r + 2) +
                    gevpXi2Tilde g (m + 1) * morseCoeffA g m (r + 2) +
                    gevpXi0Tilde g (m + 1) * morseCoeffA g (m + 1) (r + 2)) := by
          linear_combination gevpXi1Tilde g (m + 1) * hm1 + gevpXi2Tilde g (m + 1) * hm2 +
            gevpXi0Tilde g (m + 1) * hm0
        rw [hRHS, hA2, hA1, hA0]
        simp only [gevpEta1Tilde_apply, gevpEta2Tilde_apply, gevpEta0Tilde_apply,
          gevpXi1Tilde_apply, gevpXi2Tilde_apply, gevpXi0Tilde_apply]
        clear_value F; dsimp [x, y]; push_cast; ring

/-- Cleared-denominator component generalized eigenvalue relation for all $n \in \mathbb{N}$
and $g, p \in \mathbb{C}$ away from the Pochhammer poles of $R_{n+1}(p)$. -/
theorem gevpTilde_component (n : ℕ) (g p : ℂ)
    (hp : ∀ j < n + 1, -Complex.I * p - g + 3 / 2 + (j : ℂ) ≠ 0) :
    gevpEta1Tilde g n * morseRationalR g (n + 1) p +
        gevpEta2Tilde g n * (if n = 0 then 0 else morseRationalR g (n - 1) p) +
        gevpEta0Tilde g n * morseRationalR g n p =
      -Complex.I * p *
        (gevpXi1Tilde g n * morseRationalR g (n + 1) p +
          gevpXi2Tilde g n * (if n = 0 then 0 else morseRationalR g (n - 1) p) +
          gevpXi0Tilde g n * morseRationalR g n p) := by
  have hR1 := morseRationalR_eq_sum_chiBasis_of_le g (le_refl (n + 1)) p
  have hR0 := morseRationalR_eq_sum_chiBasis_of_le g (Nat.le_succ n) p
  have hRm :
      (if n = 0 then 0 else morseRationalR g (n - 1) p) =
        ∑ k ∈ Finset.range (n + 2),
          (if n = 0 then 0 else morseCoeffA g (n - 1) k) * chiBasis g k p := by
    split_ifs with hn
    · simp
    · exact morseRationalR_eq_sum_chiBasis_of_le g (by omega) p
  rw [hR1, hR0, hRm]
  have hLHS :
      gevpEta1Tilde g n * ∑ k ∈ Finset.range (n + 2), morseCoeffA g (n + 1) k * chiBasis g k p +
          gevpEta2Tilde g n *
            ∑ k ∈ Finset.range (n + 2),
              (if n = 0 then 0 else morseCoeffA g (n - 1) k) * chiBasis g k p +
          gevpEta0Tilde g n * ∑ k ∈ Finset.range (n + 2), morseCoeffA g n k * chiBasis g k p =
        ∑ k ∈ Finset.range (n + 2), gevpEtaSum g n k * chiBasis g k p := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by dsimp [gevpEtaSum]; ring
  have hRHS_in :
      gevpXi1Tilde g n * ∑ k ∈ Finset.range (n + 2), morseCoeffA g (n + 1) k * chiBasis g k p +
          gevpXi2Tilde g n *
            ∑ k ∈ Finset.range (n + 2),
              (if n = 0 then 0 else morseCoeffA g (n - 1) k) * chiBasis g k p +
          gevpXi0Tilde g n * ∑ k ∈ Finset.range (n + 2), morseCoeffA g n k * chiBasis g k p =
        ∑ k ∈ Finset.range (n + 2), gevpXiSum g n k * chiBasis g k p := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by dsimp [gevpXiSum]; ring
  rw [hLHS, hRHS_in,
    neg_I_mul_sum_chiBasis g p n (gevpXiSum g n) (gevpXiSum_zero g n) (gevpXiSum_top g n) hp]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [gevpEtaSum_eq_shift]

/-- Interior component generalized eigenvalue relation in original quotient form for $n \ge 1$
and $g - n - 1 \ne 0$ away from the Pochhammer poles of $R_{n+1}(p)$. -/
theorem gevp_component (g : ℂ) (n : ℕ) (p : ℂ) (hn : 1 ≤ n)
    (hg : g - (n : ℂ) - 1 ≠ 0)
    (hp : ∀ j < n + 1, -Complex.I * p - g + 3 / 2 + (j : ℂ) ≠ 0) :
    gevpEta1 g n * morseRationalR g (n + 1) p +
        gevpEta2 g n * morseRationalR g (n - 1) p +
        gevpEta0 g n * morseRationalR g n p =
      -Complex.I * p *
        (gevpXi1 g n * morseRationalR g (n + 1) p +
          gevpXi2 * morseRationalR g (n - 1) p +
          gevpXi0 g n * morseRationalR g n p) := by
  let den : ℂ := (n : ℂ) * (g - (n : ℂ) - 1)
  have hden : den ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hg
  refine mul_left_cancel₀ hden ?_
  have hmulL :
      den * (gevpEta1 g n * morseRationalR g (n + 1) p +
            gevpEta2 g n * morseRationalR g (n - 1) p + gevpEta0 g n * morseRationalR g n p) =
        gevpEta1Tilde g n * morseRationalR g (n + 1) p +
          gevpEta2Tilde g n * morseRationalR g (n - 1) p +
          gevpEta0Tilde g n * morseRationalR g n p := by
    calc den * (gevpEta1 g n * morseRationalR g (n + 1) p +
            gevpEta2 g n * morseRationalR g (n - 1) p + gevpEta0 g n * morseRationalR g n p)
        = (den * gevpEta1 g n) * morseRationalR g (n + 1) p +
            (den * gevpEta2 g n) * morseRationalR g (n - 1) p +
            (den * gevpEta0 g n) * morseRationalR g n p := by ring
      _ = _ := by
          rw [mul_gevpEta1_eq_tilde hden, mul_gevpEta2_eq_tilde, mul_gevpEta0_eq_tilde hden]
  have hmulR :
      den * (-Complex.I * p * (gevpXi1 g n * morseRationalR g (n + 1) p +
            gevpXi2 * morseRationalR g (n - 1) p + gevpXi0 g n * morseRationalR g n p)) =
        -Complex.I * p * (gevpXi1Tilde g n * morseRationalR g (n + 1) p +
            gevpXi2Tilde g n * morseRationalR g (n - 1) p +
            gevpXi0Tilde g n * morseRationalR g n p) := by
    calc den * (-Complex.I * p * (gevpXi1 g n * morseRationalR g (n + 1) p +
            gevpXi2 * morseRationalR g (n - 1) p + gevpXi0 g n * morseRationalR g n p))
        = -Complex.I * p * ((den * gevpXi1 g n) * morseRationalR g (n + 1) p +
            (den * gevpXi2) * morseRationalR g (n - 1) p +
            (den * gevpXi0 g n) * morseRationalR g n p) := by ring
      _ = _ := by
          rw [mul_gevpXi1_eq_tilde hden, mul_gevpXi2_eq_tilde, mul_gevpXi0_eq_tilde hden]
  rw [hmulL, hmulR]
  have htilde := gevpTilde_component n g p hp
  have hne : n ≠ 0 := by omega
  simpa only [hne, ↓reduceIte] using htilde

private lemma eval_morseRationalR_one (g p : ℂ) :
    morseRationalR g 1 p = 1 + (g - 1) * (-Complex.I * p - g + 3 / 2)⁻¹ := by
  rw [morseRationalR_eq_sum_chiBasis, Finset.sum_range_succ, Finset.sum_range_one,
    morseCoeffA_zero, chiBasis_zero, mul_one, morseCoeffA_apply, chiBasis_apply,
    ascPochhammer_one]
  simp only [Polynomial.eval_X, Nat.cast_one, Nat.factorial_one, div_one, pow_one]
  ring

/-- Sharp $n = 0$ boundary equation obtained by canceling $n(g - n - 1)$ and $g(2g - 1)$:
$(g - 3/2) R_1(p) + (1/2) R_0(p) = -\mathrm{i}p(R_1(p) - R_0(p))$ for all $g, p \in \mathbb{C}$
with $-\mathrm{i}p - g + 3/2 \ne 0$. -/
theorem gevp_boundary_zero (g p : ℂ) (hp : -Complex.I * p - g + 3 / 2 ≠ 0) :
    (g - 3 / 2) * morseRationalR g 1 p + (1 / 2) * morseRationalR g 0 p =
      -Complex.I * p * (morseRationalR g 1 p - morseRationalR g 0 p) := by
  rw [eval_morseRationalR_one, morseRationalR_zero]
  refine mul_left_cancel₀ hp ?_
  have hinv : (-Complex.I * p - g + 3 / 2) * (-Complex.I * p - g + 3 / 2)⁻¹ = 1 :=
    mul_inv_cancel₀ hp
  calc (-Complex.I * p - g + 3 / 2) *
        ((g - 3 / 2) * (1 + (g - 1) * (-Complex.I * p - g + 3 / 2)⁻¹) + 1 / 2 * 1)
      = (-Complex.I * p - g + 3 / 2) * (g - 1) + (g - 3 / 2) * (g - 1) *
          ((-Complex.I * p - g + 3 / 2) * (-Complex.I * p - g + 3 / 2)⁻¹) := by ring
    _ = -Complex.I * p * (g - 1) *
          ((-Complex.I * p - g + 3 / 2) * (-Complex.I * p - g + 3 / 2)⁻¹) := by rw [hinv]; ring
    _ = (-Complex.I * p - g + 3 / 2) *
          (-Complex.I * p * (1 + (g - 1) * (-Complex.I * p - g + 3 / 2)⁻¹ - 1)) := by ring

/-! ### 2. Rectangular and Boundary-Augmented Tridiagonal Matrix Pencils -/

/-- Rectangular $N \times (N + 1)$ left pencil matrix $J_1^{\mathrm{rect}}$ for the Morse
rational GEVP, with the sharp $n = 0$ boundary row and cleared-denominator interior rows. -/
@[nolint defsWithUnderscore]
def gevpJ1Rect (g : ℂ) (N : ℕ) : Matrix (Fin N) (Fin (N + 1)) ℂ :=
  fun i j ↦
    if i.val = 0 then
      if j.val = 0 then 1 / 2 else if j.val = 1 then g - 3 / 2 else 0
    else
      if j.val + 1 = i.val then gevpEta2Tilde g i.val
      else if j.val = i.val then gevpEta0Tilde g i.val
      else if j.val = i.val + 1 then gevpEta1Tilde g i.val
      else 0

/-- Function-level unfolding of `gevpJ1Rect`. -/
theorem gevpJ1Rect_def :
    gevpJ1Rect = fun (g : ℂ) (N : ℕ) (i : Fin N) (j : Fin (N + 1)) ↦
      if i.val = 0 then
        if j.val = 0 then 1 / 2 else if j.val = 1 then g - 3 / 2 else 0
      else
        if j.val + 1 = i.val then gevpEta2Tilde g i.val
        else if j.val = i.val then gevpEta0Tilde g i.val
        else if j.val = i.val + 1 then gevpEta1Tilde g i.val
        else 0 := by rfl

/-- Entry evaluation formula for `gevpJ1Rect`. -/
@[simp]
theorem gevpJ1Rect_apply (g : ℂ) (N : ℕ) (i : Fin N) (j : Fin (N + 1)) :
    gevpJ1Rect g N i j =
      if i.val = 0 then
        if j.val = 0 then 1 / 2 else if j.val = 1 then g - 3 / 2 else 0
      else
        if j.val + 1 = i.val then gevpEta2Tilde g i.val
        else if j.val = i.val then gevpEta0Tilde g i.val
        else if j.val = i.val + 1 then gevpEta1Tilde g i.val
        else 0 := by rfl

/-- Tridiagonality of `gevpJ1Rect`: entries vanish outside $|i - j| \le 1$. -/
theorem gevpJ1Rect_eq_zero_of_tridiag (g : ℂ) {N : ℕ} {i : Fin N} {j : Fin (N + 1)}
    (hij : i.val + 1 < j.val ∨ j.val + 1 < i.val) : gevpJ1Rect g N i j = 0 := by
  rw [gevpJ1Rect_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Rectangular $N \times (N + 1)$ right pencil matrix $J_2^{\mathrm{rect}}$ for the Morse
rational GEVP, with the sharp $n = 0$ boundary row and cleared-denominator interior rows. -/
@[nolint defsWithUnderscore]
def gevpJ2Rect (g : ℂ) (N : ℕ) : Matrix (Fin N) (Fin (N + 1)) ℂ :=
  fun i j ↦
    if i.val = 0 then
      if j.val = 0 then -1 else if j.val = 1 then 1 else 0
    else
      if j.val + 1 = i.val then gevpXi2Tilde g i.val
      else if j.val = i.val then gevpXi0Tilde g i.val
      else if j.val = i.val + 1 then gevpXi1Tilde g i.val
      else 0

/-- Function-level unfolding of `gevpJ2Rect`. -/
theorem gevpJ2Rect_def :
    gevpJ2Rect = fun (g : ℂ) (N : ℕ) (i : Fin N) (j : Fin (N + 1)) ↦
      if i.val = 0 then
        if j.val = 0 then -1 else if j.val = 1 then 1 else 0
      else
        if j.val + 1 = i.val then gevpXi2Tilde g i.val
        else if j.val = i.val then gevpXi0Tilde g i.val
        else if j.val = i.val + 1 then gevpXi1Tilde g i.val
        else 0 := by rfl

/-- Entry evaluation formula for `gevpJ2Rect`. -/
@[simp]
theorem gevpJ2Rect_apply (g : ℂ) (N : ℕ) (i : Fin N) (j : Fin (N + 1)) :
    gevpJ2Rect g N i j =
      if i.val = 0 then
        if j.val = 0 then -1 else if j.val = 1 then 1 else 0
      else
        if j.val + 1 = i.val then gevpXi2Tilde g i.val
        else if j.val = i.val then gevpXi0Tilde g i.val
        else if j.val = i.val + 1 then gevpXi1Tilde g i.val
        else 0 := by rfl

/-- Tridiagonality of `gevpJ2Rect`: entries vanish outside $|i - j| \le 1$. -/
theorem gevpJ2Rect_eq_zero_of_tridiag (g : ℂ) {N : ℕ} {i : Fin N} {j : Fin (N + 1)}
    (hij : i.val + 1 < j.val ∨ j.val + 1 < i.val) : gevpJ2Rect g N i j = 0 := by
  rw [gevpJ2Rect_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

private lemma sum_fin_row_zero {N : ℕ} (hN : 0 < N) (f : Fin (N + 1) → ℂ)
    (hf : ∀ j : Fin (N + 1), 1 < j.val → f j = 0) :
    ∑ j : Fin (N + 1), f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let j0 : Fin (N + 1) := ⟨0, by omega⟩
  let j1 : Fin (N + 1) := ⟨1, by omega⟩
  have hsub : ∑ j ∈ ({j0, j1} : Finset (Fin (N + 1))), f j = ∑ j : Fin (N + 1), f j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have h0 : j.val ≠ 0 := fun h ↦ hj (by simp [j0, Fin.ext_iff, h])
    have h1 : j.val ≠ 1 := fun h ↦ hj (by simp [j1, Fin.ext_iff, h])
    exact hf j (by omega)
  rw [← hsub, Finset.sum_pair (by simp [j0, j1, Fin.ext_iff])]

private lemma sum_fin_row_interior {N m : ℕ} (hm : m + 2 < N + 1) (f : Fin (N + 1) → ℂ)
    (hf : ∀ j : Fin (N + 1), m + 2 < j.val ∨ j.val < m → f j = 0) :
    ∑ j : Fin (N + 1), f j = f ⟨m, by omega⟩ + f ⟨m + 1, by omega⟩ + f ⟨m + 2, hm⟩ := by
  let j0 : Fin (N + 1) := ⟨m, by omega⟩
  let j1 : Fin (N + 1) := ⟨m + 1, by omega⟩
  let j2 : Fin (N + 1) := ⟨m + 2, hm⟩
  have hsub : ∑ j ∈ ({j0, j1, j2} : Finset (Fin (N + 1))), f j = ∑ j : Fin (N + 1), f j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have h0 : j.val ≠ m := fun h ↦ hj (by simp [j0, Fin.ext_iff, h])
    have h1 : j.val ≠ m + 1 := fun h ↦ hj (by simp [j1, Fin.ext_iff, h])
    have h2 : j.val ≠ m + 2 := fun h ↦ hj (by simp [j2, Fin.ext_iff, h])
    exact hf j (by omega)
  rw [← hsub, Finset.sum_insert (by simp [j0, j1, j2, Fin.ext_iff]),
    Finset.sum_pair (by simp [j1, j2, Fin.ext_iff])]
  ring

private lemma sum_fin_row_last {N M : ℕ} (hN : N = M + 1) (f : Fin (N + 1) → ℂ)
    (hf : ∀ j : Fin (N + 1), j.val < M → f j = 0) :
    ∑ j : Fin (N + 1), f j = f ⟨M, by omega⟩ + f ⟨M + 1, by omega⟩ := by
  let j0 : Fin (N + 1) := ⟨M, by omega⟩
  let j1 : Fin (N + 1) := ⟨M + 1, by omega⟩
  have hsub : ∑ j ∈ ({j0, j1} : Finset (Fin (N + 1))), f j = ∑ j : Fin (N + 1), f j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have h0 : j.val ≠ M := fun h ↦ hj (by simp [j0, Fin.ext_iff, h])
    have h1 : j.val ≠ M + 1 := fun h ↦ hj (by simp [j1, Fin.ext_iff, h])
    have hlt : j.val < N + 1 := j.isLt
    exact hf j (by omega)
  rw [← hsub, Finset.sum_pair (by simp [j0, j1, Fin.ext_iff])]

/-- Rectangular $N \times (N + 1)$ tridiagonal generalized eigenvalue equation
$J_1^{\mathrm{rect}} R(p) = -\mathrm{i} p\, J_2^{\mathrm{rect}} R(p)$ away from the
Pochhammer poles of $R_N(p)$. -/
theorem gevp_rect_pencil (g : ℂ) (N : ℕ) (p : ℂ)
    (hp : ∀ j < N, -Complex.I * p - g + 3 / 2 + (j : ℂ) ≠ 0) :
    gevpJ1Rect g N *ᵥ (fun k : Fin (N + 1) ↦ morseRationalR g k p) =
      (-Complex.I * p) •
        (gevpJ2Rect g N *ᵥ (fun k : Fin (N + 1) ↦ morseRationalR g k p)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hi_lt : i.val < N := i.isLt
  by_cases hi0 : i.val = 0
  · have hN : 0 < N := by omega
    have hL :
        ∑ j : Fin (N + 1), gevpJ1Rect g N i j * morseRationalR g j.val p =
          (1 / 2) * morseRationalR g 0 p + (g - 3 / 2) * morseRationalR g 1 p := by
      rw [sum_fin_row_zero hN _ fun j hj ↦ by
        rw [gevpJ1Rect_eq_zero_of_tridiag g (Or.inl (by omega)), zero_mul]]
      simp [gevpJ1Rect_apply, hi0]
    have hR :
        ∑ j : Fin (N + 1), gevpJ2Rect g N i j * morseRationalR g j.val p =
          (-1) * morseRationalR g 0 p + 1 * morseRationalR g 1 p := by
      rw [sum_fin_row_zero hN _ fun j hj ↦ by
        rw [gevpJ2Rect_eq_zero_of_tridiag g (Or.inl (by omega)), zero_mul]]
      simp [gevpJ2Rect_apply, hi0]
    rw [hL, hR]
    linear_combination gevp_boundary_zero g p (by simpa using hp 0 hN)
  · obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by omega⟩
    have hm_lt : m + 2 < N + 1 := by omega
    have hL :
        ∑ j : Fin (N + 1), gevpJ1Rect g N i j * morseRationalR g j.val p =
          gevpEta2Tilde g (m + 1) * morseRationalR g m p +
            gevpEta0Tilde g (m + 1) * morseRationalR g (m + 1) p +
            gevpEta1Tilde g (m + 1) * morseRationalR g (m + 2) p := by
      rw [sum_fin_row_interior hm_lt _ fun j hj ↦ by
        rw [gevpJ1Rect_eq_zero_of_tridiag g (by omega), zero_mul]]
      simp [gevpJ1Rect_apply, hm]
    have hR :
        ∑ j : Fin (N + 1), gevpJ2Rect g N i j * morseRationalR g j.val p =
          gevpXi2Tilde g (m + 1) * morseRationalR g m p +
            gevpXi0Tilde g (m + 1) * morseRationalR g (m + 1) p +
            gevpXi1Tilde g (m + 1) * morseRationalR g (m + 2) p := by
      rw [sum_fin_row_interior hm_lt _ fun j hj ↦ by
        rw [gevpJ2Rect_eq_zero_of_tridiag g (by omega), zero_mul]]
      simp [gevpJ2Rect_apply, hm]
    rw [hL, hR]
    have hcomp := gevpTilde_component (m + 1) g p fun j hj ↦ hp j (by omega)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_one_sub_one] at hcomp
    linear_combination hcomp

private lemma poles_ne_zero_of_lt_sub_half {g : ℝ} {K : ℕ} (hK : (K : ℝ) < g - 1 / 2)
    (p : ℝ) : ∀ j < K, -Complex.I * (p : ℂ) - (g : ℂ) + 3 / 2 + (j : ℂ) ≠ 0 := by
  intro j hj h0
  have hre := congrArg Complex.re h0
  have hjle : (j : ℝ) + 1 ≤ K := by exact_mod_cast hj
  have h32 : Complex.re (3 / 2 : ℂ) = 3 / 2 := by norm_num
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, neg_zero, h32,
    Complex.natCast_re, zero_sub, Complex.zero_re] at hre
  linarith

private lemma poles_ne_zero_of_real_ne_zero (g : ℝ) {p : ℝ} (hp : p ≠ 0) (K : ℕ) :
    ∀ j < K, -Complex.I * (p : ℂ) - (g : ℂ) + 3 / 2 + (j : ℂ) ≠ 0 := by
  intro j _ h0
  have him := congrArg Complex.im h0
  have h32 : Complex.im (3 / 2 : ℂ) = 0 := by norm_num
  simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, sub_zero, h32,
    Complex.natCast_im, Complex.zero_im] at him
  apply hp
  linarith

/-- Bound-state rectangular matrix pencil: for $N < g - 1/2$ and every real momentum
$p \in \mathbb{R}$ (including $p = 0$), all denominator poles are avoided automatically. -/
theorem gevp_rect_pencil_boundState {g : ℝ} {N : ℕ} (p : ℝ)
    (hN : (N : ℝ) < g - 1 / 2) :
    gevpJ1Rect (g : ℂ) N *ᵥ (fun k : Fin (N + 1) ↦ morseRationalR (g : ℂ) k (p : ℂ)) =
      (-Complex.I * (p : ℂ)) •
        (gevpJ2Rect (g : ℂ) N *ᵥ
          (fun k : Fin (N + 1) ↦ morseRationalR (g : ℂ) k (p : ℂ))) :=
  gevp_rect_pencil (g : ℂ) N (p : ℂ) (poles_ne_zero_of_lt_sub_half hN p)

/-- Real-momentum rectangular matrix pencil away from $p = 0$: holds unconditionally for every
$g \in \mathbb{R}$, $N \in \mathbb{N}$, and $p \ne 0$. -/
theorem gevp_rect_pencil_of_ne_zero (g : ℝ) (N : ℕ) {p : ℝ} (hp : p ≠ 0) :
    gevpJ1Rect (g : ℂ) N *ᵥ (fun k : Fin (N + 1) ↦ morseRationalR (g : ℂ) k (p : ℂ)) =
      (-Complex.I * (p : ℂ)) •
        (gevpJ2Rect (g : ℂ) N *ᵥ
          (fun k : Fin (N + 1) ↦ morseRationalR (g : ℂ) k (p : ℂ))) :=
  gevp_rect_pencil (g : ℂ) N (p : ℂ) (poles_ne_zero_of_real_ne_zero g hp N)

/-- Square $(N + 1) \times (N + 1)$ boundary-augmented left pencil matrix
$J_1^{\mathrm{sq}}$ for the Morse rational GEVP. -/
@[nolint defsWithUnderscore]
def gevpJ1Square (g : ℂ) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  fun i j ↦
    if i.val = 0 ∧ 0 < N then
      if j.val = 0 then 1 / 2 else if j.val = 1 then g - 3 / 2 else 0
    else
      if j.val + 1 = i.val then gevpEta2Tilde g i.val
      else if j.val = i.val then gevpEta0Tilde g i.val
      else if j.val = i.val + 1 then gevpEta1Tilde g i.val
      else 0

/-- Function-level unfolding of `gevpJ1Square`. -/
theorem gevpJ1Square_def :
    gevpJ1Square = fun (g : ℂ) (N : ℕ) (i j : Fin (N + 1)) ↦
      if i.val = 0 ∧ 0 < N then
        if j.val = 0 then 1 / 2 else if j.val = 1 then g - 3 / 2 else 0
      else
        if j.val + 1 = i.val then gevpEta2Tilde g i.val
        else if j.val = i.val then gevpEta0Tilde g i.val
        else if j.val = i.val + 1 then gevpEta1Tilde g i.val
        else 0 := by rfl

/-- Entry evaluation formula for `gevpJ1Square`. -/
@[simp]
theorem gevpJ1Square_apply (g : ℂ) (N : ℕ) (i j : Fin (N + 1)) :
    gevpJ1Square g N i j =
      if i.val = 0 ∧ 0 < N then
        if j.val = 0 then 1 / 2 else if j.val = 1 then g - 3 / 2 else 0
      else
        if j.val + 1 = i.val then gevpEta2Tilde g i.val
        else if j.val = i.val then gevpEta0Tilde g i.val
        else if j.val = i.val + 1 then gevpEta1Tilde g i.val
        else 0 := by rfl

/-- Tridiagonality of `gevpJ1Square`: entries vanish outside $|i - j| \le 1$. -/
theorem gevpJ1Square_eq_zero_of_tridiag (g : ℂ) {N : ℕ} {i j : Fin (N + 1)}
    (hij : i.val + 1 < j.val ∨ j.val + 1 < i.val) : gevpJ1Square g N i j = 0 := by
  rw [gevpJ1Square_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Square $(N + 1) \times (N + 1)$ boundary-augmented right pencil matrix
$J_2^{\mathrm{sq}}$ for the Morse rational GEVP. -/
@[nolint defsWithUnderscore]
def gevpJ2Square (g : ℂ) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  fun i j ↦
    if i.val = 0 ∧ 0 < N then
      if j.val = 0 then -1 else if j.val = 1 then 1 else 0
    else
      if j.val + 1 = i.val then gevpXi2Tilde g i.val
      else if j.val = i.val then gevpXi0Tilde g i.val
      else if j.val = i.val + 1 then gevpXi1Tilde g i.val
      else 0

/-- Function-level unfolding of `gevpJ2Square`. -/
theorem gevpJ2Square_def :
    gevpJ2Square = fun (g : ℂ) (N : ℕ) (i j : Fin (N + 1)) ↦
      if i.val = 0 ∧ 0 < N then
        if j.val = 0 then -1 else if j.val = 1 then 1 else 0
      else
        if j.val + 1 = i.val then gevpXi2Tilde g i.val
        else if j.val = i.val then gevpXi0Tilde g i.val
        else if j.val = i.val + 1 then gevpXi1Tilde g i.val
        else 0 := by rfl

/-- Entry evaluation formula for `gevpJ2Square`. -/
@[simp]
theorem gevpJ2Square_apply (g : ℂ) (N : ℕ) (i j : Fin (N + 1)) :
    gevpJ2Square g N i j =
      if i.val = 0 ∧ 0 < N then
        if j.val = 0 then -1 else if j.val = 1 then 1 else 0
      else
        if j.val + 1 = i.val then gevpXi2Tilde g i.val
        else if j.val = i.val then gevpXi0Tilde g i.val
        else if j.val = i.val + 1 then gevpXi1Tilde g i.val
        else 0 := by rfl

/-- Tridiagonality of `gevpJ2Square`: entries vanish outside $|i - j| \le 1$. -/
theorem gevpJ2Square_eq_zero_of_tridiag (g : ℂ) {N : ℕ} {i j : Fin (N + 1)}
    (hij : i.val + 1 < j.val ∨ j.val + 1 < i.val) : gevpJ2Square g N i j = 0 := by
  rw [gevpJ2Square_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

private lemma gevpJ1Square_castSucc (g : ℂ) (N : ℕ) (i : Fin N) (j : Fin (N + 1)) :
    gevpJ1Square g N i.castSucc j = gevpJ1Rect g N i j := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  simp [gevpJ1Square_apply, gevpJ1Rect_apply, hN]

private lemma gevpJ2Square_castSucc (g : ℂ) (N : ℕ) (i : Fin N) (j : Fin (N + 1)) :
    gevpJ2Square g N i.castSucc j = gevpJ2Rect g N i j := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  simp [gevpJ2Square_apply, gevpJ2Rect_apply, hN]

/-- Boundary-augmented square $(N + 1) \times (N + 1)$ generalized eigenvalue identity:
$(J_1^{\mathrm{sq}} + \mathrm{i}p\, J_2^{\mathrm{sq}}) R(p)$ vanishes on rows $0,\dots,N-1$
and equals $-(\tilde{\eta}_{1,N} + \mathrm{i}p\,\tilde{\xi}_{1,N}) R_{N+1}(p)$ at row $N$. -/
theorem gevp_boundary_augmented_square_pencil (g : ℂ) (N : ℕ) (p : ℂ)
    (hp : ∀ j < N + 1, -Complex.I * p - g + 3 / 2 + (j : ℂ) ≠ 0) :
    (gevpJ1Square g N + (Complex.I * p) • gevpJ2Square g N) *ᵥ
        (fun k : Fin (N + 1) ↦ morseRationalR g k p) =
      fun i : Fin (N + 1) ↦
        if i = Fin.last N then
          -(gevpEta1Tilde g N + Complex.I * p * gevpXi1Tilde g N) *
            morseRationalR g (N + 1) p
        else 0 := by
  let R : Fin (N + 1) → ℂ := fun k ↦ morseRationalR g k.val p
  rw [Matrix.add_mulVec, Matrix.smul_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_ne_last k)]
    have hL : (gevpJ1Square g N *ᵥ R) k.castSucc = (gevpJ1Rect g N *ᵥ R) k := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [gevpJ1Square_castSucc]
    have hR : (gevpJ2Square g N *ᵥ R) k.castSucc = (gevpJ2Rect g N *ᵥ R) k := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [gevpJ2Square_castSucc]
    rw [hL, hR]
    have hrect := congrFun (gevp_rect_pencil g N p fun j hj ↦ hp j (Nat.lt_succ_of_lt hj)) k
    simp only [Pi.smul_apply, smul_eq_mul] at hrect
    change (gevpJ1Rect g N *ᵥ R) k = (-Complex.I * p) * (gevpJ2Rect g N *ᵥ R) k at hrect
    linear_combination hrect
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    cases N with
    | zero =>
      have hL :
          (gevpJ1Square g 0 *ᵥ R) (Fin.last 0) = gevpEta0Tilde g 0 * morseRationalR g 0 p := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
        simp [R, gevpJ1Square_apply]
      have hR :
          (gevpJ2Square g 0 *ᵥ R) (Fin.last 0) = gevpXi0Tilde g 0 * morseRationalR g 0 p := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
        simp [R, gevpJ2Square_apply]
      rw [hL, hR]
      have hcomp := gevpTilde_component 0 g p hp
      simp only [↓reduceIte, mul_zero, add_zero, zero_add] at hcomp
      linear_combination hcomp
    | succ M =>
      have hL :
          (gevpJ1Square g (M + 1) *ᵥ R) (Fin.last (M + 1)) =
            gevpEta2Tilde g (M + 1) * morseRationalR g M p +
              gevpEta0Tilde g (M + 1) * morseRationalR g (M + 1) p := by
        simp only [Matrix.mulVec, dotProduct]
        rw [sum_fin_row_last rfl _ fun j hj ↦ by
          rw [gevpJ1Square_eq_zero_of_tridiag g (Or.inr (by simp [Fin.val_last]; omega)),
            zero_mul]]
        simp [R, gevpJ1Square_apply]
      have hR :
          (gevpJ2Square g (M + 1) *ᵥ R) (Fin.last (M + 1)) =
            gevpXi2Tilde g (M + 1) * morseRationalR g M p +
              gevpXi0Tilde g (M + 1) * morseRationalR g (M + 1) p := by
        simp only [Matrix.mulVec, dotProduct]
        rw [sum_fin_row_last rfl _ fun j hj ↦ by
          rw [gevpJ2Square_eq_zero_of_tridiag g (Or.inr (by simp [Fin.val_last]; omega)),
            zero_mul]]
        simp [R, gevpJ2Square_apply]
      rw [hL, hR]
      have hcomp := gevpTilde_component (M + 1) g p hp
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_one_sub_one] at hcomp
      linear_combination hcomp

/-- Bound-state specialization of the boundary-augmented square pencil: for $N + 1 < g - 1/2$
and every $p \in \mathbb{R}$ (including $p = 0$), all denominator poles are avoided
automatically. -/
theorem gevp_boundary_augmented_square_pencil_boundState {g : ℝ} {N : ℕ} (p : ℝ)
    (hN : (N : ℝ) + 1 < g - 1 / 2) :
    (gevpJ1Square (g : ℂ) N + (Complex.I * (p : ℂ)) • gevpJ2Square (g : ℂ) N) *ᵥ
        (fun k : Fin (N + 1) ↦ morseRationalR (g : ℂ) k (p : ℂ)) =
      fun i : Fin (N + 1) ↦
        if i = Fin.last N then
          -(gevpEta1Tilde (g : ℂ) N + Complex.I * (p : ℂ) * gevpXi1Tilde (g : ℂ) N) *
            morseRationalR (g : ℂ) (N + 1) (p : ℂ)
        else 0 :=
  gevp_boundary_augmented_square_pencil (g : ℂ) N (p : ℂ)
    (poles_ne_zero_of_lt_sub_half (by push_cast; exact hN) p)

private lemma poles_ne_zero_of_lt_sub_half_of_ne {g : ℝ} {N : ℕ}
    (hN : (N : ℝ) < g - 1 / 2) (hN1 : g - 1 / 2 ≠ (N : ℝ) + 1) (p : ℝ) :
    ∀ j < N + 1, -Complex.I * (p : ℂ) - (g : ℂ) + 3 / 2 + (j : ℂ) ≠ 0 := by
  intro j hj h0
  have hre := congrArg Complex.re h0
  have h32 : Complex.re (3 / 2 : ℂ) = 3 / 2 := by norm_num
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, neg_zero, h32,
    Complex.natCast_re, zero_sub, Complex.zero_re] at hre
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjN | rfl
  · have hj1 : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
    linarith
  · exact hN1 (by linarith)

/-- Sharp bound-state specialization of the boundary-augmented square pencil: whenever
$N < g - 1/2$ and $g - 1/2 \ne N + 1$ (in particular at the bound-state cutoff
$N = \lfloor g - 1/2 \rfloor$ when $g - 1/2 \notin \mathbb{N}$), all poles of $R_0,\dots,R_{N+1}$
on $\mathbb{R}$ are avoided automatically. -/
theorem gevp_boundary_augmented_square_pencil_of_lt_sub_half_ne {g : ℝ} {N : ℕ} (p : ℝ)
    (hN : (N : ℝ) < g - 1 / 2) (hN1 : g - 1 / 2 ≠ (N : ℝ) + 1) :
    (gevpJ1Square (g : ℂ) N + (Complex.I * (p : ℂ)) • gevpJ2Square (g : ℂ) N) *ᵥ
        (fun k : Fin (N + 1) ↦ morseRationalR (g : ℂ) k (p : ℂ)) =
      fun i : Fin (N + 1) ↦
        if i = Fin.last N then
          -(gevpEta1Tilde (g : ℂ) N + Complex.I * (p : ℂ) * gevpXi1Tilde (g : ℂ) N) *
            morseRationalR (g : ℂ) (N + 1) (p : ℂ)
        else 0 :=
  gevp_boundary_augmented_square_pencil (g : ℂ) N (p : ℂ)
    (poles_ne_zero_of_lt_sub_half_of_ne hN hN1 p)

/-- Bound-state cutoff specialization of the boundary-augmented square pencil at
$N = \lfloor g - 1/2 \rfloor$ for every $p \in \mathbb{R}$ (including $p = 0$) whenever
$N < g - 1/2$ (i.e., $g - 1/2 \notin \mathbb{N}$). -/
theorem gevp_boundary_augmented_square_pencil_morseBoundCount {g : ℝ} (p : ℝ)
    (hN : (morseBoundCount g : ℝ) < g - 1 / 2) :
    (gevpJ1Square (g : ℂ) (morseBoundCount g) +
        (Complex.I * (p : ℂ)) • gevpJ2Square (g : ℂ) (morseBoundCount g)) *ᵥ
        (fun k : Fin (morseBoundCount g + 1) ↦ morseRationalR (g : ℂ) k (p : ℂ)) =
      fun i : Fin (morseBoundCount g + 1) ↦
        if i = Fin.last (morseBoundCount g) then
          -(gevpEta1Tilde (g : ℂ) (morseBoundCount g) +
              Complex.I * (p : ℂ) * gevpXi1Tilde (g : ℂ) (morseBoundCount g)) *
            morseRationalR (g : ℂ) (morseBoundCount g + 1) (p : ℂ)
        else 0 := by
  have h0 : (0 : ℝ) ≤ (morseBoundCount g : ℝ) := Nat.cast_nonneg _
  have hg : 1 / 2 ≤ g := by linarith
  exact gevp_boundary_augmented_square_pencil_of_lt_sub_half_ne p hN
    (sub_half_lt_morseBoundCount_add_one hg).ne

/-- Real-momentum specialization of the boundary-augmented square pencil away from $p = 0$. -/
theorem gevp_boundary_augmented_square_pencil_of_ne_zero (g : ℝ) (N : ℕ) {p : ℝ}
    (hp : p ≠ 0) :
    (gevpJ1Square (g : ℂ) N + (Complex.I * (p : ℂ)) • gevpJ2Square (g : ℂ) N) *ᵥ
        (fun k : Fin (N + 1) ↦ morseRationalR (g : ℂ) k (p : ℂ)) =
      fun i : Fin (N + 1) ↦
        if i = Fin.last N then
          -(gevpEta1Tilde (g : ℂ) N + Complex.I * (p : ℂ) * gevpXi1Tilde (g : ℂ) N) *
            morseRationalR (g : ℂ) (N + 1) (p : ℂ)
        else 0 :=
  gevp_boundary_augmented_square_pencil (g : ℂ) N (p : ℂ)
    (poles_ne_zero_of_real_ne_zero g hp (N + 1))

/-! ### 3. Counterexamples for Boundary Division and Square Truncation -/

/-- At $n = 0$, the denominator $n(g - n - 1)$ appearing in the interior GEVP coefficients
vanishes identically for all $g \in \mathbb{C}$. -/
theorem erratum_gevp_denominator_vanishes_zero (g : ℂ) :
    ((0 : ℕ) : ℂ) * (g - ((0 : ℕ) : ℂ) - 1) = 0 := by
  simp

/-- For every $N \in \mathbb{N}$, at the positive parameter $g = N + 1$ the bound-state cutoff
is `morseBoundCount g = N`, and the interior denominator $n(g - n - 1)$ vanishes at $n = N$. -/
theorem erratum_gevp_denominator_vanishes_int (N : ℕ) :
    (0 : ℝ) < (N : ℝ) + 1 ∧
      morseBoundCount ((N : ℝ) + 1) = N ∧
      (N : ℂ) * ((((N : ℝ) + 1 : ℝ) : ℂ) - (N : ℂ) - 1) = 0 := by
  refine ⟨by positivity, ?_, by push_cast; ring⟩
  have hfloor : ⌊((N : ℝ) + 1) - 1 / 2⌋ = (N : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [morseBoundCount_apply, hfloor, Int.toNat_natCast]

private lemma ascPochhammer_eval_ne_zero_of_forall' {n : ℕ} {u : ℂ}
    (hu : ∀ j < n, u + (j : ℂ) ≠ 0) : (ascPochhammer ℂ n).eval u ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, hj, hju⟩
  exact hu j hj (by rw [hju]; ring)

private lemma eval_morseRationalR_two (g p : ℂ) :
    morseRationalR g 2 p =
      1 + (2 * g - 3) * (-Complex.I * p - g + 3 / 2)⁻¹ +
        (1 / 2 : ℂ) * (2 * g - 3) * (g - 2) *
          ((-Complex.I * p - g + 3 / 2) * (-Complex.I * p - g + 5 / 2))⁻¹ := by
  rw [morseRationalR_eq_sum_chiBasis, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, morseCoeffA_zero, chiBasis_zero, mul_one]
  simp only [morseCoeffA_apply, chiBasis_apply, ascPochhammer_one, Polynomial.eval_X]
  have hP2_a : (ascPochhammer ℂ 2).eval (-2 : ℂ) = 2 := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]; norm_num
  have hP2_b : (ascPochhammer ℂ 2).eval ((2 : ℂ) + 1 - 2 * g) = (3 - 2 * g) * (4 - 2 * g) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]; push_cast; ring
  have hP2_c :
      (ascPochhammer ℂ 2).eval (-Complex.I * p - g + 3 / 2) =
        (-Complex.I * p - g + 3 / 2) * (-Complex.I * p - g + 5 / 2) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]; push_cast; ring
  push_cast; rw [hP2_a, hP2_b, hP2_c]; norm_num; ring

private lemma eval_morseRationalR_three (g p : ℂ) :
    morseRationalR g 3 p =
      1 + 3 * (g - 2) * (-Complex.I * p - g + 3 / 2)⁻¹ +
        (3 / 2 : ℂ) * (g - 2) * (2 * g - 5) *
          ((-Complex.I * p - g + 3 / 2) * (-Complex.I * p - g + 5 / 2))⁻¹ +
        (1 / 2 : ℂ) * (g - 3) * (g - 2) * (2 * g - 5) *
          ((-Complex.I * p - g + 3 / 2) * (-Complex.I * p - g + 5 / 2) *
            (-Complex.I * p - g + 7 / 2))⁻¹ := by
  rw [morseRationalR_eq_sum_chiBasis, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, morseCoeffA_zero, chiBasis_zero, mul_one]
  simp only [morseCoeffA_apply, chiBasis_apply, ascPochhammer_one, Polynomial.eval_X]
  have hP2_a : (ascPochhammer ℂ 2).eval (-3 : ℂ) = 6 := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]; norm_num
  have hP2_b : (ascPochhammer ℂ 2).eval ((3 : ℂ) + 1 - 2 * g) = (4 - 2 * g) * (5 - 2 * g) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]; push_cast; ring
  have hP2_c :
      (ascPochhammer ℂ 2).eval (-Complex.I * p - g + 3 / 2) =
        (-Complex.I * p - g + 3 / 2) * (-Complex.I * p - g + 5 / 2) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]; push_cast; ring
  have hP3_a : (ascPochhammer ℂ 3).eval (-3 : ℂ) = -6 := by
    rw [ascPochhammer_succ_eval, hP2_a]; norm_num
  have hP3_b :
      (ascPochhammer ℂ 3).eval ((3 : ℂ) + 1 - 2 * g) =
        (4 - 2 * g) * (5 - 2 * g) * (6 - 2 * g) := by
    rw [ascPochhammer_succ_eval, hP2_b]; push_cast; ring
  have hP3_c :
      (ascPochhammer ℂ 3).eval (-Complex.I * p - g + 3 / 2) =
        (-Complex.I * p - g + 3 / 2) * (-Complex.I * p - g + 5 / 2) *
          (-Complex.I * p - g + 7 / 2) := by
    rw [ascPochhammer_succ_eval, hP2_c]; push_cast; ring
  push_cast; rw [hP2_a, hP2_b, hP2_c, hP3_a, hP3_b, hP3_c]; norm_num; ring

private lemma mul_inv_three {z1 z2 z3 : ℂ} (h1 : z1 ≠ 0) (h2 : z2 ≠ 0) (h3 : z3 ≠ 0) :
    z1 * z2 * z3 * z1⁻¹ = z2 * z3 ∧
      z1 * z2 * z3 * (z1 * z2)⁻¹ = z3 ∧
      z1 * z2 * z3 * (z1 * z2 * z3)⁻¹ = 1 :=
  ⟨by rw [mul_right_comm, mul_right_comm z1, mul_inv_cancel₀ h1, one_mul],
   by calc z1 * z2 * z3 * (z1 * z2)⁻¹
         = z1 * z2 * (z1 * z2)⁻¹ * z3 := by ring
       _ = z3 := by rw [mul_inv_cancel₀ (mul_ne_zero h1 h2), one_mul],
   mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero h1 h2) h3)⟩

private lemma trunc_diff_ne_zero (s : ℂ) (hs : s = -1 ∨ s = 1) :
    let z1 : ℂ := -13 / 6 - Complex.I
    let z2 : ℂ := -7 / 6 - Complex.I
    let z3 : ℂ := -1 / 6 - Complex.I
    let R2m : ℂ := z1 * z2 * z3 + (13 / 3 : ℂ) * z2 * z3 + (65 / 18 : ℂ) * z3
    let R3m : ℂ := z1 * z2 * z3 + 5 * z2 * z3 + (35 / 6 : ℂ) * z3 + (35 / 27 : ℂ)
    (-7 / 6 : ℂ) * R2m + (-11 / 18 : ℂ) * R3m ≠ s * Complex.I * (R2m + (11 / 9 : ℂ) * R3m) := by
  intro z1 z2 z3 R2m R3m heq
  have hsub :
      ((-7 / 6 : ℂ) * R2m + (-11 / 18 : ℂ) * R3m) -
        s * Complex.I * (R2m + (11 / 9 : ℂ) * R3m) = 0 := sub_eq_zero.mpr heq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  rcases hs with rfl | rfl <;>
    · dsimp [R2m, R3m, z1, z2, z3] at hsub
      ring_nf at hsub
      rw [Complex.I_sq, hI3, hI4] at hsub
      have hre := congrArg Complex.re hsub
      norm_num at hre

/-- Counterexample to naive upper truncation at $n = N$: for $g = 11/3 > 0$,
$N = \lfloor g - 1/2 \rfloor = 3$, and $p = 1$, all denominators and Pochhammer evaluations are
nonzero, yet dropping the $R_{N+1}$ term fails under both the $-\mathrm{i}p$ and $+\mathrm{i}p$
sign conventions. -/
theorem erratum_gevp_truncation_false :
    (0 : ℝ) < 11 / 3 ∧
      morseBoundCount (11 / 3 : ℝ) = 3 ∧
      (3 : ℂ) * ((11 / 3 : ℂ) - (3 : ℂ) - 1) ≠ 0 ∧
      (ascPochhammer ℂ 4).eval (-Complex.I * (1 : ℂ) - (11 / 3 : ℂ) + 3 / 2) ≠ 0 ∧
      gevpEta2 (11 / 3 : ℂ) 3 * morseRationalR (11 / 3 : ℂ) 2 1 +
          gevpEta0 (11 / 3 : ℂ) 3 * morseRationalR (11 / 3 : ℂ) 3 1 ≠
        -Complex.I * (1 : ℂ) *
          (gevpXi2 * morseRationalR (11 / 3 : ℂ) 2 1 +
            gevpXi0 (11 / 3 : ℂ) 3 * morseRationalR (11 / 3 : ℂ) 3 1) ∧
      gevpEta2 (11 / 3 : ℂ) 3 * morseRationalR (11 / 3 : ℂ) 2 1 +
          gevpEta0 (11 / 3 : ℂ) 3 * morseRationalR (11 / 3 : ℂ) 3 1 ≠
        Complex.I * (1 : ℂ) *
          (gevpXi2 * morseRationalR (11 / 3 : ℂ) 2 1 +
            gevpXi0 (11 / 3 : ℂ) 3 * morseRationalR (11 / 3 : ℂ) 3 1) := by
  have hm : morseBoundCount (11 / 3 : ℝ) = 3 := by
    have hfloor : ⌊(11 / 3 : ℝ) - 1 / 2⌋ = 3 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [morseBoundCount_apply, hfloor]; rfl
  have hden : (3 : ℂ) * ((11 / 3 : ℂ) - (3 : ℂ) - 1) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; norm_num at hre
  have hpoch :
      (ascPochhammer ℂ 4).eval (-Complex.I * (1 : ℂ) - (11 / 3 : ℂ) + 3 / 2) ≠ 0 := by
    refine ascPochhammer_eval_ne_zero_of_forall' fun j _ h0 ↦ ?_
    have him := congrArg Complex.im h0
    have h32 : Complex.im (3 / 2 : ℂ) = 0 := by norm_num
    have h113 : Complex.im (11 / 3 : ℂ) = 0 := by norm_num
    simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.I_im,
      Complex.one_re, Complex.one_im, h113, h32, Complex.natCast_im, Complex.zero_im] at him
    norm_num at him
  let z1 : ℂ := -Complex.I * (1 : ℂ) - (11 / 3 : ℂ) + 3 / 2
  let z2 : ℂ := -Complex.I * (1 : ℂ) - (11 / 3 : ℂ) + 5 / 2
  let z3 : ℂ := -Complex.I * (1 : ℂ) - (11 / 3 : ℂ) + 7 / 2
  have hz1 : z1 ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; dsimp [z1] at him; norm_num at him
  have hz2 : z2 ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; dsimp [z2] at him; norm_num at him
  have hz3 : z3 ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; dsimp [z3] at him; norm_num at him
  obtain ⟨hi1, hi2, hi3⟩ := mul_inv_three hz1 hz2 hz3
  have hR2m :
      z1 * z2 * z3 * morseRationalR (11 / 3 : ℂ) 2 1 =
        z1 * z2 * z3 + (13 / 3 : ℂ) * z2 * z3 + (65 / 18 : ℂ) * z3 := by
    rw [eval_morseRationalR_two]
    change z1 * z2 * z3 *
        (1 + (2 * (11 / 3 : ℂ) - 3) * z1⁻¹ +
          (1 / 2 : ℂ) * (2 * (11 / 3 : ℂ) - 3) * ((11 / 3 : ℂ) - 2) * (z1 * z2)⁻¹) = _
    calc z1 * z2 * z3 * (1 + (2 * (11 / 3 : ℂ) - 3) * z1⁻¹ +
          (1 / 2 : ℂ) * (2 * (11 / 3 : ℂ) - 3) * ((11 / 3 : ℂ) - 2) * (z1 * z2)⁻¹)
        = z1 * z2 * z3 + (2 * (11 / 3 : ℂ) - 3) * (z1 * z2 * z3 * z1⁻¹) +
            (1 / 2 : ℂ) * (2 * (11 / 3 : ℂ) - 3) * ((11 / 3 : ℂ) - 2) *
              (z1 * z2 * z3 * (z1 * z2)⁻¹) := by ring
      _ = _ := by rw [hi1, hi2]; ring
  have hR3m :
      z1 * z2 * z3 * morseRationalR (11 / 3 : ℂ) 3 1 =
        z1 * z2 * z3 + 5 * z2 * z3 + (35 / 6 : ℂ) * z3 + (35 / 27 : ℂ) := by
    rw [eval_morseRationalR_three]
    change z1 * z2 * z3 *
        (1 + 3 * ((11 / 3 : ℂ) - 2) * z1⁻¹ +
          (3 / 2 : ℂ) * ((11 / 3 : ℂ) - 2) * (2 * (11 / 3 : ℂ) - 5) * (z1 * z2)⁻¹ +
          (1 / 2 : ℂ) * ((11 / 3 : ℂ) - 3) * ((11 / 3 : ℂ) - 2) * (2 * (11 / 3 : ℂ) - 5) *
            (z1 * z2 * z3)⁻¹) = _
    calc z1 * z2 * z3 * (1 + 3 * ((11 / 3 : ℂ) - 2) * z1⁻¹ +
          (3 / 2 : ℂ) * ((11 / 3 : ℂ) - 2) * (2 * (11 / 3 : ℂ) - 5) * (z1 * z2)⁻¹ +
          (1 / 2 : ℂ) * ((11 / 3 : ℂ) - 3) * ((11 / 3 : ℂ) - 2) * (2 * (11 / 3 : ℂ) - 5) *
            (z1 * z2 * z3)⁻¹)
        = z1 * z2 * z3 + 3 * ((11 / 3 : ℂ) - 2) * (z1 * z2 * z3 * z1⁻¹) +
            (3 / 2 : ℂ) * ((11 / 3 : ℂ) - 2) * (2 * (11 / 3 : ℂ) - 5) *
              (z1 * z2 * z3 * (z1 * z2)⁻¹) +
            (1 / 2 : ℂ) * ((11 / 3 : ℂ) - 3) * ((11 / 3 : ℂ) - 2) * (2 * (11 / 3 : ℂ) - 5) *
              (z1 * z2 * z3 * (z1 * z2 * z3)⁻¹) := by ring
      _ = _ := by rw [hi1, hi2, hi3]; ring
  have heta2 : gevpEta2 (11 / 3 : ℂ) 3 = -7 / 6 := by simp [gevpEta2_apply]; ring
  have heta0 : gevpEta0 (11 / 3 : ℂ) 3 = -11 / 18 := by simp [gevpEta0_apply]; norm_num
  have hxi2 : gevpXi2 = 1 := gevpXi2_def
  have hxi0 : gevpXi0 (11 / 3 : ℂ) 3 = 11 / 9 := by simp [gevpXi0_apply]; norm_num
  have hz1v : z1 = -13 / 6 - Complex.I := by dsimp [z1]; ring
  have hz2v : z2 = -7 / 6 - Complex.I := by dsimp [z2]; ring
  have hz3v : z3 = -1 / 6 - Complex.I := by dsimp [z3]; ring
  refine ⟨by norm_num, hm, hden, hpoch, ?_, ?_⟩
  · intro heq
    have hmul := congrArg (fun w : ℂ ↦ z1 * z2 * z3 * w) heq
    simp only [heta2, heta0, hxi2, hxi0] at hmul
    have hmul' :
        (-7 / 6 : ℂ) * (z1 * z2 * z3 * morseRationalR (11 / 3 : ℂ) 2 1) +
            (-11 / 18 : ℂ) * (z1 * z2 * z3 * morseRationalR (11 / 3 : ℂ) 3 1) =
          (-1 : ℂ) * Complex.I * (z1 * z2 * z3 * morseRationalR (11 / 3 : ℂ) 2 1 +
            (11 / 9 : ℂ) * (z1 * z2 * z3 * morseRationalR (11 / 3 : ℂ) 3 1)) := by
      linear_combination hmul
    rw [hR2m, hR3m, hz1v, hz2v, hz3v] at hmul'
    exact trunc_diff_ne_zero (-1) (Or.inl rfl) hmul'
  · intro heq
    have hmul := congrArg (fun w : ℂ ↦ z1 * z2 * z3 * w) heq
    simp only [heta2, heta0, hxi2, hxi0] at hmul
    have hmul' :
        (-7 / 6 : ℂ) * (z1 * z2 * z3 * morseRationalR (11 / 3 : ℂ) 2 1) +
            (-11 / 18 : ℂ) * (z1 * z2 * z3 * morseRationalR (11 / 3 : ℂ) 3 1) =
          (1 : ℂ) * Complex.I * (z1 * z2 * z3 * morseRationalR (11 / 3 : ℂ) 2 1 +
            (11 / 9 : ℂ) * (z1 * z2 * z3 * morseRationalR (11 / 3 : ℂ) 3 1)) := by
      linear_combination hmul
    rw [hR2m, hR3m, hz1v, hz2v, hz3v] at hmul'
    exact trunc_diff_ne_zero 1 (Or.inr rfl) hmul'

private lemma inv_neg_one_sub_I_mul (p : ℝ) :
    (-1 - Complex.I * (p : ℂ))⁻¹ = (-1 + Complex.I * (p : ℂ)) / ((1 : ℂ) + (p : ℂ) ^ 2) := by
  have hden : ((1 : ℂ) + (p : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + p ^ 2).ne'
  have hzne : (-1 - Complex.I * (p : ℂ)) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.zero_re] at hre
    norm_num at hre
  refine mul_left_cancel₀ hzne ?_
  rw [mul_inv_cancel₀ hzne]
  symm
  calc (-1 - Complex.I * (p : ℂ)) * ((-1 + Complex.I * (p : ℂ)) / ((1 : ℂ) + (p : ℂ) ^ 2))
      = (1 - Complex.I ^ 2 * (p : ℂ) ^ 2) / ((1 : ℂ) + (p : ℂ) ^ 2) := by ring
    _ = ((1 : ℂ) + (p : ℂ) ^ 2) / ((1 : ℂ) + (p : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
    _ = 1 := div_self hden

private lemma morseRationalR_five_halves_one (p : ℝ) :
    morseRationalR (5 / 2 : ℂ) 1 (p : ℂ) =
      (1 / 2 : ℂ) * (-1 + 2 * (p : ℂ) ^ 2 + 3 * Complex.I * (p : ℂ)) /
        ((1 : ℂ) + (p : ℂ) ^ 2) := by
  rw [eval_morseRationalR_one]
  have hden : ((1 : ℂ) + (p : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + p ^ 2).ne'
  have hz : -Complex.I * (p : ℂ) - (5 / 2 : ℂ) + 3 / 2 = -1 - Complex.I * (p : ℂ) := by ring
  rw [hz, inv_neg_one_sub_I_mul]
  refine eq_div_of_mul_eq hden ?_
  calc (1 + ((5 / 2 : ℂ) - 1) * ((-1 + Complex.I * (p : ℂ)) / ((1 : ℂ) + (p : ℂ) ^ 2))) *
        ((1 : ℂ) + (p : ℂ) ^ 2)
      = ((1 : ℂ) + (p : ℂ) ^ 2) + (3 / 2 : ℂ) * (-1 + Complex.I * (p : ℂ)) *
          (((1 : ℂ) + (p : ℂ) ^ 2) / ((1 : ℂ) + (p : ℂ) ^ 2)) := by ring
    _ = _ := by rw [div_self hden]; ring

private lemma morseRationalR_five_halves_two {p : ℝ} (hp : p ≠ 0) :
    morseRationalR (5 / 2 : ℂ) 2 (p : ℂ) =
      (Complex.I * (p : ℂ) * ((p : ℂ) ^ 2 - 1 + 2 * Complex.I * (p : ℂ)) +
          (1 - Complex.I * (p : ℂ)) / 2) /
        (((1 : ℂ) + (p : ℂ) ^ 2) * (p : ℂ) * Complex.I) := by
  rw [eval_morseRationalR_two]
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hden : ((1 : ℂ) + (p : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + p ^ 2).ne'
  have hden2 : ((1 : ℂ) + (p : ℂ) ^ 2) * (p : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero hden hpC) Complex.I_ne_zero
  have hz1 : -Complex.I * (p : ℂ) - (5 / 2 : ℂ) + 3 / 2 = -1 - Complex.I * (p : ℂ) := by ring
  have hz2 : -Complex.I * (p : ℂ) - (5 / 2 : ℂ) + 5 / 2 = -Complex.I * (p : ℂ) := by ring
  have hne2 : (-Complex.I * (p : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hpC
  have hinv2 : (-Complex.I * (p : ℂ))⁻¹ = Complex.I / (p : ℂ) := by
    refine mul_left_cancel₀ hne2 ?_
    rw [mul_inv_cancel₀ hne2]
    symm
    calc (-Complex.I * (p : ℂ)) * (Complex.I / (p : ℂ))
        = -(Complex.I ^ 2) * ((p : ℂ) / (p : ℂ)) := by ring
      _ = 1 := by rw [Complex.I_sq, div_self hpC]; ring
  rw [hz1, hz2, mul_inv, inv_neg_one_sub_I_mul, hinv2]
  refine eq_div_of_mul_eq hden2 ?_
  have hbig :
      (1 + (2 * (5 / 2 : ℂ) - 3) * ((-1 + Complex.I * (p : ℂ)) / ((1 : ℂ) + (p : ℂ) ^ 2)) +
          (1 / 2 : ℂ) * (2 * (5 / 2 : ℂ) - 3) * ((5 / 2 : ℂ) - 2) *
            (((-1 + Complex.I * (p : ℂ)) / ((1 : ℂ) + (p : ℂ) ^ 2)) *
              (Complex.I / (p : ℂ)))) *
        (((1 : ℂ) + (p : ℂ) ^ 2) * (p : ℂ) * Complex.I) =
      ((1 : ℂ) + (p : ℂ) ^ 2) * (p : ℂ) * Complex.I +
        2 * (-1 + Complex.I * (p : ℂ)) * (p : ℂ) * Complex.I *
          (((1 : ℂ) + (p : ℂ) ^ 2) / ((1 : ℂ) + (p : ℂ) ^ 2)) +
        (1 / 2 : ℂ) * (Complex.I ^ 2) * (-1 + Complex.I * (p : ℂ)) *
          ((p : ℂ) / (p : ℂ)) * (((1 : ℂ) + (p : ℂ) ^ 2) / ((1 : ℂ) + (p : ℂ) ^ 2)) := by ring
  rw [hbig, div_self hden, div_self hpC, Complex.I_sq]
  ring

private lemma solve_four_by_four (a1 b1 a2 b2 : ℂ)
    (h1 : (a1 + Complex.I * b1) * (1 / 4 + 3 / 4 * Complex.I) +
      (a2 + Complex.I * b2) * (-1 / 4 + 3 / 4 * Complex.I) = 0)
    (hm1 : (a1 - Complex.I * b1) * (1 / 4 - 3 / 4 * Complex.I) +
      (a2 - Complex.I * b2) * (-1 / 4 - 3 / 4 * Complex.I) = 0)
    (h2 : (a1 + 2 * Complex.I * b1) * (7 / 10 + 3 / 5 * Complex.I) +
      (a2 + 2 * Complex.I * b2) * (1 / 2 + 3 / 4 * Complex.I) = 0)
    (hm2 : (a1 - 2 * Complex.I * b1) * (7 / 10 - 3 / 5 * Complex.I) +
      (a2 - 2 * Complex.I * b2) * (1 / 2 - 3 / 4 * Complex.I) = 0) :
    a1 = 0 ∧ b1 = 0 ∧ a2 = 0 ∧ b2 = 0 := by
  have comb :
      ∀ c1 cm1 c2 cm2 : ℂ,
        c1 * ((a1 + Complex.I * b1) * (1 / 4 + 3 / 4 * Complex.I) +
            (a2 + Complex.I * b2) * (-1 / 4 + 3 / 4 * Complex.I)) +
          cm1 * ((a1 - Complex.I * b1) * (1 / 4 - 3 / 4 * Complex.I) +
            (a2 - Complex.I * b2) * (-1 / 4 - 3 / 4 * Complex.I)) +
          c2 * ((a1 + 2 * Complex.I * b1) * (7 / 10 + 3 / 5 * Complex.I) +
            (a2 + 2 * Complex.I * b2) * (1 / 2 + 3 / 4 * Complex.I)) +
          cm2 * ((a1 - 2 * Complex.I * b1) * (7 / 10 - 3 / 5 * Complex.I) +
            (a2 - 2 * Complex.I * b2) * (1 / 2 - 3 / 4 * Complex.I)) = 0 := by
    intro c1 cm1 c2 cm2; rw [h1, hm1, h2, hm2]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc := comb (7 / 6 + 11 / 6 * Complex.I) (7 / 6 - 11 / 6 * Complex.I)
      (5 / 6 - 5 / 3 * Complex.I) (5 / 6 + 5 / 3 * Complex.I)
    ring_nf at hc; simp only [Complex.I_sq] at hc; linear_combination hc
  · have hc := comb (1 / 3 - 17 / 3 * Complex.I) (1 / 3 + 17 / 3 * Complex.I)
      (-10 / 3 + 10 / 3 * Complex.I) (-10 / 3 - 10 / 3 * Complex.I)
    ring_nf at hc; simp only [Complex.I_sq] at hc; linear_combination hc
  · have hc := comb (-4 / 3 + 4 / 3 * Complex.I) (-4 / 3 - 4 / 3 * Complex.I)
      (4 / 3 - 2 / 3 * Complex.I) (4 / 3 + 2 / 3 * Complex.I)
    ring_nf at hc; simp only [Complex.I_sq] at hc; linear_combination hc
  · have hc := comb (-1 / 6 + 35 / 6 * Complex.I) (-1 / 6 - 35 / 6 * Complex.I)
      (19 / 6 - 11 / 3 * Complex.I) (19 / 6 + 11 / 3 * Complex.I)
    ring_nf at hc; simp only [Complex.I_sq] at hc; linear_combination hc

/-- Obstruction to closing a square tridiagonal pencil away from $p = 0$: for $g = 5/2 > 0$
and $N = \lfloor g - 1/2 \rfloor = 2$, any linear relation
$(a_1 + \mathrm{i}p b_1) R_1(p) + (a_2 + \mathrm{i}p b_2) R_2(p) = 0$ holding for all
$p \in \mathbb{R} \setminus \{0\}$ forces $a_1 = b_1 = a_2 = b_2 = 0$. -/
theorem erratum_no_square_tridiagonal_pencil_of_ne_zero :
    (0 : ℝ) < 5 / 2 ∧
      morseBoundCount (5 / 2 : ℝ) = 2 ∧
      ∀ a1 b1 a2 b2 : ℂ,
        (∀ p : ℝ, p ≠ 0 →
          (a1 + Complex.I * (p : ℂ) * b1) * morseRationalR (5 / 2 : ℂ) 1 (p : ℂ) +
            (a2 + Complex.I * (p : ℂ) * b2) * morseRationalR (5 / 2 : ℂ) 2 (p : ℂ) = 0) →
        a1 = 0 ∧ b1 = 0 ∧ a2 = 0 ∧ b2 = 0 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have hfloor : ⌊(5 / 2 : ℝ) - 1 / 2⌋ = 2 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [morseBoundCount_apply, hfloor]; rfl
  · intro a1 b1 a2 b2 hp
    have hR1_1 : morseRationalR (5 / 2 : ℂ) 1 ((1 : ℝ) : ℂ) = 1 / 4 + 3 / 4 * Complex.I := by
      rw [morseRationalR_five_halves_one]; norm_num; ring
    have hR1_m1 : morseRationalR (5 / 2 : ℂ) 1 ((-1 : ℝ) : ℂ) = 1 / 4 - 3 / 4 * Complex.I := by
      rw [morseRationalR_five_halves_one]; norm_num; ring
    have hR1_2 : morseRationalR (5 / 2 : ℂ) 1 ((2 : ℝ) : ℂ) = 7 / 10 + 3 / 5 * Complex.I := by
      rw [morseRationalR_five_halves_one]; norm_num; ring
    have hR1_m2 : morseRationalR (5 / 2 : ℂ) 1 ((-2 : ℝ) : ℂ) = 7 / 10 - 3 / 5 * Complex.I := by
      rw [morseRationalR_five_halves_one]; norm_num; ring
    have hR2_1 : morseRationalR (5 / 2 : ℂ) 2 ((1 : ℝ) : ℂ) = -1 / 4 + 3 / 4 * Complex.I := by
      rw [morseRationalR_five_halves_two (by norm_num)]
      refine (eq_div_of_mul_eq (by simp [Complex.I_ne_zero]) ?_).symm
      calc (-1 / 4 + 3 / 4 * Complex.I) * ((1 + ((1 : ℝ) : ℂ) ^ 2) * ((1 : ℝ) : ℂ) * Complex.I)
          = 3 / 2 * Complex.I ^ 2 - 1 / 2 * Complex.I := by push_cast; ring
        _ = 2 * Complex.I ^ 2 + 1 / 2 - 1 / 2 * Complex.I := by rw [Complex.I_sq]; ring
        _ = _ := by push_cast; ring
    have hR2_m1 : morseRationalR (5 / 2 : ℂ) 2 ((-1 : ℝ) : ℂ) = -1 / 4 - 3 / 4 * Complex.I := by
      rw [morseRationalR_five_halves_two (by norm_num)]
      refine (eq_div_of_mul_eq (by simp [Complex.I_ne_zero]) ?_).symm
      calc (-1 / 4 - 3 / 4 * Complex.I) *
            ((1 + ((-1 : ℝ) : ℂ) ^ 2) * ((-1 : ℝ) : ℂ) * Complex.I)
          = 3 / 2 * Complex.I ^ 2 + 1 / 2 * Complex.I := by push_cast; ring
        _ = 2 * Complex.I ^ 2 + 1 / 2 + 1 / 2 * Complex.I := by rw [Complex.I_sq]; ring
        _ = _ := by push_cast; ring
    have hR2_2 : morseRationalR (5 / 2 : ℂ) 2 ((2 : ℝ) : ℂ) = 1 / 2 + 3 / 4 * Complex.I := by
      rw [morseRationalR_five_halves_two (by norm_num)]
      refine (eq_div_of_mul_eq (by norm_num) ?_).symm
      calc (1 / 2 + 3 / 4 * Complex.I) * ((1 + ((2 : ℝ) : ℂ) ^ 2) * ((2 : ℝ) : ℂ) * Complex.I)
          = 15 / 2 * Complex.I ^ 2 + 5 * Complex.I := by push_cast; ring
        _ = 8 * Complex.I ^ 2 + 5 * Complex.I + 1 / 2 := by rw [Complex.I_sq]; ring
        _ = _ := by push_cast; ring
    have hR2_m2 : morseRationalR (5 / 2 : ℂ) 2 ((-2 : ℝ) : ℂ) = 1 / 2 - 3 / 4 * Complex.I := by
      rw [morseRationalR_five_halves_two (by norm_num)]
      refine (eq_div_of_mul_eq (by norm_num) ?_).symm
      calc (1 / 2 - 3 / 4 * Complex.I) *
            ((1 + ((-2 : ℝ) : ℂ) ^ 2) * ((-2 : ℝ) : ℂ) * Complex.I)
          = 15 / 2 * Complex.I ^ 2 - 5 * Complex.I := by push_cast; ring
        _ = 8 * Complex.I ^ 2 - 5 * Complex.I + 1 / 2 := by rw [Complex.I_sq]; ring
        _ = _ := by push_cast; ring
    have hE1 :
        (a1 + Complex.I * b1) * (1 / 4 + 3 / 4 * Complex.I) +
          (a2 + Complex.I * b2) * (-1 / 4 + 3 / 4 * Complex.I) = 0 := by
      have h := hp 1 (by norm_num); rw [hR1_1, hR2_1] at h
      simp only [Complex.ofReal_one] at h; linear_combination h
    have hEm1 :
        (a1 - Complex.I * b1) * (1 / 4 - 3 / 4 * Complex.I) +
          (a2 - Complex.I * b2) * (-1 / 4 - 3 / 4 * Complex.I) = 0 := by
      have h := hp (-1) (by norm_num); rw [hR1_m1, hR2_m1] at h
      simp only [Complex.ofReal_neg, Complex.ofReal_one] at h; linear_combination h
    have hE2 :
        (a1 + 2 * Complex.I * b1) * (7 / 10 + 3 / 5 * Complex.I) +
          (a2 + 2 * Complex.I * b2) * (1 / 2 + 3 / 4 * Complex.I) = 0 := by
      have h := hp 2 (by norm_num); rw [hR1_2, hR2_2] at h
      simp only [Complex.ofReal_ofNat] at h; linear_combination h
    have hEm2 :
        (a1 - 2 * Complex.I * b1) * (7 / 10 - 3 / 5 * Complex.I) +
          (a2 - 2 * Complex.I * b2) * (1 / 2 - 3 / 4 * Complex.I) = 0 := by
      have h := hp (-2) (by norm_num); rw [hR1_m2, hR2_m2] at h
      simp only [Complex.ofReal_neg, Complex.ofReal_ofNat] at h; linear_combination h
    exact solve_four_by_four a1 b1 a2 b2 hE1 hEm1 hE2 hEm2

/-- Obstruction to closing a square tridiagonal pencil: for $g = 5/2 > 0$ and
$N = \lfloor g - 1/2 \rfloor = 2$, any relation
$(a_1 + \mathrm{i}p b_1) R_1(p) + (a_2 + \mathrm{i}p b_2) R_2(p) = 0$ holding for all
$p \in \mathbb{R}$ forces $a_1 = b_1 = a_2 = b_2 = 0$. -/
theorem erratum_no_square_tridiagonal_pencil :
    (0 : ℝ) < 5 / 2 ∧
      morseBoundCount (5 / 2 : ℝ) = 2 ∧
      ∀ a1 b1 a2 b2 : ℂ,
        (∀ p : ℝ,
          (a1 + Complex.I * (p : ℂ) * b1) * morseRationalR (5 / 2 : ℂ) 1 (p : ℂ) +
            (a2 + Complex.I * (p : ℂ) * b2) * morseRationalR (5 / 2 : ℂ) 2 (p : ℂ) = 0) →
        a1 = 0 ∧ b1 = 0 ∧ a2 = 0 ∧ b2 = 0 := by
  rcases erratum_no_square_tridiagonal_pencil_of_ne_zero with ⟨hg, hN, hmain⟩
  exact ⟨hg, hN, fun a1 b1 a2 b2 hp ↦ hmain a1 b1 a2 b2 fun p _ ↦ hp p⟩

/-- Matrix-pencil form of the square tridiagonal obstruction at $g = 5/2$ and $N = 2$: any
pair of $3 \times 3$ tridiagonal matrices $J_1, J_2$ annihilating $(R_0(p), R_1(p), R_2(p))^T$
as $(J_1 + \mathrm{i}p\, J_2) R(p) = 0$ for all $p \in \mathbb{R} \setminus \{0\}$ must have
vanishing bottom row. -/
theorem erratum_no_square_tridiagonal_pencil_matrix (J1 J2 : Matrix (Fin 3) (Fin 3) ℂ)
    (htri1 : J1 2 0 = 0) (htri2 : J2 2 0 = 0)
    (hpencil : ∀ p : ℝ, p ≠ 0 →
      (J1 + (Complex.I * (p : ℂ)) • J2) *ᵥ
        (fun k : Fin 3 ↦ morseRationalR (5 / 2 : ℂ) k.val (p : ℂ)) = 0) :
    ∀ j : Fin 3, J1 2 j = 0 ∧ J2 2 j = 0 := by
  have hmain := erratum_no_square_tridiagonal_pencil_of_ne_zero.2.2 (J1 2 1) (J2 2 1)
    (J1 2 2) (J2 2 2) fun p hp ↦ by
    have hrow := congrFun (hpencil p hp) 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
    change (J1 2 0 + Complex.I * (p : ℂ) * J2 2 0) * morseRationalR (5 / 2 : ℂ) 0 (p : ℂ) +
        (J1 2 1 + Complex.I * (p : ℂ) * J2 2 1) * morseRationalR (5 / 2 : ℂ) 1 (p : ℂ) +
        (J1 2 2 + Complex.I * (p : ℂ) * J2 2 2) * morseRationalR (5 / 2 : ℂ) 2 (p : ℂ) = 0
      at hrow
    simpa only [htri1, htri2, mul_zero, add_zero, zero_mul, zero_add] using hrow
  rcases hmain with ⟨h11, h21, h12, h22⟩
  intro j
  fin_cases j
  · exact ⟨htri1, htri2⟩
  · exact ⟨h11, h21⟩
  · exact ⟨h12, h22⟩

end

end Papers.arxiv_2606_24401
