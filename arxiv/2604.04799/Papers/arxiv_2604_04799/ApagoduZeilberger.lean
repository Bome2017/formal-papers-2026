module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "On a
   $_2F_1\big(\frac{1}{4}\big)$-identity due to Gosper", arXiv:2604.04799,
   https://arxiv.org/abs/2604.04799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer

/-!
# Apagodu–Zeilberger Terminating ${}_2F_1(1/5)$ Identity

This module formalizes the terminating hypergeometric evaluation at $z = 1/5$ quoted in Section 2
of Hakimoglu-Brown (`arXiv:2604.04799v2`, lines 194–202) via an explicit Wilf–Zeilberger
rational telescoping certificate under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2604.04799».apagodu_zeilberger_one_fifth`

## Source correspondence

* `main.tex` (`arXiv:2604.04799v2`, Section 2, L194–202):
  - Terminating ${}_2F_1(-n, -n - 1/2; 4n + 9/2; 1/5)$ identity:
    `apagodu_zeilberger_one_fifth`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04799

open Finset Polynomial
open scoped Nat
/-! ### Apagodu–Zeilberger's Terminating ${}_2F_1(1/5)$ Identity -/

private def azTerm (n k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (-(n : ℝ) - 1 / 2) /
      ((ascPochhammer ℝ k).eval (4 * (n : ℝ) + 9 / 2) * (k ! : ℝ)) *
    (1 / 5 : ℝ) ^ k

private def azRhs (n : ℕ) : ℝ :=
  (16384 / 15625 : ℝ) ^ n *
    (((ascPochhammer ℝ n).eval (9 / 8) * (ascPochhammer ℝ n).eval (11 / 8) *
        (ascPochhammer ℝ n).eval (13 / 8) * (ascPochhammer ℝ n).eval (15 / 8)) /
      ((ascPochhammer ℝ n).eval (6 / 5) * (ascPochhammer ℝ n).eval (9 / 5) *
        (ascPochhammer ℝ n).eval (13 / 10) * (ascPochhammer ℝ n).eval (17 / 10)))

private def azP4 (n k : ℝ) : ℝ :=
  -(5 / 16 : ℝ) * (3036 * n ^ 4 + 16960 * n ^ 3 + 35275 * n ^ 2 + 32445 * n + 11154) -
    (5 / 4 : ℝ) * (314 * n ^ 3 + 1195 * n ^ 2 + 1545 * n + 680) * k +
    5 * (74 * n ^ 2 + 215 * n + 155) * k ^ 2 +
    10 * (17 * n + 25) * k ^ 3 +
    20 * k ^ 4

private def azF (n k : ℕ) : ℝ :=
  azTerm n k / azRhs n

private def azG (n k : ℕ) : ℝ :=
  if k = 0 ∨ n + 1 < k then 0
  else
    (azP4 n k /
        (2 * ((2 * (k : ℝ) + 8 * n + 9) * (2 * (k : ℝ) + 8 * n + 11) *
          (2 * (k : ℝ) + 8 * n + 13)))) *
      ((ascPochhammer ℝ (k - 1)).eval (-(n : ℝ)) *
          (ascPochhammer ℝ (k - 1)).eval (-(n : ℝ) - 1 / 2) /
        ((ascPochhammer ℝ k).eval (4 * (n : ℝ) + 9 / 2) * ((k - 1)! : ℝ))) *
      (1 / 5 : ℝ) ^ k / azRhs n

private lemma azRhs_pos (n : ℕ) : 0 < azRhs n := by
  have h1 := ascPochhammer_pos n (9 / 8 : ℝ) (by norm_num)
  have h2 := ascPochhammer_pos n (11 / 8 : ℝ) (by norm_num)
  have h3 := ascPochhammer_pos n (13 / 8 : ℝ) (by norm_num)
  have h4 := ascPochhammer_pos n (15 / 8 : ℝ) (by norm_num)
  have h5 := ascPochhammer_pos n (6 / 5 : ℝ) (by norm_num)
  have h6 := ascPochhammer_pos n (9 / 5 : ℝ) (by norm_num)
  have h7 := ascPochhammer_pos n (13 / 10 : ℝ) (by norm_num)
  have h8 := ascPochhammer_pos n (17 / 10 : ℝ) (by norm_num)
  dsimp [azRhs]
  positivity

private lemma azRhs_succ (n : ℕ) :
    azRhs (n + 1) =
      azRhs n *
        (16 * (8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 11) * (8 * (n : ℝ) + 13) * (8 * (n : ℝ) + 15) /
          (25 * (5 * (n : ℝ) + 6) * (5 * (n : ℝ) + 9) *
            (10 * (n : ℝ) + 13) * (10 * (n : ℝ) + 17))) := by
  have h5 := (ascPochhammer_pos n (6 / 5 : ℝ) (by norm_num)).ne'
  have h6 := (ascPochhammer_pos n (9 / 5 : ℝ) (by norm_num)).ne'
  have h7 := (ascPochhammer_pos n (13 / 10 : ℝ) (by norm_num)).ne'
  have h8 := (ascPochhammer_pos n (17 / 10 : ℝ) (by norm_num)).ne'
  dsimp [azRhs]
  rw [pow_succ]
  simp only [ascPochhammer_succ_eval]
  field_simp [h5, h6, h7, h8]
  ring

private lemma ascPochhammer_eval_succ_left_real (k : ℕ) (x : ℝ) :
    (ascPochhammer ℝ (k + 1)).eval x = x * (ascPochhammer ℝ k).eval (x + 1) := by
  have h1 : (Polynomial.X + 1 : ℝ[X]) = (Polynomial.X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by
    simp
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1,
    ascPochhammer_eval_comp]
  simp

private lemma ascPochhammer_eval_add_one_mul (k : ℕ) (x : ℝ) :
    x * (ascPochhammer ℝ k).eval (x + 1) = (ascPochhammer ℝ k).eval x * (x + k) := by
  rw [← ascPochhammer_eval_succ_left_real, ascPochhammer_succ_eval]

private lemma ascPochhammer_eval_add_four_mul (k : ℕ) (x : ℝ) :
    x * (x + 1) * (x + 2) * (x + 3) * (ascPochhammer ℝ k).eval (x + 4) =
      (ascPochhammer ℝ k).eval x * ((x + k) * (x + k + 1) * (x + k + 2) * (x + k + 3)) := by
  calc x * (x + 1) * (x + 2) * (x + 3) * (ascPochhammer ℝ k).eval (x + 4)
    _ = x * (x + 1) * (x + 2) * ((x + 3) * (ascPochhammer ℝ k).eval ((x + 3) + 1)) := by
          ring_nf
    _ = x * (x + 1) * (x + 2) * ((ascPochhammer ℝ k).eval (x + 3) * (x + 3 + k)) := by
          rw [ascPochhammer_eval_add_one_mul]
    _ = x * (x + 1) * ((x + 2) * (ascPochhammer ℝ k).eval ((x + 2) + 1)) * (x + 3 + k) := by
          ring_nf
    _ = x * (x + 1) * ((ascPochhammer ℝ k).eval (x + 2) * (x + 2 + k)) * (x + 3 + k) := by
          rw [ascPochhammer_eval_add_one_mul]
    _ = x * ((x + 1) * (ascPochhammer ℝ k).eval ((x + 1) + 1)) * (x + 2 + k) *
          (x + 3 + k) := by ring_nf
    _ = x * ((ascPochhammer ℝ k).eval (x + 1) * (x + 1 + k)) * (x + 2 + k) *
          (x + 3 + k) := by rw [ascPochhammer_eval_add_one_mul]
    _ = (x * (ascPochhammer ℝ k).eval (x + 1)) * (x + 1 + k) * (x + 2 + k) *
          (x + 3 + k) := by ring
    _ = (ascPochhammer ℝ k).eval x * ((x + k) * (x + k + 1) * (x + k + 2) * (x + k + 3)) := by
          rw [ascPochhammer_eval_add_one_mul]; ring

private lemma az_wz_step (n k : ℕ) (hk : k ∈ Finset.range (n + 2)) :
    azF (n + 1) k - azF n k = azG n (k + 1) - azG n k := by
  have hR_ne : azRhs n ≠ 0 := (azRhs_pos n).ne'
  have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hG0 : azG n 0 = 0 := by simp [azG]
    have hG1 : azG n 1 =
        (azP4 n 1 / (2 * ((2 * (1 : ℝ) + 8 * n + 9) * (2 * (1 : ℝ) + 8 * n + 11) *
          (2 * (1 : ℝ) + 8 * n + 13)))) *
          (1 / (4 * (n : ℝ) + 9 / 2)) * (1 / 5 : ℝ) / azRhs n := by
      simp [azG]
    have hF0 : azF n 0 = 1 / azRhs n := by simp [azF, azTerm]
    have hF1 : azF (n + 1) 0 = 1 / azRhs (n + 1) := by simp [azF, azTerm]
    rw [hF1, hF0, hG1, hG0, azRhs_succ, sub_zero]
    have h1 : (8 * (n : ℝ) + 9) ≠ 0 := by positivity
    have h2 : (8 * (n : ℝ) + 11) ≠ 0 := by positivity
    have h3 : (8 * (n : ℝ) + 13) ≠ 0 := by positivity
    have h4 : (8 * (n : ℝ) + 15) ≠ 0 := by positivity
    have h5 : (5 * (n : ℝ) + 6) ≠ 0 := by positivity
    have h6 : (5 * (n : ℝ) + 9) ≠ 0 := by positivity
    have h7 : (10 * (n : ℝ) + 13) ≠ 0 := by positivity
    have h8 : (10 * (n : ℝ) + 17) ≠ 0 := by positivity
    have h9 : (4 * (n : ℝ) + 9 / 2) ≠ 0 := by positivity
    have h10 : (2 * (1 : ℝ) + 8 * n + 9) ≠ 0 := by positivity
    have h11 : (2 * (1 : ℝ) + 8 * n + 11) ≠ 0 := by positivity
    have h12 : (2 * (1 : ℝ) + 8 * n + 13) ≠ 0 := by positivity
    dsimp [azP4]
    field_simp [hR_ne, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    have hm_le : m ≤ n := Nat.succ_le_succ_iff.mp hk_le
    let nr : ℝ := n
    let kr : ℝ := (m + 1 : ℕ)
    let B : ℝ :=
      (ascPochhammer ℝ m).eval (-nr) * (ascPochhammer ℝ m).eval (-nr - 1 / 2) *
          (1 / 5 : ℝ) ^ (m + 1) /
        ((ascPochhammer ℝ (m + 1)).eval (4 * nr + 9 / 2) * (m ! : ℝ) * azRhs n)
    have h_cm : (ascPochhammer ℝ (m + 1)).eval (4 * nr + 9 / 2) ≠ 0 :=
      (ascPochhammer_pos (m + 1) (4 * nr + 9 / 2) (by positivity)).ne'
    have h_cm1 : (ascPochhammer ℝ (m + 1)).eval (4 * ((n + 1 : ℕ) : ℝ) + 9 / 2) ≠ 0 :=
      (ascPochhammer_pos (m + 1) (4 * ((n + 1 : ℕ) : ℝ) + 9 / 2) (by positivity)).ne'
    have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hkr_ne : kr ≠ 0 := by dsimp [kr]; positivity
    have hshift :
        (4 * nr + 9 / 2) * (4 * nr + 11 / 2) * (4 * nr + 13 / 2) * (4 * nr + 15 / 2) *
            (ascPochhammer ℝ (m + 1)).eval (4 * ((n + 1 : ℕ) : ℝ) + 9 / 2) =
          (ascPochhammer ℝ (m + 1)).eval (4 * nr + 9 / 2) *
            (((2 * kr + 8 * nr + 9) / 2) * ((2 * kr + 8 * nr + 11) / 2) *
              ((2 * kr + 8 * nr + 13) / 2) * ((2 * kr + 8 * nr + 15) / 2)) := by
      have h4 := ascPochhammer_eval_add_four_mul (m + 1) (4 * nr + 9 / 2)
      rw [show (4 * nr + 9 / 2) + 4 = 4 * ((n + 1 : ℕ) : ℝ) + 9 / 2 by
            dsimp [nr]; push_cast; ring,
        show (4 * nr + 9 / 2) + 1 = 4 * nr + 11 / 2 by ring,
        show (4 * nr + 9 / 2) + 2 = 4 * nr + 13 / 2 by ring,
        show (4 * nr + 9 / 2) + 3 = 4 * nr + 15 / 2 by ring,
        show 4 * nr + 9 / 2 + ((m + 1 : ℕ) : ℝ) = (2 * kr + 8 * nr + 9) / 2 by
          dsimp [kr]; ring,
        show (2 * kr + 8 * nr + 9) / 2 + 1 = (2 * kr + 8 * nr + 11) / 2 by ring,
        show (2 * kr + 8 * nr + 9) / 2 + 2 = (2 * kr + 8 * nr + 13) / 2 by ring,
        show (2 * kr + 8 * nr + 9) / 2 + 3 = (2 * kr + 8 * nr + 15) / 2 by ring] at h4
      exact h4
    have h_a_succ :
        (ascPochhammer ℝ (m + 1)).eval (-((n + 1 : ℕ) : ℝ)) =
          (-nr - 1) * (ascPochhammer ℝ m).eval (-nr) := by
      rw [ascPochhammer_eval_succ_left_real,
        show -((n + 1 : ℕ) : ℝ) = -nr - 1 by dsimp [nr]; push_cast; ring,
        show -nr - 1 + 1 = -nr by ring]
    have h_b_succ :
        (ascPochhammer ℝ (m + 1)).eval (-((n + 1 : ℕ) : ℝ) - 1 / 2) =
          (-nr - 3 / 2) * (ascPochhammer ℝ m).eval (-nr - 1 / 2) := by
      rw [ascPochhammer_eval_succ_left_real,
        show -((n + 1 : ℕ) : ℝ) - 1 / 2 = -nr - 3 / 2 by dsimp [nr]; push_cast; ring,
        show -nr - 3 / 2 + 1 = -nr - 1 / 2 by ring]
    have hF_cur :
        azF n (m + 1) = ((-nr + kr - 1) * (-nr + kr - 3 / 2) / kr) * B := by
      dsimp [azF, azTerm, B, nr, kr]
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
        show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
      field_simp [h_cm, hm_fac, hR_ne]
      ring
    have hF_nxt :
        azF (n + 1) (m + 1) =
          (25 * (nr + 1) * (2 * nr + 3) * (5 * nr + 6) * (5 * nr + 9) *
              (10 * nr + 13) * (10 * nr + 17) /
            (32 * kr * (2 * kr + 8 * nr + 9) * (2 * kr + 8 * nr + 11) *
              (2 * kr + 8 * nr + 13) * (2 * kr + 8 * nr + 15))) * B := by
      dsimp [azF, azTerm, B, nr, kr]
      rw [h_a_succ, h_b_succ, azRhs_succ, Nat.factorial_succ, Nat.cast_mul]
      have h1 : (8 * (n : ℝ) + 9) ≠ 0 := by positivity
      have h2 : (8 * (n : ℝ) + 11) ≠ 0 := by positivity
      have h3 : (8 * (n : ℝ) + 13) ≠ 0 := by positivity
      have h4 : (8 * (n : ℝ) + 15) ≠ 0 := by positivity
      have h5 : (5 * (n : ℝ) + 6) ≠ 0 := by positivity
      have h6 : (5 * (n : ℝ) + 9) ≠ 0 := by positivity
      have h7 : (10 * (n : ℝ) + 13) ≠ 0 := by positivity
      have h8 : (10 * (n : ℝ) + 17) ≠ 0 := by positivity
      have hd1 : (2 * ((m + 1 : ℕ) : ℝ) + 8 * (n : ℝ) + 9) ≠ 0 := by positivity
      have hd2 : (2 * ((m + 1 : ℕ) : ℝ) + 8 * (n : ℝ) + 11) ≠ 0 := by positivity
      have hd3 : (2 * ((m + 1 : ℕ) : ℝ) + 8 * (n : ℝ) + 13) ≠ 0 := by positivity
      have hd4 : (2 * ((m + 1 : ℕ) : ℝ) + 8 * (n : ℝ) + 15) ≠ 0 := by positivity
      have hkm : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      dsimp only [nr, kr] at hshift ⊢
      set P0 := (ascPochhammer ℝ (m + 1)).eval (4 * (n : ℝ) + 9 / 2)
      set P1 := (ascPochhammer ℝ (m + 1)).eval (4 * ((n + 1 : ℕ) : ℝ) + 9 / 2)
      have hP0 : P0 ≠ 0 := h_cm
      have hP1 : P1 ≠ 0 := h_cm1
      have hP_rel :
          P1 * ((8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 11) *
            (8 * (n : ℝ) + 13) * (8 * (n : ℝ) + 15)) =
          P0 * ((2 * ((m + 1 : ℕ) : ℝ) + 8 * (n : ℝ) + 9) *
            (2 * ((m + 1 : ℕ) : ℝ) + 8 * (n : ℝ) + 11) *
            (2 * ((m + 1 : ℕ) : ℝ) + 8 * (n : ℝ) + 13) *
            (2 * ((m + 1 : ℕ) : ℝ) + 8 * (n : ℝ) + 15)) := by
        linear_combination 16 * hshift
      have hmul :
          ((-n - 1 : ℝ) * (-n - 3 / 2) * (1 / 5 : ℝ) ^ (m + 1)) /
              (P1 * (((m + 1 : ℕ) : ℝ) * (m ! : ℝ)) *
                (azRhs n * (16 * (8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 11) *
                  (8 * (n : ℝ) + 13) * (8 * (n : ℝ) + 15) /
                  (25 * (5 * (n : ℝ) + 6) * (5 * (n : ℝ) + 9) *
                    (10 * (n : ℝ) + 13) * (10 * (n : ℝ) + 17))))) =
            (25 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 3) * (5 * (n : ℝ) + 6) *
                (5 * (n : ℝ) + 9) * (10 * (n : ℝ) + 13) * (10 * (n : ℝ) + 17) /
              (32 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 8 * (n : ℝ) + 9) *
                (2 * ((m + 1 : ℕ) : ℝ) + 8 * (n : ℝ) + 11) *
                (2 * ((m + 1 : ℕ) : ℝ) + 8 * (n : ℝ) + 13) *
                (2 * ((m + 1 : ℕ) : ℝ) + 8 * (n : ℝ) + 15))) *
              ((1 / 5 : ℝ) ^ (m + 1) / (P0 * (m ! : ℝ) * azRhs n)) := by
        calc ((-n - 1 : ℝ) * (-n - 3 / 2) * (1 / 5 : ℝ) ^ (m + 1)) /
                (P1 * (((m + 1 : ℕ) : ℝ) * (m ! : ℝ)) *
                  (azRhs n * (16 * (8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 11) *
                    (8 * (n : ℝ) + 13) * (8 * (n : ℝ) + 15) /
                    (25 * (5 * (n : ℝ) + 6) * (5 * (n : ℝ) + 9) *
                      (10 * (n : ℝ) + 13) * (10 * (n : ℝ) + 17)))))
            = (25 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 3) * (5 * (n : ℝ) + 6) *
                (5 * (n : ℝ) + 9) * (10 * (n : ℝ) + 13) * (10 * (n : ℝ) + 17) *
                (1 / 5 : ℝ) ^ (m + 1)) /
              (32 * ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) * azRhs n *
                (P1 * ((8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 11) *
                  (8 * (n : ℝ) + 13) * (8 * (n : ℝ) + 15)))) := by
                rw [hkm]
                field_simp [hP1, hm_fac, hR_ne, h1, h2, h3, h4, h5, h6, h7, h8]
                ring
          _ = (25 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 3) * (5 * (n : ℝ) + 6) *
                (5 * (n : ℝ) + 9) * (10 * (n : ℝ) + 13) * (10 * (n : ℝ) + 17) *
                (1 / 5 : ℝ) ^ (m + 1)) /
              (32 * ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) * azRhs n *
                (P0 * ((2 * ((m + 1 : ℕ) : ℝ) + 8 * (n : ℝ) + 9) *
                  (2 * ((m + 1 : ℕ) : ℝ) + 8 * (n : ℝ) + 11) *
                  (2 * ((m + 1 : ℕ) : ℝ) + 8 * (n : ℝ) + 13) *
                  (2 * ((m + 1 : ℕ) : ℝ) + 8 * (n : ℝ) + 15)))) := by
                rw [hP_rel]
          _ = _ := by
                rw [hkm]
                field_simp [hP0, hm_fac, hR_ne, hd1, hd2, hd3, hd4]
      calc ((-n - 1 : ℝ) * (ascPochhammer ℝ m).eval (-(n : ℝ)) *
              ((-n - 3 / 2 : ℝ) * (ascPochhammer ℝ m).eval (-(n : ℝ) - 1 / 2)) /
              (P1 * (((m + 1 : ℕ) : ℝ) * (m ! : ℝ))) *
            (1 / 5 : ℝ) ^ (m + 1)) /
            (azRhs n * (16 * (8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 11) *
              (8 * (n : ℝ) + 13) * (8 * (n : ℝ) + 15) /
              (25 * (5 * (n : ℝ) + 6) * (5 * (n : ℝ) + 9) *
                (10 * (n : ℝ) + 13) * (10 * (n : ℝ) + 17))))
        _ = (ascPochhammer ℝ m).eval (-(n : ℝ)) * (ascPochhammer ℝ m).eval (-(n : ℝ) - 1 / 2) *
              (((-n - 1 : ℝ) * (-n - 3 / 2) * (1 / 5 : ℝ) ^ (m + 1)) /
                (P1 * (((m + 1 : ℕ) : ℝ) * (m ! : ℝ)) *
                  (azRhs n * (16 * (8 * (n : ℝ) + 9) * (8 * (n : ℝ) + 11) *
                    (8 * (n : ℝ) + 13) * (8 * (n : ℝ) + 15) /
                    (25 * (5 * (n : ℝ) + 6) * (5 * (n : ℝ) + 9) *
                      (10 * (n : ℝ) + 13) * (10 * (n : ℝ) + 17)))))) := by
            rw [div_mul_eq_mul_div, div_div]
            ring
        _ = _ := by rw [hmul]; ring
    have hG_cur :
        azG n (m + 1) =
          (azP4 nr kr /
            (2 * ((2 * kr + 8 * nr + 9) * (2 * kr + 8 * nr + 11) *
              (2 * kr + 8 * nr + 13)))) * B := by
      have hnot : ¬(m + 1 = 0 ∨ n + 1 < m + 1) := by omega
      dsimp [azG, B, nr, kr]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      ring
    have hG_nxt :
        azG n (m + 2) =
          (azP4 nr (kr + 1) /
              (2 * ((2 * (kr + 1) + 8 * nr + 9) * (2 * (kr + 1) + 8 * nr + 11) *
                (2 * (kr + 1) + 8 * nr + 13))) *
            ((-nr + kr - 1) * (-nr + kr - 3 / 2)) /
              ((4 * nr + kr + 9 / 2) * kr) * (1 / 5 : ℝ)) * B := by
      rcases lt_or_eq_of_le hm_le with hm_lt | rfl
      · have hnot : ¬(m + 2 = 0 ∨ n + 1 < m + 2) := by omega
        dsimp [azG, B, nr, kr]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, pow_succ,
          ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
          Nat.factorial_succ, Nat.cast_mul]
        have hd1 : (2 * ((m + 2 : ℕ) : ℝ) + 8 * (n : ℝ) + 9) ≠ 0 := by positivity
        have hd2 : (2 * ((m + 2 : ℕ) : ℝ) + 8 * (n : ℝ) + 11) ≠ 0 := by positivity
        have hd3 : (2 * ((m + 2 : ℕ) : ℝ) + 8 * (n : ℝ) + 13) ≠ 0 := by positivity
        have hd4 : 4 * (n : ℝ) + ((m + 1 : ℕ) : ℝ) + 9 / 2 ≠ 0 := by positivity
        rw [show ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring] at hd1 hd2 hd3 ⊢
        rw [show 4 * (n : ℝ) + 9 / 2 + ((m + 1 : ℕ) : ℝ) =
            4 * (n : ℝ) + ((m + 1 : ℕ) : ℝ) + 9 / 2 by ring]
        rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring] at hd1 hd2 hd3 hd4 ⊢
        field_simp [h_cm, hm_fac, hR_ne, hd1, hd2, hd3, hd4]
        ring
      · have hzero : -nr + kr - 1 = 0 := by dsimp [nr, kr]; push_cast; ring
        simp [azG, hzero]
    rw [hF_nxt, hF_cur, hG_nxt, hG_cur, ← sub_mul, ← sub_mul]
    congr 1
    have hnr : 0 ≤ nr := Nat.cast_nonneg n
    have hkr : 0 ≤ kr := Nat.cast_nonneg (m + 1)
    have hd1 : (2 * kr + 8 * nr + 9) ≠ 0 := by positivity
    have hd2 : (2 * kr + 8 * nr + 11) ≠ 0 := by positivity
    have hd3 : (2 * kr + 8 * nr + 13) ≠ 0 := by positivity
    have hd4 : (2 * kr + 8 * nr + 15) ≠ 0 := by positivity
    have hd5 : 4 * nr + kr + 9 / 2 ≠ 0 := by positivity
    have hd21 : (2 * (kr + 1) + 8 * nr + 9) ≠ 0 := by positivity
    have hd22 : (2 * (kr + 1) + 8 * nr + 11) ≠ 0 := by positivity
    have hd23 : (2 * (kr + 1) + 8 * nr + 13) ≠ 0 := by positivity
    dsimp only [azP4]
    field_simp [hkr_ne, hd1, hd2, hd3, hd4, hd5, hd21, hd22, hd23]
    ring

private lemma az_sum_eq_one (n : ℕ) : ∑ k ∈ Finset.range (n + 1), azF n k = 1 := by
  induction n with
  | zero => simp [azF, azTerm, azRhs]
  | succ n ih =>
    have hsum_step :
        ∑ k ∈ Finset.range (n + 2), (azF (n + 1) k - azF n k) =
          ∑ k ∈ Finset.range (n + 2), (azG n (k + 1) - azG n k) :=
      Finset.sum_congr rfl fun k hk ↦ az_wz_step n k hk
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k ↦ azG n k) (n + 2)] at hsum_step
    have hG0 : azG n 0 = 0 := by simp [azG]
    have hGtop : azG n (n + 2) = 0 := by simp [azG]
    have hFtop : azF n (n + 1) = 0 := by
      have hzero : (ascPochhammer ℝ (n + 1)).eval (-(n : ℝ)) = 0 :=
        ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_succ_self n)
      simp [azF, azTerm, hzero]
    rw [hG0, hGtop, sub_zero] at hsum_step
    rw [Finset.sum_range_succ (azF n) (n + 1), hFtop, add_zero, ih] at hsum_step
    linarith

/-- Apagodu–Zeilberger's terminating `z = 1 / 5` hypergeometric identity: for every `n : ℕ`,
`₂F₁(-n, -n - 1 / 2; 4n + 9 / 2; 1 / 5)` equals `(16384 / 15625) ^ n` times the Pochhammer ratio
`(9/8)_n (11/8)_n (13/8)_n (15/8)_n / ((6/5)_n (9/5)_n (13/10)_n (17/10)_n)`. -/
theorem apagodu_zeilberger_one_fifth (n : ℕ) :
    ₂F₁ (-(n : ℝ)) (-(n : ℝ) - 1 / 2) (4 * (n : ℝ) + 9 / 2) (1 / 5 : ℝ) =
      (16384 / 15625 : ℝ) ^ n *
        (((ascPochhammer ℝ n).eval (9 / 8) * (ascPochhammer ℝ n).eval (11 / 8) *
            (ascPochhammer ℝ n).eval (13 / 8) * (ascPochhammer ℝ n).eval (15 / 8)) /
          ((ascPochhammer ℝ n).eval (6 / 5) * (ascPochhammer ℝ n).eval (9 / 5) *
            (ascPochhammer ℝ n).eval (13 / 10) * (ascPochhammer ℝ n).eval (17 / 10))) := by
  have hsum := hasSum_ordinaryHypergeometric (-(n : ℝ)) (-(n : ℝ) - 1 / 2)
    (4 * (n : ℝ) + 9 / 2) (z := (1 / 5 : ℝ)) (by norm_num)
  have hfin :
      ₂F₁ (-(n : ℝ)) (-(n : ℝ) - 1 / 2) (4 * (n : ℝ) + 9 / 2) (1 / 5 : ℝ) =
        ∑ k ∈ Finset.range (n + 1), azTerm n k := by
    rw [← hsum.tsum_eq, tsum_eq_sum (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [azTerm, ordinaryHypergeometricCoefficient, div_eq_mul_inv, mul_inv]
      ring
    · intro k hk
      have hlt : n < k := by rw [Finset.mem_range, not_lt] at hk; omega
      simp [ordinaryHypergeometricCoefficient, ascPochhammer_eval_neg_natCast_of_lt hlt]
  have hterm_eq : ∀ k : ℕ, azTerm n k = azF n k * azRhs n := fun k ↦ by
    dsimp [azF]; exact (div_mul_cancel₀ _ (azRhs_pos n).ne').symm
  rw [hfin]
  simp_rw [hterm_eq]
  rw [← Finset.sum_mul, az_sum_eq_one, one_mul]
  rfl

end Papers.arxiv_2604_04799

end
