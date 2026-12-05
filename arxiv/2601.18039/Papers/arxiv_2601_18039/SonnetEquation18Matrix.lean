module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Koshevoy, Vadim Schechtman, Alexander
   Varchenko, "Quaternities, correspondences, and tetrahedron equations (Summa tetralogiae)",
   arXiv:2601.18039, https://arxiv.org/abs/2601.18039. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18039.Combinatorics
public import Papers.arxiv_2601_18039.MatrixEmbed
public import Papers.arxiv_2601_18039.RationalCorrespondences

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Matrix Invariance and Closed Parametrization for the 18-Coordinate Sonnet (§6.7)

This module formalizes the $4 \times 4$ matrix evolution invariance and explicit rational
parametrization formulas for Section 6.7 (`\label{tetr-eq-diagram}`--`\label{tetr-eq-corresp}`) of
the paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `cPlus18Open` (`L(3) R(1) R(3) L(5) L(2) R(3) R(1)`) and `cMinus18Open`
   (`R(4) R(2) L(1) L(4) R(2) R(4) L(3)`) preserve the 6-factor $4 \times 4$ matrix product
   `evalMatWord6` (`cPlus18Open_matrix_invariant`, `cMinus18Open_matrix_invariant`).
2. Sequential evaluations `upper18` and `lower18` agree with closed rational formulas
   `upper18Closed` and `lower18Closed` on generic tuples (`upper18_eq_closed`,
   `lower18_eq_closed`).

## Main declarations

* `Papers.arxiv_2601_18039.evalMatWord6`, `cPlus18Open`, `cMinus18Open`,
  `cPlus18Open_matrix_invariant`, `cMinus18Open_matrix_invariant`.
* `Papers.arxiv_2601_18039.sonnetP1`--`sonnetP5`, `upper18`, `lower18`, `upper18Closed`,
  `lower18Closed`, `upper18Dom`, `lower18Dom`, `upper18_eq_closed`, `lower18_eq_closed`.

## Source correspondence

* Section 6.7 (`bz-wronskians6.tex:1099-1172`): `evalMatWord6`, `cPlus18Open`, `cMinus18Open`,
  `cPlus18Open_matrix_invariant`, `cMinus18Open_matrix_invariant`, `upper18`, `lower18`.

## Formalization Notes

* None in §6.7 (`L1099–1172`).
-/

@[expose] public section

namespace Papers.arxiv_2601_18039

open Matrix

/-! ### 1. Matrix Evolution Invariance Along the Sonnet Diagram -/

section MatrixInvariant

private def embed3Mat4 {R : Type*} [Zero R] [One R] (k : Fin 2)
    (M : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun r c ↦
    if _ : k.val ≤ r.val ∧ r.val < k.val + 3 then
      if _ : k.val ≤ c.val ∧ c.val < k.val + 3 then
        M ⟨r.val - k.val, by omega⟩ ⟨c.val - k.val, by omega⟩
      else 0
    else if r = c then 1 else 0

private lemma embed3Mat4_mul {R : Type*} [CommRing R] (k : Fin 2)
    (M N : Matrix (Fin 3) (Fin 3) R) :
    embed3Mat4 k (M * N) = embed3Mat4 k M * embed3Mat4 k N := by
  ext r c
  fin_cases k <;> fin_cases r <;> fin_cases c <;>
    simp [embed3Mat4, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four]

private lemma embed3Mat4_phiEmbed_zero {R : Type*} [CommRing R] (k : Fin 2)
    (A : Matrix (Fin 2) (Fin 2) R) :
    embed3Mat4 k (phiEmbed 3 0 A) = phiEmbed 4 ⟨k.val, by omega⟩ A := by
  ext r c
  fin_cases k <;> fin_cases r <;> fin_cases c <;> simp [embed3Mat4, phiEmbed_def]

private lemma embed3Mat4_phiEmbed_one {R : Type*} [CommRing R] (k : Fin 2)
    (A : Matrix (Fin 2) (Fin 2) R) :
    embed3Mat4 k (phiEmbed 3 1 A) = phiEmbed 4 ⟨k.val + 1, by omega⟩ A := by
  ext r c
  fin_cases k <;> fin_cases r <;> fin_cases c <;> simp [embed3Mat4, phiEmbed_def]

/-- Product of six embedded $2 \times 2$ blocks `matABC` along a $6$-letter word in `Fin 3`. -/
def evalMatWord6 {R : Type*} [CommRing R] (w : Fin 6 → Fin 3) (x : Fin 18 → R) :
    Matrix (Fin 4) (Fin 4) R :=
  (List.ofFn fun t : Fin 6 ↦ phiEmbed 4 (w t) (matABC (x ⟨3 * t.val, by omega⟩)
    (x ⟨3 * t.val + 1, by omega⟩) (x ⟨3 * t.val + 2, by omega⟩))).prod

private lemma evalMatWord6_eq_mul {R : Type*} [CommRing R] (w : Fin 6 → Fin 3) (x : Fin 18 → R) :
    evalMatWord6 w x =
      phiEmbed 4 (w 0) (matABC (x 0) (x 1) (x 2)) *
      phiEmbed 4 (w 1) (matABC (x 3) (x 4) (x 5)) *
      phiEmbed 4 (w 2) (matABC (x 6) (x 7) (x 8)) *
      phiEmbed 4 (w 3) (matABC (x 9) (x 10) (x 11)) *
      phiEmbed 4 (w 4) (matABC (x 12) (x 13) (x 14)) *
      phiEmbed 4 (w 5) (matABC (x 15) (x 16) (x 17)) := by
  dsimp only [evalMatWord6]
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  rfl

private lemma evalMatWord6_vec_eq_mul {R : Type*} [CommRing R]
    (w0 w1 w2 w3 w4 w5 : Fin 3) (x : Fin 18 → R) :
    evalMatWord6 ![w0, w1, w2, w3, w4, w5] x =
      phiEmbed 4 w0 (matABC (x 0) (x 1) (x 2)) *
      phiEmbed 4 w1 (matABC (x 3) (x 4) (x 5)) *
      phiEmbed 4 w2 (matABC (x 6) (x 7) (x 8)) *
      phiEmbed 4 w3 (matABC (x 9) (x 10) (x 11)) *
      phiEmbed 4 w4 (matABC (x 12) (x 13) (x 14)) *
      phiEmbed 4 w5 (matABC (x 15) (x 16) (x 17)) := by
  rw [evalMatWord6_eq_mul]; rfl

private lemma triple_R6_embed4 {K : Type*} [Field K] (j : Fin 2) {a b : Fin 9 → K}
    (h : (a, b) ∈ R6 K) :
    phiEmbed 4 ⟨j.val, by omega⟩ (matABC (a 0) (a 1) (a 2)) *
        phiEmbed 4 ⟨j.val + 1, by omega⟩ (matABC (a 3) (a 4) (a 5)) *
        phiEmbed 4 ⟨j.val, by omega⟩ (matABC (a 6) (a 7) (a 8)) =
      phiEmbed 4 ⟨j.val + 1, by omega⟩ (matABC (b 0) (b 1) (b 2)) *
        phiEmbed 4 ⟨j.val, by omega⟩ (matABC (b 3) (b 4) (b 5)) *
        phiEmbed 4 ⟨j.val + 1, by omega⟩ (matABC (b 6) (b 7) (b 8)) := by
  have h3 : phiEmbed 3 0 (matABC (a 0) (a 1) (a 2)) *
      phiEmbed 3 1 (matABC (a 3) (a 4) (a 5)) *
      phiEmbed 3 0 (matABC (a 6) (a 7) (a 8)) =
    phiEmbed 3 1 (matABC (b 0) (b 1) (b 2)) *
      phiEmbed 3 0 (matABC (b 3) (b 4) (b 5)) *
      phiEmbed 3 1 (matABC (b 6) (b 7) (b 8)) := h
  have h4 := congrArg (embed3Mat4 j) h3
  simpa only [embed3Mat4_mul, embed3Mat4_phiEmbed_zero, embed3Mat4_phiEmbed_one] using h4

private lemma triple_R6_embed4_0 {K : Type*} [Field K] {a b : Fin 9 → K}
    (h : (a, b) ∈ R6 K) :
    phiEmbed 4 0 (matABC (a 0) (a 1) (a 2)) *
        phiEmbed 4 1 (matABC (a 3) (a 4) (a 5)) *
        phiEmbed 4 0 (matABC (a 6) (a 7) (a 8)) =
      phiEmbed 4 1 (matABC (b 0) (b 1) (b 2)) *
        phiEmbed 4 0 (matABC (b 3) (b 4) (b 5)) *
        phiEmbed 4 1 (matABC (b 6) (b 7) (b 8)) :=
  triple_R6_embed4 0 h

private lemma triple_R6_embed4_1 {K : Type*} [Field K] {a b : Fin 9 → K}
    (h : (a, b) ∈ R6 K) :
    phiEmbed 4 1 (matABC (a 0) (a 1) (a 2)) *
        phiEmbed 4 2 (matABC (a 3) (a 4) (a 5)) *
        phiEmbed 4 1 (matABC (a 6) (a 7) (a 8)) =
      phiEmbed 4 2 (matABC (b 0) (b 1) (b 2)) *
        phiEmbed 4 1 (matABC (b 3) (b 4) (b 5)) *
        phiEmbed 4 2 (matABC (b 6) (b 7) (b 8)) :=
  triple_R6_embed4 1 h

/-- Upper path correspondence
$C_+ = \mathbf{L}(3)\mathbf{R}(1)\mathbf{R}(3)\mathbf{L}(5)\mathbf{L}(2)\mathbf{R}(3)\mathbf{R}(1)$
on generic nonzero open cells (`L1122`). -/
def cPlus18Open (K : Type*) [Field K] : Set ((Fin 18 → K) × (Fin 18 → K)) :=
  corrComp (bL18 K 2)
    (corrComp (bR18Open K 0)
      (corrComp (bR18Open K 2)
        (corrComp (bL5L2 K)
          (corrComp (bR18Open K 2) (bR18Open K 0)))))

/-- Lower path correspondence
$C_- = \mathbf{R}(4)\mathbf{R}(2)\mathbf{L}(1)\mathbf{L}(4)\mathbf{R}(2)\mathbf{R}(4)\mathbf{L}(3)$
on generic nonzero open cells (`L1122`). -/
def cMinus18Open (K : Type*) [Field K] : Set ((Fin 18 → K) × (Fin 18 → K)) :=
  corrComp (bR18Open K 3)
    (corrComp (bR18Open K 1)
      (corrComp (corrComp (bL18 K 0) (bL18 K 3))
        (corrComp (bR18Open K 1)
          (corrComp (bR18Open K 3) (bL18 K 2)))))

private lemma bR18_triple_eq {K : Type*} [Field K] (k : Fin 4) (j : Fin 2)
    {x y : Fin 18 → K} (h : (x, y) ∈ bR18 K k)
    (i0 i1 i2 i3 i4 i5 i6 i7 i8 : Fin 18) (w0 w1 : Fin 3)
    (hw0 : w0.val = j.val := by decide) (hw1 : w1.val = j.val + 1 := by decide)
    (h0 : i0.val = 3 * k.val := by decide) (h1 : i1.val = 3 * k.val + 1 := by decide)
    (h2 : i2.val = 3 * k.val + 2 := by decide) (h3 : i3.val = 3 * k.val + 3 := by decide)
    (h4 : i4.val = 3 * k.val + 4 := by decide) (h5 : i5.val = 3 * k.val + 5 := by decide)
    (h6 : i6.val = 3 * k.val + 6 := by decide) (h7 : i7.val = 3 * k.val + 7 := by decide)
    (h8 : i8.val = 3 * k.val + 8 := by decide) :
    phiEmbed 4 w0 (matABC (x i0) (x i1) (x i2)) *
        phiEmbed 4 w1 (matABC (x i3) (x i4) (x i5)) *
        phiEmbed 4 w0 (matABC (x i6) (x i7) (x i8)) =
      phiEmbed 4 w1 (matABC (y i0) (y i1) (y i2)) *
        phiEmbed 4 w0 (matABC (y i3) (y i4) (y i5)) *
        phiEmbed 4 w1 (matABC (y i6) (y i7) (y i8)) := by
  have ew0 : w0 = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := Fin.ext hw0
  have ew1 : w1 = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := Fin.ext hw1
  have ex0 : x i0 = slice9 k x 0 := congrArg x (Fin.ext (by simpa using h0))
  have ex1 : x i1 = slice9 k x 1 := congrArg x (Fin.ext (by simpa using h1))
  have ex2 : x i2 = slice9 k x 2 := congrArg x (Fin.ext (by simpa using h2))
  have ex3 : x i3 = slice9 k x 3 := congrArg x (Fin.ext (by simpa using h3))
  have ex4 : x i4 = slice9 k x 4 := congrArg x (Fin.ext (by simpa using h4))
  have ex5 : x i5 = slice9 k x 5 := congrArg x (Fin.ext (by simpa using h5))
  have ex6 : x i6 = slice9 k x 6 := congrArg x (Fin.ext (by simpa using h6))
  have ex7 : x i7 = slice9 k x 7 := congrArg x (Fin.ext (by simpa using h7))
  have ex8 : x i8 = slice9 k x 8 := congrArg x (Fin.ext (by simpa using h8))
  have ey0 : y i0 = slice9 k y 0 := congrArg y (Fin.ext (by simpa using h0))
  have ey1 : y i1 = slice9 k y 1 := congrArg y (Fin.ext (by simpa using h1))
  have ey2 : y i2 = slice9 k y 2 := congrArg y (Fin.ext (by simpa using h2))
  have ey3 : y i3 = slice9 k y 3 := congrArg y (Fin.ext (by simpa using h3))
  have ey4 : y i4 = slice9 k y 4 := congrArg y (Fin.ext (by simpa using h4))
  have ey5 : y i5 = slice9 k y 5 := congrArg y (Fin.ext (by simpa using h5))
  have ey6 : y i6 = slice9 k y 6 := congrArg y (Fin.ext (by simpa using h6))
  have ey7 : y i7 = slice9 k y 7 := congrArg y (Fin.ext (by simpa using h7))
  have ey8 : y i8 = slice9 k y 8 := congrArg y (Fin.ext (by simpa using h8))
  rw [ew0, ew1, ex0, ex1, ex2, ex3, ex4, ex5, ex6, ex7, ex8,
    ey0, ey1, ey2, ey3, ey4, ey5, ey6, ey7, ey8]
  exact triple_R6_embed4 j h.1

private lemma bR18_block_eq {K : Type*} [Field K] {k : Fin 4} {x y : Fin 18 → K}
    (h : (x, y) ∈ bR18 K k) (i0 i1 i2 : Fin 18)
    (h0 : i0.val < 3 * k.val ∨ 3 * k.val + 9 ≤ i0.val := by decide)
    (h1 : i1.val < 3 * k.val ∨ 3 * k.val + 9 ≤ i1.val := by decide)
    (h2 : i2.val < 3 * k.val ∨ 3 * k.val + 9 ≤ i2.val := by decide) (w : Fin 3) :
    phiEmbed 4 w (matABC (x i0) (x i1) (x i2)) =
      phiEmbed 4 w (matABC (y i0) (y i1) (y i2)) := by
  have e0 : x i0 = y i0 := h.2 i0 h0
  have e1 : x i1 = y i1 := h.2 i1 h1
  have e2 : x i2 = y i2 := h.2 i2 h2
  rw [e0, e1, e2]

private lemma mul_three_eq_right {M : Type*} [Semigroup M] {a b c d e f : M}
    (h : a * b * c = d * e * f) (z : M) :
    a * (b * (c * z)) = d * (e * (f * z)) := by
  calc a * (b * (c * z)) = (a * b * c) * z := by simp only [mul_assoc]
    _ = (d * e * f) * z := by rw [h]
    _ = d * (e * (f * z)) := by simp only [mul_assoc]

private lemma evalMatWord6_R0 {K : Type*} [Field K] {x y : Fin 18 → K} (h : (x, y) ∈ bR18 K 0)
    (w3 w4 w5 : Fin 3) :
    evalMatWord6 ![0, 1, 0, w3, w4, w5] x = evalMatWord6 ![1, 0, 1, w3, w4, w5] y := by
  rw [evalMatWord6_vec_eq_mul, evalMatWord6_vec_eq_mul,
    ← bR18_block_eq h 9 10 11 (w := w3), ← bR18_block_eq h 12 13 14 (w := w4),
    ← bR18_block_eq h 15 16 17 (w := w5)]
  congr 1; congr 1; congr 1
  exact bR18_triple_eq 0 0 h 0 1 2 3 4 5 6 7 8 0 1

private lemma evalMatWord6_R0_121 {K : Type*} [Field K] {x y : Fin 18 → K} (h : (x, y) ∈ bR18 K 0)
    (w3 w4 w5 : Fin 3) :
    evalMatWord6 ![1, 2, 1, w3, w4, w5] x = evalMatWord6 ![2, 1, 2, w3, w4, w5] y := by
  rw [evalMatWord6_vec_eq_mul, evalMatWord6_vec_eq_mul,
    ← bR18_block_eq h 9 10 11 (w := w3), ← bR18_block_eq h 12 13 14 (w := w4),
    ← bR18_block_eq h 15 16 17 (w := w5)]
  congr 1; congr 1; congr 1
  exact bR18_triple_eq 0 1 h 0 1 2 3 4 5 6 7 8 1 2

private lemma evalMatWord6_R1_121 {K : Type*} [Field K] {x y : Fin 18 → K} (h : (x, y) ∈ bR18 K 1)
    (w0 w4 w5 : Fin 3) :
    evalMatWord6 ![w0, 1, 2, 1, w4, w5] x = evalMatWord6 ![w0, 2, 1, 2, w4, w5] y := by
  rw [evalMatWord6_vec_eq_mul, evalMatWord6_vec_eq_mul,
    ← bR18_block_eq h 0 1 2 (w := w0), ← bR18_block_eq h 12 13 14 (w := w4),
    ← bR18_block_eq h 15 16 17 (w := w5)]
  simp only [mul_assoc]
  congr 1
  exact mul_three_eq_right (bR18_triple_eq 1 1 h 3 4 5 6 7 8 9 10 11 1 2) _

private lemma evalMatWord6_R1_010 {K : Type*} [Field K] {x y : Fin 18 → K} (h : (x, y) ∈ bR18 K 1)
    (w0 w4 w5 : Fin 3) :
    evalMatWord6 ![w0, 0, 1, 0, w4, w5] x = evalMatWord6 ![w0, 1, 0, 1, w4, w5] y := by
  rw [evalMatWord6_vec_eq_mul, evalMatWord6_vec_eq_mul,
    ← bR18_block_eq h 0 1 2 (w := w0), ← bR18_block_eq h 12 13 14 (w := w4),
    ← bR18_block_eq h 15 16 17 (w := w5)]
  simp only [mul_assoc]
  congr 1
  exact mul_three_eq_right (bR18_triple_eq 1 0 h 3 4 5 6 7 8 9 10 11 0 1) _

private lemma evalMatWord6_R2_121 {K : Type*} [Field K] {x y : Fin 18 → K} (h : (x, y) ∈ bR18 K 2)
    (w0 w1 w5 : Fin 3) :
    evalMatWord6 ![w0, w1, 1, 2, 1, w5] x = evalMatWord6 ![w0, w1, 2, 1, 2, w5] y := by
  rw [evalMatWord6_vec_eq_mul, evalMatWord6_vec_eq_mul,
    ← bR18_block_eq h 0 1 2 (w := w0), ← bR18_block_eq h 3 4 5 (w := w1),
    ← bR18_block_eq h 15 16 17 (w := w5)]
  simp only [mul_assoc]
  congr 1; congr 1
  exact mul_three_eq_right (bR18_triple_eq 2 1 h 6 7 8 9 10 11 12 13 14 1 2) _

private lemma evalMatWord6_R2_010 {K : Type*} [Field K] {x y : Fin 18 → K} (h : (x, y) ∈ bR18 K 2)
    (w0 w1 w5 : Fin 3) :
    evalMatWord6 ![w0, w1, 0, 1, 0, w5] x = evalMatWord6 ![w0, w1, 1, 0, 1, w5] y := by
  rw [evalMatWord6_vec_eq_mul, evalMatWord6_vec_eq_mul,
    ← bR18_block_eq h 0 1 2 (w := w0), ← bR18_block_eq h 3 4 5 (w := w1),
    ← bR18_block_eq h 15 16 17 (w := w5)]
  simp only [mul_assoc]
  congr 1; congr 1
  exact mul_three_eq_right (bR18_triple_eq 2 0 h 6 7 8 9 10 11 12 13 14 0 1) _

private lemma evalMatWord6_R3_010 {K : Type*} [Field K] {x y : Fin 18 → K} (h : (x, y) ∈ bR18 K 3)
    (w0 w1 w2 : Fin 3) :
    evalMatWord6 ![w0, w1, w2, 0, 1, 0] x = evalMatWord6 ![w0, w1, w2, 1, 0, 1] y := by
  rw [evalMatWord6_vec_eq_mul, evalMatWord6_vec_eq_mul,
    ← bR18_block_eq h 0 1 2 (w := w0), ← bR18_block_eq h 3 4 5 (w := w1),
    ← bR18_block_eq h 6 7 8 (w := w2)]
  simp only [mul_assoc]
  congr 1; congr 1; congr 1
  rw [← mul_assoc, ← mul_assoc]
  exact bR18_triple_eq 3 0 h 9 10 11 12 13 14 15 16 17 0 1

private lemma evalMatWord6_R3_121 {K : Type*} [Field K] {x y : Fin 18 → K} (h : (x, y) ∈ bR18 K 3)
    (w0 w1 w2 : Fin 3) :
    evalMatWord6 ![w0, w1, w2, 1, 2, 1] x = evalMatWord6 ![w0, w1, w2, 2, 1, 2] y := by
  rw [evalMatWord6_vec_eq_mul, evalMatWord6_vec_eq_mul,
    ← bR18_block_eq h 0 1 2 (w := w0), ← bR18_block_eq h 3 4 5 (w := w1),
    ← bR18_block_eq h 6 7 8 (w := w2)]
  simp only [mul_assoc]
  congr 1; congr 1; congr 1
  rw [← mul_assoc, ← mul_assoc]
  exact bR18_triple_eq 3 1 h 9 10 11 12 13 14 15 16 17 1 2

theorem swapTriples2_eq_of18 {α : Type*} (x : Fin 18 → α) :
    swapTriples 2 x = of18 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      (x 9) (x 10) (x 11) (x 6) (x 7) (x 8)
      (x 12) (x 13) (x 14) (x 15) (x 16) (x 17) := by
  ext j; fin_cases j <;> rfl

theorem swapTriples14_eq_of18 {α : Type*} (x : Fin 18 → α) :
    swapTriples 4 (swapTriples 1 x) = of18 (x 0) (x 1) (x 2)
      (x 6) (x 7) (x 8) (x 3) (x 4) (x 5)
      (x 9) (x 10) (x 11) (x 15) (x 16) (x 17) (x 12) (x 13) (x 14) := by
  ext j; fin_cases j <;> rfl

theorem swapTriples03_eq_of18 {α : Type*} (x : Fin 18 → α) :
    swapTriples 0 (swapTriples 3 x) = of18 (x 3) (x 4) (x 5) (x 0) (x 1) (x 2)
      (x 6) (x 7) (x 8) (x 12) (x 13) (x 14) (x 9) (x 10) (x 11) (x 15) (x 16) (x 17) := by
  ext j; fin_cases j <;> rfl

private lemma evalMatWord6_swap2 {K : Type*} [Field K] (x : Fin 18 → K)
    (w0 w1 w2 w3 w4 w5 : Fin 3) (hw : w2.val + 2 ≤ w3.val ∨ w3.val + 2 ≤ w2.val) :
    evalMatWord6 ![w0, w1, w2, w3, w4, w5] x =
      evalMatWord6 ![w0, w1, w3, w2, w4, w5] (swapTriples 2 x) := by
  rw [swapTriples2_eq_of18, evalMatWord6_vec_eq_mul, evalMatWord6_vec_eq_mul]
  have hcomm := phiEmbed_comm 4 hw
    (matABC (x 6) (x 7) (x 8)) (matABC (x 9) (x 10) (x 11))
  simp only [of18_0, of18_1, of18_2, of18_3, of18_4, of18_5, of18_6, of18_7, of18_8,
    of18_9, of18_10, of18_11, of18_12, of18_13, of18_14, of18_15, of18_16, of18_17]
  simp only [mul_assoc]
  congr 1; congr 1
  rw [← mul_assoc (phiEmbed 4 w2 _), hcomm]
  simp only [mul_assoc]

private lemma evalMatWord6_swap14 {K : Type*} [Field K] (x : Fin 18 → K)
    (w0 w1 w2 w3 w4 w5 : Fin 3) (h12 : w1.val + 2 ≤ w2.val ∨ w2.val + 2 ≤ w1.val)
    (h45 : w4.val + 2 ≤ w5.val ∨ w5.val + 2 ≤ w4.val) :
    evalMatWord6 ![w0, w1, w2, w3, w4, w5] x =
      evalMatWord6 ![w0, w2, w1, w3, w5, w4] (swapTriples 4 (swapTriples 1 x)) := by
  rw [swapTriples14_eq_of18, evalMatWord6_vec_eq_mul, evalMatWord6_vec_eq_mul]
  have hc1 := phiEmbed_comm 4 h12 (matABC (x 3) (x 4) (x 5)) (matABC (x 6) (x 7) (x 8))
  have hc2 := phiEmbed_comm 4 h45 (matABC (x 12) (x 13) (x 14)) (matABC (x 15) (x 16) (x 17))
  simp only [of18_0, of18_1, of18_2, of18_3, of18_4, of18_5, of18_6, of18_7, of18_8,
    of18_9, of18_10, of18_11, of18_12, of18_13, of18_14, of18_15, of18_16, of18_17]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc (phiEmbed 4 w1 _), hc1, mul_assoc (phiEmbed 4 w2 _)]
  congr 1; congr 1
  rw [hc2]

private lemma evalMatWord6_swap03 {K : Type*} [Field K] (x : Fin 18 → K)
    (w0 w1 w2 w3 w4 w5 : Fin 3) (h01 : w0.val + 2 ≤ w1.val ∨ w1.val + 2 ≤ w0.val)
    (h34 : w3.val + 2 ≤ w4.val ∨ w4.val + 2 ≤ w3.val) :
    evalMatWord6 ![w0, w1, w2, w3, w4, w5] x =
      evalMatWord6 ![w1, w0, w2, w4, w3, w5] (swapTriples 0 (swapTriples 3 x)) := by
  rw [swapTriples03_eq_of18, evalMatWord6_vec_eq_mul, evalMatWord6_vec_eq_mul]
  have hc1 := phiEmbed_comm 4 h01 (matABC (x 0) (x 1) (x 2)) (matABC (x 3) (x 4) (x 5))
  have hc2 := phiEmbed_comm 4 h34 (matABC (x 9) (x 10) (x 11)) (matABC (x 12) (x 13) (x 14))
  simp only [of18_0, of18_1, of18_2, of18_3, of18_4, of18_5, of18_6, of18_7, of18_8,
    of18_9, of18_10, of18_11, of18_12, of18_13, of18_14, of18_15, of18_16, of18_17]
  rw [hc1]
  simp only [mul_assoc]
  congr 1; congr 1; congr 1
  rw [← mul_assoc (phiEmbed 4 w3 _), hc2]
  simp only [mul_assoc]

/-- **Theorem (`§6.7`, diagram invariance, LHS)**: every pair `(x, z) ∈ cPlus18Open K` preserves
the $4 \times 4$ matrix product along `121321` $\to$ `321323`. -/
theorem cPlus18Open_matrix_invariant {K : Type*} [Field K] {x z : Fin 18 → K}
    (h : (x, z) ∈ cPlus18Open K) :
    evalMatWord6 ![0, 1, 0, 2, 1, 0] x = evalMatWord6 ![2, 1, 0, 2, 1, 2] z := by
  rcases h with ⟨x5, ⟨x4, ⟨x3, ⟨x2, ⟨x1, hx1, hx2⟩, hx3⟩, hx4⟩, hx5⟩, hx6⟩
  dsimp only at hx1 hx2 hx3 hx4 hx5 hx6
  have h1 := evalMatWord6_R0 hx1.1 2 1 0
  have h2 := evalMatWord6_R2_121 hx2.1 1 0 0
  have h3 : x3 = swapTriples 4 (swapTriples 1 x2) := by
    rcases hx3 with ⟨y, hy1, hy2⟩
    have hy1' : y = swapTriples 1 x2 := (mem_bL18_iff 1).mp hy1
    have hy2' : x3 = swapTriples 4 y := (mem_bL18_iff 4).mp hy2
    exact hy2'.trans (congrArg (swapTriples 4) hy1')
  have h4 := evalMatWord6_R2_010 hx4.1 1 2 2
  have h5 := evalMatWord6_R0_121 hx5.1 0 1 2
  have hx6' : z = swapTriples 2 x5 := (mem_bL18_iff 2).mp hx6
  calc
    evalMatWord6 ![0, 1, 0, 2, 1, 0] x = evalMatWord6 ![1, 0, 1, 2, 1, 0] x1 := h1
    _ = evalMatWord6 ![1, 0, 2, 1, 2, 0] x2 := h2
    _ = evalMatWord6 ![1, 2, 0, 1, 0, 2] x3 := by
          rw [h3]
          exact evalMatWord6_swap14 x2 1 0 2 1 2 0 (Or.inl (by decide)) (Or.inr (by decide))
    _ = evalMatWord6 ![1, 2, 1, 0, 1, 2] x4 := h4
    _ = evalMatWord6 ![2, 1, 2, 0, 1, 2] x5 := h5
    _ = evalMatWord6 ![2, 1, 0, 2, 1, 2] z := by
          rw [hx6']; exact evalMatWord6_swap2 x5 2 1 2 0 1 2 (Or.inr (by decide))

/-- **Theorem (`§6.7`, diagram invariance, RHS)**: every pair `(x, z) ∈ cMinus18Open K` preserves
the $4 \times 4$ matrix product along `121321` $\to$ `321323`. -/
theorem cMinus18Open_matrix_invariant {K : Type*} [Field K] {x z : Fin 18 → K}
    (h : (x, z) ∈ cMinus18Open K) :
    evalMatWord6 ![0, 1, 0, 2, 1, 0] x = evalMatWord6 ![2, 1, 0, 2, 1, 2] z := by
  rcases h with ⟨x5, ⟨x4, ⟨x3, ⟨x2, ⟨x1, hx1, hx2⟩, hx3⟩, hx4⟩, hx5⟩, hx6⟩
  dsimp only at hx1 hx2 hx3 hx4 hx5 hx6
  have hx1' : x1 = swapTriples 2 x := (mem_bL18_iff 2).mp hx1
  have h1 : evalMatWord6 ![0, 1, 0, 2, 1, 0] x = evalMatWord6 ![0, 1, 2, 0, 1, 0] x1 := by
    rw [hx1']; exact evalMatWord6_swap2 x 0 1 0 2 1 0 (Or.inl (by decide))
  have h2 := evalMatWord6_R3_010 hx2.1 0 1 2
  have h3 := evalMatWord6_R1_121 hx3.1 0 0 1
  have h4 : x4 = swapTriples 0 (swapTriples 3 x3) := by
    rcases hx4 with ⟨y, hy1, hy2⟩
    have hy1' : y = swapTriples 3 x3 := (mem_bL18_iff 3).mp hy1
    have hy2' : x4 = swapTriples 0 y := (mem_bL18_iff 0).mp hy2
    exact hy2'.trans (congrArg (swapTriples 0) hy1')
  have h5 := evalMatWord6_R1_010 hx5.1 2 2 1
  have h6 := evalMatWord6_R3_121 hx6.1 2 1 0
  calc
    evalMatWord6 ![0, 1, 0, 2, 1, 0] x = evalMatWord6 ![0, 1, 2, 0, 1, 0] x1 := h1
    _ = evalMatWord6 ![0, 1, 2, 1, 0, 1] x2 := h2
    _ = evalMatWord6 ![0, 2, 1, 2, 0, 1] x3 := h3
    _ = evalMatWord6 ![2, 0, 1, 0, 2, 1] x4 := by
          rw [h4]
          exact evalMatWord6_swap03 x3 0 2 1 2 0 1 (Or.inl (by decide)) (Or.inr (by decide))
    _ = evalMatWord6 ![2, 1, 0, 1, 2, 1] x5 := h5
    _ = evalMatWord6 ![2, 1, 0, 2, 1, 2] z := h6

end MatrixInvariant

/-! ### 2. Explicit Closed Coordinate Formulas for `upper18` and `lower18` -/

section ClosedParam18

/-- First polynomial invariant $P_1 = a_1 a_3 + a_2 b_1 c_3$ in 18 input coordinates. -/
def sonnetP1 {R : Type*} [Mul R] [Add R] (x : Fin 18 → R) : R :=
  x 0 * x 6 + x 3 * x 1 * x 8

/-- Definitional formula for `sonnetP1`. -/
theorem sonnetP1_def {R : Type*} [Mul R] [Add R] (x : Fin 18 → R) :
    sonnetP1 x = x 0 * x 6 + x 3 * x 1 * x 8 :=
  rfl

/-- Second polynomial invariant $P_2 = a_3 a_6 + a_5 b_3 c_6$ in 18 input coordinates. -/
def sonnetP2 {R : Type*} [Mul R] [Add R] (x : Fin 18 → R) : R :=
  x 6 * x 15 + x 12 * x 7 * x 17

/-- Definitional formula for `sonnetP2`. -/
theorem sonnetP2_def {R : Type*} [Mul R] [Add R] (x : Fin 18 → R) :
    sonnetP2 x = x 6 * x 15 + x 12 * x 7 * x 17 :=
  rfl

/-- Third polynomial invariant $P_3 = a_1 a_5 b_3 + a_4 b_1 b_2 c_5$ in 18 input coordinates. -/
def sonnetP3 {R : Type*} [Mul R] [Add R] (x : Fin 18 → R) : R :=
  x 0 * x 12 * x 7 + x 9 * x 1 * x 4 * x 14

/-- Definitional formula for `sonnetP3`. -/
theorem sonnetP3_def {R : Type*} [Mul R] [Add R] (x : Fin 18 → R) :
    sonnetP3 x = x 0 * x 12 * x 7 + x 9 * x 1 * x 4 * x 14 :=
  rfl

/-- Fourth polynomial invariant $P_4 = a_2 a_6 c_3 + a_4 b_2 c_5 c_6$ in 18 input coordinates. -/
def sonnetP4 {R : Type*} [Mul R] [Add R] (x : Fin 18 → R) : R :=
  x 3 * x 15 * x 8 + x 9 * x 4 * x 14 * x 17

/-- Definitional formula for `sonnetP4`. -/
theorem sonnetP4_def {R : Type*} [Mul R] [Add R] (x : Fin 18 → R) :
    sonnetP4 x = x 3 * x 15 * x 8 + x 9 * x 4 * x 14 * x 17 :=
  rfl

/-- Fifth polynomial invariant $P_5$ in 18 input coordinates. -/
def sonnetP5 {R : Type*} [Mul R] [Add R] (x : Fin 18 → R) : R :=
  x 0 * x 6 * x 15 + x 0 * x 12 * x 7 * x 17 +
    x 3 * x 15 * x 1 * x 8 + x 9 * x 1 * x 4 * x 14 * x 17

/-- Definitional formula for `sonnetP5`. -/
theorem sonnetP5_def {R : Type*} [Mul R] [Add R] (x : Fin 18 → R) :
    sonnetP5 x =
      x 0 * x 6 * x 15 + x 0 * x 12 * x 7 * x 17 +
        x 3 * x 15 * x 1 * x 8 + x 9 * x 1 * x 4 * x 14 * x 17 :=
  rfl

/-- Sequential evaluation of the upper path `L(3) R(1) R(3) L(5) L(2) R(3) R(1)` from input
`x : Fin 18 → K` and 12 fiber parameters `u : Fin 12 → K`. -/
def upper18 {K : Type*} [Field K] (x : Fin 18 → K) (u : Fin 12 → K) : Fin 18 → K :=
  let y1 := r6Step 0 x (u 0) (u 1) (u 2)
  let y2 := r6Step 2 y1 (u 3) (u 4) (u 5)
  let y3 := swapTriples 4 (swapTriples 1 y2)
  let y4 := r6Step 2 y3 (u 6) (u 7) (u 8)
  let y5 := r6Step 0 y4 (u 9) (u 10) (u 11)
  swapTriples 2 y5

/-- Sequential evaluation of the lower path `R(4) R(2) L(1) L(4) R(2) R(4) L(3)` from input
`x : Fin 18 → K` and 12 fiber parameters `v : Fin 12 → K`. -/
def lower18 {K : Type*} [Field K] (x : Fin 18 → K) (v : Fin 12 → K) : Fin 18 → K :=
  let w1 := swapTriples 2 x
  let w2 := r6Step 3 w1 (v 0) (v 1) (v 2)
  let w3 := r6Step 1 w2 (v 3) (v 4) (v 5)
  let w4 := swapTriples 0 (swapTriples 3 w3)
  let w5 := r6Step 1 w4 (v 6) (v 7) (v 8)
  r6Step 3 w5 (v 9) (v 10) (v 11)

/-- Closed rational form of `upper18 x u`. -/
def upper18Closed {K : Type*} [Field K] (x : Fin 18 → K) (u : Fin 12 → K) : Fin 18 → K :=
  of18 (u 9) (u 11) (x 11 * x 14 * x 17 * u 9 / (x 15 * x 5 * x 8))
    (u 0 * u 6 * sonnetP2 x / (x 6 * x 15)) (u 0 * u 8 / u 10)
    (x 5 * x 8 * u 0 * u 6 / (x 6 * x 2 * u 9))
    (sonnetP5 x) (x 16 * sonnetP1 x / u 7) (x 6 * x 15 * x 2 / (u 0 * u 6))
    (u 10) (u 10 * u 2 * u 5 / (u 0 * u 8))
    (x 5 * x 8 * u 0 * u 8 / (x 6 * x 2 * u 11))
    (u 7) (x 0 * x 7 * x 13 * u 7 / (x 16 * u 4 * sonnetP1 x))
    (x 6 * x 16 * x 2 / (u 0 * u 8))
    (u 4) (x 1 * x 4 * x 10 * u 4 / (x 0 * x 7 * x 13))
    (x 7 * x 13 * x 2 / (u 2 * u 5))

/-- Definitional formula for `upper18Closed`. -/
theorem upper18Closed_def {K : Type*} [Field K] (x : Fin 18 → K) (u : Fin 12 → K) :
    upper18Closed x u =
      of18 (u 9) (u 11) (x 11 * x 14 * x 17 * u 9 / (x 15 * x 5 * x 8))
        (u 0 * u 6 * sonnetP2 x / (x 6 * x 15)) (u 0 * u 8 / u 10)
        (x 5 * x 8 * u 0 * u 6 / (x 6 * x 2 * u 9))
        (sonnetP5 x) (x 16 * sonnetP1 x / u 7) (x 6 * x 15 * x 2 / (u 0 * u 6))
        (u 10) (u 10 * u 2 * u 5 / (u 0 * u 8))
        (x 5 * x 8 * u 0 * u 8 / (x 6 * x 2 * u 11))
        (u 7) (x 0 * x 7 * x 13 * u 7 / (x 16 * u 4 * sonnetP1 x))
        (x 6 * x 16 * x 2 / (u 0 * u 8))
        (u 4) (x 1 * x 4 * x 10 * u 4 / (x 0 * x 7 * x 13))
        (x 7 * x 13 * x 2 / (u 2 * u 5)) :=
  rfl

/-- Closed rational form of `lower18 x v`. -/
def lower18Closed {K : Type*} [Field K] (x : Fin 18 → K) (v : Fin 12 → K) : Fin 18 → K :=
  of18 (v 3) (v 5) (x 11 * x 14 * x 17 * v 3 / (x 15 * x 5 * x 8))
    (v 6) (v 8) (x 15 * x 5 * x 8 * v 6 / (x 2 * v 3 * sonnetP2 x))
    (sonnetP5 x) (x 0 * x 6 * x 16 / (v 1 * v 7)) (x 2 * sonnetP2 x / v 6)
    (v 9) (v 11) (x 5 * x 8 * v 8 * v 9 / (x 6 * x 2 * v 5))
    (v 1 * v 7 * sonnetP1 x / (x 0 * x 6))
    (x 7 * x 13 * v 1 * v 7 / (x 6 * x 16 * v 10))
    (x 6 * x 16 * x 2 / (v 8 * v 9))
    (v 10) (x 1 * x 4 * x 10 * v 10 / (x 0 * x 7 * x 13))
    (x 7 * x 13 * x 2 / (v 11 * v 8))

/-- Definitional formula for `lower18Closed`. -/
theorem lower18Closed_def {K : Type*} [Field K] (x : Fin 18 → K) (v : Fin 12 → K) :
    lower18Closed x v =
      of18 (v 3) (v 5) (x 11 * x 14 * x 17 * v 3 / (x 15 * x 5 * x 8))
        (v 6) (v 8) (x 15 * x 5 * x 8 * v 6 / (x 2 * v 3 * sonnetP2 x))
        (sonnetP5 x) (x 0 * x 6 * x 16 / (v 1 * v 7)) (x 2 * sonnetP2 x / v 6)
        (v 9) (v 11) (x 5 * x 8 * v 8 * v 9 / (x 6 * x 2 * v 5))
        (v 1 * v 7 * sonnetP1 x / (x 0 * x 6))
        (x 7 * x 13 * v 1 * v 7 / (x 6 * x 16 * v 10))
        (x 6 * x 16 * x 2 / (v 8 * v 9))
        (v 10) (x 1 * x 4 * x 10 * v 10 / (x 0 * x 7 * x 13))
        (x 7 * x 13 * x 2 / (v 11 * v 8)) :=
  rfl

/-- Open regularity domain in `(Fin 18 → K) × (Fin 12 → K)` for `cPlus18Open`. -/
def upper18Dom (K : Type*) [Field K] : Set ((Fin 18 → K) × (Fin 12 → K)) :=
  {p | (∀ i, p.1 i ≠ 0) ∧ (∀ i, p.2 i ≠ 0) ∧
    sonnetP1 p.1 ≠ 0 ∧ sonnetP2 p.1 ≠ 0 ∧ sonnetP3 p.1 ≠ 0 ∧ sonnetP5 p.1 ≠ 0}

/-- Open regularity domain in `(Fin 18 → K) × (Fin 12 → K)` for `cMinus18Open`. -/
def lower18Dom (K : Type*) [Field K] : Set ((Fin 18 → K) × (Fin 12 → K)) :=
  {p | (∀ i, p.1 i ≠ 0) ∧ (∀ i, p.2 i ≠ 0) ∧
    sonnetP1 p.1 ≠ 0 ∧ sonnetP2 p.1 ≠ 0 ∧ sonnetP4 p.1 ≠ 0 ∧ sonnetP5 p.1 ≠ 0}

theorem of18_eq_of18 {α : Type*}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
     b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 : α}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3)
    (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7)
    (h8 : a8 = b8) (h9 : a9 = b9) (h10 : a10 = b10) (h11 : a11 = b11)
    (h12 : a12 = b12) (h13 : a13 = b13) (h14 : a14 = b14) (h15 : a15 = b15)
    (h16 : a16 = b16) (h17 : a17 = b17) :
    of18 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 =
      of18 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; rfl

theorem r6Step0_eq_of18 {K : Type*} [Field K] (x : Fin 18 → K) (p0 p1 p2 : K) :
    r6Step 0 x p0 p1 p2 = of18 p0 p2 (p0 * x 5 * x 8 / (x 6 * x 2))
      (x 0 * x 6 + x 3 * x 1 * x 8) (x 0 * x 7 / p1) (x 6 * x 2 / p0)
      p1 (p1 * x 1 * x 4 / (x 0 * x 7)) (x 7 * x 2 / p2)
      (x 9) (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) (x 16) (x 17) := by
  ext j; fin_cases j <;> simp [r6Step_eq, r6Param_def]

theorem r6Step1_eq_of18 {K : Type*} [Field K] (x : Fin 18 → K) (p0 p1 p2 : K) :
    r6Step 1 x p0 p1 p2 = of18 (x 0) (x 1) (x 2)
      p0 p2 (p0 * x 8 * x 11 / (x 9 * x 5))
      (x 3 * x 9 + x 6 * x 4 * x 11) (x 3 * x 10 / p1) (x 9 * x 5 / p0)
      p1 (p1 * x 4 * x 7 / (x 3 * x 10)) (x 10 * x 5 / p2)
      (x 12) (x 13) (x 14) (x 15) (x 16) (x 17) := by
  ext j; fin_cases j <;> simp [r6Step_eq, r6Param_def]

theorem r6Step2_eq_of18 {K : Type*} [Field K] (x : Fin 18 → K) (p0 p1 p2 : K) :
    r6Step 2 x p0 p1 p2 = of18 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      p0 p2 (p0 * x 11 * x 14 / (x 12 * x 8))
      (x 6 * x 12 + x 9 * x 7 * x 14) (x 6 * x 13 / p1) (x 12 * x 8 / p0)
      p1 (p1 * x 7 * x 10 / (x 6 * x 13)) (x 13 * x 8 / p2)
      (x 15) (x 16) (x 17) := by
  ext j; fin_cases j <;> simp [r6Step_eq, r6Param_def]

theorem r6Step3_eq_of18 {K : Type*} [Field K] (x : Fin 18 → K) (p0 p1 p2 : K) :
    r6Step 3 x p0 p1 p2 = of18 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      (x 6) (x 7) (x 8)
      p0 p2 (p0 * x 14 * x 17 / (x 15 * x 11))
      (x 9 * x 15 + x 12 * x 10 * x 17) (x 9 * x 16 / p1) (x 15 * x 11 / p0)
      p1 (p1 * x 10 * x 13 / (x 9 * x 16)) (x 16 * x 11 / p2) := by
  ext j; fin_cases j <;> simp [r6Step_eq, r6Param_def]

private lemma r6Step0_of18 {K : Type*} [Field K]
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 p0 p1 p2 : K) :
    r6Step 0 (of18 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17) p0 p1 p2 =
      of18 p0 p2 (p0 * a5 * a8 / (a6 * a2))
        (a0 * a6 + a3 * a1 * a8) (a0 * a7 / p1) (a6 * a2 / p0)
        p1 (p1 * a1 * a4 / (a0 * a7)) (a7 * a2 / p2)
        a9 a10 a11 a12 a13 a14 a15 a16 a17 := by
  rw [r6Step0_eq_of18]; rfl

private lemma r6Step1_of18 {K : Type*} [Field K]
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 p0 p1 p2 : K) :
    r6Step 1 (of18 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17) p0 p1 p2 =
      of18 a0 a1 a2
        p0 p2 (p0 * a8 * a11 / (a9 * a5))
        (a3 * a9 + a6 * a4 * a11) (a3 * a10 / p1) (a9 * a5 / p0)
        p1 (p1 * a4 * a7 / (a3 * a10)) (a10 * a5 / p2)
        a12 a13 a14 a15 a16 a17 := by
  rw [r6Step1_eq_of18]; rfl

private lemma r6Step2_of18 {K : Type*} [Field K]
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 p0 p1 p2 : K) :
    r6Step 2 (of18 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17) p0 p1 p2 =
      of18 a0 a1 a2 a3 a4 a5
        p0 p2 (p0 * a11 * a14 / (a12 * a8))
        (a6 * a12 + a9 * a7 * a14) (a6 * a13 / p1) (a12 * a8 / p0)
        p1 (p1 * a7 * a10 / (a6 * a13)) (a13 * a8 / p2)
        a15 a16 a17 := by
  rw [r6Step2_eq_of18]; rfl

private lemma r6Step3_of18 {K : Type*} [Field K]
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 p0 p1 p2 : K) :
    r6Step 3 (of18 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17) p0 p1 p2 =
      of18 a0 a1 a2 a3 a4 a5 a6 a7 a8
        p0 p2 (p0 * a14 * a17 / (a15 * a11))
        (a9 * a15 + a12 * a10 * a17) (a9 * a16 / p1) (a15 * a11 / p0)
        p1 (p1 * a10 * a13 / (a9 * a16)) (a16 * a11 / p2) := by
  rw [r6Step3_eq_of18]; rfl

private lemma swapTriples2_of18 {α : Type*}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : α) :
    swapTriples 2 (of18 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17) =
      of18 a0 a1 a2 a3 a4 a5 a9 a10 a11 a6 a7 a8 a12 a13 a14 a15 a16 a17 := by
  rw [swapTriples2_eq_of18]; rfl

private lemma swapTriples14_of18 {α : Type*}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : α) :
    swapTriples 4 (swapTriples 1
        (of18 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17)) =
      of18 a0 a1 a2 a6 a7 a8 a3 a4 a5 a9 a10 a11 a15 a16 a17 a12 a13 a14 := by
  rw [swapTriples14_eq_of18]; rfl

private lemma swapTriples03_of18 {α : Type*}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : α) :
    swapTriples 0 (swapTriples 3
        (of18 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17)) =
      of18 a3 a4 a5 a0 a1 a2 a6 a7 a8 a12 a13 a14 a9 a10 a11 a15 a16 a17 := by
  rw [swapTriples03_eq_of18]; rfl

theorem upper18_y3_closed {K : Type*} [Field K] {x : Fin 18 → K} {u : Fin 12 → K}
    (hx : ∀ i, x i ≠ 0) (hu : ∀ i, u i ≠ 0) :
    let y1 := r6Step 0 x (u 0) (u 1) (u 2)
    let y2 := r6Step 2 y1 (u 3) (u 4) (u 5)
    swapTriples 4 (swapTriples 1 y2) =
      of18 (u 0) (u 2) (u 0 * x 5 * x 8 / (x 6 * x 2))
        (u 3) (u 5) (u 3 * u 2 * x 11 * x 14 / (x 12 * x 7 * x 2))
        (sonnetP1 x) (x 0 * x 7 / u 1) (x 6 * x 2 / u 0)
        (u 1 * sonnetP3 x / (x 0 * x 7)) (u 1 * x 13 / u 4) (x 12 * x 7 * x 2 / (u 3 * u 2))
        (x 15) (x 16) (x 17)
        (u 4) (u 4 * x 1 * x 4 * x 10 / (x 0 * x 7 * x 13)) (x 7 * x 13 * x 2 / (u 2 * u 5)) := by
  have h0 := hx 0; have h2 := hx 2; have h6 := hx 6; have h7 := hx 7
  have h12 := hx 12; have h13 := hx 13
  have u0 := hu 0; have u1 := hu 1; have u2 := hu 2; have u3 := hu 3
  have u4 := hu 4; have u5 := hu 5
  dsimp only
  rw [r6Step0_eq_of18, r6Step2_of18, swapTriples14_of18]
  refine of18_eq_of18 rfl rfl rfl rfl rfl ?_ rfl rfl rfl ?_ ?_ ?_ rfl rfl rfl rfl ?_ ?_
  · field_simp
  · dsimp only [sonnetP3]; field_simp
  · field_simp
  · field_simp
  · field_simp
  · field_simp

theorem upper18_y4_closed {K : Type*} [Field K] {x : Fin 18 → K} {u : Fin 12 → K}
    (hx : ∀ i, x i ≠ 0) (hu : ∀ i, u i ≠ 0) (hp1 : sonnetP1 x ≠ 0) :
    let y1 := r6Step 0 x (u 0) (u 1) (u 2)
    let y2 := r6Step 2 y1 (u 3) (u 4) (u 5)
    let y3 := swapTriples 4 (swapTriples 1 y2)
    r6Step 2 y3 (u 6) (u 7) (u 8) =
      of18 (u 0) (u 2) (x 5 * x 8 * u 0 / (x 6 * x 2))
        (u 3) (u 5) (x 11 * x 14 * u 2 * u 3 / (x 12 * x 7 * x 2))
        (u 6) (u 8) (x 12 * x 7 * x 17 * u 0 * u 6 / (x 6 * x 15 * u 2 * u 3))
        (sonnetP5 x) (x 16 * sonnetP1 x / u 7) (x 6 * x 15 * x 2 / (u 0 * u 6))
        (u 7) (x 0 * x 7 * x 13 * u 7 / (x 16 * u 4 * sonnetP1 x))
        (x 6 * x 16 * x 2 / (u 0 * u 8))
        (u 4) (x 1 * x 4 * x 10 * u 4 / (x 0 * x 7 * x 13))
        (x 7 * x 13 * x 2 / (u 2 * u 5)) := by
  have h0 := hx 0; have h2 := hx 2; have h6 := hx 6; have h7 := hx 7
  have h12 := hx 12; have h15 := hx 15; have h16 := hx 16
  have u0 := hu 0; have u1 := hu 1; have u2 := hu 2; have u3 := hu 3; have u4 := hu 4
  dsimp only
  rw [upper18_y3_closed hx hu, r6Step2_of18]
  refine of18_eq_of18 rfl rfl ?_ rfl rfl ?_ rfl rfl ?_ ?_ ?_ ?_ rfl ?_ ?_ rfl ?_ rfl
  · field_simp
  · field_simp
  · field_simp
  · dsimp only [sonnetP5, sonnetP1, sonnetP3]; field_simp; ring
  · ring
  · field_simp
  · field_simp
  · field_simp
  · ring

theorem upper18_eq_closed {K : Type*} [Field K] {x : Fin 18 → K} {u : Fin 12 → K}
    (hx : ∀ i, x i ≠ 0) (hu : ∀ i, u i ≠ 0) (hp1 : sonnetP1 x ≠ 0) :
    upper18 x u = upper18Closed x u := by
  have h2 := hx 2; have h5 := hx 5; have h6 := hx 6; have h7 := hx 7; have h8 := hx 8
  have h12 := hx 12; have h15 := hx 15
  have u0 := hu 0; have u2 := hu 2; have u3 := hu 3; have u6 := hu 6; have u8 := hu 8
  have u9 := hu 9; have u11 := hu 11
  dsimp only [upper18, upper18Closed]
  rw [upper18_y4_closed hx hu hp1, r6Step0_of18, swapTriples2_of18]
  refine of18_eq_of18 rfl rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl ?_ ?_ rfl rfl rfl rfl rfl rfl
  · field_simp
  · dsimp only [sonnetP2]; field_simp
  · field_simp
  · field_simp
  · field_simp
  · field_simp

theorem lower18_w2_closed {K : Type*} [Field K] (x : Fin 18 → K) (v : Fin 12 → K) :
    let w1 := swapTriples 2 x
    r6Step 3 w1 (v 0) (v 1) (v 2) =
      of18 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 9) (x 10) (x 11)
        (v 0) (v 2) (x 14 * x 17 * v 0 / (x 15 * x 8))
        (sonnetP2 x) (x 6 * x 16 / v 1) (x 15 * x 8 / v 0)
        (v 1) (x 7 * x 13 * v 1 / (x 6 * x 16)) (x 16 * x 8 / v 2) := by
  dsimp only
  rw [swapTriples2_eq_of18, r6Step3_of18]
  refine of18_eq_of18 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl rfl rfl ?_ rfl
  · ring
  · ring

theorem lower18_w4_closed {K : Type*} [Field K] {x : Fin 18 → K} {v : Fin 12 → K}
    (hx : ∀ i, x i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    let w1 := swapTriples 2 x
    let w2 := r6Step 3 w1 (v 0) (v 1) (v 2)
    let w3 := r6Step 1 w2 (v 3) (v 4) (v 5)
    swapTriples 0 (swapTriples 3 w3) =
      of18 (v 3) (v 5) (x 11 * x 14 * x 17 * v 3 / (x 15 * x 5 * x 8))
        (x 0) (x 1) (x 2)
        (v 0 * sonnetP4 x / (x 15 * x 8)) (x 3 * v 2 / v 4) (x 5 * v 0 / v 3)
        (sonnetP2 x) (x 6 * x 16 / v 1) (x 15 * x 8 / v 0)
        (v 4) (x 4 * x 10 * v 4 / (x 3 * v 2)) (x 5 * v 2 / v 5)
        (v 1) (x 7 * x 13 * v 1 / (x 6 * x 16)) (x 16 * x 8 / v 2) := by
  have h5 := hx 5; have h8 := hx 8; have h15 := hx 15
  have v0 := hv 0
  dsimp only
  rw [lower18_w2_closed, r6Step1_of18, swapTriples03_of18]
  refine of18_eq_of18 rfl rfl ?_ rfl rfl rfl ?_ rfl ?_ rfl rfl rfl rfl ?_ ?_ rfl rfl rfl
  · field_simp
  · dsimp only [sonnetP4]; field_simp
  · ring
  · ring
  · ring

theorem lower18_w5_closed {K : Type*} [Field K] {x : Fin 18 → K} {v : Fin 12 → K}
    (hx : ∀ i, x i ≠ 0) (hv : ∀ i, v i ≠ 0) (hp2 : sonnetP2 x ≠ 0) :
    let w1 := swapTriples 2 x
    let w2 := r6Step 3 w1 (v 0) (v 1) (v 2)
    let w3 := r6Step 1 w2 (v 3) (v 4) (v 5)
    let w4 := swapTriples 0 (swapTriples 3 w3)
    r6Step 1 w4 (v 6) (v 7) (v 8) =
      of18 (v 3) (v 5) (x 11 * x 14 * x 17 * v 3 / (x 15 * x 5 * x 8))
        (v 6) (v 8) (x 15 * x 5 * x 8 * v 6 / (x 2 * v 3 * sonnetP2 x))
        (sonnetP5 x) (x 0 * x 6 * x 16 / (v 1 * v 7)) (x 2 * sonnetP2 x / v 6)
        (v 7) (x 3 * x 1 * v 1 * v 2 * v 7 / (x 0 * x 6 * x 16 * v 4))
        (x 6 * x 16 * x 2 / (v 1 * v 8))
        (v 4) (x 4 * x 10 * v 4 / (x 3 * v 2)) (x 5 * v 2 / v 5)
        (v 1) (x 7 * x 13 * v 1 / (x 6 * x 16)) (x 16 * x 8 / v 2) := by
  have h0 := hx 0; have h2 := hx 2; have h3 := hx 3; have h5 := hx 5
  have h6 := hx 6; have h8 := hx 8; have h15 := hx 15; have h16 := hx 16
  have v0 := hv 0; have v1 := hv 1; have v2 := hv 2; have v3 := hv 3; have v4 := hv 4
  dsimp only
  rw [lower18_w4_closed hx hv, r6Step1_of18]
  refine of18_eq_of18 rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ rfl ?_ ?_ rfl rfl rfl rfl rfl rfl
  · field_simp
  · dsimp only [sonnetP5, sonnetP2, sonnetP4]; field_simp; ring
  · field_simp
  · ring
  · field_simp
  · field_simp

theorem lower18_eq_closed {K : Type*} [Field K] {x : Fin 18 → K} {v : Fin 12 → K}
    (hx : ∀ i, x i ≠ 0) (hv : ∀ i, v i ≠ 0) (hp2 : sonnetP2 x ≠ 0) :
    lower18 x v = lower18Closed x v := by
  have h0 := hx 0; have h2 := hx 2; have h3 := hx 3; have h5 := hx 5
  have h6 := hx 6; have h7 := hx 7; have h8 := hx 8; have h13 := hx 13
  have h15 := hx 15; have h16 := hx 16
  have v1 := hv 1; have v2 := hv 2; have v3 := hv 3; have v4 := hv 4
  have v5 := hv 5; have v6 := hv 6; have v7 := hv 7; have v8 := hv 8
  dsimp only [lower18, lower18Closed]
  rw [lower18_w5_closed hx hv hp2, r6Step3_of18]
  refine of18_eq_of18 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ rfl ?_ ?_
  · field_simp
  · dsimp only [sonnetP1]; field_simp
  · field_simp
  · field_simp
  · field_simp
  · field_simp

end ClosedParam18

end Papers.arxiv_2601_18039
