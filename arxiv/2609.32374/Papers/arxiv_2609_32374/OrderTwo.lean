module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swadhin Moharana, Pabitra Kumar Jena,
   "Matrix Solutions to the Diophantine equation $X^4+ Y^4=2Z^4$", arXiv:2609.32374,
   https://arxiv.org/abs/2609.32374v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32374.Reduction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $2 \times 2$ Integer Matrix Solutions to $X^4 + Y^4 = 2Z^4$

This module formalizes Section 2 (`\label{section3}`, lines 110--241) of Moharana and Jena
(`arXiv:2609.32374v1`), analyzing $2 \times 2$ integer matrix solutions to $X^4 + Y^4 = 2Z^4$ and
$X^n + Y^n = 2Z^n$ for even $n \in \mathbb{N}$.

## Main declarations

- `Papers.arxiv_2609_32374.thm2_1_if`, `Papers.arxiv_2609_32374.thm2_1_repaired_entries_iff`,
  `Papers.arxiv_2609_32374.thm2_1_repaired_iff`: sufficient $(k, n)$-family and sharp
  necessary-and-sufficient linear characterization for traceless singular
  $V = \begin{pmatrix} u & v \\ t & -u \end{pmatrix} \in M_2(\mathbb{Z})$.
- `Papers.arxiv_2609_32374.example2_2_reduced`, `Papers.arxiv_2609_32374.example2_2_fermat`:
  explicit numerical solution in $M_2(\mathbb{Z})$.
- `Papers.arxiv_2609_32374.cor2_3_diagonal_iff`,
  `Papers.arxiv_2609_32374.cor2_3_diagonal_matrix_iff`,
  `Papers.arxiv_2609_32374.cor2_4_upperTriangular_iff`,
  `Papers.arxiv_2609_32374.cor2_4_upperTriangular_matrix_iff`,
  `Papers.arxiv_2609_32374.cor2_4_infinite_upperTriangular`: diagonal and upper-triangular
  specializations.
- `Papers.arxiv_2609_32374.rem2_5_iff_of_ne_zero`,
  `Papers.arxiv_2609_32374.rem2_5_matrix_iff_of_ne_zero`,
  `Papers.arxiv_2609_32374.rem2_6_family_iff_eq_zero`,
  `Papers.arxiv_2609_32374.rem2_6_iff_eq_zero`: nilpotent superdiagonal $V$ and constant-$k$ $V$
  characterizations.
- `Papers.arxiv_2609_32374.thm2_7_base_matrices`, `Papers.arxiv_2609_32374.thm2_7_family`,
  `Papers.arxiv_2609_32374.thm2_7_infinite_solutions`: infinitely many solutions in
  $M_2(\mathbb{Z})$ via $R, S, T$.
- `Papers.arxiv_2609_32374.cor2_8_even_pow_family`,
  `Papers.arxiv_2609_32374.cor2_8_even_pow_infinite_solutions`: infinitely many solutions in
  $M_2(\mathbb{Z})$ to $X^n + Y^n = 2Z^n$ for every even $n \in \mathbb{N}$.

## Source correspondence

- `main.tex` (`arXiv:2609.32374v1`, Section 2 `\label{section3}`;
  `\newtheorem{example}[theorem]{Example}`, `\newtheorem{corollary}[theorem]{Corollary}`, and
  `\newtheorem{Remark}[theorem]{Remark}` share the section `theorem` counter):
  - Theorem 2.1 (`\label{thm1}`, lines 120--159): `thm2_1_if`, `thm2_1_repaired_entries_iff`,
    `thm2_1_repaired_iff`.
  - Example 2.2 (lines 161--173): `example2_2_reduced`, `example2_2_fermat`.
  - Corollary 2.3 (lines 175--186): `cor2_3_diagonal_iff`, `cor2_3_diagonal_matrix_iff`.
  - Corollary 2.4 (lines 188--199): `cor2_4_upperTriangular_iff`,
    `cor2_4_upperTriangular_matrix_iff`, `cor2_4_upperTriangular_family`,
    `cor2_4_infinite_upperTriangular`.
  - Remark 2.5 (lines 201--207): `rem2_5_if`, `rem2_5_iff_of_ne_zero`,
    `rem2_5_matrix_iff_of_ne_zero`.
  - Remark 2.6 (lines 209--215): `rem2_6_reduced_lhs_eq`, `rem2_6_family_iff_eq_zero`,
    `rem2_6_iff_eq_zero`.
  - Theorem 2.7 (lines 219--237): `thm2_7_base_matrices`, `thm2_7_family`,
    `thm2_7_infinite_solutions`.
  - Corollary 2.8 (lines 239--241): `cor2_8_even_pow_family`,
    `cor2_8_even_pow_infinite_solutions`.

## Formalization Notes

See `README.md#formalization-notes` (Items 1--6) and
`Papers.arxiv_2609_32374.ErrataWitnesses` for counterexamples to the unguarded converse
directions of Theorem 2.1, Corollaries 2.3--2.4, Remark 2.5 (`k = 0`), and Remark 2.6 (`k ≠ 0`),
as well as the sign typo in the `(0, 1)` entry of $V$ in Example 2.2.
-/

public section

namespace Papers.arxiv_2609_32374

open Matrix

section Helpers

private lemma mat2_ext_iff {R : Type*} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R} :
    mat2 a₁ b₁ c₁ d₁ = mat2 a₂ b₂ c₂ d₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact congr_fun (congr_fun h 0) 0
  · exact congr_fun (congr_fun h 0) 1
  · exact congr_fun (congr_fun h 1) 0
  · exact congr_fun (congr_fun h 1) 1
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

private lemma mat2_mul {R : Type*} [Ring R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_add {R : Type*} [Add R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    mat2 a₁ b₁ c₁ d₁ + mat2 a₂ b₂ c₂ d₂ = mat2 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_sub {R : Type*} [Sub R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    mat2 a₁ b₁ c₁ d₁ - mat2 a₂ b₂ c₂ d₂ = mat2 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_zero {R : Type*} [Zero R] : (0 : Matrix (Fin 2) (Fin 2) R) = mat2 0 0 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_pow_four {R : Type*} [Ring R] (M : Matrix (Fin 2) (Fin 2) R) :
    M ^ 4 = (M ^ 2) ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]

private lemma mat2_det_eq {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by
  simp [Matrix.det_fin_two]

private lemma traceless_mat2_sq {u v t : ℤ} (hdet : (mat2 u v t (-u)).det = 0) :
    mat2 u v t (-u) ^ 2 = 0 := by
  rw [mat2_det_eq] at hdet
  rw [sq, mat2_mul, mat2_zero, mat2_ext_iff]
  refine ⟨by linarith, by ring, by ring, by linarith⟩

end Helpers

section TracelessSingular

/-- For $V = \begin{pmatrix} u & v \\ t & -u \end{pmatrix} \in M_2(\mathbb{Z})$ with $\det V = 0$,
every matrix $U = \begin{pmatrix} k & -nv \\ nt & k \end{pmatrix}$ ($k, n \in \mathbb{Z}$)
satisfies `IsReducedUVEq U V` and produces a solution $(U + V, U - V, U)$ to
$X^4 + Y^4 = 2Z^4$. -/
theorem thm2_1_if {u v t : ℤ} (hdet : (mat2 u v t (-u)).det = 0) (k n : ℤ) :
    IsReducedUVEq (mat2 k (-n * v) (n * t) k) (mat2 u v t (-u)) ∧
      IsFermatFourTwoEq (mat2 k (-n * v) (n * t) k + mat2 u v t (-u))
        (mat2 k (-n * v) (n * t) k - mat2 u v t (-u)) (mat2 k (-n * v) (n * t) k) := by
  have hV2 : mat2 u v t (-u) ^ 2 = 0 := traceless_mat2_sq hdet
  rw [mat2_det_eq] at hdet
  have hred : IsReducedUVEq (mat2 k (-n * v) (n * t) k) (mat2 u v t (-u)) := by
    rw [isReducedUVEq_iff_anticomm_sq_eq_zero_of_sq_eq_zero hV2, sq, mat2_mul, mat2_mul,
      mat2_add, mat2_mul, mat2_zero, mat2_ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc _ = -4 * k ^ 2 * (u * -u - v * t) := by ring
        _ = 0 := by rw [hdet, mul_zero]
    · ring
    · ring
    · calc _ = -4 * k ^ 2 * (u * -u - v * t) := by ring
        _ = 0 := by rw [hdet, mul_zero]
  exact ⟨hred, (isFermatFourTwoEq_add_sub_iff_isReducedUVEq _ _).mpr hred⟩

/-- Entry-level characterization: for $V = \begin{pmatrix} u & v \\ t & -u \end{pmatrix} \in
M_2(\mathbb{Z})$ with $\det V = 0$, the matrix $U = \begin{pmatrix} x & y \\ z & w \end{pmatrix}$
satisfies `IsReducedUVEq U V` if and only if $u(x - w) + ty + vz = 0$. -/
theorem thm2_1_repaired_entries_iff {u v t : ℤ} (hdet : (mat2 u v t (-u)).det = 0)
    (x y z w : ℤ) :
    IsReducedUVEq (mat2 x y z w) (mat2 u v t (-u)) ↔ u * (x - w) + t * y + v * z = 0 := by
  have hV2 : mat2 u v t (-u) ^ 2 = 0 := traceless_mat2_sq hdet
  rw [mat2_det_eq] at hdet
  have hvt : v * t = -u ^ 2 := by linarith
  rw [isReducedUVEq_iff_anticomm_sq_eq_zero_of_sq_eq_zero hV2, sq, mat2_mul, mat2_mul,
    mat2_add, mat2_mul, mat2_zero, mat2_ext_iff]
  constructor
  · rintro ⟨h00, -, -, h11⟩
    have hsum : 2 * (u * (x - w) + t * y + v * z) ^ 2 = 0 := by
      calc 2 * (u * (x - w) + t * y + v * z) ^ 2
          = ((x * u + y * t + (u * x + v * z)) * (x * u + y * t + (u * x + v * z)) +
              (x * v + y * -u + (u * y + v * w)) * (z * u + w * t + (t * x + -u * z))) +
            ((z * u + w * t + (t * x + -u * z)) * (x * v + y * -u + (u * y + v * w)) +
              (z * v + w * -u + (t * y + -u * w)) * (z * v + w * -u + (t * y + -u * w))) +
            2 * (x + w) ^ 2 * (u * -u - v * t) := by ring
        _ = 0 := by rw [h00, h11, hdet]; ring
    exact eq_zero_of_pow_eq_zero (by linarith : (u * (x - w) + t * y + v * z) ^ 2 = 0)
  · intro hlin
    have hty : t * y = u * (w - x) - v * z := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc (x * u + y * t + (u * x + v * z)) * (x * u + y * t + (u * x + v * z)) +
            (x * v + y * -u + (u * y + v * w)) * (z * u + w * t + (t * x + -u * z))
          = (2 * u * x + (t * y + v * z)) ^ 2 + (x + w) ^ 2 * (v * t) := by ring
        _ = (2 * u * x + (u * (w - x) - v * z + v * z)) ^ 2 + (x + w) ^ 2 * (-u ^ 2) := by
            rw [hty, hvt]
        _ = 0 := by ring
    · calc (x * u + y * t + (u * x + v * z)) * (x * v + y * -u + (u * y + v * w)) +
            (x * v + y * -u + (u * y + v * w)) * (z * v + w * -u + (t * y + -u * w))
          = v * (x + w) * (2 * (u * (x - w) + t * y + v * z)) := by ring
        _ = 0 := by rw [hlin]; ring
    · calc (z * u + w * t + (t * x + -u * z)) * (x * u + y * t + (u * x + v * z)) +
            (z * v + w * -u + (t * y + -u * w)) * (z * u + w * t + (t * x + -u * z))
          = t * (x + w) * (2 * (u * (x - w) + t * y + v * z)) := by ring
        _ = 0 := by rw [hlin]; ring
    · calc (z * u + w * t + (t * x + -u * z)) * (x * v + y * -u + (u * y + v * w)) +
            (z * v + w * -u + (t * y + -u * w)) * (z * v + w * -u + (t * y + -u * w))
          = (x + w) ^ 2 * (v * t) + ((t * y + v * z) - 2 * u * w) ^ 2 := by ring
        _ = (x + w) ^ 2 * (-u ^ 2) + ((u * (w - x) - v * z + v * z) - 2 * u * w) ^ 2 := by
            rw [hvt, hty]
        _ = 0 := by ring

/-- Matrix-level characterization: for $V = \begin{pmatrix} u & v \\ t & -u \end{pmatrix} \in
M_2(\mathbb{Z})$ with $\det V = 0$, an arbitrary matrix $U \in M_2(\mathbb{Z})$ satisfies
`IsReducedUVEq U V` if and only if $u(U_{0,0} - U_{1,1}) + t U_{0,1} + v U_{1,0} = 0$. -/
theorem thm2_1_repaired_iff {u v t : ℤ} (hdet : (mat2 u v t (-u)).det = 0)
    (U : Matrix (Fin 2) (Fin 2) ℤ) :
    IsReducedUVEq U (mat2 u v t (-u)) ↔
      u * (U 0 0 - U 1 1) + t * U 0 1 + v * U 1 0 = 0 := by
  conv_lhs => rw [eq_mat2 U]
  exact thm2_1_repaired_entries_iff hdet (U 0 0) (U 0 1) (U 1 0) (U 1 1)

/-- Explicit numerical pair $U = \begin{pmatrix} 3 & -2 \\ -8 & 3 \end{pmatrix}$ and
$V = \begin{pmatrix} 2 & 1 \\ -4 & -2 \end{pmatrix}$ satisfying `IsReducedUVEq U V`. -/
theorem example2_2_reduced :
    IsReducedUVEq (mat2 3 (-2) (-8) 3) (mat2 2 1 (-4) (-2)) := by
  have hdet : (mat2 (2 : ℤ) 1 (-4) (-2)).det = 0 := by rw [mat2_det_eq]; norm_num
  exact (thm2_1_repaired_entries_iff hdet 3 (-2) (-8) 3).mpr (by norm_num)

/-- Explicit numerical triple $X = \begin{pmatrix} 5 & -1 \\ -12 & 1 \end{pmatrix}$,
$Y = \begin{pmatrix} 1 & -3 \\ -4 & 5 \end{pmatrix}$, and
$Z = \begin{pmatrix} 3 & -2 \\ -8 & 3 \end{pmatrix}$ satisfying $X^4 + Y^4 = 2Z^4$. -/
theorem example2_2_fermat :
    IsFermatFourTwoEq (mat2 5 (-1) (-12) 1) (mat2 1 (-3) (-4) 5) (mat2 3 (-2) (-8) 3) := by
  have hX : mat2 (5 : ℤ) (-1) (-12) 1 = mat2 3 (-2) (-8) 3 + mat2 2 1 (-4) (-2) := by
    rw [mat2_add, mat2_ext_iff]; norm_num
  have hY : mat2 (1 : ℤ) (-3) (-4) 5 = mat2 3 (-2) (-8) 3 - mat2 2 1 (-4) (-2) := by
    rw [mat2_sub, mat2_ext_iff]; norm_num
  rw [hX, hY, isFermatFourTwoEq_add_sub_iff_isReducedUVEq]
  exact example2_2_reduced

/-- Diagonal specialization: for $V = \begin{pmatrix} u & v \\ t & -u \end{pmatrix} \in
M_2(\mathbb{Z})$ with $u \ne 0$ and $\det V = 0$, a diagonal matrix
$U = \begin{pmatrix} x & 0 \\ 0 & w \end{pmatrix}$ satisfies `IsReducedUVEq U V` if and only if
$x = w$. -/
theorem cor2_3_diagonal_iff {u v t : ℤ} (hu : u ≠ 0) (hdet : (mat2 u v t (-u)).det = 0)
    (x w : ℤ) :
    IsReducedUVEq (mat2 x 0 0 w) (mat2 u v t (-u)) ↔ x = w := by
  rw [thm2_1_repaired_entries_iff hdet]
  simp only [mul_zero, add_zero, mul_eq_zero, hu, false_or, sub_eq_zero]

/-- Matrix-level diagonal specialization: for $V = \begin{pmatrix} u & v \\ t & -u \end{pmatrix}$
with $u \ne 0$ and $\det V = 0$, a matrix $U \in M_2(\mathbb{Z})$ with $U_{0,1} = U_{1,0} = 0$
satisfies `IsReducedUVEq U V` if and only if $U = \begin{pmatrix} k & 0 \\ 0 & k \end{pmatrix}$
for some $k \in \mathbb{Z}$. -/
theorem cor2_3_diagonal_matrix_iff {u v t : ℤ} (hu : u ≠ 0) (hdet : (mat2 u v t (-u)).det = 0)
    {U : Matrix (Fin 2) (Fin 2) ℤ} (h01 : U 0 1 = 0) (h10 : U 1 0 = 0) :
    IsReducedUVEq U (mat2 u v t (-u)) ↔ ∃ k : ℤ, U = mat2 k 0 0 k := by
  have hU : U = mat2 (U 0 0) 0 0 (U 1 1) := by
    conv_lhs => rw [eq_mat2 U]
    rw [h01, h10]
  rw [hU, cor2_3_diagonal_iff hu hdet]
  constructor
  · intro h; exact ⟨U 0 0, by rw [h]⟩
  · rintro ⟨k, hk⟩
    rw [mat2_ext_iff] at hk
    exact hk.1.trans hk.2.2.2.symm

/-- Upper-triangular entry characterization: for
$V = \begin{pmatrix} u & v \\ t & -u \end{pmatrix} \in M_2(\mathbb{Z})$ with $\det V = 0$, an
upper-triangular matrix $U = \begin{pmatrix} x & y \\ 0 & w \end{pmatrix}$ satisfies
`IsReducedUVEq U V` if and only if $u(x - w) + ty = 0$. -/
theorem cor2_4_upperTriangular_iff {u v t : ℤ} (hdet : (mat2 u v t (-u)).det = 0)
    (x y w : ℤ) :
    IsReducedUVEq (mat2 x y 0 w) (mat2 u v t (-u)) ↔ u * (x - w) + t * y = 0 := by
  rw [thm2_1_repaired_entries_iff hdet]
  ring_nf

/-- Matrix-level upper-triangular characterization: for
$V = \begin{pmatrix} u & v \\ t & -u \end{pmatrix} \in M_2(\mathbb{Z})$ with $\det V = 0$, any
matrix $U \in M_2(\mathbb{Z})$ with $U_{1,0} = 0$ satisfies `IsReducedUVEq U V` if and only if
$u(U_{0,0} - U_{1,1}) + t U_{0,1} = 0$. -/
theorem cor2_4_upperTriangular_matrix_iff {u v t : ℤ} (hdet : (mat2 u v t (-u)).det = 0)
    {U : Matrix (Fin 2) (Fin 2) ℤ} (h10 : U 1 0 = 0) :
    IsReducedUVEq U (mat2 u v t (-u)) ↔ u * (U 0 0 - U 1 1) + t * U 0 1 = 0 := by
  rw [thm2_1_repaired_iff hdet, h10, mul_zero, add_zero]

/-- Traceless upper-triangular subfamily: for $V = \begin{pmatrix} u & v \\ t & -u \end{pmatrix}$
with $\det V = 0$ and every $k \in \mathbb{Z}$,
$U_k = \begin{pmatrix} kt & -2ku \\ 0 & -kt \end{pmatrix}$ satisfies `IsReducedUVEq U_k V` and
yields a solution $(U_k + V, U_k - V, U_k)$ to $X^4 + Y^4 = 2Z^4$. -/
theorem cor2_4_upperTriangular_family {u v t : ℤ}
    (hdet : (mat2 u v t (-u)).det = 0) (k : ℤ) :
    IsReducedUVEq (mat2 (k * t) (-2 * k * u) 0 (-k * t)) (mat2 u v t (-u)) ∧
      IsFermatFourTwoEq (mat2 (k * t) (-2 * k * u) 0 (-k * t) + mat2 u v t (-u))
        (mat2 (k * t) (-2 * k * u) 0 (-k * t) - mat2 u v t (-u))
        (mat2 (k * t) (-2 * k * u) 0 (-k * t)) := by
  have hred : IsReducedUVEq (mat2 (k * t) (-2 * k * u) 0 (-k * t)) (mat2 u v t (-u)) := by
    rw [cor2_4_upperTriangular_iff hdet]
    ring
  exact ⟨hred, (isFermatFourTwoEq_add_sub_iff_isReducedUVEq _ _).mpr hred⟩

/-- When $u \ne 0$ and $\det V = 0$, there exist infinitely many upper-triangular integer matrices
$U \in M_2(\mathbb{Z})$ satisfying `IsReducedUVEq U V`. -/
theorem cor2_4_infinite_upperTriangular {u v t : ℤ} (hu : u ≠ 0)
    (hdet : (mat2 u v t (-u)).det = 0) :
    {U : Matrix (Fin 2) (Fin 2) ℤ | U 1 0 = 0 ∧ IsReducedUVEq U (mat2 u v t (-u))}.Infinite := by
  let f : ℤ → Matrix (Fin 2) (Fin 2) ℤ := fun k ↦ mat2 (k * t) (-2 * k * u) 0 (-k * t)
  have hinj : Function.Injective f := by
    intro k₁ k₂ hk
    have h01 : -2 * k₁ * u = -2 * k₂ * u := congr_fun (congr_fun hk 0) 1
    have h2 : (-2 : ℤ) * u ≠ 0 := mul_ne_zero (by decide) hu
    exact mul_right_cancel₀ h2 (by linarith)
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
  rintro _ ⟨k, rfl⟩
  exact ⟨rfl, (cor2_4_upperTriangular_family hdet k).1⟩

/-- For $V = \begin{pmatrix} 0 & k \\ 0 & 0 \end{pmatrix}$, every upper-triangular matrix
$U = \begin{pmatrix} u & v \\ 0 & r \end{pmatrix}$ satisfies `IsReducedUVEq U V`. -/
theorem rem2_5_if (k u v r : ℤ) :
    IsReducedUVEq (mat2 u v 0 r) (mat2 0 k 0 0) := by
  have hV2 : mat2 0 k 0 0 ^ 2 = 0 := by
    rw [sq, mat2_mul, mat2_zero, mat2_ext_iff]; simp
  rw [isReducedUVEq_iff_anticomm_sq_eq_zero_of_sq_eq_zero hV2, sq, mat2_mul, mat2_mul,
    mat2_add, mat2_mul, mat2_zero, mat2_ext_iff]
  simp

/-- Entry-level characterization for $V = \begin{pmatrix} 0 & k \\ 0 & 0 \end{pmatrix}$ with
$k \ne 0$: $U = \begin{pmatrix} u & v \\ s & r \end{pmatrix} \in M_2(\mathbb{Z})$ satisfies
`IsReducedUVEq U V` if and only if $s = 0$. -/
theorem rem2_5_iff_of_ne_zero {k : ℤ} (hk : k ≠ 0) (u v s r : ℤ) :
    IsReducedUVEq (mat2 u v s r) (mat2 0 k 0 0) ↔ s = 0 := by
  have hV2 : mat2 0 k 0 0 ^ 2 = 0 := by
    rw [sq, mat2_mul, mat2_zero, mat2_ext_iff]; simp
  rw [isReducedUVEq_iff_anticomm_sq_eq_zero_of_sq_eq_zero hV2, sq, mat2_mul, mat2_mul,
    mat2_add, mat2_mul, mat2_zero, mat2_ext_iff]
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  refine ⟨fun ⟨h00, _, _, _⟩ ↦ ?_, fun hs ↦ by simp [hs]⟩
  have hks2 : (k * s) ^ 2 = 0 := by
    rw [sq]
    exact h00
  exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero hks2)).resolve_left hk

/-- Matrix-level characterization for $V = \begin{pmatrix} 0 & k \\ 0 & 0 \end{pmatrix}$ with
$k \ne 0$: a matrix $U \in M_2(\mathbb{Z})$ satisfies `IsReducedUVEq U V` if and only if $U$ is
upper triangular, i.e. $U = \begin{pmatrix} u & v \\ 0 & r \end{pmatrix}$ for some
$u, v, r \in \mathbb{Z}$. -/
theorem rem2_5_matrix_iff_of_ne_zero {k : ℤ} (hk : k ≠ 0) (U : Matrix (Fin 2) (Fin 2) ℤ) :
    IsReducedUVEq U (mat2 0 k 0 0) ↔ ∃ u v r : ℤ, U = mat2 u v 0 r := by
  conv_lhs => rw [eq_mat2 U]
  rw [rem2_5_iff_of_ne_zero hk]
  constructor
  · intro hs
    refine ⟨U 0 0, U 0 1, U 1 1, ?_⟩
    conv_lhs => rw [eq_mat2 U]
    rw [hs]
  · rintro ⟨u, v, r, rfl⟩
    rfl

/-- Exact evaluation on zero-sum matrices: for $V = \begin{pmatrix} k & k \\ k & k \end{pmatrix}$
and $U = \begin{pmatrix} u & -u \\ -u & u \end{pmatrix}$, one has $UV = VU = 0$, so the seven-term
reduced expression evaluates to $V^4 = \begin{pmatrix} 8k^4 & 8k^4 \\ 8k^4 & 8k^4 \end{pmatrix}$. -/
theorem rem2_6_reduced_lhs_eq (k u : ℤ) :
    let U := mat2 u (-u) (-u) u
    let V := mat2 k k k k
    U ^ 2 * V ^ 2 + U * V * U * V + U * V ^ 2 * U +
        V * U ^ 2 * V + V * U * V * U + V ^ 2 * U ^ 2 + V ^ 4 =
      mat2 (8 * k ^ 4) (8 * k ^ 4) (8 * k ^ 4) (8 * k ^ 4) := by
  dsimp only
  have hUV : mat2 u (-u) (-u) u * mat2 k k k k = 0 := by
    rw [mat2_mul, mat2_zero, mat2_ext_iff]; refine ⟨by ring, by ring, by ring, by ring⟩
  have hVU : mat2 k k k k * mat2 u (-u) (-u) u = 0 := by
    rw [mat2_mul, mat2_zero, mat2_ext_iff]; refine ⟨by ring, by ring, by ring, by ring⟩
  have hV4 : mat2 k k k k ^ 4 = mat2 (8 * k ^ 4) (8 * k ^ 4) (8 * k ^ 4) (8 * k ^ 4) := by
    rw [mat2_pow_four, sq, sq, mat2_mul, mat2_mul, mat2_ext_iff]
    refine ⟨by ring, by ring, by ring, by ring⟩
  calc mat2 u (-u) (-u) u ^ 2 * mat2 k k k k ^ 2 +
        mat2 u (-u) (-u) u * mat2 k k k k * mat2 u (-u) (-u) u * mat2 k k k k +
        mat2 u (-u) (-u) u * mat2 k k k k ^ 2 * mat2 u (-u) (-u) u +
        mat2 k k k k * mat2 u (-u) (-u) u ^ 2 * mat2 k k k k +
        mat2 k k k k * mat2 u (-u) (-u) u * mat2 k k k k * mat2 u (-u) (-u) u +
        mat2 k k k k ^ 2 * mat2 u (-u) (-u) u ^ 2 + mat2 k k k k ^ 4
      = mat2 u (-u) (-u) u * (mat2 u (-u) (-u) u * mat2 k k k k) * mat2 k k k k +
        (mat2 u (-u) (-u) u * mat2 k k k k) * (mat2 u (-u) (-u) u * mat2 k k k k) +
        (mat2 u (-u) (-u) u * mat2 k k k k) * (mat2 k k k k * mat2 u (-u) (-u) u) +
        (mat2 k k k k * mat2 u (-u) (-u) u) * (mat2 u (-u) (-u) u * mat2 k k k k) +
        (mat2 k k k k * mat2 u (-u) (-u) u) * (mat2 k k k k * mat2 u (-u) (-u) u) +
        mat2 k k k k * (mat2 k k k k * mat2 u (-u) (-u) u) * mat2 u (-u) (-u) u +
        mat2 k k k k ^ 4 := by
          simp only [sq, mul_assoc]
    _ = mat2 k k k k ^ 4 := by rw [hUV, hVU]; simp
    _ = mat2 (8 * k ^ 4) (8 * k ^ 4) (8 * k ^ 4) (8 * k ^ 4) := hV4

/-- For $V = \begin{pmatrix} k & k \\ k & k \end{pmatrix}$ and
$U = \begin{pmatrix} u & -u \\ -u & u \end{pmatrix}$, `IsReducedUVEq U V` holds if and only if
$k = 0$. -/
theorem rem2_6_family_iff_eq_zero (k u : ℤ) :
    IsReducedUVEq (mat2 u (-u) (-u) u) (mat2 k k k k) ↔ k = 0 := by
  rw [isReducedUVEq_iff, rem2_6_reduced_lhs_eq, mat2_zero, mat2_ext_iff]
  constructor
  · rintro ⟨h00, -, -, -⟩
    exact eq_zero_of_pow_eq_zero (by linarith : k ^ 4 = 0)
  · rintro rfl
    simp

/-- Sharp characterization over all of $M_2(\mathbb{Z})$: for
$V = \begin{pmatrix} k & k \\ k & k \end{pmatrix} \in M_2(\mathbb{Z})$ and any matrix
$U \in M_2(\mathbb{Z})$, `IsReducedUVEq U V` holds if and only if $k = 0$. -/
theorem rem2_6_iff_eq_zero (k : ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ) :
    IsReducedUVEq U (mat2 k k k k) ↔ k = 0 := by
  constructor
  · intro h
    let V := mat2 k k k k
    let M := U ^ 2 * V ^ 2 + U * V * U * V + U * V ^ 2 * U +
      V * U ^ 2 * V + V * U * V * U + V ^ 2 * U ^ 2 + V ^ 4
    have hM : M = 0 := isReducedUVEq_iff.mp h
    have hlin : (M 0 0 + M 0 1 + M 1 0 + M 1 1) - 3 * (M 0 0 - M 0 1 - M 1 0 + M 1 1) = 0 := by
      rw [hM]; simp
    have hid : (M 0 0 + M 0 1 + M 1 0 + M 1 1) - 3 * (M 0 0 - M 0 1 - M 1 0 + M 1 1) =
        4 * k ^ 2 * (3 * (U 0 0 + U 0 1 + U 1 0 + U 1 1) ^ 2 + 8 * k ^ 2) := by
      dsimp only [M, V]
      conv_lhs =>
        arg 1; arg 1; arg 1; arg 1; rw [eq_mat2 U]
      have hU := eq_mat2 U
      set a := U 0 0
      set b := U 0 1
      set c := U 1 0
      set d := U 1 1
      rw [hU, mat2_pow_four (mat2 k k k k)]
      simp only [sq, mat2_mul, mat2_add, mat2_00, mat2_01, mat2_10, mat2_11]
      ring
    rw [hid] at hlin
    have hk4 : k ^ 4 = 0 := by
      nlinarith [sq_nonneg k, sq_nonneg (U 0 0 + U 0 1 + U 1 0 + U 1 1)]
    exact eq_zero_of_pow_eq_zero hk4
  · rintro rfl
    rw [← mat2_zero, isReducedUVEq_iff]
    simp

end TracelessSingular

section InfiniteFamilies

/-- The three $2 \times 2$ integer matrices
$R = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$,
$S = \begin{pmatrix} 0 & 2 \\ 1 & 0 \end{pmatrix}$, and
$T = \begin{pmatrix} 0 & 1 \\ 2 & 0 \end{pmatrix}$ satisfy $R^2 = S^2 = T^2 = 2I_2$ and
$R^4 + S^4 = 2T^4$. -/
theorem thm2_7_base_matrices :
    let R := mat2 (1 : ℤ) 1 1 (-1)
    let S := mat2 (0 : ℤ) 2 1 0
    let T := mat2 (0 : ℤ) 1 2 0
    R ^ 2 = mat2 2 0 0 2 ∧ S ^ 2 = mat2 2 0 0 2 ∧ T ^ 2 = mat2 2 0 0 2 ∧
      IsFermatFourTwoEq R S T := by
  dsimp only
  have hR2 : mat2 (1 : ℤ) 1 1 (-1) ^ 2 = mat2 2 0 0 2 := by
    rw [sq, mat2_mul, mat2_ext_iff]; norm_num
  have hS2 : mat2 (0 : ℤ) 2 1 0 ^ 2 = mat2 2 0 0 2 := by
    rw [sq, mat2_mul, mat2_ext_iff]; norm_num
  have hT2 : mat2 (0 : ℤ) 1 2 0 ^ 2 = mat2 2 0 0 2 := by
    rw [sq, mat2_mul, mat2_ext_iff]; norm_num
  refine ⟨hR2, hS2, hT2, ?_⟩
  rw [isFermatFourTwoEq_iff, mat2_pow_four, mat2_pow_four, mat2_pow_four,
    hR2, hS2, hT2, sq, mat2_mul, mat2_add, two_nsmul, mat2_add, mat2_ext_iff]
  norm_num

/-- For every $u \in \mathbb{Z}$, $X = \begin{pmatrix} u & u \\ u & -u \end{pmatrix}$,
$Y = \begin{pmatrix} 0 & 2u \\ u & 0 \end{pmatrix}$, and
$Z = \begin{pmatrix} 0 & u \\ 2u & 0 \end{pmatrix}$ satisfy $X^4 + Y^4 = 2Z^4$. -/
theorem thm2_7_family (u : ℤ) :
    IsFermatFourTwoEq (mat2 u u u (-u)) (mat2 0 (2 * u) u 0) (mat2 0 u (2 * u) 0) := by
  have hX : mat2 u u u (-u) = u • mat2 1 1 1 (-1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hY : mat2 0 (2 * u) u 0 = u • mat2 0 2 1 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
  have hZ : mat2 0 u (2 * u) 0 = u • mat2 0 1 2 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
  rw [hX, hY, hZ]
  exact thm2_7_base_matrices.2.2.2.smul_scalar u

/-- The Diophantine equation $X^4 + Y^4 = 2Z^4$ has infinitely many solutions in
$M_2(\mathbb{Z})$. -/
theorem thm2_7_infinite_solutions :
    {T : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ |
      IsFermatFourTwoEq T.1 T.2.1 T.2.2}.Infinite := by
  refine infinite_isFermatFourTwoEq_of_ne_zero thm2_7_base_matrices.2.2.2 (Or.inl ?_)
  intro h0
  have h00 : (1 : ℤ) = 0 := congr_fun (congr_fun h0 0) 0
  norm_num at h00

/-- For every $m \in \mathbb{N}$ and $u \in \mathbb{Z}$,
$X = \begin{pmatrix} u & u \\ u & -u \end{pmatrix}$,
$Y = \begin{pmatrix} 0 & 2u \\ u & 0 \end{pmatrix}$, and
$Z = \begin{pmatrix} 0 & u \\ 2u & 0 \end{pmatrix}$ satisfy $X^{2m} + Y^{2m} = 2Z^{2m}$. -/
theorem cor2_8_even_pow_family (m : ℕ) (u : ℤ) :
    IsFermatPowTwoEq (2 * m) (mat2 u u u (-u)) (mat2 0 (2 * u) u 0) (mat2 0 u (2 * u) 0) := by
  have hX : mat2 u u u (-u) = u • mat2 1 1 1 (-1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hY : mat2 0 (2 * u) u 0 = u • mat2 0 2 1 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
  have hZ : mat2 0 u (2 * u) 0 = u • mat2 0 1 2 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
  rw [hX, hY, hZ]
  refine IsFermatPowTwoEq.smul_scalar ?_ u
  obtain ⟨hR2, hS2, hT2, -⟩ := thm2_7_base_matrices
  rw [isFermatPowTwoEq_iff, pow_mul, pow_mul, pow_mul, hR2, hS2, hT2, two_nsmul]

/-- For every even $n \in \mathbb{N}$, the Diophantine equation $X^n + Y^n = 2Z^n$ has infinitely
many solutions in $M_2(\mathbb{Z})$. -/
theorem cor2_8_even_pow_infinite_solutions {n : ℕ} (hn : Even n) :
    {T : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ |
      IsFermatPowTwoEq n T.1 T.2.1 T.2.2}.Infinite := by
  obtain ⟨m, rfl⟩ := hn
  rw [← two_mul]
  refine infinite_isFermatPowTwoEq_of_ne_zero
    (X := mat2 1 1 1 (-1)) (Y := mat2 0 2 1 0) (Z := mat2 0 1 2 0) ?_ (Or.inl ?_)
  · simpa only [one_smul, mul_one] using cor2_8_even_pow_family m 1
  · intro h0
    have h00 : (1 : ℤ) = 0 := congr_fun (congr_fun h0 0) 0
    norm_num at h00

end InfiniteFamilies

end Papers.arxiv_2609_32374
