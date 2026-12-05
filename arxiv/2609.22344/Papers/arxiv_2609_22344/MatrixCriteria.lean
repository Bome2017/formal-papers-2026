module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shazali Abdalla Fadul, "A Criterion for
   classifying Elliptic curve that are unsolvable in the set integers", arXiv:2609.22344 (v1),
   https://arxiv.org/abs/2609.22344v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2609_22344.CurveCriteria

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear-System Matrix Constructions for Unsolvable Cubic Curve Families

This module formalizes Section 5 ("Matrix Construction and Solutions to the Curve") of
Shazali Abdalla Fadul, *A Criterion for classifying Elliptic curves that are unsolvable in the
set integers $\mathbb{Z}^+$* (`arXiv:2609.22344v1`).

## Main declarations

- `Papers.arxiv_2609_22344.coeffMatrix3x4`: the $3 \times 4$ integer coefficient matrix
  governing a single cubic curve $E_s$.
- `Papers.arxiv_2609_22344.posIntCubicPoints_eq_empty_of_mulVec_coeffMatrix3x4`,
  `Papers.arxiv_2609_22344.posIntCubicPoints_family_eq_empty_of_mulVec_coeffMatrix3x4`:
  every solution $s \in \mathbb{Z}^4$ of the $3 \times 4$ linear system yields a cubic curve
  $E_s$ with $E_s(\mathbb{Z}^+) = \emptyset$.
- `Papers.arxiv_2609_22344.coeffMatrix3x7`,
  `Papers.arxiv_2609_22344.posIntCubicPoints_eq_empty_of_mulVec_coeffMatrix3x7`,
  `Papers.arxiv_2609_22344.posIntCubicPoints_family_eq_empty_of_mulVec_coeffMatrix3x7`:
  extension to $3 \times 7$ linear systems with auxiliary congruence-perturbation columns.
- `Papers.arxiv_2609_22344.coeffMatrix6x4`,
  `Papers.arxiv_2609_22344.posIntCubicPoints_pair_eq_empty_of_mulVec_coeffMatrix6x4`,
  `Papers.arxiv_2609_22344.posIntCubicPoints_pair_family_eq_empty_of_mulVec_coeffMatrix6x4`:
  the $6 \times 4$ coupled linear system governing a pair of cubic curves $(E_s, C_s)$ with
  $E_s(\mathbb{Z}^+) = \emptyset$ and $C_s(\mathbb{Z}^+) = \emptyset$.
- `Papers.arxiv_2609_22344.posIntCubicPoints_pair_eq_empty_of_mulVec_coeffMatrix6x4_unit`,
  `Papers.arxiv_2609_22344.posIntCubicPoints_pair_family_eq_empty_of_mulVec_coeffMatrix6x4_unit`:
  specialization to right-hand side $(1, -1, -1, 1, -1, -1)^T$.

## Source correspondence

- `main__2_.tex` (`\label{thm9}`, lines 390–409):
  `Papers.arxiv_2609_22344.coeffMatrix3x4`,
  `Papers.arxiv_2609_22344.posIntCubicPoints_eq_empty_of_mulVec_coeffMatrix3x4`,
  `Papers.arxiv_2609_22344.posIntCubicPoints_family_eq_empty_of_mulVec_coeffMatrix3x4`.
- `main__2_.tex` (`\label{thm10}`, lines 446–462):
  `Papers.arxiv_2609_22344.coeffMatrix3x7`,
  `Papers.arxiv_2609_22344.posIntCubicPoints_eq_empty_of_mulVec_coeffMatrix3x7`,
  `Papers.arxiv_2609_22344.posIntCubicPoints_family_eq_empty_of_mulVec_coeffMatrix3x7`.
- `main__2_.tex` (`\label{thm11}`, lines 508–533):
  `Papers.arxiv_2609_22344.coeffMatrix6x4`,
  `Papers.arxiv_2609_22344.posIntCubicPoints_pair_eq_empty_of_mulVec_coeffMatrix6x4`,
  `Papers.arxiv_2609_22344.posIntCubicPoints_pair_family_eq_empty_of_mulVec_coeffMatrix6x4`.
- `main__2_.tex` (`\label{thm12}`, lines 547–572):
  `Papers.arxiv_2609_22344.posIntCubicPoints_pair_eq_empty_of_mulVec_coeffMatrix6x4_unit`,
  `Papers.arxiv_2609_22344.posIntCubicPoints_pair_family_eq_empty_of_mulVec_coeffMatrix6x4_unit`.

## Formalization Notes

- In `\label{thm10}` (`main__2_.tex`, line 447), the prose labels the matrix dimensions as
  $M_{4 \times 3}(\mathbb{Z})$ and $S \subset \mathbb{Z}^4$ (and line 492 writes
  $M_{7 \times 3}(\mathbb{Z})$), whereas the displayed linear system (lines 449–456) and
  curves (lines 457–460) explicitly use a $3 \times 7$ matrix acting on $\mathbb{Z}^7$.
- In `\label{thm11}` (`main__2_.tex`, line 509) and `\label{thm12}` (line 548), the prose labels
  the matrix dimensions as $M_{4 \times 6}(\mathbb{Z})$, whereas the displayed linear systems
  (lines 511–520 and 550–559) explicitly use a $6 \times 4$ matrix acting on $\mathbb{Z}^4$.
- In `\label{thm9}`–`\label{thm12}`, the paper denotes a finite indexed list of solutions by
  $S = \{s_1, \dots, s_N\}$ and writes $\{E_{s_i}(\mathbb{Z}^+)\}_{i=1}^N = \emptyset$ to mean
  that every solution yields an empty positive-integer point set; both the universal statement
  over all integer solutions and the finite-family formulation are formalized below.
-/

public section

namespace Papers.arxiv_2609_22344

open scoped Matrix

/-! ### $3 \times 4$ linear system (Theorem 9) -/

/-- The $3 \times 4$ integer matrix
$$\begin{pmatrix}
a_{11} & -a_{12} & a_{13} & -a_{14} \\
a_{21} & -a_{22} & a_{23} & 0 \\
-3a_{31} & 0 & a_{33} & 0
\end{pmatrix}.$$ -/
def coeffMatrix3x4 (a11 a12 a13 a14 a21 a22 a23 a31 a33 : ℤ) : Matrix (Fin 3) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a11
    | 0, 1 => -a12
    | 0, 2 => a13
    | 0, 3 => -a14
    | 1, 0 => a21
    | 1, 1 => -a22
    | 1, 2 => a23
    | 1, 3 => 0
    | 2, 0 => -3 * a31
    | 2, 1 => 0
    | 2, 2 => a33
    | 2, 3 => 0

/-- Componentwise characterization of `coeffMatrix3x4 *ᵥ c = ![b₀, b₁, b₂]`. -/
theorem mulVec_coeffMatrix3x4_iff (a11 a12 a13 a14 a21 a22 a23 a31 a33 : ℤ)
    (c : Fin 4 → ℤ) (b0 b1 b2 : ℤ) :
    coeffMatrix3x4 a11 a12 a13 a14 a21 a22 a23 a31 a33 *ᵥ c = ![b0, b1, b2] ↔
      a11 * c 0 - a12 * c 1 + a13 * c 2 - a14 * c 3 = b0 ∧
      a21 * c 0 - a22 * c 1 + a23 * c 2 = b1 ∧
      -3 * a31 * c 0 + a33 * c 2 = b2 := by
  rw [funext_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [coeffMatrix3x4, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_four] at h0 h1 h2
    dsimp at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;>
      simp only [coeffMatrix3x4, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four] <;>
      dsimp <;>
      linarith

/-- For every integer solution $s = (c_1, c_2, c_3, c_4)$ of the $3 \times 4$ linear system with
$a_{11} = a_{21} = a_{31}$, $a_{12} = a_{22}$, and $a_{13} = a_{23} = a_{33}$, the cubic curve
$E_s : Y^2 = a_{11} c_1 X^3 + a_{12} c_2 X^2 + a_{13} c_3 X + a_{14} c_4$ satisfies
$E_s(\mathbb{Z}^+) = \emptyset$. -/
theorem posIntCubicPoints_eq_empty_of_mulVec_coeffMatrix3x4
    {a11 a12 a13 a14 a21 a22 a23 a31 a33 k u t : ℤ}
    (hk_odd : Odd k) (hk_primes : ∀ p : ℕ, p.Prime → p ∣ k.natAbs → p % 4 = 1)
    (ha1 : a11 = a21 ∧ a11 = a31) (ha2 : a12 = a22) (ha3 : a13 = a23 ∧ a13 = a33)
    {c : Fin 4 → ℤ}
    (hc : coeffMatrix3x4 a11 a12 a13 a14 a21 a22 a23 a31 a33 *ᵥ c =
      ![k ^ 2, 4 * u - 1, 4 * t - 1]) :
    posIntCubicPoints (a11 * c 0) (a12 * c 1) (a13 * c 2) (a14 * c 3) = ∅ := by
  obtain ⟨h0, h1, h2⟩ :=
    (mulVec_coeffMatrix3x4_iff a11 a12 a13 a14 a21 a22 a23 a31 a33 c _ _ _).1 hc
  rcases ha1 with ⟨rfl, rfl⟩
  subst ha2
  rcases ha3 with ⟨rfl, rfl⟩
  refine posIntCubicPoints_eq_empty hk_odd hk_primes ?_ ?_ ?_
  · have h_eq : -3 * (a11 * c 0) + a13 * c 2 = 4 * t - 1 := by linarith
    omega
  · have h_eq : a11 * c 0 - a12 * c 1 + a13 * c 2 = 4 * u - 1 := by linarith
    omega
  · linarith

/-- Finite-family formulation of `posIntCubicPoints_eq_empty_of_mulVec_coeffMatrix3x4`: for any
indexed collection $\{s_i\}_{i=1}^N$ of integer solutions, every curve $E_{s_i}$ has
$E_{s_i}(\mathbb{Z}^+) = \emptyset$. -/
theorem posIntCubicPoints_family_eq_empty_of_mulVec_coeffMatrix3x4
    {a11 a12 a13 a14 a21 a22 a23 a31 a33 k u t : ℤ}
    (hk_odd : Odd k) (hk_primes : ∀ p : ℕ, p.Prime → p ∣ k.natAbs → p % 4 = 1)
    (ha1 : a11 = a21 ∧ a11 = a31) (ha2 : a12 = a22) (ha3 : a13 = a23 ∧ a13 = a33)
    {N : ℕ} (s : Fin N → (Fin 4 → ℤ))
    (hs : ∀ i, coeffMatrix3x4 a11 a12 a13 a14 a21 a22 a23 a31 a33 *ᵥ s i =
      ![k ^ 2, 4 * u - 1, 4 * t - 1]) (i : Fin N) :
    posIntCubicPoints (a11 * s i 0) (a12 * s i 1) (a13 * s i 2) (a14 * s i 3) = ∅ :=
  posIntCubicPoints_eq_empty_of_mulVec_coeffMatrix3x4 hk_odd hk_primes ha1 ha2 ha3 (hs i)

/-! ### $3 \times 7$ extended linear system (Theorem 10) -/

/-- The $3 \times 7$ integer matrix with congruence-preserving perturbation columns
$$\begin{pmatrix}
a_{11} & -a_{12} & a_{13} & -a_{14} & 0 & 0 & 0 \\
a_{21} & -a_{22} & a_{23} & 0 & 4a_{25} & 4a_{26} & 4a_{37} \\
-3a_{31} & 0 & a_{33} & 0 & 4a_{35} & 4a_{36} & 4a_{37}
\end{pmatrix}.$$ -/
def coeffMatrix3x7 (a11 a12 a13 a14 a21 a22 a23 a25 a26 a31 a33 a35 a36 a37 : ℤ) :
    Matrix (Fin 3) (Fin 7) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a11
    | 0, 1 => -a12
    | 0, 2 => a13
    | 0, 3 => -a14
    | 0, 4 => 0
    | 0, 5 => 0
    | 0, 6 => 0
    | 1, 0 => a21
    | 1, 1 => -a22
    | 1, 2 => a23
    | 1, 3 => 0
    | 1, 4 => 4 * a25
    | 1, 5 => 4 * a26
    | 1, 6 => 4 * a37
    | 2, 0 => -3 * a31
    | 2, 1 => 0
    | 2, 2 => a33
    | 2, 3 => 0
    | 2, 4 => 4 * a35
    | 2, 5 => 4 * a36
    | 2, 6 => 4 * a37

/-- Componentwise characterization of `coeffMatrix3x7 *ᵥ c = ![b₀, b₁, b₂]`. -/
theorem mulVec_coeffMatrix3x7_iff
    (a11 a12 a13 a14 a21 a22 a23 a25 a26 a31 a33 a35 a36 a37 : ℤ)
    (c : Fin 7 → ℤ) (b0 b1 b2 : ℤ) :
    coeffMatrix3x7 a11 a12 a13 a14 a21 a22 a23 a25 a26 a31 a33 a35 a36 a37 *ᵥ c =
      ![b0, b1, b2] ↔
        a11 * c 0 - a12 * c 1 + a13 * c 2 - a14 * c 3 = b0 ∧
        a21 * c 0 - a22 * c 1 + a23 * c 2 + 4 * a25 * c 4 + 4 * a26 * c 5 + 4 * a37 * c 6 = b1 ∧
        -3 * a31 * c 0 + a33 * c 2 + 4 * a35 * c 4 + 4 * a36 * c 5 + 4 * a37 * c 6 = b2 := by
  rw [funext_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [coeffMatrix3x7, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_seven] at h0 h1 h2
    dsimp at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;>
      simp only [coeffMatrix3x7, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.sum_univ_seven] <;>
      dsimp <;>
      linarith

/-- For every integer solution $s = (c_1, \dots, c_7) \in \mathbb{Z}^7$ of the $3 \times 7$
linear system with $a_{11} = a_{21} = a_{31}$, $a_{12} = a_{22}$, and $a_{13} = a_{23} = a_{33}$,
the cubic curve $E_s : Y^2 = a_{11} c_1 X^3 + a_{12} c_2 X^2 + a_{13} c_3 X + a_{14} c_4$
satisfies $E_s(\mathbb{Z}^+) = \emptyset$. -/
theorem posIntCubicPoints_eq_empty_of_mulVec_coeffMatrix3x7
    {a11 a12 a13 a14 a21 a22 a23 a25 a26 a31 a33 a35 a36 a37 k u t : ℤ}
    (hk_odd : Odd k) (hk_primes : ∀ p : ℕ, p.Prime → p ∣ k.natAbs → p % 4 = 1)
    (ha1 : a11 = a21 ∧ a11 = a31) (ha2 : a12 = a22) (ha3 : a13 = a23 ∧ a13 = a33)
    {c : Fin 7 → ℤ}
    (hc : coeffMatrix3x7 a11 a12 a13 a14 a21 a22 a23 a25 a26 a31 a33 a35 a36 a37 *ᵥ c =
      ![k ^ 2, 4 * u - 1, 4 * t - 1]) :
    posIntCubicPoints (a11 * c 0) (a12 * c 1) (a13 * c 2) (a14 * c 3) = ∅ := by
  obtain ⟨h0, h1, h2⟩ :=
    (mulVec_coeffMatrix3x7_iff a11 a12 a13 a14 a21 a22 a23 a25 a26 a31 a33 a35 a36 a37 c _ _ _).1
      hc
  rcases ha1 with ⟨rfl, rfl⟩
  subst ha2
  rcases ha3 with ⟨rfl, rfl⟩
  refine posIntCubicPoints_eq_empty hk_odd hk_primes ?_ ?_ ?_
  · have h_eq : -3 * (a11 * c 0) + a13 * c 2 =
        4 * (t - a35 * c 4 - a36 * c 5 - a37 * c 6) - 1 := by linarith
    omega
  · have h_eq : a11 * c 0 - a12 * c 1 + a13 * c 2 =
        4 * (u - a25 * c 4 - a26 * c 5 - a37 * c 6) - 1 := by linarith
    omega
  · linarith

/-- Finite-family formulation of `posIntCubicPoints_eq_empty_of_mulVec_coeffMatrix3x7`. -/
theorem posIntCubicPoints_family_eq_empty_of_mulVec_coeffMatrix3x7
    {a11 a12 a13 a14 a21 a22 a23 a25 a26 a31 a33 a35 a36 a37 k u t : ℤ}
    (hk_odd : Odd k) (hk_primes : ∀ p : ℕ, p.Prime → p ∣ k.natAbs → p % 4 = 1)
    (ha1 : a11 = a21 ∧ a11 = a31) (ha2 : a12 = a22) (ha3 : a13 = a23 ∧ a13 = a33)
    {N : ℕ} (s : Fin N → (Fin 7 → ℤ))
    (hs : ∀ i, coeffMatrix3x7 a11 a12 a13 a14 a21 a22 a23 a25 a26 a31 a33 a35 a36 a37 *ᵥ s i =
      ![k ^ 2, 4 * u - 1, 4 * t - 1]) (i : Fin N) :
    posIntCubicPoints (a11 * s i 0) (a12 * s i 1) (a13 * s i 2) (a14 * s i 3) = ∅ :=
  posIntCubicPoints_eq_empty_of_mulVec_coeffMatrix3x7 hk_odd hk_primes ha1 ha2 ha3 (hs i)

/-! ### $6 \times 4$ coupled linear system for curve pairs (Theorems 11 and 12) -/

/-- The $6 \times 4$ integer matrix coupling two $3 \times 4$ curve systems
$$\begin{pmatrix}
a_{11} & -a_{12} & a_{13} & -a_{14} \\
a_{21} & -a_{22} & a_{23} & 0 \\
-3a_{31} & 0 & a_{33} & 0 \\
a_{41} & -a_{42} & a_{43} & -a_{44} \\
a_{51} & -a_{52} & a_{53} & 0 \\
-3a_{61} & 0 & a_{63} & 0
\end{pmatrix}.$$ -/
def coeffMatrix6x4 (a11 a12 a13 a14 a21 a22 a23 a31 a33 a41 a42 a43 a44 a51 a52 a53 a61 a63 : ℤ) :
    Matrix (Fin 6) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a11
    | 0, 1 => -a12
    | 0, 2 => a13
    | 0, 3 => -a14
    | 1, 0 => a21
    | 1, 1 => -a22
    | 1, 2 => a23
    | 1, 3 => 0
    | 2, 0 => -3 * a31
    | 2, 1 => 0
    | 2, 2 => a33
    | 2, 3 => 0
    | 3, 0 => a41
    | 3, 1 => -a42
    | 3, 2 => a43
    | 3, 3 => -a44
    | 4, 0 => a51
    | 4, 1 => -a52
    | 4, 2 => a53
    | 4, 3 => 0
    | 5, 0 => -3 * a61
    | 5, 1 => 0
    | 5, 2 => a63
    | 5, 3 => 0

/-- Componentwise characterization of `coeffMatrix6x4 *ᵥ c = ![b₀, b₁, b₂, b₃, b₄, b₅]`. -/
theorem mulVec_coeffMatrix6x4_iff
    (a11 a12 a13 a14 a21 a22 a23 a31 a33 a41 a42 a43 a44 a51 a52 a53 a61 a63 : ℤ)
    (c : Fin 4 → ℤ) (b0 b1 b2 b3 b4 b5 : ℤ) :
    coeffMatrix6x4 a11 a12 a13 a14 a21 a22 a23 a31 a33 a41 a42 a43 a44 a51 a52 a53 a61 a63 *ᵥ c =
      ![b0, b1, b2, b3, b4, b5] ↔
        coeffMatrix3x4 a11 a12 a13 a14 a21 a22 a23 a31 a33 *ᵥ c = ![b0, b1, b2] ∧
        coeffMatrix3x4 a41 a42 a43 a44 a51 a52 a53 a61 a63 *ᵥ c = ![b3, b4, b5] := by
  rw [mulVec_coeffMatrix3x4_iff, mulVec_coeffMatrix3x4_iff, funext_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    simp only [coeffMatrix6x4, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_four] at h0 h1 h2 h3 h4 h5
    dsimp at h0 h1 h2 h3 h4 h5
    exact ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩⟩
  · rintro ⟨⟨h0, h1, h2⟩, ⟨h3, h4, h5⟩⟩ i
    fin_cases i <;>
      simp only [coeffMatrix6x4, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four] <;>
      dsimp <;>
      linarith

/-- For every integer solution $s = (c_1, c_2, c_3, c_4) \in \mathbb{Z}^4$ of the coupled
$6 \times 4$ linear system, both cubic curves
$E_s : Y^2 = a_{11} c_1 X^3 + a_{12} c_2 X^2 + a_{13} c_3 X + a_{14} c_4$ and
$C_s : Y^2 = a_{41} c_1 X^3 + a_{42} c_2 X^2 + a_{43} c_3 X + a_{44} c_4$ satisfy
$E_s(\mathbb{Z}^+) = \emptyset$ and $C_s(\mathbb{Z}^+) = \emptyset$. -/
theorem posIntCubicPoints_pair_eq_empty_of_mulVec_coeffMatrix6x4
    {a11 a12 a13 a14 a21 a22 a23 a31 a33 a41 a42 a43 a44 a51 a52 a53 a61 a63 k u t a s r : ℤ}
    (hk_odd : Odd k) (hk_primes : ∀ p : ℕ, p.Prime → p ∣ k.natAbs → p % 4 = 1)
    (ha_odd : Odd a) (ha_primes : ∀ p : ℕ, p.Prime → p ∣ a.natAbs → p % 4 = 1)
    (ha1 : a11 = a21 ∧ a11 = a31) (ha2 : a12 = a22) (ha3 : a13 = a23 ∧ a13 = a33)
    (ha4 : a41 = a51 ∧ a41 = a61) (ha5 : a42 = a52) (ha6 : a43 = a53 ∧ a43 = a63)
    {c : Fin 4 → ℤ}
    (hc : coeffMatrix6x4 a11 a12 a13 a14 a21 a22 a23 a31 a33 a41 a42 a43 a44 a51 a52 a53 a61 a63 *ᵥ
      c = ![k ^ 2, 4 * u - 1, 4 * t - 1, a ^ 2, 4 * s - 1, 4 * r - 1]) :
    posIntCubicPoints (a11 * c 0) (a12 * c 1) (a13 * c 2) (a14 * c 3) = ∅ ∧
      posIntCubicPoints (a41 * c 0) (a42 * c 1) (a43 * c 2) (a44 * c 3) = ∅ := by
  obtain ⟨hc1, hc2⟩ :=
    (mulVec_coeffMatrix6x4_iff a11 a12 a13 a14 a21 a22 a23 a31 a33
      a41 a42 a43 a44 a51 a52 a53 a61 a63 c _ _ _ _ _ _).1 hc
  exact ⟨posIntCubicPoints_eq_empty_of_mulVec_coeffMatrix3x4 hk_odd hk_primes ha1 ha2 ha3 hc1,
    posIntCubicPoints_eq_empty_of_mulVec_coeffMatrix3x4 ha_odd ha_primes ha4 ha5 ha6 hc2⟩

/-- Finite-family formulation of `posIntCubicPoints_pair_eq_empty_of_mulVec_coeffMatrix6x4`. -/
theorem posIntCubicPoints_pair_family_eq_empty_of_mulVec_coeffMatrix6x4
    {a11 a12 a13 a14 a21 a22 a23 a31 a33 a41 a42 a43 a44 a51 a52 a53 a61 a63 k u t a s r : ℤ}
    (hk_odd : Odd k) (hk_primes : ∀ p : ℕ, p.Prime → p ∣ k.natAbs → p % 4 = 1)
    (ha_odd : Odd a) (ha_primes : ∀ p : ℕ, p.Prime → p ∣ a.natAbs → p % 4 = 1)
    (ha1 : a11 = a21 ∧ a11 = a31) (ha2 : a12 = a22) (ha3 : a13 = a23 ∧ a13 = a33)
    (ha4 : a41 = a51 ∧ a41 = a61) (ha5 : a42 = a52) (ha6 : a43 = a53 ∧ a43 = a63)
    {N : ℕ} (sol : Fin N → (Fin 4 → ℤ))
    (hsol : ∀ i,
      coeffMatrix6x4 a11 a12 a13 a14 a21 a22 a23 a31 a33 a41 a42 a43 a44 a51 a52 a53 a61 a63 *ᵥ
        sol i = ![k ^ 2, 4 * u - 1, 4 * t - 1, a ^ 2, 4 * s - 1, 4 * r - 1])
    (i : Fin N) :
    posIntCubicPoints (a11 * sol i 0) (a12 * sol i 1) (a13 * sol i 2) (a14 * sol i 3) = ∅ ∧
      posIntCubicPoints (a41 * sol i 0) (a42 * sol i 1) (a43 * sol i 2) (a44 * sol i 3) = ∅ :=
  posIntCubicPoints_pair_eq_empty_of_mulVec_coeffMatrix6x4
    hk_odd hk_primes ha_odd ha_primes ha1 ha2 ha3 ha4 ha5 ha6 (hsol i)

/-- Specialization of the $6 \times 4$ matrix criterion to right-hand side
$(1, -1, -1, 1, -1, -1)^T$ ($k = a = 1$ and $u = t = s = r = 0$). -/
theorem posIntCubicPoints_pair_eq_empty_of_mulVec_coeffMatrix6x4_unit
    {a11 a12 a13 a14 a21 a22 a23 a31 a33 a41 a42 a43 a44 a51 a52 a53 a61 a63 : ℤ}
    (ha1 : a11 = a21 ∧ a11 = a31) (ha2 : a12 = a22) (ha3 : a13 = a23 ∧ a13 = a33)
    (ha4 : a41 = a51 ∧ a41 = a61) (ha5 : a42 = a52) (ha6 : a43 = a53 ∧ a43 = a63)
    {c : Fin 4 → ℤ}
    (hc : coeffMatrix6x4 a11 a12 a13 a14 a21 a22 a23 a31 a33 a41 a42 a43 a44 a51 a52 a53 a61 a63 *ᵥ
      c = ![1, -1, -1, 1, -1, -1]) :
    posIntCubicPoints (a11 * c 0) (a12 * c 1) (a13 * c 2) (a14 * c 3) = ∅ ∧
      posIntCubicPoints (a41 * c 0) (a42 * c 1) (a43 * c 2) (a44 * c 3) = ∅ := by
  have h1 : ∀ p : ℕ, p.Prime → p ∣ (1 : ℤ).natAbs → p % 4 = 1 := fun _ hp hdvd ↦
    False.elim (hp.not_dvd_one hdvd)
  have hc' : coeffMatrix6x4 a11 a12 a13 a14 a21 a22 a23 a31 a33
      a41 a42 a43 a44 a51 a52 a53 a61 a63 *ᵥ c =
      ![(1 : ℤ) ^ 2, 4 * 0 - 1, 4 * 0 - 1, (1 : ℤ) ^ 2, 4 * 0 - 1, 4 * 0 - 1] := by
    simpa using hc
  exact posIntCubicPoints_pair_eq_empty_of_mulVec_coeffMatrix6x4
    odd_one h1 odd_one h1 ha1 ha2 ha3 ha4 ha5 ha6 hc'

/-- Finite-family formulation of `posIntCubicPoints_pair_eq_empty_of_mulVec_coeffMatrix6x4_unit`. -/
theorem posIntCubicPoints_pair_family_eq_empty_of_mulVec_coeffMatrix6x4_unit
    {a11 a12 a13 a14 a21 a22 a23 a31 a33 a41 a42 a43 a44 a51 a52 a53 a61 a63 : ℤ}
    (ha1 : a11 = a21 ∧ a11 = a31) (ha2 : a12 = a22) (ha3 : a13 = a23 ∧ a13 = a33)
    (ha4 : a41 = a51 ∧ a41 = a61) (ha5 : a42 = a52) (ha6 : a43 = a53 ∧ a43 = a63)
    {N : ℕ} (sol : Fin N → (Fin 4 → ℤ))
    (hsol : ∀ i,
      coeffMatrix6x4 a11 a12 a13 a14 a21 a22 a23 a31 a33 a41 a42 a43 a44 a51 a52 a53 a61 a63 *ᵥ
        sol i = ![1, -1, -1, 1, -1, -1])
    (i : Fin N) :
    posIntCubicPoints (a11 * sol i 0) (a12 * sol i 1) (a13 * sol i 2) (a14 * sol i 3) = ∅ ∧
      posIntCubicPoints (a41 * sol i 0) (a42 * sol i 1) (a43 * sol i 2) (a44 * sol i 3) = ∅ :=
  posIntCubicPoints_pair_eq_empty_of_mulVec_coeffMatrix6x4_unit ha1 ha2 ha3 ha4 ha5 ha6 (hsol i)

/-! ### Non-vacuity benchmark instance -/

/-- Non-vacuity witness for the coupled $6 \times 4$ matrix criterion: the solution vector
$c = (1, 1, 1, 1)^T$ satisfies the unit right-hand side system and produces two distinct cubic
curves $E_c : Y^2 = X^3 + 4X^2 + 2X - 2$ and $C_c : Y^2 = 3X^3 + 12X^2 + 8X - 2$ with
$E_c(\mathbb{Z}^+) = \emptyset$ and $C_c(\mathbb{Z}^+) = \emptyset$. -/
theorem coeffMatrix6x4_unit_nonvacuous :
    posIntCubicPoints 1 4 2 (-2) = ∅ ∧ posIntCubicPoints 3 12 8 (-2) = ∅ := by
  have hc : coeffMatrix6x4 1 4 2 (-2) 1 4 2 1 2 3 12 8 (-2) 3 12 8 3 8 *ᵥ ![1, 1, 1, 1] =
      ![1, -1, -1, 1, -1, -1] := by
    rw [mulVec_coeffMatrix6x4_iff, mulVec_coeffMatrix3x4_iff, mulVec_coeffMatrix3x4_iff]
    norm_num
  simpa using posIntCubicPoints_pair_eq_empty_of_mulVec_coeffMatrix6x4_unit
    ⟨rfl, rfl⟩ rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl ⟨rfl, rfl⟩ hc

end Papers.arxiv_2609_22344
