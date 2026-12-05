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
public import PaperLib.LinearAlgebra.Matrix.TridiagonalSpectrum
public import Papers.arxiv_2608_27887.KacMatrixRealizations
public import Papers.arxiv_2608_27887.SignAlternation
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Centrosymmetric Tridiagonal Counterexample and Low-Dimensional Zonotope Examples

This module formalizes two concrete components of Jang Soo Kim, Victor Reiner, and Laura
Schoenzeit, *Note on adjacency spectra for twice punctured hypercubes* (`arXiv:2608.27887v1`):

1. **Centrosymmetric $4 \times 4$ tridiagonal interlacing criterion and counterexample**:
   For positive parameters $a, b, c > 0$, the zero-diagonal centrosymmetric tridiagonal matrix
   $$
   A = \begin{bmatrix}
     0 & a & 0 & 0 \\
     c & 0 & b & 0 \\
     0 & b & 0 & c \\
     0 & 0 & a & 0
   \end{bmatrix}
   $$
   and its central $2 \times 2$ principal submatrix
   $B = \begin{bmatrix} 0 & b \\ b & 0 \end{bmatrix}$ have characteristic polynomials
   $(X^2 - b X - a c)(X^2 + b X - a c)$ and $(X - b)(X + b)$. The unique positive root $b$ of
   $\det(X I_2 - B)$ strictly interlaces the two positive roots of $\det(X I_4 - A)$ if and only
   if $\sqrt{a c / 2} < b$. At $(a, b, c) = (2, 1, 2)$, this fails,
   showing that positive-root strict interlacing requires entry inequalities beyond zero diagonal,
   positive off-diagonals, and centrosymmetry. At $(a, b, c) = (3, 2, 1)$, $A$ recovers the $n = 3$
   Kac matrix $K$ and satisfies positive-root strict interlacing.
2. **Hexagon ($n = 3$) and rhombic dodecahedron ($n = 4$) examples**:
   Explicit graph isomorphism $\hat{\hat{Q}}_3 \cong C_6$ tracing the hexagon cycle
   `100 — 110 — 010 — 011 — 001 — 101 — 100`, vertex counts and regularity properties, and explicit
   closed-form factorizations of $K(X), L(X), M(X)$ for $n = 3$ and $n = 4$.

## Main declarations (all in `namespace Papers.arxiv_2608_27887`)
- **Centrosymmetric $4 \times 4$ tridiagonal family and positive-root interlacing**:
  `remarkTridiagonalFour`, `isTridiagonal_remarkTridiagonalFour`, `remarkTridiagonalFour_rev`,
  `remarkTridiagonalTwo`, `interiorCore_remarkTridiagonalFour`, `charpoly_remarkTridiagonalTwo`,
  `charpoly_remarkTridiagonalFour`, `remarkPosRootLower`, `remarkPosRootUpper`,
  `remarkPosRootLower_pos`, `remarkPosRootLower_lt_remarkPosRootUpper`, `lt_remarkPosRootUpper`,
  `filter_pos_roots_charpoly_remarkTridiagonalTwo`,
  `filter_pos_roots_charpoly_remarkTridiagonalFour`, `remarkPosRootLower_lt_iff`,
  `strictlyInterlaces_posRoots_remarkTridiagonal_iff`,
  `not_strictlyInterlaces_posRoots_remarkTridiagonal_two_one_two`,
  `remarkTridiagonalFour_three_two_one_eq_kacMatrixTranspose`,
  `strictlyInterlaces_posRoots_remarkTridiagonal_three_two_one`.
- **Hexagon ($n = 3$) and rhombic dodecahedron ($n = 4$) examples**:
  `hexagonCycleCoord`, `hexagonCycleVertex`, `hexagonCycleIndex`,
  `twicePuncturedZModCubeThreeEquivFinSix`, `twicePuncturedHypercubeGraphThreeIsoCycleSix`,
  `card_twicePuncturedZModCube_three`, `isRegularOfDegree_twicePuncturedHypercubeGraph_three`,
  `card_twicePuncturedZModCube_four`, `kacCharpoly_three`, `puncturedKacCharpoly_three`,
  `twicePuncturedKacCharpoly_three`, `kacCharpoly_four`, `puncturedKacCharpoly_four`,
  `twicePuncturedKacCharpoly_four`, `charpoly_twicePuncturedRadialAdjEnd_three`,
  `charpoly_twicePuncturedRadialAdjEnd_four`.

## Source correspondence
Corresponds to `hypercube_spectra.tex` (`arXiv:2608.27887v1`):
- Section 1 (`\label{sec:intro}`, lines 128–273): hexagon $Z_2$ ($\hat{\hat{Q}}_3 \cong C_6$) and
  rhombic dodecahedron $Z_3$ ($\hat{\hat{Q}}_4$), together with the explicit $n = 3$ and $n = 4$
  radial polynomials $K(X), L(X), M(X)$.
- Section 4, Remark 7 (lines 832–853): $4 \times 4$ centrosymmetric zero-diagonal tridiagonal
  family $A$, central $2 \times 2$ submatrix $B$, positive-root strict interlacing criterion
  $b > \sqrt{a c / 2}$, and failure witness.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2608_27887

open Finset Matrix Polynomial SimpleGraph

/-! ### 1. Centrosymmetric $4 \times 4$ Tridiagonal Family and Positive-Root Interlacing -/

section RemarkTridiagonal

/-- The $4 \times 4$ zero-diagonal centrosymmetric tridiagonal matrix with rows $(0, a, 0, 0)$,
$(c, 0, b, 0)$, $(0, b, 0, c)$, and $(0, 0, a, 0)$. -/
def remarkTridiagonalFour (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 2) then a
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then b
    else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) then c
    else 0

/-- Definitional equation for `remarkTridiagonalFour`. -/
theorem remarkTridiagonalFour_def (a b c : ℝ) :
    remarkTridiagonalFour a b c =
      Matrix.of fun i j ↦
        if (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 2) then a
        else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then b
        else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) then c
        else 0 := rfl

@[simp, grind =]
theorem remarkTridiagonalFour_apply (a b c : ℝ) (i j : Fin 4) :
    remarkTridiagonalFour a b c i j =
      if (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 2) then a
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then b
      else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) then c
      else 0 := rfl

/-- Presentation of `remarkTridiagonalFour` as a `Matrix.tridiagonalMatrix` with subdiagonal
$(c, b, a)$, zero diagonal, and superdiagonal $(a, b, c)$. -/
theorem remarkTridiagonalFour_eq_tridiagonalMatrix (a b c : ℝ) :
    remarkTridiagonalFour a b c =
      tridiagonalMatrix
        (fun j ↦ if j = 0 then c else if j = 1 then b else a)
        (fun _ ↦ 0)
        (fun i ↦ if i = 0 then a else if i = 1 then b else c) 4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every `remarkTridiagonalFour a b c` is tridiagonal. -/
@[simp]
theorem isTridiagonal_remarkTridiagonalFour (a b c : ℝ) :
    (remarkTridiagonalFour a b c).IsTridiagonal := by
  rw [remarkTridiagonalFour_eq_tridiagonalMatrix]
  exact isTridiagonal_tridiagonalMatrix _ _ _ _

/-- **Centrosymmetry of `remarkTridiagonalFour`.** Reversing both row and column indices via
`Fin.rev` leaves `remarkTridiagonalFour a b c` invariant. -/
@[grind =]
theorem remarkTridiagonalFour_rev (a b c : ℝ) (i j : Fin 4) :
    remarkTridiagonalFour a b c i.rev j.rev = remarkTridiagonalFour a b c i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- The $2 \times 2$ zero-diagonal symmetric matrix $\begin{bmatrix} 0 & b \\ b & 0 \end{bmatrix}$
forming the central principal submatrix of `remarkTridiagonalFour a b c`. -/
def remarkTridiagonalTwo (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j then b else 0

/-- Definitional equation for `remarkTridiagonalTwo`. -/
theorem remarkTridiagonalTwo_def (b : ℝ) :
    remarkTridiagonalTwo b = Matrix.of fun i j ↦ if i ≠ j then b else 0 := rfl

@[simp, grind =]
theorem remarkTridiagonalTwo_apply (b : ℝ) (i j : Fin 2) :
    remarkTridiagonalTwo b i j = if i ≠ j then b else 0 := rfl

/-- Every `remarkTridiagonalTwo b` is tridiagonal. -/
@[simp]
theorem isTridiagonal_remarkTridiagonalTwo (b : ℝ) :
    (remarkTridiagonalTwo b).IsTridiagonal := by
  rw [isTridiagonal_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Deleting the first and last row and column of `remarkTridiagonalFour a b c` via
`Matrix.interiorCore` yields `remarkTridiagonalTwo b`. -/
@[simp, grind =]
theorem interiorCore_remarkTridiagonalFour (a b c : ℝ) :
    Matrix.interiorCore (remarkTridiagonalFour a b c) = remarkTridiagonalTwo b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Exact characteristic polynomial factorization
$\det(X I_2 - B) = (X - b)(X + b)$ for `remarkTridiagonalTwo b`. -/
theorem charpoly_remarkTridiagonalTwo (b : ℝ) :
    (remarkTridiagonalTwo b).charpoly = (X - C b) * (X + C b) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [charmatrix_apply_eq, remarkTridiagonalTwo_apply, ne_eq, not_true_eq_false, ↓reduceIte,
    map_zero, sub_zero]
  have h01 : charmatrix (remarkTridiagonalTwo b) 0 1 = -C b := by
    rw [charmatrix_apply_ne _ _ _ (by decide)]; simp
  have h10 : charmatrix (remarkTridiagonalTwo b) 1 0 = -C b := by
    rw [charmatrix_apply_ne _ _ _ (by decide)]; simp
  rw [h01, h10]
  ring

/-- Exact characteristic polynomial factorization
$\det(X I_4 - A) = (X^2 - b X - a c)(X^2 + b X - a c)$ for `remarkTridiagonalFour a b c`. -/
theorem charpoly_remarkTridiagonalFour (a b c : ℝ) :
    (remarkTridiagonalFour a b c).charpoly =
      (X ^ 2 - C b * X - C (a * c)) * (X ^ 2 + C b * X - C (a * c)) := by
  rw [remarkTridiagonalFour_eq_tridiagonalMatrix, charpoly_tridiagonalMatrix_add_two,
    charpoly_tridiagonalMatrix_add_two, charpoly_tridiagonalMatrix_add_two,
    charpoly_tridiagonalMatrix_one, charpoly_tridiagonalMatrix_zero]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, one_ne_zero, Nat.reduceEqDiff, map_zero, sub_zero,
    map_mul]
  ring

/-- The smaller positive root $\frac{-b + \sqrt{b^2 + 4 a c}}{2}$ of
`(remarkTridiagonalFour a b c).charpoly` when $a, b, c > 0$. -/
noncomputable def remarkPosRootLower (a b c : ℝ) : ℝ :=
  (-b + Real.sqrt (b ^ 2 + 4 * a * c)) / 2

/-- Definitional equation for `remarkPosRootLower`. -/
theorem remarkPosRootLower_def (a b c : ℝ) :
    remarkPosRootLower a b c = (-b + Real.sqrt (b ^ 2 + 4 * a * c)) / 2 := rfl

/-- The larger positive root $\frac{b + \sqrt{b^2 + 4 a c}}{2}$ of
`(remarkTridiagonalFour a b c).charpoly` when $a, b, c > 0$. -/
noncomputable def remarkPosRootUpper (a b c : ℝ) : ℝ :=
  (b + Real.sqrt (b ^ 2 + 4 * a * c)) / 2

/-- Definitional equation for `remarkPosRootUpper`. -/
theorem remarkPosRootUpper_def (a b c : ℝ) :
    remarkPosRootUpper a b c = (b + Real.sqrt (b ^ 2 + 4 * a * c)) / 2 := rfl

private lemma lt_sqrt_sq_add_four_mul {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (x : ℝ) :
    x < Real.sqrt (x ^ 2 + 4 * a * c) := by
  rcases lt_or_ge x 0 with hx | hx
  · exact lt_of_lt_of_le hx (Real.sqrt_nonneg _)
  · exact (Real.lt_sqrt hx).mpr (by nlinarith [mul_pos ha hc])

/-- For $a > 0$ and $c > 0$, `remarkPosRootLower a b c` is strictly positive. -/
theorem remarkPosRootLower_pos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < remarkPosRootLower a b c := by
  rw [remarkPosRootLower_def]
  have hlt := lt_sqrt_sq_add_four_mul ha hc b
  linarith

/-- For $a > 0$ and $c > 0$, `remarkPosRootUpper a b c` is strictly positive. -/
theorem remarkPosRootUpper_pos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < remarkPosRootUpper a b c := by
  rw [remarkPosRootUpper_def]
  have hlt := lt_sqrt_sq_add_four_mul ha hc (-b)
  rw [neg_sq] at hlt
  linarith

/-- For $b > 0$, `remarkPosRootLower a b c` is strictly less than `remarkPosRootUpper a b c`. -/
theorem remarkPosRootLower_lt_remarkPosRootUpper {a b c : ℝ} (hb : 0 < b) :
    remarkPosRootLower a b c < remarkPosRootUpper a b c := by
  rw [remarkPosRootLower_def, remarkPosRootUpper_def]
  linarith

/-- For $a > 0$ and $c > 0$, `b` is strictly less than `remarkPosRootUpper a b c`. -/
theorem lt_remarkPosRootUpper {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    b < remarkPosRootUpper a b c := by
  rw [remarkPosRootUpper_def]
  have hlt := lt_sqrt_sq_add_four_mul ha hc b
  linarith

private lemma charpoly_remarkTridiagonalFour_eq_linear_prod {a b c : ℝ}
    (hdisc : 0 ≤ b ^ 2 + 4 * a * c) :
    (remarkTridiagonalFour a b c).charpoly =
      ((X - C (remarkPosRootUpper a b c)) * (X - C (-remarkPosRootLower a b c))) *
        ((X - C (remarkPosRootLower a b c)) * (X - C (-remarkPosRootUpper a b c))) := by
  rw [charpoly_remarkTridiagonalFour]
  have hsq : Real.sqrt (b ^ 2 + 4 * a * c) * Real.sqrt (b ^ 2 + 4 * a * c) =
      b ^ 2 + 4 * a * c := Real.mul_self_sqrt hdisc
  have hf1 : X ^ 2 - C b * X - C (a * c) =
      (X - C (remarkPosRootUpper a b c)) * (X - C (-remarkPosRootLower a b c)) := by
    have hsum : remarkPosRootUpper a b c + (-remarkPosRootLower a b c) = b := by
      rw [remarkPosRootUpper_def, remarkPosRootLower_def]; ring
    have hprod : remarkPosRootUpper a b c * (-remarkPosRootLower a b c) = -(a * c) := by
      rw [remarkPosRootUpper_def, remarkPosRootLower_def]; linear_combination -hsq / 4
    calc X ^ 2 - C b * X - C (a * c)
        = X ^ 2 - C (remarkPosRootUpper a b c + (-remarkPosRootLower a b c)) * X +
            C (remarkPosRootUpper a b c * (-remarkPosRootLower a b c)) := by
          rw [hsum, hprod, map_neg, sub_eq_add_neg]
      _ = (X - C (remarkPosRootUpper a b c)) * (X - C (-remarkPosRootLower a b c)) := by
          simp only [map_add, map_mul]; ring
  have hf2 : X ^ 2 + C b * X - C (a * c) =
      (X - C (remarkPosRootLower a b c)) * (X - C (-remarkPosRootUpper a b c)) := by
    have hsum : remarkPosRootLower a b c + (-remarkPosRootUpper a b c) = -b := by
      rw [remarkPosRootLower_def, remarkPosRootUpper_def]; ring
    have hprod : remarkPosRootLower a b c * (-remarkPosRootUpper a b c) = -(a * c) := by
      rw [remarkPosRootLower_def, remarkPosRootUpper_def]; linear_combination -hsq / 4
    calc X ^ 2 + C b * X - C (a * c)
        = X ^ 2 - C (remarkPosRootLower a b c + (-remarkPosRootUpper a b c)) * X +
            C (remarkPosRootLower a b c * (-remarkPosRootUpper a b c)) := by
          rw [hsum, hprod, map_neg, map_neg]; ring
      _ = (X - C (remarkPosRootLower a b c)) * (X - C (-remarkPosRootUpper a b c)) := by
          simp only [map_add, map_mul]; ring
  rw [hf1, hf2]

/-- For $b > 0$, the set of strictly positive roots of `(remarkTridiagonalTwo b).charpoly` is the
singleton `{b}`. -/
theorem filter_pos_roots_charpoly_remarkTridiagonalTwo {b : ℝ} (hb : 0 < b) :
    (remarkTridiagonalTwo b).charpoly.roots.toFinset.filter (0 < ·) = {b} := by
  have hchar : (remarkTridiagonalTwo b).charpoly = (X - C b) * (X - C (-b)) := by
    rw [charpoly_remarkTridiagonalTwo, map_neg, sub_neg_eq_add]
  have hmul_ne : (X - C b) * (X - C (-b)) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero b) (X_sub_C_ne_zero (-b))
  rw [hchar, Polynomial.roots_mul hmul_ne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  ext x
  simp only [Multiset.toFinset_add, Multiset.toFinset_singleton, Finset.mem_filter,
    Finset.mem_union, Finset.mem_singleton]
  refine ⟨fun ⟨hmem, hx⟩ ↦ ?_, fun hx ↦ by subst hx; exact ⟨Or.inl rfl, hb⟩⟩
  rcases hmem with rfl | rfl
  · rfl
  · linarith

/-- For $a > 0$ and $c > 0$, the set of strictly positive roots of
`(remarkTridiagonalFour a b c).charpoly` is
`{remarkPosRootLower a b c, remarkPosRootUpper a b c}`. -/
theorem filter_pos_roots_charpoly_remarkTridiagonalFour {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (remarkTridiagonalFour a b c).charpoly.roots.toFinset.filter (0 < ·) =
      {remarkPosRootLower a b c, remarkPosRootUpper a b c} := by
  have hdisc : 0 ≤ b ^ 2 + 4 * a * c := by positivity
  set r₁ := remarkPosRootLower a b c
  set r₂ := remarkPosRootUpper a b c
  have hr₁ : 0 < r₁ := remarkPosRootLower_pos ha hc
  have hr₂ : 0 < r₂ := remarkPosRootUpper_pos ha hc
  have hp1 : (X - C r₂) * (X - C (-r₁)) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero r₂) (X_sub_C_ne_zero (-r₁))
  have hp2 : (X - C r₁) * (X - C (-r₂)) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero (-r₂))
  rw [charpoly_remarkTridiagonalFour_eq_linear_prod hdisc,
    Polynomial.roots_mul (mul_ne_zero hp1 hp2), Polynomial.roots_mul hp1,
    Polynomial.roots_mul hp2]
  simp only [Polynomial.roots_X_sub_C, Multiset.toFinset_add, Multiset.toFinset_singleton]
  ext x
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hmem, hx⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · rcases hmem with (rfl | rfl) | (rfl | rfl)
    · exact Or.inr rfl
    · linarith
    · exact Or.inl rfl
    · linarith
  · rcases hmem with rfl | rfl
    · exact ⟨Or.inr (Or.inl rfl), hr₁⟩
    · exact ⟨Or.inl (Or.inl rfl), hr₂⟩

/-- **Positive-root inequality criterion.** For $a, b, c > 0$, the positive root $b$ of
`(remarkTridiagonalTwo b).charpoly` lies strictly between `remarkPosRootLower a b c` and
`remarkPosRootUpper a b c` if and only if $\sqrt{a c / 2} < b$. -/
theorem remarkPosRootLower_lt_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (remarkPosRootLower a b c < b ∧ b < remarkPosRootUpper a b c) ↔
      Real.sqrt (a * c / 2) < b := by
  have hupper : b < remarkPosRootUpper a b c := lt_remarkPosRootUpper ha hc
  rw [and_iff_left hupper, remarkPosRootLower_def]
  have h3b : 0 < 3 * b := by positivity
  calc (-b + Real.sqrt (b ^ 2 + 4 * a * c)) / 2 < b
      ↔ Real.sqrt (b ^ 2 + 4 * a * c) < 3 * b := by constructor <;> intro h <;> linarith
    _ ↔ b ^ 2 + 4 * a * c < (3 * b) ^ 2 := Real.sqrt_lt' h3b
    _ ↔ a * c / 2 < b ^ 2 := by constructor <;> intro h <;> linarith
    _ ↔ Real.sqrt (a * c / 2) < b := (Real.sqrt_lt' hb).symm

private lemma strictlyInterlaces_singleton_pair_iff {x u v : ℝ} (huv : u < v) :
    ({x} : Finset ℝ).StrictlyInterlaces {u, v} ↔ u < x ∧ x < v := by
  rw [Finset.strictlyInterlaces_iff]
  have hcard_s : ({x} : Finset ℝ).card = 1 := Finset.card_singleton x
  have hcard_t : ({u, v} : Finset ℝ).card = 2 := Finset.card_pair huv.ne
  have hsort_s : ({x} : Finset ℝ).sort (· ≤ ·) = [x] := Finset.sort_singleton (· ≤ ·) x
  have hsort_t : ({u, v} : Finset ℝ).sort (· ≤ ·) = [u, v] := by
    have hnd : ([u, v] : List ℝ).Nodup := by simp [huv.ne]
    have hperm : (({u, v} : Finset ℝ).sort (· ≤ ·)).Perm [u, v] :=
      (List.perm_ext_iff_of_nodup (({u, v} : Finset ℝ).sort_nodup (· ≤ ·)) hnd).mpr fun z ↦ by
        simp [Finset.mem_sort]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (({u, v} : Finset ℝ).pairwise_sort (· ≤ ·)) (by simp [huv.le])
  simp only [hcard_s, hcard_t, hsort_s, hsort_t, List.length_cons, List.length_nil, Nat.reduceAdd,
    true_and]
  refine ⟨fun h ↦ h 0 (by omega) (by omega), fun h i hs _ ↦ ?_⟩
  have hi : i = 0 := by omega
  subst hi
  exact h

/-- **Strict interlacing criterion for positive roots of `remarkTridiagonalTwo` and
`remarkTridiagonalFour`.** For $a, b, c > 0$, the positive roots of
`(remarkTridiagonalTwo b).charpoly` strictly interlace the positive roots of
`(remarkTridiagonalFour a b c).charpoly` if and only if $\sqrt{a c / 2} < b$. -/
theorem strictlyInterlaces_posRoots_remarkTridiagonal_iff {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ((remarkTridiagonalTwo b).charpoly.roots.toFinset.filter (0 < ·)).StrictlyInterlaces
        ((remarkTridiagonalFour a b c).charpoly.roots.toFinset.filter (0 < ·)) ↔
      Real.sqrt (a * c / 2) < b := by
  rw [filter_pos_roots_charpoly_remarkTridiagonalTwo hb,
    filter_pos_roots_charpoly_remarkTridiagonalFour ha hc,
    strictlyInterlaces_singleton_pair_iff (remarkPosRootLower_lt_remarkPosRootUpper hb),
    remarkPosRootLower_lt_iff ha hb hc]

/-- **Counterexample witness (`a = 2, b = 1, c = 2`).** Although `remarkTridiagonalFour 2 1 2` is a
symmetric, centrosymmetric, zero-diagonal tridiagonal matrix with strictly positive superdiagonal
and subdiagonal entries, the positive root of its central $2 \times 2$ submatrix
`remarkTridiagonalTwo 1` does not strictly interlace the positive roots of
`remarkTridiagonalFour 2 1 2`. -/
theorem not_strictlyInterlaces_posRoots_remarkTridiagonal_two_one_two :
    ¬ ((remarkTridiagonalTwo 1).charpoly.roots.toFinset.filter (0 < ·)).StrictlyInterlaces
      ((remarkTridiagonalFour 2 1 2).charpoly.roots.toFinset.filter (0 < ·)) := by
  rw [strictlyInterlaces_posRoots_remarkTridiagonal_iff (by norm_num) (by norm_num) (by norm_num)]
  have h1 : (1 : ℝ) < Real.sqrt (2 * 2 / 2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

/-- Specialization `(a, b, c) = (3, 2, 1)` identifies `remarkTridiagonalFour 3 2 1` with the
$4 \times 4$ transposed Kac matrix `kacMatrixTranspose ℝ 3`. -/
theorem remarkTridiagonalFour_three_two_one_eq_kacMatrixTranspose :
    remarkTridiagonalFour 3 2 1 = kacMatrixTranspose ℝ 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Positive benchmark witness (`a = 3, b = 2, c = 1`): for the $n = 3$ Kac matrix parameters,
$\sqrt{3 \cdot 1 / 2} < 2$, so positive-root strict interlacing holds. -/
theorem strictlyInterlaces_posRoots_remarkTridiagonal_three_two_one :
    ((remarkTridiagonalTwo 2).charpoly.roots.toFinset.filter (0 < ·)).StrictlyInterlaces
      ((remarkTridiagonalFour 3 2 1).charpoly.roots.toFinset.filter (0 < ·)) := by
  rw [strictlyInterlaces_posRoots_remarkTridiagonal_iff (by norm_num) (by norm_num) (by norm_num)]
  exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

end RemarkTridiagonal

/-! ### 2. Explicit Characteristic Polynomials $K(X), L(X), M(X)$ for $n = 3$ and $n = 4$ -/

section LowDimKacCharpolys

/-- Closed form $L(X) = X^3 - 7 X$ of `puncturedKacCharpoly 3`. -/
theorem puncturedKacCharpoly_three :
    puncturedKacCharpoly 3 = X ^ 3 - 7 * X := by
  rw [← leadingKacCharpoly_self, leadingKacCharpoly_add_two, leadingKacCharpoly_add_two,
    leadingKacCharpoly_one, leadingKacCharpoly_zero]
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, map_mul, map_ofNat,
    map_one]
  ring

/-- Closed-form factorization $K(X) = (X + 3)(X + 1)(X - 1)(X - 3)$ of `kacCharpoly 3`. -/
theorem kacCharpoly_three :
    kacCharpoly 3 = (X + 3) * (X + 1) * (X - 1) * (X - 3) := by
  rw [← leadingKacCharpoly_succ_self, leadingKacCharpoly_add_two, leadingKacCharpoly_self,
    puncturedKacCharpoly_three, leadingKacCharpoly_add_two, leadingKacCharpoly_one,
    leadingKacCharpoly_zero]
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, map_mul, map_ofNat,
    map_one]
  ring

/-- Closed form $M(X) = X^2 - 4$ of `twicePuncturedKacCharpoly 3`. -/
theorem twicePuncturedKacCharpoly_three :
    twicePuncturedKacCharpoly 3 = X ^ 2 - 4 := by
  rw [twicePuncturedKacCharpoly_def, interiorKacSubmatrix_eq_tridiagonalMatrix]
  change (tridiagonalMatrix _ _ _ 2).charpoly = _
  rw [charpoly_tridiagonalMatrix_add_two, charpoly_tridiagonalMatrix_one,
    charpoly_tridiagonalMatrix_zero]
  simp only [Nat.zero_add, Nat.reduceSub, Nat.cast_ofNat, map_zero, sub_zero, map_mul, map_ofNat]
  ring

/-- Closed form $L(X) = X^4 - 16 X^2 + 24$ of `puncturedKacCharpoly 4`. -/
theorem puncturedKacCharpoly_four :
    puncturedKacCharpoly 4 = X ^ 4 - 16 * X ^ 2 + 24 := by
  rw [← leadingKacCharpoly_self, leadingKacCharpoly_add_two, leadingKacCharpoly_add_two,
    leadingKacCharpoly_add_two, leadingKacCharpoly_one, leadingKacCharpoly_zero]
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, map_mul, map_ofNat,
    map_one]
  ring

/-- Closed-form factorization $K(X) = X (X^2 - 4)(X^2 - 16)$ of `kacCharpoly 4`. -/
theorem kacCharpoly_four :
    kacCharpoly 4 = X * (X ^ 2 - 4) * (X ^ 2 - 16) := by
  rw [← leadingKacCharpoly_succ_self, leadingKacCharpoly_add_two, leadingKacCharpoly_self,
    puncturedKacCharpoly_four, leadingKacCharpoly_add_two, leadingKacCharpoly_add_two,
    leadingKacCharpoly_one, leadingKacCharpoly_zero]
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, map_mul, map_ofNat,
    map_one]
  ring

/-- Closed form $M(X) = X^3 - 12 X$ of `twicePuncturedKacCharpoly 4`. -/
theorem twicePuncturedKacCharpoly_four :
    twicePuncturedKacCharpoly 4 = X ^ 3 - 12 * X := by
  rw [twicePuncturedKacCharpoly_def, interiorKacSubmatrix_eq_tridiagonalMatrix]
  change (tridiagonalMatrix _ _ _ 3).charpoly = _
  rw [charpoly_tridiagonalMatrix_add_two, charpoly_tridiagonalMatrix_add_two,
    charpoly_tridiagonalMatrix_one, charpoly_tridiagonalMatrix_zero]
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, map_zero, sub_zero, map_mul, map_ofNat]
  ring

end LowDimKacCharpolys

/-! ### 3. Hexagon ($n = 3$) Isomorphism $\hat{\hat{Q}}_3 \cong C_6$ and Rhombic Dodecahedron
($n = 4$) -/

section HexagonAndRhombicDodecahedron

/-- Coordinate table of the six non-polar vertices of $\mathbb{Z}_2^3$ ordered along the hexagon
cycle `100 — 110 — 010 — 011 — 001 — 101`. -/
def hexagonCycleCoord (k : Fin 6) (j : Fin 3) : ZMod 2 :=
  match k, j with
  | 0, 0 | 1, 0 | 1, 1 | 2, 1 | 3, 1 | 3, 2 | 4, 2 | 5, 0 | 5, 2 => 1
  | _, _ => 0

/-- Definitional equation for `hexagonCycleCoord`. -/
theorem hexagonCycleCoord_def (k : Fin 6) (j : Fin 3) :
    hexagonCycleCoord k j =
      match k, j with
      | 0, 0 | 1, 0 | 1, 1 | 2, 1 | 3, 1 | 3, 2 | 4, 2 | 5, 0 | 5, 2 => 1
      | _, _ => 0 := rfl

/-- Every vector `hexagonCycleCoord k` is distinct from the all-zeros vertex $\mathbb{0}_3$. -/
theorem hexagonCycleCoord_ne_zeroZModVertex (k : Fin 6) :
    hexagonCycleCoord k ≠ zeroZModVertex 3 := by
  fin_cases k <;> intro h
  · exact absurd (congrFun h 0) (by decide)
  · exact absurd (congrFun h 0) (by decide)
  · exact absurd (congrFun h 1) (by decide)
  · exact absurd (congrFun h 1) (by decide)
  · exact absurd (congrFun h 2) (by decide)
  · exact absurd (congrFun h 0) (by decide)

/-- Every vector `hexagonCycleCoord k` is distinct from the all-ones vertex $\mathbb{1}_3$. -/
theorem hexagonCycleCoord_ne_allOnesZModVertex (k : Fin 6) :
    hexagonCycleCoord k ≠ allOnesZModVertex 3 := by
  fin_cases k <;> intro h
  · exact absurd (congrFun h 1) (by decide)
  · exact absurd (congrFun h 2) (by decide)
  · exact absurd (congrFun h 0) (by decide)
  · exact absurd (congrFun h 0) (by decide)
  · exact absurd (congrFun h 0) (by decide)
  · exact absurd (congrFun h 1) (by decide)

/-- The `k`-th vertex (`k : Fin 6`) of `TwicePuncturedZModCube 3` along the hexagon cycle
`100 — 110 — 010 — 011 — 001 — 101`. -/
def hexagonCycleVertex (k : Fin 6) : TwicePuncturedZModCube 3 :=
  ⟨hexagonCycleCoord k, hexagonCycleCoord_ne_zeroZModVertex k,
    hexagonCycleCoord_ne_allOnesZModVertex k⟩

/-- Definitional equation for `hexagonCycleVertex`. -/
theorem hexagonCycleVertex_def (k : Fin 6) :
    hexagonCycleVertex k =
      ⟨hexagonCycleCoord k, hexagonCycleCoord_ne_zeroZModVertex k,
        hexagonCycleCoord_ne_allOnesZModVertex k⟩ := rfl

@[simp, grind =]
theorem coe_hexagonCycleVertex (k : Fin 6) :
    (hexagonCycleVertex k : Fin 3 → ZMod 2) = hexagonCycleCoord k := rfl

/-- Cycle index in `Fin 6` assigned to each vertex of `TwicePuncturedZModCube 3`, inverse to
`hexagonCycleVertex`. -/
def hexagonCycleIndex (u : TwicePuncturedZModCube 3) : Fin 6 :=
  if u.1 0 = 1 then
    if u.1 1 = 1 then 1 else if u.1 2 = 1 then 5 else 0
  else
    if u.1 1 = 1 then (if u.1 2 = 1 then 3 else 2) else 4

/-- Definitional equation for `hexagonCycleIndex`. -/
theorem hexagonCycleIndex_def (u : TwicePuncturedZModCube 3) :
    hexagonCycleIndex u =
      if u.1 0 = 1 then
        if u.1 1 = 1 then 1 else if u.1 2 = 1 then 5 else 0
      else
        if u.1 1 = 1 then (if u.1 2 = 1 then 3 else 2) else 4 := rfl

/-- Right-inverse identity `hexagonCycleIndex (hexagonCycleVertex k) = k` on `Fin 6`. -/
@[simp, grind =]
theorem hexagonCycleIndex_hexagonCycleVertex (k : Fin 6) :
    hexagonCycleIndex (hexagonCycleVertex k) = k := by
  fin_cases k <;> decide

/-- Left-inverse identity `hexagonCycleVertex (hexagonCycleIndex u) = u` on
`TwicePuncturedZModCube 3`. -/
@[simp, grind =]
theorem hexagonCycleVertex_hexagonCycleIndex (u : TwicePuncturedZModCube 3) :
    hexagonCycleVertex (hexagonCycleIndex u) = u := by
  rcases u with ⟨v, hv0, hv1⟩
  apply Subtype.ext
  have hb : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> [left; right] <;> rfl
  rcases hb (v 0) with h0 | h0 <;> rcases hb (v 1) with h1 | h1 <;> rcases hb (v 2) with h2 | h2
  · exfalso; apply hv0; ext j; fin_cases j <;> simp [h0, h1, h2]
  · ext j; fin_cases j <;> simp [hexagonCycleIndex_def, hexagonCycleCoord_def, h0, h1, h2]
  · ext j; fin_cases j <;> simp [hexagonCycleIndex_def, hexagonCycleCoord_def, h0, h1, h2]
  · ext j; fin_cases j <;> simp [hexagonCycleIndex_def, hexagonCycleCoord_def, h0, h1, h2]
  · ext j; fin_cases j <;> simp [hexagonCycleIndex_def, hexagonCycleCoord_def, h0, h1, h2]
  · ext j; fin_cases j <;> simp [hexagonCycleIndex_def, hexagonCycleCoord_def, h0, h1, h2]
  · ext j; fin_cases j <;> simp [hexagonCycleIndex_def, hexagonCycleCoord_def, h0, h1, h2]
  · exfalso; apply hv1; ext j; fin_cases j <;> simp [h0, h1, h2]

/-- Explicit bijection between `TwicePuncturedZModCube 3` and `Fin 6` enumerating the hexagon cycle
`100 ↦ 0`, `110 ↦ 1`, `010 ↦ 2`, `011 ↦ 3`, `001 ↦ 4`, `101 ↦ 5`. -/
def twicePuncturedZModCubeThreeEquivFinSix : TwicePuncturedZModCube 3 ≃ Fin 6 where
  toFun := hexagonCycleIndex
  invFun := hexagonCycleVertex
  left_inv := hexagonCycleVertex_hexagonCycleIndex
  right_inv := hexagonCycleIndex_hexagonCycleVertex

/-- Definitional equation for `twicePuncturedZModCubeThreeEquivFinSix`. -/
theorem twicePuncturedZModCubeThreeEquivFinSix_def :
    twicePuncturedZModCubeThreeEquivFinSix =
      ⟨hexagonCycleIndex, hexagonCycleVertex, hexagonCycleVertex_hexagonCycleIndex,
        hexagonCycleIndex_hexagonCycleVertex⟩ := rfl

@[simp, grind =]
theorem twicePuncturedZModCubeThreeEquivFinSix_apply (u : TwicePuncturedZModCube 3) :
    twicePuncturedZModCubeThreeEquivFinSix u = hexagonCycleIndex u := rfl

@[simp, grind =]
theorem twicePuncturedZModCubeThreeEquivFinSix_symm_apply (k : Fin 6) :
    twicePuncturedZModCubeThreeEquivFinSix.symm k = hexagonCycleVertex k := rfl

private lemma cycleGraph_six_adj_iff_hexagonCycleVertex (i j : Fin 6) :
    (SimpleGraph.cycleGraph 6).Adj i j ↔
      (twicePuncturedHypercubeGraph 3).Adj (hexagonCycleVertex i) (hexagonCycleVertex j) := by
  rw [twicePuncturedHypercubeGraph_adj_iff, coe_hexagonCycleVertex, coe_hexagonCycleVertex]
  refine ⟨fun hadj ↦ ?_, fun hdist ↦ ?_⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · fin_cases i <;> decide
    · fin_cases j <;> decide
  · have hstep : j = i + 1 ∨ i = j + 1 := by
      revert hdist
      fin_cases i <;> fin_cases j <;> decide
    rcases hstep with rfl | rfl
    · exact TauCeti.cycleGraph_adj_add_one (by decide) i
    · exact (TauCeti.cycleGraph_adj_add_one (by decide) j).symm

/-- **Hexagon graph isomorphism ($\hat{\hat{Q}}_3 \cong C_6$).** The twice-punctured $3$-cube graph
`twicePuncturedHypercubeGraph 3` is isomorphic to the $6$-cycle `SimpleGraph.cycleGraph 6` along
`100 — 110 — 010 — 011 — 001 — 101 — 100`. -/
def twicePuncturedHypercubeGraphThreeIsoCycleSix :
    twicePuncturedHypercubeGraph 3 ≃g SimpleGraph.cycleGraph 6 where
  toEquiv := twicePuncturedZModCubeThreeEquivFinSix
  map_rel_iff' {u v} := by
    rw [cycleGraph_six_adj_iff_hexagonCycleVertex]
    simp only [← twicePuncturedZModCubeThreeEquivFinSix_symm_apply, Equiv.symm_apply_apply]

/-- Definitional equation for `twicePuncturedHypercubeGraphThreeIsoCycleSix`. -/
theorem twicePuncturedHypercubeGraphThreeIsoCycleSix_def :
    twicePuncturedHypercubeGraphThreeIsoCycleSix.toEquiv =
      twicePuncturedZModCubeThreeEquivFinSix := rfl

@[simp, grind =]
theorem twicePuncturedHypercubeGraphThreeIsoCycleSix_apply (u : TwicePuncturedZModCube 3) :
    twicePuncturedHypercubeGraphThreeIsoCycleSix u = hexagonCycleIndex u := rfl

@[simp, grind =]
theorem twicePuncturedHypercubeGraphThreeIsoCycleSix_symm_apply (k : Fin 6) :
    twicePuncturedHypercubeGraphThreeIsoCycleSix.symm k = hexagonCycleVertex k := rfl

/-- The twice-punctured $3$-cube `TwicePuncturedZModCube 3` (the vertex set of the hexagon $Z_2$)
has $6$ vertices. -/
theorem card_twicePuncturedZModCube_three :
    Fintype.card (TwicePuncturedZModCube 3) = 6 := by
  simpa using card_twicePuncturedZModCube (n := 3) (by decide)

/-- The twice-punctured $3$-cube graph `twicePuncturedHypercubeGraph 3` is $2$-regular. -/
theorem isRegularOfDegree_twicePuncturedHypercubeGraph_three :
    (twicePuncturedHypercubeGraph 3).IsRegularOfDegree 2 := by
  intro u
  rw [← twicePuncturedHypercubeGraphThreeIsoCycleSix.degree_eq u]
  exact cycleGraph_degree_three_le

/-- The twice-punctured $4$-cube `TwicePuncturedZModCube 4` (the vertex set of the rhombic
dodecahedron $Z_3$) has $14$ vertices. -/
theorem card_twicePuncturedZModCube_four :
    Fintype.card (TwicePuncturedZModCube 4) = 14 := by
  simpa using card_twicePuncturedZModCube (n := 4) (by decide)

/-- The restricted adjacency endomorphism $A_{\hat{\hat{Q}}_3}|_{\hat{\hat{U}}}$ on the radial
subspace of the hexagon $\hat{\hat{Q}}_3$ has characteristic polynomial $X^2 - 4$. -/
theorem charpoly_twicePuncturedRadialAdjEnd_three :
    (twicePuncturedRadialAdjEnd 3).charpoly = X ^ 2 - 4 := by
  rw [← LinearMap.charpoly_toMatrix (twicePuncturedRadialAdjEnd 3)
      (twicePuncturedIndicatorBasis 3 (by decide)),
    toMatrix_twicePuncturedRadialAdjEnd_twicePuncturedIndicatorBasis,
    ← twicePuncturedKacCharpoly_def, twicePuncturedKacCharpoly_three]

/-- The restricted adjacency endomorphism $A_{\hat{\hat{Q}}_4}|_{\hat{\hat{U}}}$ on the radial
subspace of the rhombic dodecahedron $\hat{\hat{Q}}_4$ has characteristic polynomial
$X^3 - 12 X$. -/
theorem charpoly_twicePuncturedRadialAdjEnd_four :
    (twicePuncturedRadialAdjEnd 4).charpoly = X ^ 3 - 12 * X := by
  rw [← LinearMap.charpoly_toMatrix (twicePuncturedRadialAdjEnd 4)
      (twicePuncturedIndicatorBasis 4 (by decide)),
    toMatrix_twicePuncturedRadialAdjEnd_twicePuncturedIndicatorBasis,
    ← twicePuncturedKacCharpoly_def, twicePuncturedKacCharpoly_four]

end HexagonAndRhombicDodecahedron

end Papers.arxiv_2608_27887
