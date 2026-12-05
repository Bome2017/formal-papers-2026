module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdulamin Ismailov, "With what probability
   does an inscribed triangle contain a given point?", arXiv:2601.02929 (v1),
   https://arxiv.org/abs/2601.02929. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Hull

/-!
# Notation and Pointwise Geometric Relations for Inscribed Triangles

This module formalizes Section 1.2 and the pointwise geometric identities
of Section 2.1 from Abdulamin Ismailov, *"With what probability does an
inscribed triangle contain a given point?"* (`arXiv:2601.02929v1`), under standard Lean axioms.

For points $A, B, C$ on the unit circle and a point $X$ inside the unit disk in the complex plane
$\mathbb{C} \cong \mathbb{R}^2$, we define:
* `cross A B P`: the signed 2D cross product $(B - A)_x (P - A)_y - (B - A)_y (P - A)_x$, which is
  negative when $P$ lies strictly to the right of the directed line $\overrightarrow{AB}$ and
  positive when $P$ lies strictly to the left.
* `inTriangle X A B C`: the indicator $[X \in ABC] \in \{0, 1\}$ of whether $X$
  lies in the triangle $\mathrm{convexHull} \mathbb{R} \{A, B, C\}$.
* `rightSign X A B`: the indicator $\mathcal{R}(X, \overrightarrow{AB}) \in \{+1, -1\}$ taking
  the value $+1$ when $X$ is to the right of or on $\overrightarrow{AB}$
  and $-1$ when $X$ is to the left of $\overrightarrow{AB}$.
* `clockwiseSign A B C`: the orientation sign $\widehat{ABC} \in \{+1, -1\}$
  taking the value $+1$ when triangle $ABC$ is oriented clockwise and $-1$ when counterclockwise.

We establish the barycentric coordinate characterization of `convexHull ℝ {A, B, C}`, prove that a
point $X$ inside the unit disk cannot lie in any of the three vertex-opposite exterior cones of an
inscribed triangle $ABC$ (`not_baryWeight_neg_pair`, corresponding to Figure 5
`\label{sum_observation}`), and deduce the three fundamental relations:
* `relation_one`:
  $(2 [X \in ABC] + 1) \widehat{ABC} =
    \mathcal{R}(X, \overrightarrow{AB}) + \mathcal{R}(X, \overrightarrow{BC}) +
    \mathcal{R}(X, \overrightarrow{CA})$.
* `relation_two`: $\widehat{ABC} = \mathcal{R}(C, \overrightarrow{AB})$.
* `relation_three`, verified via the two intersection cases of Figure 6
  (`\label{ab_cx_cases:first}` and `\label{ab_cx_cases:second}`):
  $2 [X \in ABC] = \mathcal{R}(X, \overrightarrow{AB}) \mathcal{R}(C, \overrightarrow{AB}) -
    \mathcal{R}(A, \overrightarrow{XC}) \mathcal{R}(B, \overrightarrow{XC})$.

## Main declarations

* `Papers.arxiv_2601_02929.cross`: 2D signed cross product of $B - A$ and $P - A$.
* `Papers.arxiv_2601_02929.baryWeightA`, `baryWeightB`, `baryWeightC`: barycentric coordinates
  of $X$ with respect to triangle $ABC$.
* `Papers.arxiv_2601_02929.inTriangle`: triangle containment indicator $[X \in ABC]$.
* `Papers.arxiv_2601_02929.rightSign`: half-plane sign $\mathcal{R}(X, \overrightarrow{AB})$.
* `Papers.arxiv_2601_02929.clockwiseSign`: triangle orientation sign $\widehat{ABC}$.
* `Papers.arxiv_2601_02929.relation_one`: formalization of Equation `\label{relation_1}`.
* `Papers.arxiv_2601_02929.relation_two`: formalization of Equation `\label{relation_2}`.
* `Papers.arxiv_2601_02929.relation_three`: formalization of Equation `\label{relation_3}`.

## Source correspondence

* `uncia.tex:211` ↔ `inTriangle`
* `uncia.tex:212` ↔ `rightSign`
* `uncia.tex:213` ↔ `clockwiseSign`
* `uncia.tex:230` (`\label{relation_1}`, Figure 5 `\label{sum_observation}`) ↔ `relation_one`
* `uncia.tex:268` ↔ `relation_two`
* `uncia.tex:275` ↔ `rightSign_swap`
* `uncia.tex:281` (`\label{relation_3}`, Figure 6 `\label{ab_cx_cases:first}`) ↔
  `relation_three`, `relation_three_of_intersect`,
  `relation_three_of_not_intersect`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_02929

open Set

/-! ### Signed 2D cross product and barycentric coordinates -/

/-- The 2D signed cross product (oriented area determinant) of the vectors $B - A$ and $P - A$ in
$\mathbb{C} \cong \mathbb{R}^2$. It is negative when $P$ lies strictly to the right of the directed
line $\overrightarrow{AB}$, zero when $P$ lies on the line $AB$, and positive when $P$ lies
strictly to the left of $\overrightarrow{AB}$. -/
def cross (A B P : ℂ) : ℝ :=
  (B - A).re * (P - A).im - (B - A).im * (P - A).re

theorem cross_def (A B P : ℂ) :
    cross A B P = (B - A).re * (P - A).im - (B - A).im * (P - A).re :=
  rfl

@[simp]
theorem cross_self_left (A B : ℂ) : cross A A B = 0 := by
  simp [cross]

@[simp]
theorem cross_self_right (A B : ℂ) : cross A B A = 0 := by
  simp [cross]

@[simp]
theorem cross_self_mid (A B : ℂ) : cross A B B = 0 := by
  simp [cross]
  ring

/-- Reversing the directed line $\overrightarrow{AB}$ to $\overrightarrow{BA}$ negates the signed
cross product. -/
theorem cross_swap (A B P : ℂ) : cross B A P = -cross A B P := by
  simp only [cross, Complex.sub_re, Complex.sub_im]
  ring

/-- Cyclic permutation of $(A, B, C)$ preserves the signed triangle area determinant. -/
theorem cross_cycle (A B C : ℂ) : cross B C A = cross A B C := by
  simp only [cross, Complex.sub_re, Complex.sub_im]
  ring

/-- Second cyclic permutation of $(A, B, C)$ preserves the signed triangle area determinant. -/
theorem cross_cycle_twice (A B C : ℂ) : cross C A B = cross A B C := by
  simp only [cross, Complex.sub_re, Complex.sub_im]
  ring

/-- Swapping the last two arguments negates the signed triangle area determinant. -/
theorem cross_swap_right (A B C : ℂ) : cross A C B = -cross A B C := by
  simp only [cross, Complex.sub_re, Complex.sub_im]
  ring

/-- The signed area of triangle $ABC$ decomposes as the sum of the signed areas of triangles
$ABX$, $BCX$, and $CAX$. -/
theorem cross_add_split (A B C X : ℂ) :
    cross A B X + cross B C X + cross C A X = cross A B C := by
  simp only [cross, Complex.sub_re, Complex.sub_im]
  ring

/-- Affine linearity of `cross U V` in its third argument. -/
theorem cross_affine_combo (U V X Y : ℂ) {a b : ℝ} (hab : a + b = 1) :
    cross U V (a • X + b • Y) = a * cross U V X + b * cross U V Y := by
  have hb : b = 1 - a := by linarith
  simp only [cross, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, hb]
  ring

/-- Cramer's rule in $\mathbb{C} \cong \mathbb{R}^2$: any point $X$ is an affine combination of
$A, B, C$ weighted by the signed sub-triangle areas. -/
theorem cramer_identity (A B C X : ℂ) :
    (cross B C X : ℂ) * A + (cross C A X : ℂ) * B + (cross A B X : ℂ) * C =
      (cross A B C : ℂ) * X := by
  apply Complex.ext <;>
    simp only [cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im] <;>
    ring

/-- First barycentric coordinate
$w_A = \mathrm{cross}(B, C, X) / \mathrm{cross}(A, B, C)$ of $X$ with respect to
triangle $ABC$. -/
noncomputable def baryWeightA (X A B C : ℂ) : ℝ :=
  cross B C X / cross A B C

/-- Second barycentric coordinate
$w_B = \mathrm{cross}(C, A, X) / \mathrm{cross}(A, B, C)$ of $X$ with respect to
triangle $ABC$. -/
noncomputable def baryWeightB (X A B C : ℂ) : ℝ :=
  cross C A X / cross A B C

/-- Third barycentric coordinate
$w_C = \mathrm{cross}(A, B, X) / \mathrm{cross}(A, B, C)$ of $X$ with respect to
triangle $ABC$. -/
noncomputable def baryWeightC (X A B C : ℂ) : ℝ :=
  cross A B X / cross A B C

theorem baryWeightA_def (X A B C : ℂ) : baryWeightA X A B C = cross B C X / cross A B C := rfl
theorem baryWeightB_def (X A B C : ℂ) : baryWeightB X A B C = cross C A X / cross A B C := rfl
theorem baryWeightC_def (X A B C : ℂ) : baryWeightC X A B C = cross A B X / cross A B C := rfl

/-- The three barycentric coordinates of $X$ with respect to a non-degenerate triangle $ABC$ sum
to $1$. -/
theorem baryWeight_sum {X A B C : ℂ} (hD : cross A B C ≠ 0) :
    baryWeightA X A B C + baryWeightB X A B C + baryWeightC X A B C = 1 := by
  simp only [baryWeightA, baryWeightB, baryWeightC]
  rw [← add_div, ← add_div]
  have hsum : cross B C X + cross C A X + cross A B X = cross A B X + cross B C X + cross C A X :=
    by ring
  rw [hsum, cross_add_split, div_self hD]

/-- The barycentric combination of $A, B, C$ reconstructs $X$ whenever triangle $ABC$ is
non-degenerate. -/
theorem baryWeight_combo {X A B C : ℂ} (hD : cross A B C ≠ 0) :
    (baryWeightA X A B C : ℂ) * A + (baryWeightB X A B C : ℂ) * B +
      (baryWeightC X A B C : ℂ) * C = X := by
  have hDℂ : (cross A B C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  simp only [baryWeightA, baryWeightB, baryWeightC, Complex.ofReal_div]
  calc
    (cross B C X : ℂ) / (cross A B C : ℂ) * A +
        (cross C A X : ℂ) / (cross A B C : ℂ) * B +
        (cross A B X : ℂ) / (cross A B C : ℂ) * C
      = ((cross B C X : ℂ) * A + (cross C A X : ℂ) * B + (cross A B X : ℂ) * C) /
          (cross A B C : ℂ) := by ring
    _ = ((cross A B C : ℂ) * X) / (cross A B C : ℂ) := by rw [cramer_identity]
    _ = X := mul_div_cancel_left₀ X hDℂ

/-- For a non-degenerate triangle $ABC$, a point $X$ belongs to
$\mathrm{convexHull} \mathbb{R} \{A, B, C\}$ if and only if all three barycentric coordinates
of $X$ are non-negative. -/
theorem mem_convexHull_triangle_iff {X A B C : ℂ} (hD : cross A B C ≠ 0) :
    X ∈ convexHull ℝ ({A, B, C} : Set ℂ) ↔
      0 ≤ baryWeightA X A B C ∧ 0 ≤ baryWeightB X A B C ∧ 0 ≤ baryWeightC X A B C := by
  constructor
  · intro hX
    let S : Set ℂ :=
      { P : ℂ | 0 ≤ baryWeightA P A B C ∧ 0 ≤ baryWeightB P A B C ∧ 0 ≤ baryWeightC P A B C }
    have hsub : ({A, B, C} : Set ℂ) ⊆ S := by
      intro P hP
      rcases hP with rfl | rfl | rfl
      · simp [S, baryWeightA, baryWeightB, baryWeightC, cross_cycle P B C, div_self hD]
      · simp [S, baryWeightA, baryWeightB, baryWeightC, cross_cycle_twice A P C, div_self hD]
      · simp [S, baryWeightA, baryWeightB, baryWeightC, div_self hD]
    have hconv : Convex ℝ S := by
      intro P hP Q hQ a b ha hb hab
      rcases hP with ⟨hPA, hPB, hPC⟩
      rcases hQ with ⟨hQA, hQB, hQC⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [baryWeightA, cross_affine_combo B C P Q hab, add_div, mul_div_assoc]
        exact add_nonneg (mul_nonneg ha hPA) (mul_nonneg hb hQA)
      · simp only [baryWeightB, cross_affine_combo C A P Q hab, add_div, mul_div_assoc]
        exact add_nonneg (mul_nonneg ha hPB) (mul_nonneg hb hQB)
      · simp only [baryWeightC, cross_affine_combo A B P Q hab, add_div, mul_div_assoc]
        exact add_nonneg (mul_nonneg ha hPC) (mul_nonneg hb hQC)
    exact convexHull_min hsub hconv hX
  · rintro ⟨hA, hB, hC⟩
    have hsum := baryWeight_sum (X := X) hD
    have hcombo := baryWeight_combo (X := X) hD
    have hA_mem : A ∈ convexHull ℝ ({A, B, C} : Set ℂ) :=
      subset_convexHull ℝ _ (by simp)
    have hB_mem : B ∈ convexHull ℝ ({A, B, C} : Set ℂ) :=
      subset_convexHull ℝ _ (by simp)
    have hC_mem : C ∈ convexHull ℝ ({A, B, C} : Set ℂ) :=
      subset_convexHull ℝ _ (by simp)
    have hBC_nonneg : 0 ≤ baryWeightB X A B C + baryWeightC X A B C := add_nonneg hB hC
    by_cases hBC0 : baryWeightB X A B C + baryWeightC X A B C = 0
    · have hB0 : baryWeightB X A B C = 0 := by linarith
      have hC0 : baryWeightC X A B C = 0 := by linarith
      have hA1 : baryWeightA X A B C = 1 := by linarith
      have hX_eq : X = A := by
        simpa [hA1, hB0, hC0] using hcombo.symm
      simpa [hX_eq] using hA_mem
    · let y : ℂ :=
        ((baryWeightB X A B C / (baryWeightB X A B C + baryWeightC X A B C) : ℝ) : ℂ) * B +
          ((baryWeightC X A B C / (baryWeightB X A B C + baryWeightC X A B C) : ℝ) : ℂ) * C
      have hy_mem : y ∈ convexHull ℝ ({A, B, C} : Set ℂ) := by
        have hconv := (convex_convexHull ℝ ({A, B, C} : Set ℂ)) hB_mem hC_mem
          (div_nonneg hB hBC_nonneg) (div_nonneg hC hBC_nonneg)
          (by rw [← add_div, div_self hBC0])
        simpa [y, Complex.real_smul] using hconv
      have hX_mem := (convex_convexHull ℝ ({A, B, C} : Set ℂ)) hA_mem hy_mem
        hA hBC_nonneg (by linarith)
      have hXy :
          baryWeightA X A B C • A + (baryWeightB X A B C + baryWeightC X A B C) • y = X := by
        simp only [y, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_div]
        have hBCℂ : ((baryWeightB X A B C : ℂ) + (baryWeightC X A B C : ℂ)) ≠ 0 := by
          exact_mod_cast hBC0
        calc
          (baryWeightA X A B C : ℂ) * A +
              ((baryWeightB X A B C : ℂ) + (baryWeightC X A B C : ℂ)) *
                ((baryWeightB X A B C : ℂ) /
                    ((baryWeightB X A B C : ℂ) + (baryWeightC X A B C : ℂ)) * B +
                  (baryWeightC X A B C : ℂ) /
                    ((baryWeightB X A B C : ℂ) + (baryWeightC X A B C : ℂ)) * C)
            = (baryWeightA X A B C : ℂ) * A + (baryWeightB X A B C : ℂ) * B +
                (baryWeightC X A B C : ℂ) * C := by
              rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hBCℂ, ← mul_assoc,
                mul_div_cancel₀ _ hBCℂ, add_assoc]
          _ = X := hcombo
      rwa [hXy] at hX_mem

/-! ### Notation of Section 1.2 -/

/-- The triangle containment indicator $[X \in ABC]$ (`\label{not_1}` in Section 1.2), equal to $1$
if $X$ lies in the triangle $\mathrm{convexHull} \mathbb{R} \{A, B, C\}$ and $0$ otherwise. -/
noncomputable def inTriangle (X A B C : ℂ) : ℝ := by
  classical
  exact if X ∈ convexHull ℝ ({A, B, C} : Set ℂ) then 1 else 0

@[simp]
theorem inTriangle_of_mem {X A B C : ℂ} (h : X ∈ convexHull ℝ ({A, B, C} : Set ℂ)) :
    inTriangle X A B C = 1 := by
  classical
  unfold inTriangle
  exact ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot h))

@[simp]
theorem inTriangle_of_notMem {X A B C : ℂ} (h : X ∉ convexHull ℝ ({A, B, C} : Set ℂ)) :
    inTriangle X A B C = 0 := by
  classical
  unfold inTriangle
  exact ite_eq_right_iff.mpr (fun hmem ↦ False.elim (h hmem))

/-- Swapping vertices $A$ and $B$ leaves $[X \in ABC]$ invariant. -/
theorem inTriangle_swap_left (X A B C : ℂ) :
    inTriangle X B A C = inTriangle X A B C := by
  have hset : ({B, A, C} : Set ℂ) = {A, B, C} := by
    ext z
    simp [or_left_comm]
  unfold inTriangle
  rw [hset]

/-- Cyclic permutation of $(A, B, C)$ leaves $[X \in ABC]$ invariant. -/
theorem inTriangle_cycle (X A B C : ℂ) :
    inTriangle X B C A = inTriangle X A B C := by
  have hset : ({B, C, A} : Set ℂ) = {A, B, C} := by
    ext z
    simp [or_comm, or_left_comm]
  unfold inTriangle
  rw [hset]

/-- The directed-line half-plane indicator $\mathcal{R}(X, \overrightarrow{AB})$ (`\label{not_2}`
in Section 1.2), equal to $+1$ if $X$ is to the right of $\overrightarrow{AB}$ or on
$\overrightarrow{AB}$ (i.e. $\mathrm{cross}(A, B, X) \le 0$) and $-1$ if $X$ is to the left
of $\overrightarrow{AB}$ (i.e. $\mathrm{cross}(A, B, X) > 0$). -/
noncomputable def rightSign (X A B : ℂ) : ℝ := by
  classical
  exact if cross A B X ≤ 0 then 1 else -1

@[simp]
theorem rightSign_of_le_zero {X A B : ℂ} (h : cross A B X ≤ 0) :
    rightSign X A B = 1 := by
  unfold rightSign
  exact ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot h))

@[simp]
theorem rightSign_of_pos {X A B : ℂ} (h : 0 < cross A B X) :
    rightSign X A B = -1 := by
  unfold rightSign
  exact ite_eq_right_iff.mpr (fun hle ↦ False.elim (not_le_of_gt h hle))

/-- The triangle orientation indicator $\widehat{ABC}$ (`\label{not_3}` in Section 1.2), equal to
$+1$ if triangle $ABC$ is oriented clockwise ($\mathrm{cross}(A, B, C) \le 0$) and $-1$ if
triangle $ABC$ is oriented counterclockwise ($\mathrm{cross}(A, B, C) > 0$). -/
noncomputable def clockwiseSign (A B C : ℂ) : ℝ := by
  classical
  exact if cross A B C ≤ 0 then 1 else -1

@[simp]
theorem clockwiseSign_of_le_zero {A B C : ℂ} (h : cross A B C ≤ 0) :
    clockwiseSign A B C = 1 := by
  unfold clockwiseSign
  exact ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot h))

@[simp]
theorem clockwiseSign_of_pos {A B C : ℂ} (h : 0 < cross A B C) :
    clockwiseSign A B C = -1 := by
  unfold clockwiseSign
  exact ite_eq_right_iff.mpr (fun hle ↦ False.elim (not_le_of_gt h hle))

/-- Equation `\label{relation_2}` (`uncia.tex:268`): a triangle $ABC$ is clockwise oriented if and
only if $C$ lies to the right of the chord $\overrightarrow{AB}$, so
$\widehat{ABC} = \mathcal{R}(C, \overrightarrow{AB})$. -/
theorem relation_two (A B C : ℂ) :
    clockwiseSign A B C = rightSign C A B :=
  rfl

/-- Cyclic permutation of the vertices of a triangle preserves its orientation sign
$\widehat{ABC}$. -/
theorem clockwiseSign_cycle (A B C : ℂ) :
    clockwiseSign B C A = clockwiseSign A B C := by
  unfold clockwiseSign
  rw [cross_cycle]

/-- For a point $X$ not lying on the line $AB$ (`cross A B X ≠ 0`), reversing the line orientation
negates $\mathcal{R}$ (`uncia.tex:275`):
$\mathcal{R}(X, \overrightarrow{BA}) = -\mathcal{R}(X, \overrightarrow{AB})$. -/
theorem rightSign_swap {X A B : ℂ} (h : cross A B X ≠ 0) :
    rightSign X B A = -rightSign X A B := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hBA : 0 < cross B A X := by
      rw [cross_swap]
      linarith
    rw [rightSign_of_pos hBA, rightSign_of_le_zero (le_of_lt hlt)]
  · have hBA : cross B A X ≤ 0 := by
      rw [cross_swap]
      linarith
    rw [rightSign_of_le_zero hBA, rightSign_of_pos hgt]
    ring

/-- For non-collinear vertices $A, B, C$ (`cross A B C ≠ 0`), swapping $A$ and $B$ reverses the
triangle orientation: $\widehat{BAC} = -\widehat{ABC}$. -/
theorem clockwiseSign_swap_left {A B C : ℂ} (h : cross A B C ≠ 0) :
    clockwiseSign B A C = -clockwiseSign A B C :=
  rightSign_swap h

/-! ### Exterior-cone exclusion and Equations `\label{relation_1}`, `\label{relation_3}` -/

/-- Distinct points on the unit circle have real inner product strictly less than $1$. -/
private lemma re_conj_mul_lt_one_of_unit_ne {U V : ℂ}
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hne : U ≠ V) :
    U.re * V.re + U.im * V.im < 1 := by
  have hU2 : U.re * U.re + U.im * U.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hU, one_pow]
  have hV2 : V.re * V.re + V.im * V.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hV, one_pow]
  have hdiff_pos : 0 < (U.re - V.re) ^ 2 + (U.im - V.im) ^ 2 := by
    by_contra hle
    push Not at hle
    have hre : U.re = V.re := by nlinarith [sq_nonneg (U.re - V.re), sq_nonneg (U.im - V.im)]
    have him : U.im = V.im := by nlinarith [sq_nonneg (U.re - V.re), sq_nonneg (U.im - V.im)]
    exact hne (Complex.ext hre him)
  linarith

/-- Any point $X$ in the closed unit disk and any point $V$ on the unit circle have real inner
product at most $1$. -/
private lemma re_conj_mul_le_one_of_disk_unit {X V : ℂ}
    (hX : ‖X‖ ≤ 1) (hV : ‖V‖ = 1) :
    X.re * V.re + X.im * V.im ≤ 1 := by
  have hX2 : X.re * X.re + X.im * X.im ≤ 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg X]
  have hV2 : V.re * V.re + V.im * V.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hV, one_pow]
  nlinarith [sq_nonneg (X.re - V.re), sq_nonneg (X.im - V.im)]

/-- For a non-degenerate triangle $ABC$ inscribed in the unit circle and a point $X$ in the closed
unit disk (`‖X‖ ≤ 1`), no two barycentric coordinates of $X$ can be simultaneously negative (i.e.
$X$ cannot lie in any of the three vertex-opposite exterior cones, corresponding to Figure 5
`\label{sum_observation}`). -/
theorem not_baryWeight_neg_pair {X A B C : ℂ}
    (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) (hX : ‖X‖ ≤ 1)
    (hD : cross A B C ≠ 0) :
    ¬(baryWeightA X A B C < 0 ∧ baryWeightB X A B C < 0) ∧
      ¬(baryWeightB X A B C < 0 ∧ baryWeightC X A B C < 0) ∧
      ¬(baryWeightC X A B C < 0 ∧ baryWeightA X A B C < 0) := by
  have hAB : A ≠ B := by
    rintro rfl
    exact hD (cross_self_left _ _)
  have hBC : B ≠ C := by
    rintro rfl
    exact hD (cross_self_mid _ _)
  have hCA : C ≠ A := by
    rintro rfl
    exact hD (cross_self_right _ _)
  have hsum := baryWeight_sum (X := X) hD
  have hcombo := baryWeight_combo (X := X) hD
  have hXre : X.re = baryWeightA X A B C * A.re + baryWeightB X A B C * B.re +
      baryWeightC X A B C * C.re := by
    have := congrArg Complex.re hcombo.symm
    simpa [Complex.add_re, Complex.mul_re] using this
  have hXim : X.im = baryWeightA X A B C * A.im + baryWeightB X A B C * B.im +
      baryWeightC X A B C * C.im := by
    have := congrArg Complex.im hcombo.symm
    simpa [Complex.add_im, Complex.mul_im] using this
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hwA, hwB⟩
    have hXC := re_conj_mul_le_one_of_disk_unit hX hC
    have hAC := re_conj_mul_lt_one_of_unit_ne hA hC hCA.symm
    have hBC' := re_conj_mul_lt_one_of_unit_ne hB hC hBC
    have hCC : C.re * C.re + C.im * C.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hC, one_pow]
    have hdot : X.re * C.re + X.im * C.im =
        baryWeightA X A B C * (A.re * C.re + A.im * C.im) +
        baryWeightB X A B C * (B.re * C.re + B.im * C.im) +
        baryWeightC X A B C * (C.re * C.re + C.im * C.im) := by
      rw [hXre, hXim]
      ring
    nlinarith
  · rintro ⟨hwB, hwC⟩
    have hXA := re_conj_mul_le_one_of_disk_unit hX hA
    have hBA := re_conj_mul_lt_one_of_unit_ne hB hA hAB.symm
    have hCA' := re_conj_mul_lt_one_of_unit_ne hC hA hCA
    have hAA : A.re * A.re + A.im * A.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hA, one_pow]
    have hdot : X.re * A.re + X.im * A.im =
        baryWeightA X A B C * (A.re * A.re + A.im * A.im) +
        baryWeightB X A B C * (B.re * A.re + B.im * A.im) +
        baryWeightC X A B C * (C.re * A.re + C.im * A.im) := by
      rw [hXre, hXim]
      ring
    nlinarith
  · rintro ⟨hwC, hwA⟩
    have hXB := re_conj_mul_le_one_of_disk_unit hX hB
    have hAB' := re_conj_mul_lt_one_of_unit_ne hA hB hAB
    have hCB := re_conj_mul_lt_one_of_unit_ne hC hB hBC.symm
    have hBB : B.re * B.re + B.im * B.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hB, one_pow]
    have hdot : X.re * B.re + X.im * B.im =
        baryWeightA X A B C * (A.re * B.re + A.im * B.im) +
        baryWeightB X A B C * (B.re * B.re + B.im * B.im) +
        baryWeightC X A B C * (C.re * B.re + C.im * B.im) := by
      rw [hXre, hXim]
      ring
    nlinarith

/-- Helper expressing `rightSign X U V` in terms of `cross U V X / cross U V W` and
`clockwiseSign U V W`. -/
private lemma rightSign_eq_mul_clockwiseSign (U V W X : ℂ)
    (hD : cross U V W ≠ 0) (hX : cross U V X ≠ 0) :
    rightSign X U V =
      (if 0 < cross U V X / cross U V W then 1 else -1) * clockwiseSign U V W := by
  rcases lt_or_gt_of_ne hD with hD_neg | hD_pos
  · rw [clockwiseSign_of_le_zero (le_of_lt hD_neg), mul_one]
    rcases lt_or_gt_of_ne hX with hX_neg | hX_pos
    · have hq : 0 < cross U V X / cross U V W := div_pos_of_neg_of_neg hX_neg hD_neg
      rw [rightSign_of_le_zero (le_of_lt hX_neg)]
      split_ifs
      rfl
    · have hq : ¬(0 < cross U V X / cross U V W) :=
        not_lt_of_ge (le_of_lt (div_neg_of_pos_of_neg hX_pos hD_neg))
      rw [rightSign_of_pos hX_pos]
      split_ifs
      rfl
  · rw [clockwiseSign_of_pos hD_pos]
    rcases lt_or_gt_of_ne hX with hX_neg | hX_pos
    · have hq : ¬(0 < cross U V X / cross U V W) :=
        not_lt_of_ge (le_of_lt (div_neg_of_neg_of_pos hX_neg hD_pos))
      rw [rightSign_of_le_zero (le_of_lt hX_neg)]
      split_ifs
      ring
    · have hq : 0 < cross U V X / cross U V W := div_pos hX_pos hD_pos
      rw [rightSign_of_pos hX_pos]
      split_ifs
      ring

/-- Equation `\label{relation_1}` (`uncia.tex:230` and Figure 5 `\label{sum_observation}`):
for an inscribed triangle $ABC$ on the unit circle and a point $X$ in the unit disk not lying on the
sidelines of $ABC$,
$(2 [X \in ABC] + 1) \widehat{ABC} =
  \mathcal{R}(X, \overrightarrow{AB}) + \mathcal{R}(X, \overrightarrow{BC}) +
  \mathcal{R}(X, \overrightarrow{CA})$. -/
theorem relation_one {X A B C : ℂ}
    (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) (hX : ‖X‖ ≤ 1)
    (hD : cross A B C ≠ 0)
    (hABX : cross A B X ≠ 0) (hBCX : cross B C X ≠ 0) (hCAX : cross C A X ≠ 0) :
    (2 * inTriangle X A B C + 1) * clockwiseSign A B C =
      rightSign X A B + rightSign X B C + rightSign X C A := by
  have hD_BC : cross B C A ≠ 0 := by rwa [cross_cycle]
  have hD_CA : cross C A B ≠ 0 := by rwa [cross_cycle_twice]
  have hR_AB := rightSign_eq_mul_clockwiseSign A B C X hD hABX
  have hR_BC := rightSign_eq_mul_clockwiseSign B C A X hD_BC hBCX
  have hR_CA := rightSign_eq_mul_clockwiseSign C A B X hD_CA hCAX
  have hcyc_CA : clockwiseSign C A B = clockwiseSign A B C := by
    rw [← clockwiseSign_cycle A B C, ← clockwiseSign_cycle B C A]
  rw [cross_cycle A B C, clockwiseSign_cycle A B C] at hR_BC
  rw [cross_cycle_twice A B C, hcyc_CA] at hR_CA
  change rightSign X A B =
    (if 0 < baryWeightC X A B C then 1 else -1) * clockwiseSign A B C at hR_AB
  change rightSign X B C =
    (if 0 < baryWeightA X A B C then 1 else -1) * clockwiseSign A B C at hR_BC
  change rightSign X C A =
    (if 0 < baryWeightB X A B C then 1 else -1) * clockwiseSign A B C at hR_CA
  rw [hR_AB, hR_BC, hR_CA]
  have hwA_ne : baryWeightA X A B C ≠ 0 := div_ne_zero hBCX hD
  have hwB_ne : baryWeightB X A B C ≠ 0 := div_ne_zero hCAX hD
  have hwC_ne : baryWeightC X A B C ≠ 0 := div_ne_zero hABX hD
  obtain ⟨hnotAB, hnotBC, hnotCA⟩ := not_baryWeight_neg_pair hA hB hC hX hD
  by_cases hmem : X ∈ convexHull ℝ ({A, B, C} : Set ℂ)
  · rw [inTriangle_of_mem hmem]
    rw [mem_convexHull_triangle_iff hD] at hmem
    rcases hmem with ⟨hwA0, hwB0, hwC0⟩
    have hwA_pos : 0 < baryWeightA X A B C := lt_of_le_of_ne hwA0 hwA_ne.symm
    have hwB_pos : 0 < baryWeightB X A B C := lt_of_le_of_ne hwB0 hwB_ne.symm
    have hwC_pos : 0 < baryWeightC X A B C := lt_of_le_of_ne hwC0 hwC_ne.symm
    split_ifs
    ring
  · rw [inTriangle_of_notMem hmem]
    rw [mem_convexHull_triangle_iff hD] at hmem
    rcases lt_or_gt_of_ne hwA_ne with hwA_neg | hwA_pos
    · have hwB_pos : 0 < baryWeightB X A B C :=
        (lt_or_gt_of_ne hwB_ne).resolve_left (fun hwB_neg ↦ hnotAB ⟨hwA_neg, hwB_neg⟩)
      have hwC_pos : 0 < baryWeightC X A B C :=
        (lt_or_gt_of_ne hwC_ne).resolve_left (fun hwC_neg ↦ hnotCA ⟨hwC_neg, hwA_neg⟩)
      have hnotA : ¬(0 < baryWeightA X A B C) := not_lt_of_gt hwA_neg
      split_ifs
      ring
    · rcases lt_or_gt_of_ne hwB_ne with hwB_neg | hwB_pos
      · have hwC_pos : 0 < baryWeightC X A B C :=
          (lt_or_gt_of_ne hwC_ne).resolve_left (fun hwC_neg ↦ hnotBC ⟨hwB_neg, hwC_neg⟩)
        have hnotB : ¬(0 < baryWeightB X A B C) := not_lt_of_gt hwB_neg
        split_ifs
        ring
      · have hwC_neg : baryWeightC X A B C < 0 :=
          (lt_or_gt_of_ne hwC_ne).resolve_right (fun hwC_pos ↦
            hmem ⟨le_of_lt hwA_pos, le_of_lt hwB_pos, le_of_lt hwC_pos⟩)
        have hnotC : ¬(0 < baryWeightC X A B C) := not_lt_of_gt hwC_neg
        split_ifs
        ring

/-- Product identity for $\mathcal{R}(X, \overrightarrow{AB}) \mathcal{R}(C, \overrightarrow{AB})$
in terms of the sign of the third barycentric coordinate `baryWeightC X A B C`. -/
theorem rightSign_mul_rightSign_same_edge {X A B C : ℂ}
    (hD : cross A B C ≠ 0) (hABX : cross A B X ≠ 0) :
    rightSign X A B * rightSign C A B = if 0 < baryWeightC X A B C then 1 else -1 := by
  have hR := rightSign_eq_mul_clockwiseSign A B C X hD hABX
  change rightSign X A B = (if 0 < baryWeightC X A B C then 1 else -1) * rightSign C A B at hR
  have hsq : rightSign C A B * rightSign C A B = 1 := by
    rcases le_or_gt (cross A B C) 0 with hle | hgt
    · rw [rightSign_of_le_zero hle, mul_one]
    · rw [rightSign_of_pos hgt]
      ring
  calc
    rightSign X A B * rightSign C A B
      = (if 0 < baryWeightC X A B C then 1 else -1) * (rightSign C A B * rightSign C A B) := by
        rw [hR, mul_assoc]
    _ = if 0 < baryWeightC X A B C then 1 else -1 := by
        rw [hsq, mul_one]

/-- Product identity for $\mathcal{R}(A, \overrightarrow{XC}) \mathcal{R}(B, \overrightarrow{XC})$
in terms of the signs of the first two barycentric coordinates `baryWeightA` and `baryWeightB`. -/
theorem rightSign_mul_rightSign_ray {X A B C : ℂ}
    (hD : cross A B C ≠ 0) (hBCX : cross B C X ≠ 0) (hCAX : cross C A X ≠ 0) :
    rightSign A X C * rightSign B X C =
      -(if 0 < baryWeightA X A B C then 1 else -1) *
        (if 0 < baryWeightB X A B C then 1 else -1) := by
  have hXCA : cross X C A = cross C A X := cross_cycle_twice C A X
  have hXCB : cross X C B = -cross B C X := by
    simp only [cross, Complex.sub_re, Complex.sub_im]
    ring
  have hD_CA : cross C A B ≠ 0 := by rwa [cross_cycle_twice]
  have hD_BC : cross B C A ≠ 0 := by rwa [cross_cycle]
  have hRA : rightSign A X C = rightSign X C A := by
    unfold rightSign
    rw [hXCA]
  have hRB : rightSign B X C = -rightSign X B C := by
    rcases lt_or_gt_of_ne hBCX with hlt | hgt
    · have hpos : 0 < cross X C B := by linarith
      rw [rightSign_of_pos hpos, rightSign_of_le_zero (le_of_lt hlt)]
    · have hle : cross X C B ≤ 0 := by linarith
      rw [rightSign_of_le_zero hle, rightSign_of_pos hgt]
      ring
  have hR_BC := rightSign_eq_mul_clockwiseSign B C A X hD_BC hBCX
  have hR_CA := rightSign_eq_mul_clockwiseSign C A B X hD_CA hCAX
  have hcyc_CA : clockwiseSign C A B = clockwiseSign A B C := by
    rw [← clockwiseSign_cycle A B C, ← clockwiseSign_cycle B C A]
  rw [cross_cycle A B C, clockwiseSign_cycle A B C] at hR_BC
  rw [cross_cycle_twice A B C, hcyc_CA] at hR_CA
  change rightSign X B C =
    (if 0 < baryWeightA X A B C then 1 else -1) * clockwiseSign A B C at hR_BC
  change rightSign X C A =
    (if 0 < baryWeightB X A B C then 1 else -1) * clockwiseSign A B C at hR_CA
  have hsq : clockwiseSign A B C * clockwiseSign A B C = 1 := by
    rcases le_or_gt (cross A B C) 0 with hle | hgt
    · rw [clockwiseSign_of_le_zero hle, mul_one]
    · rw [clockwiseSign_of_pos hgt]
      ring
  rw [hRA, hRB, hR_CA, hR_BC]
  calc
    (if 0 < baryWeightB X A B C then 1 else -1) * clockwiseSign A B C *
        (-((if 0 < baryWeightA X A B C then 1 else -1) * clockwiseSign A B C))
      = -(if 0 < baryWeightA X A B C then 1 else -1) *
          (if 0 < baryWeightB X A B C then 1 else -1) *
          (clockwiseSign A B C * clockwiseSign A B C) := by ring
    _ = -(if 0 < baryWeightA X A B C then 1 else -1) *
          (if 0 < baryWeightB X A B C then 1 else -1) := by rw [hsq, mul_one]

/-- First case of Equation `\label{relation_3}` (`uncia.tex:282`, Figure 6a
`\label{ab_cx_cases:first}`): when segments $AB$ and $CX$ intersect, $C$ and $X$ lie on opposite
sides of $AB$ (`baryWeightC X A B C < 0`), so $X$ cannot be inside $ABC$, $A$ and $B$ lie on
opposite sides of $CX$, and both products equal $-1$. -/
theorem relation_three_of_intersect {X A B C : ℂ}
    (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) (hX : ‖X‖ ≤ 1)
    (hD : cross A B C ≠ 0)
    (hABX : cross A B X ≠ 0) (hBCX : cross B C X ≠ 0) (hCAX : cross C A X ≠ 0)
    (h_opp : baryWeightC X A B C < 0) :
    inTriangle X A B C = 0 ∧
      rightSign X A B * rightSign C A B = -1 ∧
      rightSign A X C * rightSign B X C = -1 ∧
      2 * inTriangle X A B C =
        rightSign X A B * rightSign C A B - rightSign A X C * rightSign B X C := by
  obtain ⟨_, hnotBC, hnotCA⟩ := not_baryWeight_neg_pair hA hB hC hX hD
  have hwA_ne : baryWeightA X A B C ≠ 0 := div_ne_zero hBCX hD
  have hwB_ne : baryWeightB X A B C ≠ 0 := div_ne_zero hCAX hD
  have hwA_pos : 0 < baryWeightA X A B C :=
    (lt_or_gt_of_ne hwA_ne).resolve_left (fun hwA_neg ↦ hnotCA ⟨h_opp, hwA_neg⟩)
  have hwB_pos : 0 < baryWeightB X A B C :=
    (lt_or_gt_of_ne hwB_ne).resolve_left (fun hwB_neg ↦ hnotBC ⟨hwB_neg, h_opp⟩)
  have hnotMem : X ∉ convexHull ℝ ({A, B, C} : Set ℂ) := by
    rw [mem_convexHull_triangle_iff hD]
    rintro ⟨_, _, hwC0⟩
    linarith
  have hnotC : ¬(0 < baryWeightC X A B C) := not_lt_of_gt h_opp
  have h1 : inTriangle X A B C = 0 := inTriangle_of_notMem hnotMem
  have h2 : rightSign X A B * rightSign C A B = -1 := by
    rw [rightSign_mul_rightSign_same_edge hD hABX]
    split_ifs
    rfl
  have h3 : rightSign A X C * rightSign B X C = -1 := by
    rw [rightSign_mul_rightSign_ray hD hBCX hCAX]
    split_ifs
    ring
  refine ⟨h1, h2, h3, ?_⟩
  rw [h1, h2, h3]
  ring

/-- Second case of Equation `\label{relation_3}` (`uncia.tex:282`, Figure 6b
`\label{ab_cx_cases:second}`): when segments $AB$ and $CX$ do not intersect, $C$ and $X$ lie on the
same side of $AB$ (`0 < baryWeightC X A B C`), so
$\mathcal{R}(X, \overrightarrow{AB}) \mathcal{R}(C, \overrightarrow{AB}) = 1$, and $X$ lies inside
triangle $ABC$ if and only if line $CX$ separates $A$ and $B$ (i.e.
$\mathcal{R}(A, \overrightarrow{XC}) \mathcal{R}(B, \overrightarrow{XC}) = -1$). -/
theorem relation_three_of_not_intersect {X A B C : ℂ}
    (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) (hX : ‖X‖ ≤ 1)
    (hD : cross A B C ≠ 0)
    (hABX : cross A B X ≠ 0) (hBCX : cross B C X ≠ 0) (hCAX : cross C A X ≠ 0)
    (h_same : 0 < baryWeightC X A B C) :
    rightSign X A B * rightSign C A B = 1 ∧
      2 * inTriangle X A B C =
        rightSign X A B * rightSign C A B - rightSign A X C * rightSign B X C := by
  obtain ⟨hnotAB, _, _⟩ := not_baryWeight_neg_pair hA hB hC hX hD
  have hwA_ne : baryWeightA X A B C ≠ 0 := div_ne_zero hBCX hD
  have hwB_ne : baryWeightB X A B C ≠ 0 := div_ne_zero hCAX hD
  have h1 : rightSign X A B * rightSign C A B = 1 := by
    rw [rightSign_mul_rightSign_same_edge hD hABX]
    split_ifs
    rfl
  refine ⟨h1, ?_⟩
  rw [h1, rightSign_mul_rightSign_ray hD hBCX hCAX]
  by_cases hmem : X ∈ convexHull ℝ ({A, B, C} : Set ℂ)
  · rw [inTriangle_of_mem hmem]
    rw [mem_convexHull_triangle_iff hD] at hmem
    rcases hmem with ⟨hwA0, hwB0, _⟩
    have hwA_pos : 0 < baryWeightA X A B C := lt_of_le_of_ne hwA0 hwA_ne.symm
    have hwB_pos : 0 < baryWeightB X A B C := lt_of_le_of_ne hwB0 hwB_ne.symm
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hwA_pos)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hwB_pos))]
    ring
  · rw [inTriangle_of_notMem hmem]
    rw [mem_convexHull_triangle_iff hD] at hmem
    rcases lt_or_gt_of_ne hwA_ne with hwA_neg | hwA_pos
    · have hwB_pos : 0 < baryWeightB X A B C :=
        (lt_or_gt_of_ne hwB_ne).resolve_left (fun hwB_neg ↦ hnotAB ⟨hwA_neg, hwB_neg⟩)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt_of_gt hwA_neg h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hwB_pos))]
      ring
    · have hwB_neg : baryWeightB X A B C < 0 :=
        (lt_or_gt_of_ne hwB_ne).resolve_right (fun hwB_pos ↦
          hmem ⟨le_of_lt hwA_pos, le_of_lt hwB_pos, le_of_lt h_same⟩)
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hwA_pos)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt_of_gt hwB_neg h))]
      ring

/-- Equation `\label{relation_3}` (`uncia.tex:281`): for an inscribed triangle $ABC$ on the unit
circle and a point $X$ in the unit disk not lying on the sidelines of $ABC$,
$2 [X \in ABC] = \mathcal{R}(X, \overrightarrow{AB}) \mathcal{R}(C, \overrightarrow{AB}) -
  \mathcal{R}(A, \overrightarrow{XC}) \mathcal{R}(B, \overrightarrow{XC})$. -/
theorem relation_three {X A B C : ℂ}
    (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) (hX : ‖X‖ ≤ 1)
    (hD : cross A B C ≠ 0)
    (hABX : cross A B X ≠ 0) (hBCX : cross B C X ≠ 0) (hCAX : cross C A X ≠ 0) :
    2 * inTriangle X A B C =
      rightSign X A B * rightSign C A B - rightSign A X C * rightSign B X C := by
  have hwC_ne : baryWeightC X A B C ≠ 0 := div_ne_zero hABX hD
  rcases lt_or_gt_of_ne hwC_ne with h_opp | h_same
  · exact (relation_three_of_intersect hA hB hC hX hD hABX hBCX hCAX h_opp).2.2.2
  · exact (relation_three_of_not_intersect hA hB hC hX hD hABX hBCX hCAX h_same).2

end Papers.arxiv_2601_02929
