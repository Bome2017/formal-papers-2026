module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarkko Kari, Sébastien Labbé, Pieter
   Mostert, "An aperiodic set of Wang tiles for every quadratic irrational", arXiv:2606.24693,
   https://arxiv.org/abs/2606.24693. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24693.EquationSymmetries

import Mathlib.Tactic.LinearCombination

/-!
# Trapezium and Generic-Position Solutions of the Quadrilateral Equation

This module completes the six-case geometric classification of the real solution locus `quadSolSet`
of the bilinear quadrilateral equation $E(\alpha, \beta) = (0, 0)$ by treating both trapezium
orientations and the generic non-parallel-opposite-sides case in Plücker coordinates, proving
finiteness and propagation of irrationality across real solutions, and verifying all nine concrete
benchmark quadrilaterals in .

## Main declarations

* `lineInterABCD`, `existsUnique_mem_affineLines_of_not_parallel`,
  `quadSolSet_of_trapezium_AC_BD_inter_eq_zero`,
  `quadSolSet_eq_empty_of_trapezium_AC_BD_origin_mem_line`,
  `quadSolSet_of_trapezium_AC_BD_origin_notMem_line`,
  `quadSolSet_of_trapezium_AB_CD_inter_eq_zero`,
  `quadSolSet_eq_empty_of_trapezium_AB_CD_origin_mem_line`,
  `quadSolSet_of_trapezium_AB_CD_origin_notMem_line`:
  unique intersection point of non-parallel opposite side lines and complete solution formulas for
  both trapezium orientations ($AC \parallel BD, AB \nparallel CD$ and
  $AB \parallel CD, AC \nparallel BD$).
* `quadSolSet_eq_empty_of_generic_discr_lt_zero`, `quadSolSet_of_generic_discr_nonneg`,
  `finite_quadSolSet_of_hasNonParallelOppositeSides`,
  `irrational_of_mem_quadSolSet_generic_int`:
  generic-position Plücker quadratic formula when opposite sides are non-parallel, finiteness of the
  real solution set, and propagation of irrationality across all real solutions for integer
  vertices.
* `table2_row1_solutions` .. `table2_row9_solutions`:
  complete solution-set verifications for all nine benchmark quadrilaterals.

## Source correspondence

* `main.tex`:
  - :
    - , ,
      : `lineInterABCD`,
      `existsUnique_mem_affineLines_of_not_parallel`,
      `quadSolSet_of_trapezium_AC_BD_inter_eq_zero`,
      `quadSolSet_eq_empty_of_trapezium_AC_BD_origin_mem_line`,
      `quadSolSet_of_trapezium_AC_BD_origin_notMem_line`,
      `quadSolSet_of_trapezium_AB_CD_inter_eq_zero`,
      `quadSolSet_eq_empty_of_trapezium_AB_CD_origin_mem_line`,
      `quadSolSet_of_trapezium_AB_CD_origin_notMem_line`.
    - , ,
      :
      `quadSolSet_eq_empty_of_generic_discr_lt_zero`, `quadSolSet_of_generic_discr_nonneg`,
      `finite_quadSolSet_of_hasNonParallelOppositeSides`,
      `irrational_of_mem_quadSolSet_generic_int`.
  - :
    `table2_row1_solutions`, `table2_row2_solutions`, `table2_row3_solutions`,
    `table2_row4_solutions`, `table2_row5_solutions`, `table2_row6_solutions`,
    `table2_row7_solutions`, `table2_row8_solutions`, `table2_row9_solutions`.

## Formalization Notes

* In  (`main.tex` lines 3175–3250):
  - In row 2 (`A = (-1, 1), B = (4, 2), C = (3, -2), D = (-3, -4)`, line 3175), the printed
    discriminant $\Delta = 72$ and irrational roots do not match the listed vertices; for those
    vertices $\Delta = 9$ and `quadSolSet = {(1/3, -1/4), (2/5, -1)}` (`table2_row2_solutions`).
  - In row 3 (line 3204), $\Delta = 481$ is annotated as $13 \cdot 7$ instead of $13 \cdot 37$
    (while $\Delta = 481$ and the displayed roots are exact; `table2_row3_solutions`).
  - In row 7 (`A = (-9, -3), B = (-2, 8), C = (7, 9), D = (0, -2)`, lines 3243–3248),
    $\Delta = 4096$ and the unique solution $(39/46, 15/16)$ are exact (`table2_row7_solutions`),
    arising from the crossed-trapezium case $AB \parallel CD, AC \nparallel BD$ ($B - A = C - D$,
    so $ABCD$ rather than $ABDC$ is a parallelogram).
-/

@[expose] public section

namespace Papers.arxiv_2606_24693

/-! #### Case (iv): Trapezium with $AC \parallel BD$ and $AB \nparallel CD$ -/

/-- Intersection point $P = A + \frac{\det_2(C - A, C - D)}{\det_2(B - A, C - D)} (B - A)$ of the
lines through $AB$ and $CD$ when $AB$ and $CD$ are not parallel. -/
noncomputable def lineInterABCD (A B C D : ℝ × ℝ) : ℝ × ℝ :=
  A + (det2 (C - A) (C - D) / det2 (B - A) (C - D)) • (B - A)

theorem lineInterABCD_def (A B C D : ℝ × ℝ) :
    lineInterABCD A B C D =
      A + (det2 (C - A) (C - D) / det2 (B - A) (C - D)) • (B - A) := rfl

private lemma det2_BA_CD_ne_zero {A B C D : ℝ × ℝ} (hAB : ¬ AreParallel (A - B) (C - D)) :
    det2 (B - A) (C - D) ≠ 0 := by
  rw [areParallel_iff] at hAB
  rw [← neg_sub A B, det2_neg_left]
  exact neg_ne_zero.mpr hAB

/-- Cramer-rule identity
$\det_2(B - A, C - D) \cdot P = \det_2(C, D)(A - B) - \det_2(A, B)(C - D)$ for `lineInterABCD`. -/
theorem smul_lineInterABCD (A B C D : ℝ × ℝ) (hAB : ¬ AreParallel (A - B) (C - D)) :
    det2 (B - A) (C - D) • lineInterABCD A B C D =
      det2 C D • (A - B) - det2 A B • (C - D) := by
  have hden : det2 (B - A) (C - D) ≠ 0 := det2_BA_CD_ne_zero hAB
  rw [lineInterABCD_def, smul_add, smul_smul, mul_div_cancel₀ _ hden]
  ext <;> simp only [det2_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- Membership in both side lines $\{A + s(B - A)\}$ and $\{C + u(D - C)\}$ is equivalent to
equality with `lineInterABCD A B C D` whenever $AB \nparallel CD$. -/
theorem mem_affineLines_iff_eq_lineInterABCD {A B C D P : ℝ × ℝ}
    (hAB : ¬ AreParallel (A - B) (C - D)) :
    (P ∈ {A + s • (B - A) | s : ℝ} ∧ P ∈ {C + u • (D - C) | u : ℝ}) ↔
      P = lineInterABCD A B C D := by
  have hden : det2 (B - A) (C - D) ≠ 0 := det2_BA_CD_ne_zero hAB
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨u, hu⟩⟩
    have hs : s = det2 (C - A) (C - D) / det2 (B - A) (C - D) := by
      rw [eq_div_iff hden]
      have h1 : C.1 + u * (D.1 - C.1) = A.1 + s * (B.1 - A.1) := congrArg Prod.fst hu
      have h2 : C.2 + u * (D.2 - C.2) = A.2 + s * (B.2 - A.2) := congrArg Prod.snd hu
      simp only [det2_def, Prod.fst_sub, Prod.snd_sub]
      linear_combination -(C.2 - D.2) * h1 + (C.1 - D.1) * h2
    rw [hs, lineInterABCD_def]
  · rintro rfl
    refine ⟨⟨det2 (C - A) (C - D) / det2 (B - A) (C - D), (lineInterABCD_def A B C D).symm⟩,
      ⟨det2 (B - A) (C - A) / det2 (B - A) (C - D), ?_⟩⟩
    have hsmul : det2 (B - A) (C - D) •
        (C + (det2 (B - A) (C - A) / det2 (B - A) (C - D)) • (D - C)) =
        det2 (B - A) (C - D) • lineInterABCD A B C D := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hden, smul_lineInterABCD A B C D hAB]
      ext <;> simp only [det2_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    exact (smul_right_inj hden).mp hsmul

/-- When $AB \nparallel CD$, `lineInterABCD A B C D` is the unique point lying simultaneously on
the affine line $\{A + s(B - A) \mid s \in \mathbb{R}\}$ and the affine line
$\{C + u(D - C) \mid u \in \mathbb{R}\}$. -/
theorem existsUnique_mem_affineLines_of_not_parallel {A B C D : ℝ × ℝ}
    (hAB : ¬ AreParallel (A - B) (C - D)) :
    ∃! P : ℝ × ℝ,
      P ∈ {A + s • (B - A) | s : ℝ} ∧ P ∈ {C + u • (D - C) | u : ℝ} :=
  ⟨lineInterABCD A B C D, (mem_affineLines_iff_eq_lineInterABCD hAB).mpr rfl,
    fun _ hP ↦ (mem_affineLines_iff_eq_lineInterABCD hAB).mp hP⟩

/-- If $AB \nparallel CD$, then $A - B - C + D \ne (0, 0)$. -/
theorem fourAlt_ne_zero_of_not_parallel_AB_CD {A B C D : ℝ × ℝ}
    (hAB : ¬ AreParallel (A - B) (C - D)) :
    A - B - C + D ≠ (0, 0) := by
  intro hZ
  apply hAB
  rw [areParallel_iff]
  have h1 : A.1 - B.1 = C.1 - D.1 := by
    have hf := congrArg Prod.fst hZ
    simp only [Prod.fst_add, Prod.fst_sub] at hf
    linarith
  have h2 : A.2 - B.2 = C.2 - D.2 := by
    have hs := congrArg Prod.snd hZ
    simp only [Prod.snd_add, Prod.snd_sub] at hs
    linarith
  simp only [det2_def, Prod.fst_sub, Prod.snd_sub, h1, h2]
  ring

/-- If $AC \parallel BD$, then $A - C$ and $B - D$ are both parallel to $A - B - C + D$. -/
theorem areParallel_fourAlt_of_parallel_AC_BD {A B C D : ℝ × ℝ}
    (hAC : AreParallel (A - C) (B - D)) :
    AreParallel (A - C) (A - B - C + D) ∧ AreParallel (B - D) (A - B - C + D) := by
  rw [areParallel_iff] at hAC
  simp only [areParallel_iff, det2_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    at hAC ⊢
  exact ⟨by linear_combination -hAC, by linear_combination -hAC⟩

/-- Plücker identity $\det_2(A - C, B - D) = \det_2(A, B) + \det_2(B, C) + \det_2(C, D) +
\det_2(D, A)$. -/
theorem det2_plucker_sum_AC_BD {R : Type*} [CommRing R] (A B C D : R × R) :
    det2 A B + det2 B C + det2 C D + det2 D A = det2 (A - C) (B - D) := by
  simp only [det2_def, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Plücker identity $\det_2(A - B, C - D) = \det_2(A, C) + \det_2(C, B) + \det_2(B, D) +
\det_2(D, A)$. -/
theorem det2_plucker_sum_AB_CD {R : Type*} [CommRing R] (A B C D : R × R) :
    det2 A C + det2 C B + det2 B D + det2 D A = det2 (A - B) (C - D) := by
  simp only [det2_def, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Universal linear pairing identity
$\det_2(E(\alpha, \beta), A - B - C + D) = -(\det_2(A, B) + \det_2(A, C) + \det_2(D, A)) +
\alpha \det_2(A - C, B - D) + \beta \det_2(A - B, C - D)$ over any commutative ring. -/
theorem det2_quadEvalRing_fourAlt {R : Type*} [CommRing R] (A B C D : R × R) (α β : R) :
    det2 (quadEvalRing A B C D α β) (A - B - C + D) =
      -(det2 A B + det2 A C + det2 D A) +
        α * det2 (A - C) (B - D) + β * det2 (A - B) (C - D) := by
  simp only [det2_def, quadEvalRing_fst, quadEvalRing_snd, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub]
  ring

/-- When $AB \nparallel CD$, the $\beta$-denominator
$\det_2(A, C) + \det_2(C, B) + \det_2(B, D) + \det_2(D, A)$ is nonzero. -/
theorem trapezium_AC_BD_denom_beta_ne_zero {A B C D : ℝ × ℝ}
    (hAB : ¬ AreParallel (A - B) (C - D)) :
    det2 A C + det2 C B + det2 B D + det2 D A ≠ 0 := by
  rw [det2_plucker_sum_AB_CD]
  exact areParallel_iff.not.mp hAB

private lemma lineInterABCD_eq_zero_iff {A B C D : ℝ × ℝ}
    (hAB : ¬ AreParallel (A - B) (C - D)) :
    lineInterABCD A B C D = (0, 0) ↔ det2 A B = 0 ∧ det2 C D = 0 := by
  have hden : det2 (B - A) (C - D) ≠ 0 := det2_BA_CD_ne_zero hAB
  have hsmul := smul_lineInterABCD A B C D hAB
  constructor
  · intro hP
    rw [hP, Prod.mk_zero_zero, smul_zero] at hsmul
    have h1 : det2 C D * (A.1 - B.1) - det2 A B * (C.1 - D.1) = 0 :=
      congrArg Prod.fst hsmul.symm
    have h2 : det2 C D * (A.2 - B.2) - det2 A B * (C.2 - D.2) = 0 :=
      congrArg Prod.snd hsmul.symm
    have hCD : det2 C D * det2 (B - A) (C - D) = 0 := by
      simp only [det2_def, Prod.fst_sub, Prod.snd_sub] at h1 h2 ⊢
      linear_combination -(C.2 - D.2) * h1 + (C.1 - D.1) * h2
    have hAB0 : det2 A B * det2 (B - A) (C - D) = 0 := by
      simp only [det2_def, Prod.fst_sub, Prod.snd_sub] at h1 h2 ⊢
      linear_combination -(A.2 - B.2) * h1 + (A.1 - B.1) * h2
    exact ⟨(mul_eq_zero.mp hAB0).resolve_right hden, (mul_eq_zero.mp hCD).resolve_right hden⟩
  · rintro ⟨hAB0, hCD0⟩
    rw [hAB0, hCD0, zero_smul, zero_smul, sub_zero] at hsmul
    change det2 (B - A) (C - D) • lineInterABCD A B C D = (0 : ℝ × ℝ) at hsmul
    exact (smul_eq_zero.mp hsmul).resolve_left hden

/-- Determinant formula $\det_2(\mathrm{lineInterABCD}(A, B, C, D), A - B - C + D) =
-(\det_2(A, B) + \det_2(D, C))$ whenever $AB \nparallel CD$. -/
theorem det2_lineInterABCD_fourAlt {A B C D : ℝ × ℝ}
    (hAB : ¬ AreParallel (A - B) (C - D)) :
    det2 (lineInterABCD A B C D) (A - B - C + D) = -(det2 A B + det2 D C) := by
  have hden : det2 (B - A) (C - D) ≠ 0 := det2_BA_CD_ne_zero hAB
  have hsmul := congrArg (fun u ↦ det2 u (A - B - C + D)) (smul_lineInterABCD A B C D hAB)
  rw [det2_smul_left] at hsmul
  apply mul_left_cancel₀ hden
  rw [hsmul]
  simp only [det2_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

/-- When $AB \nparallel CD$, the line $\{P + t(A - B - C + D) \mid t \in \mathbb{R}\}$ through
$P = \mathrm{lineInterABCD}(A, B, C, D)$ passes through $(0, 0)$ if and only if
$\det_2(A, B) + \det_2(D, C) = 0$. -/
theorem origin_mem_trapeziumLine_iff {A B C D : ℝ × ℝ}
    (hAB : ¬ AreParallel (A - B) (C - D)) :
    (0, 0) ∈ {lineInterABCD A B C D + t • (A - B - C + D) | t : ℝ} ↔
      det2 A B + det2 D C = 0 := by
  have hV : A - B - C + D ≠ (0, 0) := fourAlt_ne_zero_of_not_parallel_AB_CD hAB
  constructor
  · rintro ⟨t, ht⟩
    have hP : lineInterABCD A B C D = (-t) • (A - B - C + D) := by
      have hf := congrArg Prod.fst ht
      have hs := congrArg Prod.snd ht
      ext
      · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at hf ⊢; linarith
      · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at hs ⊢; linarith
    have hdet : det2 (lineInterABCD A B C D) (A - B - C + D) = 0 := by
      rw [hP, det2_smul_left, det2_self, mul_zero]
    rw [det2_lineInterABCD_fourAlt hAB, neg_eq_zero] at hdet
    exact hdet
  · intro hsum
    have hpar : AreParallel (A - B - C + D) (lineInterABCD A B C D) := by
      rw [areParallel_comm, areParallel_iff, det2_lineInterABCD_fourAlt hAB, hsum, neg_zero]
    rcases (areParallel_iff_eq_zero_or_exists_smul.mp hpar).resolve_left hV with ⟨t, ht⟩
    refine ⟨-t, ?_⟩
    rw [ht]
    ext <;> simp <;> ring

private lemma trapezium_AC_BD_system_iff {A B C D : ℝ × ℝ}
    (hAC : AreParallel (A - C) (B - D)) (hAB : ¬ AreParallel (A - B) (C - D))
    (α β : ℝ) :
    (α, β) ∈ quadSolSet A B C D ↔
      β = (det2 A B + det2 A C + det2 D A) / (det2 A C + det2 C B + det2 B D + det2 D A) ∧
        α * (det2 A B + det2 D C) = det2 A B := by
  let V : ℝ × ℝ := A - B - C + D
  let W : ℝ × ℝ := A - B
  have hden : det2 A C + det2 C B + det2 B D + det2 D A ≠ 0 :=
    trapezium_AC_BD_denom_beta_ne_zero hAB
  have hVW : det2 V W ≠ 0 := by
    have heq : det2 V W = det2 (A - B) (C - D) := by
      dsimp [V, W]
      simp only [det2_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [heq]
    exact areParallel_iff.not.mp hAB
  rw [areParallel_iff] at hAC
  have hbasis : ∀ U : ℝ × ℝ, U = (0, 0) ↔ det2 U V = 0 ∧ det2 U W = 0 := fun U ↦
    ⟨fun h ↦ h ▸ ⟨det2_zero_left V, det2_zero_left W⟩, fun ⟨hUV, hUW⟩ ↦ by
      have hU1 : U.1 * det2 V W = 0 := by
        simp only [det2_def] at hUV hUW ⊢; linear_combination -W.1 * hUV + V.1 * hUW
      have hU2 : U.2 * det2 V W = 0 := by
        simp only [det2_def] at hUV hUW ⊢; linear_combination -W.2 * hUV + V.2 * hUW
      exact Prod.ext ((mul_eq_zero.mp hU1).resolve_right hVW)
        ((mul_eq_zero.mp hU2).resolve_right hVW)⟩
  rw [mem_quadSolSet_iff]
  dsimp only
  rw [hbasis]
  have hEV : det2 (quadEval A B C D α β) V =
      -(det2 A B + det2 A C + det2 D A) +
        β * (det2 A C + det2 C B + det2 B D + det2 D A) := by
    dsimp [V]
    rw [quadEval_eq_quadEvalRing, det2_quadEvalRing_fourAlt, hAC, mul_zero, add_zero,
      det2_plucker_sum_AB_CD]
  have hEW_id : det2 (quadEval A B C D α β) W =
      -det2 A B + α * (det2 A B + det2 D C) + α * det2 (A - C) (B - D) +
        α * (β * (det2 A C + det2 C B + det2 B D + det2 D A) -
          (det2 A B + det2 A C + det2 D A)) := by
    dsimp [W]
    simp only [det2_def, quadEval_fst, quadEval_snd, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [hAC, mul_zero, add_zero] at hEW_id
  constructor
  · rintro ⟨h1, h2⟩
    have hβ : β = (det2 A B + det2 A C + det2 D A) /
        (det2 A C + det2 C B + det2 B D + det2 D A) := by
      rw [eq_div_iff hden]; linarith [hEV.symm.trans h1]
    have hβmul : β * (det2 A C + det2 C B + det2 B D + det2 D A) =
        det2 A B + det2 A C + det2 D A := by rw [hβ, div_mul_cancel₀ _ hden]
    rw [hβmul, sub_self, mul_zero, add_zero] at hEW_id
    exact ⟨hβ, by linarith [hEW_id, h2]⟩
  · rintro ⟨hβ, hα⟩
    have hβmul : β * (det2 A C + det2 C B + det2 B D + det2 D A) =
        det2 A B + det2 A C + det2 D A := by rw [hβ, div_mul_cancel₀ _ hden]
    rw [hβmul, sub_self, mul_zero, add_zero] at hEW_id
    exact ⟨by linarith [hEV, hβmul], by linarith [hEW_id, hα]⟩

/-- Trapezium subcase (iv.1): if $AC \parallel BD$, $AB \nparallel CD$, and
$\mathrm{lineInterABCD}(A, B, C, D) = (0, 0)$, then `quadSolSet A B C D` is the horizontal line
$\{(\alpha, \beta) \mid
\beta = \frac{p_{AB} + p_{AC} + p_{DA}}{p_{AC} + p_{CB} + p_{BD} + p_{DA}}\}$. -/
theorem quadSolSet_of_trapezium_AC_BD_inter_eq_zero {A B C D : ℝ × ℝ}
    (hAC : AreParallel (A - C) (B - D)) (hAB : ¬ AreParallel (A - B) (C - D))
    (hP : lineInterABCD A B C D = (0, 0)) :
    quadSolSet A B C D =
      {p | p.2 = (det2 A B + det2 A C + det2 D A) /
        (det2 A C + det2 C B + det2 B D + det2 D A)} := by
  rcases (lineInterABCD_eq_zero_iff hAB).mp hP with ⟨hAB0, hCD0⟩
  have hDC0 : det2 D C = 0 := by rw [det2_swap, hCD0, neg_zero]
  ext ⟨α, β⟩
  rw [trapezium_AC_BD_system_iff hAC hAB]
  simp [hAB0, hDC0]

/-- Trapezium subcase (iv.2): if $AC \parallel BD$, $AB \nparallel CD$,
$P = \mathrm{lineInterABCD}(A, B, C, D) \ne (0, 0)$, and the line through $P$ parallel to $AC, BD$
passes through $(0, 0)$, then `quadSolSet A B C D = ∅`. -/
theorem quadSolSet_eq_empty_of_trapezium_AC_BD_origin_mem_line {A B C D : ℝ × ℝ}
    (hAC : AreParallel (A - C) (B - D)) (hAB : ¬ AreParallel (A - B) (C - D))
    (hP : lineInterABCD A B C D ≠ (0, 0))
    (horig : (0, 0) ∈ {lineInterABCD A B C D + t • (A - B - C + D) | t : ℝ}) :
    quadSolSet A B C D = ∅ := by
  have hsum : det2 A B + det2 D C = 0 := (origin_mem_trapeziumLine_iff hAB).mp horig
  have hAB_ne : det2 A B ≠ 0 := fun hAB0 ↦ by
    have hCD0 : det2 C D = 0 := by rw [det2_swap]; linarith
    exact hP ((lineInterABCD_eq_zero_iff hAB).mpr ⟨hAB0, hCD0⟩)
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨α, β⟩ hp
  rcases (trapezium_AC_BD_system_iff hAC hAB α β).mp hp with ⟨_, hα⟩
  rw [hsum, mul_zero] at hα
  exact hAB_ne hα.symm

/-- In trapezium subcase (iv.3), when the line through `lineInterABCD A B C D` parallel to $AC, BD$
does not pass through $(0, 0)$, the $\alpha$-denominator $\det_2(A, B) + \det_2(D, C)$ is
nonzero. -/
theorem trapezium_AC_BD_denom_alpha_ne_zero {A B C D : ℝ × ℝ}
    (hAB : ¬ AreParallel (A - B) (C - D))
    (horig : (0, 0) ∉ {lineInterABCD A B C D + t • (A - B - C + D) | t : ℝ}) :
    det2 A B + det2 D C ≠ 0 :=
  (origin_mem_trapeziumLine_iff hAB).not.mp horig

/-- Trapezium subcase (iv.3): if $AC \parallel BD$, $AB \nparallel CD$, and the line through
$P = \mathrm{lineInterABCD}(A, B, C, D)$ parallel to $AC, BD$ does not pass through $(0, 0)$, then
`quadSolSet A B C D` consists of the unique point
$(\frac{p_{AB}}{p_{AB} + p_{DC}},
\frac{p_{AB} + p_{AC} + p_{DA}}{p_{AC} + p_{CB} + p_{BD} + p_{DA}})$. -/
theorem quadSolSet_of_trapezium_AC_BD_origin_notMem_line {A B C D : ℝ × ℝ}
    (hAC : AreParallel (A - C) (B - D)) (hAB : ¬ AreParallel (A - B) (C - D))
    (horig : (0, 0) ∉ {lineInterABCD A B C D + t • (A - B - C + D) | t : ℝ}) :
    quadSolSet A B C D =
      {(det2 A B / (det2 A B + det2 D C),
        (det2 A B + det2 A C + det2 D A) /
          (det2 A C + det2 C B + det2 B D + det2 D A))} := by
  have hsum : det2 A B + det2 D C ≠ 0 := trapezium_AC_BD_denom_alpha_ne_zero hAB horig
  ext ⟨α, β⟩
  rw [trapezium_AC_BD_system_iff hAC hAB, Set.mem_singleton_iff, Prod.mk.injEq,
    eq_div_iff hsum, and_comm]

/-! #### Case (v): Trapezium with $AB \parallel CD$ and $AC \nparallel BD$ -/

/-- When $AC \nparallel BD$, the $\alpha$-denominator
$\det_2(A, B) + \det_2(B, C) + \det_2(C, D) + \det_2(D, A)$ is nonzero. -/
theorem trapezium_AB_CD_denom_alpha_ne_zero {A B C D : ℝ × ℝ}
    (hAC : ¬ AreParallel (A - C) (B - D)) :
    det2 A B + det2 B C + det2 C D + det2 D A ≠ 0 :=
  trapezium_AC_BD_denom_beta_ne_zero (B := C) (C := B) hAC

private lemma fourAlt_swap_BC (A B C D : ℝ × ℝ) :
    A - C - B + D = A - B - C + D := by
  ext <;> simp <;> ring

/-- Trapezium subcase (v.1): if $AB \parallel CD$, $AC \nparallel BD$, and the intersection point
$\mathrm{lineInterABCD}(A, C, B, D)$ of $AC$ and $BD$ is $(0, 0)$, then `quadSolSet A B C D` is
$\{(\alpha, \beta) \mid
\alpha = \frac{p_{AC} + p_{AB} + p_{DA}}{p_{AB} + p_{BC} + p_{CD} + p_{DA}}\}$. -/
theorem quadSolSet_of_trapezium_AB_CD_inter_eq_zero {A B C D : ℝ × ℝ}
    (hAB : AreParallel (A - B) (C - D)) (hAC : ¬ AreParallel (A - C) (B - D))
    (hP : lineInterABCD A C B D = (0, 0)) :
    quadSolSet A B C D =
      {p | p.1 = (det2 A C + det2 A B + det2 D A) /
        (det2 A B + det2 B C + det2 C D + det2 D A)} := by
  have h4 := quadSolSet_of_trapezium_AC_BD_inter_eq_zero hAB hAC hP
  ext ⟨α, β⟩
  rw [← mem_quadSolSet_swap_iff, h4]
  rfl

/-- Trapezium subcase (v.2): if $AB \parallel CD$, $AC \nparallel BD$,
$P = \mathrm{lineInterABCD}(A, C, B, D) \ne (0, 0)$, and the line through $P$ parallel to $AB, CD$
passes through $(0, 0)$, then `quadSolSet A B C D = ∅`. -/
theorem quadSolSet_eq_empty_of_trapezium_AB_CD_origin_mem_line {A B C D : ℝ × ℝ}
    (hAB : AreParallel (A - B) (C - D)) (hAC : ¬ AreParallel (A - C) (B - D))
    (hP : lineInterABCD A C B D ≠ (0, 0))
    (horig : (0, 0) ∈ {lineInterABCD A C B D + t • (A - B - C + D) | t : ℝ}) :
    quadSolSet A B C D = ∅ := by
  rw [← fourAlt_swap_BC] at horig
  rw [quadSolSet_swap, quadSolSet_eq_empty_of_trapezium_AC_BD_origin_mem_line hAB hAC hP horig,
    Set.image_empty]

/-- In trapezium subcase (v.3), when the line through `lineInterABCD A C B D` parallel to $AB, CD$
does not pass through $(0, 0)$, the $\beta$-denominator $\det_2(A, C) + \det_2(D, B)$ is
nonzero. -/
theorem trapezium_AB_CD_denom_beta_ne_zero {A B C D : ℝ × ℝ}
    (hAC : ¬ AreParallel (A - C) (B - D))
    (horig : (0, 0) ∉ {lineInterABCD A C B D + t • (A - B - C + D) | t : ℝ}) :
    det2 A C + det2 D B ≠ 0 := by
  rw [← fourAlt_swap_BC] at horig
  exact trapezium_AC_BD_denom_alpha_ne_zero hAC horig

/-- Trapezium subcase (v.3): if $AB \parallel CD$, $AC \nparallel BD$, and the line through
$P = \mathrm{lineInterABCD}(A, C, B, D)$ parallel to $AB, CD$ does not pass through $(0, 0)$, then
`quadSolSet A B C D` consists of the unique point
$(\frac{p_{AC} + p_{AB} + p_{DA}}{p_{AB} + p_{BC} + p_{CD} + p_{DA}},
\frac{p_{AC}}{p_{AC} + p_{DB}})$. -/
theorem quadSolSet_of_trapezium_AB_CD_origin_notMem_line {A B C D : ℝ × ℝ}
    (hAB : AreParallel (A - B) (C - D)) (hAC : ¬ AreParallel (A - C) (B - D))
    (horig : (0, 0) ∉ {lineInterABCD A C B D + t • (A - B - C + D) | t : ℝ}) :
    quadSolSet A B C D =
      {((det2 A C + det2 A B + det2 D A) /
          (det2 A B + det2 B C + det2 C D + det2 D A),
        det2 A C / (det2 A C + det2 D B))} := by
  rw [← fourAlt_swap_BC] at horig
  rw [quadSolSet_swap, quadSolSet_of_trapezium_AC_BD_origin_notMem_line hAB hAC horig,
    Set.image_singleton, Prod.swap_prod_mk]

/-! #### Case (vi): Generic position (`HasNonParallelOppositeSides`) -/

/-- When $ABDC$ has non-parallel opposite sides, the $\alpha$-denominator
$\det_2(A, B) + \det_2(B, C) + \det_2(C, D) + \det_2(D, A)$ is nonzero. -/
theorem generic_denom_alpha_ne_zero {A B C D : ℝ × ℝ}
    (h : HasNonParallelOppositeSides A B C D) :
    det2 A B + det2 B C + det2 C D + det2 D A ≠ 0 := by
  rw [det2_plucker_sum_AC_BD]
  exact (hasNonParallelOppositeSides_iff.mp h).2

/-- When $ABDC$ has non-parallel opposite sides, the $\beta$-denominator
$\det_2(A, C) + \det_2(C, B) + \det_2(B, D) + \det_2(D, A)$ is nonzero. -/
theorem generic_denom_beta_ne_zero {A B C D : ℝ × ℝ}
    (h : HasNonParallelOppositeSides A B C D) :
    det2 A C + det2 C B + det2 B D + det2 D A ≠ 0 := by
  rw [det2_plucker_sum_AB_CD]
  exact (hasNonParallelOppositeSides_iff.mp h).1

private lemma sq_alpha_eq_quadDiscr_of_mem {A B C D : ℝ × ℝ} {α β : ℝ}
    (hsol : (α, β) ∈ quadSolSet A B C D) :
    (2 * (det2 A B + det2 B C + det2 C D + det2 D A) * α -
      (2 * det2 A B + det2 B C + det2 D A)) ^ 2 = quadDiscr A B C D := by
  rw [mem_quadSolSet_iff] at hsol
  let P : ℝ × ℝ := (1 - α) • A + α • C
  let Q : ℝ × ℝ := (1 - α) • B + α • D
  have hbeta : (1 - β) • P + β • Q = (0, 0) := by rw [← quadEval_eq_beta_outer]; exact hsol
  have hPQ : det2 P Q = 0 := by
    have h1 : det2 ((1 - β) • P + β • Q) Q = 0 := by rw [hbeta]; exact det2_zero_left Q
    have h2 : det2 P ((1 - β) • P + β • Q) = 0 := by rw [hbeta]; exact det2_zero_right P
    rw [det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero, add_zero] at h1
    rw [det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, zero_add] at h2
    linarith
  dsimp [P, Q] at hPQ
  rw [quadDiscr_def]
  simp only [det2_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    at hPQ ⊢
  linear_combination 4 * ((A.1 * B.2 - A.2 * B.1) + (B.1 * C.2 - B.2 * C.1) +
    (C.1 * D.2 - C.2 * D.1) + (D.1 * A.2 - D.2 * A.1)) * hPQ

private lemma sum_shifted_alpha_beta_eq_zero_of_mem {A B C D : ℝ × ℝ} {α β : ℝ}
    (hsol : (α, β) ∈ quadSolSet A B C D) :
    (2 * (det2 A B + det2 B C + det2 C D + det2 D A) * α -
        (2 * det2 A B + det2 B C + det2 D A)) +
      (2 * (det2 A C + det2 C B + det2 B D + det2 D A) * β -
        (2 * det2 A C + det2 C B + det2 D A)) = 0 := by
  rw [mem_quadSolSet_iff, quadEval_eq_quadEvalRing] at hsol
  have hV : det2 (quadEvalRing A B C D α β) (A - B - C + D) = 0 := by
    rw [hsol]; exact det2_zero_left _
  rw [det2_quadEvalRing_fourAlt, ← det2_plucker_sum_AC_BD, ← det2_plucker_sum_AB_CD] at hV
  have hCB : det2 B C + det2 C B = 0 := by rw [det2_swap C B]; ring
  linarith

private lemma mem_quadSolSet_of_sq_eq_quadDiscr {A B C D : ℝ × ℝ}
    (h : HasNonParallelOppositeSides A B C D) {s : ℝ} (hs : s ^ 2 = quadDiscr A B C D) :
    ((2 * det2 A B + det2 B C + det2 D A + s) /
        (2 * (det2 A B + det2 B C + det2 C D + det2 D A)),
      (2 * det2 A C + det2 C B + det2 D A - s) /
        (2 * (det2 A C + det2 C B + det2 B D + det2 D A))) ∈ quadSolSet A B C D := by
  let den₁ : ℝ := det2 A B + det2 B C + det2 C D + det2 D A
  let den₂ : ℝ := det2 A C + det2 C B + det2 B D + det2 D A
  let num₁ : ℝ := 2 * det2 A B + det2 B C + det2 D A
  let num₂ : ℝ := 2 * det2 A C + det2 C B + det2 D A
  let α : ℝ := (num₁ + s) / (2 * den₁)
  let β : ℝ := (num₂ - s) / (2 * den₂)
  have hden₁ : 2 * den₁ ≠ 0 := mul_ne_zero two_ne_zero (generic_denom_alpha_ne_zero h)
  have hden₂ : 2 * den₂ ≠ 0 := mul_ne_zero two_ne_zero (generic_denom_beta_ne_zero h)
  have hprod : (2 * den₁) * (2 * den₂) ≠ 0 := mul_ne_zero hden₁ hden₂
  have hα : α * (2 * den₁) = num₁ + s := div_mul_cancel₀ _ hden₁
  have hβ : β * (2 * den₂) = num₂ - s := div_mul_cancel₀ _ hden₂
  rw [mem_quadSolSet_iff]
  change quadEval A B C D α β = (0, 0)
  rw [quadEval_eq_bilinear]
  ext
  · apply mul_left_cancel₀ hprod
    rw [mul_zero]
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    have hmul : 2 * den₁ * (2 * den₂) *
        (A.1 + α * (C.1 - A.1) + β * (B.1 - A.1) + α * β * (A.1 - B.1 - C.1 + D.1)) =
        4 * den₁ * den₂ * A.1 + 2 * den₂ * (α * (2 * den₁)) * (C.1 - A.1) +
          2 * den₁ * (β * (2 * den₂)) * (B.1 - A.1) +
          (α * (2 * den₁)) * (β * (2 * den₂)) * (A.1 - B.1 - C.1 + D.1) := by ring
    rw [hmul, hα, hβ]
    dsimp [den₁, den₂, num₁, num₂]
    rw [quadDiscr_def] at hs
    simp only [det2_def] at hs ⊢
    linear_combination (-(A.1 - B.1 - C.1 + D.1)) * hs
  · apply mul_left_cancel₀ hprod
    rw [mul_zero]
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    have hmul : 2 * den₁ * (2 * den₂) *
        (A.2 + α * (C.2 - A.2) + β * (B.2 - A.2) + α * β * (A.2 - B.2 - C.2 + D.2)) =
        4 * den₁ * den₂ * A.2 + 2 * den₂ * (α * (2 * den₁)) * (C.2 - A.2) +
          2 * den₁ * (β * (2 * den₂)) * (B.2 - A.2) +
          (α * (2 * den₁)) * (β * (2 * den₂)) * (A.2 - B.2 - C.2 + D.2) := by ring
    rw [hmul, hα, hβ]
    dsimp [den₁, den₂, num₁, num₂]
    rw [quadDiscr_def] at hs
    simp only [det2_def] at hs ⊢
    linear_combination (-(A.2 - B.2 - C.2 + D.2)) * hs

/-- Negative-discriminant case: if `quadDiscr A B C D < 0`, then `quadSolSet A B C D = ∅`. -/
theorem quadSolSet_eq_empty_of_generic_discr_lt_zero {A B C D : ℝ × ℝ}
    (hΔ : quadDiscr A B C D < 0) :
    quadSolSet A B C D = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨α, β⟩ hp
  have hsq := sq_alpha_eq_quadDiscr_of_mem hp
  linarith [sq_nonneg (2 * (det2 A B + det2 B C + det2 C D + det2 D A) * α -
    (2 * det2 A B + det2 B C + det2 D A))]

/-- Generic-position non-negative discriminant formula: if opposite sides of $ABDC$ are
non-parallel and `0 ≤ quadDiscr A B C D`, then `quadSolSet A B C D` is the pair of roots
$\left(\frac{2p_{AB} + p_{BC} + p_{DA} \pm \sqrt{\Delta}}{2(p_{AB} + p_{BC} + p_{CD} + p_{DA})},
\frac{2p_{AC} + p_{CB} + p_{DA} \mp \sqrt{\Delta}}{2(p_{AC} + p_{CB} + p_{BD} + p_{DA})}\right)$. -/
theorem quadSolSet_of_generic_discr_nonneg {A B C D : ℝ × ℝ}
    (h : HasNonParallelOppositeSides A B C D) (hΔ : 0 ≤ quadDiscr A B C D) :
    quadSolSet A B C D =
      {((2 * det2 A B + det2 B C + det2 D A + √(quadDiscr A B C D)) /
          (2 * (det2 A B + det2 B C + det2 C D + det2 D A)),
        (2 * det2 A C + det2 C B + det2 D A - √(quadDiscr A B C D)) /
          (2 * (det2 A C + det2 C B + det2 B D + det2 D A))),
       ((2 * det2 A B + det2 B C + det2 D A - √(quadDiscr A B C D)) /
          (2 * (det2 A B + det2 B C + det2 C D + det2 D A)),
        (2 * det2 A C + det2 C B + det2 D A + √(quadDiscr A B C D)) /
          (2 * (det2 A C + det2 C B + det2 B D + det2 D A)))} := by
  let den₁ : ℝ := det2 A B + det2 B C + det2 C D + det2 D A
  let den₂ : ℝ := det2 A C + det2 C B + det2 B D + det2 D A
  let num₁ : ℝ := 2 * det2 A B + det2 B C + det2 D A
  let num₂ : ℝ := 2 * det2 A C + det2 C B + det2 D A
  let s : ℝ := √(quadDiscr A B C D)
  have hden₁ : 2 * den₁ ≠ 0 := mul_ne_zero two_ne_zero (generic_denom_alpha_ne_zero h)
  have hden₂ : 2 * den₂ ≠ 0 := mul_ne_zero two_ne_zero (generic_denom_beta_ne_zero h)
  have hs : s ^ 2 = quadDiscr A B C D := Real.sq_sqrt hΔ
  ext ⟨α, β⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro hp
    have hsq : (2 * den₁ * α - num₁) ^ 2 = s ^ 2 := by
      dsimp [den₁, num₁]; rw [hs]; exact sq_alpha_eq_quadDiscr_of_mem hp
    have hsum : (2 * den₁ * α - num₁) + (2 * den₂ * β - num₂) = 0 :=
      sum_shifted_alpha_beta_eq_zero_of_mem hp
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left
      exact ⟨by rw [eq_div_iff hden₁]; dsimp [den₁, num₁, s] at hpos ⊢; linarith,
        by rw [eq_div_iff hden₂]; dsimp [den₂, num₂, s] at hpos hsum ⊢; linarith⟩
    · right
      exact ⟨by rw [eq_div_iff hden₁]; dsimp [den₁, num₁, s] at hneg ⊢; linarith,
        by rw [eq_div_iff hden₂]; dsimp [den₂, num₂, s] at hneg hsum ⊢; linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact mem_quadSolSet_of_sq_eq_quadDiscr h hs
    · have hns : (-s) ^ 2 = quadDiscr A B C D := by rw [neg_sq]; exact hs
      simpa [s, sub_eq_add_neg] using mem_quadSolSet_of_sq_eq_quadDiscr h hns

/-! ### Downstream corollaries: finiteness and propagation of irrationality -/

/-- Whenever $ABDC$ has non-parallel opposite sides, `quadSolSet A B C D` is finite (at most two
real solutions). -/
theorem finite_quadSolSet_of_hasNonParallelOppositeSides {A B C D : ℝ × ℝ}
    (h : HasNonParallelOppositeSides A B C D) :
    (quadSolSet A B C D).Finite := by
  rcases lt_or_ge (quadDiscr A B C D) 0 with hlt | hge
  · rw [quadSolSet_eq_empty_of_generic_discr_lt_zero hlt]
    exact Set.finite_empty
  · rw [quadSolSet_of_generic_discr_nonneg h hge]
    exact (Set.finite_singleton _).insert _

/-- For an integer quadrilateral $ABDC$ with non-parallel opposite sides, if some real solution
$(\alpha_0, \beta_0) \in \mathrm{quadSolSet}(A, B, C, D)$ has at least one irrational coordinate,
then **every** real solution $(\alpha, \beta) \in \mathrm{quadSolSet}(A, B, C, D)$ has both
coordinates irrational. -/
theorem irrational_of_mem_quadSolSet_generic_int {A B C D : ℤ × ℤ}
    (h : HasNonParallelOppositeSides (intPoint A) (intPoint B) (intPoint C) (intPoint D))
    {α₀ β₀ α β : ℝ}
    (h₀ : (α₀, β₀) ∈ quadSolSet (intPoint A) (intPoint B) (intPoint C) (intPoint D))
    (hirr : Irrational α₀ ∨ Irrational β₀)
    (hp : (α, β) ∈ quadSolSet (intPoint A) (intPoint B) (intPoint C) (intPoint D)) :
    Irrational α ∧ Irrational β := by
  have hΔ : 0 ≤ quadDiscr (intPoint A) (intPoint B) (intPoint C) (intPoint D) := by
    by_contra hlt
    push Not at hlt
    rw [quadSolSet_eq_empty_of_generic_discr_lt_zero hlt] at h₀
    exact h₀
  let d₁ : ℤ := det2 A B + det2 B C + det2 C D + det2 D A
  let d₂ : ℤ := det2 A C + det2 C B + det2 B D + det2 D A
  let n₁ : ℤ := 2 * det2 A B + det2 B C + det2 D A
  let n₂ : ℤ := 2 * det2 A C + det2 C B + det2 D A
  have hd₁ : det2 (intPoint A) (intPoint B) + det2 (intPoint B) (intPoint C) +
      det2 (intPoint C) (intPoint D) + det2 (intPoint D) (intPoint A) = (d₁ : ℝ) := by
    dsimp [d₁]; simp
  have hd₂ : det2 (intPoint A) (intPoint C) + det2 (intPoint C) (intPoint B) +
      det2 (intPoint B) (intPoint D) + det2 (intPoint D) (intPoint A) = (d₂ : ℝ) := by
    dsimp [d₂]; simp
  have hn₁ : 2 * det2 (intPoint A) (intPoint B) + det2 (intPoint B) (intPoint C) +
      det2 (intPoint D) (intPoint A) = (n₁ : ℝ) := by
    dsimp [n₁]; simp
  have hn₂ : 2 * det2 (intPoint A) (intPoint C) + det2 (intPoint C) (intPoint B) +
      det2 (intPoint D) (intPoint A) = (n₂ : ℝ) := by
    dsimp [n₂]; simp
  let s : ℝ := √(quadDiscr (intPoint A) (intPoint B) (intPoint C) (intPoint D))
  have hs_irr : Irrational s := by
    rintro ⟨q, hq⟩
    have hmem := h₀
    rw [quadSolSet_of_generic_discr_nonneg h hΔ, hd₁, hd₂, hn₁, hn₂] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨hα₀, hβ₀⟩ | ⟨hα₀, hβ₀⟩ <;> rcases hirr with hα_irr | hβ_irr
    · exact hα_irr ⟨((n₁ : ℚ) + q) / (2 * (d₁ : ℚ)), by
        push_cast; rw [hq]; exact hα₀.symm⟩
    · exact hβ_irr ⟨((n₂ : ℚ) - q) / (2 * (d₂ : ℚ)), by
        push_cast; rw [hq]; exact hβ₀.symm⟩
    · exact hα_irr ⟨((n₁ : ℚ) - q) / (2 * (d₁ : ℚ)), by
        push_cast; rw [hq]; exact hα₀.symm⟩
    · exact hβ_irr ⟨((n₂ : ℚ) + q) / (2 * (d₂ : ℚ)), by
        push_cast; rw [hq]; exact hβ₀.symm⟩
  have hsq : (2 * (d₁ : ℝ) * α - (n₁ : ℝ)) ^ 2 = s ^ 2 := by
    rw [← hd₁, ← hn₁, Real.sq_sqrt hΔ]; exact sq_alpha_eq_quadDiscr_of_mem hp
  have hsum : (2 * (d₁ : ℝ) * α - (n₁ : ℝ)) + (2 * (d₂ : ℝ) * β - (n₂ : ℝ)) = 0 := by
    rw [← hd₁, ← hd₂, ← hn₁, ← hn₂]; exact sum_shifted_alpha_beta_eq_zero_of_mem hp
  refine ⟨?_, ?_⟩
  · rintro ⟨q, rfl⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hlin | hlin
    · exact hs_irr ⟨2 * (d₁ : ℚ) * q - (n₁ : ℚ), by push_cast; linarith⟩
    · exact hs_irr ⟨-(2 * (d₁ : ℚ) * q - (n₁ : ℚ)), by push_cast; linarith⟩
  · rintro ⟨q, rfl⟩
    have hsqβ : (2 * (d₂ : ℝ) * (q : ℝ) - (n₂ : ℝ)) ^ 2 = s ^ 2 := by
      rw [show 2 * (d₂ : ℝ) * (q : ℝ) - (n₂ : ℝ) = -(2 * (d₁ : ℝ) * α - (n₁ : ℝ)) by linarith,
        neg_sq, hsq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqβ with hlin | hlin
    · exact hs_irr ⟨2 * (d₂ : ℚ) * q - (n₂ : ℚ), by push_cast; linarith⟩
    · exact hs_irr ⟨-(2 * (d₂ : ℚ) * q - (n₂ : ℚ)), by push_cast; linarith⟩

/-! ### Benchmark examples from Table 2 -/

private lemma generic_benchmark_pair {A B C D : ℝ × ℝ} {Δ r α₁ β₁ α₂ β₂ : ℝ}
    (hnp : HasNonParallelOppositeSides A B C D) (hdisc : quadDiscr A B C D = Δ)
    (hr_nn : 0 ≤ r) (hr_sq : r ^ 2 = Δ)
    (hp₁ : ((2 * det2 A B + det2 B C + det2 D A + r) /
        (2 * (det2 A B + det2 B C + det2 C D + det2 D A)),
      (2 * det2 A C + det2 C B + det2 D A - r) /
        (2 * (det2 A C + det2 C B + det2 B D + det2 D A))) = (α₁, β₁))
    (hp₂ : ((2 * det2 A B + det2 B C + det2 D A - r) /
        (2 * (det2 A B + det2 B C + det2 C D + det2 D A)),
      (2 * det2 A C + det2 C B + det2 D A + r) /
        (2 * (det2 A C + det2 C B + det2 B D + det2 D A))) = (α₂, β₂)) :
    HasNonParallelOppositeSides A B C D ∧
      quadDiscr A B C D = Δ ∧
      quadSolSet A B C D = {(α₁, β₁), (α₂, β₂)} := by
  have hΔ : 0 ≤ quadDiscr A B C D := by rw [hdisc, ← hr_sq]; exact sq_nonneg r
  have hsqrt : √(quadDiscr A B C D) = r := by rw [hdisc, ← hr_sq, Real.sqrt_sq hr_nn]
  refine ⟨hnp, hdisc, ?_⟩
  rw [quadSolSet_of_generic_discr_nonneg hnp hΔ, hsqrt, hp₁, hp₂]

/-- Benchmark quadrilateral $A = (0, 2), B = (1, -2), C = (1, 0), D = (0, -1)$: $\Delta = -4$, no
real solutions, and complex conjugate solutions $(1 \pm i, \frac{3}{5} \mp \frac{1}{5}i)$. -/
theorem table2_row1_solutions :
    let A : ℤ × ℤ := (0, 2)
    let B : ℤ × ℤ := (1, -2)
    let C : ℤ × ℤ := (1, 0)
    let D : ℤ × ℤ := (0, -1)
    HasNonParallelOppositeSides (intPoint A) (intPoint B) (intPoint C) (intPoint D) ∧
      quadDiscr (intPoint A) (intPoint B) (intPoint C) (intPoint D) = -4 ∧
      quadSolSet (intPoint A) (intPoint B) (intPoint C) (intPoint D) = ∅ ∧
      ((1 + Complex.I, 3 / 5 - 1 / 5 * Complex.I), A, B, C, D) ∈ quadComplexSolSet ∧
      ((1 - Complex.I, 3 / 5 + 1 / 5 * Complex.I), A, B, C, D) ∈ quadComplexSolSet := by
  refine ⟨by norm_num [hasNonParallelOppositeSides_iff, Prod.sub_def],
    by norm_num [quadDiscr_def],
    quadSolSet_eq_empty_of_generic_discr_lt_zero (by norm_num [quadDiscr_def]), ?_, ?_⟩
  · rw [mem_quadComplexSolSet_iff]; ext <;> simp <;> ring_nf <;> norm_num [Complex.I_sq]
  · rw [mem_quadComplexSolSet_iff]; ext <;> simp <;> ring_nf <;> norm_num [Complex.I_sq]

/-- Benchmark quadrilateral $A = (-1, 1), B = (4, 2), C = (3, -2), D = (-3, -4)$: exact values
$\Delta = 9$ and `quadSolSet = {(1 / 3, -1 / 4), (2 / 5, -1)}` for the listed vertices. -/
theorem table2_row2_solutions :
    let A : ℝ × ℝ := (-1, 1)
    let B : ℝ × ℝ := (4, 2)
    let C : ℝ × ℝ := (3, -2)
    let D : ℝ × ℝ := (-3, -4)
    HasNonParallelOppositeSides A B C D ∧
      quadDiscr A B C D = 9 ∧
      quadSolSet A B C D = {(1 / 3, -1 / 4), (2 / 5, -1)} :=
  generic_benchmark_pair (r := 3)
    (by norm_num [hasNonParallelOppositeSides_iff, Prod.sub_def])
    (by norm_num [quadDiscr_def]) (by norm_num) (by norm_num)
    (by ext <;> norm_num) (by ext <;> norm_num)

/-- Explicit disproof of the values `Δ = 72` and `(19/49 ± 3√2/49, 2 ± 3√2/2)` for the
quadrilateral `A = (-1, 1), B = (4, 2), C = (3, -2), D = (-3, -4)`. -/
theorem table2_row2_printed_disproof :
    let A : ℝ × ℝ := (-1, 1)
    let B : ℝ × ℝ := (4, 2)
    let C : ℝ × ℝ := (3, -2)
    let D : ℝ × ℝ := (-3, -4)
    quadDiscr A B C D ≠ 72 ∧
      (19 / 49 + 3 / 49 * √2, 2 + 3 / 2 * √2) ∉ quadSolSet A B C D ∧
      (19 / 49 - 3 / 49 * √2, 2 - 3 / 2 * √2) ∉ quadSolSet A B C D := by
  rcases table2_row2_solutions with ⟨_, hdisc, hsol⟩
  refine ⟨by linarith, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [hsol, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq] at h1
    have hnn : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg 2
    rcases h1 with ⟨_, hy⟩ | ⟨_, hy⟩ <;> linarith
  · rw [hsol, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq] at h2
    have hsq : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rcases h2 with ⟨_, hy⟩ | ⟨_, hy⟩
    · have hval : √(2 : ℝ) = 3 / 2 := by linarith
      rw [hval] at hsq
      norm_num at hsq
    · have hval : √(2 : ℝ) = 2 := by linarith
      rw [hval] at hsq
      norm_num at hsq

/-- Benchmark quadrilateral $A = (-3, -2), B = (-1, -2), C = (0, 3), D = (4, -2)$:
$\Delta = 481 = 13 \cdot 37$ and irrational solutions
$(\frac{9}{50} \mp \frac{\sqrt{481}}{50}, \frac{29}{20} \pm \frac{\sqrt{481}}{20})$. -/
theorem table2_row3_solutions :
    let A : ℝ × ℝ := (-3, -2)
    let B : ℝ × ℝ := (-1, -2)
    let C : ℝ × ℝ := (0, 3)
    let D : ℝ × ℝ := (4, -2)
    HasNonParallelOppositeSides A B C D ∧
      quadDiscr A B C D = 481 ∧
      quadSolSet A B C D =
        {(9 / 50 - √481 / 50, 29 / 20 + √481 / 20),
         (9 / 50 + √481 / 50, 29 / 20 - √481 / 20)} :=
  generic_benchmark_pair (r := √481)
    (by norm_num [hasNonParallelOppositeSides_iff, Prod.sub_def])
    (by norm_num [quadDiscr_def]) (Real.sqrt_nonneg _) (Real.sq_sqrt (by norm_num))
    (by ext <;> simp only [det2_apply] <;> ring)
    (by ext <;> simp only [det2_apply] <;> ring)

/-- Benchmark quadrilateral $A = (-8, 6), B = (7, -3), C = (2, 0), D = (-7, -1)$:
$\Delta = 1792 = 2^8 \cdot 7$ and solutions
$(\frac{5}{8} \mp \frac{\sqrt{7}}{8}, \frac{5}{12} \pm \frac{\sqrt{7}}{12})$. -/
theorem table2_row4_solutions :
    let A : ℝ × ℝ := (-8, 6)
    let B : ℝ × ℝ := (7, -3)
    let C : ℝ × ℝ := (2, 0)
    let D : ℝ × ℝ := (-7, -1)
    HasNonParallelOppositeSides A B C D ∧
      quadDiscr A B C D = 1792 ∧
      quadSolSet A B C D =
        {(5 / 8 - √7 / 8, 5 / 12 + √7 / 12),
         (5 / 8 + √7 / 8, 5 / 12 - √7 / 12)} :=
  generic_benchmark_pair (r := 16 * √7)
    (by norm_num [hasNonParallelOppositeSides_iff, Prod.sub_def])
    (by norm_num [quadDiscr_def]) (by positivity)
    (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    (by ext <;> simp only [det2_apply] <;> ring)
    (by ext <;> simp only [det2_apply] <;> ring)

/-- Benchmark quadrilateral $A = (-1, 7), B = (-3, 5), C = (1, -7), D = (5, -9)$: $\Delta = 100$ and
rational solutions `(1 / 2, 0)` and `(8 / 21, 5 / 6)`. -/
theorem table2_row5_solutions :
    let A : ℝ × ℝ := (-1, 7)
    let B : ℝ × ℝ := (-3, 5)
    let C : ℝ × ℝ := (1, -7)
    let D : ℝ × ℝ := (5, -9)
    HasNonParallelOppositeSides A B C D ∧
      quadDiscr A B C D = 100 ∧
      quadSolSet A B C D = {(1 / 2, 0), (8 / 21, 5 / 6)} :=
  generic_benchmark_pair (r := 10)
    (by norm_num [hasNonParallelOppositeSides_iff, Prod.sub_def])
    (by norm_num [quadDiscr_def]) (by norm_num) (by norm_num)
    (by ext <;> norm_num) (by ext <;> norm_num)

/-- Benchmark quadrilateral $A = (-3, -2), B = (4, -2), C = (-1, -2), D = (0, 3)$: $\Delta = 169$
and rational solutions `(2, 1 / 5)` and `(7 / 10, 4 / 7)`. -/
theorem table2_row6_solutions :
    let A : ℝ × ℝ := (-3, -2)
    let B : ℝ × ℝ := (4, -2)
    let C : ℝ × ℝ := (-1, -2)
    let D : ℝ × ℝ := (0, 3)
    HasNonParallelOppositeSides A B C D ∧
      quadDiscr A B C D = 169 ∧
      quadSolSet A B C D = {(2, 1 / 5), (7 / 10, 4 / 7)} :=
  generic_benchmark_pair (r := 13)
    (by norm_num [hasNonParallelOppositeSides_iff, Prod.sub_def])
    (by norm_num [quadDiscr_def]) (by norm_num) (by norm_num)
    (by ext <;> norm_num) (by ext <;> norm_num)

/-- Benchmark quadrilateral $A = (-9, -3), B = (-2, 8), C = (7, 9), D = (0, -2)$: $\Delta = 4096$,
$AB \parallel CD$, $AC \nparallel BD$, and unique solution `(39 / 46, 15 / 16)`. -/
theorem table2_row7_solutions :
    let A : ℝ × ℝ := (-9, -3)
    let B : ℝ × ℝ := (-2, 8)
    let C : ℝ × ℝ := (7, 9)
    let D : ℝ × ℝ := (0, -2)
    AreParallel (A - B) (C - D) ∧ ¬ AreParallel (A - C) (B - D) ∧
      quadDiscr A B C D = 4096 ∧
      quadSolSet A B C D = {(39 / 46, 15 / 16)} := by
  dsimp only
  have hAB : AreParallel (((-9, -3) : ℝ × ℝ) - (-2, 8)) ((7, 9) - (0, -2)) := by
    norm_num [areParallel_iff, Prod.sub_def]
  have hAC : ¬ AreParallel (((-9, -3) : ℝ × ℝ) - (7, 9)) ((-2, 8) - (0, -2)) := by
    norm_num [areParallel_iff, Prod.sub_def]
  have horig :
      (0, 0) ∉ {lineInterABCD ((-9, -3) : ℝ × ℝ) (7, 9) (-2, 8) (0, -2) +
        t • (((-9, -3) : ℝ × ℝ) - (-2, 8) - (7, 9) + (0, -2)) | t : ℝ} := by
    rw [← fourAlt_swap_BC, origin_mem_trapeziumLine_iff hAC]
    norm_num
  refine ⟨hAB, hAC, by norm_num [quadDiscr_def], ?_⟩
  rw [quadSolSet_of_trapezium_AB_CD_origin_notMem_line hAB hAC horig]
  norm_num

/-- Benchmark quadrilateral $A = (0, 2), B = (2, 2), C = (1, 1), D = (2, 1)$: trapezium with
$AB \parallel CD$, $AC \nparallel BD$, intersection point $P = (2, 0)$, line $\ell$ passing through
$(0, 0)$, and `quadSolSet = ∅`. -/
theorem table2_row8_solutions :
    let A : ℝ × ℝ := (0, 2)
    let B : ℝ × ℝ := (2, 2)
    let C : ℝ × ℝ := (1, 1)
    let D : ℝ × ℝ := (2, 1)
    AreParallel (A - B) (C - D) ∧ ¬ AreParallel (A - C) (B - D) ∧
      lineInterABCD A C B D = (2, 0) ∧
      quadSolSet A B C D = ∅ := by
  dsimp only
  have hAB : AreParallel (((0, 2) : ℝ × ℝ) - (2, 2)) ((1, 1) - (2, 1)) := by
    norm_num [areParallel_iff, Prod.sub_def]
  have hAC : ¬ AreParallel (((0, 2) : ℝ × ℝ) - (1, 1)) ((2, 2) - (2, 1)) := by
    norm_num [areParallel_iff, Prod.sub_def]
  have hP : lineInterABCD ((0, 2) : ℝ × ℝ) (1, 1) (2, 2) (2, 1) = (2, 0) := by
    rw [lineInterABCD_def]; ext <;> norm_num
  have horig :
      (0, 0) ∈ {lineInterABCD ((0, 2) : ℝ × ℝ) (1, 1) (2, 2) (2, 1) +
        t • (((0, 2) : ℝ × ℝ) - (2, 2) - (1, 1) + (2, 1)) | t : ℝ} :=
    ⟨2, by rw [hP]; ext <;> norm_num⟩
  exact ⟨hAB, hAC, hP, quadSolSet_eq_empty_of_trapezium_AB_CD_origin_mem_line hAB hAC
    (by rw [hP]; norm_num) horig⟩

/-- Benchmark quadrilateral $A = (0, 0), B = (0, 0), C = (1, 0), D = (0, 1)$: trapezium with
$AB \parallel CD$, $AC \nparallel BD$, intersection point $P = (0, 0)$, and 1-dimensional solution
space `{(0, β) | β : ℝ}`. -/
theorem table2_row9_solutions :
    let A : ℝ × ℝ := (0, 0)
    let B : ℝ × ℝ := (0, 0)
    let C : ℝ × ℝ := (1, 0)
    let D : ℝ × ℝ := (0, 1)
    AreParallel (A - B) (C - D) ∧ ¬ AreParallel (A - C) (B - D) ∧
      lineInterABCD A C B D = (0, 0) ∧
      quadSolSet A B C D = {p | p.1 = 0} := by
  dsimp only
  have hAB : AreParallel (((0, 0) : ℝ × ℝ) - (0, 0)) ((1, 0) - (0, 1)) := by
    norm_num [areParallel_iff, Prod.sub_def]
  have hAC : ¬ AreParallel (((0, 0) : ℝ × ℝ) - (1, 0)) ((0, 0) - (0, 1)) := by
    norm_num [areParallel_iff, Prod.sub_def]
  have hP : lineInterABCD ((0, 0) : ℝ × ℝ) (1, 0) (0, 0) (0, 1) = (0, 0) := by
    rw [lineInterABCD_def]; ext <;> norm_num
  refine ⟨hAB, hAC, hP, ?_⟩
  rw [quadSolSet_of_trapezium_AB_CD_inter_eq_zero hAB hAC hP]
  norm_num


end Papers.arxiv_2606_24693
