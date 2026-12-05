module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar El Idrissi, Hicham Zoubeir, "Two
   Hornich-Hlawka-type and Gram matrix-based inequalities", arXiv:2601.18768 (v4),
   https://arxiv.org/abs/2601.18768. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18768.StrongHornichHlawka
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Equality Cases of the Strong Hornich–Hlawka Inequality

This module formalizes Section 2 Proposition 2.3 of
Nizar El Idrissi and Hicham Zoubeir, *Two Hornich-Hlawka-type and Gram matrix-based inequalities*
(`arXiv:2601.18768` v4), under standard Lean axioms.

## Main declarations

* `HornichHlawkaEqCaseA`, `HornichHlawkaEqCaseB`, `HornichHlawkaEqCaseC`, `HornichHlawkaEqCaseD`,
  `HornichHlawkaEqCases`: the four equality regimes of the strong Hornich–Hlawka inequality.
* `hornichHlawkaEqCases_not_linearIndependent`, `hornichHlawkaEqCases_det_gram_eq_zero`,
  `hornichHlawkaEqCases_finrank_span_le_two`: linear dependence, vanishing of the `3 × 3` Gram
  determinant, and flatness (`finrank ≤ 2`) of every equality-case configuration.
* `strong_hornich_hlawka_eq_imp`, `strong_hornich_hlawka_eq_iff`,
  `strong_hornich_hlawka_eq_iff_cases`, `strong_hornich_hlawka_eq_det_gram_and_flat`: full
  characterization of equality in `‖x + z‖ * ‖y + z‖ ≤ ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖`.
* `strong_hornich_hlawka_witness_caseA`, `strong_hornich_hlawka_witness_caseB`,
  `strong_hornich_hlawka_witness_caseC`, `strong_hornich_hlawka_witness_caseD`,
  `strong_hornich_hlawka_strict_collinear_unit`, `strong_hornich_hlawka_witness_strict_three_dim`:
  explicit non-degenerate witnesses realizing every equality regime, collinear strict inequality,
  and three-dimensional strict inequality.

## Source correspondence

* Proposition 2.3: `HornichHlawkaEqCaseA`,
  `HornichHlawkaEqCaseB`, `HornichHlawkaEqCaseC`, `HornichHlawkaEqCaseD`, `HornichHlawkaEqCases`,
  `strong_hornich_hlawka_eq_imp`, `strong_hornich_hlawka_eq_iff`,
  `strong_hornich_hlawka_eq_iff_cases`, `strong_hornich_hlawka_eq_det_gram_and_flat`.
-/

public section

namespace Papers.arxiv_2601_18768

open scoped InnerProductSpace RealInnerProductSpace

/-! ### Equality-case predicates and API -/

/-- Equality regime in which `x` and `y` are linearly independent and `z` is a linear combination
of `x` and `y` satisfying the discriminant vanishing and sign conditions. -/
def HornichHlawkaEqCaseA {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) : Prop :=
  LinearIndependent ℝ ![x, y] ∧ ∃ l m : ℝ, z = l • x + m • y ∧
    ‖x‖ ^ 2 * (l * (l + 1)) = ‖y‖ ^ 2 * (m * (m + 1)) ∧
    0 ≤ (l + m + 2 * l * m) * ‖x‖ ^ 2 * ‖y‖ ^ 2 +
      (l * (l + 1) * ‖x‖ ^ 2 + m * (m + 1) * ‖y‖ ^ 2) * ⟪x, y⟫_ℝ

/-- Unfolding equality for `HornichHlawkaEqCaseA`. -/
lemma hornichHlawkaEqCaseA_def {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    HornichHlawkaEqCaseA x y z = (LinearIndependent ℝ ![x, y] ∧ ∃ l m : ℝ, z = l • x + m • y ∧
      ‖x‖ ^ 2 * (l * (l + 1)) = ‖y‖ ^ 2 * (m * (m + 1)) ∧
      0 ≤ (l + m + 2 * l * m) * ‖x‖ ^ 2 * ‖y‖ ^ 2 +
        (l * (l + 1) * ‖x‖ ^ 2 + m * (m + 1) * ‖y‖ ^ 2) * ⟪x, y⟫_ℝ) := by rfl

/-- Characterization of `HornichHlawkaEqCaseA`. -/
@[simp]
lemma hornichHlawkaEqCaseA_iff {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    HornichHlawkaEqCaseA x y z ↔ LinearIndependent ℝ ![x, y] ∧ ∃ l m : ℝ, z = l • x + m • y ∧
      ‖x‖ ^ 2 * (l * (l + 1)) = ‖y‖ ^ 2 * (m * (m + 1)) ∧
      0 ≤ (l + m + 2 * l * m) * ‖x‖ ^ 2 * ‖y‖ ^ 2 +
        (l * (l + 1) * ‖x‖ ^ 2 + m * (m + 1) * ‖y‖ ^ 2) * ⟪x, y⟫_ℝ := by rfl

/-- Equality regime in which `y` and `z` are linearly independent and `x = l • y + m • z`
satisfies the quadratic relation and `l ≤ m`. -/
def HornichHlawkaEqCaseB {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) : Prop :=
  LinearIndependent ℝ ![y, z] ∧ ∃ l m : ℝ, x = l • y + m • z ∧
    l * (l + 1) * ‖y‖ ^ 2 + m * (m + 1) * ‖z‖ ^ 2 + 2 * l * (m + 1) * ⟪y, z⟫_ℝ = 0 ∧ l ≤ m

/-- Unfolding equality for `HornichHlawkaEqCaseB`. -/
lemma hornichHlawkaEqCaseB_def {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    HornichHlawkaEqCaseB x y z = (LinearIndependent ℝ ![y, z] ∧ ∃ l m : ℝ, x = l • y + m • z ∧
      l * (l + 1) * ‖y‖ ^ 2 + m * (m + 1) * ‖z‖ ^ 2 + 2 * l * (m + 1) * ⟪y, z⟫_ℝ = 0 ∧
      l ≤ m) := by rfl

/-- Characterization of `HornichHlawkaEqCaseB`. -/
@[simp]
lemma hornichHlawkaEqCaseB_iff {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    HornichHlawkaEqCaseB x y z ↔ LinearIndependent ℝ ![y, z] ∧ ∃ l m : ℝ, x = l • y + m • z ∧
      l * (l + 1) * ‖y‖ ^ 2 + m * (m + 1) * ‖z‖ ^ 2 + 2 * l * (m + 1) * ⟪y, z⟫_ℝ = 0 ∧
      l ≤ m := by rfl

/-- Equality regime in which `x` and `z` are linearly independent and `y = l • x + m • z`
satisfies the quadratic relation and `l ≤ m`. -/
def HornichHlawkaEqCaseC {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) : Prop :=
  LinearIndependent ℝ ![x, z] ∧ ∃ l m : ℝ, y = l • x + m • z ∧
    l * (l + 1) * ‖x‖ ^ 2 + m * (m + 1) * ‖z‖ ^ 2 + 2 * l * (m + 1) * ⟪x, z⟫_ℝ = 0 ∧ l ≤ m

/-- Unfolding equality for `HornichHlawkaEqCaseC`. -/
lemma hornichHlawkaEqCaseC_def {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    HornichHlawkaEqCaseC x y z = (LinearIndependent ℝ ![x, z] ∧ ∃ l m : ℝ, y = l • x + m • z ∧
      l * (l + 1) * ‖x‖ ^ 2 + m * (m + 1) * ‖z‖ ^ 2 + 2 * l * (m + 1) * ⟪x, z⟫_ℝ = 0 ∧
      l ≤ m) := by rfl

/-- Characterization of `HornichHlawkaEqCaseC`. -/
@[simp]
lemma hornichHlawkaEqCaseC_iff {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    HornichHlawkaEqCaseC x y z ↔ LinearIndependent ℝ ![x, z] ∧ ∃ l m : ℝ, y = l • x + m • z ∧
      l * (l + 1) * ‖x‖ ^ 2 + m * (m + 1) * ‖z‖ ^ 2 + 2 * l * (m + 1) * ⟪x, z⟫_ℝ = 0 ∧
      l ≤ m := by rfl

/-- Symmetry between the second and third equality regimes under exchanging `x` and `y`. -/
lemma hornichHlawkaEqCaseC_iff_caseB {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    HornichHlawkaEqCaseC x y z ↔ HornichHlawkaEqCaseB y x z := by rfl

/-- Collinear equality regime in which no two of `x, y, z` are linearly independent and
`0 ≤ ⟪x, y⟫_ℝ * ⟪z, x + y + z⟫_ℝ`. -/
def HornichHlawkaEqCaseD {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) : Prop :=
  ¬ LinearIndependent ℝ ![x, y] ∧ ¬ LinearIndependent ℝ ![y, z] ∧ ¬ LinearIndependent ℝ ![x, z] ∧
    0 ≤ ⟪x, y⟫_ℝ * ⟪z, x + y + z⟫_ℝ

/-- Unfolding equality for `HornichHlawkaEqCaseD`. -/
lemma hornichHlawkaEqCaseD_def {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    HornichHlawkaEqCaseD x y z = (¬ LinearIndependent ℝ ![x, y] ∧ ¬ LinearIndependent ℝ ![y, z] ∧
      ¬ LinearIndependent ℝ ![x, z] ∧ 0 ≤ ⟪x, y⟫_ℝ * ⟪z, x + y + z⟫_ℝ) := by rfl

/-- Characterization of `HornichHlawkaEqCaseD`. -/
@[simp]
lemma hornichHlawkaEqCaseD_iff {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    HornichHlawkaEqCaseD x y z ↔ ¬ LinearIndependent ℝ ![x, y] ∧ ¬ LinearIndependent ℝ ![y, z] ∧
      ¬ LinearIndependent ℝ ![x, z] ∧ 0 ≤ ⟪x, y⟫_ℝ * ⟪z, x + y + z⟫_ℝ := by rfl

/-- Disjunction of the four equality regimes of the strong Hornich–Hlawka inequality. -/
def HornichHlawkaEqCases {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) : Prop :=
  HornichHlawkaEqCaseA x y z ∨ HornichHlawkaEqCaseB x y z ∨
    HornichHlawkaEqCaseC x y z ∨ HornichHlawkaEqCaseD x y z

/-- Unfolding equality for `HornichHlawkaEqCases`. -/
lemma hornichHlawkaEqCases_def {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    HornichHlawkaEqCases x y z = (HornichHlawkaEqCaseA x y z ∨ HornichHlawkaEqCaseB x y z ∨
      HornichHlawkaEqCaseC x y z ∨ HornichHlawkaEqCaseD x y z) := by rfl

/-- Characterization of `HornichHlawkaEqCases`. -/
lemma hornichHlawkaEqCases_iff {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    HornichHlawkaEqCases x y z ↔ HornichHlawkaEqCaseA x y z ∨ HornichHlawkaEqCaseB x y z ∨
      HornichHlawkaEqCaseC x y z ∨ HornichHlawkaEqCaseD x y z := by rfl

/-! ### Algebraic reduction and dependent-triple identities -/

/-- Equality in the strong Hornich–Hlawka inequality holds if and only if the discriminant
`hornichHlawkaXi x y z` vanishes and `hornichHlawkaSignExpr x y z` is nonnegative. -/
lemma strong_hornich_hlawka_eq_iff_xi_zero_and_signExpr_nonneg {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (x y z : H) :
    ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ = ‖x + z‖ * ‖y + z‖ ↔
      hornichHlawkaXi x y z = 0 ∧ 0 ≤ hornichHlawkaSignExpr x y z := by
  let L : ℝ := ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖
  let R : ℝ := ‖x + z‖ * ‖y + z‖
  let L1 : ℝ := ‖x‖ * ‖y‖ * ‖z‖ * ‖x + y + z‖
  let R1 : ℝ := hornichHlawkaSignExpr x y z
  have hL : 0 ≤ L := by positivity
  have hR : 0 ≤ R := by positivity
  have hL1 : 0 ≤ L1 := by positivity
  have hdiff : L ^ 2 - R ^ 2 = 2 * (L1 - R1) := lhs_sq_sub_rhs_sq x y z
  have hxi : hornichHlawkaXi x y z = L1 ^ 2 - R1 ^ 2 := by
    rw [hornichHlawkaXi_def, ← norm_add3_sq_real]; dsimp [L1, R1]; ring
  change L = R ↔ hornichHlawkaXi x y z = 0 ∧ 0 ≤ R1
  constructor
  · intro heq
    have hL1R1 : L1 = R1 := by
      have : L ^ 2 - R ^ 2 = 0 := by rw [heq, sub_self]
      linarith
    exact ⟨by rw [hxi, hL1R1, sub_self], hL1R1 ▸ hL1⟩
  · rintro ⟨hxi0, hR1⟩
    have hsq : L1 ^ 2 = R1 ^ 2 := by linarith
    have hL1R1 : L1 = R1 := by nlinarith
    have hLRsq : L ^ 2 = R ^ 2 := by linarith
    nlinarith

private lemma inner_norm_comb {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) (l m : ℝ) :
    ⟪u, l • u + m • v⟫_ℝ = l * ‖u‖ ^ 2 + m * ⟪u, v⟫_ℝ ∧
      ⟪v, l • u + m • v⟫_ℝ = l * ⟪u, v⟫_ℝ + m * ‖v‖ ^ 2 ∧
      ‖l • u + m • v‖ ^ 2 = l ^ 2 * ‖u‖ ^ 2 + 2 * l * m * ⟪u, v⟫_ℝ + m ^ 2 * ‖v‖ ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  · rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm v u,
      real_inner_self_eq_norm_sq]
  · rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; ring

/-- Evaluation of `hornichHlawkaSignExpr` when `z = l • x + m • y`. -/
lemma hornichHlawkaSignExpr_of_comb_z {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y z : H} {l m : ℝ} (hz : z = l • x + m • y) :
    hornichHlawkaSignExpr x y z =
      (l + m + 2 * l * m) * ‖x‖ ^ 2 * ‖y‖ ^ 2 +
        (l * (l + 1) * ‖x‖ ^ 2 + m * (m + 1) * ‖y‖ ^ 2) * ⟪x, y⟫_ℝ := by
  subst hz; rcases inner_norm_comb x y l m with ⟨h1, h2, h3⟩
  rw [hornichHlawkaSignExpr_def, h1, h2, h3]; ring

/-- Factorization of `hornichHlawkaXi` when `z = l • x + m • y`. -/
lemma hornichHlawkaXi_of_comb_z {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y z : H} {l m : ℝ} (hz : z = l • x + m • y) :
    hornichHlawkaXi x y z =
      (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2) *
        (‖x‖ ^ 2 * (l * (l + 1)) - ‖y‖ ^ 2 * (m * (m + 1))) ^ 2 := by
  subst hz; rcases inner_norm_comb x y l m with ⟨h1, h2, h3⟩
  rw [hornichHlawkaXi_def, hornichHlawkaSignExpr_def, h1, h2, h3]; ring

/-- Evaluation of `hornichHlawkaSignExpr` when `x = l • y + m • z`. -/
lemma hornichHlawkaSignExpr_of_comb_x {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y z : H} {l m : ℝ} (hx : x = l • y + m • z) :
    hornichHlawkaSignExpr x y z =
      (m - l) * ‖y‖ ^ 2 * ‖z‖ ^ 2 +
        ⟪y, z⟫_ℝ * (l * (l + 1) * ‖y‖ ^ 2 + m * (m + 1) * ‖z‖ ^ 2 +
          2 * l * (m + 1) * ⟪y, z⟫_ℝ) := by
  subst hx; rcases inner_norm_comb y z l m with ⟨h1, h2, h3⟩
  rw [hornichHlawkaSignExpr_def, real_inner_comm y (l • y + m • z),
    real_inner_comm z (l • y + m • z), h1, h2, h3]; ring

/-- Factorization of `hornichHlawkaXi` when `x = l • y + m • z`. -/
lemma hornichHlawkaXi_of_comb_x {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y z : H} {l m : ℝ} (hx : x = l • y + m • z) :
    hornichHlawkaXi x y z =
      (‖y‖ ^ 2 * ‖z‖ ^ 2 - ⟪y, z⟫_ℝ ^ 2) *
        (l * (l + 1) * ‖y‖ ^ 2 + m * (m + 1) * ‖z‖ ^ 2 + 2 * l * (m + 1) * ⟪y, z⟫_ℝ) ^ 2 := by
  subst hx; rcases inner_norm_comb y z l m with ⟨h1, h2, h3⟩
  rw [hornichHlawkaXi_def, hornichHlawkaSignExpr_def, real_inner_comm y (l • y + m • z),
    real_inner_comm z (l • y + m • z), h1, h2, h3]; ring

/-! ### Linear dependence, Gram singularity, and flatness helpers -/

private lemma det_gram_two {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : (Matrix.gram ℝ ![u, v]).det = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  have h0 : ![u, v] 0 = u := rfl
  have h1 : ![u, v] 1 = v := rfl
  rw [Matrix.det_fin_two]
  simp only [Matrix.gram_apply, h0, h1, real_inner_self_eq_norm_sq]
  rw [real_inner_comm v u]; ring

private lemma cauchy_schwarz_sq_pos_of_linearIndependent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u v : H} (hli : LinearIndependent ℝ ![u, v]) :
    0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  have hne : (Matrix.gram ℝ ![u, v]).det ≠ 0 :=
    (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ) (v := ![u, v])).mpr hli
  have hnn : 0 ≤ (Matrix.gram ℝ ![u, v]).det := (Matrix.posSemidef_gram ℝ ![u, v]).det_nonneg
  rw [det_gram_two] at hne hnn
  exact lt_of_le_of_ne hnn (Ne.symm hne)

private lemma exists_smul_of_not_li_pair {H : Type*} [AddCommGroup H] [Module ℝ H] {u v : H}
    (hu : u ≠ 0) (hdep : ¬ LinearIndependent ℝ ![u, v]) : ∃ c : ℝ, v = c • u := by
  rw [Fintype.not_linearIndependent_iff] at hdep
  rcases hdep with ⟨g, hg, i, hi⟩
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hg1 : g 1 ≠ 0 := by
    intro h0; rw [h0, zero_smul, add_zero] at hg
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hu
    fin_cases i
    · exact hi hg0
    · exact hi h0
  refine ⟨-(g 0 / g 1), ?_⟩
  have h1 : g 1 • v = (-g 0) • u := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
  calc v = (g 1)⁻¹ • (g 1 • v) := by rw [inv_smul_smul₀ hg1]
    _ = (g 1)⁻¹ • ((-g 0) • u) := by rw [h1]
    _ = (-(g 0 / g 1)) • u := by rw [smul_smul]; congr 1; field_simp

private lemma exists_comb_of_dep_three_aux {H : Type*} [AddCommGroup H] [Module ℝ H] {u v w : H}
    (hli : LinearIndependent ℝ ![u, v]) (hdep : ¬ LinearIndependent ℝ ![u, v, w]) :
    ∃ l m : ℝ, w = l • u + m • v := by
  rw [Fintype.not_linearIndependent_iff] at hdep
  rcases hdep with ⟨g, hg, i, hi⟩
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hg
  have hg2 : g 2 ≠ 0 := by
    intro h0; rw [h0, zero_smul, add_zero] at hg
    have h2 : ∑ j : Fin 2, ![g 0, g 1] j • ![u, v] j = 0 := by rw [Fin.sum_univ_two]; exact hg
    have hzero := Fintype.linearIndependent_iff.mp hli ![g 0, g 1] h2
    fin_cases i
    · exact hi (hzero 0)
    · exact hi (hzero 1)
    · exact hi h0
  refine ⟨-(g 0 / g 2), -(g 1 / g 2), ?_⟩
  have h1 : g 2 • w = (-g 0) • u + (-g 1) • v := by
    rw [neg_smul, neg_smul, ← neg_add]; exact eq_neg_of_add_eq_zero_right hg
  calc w = (g 2)⁻¹ • (g 2 • w) := by rw [inv_smul_smul₀ hg2]
    _ = (g 2)⁻¹ • ((-g 0) • u + (-g 1) • v) := by rw [h1]
    _ = (-(g 0 / g 2)) • u + (-(g 1 / g 2)) • v := by
      rw [smul_add, smul_smul, smul_smul]; congr 2 <;> field_simp

private lemma not_li_three_of_comb_z {H : Type*} [AddCommGroup H] [Module ℝ H] {x y z : H}
    {l m : ℝ} (hz : z = l • x + m • y) : ¬ LinearIndependent ℝ ![x, y, z] := by
  rw [Fintype.not_linearIndependent_iff]
  refine ⟨![l, m, -1], ?_, ⟨2, by norm_num⟩⟩
  rw [Fin.sum_univ_three]; simp [hz]; abel

private lemma not_li_three_of_comb_x {H : Type*} [AddCommGroup H] [Module ℝ H] {x y z : H}
    {l m : ℝ} (hx : x = l • y + m • z) : ¬ LinearIndependent ℝ ![x, y, z] := by
  rw [Fintype.not_linearIndependent_iff]
  refine ⟨![-1, l, m], ?_, ⟨0, by norm_num⟩⟩
  rw [Fin.sum_univ_three]; simp [hx]

private lemma not_li_three_of_comb_y {H : Type*} [AddCommGroup H] [Module ℝ H] {x y z : H}
    {l m : ℝ} (hy : y = l • x + m • z) : ¬ LinearIndependent ℝ ![x, y, z] := by
  rw [Fintype.not_linearIndependent_iff]
  refine ⟨![l, -1, m], ?_, ⟨1, by norm_num⟩⟩
  rw [Fin.sum_univ_three]; simp [hy]

private lemma not_li_three_of_not_li_pair {H : Type*} [AddCommGroup H] [Module ℝ H] {x y z : H}
    (hdep : ¬ LinearIndependent ℝ ![x, y]) : ¬ LinearIndependent ℝ ![x, y, z] := by
  rw [Fintype.not_linearIndependent_iff] at hdep ⊢
  rcases hdep with ⟨g, hg, i, hi⟩
  refine ⟨![g 0, g 1, 0], ?_, ?_⟩
  · rw [Fin.sum_univ_three]; rw [Fin.sum_univ_two] at hg
    simpa using hg
  · fin_cases i
    · exact ⟨0, hi⟩
    · exact ⟨1, hi⟩

private lemma not_li_three_rot {H : Type*} [AddCommGroup H] [Module ℝ H] {x y z : H}
    (hdep : ¬ LinearIndependent ℝ ![x, y, z]) : ¬ LinearIndependent ℝ ![y, z, x] := by
  rw [Fintype.not_linearIndependent_iff] at hdep ⊢
  rcases hdep with ⟨g, hg, i, hi⟩
  refine ⟨![g 1, g 2, g 0], ?_, ?_⟩
  · rw [Fin.sum_univ_three] at hg ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hg ⊢
    rw [← hg]; abel
  · fin_cases i
    · exact ⟨2, hi⟩
    · exact ⟨0, hi⟩
    · exact ⟨1, hi⟩

private lemma not_li_three_swap_yz {H : Type*} [AddCommGroup H] [Module ℝ H] {x y z : H}
    (hdep : ¬ LinearIndependent ℝ ![x, y, z]) : ¬ LinearIndependent ℝ ![x, z, y] := by
  rw [Fintype.not_linearIndependent_iff] at hdep ⊢
  rcases hdep with ⟨g, hg, i, hi⟩
  refine ⟨![g 0, g 2, g 1], ?_, ?_⟩
  · rw [Fin.sum_univ_three] at hg ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hg ⊢
    rw [← hg]; abel
  · fin_cases i
    · exact ⟨0, hi⟩
    · exact ⟨2, hi⟩
    · exact ⟨1, hi⟩

private lemma det_gram_zero_of_not_li_pair {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y z : H} (hdep : ¬ LinearIndependent ℝ ![x, y]) :
    (Matrix.gram ℝ ![x, y, z]).det = 0 := by
  by_cases hx : x = 0
  · subst hx; rw [det_gram_three]; simp
  · rcases exists_smul_of_not_li_pair hx hdep with ⟨c, rfl⟩
    rw [det_gram_three, inner_smul_right, inner_smul_left, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]; ring

private lemma span_triple_le_span_pair {H : Type*} [AddCommGroup H] [Module ℝ H]
    {a b c u v : H} (ha : a ∈ Submodule.span ℝ ({u, v} : Set H))
    (hb : b ∈ Submodule.span ℝ ({u, v} : Set H))
    (hc : c ∈ Submodule.span ℝ ({u, v} : Set H)) :
    Submodule.span ℝ ({a, b, c} : Set H) ≤ Submodule.span ℝ ({u, v} : Set H) := by
  rw [Submodule.span_le]; intro w hw; rcases hw with rfl | rfl | rfl <;> assumption

private lemma finrank_span_triple_le_two_of_le {H : Type*} [AddCommGroup H] [Module ℝ H]
    {x y z u v : H}
    (hle : Submodule.span ℝ ({x, y, z} : Set H) ≤ Submodule.span ℝ ({u, v} : Set H)) :
    Module.finrank ℝ (Submodule.span ℝ ({x, y, z} : Set H)) ≤ 2 := by
  classical
  have hfin : Module.Finite ℝ (Submodule.span ℝ ({u, v} : Set H)) :=
    Module.Finite.span_of_finite ℝ (Set.toFinite _)
  have hset : ({u, v} : Set H) = ↑({u, v} : Finset H) := by simp
  have h2 : Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set H)) ≤ 2 := by
    rw [hset]; exact (finrank_span_finset_le_card ({u, v} : Finset H)).trans Finset.card_le_two
  exact (Submodule.finrank_mono hle).trans h2

private lemma comb_mem_span_pair {H : Type*} [AddCommGroup H] [Module ℝ H]
    (u v : H) (l m : ℝ) : l • u + m • v ∈ Submodule.span ℝ ({u, v} : Set H) :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Every equality-case configuration is linearly dependent. -/
theorem hornichHlawkaEqCases_not_linearIndependent {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y z : H} (h : HornichHlawkaEqCases x y z) :
    ¬ LinearIndependent ℝ ![x, y, z] := by
  rcases h with ⟨_, l, m, hz, _, _⟩ | ⟨_, l, m, hx, _, _⟩ | ⟨_, l, m, hy, _, _⟩ | hD
  · exact not_li_three_of_comb_z hz
  · exact not_li_three_of_comb_x hx
  · exact not_li_three_of_comb_y hy
  · exact not_li_three_of_not_li_pair hD.1

/-- Every equality-case configuration has vanishing `3 × 3` Gram determinant. -/
theorem hornichHlawkaEqCases_det_gram_eq_zero {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y z : H} (h : HornichHlawkaEqCases x y z) :
    (Matrix.gram ℝ ![x, y, z]).det = 0 := by
  rcases h with ⟨_, l, m, hz, _, _⟩ | ⟨_, l, m, hx, _, _⟩ | ⟨_, l, m, hy, _, _⟩ | hD
  · subst hz; rcases inner_norm_comb x y l m with ⟨h1, h2, h3⟩
    rw [det_gram_three, h1, h2, h3]; ring
  · subst hx; rcases inner_norm_comb y z l m with ⟨h1, h2, h3⟩
    rw [det_gram_three, real_inner_comm y (l • y + m • z), real_inner_comm z (l • y + m • z),
      h1, h2, h3]; ring
  · subst hy; rcases inner_norm_comb x z l m with ⟨h1, h2, h3⟩
    rw [det_gram_three, real_inner_comm z (l • x + m • z), h1, h2, h3]; ring
  · exact det_gram_zero_of_not_li_pair hD.1

/-- Every equality-case configuration is flat, spanning a subspace of dimension at most `2`. -/
theorem hornichHlawkaEqCases_finrank_span_le_two {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y z : H} (h : HornichHlawkaEqCases x y z) :
    Module.finrank ℝ (Submodule.span ℝ ({x, y, z} : Set H)) ≤ 2 := by
  rcases h with ⟨_, l, m, hz, _, _⟩ | ⟨_, l, m, hx, _, _⟩ | ⟨_, l, m, hy, _, _⟩ | ⟨hxy, _, hxz, _⟩
  · exact finrank_span_triple_le_two_of_le (u := x) (v := y)
      (span_triple_le_span_pair (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp)) (hz ▸ comb_mem_span_pair x y l m))
  · exact finrank_span_triple_le_two_of_le (u := y) (v := z)
      (span_triple_le_span_pair (hx ▸ comb_mem_span_pair y z l m)
        (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
  · exact finrank_span_triple_le_two_of_le (u := x) (v := z)
      (span_triple_le_span_pair (Submodule.subset_span (by simp))
        (hy ▸ comb_mem_span_pair x z l m) (Submodule.subset_span (by simp)))
  · by_cases hx : x = 0
    · exact finrank_span_triple_le_two_of_le (u := y) (v := z)
        (span_triple_le_span_pair (hx ▸ Submodule.zero_mem _)
          (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
    · rcases exists_smul_of_not_li_pair hx hxy with ⟨c, hy⟩
      rcases exists_smul_of_not_li_pair hx hxz with ⟨d, hz⟩
      exact finrank_span_triple_le_two_of_le (u := x) (v := x)
        (span_triple_le_span_pair (Submodule.subset_span (by simp))
          (hy ▸ Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (hz ▸ Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

/-! ### Case-by-case equality proofs and main characterization -/

private lemma abs_add_eq_add_abs_iff (a b : ℝ) : |a + b| = |a| + |b| ↔ 0 ≤ a * b := by
  have h1 : 0 ≤ |a + b| := abs_nonneg _
  have h2 : 0 ≤ |a| + |b| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  constructor
  · intro h
    have hsq : (a + b) ^ 2 = (|a| + |b|) ^ 2 := by rw [← sq_abs (a + b), h]
    have hab : a * b = |a * b| := by rw [abs_mul]; nlinarith [sq_abs a, sq_abs b]
    rw [hab]; exact abs_nonneg _
  · intro h
    have hab : |a| * |b| = a * b := by rw [← abs_mul, abs_of_nonneg h]
    have hsq : |a + b| ^ 2 = (|a| + |b|) ^ 2 := by rw [sq_abs]; nlinarith [sq_abs a, sq_abs b, hab]
    nlinarith

private lemma collinear_eq_iff {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y z e : H} {a b c : ℝ} (he : ‖e‖ = 1)
    (hx : x = a • e) (hy : y = b • e) (hz : z = c • e) :
    ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ = ‖x + z‖ * ‖y + z‖ ↔
      0 ≤ ⟪x, y⟫_ℝ * ⟪z, x + y + z⟫_ℝ := by
  subst hx hy hz
  have hsum : a • e + b • e + c • e = (a + b + c) • e := by module
  have hxz : a • e + c • e = (a + c) • e := by module
  have hyz : b • e + c • e = (b + c) • e := by module
  rw [hsum, hxz, hyz]
  simp only [norm_smul, Real.norm_eq_abs, he, mul_one, inner_smul_left, inner_smul_right,
    conj_trivial, real_inner_self_eq_norm_sq, one_pow]
  have hL : |a| * |b| + |c| * |a + b + c| = |a * b| + |c * (a + b + c)| := by
    rw [abs_mul, abs_mul]
  have hR : |a + c| * |b + c| = |a * b + c * (a + b + c)| := by rw [← abs_mul]; congr 1; ring
  rw [hL, hR, eq_comm, abs_add_eq_add_abs_iff, mul_comm b a, mul_comm (a + b + c) c]

private lemma pairwise_dep_eq_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y z : H} (hxy : ¬ LinearIndependent ℝ ![x, y])
    (hyz : ¬ LinearIndependent ℝ ![y, z]) (hxz : ¬ LinearIndependent ℝ ![x, z]) :
    ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ = ‖x + z‖ * ‖y + z‖ ↔
      0 ≤ ⟪x, y⟫_ℝ * ⟪z, x + y + z⟫_ℝ := by
  by_cases hx : x ≠ 0
  · rcases exists_smul_of_not_li_pair hx hxy with ⟨b, hy⟩
    rcases exists_smul_of_not_li_pair hx hxz with ⟨c, hz⟩
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    let e : H := ‖x‖⁻¹ • x
    have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hnx]
    have hx' : x = ‖x‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hnx]
    have hy' : y = (b * ‖x‖) • e := (hy.trans (congrArg (b • ·) hx')).trans (smul_smul b ‖x‖ e)
    have hz' : z = (c * ‖x‖) • e := (hz.trans (congrArg (c • ·) hx')).trans (smul_smul c ‖x‖ e)
    exact collinear_eq_iff he hx' hy' hz'
  · push Not at hx
    by_cases hy : y ≠ 0
    · rcases exists_smul_of_not_li_pair hy hyz with ⟨c, hz⟩
      have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      let e : H := ‖y‖⁻¹ • y
      have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hny]
      have hx' : x = (0 : ℝ) • e := by simp [hx]
      have hy' : y = ‖y‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hny]
      have hz' : z = (c * ‖y‖) • e := (hz.trans (congrArg (c • ·) hy')).trans (smul_smul c ‖y‖ e)
      exact collinear_eq_iff he hx' hy' hz'
    · push Not at hy; subst hx hy; simp

private lemma eq_of_caseA {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y z : H} (hA : HornichHlawkaEqCaseA x y z) :
    ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ = ‖x + z‖ * ‖y + z‖ := by
  rcases hA with ⟨_, l, m, hz, heq, hsign⟩
  rw [strong_hornich_hlawka_eq_iff_xi_zero_and_signExpr_nonneg,
    hornichHlawkaXi_of_comb_z hz, hornichHlawkaSignExpr_of_comb_z hz]
  exact ⟨by rw [heq, sub_self, zero_pow two_ne_zero, mul_zero], hsign⟩

private lemma eq_of_caseB {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y z : H} (hB : HornichHlawkaEqCaseB x y z) :
    ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ = ‖x + z‖ * ‖y + z‖ := by
  rcases hB with ⟨_, l, m, hx, hE, hlm⟩
  rw [strong_hornich_hlawka_eq_iff_xi_zero_and_signExpr_nonneg,
    hornichHlawkaXi_of_comb_x hx, hornichHlawkaSignExpr_of_comb_x hx, hE]
  refine ⟨by ring, ?_⟩
  have hml : 0 ≤ m - l := sub_nonneg.mpr hlm
  rw [mul_zero, add_zero]; positivity

private lemma eq_of_caseC {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y z : H} (hC : HornichHlawkaEqCaseC x y z) :
    ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ = ‖x + z‖ * ‖y + z‖ := by
  have heq := eq_of_caseB ((hornichHlawkaEqCaseC_iff_caseB x y z).mp hC)
  rwa [mul_comm ‖y‖ ‖x‖, add_comm y x, mul_comm ‖y + z‖ ‖x + z‖] at heq

/-- Necessary conditions for equality in the strong Hornich–Hlawka inequality: linear dependence
and one of the four equality regimes. -/
theorem strong_hornich_hlawka_eq_imp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y z : H} (heq : ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ = ‖x + z‖ * ‖y + z‖) :
    ¬ LinearIndependent ℝ ![x, y, z] ∧ HornichHlawkaEqCases x y z := by
  have hdep : ¬ LinearIndependent ℝ ![x, y, z] := fun hli =>
    (ne_of_lt (strong_hornich_hlawka_lt_of_linearIndependent hli)) heq.symm
  refine ⟨hdep, ?_⟩
  rw [hornichHlawkaEqCases_iff]
  have hstar := (strong_hornich_hlawka_eq_iff_xi_zero_and_signExpr_nonneg x y z).mp heq
  by_cases hxy : LinearIndependent ℝ ![x, y]
  · left
    rcases exists_comb_of_dep_three_aux hxy hdep with ⟨l, m, hz⟩
    have hpos := cauchy_schwarz_sq_pos_of_linearIndependent hxy
    have hxi0 := hstar.1; rw [hornichHlawkaXi_of_comb_z hz] at hxi0
    have hbal : ‖x‖ ^ 2 * (l * (l + 1)) = ‖y‖ ^ 2 * (m * (m + 1)) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hxi0).resolve_left (ne_of_gt hpos)))
    have hsign := hstar.2; rw [hornichHlawkaSignExpr_of_comb_z hz] at hsign
    exact ⟨hxy, l, m, hz, hbal, hsign⟩
  · by_cases hyz : LinearIndependent ℝ ![y, z]
    · right; left
      rcases exists_comb_of_dep_three_aux hyz (not_li_three_rot hdep) with ⟨l, m, hx⟩
      have hpos := cauchy_schwarz_sq_pos_of_linearIndependent hyz
      have hxi0 := hstar.1; rw [hornichHlawkaXi_of_comb_x hx] at hxi0
      have hE : l * (l + 1) * ‖y‖ ^ 2 + m * (m + 1) * ‖z‖ ^ 2 +
          2 * l * (m + 1) * ⟪y, z⟫_ℝ = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hxi0).resolve_left (ne_of_gt hpos))
      have hsign := hstar.2
      rw [hornichHlawkaSignExpr_of_comb_x hx, hE, mul_zero, add_zero] at hsign
      have hprod_pos : 0 < ‖y‖ ^ 2 * ‖z‖ ^ 2 := by nlinarith [sq_nonneg ⟪y, z⟫_ℝ]
      exact ⟨hyz, l, m, hx, hE, sub_nonneg.mp (by nlinarith)⟩
    · by_cases hxz : LinearIndependent ℝ ![x, z]
      · right; right; left
        rcases exists_comb_of_dep_three_aux hxz (not_li_three_swap_yz hdep) with ⟨l, m, hy⟩
        have hpos := cauchy_schwarz_sq_pos_of_linearIndependent hxz
        have hxi0 := hstar.1
        rw [hornichHlawkaXi_comm_left, hornichHlawkaXi_of_comb_x hy] at hxi0
        have hE : l * (l + 1) * ‖x‖ ^ 2 + m * (m + 1) * ‖z‖ ^ 2 +
            2 * l * (m + 1) * ⟪x, z⟫_ℝ = 0 :=
          sq_eq_zero_iff.mp ((mul_eq_zero.mp hxi0).resolve_left (ne_of_gt hpos))
        have hsign := hstar.2
        rw [hornichHlawkaSignExpr_comm_left, hornichHlawkaSignExpr_of_comb_x hy, hE, mul_zero,
          add_zero] at hsign
        have hprod_pos : 0 < ‖x‖ ^ 2 * ‖z‖ ^ 2 := by nlinarith [sq_nonneg ⟪x, z⟫_ℝ]
        exact ⟨hxz, l, m, hy, hE, sub_nonneg.mp (by nlinarith)⟩
      · right; right; right
        exact ⟨hxy, hyz, hxz, (pairwise_dep_eq_iff hxy hyz hxz).mp heq⟩

/-- Full characterization of equality in the strong Hornich–Hlawka inequality: equality holds
if and only if `![x, y, z]` is linearly dependent and one of the four equality regimes holds. -/
theorem strong_hornich_hlawka_eq_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ = ‖x + z‖ * ‖y + z‖ ↔
      ¬ LinearIndependent ℝ ![x, y, z] ∧ HornichHlawkaEqCases x y z := by
  constructor
  · exact strong_hornich_hlawka_eq_imp
  · rintro ⟨_, hA | hB | hC | hD⟩
    · exact eq_of_caseA hA
    · exact eq_of_caseB hB
    · exact eq_of_caseC hC
    · exact (pairwise_dep_eq_iff hD.1 hD.2.1 hD.2.2.1).mpr hD.2.2.2

/-- Characterization of equality in the strong Hornich–Hlawka inequality directly by the
disjunction of the four equality regimes. -/
theorem strong_hornich_hlawka_eq_iff_cases {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y z : H) :
    ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ = ‖x + z‖ * ‖y + z‖ ↔ HornichHlawkaEqCases x y z := by
  rw [strong_hornich_hlawka_eq_iff]
  exact ⟨fun h => h.2, fun h => ⟨hornichHlawkaEqCases_not_linearIndependent h, h⟩⟩

/-- Equality in the strong Hornich–Hlawka inequality forces vanishing of the `3 × 3` Gram
determinant and flatness (`finrank ≤ 2`) of the span of `{x, y, z}`. -/
theorem strong_hornich_hlawka_eq_det_gram_and_flat {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y z : H}
    (heq : ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ = ‖x + z‖ * ‖y + z‖) :
    (Matrix.gram ℝ ![x, y, z]).det = 0 ∧
      Module.finrank ℝ (Submodule.span ℝ ({x, y, z} : Set H)) ≤ 2 := by
  have hcases : HornichHlawkaEqCases x y z := (strong_hornich_hlawka_eq_iff_cases x y z).mp heq
  exact ⟨hornichHlawkaEqCases_det_gram_eq_zero hcases,
    hornichHlawkaEqCases_finrank_span_le_two hcases⟩

/-! ### Non-degenerate witnesses on `EuclideanSpace ℝ (Fin 3)` and general inner product spaces -/

private lemma e3_inner (a b c d e f : ℝ) :
    ⟪(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)), !₂[d, e, f]⟫_ℝ = a * d + b * e + c * f := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma e3_norm_sq (a b c : ℝ) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, e3_inner]; ring

private lemma finrank_span_pair_of_li {H : Type*} [AddCommGroup H] [Module ℝ H] {u v : H}
    (hli : LinearIndependent ℝ ![u, v]) :
    Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set H)) = 2 := by
  have hrange : Set.range ![u, v] = ({u, v} : Set H) := by ext w; simp [or_comm]
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

private lemma li_e3_e0_e1 :
    LinearIndependent ℝ ![(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[0, 1, 0]] :=
  (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)).mp (by
    rw [det_gram_two, e3_norm_sq, e3_norm_sq, e3_inner]; norm_num)

private lemma li_e3_e0_e01 :
    LinearIndependent ℝ ![(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[1, 1, 0]] :=
  (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)).mp (by
    rw [det_gram_two, e3_norm_sq, e3_norm_sq, e3_inner]; norm_num)

private lemma li_e3_std :
    LinearIndependent ℝ
      ![(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[0, 1, 0], !₂[0, 0, 1]] :=
  (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)).mp (by
    rw [det_gram_three, e3_norm_sq, e3_norm_sq, e3_norm_sq, e3_inner, e3_inner, e3_inner]; norm_num)

/-- Explicit non-degenerate witness in `EuclideanSpace ℝ (Fin 3)` realizing the first equality
regime (`HornichHlawkaEqCaseA`) with span dimension `2`. -/
theorem strong_hornich_hlawka_witness_caseA :
    let x : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let y : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
    let z : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 0]
    ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ = ‖x + z‖ * ‖y + z‖ ∧
      HornichHlawkaEqCaseA x y z ∧
      Module.finrank ℝ (Submodule.span ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 3)))) = 2 := by
  dsimp only
  have hz : (!₂[1, 1, 0] : EuclideanSpace ℝ (Fin 3)) =
      (1 : ℝ) • !₂[1, 0, 0] + (1 : ℝ) • !₂[0, 1, 0] := by
    ext i; fin_cases i <;> simp
  have hA :
      HornichHlawkaEqCaseA (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 1, 0] !₂[1, 1, 0] := by
    refine ⟨li_e3_e0_e1, 1, 1, hz, ?_, ?_⟩
    · rw [e3_norm_sq, e3_norm_sq]; norm_num
    · rw [e3_norm_sq, e3_norm_sq, e3_inner]; norm_num
  have hspan :
      Submodule.span ℝ ({(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[0, 1, 0], !₂[1, 1, 0]} :
        Set (EuclideanSpace ℝ (Fin 3))) =
        Submodule.span ℝ ({(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[0, 1, 0]} :
          Set (EuclideanSpace ℝ (Fin 3))) :=
    le_antisymm
      (span_triple_le_span_pair (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp)) (hz ▸ comb_mem_span_pair _ _ 1 1))
      (Submodule.span_mono (by intro w hw; rcases hw with rfl | rfl <;> simp))
  exact ⟨eq_of_caseA hA, hA, by rw [hspan]; exact finrank_span_pair_of_li li_e3_e0_e1⟩

/-- Explicit non-degenerate witness in `EuclideanSpace ℝ (Fin 3)` realizing the second equality
regime (`HornichHlawkaEqCaseB`, with `l = -4, m = 1`) and span dimension `2`. -/
theorem strong_hornich_hlawka_witness_caseB :
    let x : EuclideanSpace ℝ (Fin 3) := !₂[-3, 1, 0]
    let y : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let z : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 0]
    ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ = ‖x + z‖ * ‖y + z‖ ∧
      HornichHlawkaEqCaseB x y z ∧
      Module.finrank ℝ (Submodule.span ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 3)))) = 2 := by
  dsimp only
  have hx : (!₂[-3, 1, 0] : EuclideanSpace ℝ (Fin 3)) =
      (-4 : ℝ) • !₂[1, 0, 0] + (1 : ℝ) • !₂[1, 1, 0] := by
    ext i; fin_cases i
    · simp; norm_num
    · simp
    · simp
  have hB :
      HornichHlawkaEqCaseB (!₂[-3, 1, 0] : EuclideanSpace ℝ (Fin 3)) !₂[1, 0, 0] !₂[1, 1, 0] := by
    refine ⟨li_e3_e0_e01, -4, 1, hx, ?_, by norm_num⟩
    rw [e3_norm_sq, e3_norm_sq, e3_inner]; norm_num
  have hspan :
      Submodule.span ℝ ({(!₂[-3, 1, 0] : EuclideanSpace ℝ (Fin 3)), !₂[1, 0, 0], !₂[1, 1, 0]} :
        Set (EuclideanSpace ℝ (Fin 3))) =
        Submodule.span ℝ ({(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[1, 1, 0]} :
          Set (EuclideanSpace ℝ (Fin 3))) :=
    le_antisymm
      (span_triple_le_span_pair (hx ▸ comb_mem_span_pair _ _ (-4) 1)
        (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
      (Submodule.span_mono (by intro w hw; rcases hw with rfl | rfl <;> simp))
  exact ⟨eq_of_caseB hB, hB, by rw [hspan]; exact finrank_span_pair_of_li li_e3_e0_e01⟩

/-- Explicit non-degenerate witness in `EuclideanSpace ℝ (Fin 3)` realizing the third equality
regime (`HornichHlawkaEqCaseC`, with `l = -4, m = 1`) and span dimension `2`. -/
theorem strong_hornich_hlawka_witness_caseC :
    let x : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let y : EuclideanSpace ℝ (Fin 3) := !₂[-3, 1, 0]
    let z : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 0]
    ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ = ‖x + z‖ * ‖y + z‖ ∧
      HornichHlawkaEqCaseC x y z ∧
      Module.finrank ℝ (Submodule.span ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 3)))) = 2 := by
  dsimp only
  have hB := strong_hornich_hlawka_witness_caseB
  dsimp only at hB
  have hC :
      HornichHlawkaEqCaseC (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[-3, 1, 0] !₂[1, 1, 0] :=
    (hornichHlawkaEqCaseC_iff_caseB _ _ _).mpr hB.2.1
  have hset :
      ({(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[-3, 1, 0], !₂[1, 1, 0]} :
        Set (EuclideanSpace ℝ (Fin 3))) = {!₂[-3, 1, 0], !₂[1, 0, 0], !₂[1, 1, 0]} := by
    ext w; simp [or_left_comm]
  exact ⟨eq_of_caseC hC, hC, by rw [hset]; exact hB.2.2⟩

/-- Explicit non-degenerate witness in `EuclideanSpace ℝ (Fin 3)` realizing the collinear equality
regime (`HornichHlawkaEqCaseD`) with span dimension `1`. -/
theorem strong_hornich_hlawka_witness_caseD :
    let x : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let y : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let z : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ = ‖x + z‖ * ‖y + z‖ ∧
      HornichHlawkaEqCaseD x y z ∧
      Module.finrank ℝ (Submodule.span ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 3)))) = 1 := by
  dsimp only
  have hdep :
      ¬ LinearIndependent ℝ ![(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[1, 0, 0]] := by
    rw [Fintype.not_linearIndependent_iff]
    refine ⟨![1, -1], ?_, ⟨0, by norm_num⟩⟩
    rw [Fin.sum_univ_two]; simp
  have hsign :
      0 ≤ ⟪(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[1, 0, 0]⟫_ℝ *
        ⟪(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[1, 0, 0] + !₂[1, 0, 0] + !₂[1, 0, 0]⟫_ℝ := by
    rw [inner_add_right, inner_add_right, e3_inner]; norm_num
  have hD :
      HornichHlawkaEqCaseD (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[1, 0, 0] !₂[1, 0, 0] :=
    ⟨hdep, hdep, hdep, hsign⟩
  have hne : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h0; have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 0) h0; simp at h
  have hset :
      ({(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[1, 0, 0], !₂[1, 0, 0]} :
        Set (EuclideanSpace ℝ (Fin 3))) = {!₂[1, 0, 0]} := by ext w; simp
  exact ⟨(strong_hornich_hlawka_eq_iff_cases _ _ _).mpr (Or.inr (Or.inr (Or.inr hD))), hD,
    by rw [hset]; exact finrank_span_singleton hne⟩

/-- Collinear triples need not attain equality in the strong Hornich–Hlawka inequality: for any
unit vector `e`, the dependent triple `(e, e, -e)` fails all four equality regimes and satisfies
strict inequality. -/
theorem strong_hornich_hlawka_strict_collinear_unit {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : H) (he : ‖e‖ = 1) :
    ¬ LinearIndependent ℝ ![e, e, -e] ∧
      ¬ HornichHlawkaEqCases e e (-e) ∧
      ‖e + (-e)‖ * ‖e + (-e)‖ < ‖e‖ * ‖e‖ + ‖-e‖ * ‖e + e + (-e)‖ := by
  have hdep_ee : ¬ LinearIndependent ℝ ![e, e] := by
    rw [Fintype.not_linearIndependent_iff]
    refine ⟨![1, -1], ?_, ⟨0, by norm_num⟩⟩
    rw [Fin.sum_univ_two]; simp
  have hdep_ene : ¬ LinearIndependent ℝ ![e, -e] := by
    rw [Fintype.not_linearIndependent_iff]
    refine ⟨![1, 1], ?_, ⟨0, by norm_num⟩⟩
    rw [Fin.sum_univ_two]; simp
  refine ⟨not_li_three_of_not_li_pair hdep_ee, ?_, ?_⟩
  · rintro (hA | hB | hC | hD)
    · exact hdep_ee hA.1
    · exact hdep_ene hB.1
    · exact hdep_ene hC.1
    · have hprod : ⟪e, e⟫_ℝ * ⟪-e, e + e + -e⟫_ℝ = -1 := by
        rw [show e + e + -e = e by abel, inner_neg_left, real_inner_self_eq_norm_sq, he]
        norm_num
      linarith [hD.2.2.2]
  · rw [add_neg_cancel, show e + e + -e = e by abel, norm_zero, norm_neg, he]; norm_num

/-- Explicit three-dimensional witness in `EuclideanSpace ℝ (Fin 3)`: the standard basis vectors
are linearly independent, have strictly positive Gram determinant, span dimension `3`, and satisfy
the strict strong Hornich–Hlawka inequality. -/
theorem strong_hornich_hlawka_witness_strict_three_dim :
    let x : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let y : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
    let z : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    ‖x + z‖ * ‖y + z‖ < ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ ∧
      LinearIndependent ℝ ![x, y, z] ∧
      0 < (Matrix.gram ℝ ![x, y, z]).det ∧
      Module.finrank ℝ (Submodule.span ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 3)))) = 3 := by
  dsimp only
  have hdet :
      (Matrix.gram ℝ ![(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[0, 1, 0], !₂[0, 0, 1]]).det =
        1 := by
    rw [det_gram_three, e3_norm_sq, e3_norm_sq, e3_norm_sq, e3_inner, e3_inner, e3_inner]
    norm_num
  have hrange :
      Set.range ![(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[0, 1, 0], !₂[0, 0, 1]] =
        ({(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[0, 1, 0], !₂[0, 0, 1]} :
          Set (EuclideanSpace ℝ (Fin 3))) := by
    ext w; simp; tauto
  refine ⟨strong_hornich_hlawka_lt_of_linearIndependent li_e3_std, li_e3_std, by linarith, ?_⟩
  rw [← hrange, finrank_span_eq_card li_e3_std, Fintype.card_fin]

end Papers.arxiv_2601_18768
