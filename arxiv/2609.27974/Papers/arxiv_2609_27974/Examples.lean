module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Zakaria Mazgouri, Michel
   Théra, "Splitting Algorithms Using Pairs Monotonicity to Solve the Sum of Two Non-monotone
   Operators Problem", arXiv:2609.27974, https://arxiv.org/abs/2609.27974. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_27974.AlgorithmOne
public import Papers.arxiv_2609_27974.AlgorithmTwo

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Numerical Examples and Intended-Domain Instantiations

This module formalizes Examples 1 and 2 from Section 4 of *Splitting Algorithms Using Pairs
Monotonicity to Solve the Sum of Two Non-monotone Operators Problem* (`arXiv:2609.27974`,
`Sum_LMT_2026.tex`, lines 1280–1392), together with joint intended-domain instantiations of
Theorems 1, 2, 3(a), 3(b), and 4 on non-monotone operators:

- **Example 1 (, lines 1282–1318)**: on `EuclideanSpace ℝ (Fin 3)`, defines
  `ex1A x = Q x + b`, `ex1B = N_{ℝ³_+}`, and `ex1V = diag(1, 3, 3)`; verifies that `ex1A` is
  non-monotone, `ex1V` is bijective with Lipschitz `ex1V` and `ex1V⁻¹`, `(ex1B, ex1V)` is
  monotone with `ran(γ ex1B + ex1V) = univ` for `γ > 0`, `(ex1A, ex1V)` is
  `((7 - √34)/2)`-strongly monotone, `ex1A` is `3.71`-Lipschitz, `zer(ex1A + ex1B) = {(1, 0, 1)}`,
  and instantiates Theorem 1 (`γ = 0.06`) to conclude linear convergence of Algorithm 1 to
  `(1, 0, 1)`.
- **Example 2 (, lines 1322–1392)**: on `EuclideanSpace ℝ (Fin 3)`, defines
  `ex2A x = Q₂ x + b₂`, `ex2B x = N_{ℝ_+}(x₀) × N_{ℝ_+}(x₁) × {N_{ℝ_+}(x₂) + x₂ + 2 x₀ - 3 x₁}`,
  and degenerate linear `ex2V x = (x₀, 3 x₁, 0)`; verifies that both `ex2A` and `ex2B` are
  non-monotone while `(ex2A, ex2V)` and `(ex2B, ex2V)` are monotone,
  `ran ex2A = ran ex2V = ℝ² × {0} ⊆ ran(γ ex2B + ex2V) = univ`, `(ex2A, ex2V)` is
  `1.5`-Lipschitz, `ex2A + ex2B` is sequentially weak-to-strong closed,
  `zer(ex2A + ex2B) = {(1, 0, 0)}`, `(ex2A + ex2B)⁻¹` is $R$-continuous at `0` with modulus
  `r ↦ max r 0` and radius `1 / 2`, and instantiates Theorem 4 (`γ ∈ (0, 2/3)`, covering
  `0.1, 0.2, 0.4, 0.6`).
- **Joint intended-domain witnesses for Theorems 2, 3(a), 3(b), and 4(ii)**: non-monotone linear
  operators on `EuclideanSpace ℝ (Fin 2)` jointly satisfying all hypotheses of each theorem.

## Source correspondence

- `Sum_LMT_2026.tex`:
  - Example 1 (lines 1282–1318): `ex1A`, `ex1B`, `ex1V`, `ex1Sol`, `ex1_not_isMonotoneOperator`,
    `ex1_isPairStronglyMonotone_A`, `ex1_lipschitz_A`, `ex1_isSetPairMonotone_B`,
    `ex1_zeroSet_eq`, `ex1_algOne_converges`.
  - Example 2 (lines 1322–1392): `ex2A`, `ex2B`, `ex2V`, `ex2Sol`,
    `ex2_not_isMonotoneOperator_A`, `ex2_not_isSetMonotone_B`, `ex2_isPairMonotone_A`,
    `ex2_isSetPairMonotone_B`, `ex2_range_eq`, `ex2_isPairLipschitz_A`,
    `ex2_isSeqWeakToStrongClosed`, `ex2_zeroSet_eq`, `ex2_isRContinuousAt_inv_zero`,
    `ex2_algTwo_converges`.
  - Non-monotone witnesses for Theorems 2, 3, and 4(ii): `jointWitness_thm2`,
    `jointWitness_thm3`, `jointWitness_thm4_weak`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open PaperLib.MonotoneOperator
open scoped InnerProductSpace

namespace MonotoneOperator

section ConeHelpers

private lemma mem_convexNormalCone_Ici_iff {t u : ℝ} :
    u ∈ VariationalAnalysis.convexNormalCone (Set.Ici (0 : ℝ)) t ↔
      0 ≤ t ∧ u ≤ 0 ∧ (0 < t → u = 0) := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  constructor
  · rintro ⟨ht, hle⟩
    have hu_le : u ≤ 0 := by
      have h := hle (t + 1) (by simp only [mem_Ici]; linarith [mem_Ici.mp ht])
      simpa [add_sub_cancel_left] using h
    refine ⟨ht, hu_le, fun ht_pos ↦ ?_⟩
    have h0 := hle 0 (by simp)
    simp only [zero_sub, RCLike.inner_apply, conj_trivial] at h0
    nlinarith
  · rintro ⟨ht, hu_le, hcomp⟩
    refine ⟨ht, fun y hy ↦ ?_⟩
    rw [RCLike.inner_apply, conj_trivial]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (mem_Ici.mp hy) hu_le
    · rw [hcomp ht_pos, mul_zero]

/-- Nonnegative orthant `ℝ³_+` in `EuclideanSpace ℝ (Fin 3)`. -/
def nonnegOrthant3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, 0 ≤ x i}

private lemma mem_convexNormalCone_nonnegOrthant3_iff
    {x u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ VariationalAnalysis.convexNormalCone nonnegOrthant3 x ↔
      ∀ i : Fin 3, 0 ≤ x i ∧ u i ≤ 0 ∧ (0 < x i → u i = 0) := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  constructor
  · rintro ⟨hx, hle⟩ i
    have hi_nn : 0 ≤ x i := hx i
    have hu_le : u i ≤ 0 := by
      let d : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j ↦ if j = i then 1 else 0
      let y : EuclideanSpace ℝ (Fin 3) := x + d
      have hy : y ∈ nonnegOrthant3 := fun j ↦ by
        change 0 ≤ x j + (if j = i then (1 : ℝ) else 0)
        split_ifs <;> linarith [hx j]
      have h := hle y hy
      have hsub : y - x = d := add_sub_cancel_left x d
      rw [hsub, PiLp.inner_apply, Finset.sum_eq_single i] at h
      · simpa [d] using h
      · intro j _ hj
        simp [d, hj]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    refine ⟨hi_nn, hu_le, fun hi_pos ↦ ?_⟩
    let d : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j ↦ if j = i then x i else 0
    let z : EuclideanSpace ℝ (Fin 3) := x - d
    have hz : z ∈ nonnegOrthant3 := fun j ↦ by
      change 0 ≤ x j - (if j = i then x i else 0)
      split_ifs with hij
      · subst hij; linarith
      · linarith [hx j]
    have h0 := hle z hz
    have hsub : z - x = -d := sub_sub_cancel_left x d
    rw [hsub, inner_neg_right, PiLp.inner_apply, Finset.sum_eq_single i] at h0
    · simp only [RCLike.inner_apply, conj_trivial, d] at h0
      simp only [↓reduceIte] at h0
      nlinarith
    · intro j _ hj
      simp [d, hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro h
    refine ⟨fun i ↦ (h i).1, fun y hy ↦ ?_⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    rcases eq_or_lt_of_le (h i).1 with hi0 | hi_pos
    · rw [← hi0, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hy i) (h i).2.1
    · rw [(h i).2.2 hi_pos, mul_zero]

private lemma normalCone_Ici_pair_prod_nonneg {x y u w : ℝ}
    (hu : u ∈ VariationalAnalysis.convexNormalCone (Set.Ici (0 : ℝ)) x)
    (hw : w ∈ VariationalAnalysis.convexNormalCone (Set.Ici (0 : ℝ)) y) :
    0 ≤ (u - w) * (x - y) := by
  rcases mem_convexNormalCone_Ici_iff.mp hu with ⟨hx, hu_le, hu_comp⟩
  rcases mem_convexNormalCone_Ici_iff.mp hw with ⟨hy, hw_le, hw_comp⟩
  have hux : u * x = 0 := by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simp
    · simp [hu_comp hpos]
  have hwy : w * y = 0 := by
    rcases eq_or_lt_of_le hy with rfl | hpos
    · simp
    · simp [hw_comp hpos]
  have h1 : 0 ≤ -(u * y) := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hu_le hy)
  have h2 : 0 ≤ -(w * x) := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hw_le hx)
  nlinarith

end ConeHelpers

section ExampleOne

/-- Single-valued affine operator `ex1A x = Q₁ x + b₁` on `EuclideanSpace ℝ (Fin 3)` with
`Q₁ = [[1, -3, 0], [0, 2, 0], [0, 0, 1]]` and `b₁ = (-1, 1, -1)`. -/
noncomputable def ex1A (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0 - 3 * x 1 - 1, 2 * x 1 + 1, x 2 - 1]

/-- Set-valued normal cone operator `ex1B = N_{ℝ³_+}` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def ex1B : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)) :=
  VariationalAnalysis.convexNormalCone nonnegOrthant3

/-- Diagonal auxiliary map `ex1V x = (x₀, 3 x₁, 3 x₂)` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def ex1V (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0, 3 * x 1, 3 * x 2]

/-- Unique solution `ex1Sol = (1, 0, 1)` of `0 ∈ ex1A x + ex1B x`. -/
noncomputable def ex1Sol : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, 1]

/-- The affine operator `ex1A` is not monotone. -/
theorem ex1_not_isMonotoneOperator : ¬ IsMonotoneOperator ex1A := by
  intro hmono
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 2, 0]
  have h0 := hmono x 0
  rw [PiLp.inner_apply] at h0
  simp only [Fin.sum_univ_three, ex1A, PiLp.sub_apply, sub_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial, x] at h0
  norm_num at h0

/-- The auxiliary map `ex1V` is bijective, `3`-Lipschitz, and has `1`-Lipschitz inverse. -/
theorem ex1_v_bijective_and_lipschitz :
    Function.Bijective ex1V ∧
      (∀ x y : EuclideanSpace ℝ (Fin 3), ‖ex1V x - ex1V y‖ ≤ 3 * ‖x - y‖) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 3), ‖x - y‖ ≤ 1 * ‖ex1V x - ex1V y‖) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y hxy
    ext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z i) hxy
    fin_cases i <;> (simp only [ex1V] at hi; simp at hi ⊢; linarith)
  · intro w
    refine ⟨WithLp.toLp 2 ![w 0, w 1 / 3, w 2 / 3], ?_⟩
    ext i
    fin_cases i
    · simp [ex1V]
    · simp [ex1V]; ring
    · simp [ex1V]; ring
  · intro x y
    have hsq : ‖ex1V x - ex1V y‖ ^ 2 ≤ (3 * ‖x - y‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, ex1V, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
    nlinarith [norm_nonneg (ex1V x - ex1V y), norm_nonneg (x - y)]
  · intro x y
    have hsq : ‖x - y‖ ^ 2 ≤ (1 * ‖ex1V x - ex1V y‖) ^ 2 := by
      rw [mul_pow, one_pow, one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, ex1V, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
    nlinarith [norm_nonneg (x - y), norm_nonneg (ex1V x - ex1V y)]

/-- The pair `(ex1B, ex1V)` is monotone. -/
theorem ex1_isSetPairMonotone_B : IsSetPairMonotone ex1B (ofFun ex1V) := by
  rw [isSetPairMonotone_ofFun_right_iff]
  intro x y u w hu hw
  have hx := mem_convexNormalCone_nonnegOrthant3_iff.mp hu
  have hy := mem_convexNormalCone_nonnegOrthant3_iff.mp hw
  have hprod : ∀ i : Fin 3, 0 ≤ (u i - w i) * (x i - y i) := fun i ↦
    normalCone_Ici_pair_prod_nonneg (mem_convexNormalCone_Ici_iff.mpr (hx i))
      (mem_convexNormalCone_Ici_iff.mpr (hy i))
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, ex1V, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
  nlinarith [hprod 0, hprod 1, hprod 2]

/-- The pair `(ex1A, ex1V)` is `((7 - √34)/2)`-strongly monotone. -/
theorem ex1_isPairStronglyMonotone_A :
    IsPairStronglyMonotone ((7 - Real.sqrt 34) / 2) ex1A ex1V := by
  intro x y
  set α : ℝ := (7 - Real.sqrt 34) / 2
  have hsqrt_lt : Real.sqrt 34 < 6 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt_gt : 5 < Real.sqrt 34 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h1_sub_α : 0 < 1 - α := by
    dsimp only [α]
    linarith
  have hα_quad : (1 - α) * (6 - α) = 9 / 4 := by
    have hsq : Real.sqrt 34 ^ 2 = 34 := Real.sq_sqrt (by norm_num)
    dsimp only [α]
    linear_combination (1 / 4 : ℝ) * hsq
  have hα_le_3 : α ≤ 3 := by
    dsimp only [α]
    linarith
  rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, ex1A, ex1V, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, sq_abs]
  set h₀ : ℝ := x 0 - y 0
  set h₁ : ℝ := x 1 - y 1
  set h₂ : ℝ := x 2 - y 2
  have hcomb :
      (1 - α) * h₀ ^ 2 - 3 * h₀ * h₁ + (6 - α) * h₁ ^ 2 =
        ((1 - α) * h₀ - (3 / 2 : ℝ) * h₁) ^ 2 / (1 - α) := by
    field_simp [h1_sub_α.ne']
    nlinarith [hα_quad]
  have hsq_nn : 0 ≤ ((1 - α) * h₀ - (3 / 2 : ℝ) * h₁) ^ 2 / (1 - α) :=
    div_nonneg (sq_nonneg _) h1_sub_α.le
  nlinarith [sq_nonneg h₂, mul_nonneg (sub_nonneg.mpr hα_le_3) (sq_nonneg h₂)]

/-- The affine operator `ex1A` is `3.71`-Lipschitz continuous. -/
theorem ex1_lipschitz_A :
    ∀ x y : EuclideanSpace ℝ (Fin 3), ‖ex1A x - ex1A y‖ ≤ (371 / 100 : ℝ) * ‖x - y‖ := by
  intro x y
  have hsq : ‖ex1A x - ex1A y‖ ^ 2 ≤ ((371 / 100 : ℝ) * ‖x - y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, ex1A, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    set h₀ : ℝ := x 0 - y 0
    set h₁ : ℝ := x 1 - y 1
    set h₂ : ℝ := x 2 - y 2
    nlinarith [sq_nonneg (127641 * h₀ + 30000 * h₁), sq_nonneg h₁, sq_nonneg h₂]
  nlinarith [norm_nonneg (ex1A x - ex1A y), norm_nonneg (x - y)]

/-- For every `γ > 0`, `ran(γ ex1B + ex1V) = Set.univ`. -/
theorem ex1_operatorRange_eq_univ {γ : ℝ} (hγ : 0 < γ) :
    operatorRange (opAdd (opSmul γ ex1B) (ofFun ex1V)) = Set.univ := by
  ext w
  simp only [mem_operatorRange_iff, mem_opAdd_iff, mem_opSmul_iff, mem_ofFun_iff, mem_univ,
    iff_true]
  let x : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![max 0 (w 0), max 0 (w 1 / 3), max 0 (w 2 / 3)]
  let b : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![min 0 (w 0) / γ, min 0 (w 1) / γ, min 0 (w 2) / γ]
  refine ⟨x, γ • b, ⟨b, ?_, rfl⟩, ex1V x, rfl, ?_⟩
  · rw [ex1B, mem_convexNormalCone_nonnegOrthant3_iff]
    intro i
    fin_cases i
    · refine ⟨le_max_left _ _, div_nonpos_of_nonpos_of_nonneg (min_le_left _ _) hγ.le, fun h ↦ ?_⟩
      have hw0 : 0 < w 0 := by simpa [x] using h
      simp [b, min_eq_left hw0.le]
    · refine ⟨le_max_left _ _, div_nonpos_of_nonpos_of_nonneg (min_le_left _ _) hγ.le, fun h ↦ ?_⟩
      have hw1 : 0 < w 1 := by
        have : 0 < max 0 (w 1 / 3) := by simpa [x] using h
        rcases lt_max_iff.mp this with h0 | h1
        · exact absurd h0 (lt_irrefl _)
        · linarith
      simp [b, min_eq_left hw1.le]
    · refine ⟨le_max_left _ _, div_nonpos_of_nonpos_of_nonneg (min_le_left _ _) hγ.le, fun h ↦ ?_⟩
      have hw2 : 0 < w 2 := by
        have : 0 < max 0 (w 2 / 3) := by simpa [x] using h
        rcases lt_max_iff.mp this with h0 | h2
        · exact absurd h0 (lt_irrefl _)
        · linarith
      simp [b, min_eq_left hw2.le]
  · ext i
    fin_cases i
    · change γ * (min 0 (w 0) / γ) + max 0 (w 0) = w 0
      rw [mul_div_cancel₀ _ hγ.ne']
      linarith [min_add_max 0 (w 0)]
    · change γ * (min 0 (w 1) / γ) + 3 * max 0 (w 1 / 3) = w 1
      rw [mul_div_cancel₀ _ hγ.ne']
      rcases le_total 0 (w 1) with h1 | h1
      · rw [min_eq_left h1, max_eq_right (by linarith)]
        ring
      · rw [min_eq_right h1, max_eq_left (by linarith)]
        ring
    · change γ * (min 0 (w 2) / γ) + 3 * max 0 (w 2 / 3) = w 2
      rw [mul_div_cancel₀ _ hγ.ne']
      rcases le_total 0 (w 2) with h2 | h2
      · rw [min_eq_left h2, max_eq_right (by linarith)]
        ring
      · rw [min_eq_right h2, max_eq_left (by linarith)]
        ring

/-- The unique solution of `0 ∈ ex1A x + ex1B x` is `ex1Sol = (1, 0, 1)`. -/
theorem ex1_zeroSet_eq : zeroSet (opAdd (ofFun ex1A) ex1B) = {ex1Sol} := by
  have hmem : ex1Sol ∈ zeroSet (opAdd (ofFun ex1A) ex1B) := by
    simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff]
    refine ⟨ex1A ex1Sol, rfl, -ex1A ex1Sol, ?_, add_neg_cancel _⟩
    rw [ex1B, mem_convexNormalCone_nonnegOrthant3_iff]
    intro i
    fin_cases i <;> simp [ex1A, ex1Sol]
  have hα : 0 < (7 - Real.sqrt 34) / 2 := by
    have hsqrt_lt : Real.sqrt 34 < 6 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hsub := subsingleton_zeroSet_of_isPairStronglyMonotone hα
    ex1_isPairStronglyMonotone_A ex1_isSetPairMonotone_B
  ext x
  exact ⟨fun hx ↦ hsub hx hmem, fun hx ↦ hx ▸ hmem⟩

/-- Every generalized forward–backward sequence `x` (`IsAlgOneSeq ex1A ex1V ex1B (3 / 50) x`)
with step `γ = 0.06` converges strongly and R-linearly to `ex1Sol = (1, 0, 1)`. -/
theorem ex1_algOne_converges {x : ℕ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsAlgOneSeq ex1A ex1V ex1B (3 / 50 : ℝ) x) :
    Tendsto x atTop (𝓝 ex1Sol) ∧
      ∃ C ≥ (0 : ℝ), ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖x k - ex1Sol‖ ≤ C * q ^ k := by
  have hsqrt_lt : Real.sqrt 34 < 5832 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hα : 0 < (7 - Real.sqrt 34) / 2 := by linarith
  have hγ_lt : (3 / 50 : ℝ) < 2 * ((7 - Real.sqrt 34) / 2) / (371 / 100 : ℝ) ^ 2 := by
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  have hS : (zeroSet (opAdd (ofFun ex1A) ex1B)).Nonempty := by
    rw [ex1_zeroSet_eq]
    exact singleton_nonempty ex1Sol
  have h1 := algOne_tendsto_of_isPairStronglyMonotone hS hα (by norm_num) (by norm_num) hγ_lt
    ex1_isPairStronglyMonotone_A ex1_lipschitz_A ex1_isSetPairMonotone_B
    (ex1_operatorRange_eq_univ (by norm_num)) hx
  have h2 := algOne_convergesRLinearly_of_isPairStronglyMonotone hS hα (by norm_num) (by norm_num)
    hγ_lt ex1_isPairStronglyMonotone_A ex1_lipschitz_A ex1_isSetPairMonotone_B
    ex1_v_bijective_and_lipschitz.2.1 ex1_v_bijective_and_lipschitz.2.2
    (ex1_operatorRange_eq_univ (by norm_num)) hx
  obtain ⟨y₁, ⟨hy₁_mem, hy₁_lim⟩, -⟩ := h1
  obtain ⟨y₂, ⟨hy₂_mem, C, hC, q, hq, hdecay⟩, -⟩ := h2
  rw [ex1_zeroSet_eq, mem_singleton_iff] at hy₁_mem hy₂_mem
  subst hy₁_mem hy₂_mem
  exact ⟨hy₁_lim, C, hC, q, hq, hdecay⟩

end ExampleOne

section ExampleTwo

/-- Single-valued affine operator `ex2A x = Q₂ x + b₂` on `EuclideanSpace ℝ (Fin 3)` with
`Q₂ = [[1, -3, 0], [0, 2, 0], [0, 0, 0]]` and `b₂ = (-1, 1, 0)`. -/
noncomputable def ex2A (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0 - 3 * x 1 - 1, 2 * x 1 + 1, 0]

/-- Set-valued operator `ex2B x = N_{ℝ_+}(x₀) × N_{ℝ_+}(x₁) × {N_{ℝ_+}(x₂) + x₂ + 2 x₀ - 3 x₁}`
on `EuclideanSpace ℝ (Fin 3)`. -/
def ex2B (x : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | u 0 ∈ VariationalAnalysis.convexNormalCone (Set.Ici (0 : ℝ)) (x 0) ∧
    u 1 ∈ VariationalAnalysis.convexNormalCone (Set.Ici (0 : ℝ)) (x 1) ∧
    ∃ r ∈ VariationalAnalysis.convexNormalCone (Set.Ici (0 : ℝ)) (x 2),
      u 2 = r + x 2 + 2 * x 0 - 3 * x 1}

/-- Singular linear auxiliary map `ex2V x = (x₀, 3 x₁, 0)` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def ex2V : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![x 0, 3 * x 1, 0]
  map_add' x y := by
    ext i
    fin_cases i
    · simp
    · simp; ring
    · simp
  map_smul' c x := by
    ext i
    fin_cases i
    · simp
    · simp; ring
    · simp

/-- Unique solution `ex2Sol = (1, 0, 0)` of `0 ∈ ex2A x + ex2B x`. -/
noncomputable def ex2Sol : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, 0]

/-- The affine operator `ex2A` is not monotone. -/
theorem ex2_not_isMonotoneOperator_A : ¬ IsMonotoneOperator ex2A := by
  intro hmono
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 2, 0]
  have h0 := hmono x 0
  rw [PiLp.inner_apply] at h0
  simp only [Fin.sum_univ_three, ex2A, PiLp.sub_apply, sub_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial, x] at h0
  norm_num at h0

/-- The set-valued operator `ex2B` is not set-valued monotone. -/
theorem ex2_not_isSetMonotone_B : ¬ IsSetMonotone ex2B := by
  intro hmono
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 2]
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hu : u ∈ ex2B x := by
    refine ⟨?_, ?_, 0, ?_, ?_⟩
    · exact mem_convexNormalCone_Ici_iff.mpr ⟨by simp [x], le_rfl, fun _ ↦ by simp [u]⟩
    · exact mem_convexNormalCone_Ici_iff.mpr ⟨by simp [x], le_rfl, fun _ ↦ by simp [u]⟩
    · exact mem_convexNormalCone_Ici_iff.mpr ⟨by simp [x], le_rfl, fun _ ↦ rfl⟩
    · simp [x, u]
  have hw : w ∈ ex2B y := by
    refine ⟨?_, ?_, 0, ?_, ?_⟩
    · exact mem_convexNormalCone_Ici_iff.mpr ⟨by simp [y], le_rfl, fun _ ↦ by simp [w]⟩
    · exact mem_convexNormalCone_Ici_iff.mpr ⟨by simp [y], le_rfl, fun _ ↦ by simp [w]⟩
    · exact mem_convexNormalCone_Ici_iff.mpr ⟨by simp [y], le_rfl, fun _ ↦ rfl⟩
    · simp [y, w]
  have h0 := hmono hu hw
  rw [PiLp.inner_apply] at h0
  simp only [Fin.sum_univ_three, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, x, y, u, w,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
  norm_num at h0

/-- The pair `(ex2A, ex2V)` is monotone. -/
theorem ex2_isPairMonotone_A : IsPairMonotone ex2A ex2V := by
  intro x y
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, ex2A, ex2V, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
  nlinarith [sq_nonneg ((x 0 - y 0) - (3 / 2 : ℝ) * (x 1 - y 1)), sq_nonneg (x 1 - y 1)]

/-- The pair `(ex2B, ex2V)` is monotone. -/
theorem ex2_isSetPairMonotone_B : IsSetPairMonotone ex2B (ofFun ex2V) := by
  rw [isSetPairMonotone_ofFun_right_iff]
  rintro x y u w ⟨hu0, hu1, -⟩ ⟨hw0, hw1, -⟩
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, ex2V, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
  have h0 := normalCone_Ici_pair_prod_nonneg hu0 hw0
  have h1 := normalCone_Ici_pair_prod_nonneg hu1 hw1
  nlinarith

/-- Both `ex2A` and `ex2V` have range `{w | w 2 = 0}`. -/
theorem ex2_range_eq :
    Set.range ex2A = Set.range ex2V ∧ Set.range ex2V = {w | w 2 = 0} := by
  have hv_eq : Set.range ex2V = {w | w 2 = 0} := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      simp [ex2V]
    · intro hw2
      refine ⟨WithLp.toLp 2 ![w 0, w 1 / 3, 0], ?_⟩
      ext i
      fin_cases i
      · simp [ex2V]
      · simp [ex2V]; ring
      · exact hw2.symm
  have hA_eq : Set.range ex2A = Set.range ex2V := by
    ext w
    simp only [mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨WithLp.toLp 2 ![x 0 - 3 * x 1 - 1, (2 * x 1 + 1) / 3, 0], ?_⟩
      ext i
      fin_cases i
      · simp [ex2A, ex2V]
      · simp [ex2A, ex2V]; ring
      · simp [ex2A, ex2V]
    · rintro ⟨x, rfl⟩
      refine ⟨WithLp.toLp 2 ![x 0 + 9 / 2 * x 1 - 1 / 2, (3 * x 1 - 1) / 2, 0], ?_⟩
      ext i
      fin_cases i
      · simp [ex2A, ex2V]; ring
      · simp [ex2A, ex2V]; ring
      · simp [ex2A, ex2V]
  exact ⟨hA_eq, hv_eq⟩

/-- For every `γ > 0`, `ran(γ ex2B + ex2V) = Set.univ`. -/
theorem ex2_operatorRange_eq_univ {γ : ℝ} (hγ : 0 < γ) :
    operatorRange (opAdd (opSmul γ ex2B) (ofFun ex2V)) = Set.univ := by
  ext w
  simp only [mem_operatorRange_iff, mem_opAdd_iff, mem_opSmul_iff, mem_ofFun_iff, mem_univ,
    iff_true]
  let x₀ : ℝ := max 0 (w 0)
  let x₁ : ℝ := max 0 (w 1 / 3)
  let b₀ : ℝ := min 0 (w 0) / γ
  let b₁ : ℝ := min 0 (w 1) / γ
  let t : ℝ := w 2 - γ * (2 * x₀ - 3 * x₁)
  let x₂ : ℝ := max 0 (t / γ)
  let r₂ : ℝ := min 0 (t / γ)
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₀, x₁, x₂]
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![b₀, b₁, r₂ + x₂ + 2 * x₀ - 3 * x₁]
  refine ⟨x, γ • b, ⟨b, ?_, rfl⟩, ex2V x, rfl, ?_⟩
  · refine ⟨?_, ?_, r₂, ?_, ?_⟩
    · refine mem_convexNormalCone_Ici_iff.mpr
        ⟨le_max_left _ _, div_nonpos_of_nonpos_of_nonneg (min_le_left _ _) hγ.le, fun h ↦ ?_⟩
      have hw0 : 0 < w 0 := by simpa [x, x₀] using h
      simp [b, b₀, min_eq_left hw0.le]
    · refine mem_convexNormalCone_Ici_iff.mpr
        ⟨le_max_left _ _, div_nonpos_of_nonpos_of_nonneg (min_le_left _ _) hγ.le, fun h ↦ ?_⟩
      have hw1 : 0 < w 1 := by
        have : 0 < max 0 (w 1 / 3) := by simpa [x, x₁] using h
        rcases lt_max_iff.mp this with h0 | h1
        · exact absurd h0 (lt_irrefl _)
        · linarith
      simp [b, b₁, min_eq_left hw1.le]
    · refine mem_convexNormalCone_Ici_iff.mpr
        ⟨le_max_left _ _, min_le_left _ _, fun h ↦ ?_⟩
      have ht : 0 < t / γ := by
        have : 0 < max 0 (t / γ) := by simpa [x, x₂] using h
        rcases lt_max_iff.mp this with h0 | h2
        · exact absurd h0 (lt_irrefl _)
        · exact h2
      simp [r₂, min_eq_left ht.le]
    · simp [b, x]
  · ext i
    fin_cases i
    · change γ * (min 0 (w 0) / γ) + max 0 (w 0) = w 0
      rw [mul_div_cancel₀ _ hγ.ne']
      linarith [min_add_max 0 (w 0)]
    · change γ * (min 0 (w 1) / γ) + 3 * max 0 (w 1 / 3) = w 1
      rw [mul_div_cancel₀ _ hγ.ne']
      rcases le_total 0 (w 1) with h1 | h1
      · rw [min_eq_left h1, max_eq_right (by linarith)]
        ring
      · rw [min_eq_right h1, max_eq_left (by linarith)]
        ring
    · change γ * (r₂ + x₂ + 2 * x₀ - 3 * x₁) + 0 = w 2
      have hrt : r₂ + x₂ = t / γ := by
        dsimp only [r₂, x₂]
        linarith [min_add_max 0 (t / γ)]
      calc γ * (r₂ + x₂ + 2 * x₀ - 3 * x₁) + 0
          = γ * (r₂ + x₂) + γ * (2 * x₀ - 3 * x₁) := by ring
        _ = γ * (t / γ) + γ * (2 * x₀ - 3 * x₁) := by rw [hrt]
        _ = t + γ * (2 * x₀ - 3 * x₁) := by rw [mul_div_cancel₀ _ hγ.ne']
        _ = w 2 := by dsimp only [t]; ring

/-- The pair `(ex2A, ex2V)` is `(3 / 2)`-Lipschitz continuous. -/
theorem ex2_isPairLipschitz_A : IsPairLipschitz (3 / 2 : ℝ) ex2A ex2V := by
  intro x y
  have hsq : ‖ex2A x - ex2A y‖ ^ 2 ≤ ((3 / 2 : ℝ) * ‖ex2V x - ex2V y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, ex2A, ex2V, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    set u₀ : ℝ := x 0 - y 0
    set u₁ : ℝ := 3 * x 1 - 3 * y 1
    have hdiff : x 1 - y 1 = u₁ / 3 := by dsimp only [u₁]; ring
    rw [show x 0 - 3 * x 1 - 1 - (y 0 - 3 * y 1 - 1) = u₀ - u₁ by dsimp only [u₀, u₁]; ring,
      show 2 * x 1 + 1 - (2 * y 1 + 1) = (2 / 3 : ℝ) * u₁ by dsimp only [u₁]; ring]
    nlinarith [sq_nonneg (u₀ + (4 / 5 : ℝ) * u₁), sq_nonneg u₁]
  nlinarith [norm_nonneg (ex2A x - ex2A y), norm_nonneg (ex2V x - ex2V y)]

/-- The graph of `ex2A + ex2B` is sequentially weak-to-strong closed. -/
theorem ex2_isSeqWeakToStrongClosed :
    IsSeqWeakToStrongClosed (opAdd (ofFun ex2A) ex2B) := by
  intro x u x₀ u₀ hmem hx hu
  have hx_strong : Tendsto x atTop (𝓝 x₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hcoord : ∀ i : Fin 3, Tendsto (fun k ↦ x k i - x₀ i) atTop (𝓝 0) := by
      intro i
      let e_i : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j ↦ if j = i then 1 else 0
      have hweak := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx) (innerSL ℝ e_i)
      have hev : ∀ k : ℕ, innerSL ℝ e_i (x k) = x k i := fun k ↦ by
        rw [innerSL_apply_apply, PiLp.inner_apply, Finset.sum_eq_single i]
        · simp [e_i]
        · intro j _ hj
          simp [e_i, hj]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      have hev0 : innerSL ℝ e_i x₀ = x₀ i := by
        rw [innerSL_apply_apply, PiLp.inner_apply, Finset.sum_eq_single i]
        · simp [e_i]
        · intro j _ hj
          simp [e_i, hj]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      simpa only [hev, hev0, sub_self] using hweak.sub_const (x₀ i)
    have hsq : Tendsto (fun k ↦ ‖x k - x₀‖ ^ 2) atTop (𝓝 0) := by
      have hsum :
          Tendsto (fun k ↦ (x k 0 - x₀ 0) ^ 2 + ((x k 1 - x₀ 1) ^ 2 + (x k 2 - x₀ 2) ^ 2))
            atTop (𝓝 0) := by
        simpa using ((hcoord 0).pow 2).add (((hcoord 1).pow 2).add ((hcoord 2).pow 2))
      refine hsum.congr fun k ↦ ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      ring
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hA_cont : Continuous ex2A := by
    have h0 : Continuous fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0 - 3 * z 1 - 1 :=
      (((PiLp.continuous_apply 2 _ 0).sub (continuous_const.mul (PiLp.continuous_apply 2 _ 1))).sub
        continuous_const)
    have h1 : Continuous fun z : EuclideanSpace ℝ (Fin 3) ↦ 2 * z 1 + 1 :=
      (continuous_const.mul (PiLp.continuous_apply 2 _ 1)).add continuous_const
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact h0
    · exact h1
    · exact continuous_const
  have hB_mem : ∀ k : ℕ, u k - ex2A (x k) ∈ ex2B (x k) := fun k ↦ by
    rcases mem_opAdd_iff.mp (hmem k) with ⟨_, hA, b, hb, hsum⟩
    rw [mem_ofFun_iff] at hA
    subst hA
    simpa [← hsum] using hb
  have hB_lim : Tendsto (fun k ↦ u k - ex2A (x k)) atTop (𝓝 (u₀ - ex2A x₀)) :=
    hu.sub ((hA_cont.tendsto x₀).comp hx_strong)
  have hIci_closed : IsClosed (Set.Ici (0 : ℝ)) := isClosed_Ici
  have h0_lim : Tendsto (fun k ↦ (u k - ex2A (x k)) 0) atTop (𝓝 ((u₀ - ex2A x₀) 0)) :=
    (PiLp.continuous_apply 2 _ 0).tendsto _ |>.comp hB_lim
  have h1_lim : Tendsto (fun k ↦ (u k - ex2A (x k)) 1) atTop (𝓝 ((u₀ - ex2A x₀) 1)) :=
    (PiLp.continuous_apply 2 _ 1).tendsto _ |>.comp hB_lim
  have h2_lim : Tendsto (fun k ↦ (u k - ex2A (x k)) 2) atTop (𝓝 ((u₀ - ex2A x₀) 2)) :=
    (PiLp.continuous_apply 2 _ 2).tendsto _ |>.comp hB_lim
  have hx0_lim : Tendsto (fun k ↦ x k 0) atTop (𝓝 (x₀ 0)) :=
    (PiLp.continuous_apply 2 _ 0).tendsto _ |>.comp hx_strong
  have hx1_lim : Tendsto (fun k ↦ x k 1) atTop (𝓝 (x₀ 1)) :=
    (PiLp.continuous_apply 2 _ 1).tendsto _ |>.comp hx_strong
  have hx2_lim : Tendsto (fun k ↦ x k 2) atTop (𝓝 (x₀ 2)) :=
    (PiLp.continuous_apply 2 _ 2).tendsto _ |>.comp hx_strong
  have hm0 : (u₀ - ex2A x₀) 0 ∈ VariationalAnalysis.convexNormalCone (Set.Ici (0 : ℝ)) (x₀ 0) :=
    VariationalAnalysis.convexNormalCone_closed_graph hIci_closed hx0_lim h0_lim
      (Eventually.of_forall fun k ↦ (hB_mem k).1)
  have hm1 : (u₀ - ex2A x₀) 1 ∈ VariationalAnalysis.convexNormalCone (Set.Ici (0 : ℝ)) (x₀ 1) :=
    VariationalAnalysis.convexNormalCone_closed_graph hIci_closed hx1_lim h1_lim
      (Eventually.of_forall fun k ↦ (hB_mem k).2.1)
  have hr_lim :
      Tendsto (fun k ↦ (u k - ex2A (x k)) 2 - x k 2 - 2 * x k 0 + 3 * x k 1) atTop
        (𝓝 ((u₀ - ex2A x₀) 2 - x₀ 2 - 2 * x₀ 0 + 3 * x₀ 1)) :=
    (((h2_lim.sub hx2_lim).sub (hx0_lim.const_mul 2)).add (hx1_lim.const_mul 3))
  have hr_mem : ∀ k : ℕ,
      (u k - ex2A (x k)) 2 - x k 2 - 2 * x k 0 + 3 * x k 1 ∈
        VariationalAnalysis.convexNormalCone (Set.Ici (0 : ℝ)) (x k 2) := fun k ↦ by
    obtain ⟨r, hr, heq⟩ := (hB_mem k).2.2
    convert hr using 1
    linarith
  have hm2 : (u₀ - ex2A x₀) 2 - x₀ 2 - 2 * x₀ 0 + 3 * x₀ 1 ∈
      VariationalAnalysis.convexNormalCone (Set.Ici (0 : ℝ)) (x₀ 2) :=
    VariationalAnalysis.convexNormalCone_closed_graph hIci_closed hx2_lim hr_lim
      (Eventually.of_forall hr_mem)
  refine mem_opAdd_iff.mpr ⟨ex2A x₀, rfl, u₀ - ex2A x₀, ⟨hm0, hm1, _, hm2, by ring⟩, ?_⟩
  abel

private lemma ex2_inv_eq_of_mem_closedBall {y x : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2))
    (hx : x ∈ opInv (opAdd (ofFun ex2A) ex2B) y) :
    x = WithLp.toLp 2 ![1 + y 0, 0, 0] := by
  have hy_norm : ‖y‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hy_coord : ∀ i : Fin 3, |y i| ≤ 1 / 2 := fun i ↦
    (PiLp.norm_apply_le y i).trans hy_norm
  have hy0_abs := abs_le.mp (hy_coord 0)
  have hy1_abs := abs_le.mp (hy_coord 1)
  have hy2_abs := abs_le.mp (hy_coord 2)
  rcases mem_opAdd_iff.mp (mem_opInv_iff.mp hx) with ⟨_, hA, b, ⟨hb0, hb1, r₂, hb2, hr₂⟩, hsum⟩
  rw [mem_ofFun_iff] at hA
  subst hA
  rcases mem_convexNormalCone_Ici_iff.mp hb0 with ⟨hx0_nn, hb0_le, hb0_comp⟩
  rcases mem_convexNormalCone_Ici_iff.mp hb1 with ⟨hx1_nn, hb1_le, hb1_comp⟩
  rcases mem_convexNormalCone_Ici_iff.mp hb2 with ⟨hx2_nn, hr2_le, hr2_comp⟩
  have hsum0 : (ex2A x) 0 + b 0 = y 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hsum
  have hsum1 : (ex2A x) 1 + b 1 = y 1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hsum
  have hsum2 : (ex2A x) 2 + b 2 = y 2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hsum
  simp only [ex2A, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsum0 hsum1 hsum2
  have hx1_eq : x 1 = 0 := by
    by_contra hne
    have hpos : 0 < x 1 := lt_of_le_of_ne hx1_nn (Ne.symm hne)
    rw [hb1_comp hpos] at hsum1
    linarith
  have hx0_pos : 0 < x 0 := by
    by_contra hle
    have hx0_zero : x 0 = 0 := le_antisymm (not_lt.mp hle) hx0_nn
    rw [hx0_zero, hx1_eq] at hsum0
    linarith
  have hx0_eq : x 0 = 1 + y 0 := by
    rw [hb0_comp hx0_pos, hx1_eq] at hsum0
    linarith
  have hx2_eq : x 2 = 0 := by
    by_contra hne
    have hpos : 0 < x 2 := lt_of_le_of_ne hx2_nn (Ne.symm hne)
    rw [hr2_comp hpos] at hr₂
    rw [hr₂, hx0_eq, hx1_eq] at hsum2
    linarith
  ext i
  fin_cases i <;> simp [hx0_eq, hx1_eq, hx2_eq]

/-- The zero set of `ex2A + ex2B` is `{ex2Sol}` with `ex2Sol = (1, 0, 0)`. -/
theorem ex2_zeroSet_eq : zeroSet (opAdd (ofFun ex2A) ex2B) = {ex2Sol} := by
  have hmem : ex2Sol ∈ zeroSet (opAdd (ofFun ex2A) ex2B) := by
    refine mem_zeroSet_iff.mpr (mem_opAdd_iff.mpr ⟨ex2A ex2Sol, rfl, -ex2A ex2Sol, ?_,
      add_neg_cancel _⟩)
    refine ⟨?_, ?_, -2, ?_, ?_⟩
    · exact mem_convexNormalCone_Ici_iff.mpr ⟨by simp [ex2Sol], by simp [ex2A, ex2Sol],
        fun _ ↦ by simp [ex2A, ex2Sol]⟩
    · exact mem_convexNormalCone_Ici_iff.mpr ⟨by simp [ex2Sol], by simp [ex2A, ex2Sol],
        fun h ↦ by simp [ex2Sol] at h⟩
    · exact mem_convexNormalCone_Ici_iff.mpr ⟨by simp [ex2Sol], by norm_num,
        fun h ↦ by simp [ex2Sol] at h⟩
    · simp [ex2A, ex2Sol]
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hmem⟩
  have hx_inv : x ∈ opInv (opAdd (ofFun ex2A) ex2B) 0 := mem_opInv_iff.mpr hx
  have heq := ex2_inv_eq_of_mem_closedBall
    (by simp [Metric.mem_closedBall, dist_self] : (0 : EuclideanSpace ℝ (Fin 3)) ∈
      Metric.closedBall 0 (1 / 2)) hx_inv
  simpa [ex2Sol] using heq

/-- The inverse `(ex2A + ex2B)⁻¹` is $R$-continuous at `0` with radius `1 / 2` and Lipschitz
modulus `1`. -/
theorem ex2_isRContinuousAt_inv_zero :
    IsRContinuousAt (opInv (opAdd (ofFun ex2A) ex2B)) 0 := by
  have hdom : (0 : EuclideanSpace ℝ (Fin 3)) ∈
      effectiveDomain (opInv (opAdd (ofFun ex2A) ex2B)) := by
    change (zeroSet (opAdd (ofFun ex2A) ex2B)).Nonempty
    rw [ex2_zeroSet_eq]
    exact singleton_nonempty ex2Sol
  refine ⟨hdom, 1 / 2, by norm_num, fun r ↦ max r 0, ?_, by simp, ?_, ?_⟩
  · exact (monotone_id.max monotone_const).monotoneOn _
  · exact (tendsto_id.max tendsto_const_nhds).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp)
  · intro y hy x hx
    refine ⟨ex2Sol, ?_, ?_⟩
    · change ex2Sol ∈ zeroSet (opAdd (ofFun ex2A) ex2B)
      rw [ex2_zeroSet_eq]
      rfl
    · rw [ex2_inv_eq_of_mem_closedBall hy hx]
      have hdiff_norm :
          ‖(WithLp.toLp 2 ![1 + y 0, 0, 0] : EuclideanSpace ℝ (Fin 3)) - ex2Sol‖ = |y 0| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp [ex2Sol, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      rw [hdiff_norm, sub_zero]
      exact (PiLp.norm_apply_le y 0).trans (le_max_left _ _)

/-- Every generalized Tseng splitting sequence `(x, y)` (`IsAlgTwoSeq ex2A ex2V ex2B γ x y`)
with `0 < γ < 2 / 3` satisfies `‖ex2V (y k) - ex2V (x k)‖ → 0` and
`Metric.infDist (y k) {ex2Sol} → 0`. -/
theorem ex2_algTwo_converges {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < 2 / 3)
    {x y : ℕ → EuclideanSpace ℝ (Fin 3)} (hseq : IsAlgTwoSeq ex2A ex2V ex2B γ x y) :
    Tendsto (fun k ↦ ‖ex2V (y k) - ex2V (x k)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ Metric.infDist (y k) {ex2Sol}) atTop (𝓝 0) := by
  have hS : (zeroSet (opAdd (ofFun ex2A) ex2B)).Nonempty := by
    rw [ex2_zeroSet_eq]
    exact singleton_nonempty ex2Sol
  have hγ_lt_L : γ < 1 / (3 / 2 : ℝ) := by linarith
  have h1 := (algTwo_tendsto_sub_v_zero hS (by norm_num) hγ_pos hγ_lt_L ex2_isPairMonotone_A
    ex2_isSetPairMonotone_B ex2_isPairLipschitz_A hseq).1
  have h3 := algTwo_tendsto_infDist_zero (by norm_num) hγ_pos hγ_lt_L ex2_isPairMonotone_A
    ex2_isSetPairMonotone_B ex2_isPairLipschitz_A ex2_isRContinuousAt_inv_zero hseq
  rw [ex2_zeroSet_eq] at h3
  exact ⟨h1, h3⟩

end ExampleTwo

section JointWitnesses

private noncomputable def witnessMapA (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 - 3 * x 1, 2 * x 1]

private noncomputable def witnessLinV :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 0, 3 * x 1]
  map_add' x y := by
    ext i
    fin_cases i
    · simp
    · simp; ring
  map_smul' c x := by
    ext i
    fin_cases i
    · simp
    · simp; ring

private lemma witnessMapA_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪witnessMapA x - witnessMapA y, witnessLinV x - witnessLinV y⟫_ℝ =
      (x 0 - y 0) ^ 2 - 3 * (x 0 - y 0) * (x 1 - y 1) + 6 * (x 1 - y 1) ^ 2 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, witnessMapA, witnessLinV, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  ring

private lemma witness_not_monotone : ¬ IsMonotoneOperator witnessMapA := by
  intro hmono
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 2]
  have h0 := hmono e 0
  rw [PiLp.inner_apply] at h0
  simp only [Fin.sum_univ_two, witnessMapA, PiLp.sub_apply, sub_zero, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, e] at h0
  norm_num at h0

/-- Joint witness on `EuclideanSpace ℝ (Fin 2)` with a non-monotone operator `B`
(`¬ IsSetMonotone B`), an `IsAlgOneSeq` sequence `(x k)`, a solution `x_star ∈ zer(A + B)`,
and Q-linear convergence of `(v (x k))` to `v x_star` under `(B, v)` strong monotonicity. -/
theorem jointWitness_thm2 :
    ∃ (A v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (x_star : EuclideanSpace ℝ (Fin 2)),
      ¬ IsSetMonotone B ∧ IsAlgOneSeq A v B (1 / 20 : ℝ) x ∧
        x_star ∈ zeroSet (opAdd (ofFun A) B) ∧
        Optimization.ConvergesQLinearlyTo (fun k ↦ v (x k)) (v x_star)
          (Real.sqrt ((1 + (1 / 20 : ℝ) ^ 2 * 1 ^ 2) /
            (1 + (1 / 2 : ℝ) * (1 / 20 : ℝ) * (3 : ℝ)⁻¹ ^ 2))) := by
  let A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ witnessLinV x - WithLp.toLp 2 ![-1, 5]
  let B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun x ↦ {witnessMapA x}
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ witnessLinV x
  let γ : ℝ := 1 / 20
  have hB_not_mono : ¬ IsSetMonotone B := by
    intro hmono
    apply witness_not_monotone
    intro x y
    rw [real_inner_comm]
    exact hmono (u := witnessMapA x) (v := witnessMapA y) rfl rfl
  have hA_mono : IsPairMonotone A v := fun x y ↦ by
    rw [show A x - A y = v x - v y by simp only [A, v]; abel]
    exact real_inner_self_nonneg
  have hB_sm : IsSetPairStronglyMonotone (1 / 2 : ℝ) B (ofFun v) := by
    rw [isSetPairStronglyMonotone_ofFun_right_iff]
    rintro x y _ _ rfl rfl
    rw [witnessMapA_inner, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ((x 0 - y 0) - 3 * (x 1 - y 1)), sq_nonneg (x 1 - y 1)]
  have hA_lip : IsPairLipschitz (1 : ℝ) A v := fun x y ↦ by
    rw [show A x - A y = v x - v y by simp only [A, v]; abel, one_mul]
  have hv_lip : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖v x - v y‖ ≤ 3 * ‖x - y‖ := fun x y ↦ by
    have hsq : ‖v x - v y‖ ^ 2 ≤ (3 * ‖x - y‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, v, witnessLinV, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    nlinarith [norm_nonneg (v x - v y), norm_nonneg (x - y)]
  have hran : operatorRange (opAdd (opSmul γ B) (ofFun v)) = Set.univ := by
    ext w
    simp only [mem_operatorRange_iff, mem_opAdd_iff, mem_opSmul_iff, mem_ofFun_iff, mem_univ,
      iff_true]
    let x₁ : ℝ := w 1 / (3 + 2 * γ)
    let x₀ : ℝ := (w 0 + 3 * γ * x₁) / (1 + γ)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, x₁]
    refine ⟨x, γ • witnessMapA x, ⟨witnessMapA x, rfl, rfl⟩, v x, rfl, ?_⟩
    ext i
    fin_cases i
    · change γ * (x₀ - 3 * x₁) + x₀ = w 0
      dsimp only [x₀]
      have hden : 1 + γ ≠ 0 := by dsimp only [γ]; norm_num
      field_simp [hden]
      ring
    · change γ * (2 * x₁) + 3 * x₁ = w 1
      dsimp only [x₁]
      have hden : 3 + 2 * γ ≠ 0 := by dsimp only [γ]; norm_num
      field_simp [hden]
      ring
  let x_sol : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hx_sol : x_sol ∈ zeroSet (opAdd (ofFun A) B) := by
    refine mem_zeroSet_iff.mpr (mem_opAdd_iff.mpr ⟨A x_sol, rfl, witnessMapA x_sol, rfl, ?_⟩)
    ext i
    fin_cases i <;> (simp [A, witnessLinV, witnessMapA, x_sol]; norm_num)
  obtain ⟨x, -, hx_seq⟩ := exists_isAlgOneSeq hran (0 : EuclideanSpace ℝ (Fin 2))
  obtain ⟨x_star, ⟨hx_star, -, -, hq_lin, -⟩, -⟩ :=
    algOne_v_convergesQLinearly_of_isSetPairStronglyMonotone ⟨x_sol, hx_sol⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hA_mono hB_sm hA_lip hv_lip hran hx_seq
  exact ⟨A, v, B, x, x_star, hB_not_mono, hx_seq, hx_star, hq_lin⟩

/-- Joint witness on `EuclideanSpace ℝ (Fin 2)` with a non-monotone operator `A`
(`¬ IsMonotoneOperator A`) and an `IsAlgOneSeq` sequence `(x k)` converging both strongly and
R-linearly to `0 ∈ zer(A + B)` under pair cocoercivity. -/
theorem jointWitness_thm3 :
    ∃ (A v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      ¬ IsMonotoneOperator A ∧ IsAlgOneSeq A v B (1 / 100 : ℝ) x ∧
        Tendsto x atTop (𝓝 0) ∧
        ∃ C ≥ (0 : ℝ), ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖x k - 0‖ ≤ C * q ^ k := by
  let A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := witnessMapA
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ witnessLinV x
  let B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ {0}
  let γ : ℝ := 1 / 100
  have hA_coco : IsPairCocoercive (1 / 4 : ℝ) A v := fun x y ↦ by
    rw [witnessMapA_inner, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, A, witnessMapA, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ((x 0 - y 0) - (x 1 - y 1)), sq_nonneg (x 1 - y 1)]
  have hvA_coco : IsPairCocoercive (1 / 4 : ℝ) v A := fun x y ↦ by
    rw [real_inner_comm, witnessMapA_inner, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, v, witnessLinV, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ((x 0 - y 0) - 2 * (x 1 - y 1)), sq_nonneg (x 1 - y 1)]
  have hA_lip : IsPairLipschitz (3 : ℝ) A v := fun x y ↦ by
    have hsq : ‖A x - A y‖ ^ 2 ≤ (3 * ‖v x - v y‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, A, witnessMapA, v, witnessLinV, LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ((x 0 - y 0) + (3 / 8 : ℝ) * (x 1 - y 1)), sq_nonneg (x 1 - y 1)]
    nlinarith [norm_nonneg (A x - A y), norm_nonneg (v x - v y)]
  have hB_mono : IsSetPairMonotone B (ofFun v) := by
    rw [isSetPairMonotone_ofFun_right_iff]
    rintro x y _ _ rfl rfl
    simp
  have hv_inv : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x - y‖ ≤ 1 * ‖v x - v y‖ := fun x y ↦ by
    have hsq : ‖x - y‖ ^ 2 ≤ (1 * ‖v x - v y‖) ^ 2 := by
      rw [mul_pow, one_pow, one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, v, witnessLinV, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 1 - y 1)]
    nlinarith [norm_nonneg (x - y), norm_nonneg (v x - v y)]
  have hran : operatorRange (opAdd (opSmul γ B) (ofFun v)) = Set.univ := by
    ext w
    simp only [mem_operatorRange_iff, mem_opAdd_iff, mem_opSmul_iff, mem_ofFun_iff, mem_univ,
      iff_true]
    refine ⟨WithLp.toLp 2 ![w 0, w 1 / 3], 0, ⟨0, rfl, smul_zero γ⟩, w, ?_, zero_add _⟩
    ext i
    fin_cases i
    · simp [v, witnessLinV]
    · simp [v, witnessLinV]; ring
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ zeroSet (opAdd (ofFun A) B) := by
    refine mem_zeroSet_iff.mpr (mem_opAdd_iff.mpr ⟨0, ?_, 0, rfl, add_zero 0⟩)
    rw [mem_ofFun_iff]
    ext i
    fin_cases i <;> simp [A, witnessMapA]
  have hA_inj : Function.Injective A := fun x y hxy ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hxy
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hxy
    simp only [A, witnessMapA, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext i
    fin_cases i <;> (simp; linarith)
  let A_inv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w ↦ WithLp.toLp 2 ![w 0 + (3 / 2 : ℝ) * w 1, w 1 / 2]
  have hA_inv_eq : ∀ w : Set.range A, (Equiv.ofInjective A hA_inj).symm w = A_inv w.1 := by
    rintro ⟨_, x, rfl⟩
    have hinv : A_inv (A x) = x := by
      ext j
      fin_cases j
      · simp [A_inv, A, witnessMapA]; ring
      · simp [A_inv, A, witnessMapA]
    rw [Equiv.ofInjective_symm_apply, hinv]
  have hA_inv_cont : Continuous (Equiv.ofInjective A hA_inj).symm := by
    rw [show (⇑(Equiv.ofInjective A hA_inj).symm) = fun w : Set.range A ↦ A_inv w.1 from
      funext hA_inv_eq]
    have hcont : Continuous A_inv := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact (PiLp.continuous_apply 2 _ 0).add
          (continuous_const.mul (PiLp.continuous_apply 2 _ 1))
      · exact (PiLp.continuous_apply 2 _ 1).div_const 2
    exact hcont.comp continuous_subtype_val
  obtain ⟨x, -, hx_seq⟩ := exists_isAlgOneSeq hran (WithLp.toLp 2 ![1, 1])
  obtain ⟨y₁, ⟨hy₁_mem, hy₁_lim⟩, -⟩ :=
    algOne_tendsto_of_isPairCocoercive ⟨0, h0_mem⟩ (by norm_num) (by norm_num) (by norm_num)
      hA_coco hB_mono hA_inj hA_inv_cont hran hx_seq
  obtain ⟨y₂, ⟨hy₂_mem, C, hC, q, hq, hdecay⟩, -⟩ :=
    algOne_convergesRLinearly_of_isPairCocoercive_symm ⟨0, h0_mem⟩ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hvA_coco hA_lip hB_mono hv_inv hran hx_seq
  have hsub : (zeroSet (opAdd (ofFun A) B)).Subsingleton := fun z₁ hz₁ z₂ hz₂ ↦
    hA_inj (eq_of_mem_zeroSet_of_isPairCocoercive (by norm_num) hA_coco hB_mono hz₁ hz₂)
  have hy₁0 : y₁ = 0 := hsub hy₁_mem h0_mem
  have hy₂0 : y₂ = 0 := hsub hy₂_mem h0_mem
  refine ⟨A, v, B, x, witness_not_monotone, hx_seq, hy₁0 ▸ hy₁_lim,
    C, hC, q, hq, fun k ↦ hy₂0 ▸ hdecay k⟩

/-- Joint witness on `EuclideanSpace ℝ (Fin 2)` with a non-monotone operator `A`
(`¬ IsMonotoneOperator A`), linear `v` with Lipschitz `v⁻¹`, and an `IsAlgTwoSeq` pair `(x, y)`
such that `(x k)` converges weakly to `0 ∈ zer(A + B)`. -/
theorem jointWitness_thm4_weak :
    ∃ (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (v : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (x y : ℕ → EuclideanSpace ℝ (Fin 2)),
      ¬ IsMonotoneOperator A ∧ IsAlgTwoSeq A v B (1 / 4 : ℝ) x y ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) (x k)) atTop
          (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) 0)) := by
  let A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := witnessMapA
  let v : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := witnessLinV
  let B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ {0}
  let γ : ℝ := 1 / 4
  have hA_mono : IsPairMonotone A v := fun x y ↦ by
    rw [witnessMapA_inner]
    nlinarith [sq_nonneg ((x 0 - y 0) - 3 * (x 1 - y 1)), sq_nonneg (x 1 - y 1)]
  have hB_mono : IsSetPairMonotone B (ofFun v) := by
    rw [isSetPairMonotone_ofFun_right_iff]
    rintro x y _ _ rfl rfl
    simp
  have hA_lip : IsPairLipschitz (3 : ℝ) A v := fun x y ↦ by
    have hsq : ‖A x - A y‖ ^ 2 ≤ (3 * ‖v x - v y‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, A, witnessMapA, v, witnessLinV, LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ((x 0 - y 0) + (3 / 8 : ℝ) * (x 1 - y 1)), sq_nonneg (x 1 - y 1)]
    nlinarith [norm_nonneg (A x - A y), norm_nonneg (v x - v y)]
  have hv_surj : Set.range v = Set.univ := by
    ext w
    simp only [mem_range, mem_univ, iff_true]
    refine ⟨WithLp.toLp 2 ![w 0, w 1 / 3], ?_⟩
    ext i
    fin_cases i
    · simp [v, witnessLinV]
    · simp [v, witnessLinV]; ring
  have hA_ran : Set.range A ⊆ Set.range v := by
    rw [hv_surj]
    exact subset_univ _
  have hB_ran : Set.range v ⊆ operatorRange (opAdd (opSmul γ B) (ofFun v)) := by
    rintro w ⟨x, rfl⟩
    exact ⟨x, 0, ⟨0, rfl, smul_zero γ⟩, v x, rfl, zero_add _⟩
  have hclosed : IsSeqWeakToStrongClosed (opAdd (ofFun A) B) := by
    intro u s u₀ s₀ hmem hu hs
    have hu_strong : Tendsto u atTop (𝓝 u₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hcoord : ∀ i : Fin 2, Tendsto (fun k ↦ u k i - u₀ i) atTop (𝓝 0) := fun i ↦ by
        let e_i : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun j ↦ if j = i then 1 else 0
        have hw := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu) (innerSL ℝ e_i)
        have hev : ∀ k : ℕ, innerSL ℝ e_i (u k) = u k i := fun k ↦ by
          rw [innerSL_apply_apply, PiLp.inner_apply, Finset.sum_eq_single i]
          · simp [e_i]
          · intro j _ hj
            simp [e_i, hj]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        have hev0 : innerSL ℝ e_i u₀ = u₀ i := by
          rw [innerSL_apply_apply, PiLp.inner_apply, Finset.sum_eq_single i]
          · simp [e_i]
          · intro j _ hj
            simp [e_i, hj]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        simpa only [hev, hev0, sub_self] using hw.sub_const (u₀ i)
      have hsq : Tendsto (fun k ↦ ‖u k - u₀‖ ^ 2) atTop (𝓝 0) := by
        have hsum : Tendsto (fun k ↦ (u k 0 - u₀ 0) ^ 2 + (u k 1 - u₀ 1) ^ 2) atTop (𝓝 0) := by
          simpa using ((hcoord 0).pow 2).add ((hcoord 1).pow 2)
        refine hsum.congr fun k ↦ ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq
    have hA_cont : Continuous A := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact (PiLp.continuous_apply 2 _ 0).sub (continuous_const.mul (PiLp.continuous_apply 2 _ 1))
      · exact continuous_const.mul (PiLp.continuous_apply 2 _ 1)
    have hs_eq : ∀ k : ℕ, s k = A (u k) := fun k ↦ by
      rcases mem_opAdd_iff.mp (hmem k) with ⟨_, hA, _, rfl, hsum⟩
      rw [mem_ofFun_iff] at hA
      simpa [hA] using hsum.symm
    have hlim_A : Tendsto s atTop (𝓝 (A u₀)) :=
      ((hA_cont.tendsto u₀).comp hu_strong).congr fun k ↦ (hs_eq k).symm
    have hs₀ : s₀ = A u₀ := tendsto_nhds_unique hs hlim_A
    exact mem_opAdd_iff.mpr ⟨A u₀, rfl, 0, rfl, by rw [hs₀, add_zero]⟩
  have hv_inv : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin 2), ‖u₁ - u₂‖ ≤ 1 * ‖v u₁ - v u₂‖ :=
    fun u₁ u₂ ↦ by
      have hsq : ‖u₁ - u₂‖ ^ 2 ≤ (1 * ‖v u₁ - v u₂‖) ^ 2 := by
        rw [mul_pow, one_pow, one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, v, witnessLinV, LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (u₁ 1 - u₂ 1)]
      nlinarith [norm_nonneg (u₁ - u₂), norm_nonneg (v u₁ - v u₂)]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ zeroSet (opAdd (ofFun A) B) := by
    refine mem_zeroSet_iff.mpr (mem_opAdd_iff.mpr ⟨0, ?_, 0, rfl, add_zero 0⟩)
    rw [mem_ofFun_iff]
    ext i
    fin_cases i <;> simp [A, witnessMapA]
  obtain ⟨x, y, -, hseq⟩ := exists_isAlgTwoSeq hA_ran hB_ran (WithLp.toLp 2 ![1, 1])
  obtain ⟨x_inf, hx_inf_mem, hx_lim⟩ :=
    algTwo_tendsto_toWeakSpace ⟨0, h0_mem⟩ (by norm_num) (by norm_num) (by norm_num)
      hA_mono hB_mono hA_lip hclosed hv_inv hseq
  have hx_inf_zero : x_inf = 0 := by
    rcases mem_opAdd_iff.mp (mem_zeroSet_iff.mp hx_inf_mem) with ⟨_, hA, _, rfl, hsum⟩
    rw [mem_ofFun_iff] at hA
    rw [add_zero, hA] at hsum
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hsum
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hsum
    simp [A, witnessMapA] at h0 h1
    ext i
    fin_cases i <;> (simp; linarith)
  exact ⟨A, v, B, x, y, witness_not_monotone, hseq, hx_inf_zero ▸ hx_lim⟩

end JointWitnesses

end MonotoneOperator
