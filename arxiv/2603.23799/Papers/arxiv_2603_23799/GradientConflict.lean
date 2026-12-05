module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nickson Golooba, Woldegebriel Assefa
   Woldegerima, "Resolving gradient pathology in physics-informed epidemiological models",
   arXiv:2603.23799 (v1), https://arxiv.org/abs/2603.23799v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.Multiobjective.SteepestDescent

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gradient Conflict, Alignment Regimes, and Pareto Deadlock

This module formalizes the geometric analysis of gradient pathology from Golooba and Woldegerima,
*Resolving gradient pathology in physics-informed epidemiological models* (`arXiv:2603.23799v1`),
Section 3, over an arbitrary real inner product space `E`:

- **Pairwise cosine similarity**: `cosineSim` between two gradient vectors `g₁, g₂ : E`, together
  with symmetry, zero-vector totalization laws, positive scaling invariance, Cauchy–Schwarz bounds
  `[-1, 1]`, inner-product reconstruction, and collinear/anti-parallel characterizations.
- **Generalized multi-gradient alignment score**: `gradientAlignment` over `Fin n → E`, bounds
  `[-1, 1]` for `n > 0`, constant nonzero alignment `1`, exact reduction to `cosineSim` for
  two nonzero vectors (`gradientAlignment_two_eq_cosineSim`), and a divergence witness when one
  vector vanishes (`exists_gradientAlignment_two_ne_cosineSim_of_zero`).
- **Gradient conflict regimes**: `IsCooperative`, `IsOrthogonalRegime`, `IsConflicting`, and
  `IsCompleteConflict`, inner-product equivalences, regime trichotomy, and implication from
  complete conflict to the conflicting regime.
- **Pareto stationarity and fixed-weight deadlock**: two-objective specialization of
  `Multiobjective.IsParetoCritical` and `convexHull`, `pareto_deadlock_fixed_weight` establishing
  vanishing magnitude-balanced updates and Pareto stationarity under anti-parallel gradients,
  `paretoCritical_of_antiParallel_gradients`, and non-vacuity witnesses on
  `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- Cosine similarity: `cosineSim`, `cosineSim_def`, `cosineSim_comm`, `cosineSim_zero_left`,
  `cosineSim_zero_right`, `cosineSim_self`, `cosineSim_neg_left`, `cosineSim_neg_right`,
  `cosineSim_smul_left_pos`, `cosineSim_smul_right_pos`, `abs_cosineSim_le_one`,
  `neg_one_le_cosineSim`, `cosineSim_le_one`, `inner_eq_cosineSim_mul_norms`,
  `cosineSim_eq_neg_one_of_eq_neg_smul`, `cosineSim_eq_one_of_eq_smul`.
- Multi-gradient alignment: `gradientAlignment`, `gradientAlignment_def`,
  `neg_one_le_gradientAlignment`, `gradientAlignment_le_one`, `gradientAlignment_eq_one_of_const`,
  `gradientAlignment_two_zero_right`, `gradientAlignment_two_eq_cosineSim`,
  `exists_gradientAlignment_two_ne_cosineSim_of_zero`.
- Conflict regimes: `IsCooperative`, `IsOrthogonalRegime`, `IsConflicting`,
  `IsCompleteConflict`, `isCooperative_iff_inner_pos`, `isOrthogonalRegime_iff_inner_eq_zero`,
  `isConflicting_iff_inner_neg`, `regime_trichotomy`, `isCompleteConflict_implies_isConflicting`.
- Pareto stationarity and deadlock: `zero_mem_convexHull_pair_iff`,
  `isParetoCritical_two_iff_exists_convexComb`, `pareto_deadlock_fixed_weight`,
  `paretoCritical_of_antiParallel_gradients`, `steepestDescentDir_pair_eq_zero_of_antiParallel`,
  `exists_nontrivial_pareto_deadlock_witness`.

## Source correspondence

Anchored to `Final_work.tex` (`arXiv:2603.23799v1`), Section 3:

- Section 3.1, Eq. `\eqref{eq:cosine}`: `cosineSim` and algebraic/Cauchy–Schwarz properties.
- Section 3.1, generalized alignment score: `gradientAlignment`, bounds,
  `gradientAlignment_two_eq_cosineSim`, `exists_gradientAlignment_two_ne_cosineSim_of_zero`.
- Section 3.1, conflict regimes: `IsCooperative`, `IsOrthogonalRegime`, `IsConflicting`,
  `IsCompleteConflict`, `regime_trichotomy`, `isCompleteConflict_implies_isConflicting`.
- Section 3.2, `\label{prop:deadlock}`:
  `isParetoCritical_two_iff_exists_convexComb`, `zero_mem_convexHull_pair_iff`,
  `pareto_deadlock_fixed_weight`, `paretoCritical_of_antiParallel_gradients`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2603_23799

@[expose] public section

open scoped InnerProductSpace

/-! ### Pairwise cosine similarity -/

section CosineSimilarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pairwise cosine similarity `⟪g₁, g₂⟫_ℝ / (‖g₁‖ * ‖g₂‖)` between two vectors in a real inner
product space. Under Lean's totalized division (`x / 0 = 0`), this evaluates to `0` whenever
`g₁ = 0` or `g₂ = 0`. -/
noncomputable def cosineSim (g₁ g₂ : E) : ℝ :=
  ⟪g₁, g₂⟫_ℝ / (‖g₁‖ * ‖g₂‖)

/-- Definitional unfolding of `cosineSim`. -/
theorem cosineSim_def (g₁ g₂ : E) :
    cosineSim g₁ g₂ = ⟪g₁, g₂⟫_ℝ / (‖g₁‖ * ‖g₂‖) :=
  rfl

/-- Symmetry of pairwise cosine similarity. -/
theorem cosineSim_comm (g₁ g₂ : E) : cosineSim g₁ g₂ = cosineSim g₂ g₁ := by
  simp only [cosineSim_def, real_inner_comm, mul_comm]

/-- Cosine similarity vanishes when the left vector is zero (via totalized division). -/
@[simp]
theorem cosineSim_zero_left (g₂ : E) : cosineSim 0 g₂ = 0 := by
  simp [cosineSim_def]

/-- Cosine similarity vanishes when the right vector is zero (via totalized division). -/
@[simp]
theorem cosineSim_zero_right (g₁ : E) : cosineSim g₁ 0 = 0 := by
  simp [cosineSim_def]

/-- Self cosine similarity equals `1` for any nonzero vector. -/
theorem cosineSim_self {g : E} (hg : g ≠ 0) : cosineSim g g = 1 := by
  have hnorm : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [cosineSim_def, real_inner_self_eq_norm_sq, sq, div_self (mul_ne_zero hnorm hnorm)]

/-- Negating the left vector negates the cosine similarity. -/
@[simp]
theorem cosineSim_neg_left (g₁ g₂ : E) : cosineSim (-g₁) g₂ = -cosineSim g₁ g₂ := by
  simp only [cosineSim_def, inner_neg_left, norm_neg, neg_div]

/-- Negating the right vector negates the cosine similarity. -/
@[simp]
theorem cosineSim_neg_right (g₁ g₂ : E) : cosineSim g₁ (-g₂) = -cosineSim g₁ g₂ := by
  simp only [cosineSim_def, inner_neg_right, norm_neg, neg_div]

/-- Positive scalar invariance of `cosineSim` in the left argument. -/
theorem cosineSim_smul_left_pos {c : ℝ} (hc : 0 < c) (g₁ g₂ : E) :
    cosineSim (c • g₁) g₂ = cosineSim g₁ g₂ := by
  rw [cosineSim_def, cosineSim_def, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hc.le,
    mul_assoc, mul_div_mul_left _ _ hc.ne']

/-- Positive scalar invariance of `cosineSim` in the right argument. -/
theorem cosineSim_smul_right_pos {c : ℝ} (hc : 0 < c) (g₁ g₂ : E) :
    cosineSim g₁ (c • g₂) = cosineSim g₁ g₂ := by
  rw [cosineSim_comm, cosineSim_smul_left_pos hc, cosineSim_comm]

/-- Cauchy–Schwarz bound: `|cosineSim g₁ g₂| ≤ 1` for all vectors `g₁, g₂ : E`. -/
theorem abs_cosineSim_le_one (g₁ g₂ : E) : |cosineSim g₁ g₂| ≤ 1 := by
  rw [cosineSim_def, abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg g₁) (norm_nonneg g₂))]
  exact div_le_one_of_le₀ (abs_real_inner_le_norm g₁ g₂)
    (mul_nonneg (norm_nonneg g₁) (norm_nonneg g₂))

/-- Lower Cauchy–Schwarz bound `-1 ≤ cosineSim g₁ g₂`. -/
theorem neg_one_le_cosineSim (g₁ g₂ : E) : -1 ≤ cosineSim g₁ g₂ :=
  (abs_le.mp (abs_cosineSim_le_one g₁ g₂)).1

/-- Upper Cauchy–Schwarz bound `cosineSim g₁ g₂ ≤ 1`. -/
theorem cosineSim_le_one (g₁ g₂ : E) : cosineSim g₁ g₂ ≤ 1 :=
  (abs_le.mp (abs_cosineSim_le_one g₁ g₂)).2

/-- Inner-product reconstruction from cosine similarity and norms, valid unconditionally including
at zero vectors. -/
theorem inner_eq_cosineSim_mul_norms (g₁ g₂ : E) :
    ⟪g₁, g₂⟫_ℝ = cosineSim g₁ g₂ * (‖g₁‖ * ‖g₂‖) := by
  by_cases hg₁ : g₁ = 0
  · simp [hg₁]
  · by_cases hg₂ : g₂ = 0
    · simp [hg₂]
    · have hprod : ‖g₁‖ * ‖g₂‖ ≠ 0 :=
        mul_ne_zero (norm_ne_zero_iff.mpr hg₁) (norm_ne_zero_iff.mpr hg₂)
      rw [cosineSim_def, div_mul_cancel₀ _ hprod]

/-- Anti-parallel nonzero vectors (`g₁ = (-c) • g₂` with `c > 0`, `g₂ ≠ 0`) have cosine
similarity `-1`. -/
theorem cosineSim_eq_neg_one_of_eq_neg_smul {g₁ g₂ : E} {c : ℝ} (hg₂ : g₂ ≠ 0) (hc : 0 < c)
    (h : g₁ = (-c) • g₂) : cosineSim g₁ g₂ = -1 := by
  rw [h, neg_smul, cosineSim_neg_left, cosineSim_smul_left_pos hc, cosineSim_self hg₂]

/-- Positively collinear nonzero vectors (`g₁ = c • g₂` with `c > 0`, `g₂ ≠ 0`) have cosine
similarity `1`. -/
theorem cosineSim_eq_one_of_eq_smul {g₁ g₂ : E} {c : ℝ} (hg₂ : g₂ ≠ 0) (hc : 0 < c)
    (h : g₁ = c • g₂) : cosineSim g₁ g₂ = 1 := by
  rw [h, cosineSim_smul_left_pos hc, cosineSim_self hg₂]

end CosineSimilarity

/-! ### Generalized multi-gradient alignment score -/

section GradientAlignment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Generalized multi-gradient alignment score for `n` gradient vectors `g : Fin n → E`. Under
Lean's totalized inverse (`0⁻¹ = 0`), any zero gradient vector contributes `0` to the averaged
normalized sum. -/
noncomputable def gradientAlignment {n : ℕ} (g : Fin n → E) : ℝ :=
  2 * ‖((n : ℝ)⁻¹ • ∑ i : Fin n, ‖g i‖⁻¹ • g i)‖ ^ 2 - 1

/-- Definitional unfolding of `gradientAlignment`. -/
theorem gradientAlignment_def {n : ℕ} (g : Fin n → E) :
    gradientAlignment g = 2 * ‖((n : ℝ)⁻¹ • ∑ i : Fin n, ‖g i‖⁻¹ • g i)‖ ^ 2 - 1 :=
  rfl

/-- Helper bound: each normalized term `‖‖v‖⁻¹ • v‖` is at most `1`, even when `v = 0`. -/
private lemma norm_inv_norm_smul_le_one (v : E) : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv]
  · have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hnorm]

/-- Unit-norm equality for a nonzero vector `v ≠ 0`. -/
private lemma norm_inv_norm_smul_eq_one {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hnorm]

/-- Global lower bound `-1 ≤ gradientAlignment g`. -/
theorem neg_one_le_gradientAlignment {n : ℕ} (g : Fin n → E) : -1 ≤ gradientAlignment g := by
  rw [gradientAlignment_def]
  have hsq : 0 ≤ ‖((n : ℝ)⁻¹ • ∑ i : Fin n, ‖g i‖⁻¹ • g i)‖ ^ 2 := sq_nonneg _
  linarith

/-- Global upper bound `gradientAlignment g ≤ 1` for `n > 0`. -/
theorem gradientAlignment_le_one {n : ℕ} (hn : 0 < n) (g : Fin n → E) :
    gradientAlignment g ≤ 1 := by
  rw [gradientAlignment_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_norm : ‖∑ i : Fin n, ‖g i‖⁻¹ • g i‖ ≤ (n : ℝ) := by
    calc
      ‖∑ i : Fin n, ‖g i‖⁻¹ • g i‖ ≤ ∑ i : Fin n, ‖‖g i‖⁻¹ • g i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ norm_inv_norm_smul_le_one (g i)
      _ = (n : ℝ) := by simp
  have havg : ‖((n : ℝ)⁻¹ • ∑ i : Fin n, ‖g i‖⁻¹ • g i)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc
      (n : ℝ)⁻¹ * ‖∑ i : Fin n, ‖g i‖⁻¹ • g i‖ ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hn_pos.le)
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'
  have hsq : ‖((n : ℝ)⁻¹ • ∑ i : Fin n, ‖g i‖⁻¹ • g i)‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg ((n : ℝ)⁻¹ • ∑ i : Fin n, ‖g i‖⁻¹ • g i)]
  linarith

/-- Identical nonzero gradient vectors achieve maximal alignment `gradientAlignment = 1`. -/
theorem gradientAlignment_eq_one_of_const {n : ℕ} (hn : 0 < n) {v : E} (hv : v ≠ 0) :
    gradientAlignment (fun _ : Fin n ↦ v) = 1 := by
  rw [gradientAlignment_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : (∑ _i : Fin n, ‖v‖⁻¹ • v) = (n : ℝ) • (‖v‖⁻¹ • v) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul ℝ]
  have havg : (n : ℝ)⁻¹ • ∑ _i : Fin n, ‖v‖⁻¹ • v = ‖v‖⁻¹ • v := by
    rw [hsum, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  rw [havg, norm_inv_norm_smul_eq_one hv]
  norm_num

/-- Exact reduction of `gradientAlignment` on two nonzero vectors to pairwise `cosineSim`. -/
theorem gradientAlignment_two_eq_cosineSim {g₁ g₂ : E} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) :
    gradientAlignment ![g₁, g₂] = cosineSim g₁ g₂ := by
  rw [gradientAlignment_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2]
  let u₁ : E := ‖g₁‖⁻¹ • g₁
  let u₂ : E := ‖g₂‖⁻¹ • g₂
  have hu₁ : ‖u₁‖ = 1 := norm_inv_norm_smul_eq_one hg₁
  have hu₂ : ‖u₂‖ = 1 := norm_inv_norm_smul_eq_one hg₂
  have havg : ‖((2 : ℝ)⁻¹ • (u₁ + u₂))‖ ^ 2 = (1 / 2 : ℝ) * (1 + ⟪u₁, u₂⟫_ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹), mul_pow,
      norm_add_sq_real, hu₁, hu₂]
    ring
  have hinner : ⟪u₁, u₂⟫_ℝ = cosineSim g₁ g₂ := by
    simp only [u₁, u₂, real_inner_smul_left, real_inner_smul_right, cosineSim_def]
    field_simp
  change 2 * ‖((2 : ℝ)⁻¹ • (u₁ + u₂))‖ ^ 2 - 1 = cosineSim g₁ g₂
  rw [havg, hinner]
  ring

/-- Evaluation of `gradientAlignment ![g₁, 0]` when `g₁ ≠ 0`: totalized normalization yields
`-1 / 2` rather than `0`. -/
theorem gradientAlignment_two_zero_right {g₁ : E} (hg₁ : g₁ ≠ 0) :
    gradientAlignment ![g₁, (0 : E)] = -1 / 2 := by
  rw [gradientAlignment_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_zero, add_zero]
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
    norm_inv_norm_smul_eq_one hg₁]
  norm_num

/-- Sharpness check for `gradientAlignment_two_eq_cosineSim`: when the second vector vanishes,
`gradientAlignment ![g₁, 0] = -1 / 2 ≠ 0 = cosineSim g₁ 0`. -/
theorem exists_gradientAlignment_two_ne_cosineSim_of_zero [Nontrivial E] :
    ∃ g₁ : E, g₁ ≠ 0 ∧ gradientAlignment ![g₁, 0] = -1 / 2 ∧ cosineSim g₁ 0 = 0 ∧
      gradientAlignment ![g₁, 0] ≠ cosineSim g₁ 0 := by
  obtain ⟨g₁, hg₁⟩ := exists_ne (0 : E)
  refine ⟨g₁, hg₁, gradientAlignment_two_zero_right hg₁, cosineSim_zero_right g₁, ?_⟩
  rw [gradientAlignment_two_zero_right hg₁, cosineSim_zero_right g₁]
  norm_num

end GradientAlignment

/-! ### Gradient conflict regimes -/

section ConflictRegimes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cooperative regime: positive pairwise cosine similarity (`0 < cosineSim g₁ g₂`). -/
def IsCooperative (g₁ g₂ : E) : Prop :=
  0 < cosineSim g₁ g₂

/-- Definitional unfolding of `IsCooperative`. -/
theorem isCooperative_def (g₁ g₂ : E) :
    IsCooperative g₁ g₂ = (0 < cosineSim g₁ g₂) :=
  rfl

/-- Logical characterization of `IsCooperative`. -/
@[simp, grind =]
theorem isCooperative_iff {g₁ g₂ : E} :
    IsCooperative g₁ g₂ ↔ 0 < cosineSim g₁ g₂ :=
  Iff.rfl

/-- Orthogonal regime: vanishing pairwise cosine similarity (`cosineSim g₁ g₂ = 0`). -/
def IsOrthogonalRegime (g₁ g₂ : E) : Prop :=
  cosineSim g₁ g₂ = 0

/-- Definitional unfolding of `IsOrthogonalRegime`. -/
theorem isOrthogonalRegime_def (g₁ g₂ : E) :
    IsOrthogonalRegime g₁ g₂ = (cosineSim g₁ g₂ = 0) :=
  rfl

/-- Logical characterization of `IsOrthogonalRegime`. -/
@[simp, grind =]
theorem isOrthogonalRegime_iff {g₁ g₂ : E} :
    IsOrthogonalRegime g₁ g₂ ↔ cosineSim g₁ g₂ = 0 :=
  Iff.rfl

/-- Conflicting regime: negative pairwise cosine similarity (`cosineSim g₁ g₂ < 0`). -/
def IsConflicting (g₁ g₂ : E) : Prop :=
  cosineSim g₁ g₂ < 0

/-- Definitional unfolding of `IsConflicting`. -/
theorem isConflicting_def (g₁ g₂ : E) :
    IsConflicting g₁ g₂ = (cosineSim g₁ g₂ < 0) :=
  rfl

/-- Logical characterization of `IsConflicting`. -/
@[simp, grind =]
theorem isConflicting_iff {g₁ g₂ : E} :
    IsConflicting g₁ g₂ ↔ cosineSim g₁ g₂ < 0 :=
  Iff.rfl

/-- Complete conflict regime: exact anti-parallel alignment (`cosineSim g₁ g₂ = -1`). -/
def IsCompleteConflict (g₁ g₂ : E) : Prop :=
  cosineSim g₁ g₂ = -1

/-- Definitional unfolding of `IsCompleteConflict`. -/
theorem isCompleteConflict_def (g₁ g₂ : E) :
    IsCompleteConflict g₁ g₂ = (cosineSim g₁ g₂ = -1) :=
  rfl

/-- Logical characterization of `IsCompleteConflict`. -/
@[simp, grind =]
theorem isCompleteConflict_iff {g₁ g₂ : E} :
    IsCompleteConflict g₁ g₂ ↔ cosineSim g₁ g₂ = -1 :=
  Iff.rfl

/-- The cooperative regime holds if and only if `0 < ⟪g₁, g₂⟫_ℝ` (unconditionally, since both
sides are false when either vector vanishes). -/
theorem isCooperative_iff_inner_pos {g₁ g₂ : E} :
    IsCooperative g₁ g₂ ↔ 0 < ⟪g₁, g₂⟫_ℝ := by
  rw [isCooperative_iff]
  by_cases hg₁ : g₁ = 0
  · simp [hg₁]
  · by_cases hg₂ : g₂ = 0
    · simp [hg₂]
    · have hprod : 0 < ‖g₁‖ * ‖g₂‖ :=
        mul_pos (norm_pos_iff.mpr hg₁) (norm_pos_iff.mpr hg₂)
      rw [cosineSim_def, div_pos_iff_of_pos_right hprod]

/-- The conflicting regime holds if and only if `⟪g₁, g₂⟫_ℝ < 0` (unconditionally, since both
sides are false when either vector vanishes). -/
theorem isConflicting_iff_inner_neg {g₁ g₂ : E} :
    IsConflicting g₁ g₂ ↔ ⟪g₁, g₂⟫_ℝ < 0 := by
  rw [isConflicting_iff]
  by_cases hg₁ : g₁ = 0
  · simp [hg₁]
  · by_cases hg₂ : g₂ = 0
    · simp [hg₂]
    · have hprod : 0 < ‖g₁‖ * ‖g₂‖ :=
        mul_pos (norm_pos_iff.mpr hg₁) (norm_pos_iff.mpr hg₂)
      rw [cosineSim_def, div_neg_iff]
      constructor
      · rintro (⟨_, hneg⟩ | ⟨hinner, _⟩)
        · linarith
        · exact hinner
      · intro hinner
        exact Or.inr ⟨hinner, hprod⟩

/-- The orthogonal regime holds if and only if `⟪g₁, g₂⟫_ℝ = 0` (unconditionally, since both
sides hold when either vector vanishes). -/
theorem isOrthogonalRegime_iff_inner_eq_zero {g₁ g₂ : E} :
    IsOrthogonalRegime g₁ g₂ ↔ ⟪g₁, g₂⟫_ℝ = 0 := by
  rw [isOrthogonalRegime_iff]
  constructor
  · intro hcos
    rw [inner_eq_cosineSim_mul_norms, hcos, zero_mul]
  · intro hinner
    rw [cosineSim_def, hinner, zero_div]

/-- Exhaustive trichotomy of gradient alignment regimes: every pair `(g₁, g₂)` is cooperative,
orthogonal, or conflicting. -/
theorem regime_trichotomy (g₁ g₂ : E) :
    IsCooperative g₁ g₂ ∨ IsOrthogonalRegime g₁ g₂ ∨ IsConflicting g₁ g₂ := by
  simp only [isCooperative_iff, isOrthogonalRegime_iff, isConflicting_iff]
  rcases lt_trichotomy (cosineSim g₁ g₂) 0 with hneg | hzero | hpos
  · exact Or.inr (Or.inr hneg)
  · exact Or.inr (Or.inl hzero)
  · exact Or.inl hpos

/-- Complete conflict implies the conflicting regime. -/
theorem isCompleteConflict_implies_isConflicting {g₁ g₂ : E} (h : IsCompleteConflict g₁ g₂) :
    IsConflicting g₁ g₂ := by
  rw [isConflicting_iff, isCompleteConflict_iff.mp h]
  norm_num

end ConflictRegimes

/-! ### Pareto stationarity and fixed-weight deadlock -/

section ParetoDeadlock

/-- Helper identifying two-term simplex weights with `α ∈ [0, 1]`. -/
private lemma exists_fin2_simplex_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (g₁ g₂ : E) :
    (∃ w : Fin 2 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • ![g₁, g₂] i = 0) ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1, α • g₁ + (1 - α) • g₂ = 0 := by
  constructor
  · rintro ⟨w, hw_nn, hw_sum, hcomb⟩
    rw [Fin.sum_univ_two] at hw_sum hcomb
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcomb
    have hw1 : w 1 = 1 - w 0 := by linarith
    refine ⟨w 0, ⟨hw_nn 0, by linarith [hw_nn 1]⟩, ?_⟩
    rwa [← hw1]
  · rintro ⟨α, hα, hcomb⟩
    refine ⟨![α, 1 - α], ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hα.1
      · exact sub_nonneg.mpr hα.2
    · rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · rw [Fin.sum_univ_two]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hcomb

/-- Two-vector specialization of convex-hull membership: `(0 : E) ∈ convexHull ℝ (Set.range
![g₁, g₂])` if and only if `0` is a convex combination `α • g₁ + (1 - α) • g₂ = 0` with
`α ∈ [0, 1]`. -/
theorem zero_mem_convexHull_pair_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {g₁ g₂ : E} :
    (0 : E) ∈ convexHull ℝ (Set.range ![g₁, g₂]) ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1, α • g₁ + (1 - α) • g₂ = 0 := by
  rw [Multiobjective.mem_convexHull_range_iff_simplex]
  simp only [eq_comm (a := (0 : E))]
  exact exists_fin2_simplex_iff g₁ g₂

/-- Two-objective Pareto criticality in terms of Hilbert-space gradients: `θ` is Pareto critical
for `(f₁, f₂)` if and only if `0` is a convex combination of `gradient f₁ θ` and `gradient f₂ θ`. -/
theorem isParetoCritical_two_iff_exists_convexComb {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f₁ f₂ : E → ℝ} {θ : E} :
    Multiobjective.IsParetoCritical (fun x (i : Fin 2) ↦ if i = 0 then f₁ x else f₂ x) θ ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1, α • gradient f₁ θ + (1 - α) • gradient f₂ θ = 0 := by
  rw [Multiobjective.isParetoCritical_iff_gradient]
  have hgrad0 : (fun y ↦ if (0 : Fin 2) = 0 then f₁ y else f₂ y) = f₁ := rfl
  have hgrad1 : (fun y ↦ if (1 : Fin 2) = 0 then f₁ y else f₂ y) = f₂ := by
    funext y; simp
  have hsum_eq :
      ∀ w : Fin 2 → ℝ,
        (∑ i : Fin 2, w i • gradient (fun y ↦ if i = 0 then f₁ y else f₂ y) θ) =
          ∑ i : Fin 2, w i • ![gradient f₁ θ, gradient f₂ θ] i := by
    intro w
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hgrad0, hgrad1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [hsum_eq]
  exact exists_fin2_simplex_iff (gradient f₁ θ) (gradient f₂ θ)

section DeadlockSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Pareto deadlock under magnitude-balanced fixed weights**: if `g_data = (-c) • g_phy` with
`g_phy ≠ 0` and `0 < c`, then `g_data ≠ 0`, the magnitude ratio `‖g_data‖ / ‖g_phy‖` equals `c`,
the magnitude-balanced combined update `g_data + (‖g_data‖ / ‖g_phy‖) • g_phy` vanishes, the pair
is in complete conflict (`cosineSim g_data g_phy = -1`), and `α = 1 / (1 + c) ∈ (0, 1)` certifies
Pareto stationarity `α • g_data + (1 - α) • g_phy = 0` and
`(0 : E) ∈ convexHull ℝ (Set.range ![g_data, g_phy])`. -/
theorem pareto_deadlock_fixed_weight (g_data g_phy : E) {c : ℝ} (hg_phy : g_phy ≠ 0)
    (hc : 0 < c) (hanti : g_data = (-c) • g_phy) :
    g_data ≠ 0 ∧
      ‖g_data‖ / ‖g_phy‖ = c ∧
      g_data + (‖g_data‖ / ‖g_phy‖) • g_phy = 0 ∧
      cosineSim g_data g_phy = -1 ∧
      (1 / (1 + c)) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 / (1 + c)) • g_data + (1 - 1 / (1 + c)) • g_phy = 0 ∧
      (0 : E) ∈ convexHull ℝ (Set.range ![g_data, g_phy]) := by
  have hg_data : g_data ≠ 0 := by
    rw [hanti]
    exact smul_ne_zero (neg_ne_zero.mpr hc.ne') hg_phy
  have hnorm_phy : ‖g_phy‖ ≠ 0 := norm_ne_zero_iff.mpr hg_phy
  have hratio : ‖g_data‖ / ‖g_phy‖ = c := by
    rw [hanti, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc,
      mul_div_cancel_right₀ _ hnorm_phy]
  have hdeadlock : g_data + (‖g_data‖ / ‖g_phy‖) • g_phy = 0 := by
    rw [hratio, hanti, ← add_smul, neg_add_cancel, zero_smul]
  have hcos : cosineSim g_data g_phy = -1 :=
    cosineSim_eq_neg_one_of_eq_neg_smul hg_phy hc hanti
  have h1c_pos : 0 < 1 + c := by linarith
  have hα_mem : (1 / (1 + c)) ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos one_pos h1c_pos, ?_⟩
    rw [div_lt_one h1c_pos]
    linarith
  have hα_comb : (1 / (1 + c)) • g_data + (1 - 1 / (1 + c)) • g_phy = 0 := by
    rw [hanti, smul_smul, ← add_smul]
    have hcoeff : 1 / (1 + c) * (-c) + (1 - 1 / (1 + c)) = 0 := by
      field_simp [h1c_pos.ne']
      ring
    rw [hcoeff, zero_smul]
  have hhull : (0 : E) ∈ convexHull ℝ (Set.range ![g_data, g_phy]) :=
    zero_mem_convexHull_pair_iff.mpr ⟨1 / (1 + c), Set.Ioo_subset_Icc_self hα_mem, hα_comb⟩
  exact ⟨hg_data, hratio, hdeadlock, hcos, hα_mem, hα_comb, hhull⟩

/-- Anti-parallel nonzero gradients (`gradient f_data θ = (-c) • gradient f_phy θ` with
`gradient f_phy θ ≠ 0` and `0 < c`) imply two-objective `Multiobjective.IsParetoCritical` at
`θ`. -/
theorem paretoCritical_of_antiParallel_gradients [CompleteSpace E] {f_data f_phy : E → ℝ}
    {θ : E} {c : ℝ} (hg_phy : gradient f_phy θ ≠ 0) (hc : 0 < c)
    (hanti : gradient f_data θ = (-c) • gradient f_phy θ) :
    Multiobjective.IsParetoCritical
      (fun x (i : Fin 2) ↦ if i = 0 then f_data x else f_phy x) θ := by
  obtain ⟨_, _, _, _, hα_mem, hα_comb, _⟩ :=
    pareto_deadlock_fixed_weight (gradient f_data θ) (gradient f_phy θ) hg_phy hc hanti
  exact isParetoCritical_two_iff_exists_convexComb.mpr
    ⟨1 / (1 + c), Set.Ioo_subset_Icc_self hα_mem, hα_comb⟩

/-- Anti-parallel alignment (`g_data = (-c) • g_phy` with `g_phy ≠ 0`, `0 < c`) forces the
two-objective steepest-descent direction `Multiobjective.steepestDescentDir ![g_data, g_phy]`
to vanish. -/
theorem steepestDescentDir_pair_eq_zero_of_antiParallel (g_data g_phy : E) {c : ℝ}
    (hg_phy : g_phy ≠ 0) (hc : 0 < c) (hanti : g_data = (-c) • g_phy) :
    Multiobjective.steepestDescentDir ![g_data, g_phy] = 0 :=
  (Multiobjective.steepestDescentDir_eq_zero_iff ![g_data, g_phy]).mpr
    (pareto_deadlock_fixed_weight g_data g_phy hg_phy hc hanti).2.2.2.2.2.2

end DeadlockSpace

end ParetoDeadlock

/-! ### Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Helper computing the Hilbert-space gradient of `y ↦ ‖y - a‖ ^ 2 / 2` at `x`. -/
private lemma gradient_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a x : E) : gradient (fun y : E ↦ ‖y - a‖ ^ 2 / 2) x = x - a := by
  have hshift : HasFDerivAt (fun y : E ↦ y - a) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const a
  have hsq : HasFDerivAt (fun y : E ↦ ‖y - a‖ ^ 2) (2 • innerSL ℝ (x - a)) x := by
    have hc := (hasStrictFDerivAt_norm_sq (x - a)).hasFDerivAt.comp x hshift
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hc
  have hhalf : HasFDerivAt (fun y : E ↦ ‖y - a‖ ^ 2 / 2) (innerSL ℝ (x - a)) x := by
    have hsmul := hsq.const_smul (2 : ℝ)⁻¹
    have hfun : (fun y : E ↦ (2 : ℝ)⁻¹ * ‖y - a‖ ^ 2) = (fun y ↦ ‖y - a‖ ^ 2 / 2) := by
      ext y; simp [div_eq_inv_mul]
    have hmap : (2 : ℝ)⁻¹ • (2 • innerSL ℝ (x - a)) = innerSL ℝ (x - a) := by
      ext v; simp [nsmul_eq_mul]
    change HasFDerivAt (fun y : E ↦ (2 : ℝ)⁻¹ * ‖y - a‖ ^ 2)
      ((2 : ℝ)⁻¹ • (2 • innerSL ℝ (x - a))) x at hsmul
    rw [hfun, hmap] at hsmul
    exact hsmul
  have hdual : (InnerProductSpace.toDual ℝ E) (x - a) = innerSL ℝ (x - a) := rfl
  rw [hhalf.hasGradientAt.gradient, ← hdual, LinearIsometryEquiv.symm_apply_apply]

/-- Smooth quadratic non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for Pareto deadlock:
for `f_data θ = ‖θ - a₁‖² / 2` and `f_phy θ = ‖θ - a₂‖² / 2` with `a₁ = (3, 0)`, `a₂ = (0, 0)`,
at `θ = (1, 0)` the gradients are `(-2, 0)` and `(1, 0)` (`c = 2`), realizing complete conflict,
magnitude-balanced deadlock, and two-objective Pareto criticality with both gradients nonzero. -/
theorem exists_nontrivial_pareto_deadlock_witness :
    ∃ (f_data f_phy : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      0 < c ∧
      gradient f_phy θ ≠ 0 ∧
      gradient f_data θ = (-c) • gradient f_phy θ ∧
      IsCompleteConflict (gradient f_data θ) (gradient f_phy θ) ∧
      gradient f_data θ + (‖gradient f_data θ‖ / ‖gradient f_phy θ‖) • gradient f_phy θ = 0 ∧
      Multiobjective.IsParetoCritical
        (fun x (i : Fin 2) ↦ if i = 0 then f_data x else f_phy x) θ := by
  let a₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 0]
  let a₂ : EuclideanSpace ℝ (Fin 2) := 0
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let f_data : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x - a₁‖ ^ 2 / 2
  let f_phy : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x - a₂‖ ^ 2 / 2
  have hg_data : gradient f_data θ = θ - a₁ := gradient_half_norm_sub_sq a₁ θ
  have hg_phy : gradient f_phy θ = θ - a₂ := gradient_half_norm_sub_sq a₂ θ
  have hg_phy_ne : gradient f_phy θ ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hg_phy.symm.trans h0)
    simp [θ, a₂] at hcoord
  have hanti : gradient f_data θ = (-(2 : ℝ)) • gradient f_phy θ := by
    rw [hg_data, hg_phy]
    ext k
    fin_cases k <;> simp [θ, a₁, a₂]; norm_num
  have hdead := pareto_deadlock_fixed_weight (gradient f_data θ) (gradient f_phy θ)
    hg_phy_ne (by norm_num : (0 : ℝ) < 2) hanti
  have hcrit := paretoCritical_of_antiParallel_gradients hg_phy_ne (by norm_num : (0 : ℝ) < 2) hanti
  exact ⟨f_data, f_phy, θ, 2, by norm_num, hg_phy_ne, hanti,
    isCompleteConflict_iff.mpr hdead.2.2.2.1, hdead.2.2.1, hcrit⟩

end Witnesses

end

end Papers.arxiv_2603_23799
