module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, "Support profiles of
   full-capacity Pareto spectra of order three", arXiv:2607.23320 (arXiv:2607.23320v1),
   https://arxiv.org/abs/2607.23320. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23320.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Order-Two Pareto Capacity and Full-Capacity Support Profiles (`arXiv:2607.23320v1`, Prop. 2.5)

Complete formalization of Proposition 2.5 of Samir Adly
(`arXiv:2607.23320v1`): the Pareto capacity and regular Pareto capacity in order `2` both equal `3`,
every full-capacity `2 × 2` real matrix is spectrally separable with all Pareto eigenvalues
regularly produced, its detailed assigned profile up to index permutation is either `(1, 1, 1)`
(aggregate `(2, 1)`) or `(1, 0, 2)` (aggregate `(1, 2)`), and both profiles are realized by explicit
`2 × 2` matrices.

## Main declarations

- `Papers.arxiv_2607_23320.mul_neg_and_div_pos_of_producesPareto_univ_ne`: sign and diagonal-slope
  conditions when the full support in order `2` produces two distinct Pareto eigenvalues.
- `Papers.arxiv_2607_23320.detailedAssignedProfile2_reindex`: effect of index permutation on
  `detailedAssignedProfile2`.
- `Papers.arxiv_2607_23320.paretoCapacity_two`,
  `Papers.arxiv_2607_23320.isFullCapacity_two_iff`,
  `Papers.arxiv_2607_23320.regularParetoCapacity_two`.
- `Papers.arxiv_2607_23320.isSpectrallySeparable_of_isFullCapacity_two`,
  `Papers.arxiv_2607_23320.regularlyProducesPareto_of_producesPareto_of_isFullCapacity_two`,
  `Papers.arxiv_2607_23320.regularParetoSpectrum_eq_paretoSpectrum_of_isFullCapacity_two`,
  `Papers.arxiv_2607_23320.exists_perm_detailedAssignedProfile2_of_isFullCapacity`.
- `Papers.arxiv_2607_23320.matrixOrderTwo102`,
  `Papers.arxiv_2607_23320.matrixOrderTwo111`,
  `Papers.arxiv_2607_23320.isFullCapacity_matrixOrderTwo102`,
  `Papers.arxiv_2607_23320.detailedAssignedProfile2_matrixOrderTwo102`,
  `Papers.arxiv_2607_23320.isFullCapacity_matrixOrderTwo111`,
  `Papers.arxiv_2607_23320.detailedAssignedProfile2_matrixOrderTwo111`.

## Source correspondence

-  (`support_profiles_ArXiv.tex:485-607`): all capacity, profile,
  spectral separability, regular production, and realization statements above.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23320

open Matrix Polynomial

/-! ### 1. Supportwise structure of `2 × 2` matrices -/

/-- Explicit effect of index permutation `σ : Perm (Fin 2)` on `detailedAssignedProfile2`. -/
theorem detailedAssignedProfile2_reindex {A : Matrix (Fin 2) (Fin 2) ℝ} (σ : Equiv.Perm (Fin 2))
    (τ : AssignedSupportMap A) :
    detailedAssignedProfile2 (A.submatrix σ σ) (τ.reindex σ) =
      (assignedCount A τ {σ 0}, assignedCount A τ {σ 1}, assignedCount A τ Finset.univ) := by
  have huniv : (Finset.univ : Finset (Fin 2)).map σ.toEmbedding = Finset.univ := by ext i; simp
  simp [detailedAssignedProfile2_def, assignedCount_reindex, huniv]

private lemma finset_fin_two_cases (J : Finset (Fin 2)) :
    J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
  · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1])))
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1]))
  · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1])))
  · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1])

private lemma paretoSpectrum_eq_union_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.paretoSpectrum =
      A.paretoSupportSpectrum {0} ∪ A.paretoSupportSpectrum {1} ∪
        A.paretoSupportSpectrum Finset.univ := by
  ext μ
  simp only [mem_paretoSpectrum_iff, isParetoEigenvalue_iff_exists_producesPareto,
    Set.mem_union, mem_paretoSupportSpectrum_iff]
  constructor
  · rintro ⟨J, hJ⟩
    rcases finset_fin_two_cases J with rfl | rfl | rfl | rfl
    · exact (A.not_producesPareto_empty μ hJ).elim
    · exact Or.inl (Or.inl hJ)
    · exact Or.inl (Or.inr hJ)
    · exact Or.inr hJ
  · rintro ((h0 | h1) | h2)
    · exact ⟨{0}, h0⟩
    · exact ⟨{1}, h1⟩
    · exact ⟨Finset.univ, h2⟩

private lemma paretoSupportSpectrum_zero_of_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : 0 ≤ A 1 0) : A.paretoSupportSpectrum {0} = {A 0 0} := by
  ext μ
  simp only [mem_paretoSupportSpectrum_iff, producesPareto_singleton_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hμ, _⟩ ↦ hμ, fun hμ ↦ ⟨hμ, fun j hj ↦ ?_⟩⟩
  fin_cases j
  · exact (hj rfl).elim
  · exact h

private lemma paretoSupportSpectrum_zero_of_neg {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ¬ 0 ≤ A 1 0) : A.paretoSupportSpectrum {0} = ∅ := by
  ext μ
  simp only [mem_paretoSupportSpectrum_iff, producesPareto_singleton_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hall
  exact h (hall 1 (by decide))

private lemma paretoSupportSpectrum_one_of_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : 0 ≤ A 0 1) : A.paretoSupportSpectrum {1} = {A 1 1} := by
  ext μ
  simp only [mem_paretoSupportSpectrum_iff, producesPareto_singleton_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hμ, _⟩ ↦ hμ, fun hμ ↦ ⟨hμ, fun j hj ↦ ?_⟩⟩
  fin_cases j
  · exact h
  · exact (hj rfl).elim

private lemma paretoSupportSpectrum_one_of_neg {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ¬ 0 ≤ A 0 1) : A.paretoSupportSpectrum {1} = ∅ := by
  ext μ
  simp only [mem_paretoSupportSpectrum_iff, producesPareto_singleton_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hall
  exact h (hall 0 (by decide))

private lemma exists_pos_ratio_of_producesPareto_univ {A : Matrix (Fin 2) (Fin 2) ℝ} {μ : ℝ}
    (h : A.ProducesPareto Finset.univ μ) :
    ∃ t : ℝ, 0 < t ∧ A 0 0 + A 0 1 * t = μ ∧
      A 0 1 * t ^ 2 + (A 0 0 - A 1 1) * t - A 1 0 = 0 := by
  obtain ⟨x, hx_pos, heig⟩ := (A.producesPareto_univ_iff μ).mp h
  have h0 := congrFun heig 0
  have h1 := congrFun heig 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
  have hx0_pos : 0 < x 0 := hx_pos 0
  have hx0_ne : x 0 ≠ 0 := hx0_pos.ne'
  let t : ℝ := x 1 / x 0
  have hxt : t * x 0 = x 1 := div_mul_cancel₀ (x 1) hx0_ne
  have hμ0 : A 0 0 + A 0 1 * t = μ := by
    apply mul_right_cancel₀ hx0_ne
    calc
      (A 0 0 + A 0 1 * t) * x 0 = A 0 0 * x 0 + A 0 1 * (t * x 0) := by ring
      _ = A 0 0 * x 0 + A 0 1 * x 1 := by rw [hxt]
      _ = μ * x 0 := h0
  have hμt : A 1 0 + A 1 1 * t = μ * t := by
    apply mul_right_cancel₀ hx0_ne
    calc
      (A 1 0 + A 1 1 * t) * x 0 = A 1 0 * x 0 + A 1 1 * (t * x 0) := by ring
      _ = A 1 0 * x 0 + A 1 1 * x 1 := by rw [hxt]
      _ = μ * x 1 := h1
      _ = μ * (t * x 0) := by rw [hxt]
      _ = μ * t * x 0 := by ring
  refine ⟨t, div_pos (hx_pos 1) hx0_pos, hμ0, ?_⟩
  calc
    A 0 1 * t ^ 2 + (A 0 0 - A 1 1) * t - A 1 0 =
        (A 0 0 + A 0 1 * t) * t - (A 1 0 + A 1 1 * t) := by ring
    _ = μ * t - μ * t := by rw [hμ0, hμt]
    _ = 0 := sub_self _

/-- If the full support of a `2 × 2` real matrix `A` produces two distinct Pareto eigenvalues, then
its off-diagonal entries have opposite signs (`A 0 1 * A 1 0 < 0`) and
`(A 1 1 - A 0 0) / A 0 1 > 0`. -/
theorem mul_neg_and_div_pos_of_producesPareto_univ_ne {A : Matrix (Fin 2) (Fin 2) ℝ}
    {μ₁ μ₂ : ℝ} (h₁ : A.ProducesPareto Finset.univ μ₁) (h₂ : A.ProducesPareto Finset.univ μ₂)
    (hne : μ₁ ≠ μ₂) :
    A 0 1 * A 1 0 < 0 ∧ 0 < (A 1 1 - A 0 0) / A 0 1 := by
  obtain ⟨t₁, ht₁_pos, hμ₁, hq₁⟩ := exists_pos_ratio_of_producesPareto_univ h₁
  obtain ⟨t₂, ht₂_pos, hμ₂, hq₂⟩ := exists_pos_ratio_of_producesPareto_univ h₂
  have hb_ne : A 0 1 ≠ 0 := fun hb0 ↦ hne (by linarith [hb0 ▸ hμ₁, hb0 ▸ hμ₂])
  have ht_ne : t₁ ≠ t₂ := fun hteq ↦ hne (by rw [← hμ₁, ← hμ₂, hteq])
  have hsub_ne : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr ht_ne
  have hsum_eq : A 0 1 * (t₁ + t₂) + (A 0 0 - A 1 1) = 0 :=
    mul_left_cancel₀ hsub_ne (by nlinarith [hq₁, hq₂])
  have hprod_eq : A 0 1 * t₁ * t₂ + A 1 0 = 0 :=
    mul_left_cancel₀ hsub_ne (by nlinarith [hq₁, hq₂])
  have hc_eq : A 1 0 = -(A 0 1 * t₁ * t₂) := by linarith
  have hd_sub_a : A 1 1 - A 0 0 = A 0 1 * (t₁ + t₂) := by linarith
  refine ⟨?_, ?_⟩
  · rw [hc_eq]
    have hpos : 0 < A 0 1 ^ 2 * (t₁ * t₂) :=
      mul_pos (sq_pos_of_ne_zero hb_ne) (mul_pos ht₁_pos ht₂_pos)
    nlinarith
  · rw [hd_sub_a, mul_div_cancel_left₀ _ hb_ne]
    linarith

private lemma rootMultiplicity_eq_one_iff_eval {p : ℝ[X]} (hp : p ≠ 0) {μ : ℝ} :
    Polynomial.rootMultiplicity μ p = 1 ↔ p.eval μ = 0 ∧ p.derivative.eval μ ≠ 0 := by
  have hpos := Polynomial.rootMultiplicity_pos hp (x := μ)
  have hgt := Polynomial.one_lt_rootMultiplicity_iff_isRoot hp (t := μ)
  constructor
  · intro h1
    have h0 : p.IsRoot μ := hpos.mp (by omega)
    exact ⟨h0, fun hd ↦ hgt.not.mp (by omega) ⟨h0, hd⟩⟩
  · rintro ⟨h0, hd⟩
    have hp0 : 0 < Polynomial.rootMultiplicity μ p := hpos.mpr h0
    have hn1 : ¬ 1 < Polynomial.rootMultiplicity μ p := hgt.not.mpr fun ⟨_, hd'⟩ ↦ hd hd'
    omega

private lemma eval_charpoly_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    A.charpoly.eval t = (t - A 0 0) * (t - A 1 1) - A 0 1 * A 1 0 := by
  rw [Matrix.eval_charpoly]
  have hmat : Matrix.scalar (Fin 2) t - A =
      Matrix.of ![![t - A 0 0, -A 0 1], ![-A 1 0, t - A 1 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hmat, Matrix.det_fin_two_of]
  ring

private lemma isRoot_charpoly_of_producesPareto_univ {A : Matrix (Fin 2) (Fin 2) ℝ} {μ : ℝ}
    (h : A.ProducesPareto Finset.univ μ) : A.charpoly.IsRoot μ := by
  obtain ⟨x, hx_pos, heig⟩ := (A.producesPareto_univ_iff μ).mp h
  have h0 := congrFun heig 0
  have h1 := congrFun heig 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
  rw [Polynomial.IsRoot.def, eval_charpoly_fin_two]
  apply mul_right_cancel₀ (hx_pos 0).ne'
  calc
    ((μ - A 0 0) * (μ - A 1 1) - A 0 1 * A 1 0) * x 0 =
        (μ - A 1 1) * (μ * x 0 - (A 0 0 * x 0 + A 0 1 * x 1)) +
          A 0 1 * (μ * x 1 - (A 1 0 * x 0 + A 1 1 * x 1)) := by ring
    _ = 0 * x 0 := by rw [h0, h1]; ring

private lemma rootMultiplicity_eq_one_of_two_roots_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    {μ₁ μ₂ : ℝ} (h₁ : A.charpoly.IsRoot μ₁) (h₂ : A.charpoly.IsRoot μ₂) (hne : μ₁ ≠ μ₂) :
    Polynomial.rootMultiplicity μ₁ A.charpoly = 1 := by
  have hp_ne : A.charpoly ≠ 0 := (A.charpoly_monic).ne_zero
  have hdeg : A.charpoly.natDegree = 2 := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hm₁ : 1 ≤ Polynomial.rootMultiplicity μ₁ A.charpoly :=
    (Polynomial.rootMultiplicity_pos hp_ne).mpr h₁
  have hm₂ : 1 ≤ Polynomial.rootMultiplicity μ₂ A.charpoly :=
    (Polynomial.rootMultiplicity_pos hp_ne).mpr h₂
  by_contra hne1
  have hm₁_ge2 : 2 ≤ Polynomial.rootMultiplicity μ₁ A.charpoly := by omega
  let s : Multiset ℝ := μ₁ ::ₘ μ₁ ::ₘ {μ₂}
  have hs_le : s ≤ A.charpoly.roots := by
    rw [Multiset.le_iff_count]
    intro z
    rw [Polynomial.count_roots]
    by_cases hz1 : z = μ₁
    · subst z
      have hcnt : s.count μ₁ = 2 := by simp [s, hne]
      omega
    · by_cases hz2 : z = μ₂
      · subst z
        simp only [s, Multiset.count_cons_of_ne hz1, Multiset.count_singleton_self]
        omega
      · simp [s, Multiset.count_cons_of_ne hz1, hz2]
  have hcard_le : s.card ≤ A.charpoly.natDegree :=
    (Multiset.card_le_card hs_le).trans (Polynomial.card_roots' A.charpoly)
  have hscard : s.card = 3 := by rfl
  omega

private lemma eval_derivative_charpoly_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    A.charpoly.derivative.eval t = 2 * t - (A 0 0 + A 1 1) := by
  rw [Matrix.charpoly_fin_two]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
    Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, zero_mul, zero_add,
    mul_one, add_zero, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Matrix.trace_fin_two]
  norm_num

/-! ### 2. Explicit realization matrices `(3, -1; 2, 0)` and `(0, 1; 1, 2)` -/

/-- The `2 × 2` realization matrix `![![3, -1], ![2, 0]]` with detailed profile `(1, 0; 2)`. -/
def matrixOrderTwo102 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3, -1], ![2, 0]]

theorem matrixOrderTwo102_def :
    matrixOrderTwo102 = Matrix.of ![![3, -1], ![2, 0]] := by rfl

/-- The `2 × 2` realization matrix `![![0, 1], ![1, 2]]` with detailed profile `(1, 1; 1)`. -/
def matrixOrderTwo111 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 2]]

theorem matrixOrderTwo111_def :
    matrixOrderTwo111 = Matrix.of ![![0, 1], ![1, 2]] := by rfl

private lemma regularlyProducesPareto_zero_matrixOrderTwo102 :
    matrixOrderTwo102.RegularlyProducesPareto {0} 3 := by
  rw [regularlyProducesPareto_singleton_iff]
  refine ⟨by simp [matrixOrderTwo102_def], fun j hj ↦ ?_⟩
  fin_cases j
  · exact (hj rfl).elim
  · simp [matrixOrderTwo102_def]

private lemma regularlyProducesPareto_univ_one_matrixOrderTwo102 :
    matrixOrderTwo102.RegularlyProducesPareto Finset.univ 1 := by
  rw [regularlyProducesPareto_univ_iff]
  refine ⟨?_, ![1, 2], ?_, ?_⟩
  · refine (rootMultiplicity_eq_one_iff_eval (charpoly_monic _).ne_zero).mpr ⟨?_, ?_⟩
    · rw [eval_charpoly_fin_two, matrixOrderTwo102_def]; norm_num
    · rw [eval_derivative_charpoly_fin_two, matrixOrderTwo102_def]; norm_num
  · intro i; fin_cases i <;> norm_num
  · ext i; fin_cases i
    · simp [matrixOrderTwo102_def, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · simp [matrixOrderTwo102_def, mulVec, dotProduct, Fin.sum_univ_two]

private lemma regularlyProducesPareto_univ_two_matrixOrderTwo102 :
    matrixOrderTwo102.RegularlyProducesPareto Finset.univ 2 := by
  rw [regularlyProducesPareto_univ_iff]
  refine ⟨?_, ![1, 1], ?_, ?_⟩
  · refine (rootMultiplicity_eq_one_iff_eval (charpoly_monic _).ne_zero).mpr ⟨?_, ?_⟩
    · rw [eval_charpoly_fin_two, matrixOrderTwo102_def]; norm_num
    · rw [eval_derivative_charpoly_fin_two, matrixOrderTwo102_def]; norm_num
  · intro i; fin_cases i <;> norm_num
  · ext i; fin_cases i
    · simp [matrixOrderTwo102_def, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · simp [matrixOrderTwo102_def, mulVec, dotProduct, Fin.sum_univ_two]

private lemma paretoSupportSpectrum_univ_matrixOrderTwo102 :
    matrixOrderTwo102.paretoSupportSpectrum Finset.univ = {1, 2} := by
  ext μ
  simp only [mem_paretoSupportSpectrum_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hμ
    have hroot : matrixOrderTwo102.charpoly.eval μ = 0 :=
      isRoot_charpoly_of_producesPareto_univ hμ
    rw [eval_charpoly_fin_two, matrixOrderTwo102_def] at hroot
    simp only [of_apply, cons_val_zero, cons_val_one] at hroot
    have hfac : (μ - 1) * (μ - 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact regularlyProducesPareto_univ_one_matrixOrderTwo102.producesPareto
    · exact regularlyProducesPareto_univ_two_matrixOrderTwo102.producesPareto

/-- Exact Pareto spectrum `{1, 2, 3}` of `matrixOrderTwo102`. -/
theorem paretoSpectrum_matrixOrderTwo102 :
    matrixOrderTwo102.paretoSpectrum = {1, 2, 3} := by
  rw [paretoSpectrum_eq_union_fin_two,
    paretoSupportSpectrum_zero_of_nonneg (by simp [matrixOrderTwo102_def]),
    paretoSupportSpectrum_one_of_neg (by simp [matrixOrderTwo102_def]),
    paretoSupportSpectrum_univ_matrixOrderTwo102]
  have h00 : matrixOrderTwo102 0 0 = 3 := by simp [matrixOrderTwo102_def]
  rw [h00]
  ext μ; simp

/-- Exact regular Pareto spectrum `{1, 2, 3}` of `matrixOrderTwo102`. -/
theorem regularParetoSpectrum_matrixOrderTwo102 :
    matrixOrderTwo102.regularParetoSpectrum = {1, 2, 3} := by
  refine Set.Subset.antisymm
    ((matrixOrderTwo102.regularParetoSpectrum_subset_paretoSpectrum).trans_eq
      paretoSpectrum_matrixOrderTwo102) ?_
  rintro μ (rfl | rfl | rfl)
  · exact mem_regularParetoSpectrum_iff.mpr
      (isRegularParetoEigenvalue_iff.mpr
        ⟨Finset.univ, regularlyProducesPareto_univ_one_matrixOrderTwo102⟩)
  · exact mem_regularParetoSpectrum_iff.mpr
      (isRegularParetoEigenvalue_iff.mpr
        ⟨Finset.univ, regularlyProducesPareto_univ_two_matrixOrderTwo102⟩)
  · exact mem_regularParetoSpectrum_iff.mpr
      (isRegularParetoEigenvalue_iff.mpr ⟨{0}, regularlyProducesPareto_zero_matrixOrderTwo102⟩)

private lemma ncard_one_two_three : ({1, 2, 3} : Set ℝ).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
  · simp
  · simp

/-! ### 3. Order-two Pareto capacity and regular Pareto capacity -/

private lemma ncard_paretoSpectrum_le_three_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.paretoSpectrum.ncard ≤ 3 := by
  have hunion := paretoSpectrum_eq_union_fin_two A
  have hle_sum : A.paretoSpectrum.ncard ≤
      (A.paretoSupportSpectrum {0}).ncard + (A.paretoSupportSpectrum {1}).ncard +
        (A.paretoSupportSpectrum Finset.univ).ncard := by
    rw [hunion]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
  have hp0_le : (A.paretoSupportSpectrum {0}).ncard ≤ 1 := by
    simpa using A.ncard_paretoSupportSpectrum_le_card {0}
  have hp1_le : (A.paretoSupportSpectrum {1}).ncard ≤ 1 := by
    simpa using A.ncard_paretoSupportSpectrum_le_card {1}
  have hp01_le : (A.paretoSupportSpectrum Finset.univ).ncard ≤ 2 := by
    simpa using A.ncard_paretoSupportSpectrum_le_card Finset.univ
  by_cases hp01 : (A.paretoSupportSpectrum Finset.univ).ncard = 2
  · obtain ⟨μ₁, μ₂, hne, hset⟩ := Set.ncard_eq_two.mp hp01
    have h₁ : A.ProducesPareto Finset.univ μ₁ :=
      A.mem_paretoSupportSpectrum_iff.mp (hset ▸ Set.mem_insert μ₁ {μ₂})
    have h₂ : A.ProducesPareto Finset.univ μ₂ :=
      A.mem_paretoSupportSpectrum_iff.mp
        (hset ▸ Set.mem_insert_of_mem μ₁ (Set.mem_singleton μ₂))
    have hbc : A 0 1 * A 1 0 < 0 := (mul_neg_and_div_pos_of_producesPareto_univ_ne h₁ h₂ hne).1
    by_cases hc : 0 ≤ A 1 0
    · have hb_neg : ¬ 0 ≤ A 0 1 := not_le.mpr (by nlinarith)
      have hp1_zero : (A.paretoSupportSpectrum {1}).ncard = 0 := by
        rw [paretoSupportSpectrum_one_of_neg hb_neg, Set.ncard_empty]
      omega
    · have hp0_zero : (A.paretoSupportSpectrum {0}).ncard = 0 := by
        rw [paretoSupportSpectrum_zero_of_neg hc, Set.ncard_empty]
      omega
  · omega

/-- The Pareto capacity in order `2` is `c_2 = 3` (Proposition 2.5). -/
@[simp]
theorem paretoCapacity_two : paretoCapacity 2 = 3 := by
  rw [paretoCapacity_eq_iff]
  refine ⟨ncard_paretoSpectrum_le_three_fin_two, matrixOrderTwo102, ?_⟩
  rw [paretoSpectrum_matrixOrderTwo102, ncard_one_two_three]

/-- A `2 × 2` real matrix is full-capacity if and only if it has `3` distinct Pareto eigenvalues. -/
theorem isFullCapacity_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsFullCapacity A ↔ A.paretoSpectrum.ncard = 3 := by
  rw [isFullCapacity_iff, paretoCapacity_two]

/-- The regular Pareto capacity in order `2` is `c_2^{\mathrm{reg}} = 3`. -/
@[simp]
theorem regularParetoCapacity_two : regularParetoCapacity 2 = 3 := by
  refine le_antisymm
    ((regularParetoCapacity_le_paretoCapacity 2).trans_eq paretoCapacity_two) ?_
  have h := ncard_regularParetoSpectrum_le_regularParetoCapacity matrixOrderTwo102
  rwa [regularParetoSpectrum_matrixOrderTwo102, ncard_one_two_three] at h

/-! ### 4. Classification, spectral separability, and regularity in order `2` -/

private lemma not_producesPareto_univ_diag_of_offDiag_ne_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hb : A 0 1 ≠ 0) (hc : A 1 0 ≠ 0) :
    ¬ A.ProducesPareto Finset.univ (A 0 0) ∧ ¬ A.ProducesPareto Finset.univ (A 1 1) := by
  constructor
  · intro h
    obtain ⟨x, hx_pos, heig⟩ := (A.producesPareto_univ_iff (A 0 0)).mp h
    have h0 := congrFun heig 0
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0
    have hbx : A 0 1 * x 1 = 0 := by linarith
    exact (mul_eq_zero.mp hbx).elim hb (hx_pos 1).ne'
  · intro h
    obtain ⟨x, hx_pos, heig⟩ := (A.producesPareto_univ_iff (A 1 1)).mp h
    have h1 := congrFun heig 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h1
    have hcx : A 1 0 * x 0 = 0 := by linarith
    exact (mul_eq_zero.mp hcx).elim hc (hx_pos 0).ne'

private lemma pairwise_ne_of_ncard_triple {x y z : ℝ} (h : ({x, y, z} : Set ℝ).ncard = 3) :
    x ≠ y ∧ z ≠ x ∧ z ≠ y := by
  have hle2 : ∀ u v : ℝ, ({u, v} : Set ℝ).ncard ≤ 2 := fun u v ↦
    (Set.ncard_insert_le u {v}).trans (by simp)
  refine ⟨fun hxy ↦ ?_, fun hzx ↦ ?_, fun hzy ↦ ?_⟩
  · subst hxy
    have heq : ({x, x, z} : Set ℝ) = {x, z} := by ext w; simp
    rw [heq] at h; have := hle2 x z; omega
  · subst hzx
    have heq : ({z, y, z} : Set ℝ) = {z, y} := by ext w; simp; tauto
    rw [heq] at h; have := hle2 z y; omega
  · subst hzy
    have heq : ({x, z, z} : Set ℝ) = {x, z} := by ext w; simp
    rw [heq] at h; have := hle2 x z; omega

private lemma isFullCapacity_two_cases {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsFullCapacity A) :
    (∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧ A.paretoSupportSpectrum Finset.univ = {μ₁, μ₂} ∧
      A 0 1 * A 1 0 < 0) ∨
    (∃ ν : ℝ, A.paretoSupportSpectrum Finset.univ = {ν} ∧
      0 < A 0 1 ∧ 0 < A 1 0 ∧ A 0 0 ≠ A 1 1 ∧ ν ≠ A 0 0 ∧ ν ≠ A 1 1) := by
  have hcard : A.paretoSpectrum.ncard = 3 := (isFullCapacity_two_iff A).mp hA
  have hunion := paretoSpectrum_eq_union_fin_two A
  have hle_sum : A.paretoSpectrum.ncard ≤
      (A.paretoSupportSpectrum {0}).ncard + (A.paretoSupportSpectrum {1}).ncard +
        (A.paretoSupportSpectrum Finset.univ).ncard := by
    rw [hunion]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
  have hp0_le : (A.paretoSupportSpectrum {0}).ncard ≤ 1 := by
    simpa using A.ncard_paretoSupportSpectrum_le_card {0}
  have hp1_le : (A.paretoSupportSpectrum {1}).ncard ≤ 1 := by
    simpa using A.ncard_paretoSupportSpectrum_le_card {1}
  have hp01_le : (A.paretoSupportSpectrum Finset.univ).ncard ≤ 2 := by
    simpa using A.ncard_paretoSupportSpectrum_le_card Finset.univ
  by_cases hp01 : (A.paretoSupportSpectrum Finset.univ).ncard = 2
  · obtain ⟨μ₁, μ₂, hne, hset⟩ := Set.ncard_eq_two.mp hp01
    have h₁ : A.ProducesPareto Finset.univ μ₁ :=
      A.mem_paretoSupportSpectrum_iff.mp (hset ▸ Set.mem_insert μ₁ {μ₂})
    have h₂ : A.ProducesPareto Finset.univ μ₂ :=
      A.mem_paretoSupportSpectrum_iff.mp
        (hset ▸ Set.mem_insert_of_mem μ₁ (Set.mem_singleton μ₂))
    exact Or.inl ⟨μ₁, μ₂, hne, hset, (mul_neg_and_div_pos_of_producesPareto_univ_ne h₁ h₂ hne).1⟩
  · have hp0_eq : (A.paretoSupportSpectrum {0}).ncard = 1 := by omega
    have hp1_eq : (A.paretoSupportSpectrum {1}).ncard = 1 := by omega
    have hp01_eq : (A.paretoSupportSpectrum Finset.univ).ncard = 1 := by omega
    have hc0 : 0 ≤ A 1 0 := by
      by_contra hc
      rw [paretoSupportSpectrum_zero_of_neg hc, Set.ncard_empty] at hp0_eq; omega
    have hb0 : 0 ≤ A 0 1 := by
      by_contra hb
      rw [paretoSupportSpectrum_one_of_neg hb, Set.ncard_empty] at hp1_eq; omega
    obtain ⟨ν, hν_set⟩ := Set.ncard_eq_one.mp hp01_eq
    have hν_prod : A.ProducesPareto Finset.univ ν :=
      A.mem_paretoSupportSpectrum_iff.mp (hν_set ▸ Set.mem_singleton ν)
    have hspec_eq : A.paretoSpectrum = {A 0 0, A 1 1, ν} := by
      rw [hunion, paretoSupportSpectrum_zero_of_nonneg hc0,
        paretoSupportSpectrum_one_of_nonneg hb0, hν_set]
      ext z; simp; tauto
    obtain ⟨had_ne, hνa_ne, hνd_ne⟩ := pairwise_ne_of_ncard_triple (hspec_eq ▸ hcard)
    obtain ⟨y, hy_pos, hy_eig⟩ := (A.producesPareto_univ_iff ν).mp hν_prod
    have hy0 := congrFun hy_eig 0
    have hy1 := congrFun hy_eig 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hy0 hy1
    have hb_pos : 0 < A 0 1 := lt_of_le_of_ne hb0 fun hb_eq ↦ by
      have : A 0 0 * y 0 = ν * y 0 := by linarith [hb_eq ▸ hy0]
      exact hνa_ne (mul_right_cancel₀ (hy_pos 0).ne' this).symm
    have hc_pos : 0 < A 1 0 := lt_of_le_of_ne hc0 fun hc_eq ↦ by
      have : A 1 1 * y 1 = ν * y 1 := by linarith [hc_eq ▸ hy1]
      exact hνd_ne (mul_right_cancel₀ (hy_pos 1).ne' this).symm
    exact Or.inr ⟨ν, hν_set, hb_pos, hc_pos, had_ne, hνa_ne, hνd_ne⟩

/-- Every full-capacity `2 × 2` real matrix is spectrally separable: each Pareto eigenvalue has a
unique producing support (Proposition 2.5). -/
theorem isSpectrallySeparable_of_isFullCapacity_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsFullCapacity A) : IsSpectrallySeparable A := by
  rw [isSpectrallySeparable_def]
  intro μ hμ
  obtain ⟨J₀, hJ₀⟩ := A.isParetoEigenvalue_iff_exists_producesPareto.mp
    (A.mem_paretoSpectrum_iff.mp hμ)
  refine ⟨J₀, hJ₀, fun J hJ ↦ ?_⟩
  rcases isFullCapacity_two_cases hA with ⟨μ₁, μ₂, _, _, hbc⟩ |
      ⟨ν, hν_set, _, _, had_ne, hνa_ne, hνd_ne⟩
  · have hb_ne : A 0 1 ≠ 0 := fun h0 ↦ by simp [h0] at hbc
    have hc_ne : A 1 0 ≠ 0 := fun h0 ↦ by simp [h0] at hbc
    obtain ⟨hna_univ, hnd_univ⟩ := not_producesPareto_univ_diag_of_offDiag_ne_zero hb_ne hc_ne
    have hnot_both : ¬ (A.ProducesPareto {0} μ ∧ A.ProducesPareto {1} μ) := by
      rintro ⟨hp0, hp1⟩
      have hc0 : 0 ≤ A 1 0 := ((A.producesPareto_singleton_iff 0 μ).mp hp0).2 1 (by decide)
      have hb0 : 0 ≤ A 0 1 := ((A.producesPareto_singleton_iff 1 μ).mp hp1).2 0 (by decide)
      nlinarith
    rcases finset_fin_two_cases J with rfl | rfl | rfl | rfl <;>
      rcases finset_fin_two_cases J₀ with rfl | rfl | rfl | rfl
    all_goals
      try exact (A.not_producesPareto_empty μ hJ).elim
      try exact (A.not_producesPareto_empty μ hJ₀).elim
      try rfl
    · exact (hnot_both ⟨hJ, hJ₀⟩).elim
    · rw [(A.producesPareto_singleton_iff 0 μ).mp hJ |>.1] at hJ₀
      exact (hna_univ hJ₀).elim
    · exact (hnot_both ⟨hJ₀, hJ⟩).elim
    · rw [(A.producesPareto_singleton_iff 1 μ).mp hJ |>.1] at hJ₀
      exact (hnd_univ hJ₀).elim
    · rw [(A.producesPareto_singleton_iff 0 μ).mp hJ₀ |>.1] at hJ
      exact (hna_univ hJ).elim
    · rw [(A.producesPareto_singleton_iff 1 μ).mp hJ₀ |>.1] at hJ
      exact (hnd_univ hJ).elim
  · rcases finset_fin_two_cases J with rfl | rfl | rfl | rfl <;>
      rcases finset_fin_two_cases J₀ with rfl | rfl | rfl | rfl
    all_goals
      try exact (A.not_producesPareto_empty μ hJ).elim
      try exact (A.not_producesPareto_empty μ hJ₀).elim
      try rfl
    · exact (had_ne (((A.producesPareto_singleton_iff 0 μ).mp hJ).1.symm.trans
        ((A.producesPareto_singleton_iff 1 μ).mp hJ₀).1)).elim
    · have hμa := ((A.producesPareto_singleton_iff 0 μ).mp hJ).1
      have hμν : μ = ν :=
        Set.mem_singleton_iff.mp (hν_set ▸ A.mem_paretoSupportSpectrum_iff.mpr hJ₀)
      exact (hνa_ne (hμν.symm.trans hμa)).elim
    · exact (had_ne (((A.producesPareto_singleton_iff 0 μ).mp hJ₀).1.symm.trans
        ((A.producesPareto_singleton_iff 1 μ).mp hJ).1)).elim
    · have hμd := ((A.producesPareto_singleton_iff 1 μ).mp hJ).1
      have hμν : μ = ν :=
        Set.mem_singleton_iff.mp (hν_set ▸ A.mem_paretoSupportSpectrum_iff.mpr hJ₀)
      exact (hνd_ne (hμν.symm.trans hμd)).elim
    · have hμa := ((A.producesPareto_singleton_iff 0 μ).mp hJ₀).1
      have hμν : μ = ν :=
        Set.mem_singleton_iff.mp (hν_set ▸ A.mem_paretoSupportSpectrum_iff.mpr hJ)
      exact (hνa_ne (hμν.symm.trans hμa)).elim
    · have hμd := ((A.producesPareto_singleton_iff 1 μ).mp hJ₀).1
      have hμν : μ = ν :=
        Set.mem_singleton_iff.mp (hν_set ▸ A.mem_paretoSupportSpectrum_iff.mpr hJ)
      exact (hνd_ne (hμν.symm.trans hμd)).elim

/-- Every Pareto eigenvalue of a full-capacity `2 × 2` real matrix is regularly produced by its
producing support (Proposition 2.5). -/
theorem regularlyProducesPareto_of_producesPareto_of_isFullCapacity_two
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsFullCapacity A) {J : Finset (Fin 2)} {μ : ℝ}
    (h : A.ProducesPareto J μ) : A.RegularlyProducesPareto J μ := by
  rcases isFullCapacity_two_cases hA with ⟨μ₁, μ₂, hne, hset, hbc⟩ |
      ⟨_, _, hb_pos, hc_pos, _, _, _⟩
  · have h₁ : A.ProducesPareto Finset.univ μ₁ :=
      A.mem_paretoSupportSpectrum_iff.mp (hset ▸ Set.mem_insert μ₁ {μ₂})
    have h₂ : A.ProducesPareto Finset.univ μ₂ :=
      A.mem_paretoSupportSpectrum_iff.mp
        (hset ▸ Set.mem_insert_of_mem μ₁ (Set.mem_singleton μ₂))
    rcases finset_fin_two_cases J with rfl | rfl | rfl | rfl
    · exact (A.not_producesPareto_empty μ h).elim
    · obtain ⟨rfl, hslack⟩ := (A.producesPareto_singleton_iff 0 μ).mp h
      have hc_pos : 0 < A 1 0 :=
        lt_of_le_of_ne (hslack 1 (by decide)) fun hc_eq ↦ by simp [← hc_eq] at hbc
      rw [regularlyProducesPareto_singleton_iff]
      refine ⟨rfl, fun j hj ↦ ?_⟩
      fin_cases j
      · exact (hj rfl).elim
      · exact hc_pos
    · obtain ⟨rfl, hslack⟩ := (A.producesPareto_singleton_iff 1 μ).mp h
      have hb_pos : 0 < A 0 1 :=
        lt_of_le_of_ne (hslack 0 (by decide)) fun hb_eq ↦ by simp [← hb_eq] at hbc
      rw [regularlyProducesPareto_singleton_iff]
      refine ⟨rfl, fun j hj ↦ ?_⟩
      fin_cases j
      · exact hb_pos
      · exact (hj rfl).elim
    · obtain ⟨x, hx_pos, heig⟩ := (A.producesPareto_univ_iff μ).mp h
      rw [regularlyProducesPareto_univ_iff]
      refine ⟨?_, x, hx_pos, heig⟩
      have hr₁ := isRoot_charpoly_of_producesPareto_univ h₁
      have hr₂ := isRoot_charpoly_of_producesPareto_univ h₂
      have hmem : μ ∈ ({μ₁, μ₂} : Set ℝ) := hset ▸ A.mem_paretoSupportSpectrum_iff.mpr h
      rcases hmem with rfl | rfl
      · exact rootMultiplicity_eq_one_of_two_roots_fin_two hr₁ hr₂ hne
      · exact rootMultiplicity_eq_one_of_two_roots_fin_two hr₂ hr₁ hne.symm
  · rcases finset_fin_two_cases J with rfl | rfl | rfl | rfl
    · exact (A.not_producesPareto_empty μ h).elim
    · obtain ⟨rfl, _⟩ := (A.producesPareto_singleton_iff 0 μ).mp h
      rw [regularlyProducesPareto_singleton_iff]
      refine ⟨rfl, fun j hj ↦ ?_⟩
      fin_cases j
      · exact (hj rfl).elim
      · exact hc_pos
    · obtain ⟨rfl, _⟩ := (A.producesPareto_singleton_iff 1 μ).mp h
      rw [regularlyProducesPareto_singleton_iff]
      refine ⟨rfl, fun j hj ↦ ?_⟩
      fin_cases j
      · exact hb_pos
      · exact (hj rfl).elim
    · obtain ⟨x, hx_pos, hx_eig⟩ := (A.producesPareto_univ_iff μ).mp h
      have hr : A.charpoly.eval μ = 0 := isRoot_charpoly_of_producesPareto_univ h
      rw [regularlyProducesPareto_univ_iff]
      refine ⟨(rootMultiplicity_eq_one_iff_eval (charpoly_monic _).ne_zero).mpr ⟨hr, ?_⟩,
        x, hx_pos, hx_eig⟩
      rw [eval_charpoly_fin_two] at hr
      rw [eval_derivative_charpoly_fin_two]
      intro hderiv
      have hdisc : (2 * μ - (A 0 0 + A 1 1)) ^ 2 =
          (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0 := by nlinarith [hr]
      have hpos : 0 < (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0 := by
        nlinarith [sq_nonneg (A 0 0 - A 1 1), mul_pos hb_pos hc_pos]
      nlinarith [hderiv]

/-- For every full-capacity `2 × 2` real matrix, the regular Pareto spectrum coincides with the full
Pareto spectrum (Proposition 2.5). -/
theorem regularParetoSpectrum_eq_paretoSpectrum_of_isFullCapacity_two
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsFullCapacity A) :
    A.regularParetoSpectrum = A.paretoSpectrum := by
  refine Set.Subset.antisymm (A.regularParetoSpectrum_subset_paretoSpectrum) fun μ hμ ↦ ?_
  obtain ⟨J, hJ⟩ := A.isParetoEigenvalue_iff_exists_producesPareto.mp
    (A.mem_paretoSpectrum_iff.mp hμ)
  exact A.mem_regularParetoSpectrum_iff.mpr
    (A.isRegularParetoEigenvalue_iff.mpr
      ⟨J, regularlyProducesPareto_of_producesPareto_of_isFullCapacity_two hA hJ⟩)

/-- Classification of order-`2` full-capacity support profiles (Proposition 2.5): up to an
interchange of the two indices, the detailed assigned profile is either `(1, 1, 1)` with aggregate
profile `(2, 1)`, or `(1, 0, 2)` with aggregate profile `(1, 2)`. -/
theorem exists_perm_detailedAssignedProfile2_of_isFullCapacity {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsFullCapacity A) (τ : AssignedSupportMap A) :
    ∃ σ : Equiv.Perm (Fin 2),
      (detailedAssignedProfile2 (A.submatrix σ σ) (τ.reindex σ) = (1, 1, 1) ∧
        aggregateAssignedProfile2 A τ = (2, 1)) ∨
      (detailedAssignedProfile2 (A.submatrix σ σ) (τ.reindex σ) = (1, 0, 2) ∧
        aggregateAssignedProfile2 A τ = (1, 2)) := by
  have hcard : A.paretoSpectrum.ncard = 3 := (isFullCapacity_two_iff A).mp hA
  have hm0_le : assignedCount A τ {0} ≤ 1 := by simpa using assignedCount_le_card A τ {0}
  have hm1_le : assignedCount A τ {1} ≤ 1 := by simpa using assignedCount_le_card A τ {1}
  have hm01_le : assignedCount A τ Finset.univ ≤ 2 := by
    simpa using assignedCount_le_card A τ Finset.univ
  have hsum :
      assignedCount A τ {0} + assignedCount A τ {1} + assignedCount A τ Finset.univ = 3 := by
    have hs := sum_assignedSizeCount_two A τ
    rwa [assignedSizeCount_two_one, assignedSizeCount_two_two, hcard] at hs
  by_cases hm01 : assignedCount A τ Finset.univ = 2
  · rcases (show (assignedCount A τ {0} = 1 ∧ assignedCount A τ {1} = 0) ∨
        (assignedCount A τ {0} = 0 ∧ assignedCount A τ {1} = 1) by omega) with
      ⟨hm0, hm1⟩ | ⟨hm0, hm1⟩
    · refine ⟨1, Or.inr ⟨?_, ?_⟩⟩
      · rw [detailedAssignedProfile2_reindex]
        simp [hm0, hm1, hm01]
      · rw [aggregateAssignedProfile2_def, assignedSizeCount_two_one, assignedSizeCount_two_two,
          hm0, hm1, hm01]
    · refine ⟨Equiv.swap 0 1, Or.inr ⟨?_, ?_⟩⟩
      · rw [detailedAssignedProfile2_reindex]
        simp [hm0, hm1, hm01]
      · rw [aggregateAssignedProfile2_def, assignedSizeCount_two_one, assignedSizeCount_two_two,
          hm0, hm1, hm01]
  · have hm0 : assignedCount A τ {0} = 1 := by omega
    have hm1 : assignedCount A τ {1} = 1 := by omega
    have hm01' : assignedCount A τ Finset.univ = 1 := by omega
    refine ⟨1, Or.inl ⟨?_, ?_⟩⟩
    · rw [detailedAssignedProfile2_reindex]
      simp [hm0, hm1, hm01']
    · rw [aggregateAssignedProfile2_def, assignedSizeCount_two_one, assignedSizeCount_two_two,
        hm0, hm1, hm01']

/-! ### 5. Verification that both profiles occur -/

/-- `matrixOrderTwo102` is full-capacity in order `2`. -/
theorem isFullCapacity_matrixOrderTwo102 : IsFullCapacity matrixOrderTwo102 := by
  rw [isFullCapacity_two_iff, paretoSpectrum_matrixOrderTwo102, ncard_one_two_three]

/-- Every assigned support map on `matrixOrderTwo102` realizes detailed profile `(1, 0, 2)`. -/
theorem detailedAssignedProfile2_matrixOrderTwo102 (τ : AssignedSupportMap matrixOrderTwo102) :
    detailedAssignedProfile2 matrixOrderTwo102 τ = (1, 0, 2) := by
  have hsep := isSpectrallySeparable_of_isFullCapacity_two isFullCapacity_matrixOrderTwo102
  have hm := assignedCount_eq_ncard_paretoSupportSpectrum_of_isSpectrallySeparable hsep τ
  have hp0 : (matrixOrderTwo102.paretoSupportSpectrum {0}).ncard = 1 := by
    rw [paretoSupportSpectrum_zero_of_nonneg (by simp [matrixOrderTwo102_def]), Set.ncard_singleton]
  have hp1 : (matrixOrderTwo102.paretoSupportSpectrum {1}).ncard = 0 := by
    rw [paretoSupportSpectrum_one_of_neg (by simp [matrixOrderTwo102_def]), Set.ncard_empty]
  have hp01 : (matrixOrderTwo102.paretoSupportSpectrum Finset.univ).ncard = 2 := by
    rw [paretoSupportSpectrum_univ_matrixOrderTwo102, Set.ncard_pair (by norm_num)]
  rw [detailedAssignedProfile2_def, hm, hm, hm, hp0, hp1, hp01]

/-- Every assigned support map on `matrixOrderTwo102` realizes aggregate profile `(1, 2)`. -/
theorem aggregateAssignedProfile2_matrixOrderTwo102 (τ : AssignedSupportMap matrixOrderTwo102) :
    aggregateAssignedProfile2 matrixOrderTwo102 τ = (1, 2) := by
  have hd := detailedAssignedProfile2_matrixOrderTwo102 τ
  rw [detailedAssignedProfile2_def] at hd
  obtain ⟨h0, hrest⟩ := Prod.ext_iff.mp hd
  obtain ⟨h1, h01⟩ := Prod.ext_iff.mp hrest
  dsimp only at h0 h1 h01
  rw [aggregateAssignedProfile2_def, assignedSizeCount_two_one, assignedSizeCount_two_two,
    h0, h1, h01]

/-- `matrixOrderTwo111` is full-capacity in order `2`. -/
theorem isFullCapacity_matrixOrderTwo111 : IsFullCapacity matrixOrderTwo111 := by
  rw [isFullCapacity_two_iff, matrixOrderTwo111_def]
  exact Matrix.ncard_paretoSpectrum_of_zero_one_one_two

/-- Every assigned support map on `matrixOrderTwo111` realizes detailed profile `(1, 1, 1)`. -/
theorem detailedAssignedProfile2_matrixOrderTwo111 (τ : AssignedSupportMap matrixOrderTwo111) :
    detailedAssignedProfile2 matrixOrderTwo111 τ = (1, 1, 1) := by
  have hsep := isSpectrallySeparable_of_isFullCapacity_two isFullCapacity_matrixOrderTwo111
  have hm := assignedCount_eq_ncard_paretoSupportSpectrum_of_isSpectrallySeparable hsep τ
  have hp0 : (matrixOrderTwo111.paretoSupportSpectrum {0}).ncard = 1 := by
    rw [paretoSupportSpectrum_zero_of_nonneg (by simp [matrixOrderTwo111_def]), Set.ncard_singleton]
  have hp1 : (matrixOrderTwo111.paretoSupportSpectrum {1}).ncard = 1 := by
    rw [paretoSupportSpectrum_one_of_nonneg (by simp [matrixOrderTwo111_def]), Set.ncard_singleton]
  have hsum : assignedCount matrixOrderTwo111 τ {0} + assignedCount matrixOrderTwo111 τ {1} +
      assignedCount matrixOrderTwo111 τ Finset.univ = 3 := by
    have hs := sum_assignedSizeCount_two matrixOrderTwo111 τ
    have hc : matrixOrderTwo111.paretoSpectrum.ncard = 3 :=
      (isFullCapacity_two_iff _).mp isFullCapacity_matrixOrderTwo111
    rwa [assignedSizeCount_two_one, assignedSizeCount_two_two, hc] at hs
  have hm0 : assignedCount matrixOrderTwo111 τ {0} = 1 := (hm {0}).trans hp0
  have hm1 : assignedCount matrixOrderTwo111 τ {1} = 1 := (hm {1}).trans hp1
  have hm01 : assignedCount matrixOrderTwo111 τ Finset.univ = 1 := by omega
  rw [detailedAssignedProfile2_def, hm0, hm1, hm01]

/-- Every assigned support map on `matrixOrderTwo111` realizes aggregate profile `(2, 1)`. -/
theorem aggregateAssignedProfile2_matrixOrderTwo111 (τ : AssignedSupportMap matrixOrderTwo111) :
    aggregateAssignedProfile2 matrixOrderTwo111 τ = (2, 1) := by
  have hd := detailedAssignedProfile2_matrixOrderTwo111 τ
  rw [detailedAssignedProfile2_def] at hd
  obtain ⟨h0, hrest⟩ := Prod.ext_iff.mp hd
  obtain ⟨h1, h01⟩ := Prod.ext_iff.mp hrest
  dsimp only at h0 h1 h01
  rw [aggregateAssignedProfile2_def, assignedSizeCount_two_one, assignedSizeCount_two_two,
    h0, h1, h01]

end Papers.arxiv_2607_23320
