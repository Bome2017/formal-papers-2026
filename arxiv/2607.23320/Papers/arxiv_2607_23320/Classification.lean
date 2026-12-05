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

public import Papers.arxiv_2607_23320.Structure

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Order-Three Capacity and Classification of Support Profiles (`arXiv:2607.23320v1`, Sections 4–5)

Complete formalization of Sections 4 and 5 of
Samir Adly (`arXiv:2607.23320v1`): the explicit `9`-value witness matrix `A_0` (Lemma 4.1), exact
order-`3` Pareto capacity `c_3 = 9` (Theorem 4.2), and complete classification of aggregate and
detailed assigned support profiles of full-capacity `3 × 3` real matrices up to simultaneous index
permutation (Theorem 5.1), together with exclusion of the `7` remaining trivially compatible
aggregate triples.

## Main declarations

- `Papers.arxiv_2607_23320.matrixA0`, `Papers.arxiv_2607_23320.matrixA0_def`,
  `Papers.arxiv_2607_23320.nine_le_ncard_paretoSpectrum_matrixA0`.
- `Papers.arxiv_2607_23320.paretoCapacity_three`,
  `Papers.arxiv_2607_23320.isFullCapacity_three_iff`,
  `Papers.arxiv_2607_23320.isFullCapacity_matrixA0`.
- `Papers.arxiv_2607_23320.aggregateAssignedProfile_mem_classified`,
  `Papers.arxiv_2607_23320.not_aggregateAssignedProfile_mem_excluded`,
  `Papers.arxiv_2607_23320.exists_perm_detailedAssignedProfile_of_isFullCapacity`,
  `Papers.arxiv_2607_23320.exists_perm_detailedAssignedProfile_mem_classified`.

## Source correspondence

-  (`support_profiles_ArXiv.tex:888-937`): `matrixA0`,
  `nine_le_ncard_paretoSpectrum_matrixA0`.
-  (`support_profiles_ArXiv.tex:939-979`): `paretoCapacity_three`,
  `isFullCapacity_three_iff`, `isFullCapacity_matrixA0`.
-  (`support_profiles_ArXiv.tex:987-1052`) and `204-211`:
  `aggregateAssignedProfile_mem_classified`, `not_aggregateAssignedProfile_mem_excluded`,
  `exists_perm_detailedAssignedProfile_of_isFullCapacity`,
  `exists_perm_detailedAssignedProfile_mem_classified`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23320

open Matrix

/-! ### 1. Explicit nine-value witness matrix `A_0` (Lemma 4.1) -/

/-- The `3 × 3` capacity witness matrix `A_0 = ![![5, -1, 6], ![6, 0, 6], ![4, -1, 7]]`
(Lemma 4.1, equation (4.1)). -/
def matrixA0 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![5, -1, 6], ![6, 0, 6], ![4, -1, 7]]

theorem matrixA0_def :
    matrixA0 = Matrix.of ![![5, -1, 6], ![6, 0, 6], ![4, -1, 7]] := by rfl

private lemma producesPareto_of_supported_vec {A : Matrix (Fin 3) (Fin 3) ℝ} {J : Finset (Fin 3)}
    {μ : ℝ} (hJ : J.Nonempty) (x : Fin 3 → ℝ)
    (hx_pos : ∀ i ∈ J, 0 < x i) (hx_zero : ∀ i ∉ J, x i = 0)
    (heig : ∀ i ∈ J, (A *ᵥ x) i = μ * x i) (hslack : ∀ i ∉ J, 0 ≤ (A *ᵥ x) i) :
    A.ProducesPareto J μ := by
  have hsum_eq : ∀ r : Fin 3, (∑ j : J, A r j.1 * x j.1) = (A *ᵥ x) r := by
    intro r
    rw [Finset.sum_coe_sort J (fun j ↦ A r j * x j)]
    simp only [mulVec, dotProduct]
    refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ ?_
    rw [hx_zero j hj, mul_zero]
  refine A.producesPareto_iff.mpr ⟨hJ, fun j ↦ x j.1, fun j ↦ hx_pos j.1 j.2, ?_, ?_⟩
  · ext j
    simp only [mulVec, dotProduct, submatrix_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum_eq j.1, heig j.1 j.2]
  · intro i
    simp only [mulVec, dotProduct, submatrix_apply]
    rw [hsum_eq i.1]
    exact hslack i.1 (Finset.mem_compl.mp i.2)

private lemma eight_lt_sqrt_seventyThree_and_lt_nine :
    (8 : ℝ) < √73 ∧ √73 < 9 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma producesPareto_matrixA0_zero : matrixA0.ProducesPareto {0} 5 := by
  rw [producesPareto_singleton_iff]
  refine ⟨by simp [matrixA0_def], fun j hj ↦ ?_⟩
  fin_cases j <;> first | exact (hj rfl).elim | simp [matrixA0_def]

private lemma producesPareto_matrixA0_two : matrixA0.ProducesPareto {2} 7 := by
  rw [producesPareto_singleton_iff]
  refine ⟨by simp [matrixA0_def], fun j hj ↦ ?_⟩
  fin_cases j <;> first | exact (hj rfl).elim | simp [matrixA0_def]

private lemma producesPareto_matrixA0_zero_one_two : matrixA0.ProducesPareto {0, 1} 2 := by
  refine producesPareto_of_supported_vec (by decide) ![1, 3, 0] ?_ ?_ ?_ ?_
  · intro i hi; fin_cases i <;> simp at hi <;> norm_num
  · intro i hi; fin_cases i <;> simp at hi ⊢
  · intro i hi; fin_cases i <;> simp at hi <;>
      simp [matrixA0_def, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · intro i hi; fin_cases i <;> simp at hi
    simp [matrixA0_def, mulVec, dotProduct, Fin.sum_univ_three]; norm_num

private lemma producesPareto_matrixA0_zero_one_three : matrixA0.ProducesPareto {0, 1} 3 := by
  refine producesPareto_of_supported_vec (by decide) ![1, 2, 0] ?_ ?_ ?_ ?_
  · intro i hi; fin_cases i <;> simp at hi <;> norm_num
  · intro i hi; fin_cases i <;> simp at hi ⊢
  · intro i hi; fin_cases i <;> simp at hi <;>
      simp [matrixA0_def, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · intro i hi; fin_cases i <;> simp at hi
    simp [matrixA0_def, mulVec, dotProduct, Fin.sum_univ_three]; norm_num

private lemma producesPareto_matrixA0_one_two_one : matrixA0.ProducesPareto {1, 2} 1 := by
  refine producesPareto_of_supported_vec (by decide) ![0, 6, 1] ?_ ?_ ?_ ?_
  · intro i hi; fin_cases i <;> simp at hi <;> norm_num
  · intro i hi; fin_cases i <;> simp at hi ⊢
  · intro i hi; fin_cases i <;> simp at hi <;>
      simp [matrixA0_def, mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  · intro i hi; fin_cases i <;> simp at hi
    simp [matrixA0_def, mulVec, dotProduct, Fin.sum_univ_three]

private lemma producesPareto_matrixA0_one_two_six : matrixA0.ProducesPareto {1, 2} 6 := by
  refine producesPareto_of_supported_vec (by decide) ![0, 1, 1] ?_ ?_ ?_ ?_
  · intro i hi; fin_cases i <;> simp at hi <;> norm_num
  · intro i hi; fin_cases i <;> simp at hi ⊢
  · intro i hi; fin_cases i <;> simp at hi <;>
      simp [matrixA0_def, mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  · intro i hi; fin_cases i <;> simp at hi
    simp [matrixA0_def, mulVec, dotProduct, Fin.sum_univ_three]

private lemma producesPareto_matrixA0_zero_two_eleven : matrixA0.ProducesPareto {0, 2} 11 := by
  refine producesPareto_of_supported_vec (by decide) ![1, 0, 1] ?_ ?_ ?_ ?_
  · intro i hi; fin_cases i <;> simp at hi <;> norm_num
  · intro i hi; fin_cases i <;> simp at hi ⊢
  · intro i hi; fin_cases i <;> simp at hi <;>
      simp [matrixA0_def, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · intro i hi; fin_cases i <;> simp at hi
    simp [matrixA0_def, mulVec, dotProduct, Fin.sum_univ_three]

private lemma producesPareto_matrixA0_univ_of_quad {t : ℝ} (ht_lt : t < 11)
    (hq : t ^ 2 - 11 * t + 12 = 0) :
    matrixA0.ProducesPareto Finset.univ t := by
  rw [producesPareto_univ_iff]
  refine ⟨![1, 11 - t, 1], ?_, ?_⟩
  · intro i; fin_cases i <;> simp; linarith
  · ext i
    fin_cases i
    · simp only [matrixA0_def, mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
      change 5 * 1 + (-1) * (11 - t) + 6 * 1 = t * 1; ring
    · simp only [matrixA0_def, mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
      change 6 * 1 + 0 * (11 - t) + 6 * 1 = t * (11 - t); linarith
    · simp only [matrixA0_def, mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
      change 4 * 1 + (-1) * (11 - t) + 7 * 1 = t * 1; ring

private lemma producesPareto_matrixA0_etaMinus :
    matrixA0.ProducesPareto Finset.univ ((11 - √73) / 2) := by
  obtain ⟨h8, h9⟩ := eight_lt_sqrt_seventyThree_and_lt_nine
  have hsq : √73 ^ 2 = (73 : ℝ) := Real.sq_sqrt (by norm_num)
  exact producesPareto_matrixA0_univ_of_quad (by linarith) (by nlinarith [hsq])

private lemma producesPareto_matrixA0_etaPlus :
    matrixA0.ProducesPareto Finset.univ ((11 + √73) / 2) := by
  obtain ⟨h8, h9⟩ := eight_lt_sqrt_seventyThree_and_lt_nine
  have hsq : √73 ^ 2 = (73 : ℝ) := Real.sq_sqrt (by norm_num)
  exact producesPareto_matrixA0_univ_of_quad (by linarith) (by nlinarith [hsq])

/-- `matrixA0` has at least `9` distinct Pareto eigenvalues (Lemma 4.1). -/
theorem nine_le_ncard_paretoSpectrum_matrixA0 :
    9 ≤ matrixA0.paretoSpectrum.ncard := by
  obtain ⟨h8, h9⟩ := eight_lt_sqrt_seventyThree_and_lt_nine
  let val : Fin 9 → ℝ :=
    ![1, (11 - √73) / 2, 2, 3, 5, 6, 7, (11 + √73) / 2, 11]
  have hmono : StrictMono val := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i <;> dsimp [val] <;> linarith
  have hsub : Set.range val ⊆ matrixA0.paretoSpectrum := by
    rintro _ ⟨i, rfl⟩
    rw [mem_paretoSpectrum_iff, isParetoEigenvalue_iff_exists_producesPareto]
    fin_cases i
    · exact ⟨{1, 2}, producesPareto_matrixA0_one_two_one⟩
    · exact ⟨Finset.univ, producesPareto_matrixA0_etaMinus⟩
    · exact ⟨{0, 1}, producesPareto_matrixA0_zero_one_two⟩
    · exact ⟨{0, 1}, producesPareto_matrixA0_zero_one_three⟩
    · exact ⟨{0}, producesPareto_matrixA0_zero⟩
    · exact ⟨{1, 2}, producesPareto_matrixA0_one_two_six⟩
    · exact ⟨{2}, producesPareto_matrixA0_two⟩
    · exact ⟨Finset.univ, producesPareto_matrixA0_etaPlus⟩
    · exact ⟨{0, 2}, producesPareto_matrixA0_zero_two_eleven⟩
  have hcard : (Set.range val).ncard = 9 := by
    rw [Set.ncard_range_of_injective hmono.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [← hcard]
  exact Set.ncard_le_ncard hsub matrixA0.finite_paretoSpectrum

/-! ### 2. Permutations of `Fin 3` and two-singleton obstruction helper -/

private def permOfTriple {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Equiv.Perm (Fin 3) :=
  Equiv.ofBijective ![i, j, k] <| Finite.injective_iff_bijective.mp fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;>
      first | rfl | exact (hij hxy).elim | exact (hij hxy.symm).elim |
        exact (hik hxy).elim | exact (hik hxy.symm).elim |
        exact (hjk hxy).elim | exact (hjk hxy.symm).elim

private lemma assignedSizeCount_two_eq_of_triple (A : Matrix (Fin 3) (Fin 3) ℝ)
    (τ : AssignedSupportMap A) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    assignedSizeCount A τ 2 =
      assignedCount A τ {i, j} + assignedCount A τ {i, k} + assignedCount A τ {j, k} := by
  let σ := permOfTriple hij hik hjk
  have h := (assignedSizeCount_reindex σ τ 2).symm.trans
    (assignedSizeCount_three_two (A.submatrix σ σ) (τ.reindex σ))
  have hp01 : ({0, 1} : Finset (Fin 3)).map σ.toEmbedding = {i, j} := by
    ext x; simp [σ, permOfTriple]
  have hp02 : ({0, 2} : Finset (Fin 3)).map σ.toEmbedding = {i, k} := by
    ext x; simp [σ, permOfTriple]
  have hp12 : ({1, 2} : Finset (Fin 3)).map σ.toEmbedding = {j, k} := by
    ext x; simp [σ, permOfTriple]
  rwa [assignedCount_reindex, assignedCount_reindex, assignedCount_reindex, hp01, hp02, hp12] at h

private lemma exists_triple_of_two_singletons {A : Matrix (Fin 3) (Fin 3) ℝ}
    {τ : AssignedSupportMap A} (hS1 : assignedSizeCount A τ 1 = 2) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      assignedCount A τ {i} = 1 ∧ assignedCount A τ {j} = 1 ∧ assignedCount A τ {k} = 0 := by
  have hm0 : assignedCount A τ {0} ≤ 1 := by simpa using assignedCount_le_card A τ {0}
  have hm1 : assignedCount A τ {1} ≤ 1 := by simpa using assignedCount_le_card A τ {1}
  have hm2 : assignedCount A τ {2} ≤ 1 := by simpa using assignedCount_le_card A τ {2}
  rw [assignedSizeCount_three_one] at hS1
  rcases (show (assignedCount A τ {0} = 1 ∧ assignedCount A τ {1} = 1 ∧ assignedCount A τ {2} = 0) ∨
      (assignedCount A τ {0} = 1 ∧ assignedCount A τ {2} = 1 ∧ assignedCount A τ {1} = 0) ∨
      (assignedCount A τ {1} = 1 ∧ assignedCount A τ {2} = 1 ∧ assignedCount A τ {0} = 0) by
        omega) with ⟨h0, h1, h2⟩ | ⟨h0, h2, h1⟩ | ⟨h1, h2, h0⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, h0, h1, h2⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, h0, h2, h1⟩
  · exact ⟨1, 2, 0, by decide, by decide, by decide, h1, h2, h0⟩

/-! ### 3. Order-three Pareto capacity `c_3 = 9` (Theorem 4.2) -/

private lemma ncard_paretoSpectrum_le_nine_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.paretoSpectrum.ncard ≤ 9 := by
  obtain ⟨τ⟩ := nonempty_assignedSupportMap A
  by_contra hlt
  have h10 : 10 ≤ A.paretoSpectrum.ncard := by omega
  have hsum := sum_assignedSizeCount_three A τ
  have hS3_le : assignedSizeCount A τ 3 ≤ 3 := by
    rw [assignedSizeCount_three_three]
    simpa using assignedCount_le_card A τ Finset.univ
  have h2S1_S2 := two_mul_assignedSizeCount_one_add_two_le A τ
  have hS2_le := assignedSizeCount_two_le_five A τ
  have hS1_eq : assignedSizeCount A τ 1 = 2 := by omega
  have hS2_eq : assignedSizeCount A τ 2 = 5 := by omega
  have hS3_eq : assignedSizeCount A τ 3 = 3 := by omega
  obtain ⟨i, j, k, hij, hik, hjk, hmi, hmj, _⟩ := exists_triple_of_two_singletons hS1_eq
  have hpair_ij : assignedCount A τ {i, j} ≤ 1 := by
    have hh := assignedCount_pair_heredity A τ hij
    omega
  have hpair_ik_le : assignedCount A τ {i, k} ≤ 2 :=
    (assignedCount_le_card A τ {i, k}).trans_eq (Finset.card_pair hik)
  have hpair_jk_le : assignedCount A τ {j, k} ≤ 2 :=
    (assignedCount_le_card A τ {j, k}).trans_eq (Finset.card_pair hjk)
  have hS2_decomp := assignedSizeCount_two_eq_of_triple A τ hij hik hjk
  have hmik : assignedCount A τ {i, k} = 2 := by omega
  have hmjk : assignedCount A τ {j, k} = 2 := by omega
  have hi_ne : (A.paretoSupportSpectrum {i}).Nonempty :=
    nonempty_paretoSupportSpectrum_of_assignedCount_pos (τ := τ) (by omega)
  have hj_ne : (A.paretoSupportSpectrum {j}).Nonempty :=
    nonempty_paretoSupportSpectrum_of_assignedCount_pos (τ := τ) (by omega)
  have hrik : IsRichPair A {i, k} :=
    isRichPair_of_assignedCount_eq_two (Finset.card_pair hik) hmik
  have hrjk : IsRichPair A {j, k} :=
    isRichPair_of_assignedCount_eq_two (Finset.card_pair hjk) hmjk
  have huniv_le2 :=
    ncard_paretoSupportSpectrum_univ_le_two_of_two_singletons A hij hik hjk hi_ne hj_ne hrik hrjk
  have hS3_le2 : assignedSizeCount A τ 3 ≤ 2 := by
    rw [assignedSizeCount_three_three]
    exact (assignedCount_le_ncard_paretoSupportSpectrum A τ Finset.univ).trans huniv_le2
  omega

/-- The Pareto capacity in order `3` is `c_3 = 9` (Theorem 4.2). -/
@[simp]
theorem paretoCapacity_three : paretoCapacity 3 = 9 := by
  rw [paretoCapacity_eq_iff]
  exact ⟨ncard_paretoSpectrum_le_nine_fin_three, matrixA0,
    le_antisymm (ncard_paretoSpectrum_le_nine_fin_three matrixA0)
      nine_le_ncard_paretoSpectrum_matrixA0⟩

/-- A `3 × 3` real matrix is full-capacity if and only if it has `9` distinct Pareto eigenvalues. -/
theorem isFullCapacity_three_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsFullCapacity A ↔ A.paretoSpectrum.ncard = 9 := by
  rw [isFullCapacity_iff, paretoCapacity_three]

/-- The witness matrix `matrixA0` is full-capacity in order `3`. -/
theorem isFullCapacity_matrixA0 : IsFullCapacity matrixA0 := by
  rw [isFullCapacity_three_iff]
  exact le_antisymm (ncard_paretoSpectrum_le_nine_fin_three matrixA0)
    nine_le_ncard_paretoSpectrum_matrixA0

/-! ### 4. Classification of assigned support profiles in order `3` (Theorem 5.1) -/

/-- For every full-capacity `3 × 3` real matrix `A` and assigned support map `τ`, the aggregate
assigned profile `(S_1, S_2, S_3)` belongs to `{(1, 5, 3), (2, 4, 3), (2, 5, 2)}`
(Theorem 5.1). -/
theorem aggregateAssignedProfile_mem_classified {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsFullCapacity A) (τ : AssignedSupportMap A) :
    aggregateAssignedProfile A τ ∈ classifiedAggregateProfiles := by
  have hcard : A.paretoSpectrum.ncard = 9 := (isFullCapacity_three_iff A).mp hA
  have hsum := sum_assignedSizeCount_three A τ
  rw [hcard] at hsum
  have hm0 : assignedCount A τ {0} ≤ 1 := by simpa using assignedCount_le_card A τ {0}
  have hm1 : assignedCount A τ {1} ≤ 1 := by simpa using assignedCount_le_card A τ {1}
  have hm2 : assignedCount A τ {2} ≤ 1 := by simpa using assignedCount_le_card A τ {2}
  have hS1_def := assignedSizeCount_three_one A τ
  have hS2_le := assignedSizeCount_two_le_five A τ
  have hS3_le : assignedSizeCount A τ 3 ≤ 3 := by
    rw [assignedSizeCount_three_three]
    simpa using assignedCount_le_card A τ Finset.univ
  have h2S1_S2 := two_mul_assignedSizeCount_one_add_two_le A τ
  have hS1_ne3 : assignedSizeCount A τ 1 ≠ 3 := by
    intro hS1_3
    have hS3_3 : assignedSizeCount A τ 3 = 3 := by omega
    have hall : ∀ i : Fin 3, (A.paretoSupportSpectrum {i}).Nonempty := by
      have hm0_1 : assignedCount A τ {0} = 1 := by omega
      have hm1_1 : assignedCount A τ {1} = 1 := by omega
      have hm2_1 : assignedCount A τ {2} = 1 := by omega
      intro i
      refine nonempty_paretoSupportSpectrum_of_assignedCount_pos (τ := τ) ?_
      fin_cases i <;> simp [hm0_1, hm1_1, hm2_1]
    have huniv_le1 := ncard_paretoSupportSpectrum_univ_le_one_of_forall_singleton A hall
    have hS3_le1 : assignedSizeCount A τ 3 ≤ 1 := by
      rw [assignedSizeCount_three_three]
      exact (assignedCount_le_ncard_paretoSupportSpectrum A τ Finset.univ).trans huniv_le1
    omega
  rw [aggregateAssignedProfile_def, classifiedAggregateProfiles_def]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

/-- None of the `7` remaining trivially compatible aggregate profiles
`(0, 6, 3)`, `(1, 6, 2)`, `(2, 6, 1)`, `(3, 3, 3)`, `(3, 4, 2)`, `(3, 5, 1)`, `(3, 6, 0)` can occur
for any full-capacity `3 × 3` real matrix (`support_profiles_ArXiv.tex:206-211`). -/
theorem not_aggregateAssignedProfile_mem_excluded {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsFullCapacity A) (τ : AssignedSupportMap A) :
    aggregateAssignedProfile A τ ∉
      ({(0, 6, 3), (1, 6, 2), (2, 6, 1), (3, 3, 3), (3, 4, 2), (3, 5, 1), (3, 6, 0)} :
        Set (ℕ × ℕ × ℕ)) := by
  have hmem := aggregateAssignedProfile_mem_classified hA τ
  rw [classifiedAggregateProfiles_def] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h <;> simp [h]

private lemma exists_triple_of_one_singleton {A : Matrix (Fin 3) (Fin 3) ℝ}
    {τ : AssignedSupportMap A} (hS1 : assignedSizeCount A τ 1 = 1) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      assignedCount A τ {i} = 1 ∧ assignedCount A τ {j} = 0 ∧ assignedCount A τ {k} = 0 := by
  have hm0 : assignedCount A τ {0} ≤ 1 := by simpa using assignedCount_le_card A τ {0}
  have hm1 : assignedCount A τ {1} ≤ 1 := by simpa using assignedCount_le_card A τ {1}
  have hm2 : assignedCount A τ {2} ≤ 1 := by simpa using assignedCount_le_card A τ {2}
  rw [assignedSizeCount_three_one] at hS1
  rcases (show (assignedCount A τ {0} = 1 ∧ assignedCount A τ {1} = 0 ∧ assignedCount A τ {2} = 0) ∨
      (assignedCount A τ {1} = 1 ∧ assignedCount A τ {0} = 0 ∧ assignedCount A τ {2} = 0) ∨
      (assignedCount A τ {2} = 1 ∧ assignedCount A τ {0} = 0 ∧ assignedCount A τ {1} = 0) by
        omega) with ⟨h0, h1, h2⟩ | ⟨h1, h0, h2⟩ | ⟨h2, h0, h1⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, h0, h1, h2⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, h1, h0, h2⟩
  · exact ⟨2, 0, 1, by decide, by decide, by decide, h2, h0, h1⟩

/-- Main classification theorem for full-capacity `3 × 3` support profiles (Theorem 5.1, Table
equation (5.1)): up to a simultaneous index permutation `σ : Perm (Fin 3)`, the aggregate and
detailed assigned profiles are one of `((1, 5, 3), (1, 0, 0, 1, 2, 2, 3))`,
`((2, 4, 3), (1, 1, 0, 1, 2, 1, 3))`, or `((2, 5, 2), (1, 1, 0, 1, 2, 2, 2))`. -/
theorem exists_perm_detailedAssignedProfile_of_isFullCapacity {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsFullCapacity A) (τ : AssignedSupportMap A) :
    ∃ σ : Equiv.Perm (Fin 3),
      (aggregateAssignedProfile A τ = (1, 5, 3) ∧
        detailedAssignedProfile (A.submatrix σ σ) (τ.reindex σ) = (1, 0, 0, 1, 2, 2, 3)) ∨
      (aggregateAssignedProfile A τ = (2, 4, 3) ∧
        detailedAssignedProfile (A.submatrix σ σ) (τ.reindex σ) = (1, 1, 0, 1, 2, 1, 3)) ∨
      (aggregateAssignedProfile A τ = (2, 5, 2) ∧
        detailedAssignedProfile (A.submatrix σ σ) (τ.reindex σ) = (1, 1, 0, 1, 2, 2, 2)) := by
  have hagg := aggregateAssignedProfile_mem_classified hA τ
  rw [classifiedAggregateProfiles_def] at hagg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hagg
  rcases hagg with h153 | h243 | h252
  · have h153' := h153
    rw [aggregateAssignedProfile_def] at h153'
    obtain ⟨hS1, hrest⟩ := Prod.ext_iff.mp h153'
    obtain ⟨hS2, hS3⟩ := Prod.ext_iff.mp hrest
    dsimp only at hS1 hS2 hS3
    rw [assignedSizeCount_three_three] at hS3
    obtain ⟨i, j, k, hij, hik, hjk, hmi, hmj, hmk⟩ := exists_triple_of_one_singleton hS1
    have hp_ij_le : assignedCount A τ {i, j} ≤ 2 :=
      (assignedCount_le_card A τ {i, j}).trans_eq (Finset.card_pair hij)
    have hp_ik_le : assignedCount A τ {i, k} ≤ 2 :=
      (assignedCount_le_card A τ {i, k}).trans_eq (Finset.card_pair hik)
    have hp_jk_le : assignedCount A τ {j, k} ≤ 2 :=
      (assignedCount_le_card A τ {j, k}).trans_eq (Finset.card_pair hjk)
    have hS2_decomp := assignedSizeCount_two_eq_of_triple A τ hij hik hjk
    have hnot_both : ¬ (assignedCount A τ {i, j} = 2 ∧ assignedCount A τ {i, k} = 2) := by
      rintro ⟨hmij2, hmik2⟩
      have hi_ne : (A.paretoSupportSpectrum {i}).Nonempty :=
        nonempty_paretoSupportSpectrum_of_assignedCount_pos (τ := τ) (by omega)
      have hrij := isRichPair_of_assignedCount_eq_two (Finset.card_pair hij) hmij2
      have hrik := isRichPair_of_assignedCount_eq_two (Finset.card_pair hik) hmik2
      have hempty := paretoSupportSpectrum_pair_eq_empty_of_singleton_and_rich_pairs
        A hij hik hjk hi_ne hrij hrik
      have hmjk0 := assignedCount_eq_zero_of_paretoSupportSpectrum_eq_empty τ hempty
      omega
    rcases (show (assignedCount A τ {i, j} = 1 ∧ assignedCount A τ {i, k} = 2 ∧
          assignedCount A τ {j, k} = 2) ∨
        (assignedCount A τ {i, j} = 2 ∧ assignedCount A τ {i, k} = 1 ∧
          assignedCount A τ {j, k} = 2) by omega) with
      ⟨hmij, hmik, hmjk⟩ | ⟨hmij, hmik, hmjk⟩
    · refine ⟨permOfTriple hij hik hjk, Or.inl ⟨h153, ?_⟩⟩
      rw [detailedAssignedProfile_reindex]
      simp [permOfTriple, hmi, hmj, hmk, hmij, hmik, hmjk, hS3]
    · refine ⟨permOfTriple hik hij hjk.symm, Or.inl ⟨h153, ?_⟩⟩
      have hmkj : assignedCount A τ {k, j} = 2 := Finset.pair_comm j k ▸ hmjk
      rw [detailedAssignedProfile_reindex]
      simp [permOfTriple, hmi, hmj, hmk, hmij, hmik, hmkj, hS3]
  · have h243' := h243
    rw [aggregateAssignedProfile_def] at h243'
    obtain ⟨hS1, hrest⟩ := Prod.ext_iff.mp h243'
    obtain ⟨hS2, hS3⟩ := Prod.ext_iff.mp hrest
    dsimp only at hS1 hS2 hS3
    rw [assignedSizeCount_three_three] at hS3
    obtain ⟨i, j, k, hij, hik, hjk, hmi, hmj, hmk⟩ := exists_triple_of_two_singletons hS1
    have hp_ij_le1 : assignedCount A τ {i, j} ≤ 1 := by
      have hh := assignedCount_pair_heredity A τ hij; omega
    have hp_ik_le2 : assignedCount A τ {i, k} ≤ 2 :=
      (assignedCount_le_card A τ {i, k}).trans_eq (Finset.card_pair hik)
    have hp_jk_le2 : assignedCount A τ {j, k} ≤ 2 :=
      (assignedCount_le_card A τ {j, k}).trans_eq (Finset.card_pair hjk)
    have hS2_decomp := assignedSizeCount_two_eq_of_triple A τ hij hik hjk
    have hmij_ne0 : assignedCount A τ {i, j} ≠ 0 := by
      intro hmij0
      have hmik2 : assignedCount A τ {i, k} = 2 := by omega
      have hmjk2 : assignedCount A τ {j, k} = 2 := by omega
      have hi_ne : (A.paretoSupportSpectrum {i}).Nonempty :=
        nonempty_paretoSupportSpectrum_of_assignedCount_pos (τ := τ) (by omega)
      have hj_ne : (A.paretoSupportSpectrum {j}).Nonempty :=
        nonempty_paretoSupportSpectrum_of_assignedCount_pos (τ := τ) (by omega)
      have hrik := isRichPair_of_assignedCount_eq_two (Finset.card_pair hik) hmik2
      have hrjk := isRichPair_of_assignedCount_eq_two (Finset.card_pair hjk) hmjk2
      have huniv_le2 := ncard_paretoSupportSpectrum_univ_le_two_of_two_singletons
        A hij hik hjk hi_ne hj_ne hrik hrjk
      have hS3_le2 := (assignedCount_le_ncard_paretoSupportSpectrum A τ Finset.univ).trans huniv_le2
      omega
    rcases (show (assignedCount A τ {i, j} = 1 ∧ assignedCount A τ {i, k} = 2 ∧
          assignedCount A τ {j, k} = 1) ∨
        (assignedCount A τ {i, j} = 1 ∧ assignedCount A τ {i, k} = 1 ∧
          assignedCount A τ {j, k} = 2) by omega) with
      ⟨hmij, hmik, hmjk⟩ | ⟨hmij, hmik, hmjk⟩
    · refine ⟨permOfTriple hij hik hjk, Or.inr (Or.inl ⟨h243, ?_⟩)⟩
      rw [detailedAssignedProfile_reindex]
      simp [permOfTriple, hmi, hmj, hmk, hmij, hmik, hmjk, hS3]
    · refine ⟨permOfTriple hij.symm hjk hik, Or.inr (Or.inl ⟨h243, ?_⟩)⟩
      have hmji : assignedCount A τ {j, i} = 1 := Finset.pair_comm i j ▸ hmij
      rw [detailedAssignedProfile_reindex]
      simp [permOfTriple, hmi, hmj, hmk, hmji, hmik, hmjk, hS3]
  · have h252' := h252
    rw [aggregateAssignedProfile_def] at h252'
    obtain ⟨hS1, hrest⟩ := Prod.ext_iff.mp h252'
    obtain ⟨hS2, hS3⟩ := Prod.ext_iff.mp hrest
    dsimp only at hS1 hS2 hS3
    rw [assignedSizeCount_three_three] at hS3
    obtain ⟨i, j, k, hij, hik, hjk, hmi, hmj, hmk⟩ := exists_triple_of_two_singletons hS1
    have hp_ij_le1 : assignedCount A τ {i, j} ≤ 1 := by
      have hh := assignedCount_pair_heredity A τ hij; omega
    have hp_ik_le2 : assignedCount A τ {i, k} ≤ 2 :=
      (assignedCount_le_card A τ {i, k}).trans_eq (Finset.card_pair hik)
    have hp_jk_le2 : assignedCount A τ {j, k} ≤ 2 :=
      (assignedCount_le_card A τ {j, k}).trans_eq (Finset.card_pair hjk)
    have hS2_decomp := assignedSizeCount_two_eq_of_triple A τ hij hik hjk
    have hmij : assignedCount A τ {i, j} = 1 := by omega
    have hmik : assignedCount A τ {i, k} = 2 := by omega
    have hmjk : assignedCount A τ {j, k} = 2 := by omega
    refine ⟨permOfTriple hij hik hjk, Or.inr (Or.inr ⟨h252, ?_⟩)⟩
    rw [detailedAssignedProfile_reindex]
    simp [permOfTriple, hmi, hmj, hmk, hmij, hmik, hmjk, hS3]

/-- Up to index permutation, the detailed assigned profile of any full-capacity `3 × 3` real matrix
belongs to `classifiedDetailedProfiles` (Theorem 5.1). -/
theorem exists_perm_detailedAssignedProfile_mem_classified {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsFullCapacity A) (τ : AssignedSupportMap A) :
    ∃ σ : Equiv.Perm (Fin 3),
      detailedAssignedProfile (A.submatrix σ σ) (τ.reindex σ) ∈ classifiedDetailedProfiles := by
  obtain ⟨σ, h⟩ := exists_perm_detailedAssignedProfile_of_isFullCapacity hA τ
  refine ⟨σ, ?_⟩
  rw [classifiedDetailedProfiles_def]
  rcases h with ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, hd⟩ <;> simp [hd]

end Papers.arxiv_2607_23320
