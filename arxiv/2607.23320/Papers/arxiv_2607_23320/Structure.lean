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

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2607_23320.OrderTwo

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rich Pair Supports and Order-Three Structural Restrictions (`arXiv:2607.23320v1`, Section 3)

Complete formalization of Section 3 of Samir Adly (`arXiv:2607.23320v1`):
hereditary pair bounds from order `2` (Lemma 3.1), off-diagonal sign and diagonal-slope rules for
rich pair supports (Lemma 3.2), triangle-freeness of the rich-pair graph `G_2(A)` (Theorem 3.3),
Mantel's global pair-count bound `S_2 ≤ n.choose 2 + n ^ 2 / 4` and `S_2 ≤ 5` in order `3`
(Corollary 3.4), full-support uniqueness when all three singletons produce (Lemma 3.5), pair
annihilation adjacent to an active center and two rich pairs (Lemma 3.6), and the forbidden-interval
full-support bound `|Π_{Ind_3}(A)| ≤ 2` when two singletons and both rich pairs to the third index
produce (Lemma 3.7).

## Main declarations

- `Papers.arxiv_2607_23320.IsRichPair`, `Papers.arxiv_2607_23320.isRichPair_pair_iff`,
  `Papers.arxiv_2607_23320.isRichPair_of_assignedCount_eq_two`.
- `Papers.arxiv_2607_23320.assignedCount_pair_heredity`,
  `Papers.arxiv_2607_23320.two_mul_assignedSizeCount_one_add_two_le`.
- `Papers.arxiv_2607_23320.mul_offDiag_neg_and_div_diag_pos_of_isRichPair`,
  `Papers.arxiv_2607_23320.diag_ne_of_isRichPair`,
  `Papers.arxiv_2607_23320.offDiag_pos_and_neg_of_isRichPair_of_diag_lt`.
- `Papers.arxiv_2607_23320.richPairGraph`,
  `Papers.arxiv_2607_23320.cliqueFree_three_richPairGraph`,
  `Papers.arxiv_2607_23320.assignedSizeCount_two_le_choose_add_sq_div_four`,
  `Papers.arxiv_2607_23320.assignedSizeCount_two_le_five`.
- `Papers.arxiv_2607_23320.ncard_paretoSupportSpectrum_univ_le_one_of_forall_singleton`,
  `Papers.arxiv_2607_23320.paretoSupportSpectrum_pair_eq_empty_of_singleton_and_rich_pairs`,
  `Papers.arxiv_2607_23320.ncard_paretoSupportSpectrum_univ_le_two_of_singletons_zero_one`,
  `Papers.arxiv_2607_23320.ncard_paretoSupportSpectrum_univ_le_two_of_two_singletons`.

## Source correspondence

- `support_profiles_ArXiv.tex:622-623`: `IsRichPair`.
-  (`625-643`): `assignedCount_pair_heredity`,
  `two_mul_assignedSizeCount_one_add_two_le`.
-  (`645-662`): `mul_offDiag_neg_and_div_diag_pos_of_isRichPair`,
  `diag_ne_of_isRichPair`, `offDiag_pos_and_neg_of_isRichPair_of_diag_lt`.
-  (`664-688`) and  (`690-724`):
  `richPairGraph`, `cliqueFree_three_richPairGraph`,
  `assignedSizeCount_two_le_choose_add_sq_div_four`, `assignedSizeCount_two_le_five`.
-  (`726-755`),  (`757-773`), and
   (`775-880`): Lemmas 3.5, 3.6, and 3.7.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23320

open Matrix Polynomial

/-! ### 1. Rich pair supports -/

/-- A pair support `J` (`|J| = 2`) is **rich** for `A` if it produces `2` distinct Pareto
eigenvalues. -/
def IsRichPair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (J : Finset (Fin n)) : Prop :=
  J.card = 2 ∧ (A.paretoSupportSpectrum J).ncard = 2

theorem isRichPair_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (J : Finset (Fin n)) :
    IsRichPair A J ↔ J.card = 2 ∧ (A.paretoSupportSpectrum J).ncard = 2 := Iff.rfl

@[simp, grind =]
theorem isRichPair_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {J : Finset (Fin n)} :
    IsRichPair A J ↔ J.card = 2 ∧ (A.paretoSupportSpectrum J).ncard = 2 := Iff.rfl

/-- For distinct indices `i ≠ j`, `{i, j}` is rich if and only if `p_{i, j}(A) = 2`. -/
theorem isRichPair_pair_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n} (hij : i ≠ j) :
    IsRichPair A {i, j} ↔ (A.paretoSupportSpectrum {i, j}).ncard = 2 := by
  rw [isRichPair_iff, Finset.card_pair hij]
  simp

/-- If `{i, j}` is a rich pair support, then `i ≠ j`. -/
theorem IsRichPair.ne {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n}
    (h : IsRichPair A {i, j}) : i ≠ j := by
  rintro rfl
  have hcard := h.1
  simp at hcard

/-- Symmetry of rich pair supports `{i, j} = {j, i}`. -/
theorem IsRichPair.symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n}
    (h : IsRichPair A {i, j}) : IsRichPair A {j, i} :=
  Finset.pair_comm i j ▸ h

/-- Any pair support `J` (`|J| = 2`) with assigned multiplicity `m_J(A, τ) = 2` is rich. -/
theorem isRichPair_of_assignedCount_eq_two {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {τ : AssignedSupportMap A} {J : Finset (Fin n)} (hJ : J.card = 2)
    (hm : assignedCount A τ J = 2) : IsRichPair A J :=
  ⟨hJ, le_antisymm ((A.ncard_paretoSupportSpectrum_le_card J).trans_eq hJ)
    (hm ▸ assignedCount_le_ncard_paretoSupportSpectrum A τ J)⟩

/-! ### 2. Hereditary bounds from order `2` (Lemma 3.1) -/

private def pairEmbedding {n : ℕ} {i j : Fin n} (hij : i ≠ j) : Fin 2 ↪ Fin n :=
  ⟨![i, j], fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact (hij hab).elim | exact (hij hab.symm).elim⟩

private lemma pairEmbedding_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    pairEmbedding hij 0 = i := rfl

private lemma pairEmbedding_one {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    pairEmbedding hij 1 = j := rfl

private lemma map_zero_pairEmbedding {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ({0} : Finset (Fin 2)).map (pairEmbedding hij) = {i} := by
  ext x; simp [pairEmbedding_zero]

private lemma map_one_pairEmbedding {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ({1} : Finset (Fin 2)).map (pairEmbedding hij) = {j} := by
  ext x; simp [pairEmbedding_one]

private lemma map_univ_pairEmbedding {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (Finset.univ : Finset (Fin 2)).map (pairEmbedding hij) = {i, j} := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a
    · exact Or.inl (pairEmbedding_zero hij)
    · exact Or.inr (pairEmbedding_one hij)
  · rintro (rfl | rfl)
    · exact ⟨0, pairEmbedding_zero hij⟩
    · exact ⟨1, pairEmbedding_one hij⟩

/-- Hereditary pair bound `m_i + m_j + m_{i, j} ≤ 3` for any pair `{i, j} ⊆ Fin 3` (Lemma 3.1). -/
theorem assignedCount_pair_heredity (A : Matrix (Fin 3) (Fin 3) ℝ) (τ : AssignedSupportMap A)
    {i j : Fin 3} (hij : i ≠ j) :
    assignedCount A τ {i} + assignedCount A τ {j} + assignedCount A τ {i, j} ≤ 3 := by
  let e := pairEmbedding hij
  let S_i : Set A.paretoSpectrum := {μ | τ μ = {i}}
  let S_j : Set A.paretoSpectrum := {μ | τ μ = {j}}
  let S_ij : Set A.paretoSpectrum := {μ | τ μ = {i, j}}
  have hne_ij : ({i} : Finset (Fin 3)) ≠ {j} := fun h ↦
    hij (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self i))
  have hne_pair : ∀ x : Fin 3, ({x} : Finset (Fin 3)) ≠ {i, j} := fun x h ↦ by
    have hc := congrArg Finset.card h
    rw [Finset.card_singleton, Finset.card_pair hij] at hc; omega
  have hd_ij : Disjoint S_i S_j :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne_ij (h1.symm.trans h2)
  have hd_u_ij : Disjoint (S_i ∪ S_j) S_ij :=
    Set.disjoint_left.mpr fun _ h12 h3 ↦
      h12.elim (fun h1 ↦ hne_pair i (h1.symm.trans h3)) (fun h2 ↦ hne_pair j (h2.symm.trans h3))
  have hsum_eq : assignedCount A τ {i} + assignedCount A τ {j} + assignedCount A τ {i, j} =
      ((S_i ∪ S_j) ∪ S_ij).ncard := by
    rw [assignedCount_def, assignedCount_def, assignedCount_def,
      Set.ncard_union_eq hd_u_ij (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hd_ij (Set.toFinite _) (Set.toFinite _)]
  have himg_sub : Subtype.val '' ((S_i ∪ S_j) ∪ S_ij) ⊆ (A.submatrix e e).paretoSpectrum := by
    rintro _ ⟨μ, (h1 | h2) | h3, rfl⟩
    · have hp : A.ProducesPareto (({0} : Finset (Fin 2)).map e) μ.1 := by
        rw [map_zero_pairEmbedding hij, ← h1]; exact τ.producesPareto μ
      exact (A.submatrix e e).mem_paretoSpectrum_iff.mpr
        ((A.submatrix e e).isParetoEigenvalue_iff_exists_producesPareto.mpr
          ⟨{0}, hp.submatrix_embedding e⟩)
    · have hp : A.ProducesPareto (({1} : Finset (Fin 2)).map e) μ.1 := by
        rw [map_one_pairEmbedding hij, ← h2]; exact τ.producesPareto μ
      exact (A.submatrix e e).mem_paretoSpectrum_iff.mpr
        ((A.submatrix e e).isParetoEigenvalue_iff_exists_producesPareto.mpr
          ⟨{1}, hp.submatrix_embedding e⟩)
    · have hp : A.ProducesPareto ((Finset.univ : Finset (Fin 2)).map e) μ.1 := by
        rw [map_univ_pairEmbedding hij, ← h3]; exact τ.producesPareto μ
      exact (A.submatrix e e).mem_paretoSpectrum_iff.mpr
        ((A.submatrix e e).isParetoEigenvalue_iff_exists_producesPareto.mpr
          ⟨Finset.univ, hp.submatrix_embedding e⟩)
  rw [hsum_eq, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact (Set.ncard_le_ncard himg_sub (A.submatrix e e).finite_paretoSpectrum).trans
    ((ncard_paretoSpectrum_le_paretoCapacity (A.submatrix e e)).trans_eq paretoCapacity_two)

/-- Aggregate hereditary inequality `2 S_1 + S_2 ≤ 9` in order `3` (Lemma 3.1). -/
theorem two_mul_assignedSizeCount_one_add_two_le (A : Matrix (Fin 3) (Fin 3) ℝ)
    (τ : AssignedSupportMap A) :
    2 * assignedSizeCount A τ 1 + assignedSizeCount A τ 2 ≤ 9 := by
  have h01 := assignedCount_pair_heredity A τ (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := assignedCount_pair_heredity A τ (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := assignedCount_pair_heredity A τ (show (1 : Fin 3) ≠ 2 by decide)
  rw [assignedSizeCount_three_one, assignedSizeCount_three_two]
  omega

/-! ### 3. Sign rules for rich pair supports (Lemma 3.2) -/

/-- Sign and diagonal-slope rule imposed by a rich pair support `{i, j}` (Lemma 3.2):
`A i j * A j i < 0` and `0 < (A j j - A i i) / A i j`. -/
theorem mul_offDiag_neg_and_div_diag_pos_of_isRichPair {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {i j : Fin n} (h : IsRichPair A {i, j}) :
    A i j * A j i < 0 ∧ 0 < (A j j - A i i) / A i j := by
  have hij : i ≠ j := h.ne
  obtain ⟨μ₁, μ₂, hne, hset⟩ := Set.ncard_eq_two.mp h.2
  let e := pairEmbedding hij
  have h₁ : (A.submatrix e e).ProducesPareto Finset.univ μ₁ := by
    have hp : A.ProducesPareto ((Finset.univ : Finset (Fin 2)).map e) μ₁ := by
      rw [map_univ_pairEmbedding hij]
      exact A.mem_paretoSupportSpectrum_iff.mp (hset ▸ Set.mem_insert μ₁ {μ₂})
    exact hp.submatrix_embedding e
  have h₂ : (A.submatrix e e).ProducesPareto Finset.univ μ₂ := by
    have hp : A.ProducesPareto ((Finset.univ : Finset (Fin 2)).map e) μ₂ := by
      rw [map_univ_pairEmbedding hij]
      exact A.mem_paretoSupportSpectrum_iff.mp
        (hset ▸ Set.mem_insert_of_mem μ₁ (Set.mem_singleton μ₂))
    exact hp.submatrix_embedding e
  have hres := mul_neg_and_div_pos_of_producesPareto_univ_ne h₁ h₂ hne
  simpa only [submatrix_apply, e, pairEmbedding_zero, pairEmbedding_one] using hres

/-- If `{i, j}` is a rich pair support of `A`, then the diagonal entries `A i i` and `A j j` are
distinct (Lemma 3.2). -/
theorem diag_ne_of_isRichPair {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n}
    (h : IsRichPair A {i, j}) : A i i ≠ A j j := by
  intro heq
  have hdiv := (mul_offDiag_neg_and_div_diag_pos_of_isRichPair h).2
  simp [heq] at hdiv

/-- If `{i, j}` is rich and `A i i < A j j`, then `0 < A i j` and `A j i < 0` (Lemma 3.2). -/
theorem offDiag_pos_and_neg_of_isRichPair_of_diag_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {i j : Fin n} (h : IsRichPair A {i, j}) (hlt : A i i < A j j) :
    0 < A i j ∧ A j i < 0 := by
  obtain ⟨hmul, hdiv⟩ := mul_offDiag_neg_and_div_diag_pos_of_isRichPair h
  have haij_pos : 0 < A i j := by
    by_contra hle
    have hnonpos : (A j j - A i i) / A i j ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlt.le) (not_lt.mp hle)
    linarith
  exact ⟨haij_pos, by nlinarith⟩

/-! ### 4. Triangle-freeness of the rich-pair graph and Mantel bound (Theorem 3.3, Corollary 3.4) -/

/-- The **rich-pair graph** `G_2(A)` on vertex set `Fin n`, whose edges are the rich pair supports
`{i, j}` of `A`. -/
def richPairGraph {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ IsRichPair A {i, j}
  symm := ⟨fun _ _ ⟨hne, hr⟩ ↦ ⟨hne.symm, hr.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
theorem richPairGraph_adj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (richPairGraph A).Adj i j ↔ i ≠ j ∧ IsRichPair A {i, j} := Iff.rfl

private lemma sum_coe_pair {α : Type*} [DecidableEq α] {i j : α} (hij : i ≠ j)
    (g : ↥({i, j} : Finset α) → ℝ) :
    (∑ x : ↥({i, j} : Finset α), g x) =
      g ⟨i, Finset.mem_insert_self i {j}⟩ +
        g ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩ := by
  let f : α → ℝ := fun x ↦ if hx : x ∈ ({i, j} : Finset α) then g ⟨x, hx⟩ else 0
  have h1 : (∑ x : ↥({i, j} : Finset α), g x) = ∑ x : ↥({i, j} : Finset α), f x.1 :=
    Finset.sum_congr rfl fun x _ ↦ by
      dsimp only [f]; split_ifs with h
      · rfl
      · exact (h x.2).elim
  rw [h1, Finset.sum_coe_sort ({i, j} : Finset α) f, Finset.sum_pair hij]; simp [f]

private lemma not_producesPareto_pair_of_neg_outside_row {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {i j k : Fin n} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (haki : A k i < 0) (hakj : A k j < 0) {μ : ℝ} :
    ¬ A.ProducesPareto {i, j} μ := by
  intro hprod
  obtain ⟨_, u, hu_pos, _, hslack⟩ := A.producesPareto_iff.mp hprod
  have hk_compl : k ∈ ({i, j} : Finset (Fin n))ᶜ :=
    Finset.mem_compl.mpr (by simp [hki, hkj])
  have hrow := hslack ⟨k, hk_compl⟩
  simp only [mulVec, dotProduct, submatrix_apply] at hrow
  rw [sum_coe_pair hij] at hrow
  have h1 : A k i * u ⟨i, Finset.mem_insert_self i {j}⟩ < 0 :=
    mul_neg_of_neg_of_pos haki (hu_pos _)
  have h2 : A k j * u ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩ < 0 :=
    mul_neg_of_neg_of_pos hakj (hu_pos _)
  linarith

private lemma not_all_three_rich_ordered {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {i j k : Fin n}
    (hij : IsRichPair A {i, j}) (hik : IsRichPair A {i, k}) (hjk : IsRichPair A {j, k})
    (h1 : A i i < A j j) (h2 : A j j < A k k) : False := by
  have haki : A k i < 0 := (offDiag_pos_and_neg_of_isRichPair_of_diag_lt hik (h1.trans h2)).2
  have hakj : A k j < 0 := (offDiag_pos_and_neg_of_isRichPair_of_diag_lt hjk h2).2
  have hki : k ≠ i := fun h ↦ by subst h; linarith
  have hkj : k ≠ j := fun h ↦ by subst h; linarith
  obtain ⟨μ, hμ⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hij.2]; norm_num)
  exact not_producesPareto_pair_of_neg_outside_row hij.ne hki hkj haki hakj
    (A.mem_paretoSupportSpectrum_iff.mp hμ)

/-- The rich-pair graph `G_2(A)` of any `n × n` real matrix `A` is triangle-free (Theorem 3.3). -/
theorem cliqueFree_three_richPairGraph {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (richPairGraph A).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  have hr_ab : IsRichPair A {a, b} := hab.2
  have hr_ac : IsRichPair A {a, c} := hac.2
  have hr_bc : IsRichPair A {b, c} := hbc.2
  rcases lt_or_gt_of_ne (diag_ne_of_isRichPair hr_ab) with hab_lt | hba_lt
  · rcases lt_or_gt_of_ne (diag_ne_of_isRichPair hr_bc) with hbc_lt | hcb_lt
    · exact not_all_three_rich_ordered hr_ab hr_ac hr_bc hab_lt hbc_lt
    · rcases lt_or_gt_of_ne (diag_ne_of_isRichPair hr_ac) with hac_lt | hca_lt
      · exact not_all_three_rich_ordered hr_ac hr_ab hr_bc.symm hac_lt hcb_lt
      · exact not_all_three_rich_ordered hr_ac.symm hr_bc.symm hr_ab hca_lt hab_lt
  · rcases lt_or_gt_of_ne (diag_ne_of_isRichPair hr_ac) with hac_lt | hca_lt
    · exact not_all_three_rich_ordered hr_ab.symm hr_bc hr_ac hba_lt hac_lt
    · rcases lt_or_gt_of_ne (diag_ne_of_isRichPair hr_bc) with hbc_lt | hcb_lt
      · exact not_all_three_rich_ordered hr_bc hr_ab.symm hr_ac.symm hbc_lt hca_lt
      · exact not_all_three_rich_ordered hr_bc.symm hr_ac.symm hr_ab.symm hcb_lt hba_lt

/-- Global Mantel bound on pair-support multiplicities `S_2(A, τ) ≤ n.choose 2 + n ^ 2 / 4`
(Corollary 3.4). -/
theorem assignedSizeCount_two_le_choose_add_sq_div_four {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (τ : AssignedSupportMap A) :
    assignedSizeCount A τ 2 ≤ n.choose 2 + n ^ 2 / 4 := by
  classical
  let P : Finset (Finset (Fin n)) := Finset.univ.filter fun J : Finset (Fin n) ↦ J.card = 2
  have hP_eq : P = (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    ext J; simp [P, Finset.mem_powersetCard]
  have hP_card : P.card = n.choose 2 := by
    rw [hP_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hterm : ∀ J ∈ P, assignedCount A τ J ≤ 1 + if IsRichPair A J then 1 else 0 := by
    intro J hJ
    have hcardJ : J.card = 2 := (Finset.mem_filter.mp hJ).2
    have hm_le := assignedCount_le_ncard_paretoSupportSpectrum A τ J
    have hp_le := (A.ncard_paretoSupportSpectrum_le_card J).trans_eq hcardJ
    split_ifs with hr
    · omega
    · have hp_ne : (A.paretoSupportSpectrum J).ncard ≠ 2 := fun h2 ↦ hr ⟨hcardJ, h2⟩
      omega
  have hsum_le : assignedSizeCount A τ 2 ≤ n.choose 2 + (P.filter (IsRichPair A)).card := by
    rw [assignedSizeCount_def]
    calc
      ∑ J ∈ P, assignedCount A τ J ≤
          ∑ J ∈ P, (1 + if IsRichPair A J then 1 else 0) := Finset.sum_le_sum hterm
      _ = ∑ _ ∈ P, 1 + ∑ J ∈ P, (if IsRichPair A J then 1 else 0) := Finset.sum_add_distrib
      _ = n.choose 2 + (P.filter (IsRichPair A)).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, hP_card, ← Finset.card_filter]
  have hrich_sub : P.filter (IsRichPair A) ⊆
      (richPairGraph A).edgeFinset.image Sym2.toFinset := by
    intro J hJ
    obtain ⟨hJP, hrJ⟩ := Finset.mem_filter.mp hJ
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hJP).2
    exact Finset.mem_image.mpr ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr ⟨hij, hrJ⟩, by ext x; simp⟩
  have hrich_le_edges : (P.filter (IsRichPair A)).card ≤ (richPairGraph A).edgeFinset.card :=
    (Finset.card_le_card hrich_sub).trans Finset.card_image_le
  have hedges_le : (richPairGraph A).edgeFinset.card ≤ n ^ 2 / 4 := by
    have ht := (cliqueFree_three_richPairGraph A).card_edgeFinset_le
    rwa [Fintype.card_fin, SimpleGraph.turanNumber_two] at ht
  omega

/-- In order `3`, at most `5` Pareto eigenvalues can be assigned to pair supports: `S_2 ≤ 5`
(Corollary 3.4). -/
theorem assignedSizeCount_two_le_five (A : Matrix (Fin 3) (Fin 3) ℝ) (τ : AssignedSupportMap A) :
    assignedSizeCount A τ 2 ≤ 5 :=
  (assignedSizeCount_two_le_choose_add_sq_div_four A τ).trans (by decide)

/-! ### 5. Full-support uniqueness when all three singletons produce (Lemma 3.5) -/

private lemma le_of_offDiag_nonneg_pos_eigenvector {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hoff : ∀ i j : Fin 3, i ≠ j → 0 ≤ A i j) {x y : Fin 3 → ℝ} {μ₁ μ₂ : ℝ}
    (hx : ∀ i, 0 < x i) (hAx : A *ᵥ x = μ₁ • x)
    (hy : ∀ i, 0 < y i) (hAy : A *ᵥ y = μ₂ • y) :
    μ₂ ≤ μ₁ := by
  let r : Fin 3 → ℝ := fun i ↦ y i / x i
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  have hrm_pos : 0 < r m := div_pos (hy m) (hx m)
  have hym_eq : y m = r m * x m := (div_mul_cancel₀ (y m) (hx m).ne').symm
  have hterm : ∀ j : Fin 3, A m j * y j ≤ r m * (A m j * x j) := by
    intro j
    by_cases hjm : j = m
    · subst hjm; rw [hym_eq]; ring_nf; rfl
    · have hyj_le : y j ≤ r m * x j := by
        calc
          y j = (y j / x j) * x j := (div_mul_cancel₀ (y j) (hx j).ne').symm
          _ ≤ r m * x j := mul_le_mul_of_nonneg_right (hm_max j (Finset.mem_univ j)) (hx j).le
      calc
        A m j * y j ≤ A m j * (r m * x j) :=
          mul_le_mul_of_nonneg_left hyj_le (hoff m j (Ne.symm hjm))
        _ = r m * (A m j * x j) := by ring
  have hrow_y : ∑ j : Fin 3, A m j * y j = μ₂ * (r m * x m) := by
    have h := congrFun hAy m
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [h, hym_eq]
  have hrow_x : ∑ j : Fin 3, r m * (A m j * x j) = r m * (μ₁ * x m) := by
    rw [← Finset.mul_sum]
    have h := congrFun hAx m
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [h]
  have hsum_le : μ₂ * (r m * x m) ≤ r m * (μ₁ * x m) := by
    rw [← hrow_y, ← hrow_x]
    exact Finset.sum_le_sum fun j _ ↦ hterm j
  nlinarith [mul_pos hrm_pos (hx m)]

/-- If all `3` singleton supports of `A : Matrix (Fin 3) (Fin 3) ℝ` produce Pareto eigenvalues,
then the full support produces at most `1` Pareto eigenvalue (Lemma 3.5). -/
theorem ncard_paretoSupportSpectrum_univ_le_one_of_forall_singleton (A : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ i : Fin 3, (A.paretoSupportSpectrum {i}).Nonempty) :
    (A.paretoSupportSpectrum Finset.univ).ncard ≤ 1 := by
  have hoff : ∀ i j : Fin 3, i ≠ j → 0 ≤ A i j := by
    intro i j hij
    obtain ⟨μ, hμ⟩ := h j
    exact ((A.producesPareto_singleton_iff j μ).mp
      (A.mem_paretoSupportSpectrum_iff.mp hμ)).2 i hij
  by_cases hne : (A.paretoSupportSpectrum Finset.univ).Nonempty
  · obtain ⟨μ₁, hμ₁⟩ := hne
    obtain ⟨x, hx, hAx⟩ := (A.producesPareto_univ_iff μ₁).mp
      (A.mem_paretoSupportSpectrum_iff.mp hμ₁)
    have heq : A.paretoSupportSpectrum Finset.univ = {μ₁} := by
      refine Set.Subset.antisymm (fun μ₂ hμ₂ ↦ ?_) (Set.singleton_subset_iff.mpr hμ₁)
      obtain ⟨y, hy, hAy⟩ := (A.producesPareto_univ_iff μ₂).mp
        (A.mem_paretoSupportSpectrum_iff.mp hμ₂)
      exact Set.mem_singleton_iff.mpr (le_antisymm
        (le_of_offDiag_nonneg_pos_eigenvector hoff hx hAx hy hAy)
        (le_of_offDiag_nonneg_pos_eigenvector hoff hy hAy hx hAx))
    rw [heq, Set.ncard_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    omega

/-! ### 6. Active singleton center adjacent to two rich pairs (Lemma 3.6) -/

/-- If `{i, j, k} = Fin 3`, `{i}` produces a Pareto eigenvalue, and both `{i, j}` and `{i, k}` are
rich pair supports, then `{j, k}` produces no Pareto eigenvalue (Lemma 3.6). -/
theorem paretoSupportSpectrum_pair_eq_empty_of_singleton_and_rich_pairs
    (A : Matrix (Fin 3) (Fin 3) ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : (A.paretoSupportSpectrum {i}).Nonempty)
    (h1 : IsRichPair A {i, j}) (h2 : IsRichPair A {i, k}) :
    A.paretoSupportSpectrum {j, k} = ∅ := by
  obtain ⟨μ₀, hμ₀⟩ := hi
  have hslack := ((A.producesPareto_singleton_iff i μ₀).mp
    (A.mem_paretoSupportSpectrum_iff.mp hμ₀)).2
  have haji_nn : 0 ≤ A j i := hslack j hij.symm
  have haki_nn : 0 ≤ A k i := hslack k hik.symm
  have haij_neg : A i j < 0 := by
    nlinarith [(mul_offDiag_neg_and_div_diag_pos_of_isRichPair h1).1]
  have haik_neg : A i k < 0 := by
    nlinarith [(mul_offDiag_neg_and_div_diag_pos_of_isRichPair h2).1]
  ext μ
  simp only [mem_paretoSupportSpectrum_iff, Set.mem_empty_iff_false, iff_false]
  exact not_producesPareto_pair_of_neg_outside_row hjk hij hik haij_neg haik_neg

/-! ### 7. Forbidden-interval obstruction for full support (Lemma 3.7) -/

private lemma inv_diagonal_of_pos_fin_three {d : Fin 3 → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal d⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  have h1 : (fun i ↦ d⁻¹ i * d i) = 1 := funext fun i ↦ inv_mul_cancel₀ (hd i).ne'
  rw [h1, Matrix.diagonal_one']

private lemma isRoot_charpoly_of_producesPareto_univ_three {B : Matrix (Fin 3) (Fin 3) ℝ} {μ : ℝ}
    (h : B.ProducesPareto Finset.univ μ) : B.charpoly.IsRoot μ := by
  let e : ↥(Finset.univ : Finset (Fin 3)) ≃ Fin 3 :=
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hr := isRoot_charpoly_of_producesPareto h
  have hsub : B.submatrix (Subtype.val : ↥(Finset.univ : Finset (Fin 3)) → Fin 3) Subtype.val =
      Matrix.reindex e.symm e.symm B := rfl
  rwa [hsub, Matrix.charpoly_reindex] at hr

private lemma ncard_univ_le_two_of_forbidden_root {B : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ}
    (hc_root : B.charpoly.IsRoot c) (hc_forb : ¬ B.ProducesPareto Finset.univ c) :
    (B.paretoSupportSpectrum Finset.univ).ncard ≤ 2 := by
  classical
  have hp_ne : B.charpoly ≠ 0 := B.charpoly_monic.ne_zero
  have hdeg : B.charpoly.natDegree = 3 := by simp [Matrix.charpoly_natDegree_eq_dim]
  let R : Finset ℝ := B.charpoly.roots.toFinset
  have hc_mem : c ∈ R := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr hc_root)
  have hR_card : R.card ≤ 3 :=
    (Multiset.toFinset_card_le B.charpoly.roots).trans
      ((Polynomial.card_roots' B.charpoly).trans_eq hdeg)
  have hsub : B.paretoSupportSpectrum Finset.univ ⊆ ↑(R.erase c) := by
    intro μ hμ
    have hprod : B.ProducesPareto Finset.univ μ := B.mem_paretoSupportSpectrum_iff.mp hμ
    exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun heq ↦ hc_forb (heq ▸ hprod),
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr
        (isRoot_charpoly_of_producesPareto_univ_three hprod))⟩)
  calc
    (B.paretoSupportSpectrum Finset.univ).ncard ≤ (↑(R.erase c) : Set ℝ).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (R.erase c).card := Set.ncard_coe_finset _
    _ = R.card - 1 := Finset.card_erase_of_mem hc_mem
    _ ≤ 2 := by omega

private lemma zero_mem_uIcc_of_mul_nonpos {x y : ℝ} (h : x * y ≤ 0) :
    (0 : ℝ) ∈ Set.uIcc x y := by
  rw [Set.mem_uIcc]
  rcases le_or_gt x 0 with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · exact Or.inl ⟨hx, hy⟩
  · have hx0 : x = 0 := le_antisymm hx (by
      by_contra hneg; linarith [mul_pos_of_neg_of_neg (lt_of_not_ge hneg) hy])
    exact Or.inr ⟨hy.le, hx0.ge⟩
  · have hy0 : y = 0 := le_antisymm (by
      by_contra hpos; linarith [mul_pos hx (lt_of_not_ge hpos)]) hy
    exact Or.inr ⟨hy0.le, hx.le⟩
  · exact Or.inr ⟨hy.le, hx.le⟩

private def normalForm3 (a b p r u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![a, p, -1], ![r, b, -1], ![u, v, 0]]

private lemma ratio_normalForm3_zero_two {a b p r u v μ : ℝ}
    (h : (normalForm3 a b p r u v).ProducesPareto {0, 2} μ) :
    ∃ z : ℝ, 0 < z ∧ a - z = μ ∧ z ^ 2 - a * z + u = 0 ∧ z ≤ r := by
  obtain ⟨_, w, hw_pos, heig, hslack⟩ := (normalForm3 a b p r u v).producesPareto_iff.mp h
  let i0 : ↥({0, 2} : Finset (Fin 3)) := ⟨0, by decide⟩
  let i2 : ↥({0, 2} : Finset (Fin 3)) := ⟨2, by decide⟩
  have hw0_pos : 0 < w i0 := hw_pos i0
  have hw0_ne : w i0 ≠ 0 := hw0_pos.ne'
  have he0 := congrFun heig i0
  have he2 := congrFun heig i2
  have hs1 := hslack ⟨1, by decide⟩
  simp only [mulVec, dotProduct, submatrix_apply, Pi.smul_apply, smul_eq_mul] at he0 he2 hs1
  rw [sum_coe_pair (by decide)] at he0 he2 hs1
  change a * w i0 + (-1) * w i2 = μ * w i0 at he0
  change u * w i0 + 0 * w i2 = μ * w i2 at he2
  change 0 ≤ r * w i0 + (-1) * w i2 at hs1
  let z : ℝ := w i2 / w i0
  have hwz : z * w i0 = w i2 := div_mul_cancel₀ (w i2) hw0_ne
  have hμ : a - z = μ := by
    apply mul_right_cancel₀ hw0_ne
    calc
      (a - z) * w i0 = a * w i0 - z * w i0 := by ring
      _ = a * w i0 - w i2 := by rw [hwz]
      _ = μ * w i0 := by linarith
  have hu : u = μ * z := by
    apply mul_right_cancel₀ hw0_ne
    calc
      u * w i0 = μ * w i2 := by linarith
      _ = μ * (z * w i0) := by rw [hwz]
      _ = μ * z * w i0 := by ring
  have hzr : z ≤ r := le_of_mul_le_mul_right (by linarith [hwz, hs1]) hw0_pos
  refine ⟨z, div_pos (hw_pos i2) hw0_pos, hμ, ?_, hzr⟩
  calc
    z ^ 2 - a * z + u = -(a - z) * z + u := by ring
    _ = -μ * z + μ * z := by rw [hμ, hu]
    _ = 0 := by ring

private lemma nonneg_F_of_isRichPair_zero_two {a b p r u v : ℝ}
    (hr02 : IsRichPair (normalForm3 a b p r u v) {0, 2}) :
    0 ≤ r ^ 2 - a * r + u := by
  obtain ⟨μ₁, μ₂, hne, hset⟩ := Set.ncard_eq_two.mp hr02.2
  have hp₁ := (normalForm3 a b p r u v).mem_paretoSupportSpectrum_iff.mp
    (hset ▸ Set.mem_insert μ₁ {μ₂})
  have hp₂ := (normalForm3 a b p r u v).mem_paretoSupportSpectrum_iff.mp
    (hset ▸ Set.mem_insert_of_mem μ₁ (Set.mem_singleton μ₂))
  obtain ⟨z₁, _, hμ₁, hq₁, hle₁⟩ := ratio_normalForm3_zero_two hp₁
  obtain ⟨z₂, _, hμ₂, hq₂, hle₂⟩ := ratio_normalForm3_zero_two hp₂
  have hz_ne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (by linarith)
  have ha_eq : z₁ + z₂ - a = 0 := mul_left_cancel₀ hz_ne (by nlinarith [hq₁, hq₂])
  have hu_eq : u = z₁ * z₂ := by nlinarith [hq₁, ha_eq]
  have hfac : r ^ 2 - a * r + u = (r - z₁) * (r - z₂) := by nlinarith [ha_eq, hu_eq]
  rw [hfac]
  exact mul_nonneg (sub_nonneg.mpr hle₁) (sub_nonneg.mpr hle₂)

private lemma nonneg_G_of_isRichPair_one_two {a b p r u v : ℝ}
    (hr12 : IsRichPair (normalForm3 a b p r u v) {1, 2}) :
    0 ≤ p ^ 2 - b * p + v := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hsub : (normalForm3 a b p r u v).submatrix σ σ = normalForm3 b a r p v u := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hmap : ({0, 2} : Finset (Fin 3)).map σ.toEmbedding = {1, 2} := by decide
  have hr02' : IsRichPair (normalForm3 b a r p v u) {0, 2} := by
    rw [isRichPair_pair_iff (by decide), ← hsub, paretoSupportSpectrum_submatrix_equiv, hmap]
    exact hr12.2
  exact nonneg_F_of_isRichPair_zero_two hr02'

private lemma eval_charpoly_normalForm3 (a b p r u v t : ℝ) :
    (normalForm3 a b p r u v).charpoly.eval t =
      (t - a) * (t - b) * t + (t - a) * v - p * r * t + p * u + r * v + (t - b) * u := by
  rw [Matrix.eval_charpoly]
  have hmat : Matrix.scalar (Fin 3) t - normalForm3 a b p r u v =
      Matrix.of ![![t - a, -p, 1], ![-r, t - b, 1], ![-u, -v, t]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [normalForm3]
  rw [hmat, Matrix.det_fin_three]
  change (t - a) * (t - b) * t - (t - a) * 1 * (-v) - (-p) * (-r) * t +
      (-p) * 1 * (-u) + 1 * (-r) * (-v) - 1 * (t - b) * (-u) = _
  ring

private lemma ncard_univ_normalForm3_le_two {a b p r u v : ℝ}
    (hr02 : IsRichPair (normalForm3 a b p r u v) {0, 2})
    (hr12 : IsRichPair (normalForm3 a b p r u v) {1, 2}) :
    ((normalForm3 a b p r u v).paretoSupportSpectrum Finset.univ).ncard ≤ 2 := by
  let B := normalForm3 a b p r u v
  let F := r ^ 2 - a * r + u
  let G := p ^ 2 - b * p + v
  let θ₁ := b - p
  let θ₂ := a - r
  have hF : 0 ≤ F := nonneg_F_of_isRichPair_zero_two hr02
  have hG : 0 ≤ G := nonneg_G_of_isRichPair_one_two hr12
  have heval1 : B.charpoly.eval θ₁ = (θ₁ - θ₂) * G := by
    dsimp only [B, θ₁, θ₂, G]; rw [eval_charpoly_normalForm3]; ring
  have heval2 : B.charpoly.eval θ₂ = (θ₂ - θ₁) * F := by
    dsimp only [B, θ₁, θ₂, F]; rw [eval_charpoly_normalForm3]; ring
  by_cases hθ : θ₁ = θ₂
  · have ha_eq : a = θ₁ + r := by dsimp only [θ₁, θ₂] at hθ ⊢; linarith
    have hb_eq : b = θ₁ + p := by dsimp only [θ₁]; ring
    by_cases hFG : F = 0 ∧ G = 0
    · obtain ⟨hF0, hG0⟩ := hFG
      have hu_eq : u = θ₁ * r := by
        calc
          u = a * r - r ^ 2 := by dsimp only [F] at hF0; linarith
          _ = (θ₁ + r) * r - r ^ 2 := by rw [ha_eq]
          _ = θ₁ * r := by ring
      have hv_eq : v = θ₁ * p := by
        calc
          v = b * p - p ^ 2 := by dsimp only [G] at hG0; linarith
          _ = (θ₁ + p) * p - p ^ 2 := by rw [hb_eq]
          _ = θ₁ * p := by ring
      have hsub : B.paretoSupportSpectrum Finset.univ ⊆ {θ₁, r + p} := by
        intro t ht
        have hroot : B.charpoly.eval t = 0 := isRoot_charpoly_of_producesPareto_univ_three
          (B.mem_paretoSupportSpectrum_iff.mp ht)
        have hfac : B.charpoly.eval t = (t - θ₁) ^ 2 * (t - (r + p)) := by
          dsimp only [B]; rw [eval_charpoly_normalForm3, ha_eq, hb_eq, hu_eq, hv_eq]; ring
        rw [hfac] at hroot
        rcases mul_eq_zero.mp hroot with hsq | hrp
        · exact Or.inl (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
        · exact Or.inr (sub_eq_zero.mp hrp)
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le θ₁ {r + p}).trans (by simp))
    · have hFG_pos : 0 < F + G := by by_contra hle; exact hFG ⟨by linarith, by linarith⟩
      have hrootθ : B.charpoly.IsRoot θ₁ := by
        rw [Polynomial.IsRoot.def, heval1, hθ, sub_self, zero_mul]
      refine ncard_univ_le_two_of_forbidden_root hrootθ fun hprod ↦ ?_
      obtain ⟨x, hx_pos, heig⟩ := (B.producesPareto_univ_iff θ₁).mp hprod
      have he0 := congrFun heig 0
      have he2 := congrFun heig 2
      simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] at he0 he2
      change a * x 0 + p * x 1 + (-1) * x 2 = θ₁ * x 0 at he0
      change u * x 0 + v * x 1 + 0 * x 2 = θ₁ * x 2 at he2
      have hlin : F * x 0 + G * x 1 = 0 := by
        have hF_eq : F = u - θ₁ * r := by dsimp only [F]; rw [ha_eq]; ring
        have hG_eq : G = v - θ₁ * p := by dsimp only [G]; rw [hb_eq]; ring
        have hx2 : x 2 = r * x 0 + p * x 1 := by rw [ha_eq] at he0; linarith
        rw [hx2] at he2
        rw [hF_eq, hG_eq]
        calc
          (u - θ₁ * r) * x 0 + (v - θ₁ * p) * x 1 =
              (u * x 0 + v * x 1 + 0 * (r * x 0 + p * x 1)) - θ₁ * (r * x 0 + p * x 1) := by ring
          _ = 0 := by rw [he2]; ring
      have hx0_pos : 0 < x 0 := hx_pos 0
      have hx1_pos : 0 < x 1 := hx_pos 1
      by_cases hF_pos : 0 < F
      · linarith [add_pos_of_pos_of_nonneg (mul_pos hF_pos hx0_pos) (mul_nonneg hG hx1_pos.le)]
      · have hG_pos : 0 < G := by linarith
        linarith [add_pos_of_nonneg_of_pos (mul_nonneg hF hx0_pos.le) (mul_pos hG_pos hx1_pos)]
  · have hprod_nonpos : B.charpoly.eval θ₁ * B.charpoly.eval θ₂ ≤ 0 := by
      rw [heval1, heval2]
      have hid : (θ₁ - θ₂) * G * ((θ₂ - θ₁) * F) = -((θ₁ - θ₂) ^ 2 * (F * G)) := by ring
      rw [hid]
      linarith [mul_nonneg (sq_nonneg (θ₁ - θ₂)) (mul_nonneg hF hG)]
    obtain ⟨c, hc_mem, hc_eval⟩ := intermediate_value_uIcc B.charpoly.continuousOn
      (zero_mem_uIcc_of_mul_nonpos hprod_nonpos)
    refine ncard_univ_le_two_of_forbidden_root hc_eval fun hprod ↦ ?_
    obtain ⟨x, hx_pos, heig⟩ := (B.producesPareto_univ_iff c).mp hprod
    have he0 := congrFun heig 0
    have he1 := congrFun heig 1
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] at he0 he1
    change a * x 0 + p * x 1 + (-1) * x 2 = c * x 0 at he0
    change r * x 0 + b * x 1 + (-1) * x 2 = c * x 1 at he1
    have hrel : (θ₂ - c) * x 0 = (θ₁ - c) * x 1 := by
      dsimp only [θ₁, θ₂]; linarith [he0, he1]
    have hc_prod : (c - θ₁) * (c - θ₂) ≤ 0 := by
      rcases Set.mem_uIcc.mp hc_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr h2)
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h2) (sub_nonneg.mpr h1)
    have hx0_pos : 0 < x 0 := hx_pos 0
    have hx1_pos : 0 < x 1 := hx_pos 1
    have hc2 : θ₂ - c = 0 := by
      have hsq_le : (θ₂ - c) ^ 2 * x 0 ≤ 0 := by
        calc
          (θ₂ - c) ^ 2 * x 0 = (θ₂ - c) * ((θ₂ - c) * x 0) := by ring
          _ = (θ₂ - c) * ((θ₁ - c) * x 1) := by rw [hrel]
          _ = ((c - θ₁) * (c - θ₂)) * x 1 := by ring
          _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc_prod hx1_pos.le
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (θ₂ - c)])
    have hc1 : θ₁ - c = 0 := by
      rw [hc2, zero_mul] at hrel
      exact (mul_eq_zero.mp hrel.symm).resolve_right hx1_pos.ne'
    exact hθ (by linarith)

/-- Forbidden-interval obstruction (Lemma 3.7): if singletons `{0}` and `{1}` produce Pareto
eigenvalues of `A : Matrix (Fin 3) (Fin 3) ℝ` and pairs `{0, 2}` and `{1, 2}` are rich, then the
full support produces at most `2` Pareto eigenvalues. -/
theorem ncard_paretoSupportSpectrum_univ_le_two_of_singletons_zero_one
    (A : Matrix (Fin 3) (Fin 3) ℝ)
    (h0 : (A.paretoSupportSpectrum {0}).Nonempty)
    (h1 : (A.paretoSupportSpectrum {1}).Nonempty)
    (hr02 : IsRichPair A {0, 2}) (hr12 : IsRichPair A {1, 2}) :
    (A.paretoSupportSpectrum Finset.univ).ncard ≤ 2 := by
  obtain ⟨μ₀, hμ₀⟩ := h0
  obtain ⟨μ₁, hμ₁⟩ := h1
  have ha20_nn : 0 ≤ A 2 0 :=
    ((A.producesPareto_singleton_iff 0 μ₀).mp
      (A.mem_paretoSupportSpectrum_iff.mp hμ₀)).2 2 (by decide)
  have ha21_nn : 0 ≤ A 2 1 :=
    ((A.producesPareto_singleton_iff 1 μ₁).mp
      (A.mem_paretoSupportSpectrum_iff.mp hμ₁)).2 2 (by decide)
  have ha02_neg : A 0 2 < 0 := by
    nlinarith [(mul_offDiag_neg_and_div_diag_pos_of_isRichPair hr02).1]
  have ha12_neg : A 1 2 < 0 := by
    nlinarith [(mul_offDiag_neg_and_div_diag_pos_of_isRichPair hr12).1]
  let d : Fin 3 → ℝ := ![-A 0 2, -A 1 2, 1]
  have hd : ∀ k : Fin 3, 0 < d k := by
    intro k; fin_cases k
    · simp [d]; linarith
    · simp [d]; linarith
    · simp [d]
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    (1 : ℝ) • (Matrix.diagonal d)⁻¹ * (A.submatrix (Equiv.refl (Fin 3)) (Equiv.refl (Fin 3))) *
      Matrix.diagonal d + (-A 2 2) • 1
  have hspec : ∀ J : Finset (Fin 3),
      (B.paretoSupportSpectrum J).ncard = (A.paretoSupportSpectrum J).ncard := by
    intro J
    have himg := paretoSupportSpectrum_smul_inv_diagonal_submatrix_add (Equiv.refl (Fin 3)) A
      hd zero_lt_one (-A 2 2) J
    have hmap : J.map (Equiv.refl (Fin 3)).toEmbedding = J := by ext x; simp
    rw [hmap] at himg
    dsimp only [B]
    rw [himg, Set.ncard_image_of_injective _ (fun x y h ↦ by linarith)]
  let a := A 0 0 - A 2 2
  let b := A 1 1 - A 2 2
  let p := (-A 0 2)⁻¹ * A 0 1 * (-A 1 2)
  let r := (-A 1 2)⁻¹ * A 1 0 * (-A 0 2)
  let u := A 2 0 * (-A 0 2)
  let v := A 2 1 * (-A 1 2)
  have hB_eq : B = normalForm3 a b p r u v := by
    have hinv := inv_diagonal_of_pos_fin_three hd
    have ha02_ne : A 0 2 ≠ 0 := ha02_neg.ne
    have ha12_ne : A 1 2 ≠ 0 := ha12_neg.ne
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, hinv, normalForm3, d, a, b, p, r, u, v]
    · field_simp [ha02_ne]; ring
    · field_simp [ha02_ne]
    · field_simp [ha12_ne]; ring
    · field_simp [ha12_ne]
  have hr02B : IsRichPair (normalForm3 a b p r u v) {0, 2} := by
    rw [isRichPair_pair_iff (by decide), ← hB_eq, hspec]; exact hr02.2
  have hr12B : IsRichPair (normalForm3 a b p r u v) {1, 2} := by
    rw [isRichPair_pair_iff (by decide), ← hB_eq, hspec]; exact hr12.2
  rw [← hspec Finset.univ, hB_eq]
  exact ncard_univ_normalForm3_le_two hr02B hr12B

/-- Relabeled forbidden-interval obstruction (Lemma 3.7) for pairwise distinct `i, j, k : Fin 3`:
if `{i}` and `{j}` produce Pareto eigenvalues and `{i, k}` and `{j, k}` are rich, then the full
support produces at most `2` Pareto eigenvalues. -/
theorem ncard_paretoSupportSpectrum_univ_le_two_of_two_singletons
    (A : Matrix (Fin 3) (Fin 3) ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : (A.paretoSupportSpectrum {i}).Nonempty)
    (hj : (A.paretoSupportSpectrum {j}).Nonempty)
    (hrik : IsRichPair A {i, k}) (hrjk : IsRichPair A {j, k}) :
    (A.paretoSupportSpectrum Finset.univ).ncard ≤ 2 := by
  let f : Fin 3 → Fin 3 := ![i, j, k]
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;>
      first | rfl | exact (hij hxy).elim | exact (hij hxy.symm).elim |
        exact (hik hxy).elim | exact (hik hxy.symm).elim |
        exact (hjk hxy).elim | exact (hjk hxy.symm).elim
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ0 : σ 0 = i := rfl
  have hσ1 : σ 1 = j := rfl
  have hσ2 : σ 2 = k := rfl
  have hm0 : ({0} : Finset (Fin 3)).map σ.toEmbedding = {i} := by ext x; simp [hσ0]
  have hm1 : ({1} : Finset (Fin 3)).map σ.toEmbedding = {j} := by ext x; simp [hσ1]
  have hm02 : ({0, 2} : Finset (Fin 3)).map σ.toEmbedding = {i, k} := by ext x; simp [hσ0, hσ2]
  have hm12 : ({1, 2} : Finset (Fin 3)).map σ.toEmbedding = {j, k} := by ext x; simp [hσ1, hσ2]
  have hmu : (Finset.univ : Finset (Fin 3)).map σ.toEmbedding = Finset.univ := by ext x; simp
  have h0' : ((A.submatrix σ σ).paretoSupportSpectrum {0}).Nonempty := by
    rwa [paretoSupportSpectrum_submatrix_equiv, hm0]
  have h1' : ((A.submatrix σ σ).paretoSupportSpectrum {1}).Nonempty := by
    rwa [paretoSupportSpectrum_submatrix_equiv, hm1]
  have hr02' : IsRichPair (A.submatrix σ σ) {0, 2} := by
    rw [isRichPair_pair_iff (by decide), paretoSupportSpectrum_submatrix_equiv, hm02]
    exact hrik.2
  have hr12' : IsRichPair (A.submatrix σ σ) {1, 2} := by
    rw [isRichPair_pair_iff (by decide), paretoSupportSpectrum_submatrix_equiv, hm12]
    exact hrjk.2
  have hres := ncard_paretoSupportSpectrum_univ_le_two_of_singletons_zero_one
    (A.submatrix σ σ) h0' h1' hr02' hr12'
  rwa [paretoSupportSpectrum_submatrix_equiv, hmu] at hres

end Papers.arxiv_2607_23320
