module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Pomeranz, "Caged Retractions of
   Polymatroids", arXiv:2608.17130, https://arxiv.org/abs/2608.17130. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17130.RetractionStructure

import Mathlib.Data.Fin.VecNotation

/-!
# Sections and Deletion-Then-Translation Embedded-Minor Sequences

This module formalizes the remainder of Section 3.3 of Ari Pomeranz, *Caged Retractions of
Polymatroids* (`arXiv:2608.17130`): the two-path retraction example, the bijection between
elementary deletion-then-translation sequences and global section vectors, the embedded-minor
realization of any section vector, and M-convexity of `sectionVectors`.

## Main declarations

- `isMConvexSetOfRank_simplex_iff`, `not_isMConvexSet_simplex_zero_one`, `example_retract_2_1`,
  `example_retract_two_paths`.
- `listCountVec`, `foldlElemRetract`, `IsElemDelSeq`, `IsElemTransSeq`, `IsDelThenTransSeq`,
  `ElemRetractSeqRel`, `ElemRetractSeq`.
- `sections_and_embedded_minors`, `description_of_embedded_minor`, `isMConvexSet_sectionVectors`.

## Source correspondence

In `Caged_Retraction.tex` (`arXiv:2608.17130`):
- Section 2.1 simplex nonemptiness boundary (`Caged_Retraction.tex:131`):
  `isMConvexSetOfRank_simplex_iff`, `not_isMConvexSet_simplex_zero_one`.
- `\label{example:retract_example}` (Example 3.4) & Section 3 two-path retraction example:
  `example_retract_2_1`, `example_retract_two_paths`.
- `\label{theorem:sections_and_embedded_minors}`: `listCountVec`, `foldlElemRetract`,
  `IsElemDelSeq`, `IsElemTransSeq`, `IsDelThenTransSeq`, `ElemRetractSeq`,
  `sections_and_embedded_minors`.
- `\label{corollary:description_of_embedded_minor}`: `description_of_embedded_minor`.
- `\label{lemma:collection_of_sections_is_M-convex}`: `isMConvexSet_sectionVectors`.

## Formalization Notes

In the unnumbered preliminary simplex example (`Caged_Retraction.tex:131`), $\Delta_n^r$ is empty
when $n = 0$ and $r \ge 1$, whereas Definition 2.1 requires $J \ne \varnothing$; see
`isMConvexSetOfRank_simplex_iff`, `not_isMConvexSet_simplex_zero_one`, and
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2608_17130

public section

open Set Function

section TwoPathsAndSections

private lemma isEffCoindep_single_lt {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {i : Fin n} (hlt : minVec J i < maxVec J i) :
    IsEffCoindep J (Pi.single i 1) := by
  obtain ⟨α₀, hα₀J, _⟩ := exists_mem_eq_minVec hJ i
  refine (isEffCoindep_def _ _).mpr ⟨α₀, hα₀J, fun k ↦ ?_⟩
  have hk : α₀ k ≤ maxVec J k := le_maxVec hJ hα₀J k
  simp only [Pi.add_apply, Pi.single_apply]
  by_cases hki : k = i
  · subst hki; simp; omega
  · simp [hki, hk]

private lemma isValidTrans_neg_single_vec {n : ℕ}
    {J : Set (Fin n → ℕ)} {i : Fin n} (hi : 0 < maxVec J i) (heq : minVec J i = maxVec J i) :
    IsValidTrans J (-fun k ↦ if k = i then (1 : ℤ) else 0) := by
  rw [isValidTrans_def]
  intro k
  simp only [Pi.neg_apply]
  by_cases hki : k = i
  · subst hki; simp only [↓reduceIte]; rw [heq]; omega
  · simp [hki]

/-- **Section 3 Two-Path Example**: for `J = {![3,0], ![2,1], ![1,2]}`, retracting from
`maxVec J = ![3,2]` to `![1,1]` along two different coordinate paths yields the same retraction
`{![1,1]}` via distinct intermediate sets and distinct global sections (`{![1,2]}` and `{![2,1]}`).
-/
theorem example_retract_two_paths :
    let J : Set (Fin 2 → ℕ) := {![3, 0], ![2, 1], ![1, 2]}
    let K1a := retract ![2, 2] J
    let K2a := retract ![1, 2] K1a
    let K3a := retract ![1, 1] K2a
    let K1b := retract ![3, 1] J
    let K2b := retract ![2, 1] K1b
    let K3b := retract ![1, 1] K2b
    IsMConvexSet J ∧ maxVec J = ![3, 2] ∧
      K1a = {![2, 1], ![1, 2]} ∧ K2a = {![1, 2]} ∧ K3a = {![1, 1]} ∧
      K1b = {![3, 0], ![2, 1]} ∧ K2b = {![2, 1]} ∧ K3b = {![1, 1]} ∧
      retract ![1, 1] J = {![1, 1]} ∧ K1a ≠ K1b ∧ K2a ≠ K2b ∧
      sectionVectors ![1, 1] J = {![0, 1], ![1, 0]} ∧
      translateMConvex (retract ![1, 1] J) (toIntVec ![0, 1]) = {![1, 2]} ∧
      translateMConvex (retract ![1, 1] J) (toIntVec ![1, 0]) = {![2, 1]} := by
  intro J K1a K2a K3a K1b K2b K3b
  have hk : ∀ κ a b : Fin 2 → ℕ, (∀ i : Fin 2, min (a i) (κ i) = b i) → kproj κ a = b :=
    fun κ a b h ↦ funext fun i ↦ (kproj_apply κ a i).trans (h i)
  have hret1 : ∀ κ a : Fin 2 → ℕ, retract κ {a} = {kproj κ a} := fun κ a ↦ by
    ext x
    simp only [mem_retract_iff, mem_kprojSet_iff, mem_singleton_iff]
    exact ⟨fun ⟨⟨y, hy, hxy⟩, _⟩ ↦ (hy ▸ hxy).symm,
      fun hx ↦ ⟨⟨a, rfl, hx.symm⟩, fun z ⟨y, hy, hyz⟩ hle ↦ (hy ▸ hyz) ▸ hx ▸ le_rfl⟩⟩
  have hJ : IsMConvexSet J := by
    rw [isMConvexSet_iff_weakExchange]
    refine ⟨⟨![3, 0], by simp [J]⟩, (weakExchangeAxiom_def _).mpr ?_⟩
    rintro α (rfl | rfl | rfl) β (rfl | rfl | rfl) i hi
    · exact (lt_irrefl _ hi).elim
    · fin_cases i <;>
        [simp at hi; exact ⟨0, by decide, Or.inr (Or.inl (by ext k; fin_cases k <;> simp))⟩]
    · fin_cases i <;>
        [simp at hi; exact ⟨0, by decide, Or.inr (Or.inl (by ext k; fin_cases k <;> simp))⟩]
    · fin_cases i <;>
        [exact ⟨1, by decide, Or.inl (by ext k; fin_cases k <;> simp)⟩; simp at hi]
    · exact (lt_irrefl _ hi).elim
    · fin_cases i <;>
        [simp at hi; exact ⟨0, by decide, Or.inr (Or.inr (by ext k; fin_cases k <;> simp))⟩]
    · fin_cases i <;>
        [exact ⟨1, by decide, Or.inr (Or.inl (by ext k; fin_cases k <;> simp))⟩; simp at hi]
    · fin_cases i <;>
        [exact ⟨1, by decide, Or.inr (Or.inl (by ext k; fin_cases k <;> simp))⟩; simp at hi]
    · exact (lt_irrefl _ hi).elim
  have hmax : maxVec J = ![3, 2] := by
    ext k
    have hle := fun α (hα : α ∈ J) ↦ le_maxVec hJ hα k
    obtain ⟨α, hα, hαk⟩ := exists_mem_eq_maxVec hJ k
    fin_cases k
    · have h0 := hle ![3, 0] (by simp [J])
      rcases hα with rfl | rfl | rfl <;> simp at h0 hαk ⊢ <;> omega
    · have h1 := hle ![1, 2] (by simp [J])
      rcases hα with rfl | rfl | rfl <;> simp at h1 hαk ⊢ <;> omega
  have hK1a : K1a = {![2, 1], ![1, 2]} := by
    have e0 : kproj ![2, 2] ![3, 0] = ![2, 0] :=
      hk ![2, 2] ![3, 0] ![2, 0] (fun i ↦ by fin_cases i <;> decide)
    have e1 : kproj ![2, 2] ![2, 1] = ![2, 1] :=
      hk ![2, 2] ![2, 1] ![2, 1] (fun i ↦ by fin_cases i <;> decide)
    have e2 : kproj ![2, 2] ![1, 2] = ![1, 2] :=
      hk ![2, 2] ![1, 2] ![1, 2] (fun i ↦ by fin_cases i <;> decide)
    have hproj : kprojSet ![2, 2] J = {![2, 0], ![2, 1], ![1, 2]} := by
      ext x; simp only [mem_kprojSet_iff, J, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨α, rfl | rfl | rfl, rfl⟩
        · exact Or.inl e0
        · exact Or.inr (Or.inl e1)
        · exact Or.inr (Or.inr e2)
      · rintro (rfl | rfl | rfl)
        · exact ⟨![3, 0], Or.inl rfl, e0⟩
        · exact ⟨![2, 1], Or.inr (Or.inl rfl), e1⟩
        · exact ⟨![1, 2], Or.inr (Or.inr rfl), e2⟩
    ext x
    rw [show K1a = retract ![2, 2] J from rfl, mem_retract_iff, hproj]
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, hmax_x⟩
      · exfalso
        have hge := hmax_x (Or.inr (Or.inl rfl)) (fun k ↦ by fin_cases k <;> decide) 1
        simp at hge
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨Or.inr (Or.inl rfl), ?_⟩
        rintro y (rfl | rfl | rfl) hy
        · have h1 := hy 1; simp at h1
        · exact le_rfl
        · have h0 := hy 0; simp at h0
      · refine ⟨Or.inr (Or.inr rfl), ?_⟩
        rintro y (rfl | rfl | rfl) hy
        · have h1 := hy 1; simp at h1
        · have h1 := hy 1; simp at h1
        · exact le_rfl
  have hK2a : K2a = {![1, 2]} := by
    have e1 : kproj ![1, 2] ![2, 1] = ![1, 1] :=
      hk ![1, 2] ![2, 1] ![1, 1] (fun i ↦ by fin_cases i <;> decide)
    have e2 : kproj ![1, 2] ![1, 2] = ![1, 2] :=
      hk ![1, 2] ![1, 2] ![1, 2] (fun i ↦ by fin_cases i <;> decide)
    have hproj : kprojSet ![1, 2] K1a = {![1, 1], ![1, 2]} := by
      ext x; simp only [mem_kprojSet_iff, hK1a, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨α, rfl | rfl, rfl⟩
        · exact Or.inl e1
        · exact Or.inr e2
      · rintro (rfl | rfl)
        · exact ⟨![2, 1], Or.inl rfl, e1⟩
        · exact ⟨![1, 2], Or.inr rfl, e2⟩
    ext x
    rw [show K2a = retract ![1, 2] K1a from rfl, mem_retract_iff, hproj]
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, hmax_x⟩
      · exfalso
        have hge := hmax_x (Or.inr rfl) (fun k ↦ by fin_cases k <;> decide) 1
        simp at hge
      · rfl
    · rintro rfl
      refine ⟨Or.inr rfl, ?_⟩
      rintro y (rfl | rfl) hy
      · have h1 := hy 1; simp at h1
      · exact le_rfl
  have hK3a : K3a = {![1, 1]} := by
    rw [show K3a = retract ![1, 1] K2a from rfl, hK2a, hret1,
      hk ![1, 1] ![1, 2] ![1, 1] (fun i ↦ by fin_cases i <;> decide)]
  have hK1b : K1b = {![3, 0], ![2, 1]} := by
    have e0 : kproj ![3, 1] ![3, 0] = ![3, 0] :=
      hk ![3, 1] ![3, 0] ![3, 0] (fun i ↦ by fin_cases i <;> decide)
    have e1 : kproj ![3, 1] ![2, 1] = ![2, 1] :=
      hk ![3, 1] ![2, 1] ![2, 1] (fun i ↦ by fin_cases i <;> decide)
    have e2 : kproj ![3, 1] ![1, 2] = ![1, 1] :=
      hk ![3, 1] ![1, 2] ![1, 1] (fun i ↦ by fin_cases i <;> decide)
    have hproj : kprojSet ![3, 1] J = {![3, 0], ![2, 1], ![1, 1]} := by
      ext x; simp only [mem_kprojSet_iff, J, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨α, rfl | rfl | rfl, rfl⟩
        · exact Or.inl e0
        · exact Or.inr (Or.inl e1)
        · exact Or.inr (Or.inr e2)
      · rintro (rfl | rfl | rfl)
        · exact ⟨![3, 0], Or.inl rfl, e0⟩
        · exact ⟨![2, 1], Or.inr (Or.inl rfl), e1⟩
        · exact ⟨![1, 2], Or.inr (Or.inr rfl), e2⟩
    ext x
    rw [show K1b = retract ![3, 1] J from rfl, mem_retract_iff, hproj]
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, hmax_x⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        have hge := hmax_x (Or.inr (Or.inl rfl)) (fun k ↦ by fin_cases k <;> decide) 0
        simp at hge
    · rintro (rfl | rfl)
      · refine ⟨Or.inl rfl, ?_⟩
        rintro y (rfl | rfl | rfl) hy
        · exact le_rfl
        · have h0 := hy 0; simp at h0
        · have h0 := hy 0; simp at h0
      · refine ⟨Or.inr (Or.inl rfl), ?_⟩
        rintro y (rfl | rfl | rfl) hy
        · have h1 := hy 1; simp at h1
        · exact le_rfl
        · intro k; fin_cases k <;> decide
  have hK2b : K2b = {![2, 1]} := by
    have e0 : kproj ![2, 1] ![3, 0] = ![2, 0] :=
      hk ![2, 1] ![3, 0] ![2, 0] (fun i ↦ by fin_cases i <;> decide)
    have e1 : kproj ![2, 1] ![2, 1] = ![2, 1] :=
      hk ![2, 1] ![2, 1] ![2, 1] (fun i ↦ by fin_cases i <;> decide)
    have hproj : kprojSet ![2, 1] K1b = {![2, 0], ![2, 1]} := by
      ext x; simp only [mem_kprojSet_iff, hK1b, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨α, rfl | rfl, rfl⟩
        · exact Or.inl e0
        · exact Or.inr e1
      · rintro (rfl | rfl)
        · exact ⟨![3, 0], Or.inl rfl, e0⟩
        · exact ⟨![2, 1], Or.inr rfl, e1⟩
    ext x
    rw [show K2b = retract ![2, 1] K1b from rfl, mem_retract_iff, hproj]
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, hmax_x⟩
      · exfalso
        have hge := hmax_x (Or.inr rfl) (fun k ↦ by fin_cases k <;> decide) 1
        simp at hge
      · rfl
    · rintro rfl
      refine ⟨Or.inr rfl, ?_⟩
      rintro y (rfl | rfl) hy
      · have h1 := hy 1; simp at h1
      · exact le_rfl
  have hK3b : K3b = {![1, 1]} := by
    rw [show K3b = retract ![1, 1] K2b from rfl, hK2b, hret1,
      hk ![1, 1] ![2, 1] ![1, 1] (fun i ↦ by fin_cases i <;> decide)]
  have hRet : retract ![1, 1] J = {![1, 1]} := by
    rw [← retract_retract_of_le hJ (by intro k; fin_cases k <;> decide : ![1, 1] ≤ ![2, 2]),
      ← retract_retract_of_le (isMConvexSet_retract hJ ![2, 2])
        (by intro k; fin_cases k <;> decide : ![1, 1] ≤ ![1, 2])]
    exact hK3a
  have hne1 : K1a ≠ K1b := fun h ↦ by
    have hmem : ![3, 0] ∈ K1a := by rw [h, hK1b]; exact Or.inl rfl
    rw [hK1a] at hmem
    rcases hmem with h0 | h1
    · have h0' := congrFun h0 0; simp at h0'
    · have h0' := congrFun h1 0; simp at h0'
  have hne2 : K2a ≠ K2b := fun h ↦ by
    have hmem : ![1, 2] ∈ K2b := by rw [← h, hK2a]; exact rfl
    rw [hK2b] at hmem
    have h0' := congrFun hmem 0; simp at h0'
  have hsec : sectionVectors ![1, 1] J = {![0, 1], ![1, 0]} := by
    have e1 := hk ![1, 1] ![2, 1] ![1, 1] (fun i ↦ by fin_cases i <;> decide)
    have e2 := hk ![1, 1] ![1, 2] ![1, 1] (fun i ↦ by fin_cases i <;> decide)
    ext τ
    simp only [mem_sectionVectors_iff, isSectionVector_def, mem_kmax_iff, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨α, ⟨hαJ, hαmax⟩, rfl⟩
      have hpm : kproj ![1, 1] α ∈ retract ![1, 1] J := mem_retract_iff.mpr hαmax
      rw [hRet, mem_singleton_iff] at hpm
      rcases hαJ with rfl | rfl | rfl
      · exfalso; have h0' := congrFun hpm 1; simp [kproj_apply] at h0'
      · right; rw [hpm]; ext k; fin_cases k <;> decide
      · left; rw [hpm]; ext k; fin_cases k <;> decide
    · rintro (rfl | rfl)
      · refine ⟨![1, 2], ⟨Or.inr (Or.inr rfl), mem_retract_iff.mp ?_⟩, ?_⟩
        · rw [hRet, mem_singleton_iff]; exact e2
        · rw [e2]; ext k; fin_cases k <;> decide
      · refine ⟨![2, 1], ⟨Or.inr (Or.inl rfl), mem_retract_iff.mp ?_⟩, ?_⟩
        · rw [hRet, mem_singleton_iff]; exact e1
        · rw [e1]; ext k; fin_cases k <;> decide
  have htr_fn : ∀ (v b : Fin 2 → ℕ),
      (∀ k : Fin 2, (b k : ℤ) = ((![1, 1] k : ℕ) : ℤ) + (v k : ℤ)) →
      translateMConvex (retract ![1, 1] J) (toIntVec v) = {b} := fun v b hv ↦ by
    rw [hRet]
    ext y
    simp only [mem_translateMConvex_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl, hx⟩
      ext k; have h1 := hx k; have h2 := hv k; simp only [toIntVec_apply] at h1; omega
    · rintro rfl
      exact ⟨![1, 1], rfl, fun k ↦ by simp only [toIntVec_apply]; exact hv k⟩
  exact ⟨hJ, hmax, hK1a, hK2a, hK3a, hK1b, hK2b, hK3b, hRet, hne1, hne2, hsec,
    htr_fn ![0, 1] ![1, 2] (fun k ↦ by fin_cases k <;> decide),
    htr_fn ![1, 0] ![2, 1] (fun k ↦ by fin_cases k <;> decide)⟩

/-- Coordinate multiplicity vector $\sum_{m} e_{i_m}$ of a list of coordinates
`l : List (Fin n)`. -/
def listCountVec {n : ℕ} (l : List (Fin n)) (i : Fin n) : ℕ := l.count i

lemma listCountVec_def {n : ℕ} (l : List (Fin n)) (i : Fin n) :
    listCountVec l i = l.count i := by rfl

@[simp] lemma listCountVec_nil {n : ℕ} : listCountVec ([] : List (Fin n)) = 0 := by
  ext i; simp [listCountVec]

@[simp] lemma listCountVec_cons {n : ℕ} (i : Fin n) (l : List (Fin n)) :
    listCountVec (i :: l) = Pi.single i 1 + listCountVec l := by
  ext k
  rw [listCountVec_def, List.count_cons, Pi.add_apply, Pi.single_apply, listCountVec_def]
  by_cases hki : k = i
  · subst hki; simp [Nat.add_comm]
  · simp [hki, Ne.symm hki]

lemma listCountVec_eq_iff_perm {n : ℕ} {l₁ l₂ : List (Fin n)} :
    listCountVec l₁ = listCountVec l₂ ↔ l₁.Perm l₂ := by
  rw [List.perm_iff_count, funext_iff]
  rfl

private lemma exists_listCountVec {n : ℕ} (v : Fin n → ℕ) :
    ∃ l : List (Fin n), listCountVec l = v := by
  classical
  suffices h : ∀ S : Finset (Fin n), ∃ l : List (Fin n),
      ∀ k : Fin n, l.count k = if k ∈ S then v k else 0 by
    obtain ⟨l, hl⟩ := h Finset.univ
    exact ⟨l, funext fun k ↦ by simpa [listCountVec] using hl k⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨[], fun k ↦ by simp⟩
  | @insert a s has ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨List.replicate (v a) a ++ l, fun k ↦ ?_⟩
    rw [List.count_append, List.count_replicate, hl k]
    by_cases hka : k = a
    · subst hka; simp [has]
    · simp [hka, Ne.symm hka]

/-- Fold a list of elementary retraction coordinates `i :: l` by successively applying
`K ↦ retract (maxVec K - Pi.single i 1) K`. -/
noncomputable def foldlElemRetract {n : ℕ} :
    Set (Fin n → ℕ) → List (Fin n) → Set (Fin n → ℕ)
  | J, [] => J
  | J, i :: l => foldlElemRetract (retract (maxVec J - Pi.single i 1) J) l

@[simp] lemma foldlElemRetract_nil {n : ℕ} (J : Set (Fin n → ℕ)) :
    foldlElemRetract J [] = J := by
  rw [foldlElemRetract]

@[simp] lemma foldlElemRetract_cons {n : ℕ} (J : Set (Fin n → ℕ)) (i : Fin n) (l : List (Fin n)) :
    foldlElemRetract J (i :: l) =
      foldlElemRetract (retract (maxVec J - Pi.single i 1) J) l := by
  rw [foldlElemRetract]

lemma foldlElemRetract_append {n : ℕ} (J : Set (Fin n → ℕ)) (l₁ l₂ : List (Fin n)) :
    foldlElemRetract J (l₁ ++ l₂) = foldlElemRetract (foldlElemRetract J l₁) l₂ := by
  induction l₁ generalizing J with
  | nil => simp
  | cons i l₁ ih => simp [ih]

/-- Predicate that a coordinate list `ds : List (Fin n)` realizes a valid chain of elementary
deletions (`minVec K i < maxVec K i` at every step). -/
def IsElemDelSeq {n : ℕ} : Set (Fin n → ℕ) → List (Fin n) → Prop
  | _, [] => True
  | J, i :: ds =>
      minVec J i < maxVec J i ∧ IsElemDelSeq (retract (maxVec J - Pi.single i 1) J) ds

lemma isElemDelSeq_nil {n : ℕ} (J : Set (Fin n → ℕ)) : IsElemDelSeq J [] ↔ True := by
  rw [IsElemDelSeq]

lemma isElemDelSeq_cons {n : ℕ} (J : Set (Fin n → ℕ)) (i : Fin n) (ds : List (Fin n)) :
    IsElemDelSeq J (i :: ds) ↔
      minVec J i < maxVec J i ∧ IsElemDelSeq (retract (maxVec J - Pi.single i 1) J) ds := by
  rw [IsElemDelSeq]

/-- Predicate that a coordinate list `ts : List (Fin n)` realizes a valid chain of elementary
translations (`0 < maxVec K i` and `minVec K i = maxVec K i` at every step). -/
def IsElemTransSeq {n : ℕ} : Set (Fin n → ℕ) → List (Fin n) → Prop
  | _, [] => True
  | J, i :: ts =>
      0 < maxVec J i ∧ minVec J i = maxVec J i ∧
        IsElemTransSeq (retract (maxVec J - Pi.single i 1) J) ts

lemma isElemTransSeq_nil {n : ℕ} (J : Set (Fin n → ℕ)) : IsElemTransSeq J [] ↔ True := by
  rw [IsElemTransSeq]

lemma isElemTransSeq_cons {n : ℕ} (J : Set (Fin n → ℕ)) (i : Fin n) (ts : List (Fin n)) :
    IsElemTransSeq J (i :: ts) ↔
      0 < maxVec J i ∧ minVec J i = maxVec J i ∧
        IsElemTransSeq (retract (maxVec J - Pi.single i 1) J) ts := by
  rw [IsElemTransSeq]

/-- Predicate that `(ds, ts)` is an elementary deletion-then-translation retraction sequence from
`J` to `κ`. -/
def IsDelThenTransSeq {n : ℕ} (J : Set (Fin n → ℕ)) (κ : Fin n → ℕ)
    (ds ts : List (Fin n)) : Prop :=
  listCountVec ds + listCountVec ts = maxVec J - κ ∧
    IsElemDelSeq J ds ∧ IsElemTransSeq (foldlElemRetract J ds) ts

lemma isDelThenTransSeq_def {n : ℕ} (J : Set (Fin n → ℕ)) (κ : Fin n → ℕ)
    (ds ts : List (Fin n)) :
    IsDelThenTransSeq J κ ds ts ↔
      listCountVec ds + listCountVec ts = maxVec J - κ ∧
        IsElemDelSeq J ds ∧ IsElemTransSeq (foldlElemRetract J ds) ts := by rfl

private lemma isElemDelSeq_spec {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    (ds : List (Fin n)) :
    (IsElemDelSeq J ds ↔ IsEffCoindep J (listCountVec ds)) ∧
      (IsElemDelSeq J ds →
        foldlElemRetract J ds = deleteMConvex J (listCountVec ds) ∧
          IsMConvexSet (foldlElemRetract J ds) ∧
          maxVec (foldlElemRetract J ds) = maxVec J - listCountVec ds) := by
  induction ds generalizing J with
  | nil =>
    have hdel0 : deleteMConvex J 0 = J := by
      ext α; simp only [mem_deleteMConvex_iff, add_zero, and_iff_left_iff_imp]
      exact fun hα ↦ le_maxVec hJ hα
    obtain ⟨α₀, hα₀⟩ := hJ.nonempty
    refine ⟨⟨fun _ ↦ (isEffCoindep_def _ _).mpr ⟨α₀, hα₀, by simpa using le_maxVec hJ hα₀⟩,
      fun _ ↦ (isElemDelSeq_nil J).mpr trivial⟩, fun _ ↦ ?_⟩
    rw [foldlElemRetract_nil, listCountVec_nil, hdel0]
    exact ⟨rfl, hJ, by ext k; simp⟩
  | cons i ds ih =>
    let J₁ := retract (maxVec J - Pi.single i 1) J
    have hJ₁ : IsMConvexSet J₁ := isMConvexSet_retract hJ _
    have hiff : IsElemDelSeq J (i :: ds) ↔ IsEffCoindep J (listCountVec (i :: ds)) := by
      rw [isElemDelSeq_cons, isEffCoindep_def]
      constructor
      · rintro ⟨hlt, hds⟩
        have hi_pos : 0 < maxVec J i := lt_of_le_of_lt (Nat.zero_le _) hlt
        have hJ₁_eq : J₁ = deleteMConvex J (Pi.single i 1) :=
          (elemRetract_eq_delete_or_translate hJ hi_pos).1 hlt
        have hco : IsEffCoindep J₁ (listCountVec ds) := (ih hJ₁).1.mp hds
        rw [isEffCoindep_def, hJ₁_eq] at hco
        have hmax₁ : maxVec (deleteMConvex J (Pi.single i 1)) = maxVec J - Pi.single i 1 :=
          maxVec_deleteMConvex hJ (isEffCoindep_single_lt hJ hlt)
        obtain ⟨α, hαD, hαds⟩ := hco
        obtain ⟨hαJ, hαi⟩ := mem_deleteMConvex_iff.mp hαD
        refine ⟨α, hαJ, fun k ↦ ?_⟩
        have h1 : α k + (Pi.single i (1 : ℕ) : Fin n → ℕ) k ≤ maxVec J k := hαi k
        have h2 : α k + listCountVec ds k ≤ maxVec (deleteMConvex J (Pi.single i 1)) k := hαds k
        rw [hmax₁] at h2
        simp only [listCountVec_cons, Pi.add_apply, Pi.sub_apply] at h2 ⊢
        omega
      · rintro ⟨α, hαJ, hα_le⟩
        have hlt : minVec J i < maxVec J i := by
          have h1 : minVec J i ≤ α i := minVec_le hJ hαJ i
          have h2 : α i + listCountVec (i :: ds) i ≤ maxVec J i := hα_le i
          rw [listCountVec_cons, Pi.add_apply, Pi.single_eq_same] at h2
          omega
        have hi_pos : 0 < maxVec J i := lt_of_le_of_lt (Nat.zero_le _) hlt
        have hJ₁_eq : J₁ = deleteMConvex J (Pi.single i 1) :=
          (elemRetract_eq_delete_or_translate hJ hi_pos).1 hlt
        have hmax₁ : maxVec J₁ = maxVec J - Pi.single i 1 := maxVec_elemRetract hJ hi_pos
        refine ⟨hlt, (ih hJ₁).1.mpr ((isEffCoindep_def _ _).mpr ⟨α, ?_, fun k ↦ ?_⟩)⟩
        · rw [hJ₁_eq, mem_deleteMConvex_iff]
          exact ⟨hαJ, fun k ↦ by
            have hk : α k + listCountVec (i :: ds) k ≤ maxVec J k := hα_le k
            rw [listCountVec_cons, Pi.add_apply] at hk
            simp only [Pi.add_apply]
            omega⟩
        · rw [hmax₁]
          have hk : α k + listCountVec (i :: ds) k ≤ maxVec J k := hα_le k
          rw [listCountVec_cons, Pi.add_apply] at hk
          simp only [Pi.add_apply, Pi.sub_apply]
          omega
    refine ⟨hiff, fun h ↦ ?_⟩
    obtain ⟨hlt, hds⟩ := (isElemDelSeq_cons J i ds).mp h
    have hi_pos : 0 < maxVec J i := lt_of_le_of_lt (Nat.zero_le _) hlt
    have hJ₁_eq : J₁ = deleteMConvex J (Pi.single i 1) :=
      (elemRetract_eq_delete_or_translate hJ hi_pos).1 hlt
    have hi_co := isEffCoindep_single_lt hJ hlt
    obtain ⟨hfold, hMfold, hmaxfold⟩ := (ih hJ₁).2 hds
    refine ⟨?_, ?_, ?_⟩
    · rw [foldlElemRetract_cons, hfold, hJ₁_eq, deleteMConvex_add hJ hi_co, listCountVec_cons]
    · rw [foldlElemRetract_cons]; exact hMfold
    · rw [foldlElemRetract_cons, hmaxfold, maxVec_elemRetract hJ hi_pos, listCountVec_cons]
      ext k
      simp only [Pi.sub_apply, Pi.add_apply]
      omega

private lemma isElemTransSeq_spec {n : ℕ} {K : Set (Fin n → ℕ)} (hK : IsMConvexSet K)
    (ts : List (Fin n)) :
    (IsElemTransSeq K ts ↔
      listCountVec ts ≤ maxVec K ∧ ∀ i : Fin n, 0 < listCountVec ts i → minVec K i = maxVec K i) ∧
      (IsElemTransSeq K ts →
        foldlElemRetract K ts = translateMConvex K (-toIntVec (listCountVec ts)) ∧
          IsMConvexSet (foldlElemRetract K ts) ∧
          IsValidTrans K (-toIntVec (listCountVec ts))) := by
  induction ts generalizing K with
  | nil =>
    have htr0 : translateMConvex K 0 = K := by
      ext β
      simp only [mem_translateMConvex_iff, Pi.zero_apply, add_zero, Int.ofNat_inj]
      exact ⟨fun ⟨α, hα, hEq⟩ ↦ (funext fun i ↦ (hEq i).symm) ▸ hα, fun hβ ↦ ⟨β, hβ, fun _ ↦ rfl⟩⟩
    refine ⟨⟨fun _ ↦ ⟨fun _ ↦ Nat.zero_le _, fun i hi ↦ by simp at hi⟩,
      fun _ ↦ (isElemTransSeq_nil K).mpr trivial⟩, fun _ ↦ ?_⟩
    have hneg0 : -toIntVec (listCountVec ([] : List (Fin n))) = 0 := by ext i; simp
    rw [foldlElemRetract_nil, hneg0, htr0]
    exact ⟨rfl, hK, (isValidTrans_def _ _).mpr fun i ↦ by simp⟩
  | cons i ts ih =>
    let K₁ := retract (maxVec K - Pi.single i 1) K
    have hK₁ : IsMConvexSet K₁ := isMConvexSet_retract hK _
    have hmk : ∀ (hi_pos : 0 < maxVec K i) (hmin_eq : minVec K i = maxVec K i),
        K₁ = translateMConvex K (-fun k ↦ if k = i then (1 : ℤ) else 0) ∧
        IsValidTrans K (-fun k ↦ if k = i then (1 : ℤ) else 0) ∧
        maxVec K₁ = maxVec K - Pi.single i 1 ∧
        minVec K₁ = minVec K - Pi.single i 1 := fun hi_pos hmin_eq ↦ by
      have hK₁_eq : K₁ = translateMConvex K (-fun k ↦ if k = i then (1 : ℤ) else 0) :=
        (elemRetract_eq_delete_or_translate hK hi_pos).2 hmin_eq
      have hτ₁ := isValidTrans_neg_single_vec hi_pos hmin_eq
      have hmax₁ : maxVec K₁ = maxVec K - Pi.single i 1 := maxVec_elemRetract hK hi_pos
      have hmin₁ : minVec K₁ = minVec K - Pi.single i 1 := by
        rw [hK₁_eq]
        ext k
        have hm := minVec_translateMConvex hK hτ₁ k
        simp only [Pi.sub_apply, Pi.single_apply, Pi.neg_apply] at hm ⊢
        by_cases hk : k = i
        · subst hk; simp only [↓reduceIte] at hm ⊢; omega
        · simp only [hk, ↓reduceIte, neg_zero, add_zero, Nat.sub_zero] at hm ⊢; omega
      exact ⟨hK₁_eq, hτ₁, hmax₁, hmin₁⟩
    have hiff : IsElemTransSeq K (i :: ts) ↔
        listCountVec (i :: ts) ≤ maxVec K ∧
          ∀ k : Fin n, 0 < listCountVec (i :: ts) k → minVec K k = maxVec K k := by
      rw [isElemTransSeq_cons]
      constructor
      · rintro ⟨hi_pos, hmin_eq, hts⟩
        obtain ⟨_, _, hmax₁, hmin₁⟩ := hmk hi_pos hmin_eq
        obtain ⟨hle, hsat⟩ := (ih hK₁).1.mp hts
        refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
        · have hk1 : listCountVec ts k ≤ maxVec K₁ k := hle k
          rw [hmax₁] at hk1
          simp only [listCountVec_cons, Pi.add_apply, Pi.sub_apply, Pi.single_apply] at hk1 ⊢
          by_cases hki : k = i
          · subst hki; simp only [↓reduceIte] at hk1 ⊢; omega
          · simp only [hki, ↓reduceIte, Nat.sub_zero, zero_add] at hk1 ⊢; exact hk1
        · by_cases hki : k = i
          · subst hki; exact hmin_eq
          · have hk_ts : 0 < listCountVec ts k := by
              simp only [listCountVec_cons, Pi.add_apply, Pi.single_eq_of_ne hki, zero_add] at hk
              exact hk
            have heq := hsat k hk_ts
            rw [hmin₁, hmax₁] at heq
            simp only [Pi.sub_apply, Pi.single_eq_of_ne hki, Nat.sub_zero] at heq
            exact heq
      · rintro ⟨hle, hsat⟩
        have hi_pos : 0 < maxVec K i := by
          have h1 : listCountVec (i :: ts) i ≤ maxVec K i := hle i
          rw [listCountVec_cons, Pi.add_apply, Pi.single_eq_same] at h1
          omega
        have hmin_eq : minVec K i = maxVec K i :=
          hsat i (by simp only [listCountVec_cons, Pi.add_apply, Pi.single_eq_same]; omega)
        obtain ⟨_, _, hmax₁, hmin₁⟩ := hmk hi_pos hmin_eq
        refine ⟨hi_pos, hmin_eq, (ih hK₁).1.mpr ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩⟩
        · have hk1 : listCountVec (i :: ts) k ≤ maxVec K k := hle k
          rw [hmax₁]
          simp only [listCountVec_cons, Pi.add_apply, Pi.sub_apply, Pi.single_apply] at hk1 ⊢
          by_cases hki : k = i
          · subst hki; simp only [↓reduceIte] at hk1 ⊢; omega
          · simp only [hki, ↓reduceIte, Nat.sub_zero, zero_add] at hk1 ⊢; exact hk1
        · have hpos : 0 < listCountVec (i :: ts) k := by
            simp only [listCountVec_cons, Pi.add_apply]; omega
          have heq := hsat k hpos
          rw [hmin₁, hmax₁]
          simp only [Pi.sub_apply, Pi.single_apply]
          by_cases hki : k = i
          · subst hki; simp [heq]
          · simp [hki, heq]
    refine ⟨hiff, fun h ↦ ?_⟩
    obtain ⟨hi_pos, hmin_eq, hts⟩ := (isElemTransSeq_cons K i ts).mp h
    obtain ⟨hK₁_eq, hτ₁, _, hmin₁⟩ := hmk hi_pos hmin_eq
    obtain ⟨hfold, hMfold, hval⟩ := (ih hK₁).2 hts
    have hval_all : IsValidTrans K (-toIntVec (listCountVec (i :: ts))) := by
      rw [isValidTrans_def]
      intro k
      have hk := (isValidTrans_def _ _).mp hval k
      rw [hmin₁] at hk
      simp only [Pi.neg_apply, toIntVec_apply, listCountVec_cons, Pi.add_apply,
        Pi.sub_apply, Pi.single_apply] at hk ⊢
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte] at hk ⊢; rw [hmin_eq] at hk ⊢; omega
      · simp only [hki, ↓reduceIte, Nat.sub_zero, zero_add] at hk ⊢; exact hk
    have hsum_τ : (-fun k : Fin n ↦ if k = i then (1 : ℤ) else 0) +
        (-toIntVec (listCountVec ts)) = -toIntVec (listCountVec (i :: ts)) := by
      ext k
      simp only [Pi.add_apply, Pi.neg_apply, toIntVec_apply, listCountVec_cons, Pi.single_apply]
      by_cases hki : k = i
      · subst hki; simp; omega
      · simp [hki]
    refine ⟨?_, ?_, hval_all⟩
    · rw [foldlElemRetract_cons, hfold, hK₁_eq, translateMConvex_add hK hτ₁, hsum_τ]
    · rw [foldlElemRetract_cons]; exact hMfold

private lemma foldlElemRetract_eq_retract_of_sum {n : ℕ} {J : Set (Fin n → ℕ)}
    (hJ : IsMConvexSet J) {l : List (Fin n)} {κ : Fin n → ℕ}
    (hsum : κ + listCountVec l = maxVec J) :
    foldlElemRetract J l = retract κ J := by
  induction l generalizing J with
  | nil =>
    have hκ : κ = maxVec J := by simpa using hsum
    rw [foldlElemRetract_nil, hκ, retract_maxVec hJ]
  | cons i l ih =>
    have hi_pos : 0 < maxVec J i := by
      have hi := congrFun hsum i
      simp only [Pi.add_apply, listCountVec_cons, Pi.single_eq_same] at hi
      omega
    let κ₁ := maxVec J - Pi.single i 1
    let J₁ := retract κ₁ J
    have hJ₁ : IsMConvexSet J₁ := isMConvexSet_retract hJ κ₁
    have hmax₁ : maxVec J₁ = κ₁ := maxVec_elemRetract hJ hi_pos
    have hκ_le : κ ≤ κ₁ := fun k ↦ by
      have hk := congrFun hsum k
      simp only [κ₁, Pi.sub_apply, Pi.add_apply, listCountVec_cons, Pi.single_apply] at hk ⊢
      by_cases hki : k = i
      · subst hki; simp at hk ⊢; omega
      · simp [hki] at hk ⊢; omega
    have hsum₁ : κ + listCountVec l = maxVec J₁ := by
      rw [hmax₁]
      ext k
      have hk := congrFun hsum k
      simp only [κ₁, Pi.sub_apply, Pi.add_apply, listCountVec_cons, Pi.single_apply] at hk ⊢
      by_cases hki : k = i
      · subst hki; simp at hk ⊢; omega
      · simp [hki] at hk ⊢; omega
    rw [foldlElemRetract_cons, ih hJ₁ hsum₁]
    exact retract_retract_of_le hJ hκ_le

/-- Equivalence relation on elementary deletion-then-translation sequences given by independent
reordering (`List.Perm`) of the deletion list and translation list. -/
def ElemRetractSeqRel {n : ℕ} (J : Set (Fin n → ℕ)) (κ : Fin n → ℕ) :
    Setoid {p : List (Fin n) × List (Fin n) // IsDelThenTransSeq J κ p.1 p.2} where
  r p q := p.1.1.Perm q.1.1 ∧ p.1.2.Perm q.1.2
  iseqv :=
    ⟨fun _ ↦ ⟨List.Perm.refl _, List.Perm.refl _⟩,
     fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩,
     fun ⟨h1, h2⟩ ⟨h1', h2'⟩ ↦ ⟨h1.trans h1', h2.trans h2'⟩⟩

/-- The quotient of valid elementary deletion-then-translation retraction sequences from `J` to
`κ` modulo reordering of deletions and translations. -/
abbrev ElemRetractSeq {n : ℕ} (J : Set (Fin n → ℕ)) (κ : Fin n → ℕ) : Type :=
  Quotient (ElemRetractSeqRel J κ)

private lemma delThenTransSeq_mem_sectionVectors {n : ℕ} {J : Set (Fin n → ℕ)}
    (hJ : IsMConvexSet J) {κ : Fin n → ℕ} (hκ : κ ≤ maxVec J) {ds ts : List (Fin n)}
    (h : IsDelThenTransSeq J κ ds ts) :
    listCountVec ts ∈ sectionVectors κ J := by
  obtain ⟨hsum, hdel, hts⟩ := (isDelThenTransSeq_def _ _ _ _).mp h
  obtain ⟨hfold, hMfold, hmaxfold⟩ := (isElemDelSeq_spec hJ ds).2 hdel
  obtain ⟨hts_bnd, hts_sat⟩ := (isElemTransSeq_spec hMfold ts).1.mp hts
  obtain ⟨hfold_tr, _, _⟩ := (isElemTransSeq_spec hMfold ts).2 hts
  have hret : foldlElemRetract J (ds ++ ts) = retract κ J := by
    refine foldlElemRetract_eq_retract_of_sum hJ ?_
    ext k
    have hk := congrFun hsum k
    have hκk : κ k ≤ maxVec J k := hκ k
    have hcnt : listCountVec (ds ++ ts) k = listCountVec ds k + listCountVec ts k := by
      simp only [listCountVec_def, List.count_append]
    simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢
    rw [hcnt]
    omega
  rw [foldlElemRetract_append, hfold_tr] at hret
  obtain ⟨α, hα_del⟩ := hMfold.nonempty
  have hαJ : α ∈ J := by
    rw [hfold] at hα_del
    exact (mem_deleteMConvex_iff.mp hα_del).1
  let x : Fin n → ℕ := α - listCountVec ts
  have hx_le : listCountVec ts ≤ α := fun k ↦ by
    by_cases hpos : 0 < listCountVec ts k
    · have hmin : minVec (foldlElemRetract J ds) k ≤ α k := minVec_le hMfold hα_del k
      have hbnd : listCountVec ts k ≤ maxVec (foldlElemRetract J ds) k := hts_bnd k
      rw [hts_sat k hpos] at hmin
      exact hbnd.trans hmin
    · exact Nat.eq_zero_of_not_pos hpos ▸ Nat.zero_le _
  have hx_ret : x ∈ retract κ J := by
    rw [← hret, mem_translateMConvex_iff]
    refine ⟨α, hα_del, fun k ↦ ?_⟩
    have hle : listCountVec ts k ≤ α k := hx_le k
    simp only [x, Pi.sub_apply, Pi.neg_apply, toIntVec_apply]
    omega
  have hkproj_eq : kproj κ α = x := by
    ext k
    have hx_caged : x k ≤ κ k := by
      obtain ⟨β, _, hβ⟩ := mem_kprojSet_iff.mp (mem_retract_iff.mp hx_ret).prop
      exact hβ ▸ kproj_le_right κ β k
    by_cases hpos : 0 < listCountVec ts k
    · have hmin : minVec (foldlElemRetract J ds) k ≤ α k := minVec_le hMfold hα_del k
      rw [hts_sat k hpos, hmaxfold] at hmin
      have hsumk := congrFun hsum k
      have hκk : κ k ≤ maxVec J k := hκ k
      simp only [Pi.sub_apply, Pi.add_apply] at hmin hsumk
      have hαk : κ k + listCountVec ts k ≤ α k := by omega
      have hle : listCountVec ts k ≤ α k := hx_le k
      have hxk_eq : x k = κ k := by
        simp only [x, Pi.sub_apply] at hx_caged ⊢
        omega
      rw [kproj_apply, hxk_eq]
      exact min_eq_right (by omega)
    · have h0 : listCountVec ts k = 0 := by omega
      have hxk : x k = α k := by simp [x, h0]
      rw [hxk, kproj_apply]
      exact min_eq_left (hxk ▸ hx_caged)
  have hα_max : α ∈ kmax κ J := mem_kmax_iff.mpr
    ⟨hαJ, hkproj_eq.symm ▸ mem_retract_iff.mp hx_ret⟩
  refine mem_sectionVectors_iff.mpr ((isSectionVector_def _ _ _).mpr ⟨α, hα_max, ?_⟩)
  ext k
  have hle : listCountVec ts k ≤ α k := hx_le k
  rw [hkproj_eq]
  simp only [x, Pi.sub_apply]
  omega

private lemma sectionVector_isDelThenTransSeq {n : ℕ} {J : Set (Fin n → ℕ)}
    (hJ : IsMConvexSet J) {κ : Fin n → ℕ} (hκ : κ ≤ maxVec J) {τ : Fin n → ℕ}
    (hτ : τ ∈ sectionVectors κ J) :
    IsDelThenTransSeq J κ
      (exists_listCountVec (maxVec J - κ - τ)).choose (exists_listCountVec τ).choose := by
  obtain ⟨α, hαmax, hτeq⟩ := (isSectionVector_def κ J τ).mp (mem_sectionVectors_iff.mp hτ)
  have hαJ : α ∈ J := (mem_kmax_iff.mp hαmax).1
  let ν : Fin n → ℕ := maxVec J - κ - τ
  let ds := (exists_listCountVec ν).choose
  let ts := (exists_listCountVec τ).choose
  have hds_cnt : listCountVec ds = ν := (exists_listCountVec ν).choose_spec
  have hts_cnt : listCountVec ts = τ := (exists_listCountVec τ).choose_spec
  have hκτ_le : κ + τ ≤ maxVec J := fun k ↦ by
    have hαle : α k ≤ maxVec J k := le_maxVec hJ hαJ k
    have hτk := congrFun hτeq k
    rw [Pi.sub_apply, kproj_apply] at hτk
    have hκk : κ k ≤ maxVec J k := hκ k
    simp only [Pi.add_apply]
    omega
  have hsum : listCountVec ds + listCountVec ts = maxVec J - κ := by
    rw [hds_cnt, hts_cnt]
    ext k
    have hk : κ k + τ k ≤ maxVec J k := hκτ_le k
    simp only [ν, Pi.add_apply, Pi.sub_apply]
    omega
  have hαν : α + ν ≤ maxVec J := fun k ↦ by
    have hαle : α k ≤ maxVec J k := le_maxVec hJ hαJ k
    have hτk := congrFun hτeq k
    rw [Pi.sub_apply, kproj_apply] at hτk
    have hκk : κ k ≤ maxVec J k := hκ k
    simp only [ν, Pi.add_apply, Pi.sub_apply]
    omega
  have hco : IsEffCoindep J ν := (isEffCoindep_def _ _).mpr ⟨α, hαJ, hαν⟩
  have hdel : IsElemDelSeq J ds := (isElemDelSeq_spec hJ ds).1.mpr (hds_cnt ▸ hco)
  obtain ⟨hfold, hMfold, hmaxfold⟩ := (isElemDelSeq_spec hJ ds).2 hdel
  have hα_fold : α ∈ foldlElemRetract J ds := by
    rw [hfold, mem_deleteMConvex_iff, hds_cnt]
    exact ⟨hαJ, hαν⟩
  have hmax_val : maxVec (foldlElemRetract J ds) = κ + τ := by
    rw [hmaxfold, hds_cnt]
    ext k
    have hk : κ k + τ k ≤ maxVec J k := hκτ_le k
    simp only [ν, Pi.sub_apply, Pi.add_apply]
    omega
  have hts : IsElemTransSeq (foldlElemRetract J ds) ts := by
    refine (isElemTransSeq_spec hMfold ts).1.mpr ⟨?_, ?_⟩
    · rw [hts_cnt, hmax_val]
      exact fun k ↦ Nat.le_add_left _ _
    · intro i hi
      rw [hts_cnt] at hi
      have hαi : α i = κ i + τ i := by
        have hτi := congrFun hτeq i
        rw [Pi.sub_apply, kproj_apply] at hτi
        omega
      refine le_antisymm (minVec_le_maxVec hMfold i) ?_
      rw [hmax_val, Pi.add_apply]
      by_contra! hlt
      obtain ⟨β, hβ_fold, hβi⟩ := exists_mem_eq_minVec hMfold i
      have hβi_lt : β i < α i := by rw [hβi, hαi]; exact hlt
      obtain ⟨j, hjlt, _, hα_ex⟩ := hMfold.exchange hβ_fold hα_fold hβi_lt
      have hβ_le_max : β j ≤ κ j + τ j := by
        have h1 := le_maxVec hMfold hβ_fold j
        rw [hmax_val, Pi.add_apply] at h1
        exact h1
      have hτj0 : τ j = 0 := by
        by_contra hτj_ne
        have hτj_pos : 0 < τ j := Nat.pos_of_ne_zero hτj_ne
        have hαj : α j = κ j + τ j := by
          have hτj := congrFun hτeq j
          rw [Pi.sub_apply, kproj_apply] at hτj
          omega
        omega
      have hαj_lt : α j < κ j := by rw [hτj0, add_zero] at hβ_le_max; omega
      have hα'J : elemExch α j i ∈ J := by
        rw [hfold] at hα_ex
        exact (mem_deleteMConvex_iff.mp hα_ex).1
      have hij : i ≠ j := fun h ↦ by subst h; omega
      have hle_proj : kproj κ α ≤ kproj κ (elemExch α j i) := fun k ↦ by
        rw [kproj_apply, kproj_apply, elemExch_apply]
        by_cases hkj : k = j
        · subst hkj; simp only [hij.symm, ↓reduceIte]; omega
        · by_cases hki : k = i
          · subst hki; simp only [hij, ↓reduceIte]; omega
          · simp only [hkj, hki, ↓reduceIte]; omega
      have hlt_proj : kproj κ α < kproj κ (elemExch α j i) := by
        refine lt_of_le_not_ge hle_proj fun hge ↦ ?_
        have hge_j : kproj κ (elemExch α j i) j ≤ kproj κ α j := hge j
        rw [kproj_apply, kproj_apply, elemExch_apply_left _ hij.symm] at hge_j
        omega
      exact absurd ((mem_kmax_iff.mp hαmax).2.2 (mem_kprojSet_iff.mpr
        ⟨elemExch α j i, hα'J, rfl⟩) hle_proj) (not_le_of_gt hlt_proj)
  exact (isDelThenTransSeq_def _ _ _ _).mpr ⟨hsum, hdel, hts⟩

/-- **Theorem 3.18**: for `κ ≤ maxVec J`, elementary deletion-then-translation retraction
sequences modulo reordering of deletions and translations are in explicit bijection with
`sectionVectors κ J`, sending `(ds, ts)` to `listCountVec ts`. -/
noncomputable def sections_and_embedded_minors {n : ℕ} {J : Set (Fin n → ℕ)}
    (hJ : IsMConvexSet J) {κ : Fin n → ℕ} (hκ : κ ≤ maxVec J) :
    ElemRetractSeq J κ ≃ {τ : Fin n → ℕ // τ ∈ sectionVectors κ J} where
  toFun := Quotient.lift
    (fun p ↦ ⟨listCountVec p.1.2, delThenTransSeq_mem_sectionVectors hJ hκ p.2⟩)
    (fun _ _ ⟨_, h2⟩ ↦ Subtype.ext (listCountVec_eq_iff_perm.mpr h2))
  invFun τ := Quotient.mk _
    ⟨((exists_listCountVec (maxVec J - κ - τ.1)).choose, (exists_listCountVec τ.1).choose),
      sectionVector_isDelThenTransSeq hJ hκ τ.2⟩
  left_inv := Quotient.ind fun p ↦ by
    apply Quotient.sound
    obtain ⟨hsum, _, _⟩ := (isDelThenTransSeq_def _ _ _ _).mp p.2
    have hds_cnt : listCountVec (exists_listCountVec (maxVec J - κ - listCountVec p.1.2)).choose =
        maxVec J - κ - listCountVec p.1.2 := (exists_listCountVec _).choose_spec
    have hts_cnt : listCountVec (exists_listCountVec (listCountVec p.1.2)).choose =
        listCountVec p.1.2 := (exists_listCountVec _).choose_spec
    have hd_eq : listCountVec (exists_listCountVec (maxVec J - κ - listCountVec p.1.2)).choose =
        listCountVec p.1.1 := by
      rw [hds_cnt]
      ext k
      have hk := congrFun hsum k
      simp only [Pi.sub_apply, Pi.add_apply] at hk ⊢
      omega
    exact ⟨listCountVec_eq_iff_perm.mp hd_eq, listCountVec_eq_iff_perm.mp hts_cnt⟩
  right_inv τ := by
    ext i
    exact congrFun (exists_listCountVec τ.1).choose_spec i

/-- **Corollary 3.19**: for `κ ≤ maxVec J` and `α ∈ kmax κ J` with `τ = α - kproj κ α` and
`ν = maxVec J - κ - τ`, we have `IsEffCoindep J ν`,
`IsValidTrans (deleteMConvex J ν) (-toIntVec τ)`,
`retract κ J = translateMConvex (deleteMConvex J ν) (-toIntVec τ)`, and
`deleteMConvex J ν = translateMConvex (retract κ J) (toIntVec τ)`. -/
theorem description_of_embedded_minor {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {κ : Fin n → ℕ} (hκ : κ ≤ maxVec J) {α : Fin n → ℕ} (hα : α ∈ kmax κ J) :
    let τ := α - kproj κ α
    let ν := maxVec J - κ - τ
    IsEffCoindep J ν ∧
      IsValidTrans (deleteMConvex J ν) (-toIntVec τ) ∧
      retract κ J = translateMConvex (deleteMConvex J ν) (-toIntVec τ) ∧
      deleteMConvex J ν = translateMConvex (retract κ J) (toIntVec τ) := by
  intro τ ν
  let e := sections_and_embedded_minors hJ hκ
  let τsub : {t : Fin n → ℕ // t ∈ sectionVectors κ J} :=
    ⟨τ, mem_sectionVectors_iff.mpr ((isSectionVector_def _ _ _).mpr ⟨α, hα, rfl⟩)⟩
  let q := e.symm τsub
  let ds := (Quotient.out q).1.1
  let ts := (Quotient.out q).1.2
  have hmem := (isDelThenTransSeq_def _ _ _ _).mp (Quotient.out q).2
  have hts_eq : listCountVec ts = τ := by
    have h1 : (e (Quotient.mk _ (Quotient.out q))).1 = τ := by
      rw [Quotient.out_eq q]
      exact congrArg Subtype.val (e.apply_symm_apply τsub)
    exact h1
  have hκτ_le : κ + τ ≤ maxVec J := fun k ↦ by
    have hαJ : α ∈ J := (mem_kmax_iff.mp hα).1
    have hαle : α k ≤ maxVec J k := le_maxVec hJ hαJ k
    have hκk : κ k ≤ maxVec J k := hκ k
    simp only [τ, Pi.add_apply, Pi.sub_apply, kproj_apply]
    omega
  have hds_eq : listCountVec ds = ν := by
    ext k
    have hk : listCountVec ds k + listCountVec ts k = maxVec J k - κ k := congrFun hmem.1 k
    have hk2 : listCountVec ts k = τ k := congrFun hts_eq k
    have hκk : κ k ≤ maxVec J k := hκ k
    have hκτk : κ k + τ k ≤ maxVec J k := hκτ_le k
    change listCountVec ds k = maxVec J k - κ k - τ k
    omega
  have hdel_spec := (isElemDelSeq_spec hJ ds).2 hmem.2.1
  have hco : IsEffCoindep J ν := hds_eq ▸ (isElemDelSeq_spec hJ ds).1.mp hmem.2.1
  have hts_spec := (isElemTransSeq_spec hdel_spec.2.1 ts).2 hmem.2.2
  have hval : IsValidTrans (deleteMConvex J ν) (-toIntVec τ) := by
    have hv := hts_spec.2.2
    rwa [hdel_spec.1, hds_eq, hts_eq] at hv
  have hret_eq : retract κ J = translateMConvex (deleteMConvex J ν) (-toIntVec τ) := by
    have hret : foldlElemRetract J (ds ++ ts) = retract κ J := by
      refine foldlElemRetract_eq_retract_of_sum hJ ?_
      ext k
      have hk : listCountVec ds k + listCountVec ts k = maxVec J k - κ k := congrFun hmem.1 k
      have hκk : κ k ≤ maxVec J k := hκ k
      simp only [listCountVec_def, List.count_append, Pi.add_apply] at hk ⊢
      omega
    rw [foldlElemRetract_append, hts_spec.1, hdel_spec.1, hds_eq, hts_eq] at hret
    exact hret.symm
  have hdel_eq : deleteMConvex J ν = translateMConvex (retract κ J) (toIntVec τ) := by
    rw [hret_eq, translateMConvex_add (isMConvexSet_deleteMConvex hJ hco) hval]
    have hzero : -toIntVec τ + toIntVec τ = 0 := neg_add_cancel _
    rw [hzero]
    refine Set.ext fun β ↦ ?_
    simp only [mem_translateMConvex_iff, Pi.zero_apply, add_zero, Int.ofNat_inj]
    exact ⟨fun hβ ↦ ⟨β, hβ, fun _ ↦ rfl⟩, fun ⟨γ, hγ, hEq⟩ ↦ (funext fun i ↦ (hEq i).symm) ▸ hγ⟩
  exact ⟨hco, hval, hret_eq, hdel_eq⟩

/-- **Lemma 3.21**: for any M-convex set `J` and cage `κ`, `sectionVectors κ J` is an M-convex
set. -/
theorem isMConvexSet_sectionVectors {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    (κ : Fin n → ℕ) :
    IsMConvexSet (sectionVectors κ J) := by
  obtain ⟨x, hx⟩ := retract_nonempty hJ κ
  have hFx : IsMConvexSet {α ∈ J | kproj κ α = x} := isMConvexSet_kproj_fiber hJ hx
  have hval : IsValidTrans {α ∈ J | kproj κ α = x} (-toIntVec x) := by
    rw [isValidTrans_def]
    intro i
    obtain ⟨α, ⟨_, hαx⟩, hαi⟩ := exists_mem_eq_minVec hFx i
    have hle : x i ≤ α i := hαx ▸ kproj_le_left κ α i
    rw [hαi] at hle
    simp only [Pi.neg_apply, toIntVec_apply]
    omega
  have hsec : sectionVectors κ J = translateMConvex {α ∈ J | kproj κ α = x} (-toIntVec x) := by
    ext τ
    simp only [mem_sectionVectors_iff, isSectionVector_def, mem_translateMConvex_iff,
      mem_ofPred_eq]
    constructor
    · rintro hτ
      have hsecτ : IsSectionVector κ J τ := (isSectionVector_def _ _ _).mpr hτ
      obtain ⟨hmem, hproj⟩ := mem_kmax_add_of_isSectionVector hJ hsecτ hx
      refine ⟨x + τ, ⟨(mem_kmax_iff.mp hmem).1, hproj⟩, fun i ↦ ?_⟩
      simp only [Pi.add_apply, Pi.neg_apply, toIntVec_apply]
      omega
    · rintro ⟨α, ⟨hαJ, hαx⟩, hατ⟩
      have hαmax : α ∈ kmax κ J := mem_kmax_iff.mpr ⟨hαJ, hαx.symm ▸ mem_retract_iff.mp hx⟩
      refine ⟨α, hαmax, funext fun i ↦ ?_⟩
      have h1 := hατ i
      have hle : x i ≤ α i := hαx ▸ kproj_le_left κ α i
      rw [hαx]
      simp only [Pi.sub_apply, Pi.neg_apply, toIntVec_apply] at h1 ⊢
      omega
  rw [hsec]
  exact isMConvexSet_translateMConvex hFx hval

/-- **Sharp Simplex M-Convexity Criterion** (`Caged_Retraction.tex:131`): the discrete simplex
$\Delta_n^r$ is an M-convex set of rank $r$ if and only if $r = 0 \lor 0 < n$. -/
theorem isMConvexSetOfRank_simplex_iff {n r : ℕ} :
    IsMConvexSetOfRank n r (simplex n r) ↔ r = 0 ∨ 0 < n :=
  ⟨fun h ↦ simplex_nonempty_iff.mp ((isMConvexSetOfRank_def n r _).mp h).1,
   fun h ↦ isMConvexSetOfRank_simplex (simplex_nonempty_iff.mpr h)⟩

/-- **Boundary Witness** (`Caged_Retraction.tex:131`): when $n = 0$ and $r = 1$, $\Delta_0^1 =
\varnothing$ is empty and therefore not an M-convex set under Definition 2.1. -/
theorem not_isMConvexSet_simplex_zero_one : ¬ IsMConvexSet (simplex 0 1) := fun h ↦ by
  have hne := simplex_nonempty_iff.mp ((isMConvexSet_def _).mp h).1
  omega

/-- **Example 3.4**: for `J = {![3, 0], ![2, 1], ![1, 2]}` and `κ = ![2, 1]`, we have
`kprojSet κ J = {![2, 0], ![2, 1], ![1, 1]}` and `retract κ J = {![2, 1]}`. -/
theorem example_retract_2_1 :
    let J : Set (Fin 2 → ℕ) := {![3, 0], ![2, 1], ![1, 2]}
    let κ : Fin 2 → ℕ := ![2, 1]
    kprojSet κ J = {![2, 0], ![2, 1], ![1, 1]} ∧ retract κ J = {![2, 1]} := by
  intro J κ
  have hk : ∀ a b : Fin 2 → ℕ, (∀ i : Fin 2, min (a i) (κ i) = b i) → kproj κ a = b :=
    fun a b h ↦ funext fun i ↦ (kproj_apply κ a i).trans (h i)
  have e0 : kproj κ ![3, 0] = ![2, 0] := hk ![3, 0] ![2, 0] (fun i ↦ by fin_cases i <;> decide)
  have e1 : kproj κ ![2, 1] = ![2, 1] := hk ![2, 1] ![2, 1] (fun i ↦ by fin_cases i <;> decide)
  have e2 : kproj κ ![1, 2] = ![1, 1] := hk ![1, 2] ![1, 1] (fun i ↦ by fin_cases i <;> decide)
  have hproj : kprojSet κ J = {![2, 0], ![2, 1], ![1, 1]} := by
    ext x; simp only [mem_kprojSet_iff, J, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨α, hα, hαx⟩ ↦ by
        rcases hα with rfl | rfl | rfl
        · exact Or.inl (hαx ▸ e0)
        · exact Or.inr (Or.inl (hαx ▸ e1))
        · exact Or.inr (Or.inr (hαx ▸ e2)),
      fun hx ↦ by
        rcases hx with rfl | rfl | rfl
        · exact ⟨![3, 0], Or.inl rfl, e0⟩
        · exact ⟨![2, 1], Or.inr (Or.inl rfl), e1⟩
        · exact ⟨![1, 2], Or.inr (Or.inr rfl), e2⟩⟩
  refine ⟨hproj, ?_⟩
  ext x; rw [mem_retract_iff, hproj]; simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, hmax_x⟩
    · exfalso
      have hge := hmax_x (Or.inr (Or.inl rfl)) (fun k ↦ by fin_cases k <;> decide) 1
      simp at hge
    · rfl
    · exfalso
      have hge := hmax_x (Or.inr (Or.inl rfl)) (fun k ↦ by fin_cases k <;> decide) 0
      simp at hge
  · rintro rfl
    refine ⟨Or.inr (Or.inl rfl), ?_⟩
    rintro y (rfl | rfl | rfl) hy
    · have h1 := hy 1; simp at h1
    · exact le_rfl
    · have h0 := hy 0; simp at h0

end TwoPathsAndSections

end

end Papers.arxiv_2608_17130
