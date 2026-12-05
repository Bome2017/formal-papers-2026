module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.InducedOrientation
import Mathlib.Tactic.FinCases

/-!
# Unique Sink Orientation Theorem (Theorem 3), Lemma 3, Lemma 5, and Corollary 1

This module formalizes **Lemma 3**, the Hamming-layer reduction
to 2-subcubes, **Lemma 5**, **Theorem 3**, and **Corollary 1**
from Section 3 (lines 227–336) of Sandro M. Roch, *Signotopes Induce Unique Sink Orientations on
Grids* (`arXiv:2604.04097v1`).

## Main declarations

* `Papers.arxiv_2604_04097.diffCoords`, `Papers.arxiv_2604_04097.hammingDist`,
  `Papers.arxiv_2604_04097.spanSubgrid`: Hamming distance and spanned subcubes.
* `Papers.arxiv_2604_04097.BlockSignotope.unique_sink_of_gridDim_le_two`: **Lemma 3**.
* `Papers.arxiv_2604_04097.exists_two_sinks_subgrid_gridDim_two` and
  `Papers.arxiv_2604_04097.BlockSignotope.unique_sink_inducedOrientation`: **Lemma 5**.
* `Papers.arxiv_2604_04097.BlockSignotope.isUSO_inducedOrientation`: **Theorem 3**.
* `Papers.arxiv_2604_04097.BlockSignotope.rfBlock`,
  `Papers.arxiv_2604_04097.BlockSignotope.rfSignotope`,
  `Papers.arxiv_2604_04097.BlockSignotope.bijOn_rfSignotope`: **Corollary 1**.

## Source correspondence

* Section 3, lines 227–336.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset

/-! ### 5. Hamming distance, spanned subcubes, and Lemma 3 ($\dim S \le 2$) -/

/-- The set of coordinates $u \triangle v = \{i : \mathrm{Fin}\ r \mid u_i \ne v_i\}$ in which two
$r$-tuples $u$ and $v$ differ (Section 3, line 304). -/
def diffCoords {r : ℕ} (u v : Fin r → ℕ) : Finset (Fin r) :=
  {i : Fin r | u i ≠ v i}

@[simp, grind =]
theorem mem_diffCoords {r : ℕ} {u v : Fin r → ℕ} {i : Fin r} :
    i ∈ diffCoords u v ↔ u i ≠ v i := by
  simp [diffCoords]

theorem diffCoords_comm {r : ℕ} (u v : Fin r → ℕ) :
    diffCoords u v = diffCoords v u := by
  ext i
  simp [ne_comm]

@[simp]
theorem diffCoords_self {r : ℕ} (u : Fin r → ℕ) :
    diffCoords u u = ∅ := by
  ext i
  simp

theorem diffCoords_eq_empty_iff {r : ℕ} {u v : Fin r → ℕ} :
    diffCoords u v = ∅ ↔ u = v := by
  rw [Finset.eq_empty_iff_forall_notMem, funext_iff]
  simp

/-- The Hamming distance $|u \triangle v|$ between two $r$-tuples $u$ and $v$. -/
def hammingDist {r : ℕ} (u v : Fin r → ℕ) : ℕ :=
  #(diffCoords u v)

theorem hammingDist_def {r : ℕ} (u v : Fin r → ℕ) :
    hammingDist u v = #(diffCoords u v) := rfl

theorem hammingDist_comm {r : ℕ} (u v : Fin r → ℕ) :
    hammingDist u v = hammingDist v u := by
  rw [hammingDist, diffCoords_comm, hammingDist]

@[simp]
theorem hammingDist_self {r : ℕ} (u : Fin r → ℕ) :
    hammingDist u u = 0 := by
  simp [hammingDist]

theorem hammingDist_eq_zero_iff {r : ℕ} {u v : Fin r → ℕ} :
    hammingDist u v = 0 ↔ u = v := by
  rw [hammingDist, Finset.card_eq_zero, diffCoords_eq_empty_iff]

theorem hammingDist_eq_one_iff_gridAdj {r : ℕ} {u v : Fin r → ℕ} :
    hammingDist u v = 1 ↔ GridAdj u v := by
  rw [hammingDist, Finset.card_eq_one, gridAdj_def]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, ?_, fun j hj ↦ ?_⟩, fun ⟨i, hne, hother⟩ ↦ ⟨i, ?_⟩⟩
  · exact mem_diffCoords.mp (hi ▸ Finset.mem_singleton_self i)
  · by_contra hne
    have hmem : j ∈ ({i} : Finset (Fin r)) := hi ▸ mem_diffCoords.mpr hne
    exact hj (Finset.mem_singleton.mp hmem)
  · ext j
    simp only [mem_diffCoords, Finset.mem_singleton]
    exact ⟨fun h ↦ by_contra fun hj ↦ h (hother j hj), fun h ↦ h ▸ hne⟩

/-- Two distinct sinks in the same subgrid $S$ cannot be grid-adjacent and therefore differ in at
least two coordinates. -/
theorem two_le_hammingDist_of_isSinkIn_of_ne {r : ℕ} {O : GridOrientation r} {S : Subgrid r}
    {c c' : Fin r → ℕ} (hc : IsSinkIn O S c) (hc' : IsSinkIn O S c') (hne : c ≠ c') :
    2 ≤ hammingDist c c' := by
  have h0 : hammingDist c c' ≠ 0 := mt hammingDist_eq_zero_iff.mp hne
  have h1 : hammingDist c c' ≠ 1 := by
    intro h
    have hadj : GridAdj c c' := hammingDist_eq_one_iff_gridAdj.mp h
    exact O.arc_asymm (hc.2 c' hc'.1 hadj) (hc'.2 c hc.1 hadj.symm)
  omega

/-- Any two sinks in a subgrid $S$ that differ in at most one coordinate are equal. -/
theorem eq_of_isSinkIn_of_hammingDist_le_one {r : ℕ} {O : GridOrientation r} {S : Subgrid r}
    {c c' : Fin r → ℕ} (hc : IsSinkIn O S c) (hc' : IsSinkIn O S c')
    (hle : hammingDist c c' ≤ 1) : c = c' := by
  by_contra hne
  have h2 := two_le_hammingDist_of_isSinkIn_of_ne hc hc' hne
  omega

theorem diffCoords_subset_activeCoords {r : ℕ} {S : Subgrid r} {u v : Fin r → ℕ}
    (hu : u ∈ S.verts) (hv : v ∈ S.verts) :
    diffCoords u v ⊆ S.activeCoords := by
  intro i hi
  rw [Subgrid.mem_activeCoords]
  have hne : u i ≠ v i := mem_diffCoords.mp hi
  have hsub : ({u i, v i} : Finset ℕ) ⊆ S.blocks i := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Subgrid.mem_verts.mp hu i
    · exact Subgrid.mem_verts.mp hv i
  have hcard : #({u i, v i} : Finset ℕ) = 2 := Finset.card_pair hne
  have hle := Finset.card_le_card hsub
  omega

theorem hammingDist_le_gridDim {r : ℕ} {S : Subgrid r} {u v : Fin r → ℕ}
    (hu : u ∈ S.verts) (hv : v ∈ S.verts) :
    hammingDist u v ≤ S.gridDim :=
  Finset.card_le_card (diffCoords_subset_activeCoords hu hv)

/-- The minimal subgrid (subcube) $Q = \{u_1, v_1\} \times \cdots \times \{u_r, v_r\}$ spanned by
two vertices $u$ and $v$ (Section 3, lines 249 and 306). -/
def spanSubgrid {r : ℕ} (u v : Fin r → ℕ) : Subgrid r where
  blocks i := {u i, v i}
  nonempty i := ⟨u i, by simp⟩

@[simp, grind =]
theorem spanSubgrid_blocks {r : ℕ} (u v : Fin r → ℕ) (i : Fin r) :
    (spanSubgrid u v).blocks i = {u i, v i} := rfl

@[grind =]
theorem mem_spanSubgrid_verts {r : ℕ} {u v w : Fin r → ℕ} :
    w ∈ (spanSubgrid u v).verts ↔ ∀ i : Fin r, w i = u i ∨ w i = v i := by
  simp [Subgrid.mem_verts]

theorem left_mem_spanSubgrid_verts {r : ℕ} (u v : Fin r → ℕ) :
    u ∈ (spanSubgrid u v).verts :=
  mem_spanSubgrid_verts.mpr fun _ ↦ Or.inl rfl

theorem right_mem_spanSubgrid_verts {r : ℕ} (u v : Fin r → ℕ) :
    v ∈ (spanSubgrid u v).verts :=
  mem_spanSubgrid_verts.mpr fun _ ↦ Or.inr rfl

theorem spanSubgrid_le_of_mem_verts {r : ℕ} {S : Subgrid r} {u v : Fin r → ℕ}
    (hu : u ∈ S.verts) (hv : v ∈ S.verts) :
    spanSubgrid u v ≤ S := by
  intro i x hx
  simp only [spanSubgrid_blocks, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact Subgrid.mem_verts.mp hu i
  · exact Subgrid.mem_verts.mp hv i

@[simp]
theorem activeCoords_spanSubgrid {r : ℕ} (u v : Fin r → ℕ) :
    (spanSubgrid u v).activeCoords = diffCoords u v := by
  ext i
  simp only [Subgrid.mem_activeCoords, spanSubgrid_blocks, mem_diffCoords]
  by_cases h : u i = v i <;> simp [h]

@[simp]
theorem gridDim_spanSubgrid {r : ℕ} (u v : Fin r → ℕ) :
    (spanSubgrid u v).gridDim = hammingDist u v := by
  rw [← Subgrid.card_activeCoords, activeCoords_spanSubgrid, hammingDist]

@[simp]
theorem polytopeDim_spanSubgrid {r : ℕ} (u v : Fin r → ℕ) :
    (spanSubgrid u v).polytopeDim = hammingDist u v := by
  rw [Subgrid.polytopeDim_def, hammingDist, diffCoords, Finset.card_eq_sum_ones,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : u i = v i <;> simp [h]

private lemma vertexSet_fin_two (w : Fin 2 → ℕ) :
    vertexSet w = {w 0, w 1} := by
  ext x; simp [vertexSet_def, Fin.exists_fin_two, eq_comm]

private lemma isMonotoneSignSeq_quad_of_isSignotope {U : Finset ℕ} {χ : Finset ℕ → Bool}
    (hχ : IsSignotope 3 U χ) {a₁ a₂ a₃ a₄ : ℕ}
    (h₁ : a₁ ∈ U) (h₂ : a₂ ∈ U) (h₃ : a₃ ∈ U) (h₄ : a₄ ∈ U)
    (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) (h₃₄ : a₃ < a₄) :
    IsMonotoneSignSeq [χ {a₂, a₃, a₄}, χ {a₁, a₃, a₄}, χ {a₁, a₂, a₄}, χ {a₁, a₂, a₃}] := by
  have hsub : ({a₁, a₂, a₃, a₄} : Finset ℕ) ⊆ U := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : #({a₁, a₂, a₃, a₄} : Finset ℕ) = 4 := by
    rw [← length_sortedList, sortedList_quad h₁₂ h₂₃ h₃₄]; rfl
  have hmono := hχ {a₁, a₂, a₃, a₄} hsub hcard
  rwa [signSeq_quad χ h₁₂ h₂₃ h₃₄] at hmono

private lemma set3_102 (a b c : ℕ) : ({b, a, c} : Finset ℕ) = {a, b, c} :=
  Finset.insert_comm b a {c}

private lemma set3_201 (a b c : ℕ) : ({c, a, b} : Finset ℕ) = {a, b, c} := by
  ext x; simp; tauto

/-- Four-case 2D rank-3 block signotope analysis (Section 3, Lemma 3 proof, lines 255–271 and
Figure 5): on any rank-3 block signotope $B : \mathrm{BlockSignotope}\ 2$, two vertices $u, v$
differing in both coordinates cannot both be sinks in $B.\mathrm{toSubgrid}$. -/
theorem BlockSignotope.not_isSinkIn_pair_of_ne_both (B : BlockSignotope 2)
    {u v : Fin 2 → ℕ}
    (hu : IsSinkIn B.inducedOrientation B.toSubgrid u)
    (hv : IsSinkIn B.inducedOrientation B.toSubgrid v)
    (h0 : u 0 ≠ v 0) (h1 : u 1 ≠ v 1) : False := by
  let c₁ : ℕ := u 0
  let c₂ : ℕ := u 1
  let c₁' : ℕ := v 0
  let c₂' : ℕ := v 1
  have hu0 : u 0 = c₁ := rfl
  have hu1 : u 1 = c₂ := rfl
  have hv0 : v 0 = c₁' := rfl
  have hv1 : v 1 = c₂' := rfl
  have hc₁ : c₁ ∈ B.blocks 0 := Subgrid.mem_verts.mp hu.1 0
  have hc₂ : c₂ ∈ B.blocks 1 := Subgrid.mem_verts.mp hu.1 1
  have hc₁' : c₁' ∈ B.blocks 0 := Subgrid.mem_verts.mp hv.1 0
  have hc₂' : c₂' ∈ B.blocks 1 := Subgrid.mem_verts.mp hv.1 1
  have hc₁U : c₁ ∈ B.groundSet := B.subset_groundSet 0 hc₁
  have hc₂U : c₂ ∈ B.groundSet := B.subset_groundSet 1 hc₂
  have hc₁'U : c₁' ∈ B.groundSet := B.subset_groundSet 0 hc₁'
  have hc₂'U : c₂' ∈ B.groundSet := B.subset_groundSet 1 hc₂'
  have hlt01 : (0 : Fin 2) < 1 := by decide
  have hc₁_c₂ : c₁ < c₂ := B.block_lt hlt01 c₁ hc₁ c₂ hc₂
  have hc₁_c₂' : c₁ < c₂' := B.block_lt hlt01 c₁ hc₁ c₂' hc₂'
  have hc₁'_c₂ : c₁' < c₂ := B.block_lt hlt01 c₁' hc₁' c₂ hc₂
  have hc₁'_c₂' : c₁' < c₂' := B.block_lt hlt01 c₁' hc₁' c₂' hc₂'
  let w₁ : Fin 2 → ℕ := ![c₁', c₂]
  let w₂ : Fin 2 → ℕ := ![c₁, c₂']
  have hw₁0 : w₁ 0 = c₁' := rfl
  have hw₁1 : w₁ 1 = c₂ := rfl
  have hw₂0 : w₂ 0 = c₁ := rfl
  have hw₂1 : w₂ 1 = c₂' := rfl
  have hw₁ : w₁ ∈ B.toSubgrid.verts := Subgrid.mem_verts.mpr fun i ↦ by
    fin_cases i
    · exact hc₁'
    · exact hc₂
  have hw₂ : w₂ ∈ B.toSubgrid.verts := Subgrid.mem_verts.mpr fun i ↦ by
    fin_cases i
    · exact hc₁
    · exact hc₂'
  have hadj_uw₁ : AdjInDim 0 u w₁ := ⟨h0, fun j hj ↦ by
    fin_cases j
    · exact False.elim (hj rfl)
    · rfl⟩
  have hadj_uw₂ : AdjInDim 1 u w₂ := ⟨h1, fun j hj ↦ by
    fin_cases j
    · rfl
    · exact False.elim (hj rfl)⟩
  have hadj_vw₂ : AdjInDim 0 v w₂ := ⟨h0.symm, fun j hj ↦ by
    fin_cases j
    · exact False.elim (hj rfl)
    · rfl⟩
  have hadj_vw₁ : AdjInDim 1 v w₁ := ⟨h1.symm, fun j hj ↦ by
    fin_cases j
    · rfl
    · exact False.elim (hj rfl)⟩
  have hw₁u : B.inducedOrientation.arc w₁ u := hu.2 w₁ hw₁ hadj_uw₁.gridAdj
  have hw₂u : B.inducedOrientation.arc w₂ u := hu.2 w₂ hw₂ hadj_uw₂.gridAdj
  have hw₂v : B.inducedOrientation.arc w₂ v := hv.2 w₂ hw₂ hadj_vw₂.gridAdj
  have hw₁v : B.inducedOrientation.arc w₁ v := hv.2 w₁ hw₁ hadj_vw₁.gridAdj
  have hvu : vertexSet u = {c₁, c₂} := vertexSet_fin_two u
  have hvv : vertexSet v = {c₁', c₂'} := vertexSet_fin_two v
  have hvw₁ : vertexSet w₁ = {c₁', c₂} := vertexSet_fin_two w₁
  have hvw₂ : vertexSet w₂ = {c₁, c₂'} := vertexSet_fin_two w₂
  rcases lt_or_gt_of_ne h0 with h11' | h1'1 <;> rcases lt_or_gt_of_ne h1 with h22' | h2'2
  · -- Case 1: c₁ < c₁' < c₂ < c₂'
    have hchi1 : B.chi {c₁, c₁', c₂} = false := by
      have h := (hadj_uw₁.inducedOrientation_arc_symm_iff_of_lt B.chi h11').mp hw₁u
      simpa only [hw₁0, hvu, set3_102 c₁ c₁' c₂] using h
    have hchi2 : B.chi {c₁, c₂, c₂'} = false := by
      have h := (hadj_uw₂.inducedOrientation_arc_symm_iff_of_lt B.chi h22').mp hw₂u
      simpa only [hw₂1, hvu, set3_201 c₁ c₂ c₂'] using h
    have hchi3 : B.chi {c₁, c₁', c₂'} = true := by
      have h := (hadj_vw₂.symm.inducedOrientation_arc_iff_of_lt B.chi h11').mp hw₂v
      simpa only [hv0, hvw₂, set3_102 c₁ c₁' c₂'] using h
    have hmono := isMonotoneSignSeq_quad_of_isSignotope B.isSignotope
      hc₁U hc₁'U hc₂U hc₂'U h11' hc₁'_c₂ h22'
    rw [hchi2, hchi3, hchi1] at hmono
    generalize B.chi {c₁', c₂, c₂'} = s₀ at hmono
    revert s₀ hmono; decide
  · -- Case 2: c₁ < c₁' < c₂' < c₂
    have hchi1 : B.chi {c₁, c₁', c₂} = false := by
      have h := (hadj_uw₁.inducedOrientation_arc_symm_iff_of_lt B.chi h11').mp hw₁u
      simpa only [hw₁0, hvu, set3_102 c₁ c₁' c₂] using h
    have hchi2 : B.chi {c₁, c₂', c₂} = true := by
      have h := (hadj_uw₂.symm.inducedOrientation_arc_iff_of_lt B.chi h2'2).mp hw₂u
      simpa only [hu1, hvw₂, set3_201 c₁ c₂' c₂] using h
    have hchi3 : B.chi {c₁, c₁', c₂'} = true := by
      have h := (hadj_vw₂.symm.inducedOrientation_arc_iff_of_lt B.chi h11').mp hw₂v
      simpa only [hv0, hvw₂, set3_102 c₁ c₁' c₂'] using h
    have hmono := isMonotoneSignSeq_quad_of_isSignotope B.isSignotope
      hc₁U hc₁'U hc₂'U hc₂U h11' hc₁'_c₂' h2'2
    rw [hchi2, hchi1, hchi3] at hmono
    generalize B.chi {c₁', c₂', c₂} = s₀ at hmono
    revert s₀ hmono; decide
  · -- Case 3: c₁' < c₁ < c₂ < c₂'
    have hchi1 : B.chi {c₁', c₁, c₂} = true := by
      have h := (hadj_uw₁.symm.inducedOrientation_arc_iff_of_lt B.chi h1'1).mp hw₁u
      simpa only [hu0, hvw₁, set3_102 c₁' c₁ c₂] using h
    have hchi2 : B.chi {c₁, c₂, c₂'} = false := by
      have h := (hadj_uw₂.inducedOrientation_arc_symm_iff_of_lt B.chi h22').mp hw₂u
      simpa only [hw₂1, hvu, set3_201 c₁ c₂ c₂'] using h
    have hchi3 : B.chi {c₁', c₁, c₂'} = false := by
      have h := (hadj_vw₂.inducedOrientation_arc_symm_iff_of_lt B.chi h1'1).mp hw₂v
      simpa only [hw₂0, hvv, set3_102 c₁' c₁ c₂'] using h
    have hchi4 : B.chi {c₁', c₂, c₂'} = true := by
      have h := (hadj_vw₁.symm.inducedOrientation_arc_iff_of_lt B.chi h22').mp hw₁v
      simpa only [hv1, hvw₁, set3_201 c₁' c₂ c₂'] using h
    have hmono := isMonotoneSignSeq_quad_of_isSignotope B.isSignotope
      hc₁'U hc₁U hc₂U hc₂'U h1'1 hc₁_c₂ h22'
    rw [hchi2, hchi4, hchi3, hchi1] at hmono
    revert hmono; decide
  · -- Case 4: c₁' < c₁ < c₂' < c₂
    have hchi1 : B.chi {c₁', c₁, c₂} = true := by
      have h := (hadj_uw₁.symm.inducedOrientation_arc_iff_of_lt B.chi h1'1).mp hw₁u
      simpa only [hu0, hvw₁, set3_102 c₁' c₁ c₂] using h
    have hchi2 : B.chi {c₁, c₂', c₂} = true := by
      have h := (hadj_uw₂.symm.inducedOrientation_arc_iff_of_lt B.chi h2'2).mp hw₂u
      simpa only [hu1, hvw₂, set3_201 c₁ c₂' c₂] using h
    have hchi4 : B.chi {c₁', c₂', c₂} = false := by
      have h := (hadj_vw₁.inducedOrientation_arc_symm_iff_of_lt B.chi h2'2).mp hw₁v
      simpa only [hw₁1, hvv, set3_201 c₁' c₂' c₂] using h
    have hmono := isMonotoneSignSeq_quad_of_isSignotope B.isSignotope
      hc₁'U hc₁U hc₂'U hc₂U h1'1 hc₁_c₂' h2'2
    rw [hchi2, hchi4, hchi1] at hmono
    generalize B.chi {c₁', c₁, c₂'} = s₃ at hmono
    revert s₃ hmono; decide

/-- On any rank-3 block signotope $B : \mathrm{BlockSignotope}\ 2$, $B.\mathrm{toSubgrid}$ contains
at most one sink. -/
theorem BlockSignotope.unique_sink_dim_two (B : BlockSignotope 2)
    {c c' : Fin 2 → ℕ}
    (hc : IsSinkIn B.inducedOrientation B.toSubgrid c)
    (hc' : IsSinkIn B.inducedOrientation B.toSubgrid c') : c = c' := by
  by_cases h0 : c 0 = c' 0
  · by_cases h1 : c 1 = c' 1
    · ext i; fin_cases i
      · exact h0
      · exact h1
    · have hadj : AdjInDim 1 c c' := ⟨h1, fun j hj ↦ by
        fin_cases j
        · exact h0
        · exact False.elim (hj rfl)⟩
      exact False.elim (B.inducedOrientation.arc_asymm
        (hc.2 c' hc'.1 hadj.gridAdj) (hc'.2 c hc.1 hadj.symm.gridAdj))
  · by_cases h1 : c 1 = c' 1
    · have hadj : AdjInDim 0 c c' := ⟨h0, fun j hj ↦ by
        fin_cases j
        · exact False.elim (hj rfl)
        · exact h1⟩
      exact False.elim (B.inducedOrientation.arc_asymm
        (hc.2 c' hc'.1 hadj.gridAdj) (hc'.2 c hc.1 hadj.symm.gridAdj))
    · exact False.elim (B.not_isSinkIn_pair_of_ne_both hc hc' h0 h1)

private lemma unique_sink_of_dim_eq_two {d : ℕ} (hd : d = 2) (B : BlockSignotope d)
    {c c' : Fin d → ℕ}
    (hc : IsSinkIn B.inducedOrientation B.toSubgrid c)
    (hc' : IsSinkIn B.inducedOrientation B.toSubgrid c') : c = c' := by
  subst hd
  exact B.unique_sink_dim_two hc hc'

/-- Two sinks in a subgrid $S \le B.\mathrm{toSubgrid}$ that differ in at most two coordinates are
equal (Section 3, Lemma 3 proof, lines 249–271). -/
theorem BlockSignotope.eq_of_isSinkIn_of_hammingDist_le_two {r : ℕ} (B : BlockSignotope r)
    {S : Subgrid r} (hS : S ≤ B.toSubgrid) {c c' : Fin r → ℕ}
    (hc : IsSinkIn B.inducedOrientation S c)
    (hc' : IsSinkIn B.inducedOrientation S c')
    (hdist : hammingDist c c' ≤ 2) : c = c' := by
  by_cases hle1 : hammingDist c c' ≤ 1
  · exact eq_of_isSinkIn_of_hammingDist_le_one hc hc' hle1
  · have hdist2 : hammingDist c c' = 2 := by omega
    let Q₂ : Subgrid r := spanSubgrid c c'
    have hQ₂S : Q₂ ≤ S := spanSubgrid_le_of_mem_verts hc.1 hc'.1
    have hQ₂B : Q₂ ≤ B.toSubgrid := hQ₂S.trans hS
    have hcQ₂ : c ∈ Q₂.verts := left_mem_spanSubgrid_verts c c'
    have hc'Q₂ : c' ∈ Q₂.verts := right_mem_spanSubgrid_verts c c'
    have hc_sink : IsSinkIn B.inducedOrientation Q₂ c := hc.of_le hQ₂S hcQ₂
    have hc'_sink : IsSinkIn B.inducedOrientation Q₂ c' := hc'.of_le hQ₂S hc'Q₂
    let e := B.gridIsoContractToGridDim Q₂ hQ₂B
    have hdim : Q₂.gridDim = 2 := by rw [gridDim_spanSubgrid, hdist2]
    have h₁ : IsSinkIn (B.contractToGridDim Q₂ hQ₂B).inducedOrientation
        (B.contractToGridDim Q₂ hQ₂B).toSubgrid (e.toEquiv ⟨c, hcQ₂⟩).1 :=
      (e.isSinkIn_iff ⟨c, hcQ₂⟩).mp hc_sink
    have h₂ : IsSinkIn (B.contractToGridDim Q₂ hQ₂B).inducedOrientation
        (B.contractToGridDim Q₂ hQ₂B).toSubgrid (e.toEquiv ⟨c', hc'Q₂⟩).1 :=
      (e.isSinkIn_iff ⟨c', hc'Q₂⟩).mp hc'_sink
    have hEq := unique_sink_of_dim_eq_two hdim (B.contractToGridDim Q₂ hQ₂B) h₁ h₂
    have hSub : (⟨c, hcQ₂⟩ : Q₂.verts) = ⟨c', hc'Q₂⟩ :=
      e.toEquiv.injective (Subtype.ext hEq)
    exact congrArg Subtype.val hSub

/-- **Lemma 3** (`\label{lemma:unique_sink_dim2}`, Section 3, lines 227–229):
For any block signotope $B$, the orientation induced by $\mathcal{O}_\chi$ on any subgrid
$S \le B.\mathrm{toSubgrid}$ of grid dimension at most two contains at most one sink. -/
theorem BlockSignotope.unique_sink_of_gridDim_le_two {r : ℕ} (B : BlockSignotope r)
    {S : Subgrid r} (hS : S ≤ B.toSubgrid) (hdim : S.gridDim ≤ 2)
    {c c' : Fin r → ℕ}
    (hc : IsSinkIn B.inducedOrientation S c)
    (hc' : IsSinkIn B.inducedOrientation S c') : c = c' :=
  B.eq_of_isSinkIn_of_hammingDist_le_two hS hc hc'
    ((hammingDist_le_gridDim hc.1 hc'.1).trans hdim)

/-! ### 6. Hamming-layer reduction to 2-subcubes (Theorem 4 & Lemma 5) -/

private lemma diffCoords_subset_of_mem_spanSubgrid {r : ℕ} {c c' w : Fin r → ℕ}
    (hw : w ∈ (spanSubgrid c c').verts) :
    diffCoords c w ⊆ diffCoords c c' := by
  intro i hi; rw [mem_diffCoords] at hi ⊢
  rcases mem_spanSubgrid_verts.mp hw i with hEq | hEq
  · exact False.elim (hi hEq.symm)
  · rwa [← hEq]

private lemma diffCoords_right_eq_sdiff_of_mem_spanSubgrid {r : ℕ} {c c' w : Fin r → ℕ}
    (hw : w ∈ (spanSubgrid c c').verts) :
    diffCoords w c' = diffCoords c c' \ diffCoords c w := by
  ext i; simp only [mem_diffCoords, Finset.mem_sdiff, not_not]
  rcases mem_spanSubgrid_verts.mp hw i with hEq | hEq
  · rw [hEq]; exact ⟨fun h ↦ ⟨h, rfl⟩, fun h ↦ h.1⟩
  · rw [hEq]; exact ⟨fun h ↦ False.elim (h rfl), fun ⟨h₁, h₂⟩ ↦ False.elim (h₁ h₂)⟩

private lemma hammingDist_add_hammingDist_of_mem_spanSubgrid {r : ℕ} {c c' w : Fin r → ℕ}
    (hw : w ∈ (spanSubgrid c c').verts) :
    hammingDist c w + hammingDist w c' = hammingDist c c' := by
  rw [hammingDist, hammingDist, diffCoords_right_eq_sdiff_of_mem_spanSubgrid hw, add_comm,
    Finset.card_sdiff_add_card_eq_card (diffCoords_subset_of_mem_spanSubgrid hw), hammingDist]

private lemma exists_arc_sub_one_of_not_isSinkIn_spanSubgrid_left {r : ℕ}
    {O : GridOrientation r} {c c' w : Fin r → ℕ}
    (hw : w ∈ (spanSubgrid c c').verts)
    (hnot : ¬IsSinkIn O (spanSubgrid c w) w) :
    ∃ u ∈ (spanSubgrid c c').verts, hammingDist c u = hammingDist c w - 1 ∧ O.arc w u := by
  have hw_self : w ∈ (spanSubgrid c w).verts := right_mem_spanSubgrid_verts c w
  rw [isSinkIn_iff_forall_update_not_arc hw_self] at hnot
  push Not at hnot
  rcases hnot with ⟨i, a, ha, harc⟩
  simp only [spanSubgrid_blocks, Finset.mem_insert, Finset.mem_singleton] at ha
  have haw : a ≠ w i := by
    rintro rfl; rw [Function.update_eq_self] at harc; exact O.arc_irrefl w harc
  have hac : a = c i := ha.resolve_right haw
  subst hac
  let u : Fin r → ℕ := Function.update w i (c i)
  have hu : u ∈ (spanSubgrid c c').verts := by
    rw [mem_spanSubgrid_verts]; intro j
    obtain rfl | hji := eq_or_ne j i
    · simp [u]
    · simpa [u, hji] using mem_spanSubgrid_verts.mp hw j
  have hi_mem : i ∈ diffCoords c w := mem_diffCoords.mpr haw
  have hdiff : diffCoords c u = (diffCoords c w).erase i := by
    ext j; simp only [mem_diffCoords, Finset.mem_erase, u]
    obtain rfl | hji := eq_or_ne j i
    · simp
    · simp [hji]
  refine ⟨u, hu, ?_, harc⟩
  rw [hammingDist, hdiff, Finset.card_erase_of_mem hi_mem, hammingDist]

private lemma exists_arc_add_one_of_not_isSinkIn_spanSubgrid_right {r : ℕ}
    {O : GridOrientation r} {c c' w : Fin r → ℕ}
    (hw : w ∈ (spanSubgrid c c').verts)
    (hnot : ¬IsSinkIn O (spanSubgrid w c') w) :
    ∃ u ∈ (spanSubgrid c c').verts, hammingDist c u = hammingDist c w + 1 ∧ O.arc w u := by
  have hw_self : w ∈ (spanSubgrid w c').verts := left_mem_spanSubgrid_verts w c'
  rw [isSinkIn_iff_forall_update_not_arc hw_self] at hnot
  push Not at hnot
  rcases hnot with ⟨i, a, ha, harc⟩
  simp only [spanSubgrid_blocks, Finset.mem_insert, Finset.mem_singleton] at ha
  have haw : a ≠ w i := by
    rintro rfl; rw [Function.update_eq_self] at harc; exact O.arc_irrefl w harc
  have hac' : a = c' i := ha.resolve_left haw
  subst hac'
  let u : Fin r → ℕ := Function.update w i (c' i)
  have hu : u ∈ (spanSubgrid c c').verts := by
    rw [mem_spanSubgrid_verts]; intro j
    obtain rfl | hji := eq_or_ne j i
    · simp [u]
    · simpa [u, hji] using mem_spanSubgrid_verts.mp hw j
  have hi_right : i ∈ diffCoords w c' := mem_diffCoords.mpr haw.symm
  rw [diffCoords_right_eq_sdiff_of_mem_spanSubgrid hw, Finset.mem_sdiff] at hi_right
  have hi_not : i ∉ diffCoords c w := hi_right.2
  have hi_cc' : c i ≠ c' i := mem_diffCoords.mp hi_right.1
  have hdiff : diffCoords c u = insert i (diffCoords c w) := by
    ext j; simp only [mem_diffCoords, Finset.mem_insert, u]
    obtain rfl | hji := eq_or_ne j i
    · simp [hi_cc']
    · simp [hji]
  refine ⟨u, hu, ?_, harc⟩
  rw [hammingDist, hdiff, Finset.card_insert_of_notMem hi_not, hammingDist]

private lemma not_nonempty_of_isAcyclicIn_of_forall_exists_arc {r : ℕ}
    {O : GridOrientation r} {S : Subgrid r} (hA : IsAcyclicIn O S)
    {U : Finset (Fin r → ℕ)} (hUS : U ⊆ S.verts)
    (hstep : ∀ x ∈ U, ∃ y ∈ U, O.arc x y) : ¬U.Nonempty := by
  classical
  let R : (Fin r → ℕ) → (Fin r → ℕ) → Prop := fun x y ↦ x ∈ S.verts ∧ y ∈ S.verts ∧ O.arc x y
  let reach (v : Fin r → ℕ) : Finset (Fin r → ℕ) := {w ∈ S.verts | Relation.TransGen R v w}
  have hno : ∀ n : ℕ, ∀ x ∈ U, #(reach x) ≤ n → False := by
    intro n; induction n with
    | zero =>
      intro x hx hcard
      rcases hstep x hx with ⟨y, hy, hxy⟩
      have hy_mem : y ∈ reach x :=
        Finset.mem_filter.mpr ⟨hUS hy, Relation.TransGen.single ⟨hUS hx, hUS hy, hxy⟩⟩
      have hpos : 0 < #(reach x) := Finset.card_pos.mpr ⟨y, hy_mem⟩
      omega
    | succ n ih =>
      intro x hx hcard
      rcases hstep x hx with ⟨y, hy, hxy⟩
      have hRxy : R x y := ⟨hUS hx, hUS hy, hxy⟩
      have hsub : reach y ⊂ reach x := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨y, Finset.mem_filter.mpr ⟨hUS hy, Relation.TransGen.single hRxy⟩, ?_⟩
          simp only [reach, Finset.mem_filter, not_and]
          exact fun _ ↦ hA y (hUS hy)
        · intro z hz; simp only [reach, Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, Relation.TransGen.head hRxy hz.2⟩
      have hlt : #(reach y) < #(reach x) := Finset.card_lt_card hsub
      exact ih y hy (by omega)
  rintro ⟨x₀, hx₀⟩; exact hno #(reach x₀) x₀ hx₀ le_rfl

/-- **Hamming-Layer Reduction to 2-Dimensional Subcubes** (Section 3, lines 283–313, comparing
**Theorem 4** `\label{thm:joswig}` and the self-contained proof of **Lemma 5**
`\label{lemma:unique_sink}`):
If an acyclic grid orientation $O$ on a subgrid $S$ has two distinct sinks $c \ne c'$, then $S$
contains a 2-dimensional subcube $Q \le S$ (`Q.gridDim = 2` and `Q.polytopeDim = 2`) on which $O$
has two distinct sinks. -/
theorem exists_two_sinks_subgrid_gridDim_two {r : ℕ} {O : GridOrientation r} {S : Subgrid r}
    (hA : IsAcyclicIn O S) {c c' : Fin r → ℕ}
    (hc : IsSinkIn O S c) (hc' : IsSinkIn O S c') (hne : c ≠ c') :
    ∃ Q ≤ S, Q.gridDim = 2 ∧ Q.polytopeDim = 2 ∧
      ∃ u v, IsSinkIn O Q u ∧ IsSinkIn O Q v ∧ u ≠ v := by
  classical
  have hmain :
      ∀ k : ℕ, ∀ {S : Subgrid r}, IsAcyclicIn O S →
        ∀ {c c' : Fin r → ℕ}, IsSinkIn O S c → IsSinkIn O S c' →
          c ≠ c' → hammingDist c c' = k →
            ∃ Q ≤ S, Q.gridDim = 2 ∧ Q.polytopeDim = 2 ∧
              ∃ u v, IsSinkIn O Q u ∧ IsSinkIn O Q v ∧ u ≠ v := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hA c c' hc hc' hne hdist
      have hk2 : 2 ≤ k := hdist ▸ two_le_hammingDist_of_isSinkIn_of_ne hc hc' hne
      let Qk : Subgrid r := spanSubgrid c c'
      have hQkS : Qk ≤ S := spanSubgrid_le_of_mem_verts hc.1 hc'.1
      have hcQk : c ∈ Qk.verts := left_mem_spanSubgrid_verts c c'
      have hc'Qk : c' ∈ Qk.verts := right_mem_spanSubgrid_verts c c'
      by_cases hk_eq : k = 2
      · refine ⟨Qk, hQkS, ?_, ?_, c, c', hc.of_le hQkS hcQk, hc'.of_le hQkS hc'Qk, hne⟩
        · rw [gridDim_spanSubgrid, hdist, hk_eq]
        · rw [polytopeDim_spanSubgrid, hdist, hk_eq]
      · have hk3 : 3 ≤ k := by omega
        let V₁ : Finset (Fin r → ℕ) := {v ∈ Qk.verts | hammingDist c v = 1}
        let V₂ : Finset (Fin r → ℕ) := {w ∈ Qk.verts | hammingDist c w = 2}
        by_cases hV₁_sink : ∃ v ∈ V₁, IsSinkIn O (spanSubgrid v c') v
        · rcases hV₁_sink with ⟨v, hv, hvsink⟩
          simp only [V₁, Finset.mem_filter] at hv
          let Q' : Subgrid r := spanSubgrid v c'
          have hQ'S : Q' ≤ S := (spanSubgrid_le_of_mem_verts hv.1 hc'Qk).trans hQkS
          have hsum := hammingDist_add_hammingDist_of_mem_spanSubgrid hv.1
          have hdist_vc' : hammingDist v c' = k - 1 := by omega
          have hne_vc' : v ≠ c' := by
            intro hEq; rw [hEq, hammingDist_self] at hdist_vc'; omega
          have hc'_sink : IsSinkIn O Q' c' :=
            hc'.of_le hQ'S (right_mem_spanSubgrid_verts v c')
          rcases ih (k - 1) (by omega) (hA.mono hQ'S) hvsink hc'_sink hne_vc' hdist_vc' with
            ⟨Q, hQQ', hdim, hpdim, u, w, hu, hw, huw⟩
          exact ⟨Q, hQQ'.trans hQ'S, hdim, hpdim, u, w, hu, hw, huw⟩
        · by_cases hV₂_sink : ∃ w ∈ V₂, IsSinkIn O (spanSubgrid c w) w
          · rcases hV₂_sink with ⟨w, hw, hwsink⟩
            simp only [V₂, Finset.mem_filter] at hw
            let Q' : Subgrid r := spanSubgrid c w
            have hQ'S : Q' ≤ S := (spanSubgrid_le_of_mem_verts hcQk hw.1).trans hQkS
            have hne_cw : c ≠ w := by
              intro hEq; have := hw.2; rw [hEq, hammingDist_self] at this; omega
            have hc_sink : IsSinkIn O Q' c :=
              hc.of_le hQ'S (left_mem_spanSubgrid_verts c w)
            refine ⟨Q', hQ'S, ?_, ?_, c, w, hc_sink, hwsink, hne_cw⟩
            · rw [gridDim_spanSubgrid, hw.2]
            · rw [polytopeDim_spanSubgrid, hw.2]
          · exfalso; push Not at hV₁_sink hV₂_sink
            let U : Finset (Fin r → ℕ) := V₁ ∪ V₂
            have hUQk : U ⊆ Qk.verts := by
              intro x hx
              rcases Finset.mem_union.mp hx with hx₁ | hx₂
              · exact (Finset.mem_filter.mp hx₁).1
              · exact (Finset.mem_filter.mp hx₂).1
            have hstep : ∀ x ∈ U, ∃ y ∈ U, O.arc x y := by
              intro x hx
              rcases Finset.mem_union.mp hx with hx₁ | hx₂
              · have hx_filt := Finset.mem_filter.mp hx₁
                rcases exists_arc_add_one_of_not_isSinkIn_spanSubgrid_right
                    hx_filt.1 (hV₁_sink x hx₁) with ⟨y, hyQk, hydist, harc⟩
                refine ⟨y, Finset.mem_union_right V₁ (Finset.mem_filter.mpr ⟨hyQk, ?_⟩), harc⟩
                omega
              · have hx_filt := Finset.mem_filter.mp hx₂
                rcases exists_arc_sub_one_of_not_isSinkIn_spanSubgrid_left
                    hx_filt.1 (hV₂_sink x hx₂) with ⟨y, hyQk, hydist, harc⟩
                refine ⟨y, Finset.mem_union_left V₂ (Finset.mem_filter.mpr ⟨hyQk, ?_⟩), harc⟩
                omega
            have hUnonempty : U.Nonempty := by
              have hdiff_pos : 0 < #(diffCoords c c') := by
                rw [← hammingDist, hdist]; omega
              rcases Finset.card_pos.mp hdiff_pos with ⟨i₀, hi₀⟩
              let v₀ : Fin r → ℕ := Function.update c i₀ (c' i₀)
              have hv₀Qk : v₀ ∈ Qk.verts := by
                rw [mem_spanSubgrid_verts]; intro j
                obtain rfl | hji := eq_or_ne j i₀
                · simp [v₀]
                · simp [v₀, hji]
              have hdiff_v₀ : diffCoords c v₀ = {i₀} := by
                ext j; simp only [mem_diffCoords, Finset.mem_singleton, v₀]
                obtain rfl | hji := eq_or_ne j i₀
                · simp [mem_diffCoords.mp hi₀]
                · simp [hji]
              have hdist_v₀ : hammingDist c v₀ = 1 := by
                rw [hammingDist, hdiff_v₀, Finset.card_singleton]
              exact ⟨v₀, Finset.mem_union_left V₂ (Finset.mem_filter.mpr ⟨hv₀Qk, hdist_v₀⟩)⟩
            exact not_nonempty_of_isAcyclicIn_of_forall_exists_arc
              (hA.mono hQkS) hUQk hstep hUnonempty
  exact hmain (hammingDist c c') hA hc hc' hne rfl

/-- **Lemma 5** (`\label{lemma:unique_sink}`, Section 3, lines 289–291):
For any block signotope $B$, the orientation induced by $\mathcal{O}_\chi$ on any subgrid
$S \le B.\mathrm{toSubgrid}$ contains at most one sink. -/
theorem BlockSignotope.unique_sink_inducedOrientation {r : ℕ} (B : BlockSignotope r)
    {S : Subgrid r} (hS : S ≤ B.toSubgrid) {c c' : Fin r → ℕ}
    (hc : IsSinkIn B.inducedOrientation S c)
    (hc' : IsSinkIn B.inducedOrientation S c') : c = c' := by
  by_contra hne
  rcases exists_two_sinks_subgrid_gridDim_two
      (B.isAcyclicIn_inducedOrientation_of_le hS) hc hc' hne with
    ⟨Q, hQS, hdim, _, u, v, hu, hv, huv⟩
  exact huv (B.unique_sink_of_gridDim_le_two (hQS.trans hS) (le_of_eq hdim) hu hv)

/-! ### 7. Theorem 3: Block signotopes induce unique sink orientations -/

/-- **Theorem 3** (`\label{thm:block_signotopes_uso}`, Section 3, lines 206–208 & 315–317):
For every block signotope $B$ of rank $r + 1$ with block partition
$[n] = C_1 \dot{\cup} \cdots \dot{\cup} C_r$, the induced grid orientation $\mathcal{O}_\chi$ is a
unique sink orientation on $B.\mathrm{toSubgrid}$. -/
theorem BlockSignotope.isUSO_inducedOrientation {r : ℕ} (B : BlockSignotope r) :
    IsUSO B.inducedOrientation B.toSubgrid :=
  isUSO_of_isAcyclicIn_of_subsingleton_sink B.isAcyclicIn_inducedOrientation
    fun _ hS _ _ hu hv ↦ B.unique_sink_inducedOrientation hS hu hv

/-- For every block signotope $B$ and every subgrid $S \le B.\mathrm{toSubgrid}$, the induced grid
orientation $\mathcal{O}_\chi$ is a unique sink orientation on $S$. -/
theorem BlockSignotope.isUSO_inducedOrientation_of_le {r : ℕ} (B : BlockSignotope r)
    {S : Subgrid r} (hS : S ≤ B.toSubgrid) :
    IsUSO B.inducedOrientation S :=
  B.isUSO_inducedOrientation.mono hS

/-! ### 8. Refined index of a block signotope and Corollary 1 -/

/-- The index in block $i$ of a vertex $v = (c_1, \ldots, c_r)$ with respect to a block signotope
$B$ (Section 3, lines 319–322):
$\mathrm{rf}_i(v) = \#\{c \in C_i : c > v_i \wedge \chi(\{c\} \cup \mathrm{vertexSet}(v)) = +\}
+ \#\{c \in C_i : c < v_i \wedge \chi(\{c\} \cup \mathrm{vertexSet}(v)) = -\}$. -/
def BlockSignotope.rfBlock {r : ℕ} (B : BlockSignotope r) (v : Fin r → ℕ) (i : Fin r) : ℕ :=
  #{c ∈ B.blocks i | v i < c ∧ B.chi (insert c (vertexSet v)) = true} +
    #{c ∈ B.blocks i | c < v i ∧ B.chi (insert c (vertexSet v)) = false}

theorem BlockSignotope.rfBlock_def {r : ℕ} (B : BlockSignotope r) (v : Fin r → ℕ) (i : Fin r) :
    B.rfBlock v i =
      #{c ∈ B.blocks i | v i < c ∧ B.chi (insert c (vertexSet v)) = true} +
        #{c ∈ B.blocks i | c < v i ∧ B.chi (insert c (vertexSet v)) = false} := rfl

/-- The refined index $\mathrm{rf}_\chi(v) = (\mathrm{rf}_1(v), \ldots, \mathrm{rf}_r(v))$ of a
block signotope $B$ (Section 3, line 323). -/
def BlockSignotope.rfSignotope {r : ℕ} (B : BlockSignotope r) (v : Fin r → ℕ) : Fin r → ℕ :=
  fun i ↦ B.rfBlock v i

theorem BlockSignotope.rfSignotope_def {r : ℕ} (B : BlockSignotope r) (v : Fin r → ℕ) :
    B.rfSignotope v = fun i ↦ B.rfBlock v i := rfl

@[simp, grind =]
theorem BlockSignotope.rfSignotope_apply {r : ℕ} (B : BlockSignotope r)
    (v : Fin r → ℕ) (i : Fin r) :
    B.rfSignotope v i = B.rfBlock v i := rfl

/-- The index in block $i$ of $B$ coincides with the out-degree `rfCoord` of vertex $v$ in the
$i$-th dimension in $\mathcal{O}_\chi$ (Section 3, lines 323–324). -/
@[simp]
theorem BlockSignotope.rfBlock_eq_rfCoord {r : ℕ} (B : BlockSignotope r)
    (v : Fin r → ℕ) (i : Fin r) :
    B.rfBlock v i = rfCoord B.inducedOrientation B.toSubgrid v i := by
  classical
  rw [rfCoord_def, BlockSignotope.rfBlock_def, BlockSignotope.toSubgrid_blocks]
  have hdisj :
      Disjoint
        {c ∈ B.blocks i | v i < c ∧ B.chi (insert c (vertexSet v)) = true}
        {c ∈ B.blocks i | c < v i ∧ B.chi (insert c (vertexSet v)) = false} := by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    simp only [Finset.mem_filter] at hc₁ hc₂
    exact lt_asymm hc₁.2.1 hc₂.2.1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext c
  simp only [Finset.mem_union, Finset.mem_filter]
  by_cases hcv : c = v i
  · subst hcv
    simp
  · have hadj : AdjInDim i v (Function.update v i c) := adjInDim_update_right (Ne.symm hcv)
    rw [BlockSignotope.inducedOrientation_def, hadj.inducedOrientation_arc_iff_insert_right]
    simp only [Function.update_self]
    tauto

/-- The refined index $\mathrm{rf}_\chi$ of a block signotope $B$ coincides with the refined index
$\mathrm{rf}_{\mathcal{O}_\chi}$ of its induced grid orientation (Section 3, line 324). -/
@[simp]
theorem BlockSignotope.rfSignotope_eq_rf {r : ℕ} (B : BlockSignotope r) (v : Fin r → ℕ) :
    B.rfSignotope v = rf B.inducedOrientation B.toSubgrid v :=
  funext fun i ↦ B.rfBlock_eq_rfCoord v i

/-- **Corollary 1** (`\label{cor:refined_index_is_bijection}`, Section 3, lines 328–333):
For any block signotope $B$ of rank $r + 1$ with block partition
$[n] = C_1 \dot{\cup} \cdots \dot{\cup} C_r$, the refined index $\mathrm{rf}_\chi$ is a bijection
from $C_1 \times \cdots \times C_r$ onto
$\{0, \ldots, |C_1| - 1\} \times \cdots \times \{0, \ldots, |C_r| - 1\}$. -/
theorem BlockSignotope.bijOn_rfSignotope {r : ℕ} (B : BlockSignotope r) :
    Set.BijOn B.rfSignotope
      (B.toSubgrid.verts : Set (Fin r → ℕ))
      (rfTarget B.toSubgrid : Set (Fin r → ℕ)) := by
  have hEq : B.rfSignotope = rf B.inducedOrientation B.toSubgrid :=
    funext B.rfSignotope_eq_rf
  rw [hEq]
  exact B.isUSO_inducedOrientation.bijOn_rf le_rfl

/-- Concrete instantiation of Theorem 3 on the example block partition
$(\{1, 2\}, \{3, 4, 5\}, \{6, 7\})$ of $[7]$ from Section 3, line 202. -/
theorem isUSO_constBlockSignotope_exampleBlockPartition (b : Bool) :
    IsUSO (constBlockSignotope exampleBlockPartition b).inducedOrientation
      exampleBlockPartition.toSubgrid :=
  (constBlockSignotope exampleBlockPartition b).isUSO_inducedOrientation


end Papers.arxiv_2604_04097
