module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiongxin Yang, "$0/1$-Polytopes with
   Exponentially Small Edge Expansion", arXiv:2608.01870, https://arxiv.org/abs/2608.01870.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01870.CayleySum

import Mathlib.Tactic.FinCases

/-!
# Base Two-Dimensional Blocks `C`, `D`, `Q`, `Δ`, and Compatibility Relation `R`

This module defines and analyzes the two-dimensional building blocks from Section 3 of Xiongxin
Yang, *$0/1$-Polytopes with Exponentially Small Edge Expansion* (`arXiv:2608.01870`), formalized in
standard Lean axioms:

1. **Boolean vertex sets `C` and `D` and their convex hulls `Q` and `Δ`**:
   `squareVertsC = {00, 10, 01, 11}`, `simplexVertsD = {00, 10, 01}`, `unitSquareQ = conv(C)`,
   and `stdSimplexDelta = conv(D)` in `Fin 2 → ℝ`, with their vertex sets, affine dimensions,
   and `1`-skeleton edge characterizations (`isEdge_unitSquareQ_iff`,
   `isEdge_stdSimplexDelta_iff`).
2. **One-block compatibility relation `R` (`lem:block`)**: characterization of `(c, d) ∈ C × D`
   uniquely selected by a common linear objective `w ∈ ℝ²` (`lemma_block`), preservation of the
   zero state (`compatRelR_eq_vec00_iff`), cardinality `|R| = 5`, and common-partner lemmas used
   to establish connectivity of cross-layer components.

## Main declarations

- `Papers.arxiv_2608_01870.vec00`, `Papers.arxiv_2608_01870.vec10`,
  `Papers.arxiv_2608_01870.vec01`, `Papers.arxiv_2608_01870.vec11`.
- `Papers.arxiv_2608_01870.squareVertsC`, `Papers.arxiv_2608_01870.simplexVertsD`,
  `Papers.arxiv_2608_01870.unitSquareQ`, `Papers.arxiv_2608_01870.stdSimplexDelta`.
- `Papers.arxiv_2608_01870.squareAdj`, `Papers.arxiv_2608_01870.simplexAdj`,
  `Papers.arxiv_2608_01870.isEdge_unitSquareQ_iff`,
  `Papers.arxiv_2608_01870.isEdge_stdSimplexDelta_iff`.
- `Papers.arxiv_2608_01870.compatRelR`, `Papers.arxiv_2608_01870.lemma_block`,
  `Papers.arxiv_2608_01870.compatRelR_eq_vec00_iff`.

## Source correspondence

In `main.tex` (`arXiv:2608.01870`):
- Section 3 (lines 360–363): `squareVertsC` (`C`), `simplexVertsD` (`D`), `unitSquareQ` (`Q`),
  and `stdSimplexDelta` (`Δ`).
- Section 3,  (lines 413–437): `compatRelR` (`R`) and `lemma_block`.
- Section 3, Summary of construction &  (lines 615–654): degree-2
  property of `Q` and `Δ`, `|R| = 5`, zero-state preservation (`compatRelR_eq_vec00_iff`), and
  common-partner lemmas (`exists_common_partner_C`, `exists_common_partner_D`).

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset Function
open scoped BigOperators

namespace Papers.arxiv_2608_01870

section BaseBlocks

/-- The origin `00 ∈ ℝ²`. -/
def vec00 : Fin 2 → ℝ := fun _ ↦ 0

/-- The first standard basis vector `10 ∈ ℝ²`. -/
def vec10 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0

/-- The second standard basis vector `01 ∈ ℝ²`. -/
def vec01 : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0

/-- The all-ones vector `11 ∈ ℝ²`. -/
def vec11 : Fin 2 → ℝ := fun _ ↦ 1

@[simp] theorem vec00_apply (i : Fin 2) : vec00 i = 0 := rfl
@[simp] theorem vec10_zero : vec10 0 = 1 := rfl
@[simp] theorem vec10_one : vec10 1 = 0 := rfl
@[simp] theorem vec01_zero : vec01 0 = 0 := rfl
@[simp] theorem vec01_one : vec01 1 = 1 := rfl
@[simp] theorem vec11_apply (i : Fin 2) : vec11 i = 1 := rfl

theorem vec00_ne_vec10 : vec00 ≠ vec10 := fun h ↦ by have := congrFun h 0; norm_num at this
theorem vec00_ne_vec01 : vec00 ≠ vec01 := fun h ↦ by have := congrFun h 1; norm_num at this
theorem vec00_ne_vec11 : vec00 ≠ vec11 := fun h ↦ by have := congrFun h 0; norm_num at this
theorem vec10_ne_vec01 : vec10 ≠ vec01 := fun h ↦ by have := congrFun h 0; norm_num at this
theorem vec10_ne_vec11 : vec10 ≠ vec11 := fun h ↦ by have := congrFun h 1; norm_num at this
theorem vec01_ne_vec11 : vec01 ≠ vec11 := fun h ↦ by have := congrFun h 0; norm_num at this

theorem dotProduct_vec00 (w : Fin 2 → ℝ) : w ⬝ᵥ vec00 = 0 := by
  simp [dotProduct]

theorem dotProduct_vec10 (w : Fin 2 → ℝ) : w ⬝ᵥ vec10 = w 0 := by
  simp [dotProduct, Fin.sum_univ_two]

theorem dotProduct_vec01 (w : Fin 2 → ℝ) : w ⬝ᵥ vec01 = w 1 := by
  simp [dotProduct, Fin.sum_univ_two]

theorem dotProduct_vec11 (w : Fin 2 → ℝ) : w ⬝ᵥ vec11 = w 0 + w 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- The vertex set `C = {00, 10, 01, 11} ⊆ ℝ²` of the unit square. -/
def squareVertsC : Set (Fin 2 → ℝ) := {vec00, vec10, vec01, vec11}

/-- Definitional expansion of `squareVertsC`. -/
theorem squareVertsC_def : squareVertsC = {vec00, vec10, vec01, vec11} := rfl

/-- Membership characterization for `squareVertsC`. -/
@[simp, grind =]
theorem mem_squareVertsC_iff {x : Fin 2 → ℝ} :
    x ∈ squareVertsC ↔ x = vec00 ∨ x = vec10 ∨ x = vec01 ∨ x = vec11 := by
  simp [squareVertsC]

/-- The vertex set `D = {00, 10, 01} ⊆ ℝ²` of the standard `2`-simplex. -/
def simplexVertsD : Set (Fin 2 → ℝ) := {vec00, vec10, vec01}

/-- Definitional expansion of `simplexVertsD`. -/
theorem simplexVertsD_def : simplexVertsD = {vec00, vec10, vec01} := rfl

/-- Membership characterization for `simplexVertsD`. -/
@[simp, grind =]
theorem mem_simplexVertsD_iff {x : Fin 2 → ℝ} :
    x ∈ simplexVertsD ↔ x = vec00 ∨ x = vec10 ∨ x = vec01 := by
  simp [simplexVertsD]

/-- The unit square `Q = conv(C) ⊆ ℝ²`. -/
def unitSquareQ : Set (Fin 2 → ℝ) := convexHull ℝ squareVertsC

/-- Definitional expansion of `unitSquareQ`. -/
theorem unitSquareQ_def : unitSquareQ = convexHull ℝ squareVertsC := rfl

/-- The standard `2`-simplex `Δ = conv(D) ⊆ ℝ²`. -/
def stdSimplexDelta : Set (Fin 2 → ℝ) := convexHull ℝ simplexVertsD

/-- Definitional expansion of `stdSimplexDelta`. -/
theorem stdSimplexDelta_def : stdSimplexDelta = convexHull ℝ simplexVertsD := rfl

/-- `C` coincides with the `2`-dimensional Boolean hypercube `{0, 1}²`. -/
theorem squareVertsC_eq_booleanCube : squareVertsC = booleanCube (Fin 2) := by
  ext x
  simp only [mem_squareVertsC_iff, mem_booleanCube_iff, Fin.forall_fin_two]
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> simp
  · rintro ⟨h0 | h0, h1 | h1⟩
    · left; ext i; fin_cases i <;> assumption
    · right; right; left; ext i; fin_cases i <;> assumption
    · right; left; ext i; fin_cases i <;> assumption
    · right; right; right; ext i; fin_cases i <;> assumption

theorem simplexVertsD_subset_squareVertsC : simplexVertsD ⊆ squareVertsC := by
  intro x hx
  rcases mem_simplexVertsD_iff.mp hx with rfl | rfl | rfl <;> simp

theorem simplexVertsD_subset_booleanCube : simplexVertsD ⊆ booleanCube (Fin 2) :=
  squareVertsC_eq_booleanCube ▸ simplexVertsD_subset_squareVertsC

theorem finite_squareVertsC : squareVertsC.Finite := by
  rw [squareVertsC_eq_booleanCube]
  exact finite_booleanCube (Fin 2)

theorem nonempty_squareVertsC : squareVertsC.Nonempty := ⟨vec00, by simp⟩

theorem finite_simplexVertsD : simplexVertsD.Finite :=
  finite_squareVertsC.subset simplexVertsD_subset_squareVertsC

theorem nonempty_simplexVertsD : simplexVertsD.Nonempty := ⟨vec00, by simp⟩

theorem isZeroOnePolytope_unitSquareQ : IsZeroOnePolytope unitSquareQ :=
  ⟨squareVertsC, nonempty_squareVertsC, squareVertsC_eq_booleanCube.subset, rfl⟩

theorem isZeroOnePolytope_stdSimplexDelta : IsZeroOnePolytope stdSimplexDelta :=
  ⟨simplexVertsD, nonempty_simplexVertsD, simplexVertsD_subset_booleanCube, rfl⟩

theorem isPolytope_unitSquareQ : Convex.IsPolytope unitSquareQ :=
  isZeroOnePolytope_unitSquareQ.isPolytope

theorem isPolytope_stdSimplexDelta : Convex.IsPolytope stdSimplexDelta :=
  isZeroOnePolytope_stdSimplexDelta.isPolytope

@[simp]
theorem vertexSet_unitSquareQ : vertexSet unitSquareQ = squareVertsC :=
  vertexSet_convexHull_of_subset_booleanCube nonempty_squareVertsC
    squareVertsC_eq_booleanCube.subset

@[simp]
theorem vertexSet_stdSimplexDelta : vertexSet stdSimplexDelta = simplexVertsD :=
  vertexSet_convexHull_of_subset_booleanCube nonempty_simplexVertsD
    simplexVertsD_subset_booleanCube

private lemma affineDim_eq_two_of_contains_basis {S : Set (Fin 2 → ℝ)}
    (h00 : vec00 ∈ S) (h10 : vec10 ∈ S) (h01 : vec01 ∈ S) :
    Convex.affineDim S = 2 := by
  have hle : Convex.affineDim S ≤ 2 := by
    rw [Convex.affineDim_def]
    calc Module.finrank ℝ (vectorSpan ℝ S)
        ≤ Module.finrank ℝ (Fin 2 → ℝ) := Submodule.finrank_le _
      _ = 2 := by simp
  have hge : 2 ≤ Convex.affineDim S := by
    rw [Convex.affineDim_def]
    let b : Fin 2 → vectorSpan ℝ S := fun i ↦
      if i = 0 then ⟨vec10 -ᵥ vec00, vsub_mem_vectorSpan ℝ h10 h00⟩
      else ⟨vec01 -ᵥ vec00, vsub_mem_vectorSpan ℝ h01 h00⟩
    have hli : LinearIndependent ℝ b := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hval := congrArg Subtype.val hg
      simp only [Fin.sum_univ_two, b, ↓reduceIte,
        Fin.one_eq_zero_iff, vsub_eq_sub, ZeroMemClass.coe_zero] at hval
      intro i
      fin_cases i
      · have := congrFun hval 0; simpa using this
      · have := congrFun hval 1; simpa using this
    simpa using hli.fintype_card_le_finrank
  omega

theorem affineDim_unitSquareQ : Convex.affineDim unitSquareQ = 2 :=
  affineDim_eq_two_of_contains_basis
    (subset_convexHull ℝ _ (by simp))
    (subset_convexHull ℝ _ (by simp))
    (subset_convexHull ℝ _ (by simp))

theorem affineDim_stdSimplexDelta : Convex.affineDim stdSimplexDelta = 2 :=
  affineDim_eq_two_of_contains_basis
    (subset_convexHull ℝ _ (by simp))
    (subset_convexHull ℝ _ (by simp))
    (subset_convexHull ℝ _ (by simp))

/-- Combinatorial adjacency on vertices of `Q`: distinct vertices agreeing in one coordinate. -/
def squareAdj (u v : Fin 2 → ℝ) : Prop :=
  u ≠ v ∧ (u 0 = v 0 ∨ u 1 = v 1)

/-- Definitional expansion of `squareAdj`. -/
theorem squareAdj_def (u v : Fin 2 → ℝ) :
    squareAdj u v = (u ≠ v ∧ (u 0 = v 0 ∨ u 1 = v 1)) := rfl

/-- Combinatorial adjacency on vertices of `Δ`: any two distinct vertices of `Δ`. -/
def simplexAdj (u v : Fin 2 → ℝ) : Prop :=
  u ≠ v

/-- Definitional expansion of `simplexAdj`. -/
theorem simplexAdj_def (u v : Fin 2 → ℝ) : simplexAdj u v = (u ≠ v) := rfl

private lemma exposedFace_square_of_pair (c : Fin 2 → ℝ) {u v : Fin 2 → ℝ} (huv : u ≠ v)
    (heq : exposedFace c squareVertsC = {u, v}) :
    Convex.IsEdge unitSquareQ (segment ℝ u v) := by
  rw [isEdge_segment_iff_exists_exposedFace huv]
  refine ⟨c, ?_⟩
  rw [unitSquareQ_def, exposedFace_convexHull finite_squareVertsC nonempty_squareVertsC c, heq,
    convexHull_pair]

private lemma exposedFace_simplex_of_pair (c : Fin 2 → ℝ) {u v : Fin 2 → ℝ} (huv : u ≠ v)
    (heq : exposedFace c simplexVertsD = {u, v}) :
    Convex.IsEdge stdSimplexDelta (segment ℝ u v) := by
  rw [isEdge_segment_iff_exists_exposedFace huv]
  refine ⟨c, ?_⟩
  rw [stdSimplexDelta_def,
    exposedFace_convexHull finite_simplexVertsD nonempty_simplexVertsD c, heq, convexHull_pair]

/-- Edge characterization for the unit square `Q`: two vertices `u, v ∈ C` form an edge of `Q` if
and only if `u ≠ v` and they share at least one coordinate. -/
theorem isEdge_unitSquareQ_iff {u v : Fin 2 → ℝ} (hu : u ∈ squareVertsC) (hv : v ∈ squareVertsC) :
    Convex.IsEdge unitSquareQ (segment ℝ u v) ↔ squareAdj u v := by
  constructor
  · intro hedge
    have huv : u ≠ v := by
      rintro rfl
      rw [Convex.isEdge_iff, Convex.isKFace_iff] at hedge
      have h0 : Convex.affineDim (segment ℝ u u) = 0 := by
        rw [segment_same]
        exact Convex.affineDim_singleton u
      omega
    refine ⟨huv, ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨c, hc⟩ := (isEdge_segment_iff_exists_exposedFace huv).mp hedge
    have hdiag : (u = vec00 ∧ v = vec11) ∨ (u = vec11 ∧ v = vec00) ∨
        (u = vec10 ∧ v = vec01) ∨ (u = vec01 ∧ v = vec10) := by
      rcases mem_squareVertsC_iff.mp hu with rfl | rfl | rfl | rfl <;>
        rcases mem_squareVertsC_iff.mp hv with rfl | rfl | rfl | rfl <;>
        simp_all [vec00, vec10, vec01, vec11]
    have hu_exp : u ∈ exposedFace c unitSquareQ := hc.symm ▸ left_mem_segment ℝ u v
    have hv_exp : v ∈ exposedFace c unitSquareQ := hc.symm ▸ right_mem_segment ℝ u v
    have h10_mem : vec10 ∈ unitSquareQ := subset_convexHull ℝ _ (by simp)
    have h01_mem : vec01 ∈ unitSquareQ := subset_convexHull ℝ _ (by simp)
    have h00_mem : vec00 ∈ unitSquareQ := subset_convexHull ℝ _ (by simp)
    have h11_mem : vec11 ∈ unitSquareQ := subset_convexHull ℝ _ (by simp)
    rcases hdiag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hle1 := hu_exp.2 vec10 h10_mem
      have hle2 := hv_exp.2 vec01 h01_mem
      simp only [dotProduct_vec00, dotProduct_vec11, dotProduct_vec10, dotProduct_vec01]
        at hle1 hle2
      have h10_exp : vec10 ∈ exposedFace c unitSquareQ := ⟨h10_mem, fun z hz ↦ by
        have := hu_exp.2 z hz; simp only [dotProduct_vec00] at this
        simp only [dotProduct_vec10]; linarith⟩
      rw [hc] at h10_exp
      obtain ⟨a, b, -, -, hab, hcomb⟩ := h10_exp
      have h0 := congrFun hcomb 0
      have h1 := congrFun hcomb 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec00_apply, mul_zero, zero_add,
        vec11_apply, mul_one, vec10_zero, vec10_one] at h0 h1
      linarith
    · have hle1 := hv_exp.2 vec10 h10_mem
      have hle2 := hu_exp.2 vec01 h01_mem
      simp only [dotProduct_vec00, dotProduct_vec11, dotProduct_vec10, dotProduct_vec01]
        at hle1 hle2
      have h10_exp : vec10 ∈ exposedFace c unitSquareQ := ⟨h10_mem, fun z hz ↦ by
        have := hv_exp.2 z hz; simp only [dotProduct_vec00] at this
        simp only [dotProduct_vec10]; linarith⟩
      rw [hc] at h10_exp
      obtain ⟨a, b, -, -, hab, hcomb⟩ := h10_exp
      have h0 := congrFun hcomb 0
      have h1 := congrFun hcomb 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec00_apply, mul_zero, add_zero,
        vec11_apply, mul_one, vec10_zero, vec10_one] at h0 h1
      linarith
    · have hle1 := hu_exp.2 vec00 h00_mem
      have hle2 := hv_exp.2 vec11 h11_mem
      simp only [dotProduct_vec00, dotProduct_vec11, dotProduct_vec10, dotProduct_vec01]
        at hle1 hle2
      have h00_exp : vec00 ∈ exposedFace c unitSquareQ := ⟨h00_mem, fun z hz ↦ by
        have := hu_exp.2 z hz; simp only [dotProduct_vec10] at this
        simp only [dotProduct_vec00]; linarith⟩
      rw [hc] at h00_exp
      obtain ⟨a, b, -, -, hab, hcomb⟩ := h00_exp
      have h0 := congrFun hcomb 0
      have h1 := congrFun hcomb 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec10_zero, vec10_one, vec01_zero,
        vec01_one, mul_one, mul_zero, add_zero, zero_add, vec00_apply] at h0 h1
      linarith
    · have hle1 := hv_exp.2 vec00 h00_mem
      have hle2 := hu_exp.2 vec11 h11_mem
      simp only [dotProduct_vec00, dotProduct_vec11, dotProduct_vec10, dotProduct_vec01]
        at hle1 hle2
      have h00_exp : vec00 ∈ exposedFace c unitSquareQ := ⟨h00_mem, fun z hz ↦ by
        have := hv_exp.2 z hz; simp only [dotProduct_vec10] at this
        simp only [dotProduct_vec00]; linarith⟩
      rw [hc] at h00_exp
      obtain ⟨a, b, -, -, hab, hcomb⟩ := h00_exp
      have h0 := congrFun hcomb 0
      have h1 := congrFun hcomb 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec10_zero, vec10_one, vec01_zero,
        vec01_one, mul_one, mul_zero, add_zero, zero_add, vec00_apply] at h0 h1
      linarith
  · rintro ⟨huv, hcoord⟩
    have hedge_00_10 : Convex.IsEdge unitSquareQ (segment ℝ vec00 vec10) := by
      refine exposedFace_square_of_pair (fun i ↦ if i = 1 then -1 else 0) vec00_ne_vec10 ?_
      ext x
      simp only [mem_exposedFace_iff, mem_squareVertsC_iff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hmax⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · have := hmax vec00 (Or.inl rfl); simp [dotProduct] at this; norm_num at this
        · have := hmax vec00 (Or.inl rfl); simp [dotProduct] at this; norm_num at this
      · rintro (rfl | rfl)
        · refine ⟨Or.inl rfl, ?_⟩
          rintro _ (rfl | rfl | rfl | rfl) <;> simp [dotProduct]
        · refine ⟨Or.inr (Or.inl rfl), ?_⟩
          rintro _ (rfl | rfl | rfl | rfl) <;> simp [dotProduct]
    have hedge_00_01 : Convex.IsEdge unitSquareQ (segment ℝ vec00 vec01) := by
      refine exposedFace_square_of_pair (fun i ↦ if i = 0 then -1 else 0) vec00_ne_vec01 ?_
      ext x
      simp only [mem_exposedFace_iff, mem_squareVertsC_iff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hmax⟩
        · exact Or.inl rfl
        · have := hmax vec00 (Or.inl rfl); simp [dotProduct] at this; norm_num at this
        · exact Or.inr rfl
        · have := hmax vec00 (Or.inl rfl); simp [dotProduct] at this; norm_num at this
      · rintro (rfl | rfl)
        · refine ⟨Or.inl rfl, ?_⟩
          rintro _ (rfl | rfl | rfl | rfl) <;> simp [dotProduct]
        · refine ⟨Or.inr (Or.inr (Or.inl rfl)), ?_⟩
          rintro _ (rfl | rfl | rfl | rfl) <;> simp [dotProduct]
    have hedge_10_11 : Convex.IsEdge unitSquareQ (segment ℝ vec10 vec11) := by
      refine exposedFace_square_of_pair (fun i ↦ if i = 0 then 1 else 0) vec10_ne_vec11 ?_
      ext x
      simp only [mem_exposedFace_iff, mem_squareVertsC_iff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hmax⟩
        · have := hmax vec10 (Or.inr (Or.inl rfl)); simp [dotProduct] at this; norm_num at this
        · exact Or.inl rfl
        · have := hmax vec10 (Or.inr (Or.inl rfl)); simp [dotProduct] at this; norm_num at this
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · refine ⟨Or.inr (Or.inl rfl), ?_⟩
          rintro _ (rfl | rfl | rfl | rfl) <;> simp [dotProduct]
        · refine ⟨Or.inr (Or.inr (Or.inr rfl)), ?_⟩
          rintro _ (rfl | rfl | rfl | rfl) <;> simp [dotProduct]
    have hedge_01_11 : Convex.IsEdge unitSquareQ (segment ℝ vec01 vec11) := by
      refine exposedFace_square_of_pair (fun i ↦ if i = 1 then 1 else 0) vec01_ne_vec11 ?_
      ext x
      simp only [mem_exposedFace_iff, mem_squareVertsC_iff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hmax⟩
        · have := hmax vec01 (Or.inr (Or.inr (Or.inl rfl)))
          simp [dotProduct] at this; norm_num at this
        · have := hmax vec01 (Or.inr (Or.inr (Or.inl rfl)))
          simp [dotProduct] at this; norm_num at this
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · refine ⟨Or.inr (Or.inr (Or.inl rfl)), ?_⟩
          rintro _ (rfl | rfl | rfl | rfl) <;> simp [dotProduct]
        · refine ⟨Or.inr (Or.inr (Or.inr rfl)), ?_⟩
          rintro _ (rfl | rfl | rfl | rfl) <;> simp [dotProduct]
    rcases mem_squareVertsC_iff.mp hu with rfl | rfl | rfl | rfl <;>
      rcases mem_squareVertsC_iff.mp hv with rfl | rfl | rfl | rfl
    · exact False.elim (huv rfl)
    · exact hedge_00_10
    · exact hedge_00_01
    · exfalso; rcases hcoord with h | h <;> norm_num at h
    · rw [segment_symm]; exact hedge_00_10
    · exact False.elim (huv rfl)
    · exfalso; rcases hcoord with h | h <;> norm_num at h
    · exact hedge_10_11
    · rw [segment_symm]; exact hedge_00_01
    · exfalso; rcases hcoord with h | h <;> norm_num at h
    · exact False.elim (huv rfl)
    · exact hedge_01_11
    · exfalso; rcases hcoord with h | h <;> norm_num at h
    · rw [segment_symm]; exact hedge_10_11
    · rw [segment_symm]; exact hedge_01_11
    · exact False.elim (huv rfl)

/-- Edge characterization for the standard `2`-simplex `Δ`: any two distinct vertices `u, v ∈ D`
form an edge of `Δ`. -/
theorem isEdge_stdSimplexDelta_iff {u v : Fin 2 → ℝ} (hu : u ∈ simplexVertsD)
    (hv : v ∈ simplexVertsD) :
    Convex.IsEdge stdSimplexDelta (segment ℝ u v) ↔ simplexAdj u v := by
  constructor
  · intro hedge huv
    subst huv
    rw [Convex.isEdge_iff, Convex.isKFace_iff] at hedge
    have h0 : Convex.affineDim (segment ℝ u u) = 0 := by
      rw [segment_same]
      exact Convex.affineDim_singleton u
    omega
  · intro huv
    have hedge_00_10 : Convex.IsEdge stdSimplexDelta (segment ℝ vec00 vec10) := by
      refine exposedFace_simplex_of_pair (fun i ↦ if i = 1 then -1 else 0) vec00_ne_vec10 ?_
      ext x
      simp only [mem_exposedFace_iff, mem_simplexVertsD_iff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hmax⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · have := hmax vec00 (Or.inl rfl); simp [dotProduct] at this; norm_num at this
      · rintro (rfl | rfl)
        · refine ⟨Or.inl rfl, ?_⟩
          rintro _ (rfl | rfl | rfl) <;> simp [dotProduct]
        · refine ⟨Or.inr (Or.inl rfl), ?_⟩
          rintro _ (rfl | rfl | rfl) <;> simp [dotProduct]
    have hedge_00_01 : Convex.IsEdge stdSimplexDelta (segment ℝ vec00 vec01) := by
      refine exposedFace_simplex_of_pair (fun i ↦ if i = 0 then -1 else 0) vec00_ne_vec01 ?_
      ext x
      simp only [mem_exposedFace_iff, mem_simplexVertsD_iff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hmax⟩
        · exact Or.inl rfl
        · have := hmax vec00 (Or.inl rfl); simp [dotProduct] at this; norm_num at this
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · refine ⟨Or.inl rfl, ?_⟩
          rintro _ (rfl | rfl | rfl) <;> simp [dotProduct]
        · refine ⟨Or.inr (Or.inr rfl), ?_⟩
          rintro _ (rfl | rfl | rfl) <;> simp [dotProduct]
    have hedge_10_01 : Convex.IsEdge stdSimplexDelta (segment ℝ vec10 vec01) := by
      refine exposedFace_simplex_of_pair vec11 vec10_ne_vec01 ?_
      ext x
      simp only [mem_exposedFace_iff, mem_simplexVertsD_iff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hmax⟩
        · have := hmax vec10 (Or.inr (Or.inl rfl))
          simp [dotProduct, Fin.sum_univ_two] at this; norm_num at this
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · refine ⟨Or.inr (Or.inl rfl), ?_⟩
          rintro _ (rfl | rfl | rfl) <;> simp [dotProduct, Fin.sum_univ_two]
        · refine ⟨Or.inr (Or.inr rfl), ?_⟩
          rintro _ (rfl | rfl | rfl) <;> simp [dotProduct, Fin.sum_univ_two]
    rcases mem_simplexVertsD_iff.mp hu with rfl | rfl | rfl <;>
      rcases mem_simplexVertsD_iff.mp hv with rfl | rfl | rfl
    · exact False.elim (huv rfl)
    · exact hedge_00_10
    · exact hedge_00_01
    · rw [segment_symm]; exact hedge_00_10
    · exact False.elim (huv rfl)
    · exact hedge_10_01
    · rw [segment_symm]; exact hedge_00_01
    · rw [segment_symm]; exact hedge_10_01
    · exact False.elim (huv rfl)

/-- Finite set version of `C = {00, 10, 01, 11}`. -/
noncomputable def finsetC : Finset (Fin 2 → ℝ) := by
  classical exact {vec00, vec10, vec01, vec11}

/-- Finite set version of `D = {00, 10, 01}`. -/
noncomputable def finsetD : Finset (Fin 2 → ℝ) := by
  classical exact {vec00, vec10, vec01}

@[simp]
theorem coe_finsetC : (finsetC : Set (Fin 2 → ℝ)) = squareVertsC := by
  classical
  simp [finsetC, squareVertsC]

@[simp]
theorem coe_finsetD : (finsetD : Set (Fin 2 → ℝ)) = simplexVertsD := by
  classical
  simp [finsetD, simplexVertsD]

@[simp]
theorem card_finsetC : finsetC.card = 4 := by
  classical
  dsimp [finsetC]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair vec01_ne_vec11]
  · simp [vec10_ne_vec01, vec10_ne_vec11]
  · simp [vec00_ne_vec10, vec00_ne_vec01, vec00_ne_vec11]

@[simp]
theorem card_finsetD : finsetD.card = 3 := by
  classical
  dsimp [finsetD]
  rw [Finset.card_insert_of_notMem, Finset.card_pair vec10_ne_vec01]
  simp [vec00_ne_vec10, vec00_ne_vec01]

/-- Every vertex of the unit square `Q` has degree `2` in `G(Q)`. -/
theorem card_squareAdj_neighbors {u : Fin 2 → ℝ} (hu : u ∈ squareVertsC) :
    (@Finset.filter _ (squareAdj u) (Classical.decPred _) finsetC).card = 2 := by
  classical
  have hsub : ∀ {a b : Fin 2 → ℝ}, a ≠ b →
      finsetC.filter (squareAdj u) = {a, b} → (finsetC.filter (squareAdj u)).card = 2 := by
    intro a b hab heq
    rw [heq, Finset.card_pair hab]
  rcases mem_squareVertsC_iff.mp hu with rfl | rfl | rfl | rfl
  · refine hsub vec10_ne_vec01 ?_
    ext x
    rw [Finset.mem_filter, ← Finset.mem_coe, coe_finsetC, mem_squareVertsC_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hadj⟩
      · exact False.elim (hadj.1 rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso; rcases hadj.2 with h | h <;> norm_num at h
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), vec00_ne_vec10, Or.inr rfl⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), vec00_ne_vec01, Or.inl rfl⟩
  · refine hsub vec00_ne_vec11 ?_
    ext x
    rw [Finset.mem_filter, ← Finset.mem_coe, coe_finsetC, mem_squareVertsC_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hadj⟩
      · exact Or.inl rfl
      · exact False.elim (hadj.1 rfl)
      · exfalso; rcases hadj.2 with h | h <;> norm_num at h
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, vec00_ne_vec10.symm, Or.inr rfl⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), vec10_ne_vec11, Or.inl rfl⟩
  · refine hsub vec00_ne_vec11 ?_
    ext x
    rw [Finset.mem_filter, ← Finset.mem_coe, coe_finsetC, mem_squareVertsC_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hadj⟩
      · exact Or.inl rfl
      · exfalso; rcases hadj.2 with h | h <;> norm_num at h
      · exact False.elim (hadj.1 rfl)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, vec00_ne_vec01.symm, Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), vec01_ne_vec11, Or.inr rfl⟩
  · refine hsub vec10_ne_vec01 ?_
    ext x
    rw [Finset.mem_filter, ← Finset.mem_coe, coe_finsetC, mem_squareVertsC_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hadj⟩
      · exfalso; rcases hadj.2 with h | h <;> norm_num at h
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hadj.1 rfl)
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), vec10_ne_vec11.symm, Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), vec01_ne_vec11.symm, Or.inr rfl⟩

/-- Every vertex of the standard `2`-simplex `Δ` has degree `2` in `G(Δ)`. -/
theorem card_simplexAdj_neighbors {u : Fin 2 → ℝ} (hu : u ∈ simplexVertsD) :
    (@Finset.filter _ (simplexAdj u) (Classical.decPred _) finsetD).card = 2 := by
  classical
  have hsub : ∀ {a b : Fin 2 → ℝ}, a ≠ b →
      finsetD.filter (simplexAdj u) = {a, b} → (finsetD.filter (simplexAdj u)).card = 2 := by
    intro a b hab heq
    rw [heq, Finset.card_pair hab]
  rcases mem_simplexVertsD_iff.mp hu with rfl | rfl | rfl
  · refine hsub vec10_ne_vec01 ?_
    ext x
    rw [Finset.mem_filter, ← Finset.mem_coe, coe_finsetD, mem_simplexVertsD_iff,
      Finset.mem_insert, Finset.mem_singleton, simplexAdj]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact False.elim (hne rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), vec00_ne_vec10⟩
      · exact ⟨Or.inr (Or.inr rfl), vec00_ne_vec01⟩
  · refine hsub vec00_ne_vec01 ?_
    ext x
    rw [Finset.mem_filter, ← Finset.mem_coe, coe_finsetD, mem_simplexVertsD_iff,
      Finset.mem_insert, Finset.mem_singleton, simplexAdj]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact False.elim (hne rfl)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, vec00_ne_vec10.symm⟩
      · exact ⟨Or.inr (Or.inr rfl), vec10_ne_vec01⟩
  · refine hsub vec00_ne_vec10 ?_
    ext x
    rw [Finset.mem_filter, ← Finset.mem_coe, coe_finsetD, mem_simplexVertsD_iff,
      Finset.mem_insert, Finset.mem_singleton, simplexAdj]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hne rfl)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, vec00_ne_vec01.symm⟩
      · exact ⟨Or.inr (Or.inl rfl), vec10_ne_vec01.symm⟩

/-- Among the three nonzero states `10, 01, 11 ∈ C`, precisely `10` and `01` are adjacent to `00`
in `G(Q)`. -/
theorem squareAdj_vec00_iff_of_ne_vec00 {u : Fin 2 → ℝ} (hu : u ∈ squareVertsC) (hne : u ≠ vec00) :
    squareAdj u vec00 ↔ u = vec10 ∨ u = vec01 := by
  rcases mem_squareVertsC_iff.mp hu with rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · simp [squareAdj, vec00_ne_vec10.symm]
  · simp [squareAdj, vec00_ne_vec01.symm]
  · simp [squareAdj, vec00, vec11, vec10_ne_vec11.symm, vec01_ne_vec11.symm]

/-- One-block compatibility relation `R = {(00,00), (10,10), (01,01), (11,10), (11,01)} ⊆ C × D`. -/
def compatRelR (c d : Fin 2 → ℝ) : Prop :=
  (c = vec00 ∧ d = vec00) ∨
  (c = vec10 ∧ d = vec10) ∨
  (c = vec01 ∧ d = vec01) ∨
  (c = vec11 ∧ d = vec10) ∨
  (c = vec11 ∧ d = vec01)

/-- Definitional expansion of `compatRelR`. -/
theorem compatRelR_def (c d : Fin 2 → ℝ) :
    compatRelR c d =
      ((c = vec00 ∧ d = vec00) ∨
       (c = vec10 ∧ d = vec10) ∨
       (c = vec01 ∧ d = vec01) ∨
       (c = vec11 ∧ d = vec10) ∨
       (c = vec11 ∧ d = vec01)) := rfl

/-- Lemma 2 (`lem:block`): a pair `(c, d) ∈ C × D` is uniquely selected by a common linear
objective `w ∈ ℝ²` if and only if `(c, d) ∈ R`. -/
theorem lemma_block {c d : Fin 2 → ℝ} (hc : c ∈ squareVertsC) (hd : d ∈ simplexVertsD) :
    (∃ w : Fin 2 → ℝ,
        (∀ x ∈ squareVertsC, x ≠ c → w ⬝ᵥ x < w ⬝ᵥ c) ∧
        (∀ y ∈ simplexVertsD, y ≠ d → w ⬝ᵥ y < w ⬝ᵥ d)) ↔
      compatRelR c d := by
  constructor
  · rintro ⟨w, hwC, hwD⟩
    have hw0_ne : w 0 ≠ 0 := by
      intro h0
      rcases mem_squareVertsC_iff.mp hc with rfl | rfl | rfl | rfl
      · have := hwC vec10 (by simp) vec00_ne_vec10.symm; simp [h0] at this
      · have := hwC vec00 (by simp) vec00_ne_vec10; simp [h0] at this
      · have := hwC vec11 (by simp) vec01_ne_vec11.symm; simp [h0] at this
      · have := hwC vec01 (by simp) vec01_ne_vec11; simp [h0] at this
    have hw1_ne : w 1 ≠ 0 := by
      intro h1
      rcases mem_squareVertsC_iff.mp hc with rfl | rfl | rfl | rfl
      · have := hwC vec01 (by simp) vec00_ne_vec01.symm; simp [h1] at this
      · have := hwC vec11 (by simp) vec10_ne_vec11.symm; simp [h1] at this
      · have := hwC vec00 (by simp) vec00_ne_vec01; simp [h1] at this
      · have := hwC vec10 (by simp) vec10_ne_vec11; simp [h1] at this
    rcases lt_or_gt_of_ne hw0_ne with hw0 | hw0 <;> rcases lt_or_gt_of_ne hw1_ne with hw1 | hw1
    · have hc_eq : c = vec00 := by
        rcases mem_squareVertsC_iff.mp hc with rfl | rfl | rfl | rfl
        · rfl
        · have := hwC vec00 (by simp) vec00_ne_vec10; simp at this; linarith
        · have := hwC vec00 (by simp) vec00_ne_vec01; simp at this; linarith
        · have := hwC vec00 (by simp) vec00_ne_vec11; simp at this; linarith
      have hd_eq : d = vec00 := by
        rcases mem_simplexVertsD_iff.mp hd with rfl | rfl | rfl
        · rfl
        · have := hwD vec00 (by simp) vec00_ne_vec10; simp at this; linarith
        · have := hwD vec00 (by simp) vec00_ne_vec01; simp at this; linarith
      exact Or.inl ⟨hc_eq, hd_eq⟩
    · have hc_eq : c = vec01 := by
        rcases mem_squareVertsC_iff.mp hc with rfl | rfl | rfl | rfl
        · have := hwC vec01 (by simp) vec00_ne_vec01.symm; simp at this; linarith
        · have := hwC vec01 (by simp) vec10_ne_vec01.symm; simp at this; linarith
        · rfl
        · have := hwC vec01 (by simp) vec01_ne_vec11; simp at this; linarith
      have hd_eq : d = vec01 := by
        rcases mem_simplexVertsD_iff.mp hd with rfl | rfl | rfl
        · have := hwD vec01 (by simp) vec00_ne_vec01.symm; simp at this; linarith
        · have := hwD vec01 (by simp) vec10_ne_vec01.symm; simp at this; linarith
        · rfl
      exact Or.inr (Or.inr (Or.inl ⟨hc_eq, hd_eq⟩))
    · have hc_eq : c = vec10 := by
        rcases mem_squareVertsC_iff.mp hc with rfl | rfl | rfl | rfl
        · have := hwC vec10 (by simp) vec00_ne_vec10.symm; simp at this; linarith
        · rfl
        · have := hwC vec10 (by simp) vec10_ne_vec01; simp at this; linarith
        · have := hwC vec10 (by simp) vec10_ne_vec11; simp at this; linarith
      have hd_eq : d = vec10 := by
        rcases mem_simplexVertsD_iff.mp hd with rfl | rfl | rfl
        · have := hwD vec10 (by simp) vec00_ne_vec10.symm; simp at this; linarith
        · rfl
        · have := hwD vec10 (by simp) vec10_ne_vec01; simp at this; linarith
      exact Or.inr (Or.inl ⟨hc_eq, hd_eq⟩)
    · have hc_eq : c = vec11 := by
        rcases mem_squareVertsC_iff.mp hc with rfl | rfl | rfl | rfl
        · have := hwC vec11 (by simp) vec00_ne_vec11.symm; simp at this; linarith
        · have := hwC vec11 (by simp) vec10_ne_vec11.symm; simp at this; linarith
        · have := hwC vec11 (by simp) vec01_ne_vec11.symm; simp at this; linarith
        · rfl
      have hne_w : w 0 ≠ w 1 := by
        intro heq
        rcases mem_simplexVertsD_iff.mp hd with rfl | rfl | rfl
        · have := hwD vec10 (by simp) vec00_ne_vec10.symm; simp at this; linarith
        · have := hwD vec01 (by simp) vec10_ne_vec01.symm; simp at this; linarith
        · have := hwD vec10 (by simp) vec10_ne_vec01; simp at this; linarith
      rcases lt_or_gt_of_ne hne_w with hlt | hgt
      · have hd_eq : d = vec01 := by
          rcases mem_simplexVertsD_iff.mp hd with rfl | rfl | rfl
          · have := hwD vec01 (by simp) vec00_ne_vec01.symm; simp at this; linarith
          · have := hwD vec01 (by simp) vec10_ne_vec01.symm; simp at this; linarith
          · rfl
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hc_eq, hd_eq⟩)))
      · have hd_eq : d = vec10 := by
          rcases mem_simplexVertsD_iff.mp hd with rfl | rfl | rfl
          · have := hwD vec10 (by simp) vec00_ne_vec10.symm; simp at this; linarith
          · rfl
          · have := hwD vec10 (by simp) vec10_ne_vec01; simp at this; linarith
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hc_eq, hd_eq⟩)))
  · intro hR
    rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun _ ↦ -1, ?_, ?_⟩
      · rintro _ (rfl | rfl | rfl | rfl) hne
        · exact False.elim (hne rfl)
        · simp [dotProduct, Fin.sum_univ_two]
        · simp [dotProduct, Fin.sum_univ_two]
        · simp [dotProduct]
      · rintro _ (rfl | rfl | rfl) hne
        · exact False.elim (hne rfl)
        · simp [dotProduct, Fin.sum_univ_two]
        · simp [dotProduct, Fin.sum_univ_two]
    · refine ⟨fun i ↦ if i = 0 then 2 else -1, ?_, ?_⟩
      · rintro _ (rfl | rfl | rfl | rfl) hne
        · simp [dotProduct, Fin.sum_univ_two]
        · exact False.elim (hne rfl)
        · simp [dotProduct, Fin.sum_univ_two]; norm_num
        · simp [dotProduct, Fin.sum_univ_two]
      · rintro _ (rfl | rfl | rfl) hne
        · simp [dotProduct, Fin.sum_univ_two]
        · exact False.elim (hne rfl)
        · simp [dotProduct, Fin.sum_univ_two]; norm_num
    · refine ⟨fun i ↦ if i = 0 then -1 else 2, ?_, ?_⟩
      · rintro _ (rfl | rfl | rfl | rfl) hne
        · simp [dotProduct, Fin.sum_univ_two]
        · simp [dotProduct, Fin.sum_univ_two]; norm_num
        · exact False.elim (hne rfl)
        · simp [dotProduct, Fin.sum_univ_two]
      · rintro _ (rfl | rfl | rfl) hne
        · simp [dotProduct, Fin.sum_univ_two]
        · simp [dotProduct, Fin.sum_univ_two]; norm_num
        · exact False.elim (hne rfl)
    · refine ⟨fun i ↦ if i = 0 then 2 else 1, ?_, ?_⟩
      · rintro _ (rfl | rfl | rfl | rfl) hne
        · simp [dotProduct, Fin.sum_univ_two]; norm_num
        · simp [dotProduct, Fin.sum_univ_two]
        · simp [dotProduct]
        · exact False.elim (hne rfl)
      · rintro _ (rfl | rfl | rfl) hne
        · simp [dotProduct, Fin.sum_univ_two]
        · exact False.elim (hne rfl)
        · simp [dotProduct, Fin.sum_univ_two]
    · refine ⟨fun i ↦ if i = 0 then 1 else 2, ?_, ?_⟩
      · rintro _ (rfl | rfl | rfl | rfl) hne
        · simp [dotProduct, Fin.sum_univ_two]; norm_num
        · simp [dotProduct]
        · simp [dotProduct, Fin.sum_univ_two]
        · exact False.elim (hne rfl)
      · rintro _ (rfl | rfl | rfl) hne
        · simp [dotProduct, Fin.sum_univ_two]
        · simp [dotProduct, Fin.sum_univ_two]
        · exact False.elim (hne rfl)

/-- For `(c, d) ∈ R`, `c = 00` if and only if `d = 00`. -/
theorem compatRelR_eq_vec00_iff {c d : Fin 2 → ℝ} (h : compatRelR c d) :
    c = vec00 ↔ d = vec00 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Iff.rfl
  · simp [vec00_ne_vec10.symm]
  · simp [vec00_ne_vec01.symm]
  · simp [vec00_ne_vec11.symm, vec00_ne_vec10.symm]
  · simp [vec00_ne_vec11.symm, vec00_ne_vec01.symm]

/-- The compatibility relation `R ⊆ C × D` has cardinality `5`. -/
theorem card_compatRelR :
    (@Finset.filter _ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ compatRelR p.1 p.2)
      (Classical.decPred _) (finsetC ×ˢ finsetD)).card = 5 := by
  classical
  have heq : (finsetC ×ˢ finsetD).filter (fun p ↦ compatRelR p.1 p.2) =
      {(vec00, vec00), (vec10, vec10), (vec01, vec01), (vec11, vec10), (vec11, vec01)} := by
    ext ⟨c, d⟩
    rw [Finset.mem_filter, Finset.mem_product, ← Finset.mem_coe, ← Finset.mem_coe, coe_finsetC,
      coe_finsetD, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq,
      Prod.mk.injEq, compatRelR_def]
    constructor
    · rintro ⟨⟨_, _⟩, h⟩; exact h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [heq]
  have h1 : (vec11, vec10) ≠ (vec11, vec01) := fun h ↦ vec10_ne_vec01 (Prod.mk.inj h).2
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_pair h1]
  · simp [vec01_ne_vec11]
  · simp [vec10_ne_vec01, vec10_ne_vec11]
  · simp [vec00_ne_vec10, vec00_ne_vec01, vec00_ne_vec11]

/-- Every state in `C` has at least one `R`-compatible partner in `D`. -/
theorem exists_partner_of_mem_C {c : Fin 2 → ℝ} (hc : c ∈ squareVertsC) :
    ∃ d ∈ simplexVertsD, compatRelR c d := by
  rcases mem_squareVertsC_iff.mp hc with rfl | rfl | rfl | rfl
  · exact ⟨vec00, by simp, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨vec10, by simp, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨vec01, by simp, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · exact ⟨vec10, by simp, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩

/-- Every state in `D` has at least one `R`-compatible partner in `C`. -/
theorem exists_partner_of_mem_D {d : Fin 2 → ℝ} (hd : d ∈ simplexVertsD) :
    ∃ c ∈ squareVertsC, compatRelR c d := by
  rcases mem_simplexVertsD_iff.mp hd with rfl | rfl | rfl
  · exact ⟨vec00, by simp, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨vec10, by simp, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨vec01, by simp, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

/-- Every nonzero state `c ∈ C` shares a common `R`-compatible partner `d ∈ D` with `11`. -/
theorem exists_common_partner_C {c : Fin 2 → ℝ} (hc : c ∈ squareVertsC) (hne : c ≠ vec00) :
    ∃ d ∈ simplexVertsD, compatRelR c d ∧ compatRelR vec11 d := by
  rcases mem_squareVertsC_iff.mp hc with rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · exact ⟨vec10, by simp, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  · exact ⟨vec01, by simp, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
  · exact ⟨vec10, by simp, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩

/-- Every nonzero state `d ∈ D` shares a common `R`-compatible partner `c ∈ C` with `10`. -/
theorem exists_common_partner_D {d : Fin 2 → ℝ} (hd : d ∈ simplexVertsD) (hne : d ≠ vec00) :
    ∃ c ∈ squareVertsC, compatRelR c d ∧ compatRelR c vec10 := by
  rcases mem_simplexVertsD_iff.mp hd with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · exact ⟨vec10, by simp, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨vec11, by simp, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩

end BaseBlocks

end Papers.arxiv_2608_01870
