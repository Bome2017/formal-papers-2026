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

public import Papers.arxiv_2608_01870.PolytopeFaces
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Analysis.Convex.Combination

/-!
# Cayley Sums of Polytopes and Layer/Cross-Layer Edge Characterizations

This module develops the Cayley-sum construction and its exposed-face and edge characterizations
from Section 2.3 of Xiongxin Yang, *$0/1$-Polytopes with Exponentially Small Edge Expansion*
(`arXiv:2608.01870`), formalized under standard Lean axioms:

1. **Cayley sums**: `cayleySum A B = conv((A × {0}) ∪ (B × {1}))` in `Fin (d + 1) → ℝ`,
   preservation of `Convex.IsPolytope` (`isPolytope_cayleySum`) and `IsZeroOnePolytope`
   (`isZeroOnePolytope_cayleySum`), and exact vertex-set recovery
   (`vertexSet_cayleySum_of_subset_booleanCube`).
2. **Exposed layer faces and same-layer edges**: lower and upper exposed layer faces
   (`exposedFace_cayleySum_lower`, `exposedFace_cayleySum_upper`) and characterizations of
   same-layer edges (`isEdge_cayleySum_lower_iff`, `isEdge_cayleySum_upper_iff`).
3. **Cross-layer edges**: the common-linear-objective criterion (`isEdge_cayleySum_cross_iff`).

## Main declarations

- `Papers.arxiv_2608_01870.cayleySum`, `Papers.arxiv_2608_01870.snoc_dotProduct_snoc`,
  `Papers.arxiv_2608_01870.isPolytope_cayleySum`,
  `Papers.arxiv_2608_01870.isZeroOnePolytope_cayleySum`,
  `Papers.arxiv_2608_01870.vertexSet_cayleySum_of_subset_booleanCube`.
- `Papers.arxiv_2608_01870.exposedFace_cayleySum_lower`,
  `Papers.arxiv_2608_01870.exposedFace_cayleySum_upper`,
  `Papers.arxiv_2608_01870.isEdge_cayleySum_lower_iff`,
  `Papers.arxiv_2608_01870.isEdge_cayleySum_upper_iff`,
  `Papers.arxiv_2608_01870.isEdge_cayleySum_cross_iff`.

## Source correspondence

In `main.tex` (`arXiv:2608.01870`):
- Section 2.3 (Cayley sum, lines 315–357): `cayleySum`, `exposedFace_cayleySum_lower`,
  `exposedFace_cayleySum_upper`, `isEdge_cayleySum_lower_iff`, `isEdge_cayleySum_upper_iff`, and
   (`isEdge_cayleySum_cross_iff`).

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset Function
open scoped BigOperators

namespace Papers.arxiv_2608_01870

section CayleySum

/-- The Cayley sum `A * B = conv((A × {0}) ∪ (B × {1}))` in `Fin (d + 1) → ℝ`. -/
def cayleySum {d : ℕ} (A B : Set (Fin d → ℝ)) : Set (Fin (d + 1) → ℝ) :=
  convexHull ℝ ((fun a ↦ Fin.snoc a 0) '' A ∪ (fun b ↦ Fin.snoc b 1) '' B)

/-- Definitional expansion of `cayleySum`. -/
theorem cayleySum_def {d : ℕ} (A B : Set (Fin d → ℝ)) :
    cayleySum A B =
      convexHull ℝ ((fun a ↦ Fin.snoc a 0) '' A ∪ (fun b ↦ Fin.snoc b 1) '' B) := rfl

/-- Dot product of two `Fin.snoc` vectors splits into the `Fin d` dot product plus the last
coordinate product. -/
@[simp]
theorem snoc_dotProduct_snoc {d : ℕ} (w x : Fin d → ℝ) (γ t : ℝ) :
    Fin.snoc w γ ⬝ᵥ Fin.snoc x t = w ⬝ᵥ x + γ * t := by
  simp [dotProduct, Fin.sum_univ_castSucc]

private def snocZeroLinearMap (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun a := Fin.snoc a 0
  map_add' a b := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' r a := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

private def snocOneAffineMap (d : ℕ) : (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ) where
  toFun b := Fin.snoc b 1
  linear := snocZeroLinearMap d
  map_vadd' p v := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [snocZeroLinearMap]
    · simp [snocZeroLinearMap, add_comm]

/-- For finite point sets `A, B ⊆ (Fin d → ℝ)`, `cayleySum A B` is a convex polytope. -/
theorem isPolytope_cayleySum {d : ℕ} {A B : Set (Fin d → ℝ)}
    (hAfin : A.Finite) (hBfin : B.Finite) :
    Convex.IsPolytope (cayleySum A B) := by
  let f0 : (Fin d → ℝ) → (Fin (d + 1) → ℝ) := fun a ↦ Fin.snoc a 0
  let f1 : (Fin d → ℝ) → (Fin (d + 1) → ℝ) := fun b ↦ Fin.snoc b 1
  have hfin : (f0 '' A ∪ f1 '' B).Finite := (hAfin.image f0).union (hBfin.image f1)
  exact ⟨hfin.toFinset, by simp [cayleySum, f0, f1]⟩

/-- If `A` is nonempty and `A, B ⊆ booleanCube (Fin d)`, then `cayleySum A B` is a
`0/1`-polytope. -/
theorem isZeroOnePolytope_cayleySum {d : ℕ} {A B : Set (Fin d → ℝ)}
    (hAne : A.Nonempty) (hA01 : A ⊆ booleanCube (Fin d)) (hB01 : B ⊆ booleanCube (Fin d)) :
    IsZeroOnePolytope (cayleySum A B) := by
  refine ⟨(fun a ↦ Fin.snoc a 0) '' A ∪ (fun b ↦ Fin.snoc b 1) '' B,
    (hAne.image _).inl, ?_, rfl⟩
  rintro x (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) i
  · refine Fin.lastCases (Or.inl (by simp)) (fun j ↦ ?_) i
    simpa using hA01 ha j
  · refine Fin.lastCases (Or.inr (by simp)) (fun j ↦ ?_) i
    simpa using hB01 hb j

/-- Vertex set of a Boolean `cayleySum A B`: the disjoint union `(A × {0}) ∪ (B × {1})`. -/
theorem vertexSet_cayleySum_of_subset_booleanCube {d : ℕ} {A B : Set (Fin d → ℝ)}
    (hAne : A.Nonempty) (hA01 : A ⊆ booleanCube (Fin d)) (hB01 : B ⊆ booleanCube (Fin d)) :
    vertexSet (cayleySum A B) =
      (fun a ↦ Fin.snoc a 0) '' A ∪ (fun b ↦ Fin.snoc b 1) '' B := by
  refine vertexSet_convexHull_of_subset_booleanCube ((hAne.image _).inl) ?_
  rintro x (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) i
  · refine Fin.lastCases (Or.inl (by simp)) (fun j ↦ ?_) i
    simpa using hA01 ha j
  · refine Fin.lastCases (Or.inr (by simp)) (fun j ↦ ?_) i
    simpa using hB01 hb j

private lemma last_mem_Icc_of_mem_cayleySum {d : ℕ} {A B : Set (Fin d → ℝ)}
    {z : Fin (d + 1) → ℝ} (hz : z ∈ cayleySum A B) :
    0 ≤ z (Fin.last d) ∧ z (Fin.last d) ≤ 1 := by
  have hconv : Convex ℝ {x : Fin (d + 1) → ℝ | 0 ≤ x (Fin.last d) ∧ x (Fin.last d) ≤ 1} := by
    have heq : {x : Fin (d + 1) → ℝ | 0 ≤ x (Fin.last d) ∧ x (Fin.last d) ≤ 1} =
        (ContinuousLinearMap.proj (R := ℝ) (Fin.last d)) ⁻¹' Set.Icc 0 1 := by
      ext x; simp
    rw [heq]
    exact (convex_Icc 0 1).linear_preimage
      (ContinuousLinearMap.proj (R := ℝ) (Fin.last d)).toLinearMap
  refine convexHull_min ?_ hconv hz
  rintro _ (⟨a, -, rfl⟩ | ⟨b, -, rfl⟩) <;> simp

private lemma snocZeroLinearMap_image (d : ℕ) (S : Set (Fin d → ℝ)) :
    (snocZeroLinearMap d) '' S = (fun a ↦ Fin.snoc a 0) '' S := rfl

private lemma snocOneAffineMap_image (d : ℕ) (S : Set (Fin d → ℝ)) :
    (snocOneAffineMap d) '' S = (fun b ↦ Fin.snoc b 1) '' S := rfl

private lemma image_snocZero_segment (d : ℕ) (u v : Fin d → ℝ) :
    (fun a ↦ Fin.snoc a 0) '' segment ℝ u v =
      segment ℝ (Fin.snoc u 0) (Fin.snoc v 0) := by
  ext z
  constructor
  · rintro ⟨w, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a • u + b • v, ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

private lemma image_snocOne_segment (d : ℕ) (u v : Fin d → ℝ) :
    (fun b ↦ Fin.snoc b 1) '' segment ℝ u v =
      segment ℝ (Fin.snoc u 1) (Fin.snoc v 1) := by
  ext z
  constructor
  · rintro ⟨w, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [hab]
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a • u + b • v, ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [hab]

private lemma mem_convexHull_snoc_zero_of_last_eq_zero {d : ℕ} {A B : Set (Fin d → ℝ)}
    (hAne : A.Nonempty) {y : Fin (d + 1) → ℝ} (hy : y ∈ cayleySum A B)
    (hlast : y (Fin.last d) = 0) :
    y ∈ (fun a ↦ Fin.snoc a 0) '' convexHull ℝ A := by
  obtain ⟨a₀, ha₀⟩ := hAne
  rw [cayleySum_def, mem_convexHull_iff_exists_fintype] at hy
  obtain ⟨κ, _, w, z, hw0, hw1, hz, hsum⟩ := hy
  have hz_nn : ∀ i : κ, 0 ≤ z i (Fin.last d) := fun i ↦ by
    rcases hz i with ⟨a, -, hza⟩ | ⟨b, -, hzb⟩
    · rw [← hza]; simp
    · rw [← hzb]; simp
  have hsum_last : ∑ i : κ, w i * z i (Fin.last d) = 0 := by
    have := congrFun hsum (Fin.last d)
    simpa [Finset.sum_apply, hlast] using this
  have hterm : ∀ i : κ, w i * z i (Fin.last d) = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hw0 j) (hz_nn j)).mp
      hsum_last i (Finset.mem_univ i)
  let z' : κ → Fin (d + 1) → ℝ := fun i ↦ if w i = 0 then Fin.snoc a₀ 0 else z i
  have hz'A : ∀ i : κ, z' i ∈ (fun a ↦ Fin.snoc a 0) '' A := fun i ↦ by
    dsimp [z']
    split_ifs with hwi
    · exact ⟨a₀, ha₀, rfl⟩
    · rcases hz i with hA | ⟨b, -, hzb⟩
      · exact hA
      · have hz0 : z i (Fin.last d) = 0 := (mul_eq_zero.mp (hterm i)).resolve_left hwi
        rw [← hzb] at hz0
        simp at hz0
  have hsum' : ∑ i : κ, w i • z' i = y := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [z']
    split_ifs with hwi
    · simp [hwi]
    · rfl
  have hy_conv : y ∈ convexHull ℝ ((fun a ↦ Fin.snoc a 0) '' A) :=
    mem_convexHull_of_exists_fintype w z' hw0 hw1 hz'A hsum'
  rw [← snocZeroLinearMap_image, (snocZeroLinearMap d).image_convexHull, snocZeroLinearMap_image]
  exact hy_conv

private lemma mem_convexHull_snoc_one_of_last_eq_one {d : ℕ} {A B : Set (Fin d → ℝ)}
    (hBne : B.Nonempty) {y : Fin (d + 1) → ℝ} (hy : y ∈ cayleySum A B)
    (hlast : y (Fin.last d) = 1) :
    y ∈ (fun b ↦ Fin.snoc b 1) '' convexHull ℝ B := by
  obtain ⟨b₀, hb₀⟩ := hBne
  rw [cayleySum_def, mem_convexHull_iff_exists_fintype] at hy
  obtain ⟨κ, _, w, z, hw0, hw1, hz, hsum⟩ := hy
  have hz_le : ∀ i : κ, 0 ≤ 1 - z i (Fin.last d) := fun i ↦ by
    rcases hz i with ⟨a, -, hza⟩ | ⟨b, -, hzb⟩
    · rw [← hza]; simp
    · rw [← hzb]; simp
  have hsum_last : ∑ i : κ, w i * (1 - z i (Fin.last d)) = 0 := by
    have := congrFun hsum (Fin.last d)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hlast] at this
    calc ∑ i : κ, w i * (1 - z i (Fin.last d))
        = ∑ i : κ, w i - ∑ i : κ, w i * z i (Fin.last d) := by
          simp [mul_sub, Finset.sum_sub_distrib]
      _ = 1 - 1 := by rw [hw1, this]
      _ = 0 := sub_self 1
  have hterm : ∀ i : κ, w i * (1 - z i (Fin.last d)) = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hw0 j) (hz_le j)).mp
      hsum_last i (Finset.mem_univ i)
  let z' : κ → Fin (d + 1) → ℝ := fun i ↦ if w i = 0 then Fin.snoc b₀ 1 else z i
  have hz'B : ∀ i : κ, z' i ∈ (fun b ↦ Fin.snoc b 1) '' B := fun i ↦ by
    dsimp [z']
    split_ifs with hwi
    · exact ⟨b₀, hb₀, rfl⟩
    · rcases hz i with ⟨a, -, hza⟩ | hB
      · have hz1 : 1 - z i (Fin.last d) = 0 := (mul_eq_zero.mp (hterm i)).resolve_left hwi
        rw [← hza] at hz1
        simp at hz1
      · exact hB
  have hsum' : ∑ i : κ, w i • z' i = y := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [z']
    split_ifs with hwi
    · simp [hwi]
    · rfl
  have hy_conv : y ∈ convexHull ℝ ((fun b ↦ Fin.snoc b 1) '' B) :=
    mem_convexHull_of_exists_fintype w z' hw0 hw1 hz'B hsum'
  rw [← snocOneAffineMap_image, (snocOneAffineMap d).image_convexHull, snocOneAffineMap_image]
  exact hy_conv

/-- When `A` is nonempty, the objective `(0, -1)` exposes the lower layer
`(convexHull ℝ A) × {0}` of `cayleySum A B`. -/
theorem exposedFace_cayleySum_lower {d : ℕ} {A B : Set (Fin d → ℝ)} (hAne : A.Nonempty) :
    exposedFace (Fin.snoc (0 : Fin d → ℝ) (-1)) (cayleySum A B) =
      (fun a ↦ Fin.snoc a 0) '' convexHull ℝ A := by
  obtain ⟨a₀, ha₀⟩ := hAne
  ext y
  constructor
  · rintro ⟨hy, hmax⟩
    have hy0 := (last_mem_Icc_of_mem_cayleySum hy).1
    have hle := hmax (Fin.snoc a₀ 0) (subset_convexHull ℝ _ (Or.inl ⟨a₀, ha₀, rfl⟩))
    have hy_le : y (Fin.last d) ≤ 0 := by
      have h1 : (Fin.snoc (0 : Fin d → ℝ) (-1)) ⬝ᵥ y = -y (Fin.last d) := by
        conv_lhs => rw [← Fin.snoc_init_self y]
        rw [snoc_dotProduct_snoc]
        simp
      have h2 : (Fin.snoc (0 : Fin d → ℝ) (-1)) ⬝ᵥ Fin.snoc a₀ 0 = 0 := by simp
      linarith
    exact mem_convexHull_snoc_zero_of_last_eq_zero ⟨a₀, ha₀⟩ hy (le_antisymm hy_le hy0)
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, fun z hz ↦ ?_⟩
    · have hmem : Fin.snoc x 0 ∈ (snocZeroLinearMap d) '' convexHull ℝ A := ⟨x, hx, rfl⟩
      rw [(snocZeroLinearMap d).image_convexHull, snocZeroLinearMap_image] at hmem
      exact convexHull_mono subset_union_left hmem
    · have hz0 := (last_mem_Icc_of_mem_cayleySum hz).1
      conv_lhs => rw [← Fin.snoc_init_self z]
      rw [snoc_dotProduct_snoc, snoc_dotProduct_snoc]
      simp [hz0]

/-- When `B` is nonempty, the objective `(0, 1)` exposes the upper layer
`(convexHull ℝ B) × {1}` of `cayleySum A B`. -/
theorem exposedFace_cayleySum_upper {d : ℕ} {A B : Set (Fin d → ℝ)} (hBne : B.Nonempty) :
    exposedFace (Fin.snoc (0 : Fin d → ℝ) 1) (cayleySum A B) =
      (fun b ↦ Fin.snoc b 1) '' convexHull ℝ B := by
  obtain ⟨b₀, hb₀⟩ := hBne
  ext y
  constructor
  · rintro ⟨hy, hmax⟩
    have hy1 := (last_mem_Icc_of_mem_cayleySum hy).2
    have hle := hmax (Fin.snoc b₀ 1) (subset_convexHull ℝ _ (Or.inr ⟨b₀, hb₀, rfl⟩))
    have hy_ge : 1 ≤ y (Fin.last d) := by
      have h1 : (Fin.snoc (0 : Fin d → ℝ) 1) ⬝ᵥ y = y (Fin.last d) := by
        conv_lhs => rw [← Fin.snoc_init_self y]
        rw [snoc_dotProduct_snoc]
        simp
      have h2 : (Fin.snoc (0 : Fin d → ℝ) 1) ⬝ᵥ Fin.snoc b₀ 1 = 1 := by simp
      linarith
    exact mem_convexHull_snoc_one_of_last_eq_one ⟨b₀, hb₀⟩ hy (le_antisymm hy1 hy_ge)
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, fun z hz ↦ ?_⟩
    · have hmem : Fin.snoc x 1 ∈ (snocOneAffineMap d) '' convexHull ℝ B := ⟨x, hx, rfl⟩
      rw [(snocOneAffineMap d).image_convexHull, snocOneAffineMap_image] at hmem
      exact convexHull_mono subset_union_right hmem
    · have hz1 := (last_mem_Icc_of_mem_cayleySum hz).2
      conv_lhs => rw [← Fin.snoc_init_self z]
      rw [snoc_dotProduct_snoc, snoc_dotProduct_snoc]
      simp [hz1]

private lemma snoc_zero_mem_cayleySum_iff {d : ℕ} {A B : Set (Fin d → ℝ)} {x : Fin d → ℝ} :
    Fin.snoc x 0 ∈ cayleySum A B ↔ x ∈ convexHull ℝ A := by
  constructor
  · intro hx
    have hAne : A.Nonempty := by
      by_contra hA0
      rw [Set.not_nonempty_iff_eq_empty] at hA0
      have hconv : Convex ℝ {z : Fin (d + 1) → ℝ | z (Fin.last d) = 1} := by
        have heq : {z : Fin (d + 1) → ℝ | z (Fin.last d) = 1} =
            (ContinuousLinearMap.proj (R := ℝ) (Fin.last d)) ⁻¹' {1} := by ext z; simp
        rw [heq]
        exact (convex_singleton 1).linear_preimage _
      have hx' : (Fin.snoc x 0 : Fin (d + 1) → ℝ) ∈
          convexHull ℝ ((fun b : Fin d → ℝ ↦ Fin.snoc b 1) '' B) := by
        simpa [cayleySum, hA0] using hx
      have h1 : (Fin.snoc x (0 : ℝ)) (Fin.last d) = 1 :=
        convexHull_min (by rintro _ ⟨b, -, rfl⟩; simp) hconv hx'
      simp at h1
    obtain ⟨a, ha, heq⟩ := mem_convexHull_snoc_zero_of_last_eq_zero hAne hx (by simp)
    have hax : a = x := by simpa using congrArg Fin.init heq
    exact hax ▸ ha
  · intro hx
    have hmem : Fin.snoc x 0 ∈ (snocZeroLinearMap d) '' convexHull ℝ A := ⟨x, hx, rfl⟩
    rw [(snocZeroLinearMap d).image_convexHull, snocZeroLinearMap_image] at hmem
    exact convexHull_mono Set.subset_union_left hmem

private lemma snoc_one_mem_cayleySum_iff {d : ℕ} {A B : Set (Fin d → ℝ)} {x : Fin d → ℝ} :
    Fin.snoc x 1 ∈ cayleySum A B ↔ x ∈ convexHull ℝ B := by
  constructor
  · intro hx
    have hBne : B.Nonempty := by
      by_contra hB0
      rw [Set.not_nonempty_iff_eq_empty] at hB0
      have hconv : Convex ℝ {z : Fin (d + 1) → ℝ | z (Fin.last d) = 0} := by
        have heq : {z : Fin (d + 1) → ℝ | z (Fin.last d) = 0} =
            (ContinuousLinearMap.proj (R := ℝ) (Fin.last d)) ⁻¹' {0} := by ext z; simp
        rw [heq]
        exact (convex_singleton 0).linear_preimage _
      have hx' : (Fin.snoc x 1 : Fin (d + 1) → ℝ) ∈
          convexHull ℝ ((fun a : Fin d → ℝ ↦ Fin.snoc a 0) '' A) := by
        simpa [cayleySum, hB0] using hx
      have h0 : (Fin.snoc x (1 : ℝ)) (Fin.last d) = 0 :=
        convexHull_min (by rintro _ ⟨a, -, rfl⟩; simp) hconv hx'
      simp at h0
    obtain ⟨b, hb, heq⟩ := mem_convexHull_snoc_one_of_last_eq_one hBne hx (by simp)
    have hbx : b = x := by simpa using congrArg Fin.init heq
    exact hbx ▸ hb
  · intro hx
    have hmem : Fin.snoc x 1 ∈ (snocOneAffineMap d) '' convexHull ℝ B := ⟨x, hx, rfl⟩
    rw [(snocOneAffineMap d).image_convexHull, snocOneAffineMap_image] at hmem
    exact convexHull_mono Set.subset_union_right hmem

/-- Same-layer lower edge characterization: for finite `A, B ⊆ (Fin d → ℝ)`, the segment
`[(u, 0), (v, 0)]` is an edge of `cayleySum A B` if and only if `[u, v]` is an edge of
`convexHull ℝ A`. -/
theorem isEdge_cayleySum_lower_iff {d : ℕ} {A B : Set (Fin d → ℝ)}
    (hAfin : A.Finite) (hBfin : B.Finite) {u v : Fin d → ℝ} :
    Convex.IsEdge (cayleySum A B) (segment ℝ (Fin.snoc u 0) (Fin.snoc v 0)) ↔
      Convex.IsEdge (convexHull ℝ A) (segment ℝ u v) := by
  by_cases huv : u = v
  · subst huv
    rw [Convex.isEdge_iff, Convex.isKFace_iff, Convex.isEdge_iff, Convex.isKFace_iff]
    simp [Convex.affineDim_singleton]
  · have hsnoc_ne : (Fin.snoc u 0 : Fin (d + 1) → ℝ) ≠ Fin.snoc v 0 := fun h ↦
      huv (by have := congrArg Fin.init h; simpa using this)
    rw [isEdge_segment_iff_exists_exposedFace hsnoc_ne, isEdge_segment_iff_exists_exposedFace huv]
    constructor
    · rintro ⟨C, hC⟩
      let w : Fin d → ℝ := Fin.init C
      have hu_exp : Fin.snoc u 0 ∈ exposedFace C (cayleySum A B) :=
        hC.symm ▸ left_mem_segment ℝ _ _
      have huA : u ∈ convexHull ℝ A := snoc_zero_mem_cayleySum_iff.mp hu_exp.1
      have hCw : ∀ x : Fin d → ℝ, C ⬝ᵥ Fin.snoc x 0 = w ⬝ᵥ x := fun x ↦ by
        conv_lhs => rw [← Fin.snoc_init_self C]
        rw [snoc_dotProduct_snoc]
        simp [w]
      refine ⟨w, Subset.antisymm ?_ ?_⟩
      · intro x ⟨hxA, hmax⟩
        have hx_exp : Fin.snoc x 0 ∈ exposedFace C (cayleySum A B) := by
          refine ⟨snoc_zero_mem_cayleySum_iff.mpr hxA, fun z hz ↦ ?_⟩
          have h1 := hu_exp.2 z hz
          have h3 : C ⬝ᵥ Fin.snoc u 0 ≤ C ⬝ᵥ Fin.snoc x 0 := by
            rw [hCw, hCw]
            exact hmax u huA
          exact h1.trans h3
        rw [hC, ← image_snocZero_segment] at hx_exp
        obtain ⟨y, hy_seg, hy_eq⟩ := hx_exp
        have hyx : y = x := by simpa using congrArg Fin.init hy_eq
        exact hyx ▸ hy_seg
      · intro x hx_seg
        have hsnoc_seg : Fin.snoc x 0 ∈ segment ℝ (Fin.snoc u 0) (Fin.snoc v 0) :=
          image_snocZero_segment d u v ▸ ⟨x, hx_seg, rfl⟩
        have hsnoc_exp : Fin.snoc x 0 ∈ exposedFace C (cayleySum A B) := hC ▸ hsnoc_seg
        refine ⟨snoc_zero_mem_cayleySum_iff.mp hsnoc_exp.1, fun y hyA ↦ ?_⟩
        simpa [hCw] using hsnoc_exp.2 (Fin.snoc y 0) (snoc_zero_mem_cayleySum_iff.mpr hyA)
    · rintro ⟨w, hw⟩
      have huA : u ∈ convexHull ℝ A := (hw ▸ left_mem_segment ℝ u v).1
      have hAne : A.Nonempty := convexHull_nonempty_iff.mp ⟨u, huA⟩
      have hP : Convex.IsPolytope (cayleySum A B) := isPolytope_cayleySum hAfin hBfin
      let L : Set (Fin (d + 1) → ℝ) := (fun a : Fin d → ℝ ↦ Fin.snoc a 0) '' convexHull ℝ A
      have hL_face : Convex.IsFace (cayleySum A B) L := by
        dsimp [L]
        rw [← exposedFace_cayleySum_lower hAne]
        exact isFace_exposedFace _ _
      have hseg_L :
          exposedFace (Fin.snoc w 0 : Fin (d + 1) → ℝ) L =
            segment ℝ (Fin.snoc u 0) (Fin.snoc v 0) := by
        rw [← image_snocZero_segment, ← hw]
        ext z
        exact ⟨fun ⟨⟨x, hxA, hxz⟩, hmax⟩ ↦ ⟨x, ⟨hxA, fun y hyA ↦ by
            simpa [← hxz] using hmax (Fin.snoc y 0) ⟨y, hyA, rfl⟩⟩, hxz⟩,
          fun ⟨x, ⟨hxA, hmax⟩, hxz⟩ ↦ ⟨⟨x, hxA, hxz⟩, by
            rintro _ ⟨y, hyA, rfl⟩; simpa [← hxz] using hmax y hyA⟩⟩
      have hseg_face : Convex.IsFace (cayleySum A B) (segment ℝ (Fin.snoc u 0) (Fin.snoc v 0)) :=
        hL_face.trans hP (hseg_L ▸ isFace_exposedFace _ L)
      obtain ⟨c, hc⟩ := (isFace_iff_exists_exposedFace ⟨Fin.snoc u 0, left_mem_segment ℝ _ _⟩).mp
        hseg_face
      exact ⟨c, hc.symm⟩

/-- Same-layer upper edge characterization: for finite `A, B ⊆ (Fin d → ℝ)`, the segment
`[(u, 1), (v, 1)]` is an edge of `cayleySum A B` if and only if `[u, v]` is an edge of
`convexHull ℝ B`. -/
theorem isEdge_cayleySum_upper_iff {d : ℕ} {A B : Set (Fin d → ℝ)}
    (hAfin : A.Finite) (hBfin : B.Finite) {u v : Fin d → ℝ} :
    Convex.IsEdge (cayleySum A B) (segment ℝ (Fin.snoc u 1) (Fin.snoc v 1)) ↔
      Convex.IsEdge (convexHull ℝ B) (segment ℝ u v) := by
  by_cases huv : u = v
  · subst huv
    rw [Convex.isEdge_iff, Convex.isKFace_iff, Convex.isEdge_iff, Convex.isKFace_iff]
    simp [Convex.affineDim_singleton]
  · have hsnoc_ne : (Fin.snoc u 1 : Fin (d + 1) → ℝ) ≠ Fin.snoc v 1 := fun h ↦
      huv (by have := congrArg Fin.init h; simpa using this)
    rw [isEdge_segment_iff_exists_exposedFace hsnoc_ne, isEdge_segment_iff_exists_exposedFace huv]
    constructor
    · rintro ⟨C, hC⟩
      let w : Fin d → ℝ := Fin.init C
      let γ : ℝ := C (Fin.last d)
      have hu_exp : Fin.snoc u 1 ∈ exposedFace C (cayleySum A B) :=
        hC.symm ▸ left_mem_segment ℝ _ _
      have huB : u ∈ convexHull ℝ B := snoc_one_mem_cayleySum_iff.mp hu_exp.1
      have hCw : ∀ x : Fin d → ℝ, C ⬝ᵥ Fin.snoc x 1 = w ⬝ᵥ x + γ := fun x ↦ by
        conv_lhs => rw [← Fin.snoc_init_self C]
        rw [snoc_dotProduct_snoc]
        simp [w, γ]
      refine ⟨w, Subset.antisymm ?_ ?_⟩
      · intro x ⟨hxB, hmax⟩
        have hx_exp : Fin.snoc x 1 ∈ exposedFace C (cayleySum A B) := by
          refine ⟨snoc_one_mem_cayleySum_iff.mpr hxB, fun z hz ↦ ?_⟩
          have h1 := hu_exp.2 z hz
          have h2 := hmax u huB
          have h3 : C ⬝ᵥ Fin.snoc u 1 ≤ C ⬝ᵥ Fin.snoc x 1 := by rw [hCw, hCw]; linarith
          exact h1.trans h3
        rw [hC, ← image_snocOne_segment] at hx_exp
        obtain ⟨y, hy_seg, hy_eq⟩ := hx_exp
        have hyx : y = x := by simpa using congrArg Fin.init hy_eq
        exact hyx ▸ hy_seg
      · intro x hx_seg
        have hsnoc_seg : Fin.snoc x 1 ∈ segment ℝ (Fin.snoc u 1) (Fin.snoc v 1) :=
          image_snocOne_segment d u v ▸ ⟨x, hx_seg, rfl⟩
        have hsnoc_exp : Fin.snoc x 1 ∈ exposedFace C (cayleySum A B) := hC ▸ hsnoc_seg
        refine ⟨snoc_one_mem_cayleySum_iff.mp hsnoc_exp.1, fun y hyB ↦ ?_⟩
        have hle := hsnoc_exp.2 (Fin.snoc y 1) (snoc_one_mem_cayleySum_iff.mpr hyB)
        rw [hCw, hCw] at hle
        linarith
    · rintro ⟨w, hw⟩
      have huB : u ∈ convexHull ℝ B := (hw ▸ left_mem_segment ℝ u v).1
      have hBne : B.Nonempty := convexHull_nonempty_iff.mp ⟨u, huB⟩
      have hP : Convex.IsPolytope (cayleySum A B) := isPolytope_cayleySum hAfin hBfin
      let U : Set (Fin (d + 1) → ℝ) := (fun b : Fin d → ℝ ↦ Fin.snoc b 1) '' convexHull ℝ B
      have hU_face : Convex.IsFace (cayleySum A B) U := by
        dsimp [U]
        rw [← exposedFace_cayleySum_upper hBne]
        exact isFace_exposedFace _ _
      have hseg_U :
          exposedFace (Fin.snoc w 0 : Fin (d + 1) → ℝ) U =
            segment ℝ (Fin.snoc u 1) (Fin.snoc v 1) := by
        rw [← image_snocOne_segment, ← hw]
        ext z
        exact ⟨fun ⟨⟨x, hxB, hxz⟩, hmax⟩ ↦ ⟨x, ⟨hxB, fun y hyB ↦ by
            simpa [← hxz] using hmax (Fin.snoc y 1) ⟨y, hyB, rfl⟩⟩, hxz⟩,
          fun ⟨x, ⟨hxB, hmax⟩, hxz⟩ ↦ ⟨⟨x, hxB, hxz⟩, by
            rintro _ ⟨y, hyB, rfl⟩; simpa [← hxz] using hmax y hyB⟩⟩
      have hseg_face : Convex.IsFace (cayleySum A B) (segment ℝ (Fin.snoc u 1) (Fin.snoc v 1)) :=
        hU_face.trans hP (hseg_U ▸ isFace_exposedFace _ U)
      obtain ⟨c, hc⟩ := (isFace_iff_exists_exposedFace ⟨Fin.snoc u 1, left_mem_segment ℝ _ _⟩).mp
        hseg_face
      exact ⟨c, hc.symm⟩

/-- Common-objective criterion for cross-layer edges of `cayleySum A B`: for finite `A, B` and
points `a₀ ∈ A`, `b₀ ∈ B`, the segment `[(a₀, 0), (b₀, 1)]` is an edge of `cayleySum A B` if and
only if some `w : Fin d → ℝ` uniquely maximizes `w ⬝ᵥ ·` over `A` at `a₀` and over `B` at `b₀`. -/
theorem isEdge_cayleySum_cross_iff {d : ℕ} {A B : Set (Fin d → ℝ)}
    (hAfin : A.Finite) (hBfin : B.Finite)
    {a₀ : Fin d → ℝ} (ha₀ : a₀ ∈ A) {b₀ : Fin d → ℝ} (hb₀ : b₀ ∈ B) :
    Convex.IsEdge (cayleySum A B) (segment ℝ (Fin.snoc a₀ 0) (Fin.snoc b₀ 1)) ↔
      ∃ w : Fin d → ℝ, (∀ a ∈ A, a ≠ a₀ → w ⬝ᵥ a < w ⬝ᵥ a₀) ∧
        (∀ b ∈ B, b ≠ b₀ → w ⬝ᵥ b < w ⬝ᵥ b₀) := by
  have hne : (Fin.snoc a₀ 0 : Fin (d + 1) → ℝ) ≠ Fin.snoc b₀ 1 := fun h ↦ by
    have := congrFun h (Fin.last d)
    norm_num at this
  rw [isEdge_segment_iff_exists_exposedFace hne]
  constructor
  · rintro ⟨C, hC⟩
    let w : Fin d → ℝ := Fin.init C
    let γ : ℝ := C (Fin.last d)
    have hC_eq : C = Fin.snoc w γ := (Fin.snoc_init_self C).symm
    have ha₀_exp : Fin.snoc a₀ 0 ∈ exposedFace C (cayleySum A B) :=
      hC.symm ▸ left_mem_segment ℝ _ _
    have hb₀_exp : Fin.snoc b₀ 1 ∈ exposedFace C (cayleySum A B) :=
      hC.symm ▸ right_mem_segment ℝ _ _
    refine ⟨w, ?_, ?_⟩
    · intro a ha hne_a
      have ha_mem : Fin.snoc a 0 ∈ cayleySum A B :=
        subset_convexHull ℝ _ (Or.inl ⟨a, ha, rfl⟩)
      have hle : w ⬝ᵥ a ≤ w ⬝ᵥ a₀ := by
        have := ha₀_exp.2 (Fin.snoc a 0) ha_mem
        simpa [hC_eq] using this
      refine lt_of_le_of_ne hle fun heq ↦ hne_a ?_
      have ha_exp : Fin.snoc a 0 ∈ exposedFace C (cayleySum A B) := by
        refine ⟨ha_mem, fun z hz ↦ (ha₀_exp.2 z hz).trans ?_⟩
        simp [hC_eq, heq]
      rw [hC] at ha_exp
      obtain ⟨r, s, -, -, hrs, hcomb⟩ := ha_exp
      have hs0 : s = 0 := by
        have hlast := congrFun hcomb (Fin.last d)
        simpa using hlast
      have hr1 : r = 1 := by linarith
      have hsnoc_eq : (Fin.snoc a 0 : Fin (d + 1) → ℝ) = Fin.snoc a₀ 0 := by
        simpa [hs0, hr1] using hcomb.symm
      simpa using congrArg Fin.init hsnoc_eq
    · intro b hb hne_b
      have hb_mem : Fin.snoc b 1 ∈ cayleySum A B :=
        subset_convexHull ℝ _ (Or.inr ⟨b, hb, rfl⟩)
      have hle : w ⬝ᵥ b + γ ≤ w ⬝ᵥ b₀ + γ := by
        have := hb₀_exp.2 (Fin.snoc b 1) hb_mem
        simpa [hC_eq] using this
      refine lt_of_le_of_ne (by linarith) fun heq ↦ hne_b ?_
      have hb_exp : Fin.snoc b 1 ∈ exposedFace C (cayleySum A B) := by
        refine ⟨hb_mem, fun z hz ↦ (hb₀_exp.2 z hz).trans ?_⟩
        simp [hC_eq, heq]
      rw [hC] at hb_exp
      obtain ⟨r, s, -, -, hrs, hcomb⟩ := hb_exp
      have hs1 : s = 1 := by
        have hlast := congrFun hcomb (Fin.last d)
        simpa using hlast
      have hr0 : r = 0 := by linarith
      have hsnoc_eq : (Fin.snoc b 1 : Fin (d + 1) → ℝ) = Fin.snoc b₀ 1 := by
        simpa [hs1, hr0] using hcomb.symm
      simpa using congrArg Fin.init hsnoc_eq
  · rintro ⟨w, hwA, hwB⟩
    let γ : ℝ := w ⬝ᵥ a₀ - w ⬝ᵥ b₀
    let X : Set (Fin (d + 1) → ℝ) := (fun a ↦ Fin.snoc a 0) '' A ∪ (fun b ↦ Fin.snoc b 1) '' B
    have hXfin : X.Finite := (hAfin.image _).union (hBfin.image _)
    have hXne : X.Nonempty := ⟨Fin.snoc a₀ 0, Or.inl ⟨a₀, ha₀, rfl⟩⟩
    refine ⟨Fin.snoc w γ, ?_⟩
    rw [cayleySum_def, exposedFace_convexHull hXfin hXne, ← convexHull_pair]
    congr 1
    ext z
    constructor
    · rintro ⟨hzX, hmax⟩
      rcases hzX with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · by_cases ha_eq : a = a₀
        · subst ha_eq; exact Or.inl rfl
        · have hle := hmax (Fin.snoc a₀ 0) (Or.inl ⟨a₀, ha₀, rfl⟩)
          simp only [snoc_dotProduct_snoc, mul_zero, add_zero] at hle
          exact False.elim ((hwA a ha ha_eq).not_ge hle)
      · by_cases hb_eq : b = b₀
        · subst hb_eq; exact Or.inr rfl
        · have hle := hmax (Fin.snoc b₀ 1) (Or.inr ⟨b₀, hb₀, rfl⟩)
          simp only [snoc_dotProduct_snoc, mul_one] at hle
          exact False.elim ((hwB b hb hb_eq).not_ge (by linarith))
    · rintro (rfl | rfl)
      · refine ⟨Or.inl ⟨a₀, ha₀, rfl⟩, ?_⟩
        rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        · simp only [snoc_dotProduct_snoc, mul_zero, add_zero]
          exact if h : a = a₀ then h ▸ le_rfl else (hwA a ha h).le
        · simp only [snoc_dotProduct_snoc, mul_zero, add_zero, mul_one, γ]
          have : w ⬝ᵥ b ≤ w ⬝ᵥ b₀ := if h : b = b₀ then h ▸ le_rfl else (hwB b hb h).le
          linarith
      · refine ⟨Or.inr ⟨b₀, hb₀, rfl⟩, ?_⟩
        rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        · simp only [snoc_dotProduct_snoc, mul_zero, add_zero, mul_one, γ]
          have : w ⬝ᵥ a ≤ w ⬝ᵥ a₀ := if h : a = a₀ then h ▸ le_rfl else (hwA a ha h).le
          linarith
        · simp only [snoc_dotProduct_snoc, mul_one]
          have : w ⬝ᵥ b ≤ w ⬝ᵥ b₀ := if h : b = b₀ then h ▸ le_rfl else (hwB b hb h).le
          linarith

end CayleySum

end Papers.arxiv_2608_01870
