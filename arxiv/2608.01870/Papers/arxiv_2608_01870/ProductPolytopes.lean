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

import Mathlib.Analysis.Convex.Combination

/-!
# Cartesian Products of Polytopes and `1`-Skeletons

This module develops the indexed Cartesian-product theory for convex polytopes and their
`1`-skeletons from Section 2.2 of Xiongxin Yang, *$0/1$-Polytopes with Exponentially Small Edge
Expansion* (`arXiv:2608.01870`), formalized under standard Lean axioms:

1. **Indexed Cartesian products `piPolytope` and `piBoxProd`**: definition of `piPolytope P` in
   `(Σ i, ι i) → ℝ`, box product `piBoxProd G` of simple graphs, and vertex-degree additivity
   `degree_piBoxProd`.
2. **Convex hull and face factorization**: commutation of `convexHull ℝ` with finite indexed
   products (`convexHull_piPolytope`), closure of `Convex.IsPolytope` (`isPolytope_piPolytope`),
   factorization of exposed faces (`exposedFace_piPolytope`), unique-maximizer decomposition
   (`unique_max_piPolytope_iff`), vertex-set factorization (`vertexSet_piPolytope`), and the
   `1`-skeleton graph isomorphism `polytopeGraphPiIso`.

## Main declarations

- `Papers.arxiv_2608_01870.piPolytope`, `Papers.arxiv_2608_01870.piBoxProd`,
  `Papers.arxiv_2608_01870.degree_piBoxProd`.
- `Papers.arxiv_2608_01870.convexHull_piPolytope`,
  `Papers.arxiv_2608_01870.isPolytope_piPolytope`,
  `Papers.arxiv_2608_01870.exposedFace_piPolytope`,
  `Papers.arxiv_2608_01870.unique_max_piPolytope_iff`,
  `Papers.arxiv_2608_01870.vertexSet_piPolytope`,
  `Papers.arxiv_2608_01870.polytopeGraph_piPolytope_adj_iff`,
  `Papers.arxiv_2608_01870.polytopeGraphPiIso`.

## Source correspondence

In `main.tex` (`arXiv:2608.01870`):
- Section 2.2 (Cartesian products of polytopes, lines 249–314): `piPolytope`, `piBoxProd`,
  unlabeled convex-hull product fact (`convexHull_piPolytope`, `isPolytope_piPolytope`), and
   (`exposedFace_piPolytope`, `vertexSet_piPolytope`,
  `polytopeGraph_piPolytope_adj_iff`, `polytopeGraphPiIso`).

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset Function
open scoped BigOperators

namespace Papers.arxiv_2608_01870

section CartesianProducts

/-- Indexed Cartesian product of point sets `P i ⊆ (ι i → ℝ)`, embedded in `(Σ i, ι i) → ℝ`. -/
def piPolytope {I : Type*} {ι : I → Type*} (P : ∀ i, Set (ι i → ℝ)) : Set ((Σ i, ι i) → ℝ) :=
  {x | ∀ i, (fun j ↦ x ⟨i, j⟩) ∈ P i}

/-- Definitional expansion of `piPolytope`. -/
theorem piPolytope_def {I : Type*} {ι : I → Type*} (P : ∀ i, Set (ι i → ℝ)) :
    piPolytope P = {x | ∀ i, (fun j ↦ x ⟨i, j⟩) ∈ P i} := rfl

/-- Membership characterization for `piPolytope`. -/
@[simp, grind =]
theorem mem_piPolytope_iff {I : Type*} {ι : I → Type*} {P : ∀ i, Set (ι i → ℝ)}
    {x : (Σ i, ι i) → ℝ} :
    x ∈ piPolytope P ↔ ∀ i, (fun j ↦ x ⟨i, j⟩) ∈ P i := Iff.rfl

/-- `piPolytope P` is nonempty if and only if each factor `P i` is nonempty. -/
@[simp]
theorem piPolytope_nonempty_iff {I : Type*} {ι : I → Type*} {P : ∀ i, Set (ι i → ℝ)} :
    (piPolytope P).Nonempty ↔ ∀ i, (P i).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩ i
    exact ⟨fun j ↦ x ⟨i, j⟩, hx i⟩
  · intro h
    choose f hf using h
    exact ⟨fun p ↦ f p.1 p.2, fun i ↦ hf i⟩

/-- Indexed Cartesian (box) product of a family of simple graphs `G i`. -/
def piBoxProd {I : Type*} {V : I → Type*} (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (∀ i, V i) where
  Adj u v := ∃ j : I, (∀ i, i ≠ j → u i = v i) ∧ (G j).Adj (u j) (v j)
  symm := ⟨fun _ _ ⟨j, heq, hadj⟩ ↦ ⟨j, fun i hi ↦ (heq i hi).symm, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ hadj.ne rfl⟩

/-- Adjacency characterization for `piBoxProd`. -/
@[simp, grind =]
theorem piBoxProd_adj_iff {I : Type*} {V : I → Type*} {G : ∀ i, SimpleGraph (V i)}
    {u v : ∀ i, V i} :
    (piBoxProd G).Adj u v ↔ ∃ j : I, (∀ i, i ≠ j → u i = v i) ∧ (G j).Adj (u j) (v j) := Iff.rfl

/-- In a finite Cartesian product of finite graphs, vertex degrees sum across coordinates. -/
theorem degree_piBoxProd {I : Type*} {V : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    [∀ i, DecidableRel (G i).Adj] [DecidableRel (piBoxProd G).Adj] (u : ∀ i, V i) :
    (piBoxProd G).degree u = ∑ i : I, (G i).degree (u i) := by
  classical
  simp_rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun p _ ↦ Function.update u p.1 p.2) ?_ ?_ ?_
  · rintro ⟨j, w⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset] at hp ⊢
    exact ⟨j, fun i hi ↦ (Function.update_of_ne hi w u).symm,
      by simpa [Function.update_self] using hp⟩
  · rintro ⟨j₁, w₁⟩ hp₁ ⟨j₂, w₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset] at hp₁ hp₂
    have hj : j₁ = j₂ := by
      by_contra hne
      have h1 := congrFun heq j₁
      rw [Function.update_self, Function.update_of_ne hne] at h1
      exact hp₁.ne h1.symm
    subst hj
    have hw : w₁ = w₂ := by
      have h1 := congrFun heq j₁
      simpa [Function.update_self] using h1
    subst hw
    rfl
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset, piBoxProd_adj_iff] at hv
    obtain ⟨j, heq, hadj⟩ := hv
    refine ⟨⟨j, v j⟩, ?_, ?_⟩
    · simp [hadj]
    · ext i
      by_cases hi : i = j
      · subst hi; simp
      · rw [Function.update_of_ne hi, heq i hi]

private def sigmaCurryLinearEquiv {I : Type*} {ι : I → Type*} :
    ((Σ i, ι i) → ℝ) ≃ₗ[ℝ] (∀ i, ι i → ℝ) where
  toFun x i j := x ⟨i, j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y p := y p.1 p.2
  left_inv x := by ext ⟨i, j⟩; rfl
  right_inv _ := rfl

/-- Taking `convexHull ℝ` commutes with finite indexed Cartesian products `piPolytope`. -/
theorem convexHull_piPolytope {I : Type*} {ι : I → Type*} [Finite I]
    (X : ∀ i, Set (ι i → ℝ)) :
    convexHull ℝ (piPolytope X) = piPolytope (fun i ↦ convexHull ℝ (X i)) := by
  have himg : ∀ Y : ∀ i, Set (ι i → ℝ),
      piPolytope Y = sigmaCurryLinearEquiv.symm '' (Set.univ.pi Y) := fun Y ↦ by
    ext x
    constructor
    · intro hx
      exact ⟨fun i j ↦ x ⟨i, j⟩, fun i _ ↦ hx i, rfl⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i (mem_univ i)
  have hlin : (sigmaCurryLinearEquiv.symm.toLinearMap : (∀ i, ι i → ℝ) → (Σ i, ι i) → ℝ) =
      sigmaCurryLinearEquiv.symm := rfl
  rw [himg X, ← hlin, ← sigmaCurryLinearEquiv.symm.toLinearMap.image_convexHull, hlin,
    convexHull_pi, ← himg (fun i ↦ convexHull ℝ (X i))]

/-- A finite indexed Cartesian product of convex polytopes is a convex polytope. -/
theorem isPolytope_piPolytope {I : Type*} {ι : I → Type*} [Finite I]
    {P : ∀ i, Set (ι i → ℝ)} (hP : ∀ i, Convex.IsPolytope (P i)) :
    Convex.IsPolytope (piPolytope P) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  choose S hS using hP
  let T : Finset ((Σ i, ι i) → ℝ) := (Fintype.piFinset S).image sigmaCurryLinearEquiv.symm
  refine ⟨T, ?_⟩
  have hT : (T : Set ((Σ i, ι i) → ℝ)) = piPolytope (fun i ↦ (S i : Set (ι i → ℝ))) := by
    ext x
    simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe, Fintype.mem_piFinset,
      mem_piPolytope_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i
    · intro hx
      exact ⟨fun i j ↦ x ⟨i, j⟩, hx, rfl⟩
  rw [hT, convexHull_piPolytope]
  ext x
  simp [hS]

private lemma dotProduct_sigma {I : Type*} {ι : I → Type*} [Fintype I] [∀ i, Fintype (ι i)]
    (c x : (Σ i, ι i) → ℝ) :
    c ⬝ᵥ x = ∑ i : I, (fun j ↦ c ⟨i, j⟩) ⬝ᵥ (fun j ↦ x ⟨i, j⟩) := by
  simp only [dotProduct]
  exact Fintype.sum_sigma (f := fun p : Σ i, ι i ↦ c p * x p)

private def spliceSigma {I : Type*} {ι : I → Type*} [DecidableEq I] (x : (Σ i, ι i) → ℝ)
    (i₀ : I) (y₀ : ι i₀ → ℝ) : (Σ i, ι i) → ℝ :=
  fun p ↦ if h : p.1 = i₀ then y₀ (h ▸ p.2) else x p

private lemma spliceSigma_same {I : Type*} {ι : I → Type*} [DecidableEq I]
    (x : (Σ i, ι i) → ℝ) (i₀ : I) (y₀ : ι i₀ → ℝ) :
    (fun j ↦ spliceSigma x i₀ y₀ ⟨i₀, j⟩) = y₀ := by
  ext j
  simp [spliceSigma]

private lemma spliceSigma_ne {I : Type*} {ι : I → Type*} [DecidableEq I]
    (x : (Σ i, ι i) → ℝ) {i₀ i : I} (hi : i ≠ i₀) (y₀ : ι i₀ → ℝ) :
    (fun j ↦ spliceSigma x i₀ y₀ ⟨i, j⟩) = (fun j ↦ x ⟨i, j⟩) := by
  ext j
  simp [spliceSigma, hi]

private lemma slice_eq_singleton_of_piPolytope_eq_singleton {I : Type*} {ι : I → Type*}
    {F : ∀ i, Set (ι i → ℝ)} {x : (Σ i, ι i) → ℝ}
    (hx : ∀ i, (fun j ↦ x ⟨i, j⟩) ∈ F i) (heq : piPolytope F = {x}) (i : I) :
    F i = {fun j ↦ x ⟨i, j⟩} := by
  classical
  refine Subset.antisymm (fun y hy ↦ ?_) (Set.singleton_subset_iff.mpr (hx i))
  have hz : spliceSigma x i y ∈ piPolytope F := fun k ↦ by
    by_cases hk : k = i
    · subst hk; rw [spliceSigma_same]; exact hy
    · rw [spliceSigma_ne x hk]; exact hx k
  rw [heq, mem_singleton_iff] at hz
  have := congrArg (fun z : (Σ k, ι k) → ℝ ↦ fun j ↦ z ⟨i, j⟩) hz
  rw [spliceSigma_same] at this
  exact this

/-- Exposed faces of an indexed Cartesian product `piPolytope P` factor as products of exposed
faces of the coordinates. -/
theorem exposedFace_piPolytope {I : Type*} {ι : I → Type*} [Fintype I] [∀ i, Fintype (ι i)]
    (c : (Σ i, ι i) → ℝ) (P : ∀ i, Set (ι i → ℝ)) :
    exposedFace c (piPolytope P) =
      piPolytope (fun i ↦ exposedFace (fun j ↦ c ⟨i, j⟩) (P i)) := by
  classical
  ext x
  simp only [mem_exposedFace_iff, mem_piPolytope_iff]
  constructor
  · rintro ⟨hxP, hmax⟩ i₀
    refine ⟨hxP i₀, fun y₀ hy₀ ↦ ?_⟩
    have hzP : spliceSigma x i₀ y₀ ∈ piPolytope P := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; rw [spliceSigma_same]; exact hy₀
      · rw [spliceSigma_ne x hi]; exact hxP i
    have hle := hmax (spliceSigma x i₀ y₀) hzP
    rw [dotProduct_sigma c (spliceSigma x i₀ y₀), dotProduct_sigma c x,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), spliceSigma_same] at hle
    have hrest :
        ∑ i ∈ Finset.univ.erase i₀,
          (fun j ↦ c ⟨i, j⟩) ⬝ᵥ (fun j ↦ spliceSigma x i₀ y₀ ⟨i, j⟩) =
        ∑ i ∈ Finset.univ.erase i₀,
          (fun j ↦ c ⟨i, j⟩) ⬝ᵥ (fun j ↦ x ⟨i, j⟩) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [spliceSigma_ne x (Finset.ne_of_mem_erase hi)]
    linarith
  · intro hx
    refine ⟨fun i ↦ (hx i).1, fun y hyP ↦ ?_⟩
    rw [dotProduct_sigma, dotProduct_sigma]
    exact Finset.sum_le_sum fun i _ ↦ (hx i).2 _ (hyP i)

/-- A linear objective `w` is uniquely maximized over `piPolytope X` at `x₀ ∈ piPolytope X` if and
only if each coordinate block `fun j ↦ w ⟨i, j⟩` is uniquely maximized over `X i` at
`fun j ↦ x₀ ⟨i, j⟩`. -/
theorem unique_max_piPolytope_iff {I : Type*} {ι : I → Type*} [Fintype I] [∀ i, Fintype (ι i)]
    {X : ∀ i, Set (ι i → ℝ)} {x₀ : (Σ i, ι i) → ℝ} (hx₀ : x₀ ∈ piPolytope X)
    (w : (Σ i, ι i) → ℝ) :
    (∀ x ∈ piPolytope X, x ≠ x₀ → w ⬝ᵥ x < w ⬝ᵥ x₀) ↔
      ∀ i : I, ∀ y ∈ X i, y ≠ (fun j ↦ x₀ ⟨i, j⟩) →
        (fun j ↦ w ⟨i, j⟩) ⬝ᵥ y < (fun j ↦ w ⟨i, j⟩) ⬝ᵥ (fun j ↦ x₀ ⟨i, j⟩) := by
  rw [← exposedFace_eq_singleton_iff hx₀, exposedFace_piPolytope]
  constructor
  · intro heq i
    have hx₀_mem : ∀ k, (fun j ↦ x₀ ⟨k, j⟩) ∈ exposedFace (fun j ↦ w ⟨k, j⟩) (X k) := by
      rw [← mem_piPolytope_iff, heq]; exact mem_singleton x₀
    exact (exposedFace_eq_singleton_iff (hx₀ i)).mp
      (slice_eq_singleton_of_piPolytope_eq_singleton hx₀_mem heq i)
  · intro hall
    ext x
    simp only [mem_piPolytope_iff, mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
    · ext ⟨i, j⟩
      have hi : exposedFace (fun j ↦ w ⟨i, j⟩) (X i) = {fun j ↦ x₀ ⟨i, j⟩} :=
        (exposedFace_eq_singleton_iff (hx₀ i)).mpr (hall i)
      have hm := h i
      rw [hi, mem_singleton_iff] at hm
      exact congrFun hm j
    · subst x
      have hi : exposedFace (fun j ↦ w ⟨i, j⟩) (X i) = {fun j ↦ x₀ ⟨i, j⟩} :=
        (exposedFace_eq_singleton_iff (hx₀ i)).mpr (hall i)
      rw [hi]
      exact mem_singleton _

/-- The vertex set of an indexed Cartesian product `piPolytope P` is the Cartesian product of the
factor vertex sets `vertexSet (P i)`. -/
@[simp]
theorem vertexSet_piPolytope {I : Type*} {ι : I → Type*} [Finite I] [∀ i, Finite (ι i)]
    (P : ∀ i, Set (ι i → ℝ)) :
    vertexSet (piPolytope P) = piPolytope (fun i ↦ vertexSet (P i)) := by
  let _ := Fintype.ofFinite I
  let _ := fun i ↦ Fintype.ofFinite (ι i)
  ext x
  simp only [mem_vertexSet_iff_exists_exposedFace_eq_singleton, mem_piPolytope_iff]
  constructor
  · rintro ⟨c, hc⟩ i
    have hx_mem : ∀ k, (fun j ↦ x ⟨k, j⟩) ∈ exposedFace (fun j ↦ c ⟨k, j⟩) (P k) := by
      rw [← mem_piPolytope_iff, ← exposedFace_piPolytope, hc]; exact mem_singleton x
    exact ⟨fun j ↦ c ⟨i, j⟩,
      slice_eq_singleton_of_piPolytope_eq_singleton hx_mem (exposedFace_piPolytope c P ▸ hc) i⟩
  · intro hx
    choose c hc using hx
    refine ⟨fun p ↦ c p.1 p.2, ?_⟩
    rw [exposedFace_piPolytope]
    ext y
    simp only [mem_piPolytope_iff, hc, mem_singleton_iff]
    exact ⟨fun h ↦ by ext ⟨i, j⟩; exact congrFun (h i) j, fun h i ↦ by subst h; rfl⟩

/-- Two vertices of `piPolytope P` are adjacent in `polytopeGraph (piPolytope P)` if and only if
they agree on all but one coordinate factor `j` and are adjacent in `polytopeGraph (P j)`. -/
theorem polytopeGraph_piPolytope_adj_iff {I : Type*} {ι : I → Type*} [Finite I]
    [∀ i, Finite (ι i)] {P : ∀ i, Set (ι i → ℝ)} {x y : vertexSet (piPolytope P)} :
    (polytopeGraph (piPolytope P)).Adj x y ↔
      ∃ j : I,
        (∀ i, i ≠ j → (fun k ↦ x.1 ⟨i, k⟩) = (fun k ↦ y.1 ⟨i, k⟩)) ∧
          (polytopeGraph (P j)).Adj
            ⟨fun k ↦ x.1 ⟨j, k⟩, (Set.ext_iff.mp (vertexSet_piPolytope P) x.1).mp x.2 j⟩
            ⟨fun k ↦ y.1 ⟨j, k⟩, (Set.ext_iff.mp (vertexSet_piPolytope P) y.1).mp y.2 j⟩ := by
  classical
  let _ := Fintype.ofFinite I
  let _ := fun i ↦ Fintype.ofFinite (ι i)
  rw [polytopeGraph_adj_iff_exists_exposedFace]
  constructor
  · rintro ⟨hxy, c, hc⟩
    rw [exposedFace_piPolytope] at hc
    have hx_mem : x.1 ∈ piPolytope (fun i ↦ exposedFace (fun k ↦ c ⟨i, k⟩) (P i)) :=
      hc.symm ▸ left_mem_segment ℝ x.1 y.1
    have hy_mem : y.1 ∈ piPolytope (fun i ↦ exposedFace (fun k ↦ c ⟨i, k⟩) (P i)) :=
      hc.symm ▸ right_mem_segment ℝ x.1 y.1
    obtain ⟨j, hj_ne⟩ : ∃ j : I, (fun k ↦ x.1 ⟨j, k⟩) ≠ (fun k ↦ y.1 ⟨j, k⟩) := by
      by_contra hall
      push Not at hall
      exact hxy (by ext ⟨i, k⟩; exact congrFun (hall i) k)
    have hother_eq : ∀ i, i ≠ j → (fun k ↦ x.1 ⟨i, k⟩) = (fun k ↦ y.1 ⟨i, k⟩) := by
      intro i hij
      by_contra hi_ne
      let z := spliceSigma x.1 i (fun k ↦ y.1 ⟨i, k⟩)
      have hz_seg : z ∈ segment ℝ x.1 y.1 := by
        rw [← hc]
        intro m
        by_cases hm : m = i
        · subst hm; rw [spliceSigma_same]; exact hy_mem m
        · dsimp [z]; rw [spliceSigma_ne x.1 hm]; exact hx_mem m
      obtain ⟨a, b, -, -, hab, hcomb⟩ := hz_seg
      have ha : a = 1 - b := by linarith
      have hslice_j : (fun k ↦ x.1 ⟨j, k⟩) =
          a • (fun k ↦ x.1 ⟨j, k⟩) + b • (fun k ↦ y.1 ⟨j, k⟩) := by
        ext k
        have := congrFun hcomb ⟨j, k⟩
        simpa [z, spliceSigma, hij.symm] using this.symm
      have hb0 : b = 0 := by
        have hzero : b • ((fun k ↦ y.1 ⟨j, k⟩) - (fun k ↦ x.1 ⟨j, k⟩)) = 0 := by
          ext k
          have := congrFun hslice_j k
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ha, Pi.zero_apply]
            at this ⊢
          linear_combination -this
        exact (smul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hj_ne.symm)
      have hslice_i : (fun k ↦ y.1 ⟨i, k⟩) = (fun k ↦ x.1 ⟨i, k⟩) := by
        ext k
        have := congrFun hcomb ⟨i, k⟩
        have ha1 : a = 1 := by linarith
        simpa [z, spliceSigma, hb0, ha1] using this.symm
      exact hi_ne hslice_i.symm
    refine ⟨j, hother_eq, ?_⟩
    rw [polytopeGraph_adj_iff_exists_exposedFace]
    refine ⟨hj_ne, fun k ↦ c ⟨j, k⟩, Subset.antisymm ?_ ?_⟩
    · intro w hw
      have hz : spliceSigma x.1 j w ∈ segment ℝ x.1 y.1 := by
        rw [← hc]
        intro m
        by_cases hm : m = j
        · subst hm; rw [spliceSigma_same]; exact hw
        · rw [spliceSigma_ne x.1 hm]; exact hx_mem m
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hz
      refine ⟨a, b, ha, hb, hab, ?_⟩
      ext k
      have := congrFun hcomb ⟨j, k⟩
      simpa [spliceSigma] using this
    · rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      have hz : a • x.1 + b • y.1 ∈ piPolytope (fun i ↦ exposedFace (fun k ↦ c ⟨i, k⟩) (P i)) :=
        hc.symm ▸ ⟨a, b, ha, hb, hab, rfl⟩
      exact hz j
  · rintro ⟨j, hother_eq, hadj⟩
    rw [polytopeGraph_adj_iff_exists_exposedFace] at hadj
    obtain ⟨hj_ne, cj, hcj⟩ := hadj
    have hxy : x.1 ≠ y.1 := fun heq ↦
      hj_ne (congrArg (fun z : (Σ i, ι i) → ℝ ↦ fun k ↦ z ⟨j, k⟩) heq)
    have hx_vert : ∀ i, ∃ ci : ι i → ℝ, exposedFace ci (P i) = {fun k ↦ x.1 ⟨i, k⟩} := fun i ↦
      mem_vertexSet_iff_exists_exposedFace_eq_singleton.mp
        ((Set.ext_iff.mp (vertexSet_piPolytope P) x.1).mp x.2 i)
    choose c_vert hc_vert using hx_vert
    let c : (Σ i, ι i) → ℝ := fun p ↦ if h : p.1 = j then cj (h ▸ p.2) else c_vert p.1 p.2
    refine ⟨hxy, c, ?_⟩
    rw [exposedFace_piPolytope]
    ext z
    constructor
    · intro hz
      have hzj : (fun k ↦ z ⟨j, k⟩) ∈ segment ℝ (fun k ↦ x.1 ⟨j, k⟩) (fun k ↦ y.1 ⟨j, k⟩) := by
        have := hz j
        simpa [c, hcj] using this
      obtain ⟨a, b, ha, hb, hab, hcomb_j⟩ := hzj
      refine ⟨a, b, ha, hb, hab, ?_⟩
      ext ⟨i, k⟩
      by_cases hi : i = j
      · subst hi
        exact congrFun hcomb_j k
      · have hzi : (fun k' ↦ z ⟨i, k'⟩) = (fun k' ↦ x.1 ⟨i, k'⟩) := by
          have := hz i
          simpa [c, hi, hc_vert i] using this
        have hyi := hother_eq i hi
        have hzk : z ⟨i, k⟩ = x.1 ⟨i, k⟩ := congrFun hzi k
        have hyk : y.1 ⟨i, k⟩ = x.1 ⟨i, k⟩ := (congrFun hyi k).symm
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzk, hyk]
        linear_combination x.1 ⟨i, k⟩ * hab
    · rintro ⟨a, b, ha, hb, hab, rfl⟩ i
      by_cases hi : i = j
      · subst hi
        have hseg : a • (fun k ↦ x.1 ⟨i, k⟩) + b • (fun k ↦ y.1 ⟨i, k⟩) ∈
            segment ℝ (fun k ↦ x.1 ⟨i, k⟩) (fun k ↦ y.1 ⟨i, k⟩) := ⟨a, b, ha, hb, hab, rfl⟩
        have hc_eq : (fun k ↦ c ⟨i, k⟩) = cj := by ext k; simp [c]
        change a • (fun k ↦ x.1 ⟨i, k⟩) + b • (fun k ↦ y.1 ⟨i, k⟩) ∈
          exposedFace (fun k ↦ c ⟨i, k⟩) (P i)
        rw [hc_eq, hcj]
        exact hseg
      · have hyi := (hother_eq i hi).symm
        have hcomb_i : (fun k ↦ (a • x.1 + b • y.1) ⟨i, k⟩) = (fun k ↦ x.1 ⟨i, k⟩) := by
          ext k
          have hyk : y.1 ⟨i, k⟩ = x.1 ⟨i, k⟩ := congrFun hyi k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hyk]
          linear_combination x.1 ⟨i, k⟩ * hab
        simpa [c, hi, hc_vert i] using hcomb_i

/-- Graph isomorphism between `polytopeGraph (piPolytope P)` and the Cartesian product
`piBoxProd (fun i ↦ polytopeGraph (P i))`. -/
def polytopeGraphPiIso {I : Type*} {ι : I → Type*} [Fintype I] [∀ i, Fintype (ι i)]
    (P : ∀ i, Set (ι i → ℝ)) :
    polytopeGraph (piPolytope P) ≃g piBoxProd (fun i ↦ polytopeGraph (P i)) where
  toFun x i := ⟨fun k ↦ x.1 ⟨i, k⟩, (Set.ext_iff.mp (vertexSet_piPolytope P) x.1).mp x.2 i⟩
  invFun u := ⟨fun p ↦ (u p.1).1 p.2, by
    rw [vertexSet_piPolytope]
    intro i
    exact (u i).2⟩
  left_inv x := by
    ext ⟨i, k⟩
    rfl
  right_inv u := by
    ext i k
    rfl
  map_rel_iff' {x y} := by
    rw [piBoxProd_adj_iff, polytopeGraph_piPolytope_adj_iff]
    refine exists_congr fun j ↦ and_congr ?_ Iff.rfl
    exact forall_congr' fun i ↦ imp_congr_right fun _ ↦ Subtype.ext_iff

end CartesianProducts

end Papers.arxiv_2608_01870
