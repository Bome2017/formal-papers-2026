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

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking

import PaperLib.Combinatorics.SpectralGraph.AlgebraicConnectivity.Cheeger
import Mathlib.Analysis.Convex.Combination
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Polytope Faces, `1`-Skeletons, `0/1`-Polytopes, and the Mihail–Vazirani Conjecture

This module develops the foundational definitions and structural lemmas from Sections 1 and 2.1 of
Xiongxin Yang, *$0/1$-Polytopes with Exponentially Small Edge Expansion* (`arXiv:2608.01870`),
formalized under standard Lean axioms:

1. **Graph edge expansion bridge**: connects `SimpleGraph.edgeBoundaryFinset` to PaperLib's
   `SimpleGraph.edgeIsoperimetric` (`h(G) = min_{1 ≤ |S| ≤ |V|/2} |δ_G(S)| / |S|`) via
   `card_edgeBoundaryFinset_eq_outCutArcCount` and `edgeIsoperimetric_le_div_card_edgeBoundary`.
2. **Exposed faces, vertices, edges, and `1`-skeletons**: dot-product exposed faces `exposedFace`
   in `ι → ℝ`, equivalence with `Convex.IsFace`, convex-hull maximizer reduction
   (`exposedFace_convexHull`), `0`-faces `vertexSet`, segment `1`-faces, the `1`-skeleton
   `polytopeGraph`, and coordinate-reindexing isomorphisms `polytopeGraphReindexIso`.
3. **$0/1$-polytopes and the Mihail–Vazirani conjecture**: the Boolean hypercube `booleanCube`,
   `IsZeroOnePolytope`, exact recovery of Boolean generators as vertices
   (`vertexSet_convexHull_of_subset_booleanCube`), the formal statements of
   `MihailVaziraniConjecture` and `InversePolyExpansionConjecture`, and a benchmark verification on
   the `1`-dimensional Boolean cube.

## Main declarations

- `Papers.arxiv_2608_01870.card_edgeBoundaryFinset_eq_outCutArcCount`,
  `Papers.arxiv_2608_01870.edgeIsoperimetric_le_div_card_edgeBoundary`,
  `Papers.arxiv_2608_01870.edgeIsoperimetric_congr_fintype`.
- `Papers.arxiv_2608_01870.exposedFace`, `Papers.arxiv_2608_01870.exposedFace_convexHull`,
  `Papers.arxiv_2608_01870.vertexSet`, `Papers.arxiv_2608_01870.fintypeVertexSet`,
  `Papers.arxiv_2608_01870.polytopeGraph`, `Papers.arxiv_2608_01870.polytopeGraphReindexIso`.
- `Papers.arxiv_2608_01870.booleanCube`, `Papers.arxiv_2608_01870.IsZeroOnePolytope`,
  `Papers.arxiv_2608_01870.vertexSet_convexHull_of_subset_booleanCube`,
  `Papers.arxiv_2608_01870.MihailVaziraniConjecture`,
  `Papers.arxiv_2608_01870.InversePolyExpansionConjecture`.

## Source correspondence

In `main.tex` (`arXiv:2608.01870`):
- Section 1 (Introduction, lines 111–140): `booleanCube`, `IsZeroOnePolytope`,
  `MihailVaziraniConjecture`, `InversePolyExpansionConjecture`,
  `MihailVaziraniConjecture.inversePolyExpansionConjecture`.
- Section 2.1 (, lines 200–248): `exposedFace`, `vertexSet`, `polytopeGraph`;
   (`exposedFace_convexHull`,
  `exposedFace_convexHull_eq_sSup`);
  (`vertexSet_convexHull_of_subset_booleanCube`).

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset Function
open scoped BigOperators

namespace Papers.arxiv_2608_01870

/-! ### 1. Graph Edge Expansion Bridge -/

section EdgeExpansionBridge

/-- The cardinality of `G.edgeBoundaryFinset S` equals `G.toDigraph.outCutArcCount S`. -/
theorem card_edgeBoundaryFinset_eq_outCutArcCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.edgeBoundaryFinset S).card = G.toDigraph.outCutArcCount S := by
  rw [G.outCutArcCount_toDigraph_eq_card_crossingEdges S]
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.edgeBoundaryFinset_def, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, Sym2.mem_iff, and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨⟨x, hx_eq, hx⟩, ⟨y, hy_eq, hy⟩⟩
      rcases hx_eq with rfl | rfl <;> rcases hy_eq with rfl | rfl
      · exact False.elim (hy hx)
      · exact ⟨x, hx, y, hy, rfl⟩
      · exact ⟨x, hx, y, hy, Sym2.eq_swap⟩
      · exact False.elim (hy hx)
    · rintro ⟨x, hx, y, hy, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
      · exact ⟨⟨x, Or.inl hux.symm, hx⟩, ⟨y, Or.inr hvy.symm, hy⟩⟩
      · exact ⟨⟨x, Or.inr hvx.symm, hx⟩, ⟨y, Or.inl huy.symm, hy⟩⟩

/-- Direct upper bound `G.edgeIsoperimetric ≤ |G.edgeBoundaryFinset S| / |S|` for any finite
vertex subset `S` with `0 < |S|` and `2 * |S| ≤ |V|`. -/
theorem edgeIsoperimetric_le_div_card_edgeBoundary {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (hS₁ : 0 < S.card) (hS₂ : 2 * S.card ≤ Fintype.card V) :
    G.edgeIsoperimetric ≤ ((G.edgeBoundaryFinset S).card : ℝ) / (S.card : ℝ) := by
  rw [card_edgeBoundaryFinset_eq_outCutArcCount]
  exact G.edgeIsoperimetric_le_div hS₁ hS₂

/-- `SimpleGraph.edgeIsoperimetric` is independent of the choice of `[Fintype V]` instance. -/
theorem edgeIsoperimetric_congr_fintype {V : Type*} (f₁ f₂ : Fintype V) (G : SimpleGraph V) :
    @SimpleGraph.edgeIsoperimetric V f₁ G = @SimpleGraph.edgeIsoperimetric V f₂ G := by
  rw [Subsingleton.elim f₁ f₂]

end EdgeExpansionBridge

/-! ### 2. Exposed Faces, Vertices, Edges, and `1`-Skeleton -/

section FacesAndSkeleton

/-- The face of `P ⊆ (ι → ℝ)` exposed by maximizing the linear objective `x ↦ c ⬝ᵥ x`. -/
def exposedFace {ι : Type*} [Fintype ι] (c : ι → ℝ) (P : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {x ∈ P | ∀ y ∈ P, c ⬝ᵥ y ≤ c ⬝ᵥ x}

/-- Definitional expansion of `exposedFace`. -/
theorem exposedFace_def {ι : Type*} [Fintype ι] (c : ι → ℝ) (P : Set (ι → ℝ)) :
    exposedFace c P = {x ∈ P | ∀ y ∈ P, c ⬝ᵥ y ≤ c ⬝ᵥ x} := rfl

/-- Membership characterization for `exposedFace`. -/
@[simp, grind =]
theorem mem_exposedFace_iff {ι : Type*} [Fintype ι] {c : ι → ℝ} {P : Set (ι → ℝ)} {x : ι → ℝ} :
    x ∈ exposedFace c P ↔ x ∈ P ∧ ∀ y ∈ P, c ⬝ᵥ y ≤ c ⬝ᵥ x := Iff.rfl

/-- Every exposed face of `P` is a subset of `P`. -/
theorem exposedFace_subset {ι : Type*} [Fintype ι] (c : ι → ℝ) (P : Set (ι → ℝ)) :
    exposedFace c P ⊆ P := fun _ hx ↦ hx.1

/-- The zero vector exposes the entire set `P`. -/
@[simp]
theorem exposedFace_zero {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) :
    exposedFace (0 : ι → ℝ) P = P := by
  ext x
  simp [exposedFace]

private def dotProductCLM {ι : Type*} [Fintype ι] (c : ι → ℝ) : StrongDual ℝ (ι → ℝ) :=
  ∑ i : ι, c i • ContinuousLinearMap.proj i

private lemma dotProductCLM_apply {ι : Type*} [Fintype ι] (c x : ι → ℝ) :
    dotProductCLM c x = c ⬝ᵥ x := by
  simp [dotProductCLM, dotProduct, sum_apply, smul_apply, smul_eq_mul]

/-- Every `exposedFace c P` is a face of `P` in the sense of `Convex.IsFace`. -/
theorem isFace_exposedFace {ι : Type*} [Fintype ι] (c : ι → ℝ) (P : Set (ι → ℝ)) :
    Convex.IsFace P (exposedFace c P) := by
  intro _
  refine ⟨dotProductCLM c, ?_⟩
  ext x
  simp [exposedFace, dotProductCLM_apply]

/-- If `P` is convex, then every `exposedFace c P` is convex. -/
theorem convex_exposedFace {ι : Type*} [Fintype ι] (c : ι → ℝ) {P : Set (ι → ℝ)}
    (hP : Convex ℝ P) : Convex ℝ (exposedFace c P) :=
  (isFace_exposedFace c P).convex hP

/-- A nonempty subset `F ⊆ (ι → ℝ)` is a face of `P` if and only if `F = exposedFace c P` for some
objective vector `c : ι → ℝ`. -/
theorem isFace_iff_exists_exposedFace {ι : Type*} [Fintype ι] {P F : Set (ι → ℝ)}
    (hFne : F.Nonempty) :
    Convex.IsFace P F ↔ ∃ c : ι → ℝ, F = exposedFace c P := by
  constructor
  · intro hF
    classical
    obtain ⟨l, rfl⟩ := hF hFne
    let c : ι → ℝ := fun i ↦ l (Pi.single i 1)
    have hl_eq : ∀ x : ι → ℝ, l x = c ⬝ᵥ x := fun x ↦ by
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp [map_sum, map_smul, c, dotProduct, mul_comm]
    refine ⟨c, ?_⟩
    ext x
    simp [exposedFace, hl_eq]
  · rintro ⟨c, rfl⟩
    exact isFace_exposedFace c P

/-- Every linear objective attains its maximum on a nonempty compact set `P ⊆ (ι → ℝ)`, so
`exposedFace c P` is nonempty. -/
theorem exposedFace_nonempty {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hPcomp : IsCompact P) (hPne : P.Nonempty) (c : ι → ℝ) :
    (exposedFace c P).Nonempty := by
  have hcont : Continuous (fun x : ι → ℝ ↦ c ⬝ᵥ x) := by
    rw [← funext (dotProductCLM_apply c)]
    exact (dotProductCLM c).continuous
  obtain ⟨x, hxP, hmax⟩ := hPcomp.exists_isMaxOn hPne hcont.continuousOn
  exact ⟨x, hxP, fun y hyP ↦ isMaxOn_iff.mp hmax y hyP⟩

/-- For compact nonempty `P`, `exposedFace c P` is the set of points attaining the supremum
`sSup ((c ⬝ᵥ ·) '' P)`. -/
theorem exposedFace_eq_setOf_dotProduct_eq_sSup {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hPcomp : IsCompact P) (hPne : P.Nonempty) (c : ι → ℝ) :
    exposedFace c P = {x ∈ P | c ⬝ᵥ x = sSup ((c ⬝ᵥ ·) '' P)} := by
  have hcont : Continuous (fun x : ι → ℝ ↦ c ⬝ᵥ x) := by
    rw [← funext (dotProductCLM_apply c)]
    exact (dotProductCLM c).continuous
  have hScomp : IsCompact ((c ⬝ᵥ ·) '' P) := hPcomp.image hcont
  have hSne : ((c ⬝ᵥ ·) '' P).Nonempty := hPne.image _
  have hSbdd : BddAbove ((c ⬝ᵥ ·) '' P) := hScomp.bddAbove
  ext x
  simp only [mem_exposedFace_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hxP ↦ ⟨fun hmax ↦ ?_, fun heq y hyP ↦ ?_⟩
  · exact le_antisymm (le_csSup hSbdd ⟨x, hxP, rfl⟩)
      (csSup_le hSne (by rintro _ ⟨y, hyP, rfl⟩; exact hmax y hyP))
  · rw [heq]
    exact le_csSup hSbdd ⟨y, hyP, rfl⟩

/-- A point `x₀ ∈ S` is the unique maximizer of `c ⬝ᵥ ·` over `S` if and only if
`exposedFace c S = {x₀}`. -/
theorem exposedFace_eq_singleton_iff {ι : Type*} [Fintype ι] {c : ι → ℝ} {S : Set (ι → ℝ)}
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ S) :
    exposedFace c S = {x₀} ↔ ∀ x ∈ S, x ≠ x₀ → c ⬝ᵥ x < c ⬝ᵥ x₀ := by
  constructor
  · intro heq x hxS hne
    have hx₀_mem : x₀ ∈ exposedFace c S := heq ▸ mem_singleton x₀
    refine lt_of_le_of_ne (hx₀_mem.2 x hxS) fun h_eq ↦ hne ?_
    have hx_mem : x ∈ exposedFace c S := ⟨hxS, fun y hyS ↦ (hx₀_mem.2 y hyS).trans h_eq.symm.le⟩
    rwa [heq, mem_singleton_iff] at hx_mem
  · intro hlt
    refine Subset.antisymm ?_ ?_
    · intro x ⟨hxS, hmax⟩
      rw [mem_singleton_iff]
      by_contra hne
      exact (hlt x hxS hne).not_ge (hmax x₀ hx₀)
    · rw [Set.singleton_subset_iff, mem_exposedFace_iff]
      refine ⟨hx₀, fun y hyS ↦ ?_⟩
      by_cases hy : y = x₀
      · subst hy; exact le_rfl
      · exact (hlt y hyS hy).le

private lemma dotProduct_finset_sum_smul {ι κ : Type*} [Fintype ι] (c : ι → ℝ)
    (S : Finset κ) (w : κ → ℝ) (z : κ → ι → ℝ) :
    c ⬝ᵥ ∑ x ∈ S, w x • z x = ∑ x ∈ S, w x * (c ⬝ᵥ z x) := by
  calc c ⬝ᵥ ∑ x ∈ S, w x • z x
      = ∑ i : ι, ∑ x ∈ S, c i * (w x * z x i) := by
        simp [dotProduct, Finset.sum_apply, Finset.mul_sum]
    _ = ∑ x ∈ S, ∑ i : ι, w x * (c i * z x i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ x ∈ S, w x * (c ⬝ᵥ z x) := by
        simp [dotProduct, Finset.mul_sum]

/-- For a finite nonempty generating set `X ⊆ (ι → ℝ)`, the face of `convexHull ℝ X` exposed by
`c` is the convex hull of the maximizers of `c ⬝ᵥ ·` over `X`. -/
theorem exposedFace_convexHull_eq_sSup {ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}
    (hXfin : X.Finite) (hXne : X.Nonempty) (c : ι → ℝ) :
    exposedFace c (convexHull ℝ X) = convexHull ℝ {x ∈ X | c ⬝ᵥ x = sSup ((c ⬝ᵥ ·) '' X)} := by
  classical
  let M : ℝ := sSup ((c ⬝ᵥ ·) '' X)
  let S : Finset (ι → ℝ) := hXfin.toFinset
  have hSX : (S : Set (ι → ℝ)) = X := hXfin.coe_toFinset
  obtain ⟨x₀, hx₀⟩ := exposedFace_nonempty hXfin.isCompact hXne c
  have hx₀M : c ⬝ᵥ x₀ = M := by
    have := exposedFace_eq_setOf_dotProduct_eq_sSup hXfin.isCompact hXne c ▸ hx₀
    exact this.2
  refine Subset.antisymm ?_ ?_
  · intro y ⟨hyconv, hymax⟩
    rw [← hSX, Finset.mem_convexHull'] at hyconv
    obtain ⟨w, hw0, hw1, hwy⟩ := hyconv
    have hleM : ∀ x ∈ S, c ⬝ᵥ x ≤ M := fun x hxS ↦ by
      have hxX : x ∈ X := hSX ▸ Finset.mem_coe.mpr hxS
      have hSbdd : BddAbove ((c ⬝ᵥ ·) '' X) := (hXfin.image _).bddAbove
      exact le_csSup hSbdd ⟨x, hxX, rfl⟩
    have hyM : c ⬝ᵥ y = M := by
      refine le_antisymm ?_ ?_
      · rw [← hwy, dotProduct_finset_sum_smul]
        calc ∑ x ∈ S, w x * (c ⬝ᵥ x)
            ≤ ∑ x ∈ S, w x * M := Finset.sum_le_sum fun x hxS ↦
              mul_le_mul_of_nonneg_left (hleM x hxS) (hw0 x hxS)
          _ = M := by rw [← Finset.sum_mul, hw1, one_mul]
      · rw [← hx₀M]
        exact hymax x₀ (subset_convexHull ℝ X hx₀.1)
    have hsum0 : ∑ x ∈ S, w x * (M - c ⬝ᵥ x) = 0 := by
      have hdot : c ⬝ᵥ y = ∑ x ∈ S, w x * (c ⬝ᵥ x) := by
        rw [← hwy, dotProduct_finset_sum_smul]
      have h1 : ∑ x ∈ S, w x * (M - c ⬝ᵥ x) = (∑ x ∈ S, w x) * M - ∑ x ∈ S, w x * (c ⬝ᵥ x) := by
        simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [h1, hw1, one_mul, ← hdot, hyM, sub_self]
    have hterm0 : ∀ x ∈ S, w x * (M - c ⬝ᵥ x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x hxS ↦
        mul_nonneg (hw0 x hxS) (sub_nonneg.mpr (hleM x hxS))).mp hsum0
    let S' : Finset (ι → ℝ) := S.filter (fun x ↦ c ⬝ᵥ x = M)
    have hS'_sub : (S' : Set (ι → ℝ)) ⊆ {x ∈ X | c ⬝ᵥ x = M} := by
      intro x hx
      simp only [S', Finset.coe_filter, Set.mem_ofPred_eq] at hx
      exact ⟨hSX ▸ hx.1, hx.2⟩
    refine convexHull_mono hS'_sub (Finset.mem_convexHull'.mpr
      ⟨w, fun x hx ↦ hw0 x (Finset.mem_of_mem_filter x hx), ?_, ?_⟩)
    · rw [← hw1]
      exact Finset.sum_subset (Finset.filter_subset _ S) fun x hxS hxnot ↦ by
        have hcne : c ⬝ᵥ x ≠ M := fun heq ↦ hxnot (Finset.mem_filter.mpr ⟨hxS, heq⟩)
        exact (mul_eq_zero.mp (hterm0 x hxS)).resolve_right (sub_ne_zero.mpr (Ne.symm hcne))
    · rw [← hwy]
      exact Finset.sum_subset (Finset.filter_subset _ S) fun x hxS hxnot ↦ by
        have hcne : c ⬝ᵥ x ≠ M := fun heq ↦ hxnot (Finset.mem_filter.mpr ⟨hxS, heq⟩)
        have hwz : w x = 0 :=
          (mul_eq_zero.mp (hterm0 x hxS)).resolve_right (sub_ne_zero.mpr (Ne.symm hcne))
        simp [hwz]
  · refine convexHull_min (fun x ⟨hxX, hmax⟩ ↦ ⟨subset_convexHull ℝ X hxX, ?_⟩)
      (convex_exposedFace c (convex_convexHull ℝ X))
    have hhalf_conv : Convex ℝ {z : ι → ℝ | c ⬝ᵥ z ≤ c ⬝ᵥ x} := by
      rw [show {z : ι → ℝ | c ⬝ᵥ z ≤ c ⬝ᵥ x} =
          (dotProductCLM c).supportingHalfspace (c ⬝ᵥ x) by
        rw [ContinuousLinearMap.supportingHalfspace_def]
        ext z
        simp [dotProductCLM_apply]]
      exact (dotProductCLM c).convex_supportingHalfspace (c ⬝ᵥ x)
    refine fun z hz ↦ convexHull_min (fun y hyY ↦ ?_) hhalf_conv hz
    have hSbdd : BddAbove ((c ⬝ᵥ ·) '' X) := (hXfin.image _).bddAbove
    rw [Set.mem_ofPred_eq, hmax]
    exact le_csSup hSbdd ⟨y, hyY, rfl⟩

/-- Taking the face exposed by `c` commutes with `convexHull ℝ` on any finite nonempty generating
set `X ⊆ (ι → ℝ)`. -/
theorem exposedFace_convexHull {ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}
    (hXfin : X.Finite) (hXne : X.Nonempty) (c : ι → ℝ) :
    exposedFace c (convexHull ℝ X) = convexHull ℝ (exposedFace c X) := by
  rw [exposedFace_convexHull_eq_sSup hXfin hXne c,
    exposedFace_eq_setOf_dotProduct_eq_sSup hXfin.isCompact hXne c]

/-- The vertex set `V(P)` of a subset `P ⊆ (ι → ℝ)`: points `v` such that `{v}` is a `0`-face of
`P`. -/
def vertexSet {ι : Type*} (P : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {v | Convex.IsKFace P 0 {v}}

/-- Definitional expansion of `vertexSet`. -/
theorem vertexSet_def {ι : Type*} (P : Set (ι → ℝ)) :
    vertexSet P = {v | Convex.IsKFace P 0 {v}} := rfl

/-- Membership characterization for `vertexSet`. -/
@[simp, grind =]
theorem mem_vertexSet_iff {ι : Type*} {P : Set (ι → ℝ)} {v : ι → ℝ} :
    v ∈ vertexSet P ↔ Convex.IsKFace P 0 {v} := Iff.rfl

/-- A point `v` belongs to `vertexSet P` if and only if `{v}` is a face of `P`. -/
theorem mem_vertexSet_iff_isFace_singleton {ι : Type*} {P : Set (ι → ℝ)} {v : ι → ℝ} :
    v ∈ vertexSet P ↔ Convex.IsFace P {v} := by
  rw [mem_vertexSet_iff, Convex.isKFace_iff]
  simp

/-- A point `v` belongs to `vertexSet P` if and only if `{v} = exposedFace c P` for some objective
`c : ι → ℝ`. -/
theorem mem_vertexSet_iff_exists_exposedFace_eq_singleton {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} {v : ι → ℝ} :
    v ∈ vertexSet P ↔ ∃ c : ι → ℝ, exposedFace c P = {v} := by
  rw [mem_vertexSet_iff_isFace_singleton, isFace_iff_exists_exposedFace (Set.singleton_nonempty v)]
  exact exists_congr fun _ ↦ eq_comm

/-- Every vertex of `P` belongs to `P`. -/
theorem vertexSet_subset {ι : Type*} (P : Set (ι → ℝ)) : vertexSet P ⊆ P := by
  intro v hv
  exact (mem_vertexSet_iff_isFace_singleton.mp hv).subset (mem_singleton v)

/-- For a convex polytope `P ⊆ (ι → ℝ)`, `vertexSet P` coincides with `P.extremePoints ℝ`. -/
theorem vertexSet_eq_extremePoints {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : Convex.IsPolytope P) :
    vertexSet P = P.extremePoints ℝ := by
  let _ := Fintype.ofFinite ι
  ext v
  rw [mem_vertexSet_iff_isFace_singleton, hP.isFace_iff_isExtreme (convex_singleton v),
    isExtreme_singleton]

/-- Every convex polytope in `ι → ℝ` has finitely many vertices. -/
theorem finite_vertexSet {ι : Type*} [Finite ι] {P : Set (ι → ℝ)} (hP : Convex.IsPolytope P) :
    (vertexSet P).Finite := by
  rw [vertexSet_eq_extremePoints hP]
  exact hP.extremePoints_finite

/-- Canonical `Fintype` instance on `vertexSet P` for a convex polytope `P`. -/
@[instance_reducible]
noncomputable def fintypeVertexSet {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : Convex.IsPolytope P) : Fintype (vertexSet P) :=
  (finite_vertexSet hP).fintype

/-- The closed line segment joining two distinct points in `ι → ℝ` has affine dimension `1`. -/
theorem affineDim_segment_of_ne {ι : Type*} {u v : ι → ℝ} (huv : u ≠ v) :
    Convex.affineDim (segment ℝ u v) = 1 := by
  have hspan : vectorSpan ℝ (segment ℝ u v) = Submodule.span ℝ {v - u} := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      obtain ⟨a₁, b₁, -, -, hab₁, rfl⟩ := hx
      obtain ⟨a₂, b₂, -, -, hab₂, rfl⟩ := hy
      have hdiff : (a₁ • u + b₁ • v) -ᵥ (a₂ • u + b₂ • v) = (b₁ - b₂) • (v - u) := by
        ext i
        simp only [vsub_eq_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have ha₁ : a₁ = 1 - b₁ := by linarith
        have ha₂ : a₂ = 1 - b₂ := by linarith
        rw [ha₁, ha₂]
        ring
      change (a₁ • u + b₁ • v) -ᵥ (a₂ • u + b₂ • v) ∈ Submodule.span ℝ {v - u}
      rw [hdiff]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      exact vsub_mem_vectorSpan ℝ (right_mem_segment ℝ u v) (left_mem_segment ℝ u v)
  rw [Convex.affineDim_def, hspan, finrank_span_singleton (sub_ne_zero.mpr huv.symm)]

/-- For distinct points `u ≠ v`, `segment ℝ u v` is an edge of `P` if and only if it is a face of
`P`. -/
theorem isEdge_segment_iff_isFace {ι : Type*} {P : Set (ι → ℝ)} {u v : ι → ℝ}
    (huv : u ≠ v) :
    Convex.IsEdge P (segment ℝ u v) ↔ Convex.IsFace P (segment ℝ u v) := by
  rw [Convex.isEdge_iff, Convex.isKFace_iff, affineDim_segment_of_ne huv]
  exact ⟨fun ⟨h, _, _⟩ ↦ h, fun h ↦ ⟨h, ⟨u, left_mem_segment ℝ u v⟩, rfl⟩⟩

/-- For distinct points `u ≠ v`, `segment ℝ u v` is an edge of `P` if and only if it is exposed by
some linear objective `c : ι → ℝ`. -/
theorem isEdge_segment_iff_exists_exposedFace {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    {u v : ι → ℝ} (huv : u ≠ v) :
    Convex.IsEdge P (segment ℝ u v) ↔ ∃ c : ι → ℝ, exposedFace c P = segment ℝ u v := by
  rw [isEdge_segment_iff_isFace huv,
    isFace_iff_exists_exposedFace ⟨u, left_mem_segment ℝ u v⟩]
  exact exists_congr fun _ ↦ eq_comm

/-- Every edge of a convex polytope `P ⊆ (ι → ℝ)` is the closed segment between two distinct
vertices of `P`. -/
theorem isEdge_iff_exists_vertices_segment {ι : Type*} [Finite ι] {P F : Set (ι → ℝ)}
    (hP : Convex.IsPolytope P) :
    Convex.IsEdge P F ↔
      ∃ u ∈ vertexSet P, ∃ v ∈ vertexSet P, u ≠ v ∧ F = segment ℝ u v ∧ Convex.IsFace P F := by
  let _ := Fintype.ofFinite ι
  constructor
  · rintro ⟨hFace, hFne, hdim⟩
    have hFeq : F = convexHull ℝ (P.extremePoints ℝ ∩ F) :=
      Convex.IsFace.eq_convexHull_extremePoints hP hFace
    let V : Set (ι → ℝ) := P.extremePoints ℝ ∩ F
    have hVfin : V.Finite := hP.extremePoints_finite.subset inter_subset_left
    have hnot_sub : ¬ V.Subsingleton := fun hsub ↦ by
      have hFsub : F.Subsingleton := by
        rw [hFeq]
        change (convexHull ℝ V).Subsingleton
        rcases V.eq_empty_or_nonempty with hV0 | ⟨x, hx⟩
        · rw [hV0, convexHull_empty]; exact subsingleton_empty
        · rw [show V = {x} from Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr (hsub hy hx))
            (Set.singleton_subset_iff.mpr hx), convexHull_singleton]
          exact subsingleton_singleton
      have h0 : Convex.affineDim F = 0 := Convex.affineDim_eq_zero_iff_subsingleton.mpr hFsub
      omega
    rw [Set.not_subsingleton_iff] at hnot_sub
    obtain ⟨u₀, hu₀V, v₀, hv₀V, huv₀⟩ := hnot_sub
    have hvsub_ne : v₀ - u₀ ≠ 0 := sub_ne_zero.mpr huv₀.symm
    have hspan_le : Submodule.span ℝ {v₀ - u₀} ≤ vectorSpan ℝ F := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact vsub_mem_vectorSpan ℝ hv₀V.2 hu₀V.2
    have hspan_eq : Submodule.span ℝ {v₀ - u₀} = vectorSpan ℝ F :=
      Submodule.eq_of_le_of_finrank_eq hspan_le
        (by rw [finrank_span_singleton hvsub_ne, ← Convex.affineDim_def, hdim])
    have hcoord : ∀ x ∈ F, ∃ t : ℝ, x = u₀ + t • (v₀ - u₀) := fun x hxF ↦ by
      have hmem : x - u₀ ∈ Submodule.span ℝ {v₀ - u₀} := by
        rw [hspan_eq]
        exact vsub_mem_vectorSpan ℝ hxF hu₀V.2
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
      exact ⟨t, (eq_add_of_sub_eq ht.symm).trans (add_comm _ _)⟩
    choose coord hcoord_eq using fun x : V ↦ hcoord x.1 x.2.2
    let _ : Fintype V := hVfin.fintype
    have hVne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨u₀, hu₀V⟩⟩
    obtain ⟨u, -, hu_min⟩ := Finset.exists_min_image Finset.univ coord hVne
    obtain ⟨v, -, hv_max⟩ := Finset.exists_max_image Finset.univ coord hVne
    have htu₀ : coord ⟨u₀, hu₀V⟩ = 0 := by
      have h := hcoord_eq ⟨u₀, hu₀V⟩
      have h0 : coord ⟨u₀, hu₀V⟩ • (v₀ - u₀) = 0 := by
        simpa using congrArg (· - u₀) h.symm
      exact (smul_eq_zero.mp h0).resolve_right hvsub_ne
    have htv₀ : coord ⟨v₀, hv₀V⟩ = 1 := by
      have h := hcoord_eq ⟨v₀, hv₀V⟩
      have h1 : (coord ⟨v₀, hv₀V⟩ - 1) • (v₀ - u₀) = 0 := by
        rw [sub_smul, one_smul]
        calc coord ⟨v₀, hv₀V⟩ • (v₀ - u₀) - (v₀ - u₀)
            = (u₀ + coord ⟨v₀, hv₀V⟩ • (v₀ - u₀)) - v₀ := by abel
          _ = v₀ - v₀ := by rw [← h]
          _ = 0 := sub_self v₀
      linarith [(smul_eq_zero.mp h1).resolve_right hvsub_ne]
    have hlt_uv : coord u < coord v := by
      have hle₁ := hu_min ⟨u₀, hu₀V⟩ (Finset.mem_univ _)
      have hle₂ := hv_max ⟨v₀, hv₀V⟩ (Finset.mem_univ _)
      linarith
    have huv_ne : u.1 ≠ v.1 := fun heq ↦ hlt_uv.ne (congrArg coord (Subtype.ext heq))
    have hV_sub_seg : V ⊆ segment ℝ u.1 v.1 := fun x hxV ↦ by
      let x' : V := ⟨x, hxV⟩
      have h1 : coord u ≤ coord x' := hu_min x' (Finset.mem_univ _)
      have h2 : coord x' ≤ coord v := hv_max x' (Finset.mem_univ _)
      let t : ℝ := (coord x' - coord u) / (coord v - coord u)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr hlt_uv).le
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt_uv)).mpr (sub_le_sub_right h2 _)
      refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, ?_⟩
      rw [hcoord_eq u, hcoord_eq v]
      conv_rhs => rw [show x = x'.1 from rfl, hcoord_eq x']
      have hlin : (1 - t) * coord u + t * coord v = coord x' := by
        dsimp [t]; field_simp; ring
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      linear_combination (v₀ i - u₀ i) * hlin
    have hF_eq_seg : F = segment ℝ u.1 v.1 := Subset.antisymm
      (hFeq ▸ convexHull_min hV_sub_seg (convex_segment u.1 v.1))
      (fun _ ⟨a, b, ha, hb, hab, hz⟩ ↦ hz ▸ hFace.convex hP.convex u.2.2 v.2.2 ha hb hab)
    rw [vertexSet_eq_extremePoints hP]
    exact ⟨u.1, u.2.1, v.1, v.2.1, huv_ne, hF_eq_seg, hFace⟩
  · rintro ⟨u, -, v, -, huv, rfl, hFace⟩
    exact (isEdge_segment_iff_isFace huv).mpr hFace

/-- The `1`-skeleton (graph) `G(P)` of a subset `P ⊆ (ι → ℝ)`: vertices are `0`-faces `vertexSet P`
and edges join distinct vertices whose connecting segment is a `1`-face of `P`. -/
def polytopeGraph {ι : Type*} (P : Set (ι → ℝ)) : SimpleGraph (vertexSet P) where
  Adj u v := (u : ι → ℝ) ≠ (v : ι → ℝ) ∧ Convex.IsEdge P (segment ℝ (u : ι → ℝ) (v : ι → ℝ))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [segment_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in `polytopeGraph P` holds iff the vertices are distinct and their segment is an edge
of `P`. -/
@[simp, grind =]
theorem polytopeGraph_adj_iff {ι : Type*} {P : Set (ι → ℝ)} {u v : vertexSet P} :
    (polytopeGraph P).Adj u v ↔
      (u : ι → ℝ) ≠ (v : ι → ℝ) ∧ Convex.IsEdge P (segment ℝ (u : ι → ℝ) (v : ι → ℝ)) := Iff.rfl

/-- Adjacency in `polytopeGraph P` holds iff the vertices are distinct and their segment is a face
of `P`. -/
theorem polytopeGraph_adj_iff_isFace {ι : Type*} {P : Set (ι → ℝ)}
    {u v : vertexSet P} :
    (polytopeGraph P).Adj u v ↔
      (u : ι → ℝ) ≠ (v : ι → ℝ) ∧ Convex.IsFace P (segment ℝ (u : ι → ℝ) (v : ι → ℝ)) :=
  and_congr_right fun huv ↦ isEdge_segment_iff_isFace huv

/-- Adjacency in `polytopeGraph P` holds iff the vertices are distinct and their segment is exposed
by some linear objective `c : ι → ℝ`. -/
theorem polytopeGraph_adj_iff_exists_exposedFace {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    {u v : vertexSet P} :
    (polytopeGraph P).Adj u v ↔
      (u : ι → ℝ) ≠ (v : ι → ℝ) ∧
        ∃ c : ι → ℝ, exposedFace c P = segment ℝ (u : ι → ℝ) (v : ι → ℝ) :=
  and_congr_right fun huv ↦ isEdge_segment_iff_exists_exposedFace huv

private def reindexLinearEquiv {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) : (ι₁ → ℝ) ≃ₗ[ℝ] (ι₂ → ℝ) :=
  LinearEquiv.piCongrLeft' ℝ (fun _ ↦ ℝ) e

private lemma coe_reindexLinearEquiv {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    (reindexLinearEquiv e : (ι₁ → ℝ) → (ι₂ → ℝ)) = Equiv.piCongrLeft' (fun _ ↦ ℝ) e := rfl

private lemma dotProduct_piCongrLeft' {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂)
    (c x : ι₁ → ℝ) :
    Equiv.piCongrLeft' (fun _ ↦ ℝ) e c ⬝ᵥ Equiv.piCongrLeft' (fun _ ↦ ℝ) e x = c ⬝ᵥ x := by
  simp only [dotProduct, Equiv.piCongrLeft'_apply]
  exact Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)

/-- Coordinate reindexing along `e : ι₁ ≃ ι₂` commutes with `exposedFace`. -/
theorem exposedFace_image_piCongrLeft' {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂)
    (c : ι₁ → ℝ) (P : Set (ι₁ → ℝ)) :
    exposedFace (Equiv.piCongrLeft' (fun _ ↦ ℝ) e c) (Equiv.piCongrLeft' (fun _ ↦ ℝ) e '' P) =
      Equiv.piCongrLeft' (fun _ ↦ ℝ) e '' exposedFace c P := by
  let φ := Equiv.piCongrLeft' (fun _ ↦ ℝ) e
  ext y
  constructor
  · rintro ⟨⟨x, hxP, rfl⟩, hmax⟩
    refine ⟨x, ⟨hxP, fun z hzP ↦ ?_⟩, rfl⟩
    have := hmax (φ z) ⟨z, hzP, rfl⟩
    simpa only [φ, dotProduct_piCongrLeft'] using this
  · rintro ⟨x, ⟨hxP, hmax⟩, rfl⟩
    refine ⟨⟨x, hxP, rfl⟩, ?_⟩
    rintro _ ⟨z, hzP, rfl⟩
    simpa only [φ, dotProduct_piCongrLeft'] using hmax z hzP

/-- Coordinate reindexing along `e : ι₁ ≃ ι₂` preserves `affineDim`. -/
theorem affineDim_image_piCongrLeft' {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (P : Set (ι₁ → ℝ)) :
    Convex.affineDim (Equiv.piCongrLeft' (fun _ ↦ ℝ) e '' P) = Convex.affineDim P := by
  rw [Convex.affineDim_def, Convex.affineDim_def, ← coe_reindexLinearEquiv e]
  have hspan : vectorSpan ℝ ((reindexLinearEquiv e : (ι₁ → ℝ) → (ι₂ → ℝ)) '' P) =
      (vectorSpan ℝ P).map (reindexLinearEquiv e).toLinearMap :=
    ((reindexLinearEquiv e).toAffineEquiv.toAffineMap.map_vectorSpan (s := P)).symm
  rw [hspan]
  exact LinearEquiv.finrank_map_eq (reindexLinearEquiv e) (vectorSpan ℝ P)

/-- Coordinate reindexing along `e : ι₁ ≃ ι₂` commutes with `vertexSet`. -/
theorem vertexSet_image_piCongrLeft' {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂] (e : ι₁ ≃ ι₂)
    (P : Set (ι₁ → ℝ)) :
    vertexSet (Equiv.piCongrLeft' (fun _ ↦ ℝ) e '' P) =
      Equiv.piCongrLeft' (fun _ ↦ ℝ) e '' vertexSet P := by
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  let φ := Equiv.piCongrLeft' (fun _ ↦ ℝ) e
  ext y
  rw [mem_vertexSet_iff_exists_exposedFace_eq_singleton]
  constructor
  · rintro ⟨c', hc'⟩
    obtain ⟨x, rfl⟩ : ∃ x, φ x = y := ⟨φ.symm y, φ.apply_symm_apply y⟩
    obtain ⟨c, rfl⟩ : ∃ c, φ c = c' := ⟨φ.symm c', φ.apply_symm_apply c'⟩
    rw [exposedFace_image_piCongrLeft'] at hc'
    refine ⟨x, mem_vertexSet_iff_exists_exposedFace_eq_singleton.mpr ⟨c, ?_⟩, rfl⟩
    have hinj := Set.image_injective.mpr φ.injective
    apply hinj
    simpa using hc'
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc⟩ := mem_vertexSet_iff_exists_exposedFace_eq_singleton.mp hx
    refine ⟨φ c, ?_⟩
    rw [exposedFace_image_piCongrLeft', hc, Set.image_singleton]

private lemma image_piCongrLeft'_segment {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (u v : ι₁ → ℝ) :
    Equiv.piCongrLeft' (fun _ ↦ ℝ) e '' segment ℝ u v =
      segment ℝ (Equiv.piCongrLeft' (fun _ ↦ ℝ) e u) (Equiv.piCongrLeft' (fun _ ↦ ℝ) e v) := by
  ext y
  constructor
  · rintro ⟨z, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    ext i
    rfl
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a • u + b • v, ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
    ext i
    rfl

/-- Graph isomorphism between `polytopeGraph P` and the `1`-skeleton of its coordinate-reindexed
image along `e : ι₁ ≃ ι₂`. -/
def polytopeGraphReindexIso {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂)
    (P : Set (ι₁ → ℝ)) :
    polytopeGraph P ≃g polytopeGraph (Equiv.piCongrLeft' (fun _ ↦ ℝ) e '' P) :=
  let φ := Equiv.piCongrLeft' (fun _ ↦ ℝ) e
  let eqv : vertexSet P ≃ vertexSet (φ '' P) :=
    { toFun := fun u ↦ ⟨φ u.1, by rw [vertexSet_image_piCongrLeft']; exact ⟨u.1, u.2, rfl⟩⟩
      invFun := fun v ↦ ⟨φ.symm v.1, by
        obtain ⟨x, hx, hxeq⟩ := (Set.ext_iff.mp (vertexSet_image_piCongrLeft' e P) v.1).mp v.2
        have hsymm : φ.symm v.1 = x := φ.symm_apply_eq.mpr hxeq.symm
        rw [hsymm]
        exact hx⟩
      left_inv := fun u ↦ Subtype.ext (φ.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (φ.apply_symm_apply v.1) }
  RelIso.mk eqv fun {u v} ↦ by
    rw [polytopeGraph_adj_iff_exists_exposedFace, polytopeGraph_adj_iff_exists_exposedFace]
    change φ u.1 ≠ φ v.1 ∧ (∃ c', exposedFace c' (φ '' P) = segment ℝ (φ u.1) (φ v.1)) ↔
      u.1 ≠ v.1 ∧ ∃ c, exposedFace c P = segment ℝ u.1 v.1
    refine and_congr φ.injective.ne_iff ⟨?_, ?_⟩
    · rintro ⟨c', hc'⟩
      obtain ⟨c, rfl⟩ : ∃ c, φ c = c' := ⟨φ.symm c', φ.apply_symm_apply c'⟩
      rw [exposedFace_image_piCongrLeft', ← image_piCongrLeft'_segment] at hc'
      exact ⟨c, Set.image_injective.mpr φ.injective hc'⟩
    · rintro ⟨c, hc⟩
      refine ⟨φ c, ?_⟩
      rw [exposedFace_image_piCongrLeft', hc, image_piCongrLeft'_segment]

/-- Coordinate reindexing along `e : ι₁ ≃ ι₂` preserves the edge-isoperimetric number of
`polytopeGraph P`. -/
theorem edgeIsoperimetric_polytopeGraph_image_piCongrLeft' {ι₁ ι₂ : Type*} [Finite ι₁]
    [Finite ι₂] (e : ι₁ ≃ ι₂) (P : Set (ι₁ → ℝ))
    [Fintype (vertexSet P)] [Fintype (vertexSet (Equiv.piCongrLeft' (fun _ ↦ ℝ) e '' P))] :
    (polytopeGraph (Equiv.piCongrLeft' (fun _ ↦ ℝ) e '' P)).edgeIsoperimetric =
      (polytopeGraph P).edgeIsoperimetric := by
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  exact (polytopeGraphReindexIso e P).edgeIsoperimetric_eq

end FacesAndSkeleton

/-! ### 3. `0/1`-Polytopes and the Mihail–Vazirani Conjecture -/

section ZeroOnePolytopes

/-- The Boolean hypercube `{0, 1}^ι` embedded in `ι → ℝ`. -/
def booleanCube (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, x i = 0 ∨ x i = 1}

/-- Definitional expansion of `booleanCube`. -/
theorem booleanCube_def (ι : Type*) :
    booleanCube ι = {x | ∀ i, x i = 0 ∨ x i = 1} := rfl

/-- Membership characterization for `booleanCube`. -/
@[simp, grind =]
theorem mem_booleanCube_iff {ι : Type*} {x : ι → ℝ} :
    x ∈ booleanCube ι ↔ ∀ i, x i = 0 ∨ x i = 1 := Iff.rfl

/-- For finite `ι`, `booleanCube ι` is finite. -/
theorem finite_booleanCube (ι : Type*) [Finite ι] : (booleanCube ι).Finite := by
  have heq : booleanCube ι = Set.univ.pi (fun _ : ι ↦ ({(0 : ℝ), (1 : ℝ)} : Set ℝ)) := by
    ext x
    simp [booleanCube]
  rw [heq]
  exact Set.Finite.pi fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert (0 : ℝ)

/-- A `0/1`-polytope in `ι → ℝ` is the convex hull of a nonempty subset of `booleanCube ι`. -/
def IsZeroOnePolytope {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  ∃ X : Set (ι → ℝ), X.Nonempty ∧ X ⊆ booleanCube ι ∧ P = convexHull ℝ X

/-- Definitional expansion of `IsZeroOnePolytope`. -/
theorem isZeroOnePolytope_def {ι : Type*} (P : Set (ι → ℝ)) :
    IsZeroOnePolytope P =
      (∃ X : Set (ι → ℝ), X.Nonempty ∧ X ⊆ booleanCube ι ∧ P = convexHull ℝ X) := rfl

/-- Characterization of `IsZeroOnePolytope`. -/
@[simp, grind =]
theorem isZeroOnePolytope_iff {ι : Type*} {P : Set (ι → ℝ)} :
    IsZeroOnePolytope P ↔
      ∃ X : Set (ι → ℝ), X.Nonempty ∧ X ⊆ booleanCube ι ∧ P = convexHull ℝ X := Iff.rfl

/-- Every `0/1`-polytope is nonempty. -/
theorem IsZeroOnePolytope.nonempty {ι : Type*} {P : Set (ι → ℝ)} (hP : IsZeroOnePolytope P) :
    P.Nonempty := by
  obtain ⟨X, hXne, -, rfl⟩ := hP
  exact hXne.convexHull

/-- Over a finite coordinate type `ι`, every `0/1`-polytope is a convex polytope. -/
theorem IsZeroOnePolytope.isPolytope {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsZeroOnePolytope P) : Convex.IsPolytope P := by
  classical
  obtain ⟨X, -, hX01, rfl⟩ := hP
  have hfin : X.Finite := (finite_booleanCube ι).subset hX01
  exact ⟨hfin.toFinset, by simp⟩

/-- None of the Boolean generators of a `0/1`-polytope is redundant: for any nonempty
`X ⊆ booleanCube ι`, `vertexSet (convexHull ℝ X) = X`. -/
theorem vertexSet_convexHull_of_subset_booleanCube {ι : Type*} [Finite ι] {X : Set (ι → ℝ)}
    (hXne : X.Nonempty) (hX01 : X ⊆ booleanCube ι) :
    vertexSet (convexHull ℝ X) = X := by
  let _ := Fintype.ofFinite ι
  have hXfin : X.Finite := (finite_booleanCube ι).subset hX01
  refine Subset.antisymm ?_ ?_
  · intro v hv
    obtain ⟨c, hc⟩ := mem_vertexSet_iff_exists_exposedFace_eq_singleton.mp hv
    rw [exposedFace_convexHull hXfin hXne c] at hc
    obtain ⟨x, hx⟩ := exposedFace_nonempty hXfin.isCompact hXne c
    have hxv : x = v := by
      have hxmem : x ∈ ({v} : Set (ι → ℝ)) := hc ▸ subset_convexHull ℝ _ hx
      exact mem_singleton_iff.mp hxmem
    exact hxv ▸ hx.1
  · intro v hvX
    let c : ι → ℝ := fun i ↦ 2 * v i - 1
    have hdiff : ∀ u ∈ X, c ⬝ᵥ v - c ⬝ᵥ u = ∑ i : ι, (v i - u i) ^ 2 := fun u huX ↦ by
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hX01 hvX i with hvi | hvi <;> rcases hX01 huX i with hui | hui
      · simp [c, hvi, hui]
      · simp [c, hvi, hui]
      · simp [c, hvi, hui]; norm_num
      · simp [c, hvi, hui]
    have hexpX : exposedFace c X = {v} := by
      rw [exposedFace_eq_singleton_iff hvX]
      intro u huX huv
      have hpos : 0 < ∑ i : ι, (v i - u i) ^ 2 := by
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, u i₀ ≠ v i₀ := Function.ne_iff.mp huv
        exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
          ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀.symm)⟩
      linarith [hdiff u huX]
    rw [mem_vertexSet_iff_exists_exposedFace_eq_singleton]
    refine ⟨c, ?_⟩
    rw [exposedFace_convexHull hXfin hXne c, hexpX, convexHull_singleton]

/-- The Mihail–Vazirani conjecture: every positive-dimensional `0/1`-polytope `P ⊆ (Fin d → ℝ)`
satisfies `h(G(P)) ≥ 1`. (Requiring `1 ≤ Convex.affineDim P` excludes `0`-dimensional singleton
polytopes, whose vertex set has size `1` so the cut-ratio infimum is over the empty set.) -/
def MihailVaziraniConjecture : Prop :=
  ∀ (d : ℕ) (P : Set (Fin d → ℝ)) [Fintype (vertexSet P)],
    IsZeroOnePolytope P → 1 ≤ Convex.affineDim P → 1 ≤ (polytopeGraph P).edgeIsoperimetric

/-- Definitional expansion of `MihailVaziraniConjecture`. -/
theorem mihailVaziraniConjecture_def :
    MihailVaziraniConjecture =
      (∀ (d : ℕ) (P : Set (Fin d → ℝ)) [Fintype (vertexSet P)],
        IsZeroOnePolytope P → 1 ≤ Convex.affineDim P →
          1 ≤ (polytopeGraph P).edgeIsoperimetric) := rfl

/-- Logical characterization of `MihailVaziraniConjecture`. -/
theorem mihailVaziraniConjecture_iff :
    MihailVaziraniConjecture ↔
      ∀ (d : ℕ) (P : Set (Fin d → ℝ)) [Fintype (vertexSet P)],
        IsZeroOnePolytope P → 1 ≤ Convex.affineDim P →
          1 ≤ (polytopeGraph P).edgeIsoperimetric := Iff.rfl

/-- Weakened polynomial Mihail–Vazirani conjecture: there exist `C > 0` and `k ∈ ℕ` such that
every positive-dimensional `0/1`-polytope `P` satisfies `h(G(P)) ≥ C / dim(P)^k`. -/
def InversePolyExpansionConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
    ∀ (d : ℕ) (P : Set (Fin d → ℝ)) [Fintype (vertexSet P)],
      IsZeroOnePolytope P → 1 ≤ Convex.affineDim P →
        C / (Convex.affineDim P : ℝ) ^ k ≤ (polytopeGraph P).edgeIsoperimetric

/-- Definitional expansion of `InversePolyExpansionConjecture`. -/
theorem inversePolyExpansionConjecture_def :
    InversePolyExpansionConjecture =
      (∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
        ∀ (d : ℕ) (P : Set (Fin d → ℝ)) [Fintype (vertexSet P)],
          IsZeroOnePolytope P → 1 ≤ Convex.affineDim P →
            C / (Convex.affineDim P : ℝ) ^ k ≤ (polytopeGraph P).edgeIsoperimetric) := rfl

/-- Logical characterization of `InversePolyExpansionConjecture`. -/
theorem inversePolyExpansionConjecture_iff :
    InversePolyExpansionConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
        ∀ (d : ℕ) (P : Set (Fin d → ℝ)) [Fintype (vertexSet P)],
          IsZeroOnePolytope P → 1 ≤ Convex.affineDim P →
            C / (Convex.affineDim P : ℝ) ^ k ≤ (polytopeGraph P).edgeIsoperimetric := Iff.rfl

/-- `MihailVaziraniConjecture` implies its inverse-polynomial weakening (`C = 1`, `k = 0`). -/
theorem MihailVaziraniConjecture.inversePolyExpansionConjecture
    (h : MihailVaziraniConjecture) : InversePolyExpansionConjecture :=
  ⟨1, zero_lt_one, 0, fun d P _ hP hdim ↦ by simpa using h d P hP hdim⟩

/-- Benchmark sanity check: the `1`-dimensional Boolean hypercube `[0, 1] ⊆ (Fin 1 → ℝ)` is a
`0/1`-polytope of affine dimension `1` whose `1`-skeleton has edge-isoperimetric number `1`. -/
theorem edgeIsoperimetric_polytopeGraph_booleanCube_fin_one :
    ∃ (h01 : IsZeroOnePolytope (convexHull ℝ (booleanCube (Fin 1)))),
      Convex.affineDim (convexHull ℝ (booleanCube (Fin 1))) = 1 ∧
      @SimpleGraph.edgeIsoperimetric _ (fintypeVertexSet h01.isPolytope)
        (polytopeGraph (convexHull ℝ (booleanCube (Fin 1)))) = 1 := by
  let P : Set (Fin 1 → ℝ) := convexHull ℝ (booleanCube (Fin 1))
  let v₀ : Fin 1 → ℝ := fun _ ↦ 0
  let v₁ : Fin 1 → ℝ := fun _ ↦ 1
  have hv₀ : v₀ ∈ booleanCube (Fin 1) := fun _ ↦ Or.inl rfl
  have hv₁ : v₁ ∈ booleanCube (Fin 1) := fun _ ↦ Or.inr rfl
  have hcube_eq : booleanCube (Fin 1) = {v₀, v₁} := by
    ext x
    simp only [mem_booleanCube_iff, Fin.forall_fin_one, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (h0 | h1)
      · left; ext i; fin_cases i; exact h0
      · right; ext i; fin_cases i; exact h1
    · rintro (rfl | rfl) <;> simp [v₀, v₁]
  have hne01 : v₀ ≠ v₁ := fun h ↦ by have := congrFun h 0; norm_num [v₀, v₁] at this
  have hP_seg : P = segment ℝ v₀ v₁ := by
    dsimp [P]
    rw [hcube_eq, convexHull_pair]
  have h01 : IsZeroOnePolytope P := ⟨booleanCube (Fin 1), ⟨v₀, hv₀⟩, Subset.rfl, rfl⟩
  have hdim : Convex.affineDim P = 1 := by
    rw [hP_seg]
    exact affineDim_segment_of_ne hne01
  have hvert : vertexSet P = {v₀, v₁} := by
    dsimp [P]
    rw [vertexSet_convexHull_of_subset_booleanCube ⟨v₀, hv₀⟩ Subset.rfl, hcube_eq]
  have hv₀_mem : v₀ ∈ vertexSet P := by rw [hvert]; exact Or.inl rfl
  have hv₁_mem : v₁ ∈ vertexSet P := by rw [hvert]; exact Or.inr rfl
  let eqv : Fin 2 ≃ vertexSet P :=
    { toFun := fun i ↦ if i = 0 then ⟨v₀, hv₀_mem⟩ else ⟨v₁, hv₁_mem⟩
      invFun := fun u ↦ if (u : Fin 1 → ℝ) 0 = 0 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [v₀, v₁]
      right_inv := fun ⟨u, hu⟩ ↦ by
        rcases hvert ▸ hu with rfl | rfl <;> ext <;> simp [v₀, v₁] }
  have heqv0 : (eqv 0 : Fin 1 → ℝ) = v₀ := rfl
  have heqv1 : (eqv 1 : Fin 1 → ℝ) = v₁ := rfl
  let iso : (⊤ : SimpleGraph (Fin 2)) ≃g polytopeGraph P :=
    RelIso.mk eqv fun {i j} ↦ by
      fin_cases i <;> fin_cases j
      · simp
      · rw [polytopeGraph_adj_iff_exists_exposedFace]
        change (eqv 0 : Fin 1 → ℝ) ≠ (eqv 1 : Fin 1 → ℝ) ∧
          (∃ c, exposedFace c P = segment ℝ (eqv 0 : Fin 1 → ℝ) (eqv 1 : Fin 1 → ℝ)) ↔
          (0 : Fin 2) ≠ 1
        rw [heqv0, heqv1]
        exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hne01, 0, by rw [exposedFace_zero, hP_seg]⟩⟩
      · rw [polytopeGraph_adj_iff_exists_exposedFace]
        change (eqv 1 : Fin 1 → ℝ) ≠ (eqv 0 : Fin 1 → ℝ) ∧
          (∃ c, exposedFace c P = segment ℝ (eqv 1 : Fin 1 → ℝ) (eqv 0 : Fin 1 → ℝ)) ↔
          (1 : Fin 2) ≠ 0
        rw [heqv0, heqv1]
        exact ⟨fun _ ↦ by decide,
          fun _ ↦ ⟨hne01.symm, 0, by rw [exposedFace_zero, hP_seg, segment_symm]⟩⟩
      · simp
  have hiso := @SimpleGraph.Iso.edgeIsoperimetric_eq (Fin 2) (vertexSet P) inferInstance
    (fintypeVertexSet h01.isPolytope) ⊤ (polytopeGraph P) iso
  exact ⟨h01, hdim, hiso.trans PaperLib.SimpleGraph.edgeIsoperimetric_top_fin_two⟩

end ZeroOnePolytopes

end Papers.arxiv_2608_01870
