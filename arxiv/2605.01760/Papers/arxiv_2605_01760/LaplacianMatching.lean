module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian M. Cioabă, LeLe Liu, Yi Wang,
   "Two-place Laplacian matching root integral variations are impossible", arXiv:2605.01760 (v1),
   https://arxiv.org/abs/2605.01760v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Interlacing.Wagner
public import PaperLib.Combinatorics.MatchingEnumeration.HeilmannLieb
public import Mathlib.Combinatorics.SimpleGraph.Operations

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Laplacian Matching Polynomials, Real Nonnegative Roots, and Edge-Addition Interlacing

This module formalizes the foundational matching-polynomial and Laplacian-matching-polynomial
identities from the introduction of Cioabă, Liu, and Wang (`arXiv:2605.01760v1`) in Lean with
standard axioms: the all-matchings expansion of the matching polynomial, the vertex-weighted
matching polynomial `weightedMatchingPoly` with its deletion/weight-shift/edge-addition
recurrences, Heilmann–Lieb real-rootedness and vertex-deletion Brändén interlacing, Mohammadian's
root nonnegativity theorem when weights dominate vertex degrees, the Laplacian matching polynomial
`laplacianMatchingPoly` and its descending roots `laplacianMatchingRoot`, the Wan–Wang–Mohammadian
edge-addition interlacing inequalities, Vieta's root-sum identity, and concrete nontrivial
witnesses on `Fin 2`.

## Main declarations

* `Papers.arxiv_2605_01760.uncoveredFinset`, `Papers.arxiv_2605_01760.allMatchings`,
  `Papers.arxiv_2605_01760.sum_allMatchings_eq_sum_edgeMatchingCount`,
  `Papers.arxiv_2605_01760.matchingPoly_eq_sum_allMatchings`:
  uncovered vertex finset, finset of all matchings of a finite simple graph, and the matching
  polynomial expansion over all matchings and by matching size.
* `Papers.arxiv_2605_01760.weightedMatchingPoly`,
  `Papers.arxiv_2605_01760.weightedMatchingPoly_eq_X_sub_C_mul_induce_sub_sum_neighbors`,
  `Papers.arxiv_2605_01760.weightedMatchingPoly_update_add`,
  `Papers.arxiv_2605_01760.weightedMatchingPoly_sup_edge`,
  `Papers.arxiv_2605_01760.splits_weightedMatchingPoly`,
  `Papers.arxiv_2605_01760.brandenInterlaces_weightedMatchingPoly_induce`,
  `Papers.arxiv_2605_01760.nonneg_of_mem_roots_weightedMatchingPoly`:
  vertex-weighted matching polynomial, structural recurrences, Heilmann–Lieb real-rootedness,
  vertex-deletion interlacing, and Mohammadian's root nonnegativity under degree-dominating
  weights.
* `Papers.arxiv_2605_01760.laplacianMatchingPoly`,
  `Papers.arxiv_2605_01760.nonneg_of_mem_roots_laplacianMatchingPoly`,
  `Papers.arxiv_2605_01760.laplacianMatchingRoot`,
  `Papers.arxiv_2605_01760.laplacianMatchingRoot_antitone`,
  `Papers.arxiv_2605_01760.laplacianMatchingRoot_nonneg`:
  Laplacian matching polynomial and its nonincreasing nonnegative real roots.
* `Papers.arxiv_2605_01760.laplacianMatchingPoly_sup_edge`,
  `Papers.arxiv_2605_01760.brandenInterlaces_laplacianMatchingPoly_sup_edge`,
  `Papers.arxiv_2605_01760.laplacianMatchingRoot_le_sup_edge`,
  `Papers.arxiv_2605_01760.laplacianMatchingRoot_sup_edge_succ_le`,
  `Papers.arxiv_2605_01760.sum_laplacianMatchingRoot_eq_sum_degree`,
  `Papers.arxiv_2605_01760.sum_laplacianMatchingRoot_eq_two_mul_card_edgeFinset`,
  `Papers.arxiv_2605_01760.sum_laplacianMatchingRoot_sup_edge`:
  edge-addition polynomial identity, Wan–Wang–Mohammadian root interlacing, and Vieta's root-sum
  and edge-addition root-sum formulas.

## Source correspondence

`LMRIV-wang0503.tex`, Section 1:
* `\label{eq:matching}`: `matchingPoly_eq_sum_allMatchings`,
  `sum_allMatchings_eq_sum_edgeMatchingCount`.
* `\label{eq:LMdef}`: `laplacianMatchingPoly`, `laplacianMatchingPoly_eq_sum_allMatchings`,
  `nonneg_of_mem_roots_laplacianMatchingPoly`, `laplacianMatchingRoot`,
  `laplacianMatchingRoot_antitone`, `laplacianMatchingRoot_nonneg`.
* `\label{eq:interlacing}`: `brandenInterlaces_laplacianMatchingPoly_sup_edge`,
  `hasInterlacingRoots_laplacianMatchingPoly_sup_edge`, `laplacianMatchingRoot_le_sup_edge`,
  `laplacianMatchingRoot_sup_edge_succ_le`, `laplacianMatchingRoot_le_sup_fromEdgeSet`,
  `laplacianMatchingRoot_sup_fromEdgeSet_succ_le`.
* `\label{eq:sumroots}`: `sum_roots_laplacianMatchingPoly_eq_sum_degree`,
  `sum_laplacianMatchingRoot_eq_sum_degree`,
  `sum_laplacianMatchingRoot_eq_two_mul_card_edgeFinset`,
  `sum_laplacianMatchingRoot_sup_edge`, `sum_laplacianMatchingRoot_sup_fromEdgeSet`.

## Formalization Notes

None.
-/

public section

open scoped Finset Polynomial

namespace Papers.arxiv_2605_01760

/-! ### 1. All-Matchings Finset and Matching Polynomial Expansion -/

section AllMatchings

/-- The finset `V \ V(M)` of vertices of `V` not incident to any edge in `M`. -/
noncomputable def uncoveredFinset {V : Type*} [Fintype V] (M : Finset (Sym2 V)) : Finset V :=
  @Finset.filter V (fun v ↦ ∀ e ∈ M, v ∉ e) (Classical.decPred _) Finset.univ

theorem uncoveredFinset_def {V : Type*} [Fintype V] (M : Finset (Sym2 V)) :
    uncoveredFinset M =
      @Finset.filter V (fun v ↦ ∀ e ∈ M, v ∉ e) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_uncoveredFinset_iff {V : Type*} [Fintype V] {M : Finset (Sym2 V)} {v : V} :
    v ∈ uncoveredFinset M ↔ ∀ e ∈ M, v ∉ e := by
  simp [uncoveredFinset_def]

@[simp]
theorem uncoveredFinset_empty {V : Type*} [Fintype V] :
    uncoveredFinset (∅ : Finset (Sym2 V)) = Finset.univ := by
  ext v; simp

/-- The finset `\mathcal{M}(G)` of all matchings (as edge finsets) of a finite simple graph `G`. -/
noncomputable def allMatchings {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset (Sym2 V)) :=
  let _ := Classical.decEq V
  @Finset.filter (Finset (Sym2 V)) (fun M ↦ G.IsMatchingSet (M : Set (Sym2 V)))
    (Classical.decPred _) Finset.univ

theorem allMatchings_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    allMatchings G =
      (let _ := Classical.decEq V
      @Finset.filter (Finset (Sym2 V)) (fun M ↦ G.IsMatchingSet (M : Set (Sym2 V)))
        (Classical.decPred _) Finset.univ) := by rfl

@[simp, grind =]
theorem mem_allMatchings_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} :
    M ∈ allMatchings G ↔ G.IsMatchingSet (M : Set (Sym2 V)) := by
  rw [allMatchings_def]
  exact @Finset.mem_filter _ _ (Classical.decPred _)
    (@Finset.univ (Finset (Sym2 V)) (by let _ := Classical.decEq V; infer_instance)) M |>.trans
    (and_iff_right (@Finset.mem_univ _ (by let _ := Classical.decEq V; infer_instance) M))

/-- The empty edge finset belongs to `allMatchings G`. -/
theorem empty_mem_allMatchings {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∅ ∈ allMatchings G := by
  rw [mem_allMatchings_iff]; simp

/-- Every matching `M` of `G` leaves `#(uncoveredFinset M) = |V| - 2|M|` uncovered vertices,
stated in subtraction-free additive form `#(uncoveredFinset M) + 2 * #M = Fintype.card V`. -/
theorem card_uncoveredFinset_add_two_mul {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : M ∈ allMatchings G) :
    #(uncoveredFinset M) + 2 * #M = Fintype.card V := by
  classical
  have hkm : G.IsKMatching (2 * #M) M :=
    G.isEdgeMatching_iff_isKMatching.mp
      ((G.isEdgeMatching_iff_isMatchingSet #M M).mpr ⟨mem_allMatchings_iff.mp hM, rfl⟩)
  have heq : uncoveredFinset M = Finset.univ \ M.biUnion Sym2.toFinset := by
    ext v
    simp only [mem_uncoveredFinset_iff, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Sym2.mem_toFinset, not_exists, not_and]
  rw [heq, ← hkm.card_biUnion]
  exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)

/-- Every matching `M` of `G` satisfies `2 * #M ≤ Fintype.card V`. -/
theorem two_mul_card_le_of_mem_allMatchings {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : M ∈ allMatchings G) :
    2 * #M ≤ Fintype.card V := by
  linarith [card_uncoveredFinset_add_two_mul hM]

/-- The number of uncovered vertices of a matching `M ∈ allMatchings G` equals `|V| - 2 * #M`. -/
theorem card_uncoveredFinset_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : M ∈ allMatchings G) :
    #(uncoveredFinset M) = Fintype.card V - 2 * #M := by
  have h := card_uncoveredFinset_add_two_mul hM; omega

/-- Filtering `allMatchings G` by cardinality `ℓ` recovers `G.edgeMatchings ℓ`. -/
theorem filter_card_allMatchings_eq_edgeMatchings {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ℓ : ℕ) :
    (allMatchings G).filter (fun M ↦ #M = ℓ) = G.edgeMatchings ℓ := by
  ext M
  simp [SimpleGraph.mem_edgeMatchings_iff, SimpleGraph.isEdgeMatching_iff_isMatchingSet]

/-- Partition of `allMatchings G` by matching cardinality `ℓ ∈ range (|V| / 2 + 1)`. -/
theorem allMatchings_eq_biUnion_edgeMatchings {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    allMatchings G =
      (Finset.range (Fintype.card V / 2 + 1)).biUnion (fun ℓ ↦ G.edgeMatchings ℓ) := by
  ext M
  simp only [Finset.mem_biUnion, Finset.mem_range, SimpleGraph.mem_edgeMatchings_iff,
    SimpleGraph.isEdgeMatching_iff_isMatchingSet]
  refine ⟨fun hM ↦ ⟨#M, ?_, mem_allMatchings_iff.mp hM, rfl⟩,
    fun ⟨_, _, hM, _⟩ ↦ mem_allMatchings_iff.mpr hM⟩
  have hle := two_mul_card_le_of_mem_allMatchings hM; omega

/-- Fiberwise decomposition of any sum over `allMatchings G` by matching size
`ℓ ∈ range (|V| / 2 + 1)`. -/
theorem sum_allMatchings_eq_sum_range_edgeMatchings {V : Type*} [Fintype V] [DecidableEq V]
    {β : Type*} [AddCommMonoid β] (G : SimpleGraph V) (f : Finset (Sym2 V) → β) :
    ∑ M ∈ allMatchings G, f M =
      ∑ ℓ ∈ Finset.range (Fintype.card V / 2 + 1), ∑ M ∈ G.edgeMatchings ℓ, f M := by
  rw [allMatchings_eq_biUnion_edgeMatchings, Finset.sum_biUnion]
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun M hMi hMj ↦ hij ?_
  have hi := ((G.isEdgeMatching_iff_isMatchingSet i M).mp (G.mem_edgeMatchings_iff.mp hMi)).2
  have hj := ((G.isEdgeMatching_iff_isMatchingSet j M).mp (G.mem_edgeMatchings_iff.mp hMj)).2
  exact hi.symm.trans hj

/-- Expansion of the all-matchings polynomial sum by matching size `j ∈ range (|V| / 2 + 1)` in
terms of `G.edgeMatchingCount j`. -/
theorem sum_allMatchings_eq_sum_edgeMatchingCount {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∑ M ∈ allMatchings G,
      Polynomial.C ((-1 : ℝ) ^ #M) * Polynomial.X ^ #(uncoveredFinset M)) =
    ∑ j ∈ Finset.range (Fintype.card V / 2 + 1),
      Polynomial.C ((-1 : ℝ) ^ j * (G.edgeMatchingCount j : ℝ)) *
        Polynomial.X ^ (Fintype.card V - 2 * j) := by
  classical
  rw [sum_allMatchings_eq_sum_range_edgeMatchings]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr : ∑ M ∈ G.edgeMatchings j,
      Polynomial.C ((-1 : ℝ) ^ #M) * Polynomial.X ^ #(uncoveredFinset M) =
      ∑ _M ∈ G.edgeMatchings j,
        Polynomial.C ((-1 : ℝ) ^ j) * Polynomial.X ^ (Fintype.card V - 2 * j) := by
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    obtain ⟨hMset, hcard⟩ :=
      (G.isEdgeMatching_iff_isMatchingSet j M).mp (G.mem_edgeMatchings_iff.mp hM)
    rw [card_uncoveredFinset_eq (mem_allMatchings_iff.mpr hMset), hcard]
  rw [hcongr, Finset.sum_const, ← G.edgeMatchingCount_eq_card_edgeMatchings, nsmul_eq_mul,
    ← Polynomial.C_eq_natCast, map_mul]
  ring

/-- The matching polynomial `G.matchingPoly` equals the signed monomial sum over all matchings
`M ∈ allMatchings G` weighted by `X ^ #(uncoveredFinset M)`. -/
theorem matchingPoly_eq_sum_allMatchings {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (∑ M ∈ allMatchings G,
      Polynomial.C ((-1 : ℝ) ^ #M) * Polynomial.X ^ #(uncoveredFinset M)) =
    G.matchingPoly := by
  rw [sum_allMatchings_eq_sum_edgeMatchingCount, G.matchingPoly_eq_sum_edgeMatchingCount]

end AllMatchings

/-! ### 2. Vertex-Weighted Matching Polynomial, Recurrences, and Root Location -/

section WeightedMatchingPoly

/-- The vertex-weighted matching polynomial
`P(G, w)(x) = ∑_{M ∈ \mathcal{M}(G)} (-1)^{|M|} ∏_{v ∈ V \ V(M)} (x - w(v))`. -/
noncomputable def weightedMatchingPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) : ℝ[X] :=
  ∑ M ∈ allMatchings G,
    Polynomial.C ((-1 : ℝ) ^ #M) *
      ∏ v ∈ uncoveredFinset M, (Polynomial.X - Polynomial.C (w v))

theorem weightedMatchingPoly_def {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) :
    weightedMatchingPoly G w =
      ∑ M ∈ allMatchings G,
        Polynomial.C ((-1 : ℝ) ^ #M) *
          ∏ v ∈ uncoveredFinset M, (Polynomial.X - Polynomial.C (w v)) := by rfl

@[simp]
theorem weightedMatchingPoly_zero_weights {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    weightedMatchingPoly G 0 = G.matchingPoly := by
  rw [weightedMatchingPoly_def, ← matchingPoly_eq_sum_allMatchings]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Graph isomorphism invariance of `weightedMatchingPoly` under pullback of vertex weights. -/
theorem weightedMatchingPoly_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (w : W → ℝ) :
    weightedMatchingPoly G (w ∘ e) = weightedMatchingPoly H w := by
  rw [weightedMatchingPoly_def, weightedMatchingPoly_def]
  let emb := e.toEquiv.toEmbedding.sym2Map
  let embInv := e.symm.toEquiv.toEmbedding.sym2Map
  refine Finset.sum_bij (fun M _ ↦ M.map emb) ?_ (fun _ _ _ _ h ↦ Finset.map_injective emb h)
    ?_ ?_
  · intro M hM
    rw [mem_allMatchings_iff, Finset.coe_map]
    simpa [emb, Function.Embedding.sym2Map_apply] using
      (e.isMatchingSet_image_iff (M : Set (Sym2 V))).mpr (mem_allMatchings_iff.mp hM)
  · intro N hN
    refine ⟨N.map embInv, ?_, by rw [Finset.map_map]; ext a; simp [emb, embInv, Sym2.map_map]⟩
    rw [mem_allMatchings_iff, Finset.coe_map]
    simpa [embInv, Function.Embedding.sym2Map_apply] using
      (e.symm.isMatchingSet_image_iff (N : Set (Sym2 W))).mpr (mem_allMatchings_iff.mp hN)
  · intro M _
    rw [Finset.card_map]; congr 1
    refine Finset.prod_bij (fun v _ ↦ e v) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_ (fun _ _ ↦ rfl)
    · intro v hv
      rw [mem_uncoveredFinset_iff] at hv ⊢
      intro a' ha' hmem
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ha'
      obtain ⟨u, hu, heq⟩ := Sym2.mem_map.mp hmem
      exact hv a ha (e.injective heq ▸ hu)
    · intro u hu
      refine ⟨e.symm u, mem_uncoveredFinset_iff.mpr fun a ha hmem ↦ ?_, e.apply_symm_apply u⟩
      exact mem_uncoveredFinset_iff.mp hu (emb a) (Finset.mem_map_of_mem emb ha)
        (Sym2.mem_map.mpr ⟨e.symm u, hmem, e.apply_symm_apply u⟩)

private lemma weightedMatchingPoly_eq_prod_add_erase {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) :
    weightedMatchingPoly G w =
      (∏ v : V, (Polynomial.X - Polynomial.C (w v))) +
        ∑ M ∈ (allMatchings G).erase ∅,
          Polynomial.C ((-1 : ℝ) ^ #M) *
            ∏ v ∈ uncoveredFinset M, (Polynomial.X - Polynomial.C (w v)) := by
  rw [weightedMatchingPoly_def, ← Finset.add_sum_erase _ _ (empty_mem_allMatchings G)]
  simp

private lemma coeff_erase_empty_eq_zero_of_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) {k : ℕ} (hk : Fintype.card V ≤ k + 1) :
    (∑ M ∈ (allMatchings G).erase ∅,
      Polynomial.C ((-1 : ℝ) ^ #M) *
        ∏ v ∈ uncoveredFinset M, (Polynomial.X - Polynomial.C (w v))).coeff k = 0 := by
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun M hM ↦ ?_
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hM
  have h1 : 1 ≤ #M := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have hcard := card_uncoveredFinset_add_two_mul hmem
  have hdeg : (∏ v ∈ uncoveredFinset M, (Polynomial.X - Polynomial.C (w v))).natDegree < k := by
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]; omega
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]

/-- The natural degree of `weightedMatchingPoly G w` equals `Fintype.card V`. -/
@[simp]
theorem natDegree_weightedMatchingPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) :
    (weightedMatchingPoly G w).natDegree = Fintype.card V := by
  classical
  have hmain : (∏ v : V, (Polynomial.X - Polynomial.C (w v))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun v _ ↦ Polynomial.monic_X_sub_C (w v)
  have hdmain : (∏ v : V, (Polynomial.X - Polynomial.C (w v))).natDegree = Fintype.card V := by
    simp
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [weightedMatchingPoly_eq_prod_add_erase, Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdmain ▸ hk),
      coeff_erase_empty_eq_zero_of_ge G w (by omega), add_zero]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [weightedMatchingPoly_eq_prod_add_erase, Polynomial.coeff_add,
      coeff_erase_empty_eq_zero_of_ge G w (by omega), add_zero, ← hdmain, ← Polynomial.leadingCoeff,
      hmain.leadingCoeff]
    exact one_ne_zero

/-- For every finite simple graph `G` and weight function `w`, `weightedMatchingPoly G w` is
monic. -/
theorem monic_weightedMatchingPoly {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) :
    (weightedMatchingPoly G w).Monic := by
  classical
  have hmain : (∏ v : V, (Polynomial.X - Polynomial.C (w v))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun v _ ↦ Polynomial.monic_X_sub_C (w v)
  have hdmain : (∏ v : V, (Polynomial.X - Polynomial.C (w v))).natDegree = Fintype.card V := by
    simp
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_weightedMatchingPoly,
    weightedMatchingPoly_eq_prod_add_erase, Polynomial.coeff_add,
    coeff_erase_empty_eq_zero_of_ge G w (by omega), add_zero, ← hdmain, ← Polynomial.leadingCoeff,
    hmain.leadingCoeff]

/-- Subleading coefficient of `weightedMatchingPoly G w`: when `1 ≤ Fintype.card V`, the
coefficient of `X ^ (|V| - 1)` equals `- ∑ v : V, w v`. -/
theorem coeff_weightedMatchingPoly_card_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (hn : 1 ≤ Fintype.card V) :
    (weightedMatchingPoly G w).coeff (Fintype.card V - 1) = - ∑ v : V, w v := by
  classical
  rw [weightedMatchingPoly_eq_prod_add_erase, Polynomial.coeff_add,
    coeff_erase_empty_eq_zero_of_ge G w (by omega), add_zero]
  simpa using Polynomial.prod_X_sub_C_coeff_card_pred (Finset.univ : Finset V) w
    (by rw [Finset.card_univ]; omega)

/-- Next-highest coefficient of `weightedMatchingPoly G w` (valid even when `V` is empty). -/
theorem nextCoeff_weightedMatchingPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) :
    (weightedMatchingPoly G w).nextCoeff = - ∑ v : V, w v := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    have h1 : weightedMatchingPoly G w = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero (monic_weightedMatchingPoly G w)
        (by rw [natDegree_weightedMatchingPoly, h0])
    simp [h1, Polynomial.nextCoeff]
  · rw [Polynomial.nextCoeff_of_natDegree_pos (by rw [natDegree_weightedMatchingPoly]; exact hpos),
      natDegree_weightedMatchingPoly, coeff_weightedMatchingPoly_card_sub_one G w hpos]

private lemma isMatchingSet_map_subtype {V : Type*} {P : V → Prop} {G : SimpleGraph V}
    {N : Finset (Sym2 {x : V | P x})}
    (hN : (G.induce {x : V | P x}).IsMatchingSet (N : Set (Sym2 {x : V | P x}))) :
    G.IsMatchingSet
      ((N.map (Function.Embedding.subtype P).sym2Map : Finset (Sym2 V)) : Set (Sym2 V)) := by
  refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_⟩
  · rw [Finset.coe_map] at he; obtain ⟨a, ha, rfl⟩ := he
    have hadj := hN.1 ha; induction a using Sym2.ind with | _ x y => exact hadj
  · rw [Finset.coe_map] at h₁ h₂
    obtain ⟨a₁, ha₁, rfl⟩ := h₁; obtain ⟨a₂, ha₂, rfl⟩ := h₂
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨x₁, hx₁, rfl⟩ := Sym2.mem_map.mp hz₁
    obtain ⟨x₂, hx₂, hx_eq⟩ := Sym2.mem_map.mp hz₂
    exact Set.disjoint_left.mp
      (hN.2 ha₁ ha₂ fun h ↦ hne (congrArg _ h)) hx₁ (Subtype.ext hx_eq ▸ hx₂)

private lemma isMatchingSet_preimage_subtype {V : Type*} {P : V → Prop} {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    (G.induce {x : V | P x}).IsMatchingSet
      ((M.preimage (Function.Embedding.subtype P).sym2Map
        (Function.Embedding.subtype P).sym2Map.injective.injOn :
          Finset (Sym2 {x : V | P x})) : Set (Sym2 {x : V | P x})) := by
  refine ⟨fun a ha ↦ ?_, fun a₁ h₁ a₂ h₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
  · have hadj := hM.1 (Finset.mem_preimage.mp ha)
    induction a using Sym2.ind with | _ x y => exact hadj
  · exact Set.disjoint_left.mp
      (hM.2 (Finset.mem_preimage.mp h₁) (Finset.mem_preimage.mp h₂)
        fun h ↦ hne ((Function.Embedding.subtype P).sym2Map.injective h))
      (Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩) (Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩)

private lemma map_preimage_subtype_sym2 {V : Type*} {P : V → Prop} {M : Finset (Sym2 V)}
    (hP : ∀ e ∈ M, ∀ x ∈ e, P x) :
    (M.preimage (Function.Embedding.subtype P).sym2Map
        (Function.Embedding.subtype P).sym2Map.injective.injOn).map
      (Function.Embedding.subtype P).sym2Map = M := by
  ext e; simp only [Finset.mem_map, Finset.mem_preimage]
  refine ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun he ↦ ?_⟩
  induction e using Sym2.ind with | _ a b =>
    exact ⟨s(⟨a, hP _ he a (Sym2.mem_mk_left a b)⟩, ⟨b, hP _ he b (Sym2.mem_mk_right a b)⟩),
      he, rfl⟩

private lemma sum_filter_mem_uncoveredFinset_erase {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (f : V → ℝ[X]) :
    (∑ M ∈ (allMatchings G).filter (fun M ↦ v ∈ uncoveredFinset M),
      Polynomial.C ((-1 : ℝ) ^ #M) * ∏ y ∈ (uncoveredFinset M).erase v, f y) =
    ∑ N ∈ allMatchings (G.induce {x : V | x ≠ v}),
      Polynomial.C ((-1 : ℝ) ^ #N) * ∏ x ∈ uncoveredFinset N, f x.1 := by
  let inc : {x : V | x ≠ v} ↪ V := Function.Embedding.subtype _
  refine (Finset.sum_bij (fun N _ ↦ N.map inc.sym2Map) ?_
    (fun _ _ _ _ h ↦ Finset.map_injective _ h) ?_ ?_).symm
  · intro N hN
    refine Finset.mem_filter.mpr
      ⟨mem_allMatchings_iff.mpr (isMatchingSet_map_subtype (mem_allMatchings_iff.mp hN)),
        mem_uncoveredFinset_iff.mpr fun e he hv ↦ ?_⟩
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp he; obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hv
    exact x.2 hx
  · intro M hM
    obtain ⟨hM_mem, hv_unc⟩ := Finset.mem_filter.mp hM
    exact ⟨M.preimage inc.sym2Map inc.sym2Map.injective.injOn,
      mem_allMatchings_iff.mpr (isMatchingSet_preimage_subtype (mem_allMatchings_iff.mp hM_mem)),
      map_preimage_subtype_sym2 fun e he x hx hxv ↦
        mem_uncoveredFinset_iff.mp hv_unc e he (hxv ▸ hx)⟩
  · intro N _
    rw [Finset.card_map]; congr 1
    refine Finset.prod_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
    · intro x hx
      refine Finset.mem_erase.mpr ⟨x.2, mem_uncoveredFinset_iff.mpr fun e he hxe ↦ ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he; obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.mp hxe
      exact mem_uncoveredFinset_iff.mp hx a ha (Subtype.ext hyx ▸ hy)
    · intro y hy
      obtain ⟨hyv, hy_unc⟩ := Finset.mem_erase.mp hy
      exact ⟨⟨y, hyv⟩, mem_uncoveredFinset_iff.mpr fun a ha hya ↦
        mem_uncoveredFinset_iff.mp hy_unc (inc.sym2Map a)
          (Finset.mem_map_of_mem _ ha) (Sym2.mem_map.mpr ⟨⟨y, hyv⟩, hya, rfl⟩), rfl⟩

private lemma sum_filter_mem_edge_weightedMatchingPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) {v u : V} (hadj : G.Adj v u) :
    (∑ M ∈ (allMatchings G).filter (fun M ↦ s(v, u) ∈ M),
      Polynomial.C ((-1 : ℝ) ^ #M) *
        ∏ y ∈ uncoveredFinset M, (Polynomial.X - Polynomial.C (w y))) =
    - weightedMatchingPoly (G.induce {x : V | x ≠ v ∧ x ≠ u}) (fun x ↦ w x.1) := by
  let e₀ : Sym2 V := s(v, u)
  let inc : {x : V | x ≠ v ∧ x ≠ u} ↪ V := Function.Embedding.subtype _
  have hdisj : ∀ a : Sym2 {x : V | x ≠ v ∧ x ≠ u},
      Disjoint (e₀ : Set V) ((inc.sym2Map a : Sym2 V) : Set V) := fun a ↦
    Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ by
      obtain ⟨y, _, rfl⟩ := Sym2.mem_map.mp hz₂; exact (Sym2.mem_iff.mp hz₁).elim y.2.1 y.2.2
  have hnm : ∀ N : Finset (Sym2 {x : V | x ≠ v ∧ x ≠ u}), e₀ ∉ N.map inc.sym2Map := fun N hm ↦ by
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hm
    exact Set.disjoint_left.mp (hdisj a) (Sym2.mem_mk_left v u) (ha ▸ Sym2.mem_mk_left v u)
  rw [weightedMatchingPoly_def, ← Finset.sum_neg_distrib]
  refine (Finset.sum_bij (fun N _ ↦ insert e₀ (N.map inc.sym2Map)) ?_ ?_ ?_ ?_).symm
  · intro N hN
    have hmap := isMatchingSet_map_subtype (mem_allMatchings_iff.mp hN)
    refine Finset.mem_filter.mpr ⟨mem_allMatchings_iff.mpr ⟨fun e he ↦ ?_, ?_⟩,
      Finset.mem_insert_self _ _⟩
    · exact (Finset.mem_insert.mp he).elim (· ▸ hadj) (hmap.1 ·)
    · intro e₁ h₁ e₂ h₂ hne
      rcases Finset.mem_insert.mp h₁ with rfl | h₁ <;>
        rcases Finset.mem_insert.mp h₂ with rfl | h₂
      · exact (hne rfl).elim
      · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h₂; exact hdisj a
      · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h₁; exact (hdisj a).symm
      · exact hmap.2 h₁ h₂ hne
  · intro N₁ _ N₂ _ heq
    exact Finset.map_injective inc.sym2Map (by
      simpa [Finset.erase_insert (hnm N₁), Finset.erase_insert (hnm N₂)] using
        congrArg (fun S ↦ S.erase e₀) heq)
  · intro M hM
    obtain ⟨hM_mem, he₀⟩ := Finset.mem_filter.mp hM
    have hMset := mem_allMatchings_iff.mp hM_mem
    have herase_set : G.IsMatchingSet ((M.erase e₀ : Finset (Sym2 V)) : Set (Sym2 V)) :=
      hMset.mono fun _ hx ↦ Finset.mem_of_mem_erase hx
    have hno : ∀ e ∈ M.erase e₀, ∀ x ∈ e, x ≠ v ∧ x ≠ u := fun e he x hx ↦ by
      have hd := Set.disjoint_left.mp
        (hMset.2 (Finset.mem_erase.mp he).2 he₀ (Finset.mem_erase.mp he).1) hx
      exact ⟨fun h ↦ hd (h ▸ Sym2.mem_mk_left v u), fun h ↦ hd (h ▸ Sym2.mem_mk_right v u)⟩
    let N := (M.erase e₀).preimage inc.sym2Map inc.sym2Map.injective.injOn
    have hmapN : N.map inc.sym2Map = M.erase e₀ := map_preimage_subtype_sym2 hno
    exact ⟨N, mem_allMatchings_iff.mpr (isMatchingSet_preimage_subtype herase_set),
      by rw [hmapN, Finset.insert_erase he₀]⟩
  · intro N _
    rw [Finset.card_insert_of_notMem (hnm N), Finset.card_map, pow_succ, mul_neg_one, map_neg,
      neg_mul]
    congr 2
    refine Finset.prod_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
    · intro x hx
      refine mem_uncoveredFinset_iff.mpr fun e he hxe ↦ ?_
      rcases Finset.mem_insert.mp he with rfl | hmem
      · exact (Sym2.mem_iff.mp hxe).elim x.2.1 x.2.2
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hmem; obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.mp hxe
        exact mem_uncoveredFinset_iff.mp hx a ha (Subtype.ext hyx ▸ hy)
    · intro y hy
      have hy_unc := mem_uncoveredFinset_iff.mp hy
      have hyv : y ≠ v := fun h ↦
        hy_unc e₀ (Finset.mem_insert_self _ _) (h ▸ Sym2.mem_mk_left v u)
      have hyu : y ≠ u := fun h ↦
        hy_unc e₀ (Finset.mem_insert_self _ _) (h ▸ Sym2.mem_mk_right v u)
      exact ⟨⟨y, hyv, hyu⟩, mem_uncoveredFinset_iff.mpr fun a ha hya ↦
        hy_unc (inc.sym2Map a) (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ ha))
          (Sym2.mem_map.mpr ⟨⟨y, hyv, hyu⟩, hya, rfl⟩), rfl⟩

/-- Vertex-deletion recurrence for `weightedMatchingPoly`: for any vertex `v`,
`P(G, w) = (X - C (w v)) * P(G - v, w) - ∑_{u ∈ N_G(v)} P(G - v - u, w)`. -/
theorem weightedMatchingPoly_eq_X_sub_C_mul_induce_sub_sum_neighbors {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (v : V) :
    weightedMatchingPoly G w =
      (Polynomial.X - Polynomial.C (w v)) *
        weightedMatchingPoly (G.induce {x : V | x ≠ v}) (fun x ↦ w x.1) -
      ∑ u ∈ G.neighborFinset v,
        weightedMatchingPoly (G.induce {x : V | x ≠ v ∧ x ≠ u}) (fun x ↦ w x.1) := by
  let A := (allMatchings G).filter fun M ↦ v ∈ uncoveredFinset M
  let B (u : V) := (allMatchings G).filter fun M ↦ s(v, u) ∈ M
  have hcov : allMatchings G = A ∪ (G.neighborFinset v).biUnion B := by
    ext M
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      SimpleGraph.mem_neighborFinset]
    refine ⟨fun hM ↦ ?_, fun h ↦ h.elim And.left fun ⟨_, _, hM, _⟩ ↦ hM⟩
    by_cases hv : v ∈ uncoveredFinset M
    · exact Or.inl ⟨hM, hv⟩
    · right; rw [mem_uncoveredFinset_iff] at hv; push Not at hv
      obtain ⟨e, heM, hve⟩ := hv
      have hadj := (mem_allMatchings_iff.mp hM).1 heM
      induction e using Sym2.ind with | _ a b =>
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact ⟨b, hadj, hM, heM⟩
        · exact ⟨a, hadj.symm, hM, by rwa [Sym2.eq_swap]⟩
  have hdisjA : Disjoint A ((G.neighborFinset v).biUnion B) :=
    Finset.disjoint_left.mpr fun _ hA hB ↦ by
      obtain ⟨u, _, hBu⟩ := Finset.mem_biUnion.mp hB
      exact mem_uncoveredFinset_iff.mp (Finset.mem_filter.mp hA).2 s(v, u)
        (Finset.mem_filter.mp hBu).2 (Sym2.mem_mk_left v u)
  have hdisjB : (G.neighborFinset v : Set V).PairwiseDisjoint B := by
    intro u₁ hu₁ u₂ _ hne; refine Finset.disjoint_left.mpr fun M h₁ h₂ ↦ ?_
    have hene : s(v, u₁) ≠ s(v, u₂) := fun h ↦ (Sym2.eq_iff.mp h).elim
      (fun ⟨_, h2⟩ ↦ hne h2) (fun ⟨_, h2⟩ ↦ ((G.mem_neighborFinset v u₁).mp hu₁).ne h2.symm)
    exact Set.disjoint_left.mp
      ((mem_allMatchings_iff.mp (Finset.mem_filter.mp h₁).1).2
        (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 hene)
      (Sym2.mem_mk_left v u₁) (Sym2.mem_mk_left v u₂)
  have hsumA : (∑ M ∈ A, Polynomial.C ((-1 : ℝ) ^ #M) *
      ∏ y ∈ uncoveredFinset M, (Polynomial.X - Polynomial.C (w y))) =
      (Polynomial.X - Polynomial.C (w v)) *
        weightedMatchingPoly (G.induce {x : V | x ≠ v}) (fun x ↦ w x.1) := by
    rw [show (∑ M ∈ A, Polynomial.C ((-1 : ℝ) ^ #M) *
        ∏ y ∈ uncoveredFinset M, (Polynomial.X - Polynomial.C (w y))) =
      ∑ M ∈ A, (Polynomial.X - Polynomial.C (w v)) *
        (Polynomial.C ((-1 : ℝ) ^ #M) *
          ∏ y ∈ (uncoveredFinset M).erase v, (Polynomial.X - Polynomial.C (w y))) from
      Finset.sum_congr rfl fun M hM ↦ by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_filter.mp hM).2]; ring,
      ← Finset.mul_sum, sum_filter_mem_uncoveredFinset_erase, weightedMatchingPoly_def]
  rw [weightedMatchingPoly_def, hcov, Finset.sum_union hdisjA, Finset.sum_biUnion hdisjB, hsumA,
    Finset.sum_congr rfl fun u hu ↦
      sum_filter_mem_edge_weightedMatchingPoly G w ((G.mem_neighborFinset v u).mp hu),
    Finset.sum_neg_distrib]
  ring

/-- Single-vertex weight-shift identity: shifting `w u` by `δ` subtracts `δ * P(G - u, w)`. -/
theorem weightedMatchingPoly_update_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (u : V) (δ : ℝ) :
    weightedMatchingPoly G (Function.update w u (w u + δ)) =
      weightedMatchingPoly G w -
        Polynomial.C δ * weightedMatchingPoly (G.induce {x : V | x ≠ u}) (fun x ↦ w x.1) := by
  let w' := Function.update w u (w u + δ)
  have hterm : ∀ M ∈ allMatchings G,
      Polynomial.C ((-1 : ℝ) ^ #M) *
          (∏ y ∈ uncoveredFinset M, (Polynomial.X - Polynomial.C (w' y))) =
        Polynomial.C ((-1 : ℝ) ^ #M) *
          (∏ y ∈ uncoveredFinset M, (Polynomial.X - Polynomial.C (w y))) -
        if u ∈ uncoveredFinset M then
          Polynomial.C δ * (Polynomial.C ((-1 : ℝ) ^ #M) *
            ∏ y ∈ (uncoveredFinset M).erase u, (Polynomial.X - Polynomial.C (w y)))
        else 0 := by
    intro M _
    split_ifs with hu
    · have hprod' : (∏ y ∈ uncoveredFinset M, (Polynomial.X - Polynomial.C (w' y))) =
          (Polynomial.X - Polynomial.C (w u + δ)) *
            ∏ y ∈ (uncoveredFinset M).erase u, (Polynomial.X - Polynomial.C (w y)) := by
        rw [← Finset.mul_prod_erase _ _ hu]; simp only [w', Function.update_self]; congr 1
        exact Finset.prod_congr rfl fun y hy ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hy).1]
      rw [hprod', ← Finset.mul_prod_erase (uncoveredFinset M)
        (fun y ↦ Polynomial.X - Polynomial.C (w y)) hu, map_add]; ring
    · rw [sub_zero]; congr 1
      exact Finset.prod_congr rfl fun y hy ↦ by
        simp [w', Function.update_of_ne (show y ≠ u from fun h ↦ hu (h ▸ hy))]
  rw [weightedMatchingPoly_def G w', Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    ← weightedMatchingPoly_def G w, ← Finset.sum_filter, ← Finset.mul_sum,
    sum_filter_mem_uncoveredFinset_erase, ← weightedMatchingPoly_def]

/-- Edge-addition identity at fixed vertex weights: adding a non-edge `uv` subtracts
`P(G - u - v, w)`. -/
theorem weightedMatchingPoly_sup_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    weightedMatchingPoly (G ⊔ SimpleGraph.edge u v) w =
      weightedMatchingPoly G w -
        weightedMatchingPoly (G.induce {x : V | x ≠ u ∧ x ≠ v}) (fun x ↦ w x.1) := by
  let G' := G ⊔ SimpleGraph.edge u v
  let e₀ : Sym2 V := s(u, v)
  have hadj' : G'.Adj u v := by
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]; exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
  have hdisj : Disjoint ((allMatchings G').filter fun M ↦ e₀ ∉ M)
      ((allMatchings G').filter fun M ↦ e₀ ∈ M) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  have hcov : allMatchings G' =
      ((allMatchings G').filter fun M ↦ e₀ ∉ M) ∪
        ((allMatchings G').filter fun M ↦ e₀ ∈ M) := by
    ext M; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hnotMem : ((allMatchings G').filter fun M ↦ e₀ ∉ M) = allMatchings G := by
    ext M
    simp only [Finset.mem_filter, mem_allMatchings_iff, SimpleGraph.isMatchingSet_iff,
      SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge_of_ne huv, G']
    refine ⟨fun ⟨⟨hsub, hpw⟩, hne₀⟩ ↦ ⟨fun e he ↦ ?_, hpw⟩,
      fun ⟨hsub, hpw⟩ ↦ ⟨⟨fun e he ↦ Or.inl (hsub he), hpw⟩, fun he₀ ↦ hnadj (hsub he₀)⟩⟩
    rcases hsub he with hG | hsing
    · exact hG
    · have heq : e = e₀ := Set.mem_singleton_iff.mp hsing
      exact (hne₀ (heq ▸ he)).elim
  have hind : G'.induce {x : V | x ≠ u ∧ x ≠ v} = G.induce {x : V | x ≠ u ∧ x ≠ v} := by
    ext x y
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, G', SimpleGraph.sup_adj,
      SimpleGraph.edge_adj, or_iff_left_iff_imp]
    rintro ⟨⟨hxu, _⟩ | ⟨hxv, _⟩, _⟩
    · exact (x.2.1 hxu).elim
    · exact (x.2.2 hxv).elim
  rw [weightedMatchingPoly_def, hcov, Finset.sum_union hdisj, hnotMem, ← weightedMatchingPoly_def,
    sum_filter_mem_edge_weightedMatchingPoly G' w hadj', hind, sub_eq_add_neg]

private def induceErasePairIso {V : Type*} (G : SimpleGraph V) (v u : V) (huv : u ≠ v) :
    (G.induce {x : V | x ≠ v}).induce {x : {x : V | x ≠ v} | x ≠ ⟨u, huv⟩} ≃g
      G.induce {x : V | x ≠ v ∧ x ≠ u} where
  toFun x := ⟨x.1.1, x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, fun h ↦ x.2.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x : V | x ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_of_subtype (Finset.univ.erase v) (fun x ↦ by simp),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma neg_inv_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-z⁻¹).im := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hz (Complex.normSq_pos.mpr hz0)

private lemma sub_sum_div_eq_add_sum_neg_div {ι K : Type*} [DivisionRing K] (s : Finset ι)
    (a b : K) (f : ι → K) (hb : b ≠ 0) :
    (a * b - ∑ i ∈ s, f i) / b = a + ∑ i ∈ s, -(f i / b) := by
  rw [sub_div, mul_div_cancel_right₀ _ hb, sub_eq_add_neg, div_eq_mul_inv, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  simp_rw [← div_eq_mul_inv]

private lemma heilmannLieb_weighted_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ),
      Fintype.card V = n → ∀ {z : ℂ}, 0 < z.im →
        Polynomial.aeval z (weightedMatchingPoly G w) ≠ 0 ∧
          ∀ v : V, 0 < (Polynomial.aeval z (weightedMatchingPoly G w) /
            Polynomial.aeval z
              (weightedMatchingPoly (G.induce {x : V | x ≠ v}) (fun x ↦ w x.1))).im := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ G w hn z hz
    let _ := Classical.decRel G.Adj
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      refine ⟨?_, fun v ↦ (IsEmpty.false v).elim⟩
      have h1 : weightedMatchingPoly G w = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero (monic_weightedMatchingPoly G w)
          (by rw [natDegree_weightedMatchingPoly, hn])
      rw [h1, map_one]; exact one_ne_zero
    · have hratio : ∀ v : V, 0 < (Polynomial.aeval z (weightedMatchingPoly G w) /
          Polynomial.aeval z
            (weightedMatchingPoly (G.induce {x : V | x ≠ v}) (fun x ↦ w x.1))).im := by
        intro v
        let Gv := G.induce {x : V | x ≠ v}
        let wv : {x : V | x ≠ v} → ℝ := fun x ↦ w x.1
        have hcv : Fintype.card {x : V | x ≠ v} < n := by rw [card_subtype_ne v, hn]; omega
        obtain ⟨hpv_ne, hih_v⟩ := ih (Fintype.card {x : V | x ≠ v}) hcv Gv wv rfl hz
        have hrec := weightedMatchingPoly_eq_X_sub_C_mul_induce_sub_sum_neighbors G w v
        have haeval : Polynomial.aeval z (weightedMatchingPoly G w) =
            (z - (w v : ℂ)) * Polynomial.aeval z (weightedMatchingPoly Gv wv) -
              ∑ u ∈ G.neighborFinset v,
                Polynomial.aeval z
                  (weightedMatchingPoly (G.induce {x : V | x ≠ v ∧ x ≠ u}) (fun x ↦ w x.1)) := by
          simpa only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
            Complex.coe_algebraMap, map_sum] using congrArg (Polynomial.aeval z) hrec
        have hdiv : Polynomial.aeval z (weightedMatchingPoly G w) /
              Polynomial.aeval z (weightedMatchingPoly Gv wv) =
            (z - (w v : ℂ)) + ∑ u ∈ G.neighborFinset v,
              -(Polynomial.aeval z
                  (weightedMatchingPoly (G.induce {x : V | x ≠ v ∧ x ≠ u}) (fun x ↦ w x.1)) /
                Polynomial.aeval z (weightedMatchingPoly Gv wv)) := by
          rw [haeval, sub_sum_div_eq_add_sum_neg_div _ _ _ _ hpv_ne]
        have hterm : ∀ u ∈ G.neighborFinset v,
            0 < (-(Polynomial.aeval z
                (weightedMatchingPoly (G.induce {x : V | x ≠ v ∧ x ≠ u}) (fun x ↦ w x.1)) /
              Polynomial.aeval z (weightedMatchingPoly Gv wv))).im := by
          intro u hu
          have huv : u ≠ v := ((G.mem_neighborFinset v u).mp hu).ne.symm
          have hiso : weightedMatchingPoly (Gv.induce {x : {x : V | x ≠ v} | x ≠ ⟨u, huv⟩})
              (fun x ↦ wv x.1) =
              weightedMatchingPoly (G.induce {x : V | x ≠ v ∧ x ≠ u}) (fun x ↦ w x.1) :=
            weightedMatchingPoly_iso (induceErasePairIso G v u huv) (fun x ↦ w x.1)
          have hpos_vu : 0 < (Polynomial.aeval z (weightedMatchingPoly Gv wv) /
              Polynomial.aeval z
                (weightedMatchingPoly (G.induce {x : V | x ≠ v ∧ x ≠ u}) (fun x ↦ w x.1))).im := by
            rw [← hiso]; exact hih_v ⟨u, huv⟩
          rw [← inv_div]; exact neg_inv_im_pos hpos_vu
        rw [hdiv, Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_sum]
        exact add_pos_of_pos_of_nonneg hz (Finset.sum_nonneg fun u hu ↦ (hterm u hu).le)
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (hn.symm ▸ hn_pos)
      refine ⟨fun h0 ↦ ?_, hratio⟩
      have hpos0 := hratio v₀
      rw [h0, zero_div, Complex.zero_im] at hpos0
      exact lt_irrefl 0 hpos0

/-- `weightedMatchingPoly G w` has no zeros in the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem aeval_weightedMatchingPoly_ne_zero_of_im_pos {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : V → ℝ) {z : ℂ} (hz : 0 < z.im) :
    Polynomial.aeval z (weightedMatchingPoly G w) ≠ 0 := by
  classical
  exact (heilmannLieb_weighted_aux (Fintype.card V) G w rfl hz).1

/-- For every vertex `v` and every `z : ℂ` with `0 < z.im`, the ratio `P(G, w)(z) / P(G - v, w)(z)`
has strictly positive imaginary part. -/
theorem im_aeval_weightedMatchingPoly_div_induce_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (v : V) {z : ℂ} (hz : 0 < z.im) :
    0 < (Polynomial.aeval z (weightedMatchingPoly G w) /
      Polynomial.aeval z
        (weightedMatchingPoly (G.induce {x : V | x ≠ v}) (fun x ↦ w x.1))).im :=
  (heilmannLieb_weighted_aux (Fintype.card V) G w rfl hz).2 v

/-- Heilmann–Lieb real-rootedness for vertex-weighted matching polynomials: for any real vertex
weights `w`, `weightedMatchingPoly G w` splits over `ℝ`. -/
theorem splits_weightedMatchingPoly {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) :
    (weightedMatchingPoly G w).Splits :=
  Polynomial.splits_of_aeval_complex_ne_zero (monic_weightedMatchingPoly G w).ne_zero
    fun _ hz ↦ aeval_weightedMatchingPoly_ne_zero_of_im_pos G w hz

/-- For any real vertex weights `w`, `weightedMatchingPoly G w` is positive-leading real-rooted. -/
theorem isPosLeadRealRooted_weightedMatchingPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) :
    (weightedMatchingPoly G w).IsPosLeadRealRooted :=
  ⟨splits_weightedMatchingPoly G w, (monic_weightedMatchingPoly G w).leadingCoeff ▸ zero_lt_one⟩

/-- Vertex-deletion Brändén interlacing for `weightedMatchingPoly`: for every vertex `v`,
`P(G - v, w)` interlaces `P(G, w)`. -/
theorem brandenInterlaces_weightedMatchingPoly_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (v : V) :
    (weightedMatchingPoly (G.induce {x : V | x ≠ v}) (fun x ↦ w x.1)).BrandenInterlaces
      (weightedMatchingPoly G w) := by
  refine Polynomial.brandenInterlaces_of_im_div_nonpos
    (isPosLeadRealRooted_weightedMatchingPoly _ _)
    (isPosLeadRealRooted_weightedMatchingPoly G w) fun z hz ↦ ?_
  have hpos := im_aeval_weightedMatchingPoly_div_induce_pos G w v hz
  rw [← inv_div, Complex.inv_im]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le) (Complex.normSq_nonneg _)

/-- Vieta's root-sum identity for `weightedMatchingPoly`: the sum of all roots counted with
multiplicity equals `∑ v : V, w v`. -/
theorem sum_roots_weightedMatchingPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) :
    (weightedMatchingPoly G w).roots.sum = ∑ v : V, w v := by
  have h := (splits_weightedMatchingPoly G w).nextCoeff_eq_neg_sum_roots_of_monic
    (monic_weightedMatchingPoly G w)
  rw [nextCoeff_weightedMatchingPoly] at h
  linarith

private lemma natCard_neighborSet_induce_le {V : Type*} [Finite V] (G : SimpleGraph V)
    (v : V) (y : {y : V | y ≠ v}) :
    Nat.card ((G.induce {y : V | y ≠ v}).neighborSet y) ≤ Nat.card (G.neighborSet y.1) := by
  classical
  cases nonempty_fintype V
  let Gv := G.induce {y : V | y ≠ v}
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Gv.card_neighborSet_eq_degree,
    G.card_neighborSet_eq_degree, ← Gv.card_neighborFinset_eq_degree,
    ← G.card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun z hz ↦ (G.mem_neighborFinset y.1 z.1).mpr ((Gv.mem_neighborFinset y z).mp hz))
    (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma natCard_neighborSet_induce_add_one_of_adj {V : Type*} [Finite V]
    (G : SimpleGraph V) {v u : V} (hadj : G.Adj v u) :
    Nat.card ((G.induce {y : V | y ≠ v}).neighborSet ⟨u, hadj.ne.symm⟩) + 1 =
      Nat.card (G.neighborSet u) := by
  classical
  cases nonempty_fintype V
  let Gv := G.induce {y : V | y ≠ v}
  let u' : {y : V | y ≠ v} := ⟨u, hadj.ne.symm⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Gv.card_neighborSet_eq_degree,
    G.card_neighborSet_eq_degree, ← Gv.card_neighborFinset_eq_degree,
    ← G.card_neighborFinset_eq_degree]
  have hbij : #(Gv.neighborFinset u') = #((G.neighborFinset u).erase v) :=
    Finset.card_bij (fun z _ ↦ z.1)
      (fun z hz ↦ Finset.mem_erase.mpr ⟨z.2, (G.mem_neighborFinset u z.1).mpr
        ((Gv.mem_neighborFinset u' z).mp hz)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ⟨⟨z, (Finset.mem_erase.mp hz).1⟩,
        (Gv.mem_neighborFinset u' _).mpr
          ((G.mem_neighborFinset u z).mp (Finset.mem_erase.mp hz).2), rfl⟩)
  rw [hbij]
  exact Finset.card_erase_add_one ((G.mem_neighborFinset u v).mpr hadj.symm)

private lemma mohammadian_weighted_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ),
      Fintype.card V = n →
      (∀ v : V, (Nat.card (G.neighborSet v) : ℝ) ≤ w v) →
      ∀ {x : ℝ}, x < 0 →
        Polynomial.eval x (weightedMatchingPoly G w) ≠ 0 ∧
          ∀ v : V,
            Polynomial.eval x (weightedMatchingPoly G w) /
                Polynomial.eval x
                  (weightedMatchingPoly (G.induce {y : V | y ≠ v}) (fun y ↦ w y.1)) ≤
              x - (w v - (Nat.card (G.neighborSet v) : ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ G w hn hw x hx
    let _ := Classical.decRel G.Adj
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      refine ⟨?_, fun v ↦ (IsEmpty.false v).elim⟩
      have h1 : weightedMatchingPoly G w = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero (monic_weightedMatchingPoly G w)
          (by rw [natDegree_weightedMatchingPoly, hn])
      rw [h1, Polynomial.eval_one]; exact one_ne_zero
    · have hratio : ∀ v : V,
          Polynomial.eval x (weightedMatchingPoly G w) /
              Polynomial.eval x
                (weightedMatchingPoly (G.induce {y : V | y ≠ v}) (fun y ↦ w y.1)) ≤
            x - (w v - (Nat.card (G.neighborSet v) : ℝ)) := by
        intro v
        let Gv := G.induce {y : V | y ≠ v}
        let wv : {y : V | y ≠ v} → ℝ := fun y ↦ w y.1
        have hcv : Fintype.card {y : V | y ≠ v} < n := by rw [card_subtype_ne v, hn]; omega
        have hwv : ∀ y : {y : V | y ≠ v}, (Nat.card (Gv.neighborSet y) : ℝ) ≤ wv y := fun y ↦
          (Nat.cast_le.mpr (natCard_neighborSet_induce_le G v y)).trans (hw y.1)
        obtain ⟨hpv_ne, hih_v⟩ := ih (Fintype.card {y : V | y ≠ v}) hcv Gv wv rfl hwv hx
        have hrec := weightedMatchingPoly_eq_X_sub_C_mul_induce_sub_sum_neighbors G w v
        have heval : Polynomial.eval x (weightedMatchingPoly G w) =
            (x - w v) * Polynomial.eval x (weightedMatchingPoly Gv wv) -
              ∑ u ∈ G.neighborFinset v,
                Polynomial.eval x
                  (weightedMatchingPoly (G.induce {y : V | y ≠ v ∧ y ≠ u}) (fun y ↦ w y.1)) := by
          simpa only [map_sub, map_mul, map_sum, Polynomial.coe_evalRingHom,
            Polynomial.eval_X, Polynomial.eval_C] using
            congrArg (Polynomial.evalRingHom x) hrec
        have hdiv : Polynomial.eval x (weightedMatchingPoly G w) /
              Polynomial.eval x (weightedMatchingPoly Gv wv) =
            (x - w v) + ∑ u ∈ G.neighborFinset v,
              -(Polynomial.eval x
                  (weightedMatchingPoly (G.induce {y : V | y ≠ v ∧ y ≠ u}) (fun y ↦ w y.1)) /
                Polynomial.eval x (weightedMatchingPoly Gv wv)) := by
          rw [heval, sub_sum_div_eq_add_sum_neg_div _ _ _ _ hpv_ne]
        have hterm : ∀ u ∈ G.neighborFinset v,
            -(Polynomial.eval x
                (weightedMatchingPoly (G.induce {y : V | y ≠ v ∧ y ≠ u}) (fun y ↦ w y.1)) /
              Polynomial.eval x (weightedMatchingPoly Gv wv)) ≤ 1 := by
          intro u hu
          have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
          have huv : u ≠ v := hadj.ne.symm
          have hiso : weightedMatchingPoly (Gv.induce {y : {y : V | y ≠ v} | y ≠ ⟨u, huv⟩})
              (fun y ↦ wv y.1) =
              weightedMatchingPoly (G.induce {y : V | y ≠ v ∧ y ≠ u}) (fun y ↦ w y.1) :=
            weightedMatchingPoly_iso (induceErasePairIso G v u huv) (fun y ↦ w y.1)
          have hdeg_u := natCard_neighborSet_induce_add_one_of_adj G hadj
          have hru_le : Polynomial.eval x (weightedMatchingPoly Gv wv) /
              Polynomial.eval x
                (weightedMatchingPoly (G.induce {y : V | y ≠ v ∧ y ≠ u}) (fun y ↦ w y.1)) ≤
              x - 1 := by
            rw [← hiso]
            have hstep := hih_v ⟨u, huv⟩
            dsimp only [wv] at hstep
            have hcast : (Nat.card (Gv.neighborSet ⟨u, huv⟩) : ℝ) + 1 =
                (Nat.card (G.neighborSet u) : ℝ) := by exact_mod_cast hdeg_u
            linarith [hw u]
          set r := Polynomial.eval x (weightedMatchingPoly Gv wv) /
            Polynomial.eval x
              (weightedMatchingPoly (G.induce {y : V | y ≠ v ∧ y ≠ u}) (fun y ↦ w y.1))
          rw [← inv_div, ← inv_neg]
          exact inv_le_one_of_one_le₀ (by linarith)
        have hcard_nb : (#(G.neighborFinset v) : ℝ) = (Nat.card (G.neighborSet v) : ℝ) := by
          rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
            G.card_neighborFinset_eq_degree]
        have hsum_le : (∑ u ∈ G.neighborFinset v,
            -(Polynomial.eval x
                (weightedMatchingPoly (G.induce {y : V | y ≠ v ∧ y ≠ u}) (fun y ↦ w y.1)) /
              Polynomial.eval x (weightedMatchingPoly Gv wv))) ≤
            (Nat.card (G.neighborSet v) : ℝ) :=
          (Finset.sum_le_sum hterm).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_nb])
        rw [hdiv]; linarith
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (hn.symm ▸ hn_pos)
      refine ⟨fun h0 ↦ ?_, hratio⟩
      have hle0 := hratio v₀
      rw [h0, zero_div] at hle0
      linarith [hw v₀]

/-- When `(Nat.card (G.neighborSet v) : ℝ) ≤ w v` for every vertex `v`, `weightedMatchingPoly G w`
has no strictly negative real roots. -/
theorem eval_weightedMatchingPoly_ne_zero_of_neg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (hw : ∀ v : V, (Nat.card (G.neighborSet v) : ℝ) ≤ w v) {x : ℝ} (hx : x < 0) :
    Polynomial.eval x (weightedMatchingPoly G w) ≠ 0 := by
  classical
  exact (mohammadian_weighted_aux (Fintype.card V) G w rfl hw hx).1

/-- Negative-axis ratio bound for `weightedMatchingPoly` under `(Nat.card (G.neighborSet v) : ℝ) ≤
w v`: for all `x < 0` and `v : V`, `P(G, w)(x) / P(G - v, w)(x) ≤ x - (w v - |N_G(v)|)`. -/
theorem eval_weightedMatchingPoly_div_induce_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (hw : ∀ v : V, (Nat.card (G.neighborSet v) : ℝ) ≤ w v)
    (v : V) {x : ℝ} (hx : x < 0) :
    Polynomial.eval x (weightedMatchingPoly G w) /
        Polynomial.eval x
          (weightedMatchingPoly (G.induce {y : V | y ≠ v}) (fun y ↦ w y.1)) ≤
      x - (w v - (Nat.card (G.neighborSet v) : ℝ)) :=
  (mohammadian_weighted_aux (Fintype.card V) G w rfl hw hx).2 v

/-- Negative-axis ratio bound for `weightedMatchingPoly` in terms of `G.degree` when
`(G.degree v : ℝ) ≤ w v` for all `v : V`. -/
theorem eval_weightedMatchingPoly_div_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (hw : ∀ v : V, (G.degree v : ℝ) ≤ w v) (v : V) {x : ℝ} (hx : x < 0) :
    Polynomial.eval x (weightedMatchingPoly G w) /
        Polynomial.eval x
          (weightedMatchingPoly (G.induce {y : V | y ≠ v}) (fun y ↦ w y.1)) ≤
      x - (w v - (G.degree v : ℝ)) := by
  have hcard : ∀ u : V, (Nat.card (G.neighborSet u) : ℝ) = (G.degree u : ℝ) := fun u ↦ by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  simpa only [hcard] using
    eval_weightedMatchingPoly_div_induce_le_card G w (fun u ↦ (hcard u).trans_le (hw u)) v hx

/-- Mohammadian's root nonnegativity criterion (neighbor-set cardinality form): if
`(Nat.card (G.neighborSet v) : ℝ) ≤ w v` for all `v`, every root of `weightedMatchingPoly G w` is
nonnegative. -/
theorem nonneg_of_mem_roots_weightedMatchingPoly_of_card_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : V → ℝ)
    (hw : ∀ v : V, (Nat.card (G.neighborSet v) : ℝ) ≤ w v) {r : ℝ}
    (hr : r ∈ (weightedMatchingPoly G w).roots) :
    0 ≤ r := by
  by_contra hneg
  push Not at hneg
  exact eval_weightedMatchingPoly_ne_zero_of_neg G w hw hneg
    ((Polynomial.mem_roots (monic_weightedMatchingPoly G w).ne_zero).mp hr)

/-- Mohammadian's root nonnegativity criterion (`G.degree` form): if `(G.degree v : ℝ) ≤ w v` for
all `v`, every root of `weightedMatchingPoly G w` is nonnegative. -/
theorem nonneg_of_mem_roots_weightedMatchingPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v : V, (G.degree v : ℝ) ≤ w v) {r : ℝ}
    (hr : r ∈ (weightedMatchingPoly G w).roots) :
    0 ≤ r := by
  refine nonneg_of_mem_roots_weightedMatchingPoly_of_card_le G w (fun v ↦ ?_) hr
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  exact hw v

end WeightedMatchingPoly

/-! ### 3. Laplacian Matching Polynomial and Ordered Laplacian Matching Roots -/

section LaplacianMatchingPoly

/-- The Laplacian matching polynomial
`\mathscr{LM}_G(x) = ∑_{M ∈ \mathcal{M}(G)} (-1)^{|M|} ∏_{v ∈ V(G) \ V(M)} (x - d_G(v))`
of a finite simple graph `G`, defined without requiring decidable adjacency or vertex equality. -/
noncomputable def laplacianMatchingPoly {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ[X] :=
  let _ := Classical.decRel G.Adj
  ∑ M ∈ allMatchings G,
    Polynomial.C ((-1 : ℝ) ^ #M) *
      ∏ v ∈ uncoveredFinset M, (Polynomial.X - Polynomial.C (G.degree v : ℝ))

theorem laplacianMatchingPoly_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    laplacianMatchingPoly G =
      (let _ := Classical.decRel G.Adj
      ∑ M ∈ allMatchings G,
        Polynomial.C ((-1 : ℝ) ^ #M) *
          ∏ v ∈ uncoveredFinset M, (Polynomial.X - Polynomial.C (G.degree v : ℝ))) := by rfl

private lemma degree_eq_natCard_neighborSet {V : Type*} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] :
    G.degree v = Nat.card (G.neighborSet v) := by
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

private lemma laplacianMatchingPoly_eq_weightedMatchingPoly_natCard {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    laplacianMatchingPoly G =
      weightedMatchingPoly G (fun v ↦ (Nat.card (G.neighborSet v) : ℝ)) := by
  rw [laplacianMatchingPoly_def, weightedMatchingPoly_def]
  let _ := Classical.decRel G.Adj
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  congr 1
  exact Finset.prod_congr rfl fun v _ ↦ by rw [degree_eq_natCard_neighborSet]

/-- For `[DecidableRel G.Adj]`, `laplacianMatchingPoly G` equals `weightedMatchingPoly G` at the
vertex degree function `v ↦ (G.degree v : ℝ)`. -/
theorem laplacianMatchingPoly_eq_weightedMatchingPoly {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    laplacianMatchingPoly G = weightedMatchingPoly G (fun v ↦ (G.degree v : ℝ)) := by
  rw [laplacianMatchingPoly_eq_weightedMatchingPoly_natCard]
  congr 1; funext v; rw [degree_eq_natCard_neighborSet]

@[simp]
theorem laplacianMatchingPoly_eq_sum_allMatchings {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    laplacianMatchingPoly G =
      ∑ M ∈ allMatchings G,
        Polynomial.C ((-1 : ℝ) ^ #M) *
          ∏ v ∈ uncoveredFinset M, (Polynomial.X - Polynomial.C (G.degree v : ℝ)) := by
  rw [laplacianMatchingPoly_eq_weightedMatchingPoly, weightedMatchingPoly_def]

/-- Isomorphic finite simple graphs have equal Laplacian matching polynomials. -/
theorem laplacianMatchingPoly_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    laplacianMatchingPoly G = laplacianMatchingPoly H := by
  classical
  rw [laplacianMatchingPoly_eq_weightedMatchingPoly, laplacianMatchingPoly_eq_weightedMatchingPoly,
    ← weightedMatchingPoly_iso e (fun w ↦ (H.degree w : ℝ))]
  congr 1; funext v
  exact congrArg Nat.cast (e.degree_eq v).symm

/-- `laplacianMatchingPoly G` is monic for every finite simple graph `G`. -/
theorem monic_laplacianMatchingPoly {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (laplacianMatchingPoly G).Monic :=
  laplacianMatchingPoly_eq_weightedMatchingPoly_natCard G ▸ monic_weightedMatchingPoly _ _

/-- The natural degree of `laplacianMatchingPoly G` equals `Fintype.card V`. -/
@[simp]
theorem natDegree_laplacianMatchingPoly {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (laplacianMatchingPoly G).natDegree = Fintype.card V :=
  laplacianMatchingPoly_eq_weightedMatchingPoly_natCard G ▸ natDegree_weightedMatchingPoly _ _

/-- `laplacianMatchingPoly G` splits over `ℝ` for every finite simple graph `G`. -/
theorem splits_laplacianMatchingPoly {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (laplacianMatchingPoly G).Splits :=
  laplacianMatchingPoly_eq_weightedMatchingPoly_natCard G ▸ splits_weightedMatchingPoly _ _

/-- `laplacianMatchingPoly G` is positive-leading real-rooted for every finite simple graph `G`. -/
theorem isPosLeadRealRooted_laplacianMatchingPoly {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (laplacianMatchingPoly G).IsPosLeadRealRooted :=
  ⟨splits_laplacianMatchingPoly G, (monic_laplacianMatchingPoly G).leadingCoeff ▸ zero_lt_one⟩

/-- `laplacianMatchingPoly G` has `Fintype.card V` real roots counted with multiplicity. -/
@[simp]
theorem card_roots_laplacianMatchingPoly {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (laplacianMatchingPoly G).roots.card = Fintype.card V := by
  rw [← (splits_laplacianMatchingPoly G).natDegree_eq_card_roots, natDegree_laplacianMatchingPoly]

/-- Mohammadian's nonnegativity theorem: every root of `laplacianMatchingPoly G` is real and
nonnegative (`0 ≤ r`). -/
theorem nonneg_of_mem_roots_laplacianMatchingPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    {r : ℝ} (hr : r ∈ (laplacianMatchingPoly G).roots) : 0 ≤ r := by
  rw [laplacianMatchingPoly_eq_weightedMatchingPoly_natCard] at hr
  exact nonneg_of_mem_roots_weightedMatchingPoly_of_card_le G _ (fun _ ↦ le_rfl) hr

/-- The `i`-th Laplacian matching root `\lambda_{i+1}(G)` (`0`-indexed by `Fin (Fintype.card V)`)
of a finite simple graph `G`, ordered nonincreasingly `\lambda_1(G) ≥ ⋯ ≥ \lambda_n(G)`. -/
noncomputable def laplacianMatchingRoot {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) : ℝ :=
  have _hi : i.val < (laplacianMatchingPoly G).sortedRootsDesc.length := by
    rw [Polynomial.length_sortedRootsDesc_of_splits (splits_laplacianMatchingPoly G),
      natDegree_laplacianMatchingPoly]; exact i.isLt
  (laplacianMatchingPoly G).sortedRootsDesc[i.val]

theorem laplacianMatchingRoot_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) :
    laplacianMatchingRoot G i =
      (laplacianMatchingPoly G).sortedRootsDesc[i.val]'(by
        rw [Polynomial.length_sortedRootsDesc_of_splits (splits_laplacianMatchingPoly G),
          natDegree_laplacianMatchingPoly]; exact i.isLt) := by rfl

/-- Every indexed Laplacian matching root belongs to `(laplacianMatchingPoly G).roots`. -/
theorem laplacianMatchingRoot_mem_roots {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) :
    laplacianMatchingRoot G i ∈ (laplacianMatchingPoly G).roots :=
  Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem _)

/-- The Laplacian matching roots `laplacianMatchingRoot G` are ordered nonincreasingly:
`i ≤ j → laplacianMatchingRoot G j ≤ laplacianMatchingRoot G i`. -/
theorem laplacianMatchingRoot_antitone {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Antitone (laplacianMatchingRoot G) := fun _ _ hij ↦
  Polynomial.sortedRootsDesc_antitone _ _ hij

/-- Every Laplacian matching root of a finite simple graph is nonnegative. -/
theorem laplacianMatchingRoot_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) : 0 ≤ laplacianMatchingRoot G i :=
  nonneg_of_mem_roots_laplacianMatchingPoly G (laplacianMatchingRoot_mem_roots G i)

private lemma list_getElem_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ)
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i] = l₂[i] := by subst h; rfl

/-- Graph isomorphism invariance of `laplacianMatchingRoot`. -/
theorem laplacianMatchingRoot_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (i : Fin (Fintype.card V)) :
    laplacianMatchingRoot G i =
      laplacianMatchingRoot H (Fin.cast (Fintype.card_congr e.toEquiv) i) := by
  simp only [laplacianMatchingRoot_def, Fin.val_cast]
  exact list_getElem_of_eq (congrArg Polynomial.sortedRootsDesc (laplacianMatchingPoly_iso e))
    i.val _ _

/-- Mapping `laplacianMatchingRoot G` over `Finset.univ.val` recovers the root multiset
`(laplacianMatchingPoly G).roots` with multiplicities. -/
theorem multiset_map_laplacianMatchingRoot_eq_roots {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    Finset.univ.val.map (laplacianMatchingRoot G) = (laplacianMatchingPoly G).roots := by
  set n := Fintype.card V
  have hlen : (laplacianMatchingPoly G).sortedRootsDesc.length = n := by
    rw [Polynomial.length_sortedRootsDesc_of_splits (splits_laplacianMatchingPoly G),
      natDegree_laplacianMatchingPoly]
  have hlist : (List.finRange n).map (laplacianMatchingRoot G) =
      (laplacianMatchingPoly G).sortedRootsDesc :=
    List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp [laplacianMatchingRoot_def]
  have huniv : ((List.finRange n : List (Fin n)) : Multiset (Fin n)) = Finset.univ.val :=
    (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (List.nodup_finRange n)) Finset.univ.nodup).mpr
      fun _ ↦ by simp
  rw [← huniv, Multiset.map_coe, hlist, Polynomial.coe_sortedRootsDesc]

/-- Summing any function `f` over `laplacianMatchingRoot G i` agrees with summing `f` over the root
multiset `(laplacianMatchingPoly G).roots`. -/
theorem sum_laplacianMatchingRoot_comp {V : Type*} [Fintype V] {β : Type*} [AddCommMonoid β]
    (G : SimpleGraph V) (f : ℝ → β) :
    ∑ i : Fin (Fintype.card V), f (laplacianMatchingRoot G i) =
      ((laplacianMatchingPoly G).roots.map f).sum := by
  rw [← multiset_map_laplacianMatchingRoot_eq_roots, Multiset.map_map]; rfl

end LaplacianMatchingPoly

/-! ### 4. Edge-Addition Identity, Wan–Wang–Mohammadian Interlacing, and Root Sum -/

section EdgeAdditionAndInterlacing

private lemma degree_sup_edge_eq_update {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj] :
    (fun x : V ↦ ((G ⊔ SimpleGraph.edge u v).degree x : ℝ)) =
      Function.update
        (Function.update (fun x : V ↦ (G.degree x : ℝ)) u ((G.degree u : ℝ) + 1))
        v ((G.degree v : ℝ) + 1) := by
  let G' := G ⊔ SimpleGraph.edge u v
  funext x
  by_cases hxv : x = v
  · subst hxv
    rw [Function.update_self, ← G'.card_neighborFinset_eq_degree,
      ← G.card_neighborFinset_eq_degree]
    have hnb : G'.neighborFinset x = insert u (G.neighborFinset x) := by
      ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, G',
        SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      exact ⟨fun h ↦ h.elim Or.inr fun ⟨h1, _⟩ ↦
          h1.elim (fun ⟨hxu, _⟩ ↦ (huv hxu.symm).elim) (fun ⟨_, hyu⟩ ↦ Or.inl hyu),
        fun h ↦ h.elim (fun hyu ↦ Or.inr ⟨Or.inr ⟨trivial, hyu⟩, hyu ▸ huv.symm⟩) Or.inl⟩
    have hnu : u ∉ G.neighborFinset x := fun hm ↦
      hnadj ((G.mem_neighborFinset x u).mp hm).symm
    rw [hnb, Finset.card_insert_of_notMem hnu, Nat.cast_add, Nat.cast_one]
  · rw [Function.update_of_ne hxv]
    by_cases hxu : x = u
    · subst hxu
      rw [Function.update_self, ← G'.card_neighborFinset_eq_degree,
        ← G.card_neighborFinset_eq_degree]
      have hnb : G'.neighborFinset x = insert v (G.neighborFinset x) := by
        ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, G',
          SimpleGraph.sup_adj, SimpleGraph.edge_adj]
        exact ⟨fun h ↦ h.elim Or.inr fun ⟨h1, _⟩ ↦
            h1.elim (fun ⟨_, hyv⟩ ↦ Or.inl hyv) (fun ⟨hxv', _⟩ ↦ (huv hxv').elim),
          fun h ↦ h.elim (fun hyv ↦ Or.inr ⟨Or.inl ⟨trivial, hyv⟩, hyv ▸ huv⟩) Or.inl⟩
      have hnv : v ∉ G.neighborFinset x := fun hm ↦ hnadj ((G.mem_neighborFinset x v).mp hm)
      rw [hnb, Finset.card_insert_of_notMem hnv, Nat.cast_add, Nat.cast_one]
    · rw [Function.update_of_ne hxu, ← G'.card_neighborFinset_eq_degree,
        ← G.card_neighborFinset_eq_degree]
      congr 2; ext y
      simp only [SimpleGraph.mem_neighborFinset, G', SimpleGraph.sup_adj, SimpleGraph.edge_adj,
        or_iff_left_iff_imp]
      rintro ⟨⟨rfl, _⟩ | ⟨rfl, _⟩, _⟩ <;> [exact (hxu rfl).elim; exact (hxv rfl).elim]

private def induceSymmPairIso {V : Type*} (G : SimpleGraph V) (u v : V) :
    G.induce {x : V | x ≠ v ∧ x ≠ u} ≃g G.induce {x : V | x ≠ u ∧ x ≠ v} where
  toFun x := ⟨x.1, x.2.2, x.2.1⟩
  invFun x := ⟨x.1, x.2.2, x.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Exact polynomial identity for adding a non-edge `uv` to `G`:
`\mathscr{LM}_{G + uv}(x) = \mathscr{LM}_G(x) - P(G - u, d_G)(x) - P(G - v, d_G)(x)`. -/
theorem laplacianMatchingPoly_sup_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v) =
      laplacianMatchingPoly G -
        weightedMatchingPoly (G.induce {x : V | x ≠ u}) (fun x ↦ (G.degree x.1 : ℝ)) -
        weightedMatchingPoly (G.induce {x : V | x ≠ v}) (fun x ↦ (G.degree x.1 : ℝ)) := by
  let d : V → ℝ := fun x ↦ (G.degree x : ℝ)
  let d₁ : V → ℝ := Function.update d u (d u + 1)
  let d₂ : V → ℝ := Function.update d₁ v (d v + 1)
  have hd₁v : d₁ v = d v := Function.update_of_ne huv.symm _ _
  have hd_eq : (fun x : V ↦ ((G ⊔ SimpleGraph.edge u v).degree x : ℝ)) = d₂ :=
    degree_sup_edge_eq_update G huv hnadj
  rw [laplacianMatchingPoly_eq_weightedMatchingPoly, hd_eq,
    weightedMatchingPoly_sup_edge G d₂ huv hnadj]
  have hd₂_uv : (fun x : {x : V | x ≠ u ∧ x ≠ v} ↦ d₂ x.1) = fun x ↦ d x.1 := by
    funext x; simp [d₂, d₁, Function.update_of_ne x.2.2, Function.update_of_ne x.2.1]
  have hstep1 : weightedMatchingPoly G d₂ =
      weightedMatchingPoly G d₁ -
        weightedMatchingPoly (G.induce {x : V | x ≠ v}) (fun x ↦ d₁ x.1) := by
    simpa [d₂, hd₁v] using weightedMatchingPoly_update_add G d₁ v 1
  have hstep2 : weightedMatchingPoly G d₁ =
      weightedMatchingPoly G d -
        weightedMatchingPoly (G.induce {x : V | x ≠ u}) (fun x ↦ d x.1) := by
    simpa [d₁] using weightedMatchingPoly_update_add G d u 1
  let Gv := G.induce {x : V | x ≠ v}
  let u' : {x : V | x ≠ v} := ⟨u, huv⟩
  have hd₁_gv : (fun x : {x : V | x ≠ v} ↦ d₁ x.1) =
      Function.update (fun x : {x : V | x ≠ v} ↦ d x.1) u' (d u + 1) := by
    funext x
    by_cases hxu : x = u'
    · subst hxu; simp [d₁, u']
    · rw [Function.update_of_ne hxu]
      exact Function.update_of_ne (fun h ↦ hxu (Subtype.ext h)) _ _
  have hstep3 : weightedMatchingPoly Gv (fun x ↦ d₁ x.1) =
      weightedMatchingPoly Gv (fun x ↦ d x.1) -
        weightedMatchingPoly (G.induce {x : V | x ≠ u ∧ x ≠ v}) (fun x ↦ d x.1) := by
    rw [hd₁_gv]
    have hsh := weightedMatchingPoly_update_add Gv (fun x ↦ d x.1) u' 1
    simp only [u', map_one, one_mul] at hsh
    rw [hsh]; congr 1
    exact (weightedMatchingPoly_iso (induceErasePairIso G v u huv) (fun x ↦ d x.1)).trans
      (weightedMatchingPoly_iso (induceSymmPairIso G u v) (fun x ↦ d x.1))
  rw [hd₂_uv, hstep1, hstep2, hstep3, laplacianMatchingPoly_eq_weightedMatchingPoly]
  ring

/-- The sum `P(G - u, d_G) + P(G - v, d_G)` Brändén-interlaces `laplacianMatchingPoly G`. -/
theorem brandenInterlaces_add_induce_laplacianMatchingPoly {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (weightedMatchingPoly (G.induce {x : V | x ≠ u}) (fun x ↦ (G.degree x.1 : ℝ)) +
      weightedMatchingPoly (G.induce {x : V | x ≠ v})
        (fun x ↦ (G.degree x.1 : ℝ))).BrandenInterlaces
      (laplacianMatchingPoly G) := by
  let d : V → ℝ := fun w ↦ (G.degree w : ℝ)
  have hu : (weightedMatchingPoly (G.induce {x : V | x ≠ u})
      (fun x ↦ d x.1)).BrandenInterlaces (laplacianMatchingPoly G) := by
    rw [laplacianMatchingPoly_eq_weightedMatchingPoly]
    exact brandenInterlaces_weightedMatchingPoly_induce G d u
  have hv : (weightedMatchingPoly (G.induce {x : V | x ≠ v})
      (fun x ↦ d x.1)).BrandenInterlaces (laplacianMatchingPoly G) := by
    rw [laplacianMatchingPoly_eq_weightedMatchingPoly]
    exact brandenInterlaces_weightedMatchingPoly_induce G d v
  have hcomb := hu.linearCombination_left
    (isPosLeadRealRooted_weightedMatchingPoly (G.induce {x : V | x ≠ u}) (fun x ↦ d x.1))
    (isPosLeadRealRooted_weightedMatchingPoly (G.induce {x : V | x ≠ v}) (fun x ↦ d x.1))
    (isPosLeadRealRooted_laplacianMatchingPoly G) hv (α := 1) (β := 1) zero_le_one zero_le_one
  rwa [map_one, one_mul, one_mul] at hcomb

/-- Wan–Wang–Mohammadian Brändén interlacing under non-edge addition: for `u ≠ v` with
`¬ G.Adj u v`, `laplacianMatchingPoly G` Brändén-interlaces
`laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)`. -/
theorem brandenInterlaces_laplacianMatchingPoly_sup_edge {V : Type*} [Fintype V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (laplacianMatchingPoly G).BrandenInterlaces
      (laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)) := by
  classical
  let d : V → ℝ := fun w ↦ (G.degree w : ℝ)
  let P := laplacianMatchingPoly G
  let Pu := weightedMatchingPoly (G.induce {x : V | x ≠ u}) (fun x ↦ d x.1)
  let Pv := weightedMatchingPoly (G.induce {x : V | x ≠ v}) (fun x ↦ d x.1)
  let P' := laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)
  refine Polynomial.brandenInterlaces_of_im_div_nonpos
    (isPosLeadRealRooted_laplacianMatchingPoly G)
    (isPosLeadRealRooted_laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)) fun z hz ↦ ?_
  have hP_ne : Polynomial.aeval z P ≠ 0 := by
    dsimp [P]; rw [laplacianMatchingPoly_eq_weightedMatchingPoly]
    exact aeval_weightedMatchingPoly_ne_zero_of_im_pos G d hz
  have hPu_br : Pu.BrandenInterlaces P := by
    dsimp [Pu, P]; rw [laplacianMatchingPoly_eq_weightedMatchingPoly]
    exact brandenInterlaces_weightedMatchingPoly_induce G d u
  have hPv_br : Pv.BrandenInterlaces P := by
    dsimp [Pv, P]; rw [laplacianMatchingPoly_eq_weightedMatchingPoly]
    exact brandenInterlaces_weightedMatchingPoly_induce G d v
  have hPu_im : (Polynomial.aeval z Pu / Polynomial.aeval z P).im ≤ 0 :=
    Polynomial.im_div_nonpos_of_brandenInterlaces
      (isPosLeadRealRooted_weightedMatchingPoly _ _)
      (isPosLeadRealRooted_laplacianMatchingPoly G) hPu_br hz
  have hPv_im : (Polynomial.aeval z Pv / Polynomial.aeval z P).im ≤ 0 :=
    Polynomial.im_div_nonpos_of_brandenInterlaces
      (isPosLeadRealRooted_weightedMatchingPoly _ _)
      (isPosLeadRealRooted_laplacianMatchingPoly G) hPv_br hz
  have hP'_eq : P' = P - (Pu + Pv) := by
    dsimp [P', P, Pu, Pv, d]; rw [laplacianMatchingPoly_sup_edge G huv hnadj, sub_sub]
  have hratio_nonneg : 0 ≤ (Polynomial.aeval z P' / Polynomial.aeval z P).im := by
    rw [hP'_eq, map_sub, map_add, sub_div, div_self hP_ne, add_div, Complex.sub_im,
      Complex.one_im, Complex.add_im]
    linarith
  change (Polynomial.aeval z P / Polynomial.aeval z P').im ≤ 0
  rw [← inv_div, Complex.inv_im]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hratio_nonneg) (Complex.normSq_nonneg _)

/-- Wan–Wang–Mohammadian `HasInterlacingRoots` under non-edge addition. -/
theorem hasInterlacingRoots_laplacianMatchingPoly_sup_edge {V : Type*} [Fintype V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (laplacianMatchingPoly G).HasInterlacingRoots
      (laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)) :=
  (brandenInterlaces_laplacianMatchingPoly_sup_edge G huv hnadj).hasInterlacingRoots
    (monic_laplacianMatchingPoly G).ne_zero
    (monic_laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)).ne_zero

/-- Upper interlacing inequality under non-edge addition (`\lambda_i(G) ≤ \lambda_i(G + uv)`):
adding a non-edge does not decrease any Laplacian matching root. -/
theorem laplacianMatchingRoot_le_sup_edge {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) (i : Fin (Fintype.card V)) :
    laplacianMatchingRoot G i ≤ laplacianMatchingRoot (G ⊔ SimpleGraph.edge u v) i :=
  (hasInterlacingRoots_laplacianMatchingPoly_sup_edge G huv hnadj).2.1 i.val _ _

/-- Lower interlacing inequality under non-edge addition
(`\lambda_{i+1}(G + uv) ≤ \lambda_i(G)` in `0`-indexed `Fin (Fintype.card V)`). -/
theorem laplacianMatchingRoot_sup_edge_succ_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) {i : ℕ} (hi : i + 1 < Fintype.card V) :
    laplacianMatchingRoot (G ⊔ SimpleGraph.edge u v) ⟨i + 1, hi⟩ ≤
      laplacianMatchingRoot G ⟨i, Nat.lt_of_succ_lt hi⟩ :=
  (hasInterlacingRoots_laplacianMatchingPoly_sup_edge G huv hnadj).2.2 i _ _

/-- Upper interlacing inequality for adding a complement edge `e ∈ Gᶜ.edgeSet` via
`G ⊔ SimpleGraph.fromEdgeSet {e}`. -/
theorem laplacianMatchingRoot_le_sup_fromEdgeSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    {e : Sym2 V} (he : e ∈ Gᶜ.edgeSet) (i : Fin (Fintype.card V)) :
    laplacianMatchingRoot G i ≤
      laplacianMatchingRoot (G ⊔ SimpleGraph.fromEdgeSet {e}) i := by
  induction e using Sym2.ind with | _ u v =>
    obtain ⟨huv, hnadj⟩ := (SimpleGraph.compl_adj G u v).mp he
    exact laplacianMatchingRoot_le_sup_edge G huv hnadj i

/-- Lower interlacing inequality for adding a complement edge `e ∈ Gᶜ.edgeSet` via
`G ⊔ SimpleGraph.fromEdgeSet {e}`. -/
theorem laplacianMatchingRoot_sup_fromEdgeSet_succ_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ Gᶜ.edgeSet) {i : ℕ}
    (hi : i + 1 < Fintype.card V) :
    laplacianMatchingRoot (G ⊔ SimpleGraph.fromEdgeSet {e}) ⟨i + 1, hi⟩ ≤
      laplacianMatchingRoot G ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  induction e using Sym2.ind with | _ u v =>
    obtain ⟨huv, hnadj⟩ := (SimpleGraph.compl_adj G u v).mp he
    exact laplacianMatchingRoot_sup_edge_succ_le G huv hnadj hi

/-- Vieta's root-sum formula for `(laplacianMatchingPoly G).roots`: the sum of roots equals the
sum of vertex degrees `∑ v : V, (G.degree v : ℝ)`. -/
theorem sum_roots_laplacianMatchingPoly_eq_sum_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (laplacianMatchingPoly G).roots.sum = ∑ v : V, (G.degree v : ℝ) := by
  rw [laplacianMatchingPoly_eq_weightedMatchingPoly, sum_roots_weightedMatchingPoly]

/-- Vieta's root-sum formula for `laplacianMatchingRoot`:
`∑ i, laplacianMatchingRoot G i = ∑ v : V, (G.degree v : ℝ)`. -/
theorem sum_laplacianMatchingRoot_eq_sum_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), laplacianMatchingRoot G i = ∑ v : V, (G.degree v : ℝ) := by
  have h := sum_laplacianMatchingRoot_comp G (fun x ↦ x)
  rw [Multiset.map_id'] at h
  exact h.trans (sum_roots_laplacianMatchingPoly_eq_sum_degree G)

/-- Handshaking root-sum formula: `∑ i, laplacianMatchingRoot G i = 2 * (#G.edgeFinset : ℝ)`. -/
theorem sum_laplacianMatchingRoot_eq_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), laplacianMatchingRoot G i = 2 * (#G.edgeFinset : ℝ) := by
  rw [sum_laplacianMatchingRoot_eq_sum_degree]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private lemma sum_update_eq_sum_add {V : Type*} [Fintype V] [DecidableEq V] (f : V → ℝ)
    (u : V) (c : ℝ) :
    ∑ x : V, Function.update f u (f u + c) x = ∑ x : V, f x + c := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ (fun x ↦ f x) (Finset.mem_univ u), Function.update_self,
    Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _]
  ring

/-- Adding a non-edge `uv` increases the sum of Laplacian matching roots by exactly `2`. -/
theorem sum_laplacianMatchingRoot_sup_edge {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ∑ i : Fin (Fintype.card V), laplacianMatchingRoot (G ⊔ SimpleGraph.edge u v) i =
      ∑ i : Fin (Fintype.card V), laplacianMatchingRoot G i + 2 := by
  classical
  rw [sum_laplacianMatchingRoot_eq_sum_degree, sum_laplacianMatchingRoot_eq_sum_degree,
    congrArg (fun f : V → ℝ ↦ ∑ x : V, f x) (degree_sup_edge_eq_update G huv hnadj)]
  let d : V → ℝ := fun x ↦ (G.degree x : ℝ)
  let d₁ : V → ℝ := Function.update d u (d u + 1)
  have hd₁v : d v + 1 = d₁ v + 1 := by dsimp [d₁]; rw [Function.update_of_ne huv.symm]
  change ∑ x : V, Function.update d₁ v (d v + 1) x = ∑ x : V, d x + 2
  rw [hd₁v, sum_update_eq_sum_add d₁ v 1, sum_update_eq_sum_add d u 1]
  ring

/-- Adding a complement edge `e ∈ Gᶜ.edgeSet` increases the sum of Laplacian matching roots by
`2`. -/
theorem sum_laplacianMatchingRoot_sup_fromEdgeSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    {e : Sym2 V} (he : e ∈ Gᶜ.edgeSet) :
    ∑ i : Fin (Fintype.card V), laplacianMatchingRoot (G ⊔ SimpleGraph.fromEdgeSet {e}) i =
      ∑ i : Fin (Fintype.card V), laplacianMatchingRoot G i + 2 := by
  induction e using Sym2.ind with | _ u v =>
    obtain ⟨huv, hnadj⟩ := (SimpleGraph.compl_adj G u v).mp he
    exact sum_laplacianMatchingRoot_sup_edge G huv hnadj

end EdgeAdditionAndInterlacing

/-! ### 5. Concrete Nontrivial Witnesses on `Fin 2` -/

section Witnesses

/-- Laplacian matching polynomial of the edgeless graph on `Fin 2`: `\mathscr{LM}_{⊥}(X) = X^2`. -/
theorem laplacianMatchingPoly_bot_fin_two :
    laplacianMatchingPoly (⊥ : SimpleGraph (Fin 2)) = Polynomial.X ^ 2 := by
  rw [laplacianMatchingPoly_eq_weightedMatchingPoly]
  have h0 : (fun v : Fin 2 ↦ ((⊥ : SimpleGraph (Fin 2)).degree v : ℝ)) = 0 := by funext v; simp
  rw [h0, weightedMatchingPoly_zero_weights, SimpleGraph.matchingPoly_bot_fin_two]

/-- Root multiset of `laplacianMatchingPoly (⊥ : SimpleGraph (Fin 2))`: `{0, 0}`. -/
theorem roots_laplacianMatchingPoly_bot_fin_two :
    (laplacianMatchingPoly (⊥ : SimpleGraph (Fin 2))).roots = {0, 0} := by
  rw [laplacianMatchingPoly_bot_fin_two, Polynomial.roots_X_pow]; rfl

/-- Laplacian matching polynomial of `K_2` (`⊤ : SimpleGraph (Fin 2)`):
`\mathscr{LM}_{K_2}(X) = X^2 - 2X`. -/
theorem laplacianMatchingPoly_top_fin_two :
    laplacianMatchingPoly (⊤ : SimpleGraph (Fin 2)) = Polynomial.X ^ 2 - 2 * Polynomial.X := by
  have htop : (⊤ : SimpleGraph (Fin 2)) =
      (⊥ : SimpleGraph (Fin 2)) ⊔ SimpleGraph.edge 0 1 := by
    ext x y; fin_cases x <;> fin_cases y <;> simp [SimpleGraph.edge_adj]
  rw [htop, laplacianMatchingPoly_sup_edge (⊥ : SimpleGraph (Fin 2))
    (by decide : (0 : Fin 2) ≠ 1) (by simp), laplacianMatchingPoly_bot_fin_two]
  have hsub : ∀ i : Fin 2,
      weightedMatchingPoly
        ((⊥ : SimpleGraph (Fin 2)).induce {x : Fin 2 | x ≠ i})
        (fun x ↦ ((⊥ : SimpleGraph (Fin 2)).degree x.1 : ℝ)) = Polynomial.X := by
    intro i
    have hdeg0 : (fun x : {x : Fin 2 | x ≠ i} ↦
        ((⊥ : SimpleGraph (Fin 2)).degree x.1 : ℝ)) = 0 := by funext x; simp
    have hcard1 : Fintype.card {x : Fin 2 | x ≠ i} = 1 := by
      rw [card_subtype_ne i, Fintype.card_fin]
    rw [hdeg0, weightedMatchingPoly_zero_weights,
      SimpleGraph.matchingPoly_eq_sum_edgeMatchingCount, hcard1]
    simp
  rw [hsub 0, hsub 1]; ring

/-- Root multiset of `laplacianMatchingPoly (⊤ : SimpleGraph (Fin 2))`: `{2, 0}`. -/
theorem roots_laplacianMatchingPoly_top_fin_two :
    (laplacianMatchingPoly (⊤ : SimpleGraph (Fin 2))).roots = {2, 0} := by
  have hfac : laplacianMatchingPoly (⊤ : SimpleGraph (Fin 2)) =
      (Polynomial.X - Polynomial.C (2 : ℝ)) * (Polynomial.X - Polynomial.C (0 : ℝ)) := by
    rw [laplacianMatchingPoly_top_fin_two]; simp only [map_ofNat, map_zero]; ring
  rw [hfac, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  exact Multiset.singleton_add 2 {0}

private lemma sortedRootsDesc_laplacianMatchingPoly_top_fin_two :
    (laplacianMatchingPoly (⊤ : SimpleGraph (Fin 2))).sortedRootsDesc = [2, 0] := by
  have hperm : (laplacianMatchingPoly (⊤ : SimpleGraph (Fin 2))).sortedRootsDesc.Perm [2, 0] := by
    rw [← Multiset.coe_eq_coe, Polynomial.coe_sortedRootsDesc,
      roots_laplacianMatchingPoly_top_fin_two]
    rfl
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (Polynomial.pairwise_ge_sortedRootsDesc _) (by simp)

/-- Largest Laplacian matching root of `K_2` (`⊤ : SimpleGraph (Fin 2)`): `\lambda_1(K_2) = 2`. -/
theorem laplacianMatchingRoot_top_fin_two_zero :
    laplacianMatchingRoot (⊤ : SimpleGraph (Fin 2)) 0 = 2 := by
  rw [laplacianMatchingRoot_def]
  exact list_getElem_of_eq sortedRootsDesc_laplacianMatchingPoly_top_fin_two 0 _ (by decide)

/-- Second Laplacian matching root of `K_2` (`⊤ : SimpleGraph (Fin 2)`): `\lambda_2(K_2) = 0`. -/
theorem laplacianMatchingRoot_top_fin_two_one :
    laplacianMatchingRoot (⊤ : SimpleGraph (Fin 2)) 1 = 0 := by
  rw [laplacianMatchingRoot_def]
  exact list_getElem_of_eq sortedRootsDesc_laplacianMatchingPoly_top_fin_two 1 _ (by decide)

end Witnesses

end Papers.arxiv_2605_01760
