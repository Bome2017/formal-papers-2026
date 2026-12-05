module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kauê Cardoso, "Line Multigraphs of
   Hypergraphs" ("Line Multigraphs of General Hypergraphs"), arXiv:2601.09174v2 (2026-07-27),
   https://arxiv.org/abs/2601.09174. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2601_09174.GraphMatrixSupport
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Regular

/-!
# Degree Extrema, Regularity, and Adjacency Matrices of Multigraphs

This module develops multigraph degree extrema (`graphMaxDegree`, `graphMinDegree`), average
degree (`graphAvgDegree`), regularity (`IsRegularGraph`), and real/semiring adjacency matrices
(`graphAdjMatrix`) on Mathlib's multigraph carrier `Graph α β`, strictly inside
`namespace Papers.arxiv_2601_09174`, under standard Lean axioms.

## Main declarations

* **Degree extrema, average degree, and regularity**: `graphMaxDegree`, `graphMinDegree`,
  `graphAvgDegree`, `IsRegularGraph`, `degree_le_graphMaxDegree`, `graphMinDegree_le_degree`,
  `graphMinDegree_le_graphMaxDegree`, `graphAvgDegree_eq_sum_div`,
  `card_mul_graphAvgDegree_eq_sum`, `graphAvgDegree_nonneg`, `graphMinDegree_le_graphAvgDegree`,
  `graphAvgDegree_le_graphMaxDegree`, `isRegularGraph_iff`,
  `isRegularGraph_iff_forall_degree_eq`, `isRegularGraph_iff_minDegree_eq_maxDegree`,
  `isoGraph_maxDegree_eq`, `isoGraph_minDegree_eq`, `isoGraph_isRegularGraph_iff`,
  `degree_eq_sum_edgeMultiplicity`.
* **Multigraph adjacency matrix**: `graphAdjMatrix`, `graphAdjMatrix_def`,
  `graphAdjMatrix_apply_self`, `graphAdjMatrix_apply_of_ne`, `graphAdjMatrix_apply_eq_ite`,
  `graphAdjMatrix_apply_of_loopless`, `transpose_graphAdjMatrix`, `isSymm_graphAdjMatrix`,
  `isHermitian_graphAdjMatrix`, `graphAdjMatrix_nonneg`, `isoGraph_edgeMultiplicity_eq`,
  `isoGraph_adjMatrix_reindex`, `isoGraph_charpoly_adjMatrix_eq`, `graphAdjMatrix_mulVec_one_apply`.

## Source correspondence

Corresponds to `Line_Arxiv.tex` (`arXiv:2601.09174v2`):
* Section 2 (lines 153–156): `graphMaxDegree`, `graphMinDegree`,
  `graphAvgDegree`, `IsRegularGraph`, and their API lemmas.
* Section 4 (lines 383–385): `graphAdjMatrix` and its symmetry, Hermitian,
  nonnegativity, isomorphism, and row-sum properties.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_09174

open Set
open scoped Graph Matrix

/-! ### 1. Degree Extrema, Average Degree, and Regularity -/

section DegreeExtrema

variable {α β α' β' : Type*}

private theorem ncard_biUnion_finset_aux {ι γ : Type*} (s : Finset ι) (f : ι → Set γ)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfs : (⋃ i ∈ s, f i).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd hfa hfs,
      ih (hdisj.subset (by simp)) (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))]

/-- Maximum vertex degree `Δ(G)` of a multigraph `G`, defined as `sSup (graphDegree G '' V(G))`. -/
noncomputable def graphMaxDegree (G : Graph α β) : ℕ :=
  sSup (graphDegree G '' V(G))

/-- Minimum vertex degree `δ(G)` of a multigraph `G`, defined as `sInf (graphDegree G '' V(G))`. -/
noncomputable def graphMinDegree (G : Graph α β) : ℕ :=
  sInf (graphDegree G '' V(G))

/-- Average vertex degree `d(G)` of a multigraph `G`. -/
noncomputable def graphAvgDegree (G : Graph α β) : ℝ :=
  (∑ᶠ v ∈ V(G), (graphDegree G v : ℝ)) / (V(G).ncard : ℝ)

/-- A multigraph `G` is regular if it is `d`-regular for some natural number `d`. -/
def IsRegularGraph (G : Graph α β) : Prop :=
  ∃ d : ℕ, G.IsRegularOfDegree d

/-- Definitional unfolding of `graphMaxDegree`. -/
lemma graphMaxDegree_def (G : Graph α β) : graphMaxDegree G = sSup (graphDegree G '' V(G)) := (rfl)

/-- Definitional unfolding of `graphMinDegree`. -/
lemma graphMinDegree_def (G : Graph α β) : graphMinDegree G = sInf (graphDegree G '' V(G)) := (rfl)

/-- Definitional unfolding of `graphAvgDegree`. -/
lemma graphAvgDegree_def (G : Graph α β) :
    graphAvgDegree G = (∑ᶠ v ∈ V(G), (graphDegree G v : ℝ)) / (V(G).ncard : ℝ) := (rfl)

/-- Definitional unfolding of `IsRegularGraph`. -/
lemma isRegularGraph_def (G : Graph α β) :
    IsRegularGraph G ↔ ∃ d : ℕ, G.IsRegularOfDegree d := Iff.rfl

/-- Characterization of `IsRegularGraph` as existence of a common degree parameter. -/
theorem isRegularGraph_iff (G : Graph α β) :
    IsRegularGraph G ↔ ∃ d : ℕ, G.IsRegularOfDegree d := Iff.rfl

/-- Every vertex degree in a finite-vertex multigraph is at most `graphMaxDegree G`. -/
theorem degree_le_graphMaxDegree {G : Graph α β} (hV : V(G).Finite) {v : α} (hv : v ∈ V(G)) :
    graphDegree G v ≤ graphMaxDegree G :=
  le_csSup (hV.image (graphDegree G)).bddAbove (mem_image_of_mem (graphDegree G) hv)

/-- Every vertex degree is at least `graphMinDegree G`. -/
theorem graphMinDegree_le_degree {G : Graph α β} {v : α} (hv : v ∈ V(G)) :
    graphMinDegree G ≤ graphDegree G v :=
  Nat.sInf_le (mem_image_of_mem (graphDegree G) hv)

/-- For a finite-vertex multigraph, `graphMinDegree G ≤ graphMaxDegree G`. -/
theorem graphMinDegree_le_graphMaxDegree {G : Graph α β} (hV : V(G).Finite) :
    graphMinDegree G ≤ graphMaxDegree G := by
  rcases V(G).eq_empty_or_nonempty with h0 | ⟨v, hv⟩
  · simp [graphMinDegree_def, graphMaxDegree_def, h0]
  · exact (graphMinDegree_le_degree hv).trans (degree_le_graphMaxDegree hV hv)

/-- If every vertex in `V(G)` has degree at most `k`, then `graphMaxDegree G ≤ k`. -/
theorem graphMaxDegree_le_of_forall_degree_le {G : Graph α β} {k : ℕ}
    (hk : ∀ v ∈ V(G), graphDegree G v ≤ k) : graphMaxDegree G ≤ k := by
  rcases V(G).eq_empty_or_nonempty with h0 | ⟨v, hv⟩
  · simp [graphMaxDegree_def, h0]
  · exact csSup_le (Nonempty.image (graphDegree G) ⟨v, hv⟩)
      (by rintro _ ⟨u, hu, rfl⟩; exact hk u hu)

/-- In a nonempty multigraph, if every vertex has degree at least `k`, then
`k ≤ graphMinDegree G`. -/
theorem le_graphMinDegree_of_forall_le_degree {G : Graph α β} (hne : V(G).Nonempty) {k : ℕ}
    (hk : ∀ v ∈ V(G), k ≤ graphDegree G v) : k ≤ graphMinDegree G :=
  le_csInf (hne.image (graphDegree G)) (by rintro _ ⟨u, hu, rfl⟩; exact hk u hu)

/-- A nonempty finite-vertex multigraph attains `graphMaxDegree G` at some actual vertex. -/
theorem exists_maximal_degree_vertex {G : Graph α β} (hV : V(G).Finite) (hne : V(G).Nonempty) :
    ∃ v ∈ V(G), graphMaxDegree G = graphDegree G v := by
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨v, hv_mem, hmax⟩ :=
    Finset.exists_max_image hV.toFinset (graphDegree G) ⟨v₀, hV.mem_toFinset.mpr hv₀⟩
  have hv : v ∈ V(G) := hV.mem_toFinset.mp hv_mem
  refine ⟨v, hv, le_antisymm ?_ (degree_le_graphMaxDegree hV hv)⟩
  exact graphMaxDegree_le_of_forall_degree_le fun u hu ↦ hmax u (hV.mem_toFinset.mpr hu)

/-- A nonempty multigraph attains `graphMinDegree G` at some actual vertex. -/
theorem exists_minimal_degree_vertex {G : Graph α β} (hne : V(G).Nonempty) :
    ∃ v ∈ V(G), graphMinDegree G = graphDegree G v := by
  obtain ⟨v, hv, hmin⟩ := Nat.sInf_mem (hne.image (graphDegree G))
  exact ⟨v, hv, hmin.symm⟩

/-- On a multigraph with `[Fintype V(G)]`, `graphAvgDegree G` equals the finite sum of vertex
degrees divided by `Fintype.card V(G)`. -/
theorem graphAvgDegree_eq_sum_div (G : Graph α β) [Fintype V(G)] :
    graphAvgDegree G = (∑ v : V(G), (graphDegree G v.1 : ℝ)) / Fintype.card V(G) := by
  classical
  have hfin : V(G).Finite := Set.toFinite V(G)
  rw [graphAvgDegree_def, finsum_mem_eq_finite_toFinset_sum _ hfin, ← Set.fintypeCard_eq_ncard]
  congr 1
  refine Finset.sum_bij (fun x hx ↦ ⟨x, hfin.mem_toFinset.mp hx⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun v _ ↦ ⟨v.1, hfin.mem_toFinset.mpr v.2, rfl⟩) (fun _ _ ↦ rfl)

/-- On a multigraph with `[Fintype V(G)]`, `|V(G)| * graphAvgDegree G` equals the sum of vertex
degrees. -/
theorem card_mul_graphAvgDegree_eq_sum (G : Graph α β) [Fintype V(G)] :
    (Fintype.card V(G) : ℝ) * graphAvgDegree G = ∑ v : V(G), (graphDegree G v.1 : ℝ) := by
  rw [graphAvgDegree_eq_sum_div]
  rcases isEmpty_or_nonempty V(G) with hV | hV
  · simp
  · have hne : (Fintype.card V(G) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [mul_div_cancel₀ _ hne]

/-- Average degree of a multigraph is always nonnegative. -/
theorem graphAvgDegree_nonneg (G : Graph α β) : 0 ≤ graphAvgDegree G := by
  rw [graphAvgDegree_def]
  refine div_nonneg (finsum_nonneg fun v ↦ ?_) (Nat.cast_nonneg _)
  by_cases hv : v ∈ V(G)
  · simp [hv, Nat.cast_nonneg]
  · simp [hv]

/-- For any finite-vertex multigraph, `graphMinDegree G ≤ graphAvgDegree G`. -/
theorem graphMinDegree_le_graphAvgDegree {G : Graph α β} (hV : V(G).Finite) :
    (graphMinDegree G : ℝ) ≤ graphAvgDegree G := by
  rcases V(G).eq_empty_or_nonempty with h0 | hne
  · simp [graphMinDegree_def, graphAvgDegree_def, h0]
  · have hcard : 0 < (V(G).ncard : ℝ) := Nat.cast_pos.mpr (Set.ncard_pos hV |>.mpr hne)
    rw [graphAvgDegree_def, finsum_mem_eq_finite_toFinset_sum _ hV, le_div_iff₀ hcard]
    calc
      (graphMinDegree G : ℝ) * V(G).ncard
          = ∑ _v ∈ hV.toFinset, (graphMinDegree G : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card _ hV]
      _ ≤ ∑ v ∈ hV.toFinset, (graphDegree G v : ℝ) := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        exact Nat.cast_le.mpr (graphMinDegree_le_degree (hV.mem_toFinset.mp hv))

/-- For any finite-vertex multigraph, `graphAvgDegree G ≤ graphMaxDegree G`. -/
theorem graphAvgDegree_le_graphMaxDegree {G : Graph α β} (hV : V(G).Finite) :
    graphAvgDegree G ≤ (graphMaxDegree G : ℝ) := by
  rcases V(G).eq_empty_or_nonempty with h0 | hne
  · simp [graphAvgDegree_def, graphMaxDegree_def, h0]
  · have hcard : 0 < (V(G).ncard : ℝ) := Nat.cast_pos.mpr (Set.ncard_pos hV |>.mpr hne)
    rw [graphAvgDegree_def, finsum_mem_eq_finite_toFinset_sum _ hV, div_le_iff₀ hcard]
    calc
      ∑ v ∈ hV.toFinset, (graphDegree G v : ℝ)
          ≤ ∑ _v ∈ hV.toFinset, (graphMaxDegree G : ℝ) := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        exact Nat.cast_le.mpr (degree_le_graphMaxDegree hV (hV.mem_toFinset.mp hv))
      _ = (graphMaxDegree G : ℝ) * V(G).ncard := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card _ hV]

/-- Under `[G.Loopless]` and `E(G).Finite`, `d`-regularity is equivalent to every vertex having
`graphDegree G v = d`. -/
theorem isRegularOfDegree_iff_forall_degree_eq {G : Graph α β} [G.Loopless] (hE : E(G).Finite)
    (d : ℕ) : G.IsRegularOfDegree d ↔ ∀ v ∈ V(G), graphDegree G v = d := by
  rw [G.isRegularOfDegree_iff_incidenceCount_eq
    (fun x _ ↦ hE.subset (G.incidenceSet_subset_edgeSet x))]
  refine forall₂_congr fun v _ ↦ ?_
  rw [graphDegree_eq_incidenceCount]

/-- Under `[G.Loopless]` and `E(G).Finite`, regularity is equivalent to all actual vertices having
equal degrees. -/
theorem isRegularGraph_iff_forall_degree_eq {G : Graph α β} [G.Loopless] (hE : E(G).Finite) :
    IsRegularGraph G ↔ ∀ u ∈ V(G), ∀ v ∈ V(G), graphDegree G u = graphDegree G v := by
  simp only [isRegularGraph_iff, isRegularOfDegree_iff_forall_degree_eq hE]
  constructor
  · rintro ⟨d, hd⟩ u hu v hv
    rw [hd u hu, hd v hv]
  · intro h
    rcases V(G).eq_empty_or_nonempty with h0 | ⟨v₀, hv₀⟩
    · exact ⟨0, fun u hu ↦ absurd (h0 ▸ hu) (Set.notMem_empty u)⟩
    · exact ⟨graphDegree G v₀, fun u hu ↦ h u hu v₀ hv₀⟩

/-- Under `[G.Loopless]`, `V(G).Finite`, and `E(G).Finite`, regularity is equivalent to
`graphMinDegree G = graphMaxDegree G`. -/
theorem isRegularGraph_iff_minDegree_eq_maxDegree {G : Graph α β} [G.Loopless] (hV : V(G).Finite)
    (hE : E(G).Finite) : IsRegularGraph G ↔ graphMinDegree G = graphMaxDegree G := by
  rw [isRegularGraph_iff_forall_degree_eq hE]
  constructor
  · intro h
    rcases V(G).eq_empty_or_nonempty with h0 | ⟨v₀, hv₀⟩
    · simp [graphMinDegree_def, graphMaxDegree_def, h0]
    · refine le_antisymm (graphMinDegree_le_graphMaxDegree hV) ?_
      exact (le_graphMinDegree_of_forall_le_degree ⟨v₀, hv₀⟩ fun u hu ↦ (h v₀ hv₀ u hu).le).trans'
        (graphMaxDegree_le_of_forall_degree_le fun u hu ↦ (h u hu v₀ hv₀).le)
  · intro heq u hu v hv
    have hu1 : graphMinDegree G ≤ graphDegree G u := graphMinDegree_le_degree hu
    have hu2 : graphDegree G u ≤ graphMaxDegree G := degree_le_graphMaxDegree hV hu
    have hv1 : graphMinDegree G ≤ graphDegree G v := graphMinDegree_le_degree hv
    have hv2 : graphDegree G v ≤ graphMaxDegree G := degree_le_graphMaxDegree hV hv
    omega

/-- In a `d`-regular loopless finite-edge multigraph with a vertex, `graphMinDegree G = d`. -/
theorem isRegularOfDegree_minDegree_eq {G : Graph α β} [G.Loopless] (hE : E(G).Finite)
    (hne : V(G).Nonempty) {d : ℕ} (hreg : G.IsRegularOfDegree d) : graphMinDegree G = d := by
  obtain ⟨v, hv, hmin⟩ := exists_minimal_degree_vertex hne
  rw [hmin, (isRegularOfDegree_iff_forall_degree_eq hE d).mp hreg v hv]

/-- In a `d`-regular loopless finite multigraph with a vertex, `graphMaxDegree G = d`. -/
theorem isRegularOfDegree_maxDegree_eq {G : Graph α β} [G.Loopless] (hV : V(G).Finite)
    (hE : E(G).Finite) (hne : V(G).Nonempty) {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    graphMaxDegree G = d := by
  obtain ⟨v, hv, hmax⟩ := exists_maximal_degree_vertex hV hne
  rw [hmax, (isRegularOfDegree_iff_forall_degree_eq hE d).mp hreg v hv]

/-- In a `d`-regular loopless finite multigraph with a vertex, `graphAvgDegree G = d`. -/
theorem isRegularOfDegree_avgDegree_eq {G : Graph α β} [G.Loopless] (hV : V(G).Finite)
    (hE : E(G).Finite) (hne : V(G).Nonempty) {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    graphAvgDegree G = d := by
  have h1 := graphMinDegree_le_graphAvgDegree hV
  have h2 := graphAvgDegree_le_graphMaxDegree hV
  rw [isRegularOfDegree_minDegree_eq hE hne hreg] at h1
  rw [isRegularOfDegree_maxDegree_eq hV hE hne hreg] at h2
  linarith

private theorem isoGraph_image_degree_eq {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) :
    graphDegree G '' V(G) = graphDegree H '' V(H) := by
  ext d
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(Φ.vertexEquiv ⟨x, hx⟩).1, (Φ.vertexEquiv ⟨x, hx⟩).2, graphIso_degree_eq Φ ⟨x, hx⟩⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(Φ.vertexEquiv.symm ⟨y, hy⟩).1, (Φ.vertexEquiv.symm ⟨y, hy⟩).2, ?_⟩
    simpa only [Equiv.apply_symm_apply] using
      (graphIso_degree_eq Φ (Φ.vertexEquiv.symm ⟨y, hy⟩)).symm

/-- Multigraph isomorphisms preserve `graphMaxDegree`. -/
theorem isoGraph_maxDegree_eq {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) :
    graphMaxDegree G = graphMaxDegree H := by
  rw [graphMaxDegree_def, graphMaxDegree_def, isoGraph_image_degree_eq Φ]

/-- Multigraph isomorphisms preserve `graphMinDegree`. -/
theorem isoGraph_minDegree_eq {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) :
    graphMinDegree G = graphMinDegree H := by
  rw [graphMinDegree_def, graphMinDegree_def, isoGraph_image_degree_eq Φ]

/-- Multigraph isomorphisms preserve `d`-regularity. -/
theorem isoGraph_isRegularOfDegree_iff {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) (d : ℕ) :
    G.IsRegularOfDegree d ↔ H.IsRegularOfDegree d := by
  rw [Graph.isRegularOfDegree_def, Graph.isRegularOfDegree_def]
  constructor
  · intro h y hy
    have hinc := graphIso_encard_incidenceSet_eq Φ (Φ.vertexEquiv.symm ⟨y, hy⟩)
    simp only [Equiv.apply_symm_apply] at hinc
    exact hinc.trans (h _ (Φ.vertexEquiv.symm ⟨y, hy⟩).2)
  · intro h x hx
    have hinc := graphIso_encard_incidenceSet_eq Φ ⟨x, hx⟩
    exact hinc.symm.trans (h _ (Φ.vertexEquiv ⟨x, hx⟩).2)

/-- Multigraph isomorphisms preserve regularity. -/
theorem isoGraph_isRegularGraph_iff {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) :
    IsRegularGraph G ↔ IsRegularGraph H := by
  simp only [isRegularGraph_iff, isoGraph_isRegularOfDegree_iff Φ]

/-- In a finite loopless multigraph, the degree of `u` equals the sum of edge multiplicities
`graphEdgeMultiplicity G u.1 v.1` over all `v : V(G)`. -/
theorem degree_eq_sum_edgeMultiplicity (G : Graph α β) [Fintype V(G)] [G.Loopless] [Finite E(G)]
    (u : V(G)) :
    graphDegree G u.1 = ∑ v : V(G), graphEdgeMultiplicity G u.1 v.1 := by
  have hinc : G.incidenceSet u.1 =
      ⋃ v ∈ (Finset.univ : Finset V(G)), graphLinkEdgeSet G u.1 v.1 := by
    ext e
    simp only [Graph.mem_incidenceSet, Graph.Inc, mem_iUnion, Finset.mem_univ, exists_prop,
      true_and, mem_graphLinkEdgeSet_iff]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨⟨w, hw.right_mem⟩, hw⟩, fun ⟨v, hv⟩ ↦ ⟨v.1, hv⟩⟩
  rw [graphDegree_eq_incidenceCount, Graph.incidenceCount_def, hinc, ncard_biUnion_finset_aux]
  · simp only [← graphEdgeMultiplicity_def]
  · intro v₁ _ v₂ _ hne
    exact disjoint_graphLinkEdgeSet_of_ne_right G (Subtype.coe_ne_coe.mpr hne)
  · intro v _
    exact finite_graphLinkEdgeSet G u.1 v.1

end DegreeExtrema

/-! ### 2. Adjacency Matrix of a Multigraph -/

section AdjMatrix

variable {α β α' β' : Type*}

/-- The adjacency matrix `A(G)` of a multigraph `G` over a semiring `R`, indexed by actual
vertices `V(G)`, with diagonal entries `0` and off-diagonal `(u, v)`-entry equal to the edge
multiplicity `graphEdgeMultiplicity G u.1 v.1` coerced to `R`. -/
noncomputable def graphAdjMatrix (G : Graph α β) (R : Type*) [Semiring R] : Matrix V(G) V(G) R :=
  Matrix.of fun u v ↦
    @ite R (u = v) (Classical.propDecidable _) 0 (graphEdgeMultiplicity G u.1 v.1 : R)

/-- Definitional unfolding of `graphAdjMatrix`. -/
lemma graphAdjMatrix_def (G : Graph α β) (R : Type*) [Semiring R] :
    graphAdjMatrix G R = Matrix.of fun u v ↦
      @ite R (u = v) (Classical.propDecidable _) 0 (graphEdgeMultiplicity G u.1 v.1 : R) := (rfl)

/-- Diagonal entries of `graphAdjMatrix G R` vanish. -/
@[simp, grind =]
theorem graphAdjMatrix_apply_self (G : Graph α β) (R : Type*) [Semiring R] (u : V(G)) :
    graphAdjMatrix G R u u = 0 := by
  simp [graphAdjMatrix_def]

/-- Off-diagonal entries of `graphAdjMatrix G R` equal the coerced edge multiplicity. -/
theorem graphAdjMatrix_apply_of_ne (G : Graph α β) (R : Type*) [Semiring R] {u v : V(G)}
    (huv : u ≠ v) : graphAdjMatrix G R u v = (graphEdgeMultiplicity G u.1 v.1 : R) := by
  simp [graphAdjMatrix_def, huv]

/-- Entrywise conditional formula for `graphAdjMatrix G R` with a given `DecidableEq V(G)`. -/
theorem graphAdjMatrix_apply_eq_ite (G : Graph α β) (R : Type*) [Semiring R] [DecidableEq V(G)]
    (u v : V(G)) :
    graphAdjMatrix G R u v = if u = v then 0 else (graphEdgeMultiplicity G u.1 v.1 : R) := by
  by_cases huv : u = v <;> simp [graphAdjMatrix_def, huv]

/-- In a loopless multigraph, every entry of `graphAdjMatrix G R` equals the coerced edge
multiplicity. -/
theorem graphAdjMatrix_apply_of_loopless (G : Graph α β) [G.Loopless] (R : Type*) [Semiring R]
    (u v : V(G)) : graphAdjMatrix G R u v = (graphEdgeMultiplicity G u.1 v.1 : R) := by
  by_cases huv : u = v
  · subst huv
    have hempty : graphLinkEdgeSet G u.1 u.1 = ∅ := by
      ext e
      simp [mem_graphLinkEdgeSet_iff]
    rw [graphAdjMatrix_apply_self, graphEdgeMultiplicity_def, hempty, Set.ncard_empty,
      Nat.cast_zero]
  · exact graphAdjMatrix_apply_of_ne G R huv

/-- Transposing `graphAdjMatrix G R` leaves it unchanged. -/
@[simp]
theorem transpose_graphAdjMatrix (G : Graph α β) (R : Type*) [Semiring R] :
    (graphAdjMatrix G R)ᵀ = graphAdjMatrix G R := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · rw [Matrix.transpose_apply, graphAdjMatrix_apply_of_ne G R (Ne.symm huv),
      graphAdjMatrix_apply_of_ne G R huv, graphEdgeMultiplicity_symm]

/-- The adjacency matrix of a multigraph is symmetric over any semiring `R`. -/
theorem isSymm_graphAdjMatrix (G : Graph α β) (R : Type*) [Semiring R] :
    (graphAdjMatrix G R).IsSymm :=
  transpose_graphAdjMatrix G R

/-- The adjacency matrix of a multigraph is Hermitian over any semiring with trivial star. -/
theorem isHermitian_graphAdjMatrix (G : Graph α β) (R : Type*) [Semiring R] [Star R]
    [TrivialStar R] : (graphAdjMatrix G R).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_graphAdjMatrix]

/-- Every entry of `graphAdjMatrix G ℝ` is nonnegative. -/
theorem graphAdjMatrix_nonneg (G : Graph α β) (u v : V(G)) : 0 ≤ graphAdjMatrix G ℝ u v := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [graphAdjMatrix_apply_of_ne G ℝ huv]
    exact Nat.cast_nonneg _

/-- Equivalence between link edge sets of corresponding actual vertex pairs under a multigraph
isomorphism `Φ : G.Iso H`. -/
def isoGraph_linkEdgeSetEquiv {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) (u v : V(G)) :
    graphLinkEdgeSet G u.1 v.1 ≃
      graphLinkEdgeSet H (Φ.vertexEquiv u).1 (Φ.vertexEquiv v).1 where
  toFun e := ⟨Φ.edgeEquiv ⟨e.1, graphLinkEdgeSet_subset_edgeSet G u.1 v.1 e.2⟩,
    mem_graphLinkEdgeSet_iff.mpr ((Φ.map_isLink_iff
      ⟨e.1, graphLinkEdgeSet_subset_edgeSet G u.1 v.1 e.2⟩ u v).mpr
      (mem_graphLinkEdgeSet_iff.mp e.2))⟩
  invFun e :=
    have heE : e.1 ∈ E(H) := graphLinkEdgeSet_subset_edgeSet H _ _ e.2
    ⟨Φ.edgeEquiv.symm ⟨e.1, heE⟩, by
      have h1 := Φ.symm.map_isLink_iff ⟨e.1, heE⟩ (Φ.vertexEquiv u) (Φ.vertexEquiv v)
      rw [Φ.symm_edgeEquiv, Φ.symm_vertexEquiv_apply_vertexEquiv,
        Φ.symm_vertexEquiv_apply_vertexEquiv] at h1
      exact mem_graphLinkEdgeSet_iff.mpr (h1.mpr (mem_graphLinkEdgeSet_iff.mp e.2))⟩
  left_inv e := by ext; simp
  right_inv e := by ext; simp

/-- Multigraph isomorphisms preserve edge multiplicities between corresponding actual vertices. -/
theorem isoGraph_edgeMultiplicity_eq {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H)
    (u v : V(G)) :
    graphEdgeMultiplicity H (Φ.vertexEquiv u).1 (Φ.vertexEquiv v).1 =
      graphEdgeMultiplicity G u.1 v.1 := by
  rw [graphEdgeMultiplicity_def, graphEdgeMultiplicity_def]
  exact (Set.ncard_congr' (isoGraph_linkEdgeSetEquiv Φ u v)).symm

/-- Reindexing `graphAdjMatrix H R` along `Φ.vertexEquiv.symm` yields `graphAdjMatrix G R`. -/
theorem isoGraph_adjMatrix_reindex {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) (R : Type*)
    [Semiring R] :
    (graphAdjMatrix H R).reindex Φ.vertexEquiv.symm Φ.vertexEquiv.symm = graphAdjMatrix G R := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  by_cases huv : u = v
  · subst huv; simp
  · have hne : Φ.vertexEquiv u ≠ Φ.vertexEquiv v := fun h ↦ huv (Φ.vertexEquiv.injective h)
    rw [graphAdjMatrix_apply_of_ne H R hne, graphAdjMatrix_apply_of_ne G R huv,
      isoGraph_edgeMultiplicity_eq Φ u v]

/-- Isomorphic finite multigraphs have equal adjacency characteristic polynomials over any
commutative ring `R`. -/
theorem isoGraph_charpoly_adjMatrix_eq (G : Graph α β) (H : Graph α' β') [Fintype V(G)]
    [DecidableEq V(G)] [Fintype V(H)] [DecidableEq V(H)] (Φ : G.Iso H) (R : Type*) [CommRing R] :
    (graphAdjMatrix G R).charpoly = (graphAdjMatrix H R).charpoly := by
  rw [← isoGraph_adjMatrix_reindex Φ R, Matrix.charpoly_reindex]

/-- Multiplying `graphAdjMatrix G R` on the right by the all-ones vector yields the vertex degrees
in a finite loopless multigraph. -/
theorem graphAdjMatrix_mulVec_one_apply (G : Graph α β) [Fintype V(G)] [G.Loopless] [Finite E(G)]
    (R : Type*) [Semiring R] (u : V(G)) :
    (graphAdjMatrix G R *ᵥ fun _ ↦ (1 : R)) u = (graphDegree G u.1 : R) := by
  simp only [Matrix.mulVec, dotProduct, mul_one, graphAdjMatrix_apply_of_loopless]
  rw [← Nat.cast_sum, degree_eq_sum_edgeMultiplicity G u]

end AdjMatrix

end Papers.arxiv_2601_09174
