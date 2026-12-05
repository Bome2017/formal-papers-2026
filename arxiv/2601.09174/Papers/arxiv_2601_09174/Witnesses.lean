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

public import Papers.arxiv_2601_09174.Preliminaries
public import Papers.arxiv_2601_09174.MultigraphAdj
public import Papers.arxiv_2601_09174.RegularityAndCollars
public import Papers.arxiv_2601_09174.HypergraphRepresentations
public import Papers.arxiv_2601_09174.MultigraphSpectrum
public import Papers.arxiv_2601_09174.IncidenceMatrix
public import Papers.arxiv_2601_09174.EssentialCore
public import Papers.arxiv_2601_09174.EssentialCoreGraphs
public import Papers.arxiv_2601_09174.SignlessLaplacianBounds
public import Papers.arxiv_2601_09174.PowerHypergraph

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# TikZ Figure Constructions, Hypothesis-Sharpness Examples, and Joint Non-Vacuity Witnesses

This module formalizes concrete hypergraph and multigraph constructions, sharpness witnesses for
the incidence-dual realization hypothesis and zero-padding power-hypergraph remark, and joint
non-vacuity witnesses on a connected simple non-uniform, non-edge-regular hypergraph for Kauê
Cardoso, "Line Multigraphs of General Hypergraphs" (`arXiv:2601.09174v2`, `Line_Arxiv.tex`),
strictly inside `namespace Papers.arxiv_2601_09174` under standard Lean axioms.

## Main declarations & source correspondence (`Line_Arxiv.tex`)

* **TikZ collar example (, lines 251–295)**: `figureCollar`,
  `figureCollar_def`, `figureCollar_vertexSet`, `figureCollar_edgeSet`, `figureCollar_spec`,
  `figureCollar_essentialCore_spec`.
* **Concrete `(P₄)^5_2` power-hypergraph witness**: `figurePowerP4`, `figurePowerP4_def`,
  `figurePowerP4_spec`.
* **Sharpness & non-vacuity witnesses for  (lines 310–317)**:
  `sharpness_prop_all_multigraphs_K2`, `sharpness_prop_all_multigraphs_B22`,
  `sharpness_prop_all_multigraphs_P3`, `hasAtLeastTwoDistinctNeighbors_K3`,
  `witness_prop_all_multigraphs_K3`.
* **Zero-padding witness for the Remark at lines 681–683 (`q = 0`, `k = r * t = 2`)**:
  `power_zero_padding_K4_witness`.
* **Joint non-vacuity witnesses on a non-uniform, non-edge-regular hypergraph**:
  `nonUniformWitness`, `nonUniformWitness_def`, `nonUniformWitness_vertexSet`,
  `nonUniformWitness_edgeSet`, `nonUniformWitness_spec`, `nonUniformWitness_power_spec`,
  `nonUniformWitness_essentialCore_spec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_09174

open scoped Finset Graph Hypergraph Matrix Polynomial Sym2

/-! ### 1. Shared Helper Lemmas for Simple-Graph Hypergraphs -/

private lemma isSimpleHypergraph_of_isUniform {V : Type*} {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r)
    (hu : H.IsUniform r) : IsSimpleHypergraph H :=
  (isSimpleHypergraph_def H).mpr ⟨hu.hasNonemptyEdges (by omega),
    fun e he ↦ ⟨hu.finite_of_mem he, (hu.ncard_eq he).symm ▸ hr⟩,
    fun e₁ he₁ e₂ he₂ hsub ↦ Set.eq_of_subset_of_ncard_le hsub
      (by rw [hu.ncard_eq he₁, hu.ncard_eq he₂]) (hu.finite_of_mem he₂)⟩

private lemma toHypergraph_isConnected {U : Type*} {G : SimpleGraph U} (hG : G.Connected) :
    G.toHypergraph.IsConnected := by
  obtain ⟨v₀⟩ := hG.nonempty
  refine (Hypergraph.isConnected_def _).mpr ⟨⟨v₀, Set.mem_univ v₀⟩, fun u _ v _ ↦ ?_⟩
  obtain ⟨w⟩ := hG u v
  have hwalk : ∀ {a b : U}, G.Walk a b → G.toHypergraph.VertReachable a b := fun p ↦ by
    induction p with
    | nil => exact Hypergraph.VertReachable.refl (Set.mem_univ _)
    | @cons x y _ hxy _ ih =>
      exact (Hypergraph.VertReachable.of_mem_edgeSet
        (SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr hxy)
        (Set.mem_insert x {y}) (Set.mem_insert_of_mem x (Set.mem_singleton y))).trans ih
  exact hwalk w

private lemma completeGraph_fin_connected {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.completeGraph (Fin n)).Connected where
  preconnected u v := if huv : u = v then huv ▸ SimpleGraph.Reachable.refl u
    else SimpleGraph.Adj.reachable huv
  nonempty := ⟨⟨0, hn⟩⟩

private lemma isUnit_of_mul_eq_one_of_isSymm {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (hAB : A * B = 1) : IsUnit A := by
  have ht := congrArg Matrix.transpose hAB
  rw [Matrix.transpose_mul, Matrix.transpose_one, hA.eq, hB.eq] at ht
  exact ⟨⟨A, B, hAB, ht⟩, rfl⟩

private lemma toHypergraph_size_eq_card_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : G.toHypergraph.size = #G.edgeFinset := by
  let f : Sym2 (Fin n) → Set (Fin n) := fun s ↦ {x | x ∈ s}
  have hinj : Function.Injective f := fun _ _ h ↦ Sym2.ext (Set.ext_iff.mp h)
  have hE : E(G.toHypergraph) = f '' (G.edgeFinset : Set (Sym2 (Fin n))) := by
    ext e
    simp only [SimpleGraph.toHypergraph_edgeSet, Set.mem_ofPred_eq, Set.mem_image,
      Finset.mem_coe, SimpleGraph.mem_edgeFinset]
    refine ⟨fun ⟨u, v, huv, h⟩ ↦ ⟨s(u, v), huv, h ▸ by ext x; simp [f]⟩, fun ⟨s, hs, h⟩ ↦ ?_⟩
    induction s using Sym2.ind with | _ u v => exact ⟨u, v, hs, h ▸ by ext x; simp [f]⟩
  rw [Hypergraph.size_def, hE, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

/-! ### 2. Twenty-One-Vertex Three-Uniform Collar Hypergraph -/

/-- The `21`-vertex, `14`-hyperedge `3`-uniform collar hypergraph on `Fin 21`, partitioned into
seven blue triples and seven gray triples. -/
def figureCollar : Hypergraph (Fin 21) where
  vertexSet := Set.univ
  edgeSet :=
    {{0, 1, 2}, {3, 9, 10}, {4, 11, 12}, {5, 13, 14}, {6, 15, 16}, {7, 17, 18}, {8, 19, 20},
     {0, 3, 4}, {1, 5, 6}, {2, 7, 8}, {9, 13, 17}, {10, 14, 18}, {11, 15, 19}, {12, 16, 20}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Definitional unfolding of `figureCollar`. -/
lemma figureCollar_def :
    figureCollar =
      { vertexSet := Set.univ
        edgeSet :=
          {{0, 1, 2}, {3, 9, 10}, {4, 11, 12}, {5, 13, 14}, {6, 15, 16}, {7, 17, 18},
           {8, 19, 20}, {0, 3, 4}, {1, 5, 6}, {2, 7, 8}, {9, 13, 17}, {10, 14, 18},
           {11, 15, 19}, {12, 16, 20}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := (rfl)

/-- The vertex set of `figureCollar` is `Set.univ`. -/
@[simp] theorem figureCollar_vertexSet : V(figureCollar) = Set.univ := (rfl)

/-- The hyperedge set of `figureCollar` consists of the `14` triples on `Fin 21`. -/
theorem figureCollar_edgeSet :
    E(figureCollar) =
      {{0, 1, 2}, {3, 9, 10}, {4, 11, 12}, {5, 13, 14}, {6, 15, 16}, {7, 17, 18}, {8, 19, 20},
       {0, 3, 4}, {1, 5, 6}, {2, 7, 8}, {9, 13, 17}, {10, 14, 18}, {11, 15, 19}, {12, 16, 20}} :=
  (rfl)

private def figureCollarFinset : Fin 14 → Finset (Fin 21) :=
  ![{0, 1, 2}, {3, 9, 10}, {4, 11, 12}, {5, 13, 14}, {6, 15, 16}, {7, 17, 18}, {8, 19, 20},
    {0, 3, 4}, {1, 5, 6}, {2, 7, 8}, {9, 13, 17}, {10, 14, 18}, {11, 15, 19}, {12, 16, 20}]

private lemma figureCollarFinset_card : ∀ i : Fin 14, #(figureCollarFinset i) = 3 := by decide
private lemma figureCollarFinset_injective : Function.Injective figureCollarFinset := by decide
private lemma figureCollarFinset_deg_two :
    ∀ v : Fin 21, #(Finset.univ.filter fun i : Fin 14 ↦ v ∈ figureCollarFinset i) = 2 := by decide
private lemma figureCollarFinset_color_sep :
    ∀ i j : Fin 14, i ≠ j →
      (∃ v : Fin 21, v ∈ figureCollarFinset i ∧ v ∈ figureCollarFinset j) →
      (decide (i.1 < 7) ≠ decide (j.1 < 7)) := by decide
private lemma figureCollarFinset_step :
    ∀ x : Fin 21, x ≠ 0 → ∃ u : Fin 21, u.1 < x.1 ∧
      ∃ i : Fin 14, u ∈ figureCollarFinset i ∧ x ∈ figureCollarFinset i := by decide

private lemma figureCollar_edgeSet_eq_range :
    E(figureCollar) = Set.range fun i : Fin 14 ↦ (figureCollarFinset i : Set (Fin 21)) := by
  ext e; rw [figureCollar_edgeSet, Set.mem_range]; constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, by simp [figureCollarFinset]⟩, ⟨1, by simp [figureCollarFinset]⟩,
      ⟨2, by simp [figureCollarFinset]⟩, ⟨3, by simp [figureCollarFinset]⟩,
      ⟨4, by simp [figureCollarFinset]⟩, ⟨5, by simp [figureCollarFinset]⟩,
      ⟨6, by simp [figureCollarFinset]⟩, ⟨7, by simp [figureCollarFinset]⟩,
      ⟨8, by simp [figureCollarFinset]⟩, ⟨9, by simp [figureCollarFinset]⟩,
      ⟨10, by simp [figureCollarFinset]⟩, ⟨11, by simp [figureCollarFinset]⟩,
      ⟨12, by simp [figureCollarFinset]⟩, ⟨13, by simp [figureCollarFinset]⟩]
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [figureCollarFinset]

private lemma figureCollar_coe_injective :
    Function.Injective (fun i : Fin 14 ↦ (figureCollarFinset i : Set (Fin 21))) :=
  fun _ _ h ↦ figureCollarFinset_injective (Finset.coe_inj.mp h)

private lemma figureCollar_mem_edgeSet (i : Fin 14) :
    (figureCollarFinset i : Set (Fin 21)) ∈ E(figureCollar) := by
  rw [figureCollar_edgeSet_eq_range]; exact ⟨i, rfl⟩

/-- Structural and spectral verification of `figureCollar`: order `21`, size `14`, simple,
connected, `3`-uniform collar whose line multigraph is bipartite and `3`-regular and has `-3` as
an adjacency eigenvalue. -/
theorem figureCollar_spec :
    let L := lineMultigraph figureCollar
    let _ : Fintype (Graph.vertexSet L) := Fintype.ofFinite (Graph.vertexSet L)
    let _ : DecidableEq (Graph.vertexSet L) := Classical.typeDecidableEq _
    figureCollar.order = 21 ∧ figureCollar.size = 14 ∧
      IsSimpleHypergraph figureCollar ∧ figureCollar.IsConnected ∧
      figureCollar.IsUniform 3 ∧ IsCollar figureCollar ∧
      L.toSimpleGraph.IsBipartite ∧ L.IsRegularOfDegree 3 ∧
      (graphAdjMatrix L ℝ).charpoly.IsRoot (-3) := by
  dsimp only; let L := lineMultigraph figureCollar
  let _ : Fintype (Graph.vertexSet L) := Fintype.ofFinite (Graph.vertexSet L)
  let _ : DecidableEq (Graph.vertexSet L) := Classical.typeDecidableEq _
  have hord : figureCollar.order = 21 := by
    rw [Hypergraph.order_def, figureCollar_vertexSet]; simp
  have hsize : figureCollar.size = 14 := by
    rw [Hypergraph.size_def, figureCollar_edgeSet_eq_range,
      Set.ncard_range_of_injective figureCollar_coe_injective, Nat.card_fin]
  have hu3 : figureCollar.IsUniform 3 := by
    rw [Hypergraph.isUniform_def, figureCollar_edgeSet_eq_range]; rintro _ ⟨i, rfl⟩
    exact ⟨Finset.finite_toSet _, by rw [Set.ncard_coe_finset, figureCollarFinset_card i]⟩
  have hconn : figureCollar.IsConnected := by
    refine (Hypergraph.isConnected_def _).mpr ⟨⟨0, by simp⟩, fun u _ v _ ↦ ?_⟩
    have h0 : ∀ n : ℕ, ∀ x : Fin 21, x.1 = n → figureCollar.VertReachable 0 x := by
      intro n; induction n using Nat.strong_induction_on with
      | ind _ ih =>
        intro x hxk; by_cases hx0 : x = 0
        · subst hx0; exact Hypergraph.VertReachable.refl (by simp)
        · obtain ⟨w, hwx, i, hwi, hxi⟩ := figureCollarFinset_step x hx0
          exact (ih w.1 (hxk ▸ hwx) w rfl).trans
            (Hypergraph.VertReachable.of_mem_edgeSet (figureCollar_mem_edgeSet i) hwi hxi)
    exact (h0 u.1 u rfl).symm.trans (h0 v.1 v rfl)
  have hreg2 : figureCollar.IsRegularOfDegree 2 := by
    rw [Hypergraph.isRegularOfDegree_iff]; intro v _
    have hinc : figureCollar.incEdges v =
        (fun i : Fin 14 ↦ (figureCollarFinset i : Set (Fin 21))) ''
          (Finset.univ.filter fun i : Fin 14 ↦ v ∈ figureCollarFinset i : Set (Fin 14)) := by
      ext e; simp only [Hypergraph.mem_incEdges_iff, figureCollar_edgeSet_eq_range, Set.mem_range,
        Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩, hv⟩; exact ⟨i, hv, rfl⟩
      · rintro ⟨i, hv, rfl⟩; exact ⟨⟨i, rfl⟩, hv⟩
    rw [Hypergraph.degree_def, hinc, Set.ncard_image_of_injective _ figureCollar_coe_injective,
      Set.ncard_coe_finset, figureCollarFinset_deg_two v]
  let idxEquiv : Fin 14 ≃ E(figureCollar) := Equiv.ofBijective
    (fun i ↦ ⟨figureCollarFinset i, figureCollar_mem_edgeSet i⟩)
    ⟨fun _ _ h ↦ figureCollar_coe_injective (Subtype.mk.inj h), fun e ↦ by
      have he_mem : e.1 ∈ Set.range fun i : Fin 14 ↦ (figureCollarFinset i : Set (Fin 21)) := by
        rw [← figureCollar_edgeSet_eq_range]; exact e.2
      obtain ⟨i, hi⟩ := he_mem; exact ⟨i, Subtype.ext hi⟩⟩
  have hidx_coe : ∀ i : Fin 14, (idxEquiv i : Set (Fin 21)) = figureCollarFinset i := fun _ ↦ rfl
  have hcol : IsCollar figureCollar := by
    rw [isCollar_iff]
    refine ⟨hreg2, ⟨fun e ↦ if (idxEquiv.symm e).1 < 7 then 0 else 1, ?_⟩⟩
    rw [isEdgeColoring_iff]; intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
    set i := idxEquiv.symm e₁; set j := idxEquiv.symm e₂
    have hij : i ≠ j := fun h ↦ hne (idxEquiv.symm.injective h)
    have hvi : v ∈ figureCollarFinset i := by
      have h := idxEquiv.apply_symm_apply e₁; rwa [← Finset.mem_coe, ← hidx_coe i, h]
    have hvj : v ∈ figureCollarFinset j := by
      have h := idxEquiv.apply_symm_apply e₂; rwa [← Finset.mem_coe, ← hidx_coe j, h]
    have hsep := figureCollarFinset_color_sep i j hij ⟨v, hvi, hvj⟩
    by_cases hi : i.1 < 7 <;> by_cases hj : j.1 < 7 <;> simp_all
  obtain ⟨hbip, hregL⟩ := isRegular_isBipartite_of_isUniform_isCollar (Set.toFinite _) hu3 hcol
  exact ⟨hord, hsize, isSimpleHypergraph_of_isUniform (by omega) hu3, hconn, hu3, hcol, hbip,
    hregL, by
      simpa using neg_uniform_isRoot_charpoly_of_isCollar figureCollar hu3 hcol
        ⟨_, figureCollar_mem_edgeSet 0⟩⟩

/-- Essential-core and multiplicity verification for `figureCollar`: its essential core is the
entire hypergraph `figureCollar`, and `-3` is an adjacency eigenvalue of
`lineMultigraph figureCollar` with algebraic multiplicity at least `1`. -/
theorem figureCollar_essentialCore_spec :
    let _ : Fintype (Graph.vertexSet (lineMultigraph figureCollar)) :=
      Fintype.ofFinite (Graph.vertexSet (lineMultigraph figureCollar))
    let _ : DecidableEq (Graph.vertexSet (lineMultigraph figureCollar)) :=
      Classical.typeDecidableEq _
    essentialCore figureCollar = figureCollar ∧
      1 ≤ (graphAdjMatrix (lineMultigraph figureCollar) ℝ).charpoly.rootMultiplicity (-3) := by
  dsimp only
  let _ : Fintype (Graph.vertexSet (lineMultigraph figureCollar)) :=
    Fintype.ofFinite (Graph.vertexSet (lineMultigraph figureCollar))
  let _ : DecidableEq (Graph.vertexSet (lineMultigraph figureCollar)) :=
    Classical.typeDecidableEq _
  obtain ⟨-, -, -, -, hu3, hcol, -, -, -⟩ := figureCollar_spec
  have hmaxR : figureCollar.maxRank = 3 := hu3.maxRank_eq ⟨_, figureCollar_mem_edgeSet 0⟩
  have hsub_self : figureCollar.IsSubhypergraph figureCollar :=
    ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  have hu_max : figureCollar.IsUniform figureCollar.maxRank := hmaxR.symm ▸ hu3
  have hE_eq : essentialCoreEdges figureCollar = E(figureCollar) :=
    Set.Subset.antisymm (essentialCoreEdges_subset_edgeSet figureCollar)
      (collar_edgeSet_subset_essentialCoreEdges hsub_self hcol.isRegularOfDegree hu_max)
  have hcore_eq : essentialCore figureCollar = figureCollar := by
    ext x
    · rw [essentialCore_vertexSet, hE_eq, figureCollar_vertexSet]
      refine ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ?_⟩
      have hpos : 0 < #(Finset.univ.filter fun i : Fin 14 ↦ x ∈ figureCollarFinset i) := by
        rw [figureCollarFinset_deg_two x]; omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact Set.mem_sUnion_of_mem (Finset.mem_filter.mp hi).2 (figureCollar_mem_edgeSet i)
    · rw [essentialCore_edgeSet, hE_eq]
  obtain ⟨hreg2, f, hf⟩ := (isCollar_iff figureCollar).mp hcol
  have hne_vec : collarSignedVec figureCollar figureCollar f ≠ 0 := by
    intro hzero
    let e₀ : E(figureCollar) := ⟨_, figureCollar_mem_edgeSet 0⟩
    have hv := congrFun hzero e₀
    have hfin2 : f e₀ = 0 ∨ f e₀ = 1 := by
      have hlt := (f e₀).2; omega
    rcases hfin2 with h0 | h1
    · rw [collarSignedVec_apply_zero figureCollar figureCollar f e₀.2 h0] at hv; norm_num at hv
    · rw [collarSignedVec_apply_one figureCollar figureCollar f e₀.2 h1] at hv; norm_num at hv
  have hli : LinearIndependent ℝ (fun _ : Fin 1 ↦ collarSignedVec figureCollar figureCollar f) :=
    linearIndependent_unique_iff.mpr hne_vec
  have hmult := collar_family_le_rootMultiplicity_neg_maxRank figureCollar
    (fun _ : Fin 1 ↦ figureCollar) (fun _ : Fin 1 ↦ f) (fun _ ↦ hsub_self) (fun _ ↦ hreg2)
    (fun _ ↦ hf) (fun _ ↦ hu_max) hli
  rw [hmaxR] at hmult
  exact ⟨hcore_eq, by simpa using hmult⟩

/-! ### 3. Five-Uniform Power Hypergraph of the Four-Vertex Path -/

/-- The `5`-uniform power hypergraph `(P₄)^5_2` obtained from `SimpleGraph.pathGraph 4` with
expansion factor `t = 2` and hyperedge padding `q = 1`. -/
def figurePowerP4 : Hypergraph ((Fin 4 × Fin 2) ⊕ (Set (Fin 4) × Fin 1)) :=
  powerHypergraph (SimpleGraph.pathGraph 4).toHypergraph 2 1

/-- Definitional unfolding of `figurePowerP4`. -/
lemma figurePowerP4_def :
    figurePowerP4 = powerHypergraph (SimpleGraph.pathGraph 4).toHypergraph 2 1 := (rfl)

/-- Structural and line-multigraph verification of `figurePowerP4`: order `11`, size `3`, simple,
connected, `5`-uniform of rank and co-rank `5`, with line multigraph isomorphic to
`scaledMultigraph 2 (lineMultigraph (SimpleGraph.pathGraph 4).toHypergraph)`. -/
theorem figurePowerP4_spec :
    figurePowerP4.order = 11 ∧ figurePowerP4.size = 3 ∧
      IsSimpleHypergraph figurePowerP4 ∧ figurePowerP4.IsConnected ∧
      figurePowerP4.IsUniform 5 ∧ figurePowerP4.maxRank = 5 ∧ coRank figurePowerP4 = 5 ∧
      Nonempty ((lineMultigraph figurePowerP4).Iso
        (scaledMultigraph 2 (lineMultigraph (SimpleGraph.pathGraph 4).toHypergraph))) := by
  let P4 := (SimpleGraph.pathGraph 4).toHypergraph
  have hu2 : P4.IsUniform 2 := (SimpleGraph.pathGraph 4).toHypergraph_isUniform
  have hsimpP4 : IsSimpleHypergraph P4 := isSimpleHypergraph_of_isUniform (le_refl 2) hu2
  have hordP4 : P4.order = 4 := by
    rw [Hypergraph.order_def, SimpleGraph.toHypergraph_vertexSet]; simp
  have hsizeP4 : P4.size = 3 := by
    change (SimpleGraph.pathGraph 4).toHypergraph.size = 3
    rw [toHypergraph_size_eq_card_edgeFinset]; decide
  have heEP4 : E(P4).Nonempty :=
    ⟨{0, 1}, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr
      (by simp [SimpleGraph.pathGraph_adj])⟩
  have hneF : E(figurePowerP4).Nonempty := by
    rw [figurePowerP4_def, powerHypergraph_edgeSet]; exact heEP4.image _
  have hu5 : figurePowerP4.IsUniform 5 := figurePowerP4_def ▸ powerHypergraph_isUniform hu2 2 1
  refine ⟨by rw [figurePowerP4_def, powerHypergraph_order (Set.toFinite _) 2 1, hordP4, hsizeP4],
    by rw [figurePowerP4_def, powerHypergraph_size P4 (by omega) 1, hsizeP4],
    figurePowerP4_def ▸ powerHypergraph_isSimpleHypergraph (by omega) 1 hsimpP4,
    figurePowerP4_def ▸ powerHypergraph_isConnected (by omega) 1
      (toHypergraph_isConnected (SimpleGraph.connected_pathGraph_add_one 3)) heEP4
      hsimpP4.hasNonemptyEdges,
    hu5, hu5.maxRank_eq hneF, coRank_eq_of_isUniform hu5 hneF,
    ⟨lineMultigraphPowerIsoScaled P4 (by omega) 1⟩⟩

/-! ### 4. Sharpness Witnesses for Incidence-Dual Multigraph Realizations -/

/-- Sharpness witness on `K₂`: `G = Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 2))` is
connected and loopless with `graphMaxDegree G = 1`, fails `HasAtLeastTwoDistinctNeighbors G`, and
admits no simple hypergraph `H` in any universe satisfying `H.maxRank = 1` and
`Nonempty ((lineMultigraph H).Iso G)`. -/
theorem sharpness_prop_all_multigraphs_K2.{u} :
    let G := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 2))
    G.Connected ∧ G.Loopless ∧ graphMaxDegree G = 1 ∧
      ¬ HasAtLeastTwoDistinctNeighbors G ∧
      ∀ {V : Type u} (H : Hypergraph V),
        ¬ (IsSimpleHypergraph H ∧ H.maxRank = 1 ∧ Nonempty ((lineMultigraph H).Iso G)) := by
  dsimp only; set K2 := SimpleGraph.completeGraph (Fin 2); set G := Graph.ofSimpleGraph K2
  have hconn : G.Connected := Graph.connected_iff_toSimpleGraph_connected.mpr
    ((Graph.toSimpleGraphOfSimpleGraphIso K2).connected_iff.mpr
      (completeGraph_fin_connected (by omega)))
  have hdeg : ∀ i : Fin 2, graphDegree G i = 1 := fun i ↦ by
    rw [graphDegree_ofSimpleGraph]; fin_cases i <;> decide
  have hmax : graphMaxDegree G = 1 := le_antisymm
    (graphMaxDegree_le_of_forall_degree_le fun i _ ↦ (hdeg i).le)
    ((hdeg 0).symm.trans_le (degree_le_graphMaxDegree (Set.toFinite _) (Set.mem_univ 0)))
  have hnot_two : ¬ HasAtLeastTwoDistinctNeighbors G := by
    intro htwo
    obtain ⟨v, w, hvw, hv, hw⟩ := (hasAtLeastTwoDistinctNeighbors_iff G).mp htwo 0 (Set.mem_univ 0)
    have h0v : (0 : Fin 2) ≠ v := hv.ne
    have h0w : (0 : Fin 2) ≠ w := hw.ne
    fin_cases v <;> fin_cases w <;> simp_all
  refine ⟨hconn, inferInstance, hmax, hnot_two, fun {V} H ⟨hsimp, hrank, ⟨Φ⟩⟩ ↦ ?_⟩
  have hfinL : Finite (Graph.vertexSet (lineMultigraph H)) :=
    Finite.of_equiv (Graph.vertexSet G) Φ.vertexEquiv.symm
  have hfinE : E(H).Finite := by
    rw [← lineMultigraph_vertexSet]; exact Set.finite_coe_iff.mp hfinL
  let e₀ := Φ.vertexEquiv.symm ⟨0, Set.mem_univ 0⟩
  have h2 := hsimp.two_le_ncard e₀.2
  have hle1 := (H.le_maxRank_of_mem hfinE e₀.2).trans_eq hrank
  omega

private lemma not_banana_two_lineMultigraph_of_finite_edges.{u} {V : Type u} (H : Hypergraph V)
    (hfin : ∀ e ∈ E(H), e.Finite) :
    ¬ (H.maxRank ≤ 2 ∧
        Nonempty
          ((lineMultigraph H).Iso (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))))) := by
  rintro ⟨hrank, ⟨Φ⟩⟩; set B := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))
  have hfinL : Finite (Graph.vertexSet (lineMultigraph H)) :=
    Finite.of_equiv (Graph.vertexSet B) Φ.vertexEquiv.symm
  have hfinE : E(H).Finite := by
    rw [← lineMultigraph_vertexSet]; exact Set.finite_coe_iff.mp hfinL
  let u₀ : Graph.vertexSet B := ⟨0, by simp [B]⟩; let u₁ : Graph.vertexSet B := ⟨1, by simp [B]⟩
  have hu_ne : u₀ ≠ u₁ := fun h ↦ by cases congrArg Subtype.val h
  let e₀ := Φ.vertexEquiv.symm u₀; let e₁ := Φ.vertexEquiv.symm u₁
  have he_ne : e₀.1 ≠ e₁.1 := fun h ↦ hu_ne (Φ.vertexEquiv.symm.injective (Subtype.ext h))
  have hmultB : graphEdgeMultiplicity B 0 1 = 2 := by
    have hlink : graphLinkEdgeSet B 0 1 = Set.univ := by
      ext x; simp [B, mem_graphLinkEdgeSet_iff, Graph.banana_isLink]
    rw [graphEdgeMultiplicity_def, hlink]; simp
  have hmultH : graphEdgeMultiplicity (lineMultigraph H) e₀.1 e₁.1 = 2 := by
    have hm := isoGraph_edgeMultiplicity_eq Φ e₀ e₁
    simp only [e₀, e₁, Equiv.apply_symm_apply, u₀, u₁] at hm; exact hm.symm.trans hmultB
  rw [lineMultigraph_edgeMultiplicity_eq H e₀.2 e₁.2 he_ne] at hmultH
  have hc₀ : e₀.1.ncard ≤ 2 := (H.le_maxRank_of_mem hfinE e₀.2).trans hrank
  have hc₁ : e₁.1.ncard ≤ 2 := (H.le_maxRank_of_mem hfinE e₁.2).trans hrank
  have heq₀ := Set.eq_of_subset_of_ncard_le (Set.inter_subset_left (s := e₀.1) (t := e₁.1))
    (by omega) (hfin e₀.1 e₀.2)
  have heq₁ := Set.eq_of_subset_of_ncard_le (Set.inter_subset_right (s := e₀.1) (t := e₁.1))
    (by omega) (hfin e₁.1 e₁.2)
  exact he_ne (heq₀.symm.trans heq₁)

/-- Sharpness witness on the `2`-edge dipole `B_{2,2}`:
`G = Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))` is connected and loopless with
`graphMaxDegree G = 2`, fails `HasAtLeastTwoDistinctNeighbors G`, and admits no finite-edge,
finite-vertex, or simple hypergraph in any universe satisfying `H.maxRank = 2` and
`Nonempty ((lineMultigraph H).Iso G)`. -/
theorem sharpness_prop_all_multigraphs_B22.{u} :
    let G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))
    G.Connected ∧ G.Loopless ∧ graphMaxDegree G = 2 ∧
      ¬ HasAtLeastTwoDistinctNeighbors G ∧
      (∀ {V : Type u} (H : Hypergraph V),
        (∀ e ∈ E(H), e.Finite) → ¬ (H.maxRank = 2 ∧ Nonempty ((lineMultigraph H).Iso G))) ∧
      (∀ {V : Type u} (H : Hypergraph V),
        V(H).Finite → ¬ (H.maxRank = 2 ∧ Nonempty ((lineMultigraph H).Iso G))) ∧
      (∀ {V : Type u} (H : Hypergraph V),
        ¬ (IsSimpleHypergraph H ∧ H.maxRank = 2 ∧ Nonempty ((lineMultigraph H).Iso G))) := by
  dsimp only; set G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))
  obtain ⟨-, hconn, hloop, -, -, -, hmax, -, -⟩ := banana_fin_two_regular_adjSpectralRadius_eq
  have hnot_two : ¬ HasAtLeastTwoDistinctNeighbors G := by
    intro htwo
    obtain ⟨v, w, hvw, ⟨_, hv⟩, ⟨_, hw⟩⟩ :=
      (hasAtLeastTwoDistinctNeighbors_iff G).mp htwo 0 (by simp [G])
    rw [Graph.banana_isLink] at hv hw
    fin_cases v <;> fin_cases w <;> simp_all
  exact ⟨hconn, hloop, hmax, hnot_two,
    fun H hfin ⟨hr, hiso⟩ ↦ not_banana_two_lineMultigraph_of_finite_edges H hfin ⟨hr.le, hiso⟩,
    fun H hV ⟨hr, hiso⟩ ↦ not_banana_two_lineMultigraph_of_finite_edges H
      (fun _ he ↦ H.finite_of_mem_edgeSet hV he) ⟨hr.le, hiso⟩,
    fun H ⟨hs, hr, hiso⟩ ↦ not_banana_two_lineMultigraph_of_finite_edges H
      (fun _ he ↦ hs.finite_of_mem_edgeSet he) ⟨hr.le, hiso⟩⟩

/-- Sharpness witness on `P₃` showing tightness of `HasAtLeastTwoDistinctNeighbors`:
`G = Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)` is connected and loopless on `3` vertices with
`graphMaxDegree G = 2`, fails `HasAtLeastTwoDistinctNeighbors G`, and its unpadded incidence dual
`dualHypergraph G` has a cardinality-`1` hyperedge `G.incidenceSet 0` strictly contained in
`G.incidenceSet 1` and fails `IsSimpleHypergraph`. -/
theorem sharpness_prop_all_multigraphs_P3 :
    let G := Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)
    G.Connected ∧ G.Loopless ∧ 3 ≤ (Graph.vertexSet G).ncard ∧ graphMaxDegree G = 2 ∧
      ¬ HasAtLeastTwoDistinctNeighbors G ∧
      G.incidenceSet 0 ∈ E(dualHypergraph G) ∧ G.incidenceSet 1 ∈ E(dualHypergraph G) ∧
      (G.incidenceSet 0).ncard = 1 ∧ G.incidenceSet 0 ⊂ G.incidenceSet 1 ∧
      ¬ IsSimpleHypergraph (dualHypergraph G) := by
  dsimp only; set G := Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)
  obtain ⟨-, hconn, -, -, hmax, -, -, -, -, -⟩ := ofSimpleGraph_pathGraph_three_adjSpectralRadius
  have hcardV : 3 ≤ (Graph.vertexSet G).ncard := by
    have hv : (Graph.vertexSet G).ncard = 3 := by simp [G]
    omega
  have hnot_two : ¬ HasAtLeastTwoDistinctNeighbors G := by
    intro htwo
    obtain ⟨v, w, hvw, ⟨_, hv⟩, ⟨_, hw⟩⟩ :=
      (hasAtLeastTwoDistinctNeighbors_iff G).mp htwo 0 (Set.mem_univ 0)
    rw [Graph.ofSimpleGraph_isLink] at hv hw
    rcases hv with ⟨rfl, hv⟩; rcases hw with ⟨rfl, hw⟩
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at hv hw
    fin_cases v <;> fin_cases w <;> simp_all
  have he₀ : G.incidenceSet 0 ∈ E(dualHypergraph G) :=
    dualHypergraph_edgeSet G ▸ ⟨0, Set.mem_univ 0, rfl⟩
  have he₁ : G.incidenceSet 1 ∈ E(dualHypergraph G) :=
    dualHypergraph_edgeSet G ▸ ⟨1, Set.mem_univ 1, rfl⟩
  have hinc₀ : G.incidenceSet 0 = {s(0, 1)} := by
    ext e; simp only [G, Graph.mem_incidenceSet, Graph.Inc, Graph.ofSimpleGraph_isLink,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, rfl, hadj⟩; rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at hadj
      fin_cases w <;> simp at hadj ⊢
    · rintro rfl; exact ⟨1, rfl, by simp [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]⟩
  have hinc₁ : G.incidenceSet 1 = {s(0, 1), s(1, 2)} := by
    ext e; simp only [G, Graph.mem_incidenceSet, Graph.Inc, Graph.ofSimpleGraph_isLink,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, rfl, hadj⟩; rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at hadj
      fin_cases w <;> simp at hadj ⊢
    · rintro (rfl | rfl)
      · exact ⟨0, Sym2.eq_swap, by simp [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]⟩
      · exact ⟨2, rfl, by simp [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]⟩
  have hncard₀ : (G.incidenceSet 0).ncard = 1 := by rw [hinc₀, Set.ncard_singleton]
  have hssub : G.incidenceSet 0 ⊂ G.incidenceSet 1 := by
    rw [hinc₀, hinc₁]
    refine ⟨Set.singleton_subset_iff.mpr (Set.mem_insert _ _), fun hsub ↦ ?_⟩
    have hmem := hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _)); simp at hmem
  exact ⟨hconn, inferInstance, hcardV, hmax, hnot_two, he₀, he₁, hncard₀, hssub,
    fun hs ↦ by have := hs.two_le_ncard he₀; omega⟩

/-- Positive producer witness for `HasAtLeastTwoDistinctNeighbors` on `K₃ = completeGraph (Fin 3)`:
every vertex of `Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))` has two distinct
neighbors. -/
theorem hasAtLeastTwoDistinctNeighbors_K3 :
    HasAtLeastTwoDistinctNeighbors (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))) := by
  rw [hasAtLeastTwoDistinctNeighbors_iff]
  intro u _
  fin_cases u
  · exact ⟨1, 2, by decide,
      ⟨s(0, 1), by simp [Graph.ofSimpleGraph_isLink]⟩,
      ⟨s(0, 2), by simp [Graph.ofSimpleGraph_isLink]⟩⟩
  · exact ⟨0, 2, by decide,
      ⟨s(1, 0), by simp [Graph.ofSimpleGraph_isLink]⟩,
      ⟨s(1, 2), by simp [Graph.ofSimpleGraph_isLink]⟩⟩
  · exact ⟨0, 1, by decide,
      ⟨s(2, 0), by simp [Graph.ofSimpleGraph_isLink]⟩,
      ⟨s(2, 1), by simp [Graph.ofSimpleGraph_isLink]⟩⟩

/-- Positive non-vacuity witness for `prop_all_multigraphs` on
`K₃`: `G = Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))` is connected, loopless, of
maximum degree `2`, satisfies `HasAtLeastTwoDistinctNeighbors G`, and its incidence dual
`dualHypergraph G` is finite, simple, connected, of rank `2`, with line multigraph isomorphic
to `G`. -/
theorem witness_prop_all_multigraphs_K3 :
    let G := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))
    G.Connected ∧ G.Loopless ∧ graphMaxDegree G = 2 ∧
      HasAtLeastTwoDistinctNeighbors G ∧
      V(dualHypergraph G).Finite ∧
      IsSimpleHypergraph (dualHypergraph G) ∧
      (dualHypergraph G).maxRank = 2 ∧
      (dualHypergraph G).IsConnected ∧
      Nonempty ((lineMultigraph (dualHypergraph G)).Iso G) := by
  dsimp only; set K3 := SimpleGraph.completeGraph (Fin 3); set G := Graph.ofSimpleGraph K3
  have hconn : G.Connected := Graph.connected_iff_toSimpleGraph_connected.mpr
    ((Graph.toSimpleGraphOfSimpleGraphIso K3).connected_iff.mpr
      (completeGraph_fin_connected (by omega)))
  have hdeg : ∀ i : Fin 3, graphDegree G i = 2 := fun i ↦ by
    rw [graphDegree_ofSimpleGraph]; fin_cases i <;> decide
  have hmax : graphMaxDegree G = 2 := le_antisymm
    (graphMaxDegree_le_of_forall_degree_le fun i _ ↦ (hdeg i).le)
    ((hdeg 0).symm.trans_le (degree_le_graphMaxDegree (Set.toFinite _) (Set.mem_univ 0)))
  obtain ⟨hfin, hsimp, hrank, hconnH, hiso⟩ :=
    prop_all_multigraphs (G := G) (Set.toFinite _) hasAtLeastTwoDistinctNeighbors_K3
  exact ⟨hconn, inferInstance, hmax, hasAtLeastTwoDistinctNeighbors_K3,
    hfin, hsimp, hrank.trans hmax, hconnH hconn, hiso⟩

/-! ### 5. Zero-Padding Power-Hypergraph Multiplicity Witness -/

/-- Concrete witness on `K₄` at `t = 1`, `k = r * t = 2`, `q = 0` illustrating the unpadded
power-hypergraph regime: `H = (SimpleGraph.completeGraph (Fin 4)).toHypergraph` is simple and
connected with `H.order = 4`, `H.size = 6`, `H.maxRank = 2`, and `(signlessLaplacian H ℝ).rank = 4`,
so the positive-padding exponent `(k - r * t - 1) * m + t * n` evaluates to `-2`, while the actual
zero-eigenvalue multiplicity `t * n - p` of `signlessLaplacian (powerHypergraph H 1 0) ℝ` is `0`
and `0` is not a root of its characteristic polynomial. -/
theorem power_zero_padding_K4_witness :
    let H := (SimpleGraph.completeGraph (Fin 4)).toHypergraph
    let t : ℕ := 1; let k : ℕ := 2
    let _ : Fintype V(H) := Fintype.ofFinite V(H); let _ : Fintype E(H) := Fintype.ofFinite E(H)
    let _ : Fintype V(powerHypergraph H 1 0) := Fintype.ofFinite V(powerHypergraph H 1 0)
    let _ : DecidableEq V(powerHypergraph H 1 0) := Classical.typeDecidableEq _
    let _ : Fintype E(powerHypergraph H 1 0) := Fintype.ofFinite E(powerHypergraph H 1 0)
    H.IsConnected ∧ IsSimpleHypergraph H ∧
      H.order = 4 ∧ H.size = 6 ∧ H.maxRank = 2 ∧
      (signlessLaplacian H ℝ).rank = 4 ∧
      ((k : ℤ) - (H.maxRank : ℤ) * (t : ℤ) - 1) * (H.size : ℤ) +
        (t : ℤ) * (H.order : ℤ) = -2 ∧
      (signlessLaplacian (powerHypergraph H 1 0) ℝ).charpoly.rootMultiplicity 0 = 0 ∧
      ¬ (signlessLaplacian (powerHypergraph H 1 0) ℝ).charpoly.IsRoot 0 := by
  dsimp only; set K4 := SimpleGraph.completeGraph (Fin 4); set H := K4.toHypergraph
  let _ : Fintype V(H) := Fintype.ofFinite V(H); let _ : Fintype E(H) := Fintype.ofFinite E(H)
  let _ : Fintype V(powerHypergraph H 1 0) := Fintype.ofFinite V(powerHypergraph H 1 0)
  let _ : DecidableEq V(powerHypergraph H 1 0) := Classical.typeDecidableEq _
  let _ : Fintype E(powerHypergraph H 1 0) := Fintype.ofFinite E(powerHypergraph H 1 0)
  have hu2 : H.IsUniform 2 := K4.toHypergraph_isUniform
  have hord : H.order = 4 := by
    rw [Hypergraph.order_def, SimpleGraph.toHypergraph_vertexSet]; simp
  have hsize : H.size = 6 := by
    change K4.toHypergraph.size = 6; rw [toHypergraph_size_eq_card_edgeFinset]; decide
  have hmaxR : H.maxRank = 2 :=
    hu2.maxRank_eq ⟨{0, 1}, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr (by decide)⟩
  have hcardV : Fintype.card V(H) = 4 := by
    rw [Set.fintypeCard_eq_ncard, ← Hypergraph.order_def, hord]
  have hQ_entry : ∀ u v : V(H), signlessLaplacian H ℝ u v = if u = v then 3 else 1 := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; rcases u with ⟨i, _⟩
      have hdeg3 : K4.degree i = 3 := by fin_cases i <;> decide
      simp only [↓reduceIte, signlessLaplacian_diag]
      change (K4.toHypergraph.degree i : ℝ) = 3; rw [toHypergraph_degree_eq K4 i, hdeg3]; norm_num
    · simp only [huv, ↓reduceIte, signlessLaplacian_apply]
      have hset : {e ∈ E(H) | (u : Fin 4) ∈ e ∧ (v : Fin 4) ∈ e} =
          {{(u : Fin 4), (v : Fin 4)}} := by
        ext e; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
        · rintro ⟨he, hue, hve⟩
          have hsub : ({(u : Fin 4), (v : Fin 4)} : Set (Fin 4)) ⊆ e := fun x hx ↦ by
            rcases hx with rfl | rfl <;> assumption
          exact (Set.eq_of_subset_of_ncard_le hsub
            (by rw [hu2.ncard_eq he, Set.ncard_pair (Subtype.coe_ne_coe.mpr huv)])
            (hu2.finite_of_mem he)).symm
        · rintro rfl
          exact ⟨SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr (Subtype.coe_ne_coe.mpr huv),
            Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
      rw [hset, Set.ncard_singleton, Nat.cast_one]
  have hrank : (signlessLaplacian H ℝ).rank = 4 := by
    let J : Matrix V(H) V(H) ℝ := Matrix.of fun _ _ ↦ 1
    have hQ : signlessLaplacian H ℝ = (2 : ℝ) • 1 + J := by
      ext u v
      by_cases huv : u = v <;>
        simp only [hQ_entry, J, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.of_apply, smul_eq_mul, huv, ↓reduceIte] <;> norm_num
    let Qinv : Matrix V(H) V(H) ℝ := (1 / 2 : ℝ) • 1 - (1 / 12 : ℝ) • J
    have hQinv_symm : Qinv.IsSymm := by
      have hJ_symm : J.IsSymm := by ext; rfl
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.transpose_smul, hJ_symm.eq]
    have hJJ : J * J = (4 : ℝ) • J := by ext u v; simp [Matrix.mul_apply, J, hcardV]
    have hmul : signlessLaplacian H ℝ * Qinv = 1 := by
      rw [hQ]
      simp only [Qinv, add_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, hJJ]
      ext u v
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, J, Matrix.of_apply,
        smul_eq_mul]
      ring
    rw [Matrix.rank_of_isUnit _
      (isUnit_of_mul_eq_one_of_isSymm (isSymm_signlessLaplacian H ℝ) hQinv_symm hmul), hcardV]
  have hmult0 :
      (signlessLaplacian (powerHypergraph H 1 0) ℝ).charpoly.rootMultiplicity 0 = 0 := by
    rw [rootMultiplicity_zero_signlessLaplacian_power_zero H (le_refl 1), hcardV, hrank]
  have hnot_root :
      ¬ (signlessLaplacian (powerHypergraph H 1 0) ℝ).charpoly.IsRoot 0 := fun hr ↦ by
    have hpos := (Polynomial.rootMultiplicity_pos
      (Matrix.charpoly_monic (signlessLaplacian (powerHypergraph H 1 0) ℝ)).ne_zero).mpr hr
    omega
  refine ⟨toHypergraph_isConnected (completeGraph_fin_connected (by omega)),
    isSimpleHypergraph_of_isUniform (le_refl 2) hu2, hord, hsize, hmaxR, hrank, ?_, hmult0,
    hnot_root⟩
  rw [hmaxR, hsize, hord]; norm_num

/-! ### 6. Joint Non-Vacuity Witness on a Non-Uniform, Non-Edge-Regular Hypergraph -/

/-- The simple connected non-uniform, non-edge-regular hypergraph on `Fin 4` with hyperedges
`{0, 1, 2}` and `{2, 3}`, having rank `3` and co-rank `2`. -/
def nonUniformWitness : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {2, 3}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Definitional unfolding of `nonUniformWitness`. -/
lemma nonUniformWitness_def :
    nonUniformWitness =
      { vertexSet := Set.univ
        edgeSet := {{0, 1, 2}, {2, 3}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := (rfl)

/-- The vertex set of `nonUniformWitness` is `Set.univ`. -/
@[simp] theorem nonUniformWitness_vertexSet : V(nonUniformWitness) = Set.univ := (rfl)

/-- The hyperedge set of `nonUniformWitness` is `{{0, 1, 2}, {2, 3}}`. -/
theorem nonUniformWitness_edgeSet : E(nonUniformWitness) = {{0, 1, 2}, {2, 3}} := (rfl)

/-- Joint non-vacuity and strict-inequality verification on `nonUniformWitness`: simple,
connected, order `4`, size `2`, rank `3`, co-rank `2`, non-uniform, non-edge-regular, skew
edge-regular, incidence Gram decomposition `Bᵀ * B = C + A_L`, strict inequalities in both
line-multigraph and edge-degree-sum bounds on `signlessLapSpectralRadius`, and rank `2` signless
Laplacian. -/
theorem nonUniformWitness_spec :
    let H := nonUniformWitness
    let _ : Fintype V(H) := Fintype.ofFinite V(H); let _ : Fintype E(H) := Fintype.ofFinite E(H)
    let _ : Fintype (Graph.vertexSet (lineMultigraph H)) :=
      Fintype.ofFinite (Graph.vertexSet (lineMultigraph H))
    let _ : DecidableEq (Graph.vertexSet (lineMultigraph H)) := Classical.typeDecidableEq _
    IsSimpleHypergraph H ∧ H.IsConnected ∧
      H.order = 4 ∧ H.size = 2 ∧ H.maxRank = 3 ∧ coRank H = 2 ∧ (¬ ∃ k, H.IsUniform k) ∧
      minEdgeDegreeSum H = 3 ∧ maxEdgeDegreeSum H = 4 ∧
      ¬ IsEdgeRegular H ∧ IsSkewEdgeRegular H ∧
      (hypergraphIncidenceMatrix H ℝ)ᵀ * hypergraphIncidenceMatrix H ℝ =
        hypergraphCardMatrix H ℝ +
          (graphAdjMatrix (lineMultigraph H) ℝ).reindex
            (lineMultigraphVertexEquiv H) (lineMultigraphVertexEquiv H) ∧
      (∀ μ : ℝ, (graphAdjMatrix (lineMultigraph H) ℝ).charpoly.IsRoot μ →
        -(H.maxRank : ℝ) ≤ μ) ∧
      signlessLapSpectralRadius H - (H.maxRank : ℝ) <
        graphAdjSpectralRadius (lineMultigraph H) ∧
      graphAdjSpectralRadius (lineMultigraph H) <
        signlessLapSpectralRadius H - (coRank H : ℝ) ∧
      (minEdgeDegreeSum H : ℝ) - ((H.maxRank : ℝ) - (coRank H : ℝ)) <
        signlessLapSpectralRadius H ∧
      signlessLapSpectralRadius H <
        (maxEdgeDegreeSum H : ℝ) + ((H.maxRank : ℝ) - (coRank H : ℝ)) ∧
      (signlessLaplacian H ℝ).rank = 2 := by
  dsimp only; let H := nonUniformWitness
  let _ : Fintype V(H) := Fintype.ofFinite V(H); let _ : Fintype E(H) := Fintype.ofFinite E(H)
  let _ : Fintype (Graph.vertexSet (lineMultigraph H)) :=
    Fintype.ofFinite (Graph.vertexSet (lineMultigraph H))
  let _ : DecidableEq (Graph.vertexSet (lineMultigraph H)) := Classical.typeDecidableEq _
  let e₁ : Set (Fin 4) := {0, 1, 2}; let e₂ : Set (Fin 4) := {2, 3}
  have heE_eq : E(H) = {e₁, e₂} := nonUniformWitness_edgeSet
  have he₁ : e₁ ∈ E(H) := heE_eq ▸ Set.mem_insert e₁ {e₂}
  have he₂ : e₂ ∈ E(H) := heE_eq ▸ Set.mem_insert_of_mem e₁ (Set.mem_singleton e₂)
  have heE : E(H).Nonempty := ⟨e₁, he₁⟩
  have hne12 : e₁ ≠ e₂ := fun h ↦ by have := Set.ext_iff.mp h 0; simp [e₁, e₂] at this
  have hc₁ : e₁.ncard = 3 := by
    change ({0, 1, 2} : Set (Fin 4)).ncard = 3
    rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
  have hc₂ : e₂.ncard = 2 := Set.ncard_pair (by decide)
  have hsimp : IsSimpleHypergraph H := by
    rw [isSimpleHypergraph_def]
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_, fun f₁ hf₁ f₂ hf₂ hsub ↦ ?_⟩
    · rw [heE_eq] at he
      rcases he with rfl | rfl <;> [exact ⟨0, by simp [e₁]⟩; exact ⟨2, by simp [e₂]⟩]
    · rw [heE_eq] at he; rcases he with rfl | rfl <;> exact ⟨Set.toFinite _, by omega⟩
    · rw [heE_eq] at hf₁ hf₂; rcases hf₁ with rfl | rfl <;> rcases hf₂ with rfl | rfl
      · rfl
      · exfalso; have := hsub (show (0 : Fin 4) ∈ e₁ by simp [e₁]); simp [e₂] at this
      · exfalso; have := hsub (show (3 : Fin 4) ∈ e₂ by simp [e₂]); simp [e₁] at this
      · rfl
  have hconn : H.IsConnected := by
    refine (Hypergraph.isConnected_def _).mpr ⟨⟨2, by simp [H]⟩, fun u _ v _ ↦ ?_⟩
    have h2 : ∀ x : Fin 4, H.VertReachable 2 x := fun x ↦ by
      fin_cases x
      · exact Hypergraph.VertReachable.of_mem_edgeSet he₁ (by simp [e₁]) (by simp [e₁])
      · exact Hypergraph.VertReachable.of_mem_edgeSet he₁ (by simp [e₁]) (by simp [e₁])
      · exact Hypergraph.VertReachable.refl (by simp [H])
      · exact Hypergraph.VertReachable.of_mem_edgeSet he₂ (by simp [e₂]) (by simp [e₂])
    exact (h2 u).symm.trans (h2 v)
  have hord : H.order = 4 := by rw [Hypergraph.order_def, nonUniformWitness_vertexSet]; simp
  have hsize : H.size = 2 := by rw [Hypergraph.size_def, heE_eq]; exact Set.ncard_pair hne12
  have hmaxR : H.maxRank = 3 := le_antisymm
    (csSup_le (heE.image Set.ncard) (by
      rintro _ ⟨e, he, rfl⟩; rw [heE_eq] at he; rcases he with rfl | rfl <;> omega))
    (by have := H.le_maxRank_of_mem (Set.toFinite _) he₁; omega)
  have hcoR : coRank H = 2 := le_antisymm (by have := coRank_le_ncard he₂; omega)
    (le_coRank_of_forall heE fun e he ↦ by rw [heE_eq] at he; rcases he with rfl | rfl <;> omega)
  have hnot_unif : ¬ ∃ k, H.IsUniform k := by
    rw [exists_isUniform_iff_coRank_eq_maxRank (Set.toFinite _), hcoR, hmaxR]; omega
  have hVfin : V(H).Finite := Set.toFinite _
  let _ : Finite (Graph.edgeSet (lineMultigraph H)) :=
    Set.finite_coe_iff.mpr (finite_edgeSet_lineMultigraph hVfin)
  let G := lineMultigraph H
  have hVG : (Finset.univ : Finset (Graph.vertexSet G)) = {⟨e₁, he₁⟩, ⟨e₂, he₂⟩} := by
    ext ⟨e, he⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (by rwa [lineMultigraph_vertexSet, heE_eq] at he : e = e₁ ∨ e = e₂) with rfl | rfl <;>
      [exact Or.inl rfl; exact Or.inr rfl]
  have hinter : e₁ ∩ e₂ = {2} := by ext x; fin_cases x <;> simp [e₁, e₂]
  have hm12 : graphEdgeMultiplicity G e₁ e₂ = 1 := by
    rw [lineMultigraph_edgeMultiplicity_eq _ he₁ he₂ hne12, hinter, Set.ncard_singleton]
  have hsub_ne : (⟨e₁, he₁⟩ : Graph.vertexSet G) ≠ ⟨e₂, he₂⟩ := fun h ↦ hne12 (Subtype.mk.inj h)
  have hdegL₁ : graphDegree G e₁ = 1 := by
    rw [degree_eq_sum_edgeMultiplicity G ⟨e₁, he₁⟩, hVG, Finset.sum_pair hsub_ne,
      lineMultigraph_edgeMultiplicity_self, hm12, zero_add]
  have hdegL₂ : graphDegree G e₂ = 1 := by
    rw [degree_eq_sum_edgeMultiplicity G ⟨e₂, he₂⟩, hVG, Finset.sum_pair hsub_ne,
      graphEdgeMultiplicity_symm G e₂ e₁, hm12, lineMultigraph_edgeMultiplicity_self, add_zero]
  have hsum₁ : edgeDegreeSum H e₁ = 4 := by
    rw [← degree_lineMultigraph_add_ncard_eq_edgeDegreeSum hVfin he₁, hdegL₁, hc₁]
  have hsum₂ : edgeDegreeSum H e₂ = 3 := by
    rw [← degree_lineMultigraph_add_ncard_eq_edgeDegreeSum hVfin he₂, hdegL₂, hc₂]
  have hmin : minEdgeDegreeSum H = 3 := le_antisymm ((minEdgeDegreeSum_le he₂).trans_eq hsum₂)
    (le_minEdgeDegreeSum_of_forall heE fun e he ↦ by
      rw [heE_eq] at he; rcases he with rfl | rfl <;> omega)
  have hmax : maxEdgeDegreeSum H = 4 := le_antisymm
    (maxEdgeDegreeSum_le_of_forall fun e he ↦ by
      rw [heE_eq] at he; rcases he with rfl | rfl <;> omega)
    (by have := le_maxEdgeDegreeSum (Set.toFinite _) he₁; omega)
  have hnot_er : ¬ IsEdgeRegular H := by
    rw [isEdgeRegular_iff_minEdgeDegreeSum_eq_maxEdgeDegreeSum (Set.toFinite _), hmin, hmax]
    omega
  have hskew : IsSkewEdgeRegular H := (isSkewEdgeRegular_iff _).mpr ⟨1, fun e he ↦ by
    rw [← degree_lineMultigraph_eq_skewEdgeDegreeSum hVfin he]
    rw [heE_eq] at he; rcases he with rfl | rfl <;> assumption⟩
  have hne : H.HasNonemptyEdges := hsimp.hasNonemptyEdges
  have hrankQ : (signlessLaplacian H ℝ).rank = 2 := by
    classical
    let B := hypergraphIncidenceMatrix H ℝ
    have hrank_eq : (signlessLaplacian H ℝ).rank = (Bᵀ * B).rank := by
      have h1 : (signlessLaplacian H ℝ).rank = Bᵀ.rank := by
        simpa only [signlessLaplacian_def, Matrix.transpose_transpose] using
          Matrix.rank_transpose_mul_self Bᵀ
      rw [h1, Matrix.rank_transpose, ← Matrix.rank_transpose_mul_self B]
    let u₁ : E(H) := ⟨e₁, he₁⟩; let u₂ : E(H) := ⟨e₂, he₂⟩
    have hu_ne : u₁ ≠ u₂ := fun h ↦ hne12 (Subtype.mk.inj h)
    have hUE : (Finset.univ : Finset E(H)) = {u₁, u₂} := by
      ext ⟨e, he⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rw [heE_eq] at he; rcases he with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    have h2_or : ∀ x : E(H), x = u₁ ∨ x = u₂ := fun x ↦ by
      have hx := Finset.mem_univ x; rwa [hUE, Finset.mem_insert, Finset.mem_singleton] at hx
    let Minv : Matrix E(H) E(H) ℝ := Matrix.of fun a b ↦
      if a = u₁ then (if b = u₁ then (2 / 5 : ℝ) else (-1 / 5 : ℝ))
      else (if b = u₁ then (-1 / 5 : ℝ) else (3 / 5 : ℝ))
    have hBtB_symm : (Bᵀ * B).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hMinv_symm : Minv.IsSymm := by
      ext a b; rcases h2_or a with rfl | rfl <;> rcases h2_or b with rfl | rfl <;>
        simp [Minv, hu_ne.symm]
    have h11 : (Bᵀ * B) u₁ u₁ = 3 := by
      rw [transpose_mul_incidenceMatrix_apply, Set.inter_self, hc₁]; norm_num
    have h22 : (Bᵀ * B) u₂ u₂ = 2 := by
      rw [transpose_mul_incidenceMatrix_apply, Set.inter_self, hc₂]; norm_num
    have h12 : (Bᵀ * B) u₁ u₂ = 1 := by
      rw [transpose_mul_incidenceMatrix_apply]
      change ((e₁ ∩ e₂).ncard : ℝ) = 1; rw [hinter, Set.ncard_singleton, Nat.cast_one]
    have h21 : (Bᵀ * B) u₂ u₁ = 1 := by
      rw [transpose_mul_incidenceMatrix_apply, Set.inter_comm]
      exact (transpose_mul_incidenceMatrix_apply H ℝ u₁ u₂).symm.trans h12
    have hmul : (Bᵀ * B) * Minv = 1 := by
      ext a b; rw [Matrix.mul_apply, hUE, Finset.sum_pair hu_ne, Matrix.one_apply]
      rcases h2_or a with rfl | rfl <;> rcases h2_or b with rfl | rfl <;>
        simp [Minv, hu_ne, hu_ne.symm, h11, h22, h12, h21] <;> norm_num
    have hunit := isUnit_of_mul_eq_one_of_isSymm hBtB_symm hMinv_symm hmul
    rw [hrank_eq, Matrix.rank_of_isUnit _ hunit, ← Finset.card_univ, hUE, Finset.card_pair hu_ne]
  exact ⟨hsimp, hconn, hord, hsize, hmaxR, hcoR, hnot_unif, hmin, hmax, hnot_er, hskew,
    transpose_mul_incidenceMatrix_eq H ℝ,
    fun _ hroot ↦ maxRank_neg_le_of_isRoot_charpoly hVfin hroot,
    lt_of_le_of_ne (signlessLapSpectralRadius_sub_le_lineMultigraph H heE) fun heq ↦
      hnot_unif ((signlessLapSpectralRadius_sub_eq_lineMultigraph_iff_isUniform H
        hconn heE hne).mp heq),
    lt_of_le_of_ne (lineMultigraph_le_signlessLapSpectralRadius_sub H heE) fun heq ↦
      hnot_unif ((lineMultigraph_eq_signlessLapSpectralRadius_sub_iff_isUniform H
        hconn heE hne).mp heq),
    lt_of_le_of_ne (minEdgeDegreeSum_sub_le_signlessLapSpectralRadius H heE) fun heq ↦
      hnot_unif ((minEdgeDegreeSum_sub_eq_signlessLapSpectralRadius_iff H hconn heE hne).mp heq).1,
    lt_of_le_of_ne (signlessLapSpectralRadius_le_maxEdgeDegreeSum_add H heE) fun heq ↦
      hnot_unif ((signlessLapSpectralRadius_eq_maxEdgeDegreeSum_add_iff H hconn heE hne).mp heq).1,
    hrankQ⟩

/-- Power-hypergraph non-vacuity on `nonUniformWitness` at both `q = 1` (`t = 2, q = 1`, rank `7`,
order `10`, zero-eigenvalue multiplicity `8`) and `q = 0` (`t = 2, q = 0`, rank `6`, order `8`,
zero-eigenvalue multiplicity `6`), preserving connectedness, simplicity, and non-uniformity. -/
theorem nonUniformWitness_power_spec :
    let H := nonUniformWitness
    let _ : Fintype V(powerHypergraph H 2 1) := Fintype.ofFinite V(powerHypergraph H 2 1)
    let _ : DecidableEq V(powerHypergraph H 2 1) := Classical.typeDecidableEq _
    let _ : Fintype E(powerHypergraph H 2 1) := Fintype.ofFinite E(powerHypergraph H 2 1)
    let _ : Fintype V(powerHypergraph H 2 0) := Fintype.ofFinite V(powerHypergraph H 2 0)
    let _ : DecidableEq V(powerHypergraph H 2 0) := Classical.typeDecidableEq _
    let _ : Fintype E(powerHypergraph H 2 0) := Fintype.ofFinite E(powerHypergraph H 2 0)
    IsSimpleHypergraph (powerHypergraph H 2 1) ∧ (powerHypergraph H 2 1).IsConnected ∧
      (powerHypergraph H 2 1).order = 10 ∧ (powerHypergraph H 2 1).size = 2 ∧
      (powerHypergraph H 2 1).maxRank = 7 ∧ (¬ ∃ k, (powerHypergraph H 2 1).IsUniform k) ∧
      (signlessLaplacian (powerHypergraph H 2 1) ℝ).charpoly.rootMultiplicity 0 = 8 ∧
      (signlessLaplacian (powerHypergraph H 2 1) ℝ).charpoly.rootMultiplicity 1 = 0 ∧
      IsSimpleHypergraph (powerHypergraph H 2 0) ∧ (powerHypergraph H 2 0).IsConnected ∧
      (powerHypergraph H 2 0).order = 8 ∧ (powerHypergraph H 2 0).size = 2 ∧
      (powerHypergraph H 2 0).maxRank = 6 ∧ (¬ ∃ k, (powerHypergraph H 2 0).IsUniform k) ∧
      (signlessLaplacian (powerHypergraph H 2 0) ℝ).charpoly.rootMultiplicity 0 = 6 := by
  dsimp only; let H := nonUniformWitness
  let _ : Fintype V(H) := Fintype.ofFinite V(H); let _ : Fintype E(H) := Fintype.ofFinite E(H)
  let _ : Fintype V(powerHypergraph H 2 1) := Fintype.ofFinite V(powerHypergraph H 2 1)
  let _ : DecidableEq V(powerHypergraph H 2 1) := Classical.typeDecidableEq _
  let _ : Fintype E(powerHypergraph H 2 1) := Fintype.ofFinite E(powerHypergraph H 2 1)
  let _ : Fintype V(powerHypergraph H 2 0) := Fintype.ofFinite V(powerHypergraph H 2 0)
  let _ : DecidableEq V(powerHypergraph H 2 0) := Classical.typeDecidableEq _
  let _ : Fintype E(powerHypergraph H 2 0) := Fintype.ofFinite E(powerHypergraph H 2 0)
  obtain ⟨hsimp, hconn, hord, hsize, hmaxR, -, -, -, -, -, -, -, -, -, -, -, -, hrankQ⟩ :=
    nonUniformWitness_spec
  have hVfin : V(H).Finite := Set.toFinite _
  have he₁ : ({0, 1, 2} : Set (Fin 4)) ∈ E(H) := nonUniformWitness_edgeSet ▸ Or.inl rfl
  have he₂ : ({2, 3} : Set (Fin 4)) ∈ E(H) := nonUniformWitness_edgeSet ▸ Or.inr rfl
  have heE : E(H).Nonempty := ⟨{0, 1, 2}, he₁⟩
  have hcardV : Fintype.card V(H) = 4 := by
    rw [Set.fintypeCard_eq_ncard, ← Hypergraph.order_def, hord]
  have hcardE : Fintype.card E(H) = 2 := by
    rw [Set.fintypeCard_eq_ncard, ← Hypergraph.size_def, hsize]
  have hnot_unif_pow : ∀ q : ℕ, ¬ ∃ k, (powerHypergraph H 2 q).IsUniform k := by
    rintro q ⟨k, hu⟩
    have hf₁ : powerEdge 2 q ({0, 1, 2} : Set (Fin 4)) ∈ E(powerHypergraph H 2 q) :=
      (mem_powerHypergraph_edgeSet_iff _ 2 q _).mpr ⟨{0, 1, 2}, he₁, rfl⟩
    have hf₂ : powerEdge 2 q ({2, 3} : Set (Fin 4)) ∈ E(powerHypergraph H 2 q) :=
      (mem_powerHypergraph_edgeSet_iff _ 2 q _).mpr ⟨{2, 3}, he₂, rfl⟩
    have h1 := hu.ncard_eq hf₁; have h2 := hu.ncard_eq hf₂
    rw [powerEdge_ncard 2 q (Set.toFinite _),
      Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)] at h1
    rw [powerEdge_ncard 2 q (Set.toFinite _), Set.ncard_pair (by decide)] at h2
    omega
  have hpad : (signlessLaplacian (powerHypergraph H 2 1) ℝ).charpoly.rootMultiplicity 1 = 0 := by
    rw [← Nat.cast_one,
      rootMultiplicity_pad_signlessLaplacian_power_pos H (t := 2) (q := 1) (by omega) (by omega),
      hcardE, hrankQ]
  refine ⟨powerHypergraph_isSimpleHypergraph (by omega) 1 hsimp,
    powerHypergraph_isConnected (by omega) 1 hconn heE hsimp.hasNonemptyEdges,
    by rw [powerHypergraph_order hVfin 2 1, hord, hsize],
    by rw [powerHypergraph_size _ (by omega) 1, hsize],
    by rw [powerHypergraph_maxRank hVfin heE 2 1, hmaxR], hnot_unif_pow 1,
    by rw [rootMultiplicity_zero_signlessLaplacian_power_pos H (by omega) (by omega),
        hcardV, hcardE],
    hpad, powerHypergraph_isSimpleHypergraph (by omega) 0 hsimp,
    powerHypergraph_isConnected (by omega) 0 hconn heE hsimp.hasNonemptyEdges,
    by rw [powerHypergraph_order hVfin 2 0, hord, hsize],
    by rw [powerHypergraph_size _ (by omega) 0, hsize],
    by rw [powerHypergraph_maxRank hVfin heE 2 0, hmaxR], hnot_unif_pow 0,
    by rw [rootMultiplicity_zero_signlessLaplacian_power_zero H (by omega), hcardV, hrankQ]⟩

/-- Essential-core and multiplicity verification on `nonUniformWitness`: its essential core is `⊥`,
and `-3` has algebraic multiplicity `0` in the adjacency characteristic polynomial of
`lineMultigraph nonUniformWitness`. -/
theorem nonUniformWitness_essentialCore_spec :
    let _ : Fintype (Graph.vertexSet (lineMultigraph nonUniformWitness)) :=
      Fintype.ofFinite (Graph.vertexSet (lineMultigraph nonUniformWitness))
    let _ : DecidableEq (Graph.vertexSet (lineMultigraph nonUniformWitness)) :=
      Classical.typeDecidableEq _
    essentialCore nonUniformWitness = ⊥ ∧
      (graphAdjMatrix (lineMultigraph nonUniformWitness) ℝ).charpoly.rootMultiplicity (-3) = 0 := by
  dsimp only; let H := nonUniformWitness
  let _ : Fintype (Graph.vertexSet (lineMultigraph H)) :=
    Fintype.ofFinite (Graph.vertexSet (lineMultigraph H))
  let _ : DecidableEq (Graph.vertexSet (lineMultigraph H)) := Classical.typeDecidableEq _
  obtain ⟨-, -, -, -, hmaxR, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := nonUniformWitness_spec
  have hE_eq : essentialCoreEdges H = ∅ := by
    ext e; simp only [Set.mem_empty_iff_false, iff_false]
    intro he
    have he_unif : e ∈ E(uniformCore H) := essentialCoreEdges_subset_uniformCore H he
    obtain ⟨heH, hcard⟩ := (mem_uniformCore_edgeSet_iff H).mp he_unif
    rw [nonUniformWitness_edgeSet] at heH
    have he_eq : e = ({0, 1, 2} : Set (Fin 4)) := by
      rcases heH with rfl | rfl
      · rfl
      · have hc2 : ({2, 3} : Set (Fin 4)).ncard = 2 := Set.ncard_pair (by decide)
        rw [hc2, hmaxR] at hcard; omega
    obtain ⟨f, hf, hfe, -⟩ :=
      (isDoublyCovering_iff _).mp (isDoublyCovering_essentialCoreEdges H) e he (0 : Fin 4)
        (he_eq ▸ by simp)
    obtain ⟨hfH, hfcard⟩ :=
      (mem_uniformCore_edgeSet_iff H).mp (essentialCoreEdges_subset_uniformCore H hf)
    rw [nonUniformWitness_edgeSet] at hfH
    rcases hfH with rfl | rfl
    · exact hfe he_eq.symm
    · have hc2 : ({2, 3} : Set (Fin 4)).ncard = 2 := Set.ncard_pair (by decide)
      rw [hc2, hmaxR] at hfcard; omega
  have hcore_bot : essentialCore H = ⊥ := (essentialCore_eq_bot_iff H).mpr hE_eq
  let _ : Fintype E(essentialCore H) := Fintype.ofFinite E(essentialCore H)
  have hcard_core : Fintype.card E(essentialCore H) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨_, h⟩ ↦ by rw [essentialCore_edgeSet, hE_eq] at h; exact h⟩
  have hmult := rootMultiplicity_neg_maxRank_eq H
  rw [hmaxR, hcard_core, Nat.zero_sub] at hmult
  exact ⟨hcore_bot, by simpa using hmult⟩

end Papers.arxiv_2601_09174
