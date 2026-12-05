/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim Geelen, "OpenAI's proof of the Cycle
   Double Cover Theorem", arXiv:2607.15399 (v1), https://arxiv.org/abs/2607.15399v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Eulerian
public import PaperLib.Combinatorics.SurfaceEmbedding.CycleDoubleCover

/-!
# Edge-Bicolourings and Equivalence with Cycle Double Covers

This module formalizes Section 1 (cycle double covers, edge-bicolourings, and their equivalence
via Veblen's cycle-decomposition theorem) of Jim Geelen's notes *OpenAI's proof of the Cycle
Double Cover Theorem* (`arXiv:2607.15399`, `v1`).

1. **Multigraph cycle double covers (`HasCycleDoubleCover`)**:
   - `hasCycleDoubleCover_of_finite`: any finite indexing type `ι` suffices for a cycle double
     cover.
   - `hasCycleDoubleCover_ofSimpleGraph_iff`: viewing a simple graph `G` as a multigraph
     `Graph.ofSimpleGraph G` preserves and reflects existence of a cycle double cover.
2. **Edge-bicolourings and Veblen equivalence (`IsEdgeBicolouring`, `HasEdgeBicolouring`,
   `SimpleIsEdgeBicolouring`, `SimpleHasEdgeBicolouring`)**:
   - `isEdgeBicolouring_iff_of_loopless`: on a finite-edge loopless multigraph, an assignment of
     2-element colour sets to edges is an edge-bicolouring if and only if each colour occurs on an
     even number of edges incident with each vertex.
   - `hasEdgeBicolouring_iff_hasCycleDoubleCover` and
     `simpleHasEdgeBicolouring_iff_hasCycleDoubleCover`: a finite graph admits an edge-bicolouring
     if and only if it admits a cycle double cover.
3. **Concrete non-vacuity and sharpness witnesses**:
   - `simpleHasEdgeBicolouring_completeGraph_fin4` (`K_4` positive witness) and
     `not_simpleHasEdgeBicolouring_completeGraph_fin2` (`K_2` bridge counterexample).

## Main declarations

* `Papers.arxiv_2607_15399.HasCycleDoubleCover`,
  `Papers.arxiv_2607_15399.hasCycleDoubleCover_def`,
  `Papers.arxiv_2607_15399.hasCycleDoubleCover_iff`,
  `Papers.arxiv_2607_15399.hasCycleDoubleCover_of_finite`,
  `Papers.arxiv_2607_15399.hasCycleDoubleCover_ofSimpleGraph_iff`.
* `Papers.arxiv_2607_15399.IsEdgeBicolouring`,
  `Papers.arxiv_2607_15399.isEdgeBicolouring_def`,
  `Papers.arxiv_2607_15399.isEdgeBicolouring_iff`,
  `Papers.arxiv_2607_15399.isEdgeBicolouring_iff_of_loopless`,
  `Papers.arxiv_2607_15399.HasEdgeBicolouring`,
  `Papers.arxiv_2607_15399.hasEdgeBicolouring_def`,
  `Papers.arxiv_2607_15399.hasEdgeBicolouring_iff`,
  `Papers.arxiv_2607_15399.hasEdgeBicolouring_iff_hasCycleDoubleCover`.
* `Papers.arxiv_2607_15399.SimpleIsEdgeBicolouring`,
  `Papers.arxiv_2607_15399.SimpleHasEdgeBicolouring`,
  `Papers.arxiv_2607_15399.simpleIsEdgeBicolouring_ofSimpleGraph_iff`,
  `Papers.arxiv_2607_15399.simpleHasEdgeBicolouring_ofSimpleGraph_iff`,
  `Papers.arxiv_2607_15399.simpleHasEdgeBicolouring_iff_hasCycleDoubleCover`.
* `Papers.arxiv_2607_15399.simpleHasEdgeBicolouring_completeGraph_fin4`,
  `Papers.arxiv_2607_15399.not_simpleHasEdgeBicolouring_completeGraph_fin2`.

## Source correspondence

Source file: `cycle_double_cover.tex`:

* Section 1, lines 74–75 (definition of edge-bicolouring and equivalence with cycle double cover
  via cycle decomposition of even colour-classes): `IsEdgeBicolouring`,
  `isEdgeBicolouring_iff_of_loopless`, `HasEdgeBicolouring`,
  `hasEdgeBicolouring_iff_hasCycleDoubleCover`,
  `simpleHasEdgeBicolouring_iff_hasCycleDoubleCover`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15399

open Set Function
open scoped Graph Sym2

universe u v

/-! ### Multigraph Cycle Double Covers and Compatibility with Simple Graphs -/

section CycleDoubleCover

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- A multigraph `G` has a *cycle double cover* if there exists a finite family of cycles of `G`
such that every actual edge `e ∈ E(G)` lies in the edge list of exactly `2` cycles in the
family. -/
def HasCycleDoubleCover : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (base : ι → α) (cyc : ∀ i, G.Walk (base i) (base i)),
    (∀ i, (cyc i).IsCycle) ∧
    ∀ e ∈ E(G), Nat.card {i : ι // e ∈ (cyc i).edges} = 2

theorem hasCycleDoubleCover_def :
    HasCycleDoubleCover G =
      (∃ (ι : Type) (_ : Fintype ι) (base : ι → α) (cyc : ∀ i, G.Walk (base i) (base i)),
        (∀ i, (cyc i).IsCycle) ∧
        ∀ e ∈ E(G), Nat.card {i : ι // e ∈ (cyc i).edges} = 2) := (rfl)

@[simp, grind =]
theorem hasCycleDoubleCover_iff :
    HasCycleDoubleCover G ↔
      ∃ (ι : Type) (_ : Fintype ι) (base : ι → α) (cyc : ∀ i, G.Walk (base i) (base i)),
        (∀ i, (cyc i).IsCycle) ∧
        ∀ e ∈ E(G), Nat.card {i : ι // e ∈ (cyc i).edges} = 2 := Iff.rfl

variable {G}

/-- A cycle double cover indexed by any `Finite` type `ι : Type*` yields `HasCycleDoubleCover G`.
-/
theorem hasCycleDoubleCover_of_finite {ι : Type*} [Finite ι]
    (base : ι → α) (cyc : ∀ i, G.Walk (base i) (base i))
    (hcyc : ∀ i, (cyc i).IsCycle)
    (hcov : ∀ e ∈ E(G), Nat.card {i : ι // e ∈ (cyc i).edges} = 2) :
    HasCycleDoubleCover G := by
  cases nonempty_fintype ι
  let eι := (Fintype.equivFin ι).symm
  refine ⟨Fin (Fintype.card ι), inferInstance, fun j ↦ base (eι j), fun j ↦ cyc (eι j),
    fun j ↦ hcyc (eι j), fun e he ↦ ?_⟩
  have hbij : {j : Fin (Fintype.card ι) // e ∈ (cyc (eι j)).edges} ≃
      {i : ι // e ∈ (cyc i).edges} :=
    Equiv.subtypeEquiv eι fun _ ↦ Iff.rfl
  exact (Nat.card_congr hbij).trans (hcov e he)

/-- Regarding a simple graph `G` as the multigraph `Graph.ofSimpleGraph G` preserves and reflects
existence of a cycle double cover. -/
theorem hasCycleDoubleCover_ofSimpleGraph_iff {V : Type*} (G : SimpleGraph V) :
    HasCycleDoubleCover (Graph.ofSimpleGraph G) ↔ G.HasCycleDoubleCover := by
  rw [hasCycleDoubleCover_iff, SimpleGraph.hasCycleDoubleCover_iff]
  refine ⟨fun ⟨ι, hfin, base, cyc, hcyc, hcov⟩ ↦
      ⟨ι, hfin, base, fun i ↦ (cyc i).toSimpleGraph,
        fun i ↦ (Graph.Walk.isCycle_toSimpleGraph_iff (cyc i)).mpr (hcyc i), fun e he ↦ ?_⟩,
    fun ⟨ι, hfin, base, cyc, hcyc, hcov⟩ ↦
      ⟨ι, hfin, base, fun i ↦ (cyc i).toGraph,
        fun i ↦ (SimpleGraph.Walk.isCycle_toGraph_iff (cyc i)).mpr (hcyc i), fun e he ↦ ?_⟩⟩
  · simpa only [Graph.Walk.edges_toSimpleGraph] using hcov e (by simpa using he)
  · simpa only [SimpleGraph.Walk.edges_toGraph] using hcov e (by simpa using he)

end CycleDoubleCover

/-! ### Edge-Bicolourings of Multigraphs and Equivalence with Cycle Double Covers -/

section EdgeBicolouring

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- An *edge-bicolouring* of a multigraph `G` with colours in `γ` assigns a 2-element colour set
`C e` to each edge `e : E(G)` such that for every colour `c : γ`, the spanning subgraph of `G`
formed by the edges carrying colour `c` is even (`Graph.IsEven`). -/
def IsEdgeBicolouring {γ : Type*} (C : E(G) → Finset γ) : Prop :=
  (∀ e : E(G), (C e).card = 2) ∧
  ∀ c : γ, (G.restrict {e | ∃ he : e ∈ E(G), c ∈ C ⟨e, he⟩}).IsEven

theorem isEdgeBicolouring_def {γ : Type*} (C : E(G) → Finset γ) :
    IsEdgeBicolouring G C =
      ((∀ e : E(G), (C e).card = 2) ∧
      ∀ c : γ, (G.restrict {e | ∃ he : e ∈ E(G), c ∈ C ⟨e, he⟩}).IsEven) := (rfl)

@[simp, grind =]
theorem isEdgeBicolouring_iff {γ : Type*} (C : E(G) → Finset γ) :
    IsEdgeBicolouring G C ↔
      (∀ e : E(G), (C e).card = 2) ∧
      ∀ c : γ, (G.restrict {e | ∃ he : e ∈ E(G), c ∈ C ⟨e, he⟩}).IsEven := Iff.rfl

/-- A multigraph `G` admits an *edge-bicolouring* if there exist a colour type `γ : Type` and an
assignment `C : E(G) → Finset γ` satisfying `IsEdgeBicolouring G C`. -/
def HasEdgeBicolouring : Prop :=
  ∃ (γ : Type) (C : E(G) → Finset γ), IsEdgeBicolouring G C

theorem hasEdgeBicolouring_def :
    HasEdgeBicolouring G = ∃ (γ : Type) (C : E(G) → Finset γ), IsEdgeBicolouring G C := (rfl)

@[simp, grind =]
theorem hasEdgeBicolouring_iff :
    HasEdgeBicolouring G ↔ ∃ (γ : Type) (C : E(G) → Finset γ), IsEdgeBicolouring G C := Iff.rfl

variable {G}

/-- An explicit edge-bicolouring over `γ : Type` witnesses `HasEdgeBicolouring G`. -/
theorem IsEdgeBicolouring.hasEdgeBicolouring {γ : Type} {C : E(G) → Finset γ}
    (h : IsEdgeBicolouring G C) : HasEdgeBicolouring G :=
  ⟨γ, C, h⟩

/-- On a loopless multigraph with finitely many edges, `C : E(G) → Finset γ` is an
edge-bicolouring if and only if every edge receives `2` colours and each colour occurs on an even
number of edges incident with each vertex `v ∈ V(G)`. -/
theorem isEdgeBicolouring_iff_of_loopless [Finite E(G)] (hloop : G.Loopless) {γ : Type*}
    {C : E(G) → Finset γ} :
    IsEdgeBicolouring G C ↔
      (∀ e : E(G), (C e).card = 2) ∧
      ∀ (c : γ), ∀ v ∈ V(G), Even {e : E(G) | G.Inc e.1 v ∧ c ∈ C e}.ncard := by
  rw [isEdgeBicolouring_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun c ↦ ?_
  let F : Set β := {e | ∃ he : e ∈ E(G), c ∈ C ⟨e, he⟩}
  let Gc : Graph α β := G.restrict F
  have _ : Finite E(Gc) := (Set.toFinite E(G)).subset Graph.restrict_le.edgeSet_mono
  have _ : Gc.Loopless := @Graph.Loopless.anti _ _ G Gc hloop Graph.restrict_le
  rw [Gc.isEven_iff_forall_even_degree]
  refine forall_congr' fun v ↦ imp_congr Iff.rfl ?_
  have hdeg : Gc.degree v = {e : E(G) | G.Inc e.1 v ∧ c ∈ C e}.ncard := by
    have hsub : Gc.incidenceSet v ⊆ E(G) :=
      (Gc.incidenceSet_subset_edgeSet v).trans Graph.restrict_le.edgeSet_mono
    calc
      Gc.degree v = (Gc.incidenceSet v).ncard := by
        rw [Gc.degree_eq_incidenceCount, Gc.incidenceCount_def]
      _ = (Gc.incidenceSet v ∩ E(G)).ncard := congrArg Set.ncard (inter_eq_left.mpr hsub).symm
      _ = {e : E(G) | e.1 ∈ Gc.incidenceSet v}.ncard :=
        (Set.ncard_subtype (· ∈ E(G)) (Gc.incidenceSet v)).symm
      _ = {e : E(G) | G.Inc e.1 v ∧ c ∈ C e}.ncard := by
        refine congrArg Set.ncard (Set.ext fun e ↦ ?_)
        simp only [Gc, mem_ofPred_eq, Graph.mem_incidenceSet, Graph.restrict_inc, F]
        exact ⟨fun ⟨hinc, _, hc⟩ ↦ ⟨hinc, hc⟩, fun ⟨hinc, hc⟩ ↦ ⟨hinc, e.2, hc⟩⟩
  rw [hdeg]

/-- **Equivalence of Edge-Bicolourings and Cycle Double Covers**: a finite multigraph admits an
edge-bicolouring if and only if it admits a cycle double cover. -/
theorem hasEdgeBicolouring_iff_hasCycleDoubleCover [Finite V(G)] [Finite E(G)] :
    HasEdgeBicolouring G ↔ HasCycleDoubleCover G := by
  classical
  refine ⟨fun ⟨γ, C, hcard, heven⟩ ↦ ?_, fun ⟨ι, hfin, base, cyc, hcyc, hcov⟩ ↦ ?_⟩
  · cases nonempty_fintype E(G)
    let Scol : Finset γ := Finset.univ.biUnion C
    let Fc : Scol → Set β := fun c ↦ {e | ∃ he : e ∈ E(G), c.1 ∈ C ⟨e, he⟩}
    let Gc : Scol → Graph α β := fun c ↦ G.restrict (Fc c)
    have hdecomp : ∀ c : Scol,
        ∃ (k : ℕ) (D : Fin k → Set β),
          Pairwise (Disjoint on D) ∧ (⋃ j, D j) = E(Gc c) ∧
            ∀ j, ∃ u ∈ V(Gc c), ∃ w : (Gc c).Walk u u, w.IsCycle ∧ {e | e ∈ w.edges} = D j := by
      intro c
      have _ : Finite V(Gc c) := inferInstanceAs (Finite V(G))
      have _ : Finite E(Gc c) := (Set.toFinite E(G)).subset Graph.restrict_le.edgeSet_mono
      exact (Gc c).isEven_iff_exists_cycle_decomposition.mp (heven c.1)
    let k : Scol → ℕ := fun c ↦ (hdecomp c).choose
    let D : ∀ c : Scol, Fin (k c) → Set β := fun c ↦ (hdecomp c).choose_spec.choose
    have hD_spec : ∀ c : Scol,
        Pairwise (Disjoint on D c) ∧ (⋃ j, D c j) = E(Gc c) ∧
          ∀ j, ∃ u ∈ V(Gc c), ∃ w : (Gc c).Walk u u, w.IsCycle ∧ {e | e ∈ w.edges} = D c j :=
      fun c ↦ (hdecomp c).choose_spec.choose_spec
    let ι : Type := Σ c : Scol, Fin (k c)
    let base : ι → α := fun i ↦ ((hD_spec i.1).2.2 i.2).choose
    let w₀ : ∀ i : ι, (Gc i.1).Walk (base i) (base i) :=
      fun i ↦ ((hD_spec i.1).2.2 i.2).choose_spec.2.choose
    have hw₀ : ∀ i : ι, (w₀ i).IsCycle ∧ {e | e ∈ (w₀ i).edges} = D i.1 i.2 :=
      fun i ↦ ((hD_spec i.1).2.2 i.2).choose_spec.2.choose_spec
    let cyc : ∀ i : ι, G.Walk (base i) (base i) := fun i ↦ (w₀ i).mapLe Graph.restrict_le
    refine ⟨ι, inferInstance, base, cyc,
      fun i ↦ (Graph.Walk.isCycle_mapLe Graph.restrict_le (w₀ i)).mpr (hw₀ i).1, fun e he ↦ ?_⟩
    have hmem_cyc (i : ι) : e ∈ (cyc i).edges ↔ e ∈ D i.1 i.2 := by
      rw [Graph.Walk.edges_mapLe_eq_edges]
      exact Set.ext_iff.mp (hw₀ i).2 e
    let φ : {i : ι // e ∈ (cyc i).edges} → {c : γ // c ∈ C ⟨e, he⟩} := fun ⟨i, hi⟩ ↦
      ⟨i.1.1, by
        have heD : e ∈ D i.1 i.2 := (hmem_cyc i).mp hi
        have heGc : e ∈ E(Gc i.1) := (hD_spec i.1).2.1 ▸ mem_iUnion.mpr ⟨i.2, heD⟩
        obtain ⟨_, _, hc⟩ := heGc
        exact hc⟩
    have hbij : Bijective φ := by
      refine ⟨fun ⟨⟨c₁, j₁⟩, hi₁⟩ ⟨⟨c₂, j₂⟩, hi₂⟩ hφ ↦ ?_, fun ⟨c₀, hc₀⟩ ↦ ?_⟩
      · have hc_eq : c₁ = c₂ := Subtype.ext (by simpa [φ] using congrArg Subtype.val hφ)
        subst hc_eq
        have he₁ : e ∈ D c₁ j₁ := (hmem_cyc ⟨c₁, j₁⟩).mp hi₁
        have he₂ : e ∈ D c₁ j₂ := (hmem_cyc ⟨c₁, j₂⟩).mp hi₂
        have hj_eq : j₁ = j₂ := by
          by_contra hne
          exact disjoint_left.mp ((hD_spec c₁).1 hne) he₁ he₂
        subst hj_eq
        rfl
      · have hc_S : c₀ ∈ Scol :=
          Finset.mem_biUnion.mpr ⟨⟨e, he⟩, Finset.mem_univ _, hc₀⟩
        let c : Scol := ⟨c₀, hc_S⟩
        have heGc : e ∈ E(Gc c) := ⟨he, he, hc₀⟩
        obtain ⟨j, hj⟩ := mem_iUnion.mp ((hD_spec c).2.1.symm ▸ heGc)
        exact ⟨⟨⟨c, j⟩, (hmem_cyc ⟨c, j⟩).mpr hj⟩, rfl⟩
    rw [Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card, Fintype.card_coe,
      hcard ⟨e, he⟩]
  · let C : E(G) → Finset ι := fun e ↦ Finset.univ.filter fun i : ι ↦ e.1 ∈ (cyc i).edges
    refine ⟨ι, C, fun e ↦ ?_, fun i ↦ ?_⟩
    · have h := hcov e.1 e.2
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    · let Fi : Set β := {e | ∃ he : e ∈ E(G), i ∈ C ⟨e, he⟩}
      let Gi : Graph α β := G.restrict Fi
      have _ : Finite V(Gi) := inferInstanceAs (Finite V(G))
      have _ : Finite E(Gi) := (Set.toFinite E(G)).subset Graph.restrict_le.edgeSet_mono
      have hE_Gi : E(Gi) = {e | e ∈ (cyc i).edges} := by
        ext e
        simp only [Gi, Graph.edgeSet_restrict, Fi, mem_inter_iff, mem_ofPred_eq, C,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, _, hm⟩ ↦ hm,
          fun hm ↦ ⟨(cyc i).edges_subset_edgeSet hm, (cyc i).edges_subset_edgeSet hm, hm⟩⟩
      rw [Gi.isEven_iff_exists_cycle_decomposition]
      refine ⟨1, fun _ ↦ {e | e ∈ (cyc i).edges},
        fun a b hab ↦ absurd (Subsingleton.elim a b) hab, ?_, fun _ ↦ ?_⟩
      · rw [hE_Gi]
        ext e
        simp
      · have hpos : 0 < (cyc i).length :=
          Nat.pos_of_ne_zero fun h0 ↦ (hcyc i).not_nil (Graph.Walk.length_eq_zero_iff.mp h0)
        have hbase_mem : base i ∈ V(Gi) :=
          (cyc i).support_subset_vertexSet_of_pos hpos (base i) (cyc i).start_mem_support
        have htr : ∀ e, e ∈ (cyc i).edges → e ∈ E(Gi) := fun e he ↦ hE_Gi ▸ he
        exact ⟨base i, hbase_mem, (cyc i).transfer Graph.restrict_le htr,
          (Graph.Walk.isCycle_transfer Graph.restrict_le (cyc i) htr).mpr (hcyc i),
          by simp only [Graph.Walk.edges_transfer]⟩

end EdgeBicolouring

/-! ### Edge-Bicolourings of Simple Graphs -/

section SimpleEdgeBicolouring

variable {V : Type u} (G : SimpleGraph V)

/-- An *edge-bicolouring* of a simple graph `G` with colours in `γ` assigns a 2-element colour set
`C e` to each edge `e : G.edgeSet` such that at every vertex `v : V` and for every colour `c : γ`,
the set of incident edges at `v` carrying colour `c` is finite and has even cardinality. -/
def SimpleIsEdgeBicolouring {γ : Type*} (C : G.edgeSet → Finset γ) : Prop :=
  (∀ e : G.edgeSet, (C e).card = 2) ∧
  ∀ (c : γ) (v : V),
    {e : G.edgeSet | v ∈ e.1 ∧ c ∈ C e}.Finite ∧
    Even {e : G.edgeSet | v ∈ e.1 ∧ c ∈ C e}.ncard

theorem simpleIsEdgeBicolouring_def {γ : Type*} (C : G.edgeSet → Finset γ) :
    SimpleIsEdgeBicolouring G C =
      ((∀ e : G.edgeSet, (C e).card = 2) ∧
      ∀ (c : γ) (v : V),
        {e : G.edgeSet | v ∈ e.1 ∧ c ∈ C e}.Finite ∧
        Even {e : G.edgeSet | v ∈ e.1 ∧ c ∈ C e}.ncard) := (rfl)

@[simp, grind =]
theorem simpleIsEdgeBicolouring_iff {γ : Type*} (C : G.edgeSet → Finset γ) :
    SimpleIsEdgeBicolouring G C ↔
      (∀ e : G.edgeSet, (C e).card = 2) ∧
      ∀ (c : γ) (v : V),
        {e : G.edgeSet | v ∈ e.1 ∧ c ∈ C e}.Finite ∧
        Even {e : G.edgeSet | v ∈ e.1 ∧ c ∈ C e}.ncard := Iff.rfl

/-- A simple graph `G` admits an *edge-bicolouring* if there exist a colour type `γ : Type` and an
assignment `C : G.edgeSet → Finset γ` satisfying `SimpleIsEdgeBicolouring G C`. -/
def SimpleHasEdgeBicolouring : Prop :=
  ∃ (γ : Type) (C : G.edgeSet → Finset γ), SimpleIsEdgeBicolouring G C

theorem simpleHasEdgeBicolouring_def :
    SimpleHasEdgeBicolouring G =
      ∃ (γ : Type) (C : G.edgeSet → Finset γ), SimpleIsEdgeBicolouring G C := (rfl)

@[simp, grind =]
theorem simpleHasEdgeBicolouring_iff :
    SimpleHasEdgeBicolouring G ↔
      ∃ (γ : Type) (C : G.edgeSet → Finset γ), SimpleIsEdgeBicolouring G C := Iff.rfl

variable {G}

/-- An explicit edge-bicolouring of `G` over `γ : Type` witnesses `SimpleHasEdgeBicolouring G`. -/
theorem SimpleIsEdgeBicolouring.hasEdgeBicolouring {γ : Type} {C : G.edgeSet → Finset γ}
    (h : SimpleIsEdgeBicolouring G C) : SimpleHasEdgeBicolouring G :=
  ⟨γ, C, h⟩

/-- On a finite vertex type, `SimpleIsEdgeBicolouring G C` reduces to each edge receiving `2`
colours and each colour occurring on an even number of incident edges at every vertex. -/
theorem simpleIsEdgeBicolouring_iff_of_finite [Finite V] {γ : Type*} {C : G.edgeSet → Finset γ} :
    SimpleIsEdgeBicolouring G C ↔
      (∀ e : G.edgeSet, (C e).card = 2) ∧
      ∀ (c : γ) (v : V), Even {e : G.edgeSet | v ∈ e.1 ∧ c ∈ C e}.ncard := by
  rw [simpleIsEdgeBicolouring_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    ⟨And.right, fun h ↦ ⟨Set.toFinite _, h⟩⟩

/-- Regarding a simple graph `G` as `Graph.ofSimpleGraph G` identifies multigraph edge-bicolourings
with simple-graph edge-bicolourings. -/
theorem simpleIsEdgeBicolouring_ofSimpleGraph_iff (G : SimpleGraph V) {γ : Type*}
    (C : G.edgeSet → Finset γ) :
    IsEdgeBicolouring (Graph.ofSimpleGraph G) C ↔ SimpleIsEdgeBicolouring G C := by
  rw [simpleIsEdgeBicolouring_iff]
  change ((∀ e : G.edgeSet, (C e).card = 2) ∧
    ∀ c : γ, ((Graph.ofSimpleGraph G).restrict
      {e | ∃ he : e ∈ G.edgeSet, c ∈ C ⟨e, he⟩}).IsEven) ↔ _
  refine and_congr_right fun _ ↦ forall_congr' fun c ↦ ?_
  let F : Set (Sym2 V) := {e | ∃ he : e ∈ G.edgeSet, c ∈ C ⟨e, he⟩}
  let Gc := (Graph.ofSimpleGraph G).restrict F
  have _ : Gc.Loopless :=
    @Graph.Loopless.anti _ _ (Graph.ofSimpleGraph G) Gc inferInstance Graph.restrict_le
  rw [Gc.isEven_def]
  have hinc_ofSimple (e : Sym2 V) (v : V) :
      (Graph.ofSimpleGraph G).Inc e v ↔ e ∈ G.edgeSet ∧ v ∈ e := by
    simp only [Graph.Inc, Graph.ofSimpleGraph_isLink]
    exact ⟨fun ⟨w, heq, he⟩ ↦ ⟨he, heq ▸ Sym2.mem_mk_left v w⟩,
      fun ⟨he, hv⟩ ↦ let ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv; ⟨w, hw, he⟩⟩
  have himg (v : V) :
      Gc.incidenceSet v = Subtype.val '' {e : G.edgeSet | v ∈ e.1 ∧ c ∈ C e} := by
    ext e
    simp only [Gc, Graph.mem_incidenceSet, Graph.restrict_inc, hinc_ofSimple, F, mem_ofPred_eq,
      mem_image, Subtype.exists]
    exact ⟨fun ⟨⟨he, hv⟩, _, hc⟩ ↦ ⟨e, he, ⟨hv, hc⟩, rfl⟩,
      fun ⟨_, he, ⟨hv, hc⟩, rfl⟩ ↦ ⟨⟨he, hv⟩, he, hc⟩⟩
  refine ⟨fun h v ↦ ?_, fun h v _ ↦ ?_⟩
  · obtain ⟨hfin, hev⟩ := h v trivial
    have hfin' : {e : G.edgeSet | v ∈ e.1 ∧ c ∈ C e}.Finite :=
      (himg v ▸ hfin).of_finite_image Subtype.val_injective.injOn
    rw [Gc.degree_eq_incidenceCount, Gc.incidenceCount_def, himg v,
      Set.ncard_image_of_injective _ Subtype.val_injective] at hev
    exact ⟨hfin', hev⟩
  · obtain ⟨hfin', hev⟩ := h v
    refine ⟨himg v ▸ hfin'.image Subtype.val, ?_⟩
    rw [Gc.degree_eq_incidenceCount, Gc.incidenceCount_def, himg v,
      Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hev

/-- Regarding a simple graph `G` as `Graph.ofSimpleGraph G` preserves and reflects existence of an
edge-bicolouring. -/
theorem simpleHasEdgeBicolouring_ofSimpleGraph_iff (G : SimpleGraph V) :
    HasEdgeBicolouring (Graph.ofSimpleGraph G) ↔ SimpleHasEdgeBicolouring G := by
  rw [hasEdgeBicolouring_iff, simpleHasEdgeBicolouring_iff]
  exact exists_congr fun _ ↦ exists_congr fun C ↦ simpleIsEdgeBicolouring_ofSimpleGraph_iff G C

/-- On a finite simple graph `G`, existence of an edge-bicolouring is equivalent to existence of a
cycle double cover. -/
theorem simpleHasEdgeBicolouring_iff_hasCycleDoubleCover [Finite V] (G : SimpleGraph V) :
    SimpleHasEdgeBicolouring G ↔ G.HasCycleDoubleCover := by
  rw [← simpleHasEdgeBicolouring_ofSimpleGraph_iff,
    hasEdgeBicolouring_iff_hasCycleDoubleCover,
    hasCycleDoubleCover_ofSimpleGraph_iff]

end SimpleEdgeBicolouring

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `SimpleGraph.completeGraph (Fin 4)` ($K_4$) admits an edge-bicolouring. -/
theorem simpleHasEdgeBicolouring_completeGraph_fin4 :
    SimpleHasEdgeBicolouring (SimpleGraph.completeGraph (Fin 4)) :=
  (simpleHasEdgeBicolouring_iff_hasCycleDoubleCover (SimpleGraph.completeGraph (Fin 4))).mpr
    SimpleGraph.hasOrientableCycleDoubleCover_completeGraph_fin4.hasCycleDoubleCover

/-- Negative witness: `SimpleGraph.completeGraph (Fin 2)` ($K_2$, a single bridge edge) admits no
edge-bicolouring. -/
theorem not_simpleHasEdgeBicolouring_completeGraph_fin2 :
    ¬ SimpleHasEdgeBicolouring (SimpleGraph.completeGraph (Fin 2)) := by
  rw [simpleHasEdgeBicolouring_iff_hasCycleDoubleCover]
  exact SimpleGraph.not_hasCycleDoubleCover_completeGraph_fin2

end Witnesses

end Papers.arxiv_2607_15399
