module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part II", arXiv:2606.29404 (v1),
   https://arxiv.org/abs/2606.29404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29404.Potentials
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Hypergraph Cluster Decompositions, Tuple Formulas, and Spanning Partition Schemes

Combinatorial hypergraph identities for finite particle tuples and conditional hypergraphs from
`arXiv:2606.29404v1` under standard Lean axioms:
1. Cluster decomposition of `hypergraphs V` over `UnivPartition V` into `clusterHypergraphs`.
2. Subset-counting formula for `multiChoose`, tuple formulas for `condPotential`, `condBoltzmann`,
   `boltzmannFactor`, and `clusterUrsellTuple`, and decompositions into `spanningHypergraphs` and
   `condSpanningHypergraphs`.
3. Explicit well-order partition scheme (`minSpanningHypergraph`, `maxSpanningHypergraph`,
   `incrementalSpan`), existential partition scheme `exists_spanningHypergraph_partition_scheme`,
   incremental vertex partition, and weighted interval-sum factorization.

## Source correspondence

* `arXiv:2606.29404v1`, Subsection 2.2, Section 4 introductory formulas, Subsection 4.4
  (`\label{lem:spanning-hypergraph-partition-scheme}`), and Subsection 5.2.
-/

public section

namespace Papers.arxiv_2606_29404

/-! ### 1. Cluster Decomposition of Hypergraphs -/

/-- When $V$ is empty, $\mathfrak C_V = \varnothing$ since connected graphs are non-empty. -/
@[simp]
theorem clusterHypergraphs_of_isEmpty (V : Type*) [Fintype V] [IsEmpty V] :
    clusterHypergraphs V = ∅ := by
  ext h; simp only [mem_clusterHypergraphs, Finset.notMem_empty, iff_false, not_and]
  intro _ hconn; rcases hconn.nonempty with ⟨v⟩; exact IsEmpty.false v

/-- On a non-empty subsingleton type $V$, $\mathfrak C_V = \mathfrak H_V$. -/
theorem clusterHypergraphs_of_subsingleton (V : Type*) [Fintype V] [Nonempty V]
    [Subsingleton V] : clusterHypergraphs V = hypergraphs V := by
  ext h; simp [SimpleGraph.Connected.of_subsingleton]

/-- When $|V| = 1$, every hypergraph on $V$ is a cluster hypergraph ($\mathfrak C_V =
\mathfrak H_V$). -/
theorem clusterHypergraphs_of_card_eq_one {V : Type*} [Fintype V] (hV : Fintype.card V = 1) :
    clusterHypergraphs V = hypergraphs V := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by lia)
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV.le
  exact clusterHypergraphs_of_subsingleton V

/-- Type of unordered set partitions $\mathfrak P_V$ of a finite vertex type $V$. -/
abbrev UnivPartition (V : Type*) [Fintype V] : Type _ :=
  @Finpartition (Finset V) (@Finset.instLattice V (Classical.decEq V)) _ (Finset.univ : Finset V)

/-- Blocks of an unordered set partition $P \in \mathfrak P_V$. -/
def partitionParts {V : Type*} [Fintype V] (P : UnivPartition V) : Finset (Finset V) :=
  @Finpartition.parts (Finset V) (@Finset.instLattice V (Classical.decEq V)) _ Finset.univ P

/-- Finite set $\mathfrak P_V$ of all unordered partitions of a finite vertex type $V$. -/
noncomputable def univPartitions (V : Type*) [Fintype V] : Finset (UnivPartition V) :=
  let _ : DecidableEq V := Classical.decEq V; Finset.univ

/-- Every unordered partition of $V$ belongs to `univPartitions V`. -/
@[simp]
theorem mem_univPartitions {V : Type*} [Fintype V] (P : UnivPartition V) :
    P ∈ univPartitions V := by
  let _ : DecidableEq V := Classical.decEq V; unfold univPartitions; exact Finset.mem_univ P

/-- Every block of a partition $P \in \mathfrak P_V$ is non-empty. -/
theorem nonempty_of_mem_partitionParts {V : Type*} [Fintype V] {P : UnivPartition V}
    {B : Finset V} (hB : B ∈ partitionParts P) : B.Nonempty := by
  let _ : DecidableEq V := Classical.decEq V; exact P.nonempty_of_mem_parts hB

/-- Blocks in `partitionParts P` are pairwise disjoint. -/
theorem pairwiseDisjoint_partitionParts {V : Type*} [Fintype V] (P : UnivPartition V) :
    (partitionParts P : Set (Finset V)).PairwiseDisjoint id := by
  let _ : DecidableEq V := Classical.decEq V; exact P.disjoint

/-- Every vertex $v \in V$ belongs to a unique block of `partitionParts P`. -/
theorem existsUnique_mem_partitionParts {V : Type*} [Fintype V] (P : UnivPartition V) (v : V) :
    ∃! B, B ∈ partitionParts P ∧ v ∈ B := by
  let _ : DecidableEq V := Classical.decEq V; exact P.existsUnique_mem (Finset.mem_univ v)

/-- Connected-component partition of $V$ induced by the primal graph of $\mathfrak h$. -/
noncomputable def hypergraphPartition {V : Type*} [Fintype V]
    (h : Finset (Finset V)) : UnivPartition V :=
  let _ : DecidableEq V := Classical.decEq V
  let s : Setoid V :=
    ⟨(primalSimpleGraph h).Reachable, (primalSimpleGraph h).reachable_is_equivalence⟩
  let _ : DecidableRel s.r := Classical.decRel _
  Finpartition.ofSetoid s

private noncomputable def pullSubtypeEdge {V : Type*} (B e : Finset V) : Finset B :=
  @Finset.filter B (fun x ↦ x.1 ∈ e) (Classical.decPred _) Finset.univ

private lemma mem_pullSubtypeEdge {V : Type*} {B e : Finset V} {x : B} :
    x ∈ pullSubtypeEdge B e ↔ x.1 ∈ e := by simp [pullSubtypeEdge]

private lemma map_pullSubtypeEdge {V : Type*} {B e : Finset V} (he : e ⊆ B) :
    (pullSubtypeEdge B e).map ⟨Subtype.val, Subtype.val_injective⟩ = e := by
  ext v
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, mem_pullSubtypeEdge]
  exact ⟨fun ⟨w, _, hw, hweq⟩ ↦ hweq ▸ hw, fun hv ↦ ⟨v, he hv, hv, rfl⟩⟩

private lemma pullSubtypeEdge_map {V : Type*} (B : Finset V) (eB : Finset B) :
    pullSubtypeEdge B (eB.map ⟨Subtype.val, Subtype.val_injective⟩) = eB := by
  ext ⟨v, hv⟩
  simp only [mem_pullSubtypeEdge, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
  exact ⟨fun ⟨w, _, hw, heq⟩ ↦ by subst heq; exact hw, fun h ↦ ⟨v, hv, h, rfl⟩⟩

private noncomputable def restrictHypergraphToBlock {V : Type*} (B : Finset V)
    (h : Finset (Finset V)) : Finset (Finset B) :=
  @Finset.image _ _ (Classical.decEq _) (pullSubtypeEdge B)
    (@Finset.filter _ (fun e ↦ e ⊆ B) (Classical.decPred _) h)

private noncomputable def assembleClusterFamily {V : Type*} [Fintype V] (P : UnivPartition V)
    (hs : ∀ B ∈ partitionParts P, Finset (Finset B)) : Finset (Finset V) :=
  @Finset.biUnion _ _ (Classical.decEq _) (partitionParts P).attach fun B ↦
    (hs B.1 B.2).map ⟨fun eB ↦ eB.map ⟨Subtype.val, Subtype.val_injective⟩, Finset.map_injective _⟩

private lemma mem_hypergraphPartition_parts_iff {V : Type*} [Fintype V]
    {h : Finset (Finset V)} {B : Finset V} :
    B ∈ partitionParts (hypergraphPartition h) ↔
      ∃ u : V, B = @Finset.filter V (fun v ↦ (primalSimpleGraph h).Reachable u v)
        (Classical.decPred _) Finset.univ := by
  let _ : DecidableEq V := Classical.decEq V
  unfold partitionParts hypergraphPartition Finpartition.ofSetoid Finpartition.ofSetSetoid
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩⟩ <;> · subst hu; ext v; simp

private lemma edge_subset_part_of_mem {V : Type*} [Fintype V] {h : Finset (Finset V)}
    {B e : Finset V} (hB : B ∈ partitionParts (hypergraphPartition h)) (he : e ∈ h) {u : V}
    (huB : u ∈ B) (hue : u ∈ e) : e ⊆ B := by
  obtain ⟨w, hwB⟩ := mem_hypergraphPartition_parts_iff.mp hB
  rw [hwB] at huB ⊢; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huB
  intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases huv : u = v
  · exact huv ▸ huB
  · exact huB.trans (SimpleGraph.Adj.reachable (primalSimpleGraph_adj.mpr ⟨huv, e, he, hue, hv⟩))

private lemma restrictHypergraphToBlock_mem_cluster {V : Type*} [Fintype V]
    {h : Finset (Finset V)} (hh : h ∈ hypergraphs V) {B : Finset V}
    (hB : B ∈ partitionParts (hypergraphPartition h)) :
    restrictHypergraphToBlock B h ∈ clusterHypergraphs B := by
  rw [mem_clusterHypergraphs]; refine ⟨fun eB heB ↦ ?_, ?_⟩
  · rw [restrictHypergraphToBlock, @Finset.mem_image _ _ (Classical.decEq _)] at heB
    rcases heB with ⟨e, heF, rfl⟩
    have heF' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp heF
    rcases (mem_hypergraphs.mp hh) e heF'.1 with ⟨v, hv⟩
    exact ⟨⟨v, heF'.2 hv⟩, mem_pullSubtypeEdge.mpr hv⟩
  · obtain ⟨w, hwB⟩ := mem_hypergraphPartition_parts_iff.mp hB
    have hmemB : ∀ z : V, z ∈ B ↔ (primalSimpleGraph h).Reachable w z := fun z ↦ by rw [hwB]; simp
    have hBne : Nonempty B := ⟨⟨w, (hmemB w).mpr SimpleGraph.Reachable.rfl⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    have hr := ((primalSimpleGraph h).reachable_iff_reflTransGen x.1 y.1).mp
      (((hmemB x.1).mp x.2).symm.trans ((hmemB y.1).mp y.2))
    have haux : ∀ u : V, Relation.ReflTransGen (primalSimpleGraph h).Adj u y.1 →
        ∀ hu : u ∈ B,
          (primalSimpleGraph (restrictHypergraphToBlock B h)).Reachable ⟨u, hu⟩ y := by
      intro u huy; induction huy using Relation.ReflTransGen.head_induction_on with
      | refl => intro hu; rw [show (⟨y.1, hu⟩ : B) = y from Subtype.ext rfl]
      | @head a c hadj _ ih =>
        intro ha; rcases primalSimpleGraph_adj.mp hadj with ⟨hne, e, heh, hae, hce⟩
        have hesub : e ⊆ B := edge_subset_part_of_mem hB heh ha hae
        have hcB : c ∈ B := hesub hce
        have hadj' : (primalSimpleGraph (restrictHypergraphToBlock B h)).Adj
            ⟨a, ha⟩ ⟨c, hcB⟩ := primalSimpleGraph_adj.mpr
          ⟨fun hsub ↦ hne (congrArg Subtype.val hsub), pullSubtypeEdge B e, by
            rw [restrictHypergraphToBlock, @Finset.mem_image _ _ (Classical.decEq _)]
            exact ⟨e, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨heh, hesub⟩, rfl⟩,
            mem_pullSubtypeEdge.mpr hae, mem_pullSubtypeEdge.mpr hce⟩
        exact hadj'.reachable.trans (ih hcB)
    exact haux x.1 hr x.2

private lemma mem_assembleClusterFamily {V : Type*} [Fintype V] (P : UnivPartition V)
    (hs : ∀ B ∈ partitionParts P, Finset (Finset B)) {e : Finset V} :
    e ∈ assembleClusterFamily P hs ↔
      ∃ B, ∃ hB : B ∈ partitionParts P, ∃ eB ∈ hs B hB,
        eB.map ⟨Subtype.val, Subtype.val_injective⟩ = e := by
  classical
  have hbi : assembleClusterFamily P hs = (partitionParts P).attach.biUnion fun B ↦
      (hs B.1 B.2).map ⟨fun eB ↦ eB.map ⟨Subtype.val, Subtype.val_injective⟩,
        Finset.map_injective _⟩ := by
    unfold assembleClusterFamily; congr; exact Subsingleton.elim _ _
  rw [hbi, Finset.mem_biUnion]
  simp only [Finset.mem_attach, true_and, Finset.mem_map, Function.Embedding.coeFn_mk,
    Subtype.exists]

private lemma assembleClusterFamily_props {V : Type*} [Fintype V]
    (P : UnivPartition V) (hs : ∀ B ∈ partitionParts P, Finset (Finset B))
    (hhs : ∀ B (hB : B ∈ partitionParts P), hs B hB ∈ clusterHypergraphs B) :
    let h := assembleClusterFamily P hs
    h ∈ hypergraphs V ∧ hypergraphPartition h = P ∧
      (∀ B (hB : B ∈ partitionParts P), restrictHypergraphToBlock B h = hs B hB) := by
  let _ : DecidableEq V := Classical.decEq V
  dsimp only; set h := assembleClusterFamily P hs
  have hh : h ∈ hypergraphs V := mem_hypergraphs.mpr fun e he ↦ by
    rcases (mem_assembleClusterFamily P hs).mp he with ⟨B, hB, eB, heB, rfl⟩
    exact ((mem_clusterHypergraphs.mp (hhs B hB)).1 eB heB).map
  have hclosed : ∀ {B : Finset V}, B ∈ partitionParts P → ∀ {u v : V}, u ∈ B →
      (primalSimpleGraph h).Reachable u v → v ∈ B := by
    intro B hB u v hu huv
    have hr := ((primalSimpleGraph h).reachable_iff_reflTransGen u v).mp huv; clear huv
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact hu
    | @head a c hadj _ ih =>
      rcases primalSimpleGraph_adj.mp hadj with ⟨_, e, heh, hae, hce⟩
      rcases (mem_assembleClusterFamily P hs).mp heh with ⟨B', hB', eB, _, rfl⟩
      rcases Finset.mem_map.mp hae with ⟨xa, _, hxa⟩
      rcases Finset.mem_map.mp hce with ⟨xc, _, hxc⟩
      exact ih (P.eq_of_mem_parts hB hB' hu (hxa ▸ xa.2) ▸ hxc ▸ xc.2)
  have hconnB : ∀ {B : Finset V} (hB : B ∈ partitionParts P) {u v : V}, u ∈ B → v ∈ B →
      (primalSimpleGraph h).Reachable u v := fun {B} hB {u v} hu hv ↦ by
    have hconn := (mem_clusterHypergraphs.mp (hhs B hB)).2
    let hhom : primalSimpleGraph (hs B hB) →g primalSimpleGraph h :=
      { toFun := Subtype.val
        map_rel' := fun {x y} hadj ↦ by
          rcases primalSimpleGraph_adj.mp hadj with ⟨hne, eB, heB, hx, hy⟩
          exact primalSimpleGraph_adj.mpr ⟨Subtype.coe_ne_coe.mpr hne,
            eB.map ⟨Subtype.val, Subtype.val_injective⟩,
            (mem_assembleClusterFamily P hs).mpr ⟨B, hB, eB, heB, rfl⟩,
            Finset.mem_map.mpr ⟨x, hx, rfl⟩, Finset.mem_map.mpr ⟨y, hy, rfl⟩⟩ }
    simpa [hhom] using (hconn ⟨u, hu⟩ ⟨v, hv⟩).map hhom
  have hpart : hypergraphPartition h = P := by
    ext B; change B ∈ partitionParts (hypergraphPartition h) ↔ B ∈ partitionParts P
    rw [mem_hypergraphPartition_parts_iff]; constructor
    · rintro ⟨u, rfl⟩; rcases P.exists_mem (Finset.mem_univ u) with ⟨B, hB, huB⟩
      suffices (@Finset.filter V (fun v ↦ (primalSimpleGraph h).Reachable u v)
          (Classical.decPred _) Finset.univ) = B by rwa [this]
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hclosed hB huB, hconnB hB huB⟩
    · intro hB; rcases P.nonempty_of_mem_parts hB with ⟨u, huB⟩; refine ⟨u, ?_⟩
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hv ↦ hconnB hB huB hv, hclosed hB huB⟩
  have hrec : ∀ B (hB : B ∈ partitionParts P), restrictHypergraphToBlock B h = hs B hB := by
    intro B hB; ext eB
    rw [restrictHypergraphToBlock, @Finset.mem_image _ _ (Classical.decEq _)]; constructor
    · rintro ⟨e, heF, rfl⟩
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp heF with ⟨heh, hesub⟩
      rcases (mem_assembleClusterFamily P hs).mp heh with ⟨B', hB', eB', heB', rfl⟩
      rcases (mem_clusterHypergraphs.mp (hhs B' hB')).1 eB' heB' with ⟨x, hx⟩
      have hBB' : B' = B := P.eq_of_mem_parts hB' hB x.2 (hesub (Finset.mem_map.mpr ⟨x, hx, rfl⟩))
      subst hBB'; rwa [pullSubtypeEdge_map]
    · intro heB
      refine ⟨eB.map ⟨Subtype.val, Subtype.val_injective⟩,
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨?_, ?_⟩, pullSubtypeEdge_map B eB⟩
      · exact (mem_assembleClusterFamily P hs).mpr ⟨B, hB, eB, heB, rfl⟩
      · intro v hv; rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact x.2
  exact ⟨hh, hpart, hrec⟩

/-- Cluster decomposition identity: summing $\prod_{e \in \mathfrak h} w(e)$ over $\mathfrak H_V$
factors over unordered partitions $P \in \mathfrak P_V$ into products of cluster sums. -/
theorem sum_hypergraphs_prod_eq_sum_univPartitions {V R : Type*} [Fintype V] [CommSemiring R]
    (w : Finset V → R) :
    ∑ h ∈ hypergraphs V, ∏ e ∈ h, w e =
      ∑ P ∈ univPartitions V, ∏ B ∈ partitionParts P,
        ∑ hB ∈ clusterHypergraphs B,
          ∏ e ∈ hB, w (e.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := hypergraphPartition)
    (t := univPartitions V) (fun _ _ ↦ mem_univPartitions _)]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Finset.prod_sum]; symm
  refine Finset.sum_bij (fun hs _ ↦ assembleClusterFamily P hs) ?_ ?_ ?_ ?_
  · intro hs hhs; rw [Finset.mem_pi] at hhs
    rcases assembleClusterFamily_props P hs hhs with ⟨hh, hpart, _⟩
    exact Finset.mem_filter.mpr ⟨hh, hpart⟩
  · intro hs₁ hhs₁ hs₂ hhs₂ heq; rw [Finset.mem_pi] at hhs₁ hhs₂
    rcases assembleClusterFamily_props P hs₁ hhs₁ with ⟨_, _, hrec₁⟩
    rcases assembleClusterFamily_props P hs₂ hhs₂ with ⟨_, _, hrec₂⟩
    funext B hB; rw [← hrec₁ B hB, ← hrec₂ B hB, heq]
  · intro h hh; rcases Finset.mem_filter.mp hh with ⟨hhH, rfl⟩
    refine ⟨fun B _ ↦ restrictHypergraphToBlock B h,
      Finset.mem_pi.mpr fun _ hB ↦ restrictHypergraphToBlock_mem_cluster hhH hB, ?_⟩
    ext e; rw [mem_assembleClusterFamily]; constructor
    · rintro ⟨B, _, eB, heB, rfl⟩
      rw [restrictHypergraphToBlock, @Finset.mem_image _ _ (Classical.decEq _)] at heB
      rcases heB with ⟨e', he'F, rfl⟩
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he'F with ⟨he'h, he'sub⟩
      rwa [map_pullSubtypeEdge he'sub]
    · intro heh; rcases (mem_hypergraphs.mp hhH) e heh with ⟨u, hue⟩
      obtain ⟨B, ⟨hB, huB⟩, _⟩ := existsUnique_mem_partitionParts (hypergraphPartition h) u
      have hesub : e ⊆ B := edge_subset_part_of_mem hB heh huB hue
      refine ⟨B, hB, pullSubtypeEdge B e, ?_, map_pullSubtypeEdge hesub⟩
      rw [restrictHypergraphToBlock, @Finset.mem_image _ _ (Classical.decEq _)]
      exact ⟨e, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨heh, hesub⟩, rfl⟩
  · intro hs hhs; rw [Finset.mem_pi] at hhs
    let liftB (B : {B // B ∈ partitionParts P}) : Finset (Finset V) :=
      (hs B.1 B.2).map ⟨fun eB ↦ eB.map ⟨Subtype.val, Subtype.val_injective⟩,
        Finset.map_injective _⟩
    have hdisj : ((partitionParts P).attach : Set {B // B ∈ partitionParts P}).PairwiseDisjoint
        liftB := by
      intro B₁ _ B₂ _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_map.mp he₁ with ⟨e₁, he₁s, rfl⟩
      rcases Finset.mem_map.mp he₂ with ⟨e₂, _, heq⟩
      simp only [Function.Embedding.coeFn_mk] at heq
      rcases (mem_clusterHypergraphs.mp (hhs B₁.1 B₁.2)).1 e₁ he₁s with ⟨x, hx⟩
      have hm : x.1 ∈ e₂.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        rw [heq]; exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
      rcases Finset.mem_map.mp hm with ⟨y, _, hyx⟩
      simp only [Function.Embedding.coeFn_mk] at hyx
      have hBeq : B₁.1 = B₂.1 := by
        by_contra hneB
        exact Finset.disjoint_left.mp (pairwiseDisjoint_partitionParts P B₁.2 B₂.2 hneB)
          x.2 (hyx ▸ y.2)
      exact hne (Subtype.ext hBeq)
    have hbi_eq : assembleClusterFamily P hs = (partitionParts P).attach.biUnion liftB := by
      ext e; simp [assembleClusterFamily, liftB]
    rw [hbi_eq, Finset.prod_biUnion hdisj]
    exact Finset.prod_congr rfl fun B _ ↦ by rw [Finset.prod_map]; rfl

/-! ### 2. Tuple Formulas and Spanning-Hypergraph Decompositions -/

private lemma multiChoose_eq_prod_of_support_subset {X : Type*} (n k : X →₀ ℕ) (U : Finset X)
    (hn : n.support ⊆ U) (hk : k.support ⊆ U) :
    multiChoose n k = ∏ x ∈ U, (n x).choose (k x) := by
  classical
  rw [multiChoose_def]
  by_cases hkn : k ≤ n
  · simp only [hkn, ↓reduceIte]; unfold Finsupp.prod
    refine Finset.prod_subset hn fun x _ hxn ↦ ?_
    have hnx : n x = 0 := Finsupp.notMem_support_iff.mp hxn
    simp [hnx, Nat.eq_zero_of_le_zero (hnx ▸ hkn x)]
  · simp only [hkn, ↓reduceIte]
    have hex : ∃ x, n x < k x := by by_contra hall; push Not at hall; exact hkn hall
    rcases hex with ⟨x₀, hx₀⟩
    exact (Finset.prod_eq_zero (hk (Finsupp.mem_support_iff.mpr (by lia)))
      (Nat.choose_eq_zero_of_lt hx₀)).symm

private lemma multiChoose_add_diracConfig {X : Type*} (n k : X →₀ ℕ) (x₀ : X) :
    multiChoose (n + diracConfig x₀) k =
      if k x₀ = 0 then multiChoose n k
      else multiChoose n k + multiChoose n (k - diracConfig x₀) := by
  classical
  let U : Finset X := insert x₀ (n.support ∪ k.support)
  have hnU : n.support ⊆ U := Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have hkU : k.support ⊆ U := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have hndU : (n + diracConfig x₀).support ⊆ U := fun x hx ↦ by
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with hnx | hdx
    · exact hnU hnx
    · rw [diracConfig_def] at hdx
      exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hdx)) ▸
        Finset.mem_insert_self _ _
  have hksU : (k - diracConfig x₀).support ⊆ U := fun x hx ↦ hkU (Finsupp.mem_support_iff.mpr
    (by have := Finsupp.mem_support_iff.mp hx; simp only [Finsupp.tsub_apply] at this; lia))
  have hx₀U : x₀ ∈ U := Finset.mem_insert_self _ _
  rw [multiChoose_eq_prod_of_support_subset _ _ U hndU hkU,
    multiChoose_eq_prod_of_support_subset n k U hnU hkU,
    ← Finset.mul_prod_erase U _ hx₀U, ← Finset.mul_prod_erase U _ hx₀U]
  have hrest (m : X →₀ ℕ) (hm : ∀ x ≠ x₀, m x = k x) :
      ∏ x ∈ U.erase x₀, ((n + diracConfig x₀) x).choose (m x) =
        ∏ x ∈ U.erase x₀, (n x).choose (k x) := Finset.prod_congr rfl fun x hx ↦ by
    have hne := Finset.ne_of_mem_erase hx
    simp [diracConfig_apply_of_ne hne.symm, hm x hne]
  rw [hrest k (fun _ _ ↦ rfl), Finsupp.add_apply, diracConfig_apply_self]
  by_cases hk0 : k x₀ = 0
  · simp [hk0]
  · simp only [hk0, ↓reduceIte]
    rw [multiChoose_eq_prod_of_support_subset n (k - diracConfig x₀) U hnU hksU,
      ← Finset.mul_prod_erase U _ hx₀U]
    have hrest2 : ∏ x ∈ U.erase x₀, (n x).choose ((k - diracConfig x₀) x) =
        ∏ x ∈ U.erase x₀, (n x).choose (k x) := Finset.prod_congr rfl fun x hx ↦ by
      simp [diracConfig_apply_of_ne (Finset.ne_of_mem_erase hx).symm]
    rw [hrest2, Finsupp.tsub_apply, diracConfig_apply_self]
    obtain ⟨m, hm⟩ : ∃ m, k x₀ = m + 1 := Nat.exists_eq_succ_of_ne_zero hk0
    rw [hm, Nat.add_sub_cancel, Nat.choose_succ_succ, add_comm ((n x₀).choose m), add_mul]

/-- For any finite subset $T \subseteq J$, the number of subsets $S \subseteq T$ with
$\mathbf x_S = \mathbf k$ equals $\binom{\mathbf x_T}{\mathbf k}$. -/
theorem card_powerset_filter_tupleSubConfig_eq {J X : Type*} (xs : J → X) (T : Finset J)
    (k : X →₀ ℕ) :
    (@Finset.filter _ (fun S ↦ tupleSubConfig xs S = k) (Classical.decPred _) T.powerset).card =
      multiChoose (tupleSubConfig xs T) k := by
  classical
  have hfeq : @Finset.filter _ (fun S ↦ tupleSubConfig xs S = k) (Classical.decPred _)
      T.powerset = T.powerset.filter (fun S ↦ tupleSubConfig xs S = k) := by ext S; simp
  rw [hfeq]; clear hfeq
  induction T using Finset.induction_on generalizing k with
  | empty =>
    rw [tupleSubConfig_empty, Finset.powerset_empty]
    by_cases hk : k = 0
    · subst hk; rw [multiChoose_zero_right]
      have hs : ({∅} : Finset (Finset J)).filter (fun S ↦ tupleSubConfig xs S = 0) = {∅} := by
        ext S; simp +contextual
      rw [hs, Finset.card_singleton]
    · rw [multiChoose_of_not_le (fun hle ↦ hk (le_antisymm hle bot_le)),
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS; rw [Finset.mem_singleton.mp hS, tupleSubConfig_empty]; exact Ne.symm hk
  | insert j₀ T hj₀ ih =>
    have hsub : tupleSubConfig xs (insert j₀ T) = tupleSubConfig xs T + diracConfig (xs j₀) := by
      rw [tupleSubConfig_def, Finset.sum_insert hj₀, ← tupleSubConfig_def, add_comm]
    rw [hsub, multiChoose_add_diracConfig, Finset.powerset_insert, Finset.filter_union]
    have hdisj : Disjoint (T.powerset.filter fun S ↦ tupleSubConfig xs S = k)
        ((T.powerset.image (insert j₀)).filter fun S ↦ tupleSubConfig xs S = k) := by
      rw [Finset.disjoint_left]; intro S hS₁ hS₂
      have hjS₁ : j₀ ∉ S := fun hm ↦ hj₀ (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1 hm)
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hS₂).1 with ⟨S', _, rfl⟩
      exact hjS₁ (Finset.mem_insert_self _ _)
    rw [Finset.card_union_of_disjoint hdisj, ih k]
    by_cases hk0 : k (xs j₀) = 0
    · simp only [hk0, ↓reduceIte]
      suffices ((T.powerset.image (insert j₀)).filter fun S ↦ tupleSubConfig xs S = k) = ∅ by
        simp [this]
      rw [Finset.filter_eq_empty_iff]; intro S hS heq
      rcases Finset.mem_image.mp hS with ⟨S', hS', rfl⟩
      have hjS' : j₀ ∉ S' := fun hm ↦ hj₀ (Finset.mem_powerset.mp hS' hm)
      rw [← heq, tupleSubConfig_def, Finset.sum_insert hjS', Finsupp.add_apply,
        diracConfig_apply_self] at hk0; lia
    · simp only [hk0, ↓reduceIte]; rw [← ih (k - diracConfig (xs j₀))]; congr 1
      refine Finset.card_bij (fun S _ ↦ S.erase j₀) ?_ ?_ ?_
      · intro S hS; rcases Finset.mem_filter.mp hS with ⟨hSim, hSk⟩
        rcases Finset.mem_image.mp hSim with ⟨S', hS', rfl⟩
        have hjS' : j₀ ∉ S' := fun hm ↦ hj₀ (Finset.mem_powerset.mp hS' hm)
        rw [Finset.erase_insert hjS', Finset.mem_filter]; refine ⟨hS', ?_⟩
        have hins : tupleSubConfig xs (insert j₀ S') =
            diracConfig (xs j₀) + tupleSubConfig xs S' := by
          rw [tupleSubConfig_def, Finset.sum_insert hjS', ← tupleSubConfig_def]
        rw [← hSk, hins]; ext x; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; lia
      · intro S₁ hS₁ S₂ hS₂ heq
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hS₁).1 with ⟨S₁', _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hS₂).1 with ⟨S₂', _, rfl⟩
        rw [← Finset.insert_erase (Finset.mem_insert_self j₀ S₁'), heq,
          Finset.insert_erase (Finset.mem_insert_self j₀ S₂')]
      · intro S' hS'; rcases Finset.mem_filter.mp hS' with ⟨hS'T, hS'eq⟩
        have hjS' : j₀ ∉ S' := fun hm ↦ hj₀ (Finset.mem_powerset.mp hS'T hm)
        refine ⟨insert j₀ S', Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hS'T, ?_⟩,
          Finset.erase_insert hjS'⟩
        rw [tupleSubConfig_def, Finset.sum_insert hjS', ← tupleSubConfig_def, hS'eq]
        ext x; simp only [Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases hx : xs j₀ = x
        · subst hx; rw [diracConfig_apply_self]; lia
        · simp [diracConfig_apply_of_ne hx]

/-- On a finite index type $J$, the number of subsets $S \subseteq J$ with $\mathbf x_S =
\mathbf k$ equals $\binom{\mathbf x}{\mathbf k}$. -/
theorem card_univ_powerset_filter_tupleSubConfig_eq {J X : Type*} [Fintype J] (xs : J → X)
    (k : X →₀ ℕ) :
    (@Finset.filter _ (fun S : Finset J ↦ tupleSubConfig xs S = k) (Classical.decPred _)
      Finset.univ.powerset).card = multiChoose (tupleConfig xs) k := by
  rw [card_powerset_filter_tupleSubConfig_eq, tupleSubConfig_univ]

private lemma sum_poissonAntidiag_tupleConfig {J X M : Type*} [Fintype J] [AddCommMonoid M]
    (xs : J → X) (g : (X →₀ ℕ) → M) :
    ∑ kl ∈ poissonAntidiag (tupleConfig xs), multiChoose (tupleConfig xs) kl.1 • g kl.1 =
      ∑ S ∈ (Finset.univ : Finset J).powerset, g (tupleSubConfig xs S) := by
  classical
  have hcompl : ∀ S : Finset J,
      tupleSubConfig xs S + tupleSubConfig xs (Finset.univ \ S) = tupleConfig xs := fun S ↦ by
    rw [tupleSubConfig_def, tupleSubConfig_def, ← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ S), ← tupleSubConfig_def,
      tupleSubConfig_univ]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun S : Finset J ↦ (tupleSubConfig xs S, tupleSubConfig xs (Finset.univ \ S)))
    (t := poissonAntidiag (tupleConfig xs)) (fun S _ ↦ mem_poissonAntidiag.mpr (hcompl S))]
  refine Finset.sum_congr rfl fun ⟨k, l⟩ hkl ↦ ?_
  have hkl_eq : k + l = tupleConfig xs := mem_poissonAntidiag.mp hkl
  let filtK := @Finset.filter _ (fun S : Finset J ↦ tupleSubConfig xs S = k) (Classical.decPred _)
    Finset.univ.powerset
  have hfilt : ((Finset.univ : Finset J).powerset.filter fun S ↦
      (tupleSubConfig xs S, tupleSubConfig xs (Finset.univ \ S)) = (k, l)) = filtK := by
    ext S; rw [Finset.mem_filter, (@Finset.mem_filter _ _ (Classical.decPred _) _ _)]
    simp only [Finset.mem_powerset, Finset.subset_univ, true_and, Prod.mk.injEq]
    refine ⟨And.left, fun hSk ↦ ⟨hSk, ?_⟩⟩
    have hadd : k + tupleSubConfig xs (Finset.univ \ S) = k + l := by
      calc k + tupleSubConfig xs (Finset.univ \ S)
          = tupleSubConfig xs S + tupleSubConfig xs (Finset.univ \ S) := by rw [hSk]
        _ = tupleConfig xs := hcompl S
        _ = k + l := hkl_eq.symm
    exact add_left_cancel hadd
  have hsum : ∑ x ∈ (Finset.univ : Finset J).powerset.filter (fun S ↦
        (tupleSubConfig xs S, tupleSubConfig xs (Finset.univ \ S)) = (k, l)),
        g (tupleSubConfig xs x) = ∑ _ ∈ filtK, g k := by
    rw [hfilt]; exact Finset.sum_congr rfl fun S hS ↦ by
      rw [((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hS).2]
  rw [hsum, Finset.sum_const, card_univ_powerset_filter_tupleSubConfig_eq]

private lemma tupleSubConfig_eq_zero_iff {J X : Type*} (xs : J → X) (S : Finset J) :
    tupleSubConfig xs S = 0 ↔ S = ∅ := by
  classical
  refine ⟨fun h0 ↦ ?_, fun hS ↦ by simp [hS]⟩
  by_contra hne; rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨j, hj⟩
  have hcard : configCard (tupleSubConfig xs S) = 0 := by rw [h0, configCard_zero]
  rw [tupleSubConfig_def, ← Finset.insert_erase hj, Finset.sum_insert (Finset.notMem_erase _ _),
    configCard_add, configCard_diracConfig] at hcard; lia

/-- Tuple representation of the conditional potential: $V(\mathbf n \mid \mathbf y) =
\sum_{S \subseteq K} V(\mathbf n + \mathbf y_S)$. -/
theorem condPotential_tupleConfig {X K : Type*} [Fintype K] (V : Potential X) (n : X →₀ ℕ)
    (ys : K → X) :
    condPotential V n (tupleConfig ys) =
      ∑ S ∈ (Finset.univ : Finset K).powerset, V (n + tupleSubConfig ys S) := by
  rw [condPotential_apply]; exact sum_poissonAntidiag_tupleConfig ys (fun c ↦ V (n + c))

/-- Exponential subset-sum formula for $\kappa(\mathbf x \mid \mathbf b)$ on a finite tuple. -/
theorem condBoltzmann_tupleConfig_eq_expNeg {X J : Type*} [Fintype J] (V : Potential X)
    (xs : J → X) (b : X →₀ ℕ) :
    condBoltzmann V (tupleConfig xs) b =
      expNeg (∑ S ∈ (Finset.univ : Finset J).powerset.filter Finset.Nonempty,
        condPotential V (tupleSubConfig xs S) b) := by
  classical
  rw [condBoltzmann_apply]; congr 1
  let g : (X →₀ ℕ) → WithTop ℂ := fun k ↦ if k = 0 then 0 else condPotential V k b
  have h1 : ∑ kl ∈ @Finset.filter _ (fun p : (X →₀ ℕ) × (X →₀ ℕ) ↦ p.1 ≠ 0)
        (Classical.decPred _) (poissonAntidiag (tupleConfig xs)),
        multiChoose (tupleConfig xs) kl.1 • condPotential V kl.1 b =
      ∑ kl ∈ poissonAntidiag (tupleConfig xs), multiChoose (tupleConfig xs) kl.1 • g kl.1 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun kl _ ↦ ?_
    by_cases hk : kl.1 = 0 <;> simp [g, hk]
  rw [h1, sum_poissonAntidiag_tupleConfig, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S.Nonempty
  · simp [g, hS, (tupleSubConfig_eq_zero_iff xs S).not.mpr hS.ne_empty]
  · simp [g, Finset.not_nonempty_iff_eq_empty.mp hS]

/-- Product representation $\kappa(\mathbf x \mid \mathbf b) = \prod_{\varnothing \ne S \subseteq
J} (1 + f(\mathbf x_S \mid \mathbf b))$ of the conditional Boltzmann factor. -/
theorem condBoltzmann_tupleConfig_eq_prod {X J : Type*} [Fintype J] (V : Potential X)
    (xs : J → X) (b : X →₀ ℕ) :
    condBoltzmann V (tupleConfig xs) b =
      ∏ S ∈ (Finset.univ : Finset J).powerset.filter Finset.Nonempty,
        (1 + condMayerFun V (tupleSubConfig xs S) b) := by
  rw [condBoltzmann_tupleConfig_eq_expNeg, expNeg_sum]
  exact Finset.prod_congr rfl fun _ _ ↦ (one_add_condMayerFun V _ b).symm

/-- Hypergraph expansion $\kappa(\mathbf x \mid \mathbf b) = \sum_{\mathfrak h \in \mathfrak H_J}
\prod_{e \in \mathfrak h} f(\mathbf x_e \mid \mathbf b)$ of the conditional Boltzmann factor. -/
theorem condBoltzmann_tupleConfig_eq_sum_hypergraphs {X J : Type*} [Fintype J] (V : Potential X)
    (xs : J → X) (b : X →₀ ℕ) :
    condBoltzmann V (tupleConfig xs) b =
      ∑ h ∈ hypergraphs J, ∏ e ∈ h, condMayerFun V (tupleSubConfig xs e) b := by
  rw [condBoltzmann_tupleConfig_eq_prod, Finset.prod_one_add,
    show ((Finset.univ : Finset J).powerset.filter Finset.Nonempty).powerset = hypergraphs J by
      ext h; simp [mem_hypergraphs, Finset.subset_iff]]

/-- Conditional-hypergraph expansion $\kappa(\mathbf x \mid \mathbf y) = \sum_{\mathfrak h \in
\mathfrak H_{J \mid K}} \prod_{e \in \mathfrak h} f(\mathbf x_{e \cap J} + \mathbf y_{e \cap K})$
for two finite tuples $\mathbf x \in \mathbb X^J$ and $\mathbf y \in \mathbb X^K$. -/
theorem condBoltzmann_tupleConfig_eq_sum_condHypergraphs {X J K : Type*} [Fintype J] [Fintype K]
    (V : Potential X) (xs : J → X) (ys : K → X) :
    condBoltzmann V (tupleConfig xs) (tupleConfig ys) =
      ∑ h ∈ condHypergraphs J K, ∏ e ∈ h, mayerFun V (tupleSubConfig (Sum.elim xs ys) e) := by
  classical
  rw [condBoltzmann_tupleConfig_eq_expNeg]
  let edges : Finset (Finset (J ⊕ K)) :=
    @Finset.filter _ (fun e : Finset (J ⊕ K) ↦ ∃ j : J, Sum.inl j ∈ e) (Classical.decPred _)
      (Finset.univ : Finset (J ⊕ K)).powerset
  have hsum_edges : ∑ S ∈ (Finset.univ : Finset J).powerset.filter Finset.Nonempty,
        condPotential V (tupleSubConfig xs S) (tupleConfig ys) =
      ∑ e ∈ edges, V (tupleSubConfig (Sum.elim xs ys) e) := by
    simp_rw [condPotential_tupleConfig]; rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ p.1.disjSum p.2) ?_ ?_ ?_ ?_
    · intro ⟨S, T⟩ hp
      rcases Finset.mem_filter.mp (Finset.mem_product.mp hp).1 with ⟨_, j, hj⟩
      simp only [edges, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      exact ⟨j, Finset.mem_disjSum.mpr (Or.inl ⟨j, hj, rfl⟩)⟩
    · intro ⟨S₁, T₁⟩ _ ⟨S₂, T₂⟩ _ heq
      have hL := congrArg Finset.toLeft heq; have hR := congrArg Finset.toRight heq
      simp only [Finset.toLeft_disjSum, Finset.toRight_disjSum] at hL hR; exact Prod.ext hL hR
    · intro e he
      simp only [edges, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and] at he
      rcases he with ⟨j, hj⟩
      refine ⟨(e.toLeft, e.toRight), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ⟨j, Finset.mem_toLeft.mpr hj⟩⟩,
        Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, Finset.toLeft_disjSum_toRight⟩
    · intro ⟨S, T⟩ _; congr 1
      rw [tupleSubConfig_def, tupleSubConfig_def, tupleSubConfig_def]
      have helim : (fun j : J ⊕ K ↦ diracConfig (Sum.elim xs ys j)) =
          Sum.elim (fun a ↦ diracConfig (xs a)) (fun b ↦ diracConfig (ys b)) := by
        ext (_ | _) <;> rfl
      rw [helim, Finset.sum_sumElim]
  rw [hsum_edges, expNeg_sum,
    show ∏ e ∈ edges, expNeg (V (tupleSubConfig (Sum.elim xs ys) e)) =
      ∏ e ∈ edges, (1 + mayerFun V (tupleSubConfig (Sum.elim xs ys) e)) from
      Finset.prod_congr rfl fun _ _ ↦ (one_add_mayerFun V _).symm,
    Finset.prod_one_add, show edges.powerset = condHypergraphs J K by
      ext h; simp [edges, mem_condHypergraphs, Finset.subset_iff]]

/-- Exponential subset-sum formula $\kappa(\mathbf x) = \exp\big(-\sum_{\varnothing \ne S
\subseteq J} V(\mathbf x_S)\big)$ for the unconditional Boltzmann factor on a finite tuple. -/
theorem boltzmannFactor_tupleConfig_eq_expNeg {X J : Type*} [Fintype J] (V : Potential X)
    (xs : J → X) :
    boltzmannFactor V (tupleConfig xs) =
      expNeg (∑ S ∈ (Finset.univ : Finset J).powerset.filter Finset.Nonempty,
        V (tupleSubConfig xs S)) := by
  rw [boltzmannFactor_def, condBoltzmann_tupleConfig_eq_expNeg]; simp

/-- Product formula $\kappa(\mathbf x) = \prod_{\varnothing \ne S \subseteq J} (1 +
f(\mathbf x_S))$ for the unconditional Boltzmann factor on a finite tuple. -/
theorem boltzmannFactor_tupleConfig_eq_prod {X J : Type*} [Fintype J] (V : Potential X)
    (xs : J → X) :
    boltzmannFactor V (tupleConfig xs) =
      ∏ S ∈ (Finset.univ : Finset J).powerset.filter Finset.Nonempty,
        (1 + mayerFun V (tupleSubConfig xs S)) := by
  rw [boltzmannFactor_def, condBoltzmann_tupleConfig_eq_prod]; simp

/-- Hypergraph expansion $\kappa(\mathbf x) = \sum_{\mathfrak h \in \mathfrak H_J} \prod_{e \in
\mathfrak h} f(\mathbf x_e)$ for the unconditional Boltzmann factor on a finite tuple. -/
theorem boltzmannFactor_tupleConfig_eq_sum_hypergraphs {X J : Type*} [Fintype J] (V : Potential X)
    (xs : J → X) :
    boltzmannFactor V (tupleConfig xs) =
      ∑ h ∈ hypergraphs J, ∏ e ∈ h, mayerFun V (tupleSubConfig xs e) := by
  rw [boltzmannFactor_def, condBoltzmann_tupleConfig_eq_sum_hypergraphs]; simp

/-- Cluster-hypergraph Ursell sum $\varphi(\mathbf x) = \sum_{\mathfrak h \in \mathfrak C_J}
\prod_{e \in \mathfrak h} f(\mathbf x_e)$ evaluated on a finite tuple $\mathbf x \in
\mathbb X^J$. -/
noncomputable def clusterUrsellTuple {X : Type*} (V : Potential X) {J : Type*} [Fintype J]
    (xs : J → X) : ℂ :=
  ∑ h ∈ clusterHypergraphs J, ∏ e ∈ h, mayerFun V (tupleSubConfig xs e)

/-- Explicit sum formula for `clusterUrsellTuple`. -/
theorem clusterUrsellTuple_def {X : Type*} (V : Potential X) {J : Type*} [Fintype J]
    (xs : J → X) : clusterUrsellTuple V xs =
      ∑ h ∈ clusterHypergraphs J, ∏ e ∈ h, mayerFun V (tupleSubConfig xs e) := by
  unfold clusterUrsellTuple; rfl

/-- Partition-cluster identity $\kappa(\mathbf x) = \sum_{\mathfrak p \in \mathfrak P_J}
\prod_{B \in \mathfrak p} \varphi(\mathbf x_B)$ for the tuple Boltzmann factor. -/
theorem boltzmannFactor_tupleConfig_eq_sum_univPartitions {X J : Type*} [Fintype J]
    (V : Potential X) (xs : J → X) :
    boltzmannFactor V (tupleConfig xs) =
      ∑ P ∈ univPartitions J, ∏ B ∈ partitionParts P,
        clusterUrsellTuple V (fun b : B ↦ xs b.1) := by
  rw [boltzmannFactor_tupleConfig_eq_sum_hypergraphs, sum_hypergraphs_prod_eq_sum_univPartitions]
  refine Finset.sum_congr rfl fun P _ ↦ Finset.prod_congr rfl fun B _ ↦ ?_
  rw [clusterUrsellTuple_def]
  refine Finset.sum_congr rfl fun hB _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
  rw [tupleSubConfig_def, Finset.sum_map, Function.Embedding.coeFn_mk, ← tupleSubConfig_def]

/-- Coercing $Y \subseteq \mathbb X$ via `Subtype.val` identifies `tupleConfig` with
`finsetConfig Y`. -/
@[simp]
theorem tupleConfig_subtype_val {X : Type*} (Y : Finset X) :
    tupleConfig (Subtype.val : Y → X) = finsetConfig Y := by
  rw [tupleConfig_def, finsetConfig_def, Finset.sum_coe_sort]

/-- Restricting the inclusion tuple of $Y \subseteq \mathbb X$ to $e \subseteq Y$ yields
`finsetConfig` of the embedded subset in $\mathbb X$. -/
theorem tupleSubConfig_subtype_val {X : Type*} (Y : Finset X) (e : Finset Y) :
    tupleSubConfig (Subtype.val : Y → X) e =
      finsetConfig (e.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [tupleSubConfig_def, finsetConfig_def, Finset.sum_map]; rfl

/-- Canonical embedding $Y \sqcup B \hookrightarrow \mathbb X$ for disjoint finite subsets
$Y, B \subseteq \mathbb X$. -/
def sumElimSubtypeEmb {X : Type*} {Y B : Finset X} (hdisj : Disjoint Y B) : (Y ⊕ B) ↪ X where
  toFun := Sum.elim Subtype.val Subtype.val
  inj' := by
    rintro (y₁ | b₁) (y₂ | b₂) heq <;> simp only [Sum.elim_inl, Sum.elim_inr] at heq
    · exact congrArg Sum.inl (Subtype.ext heq)
    · exact (Finset.disjoint_left.mp hdisj y₁.2 (heq ▸ b₂.2)).elim
    · exact (Finset.disjoint_left.mp hdisj y₂.2 (heq.symm ▸ b₁.2)).elim
    · exact congrArg Sum.inr (Subtype.ext heq)

/-- For disjoint finite subsets $Y, B \subseteq \mathbb X$, `tupleSubConfig` along `Sum.elim`
coincides with `finsetConfig` of the embedded subset in $\mathbb X$. -/
theorem tupleSubConfig_sumElim_subtype_val {X : Type*} {Y B : Finset X} (hdisj : Disjoint Y B)
    (e : Finset (Y ⊕ B)) :
    tupleSubConfig (Sum.elim (Subtype.val : Y → X) (Subtype.val : B → X)) e =
      finsetConfig (e.map (sumElimSubtypeEmb hdisj)) := by
  rw [tupleSubConfig_def, finsetConfig_def, Finset.sum_map]; rfl

/-- Family $\mathfrak S_V = \{\mathfrak h \in \mathfrak H_V \mid \mathrm{span}(\mathfrak h) = V\}$
of spanning hypergraphs on a finite vertex type $V$. -/
noncomputable def spanningHypergraphs (V : Type*) [Fintype V] : Finset (Finset (Finset V)) :=
  @Finset.filter _ (fun h ↦ hypergraphSpan h = Finset.univ) (Classical.decPred _) (hypergraphs V)

/-- Membership in `spanningHypergraphs V`. -/
@[simp]
theorem mem_spanningHypergraphs {V : Type*} [Fintype V] {h : Finset (Finset V)} :
    h ∈ spanningHypergraphs V ↔ (∀ e ∈ h, e.Nonempty) ∧ ∀ v : V, ∃ e ∈ h, v ∈ e := by
  simp [spanningHypergraphs, Finset.ext_iff]

/-- Decomposition of $\mathfrak H_J$ by vertex span $S = \mathrm{span}(\mathfrak h) \subseteq J$
into $\mathfrak S_S$. -/
theorem sum_hypergraphs_eq_sum_spanningHypergraphs {J A : Type*} [Fintype J] [AddCommMonoid A]
    (F : Finset (Finset J) → A) :
    ∑ h ∈ hypergraphs J, F h =
      ∑ S ∈ (Finset.univ : Finset J).powerset, ∑ hS ∈ spanningHypergraphs S,
        F (hS.map ⟨fun e ↦ e.map ⟨Subtype.val, Subtype.val_injective⟩,
          Finset.map_injective _⟩) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := hypergraphSpan)
    (t := (Finset.univ : Finset J).powerset)
    (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))]
  refine Finset.sum_congr rfl fun S _ ↦ ?_; symm
  refine Finset.sum_bij
    (fun hS _ ↦ hS.map ⟨fun e ↦ e.map ⟨Subtype.val, Subtype.val_injective⟩,
      Finset.map_injective _⟩) ?_ (fun _ _ _ _ heq ↦ Finset.map_injective _ heq) ?_
    (fun _ _ ↦ rfl)
  · intro hS hhS; rcases mem_spanningHypergraphs.mp hhS with ⟨hne, hspan⟩
    rw [Finset.mem_filter, mem_hypergraphs]; refine ⟨fun e he ↦ ?_, ?_⟩
    · rcases Finset.mem_map.mp he with ⟨eS, heS, rfl⟩; exact (hne eS heS).map
    · ext j; rw [mem_hypergraphSpan]; constructor
      · rintro ⟨e, he, hje⟩; rcases Finset.mem_map.mp he with ⟨eS, _, rfl⟩
        rcases Finset.mem_map.mp hje with ⟨x, _, rfl⟩; exact x.2
      · intro hjS; rcases hspan ⟨j, hjS⟩ with ⟨eS, heS, hjeS⟩
        exact ⟨eS.map ⟨Subtype.val, Subtype.val_injective⟩,
          Finset.mem_map.mpr ⟨eS, heS, rfl⟩, Finset.mem_map.mpr ⟨⟨j, hjS⟩, hjeS, rfl⟩⟩
  · intro h hh; rcases Finset.mem_filter.mp hh with ⟨hhH, rfl⟩
    have hesub : ∀ e ∈ h, e ⊆ hypergraphSpan h := fun e he j hj ↦ mem_hypergraphSpan.mpr ⟨e, he, hj⟩
    refine ⟨h.image (pullSubtypeEdge (hypergraphSpan h)), ?_, ?_⟩
    · rw [mem_spanningHypergraphs]; refine ⟨fun eS heS ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
      · rcases Finset.mem_image.mp heS with ⟨e, heh, rfl⟩
        rcases (mem_hypergraphs.mp hhH) e heh with ⟨j, hj⟩
        exact ⟨⟨j, hesub e heh hj⟩, mem_pullSubtypeEdge.mpr hj⟩
      · rcases mem_hypergraphSpan.mp hj with ⟨e, heh, hje⟩
        exact ⟨pullSubtypeEdge (hypergraphSpan h) e, Finset.mem_image_of_mem _ heh,
          mem_pullSubtypeEdge.mpr hje⟩
    · ext e; simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk]
      refine ⟨?_, fun heh ↦ ⟨pullSubtypeEdge (hypergraphSpan h) e, ⟨e, heh, rfl⟩,
        map_pullSubtypeEdge (hesub e heh)⟩⟩
      rintro ⟨_, ⟨e', he'h, rfl⟩, rfl⟩; rwa [map_pullSubtypeEdge (hesub e' he'h)]

/-- Multiplicative edge-weight form of the spanning-hypergraph decomposition on $J$. -/
theorem sum_hypergraphs_prod_eq_sum_spanningHypergraphs {J R : Type*} [Fintype J]
    [CommSemiring R] (w : Finset J → R) :
    ∑ h ∈ hypergraphs J, ∏ e ∈ h, w e =
      ∑ S ∈ (Finset.univ : Finset J).powerset, ∑ hS ∈ spanningHypergraphs S,
        ∏ e ∈ hS, w (e.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [sum_hypergraphs_eq_sum_spanningHypergraphs]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_map]; rfl

/-- Left-hand spanned vertex subset $\{j \in J \mid \mathrm{inl}\,j \in
\mathrm{span}(\mathfrak h)\}$ of a conditional hypergraph on $J \sqcup K$. -/
noncomputable def condLeftSpan {J K : Type*} [Fintype J]
    (h : Finset (Finset (J ⊕ K))) : Finset J :=
  @Finset.filter J (fun j ↦ Sum.inl j ∈ hypergraphSpan h) (Classical.decPred _) Finset.univ

/-- Membership in `condLeftSpan h`. -/
@[simp]
theorem mem_condLeftSpan {J K : Type*} [Fintype J] {h : Finset (Finset (J ⊕ K))} {j : J} :
    j ∈ condLeftSpan h ↔ Sum.inl j ∈ hypergraphSpan h := by simp [condLeftSpan]

/-- Decomposition of $\mathfrak H_{J \mid K}$ by left vertex span $S \subseteq J$ into
$\mathfrak S_{S \mid K}$. -/
theorem sum_condHypergraphs_eq_sum_condSpanningHypergraphs {J K A : Type*} [Fintype J]
    [Fintype K] [AddCommMonoid A] (F : Finset (Finset (J ⊕ K)) → A) :
    ∑ h ∈ condHypergraphs J K, F h =
      ∑ S ∈ (Finset.univ : Finset J).powerset, ∑ hS ∈ condSpanningHypergraphs S K,
        F (hS.map ⟨fun e ↦ e.map ⟨Sum.map Subtype.val id,
          Subtype.val_injective.sumMap Function.injective_id⟩, Finset.map_injective _⟩) := by
  classical
  let emb (S : Finset J) : (S ⊕ K) ↪ (J ⊕ K) :=
    ⟨Sum.map Subtype.val id, Subtype.val_injective.sumMap Function.injective_id⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := condLeftSpan)
    (t := (Finset.univ : Finset J).powerset)
    (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))]
  refine Finset.sum_congr rfl fun S _ ↦ ?_; symm
  refine Finset.sum_bij
    (fun hS _ ↦ hS.map ⟨fun e ↦ e.map (emb S), Finset.map_injective _⟩) ?_
    (fun _ _ _ _ heq ↦ Finset.map_injective _ heq) ?_ (fun _ _ ↦ rfl)
  · intro hS hhS; rcases mem_condSpanningHypergraphs.mp hhS with ⟨hne, hspan⟩
    rw [Finset.mem_filter, mem_condHypergraphs]; refine ⟨fun e he ↦ ?_, ?_⟩
    · rcases Finset.mem_map.mp he with ⟨eS, heS, rfl⟩
      rcases hne eS heS with ⟨s, hs⟩; exact ⟨s.1, Finset.mem_map.mpr ⟨Sum.inl s, hs, rfl⟩⟩
    · ext j; rw [mem_condLeftSpan, mem_hypergraphSpan]; constructor
      · rintro ⟨e, he, hje⟩; rcases Finset.mem_map.mp he with ⟨eS, _, rfl⟩
        rcases Finset.mem_map.mp hje with ⟨s | k, _, hxeq⟩
        · simp only [emb, Function.Embedding.coeFn_mk, Sum.map_inl, Sum.inl.injEq] at hxeq
          exact hxeq ▸ s.2
        · simp [emb] at hxeq
      · intro hjS; rcases hspan ⟨j, hjS⟩ with ⟨eS, heS, hjeS⟩
        exact ⟨eS.map (emb S), Finset.mem_map.mpr ⟨eS, heS, rfl⟩,
          Finset.mem_map.mpr ⟨Sum.inl ⟨j, hjS⟩, hjeS, rfl⟩⟩
  · intro h hh; rcases Finset.mem_filter.mp hh with ⟨hhH, rfl⟩
    let pull (e : Finset (J ⊕ K)) : Finset (condLeftSpan h ⊕ K) :=
      Finset.univ.filter fun y ↦ emb (condLeftSpan h) y ∈ e
    have hmap_pull : ∀ e ∈ h, (pull e).map (emb (condLeftSpan h)) = e := fun e heh ↦ by
      ext x; simp only [pull, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hy, hyeq⟩ ↦ hyeq ▸ hy, fun hxe ↦ ?_⟩
      cases x with
      | inl j =>
        exact ⟨Sum.inl ⟨j, mem_condLeftSpan.mpr (mem_hypergraphSpan.mpr ⟨e, heh, hxe⟩)⟩, hxe, rfl⟩
      | inr k => exact ⟨Sum.inr k, hxe, rfl⟩
    refine ⟨h.image pull, ?_, ?_⟩
    · rw [mem_condSpanningHypergraphs]; refine ⟨fun eS heS ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
      · rcases Finset.mem_image.mp heS with ⟨e, heh, rfl⟩
        rcases (mem_condHypergraphs.mp hhH) e heh with ⟨j, hje⟩
        exact ⟨⟨j, mem_condLeftSpan.mpr (mem_hypergraphSpan.mpr ⟨e, heh, hje⟩)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hje⟩⟩
      · rcases mem_hypergraphSpan.mp (mem_condLeftSpan.mp hj) with ⟨e, heh, hje⟩
        exact ⟨pull e, Finset.mem_image_of_mem _ heh,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hje⟩⟩
    · ext e; simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk]
      refine ⟨?_, fun heh ↦ ⟨pull e, ⟨e, heh, rfl⟩, hmap_pull e heh⟩⟩
      rintro ⟨_, ⟨e', he'h, rfl⟩, rfl⟩; rwa [hmap_pull e' he'h]

/-- Multiplicative edge-weight form of the conditional spanning-hypergraph decomposition. -/
theorem sum_condHypergraphs_prod_eq_sum_condSpanningHypergraphs {J K R : Type*} [Fintype J]
    [Fintype K] [CommSemiring R] (w : Finset (J ⊕ K) → R) :
    ∑ h ∈ condHypergraphs J K, ∏ e ∈ h, w e =
      ∑ S ∈ (Finset.univ : Finset J).powerset, ∑ hS ∈ condSpanningHypergraphs S K,
        ∏ e ∈ hS, w (e.map ⟨Sum.map Subtype.val id,
          Subtype.val_injective.sumMap Function.injective_id⟩) := by
  rw [sum_condHypergraphs_eq_sum_condSpanningHypergraphs]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_map]; rfl

/-! ### 3. Spanning-Hypergraph Partition Scheme -/

/-- Set $\{u \in U \mid \mathrm{inl}\,u \in e \land \mathrm{inl}\,u \notin
\mathrm{span}(\mathfrak h_{\prec e})\}$ of $U$-vertices first covered by edge $e$. -/
noncomputable def incrementalSpan {U V : Type*} [Fintype U]
    (r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop)
    (h : Finset (Finset (U ⊕ V))) (e : Finset (U ⊕ V)) : Finset U :=
  @Finset.filter U (fun u ↦ Sum.inl u ∈ e ∧ ∀ e' ∈ h, r e' e → Sum.inl u ∉ e')
    (Classical.decPred _) Finset.univ

/-- Membership in `incrementalSpan r h e`. -/
@[simp]
theorem mem_incrementalSpan {U V : Type*} [Fintype U]
    {r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop}
    {h : Finset (Finset (U ⊕ V))} {e : Finset (U ⊕ V)} {u : U} :
    u ∈ incrementalSpan r h e ↔ Sum.inl u ∈ e ∧ ∀ e' ∈ h, r e' e → Sum.inl u ∉ e' := by
  simp [incrementalSpan]

/-- Every vertex in `incrementalSpan r h e` lies in the $U$-part of $e$. -/
theorem sum_inl_mem_of_mem_incrementalSpan {U V : Type*} [Fintype U]
    {r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop}
    {h : Finset (Finset (U ⊕ V))} {e : Finset (U ⊕ V)} {u : U}
    (hu : u ∈ incrementalSpan r h e) : Sum.inl u ∈ e := (mem_incrementalSpan.mp hu).1

/-- Minimal spanning sub-hypergraph $\mathfrak m(\mathfrak h) = \{e \in \mathfrak h \mid e \cap U
\not\subseteq \mathrm{span}(\mathfrak h_{\prec e})\}$. -/
noncomputable def minSpanningHypergraph {U V : Type*} [Fintype U]
    (r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop)
    (h : Finset (Finset (U ⊕ V))) : Finset (Finset (U ⊕ V)) :=
  @Finset.filter _ (fun e ↦ (incrementalSpan r h e).Nonempty) (Classical.decPred _) h

/-- Membership in `minSpanningHypergraph r h`. -/
@[simp]
theorem mem_minSpanningHypergraph {U V : Type*} [Fintype U]
    {r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop}
    {h : Finset (Finset (U ⊕ V))} {e : Finset (U ⊕ V)} :
    e ∈ minSpanningHypergraph r h ↔ e ∈ h ∧ (incrementalSpan r h e).Nonempty := by
  simp [minSpanningHypergraph]

/-- `minSpanningHypergraph r h` is a sub-hypergraph of `h`. -/
theorem minSpanningHypergraph_subset {U V : Type*} [Fintype U]
    (r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop) (h : Finset (Finset (U ⊕ V))) :
    minSpanningHypergraph r h ⊆ h := fun _ he ↦ (mem_minSpanningHypergraph.mp he).1

/-- Maximal spanning super-hypergraph $\mathfrak M(\mathfrak h) = \mathfrak h \cup \{e \subseteq
U \sqcup V \mid \varnothing \ne e \cap U \subseteq \mathrm{span}(\mathfrak h_{\prec e})\}$. -/
noncomputable def maxSpanningHypergraph {U V : Type*} [Fintype U] [Fintype V]
    (r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop)
    (h : Finset (Finset (U ⊕ V))) : Finset (Finset (U ⊕ V)) :=
  @Finset.filter _
    (fun e : Finset (U ⊕ V) ↦ e ∈ h ∨
      ((∃ u : U, Sum.inl u ∈ e) ∧ ∀ u : U, Sum.inl u ∈ e → ∃ e' ∈ h, r e' e ∧ Sum.inl u ∈ e'))
    (Classical.decPred _) (Finset.univ : Finset (U ⊕ V)).powerset

/-- Membership in `maxSpanningHypergraph r h`. -/
@[simp]
theorem mem_maxSpanningHypergraph {U V : Type*} [Fintype U] [Fintype V]
    {r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop}
    {h : Finset (Finset (U ⊕ V))} {e : Finset (U ⊕ V)} :
    e ∈ maxSpanningHypergraph r h ↔ e ∈ h ∨
      ((∃ u : U, Sum.inl u ∈ e) ∧ ∀ u : U, Sum.inl u ∈ e → ∃ e' ∈ h, r e' e ∧ Sum.inl u ∈ e') := by
  simp [maxSpanningHypergraph]

/-- `h` is contained in `maxSpanningHypergraph r h`. -/
theorem subset_maxSpanningHypergraph {U V : Type*} [Fintype U] [Fintype V]
    (r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop) (h : Finset (Finset (U ⊕ V))) :
    h ⊆ maxSpanningHypergraph r h := fun _ he ↦ mem_maxSpanningHypergraph.mpr (Or.inl he)

/-- Image $\mathfrak m(\mathfrak S_{U \mid V})$ of `condSpanningHypergraphs U V` under
`minSpanningHypergraph r`. -/
noncomputable def minSpanningImage (U V : Type*) [Fintype U] [Fintype V]
    (r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop) : Finset (Finset (Finset (U ⊕ V))) :=
  @Finset.image _ _ (Classical.decEq _) (minSpanningHypergraph r) (condSpanningHypergraphs U V)

/-- Redundant spanning edges $\mathfrak M(\mathfrak h) \setminus \mathfrak h$ above
$\mathfrak h$. -/
noncomputable def redundantSpanningEdges {U V : Type*} [Fintype U] [Fintype V]
    (r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop)
    (h : Finset (Finset (U ⊕ V))) : Finset (Finset (U ⊕ V)) :=
  @Finset.filter _ (· ∉ h) (Classical.decPred _) (maxSpanningHypergraph r h)

/-- Membership in `redundantSpanningEdges r h`. -/
@[simp]
theorem mem_redundantSpanningEdges {U V : Type*} [Fintype U] [Fintype V]
    {r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop}
    {h : Finset (Finset (U ⊕ V))} {e : Finset (U ⊕ V)} :
    e ∈ redundantSpanningEdges r h ↔ e ∈ maxSpanningHypergraph r h ∧ e ∉ h := by
  simp [redundantSpanningEdges]

private lemma exists_min_covering_edge {U V : Type*} [Fintype U]
    (r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop) [IsWellOrder (Finset (U ⊕ V)) r]
    {h : Finset (Finset (U ⊕ V))} {u : U} {e₁ : Finset (U ⊕ V)}
    (he₁ : e₁ ∈ h) (hu₁ : Sum.inl u ∈ e₁) :
    ∃ e₀ ∈ minSpanningHypergraph r h,
      u ∈ incrementalSpan r h e₀ ∧ (e₀ = e₁ ∨ r e₀ e₁) := by
  let S : Set (Finset (U ⊕ V)) := {e | e ∈ h ∧ Sum.inl u ∈ e}
  have hS : S.Nonempty := ⟨e₁, he₁, hu₁⟩
  let e₀ := (IsWellOrder.wf (r := r)).min S hS
  have he₀S : e₀ ∈ S := (IsWellOrder.wf (r := r)).min_mem S hS
  have hmin : ∀ e' ∈ h, r e' e₀ → Sum.inl u ∉ e' := fun e' he' hlt hu' ↦
    (IsWellOrder.wf (r := r)).not_lt_min S (show e' ∈ S from ⟨he', hu'⟩) hlt
  have hu_inc : u ∈ incrementalSpan r h e₀ := mem_incrementalSpan.mpr ⟨he₀S.2, hmin⟩
  have he₀_min : e₀ ∈ minSpanningHypergraph r h :=
    mem_minSpanningHypergraph.mpr ⟨he₀S.1, ⟨u, hu_inc⟩⟩
  have hnotlt : ¬ r e₁ e₀ :=
    (IsWellOrder.wf (r := r)).not_lt_min S (show e₁ ∈ S from ⟨he₁, hu₁⟩)
  rcases trichotomous_of r e₀ e₁ with hlt | heq | hgt
  · exact ⟨e₀, he₀_min, hu_inc, Or.inr hlt⟩
  · exact ⟨e₀, he₀_min, hu_inc, Or.inl heq⟩
  · exact (hnotlt hgt).elim

private lemma prefix_cover_minSpanningHypergraph_iff {U V : Type*} [Fintype U]
    (r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop) [IsWellOrder (Finset (U ⊕ V)) r]
    (h : Finset (Finset (U ⊕ V))) (e : Finset (U ⊕ V)) (u : U) :
    (∃ e' ∈ minSpanningHypergraph r h, r e' e ∧ Sum.inl u ∈ e') ↔
      (∃ e' ∈ h, r e' e ∧ Sum.inl u ∈ e') := by
  refine ⟨fun ⟨e', he', hr', hu⟩ ↦ ⟨e', minSpanningHypergraph_subset r h he', hr', hu⟩, ?_⟩
  rintro ⟨e₁, he₁, hr₁, hu₁⟩
  rcases exists_min_covering_edge r he₁ hu₁ with ⟨e₀, he₀, hu₀, heq | hlt⟩
  · exact ⟨e₀, he₀, heq ▸ hr₁, sum_inl_mem_of_mem_incrementalSpan hu₀⟩
  · exact ⟨e₀, he₀, _root_.trans hlt hr₁, sum_inl_mem_of_mem_incrementalSpan hu₀⟩

/-- `incrementalSpan` is unchanged upon replacing $\mathfrak h$ by $\mathfrak m(\mathfrak h)$. -/
theorem incrementalSpan_minSpanningHypergraph {U V : Type*} [Fintype U]
    (r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop) [IsWellOrder (Finset (U ⊕ V)) r]
    (h : Finset (Finset (U ⊕ V))) (e : Finset (U ⊕ V)) :
    incrementalSpan r (minSpanningHypergraph r h) e = incrementalSpan r h e := by
  ext u; simp only [mem_incrementalSpan]; refine and_congr_right fun _ ↦ ?_
  simpa only [not_exists, not_and] using (prefix_cover_minSpanningHypergraph_iff r h e u).not

/-- Idempotence $\mathfrak m(\mathfrak m(\mathfrak h)) = \mathfrak m(\mathfrak h)$ under a
well-order on edges. -/
@[simp]
theorem minSpanningHypergraph_idem {U V : Type*} [Fintype U]
    (r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop) [IsWellOrder (Finset (U ⊕ V)) r]
    (h : Finset (Finset (U ⊕ V))) :
    minSpanningHypergraph r (minSpanningHypergraph r h) = minSpanningHypergraph r h := by
  ext e; simp [incrementalSpan_minSpanningHypergraph]

/-- `minSpanningHypergraph r` maps `condSpanningHypergraphs U V` into itself. -/
theorem minSpanningHypergraph_mem_condSpanningHypergraphs {U V : Type*} [Fintype U] [Fintype V]
    (r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop) [IsWellOrder (Finset (U ⊕ V)) r]
    {h : Finset (Finset (U ⊕ V))} (hh : h ∈ condSpanningHypergraphs U V) :
    minSpanningHypergraph r h ∈ condSpanningHypergraphs U V := by
  rcases mem_condSpanningHypergraphs.mp hh with ⟨hne, hspan⟩
  refine mem_condSpanningHypergraphs.mpr ⟨fun e he ↦ hne e (minSpanningHypergraph_subset r h he),
    fun u ↦ ?_⟩
  rcases hspan u with ⟨e₁, he₁, hu₁⟩
  rcases exists_min_covering_edge r he₁ hu₁ with ⟨e₀, he₀, hu₀, _⟩
  exact ⟨e₀, he₀, sum_inl_mem_of_mem_incrementalSpan hu₀⟩

/-- `maxSpanningHypergraph r` maps `condSpanningHypergraphs U V` into itself. -/
theorem maxSpanningHypergraph_mem_condSpanningHypergraphs {U V : Type*} [Fintype U] [Fintype V]
    (r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop)
    {h : Finset (Finset (U ⊕ V))} (hh : h ∈ condSpanningHypergraphs U V) :
    maxSpanningHypergraph r h ∈ condSpanningHypergraphs U V := by
  rcases mem_condSpanningHypergraphs.mp hh with ⟨hne, hspan⟩
  refine mem_condSpanningHypergraphs.mpr ⟨fun e he ↦ ?_, fun u ↦ ?_⟩
  · exact (mem_maxSpanningHypergraph.mp he).elim (hne e) And.left
  · rcases hspan u with ⟨e, he, hu⟩; exact ⟨e, subset_maxSpanningHypergraph r h he, hu⟩

/-- Characterization of $\mathfrak m(\mathfrak S_{U \mid V})$: $\mathfrak h \in
\mathfrak m(\mathfrak S_{U \mid V})$ iff every edge has non-empty incremental span. -/
theorem mem_minSpanningImage_iff {U V : Type*} [Fintype U] [Fintype V]
    (r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop) [IsWellOrder (Finset (U ⊕ V)) r]
    {h : Finset (Finset (U ⊕ V))} :
    h ∈ minSpanningImage U V r ↔
      h ∈ condSpanningHypergraphs U V ∧ ∀ e ∈ h, (incrementalSpan r h e).Nonempty := by
  unfold minSpanningImage; rw [@Finset.mem_image _ _ (Classical.decEq _)]; constructor
  · rintro ⟨h₀, hh₀, rfl⟩
    refine ⟨minSpanningHypergraph_mem_condSpanningHypergraphs r hh₀, fun e he ↦ ?_⟩
    rw [incrementalSpan_minSpanningHypergraph]; exact (mem_minSpanningHypergraph.mp he).2
  · rintro ⟨hh, hall⟩; refine ⟨h, hh, ?_⟩
    ext e; simp only [mem_minSpanningHypergraph, and_iff_left_iff_imp]; exact hall e

/-- Every edge of a hypergraph in `minSpanningImage U V r` has non-empty incremental span. -/
theorem incrementalSpan_nonempty_of_mem {U V : Type*} [Fintype U] [Fintype V]
    {r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop} [IsWellOrder (Finset (U ⊕ V)) r]
    {h : Finset (Finset (U ⊕ V))} (hh : h ∈ minSpanningImage U V r)
    {e : Finset (U ⊕ V)} (he : e ∈ h) :
    (incrementalSpan r h e).Nonempty := (mem_minSpanningImage_iff r |>.mp hh).2 e he

/-- Interval characterization of fibers of $\mathfrak m$: for $\mathfrak h \in
\mathfrak m(\mathfrak S_{U \mid V})$ and $\mathfrak h' \in \mathfrak S_{U \mid V}$, we have
$\mathfrak m(\mathfrak h') = \mathfrak h$ iff $\mathfrak h \subseteq \mathfrak h' \subseteq
\mathfrak M(\mathfrak h)$. -/
theorem minSpanningHypergraph_eq_iff {U V : Type*} [Fintype U] [Fintype V]
    (r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop) [IsWellOrder (Finset (U ⊕ V)) r]
    {h h' : Finset (Finset (U ⊕ V))} (hh : h ∈ minSpanningImage U V r)
    (hh' : h' ∈ condSpanningHypergraphs U V) :
    minSpanningHypergraph r h' = h ↔ h ⊆ h' ∧ h' ⊆ maxSpanningHypergraph r h := by
  rcases (mem_minSpanningImage_iff r).mp hh with ⟨_, hall⟩
  rcases mem_condSpanningHypergraphs.mp hh' with ⟨hne', _⟩; constructor
  · rintro rfl; refine ⟨minSpanningHypergraph_subset r h', fun e he ↦ ?_⟩
    rw [mem_maxSpanningHypergraph]
    by_cases he_min : e ∈ minSpanningHypergraph r h'
    · exact Or.inl he_min
    · right; refine ⟨hne' e he, fun u hu ↦ ?_⟩
      have hnot_inc : u ∉ incrementalSpan r h' e := fun hinc ↦
        he_min (mem_minSpanningHypergraph.mpr ⟨he, ⟨u, hinc⟩⟩)
      rw [mem_incrementalSpan, not_and, not_forall] at hnot_inc
      rcases hnot_inc hu with ⟨e₁, h₁⟩; push Not at h₁
      exact (prefix_cover_minSpanningHypergraph_iff r h' e u).mpr ⟨e₁, h₁.1, h₁.2.1, h₁.2.2⟩
  · rintro ⟨hsub₁, hsub₂⟩
    have hpref : ∀ (e : Finset (U ⊕ V)) (u : U),
        (∃ e' ∈ h', r e' e ∧ Sum.inl u ∈ e') ↔ (∃ e' ∈ h, r e' e ∧ Sum.inl u ∈ e') := fun e u ↦ by
      refine ⟨?_, fun ⟨e', he', hr', hu⟩ ↦ ⟨e', hsub₁ he', hr', hu⟩⟩
      rintro ⟨e₁, he₁, hr₁, hu₁⟩
      rcases exists_min_covering_edge r he₁ hu₁ with ⟨e₀, he₀, hu₀, hord⟩
      have hr₀ : r e₀ e := hord.elim (· ▸ hr₁) (fun hlt ↦ _root_.trans hlt hr₁)
      rcases mem_maxSpanningHypergraph.mp (hsub₂ (minSpanningHypergraph_subset r h' he₀))
        with he₀h | ⟨_, hcov⟩
      · exact ⟨e₀, he₀h, hr₀, sum_inl_mem_of_mem_incrementalSpan hu₀⟩
      · rcases hcov u (sum_inl_mem_of_mem_incrementalSpan hu₀) with ⟨e'', he''h, hr'', hu''⟩
        exact ((mem_incrementalSpan.mp hu₀).2 e'' (hsub₁ he''h) hr'' hu'').elim
    have hinc_eq : ∀ e : Finset (U ⊕ V), incrementalSpan r h' e = incrementalSpan r h e := by
      intro e; ext u; simp only [mem_incrementalSpan]; refine and_congr_right fun _ ↦ ?_
      simpa only [not_exists, not_and] using (hpref e u).not
    ext e; rw [mem_minSpanningHypergraph, hinc_eq]
    refine ⟨fun ⟨heh', hne_inc⟩ ↦ ?_, fun heh ↦ ⟨hsub₁ heh, hall e heh⟩⟩
    rcases mem_maxSpanningHypergraph.mp (hsub₂ heh') with heh | ⟨_, hcov⟩
    · exact heh
    · rcases hne_inc with ⟨u, hu⟩
      rcases mem_incrementalSpan.mp hu with ⟨hue, hnone⟩
      rcases hcov u hue with ⟨e', he'h, hr', hu'⟩; exact (hnone e' he'h hr' hu').elim

/-- Partition scheme for conditional spanning hypergraphs: for finite types $U$ and $V$, there
exist maps $\mathfrak m : \mathfrak S_{U \mid V} \to \mathfrak S_{U \mid V}$ and $\mathfrak M :
\mathfrak m(\mathfrak S_{U \mid V}) \to \mathfrak S_{U \mid V}$ whose fibers coincide with the
intervals $\{\mathfrak h' \in \mathfrak S_{U \mid V} \mid \mathfrak h \subseteq \mathfrak h'
\subseteq \mathfrak M(\mathfrak h)\}$, partitioning $\mathfrak S_{U \mid V}$ into pairwise
disjoint intervals. -/
theorem exists_spanningHypergraph_partition_scheme (U V : Type*) [Fintype U] [Fintype V] :
    ∃ (m : condSpanningHypergraphs U V → condSpanningHypergraphs U V)
      (M : Set.range m → condSpanningHypergraphs U V),
      (∀ h : Set.range m,
        {h' : condSpanningHypergraphs U V | m h' = h.1} =
          {h' : condSpanningHypergraphs U V | h.1.1 ⊆ h'.1 ∧ h'.1 ⊆ (M h).1}) ∧
      Set.PairwiseDisjoint (Set.univ : Set (Set.range m))
        (fun h ↦ {h' : condSpanningHypergraphs U V | h.1.1 ⊆ h'.1 ∧ h'.1 ⊆ (M h).1}) ∧
      (⋃ h : Set.range m,
        {h' : condSpanningHypergraphs U V | h.1.1 ⊆ h'.1 ∧ h'.1 ⊆ (M h).1}) = Set.univ := by
  let r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop := WellOrderingRel
  let m : condSpanningHypergraphs U V → condSpanningHypergraphs U V :=
    fun h ↦ ⟨minSpanningHypergraph r h.1, minSpanningHypergraph_mem_condSpanningHypergraphs r h.2⟩
  let M : Set.range m → condSpanningHypergraphs U V := fun h ↦
    ⟨maxSpanningHypergraph r h.1.1, maxSpanningHypergraph_mem_condSpanningHypergraphs r h.1.2⟩
  have hfib : ∀ h : Set.range m,
      {h' : condSpanningHypergraphs U V | m h' = h.1} =
        {h' : condSpanningHypergraphs U V | h.1.1 ⊆ h'.1 ∧ h'.1 ⊆ (M h).1} := fun h ↦ by
    rcases h.2 with ⟨h₀, hh₀⟩
    have hh_im : h.1.1 ∈ minSpanningImage U V r := by
      unfold minSpanningImage; rw [@Finset.mem_image _ _ (Classical.decEq _)]
      exact ⟨h₀.1, h₀.2, congrArg Subtype.val hh₀⟩
    ext h'; change m h' = h.1 ↔ h.1.1 ⊆ h'.1 ∧ h'.1 ⊆ (M h).1
    rw [Subtype.ext_iff]; exact minSpanningHypergraph_eq_iff r hh_im h'.2
  refine ⟨m, M, hfib, ?_, ?_⟩
  · intro h₁ _ h₂ _ hne; simp only [Function.onFun]; rw [← hfib h₁, ← hfib h₂, Set.disjoint_left]
    intro h' hh₁ hh₂; exact hne (Subtype.ext (hh₁.symm.trans hh₂))
  · ext h'; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let hm : Set.range m := ⟨m h', ⟨h', rfl⟩⟩; refine ⟨hm, ?_⟩; rw [← hfib hm]; rfl

/-- As $e$ ranges over $\mathfrak h$, the sets `incrementalSpan r h e` are pairwise disjoint. -/
theorem pairwiseDisjoint_incrementalSpan {U V : Type*} [Fintype U]
    (r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop) [IsWellOrder (Finset (U ⊕ V)) r]
    (h : Finset (Finset (U ⊕ V))) :
    (h : Set (Finset (U ⊕ V))).PairwiseDisjoint (incrementalSpan r h) := by
  intro e₁ he₁ e₂ he₂ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]; intro u hu₁ hu₂
  rcases mem_incrementalSpan.mp hu₁ with ⟨hue₁, hnone₁⟩
  rcases mem_incrementalSpan.mp hu₂ with ⟨hue₂, hnone₂⟩
  rcases trichotomous_of r e₁ e₂ with hlt | heq | hgt
  · exact hnone₂ e₁ he₁ hlt hue₁
  · exact hne heq
  · exact hnone₁ e₂ he₂ hgt hue₂

/-- For $\mathfrak h \in \mathfrak S_{U \mid V}$, the sets `incrementalSpan r h e` ($e \in
\mathfrak h$) cover all of $U$. -/
theorem iUnion_incrementalSpan {U V : Type*} [Fintype U] [Fintype V]
    (r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop) [IsWellOrder (Finset (U ⊕ V)) r]
    {h : Finset (Finset (U ⊕ V))} (hh : h ∈ condSpanningHypergraphs U V) :
    (⋃ e ∈ h, (incrementalSpan r h e : Set U)) = Set.univ := by
  ext u; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
  rcases (mem_condSpanningHypergraphs.mp hh).2 u with ⟨e₁, he₁, hu₁⟩
  rcases exists_min_covering_edge r he₁ hu₁ with ⟨e₀, he₀, hu₀, _⟩
  exact ⟨e₀, minSpanningHypergraph_subset r h he₀, hu₀⟩

/-- Product over $U$ factors over $e \in \mathfrak h$ along `incrementalSpan r h e` for every
$\mathfrak h \in \mathfrak S_{U \mid V}$. -/
theorem prod_univ_eq_prod_incrementalSpan {U V M : Type*} [Fintype U] [Fintype V] [CommMonoid M]
    (r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop) [IsWellOrder (Finset (U ⊕ V)) r]
    {h : Finset (Finset (U ⊕ V))} (hh : h ∈ condSpanningHypergraphs U V) (α : U → M) :
    ∏ u : U, α u = ∏ e ∈ h, ∏ u ∈ incrementalSpan r h e, α u := by
  classical
  have hbi : h.biUnion (incrementalSpan r h) = Finset.univ := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    rcases (mem_condSpanningHypergraphs.mp hh).2 u with ⟨e₁, he₁, hu₁⟩
    rcases exists_min_covering_edge r he₁ hu₁ with ⟨e₀, he₀, hu₀, _⟩
    exact ⟨e₀, minSpanningHypergraph_subset r h he₀, hu₀⟩
  rw [← hbi, Finset.prod_biUnion (pairwiseDisjoint_incrementalSpan r h)]

/-- Weighted interval-sum identity on $\mathfrak S_{U \mid V}$: summing $\prod_{e \in
\mathfrak h'} w(e)$ over $\mathfrak S_{U \mid V}$ equals $\sum_{\mathfrak h \in
\mathfrak m(\mathfrak S_{U \mid V})} \big(\prod_{e \in \mathfrak h} w(e)\big) \prod_{e \in
\mathfrak M(\mathfrak h) \setminus \mathfrak h} (1 + w(e))$. -/
theorem sum_condSpanningHypergraphs_prod_eq {U V R : Type*} [Fintype U] [Fintype V]
    [CommSemiring R] (r : Finset (U ⊕ V) → Finset (U ⊕ V) → Prop)
    [IsWellOrder (Finset (U ⊕ V)) r] (w : Finset (U ⊕ V) → R) :
    ∑ h' ∈ condSpanningHypergraphs U V, ∏ e ∈ h', w e =
      ∑ h ∈ minSpanningImage U V r,
        (∏ e ∈ h, w e) * ∏ e ∈ redundantSpanningEdges r h, (1 + w e) := by
  classical
  have hmaps : ∀ h' ∈ condSpanningHypergraphs U V,
      minSpanningHypergraph r h' ∈ minSpanningImage U V r := fun h' hh' ↦ by
    unfold minSpanningImage; rw [@Finset.mem_image _ _ (Classical.decEq _)]; exact ⟨h', hh', rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun h hh ↦ ?_
  have hh_cond : h ∈ condSpanningHypergraphs U V := (mem_minSpanningImage_iff r).mp hh |>.1
  have hMh_cond : maxSpanningHypergraph r h ∈ condSpanningHypergraphs U V :=
    maxSpanningHypergraph_mem_condSpanningHypergraphs r hh_cond
  rw [Finset.prod_one_add, Finset.mul_sum]; symm
  refine Finset.sum_bij (fun s _ ↦ h ∪ s) ?_ ?_ ?_ ?_
  · intro s hs; have hs_sub := Finset.mem_powerset.mp hs
    have husub : h ∪ s ⊆ maxSpanningHypergraph r h :=
      Finset.union_subset (subset_maxSpanningHypergraph r h)
        (fun e he ↦ (mem_redundantSpanningEdges.mp (hs_sub he)).1)
    have hu_cond : h ∪ s ∈ condSpanningHypergraphs U V := mem_condSpanningHypergraphs.mpr
      ⟨fun e he ↦ (mem_condSpanningHypergraphs.mp hMh_cond).1 e (husub he), fun u ↦ by
        rcases (mem_condSpanningHypergraphs.mp hh_cond).2 u with ⟨e, he, hu⟩
        exact ⟨e, Finset.mem_union_left s he, hu⟩⟩
    exact Finset.mem_filter.mpr ⟨hu_cond,
      (minSpanningHypergraph_eq_iff r hh hu_cond).mpr ⟨Finset.subset_union_left, husub⟩⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have hd₁ : Disjoint h s₁ := Finset.disjoint_left.mpr fun e heh hes₁ ↦
      (mem_redundantSpanningEdges.mp (Finset.mem_powerset.mp hs₁ hes₁)).2 heh
    have hd₂ : Disjoint h s₂ := Finset.disjoint_left.mpr fun e heh hes₂ ↦
      (mem_redundantSpanningEdges.mp (Finset.mem_powerset.mp hs₂ hes₂)).2 heh
    have hsdiff := congrArg (· \ h) heq
    rwa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] at hsdiff
  · intro h' hh'; rcases Finset.mem_filter.mp hh' with ⟨hh'_cond, hh'_min⟩
    rcases (minSpanningHypergraph_eq_iff r hh hh'_cond).mp hh'_min with ⟨hsub₁, hsub₂⟩
    refine ⟨h' \ h, Finset.mem_powerset.mpr fun e he ↦ ?_, Finset.union_sdiff_of_subset hsub₁⟩
    rcases Finset.mem_sdiff.mp he with ⟨heh', henh⟩
    exact mem_redundantSpanningEdges.mpr ⟨hsub₂ heh', henh⟩
  · intro s hs
    rw [Finset.prod_union (Finset.disjoint_left.mpr fun e heh hes ↦
      (mem_redundantSpanningEdges.mp (Finset.mem_powerset.mp hs hes)).2 heh)]

end Papers.arxiv_2606_29404
