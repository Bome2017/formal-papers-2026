module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kaibel, Petra Mutzel,
   "Optimality-Preserving Data Reduction for Maximum k-Cut (Full Version)", arXiv:2607.03281,
   https://arxiv.org/abs/2607.03281. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03281.StructuredCutSets
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sufficient and Necessary Criteria for Structured Cut Sets

Formalizes Section 5.2.2 (*Criteria for Removing Structured Cut Sets*,
`theorem:two_layer_sufficient`, `theorem:two_layer_sufficient_matching`,
`theorem:no_big_two_layer_separators`) and Section 5.3 (*Criteria where one Solution is Known*)
of Michael Kaibel and Petra Mutzel,
*Optimality-Preserving Data Reduction for Maximum k-Cut (Full Version)* (`arXiv:2607.03281`).

## Main definitions

* `scsSeparation`: binary data separation splitting `G` into `G[V₁]` and `G[V₂]` by deleting a
  positive cut set `C = δ_G(V₁)` and reconstructing via `reconstructSCS`.
* `IsBipartiteComplementMatching`: a matching `M` in the bipartite complement
  `Ḡ[C][∂_G(V₁), ∂_G(V₂)]`.
* `knownSolutionReduction`: data reduction deleting `V₂` when an optimal solution `p₂` for
  `G[V₂]` is known (Section 5.3).
* `knownSolutionContractedGraph`: bipartite cut graph obtained by contracting same-colour vertices
  in `∂_G(V₂)` under a known optimal solution `p₂`.

## Main results

* `scs_sufficient_vertices`, `scs_sufficient_edges`, `scs_sufficient_isOptimalityPreserving`:
  **Theorem (`theorem:two_layer_sufficient`)**.
* `scs_sufficient_matching_isOptimalityPreserving` and `scs_sufficient_vertices_of_matching`:
  **Theorem (`theorem:two_layer_sufficient_matching`)** and its implication of the vertex-count
  criterion.
* `no_big_two_layer_separators`, `card_cutSet_le_sq_of_always_reconstructible`, and
  `card_cutSet_le_one_of_two_cut`: **Theorem (`theorem:no_big_two_layer_separators`)** and its
  corollaries (`|C| ≤ (k - 1)²`, and `|C| ≤ 1` for `k = 2`).
* `known_solution_degree_criterion_isOptimalityPreserving`,
  `known_solution_contracted_vertices_isOptimalityPreserving`,
  `known_solution_contracted_edges_isOptimalityPreserving`, and
  `known_solution_contracted_matching_isOptimalityPreserving`: Section 5.3 criteria when one
  side's optimal solution is known.
-/

public section

namespace Papers.arxiv_2607_03281

variable {V : Type*} [DecidableEq V] {k : ℕ}

/-! ### Generic Structured Cut Set Data Separation -/

/-- Binary data separation splitting `G` into `G[V₁]` and `G[V₂]` using `reconstructSCS` whenever
every pair of partitions `(p₁, p₂)` admits a cut-all color permutation. -/
noncomputable def scsSeparation (G : WeightedGraph V) (V₁ V₂ : Finset V)
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (hrec : ∀ (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k),
      ∃ π : Equiv.Perm (Fin k),
        ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 → p₁ v ≠ π (p₂ w)) :
    DataSeparation V k G Bool := by
  classical
  exact DataSeparation.ofPair (G.inducedSubgraph V₁) (G.inducedSubgraph V₂) fun p₁ p₂ =>
    let p₁' := p₁.restrictSub (le_of_eq (G.inducedSubgraph_verts V₁).symm)
    let p₂' := p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm)
    have hsome : (reconstructSCS G V₁ V₂ hunion p₁' p₂').isSome := by
      rw [reconstructSCS_isSome_iff G hdisj hunion p₁' p₂',
        exists_cut_all_iff_exists_perm G hdisj hunion p₁' p₂']
      exact hrec p₁' p₂'
    (reconstructSCS G V₁ V₂ hunion p₁' p₂').get hsome

theorem scsSeparation_parts_false (G : WeightedGraph V) (V₁ V₂ : Finset V)
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (hrec : ∀ (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k),
      ∃ π : Equiv.Perm (Fin k),
        ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 → p₁ v ≠ π (p₂ w)) :
    (scsSeparation G V₁ V₂ hdisj hunion hrec).parts false = G.inducedSubgraph V₁ := by
  classical
  exact DataSeparation.ofPair_parts_false

theorem scsSeparation_parts_true (G : WeightedGraph V) (V₁ V₂ : Finset V)
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (hrec : ∀ (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k),
      ∃ π : Equiv.Perm (Fin k),
        ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 → p₁ v ≠ π (p₂ w)) :
    (scsSeparation G V₁ V₂ hdisj hunion hrec).parts true = G.inducedSubgraph V₂ := by
  classical
  exact DataSeparation.ofPair_parts_true

/-- Any cut-all-reconstructible positive cut set yields an optimality-preserving `scsSeparation`
(via Corollary `corollary:two_layer_reconstructor`). -/
theorem scsSeparation_isOptimalityPreserving (G : WeightedGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (hpos : ∀ e ∈ G.cutSet V₁, 0 ≤ G.weight e)
    (hrec : ∀ (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k),
      ∃ π : Equiv.Perm (Fin k),
        ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 → p₁ v ≠ π (p₂ w)) :
    (scsSeparation (k := k) G V₁ V₂ hdisj hunion hrec).IsOptimalityPreserving := by
  classical
  rw [scsSeparation, DataSeparation.ofPair_isOptimalityPreserving_iff]
  intro p₁ p₂ h₁ h₂
  let p₁' := p₁.restrictSub (le_of_eq (G.inducedSubgraph_verts V₁).symm)
  let p₂' := p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm)
  have hsome : (reconstructSCS G V₁ V₂ hunion p₁' p₂').isSome := by
    rw [reconstructSCS_isSome_iff G hdisj hunion p₁' p₂',
      exists_cut_all_iff_exists_perm G hdisj hunion p₁' p₂']
    exact hrec p₁' p₂'
  exact reconstructSCS_isOptimalKCut G hdisj hunion hpos p₁ p₂ h₁ h₂ (Option.some_get hsome).symm

/-! ### Theorem `theorem:two_layer_sufficient` (Section 5.2.2) -/

/-- If the edge-induced subgraph `G[C]` has at most `k` vertices, then every pair of partitions
`(p₁, p₂)` admits a color permutation cutting all edges in `C` (`theorem:two_layer_sufficient`,
part 1). -/
theorem exists_perm_cut_all_of_verts_le (G : WeightedGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (hverts : (G.edgeInducedSubgraph (G.cutSet V₁)).verts.card ≤ k)
    (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k) :
    ∃ π : Equiv.Perm (Fin k),
      ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 → p₁ v ≠ π (p₂ w) := by
  let L := G.boundary V₁
  let R := G.boundary V₂
  have hLsub : L ⊆ V₁ := G.boundary_subset V₁
  have hRsub : R ⊆ V₂ := G.boundary_subset V₂
  have hcardLR : L.card + R.card ≤ k := by
    have hEq := edgeInducedSubgraph_cutSet_verts hdisj hunion
    have hdisjLR := disjoint_boundaries_of_partition (G := G) hdisj
    rw [hEq, Finset.card_union_of_disjoint hdisjLR] at hverts
    exact hverts
  let A : Finset (Fin k) := L.attach.image (fun x => p₁ ⟨x.1, hLsub x.2⟩)
  let B : Finset (Fin k) := R.attach.image (fun x => p₂ ⟨x.1, hRsub x.2⟩)
  have hAcard : A.card ≤ L.card := Finset.card_image_le.trans (by rw [Finset.card_attach])
  have hBcard : B.card ≤ R.card := Finset.card_image_le.trans (by rw [Finset.card_attach])
  have hBcompl : B.card ≤ (Finset.univ \ A).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨π, hπ⟩ := exists_perm_mapsTo_of_card_le hBcompl
  refine ⟨π, fun v w hadj hEq => ?_⟩
  have hvL : v.1 ∈ L :=
    (mem_boundary_left_of_partition hdisj hunion).mpr ⟨v.2, w.1, w.2, hadj⟩
  have hwR : w.1 ∈ R :=
    (mem_boundary_right_of_partition hdisj hunion).mpr ⟨w.2, v.1, v.2, hadj⟩
  have hvA : p₁ v ∈ A := Finset.mem_image.mpr ⟨⟨v.1, hvL⟩, Finset.mem_attach _ _, rfl⟩
  have hwB : p₂ w ∈ B := Finset.mem_image.mpr ⟨⟨w.1, hwR⟩, Finset.mem_attach _ _, rfl⟩
  have hnotA := (Finset.mem_sdiff.mp (hπ (p₂ w) hwB)).2
  exact hnotA (hEq ▸ hvA)

private theorem card_perm_fix_eq {k : ℕ} (a b : Fin k) :
    k * (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π b = a)).card =
      Fintype.card (Equiv.Perm (Fin k)) := by
  classical
  have hsame : ∀ a' : Fin k,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π b = a')).card =
        (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π b = a)).card := by
    intro a'
    refine Finset.card_bij (fun π _ => Equiv.swap a' a * π) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply] at hπ ⊢
      rw [hπ, Equiv.swap_apply_left]
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h
    · intro σ hσ
      refine ⟨Equiv.swap a' a * σ, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply] at hσ ⊢
      rw [hσ, Equiv.swap_apply_right]
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin k))).card =
      ∑ a' : Fin k, (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π b = a')).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin k) => π b)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.card_univ] at hpart
  rw [hpart, Finset.sum_congr rfl (fun a' _ => hsame a'), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- If the cut set `C = δ_G(V₁)` has strictly fewer than `k` edges (`|C| ≤ k - 1`), then every
pair of partitions `(p₁, p₂)` admits a color permutation cutting all edges in `C`
(`theorem:two_layer_sufficient`, part 2, proved by double counting over `S_k`). -/
theorem exists_perm_cut_all_of_edges_lt (G : WeightedGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (hedges : (G.cutSet V₁).card < k)
    (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k) :
    ∃ π : Equiv.Perm (Fin k),
      ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 → p₁ v ≠ π (p₂ w) := by
  classical
  -- Orient each cut edge e ∈ C as (v, w) ∈ V₁ × V₂
  let pairs : Finset (V₁ × V₂) := Finset.univ.filter (fun vw => G.graph.Adj vw.1.1 vw.2.1)
  have hpairs_card : pairs.card = (G.cutSet V₁).card := by
    refine Finset.card_bij (fun vw _ => s(vw.1.1, vw.2.1)) ?_ ?_ ?_
    · intro vw hvw
      have hadj : G.graph.Adj vw.1.1 vw.2.1 := (Finset.mem_filter.mp hvw).2
      exact WeightedGraph.s_mem_cutSet_iff.mpr
        ⟨hadj, Or.inl ⟨vw.1.2, Finset.disjoint_right.mp hdisj vw.2.2⟩⟩
    · intro vw₁ _ vw₂ _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      · exfalso
        exact Finset.disjoint_left.mp hdisj vw₁.1.2 (h1 ▸ vw₂.2.2)
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [WeightedGraph.s_mem_cutSet_iff] at he
        have haG := (G.adj_mem_verts he.1).1
        have hbG := (G.adj_mem_verts he.1).2
        rcases he.2 with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩
        · have hb2 : b ∈ V₂ := (Finset.mem_union.mp (hunion.symm ▸ hbG)).resolve_left hb1
          exact ⟨(⟨a, ha1⟩, ⟨b, hb2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.1⟩, rfl⟩
        · have ha2 : a ∈ V₂ := (Finset.mem_union.mp (hunion.symm ▸ haG)).resolve_left ha1
          exact ⟨(⟨b, hb1⟩, ⟨a, ha2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.1.symm⟩,
            Sym2.eq_swap⟩
  let N : ℕ := Fintype.card (Equiv.Perm (Fin k))
  have hN_pos : 0 < N := Fintype.card_pos_iff.mpr ⟨1⟩
  let bad (π : Equiv.Perm (Fin k)) : ℕ := (pairs.filter (fun vw => π (p₂ vw.2) = p₁ vw.1)).card
  have hdouble : k * ∑ π : Equiv.Perm (Fin k), bad π = pairs.card * N := by
    have hswap : ∑ π : Equiv.Perm (Fin k), bad π =
        ∑ vw ∈ pairs, (Finset.univ.filter (fun π : Equiv.Perm (Fin k) =>
          π (p₂ vw.2) = p₁ vw.1)).card := by
      simp_rw [bad, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ vw ∈ pairs,
        k * (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => π (p₂ vw.2) = p₁ vw.1)).card = N :=
      fun vw _ => card_perm_fix_eq (p₁ vw.1) (p₂ vw.2)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hsum_lt : ∑ π : Equiv.Perm (Fin k), bad π < N := by
    have hlt : pairs.card * N < k * N := by
      rw [hpairs_card]
      exact Nat.mul_lt_mul_of_pos_right hedges hN_pos
    have hklt : k * ∑ π : Equiv.Perm (Fin k), bad π < k * N := hdouble.symm ▸ hlt
    exact Nat.lt_of_mul_lt_mul_left hklt
  by_contra hno
  push Not at hno
  have hge1 : ∀ π : Equiv.Perm (Fin k), 1 ≤ bad π := by
    intro π
    obtain ⟨v, w, hadj, hEq⟩ := hno π
    exact Finset.card_pos.mpr ⟨(v, w), Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hEq.symm⟩⟩
  have hsum_ge : N ≤ ∑ π : Equiv.Perm (Fin k), bad π := by
    calc
      N = ∑ _π : Equiv.Perm (Fin k), 1 := by simp [N]
      _ ≤ ∑ π : Equiv.Perm (Fin k), bad π := Finset.sum_le_sum fun π _ => hge1 π
  omega

/-- **Theorem (`theorem:two_layer_sufficient`, vertex-count criterion)**: If `C = δ_G(V₁)` is a
positive cut set and `G[C]` has at most `k` vertices, splitting `G` into `G[V₁]` and `G[V₂]` is
an optimality-preserving data separation. -/
theorem scs_sufficient_vertices (G : WeightedGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (hpos : ∀ e ∈ G.cutSet V₁, 0 ≤ G.weight e)
    (hverts : (G.edgeInducedSubgraph (G.cutSet V₁)).verts.card ≤ k) :
    (scsSeparation (k := k) G V₁ V₂ hdisj hunion
      (exists_perm_cut_all_of_verts_le G hdisj hunion hverts)).IsOptimalityPreserving :=
  scsSeparation_isOptimalityPreserving G hdisj hunion hpos _

/-- **Theorem (`theorem:two_layer_sufficient`, edge-count criterion)**: If `C = δ_G(V₁)` is a
positive cut set with at most `k - 1` edges (`|C| < k`), splitting `G` into `G[V₁]` and `G[V₂]`
is an optimality-preserving data separation. -/
theorem scs_sufficient_edges (G : WeightedGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (hpos : ∀ e ∈ G.cutSet V₁, 0 ≤ G.weight e)
    (hedges : (G.cutSet V₁).card < k) :
    (scsSeparation (k := k) G V₁ V₂ hdisj hunion
      (exists_perm_cut_all_of_edges_lt G hdisj hunion hedges)).IsOptimalityPreserving :=
  scsSeparation_isOptimalityPreserving G hdisj hunion hpos _

/-- **Theorem (`theorem:two_layer_sufficient`, combined statement)**: If `C = δ_G(V₁)` is a
positive cut set and either `|V(G[C])| ≤ k` or `|C| ≤ k - 1` (with `k > 0`), then splitting `G`
into `G[V₁]` and `G[V₂]` is an optimality-preserving data separation. -/
theorem scs_sufficient_isOptimalityPreserving (G : WeightedGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts) (hk : 0 < k)
    (hpos : ∀ e ∈ G.cutSet V₁, 0 ≤ G.weight e)
    (hcrit : (G.edgeInducedSubgraph (G.cutSet V₁)).verts.card ≤ k ∨
      (G.cutSet V₁).card ≤ k - 1) :
    ∃ hrec, (scsSeparation (k := k) G V₁ V₂ hdisj hunion hrec).IsOptimalityPreserving := by
  rcases hcrit with hverts | hedges
  · exact ⟨exists_perm_cut_all_of_verts_le G hdisj hunion hverts,
      scs_sufficient_vertices G hdisj hunion hpos hverts⟩
  · have hlt : (G.cutSet V₁).card < k := by omega
    exact ⟨exists_perm_cut_all_of_edges_lt G hdisj hunion hlt,
      scs_sufficient_edges G hdisj hunion hpos hlt⟩

/-! ### Theorem `theorem:two_layer_sufficient_matching` (Section 5.2.2) -/

/-- A matching `M ⊆ L × R` in the bipartite complement `Ḡ[C][L, R]`: every `(u, v) ∈ M` satisfies
`u ∈ L`, `v ∈ R`, `{u, v} ∉ E(G)`, and no two edges share a left or right endpoint. -/
def IsBipartiteComplementMatching (G : WeightedGraph V) (L R : Finset V) (M : Finset (V × V)) :
    Prop :=
  (∀ e ∈ M, e.1 ∈ L ∧ e.2 ∈ R ∧ ¬ G.graph.Adj e.1 e.2) ∧
    (∀ u v₁ v₂, (u, v₁) ∈ M → (u, v₂) ∈ M → v₁ = v₂) ∧
    (∀ u₁ u₂ v, (u₁, v) ∈ M → (u₂, v) ∈ M → u₁ = u₂)

omit [DecidableEq V] in
theorem isBipartiteComplementMatching_iff (G : WeightedGraph V) (L R : Finset V)
    (M : Finset (V × V)) :
    IsBipartiteComplementMatching G L R M ↔
      (∀ e ∈ M, e.1 ∈ L ∧ e.2 ∈ R ∧ ¬ G.graph.Adj e.1 e.2) ∧
      (∀ u v₁ v₂, (u, v₁) ∈ M → (u, v₂) ∈ M → v₁ = v₂) ∧
      (∀ u₁ u₂ v, (u₁, v) ∈ M → (u₂, v) ∈ M → u₁ = u₂) := by
  rfl

omit [DecidableEq V] in
theorem isBipartiteComplementMatching_empty (G : WeightedGraph V) (L R : Finset V) :
    IsBipartiteComplementMatching G L R ∅ :=
  ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
    fun _ _ _ h => False.elim (Finset.notMem_empty _ h),
    fun _ _ _ h => False.elim (Finset.notMem_empty _ h)⟩

omit [DecidableEq V] in
private theorem card_merged_le_two_mul_contractions {S : Finset V} (f : S → Fin k) :
    let A : Finset (Fin k) := Finset.univ.image f
    let merged : Finset S :=
      Finset.univ.filter (fun x : S => 2 ≤ (Finset.univ.filter (fun y : S => f y = f x)).card)
    merged.card ≤ 2 * (S.card - A.card) := by
  classical
  intro A merged
  let fib (i : Fin k) : Finset S := Finset.univ.filter (fun y : S => f y = i)
  have hsum_all : ∑ i ∈ A, (fib i).card = S.card := by
    have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := A)
      (fun x _ => Finset.mem_image_of_mem f (Finset.mem_univ x))
    rw [Finset.card_univ, Fintype.card_coe] at this
    exact this.symm
  have hpos_fib : ∀ i ∈ A, 1 ≤ (fib i).card := by
    intro i hi
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hcontr : ∑ i ∈ A, ((fib i).card - 1) = S.card - A.card := by
    have hadd : ∑ i ∈ A, (((fib i).card - 1) + 1) = ∑ i ∈ A, (fib i).card :=
      Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (hpos_fib i hi)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hsum_all] at hadd
    omega
  have hmerged_eq : merged.card =
      ∑ i ∈ A, if 2 ≤ (fib i).card then (fib i).card else 0 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := f) (s := merged) (t := A)
      (fun x _ => Finset.mem_image_of_mem f (Finset.mem_univ x))
    rw [hfib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h2 : 2 ≤ (fib i).card
    · simp only [h2, ↓reduceIte]
      congr 1
      ext x
      simp only [merged, fib, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro hfx
        exact ⟨hfx ▸ h2, hfx⟩
    · simp only [h2, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [merged, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact h2 (hx.2 ▸ hx.1)
  rw [hmerged_eq, ← hcontr, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h2
  · omega
  · exact Nat.zero_le _

/-- Contraction-and-joker lemma: if `Ḡ[C][L, R]` contains a matching `M` of size at least
`2 * (|V(G[C])| - k) - 1`, then every pair of partitions `(p₁, p₂)` admits a color permutation
cutting all edges in `C` (`theorem:two_layer_sufficient_matching`). -/
theorem exists_perm_cut_all_of_matching (G : WeightedGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    {M : Finset (V × V)}
    (hM : IsBipartiteComplementMatching G (G.boundary V₁) (G.boundary V₂) M)
    (hcard : 2 * ((G.edgeInducedSubgraph (G.cutSet V₁)).verts.card : ℤ) - 2 * (k : ℤ) - 1 ≤
      (M.card : ℤ))
    (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k) :
    ∃ π : Equiv.Perm (Fin k),
      ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 → p₁ v ≠ π (p₂ w) := by
  classical
  let L := G.boundary V₁
  let R := G.boundary V₂
  have hLsub : L ⊆ V₁ := G.boundary_subset V₁
  have hRsub : R ⊆ V₂ := G.boundary_subset V₂
  have hVC_card : (G.edgeInducedSubgraph (G.cutSet V₁)).verts.card = L.card + R.card := by
    rw [edgeInducedSubgraph_cutSet_verts hdisj hunion,
      Finset.card_union_of_disjoint (disjoint_boundaries_of_partition hdisj)]
  let fL : L → Fin k := p₁.restrictSub hLsub
  let fR : R → Fin k := p₂.restrictSub hRsub
  let A : Finset (Fin k) := Finset.univ.image fL
  let B : Finset (Fin k) := Finset.univ.image fR
  let mergedL : Finset L :=
    Finset.univ.filter (fun x : L => 2 ≤ (Finset.univ.filter (fun y : L => fL y = fL x)).card)
  let mergedR : Finset R :=
    Finset.univ.filter (fun x : R => 2 ≤ (Finset.univ.filter (fun y : R => fR y = fR x)).card)
  have hmergedL_le : mergedL.card ≤ 2 * (L.card - A.card) :=
    card_merged_le_two_mul_contractions fL
  have hmergedR_le : mergedR.card ≤ 2 * (R.card - B.card) :=
    card_merged_le_two_mul_contractions fR
  have hA_le_L : A.card ≤ L.card := by
    calc A.card ≤ (Finset.univ : Finset L).card := Finset.card_image_le
      _ = L.card := by rw [Finset.card_univ, Fintype.card_coe]
  have hB_le_R : B.card ≤ R.card := by
    calc B.card ≤ (Finset.univ : Finset R).card := Finset.card_image_le
      _ = R.card := by rw [Finset.card_univ, Fintype.card_coe]
  -- Surviving edges of M whose endpoints are unique representatives of their colors on L and R
  let M_safe : Finset (V × V) :=
    M.filter (fun e =>
      (∃ h1 : e.1 ∈ L, (⟨e.1, h1⟩ : L) ∉ mergedL) ∧
        (∃ h2 : e.2 ∈ R, (⟨e.2, h2⟩ : R) ∉ mergedR))
  let M_badL : Finset (V × V) := M.filter (fun e => ∃ h1 : e.1 ∈ L, (⟨e.1, h1⟩ : L) ∈ mergedL)
  let M_badR : Finset (V × V) := M.filter (fun e => ∃ h2 : e.2 ∈ R, (⟨e.2, h2⟩ : R) ∈ mergedR)
  have hM_cover : M ⊆ M_safe ∪ M_badL ∪ M_badR := by
    intro e heM
    have h1 : e.1 ∈ L := (hM.1 e heM).1
    have h2 : e.2 ∈ R := (hM.1 e heM).2.1
    by_cases hL : (⟨e.1, h1⟩ : L) ∈ mergedL
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨heM, h1, hL⟩))
    · by_cases hR : (⟨e.2, h2⟩ : R) ∈ mergedR
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heM, h2, hR⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨heM, ⟨h1, hL⟩, ⟨h2, hR⟩⟩))
  have hbadL_le : M_badL.card ≤ mergedL.card := by
    have hinj : Set.InjOn Prod.fst (M_badL : Set (V × V)) := by
      rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ (hu : u₁ = u₂)
      subst hu
      have hM₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1
      have hM₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1
      exact Prod.ext rfl (hM.2.1 u₁ v₁ v₂ hM₁ hM₂)
    have hsub : M_badL.image Prod.fst ⊆ mergedL.image Subtype.val := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, h1, hm⟩ := Finset.mem_filter.mp he
      exact Finset.mem_image.mpr ⟨⟨e.1, h1⟩, hm, rfl⟩
    calc
      M_badL.card = (M_badL.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (mergedL.image Subtype.val).card := Finset.card_le_card hsub
      _ = mergedL.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hbadR_le : M_badR.card ≤ mergedR.card := by
    have hinj : Set.InjOn Prod.snd (M_badR : Set (V × V)) := by
      rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ (hv : v₁ = v₂)
      subst hv
      have hM₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1
      have hM₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1
      exact Prod.ext (hM.2.2 u₁ u₂ v₁ hM₁ hM₂) rfl
    have hsub : M_badR.image Prod.snd ⊆ mergedR.image Subtype.val := by
      intro y hy
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨_, h2, hm⟩ := Finset.mem_filter.mp he
      exact Finset.mem_image.mpr ⟨⟨e.2, h2⟩, hm, rfl⟩
    calc
      M_badR.card = (M_badR.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (mergedR.image Subtype.val).card := Finset.card_le_card hsub
      _ = mergedR.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hM_le : M.card ≤ M_safe.card + 2 * (L.card - A.card) + 2 * (R.card - B.card) := by
    have h1 := Finset.card_le_card hM_cover
    have h2 := Finset.card_union_le (M_safe ∪ M_badL) M_badR
    have h3 := Finset.card_union_le M_safe M_badL
    omega
  -- Map safe edges to color pairs M' ⊆ A × B
  have huniqL : ∀ (x y : L), x ∉ mergedL → fL y = fL x → y = x := by
    intro x y hx hfy
    by_contra hne
    apply hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    have hpair : ({x, y} : Finset L) ⊆ Finset.univ.filter (fun z : L => fL z = fL x) := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_filter]
      rcases hz with rfl | rfl
      · exact ⟨Finset.mem_univ _, rfl⟩
      · exact ⟨Finset.mem_univ _, hfy⟩
    have := Finset.card_le_card hpair
    rwa [Finset.card_pair (Ne.symm hne)] at this
  have huniqR : ∀ (x y : R), x ∉ mergedR → fR y = fR x → y = x := by
    intro x y hx hfy
    by_contra hne
    apply hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    have hpair : ({x, y} : Finset R) ⊆ Finset.univ.filter (fun z : R => fR z = fR x) := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_filter]
      rcases hz with rfl | rfl
      · exact ⟨Finset.mem_univ _, rfl⟩
      · exact ⟨Finset.mem_univ _, hfy⟩
    have := Finset.card_le_card hpair
    rwa [Finset.card_pair (Ne.symm hne)] at this
  let toColorPair : V × V → Option (Fin k × Fin k) := fun e =>
    if h : e.1 ∈ L ∧ e.2 ∈ R then some (fL ⟨e.1, h.1⟩, fR ⟨e.2, h.2⟩) else none
  let M' : Finset (Fin k × Fin k) :=
    M_safe.attach.image (fun e =>
      have he := Finset.mem_filter.mp e.2
      (fL ⟨e.1.1, he.2.1.1⟩, fR ⟨e.1.2, he.2.2.1⟩))
  have hM'_card : M'.card = M_safe.card := by
    rw [← Finset.card_attach (s := M_safe)]
    refine Finset.card_image_of_injOn ?_
    rintro ⟨e₁, he₁⟩ _ ⟨e₂, he₂⟩ _ hEq
    have hf₁ := Finset.mem_filter.mp he₁
    have hf₂ := Finset.mem_filter.mp he₂
    have h1 : fL ⟨e₂.1, hf₂.2.1.1⟩ = fL ⟨e₁.1, hf₁.2.1.1⟩ := (congrArg Prod.fst hEq).symm
    have h2 : fR ⟨e₂.2, hf₂.2.2.1⟩ = fR ⟨e₁.2, hf₁.2.2.1⟩ := (congrArg Prod.snd hEq).symm
    have heqL := congrArg Subtype.val (huniqL _ _ hf₁.2.1.2 h1)
    have heqR := congrArg Subtype.val (huniqR _ _ hf₁.2.2.2 h2)
    exact Subtype.ext (Prod.ext heqL.symm heqR.symm)
  have hM'_matching : Cslib.Algorithms.Lean.MaxFlow.IsMatching
      (colorRelationComplAdj G V₁ V₂ p₁ p₂) M' := by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨⟨e, he⟩, _, rfl⟩ := Finset.mem_image.mp hc
      have hf := Finset.mem_filter.mp he
      rw [colorRelationComplAdj_eq_true_iff]
      rintro v w hadj ⟨hv, hw⟩
      have hvL : v.1 ∈ L :=
        (mem_boundary_left_of_partition hdisj hunion).mpr ⟨v.2, w.1, w.2, hadj⟩
      have hwR : w.1 ∈ R :=
        (mem_boundary_right_of_partition hdisj hunion).mpr ⟨w.2, v.1, v.2, hadj⟩
      have hv_eq : (⟨v.1, hvL⟩ : L) = ⟨e.1, hf.2.1.1⟩ := huniqL _ _ hf.2.1.2 hv
      have hw_eq : (⟨w.1, hwR⟩ : R) = ⟨e.2, hf.2.2.1⟩ := huniqR _ _ hf.2.2.2 hw
      have hv1 : v.1 = e.1 := congrArg Subtype.val hv_eq
      have hw1 : w.1 = e.2 := congrArg Subtype.val hw_eq
      have hnotAdj : ¬ G.graph.Adj e.1 e.2 := (hM.1 e hf.1).2.2
      exact hnotAdj (hv1 ▸ hw1 ▸ hadj)
    · intro i j₁ j₂ h₁ h₂
      obtain ⟨⟨e₁, he₁⟩, _, hEq₁⟩ := Finset.mem_image.mp h₁
      obtain ⟨⟨e₂, he₂⟩, _, hEq₂⟩ := Finset.mem_image.mp h₂
      have hf₁ := Finset.mem_filter.mp he₁
      have hf₂ := Finset.mem_filter.mp he₂
      have hfi : fL ⟨e₂.1, hf₂.2.1.1⟩ = fL ⟨e₁.1, hf₁.2.1.1⟩ :=
        (congrArg Prod.fst hEq₂).trans (congrArg Prod.fst hEq₁).symm
      have he1 : e₂.1 = e₁.1 := congrArg Subtype.val (huniqL _ _ hf₁.2.1.2 hfi)
      have he2 : e₂.2 = e₁.2 := hM.2.1 e₁.1 e₂.2 e₁.2 (he1 ▸ hf₂.1) hf₁.1
      have hsubR : (⟨e₂.2, hf₂.2.2.1⟩ : R) = ⟨e₁.2, hf₁.2.2.1⟩ := Subtype.ext he2
      have hj1 : fR ⟨e₁.2, hf₁.2.2.1⟩ = j₁ := congrArg Prod.snd hEq₁
      have hj2 : fR ⟨e₂.2, hf₂.2.2.1⟩ = j₂ := congrArg Prod.snd hEq₂
      rw [← hj1, ← hj2, hsubR]
    · intro i₁ i₂ j h₁ h₂
      obtain ⟨⟨e₁, he₁⟩, _, hEq₁⟩ := Finset.mem_image.mp h₁
      obtain ⟨⟨e₂, he₂⟩, _, hEq₂⟩ := Finset.mem_image.mp h₂
      have hf₁ := Finset.mem_filter.mp he₁
      have hf₂ := Finset.mem_filter.mp he₂
      have hfj : fR ⟨e₂.2, hf₂.2.2.1⟩ = fR ⟨e₁.2, hf₁.2.2.1⟩ :=
        (congrArg Prod.snd hEq₂).trans (congrArg Prod.snd hEq₁).symm
      have he2 : e₂.2 = e₁.2 := congrArg Subtype.val (huniqR _ _ hf₁.2.2.2 hfj)
      have he1 : e₂.1 = e₁.1 := hM.2.2 e₂.1 e₁.1 e₁.2 (he2 ▸ hf₂.1) hf₁.1
      have hsubL : (⟨e₂.1, hf₂.2.1.1⟩ : L) = ⟨e₁.1, hf₁.2.1.1⟩ := Subtype.ext he1
      have hi1 : fL ⟨e₁.1, hf₁.2.1.1⟩ = i₁ := congrArg Prod.fst hEq₁
      have hi2 : fL ⟨e₂.1, hf₂.2.1.1⟩ = i₂ := congrArg Prod.fst hEq₂
      rw [← hi1, ← hi2, hsubL]
  -- Key arithmetic inequality: A.card + B.card ≤ k + M'.card
  have hAB_le : A.card + B.card ≤ k + M'.card := by
    by_cases hsmall : A.card + B.card ≤ k
    · omega
    · rw [hVC_card] at hcard
      rw [hM'_card]
      omega
  -- Complete M' to a perfect matching of colorRelationComplAdj using jokers
  let domM : Finset (Fin k) := M'.image Prod.fst
  let ranM : Finset (Fin k) := M'.image Prod.snd
  have hdom_sub : domM ⊆ A := by
    intro i hi
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨⟨e, he⟩, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image_of_mem fL (Finset.mem_univ _)
  have hran_sub : ranM ⊆ B := by
    intro j hj
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨⟨e, he⟩, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image_of_mem fR (Finset.mem_univ _)
  have hdom_card : domM.card = M'.card := by
    refine Finset.card_image_of_injOn ?_
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ (hi : i₁ = i₂)
    subst hi
    exact Prod.ext rfl (hM'_matching.2.1 i₁ j₁ j₂ h₁ h₂)
  have hran_card : ranM.card = M'.card := by
    refine Finset.card_image_of_injOn ?_
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ (hj : j₁ = j₂)
    subst hj
    exact Prod.ext (hM'_matching.2.2 i₁ i₂ j₁ h₁ h₂) rfl
  let A_rem : Finset (Fin k) := A \ domM
  let B_rem : Finset (Fin k) := B \ ranM
  let J_L : Finset (Fin k) := Finset.univ \ A
  let J_R : Finset (Fin k) := Finset.univ \ B
  have hArem_card : A_rem.card = A.card - M'.card := by
    rw [Finset.card_sdiff_of_subset hdom_sub, hdom_card]
  have hBrem_card : B_rem.card = B.card - M'.card := by
    rw [Finset.card_sdiff_of_subset hran_sub, hran_card]
  have hJL_card : J_L.card = k - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hJR_card : J_R.card = k - B.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hA_le_k : A.card ≤ k := by
    simpa using Finset.card_le_univ A
  have hB_le_k : B.card ≤ k := by
    simpa using Finset.card_le_univ B
  have hM'_le_A : M'.card ≤ A.card := hdom_card ▸ Finset.card_le_card hdom_sub
  have hM'_le_B : M'.card ≤ B.card := hran_card ▸ Finset.card_le_card hran_sub
  have hArem_le_JR : A_rem.card ≤ J_R.card := by omega
  have hBrem_le_JL : B_rem.card ≤ J_L.card := by omega
  obtain ⟨JR_used, hJR_sub, hJR_used_card⟩ := Finset.exists_subset_card_eq hArem_le_JR
  obtain ⟨JL_used, hJL_sub, hJL_used_card⟩ := Finset.exists_subset_card_eq hBrem_le_JL
  let eL : ↥A_rem ≃ ↥JR_used := Finset.equivOfCardEq hJR_used_card.symm
  let eR : ↥JL_used ≃ ↥B_rem := Finset.equivOfCardEq hJL_used_card
  have hfree_card : (J_L \ JL_used).card = (J_R \ JR_used).card := by
    rw [Finset.card_sdiff_of_subset hJL_sub, Finset.card_sdiff_of_subset hJR_sub,
      hJL_card, hJR_card, hJL_used_card, hJR_used_card, hArem_card, hBrem_card]
    omega
  let eJ : ↥(J_L \ JL_used) ≃ ↥(J_R \ JR_used) := Finset.equivOfCardEq hfree_card
  -- Helper selecting the matched right color for i ∈ domM
  have hexM : ∀ i : Fin k, i ∈ domM → ∃ j : Fin k, (i, j) ∈ M' := by
    intro i hi
    obtain ⟨⟨i', j⟩, hmem, (hii : i' = i)⟩ := Finset.mem_image.mp hi
    exact ⟨j, hii ▸ hmem⟩
  let σ_fun : Fin k → Fin k := fun i =>
    if hiM : i ∈ domM then (hexM i hiM).choose
    else if hiA : i ∈ A then (eL ⟨i, Finset.mem_sdiff.mpr ⟨hiA, hiM⟩⟩).1
    else if hiJL : i ∈ JL_used then (eR ⟨i, hiJL⟩).1
    else (eJ ⟨i, Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiA⟩, hiJL⟩⟩).1
  have hσ_mem_ran : ∀ i (hiM : i ∈ domM), σ_fun i ∈ ranM := by
    intro i hiM
    simp only [σ_fun, hiM, ↓reduceDIte]
    exact Finset.mem_image.mpr ⟨(i, (hexM i hiM).choose), (hexM i hiM).choose_spec, rfl⟩
  have hσ_mem_JRused : ∀ i (hiM : i ∉ domM) (hiA : i ∈ A), σ_fun i ∈ JR_used := by
    intro i hiM hiA
    simp only [σ_fun, hiM, hiA, ↓reduceDIte]
    exact (eL _).2
  have hσ_mem_Brem : ∀ i (hiA : i ∉ A) (hiJL : i ∈ JL_used), σ_fun i ∈ B_rem := by
    intro i hiA hiJL
    have hiM : i ∉ domM := fun h => hiA (hdom_sub h)
    simp only [σ_fun, hiM, hiA, hiJL, ↓reduceDIte]
    exact (eR _).2
  have hσ_mem_JRfree : ∀ i (hiA : i ∉ A) (hiJL : i ∉ JL_used), σ_fun i ∈ J_R \ JR_used := by
    intro i hiA hiJL
    have hiM : i ∉ domM := fun h => hiA (hdom_sub h)
    simp only [σ_fun, hiM, hiA, hiJL, ↓reduceDIte]
    exact (eJ _).2
  have hσ_inj : Function.Injective σ_fun := by
    intro x y hxy
    by_cases hxM : x ∈ domM <;> by_cases hyM : y ∈ domM
    · simp only [σ_fun, hxM, hyM, ↓reduceDIte] at hxy
      have hx_mem := (hexM x hxM).choose_spec
      have hy_mem := (hexM y hyM).choose_spec
      exact hM'_matching.2.2 x y _ hx_mem (hxy ▸ hy_mem)
    · exfalso
      have hx_ran := hσ_mem_ran x hxM
      by_cases hyA : y ∈ A
      · have hy_JR := hJR_sub (hσ_mem_JRused y hyM hyA)
        exact (Finset.mem_sdiff.mp hy_JR).2 (hran_sub (hxy ▸ hx_ran))
      · by_cases hyJL : y ∈ JL_used
        · exact (Finset.mem_sdiff.mp (hσ_mem_Brem y hyA hyJL)).2 (hxy ▸ hx_ran)
        · have hy_JR := (Finset.mem_sdiff.mp (hσ_mem_JRfree y hyA hyJL)).1
          exact (Finset.mem_sdiff.mp hy_JR).2 (hran_sub (hxy ▸ hx_ran))
    · exfalso
      have hy_ran := hσ_mem_ran y hyM
      by_cases hxA : x ∈ A
      · have hx_JR := hJR_sub (hσ_mem_JRused x hxM hxA)
        exact (Finset.mem_sdiff.mp hx_JR).2 (hran_sub (hxy.symm ▸ hy_ran))
      · by_cases hxJL : x ∈ JL_used
        · exact (Finset.mem_sdiff.mp (hσ_mem_Brem x hxA hxJL)).2 (hxy.symm ▸ hy_ran)
        · have hx_JR := (Finset.mem_sdiff.mp (hσ_mem_JRfree x hxA hxJL)).1
          exact (Finset.mem_sdiff.mp hx_JR).2 (hran_sub (hxy.symm ▸ hy_ran))
    · by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
      · simp only [σ_fun, hxM, hyM, hxA, hyA, ↓reduceDIte] at hxy
        exact congrArg Subtype.val (eL.injective (Subtype.ext hxy))
      · exfalso
        have hx_JR := hσ_mem_JRused x hxM hxA
        by_cases hyJL : y ∈ JL_used
        · exact (Finset.mem_sdiff.mp (hJR_sub hx_JR)).2
            (Finset.mem_sdiff.mp (hxy ▸ hσ_mem_Brem y hyA hyJL)).1
        · exact (Finset.mem_sdiff.mp (hσ_mem_JRfree y hyA hyJL)).2 (hxy ▸ hx_JR)
      · exfalso
        have hy_JR := hσ_mem_JRused y hyM hyA
        by_cases hxJL : x ∈ JL_used
        · exact (Finset.mem_sdiff.mp (hJR_sub hy_JR)).2
            (Finset.mem_sdiff.mp (hxy.symm ▸ hσ_mem_Brem x hxA hxJL)).1
        · exact (Finset.mem_sdiff.mp (hσ_mem_JRfree x hxA hxJL)).2 (hxy.symm ▸ hy_JR)
      · by_cases hxJL : x ∈ JL_used <;> by_cases hyJL : y ∈ JL_used
        · simp only [σ_fun, hxM, hyM, hxA, hyA, hxJL, hyJL, ↓reduceDIte] at hxy
          exact congrArg Subtype.val (eR.injective (Subtype.ext hxy))
        · exfalso
          have hx_B := (Finset.mem_sdiff.mp (hσ_mem_Brem x hxA hxJL)).1
          have hy_JR := (Finset.mem_sdiff.mp (hσ_mem_JRfree y hyA hyJL)).1
          exact (Finset.mem_sdiff.mp hy_JR).2 (hxy ▸ hx_B)
        · exfalso
          have hy_B := (Finset.mem_sdiff.mp (hσ_mem_Brem y hyA hyJL)).1
          have hx_JR := (Finset.mem_sdiff.mp (hσ_mem_JRfree x hxA hxJL)).1
          exact (Finset.mem_sdiff.mp hx_JR).2 (hxy.symm ▸ hy_B)
        · simp only [σ_fun, hxM, hyM, hxA, hyA, hxJL, hyJL, ↓reduceDIte] at hxy
          exact congrArg Subtype.val (eJ.injective (Subtype.ext hxy))
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
  rw [exists_perm_cut_all_iff_hasPerfectMatching G V₁ V₂ p₁ p₂]
  refine ⟨σ, fun i => ?_⟩
  change colorRelationComplAdj G V₁ V₂ p₁ p₂ (i, σ_fun i) = true
  by_cases hiM : i ∈ domM
  · simp only [σ_fun, hiM, ↓reduceDIte]
    exact hM'_matching.1 _ (hexM i hiM).choose_spec
  · rw [colorRelationComplAdj_eq_true_iff]
    rintro v w hadj ⟨hv, hw⟩
    have hvL : v.1 ∈ L :=
      (mem_boundary_left_of_partition hdisj hunion).mpr ⟨v.2, w.1, w.2, hadj⟩
    have hwR : w.1 ∈ R :=
      (mem_boundary_right_of_partition hdisj hunion).mpr ⟨w.2, v.1, v.2, hadj⟩
    have hiA : i ∈ A := by
      have hfL : fL ⟨v.1, hvL⟩ = i := hv
      rw [← hfL]
      exact Finset.mem_image_of_mem fL (Finset.mem_univ (⟨v.1, hvL⟩ : L))
    have hσB : σ_fun i ∈ B := by
      have hfR : fR ⟨w.1, hwR⟩ = σ_fun i := hw
      rw [← hfR]
      exact Finset.mem_image_of_mem fR (Finset.mem_univ (⟨w.1, hwR⟩ : R))
    exact (Finset.mem_sdiff.mp (hJR_sub (hσ_mem_JRused i hiM hiA))).2 hσB

/-- **Theorem (`theorem:two_layer_sufficient_matching`)**: Let `C = δ_G(V₁)` be a positive cut set
splitting `G` into `G₁ = G[V₁]` and `G₂ = G[V₂]`, with boundaries `L = ∂_G(V₁)` and
`R = ∂_G(V₂)`. If `Ḡ[C][L, R]` contains a matching `M` of size `≥ 2 * (|V_C| - k) - 1`, then
splitting `G` into `G₁` and `G₂` by deleting `C` is an optimality-preserving data separation. -/
theorem scs_sufficient_matching_isOptimalityPreserving (G : WeightedGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (hpos : ∀ e ∈ G.cutSet V₁, 0 ≤ G.weight e) {M : Finset (V × V)}
    (hM : IsBipartiteComplementMatching G (G.boundary V₁) (G.boundary V₂) M)
    (hcard : 2 * ((G.edgeInducedSubgraph (G.cutSet V₁)).verts.card : ℤ) - 2 * (k : ℤ) - 1 ≤
      (M.card : ℤ)) :
    (scsSeparation (k := k) G V₁ V₂ hdisj hunion
      (exists_perm_cut_all_of_matching G hdisj hunion hM hcard)).IsOptimalityPreserving :=
  scsSeparation_isOptimalityPreserving G hdisj hunion hpos _

/-- Remark after `theorem:two_layer_sufficient_matching`: when `|V(G[C])| ≤ k`, the empty matching
already satisfies `|M| ≥ 2(|V_C| - k) - 1`, so `theorem:two_layer_sufficient_matching` implies the
vertex-count criterion of `theorem:two_layer_sufficient`. -/
theorem scs_sufficient_vertices_of_matching (G : WeightedGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (hpos : ∀ e ∈ G.cutSet V₁, 0 ≤ G.weight e)
    (hverts : (G.edgeInducedSubgraph (G.cutSet V₁)).verts.card ≤ k) :
    ∃ hrec, (scsSeparation (k := k) G V₁ V₂ hdisj hunion hrec).IsOptimalityPreserving := by
  have hcard : 2 * ((G.edgeInducedSubgraph (G.cutSet V₁)).verts.card : ℤ) - 2 * (k : ℤ) - 1 ≤
      ((∅ : Finset (V × V)).card : ℤ) := by
    simp only [Finset.card_empty, Nat.cast_zero]
    omega
  exact ⟨_, scs_sufficient_matching_isOptimalityPreserving G hdisj hunion hpos
    (isBipartiteComplementMatching_empty G _ _) hcard⟩

/-! ### Theorem `theorem:no_big_two_layer_separators` and Corollaries (Section 5.2.2) -/

/-- **Theorem (`theorem:no_big_two_layer_separators`)**: If `max(|∂_G(V₁)|, |∂_G(V₂)|) ≥ k`
(with `k > 0`), there exist `k`-partitions `p₁` of `V₁` and `p₂` of `V₂` such that no
`k`-partition `p` of `G` with `p|_{V₁} ≅ p₁` and `p|_{V₂} ≅ p₂` cuts all edges in `C = δ_G(V₁)`.
-/
theorem no_big_two_layer_separators (G : WeightedGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts) (hk : 0 < k)
    (hbig : k ≤ max (G.boundary V₁).card (G.boundary V₂).card) :
    ∃ (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k),
      ∀ p : KPartition G.verts k,
        (p.restrictSub (hunion ▸ Finset.subset_union_left)).Equiv p₁ →
        (p.restrictSub (hunion ▸ Finset.subset_union_right)).Equiv p₂ →
        ¬ (G.cutSet V₁ ⊆ G.cutEdges p) := by
  have hsub₁ : V₁ ⊆ G.verts := hunion ▸ Finset.subset_union_left
  have hsub₂ : V₂ ⊆ G.verts := hunion ▸ Finset.subset_union_right
  have honeSide : ∀ {W₁ W₂ : Finset V} (hd : Disjoint W₁ W₂) (hu : W₁ ∪ W₂ = G.verts),
      k ≤ (G.boundary W₁).card →
      ∃ (q₁ : KPartition W₁ k) (q₂ : KPartition W₂ k),
        ∀ π : Equiv.Perm (Fin k), ∃ (v : W₁) (w : W₂), G.graph.Adj v.1 w.1 ∧ q₁ v = π (q₂ w) := by
    intro W₁ W₂ hd hu hW
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hW
    let eS : ↥S ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])
    let q₁ : KPartition W₁ k := fun x =>
      if hx : x.1 ∈ S then eS ⟨x.1, hx⟩ else ⟨0, hk⟩
    let q₂ : KPartition W₂ k := fun _ => ⟨0, hk⟩
    refine ⟨q₁, q₂, fun π => ?_⟩
    let vS : ↥S := eS.symm (π ⟨0, hk⟩)
    have hvB : vS.1 ∈ G.boundary W₁ := hSsub vS.2
    obtain ⟨hvW₁, w, hwW₂, hadj⟩ := (mem_boundary_left_of_partition hd hu).mp hvB
    refine ⟨⟨vS.1, hvW₁⟩, ⟨w, hwW₂⟩, hadj, ?_⟩
    simp only [q₁, q₂, vS.2, ↓reduceDIte]
    exact eS.apply_symm_apply _
  rcases le_max_iff.mp hbig with h1 | h2
  · obtain ⟨p₁, p₂, hbad⟩ := honeSide hdisj hunion h1
    refine ⟨p₁, p₂, fun p hp₁ hp₂ hcut => ?_⟩
    have hex : ∃ π : Equiv.Perm (Fin k),
        ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 → p₁ v ≠ π (p₂ w) :=
      (exists_cut_all_iff_exists_perm G hdisj hunion p₁ p₂).mp ⟨p, hp₁, hp₂, hcut⟩
    rcases hex with ⟨π, hπ⟩
    obtain ⟨v, w, hadj, hEq⟩ := hbad π
    exact hπ v w hadj hEq
  · obtain ⟨p₂, p₁, hbad⟩ := honeSide hdisj.symm (Finset.union_comm V₁ V₂ ▸ hunion) h2
    refine ⟨p₁, p₂, fun p hp₁ hp₂ hcut => ?_⟩
    have hex : ∃ π : Equiv.Perm (Fin k),
        ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 → p₁ v ≠ π (p₂ w) :=
      (exists_cut_all_iff_exists_perm G hdisj hunion p₁ p₂).mp ⟨p, hp₁, hp₂, hcut⟩
    rcases hex with ⟨π, hπ⟩
    obtain ⟨w, v, hadj, hEq⟩ := hbad π⁻¹
    apply hπ v w hadj.symm
    rw [hEq]
    simp

/-- Corollary (Section 5.4): If a cut set `C = δ_G(V₁)` is always reconstructible (for every pair
of `k`-partitions of `V₁` and `V₂`), then `|C| ≤ (k - 1)²`. -/
theorem card_cutSet_le_sq_of_always_reconstructible (G : WeightedGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts) (hk : 0 < k)
    (hrec : ∀ (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k),
      ∃ p : KPartition G.verts k,
        (p.restrictSub (hunion ▸ Finset.subset_union_left)).Equiv p₁ ∧
        (p.restrictSub (hunion ▸ Finset.subset_union_right)).Equiv p₂ ∧
        G.cutSet V₁ ⊆ G.cutEdges p) :
    (G.cutSet V₁).card ≤ (k - 1) ^ 2 := by
  have hlt : max (G.boundary V₁).card (G.boundary V₂).card < k := by
    by_contra hge
    push Not at hge
    obtain ⟨p₁, p₂, hbad⟩ := no_big_two_layer_separators G hdisj hunion hk hge
    obtain ⟨p, hp₁, hp₂, hcut⟩ := hrec p₁ p₂
    exact hbad p hp₁ hp₂ hcut
  have hL : (G.boundary V₁).card ≤ k - 1 := by omega
  have hR : (G.boundary V₂).card ≤ k - 1 := by omega
  have hC_le : (G.cutSet V₁).card ≤ ((G.boundary V₁) ×ˢ (G.boundary V₂)).card := by
    refine Finset.card_le_card_of_surjOn (fun p : V × V => s(p.1, p.2)) ?_
    intro e he
    rw [Finset.mem_coe] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [WeightedGraph.s_mem_cutSet_iff] at he
      have haG := (G.adj_mem_verts he.1).1
      have hbG := (G.adj_mem_verts he.1).2
      rcases he.2 with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩
      · have hb2 : b ∈ V₂ := (Finset.mem_union.mp (hunion.symm ▸ hbG)).resolve_left hb1
        have haL : a ∈ G.boundary V₁ :=
          (mem_boundary_left_of_partition hdisj hunion).mpr ⟨ha1, b, hb2, he.1⟩
        have hbR : b ∈ G.boundary V₂ :=
          (mem_boundary_right_of_partition hdisj hunion).mpr ⟨hb2, a, ha1, he.1⟩
        exact ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨haL, hbR⟩), rfl⟩
      · have ha2 : a ∈ V₂ := (Finset.mem_union.mp (hunion.symm ▸ haG)).resolve_left ha1
        have hbL : b ∈ G.boundary V₁ :=
          (mem_boundary_left_of_partition hdisj hunion).mpr ⟨hb1, a, ha2, he.1.symm⟩
        have haR : a ∈ G.boundary V₂ :=
          (mem_boundary_right_of_partition hdisj hunion).mpr ⟨ha2, b, hb1, he.1.symm⟩
        exact ⟨(b, a), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hbL, haR⟩), Sym2.eq_swap⟩
  rw [Finset.card_product] at hC_le
  calc
    (G.cutSet V₁).card ≤ (G.boundary V₁).card * (G.boundary V₂).card := hC_le
    _ ≤ (k - 1) * (k - 1) := Nat.mul_le_mul hL hR
    _ = (k - 1) ^ 2 := (sq (k - 1)).symm

/-- Corollary (Section 5.2.2): For `k = 2` (Max-Cut), an always-reconstructible cut set can
contain at most `1` edge. -/
theorem card_cutSet_le_one_of_two_cut (G : WeightedGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (hrec : ∀ (p₁ : KPartition V₁ 2) (p₂ : KPartition V₂ 2),
      ∃ p : KPartition G.verts 2,
        (p.restrictSub (hunion ▸ Finset.subset_union_left)).Equiv p₁ ∧
        (p.restrictSub (hunion ▸ Finset.subset_union_right)).Equiv p₂ ∧
        G.cutSet V₁ ⊆ G.cutEdges p) :
    (G.cutSet V₁).card ≤ 1 := by
  simpa using card_cutSet_le_sq_of_always_reconstructible G hdisj hunion (by omega) hrec

/-! ### Criteria where One Solution is Known (Section 5.3) -/

/-- The neighborhood in `∂_G(V₁)` of a contracted color class `c` on the right boundary
`∂_G(V₂)` under a known partition `p₂` of `V₂` (Section 5.3). -/
noncomputable def contractedColorNeighbors (G : WeightedGraph V) (V₁ V₂ : Finset V)
    (p₂ : KPartition V₂ k) (c : Fin k) : Finset V := by
  classical
  exact (G.boundary V₁).filter
    (fun u => ∃ w : V₂, w.1 ∈ G.boundary V₂ ∧ p₂ w = c ∧ G.graph.Adj u w.1)

theorem mem_contractedColorNeighbors {G : WeightedGraph V} {V₁ V₂ : Finset V}
    {p₂ : KPartition V₂ k} {c : Fin k} {u : V} :
    u ∈ contractedColorNeighbors G V₁ V₂ p₂ c ↔
      u ∈ G.boundary V₁ ∧ ∃ w : V₂, w.1 ∈ G.boundary V₂ ∧ p₂ w = c ∧ G.graph.Adj u w.1 := by
  classical
  simp [contractedColorNeighbors]

/-- Data transformation deleting `V₂` (reducing `G` to `G[V₁]`) given a known optimal solution
`p₂` for `G[V₂]` and a guarantee that every `p₁` of `V₁` can be combined with `p₂` cutting all
edges in `C = δ_G(V₁)` (Section 5.3). -/
noncomputable def knownSolutionReduction (G : WeightedGraph V) (V₁ V₂ : Finset V)
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (p₂ : KPartition (G.inducedSubgraph V₂).verts k)
    (hrec : ∀ p₁ : KPartition V₁ k,
      ∃ π : Equiv.Perm (Fin k),
        ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 →
          p₁ v ≠ π (p₂ ⟨w.1, by rw [WeightedGraph.inducedSubgraph_verts]; exact w.2⟩)) :
    DataTransformation V k G where
  target := G.inducedSubgraph V₁
  reconstruct := by
    classical
    intro p₁
    let p₁' := p₁.restrictSub (le_of_eq (G.inducedSubgraph_verts V₁).symm)
    let p₂' := p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm)
    have hsome : (reconstructSCS G V₁ V₂ hunion p₁' p₂').isSome := by
      rw [reconstructSCS_isSome_iff G hdisj hunion p₁' p₂',
        exists_cut_all_iff_exists_perm G hdisj hunion p₁' p₂']
      exact hrec p₁'
    exact (reconstructSCS G V₁ V₂ hunion p₁' p₂').get hsome

theorem knownSolutionReduction_target (G : WeightedGraph V) (V₁ V₂ : Finset V)
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (p₂ : KPartition (G.inducedSubgraph V₂).verts k)
    (hrec : ∀ p₁ : KPartition V₁ k,
      ∃ π : Equiv.Perm (Fin k),
        ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 →
          p₁ v ≠ π (p₂ ⟨w.1, by rw [WeightedGraph.inducedSubgraph_verts]; exact w.2⟩)) :
    (knownSolutionReduction G V₁ V₂ hdisj hunion p₂ hrec).target = G.inducedSubgraph V₁ := by
  rfl

theorem knownSolutionReduction_isReduction (G : WeightedGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts) (hV₂ne : V₂.Nonempty)
    (p₂ : KPartition (G.inducedSubgraph V₂).verts k)
    (hrec : ∀ p₁ : KPartition V₁ k,
      ∃ π : Equiv.Perm (Fin k),
        ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 →
          p₁ v ≠ π (p₂ ⟨w.1, by rw [WeightedGraph.inducedSubgraph_verts]; exact w.2⟩)) :
    (knownSolutionReduction G V₁ V₂ hdisj hunion p₂ hrec).IsReduction := by
  rw [DataTransformation.isReduction_iff]
  left
  change (G.inducedSubgraph V₁).verts.card < G.verts.card
  rw [WeightedGraph.inducedSubgraph_verts, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hpos : 0 < V₂.card := Finset.card_pos.mpr hV₂ne
  omega

theorem knownSolutionReduction_isOptimalityPreserving (G : WeightedGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (hpos : ∀ e ∈ G.cutSet V₁, 0 ≤ G.weight e)
    (p₂ : KPartition (G.inducedSubgraph V₂).verts k)
    (h₂ : (G.inducedSubgraph V₂).IsOptimalKCut p₂)
    (hrec : ∀ p₁ : KPartition V₁ k,
      ∃ π : Equiv.Perm (Fin k),
        ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 →
          p₁ v ≠ π (p₂ ⟨w.1, by rw [WeightedGraph.inducedSubgraph_verts]; exact w.2⟩)) :
    (knownSolutionReduction G V₁ V₂ hdisj hunion p₂ hrec).IsOptimalityPreserving := by
  classical
  rw [DataTransformation.isOptimalityPreserving_iff]
  intro p₁ h₁
  let p₁' := p₁.restrictSub (le_of_eq (G.inducedSubgraph_verts V₁).symm)
  let p₂' := p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm)
  have hsome : (reconstructSCS G V₁ V₂ hunion p₁' p₂').isSome := by
    rw [reconstructSCS_isSome_iff G hdisj hunion p₁' p₂',
      exists_cut_all_iff_exists_perm G hdisj hunion p₁' p₂']
    exact hrec p₁'
  exact reconstructSCS_isOptimalKCut G hdisj hunion hpos p₁ p₂ h₁ h₂ (Option.some_get hsome).symm

/-- Greedy coloring lemma for Section 5.3: if the contracted boundary colors `c_0, ..., c_{r-1}`
on `∂_G(V₂)` satisfy `d_{G[C]}(v_i) + (i + 1) ≤ k` (i.e. `d_{G[C]}(v_i) ≤ k - (i + 1)` in
1-based indexing), then for every `p₁` of `V₁` there exists a permutation `π` of colors on `V₂`
cutting all edges in `C`. -/
theorem exists_perm_of_known_solution_degrees (G : WeightedGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (p₂ : KPartition V₂ k) {r : ℕ}
    (ord : Fin r ≃
      (G.boundary V₂).attach.image (fun w => p₂ ⟨w.1, G.boundary_subset V₂ w.2⟩))
    (hdeg : ∀ i : Fin r, (contractedColorNeighbors G V₁ V₂ p₂ (ord i).1).card + i.1 < k)
    (p₁ : KPartition V₁ k) :
    ∃ π : Equiv.Perm (Fin k),
      ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 → p₁ v ≠ π (p₂ w) := by
  classical
  -- Construct images img : Fin r → Fin k greedily by strong induction on m ≤ r
  have hbuild : ∀ (m : ℕ) (hm : m ≤ r),
      ∃ g : Fin m → Fin k,
        Function.Injective g ∧
        ∀ (i : Fin m) (u : V₁),
          u.1 ∈ contractedColorNeighbors G V₁ V₂ p₂ (ord ⟨i.1, lt_of_lt_of_le i.isLt hm⟩).1 →
          p₁ u ≠ g i := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro hm
      obtain ⟨g, hginj, hgavoid⟩ := ih (by omega)
      let i_cur : Fin r := ⟨m, hm⟩
      let nbrs : Finset V := contractedColorNeighbors G V₁ V₂ p₂ (ord i_cur).1
      have hnbrs_sub : nbrs ⊆ V₁ := fun x hx =>
        G.boundary_subset V₁ (Finset.mem_filter.mp hx).1
      let forbNbr : Finset (Fin k) := nbrs.attach.image (fun u => p₁ ⟨u.1, hnbrs_sub u.2⟩)
      let forbPrev : Finset (Fin k) := Finset.univ.image g
      have hforb_card : (forbNbr ∪ forbPrev).card < (Finset.univ : Finset (Fin k)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        calc
          (forbNbr ∪ forbPrev).card ≤ forbNbr.card + forbPrev.card := Finset.card_union_le _ _
          _ ≤ nbrs.attach.card + (Finset.univ : Finset (Fin m)).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = nbrs.card + m := by rw [Finset.card_attach, Finset.card_univ, Fintype.card_fin]
          _ < k := hdeg i_cur
      have hne : (Finset.univ \ (forbNbr ∪ forbPrev)).Nonempty :=
        Finset.sdiff_nonempty.mpr (fun h => by have := Finset.card_le_card h; omega)
      let c_new : Fin k := hne.choose
      have hc_spec : c_new ∉ forbNbr ∧ c_new ∉ forbPrev := by
        have hmem := Finset.mem_sdiff.mp hne.choose_spec
        exact ⟨fun h => hmem.2 (Finset.mem_union_left _ h),
          fun h => hmem.2 (Finset.mem_union_right _ h)⟩
      let g' : Fin (m + 1) → Fin k := fun j =>
        if hj : j.1 < m then g ⟨j.1, hj⟩ else c_new
      refine ⟨g', ?_, ?_⟩
      · intro j₁ j₂ hEq
        simp only [g'] at hEq
        split_ifs at hEq with h1 h2 h2
        · have hsub : (⟨j₁.1, h1⟩ : Fin m) = ⟨j₂.1, h2⟩ := hginj hEq
          exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hsub)
        · exact False.elim (hc_spec.2 (hEq ▸ Finset.mem_image_of_mem g (Finset.mem_univ _)))
        · exact False.elim (hc_spec.2 (hEq.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ _)))
        · exact Fin.ext (by omega)
      · intro j u hu
        simp only [g']
        split_ifs with hj
        · exact hgavoid ⟨j.1, hj⟩ u hu
        · have hj_eq : j.1 = m := by omega
          intro hEq
          apply hc_spec.1
          rw [← hEq]
          have hu_nbr : u.1 ∈ nbrs := by
            have : (⟨j.1, by omega⟩ : Fin r) = i_cur := Fin.ext hj_eq
            rwa [this] at hu
          exact Finset.mem_image.mpr ⟨⟨u.1, hu_nbr⟩, Finset.mem_attach _ _, rfl⟩
  obtain ⟨g, hginj, hgavoid⟩ := hbuild r le_rfl
  let B : Finset (Fin k) :=
    (G.boundary V₂).attach.image (fun w => p₂ ⟨w.1, G.boundary_subset V₂ w.2⟩)
  let f : Fin k → Fin k := fun c => if hc : c ∈ B then g (ord.symm ⟨c, hc⟩) else c
  have hfinj : Set.InjOn f B := by
    intro c₁ hc₁ c₂ hc₂ hEq
    have hc₁' : c₁ ∈ B := Finset.mem_coe.mp hc₁
    have hc₂' : c₂ ∈ B := Finset.mem_coe.mp hc₂
    simp only [f, hc₁', hc₂', ↓reduceDIte] at hEq
    exact congrArg Subtype.val (ord.symm.injective (hginj hEq))
  obtain ⟨π, hπ⟩ := exists_perm_extending_injOn hfinj
  refine ⟨π, fun v w hadj => ?_⟩
  have hvL : v.1 ∈ G.boundary V₁ :=
    (mem_boundary_left_of_partition hdisj hunion).mpr ⟨v.2, w.1, w.2, hadj⟩
  have hwR : w.1 ∈ G.boundary V₂ :=
    (mem_boundary_right_of_partition hdisj hunion).mpr ⟨w.2, v.1, v.2, hadj⟩
  have hpwB : p₂ w ∈ B := Finset.mem_image.mpr ⟨⟨w.1, hwR⟩, Finset.mem_attach _ _, rfl⟩
  rw [hπ (p₂ w) hpwB]
  simp only [f, hpwB, ↓reduceDIte]
  let idx := ord.symm ⟨p₂ w, hpwB⟩
  have hv_nbr : v.1 ∈ contractedColorNeighbors G V₁ V₂ p₂ (ord idx).1 := by
    have hord : (ord idx).1 = p₂ w := congrArg Subtype.val (ord.apply_symm_apply ⟨p₂ w, hpwB⟩)
    rw [hord]
    exact Finset.mem_filter.mpr ⟨hvL, w, hwR, rfl, hadj⟩
  exact hgavoid idx v hv_nbr

/-- **Section 5.3 (Degree Criterion where One Solution is Known)**: Given a positive cut set
`C = δ_G(V₁)` and a known optimal solution `p₂` for `G[V₂]`, if the contracted boundary vertices
`v_1, ..., v_r` of `G[V₂]` satisfy `d_{G[C]}(v_i) ≤ k - i` (`d + (i - 1) < k` in 0-based indexing),
then deleting `V₂` is an optimality-preserving data reduction. -/
theorem known_solution_degree_criterion_isOptimalityPreserving (G : WeightedGraph V)
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (hpos : ∀ e ∈ G.cutSet V₁, 0 ≤ G.weight e)
    (p₂ : KPartition (G.inducedSubgraph V₂).verts k)
    (h₂ : (G.inducedSubgraph V₂).IsOptimalKCut p₂) {r : ℕ}
    (ord : Fin r ≃
      (G.boundary V₂).attach.image
        (fun w => (p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm))
          ⟨w.1, G.boundary_subset V₂ w.2⟩))
    (hdeg : ∀ i : Fin r,
      (contractedColorNeighbors G V₁ V₂
        (p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm)) (ord i).1).card + i.1 < k) :
    (knownSolutionReduction G V₁ V₂ hdisj hunion p₂
      (exists_perm_of_known_solution_degrees G hdisj hunion _ ord hdeg)).IsOptimalityPreserving :=
  knownSolutionReduction_isOptimalityPreserving G hdisj hunion hpos p₂ h₂ _

/-- **Section 5.3 (Contracted Vertex-Count Criterion where One Solution is Known)**: If contracting
same-color vertices in `∂_G(V₂)` under a known optimal `p₂` reduces the boundary vertex count
`|∂_G(V₁)| + |p₂(∂_G(V₂))|` to at most `k`, deleting `V₂` is optimality-preserving. -/
theorem known_solution_contracted_vertices_isOptimalityPreserving (G : WeightedGraph V)
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (hpos : ∀ e ∈ G.cutSet V₁, 0 ≤ G.weight e)
    (p₂ : KPartition (G.inducedSubgraph V₂).verts k)
    (h₂ : (G.inducedSubgraph V₂).IsOptimalKCut p₂)
    (hcard : (G.boundary V₁).card +
      ((G.boundary V₂).attach.image
        (fun w => (p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm))
          ⟨w.1, G.boundary_subset V₂ w.2⟩)).card ≤ k) :
    ∃ hrec, (knownSolutionReduction G V₁ V₂ hdisj hunion p₂ hrec).IsOptimalityPreserving := by
  let p₂' := p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm)
  have hrec : ∀ p₁ : KPartition V₁ k,
      ∃ π : Equiv.Perm (Fin k),
        ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 →
          p₁ v ≠ π (p₂ ⟨w.1, by rw [WeightedGraph.inducedSubgraph_verts]; exact w.2⟩) := by
    intro p₁
    let A : Finset (Fin k) :=
      (G.boundary V₁).attach.image (fun x => p₁ ⟨x.1, G.boundary_subset V₁ x.2⟩)
    let B : Finset (Fin k) :=
      (G.boundary V₂).attach.image (fun w => p₂' ⟨w.1, G.boundary_subset V₂ w.2⟩)
    have hAcard : A.card ≤ (G.boundary V₁).card :=
      Finset.card_image_le.trans (by rw [Finset.card_attach])
    have hB_le : (G.boundary V₁).card + B.card ≤ k := hcard
    have hBcompl : B.card ≤ (Finset.univ \ A).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨π, hπ⟩ := exists_perm_mapsTo_of_card_le hBcompl
    refine ⟨π, fun v w hadj hEq => ?_⟩
    have hvL : v.1 ∈ G.boundary V₁ :=
      (mem_boundary_left_of_partition hdisj hunion).mpr ⟨v.2, w.1, w.2, hadj⟩
    have hwR : w.1 ∈ G.boundary V₂ :=
      (mem_boundary_right_of_partition hdisj hunion).mpr ⟨w.2, v.1, v.2, hadj⟩
    have hvA : p₁ v ∈ A := Finset.mem_image.mpr ⟨⟨v.1, hvL⟩, Finset.mem_attach _ _, rfl⟩
    have hwB : p₂' w ∈ B := Finset.mem_image.mpr ⟨⟨w.1, hwR⟩, Finset.mem_attach _ _, rfl⟩
    exact (Finset.mem_sdiff.mp (hπ (p₂' w) hwB)).2 (hEq ▸ hvA)
  exact ⟨hrec, knownSolutionReduction_isOptimalityPreserving G hdisj hunion hpos p₂ h₂ hrec⟩

/-- The bipartite cut graph obtained from `G[C]` by contracting all vertices in `∂_G(V₂)` that
share a colour under `p₂` into a single vertex per colour class (Section 5.3). Left vertices are
`Sum.inl v` (`v ∈ ∂_G(V₁)`) and right vertices are `Sum.inr c` (`c ∈ p₂(∂_G(V₂))`). -/
noncomputable def knownSolutionContractedGraph (G : WeightedGraph V)
    (V₁ V₂ : Finset V) (p₂ : KPartition V₂ k) : WeightedGraph (V ⊕ Fin k) :=
  let L := G.boundary V₁
  let B := (G.boundary V₂).attach.image (fun w => p₂ ⟨w.1, G.boundary_subset V₂ w.2⟩)
  let adj : (V ⊕ Fin k) → (V ⊕ Fin k) → Prop := fun x y =>
    (∃ (v : V) (c : Fin k), x = Sum.inl v ∧ y = Sum.inr c ∧
      v ∈ contractedColorNeighbors G V₁ V₂ p₂ c) ∨
    (∃ (v : V) (c : Fin k), x = Sum.inr c ∧ y = Sum.inl v ∧
      v ∈ contractedColorNeighbors G V₁ V₂ p₂ c)
  let gr : SimpleGraph (V ⊕ Fin k) :=
    { Adj := adj
      symm := ⟨fun _ _ h => by
        rcases h with ⟨v, c, hx, hy, hvc⟩ | ⟨v, c, hx, hy, hvc⟩
        · exact Or.inr ⟨v, c, hy, hx, hvc⟩
        · exact Or.inl ⟨v, c, hy, hx, hvc⟩⟩
      loopless := ⟨fun _ h => by
        rcases h with ⟨v, c, hx, hy, _⟩ | ⟨v, c, hx, hy, _⟩
        · exact Sum.inl_ne_inr (hx.symm.trans hy)
        · exact Sum.inr_ne_inl (hx.symm.trans hy)⟩ }
  { verts := L.image Sum.inl ∪ B.image Sum.inr
    graph := gr
    adj_mem_verts := fun {x y} hxy => by
      classical
      have mem_of : ∀ v c, v ∈ contractedColorNeighbors G V₁ V₂ p₂ c →
          Sum.inl v ∈ L.image Sum.inl ∪ B.image Sum.inr ∧
          Sum.inr c ∈ L.image Sum.inl ∪ B.image Sum.inr := by
        intro v c hvc
        rcases Finset.mem_filter.mp hvc with ⟨hvL, w, hwR, hpw, _⟩
        refine ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hvL),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_)⟩
        exact Finset.mem_image.mpr ⟨⟨w.1, hwR⟩, Finset.mem_attach _ _, hpw⟩
      rcases hxy with ⟨v, c, rfl, rfl, hvc⟩ | ⟨v, c, rfl, rfl, hvc⟩
      · exact mem_of v c hvc
      · exact ⟨(mem_of v c hvc).2, (mem_of v c hvc).1⟩
    weight := fun e => @ite _ (e ∈ gr.edgeSet) (Classical.propDecidable _) 1 0
    weight_eq_zero_of_not_mem := fun _ he => by simp [he] }

private lemma knownSolutionContractedGraph_left_right_disjoint (G : WeightedGraph V)
    (V₁ V₂ : Finset V) (p₂ : KPartition V₂ k) :
    Disjoint ((G.boundary V₁).image (Sum.inl : V → V ⊕ Fin k))
      (((G.boundary V₂).attach.image
        (fun w => p₂ ⟨w.1, G.boundary_subset V₂ w.2⟩)).image (Sum.inr : Fin k → V ⊕ Fin k)) := by
  rw [Finset.disjoint_left]
  intro x hxL hxR
  rcases Finset.mem_image.mp hxL with ⟨v, _, rfl⟩
  rcases Finset.mem_image.mp hxR with ⟨c, _, hc⟩
  exact Sum.inr_ne_inl hc

private lemma exists_perm_of_contractedGraph (G : WeightedGraph V)
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (p₂ : KPartition (G.inducedSubgraph V₂).verts k)
    (hrecH :
      let p₂' := p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm)
      let H := knownSolutionContractedGraph G V₁ V₂ p₂'
      let HL := (G.boundary V₁).image (Sum.inl : V → V ⊕ Fin k)
      let HR := ((G.boundary V₂).attach.image
        (fun w => p₂' ⟨w.1, G.boundary_subset V₂ w.2⟩)).image (Sum.inr : Fin k → V ⊕ Fin k)
      ∀ (q₁ : KPartition HL k) (q₂ : KPartition HR k),
        ∃ π : Equiv.Perm (Fin k),
          ∀ (x : HL) (y : HR), H.graph.Adj x.1 y.1 → q₁ x ≠ π (q₂ y)) :
    ∀ p₁ : KPartition V₁ k,
      ∃ π : Equiv.Perm (Fin k),
        ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 →
          p₁ v ≠ π (p₂ ⟨w.1, by rw [WeightedGraph.inducedSubgraph_verts]; exact w.2⟩) := by
  classical
  intro p₁
  let p₂' := p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm)
  let HL := (G.boundary V₁).image (Sum.inl : V → V ⊕ Fin k)
  let HR := ((G.boundary V₂).attach.image
    (fun w => p₂' ⟨w.1, G.boundary_subset V₂ w.2⟩)).image (Sum.inr : Fin k → V ⊕ Fin k)
  let q₁ : KPartition HL k := fun x =>
    match hx : x.1 with
    | Sum.inl v =>
      have hvL : v ∈ G.boundary V₁ := by
        rcases Finset.mem_image.mp (hx ▸ x.2) with ⟨v', hv', hEq⟩
        exact Sum.inl.inj hEq ▸ hv'
      p₁ ⟨v, G.boundary_subset V₁ hvL⟩
    | Sum.inr c =>
      absurd (hx ▸ x.2) (by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨v, _, hEq⟩
        exact Sum.inl_ne_inr hEq)
  let q₂ : KPartition HR k := fun y =>
    match hy : y.1 with
    | Sum.inr c => c
    | Sum.inl v =>
      absurd (hy ▸ y.2) (by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨c, _, hEq⟩
        exact Sum.inr_ne_inl hEq)
  obtain ⟨π, hπ⟩ := hrecH q₁ q₂
  refine ⟨π, fun v w hadj => ?_⟩
  have hvL : v.1 ∈ G.boundary V₁ :=
    (mem_boundary_left_of_partition hdisj hunion).mpr ⟨v.2, w.1, w.2, hadj⟩
  have hwR : w.1 ∈ G.boundary V₂ :=
    (mem_boundary_right_of_partition hdisj hunion).mpr ⟨w.2, v.1, v.2, hadj⟩
  have hxHL : Sum.inl v.1 ∈ HL := Finset.mem_image_of_mem Sum.inl hvL
  have hcB : p₂' w ∈ (G.boundary V₂).attach.image
      (fun u => p₂' ⟨u.1, G.boundary_subset V₂ u.2⟩) :=
    Finset.mem_image.mpr ⟨⟨w.1, hwR⟩, Finset.mem_attach _ _, rfl⟩
  have hyHR : Sum.inr (p₂' w) ∈ HR := Finset.mem_image_of_mem Sum.inr hcB
  have hadjH : (knownSolutionContractedGraph G V₁ V₂ p₂').graph.Adj
      (Sum.inl v.1) (Sum.inr (p₂' w)) :=
    Or.inl ⟨v.1, p₂' w, rfl, rfl, Finset.mem_filter.mpr ⟨hvL, w, hwR, rfl, hadj⟩⟩
  have hne := hπ ⟨Sum.inl v.1, hxHL⟩ ⟨Sum.inr (p₂' w), hyHR⟩ hadjH
  simpa [q₁, q₂, p₂'] using hne

/-- **Section 5.3 (Contracted Edge-Count Criterion where One Solution is Known)**: Contracting
same-color vertices in `∂_G(V₂)` under a known optimal `p₂`, if the contracted cut set has fewer
than `k` edges (`theorem:two_layer_sufficient` applied to the contracted graph), deleting `V₂` is
optimality-preserving. -/
theorem known_solution_contracted_edges_isOptimalityPreserving (G : WeightedGraph V)
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (hpos : ∀ e ∈ G.cutSet V₁, 0 ≤ G.weight e)
    (p₂ : KPartition (G.inducedSubgraph V₂).verts k)
    (h₂ : (G.inducedSubgraph V₂).IsOptimalKCut p₂)
    (hedges : ((knownSolutionContractedGraph G V₁ V₂
      (p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm))).cutSet
        ((G.boundary V₁).image (Sum.inl : V → V ⊕ Fin k))).card < k) :
    ∃ hrec, (knownSolutionReduction G V₁ V₂ hdisj hunion p₂ hrec).IsOptimalityPreserving := by
  let p₂' := p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm)
  let H := knownSolutionContractedGraph G V₁ V₂ p₂'
  have hrec := exists_perm_of_contractedGraph G hdisj hunion p₂ (fun q₁ q₂ =>
    exists_perm_cut_all_of_edges_lt H
      (knownSolutionContractedGraph_left_right_disjoint G V₁ V₂ p₂') rfl hedges q₁ q₂)
  exact ⟨hrec, knownSolutionReduction_isOptimalityPreserving G hdisj hunion hpos p₂ h₂ hrec⟩

/-- **Section 5.3 (Contracted Matching Criterion where One Solution is Known)**: Contracting
same-color vertices in `∂_G(V₂)` under a known optimal `p₂`, if the bipartite complement of the
contracted cut graph contains a matching of size `≥ 2(|V_C'| - k) - 1`
(`theorem:two_layer_sufficient_matching` applied to the contracted graph), deleting `V₂` is
optimality-preserving. -/
theorem known_solution_contracted_matching_isOptimalityPreserving (G : WeightedGraph V)
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (hpos : ∀ e ∈ G.cutSet V₁, 0 ≤ G.weight e)
    (p₂ : KPartition (G.inducedSubgraph V₂).verts k)
    (h₂ : (G.inducedSubgraph V₂).IsOptimalKCut p₂)
    {M : Finset ((V ⊕ Fin k) × (V ⊕ Fin k))}
    (hM : IsBipartiteComplementMatching
      (knownSolutionContractedGraph G V₁ V₂
        (p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm)))
      ((knownSolutionContractedGraph G V₁ V₂
        (p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm))).boundary
          ((G.boundary V₁).image Sum.inl))
      ((knownSolutionContractedGraph G V₁ V₂
        (p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm))).boundary
          (((G.boundary V₂).attach.image
            (fun w => (p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm))
              ⟨w.1, G.boundary_subset V₂ w.2⟩)).image Sum.inr))
      M)
    (hcard : 2 * (((knownSolutionContractedGraph G V₁ V₂
        (p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm))).edgeInducedSubgraph
          ((knownSolutionContractedGraph G V₁ V₂
            (p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm))).cutSet
              ((G.boundary V₁).image Sum.inl))).verts.card : ℤ) - 2 * (k : ℤ) - 1 ≤
      (M.card : ℤ)) :
    ∃ hrec, (knownSolutionReduction G V₁ V₂ hdisj hunion p₂ hrec).IsOptimalityPreserving := by
  let p₂' := p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm)
  let H := knownSolutionContractedGraph G V₁ V₂ p₂'
  have hrec := exists_perm_of_contractedGraph G hdisj hunion p₂ (fun q₁ q₂ =>
    exists_perm_cut_all_of_matching H
      (knownSolutionContractedGraph_left_right_disjoint G V₁ V₂ p₂') rfl hM hcard q₁ q₂)
  exact ⟨hrec, knownSolutionReduction_isOptimalityPreserving G hdisj hunion hpos p₂ h₂ hrec⟩

end Papers.arxiv_2607_03281

