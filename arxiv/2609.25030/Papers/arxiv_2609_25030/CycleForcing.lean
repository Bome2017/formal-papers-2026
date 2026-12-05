module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Feng, Lu Lu, Tingzeng Wu, "Spectral
   extremal hypergraphs without long Berge cycles", arXiv:2609.25030,
   https://arxiv.org/abs/2609.25030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_25030/README.md.
-/

public import Papers.arxiv_2609_25030.Defs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle-Forcing Lemmas and Structural Perron-Weight Comparisons

This module formalizes the cycle-forcing structural lemmas and the Perron-weight comparison bounds
used in the proof of the exact spectral extremal theorem in Lihua Feng, Lu Lu, and Tingzeng Wu,
*Spectral extremal hypergraphs without long Berge cycles* (`arXiv:2609.25030v1`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25030.exists_core_link_edge`,
  `Papers.arxiv_2609_25030.exists_distinct_core_link_edges`,
  `Papers.arxiv_2609_25030.core_link_edge_ne_of_ne`,
  `Papers.arxiv_2609_25030.exceptional_edge_ne_core_link_edge`: realization of single and paired
  core-to-good-vertex incidences by distinct hyperedges meeting the outside set only at the good
  vertex.
- `Papers.arxiv_2609_25030.badGoodBipartiteAdj`, `Papers.arxiv_2609_25030.badGoodNeighbors`,
  `Papers.arxiv_2609_25030.exceptionalEdges`, `Papers.arxiv_2609_25030.badExceptionalEdges`,
  `Papers.arxiv_2609_25030.allGoodExceptionalEdges`: auxiliary bad-good bipartite neighborhood
  and exceptional hyperedge families $\mathcal{D}$, $\mathcal{D}_B$, and $D_G$.
- `Papers.arxiv_2609_25030.cycle_forcing_odd_good_le_one`,
  `Papers.arxiv_2609_25030.allGoodExceptionalEdges_eq_empty_of_odd`,
  `Papers.arxiv_2609_25030.cycle_forcing_bipartite_degree_le_odd`,
  `Papers.arxiv_2609_25030.cycle_forcing_bipartite_degree_le_even`,
  `Papers.arxiv_2609_25030.cycle_forcing_bipartite_degree_le`,
  `Papers.arxiv_2609_25030.cycle_forcing_even_all_good_pair`: the three parts of the
  cycle-forcing lemma constraining good-vertex intersections, bad-good bipartite degrees, and
  all-good exceptional outside pairs.
- `Papers.arxiv_2609_25030.sum_image_insert_pair_vertProd`,
  `Papers.arxiv_2609_25030.bad_exceptional_weight_bound`,
  `Papers.arxiv_2609_25030.missing_base_weight_bound`,
  `Papers.arxiv_2609_25030.good_exceptional_weight_comparison`,
  `Papers.arxiv_2609_25030.good_exceptional_weight_le`,
  `Papers.arxiv_2609_25030.good_exceptional_weight_eq_iff`,
  `Papers.arxiv_2609_25030.rayleigh_difference_odd`,
  `Papers.arxiv_2609_25030.rayleigh_difference_even`: Perron-weight upper and lower bounds for
  exceptional and missing base hyperedges and the unified Rayleigh-quotient difference identities.

## Source correspondence

- Section 4 (`SpectraForbiddenLong0819.tex`, lines 979–997): core-link realization and hyperedge
  distinctness.
- Section 4, Lemma 4.1 (`SpectraForbiddenLong0819.tex`, lines 999–1097): cycle-forcing bounds in
  the odd and even cases.
- Section 4, Eqs. (29)–(32) (`SpectraForbiddenLong0819.tex`, lines 1149–1256): exceptional
  hyperedge decomposition and Perron-weight comparisons.
-/

public section

namespace Papers.arxiv_2609_25030

open Finset SimpleGraph TauCeti

/-! ### Core-link hyperedge realization and automatic distinctness -/

section CoreLinkRealization

variable {r : ℕ} {V : Type*}

private lemma insert_sdiff_eq_singleton [DecidableEq V] {S F : Finset V} {g : V}
    (hg : g ∉ S) (hF : F ⊆ S) : insert g F \ S = {g} := by
  ext z
  simp only [mem_sdiff, mem_insert, mem_singleton]
  exact ⟨fun ⟨hz, hzS⟩ ↦ hz.resolve_right fun hFz ↦ hzS (hF hFz),
    fun hzg ↦ ⟨Or.inl hzg, hzg ▸ hg⟩⟩

/-- For `2 ≤ r` and `r ≤ #S`, every good vertex `g ∈ goodVerts H S` and core vertex `a ∈ S` lie in
a core-link hyperedge `insert g F ∈ H.edges` with `F ∈ S.powersetCard (r - 1)`, `a ∈ F`, and
`insert g F \ S = {g}`. -/
theorem exists_core_link_edge (hr : 2 ≤ r) [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {S : Finset V} (hS : r ≤ #S) {g a : V}
    (hg : g ∈ goodVerts H S) (ha : a ∈ S) :
    ∃ F ∈ S.powersetCard (r - 1),
      a ∈ F ∧ insert g F ∈ H.edges ∧ insert g F \ S = {g} := by
  rcases mem_goodVerts_iff.mp hg with ⟨hgS, hlink⟩
  obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq
    (by rw [card_erase_of_mem ha]; omega : r - 2 ≤ #(S.erase a))
  have haE : a ∉ E := fun h ↦ notMem_erase a S (hEsub h)
  have hFsub : insert a E ⊆ S := insert_subset ha (hEsub.trans (erase_subset a S))
  have hFmem : insert a E ∈ S.powersetCard (r - 1) :=
    mem_powersetCard.mpr ⟨hFsub, by rw [card_insert_of_notMem haE, hEcard]; omega⟩
  exact ⟨insert a E, hFmem, mem_insert_self a E,
    ((mem_restrictedLink_edges_iff_of_notMem hgS).mp (hlink ▸ hFmem)).2,
    insert_sdiff_eq_singleton hgS hFsub⟩

/-- For `3 ≤ r` and `r ≤ #S`, every good vertex `g ∈ goodVerts H S` and pair of (not necessarily
distinct) core vertices `a, b ∈ S` have distinct `(r - 1)`-subsets `F₁, F₂` of `S` with `a ∈ F₁`
and `b ∈ F₂` yielding distinct hyperedges `insert g F₁, insert g F₂ ∈ H.edges` whose outside part
is `{g}`. -/
theorem exists_distinct_core_link_edges (hr : 3 ≤ r) [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {S : Finset V} (hS : r ≤ #S) {g a b : V}
    (hg : g ∈ goodVerts H S) (ha : a ∈ S) (hb : b ∈ S) :
    ∃ F₁ ∈ S.powersetCard (r - 1), ∃ F₂ ∈ S.powersetCard (r - 1),
      F₁ ≠ F₂ ∧ a ∈ F₁ ∧ b ∈ F₂ ∧
        insert g F₁ ∈ H.edges ∧ insert g F₂ ∈ H.edges ∧
        insert g F₁ ≠ insert g F₂ ∧
        insert g F₁ \ S = {g} ∧ insert g F₂ \ S = {g} := by
  rcases mem_goodVerts_iff.mp hg with ⟨hgS, hlink⟩
  suffices hF : ∃ F₁ ∈ S.powersetCard (r - 1), ∃ F₂ ∈ S.powersetCard (r - 1),
      F₁ ≠ F₂ ∧ a ∈ F₁ ∧ b ∈ F₂ by
    rcases hF with ⟨F₁, hF₁, F₂, hF₂, hne, ha₁, hb₂⟩
    have hF₁sub : F₁ ⊆ S := (mem_powersetCard.mp hF₁).1
    have hF₂sub : F₂ ⊆ S := (mem_powersetCard.mp hF₂).1
    have hins_ne : insert g F₁ ≠ insert g F₂ := fun hEq ↦ hne <| by
      have h1 := congrArg (·.erase g) hEq
      rwa [erase_insert (fun h ↦ hgS (hF₁sub h)), erase_insert (fun h ↦ hgS (hF₂sub h))] at h1
    exact ⟨F₁, hF₁, F₂, hF₂, hne, ha₁, hb₂,
      ((mem_restrictedLink_edges_iff_of_notMem hgS).mp (hlink ▸ hF₁)).2,
      ((mem_restrictedLink_edges_iff_of_notMem hgS).mp (hlink ▸ hF₂)).2, hins_ne,
      insert_sdiff_eq_singleton hgS hF₁sub, insert_sdiff_eq_singleton hgS hF₂sub⟩
  by_cases hab : a = b
  · subst hab
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq
      (by rw [card_erase_of_mem ha]; omega : r - 1 ≤ #(S.erase a))
    obtain ⟨u, huT, v, hvT, huv⟩ := one_lt_card.mp (by omega : 1 < #T)
    have haT : a ∉ T := fun h ↦ notMem_erase a S (hTsub h)
    have hmk : ∀ {w : V}, w ∈ T → insert a (T.erase w) ∈ S.powersetCard (r - 1) := fun hw ↦
      mem_powersetCard.mpr ⟨insert_subset ha ((erase_subset _ T).trans (hTsub.trans
          (erase_subset a S))),
        by rw [card_insert_of_notMem (fun h ↦ haT (erase_subset _ T h)),
            card_erase_of_mem hw, hTcard]; omega⟩
    have hne : insert a (T.erase u) ≠ insert a (T.erase v) := fun hEq ↦ by
      have hv_mem : v ∈ insert a (T.erase v) :=
        hEq ▸ mem_insert_of_mem (mem_erase.mpr ⟨huv.symm, hvT⟩)
      rcases mem_insert.mp hv_mem with rfl | hvE₂
      · exact haT hvT
      · exact notMem_erase v T hvE₂
    exact ⟨insert a (T.erase u), hmk huT, insert a (T.erase v), hmk hvT,
      hne, mem_insert_self a _, mem_insert_self a _⟩
  · obtain ⟨F₁, hF₁, ha₁, _, _⟩ := exists_core_link_edge (by omega) hS hg ha
    have hb_er : b ∈ S.erase a := mem_erase.mpr ⟨Ne.symm hab, hb⟩
    have hcard_ab : r - 2 ≤ #((S.erase a).erase b) := by
      rw [card_erase_of_mem hb_er, card_erase_of_mem ha]; omega
    obtain ⟨E₂, hE₂sub, hE₂card⟩ := exists_subset_card_eq hcard_ab
    have hF₂_er : insert b E₂ ⊆ S.erase a :=
      insert_subset hb_er (hE₂sub.trans (erase_subset b (S.erase a)))
    have hF₂ : insert b E₂ ∈ S.powersetCard (r - 1) :=
      mem_powersetCard.mpr ⟨hF₂_er.trans (erase_subset a S),
        by rw [card_insert_of_notMem (fun h ↦ notMem_erase b _ (hE₂sub h)), hE₂card]; omega⟩
    exact ⟨F₁, hF₁, insert b E₂, hF₂, fun hEq ↦ notMem_erase a S (hF₂_er (hEq ▸ ha₁)),
      ha₁, mem_insert_self b E₂⟩

/-- Core-link hyperedges associated with distinct outside vertices are distinct. -/
theorem core_link_edge_ne_of_ne [DecidableEq V] {S F₁ F₂ : Finset V} {g₁ g₂ : V}
    (hg₁ : g₁ ∉ S) (hg₂ : g₂ ∉ S) (hF₁ : F₁ ⊆ S) (hF₂ : F₂ ⊆ S) (hne : g₁ ≠ g₂) :
    insert g₁ F₁ ≠ insert g₂ F₂ := by
  intro hEq
  have hs := congrArg (· \ S) hEq
  rw [insert_sdiff_eq_singleton hg₁ hF₁, insert_sdiff_eq_singleton hg₂ hF₂, singleton_inj] at hs
  exact hne hs

/-- Any hyperedge with at least two vertices outside `S` is distinct from every core-link
hyperedge `insert g F` (`g ∉ S`, `F ⊆ S`). -/
theorem exceptional_edge_ne_core_link_edge [DecidableEq V] {S F e : Finset V} {g : V}
    (he : 2 ≤ #(e \ S)) (hg : g ∉ S) (hF : F ⊆ S) : e ≠ insert g F := by
  intro hEq
  rw [hEq, insert_sdiff_eq_singleton hg hF, card_singleton] at he
  omega

end CoreLinkRealization

/-! ### Auxiliary bad-good bipartite neighborhood and exceptional hyperedge families -/

section ExceptionalFamilies

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Adjacency relation of the auxiliary bipartite graph between `badVerts H S` and
`goodVerts H S`, joining `b` and `g` when some hyperedge `e ∈ H.edges` with `2 ≤ #(e \ S)`
contains both `b` and `g`. -/
def badGoodBipartiteAdj (H : UniformHypergraph r V) (S : Finset V) (b g : V) : Prop :=
  b ∈ badVerts H S ∧ g ∈ goodVerts H S ∧ ∃ e ∈ H.edges, b ∈ e ∧ g ∈ e ∧ 2 ≤ #(e \ S)

lemma badGoodBipartiteAdj_def (H : UniformHypergraph r V) (S : Finset V) (b g : V) :
    badGoodBipartiteAdj H S b g =
      (b ∈ badVerts H S ∧ g ∈ goodVerts H S ∧ ∃ e ∈ H.edges, b ∈ e ∧ g ∈ e ∧ 2 ≤ #(e \ S)) := by
  rfl

@[simp, grind =]
lemma badGoodBipartiteAdj_iff {H : UniformHypergraph r V} {S : Finset V} {b g : V} :
    badGoodBipartiteAdj H S b g ↔
      b ∈ badVerts H S ∧ g ∈ goodVerts H S ∧ ∃ e ∈ H.edges, b ∈ e ∧ g ∈ e ∧ 2 ≤ #(e \ S) := by
  rfl

/-- Neighborhood of `b` inside `goodVerts H S` in the auxiliary bipartite graph: good vertices `g`
lying together with `b` in some hyperedge `e ∈ H.edges` with `2 ≤ #(e \ S)`. -/
def badGoodNeighbors (H : UniformHypergraph r V) (S : Finset V) (b : V) : Finset V :=
  (goodVerts H S).filter fun g ↦ ∃ e ∈ H.edges, b ∈ e ∧ g ∈ e ∧ 2 ≤ #(e \ S)

lemma badGoodNeighbors_def (H : UniformHypergraph r V) (S : Finset V) (b : V) :
    badGoodNeighbors H S b =
      (goodVerts H S).filter fun g ↦ ∃ e ∈ H.edges, b ∈ e ∧ g ∈ e ∧ 2 ≤ #(e \ S) := by rfl

@[simp, grind =]
lemma mem_badGoodNeighbors_iff {H : UniformHypergraph r V} {S : Finset V} {b g : V} :
    g ∈ badGoodNeighbors H S b ↔
      g ∈ goodVerts H S ∧ ∃ e ∈ H.edges, b ∈ e ∧ g ∈ e ∧ 2 ≤ #(e \ S) := by
  simp [badGoodNeighbors_def]

lemma badGoodBipartiteAdj_iff_mem_badGoodNeighbors {H : UniformHypergraph r V} {S : Finset V}
    {b g : V} :
    badGoodBipartiteAdj H S b g ↔ b ∈ badVerts H S ∧ g ∈ badGoodNeighbors H S b := by
  rw [badGoodBipartiteAdj_iff, mem_badGoodNeighbors_iff]

/-- Exceptional hyperedges $\mathcal{D} = E(\mathcal{H}) \setminus E(\mathcal{S}_{n,s}^{(r)})$
containing at least two vertices outside `S`. -/
def exceptionalEdges (H : UniformHypergraph r V) (S : Finset V) : Finset (Finset V) :=
  H.edges \ (oddCandidateOn r S).edges

lemma exceptionalEdges_def (H : UniformHypergraph r V) (S : Finset V) :
    exceptionalEdges H S = H.edges \ (oddCandidateOn r S).edges := by rfl

@[simp, grind =]
lemma mem_exceptionalEdges_iff {H : UniformHypergraph r V} {S e : Finset V} :
    e ∈ exceptionalEdges H S ↔ e ∈ H.edges ∧ 2 ≤ #(e \ S) := by
  rw [exceptionalEdges_def, mem_sdiff, mem_oddCandidateOn_edges_iff]
  exact ⟨fun ⟨he, hnot⟩ ↦ ⟨he, by have := H.edge_card e he; omega⟩,
    fun ⟨he, h2⟩ ↦ ⟨he, fun ⟨_, hle⟩ ↦ by omega⟩⟩

/-- Bad exceptional hyperedges $\mathcal{D}_B = \{e \in \mathcal{D} : e \cap B \ne \varnothing\}$
meeting `badVerts H S`. -/
def badExceptionalEdges (H : UniformHypergraph r V) (S : Finset V) : Finset (Finset V) :=
  (exceptionalEdges H S).filter fun e ↦ (e ∩ badVerts H S).Nonempty

lemma badExceptionalEdges_def (H : UniformHypergraph r V) (S : Finset V) :
    badExceptionalEdges H S =
      (exceptionalEdges H S).filter fun e ↦ (e ∩ badVerts H S).Nonempty := by rfl

@[simp, grind =]
lemma mem_badExceptionalEdges_iff {H : UniformHypergraph r V} {S e : Finset V} :
    e ∈ badExceptionalEdges H S ↔
      e ∈ H.edges ∧ 2 ≤ #(e \ S) ∧ (e ∩ badVerts H S).Nonempty := by
  rw [badExceptionalEdges_def, mem_filter, mem_exceptionalEdges_iff, and_assoc]

/-- All-good exceptional hyperedges $D_G = \{e \in E(\mathcal{H}) : |e \setminus S| \ge 2,\
e \setminus S \subseteq G\}$ whose vertices outside `S` all belong to `goodVerts H S`. -/
def allGoodExceptionalEdges (H : UniformHypergraph r V) (S : Finset V) : Finset (Finset V) :=
  H.edges.filter fun e ↦ 2 ≤ #(e \ S) ∧ e \ S ⊆ goodVerts H S

lemma allGoodExceptionalEdges_def (H : UniformHypergraph r V) (S : Finset V) :
    allGoodExceptionalEdges H S =
      H.edges.filter fun e ↦ 2 ≤ #(e \ S) ∧ e \ S ⊆ goodVerts H S := by rfl

@[simp, grind =]
lemma mem_allGoodExceptionalEdges_iff {H : UniformHypergraph r V} {S e : Finset V} :
    e ∈ allGoodExceptionalEdges H S ↔
      e ∈ H.edges ∧ 2 ≤ #(e \ S) ∧ e \ S ⊆ goodVerts H S := by
  rw [allGoodExceptionalEdges_def, mem_filter]

/-- Removing `badExceptionalEdges H S` from `exceptionalEdges H S` yields precisely
`allGoodExceptionalEdges H S`. -/
@[simp]
theorem exceptionalEdges_sdiff_badExceptionalEdges (H : UniformHypergraph r V) (S : Finset V) :
    exceptionalEdges H S \ badExceptionalEdges H S = allGoodExceptionalEdges H S := by
  ext e
  simp only [mem_sdiff, mem_exceptionalEdges_iff, mem_badExceptionalEdges_iff,
    mem_allGoodExceptionalEdges_iff, not_and]
  constructor
  · rintro ⟨⟨he, h2⟩, hnot⟩
    refine ⟨he, h2, fun z hz ↦ ?_⟩
    rcases mem_sdiff.mp hz with ⟨hze, hzS⟩
    by_contra hzG
    exact hnot he h2 ⟨z, mem_inter.mpr ⟨hze, by
      rw [badVerts_def, mem_sdiff, mem_union]; exact ⟨mem_univ z, not_or.mpr ⟨hzS, hzG⟩⟩⟩⟩
  · rintro ⟨he, h2, hsub⟩
    refine ⟨⟨he, h2⟩, fun _ _ ⟨z, hz⟩ ↦ ?_⟩
    rcases mem_inter.mp hz with ⟨hze, hzB⟩
    have hzG := hsub (mem_sdiff.mpr ⟨hze, (mem_badVerts_iff.mp hzB).1⟩)
    exact (mem_badVerts_iff.mp hzB).2 (mem_goodVerts_iff.mp hzG).2

/-- `badExceptionalEdges H S` and `allGoodExceptionalEdges H S` are disjoint. -/
theorem disjoint_badExceptionalEdges_allGoodExceptionalEdges (H : UniformHypergraph r V)
    (S : Finset V) :
    Disjoint (badExceptionalEdges H S) (allGoodExceptionalEdges H S) := by
  rw [← exceptionalEdges_sdiff_badExceptionalEdges]
  exact disjoint_sdiff_self_right

/-- `exceptionalEdges H S` decomposes into `badExceptionalEdges H S` and
`allGoodExceptionalEdges H S`. -/
theorem exceptionalEdges_eq_union (H : UniformHypergraph r V) (S : Finset V) :
    exceptionalEdges H S = badExceptionalEdges H S ∪ allGoodExceptionalEdges H S := by
  rw [← exceptionalEdges_sdiff_badExceptionalEdges, union_comm, sdiff_union_of_subset]
  exact filter_subset _ _

end ExceptionalFamilies

/-! ### Cycle-forcing bounds in the odd and even parity cases -/

section CycleForcingLemmas

private lemma finRotate_val_eq {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) :
    (finRotate ℓ i).val = if i.val + 1 < ℓ then i.val + 1 else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 3 := ⟨ℓ - 3, by omega⟩
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i.val + 1 = m + 3 by omega, Nat.mod_self]

private lemma containsBerge_of_nat_seq {r : ℕ} {V : Type*} {H : UniformHypergraph r V}
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (vFun : ℕ → V) (eFun : ℕ → Finset V)
    (hv_inj : ∀ i j, i < ℓ → j < ℓ → vFun i = vFun j → i = j)
    (he_mem : ∀ i, i < ℓ → eFun i ∈ H.edges)
    (he_inj : ∀ i j, i < ℓ → j < ℓ → eFun i = eFun j → i = j)
    (hinc : ∀ i, i < ℓ →
      vFun i ∈ eFun i ∧ vFun (if i + 1 < ℓ then i + 1 else 0) ∈ eFun i) :
    H.ContainsBerge (cycleGraph ℓ) := by
  rw [UniformHypergraph.containsBerge_cycleGraph_iff_finRotate hℓ]
  refine ⟨⟨fun i ↦ vFun i.val, fun i j hij ↦ Fin.ext (hv_inj i.val j.val i.isLt j.isLt hij)⟩,
    ⟨fun i ↦ ⟨eFun i.val, he_mem i.val i.isLt⟩,
      fun i j hij ↦ Fin.ext (he_inj i.val j.val i.isLt j.isLt (congrArg Subtype.val hij))⟩,
    fun i ↦ ?_⟩
  change vFun i.val ∈ eFun i.val ∧ vFun (finRotate ℓ i).val ∈ eFun i.val
  rw [finRotate_val_eq hℓ i]
  exact hinc i.val i.isLt

private lemma not_containsBerge_of_longCycleFree {r k ℓ : ℕ} {V : Type*}
    {H : UniformHypergraph r V} (hfree : IsBergeLongCycleFree k H) (h3 : 3 ≤ ℓ) (hkℓ : k ≤ ℓ) :
    ¬ H.ContainsBerge (cycleGraph ℓ) :=
  UniformHypergraph.isBergeFree_iff.mp (isBergeLongCycleFree_iff.mp hfree ℓ h3 hkℓ)

private def altVert {V : Type*} (x g : ℕ → V) (k : ℕ) : V :=
  if k % 2 = 0 then x (k / 2) else g (k / 2)

private def altEdge {V : Type*} (L₁ L₂ : ℕ → Finset V) (k : ℕ) : Finset V :=
  if k % 2 = 0 then L₁ (k / 2) else L₂ (k / 2)

private def seqVert {V : Type*} (m : ℕ) (x g tVert : ℕ → V) (k : ℕ) : V :=
  if k ≤ 2 * m then altVert x g k else tVert (k - (2 * m + 1))

private def seqEdge {V : Type*} (m : ℕ) (L₁ L₂ tEdge : ℕ → Finset V) (k : ℕ) : Finset V :=
  if k < 2 * m then altEdge L₁ L₂ k else tEdge (k - 2 * m)

private def seqTag {V : Type*} (m : ℕ) (g : ℕ → V) (tTag : ℕ → Option V) (k : ℕ) : Option V :=
  if k < 2 * m then some (g (k / 2)) else tTag (k - 2 * m)

private lemma two_le_card_sdiff_of_pair {V : Type*} [DecidableEq V] {S e : Finset V} {a b : V}
    (hae : a ∈ e) (hbe : b ∈ e) (haS : a ∉ S) (hbS : b ∉ S) (hab : a ≠ b) :
    2 ≤ #(e \ S) := by
  have hsub : ({a, b} : Finset V) ⊆ e \ S :=
    insert_subset (mem_sdiff.mpr ⟨hae, haS⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hbe, hbS⟩))
  exact (card_pair hab).symm ▸ card_le_card hsub

private lemma inj_of_sdiff_tags {V : Type*} [DecidableEq V] {S : Finset V} {ℓ : ℕ}
    {eFun : ℕ → Finset V} {tag : ℕ → Option V}
    (hnone : ∀ k < ℓ, tag k = none → 2 ≤ #(eFun k \ S))
    (hsome : ∀ k < ℓ, ∀ w, tag k = some w → eFun k \ S = {w})
    (hinj_none : ∀ k₁ < ℓ, ∀ k₂ < ℓ, tag k₁ = none → tag k₂ = none →
      eFun k₁ = eFun k₂ → k₁ = k₂)
    (hinj_some : ∀ k₁ < ℓ, ∀ k₂ < ℓ, ∀ w, tag k₁ = some w → tag k₂ = some w →
      eFun k₁ = eFun k₂ → k₁ = k₂) :
    ∀ k₁ k₂, k₁ < ℓ → k₂ < ℓ → eFun k₁ = eFun k₂ → k₁ = k₂ := by
  intro k₁ k₂ hk₁ hk₂ hEq
  cases ht₁ : tag k₁ with
  | none =>
    cases ht₂ : tag k₂ with
    | none => exact hinj_none k₁ hk₁ k₂ hk₂ ht₁ ht₂ hEq
    | some w₂ =>
      have h2 := hnone k₁ hk₁ ht₁; rw [hEq, hsome k₂ hk₂ w₂ ht₂, card_singleton] at h2; omega
  | some w₁ =>
    cases ht₂ : tag k₂ with
    | none =>
      have h2 := hnone k₂ hk₂ ht₂; rw [← hEq, hsome k₁ hk₁ w₁ ht₁, card_singleton] at h2; omega
    | some w₂ =>
      have hw : w₁ = w₂ := singleton_inj.mp
        ((hsome k₁ hk₁ w₁ ht₁).symm.trans ((congrArg (· \ S) hEq).trans (hsome k₂ hk₂ w₂ ht₂)))
      subst hw
      exact hinj_some k₁ hk₁ k₂ hk₂ w₁ ht₁ ht₂ hEq

variable {r s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma exists_core_enum {S : Finset V} {m : ℕ} (hm : 1 ≤ m) (hS : #S = m) :
    ∃ x : ℕ → V, (∀ i < m, x i ∈ S) ∧ (∀ i j, i < m → j < m → x i = x j → i = j) := by
  obtain ⟨x₀, _⟩ := card_pos.mp (by omega : 0 < #S)
  let eqv : Fin m ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hS)).symm
  refine ⟨fun i ↦ if hi : i < m then (eqv ⟨i, hi⟩).1 else x₀, fun i hi ↦ ?_,
    fun i j hi hj hEq ↦ ?_⟩
  · simp only [hi, ↓reduceDIte]; exact (eqv ⟨i, hi⟩).2
  · simp only [hi, hj, ↓reduceDIte] at hEq; exact Fin.mk.inj (eqv.injective (Subtype.ext hEq))

omit [Fintype V] [DecidableEq V] in
private lemma exists_good_enum {G forb : Finset V} {m : ℕ} (hm : 1 ≤ m)
    (hcard : m + #forb ≤ #G) :
    ∃ g : ℕ → V, (∀ j < m, g j ∈ G ∧ g j ∉ forb) ∧
      (∀ j₁ < m, ∀ j₂ < m, g j₁ = g j₂ → j₁ = j₂) := by
  classical
  have hsdiff : m ≤ #(G \ forb) := by
    have h1 := card_sdiff_add_card_inter G forb
    have h2 : #(G ∩ forb) ≤ #forb := card_le_card inter_subset_right
    omega
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hsdiff
  obtain ⟨g, hg_mem, hg_inj⟩ := exists_core_enum hm hTcard
  exact ⟨g, fun j hj ↦ mem_sdiff.mp (hTsub (hg_mem j hj)),
    fun j₁ hj₁ j₂ hj₂ h ↦ hg_inj j₁ j₂ hj₁ hj₂ h⟩

private lemma exists_alt_links (hr : 3 ≤ r) {H : UniformHypergraph r V}
    {S : Finset V} (hS : r ≤ #S) {m : ℕ} {x g : ℕ → V}
    (hg : ∀ j < m, g j ∈ goodVerts H S) (hx : ∀ i ≤ m, x i ∈ S)
    (hx_inj : ∀ i₁ ≤ m, ∀ i₂ ≤ m, x i₁ = x i₂ → i₁ = i₂)
    (hg_inj : ∀ j₁ < m, ∀ j₂ < m, g j₁ = g j₂ → j₁ = j₂) :
    ∃ L₁ L₂ : ℕ → Finset V,
      (∀ k < 2 * m, altEdge L₁ L₂ k ∈ H.edges) ∧
      (∀ k < 2 * m, altEdge L₁ L₂ k \ S = {g (k / 2)}) ∧
      (∀ k < 2 * m, altVert x g k ∈ altEdge L₁ L₂ k ∧ altVert x g (k + 1) ∈ altEdge L₁ L₂ k) ∧
      (∀ k₁ < 2 * m, ∀ k₂ < 2 * m, altEdge L₁ L₂ k₁ = altEdge L₁ L₂ k₂ → k₁ = k₂) ∧
      (∀ k₁ ≤ 2 * m, ∀ k₂ ≤ 2 * m, altVert x g k₁ = altVert x g k₂ → k₁ = k₂) := by
  have hex : ∀ j : Fin m, ∃ E₁ E₂ : Finset V,
      E₁ ∈ H.edges ∧ E₂ ∈ H.edges ∧ E₁ ≠ E₂ ∧
        x j.val ∈ E₁ ∧ g j.val ∈ E₁ ∧ g j.val ∈ E₂ ∧ x (j.val + 1) ∈ E₂ ∧
        E₁ \ S = {g j.val} ∧ E₂ \ S = {g j.val} := fun j ↦ by
    obtain ⟨F₁, _, F₂, _, _, hx₁, hx₂, he₁, he₂, hne, hs₁, hs₂⟩ :=
      exists_distinct_core_link_edges hr hS (hg j.val j.isLt)
        (hx j.val (by omega)) (hx (j.val + 1) (by omega))
    exact ⟨insert (g j.val) F₁, insert (g j.val) F₂, he₁, he₂, hne,
      mem_insert_of_mem hx₁, mem_insert_self _ _, mem_insert_self _ _,
      mem_insert_of_mem hx₂, hs₁, hs₂⟩
  choose E₁ E₂ hspec using hex
  let L₁ : ℕ → Finset V := fun j ↦ if hj : j < m then E₁ ⟨j, hj⟩ else ∅
  let L₂ : ℕ → Finset V := fun j ↦ if hj : j < m then E₂ ⟨j, hj⟩ else ∅
  have hL : ∀ j < m, L₁ j ∈ H.edges ∧ L₂ j ∈ H.edges ∧ L₁ j ≠ L₂ j ∧
      x j ∈ L₁ j ∧ g j ∈ L₁ j ∧ g j ∈ L₂ j ∧ x (j + 1) ∈ L₂ j ∧
      L₁ j \ S = {g j} ∧ L₂ j \ S = {g j} := fun j hj ↦ by
    simp only [L₁, L₂, hj, ↓reduceDIte]; exact hspec ⟨j, hj⟩
  have hsdiff : ∀ k < 2 * m, altEdge L₁ L₂ k \ S = {g (k / 2)} := fun k hk ↦ by
    simp only [altEdge]; split_ifs
    · exact (hL (k / 2) (by omega)).2.2.2.2.2.2.2.1
    · exact (hL (k / 2) (by omega)).2.2.2.2.2.2.2.2
  refine ⟨L₁, L₂, fun k hk ↦ ?_, hsdiff, fun k hk ↦ ?_, fun k₁ hk₁ k₂ hk₂ hEq ↦ ?_,
    fun k₁ hk₁ k₂ hk₂ hEq ↦ ?_⟩
  · simp only [altEdge]
    split_ifs <;> [exact (hL (k / 2) (by omega)).1; exact (hL (k / 2) (by omega)).2.1]
  · have hj : k / 2 < m := by omega
    by_cases hpar : k % 2 = 0
    · simp only [altVert, altEdge, hpar, show ¬ (k + 1) % 2 = 0 by omega,
        show (k + 1) / 2 = k / 2 by omega, ↓reduceIte]
      exact ⟨(hL (k / 2) hj).2.2.2.1, (hL (k / 2) hj).2.2.2.2.1⟩
    · simp only [altVert, altEdge, hpar, show (k + 1) % 2 = 0 by omega,
        show (k + 1) / 2 = k / 2 + 1 by omega, ↓reduceIte]
      exact ⟨(hL (k / 2) hj).2.2.2.2.2.1, (hL (k / 2) hj).2.2.2.2.2.2.1⟩
  · have hjEq : k₁ / 2 = k₂ / 2 := hg_inj (k₁ / 2) (by omega) (k₂ / 2) (by omega)
      (singleton_inj.mp
        ((hsdiff k₁ hk₁).symm.trans ((congrArg (· \ S) hEq).trans (hsdiff k₂ hk₂))))
    by_cases hp₁ : k₁ % 2 = 0 <;> by_cases hp₂ : k₂ % 2 = 0
    · omega
    · simp only [altEdge, hp₁, hp₂, ↓reduceIte, hjEq] at hEq
      exact ((hL (k₂ / 2) (by omega)).2.2.1 hEq).elim
    · simp only [altEdge, hp₁, hp₂, ↓reduceIte, hjEq] at hEq
      exact ((hL (k₂ / 2) (by omega)).2.2.1 hEq.symm).elim
    · omega
  · by_cases hp₁ : k₁ % 2 = 0 <;> by_cases hp₂ : k₂ % 2 = 0 <;>
      simp only [altVert, hp₁, hp₂, ↓reduceIte] at hEq
    · have := hx_inj (k₁ / 2) (by omega) (k₂ / 2) (by omega) hEq; omega
    · exact ((mem_goodVerts_iff.mp (hg (k₂ / 2) (by omega))).1
        (hEq ▸ hx (k₁ / 2) (by omega))).elim
    · exact ((mem_goodVerts_iff.mp (hg (k₁ / 2) (by omega))).1
        (hEq.symm ▸ hx (k₂ / 2) (by omega))).elim
    · have := hg_inj (k₁ / 2) (by omega) (k₂ / 2) (by omega) hEq; omega

/-- Unified Berge-cycle assembly from an alternating core-good prefix `x 0, g 0, ..., x m` of
length `2 * m` and a tail of `t` vertices and `t + 1` hyperedges closing back to `x 0`. -/
private lemma containsBerge_of_alt_and_tail (hr : 3 ≤ r) {H : UniformHypergraph r V}
    {S : Finset V} (hSr : r ≤ #S) {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) {x g : ℕ → V}
    (hg : ∀ j < m, g j ∈ goodVerts H S) (hx : ∀ i ≤ m, x i ∈ S)
    (hx_inj : ∀ i₁ ≤ m, ∀ i₂ ≤ m, x i₁ = x i₂ → i₁ = i₂)
    (hg_inj : ∀ j₁ < m, ∀ j₂ < m, g j₁ = g j₂ → j₁ = j₂)
    (tVert : ℕ → V) (tEdge : ℕ → Finset V) (tTag : ℕ → Option V)
    (htVert_inj : ∀ p₁ < t, ∀ p₂ < t, tVert p₁ = tVert p₂ → p₁ = p₂)
    (htVert_disj_x : ∀ i ≤ m, ∀ p < t, x i ≠ tVert p)
    (htVert_disj_g : ∀ j < m, ∀ p < t, g j ≠ tVert p)
    (htEdge_mem : ∀ q < t + 1, tEdge q ∈ H.edges)
    (htEdge_first : x m ∈ tEdge 0 ∧ tVert 0 ∈ tEdge 0)
    (htEdge_mid : ∀ p, p + 1 < t → tVert p ∈ tEdge (p + 1) ∧ tVert (p + 1) ∈ tEdge (p + 1))
    (htEdge_last : tVert (t - 1) ∈ tEdge t ∧ x 0 ∈ tEdge t)
    (htTag_none : ∀ q < t + 1, tTag q = none → 2 ≤ #(tEdge q \ S))
    (htTag_some : ∀ q < t + 1, ∀ w, tTag q = some w → tEdge q \ S = {w} ∧ ∀ j < m, g j ≠ w)
    (htTag_inj : ∀ q₁ < t + 1, ∀ q₂ < t + 1,
      tTag q₁ = tTag q₂ → tEdge q₁ = tEdge q₂ → q₁ = q₂) :
    H.ContainsBerge (cycleGraph (2 * m + 1 + t)) := by
  obtain ⟨L₁, L₂, hL_mem, hL_sdiff, hL_inc, hL_inj, halt_inj⟩ :=
    exists_alt_links hr hSr hg hx hx_inj hg_inj
  have halt_disj : ∀ k ≤ 2 * m, ∀ p < t, altVert x g k ≠ tVert p := fun k hk p hp ↦ by
    by_cases hpar : k % 2 = 0
    · simp only [altVert, hpar, ↓reduceIte]; exact htVert_disj_x (k / 2) (by omega) p hp
    · simp only [altVert, hpar, ↓reduceIte]; exact htVert_disj_g (k / 2) (by omega) p hp
  have hv_inj : ∀ k₁ k₂, k₁ < 2 * m + 1 + t → k₂ < 2 * m + 1 + t →
      seqVert m x g tVert k₁ = seqVert m x g tVert k₂ → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ hEq
    by_cases h1 : k₁ ≤ 2 * m <;> by_cases h2 : k₂ ≤ 2 * m <;>
      simp only [seqVert, h1, h2, ↓reduceIte] at hEq
    · exact halt_inj k₁ h1 k₂ h2 hEq
    · exact (halt_disj k₁ h1 (k₂ - (2 * m + 1)) (by omega) hEq).elim
    · exact (halt_disj k₂ h2 (k₁ - (2 * m + 1)) (by omega) hEq.symm).elim
    · have := htVert_inj (k₁ - (2 * m + 1)) (by omega) (k₂ - (2 * m + 1)) (by omega) hEq; omega
  have he_inj : ∀ k₁ k₂, k₁ < 2 * m + 1 + t → k₂ < 2 * m + 1 + t →
      seqEdge m L₁ L₂ tEdge k₁ = seqEdge m L₁ L₂ tEdge k₂ → k₁ = k₂ := by
    refine inj_of_sdiff_tags (S := S) (tag := seqTag m g tTag) ?_ ?_ ?_ ?_
    · intro k hk htn
      by_cases h1 : k < 2 * m
      · simp only [seqTag, h1, ↓reduceIte, reduceCtorEq] at htn
      · simp only [seqTag, seqEdge, h1, ↓reduceIte] at htn ⊢
        exact htTag_none (k - 2 * m) (by omega) htn
    · intro k hk w hts
      by_cases h1 : k < 2 * m
      · simp only [seqTag, seqEdge, h1, ↓reduceIte, Option.some.injEq] at hts ⊢
        exact hts ▸ hL_sdiff k h1
      · simp only [seqTag, seqEdge, h1, ↓reduceIte] at hts ⊢
        exact (htTag_some (k - 2 * m) (by omega) w hts).1
    · intro k₁ hk₁ k₂ hk₂ htn₁ htn₂ hEq
      by_cases h1 : k₁ < 2 * m
      · simp only [seqTag, h1, ↓reduceIte, reduceCtorEq] at htn₁
      · by_cases h2 : k₂ < 2 * m
        · simp only [seqTag, h2, ↓reduceIte, reduceCtorEq] at htn₂
        · simp only [seqTag, seqEdge, h1, h2, ↓reduceIte] at htn₁ htn₂ hEq
          have := htTag_inj (k₁ - 2 * m) (by omega) (k₂ - 2 * m) (by omega)
            (htn₁.trans htn₂.symm) hEq
          omega
    · intro k₁ hk₁ k₂ hk₂ w hts₁ hts₂ hEq
      by_cases h1 : k₁ < 2 * m <;> by_cases h2 : k₂ < 2 * m <;>
        simp only [seqTag, seqEdge, h1, h2, ↓reduceIte] at hts₁ hts₂ hEq
      · exact hL_inj k₁ h1 k₂ h2 hEq
      · obtain ⟨rfl⟩ := Option.some.inj hts₁
        exact ((htTag_some (k₂ - 2 * m) (by omega) _ hts₂).2 (k₁ / 2) (by omega) rfl).elim
      · obtain ⟨rfl⟩ := Option.some.inj hts₂
        exact ((htTag_some (k₁ - 2 * m) (by omega) _ hts₁).2 (k₂ / 2) (by omega) rfl).elim
      · have := htTag_inj (k₁ - 2 * m) (by omega) (k₂ - 2 * m) (by omega)
          (hts₁.trans hts₂.symm) hEq
        omega
  refine containsBerge_of_nat_seq (by omega) (seqVert m x g tVert) (seqEdge m L₁ L₂ tEdge)
    hv_inj (fun k hk ↦ ?_) he_inj (fun k hk ↦ ?_)
  · by_cases h1 : k < 2 * m
    · simp only [seqEdge, h1, ↓reduceIte]; exact hL_mem k h1
    · simp only [seqEdge, h1, ↓reduceIte]; exact htEdge_mem (k - 2 * m) (by omega)
  · by_cases h1 : k < 2 * m
    · simp only [seqVert, seqEdge, h1, show k ≤ 2 * m by omega, show k + 1 ≤ 2 * m by omega,
        show k + 1 < 2 * m + 1 + t by omega, ↓reduceIte]
      exact hL_inc k h1
    · by_cases h2 : k = 2 * m
      · subst h2
        have hv1 : seqVert m x g tVert (2 * m) = x m := by
          simp only [seqVert, le_refl, ↓reduceIte, altVert, Nat.mul_mod_right,
            Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
        simp only [show 2 * m + 1 < 2 * m + 1 + t by omega, ↓reduceIte]
        rw [hv1]
        simp only [seqVert, show ¬ 2 * m + 1 ≤ 2 * m by omega, seqEdge, lt_irrefl,
          Nat.sub_self, ↓reduceIte]
        exact htEdge_first
      · by_cases hk1_lt : k + 1 < 2 * m + 1 + t
        · simp only [seqVert, seqEdge, h1, show ¬ k ≤ 2 * m by omega, hk1_lt,
            show ¬ k + 1 ≤ 2 * m by omega, show (k + 1) - (2 * m + 1) = (k - (2 * m + 1)) + 1 by
              omega, show k - 2 * m = (k - (2 * m + 1)) + 1 by omega, ↓reduceIte]
          exact htEdge_mid (k - (2 * m + 1)) (by omega)
        · have hk_eq : k = 2 * m + t := by omega
          subst hk_eq
          have hv0 : seqVert m x g tVert 0 = x 0 := by
            simp only [seqVert, Nat.zero_le, ↓reduceIte, altVert, Nat.zero_mod, Nat.zero_div]
          simp only [hk1_lt, ↓reduceIte]
          rw [hv0]
          simp only [seqVert, seqEdge, h1, show ¬ 2 * m + t ≤ 2 * m by omega,
            show (2 * m + t) - (2 * m + 1) = t - 1 by omega,
            show (2 * m + t) - 2 * m = t by omega, ↓reduceIte]
          exact htEdge_last

private lemma containsBerge_odd_of_good_pair (hr : 3 ≤ r) (hrs : r ≤ s)
    {H : UniformHypergraph r V} {S : Finset V} (hS : #S = s)
    (hG : s + 2 * r ≤ #(goodVerts H S)) {e : Finset V} (he : e ∈ H.edges)
    {u v : V} (hue : u ∈ e) (hve : v ∈ e) (huG : u ∈ goodVerts H S)
    (hvG : v ∈ goodVerts H S) (huv : u ≠ v) :
    H.ContainsBerge (cycleGraph (2 * s + 1)) := by
  have hSr : r ≤ #S := hS ▸ hrs
  obtain ⟨x, hxS, hx_inj⟩ := exists_core_enum (by omega) hS
  have hforb : (s - 1) + #({u, v} : Finset V) ≤ #(goodVerts H S) := by rw [card_pair huv]; omega
  obtain ⟨g, hg_mem, hg_inj⟩ :=
    exists_good_enum (G := goodVerts H S) (forb := {u, v}) (m := s - 1) (by omega) hforb
  obtain ⟨Fu, _, hxu, hEu, hEu_sdiff⟩ :=
    exists_core_link_edge (by omega) hSr huG (hxS (s - 1) (by omega))
  obtain ⟨Fv, _, hxv, hEv, hEv_sdiff⟩ :=
    exists_core_link_edge (by omega) hSr hvG (hxS 0 (by omega))
  have huS : u ∉ S := (mem_goodVerts_iff.mp huG).1
  have hvS : v ∉ S := (mem_goodVerts_iff.mp hvG).1
  let tVert : ℕ → V | 0 => u | _ => v
  let tEdge : ℕ → Finset V | 0 => insert u Fu | 1 => e | _ => insert v Fv
  let tTag : ℕ → Option V | 0 => some u | 1 => none | _ => some v
  rw [show 2 * s + 1 = 2 * (s - 1) + 1 + 2 by omega]
  refine containsBerge_of_alt_and_tail hr hSr (by omega) (by omega)
    (fun j hj ↦ (hg_mem j hj).1) (fun i hi ↦ hxS i (by omega))
    (fun i₁ hi₁ i₂ hi₂ h ↦ hx_inj i₁ i₂ (by omega) (by omega) h) hg_inj tVert tEdge tTag
    ?_ ?_ ?_ ?_ ⟨mem_insert_of_mem hxu, mem_insert_self u Fu⟩ ?_
    ⟨mem_insert_self v Fv, mem_insert_of_mem hxv⟩ ?_ ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ h
    rcases (by omega : p₁ = 0 ∨ p₁ = 1) with rfl | rfl <;>
      rcases (by omega : p₂ = 0 ∨ p₂ = 1) with rfl | rfl <;>
      dsimp only [tVert] at h <;> first | rfl | exact absurd h huv | exact absurd h.symm huv
  · intro i hi p hp h
    have hx_mem : x i ∈ S := hxS i (by omega)
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> simp only [tVert] at h
    · exact huS (h ▸ hx_mem)
    · exact hvS (h ▸ hx_mem)
  · intro j hj p hp h
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;>
      (simp only [tVert] at h; exact (hg_mem j hj).2 (h ▸ by simp))
  · intro q hq; rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;> assumption
  · intro p hp
    have hp0 : p = 0 := by omega
    subst hp0; exact ⟨hue, hve⟩
  · intro q hq ht
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;>
      simp only [tTag, reduceCtorEq] at ht
    exact two_le_card_sdiff_of_pair hue hve huS hvS huv
  · intro q hq w ht
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;>
      simp only [tTag, Option.some.injEq, reduceCtorEq] at ht <;> subst ht
    · exact ⟨hEu_sdiff, fun j hj h ↦ (hg_mem j hj).2 (h ▸ by simp)⟩
    · exact ⟨hEv_sdiff, fun j hj h ↦ (hg_mem j hj).2 (h ▸ by simp)⟩
  · intro q₁ hq₁ q₂ hq₂ ht _
    rcases (by omega : q₁ = 0 ∨ q₁ = 1 ∨ q₁ = 2) with rfl | rfl | rfl <;>
      rcases (by omega : q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2) with rfl | rfl | rfl <;>
      simp only [tTag, Option.some.injEq, reduceCtorEq] at ht <;>
      first | rfl | exact absurd ht huv | exact absurd ht.symm huv

private lemma containsBerge_even_of_shared_outside_path (hr : 3 ≤ r) (hrs : r ≤ s)
    {H : UniformHypergraph r V} {S : Finset V} (hS : #S = s)
    (hG : s + 2 * r ≤ #(goodVerts H S)) {a b c : V}
    (haG : a ∈ goodVerts H S) (hbS : b ∉ S) (hcG : c ∈ goodVerts H S)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {e₁ e₂ : Finset V} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₁₂ : e₁ ≠ e₂)
    (ha₁ : a ∈ e₁) (hb₁ : b ∈ e₁) (hb₂ : b ∈ e₂) (hc₂ : c ∈ e₂) :
    H.ContainsBerge (cycleGraph (2 * s + 2)) := by
  have hSr : r ≤ #S := hS ▸ hrs
  obtain ⟨x, hxS, hx_inj⟩ := exists_core_enum (by omega) hS
  have hc3 : #({a, b, c} : Finset V) ≤ 3 :=
    (card_insert_le a _).trans (Nat.add_le_add_right ((card_insert_le b _).trans (by simp)) 1)
  have hforb : (s - 1) + #({a, b, c} : Finset V) ≤ #(goodVerts H S) := by omega
  obtain ⟨g, hg_mem, hg_inj⟩ :=
    exists_good_enum (G := goodVerts H S) (forb := {a, b, c}) (m := s - 1) (by omega) hforb
  obtain ⟨Fa, _, hxa, hEa, hEa_sdiff⟩ :=
    exists_core_link_edge (by omega) hSr haG (hxS (s - 1) (by omega))
  obtain ⟨Fc, _, hxc, hEc, hEc_sdiff⟩ :=
    exists_core_link_edge (by omega) hSr hcG (hxS 0 (by omega))
  have haS : a ∉ S := (mem_goodVerts_iff.mp haG).1
  have hcS : c ∉ S := (mem_goodVerts_iff.mp hcG).1
  let tVert : ℕ → V | 0 => a | 1 => b | _ => c
  let tEdge : ℕ → Finset V | 0 => insert a Fa | 1 => e₁ | 2 => e₂ | _ => insert c Fc
  let tTag : ℕ → Option V | 0 => some a | 1 => none | 2 => none | _ => some c
  rw [show 2 * s + 2 = 2 * (s - 1) + 1 + 3 by omega]
  refine containsBerge_of_alt_and_tail hr hSr (by omega) (by omega)
    (fun j hj ↦ (hg_mem j hj).1) (fun i hi ↦ hxS i (by omega))
    (fun i₁ hi₁ i₂ hi₂ h ↦ hx_inj i₁ i₂ (by omega) (by omega) h) hg_inj tVert tEdge tTag
    ?_ ?_ ?_ ?_ ⟨mem_insert_of_mem hxa, mem_insert_self a Fa⟩ ?_
    ⟨mem_insert_self c Fc, mem_insert_of_mem hxc⟩ ?_ ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ h
    rcases (by omega : p₁ = 0 ∨ p₁ = 1 ∨ p₁ = 2) with rfl | rfl | rfl <;>
      rcases (by omega : p₂ = 0 ∨ p₂ = 1 ∨ p₂ = 2) with rfl | rfl | rfl <;>
      dsimp only [tVert] at h <;> first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  · intro i hi p hp h
    have hx_mem : x i ∈ S := hxS i (by omega)
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl <;> simp only [tVert] at h
    · exact haS (h ▸ hx_mem)
    · exact hbS (h ▸ hx_mem)
    · exact hcS (h ▸ hx_mem)
  · intro j hj p hp h
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl <;>
      (simp only [tVert] at h; exact (hg_mem j hj).2 (h ▸ by simp))
  · intro q hq
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;> assumption
  · intro p hp
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · exact ⟨ha₁, hb₁⟩
    · exact ⟨hb₂, hc₂⟩
  · intro q hq ht
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;>
      simp only [tTag, reduceCtorEq] at ht
    · exact two_le_card_sdiff_of_pair ha₁ hb₁ haS hbS hab
    · exact two_le_card_sdiff_of_pair hb₂ hc₂ hbS hcS hbc
  · intro q hq w ht
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;>
      simp only [tTag, Option.some.injEq, reduceCtorEq] at ht <;> subst ht
    · exact ⟨hEa_sdiff, fun j hj h ↦ (hg_mem j hj).2 (h ▸ by simp)⟩
    · exact ⟨hEc_sdiff, fun j hj h ↦ (hg_mem j hj).2 (h ▸ by simp)⟩
  · intro q₁ hq₁ q₂ hq₂ ht he
    rcases (by omega : q₁ = 0 ∨ q₁ = 1 ∨ q₁ = 2 ∨ q₁ = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 ∨ q₂ = 3) with rfl | rfl | rfl | rfl <;>
      simp only [tTag, tEdge, Option.some.injEq, reduceCtorEq] at ht he <;>
      first | rfl | exact absurd ht ‹_› | exact absurd ht.symm ‹_› |
        exact absurd he he₁₂ | exact absurd he.symm he₁₂

private lemma containsBerge_even_of_disjoint_outside_pairs (hr : 3 ≤ r) (hrs : r ≤ s)
    {H : UniformHypergraph r V} {S : Finset V} (hS : #S = s)
    (hG : s + 2 * r ≤ #(goodVerts H S)) {a b c d : V}
    (haG : a ∈ goodVerts H S) (hbG : b ∈ goodVerts H S)
    (hcG : c ∈ goodVerts H S) (hdG : d ∈ goodVerts H S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {e₁ e₂ : Finset V} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₁₂ : e₁ ≠ e₂)
    (ha₁ : a ∈ e₁) (hb₁ : b ∈ e₁) (hc₂ : c ∈ e₂) (hd₂ : d ∈ e₂) :
    H.ContainsBerge (cycleGraph (2 * s + 2)) := by
  have hSr : r ≤ #S := hS ▸ hrs
  obtain ⟨x, hxS, hx_inj⟩ := exists_core_enum (by omega) hS
  have hc4 : #({a, b, c, d} : Finset V) ≤ 4 :=
    (card_insert_le a _).trans (Nat.add_le_add_right ((card_insert_le b _).trans
      (Nat.add_le_add_right ((card_insert_le c _).trans (by simp)) 1)) 1)
  have hforb : (s - 2) + #({a, b, c, d} : Finset V) ≤ #(goodVerts H S) := by omega
  obtain ⟨g, hg_mem, hg_inj⟩ :=
    exists_good_enum (G := goodVerts H S) (forb := {a, b, c, d}) (m := s - 2) (by omega) hforb
  obtain ⟨Fc, _, hxc, hEc, hEc_sdiff⟩ :=
    exists_core_link_edge (by omega) hSr hcG (hxS (s - 2) (by omega))
  obtain ⟨Fd, _, hxd, hEd, hEd_sdiff⟩ :=
    exists_core_link_edge (by omega) hSr hdG (hxS (s - 1) (by omega))
  obtain ⟨Fa, _, hxa, hEa, hEa_sdiff⟩ :=
    exists_core_link_edge (by omega) hSr haG (hxS (s - 1) (by omega))
  obtain ⟨Fb, _, hxb, hEb, hEb_sdiff⟩ :=
    exists_core_link_edge (by omega) hSr hbG (hxS 0 (by omega))
  have haS : a ∉ S := (mem_goodVerts_iff.mp haG).1
  have hbS : b ∉ S := (mem_goodVerts_iff.mp hbG).1
  have hcS : c ∉ S := (mem_goodVerts_iff.mp hcG).1
  have hdS : d ∉ S := (mem_goodVerts_iff.mp hdG).1
  have hxsS : x (s - 1) ∈ S := hxS (s - 1) (by omega)
  have hxc_ne : x (s - 1) ≠ c := fun h ↦ hcS (h ▸ hxsS)
  have hxd_ne : x (s - 1) ≠ d := fun h ↦ hdS (h ▸ hxsS)
  have hxa_ne : x (s - 1) ≠ a := fun h ↦ haS (h ▸ hxsS)
  have hxb_ne : x (s - 1) ≠ b := fun h ↦ hbS (h ▸ hxsS)
  let tVert : ℕ → V | 0 => c | 1 => d | 2 => x (s - 1) | 3 => a | _ => b
  let tEdge : ℕ → Finset V
    | 0 => insert c Fc | 1 => e₂ | 2 => insert d Fd
    | 3 => insert a Fa | 4 => e₁ | _ => insert b Fb
  let tTag : ℕ → Option V
    | 0 => some c | 1 => none | 2 => some d | 3 => some a | 4 => none | _ => some b
  rw [show 2 * s + 2 = 2 * (s - 2) + 1 + 5 by omega]
  refine containsBerge_of_alt_and_tail hr hSr (by omega) (by omega)
    (fun j hj ↦ (hg_mem j hj).1) (fun i hi ↦ hxS i (by omega))
    (fun i₁ hi₁ i₂ hi₂ h ↦ hx_inj i₁ i₂ (by omega) (by omega) h) hg_inj tVert tEdge tTag
    ?_ ?_ ?_ ?_ ⟨mem_insert_of_mem hxc, mem_insert_self c Fc⟩ ?_
    ⟨mem_insert_self b Fb, mem_insert_of_mem hxb⟩ ?_ ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ h
    rcases (by omega : p₁ = 0 ∨ p₁ = 1 ∨ p₁ = 2 ∨ p₁ = 3 ∨ p₁ = 4) with
      rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : p₂ = 0 ∨ p₂ = 1 ∨ p₂ = 2 ∨ p₂ = 3 ∨ p₂ = 4) with
      rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [tVert] at h <;> first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  · intro i hi p hp h
    have hx_mem : x i ∈ S := hxS i (by omega)
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) with
      rfl | rfl | rfl | rfl | rfl <;> simp only [tVert] at h
    · exact hcS (h ▸ hx_mem)
    · exact hdS (h ▸ hx_mem)
    · have := hx_inj i (s - 1) (by omega) (by omega) h; omega
    · exact haS (h ▸ hx_mem)
    · exact hbS (h ▸ hx_mem)
  · intro j hj p hp h
    have hgn := (hg_mem j hj).2
    have hgS : g j ∉ S := (mem_goodVerts_iff.mp (hg_mem j hj).1).1
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) with
      rfl | rfl | rfl | rfl | rfl <;> simp only [tVert] at h
    · exact hgn (h ▸ by simp)
    · exact hgn (h ▸ by simp)
    · exact hgS (h ▸ hxsS)
    · exact hgn (h ▸ by simp)
    · exact hgn (h ▸ by simp)
  · intro q hq
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro p hp
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
    · exact ⟨hc₂, hd₂⟩
    · exact ⟨mem_insert_self d Fd, mem_insert_of_mem hxd⟩
    · exact ⟨mem_insert_of_mem hxa, mem_insert_self a Fa⟩
    · exact ⟨ha₁, hb₁⟩
  · intro q hq ht
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [tTag, reduceCtorEq] at ht
    · exact two_le_card_sdiff_of_pair hc₂ hd₂ hcS hdS hcd
    · exact two_le_card_sdiff_of_pair ha₁ hb₁ haS hbS hab
  · intro q hq w ht
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [tTag, Option.some.injEq, reduceCtorEq] at ht <;> subst ht
    · exact ⟨hEc_sdiff, fun j hj h ↦ (hg_mem j hj).2 (h ▸ by simp)⟩
    · exact ⟨hEd_sdiff, fun j hj h ↦ (hg_mem j hj).2 (h ▸ by simp)⟩
    · exact ⟨hEa_sdiff, fun j hj h ↦ (hg_mem j hj).2 (h ▸ by simp)⟩
    · exact ⟨hEb_sdiff, fun j hj h ↦ (hg_mem j hj).2 (h ▸ by simp)⟩
  · intro q₁ hq₁ q₂ hq₂ ht he
    rcases (by omega : q₁ = 0 ∨ q₁ = 1 ∨ q₁ = 2 ∨ q₁ = 3 ∨ q₁ = 4 ∨ q₁ = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 ∨ q₂ = 3 ∨ q₂ = 4 ∨ q₂ = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [tTag, tEdge, Option.some.injEq, reduceCtorEq] at ht he <;>
    first | rfl | exact absurd ht ‹_› | exact absurd ht.symm ‹_› |
      exact absurd he he₁₂ | exact absurd he.symm he₁₂

/-- **Cycle-forcing bound (odd parity, good-vertex intersection)**: for `3 ≤ r`, `r ≤ s`,
`#S = s`, and `s + 2 * r ≤ #(goodVerts H S)`, if `H` is Berge-$C_{\ge 2s+1}$-free, then every
hyperedge of `H` contains at most one vertex of `goodVerts H S`. -/
theorem cycle_forcing_odd_good_le_one (hr : 3 ≤ r) (hrs : r ≤ s)
    {H : UniformHypergraph r V} (hfree : IsBergeLongCycleFree (2 * s + 1) H)
    {S : Finset V} (hS : #S = s) (hG : s + 2 * r ≤ #(goodVerts H S)) :
    ∀ e ∈ H.edges, #(e ∩ goodVerts H S) ≤ 1 := by
  intro e he
  by_contra hlt
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < #(e ∩ goodVerts H S))
  rcases mem_inter.mp hu with ⟨hue, huG⟩
  rcases mem_inter.mp hv with ⟨hve, hvG⟩
  exact not_containsBerge_of_longCycleFree hfree (by omega) le_rfl
    (containsBerge_odd_of_good_pair hr hrs hS hG he hue hve huG hvG huv)

/-- In the odd parity case `k = 2 * s + 1`, `allGoodExceptionalEdges H S` is empty under the
hypotheses of the cycle-forcing bound. -/
theorem allGoodExceptionalEdges_eq_empty_of_odd (hr : 3 ≤ r) (hrs : r ≤ s)
    {H : UniformHypergraph r V} (hfree : IsBergeLongCycleFree (2 * s + 1) H)
    {S : Finset V} (hS : #S = s) (hG : s + 2 * r ≤ #(goodVerts H S)) :
    allGoodExceptionalEdges H S = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro e he
  rcases mem_allGoodExceptionalEdges_iff.mp he with ⟨heH, h2, hsub⟩
  have hle1 := cycle_forcing_odd_good_le_one hr hrs hfree hS hG e heH
  have hc := card_le_card (fun z hz ↦ mem_inter.mpr ⟨(mem_sdiff.mp hz).1, hsub hz⟩ :
    e \ S ⊆ e ∩ goodVerts H S)
  omega

/-- **Cycle-forcing bound (bad-good bipartite degree, odd parity)**: if `H` is
Berge-$C_{\ge 2s+1}$-free, then every bad vertex `b ∈ badVerts H S` has at most `1` neighbor in
`badGoodNeighbors H S b`. -/
theorem cycle_forcing_bipartite_degree_le_odd (hr : 3 ≤ r) (hrs : r ≤ s)
    {H : UniformHypergraph r V} (hfree : IsBergeLongCycleFree (2 * s + 1) H)
    {S : Finset V} (hS : #S = s) (hG : s + 2 * r ≤ #(goodVerts H S)) :
    ∀ b ∈ badVerts H S, #(badGoodNeighbors H S b) ≤ 1 := by
  intro b hb
  by_contra hlt
  obtain ⟨g, hg, h, hh, hgh⟩ := one_lt_card.mp (by omega : 1 < #(badGoodNeighbors H S b))
  rcases mem_badGoodNeighbors_iff.mp hg with ⟨hgG, e, he, hbe, hge, _⟩
  rcases mem_badGoodNeighbors_iff.mp hh with ⟨hhG, f, hf, hbf, hhf, _⟩
  have hef : e ≠ f := fun hEq ↦ by
    subst hEq
    have hle1 := cycle_forcing_odd_good_le_one hr hrs hfree hS hG e he
    have hc : 2 ≤ #(e ∩ goodVerts H S) := (card_pair hgh).symm ▸ card_le_card
      (insert_subset (mem_inter.mpr ⟨hge, hgG⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hhf, hhG⟩)))
    omega
  have hb_ne : ∀ w ∈ goodVerts H S, w ≠ b := fun w hw hEq ↦
    (mem_badVerts_iff.mp hb).2 (mem_goodVerts_iff.mp (hEq ▸ hw)).2
  exact not_containsBerge_of_longCycleFree hfree (by omega) (by omega)
    (containsBerge_even_of_shared_outside_path hr hrs hS hG hhG
      (mem_badVerts_iff.mp hb).1 hgG (hb_ne h hhG) (hb_ne g hgG).symm hgh.symm
      hf he hef.symm hhf hbf hbe hge)

/-- **Cycle-forcing bound (bad-good bipartite degree, even parity)**: if `H` is
Berge-$C_{\ge 2s+2}$-free, then every bad vertex `b ∈ badVerts H S` has at most `r - 1` neighbors
in `badGoodNeighbors H S b`. -/
theorem cycle_forcing_bipartite_degree_le_even (hr : 3 ≤ r) (hrs : r ≤ s)
    {H : UniformHypergraph r V} (hfree : IsBergeLongCycleFree (2 * s + 2) H)
    {S : Finset V} (hS : #S = s) (hG : s + 2 * r ≤ #(goodVerts H S)) :
    ∀ b ∈ badVerts H S, #(badGoodNeighbors H S b) ≤ r - 1 := by
  intro b hb
  by_contra hlt
  obtain ⟨g, hg⟩ := card_pos.mp (by omega : 0 < #(badGoodNeighbors H S b))
  rcases mem_badGoodNeighbors_iff.mp hg with ⟨hgG, e, he, hbe, hge, _⟩
  have hb_not_N : b ∉ badGoodNeighbors H S b := fun hmem ↦
    (mem_badVerts_iff.mp hb).2 (mem_goodVerts_iff.mp (mem_badGoodNeighbors_iff.mp hmem).1).2
  have hnot_sub : ¬ badGoodNeighbors H S b ⊆ e := fun hsub ↦ by
    have hc1 := card_le_card (insert_subset hbe hsub)
    rw [card_insert_of_notMem hb_not_N, H.edge_card e he] at hc1; omega
  obtain ⟨h, hh, hhe⟩ := not_subset.mp hnot_sub
  rcases mem_badGoodNeighbors_iff.mp hh with ⟨hhG, f, hf, hbf, hhf, _⟩
  have hb_ne : ∀ w ∈ goodVerts H S, w ≠ b := fun w hw hEq ↦
    (mem_badVerts_iff.mp hb).2 (mem_goodVerts_iff.mp (hEq ▸ hw)).2
  exact not_containsBerge_of_longCycleFree hfree (by omega) le_rfl
    (containsBerge_even_of_shared_outside_path hr hrs hS hG hhG
      (mem_badVerts_iff.mp hb).1 hgG (hb_ne h hhG) (hb_ne g hgG).symm
      (fun hEq ↦ hhe (hEq.symm ▸ hge)) hf he (fun hEq ↦ hhe (hEq.symm ▸ hhf)) hhf hbf hbe hge)

/-- Combined piecewise statement of the bad-good bipartite degree bound for `k = 2 * s + 1` and
`k = 2 * s + 2`. -/
theorem cycle_forcing_bipartite_degree_le {k : ℕ} (hr : 3 ≤ r) (hrs : r ≤ s)
    (hk : k = 2 * s + 1 ∨ k = 2 * s + 2) {H : UniformHypergraph r V}
    (hfree : IsBergeLongCycleFree k H) {S : Finset V} (hS : #S = s)
    (hG : s + 2 * r ≤ #(goodVerts H S)) :
    ∀ b ∈ badVerts H S,
      #(badGoodNeighbors H S b) ≤ if k = 2 * s + 1 then 1 else r - 1 := by
  intro b hb
  rcases hk with rfl | rfl
  · simp only [↓reduceIte]
    exact cycle_forcing_bipartite_degree_le_odd hr hrs hfree hS hG b hb
  · simp only [show 2 * s + 2 ≠ 2 * s + 1 by omega, ↓reduceIte]
    exact cycle_forcing_bipartite_degree_le_even hr hrs hfree hS hG b hb

/-- **Cycle-forcing bound (even parity, common outside pair)**: if `H` is
Berge-$C_{\ge 2s+2}$-free and `2 ≤ #(allGoodExceptionalEdges H S)`, then there exists a fixed
2-subset `P₀ ∈ (goodVerts H S).powersetCard 2` such that `e \ S = P₀` for every
`e ∈ allGoodExceptionalEdges H S`. -/
theorem cycle_forcing_even_all_good_pair (hr : 3 ≤ r) (hrs : r ≤ s)
    {H : UniformHypergraph r V} (hfree : IsBergeLongCycleFree (2 * s + 2) H)
    {S : Finset V} (hS : #S = s) (hG : s + 2 * r ≤ #(goodVerts H S))
    (hcard : 2 ≤ #(allGoodExceptionalEdges H S)) :
    ∃ P₀ ∈ (goodVerts H S).powersetCard 2,
      ∀ e ∈ allGoodExceptionalEdges H S, e \ S = P₀ := by
  have hpair_eq : ∀ {e f : Finset V},
      e ∈ allGoodExceptionalEdges H S → f ∈ allGoodExceptionalEdges H S → e ≠ f →
      ∀ {P Q : Finset V}, P ∈ (e \ S).powersetCard 2 → Q ∈ (f \ S).powersetCard 2 → P = Q := by
    intro e f he hf hef P Q hP hQ
    by_contra hPQ
    rcases mem_allGoodExceptionalEdges_iff.mp he with ⟨heH, _, heG⟩
    rcases mem_allGoodExceptionalEdges_iff.mp hf with ⟨hfH, _, hfG⟩
    rcases mem_powersetCard.mp hP with ⟨hPe, hP2⟩
    rcases mem_powersetCard.mp hQ with ⟨hQf, hQ2⟩
    by_cases hdisj : Disjoint P Q
    · rcases card_eq_two.mp hP2 with ⟨a, b, hab, rfl⟩
      rcases card_eq_two.mp hQ2 with ⟨c, d, hcd, rfl⟩
      have haP : a ∈ ({a, b} : Finset V) := mem_insert_self a {b}
      have hbP : b ∈ ({a, b} : Finset V) := mem_insert_of_mem (mem_singleton_self b)
      have hcQ : c ∈ ({c, d} : Finset V) := mem_insert_self c {d}
      have hdQ : d ∈ ({c, d} : Finset V) := mem_insert_of_mem (mem_singleton_self d)
      exact not_containsBerge_of_longCycleFree hfree (by omega) le_rfl
        (containsBerge_even_of_disjoint_outside_pairs hr hrs hS hG
          (heG (hPe haP)) (heG (hPe hbP)) (hfG (hQf hcQ)) (hfG (hQf hdQ))
          hab (fun h ↦ Finset.disjoint_left.mp hdisj haP (h ▸ hcQ))
          (fun h ↦ Finset.disjoint_left.mp hdisj haP (h ▸ hdQ))
          (fun h ↦ Finset.disjoint_left.mp hdisj hbP (h ▸ hcQ))
          (fun h ↦ Finset.disjoint_left.mp hdisj hbP (h ▸ hdQ))
          hcd heH hfH hef (mem_sdiff.mp (hPe haP)).1 (mem_sdiff.mp (hPe hbP)).1
          (mem_sdiff.mp (hQf hcQ)).1 (mem_sdiff.mp (hQf hdQ)).1)
    · rcases not_disjoint_iff.mp hdisj with ⟨w, hwP, hwQ⟩
      obtain ⟨a, ha_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hwP, hP2] : #(P.erase w) = 1)
      obtain ⟨c, hc_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hwQ, hQ2] : #(Q.erase w) = 1)
      have haw : a ∈ P.erase w := ha_eq ▸ mem_singleton_self a
      have hcw : c ∈ Q.erase w := hc_eq ▸ mem_singleton_self c
      have hac : a ≠ c := fun hEq ↦ hPQ (by
        rw [← insert_erase hwP, ← insert_erase hwQ, ha_eq, hc_eq, hEq])
      exact not_containsBerge_of_longCycleFree hfree (by omega) le_rfl
        (containsBerge_even_of_shared_outside_path hr hrs hS hG (heG (hPe (mem_erase.mp haw).2))
          (mem_goodVerts_iff.mp (heG (hPe hwP))).1 (hfG (hQf (mem_erase.mp hcw).2))
          (mem_erase.mp haw).1 (mem_erase.mp hcw).1.symm hac heH hfH hef
          (mem_sdiff.mp (hPe (mem_erase.mp haw).2)).1 (mem_sdiff.mp (hPe hwP)).1
          (mem_sdiff.mp (hQf hwQ)).1 (mem_sdiff.mp (hQf (mem_erase.mp hcw).2)).1)
  obtain ⟨e₀, he₀, f₀, hf₀, hef₀⟩ :=
    one_lt_card.mp (by omega : 1 < #(allGoodExceptionalEdges H S))
  obtain ⟨P₀, hP₀sub, hP₀card⟩ :=
    exists_subset_card_eq (mem_allGoodExceptionalEdges_iff.mp he₀).2.1
  obtain ⟨Q₀, hQ₀sub, hQ₀card⟩ :=
    exists_subset_card_eq (mem_allGoodExceptionalEdges_iff.mp hf₀).2.1
  have hP₀ : P₀ ∈ (e₀ \ S).powersetCard 2 := mem_powersetCard.mpr ⟨hP₀sub, hP₀card⟩
  have hQ₀ : Q₀ ∈ (f₀ \ S).powersetCard 2 := mem_powersetCard.mpr ⟨hQ₀sub, hQ₀card⟩
  have hsdiff_eq_of_ne : ∀ {e f : Finset V},
      e ∈ allGoodExceptionalEdges H S → f ∈ allGoodExceptionalEdges H S → e ≠ f →
      ∀ {P Q : Finset V}, P ∈ (e \ S).powersetCard 2 → Q ∈ (f \ S).powersetCard 2 →
        e \ S = Q := by
    intro e f he hf hef P Q hP hQ
    obtain rfl : P = Q := hpair_eq he hf hef hP hQ
    refine Subset.antisymm (fun z hz ↦ ?_) (mem_powersetCard.mp hP).1
    by_contra hzP
    obtain ⟨w, hwP⟩ := card_pos.mp (by rw [(mem_powersetCard.mp hP).2]; omega)
    have hzw_mem : ({z, w} : Finset V) ∈ (e \ S).powersetCard 2 := mem_powersetCard.mpr
      ⟨insert_subset hz (singleton_subset_iff.mpr ((mem_powersetCard.mp hP).1 hwP)),
        card_pair (fun hEq ↦ hzP (hEq ▸ hwP))⟩
    exact hzP (hpair_eq he hf hef hzw_mem hQ ▸ mem_insert_self z {w})
  have he₀_eq : e₀ \ S = P₀ :=
    (hsdiff_eq_of_ne he₀ hf₀ hef₀ hP₀ hQ₀).trans (hpair_eq he₀ hf₀ hef₀ hP₀ hQ₀).symm
  refine ⟨P₀,
    mem_powersetCard.mpr ⟨hP₀sub.trans (mem_allGoodExceptionalEdges_iff.mp he₀).2.2, hP₀card⟩,
    fun e he ↦ ?_⟩
  by_cases hee₀ : e = e₀
  · exact hee₀ ▸ he₀_eq
  · obtain ⟨Q, hQsub, hQcard⟩ := exists_subset_card_eq (mem_allGoodExceptionalEdges_iff.mp he).2.1
    exact hsdiff_eq_of_ne he he₀ hee₀ (mem_powersetCard.mpr ⟨hQsub, hQcard⟩) hP₀

end CycleForcingLemmas

/-! ### Perron-weight comparisons and unified Rayleigh-quotient difference identities -/

section WeightComparisons

variable {r s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma vertProd_nonneg {x : V → ℝ} (hx : ∀ z, 0 ≤ x z) (A : Finset V) :
    0 ≤ vertProd x A := by
  rw [vertProd_apply]; exact prod_nonneg fun z _ ↦ hx z

omit [Fintype V] [DecidableEq V] in
private lemma vertProd_pos {x : V → ℝ} (hx : ∀ z, 0 < x z) (A : Finset V) :
    0 < vertProd x A := by
  rw [vertProd_apply]; exact prod_pos fun z _ ↦ hx z

omit [Fintype V] in
private lemma insert_pair_inter_eq {S R : Finset V} {u v : V} (hu : u ∉ S) (hv : v ∉ S)
    (hRS : R ⊆ S) : insert u (insert v R) ∩ S = R := by
  ext z
  simp only [mem_inter, mem_insert]
  exact ⟨fun ⟨hz, hzS⟩ ↦
      (hz.resolve_left fun hzu ↦ hu (hzu ▸ hzS)).resolve_left fun hzv ↦ hv (hzv ▸ hzS),
    fun hzR ↦ ⟨Or.inr (Or.inr hzR), hRS hzR⟩⟩

omit [Fintype V] in
private lemma sdiff_pair_decomp {S e : Finset V} {u v : V} (hc : #e = r)
    (hsdiff : e \ S = {u, v}) (huS : u ∉ S) (hvS : v ∉ S) (huv : u ≠ v) (x : V → ℝ) :
    e ∩ S ∈ S.powersetCard (r - 2) ∧ e = insert u (insert v (e ∩ S)) ∧
      vertProd x e = x u * x v * vertProd x (e ∩ S) := by
  have hinter_card : #(e ∩ S) = r - 2 := by
    have htot := card_sdiff_add_card_inter e S
    rw [hsdiff, card_pair huv, hc] at htot; omega
  have he_eq : e = insert u (insert v (e ∩ S)) := by
    calc e = (e \ S) ∪ (e ∩ S) := (sdiff_union_inter e S).symm
      _ = ({u, v} : Finset V) ∪ (e ∩ S) := by rw [hsdiff]
      _ = insert u (insert v (e ∩ S)) := by ext z; simp
  have hvR : v ∉ e ∩ S := fun h ↦ hvS (inter_subset_right h)
  have huR : u ∉ insert v (e ∩ S) := by
    rw [mem_insert, not_or]; exact ⟨huv, fun h ↦ huS (inter_subset_right h)⟩
  refine ⟨mem_powersetCard.mpr ⟨inter_subset_right, hinter_card⟩, he_eq, ?_⟩
  conv_lhs => rw [he_eq]
  rw [vertProd_apply, prod_insert huR, prod_insert hvR, ← vertProd_apply, mul_assoc]

omit [Fintype V] in
/-- Total monomial weight of the hyperedge family `{{u, v} ∪ R : R ∈ S.powersetCard j}` for an
outside pair `u ≠ v` (`u ∉ S`, `v ∉ S`). -/
theorem sum_image_insert_pair_vertProd (j : ℕ) {S : Finset V} {u v : V} (hu : u ∉ S)
    (hv : v ∉ S) (huv : u ≠ v) (x : V → ℝ) :
    ∑ e ∈ (S.powersetCard j).image (fun R ↦ insert u (insert v R)), vertProd x e =
      x u * x v * elemSymm j S x := by
  have hinj : Set.InjOn (fun R : Finset V ↦ insert u (insert v R))
      (S.powersetCard j : Set (Finset V)) := fun R₁ hR₁ R₂ hR₂ hEq ↦ by
    have h1 := insert_pair_inter_eq hu hv (mem_powersetCard.mp (mem_coe.mp hR₁)).1
    have h2 := insert_pair_inter_eq hu hv (mem_powersetCard.mp (mem_coe.mp hR₂)).1
    exact h1.symm.trans ((congrArg (· ∩ S) hEq).trans h2)
  rw [sum_image hinj, elemSymm_apply, mul_sum]
  refine sum_congr rfl fun R hR ↦ ?_
  have hRS : R ⊆ S := (mem_powersetCard.mp hR).1
  have hvR : v ∉ R := fun h ↦ hv (hRS h)
  have huR : u ∉ insert v R := by rw [mem_insert, not_or]; exact ⟨huv, fun h ↦ hu (hRS h)⟩
  rw [vertProd_apply, prod_insert huR, prod_insert hvR, mul_assoc]

/-- **Bad exceptional hyperedge weight bound**: if `H` is Berge-$C_{\ge k}$-free for
`k = 2 * s + 1` or `k = 2 * s + 2` (`3 ≤ r ≤ s`, `#S = s`, `s + 2 * r ≤ #(goodVerts H S)`), and
`x : V → ℝ` satisfies `0 ≤ x v ≤ 1` everywhere and `x v ≤ η` outside `S`, then
`∑ e ∈ badExceptionalEdges H S, vertProd x e ≤ K * η * ∑ b ∈ badVerts H S, x b` with
`K = (k - 1).choose r * (s + d + 1)` and `d = if k = 2 * s + 1 then 1 else r - 1`. -/
theorem bad_exceptional_weight_bound {k : ℕ} (hr : 3 ≤ r) (hrs : r ≤ s)
    (hk : k = 2 * s + 1 ∨ k = 2 * s + 2) {H : UniformHypergraph r V}
    (hfree : IsBergeLongCycleFree k H) {S : Finset V} (hS : #S = s)
    (hG : s + 2 * r ≤ #(goodVerts H S)) {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v)
    (hx1 : ∀ v, x v ≤ 1) {η : ℝ} (hη : ∀ v, v ∉ S → x v ≤ η) :
    ∑ e ∈ badExceptionalEdges H S, vertProd x e ≤
      (((k - 1).choose r * (s + (if k = 2 * s + 1 then 1 else r - 1) + 1) : ℕ) : ℝ) * η *
        ∑ b ∈ badVerts H S, x b := by
  let d : ℕ := if k = 2 * s + 1 then 1 else r - 1
  let κ : ℕ := (k - 1).choose r
  let K : ℕ := κ * (s + d + 1)
  have hη0 : 0 ≤ η := by
    obtain ⟨g₀, hg₀⟩ := card_pos.mp (by omega : 0 < #(goodVerts H S))
    exact (hx0 g₀).trans (hη g₀ (mem_goodVerts_iff.mp hg₀).1)
  have hhall : ∀ F' ⊆ badExceptionalEdges H S,
      #F' ≤ K * #((badVerts H S).filter (fun b ↦ ∃ e ∈ F', b ∈ e)) := by
    intro F' hF'
    rcases eq_empty_or_nonempty F' with rfl | ⟨e₀, he₀⟩
    · exact Nat.zero_le _
    · let U := (badVerts H S).filter fun b ↦ ∃ e ∈ F', b ∈ e
      let W := (goodVerts H S).filter fun g ↦ ∃ e ∈ F', g ∈ e
      obtain ⟨b₀, hb₀⟩ := (mem_badExceptionalEdges_iff.mp (hF' he₀)).2.2
      have hU_pos : 1 ≤ #U :=
        card_pos.mpr ⟨b₀, mem_filter.mpr ⟨(mem_inter.mp hb₀).2, e₀, he₀, (mem_inter.mp hb₀).1⟩⟩
      have hW_sub : W ⊆ U.biUnion (badGoodNeighbors H S) := by
        intro g hgW
        rcases mem_filter.mp hgW with ⟨hgG, e, heF', hge⟩
        rcases mem_badExceptionalEdges_iff.mp (hF' heF') with ⟨heH, h2, b, hb⟩
        rcases mem_inter.mp hb with ⟨hbe, hbB⟩
        exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hbB, e, heF', hbe⟩,
          mem_badGoodNeighbors_iff.mpr ⟨hgG, e, heH, hbe, hge, h2⟩⟩
      have hW_card : #W ≤ d * #U := by
        calc #W ≤ #(U.biUnion (badGoodNeighbors H S)) := card_le_card hW_sub
          _ ≤ ∑ b ∈ U, #(badGoodNeighbors H S b) := card_biUnion_le
          _ ≤ ∑ _b ∈ U, d := sum_le_sum fun b hbU ↦
              cycle_forcing_bipartite_degree_le hr hrs hk hfree hS hG b (mem_filter.mp hbU).1
          _ = d * #U := by rw [sum_const, smul_eq_mul, mul_comm]
      have hF'_ind : F' ⊆ (H.induce (S ∪ U ∪ W)).edges := by
        intro e heF'
        refine UniformHypergraph.mem_induce_edges_iff.mpr
          ⟨(mem_badExceptionalEdges_iff.mp (hF' heF')).1, fun z hze ↦ ?_⟩
        by_cases hzS : z ∈ S
        · exact mem_union_left _ (mem_union_left _ hzS)
        · by_cases hzG : z ∈ goodVerts H S
          · exact mem_union_right _ (mem_filter.mpr ⟨hzG, e, heF', hze⟩)
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨by
              rw [badVerts_def, mem_sdiff, mem_union]
              exact ⟨mem_univ z, not_or.mpr ⟨hzS, hzG⟩⟩, e, heF', hze⟩))
      have hrk : r + 3 ≤ k := by rcases hk with rfl | rfl <;> omega
      have hsp := UniformHypergraph.card_edges_induce_le_of_isBergeFree_cycleGraph hr hrk
        ((isBergeLongCycleFree_iff_of_three_le (by omega)).mp hfree) (S ∪ U ∪ W)
      have hcard_union : #(S ∪ U ∪ W) ≤ (s + d + 1) * #U := by
        have h1 := card_union_le (S ∪ U) W
        have h2 := card_union_le S U
        have hsU : s ≤ s * #U := Nat.le_mul_of_pos_right s hU_pos
        calc #(S ∪ U ∪ W) ≤ s * #U + #U + d * #U := by omega
          _ = (s + d + 1) * #U := by ring
      calc #F' ≤ #(H.induce (S ∪ U ∪ W)).edges := card_le_card hF'_ind
        _ ≤ κ * #(S ∪ U ∪ W) := hsp
        _ ≤ κ * ((s + d + 1) * #U) := Nat.mul_le_mul_left κ hcard_union
        _ = K * #U := (mul_assoc _ _ _).symm
  obtain ⟨ψ, hψ_mem, hψ_load⟩ :=
    exists_bounded_load_assignment (badExceptionalEdges H S) (badVerts H S) hhall
  have hterm : ∀ e : badExceptionalEdges H S, vertProd x e.1 ≤ η * x (ψ e).1 := fun e ↦ by
    let b : V := (ψ e).1
    have hb_sdiff : b ∈ e.1 \ S := mem_sdiff.mpr ⟨hψ_mem e, (mem_badVerts_iff.mp (ψ e).2).1⟩
    obtain ⟨y, hy⟩ := card_pos.mp (by
      rw [card_erase_of_mem hb_sdiff]; have := (mem_badExceptionalEdges_iff.mp e.2).2.1; omega)
    rcases mem_erase.mp hy with ⟨hyb, hy_sdiff⟩
    rcases mem_sdiff.mp hy_sdiff with ⟨hye, hyS⟩
    have hprod_rest : ∏ z ∈ (e.1.erase b).erase y, x z ≤ 1 :=
      prod_le_one₀ (fun z _ ↦ hx0 z) (fun z _ ↦ hx1 z)
    have hprod_y : x y * ∏ z ∈ (e.1.erase b).erase y, x z ≤ η :=
      (mul_le_mul_of_nonneg_left hprod_rest (hx0 y)).trans ((mul_one (x y)).le.trans (hη y hyS))
    rw [vertProd_apply, ← mul_prod_erase e.1 x (hψ_mem e),
      ← mul_prod_erase (e.1.erase b) x (mem_erase.mpr ⟨hyb, hye⟩)]
    exact (mul_le_mul_of_nonneg_left hprod_y (hx0 b)).trans_eq (mul_comm _ _)
  rw [show ∑ e ∈ badExceptionalEdges H S, vertProd x e =
      ∑ e : badExceptionalEdges H S, vertProd x e.1 by rw [univ_eq_attach, sum_attach]]
  calc ∑ e : badExceptionalEdges H S, vertProd x e.1
      ≤ ∑ e : badExceptionalEdges H S, η * x (ψ e).1 := sum_le_sum fun e _ ↦ hterm e
    _ = ∑ e : badExceptionalEdges H S,
          ∑ b : badVerts H S, if ψ e = b then η * x b.1 else 0 := by
        refine sum_congr rfl fun e _ ↦ ?_
        rw [sum_ite_eq univ (ψ e)]; simp only [mem_univ, ↓reduceIte]
    _ = ∑ b : badVerts H S,
          ∑ e : badExceptionalEdges H S, if ψ e = b then η * x b.1 else 0 := sum_comm
    _ = ∑ b : badVerts H S,
          (#(univ.filter fun e : badExceptionalEdges H S ↦ ψ e = b) : ℝ) * (η * x b.1) := by
        refine sum_congr rfl fun b _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ b : badVerts H S, (K : ℝ) * (η * x b.1) := sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_right (by exact_mod_cast hψ_load b) (mul_nonneg hη0 (hx0 b.1))
    _ = (K : ℝ) * η * ∑ b ∈ badVerts H S, x b := by
        rw [← mul_sum, ← mul_sum, mul_assoc, univ_eq_attach, sum_attach]

/-- **Missing base hyperedge weight lower bound**: for `1 ≤ r`, `0 ≤ x v`, and
`∀ F ∈ S.powersetCard (r - 1), c ≤ vertProd x F`, the missing base hyperedges in
`(oddCandidateOn r S).edges \ H.edges` carry total weight at least
`c * ∑ b ∈ badVerts H S, x b`. -/
theorem missing_base_weight_bound (hr : 1 ≤ r) {H : UniformHypergraph r V} {S : Finset V}
    {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) {c : ℝ}
    (hc : ∀ F ∈ S.powersetCard (r - 1), c ≤ vertProd x F) :
    c * ∑ b ∈ badVerts H S, x b ≤
      ∑ e ∈ (oddCandidateOn r S).edges \ H.edges, vertProd x e := by
  choose F hFS hFnot using fun b : badVerts H S ↦ exists_missing_core_edge_of_mem_badVerts b.2
  let φ : badVerts H S → Finset V := fun b ↦ insert b.1 (F b)
  have hsub : univ.image φ ⊆ (oddCandidateOn r S).edges \ H.edges := by
    intro e he; rcases mem_image.mp he with ⟨b, _, rfl⟩
    have hbS : b.1 ∉ S := (mem_badVerts_iff.mp b.2).1
    rcases mem_powersetCard.mp (hFS b) with ⟨hFsub, hFcard⟩
    exact mem_sdiff.mpr ⟨mem_oddCandidateOn_edges_iff.mpr
      ⟨by rw [card_insert_of_notMem (fun h ↦ hbS (hFsub h)), hFcard]; omega,
        by rw [insert_sdiff_eq_singleton hbS hFsub, card_singleton]⟩, hFnot b⟩
  have hφ_inj : Set.InjOn φ ((univ : Finset (badVerts H S)) : Set (badVerts H S)) :=
    fun b₁ _ b₂ _ hEq ↦ by
      by_contra hne
      exact core_link_edge_ne_of_ne (mem_badVerts_iff.mp b₁.2).1 (mem_badVerts_iff.mp b₂.2).1
        (mem_powersetCard.mp (hFS b₁)).1 (mem_powersetCard.mp (hFS b₂)).1
        (Subtype.coe_ne_coe.mpr hne) hEq
  rw [show ∑ b ∈ badVerts H S, x b = ∑ b : badVerts H S, x b.1 by rw [univ_eq_attach, sum_attach],
    mul_sum]
  calc ∑ b : badVerts H S, c * x b.1
      ≤ ∑ b : badVerts H S, vertProd x (φ b) := sum_le_sum fun b _ ↦ by
        have hbF : b.1 ∉ F b := fun h ↦
          (mem_badVerts_iff.mp b.2).1 ((mem_powersetCard.mp (hFS b)).1 h)
        rw [vertProd_apply, prod_insert hbF, ← vertProd_apply, mul_comm (x b.1)]
        exact mul_le_mul_of_nonneg_right (hc (F b) (hFS b)) (hx0 b.1)
    _ = ∑ e ∈ univ.image φ, vertProd x e := (sum_image hφ_inj).symm
    _ ≤ ∑ e ∈ (oddCandidateOn r S).edges \ H.edges, vertProd x e :=
        sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ vertProd_nonneg hx0 e

omit [Fintype V] [DecidableEq V] in
private lemma vertProd_lt_elemSymm_of_mem_powersetCard {j : ℕ} (hj1 : 1 ≤ j)
    {S R₀ : Finset V} (hjS : j < #S) (hR₀ : R₀ ∈ S.powersetCard j)
    {x : V → ℝ} (hx_pos : ∀ z, 0 < x z) :
    vertProd x R₀ < elemSymm j S x := by
  classical
  rcases mem_powersetCard.mp hR₀ with ⟨hR₀S, hR₀card⟩
  obtain ⟨a, haR₀⟩ := card_pos.mp (by omega : 0 < #R₀)
  obtain ⟨b, hb⟩ := card_pos.mp (by
    have h1 := card_sdiff_add_card_inter S R₀
    rw [inter_eq_right.mpr hR₀S, hR₀card] at h1; omega : 0 < #(S \ R₀))
  rcases mem_sdiff.mp hb with ⟨hbS, hbR₀⟩
  let R₁ := insert b (R₀.erase a)
  have hR₁ : R₁ ∈ S.powersetCard j := mem_powersetCard.mpr
    ⟨insert_subset hbS ((erase_subset a R₀).trans hR₀S),
      by rw [card_insert_of_notMem (fun h ↦ hbR₀ (erase_subset a R₀ h)),
          card_erase_of_mem haR₀, hR₀card]; omega⟩
  have hle : vertProd x R₀ + vertProd x R₁ ≤ elemSymm j S x := by
    rw [← sum_pair (fun hEq ↦ hbR₀ (hEq ▸ mem_insert_self b _) : R₀ ≠ R₁), elemSymm_apply]
    simpa only [vertProd_apply] using sum_le_sum_of_subset_of_nonneg
      (insert_subset hR₀ (singleton_subset_iff.mpr hR₁))
      (fun R _ _ ↦ prod_nonneg fun z _ ↦ (hx_pos z).le)
  linarith [hle, vertProd_pos hx_pos R₁]

/-- **All-good exceptional hyperedge weight comparison and equality characterization**: in the
even parity case `k = 2 * s + 2` (`3 ≤ r ≤ s`, `#S = s`, `s + 2 * r ≤ #(goodVerts H S)`), for a
positive vector `x : V → ℝ` bounded above by `1` everywhere and by `η < elemSymm (r - 2) S x`
outside `S`, and vertices `u, v` with `x u' * x v' ≤ x u * x v` for all distinct
`u', v' ∈ goodVerts H S`, the total weight of `allGoodExceptionalEdges H S` is at most
`x u * x v * elemSymm (r - 2) S x`, with equality if and only if `allGoodExceptionalEdges H S` is
the complete `(r - 2)`-core link family over a maximizing pair `{u₀, v₀} ⊆ goodVerts H S`. -/
theorem good_exceptional_weight_comparison (hr : 3 ≤ r) (hrs : r ≤ s)
    {H : UniformHypergraph r V} (hfree : IsBergeLongCycleFree (2 * s + 2) H)
    {S : Finset V} (hS : #S = s) (hG : s + 2 * r ≤ #(goodVerts H S))
    {x : V → ℝ} (hx_pos : ∀ z, 0 < x z) (hx_le : ∀ z, x z ≤ 1)
    {η : ℝ} (hη : ∀ z, z ∉ S → x z ≤ η) (hη_lt : η < elemSymm (r - 2) S x) {u v : V}
    (hmax : ∀ u' ∈ goodVerts H S, ∀ v' ∈ goodVerts H S, u' ≠ v' → x u' * x v' ≤ x u * x v) :
    (∑ e ∈ allGoodExceptionalEdges H S, vertProd x e ≤
      x u * x v * elemSymm (r - 2) S x) ∧
    (∑ e ∈ allGoodExceptionalEdges H S, vertProd x e =
        x u * x v * elemSymm (r - 2) S x ↔
      ∃ u₀ ∈ goodVerts H S, ∃ v₀ ∈ goodVerts H S,
        u₀ ≠ v₀ ∧ x u₀ * x v₀ = x u * x v ∧
          allGoodExceptionalEdges H S =
            (S.powersetCard (r - 2)).image (fun R ↦ insert u₀ (insert v₀ R))) := by
  have helem_pos : 0 < elemSymm (r - 2) S x := by
    obtain ⟨R₀, hR₀sub, hR₀card⟩ := exists_subset_card_eq (by omega : r - 2 ≤ #S)
    exact (vertProd_pos hx_pos R₀).trans (vertProd_lt_elemSymm_of_mem_powersetCard (by omega)
      (by omega) (mem_powersetCard.mpr ⟨hR₀sub, hR₀card⟩) hx_pos)
  have hW_pos : 0 < x u * x v * elemSymm (r - 2) S x :=
    mul_pos (mul_pos (hx_pos u) (hx_pos v)) helem_pos
  have hmpr : (∃ u₀ ∈ goodVerts H S, ∃ v₀ ∈ goodVerts H S,
      u₀ ≠ v₀ ∧ x u₀ * x v₀ = x u * x v ∧
        allGoodExceptionalEdges H S =
          (S.powersetCard (r - 2)).image (fun R ↦ insert u₀ (insert v₀ R))) →
      ∑ e ∈ allGoodExceptionalEdges H S, vertProd x e = x u * x v * elemSymm (r - 2) S x := by
    rintro ⟨u₀, hu₀, v₀, hv₀, huv₀, hprod, hEq⟩
    rw [hEq, sum_image_insert_pair_vertProd (r - 2) (mem_goodVerts_iff.mp hu₀).1
      (mem_goodVerts_iff.mp hv₀).1 huv₀ x, hprod]
  by_cases hcard2 : 2 ≤ #(allGoodExceptionalEdges H S)
  · obtain ⟨P₀, hP₀, hsdiff_all⟩ := cycle_forcing_even_all_good_pair hr hrs hfree hS hG hcard2
    rcases mem_powersetCard.mp hP₀ with ⟨hP₀G, hP₀card⟩
    rcases card_eq_two.mp hP₀card with ⟨u₀, v₀, huv₀, rfl⟩
    have hu₀G : u₀ ∈ goodVerts H S := hP₀G (mem_insert_self u₀ {v₀})
    have hv₀G : v₀ ∈ goodVerts H S := hP₀G (mem_insert_of_mem (mem_singleton_self v₀))
    let fam := (S.powersetCard (r - 2)).image (fun R ↦ insert u₀ (insert v₀ R))
    have hsub_fam : allGoodExceptionalEdges H S ⊆ fam := fun e he ↦ by
      rcases sdiff_pair_decomp (H.edge_card e (mem_allGoodExceptionalEdges_iff.mp he).1)
        (hsdiff_all e he) (mem_goodVerts_iff.mp hu₀G).1 (mem_goodVerts_iff.mp hv₀G).1 huv₀ x with
        ⟨hR, heq, _⟩
      exact mem_image.mpr ⟨e ∩ S, hR, heq.symm⟩
    have hfam_sum : ∑ e ∈ fam, vertProd x e = x u₀ * x v₀ * elemSymm (r - 2) S x :=
      sum_image_insert_pair_vertProd (r - 2) (mem_goodVerts_iff.mp hu₀G).1
        (mem_goodVerts_iff.mp hv₀G).1 huv₀ x
    have hle1 : ∑ e ∈ allGoodExceptionalEdges H S, vertProd x e ≤ ∑ e ∈ fam, vertProd x e :=
      sum_le_sum_of_subset_of_nonneg hsub_fam fun e _ _ ↦
        vertProd_nonneg (fun z ↦ (hx_pos z).le) e
    have hle2 : x u₀ * x v₀ * elemSymm (r - 2) S x ≤ x u * x v * elemSymm (r - 2) S x :=
      mul_le_mul_of_nonneg_right (hmax u₀ hu₀G v₀ hv₀G huv₀) helem_pos.le
    refine ⟨hle1.trans (hfam_sum.le.trans hle2), ⟨fun hEq ↦ ?_, hmpr⟩⟩
    have hprod_eq : x u₀ * x v₀ = x u * x v :=
      mul_right_cancel₀ helem_pos.ne' (by linarith [hle1, hfam_sum, hle2, hEq])
    have hEq_fam : allGoodExceptionalEdges H S = fam := by
      by_contra hne
      obtain ⟨e₁, he₁fam, he₁not⟩ :=
        exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_fam, hne⟩)
      have hsum_ins : vertProd x e₁ + ∑ e ∈ allGoodExceptionalEdges H S, vertProd x e ≤
          ∑ e ∈ fam, vertProd x e := by
        rw [← sum_insert he₁not]
        exact sum_le_sum_of_subset_of_nonneg (insert_subset he₁fam hsub_fam) fun e _ _ ↦
          vertProd_nonneg (fun z ↦ (hx_pos z).le) e
      linarith [hsum_ins, hfam_sum, hle2, hEq, vertProd_pos hx_pos e₁]
    exact ⟨u₀, hu₀G, v₀, hv₀G, huv₀, hprod_eq, hEq_fam⟩
  · have hlt : ∑ e ∈ allGoodExceptionalEdges H S, vertProd x e <
        x u * x v * elemSymm (r - 2) S x := by
      rcases (by omega : #(allGoodExceptionalEdges H S) = 0 ∨
          #(allGoodExceptionalEdges H S) = 1) with h0 | h1
      · rw [card_eq_zero.mp h0, sum_empty]; exact hW_pos
      · obtain ⟨e, he_eq⟩ := card_eq_one.mp h1
        rcases mem_allGoodExceptionalEdges_iff.mp (he_eq ▸ mem_singleton_self e) with
          ⟨heH, h2, heG⟩
        rw [he_eq, sum_singleton]
        by_cases ht2 : #(e \ S) = 2
        · rcases card_eq_two.mp ht2 with ⟨u₀, v₀, huv₀, hsdiff_e⟩
          have hu₀G : u₀ ∈ goodVerts H S := heG (hsdiff_e ▸ mem_insert_self u₀ {v₀})
          have hv₀G : v₀ ∈ goodVerts H S :=
            heG (hsdiff_e ▸ mem_insert_of_mem (mem_singleton_self v₀))
          rcases sdiff_pair_decomp (H.edge_card e heH) hsdiff_e (mem_goodVerts_iff.mp hu₀G).1
            (mem_goodVerts_iff.mp hv₀G).1 huv₀ x with ⟨hR, _, hvp⟩
          calc vertProd x e = x u₀ * x v₀ * vertProd x (e ∩ S) := hvp
            _ < x u₀ * x v₀ * elemSymm (r - 2) S x := mul_lt_mul_of_pos_left
                (vertProd_lt_elemSymm_of_mem_powersetCard (by omega) (by omega) hR hx_pos)
                (mul_pos (hx_pos u₀) (hx_pos v₀))
            _ ≤ x u * x v * elemSymm (r - 2) S x :=
                mul_le_mul_of_nonneg_right (hmax u₀ hu₀G v₀ hv₀G huv₀) helem_pos.le
        · obtain ⟨Q, hQsub, hQcard⟩ := exists_subset_card_eq h2
          rcases card_eq_two.mp hQcard with ⟨u₀, v₀, huv₀, rfl⟩
          have hu₀_es : u₀ ∈ e \ S := hQsub (mem_insert_self u₀ {v₀})
          have hv₀_es : v₀ ∈ e \ S := hQsub (mem_insert_of_mem (mem_singleton_self v₀))
          have hu₀G : u₀ ∈ goodVerts H S := heG hu₀_es
          have hv₀G : v₀ ∈ goodVerts H S := heG hv₀_es
          have hsdiff3 : 0 < #((e \ S) \ {u₀, v₀}) := by
            have htot := card_sdiff_add_card_inter (e \ S) {u₀, v₀}
            rw [inter_eq_right.mpr hQsub, card_pair huv₀] at htot; omega
          obtain ⟨w, hw⟩ := card_pos.mp hsdiff3
          rcases mem_sdiff.mp hw with ⟨hw_es, hw_uv⟩
          simp only [mem_insert, mem_singleton, not_or] at hw_uv
          rcases mem_sdiff.mp hw_es with ⟨hwe, hwS⟩
          have hrest_le : ∏ z ∈ ((e.erase u₀).erase v₀).erase w, x z ≤ 1 :=
            prod_le_one₀ (fun z _ ↦ (hx_pos z).le) (fun z _ ↦ hx_le z)
          have hw_le : x w * ∏ z ∈ ((e.erase u₀).erase v₀).erase w, x z ≤ η :=
            (mul_le_mul_of_nonneg_left hrest_le (hx_pos w).le).trans
              ((mul_one (x w)).le.trans (hη w hwS))
          rw [vertProd_apply, ← mul_prod_erase e x (mem_sdiff.mp hu₀_es).1,
            ← mul_prod_erase (e.erase u₀) x (mem_erase.mpr ⟨huv₀.symm, (mem_sdiff.mp hv₀_es).1⟩),
            ← mul_prod_erase ((e.erase u₀).erase v₀) x
              (mem_erase.mpr ⟨hw_uv.2, mem_erase.mpr ⟨hw_uv.1, hwe⟩⟩), ← mul_assoc]
          have hprod_pos : 0 < x u₀ * x v₀ := mul_pos (hx_pos u₀) (hx_pos v₀)
          calc x u₀ * x v₀ * (x w * ∏ z ∈ ((e.erase u₀).erase v₀).erase w, x z)
              ≤ x u₀ * x v₀ * η := mul_le_mul_of_nonneg_left hw_le hprod_pos.le
            _ < x u₀ * x v₀ * elemSymm (r - 2) S x := mul_lt_mul_of_pos_left hη_lt hprod_pos
            _ ≤ x u * x v * elemSymm (r - 2) S x :=
                mul_le_mul_of_nonneg_right (hmax u₀ hu₀G v₀ hv₀G huv₀) helem_pos.le
    exact ⟨hlt.le, ⟨fun hEq ↦ absurd hEq hlt.ne, hmpr⟩⟩

/-- Upper-bound projection of `good_exceptional_weight_comparison`. -/
theorem good_exceptional_weight_le (hr : 3 ≤ r) (hrs : r ≤ s)
    {H : UniformHypergraph r V} (hfree : IsBergeLongCycleFree (2 * s + 2) H)
    {S : Finset V} (hS : #S = s) (hG : s + 2 * r ≤ #(goodVerts H S))
    {x : V → ℝ} (hx_pos : ∀ z, 0 < x z) (hx_le : ∀ z, x z ≤ 1)
    {η : ℝ} (hη : ∀ z, z ∉ S → x z ≤ η) (hη_lt : η < elemSymm (r - 2) S x) {u v : V}
    (hmax : ∀ u' ∈ goodVerts H S, ∀ v' ∈ goodVerts H S, u' ≠ v' → x u' * x v' ≤ x u * x v) :
    ∑ e ∈ allGoodExceptionalEdges H S, vertProd x e ≤
      x u * x v * elemSymm (r - 2) S x :=
  (good_exceptional_weight_comparison hr hrs hfree hS hG hx_pos hx_le hη hη_lt hmax).1

/-- Equality-characterization projection of `good_exceptional_weight_comparison`. -/
theorem good_exceptional_weight_eq_iff (hr : 3 ≤ r) (hrs : r ≤ s)
    {H : UniformHypergraph r V} (hfree : IsBergeLongCycleFree (2 * s + 2) H)
    {S : Finset V} (hS : #S = s) (hG : s + 2 * r ≤ #(goodVerts H S))
    {x : V → ℝ} (hx_pos : ∀ z, 0 < x z) (hx_le : ∀ z, x z ≤ 1)
    {η : ℝ} (hη : ∀ z, z ∉ S → x z ≤ η) (hη_lt : η < elemSymm (r - 2) S x) {u v : V}
    (hmax : ∀ u' ∈ goodVerts H S, ∀ v' ∈ goodVerts H S, u' ≠ v' → x u' * x v' ≤ x u * x v) :
    ∑ e ∈ allGoodExceptionalEdges H S, vertProd x e =
        x u * x v * elemSymm (r - 2) S x ↔
      ∃ u₀ ∈ goodVerts H S, ∃ v₀ ∈ goodVerts H S,
        u₀ ≠ v₀ ∧ x u₀ * x v₀ = x u * x v ∧
          allGoodExceptionalEdges H S =
            (S.powersetCard (r - 2)).image (fun R ↦ insert u₀ (insert v₀ R)) :=
  (good_exceptional_weight_comparison hr hrs hfree hS hG hx_pos hx_le hη hη_lt hmax).2

/-- **Unified Rayleigh-quotient difference identity (odd parity)**: for `1 ≤ r`,
`(polyEval (oddCandidateOn r S) x - polyEval H x) / r` decomposes into missing base hyperedges
minus bad and all-good exceptional hyperedges. -/
theorem rayleigh_difference_odd (hr : 1 ≤ r) (H : UniformHypergraph r V) (S : Finset V)
    (x : V → ℝ) :
    (polyEval (oddCandidateOn r S) x - polyEval H x) / (r : ℝ) =
      (∑ e ∈ (oddCandidateOn r S).edges \ H.edges, vertProd x e) -
        (∑ e ∈ badExceptionalEdges H S, vertProd x e) -
        (∑ e ∈ allGoodExceptionalEdges H S, vertProd x e) := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hdiv : (polyEval (oddCandidateOn r S) x - polyEval H x) / (r : ℝ) =
      (∑ e ∈ (oddCandidateOn r S).edges, vertProd x e) - (∑ e ∈ H.edges, vertProd x e) := by
    simp only [polyEval_apply, vertProd_apply]; rw [← mul_sub, mul_div_cancel_left₀ _ hr0]
  have hA : ∑ e ∈ (oddCandidateOn r S).edges, vertProd x e =
      (∑ e ∈ (oddCandidateOn r S).edges \ H.edges, vertProd x e) +
        (∑ e ∈ (oddCandidateOn r S).edges ∩ H.edges, vertProd x e) := by
    rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  have hB : ∑ e ∈ H.edges, vertProd x e =
      (∑ e ∈ exceptionalEdges H S, vertProd x e) +
        (∑ e ∈ (oddCandidateOn r S).edges ∩ H.edges, vertProd x e) := by
    rw [exceptionalEdges_def, inter_comm, ← sum_union (disjoint_sdiff_inter _ _),
      sdiff_union_inter]
  have hD : ∑ e ∈ exceptionalEdges H S, vertProd x e =
      (∑ e ∈ badExceptionalEdges H S, vertProd x e) +
        (∑ e ∈ allGoodExceptionalEdges H S, vertProd x e) := by
    rw [exceptionalEdges_eq_union,
      sum_union (disjoint_badExceptionalEdges_allGoodExceptionalEdges H S)]
  linarith [hdiv, hA, hB, hD]

/-- **Unified Rayleigh-quotient difference identity (even parity)**: for `2 ≤ r` and an outside
pair `u ≠ v` (`u ∉ S`, `v ∉ S`),
`(polyEval (evenCandidateOn r hr S hu hv huv) x - polyEval H x) / r` equals missing base
hyperedges plus `x u * x v * elemSymm (r - 2) S x` minus bad and all-good exceptional
hyperedges. -/
theorem rayleigh_difference_even (hr : 2 ≤ r) (H : UniformHypergraph r V) (S : Finset V)
    {u v : V} (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) (x : V → ℝ) :
    (polyEval (evenCandidateOn r hr S hu hv huv) x - polyEval H x) / (r : ℝ) =
      (∑ e ∈ (oddCandidateOn r S).edges \ H.edges, vertProd x e) +
        x u * x v * elemSymm (r - 2) S x -
        (∑ e ∈ badExceptionalEdges H S, vertProd x e) -
        (∑ e ∈ allGoodExceptionalEdges H S, vertProd x e) := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hdisj : Disjoint (oddCandidateOn r S).edges
      ((S.powersetCard (r - 2)).image (fun R ↦ insert u (insert v R))) := by
    rw [Finset.disjoint_left]
    intro e he_odd he_fam
    have hle1 : #(e \ S) ≤ 1 := (mem_oddCandidateOn_edges_iff.mp he_odd).2
    rcases mem_image.mp he_fam with ⟨R, _, rfl⟩
    have h2 := two_le_card_sdiff_of_pair (mem_insert_self u _)
      (mem_insert_of_mem (mem_insert_self v R)) hu hv huv
    omega
  have heven_sum : polyEval (evenCandidateOn r hr S hu hv huv) x =
      polyEval (oddCandidateOn r S) x + (r : ℝ) * (x u * x v * elemSymm (r - 2) S x) := by
    simp only [polyEval_apply]; rw [evenCandidateOn_def, sum_union hdisj, mul_add]
    congr 2; simpa only [vertProd_apply] using sum_image_insert_pair_vertProd (r - 2) hu hv huv x
  have hsplit : (polyEval (evenCandidateOn r hr S hu hv huv) x - polyEval H x) / (r : ℝ) =
      (polyEval (oddCandidateOn r S) x - polyEval H x) / (r : ℝ) +
        x u * x v * elemSymm (r - 2) S x := by
    rw [heven_sum, show polyEval (oddCandidateOn r S) x +
      (r : ℝ) * (x u * x v * elemSymm (r - 2) S x) - polyEval H x =
      (polyEval (oddCandidateOn r S) x - polyEval H x) +
        (r : ℝ) * (x u * x v * elemSymm (r - 2) S x) by ring, add_div, mul_div_cancel_left₀ _ hr0]
  rw [hsplit, rayleigh_difference_odd (by omega) H S x]
  ring

end WeightComparisons

end Papers.arxiv_2609_25030
