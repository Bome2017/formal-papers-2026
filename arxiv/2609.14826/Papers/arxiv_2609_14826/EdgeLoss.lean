module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mubin Shaikh, "Variance of random greedy
   independent sets in triangle-free graphs", arXiv:2609.14826,
   https://arxiv.org/abs/2609.14826. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2609_14826.Defs

import Mathlib.Algebra.BigOperators.Field

/-!
# Edge-Loss Identities and Elementary Edge-Count Bound

Edge-loss identity and elementary edge-count variance bound, together with the general
triangle-corrected edge-loss identity from Mubin Shaikh,
*"Variance of random greedy independent sets in triangle-free graphs"* (`arXiv:2609.14826v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_14826.cliqueFree_residualGraph`: hereditary clique-freeness for
  `SimpleGraph.residualGraph`.
- `Papers.arxiv_2609_14826.card_edgeFinset_add_induce_neighborSet`,
  `Papers.arxiv_2609_14826.card_edgeFinset_sub_residualGraph_int`,
  `Papers.arxiv_2609_14826.card_edgeFinset_sub_residualGraph`,
  `Papers.arxiv_2609_14826.sum_card_edgeFinset_induce_neighborSet`: single-vertex removed-edge
  formulas and the 3-to-1 neighborhood-edge/triangle sum identity for arbitrary finite graphs.
- `Papers.arxiv_2609_14826.sum_card_edgeFinset_residualGraph_add_sum_degree_sq`,
  `Papers.arxiv_2609_14826.sum_card_edgeFinset_residualGraph_add_sum_degree_sq_real`,
  `Papers.arxiv_2609_14826.avg_card_edgeFinset_residualGraph_add_avg_degree_sq`: general
  triangle-corrected edge-loss identity.
- `Papers.arxiv_2609_14826.card_edgeFinset_eq_residualGraph_add_sum_degree_of_cliqueFree`,
  `Papers.arxiv_2609_14826.sum_card_edgeFinset_residualGraph_add_sum_degree_sq_of_cliqueFree`,
  `Papers.arxiv_2609_14826.avg_card_edgeFinset_residualGraph_add_avg_degree_sq_of_cliqueFree`:
  edge-loss identity for triangle-free graphs.
- `Papers.arxiv_2609_14826.greedyIndepVar_le_card_edgeFinset`: elementary variance bound
  $v(G) \le e(G)$ for finite triangle-free graphs.

## Source correspondence

Source file: `variance-triangle-free-graphs.tex`
(`arXiv:2609.14826v1`):
- ,  (lines 165--178):
  `card_edgeFinset_eq_residualGraph_add_sum_degree_of_cliqueFree`,
  `card_edgeFinset_sub_residualGraph_of_cliqueFree`,
  `sum_card_edgeFinset_residualGraph_add_sum_degree_sq_of_cliqueFree`,
  `avg_card_edgeFinset_residualGraph_add_avg_degree_sq_of_cliqueFree`.
-  (lines 180--191): `greedyIndepVar_le_card_edgeFinset`.
- Section 4 triangle-corrected identity (lines 229--234):
  `card_edgeFinset_sub_residualGraph`, `sum_card_edgeFinset_induce_neighborSet`,
  `avg_card_edgeFinset_residualGraph_add_avg_degree_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14826

open Finset SimpleGraph

/-! ### Edge-Count Bridges and Clique-Free Preservation -/

section Helpers

/-- Every residual subgraph `G.residualGraph u` inherits `CliqueFree n` from `G`. -/
theorem cliqueFree_residualGraph {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hG : G.CliqueFree n) (u : V) : (G.residualGraph u).CliqueFree n := by
  rw [residualGraph_def]
  exact hG.comap (Embedding.induce (G.residualVerts u)).isContained

private lemma toFinset_mk_subset_iff {V : Type*} [DecidableEq V] {a b : V} {s : Finset V} :
    s(a, b).toFinset ⊆ s ↔ a ∈ s ∧ b ∈ s := by
  rw [Finset.subset_iff]
  simp only [Sym2.mem_toFinset]
  exact Sym2.ball

private lemma card_edgeFinset_residualGraph_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (u : V)
    [DecidablePred (· ∈ G.residualVerts u)] [Fintype (G.residualGraph u).edgeSet] :
    (G.residualGraph u).edgeFinset.card =
      (G.edgeFinset.filter
        fun e ↦ e.toFinset ⊆ Finset.univ.filter (· ∈ G.residualVerts u)).card := by
  classical
  let resFin : Finset V := Finset.univ.filter (· ∈ G.residualVerts u)
  let eIso : G.induce (resFin : Set V) ≃g G.residualGraph u :=
    { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have h1 : (G.residualGraph u).edgeFinset.card = (G.induce (resFin : Set V)).edgeFinset.card :=
    (Iso.card_edgeFinset_eq eIso).symm
  have h2 := G.card_filter_edgeFinset_toFinset_subset resFin
  rw [h1, ← h2]
  congr 1
  ext e
  dsimp only [resFin]
  simp [Finset.subset_iff]

private lemma card_edgeFinset_induce_neighborSet_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (u : V)
    [Fintype (G.induce (G.neighborSet u)).edgeSet] :
    (G.induce (G.neighborSet u)).edgeFinset.card =
      (G.edgeFinset.filter fun e ↦ e.toFinset ⊆ G.neighborFinset u).card := by
  classical
  let eIso : G.induce ((G.neighborFinset u : Finset V) : Set V) ≃g G.induce (G.neighborSet u) :=
    { toFun := fun x ↦ ⟨x.1, (G.mem_neighborFinset u x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (G.mem_neighborFinset u x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have h1 : (G.induce (G.neighborSet u)).edgeFinset.card =
      (G.induce ((G.neighborFinset u : Finset V) : Set V)).edgeFinset.card :=
    (Iso.card_edgeFinset_eq eIso).symm
  have h2 := G.card_filter_edgeFinset_toFinset_subset (G.neighborFinset u)
  rw [h1, ← h2]
  congr 1
  ext e
  simp

end Helpers

/-! ### General Removed-Edge and Triangle-Sum Identities -/

section GeneralEdgeLoss

/-- Swapping the double sum of vertex degrees over open neighborhoods yields the sum of squared
degrees. -/
theorem sum_sum_neighborFinset_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ u : V, ∑ w ∈ G.neighborFinset u, G.degree w = ∑ w : V, G.degree w ^ 2 := by
  classical
  calc
    ∑ u : V, ∑ w ∈ G.neighborFinset u, G.degree w
      = ∑ u : V, ∑ w : V, if G.Adj u w then G.degree w else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext w
          simp [mem_neighborFinset]
    _ = ∑ w : V, ∑ u : V, if G.Adj u w then G.degree w else 0 := Finset.sum_comm
    _ = ∑ w : V, ∑ u ∈ G.neighborFinset w, G.degree w := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext u
          simp [mem_neighborFinset, adj_comm]
    _ = ∑ w : V, G.degree w ^ 2 := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, sq]

/-- Natural-number removed-edge identity for an arbitrary finite simple graph `G` at vertex `u`:
`e(G) + e(G[N_G(u)]) = e(R_u) + ∑ w ∈ N_G(u), d_G(w)`. -/
theorem card_edgeFinset_add_induce_neighborSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (u : V)
    [Fintype (G.residualGraph u).edgeSet]
    [Fintype (G.induce (G.neighborSet u)).edgeSet] :
    G.edgeFinset.card + (G.induce (G.neighborSet u)).edgeFinset.card =
      (G.residualGraph u).edgeFinset.card + ∑ w ∈ G.neighborFinset u, G.degree w := by
  classical
  let resFin : Finset V := Finset.univ.filter (· ∈ G.residualVerts u)
  let E_keep : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ e.toFinset ⊆ resFin
  let E_rem : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ∃ w ∈ G.neighborFinset u, w ∈ e
  let E_in : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ e.toFinset ⊆ G.neighborFinset u
  have hkeep_iff : ∀ e ∈ G.edgeFinset,
      e.toFinset ⊆ resFin ↔ ¬∃ w ∈ G.neighborFinset u, w ∈ e := by
    intro e he
    rcases e with ⟨a, b⟩
    have hadj : G.Adj a b := G.mem_edgeFinset.mp he
    rw [toFinset_mk_subset_iff]
    simp only [resFin, Finset.mem_filter, Finset.mem_univ, mem_residualVerts_iff, true_and,
      mem_neighborFinset, Sym2.mem_iff]
    constructor
    · rintro ⟨⟨_, hna⟩, ⟨_, hnb⟩⟩ ⟨w, hwu, rfl | rfl⟩
      · exact hna hwu
      · exact hnb hwu
    · intro hnot
      refine ⟨⟨fun ha ↦ hnot ⟨b, ha ▸ hadj, Or.inr rfl⟩, fun ha ↦ hnot ⟨a, ha, Or.inl rfl⟩⟩,
        ⟨fun hb ↦ hnot ⟨a, hb ▸ hadj.symm, Or.inl rfl⟩, fun hb ↦ hnot ⟨b, hb, Or.inr rfl⟩⟩⟩
  have hdisj : Disjoint E_keep E_rem := by
    refine Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_
    obtain ⟨he, hk⟩ := Finset.mem_filter.mp he1
    exact ((hkeep_iff e he).mp hk) (Finset.mem_filter.mp he2).2
  have hunion : E_keep ∪ E_rem = G.edgeFinset := by
    ext e
    simp only [E_keep, E_rem, Finset.mem_union, Finset.mem_filter]
    by_cases he : e ∈ G.edgeFinset
    · have hk := hkeep_iff e he
      tauto
    · simp [he]
  have hG_part : G.edgeFinset.card = E_keep.card + E_rem.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum_deg : ∑ w ∈ G.neighborFinset u, G.degree w = E_rem.card + E_in.card := by
    calc
      ∑ w ∈ G.neighborFinset u, G.degree w
        = ∑ w ∈ G.neighborFinset u, (G.incidenceFinset w).card := by
            refine Finset.sum_congr rfl fun w _ ↦ (G.card_incidenceFinset_eq_degree w).symm
      _ = ∑ w ∈ G.neighborFinset u, ∑ e ∈ G.edgeFinset, if w ∈ e then 1 else 0 := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [G.incidenceFinset_eq_filter, Finset.card_filter]
      _ = ∑ e ∈ G.edgeFinset, ∑ w ∈ G.neighborFinset u, if w ∈ e then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ e ∈ G.edgeFinset,
            ((if e ∈ E_rem then 1 else 0) + (if e ∈ E_in then 1 else 0)) := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            rcases e with ⟨a, b⟩
            have hadj : G.Adj a b := G.mem_edgeFinset.mp he
            have hab : a ≠ b := G.ne_of_adj hadj
            have hsum_pair :
                ∑ w ∈ G.neighborFinset u, (if w ∈ s(a, b) then (1 : ℕ) else 0) =
                  (if a ∈ G.neighborFinset u then 1 else 0) +
                    (if b ∈ G.neighborFinset u then 1 else 0) := by
              have hpair :
                  ∑ w ∈ ({a, b} : Finset V), (if w ∈ G.neighborFinset u then (1 : ℕ) else 0) =
                    (if a ∈ G.neighborFinset u then 1 else 0) +
                      (if b ∈ G.neighborFinset u then 1 else 0) := Finset.sum_pair hab
              rw [← hpair, ← Finset.sum_filter, ← Finset.sum_filter]
              congr 1
              ext w
              simp [Sym2.mem_iff, and_comm]
            rw [hsum_pair]
            have hrem_iff : s(a, b) ∈ E_rem ↔
                a ∈ G.neighborFinset u ∨ b ∈ G.neighborFinset u := by
              simp only [E_rem, Finset.mem_filter, he, true_and, Sym2.mem_iff]
              exact ⟨fun ⟨w, hw, h⟩ ↦ h.elim (fun r ↦ Or.inl (r ▸ hw)) (fun r ↦ Or.inr (r ▸ hw)),
                fun h ↦ h.elim (fun ha ↦ ⟨a, ha, Or.inl rfl⟩) (fun hb ↦ ⟨b, hb, Or.inr rfl⟩)⟩
            have hin_iff : s(a, b) ∈ E_in ↔
                a ∈ G.neighborFinset u ∧ b ∈ G.neighborFinset u := by
              simp only [E_in, Finset.mem_filter, he, true_and, toFinset_mk_subset_iff]
            by_cases ha : a ∈ G.neighborFinset u <;>
              by_cases hb : b ∈ G.neighborFinset u <;>
              simp [ha, hb, hrem_iff, hin_iff]
      _ = (∑ e ∈ G.edgeFinset, if e ∈ E_rem then 1 else 0) +
            (∑ e ∈ G.edgeFinset, if e ∈ E_in then 1 else 0) := Finset.sum_add_distrib
      _ = E_rem.card + E_in.card := by
            rw [← Finset.card_filter, ← Finset.card_filter]
            have hf1 : G.edgeFinset.filter (· ∈ E_rem) = E_rem := by
              ext e
              simp only [E_rem, Finset.mem_filter]
              tauto
            have hf2 : G.edgeFinset.filter (· ∈ E_in) = E_in := by
              ext e
              simp only [E_in, Finset.mem_filter]
              tauto
            rw [hf1, hf2]
  have hkeep_eq : (G.residualGraph u).edgeFinset.card = E_keep.card := by
    simpa [E_keep, resFin] using card_edgeFinset_residualGraph_eq_filter G u
  have hin_eq : (G.induce (G.neighborSet u)).edgeFinset.card = E_in.card :=
    card_edgeFinset_induce_neighborSet_eq_filter G u
  omega

/-- Integer removed-edge identity for an arbitrary finite simple graph `G` at vertex `u`. -/
theorem card_edgeFinset_sub_residualGraph_int {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (u : V)
    [Fintype (G.residualGraph u).edgeSet]
    [Fintype (G.induce (G.neighborSet u)).edgeSet] :
    (G.edgeFinset.card : ℤ) - ((G.residualGraph u).edgeFinset.card : ℤ) =
      ∑ w ∈ G.neighborFinset u, (G.degree w : ℤ) -
        ((G.induce (G.neighborSet u)).edgeFinset.card : ℤ) := by
  have h := card_edgeFinset_add_induce_neighborSet G u
  have hZ : (G.edgeFinset.card : ℤ) + ((G.induce (G.neighborSet u)).edgeFinset.card : ℤ) =
      ((G.residualGraph u).edgeFinset.card : ℤ) + ∑ w ∈ G.neighborFinset u, (G.degree w : ℤ) := by
    exact_mod_cast h
  linarith

/-- Real-valued removed-edge identity for an arbitrary finite simple graph `G` at vertex `u`. -/
theorem card_edgeFinset_sub_residualGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (u : V)
    [Fintype (G.residualGraph u).edgeSet]
    [Fintype (G.induce (G.neighborSet u)).edgeSet] :
    (G.edgeFinset.card : ℝ) - ((G.residualGraph u).edgeFinset.card : ℝ) =
      ∑ w ∈ G.neighborFinset u, (G.degree w : ℝ) -
        ((G.induce (G.neighborSet u)).edgeFinset.card : ℝ) := by
  have h := card_edgeFinset_add_induce_neighborSet G u
  have hR : (G.edgeFinset.card : ℝ) + ((G.induce (G.neighborSet u)).edgeFinset.card : ℝ) =
      ((G.residualGraph u).edgeFinset.card : ℝ) + ∑ w ∈ G.neighborFinset u, (G.degree w : ℝ) := by
    exact_mod_cast h
  linarith

/-- Summing neighborhood edge counts `e(G[N_G(u)])` over all `u : V` counts every triangle of `G`
exactly three times. -/
theorem sum_card_edgeFinset_induce_neighborSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [∀ u, Fintype (G.induce (G.neighborSet u)).edgeSet] :
    ∑ u : V, (G.induce (G.neighborSet u)).edgeFinset.card =
      3 * (G.cliqueFinset 3).card := by
  classical
  have htoFinset_pair : ∀ {a b : V}, s(a, b).toFinset = {a, b} := by
    intro a b
    ext x
    simp [Sym2.mem_toFinset]
  have hfib : ∀ u : V, (G.induce (G.neighborSet u)).edgeFinset.card =
      ((G.cliqueFinset 3).filter fun T ↦ u ∈ T).card := by
    intro u
    rw [card_edgeFinset_induce_neighborSet_eq_filter G u]
    refine Finset.card_bij (fun e _ ↦ insert u e.toFinset) ?_ ?_ ?_
    · intro e he
      obtain ⟨heG, heN⟩ := Finset.mem_filter.mp he
      rcases e with ⟨a, b⟩
      have hab : G.Adj a b := G.mem_edgeFinset.mp heG
      rw [toFinset_mk_subset_iff, mem_neighborFinset, mem_neighborFinset] at heN
      have h3 : G.IsNClique 3 {u, a, b} := is3Clique_triple_iff.mpr ⟨heN.1, heN.2, hab⟩
      refine Finset.mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ?_, Finset.mem_insert_self u _⟩
      rwa [htoFinset_pair]
    · intro e₁ he₁ e₂ he₂ hinj
      obtain ⟨he₁G, he₁N⟩ := Finset.mem_filter.mp he₁
      obtain ⟨he₂G, he₂N⟩ := Finset.mem_filter.mp he₂
      have hu₁ : u ∉ e₁.toFinset := fun hu ↦ G.loopless.irrefl u
        ((G.mem_neighborFinset u u).mp (he₁N hu))
      have hu₂ : u ∉ e₂.toFinset := fun hu ↦ G.loopless.irrefl u
        ((G.mem_neighborFinset u u).mp (he₂N hu))
      have heq_set : e₁.toFinset = e₂.toFinset := by
        have h_er := congrArg (fun s : Finset V ↦ s.erase u) hinj
        rwa [Finset.erase_insert hu₁, Finset.erase_insert hu₂] at h_er
      rcases e₁ with ⟨a₁, b₁⟩
      rcases e₂ with ⟨a₂, b₂⟩
      have ha₁b₁ : a₁ ≠ b₁ := G.ne_of_adj (G.mem_edgeFinset.mp he₁G)
      rw [htoFinset_pair, htoFinset_pair] at heq_set
      have h1 : a₁ = a₂ ∨ a₁ = b₂ := by
        simpa using (Finset.ext_iff.mp heq_set a₁).mp (by simp)
      have h2 : b₁ = a₂ ∨ b₁ = b₂ := by
        simpa using (Finset.ext_iff.mp heq_set b₁).mp (by simp)
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl ha₁b₁
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl ha₁b₁
    · intro T hT
      obtain ⟨hT3, huT⟩ := Finset.mem_filter.mp hT
      have hT_cl : G.IsNClique 3 T := mem_cliqueFinset_iff.mp hT3
      have hcard_er : (T.erase u).card = 2 := by
        rw [Finset.card_erase_of_mem huT, hT_cl.card_eq]
      obtain ⟨a, b, hab, hT_er⟩ := Finset.card_eq_two.mp hcard_er
      have haT : a ∈ T := Finset.mem_of_mem_erase (hT_er ▸ Finset.mem_insert_self a {b})
      have hbT : b ∈ T :=
        Finset.mem_of_mem_erase (hT_er ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      have hau : a ≠ u := Finset.ne_of_mem_erase (hT_er ▸ Finset.mem_insert_self a {b})
      have hbu : b ≠ u :=
        Finset.ne_of_mem_erase (hT_er ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      have hadj_ab : G.Adj a b := hT_cl.isClique haT hbT hab
      have hadj_ua : G.Adj u a := hT_cl.isClique huT haT hau.symm
      have hadj_ub : G.Adj u b := hT_cl.isClique huT hbT hbu.symm
      refine ⟨s(a, b), Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj_ab, ?_⟩, ?_⟩
      · rw [toFinset_mk_subset_iff, mem_neighborFinset, mem_neighborFinset]
        exact ⟨hadj_ua, hadj_ub⟩
      · rw [htoFinset_pair, ← hT_er]
        exact Finset.insert_erase huT
  calc
    ∑ u : V, (G.induce (G.neighborSet u)).edgeFinset.card
      = ∑ u : V, ((G.cliqueFinset 3).filter fun T ↦ u ∈ T).card :=
          Finset.sum_congr rfl fun u _ ↦ hfib u
    _ = ∑ u : V, ∑ T ∈ G.cliqueFinset 3, if u ∈ T then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.card_filter _ _
    _ = ∑ T ∈ G.cliqueFinset 3, ∑ u : V, if u ∈ T then 1 else 0 := Finset.sum_comm
    _ = ∑ T ∈ G.cliqueFinset 3, T.card := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ _T ∈ G.cliqueFinset 3, 3 :=
          Finset.sum_congr rfl fun T hT ↦ (mem_cliqueFinset_iff.mp hT).card_eq
    _ = 3 * (G.cliqueFinset 3).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- General triangle-corrected edge-loss sum identity in `ℕ` for any finite simple graph `G`. -/
theorem sum_card_edgeFinset_residualGraph_add_sum_degree_sq {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet]
    [∀ u, Fintype (G.residualGraph u).edgeSet] :
    ∑ u : V, (G.residualGraph u).edgeFinset.card + ∑ u : V, G.degree u ^ 2 =
      Fintype.card V * G.edgeFinset.card + 3 * (G.cliqueFinset 3).card := by
  classical
  have hsum : ∑ u : V, (G.edgeFinset.card + (G.induce (G.neighborSet u)).edgeFinset.card) =
      ∑ u : V, ((G.residualGraph u).edgeFinset.card + ∑ w ∈ G.neighborFinset u, G.degree w) :=
    Finset.sum_congr rfl fun u _ ↦ card_edgeFinset_add_induce_neighborSet G u
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [sum_card_edgeFinset_induce_neighborSet G, sum_sum_neighborFinset_degree G] at hsum
  exact hsum.symm

/-- Cleared-denominator real-valued triangle-corrected edge-loss identity for any finite simple
graph `G`. -/
theorem sum_card_edgeFinset_residualGraph_add_sum_degree_sq_real {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet]
    [∀ u, Fintype (G.residualGraph u).edgeSet] :
    ∑ u : V, ((G.residualGraph u).edgeFinset.card : ℝ) + ∑ u : V, (G.degree u : ℝ) ^ 2 =
      (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) + 3 * ((G.cliqueFinset 3).card : ℝ) := by
  exact_mod_cast sum_card_edgeFinset_residualGraph_add_sum_degree_sq G

/-- Averaged real-valued triangle-corrected edge-loss identity for any nonempty finite simple
graph `G`. -/
theorem avg_card_edgeFinset_residualGraph_add_avg_degree_sq {V : Type*} [Fintype V]
    [Nonempty V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.edgeSet] [∀ u, Fintype (G.residualGraph u).edgeSet] :
    (Fintype.card V : ℝ)⁻¹ * ∑ u : V, ((G.residualGraph u).edgeFinset.card : ℝ) +
        (Fintype.card V : ℝ)⁻¹ * ∑ u : V, (G.degree u : ℝ) ^ 2 =
      (G.edgeFinset.card : ℝ) +
        3 * ((G.cliqueFinset 3).card : ℝ) / (Fintype.card V : ℝ) := by
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum := sum_card_edgeFinset_residualGraph_add_sum_degree_sq_real G
  calc
    (Fintype.card V : ℝ)⁻¹ * ∑ u : V, ((G.residualGraph u).edgeFinset.card : ℝ) +
        (Fintype.card V : ℝ)⁻¹ * ∑ u : V, (G.degree u : ℝ) ^ 2
      = (Fintype.card V : ℝ)⁻¹ *
          (∑ u : V, ((G.residualGraph u).edgeFinset.card : ℝ) +
            ∑ u : V, (G.degree u : ℝ) ^ 2) := by ring
    _ = (Fintype.card V : ℝ)⁻¹ *
          ((Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) +
            3 * ((G.cliqueFinset 3).card : ℝ)) := by rw [hsum]
    _ = (G.edgeFinset.card : ℝ) +
          3 * ((G.cliqueFinset 3).card : ℝ) / (Fintype.card V : ℝ) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul, div_eq_inv_mul, mul_comm]

end GeneralEdgeLoss

/-! ### Triangle-Free Edge-Loss Identity -/

section TriangleFreeEdgeLoss

/-- In a triangle-free graph `G`, the open neighborhood `G.neighborSet u` induces an edgeless
subgraph. -/
theorem induce_neighborSet_eq_bot_of_cliqueFree {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 3) (u : V) : G.induce (G.neighborSet u) = ⊥ := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp only [induce_adj, bot_adj, iff_false]
  intro hadj
  exact G.isIndepSet_neighborSet_of_triangleFree hG u ha hb (G.ne_of_adj hadj) hadj

/-- In a triangle-free graph `G`, `G.induce (G.neighborSet u)` has zero edges. -/
theorem card_edgeFinset_induce_neighborSet_eq_zero_of_cliqueFree {V : Type*}
    {G : SimpleGraph V} (hG : G.CliqueFree 3) (u : V)
    [Fintype (G.induce (G.neighborSet u)).edgeSet] :
    (G.induce (G.neighborSet u)).edgeFinset.card = 0 := by
  have hbot : G.induce (G.neighborSet u) = ⊥ := induce_neighborSet_eq_bot_of_cliqueFree hG u
  have hcard : (G.induce (G.neighborSet u)).edgeFinset.card =
      (⊥ : SimpleGraph (G.neighborSet u)).edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
    refine Fintype.card_congr ?_
    simp only [hbot]
    exact Equiv.refl _
  rw [hcard, SimpleGraph.edgeFinset_bot, Finset.card_empty]

/-- Natural-number single-vertex edge loss in a triangle-free finite simple graph `G`:
`e(G) = e(R_u) + ∑ w ∈ N_G(u), d_G(w)`. -/
theorem card_edgeFinset_eq_residualGraph_add_sum_degree_of_cliqueFree {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hG : G.CliqueFree 3) (u : V) [Fintype (G.residualGraph u).edgeSet] :
    G.edgeFinset.card =
      (G.residualGraph u).edgeFinset.card + ∑ w ∈ G.neighborFinset u, G.degree w := by
  classical
  have h := card_edgeFinset_add_induce_neighborSet G u
  rw [card_edgeFinset_induce_neighborSet_eq_zero_of_cliqueFree hG u, add_zero] at h
  exact h

/-- Real-valued single-vertex edge loss in a triangle-free finite simple graph `G`:
`e(G) - e(R_u) = ∑ w ∈ N_G(u), d_G(w)`. -/
theorem card_edgeFinset_sub_residualGraph_of_cliqueFree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hG : G.CliqueFree 3) (u : V) [Fintype (G.residualGraph u).edgeSet] :
    (G.edgeFinset.card : ℝ) - ((G.residualGraph u).edgeFinset.card : ℝ) =
      ∑ w ∈ G.neighborFinset u, (G.degree w : ℝ) := by
  have h := card_edgeFinset_eq_residualGraph_add_sum_degree_of_cliqueFree G hG u
  have hR : (G.edgeFinset.card : ℝ) =
      ((G.residualGraph u).edgeFinset.card : ℝ) + ∑ w ∈ G.neighborFinset u, (G.degree w : ℝ) := by
    exact_mod_cast h
  linarith

/-- Cleared-denominator natural-number edge-loss identity for any finite triangle-free simple
graph `G`: `∑ u, e(R_u) + ∑ u, d_G(u)^2 = n * e(G)`. -/
theorem sum_card_edgeFinset_residualGraph_add_sum_degree_sq_of_cliqueFree {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet]
    [∀ u, Fintype (G.residualGraph u).edgeSet] (hG : G.CliqueFree 3) :
    ∑ u : V, (G.residualGraph u).edgeFinset.card + ∑ u : V, G.degree u ^ 2 =
      Fintype.card V * G.edgeFinset.card := by
  classical
  have h := sum_card_edgeFinset_residualGraph_add_sum_degree_sq G
  rw [hG.cliqueFinset, Finset.card_empty, mul_zero, add_zero] at h
  exact h

/-- Cleared-denominator real-valued edge-loss identity for any finite triangle-free simple
graph `G`: `∑ u, e(R_u) + ∑ u, d_G(u)^2 = n * e(G)`. -/
theorem sum_card_edgeFinset_residualGraph_add_sum_degree_sq_real_of_cliqueFree {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet]
    [∀ u, Fintype (G.residualGraph u).edgeSet] (hG : G.CliqueFree 3) :
    ∑ u : V, ((G.residualGraph u).edgeFinset.card : ℝ) + ∑ u : V, (G.degree u : ℝ) ^ 2 =
      (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) := by
  exact_mod_cast sum_card_edgeFinset_residualGraph_add_sum_degree_sq_of_cliqueFree G hG

/-- Averaged edge-loss identity for any nonempty finite triangle-free simple graph `G`:
`n⁻¹ ∑ u, e(R_u) + n⁻¹ ∑ u, d_G(u)^2 = e(G)`. -/
theorem avg_card_edgeFinset_residualGraph_add_avg_degree_sq_of_cliqueFree {V : Type*}
    [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.edgeSet] [∀ u, Fintype (G.residualGraph u).edgeSet]
    (hG : G.CliqueFree 3) :
    (Fintype.card V : ℝ)⁻¹ * ∑ u : V, ((G.residualGraph u).edgeFinset.card : ℝ) +
        (Fintype.card V : ℝ)⁻¹ * ∑ u : V, (G.degree u : ℝ) ^ 2 =
      (G.edgeFinset.card : ℝ) := by
  classical
  have h := avg_card_edgeFinset_residualGraph_add_avg_degree_sq G
  rw [hG.cliqueFinset, Finset.card_empty, Nat.cast_zero, mul_zero, zero_div, add_zero] at h
  exact h

end TriangleFreeEdgeLoss

/-! ### Elementary Edge-Count Variance Bound -/

section BaselineBound

private lemma greedyIndepVar_le_card_edgeFinset_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet],
      Fintype.card V = n → G.CliqueFree 3 → G.greedyIndepVar ≤ (G.edgeFinset.card : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ G _ hn hG
    rcases isEmpty_or_nonempty V with hEmpty | hNonempty
    · rw [G.greedyIndepVar_of_isEmpty]
      exact Nat.cast_nonneg _
    · classical
      have hvar := greedyIndepVar_eq_avg_add_bias_sq G
      have hres : ∀ u : V, (G.residualGraph u).greedyIndepVar ≤
          ((G.residualGraph u).edgeFinset.card : ℝ) := fun u ↦
        ih (Fintype.card (G.residualVerts u)) (hn ▸ G.card_residualVerts_lt u)
          (G.residualGraph u) rfl (cliqueFree_residualGraph hG u)
      have hbias : ∀ u : V, firstChoiceBias G u ^ 2 ≤ (G.degree u : ℝ) ^ 2 := fun u ↦ by
        rw [← sq_abs (firstChoiceBias G u)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_firstChoiceBias_le_degree G u) 2
      have hsum_res :
          (Fintype.card V : ℝ)⁻¹ * ∑ u : V, (G.residualGraph u).greedyIndepVar ≤
            (Fintype.card V : ℝ)⁻¹ * ∑ u : V, ((G.residualGraph u).edgeFinset.card : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hres u)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
      have hsum_bias :
          (Fintype.card V : ℝ)⁻¹ * ∑ u : V, firstChoiceBias G u ^ 2 ≤
            (Fintype.card V : ℝ)⁻¹ * ∑ u : V, (G.degree u : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hbias u)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
      have hedges := avg_card_edgeFinset_residualGraph_add_avg_degree_sq_of_cliqueFree G hG
      linarith

/-- Elementary edge-count variance bound: for every finite triangle-free simple graph `G`,
`G.greedyIndepVar ≤ G.edgeFinset.card`. -/
theorem greedyIndepVar_le_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hG : G.CliqueFree 3) :
    G.greedyIndepVar ≤ (G.edgeFinset.card : ℝ) :=
  greedyIndepVar_le_card_edgeFinset_aux (Fintype.card V) G rfl hG

end BaselineBound

end Papers.arxiv_2609_14826

end
