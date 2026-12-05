module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abel Cabrera-Martínez, José Luis
López-Carmona, Ismael Rios-Villamar, and Alejandro Serrano-Díaz, "Independent domination in
central graphs", arXiv:2609.16357 (v1), https://arxiv.org/abs/2609.16357v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_16357.CliqueFormula

import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.IntervalCases

/-!
# Degree Bounds, Regular Graphs, and Iterated Central Graphs

Degree-extremal bounds and closed formulas for the independent domination number of central graphs
$\mathtt{C}(G)$ and iterated central graphs $\mathtt{C}^2(G)$, formalizing the degree-bound,
regular-graph, and iterated-central-graph results of Abel Cabrera-Martínez, José Luis
López-Carmona, Ismael Rios-Villamar, and Alejandro Serrano-Díaz, *Independent domination in central
graphs* (`arXiv:2609.16357v1`), together with concrete benchmark verifications on the $5$-vertex
graph of Figure 1.

Specifically, this module establishes:
* for every finite connected non-complete graph $G$ with $|E(G)| \ge 2$,
  $$|E(G)| - \frac{\omega(G)(2\Delta(G) - \omega(G) - 1)}{2} \le i(\mathtt{C}(G)) \le
    |E(G)| - \frac{\omega(G)(2\delta(G) - \omega(G) - 1)}{2}$$
  over $\mathbb{R}$ (`SimpleGraph.indepDominationNumber_centralGraph_bounds`,
  `SimpleGraph.le_indepDominationNumber_centralGraph_of_ne_top`, and
  `SimpleGraph.indepDominationNumber_centralGraph_le_of_ne_top`);
* for every finite connected non-complete $k$-regular graph $G$ of order $n \ge 3$,
  $$i(\mathtt{C}(G)) = \frac{nk + \omega(G)^2 - (2k - 1)\omega(G)}{2}$$
  (`SimpleGraph.indepDominationNumber_centralGraph_of_isRegularOfDegree`);
* for every finite connected graph $G$ of order $n \ge 3$ and size $m = |E(G)|$ (including $K_n$),
  $$i(\mathtt{C}^2(G)) = m + \frac{n(n - 1)}{2} + \frac{\alpha(G)^2 - \alpha(G)(2n - 3)}{2}$$
  (`SimpleGraph.indepDominationNumber_centralGraph_centralGraph`);
* concrete benchmark and joint non-vacuity verifications on the $5$-vertex graph `figureOneGraph`
  from Figure 1 of the source (`SimpleGraph.figureOneGraph`).

## Main declarations

* **Degree bounds on $i(\mathtt{C}(G))$**:
  `SimpleGraph.le_indepDominationNumber_centralGraph_of_ne_top`,
  `SimpleGraph.indepDominationNumber_centralGraph_le_of_ne_top`,
  `SimpleGraph.indepDominationNumber_centralGraph_bounds`.
* **Closed formula for $k$-regular graphs**:
  `SimpleGraph.indepDominationNumber_centralGraph_of_isRegularOfDegree`.
* **Closed formula for the iterated central graph $\mathtt{C}^2(G)$**:
  `SimpleGraph.indepDominationNumber_centralGraph_centralGraph`.
* **Figure 1 benchmark graph and verifications**:
  `SimpleGraph.figureOneGraph`, `SimpleGraph.connected_figureOneGraph`,
  `SimpleGraph.ncard_edgeSet_figureOneGraph`, `SimpleGraph.figureOneGraph_ne_top`,
  `SimpleGraph.cliqueNum_figureOneGraph`, `SimpleGraph.indepNum_figureOneGraph`,
  `SimpleGraph.minDegree_figureOneGraph`, `SimpleGraph.maxDegree_figureOneGraph`,
  `SimpleGraph.isIndepDominatingSet_figureOneGraph_pair`,
  `SimpleGraph.indepDominationNumber_figureOneGraph`,
  `SimpleGraph.isIndepDominatingSet_centralGraph_figureOneGraph_three`,
  `SimpleGraph.isIndepDominatingSet_centralGraph_figureOneGraph_four`,
  `SimpleGraph.indepDominationNumber_centralGraph_figureOneGraph`,
  `SimpleGraph.indepDominationNumber_centralGraph_centralGraph_figureOneGraph`.

## Source correspondence

Anchored to `IndDomCentral_Article_.tex`:
* `\label{theo-lower-upper-bounds}` (lines 359–417):
  `SimpleGraph.le_indepDominationNumber_centralGraph_of_ne_top`,
  `SimpleGraph.indepDominationNumber_centralGraph_le_of_ne_top`,
  `SimpleGraph.indepDominationNumber_centralGraph_bounds`.
* Unlabelled regular-graph corollary (lines 422–425):
  `SimpleGraph.indepDominationNumber_centralGraph_of_isRegularOfDegree`.
* Unlabelled iterated-central-graph theorem on $\mathtt{C}^2(G)$ (lines 544–625):
  `SimpleGraph.indepDominationNumber_centralGraph_centralGraph`.
* `\label{fig-central}` & Section 1 (lines 85–146, 158):
  `SimpleGraph.figureOneGraph` and benchmark invariant theorems.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2609_16357

/-! ### 1. Degree Bounds on $i(\mathtt{C}(G))$ and $k$-Regular Corollary -/

section DegreeBounds

variable {V : Type*} [Fintype V]

private lemma three_le_card_of_two_le_ncard_edgeSet {G : SimpleGraph V}
    (hm : 2 ≤ G.edgeSet.ncard) : 3 ≤ Fintype.card V := by
  classical
  have hedge : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  have hle : 2 ≤ (Fintype.card V).choose 2 :=
    (hm.trans_eq hedge).trans G.card_edgeFinset_le_card_choose_two
  by_contra! hlt
  interval_cases Fintype.card V <;> simp at hle

private lemma two_le_ncard_edgeSet_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (hn : 3 ≤ Fintype.card V) : 2 ≤ G.edgeSet.ncard := by
  have htree := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at htree
  omega

private lemma cliqueNum_le_maxDegree_of_connected_of_ne_top {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G ≠ ⊤) :
    G.cliqueNum ≤ G.maxDegree := by
  classical
  obtain ⟨B, hB⟩ := G.exists_isNClique_cliqueNum
  have hB_ne : B.Nonempty := by
    obtain ⟨v₀⟩ := hconn.nonempty
    have h1 : 1 ≤ G.cliqueNum := by
      have hcl : G.IsClique (({v₀} : Finset V) : Set V) := by simp
      simpa using hcl.card_le_cliqueNum
    exact card_pos.mp (hB.card_eq ▸ h1)
  have hnot_univ : B ≠ Finset.univ := by
    intro huniv
    apply hne
    ext u v
    exact ⟨G.ne_of_adj, fun huv ↦ hB.isClique (by simp [huniv]) (by simp [huniv]) huv⟩
  obtain ⟨z, hzB⟩ : ∃ z : V, z ∉ B := by
    by_contra! hall
    exact hnot_univ (eq_univ_iff_forall.mpr hall)
  obtain ⟨u₀, hu₀B⟩ := hB_ne
  obtain ⟨p⟩ := hconn.preconnected u₀ z
  have hex : ∀ {x y : V} (q : G.Walk x y), x ∈ B → y ∉ B →
      ∃ u ∈ B, ∃ w ∉ B, G.Adj u w := by
    intro x y q hx hy
    induction q with
    | nil => exact absurd hx hy
    | @cons x v _ hxv _ ih =>
      by_cases hv : v ∈ B
      · exact ih hv hy
      · exact ⟨x, hx, v, hv, hxv⟩
  obtain ⟨u, huB, w, hwB, huw⟩ := hex p hu₀B hzB
  have hsub : insert w (B.erase u) ⊆ G.neighborFinset u := fun x hx ↦ by
    rw [mem_neighborFinset]
    rcases mem_insert.mp hx with rfl | hx'
    · exact huw
    · exact hB.isClique huB (mem_of_mem_erase hx') (ne_of_mem_erase hx').symm
  have hw_erase : w ∉ B.erase u := fun h ↦ hwB (mem_of_mem_erase h)
  have hcard : B.card ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree u]
    calc
      B.card = #(insert w (B.erase u)) := by
        rw [card_insert_of_notMem hw_erase, card_erase_of_mem huB]
        have : 1 ≤ B.card := card_pos.mpr ⟨u, huB⟩
        omega
      _ ≤ #(G.neighborFinset u) := card_le_card hsub
  exact (hB.card_eq.symm.trans_le hcard).trans (G.degree_le_maxDegree u)

private lemma indepDominationNumber_centralGraph_le_of_connected (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hm : 2 ≤ G.edgeSet.ncard) :
    ((centralGraph G).indepDominationNumber : ℝ) ≤
      (G.edgeSet.ncard : ℝ) -
        (G.cliqueNum : ℝ) * (2 * (G.minDegree : ℝ) - (G.cliqueNum : ℝ) - 1) / 2 := by
  classical
  have hn : 3 ≤ Fintype.card V := three_le_card_of_two_le_ncard_edgeSet hm
  obtain ⟨B, hB⟩ := G.exists_isNClique_cliqueNum
  have hB_ne : B.Nonempty := by
    obtain ⟨v₀⟩ := hconn.nonempty
    have h1 : 1 ≤ G.cliqueNum := by
      have hcl : G.IsClique (({v₀} : Finset V) : Set V) := by simp
      simpa using hcl.card_le_cliqueNum
    exact card_pos.mp (hB.card_eq ▸ h1)
  have hpriv : privateNeighborIndicator G (B : Set V) = 0 :=
    privateNeighborIndicator_eq_zero_of_isNClique_cliqueNum hB
  have hle_nat : (centralGraph G).indepDominationNumber ≤
      B.card + (G.induce (B : Set V)ᶜ).edgeSet.ncard := by
    have h := indepDominationNumber_centralGraph_le_of_nonempty_isClique hB_ne hB.isClique
    rw [hpriv, Nat.add_zero] at h
    exact h
  have hle_real : ((centralGraph G).indepDominationNumber : ℝ) ≤
      (B.card : ℝ) + ((G.induce (B : Set V)ᶜ).edgeSet.ncard : ℝ) := by
    exact_mod_cast hle_nat
  have hedge : (#G.edgeFinset : ℝ) = (G.edgeSet.ncard : ℝ) := by
    have h : G.edgeSet.ncard = #G.edgeFinset := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    exact_mod_cast h.symm
  have hdeg_lb : (B.card : ℝ) * (G.minDegree : ℝ) ≤ ∑ v ∈ B, (G.degree v : ℝ) := by
    calc
      (B.card : ℝ) * (G.minDegree : ℝ) = ∑ _v ∈ B, (G.minDegree : ℝ) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ B, (G.degree v : ℝ) :=
        sum_le_sum fun v _ ↦ Nat.cast_le.mpr (G.minDegree_le_degree v)
  have hdel := IsClique.ncard_edgeSet_induce_compl_real hB.isClique
  rw [hedge] at hdel
  have hBc : (B.card : ℝ) = (G.cliqueNum : ℝ) := by exact_mod_cast hB.card_eq
  have _ : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  nlinarith [hle_real, hdel, hdeg_lb, hBc]

/-- Maximum-degree lower bound on the independent domination number of `centralGraph G` for any
finite connected non-complete graph `G` with at least `2` edges:
`|E(G)| - ω(G)(2Δ(G) - ω(G) - 1) / 2 ≤ i(C(G))`. -/
theorem le_indepDominationNumber_centralGraph_of_ne_top (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hm : 2 ≤ G.edgeSet.ncard) (hne : G ≠ ⊤) :
    (G.edgeSet.ncard : ℝ) -
        (G.cliqueNum : ℝ) * (2 * (G.maxDegree : ℝ) - (G.cliqueNum : ℝ) - 1) / 2 ≤
      ((centralGraph G).indepDominationNumber : ℝ) := by
  classical
  have hn : 3 ≤ Fintype.card V := three_le_card_of_two_le_ncard_edgeSet hm
  obtain ⟨S, hS_ne, hS_cl, _, hS_eq⟩ :=
    exists_nonempty_isClique_indepDominationNumber_centralGraph G hconn hn
  have hS_real : ((centralGraph G).indepDominationNumber : ℝ) =
      (S.card : ℝ) + ((G.induce (S : Set V)ᶜ).edgeSet.ncard : ℝ) := by
    exact_mod_cast hS_eq
  have hedge : (#G.edgeFinset : ℝ) = (G.edgeSet.ncard : ℝ) := by
    have h : G.edgeSet.ncard = #G.edgeFinset := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    exact_mod_cast h.symm
  have hdeg_ub : ∑ v ∈ S, (G.degree v : ℝ) ≤ (S.card : ℝ) * (G.maxDegree : ℝ) := by
    calc
      ∑ v ∈ S, (G.degree v : ℝ) ≤ ∑ _v ∈ S, (G.maxDegree : ℝ) :=
        sum_le_sum fun v _ ↦ Nat.cast_le.mpr (G.degree_le_maxDegree v)
      _ = (S.card : ℝ) * (G.maxDegree : ℝ) := by rw [sum_const, nsmul_eq_mul]
  have hdel := IsClique.ncard_edgeSet_induce_compl_real hS_cl
  rw [hedge] at hdel
  have hquad_le : cliqueEdgeQuad G.maxDegree (G.cliqueNum : ℝ) ≤
      cliqueEdgeQuad G.maxDegree (S.card : ℝ) :=
    cliqueEdgeQuad_natCast_le_of_le (card_pos.mpr hS_ne) hS_cl.card_le_cliqueNum
      (cliqueNum_le_maxDegree_of_connected_of_ne_top hconn hne)
  rw [cliqueEdgeQuad_def, cliqueEdgeQuad_def] at hquad_le
  linarith

/-- Degree-extremal lower and upper bounds on the independent domination number of `centralGraph G`
for any finite connected non-complete graph `G` with at least `2` edges:
`|E(G)| - ω(G)(2Δ(G) - ω(G) - 1) / 2 ≤ i(C(G)) ≤ |E(G)| - ω(G)(2δ(G) - ω(G) - 1) / 2`. -/
theorem indepDominationNumber_centralGraph_bounds (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hm : 2 ≤ G.edgeSet.ncard) (hne : G ≠ ⊤) :
    (G.edgeSet.ncard : ℝ) -
        (G.cliqueNum : ℝ) * (2 * (G.maxDegree : ℝ) - (G.cliqueNum : ℝ) - 1) / 2 ≤
      ((centralGraph G).indepDominationNumber : ℝ) ∧
    ((centralGraph G).indepDominationNumber : ℝ) ≤
      (G.edgeSet.ncard : ℝ) -
        (G.cliqueNum : ℝ) * (2 * (G.minDegree : ℝ) - (G.cliqueNum : ℝ) - 1) / 2 :=
  ⟨le_indepDominationNumber_centralGraph_of_ne_top G hconn hm hne,
    indepDominationNumber_centralGraph_le_of_connected G hconn hm⟩

/-- Minimum-degree upper bound on the independent domination number of `centralGraph G` for any
finite connected non-complete graph `G` with at least `2` edges:
`i(C(G)) ≤ |E(G)| - ω(G)(2δ(G) - ω(G) - 1) / 2`. -/
theorem indepDominationNumber_centralGraph_le_of_ne_top (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hm : 2 ≤ G.edgeSet.ncard) (hne : G ≠ ⊤) :
    ((centralGraph G).indepDominationNumber : ℝ) ≤
      (G.edgeSet.ncard : ℝ) -
        (G.cliqueNum : ℝ) * (2 * (G.minDegree : ℝ) - (G.cliqueNum : ℝ) - 1) / 2 :=
  (indepDominationNumber_centralGraph_bounds G hconn hm hne).2

/-- Closed formula for the independent domination number of `centralGraph G` when `G` is a finite
connected non-complete `k`-regular graph on at least `3` vertices:
`i(C(G)) = (|V| k + ω(G)^2 - (2k - 1) ω(G)) / 2`. -/
theorem indepDominationNumber_centralGraph_of_isRegularOfDegree (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected) (hreg : G.IsRegularOfDegree k)
    (hn : 3 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    ((centralGraph G).indepDominationNumber : ℝ) =
      ((Fintype.card V : ℝ) * (k : ℝ) + (G.cliqueNum : ℝ) ^ 2 -
        (2 * (k : ℝ) - 1) * (G.cliqueNum : ℝ)) / 2 := by
  classical
  have hm : 2 ≤ G.edgeSet.ncard := two_le_ncard_edgeSet_of_connected hconn hn
  have hneV : Nonempty V := hconn.nonempty
  obtain ⟨hlow, hhigh⟩ := indepDominationNumber_centralGraph_bounds G hconn hm hne
  rw [hreg.maxDegree_eq] at hlow
  rw [hreg.minDegree_eq] at hhigh
  have hhand : 2 * G.edgeSet.ncard = Fintype.card V * k := by
    have hs := G.sum_degrees_eq_twice_card_edges
    have hedge : G.edgeSet.ncard = #G.edgeFinset := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    simp only [hreg.degree_eq, sum_const, card_univ, smul_eq_mul, ← hedge] at hs
    exact hs.symm
  have hhand_real : 2 * (G.edgeSet.ncard : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) := by
    exact_mod_cast hhand
  nlinarith

end DegreeBounds

/-! ### 2. Closed Formula for the Iterated Central Graph $\mathtt{C}^2(G)$ -/

section IteratedCentralGraph

variable {V : Type*} [Fintype V]

/-- Closed formula for the independent domination number of the iterated central graph
`G.centralGraph.centralGraph` ($\mathtt{C}^2(G)$) of any finite connected graph `G` on at least `3`
vertices:
`i(C^2(G)) = |E(G)| + |V|(|V| - 1) / 2 + (α(G)^2 - α(G)(2|V| - 3)) / 2`. -/
theorem indepDominationNumber_centralGraph_centralGraph (G : SimpleGraph V) (hconn : G.Connected)
    (hn : 3 ≤ Fintype.card V) :
    ((centralGraph (centralGraph G)).indepDominationNumber : ℝ) =
      (G.edgeSet.ncard : ℝ) + (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 +
        ((G.indepNum : ℝ) ^ 2 - (G.indepNum : ℝ) * (2 * (Fintype.card V : ℝ) - 3)) / 2 := by
  classical
  have hm : 2 ≤ G.edgeSet.ncard := two_le_ncard_edgeSet_of_connected hconn hn
  have hn_sub : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hH_edges : (#(centralGraph G).edgeFinset : ℝ) =
      (G.edgeSet.ncard : ℝ) + (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
    have h : (centralGraph G).edgeSet.ncard = #(centralGraph G).edgeFinset := by
      rw [← (centralGraph G).coe_edgeFinset, Set.ncard_coe_finset]
    have hc : (#(centralGraph G).edgeFinset : ℝ) = ((centralGraph G).edgeSet.ncard : ℝ) := by
      exact_mod_cast h.symm
    rw [hc, ncard_edgeSet_centralGraph_real G]
  -- Upper bound valid for every connected `G` with `3 ≤ Fintype.card V`.
  have h_upper : ((centralGraph (centralGraph G)).indepDominationNumber : ℝ) ≤
      (G.edgeSet.ncard : ℝ) + (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 +
        ((G.indepNum : ℝ) ^ 2 - (G.indepNum : ℝ) * (2 * (Fintype.card V : ℝ) - 3)) / 2 := by
    obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    have hI_ne : I.Nonempty := by
      obtain ⟨v₀⟩ := hconn.nonempty
      have h1 : 1 ≤ G.indepNum := by
        have hind : G.IsIndepSet (({v₀} : Finset V) : Set V) := by simp
        simpa using hind.card_le_indepNum
      exact card_pos.mp (hI.card_eq ▸ h1)
    let I' : Finset (V ⊕ G.edgeSet) := I.map ⟨Sum.inl, Sum.inl_injective⟩
    have hI'_ne : I'.Nonempty := hI_ne.map
    have hI'_coe : (I' : Set (V ⊕ G.edgeSet)) = Sum.inl '' (I : Set V) := by
      simp [I']
    have hI'_cl : (centralGraph G).IsClique (I' : Set (V ⊕ G.edgeSet)) := by
      rw [hI'_coe]
      exact IsIndepSet.isClique_centralGraph_image_inl hI.isIndepSet
    have hI'_priv : privateNeighborIndicator (centralGraph G) (I' : Set (V ⊕ G.edgeSet)) = 0 := by
      rw [hI'_coe]
      exact privateNeighborIndicator_centralGraph_image_inl_eq_zero hconn hn hI.isIndepSet
    have hle_nat : (centralGraph (centralGraph G)).indepDominationNumber ≤
        I'.card + ((centralGraph G).induce (I' : Set (V ⊕ G.edgeSet))ᶜ).edgeSet.ncard := by
      have h := indepDominationNumber_centralGraph_le_of_nonempty_isClique hI'_ne hI'_cl
      rw [hI'_priv, Nat.add_zero] at h
      exact h
    have hle_real : ((centralGraph (centralGraph G)).indepDominationNumber : ℝ) ≤
        (I'.card : ℝ) +
          (((centralGraph G).induce (I' : Set (V ⊕ G.edgeSet))ᶜ).edgeSet.ncard : ℝ) := by
      exact_mod_cast hle_nat
    have hI'_card : (I'.card : ℝ) = (G.indepNum : ℝ) := by
      have hc : I'.card = G.indepNum := by simp [I', hI.card_eq]
      exact_mod_cast hc
    have hsum_deg : ∑ x ∈ I', ((centralGraph G).degree x : ℝ) =
        (G.indepNum : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      simp only [I', sum_map, Function.Embedding.coeFn_mk, degree_centralGraph_inl G, hn_sub,
        sum_const, nsmul_eq_mul]
      have hc : (I.card : ℝ) = (G.indepNum : ℝ) := by exact_mod_cast hI.card_eq
      rw [hc]
    have hdel := IsClique.ncard_edgeSet_induce_compl_real hI'_cl
    rw [hH_edges, hsum_deg, hI'_card] at hdel
    nlinarith [hle_real, hdel, hI'_card]
  refine le_antisymm h_upper ?_
  by_cases hne : G ≠ ⊤
  · -- Case 1: `G ≠ ⊤`. Apply the degree lower bound to `centralGraph G`.
    have hm_H : 2 ≤ (centralGraph G).edgeSet.ncard := by
      rw [ncard_edgeSet_centralGraph G]; omega
    have hlow := le_indepDominationNumber_centralGraph_of_ne_top (centralGraph G)
      (Connected.centralGraph hconn) hm_H (centralGraph_ne_top hm)
    rw [ncard_edgeSet_centralGraph_real G, cliqueNum_centralGraph G hne,
      maxDegree_centralGraph G hn, hn_sub] at hlow
    nlinarith
  · -- Case 2: `G = ⊤`. Inspect the nonempty cliques `S` of `centralGraph (⊤ : SimpleGraph V)`.
    push Not at hne
    subst hne
    have h_m_top : ((⊤ : SimpleGraph V).edgeSet.ncard : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
      have hc : (⊤ : SimpleGraph V).edgeSet.ncard = (Fintype.card V).choose 2 := by
        rw [← (⊤ : SimpleGraph V).coe_edgeFinset, Set.ncard_coe_finset,
          card_edgeFinset_top_eq_card_choose_two]
      rw [hc, Nat.cast_choose_two]
    have h_alpha_top : (⊤ : SimpleGraph V).indepNum = 1 := by
      have : Nonempty V := hconn.nonempty
      rw [← cliqueNum_compl, compl_top]
      exact cliqueNum_bot V
    have hW_card : 3 ≤ Fintype.card (V ⊕ (⊤ : SimpleGraph V).edgeSet) := by
      rw [Fintype.card_sum]; omega
    obtain ⟨S, hS_ne, hS_cl, _, hS_eq⟩ :=
      exists_nonempty_isClique_indepDominationNumber_centralGraph (centralGraph (⊤ : SimpleGraph V))
        (Connected.centralGraph hconn) hW_card
    have hS_real : ((centralGraph (centralGraph (⊤ : SimpleGraph V))).indepDominationNumber : ℝ) =
        (S.card : ℝ) +
          (((centralGraph (⊤ : SimpleGraph V)).induce
            (S : Set (V ⊕ (⊤ : SimpleGraph V).edgeSet))ᶜ).edgeSet.ncard : ℝ) := by
      exact_mod_cast hS_eq
    have hH_top : (#(centralGraph (⊤ : SimpleGraph V)).edgeFinset : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      have heq : (centralGraph (⊤ : SimpleGraph V)).edgeSet.ncard =
          #(centralGraph (⊤ : SimpleGraph V)).edgeFinset := by
        rw [← (centralGraph (⊤ : SimpleGraph V)).coe_edgeFinset, Set.ncard_coe_finset]
      have hc : (#(centralGraph (⊤ : SimpleGraph V)).edgeFinset : ℝ) =
          ((centralGraph (⊤ : SimpleGraph V)).edgeSet.ncard : ℝ) := by
        exact_mod_cast heq.symm
      rw [hc, ncard_edgeSet_centralGraph_real (⊤ : SimpleGraph V), h_m_top]
      ring
    have hdel := IsClique.ncard_edgeSet_induce_compl_real hS_cl
    rw [hH_top] at hdel
    have hL_le : S.toLeft.card ≤ 1 := by
      rw [card_le_one_iff]
      intro u v hu hv
      by_contra huv
      have hadj := hS_cl (mem_toLeft.mp hu) (mem_toLeft.mp hv) (Sum.inl_injective.ne huv)
      simp at hadj
    have hR_le : S.toRight.card ≤ 1 := by
      rw [card_le_one_iff]
      intro e₁ e₂ he₁ he₂
      by_contra he
      have hadj := hS_cl (mem_toRight.mp he₁) (mem_toRight.mp he₂) (Sum.inr_injective.ne he)
      exact centralGraph_adj_inr_inr hadj
    have hL_cases : S.toLeft = ∅ ∨ ∃ v : V, S.toLeft = {v} := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hL_le with h0 | h1
      · exact Or.inl (card_eq_zero.mp h0)
      · exact Or.inr (card_eq_one.mp h1)
    have hR_cases : S.toRight = ∅ ∨ ∃ e : (⊤ : SimpleGraph V).edgeSet, S.toRight = {e} := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hR_le with h0 | h1
      · exact Or.inl (card_eq_zero.mp h0)
      · exact Or.inr (card_eq_one.mp h1)
    have hS_decomp : S = S.toLeft.disjSum S.toRight := toLeft_disjSum_toRight.symm
    have hn_real : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    rw [h_m_top, h_alpha_top]
    push_cast
    rcases hL_cases with hL0 | ⟨v, hLv⟩ <;> rcases hR_cases with hR0 | ⟨e, hRe⟩
    · exfalso
      rw [hS_decomp, hL0, hR0, empty_disjSum, map_empty] at hS_ne
      exact not_nonempty_empty hS_ne
    · have hS_form : S = {Sum.inr e} := by
        rw [hS_decomp, hL0, hRe]; ext x; simp
      have hSc : (S.card : ℝ) = 1 := by simp [hS_form]
      have hsum : ∑ x ∈ S, ((centralGraph (⊤ : SimpleGraph V)).degree x : ℝ) = 2 := by
        simp [hS_form, degree_centralGraph_inr (⊤ : SimpleGraph V)]
      rw [hSc, hsum] at hdel
      rw [hSc] at hS_real
      nlinarith
    · have hS_form : S = {Sum.inl v} := by
        rw [hS_decomp, hLv, hR0]; ext x; simp
      have hSc : (S.card : ℝ) = 1 := by simp [hS_form]
      have hsum : ∑ x ∈ S, ((centralGraph (⊤ : SimpleGraph V)).degree x : ℝ) =
          (Fintype.card V : ℝ) - 1 := by
        simp [hS_form, degree_centralGraph_inl (⊤ : SimpleGraph V), hn_sub]
      rw [hSc, hsum] at hdel
      rw [hSc] at hS_real
      nlinarith
    · have hS_form : S = {Sum.inl v, Sum.inr e} := by
        rw [hS_decomp, hLv, hRe]; ext (z | z) <;> simp
      have hSc : (S.card : ℝ) = 2 := by
        rw [hS_form, card_pair Sum.inl_ne_inr]; norm_num
      have hsum : ∑ x ∈ S, ((centralGraph (⊤ : SimpleGraph V)).degree x : ℝ) =
          (Fintype.card V : ℝ) + 1 := by
        rw [hS_form, sum_pair Sum.inl_ne_inr, degree_centralGraph_inl (⊤ : SimpleGraph V),
          degree_centralGraph_inr (⊤ : SimpleGraph V), hn_sub]
        ring
      rw [hSc, hsum] at hdel
      rw [hSc] at hS_real
      nlinarith

end IteratedCentralGraph

/-! ### 3. Concrete Benchmark & Non-Vacuity Verification on Figure 1 (`figureOneGraph`) -/

section FigureOneBenchmark

/-- The $5$-vertex benchmark graph $G$ depicted in Figure 1 of Cabrera-Martínez et al.
(`arXiv:2609.16357v1`), with vertices `0, 1, 2, 3, 4` representing $v_1, v_2, v_3, v_4, v_5$ and
undirected edges `0 ~ 1`, `1 ~ 2`, `2 ~ 3`, `3 ~ 1`, `2 ~ 4`, and `4 ~ 3`. -/
def figureOneGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
    (u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 4)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Definitional expansion of adjacency in `SimpleGraph.figureOneGraph`. -/
lemma figureOneGraph_def (u v : Fin 5) :
    figureOneGraph.Adj u v =
      ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨
      (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
      (u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 4)) :=
  rfl

@[simp, grind =]
theorem figureOneGraph_adj (u v : Fin 5) :
    figureOneGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨
      (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
      (u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 4) :=
  Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.figureOneGraph`. -/
instance instDecidableRelFigureOneGraphAdj : DecidableRel figureOneGraph.Adj := fun u v ↦
  decidable_of_iff' _ (figureOneGraph_adj u v)

/-- The benchmark graph `figureOneGraph` is connected. -/
theorem connected_figureOneGraph : figureOneGraph.Connected := by
  have hreach1 : ∀ u : Fin 5, figureOneGraph.Reachable u 1 := fun u ↦ by
    fin_cases u
    · exact (show figureOneGraph.Adj 0 1 by decide).reachable
    · exact Reachable.rfl
    · exact (show figureOneGraph.Adj 2 1 by decide).reachable
    · exact (show figureOneGraph.Adj 3 1 by decide).reachable
    · exact (show figureOneGraph.Adj 4 2 by decide).reachable.trans
        (show figureOneGraph.Adj 2 1 by decide).reachable
  exact ⟨fun u v ↦ (hreach1 u).trans (hreach1 v).symm⟩

/-- The benchmark graph `figureOneGraph` has `6` edges. -/
theorem ncard_edgeSet_figureOneGraph : figureOneGraph.edgeSet.ncard = 6 := by
  rw [← figureOneGraph.coe_edgeFinset, Set.ncard_coe_finset]
  decide

/-- The benchmark graph `figureOneGraph` is not complete. -/
theorem figureOneGraph_ne_top : figureOneGraph ≠ ⊤ := by
  intro h
  have hadj : figureOneGraph.Adj 0 2 := by rw [h]; decide
  revert hadj; decide

/-- The benchmark graph `figureOneGraph` has clique number `3`. -/
theorem cliqueNum_figureOneGraph : figureOneGraph.cliqueNum = 3 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := figureOneGraph.exists_isNClique_cliqueNum
    rw [← hS.card_eq]
    have hall : ∀ T : Finset (Fin 5), figureOneGraph.IsClique (T : Set (Fin 5)) → T.card ≤ 3 := by
      decide
    exact hall S hS.isClique
  · have hcl : figureOneGraph.IsClique (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) := by decide
    simpa using hcl.card_le_cliqueNum

/-- The benchmark graph `figureOneGraph` has independence number `2`. -/
theorem indepNum_figureOneGraph : figureOneGraph.indepNum = 2 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := figureOneGraph.exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    have hall : ∀ T : Finset (Fin 5), figureOneGraph.IsIndepSet (T : Set (Fin 5)) →
        T.card ≤ 2 := by
      decide
    exact hall S hS.isIndepSet
  · have hind : figureOneGraph.IsIndepSet (({1, 4} : Finset (Fin 5)) : Set (Fin 5)) := by decide
    simpa using hind.card_le_indepNum

/-- The benchmark graph `figureOneGraph` has minimum degree `1`. -/
theorem minDegree_figureOneGraph : figureOneGraph.minDegree = 1 := by
  decide

/-- The benchmark graph `figureOneGraph` has maximum degree `3`. -/
theorem maxDegree_figureOneGraph : figureOneGraph.maxDegree = 3 := by
  decide

/-- The vertex pair `{1, 4}` (corresponding to $\{v_2, v_5\}$ in Figure 1) is an independent
dominating set of `figureOneGraph`. -/
theorem isIndepDominatingSet_figureOneGraph_pair :
    figureOneGraph.IsIndepDominatingSet (({1, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
  decide

/-- The benchmark graph `figureOneGraph` has independent domination number `2`. -/
theorem indepDominationNumber_figureOneGraph : figureOneGraph.indepDominationNumber = 2 := by
  apply le_antisymm
  · exact (indepDominationNumber_le_of_isIndepDominatingSet
      isIndepDominatingSet_figureOneGraph_pair).trans_eq (by decide)
  · have hberge := figureOneGraph.ceil_card_div_one_add_maxDegree_le_indepDominationNumber
    rw [Fintype.card_fin, maxDegree_figureOneGraph] at hberge
    exact (Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by norm_num))).trans hberge

/-- The $3$-element set `{Sum.inl 1, Sum.inl 2, Sum.inr ⟨s(3, 4), ...⟩}`
($\{v_2, v_3, v^{4,5}\}$ in Figure 1) is an independent dominating set of
`figureOneGraph.centralGraph` of minimum cardinality `3`. -/
theorem isIndepDominatingSet_centralGraph_figureOneGraph_three :
    let e34 : figureOneGraph.edgeSet := ⟨s(3, 4), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))))⟩
    let D3 : Finset (Fin 5 ⊕ figureOneGraph.edgeSet) :=
      {Sum.inl 1, Sum.inl 2, Sum.inr e34}
    (centralGraph figureOneGraph).IsIndepDominatingSet
        (D3 : Set (Fin 5 ⊕ figureOneGraph.edgeSet)) ∧
      D3.card = 3 := by
  decide

/-- The $4$-element shaded set `{Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨s(0, 1), ...⟩}`
($\{v_3, v_4, v_5, v^{1,2}\}$ in Figure 1) is an independent dominating set of
`centralGraph figureOneGraph` of cardinality `4`. -/
theorem isIndepDominatingSet_centralGraph_figureOneGraph_four :
    let e01 : figureOneGraph.edgeSet := ⟨s(0, 1), Or.inl ⟨rfl, rfl⟩⟩
    let D4 : Finset (Fin 5 ⊕ figureOneGraph.edgeSet) :=
      {Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr e01}
    (centralGraph figureOneGraph).IsIndepDominatingSet
        (D4 : Set (Fin 5 ⊕ figureOneGraph.edgeSet)) ∧
      D4.card = 4 := by
  decide

/-- The central graph of `figureOneGraph` has independent domination number `3`, attained by the
$2$-clique `{1, 2}` ($\{v_2, v_3\}$) together with the remaining edge `{3, 4}` ($v^{4,5}$) and
matching the lower bound of `le_indepDominationNumber_centralGraph_of_ne_top` with equality. -/
theorem indepDominationNumber_centralGraph_figureOneGraph :
    (centralGraph figureOneGraph).indepDominationNumber = 3 := by
  apply le_antisymm
  · let S : Finset (Fin 5) := {1, 2}
    have hS_ne : S.Nonempty := by decide
    have hS_cl : figureOneGraph.IsClique (S : Set (Fin 5)) := by decide
    have hpriv : privateNeighborIndicator figureOneGraph (S : Set (Fin 5)) = 0 := by
      rw [privateNeighborIndicator_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
      intro v hv
      rw [mem_privateNeighborSet] at hv
      obtain ⟨hvS, hvN⟩ := hv
      fin_cases v
      · have h2 : (2 : Fin 5) ∈ figureOneGraph.neighborSet 0 := hvN ▸ (by simp [S])
        revert h2; simp [mem_neighborSet]
      · exact hvS (by simp [S])
      · exact hvS (by simp [S])
      · have h4 : (4 : Fin 5) ∈ (S : Set (Fin 5)) :=
          hvN ▸ (show figureOneGraph.Adj 3 4 by decide)
        revert h4; simp [S]
      · have h1 : (1 : Fin 5) ∈ figureOneGraph.neighborSet 4 := hvN ▸ (by simp [S])
        revert h1; simp [mem_neighborSet]
    have hdel := IsClique.ncard_edgeSet_induce_compl_add_sum_degree hS_cl
    have hsum : ∑ v ∈ S, figureOneGraph.degree v = 6 := by decide
    have hedge : #figureOneGraph.edgeFinset = 6 := by decide
    have hSc : S.card = 2 := by decide
    have hc2 : (2 : ℕ).choose 2 = 1 := by decide
    rw [hsum, hedge, hSc, hc2] at hdel
    have hle := indepDominationNumber_centralGraph_le_of_nonempty_isClique hS_ne hS_cl
    rw [hSc, hpriv] at hle
    omega
  · have hm : 2 ≤ figureOneGraph.edgeSet.ncard := by
      rw [ncard_edgeSet_figureOneGraph]; decide
    have hlow := le_indepDominationNumber_centralGraph_of_ne_top figureOneGraph
      connected_figureOneGraph hm figureOneGraph_ne_top
    rw [ncard_edgeSet_figureOneGraph, cliqueNum_figureOneGraph, maxDegree_figureOneGraph] at hlow
    have h3 : (3 : ℝ) ≤ ((centralGraph figureOneGraph).indepDominationNumber : ℝ) := by
      linarith
    exact_mod_cast h3

/-- The iterated central graph `centralGraph (centralGraph figureOneGraph)` ($\mathtt{C}^2(G)$) has
independent domination number `11`. -/
theorem indepDominationNumber_centralGraph_centralGraph_figureOneGraph :
    (centralGraph (centralGraph figureOneGraph)).indepDominationNumber = 11 := by
  have h := indepDominationNumber_centralGraph_centralGraph figureOneGraph
    connected_figureOneGraph (by decide)
  rw [ncard_edgeSet_figureOneGraph, Fintype.card_fin, indepNum_figureOneGraph] at h
  have h11 :
      ((centralGraph (centralGraph figureOneGraph)).indepDominationNumber : ℝ) = (11 : ℝ) := by
    linarith
  exact_mod_cast h11

end FigureOneBenchmark

end Papers.arxiv_2609_16357
