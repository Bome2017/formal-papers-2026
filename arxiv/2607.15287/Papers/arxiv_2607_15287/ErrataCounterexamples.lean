module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Bretto, Alain Faisant, Neda Moradi,
   Mehrdad Nasernejad, "Linear representation of groups associated to graphs", arXiv:2607.15287,
   https://arxiv.org/abs/2607.15287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15287.CharacterTheory
public import Papers.arxiv_2607_15287.CanonicalDecomposition
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import Mathlib.Data.Fintype.BigOperators

/-!
# Counterexamples to compiled-source discrepancies

This module provides compiling, genuine-carrier counterexamples under standard Lean axioms to all
five mathematical errata in the compiled source of *Linear representation of groups associated to
graphs* (`arXiv:2607.15287`). Every counterexample satisfies all standing and local hypotheses of
the corresponding printed claim (simple, connected, finite graph with $|V| \ge 2$, $|E| \ge 1$,
and odd prime $p$ meeting the required lower bounds).

## Main declarations

- `erratum_prop72_ii_K4`, `erratum_prop72_ii_L2`: refutations of the printed Proposition 7.2 (ii)
  formula $\sum_{e \in E} \chi_{\gamma(x)}(e) = -\deg(x) + t(a)$ (universally over all $a$ on
  $K_4$ for every prime $p \ge 5$, and concretely on $L_2$).
- `erratum_prop72_iii_and_cor73_i_L2`: refutation of the printed Proposition 7.2 (iii) and
  Corollary 7.3 (i) constant $-4$ (vs. true $-3$) on $L_2$ for every prime $p$.
- `erratum_prop72_v_and_cor73_iii_K4`, `erratum_prop72_v_thinness_K3_in_K4`: refutations of the
  printed Proposition 7.2 (v) and Corollary 7.3 (iii) formulas on $K_4$ (factor $|\sigma(a)|$ vs.
  $k$ for every odd prime $p$) and on a triangle subgraph $K_3 \subseteq K_4$ (thinness term on
  $s_\rho(a)$ for every prime $p$).
- `sum_mCanonicalMultiplicity_mem_edgeSupport_eq_two`, `erratum_sec82_table_m3_L2_plus_L1`: proof
  that no loopless finite-vertex $3$-graph realizes the printed multiplicity tuple
  $(0, 1, 2, 1, 1, 0, 0, 0)$ for $L_2 + L_1$ in the Section 8.2 table.
- `completeGraph4_isHamiltonian`, `toSimpleGraph_completeGraph4_exists_hamiltonianCycle`,
  `erratum_eulerian_vs_hamiltonian_K4`, `erratum_eulerian_vs_hamiltonian_K4_exists_prime`:
  refutation of the Section 2.1 Hamiltonian prose definition of "Eulerian" against
  Proposition 7.4 (ii) on $K_4$ (for every odd prime $p$, and witnessing $p = 17 > |V| + 2|E|$).

## Source correspondence

- Erratum 1: Proposition 7.2 (ii) (`18-6-2026-linearRepresentationJA.tex`: L783).
- Erratum 2: Proposition 7.2 (iii) (L784, L800) and Corollary 7.3 (i) (L812).
- Erratum 3: Proposition 7.2 (v) (L786–787) and Corollary 7.3 (iii) (L814).
- Erratum 4: Section 8.2, $m = 3$ table, row $L_2 + L_1$ (L1091).
- Erratum 5: Section 2.1 prose definition of "Eulerian" (L224) vs. Proposition 7.4 (ii) (L826,
  L847).
-/

public section

namespace Papers.arxiv_2607_15287

open scoped Graph

/-! ### Shared helpers for concrete graph carriers $L_2$ and $K_4$ -/

section ConcreteGraphs

private lemma simple_ofSimpleGraph {V : Type*} (S : SimpleGraph V) :
    (Graph.ofSimpleGraph S).Simple where
  not_isLoopAt _ _ h := by rcases h with ⟨rfl, he⟩; exact S.irrefl he
  eq_of_isLink _ _ _ _ h1 h2 := h1.1.trans h2.1.symm

private lemma natCard_vertexSet_ofSimpleGraph {V : Type*} [Fintype V] (S : SimpleGraph V) :
    Nat.card V(Graph.ofSimpleGraph S) = Fintype.card V := by
  have hV : V(Graph.ofSimpleGraph S) = Set.univ := rfl
  rw [hV, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card]

private lemma natCard_edgeSet_ofSimpleGraph {V : Type*} [Fintype V] (S : SimpleGraph V)
    [DecidableRel S.Adj] :
    Nat.card E(Graph.ofSimpleGraph S) = S.edgeFinset.card := by
  have he : E(Graph.ofSimpleGraph S) = (S.edgeFinset : Set (Sym2 V)) := by ext e; simp
  rw [he, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma pathGraph3_connected :
    (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)).Connected := by
  rw [Graph.connected_iff_toSimpleGraph_connected]
  have : Nonempty V(Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)) := ⟨⟨0, trivial⟩⟩
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  have h01 : (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)).toSimpleGraph.Adj
      ⟨0, trivial⟩ ⟨1, trivial⟩ := by
    rw [Graph.toSimpleGraph_adj_iff, Graph.ofSimpleGraph_adj_iff, SimpleGraph.pathGraph_adj]
    exact Or.inl rfl
  have h12 : (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)).toSimpleGraph.Adj
      ⟨1, trivial⟩ ⟨2, trivial⟩ := by
    rw [Graph.toSimpleGraph_adj_iff, Graph.ofSimpleGraph_adj_iff, SimpleGraph.pathGraph_adj]
    exact Or.inl rfl
  have h0 : ∀ z : V(Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)),
      (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)).toSimpleGraph.Reachable ⟨0, trivial⟩ z := by
    rintro ⟨z, _⟩
    fin_cases z
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  exact (h0 x).symm.trans (h0 y)

private lemma pathGraph3_card_V :
    Nat.card V(Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)) = 3 := by
  rw [natCard_vertexSet_ofSimpleGraph, Fintype.card_fin]

private lemma pathGraph3_card_E :
    Nat.card E(Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)) = 2 := by
  rw [natCard_edgeSet_ofSimpleGraph]; decide

private lemma pathGraph3_degree_zero :
    (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)).degree (0 : Fin 3) = 1 := by
  rw [Graph.degree_ofSimpleGraph]; decide

private lemma completeGraph4_connected :
    (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).Connected := by
  rw [Graph.connected_iff_toSimpleGraph_connected]
  have : Nonempty V(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))) := ⟨⟨0, trivial⟩⟩
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  by_cases hxy : x = y
  · subst hxy; exact SimpleGraph.Reachable.refl _
  · refine SimpleGraph.Adj.reachable ?_
    rw [Graph.toSimpleGraph_adj_iff, Graph.ofSimpleGraph_adj_iff, SimpleGraph.completeGraph_eq_top,
      SimpleGraph.top_adj]
    exact fun h ↦ hxy (Subtype.ext h)

private lemma completeGraph4_card_V :
    Nat.card V(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))) = 4 := by
  rw [natCard_vertexSet_ofSimpleGraph, Fintype.card_fin]

private lemma completeGraph4_card_E :
    Nat.card E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))) = 6 := by
  rw [natCard_edgeSet_ofSimpleGraph]; decide

private lemma completeGraph4_degree (v : Fin 4) :
    (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).degree v = 3 := by
  rw [Graph.degree_ofSimpleGraph]; fin_cases v <;> decide

private lemma completeGraph4_thinness_le_four
    (a : EdgeGroup E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4)))) :
    thinness (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))) a ≤ 4 := by
  rw [thinness_def]
  calc
    (V(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))) \
        V(edgeInducedSubgraph (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))) a)).ncard
      ≤ V(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).ncard :=
        Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
    _ = 4 := by rw [← Nat.card_coe_set_eq, completeGraph4_card_V]

private lemma completeGraph4_thinness_ne_three :
    ∀ a : EdgeGroup E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))),
      thinness (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))) a ≠ 3 := by
  let G := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))
  intro a
  change thinness G a ≠ 3
  have : G.Simple := simple_ofSimpleGraph _
  by_cases hemp : edgeSupport a = ∅
  · have ha1 : a = 1 := edgeGroup_ext_support (by rw [hemp, edgeSupport_one])
    rw [ha1, thinness_def, edgeInducedSubgraph_one]
    have hVbot : V((⊥ : Graph (Fin 4) (Sym2 (Fin 4)))) = ∅ := rfl
    rw [hVbot, Set.sdiff_empty, ← Nat.card_coe_set_eq, completeGraph4_card_V]
    omega
  · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨x, y, hlink⟩ := G.exists_isLink_of_mem_edgeSet e.2
    have hsub : {x, y} ⊆ V(edgeInducedSubgraph G a) := by
      intro z hz
      rw [vertexSet_edgeInducedSubgraph]
      rcases hz with rfl | rfl
      · exact ⟨e, he, hlink.inc_left⟩
      · exact ⟨e, he, hlink.inc_right⟩
    have h2 : 2 ≤ V(edgeInducedSubgraph G a).ncard := by
      calc 2 = ({x, y} : Set (Fin 4)).ncard := (Set.ncard_pair hlink.ne).symm
        _ ≤ V(edgeInducedSubgraph G a).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hdiff := Set.ncard_sdiff (edgeInducedSubgraph_le G a).vertexSet_mono
      (Set.Finite.subset (Set.toFinite V(G)) (edgeInducedSubgraph_le G a).vertexSet_mono)
    have hVG : V(G).ncard = 4 := by rw [← Nat.card_coe_set_eq, completeGraph4_card_V]
    rw [thinness_def, hdiff, hVG]
    omega

end ConcreteGraphs

/-! ### Erratum 1: Proposition 7.2 (ii) (L783) -/

section Erratum1

/-- Standing hypotheses for the $K_4$ counterexample to Proposition 7.2 (ii) (L783):
$K_4$ is simple, connected, with $|V| = 4 \ge 2$ and $|E| = 6 \ge 1$. -/
theorem erratum_prop72_ii_K4_standing :
    let G := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))
    G.Simple ∧ G.Connected ∧ Nat.card V(G) = 4 ∧ Nat.card E(G) = 6 :=
  ⟨simple_ofSimpleGraph _, completeGraph4_connected, completeGraph4_card_V, completeGraph4_card_E⟩

/-- **Counterexample to Erratum 1 — Proposition 7.2 (ii) (L783) on $K_4$**:
For $G = K_4$, every prime $p \ge 5$, every vertex $x \in V(G)$, and *every* element
$a \in \mathbb{E}(G)$, the true sum $\sum_{e \in E} \chi_{\gamma(x)}(e) = 0$ disagrees with the
printed RHS $-\deg(x) + t(a) \pmod p$ (since $t(a) \in \{0, 1, 2, 4\}$ can never equal $3$). -/
theorem erratum_prop72_ii_K4 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (x : V(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))))
    (a : EdgeGroup E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4)))) :
    let G := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))
    ∑ᶠ e : E(G), evalChar p (dualChar (gamma G x)) (edgeGen e) ≠
      -(G.degree x.1 : AlgBar p) + (thinness G a : AlgBar p) := by
  intro G h
  have : G.Simple := simple_ofSimpleGraph _
  rw [sum_evalChar_gamma_eq, completeGraph4_card_E, completeGraph4_degree x.1] at h
  have hcast : (thinness G a : AlgBar p) = ((3 : ℕ) : AlgBar p) := by
    push_cast at h ⊢; linear_combination -h
  have hmod : thinness G a ≡ 3 [MOD p] := natCast_eq_iff_modEq_algBar.mp hcast
  have hlt1 : thinness G a < p := lt_of_le_of_lt (completeGraph4_thinness_le_four a) (by omega)
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega : 3 < p)] at hmod
  exact completeGraph4_thinness_ne_three a hmod

/-- **Counterexample to Erratum 1 — Proposition 7.2 (ii) (L783) on $L_2$**:
On the path $L_2$ ($|V| = 3$, $|E| = 2$) at the degree-$1$ endpoint $x = 0$, the true sum
$\sum_{e \in E} \chi_{\gamma(0)}(e)$ equals $0$, whereas $-\deg(0) + t(a)$ equals $-1$ for
$a = a_m$ ($t(a_m) = 0$) and $+2$ for $a = 1$ ($t(1) = 3$); both disagree with $0$ for every odd
prime $p$. -/
theorem erratum_prop72_ii_L2 (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    let G := Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)
    let x : V(G) := ⟨0, trivial⟩
    ∑ᶠ e : E(G), evalChar p (dualChar (gamma G x)) (edgeGen e) = 0 ∧
      ∑ᶠ e : E(G), evalChar p (dualChar (gamma G x)) (edgeGen e) ≠
        -(G.degree x.1 : AlgBar p) + (thinness G (allEdges G) : AlgBar p) ∧
      ∑ᶠ e : E(G), evalChar p (dualChar (gamma G x)) (edgeGen e) ≠
        -(G.degree x.1 : AlgBar p) + (thinness G 1 : AlgBar p) := by
  intro G x
  have : G.Simple := simple_ofSimpleGraph _
  have hsum : ∑ᶠ e : E(G), evalChar p (dualChar (gamma G x)) (edgeGen e) = 0 := by
    rw [sum_evalChar_gamma_eq, pathGraph3_card_E, pathGraph3_degree_zero]; push_cast; ring
  have hthin_all : thinness G (allEdges G) = 0 :=
    thinness_allEdges_eq_zero_of_connected G pathGraph3_connected (by rw [pathGraph3_card_V]; omega)
  have hthin_one : thinness G 1 = 3 := by
    rw [thinness_def, edgeInducedSubgraph_one]
    have hVbot : V((⊥ : Graph (Fin 3) (Sym2 (Fin 3)))) = ∅ := rfl
    rw [hVbot, Set.sdiff_empty, ← Nat.card_coe_set_eq, pathGraph3_card_V]
  refine ⟨hsum, ?_, ?_⟩
  · rw [hsum, pathGraph3_degree_zero, hthin_all]
    intro h; exact one_ne_zero (by push_cast at h; linear_combination h : (1 : AlgBar p) = 0)
  · rw [hsum, pathGraph3_degree_zero, hthin_one]
    intro h
    exact two_ne_zero_algBar hp (by push_cast at h; linear_combination -h : (2 : AlgBar p) = 0)

end Erratum1

/-! ### Erratum 2: Proposition 7.2 (iii) (L784, L800) & Corollary 7.3 (i) (L812) -/

section Erratum2

/-- Standing hypotheses for the $L_2$ counterexample to Proposition 7.2 (iii) and
Corollary 7.3 (i): $L_2$ is simple, connected, with $|V| = 3 \ge 2$ and $|E| = 2 \ge 1$. -/
theorem erratum_prop72_iii_L2_standing :
    let G := Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)
    G.Simple ∧ G.Connected ∧ Nat.card V(G) = 3 ∧ Nat.card E(G) = 2 :=
  ⟨simple_ofSimpleGraph _, pathGraph3_connected, pathGraph3_card_V, pathGraph3_card_E⟩

/-- **Counterexample to Erratum 2 — Proposition 7.2 (iii) (L784, L800) & Corollary 7.3 (i) (L812)**:
For $G = L_2$ and $a = a_m$ (so $\Gamma(a) = L_2$, $|\sigma(a)| = 2$, $t(a) = 0$) and *every* prime
$p$, $\chi_\rho(a_m) = |\sigma(a_m)| - 3 + t(a_m) = -1$ disagrees with both the printed
Proposition 7.2 (iii) formula $|\sigma(a)| - 4 + t(a) = -2$ and the printed Corollary 7.3 (i)
formula $|E| - 4 = -2$. -/
theorem erratum_prop72_iii_and_cor73_i_L2 (p : ℕ) [Fact p.Prime] :
    let G := Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)
    let a := allEdges G
    edgeInducedSubgraph G a = G ∧
      graphChar p G a = ((edgeSupport a).card : AlgBar p) - 3 + (thinness G a : AlgBar p) ∧
      graphChar p G a ≠ ((edgeSupport a).card : AlgBar p) - 4 + (thinness G a : AlgBar p) ∧
      graphChar p G a ≠ (Nat.card E(G) : AlgBar p) - 4 := by
  intro G a
  have : G.Simple := simple_ofSimpleGraph _
  have hsub : edgeInducedSubgraph G a = G :=
    edgeInducedSubgraph_allEdges_eq_self_of_no_isolated G
      (exists_inc_of_connected_of_two_le_card pathGraph3_connected
        (by rw [pathGraph3_card_V]; omega))
  have hthin : thinness G a = 0 :=
    thinness_allEdges_eq_zero_of_connected G pathGraph3_connected (by rw [pathGraph3_card_V]; omega)
  have hchar : graphChar p G a = (Nat.card E(G) : AlgBar p) - 3 :=
    graphChar_allEdges_of_iso_pathGraph p G (k := 2) (by omega) (Graph.Iso.refl G)
  have hchar' :
      graphChar p G a = ((edgeSupport a).card : AlgBar p) - 3 + (thinness G a : AlgBar p) := by
    rw [hchar, edgeSupport_allEdges_card, hthin, Nat.cast_zero, add_zero]
  refine ⟨hsub, hchar', ?_, ?_⟩
  · rw [hchar']; intro h; exact one_ne_zero (by linear_combination h : (1 : AlgBar p) = 0)
  · rw [hchar]; intro h; exact one_ne_zero (by linear_combination h : (1 : AlgBar p) = 0)

end Erratum2

/-! ### Erratum 3: Proposition 7.2 (v) (L786–787) & Corollary 7.3 (iii) (L814) -/

section Erratum3

/-- **Counterexample to Erratum 3 — Proposition 7.2 (v) (L786–787) & Corollary 7.3 (iii) (L814)**:
For $G = K_4$ ($k = 4$, $|V| = 4$, $|E| = 6$), $a = a_m$ ($|\sigma(a_m)| = 6$, $t(a_m) = 0$), and
every odd prime $p$, $s_\rho(a_m) = \chi_\rho(a_m) = -4$, whereas both the printed
Proposition 7.2 (v) RHS $(-1)^3 |\sigma(a_m)| + t(a_m)$ and the printed Corollary 7.3 (iii) RHS
$(-1)^3 \binom{4}{2}$ equal $-6 \neq -4$. -/
theorem erratum_prop72_v_and_cor73_iii_K4 (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    let G := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))
    let a := allEdges G
    edgeInducedSubgraph G a = G ∧
      signature p G a = -4 ∧
      graphChar p G a = -4 ∧
      signature p G a ≠
        (-1 : AlgBar p) ^ (4 - 1) * ((edgeSupport a).card : AlgBar p) + (thinness G a : AlgBar p) ∧
      graphChar p G a ≠ (-1 : AlgBar p) ^ (4 - 1) * ((4 * (4 - 1) / 2 : ℕ) : AlgBar p) := by
  intro G a
  have : G.Simple := simple_ofSimpleGraph _
  have hsub : edgeInducedSubgraph G a = G :=
    edgeInducedSubgraph_allEdges_eq_self_of_no_isolated G
      (exists_inc_of_connected_of_two_le_card completeGraph4_connected
        (by rw [completeGraph4_card_V]; omega))
  have hthin : thinness G a = 0 :=
    thinness_allEdges_eq_zero_of_connected G completeGraph4_connected
      (by rw [completeGraph4_card_V]; omega)
  have hchar : graphChar p G a = -4 := by
    rw [graphChar_allEdges_of_iso_completeGraph p G (k := 4) (by omega) (Graph.Iso.refl G)]
    norm_num
  have hsig : signature p G a = -4 := by
    have := graphChar_eq_signature_add_thinness p G a
    rw [hchar, hthin, Nat.cast_zero, add_zero] at this
    exact this.symm
  refine ⟨hsub, hsig, hchar, ?_, ?_⟩
  · rw [hsig, edgeSupport_allEdges_card, completeGraph4_card_E, hthin]
    intro h
    exact two_ne_zero_algBar hp (by push_cast at h; linear_combination h : (2 : AlgBar p) = 0)
  · rw [hchar]
    intro h
    have h6 : 4 * (4 - 1) / 2 = 6 := by decide
    rw [h6] at h
    exact two_ne_zero_algBar hp (by push_cast at h; linear_combination h : (2 : AlgBar p) = 0)

/-- The edge-group element in $K_4$ supported on the three edges of the triangle $\{0, 1, 2\}$. -/
noncomputable def triangleEdgesK4 :
    EdgeGroup E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))) :=
  edgeGen ⟨s(0, 1), by simp⟩ * edgeGen ⟨s(1, 2), by simp⟩ * edgeGen ⟨s(0, 2), by simp⟩

private lemma mem_edgeSupport_triangleEdgesK4_iff
    (e : E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4)))) :
    e ∈ edgeSupport triangleEdgesK4 ↔
      e.1 = s((0 : Fin 4), 1) ∨ e.1 = s((1 : Fin 4), 2) ∨ e.1 = s((0 : Fin 4), 2) := by
  have h01_12 : (⟨s((0 : Fin 4), 1), by simp⟩ :
      E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4)))) ≠ ⟨s(1, 2), by simp⟩ :=
    fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have h01_02 : (⟨s((0 : Fin 4), 1), by simp⟩ :
      E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4)))) ≠ ⟨s(0, 2), by simp⟩ :=
    fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have h12_02 : (⟨s((1 : Fin 4), 2), by simp⟩ :
      E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4)))) ≠ ⟨s(0, 2), by simp⟩ :=
    fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  let s : Finset E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))) :=
    {⟨s(0, 1), by simp⟩, ⟨s(1, 2), by simp⟩, ⟨s(0, 2), by simp⟩}
  have hprod : triangleEdgesK4 = ∏ x ∈ s, edgeGen x := by
    rw [triangleEdgesK4, Finset.prod_insert, Finset.prod_pair h12_02, mul_assoc]
    simp [h01_12, h01_02]
  rw [hprod, edgeSupport_prod_edgeGen]
  simp only [s, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]

private lemma vertexSet_triangleSubgraphK4 :
    V(edgeInducedSubgraph (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4)))
      triangleEdgesK4) = {v : Fin 4 | v ≠ 3} := by
  ext v
  rw [vertexSet_edgeInducedSubgraph]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, he, ⟨w, hlink⟩⟩
    have hve : v ∈ e.1 := by rw [hlink.1]; exact Sym2.mem_mk_left v w
    rcases (mem_edgeSupport_triangleEdgesK4_iff e).mp he with h | h | h <;>
      rw [h] at hve <;> fin_cases v <;> simp_all
  · intro hv
    fin_cases v
    · exact ⟨⟨s(0, 1), by simp⟩, (mem_edgeSupport_triangleEdgesK4_iff _).mpr (Or.inl rfl),
        ⟨1, rfl, by decide⟩⟩
    · exact ⟨⟨s(0, 1), by simp⟩, (mem_edgeSupport_triangleEdgesK4_iff _).mpr (Or.inl rfl),
        ⟨0, Sym2.eq_swap, by decide⟩⟩
    · exact ⟨⟨s(1, 2), by simp⟩,
        (mem_edgeSupport_triangleEdgesK4_iff _).mpr (Or.inr (Or.inl rfl)),
        ⟨1, Sym2.eq_swap, by decide⟩⟩
    · exact absurd rfl hv

private def triangleEdgeToK3 (e : Sym2 (Fin 4)) : Sym2 (Fin 3) :=
  if e = s((0 : Fin 4), 1) then s((0 : Fin 3), 1)
  else if e = s((1 : Fin 4), 2) then s((1 : Fin 3), 2)
  else s((0 : Fin 3), 2)

private lemma triangleEdgeToK3_mem {e : Sym2 (Fin 4)} :
    triangleEdgeToK3 e ∈ E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))) := by
  dsimp only [triangleEdgeToK3]
  split_ifs <;> simp

private lemma triangleEdgeToK3_castSucc {e : Sym2 (Fin 3)}
    (he : e ∈ E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3)))) :
    triangleEdgeToK3 (Sym2.map Fin.castSucc e) = e := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa using he
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · decide
    · decide
    · decide
    · exact absurd rfl huv
    · decide
    · decide
    · decide
    · exact absurd rfl huv

private lemma castSucc_triangleEdgeToK3 {e : Sym2 (Fin 4)}
    (he : e = s((0 : Fin 4), 1) ∨ e = s((1 : Fin 4), 2) ∨ e = s((0 : Fin 4), 2)) :
    Sym2.map Fin.castSucc (triangleEdgeToK3 e) = e := by
  rcases he with rfl | rfl | rfl <;> decide

private def triangleSubgraphK4IsoK3 :
    (edgeInducedSubgraph (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4)))
      triangleEdgesK4).Iso (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))) where
  vertexEquiv :=
    { toFun := fun ⟨v, hv⟩ ↦
        ⟨⟨v.val, by
          have hv' : v ≠ 3 := by rwa [vertexSet_triangleSubgraphK4] at hv
          have : v.val ≠ 3 := fun h ↦ hv' (Fin.ext h)
          omega⟩, trivial⟩
      invFun := fun ⟨u, _⟩ ↦
        ⟨Fin.castSucc u, by
          rw [vertexSet_triangleSubgraphK4]
          intro h
          have hval : u.val = 3 := by simpa using congrArg Fin.val h
          omega⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Fin.ext rfl) }
  edgeEquiv :=
    { toFun := fun e ↦ ⟨triangleEdgeToK3 e.1, triangleEdgeToK3_mem⟩
      invFun := fun ⟨e, he⟩ ↦
        ⟨Sym2.map Fin.castSucc e, by
          rw [edgeSet_edgeInducedSubgraph]
          induction e using Sym2.ind with
          | _ u v =>
            have huv : u ≠ v := by simpa using he
            have hmemE : s(u.castSucc, v.castSucc) ∈
                E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))) := by simp [huv]
            refine ⟨⟨s(u.castSucc, v.castSucc), hmemE⟩, ?_, (Sym2.map_mk Fin.castSucc u v).symm⟩
            rw [Finset.mem_coe, mem_edgeSupport_triangleEdgesK4_iff]
            fin_cases u <;> fin_cases v
            · exact absurd rfl huv
            · simp
            · simp
            · simp
            · exact absurd rfl huv
            · simp
            · simp
            · simp
            · exact absurd rfl huv⟩
      left_inv := fun ⟨e, he⟩ ↦ by
        rw [edgeSet_edgeInducedSubgraph] at he
        rcases he with ⟨e', he', rfl⟩
        exact Subtype.ext
          (castSucc_triangleEdgeToK3 ((mem_edgeSupport_triangleEdgesK4_iff e').mp he'))
      right_inv := fun ⟨e, he⟩ ↦ Subtype.ext (triangleEdgeToK3_castSucc he) }
  map_isLink_iff := fun ⟨e, he⟩ ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
    rw [edgeSet_edgeInducedSubgraph] at he
    rcases he with ⟨e', he', rfl⟩
    rw [edgeInducedSubgraph_isLink]
    have hmem : (∃ h : e'.1 ∈ E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))),
        (⟨e'.1, h⟩ : E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4)))) ∈
          edgeSupport triangleEdgesK4 ∧
          (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).IsLink e'.1 x y) ↔
        (e'.1 = s(x, y) ∧ x ≠ y) := by
      refine ⟨fun ⟨_, _, hl⟩ ↦ ⟨hl.1, hl.ne⟩, fun ⟨h1, h2⟩ ↦ ⟨e'.2, he', ?_⟩⟩
      rw [Graph.ofSimpleGraph_isLink]
      exact ⟨h1, by rw [h1]; simpa using h2⟩
    rw [hmem]
    set x3 : Fin 3 := ⟨x.val, by
      have hx' : x ≠ 3 := by rwa [vertexSet_triangleSubgraphK4] at hx
      have : x.val ≠ 3 := fun h ↦ hx' (Fin.ext h)
      have := x.isLt; omega⟩
    set y3 : Fin 3 := ⟨y.val, by
      have hy' : y ≠ 3 := by rwa [vertexSet_triangleSubgraphK4] at hy
      have : y.val ≠ 3 := fun h ↦ hy' (Fin.ext h)
      have := y.isLt; omega⟩
    have hx3 : x3.castSucc = x := by ext; rfl
    have hy3 : y3.castSucc = y := by ext; rfl
    have hs : s(x3.castSucc, y3.castSucc) = s(x, y) := by rw [hx3, hy3]
    have hne_iff : x3 ≠ y3 ↔ x ≠ y := by simp [x3, y3, Fin.ext_iff]
    have hmap_eq : Sym2.map Fin.castSucc (triangleEdgeToK3 e'.1) = e'.1 :=
      castSucc_triangleEdgeToK3 ((mem_edgeSupport_triangleEdgesK4_iff e').mp he')
    change (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))).IsLink
        (triangleEdgeToK3 e'.1) x3 y3 ↔ (e'.1 = s(x, y) ∧ x ≠ y)
    constructor
    · intro hl
      have hne3 : x3 ≠ y3 := hl.ne
      rw [Graph.ofSimpleGraph_isLink] at hl
      have h1 : Sym2.map Fin.castSucc (triangleEdgeToK3 e'.1) =
          Sym2.map Fin.castSucc s(x3, y3) :=
        congrArg (Sym2.map Fin.castSucc) hl.1
      rw [hmap_eq, Sym2.map_mk, hs] at h1
      exact ⟨h1, hne_iff.mp hne3⟩
    · rintro ⟨h1, h2⟩
      have hmap_s : Sym2.map Fin.castSucc (triangleEdgeToK3 e'.1) =
          Sym2.map Fin.castSucc s(x3, y3) := by
        rw [hmap_eq, Sym2.map_mk, hs, h1]
      have hinj : Function.Injective (Sym2.map Fin.castSucc) :=
        Sym2.map.injective (Fin.castSucc_injective 3)
      have he3 : triangleEdgeToK3 e'.1 = s(x3, y3) := hinj hmap_s
      rw [Graph.ofSimpleGraph_isLink]
      exact ⟨he3, by rw [he3]; simpa using hne_iff.mpr h2⟩

/-- **Counterexample to Erratum 3 (thinness slip on $s_\rho(a)$ in Proposition 7.2 (v), L786)**:
In $K_4$, the triangle element `triangleEdgesK4` has $\Gamma(a) \simeq K_3$ ($k = 3$),
$|\sigma(a)| = 3$, and $t(a) = 1$. For *every* prime $p$, $s_\rho(a) = 3$, whereas the printed
Proposition 7.2 (v) formula $(-1)^{3 - 1}|\sigma(a)| + t(a) = 3 + 1 = 4 \neq 3$. -/
theorem erratum_prop72_v_thinness_K3_in_K4 (p : ℕ) [Fact p.Prime] :
    let G := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))
    let a := triangleEdgesK4
    Nonempty ((edgeInducedSubgraph G a).Iso
        (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3)))) ∧
      (edgeSupport a).card = 3 ∧
      thinness G a = 1 ∧
      signature p G a = 3 ∧
      signature p G a ≠
        (-1 : AlgBar p) ^ (3 - 1) * ((edgeSupport a).card : AlgBar p) +
          (thinness G a : AlgBar p) := by
  intro G a
  have hcard : (edgeSupport a).card = 3 := by
    rw [card_edgeSupport_eq_natCard_of_iso triangleSubgraphK4IsoK3, natCard_edgeSet_ofSimpleGraph]
    decide
  have hthin : thinness G a = 1 := by
    rw [thinness_def, vertexSet_triangleSubgraphK4]
    have hdiff : V(G) \ {v : Fin 4 | v ≠ 3} = {(3 : Fin 4)} := by ext v; simp [G]
    rw [hdiff, Set.ncard_singleton]
  have hsig : signature p G a = 3 := by
    rw [signature_of_iso_completeGraph p triangleSubgraphK4IsoK3]; norm_num
  refine ⟨⟨triangleSubgraphK4IsoK3⟩, hcard, hthin, hsig, ?_⟩
  rw [hsig, hcard, hthin]
  intro h; exact one_ne_zero (by push_cast at h; linear_combination -h : (1 : AlgBar p) = 0)

end Erratum3

/-! ### Erratum 4: Section 8.2, $m = 3$ table, row $L_2 + L_1$ (L1091) -/

section Erratum4

/-- For every loopless finite-vertex $m$-graph and every edge index $i \in \mathrm{Fin}\, m$, the
sum of the canonical multiplicities $m_u$ over all $u \in \mathbb{E}_m$ with $i \in \sigma(u)$
equals $2$ (the number of endpoints of edge $i$). -/
theorem sum_mCanonicalMultiplicity_mem_edgeSupport_eq_two {α : Type*} {m : ℕ}
    (G : Graph α (Fin m)) [G.Loopless] [Finite V(G)] (hG : IsMGraph G) (i : Fin m) :
    ∑ᶠ u : {u : EdgeGroup (Fin m) // i ∈ edgeSupport u}, mCanonicalMultiplicity G u.1 = 2 := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  have : Finite (EdgeGroup (Fin m)) := finite_edgeGroup (Fin m)
  have : Fintype (EdgeGroup (Fin m)) := Fintype.ofFinite (EdgeGroup (Fin m))
  rw [finsum_eq_sum_of_fintype,
    ← Finset.sum_subtype (Finset.univ.filter (fun u : EdgeGroup (Fin m) ↦ i ∈ edgeSupport u))
      (fun _ ↦ by simp)]
  have hsum :
      ∑ u ∈ Finset.univ.filter (fun u : EdgeGroup (Fin m) ↦ i ∈ edgeSupport u),
          mCanonicalMultiplicity G u =
        (Finset.univ.filter (fun x : V(G) ↦ i ∈ edgeSupport (mGamma G x))).card := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter
      (s := Finset.univ.filter (fun x : V(G) ↦ i ∈ edgeSupport (mGamma G x)))
      (t := Finset.univ.filter (fun u : EdgeGroup (Fin m) ↦ i ∈ edgeSupport u))
      (g := mGamma G)
    have hfilt :
        (Finset.univ.filter (fun x : V(G) ↦ i ∈ edgeSupport (mGamma G x))).filter
          (fun x ↦ mGamma G x ∈
            Finset.univ.filter (fun u : EdgeGroup (Fin m) ↦ i ∈ edgeSupport u)) =
        Finset.univ.filter (fun x : V(G) ↦ i ∈ edgeSupport (mGamma G x)) := by ext x; simp
    rw [hfilt] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [mCanonicalMultiplicity_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨hx ▸ (Finset.mem_filter.mp hu).2, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
  rw [hsum]
  have htwo := isolatedEdge_two_endpoints G ⟨i, ((isMGraph_def G).mp hG) ▸ Set.mem_univ i⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at htwo
  convert htwo using 2; ext x; simp [mem_edgeSupport_mGamma_iff]

/-- **Counterexample to Erratum 4 — Section 8.2, $m = 3$ table, row $L_2 + L_1$ (L1091)**:
No loopless finite-vertex $3$-graph `G` can realize the printed multiplicity tuple
$(m_0, m_{e_1}, m_{e_2}, m_{e_3}, m_{e_{12}}, m_{e_{13}}, m_{e_{23}}, m_{e_{123}}) =
(0, 1, 2, 1, 1, 0, 0, 0)$, because the multiplicities of elements supported on edge $e_2$ sum to
$2 + 1 + 0 + 0 = 3 \neq 2$. -/
theorem erratum_sec82_table_m3_L2_plus_L1 {α : Type*} (G : Graph α (Fin 3))
    [G.Loopless] [Finite V(G)] (hG : IsMGraph G) :
    let e₁ : EdgeGroup (Fin 3) := edgeGen 0
    let e₂ : EdgeGroup (Fin 3) := edgeGen 1
    let e₃ : EdgeGroup (Fin 3) := edgeGen 2
    ¬ (mCanonicalMultiplicity G 1 = 0 ∧
        mCanonicalMultiplicity G e₁ = 1 ∧
        mCanonicalMultiplicity G e₂ = 2 ∧
        mCanonicalMultiplicity G e₃ = 1 ∧
        mCanonicalMultiplicity G (e₁ * e₂) = 1 ∧
        mCanonicalMultiplicity G (e₁ * e₃) = 0 ∧
        mCanonicalMultiplicity G (e₂ * e₃) = 0 ∧
        mCanonicalMultiplicity G (e₁ * e₂ * e₃) = 0) := by
  classical
  intro e₁ e₂ e₃ ⟨_, _, hm2, _, hm12, _, hm23, hm123⟩
  have : Finite (EdgeGroup (Fin 3)) := finite_edgeGroup (Fin 3)
  have : Fintype (EdgeGroup (Fin 3)) := Fintype.ofFinite (EdgeGroup (Fin 3))
  have hsum2 := sum_mCanonicalMultiplicity_mem_edgeSupport_eq_two G hG 1
  rw [finsum_eq_sum_of_fintype,
    ← Finset.sum_subtype
      (Finset.univ.filter (fun u : EdgeGroup (Fin 3) ↦ (1 : Fin 3) ∈ edgeSupport u))
      (fun _ ↦ by simp)] at hsum2
  have hset :
      Finset.univ.filter (fun u : EdgeGroup (Fin 3) ↦ (1 : Fin 3) ∈ edgeSupport u) =
        {e₂, e₁ * e₂, e₂ * e₃, e₁ * e₂ * e₃} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h1
      have hc1 : edgeCoeff u 1 = 1 := edgeCoeff_eq_one_iff_mem_edgeSupport.mpr h1
      generalize h0 : edgeCoeff u 0 = c0
      generalize h2 : edgeCoeff u 2 = c2
      fin_cases c0 <;> fin_cases c2
      · left; exact edgeGroup_ext fun i ↦ by fin_cases i <;> simp [e₂, h0, hc1, h2] <;> rfl
      · right; right; left; exact edgeGroup_ext fun i ↦ by
          fin_cases i <;> simp [e₂, e₃, h0, hc1, h2] <;> rfl
      · right; left; exact edgeGroup_ext fun i ↦ by
          fin_cases i <;> simp [e₁, e₂, h0, hc1, h2] <;> rfl
      · right; right; right
        exact edgeGroup_ext fun i ↦ by fin_cases i <;> simp [e₁, e₂, e₃, h0, hc1, h2] <;> rfl
    · rintro (rfl | rfl | rfl | rfl) <;>
        rw [← edgeCoeff_eq_one_iff_mem_edgeSupport] <;> simp [e₁, e₂, e₃]
  have hne :
      e₂ ≠ e₁ * e₂ ∧ e₂ ≠ e₂ * e₃ ∧ e₂ ≠ e₁ * e₂ * e₃ ∧
        e₁ * e₂ ≠ e₂ * e₃ ∧ e₁ * e₂ ≠ e₁ * e₂ * e₃ ∧ e₂ * e₃ ≠ e₁ * e₂ * e₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    · have := congrArg (fun u ↦ edgeCoeff u 0) h; simp [e₁, e₂] at this
    · have := congrArg (fun u ↦ edgeCoeff u 2) h; simp [e₂, e₃] at this
    · have := congrArg (fun u ↦ edgeCoeff u 0) h; simp [e₁, e₂, e₃] at this
    · have := congrArg (fun u ↦ edgeCoeff u 0) h; simp [e₁, e₂, e₃] at this
    · have := congrArg (fun u ↦ edgeCoeff u 2) h; simp [e₁, e₂, e₃] at this
    · have := congrArg (fun u ↦ edgeCoeff u 0) h; simp [e₁, e₂, e₃] at this
  rw [hset, Finset.sum_insert, Finset.sum_insert, Finset.sum_pair hne.2.2.2.2.2,
    hm2, hm12, hm23, hm123] at hsum2
  · omega
  · simp [hne.2.2.2.1, hne.2.2.2.2.1]
  · simp [hne.1, hne.2.1, hne.2.2.1]

end Erratum4

/-! ### Erratum 5: Section 2.1 "Eulerian" prose (L224) vs. Proposition 7.4 (ii) (L826, L847) -/

section Erratum5

/-- The complete graph $K_4$ is Hamiltonian, witnessed by the $4$-cycle
$0 \to 1 \to 2 \to 3 \to 0$. -/
theorem completeGraph4_isHamiltonian : (SimpleGraph.completeGraph (Fin 4)).IsHamiltonian := by
  let w : (SimpleGraph.completeGraph (Fin 4)).Walk 0 0 :=
    SimpleGraph.Walk.cons (by decide : (SimpleGraph.completeGraph (Fin 4)).Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : (SimpleGraph.completeGraph (Fin 4)).Adj 1 2)
        (SimpleGraph.Walk.cons (by decide : (SimpleGraph.completeGraph (Fin 4)).Adj 2 3)
          (SimpleGraph.Walk.cons (by decide : (SimpleGraph.completeGraph (Fin 4)).Adj 3 0)
            SimpleGraph.Walk.nil)))
  have hw_cyc : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    exact ⟨⟨by decide⟩, by simp [w], by decide⟩
  have hw_ham : w.IsHamiltonianCycle :=
    (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq).mpr ⟨hw_cyc, rfl⟩
  exact hw_ham.isHamiltonian

/-- The underlying simple graph `G.toSimpleGraph` of $K_4$ admits a Hamiltonian cycle
$0 \to 1 \to 2 \to 3 \to 0$ passing through every vertex of `V(G)` exactly once. -/
theorem toSimpleGraph_completeGraph4_exists_hamiltonianCycle :
    let G := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))
    ∃ (u : V(G)) (w : G.toSimpleGraph.Walk u u), w.IsHamiltonianCycle := by
  intro G
  let v0 : V(G) := ⟨0, trivial⟩
  let v1 : V(G) := ⟨1, trivial⟩
  let v2 : V(G) := ⟨2, trivial⟩
  let v3 : V(G) := ⟨3, trivial⟩
  have hadj : ∀ (x y : V(G)), x.1 ≠ y.1 → G.toSimpleGraph.Adj x y := fun x y hxy ↦ by
    rw [Graph.toSimpleGraph_adj_iff, Graph.ofSimpleGraph_adj_iff, SimpleGraph.completeGraph_eq_top,
      SimpleGraph.top_adj]
    exact hxy
  let w : G.toSimpleGraph.Walk v0 v0 :=
    SimpleGraph.Walk.cons (hadj v0 v1 (by decide))
      (SimpleGraph.Walk.cons (hadj v1 v2 (by decide))
        (SimpleGraph.Walk.cons (hadj v2 v3 (by decide))
          (SimpleGraph.Walk.cons (hadj v3 v0 (by decide)) SimpleGraph.Walk.nil)))
  have hw_cyc : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp [w], ?_⟩
    · have hed : w.edges = [s(v0, v1), s(v1, v2), s(v2, v3), s(v3, v0)] := by simp [w]
      rw [hed]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_or, not_false_eq_true, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · intro h; have h' := congrArg (Sym2.map Subtype.val) h; simp [v0, v1, v2] at h'
      · intro h; have h' := congrArg (Sym2.map Subtype.val) h; simp [v0, v1, v2, v3] at h'
      · intro h; have h' := congrArg (Sym2.map Subtype.val) h; simp [v0, v1, v3] at h'
      · intro h; have h' := congrArg (Sym2.map Subtype.val) h; simp [v1, v2, v3] at h'
      · intro h; have h' := congrArg (Sym2.map Subtype.val) h; simp [v0, v1, v2, v3] at h'
      · intro h; have h' := congrArg (Sym2.map Subtype.val) h; simp [v0, v2, v3] at h'
    · have hsup : w.support = [v0, v1, v2, v3, v0] := by simp [w]
      rw [hsup, List.tail_cons]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_or, not_false_eq_true, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · exact fun h ↦ absurd (congrArg Subtype.val h) (by decide)
      · exact fun h ↦ absurd (congrArg Subtype.val h) (by decide)
      · exact fun h ↦ absurd (congrArg Subtype.val h) (by decide)
      · exact fun h ↦ absurd (congrArg Subtype.val h) (by decide)
      · exact fun h ↦ absurd (congrArg Subtype.val h) (by decide)
      · exact fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  refine ⟨v0, w, ⟨hw_cyc, fun ⟨x, _⟩ ↦ ?_⟩⟩
  have hsup : w.support = [v0, v1, v2, v3, v0] := by simp [w]
  have htail : w.tail.support = [v1, v2, v3, v0] := by
    rw [SimpleGraph.Walk.support_tail_of_not_nil _ (by simp [w]), hsup, List.tail_cons]
  rw [htail]
  fin_cases x <;>
    simp [v0, v1, v2, v3, Subtype.ext_iff]

/-- **Counterexample to Erratum 5 — Section 2.1 "Eulerian" (L224) vs. Proposition 7.4 (ii)**:
For $G = K_4$ ($|V| = 4$, $|E| = 6$) and every odd prime $p$, $G$ is simple, connected, and
Hamiltonian (admitting a cycle through every vertex once), yet $\chi_\rho(a_m) = -4 \neq 4 = |V|$
in $\overline{\mathbb{F}}_p$. -/
theorem erratum_eulerian_vs_hamiltonian_K4 (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    let G := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))
    G.Simple ∧ G.Connected ∧
      (SimpleGraph.completeGraph (Fin 4)).IsHamiltonian ∧
      (∃ (u : V(G)) (w : G.toSimpleGraph.Walk u u), w.IsHamiltonianCycle) ∧
      graphChar p G (allEdges G) ≠ (Nat.card V(G) : AlgBar p) := by
  intro G
  have hchar : graphChar p G (allEdges G) = -4 :=
    (erratum_prop72_v_and_cor73_iii_K4 p hp).2.2.1
  refine ⟨simple_ofSimpleGraph _, completeGraph4_connected, completeGraph4_isHamiltonian,
    toSimpleGraph_completeGraph4_exists_hamiltonianCycle, ?_⟩
  rw [hchar, completeGraph4_card_V]
  intro h
  exact pow_ne_zero 3 (two_ne_zero_algBar hp)
    (by push_cast at h; linear_combination -h : (2 : AlgBar p) ^ 3 = 0)

/-- Concrete existence witness for Erratum 5 (realized by $p = 17 > |V(K_4)| + 2|E(K_4)| = 16$):
$K_4$ satisfies every hypothesis of Proposition 7.4 (ii) and is Hamiltonian, yet admits no closed
Eulerian trail and satisfies $\chi_\rho(a_m) \neq |V| \pmod p$. -/
theorem erratum_eulerian_vs_hamiltonian_K4_exists_prime :
    let G := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))
    ∃ (p : ℕ) (_ : Fact p.Prime),
      Nat.card V(G) + 2 * Nat.card E(G) < p ∧
      G.Simple ∧ G.Connected ∧
      (SimpleGraph.completeGraph (Fin 4)).IsHamiltonian ∧
      (∃ (u : V(G)) (w : G.toSimpleGraph.Walk u u), w.IsHamiltonianCycle) ∧
      ¬ (∃ (u : V(G)) (w : G.toSimpleGraph.Walk u u), w.IsEulerian) ∧
      graphChar p G (allEdges G) ≠ (Nat.card V(G) : AlgBar p) := by
  intro G
  have : G.Simple := simple_ofSimpleGraph _
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hlt : Nat.card V(G) + 2 * Nat.card E(G) < 17 := by
    rw [completeGraph4_card_V, completeGraph4_card_E]; omega
  have hmain := erratum_eulerian_vs_hamiltonian_K4 17 (by decide)
  refine ⟨17, inferInstance, hlt, hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, ?_, hmain.2.2.2.2⟩
  rw [← graphChar_allEdges_eq_card_iff_exists_closed_isEulerian 17 G completeGraph4_connected
    (by omega)]
  exact hmain.2.2.2.2

end Erratum5

end Papers.arxiv_2607_15287
