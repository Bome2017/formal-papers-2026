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

public import Papers.arxiv_2607_15287.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import TauCeti.Combinatorics.Graph.Connectivity.Component

import PaperLib.Combinatorics.SimpleGraph.Eulerian
import Mathlib.Data.Fintype.BigOperators

/-!
# Character values, signatures, and graph-theoretic characterizations

This module formalizes Section 7 (Proposition 7.2, Corollary 7.3, and Proposition 7.4) of
*Linear representation of groups associated to graphs* (`arXiv:2607.15287`), under standard Lean
axioms.

## Main declarations

- `graphChar_one`, `sum_evalChar_gamma_support_eq`, `sum_evalChar_gamma_eq`:
  Proposition 7.2 (i)–(ii) for the identity element and vertex-character sums.
- `signature_of_iso_pathGraph`, `graphChar_of_iso_pathGraph`, `signature_of_iso_cycleGraph`,
  `graphChar_of_iso_cycleGraph`, `signature_of_iso_completeGraph`,
  `graphChar_of_iso_completeGraph`:
  Proposition 7.2 (iii)–(v) for edge-induced paths, cycles, and complete graphs.
- `edgeInducedSubgraph_allEdges_eq_self_of_no_isolated`,
  `thinness_allEdges_eq_zero_of_no_isolated`, `graphChar_allEdges_of_iso_pathGraph`,
  `graphChar_allEdges_of_iso_cycleGraph`, `graphChar_allEdges_of_iso_completeGraph`:
  Corollary 7.3 for full-edge elements $a_m$ on paths, cycles, and complete graphs.
- `signature_eq_neg_two_mul_card_iff_isMatching`,
  `graphChar_allEdges_eq_card_iff_forall_even_degree`,
  `graphChar_allEdges_eq_card_iff_exists_closed_isEulerian`,
  `graphChar_eq_signature_iff_vertexSet_eq`, `graphChar_eq_signature_iff_isEdgeCover`:
  Proposition 7.4 (i)–(iii) characterizing matchings, Eulerian graphs, and edge covers via
  $\chi_\rho$ and $s_\rho$.

## Source correspondence

- Proposition 7.2 (`18-6-2026-linearRepresentationJA.tex`: L778–804).
- Corollary 7.3 (`18-6-2026-linearRepresentationJA.tex`: L807–818).
- Proposition 7.4 (`18-6-2026-linearRepresentationJA.tex`: L822–855).

## Formalization Notes

Three computational slips in the printed Section 7 formulas are recorded with genuine-carrier
counterexamples in `Papers.arxiv_2607_15287.ErrataCounterexamples` (documented in
`Papers/arxiv_2607_15287/README.md`) and proved in their repaired forms here:

1. Proposition 7.2 (ii) (L783) prints $\sum_{e \in E} \chi_{\gamma(x)}(e) = -\deg(x) + t(a)$ with
   an unbound $a$; the true sum over all edges is $|E| - 2\deg(x) \pmod p$.
2. Proposition 7.2 (iii) (L784, L800) and Corollary 7.3 (i) (L812) count $k - 2$ internal
   vertices of the $k$-edge path $L_k$ instead of $k - 1$, yielding $|\sigma(a)| - 4$ instead of
   the true signature $|\sigma(a)| - 3$.
3. Proposition 7.2 (v) (L786–787) and Corollary 7.3 (iii) (L814) multiply $(-1)^{k-1}$ by the
   edge count $|\sigma(a)| = \binom{k}{2}$ instead of the vertex count $k$ (and Prop 7.2 (v)
   writes $s_\rho(a)$ instead of $\chi_\rho(a)$ while adding $t(a)$).
-/

public section

namespace Papers.arxiv_2607_15287

open scoped Graph

/-! ### Internal helpers for `Graph.ofSimpleGraph`, simple-graph degrees, and parity sums -/

section Helpers

private lemma loopless_ofSimpleGraph {V : Type*} (S : SimpleGraph V) :
    (Graph.ofSimpleGraph S).Loopless where
  not_isLoopAt e x h := by
    rcases h with ⟨rfl, he⟩
    exact S.irrefl he

private lemma loopless_of_iso {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}
    (Φ : G.Iso H) [H.Loopless] : G.Loopless where
  not_isLoopAt e x h := by
    have hH : H.IsLoopAt (Φ.edgeEquiv ⟨e, h.edge_mem⟩) (Φ.vertexEquiv ⟨x, h.vertex_mem⟩) :=
      (Φ.map_isLoopAt_iff_degree ⟨e, h.edge_mem⟩ ⟨x, h.vertex_mem⟩).mpr h
    exact H.not_isLoopAt _ _ hH

private lemma natCard_edgeSet_ofSimpleGraph {V : Type*} [Fintype V] (S : SimpleGraph V)
    [DecidableRel S.Adj] :
    Nat.card E(Graph.ofSimpleGraph S) = S.edgeFinset.card := by
  have he : E(Graph.ofSimpleGraph S) = (S.edgeFinset : Set (Sym2 V)) := by
    ext e
    simp
  rw [he, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma finsum_neg_one_pow_degree_eq_sub {ι : Type*} [Fintype ι] (p : ℕ) [Fact p.Prime]
    (d : ι → ℕ) [DecidablePred fun x ↦ Even (d x)] [DecidablePred fun x ↦ Odd (d x)] :
    ∑ᶠ x : ι, (-1 : AlgBar p) ^ d x =
      ((Finset.univ.filter (fun x : ι ↦ Even (d x))).card : AlgBar p) -
        ((Finset.univ.filter (fun x : ι ↦ Odd (d x))).card : AlgBar p) := by
  classical
  rw [finsum_eq_sum_of_fintype]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
    (p := fun x : ι ↦ Even (d x)) (f := fun x : ι ↦ (-1 : AlgBar p) ^ d x)).symm
  rw [hsplit]
  have heven : ∑ x ∈ Finset.univ.filter (fun x : ι ↦ Even (d x)), (-1 : AlgBar p) ^ d x =
      ((Finset.univ.filter (fun x : ι ↦ Even (d x))).card : AlgBar p) := by
    have h1 : ∀ x ∈ Finset.univ.filter (fun x : ι ↦ Even (d x)),
        (-1 : AlgBar p) ^ d x = 1 := fun x hx ↦ (Finset.mem_filter.mp hx).2.neg_one_pow
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : Finset.univ.filter (fun x : ι ↦ ¬Even (d x)) =
      Finset.univ.filter (fun x : ι ↦ Odd (d x)) := by
    ext x
    simp [Nat.not_even_iff_odd]
  have hodd : ∑ x ∈ Finset.univ.filter (fun x : ι ↦ ¬Even (d x)), (-1 : AlgBar p) ^ d x =
      -((Finset.univ.filter (fun x : ι ↦ Odd (d x))).card : AlgBar p) := by
    rw [hfilt]
    have h1 : ∀ x ∈ Finset.univ.filter (fun x : ι ↦ Odd (d x)),
        (-1 : AlgBar p) ^ d x = -1 := fun x hx ↦ (Finset.mem_filter.mp hx).2.neg_one_pow
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  rw [heven, hodd, sub_eq_add_neg]

private lemma card_even_add_card_odd {ι : Type*} [Fintype ι] (d : ι → ℕ)
    [DecidablePred fun x ↦ Even (d x)] [DecidablePred fun x ↦ Odd (d x)] :
    (Finset.univ.filter (fun x : ι ↦ Even (d x))).card +
      (Finset.univ.filter (fun x : ι ↦ Odd (d x))).card = Fintype.card ι := by
  classical
  have hfilt : Finset.univ.filter (fun x : ι ↦ Odd (d x)) =
      Finset.univ.filter (fun x : ι ↦ ¬Even (d x)) := by
    ext x
    simp [Nat.not_even_iff_odd]
  rw [hfilt, Finset.card_filter_add_card_filter_not, Finset.card_univ]

private lemma pathGraph_degree_zero {k : ℕ} (hk : 1 ≤ k) :
    (SimpleGraph.pathGraph (k + 1)).degree 0 = 1 := by
  have hnf : (SimpleGraph.pathGraph (k + 1)).neighborFinset 0 = {⟨1, by omega⟩} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton]
    constructor
    · intro h
      apply Fin.ext
      rcases h with h | h
      · simpa using h.symm
      · simp at h
    · intro h
      subst h
      left
      simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]

private lemma pathGraph_degree_last {k : ℕ} (hk : 1 ≤ k) :
    (SimpleGraph.pathGraph (k + 1)).degree (Fin.last k) = 1 := by
  have hnf : (SimpleGraph.pathGraph (k + 1)).neighborFinset (Fin.last k) =
      {⟨k - 1, by omega⟩} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
      Fin.val_last]
    constructor
    · intro h
      apply Fin.ext
      dsimp only
      rcases h with h | h <;> omega
    · intro h
      subst h
      right
      dsimp only
      omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]

private lemma pathGraph_degree_interior {k : ℕ} {v : Fin (k + 1)} (h0 : v ≠ 0)
    (hlast : v ≠ Fin.last k) :
    (SimpleGraph.pathGraph (k + 1)).degree v = 2 := by
  have hv0 : 0 < v.val := Nat.pos_of_ne_zero (fun h ↦ h0 (Fin.ext h))
  have hvk : v.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp v.isLt)
    (fun h ↦ hlast (Fin.ext h))
  have hnf : (SimpleGraph.pathGraph (k + 1)).neighborFinset v =
      {⟨v.val - 1, by omega⟩, ⟨v.val + 1, by omega⟩} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      rcases h with h | h
      · right; exact Fin.ext h.symm
      · left; apply Fin.ext; dsimp only; omega
    · rintro (rfl | rfl)
      · right; dsimp only; omega
      · left; rfl
  have hne : (⟨v.val - 1, by omega⟩ : Fin (k + 1)) ≠ ⟨v.val + 1, by omega⟩ := by
    intro h
    have hval := congrArg Fin.val h
    dsimp only at hval
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_pair hne]

private lemma card_edgeFinset_pathGraph (k : ℕ) :
    (SimpleGraph.pathGraph (k + 1)).edgeFinset.card = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hemp : (SimpleGraph.pathGraph 1).edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.notMem_empty,
          iff_false]
        intro h
        exact (SimpleGraph.pathGraph 1).irrefl (Subsingleton.elim v u ▸ h)
    rw [hemp, Finset.card_empty]
  · have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (SimpleGraph.pathGraph (k + 1))
    have h0last : (0 : Fin (k + 1)) ≠ Fin.last k := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    have hsplit : ∑ v : Fin (k + 1), (SimpleGraph.pathGraph (k + 1)).degree v =
        (SimpleGraph.pathGraph (k + 1)).degree 0 +
          (SimpleGraph.pathGraph (k + 1)).degree (Fin.last k) +
          ∑ v ∈ Finset.univ.erase (Fin.last k) |>.erase 0,
            (SimpleGraph.pathGraph (k + 1)).degree v := by
      have hmem0 : (0 : Fin (k + 1)) ∈ Finset.univ.erase (Fin.last k) :=
        Finset.mem_erase.mpr ⟨h0last, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last k)),
        ← Finset.add_sum_erase _ _ hmem0]
      ring
    have hinter : ∑ v ∈ (Finset.univ.erase (Fin.last k)).erase 0,
        (SimpleGraph.pathGraph (k + 1)).degree v = 2 * (k - 1) := by
      have hdeg : ∀ v ∈ (Finset.univ.erase (Fin.last k)).erase 0,
          (SimpleGraph.pathGraph (k + 1)).degree v = 2 := by
        intro v hv
        exact pathGraph_degree_interior (Finset.ne_of_mem_erase hv)
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv))
      rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0last, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hsplit, pathGraph_degree_zero hk, pathGraph_degree_last hk, hinter] at hsum
    omega

private lemma card_edgeFinset_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    (SimpleGraph.cycleGraph k).edgeFinset.card = k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (SimpleGraph.cycleGraph (m + 3))
  have hdeg : ∀ v : Fin (m + 3), (SimpleGraph.cycleGraph (m + 3)).degree v = 2 :=
    fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

private lemma completeGraph_degree (k : ℕ) (v : Fin k) :
    (SimpleGraph.completeGraph (Fin k)).degree v = k - 1 := by
  have hnf : (SimpleGraph.completeGraph (Fin k)).neighborFinset v = Finset.univ.erase v := by
    ext w
    simp [SimpleGraph.completeGraph_eq_top, ne_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

private lemma degree_toSimpleGraph_eq {α β : Type*} (G : Graph α β) [G.Simple]
    [Fintype V(G)] [Finite E(G)] [DecidableRel G.toSimpleGraph.Adj] (x : V(G)) :
    G.toSimpleGraph.degree x = G.degree x.1 := by
  have hloop : G.loopSet x.1 = ∅ := by
    ext e
    simp
  rw [Graph.degree_eq_ncard_add_ncard_of_finite, hloop, Set.ncard_empty, add_zero,
    ← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
    SimpleGraph.coe_neighborFinset]
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ?_
  refine Equiv.ofBijective (fun y : G.toSimpleGraph.neighborSet x ↦
    ⟨Classical.choose ((Graph.toSimpleGraph_adj_iff x y.1).mp y.2),
      (Classical.choose_spec ((Graph.toSimpleGraph_adj_iff x y.1).mp y.2)).inc_left⟩) ⟨?_, ?_⟩
  · intro y₁ y₂ h
    have heq : Classical.choose ((Graph.toSimpleGraph_adj_iff x y₁.1).mp y₁.2) =
        Classical.choose ((Graph.toSimpleGraph_adj_iff x y₂.1).mp y₂.2) :=
      congrArg Subtype.val h
    have hl₁ := Classical.choose_spec ((Graph.toSimpleGraph_adj_iff x y₁.1).mp y₁.2)
    have hl₂ := Classical.choose_spec ((Graph.toSimpleGraph_adj_iff x y₂.1).mp y₂.2)
    rw [heq] at hl₁
    apply Subtype.ext
    apply Subtype.ext
    rcases hl₁.symm.left_eq_or_eq hl₂ with h1x | h12
    · exfalso
      have hloopAt : G.IsLink (Classical.choose ((Graph.toSimpleGraph_adj_iff x y₂.1).mp y₂.2))
          x.1 x.1 := by
        rwa [h1x] at hl₁
      exact G.not_isLoopAt _ x.1 hloopAt
    · exact h12
  · rintro ⟨e, he⟩
    rcases he with ⟨y, hlink⟩
    have hadj : G.toSimpleGraph.Adj x ⟨y, hlink.right_mem⟩ :=
      (Graph.toSimpleGraph_adj_iff x ⟨y, hlink.right_mem⟩).mpr ⟨e, hlink⟩
    refine ⟨⟨⟨y, hlink.right_mem⟩, hadj⟩, Subtype.ext ?_⟩
    have hspec := Classical.choose_spec ((Graph.toSimpleGraph_adj_iff x ⟨y, hlink.right_mem⟩).mp
      hadj)
    exact hspec.eq hlink

private lemma exists_inc_of_iso_ofSimpleGraph {α β V : Type*} {G : Graph α β} {S : SimpleGraph V}
    (Φ : G.Iso (Graph.ofSimpleGraph S)) (hS : ∀ v : V, ∃ w : V, S.Adj v w) :
    ∀ x ∈ V(G), ∃ e, G.Inc e x := by
  intro x hx
  obtain ⟨w, hvw⟩ := hS (Φ.vertexEquiv ⟨x, hx⟩).1
  have hadj : (Graph.ofSimpleGraph S).Adj (Φ.vertexEquiv ⟨x, hx⟩).1 w :=
    (Graph.ofSimpleGraph_adj_iff _ _).mpr hvw
  obtain ⟨eH, hlinkH⟩ := hadj
  have hincH : (Graph.ofSimpleGraph S).Inc eH (Φ.vertexEquiv ⟨x, hx⟩).1 := hlinkH.inc_left
  refine ⟨(Φ.edgeEquiv.symm ⟨eH, hincH.edge_mem⟩).1, ?_⟩
  have hincG := Φ.map_inc_iff (Φ.edgeEquiv.symm ⟨eH, hincH.edge_mem⟩) ⟨x, hx⟩
  rw [Equiv.apply_symm_apply] at hincG
  exact hincG.mp hincH

end Helpers

/-! ### Proposition 7.2: Character values and signatures -/

section Proposition72

/-- **Proposition 7.2 (i)**: At the identity $1 \in \mathbb{E}(\Gamma)$,
$\chi_\rho(1) = \overline{|V(\Gamma)|}$ in $\overline{\mathbb{F}}_p$. -/
theorem graphChar_one (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] :
    graphChar p G 1 = (Nat.card V(G) : AlgBar p) := by
  have : Fintype V(G) := Fintype.ofFinite V(G)
  rw [graphChar_eq_finsum_evalChar, finsum_eq_sum_of_fintype]
  simp only [evalChar_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card]

/-- **Proposition 7.2 (ii) (support sum)**: For any vertex $x \in V(\Gamma)$ of a loopless
finite-edge graph, $\sum_{e \in \sigma(\gamma(x))} \chi_{\gamma(x)}(e) = -\deg(x)$ in
$\overline{\mathbb{F}}_p$. -/
theorem sum_evalChar_gamma_support_eq (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β)
    [G.Loopless] [Finite E(G)] (x : V(G)) :
    ∑ e ∈ edgeSupport (gamma G x), evalChar p (dualChar (gamma G x)) (edgeGen e) =
      -(G.degree x.1 : AlgBar p) := by
  classical
  have hterm : ∀ e ∈ edgeSupport (gamma G x),
      evalChar p (dualChar (gamma G x)) (edgeGen e) = -1 := by
    intro e he
    rw [evalChar_def, dualChar_apply_edgeGen]
    simp [he]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_neg_one,
    card_edgeSupport_gamma]

/-- **Proposition 7.2 (ii) (full edge-set sum, repaired)**: For any vertex $x \in V(\Gamma)$ of a
loopless finite-edge graph, $\sum_{e \in E(\Gamma)} \chi_{\gamma(x)}(e) = |E(\Gamma)| - 2\deg(x)$
in $\overline{\mathbb{F}}_p$. -/
theorem sum_evalChar_gamma_eq (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β)
    [G.Loopless] [Finite E(G)] (x : V(G)) :
    ∑ᶠ e : E(G), evalChar p (dualChar (gamma G x)) (edgeGen e) =
      (Nat.card E(G) : AlgBar p) - 2 * (G.degree x.1 : AlgBar p) := by
  classical
  have : Fintype E(G) := Fintype.ofFinite E(G)
  rw [finsum_eq_sum_of_fintype]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset E(G)))
    (p := fun e : E(G) ↦ e ∈ edgeSupport (gamma G x))
    (f := fun e : E(G) ↦ evalChar p (dualChar (gamma G x)) (edgeGen e))).symm
  rw [hsplit]
  have hmem : Finset.univ.filter (fun e : E(G) ↦ e ∈ edgeSupport (gamma G x)) =
      edgeSupport (gamma G x) := by
    ext e; simp
  have hnot : ∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ e ∉ edgeSupport (gamma G x)),
      evalChar p (dualChar (gamma G x)) (edgeGen e) =
      ((Finset.univ.filter (fun e : E(G) ↦ e ∉ edgeSupport (gamma G x))).card : AlgBar p) := by
    have h1 : ∀ e ∈ Finset.univ.filter (fun e : E(G) ↦ e ∉ edgeSupport (gamma G x)),
        evalChar p (dualChar (gamma G x)) (edgeGen e) = 1 := by
      intro e he
      rw [evalChar_def, dualChar_apply_edgeGen]
      simp [(Finset.mem_filter.mp he).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset E(G))) (p := fun e : E(G) ↦ e ∈ edgeSupport (gamma G x))
  rw [hmem, Finset.card_univ, ← Nat.card_eq_fintype_card, card_edgeSupport_gamma] at hcard
  have hcast :
      ((Finset.univ.filter (fun e : E(G) ↦ e ∉ edgeSupport (gamma G x))).card : AlgBar p) =
      (Nat.card E(G) : AlgBar p) - (G.degree x.1 : AlgBar p) := by
    have hnat : (G.degree x.1 : AlgBar p) +
        ((Finset.univ.filter (fun e : E(G) ↦ e ∉ edgeSupport (gamma G x))).card : AlgBar p) =
        (Nat.card E(G) : AlgBar p) := by
      rw [← Nat.cast_add, hcard]
    exact eq_sub_of_add_eq' hnat
  rw [hmem, sum_evalChar_gamma_support_eq, hnot, hcast]
  ring

/-- The signature $s_\rho(a)$ depends only on the isomorphism type of $\Gamma(a)$. -/
theorem signature_eq_finsum_of_iso (p : ℕ) [Fact p.Prime] {α β α' β' : Type*}
    {G : Graph α β} {a : EdgeGroup E(G)} {H : Graph α' β'}
    (Φ : (edgeInducedSubgraph G a).Iso H) :
    signature p G a = ∑ᶠ x : V(H), (-1 : AlgBar p) ^ H.degree x.1 := by
  rw [signature_def]
  have hdeg : ∀ x : V(edgeInducedSubgraph G a),
      (-1 : AlgBar p) ^ (edgeInducedSubgraph G a).degree x.1 =
        (-1 : AlgBar p) ^ H.degree (Φ.vertexEquiv x).1 := fun x ↦ by
    rw [Φ.degree_eq x]
  simp_rw [hdeg]
  exact finsum_comp_equiv (f := fun x : V(H) ↦ (-1 : AlgBar p) ^ H.degree x.1) Φ.vertexEquiv

/-- The support size $|\sigma(a)|$ equals the edge count $|E(H)|$ of any graph
$H \simeq \Gamma(a)$. -/
theorem card_edgeSupport_eq_natCard_of_iso {α β α' β' : Type*}
    {G : Graph α β} {a : EdgeGroup E(G)} {H : Graph α' β'}
    (Φ : (edgeInducedSubgraph G a).Iso H) :
    (edgeSupport a).card = Nat.card E(H) := by
  rw [← natCard_edgeSet_edgeInducedSubgraph G a]
  exact Nat.card_congr Φ.edgeEquiv

private lemma signature_eq_sum_simpleGraph_of_iso (p : ℕ) [Fact p.Prime] {α β V : Type*}
    [Fintype V] {G : Graph α β} {a : EdgeGroup E(G)} {S : SimpleGraph V} [DecidableRel S.Adj]
    (Φ : (edgeInducedSubgraph G a).Iso (Graph.ofSimpleGraph S)) :
    signature p G a = ∑ v : V, (-1 : AlgBar p) ^ S.degree v := by
  rw [signature_eq_finsum_of_iso p Φ]
  let e : V(Graph.ofSimpleGraph S) ≃ V :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 : ∀ x : V(Graph.ofSimpleGraph S),
      (-1 : AlgBar p) ^ (Graph.ofSimpleGraph S).degree x.1 =
        (-1 : AlgBar p) ^ S.degree (e x) := fun x ↦ by
    rw [Graph.degree_ofSimpleGraph]
    rfl
  simp_rw [h1]
  rw [finsum_comp_equiv (f := fun v : V ↦ (-1 : AlgBar p) ^ S.degree v) e,
    finsum_eq_sum_of_fintype]

/-- If $\Gamma(a) \simeq L_k$ (the $k$-edge path on $k + 1$ vertices), then $|\sigma(a)| = k$. -/
theorem card_edgeSupport_of_iso_pathGraph {α β : Type*} {G : Graph α β} {a : EdgeGroup E(G)}
    {k : ℕ}
    (Φ : (edgeInducedSubgraph G a).Iso (Graph.ofSimpleGraph (SimpleGraph.pathGraph (k + 1)))) :
    (edgeSupport a).card = k := by
  rw [card_edgeSupport_eq_natCard_of_iso Φ, natCard_edgeSet_ofSimpleGraph,
    card_edgeFinset_pathGraph]

/-- **Proposition 7.2 (iii) (signature, repaired)**: If $\Gamma(a) \simeq L_k$ ($k \ge 1$ edges),
then $s_\rho(a) = k - 3$ in $\overline{\mathbb{F}}_p$. -/
theorem signature_of_iso_pathGraph (p : ℕ) [Fact p.Prime] {α β : Type*} {G : Graph α β}
    {a : EdgeGroup E(G)} {k : ℕ} (hk : 1 ≤ k)
    (Φ : (edgeInducedSubgraph G a).Iso (Graph.ofSimpleGraph (SimpleGraph.pathGraph (k + 1)))) :
    signature p G a = (k : AlgBar p) - 3 := by
  rw [signature_eq_sum_simpleGraph_of_iso p Φ]
  have h0last : (0 : Fin (k + 1)) ≠ Fin.last k := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hmem0 : (0 : Fin (k + 1)) ∈ Finset.univ.erase (Fin.last k) :=
    Finset.mem_erase.mpr ⟨h0last, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last k)),
    ← Finset.add_sum_erase _ _ hmem0, pathGraph_degree_last hk, pathGraph_degree_zero hk]
  have hinter : ∑ v ∈ (Finset.univ.erase (Fin.last k)).erase 0,
      (-1 : AlgBar p) ^ (SimpleGraph.pathGraph (k + 1)).degree v =
      ((k - 1 : ℕ) : AlgBar p) := by
    have hdeg : ∀ v ∈ (Finset.univ.erase (Fin.last k)).erase 0,
        (-1 : AlgBar p) ^ (SimpleGraph.pathGraph (k + 1)).degree v = 1 := by
      intro v hv
      rw [pathGraph_degree_interior (Finset.ne_of_mem_erase hv)
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv))]
      norm_num
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem hmem0, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    congr 1
  rw [hinter, pow_one, Nat.cast_sub hk, Nat.cast_one]
  ring

/-- **Proposition 7.2 (iii) (signature in terms of $|\sigma(a)|$, repaired)**: If
$\Gamma(a) \simeq L_k$ ($k \ge 1$), then $s_\rho(a) = |\sigma(a)| - 3$ in
$\overline{\mathbb{F}}_p$. -/
theorem signature_of_iso_pathGraph_card (p : ℕ) [Fact p.Prime] {α β : Type*} {G : Graph α β}
    {a : EdgeGroup E(G)} {k : ℕ} (hk : 1 ≤ k)
    (Φ : (edgeInducedSubgraph G a).Iso (Graph.ofSimpleGraph (SimpleGraph.pathGraph (k + 1)))) :
    signature p G a = ((edgeSupport a).card : AlgBar p) - 3 := by
  rw [signature_of_iso_pathGraph p hk Φ, card_edgeSupport_of_iso_pathGraph Φ]

/-- **Proposition 7.2 (iii) (repaired)**: If $\Gamma(a) \simeq L_k$ ($k \ge 1$), then
$\chi_\rho(a) = |\sigma(a)| - 3 + t(a)$ in $\overline{\mathbb{F}}_p$. -/
theorem graphChar_of_iso_pathGraph (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β)
    [G.Loopless] [Finite V(G)] [Finite E(G)] {a : EdgeGroup E(G)} {k : ℕ} (hk : 1 ≤ k)
    (Φ : (edgeInducedSubgraph G a).Iso (Graph.ofSimpleGraph (SimpleGraph.pathGraph (k + 1)))) :
    graphChar p G a = ((edgeSupport a).card : AlgBar p) - 3 + (thinness G a : AlgBar p) := by
  rw [graphChar_eq_signature_add_thinness, signature_of_iso_pathGraph_card p hk Φ]

/-- If $\Gamma(a) \simeq C_k$ ($k \ge 3$), then $|\sigma(a)| = k$. -/
theorem card_edgeSupport_of_iso_cycleGraph {α β : Type*} {G : Graph α β} {a : EdgeGroup E(G)}
    {k : ℕ} (hk : 3 ≤ k)
    (Φ : (edgeInducedSubgraph G a).Iso (Graph.ofSimpleGraph (SimpleGraph.cycleGraph k))) :
    (edgeSupport a).card = k := by
  rw [card_edgeSupport_eq_natCard_of_iso Φ, natCard_edgeSet_ofSimpleGraph,
    card_edgeFinset_cycleGraph hk]

/-- **Proposition 7.2 (iv) (signature)**: If $\Gamma(a) \simeq C_k$ ($k \ge 3$), then
$s_\rho(a) = k$ in $\overline{\mathbb{F}}_p$. -/
theorem signature_of_iso_cycleGraph (p : ℕ) [Fact p.Prime] {α β : Type*} {G : Graph α β}
    {a : EdgeGroup E(G)} {k : ℕ} (hk : 3 ≤ k)
    (Φ : (edgeInducedSubgraph G a).Iso (Graph.ofSimpleGraph (SimpleGraph.cycleGraph k))) :
    signature p G a = (k : AlgBar p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [signature_eq_sum_simpleGraph_of_iso p Φ]
  have h1 : ∀ v : Fin (m + 3),
      (-1 : AlgBar p) ^ (SimpleGraph.cycleGraph (m + 3)).degree v = 1 := by
    intro v
    rw [SimpleGraph.cycleGraph_degree_three_le]
    norm_num
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **Proposition 7.2 (iv) (signature in terms of $|\sigma(a)|$)**: If $\Gamma(a) \simeq C_k$
($k \ge 3$), then $s_\rho(a) = |\sigma(a)|$ in $\overline{\mathbb{F}}_p$. -/
theorem signature_of_iso_cycleGraph_card (p : ℕ) [Fact p.Prime] {α β : Type*} {G : Graph α β}
    {a : EdgeGroup E(G)} {k : ℕ} (hk : 3 ≤ k)
    (Φ : (edgeInducedSubgraph G a).Iso (Graph.ofSimpleGraph (SimpleGraph.cycleGraph k))) :
    signature p G a = ((edgeSupport a).card : AlgBar p) := by
  rw [signature_of_iso_cycleGraph p hk Φ, card_edgeSupport_of_iso_cycleGraph hk Φ]

/-- **Proposition 7.2 (iv)**: If $\Gamma(a) \simeq C_k$ ($k \ge 3$), then
$\chi_\rho(a) = |\sigma(a)| + t(a)$ in $\overline{\mathbb{F}}_p$. -/
theorem graphChar_of_iso_cycleGraph (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β)
    [G.Loopless] [Finite V(G)] [Finite E(G)] {a : EdgeGroup E(G)} {k : ℕ} (hk : 3 ≤ k)
    (Φ : (edgeInducedSubgraph G a).Iso (Graph.ofSimpleGraph (SimpleGraph.cycleGraph k))) :
    graphChar p G a = ((edgeSupport a).card : AlgBar p) + (thinness G a : AlgBar p) := by
  rw [graphChar_eq_signature_add_thinness, signature_of_iso_cycleGraph_card p hk Φ]

/-- **Proposition 7.2 (v) (signature, repaired)**: If $\Gamma(a) \simeq K_k$, then
$s_\rho(a) = (-1)^{k - 1} k$ in $\overline{\mathbb{F}}_p$. -/
theorem signature_of_iso_completeGraph (p : ℕ) [Fact p.Prime] {α β : Type*} {G : Graph α β}
    {a : EdgeGroup E(G)} {k : ℕ}
    (Φ : (edgeInducedSubgraph G a).Iso
      (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin k)))) :
    signature p G a = (-1 : AlgBar p) ^ (k - 1) * (k : AlgBar p) := by
  rw [signature_eq_sum_simpleGraph_of_iso p Φ]
  simp only [completeGraph_degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_comm]

/-- **Proposition 7.2 (v) (repaired)**: If $\Gamma(a) \simeq K_k$, then
$\chi_\rho(a) = (-1)^{k - 1} k + t(a)$ in $\overline{\mathbb{F}}_p$. -/
theorem graphChar_of_iso_completeGraph (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β)
    [G.Loopless] [Finite V(G)] [Finite E(G)] {a : EdgeGroup E(G)} {k : ℕ}
    (Φ : (edgeInducedSubgraph G a).Iso
      (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin k)))) :
    graphChar p G a = (-1 : AlgBar p) ^ (k - 1) * (k : AlgBar p) + (thinness G a : AlgBar p) := by
  rw [graphChar_eq_signature_add_thinness, signature_of_iso_completeGraph p Φ]

end Proposition72

/-! ### Corollary 7.3: Full-edge character values on paths, cycles, and complete graphs -/

section Corollary73

/-- If every vertex of `G` has an incident edge, then $\Gamma(a_m) = \Gamma$. -/
theorem edgeInducedSubgraph_allEdges_eq_self_of_no_isolated {α β : Type*} (G : Graph α β)
    [Finite E(G)] (h : ∀ x ∈ V(G), ∃ e, G.Inc e x) :
    edgeInducedSubgraph G (allEdges G) = G := by
  rw [edgeInducedSubgraph_def]
  have hset : (edgeSupport (allEdges G) : Set E(G)) = {e : E(G) | (e : β) ∈ E(G)} := by
    ext e
    simp
  rw [hset]
  exact Graph.matchingSubgraph_eq_of_le_of_exists_inc (le_refl G) h

/-- If every vertex of `G` has an incident edge, then $t(a_m) = 0$. -/
theorem thinness_allEdges_eq_zero_of_no_isolated {α β : Type*} (G : Graph α β) [Finite E(G)]
    (h : ∀ x ∈ V(G), ∃ e, G.Inc e x) :
    thinness G (allEdges G) = 0 := by
  simp [thinness_def, edgeInducedSubgraph_allEdges_eq_self_of_no_isolated G h]

/-- Every vertex of a connected graph with at least two vertices has an incident edge. -/
theorem exists_inc_of_connected_of_two_le_card {α β : Type*} {G : Graph α β} [Finite V(G)]
    (hconn : G.Connected) (hn : 2 ≤ Nat.card V(G)) :
    ∀ x ∈ V(G), ∃ e, G.Inc e x := by
  intro x hx
  have hnt : Nontrivial V(G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y, hyx⟩ := exists_ne (⟨x, hx⟩ : V(G))
  have hxy : x ≠ y.1 := fun h ↦ hyx (Subtype.ext h.symm)
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hconn.reachable hx y.2)
  cases p with
  | nil => exact absurd rfl hxy
  | cons e hlink _ => exact ⟨e, hlink.inc_left⟩

/-- For a connected finite graph with at least two vertices, $t(a_m) = 0$. -/
theorem thinness_allEdges_eq_zero_of_connected {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (hconn : G.Connected) (hn : 2 ≤ Nat.card V(G)) :
    thinness G (allEdges G) = 0 :=
  thinness_allEdges_eq_zero_of_no_isolated G (exists_inc_of_connected_of_two_le_card hconn hn)

private lemma graphChar_allEdges_eq_signature_of_iso_ofSimpleGraph (p : ℕ) [Fact p.Prime]
    {α β V : Type*} [Finite V] (G : Graph α β) [Finite E(G)] {S : SimpleGraph V}
    (Φ : G.Iso (Graph.ofSimpleGraph S)) (hS : ∀ v : V, ∃ w : V, S.Adj v w) :
    graphChar p G (allEdges G) = signature p G (allEdges G) ∧
      edgeInducedSubgraph G (allEdges G) = G := by
  have : (Graph.ofSimpleGraph S).Loopless := loopless_ofSimpleGraph S
  have : G.Loopless := loopless_of_iso Φ
  have : Finite V(G) := Finite.of_equiv _ Φ.vertexEquiv.symm
  have hnoiso : ∀ x ∈ V(G), ∃ e, G.Inc e x := exists_inc_of_iso_ofSimpleGraph Φ hS
  have hsub := edgeInducedSubgraph_allEdges_eq_self_of_no_isolated G hnoiso
  have hthin := thinness_allEdges_eq_zero_of_no_isolated G hnoiso
  refine ⟨?_, hsub⟩
  rw [graphChar_eq_signature_add_thinness, hthin, Nat.cast_zero, add_zero]

/-- **Corollary 7.3 (i) (repaired)**: If $\Gamma \simeq L_k$ ($k \ge 1$), then
$\chi_\rho(a_m) = |E(\Gamma)| - 3$ in $\overline{\mathbb{F}}_p$. -/
theorem graphChar_allEdges_of_iso_pathGraph (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β)
    [Finite E(G)] {k : ℕ} (hk : 1 ≤ k)
    (Φ : G.Iso (Graph.ofSimpleGraph (SimpleGraph.pathGraph (k + 1)))) :
    graphChar p G (allEdges G) = (Nat.card E(G) : AlgBar p) - 3 := by
  have ⟨hchar, hsub⟩ := graphChar_allEdges_eq_signature_of_iso_ofSimpleGraph p G Φ fun v ↦ by
    by_cases hv : v.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [SimpleGraph.pathGraph_adj]
      left; dsimp only; omega
    · refine ⟨⟨v.val - 1, by omega⟩, ?_⟩
      rw [SimpleGraph.pathGraph_adj]
      right; dsimp only; omega
  have Φ' : (edgeInducedSubgraph G (allEdges G)).Iso
      (Graph.ofSimpleGraph (SimpleGraph.pathGraph (k + 1))) := by
    rw [hsub]; exact Φ
  rw [hchar, signature_of_iso_pathGraph_card p hk Φ', edgeSupport_allEdges_card]

/-- **Corollary 7.3 (ii)**: If $\Gamma \simeq C_k$ ($k \ge 3$), then
$\chi_\rho(a_m) = |E(\Gamma)|$ in $\overline{\mathbb{F}}_p$. -/
theorem graphChar_allEdges_of_iso_cycleGraph (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β)
    [Finite E(G)] {k : ℕ} (hk : 3 ≤ k)
    (Φ : G.Iso (Graph.ofSimpleGraph (SimpleGraph.cycleGraph k))) :
    graphChar p G (allEdges G) = (Nat.card E(G) : AlgBar p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have ⟨hchar, hsub⟩ := graphChar_allEdges_eq_signature_of_iso_ofSimpleGraph p G Φ fun v ↦ by
    refine ⟨v + 1, ?_⟩
    rw [SimpleGraph.cycleGraph_adj]
    right
    abel
  have Φ' : (edgeInducedSubgraph G (allEdges G)).Iso
      (Graph.ofSimpleGraph (SimpleGraph.cycleGraph (m + 3))) := by
    rw [hsub]; exact Φ
  rw [hchar, signature_of_iso_cycleGraph_card p (by omega) Φ', edgeSupport_allEdges_card]

/-- **Corollary 7.3 (iii) (repaired)**: If $\Gamma \simeq K_k$ ($k \ge 2$), then
$\chi_\rho(a_m) = (-1)^{k - 1} k$ in $\overline{\mathbb{F}}_p$. -/
theorem graphChar_allEdges_of_iso_completeGraph (p : ℕ) [Fact p.Prime] {α β : Type*}
    (G : Graph α β) [Finite E(G)] {k : ℕ} (hk : 2 ≤ k)
    (Φ : G.Iso (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin k)))) :
    graphChar p G (allEdges G) = (-1 : AlgBar p) ^ (k - 1) * (k : AlgBar p) := by
  have ⟨hchar, hsub⟩ := graphChar_allEdges_eq_signature_of_iso_ofSimpleGraph p G Φ fun v ↦ by
    by_cases hv : v.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj]
      intro h
      have hval := congrArg Fin.val h
      dsimp only at hval
      omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj]
      intro h
      have hval := congrArg Fin.val h
      dsimp only at hval
      omega
  have Φ' : (edgeInducedSubgraph G (allEdges G)).Iso
      (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin k))) := by
    rw [hsub]; exact Φ
  rw [hchar, signature_of_iso_completeGraph p Φ']

end Corollary73

/-! ### Proposition 7.4: Matchings, Eulerian graphs, and edge covers -/

section Proposition74

/-- **Proposition 7.4 (i)**: For a loopless finite graph and prime
$p > |V(\Gamma)| + 2|E(\Gamma)|$, $s_\rho(a) = -2|\sigma(a)|$ in $\overline{\mathbb{F}}_p$ if and
only if $\sigma(a)$ is a matching of $\Gamma$. -/
theorem signature_eq_neg_two_mul_card_iff_isMatching (p : ℕ) [Fact p.Prime] {α β : Type*}
    (G : Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hp : Nat.card V(G) + 2 * Nat.card E(G) < p) (a : EdgeGroup E(G)) :
    signature p G a = -(2 * ((edgeSupport a).card : AlgBar p)) ↔
      G.IsMatching (edgeSupport a : Set E(G)) := by
  classical
  set H := edgeInducedSubgraph G a
  have hHdef : H = G.matchingSubgraph (edgeSupport a : Set E(G)) := edgeInducedSubgraph_def G a
  have hle : H ≤ G := edgeInducedSubgraph_le G a
  have hHloop : H.Loopless := Graph.Loopless.anti hle
  have hfinVH : Finite V(H) := Set.Finite.subset (Set.toFinite V(G)) hle.vertexSet_mono
  have hfinEH : Finite E(H) := Set.Finite.subset (Set.toFinite E(G)) hle.edgeSet_mono
  let : Fintype V(H) := Fintype.ofFinite V(H)
  let : Fintype E(H) := Fintype.ofFinite E(H)
  have hcardEH : E(H).ncard = (edgeSupport a).card := by
    rw [← Nat.card_coe_set_eq]
    exact natCard_edgeSet_edgeInducedSubgraph G a
  have hhand : ∑ x : V(H), H.degree x.1 = 2 * (edgeSupport a).card := by
    rw [Graph.sum_degree_eq_two_mul_ncard_edgeSet, hcardEH]
  have hdeg_pos : ∀ x : V(H), 1 ≤ H.degree x.1 := by
    intro x
    have hex : ∃ e, H.Inc e x.1 := by
      have hx' : x.1 ∈ V(G.matchingSubgraph (edgeSupport a : Set E(G))) := hHdef ▸ x.2
      obtain ⟨e, he⟩ := Graph.matchingSubgraph_exists_inc hx'
      exact ⟨e, by rwa [← hHdef] at he⟩
    have hfinInc : (H.incidenceSet x.1).Finite :=
      Set.Finite.subset (Set.toFinite E(H)) (fun e he ↦ he.edge_mem)
    have hne : H.degree x.1 ≠ 0 := by
      intro h0
      have hemp := (Graph.degree_eq_zero_iff hfinInc).mp h0
      obtain ⟨e, he⟩ := hex
      have : e ∈ H.incidenceSet x.1 := he
      rw [hemp] at this
      exact this
    omega
  constructor
  · intro hsig
    set S := (Finset.univ.filter (fun x : V(H) ↦ Even (H.degree x.1))).card
    set T := (Finset.univ.filter (fun x : V(H) ↦ Odd (H.degree x.1))).card
    have hST : S + T = Fintype.card V(H) := card_even_add_card_odd (fun x : V(H) ↦ H.degree x.1)
    have hsig_eq : signature p G a = (S : AlgBar p) - (T : AlgBar p) := by
      rw [signature_def]
      exact finsum_neg_one_pow_degree_eq_sub p (fun x : V(H) ↦ H.degree x.1)
    have hT_cast : (T : AlgBar p) = ((S + 2 * (edgeSupport a).card : ℕ) : AlgBar p) := by
      rw [hsig_eq] at hsig
      push_cast
      linear_combination -hsig
    have hmod : T ≡ S + 2 * (edgeSupport a).card [MOD p] :=
      natCast_eq_iff_modEq_algBar.mp hT_cast
    have hVH_le : Fintype.card V(H) ≤ Nat.card V(G) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Set.ncard_le_ncard hle.vertexSet_mono (Set.toFinite V(G))
    have ha_le : (edgeSupport a).card ≤ Nat.card E(G) := by
      rw [← hcardEH, Nat.card_coe_set_eq]
      exact Set.ncard_le_ncard hle.edgeSet_mono (Set.toFinite E(G))
    have hT_lt : T < p := by omega
    have hRHS_lt : S + 2 * (edgeSupport a).card < p := by omega
    have hTeq : T = S + 2 * (edgeSupport a).card := by
      have h1 := hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt hT_lt, Nat.mod_eq_of_lt hRHS_lt] at h1
      exact h1
    have hle_two : Fintype.card V(H) ≤ 2 * (edgeSupport a).card := by
      calc Fintype.card V(H) = ∑ _x : V(H), 1 := by simp
        _ ≤ ∑ x : V(H), H.degree x.1 := Finset.sum_le_sum fun x _ ↦ hdeg_pos x
        _ = 2 * (edgeSupport a).card := hhand
    have hS0 : S = 0 := by omega
    have hVH_eq : Fintype.card V(H) = 2 * (edgeSupport a).card := by omega
    have hsum_eq : ∑ x : V(H), H.degree x.1 = ∑ _x : V(H), 1 := by
      rw [hhand, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hVH_eq]
    have hdeg1 : ∀ x : V(H), H.degree x.1 = 1 := fun x ↦ by
      have hall := (Finset.sum_eq_sum_iff_of_le (fun y _ ↦ hdeg_pos y)).mp hsum_eq.symm
      exact (hall x (Finset.mem_univ x)).symm
    rw [Graph.isMatching_iff_matchingSubgraph, ← hHdef]
    refine ⟨hHloop, fun x hx ↦ ?_⟩
    have hloop : H.loopSet x = ∅ := by
      ext e; simp
    have hncard : (H.incidenceSet x).ncard = 1 := by
      have h1 := hdeg1 ⟨x, hx⟩
      rw [Graph.degree_eq_ncard_add_ncard_of_finite, hloop, Set.ncard_empty, add_zero] at h1
      exact h1
    obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hncard
    refine ⟨e, ?_, fun e' he' ↦ ?_⟩
    · have : e ∈ H.incidenceSet x := by rw [he]; exact Set.mem_singleton e
      exact this
    · have : e' ∈ H.incidenceSet x := he'
      rw [he] at this
      exact Set.mem_singleton_iff.mp this
  · intro hM
    have hdeg1 : ∀ x : V(H), H.degree x.1 = 1 := by
      intro x
      have hloop : H.loopSet x.1 = ∅ := by
        ext e; simp
      rw [Graph.degree_eq_ncard_add_ncard_of_finite, hloop, Set.ncard_empty, add_zero]
      have hx' : x.1 ∈ V(G.matchingSubgraph (edgeSupport a : Set E(G))) := hHdef ▸ x.2
      obtain ⟨e, he, huniq⟩ := hM.matchingSubgraph_existsUnique_inc hx'
      rw [← hHdef] at he huniq
      have hsing : H.incidenceSet x.1 = {e} := by
        ext e'
        exact ⟨fun h' ↦ Set.mem_singleton_iff.mpr (huniq e' h'),
          fun h' ↦ Set.mem_singleton_iff.mp h' ▸ he⟩
      rw [hsing, Set.ncard_singleton]
    have hVH_eq : Fintype.card V(H) = 2 * (edgeSupport a).card := by
      calc Fintype.card V(H) = ∑ _x : V(H), 1 := by simp
        _ = ∑ x : V(H), H.degree x.1 := Finset.sum_congr rfl fun x _ ↦ (hdeg1 x).symm
        _ = 2 * (edgeSupport a).card := hhand
    rw [signature_def, finsum_eq_sum_of_fintype]
    have hterm : ∀ x : V(H), (-1 : AlgBar p) ^ H.degree x.1 = -1 := fun x ↦ by
      rw [hdeg1 x, pow_one]
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_neg_one, hVH_eq]
    push_cast
    ring

/-- The character at $a_m$ evaluates to $\sum_{x \in V(\Gamma)} (-1)^{\deg_\Gamma(x)}$. -/
theorem graphChar_allEdges_eq_finsum_degree (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β)
    [G.Loopless] [Finite V(G)] [Finite E(G)] :
    graphChar p G (allEdges G) = ∑ᶠ x : V(G), (-1 : AlgBar p) ^ G.degree x.1 := by
  rw [graphChar_eq_finsum_degree]
  congr 1
  ext x
  have hdeg : (edgeInducedSubgraph G (allEdges G)).degree x.1 = G.degree x.1 := by
    classical
    rw [degree_edgeInducedSubgraph]
    have hinter :
        edgeSupport (allEdges G) ∩ edgeSupport (gamma G x) = edgeSupport (gamma G x) := by
      ext e; simp
    rw [hinter, card_edgeSupport_gamma]
  rw [hdeg]

/-- **Proposition 7.4 (ii) (degree-parity form)**: For a loopless finite graph and prime
$p > |V(\Gamma)|$, $\chi_\rho(a_m) = \overline{|V(\Gamma)|}$ iff every vertex of $\Gamma$ has
even degree. -/
theorem graphChar_allEdges_eq_card_iff_forall_even_degree (p : ℕ) [Fact p.Prime] {α β : Type*}
    (G : Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)] (hpn : Nat.card V(G) < p) :
    graphChar p G (allEdges G) = (Nat.card V(G) : AlgBar p) ↔
      ∀ x : V(G), Even (G.degree x.1) := by
  classical
  let : Fintype V(G) := Fintype.ofFinite V(G)
  set S := (Finset.univ.filter (fun x : V(G) ↦ Even (G.degree x.1))).card
  set T := (Finset.univ.filter (fun x : V(G) ↦ Odd (G.degree x.1))).card
  have hST : S + T = Nat.card V(G) := by
    rw [Nat.card_eq_fintype_card]
    exact card_even_add_card_odd (fun x : V(G) ↦ G.degree x.1)
  have hchar : graphChar p G (allEdges G) = (S : AlgBar p) - (T : AlgBar p) := by
    rw [graphChar_allEdges_eq_finsum_degree]
    exact finsum_neg_one_pow_degree_eq_sub p (fun x : V(G) ↦ G.degree x.1)
  have hall_iff : (∀ x : V(G), Even (G.degree x.1)) ↔ T = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp [Nat.not_odd_iff_even]
  rw [hall_iff, hchar, ← hST, Nat.cast_add]
  by_cases hp2 : p = 2
  · have hcard_le : Nat.card V(G) ≤ 1 := by omega
    have hsub : Subsingleton V(G) := Finite.card_le_one_iff_subsingleton.mp hcard_le
    have hdeg0 : ∀ x : V(G), G.degree x.1 = 0 := by
      intro x
      have hfinInc : (G.incidenceSet x.1).Finite :=
        Set.Finite.subset (Set.toFinite E(G)) (fun e he ↦ he.edge_mem)
      rw [Graph.degree_eq_zero_iff hfinInc]
      ext e
      simp only [Graph.mem_incidenceSet, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, hlink⟩
      have hxy : (⟨y, hlink.right_mem⟩ : V(G)) = x := Subsingleton.elim _ _
      have hyx : y = x.1 := congrArg Subtype.val hxy
      exact G.not_isLoopAt e x.1 (hyx ▸ hlink)
    have hT0 : T = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _
      rw [hdeg0 x]
      exact Nat.not_odd_zero
    simp [hT0]
  · constructor
    · intro h
      have h2T : (2 : AlgBar p) * (T : AlgBar p) = 0 := by
        linear_combination -h
      have hTcast : (T : AlgBar p) = ((0 : ℕ) : AlgBar p) := by
        rw [Nat.cast_zero]
        exact (mul_eq_zero.mp h2T).resolve_left (two_ne_zero_algBar hp2)
      have hmod : T ≡ 0 [MOD p] := natCast_eq_iff_modEq_algBar.mp hTcast
      have hTlt : T < p := by omega
      have hp0 : 0 < p := (Fact.out : p.Prime).pos
      rw [Nat.ModEq, Nat.mod_eq_of_lt hTlt, Nat.mod_eq_of_lt hp0] at hmod
      exact hmod
    · intro hT0
      simp [hT0]

/-- **Proposition 7.4 (ii) (Eulerian characterization)**: For a simple connected finite graph and
prime $p > |V(\Gamma)|$, $\chi_\rho(a_m) = \overline{|V(\Gamma)|}$ if and only if the underlying
simple graph of $\Gamma$ admits a closed Eulerian trail. -/
theorem graphChar_allEdges_eq_card_iff_exists_closed_isEulerian (p : ℕ) [Fact p.Prime]
    {α β : Type*} [DecidableEq α] (G : Graph α β) [G.Simple] [Finite V(G)] [Finite E(G)]
    (hconn : G.Connected) (hpn : Nat.card V(G) < p) :
    graphChar p G (allEdges G) = (Nat.card V(G) : AlgBar p) ↔
      ∃ (u : V(G)) (w : G.toSimpleGraph.Walk u u), w.IsEulerian := by
  classical
  let : Fintype V(G) := Fintype.ofFinite V(G)
  rw [graphChar_allEdges_eq_card_iff_forall_even_degree p G hpn,
    SimpleGraph.exists_vertex_closed_isEulerian_iff]
  have hne : Nonempty V(G) := hconn.nonempty.to_subtype
  have hact : G.toSimpleGraph.IsActiveConnected :=
    (Graph.connected_iff_toSimpleGraph_connected.mp hconn).isActiveConnected
  have hdeg : ∀ x : V(G), G.toSimpleGraph.degree x = G.degree x.1 :=
    fun x ↦ degree_toSimpleGraph_eq G x
  exact ⟨fun h ↦ ⟨hne, hact, fun w ↦ by rw [hdeg]; exact h w⟩,
    fun ⟨_, _, h⟩ w ↦ by rw [← hdeg]; exact h w⟩

/-- **Proposition 7.4 (iii) (vertex-set form)**: For a loopless finite graph and prime
$p > |V(\Gamma)|$, $\chi_\rho(a) = s_\rho(a)$ iff $V(\Gamma(a)) = V(\Gamma)$. -/
theorem graphChar_eq_signature_iff_vertexSet_eq (p : ℕ) [Fact p.Prime] {α β : Type*}
    (G : Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hpn : Nat.card V(G) < p) (a : EdgeGroup E(G)) :
    graphChar p G a = signature p G a ↔ V(edgeInducedSubgraph G a) = V(G) := by
  rw [graphChar_eq_signature_add_thinness, add_eq_left]
  have hcast : (thinness G a : AlgBar p) = 0 ↔ thinness G a = 0 := by
    constructor
    · intro h
      have h0 : (thinness G a : AlgBar p) = ((0 : ℕ) : AlgBar p) := by simpa using h
      have hmod : thinness G a ≡ 0 [MOD p] := natCast_eq_iff_modEq_algBar.mp h0
      have htle : thinness G a ≤ Nat.card V(G) := by
        rw [thinness_def, Nat.card_coe_set_eq]
        exact Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite V(G))
      have htlt : thinness G a < p := by omega
      have hp0 : 0 < p := (Fact.out : p.Prime).pos
      rw [Nat.ModEq, Nat.mod_eq_of_lt htlt, Nat.mod_eq_of_lt hp0] at hmod
      exact hmod
    · intro h
      rw [h, Nat.cast_zero]
  rw [hcast, thinness_def, Set.ncard_eq_zero (Set.Finite.sdiff (Set.toFinite V(G))),
    Set.sdiff_eq_empty]
  exact ⟨fun h ↦ Set.Subset.antisymm (edgeInducedSubgraph_le G a).vertexSet_mono h,
    fun h ↦ h ▸ Set.Subset.rfl⟩

/-- **Proposition 7.4 (iii) (edge-cover form)**: For a loopless finite graph and prime
$p > |V(\Gamma)|$, $\chi_\rho(a) = s_\rho(a)$ iff every vertex of $\Gamma$ is incident to at least
one edge in $\sigma(a)$. -/
theorem graphChar_eq_signature_iff_isEdgeCover (p : ℕ) [Fact p.Prime] {α β : Type*}
    (G : Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hpn : Nat.card V(G) < p) (a : EdgeGroup E(G)) :
    graphChar p G a = signature p G a ↔ ∀ x : V(G), ∃ e ∈ edgeSupport a, G.Inc e.1 x.1 := by
  rw [graphChar_eq_signature_iff_vertexSet_eq p G hpn a, vertexSet_edgeInducedSubgraph]
  constructor
  · intro h x
    have hx : x.1 ∈ {y : α | ∃ e ∈ edgeSupport a, G.Inc e.1 y} := by
      rw [h]
      exact x.2
    exact hx
  · intro h
    ext x
    constructor
    · rintro ⟨e, _, hinc⟩
      exact hinc.vertex_mem
    · intro hx
      exact h ⟨x, hx⟩

end Proposition74

end Papers.arxiv_2607_15287
