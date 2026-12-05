module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxuan Luo, Tingzeng Wu, Hong-Jian Lai,
   "On the Greedoid Tutte Polynomial for simple rooted graphs", arXiv:2608.20843,
   https://arxiv.org/abs/2608.20843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20843.RootBranches
public import Papers.arxiv_2608_20843.Expansion

import TauCeti.Combinatorics.Graph.Simple

/-!
# Nonvanishing at $x = 0$ and the Root-Leaf $x$-Order Theorem for Simple Rooted Graphs

This module proves under standard Lean axioms the nonvanishing characterization at $x = 0$ on
connected simple rooted graphs with connected root-deleted subgraphs and the main root-leaf
$x$-order theorem for arbitrary finite simple rooted graphs in `arXiv:2608.20843`:

1. **Expansion summands $\Phi_U(y)$ and degree formula $D(U)$**: for $U \in \mathcal{A}(G)$, the
   univariate summand polynomial
   $\Phi_U(y) = (-1)^{s - |U|} y^{|E(H[V(H) \setminus U])|} T(J_U; 1, y)$
   (`RootedGraph.expansionTerm`), the degree identity
   $D(U) = m - |\delta_H(U)| - (|U| - a_G(U))$ (`RootedGraph.natDegree_expansionTerm_add`,
   `RootedGraph.natDegree_expansionTerm`), the leading coefficient $(-1)^{s - |U|}$
   (`RootedGraph.coeff_natDegree_expansionTerm`), and the empty, nonempty proper, and full-subset
   degree regimes.
2. **Three root-degree and parity regimes and nonvanishing at $x = 0$**:
   - when $d_G(r) < s$, $[y^m] T(\Gamma(G); 0, y) = (-1)^s \ne 0$;
   - when $d_G(r) = s$ and $s$ is even, $[y^m] T(\Gamma(G); 0, y) = 2 \ne 0$;
   - when $d_G(r) = s$ and $s$ is odd ($s \ge 3$), every edge of $G$ lies in a triangle with $r$,
     so $G$ is bridgeless, unit-cut nonempty proper subsets cancel in pairs under complementation
     $U \mapsto V(H) \setminus U$, and $[y^{m - 1}] T(\Gamma(G); 0, y) = s \ne 0$;
   yielding $T(\Gamma(G); 0, y) = 0 \iff G \cong K_2$
   (`RootedGraph.evalXZero_greedoidTuttePoly_eq_zero_iff_isIsoK2`) and
   $G \not\cong K_2 \iff x \nmid T(\Gamma(G); x, y)$
   (`RootedGraph.not_isIsoK2_iff_not_X_zero_dvd_greedoidTuttePoly`).
3. **Main $x$-order theorem for simple rooted graphs**: for every finite simple rooted graph $G$,
   $\mathrm{ord}_x T(\Gamma(G); x, y) = \ell_r(G)$
   (`RootedGraph.ordX_greedoidTuttePoly_eq_rootLeafCount`,
   `RootedGraph.rootLeafOrderIdentity_of_simple`), together with the direct `SimpleGraph`
   specialization (`ordX_greedoidTuttePoly_ofSimpleGraph`) and concrete intended-domain
   non-vacuity benchmarks (`mixedBranchRootedGraph`, `k4RootedGraph`).

## Main declarations

* `Papers.arxiv_2608_20843.RootedGraph.expansionTerm`,
  `Papers.arxiv_2608_20843.RootedGraph.evalXZero_greedoidTuttePoly_eq_sum_expansionTerm`,
  `Papers.arxiv_2608_20843.RootedGraph.natDegree_expansionTerm_add`,
  `Papers.arxiv_2608_20843.RootedGraph.natDegree_expansionTerm`,
  `Papers.arxiv_2608_20843.RootedGraph.coeff_natDegree_expansionTerm`: summands $\Phi_U(y)$,
  degree formula $D(U)$, and leading coefficients.
* `RootedGraph.coeff_evalXZero_greedoidTuttePoly_of_degree_root_lt`,
  `RootedGraph.coeff_evalXZero_greedoidTuttePoly_of_degree_root_eq_even`,
  `RootedGraph.forall_not_isBridge_of_degree_root_eq`,
  `RootedGraph.coeff_sub_one_evalXZero_greedoidTuttePoly_of_degree_root_eq_odd`:
  the three degree/parity coefficient evaluations.
* `RootedGraph.evalXZero_greedoidTuttePoly_eq_zero_iff_isIsoK2`,
  `RootedGraph.evalXZero_greedoidTuttePoly_eq_zero_iff_isIsoK2_of_preconnected`,
  `RootedGraph.not_isIsoK2_iff_not_X_zero_dvd_greedoidTuttePoly`,
  `RootedGraph.ordX_greedoidTuttePoly_eq_zero_of_not_isIsoK2`:
  characterization of $T(\Gamma(G); 0, y) = 0$ and $x \nmid T(\Gamma(G); x, y)$ by $G \cong K_2$.
* `Papers.arxiv_2608_20843.RootedGraph.ordX_greedoidTuttePoly_eq_rootLeafCount`,
  `Papers.arxiv_2608_20843.RootedGraph.rootLeafOrderIdentity_of_simple`,
  `Papers.arxiv_2608_20843.ordX_greedoidTuttePoly_ofSimpleGraph`: main theorem
  $\mathrm{ord}_x T(\Gamma(G); x, y) = \ell_r(G)$ for simple rooted graphs.
* `Papers.arxiv_2608_20843.mixedBranchRootedGraph_benchmark`,
  `Papers.arxiv_2608_20843.k4RootedGraph_benchmark`: intended-domain non-vacuity benchmarks.

## Source correspondence

Source file:
`On_the_Greedoid_Tutte_polynomial_for_simple_rooted_graphs.tex`:

* , , and  (lines 753–827):
  `RootedGraph.expansionTerm`, `RootedGraph.expansionTerm_def`,
  `RootedGraph.evalXZero_greedoidTuttePoly_eq_sum_expansionTerm`,
  `RootedGraph.natDegree_expansionTerm_add`, `RootedGraph.natDegree_expansionTerm`,
  `RootedGraph.coeff_natDegree_expansionTerm`, `RootedGraph.expansionTerm_empty`,
  `RootedGraph.coeff_expansionTerm_empty`, `RootedGraph.expansionTerm_deleteRootFinset`,
  `RootedGraph.natDegree_expansionTerm_proper_le`,
  `RootedGraph.coeff_expansionTerm_proper_eq_zero`,
  `RootedGraph.natDegree_expansionTerm_deleteRootFinset`,
  `RootedGraph.coeff_evalXZero_greedoidTuttePoly_of_degree_root_lt`,
  `RootedGraph.coeff_evalXZero_greedoidTuttePoly_of_degree_root_eq_even`,
  `RootedGraph.exists_triangle_with_root_of_degree_root_eq`,
  `RootedGraph.forall_not_isBridge_of_degree_root_eq`,
  `RootedGraph.deleteRootFinset_sdiff_ne_self_of_odd`,
  `RootedGraph.coeff_sub_one_evalXZero_greedoidTuttePoly_of_degree_root_eq_odd`,
  `RootedGraph.evalXZero_greedoidTuttePoly_eq_zero_iff_isIsoK2_of_preconnected`,
  `RootedGraph.evalXZero_greedoidTuttePoly_eq_zero_iff_isIsoK2`,
  `RootedGraph.not_isIsoK2_iff_not_X_zero_dvd_greedoidTuttePoly_of_preconnected`,
  `RootedGraph.not_isIsoK2_iff_not_X_zero_dvd_greedoidTuttePoly`,
  `RootedGraph.ordX_greedoidTuttePoly_eq_zero_of_not_isIsoK2`.
*  (lines 386–393 and proof lines 829–860):
  `RootedGraph.two_le_ncard_vertexSet_of_ne_singleton_root`,
  `RootedGraph.ordX_greedoidTuttePoly_eq_rootLeafCount`,
  `RootedGraph.rootLeafOrderIdentity_of_simple`,
  `ordX_greedoidTuttePoly_ofSimpleGraph`.

## Formalization Notes

None.
-/

public section

open Set Function
open scoped BigOperators Graph Sym2

namespace Papers.arxiv_2608_20843

/-! ### Part 1: Private Polynomial and Parity Helpers -/

section PrivateHelpers

private theorem neg_one_pow_poly_eq_C (a : ℕ) :
    (-1 : Polynomial ℤ) ^ a = Polynomial.C ((-1 : ℤ) ^ a) := by
  rw [← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow]

private theorem coeff_X_pow_mul_aux :
    ∀ (q : ℕ) (P : Polynomial ℤ) (j : ℕ),
      (Polynomial.X ^ q * P).coeff j = if q ≤ j then P.coeff (j - q) else 0
  | 0, P, j => by simp
  | q + 1, P, 0 => by
    rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero]
    simp
  | q + 1, P, j + 1 => by
    rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul, coeff_X_pow_mul_aux q P j]
    simp

private theorem coeff_neg_one_pow_mul_X_pow_mul (a q : ℕ) (P : Polynomial ℤ) (j : ℕ) :
    ((-1 : Polynomial ℤ) ^ a * Polynomial.X ^ q * P).coeff j =
      if q ≤ j then (-1 : ℤ) ^ a * P.coeff (j - q) else 0 := by
  rw [neg_one_pow_poly_eq_C, mul_assoc, Polynomial.coeff_C_mul, coeff_X_pow_mul_aux]
  split_ifs <;> ring

private theorem edgeSet_induce_empty {α β : Type*} (H : Graph α β) :
    E(H.induce (∅ : Set α)) = ∅ := by
  ext e
  simp only [mem_empty_iff_false, iff_false]
  intro he
  obtain ⟨x, _, hxy⟩ := (H.induce (∅ : Set α)).exists_isLink_of_mem_edgeSet he
  rw [Graph.induce_isLink] at hxy
  exact hxy.2.1

private theorem neg_one_pow_eq_one_or_neg_one : ∀ k : ℕ, (-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1
  | 0 => Or.inl rfl
  | k + 1 => by
    rcases neg_one_pow_eq_one_or_neg_one k with hk | hk <;> rw [pow_succ, hk] <;> omega

private theorem neg_one_pow_sub_add_of_odd {s k : ℕ} (hs : Odd s) (hk : k ≤ s) :
    (-1 : ℤ) ^ (s - k) + (-1 : ℤ) ^ k = 0 := by
  have hprod : (-1 : ℤ) ^ (s - k) * (-1 : ℤ) ^ k = -1 := by
    rw [← pow_add, Nat.sub_add_cancel hk, hs.neg_one_pow]
  rcases neg_one_pow_eq_one_or_neg_one k with hk1 | hk1 <;> rw [hk1] at hprod ⊢ <;> omega

private theorem ncard_vertexSet_le_ncard_edgeSet_add_one_of_connected {α β : Type*}
    {H : Graph α β} [Finite V(H)] [Finite E(H)] (hconn : H.Connected) :
    V(H).ncard ≤ E(H).ncard + 1 := by
  have hle := H.ncard_vertexSet_le_ncard_edgeSet_add_componentCount
  rw [Graph.componentCount_eq_one_iff.mpr hconn] at hle
  exact hle

private theorem not_isBridge_of_triangle {α β : Type*} {H : Graph α β} {e : β}
    {u v w : α} (huw : u ≠ w) (hvw : v ≠ w) (huv : H.IsLink e u v) (hadj₁ : H.Adj u w)
    (hadj₂ : H.Adj w v) : ¬ H.IsBridge e := by
  intro hbr
  obtain ⟨e₁, he₁⟩ := hadj₁
  obtain ⟨e₂, he₂⟩ := hadj₂
  have he₁_ne : e₁ ≠ e := by
    intro hEq
    subst hEq
    rcases he₁.inc_right.eq_or_eq_of_isLink huv with rfl | rfl
    · exact huw rfl
    · exact hvw rfl
  have he₂_ne : e₂ ≠ e := by
    intro hEq
    subst hEq
    rcases he₂.inc_left.eq_or_eq_of_isLink huv with rfl | rfl
    · exact huw rfl
    · exact hvw rfl
  have hlink₁ : (H.deleteEdges {e}).IsLink e₁ u w := by
    rw [Graph.deleteEdges_isLink, mem_singleton_iff]
    exact ⟨he₁, he₁_ne⟩
  have hlink₂ : (H.deleteEdges {e}).IsLink e₂ w v := by
    rw [Graph.deleteEdges_isLink, mem_singleton_iff]
    exact ⟨he₂, he₂_ne⟩
  exact hbr.not_reachable_deleteEdges huv (hlink₁.reachable.trans hlink₂.reachable)

end PrivateHelpers

namespace RootedGraph

/-! ### Part 2: Expansion Summands $\Phi_U(y)$, Degree Formula $D(U)$, and Subset Regimes -/

section ExpansionSummands

variable {α β : Type*}

/-- For a vertex subset `U : Finset α` of a rooted multigraph `G`, `G.expansionTerm U` is the
summand polynomial
$\Phi_U(y) = (-1)^{|V(G - r)| - |U|} y^{|E((G - r)[V(G - r) \setminus U])|}
  T(G[\{r\} \cup U]; 1, y)$
in the $x = 0$ expansion of $T(\Gamma(G); x, y)$. -/
noncomputable def expansionTerm (G : RootedGraph α β) (U : Finset α) : Polynomial ℤ :=
  (-1 : Polynomial ℤ) ^ (V(G.deleteRoot).ncard - U.card) *
    Polynomial.X ^ E(G.deleteRoot.induce (V(G.deleteRoot) \ (U : Set α))).ncard *
    evalXOne (graphTuttePoly (G.inducedWithRoot (U : Set α)))

/-- Unfolding characterization of `RootedGraph.expansionTerm`. -/
theorem expansionTerm_def (G : RootedGraph α β) (U : Finset α) :
    G.expansionTerm U =
      (-1 : Polynomial ℤ) ^ (V(G.deleteRoot).ncard - U.card) *
        Polynomial.X ^ E(G.deleteRoot.induce (V(G.deleteRoot) \ (U : Set α))).ncard *
        evalXOne (graphTuttePoly (G.inducedWithRoot (U : Set α))) := by
  rw [expansionTerm]

/-- Expansion of $T(\Gamma(G); 0, y)$ as $\sum_{U \in \mathcal{A}(G)} \Phi_U(y)$ on a connected
simple finite rooted graph `G`. -/
theorem evalXZero_greedoidTuttePoly_eq_sum_expansionTerm (G : RootedGraph α β)
    [Finite V(G.graph)] [G.graph.Simple] (hconn : G.graph.Connected) :
    evalXZero G.greedoidTuttePoly =
      ∑ U ∈ G.rootConnectedFinsets, G.expansionTerm U := by
  rw [G.evalXZero_greedoidTuttePoly_eq_sum_rootConnectedFinsets hconn]
  exact Finset.sum_congr rfl fun U _ ↦ (G.expansionTerm_def U).symm

private theorem natDegree_and_coeff_expansionTerm_raw (G : RootedGraph α β)
    [Finite V(G.graph)] [G.graph.Simple] {U : Finset α} (hU : U ∈ G.rootConnectedFinsets) :
    (G.expansionTerm U).natDegree =
        E(G.deleteRoot.induce (V(G.deleteRoot) \ (U : Set α))).ncard +
          (E(G.inducedWithRoot (U : Set α)).ncard + 1 -
            V(G.inducedWithRoot (U : Set α)).ncard) ∧
      (G.expansionTerm U).coeff (G.expansionTerm U).natDegree =
        (-1 : ℤ) ^ (V(G.deleteRoot).ncard - U.card) := by
  have hU_rc : G.IsRootConnectedSet (U : Set α) := (G.mem_rootConnectedFinsets_iff U).mp hU
  let J := G.inducedWithRoot (U : Set α)
  let q := E(G.deleteRoot.induce (V(G.deleteRoot) \ (U : Set α))).ncard
  let d := E(J).ncard + 1 - V(J).ncard
  let a := V(G.deleteRoot).ncard - U.card
  have hdegP : (evalXOne (graphTuttePoly J)).natDegree = d :=
    natDegree_evalXOne_graphTuttePoly J hU_rc.connected
  have htopP : (evalXOne (graphTuttePoly J)).coeff d = 1 :=
    coeff_top_evalXOne_graphTuttePoly J hU_rc.connected
  have hcoeff_qd : (G.expansionTerm U).coeff (q + d) = (-1 : ℤ) ^ a := by
    rw [G.expansionTerm_def, coeff_neg_one_pow_mul_X_pow_mul]
    change (if q ≤ q + d then (-1 : ℤ) ^ a * (evalXOne (graphTuttePoly J)).coeff (q + d - q)
      else 0) = (-1 : ℤ) ^ a
    simp [htopP]
  have hcoeff_ne : (G.expansionTerm U).coeff (q + d) ≠ 0 := by
    rw [hcoeff_qd]
    exact pow_ne_zero a (by decide)
  have hdeg_eq : (G.expansionTerm U).natDegree = q + d := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [G.expansionTerm_def, coeff_neg_one_pow_mul_X_pow_mul]
    have hqj : q ≤ j := by omega
    have hgt : (evalXOne (graphTuttePoly J)).natDegree < j - q := by
      rw [hdegP]; omega
    change (if q ≤ j then (-1 : ℤ) ^ a * (evalXOne (graphTuttePoly J)).coeff (j - q)
      else 0) = 0
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hqj).elim,
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
  exact ⟨hdeg_eq, hdeg_eq ▸ hcoeff_qd⟩

/-- Additive degree identity for $\Phi_U(y)$ when $U \in \mathcal{A}(G)$:
$\deg_y \Phi_U(y) + |\delta_H(U)| + (|U| - a_G(U)) = |E(H)|$. -/
theorem natDegree_expansionTerm_add (G : RootedGraph α β) [Finite V(G.graph)] [G.graph.Simple]
    {U : Finset α} (hU : U ∈ G.rootConnectedFinsets) :
    (G.expansionTerm U).natDegree + (G.deleteRoot.edgeCut (U : Set α)).ncard +
        (U.card - G.rootEdgeCount (U : Set α)) =
      E(G.deleteRoot).ncard := by
  have hU_rc : G.IsRootConnectedSet (U : Set α) := (G.mem_rootConnectedFinsets_iff U).mp hU
  have hU_sub : (U : Set α) ⊆ V(G.deleteRoot) := hU_rc.subset_deleteRoot
  have hraw := (G.natDegree_and_coeff_expansionTerm_raw hU).1
  have hVJ : V(G.inducedWithRoot (U : Set α)).ncard = U.card + 1 :=
    G.ncard_vertexSet_inducedWithRoot_coe hU_sub
  have hVJ_le :
      V(G.inducedWithRoot (U : Set α)).ncard ≤ E(G.inducedWithRoot (U : Set α)).ncard + 1 :=
    ncard_vertexSet_le_ncard_edgeSet_add_one_of_connected hU_rc.connected
  have hEJ : E(G.inducedWithRoot (U : Set α)).ncard =
      E(G.deleteRoot.induce (U : Set α)).ncard + G.rootEdgeCount (U : Set α) :=
    G.ncard_edgeSet_inducedWithRoot hU_sub
  have ha_le : G.rootEdgeCount (U : Set α) ≤ U.card := by
    simpa [Set.ncard_coe_finset] using G.rootEdgeCount_le_ncard hU_sub
  have hm := G.ncard_edgeSet_deleteRoot_eq hU_sub
  rw [hraw, hVJ, hEJ]
  omega

/-- Subtracted degree formula for $\Phi_U(y)$ when $U \in \mathcal{A}(G)$:
$\deg_y \Phi_U(y) = |E(H)| - |\delta_H(U)| - (|U| - a_G(U))$. -/
theorem natDegree_expansionTerm (G : RootedGraph α β) [Finite V(G.graph)] [G.graph.Simple]
    {U : Finset α} (hU : U ∈ G.rootConnectedFinsets) :
    (G.expansionTerm U).natDegree =
      E(G.deleteRoot).ncard - (G.deleteRoot.edgeCut (U : Set α)).ncard -
        (U.card - G.rootEdgeCount (U : Set α)) := by
  have hadd := G.natDegree_expansionTerm_add hU
  omega

/-- For every $U \in \mathcal{A}(G)$, the leading coefficient of $\Phi_U(y)$ at
`(G.expansionTerm U).natDegree` equals $(-1)^{|V(G - r)| - |U|}$. -/
theorem coeff_natDegree_expansionTerm (G : RootedGraph α β) [Finite V(G.graph)]
    [G.graph.Simple] {U : Finset α} (hU : U ∈ G.rootConnectedFinsets) :
    (G.expansionTerm U).coeff (G.expansionTerm U).natDegree =
      (-1 : ℤ) ^ (V(G.deleteRoot).ncard - U.card) :=
  (G.natDegree_and_coeff_expansionTerm_raw hU).2

/-- Empty-subset summand evaluation $\Phi_\varnothing(y) = (-1)^{|V(G - r)|} y^{|E(G - r)|}$ on a
loopless rooted multigraph `G`. -/
theorem expansionTerm_empty (G : RootedGraph α β) [G.graph.Loopless] :
    G.expansionTerm ∅ =
      (-1 : Polynomial ℤ) ^ V(G.deleteRoot).ncard *
        Polynomial.X ^ E(G.deleteRoot).ncard := by
  rw [G.expansionTerm_def, Finset.card_empty, tsub_zero, Finset.coe_empty, sdiff_empty,
    G.deleteRoot.induce_vertexSet, G.evalXOne_graphTuttePoly_inducedWithRoot_empty, mul_one]

/-- Coefficient formula for the empty-subset summand $\Phi_\varnothing(y)$. -/
theorem coeff_expansionTerm_empty (G : RootedGraph α β) [G.graph.Loopless] (j : ℕ) :
    (G.expansionTerm ∅).coeff j =
      if j = E(G.deleteRoot).ncard then (-1 : ℤ) ^ V(G.deleteRoot).ncard else 0 := by
  rw [G.expansionTerm_empty, neg_one_pow_poly_eq_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  by_cases h : j = E(G.deleteRoot).ncard
  · subst h
    simp
  · simp [h]

/-- Full-subset summand evaluation $\Phi_{V(G - r)}(y) = T(G; 1, y)$. -/
theorem expansionTerm_deleteRootFinset (G : RootedGraph α β) [Finite V(G.graph)] :
    G.expansionTerm G.deleteRootFinset = evalXOne (graphTuttePoly G.graph) := by
  rw [G.expansionTerm_def, G.card_deleteRootFinset, tsub_self, pow_zero, G.coe_deleteRootFinset,
    sdiff_self, edgeSet_induce_empty, Set.ncard_empty, pow_zero, G.inducedWithRoot_deleteRoot,
    one_mul, one_mul]

/-- When `G.deleteRoot` is connected, every nonempty proper root-connected subset
$U \in \mathcal{A}(G)$ has $\deg_y \Phi_U(y) + 1 \le |E(G - r)|$. -/
theorem natDegree_expansionTerm_proper_le (G : RootedGraph α β) [Finite V(G.graph)]
    [G.graph.Simple] (hH : G.deleteRoot.Connected) {U : Finset α}
    (hU : U ∈ G.rootConnectedFinsets) (hne : U.Nonempty) (hproper : U ≠ G.deleteRootFinset) :
    (G.expansionTerm U).natDegree + 1 ≤ E(G.deleteRoot).ncard := by
  have hU_sub : (U : Set α) ⊆ V(G.deleteRoot) :=
    ((G.mem_rootConnectedFinsets_iff U).mp hU).subset_deleteRoot
  have hproper_set : (U : Set α) ≠ V(G.deleteRoot) := fun hEq ↦
    hproper (Finset.coe_inj.mp (hEq.trans G.coe_deleteRootFinset.symm))
  have hcut : 1 ≤ (G.deleteRoot.edgeCut (U : Set α)).ncard :=
    G.one_le_ncard_edgeCut_deleteRoot hH hU_sub (Finset.coe_nonempty.mpr hne) hproper_set
  have hadd := G.natDegree_expansionTerm_add hU
  omega

/-- When `G.deleteRoot` is connected, every nonempty proper root-connected subset
$U \in \mathcal{A}(G)$ contributes `0` to the $y^{|E(G - r)|}$ coefficient. -/
theorem coeff_expansionTerm_proper_eq_zero (G : RootedGraph α β) [Finite V(G.graph)]
    [G.graph.Simple] (hH : G.deleteRoot.Connected) {U : Finset α}
    (hU : U ∈ G.rootConnectedFinsets) (hne : U.Nonempty) (hproper : U ≠ G.deleteRootFinset) :
    (G.expansionTerm U).coeff E(G.deleteRoot).ncard = 0 := by
  have hle := G.natDegree_expansionTerm_proper_le hH hU hne hproper
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- When `G.graph` and `G.deleteRoot` are connected, the full-set summand
$\Phi_{V(G - r)}(y)$ has degree $|E(G - r)| + d_G(r) - |V(G - r)|$. -/
theorem natDegree_expansionTerm_deleteRootFinset (G : RootedGraph α β) [Finite V(G.graph)]
    [G.graph.Simple] (hconn : G.graph.Connected) (hH : G.deleteRoot.Connected) :
    (G.expansionTerm G.deleteRootFinset).natDegree =
      E(G.deleteRoot).ncard + G.graph.degree G.root - V(G.deleteRoot).ncard := by
  have hadd := G.natDegree_expansionTerm_add (G.deleteRootFinset_mem_rootConnectedFinsets hconn)
  rw [G.coe_deleteRootFinset, G.card_deleteRootFinset, G.edgeCut_deleteRoot_self, Set.ncard_empty,
    G.rootEdgeCount_deleteRoot_eq_degree_root] at hadd
  have hk_le : G.graph.degree G.root ≤ V(G.deleteRoot).ncard :=
    G.degree_root_le_ncard_deleteRoot
  have hs_pos : 1 ≤ V(G.deleteRoot).ncard :=
    (Set.ncard_pos (Set.toFinite V(G.deleteRoot))).mpr hH.nonempty
  have hk_pos : 1 ≤ G.graph.degree G.root := G.one_le_degree_root_of_connected hconn hs_pos
  have hs_le_m : V(G.deleteRoot).ncard ≤ E(G.deleteRoot).ncard + 1 :=
    ncard_vertexSet_le_ncard_edgeSet_add_one_of_connected hH
  omega

end ExpansionSummands

/-! ### Part 3: Root-Degree and Parity Cases and Nonvanishing at $x = 0$ -/

section Nonvanishing

variable {α β : Type*}

/-- **Strict-Subdegree Case** ($d_G(r) < |V(G - r)|$): If `G.graph` and `G.deleteRoot` are
connected and $d_G(r) < |V(G - r)|$, then the coefficient of $y^{|E(G - r)|}$ in
$T(\Gamma(G); 0, y)$ is $(-1)^{|V(G - r)|}$. -/
theorem coeff_evalXZero_greedoidTuttePoly_of_degree_root_lt (G : RootedGraph α β)
    [Finite V(G.graph)] [G.graph.Simple] (hconn : G.graph.Connected)
    (hH : G.deleteRoot.Connected) (hk : G.graph.degree G.root < V(G.deleteRoot).ncard) :
    (evalXZero G.greedoidTuttePoly).coeff E(G.deleteRoot).ncard =
      (-1 : ℤ) ^ V(G.deleteRoot).ncard := by
  classical
  let m := E(G.deleteRoot).ncard
  rw [G.evalXZero_greedoidTuttePoly_eq_sum_expansionTerm hconn, Polynomial.finsetSum_coeff,
    ← Finset.add_sum_erase _ _ G.empty_mem_rootConnectedFinsets]
  have hemp : (G.expansionTerm ∅).coeff m = (-1 : ℤ) ^ V(G.deleteRoot).ncard := by
    simp [m, G.coeff_expansionTerm_empty]
  have hrest : ∑ U ∈ G.rootConnectedFinsets.erase ∅, (G.expansionTerm U).coeff m = 0 := by
    refine Finset.sum_eq_zero fun U hU ↦ ?_
    rcases Finset.mem_erase.mp hU with ⟨hU_ne, hU_mem⟩
    by_cases hfull : U = G.deleteRootFinset
    · subst hfull
      have hadd := G.natDegree_expansionTerm_add hU_mem
      rw [G.coe_deleteRootFinset, G.card_deleteRootFinset, G.edgeCut_deleteRoot_self,
        Set.ncard_empty, G.rootEdgeCount_deleteRoot_eq_degree_root] at hadd
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · exact G.coeff_expansionTerm_proper_eq_zero hH hU_mem
        (Finset.nonempty_iff_ne_empty.mpr hU_ne) hfull
  rw [hemp, hrest, add_zero]

/-- **Full-Degree Even Case** ($d_G(r) = |V(G - r)|$, $|V(G - r)|$ even): If `G.graph` and
`G.deleteRoot` are connected, $d_G(r) = |V(G - r)|$, and $|V(G - r)|$ is even, then the
coefficient of $y^{|E(G - r)|}$ in $T(\Gamma(G); 0, y)$ is `2`. -/
theorem coeff_evalXZero_greedoidTuttePoly_of_degree_root_eq_even (G : RootedGraph α β)
    [Finite V(G.graph)] [G.graph.Simple] (hconn : G.graph.Connected)
    (hH : G.deleteRoot.Connected) (hk : G.graph.degree G.root = V(G.deleteRoot).ncard)
    (heven : Even V(G.deleteRoot).ncard) :
    (evalXZero G.greedoidTuttePoly).coeff E(G.deleteRoot).ncard = 2 := by
  classical
  let s := V(G.deleteRoot).ncard
  let m := E(G.deleteRoot).ncard
  have hs_pos : 1 ≤ s := (Set.ncard_pos (Set.toFinite V(G.deleteRoot))).mpr hH.nonempty
  have ⟨r, hr⟩ := heven
  have hs2 : 2 ≤ s := by omega
  have hfull_ne_empty : G.deleteRootFinset ≠ ∅ := by
    intro hEq
    have hcard := congrArg Finset.card hEq
    rw [G.card_deleteRootFinset, Finset.card_empty] at hcard
    omega
  have hfull_mem_erase : G.deleteRootFinset ∈ G.rootConnectedFinsets.erase ∅ :=
    Finset.mem_erase.mpr ⟨hfull_ne_empty, G.deleteRootFinset_mem_rootConnectedFinsets hconn⟩
  rw [G.evalXZero_greedoidTuttePoly_eq_sum_expansionTerm hconn, Polynomial.finsetSum_coeff,
    ← Finset.add_sum_erase _ _ G.empty_mem_rootConnectedFinsets,
    ← Finset.add_sum_erase _ _ hfull_mem_erase]
  have hemp : (G.expansionTerm ∅).coeff m = 1 := by
    rw [G.coeff_expansionTerm_empty, ite_eq_left_iff.mpr fun hnot ↦ (hnot rfl).elim,
      heven.neg_one_pow]
  have hdeg_full : (G.expansionTerm G.deleteRootFinset).natDegree = m := by
    rw [G.natDegree_expansionTerm_deleteRootFinset hconn hH, hk]
    omega
  have hfull : (G.expansionTerm G.deleteRootFinset).coeff m = 1 := by
    rw [← hdeg_full,
      G.coeff_natDegree_expansionTerm (G.deleteRootFinset_mem_rootConnectedFinsets hconn),
      G.card_deleteRootFinset, tsub_self, pow_zero]
  have hrest :
      ∑ U ∈ (G.rootConnectedFinsets.erase ∅).erase G.deleteRootFinset,
          (G.expansionTerm U).coeff m = 0 := by
    refine Finset.sum_eq_zero fun U hU ↦ ?_
    rcases Finset.mem_erase.mp hU with ⟨hU_ne_full, hU'⟩
    rcases Finset.mem_erase.mp hU' with ⟨hU_ne_empty, hU_mem⟩
    exact G.coeff_expansionTerm_proper_eq_zero hH hU_mem
      (Finset.nonempty_iff_ne_empty.mpr hU_ne_empty) hU_ne_full
  rw [hemp, hfull, hrest]
  norm_num

/-- When `G.deleteRoot` is connected with `2 ≤ V(G.deleteRoot).ncard` and
`G.graph.degree G.root = V(G.deleteRoot).ncard`, every edge `e ∈ E(G.graph)` lies in a triangle
containing `G.root`. -/
theorem exists_triangle_with_root_of_degree_root_eq (G : RootedGraph α β) [Finite V(G.graph)]
    [G.graph.Simple] (hH : G.deleteRoot.Connected) (hs2 : 2 ≤ V(G.deleteRoot).ncard)
    (hk : G.graph.degree G.root = V(G.deleteRoot).ncard) {e : β} (he : e ∈ E(G.graph)) :
    ∃ u v w : α,
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ G.root ∈ ({u, v, w} : Set α) ∧
        G.graph.IsLink e u v ∧ G.graph.Adj u w ∧ G.graph.Adj w v := by
  obtain ⟨u, v, huv⟩ := G.graph.exists_isLink_of_mem_edgeSet he
  have huv_ne : u ≠ v := huv.ne
  have hex_nbr : ∀ x ∈ V(G.deleteRoot), ∃ w ∈ V(G.deleteRoot), x ≠ w ∧ G.graph.Adj x w := by
    intro x hx
    have hfin : (V(G.deleteRoot) \ {x}).Finite := (Set.toFinite V(G.deleteRoot)).sdiff
    have hx_sub : ({x} : Set α) ⊆ V(G.deleteRoot) := singleton_subset_iff.mpr hx
    have hsdiff_card := Set.ncard_sdiff_add_ncard_of_subset hx_sub (Set.toFinite V(G.deleteRoot))
    rw [Set.ncard_singleton] at hsdiff_card
    obtain ⟨z, hzH, hzx⟩ := (Set.ncard_pos hfin).mp (by omega)
    rw [mem_singleton_iff] at hzx
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hH.reachable hx hzH)
    cases p with
    | nil => exact (hzx rfl).elim
    | @cons _ w _ f hfw _ =>
      exact ⟨w, hfw.right_mem, hfw.ne, (hfw.mono G.deleteRoot_le_graph).adj⟩
  by_cases hur : u = G.root
  · subst hur
    have hvH : v ∈ V(G.deleteRoot) :=
      (G.mem_vertexSet_deleteRoot_iff v).mpr ⟨huv.right_mem, huv_ne.symm⟩
    obtain ⟨w, hwH, hvw, hadj_vw⟩ := hex_nbr v hvH
    have hwr : G.root ≠ w := fun h ↦ G.root_notMem_vertexSet_deleteRoot (h ▸ hwH)
    have hadj_rw : G.graph.Adj G.root w := G.adj_root_of_degree_root_eq_ncard_deleteRoot hk hwH
    exact ⟨G.root, v, w, huv_ne, hwr, hvw, by simp, huv, hadj_rw, hadj_vw.symm⟩
  · by_cases hvr : v = G.root
    · subst hvr
      have huH : u ∈ V(G.deleteRoot) :=
        (G.mem_vertexSet_deleteRoot_iff u).mpr ⟨huv.left_mem, huv_ne⟩
      obtain ⟨w, hwH, huw, hadj_uw⟩ := hex_nbr u huH
      have hwr : G.root ≠ w := fun h ↦ G.root_notMem_vertexSet_deleteRoot (h ▸ hwH)
      have hadj_rw : G.graph.Adj G.root w := G.adj_root_of_degree_root_eq_ncard_deleteRoot hk hwH
      exact ⟨u, G.root, w, huv_ne, huw, hwr, by simp, huv, hadj_uw, hadj_rw.symm⟩
    · have huH : u ∈ V(G.deleteRoot) :=
        (G.mem_vertexSet_deleteRoot_iff u).mpr ⟨huv.left_mem, hur⟩
      have hvH : v ∈ V(G.deleteRoot) :=
        (G.mem_vertexSet_deleteRoot_iff v).mpr ⟨huv.right_mem, hvr⟩
      have hadj_ru : G.graph.Adj G.root u := G.adj_root_of_degree_root_eq_ncard_deleteRoot hk huH
      have hadj_rv : G.graph.Adj G.root v := G.adj_root_of_degree_root_eq_ncard_deleteRoot hk hvH
      exact ⟨u, v, G.root, huv_ne, hur, hvr, by simp, huv, hadj_ru.symm, hadj_rv⟩

/-- Under `G.deleteRoot.Connected`, `2 ≤ V(G.deleteRoot).ncard`, and
`G.graph.degree G.root = V(G.deleteRoot).ncard`, `G.graph` is bridgeless. -/
theorem forall_not_isBridge_of_degree_root_eq (G : RootedGraph α β) [Finite V(G.graph)]
    [G.graph.Simple] (hH : G.deleteRoot.Connected) (hs2 : 2 ≤ V(G.deleteRoot).ncard)
    (hk : G.graph.degree G.root = V(G.deleteRoot).ncard) :
    ∀ e ∈ E(G.graph), ¬ G.graph.IsBridge e := by
  intro e he
  obtain ⟨u, v, w, -, huw, hvw, -, huv, hadj₁, hadj₂⟩ :=
    G.exists_triangle_with_root_of_degree_root_eq hH hs2 hk he
  exact not_isBridge_of_triangle huw hvw huv hadj₁ hadj₂

/-- On a finite rooted multigraph `G` whose root-deleted vertex set has odd cardinality,
complementation `U ↦ G.deleteRootFinset \ U` has no fixed points among subsets of
`G.deleteRootFinset`. -/
theorem deleteRootFinset_sdiff_ne_self_of_odd (G : RootedGraph α β) [Finite V(G.graph)]
    [DecidableEq α] (hodd : Odd V(G.deleteRoot).ncard) {U : Finset α}
    (hU : U ⊆ G.deleteRootFinset) :
    G.deleteRootFinset \ U ≠ U := by
  obtain ⟨t, ht⟩ := hodd
  intro hEq
  have hcard_c := congrArg Finset.card hEq
  rw [Finset.card_sdiff_of_subset hU, G.card_deleteRootFinset] at hcard_c
  have hle : U.card ≤ V(G.deleteRoot).ncard := by
    rw [← G.card_deleteRootFinset]
    exact Finset.card_le_card hU
  omega

/-- **Full-Degree Odd Case** ($d_G(r) = |V(G - r)|$, $|V(G - r)| \ge 2$ odd): If `G.graph` and
`G.deleteRoot` are connected, $2 \le |V(G - r)|$, $d_G(r) = |V(G - r)|$, and $|V(G - r)|$ is odd,
then the coefficient of $y^{|E(G - r)| - 1}$ in $T(\Gamma(G); 0, y)$ equals $|V(G - r)|$. -/
theorem coeff_sub_one_evalXZero_greedoidTuttePoly_of_degree_root_eq_odd (G : RootedGraph α β)
    [Finite V(G.graph)] [G.graph.Simple] (hconn : G.graph.Connected)
    (hH : G.deleteRoot.Connected) (hs2 : 2 ≤ V(G.deleteRoot).ncard)
    (hk : G.graph.degree G.root = V(G.deleteRoot).ncard) (hodd : Odd V(G.deleteRoot).ncard) :
    (evalXZero G.greedoidTuttePoly).coeff (E(G.deleteRoot).ncard - 1) =
      (V(G.deleteRoot).ncard : ℤ) := by
  classical
  let s := V(G.deleteRoot).ncard
  let m := E(G.deleteRoot).ncard
  let Hfin := G.deleteRootFinset
  obtain ⟨t, ht⟩ := hodd
  have hs3 : 3 ≤ s := by omega
  have hs_le_m : s ≤ m + 1 := ncard_vertexSet_le_ncard_edgeSet_add_one_of_connected hH
  have hm2 : 2 ≤ m := by omega
  have hfull_ne_empty : Hfin ≠ ∅ := by
    intro hEq
    have hcard := congrArg Finset.card hEq
    rw [G.card_deleteRootFinset, Finset.card_empty] at hcard
    omega
  have hrc_eq : G.rootConnectedFinsets = Hfin.powerset :=
    G.rootConnectedFinsets_eq_powerset_of_degree_root_eq hk
  have hfull_mem_erase : Hfin ∈ G.rootConnectedFinsets.erase ∅ :=
    Finset.mem_erase.mpr ⟨hfull_ne_empty, G.deleteRootFinset_mem_rootConnectedFinsets hconn⟩
  rw [G.evalXZero_greedoidTuttePoly_eq_sum_expansionTerm hconn, Polynomial.finsetSum_coeff,
    ← Finset.add_sum_erase _ _ G.empty_mem_rootConnectedFinsets,
    ← Finset.add_sum_erase _ _ hfull_mem_erase]
  have hemp : (G.expansionTerm ∅).coeff (m - 1) = 0 := by
    rw [G.coeff_expansionTerm_empty]
    exact ite_eq_right_iff.mpr fun hEq ↦ absurd hEq (by omega)
  have hVG : V(G.graph).ncard = s + 1 := G.ncard_vertexSet_eq_ncard_deleteRoot_add_one
  have hEG : E(G.graph).ncard = m + s := by
    have h := G.ncard_edgeSet_inducedWithRoot (Subset.rfl : V(G.deleteRoot) ⊆ V(G.deleteRoot))
    rw [G.inducedWithRoot_deleteRoot, G.deleteRoot.induce_vertexSet,
      G.rootEdgeCount_deleteRoot_eq_degree_root, hk] at h
    exact h
  have hcycrk : E(G.graph).ncard + 1 - V(G.graph).ncard = m := by omega
  have hnb : ∀ e ∈ E(G.graph), ¬ G.graph.IsBridge e :=
    G.forall_not_isBridge_of_degree_root_eq hH hs2 hk
  have hfull : (G.expansionTerm Hfin).coeff (m - 1) = (s : ℤ) := by
    rw [G.expansionTerm_deleteRootFinset, ← hcycrk,
      coeff_sub_one_evalXOne_graphTuttePoly_of_bridgeless G.graph hconn hnb (by omega), hVG]
    push_cast
    ring
  let P_prop : Finset (Finset α) := (G.rootConnectedFinsets.erase ∅).erase Hfin
  let S_cut1 : Finset (Finset α) :=
    P_prop.filter (fun U : Finset α ↦ (G.deleteRoot.edgeCut (U : Set α)).ncard = 1)
  have hterm_prop : ∀ U ∈ P_prop,
      (G.expansionTerm U).coeff (m - 1) =
        if (G.deleteRoot.edgeCut (U : Set α)).ncard = 1 then (-1 : ℤ) ^ (s - U.card) else 0 := by
    intro U hU
    rcases Finset.mem_erase.mp hU with ⟨hU_ne_full, hU'⟩
    rcases Finset.mem_erase.mp hU' with ⟨hU_ne_empty, hU_mem⟩
    have hU_sub : (U : Set α) ⊆ V(G.deleteRoot) :=
      ((G.mem_rootConnectedFinsets_iff U).mp hU_mem).subset_deleteRoot
    have haU : G.rootEdgeCount (U : Set α) = U.card := by
      simpa [Set.ncard_coe_finset] using G.rootEdgeCount_eq_ncard_of_degree_root_eq hk hU_sub
    have hadd := G.natDegree_expansionTerm_add hU_mem
    rw [haU, tsub_self, add_zero] at hadd
    have hproper_set : (U : Set α) ≠ V(G.deleteRoot) := fun hEq ↦
      hU_ne_full (Finset.coe_inj.mp (hEq.trans G.coe_deleteRootFinset.symm))
    have hcut_pos : 1 ≤ (G.deleteRoot.edgeCut (U : Set α)).ncard :=
      G.one_le_ncard_edgeCut_deleteRoot hH hU_sub
        (Finset.coe_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr hU_ne_empty)) hproper_set
    split_ifs with hcut1
    · have hdegU : (G.expansionTerm U).natDegree = m - 1 := by omega
      rw [← hdegU, G.coeff_natDegree_expansionTerm hU_mem]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hsum_prop :
      ∑ U ∈ P_prop, (G.expansionTerm U).coeff (m - 1) =
        ∑ U ∈ S_cut1, (-1 : ℤ) ^ (s - U.card) := by
    rw [Finset.sum_congr rfl hterm_prop, ← Finset.sum_filter]
  have hcomp_mem : ∀ U ∈ S_cut1, Hfin \ U ∈ S_cut1 := by
    intro U hU
    rcases Finset.mem_filter.mp hU with ⟨hU_prop, hcut1⟩
    rcases Finset.mem_erase.mp hU_prop with ⟨hU_ne_full, hU'⟩
    rcases Finset.mem_erase.mp hU' with ⟨hU_ne_empty, hU_mem⟩
    have hU_sub : U ⊆ Hfin := Finset.mem_powerset.mp (hrc_eq ▸ hU_mem)
    have hc_mem : Hfin \ U ∈ G.rootConnectedFinsets := by
      rw [hrc_eq, Finset.mem_powerset]
      exact Finset.sdiff_subset
    have hc_ne_empty : Hfin \ U ≠ ∅ := fun hemp_c ↦
      hU_ne_full (Finset.Subset.antisymm hU_sub (Finset.sdiff_eq_empty_iff_subset.mp hemp_c))
    have hc_ne_full : Hfin \ U ≠ Hfin := by
      intro hfull_c
      have hcard_c := congrArg Finset.card hfull_c
      rw [Finset.card_sdiff_of_subset hU_sub, G.card_deleteRootFinset] at hcard_c
      have hpos : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU_ne_empty)
      have hle : U.card ≤ s := by
        change U.card ≤ V(G.deleteRoot).ncard
        rw [← G.card_deleteRootFinset]
        exact Finset.card_le_card hU_sub
      omega
    have hcoe_c : ((Hfin \ U : Finset α) : Set α) = V(G.deleteRoot) \ (U : Set α) := by
      rw [Finset.coe_sdiff, G.coe_deleteRootFinset]
    have hcut_c : (G.deleteRoot.edgeCut ((Hfin \ U : Finset α) : Set α)).ncard = 1 := by
      rw [hcoe_c, G.edgeCut_deleteRoot_compl, hcut1]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hc_ne_full, Finset.mem_erase.mpr ⟨hc_ne_empty, hc_mem⟩⟩, hcut_c⟩
  have hcomp_invol : ∀ U ∈ S_cut1, Hfin \ (Hfin \ U) = U := fun U hU ↦
    Finset.sdiff_sdiff_eq_self
      (Finset.mem_powerset.mp
        (hrc_eq ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hU).1).2).2))
  have hbij :
      ∑ U ∈ S_cut1, (-1 : ℤ) ^ (s - (Hfin \ U).card) =
        ∑ V ∈ S_cut1, (-1 : ℤ) ^ (s - V.card) := by
    refine Finset.sum_bij (fun U _ ↦ Hfin \ U) hcomp_mem ?_ ?_ (fun _ _ ↦ rfl)
    · intro U₁ hU₁ U₂ hU₂ hEq
      rw [← hcomp_invol U₁ hU₁, hEq, hcomp_invol U₂ hU₂]
    · intro V hV
      exact ⟨Hfin \ V, hcomp_mem V hV, hcomp_invol V hV⟩
  have hdouble :
      (∑ U ∈ S_cut1, (-1 : ℤ) ^ (s - U.card)) +
        (∑ U ∈ S_cut1, (-1 : ℤ) ^ (s - U.card)) = 0 := by
    conv_lhs => rhs; rw [← hbij]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun U hU ↦ ?_
    have hU_sub : U ⊆ Hfin :=
      Finset.mem_powerset.mp
        (hrc_eq ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hU).1).2).2)
    have hle : U.card ≤ s := by
      change U.card ≤ V(G.deleteRoot).ncard
      rw [← G.card_deleteRootFinset]
      exact Finset.card_le_card hU_sub
    have hcard_c : s - (Hfin \ U).card = U.card := by
      rw [Finset.card_sdiff_of_subset hU_sub, G.card_deleteRootFinset]
      omega
    rw [hcard_c]
    exact neg_one_pow_sub_add_of_odd ⟨t, ht⟩ hle
  have hcut1_zero : ∑ U ∈ S_cut1, (-1 : ℤ) ^ (s - U.card) = 0 := by omega
  change (G.expansionTerm ∅).coeff (m - 1) +
      ((G.expansionTerm Hfin).coeff (m - 1) +
        ∑ U ∈ P_prop, (G.expansionTerm U).coeff (m - 1)) = (s : ℤ)
  rw [hemp, hfull, hsum_prop, hcut1_zero]
  ring

/-- **Nonvanishing Characterization at $x = 0$**: For a connected simple finite rooted graph `G`
whose root-deleted subgraph `G.deleteRoot` is connected, $T(\Gamma(G); 0, y) = 0$ if and only if
`IsIsoK2 G.graph`. -/
theorem evalXZero_greedoidTuttePoly_eq_zero_iff_isIsoK2 (G : RootedGraph α β)
    [Finite V(G.graph)] [G.graph.Simple] (hconn : G.graph.Connected)
    (hH : G.deleteRoot.Connected) :
    evalXZero G.greedoidTuttePoly = 0 ↔ IsIsoK2 G.graph := by
  refine ⟨fun hzero ↦ ?_, G.evalXZero_greedoidTuttePoly_of_isIsoK2⟩
  by_contra hnotK2
  have hs_pos : 1 ≤ V(G.deleteRoot).ncard :=
    (Set.ncard_pos (Set.toFinite V(G.deleteRoot))).mpr hH.nonempty
  rcases eq_or_lt_of_le hs_pos with hs1 | hs2
  · refine hnotK2 ((isIsoK2_iff G.graph).mpr ⟨inferInstance, hconn, ?_⟩)
    rw [G.ncard_vertexSet_eq_ncard_deleteRoot_add_one, ← hs1]
  · rcases lt_or_eq_of_le G.degree_root_le_ncard_deleteRoot with hk_lt | hk_eq
    · have hc := G.coeff_evalXZero_greedoidTuttePoly_of_degree_root_lt hconn hH hk_lt
      rw [hzero, Polynomial.coeff_zero] at hc
      exact pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0) hc.symm
    · rcases Nat.even_or_odd V(G.deleteRoot).ncard with heven | hodd
      · have hc := G.coeff_evalXZero_greedoidTuttePoly_of_degree_root_eq_even hconn hH hk_eq heven
        rw [hzero, Polynomial.coeff_zero] at hc
        omega
      · have hc :=
          G.coeff_sub_one_evalXZero_greedoidTuttePoly_of_degree_root_eq_odd
            hconn hH hs2 hk_eq hodd
        rw [hzero, Polynomial.coeff_zero] at hc
        omega

/-- Preconnected variant of `evalXZero_greedoidTuttePoly_eq_zero_iff_isIsoK2`, additionally
covering the single-vertex case $|V(G)| = 1$ where $V(G - r) = \varnothing$. -/
theorem evalXZero_greedoidTuttePoly_eq_zero_iff_isIsoK2_of_preconnected (G : RootedGraph α β)
    [Finite V(G.graph)] [G.graph.Simple] (hconn : G.graph.Connected)
    (hH : G.deleteRoot.toSimpleGraph.Preconnected) :
    evalXZero G.greedoidTuttePoly = 0 ↔ IsIsoK2 G.graph := by
  rcases V(G.deleteRoot).eq_empty_or_nonempty with hemp | hne
  · have hV : V(G.graph) = {G.root} := by
      ext v
      simp only [mem_singleton_iff]
      refine ⟨fun hv ↦ by_contra fun hne_r ↦ ?_, fun hEq ↦ hEq ▸ G.root_mem⟩
      have hv_del : v ∈ V(G.deleteRoot) := (G.mem_vertexSet_deleteRoot_iff v).mpr ⟨hv, hne_r⟩
      rw [hemp] at hv_del
      exact hv_del
    refine ⟨fun hzero ↦ ?_, G.evalXZero_greedoidTuttePoly_of_isIsoK2⟩
    rw [G.greedoidTuttePoly_of_vertexSet_eq_singleton_root hV, evalXZero_one] at hzero
    exact absurd hzero one_ne_zero
  · have hH_conn : G.deleteRoot.Connected :=
      Graph.connected_iff_toSimpleGraph_connected.mpr
        { preconnected := hH, nonempty := hne.to_subtype }
    exact G.evalXZero_greedoidTuttePoly_eq_zero_iff_isIsoK2 hconn hH_conn

/-- Preconnected $x$-nondivisibility characterization: under `G.graph.Connected` and
`G.deleteRoot.toSimpleGraph.Preconnected`, `¬ IsIsoK2 G.graph ↔ ¬ MvPolynomial.X 0 ∣ ...`. -/
theorem not_isIsoK2_iff_not_X_zero_dvd_greedoidTuttePoly_of_preconnected (G : RootedGraph α β)
    [Finite V(G.graph)] [G.graph.Simple] (hconn : G.graph.Connected)
    (hH : G.deleteRoot.toSimpleGraph.Preconnected) :
    ¬ IsIsoK2 G.graph ↔ ¬ MvPolynomial.X 0 ∣ G.greedoidTuttePoly := by
  rw [dvd_X_zero_iff_evalXZero_eq_zero,
    G.evalXZero_greedoidTuttePoly_eq_zero_iff_isIsoK2_of_preconnected hconn hH]

/-- **$x$-Nondivisibility Characterization**: For a connected simple finite rooted graph `G` with
connected `G.deleteRoot`, $G \not\cong K_2$ if and only if $x \nmid T(\Gamma(G); x, y)$. -/
theorem not_isIsoK2_iff_not_X_zero_dvd_greedoidTuttePoly (G : RootedGraph α β)
    [Finite V(G.graph)] [G.graph.Simple] (hconn : G.graph.Connected)
    (hH : G.deleteRoot.Connected) :
    ¬ IsIsoK2 G.graph ↔ ¬ MvPolynomial.X 0 ∣ G.greedoidTuttePoly := by
  rw [dvd_X_zero_iff_evalXZero_eq_zero,
    G.evalXZero_greedoidTuttePoly_eq_zero_iff_isIsoK2 hconn hH]

/-- Vanishing of `ordX G.greedoidTuttePoly` on connected simple finite rooted graphs with
connected `G.deleteRoot` that are not isomorphic to $K_2$. -/
theorem ordX_greedoidTuttePoly_eq_zero_of_not_isIsoK2 (G : RootedGraph α β)
    [Finite V(G.graph)] [G.graph.Simple] (hconn : G.graph.Connected)
    (hH : G.deleteRoot.Connected) (hnotK2 : ¬ IsIsoK2 G.graph) :
    ordX G.greedoidTuttePoly = 0 := by
  rw [ordX_eq_zero_iff G.greedoidTuttePoly_ne_zero, Ne,
    G.evalXZero_greedoidTuttePoly_eq_zero_iff_isIsoK2 hconn hH]
  exact hnotK2

end Nonvanishing

/-! ### Part 4: Main Root-Leaf $x$-Order Theorem for Simple Rooted Graphs -/

section MainTheorem

variable {α β : Type*}

/-- Every finite rooted multigraph whose vertex set is not `{G.root}` has at least two
vertices. -/
theorem two_le_ncard_vertexSet_of_ne_singleton_root (G : RootedGraph α β) [Finite V(G.graph)]
    (hne : V(G.graph) ≠ {G.root}) : 2 ≤ V(G.graph).ncard := by
  have hnot_sub : ¬ V(G.graph) ⊆ {G.root} := fun hsub ↦
    hne (Subset.antisymm hsub (singleton_subset_iff.mpr G.root_mem))
  obtain ⟨v, hvG, hvr⟩ := Set.not_subset.mp hnot_sub
  rw [mem_singleton_iff] at hvr
  have hpair_sub : ({G.root, v} : Set α) ⊆ V(G.graph) := by
    intro x hx
    rcases hx with rfl | hx
    · exact G.root_mem
    · exact (mem_singleton_iff.mp hx) ▸ hvG
  have hle := Set.ncard_le_ncard hpair_sub (Set.toFinite V(G.graph))
  rwa [Set.ncard_pair (Ne.symm hvr)] at hle

/-- **Root-Leaf $x$-Order Theorem for Simple Rooted Graphs**: For every finite simple rooted graph
`G`, the maximum power of $x$ dividing $T(\Gamma(G); x, y)$ equals the number of root-adjacent
leaves:
$$\mathrm{ord}_x T(\Gamma(G); x, y) = \ell_r(G).$$ -/
theorem ordX_greedoidTuttePoly_eq_rootLeafCount (G : RootedGraph α β)
    [Finite V(G.graph)] [G.graph.Simple] :
    ordX G.greedoidTuttePoly = G.rootLeafCount := by
  rw [G.ordX_greedoidTuttePoly_eq_rootComponent, G.rootLeafCount_rootComponent]
  let Gr : RootedGraph α β := G.rootComponent
  have hGr_conn : Gr.graph.Connected := G.rootComponent_connected
  by_cases hV : V(Gr.graph) = {Gr.root}
  · rw [Gr.greedoidTuttePoly_of_vertexSet_eq_singleton_root hV, ordX_one,
      Gr.rootLeafCount_of_vertexSet_eq_singleton_root hV]
  · rw [Gr.ordX_greedoidTuttePoly_eq_sum_rootBranch]
    exact Gr.sum_ordX_rootBranch_eq_rootLeafCount_of_forall_not_isIsoK2
      fun C _ hnotK2 ↦
        (Gr.rootBranch C).ordX_greedoidTuttePoly_eq_zero_of_not_isIsoK2
          (Gr.rootBranch_connected hGr_conn C)
          (Gr.deleteRoot_rootBranch_connected C)
          hnotK2

/-- Every finite simple rooted graph satisfies the Gordon–McMahon root-leaf $x$-order identity
`RootedGraph.RootLeafOrderIdentity`. -/
theorem rootLeafOrderIdentity_of_simple (G : RootedGraph α β)
    [Finite V(G.graph)] [G.graph.Simple] :
    G.RootLeafOrderIdentity :=
  (G.rootLeafOrderIdentity_iff).mpr G.ordX_greedoidTuttePoly_eq_rootLeafCount

end MainTheorem

end RootedGraph

/-! ### Part 5: Direct `SimpleGraph` Specialization and Non-Vacuity Benchmarks -/

/-- **Simple-Graph Root-Leaf $x$-Order Theorem**: For any finite simple graph `H : SimpleGraph α`
and chosen root vertex `r : α`, the $x$-order of the greedoid Tutte polynomial of
`RootedGraph.ofSimpleGraph H r` equals the number of vertices adjacent to `r` of degree `1` in
`H`. -/
theorem ordX_greedoidTuttePoly_ofSimpleGraph {α : Type*} (H : SimpleGraph α) [Finite α]
    (r : α) [∀ v, Fintype (H.neighborSet v)] :
    ordX (RootedGraph.ofSimpleGraph H r).greedoidTuttePoly =
      {v : α | H.Adj r v ∧ H.degree v = 1}.ncard := by
  rw [(RootedGraph.ofSimpleGraph H r).ordX_greedoidTuttePoly_eq_rootLeafCount,
    RootedGraph.rootLeafCount_ofSimpleGraph]

section Benchmarks

/-- Concrete 5-vertex simple graph with edges `0-1`, `0-2`, `0-3`, `0-4`, and `3-4` (two $K_2$
leaf branches `{0, 1}`, `{0, 2}` and one triangle branch `{0, 3, 4}` rooted at `0`). -/
def mixedBranchSimpleGraph : SimpleGraph (Fin 5) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun _ ↦ by omega⟩

@[simp]
theorem mixedBranchSimpleGraph_adj (u v : Fin 5) :
    mixedBranchSimpleGraph.Adj u v ↔
      (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) := by
  rw [mixedBranchSimpleGraph]

/-- Decidability of adjacency in `mixedBranchSimpleGraph`. -/
local instance instDecidableRelMixedBranchSimpleGraph :
    DecidableRel mixedBranchSimpleGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (mixedBranchSimpleGraph_adj u v).symm

/-- Rooted lift of `mixedBranchSimpleGraph` at root `0`. -/
def mixedBranchRootedGraph : RootedGraph (Fin 5) (Sym2 (Fin 5)) :=
  RootedGraph.ofSimpleGraph mixedBranchSimpleGraph 0

/-- Unfolding characterization of `mixedBranchRootedGraph`. -/
theorem mixedBranchRootedGraph_def :
    mixedBranchRootedGraph = RootedGraph.ofSimpleGraph mixedBranchSimpleGraph 0 := by
  rw [mixedBranchRootedGraph]

@[simp]
theorem mixedBranchRootedGraph_graph :
    mixedBranchRootedGraph.graph = Graph.ofSimpleGraph mixedBranchSimpleGraph := by
  rw [mixedBranchRootedGraph_def, RootedGraph.ofSimpleGraph_graph]

@[simp]
theorem mixedBranchRootedGraph_root : mixedBranchRootedGraph.root = 0 := by
  rw [mixedBranchRootedGraph_def, RootedGraph.ofSimpleGraph_root]

local instance instSimpleMixedBranchRootedGraph : mixedBranchRootedGraph.graph.Simple := by
  rw [mixedBranchRootedGraph_graph]
  infer_instance

local instance instFiniteVertexSetMixedBranchRootedGraph :
    Finite V(mixedBranchRootedGraph.graph) := by
  rw [mixedBranchRootedGraph_graph, Graph.vertexSet_ofSimpleGraph]
  infer_instance

local instance instFiniteEdgeSetMixedBranchRootedGraph :
    Finite E(mixedBranchRootedGraph.graph) :=
  inferInstance

/-- Non-vacuity benchmark on `mixedBranchRootedGraph`: it is connected, has disconnected
root-deleted subgraph, `rootLeafSet = {1, 2}`, `rootLeafCount = 2`, and
`ordX mixedBranchRootedGraph.greedoidTuttePoly = 2`. -/
theorem mixedBranchRootedGraph_benchmark :
    mixedBranchRootedGraph.graph.Connected ∧
      ¬ mixedBranchRootedGraph.deleteRoot.Connected ∧
      mixedBranchRootedGraph.rootLeafSet = ({1, 2} : Set (Fin 5)) ∧
      mixedBranchRootedGraph.rootLeafCount = 2 ∧
      ordX mixedBranchRootedGraph.greedoidTuttePoly = 2 := by
  have hconn : mixedBranchRootedGraph.graph.Connected := by
    rw [mixedBranchRootedGraph_graph, Graph.connected_iff_forall_reachable]
    have hreach0 : ∀ v : Fin 5, (Graph.ofSimpleGraph mixedBranchSimpleGraph).Reachable 0 v := by
      intro v
      by_cases hv : v = 0
      · subst hv
        exact Graph.Reachable.refl (by simp)
      · have hadj : mixedBranchSimpleGraph.Adj 0 v :=
          (mixedBranchSimpleGraph_adj 0 v).mpr (Or.inl ⟨rfl, hv⟩)
        obtain ⟨e, he⟩ := (Graph.ofSimpleGraph_adj_iff 0 v).mpr hadj
        exact he.reachable
    exact ⟨⟨0, by simp⟩, fun a b _ _ ↦ (hreach0 a).symm.trans (hreach0 b)⟩
  have hnot_del_conn : ¬ mixedBranchRootedGraph.deleteRoot.Connected := by
    intro hdel
    have h1 : (1 : Fin 5) ∈ V(mixedBranchRootedGraph.deleteRoot) := by
      rw [mixedBranchRootedGraph.mem_vertexSet_deleteRoot_iff, mixedBranchRootedGraph_graph,
        mixedBranchRootedGraph_root]
      exact ⟨by simp, by decide⟩
    have h3 : (3 : Fin 5) ∈ V(mixedBranchRootedGraph.deleteRoot) := by
      rw [mixedBranchRootedGraph.mem_vertexSet_deleteRoot_iff, mixedBranchRootedGraph_graph,
        mixedBranchRootedGraph_root]
      exact ⟨by simp, by decide⟩
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hdel.reachable h1 h3)
    cases p with
    | @cons _ w _ e hlink _ =>
      rw [mixedBranchRootedGraph.deleteRoot_isLink, mixedBranchRootedGraph_graph,
        mixedBranchRootedGraph_root] at hlink
      have hadj : mixedBranchSimpleGraph.Adj 1 w :=
        (Graph.ofSimpleGraph_adj_iff 1 w).mp hlink.1.adj
      rw [mixedBranchSimpleGraph_adj] at hadj
      have hw0 : w = 0 := by omega
      exact hlink.2.2 hw0
  have hnbr1 : mixedBranchSimpleGraph.neighborFinset 1 = {0} := by
    ext w; rw [SimpleGraph.mem_neighborFinset, mixedBranchSimpleGraph_adj, Finset.mem_singleton]
    omega
  have hnbr2 : mixedBranchSimpleGraph.neighborFinset 2 = {0} := by
    ext w; rw [SimpleGraph.mem_neighborFinset, mixedBranchSimpleGraph_adj, Finset.mem_singleton]
    omega
  have hnbr3 : mixedBranchSimpleGraph.neighborFinset 3 = {0, 4} := by
    ext w; rw [SimpleGraph.mem_neighborFinset, mixedBranchSimpleGraph_adj]
    fin_cases w <;> simp
  have hnbr4 : mixedBranchSimpleGraph.neighborFinset 4 = {0, 3} := by
    ext w; rw [SimpleGraph.mem_neighborFinset, mixedBranchSimpleGraph_adj]
    fin_cases w <;> simp
  have hleafSet : mixedBranchRootedGraph.rootLeafSet = ({1, 2} : Set (Fin 5)) := by
    rw [mixedBranchRootedGraph_def, RootedGraph.rootLeafSet_ofSimpleGraph]
    ext v
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    fin_cases v
    · simp
    · simp [hnbr1]
    · simp [hnbr2]
    · simp [hnbr3]
    · simp [hnbr4]
  have hleafCount : mixedBranchRootedGraph.rootLeafCount = 2 := by
    rw [RootedGraph.rootLeafCount_def, hleafSet, Set.ncard_pair (by decide)]
  have hord : ordX mixedBranchRootedGraph.greedoidTuttePoly = 2 := by
    rw [mixedBranchRootedGraph.ordX_greedoidTuttePoly_eq_rootLeafCount, hleafCount]
  exact ⟨hconn, hnot_del_conn, hleafSet, hleafCount, hord⟩

/-- Complete rooted graph $K_4$ on `Fin 4` rooted at `0` (exercising the odd full-degree regime
with $H \cong K_3$, $s = 3$, $k = 3$, and $m = 3$). -/
def k4RootedGraph : RootedGraph (Fin 4) (Sym2 (Fin 4)) :=
  RootedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4)) 0

/-- Unfolding characterization of `k4RootedGraph`. -/
theorem k4RootedGraph_def :
    k4RootedGraph = RootedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4)) 0 := by
  rw [k4RootedGraph]

@[simp]
theorem k4RootedGraph_graph :
    k4RootedGraph.graph = Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4)) := by
  rw [k4RootedGraph_def, RootedGraph.ofSimpleGraph_graph]

@[simp]
theorem k4RootedGraph_root : k4RootedGraph.root = 0 := by
  rw [k4RootedGraph_def, RootedGraph.ofSimpleGraph_root]

local instance instSimpleK4RootedGraph : k4RootedGraph.graph.Simple := by
  rw [k4RootedGraph_graph]
  infer_instance

local instance instFiniteVertexSetK4RootedGraph : Finite V(k4RootedGraph.graph) := by
  rw [k4RootedGraph_graph, Graph.vertexSet_ofSimpleGraph]
  infer_instance

local instance instFiniteEdgeSetK4RootedGraph : Finite E(k4RootedGraph.graph) :=
  inferInstance

/-- Non-vacuity benchmark on $K_4$ (`k4RootedGraph`): all hypotheses of the odd full-degree case
hold jointly (`Connected`, `deleteRoot.Connected`, `V(deleteRoot).ncard = 3`, `Odd`,
`degree root = 3`), the subleading coefficient `[y^2] T(Γ(K_4); 0, y)` equals `3`,
`¬ IsIsoK2`, `evalXZero ≠ 0`, and `ordX = 0`. -/
theorem k4RootedGraph_benchmark :
    k4RootedGraph.graph.Connected ∧
      k4RootedGraph.deleteRoot.Connected ∧
      V(k4RootedGraph.deleteRoot).ncard = 3 ∧
      Odd V(k4RootedGraph.deleteRoot).ncard ∧
      k4RootedGraph.graph.degree k4RootedGraph.root = V(k4RootedGraph.deleteRoot).ncard ∧
      (evalXZero k4RootedGraph.greedoidTuttePoly).coeff 2 = 3 ∧
      ¬ RootedGraph.IsIsoK2 k4RootedGraph.graph ∧
      evalXZero k4RootedGraph.greedoidTuttePoly ≠ 0 ∧
      ordX k4RootedGraph.greedoidTuttePoly = 0 := by
  have hconn : k4RootedGraph.graph.Connected := by
    rw [k4RootedGraph_graph, Graph.connected_iff_forall_reachable]
    have hreach0 :
        ∀ v : Fin 4, (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).Reachable 0 v := by
      intro v
      by_cases hv : v = 0
      · subst hv
        exact Graph.Reachable.refl (by simp)
      · have hadj : (⊤ : SimpleGraph (Fin 4)).Adj 0 v := Ne.symm hv
        obtain ⟨e, he⟩ := (Graph.ofSimpleGraph_adj_iff 0 v).mpr hadj
        exact he.reachable
    exact ⟨⟨0, by simp⟩, fun a b _ _ ↦ (hreach0 a).symm.trans (hreach0 b)⟩
  have hVH : V(k4RootedGraph.deleteRoot) = (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext v
    rw [k4RootedGraph.mem_vertexSet_deleteRoot_iff, k4RootedGraph_graph, k4RootedGraph_root]
    fin_cases v <;> simp
  have hH_conn : k4RootedGraph.deleteRoot.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    have h1_mem : (1 : Fin 4) ∈ V(k4RootedGraph.deleteRoot) := by rw [hVH]; simp
    have hreach1 : ∀ v ∈ V(k4RootedGraph.deleteRoot), k4RootedGraph.deleteRoot.Reachable 1 v := by
      intro v hv
      by_cases hv1 : v = 1
      · subst hv1
        exact Graph.Reachable.refl h1_mem
      · have hv_root : v ≠ k4RootedGraph.root :=
          (k4RootedGraph.mem_vertexSet_deleteRoot_iff v).mp hv |>.2
        have hlinkG : k4RootedGraph.graph.IsLink s(1, v) 1 v := by
          rw [k4RootedGraph_graph]
          simp [Ne.symm hv1]
        have hlink : k4RootedGraph.deleteRoot.IsLink s(1, v) 1 v :=
          (k4RootedGraph.deleteRoot_isLink s(1, v) 1 v).mpr
            ⟨hlinkG, by rw [k4RootedGraph_root]; decide, hv_root⟩
        exact hlink.reachable
    exact ⟨⟨1, h1_mem⟩, fun a b ha hb ↦ (hreach1 a ha).symm.trans (hreach1 b hb)⟩
  have hs3 : V(k4RootedGraph.deleteRoot).ncard = 3 := by
    rw [hVH, Set.ncard_coe_finset]
    decide
  have hodd : Odd V(k4RootedGraph.deleteRoot).ncard := by
    rw [hs3]
    exact ⟨1, rfl⟩
  have hdeg : k4RootedGraph.graph.degree k4RootedGraph.root = 3 := by
    rw [k4RootedGraph_graph, k4RootedGraph_root, Graph.degree_ofSimpleGraph]
    decide
  have hdeg_eq : k4RootedGraph.graph.degree k4RootedGraph.root =
      V(k4RootedGraph.deleteRoot).ncard := by
    rw [hdeg, hs3]
  have hEH : E(k4RootedGraph.deleteRoot) =
      (({s(1, 2), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) := by
    ext e
    constructor
    · intro he
      obtain ⟨x, y, hxy⟩ := k4RootedGraph.deleteRoot.exists_isLink_of_mem_edgeSet he
      rw [k4RootedGraph.deleteRoot_isLink, k4RootedGraph_graph, k4RootedGraph_root] at hxy
      rcases hxy with ⟨hxyG, hx0, hy0⟩
      rw [Graph.ofSimpleGraph_isLink] at hxyG
      rcases hxyG with ⟨rfl, hne⟩
      fin_cases x <;> fin_cases y <;> simp_all [Sym2.eq_swap]
    · intro he
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact ((k4RootedGraph.deleteRoot_isLink s(1, 2) 1 2).mpr
          ⟨by rw [k4RootedGraph_graph]; simp, by simp, by simp⟩).edge_mem
      · exact ((k4RootedGraph.deleteRoot_isLink s(1, 3) 1 3).mpr
          ⟨by rw [k4RootedGraph_graph]; simp, by simp, by simp⟩).edge_mem
      · exact ((k4RootedGraph.deleteRoot_isLink s(2, 3) 2 3).mpr
          ⟨by rw [k4RootedGraph_graph]; simp, by simp, by simp⟩).edge_mem
  have hm3 : E(k4RootedGraph.deleteRoot).ncard = 3 := by
    rw [hEH, Set.ncard_coe_finset]
    decide
  have hcoeff2 : (evalXZero k4RootedGraph.greedoidTuttePoly).coeff 2 = 3 := by
    have hc := k4RootedGraph.coeff_sub_one_evalXZero_greedoidTuttePoly_of_degree_root_eq_odd
      hconn hH_conn (by omega) hdeg_eq hodd
    rw [hm3, hs3] at hc
    exact hc
  have heval_ne : evalXZero k4RootedGraph.greedoidTuttePoly ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff2
    omega
  have hnotK2 : ¬ RootedGraph.IsIsoK2 k4RootedGraph.graph :=
    (k4RootedGraph.evalXZero_greedoidTuttePoly_eq_zero_iff_isIsoK2 hconn hH_conn).not.mp heval_ne
  have hord0 : ordX k4RootedGraph.greedoidTuttePoly = 0 :=
    k4RootedGraph.ordX_greedoidTuttePoly_eq_zero_of_not_isIsoK2 hconn hH_conn hnotK2
  exact ⟨hconn, hH_conn, hs3, hodd, hdeg_eq, hcoeff2, hnotK2, heval_ne, hord0⟩

end Benchmarks

end Papers.arxiv_2608_20843
