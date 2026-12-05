module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Cames van Batenburg and Samuel Korsky,
   "Asymptotically attaining the Moore bound", arXiv:2608.03965 (v1),
   https://arxiv.org/abs/2608.03965. Original paper copyright (c) 2026 Wouter Cames van Batenburg
   and Samuel Korsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.MooreBound
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-!
# Extremal Degree-Diameter Bounds and Closed Bipartite Double Covers

This module formalizes the extremal graph-theoretic quantities, Moore upper bounds, and
line-graph diameter reduction from Wouter Cames van Batenburg and Samuel Korsky,
*Asymptotically attaining the Moore bound* (`arXiv:2608.03965v1`), under standard Lean axioms:

1. **Moore upper bound and asymptotic expansion**: breadth-first sphere counting bounds the order
   of any finite graph of maximum degree at most $d$ and extended diameter at most $k$ by
   $M(d, k) = 1 + d \sum_{j=0}^{k-1} (d - 1)^j$, together with polynomial upper bounds and the
   asymptotic estimate $M(d, k) - d^k = O_k(d^{k-1})$ as $d \to \infty$.
2. **Extremal vertex order $n_k(d)$**: definition of `SimpleGraph.maxOrderDegDiam` as the supremum
   of $|V(G)|$ over finite simple graphs with $\Delta(G) \le d$ and $\mathrm{ediam}(G) \le k$,
   attainment of the maximum, universe-polymorphic upper bounds via graph isomorphisms onto
   `Fin n`, the Moore upper bound $n_k(d) \le M(d, k)$, and exact evaluation $n_1(d) = d + 1$.
3. **Extremal edge count $h_\ell(d) - 1$ for bounded line-graph diameter**: line-graph degree and
   Moore edge bounds, definition of `SimpleGraph.maxEdgesDegLineDiam` and
   `SimpleGraph.lineDiamEdgeBound`, attainment of the maximum, and universe-polymorphic edge
   bounds via `SimpleGraph.Iso.lineGraph`.
4. **Closed-neighborhood bipartite double cover $B(H)$ and line-graph diameter reduction**:
   definition of `SimpleGraph.closedBipartiteDoubleCover` on `V ⊕ V`, bipartiteness, vertex
   degrees, regularity, maximum degree, edge count, and the diameter bound
   $\mathrm{ediam}(L(B(H))) \le \mathrm{ediam}(H) + 1$ (and its `ℕ`-valued `diam` counterpart).

## Main declarations

- **Moore upper bound and polynomial estimates**:
  - `SimpleGraph.card_le_mooreBoundOdd_of_forall_degree_le`,
    `SimpleGraph.card_le_mooreBoundOdd_of_ediam_le`.
  - `SimpleGraph.mooreBoundOdd_le_pow_add`, `SimpleGraph.mooreBoundOdd_le_add_one_pow`,
    `SimpleGraph.isBigO_mooreBoundOdd_sub_pow`.
- **Extremal vertex order $n_k(d)$**:
  - `SimpleGraph.maxOrderDegDiamSet`, `SimpleGraph.maxOrderDegDiamSet_def`,
    `SimpleGraph.mem_maxOrderDegDiamSet_iff`, `SimpleGraph.maxOrderDegDiam`,
    `SimpleGraph.maxOrderDegDiam_def`.
  - `SimpleGraph.one_mem_maxOrderDegDiamSet`, `SimpleGraph.bddAbove_maxOrderDegDiamSet`,
    `SimpleGraph.isGreatest_maxOrderDegDiam`.
  - `SimpleGraph.card_le_maxOrderDegDiam`,
    `SimpleGraph.card_le_maxOrderDegDiam_of_forall_degree_le`,
    `SimpleGraph.maxOrderDegDiam_le_mooreBoundOdd`, `SimpleGraph.one_le_maxOrderDegDiam`,
    `SimpleGraph.maxOrderDegDiam_one_left`.
- **Extremal edge count $h_\ell(d)$ for bounded line-graph diameter**:
  - `SimpleGraph.degree_lineGraph_le_two_mul_maxDegree`,
    `SimpleGraph.card_edgeFinset_le_mooreBoundOdd_of_ediam_lineGraph_le`.
  - `SimpleGraph.maxEdgesDegLineDiamSet`, `SimpleGraph.maxEdgesDegLineDiamSet_def`,
    `SimpleGraph.mem_maxEdgesDegLineDiamSet_iff`, `SimpleGraph.maxEdgesDegLineDiam`,
    `SimpleGraph.maxEdgesDegLineDiam_def`, `SimpleGraph.lineDiamEdgeBound`,
    `SimpleGraph.lineDiamEdgeBound_def`, `SimpleGraph.lineDiamEdgeBound_sub_one`.
  - `SimpleGraph.zero_mem_maxEdgesDegLineDiamSet`,
    `SimpleGraph.bddAbove_maxEdgesDegLineDiamSet`,
    `SimpleGraph.isGreatest_maxEdgesDegLineDiam`.
  - `SimpleGraph.card_edgeFinset_le_maxEdgesDegLineDiam`,
    `SimpleGraph.card_edgeFinset_add_one_le_lineDiamEdgeBound`,
    `SimpleGraph.maxEdgesDegLineDiam_le_mooreBoundOdd`.
- **Closed-neighborhood bipartite double cover $B(H)$ and line-graph diameter bound**:
  - `SimpleGraph.closedBipartiteDoubleCover`, `SimpleGraph.closedBipartiteDoubleCover_def`,
    `SimpleGraph.closedBipartiteDoubleCover_adj_inl_inr`,
    `SimpleGraph.closedBipartiteDoubleCover_adj_inr_inl`,
    `SimpleGraph.not_closedBipartiteDoubleCover_adj_inl_inl`,
    `SimpleGraph.not_closedBipartiteDoubleCover_adj_inr_inr`,
    `SimpleGraph.instDecidableRelClosedBipartiteDoubleCoverAdj`,
    `SimpleGraph.isBipartite_closedBipartiteDoubleCover`.
  - `SimpleGraph.degree_closedBipartiteDoubleCover_inl`,
    `SimpleGraph.degree_closedBipartiteDoubleCover_inr`,
    `SimpleGraph.IsRegularOfDegree.closedBipartiteDoubleCover`,
    `SimpleGraph.maxDegree_closedBipartiteDoubleCover`,
    `SimpleGraph.card_edgeFinset_closedBipartiteDoubleCover_eq_sum`,
    `SimpleGraph.IsRegularOfDegree.card_edgeFinset_closedBipartiteDoubleCover`.
  - `SimpleGraph.ediam_lineGraph_closedBipartiteDoubleCover_le`,
    `SimpleGraph.diam_lineGraph_closedBipartiteDoubleCover_le`.

## Source correspondence

`degree_diameter_CamesvanBatenburg_Korsky_version4august2026.tex`
(`arXiv:2608.03965v1`):
- Section 1, `\eqref{eq:nkd}` (`lines 128–130`): `SimpleGraph.maxOrderDegDiamSet`,
  `SimpleGraph.maxOrderDegDiam`, `SimpleGraph.isGreatest_maxOrderDegDiam`,
  `SimpleGraph.card_le_maxOrderDegDiam`, `SimpleGraph.card_le_maxOrderDegDiam_of_forall_degree_le`,
  `SimpleGraph.one_le_maxOrderDegDiam`, `SimpleGraph.maxOrderDegDiam_one_left`.
- Section 1, `\eqref{eq:moore}` (`lines 131–135`):
  `SimpleGraph.card_le_mooreBoundOdd_of_forall_degree_le`,
  `SimpleGraph.card_le_mooreBoundOdd_of_ediam_le`, `SimpleGraph.maxOrderDegDiam_le_mooreBoundOdd`,
  `SimpleGraph.mooreBoundOdd_le_pow_add`, `SimpleGraph.mooreBoundOdd_le_add_one_pow`,
  `SimpleGraph.isBigO_mooreBoundOdd_sub_pow`.
- Section 1, `\eqref{eq:hell}` (`lines 161–164`):
  `SimpleGraph.degree_lineGraph_le_two_mul_maxDegree`,
  `SimpleGraph.card_edgeFinset_le_mooreBoundOdd_of_ediam_lineGraph_le`,
  `SimpleGraph.maxEdgesDegLineDiamSet`, `SimpleGraph.maxEdgesDegLineDiam`,
  `SimpleGraph.lineDiamEdgeBound`, `SimpleGraph.lineDiamEdgeBound_sub_one`,
  `SimpleGraph.isGreatest_maxEdgesDegLineDiam`,
  `SimpleGraph.card_edgeFinset_le_maxEdgesDegLineDiam`,
  `SimpleGraph.card_edgeFinset_add_one_le_lineDiamEdgeBound`,
  `SimpleGraph.maxEdgesDegLineDiam_le_mooreBoundOdd`.
- Section 4, `B(H)` and Lemma 4.1 (`\label{lem:edge-reduction}`, `lines 360–377` and
  `lines 382–389`): `SimpleGraph.closedBipartiteDoubleCover`,
  `SimpleGraph.isBipartite_closedBipartiteDoubleCover`,
  `SimpleGraph.degree_closedBipartiteDoubleCover_inl`,
  `SimpleGraph.degree_closedBipartiteDoubleCover_inr`,
  `SimpleGraph.IsRegularOfDegree.closedBipartiteDoubleCover`,
  `SimpleGraph.maxDegree_closedBipartiteDoubleCover`,
  `SimpleGraph.card_edgeFinset_closedBipartiteDoubleCover_eq_sum`,
  `SimpleGraph.IsRegularOfDegree.card_edgeFinset_closedBipartiteDoubleCover`,
  `SimpleGraph.ediam_lineGraph_closedBipartiteDoubleCover_le`,
  `SimpleGraph.diam_lineGraph_closedBipartiteDoubleCover_le`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2608_03965

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Moore Upper Bound and Polynomial Estimates -/

section MooreUpperBound

/-- Distance sphere `{v : V | G.edist u v = j}` around a base vertex `u` in a finite graph. -/
private noncomputable def distSphere {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V)
    (j : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ G.edist u v = j

private lemma mem_distSphere {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V} {j : ℕ} :
    v ∈ distSphere G u j ↔ G.edist u v = j := by
  classical simp [distSphere]

private lemma disjoint_distSphere {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) {i j : ℕ}
    (hij : i ≠ j) : Disjoint (distSphere G u i) (distSphere G u j) := by
  rw [Finset.disjoint_left]
  intro v hi hj
  rw [mem_distSphere] at hi hj
  exact hij (Nat.cast_injective (hi.symm.trans hj))

private lemma card_distSphere_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    #(distSphere G u 0) = 1 := by
  classical
  have heq : distSphere G u 0 = {u} := by
    ext v
    simp only [mem_distSphere, Nat.cast_zero, edist_eq_zero_iff, Finset.mem_singleton]
    exact eq_comm
  rw [heq, Finset.card_singleton]

private lemma card_distSphere_one_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] (u : V) :
    #(distSphere G u 1) ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree u]
  refine Finset.card_le_card fun v hv ↦ ?_
  rw [mem_distSphere, Nat.cast_one, edist_eq_one_iff_adj] at hv
  exact (G.mem_neighborFinset u v).mpr hv

private lemma card_distSphere_succ_succ_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {d : ℕ} (hd : ∀ v : V, G.degree v ≤ d) (u : V) (m : ℕ) :
    #(distSphere G u (m + 2)) ≤ (d - 1) * #(distSphere G u (m + 1)) := by
  classical
  let fwd : V → Finset V := fun v ↦ G.neighborFinset v ∩ distSphere G u (m + 2)
  have hsub : distSphere G u (m + 2) ⊆ (distSphere G u (m + 1)).biUnion fwd := by
    intro w hw
    have hwed : G.edist u w = (m + 2 : ℕ) := mem_distSphere.mp hw
    obtain ⟨pw, hpw⟩ := exists_walk_of_edist_eq_coe hwed
    have hrev_len : pw.reverse.length = m + 2 := by rw [Walk.length_reverse, hpw]
    cases hr : pw.reverse with
    | nil => simp [hr] at hrev_len
    | @cons _ v _ hadj_wv qw =>
      simp only [hr, Walk.length_cons] at hrev_len
      have hqw : qw.length = m + 1 := by omega
      have hed_le : G.edist u v ≤ (m + 1 : ℕ) := by
        calc G.edist u v ≤ qw.reverse.length := qw.reverse.edist_le
          _ = (m + 1 : ℕ) := by rw [Walk.length_reverse, hqw]
      have hed_ge : ((m + 1 : ℕ) : ℕ∞) ≤ G.edist u v := by
        have htri : G.edist u w ≤ G.edist u v + G.edist v w := G.edist_triangle
        have hvw : G.edist v w = 1 := edist_eq_one_iff_adj.mpr hadj_wv.symm
        rw [hwed, hvw] at htri
        by_cases htop : G.edist u v = ⊤
        · simp [htop]
        · rw [← ENat.natCast_toNat htop] at htri ⊢
          have htri' : m + 2 ≤ (G.edist u v).toNat + 1 := by exact_mod_cast htri
          exact_mod_cast Nat.le_of_succ_le_succ htri'
      have hv_mem : v ∈ distSphere G u (m + 1) :=
        mem_distSphere.mpr (le_antisymm hed_le hed_ge)
      refine Finset.mem_biUnion.mpr ⟨v, hv_mem, Finset.mem_inter.mpr ⟨?_, hw⟩⟩
      exact (G.mem_neighborFinset v w).mpr hadj_wv.symm
  have hcard_fwd : ∀ v ∈ distSphere G u (m + 1), #(fwd v) ≤ d - 1 := by
    intro v hv
    have hved : G.edist u v = (m + 1 : ℕ) := mem_distSphere.mp hv
    obtain ⟨pv, hpv⟩ := exists_walk_of_edist_eq_coe hved
    have hrev_len : pv.reverse.length = m + 1 := by rw [Walk.length_reverse, hpv]
    cases hr : pv.reverse with
    | nil => simp [hr] at hrev_len
    | @cons _ u' _ hadj_vu' qv =>
      simp only [hr, Walk.length_cons] at hrev_len
      have hqv : qv.length = m := by omega
      have hu'_mem : u' ∈ G.neighborFinset v := (G.mem_neighborFinset v u').mpr hadj_vu'
      have hu'_not_sph : u' ∉ distSphere G u (m + 2) := fun hu's ↦ by
        have hed1 : G.edist u u' = (m + 2 : ℕ) := mem_distSphere.mp hu's
        have hed2 : G.edist u u' ≤ (m : ℕ) := by
          calc G.edist u u' ≤ qv.reverse.length := qv.reverse.edist_le
            _ = (m : ℕ) := by rw [Walk.length_reverse, hqv]
        rw [hed1] at hed2
        exact absurd (Nat.cast_le.mp hed2) (by omega)
      have hsub_erase : fwd v ⊆ (G.neighborFinset v).erase u' := by
        intro x hx
        obtain ⟨hxn, hxs⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_erase.mpr ⟨fun hxu ↦ hu'_not_sph (hxu ▸ hxs), hxn⟩
      calc #(fwd v)
        _ ≤ #((G.neighborFinset v).erase u') := Finset.card_le_card hsub_erase
        _ = #(G.neighborFinset v) - 1 := Finset.card_erase_of_mem hu'_mem
        _ = G.degree v - 1 := by rw [G.card_neighborFinset_eq_degree v]
        _ ≤ d - 1 := Nat.sub_le_sub_right (hd v) 1
  calc #(distSphere G u (m + 2))
    _ ≤ #((distSphere G u (m + 1)).biUnion fwd) := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ distSphere G u (m + 1), #(fwd v) := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ distSphere G u (m + 1), (d - 1) := Finset.sum_le_sum hcard_fwd
    _ = (d - 1) * #(distSphere G u (m + 1)) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_distSphere_succ_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {d : ℕ} (hd : ∀ v : V, G.degree v ≤ d) (u : V) (m : ℕ) :
    #(distSphere G u (m + 1)) ≤ d * (d - 1) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, mul_one]
    exact (card_distSphere_one_le G u).trans (hd u)
  | succ m ih =>
    calc #(distSphere G u (m + 2))
      _ ≤ (d - 1) * #(distSphere G u (m + 1)) := card_distSphere_succ_succ_le G hd u m
      _ ≤ (d - 1) * (d * (d - 1) ^ m) := Nat.mul_le_mul_left (d - 1) ih
      _ = d * (d - 1) ^ (m + 1) := by rw [pow_succ']; ring

/-- **Moore upper bound** from vertex degree bounds: every finite simple graph `G` with all vertex
degrees at most `d` and extended diameter at most `k` has at most `mooreBoundOdd d k` vertices. -/
theorem card_le_mooreBoundOdd_of_forall_degree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {d k : ℕ} (hd : ∀ v : V, G.degree v ≤ d) (hk : G.ediam ≤ k) :
    Fintype.card V ≤ mooreBoundOdd d k := by
  classical
  cases isEmpty_or_nonempty V with
  | inl _ =>
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _
  | inr hne =>
    obtain ⟨u⟩ := hne
    have huniv : (Finset.univ : Finset V) = (Finset.range (k + 1)).biUnion (distSphere G u) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, mem_distSphere, true_iff]
      have hed : G.edist u v ≤ k := edist_le_ediam.trans hk
      have htop : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hed
      refine ⟨(G.edist u v).toNat, ?_, (ENat.natCast_toNat htop).symm⟩
      have hle : (G.edist u v).toNat ≤ k := by
        rw [← ENat.natCast_le_natCast, ENat.natCast_toNat htop]
        exact hed
      omega
    have hdisj : (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint (distSphere G u) :=
      fun _ _ _ _ hij ↦ disjoint_distSphere G u hij
    have hcard : Fintype.card V = 1 + ∑ m ∈ Finset.range k, #(distSphere G u (m + 1)) := by
      rw [← Finset.card_univ, huniv, Finset.card_biUnion hdisj, Finset.sum_range_succ',
        card_distSphere_zero G u, add_comm]
    rw [hcard, mooreBoundOdd_def, Finset.mul_sum]
    exact Nat.add_le_add_left
      (Finset.sum_le_sum fun m _ ↦ card_distSphere_succ_le G hd u m) 1

/-- **Moore upper bound** from `maxDegree`: every finite simple graph `G` with `G.maxDegree ≤ d`
and `G.ediam ≤ k` has at most `mooreBoundOdd d k` vertices. -/
theorem card_le_mooreBoundOdd_of_ediam_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d k : ℕ} (hd : G.maxDegree ≤ d) (hk : G.ediam ≤ k) :
    Fintype.card V ≤ mooreBoundOdd d k :=
  card_le_mooreBoundOdd_of_forall_degree_le G (fun v ↦ (G.degree_le_maxDegree v).trans hd) hk

/-- For positive integers `d` and `k`, the Moore bound satisfies
`mooreBoundOdd d k ≤ d ^ k + k * d ^ (k - 1)`. -/
theorem mooreBoundOdd_le_pow_add {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    mooreBoundOdd d k ≤ d ^ k + k * d ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    rw [mooreBoundOdd_one_right]
    simp
    omega
  | succ m ih =>
    rw [mooreBoundOdd_succ]
    have h1 : d * (d - 1) ^ (m + 1) ≤ (d - 1) * d ^ (m + 1) := by
      calc d * (d - 1) ^ (m + 1)
        _ = d * ((d - 1) * (d - 1) ^ m) := by rw [pow_succ']
        _ ≤ d * ((d - 1) * d ^ m) :=
            Nat.mul_le_mul_left d
              (Nat.mul_le_mul_left (d - 1) (Nat.pow_le_pow_left (Nat.sub_le d 1) m))
        _ = (d - 1) * d ^ (m + 1) := by rw [pow_succ']; ring
    have h2 : d ^ (m + 1) + (d - 1) * d ^ (m + 1) = d ^ (m + 1 + 1) := by
      calc d ^ (m + 1) + (d - 1) * d ^ (m + 1)
        _ = (1 + (d - 1)) * d ^ (m + 1) := by ring
        _ = d * d ^ (m + 1) := by rw [show 1 + (d - 1) = d by omega]
        _ = d ^ (m + 1 + 1) := (pow_succ' d (m + 1)).symm
    have h3 : (m + 1) * d ^ m ≤ (m + 1 + 1) * d ^ (m + 1) := by
      calc (m + 1) * d ^ m
        _ ≤ (m + 1) * d ^ (m + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (Nat.le_succ m))
        _ ≤ (m + 1 + 1) * d ^ (m + 1) := Nat.mul_le_mul_right _ (Nat.le_succ (m + 1))
    have ih' := ih (Nat.succ_pos m)
    omega

/-- Crude uniform polynomial bound `mooreBoundOdd d k ≤ (d + 1) ^ k` valid for all `d, k : ℕ`. -/
theorem mooreBoundOdd_le_add_one_pow (d k : ℕ) : mooreBoundOdd d k ≤ (d + 1) ^ k := by
  induction k with
  | zero => simp
  | succ t ih =>
    rw [mooreBoundOdd_succ, pow_succ']
    have hpow : (d - 1) ^ t ≤ (d + 1) ^ t := Nat.pow_le_pow_left (by omega) t
    calc mooreBoundOdd d t + d * (d - 1) ^ t
      _ ≤ (d + 1) ^ t + d * (d + 1) ^ t := Nat.add_le_add ih (Nat.mul_le_mul_left d hpow)
      _ = (d + 1) * (d + 1) ^ t := by ring

private lemma pow_le_mul_sub_one_pow_add {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    d ^ (m + 1) ≤ d * (d - 1) ^ m + m * d ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : (d - 1) * d ^ (m + 1) ≤ d * (d - 1) ^ (m + 1) + m * d ^ (m + 1) := by
      calc (d - 1) * d ^ (m + 1)
        _ ≤ (d - 1) * (d * (d - 1) ^ m + m * d ^ m) := Nat.mul_le_mul_left (d - 1) ih
        _ = d * (d - 1) ^ (m + 1) + m * ((d - 1) * d ^ m) := by rw [pow_succ']; ring
        _ ≤ d * (d - 1) ^ (m + 1) + m * (d * d ^ m) :=
            Nat.add_le_add_left
              (Nat.mul_le_mul_left m (Nat.mul_le_mul_right (d ^ m) (Nat.sub_le d 1))) _
        _ = d * (d - 1) ^ (m + 1) + m * d ^ (m + 1) := by rw [← pow_succ']
    have hsplit : (d - 1) * d ^ (m + 1) + d ^ (m + 1) = d ^ (m + 2) := by
      calc (d - 1) * d ^ (m + 1) + d ^ (m + 1)
        _ = ((d - 1) + 1) * d ^ (m + 1) := by ring
        _ = d * d ^ (m + 1) := by rw [show d - 1 + 1 = d by omega]
        _ = d ^ (m + 2) := (pow_succ' d (m + 1)).symm
    calc d ^ (m + 2)
      _ = (d - 1) * d ^ (m + 1) + d ^ (m + 1) := hsplit.symm
      _ ≤ d * (d - 1) ^ (m + 1) + m * d ^ (m + 1) + d ^ (m + 1) :=
          Nat.add_le_add_right hmul (d ^ (m + 1))
      _ = d * (d - 1) ^ (m + 1) + (m + 1) * d ^ (m + 1) := by ring

/-- Asymptotic expansion error of the Moore bound: for fixed `k ≥ 1`,
`mooreBoundOdd d k - d ^ k = O(d ^ (k - 1))` as `d → ∞`. -/
theorem isBigO_mooreBoundOdd_sub_pow (k : ℕ) (hk : 1 ≤ k) :
    (fun d : ℕ ↦ (mooreBoundOdd d k : ℝ) - (d : ℝ) ^ k) =O[Filter.atTop]
      (fun d : ℕ ↦ (d : ℝ) ^ (k - 1)) := by
  refine Asymptotics.IsBigO.of_bound (k : ℝ) ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun d hd ↦ ?_⟩
  have hup_nat : mooreBoundOdd d k ≤ d ^ k + k * d ^ (k - 1) := mooreBoundOdd_le_pow_add hd hk
  have hlow_nat : d ^ k ≤ mooreBoundOdd d k + k * d ^ (k - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hterm : d * (d - 1) ^ m ≤ mooreBoundOdd d (m + 1) := by
      rw [mooreBoundOdd_succ]
      omega
    have hpow := pow_le_mul_sub_one_pow_add hd m
    have hm : m * d ^ m ≤ (m + 1) * d ^ m :=
      Nat.mul_le_mul_right (d ^ m) (Nat.le_succ m)
    omega
  have hup : (mooreBoundOdd d k : ℝ) - (d : ℝ) ^ k ≤ (k : ℝ) * (d : ℝ) ^ (k - 1) := by
    have hcast : (mooreBoundOdd d k : ℝ) ≤ (d : ℝ) ^ k + (k : ℝ) * (d : ℝ) ^ (k - 1) := by
      exact_mod_cast hup_nat
    linarith
  have hlow : -((k : ℝ) * (d : ℝ) ^ (k - 1)) ≤ (mooreBoundOdd d k : ℝ) - (d : ℝ) ^ k := by
    have hcast : (d : ℝ) ^ k ≤ (mooreBoundOdd d k : ℝ) + (k : ℝ) * (d : ℝ) ^ (k - 1) := by
      exact_mod_cast hlow_nat
    linarith
  have hnonneg : (0 : ℝ) ≤ (d : ℝ) ^ (k - 1) := pow_nonneg (Nat.cast_nonneg d) (k - 1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact abs_le.mpr ⟨hlow, hup⟩

end MooreUpperBound

/-! ### 2. Extremal Vertex Order $n_k(d)$ -/

section MaxOrderDegDiam

private lemma ediam_eq_of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') : G.ediam = G'.ediam := by
  refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) (ediam_le_of_edist_le fun u v ↦ ?_)
  · rw [← f.edist_eq u v]
    exact edist_le_ediam
  · rw [← f.symm.edist_eq u v]
    exact edist_le_ediam

/-- The set of orders `|V(G)|` of finite simple graphs `G` of maximum degree at most `d` and
extended diameter at most `k`. -/
def maxOrderDegDiamSet (k d : ℕ) : Set ℕ :=
  {n : ℕ | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    G.maxDegree ≤ d ∧ G.ediam ≤ k ∧ Fintype.card V = n}

/-- Definitional unfolding of `SimpleGraph.maxOrderDegDiamSet`. -/
theorem maxOrderDegDiamSet_def (k d : ℕ) :
    maxOrderDegDiamSet k d =
      {n : ℕ | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        G.maxDegree ≤ d ∧ G.ediam ≤ k ∧ Fintype.card V = n} :=
  rfl

@[simp, grind =]
theorem mem_maxOrderDegDiamSet_iff {k d n : ℕ} :
    n ∈ maxOrderDegDiamSet k d ↔
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        G.maxDegree ≤ d ∧ G.ediam ≤ k ∧ Fintype.card V = n :=
  Iff.rfl

/-- The extremal degree-diameter vertex order $n_k(d)$, defined as the supremum of `|V(G)|` over
all finite simple graphs `G` with `G.maxDegree ≤ d` and `G.ediam ≤ k`. -/
noncomputable def maxOrderDegDiam (k d : ℕ) : ℕ :=
  sSup (maxOrderDegDiamSet k d)

/-- Definitional unfolding of `SimpleGraph.maxOrderDegDiam`. -/
theorem maxOrderDegDiam_def (k d : ℕ) :
    maxOrderDegDiam k d = sSup (maxOrderDegDiamSet k d) :=
  rfl

/-- The singleton graph witnesses `1 ∈ maxOrderDegDiamSet k d` for all `k, d : ℕ`. -/
theorem one_mem_maxOrderDegDiamSet (k d : ℕ) : 1 ∈ maxOrderDegDiamSet k d :=
  ⟨Fin 1, inferInstance, ⊥, inferInstance, by simp, by simp [ediam_eq_zero_of_subsingleton],
    by simp⟩

/-- The set `maxOrderDegDiamSet k d` is bounded above by `mooreBoundOdd d k`. -/
theorem bddAbove_maxOrderDegDiamSet (k d : ℕ) : BddAbove (maxOrderDegDiamSet k d) := by
  refine ⟨mooreBoundOdd d k, ?_⟩
  rintro n ⟨V, _, G, _, hd, hk, rfl⟩
  exact card_le_mooreBoundOdd_of_ediam_le G hd hk

/-- `maxOrderDegDiam k d` is the greatest element of `maxOrderDegDiamSet k d`. -/
theorem isGreatest_maxOrderDegDiam (k d : ℕ) :
    IsGreatest (maxOrderDegDiamSet k d) (maxOrderDegDiam k d) :=
  ⟨Nat.sSup_mem ⟨1, one_mem_maxOrderDegDiamSet k d⟩ (bddAbove_maxOrderDegDiamSet k d),
    fun _ hn ↦ le_csSup (bddAbove_maxOrderDegDiamSet k d) hn⟩

/-- Every finite simple graph `G` (in any universe) with `G.maxDegree ≤ d` and `G.ediam ≤ k` has at
most `maxOrderDegDiam k d` vertices. -/
theorem card_le_maxOrderDegDiam {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k d : ℕ} (hd : G.maxDegree ≤ d) (hk : G.ediam ≤ k) :
    Fintype.card V ≤ maxOrderDegDiam k d := by
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.overFin rfl
  let iso : G ≃g G' := G.overFinIso rfl
  let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
  refine (isGreatest_maxOrderDegDiam k d).2 ⟨Fin (Fintype.card V), inferInstance, G',
    inferInstance, ?_, ?_, Fintype.card_fin _⟩
  · exact iso.maxDegree_eq.symm.trans_le hd
  · exact (ediam_eq_of_iso iso).symm.trans_le hk

/-- Every finite simple graph `G` (in any universe) with all vertex degrees at most `d` and
`G.ediam ≤ k` has at most `maxOrderDegDiam k d` vertices. -/
theorem card_le_maxOrderDegDiam_of_forall_degree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {k d : ℕ} (hd : ∀ v : V, G.degree v ≤ d) (hk : G.ediam ≤ k) :
    Fintype.card V ≤ maxOrderDegDiam k d := by
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.overFin rfl
  let iso : G ≃g G' := G.overFinIso rfl
  let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
  have hmax : G'.maxDegree ≤ d := by
    refine maxDegree_le_of_forall_degree_le _ d fun w ↦ ?_
    rw [← iso.symm.degree_eq w]
    exact hd (iso.symm w)
  have hcard := card_le_maxOrderDegDiam G' hmax ((ediam_eq_of_iso iso).symm.trans_le hk)
  rwa [Fintype.card_fin] at hcard

/-- The extremal degree-diameter order satisfies `maxOrderDegDiam k d ≤ mooreBoundOdd d k`. -/
theorem maxOrderDegDiam_le_mooreBoundOdd (k d : ℕ) :
    maxOrderDegDiam k d ≤ mooreBoundOdd d k := by
  obtain ⟨V, _, G, _, hd, hk, hcard⟩ := (isGreatest_maxOrderDegDiam k d).1
  rw [← hcard]
  exact card_le_mooreBoundOdd_of_ediam_le G hd hk

/-- For all `k, d : ℕ`, `1 ≤ maxOrderDegDiam k d`. -/
theorem one_le_maxOrderDegDiam (k d : ℕ) : 1 ≤ maxOrderDegDiam k d :=
  (isGreatest_maxOrderDegDiam k d).2 (one_mem_maxOrderDegDiamSet k d)

/-- At diameter `1`, the extremal order is `maxOrderDegDiam 1 d = d + 1`, attained by the complete
graph on `d + 1` vertices. -/
theorem maxOrderDegDiam_one_left (d : ℕ) : maxOrderDegDiam 1 d = d + 1 := by
  refine le_antisymm ?_ ?_
  · calc maxOrderDegDiam 1 d
      _ ≤ mooreBoundOdd d 1 := maxOrderDegDiam_le_mooreBoundOdd 1 d
      _ = d + 1 := by rw [mooreBoundOdd_one_right, add_comm]
  · have hmax : (⊤ : SimpleGraph (Fin (d + 1))).maxDegree ≤ d := by simp
    have hediam : (⊤ : SimpleGraph (Fin (d + 1))).ediam ≤ (1 : ℕ) := by
      refine ediam_le_of_edist_le fun u v ↦ ?_
      by_cases h : u = v <;> simp [h, edist_top_of_ne]
    simpa using card_le_maxOrderDegDiam (⊤ : SimpleGraph (Fin (d + 1))) hmax hediam

end MaxOrderDegDiam

/-! ### 3. Extremal Edge Count $h_\ell(d)$ for Bounded Line-Graph Diameter -/

section MaxEdgesDegLineDiam

/-- Every vertex of the line graph `G.lineGraph` of a finite simple graph `G` has degree at most
`2 * G.maxDegree`. -/
theorem degree_lineGraph_le_two_mul_maxDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [G.lineGraph.LocallyFinite] (e : G.edgeSet) :
    G.lineGraph.degree e ≤ 2 * G.maxDegree := by
  classical
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with | _ u v =>
  have hinj : Function.Injective (Subtype.val : G.edgeSet → Sym2 V) := Subtype.val_injective
  have hsub : (G.lineGraph.neighborFinset ⟨s(u, v), he⟩).image Subtype.val ⊆
      G.incidenceFinset u ∪ G.incidenceFinset v := by
    intro x hx
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hx
    rw [mem_neighborFinset, lineGraph_adj_iff_exists] at he'
    obtain ⟨_, w, hw1, hw2⟩ := he'
    rcases Sym2.mem_iff.mp hw1 with rfl | rfl
    · exact Finset.mem_union_left _ (G.mem_incidenceFinset.mpr ⟨e'.prop, hw2⟩)
    · exact Finset.mem_union_right _ (G.mem_incidenceFinset.mpr ⟨e'.prop, hw2⟩)
  calc G.lineGraph.degree ⟨s(u, v), he⟩
    _ = #(G.lineGraph.neighborFinset ⟨s(u, v), he⟩) :=
        (G.lineGraph.card_neighborFinset_eq_degree _).symm
    _ = #((G.lineGraph.neighborFinset ⟨s(u, v), he⟩).image Subtype.val) :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ #(G.incidenceFinset u ∪ G.incidenceFinset v) := Finset.card_le_card hsub
    _ ≤ #(G.incidenceFinset u) + #(G.incidenceFinset v) := Finset.card_union_le _ _
    _ = G.degree u + G.degree v := by
        rw [G.card_incidenceFinset_eq_degree u, G.card_incidenceFinset_eq_degree v]
    _ ≤ G.maxDegree + G.maxDegree :=
        Nat.add_le_add (G.degree_le_maxDegree u) (G.degree_le_maxDegree v)
    _ = 2 * G.maxDegree := (two_mul _).symm

/-- Every finite simple graph `G` with `G.maxDegree ≤ d` and `G.lineGraph.ediam ≤ ℓ` has at most
`mooreBoundOdd (2 * d) ℓ` edges. -/
theorem card_edgeFinset_le_mooreBoundOdd_of_ediam_lineGraph_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ d : ℕ} (hd : G.maxDegree ≤ d)
    (hℓ : G.lineGraph.ediam ≤ ℓ) :
    #G.edgeFinset ≤ mooreBoundOdd (2 * d) ℓ := by
  classical
  rw [← G.card_edgeSet]
  refine card_le_mooreBoundOdd_of_forall_degree_le G.lineGraph (fun e ↦ ?_) hℓ
  exact (degree_lineGraph_le_two_mul_maxDegree G e).trans (Nat.mul_le_mul_left 2 hd)

/-- The set of edge counts `#G.edgeFinset` of finite simple graphs `G` of maximum degree at most
`d` whose line graph has extended diameter at most `ℓ`. -/
def maxEdgesDegLineDiamSet (ℓ d : ℕ) : Set ℕ :=
  {m : ℕ | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    G.maxDegree ≤ d ∧ G.lineGraph.ediam ≤ ℓ ∧ #G.edgeFinset = m}

/-- Definitional unfolding of `SimpleGraph.maxEdgesDegLineDiamSet`. -/
theorem maxEdgesDegLineDiamSet_def (ℓ d : ℕ) :
    maxEdgesDegLineDiamSet ℓ d =
      {m : ℕ | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        G.maxDegree ≤ d ∧ G.lineGraph.ediam ≤ ℓ ∧ #G.edgeFinset = m} :=
  rfl

@[simp, grind =]
theorem mem_maxEdgesDegLineDiamSet_iff {ℓ d m : ℕ} :
    m ∈ maxEdgesDegLineDiamSet ℓ d ↔
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        G.maxDegree ≤ d ∧ G.lineGraph.ediam ≤ ℓ ∧ #G.edgeFinset = m :=
  Iff.rfl

/-- Maximum number of edges in a finite simple graph `G` with `G.maxDegree ≤ d` and
`G.lineGraph.ediam ≤ ℓ` (equal to $h_\ell(d) - 1$). -/
noncomputable def maxEdgesDegLineDiam (ℓ d : ℕ) : ℕ :=
  sSup (maxEdgesDegLineDiamSet ℓ d)

/-- Definitional unfolding of `SimpleGraph.maxEdgesDegLineDiam`. -/
theorem maxEdgesDegLineDiam_def (ℓ d : ℕ) :
    maxEdgesDegLineDiam ℓ d = sSup (maxEdgesDegLineDiamSet ℓ d) :=
  rfl

/-- The Erdős–Nešetřil line-graph diameter extremal function $h_\ell(d)$, defined so that
$h_\ell(d) - 1$ equals `maxEdgesDegLineDiam ℓ d`. -/
noncomputable def lineDiamEdgeBound (ℓ d : ℕ) : ℕ :=
  maxEdgesDegLineDiam ℓ d + 1

/-- Definitional unfolding of `SimpleGraph.lineDiamEdgeBound`. -/
theorem lineDiamEdgeBound_def (ℓ d : ℕ) :
    lineDiamEdgeBound ℓ d = maxEdgesDegLineDiam ℓ d + 1 :=
  rfl

@[simp, grind =]
theorem lineDiamEdgeBound_sub_one (ℓ d : ℕ) :
    lineDiamEdgeBound ℓ d - 1 = maxEdgesDegLineDiam ℓ d :=
  Nat.add_sub_cancel _ 1

/-- The edgeless graph on one vertex witnesses `0 ∈ maxEdgesDegLineDiamSet ℓ d`. -/
theorem zero_mem_maxEdgesDegLineDiamSet (ℓ d : ℕ) : 0 ∈ maxEdgesDegLineDiamSet ℓ d :=
  ⟨Fin 1, inferInstance, ⊥, inferInstance, by simp,
    by simp [ediam_eq_zero_of_subsingleton], by simp⟩

/-- The set `maxEdgesDegLineDiamSet ℓ d` is bounded above by `mooreBoundOdd (2 * d) ℓ`. -/
theorem bddAbove_maxEdgesDegLineDiamSet (ℓ d : ℕ) : BddAbove (maxEdgesDegLineDiamSet ℓ d) := by
  refine ⟨mooreBoundOdd (2 * d) ℓ, ?_⟩
  rintro m ⟨V, _, G, _, hd, hℓ, rfl⟩
  exact card_edgeFinset_le_mooreBoundOdd_of_ediam_lineGraph_le G hd hℓ

/-- `maxEdgesDegLineDiam ℓ d` is the greatest element of `maxEdgesDegLineDiamSet ℓ d`. -/
theorem isGreatest_maxEdgesDegLineDiam (ℓ d : ℕ) :
    IsGreatest (maxEdgesDegLineDiamSet ℓ d) (maxEdgesDegLineDiam ℓ d) :=
  ⟨Nat.sSup_mem ⟨0, zero_mem_maxEdgesDegLineDiamSet ℓ d⟩ (bddAbove_maxEdgesDegLineDiamSet ℓ d),
    fun _ hm ↦ le_csSup (bddAbove_maxEdgesDegLineDiamSet ℓ d) hm⟩

/-- Every finite simple graph `G` (in any universe) with `G.maxDegree ≤ d` and
`G.lineGraph.ediam ≤ ℓ` has at most `maxEdgesDegLineDiam ℓ d` edges. -/
theorem card_edgeFinset_le_maxEdgesDegLineDiam {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ℓ d : ℕ} (hd : G.maxDegree ≤ d) (hℓ : G.lineGraph.ediam ≤ ℓ) :
    #G.edgeFinset ≤ maxEdgesDegLineDiam ℓ d := by
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.overFin rfl
  let iso : G ≃g G' := G.overFinIso rfl
  let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
  refine (isGreatest_maxEdgesDegLineDiam ℓ d).2
    ⟨Fin (Fintype.card V), inferInstance, G', inferInstance, ?_, ?_, ?_⟩
  · exact iso.maxDegree_eq.symm.trans_le hd
  · exact (ediam_eq_of_iso iso.lineGraph).symm.trans_le hℓ
  · exact iso.card_edgeFinset_eq.symm

/-- Every finite simple graph `G` (in any universe) with `G.maxDegree ≤ d` and
`G.lineGraph.ediam ≤ ℓ` satisfies `#G.edgeFinset + 1 ≤ lineDiamEdgeBound ℓ d`. -/
theorem card_edgeFinset_add_one_le_lineDiamEdgeBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ℓ d : ℕ} (hd : G.maxDegree ≤ d) (hℓ : G.lineGraph.ediam ≤ ℓ) :
    #G.edgeFinset + 1 ≤ lineDiamEdgeBound ℓ d :=
  Nat.add_le_add_right (card_edgeFinset_le_maxEdgesDegLineDiam G hd hℓ) 1

/-- Moore upper bound on `maxEdgesDegLineDiam`:
`maxEdgesDegLineDiam ℓ d ≤ mooreBoundOdd (2 * d) ℓ`. -/
theorem maxEdgesDegLineDiam_le_mooreBoundOdd (ℓ d : ℕ) :
    maxEdgesDegLineDiam ℓ d ≤ mooreBoundOdd (2 * d) ℓ := by
  obtain ⟨V, _, G, _, hd, hℓ, hcard⟩ := (isGreatest_maxEdgesDegLineDiam ℓ d).1
  rw [← hcard]
  exact card_edgeFinset_le_mooreBoundOdd_of_ediam_lineGraph_le G hd hℓ

end MaxEdgesDegLineDiam

/-! ### 4. Closed-Neighborhood Bipartite Double Cover $B(H)$ and Line-Graph Diameter -/

section ClosedBipartiteDoubleCover

section Basic

variable {V : Type*}

/-- The closed-neighborhood bipartite double cover $B(H)$ of a simple graph `H : SimpleGraph V` on
vertex set `V ⊕ V`, joining `.inl x` and `.inr y` whenever `x = y` or `H.Adj x y`, with no edges
inside `Sum.inl '' Set.univ` or `Sum.inr '' Set.univ`. -/
def closedBipartiteDoubleCover (H : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj
  | .inl x, .inr y => x = y ∨ H.Adj x y
  | .inr y, .inl x => x = y ∨ H.Adj x y
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False
  symm := ⟨by rintro (x | y) (x' | y') h <;> exact h⟩
  loopless := ⟨by rintro (x | y) h <;> exact h⟩

/-- Adjacency characterization of `SimpleGraph.closedBipartiteDoubleCover` across all `V ⊕ V`
summands. -/
theorem closedBipartiteDoubleCover_def (H : SimpleGraph V) (u v : V ⊕ V) :
    (closedBipartiteDoubleCover H).Adj u v ↔
      match u, v with
      | .inl x, .inr y => x = y ∨ H.Adj x y
      | .inr y, .inl x => x = y ∨ H.Adj x y
      | .inl _, .inl _ => False
      | .inr _, .inr _ => False := by
  cases u <;> cases v <;> rfl

@[simp, grind =]
theorem closedBipartiteDoubleCover_adj_inl_inr (H : SimpleGraph V) (x y : V) :
    (closedBipartiteDoubleCover H).Adj (.inl x) (.inr y) ↔ x = y ∨ H.Adj x y :=
  Iff.rfl

@[simp, grind =]
theorem closedBipartiteDoubleCover_adj_inr_inl (H : SimpleGraph V) (y x : V) :
    (closedBipartiteDoubleCover H).Adj (.inr y) (.inl x) ↔ x = y ∨ H.Adj x y :=
  Iff.rfl

@[simp, grind .]
theorem not_closedBipartiteDoubleCover_adj_inl_inl (H : SimpleGraph V) (x y : V) :
    ¬ (closedBipartiteDoubleCover H).Adj (.inl x) (.inl y) :=
  id

@[simp, grind .]
theorem not_closedBipartiteDoubleCover_adj_inr_inr (H : SimpleGraph V) (x y : V) :
    ¬ (closedBipartiteDoubleCover H).Adj (.inr x) (.inr y) :=
  id

/-- Decidable adjacency instance on `closedBipartiteDoubleCover H`. -/
instance instDecidableRelClosedBipartiteDoubleCoverAdj (H : SimpleGraph V) [DecidableEq V]
    [DecidableRel H.Adj] : DecidableRel (closedBipartiteDoubleCover H).Adj
  | .inl x, .inr y => inferInstanceAs (Decidable (x = y ∨ H.Adj x y))
  | .inr y, .inl x => inferInstanceAs (Decidable (x = y ∨ H.Adj x y))
  | .inl _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

private lemma isBipartiteWith_closedBipartiteDoubleCover (H : SimpleGraph V) :
    (closedBipartiteDoubleCover H).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr <| by rintro _ ⟨x, rfl⟩ ⟨y, hy⟩; cases hy
  mem_of_adj := by rintro (x | y) (x' | y') h <;> simp at h ⊢

/-- For every graph `H`, `closedBipartiteDoubleCover H` is bipartite. -/
theorem isBipartite_closedBipartiteDoubleCover (H : SimpleGraph V) :
    (closedBipartiteDoubleCover H).IsBipartite :=
  (isBipartiteWith_closedBipartiteDoubleCover H).isBipartite

end Basic

section FiniteDegrees

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every left vertex `.inl x` in `closedBipartiteDoubleCover H` has degree `H.degree x + 1`. -/
theorem degree_closedBipartiteDoubleCover_inl (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) :
    (closedBipartiteDoubleCover H).degree (.inl x) = H.degree x + 1 := by
  have hnbhd : (closedBipartiteDoubleCover H).neighborFinset (.inl x) =
      (insert x (H.neighborFinset x)).map Function.Embedding.inr := by
    ext w
    cases w with
    | inl z => simp
    | inr y =>
      simp only [mem_neighborFinset, closedBipartiteDoubleCover_adj_inl_inr, Finset.mem_map,
        Function.Embedding.inr_apply, Sum.inr.injEq, exists_eq_right, Finset.mem_insert]
      rw [eq_comm]
  rw [← (closedBipartiteDoubleCover H).card_neighborFinset_eq_degree (.inl x), hnbhd,
    Finset.card_map, Finset.card_insert_of_notMem (H.notMem_neighborFinset_self x),
    H.card_neighborFinset_eq_degree x]

/-- Every right vertex `.inr y` in `closedBipartiteDoubleCover H` has degree `H.degree y + 1`. -/
theorem degree_closedBipartiteDoubleCover_inr (H : SimpleGraph V) [DecidableRel H.Adj] (y : V) :
    (closedBipartiteDoubleCover H).degree (.inr y) = H.degree y + 1 := by
  have hnbhd : (closedBipartiteDoubleCover H).neighborFinset (.inr y) =
      (insert y (H.neighborFinset y)).map Function.Embedding.inl := by
    ext w
    cases w with
    | inl x =>
      simp only [mem_neighborFinset, closedBipartiteDoubleCover_adj_inr_inl, Finset.mem_map,
        Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right, Finset.mem_insert]
      rw [H.adj_comm]
    | inr z => simp
  rw [← (closedBipartiteDoubleCover H).card_neighborFinset_eq_degree (.inr y), hnbhd,
    Finset.card_map, Finset.card_insert_of_notMem (H.notMem_neighborFinset_self y),
    H.card_neighborFinset_eq_degree y]

/-- If `H` is `Δ`-regular, then `closedBipartiteDoubleCover H` is `(Δ + 1)`-regular. -/
theorem IsRegularOfDegree.closedBipartiteDoubleCover {H : SimpleGraph V} [DecidableRel H.Adj]
    {Δ : ℕ} (hH : H.IsRegularOfDegree Δ) :
    (closedBipartiteDoubleCover H).IsRegularOfDegree (Δ + 1)
  | .inl x => by rw [degree_closedBipartiteDoubleCover_inl, hH x]
  | .inr y => by rw [degree_closedBipartiteDoubleCover_inr, hH y]

/-- For a nonempty finite vertex type `V`, `closedBipartiteDoubleCover H` has maximum degree
`H.maxDegree + 1`. -/
theorem maxDegree_closedBipartiteDoubleCover (H : SimpleGraph V) [DecidableRel H.Adj]
    [Nonempty V] :
    (closedBipartiteDoubleCover H).maxDegree = H.maxDegree + 1 := by
  refine le_antisymm ?_ ?_
  · refine maxDegree_le_of_forall_degree_le _ _ ?_
    rintro (x | y)
    · rw [degree_closedBipartiteDoubleCover_inl]
      exact Nat.add_le_add_right (H.degree_le_maxDegree x) 1
    · rw [degree_closedBipartiteDoubleCover_inr]
      exact Nat.add_le_add_right (H.degree_le_maxDegree y) 1
  · obtain ⟨x, hx⟩ := H.exists_maximal_degree_vertex
    rw [hx, ← degree_closedBipartiteDoubleCover_inl]
    exact (closedBipartiteDoubleCover H).degree_le_maxDegree (.inl x)

/-- The number of edges of `closedBipartiteDoubleCover H` equals `∑ x : V, (H.degree x + 1)`. -/
theorem card_edgeFinset_closedBipartiteDoubleCover_eq_sum (H : SimpleGraph V)
    [DecidableRel H.Adj] :
    #(closedBipartiteDoubleCover H).edgeFinset = ∑ x : V, (H.degree x + 1) := by
  let s : Finset (V ⊕ V) := Finset.univ.map Function.Embedding.inl
  let t : Finset (V ⊕ V) := Finset.univ.map Function.Embedding.inr
  have hbip : (closedBipartiteDoubleCover H).IsBipartiteWith
      (s : Set (V ⊕ V)) (t : Set (V ⊕ V)) := by
    simpa [s, t] using isBipartiteWith_closedBipartiteDoubleCover H
  rw [← isBipartiteWith_sum_degrees_eq_card_edges hbip, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact degree_closedBipartiteDoubleCover_inl H x

/-- If `H` is `Δ`-regular on a finite vertex type `V`, then `closedBipartiteDoubleCover H` has
`Fintype.card V * (Δ + 1)` edges. -/
theorem IsRegularOfDegree.card_edgeFinset_closedBipartiteDoubleCover {H : SimpleGraph V}
    [DecidableRel H.Adj] {Δ : ℕ} (hH : H.IsRegularOfDegree Δ) :
    #(SimpleGraph.closedBipartiteDoubleCover H).edgeFinset = Fintype.card V * (Δ + 1) := by
  rw [card_edgeFinset_closedBipartiteDoubleCover_eq_sum]
  simp [hH.degree_eq]

end FiniteDegrees

section LineGraphDiam

variable {V : Type*}

private def mkBipEdge {H : SimpleGraph V} (a b : V) (h : a = b ∨ H.Adj a b) :
    (closedBipartiteDoubleCover H).edgeSet :=
  ⟨s(.inl a, .inr b), (closedBipartiteDoubleCover H).mem_edgeSet.mpr h⟩

@[simp]
private lemma coe_mkBipEdge {H : SimpleGraph V} (a b : V) (h : a = b ∨ H.Adj a b) :
    (mkBipEdge a b h : Sym2 (V ⊕ V)) = s(.inl a, .inr b) :=
  rfl

private lemma exists_mkBipEdge {H : SimpleGraph V} (e : (closedBipartiteDoubleCover H).edgeSet) :
    ∃ a b : V, ∃ h : a = b ∨ H.Adj a b, e = mkBipEdge a b h := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  have hadj : (closedBipartiteDoubleCover H).Adj u v :=
    (closedBipartiteDoubleCover H).mem_edgeSet.mp he
  rcases u with a | b <;> rcases v with c | d
  · exact False.elim hadj
  · exact ⟨a, d, hadj, rfl⟩
  · refine ⟨c, b, hadj, ?_⟩
    ext1
    exact Sym2.eq_swap
  · exact False.elim hadj

private lemma edist_lineGraph_le_one_of_mem {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} {w : V}
    (hw₁ : w ∈ (e₁ : Sym2 V)) (hw₂ : w ∈ (e₂ : Sym2 V)) :
    G.lineGraph.edist e₁ e₂ ≤ 1 := by
  by_cases h : e₁ = e₂
  · simp [h]
  · exact edist_le_one_iff_adj_or_eq.mpr (Or.inl (lineGraph_adj_iff_exists.mpr ⟨h, w, hw₁, hw₂⟩))

private lemma edist_mkBipEdge_le_one_of_left {H : SimpleGraph V} (a b₁ b₂ : V)
    (h₁ : a = b₁ ∨ H.Adj a b₁) (h₂ : a = b₂ ∨ H.Adj a b₂) :
    (closedBipartiteDoubleCover H).lineGraph.edist (mkBipEdge a b₁ h₁) (mkBipEdge a b₂ h₂) ≤ 1 :=
  edist_lineGraph_le_one_of_mem (w := .inl a) (by simp) (by simp)

private lemma edist_mkBipEdge_le_one_of_right {H : SimpleGraph V} (a₁ a₂ b : V)
    (h₁ : a₁ = b ∨ H.Adj a₁ b) (h₂ : a₂ = b ∨ H.Adj a₂ b) :
    (closedBipartiteDoubleCover H).lineGraph.edist (mkBipEdge a₁ b h₁) (mkBipEdge a₂ b h₂) ≤ 1 :=
  edist_lineGraph_le_one_of_mem (w := .inr b) (by simp) (by simp)

private lemma exists_step_of_edist_le_succ {H : SimpleGraph V} {x y : V} {k : ℕ}
    (h : H.edist x y ≤ (k + 1 : ℕ)) :
    ∃ z : V, (z = x ∨ H.Adj z x) ∧ H.edist z y ≤ k := by
  by_cases hle : H.edist x y ≤ k
  · exact ⟨x, Or.inl rfl, hle⟩
  · have heq : H.edist x y = (k + 1 : ℕ) := by
      have htop : H.edist x y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top (k + 1)) h
      rw [← ENat.natCast_toNat htop] at h hle ⊢
      have h1 : (H.edist x y).toNat ≤ k + 1 := Nat.cast_le.mp h
      have h2 : ¬ (H.edist x y).toNat ≤ k := fun hnk ↦ hle (Nat.cast_le.mpr hnk)
      exact_mod_cast (by omega : (H.edist x y).toNat = k + 1)
    obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe heq
    cases p with
    | nil => simp at hp
    | @cons _ z _ hadj q =>
      simp only [Walk.length_cons] at hp
      have hq : q.length = k := by omega
      exact ⟨z, Or.inr hadj.symm, q.edist_le.trans (by simp [hq])⟩

private lemma edist_mkBipEdge_le_aux (H : SimpleGraph V) :
    ∀ k : ℕ,
      (∀ (a b : V) (hab : a = b ∨ H.Adj a b) (c d : V) (hcd : c = d ∨ H.Adj c d),
        H.edist b (cond (Nat.bodd k) c d) ≤ k →
          (closedBipartiteDoubleCover H).lineGraph.edist
            (mkBipEdge a b hab) (mkBipEdge c d hcd) ≤ (k + 1 : ℕ)) ∧
      (∀ (a b : V) (hab : a = b ∨ H.Adj a b) (c d : V) (hcd : c = d ∨ H.Adj c d),
        H.edist a (cond (Nat.bodd k) d c) ≤ k →
          (closedBipartiteDoubleCover H).lineGraph.edist
            (mkBipEdge a b hab) (mkBipEdge c d hcd) ≤ (k + 1 : ℕ))
  | 0 => by
    simp only [Nat.bodd_zero, Bool.cond_false, Nat.cast_zero, nonpos_iff_eq_zero,
      edist_eq_zero_iff, zero_add, Nat.cast_one]
    refine ⟨fun a b hab c d hcd hbd ↦ ?_, fun a b hab c d hcd hac ↦ ?_⟩
    · subst hbd
      exact edist_mkBipEdge_le_one_of_right a c b hab hcd
    · subst hac
      exact edist_mkBipEdge_le_one_of_left a b d hab hcd
  | k + 1 => by
    obtain ⟨ihR, ihL⟩ := edist_mkBipEdge_le_aux H k
    have hcond1 : ∀ c d : V, cond (Nat.bodd (k + 1)) c d = cond (Nat.bodd k) d c := by
      intro c d
      rw [Nat.bodd_succ]
      cases Nat.bodd k <;> rfl
    have hcond2 : ∀ c d : V, cond (Nat.bodd (k + 1)) d c = cond (Nat.bodd k) c d := by
      intro c d
      rw [Nat.bodd_succ]
      cases Nat.bodd k <;> rfl
    refine ⟨fun a b hab c d hcd h ↦ ?_, fun a b hab c d hcd h ↦ ?_⟩
    · rw [hcond1] at h
      obtain ⟨z, hzb, hz⟩ := exists_step_of_edist_le_succ h
      calc (closedBipartiteDoubleCover H).lineGraph.edist (mkBipEdge a b hab) (mkBipEdge c d hcd)
        _ ≤ (closedBipartiteDoubleCover H).lineGraph.edist
                (mkBipEdge a b hab) (mkBipEdge z b hzb) +
              (closedBipartiteDoubleCover H).lineGraph.edist
                (mkBipEdge z b hzb) (mkBipEdge c d hcd) := SimpleGraph.edist_triangle
        _ ≤ 1 + (k + 1 : ℕ) :=
            add_le_add (edist_mkBipEdge_le_one_of_right a z b hab hzb) (ihL z b hzb c d hcd hz)
        _ = (k + 1 + 1 : ℕ) := by push_cast; ring
    · rw [hcond2] at h
      obtain ⟨z, hza, hz⟩ := exists_step_of_edist_le_succ h
      have haz : a = z ∨ H.Adj a z := hza.elim (fun h' ↦ Or.inl h'.symm) (fun h' ↦ Or.inr h'.symm)
      calc (closedBipartiteDoubleCover H).lineGraph.edist (mkBipEdge a b hab) (mkBipEdge c d hcd)
        _ ≤ (closedBipartiteDoubleCover H).lineGraph.edist
                (mkBipEdge a b hab) (mkBipEdge a z haz) +
              (closedBipartiteDoubleCover H).lineGraph.edist
                (mkBipEdge a z haz) (mkBipEdge c d hcd) := SimpleGraph.edist_triangle
        _ ≤ 1 + (k + 1 : ℕ) :=
            add_le_add (edist_mkBipEdge_le_one_of_left a b z hab haz) (ihR a z haz c d hcd hz)
        _ = (k + 1 + 1 : ℕ) := by push_cast; ring

/-- **Line-graph extended diameter bound for the closed bipartite double cover**: for every simple
graph `H`, `(closedBipartiteDoubleCover H).lineGraph.ediam ≤ H.ediam + 1`. -/
theorem ediam_lineGraph_closedBipartiteDoubleCover_le (H : SimpleGraph V) :
    (closedBipartiteDoubleCover H).lineGraph.ediam ≤ H.ediam + 1 := by
  cases hed : H.ediam with
  | top => simp
  | coe k =>
    refine ediam_le_of_edist_le fun e f ↦ ?_
    obtain ⟨a, b, hab, rfl⟩ := exists_mkBipEdge e
    obtain ⟨c, d, hcd, rfl⟩ := exists_mkBipEdge f
    have hbd : H.edist b (cond (Nat.bodd k) c d) ≤ k := by
      rw [← hed]
      exact edist_le_ediam
    have hres := (edist_mkBipEdge_le_aux H k).1 a b hab c d hcd hbd
    exact_mod_cast hres

private lemma edist_proj_le_one_of_mem_bipEdge {H : SimpleGraph V}
    (e : (closedBipartiteDoubleCover H).edgeSet) {u v : V ⊕ V}
    (hu : u ∈ (e : Sym2 (V ⊕ V))) (hv : v ∈ (e : Sym2 (V ⊕ V))) :
    H.edist (Sum.elim id id u) (Sum.elim id id v) ≤ 1 := by
  obtain ⟨a, b, hab, rfl⟩ := exists_mkBipEdge e
  rw [coe_mkBipEdge] at hu hv
  have h1 : H.edist a b ≤ 1 :=
    edist_le_one_iff_adj_or_eq.mpr (hab.elim Or.inr Or.inl)
  have h2 : H.edist b a ≤ 1 := by rwa [edist_comm]
  rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
  · simp
  · exact h1
  · exact h2
  · simp

private lemma edist_proj_le_length_add_one {H : SimpleGraph V}
    {e₁ e₂ : (closedBipartiteDoubleCover H).edgeSet}
    (p : (closedBipartiteDoubleCover H).lineGraph.Walk e₁ e₂) {u₁ u₂ : V ⊕ V}
    (hu₁ : u₁ ∈ (e₁ : Sym2 (V ⊕ V))) (hu₂ : u₂ ∈ (e₂ : Sym2 (V ⊕ V))) :
    H.edist (Sum.elim id id u₁) (Sum.elim id id u₂) ≤ (p.length + 1 : ℕ) := by
  induction p generalizing u₁ with
  | nil =>
    simpa using edist_proj_le_one_of_mem_bipEdge _ hu₁ hu₂
  | @cons e₁ e' e₂ hadj q ih =>
    obtain ⟨_, w, hw₁, hw'⟩ := lineGraph_adj_iff_exists.mp hadj
    calc H.edist (Sum.elim id id u₁) (Sum.elim id id u₂)
      _ ≤ H.edist (Sum.elim id id u₁) (Sum.elim id id w) +
            H.edist (Sum.elim id id w) (Sum.elim id id u₂) := SimpleGraph.edist_triangle
      _ ≤ 1 + (q.length + 1 : ℕ) :=
          add_le_add (edist_proj_le_one_of_mem_bipEdge e₁ hu₁ hw₁) (ih hw' hu₂)
      _ = ((Walk.cons hadj q).length + 1 : ℕ) := by
          rw [Walk.length_cons]
          push_cast
          ring

/-- **Line-graph `ℕ`-diameter bound for the closed bipartite double cover**: for every simple graph
`H`, `(closedBipartiteDoubleCover H).lineGraph.diam ≤ H.diam + 1`. -/
theorem diam_lineGraph_closedBipartiteDoubleCover_le (H : SimpleGraph V) :
    (closedBipartiteDoubleCover H).lineGraph.diam ≤ H.diam + 1 := by
  by_cases htop : H.ediam = ⊤
  · have hLtop : (closedBipartiteDoubleCover H).lineGraph.ediam = ⊤ := by
      by_contra hne
      set m := (closedBipartiteDoubleCover H).lineGraph.diam
      have hLm : (closedBipartiteDoubleCover H).lineGraph.ediam = (m : ℕ∞) :=
        (ENat.natCast_toNat hne).symm
      have hHle : H.ediam ≤ (m + 1 : ℕ) := by
        refine ediam_le_of_edist_le fun x y ↦ ?_
        let ex : (closedBipartiteDoubleCover H).edgeSet := mkBipEdge x x (Or.inl rfl)
        let ey : (closedBipartiteDoubleCover H).edgeSet := mkBipEdge y y (Or.inl rfl)
        have hed : (closedBipartiteDoubleCover H).lineGraph.edist ex ey ≤ m := by
          rw [← hLm]
          exact edist_le_ediam
        have hne_xy : (closedBipartiteDoubleCover H).lineGraph.edist ex ey ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top m) hed
        obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne_xy
        have hplen : (p.length : ℕ∞) ≤ m := hp.trans_le hed
        have hplen_nat : p.length ≤ m := Nat.cast_le.mp hplen
        have hproj := edist_proj_le_length_add_one p
          (u₁ := .inl x) (u₂ := .inl y) (by simp [ex]) (by simp [ey])
        exact hproj.trans (Nat.cast_le.mpr (Nat.add_le_add_right hplen_nat 1))
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top (m + 1)) hHle htop
    rw [diam_eq_zero_of_ediam_eq_top hLtop]
    exact Nat.zero_le _
  · have hadd_ne : H.ediam + 1 ≠ ⊤ := WithTop.add_ne_top.mpr ⟨htop, ENat.one_ne_top⟩
    have hle := ENat.toNat_le_toNat (ediam_lineGraph_closedBipartiteDoubleCover_le H) hadd_ne
    rwa [ENat.toNat_add htop ENat.one_ne_top, ENat.toNat_one] at hle

end LineGraphDiam

end ClosedBipartiteDoubleCover

end SimpleGraph

end Papers.arxiv_2608_03965
