module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meher Chaitanya, Cameron Musco, Aristides
   Gionis, "CAST: Canonical Approximate Schur Tree for Approximate Cholesky on Graphs",
   arXiv:2609.09255 (v1), https://arxiv.org/abs/2609.09255v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09255.Basic

import Mathlib.Tactic.Positivity

/-!
# Local Minimax Optimality of Leverage-Score Marginals and `CAST-1`

Formalizes the local minimax optimality of leverage-score spanning-tree marginals and its
specialization to `CAST-1` on the pivot Schur clique in *CAST: Canonical Approximate Schur Tree
for Approximate Cholesky on Graphs* (`arXiv:2609.09255v1`) under standard Lean axioms.

## Main declarations

- `IsSpanningTreeDist`, `treeMarginal_nonneg`, `treeMarginal_le_one`,
  `card_edgeFinset_filter_of_mem_spanningTrees`, `sum_treeMarginal_of_sum_eq_one`,
  `sum_treeMarginal_eq_card_sub_one`, `edgeFinset_nonempty_of_connected`: probability
  distributions on `G.spanningTrees`, spanning-tree edge cardinality `|V| - 1`, and marginal sum
  identity `∑_{e ∈ E(G)} p_e = |V| - 1`.
- `localRisk_ge_one_of_sum_eq`, `localRisk_eq_one_iff_of_sum_eq`, `localRisk_ge_one`,
  `localRisk_eq_one_iff`: minimax lower bound `1 ≤ R_K(𝒟)` and exact uniqueness characterization
  `R_K(𝒟) = 1 ↔ ∀ e ∈ E(G), p_e = τ_e` over all positive-marginal spanning-tree distributions.
- `isSpanningTreeDist_wustTreeProb`, `treeMarginal_wustTreeProb_pos`,
  `localRisk_wustTreeProb_eq_one`, `localRisk_wustTreeProb_le`: weighted random spanning-tree
  minimax optimality on general connected weighted graphs (`R_K(WUST) = 1`).
- `castOne_treeMarginal_schurClique`, `castOne_localRisk_schurClique_eq_one`,
  `castOne_minimax_schurClique`: specialization to `CAST-1` on the pivot Schur clique `K_v`
  (`p_{ij} = (a_i + a_j) / weightSum a` and `R_{K_v} = 1`).
- `uniformTreeSampling_fin_three_suboptimal`: concrete contrast witness on `K_3` with unequal
  weights `a = ![1, 2, 3]` where uniform spanning-tree sampling has `R_{K_v} = 5 / 4 > 1`.

## Source correspondence

`Preprint.tex` (`arXiv:2609.09255v1`):
- `\label{que:1}`, `\label{eq:risk}` (`§1, L195–197`, `§2, L318–344`): `IsSpanningTreeDist`,
  `treeMarginal_nonneg`, `treeMarginal_le_one`, `sum_treeMarginal_of_sum_eq_one`,
  `sum_treeMarginal_eq_card_sub_one`, `localRisk_ge_one_of_sum_eq`,
  `localRisk_eq_one_iff_of_sum_eq`.
- `\label{sec:minimax}`, `\label{app:minimax}` (`§4.2, L683–722`,
  `Appendix B.6, L1414–1439`): `card_edgeFinset_filter_of_mem_spanningTrees`,
  `edgeFinset_nonempty_of_connected`, `localRisk_ge_one`, `localRisk_eq_one_iff`,
  `isSpanningTreeDist_wustTreeProb`, `treeMarginal_wustTreeProb_pos`,
  `localRisk_wustTreeProb_eq_one`, `localRisk_wustTreeProb_le`,
  `castOne_treeMarginal_schurClique`, `castOne_localRisk_schurClique_eq_one`,
  `castOne_minimax_schurClique`, `uniformTreeSampling_fin_three_suboptimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09255

open Matrix SimpleGraph ElectricalNetwork
open scoped MatrixOrder BigOperators

/-! ### 1. Spanning-Tree Distributions and Marginal Sum -/

section MarginalSum

variable {V : Type*} [Fintype V]

/-- A discrete probability distribution `μ : SimpleGraph V → ℝ` supported on `G.spanningTrees`:
nonnegative on every spanning tree and summing to `1` over `G.spanningTrees`. -/
def IsSpanningTreeDist (G : SimpleGraph V) (μ : SimpleGraph V → ℝ) : Prop :=
  (∀ T ∈ G.spanningTrees, 0 ≤ μ T) ∧ ∑ T ∈ G.spanningTrees, μ T = 1

/-- Unfolding characterization of `IsSpanningTreeDist G μ`. -/
theorem isSpanningTreeDist_def (G : SimpleGraph V) (μ : SimpleGraph V → ℝ) :
    IsSpanningTreeDist G μ ↔
      (∀ T ∈ G.spanningTrees, 0 ≤ μ T) ∧ ∑ T ∈ G.spanningTrees, μ T = 1 := by
  rw [IsSpanningTreeDist]

/-- Edge marginals of any nonnegative weight function on `G.spanningTrees` are nonnegative. -/
theorem treeMarginal_nonneg {G : SimpleGraph V} {μ : SimpleGraph V → ℝ}
    (hμ : ∀ T ∈ G.spanningTrees, 0 ≤ μ T) (e : Sym2 V) :
    0 ≤ treeMarginal G μ e := by
  rw [treeMarginal_def]
  refine Finset.sum_nonneg fun T hT ↦ ?_
  by_cases he : e ∈ T.edgeSet
  · simp only [he, ↓reduceIte]; exact hμ T hT
  · simp only [he, ↓reduceIte, le_refl]

/-- Edge marginals of a spanning-tree probability distribution are bounded above by `1`. -/
theorem treeMarginal_le_one {G : SimpleGraph V} {μ : SimpleGraph V → ℝ}
    (hμ : IsSpanningTreeDist G μ) (e : Sym2 V) :
    treeMarginal G μ e ≤ 1 := by
  rw [treeMarginal_def, ← hμ.2]
  refine Finset.sum_le_sum fun T hT ↦ ?_
  by_cases he : e ∈ T.edgeSet
  · simp only [he, ↓reduceIte, le_refl]
  · simp only [he, ↓reduceIte]; exact hμ.1 T hT

/-- Every spanning tree `T ∈ G.spanningTrees` contains exactly `Fintype.card V - 1` edges of `G`.
-/
theorem card_edgeFinset_filter_of_mem_spanningTrees {G : SimpleGraph V} [Fintype G.edgeSet]
    {T : SimpleGraph V} [DecidablePred (· ∈ T.edgeSet)] (hT : T ∈ G.spanningTrees) :
    (G.edgeFinset.filter (· ∈ T.edgeSet)).card = Fintype.card V - 1 := by
  obtain ⟨hTG, hTtree⟩ := SimpleGraph.mem_spanningTrees_iff.mp hT
  let _ : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  have hfilter : G.edgeFinset.filter (· ∈ T.edgeSet) = T.edgeFinset := by
    ext e
    rw [Finset.mem_filter, G.mem_edgeFinset, T.mem_edgeFinset]
    exact ⟨And.right, fun he ↦ ⟨SimpleGraph.edgeSet_mono hTG he, he⟩⟩
  rw [hfilter]
  have hcard := hTtree.card_edgeFinset
  omega

/-- Taking expectations of `∑_{e ∈ E(G)} 1_{e ∈ T} = Fintype.card V - 1` over any unit-sum weight
`μ` on `G.spanningTrees` yields `∑_{e ∈ E(G)} treeMarginal G μ e = (Fintype.card V : ℝ) - 1`. -/
theorem sum_treeMarginal_of_sum_eq_one {G : SimpleGraph V} [Fintype G.edgeSet]
    {μ : SimpleGraph V → ℝ} (hμ_sum : ∑ T ∈ G.spanningTrees, μ T = 1) :
    ∑ e ∈ G.edgeFinset, treeMarginal G μ e = (Fintype.card V : ℝ) - 1 := by
  have hne : G.spanningTrees.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hμ_sum
    norm_num at hμ_sum
  obtain ⟨T₀, hT₀⟩ := hne
  have : Nonempty V := (SimpleGraph.mem_spanningTrees_iff.mp hT₀).2.connected.nonempty
  simp_rw [treeMarginal_def]
  rw [Finset.sum_comm]
  have hper_tree : ∀ T ∈ G.spanningTrees,
      (∑ e ∈ G.edgeFinset,
          @ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _) (μ T) 0) =
        ((Fintype.card V : ℝ) - 1) * μ T := fun T hT ↦ by
    let _ : DecidablePred (· ∈ T.edgeSet) := fun e ↦ Classical.propDecidable (e ∈ T.edgeSet)
    have hfilt :
        (∑ e ∈ G.edgeFinset,
            @ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _) (μ T) 0) =
          ∑ _ ∈ G.edgeFinset.filter (· ∈ T.edgeSet), μ T := by
      rw [Finset.sum_filter]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, card_edgeFinset_filter_of_mem_spanningTrees hT,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [Finset.sum_congr rfl hper_tree, ← Finset.mul_sum, hμ_sum, mul_one]

/-- For every probability distribution `μ` on `G.spanningTrees`, the edge marginals over
`G.edgeFinset` sum to `(Fintype.card V : ℝ) - 1`. -/
theorem sum_treeMarginal_eq_card_sub_one {G : SimpleGraph V} [Fintype G.edgeSet]
    {μ : SimpleGraph V → ℝ} (hμ : IsSpanningTreeDist G μ) :
    ∑ e ∈ G.edgeFinset, treeMarginal G μ e = (Fintype.card V : ℝ) - 1 :=
  sum_treeMarginal_of_sum_eq_one hμ.2

/-- Every connected graph on at least `2` vertices has at least one edge. -/
theorem edgeFinset_nonempty_of_connected {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.edgeFinset.Nonempty := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨w⟩ := hG.preconnected u v
  cases w with
  | nil => exact absurd rfl huv
  | cons hab _ => exact ⟨_, G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hab)⟩

end MarginalSum

/-! ### 2. Minimax Optimality of Leverage-Score Marginals -/

section MinimaxTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Marginal-vector minimax lower bound: on a connected weighted graph `(G, w)` with
`2 ≤ Fintype.card V` and positive edge weights `w > 0`, every positive edge-marginal vector `p`
summing to `(Fintype.card V : ℝ) - 1` over `G.edgeFinset` satisfies `1 ≤ localRisk G w p`. -/
theorem localRisk_ge_one_of_sum_eq {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    {p : Sym2 V → ℝ} (hp : ∀ e ∈ G.edgeSet, 0 < p e)
    (hp_sum : ∑ e ∈ G.edgeFinset, p e = (Fintype.card V : ℝ) - 1) :
    1 ≤ localRisk G w p := by
  have hE : G.edgeFinset.Nonempty := edgeFinset_nonempty_of_connected hG hcard
  have hw0 : ∀ e ∈ G.edgeSet, 0 ≤ w e := fun e he ↦ (hw e he).le
  have hsup := localRisk_eq_sup_leverage_div hE hw0 hp
  have hterm : ∀ e ∈ G.edgeFinset, edgeLeverageScore G w e ≤ p e * localRisk G w p := fun e he ↦ by
    have hp_pos : 0 < p e := hp e (G.mem_edgeFinset.mp he)
    have hle : edgeLeverageScore G w e / p e ≤ localRisk G w p := by
      rw [hsup]; exact Finset.le_sup' (fun f ↦ edgeLeverageScore G w f / p f) he
    have hmul := mul_le_mul_of_nonneg_left hle hp_pos.le
    rwa [mul_div_cancel₀ _ hp_pos.ne'] at hmul
  have hsum_le :
      ∑ e ∈ G.edgeFinset, edgeLeverageScore G w e ≤
        (∑ e ∈ G.edgeFinset, p e) * localRisk G w p := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
  rw [sum_edgeLeverageScore_eq_card_sub_one hG hw, hp_sum] at hsum_le
  have hpos_rank : 0 < (Fintype.card V : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hcard
    linarith
  nlinarith

/-- Marginal-vector equality characterization: on a connected weighted graph `(G, w)` with
`2 ≤ Fintype.card V` and `w > 0`, a positive edge-marginal vector `p` summing to
`(Fintype.card V : ℝ) - 1` satisfies `localRisk G w p = 1` if and only if
`p e = edgeLeverageScore G w e` for every `e ∈ G.edgeSet`. -/
theorem localRisk_eq_one_iff_of_sum_eq {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    {p : Sym2 V → ℝ} (hp : ∀ e ∈ G.edgeSet, 0 < p e)
    (hp_sum : ∑ e ∈ G.edgeFinset, p e = (Fintype.card V : ℝ) - 1) :
    localRisk G w p = 1 ↔ ∀ e ∈ G.edgeSet, p e = edgeLeverageScore G w e := by
  have hE : G.edgeFinset.Nonempty := edgeFinset_nonempty_of_connected hG hcard
  have hw0 : ∀ e ∈ G.edgeSet, 0 ≤ w e := fun e he ↦ (hw e he).le
  have hsup := localRisk_eq_sup_leverage_div hE hw0 hp
  refine ⟨fun hR e he ↦ ?_, fun heq ↦ ?_⟩
  · have hnonneg : ∀ f ∈ G.edgeFinset, 0 ≤ p f - edgeLeverageScore G w f := fun f hf ↦ by
      have hpf : 0 < p f := hp f (G.mem_edgeFinset.mp hf)
      have hle : edgeLeverageScore G w f / p f ≤ 1 := by
        rw [← hR, hsup]; exact Finset.le_sup' (fun g ↦ edgeLeverageScore G w g / p g) hf
      have hmul := mul_le_mul_of_nonneg_left hle hpf.le
      rw [mul_div_cancel₀ _ hpf.ne', mul_one] at hmul; linarith
    have hsum_zero : ∑ f ∈ G.edgeFinset, (p f - edgeLeverageScore G w f) = 0 := by
      rw [Finset.sum_sub_distrib, hp_sum, sum_edgeLeverageScore_eq_card_sub_one hG hw, sub_self]
    linarith [(Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero e (G.mem_edgeFinset.mpr he)]
  · rw [hsup]
    have hcongr : G.edgeFinset.sup' hE (fun e ↦ edgeLeverageScore G w e / p e) =
        G.edgeFinset.sup' hE (fun _ ↦ (1 : ℝ)) :=
      Finset.sup'_congr hE rfl fun e he ↦ by
        have heS := G.mem_edgeFinset.mp he
        rw [← heq e heS, div_self (hp e heS).ne']
    rw [hcongr, Finset.sup'_const]

/-- Local minimax lower bound for one-tree inverse-marginal estimators: for every connected
weighted graph `(G, w)` with `2 ≤ Fintype.card V`, positive edge weights `w > 0`, and every
spanning-tree probability distribution `μ` with positive edge marginals,
`1 ≤ localRisk G w (treeMarginal G μ)`. -/
theorem localRisk_ge_one {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    {μ : SimpleGraph V → ℝ} (hμ : IsSpanningTreeDist G μ)
    (hp : ∀ e ∈ G.edgeSet, 0 < treeMarginal G μ e) :
    1 ≤ localRisk G w (treeMarginal G μ) :=
  localRisk_ge_one_of_sum_eq hG hcard hw hp (sum_treeMarginal_eq_card_sub_one hμ)

/-- Exact equality characterization in local minimax optimality: on a connected weighted graph
`(G, w)` with `2 ≤ Fintype.card V` and `w > 0`, a positive-marginal spanning-tree probability
distribution `μ` achieves `localRisk G w (treeMarginal G μ) = 1` if and only if
`treeMarginal G μ e = edgeLeverageScore G w e` for every edge `e ∈ G.edgeSet`. -/
theorem localRisk_eq_one_iff {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    {μ : SimpleGraph V → ℝ} (hμ : IsSpanningTreeDist G μ)
    (hp : ∀ e ∈ G.edgeSet, 0 < treeMarginal G μ e) :
    localRisk G w (treeMarginal G μ) = 1 ↔
      ∀ e ∈ G.edgeSet, treeMarginal G μ e = edgeLeverageScore G w e :=
  localRisk_eq_one_iff_of_sum_eq hG hcard hw hp (sum_treeMarginal_eq_card_sub_one hμ)

end MinimaxTheorem

/-! ### 3. WUST Optimality and Base `CAST-1` Schur-Clique Minimax Corollary -/

section WustProb

variable {V : Type*} [Fintype V]

/-- On any connected graph `G` with positive edge weights `w`, `wustTreeProb G w` is a probability
distribution on `G.spanningTrees`. -/
theorem isSpanningTreeDist_wustTreeProb {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    IsSpanningTreeDist G (wustTreeProb G w) := by
  refine ⟨fun T hT ↦ ?_, sum_wustTreeProb_eq_one hG hw⟩
  rw [wustTreeProb_def]; simp only [hT, ↓reduceIte]
  exact div_nonneg
    (SimpleGraph.spanningTreeWeight_nonneg fun e he ↦
      (hw e (SimpleGraph.edgeSet_mono (SimpleGraph.mem_spanningTrees_iff.mp hT).1 he)).le)
    (hG.spanningTreePartitionFun_pos hw).le

/-- On any connected graph `G` with positive edge weights `w`, every edge `e ∈ G.edgeSet` has
strictly positive WUST inclusion marginal `0 < treeMarginal G (wustTreeProb G w) e`. -/
theorem treeMarginal_wustTreeProb_pos {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    0 < treeMarginal G (wustTreeProb G w) e := by
  classical
  rw [treeMarginal_wustTreeProb]
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp he
    have hconnN : (G.resistorNetworkOfWeight w).Connected :=
      (connected_resistorNetworkOfWeight_iff G hw).mpr hG
    rw [SimpleGraph.wustEdgeProb_eq_mul_mpEffectiveResistance hG hw huv]
    exact mul_pos (hw _ he)
      (ResistorNetwork.mpEffectiveResistance_pos_of_ne_of_reachable huv.ne
        (hconnN.preconnected u v))

end WustProb

section WustAndCastOne

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For every connected weighted graph `(G, w)` with `2 ≤ Fintype.card V` and positive edge weights
`w > 0`, the WUST distribution attains unit local risk:
`localRisk G w (treeMarginal G (wustTreeProb G w)) = 1`. -/
theorem localRisk_wustTreeProb_eq_one {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    localRisk G w (treeMarginal G (wustTreeProb G w)) = 1 := by
  rw [localRisk_eq_one_iff hG hcard hw (isSpanningTreeDist_wustTreeProb hG hw)
    (fun _ he ↦ treeMarginal_wustTreeProb_pos hG hw he)]
  intro e he
  rw [treeMarginal_wustTreeProb, edgeLeverageScore_eq_wustEdgeProb hG hw he]

/-- On any connected weighted graph `(G, w)` with `2 ≤ Fintype.card V` and `w > 0`, the WUST
distribution minimizes `localRisk` over all positive-marginal spanning-tree distributions `μ`. -/
theorem localRisk_wustTreeProb_le {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    {μ : SimpleGraph V → ℝ} (hμ : IsSpanningTreeDist G μ)
    (hp : ∀ e ∈ G.edgeSet, 0 < treeMarginal G μ e) :
    localRisk G w (treeMarginal G (wustTreeProb G w)) ≤ localRisk G w (treeMarginal G μ) := by
  rw [localRisk_wustTreeProb_eq_one hG hcard hw]
  exact localRisk_ge_one hG hcard hw hμ hp

private lemma schurCliqueNetwork_conductance_of_ne_minimax {d : ℕ} {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) {i j : Fin d} (hij : i ≠ j) :
    (schurCliqueNetwork a).conductance i j = a i * a j / weightSum a := by
  have hlt_case : ∀ {u v : Fin d}, u < v →
      (schurCliqueNetwork a).conductance u v = a u * a v / weightSum a := fun {u v} huv ↦ by
    have hent := congrFun (congrFun (schurCliqueLaplacian_eq_sum_lt ha) u) v
    rw [schurCliqueLaplacian_def, ResistorNetwork.laplacianMatrix_apply_ne _ huv.ne] at hent
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hent
    rw [Finset.sum_eq_single (u, v)] at hent
    · simp only [rankOnePair_apply, huv.ne, huv.ne.symm, ↓reduceIte] at hent; linarith
    · rintro ⟨x, y⟩ hxy hne
      have hxylt : x < y := (Finset.mem_filter.mp hxy).2
      suffices h0 : rankOnePair x y u v = 0 by rw [h0, mul_zero]
      rw [rankOnePair_apply]
      by_cases hu : u = x ∨ u = y
      · by_cases hv : v = x ∨ v = y
        · exfalso; rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          exacts [lt_irrefl _ huv, hne rfl, lt_asymm huv hxylt, lt_irrefl _ huv]
        · push Not at hv; simp [hv.1, hv.2]
      · push Not at hu; simp [hu.1, hu.2]
    · exact fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩) hnot
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hlt_case hlt
  · rw [(schurCliqueNetwork a).conductance_symm, hlt_case hgt, mul_comm]

private lemma schurClique_conductanceSym2_pos {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i)
    (e : Sym2 (Fin d)) (he : e ∈ (⊤ : SimpleGraph (Fin d)).edgeSet) :
    0 < (schurCliqueNetwork a).conductanceSym2 e := by
  induction e using Sym2.ind with
  | _ i j =>
    have : Nonempty (Fin d) := ⟨i⟩
    rw [ResistorNetwork.conductanceSym2_mk,
      schurCliqueNetwork_conductance_of_ne_minimax ha ((SimpleGraph.mem_edgeSet _).mp he)]
    exact div_pos (mul_pos (ha i) (ha j)) (weightSum_pos ha)

private lemma resistorNetworkOfWeight_schurClique_local {d : ℕ} (a : Fin d → ℝ) :
    (⊤ : SimpleGraph (Fin d)).resistorNetworkOfWeight (schurCliqueNetwork a).conductanceSym2 =
      schurCliqueNetwork a := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [ResistorNetwork.conductance_self]
  · rw [resistorNetworkOfWeight_conductance_of_adj (hij : (⊤ : SimpleGraph (Fin d)).Adj i j),
      ResistorNetwork.conductanceSym2_mk,
      max_eq_right ((schurCliqueNetwork a).conductance_nonneg i j)]

/-- Closed-form `CAST-1` WUST marginals on the Schur clique `K_v`: for `a > 0` and distinct
terminals `i ≠ j`, `treeMarginal ⊤ (wustTreeProb ⊤ w_{K_v}) s(i, j) = (a i + a j) / weightSum a`.
-/
theorem castOne_treeMarginal_schurClique {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i)
    {i j : Fin d} (hij : i ≠ j) :
    treeMarginal (⊤ : SimpleGraph (Fin d))
        (wustTreeProb (⊤ : SimpleGraph (Fin d)) (schurCliqueNetwork a).conductanceSym2) s(i, j) =
      (a i + a j) / weightSum a := by
  have : Nonempty (Fin d) := ⟨i⟩
  have hai : a i ≠ 0 := (ha i).ne'
  have haj : a j ≠ 0 := (ha j).ne'
  have hsum : weightSum a ≠ 0 := (weightSum_pos ha).ne'
  rw [treeMarginal_wustTreeProb,
    SimpleGraph.wustEdgeProb_eq_mul_mpEffectiveResistance SimpleGraph.connected_top
      (schurClique_conductanceSym2_pos ha) hij,
    resistorNetworkOfWeight_schurClique_local, ResistorNetwork.conductanceSym2_mk,
    schurCliqueNetwork_conductance_of_ne_minimax ha hij, mpEffectiveResistance_schurClique ha hij]
  field_simp [hai, haj, hsum]
  ring

/-- For `2 ≤ d` and positive incident conductances `a > 0`, `CAST-1` WUST sampling on
`(⊤ : SimpleGraph (Fin d))` with Schur-clique weights achieves unit local risk `localRisk = 1`. -/
theorem castOne_localRisk_schurClique_eq_one {d : ℕ} (hd : 2 ≤ d)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) :
    localRisk (⊤ : SimpleGraph (Fin d)) (schurCliqueNetwork a).conductanceSym2
      (treeMarginal (⊤ : SimpleGraph (Fin d))
        (wustTreeProb (⊤ : SimpleGraph (Fin d)) (schurCliqueNetwork a).conductanceSym2)) = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hcard : 2 ≤ Fintype.card (Fin d) := by rwa [Fintype.card_fin]
  exact localRisk_wustTreeProb_eq_one SimpleGraph.connected_top hcard
    (schurClique_conductanceSym2_pos ha)

/-- Schur-clique minimax characterization for `CAST-1`: for `2 ≤ d` and `a > 0`, every
positive-marginal spanning-tree probability distribution `μ` on `(⊤ : SimpleGraph (Fin d))`
satisfies `1 ≤ localRisk`, with equality if and only if
`treeMarginal ⊤ μ s(i, j) = (a i + a j) / weightSum a` for all `i ≠ j`. -/
theorem castOne_minimax_schurClique {d : ℕ} (hd : 2 ≤ d)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i)
    {μ : SimpleGraph (Fin d) → ℝ} (hμ : IsSpanningTreeDist (⊤ : SimpleGraph (Fin d)) μ)
    (hp : ∀ e ∈ (⊤ : SimpleGraph (Fin d)).edgeSet,
      0 < treeMarginal (⊤ : SimpleGraph (Fin d)) μ e) :
    1 ≤ localRisk (⊤ : SimpleGraph (Fin d)) (schurCliqueNetwork a).conductanceSym2
          (treeMarginal (⊤ : SimpleGraph (Fin d)) μ) ∧
      (localRisk (⊤ : SimpleGraph (Fin d)) (schurCliqueNetwork a).conductanceSym2
          (treeMarginal (⊤ : SimpleGraph (Fin d)) μ) = 1 ↔
        ∀ i j : Fin d, i ≠ j →
          treeMarginal (⊤ : SimpleGraph (Fin d)) μ s(i, j) = (a i + a j) / weightSum a) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hconn : (⊤ : SimpleGraph (Fin d)).Connected := SimpleGraph.connected_top
  have hcard : 2 ≤ Fintype.card (Fin d) := by rwa [Fintype.card_fin]
  have hw := schurClique_conductanceSym2_pos ha
  refine ⟨localRisk_ge_one hconn hcard hw hμ hp, ?_⟩
  rw [localRisk_eq_one_iff hconn hcard hw hμ hp]
  refine ⟨fun h i j hij ↦ ?_, fun h e he ↦ ?_⟩
  · rw [h s(i, j) hij, edgeLeverageScore_eq_wustEdgeProb hconn hw hij,
      ← treeMarginal_wustTreeProb, castOne_treeMarginal_schurClique ha hij]
  · induction e using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := (SimpleGraph.mem_edgeSet _).mp he
      rw [h i j hij, edgeLeverageScore_eq_wustEdgeProb hconn hw he,
        ← treeMarginal_wustTreeProb, castOne_treeMarginal_schurClique ha hij]

end WustAndCastOne

/-! ### 4. Non-Optimal Uniform-Sampling Contrast Witness on `K_3` -/

section ContrastWitness

/-- Concrete contrast witness on `K_3 = (⊤ : SimpleGraph (Fin 3))` with heterogeneous incident
conductances `a = ![1, 2, 3]`: uniform spanning-tree sampling (`μ(T) = 1 / 3` on the `3` spanning
trees of `K_3`) has constant edge marginals `p_e = 2 / 3 ≠ 5 / 6 = τ_{s(1, 2)}` and strictly
suboptimal local risk `localRisk = 5 / 4 > 1`, whereas `CAST-1` achieves `localRisk = 1`. -/
theorem uniformTreeSampling_fin_three_suboptimal :
    let G := (⊤ : SimpleGraph (Fin 3))
    let a : Fin 3 → ℝ := ![1, 2, 3]
    let w := (schurCliqueNetwork a).conductanceSym2
    let μUnif := wustTreeProb G (fun _ ↦ 1)
    IsSpanningTreeDist G μUnif ∧
      (∀ T ∈ G.spanningTrees, μUnif T = 1 / 3) ∧
      (∀ i j : Fin 3, i ≠ j → treeMarginal G μUnif s(i, j) = 2 / 3) ∧
      treeMarginal G μUnif s(1, 2) ≠ edgeLeverageScore G w s(1, 2) ∧
      localRisk G w (treeMarginal G μUnif) = 5 / 4 ∧
      1 < localRisk G w (treeMarginal G μUnif) ∧
      localRisk G w (treeMarginal G (wustTreeProb G w)) = 1 := by
  intro G a w μUnif
  have hG : G.Connected := SimpleGraph.connected_top
  have ha : ∀ i : Fin 3, 0 < a i := fun i ↦ by fin_cases i <;> simp [a]
  have hw1 : ∀ e ∈ G.edgeSet, 0 < (1 : ℝ) := fun _ _ ↦ one_pos
  have hdist : IsSpanningTreeDist G μUnif := isSpanningTreeDist_wustTreeProb hG hw1
  have hmass : ∀ T ∈ G.spanningTrees, μUnif T = 1 / 3 := fun T hT ↦ by
    dsimp only [μUnif]
    rw [wustTreeProb_def]
    simp only [hT, ↓reduceIte, SimpleGraph.spanningTreeWeight_one,
      SimpleGraph.spanningTreePartitionFun_one]
    rw [show G.spanningTrees.card = 3 from SimpleGraph.spanningTrees_top_fin_three_card]
    norm_num
  have hnet1 : G.resistorNetworkOfWeight (fun _ ↦ 1) =
      productCliqueNetwork (fun _ : Fin 3 ↦ (3 : ℝ)) := by
    have h3 : ∀ i : Fin 3, 0 < (3 : ℝ) := fun _ ↦ by norm_num
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [ResistorNetwork.conductance_self]
    · rw [resistorNetworkOfWeight_conductance_of_adj (hij : G.Adj i j),
        productCliqueNetwork_conductance_of_ne h3 hij]
      simp [weightSum_def]
  have hmarg : ∀ i j : Fin 3, i ≠ j → treeMarginal G μUnif s(i, j) = 2 / 3 := fun i j hij ↦ by
    have h3 : ∀ k : Fin 3, 0 < (3 : ℝ) := fun _ ↦ by norm_num
    rw [treeMarginal_wustTreeProb,
      SimpleGraph.wustEdgeProb_eq_mul_mpEffectiveResistance hG hw1 (hij : G.Adj i j),
      hnet1, mpEffectiveResistance_productCliqueNetwork h3 hij]
    norm_num
  have hsum_a : weightSum a = 6 := by simp [weightSum_def, Fin.sum_univ_three, a]; norm_num
  have hlev : ∀ i j : Fin 3, i ≠ j → edgeLeverageScore G w s(i, j) = (a i + a j) / 6 :=
    fun i j hij ↦ by
      rw [edgeLeverageScore_eq_wustEdgeProb hG (schurClique_conductanceSym2_pos ha) hij,
        ← treeMarginal_wustTreeProb, castOne_treeMarginal_schurClique ha hij, hsum_a]
  have hne12 : treeMarginal G μUnif s(1, 2) ≠ edgeLeverageScore G w s(1, 2) := by
    rw [hmarg 1 2 (by decide), hlev 1 2 (by decide)]; simp [a]; norm_num
  have hp_unif : ∀ e ∈ G.edgeSet, 0 < treeMarginal G μUnif e :=
    fun _ he ↦ treeMarginal_wustTreeProb_pos hG hw1 he
  have hE : G.edgeFinset.Nonempty := edgeFinset_nonempty_of_connected hG (by decide)
  have hw0 : ∀ e ∈ G.edgeSet, 0 ≤ w e := fun e he ↦ (schurClique_conductanceSym2_pos ha e he).le
  have hrisk : localRisk G w (treeMarginal G μUnif) = 5 / 4 := by
    rw [localRisk_eq_sup_leverage_div hE hw0 hp_unif]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hE _ fun e he ↦ ?_
      have heS : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
      induction e using Sym2.ind with
      | _ i j =>
        have hij : i ≠ j := (SimpleGraph.mem_edgeSet _).mp heS
        rw [hlev i j hij, hmarg i j hij]
        fin_cases i <;> fin_cases j <;> simp_all [a] <;> norm_num
    · have hmem12 : s((1 : Fin 3), 2) ∈ G.edgeFinset := by decide
      have hval12 : edgeLeverageScore G w s(1, 2) / treeMarginal G μUnif s(1, 2) = 5 / 4 := by
        rw [hlev 1 2 (by decide), hmarg 1 2 (by decide)]; simp [a]; norm_num
      rw [← hval12]
      exact Finset.le_sup' (fun e ↦ edgeLeverageScore G w e / treeMarginal G μUnif e) hmem12
  refine ⟨hdist, hmass, hmarg, hne12, hrisk, ?_,
    castOne_localRisk_schurClique_eq_one (by decide) ha⟩
  rw [hrisk]; norm_num

end ContrastWitness

end Papers.arxiv_2609_09255

end
