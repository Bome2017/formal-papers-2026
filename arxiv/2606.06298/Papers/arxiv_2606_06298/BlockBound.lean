module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiu Huang, Licheng Zhang, "On the
   maximum number of edges of k-cacti", arXiv:2606.06298, https://arxiv.org/abs/2606.06298.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06298.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Decomposition and Square-Root Edge Bound for $k$-Cacti

This module formalizes the block-decomposition analysis and the $O(\sqrt{k}\, n)$ upper bound on the
number of edges of an $n$-vertex $k$-cactus from Section 2 of Yuanqiu Huang and Licheng Zhang,
*On the maximum number of edges of $k$-cacti* (`arXiv:2606.06298v2`).

## Main declarations

- `Papers.arxiv_2606_06298.card_edgeFinset_le_of_isBiconnected`,
  `Papers.arxiv_2606_06298.card_edgeFinset_le_of_isVertexConnected_two`: for a biconnected (or
  $2$-vertex-connected) $k$-cactus $G$, $|E(G)| \le |V(G)| + k - 1$.
- `Papers.arxiv_2606_06298.edgeCycleCount_le_of_embedding`,
  `Papers.arxiv_2606_06298.IsKCactus.of_embedding`,
  `Papers.arxiv_2606_06298.IsKCactus.induce`,
  `Papers.arxiv_2606_06298.card_edgeFinset_induce_block_le_min`: monotonicity of edge cycle
  counts under graph embeddings, induced-subgraph inheritance of `IsKCactus`, and the block bound
  $|E(B)| \le \min\{|V(B)| + k - 1, \binom{|V(B)|}{2}\}$.
- `Papers.arxiv_2606_06298.blockThresholdRoot`,
  `Papers.arxiv_2606_06298.min_add_choose_two_le_secant`,
  `Papers.arxiv_2606_06298.card_edgeFinset_induce_block_le_secant`: the quadratic root
  $v_0 = (3 + \sqrt{1 + 8k}) / 2$ of $\binom{x}{2} = x + k - 1$ and the secant bound
  $|E(B)| \le (v_0 / 2)(|V(B)| - 1)$.
- `Papers.arxiv_2606_06298.ncard_edgeSet_eq_sum_blocks`,
  `Papers.arxiv_2606_06298.sum_ncard_blocks_sub_one_eq`,
  `Papers.arxiv_2606_06298.isKCactus_sup_edge_of_not_reachable`: block-cut tree summation
  identities $|E(G)| = \sum_{B \in \mathcal{B}} |E(B)|$ and
  $\sum_{B \in \mathcal{B}} (|V(B)| - 1) = |V(G)| - 1$ for connected graphs, and bridge addition
  between distinct connected components preserving `IsKCactus`.
- `Papers.arxiv_2606_06298.ncard_edgeSet_le_sqrt_bound`,
  `Papers.arxiv_2606_06298.card_edgeFinset_le_sqrt_bound`: for every nonempty $n$-vertex
  $k$-cactus $G$, $|E(G)| \le \frac{3 + \sqrt{1 + 8k}}{4}(n - 1)$.

## Source correspondence

Corresponds to Section 2 of `The_density_of_k-cacti_hz.tex` (`arXiv:2606.06298v2`):
- Lemma 2.1 (`The_density_of_k-cacti_hz.tex:550-555`): `card_edgeFinset_le_of_isBiconnected`,
  `card_edgeFinset_le_of_isVertexConnected_two`.
- Proposition 2.2 (`The_density_of_k-cacti_hz.tex:561-568`, including Claim 2.3 at `:575-580`,
  Claim 2.4 at `:592-597`, block-cut tree summation, and bridge-addition reduction; `[Nonempty V]`
  makes explicit the standard nonempty-graph convention $n \ge 1$):
  `card_edgeFinset_induce_block_le_min`, `blockThresholdRoot`, `min_add_choose_two_le_secant`,
  `card_edgeFinset_induce_block_le_secant`, `ncard_edgeSet_eq_sum_blocks`,
  `sum_ncard_blocks_sub_one_eq`, `isKCactus_sup_edge_of_not_reachable`,
  `ncard_edgeSet_le_sqrt_bound`, `card_edgeFinset_le_sqrt_bound`.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_06298

open SimpleGraph

/-! ### Biconnected $k$-cactus edge bound -/

/-- Every biconnected $k$-cactus $G$ on a finite vertex set $V$ satisfies
$|E(G)| \le |V| + k - 1$. -/
theorem card_edgeFinset_le_of_isBiconnected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (hG : IsKCactus G k) (h2 : G.IsBiconnected) :
    G.edgeFinset.card ≤ Fintype.card V + k - 1 :=
  h2.card_edgeFinset_le_of_forall_edgeCycleCount_le ((isKCactus_iff G k).mp hG)

/-- Every $2$-vertex-connected $k$-cactus $G$ on a finite vertex set $V$ satisfies
$|E(G)| \le |V| + k - 1$. -/
theorem card_edgeFinset_le_of_isVertexConnected_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ} (hG : IsKCactus G k)
    (h2 : G.IsVertexConnected 2) :
    G.edgeFinset.card ≤ Fintype.card V + k - 1 :=
  card_edgeFinset_le_of_isBiconnected hG h2.isBiconnected

/-! ### Induced subgraphs and block size minimum bound -/

private def mapSimpleCycleEmbedding {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (φ : H ↪g G) (γ : SimpleCycle H) : SimpleCycle G :=
  ⟨γ.edges.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩, by
    obtain ⟨u, c, hc, hm⟩ := γ.isSimpleCycleEdgeSet
    refine ⟨φ u, c.map φ.toHom, hc.map φ.injective, fun e' ↦ ?_⟩
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Walk.edges_map, List.mem_map]
    exact ⟨fun ⟨a, ha, hφa⟩ ↦ ⟨a, (hm a).mp ha, hφa⟩,
      fun ⟨a, ha, hφa⟩ ↦ ⟨a, (hm a).mpr ha, hφa⟩⟩⟩

private lemma mapSimpleCycleEmbedding_injective {W V : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} (φ : H ↪g G) :
    Function.Injective (mapSimpleCycleEmbedding φ) := by
  intro γ₁ γ₂ h
  have hed : (mapSimpleCycleEmbedding φ γ₁).edges = (mapSimpleCycleEmbedding φ γ₂).edges :=
    congrArg SimpleCycle.edges h
  simp only [mapSimpleCycleEmbedding, SimpleCycle.edges_mk, Finset.map_inj] at hed
  exact SimpleCycle.ext hed

/-- Graph embeddings do not decrease target edge cycle multiplicities: every simple cycle of $H$
containing $e$ maps injectively to a simple cycle of $G$ containing $e.\mathrm{map}(\varphi)$. -/
theorem edgeCycleCount_le_of_embedding {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H ↪g G) (e : Sym2 W) :
    edgeCycleCount H e ≤ edgeCycleCount G (e.map φ) := by
  classical
  rw [SimpleGraph.edgeCycleCount_def, SimpleGraph.edgeCycleCount_def]
  refine Finset.card_le_card_of_injOn (mapSimpleCycleEmbedding φ) ?_ ?_
  · intro γ hγ
    rw [Finset.mem_coe, Finset.mem_filter] at hγ ⊢
    refine ⟨G.mem_allSimpleCycles _, ?_⟩
    simp only [mapSimpleCycleEmbedding, SimpleCycle.edges_mk, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨e, hγ.2, rfl⟩
  · intro γ₁ _ γ₂ _ h
    exact mapSimpleCycleEmbedding_injective φ h

/-- Any graph embedding $\varphi : H \hookrightarrow G$ pulls the $k$-cactus property back from
$G$ to $H$. -/
theorem IsKCactus.of_embedding {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} {k : ℕ} (hG : IsKCactus G k) (φ : H ↪g G) :
    IsKCactus H k := by
  rw [isKCactus_iff]
  intro e he
  have heG : e.map φ ∈ G.edgeSet := by
    induction e using Sym2.ind with
    | _ a b =>
      exact G.mem_edgeSet.mpr (φ.map_adj_iff.mpr (H.mem_edgeSet.mp he))
  exact (edgeCycleCount_le_of_embedding φ e).trans ((isKCactus_iff G k).mp hG (e.map φ) heG)

/-- Every induced subgraph $G[B]$ of a $k$-cactus $G$ is again a $k$-cactus. -/
theorem IsKCactus.induce {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKCactus G k) (B : Set V) [Fintype B] :
    IsKCactus (G.induce B) k :=
  hG.of_embedding (Embedding.induce B)

/-- For every block $B$ of a $k$-cactus $G$, the induced block $G[B]$ has at most
$\min\{|B| + k - 1, \binom{|B|}{2}\}$ edges. -/
theorem card_edgeFinset_induce_block_le_min {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKCactus G k) {B : Set V} [Fintype B] [Fintype (G.induce B).edgeSet]
    (hB : G.IsBlock B) :
    (G.induce B).edgeFinset.card ≤ min (Fintype.card B + k - 1) ((Fintype.card B).choose 2) := by
  have hbiconn : (G.induce B).IsBiconnected :=
    isBiconnected_iff.mpr ⟨hB.connected, hB.not_isCutVertex⟩
  exact le_min (card_edgeFinset_le_of_isBiconnected (hG.induce B) hbiconn)
    (G.induce B).card_edgeFinset_le_card_choose_two

/-! ### Quadratic root $v_0$ and the secant-line block bound -/

/-- The positive root $v_0(k) = (3 + \sqrt{1 + 8k}) / 2$ of the quadratic equation
$\binom{x}{2} = x + k - 1$. -/
noncomputable def blockThresholdRoot (k : ℕ) : ℝ :=
  (3 + Real.sqrt (1 + 8 * (k : ℝ))) / 2

/-- Explicit formula for `blockThresholdRoot`. -/
theorem blockThresholdRoot_def (k : ℕ) :
    blockThresholdRoot k = (3 + Real.sqrt (1 + 8 * (k : ℝ))) / 2 := by
  rfl

/-- Exact evaluation $v_0(0) = 2$, matching the forest bound $|E(G)| \le n - 1$. -/
@[simp]
theorem blockThresholdRoot_zero : blockThresholdRoot 0 = 2 := by
  rw [blockThresholdRoot_def]
  norm_num

/-- Exact evaluation $v_0(1) = 3$, matching the cactus bound $|E(G)| \le \frac{3}{2}(n - 1)$. -/
@[simp]
theorem blockThresholdRoot_one : blockThresholdRoot 1 = 3 := by
  rw [blockThresholdRoot_def]
  have h9 : Real.sqrt (1 + 8 * ((1 : ℕ) : ℝ)) = 3 := by
    rw [show (1 : ℝ) + 8 * ((1 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [h9]
  norm_num

/-- For every $k \in \mathbb{N}$, $v_0(k) \ge 2$. -/
theorem two_le_blockThresholdRoot (k : ℕ) : 2 ≤ blockThresholdRoot k := by
  rw [blockThresholdRoot_def]
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + 8 * (k : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  linarith

/-- Quadratic root identity: $v_0(k)(v_0(k) - 1) / 2 = v_0(k) + k - 1$. -/
theorem blockThresholdRoot_choose_two_eq (k : ℕ) :
    blockThresholdRoot k * (blockThresholdRoot k - 1) / 2 =
      blockThresholdRoot k + (k : ℝ) - 1 := by
  set s : ℝ := Real.sqrt (1 + 8 * (k : ℝ))
  have hs : s ^ 2 = 1 + 8 * (k : ℝ) := Real.sq_sqrt (by positivity)
  rw [blockThresholdRoot_def]
  change ((3 + s) / 2) * ((3 + s) / 2 - 1) / 2 = (3 + s) / 2 + (k : ℝ) - 1
  nlinarith

/-- Secant-line upper bound: for every $k \in \mathbb{N}$ and every integer $v \ge 1$,
$\min\{v + k - 1, \binom{v}{2}\} \le \frac{v_0(k)}{2}(v - 1)$. -/
theorem min_add_choose_two_le_secant (k v : ℕ) (hv : 1 ≤ v) :
    ((min (v + k - 1) (v.choose 2) : ℕ) : ℝ) ≤
      (blockThresholdRoot k / 2) * ((v : ℝ) - 1) := by
  rw [Nat.cast_min]
  set v₀ : ℝ := blockThresholdRoot k
  have hv₀_ge : 2 ≤ v₀ := two_le_blockThresholdRoot k
  have hv₀_eq : v₀ * (v₀ - 1) / 2 = v₀ + (k : ℝ) - 1 := blockThresholdRoot_choose_two_eq k
  have hv_real : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hchoose : (v.choose 2 : ℝ) = (v : ℝ) * ((v : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ v
  have hadd_sub : ((v + k - 1 : ℕ) : ℝ) = (v : ℝ) + (k : ℝ) - 1 := by
    have hvk : 1 ≤ v + k := by omega
    rw [Nat.cast_sub hvk, Nat.cast_add, Nat.cast_one]
  by_cases hle : (v : ℝ) ≤ v₀
  · refine (min_le_right _ _).trans ?_
    rw [hchoose]
    nlinarith
  · push Not at hle
    refine (min_le_left _ _).trans ?_
    rw [hadd_sub]
    nlinarith

/-- Every block $B$ of a $k$-cactus $G$ satisfies the secant-line edge bound
$|E(B)| \le \frac{v_0(k)}{2}(|B| - 1)$. -/
theorem card_edgeFinset_induce_block_le_secant {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hG : IsKCactus G k) {B : Set V} [Fintype B] [Fintype (G.induce B).edgeSet]
    (hB : G.IsBlock B) :
    ((G.induce B).edgeFinset.card : ℝ) ≤
      (blockThresholdRoot k / 2) * ((Fintype.card B : ℝ) - 1) := by
  have hmin : ((G.induce B).edgeFinset.card : ℝ) ≤
      ((min (Fintype.card B + k - 1) ((Fintype.card B).choose 2) : ℕ) : ℝ) := by
    exact_mod_cast card_edgeFinset_induce_block_le_min hG hB
  have hne : Nonempty B := hB.nonempty.to_subtype
  have hv : 1 ≤ Fintype.card B := Fintype.card_pos
  exact hmin.trans (min_add_choose_two_le_secant k (Fintype.card B) hv)

private lemma ncard_edgeSet_induce_block_le_secant {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hG : IsKCactus G k) {B : Set V} (hB : G.IsBlock B) :
    ((G.induce B).edgeSet.ncard : ℝ) ≤
      (blockThresholdRoot k / 2) * ((B.ncard : ℝ) - 1) := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Fintype (G.induce B).edgeSet := Fintype.ofFinite _
  have h := card_edgeFinset_induce_block_le_secant hG hB
  have hE : (G.induce B).edgeSet.ncard = (G.induce B).edgeFinset.card := by
    rw [← (G.induce B).coe_edgeFinset, Set.ncard_coe_finset]
  have hV : B.ncard = Fintype.card B := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rwa [hE, hV]

/-! ### Block-cut tree summation identities -/

/-- The edge set of any finite simple graph $G$ partitions across its blocks:
$|E(G)| = \sum_{B \in \mathcal{B}} |E(G[B])|$. -/
theorem ncard_edgeSet_eq_sum_blocks {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.BlockVertex] :
    G.edgeSet.ncard = ∑ B : G.BlockVertex, (G.induce B.1).edgeSet.ncard := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let edgesIn : G.BlockVertex → Finset (Sym2 V) :=
    fun B ↦ G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ B.1
  have hcard_block : ∀ B : G.BlockVertex,
      (G.induce B.1).edgeSet.ncard = (edgesIn B).card := by
    intro B
    have himg : Sym2.map (Subtype.val : B.1 → V) '' (G.induce B.1).edgeSet =
        (edgesIn B : Set (Sym2 V)) := by
      ext e
      simp only [Set.mem_image, Finset.mem_coe, edgesIn, Finset.mem_filter, mem_edgeFinset]
      constructor
      · rintro ⟨e', he', rfl⟩
        induction e' using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a.1 b.1 := (G.induce B.1).mem_edgeSet.mp he'
          refine ⟨G.mem_edgeSet.mpr hadj, fun x hx ↦ ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact a.2
          · exact b.2
      · rintro ⟨heG, hmemB⟩
        induction e using Sym2.ind with
        | _ u v =>
          have hu : u ∈ B.1 := hmemB u (Sym2.mem_mk_left u v)
          have hv : v ∈ B.1 := hmemB v (Sym2.mem_mk_right u v)
          refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
          exact (G.induce B.1).mem_edgeSet.mpr (G.mem_edgeSet.mp heG)
    rw [← Set.ncard_coe_finset (edgesIn B), ← himg,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset G.BlockVertex)) edgesIn := by
    intro B₁ _ B₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    simp only [edgesIn, Finset.mem_filter, mem_edgeFinset] at he₁ he₂
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeSet.mp he₁.1
      have heq : B₁.1 = B₂.1 :=
        B₁.2.eq_of_adj_mem B₂.2 hadj
          (he₁.2 u (Sym2.mem_mk_left u v)) (he₁.2 v (Sym2.mem_mk_right u v))
          (he₂.2 u (Sym2.mem_mk_left u v)) (he₂.2 v (Sym2.mem_mk_right u v))
      exact hne (Subtype.ext heq)
  have hunion : (Finset.univ : Finset G.BlockVertex).biUnion edgesIn = G.edgeFinset := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, edgesIn, Finset.mem_filter]
    refine ⟨fun ⟨_, h⟩ ↦ h.1, fun heF ↦ ?_⟩
    have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp heF
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨B, hB, huv⟩ := (G.mem_edgeSet.mp heG).exists_isBlock_superset_pair
      have huB : u ∈ B := huv (Set.mem_insert u {v})
      have hvB : v ∈ B := huv (Set.mem_insert_of_mem u (Set.mem_singleton v))
      refine ⟨⟨B, hB⟩, heF, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← hunion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun B _ ↦ (hcard_block B).symm

/-- For every connected finite simple graph $G$, summing $|B| - 1$ over all blocks
$B \in \mathcal{B}$ equals $|V| - 1$. -/
theorem sum_ncard_blocks_sub_one_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.BlockVertex] (hconn : G.Connected) :
    (∑ B : G.BlockVertex, (B.1.ncard - 1)) = Fintype.card V - 1 := by
  classical
  let _ : Fintype G.CutVertex := Fintype.ofFinite G.CutVertex
  let _ : Fintype G.blockCutGraph.edgeSet := Fintype.ofFinite _
  have htree : G.blockCutGraph.IsTree := G.blockCutGraph_isTree_iff.mpr hconn
  have hposV : 1 ≤ Fintype.card V := @Fintype.card_pos V _ hconn.nonempty
  have hB_pos : ∀ B : G.BlockVertex, 1 ≤ B.1.ncard :=
    fun B ↦ (Set.ncard_pos B.1.toFinite).mpr B.2.nonempty
  -- Double-count the incidence finset `{(B, v) : G.BlockVertex × V | v ∈ B.1}`.
  let inc : Finset (G.BlockVertex × V) :=
    Finset.univ.filter fun p : G.BlockVertex × V ↦ p.2 ∈ p.1.1
  have hinc_by_B : inc.card = ∑ B : G.BlockVertex, B.1.ncard := by
    change ((Finset.univ : Finset (G.BlockVertex × V)).filter fun p ↦ p.2 ∈ p.1.1).card = _
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [← Finset.card_filter, Set.ncard_eq_toFinset_card B.1 B.1.toFinite]
    congr 1
    ext v
    simp
  have hsum_sub :
      (∑ B : G.BlockVertex, (B.1.ncard - 1)) + Fintype.card G.BlockVertex = inc.card := by
    rw [hinc_by_B, ← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun B _ ↦ Nat.sub_add_cancel (hB_pos B)
  -- Now count `inc` by vertex `v : V`, splitting into cut vertices and non-cut vertices.
  let blocksOf : V → Finset G.BlockVertex :=
    fun v ↦ Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ B.1
  have hinc_by_V : inc.card = ∑ v : V, (blocksOf v).card := by
    change ((Finset.univ : Finset (G.BlockVertex × V)).filter fun p ↦ p.2 ∈ p.1.1).card = _
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
    exact Finset.sum_congr rfl fun v _ ↦ (Finset.card_filter _ _).symm
  have hnoncut_one : ∀ v : V, ¬ G.IsCutVertex v → (blocksOf v).card = 1 := by
    intro v hnc
    obtain ⟨B, ⟨hB, hvB⟩, huniq⟩ := G.not_isCutVertex_iff_existsUnique_isBlock_mem.mp hnc
    have hsingleton : blocksOf v = {⟨B, hB⟩} := by
      ext B'
      simp only [blocksOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hvB' ↦ Subtype.ext (huniq B'.1 ⟨B'.2, hvB'⟩), fun h ↦ h ▸ hvB⟩
    rw [hsingleton, Finset.card_singleton]
  -- Split `Finset.univ : Finset V` by `G.IsCutVertex`.
  let cutSet : Finset V := Finset.univ.filter fun v : V ↦ G.IsCutVertex v
  let noncutSet : Finset V := Finset.univ.filter fun v : V ↦ ¬ G.IsCutVertex v
  have hpart_sum :
      (∑ v : V, (blocksOf v).card) =
        (∑ v ∈ cutSet, (blocksOf v).card) + (∑ v ∈ noncutSet, (blocksOf v).card) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V ↦ G.IsCutVertex v)]
  have hnoncut_sum : (∑ v ∈ noncutSet, (blocksOf v).card) = noncutSet.card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp only [noncutSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hnoncut_one v hv
  have hcut_card : cutSet.card = Fintype.card G.CutVertex := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun v hv ↦ (⟨v, (Finset.mem_filter.mp hv).2⟩ : G.CutVertex))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
    intro c _
    exact ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, Subtype.ext rfl⟩
  have hcard_V_split : cutSet.card + noncutSet.card = Fintype.card V := by
    simpa [cutSet, noncutSet] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun v : V ↦ G.IsCutVertex v)
  -- Identify `∑ v ∈ cutSet, (blocksOf v).card` with `G.blockCutGraph.edgeFinset.card`.
  let cutInc : Finset (G.BlockVertex × G.CutVertex) :=
    Finset.univ.filter fun p : G.BlockVertex × G.CutVertex ↦ (p.2 : V) ∈ p.1.1
  have hcut_sum_eq_cutInc : (∑ v ∈ cutSet, (blocksOf v).card) = cutInc.card := by
    have h1 : (∑ v ∈ cutSet, (blocksOf v).card) = ∑ c : G.CutVertex, (blocksOf c.1).card := by
      refine Finset.sum_bij (fun v hv ↦ (⟨v, (Finset.mem_filter.mp hv).2⟩ : G.CutVertex))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun c _ ↦ ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [h1]
    symm
    change ((Finset.univ : Finset (G.BlockVertex × G.CutVertex)).filter
      fun p ↦ (p.2 : V) ∈ p.1.1).card = _
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
    exact Finset.sum_congr rfl fun c _ ↦ (Finset.card_filter _ _).symm
  have hcutInc_eq_edges : cutInc.card = G.blockCutGraph.edgeFinset.card := by
    refine Finset.card_bij
      (fun p _ ↦ s((.inl p.1 : G.BlockCutVertex), (.inr p.2 : G.BlockCutVertex))) ?_ ?_ ?_
    · intro ⟨B, c⟩ hp
      simp only [cutInc, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact G.blockCutGraph.mem_edgeFinset.mpr
        (G.blockCutGraph.mem_edgeSet.mpr ((G.blockCutGraph_adj_block_cutVertex B c).mpr hp))
    · intro ⟨B₁, c₁⟩ _ ⟨B₂, c₂⟩ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨hB, hc⟩ | ⟨hBC, _⟩
      · exact Prod.ext (Sum.inl.inj hB) (Sum.inr.inj hc)
      · exact (Sum.inl_ne_inr hBC).elim
    · intro e heF
      have heT : e ∈ G.blockCutGraph.edgeSet := G.blockCutGraph.mem_edgeFinset.mp heF
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G.blockCutGraph.Adj x y := G.blockCutGraph.mem_edgeSet.mp heT
        cases x with
        | inl B =>
          cases y with
          | inl C => exact (G.not_blockCutGraph_adj_block_block B C hxy).elim
          | inr c =>
            refine ⟨(B, c), ?_, rfl⟩
            simp only [cutInc, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (G.blockCutGraph_adj_block_cutVertex B c).mp hxy
        | inr c =>
          cases y with
          | inl B =>
            refine ⟨(B, c), ?_, Sym2.eq_swap⟩
            simp only [cutInc, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (G.blockCutGraph_adj_cutVertex_block c B).mp hxy
          | inr d => exact (G.not_blockCutGraph_adj_cutVertex_cutVertex c d hxy).elim
  have htree_edges :
      G.blockCutGraph.edgeFinset.card + 1 =
        Fintype.card G.BlockVertex + Fintype.card G.CutVertex := by
    have h := htree.card_edgeFinset
    rwa [Fintype.card_sum] at h
  omega

/-! ### Bridge addition between components and main $\sqrt{k}$ bound -/

private lemma exists_cons_of_isCycle_first_or_rev {V : Type*} {K : SimpleGraph V}
    {u v : V} {c : K.Walk u u} (hc : c.IsCycle) (huv : u ≠ v) (hmem : s(u, v) ∈ c.edges) :
    K.Adj u v ∧ ∃ q : K.Walk v u, q.IsPath ∧ s(u, v) ∉ q.edges := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ w₁ _ h₁ r₁ =>
    rcases (Walk.cons_isCycle_iff r₁ h₁).mp hc with ⟨hr₁, hnot₁⟩
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | hmem_r₁
    · have hvw : v = w₁ :=
        (Sym2.eq_iff.mp heq).elim (fun h ↦ h.2) (fun h ↦ (huv h.2.symm).elim)
      subst hvw
      exact ⟨h₁, r₁, hr₁, hnot₁⟩
    · have hnn : ¬ r₁.Nil := Walk.not_nil_of_isCycle_cons hc
      have hmem_rev : s(u, v) ∈ r₁.reverse.edges := by
        rwa [Walk.edges_reverse, List.mem_reverse]
      have hsnd : v = r₁.reverse.snd := hr₁.reverse.eq_snd_of_mem_edges hmem_rev
      cases hrr : r₁.reverse with
      | nil =>
        exfalso
        apply hnn
        rw [← Walk.length_eq_zero_iff, ← Walk.length_reverse, hrr]
        rfl
      | @cons _ w₂ _ h₂ q₂ =>
        have hvw₂ : v = w₂ := by simpa [hrr] using hsnd
        subst hvw₂
        have hcrev : (Walk.cons h₁ r₁).reverse = Walk.cons h₂ (q₂.concat h₁.symm) := by
          rw [Walk.reverse_cons, hrr, Walk.cons_append, ← Walk.concat_eq_append]
        have hc' : (Walk.cons h₂ (q₂.concat h₁.symm)).IsCycle := hcrev ▸ hc.reverse
        rcases (Walk.cons_isCycle_iff (q₂.concat h₁.symm) h₂).mp hc' with ⟨hq', hnot'⟩
        exact ⟨h₂, q₂.concat h₁.symm, hq', hnot'⟩

private lemma edge_subset_of_sup_edge_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    {x : Sym2 V} (hxK : x ∈ (G ⊔ SimpleGraph.edge u v).edgeSet) (hx_ne : x ≠ s(u, v)) :
    x ∈ G.edgeSet := by
  induction x using Sym2.ind with
  | _ a b =>
    rw [mem_edgeSet] at hxK ⊢
    rcases hxK with hG_ab | hedge_ab
    · exact hG_ab
    · exfalso
      rcases ((SimpleGraph.edge_adj u v a b).mp hedge_ab).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hx_ne rfl
      · exact hx_ne Sym2.eq_swap

/-- Adding an edge between two vertices in distinct connected components of a $k$-cactus $G$
adds a bridge lying on no simple cycles and therefore preserves the $k$-cactus property. -/
theorem isKCactus_sup_edge_of_not_reachable {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hG : IsKCactus G k) {u v : V} (hnot : ¬ G.Reachable u v) :
    IsKCactus (G ⊔ SimpleGraph.edge u v) k := by
  classical
  let K : SimpleGraph V := G ⊔ SimpleGraph.edge u v
  have huv : u ≠ v := fun h ↦ hnot (h ▸ Reachable.rfl)
  have hno_uv_cycle : ∀ {w : V} (c : K.Walk w w), c.IsCycle → s(u, v) ∉ c.edges := by
    intro w c hc hmem
    have hu : u ∈ c.support := c.fst_mem_support_of_mem_edges hmem
    let c₀ := c.rotate u hu
    have hc₀ : c₀.IsCycle := hc.rotate hu
    have hmem₀ : s(u, v) ∈ c₀.edges := (c.rotate_edges u hu).mem_iff.mpr hmem
    obtain ⟨_, q, _, hnot_uv⟩ := exists_cons_of_isCycle_first_or_rev hc₀ huv hmem₀
    have hqG : ∀ x ∈ q.edges, x ∈ G.edgeSet := fun x hx ↦
      edge_subset_of_sup_edge_ne (q.edges_subset_edgeSet hx) (fun h ↦ hnot_uv (h ▸ hx))
    exact hnot (q.transfer G hqG).reachable.symm
  have hcycle_iff : ∀ s : Finset (Sym2 V),
       K.IsSimpleCycleEdgeSet s ↔ G.IsSimpleCycleEdgeSet s := by
    intro s
    constructor
    · rintro ⟨w, c, hc, hm⟩
      have hsub : ∀ x ∈ c.edges, x ∈ G.edgeSet := fun x hx ↦
        edge_subset_of_sup_edge_ne (c.edges_subset_edgeSet hx)
          (fun h ↦ hno_uv_cycle c hc (h ▸ hx))
      refine ⟨w, c.transfer G hsub, hc.transfer hsub, fun x ↦ ?_⟩
      rw [hm x, Walk.edges_transfer]
    · rintro ⟨w, c, hc, hm⟩
      have hsub : ∀ x ∈ c.edges, x ∈ K.edgeSet := fun x hx ↦
        edgeSet_mono (le_sup_left : G ≤ K) (c.edges_subset_edgeSet hx)
      refine ⟨w, c.transfer K hsub, hc.transfer hsub, fun x ↦ ?_⟩
      rw [hm x, Walk.edges_transfer]
  rw [isKCactus_iff]
  intro e heK
  by_cases he_uv : e = s(u, v)
  · subst he_uv
    have hzero : edgeCycleCount K s(u, v) = 0 := by
      classical
      rw [SimpleGraph.edgeCycleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro γ _ heγ
      obtain ⟨w, c, hc, rfl⟩ := γ.exists_ofWalk_eq
      exact hno_uv_cycle c hc heγ
    rw [hzero]
    exact Nat.zero_le k
  · have heG : e ∈ G.edgeSet := edge_subset_of_sup_edge_ne heK he_uv
    have heq_count : edgeCycleCount K e = edgeCycleCount G e := by
      classical
      rw [SimpleGraph.edgeCycleCount_def, SimpleGraph.edgeCycleCount_def]
      refine Finset.card_bij
        (fun γ _ ↦ (⟨γ.edges, (hcycle_iff γ.edges).mp γ.isSimpleCycleEdgeSet⟩ : SimpleCycle G))
        (fun γ hγ ↦ Finset.mem_filter.mpr ⟨G.mem_allSimpleCycles _, (Finset.mem_filter.mp hγ).2⟩)
        (fun γ₁ _ γ₂ _ h ↦ SimpleCycle.ext (by simpa using congrArg (fun δ ↦ δ.edges) h)) ?_
      intro γ hγ
      exact ⟨⟨γ.edges, (hcycle_iff γ.edges).mpr γ.isSimpleCycleEdgeSet⟩,
        Finset.mem_filter.mpr ⟨K.mem_allSimpleCycles _, (Finset.mem_filter.mp hγ).2⟩,
        SimpleCycle.ext rfl⟩
    rw [heq_count]
    exact (isKCactus_iff G k).mp hG e heG

private lemma ncard_edgeSet_le_sqrt_bound_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hG : IsKCactus G k) (hconn : G.Connected) :
    (G.edgeSet.ncard : ℝ) ≤
      ((3 + Real.sqrt (1 + 8 * (k : ℝ))) / 4) * ((Fintype.card V : ℝ) - 1) := by
  classical
  let _ : Fintype G.BlockVertex := Fintype.ofFinite G.BlockVertex
  have hE : (G.edgeSet.ncard : ℝ) =
      ∑ B : G.BlockVertex, ((G.induce B.1).edgeSet.ncard : ℝ) := by
    exact_mod_cast ncard_edgeSet_eq_sum_blocks G
  have hstep : (∑ B : G.BlockVertex, ((G.induce B.1).edgeSet.ncard : ℝ)) ≤
      ∑ B : G.BlockVertex, (blockThresholdRoot k / 2) * ((B.1.ncard : ℝ) - 1) :=
    Finset.sum_le_sum fun B _ ↦ ncard_edgeSet_induce_block_le_secant hG B.2
  have hB_cast : ∀ B : G.BlockVertex, ((B.1.ncard : ℝ) - 1) = ((B.1.ncard - 1 : ℕ) : ℝ) := by
    intro B
    have hpos : 1 ≤ B.1.ncard := (Set.ncard_pos B.1.toFinite).mpr B.2.nonempty
    rw [Nat.cast_sub hpos, Nat.cast_one]
  have hV_cast : ((Fintype.card V : ℝ) - 1) = ((Fintype.card V - 1 : ℕ) : ℝ) := by
    have hpos : 1 ≤ Fintype.card V := @Fintype.card_pos V _ hconn.nonempty
    rw [Nat.cast_sub hpos, Nat.cast_one]
  have hsum_V : (∑ B : G.BlockVertex, ((B.1.ncard : ℝ) - 1)) = (Fintype.card V : ℝ) - 1 := by
    calc
      (∑ B : G.BlockVertex, ((B.1.ncard : ℝ) - 1))
          = ∑ B : G.BlockVertex, ((B.1.ncard - 1 : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun B _ ↦ hB_cast B
      _ = ((∑ B : G.BlockVertex, (B.1.ncard - 1) : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
      _ = ((Fintype.card V - 1 : ℕ) : ℝ) := by rw [sum_ncard_blocks_sub_one_eq G hconn]
      _ = (Fintype.card V : ℝ) - 1 := hV_cast.symm
  have hroot_div : blockThresholdRoot k / 2 = (3 + Real.sqrt (1 + 8 * (k : ℝ))) / 4 := by
    rw [blockThresholdRoot_def]
    ring
  calc
    (G.edgeSet.ncard : ℝ)
        = ∑ B : G.BlockVertex, ((G.induce B.1).edgeSet.ncard : ℝ) := hE
    _ ≤ ∑ B : G.BlockVertex, (blockThresholdRoot k / 2) * ((B.1.ncard : ℝ) - 1) := hstep
    _ = (blockThresholdRoot k / 2) * ∑ B : G.BlockVertex, ((B.1.ncard : ℝ) - 1) := by
          rw [← Finset.mul_sum]
    _ = ((3 + Real.sqrt (1 + 8 * (k : ℝ))) / 4) * ((Fintype.card V : ℝ) - 1) := by
          rw [hsum_V, hroot_div]

/-- **Square-root edge bound (`Set.ncard` form)**: every finite $k$-cactus $G$ on a nonempty
vertex set $V$ satisfies $|E(G)| \le \frac{3 + \sqrt{1 + 8k}}{4}(|V| - 1)$. -/
theorem ncard_edgeSet_le_sqrt_bound {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} (hG : IsKCactus G k) :
    (G.edgeSet.ncard : ℝ) ≤
      ((3 + Real.sqrt (1 + 8 * (k : ℝ))) / 4) * ((Fintype.card V : ℝ) - 1) := by
  classical
  have hind : ∀ m : ℕ, ∀ (H : SimpleGraph V), IsKCactus H k →
      (Fintype.card V).choose 2 - H.edgeSet.ncard = m →
      (H.edgeSet.ncard : ℝ) ≤
        ((3 + Real.sqrt (1 + 8 * (k : ℝ))) / 4) * ((Fintype.card V : ℝ) - 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro H hH hm
      by_cases hconn : H.Connected
      · exact ncard_edgeSet_le_sqrt_bound_of_connected hH hconn
      · have hnot_pre : ¬ H.Preconnected := fun hpre ↦ hconn ⟨hpre⟩
        have hnot_ex : ∃ u v : V, ¬ H.Reachable u v := by
          by_contra! hall
          exact hnot_pre hall
        obtain ⟨u, v, hnot_reach⟩ := hnot_ex
        have huv : u ≠ v := fun h ↦ hnot_reach (h ▸ Reachable.rfl)
        let H' : SimpleGraph V := H ⊔ SimpleGraph.edge u v
        have hH' : IsKCactus H' k := isKCactus_sup_edge_of_not_reachable hH hnot_reach
        have hnot_mem : s(u, v) ∉ H.edgeSet := by
          rw [mem_edgeSet]
          exact fun hadj ↦ hnot_reach hadj.reachable
        have hedge_eq : H'.edgeSet = insert s(u, v) H.edgeSet := by
          ext x
          induction x using Sym2.ind with
          | _ a b =>
            simp only [H', mem_edgeSet, sup_adj, Set.mem_insert_iff, SimpleGraph.edge_adj,
              Sym2.eq_iff]
            constructor
            · rintro (hHab | ⟨hpair, _⟩)
              · exact Or.inr hHab
              · exact Or.inl hpair
            · rintro (hpair | hHab)
              · refine Or.inr ⟨hpair, ?_⟩
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact huv
                · exact huv.symm
              · exact Or.inl hHab
        have hncard_succ : H'.edgeSet.ncard = H.edgeSet.ncard + 1 := by
          rw [hedge_eq, Set.ncard_insert_of_notMem hnot_mem H.edgeSet.toFinite]
        have hH'_le_choose : H'.edgeSet.ncard ≤ (Fintype.card V).choose 2 := by
          let _ : Fintype H'.edgeSet := Fintype.ofFinite _
          rw [← H'.coe_edgeFinset, Set.ncard_coe_finset]
          exact H'.card_edgeFinset_le_card_choose_two
        have hlt : (Fintype.card V).choose 2 - H'.edgeSet.ncard < m := by omega
        have hbound' := ih _ hlt H' hH' rfl
        have hle_real : (H.edgeSet.ncard : ℝ) ≤ (H'.edgeSet.ncard : ℝ) :=
          Nat.cast_le.mpr (by omega)
        exact hle_real.trans hbound'
  exact hind _ G hG rfl

/-- **Square-root edge bound**: every finite $k$-cactus $G$ on a nonempty vertex set $V$ satisfies
$|E(G)| \le \frac{3 + \sqrt{1 + 8k}}{4}(|V| - 1)$. -/
theorem card_edgeFinset_le_sqrt_bound {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ} (hG : IsKCactus G k) :
    (G.edgeFinset.card : ℝ) ≤
      ((3 + Real.sqrt (1 + 8 * (k : ℝ))) / 4) * ((Fintype.card V : ℝ) - 1) := by
  have h := ncard_edgeSet_le_sqrt_bound hG
  rwa [← G.coe_edgeFinset, Set.ncard_coe_finset] at h

end Papers.arxiv_2606_06298
