module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16078.BipartiteDuality
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Split-Join and Stackelberg Splitting Lemmas

This module formalizes Section 2.3 of Dominik Scheder and Johannes Tantow,
*Solving Stackelberg Vertex Cover on trees using split and join* (`arXiv:2607.16078`):

* **Lemma `lemma-join-split`** (Split-Join Lemma): joining and splitting minimum-weight vertex
  covers at a cut vertex `u`, including the integral weight-splitting preservation statement.
* **Lemma `lemma-stackelberg-splitting`** (Splitting a Stackelberg instance at a committed
  vertex): joining and splitting feasible pricing schemes and weight functions when `u` carries
  a Yes- or No-commitment, including integral preservation.
* **Corollary `eqn-split-at-priceable`**: additive decomposition of `opt(G, w, C)` when splitting
  at a committed priceable vertex `u ∈ P`.
* **Corollary `col-split-fix` (`eqn-split-at-fixed-price`)**: supremum-of-sums decomposition of
  `opt(G, w, C)` over weight splits when splitting at a committed fixed-price vertex `u ∈ F`.

## Main results

* `Papers.arxiv_2607_16078.splitJoin_join`, `splitJoin_split_real`, `splitJoin_split_nat`,
  `splitJoin_split_ennreal`, `splitJoin_split_ennreal_nat` (`lemma-join-split`).
* `Papers.arxiv_2607_16078.stackelbergSplitting_join`, `stackelbergSplitting_split`,
  `stackelbergSplitting_split_nat` (`lemma-stackelberg-splitting`).
* `Papers.arxiv_2607_16078.optRev_split_at_priceable` (`eqn-split-at-priceable`).
* `Papers.arxiv_2607_16078.optRev_split_at_fixed_price` (`col-split-fix`).
-/

public section

namespace Papers.arxiv_2607_16078

open scoped ENNReal NNReal BigOperators

/-! ### Helper Lemmas on Edge Partitions and Sums -/

section Helpers

variable {V ι : Type*}

/-- Lift an edge `e` of an induced subgraph `G[S]` to `Sym2 V`. -/
private def liftEdge {S : Finset V} (e : Sym2 {v // v ∈ S}) : Sym2 V :=
  Sym2.map Subtype.val e

private lemma liftEdge_injective {S : Finset V} : Function.Injective (liftEdge (S := S)) :=
  Sym2.map.injective Subtype.val_injective

private lemma liftEdge_mem_edgeSet {G : SimpleGraph V} {S : Finset V}
    {e : Sym2 {v // v ∈ S}} :
    liftEdge e ∈ G.edgeSet ↔ e ∈ (inducedSubgraph G S).edgeSet := by
  induction e using Sym2.ind with
  | _ x y => rfl

/-- Sum of an edge function `y : Sym2 V → M` over `G.edgeFinset` splits cleanly across the
induced subgraphs of `IsSplitAt G u parts`. -/
private lemma sum_edges_split [Fintype V] [Fintype ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {parts : ι → Finset V}
    (hS : IsSplitAt G u parts) {M : Type*} [AddCommMonoid M] (y : Sym2 V → M) :
    ∑ e ∈ G.edgeFinset, y e =
      ∑ i : ι, ∑ e ∈ (inducedSubgraph G (parts i)).edgeFinset, y (liftEdge e) := by
  classical
  have hunion :
      G.edgeFinset =
        Finset.univ.biUnion fun i =>
          ((inducedSubgraph G (parts i)).edgeFinset).map ⟨liftEdge, liftEdge_injective⟩ := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨i, hai, hbi⟩ := hS.cover_edges he
        exact ⟨i, s(⟨a, hai⟩, ⟨b, hbi⟩), he, rfl⟩
    · rintro ⟨i, e', he', rfl⟩
      exact liftEdge_mem_edgeSet.mpr he'
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset ι) : Set ι) fun i =>
      ((inducedSubgraph G (parts i)).edgeFinset).map ⟨liftEdge, liftEdge_injective⟩ := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hei hej
    obtain ⟨ei, hei_mem, rfl⟩ := Finset.mem_map.mp hei
    obtain ⟨ej, hej_mem, heq⟩ := Finset.mem_map.mp hej
    induction ei using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a.1 b.1 := SimpleGraph.mem_edgeFinset.mp hei_mem
      induction ej using Sym2.ind with
      | _ c d =>
        have hlift : s(a.1, b.1) = s(c.1, d.1) := heq.symm
        have ha_j : a.1 ∈ parts j := by
          have hamem : a.1 ∈ s(c.1, d.1) := hlift ▸ Sym2.mem_mk_left a.1 b.1
          rcases Sym2.mem_iff.mp hamem with h | h
          · exact h ▸ c.2
          · exact h ▸ d.2
        have hb_j : b.1 ∈ parts j := by
          have hbmem : b.1 ∈ s(c.1, d.1) := hlift ▸ Sym2.mem_mk_right a.1 b.1
          rcases Sym2.mem_iff.mp hbmem with h | h
          · exact h ▸ c.2
          · exact h ▸ d.2
        have ha_u : a.1 = u := hS.inter_eq hij a.1 a.2 ha_j
        have hb_u : b.1 = u := hS.inter_eq hij b.1 b.2 hb_j
        exact hadj.ne (ha_u.trans hb_u.symm)
  rw [hunion, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_map]
  rfl

/-- At the cut vertex `u`, the incident edge sum splits across the parts. -/
private lemma sum_incidence_cut_split [Fintype V] [Fintype ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {parts : ι → Finset V}
    (hS : IsSplitAt G u parts) {M : Type*} [AddCommMonoid M] (y : Sym2 V → M) :
    ∑ e ∈ G.incidenceFinset u, y e =
      ∑ i : ι, ∑ e ∈ (inducedSubgraph G (parts i)).incidenceFinset ⟨u, hS.mem_parts i⟩,
        y (liftEdge e) := by
  classical
  have h1 :
      ∑ e ∈ G.incidenceFinset u, y e = ∑ e ∈ G.edgeFinset, if u ∈ e then y e else 0 := by
    rw [SimpleGraph.incidenceFinset_eq_filter, Finset.sum_filter]
  rw [h1, sum_edges_split hS]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SimpleGraph.incidenceFinset_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hiff : u ∈ liftEdge e ↔ (⟨u, hS.mem_parts i⟩ : {v // v ∈ parts i}) ∈ e := by
    induction e using Sym2.ind with
    | _ a b =>
      simp [liftEdge, Subtype.ext_iff]
  simp only [hiff]

/-- At any vertex `v ≠ u` in `parts i`, the incident edges in `G[parts i]` coincide with all
incident edges in `G`. -/
private lemma sum_incidence_noncut [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {parts : ι → Finset V}
    (hS : IsSplitAt G u parts) {i : ι} {v : V} (hv : v ∈ parts i) (hvu : v ≠ u)
    {M : Type*} [AddCommMonoid M] (y : Sym2 V → M) :
    ∑ e ∈ (inducedSubgraph G (parts i)).incidenceFinset ⟨v, hv⟩, y (liftEdge e) =
      ∑ e ∈ G.incidenceFinset v, y e := by
  classical
  refine Finset.sum_nbij liftEdge ?_ (fun _ _ _ _ h => liftEdge_injective h) ?_ (fun _ _ => rfl)
  · intro e he
    rw [SimpleGraph.mem_incidenceFinset] at he ⊢
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mk'_mem_incidenceSet_iff] at he
      change s(a.1, b.1) ∈ G.incidenceSet v
      rw [SimpleGraph.mk'_mem_incidenceSet_iff]
      exact ⟨he.1, he.2.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
  · intro e he
    rw [Finset.mem_coe, SimpleGraph.mem_incidenceFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mk'_mem_incidenceSet_iff] at he
      obtain ⟨j, haj, hbj⟩ := hS.cover_edges he.1
      have hji : j = i := by
        by_contra hne
        rcases he.2 with rfl | rfl
        · exact hvu (hS.inter_eq hne v haj hv)
        · exact hvu (hS.inter_eq hne v hbj hv)
      subst hji
      refine ⟨s(⟨a, haj⟩, ⟨b, hbj⟩), ?_, rfl⟩
      rw [Finset.mem_coe, SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff]
      exact ⟨he.1, he.2.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)⟩

end Helpers

/-! ### Lemma `lemma-join-split` (Split-Join Lemma, Section 2.3) -/

section SplitJoinLemma

variable {V ι : Type*}

/-- **Split-Join Lemma, Part 1 (Join)** (`lemma-join-split` in `arXiv:2607.16078`):
if each `X i` is a minimum-weight vertex cover of `G[parts i]` under `c i` and all `X i` agree
on whether they contain the cut vertex `u`, then `joinFinsets parts X` is a minimum-weight
vertex cover of `G` under `sumOnParts parts c`. (Holds for arbitrary graphs and `ℝ≥0∞`
weights.) -/
theorem splitJoin_join [Fintype ι] [DecidableEq V] {G : SimpleGraph V} {u : V}
    {parts : ι → Finset V} (hS : IsSplitAt G u parts)
    (c : ∀ i, {v // v ∈ parts i} → ℝ≥0∞)
    (X : ∀ i, Finset {v // v ∈ parts i})
    (hMin : ∀ i, IsMinVertexCover (inducedSubgraph G (parts i)) (c i) (X i))
    (hagree : (∀ i, (⟨u, hS.mem_parts i⟩ : {v // v ∈ parts i}) ∈ X i) ∨
              (∀ i, (⟨u, hS.mem_parts i⟩ : {v // v ∈ parts i}) ∉ X i)) :
    IsMinVertexCover G (sumOnParts parts c) (joinFinsets parts X) := by
  refine ⟨isVertexCover_joinFinsets hS fun i => (hMin i).isCover, fun Y hY => ?_⟩
  rw [vcWeight_joinFinsets hS c X hagree, vcWeight_eq_sum_restrictFinset hS c Y]
  exact Finset.sum_le_sum fun i _ => (hMin i).min_le _ (isVertexCover_restrictFinset hY)

/-- **Split-Join Lemma, Part 2 (Split, nonnegative real weights)** (`lemma-join-split`):
for a finite bipartite graph `G` splitting at `u`, weights `c : V → ℝ≥0`, and a minimum-weight
vertex cover `X` of `G` under `c`, there exist weights `c_i : {v // v ∈ parts i} → ℝ≥0` summing
to `c` such that `X ∩ parts i` is a minimum-weight vertex cover of `G[parts i]` under `c_i`. -/
theorem splitJoin_split_real [Finite V] [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} {u : V} {parts : ι → Finset V} (hBip : G.IsBipartite)
    (hS : IsSplitAt G u parts) (c : V → ℝ≥0) {X : Finset V}
    (hMin : IsMinVertexCover G (fun v => (c v : ℝ≥0∞)) X) :
    ∃ cs : ∀ i, {v // v ∈ parts i} → ℝ≥0,
      sumOnParts parts cs = c ∧
      ∀ i, IsMinVertexCover (inducedSubgraph G (parts i))
        (fun x => (cs i x : ℝ≥0∞)) (restrictFinset (parts i) X) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨y, hyFeas, hyOpt⟩ := exists_optimal_dual_real hBip c
  have hXsum : ∑ e ∈ G.edgeFinset, y e = ∑ v ∈ X, c v := by
    rw [hyOpt, ← ENNReal.coe_inj, coe_vcOptNNReal, ← hMin.vcWeight_eq_vcOpt, vcWeight_coe_eq_sum]
  obtain ⟨i₀⟩ := hS.nonempty
  -- Assign each `i ≠ i₀` the dual weight incident to `u` inside `G[parts i]`, and assign `i₀`
  -- the remainder of `c u`.
  let dVal : ι → ℝ≥0 := fun i =>
    ∑ e ∈ (inducedSubgraph G (parts i)).incidenceFinset ⟨u, hS.mem_parts i⟩, y (liftEdge e)
  have hdSum : ∑ i : ι, dVal i ≤ c u := by
    have hsplit := sum_incidence_cut_split hS y
    rw [← hsplit]
    exact hyFeas.vertex_le u
  have hdRest : ∑ i ∈ Finset.univ.erase i₀, dVal i ≤ c u := by
    calc
      ∑ i ∈ Finset.univ.erase i₀, dVal i
          ≤ ∑ i : ι, dVal i := Finset.sum_le_sum_of_subset (Finset.erase_subset i₀ Finset.univ)
      _ ≤ c u := hdSum
  let cs : ∀ i, {v // v ∈ parts i} → ℝ≥0 := fun i x =>
    if x.1 = u then
      if i = i₀ then c u - ∑ j ∈ Finset.univ.erase i₀, dVal j else dVal i
    else c x.1
  have hsum_cs : sumOnParts parts cs = c := by
    funext v
    by_cases hvu : v = u
    · rcases hvu.symm with rfl
      rw [sumOnParts_at_cut hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : cs i₀ ⟨u, hS.mem_parts i₀⟩ = c u - ∑ j ∈ Finset.univ.erase i₀, dVal j := by
        simp [cs]
      have hrest : ∑ j ∈ Finset.univ.erase i₀, cs j ⟨u, hS.mem_parts j⟩ =
          ∑ j ∈ Finset.univ.erase i₀, dVal j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        simp [cs, hne]
      rw [h0, hrest, tsub_add_cancel_of_le hdRest]
    · obtain ⟨i, hvi⟩ := hS.cover_verts v
      rw [sumOnParts_of_ne_cut hS cs hvi hvu]
      simp [cs, hvu]
  -- Restricted duals `y_i` are feasible on `(G[parts i], cs i)`.
  let yi : ∀ i, Sym2 {v // v ∈ parts i} → ℝ≥0 := fun i e => y (liftEdge e)
  have hyiFeas : ∀ i, IsDualFeasible (inducedSubgraph G (parts i)) (cs i) (yi i) := by
    intro i
    refine ⟨fun e hne => liftEdge_mem_edgeSet.mp (hyFeas.support_subset _ hne), fun x => ?_⟩
    by_cases hxu : x.1 = u
    · have hx_eq : x = ⟨u, hS.mem_parts i⟩ := Subtype.ext hxu
      rcases hx_eq with rfl
      change dVal i ≤ cs i ⟨u, hS.mem_parts i⟩
      by_cases hi : i = i₀
      · rcases hi.symm with rfl
        simp only [cs, ↓reduceIte]
        have hadd : dVal i₀ + ∑ j ∈ Finset.univ.erase i₀, dVal j ≤ c u := by
          rwa [Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        exact le_tsub_of_add_le_right hadd
      · simp [cs, hi]
    · simp only [cs, hxu, ↓reduceIte]
      change ∑ e ∈ (inducedSubgraph G (parts i)).incidenceFinset x, y (liftEdge e) ≤ c x.1
      rw [sum_incidence_noncut hS x.2 hxu y]
      exact hyFeas.vertex_le x.1
  -- Weak duality holds on every part and sums to equality, forcing optimality on every part.
  have hwd : ∀ i, ∑ e ∈ (inducedSubgraph G (parts i)).edgeFinset, yi i e ≤
      ∑ x ∈ restrictFinset (parts i) X, cs i x := fun i =>
    weak_duality_vc (hyiFeas i) (isVertexCover_restrictFinset hMin.isCover)
  have hsum_eq :
      ∑ i : ι, ∑ e ∈ (inducedSubgraph G (parts i)).edgeFinset, yi i e =
        ∑ i : ι, ∑ x ∈ restrictFinset (parts i) X, cs i x := by
    have hL : ∑ i : ι, ∑ e ∈ (inducedSubgraph G (parts i)).edgeFinset, yi i e =
        ∑ e ∈ G.edgeFinset, y e := (sum_edges_split hS y).symm
    have hR : ∑ i : ι, ∑ x ∈ restrictFinset (parts i) X, cs i x = ∑ v ∈ X, c v := by
      have h1 := vcWeight_eq_sum_restrictFinset hS (fun i x => (cs i x : ℝ≥0∞)) X
      have hcs_enn : sumOnParts parts (fun i x => (cs i x : ℝ≥0∞)) = fun v => (c v : ℝ≥0∞) := by
        funext v
        rw [← hsum_cs, sumOnParts_eq_sum, sumOnParts_eq_sum]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      rw [hcs_enn, vcWeight_coe_eq_sum] at h1
      have h2 : ∑ i : ι, vcWeight (fun x => (cs i x : ℝ≥0∞)) (restrictFinset (parts i) X) =
          ((∑ i : ι, ∑ x ∈ restrictFinset (parts i) X, cs i x : ℝ≥0) : ℝ≥0∞) := by
        simp_rw [vcWeight_coe_eq_sum]
        push_cast
        rfl
      rw [h2] at h1
      exact (ENNReal.coe_inj.mp h1).symm
    rw [hL, hR, hXsum]
  refine ⟨cs, hsum_cs, fun i => ⟨isVertexCover_restrictFinset hMin.isCover, fun Y hY => ?_⟩⟩
  have hi_eq :
      ∑ e ∈ (inducedSubgraph G (parts i)).edgeFinset, yi i e =
        ∑ x ∈ restrictFinset (parts i) X, cs i x :=
    (Finset.sum_eq_sum_iff_of_le (fun j _ => hwd j)).mp hsum_eq i (Finset.mem_univ i)
  rw [vcWeight_coe_eq_sum, vcWeight_coe_eq_sum, ENNReal.coe_le_coe, ← hi_eq]
  exact weak_duality_vc (hyiFeas i) hY

/-- **Split-Join Lemma, Part 2 (Split, integral weights)** (`lemma-join-split`, furthermore):
when all weights `c v` are natural numbers, the split weights `cs i` can also be chosen in `ℕ`. -/
theorem splitJoin_split_nat [Finite V] [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} {u : V} {parts : ι → Finset V} (hBip : G.IsBipartite)
    (hS : IsSplitAt G u parts) (c : V → ℕ) {X : Finset V}
    (hMin : IsMinVertexCover G (fun v => (c v : ℝ≥0∞)) X) :
    ∃ cs : ∀ i, {v // v ∈ parts i} → ℕ,
      sumOnParts parts cs = c ∧
      ∀ i, IsMinVertexCover (inducedSubgraph G (parts i))
        (fun x => (cs i x : ℝ≥0∞)) (restrictFinset (parts i) X) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨y, hyFeas, hyOpt⟩ := exists_optimal_dual_nat hBip c
  have hXsum : ∑ e ∈ G.edgeFinset, y e = ∑ v ∈ X, c v := by
    rw [hyOpt]
    have h1 := vcOptNat_eq_vcOpt G c
    rw [← hMin.vcWeight_eq_vcOpt, vcWeight_eq_sum] at h1
    have h2 : ((vcOptNat G c : ℕ) : ℝ≥0∞) = ((∑ v ∈ X, c v : ℕ) : ℝ≥0∞) := by
      simpa [Nat.cast_sum] using h1
    exact_mod_cast h2
  obtain ⟨i₀⟩ := hS.nonempty
  let dVal : ι → ℕ := fun i =>
    ∑ e ∈ (inducedSubgraph G (parts i)).incidenceFinset ⟨u, hS.mem_parts i⟩, y (liftEdge e)
  have hdSum : ∑ i : ι, dVal i ≤ c u := by
    rw [← sum_incidence_cut_split hS y]
    exact hyFeas.vertex_le u
  have hdRest : ∑ i ∈ Finset.univ.erase i₀, dVal i ≤ c u :=
    (Finset.sum_le_sum_of_subset (Finset.erase_subset i₀ Finset.univ)).trans hdSum
  let cs : ∀ i, {v // v ∈ parts i} → ℕ := fun i x =>
    if x.1 = u then
      if i = i₀ then c u - ∑ j ∈ Finset.univ.erase i₀, dVal j else dVal i
    else c x.1
  have hsum_cs : sumOnParts parts cs = c := by
    funext v
    by_cases hvu : v = u
    · rcases hvu.symm with rfl
      rw [sumOnParts_at_cut hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : cs i₀ ⟨u, hS.mem_parts i₀⟩ = c u - ∑ j ∈ Finset.univ.erase i₀, dVal j := by
        simp [cs]
      have hrest : ∑ j ∈ Finset.univ.erase i₀, cs j ⟨u, hS.mem_parts j⟩ =
          ∑ j ∈ Finset.univ.erase i₀, dVal j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        simp [cs, hne]
      rw [h0, hrest]
      omega
    · obtain ⟨i, hvi⟩ := hS.cover_verts v
      rw [sumOnParts_of_ne_cut hS cs hvi hvu]
      simp [cs, hvu]
  let yi : ∀ i, Sym2 {v // v ∈ parts i} → ℝ≥0 := fun i e => (y (liftEdge e) : ℝ≥0)
  have hyiFeas : ∀ i,
      IsDualFeasible (inducedSubgraph G (parts i)) (fun x => (cs i x : ℝ≥0)) (yi i) := by
    intro i
    refine ⟨fun e hne => liftEdge_mem_edgeSet.mp
      (hyFeas.support_subset _ (by dsimp only [yi] at hne; exact_mod_cast hne)), fun x => ?_⟩
    by_cases hxu : x.1 = u
    · have hx_eq : x = ⟨u, hS.mem_parts i⟩ := Subtype.ext hxu
      rcases hx_eq with rfl
      have hnat : dVal i ≤ cs i ⟨u, hS.mem_parts i⟩ := by
        by_cases hi : i = i₀
        · rcases hi.symm with rfl
          simp only [cs, ↓reduceIte]
          have hadd : dVal i₀ + ∑ j ∈ Finset.univ.erase i₀, dVal j ≤ c u := by
            rwa [Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          omega
        · simp [cs, hi]
      have : ((dVal i : ℕ) : ℝ≥0) ≤ ((cs i ⟨u, hS.mem_parts i⟩ : ℕ) : ℝ≥0) := by exact_mod_cast hnat
      simpa [dVal, yi] using this
    · simp only [cs, hxu, ↓reduceIte]
      have hnat :
          ∑ e ∈ (inducedSubgraph G (parts i)).incidenceFinset x, y (liftEdge e) ≤ c x.1 := by
        rw [sum_incidence_noncut hS x.2 hxu y]
        exact hyFeas.vertex_le x.1
      simpa [yi] using (Nat.cast_le (α := ℝ≥0).mpr hnat)
  have hwd : ∀ i, ∑ e ∈ (inducedSubgraph G (parts i)).edgeFinset, y (liftEdge e) ≤
      ∑ x ∈ restrictFinset (parts i) X, cs i x := by
    intro i
    have h := weak_duality_vc (hyiFeas i) (isVertexCover_restrictFinset hMin.isCover)
    simpa [yi] using (Nat.cast_le (α := ℝ≥0)).mp (by simpa [Nat.cast_sum] using h)
  have hsum_eq :
      ∑ i : ι, ∑ e ∈ (inducedSubgraph G (parts i)).edgeFinset, y (liftEdge e) =
        ∑ i : ι, ∑ x ∈ restrictFinset (parts i) X, cs i x := by
    have hL : ∑ i : ι, ∑ e ∈ (inducedSubgraph G (parts i)).edgeFinset, y (liftEdge e) =
        ∑ e ∈ G.edgeFinset, y e := (sum_edges_split hS y).symm
    have hR : ∑ i : ι, ∑ x ∈ restrictFinset (parts i) X, cs i x = ∑ v ∈ X, c v := by
      have h1 := vcWeight_eq_sum_restrictFinset hS (fun i x => (cs i x : ℝ≥0∞)) X
      have hcs_enn : sumOnParts parts (fun i x => (cs i x : ℝ≥0∞)) = fun v => (c v : ℝ≥0∞) := by
        funext v
        rw [← hsum_cs, sumOnParts_eq_sum, sumOnParts_eq_sum]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      rw [hcs_enn, vcWeight_eq_sum] at h1
      have h2 : ∑ i : ι, vcWeight (fun x => (cs i x : ℝ≥0∞)) (restrictFinset (parts i) X) =
          ((∑ i : ι, ∑ x ∈ restrictFinset (parts i) X, cs i x : ℕ) : ℝ≥0∞) := by
        simp_rw [vcWeight_eq_sum]
        push_cast
        rfl
      rw [h2] at h1
      have h3 : ((∑ v ∈ X, c v : ℕ) : ℝ≥0∞) =
          ((∑ i : ι, ∑ x ∈ restrictFinset (parts i) X, cs i x : ℕ) : ℝ≥0∞) := by
        simpa [Nat.cast_sum] using h1
      exact (Nat.cast_inj.mp h3).symm
    rw [hL, hR, hXsum]
  refine ⟨cs, hsum_cs, fun i => ⟨isVertexCover_restrictFinset hMin.isCover, fun Y hY => ?_⟩⟩
  have hi_eq :
      ∑ e ∈ (inducedSubgraph G (parts i)).edgeFinset, y (liftEdge e) =
        ∑ x ∈ restrictFinset (parts i) X, cs i x :=
    (Finset.sum_eq_sum_iff_of_le (fun j _ => hwd j)).mp hsum_eq i (Finset.mem_univ i)
  have hle_nat : ∑ x ∈ restrictFinset (parts i) X, cs i x ≤ ∑ x ∈ Y, cs i x := by
    rw [← hi_eq]
    have h := weak_duality_vc (hyiFeas i) hY
    exact (Nat.cast_le (α := ℝ≥0)).mp (by simpa [yi, Nat.cast_sum] using h)
  rw [vcWeight_eq_sum, vcWeight_eq_sum]
  simpa [Nat.cast_sum] using (Nat.cast_le (α := ℝ≥0∞).mpr hle_nat)

/-- Extension of `splitJoin_split_real` to `ℝ≥0∞` weights (allowing `∞` on vertices outside `X`). -/
theorem splitJoin_split_ennreal [Finite V] [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} {u : V} {parts : ι → Finset V} (hBip : G.IsBipartite)
    (hS : IsSplitAt G u parts) (c : V → ℝ≥0∞) {X : Finset V}
    (hMin : IsMinVertexCover G c X) (hfin : vcWeight c X < ⊤) :
    ∃ cs : ∀ i, {v // v ∈ parts i} → ℝ≥0∞,
      sumOnParts parts cs = c ∧
      (∀ i x, c x.1 = ⊤ → cs i x = ⊤) ∧
      (∀ i x, c x.1 < ⊤ → cs i x < ⊤) ∧
      ∀ i, IsMinVertexCover (inducedSubgraph G (parts i)) (cs i) (restrictFinset (parts i) X) := by
  classical
  let M : ℝ≥0 := (vcWeight c X).toNNReal + 1
  let c' : V → ℝ≥0 := fun v => if c v = ⊤ then M else (c v).toNNReal
  have hc'X : vcWeight (fun v => (c' v : ℝ≥0∞)) X = vcWeight c X := by
    rw [vcWeight_eq_sum, vcWeight_eq_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvlt : c v < ⊤ := (vcWeight_lt_top_iff.mp hfin) v hv
    simp [c', hvlt.ne, ENNReal.coe_toNNReal hvlt.ne]
  have hMin' : IsMinVertexCover G (fun v => (c' v : ℝ≥0∞)) X := by
    refine ⟨hMin.isCover, fun Y hY => ?_⟩
    rw [hc'X]
    by_cases hYfin : ∀ v ∈ Y, c v < ⊤
    · have hYeq : vcWeight (fun v => (c' v : ℝ≥0∞)) Y = vcWeight c Y := by
        rw [vcWeight_eq_sum, vcWeight_eq_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvlt := hYfin v hv
        simp [c', hvlt.ne, ENNReal.coe_toNNReal hvlt.ne]
      rw [hYeq]
      exact hMin.min_le Y hY
    · push Not at hYfin
      obtain ⟨v, hvY, hvtop⟩ := hYfin
      have hv_eq : c v = ⊤ := top_unique hvtop
      calc
        vcWeight c X = ((vcWeight c X).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin.ne).symm
        _ ≤ (M : ℝ≥0∞) := by exact_mod_cast le_self_add
        _ = (c' v : ℝ≥0∞) := by simp [c', hv_eq]
        _ ≤ vcWeight (fun w => (c' w : ℝ≥0∞)) Y := by
            rw [vcWeight_eq_sum]
            exact Finset.single_le_sum (f := fun w => (c' w : ℝ≥0∞)) (fun _ _ => bot_le) hvY
  obtain ⟨cs', hcs'Sum, hcs'Min⟩ := splitJoin_split_real hBip hS c' hMin'
  let cs : ∀ i, {v // v ∈ parts i} → ℝ≥0∞ := fun i x =>
    if c x.1 = ⊤ then ⊤ else (cs' i x : ℝ≥0∞)
  have hcsSum : sumOnParts parts cs = c := by
    funext v
    by_cases hvtop : c v = ⊤
    · rw [hvtop]
      by_cases hvu : v = u
      · rcases hvu with rfl
        rw [sumOnParts_at_cut hS]
        obtain ⟨i₀⟩ := hS.nonempty
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        simp [cs, hvtop]
      · obtain ⟨i, hvi⟩ := hS.cover_verts v
        rw [sumOnParts_of_ne_cut hS cs hvi hvu]
        simp [cs, hvtop]
    · have hveq : sumOnParts parts cs v = ((sumOnParts parts cs' v : ℝ≥0) : ℝ≥0∞) := by
        rw [sumOnParts_eq_sum, sumOnParts_eq_sum]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp [cs, hvtop]
      rw [hveq, hcs'Sum]
      simp [c', hvtop, ENNReal.coe_toNNReal hvtop]
  refine ⟨cs, hcsSum, fun i x hx => by simp [cs, hx],
    fun i x hx => by simp [cs, hx.ne], fun i => ?_⟩
  have hXeq : vcWeight (cs i) (restrictFinset (parts i) X) =
      vcWeight (fun x => (cs' i x : ℝ≥0∞)) (restrictFinset (parts i) X) := by
    rw [vcWeight_eq_sum, vcWeight_eq_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxlt : c x.1 < ⊤ := (vcWeight_lt_top_iff.mp hfin) x.1 (mem_restrictFinset.mp hx)
    simp [cs, hxlt.ne]
  refine ⟨(hcs'Min i).isCover, fun Y hY => ?_⟩
  rw [hXeq]
  refine ((hcs'Min i).min_le Y hY).trans (vcWeight_mono_weight (fun x => ?_) Y)
  dsimp only [cs]
  split_ifs
  · exact le_top
  · exact le_rfl

/-- Integral extension of `splitJoin_split_nat` to `ℝ≥0∞` weights whose finite entries are
natural numbers. -/
theorem splitJoin_split_ennreal_nat [Finite V] [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} {u : V} {parts : ι → Finset V} (hBip : G.IsBipartite)
    (hS : IsSplitAt G u parts) (c : V → ℝ≥0∞)
    (hcNat : ∀ v, c v = ⊤ ∨ ∃ n : ℕ, c v = (n : ℝ≥0∞)) {X : Finset V}
    (hMin : IsMinVertexCover G c X) (hfin : vcWeight c X < ⊤) :
    ∃ cs : ∀ i, {v // v ∈ parts i} → ℝ≥0∞,
      sumOnParts parts cs = c ∧
      (∀ i x, c x.1 = ⊤ → cs i x = ⊤) ∧
      (∀ i x, c x.1 < ⊤ → ∃ n : ℕ, cs i x = (n : ℝ≥0∞)) ∧
      ∀ i, IsMinVertexCover (inducedSubgraph G (parts i)) (cs i) (restrictFinset (parts i) X) := by
  classical
  have hXnat : ∃ N : ℕ, vcWeight c X = (N : ℝ≥0∞) := by
    have hfun : ∀ v ∈ X, ∃ n : ℕ, c v = (n : ℝ≥0∞) := fun v hv => by
      rcases hcNat v with htop | hnat
      · exact absurd htop ((vcWeight_lt_top_iff.mp hfin) v hv).ne
      · exact hnat
    choose f hf using hfun
    refine ⟨∑ v ∈ X.attach, f v.1 v.2, ?_⟩
    rw [vcWeight_eq_sum, ← Finset.sum_attach X c, Nat.cast_sum]
    exact Finset.sum_congr rfl fun v _ => hf v.1 v.2
  obtain ⟨N, hN⟩ := hXnat
  let M : ℕ := N + 1
  let c' : V → ℕ := fun v =>
    if h : c v = ⊤ then M
    else ((hcNat v).resolve_left h).choose
  have hc'_coe : ∀ v, c v ≠ ⊤ → (c' v : ℝ≥0∞) = c v := fun v hv => by
    simp only [c', hv, ↓reduceDIte]
    exact ((hcNat v).resolve_left hv).choose_spec.symm
  have hc'X : vcWeight (fun v => (c' v : ℝ≥0∞)) X = vcWeight c X := by
    rw [vcWeight_eq_sum, vcWeight_eq_sum]
    exact Finset.sum_congr rfl fun v hv =>
      hc'_coe v ((vcWeight_lt_top_iff.mp hfin) v hv).ne
  have hMin' : IsMinVertexCover G (fun v => (c' v : ℝ≥0∞)) X := by
    refine ⟨hMin.isCover, fun Y hY => ?_⟩
    rw [hc'X]
    by_cases hYfin : ∀ v ∈ Y, c v < ⊤
    · have hYeq : vcWeight (fun v => (c' v : ℝ≥0∞)) Y = vcWeight c Y := by
        rw [vcWeight_eq_sum, vcWeight_eq_sum]
        exact Finset.sum_congr rfl fun v hv => hc'_coe v (hYfin v hv).ne
      rw [hYeq]
      exact hMin.min_le Y hY
    · push Not at hYfin
      obtain ⟨v, hvY, hvtop⟩ := hYfin
      have hv_eq : c v = ⊤ := top_unique hvtop
      calc
        vcWeight c X = (N : ℝ≥0∞) := hN
        _ ≤ (M : ℝ≥0∞) := by exact_mod_cast Nat.le_succ N
        _ = (c' v : ℝ≥0∞) := by simp [c', hv_eq]
        _ ≤ vcWeight (fun w => (c' w : ℝ≥0∞)) Y := by
            rw [vcWeight_eq_sum]
            exact Finset.single_le_sum (f := fun w => (c' w : ℝ≥0∞)) (fun _ _ => bot_le) hvY
  obtain ⟨cs', hcs'Sum, hcs'Min⟩ := splitJoin_split_nat hBip hS c' hMin'
  let cs : ∀ i, {v // v ∈ parts i} → ℝ≥0∞ := fun i x =>
    if c x.1 = ⊤ then ⊤ else (cs' i x : ℝ≥0∞)
  have hcsSum : sumOnParts parts cs = c := by
    funext v
    by_cases hvtop : c v = ⊤
    · rw [hvtop]
      by_cases hvu : v = u
      · rcases hvu with rfl
        rw [sumOnParts_at_cut hS]
        obtain ⟨i₀⟩ := hS.nonempty
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        simp [cs, hvtop]
      · obtain ⟨i, hvi⟩ := hS.cover_verts v
        rw [sumOnParts_of_ne_cut hS cs hvi hvu]
        simp [cs, hvtop]
    · have hveq : sumOnParts parts cs v = ((sumOnParts parts cs' v : ℕ) : ℝ≥0∞) := by
        rw [sumOnParts_eq_sum, sumOnParts_eq_sum]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp [cs, hvtop]
      rw [hveq, hcs'Sum, hc'_coe v hvtop]
  refine ⟨cs, hcsSum, fun i x hx => by simp [cs, hx],
    fun i x hx => ⟨cs' i x, by simp [cs, hx.ne]⟩, fun i => ?_⟩
  have hXeq : vcWeight (cs i) (restrictFinset (parts i) X) =
      vcWeight (fun x => (cs' i x : ℝ≥0∞)) (restrictFinset (parts i) X) := by
    rw [vcWeight_eq_sum, vcWeight_eq_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxlt : c x.1 < ⊤ := (vcWeight_lt_top_iff.mp hfin) x.1 (mem_restrictFinset.mp hx)
    simp [cs, hxlt.ne]
  refine ⟨(hcs'Min i).isCover, fun Y hY => ?_⟩
  rw [hXeq]
  refine ((hcs'Min i).min_le Y hY).trans (vcWeight_mono_weight (fun x => ?_) Y)
  dsimp only [cs]
  split_ifs
  · exact le_top
  · exact le_rfl

end SplitJoinLemma

/-! ### Lemma `lemma-stackelberg-splitting` and Corollaries -/

section StackelbergSplitting

variable {V ι : Type*}

/-- Revenue additivity when joining pricing schemes `p i` across a split `IsSplitAt G u parts`,
provided that if `u ∈ P` then either all `p i u < ⊤` or all `p i u = ⊤`. -/
private lemma revenue_sumOnParts [Fintype ι] [DecidableEq V] {G : SimpleGraph V} {u : V}
    {parts : ι → Finset V} (hS : IsSplitAt G u parts) (P : Finset V)
    (ps : ∀ i, Pricing {v // v ∈ parts i})
    (hu_agree : u ∈ P →
      (∀ i, ps i ⟨u, hS.mem_parts i⟩ < ⊤) ∨ (∀ i, ps i ⟨u, hS.mem_parts i⟩ = ⊤)) :
    revenue P (sumOnParts parts ps) =
      ∑ i : ι, revenue (restrictFinset (parts i) P) (ps i) := by
  classical
  have hterm : ∀ v ∈ P,
      (sumOnParts parts ps v).toNNReal =
        ∑ i : ι, if h : v ∈ parts i then (ps i ⟨v, h⟩).toNNReal else 0 := by
    intro v hvP
    by_cases hvu : v = u
    · rcases hvu.symm with rfl
      rw [sumOnParts_at_cut hS]
      rcases hu_agree hvP with hall | htop
      · rw [ENNReal.toNNReal_sum fun i _ => (hall i).ne]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hS.mem_parts i]
      · obtain ⟨i₀⟩ := hS.nonempty
        have hsum_top : (∑ i : ι, ps i ⟨u, hS.mem_parts i⟩) = ⊤ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), htop i₀, top_add]
        rw [hsum_top, ENNReal.toNNReal_top]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hS.mem_parts i, htop i]
    · obtain ⟨i₀, hi₀⟩ := hS.cover_verts v
      rw [sumOnParts_of_ne_cut hS ps hi₀ hvu, Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro j _ hji
        have hnot : v ∉ parts j := fun hvj => hvu (hS.inter_eq hji v hvj hi₀)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [revenue_eq_sum, Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [revenue_eq_sum]
  have hsub : (restrictFinset (parts i) P).map (Function.Embedding.subtype _) ⊆ P := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    exact mem_restrictFinset.mp hx
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [x.2]
  · intro v hvP hvnot
    have hnot : v ∉ parts i := fun hvi =>
      hvnot (Finset.mem_map.mpr ⟨⟨v, hvi⟩, mem_restrictFinset.mpr hvP, rfl⟩)
    simp [hnot]

/-- Combining `combinedWeight` across parts equals `combinedWeight` of the summed weights and
prices. -/
private lemma sumOnParts_combinedWeight [Fintype ι] [DecidableEq V]
    (parts : ι → Finset V) (P : Finset V)
    (ws : ∀ i, {v // v ∈ parts i} → ℝ≥0) (ps : ∀ i, Pricing {v // v ∈ parts i}) :
    sumOnParts parts (fun i => combinedWeight (restrictFinset (parts i) P) (ws i) (ps i)) =
      combinedWeight P (sumOnParts parts ws) (sumOnParts parts ps) := by
  funext v
  by_cases hvP : v ∈ P
  · rw [combinedWeight_of_mem hvP, sumOnParts_eq_sum, sumOnParts_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hvi : v ∈ parts i
    · simp [hvi, combinedWeight_of_mem, mem_restrictFinset, hvP]
    · simp [hvi]
  · rw [combinedWeight_of_notMem hvP, sumOnParts_eq_sum, sumOnParts_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hvi : v ∈ parts i
    · simp [hvi, combinedWeight_of_notMem (show (⟨v, hvi⟩ : {x // x ∈ parts i}) ∉
        restrictFinset (parts i) P by simpa [mem_restrictFinset] using hvP)]
    · simp [hvi]

/-- **Lemma `lemma-stackelberg-splitting`, Part 1 (Join)** (Section 2.3 of `arXiv:2607.16078`):
if `C` commits the cut vertex `u` (`u ∈ C` or `ū ∈ C`) and each `ps i` is feasible for
`(G[parts i], ws i, C_i)`, then `sumOnParts parts ps` is feasible for
`(G, sumOnParts parts ws, C)` with total revenue `∑ i, revenue P_i (ps i)`. -/
theorem stackelbergSplitting_join [Fintype ι] [DecidableEq V] {G : SimpleGraph V} {u : V}
    {parts : ι → Finset V} (hS : IsSplitAt G u parts) (P : Finset V) (C : Commitment V)
    (hCu : C.HasAt u)
    (ws : ∀ i, {v // v ∈ parts i} → ℝ≥0) (ps : ∀ i, Pricing {v // v ∈ parts i})
    (hFeas : ∀ i, IsFeasiblePricing (inducedSubgraph G (parts i))
      (restrictFinset (parts i) P) (ws i) (C.restrictSub (parts i)) (ps i)) :
    IsFeasiblePricing G P (sumOnParts parts ws) C (sumOnParts parts ps) ∧
      revenue P (sumOnParts parts ps) =
        ∑ i : ι, revenue (restrictFinset (parts i) P) (ps i) := by
  classical
  have hEx : ∀ i, ∃ X : Finset {v // v ∈ parts i},
      IsMinVertexCover (inducedSubgraph G (parts i))
        (combinedWeight (restrictFinset (parts i) P) (ws i) (ps i)) X ∧
      vcWeight (combinedWeight (restrictFinset (parts i) P) (ws i) (ps i)) X < ⊤ ∧
      (∀ x ∈ restrictFinset (parts i) P, ps i x < ⊤ → x ∈ X) ∧
      (C.restrictSub (parts i)).Satisfies X := fun i => (hFeas i).exists_witness
  choose X hMin hFin hSell hSat using hEx
  have hagree :
      (∀ i, (⟨u, hS.mem_parts i⟩ : {v // v ∈ parts i}) ∈ X i) ∨
      (∀ i, (⟨u, hS.mem_parts i⟩ : {v // v ∈ parts i}) ∉ X i) := by
    rcases Commitment.hasAt_iff.mp hCu with huYes | huNo
    · left
      intro i
      exact (Commitment.satisfies_iff.mp (hSat i)).1 (Commitment.mem_restrictSub_yes.mpr huYes)
    · right
      intro i
      exact Finset.disjoint_left.mp (Commitment.satisfies_iff.mp (hSat i)).2
        (Commitment.mem_restrictSub_no.mpr huNo)
  have hu_agree : u ∈ P →
      (∀ i, ps i ⟨u, hS.mem_parts i⟩ < ⊤) ∨ (∀ i, ps i ⟨u, hS.mem_parts i⟩ = ⊤) := by
    intro huP
    rcases Commitment.hasAt_iff.mp hCu with huYes | huNo
    · left
      intro i
      exact pricing_lt_top_of_mem_yes (hFeas i) (mem_restrictFinset.mpr huP)
        (Commitment.mem_restrictSub_yes.mpr huYes)
    · right
      intro i
      exact pricing_eq_top_of_mem_no (hFeas i) (mem_restrictFinset.mpr huP)
        (Commitment.mem_restrictSub_no.mpr huNo)
  have hMinJoin := splitJoin_join hS
    (fun i => combinedWeight (restrictFinset (parts i) P) (ws i) (ps i)) X hMin hagree
  rw [sumOnParts_combinedWeight parts P ws ps] at hMinJoin
  have hFinJoin : vcWeight (combinedWeight P (sumOnParts parts ws) (sumOnParts parts ps))
      (joinFinsets parts X) < ⊤ := by
    rw [← sumOnParts_combinedWeight parts P ws ps, vcWeight_joinFinsets hS _ X hagree]
    exact ENNReal.sum_lt_top.mpr fun i _ => hFin i
  refine ⟨isFeasiblePricing_of_witness hMinJoin hFinJoin ?_ ?_,
    revenue_sumOnParts hS P ps hu_agree⟩
  · intro v hvP hlt
    by_cases hvu : v = u
    · rcases hvu.symm with rfl
      obtain ⟨i₀⟩ := hS.nonempty
      rcases hu_agree hvP with hall | htop
      · exact mem_joinFinsets.mpr ⟨i₀, hS.mem_parts i₀,
          hSell i₀ ⟨u, hS.mem_parts i₀⟩ (mem_restrictFinset.mpr hvP) (hall i₀)⟩
      · exfalso
        rw [sumOnParts_at_cut hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), htop i₀,
          top_add] at hlt
        exact lt_irrefl ⊤ hlt
    · obtain ⟨i, hvi⟩ := hS.cover_verts v
      rw [sumOnParts_of_ne_cut hS ps hvi hvu] at hlt
      exact mem_joinFinsets.mpr ⟨i, hvi, hSell i ⟨v, hvi⟩ (mem_restrictFinset.mpr hvP) hlt⟩
  · rw [Commitment.satisfies_iff]
    refine ⟨fun v hvYes => ?_, ?_⟩
    · obtain ⟨i, hvi⟩ := hS.cover_verts v
      exact mem_joinFinsets.mpr ⟨i, hvi,
        (Commitment.satisfies_iff.mp (hSat i)).1 (Commitment.mem_restrictSub_yes.mpr hvYes)⟩
    · rw [Finset.disjoint_left]
      intro v hvNo hvJ
      obtain ⟨i, hvi, hmem⟩ := mem_joinFinsets.mp hvJ
      exact Finset.disjoint_left.mp (Commitment.satisfies_iff.mp (hSat i)).2
        (Commitment.mem_restrictSub_no.mpr hvNo) hmem

/-- **Lemma `lemma-stackelberg-splitting`, Part 2 (Split)** (Section 2.3 of `arXiv:2607.16078`):
if `G` is bipartite, `C` commits `u`, and `p` is feasible for `(G, P, w, C)`, then we can split
`w = sumOnParts parts ws` and `p = sumOnParts parts ps` so that each `ps i` is feasible for
`(G[parts i], P_i, ws i, C_i)` and `revenue P p = ∑ i, revenue P_i (ps i)`. -/
theorem stackelbergSplitting_split [Finite V] [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} {u : V} {parts : ι → Finset V} (hBip : G.IsBipartite)
    (hS : IsSplitAt G u parts) (P : Finset V) (w : V → ℝ≥0) (C : Commitment V)
    (hCu : C.HasAt u) {p : Pricing V} (hFeas : IsFeasiblePricing G P w C p) :
    ∃ (ws : ∀ i, {v // v ∈ parts i} → ℝ≥0) (ps : ∀ i, Pricing {v // v ∈ parts i}),
      (∀ v ∉ P, sumOnParts parts ws v = w v) ∧
      (∀ v ∈ P, sumOnParts parts ps v = p v) ∧
      (∀ i, IsFeasiblePricing (inducedSubgraph G (parts i))
        (restrictFinset (parts i) P) (ws i) (C.restrictSub (parts i)) (ps i)) ∧
      revenue P p = ∑ i : ι, revenue (restrictFinset (parts i) P) (ps i) := by
  classical
  obtain ⟨X, hMin, hFin, hSell, hSat⟩ := hFeas.exists_witness
  obtain ⟨hSatYes, hSatNo⟩ := Commitment.satisfies_iff.mp hSat
  obtain ⟨cs, hcsSum, hcsTop, hcsFin, hcsMin⟩ :=
    splitJoin_split_ennreal hBip hS (combinedWeight P w p) hMin hFin
  let ws : ∀ i, {v // v ∈ parts i} → ℝ≥0 := fun i x => (cs i x).toNNReal
  let ps : ∀ i, Pricing {v // v ∈ parts i} := fun i x => cs i x
  have hcw : ∀ i, combinedWeight (restrictFinset (parts i) P) (ws i) (ps i) = cs i := by
    intro i
    funext x
    by_cases hxP : x.1 ∈ P
    · exact combinedWeight_of_mem (mem_restrictFinset.mpr hxP)
    · rw [combinedWeight_of_notMem (show x ∉ restrictFinset (parts i) P by
        simpa [mem_restrictFinset] using hxP)]
      have hlt : combinedWeight P w p x.1 < ⊤ := by
        rw [combinedWeight_of_notMem hxP]; exact ENNReal.coe_lt_top
      exact ENNReal.coe_toNNReal (hcsFin i x hlt).ne
  have hwsSum : ∀ v ∉ P, sumOnParts parts ws v = w v := by
    intro v hvP
    have hvlt : combinedWeight P w p v < ⊤ := by
      rw [combinedWeight_of_notMem hvP]; exact ENNReal.coe_lt_top
    have h1 : ((sumOnParts parts ws v : ℝ≥0) : ℝ≥0∞) = sumOnParts parts cs v := by
      rw [sumOnParts_eq_sum, sumOnParts_eq_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hvi : v ∈ parts i
      · simp only [hvi, ↓reduceDIte, ws]
        exact ENNReal.coe_toNNReal (hcsFin i ⟨v, hvi⟩ hvlt).ne
      · simp [hvi]
    rw [hcsSum, combinedWeight_of_notMem hvP] at h1
    exact ENNReal.coe_inj.mp h1
  have hpsSum : ∀ v ∈ P, sumOnParts parts ps v = p v := by
    intro v hvP
    have h1 := congrFun hcsSum v
    simpa [ps, combinedWeight_of_mem hvP] using h1
  have hFeas_i : ∀ i, IsFeasiblePricing (inducedSubgraph G (parts i))
      (restrictFinset (parts i) P) (ws i) (C.restrictSub (parts i)) (ps i) := by
    intro i
    refine isFeasiblePricing_of_witness (X := restrictFinset (parts i) X) ?_ ?_ ?_ ?_
    · rw [hcw i]; exact hcsMin i
    · rw [hcw i, vcWeight_lt_top_iff]
      intro x hx
      exact hcsFin i x ((vcWeight_lt_top_iff.mp hFin) x.1 (mem_restrictFinset.mp hx))
    · intro x hxP hxlt
      have hxP' : x.1 ∈ P := mem_restrictFinset.mp hxP
      have hp_lt : p x.1 < ⊤ := by
        by_contra hnot
        have htop : combinedWeight P w p x.1 = ⊤ := by
          rw [combinedWeight_of_mem hxP']; exact top_unique (le_of_not_gt hnot)
        exact hxlt.ne (hcsTop i x htop)
      exact mem_restrictFinset.mpr (hSell x.1 hxP' hp_lt)
    · rw [Commitment.satisfies_iff]
      refine ⟨fun x hx => mem_restrictFinset.mpr (hSatYes (Commitment.mem_restrictSub_yes.mp hx)),
        ?_⟩
      rw [Finset.disjoint_left]
      intro x hxNo hxX
      exact Finset.disjoint_left.mp hSatNo (Commitment.mem_restrictSub_no.mp hxNo)
        (mem_restrictFinset.mp hxX)
  have hu_agree : u ∈ P →
      (∀ i, ps i ⟨u, hS.mem_parts i⟩ < ⊤) ∨ (∀ i, ps i ⟨u, hS.mem_parts i⟩ = ⊤) := by
    intro huP
    rcases Commitment.hasAt_iff.mp hCu with huYes | huNo
    · left
      intro i
      exact pricing_lt_top_of_mem_yes (hFeas_i i) (mem_restrictFinset.mpr huP)
        (Commitment.mem_restrictSub_yes.mpr huYes)
    · right
      intro i
      exact pricing_eq_top_of_mem_no (hFeas_i i) (mem_restrictFinset.mpr huP)
        (Commitment.mem_restrictSub_no.mpr huNo)
  have hrev : revenue P p = ∑ i : ι, revenue (restrictFinset (parts i) P) (ps i) := by
    rw [← revenue_sumOnParts hS P ps hu_agree]
    exact revenue_congr fun v hvP => (hpsSum v hvP).symm
  exact ⟨ws, ps, hwsSum, hpsSum, hFeas_i, hrev⟩

/-- **Lemma `lemma-stackelberg-splitting`, Part 2 (Integral Split)** (`lemma-stackelberg-splitting`,
furthermore): when `w` is natural-valued and all finite prices of `p` are natural numbers, the
split weights `ws i` and finite prices `ps i` can also be chosen natural-valued. -/
theorem stackelbergSplitting_split_nat [Finite V] [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} {u : V} {parts : ι → Finset V} (hBip : G.IsBipartite)
    (hS : IsSplitAt G u parts) (P : Finset V) (w : V → ℕ) (C : Commitment V)
    (hCu : C.HasAt u) {p : Pricing V}
    (hpNat : ∀ v ∈ P, p v = ⊤ ∨ ∃ n : ℕ, p v = (n : ℝ≥0∞))
    (hFeas : IsFeasiblePricing G P (fun v => (w v : ℝ≥0)) C p) :
    ∃ (ws : ∀ i, {v // v ∈ parts i} → ℕ) (ps : ∀ i, Pricing {v // v ∈ parts i}),
      (∀ v ∉ P, sumOnParts parts ws v = w v) ∧
      (∀ v ∈ P, sumOnParts parts ps v = p v) ∧
      (∀ i x, x.1 ∈ P → ps i x = ⊤ ∨ ∃ n : ℕ, ps i x = (n : ℝ≥0∞)) ∧
      (∀ i, IsFeasiblePricing (inducedSubgraph G (parts i))
        (restrictFinset (parts i) P) (fun x => (ws i x : ℝ≥0)) (C.restrictSub (parts i)) (ps i)) ∧
      revenue P p = ∑ i : ι, revenue (restrictFinset (parts i) P) (ps i) := by
  classical
  obtain ⟨X, hMin, hFin, hSell, hSat⟩ := hFeas.exists_witness
  obtain ⟨hSatYes, hSatNo⟩ := Commitment.satisfies_iff.mp hSat
  have hcNat : ∀ v, combinedWeight P (fun v => (w v : ℝ≥0)) p v = ⊤ ∨
      ∃ n : ℕ, combinedWeight P (fun v => (w v : ℝ≥0)) p v = (n : ℝ≥0∞) := by
    intro v
    by_cases hvP : v ∈ P
    · simpa [combinedWeight_of_mem hvP] using hpNat v hvP
    · right
      exact ⟨w v, by rw [combinedWeight_of_notMem hvP]; simp⟩
  obtain ⟨cs, hcsSum, hcsTop, hcsNat, hcsMin⟩ :=
    splitJoin_split_ennreal_nat hBip hS (combinedWeight P (fun v => (w v : ℝ≥0)) p) hcNat hMin hFin
  let ws : ∀ i, {v // v ∈ parts i} → ℕ := fun i x =>
    if h : combinedWeight P (fun v => (w v : ℝ≥0)) p x.1 < ⊤ then (hcsNat i x h).choose else 0
  let ps : ∀ i, Pricing {v // v ∈ parts i} := fun i x => cs i x
  have hws_coe : ∀ i x, x.1 ∉ P → ((ws i x : ℕ) : ℝ≥0∞) = cs i x := by
    intro i x hxP
    have hlt : combinedWeight P (fun v => (w v : ℝ≥0)) p x.1 < ⊤ := by
      rw [combinedWeight_of_notMem hxP]; exact ENNReal.coe_lt_top
    simp only [ws, hlt, ↓reduceDIte]
    exact (hcsNat i x hlt).choose_spec.symm
  have hcw : ∀ i, combinedWeight (restrictFinset (parts i) P)
      (fun x => (ws i x : ℝ≥0)) (ps i) = cs i := by
    intro i
    funext x
    by_cases hxP : x.1 ∈ P
    · exact combinedWeight_of_mem (mem_restrictFinset.mpr hxP)
    · rw [combinedWeight_of_notMem (show x ∉ restrictFinset (parts i) P by
        simpa [mem_restrictFinset] using hxP)]
      simpa using hws_coe i x hxP
  have hwsSum : ∀ v ∉ P, sumOnParts parts ws v = w v := by
    intro v hvP
    have h1 : ((sumOnParts parts ws v : ℕ) : ℝ≥0∞) = sumOnParts parts cs v := by
      rw [sumOnParts_eq_sum, sumOnParts_eq_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hvi : v ∈ parts i
      · simp only [hvi, ↓reduceDIte]
        exact hws_coe i ⟨v, hvi⟩ hvP
      · simp [hvi]
    rw [hcsSum, combinedWeight_of_notMem hvP] at h1
    simpa using h1
  have hpsSum : ∀ v ∈ P, sumOnParts parts ps v = p v := by
    intro v hvP
    have h1 := congrFun hcsSum v
    simpa [ps, combinedWeight_of_mem hvP] using h1
  have hpsNat : ∀ i x, x.1 ∈ P → ps i x = ⊤ ∨ ∃ n : ℕ, ps i x = (n : ℝ≥0∞) := by
    intro i x hxP
    by_cases htop : combinedWeight P (fun v => (w v : ℝ≥0)) p x.1 = ⊤
    · exact Or.inl (hcsTop i x htop)
    · exact Or.inr (hcsNat i x (lt_top_iff_ne_top.mpr htop))
  have hFeas_i : ∀ i, IsFeasiblePricing (inducedSubgraph G (parts i))
      (restrictFinset (parts i) P) (fun x => (ws i x : ℝ≥0)) (C.restrictSub (parts i)) (ps i) := by
    intro i
    refine isFeasiblePricing_of_witness (X := restrictFinset (parts i) X) ?_ ?_ ?_ ?_
    · rw [hcw i]; exact hcsMin i
    · rw [hcw i, vcWeight_lt_top_iff]
      intro x hx
      obtain ⟨n, hn⟩ := hcsNat i x ((vcWeight_lt_top_iff.mp hFin) x.1 (mem_restrictFinset.mp hx))
      rw [hn]; exact ENNReal.natCast_lt_top n
    · intro x hxP hxlt
      have hxP' : x.1 ∈ P := mem_restrictFinset.mp hxP
      have hp_lt : p x.1 < ⊤ := by
        by_contra hnot
        have htop : combinedWeight P (fun v => (w v : ℝ≥0)) p x.1 = ⊤ := by
          rw [combinedWeight_of_mem hxP']; exact top_unique (le_of_not_gt hnot)
        exact hxlt.ne (hcsTop i x htop)
      exact mem_restrictFinset.mpr (hSell x.1 hxP' hp_lt)
    · rw [Commitment.satisfies_iff]
      refine ⟨fun x hx => mem_restrictFinset.mpr (hSatYes (Commitment.mem_restrictSub_yes.mp hx)),
        ?_⟩
      rw [Finset.disjoint_left]
      intro x hxNo hxX
      exact Finset.disjoint_left.mp hSatNo (Commitment.mem_restrictSub_no.mp hxNo)
        (mem_restrictFinset.mp hxX)
  have hu_agree : u ∈ P →
      (∀ i, ps i ⟨u, hS.mem_parts i⟩ < ⊤) ∨ (∀ i, ps i ⟨u, hS.mem_parts i⟩ = ⊤) := by
    intro huP
    rcases Commitment.hasAt_iff.mp hCu with huYes | huNo
    · left
      intro i
      exact pricing_lt_top_of_mem_yes (hFeas_i i) (mem_restrictFinset.mpr huP)
        (Commitment.mem_restrictSub_yes.mpr huYes)
    · right
      intro i
      exact pricing_eq_top_of_mem_no (hFeas_i i) (mem_restrictFinset.mpr huP)
        (Commitment.mem_restrictSub_no.mpr huNo)
  have hrev : revenue P p = ∑ i : ι, revenue (restrictFinset (parts i) P) (ps i) := by
    rw [← revenue_sumOnParts hS P ps hu_agree]
    exact revenue_congr fun v hvP => (hpsSum v hvP).symm
  exact ⟨ws, ps, hwsSum, hpsSum, hpsNat, hFeas_i, hrev⟩

/-- Helper: distributing `Finset.sum` over `⨆` of nonempty sets in `ℝ≥0∞`. -/
private lemma sum_iSup_ennreal {s : Finset ι} {P : ι → Type*}
    (hne : ∀ i ∈ s, Nonempty (P i)) (f : ∀ i, P i → ℝ≥0∞) :
    (∑ i ∈ s, ⨆ a : P i, f i a) = ⨆ (g : ∀ i ∈ s, P i), ∑ i ∈ s.attach, f i.1 (g i.1 i.2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert i₀ s hi₀ ih =>
    have : Nonempty (P i₀) := hne i₀ (Finset.mem_insert_self i₀ s)
    have hne' : ∀ i ∈ s, Nonempty (P i) := fun i hi => hne i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hi₀, ih hne']
    have : Nonempty (∀ i ∈ s, P i) := ⟨fun i hi => (hne' i hi).some⟩
    rw [ENNReal.iSup_add]
    simp_rw [ENNReal.add_iSup]
    apply le_antisymm
    · refine iSup_le fun a₀ => iSup_le fun g' => ?_
      let g : ∀ i ∈ insert i₀ s, P i := fun i hi =>
        if h : i = i₀ then h ▸ a₀ else g' i ((Finset.mem_insert.mp hi).resolve_left h)
      refine le_iSup_of_le g ?_
      have hsplit :
          f i₀ a₀ + ∑ i ∈ s.attach, f i.1 (g' i.1 i.2) =
            ∑ i ∈ (insert i₀ s).attach, f i.1 (g i.1 i.2) := by
        have hmem0 : (⟨i₀, Finset.mem_insert_self i₀ s⟩ : {x // x ∈ insert i₀ s}) ∈
            (insert i₀ s).attach := Finset.mem_attach _ _
        rw [← Finset.add_sum_erase _ _ hmem0]
        congr 1
        · simp [g]
        · refine Finset.sum_nbij (fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩) ?_ ?_ ?_ ?_
          · intro x _
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_attach _ _⟩
            intro h
            have hval : x.1 = i₀ := congrArg Subtype.val h
            exact hi₀ (hval ▸ x.2)
          · intro x _ y _ h
            have hval : x.1 = y.1 := congrArg (fun z : {z // z ∈ insert i₀ s} => z.1) h
            exact Subtype.ext hval
          · intro y hy
            have hne0 : y.1 ≠ i₀ := fun h =>
              (Finset.mem_erase.mp (Finset.mem_coe.mp hy)).1 (Subtype.ext h)
            exact ⟨⟨y.1, (Finset.mem_insert.mp y.2).resolve_left hne0⟩,
              Finset.mem_coe.mpr (Finset.mem_attach _ _), Subtype.ext rfl⟩
          · intro x _
            have hxne : x.1 ≠ i₀ := fun h => hi₀ (h ▸ x.2)
            simp [g, hxne]
      exact hsplit.le
    · refine iSup_le fun g => ?_
      refine le_iSup_of_le (g i₀ (Finset.mem_insert_self i₀ s))
        (le_iSup_of_le (fun i hi => g i (Finset.mem_insert_of_mem hi)) ?_)
      have hmem0 : (⟨i₀, Finset.mem_insert_self i₀ s⟩ : {x // x ∈ insert i₀ s}) ∈
          (insert i₀ s).attach := Finset.mem_attach _ _
      rw [← Finset.add_sum_erase _ _ hmem0]
      refine le_of_eq (congrArg (f i₀ (g i₀ (Finset.mem_insert_self i₀ s)) + ·) ?_)
      symm
      refine Finset.sum_nbij (fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩) ?_ ?_ ?_ ?_
      · intro x _
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_attach _ _⟩
        intro h
        have hval : x.1 = i₀ := congrArg Subtype.val h
        exact hi₀ (hval ▸ x.2)
      · intro x _ y _ h
        have hval : x.1 = y.1 := congrArg (fun z : {z // z ∈ insert i₀ s} => z.1) h
        exact Subtype.ext hval
      · intro y hy
        have hne0 : y.1 ≠ i₀ := fun h =>
          (Finset.mem_erase.mp (Finset.mem_coe.mp hy)).1 (Subtype.ext h)
        exact ⟨⟨y.1, (Finset.mem_insert.mp y.2).resolve_left hne0⟩,
          Finset.mem_coe.mpr (Finset.mem_attach _ _), Subtype.ext rfl⟩
      · intro x _; rfl

/-- Helper: when a feasible pricing exists, `optRev` equals `WithBot.some (⨆ p, revenue p)`. -/
private lemma optRev_eq_some_iSup [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {w : V → ℝ≥0} {C : Commitment V}
    (hEx : ∃ p : Pricing V, IsFeasiblePricing G P w C p) :
    optRev G P w C =
      WithBot.some (⨆ (p : {q : Pricing V // IsFeasiblePricing G P w C q}),
        (revenue P p.1 : ℝ≥0∞)) := by
  apply le_antisymm
  · rw [optRev_le_iff]
    intro p hp
    exact WithBot.coe_le_coe.mpr
      (le_iSup (fun q : {q : Pricing V // IsFeasiblePricing G P w C q} =>
        (revenue P q.1 : ℝ≥0∞)) ⟨p, hp⟩)
  · obtain ⟨p₀, hp₀⟩ := hEx
    cases h : optRev G P w C with
    | bot =>
      exact absurd (optRev_eq_bot_iff.mp h) (not_not.mpr ⟨p₀, hp₀⟩)
    | coe r =>
      apply WithBot.coe_le_coe.mpr
      refine iSup_le fun ⟨p, hp⟩ => ?_
      have hle := le_optRev_of_isFeasible hp
      rw [h] at hle
      exact WithBot.coe_le_coe.mp hle

/-- **Corollary `eqn-split-at-priceable`** (Section 2.3, lines 549–557 of `arXiv:2607.16078`):
if the cut vertex `u` is priceable (`u ∈ P`) and `C` contains either `u` or `ū`, then
`opt(G, w, C) = ∑ i, opt(G_i, w|_{F_i}, C_i)`. -/
theorem optRev_split_at_priceable [Finite V] [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} {u : V} {parts : ι → Finset V} (hBip : G.IsBipartite)
    (hS : IsSplitAt G u parts) (P : Finset V) (w : V → ℝ≥0) (C : Commitment V)
    (huP : u ∈ P) (hCu : C.HasAt u) :
    optRev G P w C =
      ∑ i : ι, optRev (inducedSubgraph G (parts i)) (restrictFinset (parts i) P)
        (fun x => w x.1) (C.restrictSub (parts i)) := by
  classical
  have hw_parts : ∀ v ∉ P, sumOnParts parts (fun _ x => w x.1) v = w v := by
    intro v hvP
    have hvu : v ≠ u := fun h => hvP (h ▸ huP)
    obtain ⟨i, hvi⟩ := hS.cover_verts v
    exact sumOnParts_of_ne_cut hS (fun _ x => w x.1) hvi hvu
  apply le_antisymm
  · rw [optRev_le_iff]
    intro p hp
    obtain ⟨ws, ps, hwsSum, _, hFeas_i, hrev⟩ :=
      stackelbergSplitting_split hBip hS P w C hCu hp
    have hws_eq : ∀ i x, x ∉ restrictFinset (parts i) P → ws i x = w x.1 := by
      intro i x hxP
      have hxP' : x.1 ∉ P := fun h => hxP (mem_restrictFinset.mpr h)
      have hxu : x.1 ≠ u := fun h => hxP' (h ▸ huP)
      rw [← hwsSum x.1 hxP', sumOnParts_of_ne_cut hS ws x.2 hxu]
    have hFeas_w : ∀ i, IsFeasiblePricing (inducedSubgraph G (parts i))
        (restrictFinset (parts i) P) (fun x => w x.1) (C.restrictSub (parts i)) (ps i) := by
      intro i
      exact (isFeasiblePricing_congr (hws_eq i) (fun _ _ => rfl)).mp (hFeas_i i)
    calc
      ((revenue P p : ℝ≥0∞) : WithBot ℝ≥0∞)
          = WithBot.some (∑ i : ι, (revenue (restrictFinset (parts i) P) (ps i) : ℝ≥0∞)) := by
            rw [hrev]; push_cast; rfl
      _ = ∑ i : ι, ((revenue (restrictFinset (parts i) P) (ps i) : ℝ≥0∞) : WithBot ℝ≥0∞) :=
            WithBot.coe_sum _ _
      _ ≤ ∑ i : ι, optRev (inducedSubgraph G (parts i)) (restrictFinset (parts i) P)
            (fun x => w x.1) (C.restrictSub (parts i)) :=
            Finset.sum_le_sum fun i _ => le_optRev_of_isFeasible (hFeas_w i)
  · by_cases hall : ∀ i : ι, ∃ p_i, IsFeasiblePricing (inducedSubgraph G (parts i))
        (restrictFinset (parts i) P) (fun x => w x.1) (C.restrictSub (parts i)) p_i
    · have hsum_rhs :
          ∑ i : ι, optRev (inducedSubgraph G (parts i)) (restrictFinset (parts i) P)
            (fun x => w x.1) (C.restrictSub (parts i)) =
          WithBot.some (∑ i : ι, ⨆ (p : {q // IsFeasiblePricing (inducedSubgraph G (parts i))
            (restrictFinset (parts i) P) (fun x => w x.1) (C.restrictSub (parts i)) q}),
            (revenue (restrictFinset (parts i) P) p.1 : ℝ≥0∞)) := by
        rw [WithBot.coe_sum]
        exact Finset.sum_congr rfl fun i _ => optRev_eq_some_iSup (hall i)
      rw [hsum_rhs, sum_iSup_ennreal (fun i _ => let ⟨p, hp⟩ := hall i; ⟨⟨p, hp⟩⟩)]
      -- Every tuple of feasible sub-pricings joins to a feasible pricing on `G`.
      have hjoin_le :
          ∀ g : ∀ i ∈ (Finset.univ : Finset ι),
            {q // IsFeasiblePricing (inducedSubgraph G (parts i))
              (restrictFinset (parts i) P) (fun x => w x.1) (C.restrictSub (parts i)) q},
            WithBot.some (∑ i ∈ Finset.univ.attach,
              (revenue (restrictFinset (parts i.1) P) (g i.1 i.2).1 : ℝ≥0∞)) ≤
            optRev G P w C := by
        intro g
        let ps : ∀ i, Pricing {v // v ∈ parts i} := fun i => (g i (Finset.mem_univ i)).1
        obtain ⟨hJ, hrev⟩ := stackelbergSplitting_join hS P C hCu
          (fun _ x => w x.1) ps (fun i => (g i (Finset.mem_univ i)).2)
        have hJw : IsFeasiblePricing G P w C (sumOnParts parts ps) :=
          (isFeasiblePricing_congr hw_parts (fun _ _ => rfl)).mp hJ
        have hsum_eq :
            ∑ i ∈ Finset.univ.attach,
              (revenue (restrictFinset (parts i.1) P) (g i.1 i.2).1 : ℝ≥0∞) =
            (revenue P (sumOnParts parts ps) : ℝ≥0∞) := by
          rw [hrev]
          push_cast
          exact (Finset.sum_attach (Finset.univ : Finset ι)
            (fun i => (revenue (restrictFinset (parts i) P) (ps i) : ℝ≥0∞)))
        rw [hsum_eq]
        exact le_optRev_of_isFeasible hJw
      cases hopt : optRev G P w C with
      | bot =>
        exfalso
        have hle := hjoin_le fun i _ => ⟨(hall i).choose, (hall i).choose_spec⟩
        rw [hopt] at hle
        exact not_le_of_gt (WithBot.bot_lt_coe _) hle
      | coe r =>
        apply WithBot.coe_le_coe.mpr
        refine iSup_le fun g => ?_
        have hle := hjoin_le g
        rw [hopt] at hle
        exact WithBot.coe_le_coe.mp hle
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hbot : optRev (inducedSubgraph G (parts i₀)) (restrictFinset (parts i₀) P)
          (fun x => w x.1) (C.restrictSub (parts i₀)) = ⊥ :=
        optRev_eq_bot_iff.mpr (by push Not; exact hi₀)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hbot, WithBot.bot_add]
      exact bot_le

/-- **Corollary `col-split-fix` (`eqn-split-at-fixed-price`)** (Section 2.3, lines 563–574 of
`arXiv:2607.16078`): if the cut vertex `u` carries a commitment (`u ∈ C` or `ū ∈ C`), then
`opt(G, w, C)` equals the supremum over all weight splits `w_1 + ⋯ + w_d = w` of
`∑ i, opt(G_i, w_i, C_i)`. -/
theorem optRev_split_at_fixed_price [Finite V] [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} {u : V} {parts : ι → Finset V} (hBip : G.IsBipartite)
    (hS : IsSplitAt G u parts) (P : Finset V) (w : V → ℝ≥0) (C : Commitment V)
    (hCu : C.HasAt u) :
    optRev G P w C =
      ⨆ (ws : ∀ i, {v // v ∈ parts i} → ℝ≥0) (_ : ∀ v ∉ P, sumOnParts parts ws v = w v),
        ∑ i : ι, optRev (inducedSubgraph G (parts i)) (restrictFinset (parts i) P)
          (ws i) (C.restrictSub (parts i)) := by
  classical
  apply le_antisymm
  · rw [optRev_le_iff]
    intro p hp
    obtain ⟨ws, ps, hwsSum, _, hFeas_i, hrev⟩ :=
      stackelbergSplitting_split hBip hS P w C hCu hp
    refine le_iSup₂_of_le ws hwsSum ?_
    calc
      ((revenue P p : ℝ≥0∞) : WithBot ℝ≥0∞)
          = WithBot.some (∑ i : ι, (revenue (restrictFinset (parts i) P) (ps i) : ℝ≥0∞)) := by
            rw [hrev]; push_cast; rfl
      _ = ∑ i : ι, ((revenue (restrictFinset (parts i) P) (ps i) : ℝ≥0∞) : WithBot ℝ≥0∞) :=
            WithBot.coe_sum _ _
      _ ≤ ∑ i : ι, optRev (inducedSubgraph G (parts i)) (restrictFinset (parts i) P)
            (ws i) (C.restrictSub (parts i)) :=
            Finset.sum_le_sum fun i _ => le_optRev_of_isFeasible (hFeas_i i)
  · refine iSup₂_le fun ws hwsSum => ?_
    by_cases hall : ∀ i : ι, ∃ p_i, IsFeasiblePricing (inducedSubgraph G (parts i))
        (restrictFinset (parts i) P) (ws i) (C.restrictSub (parts i)) p_i
    · have hsum_rhs :
          ∑ i : ι, optRev (inducedSubgraph G (parts i)) (restrictFinset (parts i) P)
            (ws i) (C.restrictSub (parts i)) =
          WithBot.some (∑ i : ι, ⨆ (p : {q // IsFeasiblePricing (inducedSubgraph G (parts i))
            (restrictFinset (parts i) P) (ws i) (C.restrictSub (parts i)) q}),
            (revenue (restrictFinset (parts i) P) p.1 : ℝ≥0∞)) := by
        rw [WithBot.coe_sum]
        exact Finset.sum_congr rfl fun i _ => optRev_eq_some_iSup (hall i)
      rw [hsum_rhs, sum_iSup_ennreal (fun i _ => let ⟨p, hp⟩ := hall i; ⟨⟨p, hp⟩⟩)]
      have hjoin_le :
          ∀ g : ∀ i ∈ (Finset.univ : Finset ι),
            {q // IsFeasiblePricing (inducedSubgraph G (parts i))
              (restrictFinset (parts i) P) (ws i) (C.restrictSub (parts i)) q},
            WithBot.some (∑ i ∈ Finset.univ.attach,
              (revenue (restrictFinset (parts i.1) P) (g i.1 i.2).1 : ℝ≥0∞)) ≤
            optRev G P w C := by
        intro g
        let ps : ∀ i, Pricing {v // v ∈ parts i} := fun i => (g i (Finset.mem_univ i)).1
        obtain ⟨hJ, hrev⟩ := stackelbergSplitting_join hS P C hCu ws ps
          (fun i => (g i (Finset.mem_univ i)).2)
        have hJw : IsFeasiblePricing G P w C (sumOnParts parts ps) :=
          (isFeasiblePricing_congr hwsSum (fun _ _ => rfl)).mp hJ
        have hsum_eq :
            ∑ i ∈ Finset.univ.attach,
              (revenue (restrictFinset (parts i.1) P) (g i.1 i.2).1 : ℝ≥0∞) =
            (revenue P (sumOnParts parts ps) : ℝ≥0∞) := by
          rw [hrev]
          push_cast
          exact (Finset.sum_attach (Finset.univ : Finset ι)
            (fun i => (revenue (restrictFinset (parts i) P) (ps i) : ℝ≥0∞)))
        rw [hsum_eq]
        exact le_optRev_of_isFeasible hJw
      cases hopt : optRev G P w C with
      | bot =>
        exfalso
        have hle := hjoin_le fun i _ => ⟨(hall i).choose, (hall i).choose_spec⟩
        rw [hopt] at hle
        exact not_le_of_gt (WithBot.bot_lt_coe _) hle
      | coe r =>
        apply WithBot.coe_le_coe.mpr
        refine iSup_le fun g => ?_
        have hle := hjoin_le g
        rw [hopt] at hle
        exact WithBot.coe_le_coe.mp hle
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hbot : optRev (inducedSubgraph G (parts i₀)) (restrictFinset (parts i₀) P)
          (ws i₀) (C.restrictSub (parts i₀)) = ⊥ :=
        optRev_eq_bot_iff.mpr (by push Not; exact hi₀)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hbot, WithBot.bot_add]
      exact bot_le

/-- Explicit weight-distribution form of Corollary `col-split-fix`: when `u ∉ P` is fixed-price
and committed, splitting `w` reduces to choosing nonnegative weights `xs i` for `u` in each part
with `∑ i, xs i = w u`, while keeping `w` unchanged on every other vertex. -/
theorem optRev_split_at_fixed_price_cut [Finite V] [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} {u : V} {parts : ι → Finset V} (hBip : G.IsBipartite)
    (hS : IsSplitAt G u parts) (P : Finset V) (w : V → ℝ≥0) (C : Commitment V)
    (huF : u ∉ P) (hCu : C.HasAt u) :
    optRev G P w C =
      ⨆ (xs : ι → ℝ≥0) (_ : ∑ i : ι, xs i = w u),
        ∑ i : ι, optRev (inducedSubgraph G (parts i)) (restrictFinset (parts i) P)
          (fun x => if x.1 = u then xs i else w x.1) (C.restrictSub (parts i)) := by
  rw [optRev_split_at_fixed_price hBip hS P w C hCu]
  apply le_antisymm
  · refine iSup₂_le fun ws hws => ?_
    let xs : ι → ℝ≥0 := fun i => ws i ⟨u, hS.mem_parts i⟩
    have hxs : ∑ i : ι, xs i = w u := by
      simpa [xs, sumOnParts_at_cut hS] using hws u huF
    refine le_iSup₂_of_le xs hxs (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcongr : ∀ x, x ∉ restrictFinset (parts i) P →
        ws i x = (if x.1 = u then xs i else w x.1) := by
      intro x hxP
      have hxP' : x.1 ∉ P := fun h => hxP (mem_restrictFinset.mpr h)
      by_cases hxu : x.1 = u
      · simp only [hxu, ↓reduceIte, xs]
        exact congrArg (ws i) (Subtype.ext hxu)
      · simp only [hxu, ↓reduceIte]
        rw [← hws x.1 hxP', sumOnParts_of_ne_cut hS ws x.2 hxu]
    apply le_antisymm <;> rw [optRev_le_iff] <;> intro p hp
    · exact le_optRev_of_isFeasible ((isFeasiblePricing_congr hcongr (fun _ _ => rfl)).mp hp)
    · exact le_optRev_of_isFeasible ((isFeasiblePricing_congr hcongr (fun _ _ => rfl)).mpr hp)
  · refine iSup₂_le fun xs hxs => ?_
    let ws : ∀ i, {v // v ∈ parts i} → ℝ≥0 := fun i x => if x.1 = u then xs i else w x.1
    have hws : ∀ v ∉ P, sumOnParts parts ws v = w v := by
      intro v _
      by_cases hvu : v = u
      · rcases hvu with rfl
        simpa [ws, sumOnParts_at_cut hS] using hxs
      · obtain ⟨i, hvi⟩ := hS.cover_verts v
        rw [sumOnParts_of_ne_cut hS ws hvi hvu]
        simp [ws, hvu]
    exact le_iSup₂_of_le ws hws le_rfl

end StackelbergSplitting

end Papers.arxiv_2607_16078
