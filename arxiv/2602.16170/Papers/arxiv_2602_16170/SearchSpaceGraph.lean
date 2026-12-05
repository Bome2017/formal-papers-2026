module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Salazar, Abraham Duarte, Mauricio G.
   C. Resende, J. Manuel Colmenar, "Metaheuristic algorithms for the induced P-median problem
   with upgrades", arXiv:2602.16170v1, https://arxiv.org/abs/2602.16170v1, DOI:
   https://doi.org/10.1016/j.knosys.2026.115579. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.RootedForest
public import Papers.arxiv_2602_16170.Subproblem
public import Papers.arxiv_2602_16170.SwapNeighborhood

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum

/-!
# Induced *p*-Median Problem with Upgrades: Search Space Graph and Basin-of-Attraction Forest

This module formalizes Section 5.3 (`\label{sub:hard}`, Eqs. (7)–(8)) of Sergio Salazar,
Abraham Duarte, Mauricio G. C. Resende, and J. Manuel Colmenar, *Metaheuristic algorithms for
the induced $p$-median problem with upgrades* (`IpMU.tex`,
arXiv:2602.16170v1):

1. **Search Space Graph (`ssg`, `ipmuSSG`)**: directed graph on `MedianConfig V p`
   (`|\mathcal{V}| = \binom{n}{p}`) connecting non-locally-optimal `S` to
   `bestImprovingSwap V f p S.1`, with strict descent (`ssg_adj_obj_lt`), sink characterization
   (`ssg_isSink_iff`), and out-degree `≤ 1` (`ssg_outDegree_le_one`).
2. **Acyclicity and forest structure**: `ssg_isAcyclic`, `Digraph.IsOutForest`
   (`ssg_reverse_isOutForest`), `Digraph.IsRootedForest` (`ssg_reverse_isRootedForest`) on
   `(ssg V f p).reverse`, and underlying forest (`ssg_isAcyclic_toSimpleGraphInclusive`,
   `ssg_isOrientedForest`).
3. **Exact counts**: `localOptCount` (`o^\star`) and `ssg_arcCount_add_localOptCount`
   (`|\mathcal{E}| + o^\star = \binom{n}{p}`, `ssg_arcCount_eq`).
4. **Disjoint-tree basins and global optimality**: `ssg_wcc_existsUnique_localOpt`,
   `wccEquivLocalOpt`, `ssg_wcc_card_eq_localOptCount`, `ssg_existsUnique_localOpt_reachable`,
   `ssg_eq_of_arrowWalk`, `ssg_arrowWalk_subsingleton`, `ssg_existsUnique_localOpt_arrowWalk`,
   `exists_globalMin_isSwapLocalMinimum`, `one_le_localOptCount`, and
   `globalMin_of_localOptCount_eq_one`.
5. **Concrete `Fin 4`, `p = 2` witnesses**: `ssg_fin4_unique_opt_witness` (`localOptCount = 1`,
   `arcCount = 5`), `ssg_fin4_two_opt_witness` (`localOptCount = 2`, `arcCount = 4`), and
   `ipmuSSG_fin4_two_opt_witness`.

## Main declarations

- `Papers.arxiv_2602_16170.ssg`, `Papers.arxiv_2602_16170.ipmuSSG`,
  `Papers.arxiv_2602_16170.ssg_adj_iff`,
  `Papers.arxiv_2602_16170.ssg_adj_mem_swapNeighborhood`,
  `Papers.arxiv_2602_16170.ssg_adj_obj_lt`,
  `Papers.arxiv_2602_16170.ssg_adj_le_swapNeighbors`,
  `Papers.arxiv_2602_16170.ssg_isSink_iff`,
  `Papers.arxiv_2602_16170.ssg_eq_of_adj_left`,
  `Papers.arxiv_2602_16170.ssg_outDegree_eq_zero_of_isLocalMin`,
  `Papers.arxiv_2602_16170.ssg_outDegree_eq_one_of_not_isLocalMin`,
  `Papers.arxiv_2602_16170.ssg_outDegree_le_one`.
- `Papers.arxiv_2602_16170.ssg_isAcyclic`, `Papers.arxiv_2602_16170.ssg_reverse_isOutForest`,
  `Papers.arxiv_2602_16170.ssg_reverse_isRootedForest`,
  `Papers.arxiv_2602_16170.ssg_isAcyclic_toSimpleGraphInclusive`,
  `Papers.arxiv_2602_16170.ssg_isOrientedForest`.
- `Papers.arxiv_2602_16170.localOptCount`,
  `Papers.arxiv_2602_16170.ssg_arcCount_add_localOptCount`,
  `Papers.arxiv_2602_16170.ssg_arcCount_eq`.
- `Papers.arxiv_2602_16170.ssg_wcc_existsUnique_localOpt`,
  `Papers.arxiv_2602_16170.wccEquivLocalOpt`,
  `Papers.arxiv_2602_16170.ssg_wcc_card_eq_localOptCount`,
  `Papers.arxiv_2602_16170.ssg_existsUnique_localOpt_reachable`,
  `Papers.arxiv_2602_16170.ssg_eq_of_arrowWalk`,
  `Papers.arxiv_2602_16170.ssg_arrowWalk_subsingleton`,
  `Papers.arxiv_2602_16170.ssg_existsUnique_localOpt_arrowWalk`,
  `Papers.arxiv_2602_16170.exists_globalMin_isSwapLocalMinimum`,
  `Papers.arxiv_2602_16170.one_le_localOptCount`,
  `Papers.arxiv_2602_16170.globalMin_of_localOptCount_eq_one`.
- `Papers.arxiv_2602_16170.ssg_fin4_unique_opt_witness`,
  `Papers.arxiv_2602_16170.ssg_fin4_two_opt_witness`,
  `Papers.arxiv_2602_16170.ipmuSSG_fin4_two_opt_witness`.

## Source correspondence

- `IpMU.tex` (`\label{sub:hard}`, lines 793–861):
  - Search Space Graph `(\mathcal{V}, \mathcal{E})` (Eqs. (7)–(8), lines 809–818): `ssg`, `ipmuSSG`,
    `ssg_adj_mem_swapNeighborhood`, `ssg_adj_obj_lt`, `ssg_adj_le_swapNeighbors`, `ssg_isSink_iff`,
    `ssg_outDegree_le_one`.
  - Vertex and arc counts `|\mathcal{V}| = \binom{n}{p}`, `|\mathcal{E}| = |\mathcal{V}| - o^\star`
    (line 819): `localOptCount`, `ssg_arcCount_add_localOptCount`, `ssg_arcCount_eq`.
  - Forest structure and disjoint basins (lines 819–820): `ssg_isAcyclic`,
    `ssg_reverse_isOutForest`, `ssg_reverse_isRootedForest`,
    `ssg_isAcyclic_toSimpleGraphInclusive`, `ssg_wcc_existsUnique_localOpt`, `wccEquivLocalOpt`,
    `ssg_wcc_card_eq_localOptCount`, `ssg_existsUnique_localOpt_reachable`,
    `ssg_existsUnique_localOpt_arrowWalk`.
  - Single-tree global optimality and multi-tree witnesses (lines 823–855):
    `exists_globalMin_isSwapLocalMinimum`, `one_le_localOptCount`,
    `globalMin_of_localOptCount_eq_one`, `ssg_fin4_unique_opt_witness`,
    `ssg_fin4_two_opt_witness`, `ipmuSSG_fin4_two_opt_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_16170

/-! ### Search Space Graph definition and local step properties -/

section SearchSpaceGraphDef

/-- The Search Space Graph `(\mathcal{V}, \mathcal{E})` on `MedianConfig V p`:
there is a directed arc `S → S'` precisely when `S'` differs from `S` and equals the
deterministic best-improving swap neighbor `bestImprovingSwap V f p S.1`. -/
noncomputable def ssg (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ) :
    Digraph (MedianConfig V p) where
  Adj S S' := S.1 ≠ S'.1 ∧ S'.1 = bestImprovingSwap V f p S.1

/-- Definitional unfolding of `Papers.arxiv_2602_16170.ssg`. -/
lemma ssg_def (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ) :
    ssg V f p = ⟨fun S S' ↦ S.1 ≠ S'.1 ∧ S'.1 = bestImprovingSwap V f p S.1⟩ := rfl

/-- Adjacency characterization for `Papers.arxiv_2602_16170.ssg`. -/
@[simp, grind =] theorem ssg_adj_iff {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    {S S' : MedianConfig V p} :
    (ssg V f p).Adj S S' ↔ S.1 ≠ S'.1 ∧ S'.1 = bestImprovingSwap V f p S.1 := Iff.rfl

/-- The IpMU Search Space Graph obtained by instantiating `ssg` with the two-phase evaluation
objective `evalMedians ω B u C1 C2 FP`. -/
noncomputable def ipmuSSG (V : Type*) [Fintype V] [Quiver V] [∀ a b : V, Fintype (a ⟶ b)]
    (ω : V → ℝ) (B : ℝ) (u : Arc V → ℝ) (C1 C2 : V → V → ℝ)
    (FP : V → V → Finset (Arc V)) (p : ℕ) : Digraph (MedianConfig V p) :=
  ssg V (evalMedians ω B u C1 C2 FP) p

/-- Definitional unfolding of `Papers.arxiv_2602_16170.ipmuSSG`. -/
lemma ipmuSSG_def (V : Type*) [Fintype V] [Quiver V] [∀ a b : V, Fintype (a ⟶ b)]
    (ω : V → ℝ) (B : ℝ) (u : Arc V → ℝ) (C1 C2 : V → V → ℝ)
    (FP : V → V → Finset (Arc V)) (p : ℕ) :
    ipmuSSG V ω B u C1 C2 FP p = ssg V (evalMedians ω B u C1 C2 FP) p := rfl

/-- Adjacency characterization for `Papers.arxiv_2602_16170.ipmuSSG`. -/
@[simp, grind =] theorem ipmuSSG_adj {V : Type*} [Fintype V] [Quiver V]
    [∀ a b : V, Fintype (a ⟶ b)] {ω : V → ℝ} {B : ℝ} {u : Arc V → ℝ} {C1 C2 : V → V → ℝ}
    {FP : V → V → Finset (Arc V)} {p : ℕ} {S S' : MedianConfig V p} :
    (ipmuSSG V ω B u C1 C2 FP p).Adj S S' ↔
      S.1 ≠ S'.1 ∧ S'.1 = bestImprovingSwap V (evalMedians ω B u C1 C2 FP) p S.1 := Iff.rfl

/-- Alternative adjacency characterization in terms of non-local-minimality of `S`. -/
theorem ssg_adj_iff_not_isLocalMin {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    {S S' : MedianConfig V p} :
    (ssg V f p).Adj S S' ↔
      ¬ IsSwapLocalMinimum f p S.1 ∧ S'.1 = bestImprovingSwap V f p S.1 := by
  rw [ssg_adj_iff]; refine and_congr_left fun h ↦ ?_
  rw [h, ne_comm, ne_eq, bestImprovingSwap_eq_self_iff S.2]

/-- Every non-locally-optimal configuration `S` has a directed arc in `ssg V f p` to its
`bestImprovingSwap` step. -/
theorem ssg_adj_bestImprovingSwap {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    {S : MedianConfig V p} (hnot : ¬ IsSwapLocalMinimum f p S.1) :
    (ssg V f p).Adj S ⟨bestImprovingSwap V f p S.1, bestImprovingSwap_card f S.2⟩ :=
  ssg_adj_iff_not_isLocalMin.mpr ⟨hnot, rfl⟩

/-- Every arc `(S, S')` in `ssg V f p` sends `S'` into the swap neighborhood of `S`. -/
theorem ssg_adj_mem_swapNeighborhood {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    {S S' : MedianConfig V p} (h : (ssg V f p).Adj S S') : S'.1 ∈ swapNeighborhood V p S.1 :=
  let ⟨hnot, heq⟩ := ssg_adj_iff_not_isLocalMin.mp h
  heq ▸ bestImprovingSwap_mem_swapNeighborhood S.2 hnot

/-- Every arc `(S, S')` in `ssg V f p` strictly decreases the objective `f`. -/
theorem ssg_adj_obj_lt {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    {S S' : MedianConfig V p} (h : (ssg V f p).Adj S S') : f S'.1 < f S.1 :=
  let ⟨hnot, heq⟩ := ssg_adj_iff_not_isLocalMin.mp h
  heq ▸ bestImprovingSwap_lt_of_not_isSwapLocalMinimum S.2 hnot

/-- Every arc `(S, S')` in `ssg V f p` attains the minimum objective over `swapNeighborhood`. -/
theorem ssg_adj_le_swapNeighbors {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    {S S' : MedianConfig V p} (h : (ssg V f p).Adj S S') {U : Finset V}
    (hU : U ∈ swapNeighborhood V p S.1) : f S'.1 ≤ f U :=
  (ssg_adj_iff.mp h).2 ▸ bestImprovingSwap_le_of_mem_swapNeighborhood f S.2 hU

/-- A configuration `S` is a sink in `ssg V f p` iff it is a swap local minimum of `f`. -/
@[simp, grind =] theorem ssg_isSink_iff {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    {S : MedianConfig V p} : (ssg V f p).IsSink S ↔ IsSwapLocalMinimum f p S.1 := by
  rw [Digraph.isSink_iff]
  refine ⟨fun h ↦ ?_, fun hmin S' h ↦ (ssg_adj_iff_not_isLocalMin.mp h).1 hmin⟩
  by_contra hnot; exact h _ (ssg_adj_bestImprovingSwap hnot)

/-- Every vertex of `ssg V f p` has at most one out-neighbor. -/
theorem ssg_eq_of_adj_left {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    {S S₁ S₂ : MedianConfig V p} (h₁ : (ssg V f p).Adj S S₁) (h₂ : (ssg V f p).Adj S S₂) :
    S₁ = S₂ := Subtype.ext ((ssg_adj_iff.mp h₁).2.trans (ssg_adj_iff.mp h₂).2.symm)

/-- Every swap local minimum has out-degree `0` in `ssg V f p`. -/
theorem ssg_outDegree_eq_zero_of_isLocalMin {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    {S : MedianConfig V p} (hmin : IsSwapLocalMinimum f p S.1) : (ssg V f p).outDegree S = 0 :=
  Digraph.isSink_iff_outDegree_eq_zero.mp (ssg_isSink_iff.mpr hmin)

/-- Every non-locally-optimal configuration has out-degree `1` in `ssg V f p`. -/
theorem ssg_outDegree_eq_one_of_not_isLocalMin {V : Type*} [Fintype V] {f : Finset V → ℝ}
    {p : ℕ} {S : MedianConfig V p} (hnot : ¬ IsSwapLocalMinimum f p S.1) :
    (ssg V f p).outDegree S = 1 := by
  let S' : MedianConfig V p := ⟨bestImprovingSwap V f p S.1, bestImprovingSwap_card f S.2⟩
  have hadj : (ssg V f p).Adj S S' := ssg_adj_bestImprovingSwap hnot
  have hset : (ssg V f p).outNeighborSet S = {S'} := by
    ext T; rw [Digraph.mem_outNeighborSet_iff, Set.mem_singleton_iff]
    exact ⟨fun hT ↦ ssg_eq_of_adj_left hT hadj, fun hT ↦ hT ▸ hadj⟩
  rw [Digraph.outDegree_def, hset, Set.ncard_singleton]

/-- Every configuration in `ssg V f p` has out-degree at most `1`. -/
theorem ssg_outDegree_le_one {V : Type*} [Fintype V] (f : Finset V → ℝ) (p : ℕ)
    (S : MedianConfig V p) : (ssg V f p).outDegree S ≤ 1 := by
  by_cases hmin : IsSwapLocalMinimum f p S.1
  · rw [ssg_outDegree_eq_zero_of_isLocalMin hmin]; exact zero_le_one
  · rw [ssg_outDegree_eq_one_of_not_isLocalMin hmin]

end SearchSpaceGraphDef

/-! ### Acyclicity and out-forest / rooted-forest structure -/

section AcyclicityAndForests

/-- Positive-length reachability in `ssg V f p` strictly decreases the objective `f`. -/
theorem ssg_transGen_obj_lt {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    {S S' : MedianConfig V p} (h : Relation.TransGen (ssg V f p).Adj S S') : f S'.1 < f S.1 := by
  induction h with
  | single hadj => exact ssg_adj_obj_lt hadj
  | tail _ hadj ih => exact (ssg_adj_obj_lt hadj).trans ih

/-- Reachability along zero or more arcs in `ssg V f p` is monotone nonincreasing in `f`. -/
theorem ssg_reflTransGen_obj_le {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    {S S' : MedianConfig V p} (h : Relation.ReflTransGen (ssg V f p).Adj S S') : f S'.1 ≤ f S.1 :=
  (Relation.reflTransGen_iff_eq_or_transGen.mp h).elim (fun heq ↦ heq ▸ le_rfl)
    fun htr ↦ (ssg_transGen_obj_lt htr).le

/-- The Search Space Graph `ssg V f p` is directed-acyclic (`Digraph.IsAcyclic`). -/
theorem ssg_isAcyclic {V : Type*} [Fintype V] (f : Finset V → ℝ) (p : ℕ) : (ssg V f p).IsAcyclic :=
  Digraph.isAcyclic_iff.mpr fun S hSS ↦ lt_irrefl (f S.1) (ssg_transGen_obj_lt hSS)

/-- The converse `(ssg V f p).reverse` is an out-forest (`Digraph.IsOutForest`). -/
theorem ssg_reverse_isOutForest {V : Type*} [Fintype V] (f : Finset V → ℝ) (p : ℕ) :
    (ssg V f p).reverse.IsOutForest :=
  Digraph.isOutForest_iff.mpr ⟨(ssg_isAcyclic f p).reverse, fun _ _ _ h₁ h₂ ↦
    ssg_eq_of_adj_left ((Digraph.reverse_adj _ _ _).mp h₁) ((Digraph.reverse_adj _ _ _).mp h₂)⟩

/-- The converse `(ssg V f p).reverse` is a rooted forest (`Digraph.IsRootedForest`). -/
theorem ssg_reverse_isRootedForest {V : Type*} [Fintype V] (f : Finset V → ℝ) (p : ℕ) :
    (ssg V f p).reverse.IsRootedForest := by
  have hof := ssg_reverse_isOutForest f p
  exact Digraph.isRootedForest_iff.mpr ⟨Digraph.isOrientedForest_iff.mpr
    ⟨hof.isOriented, hof.isAcyclic_toSimpleGraphInclusive⟩, hof.inNeighborSet_subsingleton⟩

/-- The inclusive underlying simple graph of `ssg V f p` is acyclic (an undirected forest). -/
theorem ssg_isAcyclic_toSimpleGraphInclusive {V : Type*} [Fintype V] (f : Finset V → ℝ) (p : ℕ) :
    (ssg V f p).toSimpleGraphInclusive.IsAcyclic := by
  rw [← Digraph.toSimpleGraphInclusive_reverse]
  exact (ssg_reverse_isOutForest f p).isAcyclic_toSimpleGraphInclusive

/-- The Search Space Graph `ssg V f p` is an oriented forest (`Digraph.IsOrientedForest`). -/
theorem ssg_isOrientedForest {V : Type*} [Fintype V] (f : Finset V → ℝ) (p : ℕ) :
    (ssg V f p).IsOrientedForest :=
  Digraph.isOrientedForest_iff.mpr
    ⟨(ssg_isAcyclic f p).isOriented, ssg_isAcyclic_toSimpleGraphInclusive f p⟩

end AcyclicityAndForests

/-! ### Exact vertex and arc counts -/

section Counts

/-- Number `o^\star` of swap local minima of `f` among `p`-element subsets of `V`. -/
noncomputable def localOptCount (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ) : ℕ := by
  classical exact (Finset.univ.filter fun S : MedianConfig V p ↦ IsSwapLocalMinimum f p S.1).card

/-- Definitional unfolding of `Papers.arxiv_2602_16170.localOptCount`. -/
lemma localOptCount_def (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ) :
    localOptCount V f p = (by classical
      exact (Finset.univ.filter fun S : MedianConfig V p ↦ IsSwapLocalMinimum f p S.1).card) := rfl

/-- `localOptCount V f p` equals the sink count `(ssg V f p).leafCount`. -/
theorem localOptCount_eq_leafCount (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ) :
    localOptCount V f p = (ssg V f p).leafCount := by
  classical rw [localOptCount_def, Digraph.leafCount_eq_card_filter]
  exact congrArg Finset.card (by ext S; simp [ssg_isSink_iff])

/-- `localOptCount V f p` equals `Nat.card {S : MedianConfig V p // IsSwapLocalMinimum f p S.1}`.
-/
theorem localOptCount_eq_natCard (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ) :
    localOptCount V f p = Nat.card {S : MedianConfig V p // IsSwapLocalMinimum f p S.1} := by
  classical rw [localOptCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Exact Search Space Graph edge-count identity: `|\mathcal{E}| + o^\star = \binom{n}{p}`. -/
theorem ssg_arcCount_add_localOptCount (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ) :
    (ssg V f p).arcCount + localOptCount V f p = (Fintype.card V).choose p := by
  classical
  have harc := (ssg_reverse_isRootedForest f p).arcCount_eq_card_nonSources
  rw [Digraph.arcCount_reverse] at harc
  have hnon : (@Finset.filter (MedianConfig V p)
      (fun S ↦ ¬ (ssg V f p).reverse.IsSource S) (Classical.decPred _) Finset.univ) =
      Finset.univ.filter (fun S : MedianConfig V p ↦ ¬ IsSwapLocalMinimum f p S.1) := by
    ext S; simp [Digraph.isSource_reverse_iff, ssg_isSink_iff]
  rw [harc, hnon, localOptCount_def, add_comm, Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (MedianConfig V p))) (p := fun S ↦ IsSwapLocalMinimum f p S.1),
    Finset.card_univ, card_medianConfig]

/-- Exact Search Space Graph edge count `|\mathcal{E}| = \binom{n}{p} - o^\star`. -/
theorem ssg_arcCount_eq (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ) :
    (ssg V f p).arcCount = (Fintype.card V).choose p - localOptCount V f p := by
  have h := ssg_arcCount_add_localOptCount V f p; omega

/-- The number of swap local minima is at most `\binom{n}{p}`. -/
theorem localOptCount_le_card (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ) :
    localOptCount V f p ≤ (Fintype.card V).choose p := by
  have h := ssg_arcCount_add_localOptCount V f p; omega

end Counts

/-! ### Disjoint-tree basins of attraction and single-tree global optimality -/

section BasinsAndOptimality

/-- Every weakly connected component `W` of `ssg V f p` contains a unique swap local optimum. -/
theorem ssg_wcc_existsUnique_localOpt {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    (W : (ssg V f p).WCC) :
    ∃! S₀ : MedianConfig V p, S₀ ∈ W.carrier ∧ IsSwapLocalMinimum f p S₀.1 := by
  let W' := (ssg V f p).wccReverseEquiv.symm W
  have hcar : W'.carrier = W.carrier := by
    rw [← Digraph.carrier_wccReverseEquiv (ssg V f p) W']; simp [W']
  simpa only [hcar, Digraph.isSource_reverse_iff, ssg_isSink_iff] using
    (ssg_reverse_isOutForest f p).existsUnique_root_in_wcc W'

/-- Canonical bijection between weakly connected components (connected trees) of `ssg V f p` and
swap local minima of `f` on `MedianConfig V p`. -/
noncomputable def wccEquivLocalOpt (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ) :
    (ssg V f p).WCC ≃ {S : MedianConfig V p // IsSwapLocalMinimum f p S.1} where
  toFun W := ⟨Classical.choose (ssg_wcc_existsUnique_localOpt W),
    (Classical.choose_spec (ssg_wcc_existsUnique_localOpt W)).1.2⟩
  invFun S := (ssg V f p).toWCC S.1
  left_inv W :=
    Digraph.WCC.mem_carrier.mp (Classical.choose_spec (ssg_wcc_existsUnique_localOpt W)).1.1
  right_inv S := Subtype.ext ((Classical.choose_spec
    (ssg_wcc_existsUnique_localOpt ((ssg V f p).toWCC S.1))).2 S.1
      ⟨Digraph.WCC.mem_carrier_self (ssg V f p) S.1, S.2⟩).symm

/-- The local optimum chosen by `wccEquivLocalOpt` for component `W` lies in `W.carrier`. -/
theorem wccEquivLocalOpt_mem_carrier {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    (W : (ssg V f p).WCC) : (wccEquivLocalOpt V f p W : MedianConfig V p) ∈ W.carrier :=
  (Classical.choose_spec (ssg_wcc_existsUnique_localOpt W)).1.1

/-- Evaluation of `(wccEquivLocalOpt V f p).symm` sends a local optimum to its component. -/
@[simp, grind =] theorem wccEquivLocalOpt_symm_apply {V : Type*} [Fintype V] (f : Finset V → ℝ)
    (p : ℕ) (S : {S : MedianConfig V p // IsSwapLocalMinimum f p S.1}) :
    (wccEquivLocalOpt V f p).symm S = (ssg V f p).toWCC S.1 := rfl

/-- Characterization of `wccEquivLocalOpt V f p W = S` via membership in `W.carrier`. -/
theorem wccEquivLocalOpt_eq_iff {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    {W : (ssg V f p).WCC} {S : {S : MedianConfig V p // IsSwapLocalMinimum f p S.1}} :
    wccEquivLocalOpt V f p W = S ↔ S.1 ∈ W.carrier := by
  rw [← Equiv.eq_symm_apply, wccEquivLocalOpt_symm_apply, Digraph.WCC.mem_carrier, eq_comm]

/-- Every configuration in a weakly connected component `W` of `ssg V f p` converges along the
search space graph to the unique local optimum of `W`. -/
theorem ssg_reflTransGen_wccEquivLocalOpt {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    {W : (ssg V f p).WCC} {S : MedianConfig V p} (hS : S ∈ W.carrier) :
    Relation.ReflTransGen (ssg V f p).Adj S (wccEquivLocalOpt V f p W).1 := by
  let W' := (ssg V f p).wccReverseEquiv.symm W
  have hcar : W'.carrier = W.carrier := by
    rw [← Digraph.carrier_wccReverseEquiv (ssg V f p) W']; simp [W']
  have hr : (ssg V f p).reverse.IsSource (wccEquivLocalOpt V f p W).1 := by
    rw [Digraph.isSource_reverse_iff, ssg_isSink_iff]; exact (wccEquivLocalOpt V f p W).2
  rw [← Digraph.reflTransGen_reverse_iff]
  exact (ssg_reverse_isOutForest f p).reflTransGen_of_isSource_of_mem_carrier
    (hcar ▸ wccEquivLocalOpt_mem_carrier W) hr (hcar ▸ hS)

/-- Two swap local minima lie in the same weakly connected component of `ssg V f p` iff they are
equal. -/
theorem ssg_toWCC_eq_iff_of_isLocalMin {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    {S₁ S₂ : MedianConfig V p} (h₁ : IsSwapLocalMinimum f p S₁.1)
    (h₂ : IsSwapLocalMinimum f p S₂.1) : (ssg V f p).toWCC S₁ = (ssg V f p).toWCC S₂ ↔ S₁ = S₂ :=
  ⟨fun h ↦ Subtype.ext_iff.mp ((wccEquivLocalOpt V f p).symm.injective
    (a₁ := ⟨S₁, h₁⟩) (a₂ := ⟨S₂, h₂⟩) h), fun h ↦ h ▸ rfl⟩

/-- The number of weakly connected components (disjoint trees) of `ssg V f p` equals
`localOptCount V f p`. -/
theorem ssg_wcc_card_eq_localOptCount (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ) :
    Nat.card (ssg V f p).WCC = localOptCount V f p := by
  rw [Nat.card_congr (wccEquivLocalOpt V f p), localOptCount_eq_natCard]

/-- Every configuration `S : MedianConfig V p` reaches a unique swap local minimum along
`ssg V f p`. -/
theorem ssg_existsUnique_localOpt_reachable {V : Type*} [Fintype V] (f : Finset V → ℝ) (p : ℕ)
    (S : MedianConfig V p) :
    ∃! S₀ : MedianConfig V p,
      IsSwapLocalMinimum f p S₀.1 ∧ Relation.ReflTransGen (ssg V f p).Adj S S₀ := by
  simpa only [Digraph.isSource_reverse_iff, ssg_isSink_iff, Digraph.reflTransGen_reverse_iff]
    using (ssg_reverse_isOutForest f p).existsUnique_root_reflTransGen S

private def reverseArrowWalk {V : Type*} {D : Digraph V} {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk D.AdjHom u v → TauCeti.ArrowWalk D.reverse.AdjHom v u
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil _
  | _, @Quiver.Path.cons _ .(_) _ _ _ q e => TauCeti.ArrowWalk.comp
      ((TauCeti.ArrowWalk.nil _).cons (⟨e.down⟩ : D.reverse.AdjHom _ _)) (reverseArrowWalk q)

private lemma vertices_reverseArrowWalk {V : Type*} {D : Digraph V} {u : V} :
    ∀ {v : V} (p : TauCeti.ArrowWalk D.AdjHom u v),
      (reverseArrowWalk p).vertices = p.vertices.reverse
  | _, @Quiver.Path.nil _ .(_) _ => by simp [reverseArrowWalk]
  | _, @Quiver.Path.cons _ .(_) _ _ _ q e => by
    rw [reverseArrowWalk, TauCeti.ArrowWalk.vertices_nil_cons_comp, vertices_reverseArrowWalk q,
      TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.reverse_append,
      List.reverse_singleton, List.singleton_append]

/-- In `ssg V f p`, any two directed walks between the same endpoints are equal. -/
theorem ssg_eq_of_arrowWalk {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    {S S' : MedianConfig V p} (w₁ w₂ : TauCeti.ArrowWalk (ssg V f p).AdjHom S S') : w₁ = w₂ := by
  have hrev := (ssg_reverse_isOutForest f p).eq_of_arrowWalk
    (reverseArrowWalk w₁) (reverseArrowWalk w₂)
  have hvr := congrArg (TauCeti.ArrowWalk.vertices (Q := (ssg V f p).reverse.AdjHom)) hrev
  rw [vertices_reverseArrowWalk, vertices_reverseArrowWalk] at hvr
  exact TauCeti.ArrowWalk.vertices_injective (List.reverse_injective hvr)

/-- In `ssg V f p`, the type of directed walks between any two configurations is a subsingleton.
-/
theorem ssg_arrowWalk_subsingleton {V : Type*} [Fintype V] (f : Finset V → ℝ) (p : ℕ)
    (S S' : MedianConfig V p) : Subsingleton (TauCeti.ArrowWalk (ssg V f p).AdjHom S S') :=
  ⟨fun w₁ w₂ ↦ ssg_eq_of_arrowWalk w₁ w₂⟩

/-- Every configuration `S : MedianConfig V p` admits a unique pair `(S₀, w)` consisting of a
swap local minimum `S₀` and a directed walk `w` in `ssg V f p` from `S` to `S₀`. -/
theorem ssg_existsUnique_localOpt_arrowWalk {V : Type*} [Fintype V] (f : Finset V → ℝ) (p : ℕ)
    (S : MedianConfig V p) :
    ∃! x : Σ S₀ : MedianConfig V p, TauCeti.ArrowWalk (ssg V f p).AdjHom S S₀,
      IsSwapLocalMinimum f p x.1.1 := by
  obtain ⟨S₀, ⟨hloc, hreach⟩, huniq⟩ := ssg_existsUnique_localOpt_reachable f p S
  obtain ⟨w⟩ := (Digraph.nonempty_arrowWalk_iff_reflTransGen (D := ssg V f p)).mpr hreach
  refine ⟨⟨S₀, w⟩, hloc, fun ⟨S₁, w₁⟩ hloc₁ ↦ ?_⟩
  obtain rfl : S₁ = S₀ := huniq S₁ ⟨hloc₁,
    (Digraph.nonempty_arrowWalk_iff_reflTransGen (D := ssg V f p)).mp ⟨w₁⟩⟩
  exact congrArg (Sigma.mk S₁) (ssg_eq_of_arrowWalk w₁ w)

/-- Whenever `p ≤ Fintype.card V`, the configuration space `MedianConfig V p` is nonempty. -/
theorem nonempty_medianConfig_of_le {V : Type*} [Fintype V] {p : ℕ}
    (hp : p ≤ Fintype.card V) : Nonempty (MedianConfig V p) := by
  rw [← Fintype.card_pos_iff, card_medianConfig]; exact Nat.choose_pos hp

/-- Every global minimizer of `f` on `MedianConfig V p` is a swap local minimum. -/
theorem isSwapLocalMinimum_of_globalMin {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    {S : MedianConfig V p} (hmin : ∀ T : MedianConfig V p, f S.1 ≤ f T.1) :
    IsSwapLocalMinimum f p S.1 := by
  rw [isSwapLocalMinimum_iff]; exact fun S' hS' ↦ hmin ⟨S', card_of_mem_swapNeighborhood hS'⟩

/-- Whenever `p ≤ Fintype.card V`, `f` attains a global minimum on `MedianConfig V p` which is
also a swap local minimum. -/
theorem exists_globalMin_isSwapLocalMinimum {V : Type*} [Fintype V] (f : Finset V → ℝ) {p : ℕ}
    (hp : p ≤ Fintype.card V) :
    ∃ S : MedianConfig V p,
      IsSwapLocalMinimum f p S.1 ∧ ∀ T : MedianConfig V p, f S.1 ≤ f T.1 := by
  have hne : Nonempty (MedianConfig V p) := nonempty_medianConfig_of_le hp
  obtain ⟨S, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (MedianConfig V p))
    (fun T ↦ f T.1) Finset.univ_nonempty
  exact ⟨S, isSwapLocalMinimum_of_globalMin fun T ↦ hmin T (Finset.mem_univ T),
    fun T ↦ hmin T (Finset.mem_univ T)⟩

/-- Whenever `p ≤ Fintype.card V`, there is at least one swap local minimum (`1 ≤ o^\star`). -/
theorem one_le_localOptCount {V : Type*} [Fintype V] (f : Finset V → ℝ) {p : ℕ}
    (hp : p ≤ Fintype.card V) : 1 ≤ localOptCount V f p := by
  classical
  obtain ⟨S, hloc, -⟩ := exists_globalMin_isSwapLocalMinimum f hp
  rw [localOptCount_def]
  exact Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hloc⟩⟩

/-- When `localOptCount V f p = 1`, every configuration `S : MedianConfig V p` converges in
`ssg V f p` to the unique swap local minimum `S₀` (single-tree search space). -/
theorem ssg_reflTransGen_of_localOptCount_eq_one {V : Type*} [Fintype V] {f : Finset V → ℝ}
    {p : ℕ} (hcard : localOptCount V f p = 1) {S₀ : MedianConfig V p}
    (hloc : IsSwapLocalMinimum f p S₀.1) (S : MedianConfig V p) :
    Relation.ReflTransGen (ssg V f p).Adj S S₀ := by
  classical
  obtain ⟨S', ⟨hloc', hreach⟩, -⟩ := ssg_existsUnique_localOpt_reachable f p S
  have hsub : (Finset.univ.filter fun T : MedianConfig V p ↦ IsSwapLocalMinimum f p T.1 :
      Set (MedianConfig V p)).Subsingleton :=
    Finset.card_le_one.mp (by rw [← localOptCount_def]; omega)
  have heq : S' = S₀ := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ S', hloc'⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hloc⟩)
  exact heq ▸ hreach

/-- **Single-tree global optimality**: when `localOptCount V f p = 1`, any swap local minimum
`S₀ : MedianConfig V p` is a global minimum of `f` over all `MedianConfig V p`. -/
theorem globalMin_of_localOptCount_eq_one {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    (hcard : localOptCount V f p = 1) {S₀ : MedianConfig V p}
    (hloc : IsSwapLocalMinimum f p S₀.1) : ∀ T : MedianConfig V p, f S₀.1 ≤ f T.1 :=
  fun T ↦ ssg_reflTransGen_obj_le (ssg_reflTransGen_of_localOptCount_eq_one hcard hloc T)

end BasinsAndOptimality

/-! ### `ipmuSSG` specializations -/

section IpMUSSG

variable {V : Type*} [Fintype V] [Quiver V] [∀ a b : V, Fintype (a ⟶ b)]

/-- The IpMU Search Space Graph `ipmuSSG` is acyclic. -/
theorem ipmuSSG_isAcyclic (ω : V → ℝ) (B : ℝ) (u : Arc V → ℝ) (C1 C2 : V → V → ℝ)
    (FP : V → V → Finset (Arc V)) (p : ℕ) : (ipmuSSG V ω B u C1 C2 FP p).IsAcyclic :=
  ssg_isAcyclic (evalMedians ω B u C1 C2 FP) p

/-- The converse of `ipmuSSG` is an out-forest (`Digraph.IsOutForest`). -/
theorem ipmuSSG_reverse_isOutForest (ω : V → ℝ) (B : ℝ) (u : Arc V → ℝ) (C1 C2 : V → V → ℝ)
    (FP : V → V → Finset (Arc V)) (p : ℕ) : (ipmuSSG V ω B u C1 C2 FP p).reverse.IsOutForest :=
  ssg_reverse_isOutForest (evalMedians ω B u C1 C2 FP) p

/-- The converse of `ipmuSSG` is a rooted forest (`Digraph.IsRootedForest`). -/
theorem ipmuSSG_reverse_isRootedForest (ω : V → ℝ) (B : ℝ) (u : Arc V → ℝ) (C1 C2 : V → V → ℝ)
    (FP : V → V → Finset (Arc V)) (p : ℕ) :
    (ipmuSSG V ω B u C1 C2 FP p).reverse.IsRootedForest :=
  ssg_reverse_isRootedForest (evalMedians ω B u C1 C2 FP) p

/-- Exact edge count of `ipmuSSG`: `|\mathcal{E}| = \binom{n}{p} - o^\star`. -/
theorem ipmuSSG_arcCount_eq (ω : V → ℝ) (B : ℝ) (u : Arc V → ℝ) (C1 C2 : V → V → ℝ)
    (FP : V → V → Finset (Arc V)) (p : ℕ) : (ipmuSSG V ω B u C1 C2 FP p).arcCount =
      (Fintype.card V).choose p - localOptCount V (evalMedians ω B u C1 C2 FP) p :=
  ssg_arcCount_eq V (evalMedians ω B u C1 C2 FP) p

/-- The number of connected trees of `ipmuSSG` equals `localOptCount`. -/
theorem ipmuSSG_wcc_card_eq_localOptCount (ω : V → ℝ) (B : ℝ) (u : Arc V → ℝ)
    (C1 C2 : V → V → ℝ) (FP : V → V → Finset (Arc V)) (p : ℕ) :
    Nat.card (ipmuSSG V ω B u C1 C2 FP p).WCC = localOptCount V (evalMedians ω B u C1 C2 FP) p :=
  ssg_wcc_card_eq_localOptCount V (evalMedians ω B u C1 C2 FP) p

end IpMUSSG

/-! ### Concrete `Fin 4`, `p = 2` unique-optimum and multi-optimum witnesses -/

section Witnesses

private lemma fin4_two_cases (S : Finset (Fin 4)) (hS : S.card = 2) :
    S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3} ∨ S = {1, 2} ∨ S = {1, 3} ∨ S = {2, 3} := by
  have hall : ∀ T ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      T = {0, 1} ∨ T = {0, 2} ∨ T = {0, 3} ∨ T = {1, 2} ∨ T = {1, 3} ∨ T = {2, 3} := by decide
  exact hall S (Finset.mem_powersetCard_univ.mpr hS)

private lemma not_isSwapLocalMinimum_of_lt {f : Finset (Fin 4) → ℝ} {S : Finset (Fin 4)}
    (T : Finset (Fin 4)) (hS : S.card = 2) (hT : T.card = 2) (hsdiff : (S \ T).card = 1)
    (hlt : f T < f S) : ¬ IsSwapLocalMinimum f 2 S := fun hmin ↦
  absurd hlt (not_lt_of_ge (hmin T (mem_swapNeighborhood_iff.mpr
    ⟨hT, (medianHammingDist_eq_card_sdiff (hS.trans hT.symm)).trans hsdiff⟩)))

private lemma fin4_two_opt_summary {f : Finset (Fin 4) → ℝ}
    (S02 S13 : MedianConfig (Fin 4) 2) (hS02 : S02.1 = {0, 2}) (hS13 : S13.1 = {1, 3})
    (h02_lt : f {0, 2} < f {1, 3}) (h13_01 : f {1, 3} ≤ f {0, 1})
    (h13_03 : f {1, 3} ≤ f {0, 3}) (h13_12 : f {1, 3} ≤ f {1, 2})
    (h13_23 : f {1, 3} ≤ f {2, 3}) :
    localOptCount (Fin 4) f 2 = 2 ∧ (ssg (Fin 4) f 2).arcCount = 4 ∧
    Nat.card (ssg (Fin 4) f 2).WCC = 2 ∧ IsSwapLocalMinimum f 2 {0, 2} ∧
    IsSwapLocalMinimum f 2 {1, 3} ∧
    (ssg (Fin 4) f 2).toWCC S02 ≠ (ssg (Fin 4) f 2).toWCC S13 := by
  have hglob02 : ∀ T : MedianConfig (Fin 4) 2, f S02.1 ≤ f T.1 := fun T ↦ by
    rw [hS02]; rcases fin4_two_cases T.1 T.2 with h | h | h | h | h | h <;> rw [h]
    exacts [h02_lt.le.trans h13_01, h02_lt.le.trans h13_03,
      h02_lt.le.trans h13_12, h02_lt.le, h02_lt.le.trans h13_23]
  have hloc02 : IsSwapLocalMinimum f 2 {0, 2} :=
    hS02 ▸ isSwapLocalMinimum_of_globalMin (S := S02) hglob02
  have hloc13 : IsSwapLocalMinimum f 2 {1, 3} := by
    rw [isSwapLocalMinimum_iff]; intro T hT
    have hne02 : T ≠ {0, 2} := fun heq ↦ by
      have hdist := (mem_swapNeighborhood_iff.mp hT).2
      rw [heq, medianHammingDist_eq_card_sdiff (by decide)] at hdist
      have h2 : (({1, 3} : Finset (Fin 4)) \ {0, 2}).card = 2 := by decide
      omega
    rcases fin4_two_cases T (card_of_mem_swapNeighborhood hT) with h | h | h | h | h | h <;> rw [h]
    exacts [h13_01, absurd h hne02, h13_03, h13_12, h13_23]
  have hother : ∀ S : MedianConfig (Fin 4) 2,
      IsSwapLocalMinimum f 2 S.1 → S = S02 ∨ S = S13 := fun S hS ↦ by
    have hkill : ∀ A : Finset (Fin 4), S.1 = A → A.card = 2 → (A \ {0, 2}).card = 1 →
        f {0, 2} < f A → False := fun A hA h1 h2 hlt ↦
      not_isSwapLocalMinimum_of_lt {0, 2} h1 (by decide) h2 hlt (hA ▸ hS)
    rcases fin4_two_cases S.1 S.2 with h | h | h | h | h | h
    · exact (hkill _ h (by decide) (by decide) (h02_lt.trans_le h13_01)).elim
    · exact Or.inl (Subtype.ext (h.trans hS02.symm))
    · exact (hkill _ h (by decide) (by decide) (h02_lt.trans_le h13_03)).elim
    · exact (hkill _ h (by decide) (by decide) (h02_lt.trans_le h13_12)).elim
    · exact Or.inr (Subtype.ext (h.trans hS13.symm))
    · exact (hkill _ h (by decide) (by decide) (h02_lt.trans_le h13_23)).elim
  have hne : S02 ≠ S13 := fun h ↦
    absurd (hS02.symm.trans ((congrArg Subtype.val h).trans hS13)) (by decide)
  have hcount : localOptCount (Fin 4) f 2 = 2 := by
    classical
    have hfilt : (Finset.univ.filter fun S : MedianConfig (Fin 4) 2 ↦
        IsSwapLocalMinimum f 2 S.1) = {S02, S13} := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨hother S, fun h ↦ h.elim (fun h1 ↦ h1 ▸ hS02 ▸ hloc02) (fun h2 ↦ h2 ▸ hS13 ▸ hloc13)⟩
    rw [localOptCount_def]; exact (congrArg Finset.card hfilt).trans (Finset.card_pair hne)
  exact ⟨hcount, by rw [ssg_arcCount_eq, hcount]; decide,
    by rw [ssg_wcc_card_eq_localOptCount, hcount], hloc02, hloc13,
    (ssg_toWCC_eq_iff_of_isLocalMin (hS02 ▸ hloc02) (hS13 ▸ hloc13)).not.mpr hne⟩

/-- **Unique-optimum single-tree SSG witness on `Fin 4`, `p = 2`**: with objective
`f S = ∑ i ∈ S, (2 : ℝ) ^ (3 - i.1)`, the configuration space has `6` vertices, `{2, 3}` is the
unique swap local minimum (`localOptCount = 1`), `ssg` has `5` arcs and `1` connected tree,
every vertex converges to `{2, 3}`, and `{2, 3}` is the global minimum. -/
theorem ssg_fin4_unique_opt_witness :
    let f : Finset (Fin 4) → ℝ := fun S ↦ ∑ i ∈ S, (2 : ℝ) ^ (3 - i.1)
    Fintype.card (MedianConfig (Fin 4) 2) = 6 ∧ localOptCount (Fin 4) f 2 = 1 ∧
    (ssg (Fin 4) f 2).arcCount = 5 ∧ Nat.card (ssg (Fin 4) f 2).WCC = 1 ∧
    IsSwapLocalMinimum f 2 ({2, 3} : Finset (Fin 4)) ∧
    (∀ T : MedianConfig (Fin 4) 2, f ({2, 3} : Finset (Fin 4)) ≤ f T.1) ∧
    (∀ S : MedianConfig (Fin 4) 2,
      Relation.ReflTransGen (ssg (Fin 4) f 2).Adj S ⟨{2, 3}, by decide⟩) := by
  intro f
  obtain ⟨hf01, hf02, hf03, hf12, hf13, hf23⟩ :
      f {0, 1} = 12 ∧ f {0, 2} = 10 ∧ f {0, 3} = 9 ∧
      f {1, 2} = 6 ∧ f {1, 3} = 5 ∧ f {2, 3} = 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · dsimp only [f]; rw [Finset.sum_pair (by decide)]; norm_num
  have hglob23 : ∀ T : MedianConfig (Fin 4) 2, f ({2, 3} : Finset (Fin 4)) ≤ f T.1 := fun T ↦ by
    rcases fin4_two_cases T.1 T.2 with h | h | h | h | h | h <;> rw [h]
    all_goals simp only [hf01, hf02, hf03, hf12, hf13, hf23]; norm_num
  let S23 : MedianConfig (Fin 4) 2 := ⟨{2, 3}, by decide⟩
  have hloc23 : IsSwapLocalMinimum f 2 ({2, 3} : Finset (Fin 4)) :=
    isSwapLocalMinimum_of_globalMin (S := S23) hglob23
  have huniq : ∀ S : MedianConfig (Fin 4) 2, IsSwapLocalMinimum f 2 S.1 → S = S23 := by
    intro S hS; apply Subtype.ext
    have hkill : ∀ A T : Finset (Fin 4), S.1 = A →
        (A.card = 2 ∧ T.card = 2 ∧ (A \ T).card = 1) → f T < f A → False :=
      fun A T hA ⟨h1, h2, h3⟩ hlt ↦ not_isSwapLocalMinimum_of_lt T h1 h2 h3 hlt (hA ▸ hS)
    rcases fin4_two_cases S.1 S.2 with h | h | h | h | h | h
    · exact (hkill _ {1, 3} h (by decide) (by rw [hf13, hf01]; norm_num)).elim
    · exact (hkill _ {2, 3} h (by decide) (by rw [hf23, hf02]; norm_num)).elim
    · exact (hkill _ {2, 3} h (by decide) (by rw [hf23, hf03]; norm_num)).elim
    · exact (hkill _ {2, 3} h (by decide) (by rw [hf23, hf12]; norm_num)).elim
    · exact (hkill _ {2, 3} h (by decide) (by rw [hf23, hf13]; norm_num)).elim
    · exact h
  have hcount : localOptCount (Fin 4) f 2 = 1 := by
    classical
    have hfilt : (Finset.univ.filter fun S : MedianConfig (Fin 4) 2 ↦
        IsSwapLocalMinimum f 2 S.1) = {S23} := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨huniq S, fun h ↦ h ▸ hloc23⟩
    rw [localOptCount_def]; exact (congrArg Finset.card hfilt).trans (Finset.card_singleton S23)
  exact ⟨by rw [card_medianConfig]; decide, hcount, by rw [ssg_arcCount_eq, hcount]; decide,
    by rw [ssg_wcc_card_eq_localOptCount, hcount], hloc23, hglob23,
    ssg_reflTransGen_of_localOptCount_eq_one hcount (S₀ := S23) hloc23⟩

/-- **Multi-optimum two-tree SSG witness on `Fin 4`, `p = 2`**: with objective
`f S = 4 - (∑ i ∈ S, (-1 : ℝ) ^ i.1) ^ 2 + ∑ i ∈ S, (i.1 : ℝ)`, the configuration space has `6`
vertices, `{0, 2}` (global minimum `2`) and `{1, 3}` (strictly suboptimal local minimum `4`) are
the two swap local minima (`localOptCount = 2`), `ssg` has `4` arcs and `2` disjoint connected
trees, and `{0, 2}`, `{1, 3}` lie in distinct weakly connected components. -/
theorem ssg_fin4_two_opt_witness :
    let f : Finset (Fin 4) → ℝ :=
      fun S ↦ 4 - (∑ i ∈ S, (-1 : ℝ) ^ i.1) ^ 2 + ∑ i ∈ S, (i.1 : ℝ)
    Fintype.card (MedianConfig (Fin 4) 2) = 6 ∧ localOptCount (Fin 4) f 2 = 2 ∧
    (ssg (Fin 4) f 2).arcCount = 4 ∧ Nat.card (ssg (Fin 4) f 2).WCC = 2 ∧
    IsSwapLocalMinimum f 2 ({0, 2} : Finset (Fin 4)) ∧
    IsSwapLocalMinimum f 2 ({1, 3} : Finset (Fin 4)) ∧
    f ({0, 2} : Finset (Fin 4)) < f ({1, 3} : Finset (Fin 4)) ∧
    (ssg (Fin 4) f 2).toWCC ⟨{0, 2}, by decide⟩ ≠
      (ssg (Fin 4) f 2).toWCC ⟨{1, 3}, by decide⟩ := by
  intro f
  obtain ⟨hf02, hf13, hf01, hf03, hf12, hf23⟩ :
      f {0, 2} = 2 ∧ f {1, 3} = 4 ∧ f {0, 1} = 5 ∧
      f {0, 3} = 7 ∧ f {1, 2} = 7 ∧ f {2, 3} = 9 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · dsimp only [f]; rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; norm_num
  obtain ⟨hcount, harc, hwcc, hloc02, hloc13, hwcc_ne⟩ :=
    fin4_two_opt_summary (f := f) ⟨{0, 2}, by decide⟩ ⟨{1, 3}, by decide⟩ rfl rfl
      (by rw [hf02, hf13]; norm_num) (by rw [hf13, hf01]; norm_num)
      (by rw [hf13, hf03]; norm_num) (by rw [hf13, hf12]; norm_num) (by rw [hf13, hf23]; norm_num)
  exact ⟨by rw [card_medianConfig]; decide, hcount, harc, hwcc, hloc02, hloc13,
    by rw [hf02, hf13]; norm_num, hwcc_ne⟩

/-- Complete loopless directed graph on `Fin 4` with a single arc `u ⟶ v` for each `u ≠ v`. -/
@[instance_reducible] def finFourCompleteQuiver : Quiver (Fin 4) where
  Hom u v := PLift (u ≠ v)

/-- Definitional unfolding of `Papers.arxiv_2602_16170.finFourCompleteQuiver`. -/
lemma finFourCompleteQuiver_def :
    finFourCompleteQuiver = ⟨fun u v : Fin 4 ↦ PLift (u ≠ v)⟩ := rfl

attribute [local instance] finFourCompleteQuiver

/-- Finite arrow-type instance for `finFourCompleteQuiver` on `Fin 4`. -/
local instance instFintypeFinFourCompleteHom (a b : Fin 4) : Fintype (a ⟶ b) :=
  inferInstanceAs (Fintype (PLift (a ≠ b)))

private theorem finFourCompleteStronglyConnected : IsStronglyConnected (Fin 4) := fun j i ↦ by
  by_cases h : j = i
  · subst h; exact ⟨Quiver.Path.nil⟩
  · exact ⟨Quiver.Hom.toPath (⟨h⟩ : j ⟶ i)⟩

private lemma addWeight_finFour_const_one {u v : Fin 4} {c1 : Arc (Fin 4) → ℝ}
    (hc1 : ∀ a, c1 a = 1) (p : Quiver.Path u v) : p.addWeight (arcWeight c1) = (p.length : ℝ) := by
  induction p with | nil => simp | cons _ e ih => simp [ih, hc1 ⟨_, _, e⟩]

private lemma finFourComplete_fastestPath_ne {c1 c2 : Arc (Fin 4) → ℝ}
    (hc1_one : ∀ a, c1 a = 1) (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected (Fin 4))
    {i j : Fin 4} (hne : j ≠ i) :
    fastestPath c1 c2 hc1 hsc i j = Quiver.Hom.toPath (⟨hne⟩ : j ⟶ i) := by
  let p := fastestPath c1 c2 hc1 hsc i j
  have hle : p.addWeight (arcWeight c1) ≤
      (Quiver.Hom.toPath (⟨hne⟩ : j ⟶ i)).addWeight (arcWeight c1) :=
    fastestPath_time_le hc1 hsc (Quiver.Hom.toPath (⟨hne⟩ : j ⟶ i))
  rw [addWeight_finFour_const_one hc1_one p,
    addWeight_finFour_const_one hc1_one (Quiver.Hom.toPath (⟨hne⟩ : j ⟶ i)),
    Quiver.Path.length_toPath] at hle
  have hlen_le : p.length ≤ 1 := by exact_mod_cast hle
  have hlen_ne : p.length ≠ 0 := fun hp0 ↦ hne (Quiver.Path.eq_of_length_zero p hp0)
  have hp1 : p.length = 1 := by omega
  obtain ⟨c, f, q, hq0, hp_eq⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ p hp1
  obtain rfl : c = i := Quiver.Path.eq_of_length_zero q hq0
  obtain rfl : q = Quiver.Path.nil := Quiver.Path.eq_nil_of_length_zero q hq0
  obtain rfl : f = ⟨hne⟩ := by cases f; rfl
  simpa [p, Quiver.Path.comp_nil] using hp_eq

private lemma evalMedians_finFour_budget_zero_pair {ω : Fin 4 → ℝ} {u c1 c2 : Arc (Fin 4) → ℝ}
    (hc1_one : ∀ a, c1 a = 1) (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected (Fin 4))
    (hu : ∀ a, 0 ≤ u a) (a b : Fin 4) :
    let C1 := fastestTime c1 c2 hc1 hsc; let C2 := fastestCost c1 c2 hc1 hsc
    let FP := fastestArcs c1 c2 hc1 hsc
    evalMedians ω 0 u C1 C2 FP {a, b} =
      ∑ i : Fin 4, if i = a ∨ i = b then 0 else ω i * min (C2 i a) (C2 i b) := by
  intro C1 C2 FP
  have hr_sum : ∑ e : Arc (Fin 4),
      relaxEdges (Fin 4) 0 u (edgeUpgradeWeight ω C1 C2 FP {a, b}) e = 0 := by
    rw [relaxEdges_sum_eq_min hu le_rfl]; exact min_eq_left (Finset.sum_nonneg fun e _ ↦ hu e)
  have hr0 : ∀ e, relaxEdges (Fin 4) 0 u (edgeUpgradeWeight ω C1 C2 FP {a, b}) e = 0 :=
    fun e ↦ (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      relaxEdges_nonneg hu le_rfl _ x).mp hr_sum e (Finset.mem_univ e)
  rw [evalMedians_eq_sub_relaxEdges ω 0 u C1 C2 FP (by simp)]
  simp only [hr0, mul_zero, Finset.sum_const_zero, sub_zero, baseServCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hC1_self : C1 i i = 0 := fastestTime_self hc1 hsc i
  have hC2_self : C2 i i = 0 := fastestCost_self hc1 hsc i
  have hC1_ne : ∀ {x y : Fin 4}, x ≠ y → C1 x y = 1 := fun hxy ↦ by
    dsimp only [C1]; rw [fastestTime_def, finFourComplete_fastestPath_ne hc1_one hc1 hsc hxy.symm,
      addWeight_finFour_const_one hc1_one]; simp
  split_ifs with hi
  · have hserv : serveMedian C1 C2 {a, b} i = i :=
      serveMedian_eq_of_unique_time_min C1 C2 (by rcases hi with rfl | rfl <;> simp)
        fun s _ hsi ↦ by rw [hC1_self, hC1_ne hsi.symm]; exact zero_lt_one
    rw [hserv, hC2_self, mul_zero]
  · push Not at hi
    let m := serveMedian C1 C2 {a, b} i
    have hm_mem : m ∈ ({a, b} : Finset (Fin 4)) := serveMedian_mem (by simp) i
    have htime : C1 i a = C1 i m ∧ C1 i b = C1 i m := by
      rcases Finset.mem_insert.mp hm_mem with hma | hmb
      · rw [hma]; exact ⟨rfl, (hC1_ne hi.2).trans (hC1_ne hi.1).symm⟩
      · rw [Finset.mem_singleton.mp hmb]; exact ⟨(hC1_ne hi.1).trans (hC1_ne hi.2).symm, rfl⟩
    have hca : C2 i m ≤ C2 i a := serveMedian_cost_le (by simp) i (by simp) htime.1
    have hcb : C2 i m ≤ C2 i b := serveMedian_cost_le (by simp) i (by simp) htime.2
    have hmin : C2 i m = min (C2 i a) (C2 i b) := by
      rcases Finset.mem_insert.mp hm_mem with hma | hmb
      · rw [← hma]; exact (min_eq_left (hma ▸ hcb)).symm
      · have hmb' := Finset.mem_singleton.mp hmb
        rw [← hmb']; exact (min_eq_right (hmb' ▸ hca)).symm
    rw [show C2 i (serveMedian C1 C2 {a, b} i) = C2 i m from rfl, hmin]

/-- **Concrete `ipmuSSG` two-tree witness on the strongly connected `Fin 4` complete quiver**:
with `c1 = 1`, `c2` favoring the directed cycle edges `0 → 1`, `2 → 3` (`2`) and `1 → 2`, `3 → 0`
(`3`) over chords (`10`), `ω = 1`, `B = 0`, `u = c2`, and `p = 2`: `ipmuSSG` has `localOptCount = 2`
(`{0, 2}` global minimum `4` and `{1, 3}` strict local minimum `6`), `4` arcs, and `2` disjoint
connected trees. -/
theorem ipmuSSG_fin4_two_opt_witness :
    ∃ (c1 c2 u : Arc (Fin 4) → ℝ) (ω : Fin 4 → ℝ)
      (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected (Fin 4)),
      let C1 := fastestTime c1 c2 hc1 hsc
      let C2 := fastestCost c1 c2 hc1 hsc
      let FP := fastestArcs c1 c2 hc1 hsc
      let G := ipmuSSG (Fin 4) ω 0 u C1 C2 FP 2
      (∀ a, 0 < c1 a) ∧ (∀ a, 0 < c2 a) ∧ (∀ i, ω i = 1) ∧ (∀ a, u a = c2 a) ∧
      localOptCount (Fin 4) (evalMedians ω 0 u C1 C2 FP) 2 = 2 ∧ G.arcCount = 4 ∧
      Nat.card G.WCC = 2 ∧ evalMedians ω 0 u C1 C2 FP ({0, 2} : Finset (Fin 4)) = 4 ∧
      evalMedians ω 0 u C1 C2 FP ({1, 3} : Finset (Fin 4)) = 6 ∧
      IsSwapLocalMinimum (evalMedians ω 0 u C1 C2 FP) 2 ({0, 2} : Finset (Fin 4)) ∧
      IsSwapLocalMinimum (evalMedians ω 0 u C1 C2 FP) 2 ({1, 3} : Finset (Fin 4)) ∧
      G.toWCC ⟨{0, 2}, by decide⟩ ≠ G.toWCC ⟨{1, 3}, by decide⟩ := by
  let c1 : Arc (Fin 4) → ℝ := fun _ ↦ 1
  let c2 : Arc (Fin 4) → ℝ := fun a ↦
    if a.2.1 = a.1 + 1 then (if a.1 = 0 ∨ a.1 = 2 then 2 else 3) else 10
  let u : Arc (Fin 4) → ℝ := c2; let ω : Fin 4 → ℝ := fun _ ↦ 1
  have hc1 : ∀ a, 0 ≤ c1 a := fun _ ↦ zero_le_one
  have hc2_pos : ∀ a, 0 < c2 a := fun a ↦ by dsimp [c2]; split_ifs <;> norm_num
  have hu_nonneg : ∀ a, 0 ≤ u a := fun a ↦ (hc2_pos a).le
  let hsc : IsStronglyConnected (Fin 4) := finFourCompleteStronglyConnected
  let C1 := fastestTime c1 c2 hc1 hsc; let C2 := fastestCost c1 c2 hc1 hsc
  let FP := fastestArcs c1 c2 hc1 hsc; let f := evalMedians ω 0 u C1 C2 FP
  have hC2_ne : ∀ {i j : Fin 4} (hij : i ≠ j),
      fastestCost (fun _ ↦ 1) c2 hc1 hsc i j = c2 ⟨j, i, ⟨hij.symm⟩⟩ := fun hij ↦ by
    rw [fastestCost_def, finFourComplete_fastestPath_ne (fun _ ↦ rfl) hc1 hsc hij.symm]
    simp [Quiver.Hom.toPath]
  have hf_pair : ∀ a b : Fin 4, f {a, b} = ∑ i : Fin 4,
      if i = a ∨ i = b then 0 else
        min (if i = a + 1 then (if a = 0 ∨ a = 2 then 2 else 3) else 10)
          (if i = b + 1 then (if b = 0 ∨ b = 2 then 2 else 3) else 10) := fun a b ↦ by
    have h0 := evalMedians_finFour_budget_zero_pair (ω := ω) (u := u) (c2 := c2)
      (fun _ ↦ rfl) hc1 hsc hu_nonneg a b
    rw [show f = evalMedians ω 0 u C1 C2 FP from rfl, h0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = a ∨ i = b
    · simp [hi]
    · push Not at hi; simp [hi, ω, hC2_ne hi.1, hC2_ne hi.2, c2]
  obtain ⟨hf02, hf13, hf01, hf03, hf12, hf23⟩ :
      f {0, 2} = 4 ∧ f {1, 3} = 6 ∧ f {0, 1} = 13 ∧
      f {0, 3} = 12 ∧ f {1, 2} = 12 ∧ f {2, 3} = 13 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hf_pair, Fin.sum_univ_four]; norm_num
  obtain ⟨hcount, harc, hwcc, hloc02, hloc13, hwcc_ne⟩ :=
    fin4_two_opt_summary (f := f) ⟨{0, 2}, by decide⟩ ⟨{1, 3}, by decide⟩ rfl rfl
      (by rw [hf02, hf13]; norm_num) (by rw [hf13, hf01]; norm_num)
      (by rw [hf13, hf03]; norm_num) (by rw [hf13, hf12]; norm_num) (by rw [hf13, hf23]; norm_num)
  exact ⟨c1, c2, u, ω, hc1, hsc, fun _ ↦ zero_lt_one, hc2_pos, fun _ ↦ rfl, fun _ ↦ rfl,
    hcount, harc, hwcc, hf02, hf13, hloc02, hloc13, hwcc_ne⟩

end Witnesses

end Papers.arxiv_2602_16170
