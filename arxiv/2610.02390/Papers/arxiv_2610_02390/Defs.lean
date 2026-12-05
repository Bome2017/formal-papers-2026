module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Gutin, Yiming Hao, "Note on
   near-spanning balanced antidirected trees missing from regular tournaments",
   arXiv:2610.02390, https://arxiv.org/abs/2610.02390. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.RootedForest
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Combinatorics.Digraph.Connectivity

/-!
# Foundational Degree Invariants, Balanced Antidirected Trees, and Optimality Bounds

This module formalizes under standard Lean axioms the foundational definitions, degree
invariants, tree classes, uniform sublinear-degree embedding assertions, and extremal degree/order
bounds from Gutin and Hao (`arXiv:2610.02390`):

1. **Maximum underlying degree (`maxUnderlyingDegree`)**: maximum degree $\Delta(D)$ of the
   inclusive underlying simple graph of a finite digraph, bridged on oriented graphs to vertex
   total degrees $d^+(v) + d^-(v)$, with copy monotonicity and isomorphism invariance.
2. **Minimum pseudo-semidegree (`posDegreeSet`, `minPseudoSemidegree`)**: the minimum
   $\bar\delta^0(D)$ of all positive outdegrees and positive indegrees of $D$ (defaulting to $0$
   when $D$ has no arcs via `sInf ∅ = 0`), together with positivity/vanishing criteria, comparison
   $\delta^0(D) \le \bar\delta^0(D)$, equality when $\delta^0(D) > 0$, evaluation on $d$-regular
   digraphs, reversal symmetry, and isomorphism invariance.
3. **Antidirected trees, balanced antidirected trees, and caterpillars**: finite source/sink
   vertex sets (`sourceFinset`, `sinkFinset`), `IsAntidirectedTree`, `IsBalancedAntidirectedTree`,
   and `IsBalancedAntidirectedCaterpillar`, with two-arc path exclusion, source/sink partition
   laws, parity and order bounds, and reversal/isomorphism invariance.
4. **Tournament optimality and density bounds**: the tournament semidegree ceiling
   $2\delta^0(D) \le |V| - 1$, the sharp near-spanning target-order bound $|V(T)| \le |V(D)| - 1$
   whenever $|E(T)| / 2 < \delta^0(D)$, and failure of the Stein--Trujillo-Negrete arc-density
   condition $|E(D)| > (k - 1)|V|$ for $k = |V| - 2$ and $|V| > 5$.
5. **Uniform sublinear-degree assertions (`UniformSemidegreeAssertion`,
   `UniformPseudoSemidegreeAssertion`)**: canonical `Fin`-indexed and universe-polymorphic
   `Fintype` formulations, plus the implication from the pseudo-semidegree assertion to the
   semidegree assertion.
6. **Leaf extension and regular-tournament semidegree lower bound**: single-leaf extension of any
   finite oriented tree on at least $2$ vertices preserving maximum degree $\le \max(d, 2)$, and
   the bound $\delta^0(D) = (n - 1)/2 \ge (3/8 + 1/16)n$ for regular tournaments of order $n \ge 9$.
7. **Concrete benchmark checks**: explicit evaluations and separation witnesses on `Fin 2` and
   `Fin 3`.

## Main declarations

- `Papers.arxiv_2610_02390.maxUnderlyingDegree`,
  `Papers.arxiv_2610_02390.degree_toSimpleGraphInclusive_eq_totalDegree`,
  `Papers.arxiv_2610_02390.maxUnderlyingDegree_le_iff_of_isOriented`
- `Papers.arxiv_2610_02390.posDegreeSet`, `Papers.arxiv_2610_02390.minPseudoSemidegree`,
  `Papers.arxiv_2610_02390.minSemidegree_le_minPseudoSemidegree`,
  `Papers.arxiv_2610_02390.minPseudoSemidegree_eq_of_isRegularOfDegree`
- `Papers.arxiv_2610_02390.sourceFinset`, `Papers.arxiv_2610_02390.sinkFinset`,
  `Papers.arxiv_2610_02390.IsAntidirectedTree`,
  `Papers.arxiv_2610_02390.IsBalancedAntidirectedTree`,
  `Papers.arxiv_2610_02390.IsBalancedAntidirectedCaterpillar`
- `Papers.arxiv_2610_02390.two_mul_minSemidegree_le_card_sub_one_of_isTournament`,
  `Papers.arxiv_2610_02390.target_order_le_pred_of_lt_minSemidegree`,
  `Papers.arxiv_2610_02390.tournament_arcCount_lt_steinTrujillo_bound`
- `Papers.arxiv_2610_02390.UniformSemidegreeAssertion`,
  `Papers.arxiv_2610_02390.UniformPseudoSemidegreeAssertion`,
  `Papers.arxiv_2610_02390.uniformPseudoSemidegreeAssertion_imp_uniformSemidegreeAssertion`
- `Papers.arxiv_2610_02390.exists_leaf_extension_of_isOrientedTree`,
  `Papers.arxiv_2610_02390.regular_tournament_semidegree_ge_seven_sixteenths`

## Source correspondence

- `balanced_antidirected_REV3a.tex`:
  - `\label{sec:introduction}` (lines 53--63, 178--179): oriented graphs, antidirected and balanced
    antidirected trees, caterpillars, $\Delta(T)$, $\delta^0(D)$, $\bar\delta^0(D)$, and copy
    containment (`maxUnderlyingDegree`, `minPseudoSemidegree`, `IsAntidirectedTree`,
    `IsBalancedAntidirectedTree`, `IsBalancedAntidirectedCaterpillar`).
  - `\label{sec:introduction}` (lines 85--95): uniform sublinear-degree semidegree and
    pseudo-semidegree assertions (`UniformSemidegreeAssertion`,
    `UniformPseudoSemidegreeAssertion`,
    `uniformPseudoSemidegreeAssertion_imp_uniformSemidegreeAssertion`).
  - `\label{sec:introduction}` (lines 121--125, 200--207): optimality of target order $n - 1$ and
    inapplicability of the Stein--Trujillo-Negrete density condition
    (`two_mul_minSemidegree_le_card_sub_one_of_isTournament`,
    `target_order_le_pred_of_lt_minSemidegree`, `tournament_arcCount_lt_steinTrujillo_bound`).
  - `\label{sec:proof}` (lines 394--401): leaf extension to spanning trees of maximum degree at
    most $\max\{d, 2\}$ and the $(3/8 + 1/16)n$ semidegree lower bound on regular tournaments of
    order $n \ge 9$ (`exists_leaf_extension_of_isOrientedTree`,
    `regular_tournament_semidegree_ge_seven_sixteenths`).

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Finset Function

namespace Papers.arxiv_2610_02390

/-! ### 1. Maximum Underlying Degree -/

section MaxUnderlyingDegree

private def isoToSimpleGraphInclusive {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (φ : D₁.Iso D₂) : D₁.toSimpleGraphInclusive ≃g D₂.toSimpleGraphInclusive where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v
    simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, φ.injective.ne_iff,
      φ.map_rel_iff]

/-- The maximum degree $\Delta(D)$ of the inclusive underlying simple graph of a finite digraph
`D`. -/
noncomputable def maxUnderlyingDegree {V : Type*} [Fintype V] (D : Digraph V) : ℕ := by
  classical exact D.toSimpleGraphInclusive.maxDegree

/-- Evaluation of `maxUnderlyingDegree` when `D.toSimpleGraphInclusive.Adj` has a decidable
instance. -/
theorem maxUnderlyingDegree_def {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.toSimpleGraphInclusive.Adj] :
    maxUnderlyingDegree D = D.toSimpleGraphInclusive.maxDegree := by
  rw [maxUnderlyingDegree]
  congr

/-- The empty digraph `⊥` has maximum underlying degree `0`. -/
@[simp, grind =] theorem maxUnderlyingDegree_bot {V : Type*} [Fintype V] :
    maxUnderlyingDegree (⊥ : Digraph V) = 0 := by
  classical
  have hEq : ∀ (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
      G₁ = G₂ → G₁.maxDegree = G₂.maxDegree := by
    rintro G₁ G₂ _ _ rfl; congr
  rw [maxUnderlyingDegree_def, hEq _ ⊥ (by
    ext u v; simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj])]
  exact SimpleGraph.maxDegree_bot_eq_zero

/-- On a subsingleton vertex type, every digraph has maximum underlying degree `0`. -/
theorem maxUnderlyingDegree_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (D : Digraph V) : maxUnderlyingDegree D = 0 := by
  classical
  rw [maxUnderlyingDegree_def]
  exact D.toSimpleGraphInclusive.maxDegree_of_subsingleton

/-- Arc reversal preserves `maxUnderlyingDegree`. -/
@[simp] theorem maxUnderlyingDegree_reverse {V : Type*} [Fintype V] (D : Digraph V) :
    maxUnderlyingDegree D.reverse = maxUnderlyingDegree D := by
  classical
  have hEq : ∀ (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
      G₁ = G₂ → G₁.maxDegree = G₂.maxDegree := by
    rintro G₁ G₂ _ _ rfl; congr
  rw [maxUnderlyingDegree_def, maxUnderlyingDegree_def]
  exact hEq _ _ D.toSimpleGraphInclusive_reverse

/-- In an oriented finite digraph `D`, the cardinality of the open neighborhood of `v` in
`D.toSimpleGraphInclusive` equals `D.totalDegree v`. -/
theorem ncard_neighborSet_toSimpleGraphInclusive_eq_totalDegree {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsOriented) (v : V) :
    (D.toSimpleGraphInclusive.neighborSet v).ncard = D.totalDegree v := by
  classical
  have hor : D.IsOrientationOf D.toSimpleGraphInclusive :=
    Digraph.isOrientationOf_iff.mpr ⟨hD, rfl⟩
  rw [D.toSimpleGraphInclusive.ncard_neighborSet v, ← hor.outDegree_add_inDegree v,
    Digraph.totalDegree_def]

/-- In an oriented finite digraph `D`, the simple-graph degree of `v` in `D.toSimpleGraphInclusive`
equals `D.totalDegree v`. -/
theorem degree_toSimpleGraphInclusive_eq_totalDegree {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsOriented) (v : V)
    [Fintype (D.toSimpleGraphInclusive.neighborSet v)] :
    D.toSimpleGraphInclusive.degree v = D.totalDegree v := by
  rw [← D.toSimpleGraphInclusive.ncard_neighborSet v,
    ncard_neighborSet_toSimpleGraphInclusive_eq_totalDegree hD v]

/-- In an oriented finite digraph `D`, every vertex has total degree at most
`maxUnderlyingDegree D`. -/
theorem le_maxUnderlyingDegree_of_isOriented {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) (v : V) : D.totalDegree v ≤ maxUnderlyingDegree D := by
  classical
  rw [maxUnderlyingDegree_def, ← degree_toSimpleGraphInclusive_eq_totalDegree hD v]
  exact D.toSimpleGraphInclusive.degree_le_maxDegree v

/-- For an oriented finite digraph `D`, `maxUnderlyingDegree D ≤ k` holds if and only if every
vertex has total degree at most `k`. -/
theorem maxUnderlyingDegree_le_iff_of_isOriented {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {k : ℕ} :
    maxUnderlyingDegree D ≤ k ↔ ∀ v : V, D.totalDegree v ≤ k := by
  classical
  refine ⟨fun h v ↦ (le_maxUnderlyingDegree_of_isOriented hD v).trans h, fun h ↦ ?_⟩
  rw [maxUnderlyingDegree_def]
  exact D.toSimpleGraphInclusive.maxDegree_le_of_forall_degree_le k fun v ↦ by
    rw [degree_toSimpleGraphInclusive_eq_totalDegree hD v]
    exact h v

/-- On a nonempty finite vertex type, an oriented digraph `D` possesses a vertex whose total degree
attains `maxUnderlyingDegree D`. -/
theorem exists_totalDegree_eq_maxUnderlyingDegree_of_isOriented {V : Type*} [Fintype V]
    [Nonempty V] {D : Digraph V} (hD : D.IsOriented) :
    ∃ v : V, D.totalDegree v = maxUnderlyingDegree D := by
  classical
  obtain ⟨v, hv⟩ := D.toSimpleGraphInclusive.exists_maximal_degree_vertex
  exact ⟨v, by rw [maxUnderlyingDegree_def, hv, degree_toSimpleGraphInclusive_eq_totalDegree hD v]⟩

/-- Any digraph copy `f : D₁.Copy D₂` satisfies
`maxUnderlyingDegree D₁ ≤ maxUnderlyingDegree D₂`. -/
theorem maxUnderlyingDegree_mono_of_copy {V W : Type*} [Fintype V] [Fintype W]
    {D₁ : Digraph V} {D₂ : Digraph W} (f : D₁.Copy D₂) :
    maxUnderlyingDegree D₁ ≤ maxUnderlyingDegree D₂ := by
  classical
  rw [maxUnderlyingDegree_def, maxUnderlyingDegree_def]
  exact f.toSimpleGraphInclusive.maxDegree_mono

/-- Digraph isomorphisms preserve `maxUnderlyingDegree`. -/
theorem maxUnderlyingDegree_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂) :
    maxUnderlyingDegree D₁ = maxUnderlyingDegree D₂ :=
  le_antisymm (maxUnderlyingDegree_mono_of_copy (Digraph.Copy.ofIso φ))
    (maxUnderlyingDegree_mono_of_copy (Digraph.Copy.ofIso φ.symm))

end MaxUnderlyingDegree

/-! ### 2. Minimum Pseudo-Semidegree -/

section MinPseudoSemidegree

/-- The set of all positive outdegrees and positive indegrees of a finite digraph `D`. -/
def posDegreeSet {V : Type*} [Fintype V] (D : Digraph V) : Set ℕ :=
  {d : ℕ | 0 < d ∧ ∃ v : V, D.outDegree v = d ∨ D.inDegree v = d}

/-- Definitional unfolding of `posDegreeSet`. -/
theorem posDegreeSet_def {V : Type*} [Fintype V] (D : Digraph V) :
    posDegreeSet D = {d : ℕ | 0 < d ∧ ∃ v : V, D.outDegree v = d ∨ D.inDegree v = d} := rfl

/-- Membership characterization for `posDegreeSet`. -/
@[simp, grind =] theorem mem_posDegreeSet_iff {V : Type*} [Fintype V] {D : Digraph V} {d : ℕ} :
    d ∈ posDegreeSet D ↔ 0 < d ∧ ∃ v : V, D.outDegree v = d ∨ D.inDegree v = d := .rfl

/-- The empty digraph `⊥` has empty `posDegreeSet`. -/
@[simp] theorem posDegreeSet_bot {V : Type*} [Fintype V] :
    posDegreeSet (⊥ : Digraph V) = ∅ := by
  ext d
  simp only [mem_posDegreeSet_iff, Digraph.outDegree_bot, Digraph.inDegree_bot, or_self,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨hd, _, rfl⟩
  omega

/-- Arc reversal preserves `posDegreeSet`. -/
@[simp] theorem posDegreeSet_reverse {V : Type*} [Fintype V] (D : Digraph V) :
    posDegreeSet D.reverse = posDegreeSet D := by
  ext d
  simp [mem_posDegreeSet_iff, or_comm]

/-- `posDegreeSet D` is nonempty if and only if `D` contains at least one directed arc. -/
theorem posDegreeSet_nonempty_iff {V : Type*} [Fintype V] {D : Digraph V} :
    (posDegreeSet D).Nonempty ↔ ∃ u v : V, D.Adj u v := by
  refine ⟨fun ⟨d, hd, v, hdeg⟩ ↦ ?_, fun ⟨u, v, huv⟩ ↦ ?_⟩
  · rcases hdeg with rfl | rfl
    · obtain ⟨w, hvw⟩ := Digraph.outDegree_pos_iff.mp hd
      exact ⟨v, w, hvw⟩
    · obtain ⟨u, huv⟩ := Digraph.inDegree_pos_iff.mp hd
      exact ⟨u, v, huv⟩
  · exact ⟨D.outDegree u, Digraph.outDegree_pos_iff.mpr ⟨v, huv⟩, u, .inl rfl⟩

/-- `posDegreeSet D` is nonempty if and only if `0 < D.arcCount`. -/
theorem posDegreeSet_nonempty_iff_arcCount_pos {V : Type*} [Fintype V] {D : Digraph V} :
    (posDegreeSet D).Nonempty ↔ 0 < D.arcCount :=
  posDegreeSet_nonempty_iff.trans Digraph.arcCount_pos_iff.symm

/-- The minimum pseudo-semidegree $\bar\delta^0(D)$ of a finite digraph `D`: the minimum of its
positive outdegrees and positive indegrees, equal to `0` when `D` has no arcs. -/
noncomputable def minPseudoSemidegree {V : Type*} [Fintype V] (D : Digraph V) : ℕ :=
  sInf (posDegreeSet D)

/-- Definitional unfolding of `minPseudoSemidegree`. -/
theorem minPseudoSemidegree_def {V : Type*} [Fintype V] (D : Digraph V) :
    minPseudoSemidegree D = sInf (posDegreeSet D) := rfl

/-- The empty digraph `⊥` has minimum pseudo-semidegree `0`. -/
@[simp, grind =] theorem minPseudoSemidegree_bot {V : Type*} [Fintype V] :
    minPseudoSemidegree (⊥ : Digraph V) = 0 := by
  rw [minPseudoSemidegree_def, posDegreeSet_bot, Nat.sInf_empty]

/-- `0 < minPseudoSemidegree D` holds if and only if `D` has at least one directed arc. -/
theorem minPseudoSemidegree_pos_iff {V : Type*} [Fintype V] {D : Digraph V} :
    0 < minPseudoSemidegree D ↔ ∃ u v : V, D.Adj u v := by
  rw [minPseudoSemidegree_def, ← posDegreeSet_nonempty_iff]
  refine ⟨fun hpos ↦ ?_, fun hne ↦ (mem_posDegreeSet_iff.mp (Nat.sInf_mem hne)).1⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty.mp hemp, Nat.sInf_empty] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- `0 < minPseudoSemidegree D` holds if and only if `0 < D.arcCount`. -/
theorem minPseudoSemidegree_pos_iff_arcCount_pos {V : Type*} [Fintype V] {D : Digraph V} :
    0 < minPseudoSemidegree D ↔ 0 < D.arcCount :=
  minPseudoSemidegree_pos_iff.trans Digraph.arcCount_pos_iff.symm

/-- `minPseudoSemidegree D = 0` holds if and only if `D.arcCount = 0`. -/
theorem minPseudoSemidegree_eq_zero_iff {V : Type*} [Fintype V] {D : Digraph V} :
    minPseudoSemidegree D = 0 ↔ D.arcCount = 0 := by
  have h := minPseudoSemidegree_pos_iff_arcCount_pos (D := D)
  omega

/-- `minPseudoSemidegree D = 0` holds if and only if `D` has no arcs. -/
theorem minPseudoSemidegree_eq_zero_iff_forall_not_adj {V : Type*} [Fintype V] {D : Digraph V} :
    minPseudoSemidegree D = 0 ↔ ∀ u v : V, ¬ D.Adj u v := by
  refine ⟨fun h0 u v huv ↦ ?_, fun hall ↦ ?_⟩
  · have hpos : 0 < minPseudoSemidegree D := minPseudoSemidegree_pos_iff.mpr ⟨u, v, huv⟩
    omega
  · by_contra hne
    obtain ⟨u, v, huv⟩ := minPseudoSemidegree_pos_iff.mp (Nat.pos_of_ne_zero hne)
    exact hall u v huv

/-- Every positive outdegree in `D` is at least `minPseudoSemidegree D`. -/
theorem minPseudoSemidegree_le_outDegree_of_pos {V : Type*} [Fintype V] {D : Digraph V} {v : V}
    (h : 0 < D.outDegree v) : minPseudoSemidegree D ≤ D.outDegree v := by
  rw [minPseudoSemidegree_def]
  exact Nat.sInf_le (mem_posDegreeSet_iff.mpr ⟨h, v, .inl rfl⟩)

/-- Every positive indegree in `D` is at least `minPseudoSemidegree D`. -/
theorem minPseudoSemidegree_le_inDegree_of_pos {V : Type*} [Fintype V] {D : Digraph V} {v : V}
    (h : 0 < D.inDegree v) : minPseudoSemidegree D ≤ D.inDegree v := by
  rw [minPseudoSemidegree_def]
  exact Nat.sInf_le (mem_posDegreeSet_iff.mpr ⟨h, v, .inr rfl⟩)

/-- For a finite digraph `D` with `0 < D.arcCount`, `k ≤ minPseudoSemidegree D` holds if and only
if every positive outdegree and every positive indegree of `D` is at least `k`. -/
theorem le_minPseudoSemidegree_iff {V : Type*} [Fintype V] {D : Digraph V}
    (harc : 0 < D.arcCount) {k : ℕ} :
    k ≤ minPseudoSemidegree D ↔
      ∀ v : V, (0 < D.outDegree v → k ≤ D.outDegree v) ∧
        (0 < D.inDegree v → k ≤ D.inDegree v) := by
  rw [minPseudoSemidegree_def,
    le_csInf_iff (OrderBot.bddBelow _) (posDegreeSet_nonempty_iff_arcCount_pos.mpr harc)]
  refine ⟨fun h v ↦ ⟨fun hp ↦ h _ (mem_posDegreeSet_iff.mpr ⟨hp, v, .inl rfl⟩),
    fun hp ↦ h _ (mem_posDegreeSet_iff.mpr ⟨hp, v, .inr rfl⟩)⟩, fun h d hd ↦ ?_⟩
  rcases mem_posDegreeSet_iff.mp hd with ⟨hd0, v, rfl | rfl⟩
  · exact (h v).1 hd0
  · exact (h v).2 hd0

private lemma nonempty_of_minSemidegree_pos {V : Type*} [Fintype V] {D : Digraph V}
    (hpos : 0 < D.minSemidegree) : Nonempty V := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hout0 : D.minOutDegree = 0 := by
    rw [Digraph.minOutDegree_def, Set.range_eq_empty_iff.mpr hemp, Nat.sInf_empty]
  rw [Digraph.minSemidegree_def, hout0] at hpos
  exact Nat.not_lt_zero _ (lt_of_lt_of_le hpos (min_le_left _ _))

/-- For every finite digraph `D`, `D.minSemidegree ≤ minPseudoSemidegree D`. -/
theorem minSemidegree_le_minPseudoSemidegree {V : Type*} [Fintype V] (D : Digraph V) :
    D.minSemidegree ≤ minPseudoSemidegree D := by
  rcases Nat.eq_zero_or_pos D.minSemidegree with h0 | hpos
  · omega
  · obtain ⟨v₀⟩ := nonempty_of_minSemidegree_pos hpos
    have hv₀ : 0 < D.outDegree v₀ := lt_of_lt_of_le hpos (D.minSemidegree_le_outDegree v₀)
    obtain ⟨w₀, hvw₀⟩ := Digraph.outDegree_pos_iff.mp hv₀
    have harc : 0 < D.arcCount := Digraph.arcCount_pos_iff.mpr ⟨v₀, w₀, hvw₀⟩
    rw [le_minPseudoSemidegree_iff harc]
    exact fun v ↦ ⟨fun _ ↦ D.minSemidegree_le_outDegree v, fun _ ↦ D.minSemidegree_le_inDegree v⟩

/-- Whenever `0 < D.minSemidegree`, `minPseudoSemidegree D` equals `D.minSemidegree`. -/
theorem minPseudoSemidegree_eq_minSemidegree_of_pos {V : Type*} [Fintype V] {D : Digraph V}
    (hpos : 0 < D.minSemidegree) : minPseudoSemidegree D = D.minSemidegree := by
  refine le_antisymm ?_ (minSemidegree_le_minPseudoSemidegree D)
  have : Nonempty V := nonempty_of_minSemidegree_pos hpos
  rw [Digraph.minSemidegree_def] at hpos ⊢
  rcases min_choice D.minOutDegree D.minInDegree with hmin | hmin
  · obtain ⟨v, hv⟩ := Nat.sInf_mem (Set.range_nonempty D.outDegree)
    rw [hmin] at hpos ⊢
    rw [Digraph.minOutDegree_def, ← hv] at hpos ⊢
    exact minPseudoSemidegree_le_outDegree_of_pos hpos
  · obtain ⟨v, hv⟩ := Nat.sInf_mem (Set.range_nonempty D.inDegree)
    rw [hmin] at hpos ⊢
    rw [Digraph.minInDegree_def, ← hv] at hpos ⊢
    exact minPseudoSemidegree_le_inDegree_of_pos hpos

/-- On a nonempty finite vertex type, a `d`-regular digraph has minimum semidegree `d`. -/
theorem minSemidegree_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V}
    {d : ℕ} (hreg : D.IsRegularOfDegree d) : D.minSemidegree = d := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine le_antisymm ?_ (Digraph.le_minSemidegree_iff.mpr fun v ↦
    ⟨(hreg.outDegree_eq v).ge, (hreg.inDegree_eq v).ge⟩)
  exact (D.minSemidegree_le_outDegree v₀).trans_eq (hreg.outDegree_eq v₀)

/-- On a nonempty finite vertex type, a `d`-regular digraph with `0 < d` has minimum
pseudo-semidegree `d`. -/
theorem minPseudoSemidegree_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} {d : ℕ} (hd : 0 < d) (hreg : D.IsRegularOfDegree d) :
    minPseudoSemidegree D = d := by
  have hsemi : D.minSemidegree = d := minSemidegree_eq_of_isRegularOfDegree hreg
  rw [minPseudoSemidegree_eq_minSemidegree_of_pos (hsemi.symm ▸ hd), hsemi]

/-- Arc reversal preserves `minPseudoSemidegree`. -/
@[simp] theorem minPseudoSemidegree_reverse {V : Type*} [Fintype V] (D : Digraph V) :
    minPseudoSemidegree D.reverse = minPseudoSemidegree D := by
  rw [minPseudoSemidegree_def, minPseudoSemidegree_def, posDegreeSet_reverse]

/-- Digraph isomorphisms preserve `posDegreeSet`. -/
theorem posDegreeSet_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {D₁ : Digraph V}
    {D₂ : Digraph W} (φ : D₁.Iso D₂) : posDegreeSet D₁ = posDegreeSet D₂ := by
  let ψ : D₂.Iso D₁ := φ.symm
  ext d
  simp only [mem_posDegreeSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨v, hv⟩ ↦ ⟨φ v, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨ψ w, ?_⟩⟩
  · rwa [φ.outDegree_eq v, φ.inDegree_eq v]
  · rwa [ψ.outDegree_eq w, ψ.inDegree_eq w]

/-- Digraph isomorphisms preserve `minPseudoSemidegree`. -/
theorem minPseudoSemidegree_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {D₁ : Digraph V}
    {D₂ : Digraph W} (φ : D₁.Iso D₂) : minPseudoSemidegree D₁ = minPseudoSemidegree D₂ := by
  rw [minPseudoSemidegree_def, minPseudoSemidegree_def, posDegreeSet_eq_of_iso φ]

/-- Digraph isomorphisms preserve `Digraph.minSemidegree`. -/
theorem minSemidegree_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {D₁ : Digraph V}
    {D₂ : Digraph W} (φ : D₁.Iso D₂) : D₁.minSemidegree = D₂.minSemidegree := by
  let ψ : D₂.Iso D₁ := φ.symm
  have hout : Set.range D₁.outDegree = Set.range D₂.outDegree := by
    ext d
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨φ v, (φ.outDegree_eq v).trans hv⟩,
      fun ⟨w, hw⟩ ↦ ⟨ψ w, (ψ.outDegree_eq w).trans hw⟩⟩
  have hin : Set.range D₁.inDegree = Set.range D₂.inDegree := by
    ext d
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨φ v, (φ.inDegree_eq v).trans hv⟩,
      fun ⟨w, hw⟩ ↦ ⟨ψ w, (ψ.inDegree_eq w).trans hw⟩⟩
  rw [Digraph.minSemidegree_def, Digraph.minSemidegree_def, Digraph.minOutDegree_def,
    Digraph.minOutDegree_def, Digraph.minInDegree_def, Digraph.minInDegree_def, hout, hin]

end MinPseudoSemidegree

/-! ### 3. Antidirected Trees, Balanced Antidirected Trees, and Caterpillars -/

section AntidirectedTrees

/-- The `Finset` of source vertices (vertices with no incoming arcs) of a finite digraph `D`. -/
noncomputable def sourceFinset {V : Type*} [Fintype V] (D : Digraph V) : Finset V :=
  @Finset.filter V D.IsSource (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `sourceFinset`. -/
theorem sourceFinset_def {V : Type*} [Fintype V] (D : Digraph V) :
    sourceFinset D = @Finset.filter V D.IsSource (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `sourceFinset`. -/
@[simp, grind =] theorem mem_sourceFinset_iff {V : Type*} [Fintype V] {D : Digraph V} {v : V} :
    v ∈ sourceFinset D ↔ D.IsSource v := by
  simp [sourceFinset_def]

/-- The `Finset` of sink vertices (vertices with no outgoing arcs) of a finite digraph `D`. -/
noncomputable def sinkFinset {V : Type*} [Fintype V] (D : Digraph V) : Finset V :=
  @Finset.filter V D.IsSink (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `sinkFinset`. -/
theorem sinkFinset_def {V : Type*} [Fintype V] (D : Digraph V) :
    sinkFinset D = @Finset.filter V D.IsSink (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `sinkFinset`. -/
@[simp, grind =] theorem mem_sinkFinset_iff {V : Type*} [Fintype V] {D : Digraph V} {v : V} :
    v ∈ sinkFinset D ↔ D.IsSink v := by
  simp [sinkFinset_def]

/-- Reversing all arcs swaps `sourceFinset` with `sinkFinset`. -/
@[simp] theorem sourceFinset_reverse {V : Type*} [Fintype V] (D : Digraph V) :
    sourceFinset D.reverse = sinkFinset D := by
  ext v
  simp [mem_sourceFinset_iff, mem_sinkFinset_iff]

/-- Reversing all arcs swaps `sinkFinset` with `sourceFinset`. -/
@[simp] theorem sinkFinset_reverse {V : Type*} [Fintype V] (D : Digraph V) :
    sinkFinset D.reverse = sourceFinset D := by
  ext v
  simp [mem_sourceFinset_iff, mem_sinkFinset_iff]

/-- Digraph isomorphisms preserve the cardinality of `sourceFinset`. -/
theorem card_sourceFinset_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {D₁ : Digraph V}
    {D₂ : Digraph W} (φ : D₁.Iso D₂) : #(sourceFinset D₁) = #(sourceFinset D₂) := by
  let ψ : D₂.Iso D₁ := φ.symm
  exact Finset.card_bij (fun v _ ↦ φ v)
    (fun v hv ↦ mem_sourceFinset_iff.mpr (φ.isSource_iff.mpr (mem_sourceFinset_iff.mp hv)))
    (fun _ _ _ _ h ↦ φ.injective h)
    (fun w hw ↦ ⟨ψ w, mem_sourceFinset_iff.mpr
      (ψ.isSource_iff.mpr (mem_sourceFinset_iff.mp hw)), φ.apply_symm_apply w⟩)

/-- Digraph isomorphisms preserve the cardinality of `sinkFinset`. -/
theorem card_sinkFinset_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {D₁ : Digraph V}
    {D₂ : Digraph W} (φ : D₁.Iso D₂) : #(sinkFinset D₁) = #(sinkFinset D₂) := by
  let ψ : D₂.Iso D₁ := φ.symm
  exact Finset.card_bij (fun v _ ↦ φ v)
    (fun v hv ↦ mem_sinkFinset_iff.mpr (φ.isSink_iff.mpr (mem_sinkFinset_iff.mp hv)))
    (fun _ _ _ _ h ↦ φ.injective h)
    (fun w hw ↦ ⟨ψ w, mem_sinkFinset_iff.mpr
      (ψ.isSink_iff.mpr (mem_sinkFinset_iff.mp hw)), φ.apply_symm_apply w⟩)

/-- Every vertex of `D` is a source or a sink if and only if `D` contains no two consecutive
directed arcs `u → v → w`. -/
theorem forall_isSource_or_isSink_iff_not_adj_and_adj {V : Type*} {D : Digraph V} :
    (∀ v : V, D.IsSource v ∨ D.IsSink v) ↔ ∀ u v w : V, ¬ (D.Adj u v ∧ D.Adj v w) := by
  refine ⟨fun h u v w ⟨huv, hvw⟩ ↦ ?_, fun h v ↦ ?_⟩
  · rcases h v with hsrc | hsink
    · exact Digraph.isSource_iff.mp hsrc u huv
    · exact Digraph.isSink_iff.mp hsink w hvw
  · by_cases hsrc : D.IsSource v
    · exact .inl hsrc
    · rw [Digraph.isSource_iff] at hsrc
      push Not at hsrc
      obtain ⟨u, huv⟩ := hsrc
      exact .inr (Digraph.isSink_iff.mpr fun w hvw ↦ h u v w ⟨huv, hvw⟩)

/-- Digraph isomorphisms preserve and reflect `Digraph.IsOrientedTree`. -/
theorem isOrientedTree_iff_of_iso {V W : Type*} {T₁ : Digraph V} {T₂ : Digraph W}
    (φ : T₁.Iso T₂) : T₁.IsOrientedTree ↔ T₂.IsOrientedTree := by
  rw [Digraph.isOrientedTree_iff, Digraph.isOrientedTree_iff]
  exact and_congr φ.isOriented_iff (isoToSimpleGraphInclusive φ).isTree_iff

/-- Arc reversal preserves and reflects `Digraph.IsOrientedTree`. -/
@[simp] theorem isOrientedTree_reverse_iff {V : Type*} {T : Digraph V} :
    T.reverse.IsOrientedTree ↔ T.IsOrientedTree := by
  rw [Digraph.isOrientedTree_iff, Digraph.isOrientedTree_iff, Digraph.isOriented_reverse_iff,
    Digraph.toSimpleGraphInclusive_reverse]

/-- Every finite oriented tree `T` on `V` satisfies `T.arcCount + 1 = Fintype.card V`. -/
theorem arcCount_add_one_eq_card_of_isOrientedTree {V : Type*} [Fintype V] {T : Digraph V}
    (hT : T.IsOrientedTree) : T.arcCount + 1 = Fintype.card V :=
  hT.arcCount_add_one_eq_card

/-- In an oriented tree on a nontrivial vertex type, every vertex is incident to at least one
directed arc. -/
theorem exists_adj_or_adj_of_isOrientedTree {V : Type*} [Nontrivial V] {T : Digraph V}
    (hT : T.IsOrientedTree) (v : V) : ∃ u : V, T.Adj v u ∨ T.Adj u v := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hT.connected_toSimpleGraphInclusive.preconnected v w
  cases p with
  | nil => exact (hw rfl).elim
  | @cons _ u _ hvu _ =>
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hvu
    exact ⟨u, hvu.2⟩

/-- In an oriented tree on a nontrivial vertex type, no vertex is simultaneously a source and a
sink. -/
theorem not_isSource_and_isSink_of_isOrientedTree {V : Type*} [Nontrivial V] {T : Digraph V}
    (hT : T.IsOrientedTree) (v : V) : ¬ (T.IsSource v ∧ T.IsSink v) := by
  rintro ⟨hsrc, hsink⟩
  obtain ⟨u, hvu | huv⟩ := exists_adj_or_adj_of_isOrientedTree hT v
  · exact Digraph.isSink_iff.mp hsink u hvu
  · exact Digraph.isSource_iff.mp hsrc u huv

/-- An oriented tree `T` is antidirected if every vertex is either a source or a sink. -/
def IsAntidirectedTree {V : Type*} (T : Digraph V) : Prop :=
  T.IsOrientedTree ∧ ∀ v : V, T.IsSource v ∨ T.IsSink v

/-- Definitional unfolding of `IsAntidirectedTree`. -/
theorem isAntidirectedTree_def {V : Type*} (T : Digraph V) :
    IsAntidirectedTree T = (T.IsOrientedTree ∧ ∀ v : V, T.IsSource v ∨ T.IsSink v) := rfl

/-- Characterization of `IsAntidirectedTree` by `IsOrientedTree` and the source-or-sink dichotomy.
-/
@[simp, grind =] theorem isAntidirectedTree_iff {V : Type*} {T : Digraph V} :
    IsAntidirectedTree T ↔ T.IsOrientedTree ∧ ∀ v : V, T.IsSource v ∨ T.IsSink v := .rfl

/-- `IsAntidirectedTree T` holds if and only if `T` is an oriented tree with no directed path of
two consecutive arcs. -/
theorem isAntidirectedTree_iff_not_adj_and_adj {V : Type*} {T : Digraph V} :
    IsAntidirectedTree T ↔ T.IsOrientedTree ∧ ∀ u v w : V, ¬ (T.Adj u v ∧ T.Adj v w) := by
  rw [isAntidirectedTree_iff, forall_isSource_or_isSink_iff_not_adj_and_adj]

/-- Every antidirected tree is an oriented tree. -/
theorem IsAntidirectedTree.isOrientedTree {V : Type*} {T : Digraph V} (hT : IsAntidirectedTree T) :
    T.IsOrientedTree := hT.1

/-- In an antidirected tree, the tail of any directed arc is a source. -/
theorem IsAntidirectedTree.isSource_left_of_adj {V : Type*} {T : Digraph V}
    (hT : IsAntidirectedTree T) {u v : V} (huv : T.Adj u v) : T.IsSource u :=
  (hT.2 u).resolve_right fun hsink ↦ Digraph.isSink_iff.mp hsink v huv

/-- In an antidirected tree, the head of any directed arc is a sink. -/
theorem IsAntidirectedTree.isSink_right_of_adj {V : Type*} {T : Digraph V}
    (hT : IsAntidirectedTree T) {u v : V} (huv : T.Adj u v) : T.IsSink v :=
  (hT.2 v).resolve_left fun hsrc ↦ Digraph.isSource_iff.mp hsrc u huv

/-- Arc reversal preserves and reflects `IsAntidirectedTree`. -/
theorem isAntidirectedTree_reverse_iff {V : Type*} {T : Digraph V} :
    IsAntidirectedTree T.reverse ↔ IsAntidirectedTree T := by
  simp only [isAntidirectedTree_iff, isOrientedTree_reverse_iff, Digraph.isSource_reverse_iff,
    Digraph.isSink_reverse_iff, or_comm]

/-- Digraph isomorphisms preserve and reflect `IsAntidirectedTree`. -/
theorem isAntidirectedTree_iff_of_iso {V W : Type*} {T₁ : Digraph V} {T₂ : Digraph W}
    (φ : T₁.Iso T₂) : IsAntidirectedTree T₁ ↔ IsAntidirectedTree T₂ := by
  rw [isAntidirectedTree_iff, isAntidirectedTree_iff]
  refine and_congr (isOrientedTree_iff_of_iso φ) ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w
    exact (h v).imp φ.isSource_iff.mpr φ.isSink_iff.mpr
  · exact (h (φ v)).imp φ.isSource_iff.mp φ.isSink_iff.mp

/-- On a finite nontrivial vertex type, `sourceFinset T` and `sinkFinset T` are disjoint for every
antidirected tree `T`. -/
theorem disjoint_sourceFinset_sinkFinset_of_isAntidirectedTree {V : Type*} [Fintype V]
    [Nontrivial V] {T : Digraph V} (hT : IsAntidirectedTree T) :
    Disjoint (sourceFinset T) (sinkFinset T) :=
  Finset.disjoint_left.mpr fun v hsrc hsink ↦
    not_isSource_and_isSink_of_isOrientedTree hT.1 v
      ⟨mem_sourceFinset_iff.mp hsrc, mem_sinkFinset_iff.mp hsink⟩

/-- On a finite vertex type with decidable equality, `sourceFinset T ∪ sinkFinset T = Finset.univ`
for every antidirected tree `T`. -/
theorem sourceFinset_union_sinkFinset_of_isAntidirectedTree {V : Type*} [Fintype V]
    [DecidableEq V] {T : Digraph V} (hT : IsAntidirectedTree T) :
    sourceFinset T ∪ sinkFinset T = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_sourceFinset_iff, mem_sinkFinset_iff, Finset.mem_univ, iff_true]
  exact hT.2 v

/-- An oriented tree `T` is a balanced antidirected tree if its vertex type partitions into two
disjoint finite source and sink classes `Spos, Sneg` of equal cardinality with every arc directed
from `Spos` to `Sneg`. -/
def IsBalancedAntidirectedTree {V : Type*} (T : Digraph V) : Prop :=
  T.IsOrientedTree ∧ ∃ Spos Sneg : Finset V,
    Disjoint Spos Sneg ∧ (∀ v : V, v ∈ Spos ∨ v ∈ Sneg) ∧ #Spos = #Sneg ∧
      ∀ ⦃u v : V⦄, T.Adj u v → u ∈ Spos ∧ v ∈ Sneg

/-- Definitional unfolding of `IsBalancedAntidirectedTree`. -/
theorem isBalancedAntidirectedTree_def {V : Type*} (T : Digraph V) :
    IsBalancedAntidirectedTree T =
      (T.IsOrientedTree ∧ ∃ Spos Sneg : Finset V,
        Disjoint Spos Sneg ∧ (∀ v : V, v ∈ Spos ∨ v ∈ Sneg) ∧ #Spos = #Sneg ∧
          ∀ ⦃u v : V⦄, T.Adj u v → u ∈ Spos ∧ v ∈ Sneg) := rfl

/-- On a finite vertex type with decidable equality, `IsBalancedAntidirectedTree T` is equivalent
to the existence of disjoint `Spos, Sneg : Finset V` with `Spos ∪ Sneg = Finset.univ` and
`#Spos = #Sneg` orienting all arcs from `Spos` to `Sneg`. -/
theorem isBalancedAntidirectedTree_iff_union {V : Type*} [Fintype V] [DecidableEq V]
    {T : Digraph V} :
    IsBalancedAntidirectedTree T ↔
      T.IsOrientedTree ∧ ∃ Spos Sneg : Finset V,
        Disjoint Spos Sneg ∧ Spos ∪ Sneg = Finset.univ ∧ #Spos = #Sneg ∧
          ∀ ⦃u v : V⦄, T.Adj u v → u ∈ Spos ∧ v ∈ Sneg := by
  rw [isBalancedAntidirectedTree_def]
  refine and_congr_right fun _ ↦ exists_congr fun Spos ↦ exists_congr fun Sneg ↦ ?_
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  simp [Finset.ext_iff]

/-- A digraph `T` on a finite vertex type `V` is a balanced antidirected tree if and only if `T`
is an antidirected tree, `V` has at least two vertices (`Nontrivial V`), and `#(sourceFinset T)`
equals `#(sinkFinset T)`. -/
@[simp, grind =] theorem isBalancedAntidirectedTree_iff {V : Type*} [Fintype V] {T : Digraph V} :
    IsBalancedAntidirectedTree T ↔
      IsAntidirectedTree T ∧ Nontrivial V ∧ #(sourceFinset T) = #(sinkFinset T) := by
  classical
  constructor
  · rintro ⟨hT, Spos, Sneg, hdisj, hcov, hcard, harc⟩
    have hunion : Spos ∪ Sneg = Finset.univ := by ext v; simp [hcov v]
    have hne : Nonempty V := hT.connected_toSimpleGraphInclusive.nonempty
    have htot : Fintype.card V = 2 * #Spos := by
      have h1 : #(Spos ∪ Sneg) = Fintype.card V := by rw [hunion, Finset.card_univ]
      rw [Finset.card_union_of_disjoint hdisj, ← hcard] at h1
      omega
    have hpos_card : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hne
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hsrc_of_pos : ∀ v ∈ Spos, T.IsSource v := fun v hv ↦
      Digraph.isSource_iff.mpr fun u huv ↦ Finset.disjoint_left.mp hdisj hv (harc huv).2
    have hsink_of_neg : ∀ v ∈ Sneg, T.IsSink v := fun v hv ↦
      Digraph.isSink_iff.mpr fun w hvw ↦ Finset.disjoint_right.mp hdisj hv (harc hvw).1
    have hanti : IsAntidirectedTree T :=
      ⟨hT, fun v ↦ (hcov v).imp (hsrc_of_pos v) (hsink_of_neg v)⟩
    have hSpos_eq : Spos = sourceFinset T := by
      ext v
      refine ⟨fun hv ↦ mem_sourceFinset_iff.mpr (hsrc_of_pos v hv), fun hv ↦ ?_⟩
      rcases hcov v with hpos_v | hneg_v
      · exact hpos_v
      · exact (not_isSource_and_isSink_of_isOrientedTree hT v
          ⟨mem_sourceFinset_iff.mp hv, hsink_of_neg v hneg_v⟩).elim
    have hSneg_eq : Sneg = sinkFinset T := by
      ext v
      refine ⟨fun hv ↦ mem_sinkFinset_iff.mpr (hsink_of_neg v hv), fun hv ↦ ?_⟩
      rcases hcov v with hpos_v | hneg_v
      · exact (not_isSource_and_isSink_of_isOrientedTree hT v
          ⟨hsrc_of_pos v hpos_v, mem_sinkFinset_iff.mp hv⟩).elim
      · exact hneg_v
    rw [← hSpos_eq, ← hSneg_eq]
    exact ⟨hanti, hnt, hcard⟩
  · rintro ⟨hanti, hnt, hcard⟩
    refine ⟨hanti.1, sourceFinset T, sinkFinset T,
      disjoint_sourceFinset_sinkFinset_of_isAntidirectedTree hanti,
      fun v ↦ (hanti.2 v).imp mem_sourceFinset_iff.mpr mem_sinkFinset_iff.mpr,
      hcard, fun u v huv ↦ ?_⟩
    exact ⟨mem_sourceFinset_iff.mpr (hanti.isSource_left_of_adj huv),
      mem_sinkFinset_iff.mpr (hanti.isSink_right_of_adj huv)⟩

/-- Every balanced antidirected tree on a finite vertex type has even vertex count. -/
theorem even_card_of_isBalancedAntidirectedTree {V : Type*} [Fintype V] {T : Digraph V}
    (hT : IsBalancedAntidirectedTree T) : Even (Fintype.card V) := by
  classical
  rw [isBalancedAntidirectedTree_def] at hT
  rcases hT with ⟨_, Spos, Sneg, hdisj, hcov, hcard, _⟩
  have hunion : Spos ∪ Sneg = Finset.univ := by ext v; simp [hcov v]
  refine ⟨#Spos, ?_⟩
  have h1 : #(Spos ∪ Sneg) = Fintype.card V := by rw [hunion, Finset.card_univ]
  rw [Finset.card_union_of_disjoint hdisj, ← hcard] at h1
  omega

/-- Every balanced antidirected tree on a finite vertex type has at least `2` vertices. -/
theorem two_le_card_of_isBalancedAntidirectedTree {V : Type*} [Fintype V] {T : Digraph V}
    (hT : IsBalancedAntidirectedTree T) : 2 ≤ Fintype.card V := by
  obtain ⟨_, hnt, _⟩ := isBalancedAntidirectedTree_iff.mp hT
  exact Fintype.one_lt_card_iff_nontrivial.mpr hnt

/-- Arc reversal preserves and reflects `IsBalancedAntidirectedTree`. -/
theorem isBalancedAntidirectedTree_reverse_iff {V : Type*} {T : Digraph V} :
    IsBalancedAntidirectedTree T.reverse ↔ IsBalancedAntidirectedTree T := by
  suffices h : ∀ {D : Digraph V}, IsBalancedAntidirectedTree D →
      IsBalancedAntidirectedTree D.reverse from ⟨fun hr ↦ by simpa using h hr, h⟩
  intro D hD
  rw [isBalancedAntidirectedTree_def] at hD ⊢
  rcases hD with ⟨hT, Spos, Sneg, hdisj, hcov, hcard, harc⟩
  exact ⟨isOrientedTree_reverse_iff.mpr hT, Sneg, Spos, hdisj.symm, fun v ↦ (hcov v).symm,
    hcard.symm, fun u v huv ↦ ⟨(harc huv).2, (harc huv).1⟩⟩

private lemma isBalancedAntidirectedTree_of_iso {V W : Type*} {T₁ : Digraph V} {T₂ : Digraph W}
    (φ : T₁.Iso T₂) (h₁ : IsBalancedAntidirectedTree T₁) : IsBalancedAntidirectedTree T₂ := by
  rw [isBalancedAntidirectedTree_def] at h₁ ⊢
  rcases h₁ with ⟨hT, Spos, Sneg, hdisj, hcov, hcard, harc⟩
  refine ⟨(isOrientedTree_iff_of_iso φ).mp hT,
    Spos.map φ.toEquiv.toEmbedding, Sneg.map φ.toEquiv.toEmbedding,
    Finset.disjoint_left.mpr (fun _ ha hb ↦ by
      obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b, hb', hab⟩ := Finset.mem_map.mp hb
      exact Finset.disjoint_left.mp hdisj ha' (φ.injective hab ▸ hb')),
    fun w ↦ ?_, by simp [hcard], fun u v huv ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w
    exact (hcov v).imp (Finset.mem_map_of_mem φ.toEquiv.toEmbedding)
      (Finset.mem_map_of_mem φ.toEquiv.toEmbedding)
  · obtain ⟨x, rfl⟩ := φ.surjective u
    obtain ⟨y, rfl⟩ := φ.surjective v
    obtain ⟨hx, hy⟩ := harc (φ.map_rel_iff.mp huv)
    exact ⟨Finset.mem_map_of_mem φ.toEquiv.toEmbedding hx,
      Finset.mem_map_of_mem φ.toEquiv.toEmbedding hy⟩

/-- Digraph isomorphisms preserve and reflect `IsBalancedAntidirectedTree`. -/
theorem isBalancedAntidirectedTree_iff_of_iso {V W : Type*} {T₁ : Digraph V} {T₂ : Digraph W}
    (φ : T₁.Iso T₂) :
    IsBalancedAntidirectedTree T₁ ↔ IsBalancedAntidirectedTree T₂ :=
  ⟨isBalancedAntidirectedTree_of_iso φ, isBalancedAntidirectedTree_of_iso φ.symm⟩

/-- A digraph `T` is a balanced antidirected caterpillar if it is a balanced antidirected tree
whose inclusive underlying simple graph is a caterpillar. -/
def IsBalancedAntidirectedCaterpillar {V : Type*} (T : Digraph V) : Prop :=
  IsBalancedAntidirectedTree T ∧ T.toSimpleGraphInclusive.IsCaterpillar

/-- Definitional unfolding of `IsBalancedAntidirectedCaterpillar`. -/
theorem isBalancedAntidirectedCaterpillar_def {V : Type*} (T : Digraph V) :
    IsBalancedAntidirectedCaterpillar T =
      (IsBalancedAntidirectedTree T ∧ T.toSimpleGraphInclusive.IsCaterpillar) := rfl

/-- Characterization of `IsBalancedAntidirectedCaterpillar`. -/
@[simp, grind =] theorem isBalancedAntidirectedCaterpillar_iff {V : Type*} {T : Digraph V} :
    IsBalancedAntidirectedCaterpillar T ↔
      IsBalancedAntidirectedTree T ∧ T.toSimpleGraphInclusive.IsCaterpillar := .rfl

/-- Arc reversal preserves and reflects `IsBalancedAntidirectedCaterpillar`. -/
theorem isBalancedAntidirectedCaterpillar_reverse_iff {V : Type*} {T : Digraph V} :
    IsBalancedAntidirectedCaterpillar T.reverse ↔ IsBalancedAntidirectedCaterpillar T := by
  rw [isBalancedAntidirectedCaterpillar_iff, isBalancedAntidirectedCaterpillar_iff,
    isBalancedAntidirectedTree_reverse_iff, Digraph.toSimpleGraphInclusive_reverse]

/-- Digraph isomorphisms preserve and reflect `IsBalancedAntidirectedCaterpillar`. -/
theorem isBalancedAntidirectedCaterpillar_iff_of_iso {V W : Type*} {T₁ : Digraph V}
    {T₂ : Digraph W} (φ : T₁.Iso T₂) :
    IsBalancedAntidirectedCaterpillar T₁ ↔ IsBalancedAntidirectedCaterpillar T₂ :=
  and_congr (isBalancedAntidirectedTree_iff_of_iso φ)
    (isoToSimpleGraphInclusive φ).isCaterpillar_iff

end AntidirectedTrees

/-! ### 4. Tournament Optimality and Density Bounds -/

section OptimalityAndDensity

/-- Every tournament `D` on a nonempty finite vertex type `V` satisfies
`2 * D.minSemidegree ≤ Fintype.card V - 1`. -/
theorem two_mul_minSemidegree_le_card_sub_one_of_isTournament {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsTournament) :
    2 * D.minSemidegree ≤ Fintype.card V - 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hout := D.minSemidegree_le_outDegree v
  have hin := D.minSemidegree_le_inDegree v
  have hsum := hD.outDegree_add_inDegree v
  omega

/-- Real-cast tournament semidegree upper bound:
`(D.minSemidegree : ℝ) ≤ ((Fintype.card V : ℝ) - 1) / 2`. -/
theorem minSemidegree_le_card_sub_one_div_two_of_isTournament {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsTournament) :
    (D.minSemidegree : ℝ) ≤ ((Fintype.card V : ℝ) - 1) / 2 := by
  have hnat := two_mul_minSemidegree_le_card_sub_one_of_isTournament hD
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hcast : (2 : ℝ) * (D.minSemidegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have h1 : ((2 * D.minSemidegree : ℕ) : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hpos, Nat.cast_one] at h1
  linarith

/-- Optimality of the near-spanning order `|V| - 1`: if `D` is a finite tournament on `V` and `T`
is a finite oriented tree on `W` satisfying `(T.arcCount : ℝ) / 2 < (D.minSemidegree : ℝ)`, then
`T.arcCount + 2 ≤ Fintype.card V`, `Fintype.card W + 1 ≤ Fintype.card V`,
`T.arcCount ≤ Fintype.card V - 2`, and `Fintype.card W ≤ Fintype.card V - 1`. -/
theorem target_order_le_pred_of_lt_minSemidegree {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {T : Digraph W} (hD : D.IsTournament) (hT : T.IsOrientedTree)
    (hthresh : (T.arcCount : ℝ) / 2 < (D.minSemidegree : ℝ)) :
    T.arcCount + 2 ≤ Fintype.card V ∧ Fintype.card W + 1 ≤ Fintype.card V ∧
      T.arcCount ≤ Fintype.card V - 2 ∧ Fintype.card W ≤ Fintype.card V - 1 := by
  have hpos_real : (0 : ℝ) < (D.minSemidegree : ℝ) :=
    lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) (by positivity)) hthresh
  have hpos : 0 < D.minSemidegree := Nat.cast_pos.mp hpos_real
  have : Nonempty V := nonempty_of_minSemidegree_pos hpos
  have hlt_real : (T.arcCount : ℝ) < ((2 * D.minSemidegree : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hlt : T.arcCount < 2 * D.minSemidegree := Nat.cast_lt.mp hlt_real
  have hsemi := two_mul_minSemidegree_le_card_sub_one_of_isTournament hD
  have htree := hT.arcCount_add_one_eq_card
  omega

/-- Failure of the Stein--Trujillo-Negrete arc-density hypothesis `|E(D)| > (k - 1) n` for any
tournament `D` on `n > 5` vertices at `k = n - 2`: `D.arcCount = n * (n - 1) / 2 < (k - 1) * n`. -/
theorem tournament_arcCount_lt_steinTrujillo_bound {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hn : 5 < Fintype.card V) :
    D.arcCount = Fintype.card V * (Fintype.card V - 1) / 2 ∧
      D.arcCount < (Fintype.card V - 2 - 1) * Fintype.card V := by
  have harc : D.arcCount = Fintype.card V * (Fintype.card V - 1) / 2 := by
    rw [hD.arcCount_eq_choose_two, Nat.choose_two_right]
  refine ⟨harc, ?_⟩
  rw [harc]
  have heven : 2 ∣ Fintype.card V * (Fintype.card V - 1) :=
    even_iff_two_dvd.mp (Nat.even_mul_pred_self (Fintype.card V))
  have hmul : 2 * (Fintype.card V * (Fintype.card V - 1) / 2) =
      Fintype.card V * (Fintype.card V - 1) := Nat.mul_div_cancel' heven
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 6 := ⟨Fintype.card V - 6, by omega⟩
  have hlt2 : Fintype.card V * (Fintype.card V - 1) <
      2 * ((Fintype.card V - 2 - 1) * Fintype.card V) := by
    rw [hm]
    change (m + 6) * (m + 5) < 2 * ((m + 3) * (m + 6))
    nlinarith
  omega

end OptimalityAndDensity

/-! ### 5. Uniform Sublinear-Degree Assertions -/

section UniformAssertions

/-- The uniform sublinear-degree semidegree assertion: for every nonnegative function
`h : ℕ → ℝ` with `h(n) = o(n)`, there exists `n₀` such that for all `n ≥ n₀`, every `n`-vertex
oriented graph `D` contains a copy of every balanced antidirected tree `T` with
`Δ(T) ≤ h(n)` and `|E(T)| / 2 < δ⁰(D)`. -/
def UniformSemidegreeAssertion : Prop :=
  ∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) → (h =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) →
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (D : Digraph (Fin n)), D.IsOriented →
      ∀ ⦃m : ℕ⦄ (T : Digraph (Fin m)), IsBalancedAntidirectedTree T →
        (maxUnderlyingDegree T : ℝ) ≤ h n → (T.arcCount : ℝ) / 2 < (D.minSemidegree : ℝ) →
          T.ContainsCopy D

/-- Definitional unfolding of `UniformSemidegreeAssertion`. -/
theorem uniformSemidegreeAssertion_def :
    UniformSemidegreeAssertion =
      (∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) → (h =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) →
        ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (D : Digraph (Fin n)), D.IsOriented →
          ∀ ⦃m : ℕ⦄ (T : Digraph (Fin m)), IsBalancedAntidirectedTree T →
            (maxUnderlyingDegree T : ℝ) ≤ h n → (T.arcCount : ℝ) / 2 < (D.minSemidegree : ℝ) →
              T.ContainsCopy D) := rfl

/-- Characterization of `UniformSemidegreeAssertion`. -/
@[grind =] theorem uniformSemidegreeAssertion_iff :
    UniformSemidegreeAssertion ↔
      ∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) → (h =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) →
        ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (D : Digraph (Fin n)), D.IsOriented →
          ∀ ⦃m : ℕ⦄ (T : Digraph (Fin m)), IsBalancedAntidirectedTree T →
            (maxUnderlyingDegree T : ℝ) ≤ h n → (T.arcCount : ℝ) / 2 < (D.minSemidegree : ℝ) →
              T.ContainsCopy D := .rfl

/-- The uniform sublinear-degree pseudo-semidegree assertion, replacing `D.minSemidegree` by
`minPseudoSemidegree D`. -/
def UniformPseudoSemidegreeAssertion : Prop :=
  ∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) → (h =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) →
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (D : Digraph (Fin n)), D.IsOriented →
      ∀ ⦃m : ℕ⦄ (T : Digraph (Fin m)), IsBalancedAntidirectedTree T →
        (maxUnderlyingDegree T : ℝ) ≤ h n → (T.arcCount : ℝ) / 2 < (minPseudoSemidegree D : ℝ) →
          T.ContainsCopy D

/-- Definitional unfolding of `UniformPseudoSemidegreeAssertion`. -/
theorem uniformPseudoSemidegreeAssertion_def :
    UniformPseudoSemidegreeAssertion =
      (∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) → (h =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) →
        ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (D : Digraph (Fin n)), D.IsOriented →
          ∀ ⦃m : ℕ⦄ (T : Digraph (Fin m)), IsBalancedAntidirectedTree T →
            (maxUnderlyingDegree T : ℝ) ≤ h n →
              (T.arcCount : ℝ) / 2 < (minPseudoSemidegree D : ℝ) → T.ContainsCopy D) := rfl

/-- Characterization of `UniformPseudoSemidegreeAssertion`. -/
@[grind =] theorem uniformPseudoSemidegreeAssertion_iff :
    UniformPseudoSemidegreeAssertion ↔
      ∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) → (h =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) →
        ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (D : Digraph (Fin n)), D.IsOriented →
          ∀ ⦃m : ℕ⦄ (T : Digraph (Fin m)), IsBalancedAntidirectedTree T →
            (maxUnderlyingDegree T : ℝ) ≤ h n →
              (T.arcCount : ℝ) / 2 < (minPseudoSemidegree D : ℝ) → T.ContainsCopy D := .rfl

/-- Because `D.minSemidegree ≤ minPseudoSemidegree D`, the uniform pseudo-semidegree assertion
implies the uniform semidegree assertion. -/
theorem uniformPseudoSemidegreeAssertion_imp_uniformSemidegreeAssertion :
    UniformPseudoSemidegreeAssertion → UniformSemidegreeAssertion := by
  rw [uniformPseudoSemidegreeAssertion_iff, uniformSemidegreeAssertion_iff]
  intro hpseudo h hh_nn hh_o
  obtain ⟨n₀, hn₀⟩ := hpseudo h hh_nn hh_o
  exact ⟨n₀, fun n hn D hD m T hT hdeg hsemi ↦ hn₀ hn D hD T hT hdeg
    (hsemi.trans_le (Nat.cast_le.mpr (minSemidegree_le_minPseudoSemidegree D)))⟩

/-- Equivalence of `UniformSemidegreeAssertion` with the universe-polymorphic formulation over
arbitrary finite vertex types `V` and `W`. -/
theorem uniformSemidegreeAssertion_iff_fintype.{u, v} :
    UniformSemidegreeAssertion ↔
      ∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) → (h =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) →
        ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V], n₀ ≤ Fintype.card V →
          ∀ (D : Digraph V), D.IsOriented →
            ∀ {W : Type v} [Fintype W] (T : Digraph W), IsBalancedAntidirectedTree T →
              (maxUnderlyingDegree T : ℝ) ≤ h (Fintype.card V) →
                (T.arcCount : ℝ) / 2 < (D.minSemidegree : ℝ) →
                  T.ContainsCopy D := by
  rw [uniformSemidegreeAssertion_iff]
  refine ⟨fun hfin h hh_nn hh_o ↦ ?_, fun hpoly h hh_nn hh_o ↦ ?_⟩
  · obtain ⟨n₀, hn₀⟩ := hfin h hh_nn hh_o
    refine ⟨n₀, fun {V} _ hn D hD {W} _ T hT hdeg hsemi ↦ ?_⟩
    let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    let φD : D.Iso (D.mapEquiv eV) := D.isoMapEquiv eV
    let φT : T.Iso (T.mapEquiv eW) := T.isoMapEquiv eW
    have hcopy := hn₀ hn (D.mapEquiv eV) (φD.isOriented_iff.mp hD) (T.mapEquiv eW)
      ((isBalancedAntidirectedTree_iff_of_iso φT).mp hT)
      (by rwa [← maxUnderlyingDegree_eq_of_iso φT])
      (by rwa [φT.arcCount_eq, ← minSemidegree_eq_of_iso φD])
    exact φT.containsCopy_iff_left.mpr (φD.containsCopy_iff_right.mpr hcopy)
  · obtain ⟨n₀, hn₀⟩ := hpoly h hh_nn hh_o
    refine ⟨n₀, fun n hn D hD m T hT hdeg hsemi ↦ ?_⟩
    let eV : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let eW : Fin m ≃ ULift.{v} (Fin m) := Equiv.ulift.symm
    let φD : D.Iso (D.mapEquiv eV) := D.isoMapEquiv eV
    let φT : T.Iso (T.mapEquiv eW) := T.isoMapEquiv eW
    have hcardV : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    have hcopy := hn₀ (V := ULift.{u} (Fin n)) (hcardV.symm ▸ hn) (D.mapEquiv eV)
      (φD.isOriented_iff.mp hD) (T.mapEquiv eW)
      ((isBalancedAntidirectedTree_iff_of_iso φT).mp hT)
      (by rwa [← maxUnderlyingDegree_eq_of_iso φT, hcardV])
      (by rwa [φT.arcCount_eq, ← minSemidegree_eq_of_iso φD])
    exact φT.containsCopy_iff_left.mpr (φD.containsCopy_iff_right.mpr hcopy)

/-- Equivalence of `UniformPseudoSemidegreeAssertion` with the universe-polymorphic formulation
over arbitrary finite vertex types `V` and `W`. -/
theorem uniformPseudoSemidegreeAssertion_iff_fintype.{u, v} :
    UniformPseudoSemidegreeAssertion ↔
      ∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) → (h =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) →
        ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V], n₀ ≤ Fintype.card V →
          ∀ (D : Digraph V), D.IsOriented →
            ∀ {W : Type v} [Fintype W] (T : Digraph W), IsBalancedAntidirectedTree T →
              (maxUnderlyingDegree T : ℝ) ≤ h (Fintype.card V) →
                (T.arcCount : ℝ) / 2 < (minPseudoSemidegree D : ℝ) →
                  T.ContainsCopy D := by
  rw [uniformPseudoSemidegreeAssertion_iff]
  refine ⟨fun hfin h hh_nn hh_o ↦ ?_, fun hpoly h hh_nn hh_o ↦ ?_⟩
  · obtain ⟨n₀, hn₀⟩ := hfin h hh_nn hh_o
    refine ⟨n₀, fun {V} _ hn D hD {W} _ T hT hdeg hpseudo ↦ ?_⟩
    let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    let φD : D.Iso (D.mapEquiv eV) := D.isoMapEquiv eV
    let φT : T.Iso (T.mapEquiv eW) := T.isoMapEquiv eW
    have hcopy := hn₀ hn (D.mapEquiv eV) (φD.isOriented_iff.mp hD) (T.mapEquiv eW)
      ((isBalancedAntidirectedTree_iff_of_iso φT).mp hT)
      (by rwa [← maxUnderlyingDegree_eq_of_iso φT])
      (by rwa [φT.arcCount_eq, ← minPseudoSemidegree_eq_of_iso φD])
    exact φT.containsCopy_iff_left.mpr (φD.containsCopy_iff_right.mpr hcopy)
  · obtain ⟨n₀, hn₀⟩ := hpoly h hh_nn hh_o
    refine ⟨n₀, fun n hn D hD m T hT hdeg hpseudo ↦ ?_⟩
    let eV : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let eW : Fin m ≃ ULift.{v} (Fin m) := Equiv.ulift.symm
    let φD : D.Iso (D.mapEquiv eV) := D.isoMapEquiv eV
    let φT : T.Iso (T.mapEquiv eW) := T.isoMapEquiv eW
    have hcardV : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    have hcopy := hn₀ (V := ULift.{u} (Fin n)) (hcardV.symm ▸ hn) (D.mapEquiv eV)
      (φD.isOriented_iff.mp hD) (T.mapEquiv eW)
      ((isBalancedAntidirectedTree_iff_of_iso φT).mp hT)
      (by rwa [← maxUnderlyingDegree_eq_of_iso φT, hcardV])
      (by rwa [φT.arcCount_eq, ← minPseudoSemidegree_eq_of_iso φD])
    exact φT.containsCopy_iff_left.mpr (φD.containsCopy_iff_right.mpr hcopy)

end UniformAssertions

/-! ### 6. Leaf Extension and Regular-Tournament Semidegree Bound -/

section BoundedDegreeNearSpanning

private lemma reachable_some_of_reachable {W : Type*} {T : Digraph W} {v₀ : W} :
    ∀ {u w : W}, T.toSimpleGraphInclusive.Reachable u w →
      (T.addIsoVertex.insertArc (some v₀) none).toSimpleGraphInclusive.Reachable (some u) (some w)
  | _, _, ⟨p⟩ => by
    induction p with
    | nil => exact .refl _
    | @cons a b c hab _ ih =>
      rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hab
      have hstep : (T.addIsoVertex.insertArc (some v₀) none).toSimpleGraphInclusive.Adj
          (some a) (some b) := by
        rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        exact ⟨(Option.some_injective W).ne hab.1,
          hab.2.imp (fun h ↦ .inl h) (fun h ↦ .inl h)⟩
      exact SimpleGraph.Adj.reachable hstep |>.trans ih

/-- Every oriented tree `T` on a finite vertex type `W` with `2 ≤ Fintype.card W` and
`maxUnderlyingDegree T ≤ d` extends by attaching one new leaf vertex `none` to an existing leaf of
`T` to form an oriented tree `Tplus` on `Option W` satisfying
`maxUnderlyingDegree Tplus ≤ max d 2` and `T.ContainsCopy Tplus`. -/
theorem exists_leaf_extension_of_isOrientedTree {W : Type*} [Fintype W]
    (hW : 2 ≤ Fintype.card W) {T : Digraph W} (hT : T.IsOrientedTree)
    {d : ℕ} (hd : maxUnderlyingDegree T ≤ d) :
    ∃ Tplus : Digraph (Option W),
      Tplus.IsOrientedTree ∧ maxUnderlyingDegree Tplus ≤ max d 2 ∧ T.ContainsCopy Tplus := by
  classical
  have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hTor : T.IsOriented := (Digraph.isOrientedTree_iff.mp hT).1
  have hGtree : T.toSimpleGraphInclusive.IsTree := (Digraph.isOrientedTree_iff.mp hT).2
  obtain ⟨v₀, hv₀_deg⟩ := hGtree.exists_vert_degree_one_of_nontrivial
  have hv₀_tot : T.totalDegree v₀ = 1 :=
    (degree_toSimpleGraphInclusive_eq_totalDegree hTor v₀).symm.trans hv₀_deg
  let Tplus : Digraph (Option W) := T.addIsoVertex.insertArc (some v₀) none
  have hTplus_or : Tplus.IsOriented :=
    Digraph.insertArc_isOriented (Digraph.isOriented_addIsoVertex_iff.mpr hTor)
      (Option.some_ne_none v₀) (T.addIsoVertex_adj_none_left (some v₀))
  have hTplus_arc : Tplus.arcCount = T.arcCount + 1 := by
    rw [Digraph.arcCount_insertArc_of_not_adj (T.addIsoVertex_adj_none_right (some v₀)),
      Digraph.arcCount_addIsoVertex]
  have hTplus_conn : Tplus.toSimpleGraphInclusive.Connected := by
    have hreach : ∀ x : Option W, Tplus.toSimpleGraphInclusive.Reachable (some v₀) x := fun x ↦ by
      cases x with
      | none =>
        exact SimpleGraph.Adj.reachable ⟨Option.some_ne_none v₀, .inl (.inr ⟨rfl, rfl⟩)⟩
      | some w =>
        exact reachable_some_of_reachable (hGtree.connected.preconnected v₀ w)
    exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩
  have hTplus_tree : Tplus.toSimpleGraphInclusive.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hTplus_conn, ?_⟩
    have hor : Tplus.IsOrientationOf Tplus.toSimpleGraphInclusive :=
      Digraph.isOrientationOf_iff.mpr ⟨hTplus_or, rfl⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      ← hor.arcCount_eq_card_edgeFinset, hTplus_arc, Fintype.card_option]
    have hcard := hT.arcCount_add_one_eq_card
    omega
  have hout_some : ∀ w : W, T.addIsoVertex.outDegree (some w) = T.outDegree w := fun w ↦ by
    rw [Digraph.outDegree_def, Digraph.outDegree_def,
      ← Set.ncard_image_of_injective (T.outNeighborSet w) (Option.some_injective W)]
    congr 1; ext x; cases x <;> simp
  have hin_some : ∀ w : W, T.addIsoVertex.inDegree (some w) = T.inDegree w := fun w ↦ by
    rw [Digraph.inDegree_def, Digraph.inDegree_def,
      ← Set.ncard_image_of_injective (T.inNeighborSet w) (Option.some_injective W)]
    congr 1; ext x; cases x <;> simp
  have hout_none : T.addIsoVertex.outDegree none = 0 :=
    Digraph.outDegree_eq_zero_iff.mpr fun x ↦ T.addIsoVertex_adj_none_left x
  have hin_none : T.addIsoVertex.inDegree none = 0 :=
    Digraph.inDegree_eq_zero_iff.mpr fun x ↦ T.addIsoVertex_adj_none_right x
  have hmax_le : maxUnderlyingDegree Tplus ≤ max d 2 := by
    rw [maxUnderlyingDegree_le_iff_of_isOriented hTplus_or]
    intro x
    rw [Digraph.totalDegree_def, Digraph.outDegree_insertArc, Digraph.inDegree_insertArc]
    cases x with
    | none =>
      simp [hout_none, hin_none]
    | some w =>
      rw [hout_some w, hin_some w]
      by_cases hw : w = v₀
      · subst hw
        simp only [true_and, T.addIsoVertex_adj_none_right, not_false_eq_true, ↓reduceIte,
          reduceCtorEq, false_and, add_zero]
        have htot := Digraph.totalDegree_def T w
        omega
      · have hne : some w ≠ some v₀ := (Option.some_injective W).ne hw
        simp only [hne, false_and, ↓reduceIte, reduceCtorEq, add_zero]
        have hle_d : T.totalDegree w ≤ d :=
          (le_maxUnderlyingDegree_of_isOriented hTor w).trans hd
        rw [← Digraph.totalDegree_def]
        exact hle_d.trans (le_max_left d 2)
  have hcopy : T.ContainsCopy Tplus := by
    let f₀ : T.Copy T.addIsoVertex := ⟨⟨Option.some, fun huv ↦ huv⟩, Option.some_injective W⟩
    exact Digraph.containsCopy_iff.mpr
      ⟨(Digraph.Copy.ofLE (T.addIsoVertex.le_insertArc (some v₀) none)).comp f₀⟩
  exact ⟨Tplus, Digraph.isOrientedTree_iff.mpr ⟨hTplus_or, hTplus_tree⟩, hmax_le, hcopy⟩

/-- Every `d`-regular tournament `D` on `n ≥ 9` vertices has odd order `n`, regularity degree
`d = (n - 1) / 2`, minimum semidegree `D.minSemidegree = (n - 1) / 2`, and satisfies the
spanning-tree threshold `(3 / 8 + 1 / 16 : ℝ) * (n : ℝ) ≤ (D.minSemidegree : ℝ)`. -/
theorem regular_tournament_semidegree_ge_seven_sixteenths {V : Type*} [Fintype V] {D : Digraph V}
    {d : ℕ} (hT : D.IsTournament) (hreg : D.IsRegularOfDegree d) (hn : 9 ≤ Fintype.card V) :
    Odd (Fintype.card V) ∧ d = (Fintype.card V - 1) / 2 ∧
      D.minSemidegree = (Fintype.card V - 1) / 2 ∧
      (3 / 8 + 1 / 16 : ℝ) * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hdeg_sum : 2 * d = Fintype.card V - 1 := by
    have hsum := hT.outDegree_add_inDegree v₀
    rw [hreg.outDegree_eq v₀, hreg.inDegree_eq v₀] at hsum
    omega
  have hodd : Odd (Fintype.card V) := ⟨d, by omega⟩
  have hd_eq : d = (Fintype.card V - 1) / 2 := by omega
  have hsemi : D.minSemidegree = (Fintype.card V - 1) / 2 :=
    (minSemidegree_eq_of_isRegularOfDegree hreg).trans hd_eq
  refine ⟨hodd, hd_eq, hsemi, ?_⟩
  rw [hsemi, ← hd_eq]
  have h2d : (2 : ℝ) * (d : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have h1 : ((2 * d : ℕ) : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ) := congrArg Nat.cast hdeg_sum
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one] at h1
  have hn_real : (9 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  linarith

end BoundedDegreeNearSpanning

/-! ### 7. Concrete Benchmark Sanity Checks on `Fin 2` and `Fin 3` -/

section Benchmarks

/-- The underlying simple graph of `Digraph.singleArc` on `Fin 2` is `SimpleGraph.pathGraph 2`. -/
theorem toSimpleGraphInclusive_singleArc :
    Digraph.singleArc.toSimpleGraphInclusive = SimpleGraph.pathGraph 2 := by
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.pathGraph_adj]

/-- `Digraph.singleArc` on `Fin 2` is a balanced antidirected caterpillar. -/
theorem isBalancedAntidirectedCaterpillar_singleArc :
    IsBalancedAntidirectedCaterpillar Digraph.singleArc := by
  refine isBalancedAntidirectedCaterpillar_iff.mpr ⟨?_, ?_⟩
  · rw [isBalancedAntidirectedTree_def]
    refine ⟨Digraph.isOrientedTree_iff.mpr ⟨Digraph.isOriented_singleArc, ?_⟩,
      {0}, {1}, by decide, fun v ↦ by fin_cases v <;> decide, rfl, ?_⟩
    · rw [toSimpleGraphInclusive_singleArc]
      exact SimpleGraph.isTree_pathGraph.mpr (by decide)
    · intro u v huv
      rcases Digraph.singleArc_adj u v |>.mp huv with ⟨rfl, rfl⟩
      exact ⟨Finset.mem_singleton_self 0, Finset.mem_singleton_self 1⟩
  · rw [toSimpleGraphInclusive_singleArc]
    exact SimpleGraph.isCaterpillar_pathGraph (by decide)

/-- Benchmark degree evaluations for `Digraph.singleArc` on `Fin 2`: `maxUnderlyingDegree = 1`,
`minPseudoSemidegree = 1`, and `minSemidegree = 0`. -/
theorem degrees_singleArc :
    maxUnderlyingDegree Digraph.singleArc = 1 ∧
      minPseudoSemidegree Digraph.singleArc = 1 ∧
      Digraph.singleArc.minSemidegree = 0 := by
  have hout0 : Digraph.singleArc.outDegree 0 = 1 := by
    rw [Digraph.outDegree_eq_card_filter]; decide
  have hin0 : Digraph.singleArc.inDegree 0 = 0 := by
    rw [Digraph.inDegree_eq_card_filter]; decide
  have hout1 : Digraph.singleArc.outDegree 1 = 0 := by
    rw [Digraph.outDegree_eq_card_filter]; decide
  have hin1 : Digraph.singleArc.inDegree 1 = 1 := by
    rw [Digraph.inDegree_eq_card_filter]; decide
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [maxUnderlyingDegree_le_iff_of_isOriented Digraph.isOriented_singleArc]
      intro v
      fin_cases v <;> simp [Digraph.totalDegree_def, hout0, hin0, hout1, hin1]
    · have hle := le_maxUnderlyingDegree_of_isOriented Digraph.isOriented_singleArc 0
      rw [Digraph.totalDegree_def, hout0, hin0] at hle
      omega
  · apply le_antisymm
    · exact (minPseudoSemidegree_le_outDegree_of_pos (v := 0) (by omega)).trans_eq hout0
    · rw [le_minPseudoSemidegree_iff (by simp)]
      intro v
      fin_cases v <;> simp [hout0, hin0, hout1, hin1]
  · exact Nat.eq_zero_of_le_zero ((Digraph.singleArc.minSemidegree_le_inDegree 0).trans_eq hin0)

/-- Benchmark evaluations on `Fin 3` for the cyclic `3`-tournament
`Digraph.cycTournamentFinThree`: it is `1`-regular with `minSemidegree = minPseudoSemidegree = 1`
and `maxUnderlyingDegree = 2`. -/
theorem degrees_cycTournamentFinThree :
    Digraph.cycTournamentFinThree.IsRegularOfDegree 1 ∧
      Digraph.cycTournamentFinThree.minSemidegree = 1 ∧
      minPseudoSemidegree Digraph.cycTournamentFinThree = 1 ∧
      maxUnderlyingDegree Digraph.cycTournamentFinThree = 2 := by
  have hreg : Digraph.cycTournamentFinThree.IsRegularOfDegree 1 := by
    rw [Digraph.isRegularOfDegree_iff]
    intro v
    rw [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
    fin_cases v <;> decide
  have hor := Digraph.isTournament_cycTournamentFinThree.isOriented
  refine ⟨hreg, minSemidegree_eq_of_isRegularOfDegree hreg,
    minPseudoSemidegree_eq_of_isRegularOfDegree Nat.one_pos hreg, ?_⟩
  apply le_antisymm
  · rw [maxUnderlyingDegree_le_iff_of_isOriented hor]
    intro v
    rw [Digraph.totalDegree_def, (hreg v).1, (hreg v).2]
  · have hle := le_maxUnderlyingDegree_of_isOriented hor 0
    rw [Digraph.totalDegree_def, (hreg 0).1, (hreg 0).2] at hle
    omega

/-- Separation benchmarks on `Fin 3`: `Digraph.outStar 2` is an antidirected tree that is not
balanced, while `Digraph.orientedPath 3` is an oriented tree that is not antidirected. -/
theorem separation_benchmarks_fin_three :
    (IsAntidirectedTree (Digraph.outStar 2) ∧
      ¬ IsBalancedAntidirectedTree (Digraph.outStar 2)) ∧
    ((Digraph.orientedPath 3).IsOrientedTree ∧
      ¬ IsAntidirectedTree (Digraph.orientedPath 3)) := by
  refine ⟨⟨⟨(Digraph.isRootedTree_outStar 2).isOrientedTree, fun v ↦ ?_⟩, fun hbal ↦ ?_⟩,
    ⟨(Digraph.isRootedTree_orientedPath (by omega)).isOrientedTree, fun hanti ↦ ?_⟩⟩
  · fin_cases v
    · exact .inl (Digraph.isSource_iff.mpr fun u hu ↦ (Digraph.outStar_adj 2 u 0 |>.mp hu).2 rfl)
    · exact .inr (Digraph.isSink_iff.mpr fun w hw ↦ by
        have h1 := (Digraph.outStar_adj 2 1 w |>.mp hw).1
        revert h1; decide)
    · exact .inr (Digraph.isSink_iff.mpr fun w hw ↦ by
        have h2 := (Digraph.outStar_adj 2 2 w |>.mp hw).1
        revert h2; decide)
  · obtain ⟨_, _, hcard⟩ := isBalancedAntidirectedTree_iff.mp hbal
    have hsrc : sourceFinset (Digraph.outStar 2) = {0} := by
      ext v
      simp only [mem_sourceFinset_iff, Digraph.isSource_iff, Digraph.outStar_adj,
        Finset.mem_singleton]
      fin_cases v <;> decide
    have hsink : sinkFinset (Digraph.outStar 2) = {1, 2} := by
      ext v
      simp only [mem_sinkFinset_iff, Digraph.isSink_iff, Digraph.outStar_adj, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases v <;> decide
    rw [hsrc, hsink] at hcard
    revert hcard; decide
  · rcases hanti.2 1 with hsrc1 | hsink1
    · exact Digraph.isSource_iff.mp hsrc1 0 rfl
    · exact Digraph.isSink_iff.mp hsink1 2 rfl

end Benchmarks

end Papers.arxiv_2610_02390
