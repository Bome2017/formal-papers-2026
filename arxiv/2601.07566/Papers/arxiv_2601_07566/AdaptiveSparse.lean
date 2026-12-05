module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Benson-Tilsen, "Dynamic $(Δ+ 1)$
   Vertex Coloring", arXiv:2601.07566, https://arxiv.org/abs/2601.07566. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_07566/README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2601_07566.Preliminaries
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive-Adversary Dynamic $(\Delta + 1)$-Coloring: HSS Decomposition and Sparse One-Shot Coloring

This module formalizes the first half of Section 4 (`sec:adaptive`, including Invariant 4.1
`inv:all_colors`, the Harris–Schneider–Su sparse–dense decomposition `fig:hss`, Algorithm 8
`alg:one_shot`, and the expected $\Omega(\epsilon^2 \Delta)$ surplus and batch-update analysis)
of Noam Benson-Tilsen, *Dynamic $(\Delta + 1)$ Vertex Coloring* (`arXiv:2601.07566`).

## Main definitions

- `Papers.arxiv_2601_07566.colorClass` and `InvAllColors`: color-class size invariant
  (Invariant 4.1, `inv:all_colors`).
- `Papers.arxiv_2601_07566.feasibleColorCheck`: color-class feasibility verification.
- `Papers.arxiv_2601_07566.nbrEdgePairs`, `nbrNonEdgePairs`, and `IsSparseVertex`:
  $\epsilon$-sparse vertex condition $|E(G) \cap N(v)^2| \le (1 - \epsilon^2)\binom{\Delta}{2}$.
- `Papers.arxiv_2601_07566.HSSDecomposition`: Harris–Schneider–Su sparse–dense decomposition
  $V(G) = V_S \sqcup \bigsqcup_{i=1}^k C_i$ into sparse vertices and almost-cliques.
- `Papers.arxiv_2601_07566.oneShotSequential`: sequential loop of Algorithm 8 (`alg:one_shot`).
- `Papers.arxiv_2601_07566.oneShotRetained`, `oneShotPartialColoring`, `oneShotSurplusColors`,
  and `oneShotExpectedSurplus`: simultaneous one-shot sparse coloring and expected surplus.

## Main results

- `Papers.arxiv_2601_07566.feasibleColorCheck_iff_mem_blankColors` and
  `feasibleColorCheck_cost_le`: verifying color feasibility takes at most $B$ steps under
  Invariant 4.1 (`inv:all_colors`).
- `Papers.arxiv_2601_07566.internal_missing_le_two_mul_of_printed` and
  `counterexample_hss_printed_internal_degree`: sharp comparison between internal non-degree
  $|C_i| - |N(v) \cap C_i| \le \epsilon\Delta$ and the printed formula
  $|C_i| - |N(v)| \le \epsilon\Delta$.
- `Papers.arxiv_2601_07566.oneShotSequential_valid` and `oneShotPartialColoring_valid`:
  properness of Algorithm 8 (`alg:one_shot`).
- `Papers.arxiv_2601_07566.oneShot_retentionProb_eq` and `oneShot_retentionProb_ge`:
  exact retention probability $(1 - \frac{1}{\Delta + 1})^{\deg(v)} \ge e^{-1}$.
- `Papers.arxiv_2601_07566.oneShot_expected_surplus_ge` and
  `oneShot_expected_surplus_linear_ge`: unconditional $\Omega(\epsilon^2 \Delta)$ expected
  surplus colors at every $\epsilon$-sparse vertex after one-shot coloring.
- `Papers.arxiv_2601_07566.surplus_after_batch_updates` and
  `sparse_uniform_sample_hitProb_ge`: batch surplus preservation over $\Theta(\epsilon^2 \Delta)$
  recolorings and $\Omega(\epsilon^2)$ uniform hit probability.
-/

public section

namespace Papers.arxiv_2601_07566

open scoped Finset

variable {V : Type*} {κ : Type*}

/-! ### Invariant 4.1: Bounded Color Classes and Fast Feasibility Checks -/

/-- The color class of color `c` under coloring `χ`. -/
def colorClass [Fintype V] [DecidableEq κ] (χ : V → κ) (c : κ) : Finset V :=
  Finset.univ.filter fun u ↦ χ u = c

lemma mem_colorClass_iff [Fintype V] [DecidableEq κ] {χ : V → κ} {c : κ} {u : V} :
    u ∈ colorClass χ c ↔ χ u = c := by
  simp [colorClass]

/-- Invariant 4.1 (`inv:all_colors`, `arXiv:2601.07566`, Section 4): every color class has size
at most `B` (instantiated with $B = \tilde{O}(n / \Delta)$ in $\mathcal{A}_\forall$). -/
def InvAllColors [Fintype V] [DecidableEq κ] (χ : V → κ) (B : ℕ) : Prop :=
  ∀ c : κ, #(colorClass χ c) ≤ B

lemma invAllColors_iff [Fintype V] [DecidableEq κ] {χ : V → κ} {B : ℕ} :
    InvAllColors χ B ↔ ∀ c : κ, #(colorClass χ c) ≤ B :=
  Iff.rfl

/-- Feasibility check for assigning color `c` to vertex `v`: scans `colorClass χ c` and checks
that no vertex currently colored `c` is adjacent to `v`. -/
def feasibleColorCheck [Fintype V] [DecidableEq κ] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : V → κ) (v : V) (c : κ) : Bool :=
  decide (∀ u ∈ colorClass χ c, ¬ G.Adj v u)

/-- Scanning `colorClass χ c` decides membership in `blankColors G χ v`. -/
theorem feasibleColorCheck_iff_mem_blankColors [Fintype V] [Fintype κ]
    [DecidableEq κ] (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → κ) (v : V) (c : κ) :
    feasibleColorCheck G χ v c = true ↔ c ∈ blankColors G χ v := by
  simp only [feasibleColorCheck, decide_eq_true_eq, mem_colorClass_iff, mem_blankColors_iff]
  constructor
  · intro h u hu hcu
    exact h u hcu hu
  · intro h u hcu huv
    exact h u huv hcu

/-- Under Invariant 4.1 (`InvAllColors χ B`), scanning `colorClass χ c` inspects at most `B`
vertices. -/
theorem feasibleColorCheck_cost_le [Fintype V] [DecidableEq κ] {χ : V → κ} {B : ℕ}
    (hinv : InvAllColors χ B) (c : κ) :
    #(colorClass χ c) ≤ B :=
  hinv c

/-- Color classes partition `V`: $\sum_c |\chi^{-1}(c)| = |V|$, showing that
$B = \Theta(n / (\Delta + 1))$ is the sharpest uniform color-class bound possible. -/
theorem sum_card_colorClass_eq [Fintype V] [Fintype κ] [DecidableEq κ] (χ : V → κ) :
    ∑ c : κ, #(colorClass χ c) = Fintype.card V := by
  classical
  have hpart := Finset.card_eq_sum_card_fiberwise (f := χ) (s := (Finset.univ : Finset V))
    (t := (Finset.univ : Finset κ)) (fun _ _ ↦ Finset.mem_univ _)
  simpa [colorClass] using hpart.symm

/-! ### Harris–Schneider–Su (HSS) Sparse–Dense Decomposition -/

/-- The set of unordered edges inside the open neighborhood $N(v)$ of `v`. -/
def nbrEdgePairs [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : Finset (Finset V) :=
  ((G.neighborFinset v).powersetCard 2).filter fun p ↦ ∃ a ∈ p, ∃ b ∈ p, G.Adj a b

/-- The set of unordered non-edges inside the open neighborhood $N(v)$ of `v`. -/
def nbrNonEdgePairs [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : Finset (Finset V) :=
  ((G.neighborFinset v).powersetCard 2).filter fun p ↦ ¬ (∃ a ∈ p, ∃ b ∈ p, G.Adj a b)

lemma mem_nbrEdgePairs_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} {p : Finset V} :
    p ∈ nbrEdgePairs G v ↔
      p ⊆ G.neighborFinset v ∧ #p = 2 ∧ ∃ a ∈ p, ∃ b ∈ p, G.Adj a b := by
  simp [nbrEdgePairs, Finset.mem_powersetCard, and_assoc]

lemma mem_nbrNonEdgePairs_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} {p : Finset V} :
    p ∈ nbrNonEdgePairs G v ↔
      p ⊆ G.neighborFinset v ∧ #p = 2 ∧ ∀ a ∈ p, ∀ b ∈ p, ¬ G.Adj a b := by
  simp [nbrNonEdgePairs, Finset.mem_powersetCard, and_assoc]

/-- The neighborhood pairs partition into edges and non-edges:
$|E(G[N(v)])| + |\overline{E}(G[N(v)])| = \binom{\deg(v)}{2}$. -/
theorem card_nbrEdgePairs_add_nonEdgePairs [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #(nbrEdgePairs G v) + #(nbrNonEdgePairs G v) = (G.degree v).choose 2 := by
  classical
  unfold nbrEdgePairs nbrNonEdgePairs
  rw [← Finset.card_union_of_disjoint]
  · have hunion :
        ((G.neighborFinset v).powersetCard 2).filter (fun p ↦ ∃ a ∈ p, ∃ b ∈ p, G.Adj a b) ∪
        ((G.neighborFinset v).powersetCard 2).filter (fun p ↦ ¬∃ a ∈ p, ∃ b ∈ p, G.Adj a b) =
        (G.neighborFinset v).powersetCard 2 := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h : ∃ a ∈ p, ∃ b ∈ p, G.Adj a b <;> simp [h]
    rw [hunion, Finset.card_powersetCard, G.card_neighborFinset_eq_degree]
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2
    exact hp2.2 hp1.2

/-- A vertex `v` is `ε`-sparse (Section 4 of `arXiv:2601.07566`) if its neighborhood has at most
$(1 - \epsilon^2)\binom{\Delta}{2}$ edges. -/
def IsSparseVertex [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (ε : ℝ) (v : V) : Prop :=
  (#(nbrEdgePairs G v) : ℝ) ≤ (1 - ε ^ 2) * (Δ.choose 2 : ℝ)

lemma isSparseVertex_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} {ε : ℝ} {v : V} :
    IsSparseVertex G Δ ε v ↔ (#(nbrEdgePairs G v) : ℝ) ≤ (1 - ε ^ 2) * (Δ.choose 2 : ℝ) :=
  Iff.rfl

/-- Harris–Schneider–Su (HSS) sparse–dense decomposition (`arXiv:2601.07566`, Section 4 and
Figure 5 `fig:hss`): partitions `V` into sparse vertices `sparse` ($V_S$) and `k` pairwise
disjoint almost-cliques `clique 0, ..., clique (k - 1)` ($C_1, \dots, C_k$).

Note: for internal almost-clique adjacency we use the faithful mathematical condition
$|C_i| - |N(v) \cap C_i| \le \epsilon\Delta$ (matching the paper's gloss "$v$ is adjacent to
almost all of $C_i$"), which implies the printed inequality $|C_i| - |N(v)| \le \epsilon\Delta$
(see `HSSDecomposition.printed_internal_bound` and `counterexample_hss_printed_internal_degree`). -/
@[ext]
structure HSSDecomposition [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (ε : ℝ) (k : ℕ) where
  /-- The set of `ε`-sparse vertices $V_S$. -/
  sparse : Finset V
  /-- The family of almost-cliques $C_1, \dots, C_k$. -/
  clique : Fin k → Finset V
  /-- Positivity of the sparsity parameter $\epsilon > 0$. -/
  hε : 0 < ε
  /-- Every vertex in $V_S$ is `ε`-sparse. -/
  sparse_spec : ∀ v ∈ sparse, IsSparseVertex G Δ ε v
  /-- $V_S$ is disjoint from every almost-clique $C_i$. -/
  disjoint_sparse_clique : ∀ i : Fin k, Disjoint sparse (clique i)
  /-- Distinct almost-cliques are pairwise disjoint. -/
  pairwise_disjoint_cliques : Pairwise fun i j : Fin k ↦ Disjoint (clique i) (clique j)
  /-- $V_S$ and the almost-cliques partition $V$. -/
  cover : sparse ∪ Finset.univ.biUnion clique = Finset.univ
  /-- Lower size bound $|C_i| \ge (1 - \epsilon)\Delta$. -/
  clique_card_ge : ∀ i : Fin k, (1 - ε) * (Δ : ℝ) ≤ (#(clique i) : ℝ)
  /-- Upper size bound $|C_i| \le (1 + \epsilon)\Delta$. -/
  clique_card_le : ∀ i : Fin k, (#(clique i) : ℝ) ≤ (1 + ε) * (Δ : ℝ)
  /-- Internal adjacency bound $|C_i| - |N(v) \cap C_i| \le \epsilon\Delta$ for $v \in C_i$. -/
  internal_missing_le : ∀ (i : Fin k), ∀ v ∈ clique i,
    (#(clique i) : ℝ) - (#(G.neighborFinset v ∩ clique i) : ℝ) ≤ ε * (Δ : ℝ)
  /-- External degree bound $|N(v) \setminus C_i| \le \epsilon\Delta$ for $v \in C_i$. -/
  external_deg_le : ∀ (i : Fin k), ∀ v ∈ clique i,
    (#(G.neighborFinset v \ clique i) : ℝ) ≤ ε * (Δ : ℝ)

/-- The dense vertex set $V_D = \bigsqcup_{i=1}^k C_i$ of an HSS decomposition. -/
def HSSDecomposition.dense [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} {ε : ℝ} {k : ℕ} (D : HSSDecomposition G Δ ε k) : Finset V :=
  Finset.univ.biUnion D.clique

/-- Cardinality identity $|V_S| + \sum_{i=1}^k |C_i| = |V|$ for an HSS decomposition. -/
theorem HSSDecomposition.card_sparse_add_sum_cliques [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {ε : ℝ} {k : ℕ}
    (D : HSSDecomposition G Δ ε k) :
    #D.sparse + ∑ i : Fin k, #(D.clique i) = Fintype.card V := by
  have hdisj : Disjoint D.sparse (Finset.univ.biUnion D.clique) := by
    rw [Finset.disjoint_left]
    intro v hv hbi
    rcases Finset.mem_biUnion.mp hbi with ⟨i, _, hvi⟩
    exact Finset.disjoint_left.mp (D.disjoint_sparse_clique i) hv hvi
  have hcard_union : #(D.sparse ∪ Finset.univ.biUnion D.clique) =
      #D.sparse + #(Finset.univ.biUnion D.clique) :=
    Finset.card_union_of_disjoint hdisj
  have hcard_bi : #(Finset.univ.biUnion D.clique) = ∑ i : Fin k, #(D.clique i) :=
    Finset.card_biUnion fun i _ j _ hij ↦ D.pairwise_disjoint_cliques hij
  rw [D.cover, Finset.card_univ] at hcard_union
  omega

/-- The internal non-adjacency condition $|C_i| - |N(v) \cap C_i| \le \epsilon\Delta$ implies the
printed inequality $|C_i| - |N(v)| \le \epsilon\Delta$ (`arXiv:2601.07566`, Section 4). -/
theorem HSSDecomposition.printed_internal_bound [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {ε : ℝ} {k : ℕ}
    (D : HSSDecomposition G Δ ε k) (i : Fin k) {v : V} (hv : v ∈ D.clique i) :
    (#(D.clique i) : ℝ) - (G.degree v : ℝ) ≤ ε * (Δ : ℝ) := by
  have hsub : #(G.neighborFinset v ∩ D.clique i) ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card Finset.inter_subset_left
  have hsubR : (#(G.neighborFinset v ∩ D.clique i) : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hsub
  linarith [D.internal_missing_le i v hv]

/-- Combining the printed inequality $|C_i| - |N(v)| \le \epsilon\Delta$ with the external-degree
bound $|N(v) \setminus C_i| \le \epsilon\Delta$ yields $|C_i| - |N(v) \cap C_i| \le 2\epsilon\Delta$
(factor-of-2 slack compared to $\epsilon\Delta$). -/
theorem internal_missing_le_two_mul_of_printed [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V} {v : V} {Δ : ℕ} {ε : ℝ}
    (hprinted : (#C : ℝ) - (G.degree v : ℝ) ≤ ε * (Δ : ℝ))
    (hext : (#(G.neighborFinset v \ C) : ℝ) ≤ ε * (Δ : ℝ)) :
    (#C : ℝ) - (#(G.neighborFinset v ∩ C) : ℝ) ≤ 2 * ε * (Δ : ℝ) := by
  have hsplit : #(G.neighborFinset v ∩ C) + #(G.neighborFinset v \ C) = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_inter_add_card_sdiff (G.neighborFinset v) C
  have hsplitR : (#(G.neighborFinset v ∩ C) : ℝ) + (#(G.neighborFinset v \ C) : ℝ) =
      (G.degree v : ℝ) := by exact_mod_cast hsplit
  linarith

/-- Counterexample showing that the printed inequality $|C_i| - |N(v)| \le \epsilon\Delta$ together
with $|N(v) \setminus C_i| \le \epsilon\Delta$ (`arXiv:2601.07566`, Section 4) does not imply
$|C_i| - |N(v) \cap C_i| \le \epsilon\Delta$: on `Fin 5` with `C = {0, 1, 2, 3}`, `Δ = 4`,
`ε = 1/4`, vertex `0` has 2 internal neighbors (`1, 2`) and 1 external neighbor (`4`), so
`|C| - deg(0) = 1 = ε Δ` and `|N(0) \ C| = 1 = ε Δ`, yet `|C| - |N(0) ∩ C| = 2 > ε Δ`. -/
theorem counterexample_hss_printed_internal_degree :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (C : Finset (Fin 5)) (v : Fin 5),
      v ∈ C ∧
      ((#C : ℝ) - (G.degree v : ℝ) ≤ (1 / 4 : ℝ) * (4 : ℕ)) ∧
      ((#(G.neighborFinset v \ C) : ℝ) ≤ (1 / 4 : ℝ) * (4 : ℕ)) ∧
      ((1 / 4 : ℝ) * (4 : ℕ) < (#C : ℝ) - (#(G.neighborFinset v ∩ C) : ℝ)) := by
  let G : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun a b ↦
    (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 4))
  let C : Finset (Fin 5) := {0, 1, 2, 3}
  refine ⟨G, inferInstance, C, 0, by decide, ?_, ?_, ?_⟩
  · have hC : #C = 4 := by decide
    have hdeg : G.degree 0 = 3 := by decide
    rw [hC, hdeg]
    norm_num
  · have hext : #(G.neighborFinset 0 \ C) = 1 := by decide
    rw [hext]
    norm_num
  · have hC : #C = 4 := by decide
    have hint : #(G.neighborFinset 0 ∩ C) = 2 := by decide
    rw [hC, hint]
    norm_num

/-! ### Algorithm 8 (`alg:one_shot`): One-Shot Sparse Coloring and Expected Surplus -/

/-- A partial coloring `χ : V → Option κ` is proper if no two adjacent vertices receive the same
assigned color. -/
def IsPartialProperColoring (G : SimpleGraph V) (χ : V → Option κ) : Prop :=
  ∀ ⦃u w : V⦄, G.Adj u w → ∀ c : κ, χ u = some c → χ w ≠ some c

lemma isPartialProperColoring_iff {G : SimpleGraph V} {χ : V → Option κ} :
    IsPartialProperColoring G χ ↔
      ∀ ⦃u w : V⦄, G.Adj u w → ∀ c : κ, χ u = some c → χ w ≠ some c :=
  Iff.rfl

/-- Single iteration of Algorithm 8 (`alg:one_shot`, `arXiv:2601.07566`, Section 4): if no neighbor
of `v` currently holds color `c v`, assign `some (c v)` to `v` and record `v` in `V'`. -/
def oneShotSequentialStep [Fintype V] [DecidableEq V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → κ)
    (state : (V → Option κ) × Finset V) (v : V) : (V → Option κ) × Finset V :=
  if ∀ w ∈ G.neighborFinset v, state.1 w ≠ some (c v) then
    (Function.update state.1 v (some (c v)), insert v state.2)
  else
    state

/-- Sequential pass of Algorithm 8 (`alg:one_shot`, `arXiv:2601.07566`, Section 4) over a list
of sparse vertices `vs` with sampled tentative colors `c : V → κ`. -/
def oneShotSequential [Fintype V] [DecidableEq V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → κ)
    (χ₀ : V → Option κ) (vs : List V) : (V → Option κ) × Finset V :=
  vs.foldl (oneShotSequentialStep G c) (χ₀, ∅)

lemma oneShotSequentialStep_valid [Fintype V] [DecidableEq V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → κ)
    {χ : V → Option κ} (S : Finset V) (hprop : IsPartialProperColoring G χ) (v : V) :
    let res := oneShotSequentialStep G c (χ, S) v
    IsPartialProperColoring G res.1 ∧
      (∀ u ∈ res.2, u = v ∨ u ∈ S) := by
  dsimp only [oneShotSequentialStep]
  split_ifs with hfree
  · refine ⟨?_, fun u hu ↦ by simpa using hu⟩
    intro x y hxy col hx hy
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := hxy.ne.symm
      simp only [Function.update_self, Function.update_of_ne hyv, Option.some.injEq] at hx hy
      subst hx
      exact hfree y ((G.mem_neighborFinset x y).mpr hxy) hy
    · by_cases hyv : y = v
      · subst hyv
        simp only [Function.update_self, Function.update_of_ne hxv, Option.some.injEq] at hx hy
        subst hy
        exact hfree x ((G.mem_neighborFinset y x).mpr hxy.symm) hx
      · simp only [Function.update_of_ne hxv, Function.update_of_ne hyv] at hx hy
        exact hprop hxy col hx hy
  · exact ⟨hprop, fun u hu ↦ Or.inr hu⟩

/-- Correctness of Algorithm 8 (`alg:one_shot`, sequential form): starting from any proper partial
coloring `χ₀`, `oneShotSequential` maintains partial properness and returns a subset `V'` of the
processed vertices `vs`. -/
theorem oneShotSequential_valid [Fintype V] [DecidableEq V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → κ)
    {χ₀ : V → Option κ} (hprop : IsPartialProperColoring G χ₀) (vs : List V) :
    let res := oneShotSequential G c χ₀ vs
    IsPartialProperColoring G res.1 ∧ ∀ u ∈ res.2, u ∈ vs := by
  suffices h : ∀ (l : List V) (st : (V → Option κ) × Finset V),
      IsPartialProperColoring G st.1 →
      let res := l.foldl (oneShotSequentialStep G c) st
      IsPartialProperColoring G res.1 ∧ ∀ u ∈ res.2, u ∈ l ∨ u ∈ st.2 by
    have h0 := h vs (χ₀, ∅) hprop
    exact ⟨h0.1, fun u hu ↦ (h0.2 u hu).resolve_right (Finset.notMem_empty u)⟩
  intro l
  induction l with
  | nil =>
    intro st hst
    exact ⟨hst, fun u hu ↦ Or.inr hu⟩
  | cons a t ih =>
    intro st hst
    have hstep := oneShotSequentialStep_valid G c st.2 hst a
    have htail := ih (oneShotSequentialStep G c st a) hstep.1
    refine ⟨htail.1, fun u hu ↦ ?_⟩
    rcases htail.2 u hu with hut | hus
    · exact Or.inl (List.mem_cons_of_mem a hut)
    · rcases hstep.2 u hus with rfl | hu0
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hu0

/-- The set of retained vertices $V'$ in simultaneous one-shot coloring: vertices whose tentative
color `c u` differs from the tentative color of every neighbor. -/
def oneShotRetained [Fintype V] [DecidableEq κ] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → κ) : Finset V :=
  Finset.univ.filter fun u ↦ ∀ w : V, G.Adj u w → c w ≠ c u

lemma mem_oneShotRetained_iff [Fintype V] [DecidableEq κ] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → κ} {u : V} :
    u ∈ oneShotRetained G c ↔ ∀ w : V, G.Adj u w → c w ≠ c u := by
  simp [oneShotRetained]

/-- The simultaneous one-shot partial coloring assigning `some (c u)` to retained vertices and
`none` to conflicting vertices. -/
def oneShotPartialColoring [Fintype V] [DecidableEq V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → κ) (u : V) : Option κ :=
  if u ∈ oneShotRetained G c then some (c u) else none

/-- Simultaneous one-shot coloring always produces a proper partial coloring. -/
theorem oneShotPartialColoring_valid [Fintype V] [DecidableEq V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → κ) :
    IsPartialProperColoring G (oneShotPartialColoring G c) := by
  intro u w huw col hu hw
  unfold oneShotPartialColoring at hu hw
  split_ifs at hu hw with hru hrw
  · simp only [Option.some.injEq] at hu hw
    exact (mem_oneShotRetained_iff.mp hru w huw) (hw.trans hu.symm)

/-- The surplus colors remaining available for vertex `v` after simultaneous one-shot coloring `c`:
colors in `Fin (Δ + 1)` not assigned to any retained neighbor of `v`. -/
def oneShotSurplusColors [Fintype V] [DecidableEq V] {Δ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin (Δ + 1)) (v : V) :
    Finset (Fin (Δ + 1)) :=
  Finset.univ \ (G.neighborFinset v ∩ oneShotRetained G c).image c

/-- Colors repeated by at least two retained neighbors of `v` after simultaneous one-shot
coloring. -/
def oneShotRepeatedColors [Fintype V] [DecidableEq V] {Δ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin (Δ + 1)) (v : V) :
    Finset (Fin (Δ + 1)) :=
  Finset.univ.filter fun col ↦
    2 ≤ #((G.neighborFinset v ∩ oneShotRetained G c).filter fun u ↦ c u = col)

/-- Every repeated color among retained neighbors of `v` creates an extra surplus color beyond
`(Δ + 1) - deg(v)`. -/
theorem card_oneShotSurplusColors_ge [Fintype V] [DecidableEq V] {Δ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin (Δ + 1)) (v : V)
    (hdeg : G.degree v ≤ Δ) :
    (Δ + 1 - G.degree v) + #(oneShotRepeatedColors G c v) ≤
      #(oneShotSurplusColors G c v) := by
  classical
  let S := G.neighborFinset v ∩ oneShotRetained G c
  let used := S.image c
  let rep := oneShotRepeatedColors G c v
  have hrep_sub : rep ⊆ used := by
    intro col hcol
    have h2 : 2 ≤ #(S.filter fun u ↦ c u = col) := by
      simpa [rep, oneShotRepeatedColors, S] using hcol
    have hne : (S.filter fun u ↦ c u = col).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne with ⟨u, hu⟩
    rw [Finset.mem_filter] at hu
    exact Finset.mem_image.mpr ⟨u, hu.1, hu.2⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := c) (s := S) (t := used)
    (fun u hu ↦ Finset.mem_image_of_mem c hu)
  have hsum_lb : ∑ col ∈ used, (1 + if col ∈ rep then 1 else 0) ≤
      ∑ col ∈ used, #(S.filter fun u ↦ c u = col) := by
    refine Finset.sum_le_sum fun col hcol ↦ ?_
    split_ifs with hr
    · have h2 : 2 ≤ #(S.filter fun u ↦ c u = col) := by
        simpa [rep, oneShotRepeatedColors, S] using hr
      omega
    · rcases Finset.mem_image.mp hcol with ⟨u, hu, rfl⟩
      have hpos : 0 < #(S.filter fun x ↦ c x = c u) :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
      omega
  have hsum_eval : ∑ col ∈ used, (1 + if col ∈ rep then 1 else 0) = #used + #rep := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hrep_sub]
    simp
  have hS_le : #S ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card Finset.inter_subset_left
  have hsurp : #(oneShotSurplusColors G c v) = (Δ + 1) - #used := by
    unfold oneShotSurplusColors
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hused_le : #used + #(oneShotRepeatedColors G c v) ≤ G.degree v := by
    rw [hsum_eval] at hsum_lb
    dsimp only [rep] at hsum_lb
    omega
  omega

/-- Elementary identity $2 \binom{n}{2} = n (n - 1)$. -/
private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      linarith

/-- Elementary exponential lower bound: $e^{-k} \le (1 - \frac{1}{\Delta + 1})^m$ whenever
$m \le k \cdot \Delta$. -/
private lemma exp_neg_le_one_sub_inv_pow (k Δ m : ℕ) (hm : m ≤ k * Δ) :
    Real.exp (-(k : ℝ)) ≤ (1 - 1 / (Δ + 1 : ℝ)) ^ m := by
  by_cases hΔ : Δ = 0
  · subst hΔ
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    simp [Real.exp_le_one_iff]
  · have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hΔ
    have hΔ1pos : (0 : ℝ) < (Δ + 1 : ℝ) := by positivity
    have hbase_eq : 1 - 1 / (Δ + 1 : ℝ) = (1 + 1 / (Δ : ℝ))⁻¹ := by
      field_simp
      ring
    have hbase_nonneg : 0 ≤ 1 - 1 / (Δ + 1 : ℝ) := by
      rw [hbase_eq]; positivity
    have hbase_le_one : 1 - 1 / (Δ + 1 : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / (Δ + 1 : ℝ) := by positivity
      linarith
    have hstep1 : (1 - 1 / (Δ + 1 : ℝ)) ^ (k * Δ) ≤ (1 - 1 / (Δ + 1 : ℝ)) ^ m :=
      pow_le_pow_of_le_one hbase_nonneg hbase_le_one hm
    have hexp1 : 1 + 1 / (Δ : ℝ) ≤ Real.exp (1 / (Δ : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (Δ : ℝ))]
    have hexp_pow : (1 + 1 / (Δ : ℝ)) ^ (k * Δ) ≤ Real.exp (k : ℝ) := by
      calc
        (1 + 1 / (Δ : ℝ)) ^ (k * Δ) ≤ (Real.exp (1 / (Δ : ℝ))) ^ (k * Δ) :=
          pow_le_pow_left₀ (by positivity) hexp1 _
        _ = Real.exp (((k * Δ : ℕ) : ℝ) * (1 / (Δ : ℝ))) := by
          rw [← Real.exp_nat_mul]
        _ = Real.exp (k : ℝ) := by
          congr 1
          push_cast
          field_simp
    have hstep2 : Real.exp (-(k : ℝ)) ≤ (1 - 1 / (Δ + 1 : ℝ)) ^ (k * Δ) := by
      rw [hbase_eq, inv_pow, Real.exp_neg]
      exact inv_anti₀ (by positivity) hexp_pow
    exact hstep2.trans hstep1

/-- Product cardinality helper: for disjoint finsets `A` and `B` of `V`, the number of functions
`c : V → Fin (Δ + 1)` pinned to a single color on `A` and avoiding one color on `B` is
`Δ ^ #B * (Δ + 1) ^ #(Finset.univ \ (A ∪ B))`. -/
private lemma card_piFinset_pin_avoid [Fintype V] [DecidableEq V] {Δ : ℕ}
    (A B : Finset V) (hAB : Disjoint A B) (col : Fin (Δ + 1)) :
    #(Fintype.piFinset fun z : V ↦
      if z ∈ A then ({col} : Finset (Fin (Δ + 1)))
      else if z ∈ B then Finset.univ.erase col
      else Finset.univ) =
    Δ ^ #B * (Δ + 1) ^ #(Finset.univ \ (A ∪ B)) := by
  classical
  rw [Fintype.card_piFinset]
  let f : V → ℕ := fun z ↦
    #(if z ∈ A then ({col} : Finset (Fin (Δ + 1)))
      else if z ∈ B then Finset.univ.erase col
      else Finset.univ)
  have hpart1 : (Finset.univ : Finset V) = (A ∪ B) ∪ (Finset.univ \ (A ∪ B)) := by
    ext z; simp
  have hdisj1 : Disjoint (A ∪ B) (Finset.univ \ (A ∪ B)) := Finset.disjoint_sdiff
  have hA : ∏ z ∈ A, f z = 1 := by
    refine Finset.prod_eq_one fun z hz ↦ ?_
    simp [f, hz]
  have hB : ∏ z ∈ B, f z = Δ ^ #B := by
    have hconst : ∀ z ∈ B, f z = Δ := fun z hz ↦ by
      have hzA : z ∉ A := Finset.disjoint_right.mp hAB hz
      simp [f, hzA, hz, Finset.card_erase_of_mem, Fintype.card_fin]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  have hC : ∏ z ∈ Finset.univ \ (A ∪ B), f z = (Δ + 1) ^ #(Finset.univ \ (A ∪ B)) := by
    have hconst : ∀ z ∈ Finset.univ \ (A ∪ B), f z = Δ + 1 := fun z hz ↦ by
      rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hz
      simp [f, hz.2.1, hz.2.2, Fintype.card_fin]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  calc
    ∏ z : V, f z = ∏ z ∈ (A ∪ B) ∪ (Finset.univ \ (A ∪ B)), f z := by rw [← hpart1]
    _ = ((∏ z ∈ A, f z) * ∏ z ∈ B, f z) * ∏ z ∈ Finset.univ \ (A ∪ B), f z := by
      rw [Finset.prod_union hdisj1, Finset.prod_union hAB]
    _ = Δ ^ #B * (Δ + 1) ^ #(Finset.univ \ (A ∪ B)) := by rw [hA, hB, hC, one_mul]

/-- Exact retention probability of a vertex `v` in simultaneous one-shot coloring:
$\Pr[v \in V'] = \left(1 - \frac{1}{\Delta + 1}\right)^{\deg(v)}$. -/
theorem oneShot_retentionProb_eq [Fintype V] [DecidableEq V] {Δ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((Cslib.Probability.PMF.uniformOfFintype (V → Fin (Δ + 1))).toOuterMeasure
      {c | v ∈ oneShotRetained G c}).toReal =
    (1 - 1 / (Δ + 1 : ℝ)) ^ G.degree v := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  let fiber : Fin (Δ + 1) → Finset (V → Fin (Δ + 1)) := fun col ↦
    Fintype.piFinset fun z ↦
      if z ∈ ({v} : Finset V) then {col}
      else if z ∈ G.neighborFinset v then Finset.univ.erase col
      else Finset.univ
  have hfilter_eq : (Finset.univ.filter fun c : V → Fin (Δ + 1) ↦
      c ∈ ({c | v ∈ oneShotRetained G c} : Set _)) = Finset.univ.biUnion fiber := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      mem_oneShotRetained_iff, Finset.mem_biUnion, fiber, Fintype.mem_piFinset]
    constructor
    · intro h
      refine ⟨c v, fun z ↦ ?_⟩
      split_ifs with hzv hzn
      · simp [Finset.mem_singleton.mp hzv]
      · exact Finset.mem_erase.mpr ⟨h z ((G.mem_neighborFinset v z).mp hzn), Finset.mem_univ _⟩
      · exact Finset.mem_univ _
    · rintro ⟨col, hcol⟩ w hvw
      have hv_eq : c v = col := by
        simpa using hcol v
      have hwn : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hvw
      have hne : w ≠ v := hvw.ne.symm
      have hw := hcol w
      simp only [Finset.mem_singleton, hne, ↓reduceIte, hwn, Finset.mem_erase,
        Finset.mem_univ, and_true] at hw
      rw [hv_eq]
      exact hw
  have hdisj_fib : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (Δ + 1))) fiber := by
    intro col₁ _ col₂ _ hne
    change Disjoint (fiber col₁) (fiber col₂)
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    have h1 : c v = col₁ := by simpa [fiber] using Fintype.mem_piFinset.mp hc₁ v
    have h2 : c v = col₂ := by simpa [fiber] using Fintype.mem_piFinset.mp hc₂ v
    exact hne (h1.symm.trans h2)
  have hdisj_vN : Disjoint ({v} : Finset V) (G.neighborFinset v) := by
    simp [Finset.disjoint_singleton_left]
  have hcard_fib : ∀ col : Fin (Δ + 1),
      #(fiber col) = Δ ^ G.degree v * (Δ + 1) ^ #(Finset.univ \ ({v} ∪ G.neighborFinset v)) := by
    intro col
    simpa [fiber, G.card_neighborFinset_eq_degree] using
      card_piFinset_pin_avoid ({v} : Finset V) (G.neighborFinset v) hdisj_vN col
  have hcard_total :
      #(Finset.univ.filter fun c : V → Fin (Δ + 1) ↦
          c ∈ ({c | v ∈ oneShotRetained G c} : Set _)) =
      (Δ + 1) * (Δ ^ G.degree v * (Δ + 1) ^ #(Finset.univ \ ({v} ∪ G.neighborFinset v))) := by
    rw [hfilter_eq, Finset.card_biUnion hdisj_fib]
    simp [hcard_fib, Fintype.card_fin]
  have hsum_V : 1 + G.degree v + #(Finset.univ \ ({v} ∪ G.neighborFinset v)) = Fintype.card V := by
    have hsub : {v} ∪ G.neighborFinset v ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_union_of_disjoint hdisj_vN, Finset.card_singleton,
      G.card_neighborFinset_eq_degree, Finset.card_univ] at h1
    omega
  rw [hcard_total, Fintype.card_fun, Fintype.card_fin]
  have hpos : (0 : ℝ) < (Δ + 1 : ℝ) := by positivity
  have hbase : 1 - 1 / (Δ + 1 : ℝ) = (Δ : ℝ) / (Δ + 1 : ℝ) := by
    field_simp
    ring
  rw [hbase, div_pow, ← hsum_V]
  push_cast
  have hpow : (Δ + 1 : ℝ) ^ (1 + G.degree v + #(Finset.univ \ ({v} ∪ G.neighborFinset v))) =
      (Δ + 1 : ℝ) * (Δ + 1 : ℝ) ^ G.degree v *
      (Δ + 1 : ℝ) ^ #(Finset.univ \ ({v} ∪ G.neighborFinset v)) := by
    rw [pow_add, pow_add, pow_one]
  rw [hpow]
  field_simp

/-- Constant-fraction retention in one-shot coloring (`arXiv:2601.07566`, Section 4): every vertex
of degree at most `Δ` is retained with probability at least $e^{-1}$. -/
theorem oneShot_retentionProb_ge [Fintype V] [DecidableEq V] {Δ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hdeg : G.degree v ≤ Δ) :
    Real.exp (-1) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (V → Fin (Δ + 1))).toOuterMeasure
        {c | v ∈ oneShotRetained G c}).toReal := by
  rw [oneShot_retentionProb_eq]
  simpa using exp_neg_le_one_sub_inv_pow 1 Δ (G.degree v) (by simpa using hdeg)

/-- The event that an unordered non-edge `p` in $N(v)$ receives color `col` on both endpoints
while no vertex in `(p.biUnion (fun u ↦ G.neighborFinset u) ∪ G.neighborFinset v) \ p` receives
`col`. -/
private def collisionEventPair [Fintype V] [DecidableEq V] {Δ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (p : Finset V) (col : Fin (Δ + 1)) :
    Finset (V → Fin (Δ + 1)) :=
  let forbid := ((p.biUnion fun u ↦ G.neighborFinset u) ∪ G.neighborFinset v) \ p
  Fintype.piFinset fun z ↦
    if z ∈ p then {col}
    else if z ∈ forbid then Finset.univ.erase col
    else Finset.univ

private lemma collisionEventPair_fiber_eq [Fintype V] [DecidableEq V] {Δ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} {p : Finset V} {col : Fin (Δ + 1)}
    (hp : p ∈ nbrNonEdgePairs G v) {c : V → Fin (Δ + 1)}
    (hc : c ∈ collisionEventPair G v p col) :
    (G.neighborFinset v ∩ oneShotRetained G c).filter (fun u ↦ c u = col) = p := by
  have hp_sub : p ⊆ G.neighborFinset v := (mem_nbrNonEdgePairs_iff.mp hp).1
  have hp_nonadj : ∀ a ∈ p, ∀ b ∈ p, ¬ G.Adj a b := (mem_nbrNonEdgePairs_iff.mp hp).2.2
  have hpi := Fintype.mem_piFinset.mp hc
  ext u
  simp only [Finset.mem_filter, Finset.mem_inter, mem_oneShotRetained_iff]
  constructor
  · rintro ⟨⟨hun, _⟩, hcu⟩
    by_contra hup
    have huf : u ∈ ((p.biUnion fun z ↦ G.neighborFinset z) ∪ G.neighborFinset v) \ p :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hun, hup⟩
    have hu := hpi u
    simp only [hup, ↓reduceIte, huf, Finset.mem_erase] at hu
    exact hu.1 hcu
  · intro hup
    have hcu : c u = col := by
      have hu := hpi u
      simpa [hup] using hu
    refine ⟨⟨hp_sub hup, fun w huw ↦ ?_⟩, hcu⟩
    have hwp : w ∉ p := fun hw ↦ hp_nonadj u hup w hw huw
    have hwf : w ∈ ((p.biUnion fun z ↦ G.neighborFinset z) ∪ G.neighborFinset v) \ p := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ?_, hwp⟩
      exact Finset.mem_biUnion.mpr ⟨u, hup, (G.mem_neighborFinset u w).mpr huw⟩
    have hw := hpi w
    simp only [hwp, ↓reduceIte, hwf, Finset.mem_erase] at hw
    rw [hcu]
    exact hw.1

/-- Expected number of surplus colors available to vertex `v` after simultaneous one-shot
coloring on `G` with `Δ + 1` colors. -/
noncomputable def oneShotExpectedSurplus [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (v : V) : ℝ :=
  (∑ c : V → Fin (Δ + 1), (#(oneShotSurplusColors G c v) : ℝ)) /
    (Fintype.card (V → Fin (Δ + 1)) : ℝ)

/-- Lower bound on the expected number of repeated colors among retained neighbors of `v`:
$\mathbb{E}[|\mathrm{Repeated}(v)|] \ge \frac{e^{-3}}{\Delta + 1} |\overline{E}(G[N(v)])|$. -/
theorem oneShot_expected_repeated_ge [Fintype V] [DecidableEq V] {Δ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ u : V, G.degree u ≤ Δ) (v : V) :
    Real.exp (-3) * (#(nbrNonEdgePairs G v) : ℝ) / (Δ + 1 : ℝ) ≤
      (∑ c : V → Fin (Δ + 1), (#(oneShotRepeatedColors G c v) : ℝ)) /
        (Fintype.card (V → Fin (Δ + 1)) : ℝ) := by
  classical
  have hsum_nat :
      ∑ col : Fin (Δ + 1), ∑ p ∈ nbrNonEdgePairs G v, #(collisionEventPair G v p col) ≤
      ∑ c : V → Fin (Δ + 1), #(oneShotRepeatedColors G c v) := by
    calc
      ∑ col : Fin (Δ + 1), ∑ p ∈ nbrNonEdgePairs G v, #(collisionEventPair G v p col)
          = ∑ col : Fin (Δ + 1),
              #((nbrNonEdgePairs G v).biUnion (collisionEventPair G v · col)) := by
            refine Finset.sum_congr rfl fun col _ ↦ (Finset.card_biUnion ?_).symm
            intro p₁ hp₁ p₂ hp₂ hne
            change Disjoint (collisionEventPair G v p₁ col) (collisionEventPair G v p₂ col)
            rw [Finset.disjoint_left]
            intro c hc₁ hc₂
            have e1 := collisionEventPair_fiber_eq G hp₁ hc₁
            have e2 := collisionEventPair_fiber_eq G hp₂ hc₂
            exact hne (e1.symm.trans e2)
      _ ≤ ∑ col : Fin (Δ + 1),
            #(Finset.univ.filter fun c : V → Fin (Δ + 1) ↦ col ∈ oneShotRepeatedColors G c v) := by
            refine Finset.sum_le_sum fun col _ ↦ Finset.card_le_card fun c hc ↦ ?_
            rcases Finset.mem_biUnion.mp hc with ⟨p, hp, hcp⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ c, ?_⟩
            rw [oneShotRepeatedColors, Finset.mem_filter]
            refine ⟨Finset.mem_univ col, ?_⟩
            rw [collisionEventPair_fiber_eq G hp hcp, (mem_nbrNonEdgePairs_iff.mp hp).2.1]
      _ = ∑ c : V → Fin (Δ + 1), #(oneShotRepeatedColors G c v) := by
            simp_rw [Finset.card_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            simp
  have hterm_lb : ∀ (col : Fin (Δ + 1)) (p : Finset V), p ∈ nbrNonEdgePairs G v →
      Real.exp (-3) / (Δ + 1 : ℝ) ^ 2 ≤
        (#(collisionEventPair G v p col) : ℝ) / (Fintype.card (V → Fin (Δ + 1)) : ℝ) := by
    intro col p hp
    let forbid := ((p.biUnion fun u ↦ G.neighborFinset u) ∪ G.neighborFinset v) \ p
    have hp2 : #p = 2 := (mem_nbrNonEdgePairs_iff.mp hp).2.1
    have hdisj : Disjoint p forbid := Finset.disjoint_sdiff
    have hcard_ev : #(collisionEventPair G v p col) =
        Δ ^ #forbid * (Δ + 1) ^ #(Finset.univ \ (p ∪ forbid)) :=
      card_piFinset_pin_avoid p forbid hdisj col
    have hforbid_le : #forbid ≤ 3 * Δ := by
      have h1 : #forbid ≤ #((p.biUnion fun u ↦ G.neighborFinset u) ∪ G.neighborFinset v) :=
        Finset.card_le_card Finset.sdiff_subset
      have h2 : #((p.biUnion fun u ↦ G.neighborFinset u) ∪ G.neighborFinset v) ≤
          #(p.biUnion fun u ↦ G.neighborFinset u) + #(G.neighborFinset v) :=
        Finset.card_union_le _ _
      have h3 : #(p.biUnion fun u ↦ G.neighborFinset u) ≤ ∑ u ∈ p, #(G.neighborFinset u) :=
        Finset.card_biUnion_le
      have h4 : ∑ u ∈ p, #(G.neighborFinset u) ≤ ∑ _u ∈ p, Δ := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [G.card_neighborFinset_eq_degree]
        exact hdeg u
      have h5 : ∑ _u ∈ p, Δ = 2 * Δ := by
        rw [Finset.sum_const, hp2, smul_eq_mul]
      have h6 : #(G.neighborFinset v) ≤ Δ := by
        rw [G.card_neighborFinset_eq_degree]
        exact hdeg v
      omega
    have hsum_V : 2 + #forbid + #(Finset.univ \ (p ∪ forbid)) = Fintype.card V := by
      have hsub : p ∪ forbid ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hp2, Finset.card_univ] at h1
      omega
    have hratio : (#(collisionEventPair G v p col) : ℝ) / (Fintype.card (V → Fin (Δ + 1)) : ℝ) =
        (1 - 1 / (Δ + 1 : ℝ)) ^ #forbid / (Δ + 1 : ℝ) ^ 2 := by
      rw [hcard_ev, Fintype.card_fun, Fintype.card_fin, ← hsum_V]
      have hpos : (0 : ℝ) < (Δ + 1 : ℝ) := by positivity
      have hbase : 1 - 1 / (Δ + 1 : ℝ) = (Δ : ℝ) / (Δ + 1 : ℝ) := by
        field_simp
        ring
      rw [hbase, div_pow]
      push_cast
      have hpow : (Δ + 1 : ℝ) ^ (2 + #forbid + #(Finset.univ \ (p ∪ forbid))) =
          (Δ + 1 : ℝ) ^ 2 * (Δ + 1 : ℝ) ^ #forbid *
          (Δ + 1 : ℝ) ^ #(Finset.univ \ (p ∪ forbid)) := by
        rw [pow_add, pow_add]
      rw [hpow]
      field_simp
    rw [hratio]
    exact div_le_div_of_nonneg_right (exp_neg_le_one_sub_inv_pow 3 Δ #forbid hforbid_le)
      (by positivity)
  have hsum_R :
      (∑ col : Fin (Δ + 1), ∑ p ∈ nbrNonEdgePairs G v,
        (#(collisionEventPair G v p col) : ℝ)) / (Fintype.card (V → Fin (Δ + 1)) : ℝ) ≤
      (∑ c : V → Fin (Δ + 1), (#(oneShotRepeatedColors G c v) : ℝ)) /
        (Fintype.card (V → Fin (Δ + 1)) : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast hsum_nat
  have hlb_sum :
      Real.exp (-3) * (#(nbrNonEdgePairs G v) : ℝ) / (Δ + 1 : ℝ) ≤
      (∑ col : Fin (Δ + 1), ∑ p ∈ nbrNonEdgePairs G v,
        (#(collisionEventPair G v p col) : ℝ)) / (Fintype.card (V → Fin (Δ + 1)) : ℝ) := by
    rw [Finset.sum_div]
    simp_rw [Finset.sum_div]
    calc
      Real.exp (-3) * (#(nbrNonEdgePairs G v) : ℝ) / (Δ + 1 : ℝ)
          = ∑ _col : Fin (Δ + 1), ∑ _p ∈ nbrNonEdgePairs G v,
              (Real.exp (-3) / (Δ + 1 : ℝ) ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hpos : (0 : ℝ) < (Δ + 1 : ℝ) := by positivity
            push_cast
            field_simp
      _ ≤ ∑ col : Fin (Δ + 1), ∑ p ∈ nbrNonEdgePairs G v,
            (#(collisionEventPair G v p col) : ℝ) / (Fintype.card (V → Fin (Δ + 1)) : ℝ) := by
            refine Finset.sum_le_sum fun col _ ↦ Finset.sum_le_sum fun p hp ↦ ?_
            exact hterm_lb col p hp
  exact hlb_sum.trans hsum_R

/-- Unconditional $\Omega(\epsilon^2 \Delta)$ expected surplus theorem for Algorithm 8
(`alg:one_shot`, `arXiv:2601.07566`, Section 4): after simultaneous one-shot coloring on a graph
of maximum degree at most `Δ`, every `ε`-sparse vertex `v` has expected surplus at least
$e^{-3} \epsilon^2 \binom{\Delta}{2} / (\Delta + 1)$. -/
theorem oneShot_expected_surplus_ge [Fintype V] [DecidableEq V] {Δ : ℕ} {ε : ℝ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ u : V, G.degree u ≤ Δ) (v : V) (hsparse : IsSparseVertex G Δ ε v) :
    Real.exp (-3) * ε ^ 2 * (Δ.choose 2 : ℝ) / (Δ + 1 : ℝ) ≤
      oneShotExpectedSurplus G Δ v := by
  have hdegv : G.degree v ≤ Δ := hdeg v
  have hcard_pos : (0 : ℝ) < (Fintype.card (V → Fin (Δ + 1)) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    positivity
  have hpw : ∀ c : V → Fin (Δ + 1),
      ((Δ - G.degree v : ℕ) : ℝ) + (#(oneShotRepeatedColors G c v) : ℝ) ≤
        (#(oneShotSurplusColors G c v) : ℝ) := by
    intro c
    have hnat := card_oneShotSurplusColors_ge G c v hdegv
    have hnat' : (Δ - G.degree v) + #(oneShotRepeatedColors G c v) ≤
        #(oneShotSurplusColors G c v) := by omega
    exact_mod_cast hnat'
  have havg : ((Δ - G.degree v : ℕ) : ℝ) +
      (∑ c : V → Fin (Δ + 1), (#(oneShotRepeatedColors G c v) : ℝ)) /
        (Fintype.card (V → Fin (Δ + 1)) : ℝ) ≤
      oneShotExpectedSurplus G Δ v := by
    unfold oneShotExpectedSurplus
    have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ hpw c
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hcard_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hcard_pos.ne'] at hdiv
    exact hdiv
  have hrep := oneShot_expected_repeated_ge G hdeg v
  have hcoeff_le : Real.exp (-3) * (Δ : ℝ) / (Δ + 1 : ℝ) ≤ 1 := by
    have hexp : Real.exp (-3) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hΔle : (Δ : ℝ) ≤ (Δ + 1 : ℝ) := by linarith
    have hpos : (0 : ℝ) < (Δ + 1 : ℝ) := by positivity
    rw [div_le_one hpos]
    calc
      Real.exp (-3) * (Δ : ℝ) ≤ 1 * (Δ : ℝ) := mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = (Δ : ℝ) := one_mul _
      _ ≤ (Δ + 1 : ℝ) := hΔle
  have hchoose_diff : (Δ.choose 2 : ℝ) - ((G.degree v).choose 2 : ℝ) ≤
      (Δ : ℝ) * ((Δ - G.degree v : ℕ) : ℝ) := by
    have hnat : Δ.choose 2 - (G.degree v).choose 2 ≤ Δ * (Δ - G.degree v) := by
      have h1 : 2 * Δ.choose 2 = Δ * (Δ - 1) := two_mul_choose_two Δ
      have h2 : 2 * (G.degree v).choose 2 = G.degree v * (G.degree v - 1) :=
        two_mul_choose_two (G.degree v)
      have h3 : (G.degree v).choose 2 ≤ Δ.choose 2 := Nat.choose_le_choose 2 hdegv
      have h4 : 2 * (Δ.choose 2 - (G.degree v).choose 2) ≤ 2 * (Δ * (Δ - G.degree v)) := by
        zify [hdegv, h3]
        have h1z : (2 * Δ.choose 2 : ℤ) = (Δ : ℤ) * ((Δ : ℤ) - 1) := by
          cases Δ with
          | zero => simp
          | succ n =>
            simp only [Nat.add_sub_cancel] at h1
            have h1' : (2 * (n + 1).choose 2 : ℤ) = (((n + 1) * n : ℕ) : ℤ) := by exact_mod_cast h1
            push_cast at h1' ⊢
            linarith
        have h2z : (2 * (G.degree v).choose 2 : ℤ) =
            (G.degree v : ℤ) * ((G.degree v : ℤ) - 1) := by
          cases hdv : G.degree v with
          | zero => simp
          | succ m =>
            rw [hdv, Nat.add_sub_cancel] at h2
            have h2' : (2 * (m + 1).choose 2 : ℤ) = (((m + 1) * m : ℕ) : ℤ) := by exact_mod_cast h2
            push_cast at h2' ⊢
            linarith
        have hd_le_z : (G.degree v : ℤ) ≤ (Δ : ℤ) := by exact_mod_cast hdegv
        nlinarith
      omega
    have hle_choose : (G.degree v).choose 2 ≤ Δ.choose 2 := Nat.choose_le_choose 2 hdegv
    have hnatR : ((Δ.choose 2 - (G.degree v).choose 2 : ℕ) : ℝ) ≤
        ((Δ * (Δ - G.degree v) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub hle_choose, Nat.cast_mul] at hnatR
    exact hnatR
  have hpart : (#(nbrEdgePairs G v) : ℝ) + (#(nbrNonEdgePairs G v) : ℝ) =
      ((G.degree v).choose 2 : ℝ) := by
    exact_mod_cast card_nbrEdgePairs_add_nonEdgePairs G v
  have hcomb : ε ^ 2 * (Δ.choose 2 : ℝ) ≤
      (Δ : ℝ) * ((Δ - G.degree v : ℕ) : ℝ) + (#(nbrNonEdgePairs G v) : ℝ) := by
    have hsp : (#(nbrEdgePairs G v) : ℝ) ≤ (1 - ε ^ 2) * (Δ.choose 2 : ℝ) := hsparse
    linarith
  have hmain : Real.exp (-3) * ε ^ 2 * (Δ.choose 2 : ℝ) / (Δ + 1 : ℝ) ≤
      ((Δ - G.degree v : ℕ) : ℝ) +
        Real.exp (-3) * (#(nbrNonEdgePairs G v) : ℝ) / (Δ + 1 : ℝ) := by
    have hpos : (0 : ℝ) < (Δ + 1 : ℝ) := by positivity
    have hscaled : Real.exp (-3) * (ε ^ 2 * (Δ.choose 2 : ℝ)) / (Δ + 1 : ℝ) ≤
        Real.exp (-3) * ((Δ : ℝ) * ((Δ - G.degree v : ℕ) : ℝ) +
          (#(nbrNonEdgePairs G v) : ℝ)) / (Δ + 1 : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hpos.le
      exact mul_le_mul_of_nonneg_left hcomb (Real.exp_pos _).le
    have hterm1 : Real.exp (-3) * (Δ : ℝ) / (Δ + 1 : ℝ) * ((Δ - G.degree v : ℕ) : ℝ) ≤
        ((Δ - G.degree v : ℕ) : ℝ) := by
      calc
        Real.exp (-3) * (Δ : ℝ) / (Δ + 1 : ℝ) * ((Δ - G.degree v : ℕ) : ℝ)
            ≤ 1 * ((Δ - G.degree v : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
        _ = ((Δ - G.degree v : ℕ) : ℝ) := one_mul _
    calc
      Real.exp (-3) * ε ^ 2 * (Δ.choose 2 : ℝ) / (Δ + 1 : ℝ)
          = Real.exp (-3) * (ε ^ 2 * (Δ.choose 2 : ℝ)) / (Δ + 1 : ℝ) := by ring
      _ ≤ Real.exp (-3) * ((Δ : ℝ) * ((Δ - G.degree v : ℕ) : ℝ) +
            (#(nbrNonEdgePairs G v) : ℝ)) / (Δ + 1 : ℝ) := hscaled
      _ = Real.exp (-3) * (Δ : ℝ) / (Δ + 1 : ℝ) * ((Δ - G.degree v : ℕ) : ℝ) +
            Real.exp (-3) * (#(nbrNonEdgePairs G v) : ℝ) / (Δ + 1 : ℝ) := by ring
      _ ≤ ((Δ - G.degree v : ℕ) : ℝ) +
            Real.exp (-3) * (#(nbrNonEdgePairs G v) : ℝ) / (Δ + 1 : ℝ) := by linarith
  linarith

/-- Explicit linear form of `oneShot_expected_surplus_ge`: for every $\Delta \ge 2$, an
$\epsilon$-sparse vertex has expected surplus at least $\frac{e^{-3}}{6} \epsilon^2 \Delta$. -/
theorem oneShot_expected_surplus_linear_ge [Fintype V] [DecidableEq V] {Δ : ℕ} {ε : ℝ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : 2 ≤ Δ)
    (hdeg : ∀ u : V, G.degree u ≤ Δ) (v : V) (hsparse : IsSparseVertex G Δ ε v) :
    (Real.exp (-3) / 6) * ε ^ 2 * (Δ : ℝ) ≤ oneShotExpectedSurplus G Δ v := by
  have h1 := oneShot_expected_surplus_ge G hdeg v hsparse
  have hchoose : (Δ.choose 2 : ℝ) = (Δ : ℝ) * ((Δ : ℝ) - 1) / 2 := by
    have h2 : 2 * Δ.choose 2 = Δ * (Δ - 1) := two_mul_choose_two Δ
    have h2R : (2 : ℝ) * (Δ.choose 2 : ℝ) = (Δ : ℝ) * ((Δ - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one] at h2R
    linarith
  have hΔR : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hfrac : (1 / 3 : ℝ) ≤ ((Δ : ℝ) - 1) / ((Δ : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hstep : (Real.exp (-3) / 6) * ε ^ 2 * (Δ : ℝ) ≤
      Real.exp (-3) * ε ^ 2 * (Δ.choose 2 : ℝ) / (Δ + 1 : ℝ) := by
    rw [hchoose]
    have hrewrite : Real.exp (-3) * ε ^ 2 * ((Δ : ℝ) * ((Δ : ℝ) - 1) / 2) / ((Δ : ℝ) + 1) =
        (Real.exp (-3) / 2 * ε ^ 2 * (Δ : ℝ)) * (((Δ : ℝ) - 1) / ((Δ : ℝ) + 1)) := by
      ring
    rw [hrewrite]
    have hnonneg : 0 ≤ Real.exp (-3) / 2 * ε ^ 2 * (Δ : ℝ) := by positivity
    calc
      (Real.exp (-3) / 6) * ε ^ 2 * (Δ : ℝ)
          = (Real.exp (-3) / 2 * ε ^ 2 * (Δ : ℝ)) * (1 / 3) := by ring
      _ ≤ (Real.exp (-3) / 2 * ε ^ 2 * (Δ : ℝ)) * (((Δ : ℝ) - 1) / ((Δ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hfrac hnonneg
  exact hstep.trans h1

/-- Recoloring a single vertex `u` removes at most one color from `blankColors G χ v`. -/
theorem card_blankColors_update_ge [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → κ) (v u : V) (c : κ) :
    #(blankColors G χ v) - 1 ≤ #(blankColors G (Function.update χ u c) v) := by
  have hsub : blankColors G χ v \ {c} ⊆ blankColors G (Function.update χ u c) v := by
    intro col hcol
    rw [Finset.mem_sdiff, Finset.mem_singleton, mem_blankColors_iff] at hcol
    rw [mem_blankColors_iff]
    intro w hvw
    by_cases hwu : w = u
    · subst hwu
      rw [Function.update_self]
      exact Ne.symm hcol.2
    · rw [Function.update_of_ne hwu]
      exact hcol.1 w hvw
  have h1 : #(blankColors G χ v \ {c}) ≤ #(blankColors G (Function.update χ u c) v) :=
    Finset.card_le_card hsub
  have h2 : #(blankColors G χ v) - 1 ≤ #(blankColors G χ v \ {c}) := by
    have hcov : blankColors G χ v ⊆ (blankColors G χ v \ {c}) ∪ {c} := by
      intro x hx
      by_cases hxc : x = c
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hxc)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_singleton.mpr hxc⟩)
    have hle1 := Finset.card_le_card hcov
    have hle2 := Finset.card_union_le (blankColors G χ v \ {c}) ({c} : Finset κ)
    simp only [Finset.card_singleton] at hle2
    omega
  exact h2.trans h1

/-- Applying a batch of `updates : List (V × κ)` single-vertex recolorings starting from `χ₀`. -/
def applyRecolorBatch [DecidableEq V] (χ₀ : V → κ) (updates : List (V × κ)) : V → κ :=
  updates.foldl (fun χ uc ↦ Function.update χ uc.1 uc.2) χ₀

/-- Batch surplus maintenance (`arXiv:2601.07566`, Section 4): after a batch of `updates.length`
single-vertex recolorings, every vertex `v` loses at most `updates.length` blank colors. -/
theorem surplus_after_batch_updates [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ₀ : V → κ) (updates : List (V × κ)) (v : V) :
    #(blankColors G χ₀ v) - updates.length ≤
      #(blankColors G (applyRecolorBatch χ₀ updates) v) := by
  induction updates generalizing χ₀ with
  | nil =>
    simp [applyRecolorBatch]
  | cons uc rest ih =>
    simp only [applyRecolorBatch, List.foldl_cons, List.length_cons]
    have hstep := card_blankColors_update_ge G χ₀ v uc.1 uc.2
    have hrest := ih (Function.update χ₀ uc.1 uc.2)
    dsimp only [applyRecolorBatch] at hrest
    omega

/-- Uniform random sampling hit probability for sparse vertices (`arXiv:2601.07566`, Section 4):
if vertex `v` has at least $c_0 \epsilon^2 \Delta$ blank colors, a uniformly random color from
`Fin (Δ + 1)` is valid for `v` with probability at least
$\frac{c_0 \epsilon^2 \Delta}{\Delta + 1} = \Omega(\epsilon^2)$. -/
theorem sparse_uniform_sample_hitProb_ge [Fintype V] {Δ : ℕ} {c₀ ε : ℝ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → Fin (Δ + 1)) (v : V)
    (hsurp : c₀ * ε ^ 2 * (Δ : ℝ) ≤ (#(blankColors G χ v) : ℝ)) :
    c₀ * ε ^ 2 * (Δ : ℝ) / (Δ + 1 : ℝ) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Fin (Δ + 1))).toOuterMeasure
        {c | c ∈ blankColors G χ v}).toReal := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_fin]
  have hfilt : (Finset.univ.filter fun c : Fin (Δ + 1) ↦
      c ∈ ({c | c ∈ blankColors G χ v} : Set _)) = blankColors G χ v := by
    ext c; simp
  rw [hfilt]
  push_cast
  exact div_le_div_of_nonneg_right hsurp (by positivity)

end Papers.arxiv_2601_07566
