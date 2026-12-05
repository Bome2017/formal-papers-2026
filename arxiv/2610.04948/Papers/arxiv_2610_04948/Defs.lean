module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hritiz Gogoi, "Social Optimality Does Not
   Imply Coalitional Stability in Unweighted Max-k-Cut Games", arXiv:2610.04948,
   https://arxiv.org/abs/2610.04948. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import PaperLib.Optimization.GameTheory.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Unweighted Max-k-Cut Games: Definitions and Foundational Identities

This module formalizes the game-theoretic model, equilibrium concepts, induced conflict counts,
and elementary double-counting and unilateral-deviation identities for unweighted Max-$k$-Cut
games on finite simple graphs.

## Main declarations

- `Papers.arxiv_2610_04948.isBichromaticEdge`,
  `Papers.arxiv_2610_04948.isMonochromaticEdge`: predicates testing whether the endpoints of an
  unordered vertex pair receive distinct or equal colors under a coloring.
- `Papers.arxiv_2610_04948.playerUtility`,
  `Papers.arxiv_2610_04948.colorNeighborCount`: individual player utility (number of neighbors
  with a different color) and color-specific neighbor count.
- `Papers.arxiv_2610_04948.cutValue`,
  `Papers.arxiv_2610_04948.monoEdgeCount`: global count of bichromatic and monochromatic edges.
- `Papers.arxiv_2610_04948.inducedEdgeCount`,
  `Papers.arxiv_2610_04948.inducedMonoEdgeCount`: edge count and internal monochromatic edge
  count of the subgraph induced by a vertex subset.
- `Papers.arxiv_2610_04948.IsOptimalColoring`,
  `Papers.arxiv_2610_04948.IsNashEquilibrium`,
  `Papers.arxiv_2610_04948.IsStrongDeviation`,
  `Papers.arxiv_2610_04948.IsStrongEquilibrium`,
  `Papers.arxiv_2610_04948.IsRStrongEquilibrium`,
  `Papers.arxiv_2610_04948.OptimalColoringImpliesStrongEquilibrium`: solution concepts and the
  conjecture asserting that every optimal $k$-coloring ($k \ge 3$) is a strong equilibrium.
- `Papers.arxiv_2610_04948.cutValue_add_monoEdgeCount`,
  `Papers.arxiv_2610_04948.sum_playerUtility_eq_two_mul_cutValue`,
  `Papers.arxiv_2610_04948.isOptimalColoring_iff_forall_sum_playerUtility_le`,
  `Papers.arxiv_2610_04948.isNashEquilibrium_iff_gameTheory`,
  `Papers.arxiv_2610_04948.cutValue_update_sub_cutValue`,
  `Papers.arxiv_2610_04948.IsOptimalColoring.isNashEquilibrium`,
  `Papers.arxiv_2610_04948.inducedMonoEdgeCount_univ`: foundational counting, social-welfare
  optimality, Nash equilibrium bridge, and unilateral recoloring identities.

## Source correspondence

- Section 1: definitions of player utility $u_v(\sigma)$, cut value
  $\mathcal{C}(\sigma)$, color-neighbor count $m_v(c;\rho)$, monochromatic edge count $M(\rho)$,
  optimal colorings, Nash equilibria, strong deviations, strong equilibria, $r$-strong equilibria,
  the conjecture, the handshaking identity
  $\sum_{v \in V} u_v(\sigma) = 2\mathcal{C}(\sigma)$, and the unilateral recoloring identity
  showing that every optimal coloring is a Nash equilibrium.
- Section 3: definitions of induced conflict count $M_S(\rho)$
  and induced edge count $e(S)$, with $M_V(\rho) = M(\rho)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_04948

open scoped Finset

section EdgePredicates

variable {V κ : Type*}

/-- An unordered pair of vertices is bichromatic under `σ` if its endpoints have distinct
colors. -/
def isBichromaticEdge (_G : SimpleGraph V) (σ : V → κ) (e : Sym2 V) : Prop :=
  Sym2.lift ⟨fun u v ↦ σ u ≠ σ v, fun _ _ ↦ propext ne_comm⟩ e

/-- An unordered pair of vertices is monochromatic under `σ` if its endpoints have the same
color. -/
def isMonochromaticEdge (_G : SimpleGraph V) (σ : V → κ) (e : Sym2 V) : Prop :=
  Sym2.lift ⟨fun u v ↦ σ u = σ v, fun _ _ ↦ propext eq_comm⟩ e

/-- Decidability of `isBichromaticEdge` when the color type has decidable equality. -/
instance instDecidablePredIsBichromaticEdge [DecidableEq κ] (G : SimpleGraph V) (σ : V → κ) :
    DecidablePred (isBichromaticEdge G σ) := fun e ↦
  Quot.recOnSubsingleton e fun p ↦ decidable_of_iff (σ p.1 ≠ σ p.2) Iff.rfl

/-- Decidability of `isMonochromaticEdge` when the color type has decidable equality. -/
instance instDecidablePredIsMonochromaticEdge [DecidableEq κ] (G : SimpleGraph V) (σ : V → κ) :
    DecidablePred (isMonochromaticEdge G σ) := fun e ↦
  Quot.recOnSubsingleton e fun p ↦ decidable_of_iff (σ p.1 = σ p.2) Iff.rfl

@[simp]
theorem isBichromaticEdge_sdiff (G : SimpleGraph V) (σ : V → κ) (u v : V) :
    isBichromaticEdge G σ s(u, v) ↔ σ u ≠ σ v :=
  Iff.rfl

@[simp]
theorem isMonochromaticEdge_sdiff (G : SimpleGraph V) (σ : V → κ) (u v : V) :
    isMonochromaticEdge G σ s(u, v) ↔ σ u = σ v :=
  Iff.rfl

@[simp]
theorem not_isBichromaticEdge_iff (G : SimpleGraph V) (σ : V → κ) (e : Sym2 V) :
    ¬ isBichromaticEdge G σ e ↔ isMonochromaticEdge G σ e := by
  induction e using Sym2.ind
  simp

@[simp]
theorem not_isMonochromaticEdge_iff (G : SimpleGraph V) (σ : V → κ) (e : Sym2 V) :
    ¬ isMonochromaticEdge G σ e ↔ isBichromaticEdge G σ e := by
  induction e using Sym2.ind
  simp

end EdgePredicates

section GameDefinitions

variable {V : Type*} (G : SimpleGraph V)

/-- The utility `u_v(σ)` of player `v` in the unweighted Max-`k`-Cut game on `G`, defined as the
number of neighbors of `v` assigned a color different from `σ v`. -/
def playerUtility [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) (v : V) : ℕ :=
  #((G.neighborFinset v).filter fun u ↦ σ u ≠ σ v)

/-- Unfolding lemma for `playerUtility`. -/
theorem playerUtility_def [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) (v : V) :
    playerUtility G σ v = #((G.neighborFinset v).filter fun u ↦ σ u ≠ σ v) :=
  rfl

/-- The number `m_v(c; σ)` of neighbors of `v` in `G` assigned color `c` under `σ`. -/
def colorNeighborCount [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) (v : V) (c : κ) : ℕ :=
  #((G.neighborFinset v).filter fun u ↦ σ u = c)

/-- Unfolding lemma for `colorNeighborCount`. -/
theorem colorNeighborCount_def [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) (v : V) (c : κ) :
    colorNeighborCount G σ v c = #((G.neighborFinset v).filter fun u ↦ σ u = c) :=
  rfl

/-- The cut value `C(σ)`, defined as the number of bichromatic edges of `G` under `σ`. -/
def cutValue [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) : ℕ :=
  #(G.edgeFinset.filter (isBichromaticEdge G σ))

/-- Unfolding lemma for `cutValue`. -/
theorem cutValue_def [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) :
    cutValue G σ = #(G.edgeFinset.filter (isBichromaticEdge G σ)) :=
  rfl

/-- The total number `M(σ)` of monochromatic edges of `G` under `σ`. -/
def monoEdgeCount [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) : ℕ :=
  #(G.edgeFinset.filter (isMonochromaticEdge G σ))

/-- Unfolding lemma for `monoEdgeCount`. -/
theorem monoEdgeCount_def [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) :
    monoEdgeCount G σ = #(G.edgeFinset.filter (isMonochromaticEdge G σ)) :=
  rfl

/-- The number `e(S)` of edges in the subgraph of `G` induced by a finite vertex subset `S`. -/
def inducedEdgeCount [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  #(G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S)

/-- Unfolding lemma for `inducedEdgeCount`. -/
theorem inducedEdgeCount_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    inducedEdgeCount G S = #(G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S) :=
  rfl

/-- The number `M_S(σ)` of monochromatic edges inside the subgraph of `G` induced by `S`. -/
def inducedMonoEdgeCount [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {κ : Type*}
    [DecidableEq κ] (S : Finset V) (σ : V → κ) : ℕ :=
  #(G.edgeFinset.filter fun e ↦ (∀ v ∈ e, v ∈ S) ∧ isMonochromaticEdge G σ e)

/-- Unfolding lemma for `inducedMonoEdgeCount`. -/
theorem inducedMonoEdgeCount_def [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {κ : Type*}
    [DecidableEq κ] (S : Finset V) (σ : V → κ) :
    inducedMonoEdgeCount G S σ =
      #(G.edgeFinset.filter fun e ↦ (∀ v ∈ e, v ∈ S) ∧ isMonochromaticEdge G σ e) :=
  rfl

/-- A `k`-coloring `σ` is optimal if it maximizes the cut value among all `k`-colorings of `G`. -/
def IsOptimalColoring [Fintype V] [DecidableRel G.Adj]
    (k : ℕ) (σ : V → Fin k) : Prop :=
  ∀ τ : V → Fin k, cutValue G τ ≤ cutValue G σ

@[simp]
theorem isOptimalColoring_iff [Fintype V] [DecidableRel G.Adj]
    (k : ℕ) (σ : V → Fin k) :
    IsOptimalColoring G k σ ↔ ∀ τ : V → Fin k, cutValue G τ ≤ cutValue G σ :=
  Iff.rfl

/-- A coloring `σ` is a Nash equilibrium if no single vertex can strictly increase its utility by
unilaterally changing its color. -/
def IsNashEquilibrium [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) : Prop :=
  ∀ (v : V) (c : κ), playerUtility G (Function.update σ v c) v ≤ playerUtility G σ v

@[simp]
theorem isNashEquilibrium_iff [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) :
    IsNashEquilibrium G σ ↔
      ∀ (v : V) (c : κ), playerUtility G (Function.update σ v c) v ≤ playerUtility G σ v :=
  Iff.rfl

/-- `IsNashEquilibrium G σ` coincides with the strategic-form pure Nash equilibrium predicate
`GameTheory.IsNashEquilibrium (fun v τ ↦ playerUtility G τ v) σ`. -/
theorem isNashEquilibrium_iff_gameTheory [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) :
    IsNashEquilibrium G σ ↔ GameTheory.IsNashEquilibrium (fun v τ ↦ playerUtility G τ v) σ :=
  Iff.rfl

/-- A pair `(S, τ)` is a strong deviation from `σ` if `S` is nonempty, `τ` agrees with `σ` outside
`S`, and every member of `S` changes its color and strictly increases its utility. -/
def IsStrongDeviation [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) (S : Finset V) (τ : V → κ) : Prop :=
  S.Nonempty ∧ (∀ v, v ∉ S → τ v = σ v) ∧
    (∀ v, v ∈ S → τ v ≠ σ v ∧ playerUtility G σ v < playerUtility G τ v)

@[simp]
theorem isStrongDeviation_iff [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) (S : Finset V) (τ : V → κ) :
    IsStrongDeviation G σ S τ ↔
      S.Nonempty ∧ (∀ v, v ∉ S → τ v = σ v) ∧
        (∀ v, v ∈ S → τ v ≠ σ v ∧ playerUtility G σ v < playerUtility G τ v) :=
  Iff.rfl

/-- A coloring `σ` is a strong equilibrium if it admits no strong deviation. -/
def IsStrongEquilibrium [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) : Prop :=
  ∀ (S : Finset V) (τ : V → κ), ¬ IsStrongDeviation G σ S τ

@[simp]
theorem isStrongEquilibrium_iff [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) :
    IsStrongEquilibrium G σ ↔ ∀ (S : Finset V) (τ : V → κ), ¬ IsStrongDeviation G σ S τ :=
  Iff.rfl

/-- A coloring `σ` is an `r`-strong equilibrium if it admits no strong deviation by a coalition of
size at most `r`. -/
def IsRStrongEquilibrium [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (r : ℕ) (σ : V → κ) : Prop :=
  ∀ (S : Finset V) (τ : V → κ), S.card ≤ r → ¬ IsStrongDeviation G σ S τ

@[simp]
theorem isRStrongEquilibrium_iff [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (r : ℕ) (σ : V → κ) :
    IsRStrongEquilibrium G r σ ↔
      ∀ (S : Finset V) (τ : V → κ), S.card ≤ r → ¬ IsStrongDeviation G σ S τ :=
  Iff.rfl

end GameDefinitions

/-- The literature conjecture asserting that for every finite simple unweighted graph `G` and
every integer `k ≥ 3`, every optimal `k`-coloring of the Max-`k`-Cut game on `(G, k)` is a
strong equilibrium. -/
def OptimalColoringImpliesStrongEquilibrium : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : V → Fin k), IsOptimalColoring G k σ → IsStrongEquilibrium G σ

@[simp]
theorem optimalColoringImpliesStrongEquilibrium_iff :
    OptimalColoringImpliesStrongEquilibrium ↔
      ∀ (k : ℕ), 3 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
        [DecidableRel G.Adj] (σ : V → Fin k), IsOptimalColoring G k σ → IsStrongEquilibrium G σ :=
  Iff.rfl

section FoundationalIdentities

variable {V : Type*} (G : SimpleGraph V)

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    #(s.filter p) + #(s.filter fun x ↦ ¬ p x) = #s := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  have h : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := by
    intro x _
    by_cases hx : p x <;> simp [hx]
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_one]

/-- Every edge of `G` is either bichromatic or monochromatic under `σ`. -/
theorem cutValue_add_monoEdgeCount [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) :
    cutValue G σ + monoEdgeCount G σ = #G.edgeFinset := by
  have hfilt : G.edgeFinset.filter (isMonochromaticEdge G σ) =
      G.edgeFinset.filter (fun e ↦ ¬ isBichromaticEdge G σ e) := by
    refine Finset.filter_congr fun e _ ↦ ?_
    exact (not_isBichromaticEdge_iff G σ e).symm
  rw [cutValue_def, monoEdgeCount_def, hfilt]
  exact card_filter_add_card_filter_not G.edgeFinset (isBichromaticEdge G σ)

/-- The cut value is at most the total number of edges of `G`. -/
theorem cutValue_le_card_edgeFinset [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) :
    cutValue G σ ≤ #G.edgeFinset := by
  have h := cutValue_add_monoEdgeCount G σ
  omega

/-- The monochromatic edge count is at most the total number of edges of `G`. -/
theorem monoEdgeCount_le_card_edgeFinset [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) :
    monoEdgeCount G σ ≤ #G.edgeFinset := by
  have h := cutValue_add_monoEdgeCount G σ
  omega

/-- The number of monochromatic edges equals `|E(G)| - C(σ)`. -/
theorem monoEdgeCount_eq_sub [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) :
    monoEdgeCount G σ = #G.edgeFinset - cutValue G σ := by
  have h := cutValue_add_monoEdgeCount G σ
  omega

/-- The cut value equals `|E(G)| - M(σ)`. -/
theorem cutValue_eq_sub [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) :
    cutValue G σ = #G.edgeFinset - monoEdgeCount G σ := by
  have h := cutValue_add_monoEdgeCount G σ
  omega

/-- For each vertex `v`, its utility plus its same-color neighbor count equals its degree. -/
theorem playerUtility_add_colorNeighborCount [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) (v : V) :
    playerUtility G σ v + colorNeighborCount G σ v (σ v) = G.degree v := by
  have hfilt : ((G.neighborFinset v).filter fun u ↦ σ u = σ v) =
      ((G.neighborFinset v).filter fun u ↦ ¬ σ u ≠ σ v) := by
    refine Finset.filter_congr fun u _ ↦ ?_
    exact not_ne_iff.symm
  rw [playerUtility_def, colorNeighborCount_def, hfilt, ← G.card_neighborFinset_eq_degree v]
  exact card_filter_add_card_filter_not (G.neighborFinset v) (fun u ↦ σ u ≠ σ v)

/-- The utility of a vertex is bounded above by its degree. -/
theorem playerUtility_le_degree [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) (v : V) :
    playerUtility G σ v ≤ G.degree v := by
  have h := playerUtility_add_colorNeighborCount G σ v
  omega

/-- The number of neighbors of `v` with any given color is bounded above by the degree of `v`. -/
theorem colorNeighborCount_le_degree [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) (v : V) (c : κ) :
    colorNeighborCount G σ v c ≤ G.degree v := by
  rw [colorNeighborCount_def, ← G.card_neighborFinset_eq_degree v]
  exact Finset.card_filter_le _ _

/-- Summing `colorNeighborCount` over all colors yields the degree of the vertex. -/
theorem sum_colorNeighborCount_eq_degree [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (σ : V → κ) (v : V) :
    ∑ c : κ, colorNeighborCount G σ v c = G.degree v := by
  simp_rw [colorNeighborCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ u ∈ G.neighborFinset v,
      (∑ c : κ, if σ u = c then 1 else 0) = 1 := by
    intro u _
    simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_one,
    G.card_neighborFinset_eq_degree]

/-- Social welfare equals twice the cut value: `∑ v, u_v(σ) = 2 * C(σ)`. -/
theorem sum_playerUtility_eq_two_mul_cutValue [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) :
    ∑ v : V, playerUtility G σ v = 2 * cutValue G σ := by
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ σ u ≠ σ v
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩ }
  have hdeg : ∀ v : V, H.degree v = playerUtility G σ v := by
    intro v
    rw [playerUtility_def, ← H.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, H]
    exact and_congr_right fun _ ↦ ne_comm
  have hedge : #H.edgeFinset = cutValue G σ := by
    rw [cutValue_def]
    congr 1
    ext e
    induction e using Sym2.ind
    simp [H]
  simp_rw [← hdeg, ← hedge]
  exact H.sum_degrees_eq_twice_card_edges

/-- A `k`-coloring is optimal if and only if it maximizes social welfare `∑ v, u_v(σ)`. -/
theorem isOptimalColoring_iff_forall_sum_playerUtility_le [Fintype V] [DecidableRel G.Adj]
    (k : ℕ) (σ : V → Fin k) :
    IsOptimalColoring G k σ ↔
      ∀ τ : V → Fin k, ∑ v : V, playerUtility G τ v ≤ ∑ v : V, playerUtility G σ v := by
  rw [isOptimalColoring_iff]
  refine forall_congr' fun τ ↦ ?_
  rw [sum_playerUtility_eq_two_mul_cutValue, sum_playerUtility_eq_two_mul_cutValue]
  omega

/-- Summing same-color neighbor counts over all vertices equals twice the monochromatic edge
count: `∑ v, m_v(σ(v); σ) = 2 * M(σ)`. -/
theorem sum_colorNeighborCount_self_eq_two_mul_monoEdgeCount [Fintype V]
    [DecidableRel G.Adj] {κ : Type*} [DecidableEq κ] (σ : V → κ) :
    ∑ v : V, colorNeighborCount G σ v (σ v) = 2 * monoEdgeCount G σ := by
  have h1 := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) ↦
    playerUtility_add_colorNeighborCount G σ v
  rw [Finset.sum_add_distrib, sum_playerUtility_eq_two_mul_cutValue,
    G.sum_degrees_eq_twice_card_edges] at h1
  have h2 := cutValue_add_monoEdgeCount G σ
  omega

/-- A `k`-coloring is optimal if and only if it minimizes the number of monochromatic edges. -/
theorem isOptimalColoring_iff_forall_monoEdgeCount_le [Fintype V]
    [DecidableRel G.Adj] (k : ℕ) (σ : V → Fin k) :
    IsOptimalColoring G k σ ↔ ∀ τ : V → Fin k, monoEdgeCount G σ ≤ monoEdgeCount G τ := by
  rw [isOptimalColoring_iff]
  constructor
  · intro hopt τ
    have h1 := cutValue_add_monoEdgeCount G σ
    have h2 := cutValue_add_monoEdgeCount G τ
    have h3 := hopt τ
    omega
  · intro hmin τ
    have h1 := cutValue_add_monoEdgeCount G σ
    have h2 := cutValue_add_monoEdgeCount G τ
    have h3 := hmin τ
    omega

/-- Recoloring `v` to `c` does not change the number of neighbors of `v` with color `c`. -/
theorem colorNeighborCount_update_self [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) (v : V) (c : κ) :
    colorNeighborCount G (Function.update σ v c) v c = colorNeighborCount G σ v c := by
  rw [colorNeighborCount_def, colorNeighborCount_def]
  congr 1
  refine Finset.filter_congr fun u hu ↦ ?_
  have huv : u ≠ v := (G.ne_of_adj ((G.mem_neighborFinset v u).mp hu)).symm
  simp [Function.update_of_ne huv]

/-- After recoloring `v` to `c`, the utility of `v` equals `d(v) - m_v(c; σ)`. -/
theorem playerUtility_update_self [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) (v : V) (c : κ) :
    playerUtility G (Function.update σ v c) v = G.degree v - colorNeighborCount G σ v c := by
  have h := playerUtility_add_colorNeighborCount G (Function.update σ v c) v
  rw [Function.update_self, colorNeighborCount_update_self] at h
  omega

private lemma cutValue_eq_playerUtility_add_nonIncident [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {κ : Type*} [DecidableEq κ] (σ : V → κ) (v : V) :
    cutValue G σ = playerUtility G σ v +
      #(G.edgeFinset.filter fun e ↦ v ∉ e ∧ isBichromaticEdge G σ e) := by
  rw [cutValue_def]
  have hsplit := card_filter_add_card_filter_not
    (G.edgeFinset.filter (isBichromaticEdge G σ)) (fun e ↦ v ∈ e)
  have hnon : ((G.edgeFinset.filter (isBichromaticEdge G σ)).filter fun e ↦ ¬ v ∈ e) =
      G.edgeFinset.filter (fun e ↦ v ∉ e ∧ isBichromaticEdge G σ e) := by
    ext e
    simp only [Finset.mem_filter]
    tauto
  rw [hnon] at hsplit
  suffices hinc : playerUtility G σ v =
      #((G.edgeFinset.filter (isBichromaticEdge G σ)).filter fun e ↦ v ∈ e) by
    omega
  rw [playerUtility_def]
  refine Finset.card_bij (fun u _ ↦ s(v, u)) ?_ ?_ ?_
  · intro u hu
    have hu' := Finset.mem_filter.mp hu
    have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu'.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, Sym2.mem_mk_left v u⟩
    · exact SimpleGraph.mem_edgeFinset.mpr hadj
    · rw [isBichromaticEdge_sdiff]
      exact hu'.2.symm
  · intro u₁ hu₁ u₂ _ h
    have hadj₁ : G.Adj v u₁ := (G.mem_neighborFinset v u₁).mp (Finset.mem_filter.mp hu₁).1
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2
    · exact absurd h2 (G.ne_of_adj hadj₁).symm
  · intro e he
    have hv : v ∈ e := (Finset.mem_filter.mp he).2
    have he' := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he'.1
      simp only [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · refine ⟨b, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v b).mpr hadj, ?_⟩, rfl⟩
        rw [isBichromaticEdge_sdiff] at he'
        exact he'.2.symm
      · refine ⟨a, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v a).mpr hadj.symm, ?_⟩,
          Sym2.eq_swap⟩
        rw [isBichromaticEdge_sdiff] at he'
        exact he'.2

/-- Unilateral recoloring changes the cut value by the exact change in the moving vertex's
utility: `C(σ[v ↦ c]) - C(σ) = u_v(σ[v ↦ c]) - u_v(σ)`. -/
theorem cutValue_update_sub_cutValue [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) (v : V) (c : κ) :
    (cutValue G (Function.update σ v c) : ℤ) - (cutValue G σ : ℤ) =
      (playerUtility G (Function.update σ v c) v : ℤ) - (playerUtility G σ v : ℤ) := by
  have h1 := cutValue_eq_playerUtility_add_nonIncident G (Function.update σ v c) v
  have h2 := cutValue_eq_playerUtility_add_nonIncident G σ v
  have hnon : #(G.edgeFinset.filter fun e ↦ v ∉ e ∧
        isBichromaticEdge G (Function.update σ v c) e) =
      #(G.edgeFinset.filter fun e ↦ v ∉ e ∧ isBichromaticEdge G σ e) := by
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_filter, Sym2.mem_iff, not_or, isBichromaticEdge_sdiff,
        and_congr_right_iff]
      intro _ hne
      rw [Function.update_of_ne (Ne.symm hne.1), Function.update_of_ne (Ne.symm hne.2)]
  omega

/-- Unilateral recoloring changes the monochromatic edge count by `m_v(c; σ) - m_v(σ(v); σ)`. -/
theorem monoEdgeCount_update_sub_monoEdgeCount [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) (v : V) (c : κ) :
    (monoEdgeCount G (Function.update σ v c) : ℤ) - (monoEdgeCount G σ : ℤ) =
      (colorNeighborCount G σ v c : ℤ) - (colorNeighborCount G σ v (σ v) : ℤ) := by
  have hc := cutValue_update_sub_cutValue G σ v c
  have hm1 := cutValue_add_monoEdgeCount G (Function.update σ v c)
  have hm2 := cutValue_add_monoEdgeCount G σ
  have hu1 := playerUtility_add_colorNeighborCount G (Function.update σ v c) v
  have hu2 := playerUtility_add_colorNeighborCount G σ v
  rw [Function.update_self, colorNeighborCount_update_self] at hu1
  omega

/-- Every optimal `k`-coloring is a Nash equilibrium. -/
theorem IsOptimalColoring.isNashEquilibrium [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {k : ℕ} {σ : V → Fin k} (hσ : IsOptimalColoring G k σ) :
    IsNashEquilibrium G σ := by
  intro v c
  have hopt : cutValue G (Function.update σ v c) ≤ cutValue G σ := hσ (Function.update σ v c)
  have hdiff := cutValue_update_sub_cutValue G σ v c
  omega

/-- A coloring is a strong equilibrium if and only if it is an `r`-strong equilibrium for every
`r : ℕ`. -/
theorem isStrongEquilibrium_iff_forall_isRStrongEquilibrium [Fintype V]
    [DecidableRel G.Adj] {κ : Type*} [DecidableEq κ] (σ : V → κ) :
    IsStrongEquilibrium G σ ↔ ∀ r : ℕ, IsRStrongEquilibrium G r σ := by
  refine ⟨fun h r S τ _ ↦ h S τ, fun h S τ ↦ h S.card S τ le_rfl⟩

/-- Every strong equilibrium is an `r`-strong equilibrium for all `r`. -/
theorem IsStrongEquilibrium.isRStrongEquilibrium [Fintype V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] {σ : V → κ} (hσ : IsStrongEquilibrium G σ) (r : ℕ) :
    IsRStrongEquilibrium G r σ :=
  fun S τ _ ↦ hσ S τ

/-- Every `r`-strong equilibrium with `r ≥ 1` is a Nash equilibrium. -/
theorem IsRStrongEquilibrium.isNashEquilibrium [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] {r : ℕ} {σ : V → κ}
    (hσ : IsRStrongEquilibrium G r σ) (hr : 1 ≤ r) :
    IsNashEquilibrium G σ := by
  intro v c
  by_contra hlt
  push Not at hlt
  have hne : c ≠ σ v := by
    intro hce
    subst hce
    rw [Function.update_eq_self] at hlt
    exact Nat.lt_irrefl _ hlt
  refine hσ {v} (Function.update σ v c) (by simpa using hr) ?_
  refine ⟨Finset.singleton_nonempty v, ?_, ?_⟩
  · intro w hw
    rw [Finset.mem_singleton] at hw
    exact Function.update_of_ne hw c σ
  · intro w hw
    rw [Finset.mem_singleton] at hw
    subst hw
    exact ⟨by simpa using hne, hlt⟩

/-- The number of monochromatic edges inside `S` is at most the total number of edges inside
`S`. -/
theorem inducedMonoEdgeCount_le_inducedEdgeCount [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (S : Finset V) (σ : V → κ) :
    inducedMonoEdgeCount G S σ ≤ inducedEdgeCount G S := by
  rw [inducedMonoEdgeCount_def, inducedEdgeCount_def]
  refine Finset.card_le_card fun e he ↦ ?_
  simp only [Finset.mem_filter] at he ⊢
  exact ⟨he.1, he.2.1⟩

/-- On the full vertex set `Finset.univ`, the induced monochromatic edge count `M_V(σ)` equals
the global monochromatic edge count `M(σ)`. -/
theorem inducedMonoEdgeCount_univ [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {κ : Type*} [DecidableEq κ] (σ : V → κ) :
    inducedMonoEdgeCount G Finset.univ σ = monoEdgeCount G σ := by
  rw [inducedMonoEdgeCount_def, monoEdgeCount_def]
  congr 1
  ext e
  simp

end FoundationalIdentities

end Papers.arxiv_2610_04948
