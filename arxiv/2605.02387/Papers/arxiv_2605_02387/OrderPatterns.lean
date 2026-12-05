module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh-Minh Bui-Xuan, Michel Habib, Fabien de
   Montgolfier, Renaud Torfs, "On the power of standard DFS and BFS", arXiv:2605.02387v1,
   https://arxiv.org/abs/2605.02387v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Vertex Orderings, Ordered Patterns, and Degree-Guided BFS / DFS

Core definitions and foundational results from Section 1 (`section.intro`) and Section 4.1
(`Proposition \ref{etonnante}`) of Bui-Xuan, Habib, de Montgolfier, and Torfs,
*On the power of standard DFS and BFS* (`arXiv:2605.02387`).

## Main definitions

- `mirrorOrder`: the reverse (mirror) ordering `σᵈ` of a vertex ordering `σ : Fin n ≃ V`.
- `IsNonIncreasingDegree`, `IsNonDecreasingDegree`: degree-sorted priority orderings.
- Ordered forbidden-pattern predicates corresponding to Figures 1, 2, 3, 5, 6, and 8 of
  `main.tex`: `AvoidsCocomp`, `AvoidsStarPattern`, `AvoidsSplitPattern`, `AvoidsBipChainLeft`,
  `AvoidsBipChainRight`, `AvoidsTPGLeft`, `AvoidsTPGRight`, `AvoidsIntervalPatterns`,
  `AvoidsChordalPattern`, `AvoidsCoChordalPattern`.
- Executable queue-based BFS (`bfsList`, `bfsEquiv`, `bfsFromList`, `bfsFromEquiv`) and
  linear-time stack-based DFS (`dfsList`, `dfsEquiv`, `dfsFromList`, `dfsFromEquiv`)
  parameterized by a static vertex priority ordering `π`, with step counters `bfsSteps`,
  `bfsFromSteps`, `dfsSteps`, and `dfsFromSteps`.
- Degree-guided search ordering predicates: `IsBFSOrdering`, `IsDFSOrdering`,
  `IsMaxBFSOrdering`, `IsMinBFSOrdering`, `IsMaxDFSOrdering`, `IsMinDFSOrdering`,
  `IsMaxBFSOrderingFrom`, `IsMinBFSOrderingFrom`, `IsMinDFSOrderingFrom`, `IsMinXFSOrderingFrom`.
- `SatisfiesPhiP`: the existential pattern schema `Φ_p` (`main.tex:626-629`).

## Main results

- `isBFSOrdering_iff_fourPoint` and `isDFSOrdering_iff_fourPoint`: **Proposition 1**
  (`\label{fourpoint}`, `main.tex:161-163`, Corneil–Krueger 2008).
- `isNonDecreasingDegree_compl_iff` and `isMinBFSOrdering_compl_iff_exists_nonIncreasingDegree`:
  complement degree-ordering duality (**Remark 1**, `\label{complement}`, `main.tex:165-168`).
- `satisfiesPhiP_of_avoidsIntervalPatterns`: **Proposition 6** (`\label{etonnante}`,
  `main.tex:630-636`), with corollaries `isBFSOrdering_of_avoidsIntervalPatterns` and
  `isDFSOrdering_of_avoidsIntervalPatterns`.
- `bfsSteps_le`, `bfsFromSteps_le`, `dfsSteps_le`, `dfsFromSteps_le`: linear-time `O(|V| + |E|)`
  step bounds for BFS and DFS.
- `bfsFromEquiv_dist_mono`: BFS visits vertices in non-decreasing distance from the start vertex.
-/

public section

namespace Papers.arxiv_2605_02387

open SimpleGraph

section MirrorAndDegree

variable {V : Type*} {n : ℕ}

/-- The mirror (reverse) ordering `σᵈ` of a total vertex ordering `σ : Fin n ≃ V`. -/
@[expose] def mirrorOrder (σ : Fin n ≃ V) : Fin n ≃ V :=
  Fin.revPerm.trans σ

/-- Pointwise evaluation of `mirrorOrder`. -/
@[simp] theorem mirrorOrder_apply (σ : Fin n ≃ V) (i : Fin n) :
    mirrorOrder σ i = σ i.rev := rfl

/-- Pointwise inverse evaluation of `mirrorOrder`. -/
@[simp] theorem mirrorOrder_symm_apply (σ : Fin n ≃ V) (v : V) :
    (mirrorOrder σ).symm v = (σ.symm v).rev := rfl

/-- Reversing an ordering twice recovers the original ordering. -/
@[simp] theorem mirrorOrder_mirrorOrder (σ : Fin n ≃ V) :
    mirrorOrder (mirrorOrder σ) = σ := by
  ext i
  simp [mirrorOrder]

/-- A vertex ordering `π : Fin n ≃ V` has non-increasing degrees in `G`. -/
def IsNonIncreasingDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) : Prop :=
  ∀ ⦃i j : Fin n⦄, i ≤ j → G.degree (π j) ≤ G.degree (π i)

theorem isNonIncreasingDegree_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : Fin n ≃ V} :
    IsNonIncreasingDegree G π ↔ ∀ ⦃i j : Fin n⦄, i ≤ j → G.degree (π j) ≤ G.degree (π i) :=
  Iff.rfl

/-- Apply `IsNonIncreasingDegree` to an index inequality `i ≤ j`. -/
theorem IsNonIncreasingDegree.antitone [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : Fin n ≃ V} (h : IsNonIncreasingDegree G π) {i j : Fin n} (hij : i ≤ j) :
    G.degree (π j) ≤ G.degree (π i) :=
  h hij

/-- A vertex ordering `π : Fin n ≃ V` has non-decreasing degrees in `G`. -/
def IsNonDecreasingDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) : Prop :=
  ∀ ⦃i j : Fin n⦄, i ≤ j → G.degree (π i) ≤ G.degree (π j)

theorem isNonDecreasingDegree_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : Fin n ≃ V} :
    IsNonDecreasingDegree G π ↔ ∀ ⦃i j : Fin n⦄, i ≤ j → G.degree (π i) ≤ G.degree (π j) :=
  Iff.rfl

/-- Apply `IsNonDecreasingDegree` to an index inequality `i ≤ j`. -/
theorem IsNonDecreasingDegree.mono [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : Fin n ≃ V} (h : IsNonDecreasingDegree G π) {i j : Fin n} (hij : i ≤ j) :
    G.degree (π i) ≤ G.degree (π j) :=
  h hij

/-- Reversing a priority ordering swaps non-increasing and non-decreasing degree orderings. -/
theorem isNonDecreasingDegree_mirrorOrder_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Fin n ≃ V) :
    IsNonDecreasingDegree G (mirrorOrder π) ↔ IsNonIncreasingDegree G π := by
  constructor
  · intro h i j hij
    have := h (i := j.rev) (j := i.rev) (Fin.rev_le_rev.mpr hij)
    rw [mirrorOrder_apply, mirrorOrder_apply, Fin.rev_rev, Fin.rev_rev] at this
    exact this
  · intro h i j hij
    exact h (Fin.rev_le_rev.mpr hij)

/-- Reversing a priority ordering swaps non-increasing and non-decreasing degree orderings. -/
theorem isNonIncreasingDegree_mirrorOrder_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Fin n ≃ V) :
    IsNonIncreasingDegree G (mirrorOrder π) ↔ IsNonDecreasingDegree G π := by
  rw [← isNonDecreasingDegree_mirrorOrder_iff, mirrorOrder_mirrorOrder]

/-- Degree identity for the complement graph `Gᶜ` on a finite vertex type. -/
theorem degree_compl_add [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (v : V) :
    Gᶜ.degree v + G.degree v + 1 = Fintype.card V := by
  classical
  have hdisj : Disjoint (Gᶜ.neighborFinset v) (G.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [mem_neighborFinset] at h1 h2
    exact h1.2 h2
  have hunion : Gᶜ.neighborFinset v ∪ G.neighborFinset v = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true,
      compl_adj]
    by_cases hvw : v = w
    · subst hvw
      simp
    · tauto
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hcard
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  simp only [SimpleGraph.degree] at *
  omega

/-- Complement degree duality (**Remark 1**, `main.tex:165-168`): `π` has non-decreasing degrees
in `Gᶜ` if and only if `π` has non-increasing degrees in `G`. -/
theorem isNonDecreasingDegree_compl_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (π : Fin n ≃ V) :
    IsNonDecreasingDegree Gᶜ π ↔ IsNonIncreasingDegree G π := by
  constructor <;> intro h i j hij
  · have hle := h hij
    have hi := degree_compl_add G (π i)
    have hj := degree_compl_add G (π j)
    omega
  · have hle := h hij
    have hi := degree_compl_add G (π i)
    have hj := degree_compl_add G (π j)
    omega

/-- Every finite simple graph admits a non-decreasing degree ordering of its vertices. -/
theorem exists_isNonDecreasingDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ π : Fin (Fintype.card V) ≃ V, IsNonDecreasingDegree G π := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let f : Fin (Fintype.card V) → ℕ := fun i ↦ G.degree (e i)
  refine ⟨(Tuple.sort f).trans e, fun i j hij ↦ ?_⟩
  exact Tuple.monotone_sort f hij

/-- Every finite simple graph admits a non-increasing degree ordering of its vertices. -/
theorem exists_isNonIncreasingDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ π : Fin (Fintype.card V) ≃ V, IsNonIncreasingDegree G π := by
  obtain ⟨π, hπ⟩ := exists_isNonDecreasingDegree G
  exact ⟨mirrorOrder π, (isNonIncreasingDegree_mirrorOrder_iff G π).mpr hπ⟩

end MirrorAndDegree

section OrderedPatterns

variable {V : Type*} {n : ℕ}

/-- Cocomparability pattern avoidance (Figure 1, `\label{cocomp}`, `main.tex:139-158`):
no triple `a < b < c` satisfies `ac ∈ E`, `ab ∉ E`, and `bc ∉ E`. -/
def AvoidsCocomp (G : SimpleGraph V) (σ : Fin n ≃ V) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i < j → j < k → G.Adj (σ i) (σ k) →
    G.Adj (σ i) (σ j) ∨ G.Adj (σ j) (σ k)

/-- Star pattern avoidance (Figure 2 left, `\label{SplitStar}`, `main.tex:190-200`):
no triple `a < b < c` has `ab ∈ E`. -/
def AvoidsStarPattern (G : SimpleGraph V) (σ : Fin n ≃ V) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i < j → j < k → ¬ G.Adj (σ i) (σ j)

/-- Split-graph pattern avoidance (Figure 2 right, `\label{SplitStar}`, `main.tex:203-213`):
no triple `a < b < c` has `ab ∈ E` and `bc ∉ E`. -/
def AvoidsSplitPattern (G : SimpleGraph V) (σ : Fin n ≃ V) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i < j → j < k → G.Adj (σ i) (σ j) → G.Adj (σ j) (σ k)

/-- Bipartite-chain left pattern avoidance (Figure 3 left, `\label{otherbipchaine}`,
`main.tex:229-239`): no triple `a < b < c` has `ab ∈ E` and `bc ∈ E`. -/
def AvoidsBipChainLeft (G : SimpleGraph V) (σ : Fin n ≃ V) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i < j → j < k → G.Adj (σ i) (σ j) → ¬ G.Adj (σ j) (σ k)

/-- Bipartite-chain right pattern avoidance (Figure 3 right, `\label{otherbipchaine}`,
`main.tex:241-251`): no triple `a < b < c` has `ab ∉ E`, `ac ∉ E`, and `bc ∈ E`. -/
def AvoidsBipChainRight (G : SimpleGraph V) (σ : Fin n ≃ V) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i < j → j < k →
    ¬ G.Adj (σ i) (σ j) → ¬ G.Adj (σ i) (σ k) → ¬ G.Adj (σ j) (σ k)

/-- Trivially-perfect left pattern avoidance (Figure 5 left, `\label{patternsTPG}`,
`main.tex:412-421`, comparability pattern): no triple `a < b < c` has `ab ∈ E`, `bc ∈ E`,
and `ac ∉ E`. -/
def AvoidsTPGLeft (G : SimpleGraph V) (σ : Fin n ≃ V) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i < j → j < k → G.Adj (σ i) (σ j) → G.Adj (σ j) (σ k) →
    G.Adj (σ i) (σ k)

/-- Trivially-perfect right / chordal pattern avoidance (Figure 5 right, `\label{patternsTPG}`,
`main.tex:423-432`; Figure 6 left; Figure 8 left): no triple `a < b < c` has `ac ∈ E`, `bc ∈ E`,
and `ab ∉ E`. -/
def AvoidsTPGRight (G : SimpleGraph V) (σ : Fin n ≃ V) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i < j → j < k → G.Adj (σ i) (σ k) → G.Adj (σ j) (σ k) →
    G.Adj (σ i) (σ j)

/-- Chordal pattern avoidance (Figure 8 left, `\label{3patterns}`, `main.tex:800-805`):
neighbors preceding any vertex form a clique. -/
abbrev AvoidsChordalPattern (G : SimpleGraph V) (σ : Fin n ≃ V) : Prop :=
  AvoidsTPGRight G σ

theorem avoidsChordalPattern_iff {G : SimpleGraph V} {σ : Fin n ≃ V} :
    AvoidsChordalPattern G σ ↔
      ∀ ⦃i j k : Fin n⦄, i < j → j < k → G.Adj (σ i) (σ k) → G.Adj (σ j) (σ k) →
        G.Adj (σ i) (σ j) :=
  Iff.rfl

/-- Co-chordal pattern avoidance (Figure 8 middle, `\label{3patterns}`, `main.tex:807-812`):
no triple `d < e < f` has `df ∈ E`, `de ∈ E`, and `ef ∉ E`. -/
def AvoidsCoChordalPattern (G : SimpleGraph V) (σ : Fin n ≃ V) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i < j → j < k → G.Adj (σ i) (σ k) → G.Adj (σ i) (σ j) →
    G.Adj (σ j) (σ k)

/-- Interval-graph pattern avoidance (Figure 6, `\label{intervals}`, `main.tex:637-664`):
avoids both the chordal pattern and the cocomparability pattern. -/
def AvoidsIntervalPatterns (G : SimpleGraph V) (σ : Fin n ≃ V) : Prop :=
  AvoidsChordalPattern G σ ∧ AvoidsCocomp G σ

/-- Avoiding both patterns of Figure 6 is equivalent to `a < b < c ∧ ac ∈ E → ab ∈ E`. -/
theorem avoidsIntervalPatterns_iff {G : SimpleGraph V} {σ : Fin n ≃ V} :
    AvoidsIntervalPatterns G σ ↔
      ∀ ⦃i j k : Fin n⦄, i < j → j < k → G.Adj (σ i) (σ k) → G.Adj (σ i) (σ j) := by
  constructor
  · rintro ⟨hch, hco⟩ i j k hij hjk hik
    rcases hco hij hjk hik with hij' | hjk'
    · exact hij'
    · exact hch hij hjk hik hjk'
  · intro h
    exact ⟨fun _ _ _ hij hjk hik _ ↦ h hij hjk hik, fun _ _ _ hij hjk hik ↦ Or.inl (h hij hjk hik)⟩

/-- Cocomparability avoidance is preserved under order reversal. -/
theorem avoidsCocomp_mirrorOrder_iff {G : SimpleGraph V} {σ : Fin n ≃ V} :
    AvoidsCocomp G (mirrorOrder σ) ↔ AvoidsCocomp G σ := by
  constructor
  · intro h i j k hij hjk hik
    have h' := h (Fin.rev_lt_rev.mpr hjk) (Fin.rev_lt_rev.mpr hij)
      (by simpa [mirrorOrder] using hik.symm)
    simpa [mirrorOrder, adj_comm, or_comm] using h'
  · intro h i j k hij hjk hik
    have h' := h (Fin.rev_lt_rev.mpr hjk) (Fin.rev_lt_rev.mpr hij)
      (by simpa [mirrorOrder] using hik.symm)
    simpa [mirrorOrder, adj_comm, or_comm] using h'

/-- Co-chordal pattern avoidance is equivalent to `SimpleGraph.IsPerfectElimination`. -/
theorem avoidsCoChordalPattern_iff_isPerfectElimination {G : SimpleGraph V} {σ : Fin n ≃ V} :
    AvoidsCoChordalPattern G σ ↔ G.IsPerfectElimination σ := by
  rw [SimpleGraph.isPerfectElimination_iff]
  constructor
  · intro h i j k hij hik hjk h1 h2
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact h hij hlt h2 h1
    · exact (h hik hgt h1 h2).symm
  · intro h i j k hij hjk hik hij'
    exact h hij (lt_trans hij hjk) (ne_of_lt hjk) hij' hik

/-- Avoiding the co-chordal pattern in `σ` is equivalent to avoiding the chordal pattern in
`mirrorOrder σ`. -/
theorem avoidsCoChordalPattern_iff_avoidsChordalPattern_mirrorOrder {G : SimpleGraph V}
    {σ : Fin n ≃ V} :
    AvoidsCoChordalPattern G σ ↔ AvoidsChordalPattern G (mirrorOrder σ) := by
  constructor
  · intro h i j k hij hjk hik hjk'
    have h' := h (Fin.rev_lt_rev.mpr hjk) (Fin.rev_lt_rev.mpr hij)
      (by simpa [mirrorOrder] using hik.symm) (by simpa [mirrorOrder] using hjk'.symm)
    simpa [mirrorOrder, adj_comm] using h'
  · intro h i j k hij hjk hik hij'
    have h' := h (Fin.rev_lt_rev.mpr hjk) (Fin.rev_lt_rev.mpr hij)
      (by simpa [mirrorOrder] using hik.symm) (by simpa [mirrorOrder] using hij'.symm)
    simpa [mirrorOrder, adj_comm] using h'

/-- Avoiding the right pattern of Figure 3 (`\label{otherbipchaine}`) is equivalent to being a
perfect elimination ordering (`SimpleGraph.IsPerfectElimination`) of the complement `Gᶜ`. -/
theorem avoidsBipChainRight_iff_isPerfectElimination_compl {G : SimpleGraph V} {σ : Fin n ≃ V} :
    AvoidsBipChainRight G σ ↔ Gᶜ.IsPerfectElimination σ := by
  rw [← avoidsCoChordalPattern_iff_isPerfectElimination]
  constructor
  · intro h i j k hij hjk hik hij'
    refine ⟨σ.injective.ne (ne_of_lt hjk), ?_⟩
    exact h hij hjk hij'.2 hik.2
  · intro h i j k hij hjk hnij hnik hjk'
    have h1 : Gᶜ.Adj (σ i) (σ j) := ⟨σ.injective.ne (ne_of_lt hij), hnij⟩
    have h2 : Gᶜ.Adj (σ i) (σ k) := ⟨σ.injective.ne (ne_of_lt (lt_trans hij hjk)), hnik⟩
    exact (h hij hjk h2 h1).2 hjk'

/-- The existential pattern schema `Φ_p` (`main.tex:626-629`): whenever `a < b < c` with
`ac ∈ E` and `ab ∉ E`, the logical predicate `Φ` holds. -/
def SatisfiesPhiP (G : SimpleGraph V) (σ : Fin n ≃ V)
    (Φ : SimpleGraph V → (Fin n ≃ V) → Fin n → Fin n → Fin n → Prop) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i < j → j < k → G.Adj (σ i) (σ k) → ¬ G.Adj (σ i) (σ j) →
    Φ G σ i j k

/-- Characterization of `AvoidsCocomp`. -/
theorem avoidsCocomp_iff {G : SimpleGraph V} {σ : Fin n ≃ V} :
    AvoidsCocomp G σ ↔ ∀ ⦃i j k : Fin n⦄, i < j → j < k → G.Adj (σ i) (σ k) →
      G.Adj (σ i) (σ j) ∨ G.Adj (σ j) (σ k) := Iff.rfl

/-- Characterization of `AvoidsStarPattern`. -/
theorem avoidsStarPattern_iff {G : SimpleGraph V} {σ : Fin n ≃ V} :
    AvoidsStarPattern G σ ↔ ∀ ⦃i j k : Fin n⦄, i < j → j < k → ¬ G.Adj (σ i) (σ j) := Iff.rfl

/-- Characterization of `AvoidsSplitPattern`. -/
theorem avoidsSplitPattern_iff {G : SimpleGraph V} {σ : Fin n ≃ V} :
    AvoidsSplitPattern G σ ↔
      ∀ ⦃i j k : Fin n⦄, i < j → j < k → G.Adj (σ i) (σ j) → G.Adj (σ j) (σ k) := Iff.rfl

/-- Characterization of `AvoidsBipChainLeft`. -/
theorem avoidsBipChainLeft_iff {G : SimpleGraph V} {σ : Fin n ≃ V} :
    AvoidsBipChainLeft G σ ↔
      ∀ ⦃i j k : Fin n⦄, i < j → j < k → G.Adj (σ i) (σ j) → ¬ G.Adj (σ j) (σ k) := Iff.rfl

/-- Characterization of `AvoidsBipChainRight`. -/
theorem avoidsBipChainRight_iff {G : SimpleGraph V} {σ : Fin n ≃ V} :
    AvoidsBipChainRight G σ ↔
      ∀ ⦃i j k : Fin n⦄, i < j → j < k →
        ¬ G.Adj (σ i) (σ j) → ¬ G.Adj (σ i) (σ k) → ¬ G.Adj (σ j) (σ k) := Iff.rfl

/-- Characterization of `AvoidsTPGLeft`. -/
theorem avoidsTPGLeft_iff {G : SimpleGraph V} {σ : Fin n ≃ V} :
    AvoidsTPGLeft G σ ↔
      ∀ ⦃i j k : Fin n⦄, i < j → j < k → G.Adj (σ i) (σ j) → G.Adj (σ j) (σ k) →
        G.Adj (σ i) (σ k) := Iff.rfl

/-- Characterization of `AvoidsTPGRight`. -/
theorem avoidsTPGRight_iff {G : SimpleGraph V} {σ : Fin n ≃ V} :
    AvoidsTPGRight G σ ↔
      ∀ ⦃i j k : Fin n⦄, i < j → j < k → G.Adj (σ i) (σ k) → G.Adj (σ j) (σ k) →
        G.Adj (σ i) (σ j) := Iff.rfl

/-- Characterization of `AvoidsCoChordalPattern`. -/
theorem avoidsCoChordalPattern_iff {G : SimpleGraph V} {σ : Fin n ≃ V} :
    AvoidsCoChordalPattern G σ ↔
      ∀ ⦃i j k : Fin n⦄, i < j → j < k → G.Adj (σ i) (σ k) → G.Adj (σ i) (σ j) →
        G.Adj (σ j) (σ k) := Iff.rfl

/-- Characterization of `SatisfiesPhiP`. -/
theorem satisfiesPhiP_iff {G : SimpleGraph V} {σ : Fin n ≃ V}
    {Φ : SimpleGraph V → (Fin n ≃ V) → Fin n → Fin n → Fin n → Prop} :
    SatisfiesPhiP G σ Φ ↔
      ∀ ⦃i j k : Fin n⦄, i < j → j < k → G.Adj (σ i) (σ k) → ¬ G.Adj (σ i) (σ j) →
        Φ G σ i j k := Iff.rfl

/-- **Proposition 6** (`\label{etonnante}`, `main.tex:630-636`): any ordering avoiding the two
interval patterns of Figure 6 satisfies `Φ_p` for every logical predicate `Φ`. -/
theorem satisfiesPhiP_of_avoidsIntervalPatterns {G : SimpleGraph V} {σ : Fin n ≃ V}
    (h : AvoidsIntervalPatterns G σ)
    (Φ : SimpleGraph V → (Fin n ≃ V) → Fin n → Fin n → Fin n → Prop) :
    SatisfiesPhiP G σ Φ := by
  intro i j k hij hjk hik hnij
  exact False.elim (hnij ((avoidsIntervalPatterns_iff.mp h) hij hjk hik))

end OrderedPatterns

section SearchAlgorithms

variable {V : Type*}

/-- The vertex list induced by a priority bijection `π : Fin n ≃ V`. -/
@[expose] def priorityList {n : ℕ} (π : Fin n ≃ V) : List V :=
  (List.finRange n).map π

/-- The adjacency list of `u` sorted according to the priority ordering `π`. -/
@[expose] def adjList {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (u : V) : List V :=
  (priorityList π).filter fun v ↦ decide (G.Adj u v)

lemma mem_priorityList {n : ℕ} (π : Fin n ≃ V) (v : V) : v ∈ priorityList π := by
  simp only [priorityList, List.mem_map, List.mem_finRange, true_and]
  exact ⟨π.symm v, by simp⟩

lemma nodup_priorityList {n : ℕ} (π : Fin n ≃ V) : (priorityList π).Nodup :=
  (List.nodup_finRange n).map π.injective

lemma length_priorityList {n : ℕ} (π : Fin n ≃ V) : (priorityList π).length = n := by
  simp [priorityList]

lemma priorityList_getElem {n : ℕ} (π : Fin n ≃ V) (i : ℕ) (hi : i < (priorityList π).length) :
    (priorityList π)[i]'hi = π ⟨i, by rw [length_priorityList] at hi; exact hi⟩ := by
  simp [priorityList]

lemma adjList_eq_filter {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (u : V) :
    adjList G π u = (priorityList π).filter (fun v ↦ decide (G.Adj u v)) := rfl

lemma mem_adjList_iff {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) {u v : V} : v ∈ adjList G π u ↔ G.Adj u v := by
  simp [adjList, mem_priorityList]

lemma nodup_adjList {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (u : V) : (adjList G π u).Nodup :=
  (nodup_priorityList π).filter _

lemma length_adjList [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin n ≃ V) (u : V) : (adjList G π u).length = G.degree u := by
  classical
  have h1 : (adjList G π u).toFinset = G.neighborFinset u := by
    ext v
    simp [mem_adjList_iff, mem_neighborFinset]
  rw [SimpleGraph.degree, ← h1, List.toFinset_card_of_nodup (nodup_adjList G π u)]

private lemma idxOf_lt_of_sublist [DecidableEq V] {l₁ l₂ : List V}
    (hsub : l₁.Sublist l₂) (hnd : l₂.Nodup) {x y : V}
    (hx : x ∈ l₁) (hy : y ∈ l₁) (hlt : l₁.idxOf x < l₁.idxOf y) :
    l₂.idxOf x < l₂.idxOf y := by
  induction hsub with
  | slnil => simp at hx
  | cons a hsub ih =>
    rw [List.nodup_cons] at hnd
    have hxa : x ≠ a := fun h ↦ hnd.1 (h ▸ hsub.subset hx)
    have hya : y ≠ a := fun h ↦ hnd.1 (h ▸ hsub.subset hy)
    rw [List.idxOf_cons_ne _ hxa.symm, List.idxOf_cons_ne _ hya.symm]
    exact Nat.succ_lt_succ (ih hnd.2 hx hy hlt)
  | cons_cons a hsub ih =>
    rw [List.nodup_cons] at hnd
    by_cases hxa : a = x
    · subst hxa
      have hya : a ≠ y := fun h ↦ by subst h; exact lt_irrefl _ hlt
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hya]
      exact Nat.zero_lt_succ _
    · have hya : a ≠ y := fun h ↦ by
        subst h
        rw [List.idxOf_cons_self] at hlt
        omega
      rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hya] at hlt ⊢
      have hx' : x ∈ _ := (List.mem_cons.mp hx).resolve_left (Ne.symm hxa)
      have hy' : y ∈ _ := (List.mem_cons.mp hy).resolve_left (Ne.symm hya)
      exact Nat.succ_lt_succ (ih hnd.2 hx' hy' (Nat.lt_of_succ_lt_succ hlt))

lemma idxOf_priorityList [DecidableEq V] {n : ℕ} (π : Fin n ≃ V) (v : V) :
    (priorityList π).idxOf v = (π.symm v).val := by
  have hlt : (π.symm v).val < (priorityList π).length := by
    rw [length_priorityList]; exact (π.symm v).isLt
  have hget : (priorityList π)[(π.symm v).val]'hlt = v := by simp [priorityList]
  have hget' : (priorityList π)[(priorityList π).idxOf v]'
      (List.idxOf_lt_length_of_mem (mem_priorityList π v)) = v := List.getElem_idxOf _
  exact (List.Nodup.getElem_inj_iff (nodup_priorityList π)).mp (hget'.trans hget.symm)

lemma priority_lt_of_sublist_idxOf_lt [DecidableEq V] {n : ℕ} {π : Fin n ≃ V} {l : List V}
    (hsub : l.Sublist (priorityList π)) {x y : V}
    (hx : x ∈ l) (hy : y ∈ l) (hlt : l.idxOf x < l.idxOf y) :
    π.symm x < π.symm y := by
  have h := idxOf_lt_of_sublist hsub (nodup_priorityList π) hx hy hlt
  rw [idxOf_priorityList, idxOf_priorityList] at h
  exact h

lemma priority_le_of_find?_eq_some {n : ℕ} {π : Fin n ≃ V} {l : List V}
    (hsub : l.Sublist (priorityList π)) {p : V → Bool} {x y : V}
    (hfind : l.find? p = some x) (hy : y ∈ l) (hpy : p y = true) :
    π.symm x ≤ π.symm y := by
  classical
  by_cases hxy : x = y
  · subst hxy; exact le_rfl
  · have hnd : l.Nodup := hsub.nodup (nodup_priorityList π)
    have hx : x ∈ l := List.mem_of_find?_eq_some hfind
    have hlt : l.idxOf x < l.idxOf y := by
      have hidx := List.idxOf_lt_length_of_mem hx
      have hidy := List.idxOf_lt_length_of_mem hy
      rcases lt_trichotomy (l.idxOf x) (l.idxOf y) with h | h | h
      · exact h
      · exfalso
        have : l[l.idxOf x]'hidx = l[l.idxOf y]'hidy := by simp [h]
        rw [List.getElem_idxOf, List.getElem_idxOf] at this
        exact hxy this
      · exfalso
        rcases List.find?_eq_some_iff_getElem.mp hfind with ⟨_, i, hi, hget, hprev⟩
        have hxi : l.idxOf x = i := by
          have := List.getElem_idxOf hidx
          exact (List.Nodup.getElem_inj_iff hnd).mp (by rw [this, hget])
        rw [hxi] at h
        have := hprev (l.idxOf y) h
        rw [List.getElem_idxOf] at this
        simp [hpy] at this
    exact le_of_lt (priority_lt_of_sublist_idxOf_lt hsub hx hy hlt)

/-- Convert a duplicate-free list containing every element of `V` into an equivalence
`Fin n ≃ V`. -/
@[expose] def listToEquiv [DecidableEq V] {n : ℕ} (l : List V) (hlen : l.length = n)
    (hnd : l.Nodup) (hmem : ∀ v : V, v ∈ l) : Fin n ≃ V where
  toFun i := l[i.val]'(hlen ▸ i.isLt)
  invFun v := ⟨l.idxOf v, hlen ▸ List.idxOf_lt_length_of_mem (hmem v)⟩
  left_inv i := by
    apply Fin.ext
    change l.idxOf (l[i.val]'(hlen ▸ i.isLt)) = i.val
    have hlt : l.idxOf (l[i.val]'(hlen ▸ i.isLt)) < l.length :=
      List.idxOf_lt_length_of_mem (List.getElem_mem _)
    exact (List.Nodup.getElem_inj_iff hnd).mp (List.getElem_idxOf hlt)
  right_inv v := List.getElem_idxOf _

lemma listToEquiv_apply [DecidableEq V] {n : ℕ} {l : List V} {hlen : l.length = n}
    {hnd : l.Nodup} {hmem : ∀ v : V, v ∈ l} (i : Fin n) :
    listToEquiv l hlen hnd hmem i = l[i.val]'(hlen ▸ i.isLt) := rfl

lemma listToEquiv_symm_val [DecidableEq V] {n : ℕ} {l : List V} {hlen : l.length = n}
    {hnd : l.Nodup} {hmem : ∀ v : V, v ∈ l} (v : V) :
    ((listToEquiv l hlen hnd hmem).symm v).val = l.idxOf v := rfl

lemma idxOf_eq_of_isPrefix [DecidableEq V] {l₁ l₂ : List V} (hp : l₁ <+: l₂)
    {x : V} (hx : x ∈ l₁) : l₂.idxOf x = l₁.idxOf x := by
  rcases hp with ⟨t, rfl⟩
  exact List.idxOf_append_of_mem hx

lemma idxOf_lt_of_isPrefix_mem_notMem [DecidableEq V] {l₁ l₂ : List V} (hp : l₁ <+: l₂)
    {x y : V} (hx : x ∈ l₁) (hy : y ∈ l₂) (hny : y ∉ l₁) :
    l₂.idxOf x < l₂.idxOf y := by
  rcases hp with ⟨t, rfl⟩
  rw [List.idxOf_append_of_mem hx, List.idxOf_append_of_notMem hny]
  have := List.idxOf_lt_length_of_mem hx
  omega

lemma mem_foldl_insert_iff [DecidableEq V] (l : List V) (s : Finset V) (x : V) :
    x ∈ l.foldl (fun acc v ↦ insert v acc) s ↔ x ∈ s ∨ x ∈ l := by
  induction l generalizing s with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, Finset.mem_insert, List.mem_cons]
    tauto

lemma card_foldl_insert_of_nodup_disjoint [DecidableEq V] {l : List V} {s : Finset V}
    (hnd : l.Nodup) (hdisj : ∀ x ∈ l, x ∉ s) :
    (l.foldl (fun acc v ↦ insert v acc) s).card = s.card + l.length := by
  induction l generalizing s with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons, List.length_cons]
    rw [ih hnd.2 (fun x hx ↦ by
      rw [Finset.mem_insert]
      rintro (rfl | hxs)
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem a hx) hxs)]
    rw [Finset.card_insert_of_notMem (hdisj a (List.mem_cons_self ..))]
    omega

end SearchAlgorithms

end Papers.arxiv_2605_02387
