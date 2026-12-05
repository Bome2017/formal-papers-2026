module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie and Ian M. Wanless,
   "Avoiding a partial Latin square with an isotope of a given Latin square",
   arXiv:2610.20008 (v1), https://arxiv.org/abs/2610.20008v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.RestrictedCompletion
public import Papers.arxiv_2610_20008.RandomPermutations

import PaperLib.Combinatorics.Hall.Permutation

/-!
# The Conflict Graph, Simultaneous Concentration, and Isotope Avoidance

Complete Lean 4 formalization of Section 3 (*The conflict graph*) and the main results of Section 1
(*Introduction*) of Stijn Cambie and Ian M. Wanless, *Avoiding a partial Latin square with an
isotope of a given Latin square* (`arXiv:2610.20008v1`):

1. **Conflict bipartite graph $B(\pi)$ and bipartite complement $\overline{B}(\pi)$**:
   `LatinSquare.ConflictRel`, genuine `SimpleGraph (α ⊕ α)` models `LatinSquare.conflictGraph` and
   `LatinSquare.conflictComplGraph`, neighborhood finsets `LatinSquare.leftConflictNeighbors` and
   `LatinSquare.rightConflictNeighbors` with exact vertex-degree identities, and the exact
   equivalence between avoiding symbol permutations $\sigma \in \mathrm{Perm}(\alpha)$ and perfect
   matchings in $\overline{B}(\pi)$ (`LatinSquare.forall_adj_conflictComplGraph_iff`).
2. **Symbol-pair matchings $M_{s,x}$ and edge-disjointness**: `LatinSquare.symbolPairMatching`,
   bipartite-matching verification `LatinSquare.isBipartiteMatching_symbolPairMatching`, the
   conflict-intersection equivalence `LatinSquare.conflictRel_iff_nonempty_permMatching_inter`, and
   pairwise edge-disjointness across distinct $L$-symbols
   (`LatinSquare.disjoint_symbolPairMatching_of_ne`,
   `LatinSquare.pairwise_disjoint_symbolPairMatching`).
3. **Expected degrees and triple common neighborhoods**: `LatinSquare.conflictThreshold`
   ($a = 1 - e^{-1}$) and uniform upper bounds for expected vertex degrees and expected triple
   common-neighborhood sizes (`LatinSquare.exists_nat_integral_conflictGraph_deg_and_triple_le`).
4. **Transposition-Lipschitz bounds and simultaneous concentration**: `4`-Lipschitz degree bounds
   (`LatinSquare.isTranspositionLipschitz_card_leftConflictNeighbors`,
   `LatinSquare.isTranspositionLipschitz_card_rightConflictNeighbors`), `12`-Lipschitz triple
   common-neighborhood bound
   (`LatinSquare.isTranspositionLipschitz_card_inter_three_leftConflictNeighbors`), and simultaneous
   existence of a row permutation $\pi$ satisfying both degree and triple-intersection bounds
   (`LatinSquare.exists_perm_conflictGraph_deg_and_triple_le`).
5. **Hall contradiction and main theorems**:
   - **Main Theorem** (`\label{thm:main}`, standard Lean axioms):
     `LatinSquare.exists_perm_row_sym_avoids_partial`,
     `LatinSquare.eventually_exists_perm_row_sym_avoids_partial`,
     `LatinSquare.exists_card_perm_row_sym_avoids_partial`.
   - **Principal-isotope avoidance and cuboid second-layer corollary** (under standard Lean axioms):
     `LatinSquare.exists_principalIsotope_avoidsPartial`,
     `LatinSquare.exists_card_principalIsotope_avoidsPartial`,
     `LatinSquare.exists_second_layer_from_isotopism_class`,
     `LatinSquare.cambieWanlessSparseListIsotope_of_le_one`,
     `LatinSquare.exists_nontrivial_partial_and_latinSquare_fin`.
   - **Andrén–Casselgren–Markström restricted completion** (`\label{thm:ACM}`):
     `LatinSquare.not_andren_casselgren_markstrom_without_symFilledCount`,
     `LatinSquare.andren_casselgren_markstrom_repaired`,
     `LatinSquare.andren_casselgren_markstrom_avoidsPartial_of_large_order`,
     `LatinSquare.andren_casselgren_markstrom_linear_cuboid_layers`.

## Main declarations

- `LatinSquare.ConflictRel`, `LatinSquare.conflictGraph`, `LatinSquare.conflictComplGraph`,
  `LatinSquare.leftConflictNeighbors`, `LatinSquare.rightConflictNeighbors`,
  `LatinSquare.degree_conflictGraph_inl`, `LatinSquare.degree_conflictGraph_inr`,
  `LatinSquare.forall_adj_conflictComplGraph_iff`
- `LatinSquare.symbolPairMatching`, `LatinSquare.isBipartiteMatching_symbolPairMatching`,
  `LatinSquare.conflictRel_iff_nonempty_permMatching_inter`,
  `LatinSquare.disjoint_symbolPairMatching_of_ne`,
  `LatinSquare.pairwise_disjoint_symbolPairMatching`
- `LatinSquare.conflictThreshold`,
  `LatinSquare.exists_nat_integral_conflictGraph_deg_and_triple_le`
- `LatinSquare.isTranspositionLipschitz_card_leftConflictNeighbors`,
  `LatinSquare.isTranspositionLipschitz_card_rightConflictNeighbors`,
  `LatinSquare.isTranspositionLipschitz_card_inter_three_leftConflictNeighbors`,
  `LatinSquare.exists_perm_conflictGraph_deg_and_triple_le`
- `LatinSquare.exists_perm_row_sym_avoids_partial`,
  `LatinSquare.eventually_exists_perm_row_sym_avoids_partial`,
  `LatinSquare.exists_card_perm_row_sym_avoids_partial`,
  `LatinSquare.exists_principalIsotope_avoidsPartial`,
  `LatinSquare.exists_card_principalIsotope_avoidsPartial`,
  `LatinSquare.exists_second_layer_from_isotopism_class`,
  `LatinSquare.cambieWanlessSparseListIsotope_of_le_one`,
  `LatinSquare.exists_nontrivial_partial_and_latinSquare_fin`
- `LatinSquare.not_andren_casselgren_markstrom_without_symFilledCount`,
  `LatinSquare.andren_casselgren_markstrom_repaired`,
  `LatinSquare.andren_casselgren_markstrom_avoidsPartial_of_large_order`,
  `LatinSquare.andren_casselgren_markstrom_linear_cuboid_layers`

## Source correspondence

Source file: `main_CW.tex` (`arXiv:2610.20008v1`)

- Theorem 1 (`\label{thm:main}`, lines 67–74) and principal-isotope / second-layer consequences
  (Abstract, lines 63–65, 87–88): `LatinSquare.exists_perm_row_sym_avoids_partial`,
  `LatinSquare.eventually_exists_perm_row_sym_avoids_partial`,
  `LatinSquare.exists_card_perm_row_sym_avoids_partial`,
  `LatinSquare.exists_principalIsotope_avoidsPartial`,
  `LatinSquare.exists_card_principalIsotope_avoidsPartial`,
  `LatinSquare.exists_second_layer_from_isotopism_class`,
  `LatinSquare.cambieWanlessSparseListIsotope_of_le_one`,
  `LatinSquare.exists_nontrivial_partial_and_latinSquare_fin`.
- Theorem 2 (`\label{thm:ACM}`, lines 78–85 & 87):
  `LatinSquare.not_andren_casselgren_markstrom_without_symFilledCount`,
  `LatinSquare.andren_casselgren_markstrom_repaired`,
  `LatinSquare.andren_casselgren_markstrom_avoidsPartial_of_large_order`,
  `LatinSquare.andren_casselgren_markstrom_linear_cuboid_layers`.
- Section 3 conflict graph and Equation `(4)` (lines 174–189):
  `LatinSquare.ConflictRel`, `LatinSquare.conflictRel_def`, `LatinSquare.conflictRel_iff`,
  `LatinSquare.conflictGraph`, `LatinSquare.conflictComplGraph`,
  `LatinSquare.leftConflictNeighbors`, `LatinSquare.rightConflictNeighbors`,
  `LatinSquare.degree_conflictGraph_inl`, `LatinSquare.degree_conflictGraph_inr`,
  `LatinSquare.forall_not_conflictRel_iff`, `LatinSquare.forall_adj_conflictComplGraph_iff`.
- Section 3 matching family $M_{s,x}$ and Equation `(5)` (lines 194–207):
  `LatinSquare.symbolPairMatching`, `LatinSquare.symbolPairMatching_def`,
  `LatinSquare.mem_symbolPairMatching_iff`, `LatinSquare.isBipartiteMatching_symbolPairMatching`,
  `LatinSquare.conflictRel_iff_nonempty_permMatching_inter`,
  `LatinSquare.disjoint_symbolPairMatching_of_ne`,
  `LatinSquare.pairwise_disjoint_symbolPairMatching`.
- Section 3 Equations `(6)` and `(7)` (lines 208–236):
  `LatinSquare.conflictThreshold`, `LatinSquare.conflictThreshold_def`,
  `LatinSquare.conflictThreshold_pos`, `LatinSquare.conflictThreshold_lt_one`,
  `LatinSquare.exists_nat_integral_conflictGraph_deg_and_triple_le`.
- Section 3 Equations `(8)` and `(9)` (lines 238–253):
  `LatinSquare.isTranspositionLipschitz_card_leftConflictNeighbors`,
  `LatinSquare.isTranspositionLipschitz_card_rightConflictNeighbors`,
  `LatinSquare.isTranspositionLipschitz_card_inter_three_leftConflictNeighbors`,
  `LatinSquare.exists_perm_conflictGraph_deg_and_triple_le`.
-/

public section

open Function MeasureTheory ProbabilityTheory
open scoped Finset

namespace Papers.arxiv_2610_20008

namespace LatinSquare

section ConflictBipartiteGraph

/-- Conflict relation between an $L$-symbol $x \in \alpha$ and a $P$-symbol $s \in \alpha$ under row
permutation $\pi \in \mathrm{Perm}(\alpha)$: some cell $(i, j)$ satisfies $L(\pi(i), j) = x$ and
$P(i, j) = \mathrm{some}(s)$. -/
def ConflictRel {α : Type*} (L : LatinSquare α) (P : α → α → Option α) (π : Equiv.Perm α)
    (x s : α) : Prop :=
  ∃ i j : α, L (π i) j = x ∧ P i j = some s

/-- Definitional unfolding of `LatinSquare.ConflictRel`. -/
theorem conflictRel_def {α : Type*} (L : LatinSquare α) (P : α → α → Option α)
    (π : Equiv.Perm α) (x s : α) :
    ConflictRel L P π x s = (∃ i j : α, L (π i) j = x ∧ P i j = some s) := by
  rfl

/-- Characterization of `LatinSquare.ConflictRel`. -/
@[simp, grind =]
theorem conflictRel_iff {α : Type*} {L : LatinSquare α} {P : α → α → Option α}
    {π : Equiv.Perm α} {x s : α} :
    ConflictRel L P π x s ↔ ∃ i j : α, L (π i) j = x ∧ P i j = some s := by
  rfl

/-- Decidability of `LatinSquare.ConflictRel` on a finite type with decidable equality. -/
instance instDecidableRelConflictRel {α : Type*} [Fintype α] [DecidableEq α]
    (L : LatinSquare α) (P : α → α → Option α) (π : Equiv.Perm α) :
    DecidableRel (ConflictRel L P π) :=
  fun x s ↦ decidable_of_iff (∃ i j : α, L (π i) j = x ∧ P i j = some s) conflictRel_iff.symm

/-- Bipartite conflict graph $B(\pi)$ on $\alpha \oplus \alpha$ joining $L$-symbol $\mathrm{inl}(x)$
and $P$-symbol $\mathrm{inr}(s)$ whenever `ConflictRel L P π x s` holds. -/
def conflictGraph {α : Type*} (L : LatinSquare α) (P : α → α → Option α)
    (π : Equiv.Perm α) : SimpleGraph (α ⊕ α) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inr s => ConflictRel L P π x s
    | Sum.inr s, Sum.inl x => ConflictRel L P π x s
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

/-- Left-to-right adjacency in `conflictGraph L P π`. -/
@[simp, grind =]
theorem conflictGraph_adj_inl_inr {α : Type*} {L : LatinSquare α} {P : α → α → Option α}
    {π : Equiv.Perm α} {x s : α} :
    (conflictGraph L P π).Adj (Sum.inl x) (Sum.inr s) ↔ ConflictRel L P π x s := by
  rfl

/-- Right-to-left adjacency in `conflictGraph L P π`. -/
@[simp, grind =]
theorem conflictGraph_adj_inr_inl {α : Type*} {L : LatinSquare α} {P : α → α → Option α}
    {π : Equiv.Perm α} {x s : α} :
    (conflictGraph L P π).Adj (Sum.inr s) (Sum.inl x) ↔ ConflictRel L P π x s := by
  rfl

/-- No two left vertices are adjacent in `conflictGraph L P π`. -/
@[simp]
theorem conflictGraph_not_adj_inl_inl {α : Type*} {L : LatinSquare α} {P : α → α → Option α}
    {π : Equiv.Perm α} (x₁ x₂ : α) :
    ¬ (conflictGraph L P π).Adj (Sum.inl x₁) (Sum.inl x₂) := by
  intro h
  exact h

/-- No two right vertices are adjacent in `conflictGraph L P π`. -/
@[simp]
theorem conflictGraph_not_adj_inr_inr {α : Type*} {L : LatinSquare α} {P : α → α → Option α}
    {π : Equiv.Perm α} (s₁ s₂ : α) :
    ¬ (conflictGraph L P π).Adj (Sum.inr s₁) (Sum.inr s₂) := by
  intro h
  exact h

/-- Decidability of adjacency in `conflictGraph L P π`. -/
instance instDecidableRelConflictGraphAdj {α : Type*} [Fintype α] [DecidableEq α]
    (L : LatinSquare α) (P : α → α → Option α) (π : Equiv.Perm α) :
    DecidableRel (conflictGraph L P π).Adj := fun u v ↦
  match u, v with
  | Sum.inl x, Sum.inr s =>
    decidable_of_iff (ConflictRel L P π x s) conflictGraph_adj_inl_inr.symm
  | Sum.inr s, Sum.inl x =>
    decidable_of_iff (ConflictRel L P π x s) conflictGraph_adj_inr_inl.symm
  | Sum.inl x₁, Sum.inl x₂ => isFalse (conflictGraph_not_adj_inl_inl x₁ x₂)
  | Sum.inr s₁, Sum.inr s₂ => isFalse (conflictGraph_not_adj_inr_inr s₁ s₂)

/-- Bipartite complement $\overline{B}(\pi)$ on $\alpha \oplus \alpha$ joining $L$-symbol
$\mathrm{inl}(x)$ and $P$-symbol $\mathrm{inr}(s)$ whenever `¬ ConflictRel L P π x s`. -/
def conflictComplGraph {α : Type*} (L : LatinSquare α) (P : α → α → Option α)
    (π : Equiv.Perm α) : SimpleGraph (α ⊕ α) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inr s => ¬ ConflictRel L P π x s
    | Sum.inr s, Sum.inl x => ¬ ConflictRel L P π x s
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

/-- Left-to-right adjacency in `conflictComplGraph L P π`. -/
@[simp, grind =]
theorem conflictComplGraph_adj_inl_inr {α : Type*} {L : LatinSquare α} {P : α → α → Option α}
    {π : Equiv.Perm α} {x s : α} :
    (conflictComplGraph L P π).Adj (Sum.inl x) (Sum.inr s) ↔ ¬ ConflictRel L P π x s := by
  rfl

/-- Right-to-left adjacency in `conflictComplGraph L P π`. -/
@[simp, grind =]
theorem conflictComplGraph_adj_inr_inl {α : Type*} {L : LatinSquare α} {P : α → α → Option α}
    {π : Equiv.Perm α} {x s : α} :
    (conflictComplGraph L P π).Adj (Sum.inr s) (Sum.inl x) ↔ ¬ ConflictRel L P π x s := by
  rfl

/-- No two left vertices are adjacent in `conflictComplGraph L P π`. -/
@[simp]
theorem conflictComplGraph_not_adj_inl_inl {α : Type*} {L : LatinSquare α}
    {P : α → α → Option α} {π : Equiv.Perm α} (x₁ x₂ : α) :
    ¬ (conflictComplGraph L P π).Adj (Sum.inl x₁) (Sum.inl x₂) := by
  intro h
  exact h

/-- No two right vertices are adjacent in `conflictComplGraph L P π`. -/
@[simp]
theorem conflictComplGraph_not_adj_inr_inr {α : Type*} {L : LatinSquare α}
    {P : α → α → Option α} {π : Equiv.Perm α} (s₁ s₂ : α) :
    ¬ (conflictComplGraph L P π).Adj (Sum.inr s₁) (Sum.inr s₂) := by
  intro h
  exact h

/-- Decidability of adjacency in `conflictComplGraph L P π`. -/
instance instDecidableRelConflictComplGraphAdj {α : Type*} [Fintype α] [DecidableEq α]
    (L : LatinSquare α) (P : α → α → Option α) (π : Equiv.Perm α) :
    DecidableRel (conflictComplGraph L P π).Adj := fun u v ↦
  match u, v with
  | Sum.inl x, Sum.inr s =>
    decidable_of_iff (¬ ConflictRel L P π x s) conflictComplGraph_adj_inl_inr.symm
  | Sum.inr s, Sum.inl x =>
    decidable_of_iff (¬ ConflictRel L P π x s) conflictComplGraph_adj_inr_inl.symm
  | Sum.inl x₁, Sum.inl x₂ => isFalse (conflictComplGraph_not_adj_inl_inl x₁ x₂)
  | Sum.inr s₁, Sum.inr s₂ => isFalse (conflictComplGraph_not_adj_inr_inr s₁ s₂)

/-- Right-part neighborhood $N_{B(\pi)}(x) = \{s \in \alpha \mid \mathrm{ConflictRel}(x, s)\}$ of
an $L$-symbol $x \in \alpha$. -/
def leftConflictNeighbors {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α)
    (P : α → α → Option α) (π : Equiv.Perm α) (x : α) : Finset α :=
  Finset.univ.filter (ConflictRel L P π x)

/-- Definitional unfolding of `LatinSquare.leftConflictNeighbors`. -/
theorem leftConflictNeighbors_def {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α)
    (P : α → α → Option α) (π : Equiv.Perm α) (x : α) :
    leftConflictNeighbors L P π x = Finset.univ.filter (ConflictRel L P π x) := by
  rfl

/-- Membership in `leftConflictNeighbors L P π x` is equivalent to `ConflictRel L P π x s`. -/
@[simp, grind =]
theorem mem_leftConflictNeighbors_iff {α : Type*} [Fintype α] [DecidableEq α]
    {L : LatinSquare α} {P : α → α → Option α} {π : Equiv.Perm α} {x s : α} :
    s ∈ leftConflictNeighbors L P π x ↔ ConflictRel L P π x s := by
  simp [leftConflictNeighbors_def]

/-- Left-part neighborhood $N_{B(\pi)}(s) = \{x \in \alpha \mid \mathrm{ConflictRel}(x, s)\}$ of a
$P$-symbol $s \in \alpha$. -/
def rightConflictNeighbors {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α)
    (P : α → α → Option α) (π : Equiv.Perm α) (s : α) : Finset α :=
  Finset.univ.filter (fun x ↦ ConflictRel L P π x s)

/-- Definitional unfolding of `LatinSquare.rightConflictNeighbors`. -/
theorem rightConflictNeighbors_def {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α)
    (P : α → α → Option α) (π : Equiv.Perm α) (s : α) :
    rightConflictNeighbors L P π s = Finset.univ.filter (fun x ↦ ConflictRel L P π x s) := by
  rfl

/-- Membership in `rightConflictNeighbors L P π s` is equivalent to `ConflictRel L P π x s`. -/
@[simp, grind =]
theorem mem_rightConflictNeighbors_iff {α : Type*} [Fintype α] [DecidableEq α]
    {L : LatinSquare α} {P : α → α → Option α} {π : Equiv.Perm α} {x s : α} :
    x ∈ rightConflictNeighbors L P π s ↔ ConflictRel L P π x s := by
  simp [rightConflictNeighbors_def]

/-- The degree of left vertex $\mathrm{inl}(x)$ in `conflictGraph L P π` equals
`#(leftConflictNeighbors L P π x)`. -/
@[simp, grind =]
theorem degree_conflictGraph_inl {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α)
    (P : α → α → Option α) (π : Equiv.Perm α) (x : α) :
    (conflictGraph L P π).degree (Sum.inl x) = #(leftConflictNeighbors L P π x) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq :
      (conflictGraph L P π).neighborFinset (Sum.inl x) =
        (leftConflictNeighbors L P π x).map Function.Embedding.inr := by
    ext v
    cases v with
    | inl y => simp
    | inr s => simp [SimpleGraph.mem_neighborFinset]
  rw [heq, Finset.card_map]

/-- The degree of right vertex $\mathrm{inr}(s)$ in `conflictGraph L P π` equals
`#(rightConflictNeighbors L P π s)`. -/
@[simp, grind =]
theorem degree_conflictGraph_inr {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α)
    (P : α → α → Option α) (π : Equiv.Perm α) (s : α) :
    (conflictGraph L P π).degree (Sum.inr s) = #(rightConflictNeighbors L P π s) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq :
      (conflictGraph L P π).neighborFinset (Sum.inr s) =
        (rightConflictNeighbors L P π s).map Function.Embedding.inl := by
    ext v
    cases v with
    | inl x => simp [SimpleGraph.mem_neighborFinset]
    | inr t => simp
  rw [heq, Finset.card_map]

/-- A symbol permutation $\sigma \in \mathrm{Perm}(\alpha)$ satisfies `¬ ConflictRel L P π x (σ x)`
for all $x \in \alpha$ if and only if $\sigma(L(\pi(i), j)) \ne s$ whenever $P(i, j) =
\mathrm{some}(s)$. -/
theorem forall_not_conflictRel_iff {α : Type*} {L : LatinSquare α} {P : α → α → Option α}
    {π σ : Equiv.Perm α} :
    (∀ x : α, ¬ ConflictRel L P π x (σ x)) ↔
      ∀ i j s : α, P i j = some s → σ (L (π i) j) ≠ s := by
  refine ⟨fun h i j s hp heq ↦ ?_, fun h x ⟨i, j, hx, hp⟩ ↦ ?_⟩
  · exact h (L (π i) j) ⟨i, j, rfl, heq ▸ hp⟩
  · exact h i j (σ x) hp (congrArg σ hx)

/-- A symbol permutation $\sigma \in \mathrm{Perm}(\alpha)$ defines a perfect matching in the
bipartite complement `conflictComplGraph L P π` if and only if $\sigma(L(\pi(i), j)) \ne s$ for
every filled cell $P(i, j) = \mathrm{some}(s)$. -/
theorem forall_adj_conflictComplGraph_iff {α : Type*} {L : LatinSquare α}
    {P : α → α → Option α} {π σ : Equiv.Perm α} :
    (∀ x : α, (conflictComplGraph L P π).Adj (Sum.inl x) (Sum.inr (σ x))) ↔
      ∀ i j s : α, P i j = some s → σ (L (π i) j) ≠ s := by
  simp only [conflictComplGraph_adj_inl_inr]
  exact forall_not_conflictRel_iff

end ConflictBipartiteGraph

section SymbolPairMatchings

/-- For an $L$-symbol $x \in \alpha$ and a $P$-symbol $s \in \alpha$, the edge set
$M_{s,x} = \{(i, u) \in \alpha \times \alpha \mid \exists j,\, P(i, j) = \mathrm{some}(s) \wedge
L(u, j) = x\}$. -/
noncomputable def symbolPairMatching {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α)
    (P : α → α → Option α) (s x : α) : Finset (α × α) :=
  (Finset.univ.filter (fun ij : α × α ↦ P ij.1 ij.2 = some s)).image
    (fun ij ↦ (ij.1, L.rdiv x ij.2))

/-- Definitional unfolding of `LatinSquare.symbolPairMatching`. -/
theorem symbolPairMatching_def {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α)
    (P : α → α → Option α) (s x : α) :
    symbolPairMatching L P s x =
      (Finset.univ.filter (fun ij : α × α ↦ P ij.1 ij.2 = some s)).image
        (fun ij ↦ (ij.1, L.rdiv x ij.2)) := by
  rfl

/-- An ordered pair $e \in \alpha \times \alpha$ belongs to `symbolPairMatching L P s x` iff there
exists a column $j \in \alpha$ with $P(e.1, j) = \mathrm{some}(s)$ and $L(e.2, j) = x$. -/
@[simp, grind =]
theorem mem_symbolPairMatching_iff {α : Type*} [Fintype α] [DecidableEq α]
    {L : LatinSquare α} {P : α → α → Option α} {s x : α} {e : α × α} :
    e ∈ symbolPairMatching L P s x ↔ ∃ j : α, P e.1 j = some s ∧ L e.2 j = x := by
  rw [symbolPairMatching_def, Finset.mem_image]
  refine ⟨fun ⟨⟨i, j⟩, hij, heq⟩ ↦ ?_, fun ⟨j, hp, hl⟩ ↦ ?_⟩
  · have hp : P i j = some s := (Finset.mem_filter.mp hij).2
    have h1 : i = e.1 := congrArg Prod.fst heq
    have h2 : L.rdiv x j = e.2 := congrArg Prod.snd heq
    exact ⟨j, h1 ▸ hp, L.rdiv_eq_iff.mp h2⟩
  · exact ⟨(e.1, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩,
      Prod.ext rfl (L.rdiv_eq_iff.mpr hl)⟩

/-- Whenever `P` is a partial Latin square, `symbolPairMatching L P s x` is a bipartite matching. -/
theorem isBipartiteMatching_symbolPairMatching {α : Type*} [Fintype α] [DecidableEq α]
    (L : LatinSquare α) {P : α → α → Option α} (hP : IsPartialLatinSquare P) (s x : α) :
    IsBipartiteMatching (symbolPairMatching L P s x) := by
  rw [isBipartiteMatching_iff]
  refine ⟨fun e₁ he₁ e₂ he₂ h1 ↦ ?_, fun e₁ he₁ e₂ he₂ h2 ↦ ?_⟩
  · obtain ⟨j₁, hp₁, hl₁⟩ := mem_symbolPairMatching_iff.mp he₁
    obtain ⟨j₂, hp₂, hl₂⟩ := mem_symbolPairMatching_iff.mp he₂
    have hj : j₁ = j₂ := hP.1 e₁.1 j₁ j₂ s hp₁ (h1 ▸ hp₂)
    subst hj
    exact L.col_injective j₁ (hl₁.trans hl₂.symm)
  · obtain ⟨j₁, hp₁, hl₁⟩ := mem_symbolPairMatching_iff.mp he₁
    obtain ⟨j₂, hp₂, hl₂⟩ := mem_symbolPairMatching_iff.mp he₂
    have hj : j₁ = j₂ := L.row_injective e₁.2 (hl₁.trans (h2 ▸ hl₂).symm)
    subst hj
    exact hP.2 j₁ e₁.1 e₂.1 s hp₁ hp₂

/-- Conflict characterization via matching intersection: `ConflictRel L P π x s` holds iff
`permMatching π` intersects `symbolPairMatching L P s x`. -/
theorem conflictRel_iff_nonempty_permMatching_inter {α : Type*} [Fintype α] [DecidableEq α]
    (L : LatinSquare α) (P : α → α → Option α) (π : Equiv.Perm α) (x s : α) :
    ConflictRel L P π x s ↔ (permMatching π ∩ symbolPairMatching L P s x).Nonempty := by
  rw [nonempty_permMatching_inter_iff]
  refine ⟨fun ⟨i, j, hx, hp⟩ ↦ ⟨(i, π i), mem_symbolPairMatching_iff.mpr ⟨j, hp, hx⟩, rfl⟩,
    fun ⟨e, he, hπ⟩ ↦ ?_⟩
  obtain ⟨j, hp, hl⟩ := mem_symbolPairMatching_iff.mp he
  exact ⟨e.1, j, hπ.symm ▸ hl, hp⟩

/-- For a partial Latin square `P` and distinct $L$-symbols $x_1 \ne x_2$, the matchings
`symbolPairMatching L P s x₁` and `symbolPairMatching L P s x₂` are edge-disjoint. -/
theorem disjoint_symbolPairMatching_of_ne {α : Type*} [Fintype α] [DecidableEq α]
    (L : LatinSquare α) {P : α → α → Option α} (hP : IsPartialLatinSquare P) (s : α)
    {x₁ x₂ : α} (hne : x₁ ≠ x₂) :
    Disjoint (symbolPairMatching L P s x₁) (symbolPairMatching L P s x₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  obtain ⟨j₁, hp₁, hl₁⟩ := mem_symbolPairMatching_iff.mp he₁
  obtain ⟨j₂, hp₂, hl₂⟩ := mem_symbolPairMatching_iff.mp he₂
  have hj : j₁ = j₂ := hP.1 e.1 j₁ j₂ s hp₁ hp₂
  subst hj
  exact hne (hl₁.symm.trans hl₂)

/-- Any injective family $p \mapsto x_p$ of $L$-symbols yields pairwise edge-disjoint matchings
`symbolPairMatching L P s (x p)` when `P` is a partial Latin square. -/
theorem pairwise_disjoint_symbolPairMatching {ι α : Type*} [Fintype α] [DecidableEq α]
    (L : LatinSquare α) {P : α → α → Option α} (hP : IsPartialLatinSquare P) (s : α)
    {x : ι → α} (hx : Function.Injective x) :
    Pairwise (Disjoint on fun p : ι ↦ symbolPairMatching L P s (x p)) :=
  fun _ _ hpq ↦ disjoint_symbolPairMatching_of_ne L hP s (hx.ne hpq)

end SymbolPairMatchings

section ExpectedDegreesAndTriples

/-- Asymptotic normalized degree threshold $a = 1 - e^{-1}$ in the conflict graph $B(\pi)$. -/
noncomputable def conflictThreshold : ℝ := 1 - Real.exp (-1)

/-- Definitional unfolding of `LatinSquare.conflictThreshold`. -/
theorem conflictThreshold_def : conflictThreshold = 1 - Real.exp (-1) := by
  rfl

/-- Strict positivity $0 < 1 - e^{-1}$ of `conflictThreshold`. -/
theorem conflictThreshold_pos : 0 < conflictThreshold := by
  rw [conflictThreshold_def]
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Strict upper bound $1 - e^{-1} < 1$ on `conflictThreshold`. -/
theorem conflictThreshold_lt_one : conflictThreshold < 1 := by
  rw [conflictThreshold_def]
  linarith [Real.exp_pos (-1)]

private lemma integral_card_filter_uniformMeasure {α β : Type*} [Finite α]
    [Fintype β] [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    (Q : Equiv.Perm α → β → Prop) [∀ π b, Decidable (Q π b)] :
    ∫ π, (#(Finset.univ.filter (Q π)) : ℝ) ∂Equiv.Perm.uniformMeasure α =
      ∑ b : β, (Equiv.Perm.uniformMeasure α).real {π : Equiv.Perm α | Q π b} := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hcast (π : Equiv.Perm α) :
      (#(Finset.univ.filter (Q π)) : ℝ) = ∑ b : β, if Q π b then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp
  simp_rw [hcast]
  rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Equiv.Perm.integral_uniformMeasure, Equiv.Perm.uniformMeasure_real_setOf,
    Finset.sum_boole, smul_eq_mul, inv_mul_eq_div]

/-- **Uniform expected-degree and expected-triple-intersection bounds**: for every $\eta > 0$, there
exists $N \in \mathbb{N}$ such that for every $n \ge N$, every Latin square $L$ on `Fin n`, and
every partial Latin square $P$ on `Fin n`:
- every left vertex $x$, right vertex $s$, and combined vertex $v$ of $B(\pi)$ has expected degree
  at most $(a + \eta) n$; and
- every triple of pairwise distinct left vertices $x_1, x_2, x_3$ has expected common-neighborhood
  cardinality at most $(a^3 + \eta) n$. -/
theorem exists_nat_integral_conflictGraph_deg_and_triple_le {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))]
      [MeasurableSingletonClass (Equiv.Perm (Fin n))], n ≥ N →
      ∀ (L : LatinSquare (Fin n)) (P : Fin n → Fin n → Option (Fin n)),
        IsPartialLatinSquare P →
        (∀ x : Fin n,
          ∫ π, (#(leftConflictNeighbors L P π x) : ℝ) ∂Equiv.Perm.uniformMeasure (Fin n) ≤
            (conflictThreshold + η) * (n : ℝ)) ∧
        (∀ s : Fin n,
          ∫ π, (#(rightConflictNeighbors L P π s) : ℝ) ∂Equiv.Perm.uniformMeasure (Fin n) ≤
            (conflictThreshold + η) * (n : ℝ)) ∧
        (∀ v : Fin n ⊕ Fin n,
          ∫ π, ((conflictGraph L P π).degree v : ℝ) ∂Equiv.Perm.uniformMeasure (Fin n) ≤
            (conflictThreshold + η) * (n : ℝ)) ∧
        ∀ x₁ x₂ x₃ : Fin n, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
          ∫ π,
            (#(leftConflictNeighbors L P π x₁ ∩ leftConflictNeighbors L P π x₂ ∩
              leftConflictNeighbors L P π x₃) : ℝ) ∂Equiv.Perm.uniformMeasure (Fin n) ≤
            (conflictThreshold ^ 3 + η) * (n : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := lemma_hit_random_perm_fin 1 hη
  obtain ⟨N₃, hN₃⟩ := lemma_hit_random_perm_fin 3 hη
  refine ⟨max N₁ N₃, fun n _ _ hn L P hP ↦ ?_⟩
  have hn₁ : n ≥ N₁ := le_trans (le_max_left N₁ N₃) hn
  have hn₃ : n ≥ N₃ := le_trans (le_max_right N₁ N₃) hn
  have hsingle (x s : Fin n) :
      (Equiv.Perm.uniformMeasure (Fin n)).real
          {π : Equiv.Perm (Fin n) | ConflictRel L P π x s} ≤ conflictThreshold + η := by
    let M₁ : Fin 1 → Finset (Fin n × Fin n) := fun _ ↦ symbolPairMatching L P s x
    have hev :
        {π : Equiv.Perm (Fin n) | ConflictRel L P π x s} =
          {π : Equiv.Perm (Fin n) | ∀ i : Fin 1, (permMatching π ∩ M₁ i).Nonempty} := by
      ext π
      simp only [Set.mem_ofPred_eq, Fin.forall_fin_one, M₁,
        conflictRel_iff_nonempty_permMatching_inter]
    rw [hev, conflictThreshold_def]
    simpa only [pow_one] using
      hN₁ n hn₁ M₁ (fun _ ↦ isBipartiteMatching_symbolPairMatching L hP s x)
        (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
  have hleft_int (x : Fin n) :
      ∫ π, (#(leftConflictNeighbors L P π x) : ℝ) ∂Equiv.Perm.uniformMeasure (Fin n) ≤
        (conflictThreshold + η) * (n : ℝ) := by
    simp_rw [leftConflictNeighbors_def]
    rw [integral_card_filter_uniformMeasure]
    calc
      ∑ s : Fin n, (Equiv.Perm.uniformMeasure (Fin n)).real
          {π : Equiv.Perm (Fin n) | ConflictRel L P π x s}
        ≤ ∑ _s : Fin n, (conflictThreshold + η) := Finset.sum_le_sum fun s _ ↦ hsingle x s
      _ = (conflictThreshold + η) * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hright_int (s : Fin n) :
      ∫ π, (#(rightConflictNeighbors L P π s) : ℝ) ∂Equiv.Perm.uniformMeasure (Fin n) ≤
        (conflictThreshold + η) * (n : ℝ) := by
    simp_rw [rightConflictNeighbors_def]
    rw [integral_card_filter_uniformMeasure]
    calc
      ∑ x : Fin n, (Equiv.Perm.uniformMeasure (Fin n)).real
          {π : Equiv.Perm (Fin n) | ConflictRel L P π x s}
        ≤ ∑ _x : Fin n, (conflictThreshold + η) := Finset.sum_le_sum fun x _ ↦ hsingle x s
      _ = (conflictThreshold + η) * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hdeg_int (v : Fin n ⊕ Fin n) :
      ∫ π, ((conflictGraph L P π).degree v : ℝ) ∂Equiv.Perm.uniformMeasure (Fin n) ≤
        (conflictThreshold + η) * (n : ℝ) := by
    cases v with
    | inl x => simpa only [degree_conflictGraph_inl] using hleft_int x
    | inr s => simpa only [degree_conflictGraph_inr] using hright_int s
  refine ⟨hleft_int, hright_int, hdeg_int, fun x₁ x₂ x₃ h12 h13 h23 ↦ ?_⟩
  have hfilter_eq (π : Equiv.Perm (Fin n)) :
      leftConflictNeighbors L P π x₁ ∩ leftConflictNeighbors L P π x₂ ∩
          leftConflictNeighbors L P π x₃ =
        Finset.univ.filter (fun s : Fin n ↦
          ConflictRel L P π x₁ s ∧ ConflictRel L P π x₂ s ∧ ConflictRel L P π x₃ s) := by
    ext s
    simp
  simp_rw [hfilter_eq]
  rw [integral_card_filter_uniformMeasure]
  let xVec : Fin 3 → Fin n := ![x₁, x₂, x₃]
  have hx_inj : Function.Injective xVec := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [xVec, h12, h12.symm, h13, h13.symm, h23, h23.symm] at hab ⊢
  have htriple_s (s : Fin n) :
      (Equiv.Perm.uniformMeasure (Fin n)).real
          {π : Equiv.Perm (Fin n) |
            ConflictRel L P π x₁ s ∧ ConflictRel L P π x₂ s ∧ ConflictRel L P π x₃ s} ≤
        conflictThreshold ^ 3 + η := by
    let M₃ : Fin 3 → Finset (Fin n × Fin n) := fun p ↦ symbolPairMatching L P s (xVec p)
    have hev :
        {π : Equiv.Perm (Fin n) |
            ConflictRel L P π x₁ s ∧ ConflictRel L P π x₂ s ∧ ConflictRel L P π x₃ s} =
          {π : Equiv.Perm (Fin n) | ∀ p : Fin 3, (permMatching π ∩ M₃ p).Nonempty} := by
      ext π
      simp only [Set.mem_ofPred_eq, M₃, conflictRel_iff_nonempty_permMatching_inter]
      exact ⟨fun ⟨h0, h1, h2⟩ p ↦ by fin_cases p <;> assumption, fun h ↦ ⟨h 0, h 1, h 2⟩⟩
    rw [hev, conflictThreshold_def]
    exact hN₃ n hn₃ M₃ (fun p ↦ isBipartiteMatching_symbolPairMatching L hP s (xVec p))
      (pairwise_disjoint_symbolPairMatching L hP s hx_inj)
  calc
    ∑ s : Fin n, (Equiv.Perm.uniformMeasure (Fin n)).real
        {π : Equiv.Perm (Fin n) |
          ConflictRel L P π x₁ s ∧ ConflictRel L P π x₂ s ∧ ConflictRel L P π x₃ s}
      ≤ ∑ _s : Fin n, (conflictThreshold ^ 3 + η) := Finset.sum_le_sum fun s _ ↦ htriple_s s
    _ = (conflictThreshold ^ 3 + η) * (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end ExpectedDegreesAndTriples

section LipschitzAndSimultaneousConcentration

private lemma card_sdiff_leftConflictNeighbors_swap_le {α : Type*} [Fintype α] [DecidableEq α]
    (L : LatinSquare α) (P : α → α → Option α) (π : Equiv.Perm α) (i₁ i₂ x : α) :
    #(leftConflictNeighbors L P (π * Equiv.swap i₁ i₂) x \ leftConflictNeighbors L P π x) ≤ 2 := by
  let π' := π * Equiv.swap i₁ i₂
  have hsub :
      leftConflictNeighbors L P π' x \ leftConflictNeighbors L P π x ⊆
        (P i₁ (L.ldiv (π' i₁) x)).toFinset ∪ (P i₂ (L.ldiv (π' i₂) x)).toFinset := by
    intro s hs
    rcases Finset.mem_sdiff.mp hs with ⟨hs', hsnot⟩
    rcases mem_leftConflictNeighbors_iff.mp hs' with ⟨i, j, hx, hp⟩
    by_cases hi : i = i₁ ∨ i = i₂
    · have hj : j = L.ldiv (π' i) x := (L.ldiv_eq_iff.mpr hx).symm
      subst hj
      rcases hi with rfl | rfl
      · exact Finset.mem_union_left _ (Option.mem_toFinset.mpr hp)
      · exact Finset.mem_union_right _ (Option.mem_toFinset.mpr hp)
    · push Not at hi
      have hπ : π' i = π i := by
        simp [π', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]
      exact absurd (mem_leftConflictNeighbors_iff.mpr ⟨i, j, hπ ▸ hx, hp⟩) hsnot
  have hcard1 : #((P i₁ (L.ldiv (π' i₁) x)).toFinset) ≤ 1 := by
    cases P i₁ (L.ldiv (π' i₁) x) <;> simp
  have hcard2 : #((P i₂ (L.ldiv (π' i₂) x)).toFinset) ≤ 1 := by
    cases P i₂ (L.ldiv (π' i₂) x) <;> simp
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hcard1 hcard2))

private lemma abs_card_sub_le_of_card_sdiff_le {α : Type*} [DecidableEq α] {A B : Finset α}
    {m : ℕ} (hAB : #(A \ B) ≤ m) (hBA : #(B \ A) ≤ m) :
    |(#A : ℝ) - (#B : ℝ)| ≤ (m : ℝ) := by
  have h1 : #A ≤ #(A ∩ B) + m := by
    calc
      #A = #(A \ B) + #(A ∩ B) := (Finset.card_sdiff_add_card_inter A B).symm
      _ ≤ m + #(A ∩ B) := Nat.add_le_add_right hAB _
      _ = #(A ∩ B) + m := Nat.add_comm _ _
  have h2 : #B ≤ #(A ∩ B) + m := by
    calc
      #B = #(B \ A) + #(B ∩ A) := (Finset.card_sdiff_add_card_inter B A).symm
      _ ≤ m + #(A ∩ B) := by rw [Finset.inter_comm]; exact Nat.add_le_add_right hBA _
      _ = #(A ∩ B) + m := Nat.add_comm _ _
  have hle1 : (#(A ∩ B) : ℝ) ≤ (#A : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hle2 : (#(A ∩ B) : ℝ) ≤ (#B : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hup1 : (#A : ℝ) ≤ (#(A ∩ B) : ℝ) + (m : ℝ) := by exact_mod_cast h1
  have hup2 : (#B : ℝ) ≤ (#(A ∩ B) : ℝ) + (m : ℝ) := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- The left conflict degree $\pi \mapsto |N_{B(\pi)}(x)|$ is `4`-transposition-Lipschitz on
`Equiv.Perm α`. -/
theorem isTranspositionLipschitz_card_leftConflictNeighbors {α : Type*} [Fintype α] [DecidableEq α]
    (L : LatinSquare α) (P : α → α → Option α) (x : α) :
    Equiv.Perm.IsTranspositionLipschitz 4
      (fun π : Equiv.Perm α ↦ (#(leftConflictNeighbors L P π x) : ℝ)) := by
  rw [Equiv.Perm.isTranspositionLipschitz_iff]
  intro π i₁ i₂
  have hAB := card_sdiff_leftConflictNeighbors_swap_le L P π i₁ i₂ x
  have hBA :
      #(leftConflictNeighbors L P π x \
          leftConflictNeighbors L P (π * Equiv.swap i₁ i₂) x) ≤ 2 := by
    have hswap : (π * Equiv.swap i₁ i₂) * Equiv.swap i₁ i₂ = π := by simp
    simpa only [hswap] using
      card_sdiff_leftConflictNeighbors_swap_le L P (π * Equiv.swap i₁ i₂) i₁ i₂ x
  exact (abs_card_sub_le_of_card_sdiff_le hAB hBA).trans (by norm_num)

/-- For a partial Latin square `P`, the right conflict degree $\pi \mapsto |N_{B(\pi)}(s)|$ is
`4`-transposition-Lipschitz on `Equiv.Perm α`. -/
theorem isTranspositionLipschitz_card_rightConflictNeighbors {α : Type*} [Fintype α] [DecidableEq α]
    (L : LatinSquare α) {P : α → α → Option α} (hP : IsPartialLatinSquare P) (s : α) :
    Equiv.Perm.IsTranspositionLipschitz 4
      (fun π : Equiv.Perm α ↦ (#(rightConflictNeighbors L P π s) : ℝ)) := by
  have hsdiff (π : Equiv.Perm α) (i₁ i₂ : α) :
      #(rightConflictNeighbors L P (π * Equiv.swap i₁ i₂) s \
          rightConflictNeighbors L P π s) ≤ 2 := by
    let π' := π * Equiv.swap i₁ i₂
    let rowHit (i : α) : Finset α :=
      (Finset.univ.filter (fun j : α ↦ P i j = some s)).image (fun j ↦ L (π' i) j)
    have hrow_le (i : α) : #(rowHit i) ≤ 1 := by
      refine Finset.card_image_le.trans (Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_)
      exact hP.1 i j₁ j₂ s (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
    have hsub :
        rightConflictNeighbors L P π' s \ rightConflictNeighbors L P π s ⊆
          rowHit i₁ ∪ rowHit i₂ := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hx', hxnot⟩
      rcases mem_rightConflictNeighbors_iff.mp hx' with ⟨i, j, hLx, hp⟩
      by_cases hi : i = i₁ ∨ i = i₂
      · rcases hi with rfl | rfl
        · exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, hLx⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, hLx⟩)
      · push Not at hi
        have hπ : π' i = π i := by
          simp [π', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]
        exact absurd (mem_rightConflictNeighbors_iff.mpr ⟨i, j, hπ ▸ hLx, hp⟩) hxnot
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (hrow_le i₁) (hrow_le i₂)))
  rw [Equiv.Perm.isTranspositionLipschitz_iff]
  intro π i₁ i₂
  have hAB := hsdiff π i₁ i₂
  have hBA :
      #(rightConflictNeighbors L P π s \
          rightConflictNeighbors L P (π * Equiv.swap i₁ i₂) s) ≤ 2 := by
    have hswap : (π * Equiv.swap i₁ i₂) * Equiv.swap i₁ i₂ = π := by simp
    simpa only [hswap] using hsdiff (π * Equiv.swap i₁ i₂) i₁ i₂
  exact (abs_card_sub_le_of_card_sdiff_le hAB hBA).trans (by norm_num)

/-- The triple common-neighborhood size
$\pi \mapsto |N_{B(\pi)}(x_1) \cap N_{B(\pi)}(x_2) \cap N_{B(\pi)}(x_3)|$ is
`12`-transposition-Lipschitz on `Equiv.Perm α`. -/
theorem isTranspositionLipschitz_card_inter_three_leftConflictNeighbors {α : Type*} [Fintype α]
    [DecidableEq α] (L : LatinSquare α) (P : α → α → Option α) (x₁ x₂ x₃ : α) :
    Equiv.Perm.IsTranspositionLipschitz 12
      (fun π : Equiv.Perm α ↦
        (#(leftConflictNeighbors L P π x₁ ∩ leftConflictNeighbors L P π x₂ ∩
          leftConflictNeighbors L P π x₃) : ℝ)) := by
  have hsdiff (π : Equiv.Perm α) (i₁ i₂ : α) :
      #((leftConflictNeighbors L P (π * Equiv.swap i₁ i₂) x₁ ∩
            leftConflictNeighbors L P (π * Equiv.swap i₁ i₂) x₂ ∩
            leftConflictNeighbors L P (π * Equiv.swap i₁ i₂) x₃) \
          (leftConflictNeighbors L P π x₁ ∩ leftConflictNeighbors L P π x₂ ∩
            leftConflictNeighbors L P π x₃)) ≤ 6 := by
    let π' := π * Equiv.swap i₁ i₂
    have hsub :
        (leftConflictNeighbors L P π' x₁ ∩ leftConflictNeighbors L P π' x₂ ∩
            leftConflictNeighbors L P π' x₃) \
          (leftConflictNeighbors L P π x₁ ∩ leftConflictNeighbors L P π x₂ ∩
            leftConflictNeighbors L P π x₃) ⊆
        (leftConflictNeighbors L P π' x₁ \ leftConflictNeighbors L P π x₁) ∪
          (leftConflictNeighbors L P π' x₂ \ leftConflictNeighbors L P π x₂) ∪
          (leftConflictNeighbors L P π' x₃ \ leftConflictNeighbors L P π x₃) := by
      intro s hs
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at hs ⊢
      tauto
    have h1 := card_sdiff_leftConflictNeighbors_swap_le L P π i₁ i₂ x₁
    have h2 := card_sdiff_leftConflictNeighbors_swap_le L P π i₁ i₂ x₂
    have h3 := card_sdiff_leftConflictNeighbors_swap_le L P π i₁ i₂ x₃
    calc
      _ ≤ #((leftConflictNeighbors L P π' x₁ \ leftConflictNeighbors L P π x₁) ∪
            (leftConflictNeighbors L P π' x₂ \ leftConflictNeighbors L P π x₂) ∪
            (leftConflictNeighbors L P π' x₃ \ leftConflictNeighbors L P π x₃)) :=
          Finset.card_le_card hsub
      _ ≤ #((leftConflictNeighbors L P π' x₁ \ leftConflictNeighbors L P π x₁) ∪
            (leftConflictNeighbors L P π' x₂ \ leftConflictNeighbors L P π x₂)) +
          #(leftConflictNeighbors L P π' x₃ \ leftConflictNeighbors L P π x₃) :=
          Finset.card_union_le _ _
      _ ≤ #(leftConflictNeighbors L P π' x₁ \ leftConflictNeighbors L P π x₁) +
          #(leftConflictNeighbors L P π' x₂ \ leftConflictNeighbors L P π x₂) +
          #(leftConflictNeighbors L P π' x₃ \ leftConflictNeighbors L P π x₃) :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 2 + 2 + 2 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
      _ = 6 := rfl
  rw [Equiv.Perm.isTranspositionLipschitz_iff]
  intro π i₁ i₂
  have hAB := hsdiff π i₁ i₂
  have hBA :
      #((leftConflictNeighbors L P π x₁ ∩ leftConflictNeighbors L P π x₂ ∩
            leftConflictNeighbors L P π x₃) \
          (leftConflictNeighbors L P (π * Equiv.swap i₁ i₂) x₁ ∩
            leftConflictNeighbors L P (π * Equiv.swap i₁ i₂) x₂ ∩
            leftConflictNeighbors L P (π * Equiv.swap i₁ i₂) x₃)) ≤ 6 := by
    have hswap : (π * Equiv.swap i₁ i₂) * Equiv.swap i₁ i₂ = π := by simp
    simpa only [hswap] using hsdiff (π * Equiv.swap i₁ i₂) i₁ i₂
  exact (abs_card_sub_le_of_card_sdiff_le hAB hBA).trans (by norm_num)

private lemma poly_mul_exp_neg_lt_one {c : ℝ} (hc : 0 < c) {n : ℕ}
    (hn2 : 2 ≤ n) (hnc : ⌈144 / c ^ 4⌉₊ + 1 ≤ n) :
    (2 * (n : ℝ) + (n : ℝ) ^ 3) * (2 * Real.exp (-c * (n : ℝ))) < 1 := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hcn_nonneg : 0 ≤ c * (n : ℝ) := by positivity
  have hterm4 :
      (c * (n : ℝ)) ^ 4 / 24 ≤ Real.exp (c * (n : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg hcn_nonneg 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
    have ht0 : 0 ≤ (c * (n : ℝ)) ^ 0 / ((0 : ℕ).factorial : ℝ) := by positivity
    have ht1 : 0 ≤ (c * (n : ℝ)) ^ 1 / ((1 : ℕ).factorial : ℝ) := by positivity
    have ht2 : 0 ≤ (c * (n : ℝ)) ^ 2 / ((2 : ℕ).factorial : ℝ) := by positivity
    have ht3 : 0 ≤ (c * (n : ℝ)) ^ 3 / ((3 : ℕ).factorial : ℝ) := by positivity
    have hfac24 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac24] at hsum
    linarith
  have hceil : 144 / c ^ 4 < (n : ℝ) := by
    have h1 : 144 / c ^ 4 ≤ (⌈144 / c ^ 4⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈144 / c ^ 4⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnc
    linarith
  have h144 : 144 < c ^ 4 * (n : ℝ) := by
    have hm := (div_lt_iff₀ (show (0 : ℝ) < c ^ 4 by positivity)).mp hceil
    linarith
  have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hn_sq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hsub : 0 ≤ (n : ℝ) * ((n : ℝ) ^ 2 - 1) := mul_nonneg hn_pos.le (by linarith)
    linarith [show (n : ℝ) * ((n : ℝ) ^ 2 - 1) = (n : ℝ) ^ 3 - (n : ℝ) by ring]
  have hpoly_le : (2 * (n : ℝ) + (n : ℝ) ^ 3) * 2 ≤ 6 * (n : ℝ) ^ 3 := by linarith
  have h6lt : 6 * (n : ℝ) ^ 3 < (c * (n : ℝ)) ^ 4 / 24 := by
    have hmul := mul_lt_mul_of_pos_right h144 (show 0 < (n : ℝ) ^ 3 / 24 by positivity)
    calc
      6 * (n : ℝ) ^ 3 = 144 * ((n : ℝ) ^ 3 / 24) := by ring
      _ < (c ^ 4 * (n : ℝ)) * ((n : ℝ) ^ 3 / 24) := hmul
      _ = (c * (n : ℝ)) ^ 4 / 24 := by ring
  have hexp_gt : (2 * (n : ℝ) + (n : ℝ) ^ 3) * 2 < Real.exp (c * (n : ℝ)) := by
    linarith
  rw [neg_mul, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv]
  exact (div_lt_one (Real.exp_pos _)).mpr hexp_gt

/-- **Simultaneous degree and triple-intersection concentration**: for every $\varepsilon > 0$,
there exists $N \in \mathbb{N}$ such that for every $n \ge N$, every Latin square $L$ on `Fin n`,
and every partial Latin square $P$ on `Fin n`, there exists a row permutation $\pi \in
\mathrm{Perm}(\mathrm{Fin}(n))$ such that simultaneously:
- every left vertex, right vertex, and graph vertex of $B(\pi)$ has degree at most
  $(a + \varepsilon) n$; and
- every triple of pairwise distinct left vertices $x_1, x_2, x_3$ has common neighborhood of size
  at most $(a^3 + \varepsilon) n$. -/
theorem exists_perm_conflictGraph_deg_and_triple_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (L : LatinSquare (Fin n)) (P : Fin n → Fin n → Option (Fin n)),
      IsPartialLatinSquare P →
      ∃ π : Equiv.Perm (Fin n),
        (∀ x : Fin n, (#(leftConflictNeighbors L P π x) : ℝ) ≤ (conflictThreshold + ε) * (n : ℝ)) ∧
        (∀ s : Fin n, (#(rightConflictNeighbors L P π s) : ℝ) ≤ (conflictThreshold + ε) * (n : ℝ)) ∧
        (∀ v : Fin n ⊕ Fin n,
          ((conflictGraph L P π).degree v : ℝ) ≤ (conflictThreshold + ε) * (n : ℝ)) ∧
        ∀ x₁ x₂ x₃ : Fin n, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
          (#(leftConflictNeighbors L P π x₁ ∩ leftConflictNeighbors L P π x₂ ∩
            leftConflictNeighbors L P π x₃) : ℝ) ≤ (conflictThreshold ^ 3 + ε) * (n : ℝ) := by
  obtain ⟨N₁, hN₁⟩ :=
    exists_nat_integral_conflictGraph_deg_and_triple_le (show 0 < ε / 2 by positivity)
  obtain ⟨c, hc, hconc⟩ :=
    uniformMeasure_real_abs_sub_integral_gt_mul_le_fin (show (0 : ℝ) ≤ 12 by norm_num)
      (show 0 < ε / 2 by positivity)
  let N : ℕ := max N₁ (max 2 (⌈144 / c ^ 4⌉₊ + 1))
  refine ⟨N, fun n hn L P hP ↦ ?_⟩
  let mPerm : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hSing : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  have hn₁ : n ≥ N₁ := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnc : ⌈144 / c ^ 4⌉₊ + 1 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  obtain ⟨hE_left, hE_right, _, hE_triple⟩ := hN₁ n hn₁ L P hP
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  let badLeft (x : Fin n) : Set (Equiv.Perm (Fin n)) :=
    {π | (conflictThreshold + ε) * (n : ℝ) < (#(leftConflictNeighbors L P π x) : ℝ)}
  let badRight (s : Fin n) : Set (Equiv.Perm (Fin n)) :=
    {π | (conflictThreshold + ε) * (n : ℝ) < (#(rightConflictNeighbors L P π s) : ℝ)}
  let badTriple (xyz : Fin n × Fin n × Fin n) : Set (Equiv.Perm (Fin n)) :=
    if xyz.1 ≠ xyz.2.1 ∧ xyz.1 ≠ xyz.2.2 ∧ xyz.2.1 ≠ xyz.2.2 then
      {π | (conflictThreshold ^ 3 + ε) * (n : ℝ) <
        (#(leftConflictNeighbors L P π xyz.1 ∩ leftConflictNeighbors L P π xyz.2.1 ∩
          leftConflictNeighbors L P π xyz.2.2) : ℝ)}
    else ∅
  have hprob_left (x : Fin n) : μ.real (badLeft x) ≤ 2 * Real.exp (-c * (n : ℝ)) := by
    have hsub :
        badLeft x ⊆
          {π | |(#(leftConflictNeighbors L P π x) : ℝ) -
            ∫ τ, (#(leftConflictNeighbors L P τ x) : ℝ) ∂μ| > (ε / 2) * (n : ℝ)} := by
      intro π hπ
      simp only [badLeft, Set.mem_ofPred_eq] at hπ ⊢
      have hmean := hE_left x
      have hdiff :
          (ε / 2) * (n : ℝ) <
            (#(leftConflictNeighbors L P π x) : ℝ) -
              ∫ τ, (#(leftConflictNeighbors L P τ x) : ℝ) ∂μ := by linarith
      exact hdiff.trans_le (le_abs_self _)
    exact (measureReal_mono hsub).trans
      (hconc n _ ((isTranspositionLipschitz_card_leftConflictNeighbors L P x).mono (by norm_num)))
  have hprob_right (s : Fin n) : μ.real (badRight s) ≤ 2 * Real.exp (-c * (n : ℝ)) := by
    have hsub :
        badRight s ⊆
          {π | |(#(rightConflictNeighbors L P π s) : ℝ) -
            ∫ τ, (#(rightConflictNeighbors L P τ s) : ℝ) ∂μ| > (ε / 2) * (n : ℝ)} := by
      intro π hπ
      simp only [badRight, Set.mem_ofPred_eq] at hπ ⊢
      have hmean := hE_right s
      have hdiff :
          (ε / 2) * (n : ℝ) <
            (#(rightConflictNeighbors L P π s) : ℝ) -
              ∫ τ, (#(rightConflictNeighbors L P τ s) : ℝ) ∂μ := by linarith
      exact hdiff.trans_le (le_abs_self _)
    exact (measureReal_mono hsub).trans
      (hconc n _ ((isTranspositionLipschitz_card_rightConflictNeighbors L hP s).mono
        (by norm_num)))
  have hprob_triple (xyz : Fin n × Fin n × Fin n) :
      μ.real (badTriple xyz) ≤ 2 * Real.exp (-c * (n : ℝ)) := by
    dsimp only [badTriple]
    split_ifs with hdist
    · rcases hdist with ⟨h12, h13, h23⟩
      have hsub :
          {π | (conflictThreshold ^ 3 + ε) * (n : ℝ) <
              (#(leftConflictNeighbors L P π xyz.1 ∩ leftConflictNeighbors L P π xyz.2.1 ∩
                leftConflictNeighbors L P π xyz.2.2) : ℝ)} ⊆
            {π | |(#(leftConflictNeighbors L P π xyz.1 ∩ leftConflictNeighbors L P π xyz.2.1 ∩
                  leftConflictNeighbors L P π xyz.2.2) : ℝ) -
              ∫ τ, (#(leftConflictNeighbors L P τ xyz.1 ∩ leftConflictNeighbors L P τ xyz.2.1 ∩
                  leftConflictNeighbors L P τ xyz.2.2) : ℝ) ∂μ| > (ε / 2) * (n : ℝ)} := by
        intro π hπ
        simp only [Set.mem_ofPred_eq] at hπ ⊢
        have hmean := hE_triple xyz.1 xyz.2.1 xyz.2.2 h12 h13 h23
        have hdiff :
            (ε / 2) * (n : ℝ) <
              (#(leftConflictNeighbors L P π xyz.1 ∩ leftConflictNeighbors L P π xyz.2.1 ∩
                  leftConflictNeighbors L P π xyz.2.2) : ℝ) -
                ∫ τ, (#(leftConflictNeighbors L P τ xyz.1 ∩ leftConflictNeighbors L P τ xyz.2.1 ∩
                  leftConflictNeighbors L P τ xyz.2.2) : ℝ) ∂μ := by linarith
        exact hdiff.trans_le (le_abs_self _)
      exact (measureReal_mono hsub).trans
        (hconc n _ (isTranspositionLipschitz_card_inter_three_leftConflictNeighbors L P xyz.1
          xyz.2.1 xyz.2.2))
    · rw [measureReal_empty]
      positivity
  by_contra hno
  have huniv_sub :
      (Set.univ : Set (Equiv.Perm (Fin n))) ⊆
        (⋃ x ∈ (Finset.univ : Finset (Fin n)), badLeft x) ∪
          (⋃ s ∈ (Finset.univ : Finset (Fin n)), badRight s) ∪
          (⋃ xyz ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)), badTriple xyz) := by
    intro π _
    by_contra hgood
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, exists_true_left, not_or,
      not_exists] at hgood
    rcases hgood with ⟨⟨hgL, hgR⟩, hgT⟩
    have hL' (x : Fin n) :
        (#(leftConflictNeighbors L P π x) : ℝ) ≤ (conflictThreshold + ε) * (n : ℝ) :=
      not_lt.mp (hgL x)
    have hR' (s : Fin n) :
        (#(rightConflictNeighbors L P π s) : ℝ) ≤ (conflictThreshold + ε) * (n : ℝ) :=
      not_lt.mp (hgR s)
    have hdeg' (v : Fin n ⊕ Fin n) :
        ((conflictGraph L P π).degree v : ℝ) ≤ (conflictThreshold + ε) * (n : ℝ) := by
      cases v with
      | inl x => simpa only [degree_conflictGraph_inl] using hL' x
      | inr s => simpa only [degree_conflictGraph_inr] using hR' s
    have hT' (x₁ x₂ x₃ : Fin n) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
        (#(leftConflictNeighbors L P π x₁ ∩ leftConflictNeighbors L P π x₂ ∩
          leftConflictNeighbors L P π x₃) : ℝ) ≤ (conflictThreshold ^ 3 + ε) * (n : ℝ) := by
      have hnot := hgT (x₁, x₂, x₃)
      dsimp only [badTriple] at hnot
      rw [ite_eq_left ⟨h12, h13, h23⟩] at hnot
      exact not_lt.mp hnot
    exact hno ⟨π, hL', hR', hdeg', hT'⟩
  have h1 : (1 : ℝ) = μ.real Set.univ := by simp
  have huL :
      μ.real (⋃ x ∈ (Finset.univ : Finset (Fin n)), badLeft x) ≤
        (n : ℝ) * (2 * Real.exp (-c * (n : ℝ))) := by
    calc
      μ.real (⋃ x ∈ (Finset.univ : Finset (Fin n)), badLeft x)
          ≤ ∑ x ∈ (Finset.univ : Finset (Fin n)), μ.real (badLeft x) :=
            measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _x ∈ (Finset.univ : Finset (Fin n)), 2 * Real.exp (-c * (n : ℝ)) :=
            Finset.sum_le_sum fun x _ ↦ hprob_left x
      _ = (n : ℝ) * (2 * Real.exp (-c * (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have huR :
      μ.real (⋃ s ∈ (Finset.univ : Finset (Fin n)), badRight s) ≤
        (n : ℝ) * (2 * Real.exp (-c * (n : ℝ))) := by
    calc
      μ.real (⋃ s ∈ (Finset.univ : Finset (Fin n)), badRight s)
          ≤ ∑ s ∈ (Finset.univ : Finset (Fin n)), μ.real (badRight s) :=
            measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _s ∈ (Finset.univ : Finset (Fin n)), 2 * Real.exp (-c * (n : ℝ)) :=
            Finset.sum_le_sum fun s _ ↦ hprob_right s
      _ = (n : ℝ) * (2 * Real.exp (-c * (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have huT :
      μ.real (⋃ xyz ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)), badTriple xyz) ≤
        (n : ℝ) ^ 3 * (2 * Real.exp (-c * (n : ℝ))) := by
    calc
      μ.real (⋃ xyz ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)), badTriple xyz)
          ≤ ∑ xyz ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)), μ.real (badTriple xyz) :=
            measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _xyz ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)), 2 * Real.exp (-c * (n : ℝ)) :=
            Finset.sum_le_sum fun xyz _ ↦ hprob_triple xyz
      _ = (n : ℝ) ^ 3 * (2 * Real.exp (-c * (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
  have hsum_ge1 :
      1 ≤ (2 * (n : ℝ) + (n : ℝ) ^ 3) * (2 * Real.exp (-c * (n : ℝ))) := by
    have hmono :
        μ.real Set.univ ≤
          μ.real (((⋃ x ∈ (Finset.univ : Finset (Fin n)), badLeft x) ∪
            (⋃ s ∈ (Finset.univ : Finset (Fin n)), badRight s)) ∪
            (⋃ xyz ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)), badTriple xyz)) :=
      measureReal_mono huniv_sub
    have hunion1 := measureReal_union_le (μ := μ)
      ((⋃ x ∈ (Finset.univ : Finset (Fin n)), badLeft x) ∪
        (⋃ s ∈ (Finset.univ : Finset (Fin n)), badRight s))
      (⋃ xyz ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)), badTriple xyz)
    have hunion2 := measureReal_union_le (μ := μ)
      (⋃ x ∈ (Finset.univ : Finset (Fin n)), badLeft x)
      (⋃ s ∈ (Finset.univ : Finset (Fin n)), badRight s)
    linarith [h1, hmono, hunion1, hunion2, huL, huR, huT]
  linarith [poly_mul_exp_neg_lt_one hc hn2 hnc, hsum_ge1]

end LipschitzAndSimultaneousConcentration

section MainTheorems

/-- **Cambie–Wanless Row-and-Symbol Isotope Avoidance Theorem**: for all sufficiently large $n$,
every partial Latin square $P$ of order $n$ and every Latin square $L$ of order $n$ admit
permutations $\pi, \sigma \in \mathrm{Perm}(\mathrm{Fin}(n))$ such that
$\sigma(L(\pi(i), j)) \ne s$ for every filled cell $P(i, j) = \mathrm{some}(s)$. -/
theorem exists_perm_row_sym_avoids_partial :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P : Fin n → Fin n → Option (Fin n)) (L : LatinSquare (Fin n)),
      IsPartialLatinSquare P →
      ∃ π σ : Equiv.Perm (Fin n), ∀ i j s, P i j = some s → σ (L (π i) j) ≠ s := by
  let a : ℝ := conflictThreshold
  have ha_eq : 1 - a = Real.exp (-1) := by
    rw [show a = 1 - Real.exp (-1) from conflictThreshold_def]
    ring
  have ha3_lt : a ^ 3 < 1 - a := by
    rw [ha_eq, show a = 1 - Real.exp (-1) from conflictThreshold_def]
    exact one_sub_exp_neg_one_pow_three_lt_exp_neg_one
  let ε : ℝ := (1 - a - a ^ 3) / 3
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have heq10 : a ^ 3 + ε < 1 - a - ε := by dsimp [ε]; linarith
  have ha_pos : 0 < a := conflictThreshold_pos
  have ha3_pos : 0 < a ^ 3 := pow_pos ha_pos 3
  have h1ma_pos : 0 < 1 - a - ε := by linarith
  obtain ⟨N₀, hN₀⟩ := exists_perm_conflictGraph_deg_and_triple_le hε_pos
  let N : ℕ := max (max N₀ 1) (⌈2 / (1 - a - ε)⌉₊ + 1)
  refine ⟨N, fun n hn P L hP ↦ ?_⟩
  have hn₀ : n ≥ N₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_gt2 : ⌈2 / (1 - a - ε)⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h2_lt_gap : 2 < (1 - a - ε) * (n : ℝ) := by
    have hceil : 2 / (1 - a - ε) ≤ (⌈2 / (1 - a - ε)⌉₊ : ℝ) := Nat.le_ceil _
    have hn_cast : (⌈2 / (1 - a - ε)⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_gt2
    have hdiv : 2 / (1 - a - ε) < (n : ℝ) := by linarith
    linarith [(div_lt_iff₀ h1ma_pos).mp hdiv]
  obtain ⟨π, hdegL, hdegR, _, htriple⟩ := hN₀ n hn₀ L P hP
  refine ⟨π, ?_⟩
  let t : Fin n → Finset (Fin n) := fun x ↦ (leftConflictNeighbors L P π x)ᶜ
  have hhall_iff :
      (∃ σ : Equiv.Perm (Fin n), ∀ i j s, P i j = some s → σ (L (π i) j) ≠ s) ↔
        ∀ X : Finset (Fin n), #X ≤ #(X.biUnion t) := by
    simp_rw [← forall_not_conflictRel_iff]
    rw [Equiv.Perm.all_card_le_biUnion_card_iff_exists t]
    refine exists_congr fun σ ↦ forall_congr' fun x ↦ ?_
    simp [t]
  rw [hhall_iff]
  intro X
  by_contra hlt
  push Not at hlt
  let Y : Finset (Fin n) := (X.biUnion t)ᶜ
  have hXY_complete (x : Fin n) (hx : x ∈ X) (s : Fin n) (hs : s ∈ Y) :
      ConflictRel L P π x s := by
    have hnot : s ∉ X.biUnion t := Finset.mem_compl.mp hs
    have hnot_tx : s ∉ t x := fun hst ↦ hnot (Finset.mem_biUnion.mpr ⟨x, hx, hst⟩)
    simpa [t] using hnot_tx
  have hsum_gt_n : n < #X + #Y := by
    have hcompl : #(X.biUnion t) + #Y = n :=
      (Finset.card_add_card_compl (X.biUnion t)).trans (Fintype.card_fin n)
    omega
  have hX_le_n : #X ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ X
  have hY_le_n : #Y ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ Y
  have hX_ne : X.Nonempty := Finset.card_pos.mp (by omega)
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀⟩ := hX_ne
  obtain ⟨s₀, hs₀⟩ := hY_ne
  have hX_deg : (#X : ℝ) ≤ (a + ε) * (n : ℝ) := by
    have hsubX : X ⊆ rightConflictNeighbors L P π s₀ :=
      fun x hx ↦ mem_rightConflictNeighbors_iff.mpr (hXY_complete x hx s₀ hs₀)
    have hcardX : (#X : ℝ) ≤ (#(rightConflictNeighbors L P π s₀) : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubX
    exact hcardX.trans (hdegR s₀)
  have hY_deg : (#Y : ℝ) ≤ (a + ε) * (n : ℝ) := by
    have hsubY : Y ⊆ leftConflictNeighbors L P π x₀ :=
      fun s hs ↦ mem_leftConflictNeighbors_iff.mpr (hXY_complete x₀ hx₀ s hs)
    have hcardY : (#Y : ℝ) ≤ (#(leftConflictNeighbors L P π x₀) : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubY
    exact hcardY.trans (hdegL x₀)
  have hsum_real : (n : ℝ) < (#X : ℝ) + (#Y : ℝ) := by exact_mod_cast hsum_gt_n
  have hX_lower : (1 - a - ε) * (n : ℝ) < (#X : ℝ) := by linarith
  have hY_lower : (1 - a - ε) * (n : ℝ) < (#Y : ℝ) := by linarith
  have hX_gt2 : 2 < #X := by
    have hr : (2 : ℝ) < (#X : ℝ) := h2_lt_gap.trans hX_lower
    exact_mod_cast hr
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < #X)
  have hx1_erase_pos : 0 < #(X.erase x₁) := by
    rw [Finset.card_erase_of_mem hx₁]
    omega
  obtain ⟨x₂, hx₂_mem⟩ := Finset.card_pos.mp hx1_erase_pos
  have hx₂ : x₂ ∈ X := Finset.mem_of_mem_erase hx₂_mem
  have h21 : x₂ ≠ x₁ := Finset.ne_of_mem_erase hx₂_mem
  have hx2_erase_pos : 0 < #((X.erase x₁).erase x₂) := by
    rw [Finset.card_erase_of_mem hx₂_mem, Finset.card_erase_of_mem hx₁]
    omega
  obtain ⟨x₃, hx₃_mem⟩ := Finset.card_pos.mp hx2_erase_pos
  have h32 : x₃ ≠ x₂ := Finset.ne_of_mem_erase hx₃_mem
  have hx₃_er1 : x₃ ∈ X.erase x₁ := Finset.mem_of_mem_erase hx₃_mem
  have h31 : x₃ ≠ x₁ := Finset.ne_of_mem_erase hx₃_er1
  have hx₃ : x₃ ∈ X := Finset.mem_of_mem_erase hx₃_er1
  have hY_sub_triple :
      Y ⊆ leftConflictNeighbors L P π x₁ ∩ leftConflictNeighbors L P π x₂ ∩
        leftConflictNeighbors L P π x₃ := by
    intro s hs
    simp only [Finset.mem_inter, mem_leftConflictNeighbors_iff]
    exact ⟨⟨hXY_complete x₁ hx₁ s hs, hXY_complete x₂ hx₂ s hs⟩, hXY_complete x₃ hx₃ s hs⟩
  have hY_triple :
      (#Y : ℝ) ≤ (a ^ 3 + ε) * (n : ℝ) := by
    have hcardY :
        (#Y : ℝ) ≤
          (#(leftConflictNeighbors L P π x₁ ∩ leftConflictNeighbors L P π x₂ ∩
            leftConflictNeighbors L P π x₃) : ℝ) := by
      exact_mod_cast Finset.card_le_card hY_sub_triple
    exact hcardY.trans (htriple x₁ x₂ x₃ h21.symm h31.symm h32.symm)
  have hgap_mul : (a ^ 3 + ε) * (n : ℝ) < (1 - a - ε) * (n : ℝ) :=
    mul_lt_mul_of_pos_right heq10 hn_pos
  linarith

/-- `Filter.Eventually` formulation of `LatinSquare.exists_perm_row_sym_avoids_partial`. -/
theorem eventually_exists_perm_row_sym_avoids_partial :
    ∀ᶠ n in Filter.atTop, ∀ (P : Fin n → Fin n → Option (Fin n)) (L : LatinSquare (Fin n)),
      IsPartialLatinSquare P →
      ∃ π σ : Equiv.Perm (Fin n), ∀ i j s, P i j = some s → σ (L (π i) j) ≠ s := by
  obtain ⟨N, hN⟩ := exists_perm_row_sym_avoids_partial
  exact Filter.eventually_atTop.mpr ⟨N, hN⟩

/-- Finite-carrier formulation of `LatinSquare.exists_perm_row_sym_avoids_partial` for any
`[Fintype α]` of sufficiently large cardinality. -/
theorem exists_card_perm_row_sym_avoids_partial :
    ∃ N : ℕ, ∀ {α : Type*} [Fintype α], N ≤ Fintype.card α →
      ∀ (P : α → α → Option α) (L : LatinSquare α), IsPartialLatinSquare P →
      ∃ π σ : Equiv.Perm α, ∀ i j s, P i j = some s → σ (L (π i) j) ≠ s := by
  obtain ⟨N, hN⟩ := exists_perm_row_sym_avoids_partial
  refine ⟨N, fun {α} _ hcard P L hP ↦ ?_⟩
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let P' : Fin (Fintype.card α) → Fin (Fintype.card α) → Option (Fin (Fintype.card α)) :=
    fun r c ↦ (P (e.symm r) (e.symm c)).map e
  have hP' : IsPartialLatinSquare P' := by
    refine ⟨fun r c₁ c₂ s h₁ h₂ ↦ ?_, fun c r₁ r₂ s h₁ h₂ ↦ ?_⟩
    · rcases Option.map_eq_some_iff.mp h₁ with ⟨s₁, hs₁, rfl⟩
      rcases Option.map_eq_some_iff.mp h₂ with ⟨s₂, hs₂, heq⟩
      obtain rfl := e.injective heq
      exact e.symm.injective (hP.1 (e.symm r) (e.symm c₁) (e.symm c₂) s₂ hs₁ hs₂)
    · rcases Option.map_eq_some_iff.mp h₁ with ⟨s₁, hs₁, rfl⟩
      rcases Option.map_eq_some_iff.mp h₂ with ⟨s₂, hs₂, heq⟩
      obtain rfl := e.injective heq
      exact e.symm.injective (hP.2 (e.symm c) (e.symm r₁) (e.symm r₂) s₂ hs₁ hs₂)
  obtain ⟨π', σ', hAv'⟩ := hN (Fintype.card α) hcard P' (L.congr e) hP'
  refine ⟨e.symm.permCongr π', e.symm.permCongr σ', fun i j s hp heq ↦ ?_⟩
  have hp' : P' (e i) (e j) = some (e s) := by simp [P', hp]
  have heq' : σ' ((L.congr e) (π' (e i)) (e j)) = e s := by
    have h1 := congrArg e heq
    simpa [Equiv.permCongr_apply, _root_.LatinSquare.congr_apply] using h1
  exact hAv' (e i) (e j) (e s) hp' heq'

/-- **Cambie–Wanless Principal-Isotope Avoidance Theorem**: for all sufficiently large $n$, every
partial Latin square $P$ of order $n$ and every Latin square $L$ of order $n$ admit row and column
permutations $\pi, \tau \in \mathrm{Perm}(\mathrm{Fin}(n))$ such that the principal isotope
`L.principalIsotope π τ` avoids $P$. -/
theorem exists_principalIsotope_avoidsPartial :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P : Fin n → Fin n → Option (Fin n)) (L : LatinSquare (Fin n)),
      IsPartialLatinSquare P →
      ∃ π τ : Equiv.Perm (Fin n), (L.principalIsotope π τ).AvoidsPartial P := by
  obtain ⟨N, hN⟩ := exists_perm_row_sym_avoids_partial
  refine ⟨N, fun n hn P L hP ↦ ?_⟩
  rw [hP.exists_principalIsotope_avoidsPartial_iff L]
  exact hN n hn (_root_.partialSwapColSym P) (_root_.LatinSquare.parastrophy (Equiv.swap 1 2) L)
    hP.partialSwapColSym

/-- Finite-carrier formulation of `LatinSquare.exists_principalIsotope_avoidsPartial`. -/
theorem exists_card_principalIsotope_avoidsPartial :
    ∃ N : ℕ, ∀ {α : Type*} [Fintype α], N ≤ Fintype.card α →
      ∀ (P : α → α → Option α) (L : LatinSquare α), IsPartialLatinSquare P →
      ∃ π τ : Equiv.Perm α, (L.principalIsotope π τ).AvoidsPartial P := by
  obtain ⟨N, hN⟩ := exists_card_perm_row_sym_avoids_partial
  refine ⟨N, fun {α} _ hcard P L hP ↦ ?_⟩
  classical
  rw [hP.exists_principalIsotope_avoidsPartial_iff L]
  exact hN hcard (_root_.partialSwapColSym P) (_root_.LatinSquare.parastrophy (Equiv.swap 1 2) L)
    hP.partialSwapColSym

/-- **Second-layer cuboid corollary**: for all sufficiently large $n$ and any Latin squares
$L_1, L_2$ of order $n$, there exists a Latin square $L_2'$ principally isotopic (and hence
isotopic) to $L_2$ that avoids $L_1$. -/
theorem exists_second_layer_from_isotopism_class :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (L₁ L₂ : LatinSquare (Fin n)),
      ∃ L₂' : LatinSquare (Fin n),
        L₂.PrincipallyIsotopic L₂' ∧ L₂.Isotopic L₂' ∧ L₂'.Avoids L₁ := by
  obtain ⟨N, hN⟩ := exists_principalIsotope_avoidsPartial
  refine ⟨N, fun n hn L₁ L₂ ↦ ?_⟩
  let P : Fin n → Fin n → Option (Fin n) := fun r c ↦ some (L₁ r c)
  have hP : IsPartialLatinSquare P := L₁.isLatinRectangle.isPartialLatinSquare_some
  obtain ⟨π, τ, hAv⟩ := hN n hn P L₂ hP
  have hprin := L₂.principallyIsotopic_principalIsotope π τ
  exact ⟨L₂.principalIsotope π τ, hprin, hprin.isotopic,
    _root_.LatinSquare.avoids_iff_avoidsPartial_some.mpr hAv⟩

/-- **Unconditional $t \le 1$ case of the sparse forbidden-list isotope conjecture**: for $t \le 1$
and all sufficiently large $n$, every Latin square $L$ of order $n$ and every $t$-bounded forbidden
array $A$ of order $n$ admit a principal isotope of $L$ avoiding $A$. -/
theorem cambieWanlessSparseListIsotope_of_le_one {t : ℕ} (ht : t ≤ 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (L : LatinSquare (Fin n)) (A : Fin n → Fin n → Finset (Fin n)),
      IsBoundedForbiddenArray t A →
      ∃ π τ : Equiv.Perm (Fin n), (L.principalIsotope π τ).AvoidsArray A := by
  obtain ⟨N, hN⟩ := exists_principalIsotope_avoidsPartial
  refine ⟨N, fun n hn L A hA ↦ ?_⟩
  have hA1 : IsBoundedForbiddenArray 1 A := hA.mono ht
  let P : Fin n → Fin n → Option (Fin n) :=
    fun r c ↦ if h : (A r c).Nonempty then some h.choose else none
  have hmem_iff (r c s : Fin n) : P r c = some s ↔ s ∈ A r c := by
    dsimp only [P]
    split_ifs with hne
    · simp only [Option.some.injEq]
      refine ⟨fun hs ↦ hs ▸ hne.choose_spec, fun hs ↦ ?_⟩
      exact (Finset.card_le_one.mp (hA1.1 r c) s hs hne.choose hne.choose_spec).symm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hP : IsPartialLatinSquare P := by
    refine ⟨fun r c₁ c₂ s h₁ h₂ ↦ ?_, fun c r₁ r₂ s h₁ h₂ ↦ ?_⟩
    · have hs₁ : s ∈ A r c₁ := (hmem_iff r c₁ s).mp h₁
      have hs₂ : s ∈ A r c₂ := (hmem_iff r c₂ s).mp h₂
      have hc := hA1.2.1 r s
      rw [arrayRowSymCount_def] at hc
      exact Finset.card_le_one.mp hc c₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁⟩)
        c₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₂⟩)
    · have hs₁ : s ∈ A r₁ c := (hmem_iff r₁ c s).mp h₁
      have hs₂ : s ∈ A r₂ c := (hmem_iff r₂ c s).mp h₂
      have hr := hA1.2.2 c s
      rw [arrayColSymCount_def] at hr
      exact Finset.card_le_one.mp hr r₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁⟩)
        r₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₂⟩)
  obtain ⟨π, τ, hAv⟩ := hN n hn P L hP
  refine ⟨π, τ, _root_.LatinSquare.avoidsArray_iff.mpr fun r c hm ↦ ?_⟩
  exact hAv r c _ ((hmem_iff r c _).mpr hm) rfl

/-- **Intended-domain joint non-vacuity witness**: for every $n \ge 4$, there exist a non-degenerate
Latin square $L$ on `Fin n` and a partial Latin square $P$ on `Fin n` having at least two distinct
filled cells and at least two distinct empty cells. -/
theorem exists_nontrivial_partial_and_latinSquare_fin {n : ℕ} (hn : 4 ≤ n) :
    ∃ (P : Fin n → Fin n → Option (Fin n)) (L : LatinSquare (Fin n))
      (c₁ c₂ e₁ e₂ : Fin n × Fin n),
      IsPartialLatinSquare P ∧
      L c₁.1 c₁.2 ≠ L c₁.1 e₁.2 ∧
      c₁ ≠ c₂ ∧ (P c₁.1 c₁.2).isSome ∧ (P c₂.1 c₂.2).isSome ∧
      e₁ ≠ e₂ ∧ P e₁.1 e₁.2 = none ∧ P e₂.1 e₂.2 = none := by
  have hne0 : NeZero n := ⟨by omega⟩
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have h01 : z0 ≠ z1 := fun h ↦ by simpa [z0, z1] using congrArg Fin.val h
  let P : Fin n → Fin n → Option (Fin n) := fun r c ↦
    if r = z0 ∧ c = z0 then some z0
    else if r = z1 ∧ c = z1 then some z1
    else none
  have hp_iff {r c s : Fin n} :
      P r c = some s ↔ (r = z0 ∧ c = z0 ∧ s = z0) ∨ (r = z1 ∧ c = z1 ∧ s = z1) := by
    dsimp only [P]
    split_ifs with h0 h1
    · rcases h0 with ⟨rfl, rfl⟩
      simp [h01, eq_comm]
    · rcases h1 with ⟨rfl, rfl⟩
      simp [h01.symm, eq_comm]
    · refine ⟨(fun h ↦ by cases h), fun h ↦ ?_⟩
      rcases h with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · exact (h0 ⟨rfl, rfl⟩).elim
      · exact (h1 ⟨rfl, rfl⟩).elim
  have hP : IsPartialLatinSquare P := by
    refine ⟨fun r c₁ c₂ s h₁ h₂ ↦ ?_, fun c r₁ r₂ s h₁ h₂ ↦ ?_⟩
    · rcases hp_iff.mp h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases hp_iff.mp h₂ with ⟨_, rfl, hs⟩ | ⟨_, rfl, hs⟩ <;>
        first | rfl | exact (h01 hs).elim | exact (h01 hs.symm).elim
    · rcases hp_iff.mp h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases hp_iff.mp h₂ with ⟨rfl, _, hs⟩ | ⟨rfl, _, hs⟩ <;>
        first | rfl | exact (h01 hs).elim | exact (h01 hs.symm).elim
  refine ⟨P, _root_.LatinSquare.add (Fin n), (z0, z0), (z1, z1), (z0, z1), (z1, z0), hP,
    fun h ↦ h01 ((_root_.LatinSquare.add (Fin n)).row_injective z0 h),
    fun h ↦ h01 (congrArg Prod.fst h), ?_, ?_, fun h ↦ h01 (congrArg Prod.fst h), ?_, ?_⟩ <;>
    simp [P, h01, h01.symm]

end MainTheorems

section RestrictedCompletionTheorem2

/-- **Necessity of the symbol-multiplicity bound in Andrén–Casselgren–Markström restricted
completion**: without bounding `symFilledCount P s ≤ αc * n`, no positive constants $\alpha_c,
\beta_c > 0$ guarantee completion of every row- and column-sparse partial Latin square $P$ avoiding
$A$. -/
theorem not_andren_casselgren_markstrom_without_symFilledCount :
    ¬ ∃ αc βc : ℝ, 0 < αc ∧ 0 < βc ∧
      ∀ (n : ℕ), 0 < n →
        ∀ (P : Fin n → Fin n → Option (Fin n)) (A : Fin n → Fin n → Finset (Fin n)),
          IsPartialLatinSquare P →
          (∀ r, (rowFilledCount P r : ℝ) ≤ αc * (n : ℝ)) →
          (∀ c, (colFilledCount P c : ℝ) ≤ αc * (n : ℝ)) →
          IsSparseForbiddenArray βc A →
          IsCompatiblePartialArray P A →
          ∃ L : LatinSquare (Fin n), PartialExtends P L ∧ L.AvoidsArray A :=
  not_exists_restricted_completion_without_symFilledCount

/-- **Repaired Andrén–Casselgren–Markström Restricted Completion Theorem**: there exist positive
constants $\alpha_c, \beta_c > 0$ such that for every positive integer $n$, every partial Latin
square $P$ of order $n$ with row, column, and symbol fill counts at most $\alpha_c n$, and every
compatible $\beta_c$-sparse forbidden-symbol array $A$ of order $n$, there exists a completion of
$P$ avoiding $A$. -/
theorem andren_casselgren_markstrom_repaired :
    ∃ αc βc : ℝ, 0 < αc ∧ 0 < βc ∧
      ∀ (n : ℕ), 0 < n →
        ∀ (P : Fin n → Fin n → Option (Fin n)) (A : Fin n → Fin n → Finset (Fin n)),
          IsPartialLatinSquare P →
          (∀ r, (rowFilledCount P r : ℝ) ≤ αc * (n : ℝ)) →
          (∀ c, (colFilledCount P c : ℝ) ≤ αc * (n : ℝ)) →
          (∀ s, (symFilledCount P s : ℝ) ≤ αc * (n : ℝ)) →
          IsSparseForbiddenArray βc A →
          IsCompatiblePartialArray P A →
          ∃ L : LatinSquare (Fin n), PartialExtends P L ∧ L.AvoidsArray A := by
  obtain ⟨αc, βc, hα, hβ, H⟩ := exists_restricted_completion_constants
  refine ⟨αc, βc, hα, hβ, fun n hn P A hP hrow hcol hsym hA hcomp ↦ ?_⟩
  have hP_sparse : IsSparsePartialLatinSquare αc P := by
    rw [isSparsePartialLatinSquare_iff, Fintype.card_fin]
    exact ⟨hP, hrow, hcol, hsym⟩
  exact H n hn P A hP_sparse hA hcomp

/-- Special case of Andrén–Casselgren–Markström: every partial Latin square of sufficiently large
order is avoided by some Latin square. -/
theorem andren_casselgren_markstrom_avoidsPartial_of_large_order :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P : Fin n → Fin n → Option (Fin n)),
      IsPartialLatinSquare P →
      ∃ L : LatinSquare (Fin n), L.AvoidsPartial P :=
  exists_latinSquare_avoidsPartial_of_large_order

/-- Linear cuboid layer-extension lower bound from Andrén–Casselgren–Markström: there exists
$\beta_c > 0$ such that for every $n > 0$ and $k \le \beta_c n$, any $k$ Latin squares of order $n$
are simultaneously avoided by some Latin square of order $n$. -/
theorem andren_casselgren_markstrom_linear_cuboid_layers :
    ∃ βc : ℝ, 0 < βc ∧
      ∀ (n : ℕ), 0 < n →
        ∀ (k : ℕ), (k : ℝ) ≤ βc * (n : ℝ) →
          ∀ (F : Fin k → LatinSquare (Fin n)),
            ∃ L : LatinSquare (Fin n), ∀ m : Fin k, L.Avoids (F m) :=
  exists_linear_layer_bound_latinSquare_avoiding

end RestrictedCompletionTheorem2

end LatinSquare

end Papers.arxiv_2610_20008
