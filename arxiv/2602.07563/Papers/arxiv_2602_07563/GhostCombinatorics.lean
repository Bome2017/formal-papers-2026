module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Moment generating
   functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 (v1),
   https://arxiv.org/abs/2602.07563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07563.Combinatorics
import Mathlib.Tactic

/-!
# Ghost-Cloning Reduction, Ghost Locality, Ghost Nesting, and Piecewise-Linear Costs

This module develops the ghost-cloning reduction, ghost locality, outside-column optimality
characterization, ghost nesting, and piecewise-linear last-ghost-edge cost formulas in Lean with
standard axioms for `arXiv:2602.07563v1`.

Cloning the ghost vertex $g$ into one copy $g_b$ per vertex $b \in B$ (with large penalty cost on
off-diagonal ghost edges $(g_{b_1}, b_2)$ for $b_1 \neq b_2$) embeds extended ghost $k$-matchings
on $(A + g, B)$ as ordinary bipartite $k$-matchings on $(A \oplus B, B)$. Transporting ordinary
locality and ordinary nesting across this cloning embedding yields sharp ghost locality, the
outside-column-minima optimality criterion used in the conditioning step of `\label{L:forward}`,
ghost nesting, and the piecewise-linear behavior of $C_{k,m,n}$ as a function of the cost $x$ of
the last ghost edge $(g, b_n)$.

## Main declarations

- `Papers.arxiv_2602_07563.IsSubgraphGhostKMatching`,
  `Papers.arxiv_2602_07563.embedSubgraphGhostEdge`,
  `Papers.arxiv_2602_07563.subgraphGhostKMatchingEquiv`,
  `Papers.arxiv_2602_07563.minSubgraphGhostCost`: induced subgraph ghost $k$-matchings on
  $(A + g, B - b_n)$ and minimum subgraph ghost matching costs.
- `Papers.arxiv_2602_07563.ghostToClonedMatching`: canonical ghost-cloning injection sending a
  ghost $k$-matching on `Option A × B` to an ordinary $k$-matching on `(A ⊕ B) × B`.
- `Papers.arxiv_2602_07563.exists_cheaper_isGhostKMatching_local`: sharp ghost-locality theorem
  guaranteeing `#(matchedOrdinary M' \ matchedOrdinary M) + #(ghostEdgeSet M' \ ghostEdgeSet M) ≤ 1`
  for a strictly cheaper ghost $k$-matching $M'$.
- `Papers.arxiv_2602_07563.not_ghostLocality_literal_counterexample`: counterexample on
  `A = B = Fin 2` with strictly positive costs and unique minimum-cost matchings of every size
  showing that the literal equality-one disjunction in `\label{L:ghostLocality}` fails when `M'`
  re-pairs the already-matched ordinary vertices of $A$ while keeping the same ghost edges.
- `Papers.arxiv_2602_07563.isMinGhostKMatching_iff_outsideMin`: optimality characterization of a
  ghost $k$-matching purely from edges incident to `matchedOrdinary M`, `ghostEdgeSet M`, and the
  minimum outside edge cost in each column of $B$.
- `Papers.arxiv_2602_07563.exists_minCost_isGhostKMatching_nesting`,
  `Papers.arxiv_2602_07563.ghostNesting_of_unique_min`: ghost nesting between $(A + g, B - b_0)$
  and $(A + g, B)$ in both existential and unique-optimum forms, including the two-case dichotomy
  for the unique new edge.
- `Papers.arxiv_2602_07563.minCostWithoutLastGhost`,
  `Papers.arxiv_2602_07563.minGhostMatchingCost_update_lastGhost_eq`,
  `Papers.arxiv_2602_07563.minGhostMatchingCost_update_lastGhost_zero`,
  `Papers.arxiv_2602_07563.lastGhost_mem_min_iff`,
  `Papers.arxiv_2602_07563.lastGhost_mem_unique_min_iff`: piecewise-linear formula
  `min (minSubgraphGhostCost (k - 1) m n cost + x) (minCostWithoutLastGhost k m n cost)` for the
  minimum ghost $k$-matching cost as a function of the cost $x$ of $(g, b_n)$.

## Source correspondence

- `\label{S:ghost}` (`Moments1.tex`, lines 5435–5444): `IsSubgraphGhostKMatching`,
  `subgraphGhostKMatchingEquiv`, `minSubgraphGhostCost`.
- `\label{F:behavior}` (`Moments1.tex`, lines 5807–5826, 5842–5850): `minCostWithoutLastGhost`,
  `minGhostMatchingCost_update_lastGhost_eq`, `minGhostMatchingCost_update_lastGhost_zero`,
  `lastGhost_mem_min_iff`, `lastGhost_mem_unique_min_iff`.
- `\label{L:ghostLocality}` (`Moments1.tex`, lines 5912–5917, 5955): `ghostToClonedMatching`,
  `exists_cheaper_isGhostKMatching_local`, `not_ghostLocality_literal_counterexample`,
  `isMinGhostKMatching_iff_outsideMin`.
- `\label{L:ghostNesting}` (`Moments1.tex`, lines 5919–5928):
  `exists_minCost_isGhostKMatching_nesting`, `ghostNesting_of_unique_min`.

## Formalization Notes

- In `\label{L:ghostLocality}` (`Moments1.tex`, lines 5915–5917, `arXiv:2602.07563v1`), cloning the
  ghost vertex into $n$ copies and applying `\label{L:locality}` guarantees a cheaper ghost
  $k$-matching $M'$ satisfying
  `#(matchedOrdinary M' \ matchedOrdinary M) + #(ghostEdgeSet M' \ ghostEdgeSet M) ≤ 1`, whereas the
  literal statement writes equality `= 1` in both branches of its disjunction. When an alternating
  cycle or even-length alternating path re-pairs the already-matched ordinary vertices of $A$
  without changing the set of ghost edges, `#(matchedOrdinary M' \ matchedOrdinary M) = 0` and
  `#(ghostEdgeSet M' \ ghostEdgeSet M) = 0`. `not_ghostLocality_literal_counterexample` exhibits
  strictly positive edge costs with unique optimal ghost matchings of all sizes on
  $A = B = \mathrm{Fin}\,2$ where the literal equality-one disjunction fails, while
  `exists_cheaper_isGhostKMatching_local` and `isMinGhostKMatching_iff_outsideMin` establish the
  sharp `≤ 1` bound and confirm that the conditioning step in `\label{L:forward}` (`Moments1.tex`,
  line 5955) holds unchanged.
-/

public section

namespace Papers.arxiv_2602_07563

/-! ### Section 1: Induced Subgraph Ghost Matchings -/

section SubgraphGhostMatchings

/-- An extended ghost $k$-matching on the induced subgraph $(A + g, B - b_n)$, represented inside
`Option (Fin m) × Fin n` as a ghost $k$-matching avoiding the last vertex `⟨n - 1, _⟩` when
`1 ≤ n`. -/
def IsSubgraphGhostKMatching (k m n : ℕ) (M : Finset (Option (Fin m) × Fin n)) : Prop :=
  IsGhostKMatching k M ∧ ∀ e ∈ M, ∀ hn : 1 ≤ n, e.2 ≠ ⟨n - 1, by omega⟩

@[simp, grind =]
theorem isSubgraphGhostKMatching_iff {k m n : ℕ} {M : Finset (Option (Fin m) × Fin n)} :
    IsSubgraphGhostKMatching k m n M ↔
      IsGhostKMatching k M ∧ ∀ e ∈ M, ∀ hn : 1 ≤ n, e.2 ≠ ⟨n - 1, by omega⟩ := by rfl

/-- Embedding of edges of `(A + g, Fin (n - 1))` into `(A + g, Fin n)` via inclusion on the first
`n - 1` vertices of `Fin n`. -/
def embedSubgraphGhostEdge (m n : ℕ) :
    (Option (Fin m) × Fin (n - 1)) ↪ (Option (Fin m) × Fin n) where
  toFun e := (e.1, ⟨e.2.1, by omega⟩)
  inj' := by
    rintro ⟨o₁, ⟨j₁, _⟩⟩ ⟨o₂, ⟨j₂, _⟩⟩ h
    cases congrArg Prod.fst h
    cases congrArg (fun x : Option (Fin m) × Fin n ↦ x.2.1) h
    rfl

@[simp]
theorem embedSubgraphGhostEdge_apply (m n : ℕ) (e : Option (Fin m) × Fin (n - 1)) :
    embedSubgraphGhostEdge m n e = (e.1, ⟨e.2.1, by omega⟩) := by rfl

private def unembedSubgraphGhostMatch {m n : ℕ}
    (M : Finset (Option (Fin m) × Fin n)) : Finset (Option (Fin m) × Fin (n - 1)) :=
  Finset.univ.filter fun e ↦ embedSubgraphGhostEdge m n e ∈ M

private lemma mem_unembedSubgraphGhostMatch {m n : ℕ}
    {M : Finset (Option (Fin m) × Fin n)} {e : Option (Fin m) × Fin (n - 1)} :
    e ∈ unembedSubgraphGhostMatch M ↔ embedSubgraphGhostEdge m n e ∈ M := by
  simp [unembedSubgraphGhostMatch]

private lemma map_unembedSubgraphGhostMatch {k m n : ℕ} (hn : 1 ≤ n)
    {M : Finset (Option (Fin m) × Fin n)} (hM : IsSubgraphGhostKMatching k m n M) :
    (unembedSubgraphGhostMatch M).map (embedSubgraphGhostEdge m n) = M := by
  ext ⟨o, ⟨j, hj⟩⟩
  simp only [Finset.mem_map, mem_unembedSubgraphGhostMatch]
  refine ⟨fun ⟨_, he, heq⟩ ↦ heq ▸ he, fun hmem ↦ ?_⟩
  have hne : (⟨j, hj⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := hM.2 (o, ⟨j, hj⟩) hmem hn
  have hval : j ≠ n - 1 := fun hv ↦ hne (Fin.ext hv)
  exact ⟨(o, ⟨j, by omega⟩), hmem, rfl⟩

/-- Bijection between `ghostKMatchings m (n - 1) k` and subgraph ghost $k$-matchings on
`Option (Fin m) × Fin n` when `1 ≤ n`. -/
def subgraphGhostKMatchingEquiv {k m n : ℕ} (hn : 1 ≤ n) :
    {M : Finset (Option (Fin m) × Fin (n - 1)) // IsGhostKMatching k M} ≃
      {M : Finset (Option (Fin m) × Fin n) // IsSubgraphGhostKMatching k m n M} where
  toFun M :=
    ⟨M.1.map (embedSubgraphGhostEdge m n), by
      rcases (isGhostKMatching_def k M.1).mp M.2 with ⟨hc, h2, ha⟩
      refine ⟨(isGhostKMatching_def k _).mpr ⟨by simp [hc], ?_, ?_⟩, ?_⟩
      · intro e₁ he₁ e₂ he₂ hsnd
        rcases Finset.mem_map.mp he₁ with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_map.mp he₂ with ⟨x₂, hx₂, rfl⟩
        rw [h2 x₁ hx₁ x₂ hx₂ (Fin.ext (by simpa using congrArg Fin.val hsnd))]
      · intro e₁ he₁ e₂ he₂ a ha₁ ha₂
        rcases Finset.mem_map.mp he₁ with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_map.mp he₂ with ⟨x₂, hx₂, rfl⟩
        rw [ha x₁ hx₁ x₂ hx₂ a ha₁ ha₂]
      · intro e he _ hlast
        rcases Finset.mem_map.mp he with ⟨⟨_, ⟨j, hj⟩⟩, -, rfl⟩
        have hval : j = n - 1 := congrArg Fin.val hlast
        omega⟩
  invFun M :=
    ⟨unembedSubgraphGhostMatch M.1, by
      have hmap := map_unembedSubgraphGhostMatch hn M.2
      rcases (isGhostKMatching_def k M.1).mp M.2.1 with ⟨hcM, h2M, haM⟩
      refine (isGhostKMatching_def k _).mpr
        ⟨?_, fun e₁ he₁ e₂ he₂ h2 ↦ ?_, fun e₁ he₁ e₂ he₂ a ha₁ ha₂ ↦ ?_⟩
      · have hc : ((unembedSubgraphGhostMatch M.1).map (embedSubgraphGhostEdge m n)).card = k :=
          hmap.symm ▸ hcM
        simpa using hc
      · exact (embedSubgraphGhostEdge m n).injective (h2M _
          (mem_unembedSubgraphGhostMatch.mp he₁) _ (mem_unembedSubgraphGhostMatch.mp he₂)
          (by simp [h2]))
      · exact (embedSubgraphGhostEdge m n).injective (haM _
          (mem_unembedSubgraphGhostMatch.mp he₁) _ (mem_unembedSubgraphGhostMatch.mp he₂)
          a ha₁ ha₂)⟩
  left_inv M := by
    apply Subtype.ext; ext ⟨o, b⟩
    simp only [mem_unembedSubgraphGhostMatch, Finset.mem_map]
    exact ⟨fun ⟨_, he, h⟩ ↦ (embedSubgraphGhostEdge m n).injective h ▸ he,
      fun h ↦ ⟨(o, b), h, rfl⟩⟩
  right_inv M := Subtype.ext (map_unembedSubgraphGhostMatch hn M.2)

/-- Cost preservation of `subgraphGhostKMatchingEquiv`. -/
@[simp]
theorem matchingCost_subgraphGhostKMatchingEquiv {k m n : ℕ} (hn : 1 ≤ n)
    (cost : Option (Fin m) × Fin n → ℝ)
    (M : {M : Finset (Option (Fin m) × Fin (n - 1)) // IsGhostKMatching k M}) :
    matchingCost cost (subgraphGhostKMatchingEquiv hn M).1 =
      matchingCost (fun e ↦ cost (embedSubgraphGhostEdge m n e)) M.1 := by
  rw [matchingCost_def, matchingCost_def]
  exact Finset.sum_map M.1 (embedSubgraphGhostEdge m n) cost

/-- Minimum ghost $k$-matching cost on the induced subgraph $(A + g, B - b_n)$. -/
noncomputable def minSubgraphGhostCost (k m n : ℕ) (cost : Option (Fin m) × Fin n → ℝ) : ℝ :=
  minGhostMatchingCost k m (n - 1) (fun e ↦ cost (embedSubgraphGhostEdge m n e))

/-- Definitional unfolding of `minSubgraphGhostCost`. -/
theorem minSubgraphGhostCost_def (k m n : ℕ) (cost : Option (Fin m) × Fin n → ℝ) :
    minSubgraphGhostCost k m n cost =
      minGhostMatchingCost k m (n - 1) (fun e ↦ cost (e.1, ⟨e.2.1, by omega⟩)) := by rfl

/-- Attainment of `minSubgraphGhostCost` by an `IsSubgraphGhostKMatching` when `1 ≤ n` and
`k ≤ n - 1`. -/
theorem exists_isSubgraphGhostKMatching_matchingCost_eq {k m n : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n - 1) (cost : Option (Fin m) × Fin n → ℝ) :
    ∃ M : Finset (Option (Fin m) × Fin n),
      IsSubgraphGhostKMatching k m n M ∧
        matchingCost cost M = minSubgraphGhostCost k m n cost := by
  obtain ⟨M₀, hM₀, hmin⟩ :=
    exists_isGhostKMatching_matchingCost_eq hk (fun e ↦ cost (embedSubgraphGhostEdge m n e))
  exact ⟨(subgraphGhostKMatchingEquiv hn ⟨M₀, hM₀⟩).1,
    (subgraphGhostKMatchingEquiv hn ⟨M₀, hM₀⟩).2,
    (matchingCost_subgraphGhostKMatchingEquiv hn cost ⟨M₀, hM₀⟩).trans hmin⟩

/-- Every `IsSubgraphGhostKMatching` has cost at least `minSubgraphGhostCost` when `1 ≤ n`. -/
theorem minSubgraphGhostCost_le_of_isSubgraphGhostKMatching {k m n : ℕ} (hn : 1 ≤ n)
    {cost : Option (Fin m) × Fin n → ℝ} {M : Finset (Option (Fin m) × Fin n)}
    (hM : IsSubgraphGhostKMatching k m n M) :
    minSubgraphGhostCost k m n cost ≤ matchingCost cost M := by
  let M₀ := (subgraphGhostKMatchingEquiv hn).symm ⟨M, hM⟩
  have heq : (subgraphGhostKMatchingEquiv hn M₀).1 = M := by simp [M₀]
  rw [← heq, matchingCost_subgraphGhostKMatchingEquiv]
  exact minGhostMatchingCost_le_of_isGhostKMatching M₀.2

end SubgraphGhostMatchings

/-! ### Section 2: Ghost-Cloning Reduction, Ghost Locality, and Outside-Column Optimality -/

section GhostLocalityAndNesting

/-- Cloning injection sending each edge `(some a, b)` to `(Sum.inl a, b)` and each ghost edge
`(none, b)` to its dedicated copy `(Sum.inr b, b)`. -/
def ghostCloneEdge {A B : Type*} : (Option A × B) ↪ ((A ⊕ B) × B) where
  toFun e :=
    match e.1 with
    | some a => (Sum.inl a, e.2)
    | none => (Sum.inr e.2, e.2)
  inj' := by
    rintro ⟨_ | a₁, b₁⟩ ⟨_ | a₂, b₂⟩ h
    · cases congrArg Prod.snd h; rfl
    · exact nomatch congrArg Prod.fst h
    · exact nomatch congrArg Prod.fst h
    · cases Sum.inl.inj (congrArg Prod.fst h)
      cases congrArg Prod.snd h
      rfl

@[simp]
theorem ghostCloneEdge_some {A B : Type*} (a : A) (b : B) :
    ghostCloneEdge (some a, b) = (Sum.inl a, b) := by rfl

@[simp]
theorem ghostCloneEdge_none {A B : Type*} (b : B) :
    ghostCloneEdge ((none : Option A), b) = (Sum.inr b, b) := by rfl

/-- Canonical ghost-cloning map sending a ghost matching `M` on `Option A × B` to an ordinary
bipartite matching on `(A ⊕ B) × B`. -/
def ghostToClonedMatching {A B : Type*} (M : Finset (Option A × B)) : Finset ((A ⊕ B) × B) :=
  M.map ghostCloneEdge

@[simp]
theorem mem_ghostToClonedMatching {A B : Type*} {M : Finset (Option A × B)}
    {x : (A ⊕ B) × B} :
    x ∈ ghostToClonedMatching M ↔
      (∃ a, x = (Sum.inl a, x.2) ∧ (some a, x.2) ∈ M) ∨
      (x = (Sum.inr x.2, x.2) ∧ (none, x.2) ∈ M) := by
  rcases x with ⟨u, b⟩
  simp only [ghostToClonedMatching, Finset.mem_map]
  constructor
  · rintro ⟨⟨_ | a, b'⟩, hmem, heq⟩
    · simp only [ghostCloneEdge_none, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq; exact Or.inr ⟨rfl, hmem⟩
    · simp only [ghostCloneEdge_some, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq; exact Or.inl ⟨a, rfl, hmem⟩
  · rintro (⟨a, heq, hmem⟩ | ⟨heq, hmem⟩)
    · cases heq; exact ⟨(some a, b), hmem, rfl⟩
    · cases heq; exact ⟨(none, b), hmem, rfl⟩

/-- `ghostToClonedMatching` maps every ghost $k$-matching on `Option A × B` to an ordinary
bipartite $k$-matching on `(A ⊕ B) × B`. -/
theorem IsGhostKMatching.isBipartiteKMatching_ghostToClonedMatching {A B : Type*} {k : ℕ}
    {M : Finset (Option A × B)} (hM : IsGhostKMatching k M) :
    IsBipartiteKMatching k (ghostToClonedMatching M) := by
  rcases (isGhostKMatching_def k M).mp hM with ⟨hc, h2M, haM⟩
  refine (isBipartiteKMatching_def k _).mpr
    ⟨by simp [ghostToClonedMatching, hc], fun e₁ he₁ e₂ he₂ h1 ↦ ?_,
      fun e₁ he₁ e₂ he₂ h2 ↦ ?_⟩
  · rcases Finset.mem_map.mp he₁ with ⟨⟨_ | a₁, b₁⟩, hm₁, rfl⟩ <;>
      rcases Finset.mem_map.mp he₂ with ⟨⟨_ | a₂, b₂⟩, hm₂, rfl⟩
    · simp only [ghostCloneEdge_none, Prod.mk.injEq, Sum.inr.injEq, and_self] at h1 ⊢
      exact h1
    · exact nomatch h1
    · exact nomatch h1
    · simp only [ghostCloneEdge_some, Prod.mk.injEq, Sum.inl.injEq] at h1 ⊢
      subst h1
      exact ⟨rfl, congrArg Prod.snd (haM _ hm₁ _ hm₂ a₁ rfl rfl)⟩
  · rcases Finset.mem_map.mp he₁ with ⟨x₁, hm₁, rfl⟩
    rcases Finset.mem_map.mp he₂ with ⟨x₂, hm₂, rfl⟩
    have h2' : x₁.2 = x₂.2 := by
      rcases x₁ with ⟨_ | a₁, b₁⟩ <;> rcases x₂ with ⟨_ | a₂, b₂⟩ <;> simpa using h2
    rw [h2M x₁ hm₁ x₂ hm₂ h2']

private def clonedEdgeValid {A B : Type*} (x : (A ⊕ B) × B) : Prop :=
  match x.1 with
  | Sum.inl _ => True
  | Sum.inr b' => b' = x.2

private def uncloneEdge {A B : Type*} (x : (A ⊕ B) × B) : Option A × B :=
  match x.1 with
  | Sum.inl a => (some a, x.2)
  | Sum.inr _ => (none, x.2)

private lemma uncloneEdge_snd {A B : Type*} (x : (A ⊕ B) × B) : (uncloneEdge x).2 = x.2 := by
  rcases x with ⟨_ | _, _⟩ <;> rfl

private lemma ghostCloneEdge_uncloneEdge {A B : Type*} {x : (A ⊕ B) × B}
    (hx : clonedEdgeValid x) : ghostCloneEdge (uncloneEdge x) = x := by
  rcases x with ⟨a | b', b⟩
  · rfl
  · simp only [clonedEdgeValid] at hx; subst hx; rfl

private lemma isGhostKMatching_image_uncloneEdge {A B : Type*} [DecidableEq A] [DecidableEq B]
    {k : ℕ} {N : Finset ((A ⊕ B) × B)} (hN : IsBipartiteKMatching k N) :
    IsGhostKMatching k (N.image uncloneEdge) := by
  rcases (isBipartiteKMatching_def k N).mp hN with ⟨hcN, h1N, h2N⟩
  have hinj : Set.InjOn uncloneEdge N := fun x₁ hx₁ x₂ hx₂ heq ↦
    h2N x₁ hx₁ x₂ hx₂ (by rw [← uncloneEdge_snd x₁, ← uncloneEdge_snd x₂, heq])
  refine (isGhostKMatching_def k _).mpr ⟨(Finset.card_image_of_injOn hinj).trans hcN,
    fun e₁ he₁ e₂ he₂ h2 ↦ ?_, fun e₁ he₁ e₂ he₂ a ha₁ ha₂ ↦ ?_⟩
  · rcases Finset.mem_image.mp he₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨x₂, hx₂, rfl⟩
    rw [uncloneEdge_snd, uncloneEdge_snd] at h2
    rw [h2N x₁ hx₁ x₂ hx₂ h2]
  · rcases Finset.mem_image.mp he₁ with ⟨⟨u₁, b₁⟩, hx₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨⟨u₂, b₂⟩, hx₂, rfl⟩
    cases u₁ with
    | inr _ => exact nomatch ha₁
    | inl a₁ =>
      cases u₂ with
      | inr _ => exact nomatch ha₂
      | inl a₂ =>
        cases ha₁; cases ha₂
        rw [h1N _ hx₁ _ hx₂ rfl]

private lemma matchedLeft_ghostToClonedMatching {A B : Type*} [DecidableEq A] [DecidableEq B]
    (M : Finset (Option A × B)) :
    matchedLeft (ghostToClonedMatching M) =
      (matchedOrdinary M).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (ghostMatchedB M).map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext u
  cases u with
  | inl a => simp [mem_matchedLeft]
  | inr b => simp [mem_matchedLeft]

private lemma matchedRight_ghostToClonedMatching {A B : Type*} [DecidableEq B]
    (M : Finset (Option A × B)) :
    matchedRight (ghostToClonedMatching M) = M.image Prod.snd := by
  ext b
  simp only [mem_matchedRight, mem_ghostToClonedMatching, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨u, (⟨a, _, hm⟩ | ⟨_, hm⟩)⟩
    · exact ⟨some a, b, hm, rfl⟩
    · exact ⟨none, b, hm, rfl⟩
  · rintro ⟨_ | a, _, hm, rfl⟩
    · exact ⟨Sum.inr _, Or.inr ⟨rfl, hm⟩⟩
    · exact ⟨Sum.inl a, Or.inl ⟨a, rfl, hm⟩⟩

private def clonedCost {A B : Type*} [DecidableEq B] (cost : Option A × B → ℝ) (P : ℝ)
    (x : (A ⊕ B) × B) : ℝ :=
  match x.1 with
  | Sum.inl a => cost (some a, x.2)
  | Sum.inr b' => if b' = x.2 then cost (none, x.2) else P

private lemma matchingCost_ghostToClonedMatching {A B : Type*} [DecidableEq B]
    (cost : Option A × B → ℝ) (P : ℝ) (M : Finset (Option A × B)) :
    matchingCost (clonedCost cost P) (ghostToClonedMatching M) = matchingCost cost M := by
  rw [ghostToClonedMatching, matchingCost_def, matchingCost_def, Finset.sum_map]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases e with ⟨_ | a, b⟩ <;> simp [clonedCost]

private lemma clonedEdgeValid_of_cost_le {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] {k : ℕ}
    {cost : Option A × B → ℝ} {N : Finset ((A ⊕ B) × B)} (hN : IsBipartiteKMatching k N)
    {Bnd : ℝ}
    (h_le : matchingCost (clonedCost cost (|Bnd| + ∑ e : Option A × B, |cost e| + 1)) N ≤ Bnd) :
    ∀ x ∈ N, clonedEdgeValid x := by
  classical
  rcases (isBipartiteKMatching_def k N).mp hN with ⟨_, _, h2N⟩
  let S := ∑ e : Option A × B, |cost e|
  let P := |Bnd| + S + 1
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hP0 : 0 ≤ P := by positivity
  have hinj : Set.InjOn uncloneEdge N := fun x₁ hx₁ x₂ hx₂ heq ↦
    h2N x₁ hx₁ x₂ hx₂ (by rw [← uncloneEdge_snd x₁, ← uncloneEdge_snd x₂, heq])
  intro x hx
  rcases x with ⟨a | b', b⟩
  · trivial
  · simp only [clonedEdgeValid]
    by_contra hne
    have hsplit : matchingCost (clonedCost cost P) N =
        P + ∑ y ∈ N.erase (Sum.inr b', b), clonedCost cost P y := by
      rw [matchingCost_def, ← Finset.add_sum_erase _ _ hx]
      simp [clonedCost, hne]
    have hterm : ∀ y ∈ N.erase (Sum.inr b', b),
        -|cost (uncloneEdge y)| ≤ clonedCost cost P y := by
      rintro ⟨a₁ | b₁, b₂⟩ _
      · simp [clonedCost, uncloneEdge, neg_abs_le]
      · simp only [clonedCost, uncloneEdge]; split_ifs
        · exact neg_abs_le _
        · linarith [abs_nonneg (cost (none, b₂))]
    have hinj_er : Set.InjOn uncloneEdge (N.erase (Sum.inr b', b)) :=
      hinj.mono (Finset.erase_subset _ _)
    have himg : ∑ y ∈ N.erase (Sum.inr b', b), |cost (uncloneEdge y)| ≤ S := by
      have h1 : ∑ e ∈ (N.erase (Sum.inr b', b)).image uncloneEdge, |cost e| =
          ∑ y ∈ N.erase (Sum.inr b', b), |cost (uncloneEdge y)| := Finset.sum_image hinj_er
      rw [← h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
    have hrest_ge : -S ≤ ∑ y ∈ N.erase (Sum.inr b', b), clonedCost cost P y := by
      have h1 := Finset.sum_le_sum hterm
      rw [Finset.sum_neg_distrib] at h1
      linarith
    have := le_abs_self Bnd
    linarith

private lemma ghostToClonedMatching_image_uncloneEdge {A B : Type*} [DecidableEq A] [DecidableEq B]
    {N : Finset ((A ⊕ B) × B)} (hval : ∀ x ∈ N, clonedEdgeValid x) :
    ghostToClonedMatching (N.image uncloneEdge) = N := by
  ext x
  simp only [ghostToClonedMatching, Finset.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, heq⟩
    rw [← heq, ghostCloneEdge_uncloneEdge (hval y hy)]
    exact hy
  · intro hx
    exact ⟨uncloneEdge x, ⟨x, hx, rfl⟩, ghostCloneEdge_uncloneEdge (hval x hx)⟩

private lemma sdiff_card_ghostToClonedMatching {A B : Type*} [DecidableEq A] [DecidableEq B]
    (M M' : Finset (Option A × B)) :
    (matchedLeft (ghostToClonedMatching M') \ matchedLeft (ghostToClonedMatching M)).card =
      (matchedOrdinary M' \ matchedOrdinary M).card +
      (ghostEdgeSet M' \ ghostEdgeSet M).card := by
  have heq : matchedLeft (ghostToClonedMatching M') \ matchedLeft (ghostToClonedMatching M) =
      ((matchedOrdinary M' \ matchedOrdinary M).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
      ((ghostMatchedB M' \ ghostMatchedB M).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    ext u
    rw [matchedLeft_ghostToClonedMatching, matchedLeft_ghostToClonedMatching]
    cases u with
    | inl a => simp
    | inr b => simp
  have hdisj : Disjoint
      ((matchedOrdinary M' \ matchedOrdinary M).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((ghostMatchedB M' \ ghostMatchedB M).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    refine Finset.disjoint_left.mpr fun u h1 h2 ↦ ?_
    rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
    exact nomatch h
  have hghost_card : (ghostMatchedB M' \ ghostMatchedB M).card =
      (ghostEdgeSet M' \ ghostEdgeSet M).card := by
    refine Finset.card_bij (fun b _ ↦ ((none : Option A), b))
      (fun b hb ↦ by
        rcases Finset.mem_sdiff.mp hb with ⟨h1, h2⟩
        exact Finset.mem_sdiff.mpr ⟨mem_ghostEdgeSet.mpr ⟨mem_ghostMatchedB.mp h1, rfl⟩,
          fun h ↦ h2 (mem_ghostMatchedB.mpr (mem_ghostEdgeSet.mp h).1)⟩)
      (fun _ _ _ _ h ↦ congrArg Prod.snd h) ?_
    rintro ⟨_ | a, b⟩ he
    · rcases Finset.mem_sdiff.mp he with ⟨h1, h2⟩
      exact ⟨b, Finset.mem_sdiff.mpr ⟨mem_ghostMatchedB.mpr (mem_ghostEdgeSet.mp h1).1,
        fun h ↦ h2 (mem_ghostEdgeSet.mpr ⟨mem_ghostMatchedB.mp h, rfl⟩)⟩, rfl⟩
    · rcases Finset.mem_sdiff.mp he with ⟨h1, _⟩
      exact nomatch (mem_ghostEdgeSet.mp h1).2
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hghost_card]

/-- Sharp ghost locality: if `M` is an extended ghost $k$-matching on finite vertex types `A` and
`B` that does not have minimum total cost, there exists a strictly cheaper ghost $k$-matching `M'`
introducing at most one new ordinary left vertex or ghost edge in total
(`#(matchedOrdinary M' \ matchedOrdinary M) + #(ghostEdgeSet M' \ ghostEdgeSet M) ≤ 1`) and at most
one new vertex of `B` (`#(M'.image Prod.snd \ M.image Prod.snd) ≤ 1`). -/
theorem exists_cheaper_isGhostKMatching_local {A B : Type*} [Finite A] [Finite B]
    [DecidableEq A] [DecidableEq B] {k : ℕ} {cost : Option A × B → ℝ}
    {M : Finset (Option A × B)} (hM : IsGhostKMatching k M)
    (hcheaper : ∃ M'', IsGhostKMatching k M'' ∧ matchingCost cost M'' < matchingCost cost M) :
    ∃ M', IsGhostKMatching k M' ∧
      matchingCost cost M' < matchingCost cost M ∧
      (matchedOrdinary M' \ matchedOrdinary M).card +
        (ghostEdgeSet M' \ ghostEdgeSet M).card ≤ 1 ∧
      (M'.image Prod.snd \ M.image Prod.snd).card ≤ 1 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  obtain ⟨M'', hM'', hlt''⟩ := hcheaper
  let P := |matchingCost cost M| + ∑ e : Option A × B, |cost e| + 1
  have hM_cl := hM.isBipartiteKMatching_ghostToClonedMatching
  have hM''_cl := hM''.isBipartiteKMatching_ghostToClonedMatching
  have hcheaper_cl : ∃ N'', IsBipartiteKMatching k N'' ∧
      matchingCost (clonedCost cost P) N'' <
        matchingCost (clonedCost cost P) (ghostToClonedMatching M) := by
    refine ⟨ghostToClonedMatching M'', hM''_cl, ?_⟩
    rwa [matchingCost_ghostToClonedMatching, matchingCost_ghostToClonedMatching]
  obtain ⟨N', hN', hN'lt, hL, hR⟩ := exists_cheaper_isBipartiteKMatching_local hM_cl hcheaper_cl
  rw [matchingCost_ghostToClonedMatching] at hN'lt
  have hval := clonedEdgeValid_of_cost_le hN' hN'lt.le
  let M' := N'.image uncloneEdge
  have hM' : IsGhostKMatching k M' := isGhostKMatching_image_uncloneEdge hN'
  have hcl_eq : ghostToClonedMatching M' = N' := ghostToClonedMatching_image_uncloneEdge hval
  have hcost_M' : matchingCost cost M' = matchingCost (clonedCost cost P) N' := by
    rw [← hcl_eq, matchingCost_ghostToClonedMatching]
  rw [← hcl_eq, sdiff_card_ghostToClonedMatching] at hL
  rw [← hcl_eq, matchedRight_ghostToClonedMatching, matchedRight_ghostToClonedMatching] at hR
  exact ⟨M', hM', hcost_M' ▸ hN'lt, hL, hR⟩

private def counterexampleGhostCost : Option (Fin 2) × Fin 2 → ℝ
  | (some 0, 0) => 5
  | (some 0, 1) => 1
  | (some 1, 0) => 2
  | (some 1, 1) => 6
  | (none, 0) => 20
  | (none, 1) => 21

/-- Counterexample on `A = B = Fin 2` with strictly positive edge costs and unique minimum-cost
ghost matchings for every size `k ∈ {0, 1, 2}` showing that the literal `"exact one"` disjunction
for ghost locality does not hold when `M'` re-pairs the same ordinary vertices of `A` and keeps
the same ghost edges: for `k = 2` and `M = {(some 0, 0), (some 1, 1)}` (cost `11`), the unique
cheaper ghost $2$-matching is `M' = {(some 0, 1), (some 1, 0)}` (cost `3`), which satisfies
`matchedOrdinary M' = matchedOrdinary M = {0, 1}` and `ghostEdgeSet M' = ghostEdgeSet M = ∅`. -/
theorem not_ghostLocality_literal_counterexample :
    ∃ (cost : Option (Fin 2) × Fin 2 → ℝ) (M : Finset (Option (Fin 2) × Fin 2)),
      (∀ e, 0 < cost e) ∧
      (∀ j ≤ 2, ∃! M₀ : Finset (Option (Fin 2) × Fin 2),
        IsGhostKMatching j M₀ ∧ matchingCost cost M₀ = minGhostMatchingCost j 2 2 cost) ∧
      IsGhostKMatching 2 M ∧
      minGhostMatchingCost 2 2 2 cost < matchingCost cost M ∧
      ¬ ∃ M' : Finset (Option (Fin 2) × Fin 2),
          IsGhostKMatching 2 M' ∧
          matchingCost cost M' < matchingCost cost M ∧
          (((matchedOrdinary M' \ matchedOrdinary M).card = 1 ∧
              ghostEdgeSet M' = ghostEdgeSet M) ∨
           ((ghostEdgeSet M' \ ghostEdgeSet M).card = 1 ∧
              matchedOrdinary M' = matchedOrdinary M)) := by
  let cost := counterexampleGhostCost
  let M : Finset (Option (Fin 2) × Fin 2) := {(some 0, 0), (some 1, 1)}
  let M_opt : Finset (Option (Fin 2) × Fin 2) := {(some 0, 1), (some 1, 0)}
  have hM_is : IsGhostKMatching 2 M := by decide
  have hM_opt : IsGhostKMatching 2 M_opt := by decide
  have hcost₂ : matchingCost cost M_opt = 3 := by
    rw [matchingCost_def, Finset.sum_pair (by decide)]; norm_num [cost, counterexampleGhostCost]
  have hcM : matchingCost cost M = 11 := by
    rw [matchingCost_def, Finset.sum_pair (by decide)]; norm_num [cost, counterexampleGhostCost]
  refine ⟨cost, M, ?_, ?_, hM_is, ?_, ?_⟩
  · rintro ⟨_ | i, j⟩ <;> fin_cases j <;> try fin_cases i
    all_goals norm_num [cost, counterexampleGhostCost]
  · intro j hj
    interval_cases j
    · refine ⟨∅, ⟨isGhostKMatching_empty, by simp⟩, fun X ⟨hX, _⟩ ↦
        Finset.card_eq_zero.mp ((isGhostKMatching_def 0 X).mp hX).1⟩
    · let M₁ : Finset (Option (Fin 2) × Fin 2) := {(some 0, 1)}
      have hM₁ : IsGhostKMatching 1 M₁ := by decide
      have hcost₁ : matchingCost cost M₁ = 1 := by
        simp [M₁, matchingCost_def, cost, counterexampleGhostCost]
      have hgt₁ : ∀ X : Finset (Option (Fin 2) × Fin 2),
          IsGhostKMatching 1 X → X ≠ M₁ → 1 < matchingCost cost X := by
        intro X hX hne
        obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp ((isGhostKMatching_def 1 X).mp hX).1
        have he : e ≠ (some 0, 1) := fun h ↦ hne (h ▸ rfl)
        rcases e with ⟨_ | i, b⟩ <;> fin_cases b <;> try fin_cases i
        all_goals first | exact (he rfl).elim | norm_num [matchingCost_def, cost,
          counterexampleGhostCost]
      have hmin₁ : minGhostMatchingCost 1 2 2 cost = 1 := by
        refine le_antisymm (hcost₁ ▸ minGhostMatchingCost_le_of_isGhostKMatching hM₁) ?_
        obtain ⟨X, hX, heq⟩ := exists_isGhostKMatching_matchingCost_eq (by decide : 1 ≤ 2) cost
        rw [← heq]
        by_cases hXM₁ : X = M₁
        · rw [hXM₁, hcost₁]
        · exact (hgt₁ X hX hXM₁).le
      refine ⟨M₁, ⟨hM₁, hcost₁.trans hmin₁.symm⟩, fun X ⟨hX, hcX⟩ ↦ ?_⟩
      by_contra hne; linarith [hgt₁ X hX hne]
    · have hgt₂ : ∀ X : Finset (Option (Fin 2) × Fin 2),
          IsGhostKMatching 2 X → X ≠ M_opt → 3 < matchingCost cost X := by
        intro X hX hne
        rcases (isGhostKMatching_def 2 X).mp hX with ⟨hcX, _, haX⟩
        have himg : X.image Prod.snd = {0, 1} :=
          Finset.eq_of_subset_of_card_le (by intro b _; fin_cases b <;> simp)
            (by rw [hX.card_image_snd]; decide)
        have h0 : (0 : Fin 2) ∈ X.image Prod.snd := by rw [himg]; simp
        have h1 : (1 : Fin 2) ∈ X.image Prod.snd := by rw [himg]; simp
        rcases Finset.mem_image.mp h0 with ⟨⟨u₀, b₀⟩, hx₀, hb₀⟩
        change b₀ = 0 at hb₀; subst hb₀
        rcases Finset.mem_image.mp h1 with ⟨⟨u₁, b₁⟩, hx₁, hb₁⟩
        change b₁ = 1 at hb₁; subst hb₁
        have hne_pair : ((u₀, (0 : Fin 2)) : Option (Fin 2) × Fin 2) ≠ (u₁, 1) :=
          fun h ↦ nomatch congrArg Prod.snd h
        have hXeq : X = {(u₀, 0), (u₁, 1)} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl <;> assumption
          · rw [hcX, Finset.card_pair hne_pair]
        subst hXeq
        rw [matchingCost_def, Finset.sum_pair hne_pair]
        have hnot_both : ¬ (u₀ = some 1 ∧ u₁ = some 0) := by
          rintro ⟨rfl, rfl⟩; exact hne (by ext e; simp [M_opt, or_comm])
        have hnot_same : ∀ a : Fin 2, ¬ (u₀ = some a ∧ u₁ = some a) := by
          rintro a ⟨rfl, rfl⟩
          exact nomatch haX (some a, 0) (by simp) (some a, 1) (by simp) a rfl rfl
        rcases u₀ with _ | i₀ <;> rcases u₁ with _ | i₁
        · norm_num [cost, counterexampleGhostCost]
        · fin_cases i₁ <;> norm_num [cost, counterexampleGhostCost]
        · fin_cases i₀ <;> norm_num [cost, counterexampleGhostCost]
        · fin_cases i₀ <;> fin_cases i₁
          · exact (hnot_same 0 ⟨rfl, rfl⟩).elim
          · norm_num [cost, counterexampleGhostCost]
          · exact (hnot_both ⟨rfl, rfl⟩).elim
          · exact (hnot_same 1 ⟨rfl, rfl⟩).elim
      have hmin₂ : minGhostMatchingCost 2 2 2 cost = 3 := by
        refine le_antisymm (hcost₂ ▸ minGhostMatchingCost_le_of_isGhostKMatching hM_opt) ?_
        obtain ⟨X, hX, heq⟩ := exists_isGhostKMatching_matchingCost_eq (by decide : 2 ≤ 2) cost
        rw [← heq]
        by_cases hXM : X = M_opt
        · rw [hXM, hcost₂]
        · exact (hgt₂ X hX hXM).le
      refine ⟨M_opt, ⟨hM_opt, hcost₂.trans hmin₂.symm⟩, fun X ⟨hX, hcX⟩ ↦ ?_⟩
      by_contra hne; linarith [hgt₂ X hX hne]
  · linarith [minGhostMatchingCost_le_of_isGhostKMatching (cost := cost) hM_opt]
  · rintro ⟨M', hM', hlt, hdisj⟩
    have hM'_eq : M' = M_opt := by
      rcases (isGhostKMatching_def 2 M').mp hM' with ⟨hcM', _, haM'⟩
      have himg : M'.image Prod.snd = {0, 1} :=
        Finset.eq_of_subset_of_card_le (by intro b _; fin_cases b <;> simp)
          (by rw [hM'.card_image_snd]; decide)
      have h0 : (0 : Fin 2) ∈ M'.image Prod.snd := by rw [himg]; simp
      have h1 : (1 : Fin 2) ∈ M'.image Prod.snd := by rw [himg]; simp
      rcases Finset.mem_image.mp h0 with ⟨⟨u₀, b₀⟩, hx₀, hb₀⟩
      change b₀ = 0 at hb₀; subst hb₀
      rcases Finset.mem_image.mp h1 with ⟨⟨u₁, b₁⟩, hx₁, hb₁⟩
      change b₁ = 1 at hb₁; subst hb₁
      have hne_pair : ((u₀, (0 : Fin 2)) : Option (Fin 2) × Fin 2) ≠ (u₁, 1) :=
        fun h ↦ nomatch congrArg Prod.snd h
      have hXeq : M' = {(u₀, 0), (u₁, 1)} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> assumption
        · rw [hcM', Finset.card_pair hne_pair]
      subst hXeq
      rw [matchingCost_def, Finset.sum_pair hne_pair] at hlt
      have hnot_same : ∀ a : Fin 2, ¬ (u₀ = some a ∧ u₁ = some a) := by
        rintro a ⟨rfl, rfl⟩
        exact nomatch haM' (some a, 0) (by simp) (some a, 1) (by simp) a rfl rfl
      rcases u₀ with _ | i₀ <;> rcases u₁ with _ | i₁
      · norm_num [cost, counterexampleGhostCost] at hlt; linarith
      · fin_cases i₁ <;> norm_num [cost, counterexampleGhostCost] at hlt <;> linarith
      · fin_cases i₀ <;> norm_num [cost, counterexampleGhostCost] at hlt <;> linarith
      · fin_cases i₀ <;> fin_cases i₁
        · exact (hnot_same 0 ⟨rfl, rfl⟩).elim
        · exfalso; norm_num [cost, counterexampleGhostCost] at hlt; linarith
        · ext e; simp [M_opt, or_comm]
        · exact (hnot_same 1 ⟨rfl, rfl⟩).elim
    subst hM'_eq
    have hord_eq : matchedOrdinary M_opt = matchedOrdinary M := by
      ext i; fin_cases i <;> simp [mem_matchedOrdinary, M_opt, M]
    have hgh_eq : ghostEdgeSet M_opt = ghostEdgeSet M := by
      ext ⟨o, j⟩; cases o <;> fin_cases j <;> simp [mem_ghostEdgeSet, M_opt, M]
    rw [hord_eq, hgh_eq] at hdisj
    simp at hdisj

/-- Predicate identifying the edges in `(A + g, B)` whose costs are conditioned on in items (1)
and (2) of the forward independence lemma: all edges incident to `matchedOrdinary M`, together
with the ghost edges in `ghostEdgeSet M`. -/
def IsConditionedEdge {A B : Type*} [DecidableEq A]
    (M : Finset (Option A × B)) (e : Option A × B) : Prop :=
  match e.1 with
  | some a => a ∈ matchedOrdinary M
  | none => e ∈ ghostEdgeSet M

@[simp]
theorem isConditionedEdge_some {A B : Type*} [DecidableEq A]
    (M : Finset (Option A × B)) (a : A) (b : B) :
    IsConditionedEdge M (some a, b) ↔ a ∈ matchedOrdinary M := by rfl

@[simp]
theorem isConditionedEdge_none {A B : Type*} [DecidableEq A]
    (M : Finset (Option A × B)) (b : B) :
    IsConditionedEdge M (none, b) ↔ (none, b) ∈ M := by
  simp [IsConditionedEdge]

/-- Outside-column-minima optimality invariance: if two cost functions `cost₁` and `cost₂` on
`Option A × B` agree on every conditioned edge of `M` (all edges incident to `matchedOrdinary M`
and all ghost edges in `M`) and have the same minimum outside-edge cost in every column `b ∈ B`,
then `M` has minimum cost under `cost₁` if and only if `M` has minimum cost under `cost₂`. -/
theorem isMinGhostKMatching_iff_outsideMin {A B : Type*} [Finite A] [Finite B]
    [DecidableEq A] {k : ℕ} {M : Finset (Option A × B)}
    (hM : IsGhostKMatching k M) {cost₁ cost₂ : Option A × B → ℝ}
    (hcond : ∀ e, IsConditionedEdge M e → cost₁ e = cost₂ e)
    (hout : ∀ b : B,
      (∀ e : Option A × B, e.2 = b → ¬ IsConditionedEdge M e →
        ∃ e' : Option A × B, e'.2 = b ∧ ¬ IsConditionedEdge M e' ∧ cost₂ e' ≤ cost₁ e) ∧
      (∀ e : Option A × B, e.2 = b → ¬ IsConditionedEdge M e →
        ∃ e' : Option A × B, e'.2 = b ∧ ¬ IsConditionedEdge M e' ∧ cost₁ e' ≤ cost₂ e)) :
    (∀ M', IsGhostKMatching k M' → matchingCost cost₁ M ≤ matchingCost cost₁ M') ↔
      (∀ M', IsGhostKMatching k M' → matchingCost cost₂ M ≤ matchingCost cost₂ M') := by
  classical
  have dir : ∀ (c₁ c₂ : Option A × B → ℝ),
      (∀ e, IsConditionedEdge M e → c₁ e = c₂ e) →
      (∀ b : B, ∀ e : Option A × B, e.2 = b → ¬ IsConditionedEdge M e →
        ∃ e' : Option A × B, e'.2 = b ∧ ¬ IsConditionedEdge M e' ∧ c₂ e' ≤ c₁ e) →
      (∀ M', IsGhostKMatching k M' → matchingCost c₂ M ≤ matchingCost c₂ M') →
      (∀ M', IsGhostKMatching k M' → matchingCost c₁ M ≤ matchingCost c₁ M') := by
    intro c₁ c₂ hc ho hopt₂ M'' hM''
    by_contra hlt; push Not at hlt
    obtain ⟨M', hM', hM'lt, hcard1, _⟩ :=
      exists_cheaper_isGhostKMatching_local hM ⟨M'', hM'', hlt⟩
    rcases (isGhostKMatching_def k M').mp hM' with ⟨hcM'k, h2M', haM'⟩
    have hcostM : matchingCost c₁ M = matchingCost c₂ M := by
      rw [matchingCost_def, matchingCost_def]
      refine Finset.sum_congr rfl fun e he ↦ hc e ?_
      rcases e with ⟨_ | a, b⟩
      · exact (isConditionedEdge_none M b).mpr he
      · exact (isConditionedEdge_some M a b).mpr (mem_matchedOrdinary.mpr ⟨b, he⟩)
    let outSet := M'.filter fun e ↦ ¬ IsConditionedEdge M e
    have hout_card : outSet.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e₁ he₁ e₂ he₂
      rcases Finset.mem_filter.mp he₁ with ⟨he₁M', hn₁⟩
      rcases Finset.mem_filter.mp he₂ with ⟨he₂M', hn₂⟩
      rcases e₁ with ⟨_ | a₁, b₁⟩ <;> rcases e₂ with ⟨_ | a₂, b₂⟩
      · have h1 : ((none : Option A), b₁) ∈ ghostEdgeSet M' \ ghostEdgeSet M :=
          Finset.mem_sdiff.mpr ⟨mem_ghostEdgeSet.mpr ⟨he₁M', rfl⟩,
            fun h ↦ hn₁ ((isConditionedEdge_none M b₁).mpr (mem_ghostEdgeSet.mp h).1)⟩
        have h2 : ((none : Option A), b₂) ∈ ghostEdgeSet M' \ ghostEdgeSet M :=
          Finset.mem_sdiff.mpr ⟨mem_ghostEdgeSet.mpr ⟨he₂M', rfl⟩,
            fun h ↦ hn₂ ((isConditionedEdge_none M b₂).mpr (mem_ghostEdgeSet.mp h).1)⟩
        exact Finset.card_le_one.mp (by omega) _ h1 _ h2
      · exfalso
        have h1 : ((none : Option A), b₁) ∈ ghostEdgeSet M' \ ghostEdgeSet M :=
          Finset.mem_sdiff.mpr ⟨mem_ghostEdgeSet.mpr ⟨he₁M', rfl⟩,
            fun h ↦ hn₁ ((isConditionedEdge_none M b₁).mpr (mem_ghostEdgeSet.mp h).1)⟩
        have h2 : a₂ ∈ matchedOrdinary M' \ matchedOrdinary M :=
          Finset.mem_sdiff.mpr ⟨mem_matchedOrdinary.mpr ⟨b₂, he₂M'⟩, hn₂⟩
        have := Finset.card_pos.mpr ⟨_, h1⟩
        have := Finset.card_pos.mpr ⟨_, h2⟩
        omega
      · exfalso
        have h1 : a₁ ∈ matchedOrdinary M' \ matchedOrdinary M :=
          Finset.mem_sdiff.mpr ⟨mem_matchedOrdinary.mpr ⟨b₁, he₁M'⟩, hn₁⟩
        have h2 : ((none : Option A), b₂) ∈ ghostEdgeSet M' \ ghostEdgeSet M :=
          Finset.mem_sdiff.mpr ⟨mem_ghostEdgeSet.mpr ⟨he₂M', rfl⟩,
            fun h ↦ hn₂ ((isConditionedEdge_none M b₂).mpr (mem_ghostEdgeSet.mp h).1)⟩
        have := Finset.card_pos.mpr ⟨_, h1⟩
        have := Finset.card_pos.mpr ⟨_, h2⟩
        omega
      · have h1 : a₁ ∈ matchedOrdinary M' \ matchedOrdinary M :=
          Finset.mem_sdiff.mpr ⟨mem_matchedOrdinary.mpr ⟨b₁, he₁M'⟩, hn₁⟩
        have h2 : a₂ ∈ matchedOrdinary M' \ matchedOrdinary M :=
          Finset.mem_sdiff.mpr ⟨mem_matchedOrdinary.mpr ⟨b₂, he₂M'⟩, hn₂⟩
        have ha : a₁ = a₂ := Finset.card_le_one.mp (by omega) _ h1 _ h2
        subst ha
        exact haM' _ he₁M' _ he₂M' a₁ rfl rfl
    by_cases hout_emp : outSet = ∅
    · have hcM' : matchingCost c₁ M' = matchingCost c₂ M' := by
        rw [matchingCost_def, matchingCost_def]
        refine Finset.sum_congr rfl fun e he ↦ hc e ?_
        by_contra hn
        have : e ∈ outSet := Finset.mem_filter.mpr ⟨he, hn⟩
        rw [hout_emp] at this; exact Finset.notMem_empty e this
      linarith [hopt₂ M' hM']
    · obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp
        (le_antisymm hout_card (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hout_emp)))
      have he₀_out : e₀ ∈ outSet := he₀_eq ▸ Finset.mem_singleton_self e₀
      rcases Finset.mem_filter.mp he₀_out with ⟨he₀M', hne₀⟩
      obtain ⟨e', he'2, hne', hcost_le⟩ := ho e₀.2 e₀ rfl hne₀
      let M₂ := insert e' (M'.erase e₀)
      have he'_not_er : e' ∉ M'.erase e₀ := fun h ↦
        (Finset.mem_erase.mp h).1 (h2M' e' (Finset.mem_erase.mp h).2 e₀ he₀M' he'2)
      have hM₂ : IsGhostKMatching k M₂ := by
        refine (isGhostKMatching_def k M₂).mpr
          ⟨?_, fun x₁ hx₁ x₂ hx₂ h2 ↦ ?_, fun x₁ hx₁ x₂ hx₂ a ha₁ ha₂ ↦ ?_⟩
        · rw [Finset.card_insert_of_notMem he'_not_er, Finset.card_erase_of_mem he₀M']
          exact (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨e₀, he₀M'⟩)).trans hcM'k
        · rcases Finset.mem_insert.mp hx₁ with hxeq₁ | hx₁ <;>
            rcases Finset.mem_insert.mp hx₂ with hxeq₂ | hx₂
          · rw [hxeq₁, hxeq₂]
          · exfalso
            rw [hxeq₁] at h2
            exact (Finset.mem_erase.mp hx₂).1
              (h2M' x₂ (Finset.mem_erase.mp hx₂).2 e₀ he₀M' (h2.symm.trans he'2))
          · exfalso
            rw [hxeq₂] at h2
            exact (Finset.mem_erase.mp hx₁).1
              (h2M' x₁ (Finset.mem_erase.mp hx₁).2 e₀ he₀M' (h2.trans he'2))
          · exact h2M' _ (Finset.mem_erase.mp hx₁).2 _ (Finset.mem_erase.mp hx₂).2 h2
        · rcases Finset.mem_insert.mp hx₁ with hxeq₁ | hx₁ <;>
            rcases Finset.mem_insert.mp hx₂ with hxeq₂ | hx₂
          · rw [hxeq₁, hxeq₂]
          · exfalso
            rw [hxeq₁] at ha₁
            have hx₂M' := (Finset.mem_erase.mp hx₂).2
            have hx₂_ne : x₂ ≠ e₀ := (Finset.mem_erase.mp hx₂).1
            have hx₂_cond : IsConditionedEdge M x₂ := by
              by_contra hn
              have : x₂ ∈ outSet := Finset.mem_filter.mpr ⟨hx₂M', hn⟩
              rw [he₀_eq, Finset.mem_singleton] at this; exact hx₂_ne this
            rcases x₂ with ⟨_ | a₂, b₂⟩
            · exact nomatch ha₂
            · cases ha₂
              rcases e' with ⟨_ | a', b'⟩
              · exact nomatch ha₁
              · cases ha₁; exact hne' hx₂_cond
          · exfalso
            rw [hxeq₂] at ha₂
            have hx₁M' := (Finset.mem_erase.mp hx₁).2
            have hx₁_ne : x₁ ≠ e₀ := (Finset.mem_erase.mp hx₁).1
            have hx₁_cond : IsConditionedEdge M x₁ := by
              by_contra hn
              have : x₁ ∈ outSet := Finset.mem_filter.mpr ⟨hx₁M', hn⟩
              rw [he₀_eq, Finset.mem_singleton] at this; exact hx₁_ne this
            rcases x₁ with ⟨_ | a₁, b₁⟩
            · exact nomatch ha₁
            · cases ha₁
              rcases e' with ⟨_ | a', b'⟩
              · exact nomatch ha₂
              · cases ha₂; exact hne' hx₁_cond
          · exact haM' _ (Finset.mem_erase.mp hx₁).2 _ (Finset.mem_erase.mp hx₂).2 a ha₁ ha₂
      have hrest_eq : ∑ y ∈ M'.erase e₀, c₁ y = ∑ y ∈ M'.erase e₀, c₂ y := by
        refine Finset.sum_congr rfl fun y hy ↦ hc y ?_
        by_contra hn
        have : y ∈ outSet := Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hy).2, hn⟩
        rw [he₀_eq, Finset.mem_singleton] at this
        exact (Finset.mem_erase.mp hy).1 this
      have hcM₂ : matchingCost c₂ M₂ ≤ matchingCost c₁ M' := by
        rw [matchingCost_def, Finset.sum_insert he'_not_er, matchingCost_def,
          ← Finset.add_sum_erase _ _ he₀M', ← hrest_eq]
        linarith
      linarith [hopt₂ M₂ hM₂]
  exact ⟨dir cost₂ cost₁ (fun e he ↦ (hcond e he).symm) (fun b ↦ (hout b).2),
    dir cost₁ cost₂ hcond (fun b ↦ (hout b).1)⟩

/-- Existential ghost nesting: if `M` is any minimum-cost extended ghost `(k - 1)`-matching on the
induced subgraph `(A + g, B - b₀)` (so `b₀ ∉ M.image Prod.snd`) and a ghost `k`-matching exists on
`(A + g, B)` (with `1 ≤ k`), then there exists a minimum-cost ghost `k`-matching `N` on `(A + g, B)`
such that `matchedOrdinary M ⊆ matchedOrdinary N`, `ghostEdgeSet M ⊆ ghostEdgeSet N`, and
`#(matchedOrdinary N \ matchedOrdinary M) + #(ghostEdgeSet N \ ghostEdgeSet M) = 1`. -/
theorem exists_minCost_isGhostKMatching_nesting {A B : Type*} [Finite A] [Finite B]
    [DecidableEq A] [DecidableEq B] {k : ℕ} (hk1 : 1 ≤ k) (b₀ : B) (cost : Option A × B → ℝ)
    {M : Finset (Option A × B)} (hM : IsGhostKMatching (k - 1) M) (hb₀ : b₀ ∉ M.image Prod.snd)
    (hM_min : ∀ X, IsGhostKMatching (k - 1) X → b₀ ∉ X.image Prod.snd →
      matchingCost cost M ≤ matchingCost cost X)
    (hfeas : ∃ Y : Finset (Option A × B), IsGhostKMatching k Y) :
    ∃ N : Finset (Option A × B),
      IsGhostKMatching k N ∧
      (∀ Y, IsGhostKMatching k Y → matchingCost cost N ≤ matchingCost cost Y) ∧
      matchedOrdinary M ⊆ matchedOrdinary N ∧
      ghostEdgeSet M ⊆ ghostEdgeSet N ∧
      (matchedOrdinary N \ matchedOrdinary M).card +
        (ghostEdgeSet N \ ghostEdgeSet M).card = 1 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  obtain ⟨Y₀, hY₀⟩ := hfeas
  let Bnd := max (matchingCost cost M) (matchingCost cost Y₀)
  let P := |Bnd| + ∑ e : Option A × B, |cost e| + 1
  have hM_cl := hM.isBipartiteKMatching_ghostToClonedMatching
  have hb₀_cl : b₀ ∉ matchedRight (ghostToClonedMatching M) := by
    rwa [matchedRight_ghostToClonedMatching]
  have hM_cl_min : ∀ X, IsBipartiteKMatching (k - 1) X → b₀ ∉ matchedRight X →
      matchingCost (clonedCost cost P) (ghostToClonedMatching M) ≤
        matchingCost (clonedCost cost P) X := by
    intro X hX hb₀X
    rw [matchingCost_ghostToClonedMatching]
    by_cases hle : matchingCost (clonedCost cost P) X ≤ Bnd
    · have hval := clonedEdgeValid_of_cost_le hX hle
      have hXeq := ghostToClonedMatching_image_uncloneEdge hval
      have hXgh := isGhostKMatching_image_uncloneEdge hX
      have hb₀_img : b₀ ∉ (X.image uncloneEdge).image Prod.snd := by
        rw [← matchedRight_ghostToClonedMatching, hXeq]; exact hb₀X
      have hcostX : matchingCost (clonedCost cost P) X =
          matchingCost cost (X.image uncloneEdge) := by
        conv_lhs => rw [← hXeq]
        exact matchingCost_ghostToClonedMatching cost P (X.image uncloneEdge)
      exact (hM_min _ hXgh hb₀_img).trans_eq hcostX.symm
    · exact (le_max_left _ _).trans (le_of_not_ge hle)
  obtain ⟨N_cl, hN_cl, hN_cl_opt, hsub_cl, hcard_cl⟩ :=
    exists_minCost_isBipartiteKMatching_nesting hk1 b₀ (clonedCost cost P) hM_cl hb₀_cl hM_cl_min
      ⟨ghostToClonedMatching Y₀, hY₀.isBipartiteKMatching_ghostToClonedMatching⟩
  have hN_le_Bnd : matchingCost (clonedCost cost P) N_cl ≤ Bnd := by
    have h1 := hN_cl_opt _ hY₀.isBipartiteKMatching_ghostToClonedMatching
    rw [matchingCost_ghostToClonedMatching] at h1
    exact h1.trans (le_max_right _ _)
  have hval := clonedEdgeValid_of_cost_le hN_cl hN_le_Bnd
  let N := N_cl.image uncloneEdge
  have hN : IsGhostKMatching k N := isGhostKMatching_image_uncloneEdge hN_cl
  have hcl_eq : ghostToClonedMatching N = N_cl := ghostToClonedMatching_image_uncloneEdge hval
  have hN_opt : ∀ Y, IsGhostKMatching k Y → matchingCost cost N ≤ matchingCost cost Y := by
    intro Y hY
    have := hN_cl_opt (ghostToClonedMatching Y) hY.isBipartiteKMatching_ghostToClonedMatching
    rwa [← hcl_eq, matchingCost_ghostToClonedMatching, matchingCost_ghostToClonedMatching] at this
  rw [← hcl_eq, sdiff_card_ghostToClonedMatching] at hcard_cl
  have hsub_ord : matchedOrdinary M ⊆ matchedOrdinary N := by
    intro a ha
    have : (Sum.inl a : A ⊕ B) ∈ matchedLeft (ghostToClonedMatching M) := by
      rw [matchedLeft_ghostToClonedMatching]; simp [ha]
    have hN_in := hsub_cl this
    rw [← hcl_eq, matchedLeft_ghostToClonedMatching] at hN_in
    simpa using hN_in
  have hsub_gh : ghostEdgeSet M ⊆ ghostEdgeSet N := by
    rintro ⟨_ | a, b⟩ he
    · have hb : b ∈ ghostMatchedB M := mem_ghostMatchedB.mpr (mem_ghostEdgeSet.mp he).1
      have : (Sum.inr b : A ⊕ B) ∈ matchedLeft (ghostToClonedMatching M) := by
        rw [matchedLeft_ghostToClonedMatching]; simp [hb]
      have hN_in := hsub_cl this
      rw [← hcl_eq, matchedLeft_ghostToClonedMatching] at hN_in
      have hbN : b ∈ ghostMatchedB N := by simpa using hN_in
      exact mem_ghostEdgeSet.mpr ⟨mem_ghostMatchedB.mp hbN, rfl⟩
    · exact nomatch (mem_ghostEdgeSet.mp he).2
  exact ⟨N, hN, hN_opt, hsub_ord, hsub_gh, hcard_cl⟩

/-- Ghost nesting under unique minimum-cost matchings: when the minimum-cost ghost `k`-matching `N`
on `(A + g, B)` is unique, every minimum-cost ghost `(k - 1)`-matching `M` on `(A + g, B - b₀)`
satisfies `matchedOrdinary M ⊆ matchedOrdinary N` and `ghostEdgeSet M ⊆ ghostEdgeSet N`, and either
`N` adds one ghost edge while matching the exact same ordinary vertices of `A`, or `N` matches one
new ordinary vertex of `A` while keeping the exact same ghost edges. -/
theorem ghostNesting_of_unique_min {A B : Type*} [Finite A] [Finite B]
    [DecidableEq A] [DecidableEq B] {k : ℕ} (hk1 : 1 ≤ k) (b₀ : B) (cost : Option A × B → ℝ)
    {M N : Finset (Option A × B)}
    (hM : IsGhostKMatching (k - 1) M) (hb₀ : b₀ ∉ M.image Prod.snd)
    (hM_min : ∀ X, IsGhostKMatching (k - 1) X → b₀ ∉ X.image Prod.snd →
      matchingCost cost M ≤ matchingCost cost X)
    (hN : IsGhostKMatching k N)
    (hN_unique : ∀ Y, IsGhostKMatching k Y → Y ≠ N → matchingCost cost N < matchingCost cost Y) :
    matchedOrdinary M ⊆ matchedOrdinary N ∧
      ghostEdgeSet M ⊆ ghostEdgeSet N ∧
      ((matchedOrdinary N = matchedOrdinary M ∧ (ghostEdgeSet N \ ghostEdgeSet M).card = 1) ∨
       (ghostEdgeSet N = ghostEdgeSet M ∧ (matchedOrdinary N \ matchedOrdinary M).card = 1)) := by
  obtain ⟨N', hN', hN'_opt, hsub_ord, hsub_gh, hsum1⟩ :=
    exists_minCost_isGhostKMatching_nesting hk1 b₀ cost hM hb₀ hM_min ⟨N, hN⟩
  have hN'_eq : N' = N := by
    by_contra hne
    linarith [hN'_opt N hN, hN_unique N' hN' hne]
  rw [hN'_eq] at hsub_ord hsub_gh hsum1
  refine ⟨hsub_ord, hsub_gh, ?_⟩
  rcases (by omega : (matchedOrdinary N \ matchedOrdinary M).card = 0 ∨
      (matchedOrdinary N \ matchedOrdinary M).card = 1) with h0 | h1
  · left
    refine ⟨Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp h0)) hsub_ord, by omega⟩
  · right
    have hg0 : (ghostEdgeSet N \ ghostEdgeSet M).card = 0 := by omega
    exact ⟨Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp hg0)) hsub_gh, h1⟩

end GhostLocalityAndNesting

/-! ### Section 3: Piecewise-Linear Dependence on the Last Ghost Edge Cost -/

section PiecewiseLinearLastGhost

/-- The last ghost edge `(none, ⟨n - 1, _⟩)` in `Option (Fin m) × Fin n` when `1 ≤ n`. -/
def lastGhostEdge (m n : ℕ) (hn : 1 ≤ n) : Option (Fin m) × Fin n :=
  (none, ⟨n - 1, by omega⟩)

@[simp]
theorem lastGhostEdge_fst (m n : ℕ) (hn : 1 ≤ n) : (lastGhostEdge m n hn).1 = none := by rfl

@[simp]
theorem lastGhostEdge_snd (m n : ℕ) (hn : 1 ≤ n) :
    (lastGhostEdge m n hn).2 = ⟨n - 1, by omega⟩ := by rfl

/-- The finite set of extended ghost $k$-matchings on `Option (Fin m) × Fin n` avoiding the last
ghost edge `(none, ⟨n - 1, _⟩)` when `1 ≤ n`. -/
def ghostKMatchingsWithoutLastGhost (m n k : ℕ) (hn : 1 ≤ n) :
    Finset (Finset (Option (Fin m) × Fin n)) :=
  (ghostKMatchings m n k).filter fun M ↦ lastGhostEdge m n hn ∉ M

@[simp]
theorem mem_ghostKMatchingsWithoutLastGhost {m n k : ℕ} {hn : 1 ≤ n}
    {M : Finset (Option (Fin m) × Fin n)} :
    M ∈ ghostKMatchingsWithoutLastGhost m n k hn ↔
      IsGhostKMatching k M ∧ lastGhostEdge m n hn ∉ M := by
  simp [ghostKMatchingsWithoutLastGhost]

/-- Ghost $k$-matchings avoiding the last ghost edge exist whenever `1 ≤ n`, `k ≤ n`, and either
`k ≤ n - 1` or `1 ≤ m` (when `k = n` and `m = 0`, the unique $n$-matching uses every ghost edge). -/
theorem ghostKMatchingsWithoutLastGhost_nonempty {m n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (hfeas : k ≤ n - 1 ∨ 1 ≤ m) :
    (ghostKMatchingsWithoutLastGhost m n k hn).Nonempty := by
  rcases hfeas with hk1 | hm1
  · obtain ⟨M₀, hM₀, _⟩ := exists_isSubgraphGhostKMatching_matchingCost_eq hn hk1 (fun _ ↦ 0)
    exact ⟨M₀, mem_ghostKMatchingsWithoutLastGhost.mpr ⟨hM₀.1, fun hmem ↦ hM₀.2 _ hmem hn rfl⟩⟩
  · by_cases hk1 : k ≤ n - 1
    · obtain ⟨M₀, hM₀, _⟩ := exists_isSubgraphGhostKMatching_matchingCost_eq hn hk1 (fun _ ↦ 0)
      exact ⟨M₀, mem_ghostKMatchingsWithoutLastGhost.mpr ⟨hM₀.1, fun hmem ↦ hM₀.2 _ hmem hn rfl⟩⟩
    · have hkn : k = n := by omega
      rw [hkn]
      let e_ord : Option (Fin m) × Fin n := (some ⟨0, hm1⟩, ⟨n - 1, by omega⟩)
      let G₀ : Finset (Option (Fin m) × Fin n) :=
        (Finset.univ : Finset (Fin (n - 1))).map
          ⟨fun j ↦ ((none : Option (Fin m)), ⟨j.1, by omega⟩),
            fun j₁ j₂ h ↦ Fin.ext (by simpa using congrArg (fun x ↦ x.2.1) h)⟩
      have he_not_G₀ : e_ord ∉ G₀ := by
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨_, -, h⟩
        exact nomatch congrArg Prod.fst h
      let M := insert e_ord G₀
      have hM : IsGhostKMatching n M := by
        refine (isGhostKMatching_def n M).mpr
          ⟨?_, fun e₁ h₁ e₂ h₂ h2 ↦ ?_, fun e₁ h₁ e₂ h₂ a ha₁ ha₂ ↦ ?_⟩
        · rw [Finset.card_insert_of_notMem he_not_G₀, Finset.card_map, Finset.card_fin]; omega
        · rcases Finset.mem_insert.mp h₁ with rfl | h₁ <;>
            rcases Finset.mem_insert.mp h₂ with rfl | h₂
          · rfl
          · rcases Finset.mem_map.mp h₂ with ⟨⟨j, hj⟩, -, rfl⟩
            have : n - 1 = j := congrArg Fin.val h2; omega
          · rcases Finset.mem_map.mp h₁ with ⟨⟨j, hj⟩, -, rfl⟩
            have : j = n - 1 := congrArg Fin.val h2; omega
          · rcases Finset.mem_map.mp h₁ with ⟨j₁, -, rfl⟩
            rcases Finset.mem_map.mp h₂ with ⟨j₂, -, rfl⟩
            have hval : j₁.1 = j₂.1 := congrArg (fun z : Fin n ↦ z.1) h2
            rw [Fin.ext hval]
        · rcases Finset.mem_insert.mp h₁ with rfl | h₁ <;>
            rcases Finset.mem_insert.mp h₂ with rfl | h₂
          · rfl
          · rcases Finset.mem_map.mp h₂ with ⟨_, -, rfl⟩; exact nomatch ha₂
          · rcases Finset.mem_map.mp h₁ with ⟨_, -, rfl⟩; exact nomatch ha₁
          · rcases Finset.mem_map.mp h₁ with ⟨_, -, rfl⟩; exact nomatch ha₁
      have hnot_last : lastGhostEdge m n hn ∉ M := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact nomatch congrArg Prod.fst h1
        · rcases Finset.mem_map.mp h2 with ⟨⟨j, hj⟩, -, h⟩
          have : j = n - 1 := congrArg (fun x : Option (Fin m) × Fin n ↦ x.2.1) h
          omega
      exact ⟨M, mem_ghostKMatchingsWithoutLastGhost.mpr ⟨hM, hnot_last⟩⟩

/-- Minimum cost of an extended ghost $k$-matching on `Option (Fin m) × Fin n` that does not use
the last ghost edge `(none, ⟨n - 1, _⟩)` (the asymptotic limit $C_{k,m,n}(\infty)$ as
$x \to \infty$). -/
noncomputable def minCostWithoutLastGhost (k m n : ℕ) (cost : Option (Fin m) × Fin n → ℝ) : ℝ :=
  if h : 1 ≤ n ∧ k ≤ n ∧ (k ≤ n - 1 ∨ 1 ≤ m) then
    (ghostKMatchingsWithoutLastGhost m n k h.1).inf'
      (ghostKMatchingsWithoutLastGhost_nonempty h.1 h.2.1 h.2.2) (matchingCost cost)
  else 0

/-- Definitional unfolding of `minCostWithoutLastGhost`. -/
theorem minCostWithoutLastGhost_def (k m n : ℕ) (cost : Option (Fin m) × Fin n → ℝ) :
    minCostWithoutLastGhost k m n cost =
      if h : 1 ≤ n ∧ k ≤ n ∧ (k ≤ n - 1 ∨ 1 ≤ m) then
        (ghostKMatchingsWithoutLastGhost m n k h.1).inf'
          (ghostKMatchingsWithoutLastGhost_nonempty h.1 h.2.1 h.2.2) (matchingCost cost)
      else 0 := by rfl

private lemma minCostWithoutLastGhost_eq_inf' {k m n : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (hfeas : k ≤ n - 1 ∨ 1 ≤ m) (cost : Option (Fin m) × Fin n → ℝ) :
    minCostWithoutLastGhost k m n cost =
      (ghostKMatchingsWithoutLastGhost m n k hn).inf'
        (ghostKMatchingsWithoutLastGhost_nonempty hn hk hfeas) (matchingCost cost) := by
  have hcond : 1 ≤ n ∧ k ≤ n ∧ (k ≤ n - 1 ∨ 1 ≤ m) := ⟨hn, hk, hfeas⟩
  rw [minCostWithoutLastGhost_def, dite_eq_left_of_eq_true (eq_true hcond)]

/-- `minCostWithoutLastGhost k m n cost` is independent of the value of `cost` on the last ghost
edge `lastGhostEdge m n hn`. -/
theorem minCostWithoutLastGhost_update_lastGhost {k m n : ℕ} (hn : 1 ≤ n)
    (cost : Option (Fin m) × Fin n → ℝ) (x : ℝ) :
    minCostWithoutLastGhost k m n (Function.update cost (lastGhostEdge m n hn) x) =
      minCostWithoutLastGhost k m n cost := by
  rw [minCostWithoutLastGhost_def, minCostWithoutLastGhost_def]
  split_ifs with h
  · refine Finset.inf'_congr _ rfl fun M hM ↦ ?_
    rw [matchingCost_def, matchingCost_def]
    refine Finset.sum_congr rfl fun e he ↦ Function.update_of_ne ?_ x cost
    rintro rfl
    exact (mem_ghostKMatchingsWithoutLastGhost.mp hM).2 he
  · rfl

/-- `minSubgraphGhostCost k m n cost` is independent of the value of `cost` on the last ghost edge
`lastGhostEdge m n hn`. -/
theorem minSubgraphGhostCost_update_lastGhost {k m n : ℕ} (hn : 1 ≤ n)
    (cost : Option (Fin m) × Fin n → ℝ) (x : ℝ) :
    minSubgraphGhostCost k m n (Function.update cost (lastGhostEdge m n hn) x) =
      minSubgraphGhostCost k m n cost := by
  rw [minSubgraphGhostCost, minSubgraphGhostCost]
  congr 1; ext ⟨o, ⟨j, hj⟩⟩
  have hne : (o, (⟨j, by omega⟩ : Fin n)) ≠ lastGhostEdge m n hn := by
    intro heq
    have : j = n - 1 := congrArg (fun z : Option (Fin m) × Fin n ↦ z.2.1) heq
    omega
  exact Function.update_of_ne hne x cost

private lemma isGhostKMatching_with_lastGhost_iff {k m n : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    {M : Finset (Option (Fin m) × Fin n)} :
    (IsGhostKMatching k M ∧ lastGhostEdge m n hn ∈ M) ↔
      (IsSubgraphGhostKMatching (k - 1) m n (M.erase (lastGhostEdge m n hn)) ∧
        lastGhostEdge m n hn ∈ M) := by
  constructor
  · rintro ⟨hM, hmem⟩
    rcases (isGhostKMatching_def k M).mp hM with ⟨hcM, h2M, haM⟩
    refine ⟨⟨(isGhostKMatching_def (k - 1) _).mpr
      ⟨by rw [Finset.card_erase_of_mem hmem, hcM],
       fun e₁ h₁ e₂ h₂ h2 ↦ h2M _ (Finset.mem_erase.mp h₁).2 _ (Finset.mem_erase.mp h₂).2 h2,
       fun e₁ h₁ e₂ h₂ a ha₁ ha₂ ↦ haM _ (Finset.mem_erase.mp h₁).2 _
         (Finset.mem_erase.mp h₂).2 a ha₁ ha₂⟩, fun e he _ hlast ↦ ?_⟩, hmem⟩
    exact (Finset.mem_erase.mp he).1
      (h2M e (Finset.mem_erase.mp he).2 (lastGhostEdge m n hn) hmem hlast)
  · rintro ⟨hsub, hmem⟩
    rcases (isGhostKMatching_def (k - 1) _).mp hsub.1 with ⟨hc, h2, ha⟩
    refine ⟨(isGhostKMatching_def k M).mpr
      ⟨?_, fun e₁ h₁ e₂ h₂ hsnd ↦ ?_, fun e₁ h₁ e₂ h₂ a ha₁ ha₂ ↦ ?_⟩, hmem⟩
    · have := Finset.card_erase_add_one hmem
      rw [hc] at this; omega
    · by_cases he₁ : e₁ = lastGhostEdge m n hn <;> by_cases he₂ : e₂ = lastGhostEdge m n hn
      · rw [he₁, he₂]
      · exfalso
        exact hsub.2 e₂ (Finset.mem_erase.mpr ⟨he₂, h₂⟩) hn (hsnd.symm.trans (by simp [he₁]))
      · exfalso
        exact hsub.2 e₁ (Finset.mem_erase.mpr ⟨he₁, h₁⟩) hn (hsnd.trans (by simp [he₂]))
      · exact h2 _ (Finset.mem_erase.mpr ⟨he₁, h₁⟩) _ (Finset.mem_erase.mpr ⟨he₂, h₂⟩) hsnd
    · by_cases he₁ : e₁ = lastGhostEdge m n hn
      · rw [he₁] at ha₁; exact nomatch ha₁
      · by_cases he₂ : e₂ = lastGhostEdge m n hn
        · rw [he₂] at ha₂; exact nomatch ha₂
        · exact ha _ (Finset.mem_erase.mpr ⟨he₁, h₁⟩) _ (Finset.mem_erase.mpr ⟨he₂, h₂⟩)
            a ha₁ ha₂

/-- Piecewise-linear dependence of `minGhostMatchingCost` on the cost `x` of the last ghost edge
`(g, b_n)`: when `1 ≤ k`, `k ≤ n`, and either `k ≤ n - 1` or `1 ≤ m`,
`C_{k,m,n}(x) = min (C_{k-1,m,n-1} + x) (C_{k,m,n}(∞))`. -/
theorem minGhostMatchingCost_update_lastGhost_eq {k m n : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hk : k ≤ n) (hfeas : k ≤ n - 1 ∨ 1 ≤ m)
    (cost : Option (Fin m) × Fin n → ℝ) (x : ℝ) :
    minGhostMatchingCost k m n (Function.update cost (lastGhostEdge m n hn) x) =
      min (minSubgraphGhostCost (k - 1) m n cost + x)
          (minCostWithoutLastGhost k m n cost) := by
  let cost_x := Function.update cost (lastGhostEdge m n hn) x
  have hk_sub : k - 1 ≤ n - 1 := by omega
  refine le_antisymm ?_ ?_
  · apply le_min
    · obtain ⟨M₀, hM₀, hmin₀⟩ := exists_isSubgraphGhostKMatching_matchingCost_eq hn hk_sub cost
      have hnot_mem : lastGhostEdge m n hn ∉ M₀ := fun h ↦ hM₀.2 _ h hn rfl
      let M := insert (lastGhostEdge m n hn) M₀
      have hM_mem : lastGhostEdge m n hn ∈ M := Finset.mem_insert_self _ _
      have hM_er : M.erase (lastGhostEdge m n hn) = M₀ := Finset.erase_insert hnot_mem
      have hM : IsGhostKMatching k M :=
        ((isGhostKMatching_with_lastGhost_iff hn hk1).mpr ⟨hM_er.symm ▸ hM₀, hM_mem⟩).1
      have hcostM : matchingCost cost_x M = minSubgraphGhostCost (k - 1) m n cost + x := by
        rw [matchingCost_def, Finset.sum_insert hnot_mem]
        have hx_eq : cost_x (lastGhostEdge m n hn) = x := Function.update_self _ _ _
        have hsum_eq : ∑ e ∈ M₀, cost_x e = matchingCost cost M₀ := by
          rw [matchingCost_def]
          refine Finset.sum_congr rfl fun e he ↦ Function.update_of_ne ?_ x cost
          rintro rfl; exact hnot_mem he
        rw [hx_eq, hsum_eq, hmin₀]; ring
      exact (minGhostMatchingCost_le_of_isGhostKMatching hM).trans_eq hcostM
    · obtain ⟨M₁, hM₁, hmin₁⟩ := Finset.exists_mem_eq_inf'
        (ghostKMatchingsWithoutLastGhost_nonempty hn hk hfeas) (matchingCost cost)
      rcases mem_ghostKMatchingsWithoutLastGhost.mp hM₁ with ⟨hM₁_gh, hnot_last⟩
      have hcostM₁ : matchingCost cost_x M₁ = minCostWithoutLastGhost k m n cost := by
        have hsum_eq : matchingCost cost_x M₁ = matchingCost cost M₁ := by
          rw [matchingCost_def, matchingCost_def]
          refine Finset.sum_congr rfl fun e he ↦ Function.update_of_ne ?_ x cost
          rintro rfl; exact hnot_last he
        rw [hsum_eq, ← hmin₁, minCostWithoutLastGhost_eq_inf' hn hk hfeas cost]
      exact (minGhostMatchingCost_le_of_isGhostKMatching hM₁_gh).trans_eq hcostM₁
  · obtain ⟨M, hM, hmin⟩ := exists_isGhostKMatching_matchingCost_eq hk cost_x
    rw [← hmin]
    by_cases hmem : lastGhostEdge m n hn ∈ M
    · have hsub : IsSubgraphGhostKMatching (k - 1) m n (M.erase (lastGhostEdge m n hn)) :=
        ((isGhostKMatching_with_lastGhost_iff hn hk1).mp ⟨hM, hmem⟩).1
      have hle_sub := minSubgraphGhostCost_le_of_isSubgraphGhostKMatching hn (cost := cost) hsub
      have hsplit : matchingCost cost_x M =
          matchingCost cost (M.erase (lastGhostEdge m n hn)) + x := by
        rw [matchingCost_def, ← Finset.add_sum_erase _ _ hmem]
        have hx_eq : cost_x (lastGhostEdge m n hn) = x := Function.update_self _ _ _
        have hsum_eq : ∑ e ∈ M.erase (lastGhostEdge m n hn), cost_x e =
            matchingCost cost (M.erase (lastGhostEdge m n hn)) := by
          rw [matchingCost_def]
          exact Finset.sum_congr rfl fun e he ↦
            Function.update_of_ne (Finset.mem_erase.mp he).1 x cost
        rw [hx_eq, hsum_eq]; ring
      exact (min_le_left _ _).trans (by linarith)
    · have hsum_eq : matchingCost cost_x M = matchingCost cost M := by
        rw [matchingCost_def, matchingCost_def]
        refine Finset.sum_congr rfl fun e he ↦ Function.update_of_ne ?_ x cost
        rintro rfl; exact hmem he
      have hge : minCostWithoutLastGhost k m n cost ≤ matchingCost cost M := by
        rw [minCostWithoutLastGhost_eq_inf' hn hk hfeas cost]
        exact Finset.inf'_le _ (mem_ghostKMatchingsWithoutLastGhost.mpr ⟨hM, hmem⟩)
      exact (min_le_right _ _).trans (hsum_eq.symm ▸ hge)

/-- Boundary value at `x = 0`: when edge costs are nonnegative and `x = 0` on the last ghost edge
`(g, b_n)`, combining `(g, b_n)` with a minimum `(k - 1)`-matching on `(A + g, B - b_n)` is
optimal, so `minGhostMatchingCost = minSubgraphGhostCost (k - 1) m n cost`. -/
theorem minGhostMatchingCost_update_lastGhost_zero {k m n : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hk : k ≤ n) (cost : Option (Fin m) × Fin n → ℝ) (hcost : ∀ e, 0 ≤ cost e) :
    minGhostMatchingCost k m n (Function.update cost (lastGhostEdge m n hn) 0) =
      minSubgraphGhostCost (k - 1) m n cost := by
  let cost₀ := Function.update cost (lastGhostEdge m n hn) 0
  have hk_sub : k - 1 ≤ n - 1 := by omega
  refine le_antisymm ?_ ?_
  · obtain ⟨M₀, hM₀, hmin₀⟩ := exists_isSubgraphGhostKMatching_matchingCost_eq hn hk_sub cost
    have hnot_mem : lastGhostEdge m n hn ∉ M₀ := fun h ↦ hM₀.2 _ h hn rfl
    let M := insert (lastGhostEdge m n hn) M₀
    have hM : IsGhostKMatching k M :=
      ((isGhostKMatching_with_lastGhost_iff hn hk1).mpr
        ⟨(Finset.erase_insert hnot_mem).symm ▸ hM₀, Finset.mem_insert_self _ _⟩).1
    have hcostM : matchingCost cost₀ M = minSubgraphGhostCost (k - 1) m n cost := by
      rw [matchingCost_def, Finset.sum_insert hnot_mem]
      have h0 : cost₀ (lastGhostEdge m n hn) = 0 := Function.update_self _ _ _
      have hsum_eq : ∑ e ∈ M₀, cost₀ e = matchingCost cost M₀ := by
        rw [matchingCost_def]
        refine Finset.sum_congr rfl fun e he ↦ Function.update_of_ne ?_ 0 cost
        rintro rfl; exact hnot_mem he
      rw [h0, zero_add, hsum_eq, hmin₀]
    exact (minGhostMatchingCost_le_of_isGhostKMatching hM).trans_eq hcostM
  · obtain ⟨M, hM, hmin⟩ := exists_isGhostKMatching_matchingCost_eq hk cost₀
    rcases (isGhostKMatching_def k M).mp hM with ⟨hcM, h2M, haM⟩
    rw [← hmin]
    by_cases hhit : ∃ e ∈ M, e.2 = (⟨n - 1, by omega⟩ : Fin n)
    · obtain ⟨e_last, he_last, h2_last⟩ := hhit
      have hsub : IsSubgraphGhostKMatching (k - 1) m n (M.erase e_last) := by
        refine ⟨(isGhostKMatching_def (k - 1) _).mpr
          ⟨by rw [Finset.card_erase_of_mem he_last, hcM],
           fun e₁ h₁ e₂ h₂ h2 ↦ h2M _ (Finset.mem_erase.mp h₁).2 _
             (Finset.mem_erase.mp h₂).2 h2,
           fun e₁ h₁ e₂ h₂ a ha₁ ha₂ ↦ haM _ (Finset.mem_erase.mp h₁).2 _
             (Finset.mem_erase.mp h₂).2 a ha₁ ha₂⟩, fun e he _ h2 ↦ ?_⟩
        exact (Finset.mem_erase.mp he).1
          (h2M e (Finset.mem_erase.mp he).2 e_last he_last (h2.trans h2_last.symm))
      have hle_sub := minSubgraphGhostCost_le_of_isSubgraphGhostKMatching hn (cost := cost) hsub
      have he_nonneg : 0 ≤ cost₀ e_last := by
        by_cases h_eq : e_last = lastGhostEdge m n hn
        · subst h_eq; simp [cost₀]
        · rw [show cost₀ e_last = cost e_last from Function.update_of_ne h_eq 0 cost]
          exact hcost e_last
      have hrest : matchingCost cost (M.erase e_last) ≤ matchingCost cost₀ M := by
        rw [matchingCost_def, matchingCost_def, ← Finset.add_sum_erase _ _ he_last]
        have hsum_eq : ∑ e ∈ M.erase e_last, cost e = ∑ e ∈ M.erase e_last, cost₀ e :=
          Finset.sum_congr rfl fun e he ↦
            (Function.update_of_ne (fun h : e = _ ↦ hsub.2 e he hn (by simp [h])) 0 cost).symm
        linarith
      exact hle_sub.trans hrest
    · push Not at hhit
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
      have hsub : IsSubgraphGhostKMatching (k - 1) m n (M.erase e₀) :=
        ⟨(isGhostKMatching_def (k - 1) _).mpr
          ⟨by rw [Finset.card_erase_of_mem he₀, hcM],
           fun e₁ h₁ e₂ h₂ h2 ↦ h2M _ (Finset.mem_erase.mp h₁).2 _
             (Finset.mem_erase.mp h₂).2 h2,
           fun e₁ h₁ e₂ h₂ a ha₁ ha₂ ↦ haM _ (Finset.mem_erase.mp h₁).2 _
             (Finset.mem_erase.mp h₂).2 a ha₁ ha₂⟩,
          fun e he _ h2 ↦ hhit e (Finset.mem_erase.mp he).2 h2⟩
      have hle_sub := minSubgraphGhostCost_le_of_isSubgraphGhostKMatching hn (cost := cost) hsub
      have he₀_nonneg : 0 ≤ cost₀ e₀ := by
        have hne : e₀ ≠ lastGhostEdge m n hn := fun h ↦ hhit e₀ he₀ (by simp [h])
        rw [show cost₀ e₀ = cost e₀ from Function.update_of_ne hne 0 cost]
        exact hcost e₀
      have hrest : matchingCost cost (M.erase e₀) ≤ matchingCost cost₀ M := by
        rw [matchingCost_def, matchingCost_def, ← Finset.add_sum_erase _ _ he₀]
        have hsum_eq : ∑ e ∈ M.erase e₀, cost e = ∑ e ∈ M.erase e₀, cost₀ e :=
          Finset.sum_congr rfl fun e he ↦ (Function.update_of_ne
            (fun h : e = _ ↦ hhit e (Finset.mem_erase.mp he).2 (by simp [h])) 0 cost).symm
        linarith
      exact hle_sub.trans hrest

/-- Breakpoint characterization for participation of the last ghost edge `(g, b_n)`: at any `x : ℝ`
away from the tie point `x ≠ minCostWithoutLastGhost k m n cost - minSubgraphGhostCost (k - 1) m n
cost`, every minimum-cost ghost `k`-matching `N` under `Function.update cost (lastGhostEdge m n hn)
x` contains `lastGhostEdge m n hn` if and only if
`x < minCostWithoutLastGhost k m n cost - minSubgraphGhostCost (k - 1) m n cost`. -/
theorem lastGhost_mem_min_iff {k m n : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk : k ≤ n)
    (hfeas : k ≤ n - 1 ∨ 1 ≤ m) (cost : Option (Fin m) × Fin n → ℝ) {x : ℝ}
    (htie : x ≠ minCostWithoutLastGhost k m n cost - minSubgraphGhostCost (k - 1) m n cost)
    {N : Finset (Option (Fin m) × Fin n)} (hN : IsGhostKMatching k N)
    (hN_min : matchingCost (Function.update cost (lastGhostEdge m n hn) x) N =
      minGhostMatchingCost k m n (Function.update cost (lastGhostEdge m n hn) x)) :
    lastGhostEdge m n hn ∈ N ↔
      x < minCostWithoutLastGhost k m n cost - minSubgraphGhostCost (k - 1) m n cost := by
  let cost_x := Function.update cost (lastGhostEdge m n hn) x
  have hpw := minGhostMatchingCost_update_lastGhost_eq hn hk1 hk hfeas cost x
  constructor
  · intro hmem
    have hsub : IsSubgraphGhostKMatching (k - 1) m n (N.erase (lastGhostEdge m n hn)) :=
      ((isGhostKMatching_with_lastGhost_iff hn hk1).mp ⟨hN, hmem⟩).1
    have hle_sub := minSubgraphGhostCost_le_of_isSubgraphGhostKMatching hn (cost := cost) hsub
    have hsplit : matchingCost cost_x N =
        matchingCost cost (N.erase (lastGhostEdge m n hn)) + x := by
      rw [matchingCost_def, ← Finset.add_sum_erase _ _ hmem]
      have hx_eq : cost_x (lastGhostEdge m n hn) = x := Function.update_self _ _ _
      have hsum_eq : ∑ e ∈ N.erase (lastGhostEdge m n hn), cost_x e =
          matchingCost cost (N.erase (lastGhostEdge m n hn)) := by
        rw [matchingCost_def]
        exact Finset.sum_congr rfl fun e he ↦
          Function.update_of_ne (Finset.mem_erase.mp he).1 x cost
      rw [hx_eq, hsum_eq]; ring
    have hle_inf : matchingCost cost_x N ≤ minCostWithoutLastGhost k m n cost := by
      rw [hN_min, hpw]; exact min_le_right _ _
    have hle_x : x ≤ minCostWithoutLastGhost k m n cost - minSubgraphGhostCost (k - 1) m n cost :=
      by linarith
    exact lt_of_le_of_ne hle_x htie
  · intro hlt
    by_contra hnot_mem
    have hsum_eq : matchingCost cost_x N = matchingCost cost N := by
      rw [matchingCost_def, matchingCost_def]
      refine Finset.sum_congr rfl fun e he ↦ Function.update_of_ne ?_ x cost
      rintro rfl; exact hnot_mem he
    have hge : minCostWithoutLastGhost k m n cost ≤ matchingCost cost N := by
      rw [minCostWithoutLastGhost_eq_inf' hn hk hfeas cost]
      exact Finset.inf'_le _ (mem_ghostKMatchingsWithoutLastGhost.mpr ⟨hN, hnot_mem⟩)
    have hle_lin : matchingCost cost_x N ≤ minSubgraphGhostCost (k - 1) m n cost + x := by
      rw [hN_min, hpw]; exact min_le_left _ _
    linarith

/-- Unique-optimum specialization of `lastGhost_mem_min_iff`: when `N` is the unique minimum-cost
ghost `k`-matching under `Function.update cost (lastGhostEdge m n hn) x`, `x` cannot be the tie
point between the two regimes, so `lastGhostEdge m n hn ∈ N` holds if and only if
`x < minCostWithoutLastGhost k m n cost - minSubgraphGhostCost (k - 1) m n cost`. -/
theorem lastGhost_mem_unique_min_iff {k m n : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk : k ≤ n)
    (hfeas : k ≤ n - 1 ∨ 1 ≤ m) (cost : Option (Fin m) × Fin n → ℝ) {x : ℝ}
    {N : Finset (Option (Fin m) × Fin n)} (hN : IsGhostKMatching k N)
    (hN_unique : ∀ Y, IsGhostKMatching k Y → Y ≠ N →
      matchingCost (Function.update cost (lastGhostEdge m n hn) x) N <
        matchingCost (Function.update cost (lastGhostEdge m n hn) x) Y) :
    lastGhostEdge m n hn ∈ N ↔
      x < minCostWithoutLastGhost k m n cost - minSubgraphGhostCost (k - 1) m n cost := by
  let cost_x := Function.update cost (lastGhostEdge m n hn) x
  have hN_min : matchingCost cost_x N = minGhostMatchingCost k m n cost_x := by
    obtain ⟨M₀, hM₀, hmin₀⟩ := exists_isGhostKMatching_matchingCost_eq hk cost_x
    by_cases hMN : M₀ = N
    · exact hMN ▸ hmin₀
    · exact absurd (minGhostMatchingCost_le_of_isGhostKMatching (cost := cost_x) hN)
        (not_le_of_gt (hmin₀ ▸ hN_unique M₀ hM₀ hMN))
  have htie : x ≠ minCostWithoutLastGhost k m n cost - minSubgraphGhostCost (k - 1) m n cost := by
    intro heq
    have hk_sub : k - 1 ≤ n - 1 := by omega
    obtain ⟨M₀, hM₀, hmin₀⟩ := exists_isSubgraphGhostKMatching_matchingCost_eq hn hk_sub cost
    have hnot_mem : lastGhostEdge m n hn ∉ M₀ := fun h ↦ hM₀.2 _ h hn rfl
    let M_with := insert (lastGhostEdge m n hn) M₀
    have hM_with : IsGhostKMatching k M_with :=
      ((isGhostKMatching_with_lastGhost_iff hn hk1).mpr
        ⟨(Finset.erase_insert hnot_mem).symm ▸ hM₀, Finset.mem_insert_self _ _⟩).1
    have hcost_with : matchingCost cost_x M_with = minSubgraphGhostCost (k - 1) m n cost + x := by
      rw [matchingCost_def, Finset.sum_insert hnot_mem]
      have hx_eq : cost_x (lastGhostEdge m n hn) = x := Function.update_self _ _ _
      have hsum_eq : ∑ e ∈ M₀, cost_x e = matchingCost cost M₀ := by
        rw [matchingCost_def]
        refine Finset.sum_congr rfl fun e he ↦ Function.update_of_ne ?_ x cost
        rintro rfl; exact hnot_mem he
      rw [hx_eq, hsum_eq, hmin₀]; ring
    obtain ⟨M_wo, hM_wo, hmin_wo⟩ := Finset.exists_mem_eq_inf'
      (ghostKMatchingsWithoutLastGhost_nonempty hn hk hfeas) (matchingCost cost)
    rcases mem_ghostKMatchingsWithoutLastGhost.mp hM_wo with ⟨hM_wo_gh, hwo_not⟩
    have hcost_wo : matchingCost cost_x M_wo = minCostWithoutLastGhost k m n cost := by
      have hsum_eq : matchingCost cost_x M_wo = matchingCost cost M_wo := by
        rw [matchingCost_def, matchingCost_def]
        refine Finset.sum_congr rfl fun e he ↦ Function.update_of_ne ?_ x cost
        rintro rfl; exact hwo_not he
      rw [hsum_eq, ← hmin_wo, minCostWithoutLastGhost_eq_inf' hn hk hfeas cost]
    have hne_both : M_with ≠ M_wo := fun h ↦
      hwo_not (h ▸ Finset.mem_insert_self _ _)
    by_cases hNw : M_with = N
    · have hlt_wo : matchingCost cost_x N < matchingCost cost_x M_wo :=
        hN_unique M_wo hM_wo_gh (hNw ▸ hne_both.symm)
      rw [← hNw] at hlt_wo
      linarith
    · have hle_min : minGhostMatchingCost k m n cost_x ≤ matchingCost cost_x M_with :=
        minGhostMatchingCost_le_of_isGhostKMatching (cost := cost_x) hM_with
      have hlt_w : matchingCost cost_x N < matchingCost cost_x M_with :=
        hN_unique M_with hM_with hNw
      have hpw : minGhostMatchingCost k m n cost_x =
          min (minSubgraphGhostCost (k - 1) m n cost + x)
            (minCostWithoutLastGhost k m n cost) :=
        minGhostMatchingCost_update_lastGhost_eq hn hk1 hk hfeas cost x
      have hmin_eq : min (minSubgraphGhostCost (k - 1) m n cost + x)
          (minCostWithoutLastGhost k m n cost) = minSubgraphGhostCost (k - 1) m n cost + x :=
        min_eq_left (by linarith)
      linarith
  exact lastGhost_mem_min_iff hn hk1 hk hfeas cost htie hN hN_min

end PiecewiseLinearLastGhost

end Papers.arxiv_2602_07563
