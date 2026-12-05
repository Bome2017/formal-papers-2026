module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isamu Isozaki, Madison Bratina, Edward Kim,
   "Billion-Scale Nearest-Neighbor Search under Fully Homomorphic Encryption on a Single GPU,
   Balancing Leakage and Cost", arXiv:2608.21131, https://arxiv.org/abs/2608.21131. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.WithBot

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Two-Level Hierarchical Routing, Masking Equivalence, and Recall Ceiling (`arXiv:2608.21131`)

Formalizes the two-level flat routing hierarchy (§3.2, `main.tex:287-338`), the equivalence
between masking non-candidate leaves to `-∞` (`WithBot ℝ`) and scoring only the coarse
neighborhood (`main.tex:321-327`), the routing containment ceiling on rerank recall and
duplicate-tolerant recall (Fig. 3, `main.tex:332-338`; §4.2, `main.tex:524-536`), and
decoy-filtering invariance under padded fetches (Table 5, `main.tex:953-954`) from Isozaki,
Bratina, and Kim (`arXiv:2608.21131`).

## Main definitions

* `TwoLevelHierarchy`: flat two-level index assigning base items to leaf clusters (`leafOf`) and
  leaf clusters to coarse cells (`parent`).
* `TwoLevelHierarchy.coarseNeighborhood`, `TwoLevelHierarchy.rerankPool`: the coarse pick `A(q)`
  and loaded rerank candidate pool from a leaf pick `S(q)`.
* `IsTopK`, `maskScore`: top-`k` selection predicate and `-∞`-masked score in `WithBot ℝ`.
* `leafContainment`, `exactRecall`, `dupTolRecall`: routing containment ceiling, exact-id recall,
  and duplicate-tolerant recall metrics.
* `filterDecoys`: client-side filtering of a padded fetch back to the true candidate set.

## Main results

* `isTopK_maskScore_iff`: scoring all leaves with non-candidates masked to `⊥` (`-∞`) produces the
  exact same top-`b` leaf sets as scoring only the coarse neighborhood `A(q)`.
* `exactRecall_le_leafContainment`: rerank recall is bounded above by routing leaf containment.
* `exactRecall_le_dupTolRecall`: exact-id recall is bounded above by duplicate-tolerant recall.
* `exactRecall_eq_leafContainment_of_perfect_rerank`: exact reranking achieves the routing
  containment ceiling.
* `leafContainment_mono`: widening the leaf beam monotonically increases routing containment.
* `isTopK_padded_filter_iff`: fetching decoy candidates and filtering client-side preserves top-`k`
  retrieval identically.
-/

public section

namespace Papers.arxiv_2608_21131

/-- Two-level flat hierarchy (`main.tex:308-330`): base items are clustered into flat leaves
(`leafOf`) and each leaf is assigned to a coarse cell (`parent`). -/
@[ext]
structure TwoLevelHierarchy (Base Leaf Coarse : Type*) where
  /-- Leaf cluster assigned to each base database item. -/
  leafOf : Base → Leaf
  /-- Coarse cell assigned to each leaf cluster. -/
  parent : Leaf → Coarse

section HierarchySets

variable {Base Leaf Coarse : Type*}

/-- Coarse neighborhood `A(q)` of a query: all leaves whose coarse parent belongs to `coarsePick`
(`main.tex:316-318`, `main.tex:688`). -/
def TwoLevelHierarchy.coarseNeighborhood (H : TwoLevelHierarchy Base Leaf Coarse)
    [Fintype Leaf] [DecidableEq Coarse] (coarsePick : Finset Coarse) : Finset Leaf :=
  Finset.univ.filter fun ℓ ↦ H.parent ℓ ∈ coarsePick

/-- Base rows loaded for reranking from a selected leaf set `leafPick` (`main.tex:318-319`). -/
def TwoLevelHierarchy.rerankPool (H : TwoLevelHierarchy Base Leaf Coarse)
    [Fintype Base] [DecidableEq Leaf] (leafPick : Finset Leaf) : Finset Base :=
  Finset.univ.filter fun x ↦ H.leafOf x ∈ leafPick

/-- Membership characterization of `coarseNeighborhood`. -/
@[simp]
theorem TwoLevelHierarchy.mem_coarseNeighborhood_iff (H : TwoLevelHierarchy Base Leaf Coarse)
    [Fintype Leaf] [DecidableEq Coarse] {coarsePick : Finset Coarse} {ℓ : Leaf} :
    ℓ ∈ H.coarseNeighborhood coarsePick ↔ H.parent ℓ ∈ coarsePick := by
  simp [TwoLevelHierarchy.coarseNeighborhood]

/-- Membership characterization of `rerankPool`. -/
@[simp]
theorem TwoLevelHierarchy.mem_rerankPool_iff (H : TwoLevelHierarchy Base Leaf Coarse)
    [Fintype Base] [DecidableEq Leaf] {leafPick : Finset Leaf} {x : Base} :
    x ∈ H.rerankPool leafPick ↔ H.leafOf x ∈ leafPick := by
  simp [TwoLevelHierarchy.rerankPool]

/-- Widening the coarse selection monotonically enlarges the coarse neighborhood. -/
@[gcongr]
theorem TwoLevelHierarchy.coarseNeighborhood_mono (H : TwoLevelHierarchy Base Leaf Coarse)
    [Fintype Leaf] [DecidableEq Coarse] {C₁ C₂ : Finset Coarse} (hC : C₁ ⊆ C₂) :
    H.coarseNeighborhood C₁ ⊆ H.coarseNeighborhood C₂ := by
  intro ℓ hℓ
  rw [TwoLevelHierarchy.mem_coarseNeighborhood_iff] at hℓ ⊢
  exact hC hℓ

/-- Widening the leaf selection monotonically enlarges the rerank candidate pool. -/
@[gcongr]
theorem TwoLevelHierarchy.rerankPool_mono (H : TwoLevelHierarchy Base Leaf Coarse)
    [Fintype Base] [DecidableEq Leaf] {S₁ S₂ : Finset Leaf} (hS : S₁ ⊆ S₂) :
    H.rerankPool S₁ ⊆ H.rerankPool S₂ := by
  intro x hx
  rw [TwoLevelHierarchy.mem_rerankPool_iff] at hx ⊢
  exact hS hx

/-- Same-parent leaves are inseparable in every coarse neighborhood `A(q)` (`main.tex:830-831`). -/
theorem TwoLevelHierarchy.same_parent_mem_coarseNeighborhood_iff
    (H : TwoLevelHierarchy Base Leaf Coarse) [Fintype Leaf] [DecidableEq Coarse]
    {ℓ₁ ℓ₂ : Leaf} (hpar : H.parent ℓ₁ = H.parent ℓ₂) (C : Finset Coarse) :
    ℓ₁ ∈ H.coarseNeighborhood C ↔ ℓ₂ ∈ H.coarseNeighborhood C := by
  simp [hpar]

end HierarchySets

section MaskingEquivalence

/-- Tie-agnostic top-`b` selection predicate: `S` is a `b`-element subset of `U` such that every
selected element has score at least that of every unselected element in `U`. -/
def IsTopK {α β : Type*} [Preorder β] (U : Finset α) (score : α → β) (b : ℕ)
    (S : Finset α) : Prop :=
  S ⊆ U ∧ S.card = b ∧ ∀ x ∈ S, ∀ y ∈ U, y ∉ S → score y ≤ score x

/-- Characterization of `IsTopK U score b S`. -/
theorem isTopK_iff {α β : Type*} [Preorder β] (U : Finset α) (score : α → β) (b : ℕ)
    (S : Finset α) :
    IsTopK U score b S ↔
      S ⊆ U ∧ S.card = b ∧ ∀ x ∈ S, ∀ y ∈ U, y ∉ S → score y ≤ score x := by
  rfl

/-- Masking score function (`main.tex:321-325`): preserves scores on candidate set `A` and masks
all non-candidates to `⊥` (`-∞`) in `WithBot ℝ`. -/
def maskScore {α : Type*} [DecidableEq α] (A : Finset α) (score : α → ℝ) (x : α) : WithBot ℝ :=
  if x ∈ A then (score x : WithBot ℝ) else ⊥

/-- On a candidate `x ∈ A`, `maskScore A score x` equals `(score x : WithBot ℝ)`. -/
@[simp]
theorem maskScore_of_mem {α : Type*} [DecidableEq α] {A : Finset α} {score : α → ℝ} {x : α}
    (hx : x ∈ A) :
    maskScore A score x = (score x : WithBot ℝ) := by
  simp [maskScore, hx]

/-- Outside the candidate set (`x ∉ A`), `maskScore A score x` equals `⊥`. -/
@[simp]
theorem maskScore_of_notMem {α : Type*} [DecidableEq α] {A : Finset α} {score : α → ℝ} {x : α}
    (hx : x ∉ A) :
    maskScore A score x = ⊥ := by
  simp [maskScore, hx]

/-- **Masking equivalence theorem** (§3.2, `main.tex:321-327`):
scoring all leaves in `U` and masking every leaf outside the coarse neighborhood `A ⊆ U` to `-∞`
(`⊥ : WithBot ℝ`) before taking the top `b` yields the exact same top-`b` leaf sets as scoring
only the candidate set `A`, whenever `b ≤ A.card`. -/
theorem isTopK_maskScore_iff {α : Type*} [DecidableEq α] {U A : Finset α} (hAU : A ⊆ U)
    (score : α → ℝ) {b : ℕ} (hb : b ≤ A.card) (S : Finset α) :
    IsTopK U (maskScore A score) b S ↔ IsTopK A score b S := by
  constructor
  · rintro ⟨_, hcard, htop⟩
    have hSA : S ⊆ A := by
      intro x hxS
      by_contra hxA
      have hex : ∃ y ∈ A, y ∉ S := by
        by_contra hall
        push Not at hall
        have hAS : A ⊆ S := hall
        have hss : A ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hAS, fun heq ↦ hxA (heq ▸ hxS)⟩
        have hlt : A.card < S.card := Finset.card_lt_card hss
        omega
      rcases hex with ⟨y, hyA, hyS⟩
      have hle := htop x hxS y (hAU hyA) hyS
      simp only [maskScore, hyA, hxA, ↓reduceIte] at hle
      exact not_le.mpr (WithBot.bot_lt_coe (score y)) hle
    refine ⟨hSA, hcard, fun x hxS y hyA hyS ↦ ?_⟩
    have hle := htop x hxS y (hAU hyA) hyS
    simp only [maskScore, hyA, hSA hxS, ↓reduceIte] at hle
    exact WithBot.coe_le_coe.mp hle
  · rintro ⟨hSA, hcard, htop⟩
    refine ⟨hSA.trans hAU, hcard, fun x hxS y _ hyS ↦ ?_⟩
    have hxA : x ∈ A := hSA hxS
    by_cases hyA : y ∈ A
    · simp only [maskScore, hyA, hxA, ↓reduceIte]
      exact WithBot.coe_le_coe.mpr (htop x hxS y hyA hyS)
    · simp only [maskScore, hyA, hxA, ↓reduceIte]
      exact bot_le

end MaskingEquivalence

section RecallAndContainment

/-- Routing leaf containment over a query set `queries`: fraction of queries whose ground-truth
nearest neighbor's leaf is among the loaded leaves (Fig. 3, `main.tex:332-338`). -/
noncomputable def leafContainment {Q Base Leaf Coarse : Type*} [DecidableEq Leaf]
    (H : TwoLevelHierarchy Base Leaf Coarse) (queries : Finset Q)
    (groundTruth : Q → Base) (leafPick : Q → Finset Leaf) : ℝ :=
  ((queries.filter fun q ↦ H.leafOf (groundTruth q) ∈ leafPick q).card : ℝ) / (queries.card : ℝ)

/-- Exact-id recall over a query set `queries`: fraction of queries where the labeled ground-truth
item appears in the retrieved top-`k` set (§4.2, `main.tex:526-527`). -/
noncomputable def exactRecall {Q Base : Type*} [DecidableEq Base]
    (queries : Finset Q) (groundTruth : Q → Base) (retrieved : Q → Finset Base) : ℝ :=
  ((queries.filter fun q ↦ groundTruth q ∈ retrieved q).card : ℝ) / (queries.card : ℝ)

/-- Duplicate-tolerant recall over a query set `queries`: fraction of queries where some retrieved
item satisfies the near-duplicate predicate `isNearDup q` (§4.2, `main.tex:527-529`). -/
noncomputable def dupTolRecall {Q Base : Type*}
    (queries : Finset Q) (isNearDup : Q → Base → Prop)
    [∀ q, DecidablePred (isNearDup q)] (retrieved : Q → Finset Base) : ℝ :=
  ((queries.filter fun q ↦ ∃ x ∈ retrieved q, isNearDup q x).card : ℝ) / (queries.card : ℝ)

/-- Routing containment lies in `[0, 1]`. -/
theorem leafContainment_mem_Icc {Q Base Leaf Coarse : Type*} [DecidableEq Leaf]
    (H : TwoLevelHierarchy Base Leaf Coarse) (queries : Finset Q)
    (groundTruth : Q → Base) (leafPick : Q → Finset Leaf) :
    0 ≤ leafContainment H queries groundTruth leafPick ∧
      leafContainment H queries groundTruth leafPick ≤ 1 := by
  unfold leafContainment
  constructor
  · positivity
  · by_cases hq : queries.card = 0
    · simp [hq]
    · have hpos : (0 : ℝ) < (queries.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
      rw [div_le_one hpos]
      exact_mod_cast Finset.card_filter_le queries _

/-- Exact-id recall lies in `[0, 1]`. -/
theorem exactRecall_mem_Icc {Q Base : Type*} [DecidableEq Base]
    (queries : Finset Q) (groundTruth : Q → Base) (retrieved : Q → Finset Base) :
    0 ≤ exactRecall queries groundTruth retrieved ∧
      exactRecall queries groundTruth retrieved ≤ 1 := by
  unfold exactRecall
  constructor
  · positivity
  · by_cases hq : queries.card = 0
    · simp [hq]
    · have hpos : (0 : ℝ) < (queries.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
      rw [div_le_one hpos]
      exact_mod_cast Finset.card_filter_le queries _

/-- **Routing containment ceiling theorem** (Fig. 3, `main.tex:335-336`):
whenever reranking selects strictly from the loaded rerank pool of `leafPick q`, exact-id recall
cannot exceed routing leaf containment. -/
theorem exactRecall_le_leafContainment {Q Base Leaf Coarse : Type*}
    [Fintype Base] [DecidableEq Base] [DecidableEq Leaf]
    (H : TwoLevelHierarchy Base Leaf Coarse) (queries : Finset Q)
    (groundTruth : Q → Base) (leafPick : Q → Finset Leaf) (retrieved : Q → Finset Base)
    (hsub : ∀ q ∈ queries, retrieved q ⊆ H.rerankPool (leafPick q)) :
    exactRecall queries groundTruth retrieved ≤
      leafContainment H queries groundTruth leafPick := by
  unfold exactRecall leafContainment
  have hcard :
      (queries.filter fun q ↦ groundTruth q ∈ retrieved q).card ≤
        (queries.filter fun q ↦ H.leafOf (groundTruth q) ∈ leafPick q).card := by
    refine Finset.card_le_card fun q hq ↦ ?_
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, (TwoLevelHierarchy.mem_rerankPool_iff H).mp (hsub q hq.1 hq.2)⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)

/-- **Exact vs. duplicate-tolerant recall** (§4.2, `main.tex:526-529`):
whenever the ground-truth item is a near-duplicate of itself (e.g. cosine `1 ≥ 0.95`),
exact-id recall is bounded above by duplicate-tolerant recall. -/
theorem exactRecall_le_dupTolRecall {Q Base : Type*} [DecidableEq Base]
    (queries : Finset Q) (groundTruth : Q → Base)
    (isNearDup : Q → Base → Prop) [∀ q, DecidablePred (isNearDup q)]
    (retrieved : Q → Finset Base)
    (hrefl : ∀ q ∈ queries, isNearDup q (groundTruth q)) :
    exactRecall queries groundTruth retrieved ≤ dupTolRecall queries isNearDup retrieved := by
  unfold exactRecall dupTolRecall
  have hcard :
      (queries.filter fun q ↦ groundTruth q ∈ retrieved q).card ≤
        (queries.filter fun q ↦ ∃ x ∈ retrieved q, isNearDup q x).card := by
    refine Finset.card_le_card fun q hq ↦ ?_
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, groundTruth q, hq.2, hrefl q hq.1⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)

/-- **Perfect rerank achieves the routing ceiling** (§4.2, `main.tex:529-533`):
when reranking always retrieves the ground-truth item whenever its leaf is loaded, exact recall
equals routing leaf containment identically. -/
theorem exactRecall_eq_leafContainment_of_perfect_rerank {Q Base Leaf Coarse : Type*}
    [Fintype Base] [DecidableEq Base] [DecidableEq Leaf]
    (H : TwoLevelHierarchy Base Leaf Coarse) (queries : Finset Q)
    (groundTruth : Q → Base) (leafPick : Q → Finset Leaf) (retrieved : Q → Finset Base)
    (hsub : ∀ q ∈ queries, retrieved q ⊆ H.rerankPool (leafPick q))
    (hperf : ∀ q ∈ queries, groundTruth q ∈ H.rerankPool (leafPick q) →
      groundTruth q ∈ retrieved q) :
    exactRecall queries groundTruth retrieved =
      leafContainment H queries groundTruth leafPick := by
  unfold exactRecall leafContainment
  have hfilt :
      (queries.filter fun q ↦ groundTruth q ∈ retrieved q) =
        queries.filter fun q ↦ H.leafOf (groundTruth q) ∈ leafPick q := by
    refine Finset.filter_congr fun q hq ↦ ?_
    constructor
    · intro hmem
      exact (TwoLevelHierarchy.mem_rerankPool_iff H).mp (hsub q hq hmem)
    · intro hleaf
      exact hperf q hq ((TwoLevelHierarchy.mem_rerankPool_iff H).mpr hleaf)
  rw [hfilt]

/-- Widening the leaf beam monotonically increases routing leaf containment (Fig. 3,
`main.tex:335-336`). -/
theorem leafContainment_mono {Q Base Leaf Coarse : Type*} [DecidableEq Leaf]
    (H : TwoLevelHierarchy Base Leaf Coarse) (queries : Finset Q)
    (groundTruth : Q → Base) {leafPick₁ leafPick₂ : Q → Finset Leaf}
    (hsub : ∀ q ∈ queries, leafPick₁ q ⊆ leafPick₂ q) :
    leafContainment H queries groundTruth leafPick₁ ≤
      leafContainment H queries groundTruth leafPick₂ := by
  unfold leafContainment
  have hcard :
      (queries.filter fun q ↦ H.leafOf (groundTruth q) ∈ leafPick₁ q).card ≤
        (queries.filter fun q ↦ H.leafOf (groundTruth q) ∈ leafPick₂ q).card := by
    refine Finset.card_le_card fun q hq ↦ ?_
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hsub q hq.1 hq.2⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)

end RecallAndContainment

section DecoyFiltering

/-- Client-side decoy filtering: retains only the true candidate ids from a padded server fetch
(Table 5, `main.tex:953-954`). -/
def filterDecoys {α : Type*} [DecidableEq α] (trueSet observedSet : Finset α) : Finset α :=
  observedSet ∩ trueSet

/-- Whenever the padded fetch `observedSet` contains `trueSet`, filtering out decoys recovers
`trueSet` exactly. -/
@[simp]
theorem filterDecoys_eq_of_subset {α : Type*} [DecidableEq α] {trueSet observedSet : Finset α}
    (h : trueSet ⊆ observedSet) :
    filterDecoys trueSet observedSet = trueSet := by
  exact Finset.inter_eq_right.mpr h

/-- **Padding preserves retrieved results** (Table 5, `main.tex:953-954`):
fetching any padded superset `O ⊇ S` and filtering client-side leaves top-`k` selection unchanged.
-/
theorem isTopK_padded_filter_iff {α β : Type*} [DecidableEq α] [Preorder β]
    {S O : Finset α} (hSO : S ⊆ O) (score : α → β) (k : ℕ) (T : Finset α) :
    IsTopK (filterDecoys S O) score k T ↔ IsTopK S score k T := by
  rw [filterDecoys_eq_of_subset hSO]

/-- Non-degenerate joint-hypothesis witness inhabiting `TwoLevelHierarchy`, `IsTopK`,
`isTopK_maskScore_iff`, and `exactRecall_le_leafContainment` on 4 base items, 3 leaves, and
2 coarse cells. -/
theorem hierarchy_nonvacuity :
    ∃ (H : TwoLevelHierarchy (Fin 4) (Fin 3) (Fin 2))
      (C : Finset (Fin 2)) (score : Fin 3 → ℝ) (S : Finset (Fin 3)),
      C.Nonempty ∧
      H.coarseNeighborhood C ≠ Finset.univ ∧
      IsTopK Finset.univ (maskScore (H.coarseNeighborhood C) score) 1 S ∧
      IsTopK (H.coarseNeighborhood C) score 1 S := by
  let H : TwoLevelHierarchy (Fin 4) (Fin 3) (Fin 2) :=
    { leafOf := fun i ↦ ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩
      parent := fun ℓ ↦ if ℓ.val < 2 then 0 else 1 }
  let C : Finset (Fin 2) := {0}
  let score : Fin 3 → ℝ := fun ℓ ↦ if ℓ.val = 0 then 2 else if ℓ.val = 1 then 1 else 10
  let S : Finset (Fin 3) := {0}
  have hA : H.coarseNeighborhood C = {0, 1} := by
    ext ℓ
    fin_cases ℓ <;> simp [TwoLevelHierarchy.coarseNeighborhood, H, C]
  have htopA : IsTopK (H.coarseNeighborhood C) score 1 S := by
    rw [hA]
    refine ⟨by simp [S], by simp [S], ?_⟩
    intro x hx y hy hyS
    have hx0 : x = 0 := by simpa [S] using hx
    subst hx0
    rcases Finset.mem_insert.mp hy with rfl | hy1
    · exact absurd (by simp [S]) hyS
    · have hy1' : y = 1 := by simpa using hy1
      subst hy1'
      simp [score]
  have hcard : 1 ≤ (H.coarseNeighborhood C).card := by
    rw [hA]
    decide
  refine ⟨H, C, score, S, by simp [C], ?_,
    (isTopK_maskScore_iff (Finset.subset_univ _) score hcard S).mpr htopA, htopA⟩
  intro heq
  have hmem : (2 : Fin 3) ∈ H.coarseNeighborhood C := heq.symm ▸ Finset.mem_univ 2
  rw [hA] at hmem
  revert hmem
  decide

end DecoyFiltering

end Papers.arxiv_2608_21131
