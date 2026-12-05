module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish Chandramouleeswaran, Prajakta
   Nimbhorkar, "Approximate Envy-Freeness and Pareto Optimality Beyond Additivity",
   arXiv:2607.18220, https://arxiv.org/abs/2607.18220. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Basic
public import Papers.arxiv_2607_18220.Defs
import Mathlib.Tactic.FinCases

/-!
# Nonexistence of Simultaneously EF1 and Pareto Optimal Allocations

Formalization of Sections 3 and 4 of `arXiv:2607.18220` (*Approximate Envy-Freeness and Pareto
Optimality Beyond Additivity*): the two-agent, six-item unweighted coverage instance from Table 1
(`tab:valuations`) admits no `EF1 + PO` allocation when items are treated as goods (Theorem 1,
`thm:nonexistance`) or as chores (Theorem 2, `thm:chores`).

## Main definitions

* `Papers.arxiv_2607_18220.tableCover`: the unweighted coverage sets over `U = {u₁, ..., u₇}`
  from Table 1 (`tab:valuations`).
* `Papers.arxiv_2607_18220.tableValuation`: the two-agent, six-item unweighted coverage
  valuation profile `MonotoneValuation 2 6 ℕ`.
* `Papers.arxiv_2607_18220.goodsPOAlloc₁`, `Papers.arxiv_2607_18220.goodsPOAlloc₂`: the two
  unique Pareto optimal goods allocations `({p₁, p₂, p₃, r'}, {q, r})` and
  `({q, r'}, {p₁, p₂, p₃, r})`.
* `Papers.arxiv_2607_18220.chorePOAlloc₁`, `Papers.arxiv_2607_18220.chorePOAlloc₂`: the two
  unique `(5, 4)` / `(4, 5)` Pareto optimal chore allocations.

## Main results

* `Papers.arxiv_2607_18220.tableValuation_isSubmodularProfile`: both agents in Table 1 have
  normalized monotone submodular (unweighted coverage) valuations.
* `Papers.arxiv_2607_18220.table_claim_val75` (`clm:val75`),
  `Papers.arxiv_2607_18220.table_claim_val66` (`clm:val66`): upper bounds on simultaneous
  bundle values in Table 1.
* `Papers.arxiv_2607_18220.table_goods_paretoOptimal_iff`: exact characterization of the
  Pareto optimal goods allocations of Table 1.
* `Papers.arxiv_2607_18220.table_no_ef1_po_goods` (Theorem 1, `thm:nonexistance`): Table 1
  admits no `EF1 + PO` allocation of goods (also transferred to `ℝ≥0`).
* `Papers.arxiv_2607_18220.table_chore_claim_valuebelow5` (`clm:valuebelow5`),
  `Papers.arxiv_2607_18220.table_chore_claim_value6` (`clm:value6`),
  `Papers.arxiv_2607_18220.table_chore_claim_value5_bound` /
  `Papers.arxiv_2607_18220.table_chore_claim_value5_unique_and_po` (`clm:value5`): disutility
  frontier claims for chores.
* `Papers.arxiv_2607_18220.table_no_ef1_po_chores` (Theorem 2, `thm:chores`): Table 1 admits
  no `EF1 + PO` allocation of chores (also transferred to `ℝ≥0`).
-/

public section

namespace Papers.arxiv_2607_18220

open Cslib.Algorithms.Lean.Submodular
open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Table 1: The six items and unweighted coverage valuations -/

/-- Item `p₁` (index `0`) in Table 1 (`tab:valuations`). -/
@[expose] def itemP1 : Fin 6 := 0

/-- Item `p₂` (index `1`) in Table 1 (`tab:valuations`). -/
@[expose] def itemP2 : Fin 6 := 1

/-- Item `p₃` (index `2`) in Table 1 (`tab:valuations`). -/
@[expose] def itemP3 : Fin 6 := 2

/-- Item `q` (index `3`) in Table 1 (`tab:valuations`). -/
@[expose] def itemQ : Fin 6 := 3

/-- Item `r` (index `4`) in Table 1 (`tab:valuations`). -/
@[expose] def itemR : Fin 6 := 4

/-- Item `r'` (index `5`) in Table 1 (`tab:valuations`). -/
@[expose] def itemR' : Fin 6 := 5

/-- Coverage sets `A_j ⊆ {u₁, ..., u₇}` for agents `1` (index `0`) and `2` (index `1`) in Table 1
(`tab:valuations`, `main.tex:174-198`), where `uₖ` is indexed by `k - 1 : Fin 7`. -/
@[expose] def tableCover : Fin 2 → Fin 6 → Finset (Fin 7)
  | 0, 0 => {0, 4}
  | 0, 1 => {1, 5}
  | 0, 2 => {2, 6}
  | 0, 3 => {4, 5, 6}
  | 0, 4 => {3, 4, 5, 6}
  | 0, 5 => {2, 3}
  | 1, 0 => {0, 4}
  | 1, 1 => {1, 5}
  | 1, 2 => {2, 6}
  | 1, 3 => {4, 5, 6}
  | 1, 4 => {2, 3}
  | 1, 5 => {3, 4, 5, 6}

/-- The two-agent, six-item unweighted coverage valuation profile from Table 1
(`tab:valuations`). -/
@[expose] def tableValuation : MonotoneValuation 2 6 ℕ where
  val i S := unweightedCoverage (tableCover i) S
  mono i _ _ hST := monotone_unweightedCoverage (tableCover i) hST

/-- Agent `i`'s valuation in Table 1 is an unweighted coverage valuation. -/
theorem tableValuation_val_eq_unweightedCoverage (i : Fin 2) (S : Finset (Fin 6)) :
    tableValuation.val i S = unweightedCoverage (tableCover i) S := rfl

/-- Both agents in Table 1 have normalized monotone submodular valuations. -/
theorem tableValuation_isSubmodularProfile : IsSubmodularProfile tableValuation := fun i ↦
  ⟨unweightedCoverage_empty (tableCover i), isSubmodular_unweightedCoverage (tableCover i)⟩

/-- Indicator-variable expansion of agent `1`'s valuation `v₁(S)` (`main.tex:208-212`). -/
theorem tableValuation_val_zero_eq (S : Finset (Fin 6)) :
    tableValuation.val 0 S =
      (if itemP1 ∈ S then 1 else 0) +
      (if itemP2 ∈ S then 1 else 0) +
      (if itemP3 ∈ S ∨ itemR' ∈ S then 1 else 0) +
      (if itemR ∈ S ∨ itemR' ∈ S then 1 else 0) +
      (if itemP1 ∈ S ∨ itemQ ∈ S ∨ itemR ∈ S then 1 else 0) +
      (if itemP2 ∈ S ∨ itemQ ∈ S ∨ itemR ∈ S then 1 else 0) +
      (if itemP3 ∈ S ∨ itemQ ∈ S ∨ itemR ∈ S then 1 else 0) := by
  revert S; decide

/-- Indicator-variable expansion of agent `2`'s valuation `v₂(S)` (`main.tex:215-219`). -/
theorem tableValuation_val_one_eq (S : Finset (Fin 6)) :
    tableValuation.val 1 S =
      (if itemP1 ∈ S then 1 else 0) +
      (if itemP2 ∈ S then 1 else 0) +
      (if itemP3 ∈ S ∨ itemR ∈ S then 1 else 0) +
      (if itemR ∈ S ∨ itemR' ∈ S then 1 else 0) +
      (if itemP1 ∈ S ∨ itemQ ∈ S ∨ itemR' ∈ S then 1 else 0) +
      (if itemP2 ∈ S ∨ itemQ ∈ S ∨ itemR' ∈ S then 1 else 0) +
      (if itemP3 ∈ S ∨ itemQ ∈ S ∨ itemR' ∈ S then 1 else 0) := by
  revert S; decide

/-- Every bundle has value at most `7` for either agent in Table 1. -/
theorem table_val_le_seven (i : Fin 2) (S : Finset (Fin 6)) : tableValuation.val i S ≤ 7 := by
  rw [tableValuation_val_eq_unweightedCoverage, unweightedCoverage_eq_card_biUnion]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 7)

/-- A bundle of value `7` for either agent must contain both `p₁` and `p₂`. -/
theorem table_mem_p1_p2_of_val_eq_seven {i : Fin 2} {S : Finset (Fin 6)}
    (h : tableValuation.val i S = 7) : itemP1 ∈ S ∧ itemP2 ∈ S := by
  revert i S h; decide

/-- A bundle missing both `p₁` and `p₂` has value at most `5` for either agent. -/
theorem table_val_le_five_of_not_mem_p1_p2 {i : Fin 2} {S : Finset (Fin 6)}
    (hp1 : itemP1 ∉ S) (hp2 : itemP2 ∉ S) : tableValuation.val i S ≤ 5 := by
  revert i S hp1 hp2; decide

/-! ### Section 3: Nonexistence of `EF1 + PO` allocations for goods -/

/-- **Claim 3.1 (`clm:val75`, disjoint-bundle form)**: for any two disjoint bundles `S₁, S₂` of the
six items in Table 1, if either agent gets a `7`-valued bundle, the other agent's bundle has value
at most `5`. -/
theorem table_disjoint_claim_val75 {S₁ S₂ : Finset (Fin 6)} (hdisj : Disjoint S₁ S₂) :
    (tableValuation.val 0 S₁ = 7 → tableValuation.val 1 S₂ ≤ 5) ∧
    (tableValuation.val 1 S₂ = 7 → tableValuation.val 0 S₁ ≤ 5) := by
  constructor
  · intro h7
    obtain ⟨hp1, hp2⟩ := table_mem_p1_p2_of_val_eq_seven h7
    exact table_val_le_five_of_not_mem_p1_p2
      (Finset.disjoint_left.1 hdisj hp1) (Finset.disjoint_left.1 hdisj hp2)
  · intro h7
    obtain ⟨hp1, hp2⟩ := table_mem_p1_p2_of_val_eq_seven h7
    exact table_val_le_five_of_not_mem_p1_p2
      (Finset.disjoint_right.1 hdisj hp1) (Finset.disjoint_right.1 hdisj hp2)

/-- **Claim 3.1 (`clm:val75`, `main.tex:223-225`)**: in any allocation of Table 1, if either agent
gets a `7`-valued bundle, then the other agent gets a bundle of value at most `5`. -/
theorem table_claim_val75 (A : BundleAllocation 2 6) :
    (tableValuation.val 0 (A.bundle 0) = 7 → tableValuation.val 1 (A.bundle 1) ≤ 5) ∧
    (tableValuation.val 1 (A.bundle 1) = 7 → tableValuation.val 0 (A.bundle 0) ≤ 5) :=
  table_disjoint_claim_val75 (A.pairwiseDisjoint (by decide))

/-- **Claim 3.2 (`clm:val66`, disjoint-bundle form)**: no two disjoint bundles `S₁, S₂` of Table 1
simultaneously give both agents value at least `6`. -/
theorem table_disjoint_claim_val66 {S₁ S₂ : Finset (Fin 6)} (hdisj : Disjoint S₁ S₂) :
    ¬ (6 ≤ tableValuation.val 0 S₁ ∧ 6 ≤ tableValuation.val 1 S₂) := by
  rintro ⟨h1, h2⟩
  have hsub : S₂ ⊆ S₁ᶜ := Finset.subset_compl_iff_disjoint_left.2 hdisj
  have h2' : 6 ≤ tableValuation.val 1 S₁ᶜ := h2.trans (tableValuation.mono 1 hsub)
  have hno : ∀ S : Finset (Fin 6),
      ¬ (6 ≤ tableValuation.val 0 S ∧ 6 ≤ tableValuation.val 1 Sᶜ) := by decide
  exact hno S₁ ⟨h1, h2'⟩

/-- **Claim 3.2 (`clm:val66`, `main.tex:231-233`)**: there is no allocation of Table 1 that assigns
a bundle of value `6` to both agents. -/
theorem table_claim_val66 (A : BundleAllocation 2 6) :
    ¬ (tableValuation.val 0 (A.bundle 0) = 6 ∧ tableValuation.val 1 (A.bundle 1) = 6) :=
  fun ⟨h1, h2⟩ ↦ table_disjoint_claim_val66 (A.pairwiseDisjoint (by decide)) ⟨h1.ge, h2.ge⟩

/-- Bundle `{p₁, p₂, p₃, r'}` for agent `1` in the first PO allocation of Table 1. -/
@[expose] def goodsBundleX1 : Finset (Fin 6) := {itemP1, itemP2, itemP3, itemR'}

/-- Bundle `{q, r}` for agent `2` in the first PO allocation of Table 1. -/
@[expose] def goodsBundleX2 : Finset (Fin 6) := {itemQ, itemR}

/-- Bundle `{q, r'}` for agent `1` in the second PO allocation of Table 1. -/
@[expose] def goodsBundleY1 : Finset (Fin 6) := {itemQ, itemR'}

/-- Bundle `{p₁, p₂, p₃, r}` for agent `2` in the second PO allocation of Table 1. -/
@[expose] def goodsBundleY2 : Finset (Fin 6) := {itemP1, itemP2, itemP3, itemR}

/-- First Pareto optimal goods allocation of Table 1: `X₁ = {p₁, p₂, p₃, r'}`, `X₂ = {q, r}`
with values `(7, 5)`. -/
@[expose] def goodsPOAlloc₁ : BundleAllocation 2 6 where
  bundle | 0 => goodsBundleX1 | 1 => goodsBundleX2
  pairwiseDisjoint i j hij := by revert i j hij; decide

/-- Second Pareto optimal goods allocation of Table 1: `Y₁ = {q, r'}`, `Y₂ = {p₁, p₂, p₃, r}`
with values `(5, 7)`. -/
@[expose] def goodsPOAlloc₂ : BundleAllocation 2 6 where
  bundle | 0 => goodsBundleY1 | 1 => goodsBundleY2
  pairwiseDisjoint i j hij := by revert i j hij; decide

/-- `goodsPOAlloc₁` allocates all six items. -/
theorem isComplete_goodsPOAlloc₁ : goodsPOAlloc₁.IsComplete := by
  intro g; fin_cases g <;> decide

/-- `goodsPOAlloc₂` allocates all six items. -/
theorem isComplete_goodsPOAlloc₂ : goodsPOAlloc₂.IsComplete := by
  intro g; fin_cases g <;> decide

/-- Bundle of agent `1` in `goodsPOAlloc₁`. -/
theorem goodsPOAlloc₁_bundle_zero : goodsPOAlloc₁.bundle 0 = goodsBundleX1 := rfl

/-- Bundle of agent `2` in `goodsPOAlloc₁`. -/
theorem goodsPOAlloc₁_bundle_one : goodsPOAlloc₁.bundle 1 = goodsBundleX2 := rfl

/-- Bundle of agent `1` in `goodsPOAlloc₂`. -/
theorem goodsPOAlloc₂_bundle_zero : goodsPOAlloc₂.bundle 0 = goodsBundleY1 := rfl

/-- Bundle of agent `2` in `goodsPOAlloc₂`. -/
theorem goodsPOAlloc₂_bundle_one : goodsPOAlloc₂.bundle 1 = goodsBundleY2 := rfl

@[simp] theorem val_goodsBundleX1_zero : tableValuation.val 0 goodsBundleX1 = 7 := by decide
@[simp] theorem val_goodsBundleX2_one : tableValuation.val 1 goodsBundleX2 = 5 := by decide
@[simp] theorem val_goodsBundleY1_zero : tableValuation.val 0 goodsBundleY1 = 5 := by decide
@[simp] theorem val_goodsBundleY2_one : tableValuation.val 1 goodsBundleY2 = 7 := by decide

/-- For any `g ∈ goodsBundleX1`, agent `2` values `goodsBundleX1 \ {g}` at `6`. -/
theorem val_goodsBundleX1_erase_one {g : Fin 6} (hg : g ∈ goodsBundleX1) :
    tableValuation.val 1 (goodsBundleX1 \ {g}) = 6 := by
  revert g hg; decide

/-- For any `g ∈ goodsBundleY2`, agent `1` values `goodsBundleY2 \ {g}` at `6`. -/
theorem val_goodsBundleY2_erase_zero {g : Fin 6} (hg : g ∈ goodsBundleY2) :
    tableValuation.val 0 (goodsBundleY2 \ {g}) = 6 := by
  revert g hg; decide

/-- Exact uniqueness of `(7, 5)` among all disjoint bundle pairs `(S₁, S₂)` in Table 1. -/
theorem table_disjoint_eq_goodsX_of_val_7_5 {S₁ S₂ : Finset (Fin 6)} (hdisj : Disjoint S₁ S₂)
    (h1 : tableValuation.val 0 S₁ = 7) (h2 : tableValuation.val 1 S₂ = 5) :
    S₁ = goodsBundleX1 ∧ S₂ = goodsBundleX2 := by
  have hsub : S₂ ⊆ S₁ᶜ := Finset.subset_compl_iff_disjoint_left.2 hdisj
  have h2' : 5 ≤ tableValuation.val 1 S₁ᶜ := h2 ▸ tableValuation.mono 1 hsub
  have hS1_uniq : ∀ S : Finset (Fin 6),
      tableValuation.val 0 S = 7 → 5 ≤ tableValuation.val 1 Sᶜ → S = goodsBundleX1 := by decide
  have hS1 : S₁ = goodsBundleX1 := hS1_uniq S₁ h1 h2'
  have hsub2 : S₂ ⊆ goodsBundleX2 := by
    have hcomp : goodsBundleX1ᶜ = goodsBundleX2 := by decide
    simpa only [hS1, hcomp] using hsub
  have hS2_uniq : ∀ S : Finset (Fin 6),
      S ⊆ goodsBundleX2 → tableValuation.val 1 S = 5 → S = goodsBundleX2 := by decide
  exact ⟨hS1, hS2_uniq S₂ hsub2 h2⟩

/-- Exact uniqueness of `(5, 7)` among all disjoint bundle pairs `(S₁, S₂)` in Table 1. -/
theorem table_disjoint_eq_goodsY_of_val_5_7 {S₁ S₂ : Finset (Fin 6)} (hdisj : Disjoint S₁ S₂)
    (h1 : tableValuation.val 0 S₁ = 5) (h2 : tableValuation.val 1 S₂ = 7) :
    S₁ = goodsBundleY1 ∧ S₂ = goodsBundleY2 := by
  have hsub : S₁ ⊆ S₂ᶜ := Finset.subset_compl_iff_disjoint_right.2 hdisj
  have h1' : 5 ≤ tableValuation.val 0 S₂ᶜ := h1 ▸ tableValuation.mono 0 hsub
  have hS2_uniq : ∀ S : Finset (Fin 6),
      tableValuation.val 1 S = 7 → 5 ≤ tableValuation.val 0 Sᶜ → S = goodsBundleY2 := by decide
  have hS2 : S₂ = goodsBundleY2 := hS2_uniq S₂ h2 h1'
  have hsub1 : S₁ ⊆ goodsBundleY1 := by
    have hcomp : goodsBundleY2ᶜ = goodsBundleY1 := by decide
    simpa only [hS2, hcomp] using hsub
  have hS1_uniq : ∀ S : Finset (Fin 6),
      S ⊆ goodsBundleY1 → tableValuation.val 0 S = 5 → S = goodsBundleY1 := by decide
  exact ⟨hS1_uniq S₁ hsub1 h1, hS2⟩

/-- Every disjoint bundle pair `(S₁, S₂)` in Table 1 is either one of the two Pareto optimal
partitions `(goodsBundleX1, goodsBundleX2)` or `(goodsBundleY1, goodsBundleY2)`, or is strictly
Pareto dominated by one of them. -/
theorem table_disjoint_po_trichotomy {S₁ S₂ : Finset (Fin 6)} (hdisj : Disjoint S₁ S₂) :
    (S₁ = goodsBundleX1 ∧ S₂ = goodsBundleX2) ∨
    (S₁ = goodsBundleY1 ∧ S₂ = goodsBundleY2) ∨
    (tableValuation.val 0 S₁ ≤ 7 ∧ tableValuation.val 1 S₂ ≤ 5 ∧
      (tableValuation.val 0 S₁ < 7 ∨ tableValuation.val 1 S₂ < 5)) ∨
    (tableValuation.val 0 S₁ ≤ 5 ∧ tableValuation.val 1 S₂ ≤ 7 ∧
      (tableValuation.val 0 S₁ < 5 ∨ tableValuation.val 1 S₂ < 7)) := by
  have ha := table_val_le_seven 0 S₁
  have hb := table_val_le_seven 1 S₂
  have ⟨h75a, h75b⟩ := table_disjoint_claim_val75 hdisj
  have h66 := table_disjoint_claim_val66 hdisj
  by_cases ha7 : tableValuation.val 0 S₁ = 7
  · have hb5 : tableValuation.val 1 S₂ ≤ 5 := h75a ha7
    by_cases hb5eq : tableValuation.val 1 S₂ = 5
    · exact Or.inl (table_disjoint_eq_goodsX_of_val_7_5 hdisj ha7 hb5eq)
    · exact Or.inr (Or.inr (Or.inl ⟨ha, hb5, Or.inr (by omega)⟩))
  · by_cases ha6 : tableValuation.val 0 S₁ = 6
    · have hb5 : tableValuation.val 1 S₂ ≤ 5 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨ha, hb5, Or.inl (by omega)⟩))
    · have ha5 : tableValuation.val 0 S₁ ≤ 5 := by omega
      by_cases hb7 : tableValuation.val 1 S₂ = 7
      · by_cases ha5eq : tableValuation.val 0 S₁ = 5
        · exact Or.inr (Or.inl (table_disjoint_eq_goodsY_of_val_5_7 hdisj ha5eq hb7))
        · exact Or.inr (Or.inr (Or.inr ⟨ha5, hb, Or.inl (by omega)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨ha5, hb, Or.inr (by omega)⟩))

/-- **Characterization of PO goods allocations in Table 1 (`main.tex:239`)**: an allocation is
Pareto optimal for Table 1 if and only if it is `goodsPOAlloc₁` or `goodsPOAlloc₂`. -/
theorem table_goods_paretoOptimal_iff (A : BundleAllocation 2 6) :
    tableValuation.IsParetoOptimal A ↔ A = goodsPOAlloc₁ ∨ A = goodsPOAlloc₂ := by
  constructor
  · rintro ⟨_, hnoDom⟩
    rcases table_disjoint_po_trichotomy (A.pairwiseDisjoint (by decide : (0 : Fin 2) ≠ 1)) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨ha, hb, hlt⟩ | ⟨ha, hb, hlt⟩
    · left
      ext i g
      fin_cases i
      · simp [goodsPOAlloc₁, h1]
      · simp [goodsPOAlloc₁, h2]
    · right
      ext i g
      fin_cases i
      · simp [goodsPOAlloc₂, h1]
      · simp [goodsPOAlloc₂, h2]
    · exfalso; refine hnoDom ⟨goodsPOAlloc₁, isComplete_goodsPOAlloc₁, ?_, ?_⟩
      · intro i; fin_cases i
        · simpa [goodsPOAlloc₁] using ha
        · simpa [goodsPOAlloc₁] using hb
      · rcases hlt with h | h
        · exact ⟨0, by simpa [goodsPOAlloc₁] using h⟩
        · exact ⟨1, by simpa [goodsPOAlloc₁] using h⟩
    · exfalso; refine hnoDom ⟨goodsPOAlloc₂, isComplete_goodsPOAlloc₂, ?_, ?_⟩
      · intro i; fin_cases i
        · simpa [goodsPOAlloc₂] using ha
        · simpa [goodsPOAlloc₂] using hb
      · rcases hlt with h | h
        · exact ⟨0, by simpa [goodsPOAlloc₂] using h⟩
        · exact ⟨1, by simpa [goodsPOAlloc₂] using h⟩
  · rintro (rfl | rfl)
    · refine ⟨isComplete_goodsPOAlloc₁, ?_⟩
      rintro ⟨B, _, hle, i₀, hlt⟩
      have h0 : 7 ≤ tableValuation.val 0 (B.bundle 0) := by simpa [goodsPOAlloc₁] using hle 0
      have h1 : 5 ≤ tableValuation.val 1 (B.bundle 1) := by simpa [goodsPOAlloc₁] using hle 1
      have h0eq : tableValuation.val 0 (B.bundle 0) = 7 :=
        le_antisymm (table_val_le_seven 0 _) h0
      have h1le : tableValuation.val 1 (B.bundle 1) ≤ 5 :=
        (table_claim_val75 B).1 h0eq
      fin_cases i₀
      · change tableValuation.val 0 goodsBundleX1 < tableValuation.val 0 (B.bundle 0) at hlt
        rw [val_goodsBundleX1_zero] at hlt
        omega
      · change tableValuation.val 1 goodsBundleX2 < tableValuation.val 1 (B.bundle 1) at hlt
        rw [val_goodsBundleX2_one] at hlt
        omega
    · refine ⟨isComplete_goodsPOAlloc₂, ?_⟩
      rintro ⟨B, _, hle, i₀, hlt⟩
      have h0 : 5 ≤ tableValuation.val 0 (B.bundle 0) := by simpa [goodsPOAlloc₂] using hle 0
      have h1 : 7 ≤ tableValuation.val 1 (B.bundle 1) := by simpa [goodsPOAlloc₂] using hle 1
      have h1eq : tableValuation.val 1 (B.bundle 1) = 7 :=
        le_antisymm (table_val_le_seven 1 _) h1
      have h0le : tableValuation.val 0 (B.bundle 0) ≤ 5 :=
        (table_claim_val75 B).2 h1eq
      fin_cases i₀
      · change tableValuation.val 0 goodsBundleY1 < tableValuation.val 0 (B.bundle 0) at hlt
        rw [val_goodsBundleY1_zero] at hlt
        omega
      · change tableValuation.val 1 goodsBundleY2 < tableValuation.val 1 (B.bundle 1) at hlt
        rw [val_goodsBundleY2_one] at hlt
        omega

/-- **Theorem 1 (`thm:nonexistance`, `main.tex:200-202`)**: the two-agent, six-item unweighted
coverage instance of Table 1 admits no allocation that is simultaneously `EF1` and `PO`. -/
theorem table_no_ef1_po_goods :
    ¬ ∃ A : BundleAllocation 2 6,
      tableValuation.IsEF1 A ∧ tableValuation.IsParetoOptimal A := by
  rintro ⟨A, hEF1, hPO⟩
  rcases (table_goods_paretoOptimal_iff A).1 hPO with rfl | rfl
  · rcases hEF1 1 0 with hle | ⟨g, hg, hle⟩
    · simp only [goodsPOAlloc₁, val_goodsBundleX2_one] at hle
      have h7 : tableValuation.val 1 goodsBundleX1 = 7 := by decide
      omega
    · simp only [goodsPOAlloc₁, val_goodsBundleX2_one] at hg hle
      have h6 := val_goodsBundleX1_erase_one hg
      omega
  · rcases hEF1 0 1 with hle | ⟨g, hg, hle⟩
    · simp only [goodsPOAlloc₂, val_goodsBundleY1_zero] at hle
      have h7 : tableValuation.val 0 goodsBundleY2 = 7 := by decide
      omega
    · simp only [goodsPOAlloc₂, val_goodsBundleY1_zero] at hg hle
      have h6 := val_goodsBundleY2_erase_zero hg
      omega

/-- **Theorem 1 over `ℝ≥0` (`NNReal`)**: viewing Table 1 as an `ℝ≥0`-valued unweighted coverage
(hence normalized monotone submodular) valuation profile, no `EF1 + PO` allocation exists. -/
theorem exists_submodular_no_ef1_po_goods_nnreal :
    ∃ V : MonotoneValuation 2 6 NNReal,
      IsSubmodularProfile V ∧
      ¬ ∃ A : BundleAllocation 2 6, V.IsEF1 A ∧ V.IsParetoOptimal A := by
  refine ⟨mapStrictMono tableValuation Nat.strictMono_cast,
    isSubmodularProfile_mapStrictMono tableValuation (f := Nat.castAddMonoidHom NNReal)
      Nat.strictMono_cast tableValuation_isSubmodularProfile, ?_⟩
  rintro ⟨A, hEF1, hPO⟩
  exact table_no_ef1_po_goods ⟨A,
    (isEF1_mapStrictMono_iff tableValuation Nat.strictMono_cast A).1 hEF1,
    (isParetoOptimal_mapStrictMono_iff tableValuation Nat.strictMono_cast A).1 hPO⟩

/-! ### Section 4: Nonexistence of `EF1 + PO` allocations for chores -/

private lemma table_complete_compl (A : BundleAllocation 2 6) (hA : A.IsComplete) :
    A.bundle 1 = (A.bundle 0)ᶜ := by
  ext g
  simp only [Finset.mem_compl]
  constructor
  · intro h1 h0
    exact Finset.disjoint_left.1 (A.pairwiseDisjoint (by decide)) h0 h1
  · intro h0
    obtain ⟨i, hi⟩ := hA g
    fin_cases i
    · exact absurd hi h0
    · exact hi

/-- **Claim 4.1 (`clm:valuebelow5`, `main.tex:265-267`)**: in Table 1, there is no complete
allocation where both agents have disutility strictly less than `5`. -/
theorem table_chore_claim_valuebelow5 {A : BundleAllocation 2 6} (hA : A.IsComplete) :
    ¬ (tableValuation.val 0 (A.bundle 0) < 5 ∧ tableValuation.val 1 (A.bundle 1) < 5) := by
  rw [table_complete_compl A hA]
  suffices h : ∀ S : Finset (Fin 6),
      ¬ (tableValuation.val 0 S < 5 ∧ tableValuation.val 1 Sᶜ < 5) from h (A.bundle 0)
  decide

/-- **Claim 4.2 (`clm:value6`, `main.tex:271-273`)**: in Table 1, if one agent gets a bundle with
disutility at most `2`, the other agent must get a bundle with disutility at least `6`. -/
theorem table_chore_claim_value6 {A : BundleAllocation 2 6} (hA : A.IsComplete) :
    (tableValuation.val 0 (A.bundle 0) ≤ 2 → 6 ≤ tableValuation.val 1 (A.bundle 1)) ∧
    (tableValuation.val 1 (A.bundle 1) ≤ 2 → 6 ≤ tableValuation.val 0 (A.bundle 0)) := by
  rw [table_complete_compl A hA]
  suffices h : ∀ S : Finset (Fin 6),
      (tableValuation.val 0 S ≤ 2 → 6 ≤ tableValuation.val 1 Sᶜ) ∧
      (tableValuation.val 1 Sᶜ ≤ 2 → 6 ≤ tableValuation.val 0 S) from h (A.bundle 0)
  decide

/-- Bundle `{p₃, q, r, r'}` (disutility `5` for either agent). -/
@[expose] def choreBundleFive : Finset (Fin 6) := {itemP3, itemQ, itemR, itemR'}

/-- Bundle `{p₁, p₂}` (disutility `4` for either agent). -/
@[expose] def choreBundleFour : Finset (Fin 6) := {itemP1, itemP2}

/-- Chore allocation giving `{p₃, q, r, r'}` (disutility `5`) to agent `1` and `{p₁, p₂}`
(disutility `4`) to agent `2`. -/
@[expose] def chorePOAlloc₁ : BundleAllocation 2 6 where
  bundle | 0 => choreBundleFive | 1 => choreBundleFour
  pairwiseDisjoint i j hij := by revert i j hij; decide

/-- Chore allocation giving `{p₁, p₂}` (disutility `4`) to agent `1` and `{p₃, q, r, r'}`
(disutility `5`) to agent `2`. -/
@[expose] def chorePOAlloc₂ : BundleAllocation 2 6 where
  bundle | 0 => choreBundleFour | 1 => choreBundleFive
  pairwiseDisjoint i j hij := by revert i j hij; decide

/-- `chorePOAlloc₁` allocates all six chores. -/
theorem isComplete_chorePOAlloc₁ : chorePOAlloc₁.IsComplete := by
  intro g; fin_cases g <;> decide

/-- `chorePOAlloc₂` allocates all six chores. -/
theorem isComplete_chorePOAlloc₂ : chorePOAlloc₂.IsComplete := by
  intro g; fin_cases g <;> decide

@[simp] theorem val_choreBundleFive_zero : tableValuation.val 0 choreBundleFive = 5 := by decide
@[simp] theorem val_choreBundleFive_one : tableValuation.val 1 choreBundleFive = 5 := by decide
@[simp] theorem val_choreBundleFour_zero : tableValuation.val 0 choreBundleFour = 4 := by decide
@[simp] theorem val_choreBundleFour_one : tableValuation.val 1 choreBundleFour = 4 := by decide

/-- **Claim 4.3 (`clm:value5`, lower bound, `main.tex:280-282`)**: in Table 1, if one agent gets a
bundle with disutility `5`, the other agent gets disutility at least `4`. -/
theorem table_chore_claim_value5_bound {A : BundleAllocation 2 6} (hA : A.IsComplete) :
    (tableValuation.val 0 (A.bundle 0) = 5 → 4 ≤ tableValuation.val 1 (A.bundle 1)) ∧
    (tableValuation.val 1 (A.bundle 1) = 5 → 4 ≤ tableValuation.val 0 (A.bundle 0)) := by
  rw [table_complete_compl A hA]
  suffices h : ∀ S : Finset (Fin 6),
      (tableValuation.val 0 S = 5 → 4 ≤ tableValuation.val 1 Sᶜ) ∧
      (tableValuation.val 1 Sᶜ = 5 → 4 ≤ tableValuation.val 0 S) from h (A.bundle 0)
  decide

/-- **Claim 4.3 (`clm:value5`, uniqueness of `(5, 4)` and `(4, 5)`, `main.tex:288-296`)**: the
disutility pairs `(5, 4)` and `(4, 5)` are attained uniquely by `chorePOAlloc₁` and
`chorePOAlloc₂`, both of which are Pareto optimal for chores. -/
theorem table_chore_claim_value5_unique_and_po :
    (∀ A : BundleAllocation 2 6, A.IsComplete →
      tableValuation.val 0 (A.bundle 0) = 5 → tableValuation.val 1 (A.bundle 1) = 4 →
      A = chorePOAlloc₁) ∧
    (∀ A : BundleAllocation 2 6, A.IsComplete →
      tableValuation.val 0 (A.bundle 0) = 4 → tableValuation.val 1 (A.bundle 1) = 5 →
      A = chorePOAlloc₂) ∧
    IsChoreParetoOptimal tableValuation chorePOAlloc₁ ∧
    IsChoreParetoOptimal tableValuation chorePOAlloc₂ := by
  have huniq1 : ∀ S : Finset (Fin 6),
      tableValuation.val 0 S = 5 → tableValuation.val 1 Sᶜ = 4 → S = choreBundleFive := by decide
  have huniq2 : ∀ S : Finset (Fin 6),
      tableValuation.val 0 S = 4 → tableValuation.val 1 Sᶜ = 5 → S = choreBundleFour := by decide
  have hcomp1 : choreBundleFiveᶜ = choreBundleFour := by decide
  have hcomp2 : choreBundleFourᶜ = choreBundleFive := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA h0 h1
    have hcomp := table_complete_compl A hA
    have hs : A.bundle 0 = choreBundleFive := huniq1 (A.bundle 0) h0 (hcomp ▸ h1)
    ext i g; fin_cases i
    · simp [chorePOAlloc₁, hs]
    · simp [chorePOAlloc₁, hcomp, hs, hcomp1]
  · intro A hA h0 h1
    have hcomp := table_complete_compl A hA
    have hs : A.bundle 0 = choreBundleFour := huniq2 (A.bundle 0) h0 (hcomp ▸ h1)
    ext i g; fin_cases i
    · simp [chorePOAlloc₂, hs]
    · simp [chorePOAlloc₂, hcomp, hs, hcomp2]
  · refine ⟨isComplete_chorePOAlloc₁, ?_⟩
    rintro ⟨B, hB, hle, i₀, hlt⟩
    have h0 : tableValuation.val 0 (B.bundle 0) ≤ 5 := by simpa [chorePOAlloc₁] using hle 0
    have h1 : tableValuation.val 1 (B.bundle 1) ≤ 4 := by simpa [chorePOAlloc₁] using hle 1
    have h5 := table_chore_claim_valuebelow5 hB
    have h4 := (table_chore_claim_value5_bound hB).1
    fin_cases i₀
    · change tableValuation.val 0 (B.bundle 0) < tableValuation.val 0 choreBundleFive at hlt
      rw [val_choreBundleFive_zero] at hlt
      omega
    · change tableValuation.val 1 (B.bundle 1) < tableValuation.val 1 choreBundleFour at hlt
      rw [val_choreBundleFour_one] at hlt
      omega
  · refine ⟨isComplete_chorePOAlloc₂, ?_⟩
    rintro ⟨B, hB, hle, i₀, hlt⟩
    have h0 : tableValuation.val 0 (B.bundle 0) ≤ 4 := by simpa [chorePOAlloc₂] using hle 0
    have h1 : tableValuation.val 1 (B.bundle 1) ≤ 5 := by simpa [chorePOAlloc₂] using hle 1
    have h5 := table_chore_claim_valuebelow5 hB
    have h4 := (table_chore_claim_value5_bound hB).2
    fin_cases i₀
    · change tableValuation.val 0 (B.bundle 0) < tableValuation.val 0 choreBundleFour at hlt
      rw [val_choreBundleFour_zero] at hlt
      omega
    · change tableValuation.val 1 (B.bundle 1) < tableValuation.val 1 choreBundleFive at hlt
      rw [val_choreBundleFive_one] at hlt
      omega

private def choreAllZero : BundleAllocation 2 6 where
  bundle | 0 => Finset.univ | 1 => ∅
  pairwiseDisjoint i j hij := by revert i j hij; decide

private def choreAllOne : BundleAllocation 2 6 where
  bundle | 0 => ∅ | 1 => Finset.univ
  pairwiseDisjoint i j hij := by revert i j hij; decide

private def choreSixTwo : BundleAllocation 2 6 where
  bundle | 0 => ({itemP1} : Finset (Fin 6))ᶜ | 1 => {itemP1}
  pairwiseDisjoint i j hij := by revert i j hij; decide

private def choreTwoSix : BundleAllocation 2 6 where
  bundle | 0 => {itemP1} | 1 => ({itemP1} : Finset (Fin 6))ᶜ
  pairwiseDisjoint i j hij := by revert i j hij; decide

/-- **Theorem 2 (`thm:chores`, `main.tex:258-260`)**: the instance of Table 1 admits no
`EF1 + PO` allocation when the coverage valuations are treated as chore disutilities. -/
theorem table_no_ef1_po_chores :
    ¬ ∃ A : BundleAllocation 2 6,
      IsChoreEF1 tableValuation A ∧ IsChoreParetoOptimal tableValuation A := by
  rintro ⟨A, hEF1, hA, hnoDom⟩
  have hcomp := table_complete_compl A hA
  have hdom (B : BundleAllocation 2 6) (hB : B.IsComplete)
      (h0 : tableValuation.val 0 (B.bundle 0) ≤ tableValuation.val 0 (A.bundle 0))
      (h1 : tableValuation.val 1 (B.bundle 1) ≤ tableValuation.val 1 (A.bundle 1))
      (hlt : tableValuation.val 0 (B.bundle 0) < tableValuation.val 0 (A.bundle 0) ∨
        tableValuation.val 1 (B.bundle 1) < tableValuation.val 1 (A.bundle 1)) : False := by
    refine hnoDom ⟨B, hB, fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact h0
      · exact h1
    · rcases hlt with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  have hAll0 : choreAllZero.IsComplete := fun g ↦ ⟨0, Finset.mem_univ g⟩
  have hAll1 : choreAllOne.IsComplete := fun g ↦ ⟨1, Finset.mem_univ g⟩
  have h62 : choreSixTwo.IsComplete := by intro g; fin_cases g <;> decide
  have h26 : choreTwoSix.IsComplete := by intro g; fin_cases g <;> decide
  have hv0 := table_val_le_seven 0 (A.bundle 0)
  have hv1 := table_val_le_seven 1 (A.bundle 1)
  have hnotBoth5 := table_chore_claim_valuebelow5 hA
  have ⟨h54a, h54b⟩ := table_chore_claim_value5_bound hA
  have hne1 : ∀ (i : Fin 2) (S : Finset (Fin 6)), tableValuation.val i S ≠ 1 := by decide
  have ha_ne1 := hne1 0 (A.bundle 0)
  have hb_ne1 := hne1 1 (A.bundle 1)
  have h0_empty : ∀ (i : Fin 2) (S : Finset (Fin 6)), tableValuation.val i S = 0 → S = ∅ := by
    decide
  have hnoEF1_frontier : ∀ S : Finset (Fin 6),
      ((tableValuation.val 0 S = 7 ∧ tableValuation.val 1 Sᶜ = 0) ∨
       (tableValuation.val 0 S = 0 ∧ tableValuation.val 1 Sᶜ = 7) ∨
       (tableValuation.val 0 S = 6 ∧ tableValuation.val 1 Sᶜ = 2) ∨
       (tableValuation.val 0 S = 2 ∧ tableValuation.val 1 Sᶜ = 6) ∨
       (tableValuation.val 0 S = 5 ∧ tableValuation.val 1 Sᶜ = 4) ∨
       (tableValuation.val 0 S = 4 ∧ tableValuation.val 1 Sᶜ = 5)) →
      ¬ ((S = ∅ ∨ ∃ g ∈ S, tableValuation.val 0 (S \ {g}) ≤ tableValuation.val 0 Sᶜ) ∧
         (Sᶜ = ∅ ∨ ∃ g ∈ Sᶜ, tableValuation.val 1 (Sᶜ \ {g}) ≤ tableValuation.val 1 S)) := by
    decide
  have hvalA0 : tableValuation.val 0 (choreAllZero.bundle 0) = 7 ∧
      tableValuation.val 1 (choreAllZero.bundle 1) = 0 := by decide
  have hvalA1 : tableValuation.val 0 (choreAllOne.bundle 0) = 0 ∧
      tableValuation.val 1 (choreAllOne.bundle 1) = 7 := by decide
  have hval62 : tableValuation.val 0 (choreSixTwo.bundle 0) = 6 ∧
      tableValuation.val 1 (choreSixTwo.bundle 1) = 2 := by decide
  have hval26 : tableValuation.val 0 (choreTwoSix.bundle 0) = 2 ∧
      tableValuation.val 1 (choreTwoSix.bundle 1) = 6 := by decide
  have hval54 : tableValuation.val 0 (chorePOAlloc₁.bundle 0) = 5 ∧
      tableValuation.val 1 (chorePOAlloc₁.bundle 1) = 4 := by decide
  have hval45 : tableValuation.val 0 (chorePOAlloc₂.bundle 0) = 4 ∧
      tableValuation.val 1 (chorePOAlloc₂.bundle 1) = 5 := by decide
  have hfrontier :
      (tableValuation.val 0 (A.bundle 0) = 7 ∧ tableValuation.val 1 (A.bundle 1) = 0) ∨
      (tableValuation.val 0 (A.bundle 0) = 0 ∧ tableValuation.val 1 (A.bundle 1) = 7) ∨
      (tableValuation.val 0 (A.bundle 0) = 6 ∧ tableValuation.val 1 (A.bundle 1) = 2) ∨
      (tableValuation.val 0 (A.bundle 0) = 2 ∧ tableValuation.val 1 (A.bundle 1) = 6) ∨
      (tableValuation.val 0 (A.bundle 0) = 5 ∧ tableValuation.val 1 (A.bundle 1) = 4) ∨
      (tableValuation.val 0 (A.bundle 0) = 4 ∧ tableValuation.val 1 (A.bundle 1) = 5) := by
    by_cases h0_7 : tableValuation.val 0 (A.bundle 0) = 7
    · by_cases h1_0 : tableValuation.val 1 (A.bundle 1) = 0
      · exact Or.inl ⟨h0_7, h1_0⟩
      · exact (hdom choreAllZero hAll0 (by omega) (by omega) (Or.inr (by omega))).elim
    · by_cases h1_7 : tableValuation.val 1 (A.bundle 1) = 7
      · by_cases h0_0 : tableValuation.val 0 (A.bundle 0) = 0
        · exact Or.inr (Or.inl ⟨h0_0, h1_7⟩)
        · exact (hdom choreAllOne hAll1 (by omega) (by omega) (Or.inl (by omega))).elim
      · by_cases h0_6 : tableValuation.val 0 (A.bundle 0) = 6
        · by_cases h1_2 : tableValuation.val 1 (A.bundle 1) ≤ 2
          · have h1_eq2 : tableValuation.val 1 (A.bundle 1) = 2 := by
              by_cases h1_0 : tableValuation.val 1 (A.bundle 1) = 0
              · have he : A.bundle 1 = ∅ := h0_empty 1 _ h1_0
                have hu : A.bundle 0 = Finset.univ := by
                  rw [← compl_compl (A.bundle 0), ← hcomp, he]; simp
                have hv7 : tableValuation.val 0 (A.bundle 0) = 7 := by rw [hu]; decide
                omega
              · omega
            exact Or.inr (Or.inr (Or.inl ⟨h0_6, h1_eq2⟩))
          · exact (hdom choreSixTwo h62 (by omega) (by omega) (Or.inr (by omega))).elim
        · by_cases h1_6 : tableValuation.val 1 (A.bundle 1) = 6
          · by_cases h0_2 : tableValuation.val 0 (A.bundle 0) ≤ 2
            · have h0_eq2 : tableValuation.val 0 (A.bundle 0) = 2 := by
                by_cases h0_0 : tableValuation.val 0 (A.bundle 0) = 0
                · have he : A.bundle 0 = ∅ := h0_empty 0 _ h0_0
                  have hv7 : tableValuation.val 1 (A.bundle 1) = 7 := by rw [hcomp, he]; decide
                  omega
                · omega
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0_eq2, h1_6⟩)))
            · exact (hdom choreTwoSix h26 (by omega) (by omega) (Or.inl (by omega))).elim
          · by_cases h0_5 : tableValuation.val 0 (A.bundle 0) = 5
            · have h1_ge4 : 4 ≤ tableValuation.val 1 (A.bundle 1) := h54a h0_5
              by_cases h1_4 : tableValuation.val 1 (A.bundle 1) = 4
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0_5, h1_4⟩))))
              · exact (hdom chorePOAlloc₁ isComplete_chorePOAlloc₁ (by omega) (by omega)
                  (Or.inr (by omega))).elim
            · have h1_5 : tableValuation.val 1 (A.bundle 1) = 5 := by omega
              have h0_ge4 : 4 ≤ tableValuation.val 0 (A.bundle 0) := h54b h1_5
              by_cases h0_4 : tableValuation.val 0 (A.bundle 0) = 4
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0_4, h1_5⟩))))
              · exact (hdom chorePOAlloc₂ isComplete_chorePOAlloc₂ (by omega) (by omega)
                  (Or.inl (by omega))).elim
  rw [hcomp] at hfrontier
  have h12 := hEF1 0 1
  have h21 := hEF1 1 0
  rw [hcomp] at h12 h21
  exact hnoEF1_frontier (A.bundle 0) hfrontier ⟨h12, h21⟩

/-- **Theorem 2 over `ℝ≥0` (`NNReal`)**: viewing Table 1 as an `ℝ≥0`-valued unweighted coverage
chore disutility profile, no chore `EF1 + PO` allocation exists. -/
theorem exists_submodular_no_ef1_po_chores_nnreal :
    ∃ V : MonotoneValuation 2 6 NNReal,
      IsSubmodularProfile V ∧
      ¬ ∃ A : BundleAllocation 2 6, IsChoreEF1 V A ∧ IsChoreParetoOptimal V A := by
  refine ⟨mapStrictMono tableValuation Nat.strictMono_cast,
    isSubmodularProfile_mapStrictMono tableValuation (f := Nat.castAddMonoidHom NNReal)
      Nat.strictMono_cast tableValuation_isSubmodularProfile, ?_⟩
  rintro ⟨A, hEF1, hPO⟩
  exact table_no_ef1_po_chores ⟨A,
    (isChoreEF1_mapStrictMono_iff tableValuation Nat.strictMono_cast A).1 hEF1,
    (isChoreParetoOptimal_mapStrictMono_iff tableValuation Nat.strictMono_cast A).1 hPO⟩

end Papers.arxiv_2607_18220
