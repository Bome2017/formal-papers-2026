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

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic

/-!
# Preliminaries for Fair Division Beyond Additivity

Core definitions and foundational lemmas for `arXiv:2607.18220` (*Approximate Envy-Freeness and
Pareto Optimality Beyond Additivity*, Section 2: Preliminaries), building directly on
`CslibFrontier`'s `BundleAllocation`, `MonotoneValuation`, `IsEF1`, `IsParetoOptimal`,
`IsSubmodular`, and `weightedCoverage`.

## Main definitions

* `Papers.arxiv_2607_18220.unweightedCoverage`: unweighted set-coverage valuation
  `S ↦ (S.biUnion cover).card`.
* `Papers.arxiv_2607_18220.IsSubadditive`: subadditivity `f (S ∪ T) ≤ f S + f T`.
* `Papers.arxiv_2607_18220.IsMatroidRank`: normalized monotone submodular valuation with binary
  marginals in `{0, 1}`.
* `Papers.arxiv_2607_18220.IsSubmodularProfile`: every agent in a `MonotoneValuation` has a
  normalized (`val i ∅ = 0`) submodular valuation.
* `Papers.arxiv_2607_18220.IsChoreEF1`, `Papers.arxiv_2607_18220.IsChoreParetoOptimal`:
  `EF1` and `PO` for indivisible chores when values denote disutilities.
* `Papers.arxiv_2607_18220.MonotoneValuation.mapStrictMono`: transferring a valuation profile
  along a strictly monotone map (e.g. `ℕ → ℝ≥0` or `ℕ → ℝ`), preserving `EF1`, `PO`, chore `EF1`,
  and chore `PO`.

## Main results

* `Papers.arxiv_2607_18220.isSubadditive_of_isSubmodular`: every normalized monotone submodular
  set function is subadditive.
* `Papers.arxiv_2607_18220.isEF1_iff_empty_or_exists_erase`: equivalence of `CslibFrontier`'s
  `MonotoneValuation.IsEF1` with the paper's `X_j = ∅ ∨ ∃ g ∈ X_j, v_i(X_j \ {g}) ≤ v_i(X_i)`.
-/

public section

namespace Papers.arxiv_2607_18220

open Cslib.Algorithms.Lean.Submodular
open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Subadditivity, matroid-rank, and unweighted coverage valuations -/

/-- A set function `f : Finset α → β` is **subadditive** if `f (S ∪ T) ≤ f S + f T` for all finite
sets `S, T`. -/
@[expose] def IsSubadditive {α β : Type*} [DecidableEq α] [Add β] [LE β]
    (f : Finset α → β) : Prop :=
  ∀ S T : Finset α, f (S ∪ T) ≤ f S + f T

/-- Every monotone submodular function with `0 ≤ f ∅` is subadditive. -/
theorem isSubadditive_of_isSubmodular {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    [PartialOrder β] [IsOrderedAddMonoid β] {f : Finset α → β} (hsub : IsSubmodular f)
    (hmono : Monotone f) (h0 : 0 ≤ f ∅) : IsSubadditive f := fun S T ↦ by
  have hnonneg : 0 ≤ f (S ∩ T) := h0.trans (hmono (Finset.empty_subset _))
  calc f (S ∪ T)
      = f (S ∪ T) + 0 := (add_zero _).symm
    _ ≤ f (S ∪ T) + f (S ∩ T) := add_le_add_right hnonneg _
    _ ≤ f S + f T := hsub S T

/-- A valuation `f : Finset α → β` is a **matroid-rank valuation** if it is normalized (`f ∅ = 0`),
monotone, submodular, and every single-item marginal gain lies in `{0, 1}`. -/
@[expose] def IsMatroidRank {α β : Type*} [DecidableEq α] [AddCommMonoid β] [One β]
    [PartialOrder β] (f : Finset α → β) : Prop :=
  f ∅ = 0 ∧ Monotone f ∧ IsSubmodular f ∧
    ∀ (S : Finset α) (g : α), g ∉ S → f (insert g S) = f S ∨ f (insert g S) = f S + 1

/-- Unweighted set-coverage valuation: `unweightedCoverage cover S` counts the elements of `U`
covered by at least one item in `S`, i.e. `weightedCoverage cover (fun _ ↦ 1) S`. -/
@[expose] def unweightedCoverage {α U : Type*} [DecidableEq U] (cover : α → Finset U)
    (S : Finset α) : ℕ :=
  weightedCoverage cover (fun _ ↦ (1 : ℕ)) S

/-- Unweighted coverage equals the cardinality of the union of covered sets. -/
theorem unweightedCoverage_eq_card_biUnion {α U : Type*} [DecidableEq U] (cover : α → Finset U)
    (S : Finset α) : unweightedCoverage cover S = (S.biUnion cover).card := by
  simp [unweightedCoverage, weightedCoverage]

@[simp] theorem unweightedCoverage_empty {α U : Type*} [DecidableEq U] (cover : α → Finset U) :
    unweightedCoverage cover ∅ = 0 :=
  weightedCoverage_empty cover _

/-- Every unweighted coverage valuation is monotone. -/
theorem monotone_unweightedCoverage {α U : Type*} [DecidableEq U] (cover : α → Finset U) :
    Monotone (unweightedCoverage cover) :=
  monotone_weightedCoverage cover fun _ ↦ Nat.zero_le 1

/-- Every unweighted coverage valuation is submodular. -/
theorem isSubmodular_unweightedCoverage {α U : Type*} [DecidableEq α] [DecidableEq U]
    (cover : α → Finset U) : IsSubmodular (unweightedCoverage cover) :=
  isSubmodular_weightedCoverage cover fun _ ↦ Nat.zero_le 1

/-- A `MonotoneValuation` profile has **normalized submodular valuations** when every agent assigns
value `0` to the empty bundle and has a submodular set function. -/
@[expose] def IsSubmodularProfile {n m : ℕ} {R : Type*} [AddCommMonoid R] [Preorder R]
    (V : MonotoneValuation n m R) : Prop :=
  ∀ i : Fin n, V.val i ∅ = 0 ∧ IsSubmodular (V.val i)

/-! ### Exact equivalence of `EF1` formulations for goods -/

/-- For any monotone valuation profile, `CslibFrontier`'s `MonotoneValuation.IsEF1` agrees
identically with the definition in Section 2 of `arXiv:2607.18220`: for every pair of agents
`i, j`, either `A.bundle j = ∅`, or removing some good `g ∈ A.bundle j` eliminates `i`'s envy. -/
theorem isEF1_iff_empty_or_exists_erase {n m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation n m R) (A : BundleAllocation n m) :
    V.IsEF1 A ↔
      ∀ i j : Fin n,
        A.bundle j = ∅ ∨ ∃ g ∈ A.bundle j, V.val i (A.bundle j \ {g}) ≤ V.val i (A.bundle i) := by
  constructor
  · intro hEF1 i j
    rcases (A.bundle j).eq_empty_or_nonempty with hEmpty | ⟨g₀, hg₀⟩
    · exact Or.inl hEmpty
    · rcases hEF1 i j with hle | ⟨g, hg, hle⟩
      · exact Or.inr ⟨g₀, hg₀, (V.mono i Finset.sdiff_subset).trans hle⟩
      · exact Or.inr ⟨g, hg, hle⟩
  · intro h i j
    rcases h i j with hEmpty | ⟨g, hg, hle⟩
    · exact Or.inl (hEmpty ▸ V.mono i (Finset.empty_subset _))
    · exact Or.inr ⟨g, hg, hle⟩

/-! ### Chore `EF1` and chore `PO` (Section 2 & Section 4) -/

/-- An allocation `A` of indivisible chores is **envy-free up to one chore** (`EF1`) under
disutility profile `V` if, for every pair of agents `i, j`, either `A.bundle i = ∅` or removing
some chore `g ∈ A.bundle i` reduces `i`'s disutility to at most `V.val i (A.bundle j)`. -/
@[expose] def IsChoreEF1 {n m : ℕ} {R : Type*} [LinearOrder R] (V : MonotoneValuation n m R)
    (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n,
    A.bundle i = ∅ ∨ ∃ g ∈ A.bundle i, V.val i (A.bundle i \ {g}) ≤ V.val i (A.bundle j)

instance instDecidableIsChoreEF1 {n m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation n m R) (A : BundleAllocation n m) : Decidable (IsChoreEF1 V A) :=
  inferInstanceAs (Decidable (∀ i j : Fin n,
    A.bundle i = ∅ ∨ ∃ g ∈ A.bundle i, V.val i (A.bundle i \ {g}) ≤ V.val i (A.bundle j)))

/-- Equivalent no-envy-or-erase form of chore `EF1` for monotone disutilities. -/
theorem isChoreEF1_iff_le_or_exists_erase {n m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation n m R) (A : BundleAllocation n m) :
    IsChoreEF1 V A ↔
      ∀ i j : Fin n,
        V.val i (A.bundle i) ≤ V.val i (A.bundle j) ∨
          ∃ g ∈ A.bundle i, V.val i (A.bundle i \ {g}) ≤ V.val i (A.bundle j) := by
  constructor
  · intro h i j
    rcases h i j with hEmpty | ⟨g, hg, hle⟩
    · exact Or.inl (hEmpty ▸ V.mono i (Finset.empty_subset _))
    · exact Or.inr ⟨g, hg, hle⟩
  · intro h i j
    rcases (A.bundle i).eq_empty_or_nonempty with hEmpty | ⟨g₀, hg₀⟩
    · exact Or.inl hEmpty
    · rcases h i j with hle | ⟨g, hg, hle⟩
      · exact Or.inr ⟨g₀, hg₀, (V.mono i Finset.sdiff_subset).trans hle⟩
      · exact Or.inr ⟨g, hg, hle⟩

/-- An allocation `A` of indivisible chores is **Pareto optimal** (`PO`) under disutility profile
`V` if `A` is complete and no complete allocation `B` weakly reduces every agent's disutility while
strictly reducing at least one agent's disutility. -/
@[expose] def IsChoreParetoOptimal {n m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation n m R) (A : BundleAllocation n m) : Prop :=
  A.IsComplete ∧
    ¬ ∃ B : BundleAllocation n m,
      B.IsComplete ∧
      (∀ i : Fin n, V.val i (B.bundle i) ≤ V.val i (A.bundle i)) ∧
      ∃ i₀ : Fin n, V.val i₀ (B.bundle i₀) < V.val i₀ (A.bundle i₀)

instance instDecidableIsChoreParetoOptimal {n m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation n m R) (A : BundleAllocation n m) :
    Decidable (IsChoreParetoOptimal V A) := by
  have hiff : IsChoreParetoOptimal V A ↔
      A.IsComplete ∧
        ¬ ∃ B ∈ BundleAllocation.completeAllocationList n m,
          (∀ i : Fin n, V.val i (B.bundle i) ≤ V.val i (A.bundle i)) ∧
          ∃ i₀ : Fin n, V.val i₀ (B.bundle i₀) < V.val i₀ (A.bundle i₀) := by
    simp only [IsChoreParetoOptimal, BundleAllocation.mem_completeAllocationList_iff]
  exact decidable_of_iff' _ hiff

/-! ### Transferring valuations along strictly monotone maps (e.g. `ℕ → ℝ≥0` or `ℕ → ℝ`) -/

/-- Post-compose a monotone valuation profile with a strictly monotone map `f : R → S` (such as
`Nat.cast : ℕ → ℝ` or `Nat.cast : ℕ → NNReal`). -/
@[expose] def mapStrictMono {n m : ℕ} {R S : Type*} [LinearOrder R] [LinearOrder S]
    (V : MonotoneValuation n m R) {f : R → S} (hf : StrictMono f) : MonotoneValuation n m S where
  val i X := f (V.val i X)
  mono i _ _ hXY := hf.monotone (V.mono i hXY)

@[simp] theorem mapStrictMono_val {n m : ℕ} {R S : Type*} [LinearOrder R] [LinearOrder S]
    (V : MonotoneValuation n m R) {f : R → S} (hf : StrictMono f) (i : Fin n)
    (X : Finset (Fin m)) : (mapStrictMono V hf).val i X = f (V.val i X) := rfl

/-- Post-composing a `MonotoneValuation` with a strictly monotone map preserves `IsEF1`. -/
theorem isEF1_mapStrictMono_iff {n m : ℕ} {R S : Type*} [LinearOrder R] [LinearOrder S]
    (V : MonotoneValuation n m R) {f : R → S} (hf : StrictMono f) (A : BundleAllocation n m) :
    (mapStrictMono V hf).IsEF1 A ↔ V.IsEF1 A := by
  simp only [MonotoneValuation.IsEF1, mapStrictMono_val, hf.le_iff_le]

/-- Post-composing a `MonotoneValuation` with a strictly monotone map preserves
`IsParetoOptimal`. -/
theorem isParetoOptimal_mapStrictMono_iff {n m : ℕ} {R S : Type*} [LinearOrder R] [LinearOrder S]
    (V : MonotoneValuation n m R) {f : R → S} (hf : StrictMono f) (A : BundleAllocation n m) :
    (mapStrictMono V hf).IsParetoOptimal A ↔ V.IsParetoOptimal A := by
  simp only [MonotoneValuation.IsParetoOptimal, mapStrictMono_val, hf.le_iff_le, hf.lt_iff_lt]

/-- Post-composing a `MonotoneValuation` with a strictly monotone map preserves `IsChoreEF1`. -/
theorem isChoreEF1_mapStrictMono_iff {n m : ℕ} {R S : Type*} [LinearOrder R] [LinearOrder S]
    (V : MonotoneValuation n m R) {f : R → S} (hf : StrictMono f) (A : BundleAllocation n m) :
    IsChoreEF1 (mapStrictMono V hf) A ↔ IsChoreEF1 V A := by
  simp only [IsChoreEF1, mapStrictMono_val, hf.le_iff_le]

/-- Post-composing a `MonotoneValuation` with a strictly monotone map preserves
`IsChoreParetoOptimal`. -/
theorem isChoreParetoOptimal_mapStrictMono_iff {n m : ℕ} {R S : Type*} [LinearOrder R]
    [LinearOrder S] (V : MonotoneValuation n m R) {f : R → S} (hf : StrictMono f)
    (A : BundleAllocation n m) :
    IsChoreParetoOptimal (mapStrictMono V hf) A ↔ IsChoreParetoOptimal V A := by
  simp only [IsChoreParetoOptimal, mapStrictMono_val, hf.le_iff_le, hf.lt_iff_lt]

/-- Post-composing a submodular profile with an additive strictly monotone map (`AddMonoidHom`)
preserves `IsSubmodularProfile`. -/
theorem isSubmodularProfile_mapStrictMono {n m : ℕ} {R S : Type*}
    [AddCommMonoid R] [LinearOrder R] [AddCommMonoid S] [LinearOrder S]
    (V : MonotoneValuation n m R) {f : R →+ S} (hf : StrictMono f)
    (hsub : IsSubmodularProfile V) : IsSubmodularProfile (mapStrictMono V hf) := by
  intro i
  obtain ⟨h0, hs⟩ := hsub i
  refine ⟨by simp [h0], fun A B ↦ ?_⟩
  simp only [mapStrictMono_val, ← map_add]
  exact hf.monotone (hs A B)

end Papers.arxiv_2607_18220
