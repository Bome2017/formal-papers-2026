module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Bardyla, "Extensions of Hindman's
   theorem via finite colorings of topological groups", arXiv:2608.31088,
   https://arxiv.org/abs/2608.31088. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Cardinal.MeasureInvariants
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2608_31088.RemoteUltrafilters

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Følner Chains, Asymptotic Density Zero Ideals, and Compact Counterexamples

This module formalizes the Følner-chain and asymptotic-density theory from Section 4 (lines
715--835) of Serhii Bardyla, *Extensions of Hindman's theorem via finite colorings of topological
groups* (`arXiv:2608.31088`), under standard Lean axioms:

1. **Følner chains and Haar-measure independence**: `IsFolnerChain` / `IsAddFolnerChain`,
   monotonicity, eventual positivity and finiteness of `Measure.haar (B n)`, equivalence across
   regular Haar measures (`isFolnerChain_iff_of_isHaarMeasure`), and local / `σ`-compactness from
   compact-closure open covers
   (`locallyCompactSpace_and_sigmaCompactSpace_of_compact_closure_cover`).
2. **Asymptotic density zero ideals**: `HasAsymptoticDensityZero`, `folnerZeroIdeal` /
   `addFolnerZeroIdeal`, Haar-measure independence, and properness (`folnerZeroIdeal_isProper`).
3. **Compact-group counterexamples**: `isAddFolnerChain_univ_addCircle`,
   `empty_mem_addFolnerZeroIdeal_addCircle`, `top_notMem_addFolnerZeroIdeal_addCircle`,
   `not_exists_injective_closed_discrete_addCircle`, and
   `not_exists_open_folnerZero_monochromatic_addCircle` on `AddCircle (1 : ℝ)`, together with
   `isNearMaximal_folnerZeroIdeal_punit` on `PUnit`, demonstrating that `¬ CompactSpace G` is
   essential.
4. **Sharp non-compact theory and Euclidean positive-orthant corollary**:
   `tendsto_haar_atTop_of_isFolnerChain`, `not_isNearMaximal_folnerZeroIdeal`,
   `isLeftInvariant_folnerZeroIdeal`, `isExhaustive_folnerZeroIdeal`,
   `isIdealBase_open_folnerZeroIdeal`, `idealChi_folnerZeroIdeal`,
   `not_isJCompact_folnerZeroIdeal_of_notMem`,
   `exists_open_folnerZero_monochromatic_finiteProducts`, `euclideanBoxFolnerChain`,
   `isAddFolnerChain_euclideanBoxFolnerChain`,
   `isAddNicelyExhaustive_addFolnerZeroIdeal_euclideanBox`,
   `exists_open_folnerZero_monochromatic_finiteSums_euclideanPos`, and
   `exists_nontrivial_asymptoticDensity_witness`.

## Main declarations

- `Papers.arxiv_2608_31088.IsFolnerChain`, `Papers.arxiv_2608_31088.IsAddFolnerChain`,
  `Papers.arxiv_2608_31088.eventually_haar_pos_and_lt_top_of_isFolnerChain`,
  `Papers.arxiv_2608_31088.isFolnerChain_iff_of_isHaarMeasure`,
  `Papers.arxiv_2608_31088.locallyCompactSpace_and_sigmaCompactSpace_of_compact_closure_cover`.
- `Papers.arxiv_2608_31088.HasAsymptoticDensityZero`,
  `Papers.arxiv_2608_31088.folnerZeroIdeal`, `Papers.arxiv_2608_31088.addFolnerZeroIdeal`,
  `Papers.arxiv_2608_31088.folnerZeroIdeal_isProper`.
- `Papers.arxiv_2608_31088.isAddFolnerChain_univ_addCircle`,
  `Papers.arxiv_2608_31088.empty_mem_addFolnerZeroIdeal_addCircle`,
  `Papers.arxiv_2608_31088.top_notMem_addFolnerZeroIdeal_addCircle`,
  `Papers.arxiv_2608_31088.not_exists_injective_closed_discrete_addCircle`,
  `Papers.arxiv_2608_31088.isNearMaximal_folnerZeroIdeal_punit`.
- `Papers.arxiv_2608_31088.not_isNearMaximal_folnerZeroIdeal`,
  `Papers.arxiv_2608_31088.isIdealBase_open_folnerZeroIdeal`,
  `Papers.arxiv_2608_31088.exists_open_folnerZero_monochromatic_finiteProducts`,
  `Papers.arxiv_2608_31088.euclideanBoxFolnerChain`,
  `Papers.arxiv_2608_31088.isAddFolnerChain_euclideanBoxFolnerChain`,
  `Papers.arxiv_2608_31088.exists_open_folnerZero_monochromatic_finiteSums_euclideanPos`,
  `Papers.arxiv_2608_31088.exists_nontrivial_asymptoticDensity_witness`.

## Source correspondence

- `main__4_.tex`, Section 4 (Definition 4.8 on lines 719--729, Definition 4.9 on lines
  734--737, Lemma 4.10 on lines 739--741, Theorem 4.11 on lines 765--777, and Corollary 4.12 on
  lines 824--834).

## Formalization Notes

Line 731 asserts that every topological group admitting a Følner chain is non-compact, and
Lemma 4.10 (line 740) and Theorem 4.11 (line 766) omit `¬ CompactSpace G`. On any compact Borel
topological group, `fun _ ↦ Set.univ` satisfies all conditions of Definition 4.8
(`isFolnerChain_const_univ_of_compactSpace`): on `AddCircle (1 : ℝ)` this refutes line 731 and
Theorem 4.11 (`isAddFolnerChain_univ_addCircle`, `not_exists_injective_closed_discrete_addCircle`),
and on `PUnit` it refutes Lemma 4.10 (`isNearMaximal_folnerZeroIdeal_punit`). Adding the sharp
hypothesis `¬ CompactSpace G` restores all claims; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_31088

universe u

open Filter MeasureTheory Set Topology
open scoped Cardinal ENNReal NNReal Pointwise Topology

/-! ### 1. Følner Chains and Haar-Measure Independence -/

section FolnerChains

/-- A sequence `B : ℕ → Set G` of open subsets of a locally compact Borel topological group `G` is
a *Følner chain* if `closure (B n) ⊆ B (n + 1)`, each `closure (B n)` is compact,
`(⋃ n, B n) = Set.univ`, each boundary `closure (B n) \ B n` has Haar measure zero, and
`haar ((g • B n) \ B n) / haar (B n) → 0` for every `g : G`. -/
@[to_additive IsAddFolnerChain
  /-- A sequence `B : ℕ → Set G` of open subsets of a locally compact Borel topological additive
  group `G` is an *additive Følner chain* if `closure (B n) ⊆ B (n + 1)`, each `closure (B n)` is
  compact, `(⋃ n, B n) = Set.univ`, each boundary `closure (B n) \ B n` has additive Haar measure
  zero, and `addHaar ((g +ᵥ B n) \ B n) / addHaar (B n) → 0` for every `g : G`. -/]
def IsFolnerChain {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (B : ℕ → Set G) : Prop :=
  (∀ n, IsOpen (B n)) ∧
    (∀ n, closure (B n) ⊆ B (n + 1)) ∧
    (∀ n, IsCompact (closure (B n))) ∧
    (⋃ n, B n) = Set.univ ∧
    (∀ n, Measure.haar (closure (B n) \ B n) = 0) ∧
    ∀ g : G, Filter.Tendsto
      (fun n ↦ (Measure.haar ((g • B n) \ B n)).toReal / (Measure.haar (B n)).toReal)
      Filter.atTop (𝓝 0)

/-- Definitional unfolding of `IsFolnerChain`. -/
@[to_additive isAddFolnerChain_def /-- Definitional unfolding of `IsAddFolnerChain`. -/]
theorem isFolnerChain_def {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (B : ℕ → Set G) :
    IsFolnerChain B =
      ((∀ n, IsOpen (B n)) ∧
        (∀ n, closure (B n) ⊆ B (n + 1)) ∧
        (∀ n, IsCompact (closure (B n))) ∧
        (⋃ n, B n) = Set.univ ∧
        (∀ n, Measure.haar (closure (B n) \ B n) = 0) ∧
        ∀ g : G, Filter.Tendsto
          (fun n ↦ (Measure.haar ((g • B n) \ B n)).toReal / (Measure.haar (B n)).toReal)
          Filter.atTop (𝓝 0)) := by
  rfl

/-- Equivalence characterization of `IsFolnerChain`. -/
@[to_additive (attr := simp, grind =) isAddFolnerChain_iff
  /-- Equivalence characterization of `IsAddFolnerChain`. -/]
theorem isFolnerChain_iff {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : ℕ → Set G} :
    IsFolnerChain B ↔
      (∀ n, IsOpen (B n)) ∧
        (∀ n, closure (B n) ⊆ B (n + 1)) ∧
        (∀ n, IsCompact (closure (B n))) ∧
        (⋃ n, B n) = Set.univ ∧
        (∀ n, Measure.haar (closure (B n) \ B n) = 0) ∧
        ∀ g : G, Filter.Tendsto
          (fun n ↦ (Measure.haar ((g • B n) \ B n)).toReal / (Measure.haar (B n)).toReal)
          Filter.atTop (𝓝 0) := by
  rfl

/-- Every Følner chain is monotone (`B m ⊆ B n` for `m ≤ n`). -/
@[to_additive /-- Every additive Følner chain is monotone (`B m ⊆ B n` for `m ≤ n`). -/]
theorem IsFolnerChain.monotone {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : ℕ → Set G}
    (hB : IsFolnerChain B) : Monotone B :=
  monotone_nat_of_le_succ fun n ↦ subset_closure.trans (hB.2.1 n)

@[to_additive]
private lemma haar_closure_lt_top_of_isFolnerChain {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {B : ℕ → Set G} (hB : IsFolnerChain B) (n : ℕ) :
    Measure.haar (closure (B n)) < ⊤ :=
  (hB.2.2.1 n).measure_lt_top

@[to_additive]
private lemma haar_lt_top_of_isFolnerChain {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {B : ℕ → Set G} (hB : IsFolnerChain B) (n : ℕ) :
    Measure.haar (B n) < ⊤ :=
  (measure_mono subset_closure).trans_lt (haar_closure_lt_top_of_isFolnerChain hB n)

/-- Along any Følner chain `B`, `Measure.haar (B n)` is eventually strictly positive and finite,
so `(Measure.haar (B n)).toReal` is eventually strictly positive (guarding division by zero). -/
@[to_additive eventually_addHaar_pos_and_lt_top_of_isAddFolnerChain
  /-- Along any additive Følner chain `B`, `Measure.addHaar (B n)` is eventually strictly positive
  and finite, so `(Measure.addHaar (B n)).toReal` is eventually strictly positive. -/]
theorem eventually_haar_pos_and_lt_top_of_isFolnerChain {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {B : ℕ → Set G} (hB : IsFolnerChain B) :
    ∀ᶠ n in Filter.atTop,
      0 < Measure.haar (B n) ∧ Measure.haar (B n) < ⊤ ∧ 0 < (Measure.haar (B n)).toReal := by
  obtain ⟨n₀, hn₀⟩ := Set.iUnion_eq_univ_iff.mp hB.2.2.2.1 (1 : G)
  refine Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
  have hne : (B n).Nonempty := ⟨1, hB.monotone hn hn₀⟩
  have hpos : 0 < Measure.haar (B n) := (hB.1 n).measure_pos Measure.haar hne
  have hfin : Measure.haar (B n) < ⊤ := haar_lt_top_of_isFolnerChain hB n
  exact ⟨hpos, hfin, ENNReal.toReal_pos hpos.ne' hfin.ne⟩

/-- Haar-measure independence of `IsFolnerChain`: `IsFolnerChain B` is equivalent to the same six
conditions evaluated with respect to any regular Haar measure `μ` on `G`. -/
@[to_additive isAddFolnerChain_iff_of_isAddHaarMeasure
  /-- Additive Haar-measure independence of `IsAddFolnerChain`: `IsAddFolnerChain B` is equivalent
  to the same six conditions evaluated with respect to any regular additive Haar measure `μ` on
  `G`. -/]
theorem isFolnerChain_iff_of_isHaarMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] {B : ℕ → Set G} :
    IsFolnerChain B ↔
      (∀ n, IsOpen (B n)) ∧
        (∀ n, closure (B n) ⊆ B (n + 1)) ∧
        (∀ n, IsCompact (closure (B n))) ∧
        (⋃ n, B n) = Set.univ ∧
        (∀ n, μ (closure (B n) \ B n) = 0) ∧
        ∀ g : G, Filter.Tendsto
          (fun n ↦ (μ ((g • B n) \ B n)).toReal / (μ (B n)).toReal)
          Filter.atTop (𝓝 0) := by
  have hμ : μ = Measure.haarScalarFactor μ Measure.haar • (Measure.haar : Measure G) :=
    Measure.isMulLeftInvariant_eq_smul_of_regular μ Measure.haar
  let c : ℝ≥0 := Measure.haarScalarFactor μ Measure.haar
  have hc_pos : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure μ Measure.haar
  have hc_enn : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc_pos.ne'
  have hc_real : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc_pos.ne'
  have happly : ∀ S : Set G, μ S = (c : ℝ≥0∞) * Measure.haar S := fun S ↦ by
    rw [hμ]
    rfl
  have hratio : ∀ (S T : Set G),
      (μ S).toReal / (μ T).toReal = (Measure.haar S).toReal / (Measure.haar T).toReal := by
    intro S T
    rw [happly S, happly T, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
    exact mul_div_mul_left _ _ hc_real
  rw [isFolnerChain_iff]
  refine and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl ?_
  refine and_congr ?_ ?_
  · refine forall_congr' fun n ↦ ?_
    rw [happly, mul_eq_zero]
    simp [hc_enn]
  · refine forall_congr' fun g ↦ ?_
    simp_rw [hratio]

/-- Any topological group covered by a countable family of open sets with compact closures is
locally compact and `σ`-compact. -/
@[to_additive locallyCompactSpace_and_sigmaCompactSpace_of_compact_closure_cover_add
  /-- Any topological additive group covered by a countable family of open sets with compact
  closures is locally compact and `σ`-compact. -/]
theorem locallyCompactSpace_and_sigmaCompactSpace_of_compact_closure_cover {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {B : ℕ → Set G} (hopen : ∀ n, IsOpen (B n))
    (hcompact : ∀ n, IsCompact (closure (B n))) (hcov : (⋃ n, B n) = Set.univ) :
    LocallyCompactSpace G ∧ SigmaCompactSpace G := by
  obtain ⟨n₀, hn₀⟩ := Set.iUnion_eq_univ_iff.mp hcov (1 : G)
  have hlcs : LocallyCompactSpace G :=
    (hcompact n₀).locallyCompactSpace_of_mem_nhds_of_group
      (Filter.mem_of_superset ((hopen n₀).mem_nhds hn₀) subset_closure)
  have hsigma : SigmaCompactSpace G :=
    ⟨⟨fun n ↦ closure (B n), hcompact, by
      rw [← Set.univ_subset_iff, ← hcov]
      exact Set.iUnion_mono fun _ ↦ subset_closure⟩⟩
  exact ⟨hlcs, hsigma⟩

end FolnerChains

/-! ### 2. Asymptotic Density Zero Ideal -/

section AsymptoticDensityZeroIdeal

/-- A subset `A ⊆ G` has *asymptotic density zero* with respect to `B : ℕ → Set G` if there exists
a Borel superset `A' ⊇ A` such that `haar (A' ∩ B n) / haar (B n) → 0` as `n → ∞`. -/
@[to_additive HasAddAsymptoticDensityZero
  /-- A subset `A ⊆ G` has *additive asymptotic density zero* with respect to `B : ℕ → Set G` if
  there exists a Borel superset `A' ⊇ A` such that `addHaar (A' ∩ B n) / addHaar (B n) → 0` as
  `n → ∞`. -/]
def HasAsymptoticDensityZero {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (B : ℕ → Set G) (A : Set G) :
    Prop :=
  ∃ A' : Set G, MeasurableSet A' ∧ A ⊆ A' ∧
    Filter.Tendsto
      (fun n ↦ (Measure.haar (A' ∩ B n)).toReal / (Measure.haar (B n)).toReal)
      Filter.atTop (𝓝 0)

/-- Definitional unfolding of `HasAsymptoticDensityZero`. -/
@[to_additive hasAddAsymptoticDensityZero_def
  /-- Definitional unfolding of `HasAddAsymptoticDensityZero`. -/]
theorem hasAsymptoticDensityZero_def {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (B : ℕ → Set G) (A : Set G) :
    HasAsymptoticDensityZero B A =
      (∃ A' : Set G, MeasurableSet A' ∧ A ⊆ A' ∧
        Filter.Tendsto
          (fun n ↦ (Measure.haar (A' ∩ B n)).toReal / (Measure.haar (B n)).toReal)
          Filter.atTop (𝓝 0)) := by
  rfl

/-- Equivalence characterization of `HasAsymptoticDensityZero`. -/
@[to_additive (attr := simp, grind =) hasAddAsymptoticDensityZero_iff
  /-- Equivalence characterization of `HasAddAsymptoticDensityZero`. -/]
theorem hasAsymptoticDensityZero_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {B : ℕ → Set G} {A : Set G} :
    HasAsymptoticDensityZero B A ↔
      ∃ A' : Set G, MeasurableSet A' ∧ A ⊆ A' ∧
        Filter.Tendsto
          (fun n ↦ (Measure.haar (A' ∩ B n)).toReal / (Measure.haar (B n)).toReal)
          Filter.atTop (𝓝 0) := by
  rfl

/-- Haar-measure independence of `HasAsymptoticDensityZero` for any regular Haar measure `μ` on
`G`. -/
@[to_additive hasAddAsymptoticDensityZero_iff_of_isAddHaarMeasure
  /-- Additive Haar-measure independence of `HasAddAsymptoticDensityZero` for any regular additive
  Haar measure `μ` on `G`. -/]
theorem hasAsymptoticDensityZero_iff_of_isHaarMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] {B : ℕ → Set G} {A : Set G} :
    HasAsymptoticDensityZero B A ↔
      ∃ A' : Set G, MeasurableSet A' ∧ A ⊆ A' ∧
        Filter.Tendsto
          (fun n ↦ (μ (A' ∩ B n)).toReal / (μ (B n)).toReal)
          Filter.atTop (𝓝 0) := by
  have hμ : μ = Measure.haarScalarFactor μ Measure.haar • (Measure.haar : Measure G) :=
    Measure.isMulLeftInvariant_eq_smul_of_regular μ Measure.haar
  let c : ℝ≥0 := Measure.haarScalarFactor μ Measure.haar
  have hc_pos : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure μ Measure.haar
  have hc_real : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc_pos.ne'
  have hratio : ∀ (S T : Set G),
      (μ S).toReal / (μ T).toReal = (Measure.haar S).toReal / (Measure.haar T).toReal := by
    intro S T
    have hS : μ S = (c : ℝ≥0∞) * Measure.haar S := by rw [hμ]; rfl
    have hT : μ T = (c : ℝ≥0∞) * Measure.haar T := by rw [hμ]; rfl
    rw [hS, hT, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
    exact mul_div_mul_left _ _ hc_real
  rw [hasAsymptoticDensityZero_iff]
  refine exists_congr fun A' ↦ and_congr Iff.rfl <| and_congr Iff.rfl ?_
  simp_rw [hratio]

/-- The set ideal `\mathcal{Z}_\Delta(G)` of subsets of `G` having asymptotic density zero with
respect to `B : ℕ → Set G`. -/
@[to_additive addFolnerZeroIdeal
  /-- The set ideal `\mathcal{Z}_\Delta(G)` of subsets of `G` having additive asymptotic density
  zero with respect to `B : ℕ → Set G`. -/]
def folnerZeroIdeal {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (B : ℕ → Set G) :
    Order.Ideal (Set G) where
  carrier := {A : Set G | HasAsymptoticDensityZero B A}
  nonempty' := ⟨∅, ∅, MeasurableSet.empty, Subset.rfl, by simp⟩
  lower' A₁ A₂ hsub := fun ⟨A', hmeas, hA₂, hlim⟩ ↦ ⟨A', hmeas, hsub.trans hA₂, hlim⟩
  directed' A₁ h₁ A₂ h₂ := by
    rcases h₁ with ⟨A₁', hm₁, hs₁, hl₁⟩
    rcases h₂ with ⟨A₂', hm₂, hs₂, hl₂⟩
    refine ⟨A₁ ∪ A₂, ⟨A₁' ∪ A₂', hm₁.union hm₂, Set.union_subset_union hs₁ hs₂, ?_⟩,
      Set.subset_union_left, Set.subset_union_right⟩
    have hnonneg : ∀ n,
        0 ≤ (Measure.haar ((A₁' ∪ A₂') ∩ B n)).toReal / (Measure.haar (B n)).toReal :=
      fun _ ↦ by positivity
    have hupper : ∀ n,
        (Measure.haar ((A₁' ∪ A₂') ∩ B n)).toReal / (Measure.haar (B n)).toReal ≤
          (Measure.haar (A₁' ∩ B n)).toReal / (Measure.haar (B n)).toReal +
            (Measure.haar (A₂' ∩ B n)).toReal / (Measure.haar (B n)).toReal := by
      intro n
      by_cases h0 : (Measure.haar (B n)).toReal = 0
      · simp [h0]
      · have hfin : Measure.haar (B n) ≠ ⊤ := fun ht ↦ h0 (by simp [ht])
        have hf₁ : Measure.haar (A₁' ∩ B n) ≠ ⊤ :=
          ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_right)
        have hf₂ : Measure.haar (A₂' ∩ B n) ≠ ⊤ :=
          ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_right)
        have hle_enn :
            Measure.haar ((A₁' ∪ A₂') ∩ B n) ≤
              Measure.haar (A₁' ∩ B n) + Measure.haar (A₂' ∩ B n) := by
          rw [Set.union_inter_distrib_right]
          exact measure_union_le _ _
        have hle_real :
            (Measure.haar ((A₁' ∪ A₂') ∩ B n)).toReal ≤
              (Measure.haar (A₁' ∩ B n)).toReal + (Measure.haar (A₂' ∩ B n)).toReal := by
          calc
            (Measure.haar ((A₁' ∪ A₂') ∩ B n)).toReal ≤
                (Measure.haar (A₁' ∩ B n) + Measure.haar (A₂' ∩ B n)).toReal :=
              ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf₁, hf₂⟩) hle_enn
            _ = (Measure.haar (A₁' ∩ B n)).toReal + (Measure.haar (A₂' ∩ B n)).toReal :=
              ENNReal.toReal_add hf₁ hf₂
        rw [← add_div]
        exact div_le_div_of_nonneg_right hle_real ENNReal.toReal_nonneg
    have hsum :
        Filter.Tendsto
          (fun n ↦ (Measure.haar (A₁' ∩ B n)).toReal / (Measure.haar (B n)).toReal +
            (Measure.haar (A₂' ∩ B n)).toReal / (Measure.haar (B n)).toReal)
          Filter.atTop (𝓝 0) := by
      simpa using hl₁.add hl₂
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum hnonneg hupper

/-- Definitional carrier formula for `folnerZeroIdeal`. -/
@[to_additive addFolnerZeroIdeal_def /-- Definitional carrier formula for `addFolnerZeroIdeal`. -/]
theorem folnerZeroIdeal_def {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (B : ℕ → Set G) :
    (folnerZeroIdeal B : Set (Set G)) = {A : Set G | HasAsymptoticDensityZero B A} := by
  rfl

/-- Membership characterization for `folnerZeroIdeal`. -/
@[to_additive (attr := simp, grind =) mem_addFolnerZeroIdeal_iff
  /-- Membership characterization for `addFolnerZeroIdeal`. -/]
theorem mem_folnerZeroIdeal_iff {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : ℕ → Set G} {A : Set G} :
    A ∈ folnerZeroIdeal B ↔ HasAsymptoticDensityZero B A := by
  rfl

/-- Whenever `B` is a Følner chain, `folnerZeroIdeal B` is a proper ideal (`Set.univ ∉ J`). -/
@[to_additive addFolnerZeroIdeal_isProper
  /-- Whenever `B` is an additive Følner chain, `addFolnerZeroIdeal B` is a proper ideal. -/]
theorem folnerZeroIdeal_isProper {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : ℕ → Set G}
    (hB : IsFolnerChain B) : (folnerZeroIdeal B).IsProper := by
  rw [Order.Ideal.isProper_iff_top_notMem]
  change Set.univ ∉ folnerZeroIdeal B
  rw [mem_folnerZeroIdeal_iff, hasAsymptoticDensityZero_iff]
  rintro ⟨A', _, hA', hlim⟩
  have hA'_univ : A' = Set.univ := Set.univ_subset_iff.mp hA'
  subst hA'_univ
  have hev : (fun _ : ℕ ↦ (1 : ℝ)) =ᶠ[Filter.atTop]
      fun n ↦ (Measure.haar (Set.univ ∩ B n)).toReal / (Measure.haar (B n)).toReal := by
    filter_upwards [eventually_haar_pos_and_lt_top_of_isFolnerChain hB] with n hn
    rw [Set.univ_inter, div_self hn.2.2.ne']
  have h10 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (𝓝 0) :=
    hlim.congr' hev.symm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h10)

end AsymptoticDensityZeroIdeal

/-! ### 3. Compact-Group Counterexamples to Unguarded Følner Statements -/

section CompactCounterexamples

/-- On any compact Borel topological group `G`, the constant sequence `fun _ ↦ Set.univ` satisfies
all six conditions of `IsFolnerChain` (showing that a group admitting a Følner chain need not be
non-compact). -/
@[to_additive isAddFolnerChain_const_univ_of_compactSpace
  /-- On any compact Borel topological additive group `G`, the constant sequence `fun _ ↦ Set.univ`
  satisfies all six conditions of `IsAddFolnerChain`. -/]
theorem isFolnerChain_const_univ_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    IsFolnerChain (fun _ : ℕ ↦ (Set.univ : Set G)) := by
  refine ⟨fun _ ↦ isOpen_univ, fun _ ↦ Set.subset_univ _, ?_, Set.iUnion_const _, ?_, ?_⟩
  · intro _
    rw [closure_univ]
    exact isCompact_univ
  · intro _
    simp
  · intro _
    simp

/-- Counterexample on the compact connected circle group `AddCircle (1 : ℝ)`: the constant sequence
`fun _ ↦ Set.univ` is an additive Følner chain, refuting the unguarded claim that every group with
a Følner chain is non-compact. -/
theorem isAddFolnerChain_univ_addCircle :
    IsAddFolnerChain (fun _ : ℕ ↦ (Set.univ : Set (AddCircle (1 : ℝ)))) :=
  isAddFolnerChain_const_univ_of_compactSpace

/-- The empty set belongs to `addFolnerZeroIdeal (fun _ ↦ Set.univ)` on `AddCircle (1 : ℝ)`. -/
theorem empty_mem_addFolnerZeroIdeal_addCircle :
    (∅ : Set (AddCircle (1 : ℝ))) ∈
      addFolnerZeroIdeal (fun _ : ℕ ↦ (Set.univ : Set (AddCircle (1 : ℝ)))) :=
  Order.Ideal.bot_mem _

/-- The ambient group `AddCircle (1 : ℝ)` (`⊤ = Set.univ`) does not belong to
`addFolnerZeroIdeal (fun _ ↦ Set.univ)`. -/
theorem top_notMem_addFolnerZeroIdeal_addCircle :
    (Set.univ : Set (AddCircle (1 : ℝ))) ∉
      addFolnerZeroIdeal (fun _ : ℕ ↦ (Set.univ : Set (AddCircle (1 : ℝ)))) :=
  Order.Ideal.isProper_iff_top_notMem.mp
    (addFolnerZeroIdeal_isProper isAddFolnerChain_univ_addCircle)

/-- On the compact circle group `AddCircle (1 : ℝ)`, there is no injective sequence `a : ℕ → _`
whose range is both closed and discrete (refuting the unguarded compact case of the asymptotic
density partition theorem). -/
theorem not_exists_injective_closed_discrete_addCircle :
    ¬ ∃ a : ℕ → AddCircle (1 : ℝ),
      Function.Injective a ∧ IsClosed (Set.range a) ∧ IsDiscrete (Set.range a) := by
  rintro ⟨a, hinj, hcl, hdisc⟩
  exact (Set.infinite_range_of_injective hinj) (hcl.isCompact.finite hdisc)

/-- On the compact 1-element group `PUnit`, `fun _ ↦ Set.univ` is a Følner chain. -/
theorem isFolnerChain_univ_punit :
    IsFolnerChain (fun _ : ℕ ↦ (Set.univ : Set PUnit)) :=
  isFolnerChain_const_univ_of_compactSpace

/-- Counterexample on the compact 1-element `T₁` topological group `PUnit`: the asymptotic density
zero ideal for the Følner chain `fun _ ↦ Set.univ` *is* near-maximal, showing that `¬ CompactSpace`
is necessary for non-near-maximality. -/
theorem isNearMaximal_folnerZeroIdeal_punit :
    IsNearMaximal (folnerZeroIdeal (fun _ : ℕ ↦ (Set.univ : Set PUnit))) := by
  rw [isNearMaximal_iff]
  refine ⟨pure PUnit.unit, fun U hU ↦ ?_⟩
  have hU_univ : U = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    cases x
    exact Ultrafilter.mem_pure.mp hU
  rw [hU_univ, closure_univ, Set.compl_univ]
  exact Order.Ideal.bot_mem _

/-- Complete refutation of the unguarded compact case of the asymptotic-density partition theorem
on the connected compact `T₁` topological group `AddCircle (1 : ℝ)` with `Δ = fun _ ↦ Set.univ`,
`C = ∅`, and `S = ⊤`: every putative family `𝒜` of closed discrete injective sequences must be
empty, forcing `(⋃ a ∈ 𝒜, finiteSums a) = ∅ ∈ addFolnerZeroIdeal Δ`. -/
theorem not_exists_open_folnerZero_monochromatic_addCircle :
    ¬ ∃ P : Set (AddCircle (1 : ℝ)),
      IsOpen P ∧
      (∅ : Set (AddCircle (1 : ℝ))) ⊆ P ∧
      P ∉ addFolnerZeroIdeal (fun _ : ℕ ↦ (Set.univ : Set (AddCircle (1 : ℝ)))) ∧
      ∀ {α : Type*} [Finite α],
        (↑(((⊤ : AddSubsemigroup (AddCircle (1 : ℝ))) : Set (AddCircle (1 : ℝ))) \ P) → α) →
        ∃ 𝒜 : Set (ℕ → AddCircle (1 : ℝ)),
          (∀ a ∈ 𝒜, Function.Injective a ∧ IsClosed (Set.range a) ∧ IsDiscrete (Set.range a)) ∧
          (⋃ a ∈ 𝒜, finiteSums a) ∉
            addFolnerZeroIdeal (fun _ : ℕ ↦ (Set.univ : Set (AddCircle (1 : ℝ)))) := by
  rintro ⟨P, _, _, _, hcol⟩
  obtain ⟨𝒜, h𝒜_seq, h𝒜_notMem⟩ := hcol (α := PUnit) (fun _ ↦ PUnit.unit)
  have h𝒜_empty : 𝒜 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦
    not_exists_injective_closed_discrete_addCircle ⟨a, h𝒜_seq a ha⟩
  subst h𝒜_empty
  rw [Set.biUnion_empty] at h𝒜_notMem
  exact h𝒜_notMem empty_mem_addFolnerZeroIdeal_addCircle

end CompactCounterexamples

/-! ### 4. Non-Near-Maximality of `\mathcal{Z}_\Delta(G)` on Non-Compact Groups -/

section NonNearMaximal

/-- On a non-compact locally compact Borel topological group `G` with a Følner chain `B`, the
ambient group has infinite Haar measure (`Measure.haar Set.univ = ⊤`) and
`(Measure.haar (B n)).toReal → ∞` as `n → ∞`. -/
@[to_additive tendsto_addHaar_atTop_of_isAddFolnerChain
  /-- On a non-compact locally compact Borel topological additive group `G` with an additive
  Følner chain `B`, `Measure.addHaar Set.univ = ⊤` and `(Measure.addHaar (B n)).toReal → ∞` as
  `n → ∞`. -/]
theorem tendsto_haar_atTop_of_isFolnerChain {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hnc : ¬ CompactSpace G) {B : ℕ → Set G} (hB : IsFolnerChain B) :
    Measure.haar (Set.univ : Set G) = ⊤ ∧
      Filter.Tendsto (fun n ↦ (Measure.haar (B n)).toReal) Filter.atTop Filter.atTop := by
  have : NoncompactSpace G := not_compactSpace_iff.mp hnc
  have huniv : Measure.haar (Set.univ : Set G) = ⊤ :=
    measure_univ_of_isMulLeftInvariant Measure.haar
  refine ⟨huniv, Filter.tendsto_atTop.mpr fun M ↦ ?_⟩
  have hlim_enn : Filter.Tendsto (fun n ↦ Measure.haar (B n)) Filter.atTop (𝓝 ⊤) := by
    have h := MeasureTheory.tendsto_measure_iUnion_atTop hB.monotone (μ := Measure.haar)
    rwa [hB.2.2.2.1, huniv] at h
  by_cases hM : M ≤ 0
  · exact Filter.Eventually.of_forall fun n ↦ hM.trans ENNReal.toReal_nonneg
  · push Not at hM
    have hev := hlim_enn.eventually (Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := M)))
    filter_upwards [hev] with n hn
    have hle := ENNReal.toReal_mono (haar_lt_top_of_isFolnerChain hB n).ne hn.le
    rwa [ENNReal.toReal_ofReal hM.le] at hle

/-- For any Følner chain `B` in a non-compact locally compact Borel topological group `G`, the
asymptotic density zero ideal `folnerZeroIdeal B` is not near-maximal. -/
@[to_additive not_isNearMaximal_addFolnerZeroIdeal
  /-- For any additive Følner chain `B` in a non-compact locally compact Borel topological additive
  group `G`, `addFolnerZeroIdeal B` is not near-maximal. -/]
theorem not_isNearMaximal_folnerZeroIdeal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hnc : ¬ CompactSpace G) {B : ℕ → Set G} (hB : IsFolnerChain B) :
    ¬ IsNearMaximal (folnerZeroIdeal B) := by
  classical
  let μ : Measure G := Measure.haar
  have htop : Filter.Tendsto (fun m ↦ (μ (B m)).toReal) Filter.atTop Filter.atTop :=
    (tendsto_haar_atTop_of_isFolnerChain hnc hB).2
  have hn0_ex : ∃ m : ℕ, 1 ≤ (μ (B m)).toReal :=
    (Filter.tendsto_atTop.mp htop 1).exists
  have hstep_ex : ∀ (m k : ℕ),
      ∃ j : ℕ, m < j ∧
        max 1 ((μ (closure (B m))).toReal * (2 : ℝ) ^ (k + 1) + 1) ≤ (μ (B j)).toReal :=
    fun m k ↦
      ((Filter.eventually_gt_atTop m).and
        (Filter.tendsto_atTop.mp htop
          (max 1 ((μ (closure (B m))).toReal * (2 : ℝ) ^ (k + 1) + 1)))).exists
  let n : ℕ → ℕ := Nat.rec hn0_ex.choose (fun k prev ↦ (hstep_ex prev k).choose)
  have hn_strict : StrictMono n := strictMono_nat_of_lt_succ fun k ↦
    (hstep_ex (n k) k).choose_spec.1
  have hn_one_le : ∀ k, 1 ≤ (μ (B (n k))).toReal := by
    intro k
    cases k with
    | zero => exact hn0_ex.choose_spec
    | succ k => exact (le_max_left _ _).trans (hstep_ex (n k) k).choose_spec.2
  have hn_pos : ∀ k, 0 < (μ (B (n k))).toReal := fun k ↦ zero_lt_one.trans_le (hn_one_le k)
  have hn_ratio : ∀ k,
      (μ (closure (B (n k)))).toReal / (μ (B (n (k + 1)))).toReal < (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    have hbound :
        (μ (closure (B (n k)))).toReal * (2 : ℝ) ^ (k + 1) + 1 ≤
          (μ (B (n (k + 1)))).toReal :=
      (le_max_right _ _).trans (hstep_ex (n k) k).choose_spec.2
    have hd : 0 < (μ (B (n (k + 1)))).toReal := hn_pos (k + 1)
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    rw [div_lt_iff₀ hd, one_div, inv_pow, inv_mul_eq_div, lt_div_iff₀ h2]
    linarith
  have hnot_mem : ∀ (S : Set G) (r : ℕ → ℕ), StrictMono r →
      (∀ k, B (n (r k + 1)) \ closure (B (n (r k))) ⊆ S) → S ∉ folnerZeroIdeal B := by
    intro S r hr hsub hS
    rw [mem_folnerZeroIdeal_iff, hasAsymptoticDensityZero_iff] at hS
    obtain ⟨A', _, hSA', hlim⟩ := hS
    have hsubseq_mono : StrictMono (fun k ↦ n (r k + 1)) :=
      fun a b hab ↦ hn_strict (Nat.add_lt_add_right (hr hab) 1)
    have hlim_sub : Filter.Tendsto
        (fun k ↦ (μ (A' ∩ B (n (r k + 1)))).toReal / (μ (B (n (r k + 1)))).toReal)
        Filter.atTop (𝓝 0) :=
      hlim.comp hsubseq_mono.tendsto_atTop
    have hgt_half : ∀ k,
        (1 / 2 : ℝ) < (μ (A' ∩ B (n (r k + 1)))).toReal / (μ (B (n (r k + 1)))).toReal := by
      intro k
      let i := n (r k)
      let j := n (r k + 1)
      have hcov_j : B j ⊆ (A' ∩ B j) ∪ closure (B i) := fun x hx ↦ by
        by_cases hxi : x ∈ closure (B i)
        · exact Or.inr hxi
        · exact Or.inl ⟨hSA' (hsub k ⟨hx, hxi⟩), hx⟩
      have hle_enn : μ (B j) ≤ μ (A' ∩ B j) + μ (closure (B i)) :=
        (measure_mono hcov_j).trans (measure_union_le _ _)
      have hfin_A : μ (A' ∩ B j) ≠ ⊤ :=
        ne_top_of_le_ne_top (haar_lt_top_of_isFolnerChain hB j).ne
          (measure_mono Set.inter_subset_right)
      have hfin_cl : μ (closure (B i)) ≠ ⊤ := (haar_closure_lt_top_of_isFolnerChain hB i).ne
      have hle_real : (μ (B j)).toReal ≤ (μ (A' ∩ B j)).toReal + (μ (closure (B i))).toReal := by
        calc
          (μ (B j)).toReal ≤ (μ (A' ∩ B j) + μ (closure (B i))).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_A, hfin_cl⟩) hle_enn
          _ = (μ (A' ∩ B j)).toReal + (μ (closure (B i))).toReal :=
            ENNReal.toReal_add hfin_A hfin_cl
      have hd : 0 < (μ (B j)).toReal := hn_pos (r k + 1)
      have h1 : 1 ≤ (μ (A' ∩ B j)).toReal / (μ (B j)).toReal +
          (μ (closure (B i))).toReal / (μ (B j)).toReal := by
        rw [← add_div, one_le_div hd]
        exact hle_real
      have hrat_lt : (μ (closure (B i))).toReal / (μ (B j)).toReal < 1 / 2 := by
        have hpow_le : (1 / 2 : ℝ) ^ (r k + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos _)
        exact (hn_ratio (r k)).trans_le (by simpa using hpow_le)
      linarith
    obtain ⟨k, hk⟩ := (hlim_sub.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    exact lt_irrefl (1 / 2 : ℝ) ((hgt_half k).trans hk)
  let W : Set G := ⋃ k : ℕ, (B (n (4 * k + 1)) \ closure (B (n (4 * k))))
  let W' : Set G := ⋃ j : ℕ, (B (n (4 * j + 3)) \ closure (B (n (4 * j + 2))))
  have hW_open : IsOpen W := isOpen_iUnion fun k ↦ (hB.1 _).sdiff isClosed_closure
  have hdisj : Disjoint (closure W) W' := by
    refine Set.disjoint_right.mpr fun y hyW' hycl ↦ ?_
    rcases Set.mem_iUnion.mp hyW' with ⟨j, hyj⟩
    let O : Set G := B (n (4 * j + 3)) \ closure (B (n (4 * j + 2)))
    have hO_open : IsOpen O := (hB.1 _).sdiff isClosed_closure
    obtain ⟨z, hzO, hzW⟩ := mem_closure_iff.mp hycl O hO_open hyj
    rcases Set.mem_iUnion.mp hzW with ⟨k, hzk⟩
    by_cases hkj : k ≤ j
    · have hidx : n (4 * k + 1) ≤ n (4 * j + 2) :=
        hn_strict.monotone (show 4 * k + 1 ≤ 4 * j + 2 by omega)
      exact hzO.2 (subset_closure (hB.monotone hidx hzk.1))
    · have hidx : n (4 * j + 3) ≤ n (4 * k) :=
        hn_strict.monotone (show 4 * j + 3 ≤ 4 * k by omega)
      exact hzk.2 (subset_closure (hB.monotone hidx hzO.1))
  rw [isNearMaximal_iff]
  rintro ⟨u, hu⟩
  rcases u.mem_or_compl_mem W with hWu | hWcu
  · have hW'_mem : W' ∈ folnerZeroIdeal B :=
      (folnerZeroIdeal B).lower hdisj.subset_compl_left (hu W hWu)
    exact hnot_mem W' (fun k ↦ 4 * k + 2)
      (fun a b (hab : a < b) ↦ show 4 * a + 2 < 4 * b + 2 by omega)
      (fun k ↦ Set.subset_iUnion (fun j ↦ B (n (4 * j + 3)) \ closure (B (n (4 * j + 2)))) k)
      hW'_mem
  · have hcl_eq : (closure (Wᶜ))ᶜ = W := by
      rw [hW_open.isClosed_compl.closure_eq, compl_compl]
    have hW_mem : W ∈ folnerZeroIdeal B := hcl_eq ▸ hu Wᶜ hWcu
    exact hnot_mem W (fun k ↦ 4 * k)
      (fun a b (hab : a < b) ↦ show 4 * a < 4 * b by omega)
      (fun k ↦ Set.subset_iUnion (fun j ↦ B (n (4 * j + 1)) \ closure (B (n (4 * j)))) k)
      hW_mem

end NonNearMaximal

/-! ### 5. Ideal Properties and Repaired Theorem 4.11 -/

section FolnerPartitionTheorem

/-- For any Følner chain `B` on `G`, `folnerZeroIdeal B` is left-invariant. -/
@[to_additive isAddLeftInvariant_addFolnerZeroIdeal
  /-- For any additive Følner chain `B` on `G`, `addFolnerZeroIdeal B` is additively
  left-invariant. -/]
theorem isLeftInvariant_folnerZeroIdeal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {B : ℕ → Set G} (hB : IsFolnerChain B) : IsLeftInvariant (folnerZeroIdeal B) := by
  rw [isLeftInvariant_iff]
  intro A hA g
  rw [mem_folnerZeroIdeal_iff, hasAsymptoticDensityZero_iff] at hA ⊢
  obtain ⟨A', hA'_meas, hAA', hA'_lim⟩ := hA
  refine ⟨(g * ·) '' A', ?_, Set.image_mono hAA', ?_⟩
  · have himg : (g * ·) '' A' = (fun y ↦ g⁻¹ * y) ⁻¹' A' := by
      ext y
      simp
    rw [himg]
    exact hA'_meas.preimage (continuous_const_mul g⁻¹).measurable
  · have hnonneg : ∀ n,
        0 ≤ (Measure.haar (((g * ·) '' A') ∩ B n)).toReal / (Measure.haar (B n)).toReal :=
      fun _ ↦ by positivity
    have hupper : ∀ n,
        (Measure.haar (((g * ·) '' A') ∩ B n)).toReal / (Measure.haar (B n)).toReal ≤
          (Measure.haar (A' ∩ B n)).toReal / (Measure.haar (B n)).toReal +
            (Measure.haar ((g⁻¹ • B n) \ B n)).toReal / (Measure.haar (B n)).toReal := by
      intro n
      have hshift_eq :
          Measure.haar (((g * ·) '' A') ∩ B n) = Measure.haar (A' ∩ (g⁻¹ • B n)) := by
        have hset : (fun y ↦ g * y) ⁻¹' (((g * ·) '' A') ∩ B n) = A' ∩ (g⁻¹ • B n) := by
          ext y
          simp [Set.mem_smul_set_iff_inv_smul_mem]
        rw [← hset, measure_preimage_mul]
      have hsub : A' ∩ (g⁻¹ • B n) ⊆ (A' ∩ B n) ∪ ((g⁻¹ • B n) \ B n) := fun x hx ↦ by
        by_cases hxB : x ∈ B n
        · exact Or.inl ⟨hx.1, hxB⟩
        · exact Or.inr ⟨hx.2, hxB⟩
      have hle_enn :
          Measure.haar (((g * ·) '' A') ∩ B n) ≤
            Measure.haar (A' ∩ B n) + Measure.haar ((g⁻¹ • B n) \ B n) := by
        rw [hshift_eq]
        exact (measure_mono hsub).trans (measure_union_le _ _)
      have hfin_B : Measure.haar (B n) ≠ ⊤ := (haar_lt_top_of_isFolnerChain hB n).ne
      have hfin₁ : Measure.haar (A' ∩ B n) ≠ ⊤ :=
        ne_top_of_le_ne_top hfin_B (measure_mono Set.inter_subset_right)
      have hfin₂ : Measure.haar ((g⁻¹ • B n) \ B n) ≠ ⊤ := by
        have hsmul_fin : Measure.haar (g⁻¹ • B n) ≠ ⊤ := by
          rwa [measure_smul]
        exact ne_top_of_le_ne_top hsmul_fin (measure_mono Set.sdiff_subset)
      have hle_real :
          (Measure.haar (((g * ·) '' A') ∩ B n)).toReal ≤
            (Measure.haar (A' ∩ B n)).toReal + (Measure.haar ((g⁻¹ • B n) \ B n)).toReal := by
        calc
          (Measure.haar (((g * ·) '' A') ∩ B n)).toReal ≤
              (Measure.haar (A' ∩ B n) + Measure.haar ((g⁻¹ • B n) \ B n)).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩) hle_enn
          _ = (Measure.haar (A' ∩ B n)).toReal + (Measure.haar ((g⁻¹ • B n) \ B n)).toReal :=
            ENNReal.toReal_add hfin₁ hfin₂
      rw [← add_div]
      exact div_le_div_of_nonneg_right hle_real ENNReal.toReal_nonneg
    have hsum : Filter.Tendsto
        (fun n ↦ (Measure.haar (A' ∩ B n)).toReal / (Measure.haar (B n)).toReal +
          (Measure.haar ((g⁻¹ • B n) \ B n)).toReal / (Measure.haar (B n)).toReal)
        Filter.atTop (𝓝 0) := by
      simpa using hA'_lim.add (hB.2.2.2.2.2 g⁻¹)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum hnonneg hupper

/-- On a non-compact group `G`, every member `B k` of a Følner chain `B` belongs to
`folnerZeroIdeal B`. -/
@[to_additive mem_addFolnerZeroIdeal_of_isAddFolnerChain
  /-- On a non-compact additive group `G`, every member `B k` of an additive Følner chain `B`
  belongs to `addFolnerZeroIdeal B`. -/]
theorem mem_folnerZeroIdeal_of_isFolnerChain {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hnc : ¬ CompactSpace G) {B : ℕ → Set G} (hB : IsFolnerChain B) (k : ℕ) :
    B k ∈ folnerZeroIdeal B := by
  rw [mem_folnerZeroIdeal_iff, hasAsymptoticDensityZero_iff]
  refine ⟨B k, (hB.1 k).measurableSet, Subset.rfl, ?_⟩
  have htop := (tendsto_haar_atTop_of_isFolnerChain hnc hB).2
  have hconst_lim : Filter.Tendsto
      (fun n ↦ (Measure.haar (B k)).toReal / (Measure.haar (B n)).toReal)
      Filter.atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp htop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconst_lim
    (fun _ ↦ by positivity) fun n ↦ ?_
  have hle : (Measure.haar (B k ∩ B n)).toReal ≤ (Measure.haar (B k)).toReal :=
    ENNReal.toReal_mono (haar_lt_top_of_isFolnerChain hB k).ne
      (measure_mono Set.inter_subset_left)
  exact div_le_div_of_nonneg_right hle ENNReal.toReal_nonneg

/-- On a non-compact group `G` with a Følner chain `B`, `folnerZeroIdeal B` is exhaustive. -/
@[to_additive isExhaustive_addFolnerZeroIdeal
  /-- On a non-compact additive group `G` with an additive Følner chain `B`, `addFolnerZeroIdeal B`
  is exhaustive. -/]
theorem isExhaustive_folnerZeroIdeal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hnc : ¬ CompactSpace G) {B : ℕ → Set G} (hB : IsFolnerChain B) :
    IsExhaustive (folnerZeroIdeal B) :=
  isExhaustive_iff.mpr
    ⟨B, fun k ↦ ⟨mem_folnerZeroIdeal_of_isFolnerChain hnc hB k, hB.1 k⟩, hB.monotone, hB.2.2.2.1⟩

/-- On a non-compact group `G` with a Følner chain `B`, `folnerZeroIdeal B` admits a base
consisting of open sets. -/
@[to_additive isIdealBase_open_addFolnerZeroIdeal
  /-- On a non-compact additive group `G` with an additive Følner chain `B`, `addFolnerZeroIdeal B`
  admits a base consisting of open sets. -/]
theorem isIdealBase_open_folnerZeroIdeal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hnc : ¬ CompactSpace G) {B : ℕ → Set G} (hB : IsFolnerChain B) :
    IsIdealBase (folnerZeroIdeal B) {W : Set G | W ∈ folnerZeroIdeal B ∧ IsOpen W} := by
  classical
  rw [isIdealBase_iff]
  refine ⟨fun W hW ↦ hW.1, fun A hA ↦ ?_⟩
  let μ : Measure G := Measure.haar
  rw [mem_folnerZeroIdeal_iff, hasAsymptoticDensityZero_iff] at hA
  obtain ⟨A', hA'_meas, hAA', hA'_lim⟩ := hA
  let prevClosure : ℕ → Set G := fun m ↦ Nat.casesOn m ∅ fun k ↦ closure (B k)
  have hprev_closed : ∀ m, IsClosed (prevClosure m) := fun m ↦ by
    cases m with
    | zero => exact isClosed_empty
    | succ k => exact isClosed_closure
  let shell : ℕ → Set G := fun m ↦ A' ∩ (B m \ prevClosure m)
  have hshell_meas : ∀ m, MeasurableSet (shell m) := fun m ↦
    hA'_meas.inter ((hB.1 m).measurableSet.diff (hprev_closed m).measurableSet)
  have hshell_disj : Pairwise fun i j ↦ Disjoint (shell i) (shell j) := by
    have hlt_disj : ∀ {i j : ℕ}, i < j → Disjoint (shell i) (shell j) := by
      intro i j hij
      cases j with
      | zero => exact False.elim (Nat.not_lt_zero i hij)
      | succ k =>
        refine Set.disjoint_left.mpr fun x hxi hxj ↦ hxj.2.2 ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp hij
        exact subset_closure (hB.monotone hik hxi.2.1)
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hlt_disj hlt
    · exact (hlt_disj hgt).symm
  let ε : ℕ → ℝ≥0∞ := fun m ↦ ((2 : ℝ≥0∞)⁻¹) ^ (m + 1)
  have hε_ne : ∀ m, ε m ≠ 0 := fun m ↦
    pow_ne_zero (m + 1) (ENNReal.inv_ne_zero.mpr (by simp))
  have htsum_ε : (∑' m : ℕ, ε m) = 1 := by
    have h1 : ∀ m, ε m = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ m := fun m ↦ pow_succ' _ m
    simp_rw [h1]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      nth_rw 1 [← ENNReal.inv_two_add_inv_two]
      exact ENNReal.add_sub_cancel_right (ENNReal.inv_ne_top.mpr (by simp))
    rw [hsub]
    exact ENNReal.mul_inv_cancel (ENNReal.inv_ne_zero.mpr (by simp))
      (ENNReal.inv_ne_top.mpr (by simp))
  have hV_ex : ∀ m, ∃ V : Set G, closure (B m) \ B m ⊆ V ∧ IsOpen V ∧ μ V ≤ ε m := by
    intro m
    obtain ⟨V, hsub, hopen, hle⟩ := Set.exists_isOpen_le_add (closure (B m) \ B m) μ (hε_ne m)
    rw [hB.2.2.2.2.1 m, zero_add] at hle
    exact ⟨V, hsub, hopen, hle⟩
  choose V hV_sub hV_open hV_le using hV_ex
  have hU_ex : ∀ m,
      ∃ U : Set G, shell m ⊆ U ∧ IsOpen U ∧ Disjoint U (prevClosure m) ∧
        μ U ≤ μ (shell m) + ε m := by
    intro m
    obtain ⟨U₀, hsub₀, hopen₀, hle₀⟩ := Set.exists_isOpen_le_add (shell m) μ (hε_ne m)
    refine ⟨U₀ ∩ (prevClosure m)ᶜ, ?_, hopen₀.inter (hprev_closed m).isOpen_compl,
      disjoint_compl_left.mono_left Set.inter_subset_right,
      (measure_mono Set.inter_subset_left).trans hle₀⟩
    exact Set.subset_inter hsub₀ fun x hx ↦ hx.2.2
  choose U hU_sub hU_open hU_disj hU_le using hU_ex
  let Uall : Set G := ⋃ m, U m
  let Vall : Set G := ⋃ m, V m
  let WA : Set G := Uall ∪ Vall
  have hWA_open : IsOpen WA := (isOpen_iUnion hU_open).union (isOpen_iUnion hV_open)
  have hA_sub_WA : A ⊆ WA := hAA'.trans fun x hxA' ↦ by
    have hex : ∃ m, x ∈ B m := Set.iUnion_eq_univ_iff.mp hB.2.2.2.1 x
    let m₀ := Nat.find hex
    have hxm₀ : x ∈ B m₀ := Nat.find_spec hex
    cases hm₀ : m₀ with
    | zero =>
      rw [hm₀] at hxm₀
      exact Or.inl (Set.mem_iUnion.mpr ⟨0, hU_sub 0 ⟨hxA', hxm₀, Set.notMem_empty x⟩⟩)
    | succ k =>
      have hlt_m₀ : k < m₀ := by omega
      have hnot_Bk : x ∉ B k := Nat.find_min hex hlt_m₀
      by_cases hxcl : x ∈ closure (B k)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨k, hV_sub k ⟨hxcl, hnot_Bk⟩⟩)
      · rw [hm₀] at hxm₀
        exact Or.inl (Set.mem_iUnion.mpr ⟨k + 1, hU_sub (k + 1) ⟨hxA', hxm₀, hxcl⟩⟩)
  have hWA_mem : WA ∈ folnerZeroIdeal B := by
    rw [mem_folnerZeroIdeal_iff, hasAsymptoticDensityZero_iff]
    refine ⟨WA, hWA_open.measurableSet, Subset.rfl, ?_⟩
    have hVall_le : μ Vall ≤ 1 :=
      (measure_iUnion_le V).trans ((tsum_le_tsum hV_le).trans_eq htsum_ε)
    have hWA_inter_le : ∀ m, μ (WA ∩ B m) ≤ μ (A' ∩ B m) + 2 := by
      intro m
      have hcov : WA ∩ B m ⊆ Vall ∪ ⋃ i ∈ Finset.range (m + 1), U i := by
        rintro x ⟨hxWA, hxBm⟩
        rcases hxWA with hxU | hxV
        · rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
          by_cases him : i ≤ m
          · exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le him)) hxi)
          · cases i with
            | zero => exact False.elim (him (Nat.zero_le m))
            | succ k =>
              have hmk : m ≤ k := Nat.le_of_lt_succ (Nat.lt_of_not_ge him)
              exact False.elim
                (Set.disjoint_left.mp (hU_disj (k + 1)) hxi
                  (subset_closure (hB.monotone hmk hxBm)))
        · exact Or.inl hxV
      have hshell_sum : (∑ i ∈ Finset.range (m + 1), μ (shell i)) ≤ μ (A' ∩ B m) := by
        rw [← measure_biUnion_finset
          (fun i _ j _ hij ↦ hshell_disj hij) (fun i _ ↦ hshell_meas i)]
        refine measure_mono ?_
        refine Set.iUnion₂_subset fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact fun x hx ↦ ⟨hx.1, hB.monotone him hx.2.1⟩
      have hε_sum : (∑ i ∈ Finset.range (m + 1), ε i) ≤ 1 :=
        (sum_le_tsum (Finset.range (m + 1))).trans_eq htsum_ε
      have hU_sum : μ (⋃ i ∈ Finset.range (m + 1), U i) ≤ μ (A' ∩ B m) + 1 := by
        calc
          μ (⋃ i ∈ Finset.range (m + 1), U i) ≤ ∑ i ∈ Finset.range (m + 1), μ (U i) :=
            measure_biUnion_finset_le _ _
          _ ≤ ∑ i ∈ Finset.range (m + 1), (μ (shell i) + ε i) :=
            Finset.sum_le_sum fun i _ ↦ hU_le i
          _ = (∑ i ∈ Finset.range (m + 1), μ (shell i)) + ∑ i ∈ Finset.range (m + 1), ε i :=
            Finset.sum_add_distrib
          _ ≤ μ (A' ∩ B m) + 1 := add_le_add hshell_sum hε_sum
      calc
        μ (WA ∩ B m) ≤ μ Vall + μ (⋃ i ∈ Finset.range (m + 1), U i) :=
          (measure_mono hcov).trans (measure_union_le _ _)
        _ ≤ 1 + (μ (A' ∩ B m) + 1) := add_le_add hVall_le hU_sum
        _ = μ (A' ∩ B m) + 2 := by ring
    have htop := (tendsto_haar_atTop_of_isFolnerChain hnc hB).2
    have htwo_lim : Filter.Tendsto (fun m ↦ (2 : ℝ) / (μ (B m)).toReal) Filter.atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp htop)
    have hsum_lim : Filter.Tendsto
        (fun m ↦ (μ (A' ∩ B m)).toReal / (μ (B m)).toReal + (2 : ℝ) / (μ (B m)).toReal)
        Filter.atTop (𝓝 0) := by
      simpa using hA'_lim.add htwo_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ ↦ by positivity) fun m ↦ ?_
    have hfin_A : μ (A' ∩ B m) ≠ ⊤ :=
      ne_top_of_le_ne_top (haar_lt_top_of_isFolnerChain hB m).ne
        (measure_mono Set.inter_subset_right)
    have hle_real : (μ (WA ∩ B m)).toReal ≤ (μ (A' ∩ B m)).toReal + 2 := by
      calc
        (μ (WA ∩ B m)).toReal ≤ (μ (A' ∩ B m) + 2).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_A, by simp⟩) (hWA_inter_le m)
        _ = (μ (A' ∩ B m)).toReal + 2 := by
          rw [ENNReal.toReal_add hfin_A (by simp)]
          simp
    rw [← add_div]
    exact div_le_div_of_nonneg_right hle_real ENNReal.toReal_nonneg
  exact ⟨WA, ⟨hWA_mem, hWA_open⟩, hA_sub_WA⟩

/-- On a non-compact group `G` with a Følner chain `B`, `idealChi (folnerZeroIdeal B)` equals
`Order.succ (#G)`. -/
@[to_additive idealChi_addFolnerZeroIdeal
  /-- On a non-compact additive group `G` with an additive Følner chain `B`,
  `idealChi (addFolnerZeroIdeal B)` equals `Order.succ (#G)`. -/]
theorem idealChi_folnerZeroIdeal {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hnc : ¬ CompactSpace G) {B : ℕ → Set G} (hB : IsFolnerChain B) :
    idealChi (folnerZeroIdeal B) = Order.succ (#G) :=
  idealChi_eq_succ_of_isIdealBase_open (isIdealBase_open_folnerZeroIdeal hnc hB) fun _ hW ↦ hW.2

/-- On a non-compact group `G` with a Følner chain `B`, no subset `Y ∉ folnerZeroIdeal B` is
`(folnerZeroIdeal B)`-compact in `G`. -/
@[to_additive not_isJCompact_addFolnerZeroIdeal_of_notMem
  /-- On a non-compact additive group `G` with an additive Følner chain `B`, no subset
  `Y ∉ addFolnerZeroIdeal B` is `(addFolnerZeroIdeal B)`-compact in `G`. -/]
theorem not_isJCompact_folnerZeroIdeal_of_notMem {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hnc : ¬ CompactSpace G) {B : ℕ → Set G} (hB : IsFolnerChain B) {Y : Set G}
    (hY : Y ∉ folnerZeroIdeal B) :
    ¬ IsJCompact (folnerZeroIdeal B) Y :=
  not_isJCompact_of_isIdealBase_open_of_notMem (isIdealBase_open_folnerZeroIdeal hnc hB)
    (fun _ hW ↦ hW.2) hY

/-- **Asymptotic-density partition theorem**: for any Følner chain `B` in a non-compact locally
compact `T₁` Borel topological group `G`, any `C ∈ folnerZeroIdeal B`, and any subsemigroup `S` of
`G` with `(S : Set G) ∉ folnerZeroIdeal B`, there exists an open set `P ⊇ C` outside
`folnerZeroIdeal B` such that every finite coloring of `S \ P` admits a family `𝒜` of closed
discrete injective sequences in `S \ P` with monochromatic pairwise disjoint finite-product sets
whose union lies outside `folnerZeroIdeal B` (and with each `finiteProducts a` closed and discrete
whenever `folnerZeroIdeal B` is nicely exhaustive with respect to `S`). -/
@[to_additive exists_open_folnerZero_monochromatic_finiteSums
  /-- **Asymptotic-density partition theorem (additive form)**: for any additive Følner chain `B`
  in a non-compact locally compact `T₁` Borel topological additive group `G`, any
  `C ∈ addFolnerZeroIdeal B`, and any additive subsemigroup `S` of `G` with
  `(S : Set G) ∉ addFolnerZeroIdeal B`, there exists an open set `P ⊇ C` outside
  `addFolnerZeroIdeal B` such that every finite coloring of `S \ P` admits a family `𝒜` of closed
  discrete injective sequences in `S \ P` with monochromatic pairwise disjoint finite-sum sets
  whose union lies outside `addFolnerZeroIdeal B` (and with each `finiteSums a` closed and discrete
  whenever `addFolnerZeroIdeal B` is nicely exhaustive with respect to `S`). -/]
theorem exists_open_folnerZero_monochromatic_finiteProducts {G : Type u} [Group G]
    [TopologicalSpace G] [T1Space G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (hnc : ¬ CompactSpace G) {B : ℕ → Set G}
    (hB : IsFolnerChain B) {C : Set G} (hC : C ∈ folnerZeroIdeal B) {S : Subsemigroup G}
    (hS : (S : Set G) ∉ folnerZeroIdeal B) :
    ∃ P : Set G, IsOpen P ∧ C ⊆ P ∧ P ∉ folnerZeroIdeal B ∧
      ∀ {α : Type*} [Finite α] (c : ↑((S : Set G) \ P) → α),
        ∃ 𝒜 : Set (ℕ → G),
          (∀ a ∈ 𝒜, Function.Injective a ∧ Set.range a ⊆ (S : Set G) \ P ∧
            IsClosed (Set.range a) ∧ IsDiscrete (Set.range a)) ∧
          (∃ (hsub : ∀ a ∈ 𝒜, finiteProducts a ⊆ (S : Set G) \ P) (col : α),
            ∀ a (ha : a ∈ 𝒜) x (hx : x ∈ finiteProducts a),
              c ⟨x, hsub a ha hx⟩ = col) ∧
          𝒜.PairwiseDisjoint finiteProducts ∧
          (⋃ a ∈ 𝒜, finiteProducts a) ∉ folnerZeroIdeal B ∧
          (IsNicelyExhaustive (folnerZeroIdeal B) S →
            ∀ a ∈ 𝒜, IsClosed (finiteProducts a) ∧ IsDiscrete (finiteProducts a)) := by
  have hScard : #S < idealChi (folnerZeroIdeal B) := by
    rw [idealChi_folnerZeroIdeal hnc hB]
    exact (Cardinal.mk_set_le (S : Set G)).trans_lt (Order.lt_succ (#G))
  obtain ⟨P, hP_open, hCP, hP_notMem, hPart⟩ :=
    exists_open_avoiding_monochromatic_finiteProducts
      (isLeftInvariant_folnerZeroIdeal hB)
      (isExhaustive_folnerZeroIdeal hnc hB)
      hC
      (not_isJCompact_folnerZeroIdeal_of_notMem hnc hB hS)
      hScard
  exact ⟨P, hP_open, hCP, hP_notMem (not_isNearMaximal_folnerZeroIdeal hnc hB), hPart⟩

end FolnerPartitionTheorem

/-! ### 6. Euclidean Box Følner Chain and Positive-Orthant Corollary -/

section EuclideanCoroutine

/-- The open `ℓ^∞`-box Følner chain `B_m = {x ∈ ℝ^n : ∀ i, |x_i| < m + 1}` on
`EuclideanSpace ℝ (Fin n)`. -/
def euclideanBoxFolnerChain (n : ℕ) (m : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, |x i| < (m : ℝ) + 1}

/-- Definitional unfolding of `euclideanBoxFolnerChain`. -/
theorem euclideanBoxFolnerChain_def (n m : ℕ) :
    euclideanBoxFolnerChain n m = {x | ∀ i, |x i| < (m : ℝ) + 1} := by
  rfl

/-- Membership characterization for `euclideanBoxFolnerChain`. -/
@[simp, grind =]
theorem mem_euclideanBoxFolnerChain_iff {n m : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclideanBoxFolnerChain n m ↔ ∀ i, |x i| < (m : ℝ) + 1 := by
  rfl

private def euclideanOpenBox (n : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, |x i| < R}

private def euclideanClosedBox (n : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, |x i| ≤ R}

private lemma euclideanOpenBox_eq_preimage (n : ℕ) (R : ℝ) :
    euclideanOpenBox n R =
      (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph ⁻¹'
        (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-R) R) := by
  ext x
  simp [euclideanOpenBox, abs_lt]

private lemma euclideanClosedBox_eq_preimage (n : ℕ) (R : ℝ) :
    euclideanClosedBox n R =
      (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph ⁻¹'
        (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-R) R) := by
  ext x
  simp [euclideanClosedBox, abs_le, Pi.le_def, forall_and]

private lemma isOpen_euclideanOpenBox (n : ℕ) (R : ℝ) :
    IsOpen (euclideanOpenBox n R) := by
  rw [euclideanOpenBox_eq_preimage]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.continuous

private lemma closure_euclideanOpenBox (n : ℕ) {R : ℝ} (hR : 0 < R) :
    closure (euclideanOpenBox n R) = euclideanClosedBox n R := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  rw [euclideanOpenBox_eq_preimage, euclideanClosedBox_eq_preimage, ← e.preimage_closure,
    closure_pi_set]
  congr with i
  simp [closure_Ioo (by linarith : -R ≠ R)]

private lemma isCompact_euclideanClosedBox (n : ℕ) (R : ℝ) :
    IsCompact (euclideanClosedBox n R) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have himg : euclideanClosedBox n R = e.symm '' (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-R) R) := by
    rw [euclideanClosedBox_eq_preimage]
    exact (e.toEquiv.image_symm_eq_preimage _).symm
  rw [himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.symm.continuous

private lemma volume_preimage_ofLp_eq (n : ℕ) (T : Set (Fin n → ℝ)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
        ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' T) =
      (volume : Measure (Fin n → ℝ)) T := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  rw [← (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.map_apply, hmp.map_eq]

private lemma volume_euclideanOpenBox (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (euclideanOpenBox n R) =
      ENNReal.ofReal ((2 * R) ^ n) := by
  have hpre : euclideanOpenBox n R =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-R) R) := by
    ext x
    simp [euclideanOpenBox, abs_lt]
  rw [hpre, volume_preimage_ofLp_eq,
    show (volume : Measure (Fin n → ℝ)) = Measure.pi fun _ ↦ volume from rfl, Measure.pi_pi]
  have hprod : (∏ i : Fin n, (fun _ : Fin n ↦ (volume : Measure ℝ)) i (Set.Ioo (-R) R)) =
      ∏ _ : Fin n, ENNReal.ofReal (2 * R) :=
    Finset.prod_congr rfl fun _ _ ↦ by dsimp only; rw [Real.volume_Ioo]; ring_nf
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity)]

private lemma volume_euclideanClosedBox (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (euclideanClosedBox n R) =
      ENNReal.ofReal ((2 * R) ^ n) := by
  have hpre : euclideanClosedBox n R =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-R) R) := by
    ext x
    simp [euclideanClosedBox, abs_le, Pi.le_def, forall_and]
  rw [hpre, volume_preimage_ofLp_eq,
    show (volume : Measure (Fin n → ℝ)) = Measure.pi fun _ ↦ volume from rfl, Measure.pi_pi]
  have hprod : (∏ i : Fin n, (fun _ : Fin n ↦ (volume : Measure ℝ)) i (Set.Icc (-R) R)) =
      ∏ _ : Fin n, ENNReal.ofReal (2 * R) :=
    Finset.prod_congr rfl fun _ _ ↦ by dsimp only; rw [Real.volume_Icc]; ring_nf
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity)]

/-- For every dimension `n : ℕ`, `euclideanBoxFolnerChain n` is an additive Følner chain on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isAddFolnerChain_euclideanBoxFolnerChain (n : ℕ) :
    IsAddFolnerChain (euclideanBoxFolnerChain n) := by
  rw [isAddFolnerChain_iff_of_isAddHaarMeasure (volume : Measure (EuclideanSpace ℝ (Fin n)))]
  have hbox_eq : ∀ m, euclideanBoxFolnerChain n m = euclideanOpenBox n ((m : ℝ) + 1) :=
    fun _ ↦ rfl
  refine ⟨fun m ↦ isOpen_euclideanOpenBox n ((m : ℝ) + 1), ?_, ?_, ?_, ?_, ?_⟩
  · intro m x hx
    rw [hbox_eq m, closure_euclideanOpenBox n (by positivity)] at hx
    rw [mem_euclideanBoxFolnerChain_iff]
    intro i
    have hxi : |x i| ≤ (m : ℝ) + 1 := hx i
    push_cast
    linarith
  · intro m
    rw [hbox_eq m, closure_euclideanOpenBox n (by positivity)]
    exact isCompact_euclideanClosedBox n ((m : ℝ) + 1)
  · refine Set.iUnion_eq_univ_iff.mpr fun x ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    refine ⟨m, mem_euclideanBoxFolnerChain_iff.mpr fun i ↦ ?_⟩
    have hle : |x i| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    linarith
  · intro m
    have hBm_open : IsOpen (euclideanBoxFolnerChain n m) :=
      isOpen_euclideanOpenBox n ((m : ℝ) + 1)
    have hBm_fin : volume (euclideanBoxFolnerChain n m) ≠ ⊤ := by
      rw [hbox_eq m, volume_euclideanOpenBox n (by positivity)]
      exact ENNReal.ofReal_ne_top
    rw [measure_sdiff subset_closure hBm_open.nullMeasurableSet hBm_fin,
      hbox_eq m, closure_euclideanOpenBox n (by positivity),
      volume_euclideanClosedBox n (by positivity),
      volume_euclideanOpenBox n (by positivity), tsub_self]
  · intro g
    let C : ℝ := ‖g‖
    have hC : 0 ≤ C := norm_nonneg g
    have hlim_div : Filter.Tendsto (fun m : ℕ ↦ C / ((m : ℝ) + 1)) Filter.atTop (𝓝 0) := by
      have hden : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden)
    have hlim_pow : Filter.Tendsto
        (fun m : ℕ ↦ (1 + C / ((m : ℝ) + 1)) ^ n - 1) Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun m : ℕ ↦ 1 + C / ((m : ℝ) + 1)) Filter.atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hlim_div
      simpa using (h1.pow n).sub (tendsto_const_nhds (x := (1 : ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_pow
      (fun _ ↦ by positivity) fun m ↦ ?_
    let R : ℝ := (m : ℝ) + 1
    have hR : 0 < R := by positivity
    have hsub_shift :
        (g +ᵥ euclideanBoxFolnerChain n m) \ euclideanBoxFolnerChain n m ⊆
          euclideanOpenBox n (R + C) \ euclideanOpenBox n R := by
      rintro _ ⟨⟨x, hx, rfl⟩, hnot⟩
      refine ⟨fun i ↦ ?_, hnot⟩
      have hgi : |g i| ≤ C := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le g i
      have hxi : |x i| < R := hx i
      calc
        |(g + x) i| = |g i + x i| := rfl
        _ ≤ |g i| + |x i| := abs_add_le _ _
        _ < C + R := by linarith
        _ = R + C := add_comm C R
    have hsub_box : euclideanOpenBox n R ⊆ euclideanOpenBox n (R + C) :=
      fun x hx i ↦ (hx i).trans_le (by linarith)
    have hR_fin : volume (euclideanOpenBox n R) ≠ ⊤ := by
      rw [volume_euclideanOpenBox n hR.le]
      exact ENNReal.ofReal_ne_top
    have hvol_sdiff :
        volume (euclideanOpenBox n (R + C) \ euclideanOpenBox n R) =
          ENNReal.ofReal ((2 * (R + C)) ^ n - (2 * R) ^ n) := by
      rw [measure_sdiff hsub_box (isOpen_euclideanOpenBox n R).nullMeasurableSet hR_fin,
        volume_euclideanOpenBox n (by positivity), volume_euclideanOpenBox n hR.le,
        ← ENNReal.ofReal_sub _ (by positivity)]
    have hle_enn :
        volume ((g +ᵥ euclideanBoxFolnerChain n m) \ euclideanBoxFolnerChain n m) ≤
          ENNReal.ofReal ((2 * (R + C)) ^ n - (2 * R) ^ n) :=
      hvol_sdiff ▸ measure_mono hsub_shift
    have hpow_le : (2 * R) ^ n ≤ (2 * (R + C)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    have hnum_le :
        (volume ((g +ᵥ euclideanBoxFolnerChain n m) \ euclideanBoxFolnerChain n m)).toReal ≤
          (2 * (R + C)) ^ n - (2 * R) ^ n := by
      calc
        (volume ((g +ᵥ euclideanBoxFolnerChain n m) \ euclideanBoxFolnerChain n m)).toReal ≤
            (ENNReal.ofReal ((2 * (R + C)) ^ n - (2 * R) ^ n)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
        _ = (2 * (R + C)) ^ n - (2 * R) ^ n := ENNReal.toReal_ofReal (sub_nonneg.mpr hpow_le)
    have hden_eq : (volume (euclideanBoxFolnerChain n m)).toReal = (2 * R) ^ n := by
      rw [hbox_eq m, volume_euclideanOpenBox n hR.le, ENNReal.toReal_ofReal (by positivity)]
    rw [hden_eq]
    calc
      (volume ((g +ᵥ euclideanBoxFolnerChain n m) \ euclideanBoxFolnerChain n m)).toReal /
          (2 * R) ^ n ≤ ((2 * (R + C)) ^ n - (2 * R) ^ n) / (2 * R) ^ n :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = (1 + C / R) ^ n - 1 := by
        have h2R : (2 * R : ℝ) ≠ 0 := by positivity
        have hpow_ne : ((2 * R : ℝ) ^ n) ≠ 0 := pow_ne_zero n h2R
        rw [sub_div, div_self hpow_ne, ← div_pow]
        congr 2
        field_simp

private lemma not_compactSpace_euclideanSpace (n : ℕ) [NeZero n] :
    ¬ CompactSpace (EuclideanSpace ℝ (Fin n)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  exact not_compactSpace_iff.mpr inferInstance

/-- Every subset `E ⊆ ℝ^n` (`[NeZero n]`) outside `addFolnerZeroIdeal (euclideanBoxFolnerChain n)`
has infinite Lebesgue outer measure (`volume E = ⊤`). -/
theorem volume_eq_top_of_notMem_addFolnerZeroIdeal_euclideanBox (n : ℕ) [NeZero n]
    {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : E ∉ addFolnerZeroIdeal (euclideanBoxFolnerChain n)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) E = ⊤ := by
  by_contra hne
  apply hE
  rw [mem_addFolnerZeroIdeal_iff,
    hasAddAsymptoticDensityZero_iff_of_isAddHaarMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin n)))]
  let E' : Set (EuclideanSpace ℝ (Fin n)) := toMeasurable volume E
  have hE'_fin : volume E' ≠ ⊤ := by rwa [measure_toMeasurable]
  refine ⟨E', measurableSet_toMeasurable volume E, subset_toMeasurable volume E, ?_⟩
  have hB := isAddFolnerChain_euclideanBoxFolnerChain n
  have htop_haar := (tendsto_addHaar_atTop_of_isAddFolnerChain
    (not_compactSpace_euclideanSpace n) hB).2
  let c : ℝ≥0 := Measure.addHaarScalarFactor
    (volume : Measure (EuclideanSpace ℝ (Fin n))) Measure.addHaar
  have hc_pos : 0 < (c : ℝ) :=
    NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _)
  have hvol_eq : ∀ m,
      (volume (euclideanBoxFolnerChain n m)).toReal =
        (c : ℝ) * (Measure.addHaar (euclideanBoxFolnerChain n m)).toReal := by
    intro m
    have hm : (volume : Measure (EuclideanSpace ℝ (Fin n))) = c • Measure.addHaar :=
      Measure.isAddLeftInvariant_eq_smul_of_regular _ _
    have happ : volume (euclideanBoxFolnerChain n m) =
        (c : ℝ≥0∞) * Measure.addHaar (euclideanBoxFolnerChain n m) := by
      rw [hm]
      rfl
    rw [happ, ENNReal.toReal_mul, ENNReal.coe_toReal]
  have htop_vol : Filter.Tendsto
      (fun m ↦ (volume (euclideanBoxFolnerChain n m)).toReal) Filter.atTop Filter.atTop := by
    simp_rw [hvol_eq]
    exact Filter.Tendsto.const_mul_atTop hc_pos htop_haar
  have hconst_lim : Filter.Tendsto
      (fun m ↦ (volume E').toReal / (volume (euclideanBoxFolnerChain n m)).toReal)
      Filter.atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp htop_vol)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconst_lim
    (fun _ ↦ by positivity) fun m ↦ ?_
  have hle : (volume (E' ∩ euclideanBoxFolnerChain n m)).toReal ≤ (volume E').toReal :=
    ENNReal.toReal_mono hE'_fin (measure_mono Set.inter_subset_left)
  exact div_le_div_of_nonneg_right hle ENNReal.toReal_nonneg

/-- On `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`), `addFolnerZeroIdeal (euclideanBoxFolnerChain n)`
is additively nicely exhaustive with respect to every positive-orthant subsemigroup `S` outside
`addFolnerZeroIdeal (euclideanBoxFolnerChain n)`. -/
theorem isAddNicelyExhaustive_addFolnerZeroIdeal_euclideanBox (n : ℕ) [NeZero n]
    {S : AddSubsemigroup (EuclideanSpace ℝ (Fin n))}
    (hpos : ∀ x ∈ S, ∀ i, 0 < x i)
    (hS : (S : Set (EuclideanSpace ℝ (Fin n))) ∉ addFolnerZeroIdeal (euclideanBoxFolnerChain n)) :
    IsAddNicelyExhaustive (addFolnerZeroIdeal (euclideanBoxFolnerChain n)) S := by
  have hB := isAddFolnerChain_euclideanBoxFolnerChain n
  have hnc := not_compactSpace_euclideanSpace n
  rw [isAddNicelyExhaustive_iff]
  refine ⟨euclideanBoxFolnerChain n,
    fun m ↦ ⟨mem_addFolnerZeroIdeal_of_isAddFolnerChain hnc hB m, hB.1 m⟩,
    hB.monotone, hB.2.2.2.1, fun m ↦ ⟨?_, ?_⟩⟩
  · by_contra hemp
    have hsub : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ euclideanBoxFolnerChain n m :=
      fun x hxS ↦ by
        by_contra hxnot
        exact hemp ⟨x, hxS, hxnot⟩
    exact hS ((addFolnerZeroIdeal (euclideanBoxFolnerChain n)).lower hsub
      (mem_addFolnerZeroIdeal_of_isAddFolnerChain hnc hB m))
  · rintro s hs x ⟨hxS, hxnot⟩
    refine ⟨S.add_mem hs hxS, fun hsum ↦ hxnot ?_⟩
    rw [mem_euclideanBoxFolnerChain_iff] at hsum ⊢
    intro i
    have hsi : 0 < s i := hpos s hs i
    have hxi : 0 < x i := hpos x hxS i
    have hsum_i : |(s + x) i| < (m : ℝ) + 1 := hsum i
    have hval_sum : |(s + x) i| = s i + x i := abs_of_pos (add_pos hsi hxi)
    rw [abs_of_pos hxi]
    linarith

/-- Positive-orthant Euclidean partition corollary on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`):
for any additive subsemigroup `S` of the open positive orthant `{x | ∀ i, 0 < x i}` with
`(S : Set _) ∉ addFolnerZeroIdeal (euclideanBoxFolnerChain n)` and any
`C ∈ addFolnerZeroIdeal (euclideanBoxFolnerChain n)`, there exists an open set `P ⊇ C` outside
`addFolnerZeroIdeal (euclideanBoxFolnerChain n)` such that every finite coloring of `S \ P` admits
a family `𝒜` of cardinality `≥ Cardinal.euclideanNonNullNumber n` of injective sequences in `S \ P`
with closed discrete finite-sum sets `finiteSums a` that are monochromatic, pairwise disjoint, and
have union outside `addFolnerZeroIdeal (euclideanBoxFolnerChain n)`. -/
theorem exists_open_folnerZero_monochromatic_finiteSums_euclideanPos (n : ℕ) [NeZero n]
    {S : AddSubsemigroup (EuclideanSpace ℝ (Fin n))}
    (hpos : ∀ x ∈ S, ∀ i, 0 < x i)
    (hS : (S : Set (EuclideanSpace ℝ (Fin n))) ∉ addFolnerZeroIdeal (euclideanBoxFolnerChain n))
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : C ∈ addFolnerZeroIdeal (euclideanBoxFolnerChain n)) :
    ∃ P : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen P ∧ C ⊆ P ∧ P ∉ addFolnerZeroIdeal (euclideanBoxFolnerChain n) ∧
      ∀ {α : Type*} [Finite α] (c : ↑((S : Set (EuclideanSpace ℝ (Fin n))) \ P) → α),
        ∃ 𝒜 : Set (ℕ → EuclideanSpace ℝ (Fin n)),
          Cardinal.euclideanNonNullNumber n ≤ #𝒜 ∧
          (∀ a ∈ 𝒜, Function.Injective a ∧
            Set.range a ⊆ (S : Set (EuclideanSpace ℝ (Fin n))) \ P ∧
            IsClosed (Set.range a) ∧ IsDiscrete (Set.range a) ∧
            IsClosed (finiteSums a) ∧ IsDiscrete (finiteSums a)) ∧
          (∃ (hsub : ∀ a ∈ 𝒜, finiteSums a ⊆ (S : Set (EuclideanSpace ℝ (Fin n))) \ P) (col : α),
            ∀ a (ha : a ∈ 𝒜) x (hx : x ∈ finiteSums a),
              c ⟨x, hsub a ha hx⟩ = col) ∧
          𝒜.PairwiseDisjoint finiteSums ∧
          (⋃ a ∈ 𝒜, finiteSums a) ∉ addFolnerZeroIdeal (euclideanBoxFolnerChain n) := by
  have hB := isAddFolnerChain_euclideanBoxFolnerChain n
  have hnc := not_compactSpace_euclideanSpace n
  have hNice := isAddNicelyExhaustive_addFolnerZeroIdeal_euclideanBox n hpos hS
  obtain ⟨P, hP_open, hCP, hP_notMem, hPart⟩ :=
    exists_open_folnerZero_monochromatic_finiteSums hnc hB hC hS
  refine ⟨P, hP_open, hCP, hP_notMem, fun {α} _ c ↦ ?_⟩
  obtain ⟨𝒜, h𝒜_seq, h𝒜_mono, h𝒜_disj, h𝒜_notMem, h𝒜_nice⟩ := hPart c
  refine ⟨𝒜, ?_, fun a ha ↦ ?_, h𝒜_mono, h𝒜_disj, h𝒜_notMem⟩
  · let E : Set (EuclideanSpace ℝ (Fin n)) := ⋃ a ∈ 𝒜, finiteSums a
    have hvol_top : volume E = ⊤ :=
      volume_eq_top_of_notMem_addFolnerZeroIdeal_euclideanBox n h𝒜_notMem
    have hvol_ne : volume E ≠ 0 := by simp [hvol_top]
    have hnon_le_E : Cardinal.euclideanNonNullNumber n ≤ #E := by
      rw [Cardinal.euclideanNonNullNumber_def]
      exact Measure.nonNullNumber_le_of_measure_ne_zero hvol_ne
    let Idx := Σ k : ℕ, Fin (k + 1) → ℕ
    let evalAll : 𝒜 × Idx → EuclideanSpace ℝ (Fin n) :=
      fun p ↦ finSuccSum (fun j ↦ p.1.1 (p.2.2 j))
    have hE_sub : E ⊆ Set.range evalAll := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨a, ha𝒜, hxa⟩
      obtain ⟨k, idx, _, rfl⟩ := mem_finiteSums_iff_exists_strictMono.mp hxa
      exact ⟨(⟨a, ha𝒜⟩, ⟨k, idx⟩), rfl⟩
    have hE_le : #E ≤ #𝒜 * ℵ₀ := by
      calc
        #E ≤ #(Set.range evalAll) := Cardinal.mk_le_mk_of_subset hE_sub
        _ ≤ #(𝒜 × Idx) := Cardinal.mk_range_le
        _ = #𝒜 * #Idx := by simp [Cardinal.mk_prod]
        _ ≤ #𝒜 * ℵ₀ := mul_le_mul' le_rfl (Cardinal.mk_le_aleph0 (α := Idx))
    have hale : ℵ₁ ≤ Cardinal.euclideanNonNullNumber n :=
      Cardinal.aleph_one_le_euclideanNonNullNumber n
    by_contra hlt
    rw [not_le] at hlt
    by_cases h𝒜_cnt : #𝒜 ≤ ℵ₀
    · have hmul_le : #𝒜 * ℵ₀ ≤ ℵ₀ :=
        (mul_le_mul' h𝒜_cnt le_rfl).trans_eq Cardinal.aleph0_mul_aleph0
      have hcontra : ℵ₁ ≤ ℵ₀ := hale.trans (hnon_le_E.trans (hE_le.trans hmul_le))
      exact Cardinal.aleph0_lt_aleph_one.not_ge hcontra
    · rw [not_le] at h𝒜_cnt
      have hmul_eq : #𝒜 * ℵ₀ = #𝒜 :=
        (Cardinal.mul_eq_max_of_aleph0_le_left h𝒜_cnt.le (by simp)).trans (max_eq_left h𝒜_cnt.le)
      have hcontra : #𝒜 < #𝒜 := hlt.trans_le (hnon_le_E.trans (hE_le.trans_eq hmul_eq))
      exact lt_irrefl _ hcontra
  · obtain ⟨hinj, hsub, hcl, hdisc⟩ := h𝒜_seq a ha
    obtain ⟨hcl_fs, hdisc_fs⟩ := h𝒜_nice hNice a ha
    exact ⟨hinj, hsub, hcl, hdisc, hcl_fs, hdisc_fs⟩

end EuclideanCoroutine

/-! ### 7. Intended-Domain Witness -/

section Witnesses

/-- The open positive orthant `{x ∈ ℝ^n | ∀ i, 0 < x i}` has positive asymptotic density `(1/2)^n`
along `euclideanBoxFolnerChain n`, hence never belongs to `addFolnerZeroIdeal`. -/
theorem positiveOrthant_notMem_addFolnerZeroIdeal_euclideanBox (n : ℕ) :
    {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < x i} ∉
      addFolnerZeroIdeal (euclideanBoxFolnerChain n) := by
  rw [mem_addFolnerZeroIdeal_iff,
    hasAddAsymptoticDensityZero_iff_of_isAddHaarMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin n)))]
  rintro ⟨A', _, hSA', hlim⟩
  have hpos_pow : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  have hge : ∀ m : ℕ,
      (1 / 2 : ℝ) ^ n ≤
        (volume (A' ∩ euclideanBoxFolnerChain n m)).toReal /
          (volume (euclideanBoxFolnerChain n m)).toReal := by
    intro m
    let R : ℝ := (m : ℝ) + 1
    have hR : 0 < R := by positivity
    let PBox : Set (EuclideanSpace ℝ (Fin n)) :=
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin n ↦ Set.Ioo 0 R)
    have hPBox_sub : PBox ⊆ A' ∩ euclideanBoxFolnerChain n m := fun x hx ↦ by
      have hx_pi : ∀ i, 0 < x i ∧ x i < R := fun i ↦ hx i (Set.mem_univ i)
      refine ⟨hSA' fun i ↦ (hx_pi i).1, mem_euclideanBoxFolnerChain_iff.mpr fun i ↦ ?_⟩
      rw [abs_of_pos (hx_pi i).1]
      exact (hx_pi i).2
    have hvol_PBox : volume PBox = ENNReal.ofReal (R ^ n) := by
      rw [volume_preimage_ofLp_eq,
        show (volume : Measure (Fin n → ℝ)) = Measure.pi fun _ ↦ volume from rfl, Measure.pi_pi]
      have hprod : (∏ i : Fin n, (fun _ : Fin n ↦ (volume : Measure ℝ)) i (Set.Ioo 0 R)) =
          ∏ _ : Fin n, ENNReal.ofReal R :=
        Finset.prod_congr rfl fun _ _ ↦ by dsimp only; rw [Real.volume_Ioo, sub_zero]
      rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow hR.le]
    have hvol_B : volume (euclideanBoxFolnerChain n m) = ENNReal.ofReal ((2 * R) ^ n) :=
      volume_euclideanOpenBox n hR.le
    have hfin_B : volume (euclideanBoxFolnerChain n m) ≠ ⊤ := by
      rw [hvol_B]
      exact ENNReal.ofReal_ne_top
    have hfin_A : volume (A' ∩ euclideanBoxFolnerChain n m) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_B (measure_mono Set.inter_subset_right)
    have hle_real : R ^ n ≤ (volume (A' ∩ euclideanBoxFolnerChain n m)).toReal := by
      calc
        R ^ n = (volume PBox).toReal := by
          rw [hvol_PBox, ENNReal.toReal_ofReal (by positivity)]
        _ ≤ (volume (A' ∩ euclideanBoxFolnerChain n m)).toReal :=
          ENNReal.toReal_mono hfin_A (measure_mono hPBox_sub)
    have hden_eq : (volume (euclideanBoxFolnerChain n m)).toReal = (2 * R) ^ n := by
      rw [hvol_B, ENNReal.toReal_ofReal (by positivity)]
    rw [hden_eq]
    calc
      (1 / 2 : ℝ) ^ n = R ^ n / (2 * R) ^ n := by
        rw [← div_pow]
        congr 1
        field_simp
      _ ≤ (volume (A' ∩ euclideanBoxFolnerChain n m)).toReal / (2 * R) ^ n :=
        div_le_div_of_nonneg_right hle_real (by positivity)
  obtain ⟨m, hm⟩ := (hlim.eventually (Iio_mem_nhds hpos_pow)).exists
  exact lt_irrefl _ ((hge m).trans_lt hm)

/-- Joint intended-domain witness on `EuclideanSpace ℝ (Fin 1)` with the Følner chain
`euclideanBoxFolnerChain 1` and the positive half-line subsemigroup `S = {x | ∀ i, 0 < x i}`,
simultaneously verifying `IsAddFolnerChain`, `IsProper`, `¬ IsNearMaximal`, `IsAddLeftInvariant`,
`IsAddNicelyExhaustive`, and the Euclidean positive-orthant partition corollary (`ℵ₁ ≤ #𝒜`, closed
discrete `finiteSums`, monochromaticity, pairwise disjointness, and non-zero-density union). -/
theorem exists_nontrivial_asymptoticDensity_witness :
    ∃ (B : ℕ → Set (EuclideanSpace ℝ (Fin 1)))
      (S : AddSubsemigroup (EuclideanSpace ℝ (Fin 1))),
      IsAddFolnerChain B ∧
      (addFolnerZeroIdeal B).IsProper ∧
      ¬ IsNearMaximal (addFolnerZeroIdeal B) ∧
      IsAddLeftInvariant (addFolnerZeroIdeal B) ∧
      IsAddNicelyExhaustive (addFolnerZeroIdeal B) S ∧
      B 0 ∈ addFolnerZeroIdeal B ∧
      (S : Set (EuclideanSpace ℝ (Fin 1))) ∉ addFolnerZeroIdeal B ∧
      ∃ P : Set (EuclideanSpace ℝ (Fin 1)),
        IsOpen P ∧ B 0 ⊆ P ∧ P ∉ addFolnerZeroIdeal B ∧
        ∃ 𝒜 : Set (ℕ → EuclideanSpace ℝ (Fin 1)),
          ℵ₁ ≤ Cardinal.euclideanNonNullNumber 1 ∧
          Cardinal.euclideanNonNullNumber 1 ≤ #𝒜 ∧
          (∀ a ∈ 𝒜, Function.Injective a ∧
            Set.range a ⊆ (S : Set (EuclideanSpace ℝ (Fin 1))) \ P ∧
            IsClosed (finiteSums a) ∧ IsDiscrete (finiteSums a)) ∧
          𝒜.PairwiseDisjoint finiteSums ∧
          (⋃ a ∈ 𝒜, finiteSums a) ∉ addFolnerZeroIdeal B := by
  let B := euclideanBoxFolnerChain 1
  let S : AddSubsemigroup (EuclideanSpace ℝ (Fin 1)) :=
    { carrier := {x | ∀ i, 0 < x i}
      add_mem' := fun ha hb i ↦ add_pos (ha i) (hb i) }
  have hB : IsAddFolnerChain B := isAddFolnerChain_euclideanBoxFolnerChain 1
  have hnc : ¬ CompactSpace (EuclideanSpace ℝ (Fin 1)) := not_compactSpace_euclideanSpace 1
  have hpos : ∀ x ∈ S, ∀ i, 0 < x i := fun _ hx i ↦ hx i
  have hS_notMem : (S : Set (EuclideanSpace ℝ (Fin 1))) ∉ addFolnerZeroIdeal B :=
    positiveOrthant_notMem_addFolnerZeroIdeal_euclideanBox 1
  have hB0_mem : B 0 ∈ addFolnerZeroIdeal B :=
    mem_addFolnerZeroIdeal_of_isAddFolnerChain hnc hB 0
  have hNice : IsAddNicelyExhaustive (addFolnerZeroIdeal B) S :=
    isAddNicelyExhaustive_addFolnerZeroIdeal_euclideanBox 1 hpos hS_notMem
  obtain ⟨P, hP_open, hB0P, hP_notMem, hCol⟩ :=
    exists_open_folnerZero_monochromatic_finiteSums_euclideanPos 1 hpos hS_notMem hB0_mem
  obtain ⟨𝒜, h𝒜_card, h𝒜_seq, _, h𝒜_disj, h𝒜_notMem⟩ :=
    hCol (fun x ↦ decide ((x : EuclideanSpace ℝ (Fin 1)) 0 < 5))
  refine ⟨B, S, hB, addFolnerZeroIdeal_isProper hB, not_isNearMaximal_addFolnerZeroIdeal hnc hB,
    isAddLeftInvariant_addFolnerZeroIdeal hB, hNice, hB0_mem, hS_notMem,
    P, hP_open, hB0P, hP_notMem, 𝒜, Cardinal.aleph_one_le_euclideanNonNullNumber 1, h𝒜_card,
    fun a ha ↦ ?_, h𝒜_disj, h𝒜_notMem⟩
  obtain ⟨hinj, hsub, _, _, hcl_fs, hdisc_fs⟩ := h𝒜_seq a ha
  exact ⟨hinj, hsub, hcl_fs, hdisc_fs⟩

end Witnesses

end Papers.arxiv_2608_31088
