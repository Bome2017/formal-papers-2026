module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yimeng Wang, "The weighted union-set
   conjecture is false", arXiv:2609.25101, https://arxiv.org/abs/2609.25101. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25101.AdmissibleWeight
public import Papers.arxiv_2609_25101.ExtensionCount

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Iterated Chain Extensions and Refutation of the Weighted Union-Set Conjecture

This module formalizes Section 6 and the main counterexample theorems of Yimeng Wang,
*The weighted union-set conjecture is false* (`arXiv:2609.25101v1`), under standard Lean axioms.
Starting from a singleton family on a one-point ground set, it iterates the rare-coordinate
extension while cloning all earlier stages onto the enlarged ambient ground set, transports
generation labelings across each extension step, constructs admissible set weights whose maximum
normalized coordinate marginal is bounded by `1 / m + (m - 1) / (m * r)`, deduces the existence of
real-valued and integer-valued admissible weights with arbitrarily small maximum coordinate
marginal, and refutes `WeightedUnionSetConjecture`.

## Main declarations

* **General blow-up and concrete rare-extension chain steps**:
  `blowupExtendChain`, `blowupExtendChain_def`,
  `blowupExtendChain_castSucc`, `blowupExtendChain_last`,
  `monotone_blowupExtendChain`, `blowupExtendChain_nonempty`,
  `empty_notMem_blowupExtendChain`, `supClosed_blowupExtendChain`,
  `coordFreq_blowupExtendChain_castSucc_of_mem_block`,
  `coordFreq_blowupExtendChain_castSucc_of_mem_aux`,
  `extendChain`, `extendChain_def`, `extendChain_castSucc`,
  `extendChain_last`, `monotone_extendChain`, `extendChain_nonempty`,
  `empty_notMem_extendChain`, `supClosed_extendChain`,
  `coordFreq_extendChain_castSucc_of_mem_rareCloneBlock`,
  `coordFreq_extendChain_castSucc_of_mem_rareAuxSet`.
* **Transport of generation labelings across an extension**:
  `blowupExtendLabeling`, `blowupExtendLabeling_def`,
  `blowupExtendLabeling_of_mem_block`, `blowupExtendLabeling_of_notMem`,
  `blowupExtendLabeling_of_mem_aux`, `isGenerationLabeling_blowupExtendLabeling`,
  `extendLabeling`, `extendLabeling_def`, `extendLabeling_inl`,
  `extendLabeling_inr`, `extendLabeling_of_mem_rareCloneBlock`,
  `extendLabeling_of_mem_rareAuxSet`, `isGenerationLabeling_extendLabeling`.
* **Recursive ground-set tower and arbitrarily long chains with generation labelings**:
  `IteratedGround`, `instFintypeIteratedGround`,
  `instDecidableEqIteratedGround`, `iteratedGround_zero`,
  `iteratedGround_succ`, `card_iteratedGround_zero`,
  `card_iteratedGround_succ`, `iteratedChain`, `iteratedChain_zero`,
  `iteratedChain_succ`, `iteratedLabeling`, `iteratedLabeling_zero`,
  `iteratedLabeling_succ`, `monotone_iteratedChain`,
  `iteratedChain_nonempty`, `empty_notMem_iteratedChain`,
  `supClosed_iteratedChain`, `isGenerationLabeling_iteratedChain`,
  `exists_nested_unionClosed_chain_isGenerationLabeling`.
* **Quantitative counterexamples, integer-weight scaling, and main refutation**:
  `counterexampleWeight`, `counterexampleWeight_def`,
  `isAdmissibleWeight_counterexampleWeight`, `totalWeight_counterexampleWeight`,
  `maxWeightCoordFreq_counterexampleWeight_le`,
  `exists_isAdmissibleWeight_maxWeightCoordFreq_le`,
  `exists_fin_isAdmissibleWeight_maxWeightCoordFreq_le`,
  `exists_isAdmissibleWeight_maxWeightCoordFreq_lt`,
  `exists_fin_isAdmissibleWeight_maxWeightCoordFreq_lt`,
  `nestedMixtureNatWeight`, `nestedMixtureNatWeight_def`,
  `cast_nestedMixtureNatWeight_eq_mul`, `isAdmissibleWeight_nestedMixtureNatWeight`,
  `weightCoordFreq_nestedMixtureNatWeight`,
  `maxWeightCoordFreq_nestedMixtureNatWeight`,
  `exists_nat_isAdmissibleWeight_maxWeightCoordFreq_lt`,
  `not_weightedUnionSetConjecture`, `not_hasWeightedUnionSetBound_half`,
  `card_iteratedGround_two_one`,
  `maxWeightCoordFreq_counterexampleWeight_two_two_le`,
  `maxWeightCoordFreq_counterexampleWeight_three_three_le`.

## Source correspondence

`main.tex`:

* Section 6:
  `blowupExtendChain`, `monotone_blowupExtendChain`,
  `blowupExtendChain_nonempty`, `empty_notMem_blowupExtendChain`,
  `supClosed_blowupExtendChain`,
  `coordFreq_blowupExtendChain_castSucc_of_mem_block`,
  `coordFreq_blowupExtendChain_castSucc_of_mem_aux`, `extendChain`,
  `monotone_extendChain`, `extendChain_nonempty`,
  `empty_notMem_extendChain`, `supClosed_extendChain`,
  `coordFreq_extendChain_castSucc_of_mem_rareCloneBlock`,
  `coordFreq_extendChain_castSucc_of_mem_rareAuxSet`.
* Section 6: `blowupExtendLabeling`,
  `isGenerationLabeling_blowupExtendLabeling`, `extendLabeling`,
  `extendLabeling_of_mem_rareCloneBlock`, `extendLabeling_of_mem_rareAuxSet`,
  `isGenerationLabeling_extendLabeling`.
* Section 6: `IteratedGround`,
  `card_iteratedGround_zero`, `card_iteratedGround_succ`, `iteratedChain`,
  `iteratedLabeling`, `monotone_iteratedChain`, `iteratedChain_nonempty`,
  `empty_notMem_iteratedChain`, `supClosed_iteratedChain`,
  `isGenerationLabeling_iteratedChain`,
  `exists_nested_unionClosed_chain_isGenerationLabeling`.
* Section 1:
  `counterexampleWeight`, `isAdmissibleWeight_counterexampleWeight`,
  `totalWeight_counterexampleWeight`, `maxWeightCoordFreq_counterexampleWeight_le`,
  `exists_isAdmissibleWeight_maxWeightCoordFreq_le`,
  `exists_fin_isAdmissibleWeight_maxWeightCoordFreq_le`,
  `exists_isAdmissibleWeight_maxWeightCoordFreq_lt`,
  `exists_fin_isAdmissibleWeight_maxWeightCoordFreq_lt`, `nestedMixtureNatWeight`,
  `exists_nat_isAdmissibleWeight_maxWeightCoordFreq_lt`,
  `not_weightedUnionSetConjecture`, `not_hasWeightedUnionSetBound_half`,
  `card_iteratedGround_two_one`,
  `maxWeightCoordFreq_counterexampleWeight_two_two_le`,
  `maxWeightCoordFreq_counterexampleWeight_three_three_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2609_25101

/-! ### 1. Extending a chain without changing earlier coordinate frequencies -/

section BlowupExtendChain

/-- General one-step blow-up extension of a `k`-stage set-family chain `ℱ` on `V` along a block
assignment `B : V → Finset W`, appending a terminal stage `𝒢` on `W`. -/
def blowupExtendChain {V W : Type*} [DecidableEq W] (B : V → Finset W) {k : ℕ}
    (ℱ : Fin k → Finset (Finset V)) (𝒢 : Finset (Finset W)) :
    Fin (k + 1) → Finset (Finset W) :=
  Fin.snoc (fun j : Fin k ↦ blowupFamily B (ℱ j)) 𝒢

/-- Definitional unfolding of `blowupExtendChain`. -/
theorem blowupExtendChain_def {V W : Type*} [DecidableEq W] (B : V → Finset W) {k : ℕ}
    (ℱ : Fin k → Finset (Finset V)) (𝒢 : Finset (Finset W)) :
    blowupExtendChain B ℱ 𝒢 = Fin.snoc (fun j : Fin k ↦ blowupFamily B (ℱ j)) 𝒢 := rfl

@[simp, grind =]
theorem blowupExtendChain_castSucc {V W : Type*} [DecidableEq W] (B : V → Finset W) {k : ℕ}
    (ℱ : Fin k → Finset (Finset V)) (𝒢 : Finset (Finset W)) (j : Fin k) :
    blowupExtendChain B ℱ 𝒢 j.castSucc = blowupFamily B (ℱ j) := by
  rw [blowupExtendChain_def, Fin.snoc_castSucc]

@[simp, grind =]
theorem blowupExtendChain_last {V W : Type*} [DecidableEq W] (B : V → Finset W) {k : ℕ}
    (ℱ : Fin k → Finset (Finset V)) (𝒢 : Finset (Finset W)) :
    blowupExtendChain B ℱ 𝒢 (Fin.last k) = 𝒢 := by
  rw [blowupExtendChain_def, Fin.snoc_last]

/-- Monotonicity of `blowupExtendChain B ℱ 𝒢` when `1 ≤ k`, `ℱ` is monotone, and the blown-up
last stage `blowupFamily B (ℱ (k - 1))` is contained in `𝒢`. -/
theorem monotone_blowupExtendChain {V W : Type*} [DecidableEq W] {B : V → Finset W} {k : ℕ}
    (hk : 1 ≤ k) {ℱ : Fin k → Finset (Finset V)} (hmono : Monotone ℱ) {𝒢 : Finset (Finset W)}
    (hsub : blowupFamily B (ℱ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) ⊆ 𝒢) :
    Monotone (blowupExtendChain B ℱ 𝒢) := by
  intro i₁ i₂
  refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁
  · refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂
    · exact fun _ ↦ Subset.rfl
    · exact fun hj₂ ↦ absurd hj₂ (Fin.castSucc_lt_last j₂).not_ge
  · refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂
    · intro _
      rw [blowupExtendChain_castSucc, blowupExtendChain_last]
      have hj₁_le : j₁ ≤ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
        rw [Fin.le_def]
        exact Nat.le_sub_one_of_lt j₁.2
      exact (blowupFamily_mono (hmono hj₁_le)).trans hsub
    · intro hj₂
      rw [blowupExtendChain_castSucc, blowupExtendChain_castSucc]
      exact blowupFamily_mono (hmono (Fin.castSucc_le_castSucc_iff.mp hj₂))

/-- Nonemptiness of every stage of `blowupExtendChain B ℱ 𝒢` when all stages of `ℱ` and `𝒢` are
nonempty. -/
theorem blowupExtendChain_nonempty {V W : Type*} [DecidableEq W] (B : V → Finset W) {k : ℕ}
    {ℱ : Fin k → Finset (Finset V)} (hne : ∀ j, (ℱ j).Nonempty) {𝒢 : Finset (Finset W)}
    (h𝒢ne : 𝒢.Nonempty) (j : Fin (k + 1)) :
    (blowupExtendChain B ℱ 𝒢 j).Nonempty := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rwa [blowupExtendChain_last]
  · rw [blowupExtendChain_castSucc, blowupFamily_nonempty]
    exact hne i

/-- Empty-freeness of every stage of `blowupExtendChain B ℱ 𝒢` along a coordinate blow-up `B`
when all stages of `ℱ` and `𝒢` omit `∅`. -/
theorem empty_notMem_blowupExtendChain {V W : Type*} [Fintype V] [DecidableEq W]
    {B : V → Finset W} {Y : Finset W} (hB : IsCoordBlowup B Y) {k : ℕ}
    {ℱ : Fin k → Finset (Finset V)} (hempty : ∀ j, ∅ ∉ ℱ j) {𝒢 : Finset (Finset W)}
    (h𝒢empty : ∅ ∉ 𝒢) (j : Fin (k + 1)) :
    ∅ ∉ blowupExtendChain B ℱ 𝒢 j := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rwa [blowupExtendChain_last]
  · rw [blowupExtendChain_castSucc, hB.empty_mem_blowupFamily_iff]
    exact hempty i

/-- Binary union-closure of every stage of `blowupExtendChain B ℱ 𝒢` when all stages of `ℱ` and
`𝒢` are union-closed. -/
theorem supClosed_blowupExtendChain {V W : Type*} [DecidableEq V] [DecidableEq W]
    (B : V → Finset W) {k : ℕ} {ℱ : Fin k → Finset (Finset V)}
    (huc : ∀ j, SupClosed (ℱ j : Set (Finset V))) {𝒢 : Finset (Finset W)}
    (h𝒢uc : SupClosed (𝒢 : Set (Finset W))) (j : Fin (k + 1)) :
    SupClosed (blowupExtendChain B ℱ 𝒢 j : Set (Finset W)) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rwa [blowupExtendChain_last]
  · rw [blowupExtendChain_castSucc]
    exact supClosed_blowupFamily (huc i)

/-- At every cloned earlier stage `j.castSucc`, any copy `y ∈ B v` of `v` under a coordinate
blow-up `B` has the same normalized coordinate frequency in `blowupExtendChain B ℱ 𝒢` as `v` has
in `ℱ j`. -/
theorem coordFreq_blowupExtendChain_castSucc_of_mem_block {V W : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq W] {B : V → Finset W} {Y : Finset W} (hB : IsCoordBlowup B Y)
    {k : ℕ} (ℱ : Fin k → Finset (Finset V)) (𝒢 : Finset (Finset W)) (j : Fin k) {v : V} {y : W}
    (hy : y ∈ B v) :
    coordFreq (blowupExtendChain B ℱ 𝒢 j.castSucc) y = coordFreq (ℱ j) v := by
  rw [blowupExtendChain_castSucc, hB.coordFreq_blowupFamily_of_mem_block (ℱ j) hy]

/-- At every cloned earlier stage `j.castSucc`, any coordinate `z` in an auxiliary set `X`
disjoint from `Y` has normalized coordinate frequency `0` in `blowupExtendChain B ℱ 𝒢`. -/
theorem coordFreq_blowupExtendChain_castSucc_of_mem_aux {V W : Type*} [Fintype V] [DecidableEq W]
    {B : V → Finset W} {Y X : Finset W} (hdisj : Disjoint Y X) (hB : IsCoordBlowup B Y) {k : ℕ}
    (ℱ : Fin k → Finset (Finset V)) (𝒢 : Finset (Finset W)) (j : Fin k) {z : W} (hz : z ∈ X) :
    coordFreq (blowupExtendChain B ℱ 𝒢 j.castSucc) z = 0 := by
  rw [blowupExtendChain_castSucc]
  exact hB.coordFreq_blowupFamily_eq_zero_of_notMem (ℱ j) (disjoint_right.mp hdisj hz)

end BlowupExtendChain

section ExtendChain

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Concrete one-step chain extension on `RareExtGround V r`: clones each stage `ℱ j` (`j : Fin k`)
via `rareCloneFamily r` and appends `rareExtension r` applied to the final stage `ℱ (k - 1)`. -/
def extendChain (r : ℕ) {k : ℕ} (hk : 1 ≤ k) (ℱ : Fin k → Finset (Finset V)) :
    Fin (k + 1) → Finset (Finset (RareExtGround V r)) :=
  Fin.snoc (fun j : Fin k ↦ rareCloneFamily r (ℱ j))
    (rareExtension r (ℱ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩))

/-- Definitional unfolding of `extendChain`. -/
theorem extendChain_def (r : ℕ) {k : ℕ} (hk : 1 ≤ k) (ℱ : Fin k → Finset (Finset V)) :
    extendChain r hk ℱ =
      Fin.snoc (fun j : Fin k ↦ rareCloneFamily r (ℱ j))
        (rareExtension r (ℱ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) := rfl

@[simp, grind =]
theorem extendChain_castSucc (r : ℕ) {k : ℕ} (hk : 1 ≤ k) (ℱ : Fin k → Finset (Finset V))
    (j : Fin k) :
    extendChain r hk ℱ j.castSucc = rareCloneFamily r (ℱ j) := by
  rw [extendChain_def, Fin.snoc_castSucc]

@[simp, grind =]
theorem extendChain_last (r : ℕ) {k : ℕ} (hk : 1 ≤ k) (ℱ : Fin k → Finset (Finset V)) :
    extendChain r hk ℱ (Fin.last k) =
      rareExtension r (ℱ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) := by
  rw [extendChain_def, Fin.snoc_last]

private lemma extendChain_eq_blowupExtendChain (r : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Fin k → Finset (Finset V)) :
    extendChain r hk ℱ =
      blowupExtendChain (rareCloneBlock V r) ℱ
        (rareExtension r (ℱ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) := by
  ext i : 1
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [extendChain_last, blowupExtendChain_last]
  · rw [extendChain_castSucc, blowupExtendChain_castSucc, rareCloneFamily_eq_blowupFamily]

/-- Extending a monotone `k`-stage chain `ℱ` via `extendChain r hk ℱ` preserves monotonicity. -/
theorem monotone_extendChain (r : ℕ) {k : ℕ} (hk : 1 ≤ k) {ℱ : Fin k → Finset (Finset V)}
    (hmono : Monotone ℱ) :
    Monotone (extendChain r hk ℱ) := by
  rw [extendChain_eq_blowupExtendChain]
  refine monotone_blowupExtendChain hk hmono ?_
  rw [← rareCloneFamily_eq_blowupFamily]
  exact rareCloneFamily_subset_rareExtension r _

/-- If every stage of `ℱ` is nonempty, then every stage of `extendChain r hk ℱ` is nonempty. -/
theorem extendChain_nonempty (r : ℕ) {k : ℕ} (hk : 1 ≤ k) {ℱ : Fin k → Finset (Finset V)}
    (hne : ∀ j, (ℱ j).Nonempty) :
    ∀ j : Fin (k + 1), (extendChain r hk ℱ j).Nonempty := by
  rw [extendChain_eq_blowupExtendChain]
  exact blowupExtendChain_nonempty _ hne (rareExtension_nonempty (hne _))

/-- For `2 ≤ r`, if every stage of `ℱ` omits `∅`, then every stage of `extendChain r hk ℱ` omits
`∅`. -/
theorem empty_notMem_extendChain {r : ℕ} (hr : 2 ≤ r) {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Fin k → Finset (Finset V)} (hempty : ∀ j, ∅ ∉ ℱ j) :
    ∀ j : Fin (k + 1), ∅ ∉ extendChain r hk ℱ j := by
  rw [extendChain_eq_blowupExtendChain]
  exact empty_notMem_blowupExtendChain (isCoordBlowup_rareCloneBlock hr) hempty
    (empty_notMem_rareExtension hr (hempty _))

/-- If every stage of `ℱ` is union-closed, then every stage of `extendChain r hk ℱ` is
union-closed. -/
theorem supClosed_extendChain (r : ℕ) {k : ℕ} (hk : 1 ≤ k) {ℱ : Fin k → Finset (Finset V)}
    (huc : ∀ j, SupClosed (ℱ j : Set (Finset V))) :
    ∀ j : Fin (k + 1), SupClosed (extendChain r hk ℱ j : Set (Finset (RareExtGround V r))) := by
  rw [extendChain_eq_blowupExtendChain]
  exact supClosed_blowupExtendChain _ huc (supClosed_rareExtension r _)

/-- For `2 ≤ r`, any cloned copy `y ∈ rareCloneBlock V r v` of `v : V` has the same coordinate
frequency at earlier stage `j.castSucc` of `extendChain r hk ℱ` as `v` has in `ℱ j`. -/
theorem coordFreq_extendChain_castSucc_of_mem_rareCloneBlock {r : ℕ} (hr : 2 ≤ r) {k : ℕ}
    (hk : 1 ≤ k) (ℱ : Fin k → Finset (Finset V)) (j : Fin k) {v : V} {y : RareExtGround V r}
    (hy : y ∈ rareCloneBlock V r v) :
    coordFreq (extendChain r hk ℱ j.castSucc) y = coordFreq (ℱ j) v := by
  rw [extendChain_eq_blowupExtendChain]
  exact coordFreq_blowupExtendChain_castSucc_of_mem_block (isCoordBlowup_rareCloneBlock hr) ℱ _
    j hy

/-- For `2 ≤ r`, any newly introduced coordinate `z ∈ rareAuxSet V r` has coordinate frequency `0`
at every earlier stage `j.castSucc` of `extendChain r hk ℱ`. -/
theorem coordFreq_extendChain_castSucc_of_mem_rareAuxSet {r : ℕ} (hr : 2 ≤ r) {k : ℕ}
    (hk : 1 ≤ k) (ℱ : Fin k → Finset (Finset V)) (j : Fin k) {z : RareExtGround V r}
    (hz : z ∈ rareAuxSet V r) :
    coordFreq (extendChain r hk ℱ j.castSucc) z = 0 := by
  rw [extendChain_eq_blowupExtendChain]
  exact coordFreq_blowupExtendChain_castSucc_of_mem_aux (disjoint_rareInheritedSet_rareAuxSet V r)
    (isCoordBlowup_rareCloneBlock hr) ℱ _ j hz

end ExtendChain

/-! ### 2. Generation labels survive an extension -/

section BlowupExtendLabeling

/-- General one-step extension of a generation labeling `b : V → Fin k` along a coordinate blow-up
`hB : IsCoordBlowup B Y`, assigning `(b v).castSucc` to elements of `B v ⊆ Y` (via unique ancestor
selection) and `Fin.last k` outside `Y`. -/
noncomputable def blowupExtendLabeling {V W : Type*} [Fintype V] [DecidableEq W]
    {B : V → Finset W} {Y : Finset W} (hB : IsCoordBlowup B Y) {k : ℕ} (b : V → Fin k)
    (w : W) : Fin (k + 1) :=
  if hw : w ∈ Y then (b (hB.existsUnique_mem_block hw).choose).castSucc else Fin.last k

/-- Definitional unfolding of `blowupExtendLabeling`. -/
theorem blowupExtendLabeling_def {V W : Type*} [Fintype V] [DecidableEq W]
    {B : V → Finset W} {Y : Finset W} (hB : IsCoordBlowup B Y) {k : ℕ} (b : V → Fin k)
    (w : W) :
    blowupExtendLabeling hB b w =
      if hw : w ∈ Y then (b (hB.existsUnique_mem_block hw).choose).castSucc else Fin.last k := rfl

/-- On each block `B v` of a coordinate blow-up `hB : IsCoordBlowup B Y`,
`blowupExtendLabeling hB b` evaluates to `(b v).castSucc`. -/
theorem blowupExtendLabeling_of_mem_block {V W : Type*} [Fintype V] [DecidableEq W]
    {B : V → Finset W} {Y : Finset W} (hB : IsCoordBlowup B Y) {k : ℕ} (b : V → Fin k) {v : V}
    {y : W} (hy : y ∈ B v) :
    blowupExtendLabeling hB b y = (b v).castSucc := by
  have hyY : y ∈ Y := by
    rw [← (isCoordBlowup_iff.mp hB).2.2, mem_biUnion]
    exact ⟨v, mem_univ v, hy⟩
  rw [blowupExtendLabeling_def]
  simp only [hyY, ↓reduceDIte]
  have hv : v = (hB.existsUnique_mem_block hyY).choose :=
    (hB.existsUnique_mem_block hyY).choose_spec.2 v hy
  rw [← hv]

/-- Outside `Y`, `blowupExtendLabeling hB b` assigns the new generation label `Fin.last k`. -/
theorem blowupExtendLabeling_of_notMem {V W : Type*} [Fintype V] [DecidableEq W]
    {B : V → Finset W} {Y : Finset W} (hB : IsCoordBlowup B Y) {k : ℕ} (b : V → Fin k) {z : W}
    (hz : z ∉ Y) :
    blowupExtendLabeling hB b z = Fin.last k := by
  rw [blowupExtendLabeling_def]
  simp only [hz, ↓reduceDIte]

/-- On any auxiliary set `X` disjoint from `Y`, `blowupExtendLabeling hB b` evaluates to
`Fin.last k`. -/
theorem blowupExtendLabeling_of_mem_aux {V W : Type*} [Fintype V] [DecidableEq W]
    {B : V → Finset W} {Y X : Finset W} (hdisj : Disjoint Y X) (hB : IsCoordBlowup B Y) {k : ℕ}
    (b : V → Fin k) {z : W} (hz : z ∈ X) :
    blowupExtendLabeling hB b z = Fin.last k :=
  blowupExtendLabeling_of_notMem hB b (disjoint_right.mp hdisj hz)

/-- Transport of generation labelings across a general blow-up extension: if `b` satisfies
`IsGenerationLabeling r ℱ b` and every inherited coordinate `y ∈ Y` has frequency at most `1 / r`
in the terminal family `𝒢`, then `blowupExtendLabeling hB b` satisfies
`IsGenerationLabeling r (blowupExtendChain B ℱ 𝒢) (blowupExtendLabeling hB b)`. -/
theorem isGenerationLabeling_blowupExtendLabeling {V W : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq W] {B : V → Finset W} {Y : Finset W} (hB : IsCoordBlowup B Y) {r k : ℕ}
    {ℱ : Fin k → Finset (Finset V)} {b : V → Fin k} (hb : IsGenerationLabeling r ℱ b)
    {𝒢 : Finset (Finset W)} (h𝒢freq : ∀ y ∈ Y, coordFreq 𝒢 y ≤ 1 / (r : ℝ)) :
    IsGenerationLabeling r (blowupExtendChain B ℱ 𝒢) (blowupExtendLabeling hB b) := by
  rw [isGenerationLabeling_iff]
  intro w
  by_cases hw : w ∈ Y
  · let v : V := (hB.existsUnique_mem_block hw).choose
    have hwv : w ∈ B v := (hB.existsUnique_mem_block hw).choose_spec.1
    rw [blowupExtendLabeling_of_mem_block hB b hwv]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · refine Fin.lastCases (fun hlast ↦ absurd hlast (Fin.castSucc_lt_last (b v)).not_gt)
        (fun i hi ↦ ?_) j hj
      rw [coordFreq_blowupExtendChain_castSucc_of_mem_block hB ℱ 𝒢 i hwv]
      exact hb.coordFreq_eq_zero_of_lt (Fin.castSucc_lt_castSucc_iff.mp hi)
    · refine Fin.lastCases (fun _ ↦ ?_) (fun i hi ↦ ?_) j hj
      · rw [blowupExtendChain_last]
        exact h𝒢freq w hw
      · rw [coordFreq_blowupExtendChain_castSucc_of_mem_block hB ℱ 𝒢 i hwv]
        exact hb.coordFreq_le_of_gt (Fin.castSucc_lt_castSucc_iff.mp hi)
  · rw [blowupExtendLabeling_of_notMem hB b hw]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ absurd hj (Fin.le_last j).not_gt⟩
    refine Fin.lastCases (fun hlast ↦ absurd hlast (lt_irrefl _)) (fun i _ ↦ ?_) j hj
    rw [blowupExtendChain_castSucc]
    exact hB.coordFreq_blowupFamily_eq_zero_of_notMem (ℱ i) hw

end BlowupExtendLabeling

section ExtendLabeling

/-- Concrete computable extension of a generation labeling `b : V → Fin k` to
`RareExtGround V r → Fin (k + 1)`, assigning `(b p.1).castSucc` to each inherited clone `Sum.inl p`
and `Fin.last k` to each newly adjoined coordinate `Sum.inr q`. -/
def extendLabeling (V : Type*) [Fintype V] (r : ℕ) {k : ℕ} (b : V → Fin k) :
    RareExtGround V r → Fin (k + 1) :=
  Sum.elim (fun p ↦ (b p.1).castSucc) (fun _ ↦ Fin.last k)

/-- Definitional unfolding of `extendLabeling`. -/
theorem extendLabeling_def (V : Type*) [Fintype V] (r : ℕ) {k : ℕ} (b : V → Fin k) :
    extendLabeling V r b = Sum.elim (fun p ↦ (b p.1).castSucc) (fun _ ↦ Fin.last k) := rfl

@[simp, grind =]
theorem extendLabeling_inl (V : Type*) [Fintype V] (r : ℕ) {k : ℕ} (b : V → Fin k)
    (p : V × Fin r × Fin (rareParamT (Fintype.card V) r)) :
    extendLabeling V r b (Sum.inl p) = (b p.1).castSucc := rfl

@[simp, grind =]
theorem extendLabeling_inr (V : Type*) [Fintype V] (r : ℕ) {k : ℕ} (b : V → Fin k)
    (q : Fin r × Fin (principalAuxSize (Fintype.card V) (rareParamT (Fintype.card V) r))) :
    extendLabeling V r b (Sum.inr q) = Fin.last k := rfl

/-- On every copy `y ∈ rareCloneBlock V r v` of `v : V`, `extendLabeling V r b y` equals
`(b v).castSucc`. -/
theorem extendLabeling_of_mem_rareCloneBlock {V : Type*} [Fintype V] {r k : ℕ}
    (b : V → Fin k) {v : V} {y : RareExtGround V r} (hy : y ∈ rareCloneBlock V r v) :
    extendLabeling V r b y = (b v).castSucc := by
  obtain ⟨p, rfl, rfl⟩ := mem_rareCloneBlock.mp hy
  exact extendLabeling_inl V r b p

/-- On every new auxiliary coordinate `z ∈ rareAuxSet V r`, `extendLabeling V r b z` equals
`Fin.last k`. -/
theorem extendLabeling_of_mem_rareAuxSet {V : Type*} [Fintype V] {r k : ℕ}
    (b : V → Fin k) {z : RareExtGround V r} (hz : z ∈ rareAuxSet V r) :
    extendLabeling V r b z = Fin.last k := by
  obtain ⟨q, rfl⟩ := mem_rareAuxSet.mp hz
  exact extendLabeling_inr V r b q

private lemma extendLabeling_eq_blowupExtendLabeling {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {k : ℕ} (b : V → Fin k) :
    extendLabeling V r b = blowupExtendLabeling (isCoordBlowup_rareCloneBlock hr) b := by
  ext w
  rcases w with p | q
  · have hp : (Sum.inl p : RareExtGround V r) ∈ rareCloneBlock V r p.1 :=
      mem_rareCloneBlock.mpr ⟨p, rfl, rfl⟩
    rw [extendLabeling_of_mem_rareCloneBlock b hp,
      blowupExtendLabeling_of_mem_block (isCoordBlowup_rareCloneBlock hr) b hp]
  · have hq : (Sum.inr q : RareExtGround V r) ∈ rareAuxSet V r :=
      mem_rareAuxSet.mpr ⟨q, rfl⟩
    rw [extendLabeling_of_mem_rareAuxSet b hq,
      blowupExtendLabeling_of_mem_aux (disjoint_rareInheritedSet_rareAuxSet V r)
        (isCoordBlowup_rareCloneBlock hr) b hq]

/-- Generation labelings survive `extendChain`: if `2 ≤ r`, `1 ≤ k`, every stage of `ℱ` is
empty-free and union-closed, and `IsGenerationLabeling r ℱ b` holds, then
`IsGenerationLabeling r (extendChain r hk ℱ) (extendLabeling V r b)` holds. -/
theorem isGenerationLabeling_extendLabeling {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {k : ℕ} (hk : 1 ≤ k) {ℱ : Fin k → Finset (Finset V)}
    (hempty : ∀ j, ∅ ∉ ℱ j) (huc : ∀ j, SupClosed (ℱ j : Set (Finset V)))
    {b : V → Fin k} (hb : IsGenerationLabeling r ℱ b) :
    IsGenerationLabeling r (extendChain r hk ℱ) (extendLabeling V r b) := by
  rw [extendChain_eq_blowupExtendChain, extendLabeling_eq_blowupExtendLabeling hr]
  exact isGenerationLabeling_blowupExtendLabeling (isCoordBlowup_rareCloneBlock hr) hb
    fun _ hy ↦ coordFreq_rareExtension_le hr (hempty _) (huc _) hy

end ExtendLabeling

/-! ### 3. Recursive ground-set tower and arbitrarily long chains with generation labelings -/

section IteratedTower

/-- Recursive finite ground-set tower obtained by starting at `Fin 1` at depth `0` and iterating
`V ↦ RareExtGround V r` `d` times. -/
def IteratedGround (r d : ℕ) : Type :=
  (Nat.rec (motive := fun _ ↦ Σ' (V : Type), Fintype V × DecidableEq V)
    ⟨Fin 1, inferInstance, inferInstance⟩
    (fun _ prev ↦
      let _ : Fintype prev.1 := prev.2.1
      let _ : DecidableEq prev.1 := prev.2.2
      ⟨RareExtGround prev.1 r, inferInstance, inferInstance⟩)
    d).1

/-- Computable `Fintype` instance on `IteratedGround r d`. -/
instance instFintypeIteratedGround (r d : ℕ) : Fintype (IteratedGround r d) :=
  (Nat.rec (motive := fun _ ↦ Σ' (V : Type), Fintype V × DecidableEq V)
    ⟨Fin 1, inferInstance, inferInstance⟩
    (fun _ prev ↦
      let _ : Fintype prev.1 := prev.2.1
      let _ : DecidableEq prev.1 := prev.2.2
      ⟨RareExtGround prev.1 r, inferInstance, inferInstance⟩)
    d).2.1

/-- Computable `DecidableEq` instance on `IteratedGround r d`. -/
instance instDecidableEqIteratedGround (r d : ℕ) : DecidableEq (IteratedGround r d) :=
  (Nat.rec (motive := fun _ ↦ Σ' (V : Type), Fintype V × DecidableEq V)
    ⟨Fin 1, inferInstance, inferInstance⟩
    (fun _ prev ↦
      let _ : Fintype prev.1 := prev.2.1
      let _ : DecidableEq prev.1 := prev.2.2
      ⟨RareExtGround prev.1 r, inferInstance, inferInstance⟩)
    d).2.2

/-- Base-step unfolding of `IteratedGround`: `IteratedGround r 0 = Fin 1`. -/
theorem iteratedGround_zero (r : ℕ) : IteratedGround r 0 = Fin 1 := rfl

/-- Successor-step unfolding of `IteratedGround`:
`IteratedGround r (d + 1) = RareExtGround (IteratedGround r d) r`. -/
theorem iteratedGround_succ (r d : ℕ) :
    IteratedGround r (d + 1) = RareExtGround (IteratedGround r d) r := rfl

/-- At depth `0`, `IteratedGround r 0` has cardinality `1`. -/
@[simp]
theorem card_iteratedGround_zero (r : ℕ) : Fintype.card (IteratedGround r 0) = 1 :=
  Fintype.card_fin 1

/-- Ground-set size recurrence `n_{d + 1} = r * (2 * n_d + 1) * (n_d + r + 3)` for
`IteratedGround r`. -/
theorem card_iteratedGround_succ (r d : ℕ) :
    Fintype.card (IteratedGround r (d + 1)) =
      r * (2 * Fintype.card (IteratedGround r d) + 1) *
        (Fintype.card (IteratedGround r d) + r + 3) :=
  card_rareExtGround (IteratedGround r d) r

/-- Computable `(d + 1)`-stage nested chain of set families on `IteratedGround r d`, initialized
at `{{0}}` on `Fin 1` and extended at each step by `extendChain`. -/
def iteratedChain (r : ℕ) : (d : ℕ) → Fin (d + 1) → Finset (Finset (IteratedGround r d))
  | 0 => fun _ ↦ {{(0 : Fin 1)}}
  | d + 1 => extendChain (V := IteratedGround r d) r (Nat.le_add_left 1 d) (iteratedChain r d)

@[simp, grind =]
theorem iteratedChain_zero (r : ℕ) (j : Fin 1) :
    iteratedChain r 0 j = {{(0 : Fin 1)}} := rfl

/-- Successor-step equation for `iteratedChain`. -/
theorem iteratedChain_succ (r d : ℕ) :
    iteratedChain r (d + 1) =
      extendChain (V := IteratedGround r d) r (Nat.le_add_left 1 d) (iteratedChain r d) := rfl

/-- Computable generation labeling `IteratedGround r d → Fin (d + 1)` paired with
`iteratedChain r d`, initialized at `0` on `Fin 1` and extended at each step by
`extendLabeling`. -/
def iteratedLabeling (r : ℕ) : (d : ℕ) → IteratedGround r d → Fin (d + 1)
  | 0 => fun _ ↦ 0
  | d + 1 => extendLabeling (IteratedGround r d) r (iteratedLabeling r d)

@[simp, grind =]
theorem iteratedLabeling_zero (r : ℕ) (x : IteratedGround r 0) :
    iteratedLabeling r 0 x = 0 := rfl

/-- Successor-step equation for `iteratedLabeling`. -/
theorem iteratedLabeling_succ (r d : ℕ) :
    iteratedLabeling r (d + 1) =
      extendLabeling (IteratedGround r d) r (iteratedLabeling r d) := rfl

/-- At every depth `d`, `iteratedChain r d` is monotone with respect to stage inclusion. -/
theorem monotone_iteratedChain (r d : ℕ) : Monotone (iteratedChain r d) := by
  induction d with
  | zero =>
    intro i j _
    rw [iteratedChain_zero, iteratedChain_zero]
  | succ d ih =>
    rw [iteratedChain_succ]
    exact monotone_extendChain (V := IteratedGround r d) r (Nat.le_add_left 1 d) ih

/-- Every stage of `iteratedChain r d` is nonempty. -/
theorem iteratedChain_nonempty (r d : ℕ) :
    ∀ j : Fin (d + 1), (iteratedChain r d j).Nonempty := by
  induction d with
  | zero =>
    intro j
    rw [iteratedChain_zero]
    exact singleton_nonempty _
  | succ d ih =>
    rw [iteratedChain_succ]
    exact extendChain_nonempty (V := IteratedGround r d) r (Nat.le_add_left 1 d) ih

/-- For `2 ≤ r`, every stage of `iteratedChain r d` omits the empty set `∅`. -/
theorem empty_notMem_iteratedChain {r : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    ∀ j : Fin (d + 1), ∅ ∉ iteratedChain r d j := by
  induction d with
  | zero =>
    intro j
    rw [iteratedChain_zero, mem_singleton]
    exact fun h ↦ notMem_empty (0 : Fin 1) (h ▸ mem_singleton_self 0)
  | succ d ih =>
    rw [iteratedChain_succ]
    exact empty_notMem_extendChain (V := IteratedGround r d) hr (Nat.le_add_left 1 d) ih

/-- Every stage of `iteratedChain r d` is closed under binary set unions. -/
theorem supClosed_iteratedChain (r d : ℕ) :
    ∀ j : Fin (d + 1), SupClosed (iteratedChain r d j : Set (Finset (IteratedGround r d))) := by
  induction d with
  | zero =>
    intro j
    rw [iteratedChain_zero, supClosed_coe_iff]
    intro A hA B hB
    rw [mem_singleton] at hA hB ⊢
    rw [hA, hB, union_idempotent]
  | succ d ih =>
    rw [iteratedChain_succ]
    exact supClosed_extendChain (V := IteratedGround r d) r (Nat.le_add_left 1 d) ih

/-- For `2 ≤ r`, `iteratedLabeling r d` is a generation labeling of parameter `r` for
`iteratedChain r d`. -/
theorem isGenerationLabeling_iteratedChain {r : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    IsGenerationLabeling r (iteratedChain r d) (iteratedLabeling r d) := by
  induction d with
  | zero =>
    rw [isGenerationLabeling_iff]
    intro x
    rw [iteratedLabeling_zero]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [Fin.lt_def] at hj; omega
    · rw [Fin.lt_def] at hj; omega
  | succ d ih =>
    rw [iteratedChain_succ, iteratedLabeling_succ]
    exact isGenerationLabeling_extendLabeling (V := IteratedGround r d) hr (Nat.le_add_left 1 d)
      (empty_notMem_iteratedChain hr d) (supClosed_iteratedChain r d) ih

/-- For every `2 ≤ r` and `1 ≤ m`, there exist a finite ground type `V`, a monotone `m`-stage
chain `ℱ : Fin m → Finset (Finset V)` of nonempty, empty-free, union-closed set families on `V`,
and a generation labeling `b : V → Fin m` satisfying `IsGenerationLabeling r ℱ b`. -/
theorem exists_nested_unionClosed_chain_isGenerationLabeling {r m : ℕ} (hr : 2 ≤ r)
    (hm : 1 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (ℱ : Fin m → Finset (Finset V))
      (b : V → Fin m),
      Monotone ℱ ∧ (∀ j, (ℱ j).Nonempty) ∧ (∀ j, ∅ ∉ ℱ j) ∧
        (∀ j, SupClosed (ℱ j : Set (Finset V))) ∧ IsGenerationLabeling r ℱ b := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  exact ⟨IteratedGround r d, inferInstance, inferInstance, iteratedChain r d,
    iteratedLabeling r d, monotone_iteratedChain r d, iteratedChain_nonempty r d,
    empty_notMem_iteratedChain hr d, supClosed_iteratedChain r d,
    isGenerationLabeling_iteratedChain hr d⟩

end IteratedTower

/-! ### 4. Quantitative counterexample, small marginals, integer scaling, and main refutation -/

section EquivTransport

private def transportWeight {α β : Type*} (e : α ≃ β) (w : Finset α → ℝ) (B : Finset β) : ℝ :=
  w (B.map e.symm.toEmbedding)

private lemma map_symm_map_eq {α β : Type*} (e : α ≃ β) (A : Finset α) :
    (A.map e.toEmbedding).map e.symm.toEmbedding = A := by
  ext x; simp

private lemma isAdmissibleWeight_transportWeight {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {w : Finset α → ℝ} (hw : IsAdmissibleWeight w) :
    IsAdmissibleWeight (transportWeight e w) := by
  rw [isAdmissibleWeight_iff]
  refine ⟨fun B ↦ hw.nonneg _, ?_, ?_, fun B₁ B₂ ↦ ?_⟩
  · obtain ⟨A, hA⟩ := hw.exists_ne_zero
    exact ⟨A.map e.toEmbedding, by simpa [transportWeight, map_symm_map_eq] using hA⟩
  · simpa [transportWeight] using hw.map_empty
  · simpa [transportWeight, map_union] using
      hw.min_le_union (B₁.map e.symm.toEmbedding) (B₂.map e.symm.toEmbedding)

private lemma totalWeight_transportWeight {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (w : Finset α → ℝ) :
    totalWeight (transportWeight e w) = totalWeight w := by
  rw [totalWeight_def, totalWeight_def]
  let E : Finset β ≃ Finset α :=
    { toFun := fun B ↦ B.map e.symm.toEmbedding
      invFun := fun A ↦ A.map e.toEmbedding
      left_inv := fun B ↦ by ext y; simp
      right_inv := map_symm_map_eq e }
  exact Fintype.sum_equiv E (transportWeight e w) w fun _ ↦ rfl

private lemma weightCoordFreq_transportWeight {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (w : Finset α → ℝ) (x : α) :
    weightCoordFreq (transportWeight e w) (e x) = weightCoordFreq w x := by
  rw [weightCoordFreq_def, weightCoordFreq_def, totalWeight_transportWeight]
  congr 1
  refine sum_bij (fun B _ ↦ B.map e.symm.toEmbedding) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro B hB
    rw [mem_filter] at hB ⊢
    refine ⟨mem_univ _, ?_⟩
    have hx : e.symm.toEmbedding (e x) = x := e.symm_apply_apply x
    rw [← hx]
    exact (mem_map' e.symm.toEmbedding).mpr hB.2
  · intro B₁ _ B₂ _ hEq
    calc
      B₁ = (B₁.map e.symm.toEmbedding).map e.toEmbedding := by ext y; simp
      _ = (B₂.map e.symm.toEmbedding).map e.toEmbedding := by rw [hEq]
      _ = B₂ := by ext y; simp
  · intro A hA
    rw [mem_filter] at hA
    exact ⟨A.map e.toEmbedding, mem_filter.mpr ⟨mem_univ _, (mem_map' e.toEmbedding).mpr hA.2⟩,
      map_symm_map_eq e A⟩

private lemma maxWeightCoordFreq_transportWeight {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {w : Finset α → ℝ} (hw : IsAdmissibleWeight w) :
    maxWeightCoordFreq (transportWeight e w) = maxWeightCoordFreq w := by
  have hw' := isAdmissibleWeight_transportWeight e hw
  refine le_antisymm ?_ ?_
  · rw [hw'.maxWeightCoordFreq_le_iff]
    intro y
    have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
    rw [hy, weightCoordFreq_transportWeight]
    exact hw.weightCoordFreq_le_maxWeightCoordFreq (e.symm y)
  · rw [hw.maxWeightCoordFreq_le_iff]
    intro x
    rw [← weightCoordFreq_transportWeight e w x]
    exact hw'.weightCoordFreq_le_maxWeightCoordFreq (e x)

end EquivTransport

section CounterexampleAndMainTheorems

/-- Explicit `m`-stage nested-mixture weight on `IteratedGround r (m - 1)` built from
`iteratedChain r (m - 1)`. -/
noncomputable def counterexampleWeight (r m : ℕ) (hm : 1 ≤ m) :
    Finset (IteratedGround r (m - 1)) → ℝ :=
  nestedMixtureWeight (fun j : Fin m ↦
    iteratedChain r (m - 1) (j.cast (Nat.sub_add_cancel hm).symm))

/-- Definitional unfolding of `counterexampleWeight`. -/
theorem counterexampleWeight_def (r m : ℕ) (hm : 1 ≤ m) :
    counterexampleWeight r m hm =
      nestedMixtureWeight (fun j : Fin m ↦
        iteratedChain r (m - 1) (j.cast (Nat.sub_add_cancel hm).symm)) := rfl

private lemma monotone_cast_iteratedChain (r m : ℕ) (hm : 1 ≤ m) :
    Monotone (fun j : Fin m ↦
      iteratedChain r (m - 1) (j.cast (Nat.sub_add_cancel hm).symm)) :=
  fun _ _ hij ↦ monotone_iteratedChain r (m - 1)
    (Fin.le_def.mpr (by rw [Fin.val_cast, Fin.val_cast]; exact Fin.le_def.mp hij))

/-- For `2 ≤ r` and `1 ≤ m`, `counterexampleWeight r m hm` is an admissible set weight. -/
theorem isAdmissibleWeight_counterexampleWeight {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) :
    IsAdmissibleWeight (counterexampleWeight r m hm) := by
  rw [counterexampleWeight_def]
  exact isAdmissibleWeight_nestedMixtureWeight hm (monotone_cast_iteratedChain r m hm)
    (fun j ↦ iteratedChain_nonempty r (m - 1) _)
    (fun j ↦ empty_notMem_iteratedChain hr (m - 1) _)
    (fun j ↦ supClosed_iteratedChain r (m - 1) _)

/-- For `1 ≤ m`, `counterexampleWeight r m hm` has total weight `1`. -/
theorem totalWeight_counterexampleWeight (r : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    totalWeight (counterexampleWeight r m hm) = 1 := by
  rw [counterexampleWeight_def]
  exact totalWeight_nestedMixtureWeight hm fun _ ↦ iteratedChain_nonempty r (m - 1) _

/-- Quantitative marginal bound: for `2 ≤ r` and `1 ≤ m`, the maximum normalized coordinate
marginal of `counterexampleWeight r m hm` is at most `1 / m + (m - 1) / (m * r)`. -/
theorem maxWeightCoordFreq_counterexampleWeight_le {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) :
    maxWeightCoordFreq (counterexampleWeight r m hm) ≤
      1 / (m : ℝ) + ((m : ℝ) - 1) / ((m : ℝ) * (r : ℝ)) := by
  rw [counterexampleWeight_def]
  have hgen : IsGenerationLabeling r
      (fun j : Fin m ↦ iteratedChain r (m - 1) (j.cast (Nat.sub_add_cancel hm).symm))
      (fun x ↦ (iteratedLabeling r (m - 1) x).cast (Nat.sub_add_cancel hm)) := by
    rw [isGenerationLabeling_iff]
    intro x
    have hx := isGenerationLabeling_iteratedChain hr (m - 1)
    refine ⟨fun j hj ↦ hx.coordFreq_eq_zero_of_lt
        (Fin.lt_def.mpr (by rw [Fin.val_cast]; exact Fin.lt_def.mp hj)),
      fun j hj ↦ hx.coordFreq_le_of_gt
        (Fin.lt_def.mpr (by rw [Fin.val_cast]; exact Fin.lt_def.mp hj))⟩
  exact maxWeightCoordFreq_nestedMixtureWeight_le hm hr (monotone_cast_iteratedChain r m hm)
    (fun _ ↦ iteratedChain_nonempty r (m - 1) _)
    (fun _ ↦ empty_notMem_iteratedChain hr (m - 1) _)
    (fun _ ↦ supClosed_iteratedChain r (m - 1) _) hgen

/-- **Quantitative Counterexample**: for every `2 ≤ r` and `1 ≤ m`, there exist a finite ground
type `V` and an admissible weight `w : Finset V → ℝ` satisfying
`maxWeightCoordFreq w ≤ 1 / m + (m - 1) / (m * r)`. -/
theorem exists_isAdmissibleWeight_maxWeightCoordFreq_le {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (w : Finset V → ℝ),
      IsAdmissibleWeight w ∧
        maxWeightCoordFreq w ≤ 1 / (m : ℝ) + ((m : ℝ) - 1) / ((m : ℝ) * (r : ℝ)) :=
  ⟨IteratedGround r (m - 1), inferInstance, inferInstance, counterexampleWeight r m hm,
    isAdmissibleWeight_counterexampleWeight hr hm,
    maxWeightCoordFreq_counterexampleWeight_le hr hm⟩

/-- Canonical `Fin N` form of the quantitative counterexample: for every `2 ≤ r` and `1 ≤ m`,
there exist `N : ℕ` and an admissible weight `w : Finset (Fin N) → ℝ` satisfying
`maxWeightCoordFreq w ≤ 1 / m + (m - 1) / (m * r)`. -/
theorem exists_fin_isAdmissibleWeight_maxWeightCoordFreq_le {r m : ℕ} (hr : 2 ≤ r)
    (hm : 1 ≤ m) :
    ∃ (N : ℕ) (w : Finset (Fin N) → ℝ),
      IsAdmissibleWeight w ∧
        maxWeightCoordFreq w ≤ 1 / (m : ℝ) + ((m : ℝ) - 1) / ((m : ℝ) * (r : ℝ)) := by
  let V := IteratedGround r (m - 1)
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hw := isAdmissibleWeight_counterexampleWeight hr hm
  refine ⟨Fintype.card V, transportWeight e (counterexampleWeight r m hm),
    isAdmissibleWeight_transportWeight e hw, ?_⟩
  rw [maxWeightCoordFreq_transportWeight e hw]
  exact maxWeightCoordFreq_counterexampleWeight_le hr hm

private lemma diagonal_bound_lt_of_pos {ε : ℝ} (hε : 0 < ε) :
    let r : ℕ := max 2 ⌈2 / ε⌉₊
    1 / (r : ℝ) + ((r : ℝ) - 1) / ((r : ℝ) * (r : ℝ)) < ε := by
  intro r
  have hr : 2 ≤ r := le_max_left 2 ⌈2 / ε⌉₊
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstrict : 1 / (r : ℝ) + ((r : ℝ) - 1) / ((r : ℝ) * (r : ℝ)) < 2 / (r : ℝ) := by
    have hdiff : 2 / (r : ℝ) - (1 / (r : ℝ) + ((r : ℝ) - 1) / ((r : ℝ) * (r : ℝ))) =
        1 / ((r : ℝ) * (r : ℝ)) := by
      field_simp
      ring
    have hpos : 0 < 1 / ((r : ℝ) * (r : ℝ)) := by positivity
    linarith
  have h2r_le : 2 / (r : ℝ) ≤ ε := by
    have hceil : 2 / ε ≤ (r : ℝ) :=
      (Nat.le_ceil (2 / ε)).trans (Nat.cast_le.mpr (le_max_right 2 ⌈2 / ε⌉₊))
    rw [div_le_iff₀ hr_pos]
    have hmul : 2 ≤ (r : ℝ) * ε := (div_le_iff₀ hε).mp hceil
    linarith
  exact hstrict.trans_le h2r_le

/-- **Arbitrarily Small Maximum Coordinate Marginal**: for every `ε > 0`, there exist a finite
ground type `V` and an admissible weight `w : Finset V → ℝ` such that `maxWeightCoordFreq w < ε`. -/
theorem exists_isAdmissibleWeight_maxWeightCoordFreq_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (w : Finset V → ℝ),
      IsAdmissibleWeight w ∧ maxWeightCoordFreq w < ε := by
  let r : ℕ := max 2 ⌈2 / ε⌉₊
  have hr : 2 ≤ r := le_max_left 2 ⌈2 / ε⌉₊
  have hm : 1 ≤ r := by omega
  exact ⟨IteratedGround r (r - 1), inferInstance, inferInstance, counterexampleWeight r r hm,
    isAdmissibleWeight_counterexampleWeight hr hm,
    (maxWeightCoordFreq_counterexampleWeight_le hr hm).trans_lt (diagonal_bound_lt_of_pos hε)⟩

/-- Canonical `Fin N` form: for every `ε > 0`, there exist `N : ℕ` and an admissible weight
`w : Finset (Fin N) → ℝ` such that `maxWeightCoordFreq w < ε`. -/
theorem exists_fin_isAdmissibleWeight_maxWeightCoordFreq_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (w : Finset (Fin N) → ℝ), IsAdmissibleWeight w ∧ maxWeightCoordFreq w < ε := by
  let r : ℕ := max 2 ⌈2 / ε⌉₊
  have hr : 2 ≤ r := le_max_left 2 ⌈2 / ε⌉₊
  have hm : 1 ≤ r := by omega
  obtain ⟨N, w, hw, hle⟩ := exists_fin_isAdmissibleWeight_maxWeightCoordFreq_le hr hm
  exact ⟨N, w, hw, hle.trans_lt (diagonal_bound_lt_of_pos hε)⟩

/-- Integer-cleared nested-mixture weight
`w_ℕ(A) = ∑_{j : Fin m} 1_{ℱ j}(A) * ∏_{i ≠ j} #(ℱ i)` obtained by multiplying
`nestedMixtureWeight ℱ` by the common denominator `m * ∏_{i : Fin m} #(ℱ i)`. -/
def nestedMixtureNatWeight {V : Type*} [DecidableEq V] {m : ℕ}
    (ℱ : Fin m → Finset (Finset V)) (A : Finset V) : ℕ :=
  ∑ j : Fin m, if A ∈ ℱ j then ∏ i ∈ univ.erase j, #(ℱ i) else 0

/-- Definitional unfolding of `nestedMixtureNatWeight`. -/
theorem nestedMixtureNatWeight_def {V : Type*} [DecidableEq V] {m : ℕ}
    (ℱ : Fin m → Finset (Finset V)) (A : Finset V) :
    nestedMixtureNatWeight ℱ A =
      ∑ j : Fin m, if A ∈ ℱ j then ∏ i ∈ univ.erase j, #(ℱ i) else 0 := rfl

/-- Clearing denominators in `nestedMixtureWeight ℱ`: for `1 ≤ m` and nonempty stages `ℱ j`,
`(nestedMixtureNatWeight ℱ A : ℝ)` equals `(m * ∏ i, #(ℱ i)) * nestedMixtureWeight ℱ A`. -/
theorem cast_nestedMixtureNatWeight_eq_mul {V : Type*} [DecidableEq V] {m : ℕ} (hm : 1 ≤ m)
    {ℱ : Fin m → Finset (Finset V)} (hne : ∀ j, (ℱ j).Nonempty) (A : Finset V) :
    (nestedMixtureNatWeight ℱ A : ℝ) =
      ((m * ∏ i : Fin m, #(ℱ i) : ℕ) : ℝ) * nestedMixtureWeight ℱ A := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [nestedMixtureNatWeight_def, nestedMixtureWeight_def, Nat.cast_mul, Nat.cast_prod,
    Nat.cast_sum]
  have hcancel : ((m : ℝ) * ∏ i : Fin m, (#(ℱ i) : ℝ)) *
      ((1 / (m : ℝ)) * ∑ j : Fin m, if A ∈ ℱ j then 1 / (#(ℱ j) : ℝ) else 0) =
      (∏ i : Fin m, (#(ℱ i) : ℝ)) *
        ∑ j : Fin m, if A ∈ ℱ j then 1 / (#(ℱ j) : ℝ) else 0 := by
    calc
      ((m : ℝ) * ∏ i : Fin m, (#(ℱ i) : ℝ)) *
          ((1 / (m : ℝ)) * ∑ j : Fin m, if A ∈ ℱ j then 1 / (#(ℱ j) : ℝ) else 0)
          = ((m : ℝ) * (1 / (m : ℝ))) * ((∏ i : Fin m, (#(ℱ i) : ℝ)) *
              ∑ j : Fin m, if A ∈ ℱ j then 1 / (#(ℱ j) : ℝ) else 0) := by ring
      _ = (∏ i : Fin m, (#(ℱ i) : ℝ)) *
            ∑ j : Fin m, if A ∈ ℱ j then 1 / (#(ℱ j) : ℝ) else 0 := by
          rw [mul_one_div_cancel hm_ne, one_mul]
  rw [hcancel, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hAj : A ∈ ℱ j
  · simp only [hAj, ↓reduceIte, Nat.cast_prod]
    have hcard_ne : (#(ℱ j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne j).card_pos.ne'
    rw [← mul_prod_erase univ (fun i : Fin m ↦ (#(ℱ i) : ℝ)) (mem_univ j)]
    calc
      ∏ x ∈ univ.erase j, (#(ℱ x) : ℝ)
          = ((#(ℱ j) : ℝ) * (1 / (#(ℱ j) : ℝ))) * ∏ x ∈ univ.erase j, (#(ℱ x) : ℝ) := by
            rw [mul_one_div_cancel hcard_ne, one_mul]
      _ = ((#(ℱ j) : ℝ) * ∏ x ∈ univ.erase j, (#(ℱ x) : ℝ)) * (1 / (#(ℱ j) : ℝ)) := by ring
  · simp [hAj]

private lemma denom_pos {V : Type*} {m : ℕ} (hm : 1 ≤ m) {ℱ : Fin m → Finset (Finset V)}
    (hne : ∀ j, (ℱ j).Nonempty) :
    (0 : ℝ) < ((m * ∏ i : Fin m, #(ℱ i) : ℕ) : ℝ) :=
  Nat.cast_pos.mpr (Nat.mul_pos (by omega) (prod_pos fun i _ ↦ (hne i).card_pos))

/-- For `1 ≤ m` and a monotone chain `ℱ` of nonempty, empty-free, union-closed families, the
integer-cleared weight `fun A ↦ (nestedMixtureNatWeight ℱ A : ℝ)` is admissible. -/
theorem isAdmissibleWeight_nestedMixtureNatWeight {V : Type*} [DecidableEq V] {m : ℕ}
    (hm : 1 ≤ m) {ℱ : Fin m → Finset (Finset V)} (hmono : Monotone ℱ)
    (hne : ∀ j, (ℱ j).Nonempty) (hempty : ∀ j, ∅ ∉ ℱ j)
    (huc : ∀ j, SupClosed (ℱ j : Set (Finset V))) :
    IsAdmissibleWeight (fun A ↦ (nestedMixtureNatWeight ℱ A : ℝ)) := by
  have heq : (fun A ↦ (nestedMixtureNatWeight ℱ A : ℝ)) =
      fun A ↦ ((m * ∏ i : Fin m, #(ℱ i) : ℕ) : ℝ) * nestedMixtureWeight ℱ A :=
    funext (cast_nestedMixtureNatWeight_eq_mul hm hne)
  rw [heq]
  exact (isAdmissibleWeight_nestedMixtureWeight hm hmono hne hempty huc).const_mul
    (denom_pos hm hne)

/-- Clearing denominators preserves every normalized coordinate marginal `weightCoordFreq`. -/
theorem weightCoordFreq_nestedMixtureNatWeight {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 1 ≤ m) {ℱ : Fin m → Finset (Finset V)} (hne : ∀ j, (ℱ j).Nonempty) (x : V) :
    weightCoordFreq (fun A ↦ (nestedMixtureNatWeight ℱ A : ℝ)) x =
      weightCoordFreq (nestedMixtureWeight ℱ) x := by
  have heq : (fun A ↦ (nestedMixtureNatWeight ℱ A : ℝ)) =
      fun A ↦ ((m * ∏ i : Fin m, #(ℱ i) : ℕ) : ℝ) * nestedMixtureWeight ℱ A :=
    funext (cast_nestedMixtureNatWeight_eq_mul hm hne)
  rw [heq, weightCoordFreq_const_mul (denom_pos hm hne)]

/-- Clearing denominators preserves `maxWeightCoordFreq`. -/
theorem maxWeightCoordFreq_nestedMixtureNatWeight {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 1 ≤ m) {ℱ : Fin m → Finset (Finset V)} (hne : ∀ j, (ℱ j).Nonempty) :
    maxWeightCoordFreq (fun A ↦ (nestedMixtureNatWeight ℱ A : ℝ)) =
      maxWeightCoordFreq (nestedMixtureWeight ℱ) := by
  have heq : (fun A ↦ (nestedMixtureNatWeight ℱ A : ℝ)) =
      fun A ↦ ((m * ∏ i : Fin m, #(ℱ i) : ℕ) : ℝ) * nestedMixtureWeight ℱ A :=
    funext (cast_nestedMixtureNatWeight_eq_mul hm hne)
  rw [heq, maxWeightCoordFreq_const_mul (denom_pos hm hne)]

/-- Integer-weight form of the main theorem: for every `ε > 0`, there exist a finite ground type
`V` and a natural-number-valued weight `w : Finset V → ℕ` whose real cast is admissible and
satisfies `maxWeightCoordFreq (fun A ↦ (w A : ℝ)) < ε`. -/
theorem exists_nat_isAdmissibleWeight_maxWeightCoordFreq_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (w : Finset V → ℕ),
      IsAdmissibleWeight (fun A ↦ (w A : ℝ)) ∧ maxWeightCoordFreq (fun A ↦ (w A : ℝ)) < ε := by
  let r : ℕ := max 2 ⌈2 / ε⌉₊
  have hr : 2 ≤ r := le_max_left 2 ⌈2 / ε⌉₊
  have hm : 1 ≤ r := by omega
  let ℱ : Fin r → Finset (Finset (IteratedGround r (r - 1))) :=
    fun j ↦ iteratedChain r (r - 1) (j.cast (Nat.sub_add_cancel hm).symm)
  have hne : ∀ j, (ℱ j).Nonempty := fun _ ↦ iteratedChain_nonempty r (r - 1) _
  refine ⟨IteratedGround r (r - 1), inferInstance, inferInstance, nestedMixtureNatWeight ℱ,
    isAdmissibleWeight_nestedMixtureNatWeight hm (monotone_cast_iteratedChain r r hm) hne
      (fun _ ↦ empty_notMem_iteratedChain hr (r - 1) _)
      (fun _ ↦ supClosed_iteratedChain r (r - 1) _), ?_⟩
  rw [maxWeightCoordFreq_nestedMixtureNatWeight hm hne, ← counterexampleWeight_def]
  exact (maxWeightCoordFreq_counterexampleWeight_le hr hm).trans_lt (diagonal_bound_lt_of_pos hε)

/-- **Disproof of the Weighted Union-Set Conjecture**: there is no absolute constant `c > 0` such
that every admissible weight `w` on a finite ground set satisfies `c ≤ maxWeightCoordFreq w`. -/
theorem not_weightedUnionSetConjecture : ¬ WeightedUnionSetConjecture :=
  not_weightedUnionSetConjecture_of_forall_pos_exists_lt
    fun _ hε ↦ exists_fin_isAdmissibleWeight_maxWeightCoordFreq_lt hε

/-- Explicit refutation of the `1 / 2` weighted union-set bound
(`¬ HasWeightedUnionSetBound (1 / 2)`), witnessed by `counterexampleWeight 4 4` whose maximum
coordinate marginal is at most `7 / 16`. -/
theorem not_hasWeightedUnionSetBound_half : ¬ HasWeightedUnionSetBound (1 / 2) := by
  have hw := isAdmissibleWeight_counterexampleWeight (r := 4) (m := 4) (by decide) (by decide)
  have hle := maxWeightCoordFreq_counterexampleWeight_le (r := 4) (m := 4) (by decide) (by decide)
  have hlt : maxWeightCoordFreq (counterexampleWeight 4 4 (by decide)) < 1 / 2 := by
    norm_num at hle
    linarith
  exact not_hasWeightedUnionSetBound_of_lt hw hlt

/-- Concrete size check: after one rare-extension step at `r = 2`, the ground set
`IteratedGround 2 1` has cardinality `36`. -/
theorem card_iteratedGround_two_one : Fintype.card (IteratedGround 2 1) = 36 := by
  rw [card_iteratedGround_succ, card_iteratedGround_zero]

/-- Concrete quantitative bound at `r = 2, m = 2`: `counterexampleWeight 2 2` on the `36`-element
ground set `IteratedGround 2 1` has maximum coordinate marginal at most `3 / 4`. -/
theorem maxWeightCoordFreq_counterexampleWeight_two_two_le :
    maxWeightCoordFreq (counterexampleWeight 2 2 (by decide)) ≤ 3 / 4 := by
  have hle := maxWeightCoordFreq_counterexampleWeight_le (r := 2) (m := 2) (by decide) (by decide)
  norm_num at hle ⊢
  exact hle

/-- Concrete quantitative bound at `r = 3, m = 3`: `counterexampleWeight 3 3` on
`IteratedGround 3 2` has maximum coordinate marginal at most `5 / 9`. -/
theorem maxWeightCoordFreq_counterexampleWeight_three_three_le :
    maxWeightCoordFreq (counterexampleWeight 3 3 (by decide)) ≤ 5 / 9 := by
  have hle := maxWeightCoordFreq_counterexampleWeight_le (r := 3) (m := 3) (by decide) (by decide)
  norm_num at hle ⊢
  exact hle

end CounterexampleAndMainTheorems

end Papers.arxiv_2609_25101
