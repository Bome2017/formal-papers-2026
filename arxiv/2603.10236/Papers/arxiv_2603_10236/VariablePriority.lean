module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Spallitta, Moshe Y. Vardi,
   "Extending CDCL-based Model Enumeration with Weights", arXiv:2603.10236,
   https://arxiv.org/abs/2603.10236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10236.WeightPruning
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Weight-Based Variable Priority for Top-k Enumeration

Formalizes Section 3.4 (`subsec:weight-priority`, `main.tex:834-920`) of
*Extending CDCL-based Model Enumeration with Weights* (`arXiv:2603.10236`, Giuseppe Spallitta
and Moshe Y. Vardi).

Variables are partitioned into weight-relevant variables `W_r` and weight-irrelevant variables
`W_i` (variables whose positive and negative literals carry identical weight, such as Tseitin or
Plaisted-Greenbaum auxiliary variables). Every completion over `W_i` contributes the same
constant positive factor `θ_i`, so threshold testing, optimistic pruning, and model ranking all
reduce cleanly to `W_r`.

## Main definitions

* `Papers.arxiv_2603_10236.IsWeightIrrelevant`: polarity-invariance predicate
  `∀ v ∈ W_i, w (v, true) = w (v, false)` (`main.tex:837`).
* `Papers.arxiv_2603_10236.irrelevantWeight`: the constant factor `θ_i = ∏ v ∈ W_i, w (v, true)`
  contributed by `W_i` (`main.tex:840`).

## Main results

* `Papers.arxiv_2603_10236.totalWeight_partition_eq`: multiplicative decomposition
  `w(η) = w_r(η) · θ_i` (`main.tex:845-848`).
* `Papers.arxiv_2603_10236.restricted_threshold_ge_iff`,
  `Papers.arxiv_2603_10236.restricted_threshold_lt_iff`: equivalence between full threshold
  `θ_r · θ_i` and restricted threshold `θ_r` over `W_r` (`main.tex:849`).
* `Papers.arxiv_2603_10236.optimisticBound_partition_eq`,
  `Papers.arxiv_2603_10236.restricted_pruning_sound`: pruning over `W_r` soundly skips all
  assignments to `W_i` (`main.tex:849, 853`).
* `Papers.arxiv_2603_10236.weight_order_preserved_lt`,
  `Papers.arxiv_2603_10236.weight_order_preserved_le`: completions over `W_i` preserve the
  relative ranking of assignments over `W_r` (`main.tex:897-902`).
* `Papers.arxiv_2603_10236.tie_class_same_weight`: assignments agreeing on `W_r` have identical
  total weight across all completions on `W_i` (`main.tex:918-919`).
-/

public section

namespace Papers.arxiv_2603_10236

open Cslib.Logic.PL

variable {V : Type*}

/-- A set of variables `W_i` is *weight-irrelevant* under `w` if both polarities of every
variable in `W_i` carry the same weight (`main.tex:837`). -/
def IsWeightIrrelevant (W_i : Finset V) (w : Literal V → ℝ) : Prop :=
  ∀ v ∈ W_i, w (v, true) = w (v, false)

/-- Characterization of `IsWeightIrrelevant`. -/
theorem isWeightIrrelevant_iff {W_i : Finset V} {w : Literal V → ℝ} :
    IsWeightIrrelevant W_i w ↔ ∀ v ∈ W_i, w (v, true) = w (v, false) := by
  rfl

/-- The constant weight contribution `θ_i = ∏_{v ∈ W_i} w(v, true)` of a weight-irrelevant
variable set `W_i` (`main.tex:840`). -/
def irrelevantWeight (W_i : Finset V) (w : Literal V → ℝ) : ℝ :=
  ∏ v ∈ W_i, w (v, true)

/-- Product formula for `irrelevantWeight`. -/
theorem irrelevantWeight_eq_prod (W_i : Finset V) (w : Literal V → ℝ) :
    irrelevantWeight W_i w = ∏ v ∈ W_i, w (v, true) := by
  rfl

/-- `irrelevantWeight W_i w` is strictly positive whenever `w` is positive on `W_i`. -/
theorem irrelevantWeight_pos {W_i : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight W_i w) :
    0 < irrelevantWeight W_i w :=
  Finset.prod_pos fun _ hv ↦ hw.pos hv true

/-- Every total assignment `η` has the same weight `θ_i` on a weight-irrelevant variable set
`W_i` (`main.tex:840`). -/
theorem totalWeight_of_isWeightIrrelevant {W_i : Finset V} {w : Literal V → ℝ}
    (hirr : IsWeightIrrelevant W_i w) (η : V → Bool) :
    totalWeight W_i w η = irrelevantWeight W_i w := by
  rw [totalWeight_eq_prod, irrelevantWeight_eq_prod]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  cases h : η v
  · exact (hirr v hv).symm
  · rfl

/-- The product of `bestVarWeight` over a weight-irrelevant set equals `irrelevantWeight`. -/
theorem prod_bestVarWeight_of_isWeightIrrelevant {W_i : Finset V} {w : Literal V → ℝ}
    (hirr : IsWeightIrrelevant W_i w) :
    ∏ v ∈ W_i, bestVarWeight w v = irrelevantWeight W_i w := by
  rw [irrelevantWeight_eq_prod]
  exact Finset.prod_congr rfl fun v hv ↦ bestVarWeight_eq_of_eq (hirr v hv)

section Partition

variable [DecidableEq V]

/-- **Displayed equation (`main.tex:845-848`)**: for a disjoint partition `W_r ∪ W_i` with `W_i`
weight-irrelevant, every total assignment satisfies `w(η) = w_{W_r}(η) · θ_i`. -/
theorem totalWeight_partition_eq {W_r W_i : Finset V} {w : Literal V → ℝ}
    (hdisj : Disjoint W_r W_i) (hirr : IsWeightIrrelevant W_i w) (η : V → Bool) :
    totalWeight (W_r ∪ W_i) w η = totalWeight W_r w η * irrelevantWeight W_i w := by
  rw [totalWeight_union hdisj, totalWeight_of_isWeightIrrelevant hirr]

/-- **Restricted threshold equivalence (`≥`, `main.tex:849`)**: comparing total weight against
`θ_r · θ_i` is equivalent to comparing the `W_r`-restricted weight against `θ_r`. -/
theorem restricted_threshold_ge_iff {W_r W_i : Finset V} {w : Literal V → ℝ}
    (hdisj : Disjoint W_r W_i) (hw : IsPosWeight W_i w) (hirr : IsWeightIrrelevant W_i w)
    (θ_r : ℝ) (η : V → Bool) :
    θ_r * irrelevantWeight W_i w ≤ totalWeight (W_r ∪ W_i) w η ↔
      θ_r ≤ totalWeight W_r w η := by
  rw [totalWeight_partition_eq hdisj hirr, mul_le_mul_iff_left₀ (irrelevantWeight_pos hw)]

/-- **Restricted threshold equivalence (`<`, `main.tex:849`)**: a restricted assignment with
`w_{W_r}(η) < θ_r` cannot reach `θ_r · θ_i` under any completion over `W_i`. -/
theorem restricted_threshold_lt_iff {W_r W_i : Finset V} {w : Literal V → ℝ}
    (hdisj : Disjoint W_r W_i) (hw : IsPosWeight W_i w) (hirr : IsWeightIrrelevant W_i w)
    (θ_r : ℝ) (η : V → Bool) :
    totalWeight (W_r ∪ W_i) w η < θ_r * irrelevantWeight W_i w ↔
      totalWeight W_r w η < θ_r := by
  rw [totalWeight_partition_eq hdisj hirr, mul_lt_mul_iff_left₀ (irrelevantWeight_pos hw)]

/-- For any trail `μ_r` whose variables lie in `W_r`, the full residual bound over `W_r ∪ W_i`
factors as `I_max^{W_r}(μ_r) · θ_i`. -/
theorem residualBound_partition_eq {W_r W_i : Finset V} {w : Literal V → ℝ}
    (hdisj : Disjoint W_r W_i) (hirr : IsWeightIrrelevant W_i w)
    {μ_r : List (Literal V)} (hμ : ∀ l ∈ μ_r, l.1 ∈ W_r) :
    residualBound (W_r ∪ W_i) w μ_r = residualBound W_r w μ_r * irrelevantWeight W_i w := by
  have hsub : (trailVars μ_r).toFinset ⊆ W_r := by
    intro v hv
    obtain ⟨b, hb⟩ := mem_trailVars_iff.mp (List.mem_toFinset.mp hv)
    exact hμ (v, b) hb
  have hsdiff : (W_r ∪ W_i) \ (trailVars μ_r).toFinset =
      (W_r \ (trailVars μ_r).toFinset) ∪ W_i := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hv | hv, hnot⟩
      · exact Or.inl ⟨hv, hnot⟩
      · exact Or.inr hv
    · rintro (⟨hv, hnot⟩ | hv)
      · exact ⟨Or.inl hv, hnot⟩
      · refine ⟨Or.inr hv, fun hmem ↦ ?_⟩
        exact Finset.disjoint_left.mp hdisj (hsub hmem) hv
  have hdisj' : Disjoint (W_r \ (trailVars μ_r).toFinset) W_i :=
    hdisj.mono_left Finset.sdiff_subset
  rw [residualBound_eq_prod, hsdiff, Finset.prod_union hdisj', ← residualBound_eq_prod,
    prod_bestVarWeight_of_isWeightIrrelevant hirr]

/-- For any trail `μ_r` over `W_r`, the full optimistic bound over `W_r ∪ W_i` equals the
restricted optimistic bound over `W_r` times `θ_i`. -/
theorem optimisticBound_partition_eq {W_r W_i : Finset V} {w : Literal V → ℝ}
    (hdisj : Disjoint W_r W_i) (hirr : IsWeightIrrelevant W_i w)
    {μ_r : List (Literal V)} (hμ : ∀ l ∈ μ_r, l.1 ∈ W_r) :
    optimisticBound (W_r ∪ W_i) w μ_r = optimisticBound W_r w μ_r * irrelevantWeight W_i w := by
  rw [optimisticBound_eq, optimisticBound_eq, residualBound_partition_eq hdisj hirr hμ, mul_assoc]

/-- **Soundness of restricted pruning over `W_r` (`main.tex:849, 853`)**: if a valid partial trail
`μ_r` over `W_r` has restricted optimistic bound below `θ_r`, then `μ_r` induces a weight conflict
over `W_r ∪ W_i` at threshold `θ_r · θ_i`, so all variables in `W_i` may be skipped. -/
theorem restricted_pruning_sound {W_r W_i : Finset V} {w : Literal V → ℝ}
    (hdisj : Disjoint W_r W_i) (hw : IsPosWeight (W_r ∪ W_i) w)
    (hirr : IsWeightIrrelevant W_i w) {μ_r : List (Literal V)} (hμ : IsValidTrail W_r μ_r)
    {θ_r : ℝ} (hlt : optimisticBound W_r w μ_r < θ_r) :
    HasWeightConflict (W_r ∪ W_i) w (θ_r * irrelevantWeight W_i w) μ_r := by
  have hvalid : IsValidTrail (W_r ∪ W_i) μ_r := hμ.mono Finset.subset_union_left
  refine hasWeightConflict_of_optimisticBound_lt hw hvalid ?_
  rw [optimisticBound_partition_eq hdisj hirr fun l hl ↦ hμ.mem_vars hl]
  exact mul_lt_mul_of_pos_right hlt (irrelevantWeight_pos (hw.mono Finset.subset_union_right))

/-- **Strict ranking preservation (`main.tex:897-902`)**: completing assignments over `W_i`
preserves strict weight comparisons from `W_r`. -/
theorem weight_order_preserved_lt {W_r W_i : Finset V} {w : Literal V → ℝ}
    (hdisj : Disjoint W_r W_i) (hw : IsPosWeight W_i w) (hirr : IsWeightIrrelevant W_i w)
    (η₁ η₂ : V → Bool) :
    totalWeight (W_r ∪ W_i) w η₁ < totalWeight (W_r ∪ W_i) w η₂ ↔
      totalWeight W_r w η₁ < totalWeight W_r w η₂ := by
  rw [totalWeight_partition_eq hdisj hirr η₁, totalWeight_partition_eq hdisj hirr η₂,
    mul_lt_mul_iff_left₀ (irrelevantWeight_pos hw)]

/-- **Non-strict ranking preservation (`main.tex:897-902`)**: completing assignments over `W_i`
preserves non-strict weight comparisons from `W_r`. -/
theorem weight_order_preserved_le {W_r W_i : Finset V} {w : Literal V → ℝ}
    (hdisj : Disjoint W_r W_i) (hw : IsPosWeight W_i w) (hirr : IsWeightIrrelevant W_i w)
    (η₁ η₂ : V → Bool) :
    totalWeight (W_r ∪ W_i) w η₁ ≤ totalWeight (W_r ∪ W_i) w η₂ ↔
      totalWeight W_r w η₁ ≤ totalWeight W_r w η₂ := by
  rw [totalWeight_partition_eq hdisj hirr η₁, totalWeight_partition_eq hdisj hirr η₂,
    mul_le_mul_iff_left₀ (irrelevantWeight_pos hw)]

/-- **Tie-class equivalence (`main.tex:918-919`)**: any two total assignments agreeing on `W_r`
have identical total weight regardless of how they assign `W_i`. -/
theorem tie_class_same_weight {W_r W_i : Finset V} {w : Literal V → ℝ}
    (hdisj : Disjoint W_r W_i) (hirr : IsWeightIrrelevant W_i w)
    {η₁ η₂ : V → Bool} (hagree : ∀ v ∈ W_r, η₁ v = η₂ v) :
    totalWeight (W_r ∪ W_i) w η₁ = totalWeight (W_r ∪ W_i) w η₂ := by
  rw [totalWeight_partition_eq hdisj hirr η₁, totalWeight_partition_eq hdisj hirr η₂,
    totalWeight_congr hagree]

end Partition

end Papers.arxiv_2603_10236
