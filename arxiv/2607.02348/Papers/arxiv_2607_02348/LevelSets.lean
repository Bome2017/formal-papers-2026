module

/- Source paper attribution (adapted work):
   Authors: Sorina Barza and Martin Lind.
   Title: "Eliminating positive-measure level sets by small Lipschitz perturbations",
   arXiv:2607.02348v1 (https://arxiv.org/abs/2607.02348).
   Copyright © 2026 Sorina Barza, Martin Lind. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 disclaimer of warranties).
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Interval Level Sets, Difference-Quotient Lipschitz Seminorms, and Countability

This module formalizes the foundational interval Lipschitz seminorm identities and level-set
measure theory from `arXiv:2607.02348v1` (*Eliminating positive-measure level sets by small
Lipschitz perturbations* by Sorina Barza and Martin Lind), proved under standard Lean axioms.

First, on a closed real interval `Set.Icc a b`, we connect `Metric.IsLipschitz` and
`Metric.lipschitzSeminorm` to the supremum of difference quotients
`|g x - g y| / |x - y|` over distinct points `x ≠ y` when `a < b`, and record the degenerate
subsingleton behavior when `b ≤ a`.

Second, for a function `u : Set.Icc a b → ℝ`, we define its ambient real level sets
`intervalLevelSet u y`, the set `positiveLevelValues u` of level values whose fiber is Lebesgue
null-measurable of strictly positive measure, and the quantitative measure strata
`levelValueStratum u m` of level values of measure at least `1 / m`. For continuous, measurable,
or null-measurable functions on `Set.Icc a b`, every fiber is Lebesgue null-measurable and
`positiveLevelValues u` coincides with `{y : ℝ | 0 < volume (intervalLevelSet u y)}`. We prove
the sharp cardinality bound `(levelValueStratum u m).ncard ≤ m * (b - a)`, deduce that
`positiveLevelValues u` is countable, bound the sum of positive-level fiber measures by `b - a`,
and establish the finite-subset tail truncation bound for continuous functions on `Set.Icc a b`.

Finally, we compute `positiveLevelValues` explicitly on two concrete continuous benchmarks on
`[0, 1]`: the identity map `idIccUnit` (no positive-measure level sets) and the piecewise-linear
two-plateau map `twoPlateauUnit` (positive-measure level values `{0, 1}`, each of Lebesgue measure
`1 / 3`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2607_02348`:

* `isLipschitz_icc_of_ge`, `lipschitzSeminorm_icc_eq_zero_of_ge`,
  `isLipschitz_icc_iff_bddAbove_slope`, `lipschitzSeminorm_icc_eq_sSup_slope`: degenerate-interval
  behavior and difference-quotient supremum characterization of `Metric.lipschitzSeminorm` on
  `Set.Icc a b`.
* `intervalLevelSet`, `intervalLevelSet_def`, `mem_intervalLevelSet_iff`,
  `intervalLevelSet_subset_Icc`, `intervalLevelSet_restrict`, `pairwise_disjoint_intervalLevelSet`,
  `isCompact_intervalLevelSet`, `isClosed_intervalLevelSet`, `measurableSet_intervalLevelSet`,
  `nullMeasurableSet_intervalLevelSet`: interval level sets in `ℝ` and their set-theoretic,
  topological, and measurability properties.
* `positiveLevelValues`, `positiveLevelValues_def`, `mem_positiveLevelValues_iff`,
  `positiveLevelValues_eq_of_nullMeasurable`, `positiveLevelValues_eq_of_measurable`,
  `positiveLevelValues_coe_continuousMap`: positive-measure level values and their unconditional
  form for null-measurable, measurable, and continuous functions.
* `levelValueStratum`, `levelValueStratum_def`, `mem_levelValueStratum_iff`,
  `positiveLevelValues_eq_iUnion_levelValueStratum`, `finite_levelValueStratum`,
  `ncard_levelValueStratum_le`: `1 / m`-measure strata, union decomposition, finiteness, and
  `m * (b - a)` cardinality bound.
* `countable_positiveLevelValues`, `countable_setOf_volume_intervalLevelSet_pos_of_nullMeasurable`,
  `countable_setOf_volume_intervalLevelSet_pos`,
  `countable_setOf_volume_intervalLevelSet_pos_continuousMap`,
  `countable_setOf_volume_Icc_levelSet_pos`: countability of positive-measure level values across
  arbitrary, null-measurable, measurable, continuous, and ambient-interval functions.
* `tsum_volume_intervalLevelSet_le`, `exists_finset_biUnion_compl_volume_lt`: total measure bound
  over positive level values and finite-subset tail truncation.
* `idIccUnit`, `positiveLevelValues_idIccUnit`, `setOf_volume_intervalLevelSet_idIccUnit_pos`,
  `twoPlateauUnit`, `volume_intervalLevelSet_twoPlateauUnit_zero`,
  `volume_intervalLevelSet_twoPlateauUnit_one`, `positiveLevelValues_twoPlateauUnit`: concrete
  continuous witnesses on `[0, 1]`.

## Source correspondence

* Section 1, difference-quotient Lipschitz seminorm on `I = [a, b]` (`arXiv:2607.02348v1`,
  lines 44--48) — `isLipschitz_icc_iff_bddAbove_slope`, `lipschitzSeminorm_icc_eq_sSup_slope`,
  `isLipschitz_icc_of_ge`, `lipschitzSeminorm_icc_eq_zero_of_ge`.
* Lemma 2.1 (`arXiv:2607.02348v1`, Section 2, lines 78--104) — `intervalLevelSet`,
  `positiveLevelValues`, `levelValueStratum`, `positiveLevelValues_eq_iUnion_levelValueStratum`,
  `finite_levelValueStratum`, `ncard_levelValueStratum_le`, `countable_positiveLevelValues`,
  `countable_setOf_volume_intervalLevelSet_pos_of_nullMeasurable`,
  `countable_setOf_volume_intervalLevelSet_pos`,
  `countable_setOf_volume_intervalLevelSet_pos_continuousMap`,
  `countable_setOf_volume_Icc_levelSet_pos`.
* Section 2, summable positive-level tail truncation (`arXiv:2607.02348v1`, lines 120--125) —
  `tsum_volume_intervalLevelSet_le`, `exists_finset_biUnion_compl_volume_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2607_02348

open Function Set Metric MeasureTheory
open scoped ENNReal Topology

section IntervalSlope

/-- On a degenerate closed interval `Set.Icc a b` with `b ≤ a`, `Set.Icc a b` has at most one
point, so every real-valued function on `Set.Icc a b` is Lipschitz. -/
theorem isLipschitz_icc_of_ge {a b : ℝ} (h : b ≤ a) (g : Set.Icc a b → ℝ) :
    IsLipschitz g := by
  refine isLipschitz_iff_exists_real.mpr ⟨0, le_rfl, fun x y ↦ ?_⟩
  have hxy : x = y := Subtype.ext (by linarith [x.2.1, x.2.2, y.2.1, y.2.2])
  simp [hxy]

/-- On a degenerate closed interval `Set.Icc a b` with `b ≤ a`, every real-valued function on
`Set.Icc a b` has Lipschitz seminorm `0`. -/
theorem lipschitzSeminorm_icc_eq_zero_of_ge {a b : ℝ} (h : b ≤ a) (g : Set.Icc a b → ℝ) :
    lipschitzSeminorm g = 0 := by
  refine (lipschitzSeminorm_eq_zero_iff_const (isLipschitz_icc_of_ge h g)).mpr fun x y ↦ ?_
  exact congrArg g (Subtype.ext (by linarith [x.2.1, x.2.2, y.2.1, y.2.2]))

/-- A function `g : Set.Icc a b → ℝ` is Lipschitz if and only if its set of difference quotients
`|g x - g y| / |x - y|` over distinct points `x ≠ y` in `Set.Icc a b` is bounded above in `ℝ`. -/
theorem isLipschitz_icc_iff_bddAbove_slope {a b : ℝ} {g : Set.Icc a b → ℝ} :
    IsLipschitz g ↔
      BddAbove ((fun p : Set.Icc a b × Set.Icc a b ↦ |g p.1 - g p.2| / |(p.1 : ℝ) - p.2|) ''
        {p | p.1 ≠ p.2}) := by
  constructor
  · intro hg
    refine ⟨lipschitzSeminorm g, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hne : (p.1 : ℝ) ≠ p.2 := fun h ↦ hp (Subtype.ext h)
    have hpos : 0 < |(p.1 : ℝ) - p.2| := abs_sub_pos.mpr hne
    refine (div_le_iff₀ hpos).mpr ?_
    simpa only [Subtype.dist_eq, Real.dist_eq] using
      dist_le_lipschitzSeminorm_mul_dist hg p.1 p.2
  · rintro ⟨B, hB⟩
    refine isLipschitz_iff_exists_real.mpr ⟨max B 0, le_max_right B 0, fun x y ↦ ?_⟩
    by_cases hxy : x = y
    · simp [hxy]
    · have hne : (x : ℝ) ≠ y := fun h ↦ hxy (Subtype.ext h)
      have hpos : 0 < |(x : ℝ) - y| := abs_sub_pos.mpr hne
      have hle : |g x - g y| / |(x : ℝ) - y| ≤ max B 0 :=
        (hB ⟨(x, y), hxy, rfl⟩).trans (le_max_left B 0)
      simpa only [Subtype.dist_eq, Real.dist_eq] using (div_le_iff₀ hpos).mp hle

/-- On a nondegenerate closed interval `Set.Icc a b` (`a < b`), the optimal Lipschitz seminorm of a
Lipschitz function `g : Set.Icc a b → ℝ` equals the supremum of its difference quotients
`|g x - g y| / |x - y|` over all distinct pairs `x ≠ y` in `Set.Icc a b`. -/
theorem lipschitzSeminorm_icc_eq_sSup_slope {a b : ℝ} (hab : a < b) {g : Set.Icc a b → ℝ}
    (hg : IsLipschitz g) :
    lipschitzSeminorm g =
      sSup ((fun p : Set.Icc a b × Set.Icc a b ↦ |g p.1 - g p.2| / |(p.1 : ℝ) - p.2|) ''
        {p | p.1 ≠ p.2}) := by
  let slope : Set.Icc a b × Set.Icc a b → ℝ :=
    fun p ↦ |g p.1 - g p.2| / |(p.1 : ℝ) - p.2|
  let S : Set ℝ := slope '' {p | p.1 ≠ p.2}
  change lipschitzSeminorm g = sSup S
  let x₀ : Set.Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
  let y₀ : Set.Icc a b := ⟨b, right_mem_Icc.mpr hab.le⟩
  have hxy₀ : x₀ ≠ y₀ := fun h ↦ hab.ne (congrArg Subtype.val h)
  have hS_ne : S.Nonempty := ⟨slope (x₀, y₀), ⟨(x₀, y₀), hxy₀, rfl⟩⟩
  have hS_bdd : BddAbove S := isLipschitz_icc_iff_bddAbove_slope.mp hg
  have hle_sup : ∀ x y : Set.Icc a b, x ≠ y → slope (x, y) ≤ lipschitzSeminorm g := by
    intro x y hxy
    have hpos : 0 < |(x : ℝ) - y| := abs_sub_pos.mpr fun h ↦ hxy (Subtype.ext h)
    refine (div_le_iff₀ hpos).mpr ?_
    simpa only [Subtype.dist_eq, Real.dist_eq] using
      dist_le_lipschitzSeminorm_mul_dist hg x y
  have hsup_le : sSup S ≤ lipschitzSeminorm g := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hle_sup p.1 p.2 hp
  have h0_le_sup : 0 ≤ sSup S := by
    have h0 : 0 ≤ slope (x₀, y₀) := div_nonneg (abs_nonneg _) (abs_nonneg _)
    exact h0.trans (le_csSup hS_bdd ⟨(x₀, y₀), hxy₀, rfl⟩)
  refine le_antisymm ?_ hsup_le
  refine lipschitzSeminorm_le_of_forall h0_le_sup fun x y ↦ ?_
  by_cases hxy : x = y
  · simp [hxy]
  · have hpos : 0 < |(x : ℝ) - y| := abs_sub_pos.mpr fun h ↦ hxy (Subtype.ext h)
    have hmem : slope (x, y) ∈ S := ⟨(x, y), hxy, rfl⟩
    simpa only [Subtype.dist_eq, Real.dist_eq] using
      (div_le_iff₀ hpos).mp (le_csSup hS_bdd hmem)

end IntervalSlope

section IntervalLevelSet

/-- For `u : Set.Icc a b → ℝ` and `y : ℝ`, the level set `{x ∈ [a, b] : u(x) = y}` embedded in
`ℝ` as `Subtype.val '' (u ⁻¹' {y})`. -/
def intervalLevelSet {a b : ℝ} (u : Set.Icc a b → ℝ) (y : ℝ) : Set ℝ :=
  Subtype.val '' (u ⁻¹' {y})

/-- Explicit equational unfolding of `intervalLevelSet`. -/
lemma intervalLevelSet_def {a b : ℝ} (u : Set.Icc a b → ℝ) (y : ℝ) :
    intervalLevelSet u y = Subtype.val '' (u ⁻¹' {y}) :=
  rfl

@[simp, grind =]
lemma mem_intervalLevelSet_iff {a b : ℝ} {u : Set.Icc a b → ℝ} {y x : ℝ} :
    x ∈ intervalLevelSet u y ↔ ∃ hx : x ∈ Set.Icc a b, u ⟨x, hx⟩ = y := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.2, hz⟩
  · rintro ⟨hx, hux⟩
    exact ⟨⟨x, hx⟩, hux, rfl⟩

/-- Every interval level set of `u : Set.Icc a b → ℝ` is contained in `Set.Icc a b`. -/
theorem intervalLevelSet_subset_Icc {a b : ℝ} (u : Set.Icc a b → ℝ) (y : ℝ) :
    intervalLevelSet u y ⊆ Set.Icc a b := by
  rintro x ⟨z, _, rfl⟩
  exact z.2

/-- For an ambient map `U : ℝ → ℝ` restricted to `Set.Icc a b`, `intervalLevelSet` coincides with
`{x ∈ Set.Icc a b | U x = y}`. -/
@[simp]
lemma intervalLevelSet_restrict {a b : ℝ} (U : ℝ → ℝ) (y : ℝ) :
    intervalLevelSet ((Set.Icc a b).domRestrict U) y = {x ∈ Set.Icc a b | U x = y} := by
  ext x
  simp only [mem_intervalLevelSet_iff, domRestrict_apply, exists_prop, mem_ofPred_eq]

/-- Level sets of `u : Set.Icc a b → ℝ` corresponding to distinct values `y₁ ≠ y₂` are disjoint. -/
theorem pairwise_disjoint_intervalLevelSet {a b : ℝ} (u : Set.Icc a b → ℝ) :
    Pairwise (Disjoint on intervalLevelSet u) := by
  intro y₁ y₂ hy
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_intervalLevelSet_iff] at hx₁ hx₂
  rcases hx₁ with ⟨hx, rfl⟩
  rcases hx₂ with ⟨_, h₂⟩
  exact hy h₂

/-- If `u : Set.Icc a b → ℝ` is continuous, then every level set `intervalLevelSet u y` is compact
in `ℝ`. -/
theorem isCompact_intervalLevelSet {a b : ℝ} {u : Set.Icc a b → ℝ} (hu : Continuous u) (y : ℝ) :
    IsCompact (intervalLevelSet u y) := by
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (isClosed_singleton.preimage hu).isCompact.image continuous_subtype_val

/-- If `u : Set.Icc a b → ℝ` is continuous, then every level set `intervalLevelSet u y` is closed
in `ℝ`. -/
theorem isClosed_intervalLevelSet {a b : ℝ} {u : Set.Icc a b → ℝ} (hu : Continuous u) (y : ℝ) :
    IsClosed (intervalLevelSet u y) :=
  (isCompact_intervalLevelSet hu y).isClosed

/-- If `u : Set.Icc a b → ℝ` is Borel measurable, then every level set `intervalLevelSet u y` is a
Borel measurable subset of `ℝ`. -/
theorem measurableSet_intervalLevelSet {a b : ℝ} {u : Set.Icc a b → ℝ} (hu : Measurable u)
    (y : ℝ) : MeasurableSet (intervalLevelSet u y) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr
    (hu (measurableSet_singleton y))

/-- If `u : Set.Icc a b → ℝ` is Lebesgue null-measurable with respect to the subspace measure
`Measure.comap Subtype.val volume`, then every level set `intervalLevelSet u y` is Lebesgue
null-measurable in `ℝ`. -/
theorem nullMeasurableSet_intervalLevelSet {a b : ℝ} {u : Set.Icc a b → ℝ}
    (hu : NullMeasurable u (Measure.comap Subtype.val volume)) (y : ℝ) :
    NullMeasurableSet (intervalLevelSet u y) volume :=
  Measure.NullMeasurableSet.subtype_coe measurableSet_Icc.nullMeasurableSet
    (hu (measurableSet_singleton y))

end IntervalLevelSet

section PositiveLevelValues

/-- The set of real values `y` whose fiber `intervalLevelSet u y` is Lebesgue null-measurable in
`ℝ` and has strictly positive Lebesgue measure. -/
def positiveLevelValues {a b : ℝ} (u : Set.Icc a b → ℝ) : Set ℝ :=
  {y : ℝ | NullMeasurableSet (intervalLevelSet u y) volume ∧ 0 < volume (intervalLevelSet u y)}

/-- Explicit equational unfolding of `positiveLevelValues`. -/
lemma positiveLevelValues_def {a b : ℝ} (u : Set.Icc a b → ℝ) :
    positiveLevelValues u =
      {y : ℝ | NullMeasurableSet (intervalLevelSet u y) volume ∧
        0 < volume (intervalLevelSet u y)} :=
  rfl

@[simp, grind =]
lemma mem_positiveLevelValues_iff {a b : ℝ} {u : Set.Icc a b → ℝ} {y : ℝ} :
    y ∈ positiveLevelValues u ↔
      NullMeasurableSet (intervalLevelSet u y) volume ∧ 0 < volume (intervalLevelSet u y) :=
  Iff.rfl

/-- When `u : Set.Icc a b → ℝ` is Lebesgue null-measurable on `Set.Icc a b`, every fiber is
automatically null-measurable and `positiveLevelValues u` is
`{y : ℝ | 0 < volume (intervalLevelSet u y)}`. -/
theorem positiveLevelValues_eq_of_nullMeasurable {a b : ℝ} {u : Set.Icc a b → ℝ}
    (hu : NullMeasurable u (Measure.comap Subtype.val volume)) :
    positiveLevelValues u = {y : ℝ | 0 < volume (intervalLevelSet u y)} := by
  ext y
  simp [nullMeasurableSet_intervalLevelSet hu y]

/-- When `u : Set.Icc a b → ℝ` is Borel measurable, `positiveLevelValues u` equals
`{y : ℝ | 0 < volume (intervalLevelSet u y)}`. -/
theorem positiveLevelValues_eq_of_measurable {a b : ℝ} {u : Set.Icc a b → ℝ} (hu : Measurable u) :
    positiveLevelValues u = {y : ℝ | 0 < volume (intervalLevelSet u y)} :=
  positiveLevelValues_eq_of_nullMeasurable hu.nullMeasurable

/-- For a continuous function `u : C(Set.Icc a b, ℝ)`, `positiveLevelValues (⇑u)` equals
`{y : ℝ | 0 < volume (intervalLevelSet (⇑u) y)}`. -/
theorem positiveLevelValues_coe_continuousMap {a b : ℝ} (u : C(Set.Icc a b, ℝ)) :
    positiveLevelValues (⇑u) = {y : ℝ | 0 < volume (intervalLevelSet (⇑u) y)} :=
  positiveLevelValues_eq_of_measurable u.continuous.measurable

/-- The `1 / m` measure stratum of `u : Set.Icc a b → ℝ`, consisting of all `y : ℝ` whose fiber
`intervalLevelSet u y` is Lebesgue null-measurable and has Lebesgue measure at least `1 / m`. -/
def levelValueStratum {a b : ℝ} (u : Set.Icc a b → ℝ) (m : ℕ) : Set ℝ :=
  {y : ℝ | NullMeasurableSet (intervalLevelSet u y) volume ∧
    (1 : ℝ≥0∞) / m ≤ volume (intervalLevelSet u y)}

/-- Explicit equational unfolding of `levelValueStratum`. -/
lemma levelValueStratum_def {a b : ℝ} (u : Set.Icc a b → ℝ) (m : ℕ) :
    levelValueStratum u m =
      {y : ℝ | NullMeasurableSet (intervalLevelSet u y) volume ∧
        (1 : ℝ≥0∞) / m ≤ volume (intervalLevelSet u y)} :=
  rfl

@[simp, grind =]
lemma mem_levelValueStratum_iff {a b : ℝ} {u : Set.Icc a b → ℝ} {m : ℕ} {y : ℝ} :
    y ∈ levelValueStratum u m ↔
      NullMeasurableSet (intervalLevelSet u y) volume ∧
        (1 : ℝ≥0∞) / m ≤ volume (intervalLevelSet u y) :=
  Iff.rfl

/-- Exhaustion of `positiveLevelValues u` as the countable union of the strata
`levelValueStratum u m` over all positive integers `m > 0`. -/
theorem positiveLevelValues_eq_iUnion_levelValueStratum {a b : ℝ} (u : Set.Icc a b → ℝ) :
    positiveLevelValues u = ⋃ m : {m : ℕ // 0 < m}, levelValueStratum u m.1 := by
  ext y
  simp only [mem_positiveLevelValues_iff, mem_iUnion, mem_levelValueStratum_iff]
  constructor
  · rintro ⟨hmeas, hpos⟩
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
    have hn_pos : 0 < n := by
      refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      rw [h0, Nat.cast_zero, ENNReal.inv_zero] at hn
      exact not_top_lt hn
    refine ⟨⟨n, hn_pos⟩, hmeas, ?_⟩
    rw [one_div]
    exact hn.le
  · rintro ⟨⟨m, _⟩, hmeas, hle⟩
    refine ⟨hmeas, ?_⟩
    exact (ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top m)).trans_le hle

private lemma card_finset_subset_levelValueStratum_le {a b : ℝ} (u : Set.Icc a b → ℝ) {m : ℕ}
    (hm : 0 < m) {s : Finset ℝ} (hs : (↑s : Set ℝ) ⊆ levelValueStratum u m) :
    (s.card : ℝ≥0∞) ≤ (m : ℝ≥0∞) * volume (Set.Icc a b) := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmt : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  have hdisj : (↑s : Set ℝ).PairwiseDisjoint (intervalLevelSet u) :=
    (pairwise_disjoint_intervalLevelSet u).set_pairwise ↑s
  have hmeas : ∀ y ∈ s, NullMeasurableSet (intervalLevelSet u y) volume :=
    fun y hy ↦ (hs hy).1
  have hsub : (⋃ y ∈ s, intervalLevelSet u y) ⊆ Set.Icc a b :=
    iUnion₂_subset fun y _ ↦ intervalLevelSet_subset_Icc u y
  have hsum : (s.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / m) ≤ volume (Set.Icc a b) := by
    calc (s.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / m)
      _ = s.sum (fun _ ↦ (1 : ℝ≥0∞) / m) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ s, volume (intervalLevelSet u y) :=
        Finset.sum_le_sum fun y hy ↦ (hs hy).2
      _ = volume (⋃ y ∈ s, intervalLevelSet u y) :=
        (measure_biUnion_finset₀ hdisj.aedisjoint hmeas).symm
      _ ≤ volume (Set.Icc a b) := measure_mono hsub
  calc (s.card : ℝ≥0∞)
    _ = (s.card : ℝ≥0∞) * (((1 : ℝ≥0∞) / m) * m) := by
      rw [one_div, ENNReal.inv_mul_cancel hm0 hmt, mul_one]
    _ = ((s.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / m)) * m := (mul_assoc _ _ _).symm
    _ ≤ volume (Set.Icc a b) * m := mul_le_mul_of_nonneg_right hsum zero_le
    _ = (m : ℝ≥0∞) * volume (Set.Icc a b) := mul_comm _ _

/-- For every positive integer `m > 0`, the measure stratum `levelValueStratum u m` is finite. -/
theorem finite_levelValueStratum {a b : ℝ} (u : Set.Icc a b → ℝ) {m : ℕ} (hm : 0 < m) :
    (levelValueStratum u m).Finite := by
  by_contra hinf
  have htop : (m : ℝ≥0∞) * volume (Set.Icc a b) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) measure_Icc_lt_top
  let B : ℝ := ((m : ℝ≥0∞) * volume (Set.Icc a b)).toReal
  let K : ℕ := ⌊B⌋₊ + 1
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf K
  have hle := card_finset_subset_levelValueStratum_le u hm hs
  rw [hcard] at hle
  have hle_real : (K : ℝ) ≤ B := by
    simpa [B] using ENNReal.toReal_mono htop.ne hle
  have hlt_real : B < (K : ℝ) := by
    simpa [K] using Nat.lt_floor_add_one B
  linarith

/-- Quantitative cardinality bound on `levelValueStratum u m`: for `a ≤ b` and `0 < m`, at most
`m * (b - a)` values `y : ℝ` have null-measurable fiber `intervalLevelSet u y` of measure at least
`1 / m`. -/
theorem ncard_levelValueStratum_le {a b : ℝ} (hab : a ≤ b) (u : Set.Icc a b → ℝ) {m : ℕ}
    (hm : 0 < m) :
    ((levelValueStratum u m).ncard : ℝ) ≤ (m : ℝ) * (b - a) := by
  have hfin := finite_levelValueStratum u hm
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hsub : (↑hfin.toFinset : Set ℝ) ⊆ levelValueStratum u m := by
    simp
  have hle := card_finset_subset_levelValueStratum_le u hm hsub
  rw [Real.volume_Icc] at hle
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hrhs : (m : ℝ≥0∞) * ENNReal.ofReal (b - a) = ENNReal.ofReal ((m : ℝ) * (b - a)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
  rw [hrhs, ← ENNReal.ofReal_natCast] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg m) hba)).mp hle

/-- For any function `u : Set.Icc a b → ℝ`, the set `positiveLevelValues u` of level values with
null-measurable positive-measure fiber is countable. -/
theorem countable_positiveLevelValues {a b : ℝ} (u : Set.Icc a b → ℝ) :
    (positiveLevelValues u).Countable := by
  rw [positiveLevelValues_eq_iUnion_levelValueStratum]
  exact Set.countable_iUnion fun m ↦ (finite_levelValueStratum u m.2).countable

/-- If `u : Set.Icc a b → ℝ` is Lebesgue null-measurable on `Set.Icc a b`, then
`{y : ℝ | 0 < volume (intervalLevelSet u y)}` is countable. -/
theorem countable_setOf_volume_intervalLevelSet_pos_of_nullMeasurable {a b : ℝ}
    {u : Set.Icc a b → ℝ} (hu : NullMeasurable u (Measure.comap Subtype.val volume)) :
    {y : ℝ | 0 < volume (intervalLevelSet u y)}.Countable := by
  rw [← positiveLevelValues_eq_of_nullMeasurable hu]
  exact countable_positiveLevelValues u

/-- If `u : Set.Icc a b → ℝ` is Borel measurable, then `{y : ℝ | 0 < volume (intervalLevelSet u y)}`
is countable. -/
theorem countable_setOf_volume_intervalLevelSet_pos {a b : ℝ} {u : Set.Icc a b → ℝ}
    (hu : Measurable u) :
    {y : ℝ | 0 < volume (intervalLevelSet u y)}.Countable :=
  countable_setOf_volume_intervalLevelSet_pos_of_nullMeasurable hu.nullMeasurable

/-- For any continuous function `u : C(Set.Icc a b, ℝ)`, the set of level values
`{y : ℝ | 0 < volume (intervalLevelSet (⇑u) y)}` is countable. -/
theorem countable_setOf_volume_intervalLevelSet_pos_continuousMap {a b : ℝ}
    (u : C(Set.Icc a b, ℝ)) :
    {y : ℝ | 0 < volume (intervalLevelSet (⇑u) y)}.Countable :=
  countable_setOf_volume_intervalLevelSet_pos u.continuous.measurable

/-- If `u : ℝ → ℝ` is Lebesgue null-measurable with respect to `volume.restrict (Set.Icc a b)`,
then `{y : ℝ | 0 < volume {x ∈ Set.Icc a b | u x = y}}` is countable. -/
theorem countable_setOf_volume_Icc_levelSet_pos {a b : ℝ} {u : ℝ → ℝ}
    (hu : NullMeasurable u (volume.restrict (Set.Icc a b))) :
    {y : ℝ | 0 < volume {x ∈ Set.Icc a b | u x = y}}.Countable := by
  have heq : {y : ℝ | 0 < volume {x ∈ Set.Icc a b | u x = y}} =
      positiveLevelValues ((Set.Icc a b).domRestrict u) := by
    ext y
    have hnm : NullMeasurableSet (u ⁻¹' {y} ∩ Set.Icc a b) volume :=
      (nullMeasurableSet_restrict measurableSet_Icc.nullMeasurableSet).mp
        (hu (measurableSet_singleton y))
    have hset : u ⁻¹' {y} ∩ Set.Icc a b = {x ∈ Set.Icc a b | u x = y} := by
      ext x
      simp [and_comm]
    rw [hset] at hnm
    simp only [mem_ofPred_eq, mem_positiveLevelValues_iff, intervalLevelSet_restrict, hnm, true_and]
  rw [heq]
  exact countable_positiveLevelValues ((Set.Icc a b).domRestrict u)

end PositiveLevelValues

section TailTruncation

/-- For `a ≤ b` and any `u : Set.Icc a b → ℝ`, the sum of `volume (intervalLevelSet u y)` over all
`y ∈ positiveLevelValues u` is bounded above by `ENNReal.ofReal (b - a)`. -/
theorem tsum_volume_intervalLevelSet_le {a b : ℝ} (hab : a ≤ b) (u : Set.Icc a b → ℝ) :
    (∑' y : positiveLevelValues u, volume (intervalLevelSet u y.1)) ≤
      ENNReal.ofReal (b - a) := by
  rw [← Real.volume_real_Icc_of_le hab, measureReal_def,
    ENNReal.ofReal_toReal measure_Icc_lt_top.ne, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hdisj : (↑s : Set (positiveLevelValues u)).PairwiseDisjoint
      (fun y : positiveLevelValues u ↦ intervalLevelSet u y.1) :=
    fun _ _ _ _ hy ↦ pairwise_disjoint_intervalLevelSet u (Subtype.coe_ne_coe.mpr hy)
  have hmeas : ∀ y ∈ s, NullMeasurableSet (intervalLevelSet u y.1) volume :=
    fun y _ ↦ y.2.1
  calc ∑ y ∈ s, volume (intervalLevelSet u y.1)
    _ = volume (⋃ y ∈ s, intervalLevelSet u y.1) :=
      (measure_biUnion_finset₀ hdisj.aedisjoint hmeas).symm
    _ ≤ volume (Set.Icc a b) :=
      measure_mono (iUnion₂_subset fun y _ ↦ intervalLevelSet_subset_Icc u y.1)

/-- Finite-subset tail truncation for positive-measure level sets: for `a ≤ b`, any continuous
function `u : C(Set.Icc a b, ℝ)`, and any `η > 0`, there exists a finite subset `F` of
`positiveLevelValues (⇑u)` whose remaining positive-level fibers have total union measure strictly
less than `ENNReal.ofReal η`. -/
theorem exists_finset_biUnion_compl_volume_lt {a b : ℝ} (hab : a ≤ b) (u : C(Set.Icc a b, ℝ))
    {η : ℝ} (hη : 0 < η) :
    ∃ F : Finset ℝ, (↑F : Set ℝ) ⊆ positiveLevelValues (⇑u) ∧
      volume (⋃ y ∈ positiveLevelValues (⇑u) \ ↑F, intervalLevelSet (⇑u) y) <
        ENNReal.ofReal η := by
  classical
  let B : Set ℝ := positiveLevelValues (⇑u)
  have hcount : Countable B := (countable_positiveLevelValues (⇑u)).to_subtype
  have hne_top : (∑' y : B, volume (intervalLevelSet (⇑u) y.1)) ≠ ⊤ :=
    ((tsum_volume_intervalLevelSet_le hab (⇑u)).trans_lt ENNReal.ofReal_lt_top).ne
  have hη_pos : 0 < ENNReal.ofReal η := ENNReal.ofReal_pos.mpr hη
  obtain ⟨s, hs⟩ :=
    ((tendsto_order.mp (ENNReal.tendsto_tsum_compl_atTop_zero hne_top)).2 _ hη_pos).exists
  let F : Finset ℝ := s.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨F, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_map.mp hy with ⟨z, _, rfl⟩
    exact z.2
  · have hunion : (⋃ y ∈ B \ ↑F, intervalLevelSet (⇑u) y) =
        ⋃ z : {y : B // y ∉ s}, intervalLevelSet (⇑u) z.1.1 := by
      ext x
      simp only [mem_iUnion, mem_sdiff, Finset.mem_coe, F, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, ⟨hyB, hyF⟩, hx⟩
        have hnots : (⟨y, hyB⟩ : B) ∉ s := fun hmem ↦ hyF ⟨⟨y, hyB⟩, hmem, rfl⟩
        exact ⟨⟨⟨y, hyB⟩, hnots⟩, hx⟩
      · rintro ⟨⟨⟨y, hyB⟩, hnots⟩, hx⟩
        refine ⟨y, ⟨hyB, ?_⟩, hx⟩
        rintro ⟨⟨y', hy'B⟩, hmem, rfl⟩
        exact hnots hmem
    rw [hunion]
    exact (measure_iUnion_le _).trans_lt hs

end TailTruncation

section Benchmarks

/-- The continuous identity inclusion `x ↦ (x : ℝ)` on the unit interval `Set.Icc (0 : ℝ) 1`. -/
def idIccUnit : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ (x : ℝ), continuous_subtype_val⟩

/-- Explicit equational unfolding of `idIccUnit`. -/
lemma idIccUnit_def :
    idIccUnit = ⟨fun x ↦ (x : ℝ), continuous_subtype_val⟩ :=
  rfl

@[simp, grind =]
lemma idIccUnit_apply (x : Set.Icc (0 : ℝ) 1) : idIccUnit x = (x : ℝ) :=
  rfl

/-- Every level set of `idIccUnit` has Lebesgue measure zero. -/
theorem volume_intervalLevelSet_idIccUnit (y : ℝ) :
    volume (intervalLevelSet (⇑idIccUnit) y) = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_) (Real.volume_singleton (a := y))
  rw [mem_intervalLevelSet_iff] at hx
  rcases hx with ⟨_, rfl⟩
  exact mem_singleton _

/-- The unit-interval inclusion `idIccUnit` has no positive-measure level values. -/
@[simp]
theorem positiveLevelValues_idIccUnit : positiveLevelValues (⇑idIccUnit) = ∅ := by
  rw [positiveLevelValues_coe_continuousMap]
  ext y
  simp [volume_intervalLevelSet_idIccUnit]

/-- Equivalently, `{y : ℝ | 0 < volume (intervalLevelSet (⇑idIccUnit) y)}` is empty. -/
theorem setOf_volume_intervalLevelSet_idIccUnit_pos :
    {y : ℝ | 0 < volume (intervalLevelSet (⇑idIccUnit) y)} = ∅ := by
  rw [← positiveLevelValues_coe_continuousMap, positiveLevelValues_idIccUnit]

/-- Continuous piecewise-linear function on `Set.Icc (0 : ℝ) 1` defined by
`x ↦ max 0 (min 1 (3 * x - 1))`, which vanishes on `[0, 1 / 3]`, rises linearly on
`[1 / 3, 2 / 3]`, and equals `1` on `[2 / 3, 1]`. -/
def twoPlateauUnit : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ max 0 (min 1 (3 * (x : ℝ) - 1)), by fun_prop⟩

/-- Explicit equational unfolding of `twoPlateauUnit`. -/
lemma twoPlateauUnit_def :
    twoPlateauUnit = ⟨fun x ↦ max 0 (min 1 (3 * (x : ℝ) - 1)), by fun_prop⟩ :=
  rfl

@[simp, grind =]
lemma twoPlateauUnit_apply (x : Set.Icc (0 : ℝ) 1) :
    twoPlateauUnit x = max 0 (min 1 (3 * (x : ℝ) - 1)) :=
  rfl

/-- The `0`-level set of `twoPlateauUnit` is `[0, 1 / 3]`. -/
theorem intervalLevelSet_twoPlateauUnit_zero :
    intervalLevelSet (⇑twoPlateauUnit) 0 = Set.Icc (0 : ℝ) (1 / 3) := by
  ext x
  simp only [mem_intervalLevelSet_iff, twoPlateauUnit_apply, mem_Icc]
  constructor
  · rintro ⟨⟨hx0, _⟩, hval⟩
    refine ⟨hx0, ?_⟩
    have hmin : min (1 : ℝ) (3 * x - 1) ≤ 0 := by
      have hle : min (1 : ℝ) (3 * x - 1) ≤ max 0 (min 1 (3 * x - 1)) := le_max_right _ _
      rwa [hval] at hle
    rcases min_le_iff.mp hmin with h1 | h3
    · norm_num at h1
    · linarith
  · rintro ⟨hx0, hx13⟩
    refine ⟨⟨hx0, by linarith⟩, ?_⟩
    have hmin : min (1 : ℝ) (3 * x - 1) ≤ 0 := min_le_of_right_le (by linarith)
    exact max_eq_left hmin

/-- The `0`-level set of `twoPlateauUnit` has Lebesgue measure `1 / 3`. -/
theorem volume_intervalLevelSet_twoPlateauUnit_zero :
    volume (intervalLevelSet (⇑twoPlateauUnit) 0) = ENNReal.ofReal (1 / 3) := by
  rw [intervalLevelSet_twoPlateauUnit_zero, Real.volume_Icc, sub_zero]

/-- The `1`-level set of `twoPlateauUnit` is `[2 / 3, 1]`. -/
theorem intervalLevelSet_twoPlateauUnit_one :
    intervalLevelSet (⇑twoPlateauUnit) 1 = Set.Icc (2 / 3 : ℝ) 1 := by
  ext x
  simp only [mem_intervalLevelSet_iff, twoPlateauUnit_apply, mem_Icc]
  constructor
  · rintro ⟨⟨_, hx1⟩, hval⟩
    refine ⟨?_, hx1⟩
    rcases max_choice (0 : ℝ) (min 1 (3 * x - 1)) with hmax | hmax
    · rw [hmax] at hval
      norm_num at hval
    · rw [hmax] at hval
      have hge : (1 : ℝ) ≤ 3 * x - 1 := by
        have hle : min (1 : ℝ) (3 * x - 1) ≤ 3 * x - 1 := min_le_right _ _
        rwa [hval] at hle
      linarith
  · rintro ⟨hx23, hx1⟩
    refine ⟨⟨by linarith, hx1⟩, ?_⟩
    have hmin : min (1 : ℝ) (3 * x - 1) = 1 := min_eq_left (by linarith)
    rw [hmin]
    exact max_eq_right zero_le_one

/-- The `1`-level set of `twoPlateauUnit` has Lebesgue measure `1 / 3`. -/
theorem volume_intervalLevelSet_twoPlateauUnit_one :
    volume (intervalLevelSet (⇑twoPlateauUnit) 1) = ENNReal.ofReal (1 / 3) := by
  rw [intervalLevelSet_twoPlateauUnit_one, Real.volume_Icc]
  ring_nf

private lemma volume_intervalLevelSet_twoPlateauUnit_of_ne {y : ℝ} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    volume (intervalLevelSet (⇑twoPlateauUnit) y) = 0 := by
  refine measure_mono_null (t := {(y + 1) / 3}) (fun x hx ↦ ?_) Real.volume_singleton
  rw [mem_intervalLevelSet_iff] at hx
  rcases hx with ⟨_, hval⟩
  rw [twoPlateauUnit_apply] at hval
  rcases max_choice (0 : ℝ) (min 1 (3 * x - 1)) with hmax | hmax
  · rw [hmax] at hval
    exact False.elim (hy0 hval.symm)
  · rw [hmax] at hval
    rcases min_choice (1 : ℝ) (3 * x - 1) with hmin | hmin
    · rw [hmin] at hval
      exact False.elim (hy1 hval.symm)
    · rw [hmin] at hval
      rw [mem_singleton_iff]
      linarith

/-- The set of positive-measure level values of `twoPlateauUnit` is `{0, 1}`. -/
@[simp]
theorem positiveLevelValues_twoPlateauUnit :
    positiveLevelValues (⇑twoPlateauUnit) = {0, 1} := by
  ext y
  rw [positiveLevelValues_coe_continuousMap, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [volume_intervalLevelSet_twoPlateauUnit_zero]
  · rcases eq_or_ne y 1 with rfl | hy1
    · simp [volume_intervalLevelSet_twoPlateauUnit_one]
    · simp [hy0, hy1, volume_intervalLevelSet_twoPlateauUnit_of_ne hy0 hy1]

end Benchmarks

end Papers.arxiv_2607_02348
