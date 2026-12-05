module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Jakubowski, "The Riesz representation
   in submetric spaces and its probabilistic aspects", arXiv:2610.35661,
   https://arxiv.org/abs/2610.35661. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2610_35661.RieszRepresentation
public import Papers.arxiv_2610_35661.Submetric

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The Smirnov Space (Example `\ref{ExSmir}` and Remark `\ref{rem:comm}`)

This module formalizes Example `\ref{ExSmir}` and Remark `\ref{rem:comm}` from Section 2 of
Adam Jakubowski, *"The Riesz representation in submetric spaces and its probabilistic aspects"*
(`arXiv:2610.35661`), lines 394–422.

## Main declarations

* `SmirnovPoint`, `smirnovSetZ`, `instTopologicalSpaceSmirnovPoint`: the Smirnov space `[0, 1]`
  with neighborhoods of `0` omitting `Z = { 1 / (n + 1) | n ∈ ℕ }` and Euclidean neighborhoods
  away from `0`.
* `isSubmetricSpace_smirnovPoint`, `instT2SpaceSmirnovPoint`, `isClosed_smirnovSetZ`,
  `not_regularSpace_smirnovPoint`, `not_compactSpace_smirnovPoint`: `SmirnovPoint` is a
  Hausdorff submetric space that is neither regular nor compact.
* `smirnovBoundedContinuousEquiv` and `smirnovBorelMeasurableEquiv`: canonical coincidences
  `CB(SmirnovPoint) ≃ CB(unitInterval)` and `SmirnovPoint ≃ᵐ unitInterval` on Borel sets.
* `isCompact_singleton_zero_union_Ici`, `smirnovMeasure`, `isTightMeasureSet_smirnovMeasure`,
  `smirnovExhaustionWeight`, `exists_smirnovWeight_strictlyContinuous`: every Borel probability
  measure on `[0, 1]` lifts to a `SmirnovPoint`-tight Borel probability measure satisfying the
  explicit `{0} ∪ [a_n, 1]` exhaustion-weight bound, hence defining a strictly continuous
  functional on `SmirnovPoint →ᵇ ℝ`.
* `isStrictlyContinuous_of_normalized_positive_smirnovPoint`,
  `strictlyContinuous_iff_exists_tauTight_smirnovPoint`: every normalized positive linear
  functional on `SmirnovPoint →ᵇ ℝ` is strictly continuous and represented by a unique
  `SmirnovPoint`-tight Borel probability measure.
* `smirnovUnitIntervalTopology`, `smirnov_rem_comm`: Remark `\ref{rem:comm}`, exhibiting two
  distinct topologies on `unitInterval` with identical continuous functions and bounded continuous
  functions but different compact sets.

## Source correspondence

* Example `\ref{ExSmir}` (`Rieszrepr_clean.tex:394-419`): `SmirnovPoint` through
  `riesz_representation_smirnovPoint_via_unitInterval` (note: in the proof-level exhaustion
  construction at `Rieszrepr_clean.tex:413-416`, keeping the geometric tail sum below `1` from
  `μ((K_0)^c) ≤ 1` uses `K_0 = ∅`, `K_{n+1} = {0} ∪ [a_n, 1]`, and prefactor `4` via
  `stepExhaustionWeight (smirnovExhaustionSets a) 4`).
* Remark `\ref{rem:comm}` (`Rieszrepr_clean.tex:420-422`): `smirnovUnitIntervalTopology`,
  `smirnov_rem_comm`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_35661

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal Topology

noncomputable section

/-! ### Carrier, set Z, and Smirnov topology -/

/-- Underlying point of the Smirnov space `[0, 1]`, distinguishing the Smirnov topology from
the standard metric topology on `unitInterval`. -/
@[ext]
structure SmirnovPoint where
  /-- Underlying point in the unit interval `[0, 1]`. -/
  val : unitInterval

/-- Canonical bijection between `SmirnovPoint` and `unitInterval`. -/
def toUnitIntervalEquiv : SmirnovPoint ≃ unitInterval where
  toFun := SmirnovPoint.val
  invFun := SmirnovPoint.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Defining formula for `toUnitIntervalEquiv`. -/
theorem toUnitIntervalEquiv_def :
    toUnitIntervalEquiv = ⟨SmirnovPoint.val, SmirnovPoint.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by
  unfold toUnitIntervalEquiv
  rfl

/-- Evaluation of `toUnitIntervalEquiv`. -/
@[simp]
theorem toUnitIntervalEquiv_apply (x : SmirnovPoint) : toUnitIntervalEquiv x = x.val := by
  unfold toUnitIntervalEquiv
  rfl

/-- Evaluation of `toUnitIntervalEquiv.symm`. -/
@[simp]
theorem toUnitIntervalEquiv_symm_apply (t : unitInterval) :
    toUnitIntervalEquiv.symm t = ⟨t⟩ := by
  unfold toUnitIntervalEquiv
  rfl

instance instZeroSmirnovPoint : Zero SmirnovPoint := ⟨⟨0⟩⟩

/-- Value of `0 : SmirnovPoint` in `unitInterval`. -/
@[simp]
theorem smirnovPoint_val_zero : (0 : SmirnovPoint).val = 0 :=
  rfl

/-- Constructor equality for `0 : SmirnovPoint`. -/
@[simp]
theorem smirnovPoint_mk_zero : (⟨0⟩ : SmirnovPoint) = 0 :=
  rfl

instance instNonemptySmirnovPoint : Nonempty SmirnovPoint := ⟨0⟩

/-- The harmonic sequence `Z = { 1 / (n + 1) | n ∈ ℕ }` in `SmirnovPoint`. -/
def smirnovSetZ : Set SmirnovPoint :=
  { x : SmirnovPoint | ∃ n : ℕ, (x.val : ℝ) = 1 / ((n : ℝ) + 1) }

/-- Defining formula for `smirnovSetZ`. -/
theorem smirnovSetZ_def :
    smirnovSetZ = { x : SmirnovPoint | ∃ n : ℕ, (x.val : ℝ) = 1 / ((n : ℝ) + 1) } := by
  unfold smirnovSetZ
  rfl

/-- Membership characterization for `smirnovSetZ`. -/
@[simp]
theorem mem_smirnovSetZ_iff (x : SmirnovPoint) :
    x ∈ smirnovSetZ ↔ ∃ n : ℕ, (x.val : ℝ) = 1 / ((n : ℝ) + 1) :=
  Iff.rfl

/-- `0` does not lie in `smirnovSetZ`. -/
theorem zero_notMem_smirnovSetZ : (0 : SmirnovPoint) ∉ smirnovSetZ := by
  rintro ⟨n, hn⟩
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  simp only [smirnovPoint_val_zero, Set.Icc.coe_zero] at hn
  linarith

/-- The Smirnov topology `τ` on `[0, 1]`, whose neighborhoods of `0` exclude `smirnovSetZ` while
neighborhoods of nonzero points agree with Euclidean neighborhoods. -/
instance instTopologicalSpaceSmirnovPoint : TopologicalSpace SmirnovPoint where
  IsOpen U :=
    ∀ x ∈ U,
      (x.val = 0 →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ y : SmirnovPoint, |(y.val : ℝ)| < δ → y ∉ smirnovSetZ → y ∈ U) ∧
      (x.val ≠ 0 →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ y : SmirnovPoint, |(y.val : ℝ) - x.val| < δ → y ∈ U)
  isOpen_univ := fun _ _ ↦ ⟨fun _ ↦ ⟨1, one_pos, fun _ _ _ ↦ trivial⟩,
    fun _ ↦ ⟨1, one_pos, fun _ _ ↦ trivial⟩⟩
  isOpen_inter s t hs ht x hx := by
    refine ⟨fun hx0 ↦ ?_, fun hx0 ↦ ?_⟩
    · obtain ⟨δ₁, hδ₁, hs₁⟩ := (hs x hx.1).1 hx0
      obtain ⟨δ₂, hδ₂, ht₂⟩ := (ht x hx.2).1 hx0
      exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hyZ ↦
        ⟨hs₁ y (hy.trans_le (min_le_left _ _)) hyZ,
         ht₂ y (hy.trans_le (min_le_right _ _)) hyZ⟩⟩
    · obtain ⟨δ₁, hδ₁, hs₁⟩ := (hs x hx.1).2 hx0
      obtain ⟨δ₂, hδ₂, ht₂⟩ := (ht x hx.2).2 hx0
      exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦
        ⟨hs₁ y (hy.trans_le (min_le_left _ _)),
         ht₂ y (hy.trans_le (min_le_right _ _))⟩⟩
  isOpen_sUnion S hS x hx := by
    rcases Set.mem_sUnion.mp hx with ⟨U, hUS, hxU⟩
    refine ⟨fun hx0 ↦ ?_, fun hx0 ↦ ?_⟩
    · obtain ⟨δ, hδ, hsub⟩ := (hS U hUS x hxU).1 hx0
      exact ⟨δ, hδ, fun y hy hyZ ↦ Set.mem_sUnion.mpr ⟨U, hUS, hsub y hy hyZ⟩⟩
    · obtain ⟨δ, hδ, hsub⟩ := (hS U hUS x hxU).2 hx0
      exact ⟨δ, hδ, fun y hy ↦ Set.mem_sUnion.mpr ⟨U, hUS, hsub y hy⟩⟩

/-- Neighborhood characterization of open sets in `SmirnovPoint`. -/
theorem isOpen_smirnovPoint_iff (U : Set SmirnovPoint) :
    IsOpen U ↔
      ∀ x ∈ U,
        (x.val = 0 →
          ∃ δ : ℝ, 0 < δ ∧
            ∀ y : SmirnovPoint, |(y.val : ℝ)| < δ → y ∉ smirnovSetZ → y ∈ U) ∧
        (x.val ≠ 0 →
          ∃ δ : ℝ, 0 < δ ∧
            ∀ y : SmirnovPoint, |(y.val : ℝ) - x.val| < δ → y ∈ U) :=
  Iff.rfl

/-- The identity map `SmirnovPoint → unitInterval` is continuous. -/
theorem continuous_smirnovToUnitInterval : Continuous (fun x : SmirnovPoint ↦ x.val) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_smirnovPoint_iff]
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x.val hx
  refine ⟨fun hx0 ↦ ⟨δ, hδ, fun y hy _ ↦ hball ?_⟩,
    fun _ ↦ ⟨δ, hδ, fun y hy ↦ hball ?_⟩⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hx0]
    simpa using hy
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact hy

/-- The Smirnov topology is finer than the induced `unitInterval` metric topology. -/
theorem le_unitInterval_topology :
    instTopologicalSpaceSmirnovPoint ≤ TopologicalSpace.induced SmirnovPoint.val inferInstance :=
  continuous_iff_le_induced.mp continuous_smirnovToUnitInterval

/-! ### Submetric, Hausdorff, non-regular, and non-compact properties -/

/-- `SmirnovPoint` is a submetric space via the standard Euclidean metric on `unitInterval`. -/
theorem isSubmetricSpace_smirnovPoint : IsSubmetricSpace SmirnovPoint := by
  let d : MetricSpace SmirnovPoint :=
    MetricSpace.induced SmirnovPoint.val toUnitIntervalEquiv.injective inferInstance
  rw [isSubmetricSpace_iff]
  refine ⟨d, TopologicalSpace.le_def.mpr fun U hU ↦ ?_⟩
  rw [isOpen_smirnovPoint_iff]
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := (@Metric.isOpen_iff SmirnovPoint d.toPseudoMetricSpace U).mp hU x hx
  refine ⟨fun hx0 ↦ ⟨δ, hδ, fun y hy _ ↦ hball ?_⟩,
    fun _ ↦ ⟨δ, hδ, fun y hy ↦ hball ?_⟩⟩
  · change @dist SmirnovPoint d.toPseudoMetricSpace.toDist y x < δ
    change dist y.val x.val < δ
    rw [Subtype.dist_eq, Real.dist_eq, hx0]
    simpa using hy
  · change @dist SmirnovPoint d.toPseudoMetricSpace.toDist y x < δ
    change dist y.val x.val < δ
    rw [Subtype.dist_eq, Real.dist_eq]
    exact hy

instance instT2SpaceSmirnovPoint : T2Space SmirnovPoint :=
  isSubmetricSpace_smirnovPoint.t2Space

/-- The harmonic set `smirnovSetZ` is closed in `SmirnovPoint`. -/
theorem isClosed_smirnovSetZ : IsClosed smirnovSetZ := by
  rw [← isOpen_compl_iff, isOpen_smirnovPoint_iff]
  intro x hx
  refine ⟨fun _ ↦ ⟨1, one_pos, fun _ _ hyZ ↦ hyZ⟩, fun hx0 ↦ ?_⟩
  have hx_pos : 0 < (x.val : ℝ) :=
    lt_of_le_of_ne x.val.2.1 (Ne.symm (unitInterval.coe_ne_zero.mpr hx0))
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (x.val : ℝ))
  let S : Finset ℕ := Finset.range (N + 1)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  let g : ℕ → ℝ := fun n ↦ |(1 : ℝ) / ((n : ℝ) + 1) - x.val|
  let d₀ : ℝ := S.inf' hS_ne g
  have hd₀_pos : 0 < d₀ := by
    rw [Finset.lt_inf'_iff]
    intro n _
    refine abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hx ⟨n, heq.symm⟩)
  refine ⟨min ((x.val : ℝ) / 2) d₀, lt_min (half_pos hx_pos) hd₀_pos, fun y hy hyZ ↦ ?_⟩
  rcases hyZ with ⟨n, hn⟩
  have hy_gt : (x.val : ℝ) / 2 < (y.val : ℝ) := by
    have hy1 : |(y.val : ℝ) - x.val| < (x.val : ℝ) / 2 := hy.trans_le (min_le_left _ _)
    linarith [(abs_lt.mp hy1).1]
  by_cases hn_lt : n < N + 1
  · have hnS : n ∈ S := Finset.mem_range.mpr hn_lt
    have hd_le : d₀ ≤ g n := Finset.inf'_le g hnS
    have hy2 : |(y.val : ℝ) - x.val| < d₀ := hy.trans_le (min_le_right _ _)
    simp only [g, ← hn] at hd_le
    linarith
  · have hn_ge : (N : ℝ) < (n : ℝ) + 1 := by
      have hle : N ≤ n := Nat.le_trans (Nat.le_succ N) (not_lt.mp hn_lt)
      have hle' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      linarith
    have h2 : 2 / (x.val : ℝ) < (n : ℝ) + 1 := hN.trans hn_ge
    have hmul : 2 < ((n : ℝ) + 1) * (x.val : ℝ) := (div_lt_iff₀ hx_pos).mp h2
    have hlt_half : 1 / ((n : ℝ) + 1) < (x.val : ℝ) / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith

private lemma mem_unitInterval_of_nat_recip (n : ℕ) :
    (1 : ℝ) / ((n : ℝ) + 1) ∈ unitInterval :=
  ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

private lemma exists_notMem_smirnovSetZ_near {n : ℕ} {η : ℝ} (hη : 0 < η) :
    ∃ y : SmirnovPoint,
      y ∉ smirnovSetZ ∧
      1 / ((n : ℝ) + 2) < (y.val : ℝ) ∧
      (y.val : ℝ) < 1 / ((n : ℝ) + 1) ∧
      |(y.val : ℝ) - 1 / ((n : ℝ) + 1)| < η := by
  let a : ℝ := max (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1) - η)
  have h12 : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hsub : 1 / ((n : ℝ) + 1) - η < 1 / ((n : ℝ) + 1) := by linarith
  have ha_lt : a < 1 / ((n : ℝ) + 1) := max_lt h12 hsub
  let r : ℝ := (a + 1 / ((n : ℝ) + 1)) / 2
  have har : a < r := by dsimp [r]; linarith
  have hrb : r < 1 / ((n : ℝ) + 1) := by dsimp [r]; linarith
  have hr_pos : 0 < r := lt_trans (by positivity) (lt_of_le_of_lt (le_max_left _ _) har)
  have hr_le : r ≤ 1 := hrb.le.trans (mem_unitInterval_of_nat_recip n).2
  let y : SmirnovPoint := ⟨⟨r, hr_pos.le, hr_le⟩⟩
  refine ⟨y, ?_, (le_max_left _ _).trans_lt har, hrb, ?_⟩
  · rintro ⟨m, hm⟩
    change r = 1 / ((m : ℝ) + 1) at hm
    have hm_lt : 1 / ((m : ℝ) + 1) < 1 / ((n : ℝ) + 1) := hm ▸ hrb
    have hn_lt_m : (n : ℝ) + 1 < (m : ℝ) + 1 :=
      (one_div_lt_one_div (by positivity) (by positivity)).mp hm_lt
    have hn_lt_m' : n < m := by exact_mod_cast (by linarith : (n : ℝ) < (m : ℝ))
    have hm_ge : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by
      have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (hn_lt_m' : n + 1 ≤ m)
      linarith
    have hm_le : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) hm_ge
    have hgt : 1 / ((n : ℝ) + 2) < r := (le_max_left _ _).trans_lt har
    linarith
  · rw [abs_of_neg (sub_neg.mpr hrb), neg_sub]
    have h1 : 1 / ((n : ℝ) + 1) - η ≤ a := le_max_right _ _
    linarith

/-- Any open neighborhood of `0` meets any open superset of `smirnovSetZ`. -/
theorem not_disjoint_nhds_zero_smirnovSetZ :
    ∀ U V : Set SmirnovPoint, IsOpen U → IsOpen V →
      (⟨0⟩ : SmirnovPoint) ∈ U → smirnovSetZ ⊆ V → (U ∩ V).Nonempty := by
  intro U V hU hV h0U hZV
  obtain ⟨δ, hδ, hU_sub⟩ := (isOpen_smirnovPoint_iff U).mp hU ⟨0⟩ h0U |>.1 rfl
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let z : SmirnovPoint := ⟨⟨1 / ((n : ℝ) + 1), mem_unitInterval_of_nat_recip n⟩⟩
  have hzZ : z ∈ smirnovSetZ := ⟨n, rfl⟩
  have hz0 : z.val ≠ 0 := by
    intro h0
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have : (z.val : ℝ) = 0 := congrArg Subtype.val h0
    change 1 / ((n : ℝ) + 1) = 0 at this
    linarith
  obtain ⟨η, hη, hV_sub⟩ := (isOpen_smirnovPoint_iff V).mp hV z (hZV hzZ) |>.2 hz0
  obtain ⟨y, hyZ, -, hy_lt, hy_eta⟩ := exists_notMem_smirnovSetZ_near (n := n) hη
  refine ⟨y, hU_sub y ?_ hyZ, hV_sub y hy_eta⟩
  rw [abs_of_nonneg y.val.2.1]
  exact hy_lt.trans hn

/-- `SmirnovPoint` is not a regular topological space. -/
theorem not_regularSpace_smirnovPoint : ¬ RegularSpace SmirnovPoint := by
  intro hreg
  have hdisj : Disjoint (𝓝ˢ smirnovSetZ) (𝓝 (0 : SmirnovPoint)) :=
    RegularSpace.regular isClosed_smirnovSetZ zero_notMem_smirnovSetZ
  obtain ⟨V₁, hV₁, U₁, hU₁, hVU⟩ := Filter.disjoint_iff.mp hdisj
  obtain ⟨V, hV_open, hZV, hVV₁⟩ := mem_nhdsSet_iff_exists.mp hV₁
  obtain ⟨U, hUU₁, hU_open, h0U⟩ := mem_nhds_iff.mp hU₁
  obtain ⟨y, hyU, hyV⟩ :=
    not_disjoint_nhds_zero_smirnovSetZ U V hU_open hV_open h0U hZV
  exact Set.disjoint_left.mp hVU (hVV₁ hyV) (hUU₁ hyU)

/-- `SmirnovPoint` is not compact. -/
theorem not_compactSpace_smirnovPoint : ¬ CompactSpace SmirnovPoint := by
  intro hcomp
  let U : Option ℕ → Set SmirnovPoint
    | none => smirnovSetZᶜ
    | some n =>
      { y : SmirnovPoint |
        |(y.val : ℝ) - 1 / ((n : ℝ) + 1)| < 1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) }
  have hU_open : ∀ i : Option ℕ, IsOpen (U i) := by
    intro i
    cases i with
    | none => exact isClosed_smirnovSetZ.isOpen_compl
    | some n =>
      exact Metric.isOpen_ball.preimage
        (continuous_subtype_val.comp continuous_smirnovToUnitInterval)
  have hU_cov : Set.univ ⊆ ⋃ i : Option ℕ, U i := by
    intro x _
    by_cases hx : x ∈ smirnovSetZ
    · rcases hx with ⟨n, hn⟩
      refine Set.mem_iUnion.mpr ⟨some n, ?_⟩
      change |(x.val : ℝ) - 1 / ((n : ℝ) + 1)| < 1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))
      rw [hn, sub_self, abs_zero]
      positivity
    · exact Set.mem_iUnion.mpr ⟨none, hx⟩
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
  let s : Finset ℕ := t.preimage Option.some (fun _ _ _ _ h ↦ Option.some.inj h)
  let m : ℕ := s.sup id + 1
  let z : SmirnovPoint := ⟨⟨1 / ((m : ℝ) + 1), mem_unitInterval_of_nat_recip m⟩⟩
  have hz_cov : z ∈ ⋃ i ∈ t, U i := ht_cov trivial
  rcases Set.mem_iUnion₂.mp hz_cov with ⟨i, hit, hzi⟩
  cases i with
  | none => exact hzi ⟨m, rfl⟩
  | some n =>
    have hns : n ∈ s := Finset.mem_preimage.mpr hit
    have hnm : n < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) hns)
    have hn_succ_le : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by
      have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (hnm : n + 1 ≤ m)
      linarith
    have hrec : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) hn_succ_le
    have hdiff :
        1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    have hgap :
        1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) < |(z.val : ℝ) - 1 / ((n : ℝ) + 1)| := by
      have hpos_prod : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
      have hhalf :
          1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) <
            1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        rw [one_div_lt_one_div (by positivity) hpos_prod]
        linarith
      have hge : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ |(z.val : ℝ) - 1 / ((n : ℝ) + 1)| := by
        rw [← hdiff]
        have hlt : (z.val : ℝ) < 1 / ((n : ℝ) + 1) := by
          change 1 / ((m : ℝ) + 1) < 1 / ((n : ℝ) + 1)
          exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hnm)
        rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
        change 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1)
        linarith
      exact hhalf.trans_le hge
    change |(z.val : ℝ) - 1 / ((n : ℝ) + 1)| < 1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) at hzi
    linarith

/-! ### Coincidence of bounded continuous functions and Borel σ-algebras -/

/-- A function `f : unitInterval → ℝ` is continuous in the standard topology if and only if
`fun x : SmirnovPoint ↦ f x.val` is continuous in the Smirnov topology. -/
theorem continuous_smirnov_comp_iff (f : unitInterval → ℝ) :
    Continuous (fun x : SmirnovPoint ↦ f x.val) ↔ Continuous f := by
  constructor
  · intro hf
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    by_cases ht₀ : t₀ = 0
    · subst ht₀
      let U : Set SmirnovPoint :=
        (fun x : SmirnovPoint ↦ f x.val) ⁻¹' Metric.ball (f 0) (ε / 2)
      have hU_open : IsOpen U := hf.isOpen_preimage _ Metric.isOpen_ball
      have h0U : (0 : SmirnovPoint) ∈ U := by
        simp only [U, Set.mem_preimage, smirnovPoint_val_zero, Metric.mem_ball, dist_self]
        exact half_pos hε
      obtain ⟨δ, hδ, hU_sub⟩ := (isOpen_smirnovPoint_iff U).mp hU_open 0 h0U |>.1 rfl
      refine ⟨δ, hδ, fun t ht ↦ ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero] at ht
      let y : SmirnovPoint := ⟨t⟩
      by_cases hyZ : y ∈ smirnovSetZ
      · rcases hyZ with ⟨n, hn⟩
        have hy0 : y.val ≠ 0 := by
          intro h0
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have : (t : ℝ) = 0 := congrArg Subtype.val h0
          linarith
        let V : Set SmirnovPoint :=
          (fun x : SmirnovPoint ↦ f x.val) ⁻¹' Metric.ball (f t) (ε / 2)
        have hV_open : IsOpen V := hf.isOpen_preimage _ Metric.isOpen_ball
        have hyV : y ∈ V := by
          simp only [V, Set.mem_preimage, Metric.mem_ball, dist_self, y]
          exact half_pos hε
        obtain ⟨η, hη, hV_sub⟩ := (isOpen_smirnovPoint_iff V).mp hV_open y hyV |>.2 hy0
        obtain ⟨y', hy'Z, -, hy'_lt, hy'_eta⟩ := exists_notMem_smirnovSetZ_near (n := n) hη
        have hy'_delta : |(y'.val : ℝ)| < δ := by
          rw [abs_of_nonneg y'.val.2.1]
          have ht_delta : (t : ℝ) < δ := (abs_of_nonneg t.2.1) ▸ ht
          exact hy'_lt.trans (hn ▸ ht_delta)
        have hy'_U : |f y'.val - f 0| < ε / 2 := by
          simpa [U, Real.dist_eq] using hU_sub y' hy'_delta hy'Z
        have hy'_V : |f y'.val - f t| < ε / 2 := by
          have hy'_eta' : |(y'.val : ℝ) - y.val| < η := by
            rw [show (y.val : ℝ) = 1 / ((n : ℝ) + 1) from hn]
            exact hy'_eta
          simpa [V, Real.dist_eq] using hV_sub y' hy'_eta'
        rw [Real.dist_eq]
        calc
          |f t - f 0| = |(f t - f y'.val) + (f y'.val - f 0)| := by ring_nf
          _ ≤ |f t - f y'.val| + |f y'.val - f 0| := abs_add_le _ _
          _ = |f y'.val - f t| + |f y'.val - f 0| := by rw [abs_sub_comm]
          _ < ε / 2 + ε / 2 := add_lt_add hy'_V hy'_U
          _ = ε := add_halves ε
      · have hyU : y ∈ U := hU_sub y ht hyZ
        change dist (f t) (f 0) < ε / 2 at hyU
        exact lt_trans hyU (half_lt_self hε)
    · let x₀ : SmirnovPoint := ⟨t₀⟩
      let U : Set SmirnovPoint :=
        (fun x : SmirnovPoint ↦ f x.val) ⁻¹' Metric.ball (f t₀) ε
      have hU_open : IsOpen U := hf.isOpen_preimage _ Metric.isOpen_ball
      have hx₀U : x₀ ∈ U := by
        simp only [U, Set.mem_preimage, Metric.mem_ball, dist_self, x₀]
        exact hε
      obtain ⟨δ, hδ, hU_sub⟩ := (isOpen_smirnovPoint_iff U).mp hU_open x₀ hx₀U |>.2 ht₀
      refine ⟨δ, hδ, fun t ht ↦ ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq] at ht
      simpa [U, x₀] using hU_sub ⟨t⟩ ht
  · intro hf
    exact hf.comp continuous_smirnovToUnitInterval

/-- Canonical equivalence `CB(SmirnovPoint) ≃ CB(unitInterval)`. -/
def smirnovBoundedContinuousEquiv : (SmirnovPoint →ᵇ ℝ) ≃ (unitInterval →ᵇ ℝ) where
  toFun f :=
    BoundedContinuousFunction.mk
      ⟨fun t : unitInterval ↦ f ⟨t⟩,
        (continuous_smirnov_comp_iff (fun t : unitInterval ↦ f ⟨t⟩)).mp f.continuous⟩
      (let ⟨C, hC⟩ := f.map_bounded'; ⟨C, fun t₁ t₂ ↦ hC ⟨t₁⟩ ⟨t₂⟩⟩)
  invFun g :=
    BoundedContinuousFunction.mk
      ⟨fun x : SmirnovPoint ↦ g x.val, g.continuous.comp continuous_smirnovToUnitInterval⟩
      (let ⟨C, hC⟩ := g.map_bounded'; ⟨C, fun x y ↦ hC x.val y.val⟩)
  left_inv _ := BoundedContinuousFunction.ext fun _ ↦ rfl
  right_inv _ := BoundedContinuousFunction.ext fun _ ↦ rfl

/-- Evaluation of `smirnovBoundedContinuousEquiv`. -/
@[simp]
theorem smirnovBoundedContinuousEquiv_apply (f : SmirnovPoint →ᵇ ℝ) (t : unitInterval) :
    smirnovBoundedContinuousEquiv f t = f ⟨t⟩ := by
  unfold smirnovBoundedContinuousEquiv
  rfl

/-- Evaluation of `smirnovBoundedContinuousEquiv.symm`. -/
@[simp]
theorem smirnovBoundedContinuousEquiv_symm_apply (g : unitInterval →ᵇ ℝ) (x : SmirnovPoint) :
    smirnovBoundedContinuousEquiv.symm g x = g x.val := by
  unfold smirnovBoundedContinuousEquiv
  rfl

/-- `smirnovBoundedContinuousEquiv.symm` preserves the constant unit function `1`. -/
@[simp]
theorem smirnovBoundedContinuousEquiv_symm_one :
    smirnovBoundedContinuousEquiv.symm 1 = 1 :=
  BoundedContinuousFunction.ext fun _ ↦ rfl

/-- `smirnovBoundedContinuousEquiv.symm` preserves addition. -/
theorem smirnovBoundedContinuousEquiv_symm_add (g₁ g₂ : unitInterval →ᵇ ℝ) :
    smirnovBoundedContinuousEquiv.symm (g₁ + g₂) =
      smirnovBoundedContinuousEquiv.symm g₁ + smirnovBoundedContinuousEquiv.symm g₂ :=
  BoundedContinuousFunction.ext fun _ ↦ rfl

/-- `smirnovBoundedContinuousEquiv.symm` preserves scalar multiplication. -/
theorem smirnovBoundedContinuousEquiv_symm_smul (c : ℝ) (g : unitInterval →ᵇ ℝ) :
    smirnovBoundedContinuousEquiv.symm (c • g) =
      c • smirnovBoundedContinuousEquiv.symm g :=
  BoundedContinuousFunction.ext fun _ ↦ rfl

/-- `smirnovBoundedContinuousEquiv.symm` preserves nonnegativity. -/
theorem smirnovBoundedContinuousEquiv_symm_nonneg {g : unitInterval →ᵇ ℝ} (hg : 0 ≤ g) :
    0 ≤ smirnovBoundedContinuousEquiv.symm g :=
  fun x ↦ hg x.val

instance instMeasurableSpaceSmirnovPoint : MeasurableSpace SmirnovPoint :=
  borel SmirnovPoint

instance instBorelSpaceSmirnovPoint : BorelSpace SmirnovPoint :=
  ⟨rfl⟩

/-- Borel measurable isomorphism `SmirnovPoint ≃ᵐ unitInterval`. -/
def smirnovBorelMeasurableEquiv : SmirnovPoint ≃ᵐ unitInterval where
  toEquiv := toUnitIntervalEquiv
  measurable_toFun := continuous_smirnovToUnitInterval.measurable
  measurable_invFun := by
    refine measurable_generateFrom fun U hU ↦ ?_
    have hU_open : IsOpen U := hU
    let W : Set unitInterval := toUnitIntervalEquiv.symm ⁻¹' U
    have hW_eq : W = (W \ {(0 : unitInterval)}) ∪ (W ∩ {(0 : unitInterval)}) := by
      ext t
      by_cases ht : t = 0 <;> simp [ht]
    rw [show toUnitIntervalEquiv.symm ⁻¹' U = W from rfl, hW_eq]
    refine MeasurableSet.union ?_ ?_
    · have hopen : IsOpen (W \ {(0 : unitInterval)}) := by
        rw [Metric.isOpen_iff]
        intro t ht
        have ht0 : t ≠ 0 := fun h0 ↦ ht.2 (by simp [h0])
        have ht_pos : (0 : ℝ) < (t : ℝ) :=
          lt_of_le_of_ne t.2.1 (Ne.symm (unitInterval.coe_ne_zero.mpr ht0))
        obtain ⟨δ, hδ, hU_sub⟩ := (isOpen_smirnovPoint_iff U).mp hU_open ⟨t⟩ ht.1 |>.2 ht0
        refine ⟨min δ (t : ℝ), lt_min hδ ht_pos, fun s hs ↦ ?_⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hs
        have hs_pos : (0 : ℝ) < (s : ℝ) := by
          have hst : |(s : ℝ) - t| < (t : ℝ) := hs.trans_le (min_le_right _ _)
          linarith [(abs_lt.mp hst).1]
        refine ⟨hU_sub ⟨s⟩ (hs.trans_le (min_le_left _ _)), fun hs0 ↦ ?_⟩
        have hs0' : (s : ℝ) = 0 := congrArg Subtype.val (by simpa using hs0)
        linarith
      exact hopen.measurableSet
    · by_cases h0 : (0 : unitInterval) ∈ W
      · have hsingleton : W ∩ {(0 : unitInterval)} = {(0 : unitInterval)} :=
          Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h0)
        rw [hsingleton]
        exact (isClosed_singleton (x := (0 : unitInterval))).measurableSet
      · have hempty : W ∩ {(0 : unitInterval)} = ∅ := by
          ext t
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨htW, rfl⟩
          exact h0 htW
        rw [hempty]
        exact MeasurableSet.empty

/-- Defining formula for `smirnovBorelMeasurableEquiv`. -/
theorem smirnovBorelMeasurableEquiv_def :
    smirnovBorelMeasurableEquiv.toEquiv = toUnitIntervalEquiv := by
  unfold smirnovBorelMeasurableEquiv
  rfl

/-- Evaluation of `smirnovBorelMeasurableEquiv`. -/
@[simp]
theorem smirnovBorelMeasurableEquiv_apply (x : SmirnovPoint) :
    smirnovBorelMeasurableEquiv x = x.val := by
  unfold smirnovBorelMeasurableEquiv
  rfl

/-- Evaluation of `smirnovBorelMeasurableEquiv.symm`. -/
@[simp]
theorem smirnovBorelMeasurableEquiv_symm_apply (t : unitInterval) :
    smirnovBorelMeasurableEquiv.symm t = ⟨t⟩ := by
  unfold smirnovBorelMeasurableEquiv
  rfl

/-! ### Tightness, explicit exhaustion weight, and Riesz representation on SmirnovPoint -/

/-- Every set `{0} ∪ [a, 1]` with `0 < a` is compact in `SmirnovPoint`. -/
theorem isCompact_singleton_zero_union_Ici {a : ℝ} (ha0 : 0 < a) :
    IsCompact { x : SmirnovPoint | x.val = 0 ∨ a ≤ (x.val : ℝ) } := by
  have heq :
      { x : SmirnovPoint | x.val = 0 ∨ a ≤ (x.val : ℝ) } =
        {(0 : SmirnovPoint)} ∪ { x : SmirnovPoint | a ≤ (x.val : ℝ) } := by
    ext x
    simp [SmirnovPoint.ext_iff]
  rw [heq]
  refine isCompact_singleton.union ?_
  rw [isCompact_iff_finite_subcover]
  intro ι U hU_open hU_cov
  let K_unit : Set unitInterval := { t : unitInterval | a ≤ (t : ℝ) }
  have hK_closed : IsClosed K_unit :=
    isClosed_Ici.preimage continuous_subtype_val
  have hK_comp : IsCompact K_unit := hK_closed.isCompact
  let V : ι → Set unitInterval :=
    fun i ↦ (SmirnovPoint.mk ⁻¹' U i) ∩ { t : unitInterval | a / 2 < (t : ℝ) }
  have hV_open : ∀ i : ι, IsOpen (V i) := by
    intro i
    rw [Metric.isOpen_iff]
    intro t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := lt_trans (half_pos ha0) ht.2
    have ht0 : t ≠ 0 := unitInterval.coe_ne_zero.mp ht_pos.ne'
    obtain ⟨δ, hδ, hU_sub⟩ :=
      (isOpen_smirnovPoint_iff (U i)).mp (hU_open i) ⟨t⟩ ht.1 |>.2 ht0
    refine ⟨min δ ((t : ℝ) - a / 2), lt_min hδ (sub_pos.mpr ht.2), fun s hs ↦ ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hs
    refine ⟨hU_sub ⟨s⟩ (hs.trans_le (min_le_left _ _)), ?_⟩
    change a / 2 < (s : ℝ)
    have hst : |(s : ℝ) - t| < (t : ℝ) - a / 2 := hs.trans_le (min_le_right _ _)
    linarith [(abs_lt.mp hst).1]
  have hV_cov : K_unit ⊆ ⋃ i : ι, V i := by
    intro t ht
    have hmem : (⟨t⟩ : SmirnovPoint) ∈ ⋃ i : ι, U i := hU_cov ht
    rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
    refine Set.mem_iUnion.mpr ⟨i, hi, ?_⟩
    change a / 2 < (t : ℝ)
    change a ≤ (t : ℝ) at ht
    linarith
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover V hV_open hV_cov
  refine ⟨s, fun x hx ↦ ?_⟩
  have hx_cov := hs hx
  rcases Set.mem_iUnion₂.mp hx_cov with ⟨i, his, hi⟩
  exact Set.mem_iUnion₂.mpr ⟨i, his, hi.1⟩

/-- For any Borel probability measure `μ` on `unitInterval`, there exists a strictly decreasing
sequence `a_n ↘ 0` such that `μ (({0} ∪ [a_n, 1])ᶜ) < 1 / 4^(n + 1)`. -/
theorem exists_antitone_tendsto_zero_smirnov_tail (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] :
    ∃ a : ℕ → ℝ,
      StrictAnti a ∧
      (∀ n : ℕ, 0 < a n ∧ a n ≤ 1) ∧
      Tendsto a atTop (𝓝 0) ∧
      ∀ n : ℕ,
        μ ({ t : unitInterval | t = 0 ∨ a n ≤ (t : ℝ) }ᶜ) <
          ENNReal.ofReal ((1 / 4 : ℝ) ^ (n + 1)) := by
  let E : ℕ → Set unitInterval :=
    fun k ↦ { t : unitInterval | 0 < (t : ℝ) ∧ (t : ℝ) < 1 / ((k : ℝ) + 1) }
  have hE_meas : ∀ k : ℕ, NullMeasurableSet (E k) μ := fun k ↦
    ((isOpen_Ioi.preimage continuous_subtype_val).inter
      (isOpen_Iio.preimage continuous_subtype_val)).measurableSet.nullMeasurableSet
  have hE_anti : Antitone E := by
    intro j k hjk t ht
    refine ⟨ht.1, ht.2.trans_le ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hjk)
  have hE_inter : (⋂ k : ℕ, E k) = ∅ := by
    ext t
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, E]
    by_cases ht0 : (t : ℝ) = 0
    · exact ⟨0, fun h ↦ h.1.ne' ht0⟩
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt ht_pos
      exact ⟨k, fun h ↦ (h.2.trans hk).false⟩
  have hE_tendsto : Tendsto (fun k : ℕ ↦ μ (E k)) atTop (𝓝 0) := by
    have hfin : ∃ k : ℕ, μ (E k) ≠ ∞ := ⟨0, measure_ne_top μ _⟩
    have hlim := MeasureTheory.tendsto_measure_iInter_atTop hE_meas hE_anti hfin
    rw [hE_inter, measure_empty] at hlim
    exact hlim
  have hex_k : ∀ n : ℕ, ∃ k : ℕ, μ (E k) < ENNReal.ofReal ((1 / 4 : ℝ) ^ (n + 1)) := by
    intro n
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 4 : ℝ) ^ (n + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact ((tendsto_order.mp hE_tendsto).2 _ hpos).exists
  choose k₀ hk₀ using hex_k
  let k : ℕ → ℕ := Nat.rec (max (k₀ 0) 1) (fun n kn ↦ max (k₀ (n + 1)) (kn + 1))
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hk0_le : ∀ n : ℕ, k₀ n ≤ k n := by
    intro n
    cases n with
    | zero => exact le_max_left _ _
    | succ m => exact le_max_left _ _
  have hn_le_k : ∀ n : ℕ, n ≤ k n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ m ih => exact (Nat.succ_le_succ ih).trans (le_max_right _ _)
  let a : ℕ → ℝ := fun n ↦ 1 / ((Nat.cast (k n) : ℝ) + 1)
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro m n hmn
    exact one_div_lt_one_div_of_lt (by positivity)
      (by exact_mod_cast Nat.succ_lt_succ (hk_strict hmn))
  · intro n
    exact ⟨by positivity,
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (k n)]) (by positivity)⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n ↦ by positivity) (fun n ↦ ?_)
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ (hn_le_k n))
  · intro n
    have hcompl_eq : { t : unitInterval | t = 0 ∨ a n ≤ (t : ℝ) }ᶜ = E (k n) := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_le, E, a]
      constructor
      · rintro ⟨ht0, hta⟩
        exact ⟨lt_of_le_of_ne t.2.1 (Ne.symm (unitInterval.coe_ne_zero.mpr ht0)), hta⟩
      · rintro ⟨ht_pos, hta⟩
        exact ⟨unitInterval.coe_ne_zero.mp ht_pos.ne', hta⟩
    rw [hcompl_eq]
    exact (measure_mono (hE_anti (hk0_le n))).trans_lt (hk₀ n)

/-- Pushforward of a Borel measure `μ` on `unitInterval` to `SmirnovPoint`. -/
def smirnovMeasure (μ : Measure unitInterval) : Measure SmirnovPoint :=
  μ.map smirnovBorelMeasurableEquiv.symm

/-- Defining formula for `smirnovMeasure`. -/
theorem smirnovMeasure_def (μ : Measure unitInterval) :
    smirnovMeasure μ = μ.map smirnovBorelMeasurableEquiv.symm := by
  unfold smirnovMeasure
  rfl

/-- The lift `smirnovMeasure μ` of a probability measure `μ` on `unitInterval` is a probability
measure on `SmirnovPoint`. -/
theorem isProbabilityMeasure_smirnovMeasure (μ : Measure unitInterval) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (smirnovMeasure μ) := by
  rw [smirnovMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    smirnovBorelMeasurableEquiv.symm.measurable.aemeasurable).2 inferInstance

/-- Every Borel probability measure on `unitInterval` lifts to a `SmirnovPoint`-tight Borel
probability measure. -/
theorem isTightMeasureSet_smirnovMeasure (μ : Measure unitInterval) [IsProbabilityMeasure μ] :
    IsTightMeasureSet {smirnovMeasure μ} := by
  obtain ⟨a, -, ha_pos, -, ha_tail⟩ := exists_antitone_tendsto_zero_smirnov_tail μ
  rw [isTightMeasureSet_singleton_iff_ofReal]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).2 _ hε).exists
  let K : Set SmirnovPoint := { x : SmirnovPoint | x.val = 0 ∨ a n ≤ (x.val : ℝ) }
  have hK_comp : IsCompact K := isCompact_singleton_zero_union_Ici (ha_pos n).1
  refine ⟨K, hK_comp, ?_⟩
  have hK_meas : MeasurableSet Kᶜ := hK_comp.isClosed.measurableSet.compl
  rw [smirnovMeasure_def, Measure.map_apply smirnovBorelMeasurableEquiv.symm.measurable hK_meas]
  have hpre :
      smirnovBorelMeasurableEquiv.symm ⁻¹' Kᶜ =
        { t : unitInterval | t = 0 ∨ a n ≤ (t : ℝ) }ᶜ := by
    ext t
    simp [K]
  rw [hpre]
  exact (ha_tail n).le.trans (ENNReal.ofReal_le_ofReal hn.le)

/-- Exhaustion sequence `K_0 = ∅`, `K_{n+1} = {0} ∪ [a_n, 1]` on `SmirnovPoint`. -/
def smirnovExhaustionSets (a : ℕ → ℝ) : ℕ → Set SmirnovPoint
  | 0 => ∅
  | n + 1 => { x : SmirnovPoint | x.val = 0 ∨ a n ≤ (x.val : ℝ) }

/-- Step exhaustion weight `v = stepExhaustionWeight (smirnovExhaustionSets a) 4` from Example
`\ref{ExSmir}`. -/
def smirnovExhaustionWeight (a : ℕ → ℝ) : SmirnovPoint → ℝ :=
  stepExhaustionWeight (smirnovExhaustionSets a) 4

/-- Defining formula for `smirnovExhaustionWeight`. -/
theorem smirnovExhaustionWeight_def (a : ℕ → ℝ) :
    smirnovExhaustionWeight a = stepExhaustionWeight (smirnovExhaustionSets a) 4 := by
  unfold smirnovExhaustionWeight
  rfl

/-- `smirnovExhaustionWeight a` vanishes at infinity whenever `a n > 0` for all `n`. -/
theorem vanishesAtInfinity_smirnovExhaustionWeight {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 < a n) :
    VanishesAtInfinity (smirnovExhaustionWeight a) := by
  rw [smirnovExhaustionWeight_def]
  refine stepExhaustionWeight_vanishesAtInfinity (fun n ↦ ?_) (by norm_num)
  cases n with
  | zero => exact isCompact_empty
  | succ m => exact isCompact_singleton_zero_union_Ici (ha m)

/-- Explicit strict-continuity estimate `|∫ f dμ_S| ≤ ‖f v‖_∞` for `v = smirnovExhaustionWeight a`
along the `{0} ∪ [a_n, 1]` exhaustion (Example `\ref{ExSmir}`, lines 412–418). -/
theorem abs_integral_le_strictSupNorm_smirnovExhaustionWeight
    (μ : Measure unitInterval) [IsProbabilityMeasure μ]
    {a : ℕ → ℝ} (ha_anti : Antitone a) (ha_pos : ∀ n : ℕ, 0 < a n)
    (ha_tendsto : Tendsto a atTop (𝓝 0))
    (ha_tail :
      ∀ n : ℕ,
        μ ({ t : unitInterval | t = 0 ∨ a n ≤ (t : ℝ) }ᶜ) ≤
          ENNReal.ofReal ((1 / 4 : ℝ) ^ (n + 1)))
    (f : SmirnovPoint →ᵇ ℝ) :
    |∫ x, f x ∂(smirnovMeasure μ)| ≤ strictSupNorm (smirnovExhaustionWeight a) f := by
  have hprobS : IsProbabilityMeasure (smirnovMeasure μ) := isProbabilityMeasure_smirnovMeasure μ
  let K : ℕ → Set SmirnovPoint := smirnovExhaustionSets a
  have hK_mono : Monotone K := by
    intro m n hmn
    cases m with
    | zero => exact Set.empty_subset _
    | succ m' =>
      cases n with
      | zero => exact (Nat.not_succ_le_zero m' hmn).elim
      | succ n' =>
        intro x hx
        rcases hx with hx0 | hxa
        · exact Or.inl hx0
        · exact Or.inr ((ha_anti (Nat.succ_le_succ_iff.mp hmn)).trans hxa)
  have hK_comp : ∀ n : ℕ, IsCompact (K n) := by
    intro n
    cases n with
    | zero => exact isCompact_empty
    | succ m => exact isCompact_singleton_zero_union_Ici (ha_pos m)
  have hK_meas : ∀ n : ℕ, MeasurableSet (K n) := fun n ↦ (hK_comp n).isClosed.measurableSet
  let A : ℕ → Set SmirnovPoint := fun n ↦ K (n + 1) \ K n
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
    (hK_meas (n + 1)).diff (hK_meas n)
  have hA_disj : Pairwise (Disjoint on A) := by
    have hlt_disj : ∀ {m n : ℕ}, m < n → Disjoint (A m) (A n) := by
      intro m n hlt
      rw [Set.disjoint_left]
      intro x hxm hxn
      exact hxn.2 (hK_mono hlt hxm.1)
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hlt_disj hlt
    · exact (hlt_disj hgt).symm
  have hA_union : (⋃ n : ℕ, A n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx_ex : ∃ n : ℕ, x ∈ K n := by
      by_cases hx0 : x.val = 0
      · exact ⟨1, Or.inl hx0⟩
      · have hx_pos : (0 : ℝ) < (x.val : ℝ) :=
          lt_of_le_of_ne x.val.2.1 (Ne.symm (unitInterval.coe_ne_zero.mpr hx0))
        obtain ⟨m, hm⟩ := ((tendsto_order.mp ha_tendsto).2 _ hx_pos).exists
        exact ⟨m + 1, Or.inr hm.le⟩
    classical
    let k0 := Nat.find hx_ex
    have hk0_pos : 0 < k0 := by
      by_contra! hk0
      have hk00 : k0 = 0 := Nat.le_zero.mp hk0
      have hx0 : x ∈ K 0 := hk00 ▸ Nat.find_spec hx_ex
      exact hx0
    refine ⟨k0 - 1, ?_⟩
    have hsucc : k0 - 1 + 1 = k0 := Nat.sub_add_cancel hk0_pos
    dsimp only [A]
    rw [hsucc]
    refine ⟨Nat.find_spec hx_ex, ?_⟩
    exact Nat.find_min hx_ex (Nat.sub_lt hk0_pos Nat.one_pos)
  let v : SmirnovPoint → ℝ := smirnovExhaustionWeight a
  have hv_spec : VanishesAtInfinity v := vanishesAtInfinity_smirnovExhaustionWeight ha_pos
  have hf_int : Integrable (fun x ↦ f x) (smirnovMeasure μ) :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
  have hf_abs_int : Integrable (fun x ↦ |f x|) (smirnovMeasure μ) := hf_int.abs
  have h_abs_le : |∫ x, f x ∂(smirnovMeasure μ)| ≤ ∫ x, |f x| ∂(smirnovMeasure μ) :=
    MeasureTheory.abs_integral_le_integral_abs
  have h_sum_eq :
      ∫ x, |f x| ∂(smirnovMeasure μ) = ∑' n : ℕ, ∫ x in A n, |f x| ∂(smirnovMeasure μ) := by
    rw [← MeasureTheory.setIntegral_univ (μ := smirnovMeasure μ) (f := fun x ↦ |f x|), ← hA_union]
    exact MeasureTheory.integral_iUnion hA_meas hA_disj hf_abs_int.integrableOn
  let N := strictSupNorm v f
  have hN_nn : 0 ≤ N := strictSupNorm_nonneg hv_spec.bddAbove hv_spec.nonneg f
  let g : ℕ → ℝ := fun n ↦ match n with
    | 0 => 1 / 2
    | m + 1 => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff 1]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4 : ℝ)
  have hg_tsum : ∑' n : ℕ, g n = 1 := by
    rw [hg_sum.tsum_eq_zero_add]
    have hshift : ∑' m : ℕ, g (m + 1) = (1 / 4 : ℝ) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m :=
      Summable.tsum_mul_left (1 / 4 : ℝ)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    rw [hshift, tsum_geometric_two]
    norm_num [g]
  have hK0_le : (smirnovMeasure μ).real (K 0)ᶜ ≤ 1 := by
    rw [MeasureTheory.measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      ((MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq
        (MeasureTheory.measure_univ.trans ENNReal.ofReal_one.symm))
  have hKsucc_le : ∀ m : ℕ, (smirnovMeasure μ).real (K (m + 1))ᶜ ≤ (1 / 4 : ℝ) ^ (m + 1) := by
    intro m
    rw [MeasureTheory.measureReal_def, smirnovMeasure_def,
      Measure.map_apply smirnovBorelMeasurableEquiv.symm.measurable (hK_meas (m + 1)).compl]
    have hpre :
        smirnovBorelMeasurableEquiv.symm ⁻¹' (K (m + 1))ᶜ =
          { t : unitInterval | t = 0 ∨ a m ≤ (t : ℝ) }ᶜ := by
      ext t
      simp [K, smirnovExhaustionSets]
    rw [hpre]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (ha_tail m)
  have hterm_le : ∀ n : ℕ, ∫ x in A n, |f x| ∂(smirnovMeasure μ) ≤ N * g n := by
    intro n
    have hpt : ∀ x ∈ A n, |f x| ≤ N * ((1 / 2 : ℝ) * (2 : ℝ) ^ n) := by
      intro x hx
      have hvx : v x = (4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) :=
        stepExhaustionWeight_apply_of_mem_sdiff hK_mono 4 hx
      have hvx_pos : 0 < v x := by rw [hvx]; positivity
      have hpow_id : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        |f x| = |f x * v x| / v x := by
          rw [abs_mul, abs_of_pos hvx_pos, mul_div_cancel_right₀ _ hvx_pos.ne']
        _ ≤ N / v x :=
          div_le_div_of_nonneg_right (abs_mul_le_strictSupNorm hv_spec f x) hvx_pos.le
        _ = N * ((1 / 2 : ℝ) * (2 : ℝ) ^ n) := by
          rw [hvx, pow_succ']
          field_simp
          nlinarith [hpow_id]
    have hint_le :
        ∫ x in A n, |f x| ∂(smirnovMeasure μ) ≤
          ∫ _ in A n, N * ((1 / 2 : ℝ) * (2 : ℝ) ^ n) ∂(smirnovMeasure μ) :=
      MeasureTheory.setIntegral_mono_on hf_abs_int.integrableOn
        (MeasureTheory.integrableOn_const
          (hs := (MeasureTheory.measure_lt_top (smirnovMeasure μ) (A n)).ne))
        (hA_meas n) hpt
    rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hint_le
    have hA_sub : A n ⊆ (K n)ᶜ := fun _ hx ↦ hx.2
    have hmeas_le : (smirnovMeasure μ).real (A n) ≤ (smirnovMeasure μ).real (K n)ᶜ :=
      MeasureTheory.measureReal_mono hA_sub
    have hc_nn : 0 ≤ N * ((1 / 2 : ℝ) * (2 : ℝ) ^ n) := mul_nonneg hN_nn (by positivity)
    have hbound_n :
        ∫ x in A n, |f x| ∂(smirnovMeasure μ) ≤
          N * ((1 / 2 : ℝ) * (2 : ℝ) ^ n * (smirnovMeasure μ).real (K n)ᶜ) := by
      calc
        ∫ x in A n, |f x| ∂(smirnovMeasure μ)
          ≤ (smirnovMeasure μ).real (A n) * (N * ((1 / 2 : ℝ) * (2 : ℝ) ^ n)) := hint_le
        _ ≤ (smirnovMeasure μ).real (K n)ᶜ * (N * ((1 / 2 : ℝ) * (2 : ℝ) ^ n)) :=
          mul_le_mul_of_nonneg_right hmeas_le hc_nn
        _ = N * ((1 / 2 : ℝ) * (2 : ℝ) ^ n * (smirnovMeasure μ).real (K n)ᶜ) := by ring
    refine hbound_n.trans (mul_le_mul_of_nonneg_left ?_ hN_nn)
    cases n with
    | zero =>
      calc
        (1 / 2 : ℝ) * (2 : ℝ) ^ 0 * (smirnovMeasure μ).real (K 0)ᶜ
          ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ 0 * 1 := mul_le_mul_of_nonneg_left hK0_le (by positivity)
        _ = g 0 := by norm_num [g]
    | succ m =>
      calc
        (1 / 2 : ℝ) * (2 : ℝ) ^ (m + 1) * (smirnovMeasure μ).real (K (m + 1))ᶜ
          ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m + 1) * (1 / 4 : ℝ) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left (hKsucc_le m) (by positivity)
        _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by
          have hpow : (2 : ℝ) ^ (m + 1) * (1 / 4 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ (m + 1) := by
            rw [← mul_pow]; norm_num
          rw [mul_assoc, hpow, pow_succ']
          ring
        _ = g (m + 1) := rfl
  have hint_sum : Summable (fun n : ℕ ↦ ∫ x in A n, |f x| ∂(smirnovMeasure μ)) := by
    have hsum :=
      MeasureTheory.hasSum_integral_iUnion hA_meas hA_disj hf_abs_int.integrableOn
    exact hsum.summable
  calc
    |∫ x, f x ∂(smirnovMeasure μ)|
      ≤ ∫ x, |f x| ∂(smirnovMeasure μ) := h_abs_le
    _ = ∑' n : ℕ, ∫ x in A n, |f x| ∂(smirnovMeasure μ) := h_sum_eq
    _ ≤ ∑' n : ℕ, N * g n := hint_sum.tsum_le_tsum hterm_le (hg_sum.mul_left N)
    _ = N * ∑' n : ℕ, g n := hg_sum.tsum_mul_left N
    _ = N := by rw [hg_tsum, mul_one]

/-- Explicit existence of `a_n ↘ 0` and weight `v = smirnovExhaustionWeight a ∈ V_∞(τ)` witnessing
strict continuity of integration against `smirnovMeasure μ`. -/
theorem exists_smirnovWeight_strictlyContinuous (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] :
    ∃ a : ℕ → ℝ,
      StrictAnti a ∧
      (∀ n : ℕ, 0 < a n ∧ a n ≤ 1) ∧
      Tendsto a atTop (𝓝 0) ∧
      VanishesAtInfinity (smirnovExhaustionWeight a) ∧
      ∀ f : SmirnovPoint →ᵇ ℝ,
        |∫ x, f x ∂(smirnovMeasure μ)| ≤ strictSupNorm (smirnovExhaustionWeight a) f := by
  obtain ⟨a, ha_strict, ha_bounds, ha_tendsto, ha_tail⟩ :=
    exists_antitone_tendsto_zero_smirnov_tail μ
  refine ⟨a, ha_strict, ha_bounds, ha_tendsto,
    vanishesAtInfinity_smirnovExhaustionWeight (fun n ↦ (ha_bounds n).1), fun f ↦ ?_⟩
  exact abs_integral_le_strictSupNorm_smirnovExhaustionWeight μ ha_strict.antitone
    (fun n ↦ (ha_bounds n).1) ha_tendsto (fun n ↦ (ha_tail n).le) f

/-- Every Borel probability measure on `unitInterval` defines a strictly `SmirnovPoint`-continuous
functional via `smirnovMeasure μ`. -/
theorem isStrictlyContinuous_smirnovMeasure (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] :
    IsStrictlyContinuous (fun f : SmirnovPoint →ᵇ ℝ ↦ ∫ x, f x ∂(smirnovMeasure μ)) := by
  obtain ⟨a, -, -, -, hv, hbound⟩ := exists_smirnovWeight_strictlyContinuous μ
  rw [isStrictlyContinuous_iff]
  exact ⟨smirnovExhaustionWeight a, hv, hbound⟩

private lemma isStrictlyContinuous_of_compactSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (Λ : (X →ᵇ ℝ) →ₚ[ℝ] ℝ) (h1 : Λ 1 = 1) :
    IsStrictlyContinuous (fun f ↦ Λ f) := by
  rw [isStrictlyContinuous_iff]
  let v : X → ℝ := fun _ ↦ 1
  have hv : VanishesAtInfinity v := by
    rw [vanishesAtInfinity_iff]
    refine ⟨fun _ ↦ zero_le_one, ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩, fun ε _ ↦ ?_⟩
    by_cases hε1 : ε ≤ 1
    · have huniv : {x : X | ε ≤ v x} = Set.univ := by
        ext x
        simp [v, hε1]
      rw [huniv]
      exact isCompact_univ
    · have hempty : {x : X | ε ≤ v x} = ∅ := by
        ext x
        simp [v, hε1]
      rw [hempty]
      exact isCompact_empty
  refine ⟨v, hv, fun f ↦ ?_⟩
  let C : ℝ := strictSupNorm v f
  have hC0 : 0 ≤ C := strictSupNorm_nonneg hv.bddAbove hv.nonneg f
  have hle_C : f ≤ C • (1 : X →ᵇ ℝ) := fun x ↦ by
    have hfx : |f x| ≤ C := by
      simpa [v] using abs_mul_le_strictSupNorm hv f x
    simpa using (abs_le.mp hfx).2
  have hnegC_le : -(C • (1 : X →ᵇ ℝ)) ≤ f := fun x ↦ by
    have hfx : |f x| ≤ C := by
      simpa [v] using abs_mul_le_strictSupNorm hv f x
    simpa using (abs_le.mp hfx).1
  have hupper : Λ f ≤ C := by
    have h := Λ.monotone' hle_C
    simpa [map_smul, smul_eq_mul, h1, mul_one] using h
  have hlower : -C ≤ Λ f := by
    have h := Λ.monotone' hnegC_le
    simpa [map_neg, map_smul, smul_eq_mul, h1, mul_one] using h
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Classical Riesz representation transported from `unitInterval` to `SmirnovPoint`
(eq. `\eqref{eq:classic}` in Example `\ref{ExSmir}`). -/
theorem riesz_representation_smirnovPoint_via_unitInterval
    (Λ : (SmirnovPoint →ᵇ ℝ) →ₚ[ℝ] ℝ) (h1 : Λ 1 = 1) :
    ∃ μ : Measure unitInterval,
      IsProbabilityMeasure μ ∧
      IsTightMeasureSet {smirnovMeasure μ} ∧
      IsStrictlyContinuous (fun f : SmirnovPoint →ᵇ ℝ ↦ Λ f) ∧
      ∀ f : SmirnovPoint →ᵇ ℝ, Λ f = ∫ x, f x ∂(smirnovMeasure μ) := by
  let Λ_unit : (unitInterval →ᵇ ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀
      { toFun := fun g ↦ Λ (smirnovBoundedContinuousEquiv.symm g)
        map_add' := fun g₁ g₂ ↦ by
          rw [smirnovBoundedContinuousEquiv_symm_add, map_add]
        map_smul' := fun c g ↦ by
          rw [smirnovBoundedContinuousEquiv_symm_smul, map_smul]
          rfl }
      fun g hg ↦ Λ.map_nonneg (smirnovBoundedContinuousEquiv_symm_nonneg hg)
  have h1_unit : Λ_unit 1 = 1 := by
    change Λ (smirnovBoundedContinuousEquiv.symm 1) = 1
    rw [smirnovBoundedContinuousEquiv_symm_one, h1]
  have hsub_unit : IsSubmetricSpace unitInterval :=
    isSubmetricSpace_of_metrizableSpace unitInterval
  have hcont_unit : IsStrictlyContinuous (fun g : unitInterval →ᵇ ℝ ↦ Λ_unit g) :=
    isStrictlyContinuous_of_compactSpace Λ_unit h1_unit
  obtain ⟨μ, hprob, -, hrep_unit⟩ :=
    exists_tauTight_measure_of_strictlyContinuous hsub_unit Λ_unit h1_unit hcont_unit
  have hrep_S : ∀ f : SmirnovPoint →ᵇ ℝ, Λ f = ∫ x, f x ∂(smirnovMeasure μ) := by
    intro f
    let g : unitInterval →ᵇ ℝ := smirnovBoundedContinuousEquiv f
    have hsymm : smirnovBoundedContinuousEquiv.symm g = f :=
      smirnovBoundedContinuousEquiv.left_inv f
    have hΛ : Λ f = Λ_unit g := by
      change Λ f = Λ (smirnovBoundedContinuousEquiv.symm g)
      rw [hsymm]
    have hint : ∫ x, f x ∂(smirnovMeasure μ) = ∫ t, g t ∂μ := by
      rw [smirnovMeasure_def, MeasureTheory.integral_map_equiv smirnovBorelMeasurableEquiv.symm]
      rfl
    rw [hΛ, hrep_unit g, hint]
  refine ⟨μ, hprob, isTightMeasureSet_smirnovMeasure μ, ?_, hrep_S⟩
  have hsc := isStrictlyContinuous_smirnovMeasure μ
  have hfn : (fun f : SmirnovPoint →ᵇ ℝ ↦ ∫ x, f x ∂(smirnovMeasure μ)) = fun f ↦ Λ f :=
    funext fun f ↦ (hrep_S f).symm
  rwa [hfn] at hsc

/-- Every normalized positive linear functional on `SmirnovPoint →ᵇ ℝ` is strictly
`SmirnovPoint`-continuous and represented by a unique `SmirnovPoint`-tight Borel probability
measure. -/
theorem isStrictlyContinuous_of_normalized_positive_smirnovPoint
    (Λ : (SmirnovPoint →ᵇ ℝ) →ₚ[ℝ] ℝ) (h1 : Λ 1 = 1) :
    IsStrictlyContinuous (fun f ↦ Λ f) ∧
      ∃! μ_S : Measure SmirnovPoint,
        IsProbabilityMeasure μ_S ∧
        IsTightMeasureSet {μ_S} ∧
        ∀ f : SmirnovPoint →ᵇ ℝ, Λ f = ∫ x, f x ∂μ_S := by
  obtain ⟨μ, hprob, -, hsc, _⟩ := riesz_representation_smirnovPoint_via_unitInterval Λ h1
  exact ⟨hsc, riesz_representation_submetric_existsUnique isSubmetricSpace_smirnovPoint Λ h1 hsc⟩

/-- For any normalized positive linear functional on `SmirnovPoint →ᵇ ℝ`, strict continuity
is equivalent to representation by a `SmirnovPoint`-tight Borel probability measure (and both
hold unconditionally). -/
theorem strictlyContinuous_iff_exists_tauTight_smirnovPoint
    (Λ : (SmirnovPoint →ᵇ ℝ) →ₚ[ℝ] ℝ) (h1 : Λ 1 = 1) :
    IsStrictlyContinuous (fun f ↦ Λ f) ↔
      ∃ μ_S : Measure SmirnovPoint,
        IsProbabilityMeasure μ_S ∧
        IsTightMeasureSet {μ_S} ∧
        ∀ f : SmirnovPoint →ᵇ ℝ, Λ f = ∫ x, f x ∂μ_S :=
  (riesz_representation_submetric isSubmetricSpace_smirnovPoint Λ h1).symm

/-! ### Remark `\ref{rem:comm}`: identical `CB` spaces, distinct compact families -/

/-- The Smirnov topology transported onto `unitInterval` via `SmirnovPoint.val`. -/
@[instance_reducible]
def smirnovUnitIntervalTopology : TopologicalSpace unitInterval :=
  TopologicalSpace.coinduced SmirnovPoint.val inferInstance

/-- Defining formula for `smirnovUnitIntervalTopology`. -/
theorem smirnovUnitIntervalTopology_def :
    smirnovUnitIntervalTopology = TopologicalSpace.coinduced SmirnovPoint.val inferInstance := by
  unfold smirnovUnitIntervalTopology
  rfl

/-- `smirnovUnitIntervalTopology` is finer than the standard metric topology on `unitInterval`. -/
theorem smirnovUnitIntervalTopology_le :
    smirnovUnitIntervalTopology ≤ (inferInstance : TopologicalSpace unitInterval) :=
  continuous_iff_coinduced_le.mp continuous_smirnovToUnitInterval

private lemma continuous_smirnov_mk_coinduced :
    @Continuous unitInterval SmirnovPoint smirnovUnitIntervalTopology inferInstance
      SmirnovPoint.mk := by
  rw [@continuous_coinduced_dom (α := SmirnovPoint) (β := unitInterval) (γ := SmirnovPoint)
    (f := SmirnovPoint.val) (g := SmirnovPoint.mk)]
  exact continuous_id

/-- Canonical homeomorphism between `SmirnovPoint` and
`(unitInterval, smirnovUnitIntervalTopology)`. -/
def smirnovHomeomorphUnitInterval :
    @Homeomorph SmirnovPoint unitInterval inferInstance smirnovUnitIntervalTopology :=
  @Homeomorph.mk SmirnovPoint unitInterval inferInstance smirnovUnitIntervalTopology
    toUnitIntervalEquiv
    (@continuous_coinduced_rng SmirnovPoint unitInterval SmirnovPoint.val inferInstance)
    continuous_smirnov_mk_coinduced

/-- A function `f : unitInterval → ℝ` is continuous for `smirnovUnitIntervalTopology` if and
only if it is continuous for the standard metric topology on `unitInterval`. -/
theorem continuous_iff_continuous_smirnovUnitInterval (f : unitInterval → ℝ) :
    @Continuous unitInterval ℝ smirnovUnitIntervalTopology inferInstance f ↔ Continuous f := by
  rw [@continuous_coinduced_dom (α := SmirnovPoint) (β := unitInterval) (γ := ℝ)
    (f := SmirnovPoint.val) (g := f)]
  exact continuous_smirnov_comp_iff f

private def smirnovBcfToUnit
    (f : @BoundedContinuousFunction unitInterval ℝ smirnovUnitIntervalTopology
      Real.pseudoMetricSpace) : unitInterval →ᵇ ℝ :=
  @BoundedContinuousFunction.mk unitInterval ℝ inferInstance Real.pseudoMetricSpace
    (@ContinuousMap.mk unitInterval ℝ inferInstance inferInstance
      (@ContinuousMap.toFun unitInterval ℝ smirnovUnitIntervalTopology inferInstance
        (@BoundedContinuousFunction.toContinuousMap unitInterval ℝ
          smirnovUnitIntervalTopology Real.pseudoMetricSpace f))
      ((continuous_iff_continuous_smirnovUnitInterval _).mp
        (@BoundedContinuousFunction.continuous unitInterval ℝ
          smirnovUnitIntervalTopology Real.pseudoMetricSpace f)))
    (@BoundedContinuousFunction.map_bounded' unitInterval ℝ
      smirnovUnitIntervalTopology Real.pseudoMetricSpace f)

private def unitBcfToSmirnov (g : unitInterval →ᵇ ℝ) :
    @BoundedContinuousFunction unitInterval ℝ smirnovUnitIntervalTopology
      Real.pseudoMetricSpace :=
  @BoundedContinuousFunction.mk unitInterval ℝ smirnovUnitIntervalTopology Real.pseudoMetricSpace
    (@ContinuousMap.mk unitInterval ℝ smirnovUnitIntervalTopology inferInstance
      (@ContinuousMap.toFun unitInterval ℝ inferInstance inferInstance g.toContinuousMap)
      ((continuous_iff_continuous_smirnovUnitInterval _).mpr g.continuous))
    g.map_bounded'

/-- Canonical identity bijection between bounded continuous functions on `unitInterval` for
`smirnovUnitIntervalTopology` and for the standard topology. -/
def boundedContinuousFunctionSmirnovUnitEquiv :
    (@BoundedContinuousFunction unitInterval ℝ smirnovUnitIntervalTopology
      Real.pseudoMetricSpace) ≃
      (unitInterval →ᵇ ℝ) where
  toFun := smirnovBcfToUnit
  invFun := unitBcfToSmirnov
  left_inv f := by
    exact @BoundedContinuousFunction.ext unitInterval ℝ smirnovUnitIntervalTopology
      Real.pseudoMetricSpace _ _ fun _ ↦ rfl
  right_inv g := BoundedContinuousFunction.ext fun _ ↦ rfl

/-- Evaluation of `boundedContinuousFunctionSmirnovUnitEquiv`. -/
@[simp]
theorem boundedContinuousFunctionSmirnovUnitEquiv_apply
    (f : @BoundedContinuousFunction unitInterval ℝ smirnovUnitIntervalTopology
      Real.pseudoMetricSpace)
    (t : unitInterval) :
    boundedContinuousFunctionSmirnovUnitEquiv f t =
      @ContinuousMap.toFun unitInterval ℝ smirnovUnitIntervalTopology inferInstance
        (@BoundedContinuousFunction.toContinuousMap unitInterval ℝ smirnovUnitIntervalTopology
          Real.pseudoMetricSpace f) t := by
  unfold boundedContinuousFunctionSmirnovUnitEquiv smirnovBcfToUnit
  rfl

/-- Evaluation of `boundedContinuousFunctionSmirnovUnitEquiv.symm`. -/
@[simp]
theorem boundedContinuousFunctionSmirnovUnitEquiv_symm_apply
    (g : unitInterval →ᵇ ℝ) (t : unitInterval) :
    @ContinuousMap.toFun unitInterval ℝ smirnovUnitIntervalTopology inferInstance
      (@BoundedContinuousFunction.toContinuousMap unitInterval ℝ smirnovUnitIntervalTopology
        Real.pseudoMetricSpace (boundedContinuousFunctionSmirnovUnitEquiv.symm g)) t = g t := by
  unfold boundedContinuousFunctionSmirnovUnitEquiv unitBcfToSmirnov
  rfl

/-- `Set.univ` is not compact in `smirnovUnitIntervalTopology`. -/
theorem not_isCompact_univ_smirnovUnitInterval :
    ¬ @IsCompact unitInterval smirnovUnitIntervalTopology Set.univ := by
  intro hcomp
  have himg : @IsCompact SmirnovPoint inferInstance (SmirnovPoint.mk '' Set.univ) :=
    @IsCompact.image unitInterval SmirnovPoint smirnovUnitIntervalTopology inferInstance
      Set.univ SmirnovPoint.mk hcomp continuous_smirnov_mk_coinduced
  have huniv : SmirnovPoint.mk '' Set.univ = (Set.univ : Set SmirnovPoint) := by
    ext ⟨t⟩
    simp
  rw [huniv] at himg
  exact not_compactSpace_smirnovPoint ⟨himg⟩

/-- **Remark `\ref{rem:comm}`**: on `unitInterval`, the standard topology `τ_unit` and the
Smirnov topology `τ_smirnov = smirnovUnitIntervalTopology` induce the exact same continuous
functions and bounded continuous functions, yet differ as topologies because their families of
compact sets differ (`Set.univ` is `τ_unit`-compact but not `τ_smirnov`-compact). -/
theorem smirnov_rem_comm :
    let τ_unit : TopologicalSpace unitInterval := inferInstance
    let τ_smirnov : TopologicalSpace unitInterval := smirnovUnitIntervalTopology
    (τ_smirnov ≤ τ_unit) ∧
    (∀ f : unitInterval → ℝ,
      @Continuous unitInterval ℝ τ_smirnov inferInstance f ↔
        @Continuous unitInterval ℝ τ_unit inferInstance f) ∧
    (∃ e :
      (@BoundedContinuousFunction unitInterval ℝ τ_smirnov Real.pseudoMetricSpace) ≃
        (@BoundedContinuousFunction unitInterval ℝ τ_unit Real.pseudoMetricSpace),
      ∀ (f : @BoundedContinuousFunction unitInterval ℝ τ_smirnov Real.pseudoMetricSpace)
        (t : unitInterval),
        e f t =
          @ContinuousMap.toFun unitInterval ℝ τ_smirnov inferInstance
            (@BoundedContinuousFunction.toContinuousMap unitInterval ℝ τ_smirnov
              Real.pseudoMetricSpace f) t) ∧
    (@IsCompact unitInterval τ_unit Set.univ ∧
      ¬ @IsCompact unitInterval τ_smirnov Set.univ) ∧
    (τ_smirnov ≠ τ_unit) := by
  refine ⟨smirnovUnitIntervalTopology_le, continuous_iff_continuous_smirnovUnitInterval,
    ⟨boundedContinuousFunctionSmirnovUnitEquiv, fun f t ↦
      boundedContinuousFunctionSmirnovUnitEquiv_apply f t⟩,
    ⟨isCompact_univ, not_isCompact_univ_smirnovUnitInterval⟩, ?_⟩
  intro heq
  apply not_isCompact_univ_smirnovUnitInterval
  rw [heq]
  exact isCompact_univ

end

end

end Papers.arxiv_2610_35661
