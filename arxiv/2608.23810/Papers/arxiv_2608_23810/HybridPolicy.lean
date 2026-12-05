module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bahar D Viniche, Sheng Liu, Nooshin Salari,
   "Let AEDs Move: Urban Mobility Enhanced Defibrillator Deployment", arXiv:2608.23810,
   https://arxiv.org/abs/2608.23810. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Hybrid Stationary-Mobile AED Deployment and Policy Evaluation

This module formalizes the fixed-budget hybrid automated external defibrillator (AED) deployment
and policy-evaluation framework on metric spaces, together with a concrete planar realization on
`EuclideanSpace ℝ (Fin 2)`, proved under standard Lean axioms.

Under a fixed total AED supply `N` and hybrid ratio `ρ ∈ [0, 1]`, a fraction `1 - ρ` of capacity
is retained in stationary locations `S` (accessed via two-way bystander retrieval at speed `v_s`)
while the remaining fraction `ρ` is assigned to mobile fleet carriers `M` (dispatched one-way at
speed `v_m`). To avoid degenerate zero values when either layer is empty, the hybrid response time
is defined canonically as the infimum `sInf` of achievable arrival times across all available
stationary and mobile responders, recovering the pure stationary benchmark at `M = ∅`, the pure
mobile policy at `S = ∅`, and the pointwise minimum rule whenever both layers are nonempty.

## Main declarations

* `Papers.arxiv_2608_23810.stationaryCapacity`, `Papers.arxiv_2608_23810.mobileCapacity`:
  fixed-budget stationary and mobile capacity allocations `(1 - ρ) * N` and `ρ * N`, with budget
  conservation `stationaryCapacity_add_mobileCapacity`.
* `Papers.arxiv_2608_23810.stationaryResponseTime`,
  `Papers.arxiv_2608_23810.mobileResponseTime`,
  `Papers.arxiv_2608_23810.hybridResponseTime`: two-way stationary retrieval time, one-way
  mobile dispatch time, and `sInf` hybrid response time, characterized via
  `hybridResponseTime_empty_right`, `hybridResponseTime_empty_left`, and
  `hybridResponseTime_eq_min`.
* `Papers.arxiv_2608_23810.eventImprovement`,
  `Papers.arxiv_2608_23810.sampleMeanImprovement`,
  `Papers.arxiv_2608_23810.meanImprovement`: event-level response-time gain relative to a full
  stationary baseline `S₀` and its event- and mobility-sample ensemble averages.
* `Papers.arxiv_2608_23810.improvedShare`, `Papers.arxiv_2608_23810.worsenedShare`,
  `Papers.arxiv_2608_23810.unchangedShare`: ensemble outcome shares satisfying the partition of
  unity `improvedShare_add_worsenedShare_add_unchangedShare`, alongside the worsened-event
  characterization `eventImprovement_lt_zero_iff`.
* `Papers.arxiv_2608_23810.sampleReliability`, `Papers.arxiv_2608_23810.policyReliability`:
  response-time reliability within threshold `τ`, threshold/set monotonicity, and closed-ball
  reachability `hybridResponseTime_le_iff_closedBall_nonempty` on proper metric spaces.
* `Papers.arxiv_2608_23810.meanImprovement_strict_interior_optimum`,
  `Papers.arxiv_2608_23810.policyReliability_strict_interior_optimum`,
  `Papers.arxiv_2608_23810.planar_hybrid_interior_optimum`: general metric-space complementarity
  conditions for a strict interior optimum and a concrete two-dimensional fixed-budget (`N = 2`)
  realization on `EuclideanSpace ℝ (Fin 2)` exhibiting non-monotone mean improvement, positive
  worsened share at full mobilization, zero worsened share at the interior hybrid ratio, and
  strictly maximal reliability.

## Source correspondence

* Fixed-budget hybrid capacity allocation, hybrid ratio `0%`–`100%`, and two-way vs. one-way
  dispatch geometry: `main.tex`, Section 1 (`\label{sec:intro}`,
  lines 129–135), Section 2 (lines 141–145), and Section 3.1 (`\label{sec:policy-eval}`,
  lines 274–286) of `arXiv:2608.23810`.
* Event-level improvement, multi-sample ensemble aggregation, and improved/worsened/unchanged
  outcome shares: Section 3.1 (`\label{sec:policy-eval}`, lines 284–285), Section 3.2.1
  (`\label{sec:nyc}`, lines 358–386), Section 3.3.1 (`\label{sec:toronto-hybrid}`, lines 498–520),
  and Section 3.4 (`\label{sec:cross-city}`, lines 525–539).
* Policy reliability at response-time thresholds and interior optimum of hybrid deployment:
  Section 1 (`\label{sec:intro}`, line 134), Section 3.2.1 (`\label{sec:nyc}`, lines 362–366), and
  Section 3.4 (`\label{sec:cross-city}`, lines 529–565).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_23810

/-! ### Fixed-Budget Hybrid Capacity Allocation -/

/-- Stationary AED capacity `(1 - ρ) * N` retained under total supply `N` and hybrid ratio `ρ`. -/
def stationaryCapacity (N ρ : ℝ) : ℝ := (1 - ρ) * N

/-- Unfolding equation for `stationaryCapacity`. -/
theorem stationaryCapacity_def (N ρ : ℝ) : stationaryCapacity N ρ = (1 - ρ) * N := by rfl

/-- Mobile AED capacity `ρ * N` allocated under total supply `N` and hybrid ratio `ρ`. -/
def mobileCapacity (N ρ : ℝ) : ℝ := ρ * N

/-- Unfolding equation for `mobileCapacity`. -/
theorem mobileCapacity_def (N ρ : ℝ) : mobileCapacity N ρ = ρ * N := by rfl

/-- At zero hybrid ratio, all AED capacity remains stationary. -/
@[simp, grind =]
theorem stationaryCapacity_zero_right (N : ℝ) : stationaryCapacity N 0 = N := by
  simp [stationaryCapacity]

/-- At unit hybrid ratio, stationary AED capacity is zero. -/
@[simp, grind =]
theorem stationaryCapacity_one_right (N : ℝ) : stationaryCapacity N 1 = 0 := by
  simp [stationaryCapacity]

/-- Zero total supply yields zero stationary capacity at every hybrid ratio. -/
@[simp, grind =]
theorem stationaryCapacity_zero_left (ρ : ℝ) : stationaryCapacity 0 ρ = 0 := by
  simp [stationaryCapacity]

/-- At zero hybrid ratio, mobile AED capacity is zero. -/
@[simp, grind =]
theorem mobileCapacity_zero_right (N : ℝ) : mobileCapacity N 0 = 0 := by
  simp [mobileCapacity]

/-- At unit hybrid ratio, all AED capacity is allocated to the mobile fleet. -/
@[simp, grind =]
theorem mobileCapacity_one_right (N : ℝ) : mobileCapacity N 1 = N := by
  simp [mobileCapacity]

/-- Zero total supply yields zero mobile capacity at every hybrid ratio. -/
@[simp, grind =]
theorem mobileCapacity_zero_left (ρ : ℝ) : mobileCapacity 0 ρ = 0 := by
  simp [mobileCapacity]

/-- Fixed-budget conservation: stationary and mobile capacities sum to the total supply `N`. -/
@[simp, grind =]
theorem stationaryCapacity_add_mobileCapacity (N ρ : ℝ) :
    stationaryCapacity N ρ + mobileCapacity N ρ = N := by
  rw [stationaryCapacity_def, mobileCapacity_def]; ring

/-- Commuted fixed-budget conservation identity. -/
@[simp, grind =]
theorem mobileCapacity_add_stationaryCapacity (N ρ : ℝ) :
    mobileCapacity N ρ + stationaryCapacity N ρ = N := by
  rw [add_comm, stationaryCapacity_add_mobileCapacity]

/-- Stationary capacity is nonnegative when `0 ≤ N` and `ρ ≤ 1`. -/
theorem stationaryCapacity_nonneg {N ρ : ℝ} (hN : 0 ≤ N) (hρ : ρ ≤ 1) :
    0 ≤ stationaryCapacity N ρ :=
  mul_nonneg (sub_nonneg.mpr hρ) hN

/-- Mobile capacity is nonnegative when `0 ≤ N` and `0 ≤ ρ`. -/
theorem mobileCapacity_nonneg {N ρ : ℝ} (hN : 0 ≤ N) (hρ : 0 ≤ ρ) :
    0 ≤ mobileCapacity N ρ :=
  mul_nonneg hρ hN

/-- Stationary capacity is strictly positive for `0 < N` and `ρ < 1`. -/
theorem stationaryCapacity_pos {N ρ : ℝ} (hN : 0 < N) (hρ : ρ < 1) :
    0 < stationaryCapacity N ρ :=
  mul_pos (sub_pos.mpr hρ) hN

/-- Mobile capacity is strictly positive for `0 < N` and `0 < ρ`. -/
theorem mobileCapacity_pos {N ρ : ℝ} (hN : 0 < N) (hρ : 0 < ρ) :
    0 < mobileCapacity N ρ :=
  mul_pos hρ hN

/-- For `0 ≤ N` and `ρ ∈ [0, 1]`, stationary capacity lies in `[0, N]`. -/
theorem stationaryCapacity_mem_Icc {N ρ : ℝ} (hN : 0 ≤ N) (hρ : ρ ∈ Set.Icc 0 1) :
    stationaryCapacity N ρ ∈ Set.Icc 0 N := by
  refine ⟨stationaryCapacity_nonneg hN hρ.2, ?_⟩
  rw [stationaryCapacity_def]; nlinarith [hρ.1]

/-- For `0 ≤ N` and `ρ ∈ [0, 1]`, mobile capacity lies in `[0, N]`. -/
theorem mobileCapacity_mem_Icc {N ρ : ℝ} (hN : 0 ≤ N) (hρ : ρ ∈ Set.Icc 0 1) :
    mobileCapacity N ρ ∈ Set.Icc 0 N := by
  refine ⟨mobileCapacity_nonneg hN hρ.1, ?_⟩
  rw [mobileCapacity_def]; nlinarith [hρ.2]

/-- Stationary capacity decreases monotonically with the hybrid ratio when `0 ≤ N`. -/
theorem antitone_stationaryCapacity {N : ℝ} (hN : 0 ≤ N) : Antitone (stationaryCapacity N) :=
  fun _ _ hle ↦ mul_le_mul_of_nonneg_right (sub_le_sub_left hle 1) hN

/-- Stationary capacity is strictly antitone in the hybrid ratio when `0 < N`. -/
theorem strictAnti_stationaryCapacity {N : ℝ} (hN : 0 < N) : StrictAnti (stationaryCapacity N) :=
  fun _ _ hlt ↦ mul_lt_mul_of_pos_right (sub_lt_sub_left hlt 1) hN

/-- Mobile capacity increases monotonically with the hybrid ratio when `0 ≤ N`. -/
theorem monotone_mobileCapacity {N : ℝ} (hN : 0 ≤ N) : Monotone (mobileCapacity N) :=
  fun _ _ hle ↦ mul_le_mul_of_nonneg_right hle hN

/-- Mobile capacity is strictly monotone in the hybrid ratio when `0 < N`. -/
theorem strictMono_mobileCapacity {N : ℝ} (hN : 0 < N) : StrictMono (mobileCapacity N) :=
  fun _ _ hlt ↦ mul_lt_mul_of_pos_right hlt hN

/-! ### Stationary Retrieval, Mobile Dispatch, and Canonical `sInf` Hybrid Response Time -/

section ResponseTime

variable {X : Type*} [PseudoMetricSpace X]

/-- Two-way bystander retrieval response time `2 * \mathrm{infDist}(x, S) / v_s` to `x` from
stationary AED network `S` at walking speed `v_s`. -/
noncomputable def stationaryResponseTime (S : Set X) (v_s : ℝ) (x : X) : ℝ :=
  2 * Metric.infDist x S / v_s

/-- Unfolding equation for `stationaryResponseTime`. -/
theorem stationaryResponseTime_def (S : Set X) (v_s : ℝ) (x : X) :
    stationaryResponseTime S v_s x = 2 * Metric.infDist x S / v_s := by rfl

/-- One-way vehicle dispatch response time `\mathrm{infDist}(x, M) / v_m` to `x` from mobile AED
fleet `M` at travel speed `v_m`. -/
noncomputable def mobileResponseTime (M : Set X) (v_m : ℝ) (x : X) : ℝ :=
  Metric.infDist x M / v_m

/-- Unfolding equation for `mobileResponseTime`. -/
theorem mobileResponseTime_def (M : Set X) (v_m : ℝ) (x : X) :
    mobileResponseTime M v_m x = Metric.infDist x M / v_m := by rfl

/-- Canonical hybrid response time to an incident at `x`, defined as the infimum of achievable
two-way stationary retrieval times across `S` and one-way mobile arrival times across `M`. -/
noncomputable def hybridResponseTime (S M : Set X) (v_s v_m : ℝ) (x : X) : ℝ :=
  sInf (((fun s ↦ 2 * dist x s / v_s) '' S) ∪ ((fun m ↦ dist x m / v_m) '' M))

/-- Unfolding equation for `hybridResponseTime`. -/
theorem hybridResponseTime_def (S M : Set X) (v_s v_m : ℝ) (x : X) :
    hybridResponseTime S M v_s v_m x =
      sInf (((fun s ↦ 2 * dist x s / v_s) '' S) ∪ ((fun m ↦ dist x m / v_m) '' M)) := by rfl

private theorem bddBelow_stationary_image (S : Set X) {v_s : ℝ} (hv_s : 0 < v_s) (x : X) :
    BddBelow ((fun s ↦ 2 * dist x s / v_s) '' S) :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact div_nonneg (mul_nonneg zero_le_two dist_nonneg) hv_s.le⟩

private theorem bddBelow_mobile_image (M : Set X) {v_m : ℝ} (hv_m : 0 < v_m) (x : X) :
    BddBelow ((fun m ↦ dist x m / v_m) '' M) :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact div_nonneg dist_nonneg hv_m.le⟩

private theorem bddBelow_hybrid_union (S M : Set X) {v_s v_m : ℝ}
    (hv_s : 0 < v_s) (hv_m : 0 < v_m) (x : X) :
    BddBelow (((fun s ↦ 2 * dist x s / v_s) '' S) ∪ ((fun m ↦ dist x m / v_m) '' M)) :=
  (bddBelow_stationary_image S hv_s x).union (bddBelow_mobile_image M hv_m x)

/-- Stationary response time is nonnegative for `0 < v_s`. -/
theorem stationaryResponseTime_nonneg (S : Set X) {v_s : ℝ} (hv_s : 0 < v_s) (x : X) :
    0 ≤ stationaryResponseTime S v_s x :=
  div_nonneg (mul_nonneg zero_le_two Metric.infDist_nonneg) hv_s.le

/-- Mobile response time is nonnegative for `0 < v_m`. -/
theorem mobileResponseTime_nonneg (M : Set X) {v_m : ℝ} (hv_m : 0 < v_m) (x : X) :
    0 ≤ mobileResponseTime M v_m x :=
  div_nonneg Metric.infDist_nonneg hv_m.le

/-- For `0 < v_s`, any stationary AED `s ∈ S` bounds `stationaryResponseTime S v_s x` from above
by `2 * dist x s / v_s`. -/
theorem stationaryResponseTime_le_of_mem {S : Set X} {v_s : ℝ} {x s : X}
    (hs : s ∈ S) (hv_s : 0 < v_s) :
    stationaryResponseTime S v_s x ≤ 2 * dist x s / v_s :=
  (div_le_div_iff_of_pos_right hv_s).mpr
    (mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hs) zero_le_two)

/-- For `0 < v_m`, any mobile AED `m ∈ M` bounds `mobileResponseTime M v_m x` from above by
`dist x m / v_m`. -/
theorem mobileResponseTime_le_of_mem {M : Set X} {v_m : ℝ} {x m : X}
    (hm : m ∈ M) (hv_m : 0 < v_m) :
    mobileResponseTime M v_m x ≤ dist x m / v_m :=
  (div_le_div_iff_of_pos_right hv_m).mpr (Metric.infDist_le_dist_of_mem hm)

/-- For `0 < v_s`, expanding a nonempty stationary network cannot increase stationary response
time. -/
theorem stationaryResponseTime_anti {S₁ S₂ : Set X} {v_s : ℝ}
    (hS₁ : S₁.Nonempty) (hsub : S₁ ⊆ S₂) (hv_s : 0 < v_s) (x : X) :
    stationaryResponseTime S₂ v_s x ≤ stationaryResponseTime S₁ v_s x :=
  (div_le_div_iff_of_pos_right hv_s).mpr
    (mul_le_mul_of_nonneg_left (Metric.infDist_le_infDist_of_subset hsub hS₁) zero_le_two)

/-- For `0 < v_m`, expanding a nonempty mobile fleet cannot increase mobile response time. -/
theorem mobileResponseTime_anti {M₁ M₂ : Set X} {v_m : ℝ}
    (hM₁ : M₁.Nonempty) (hsub : M₁ ⊆ M₂) (hv_m : 0 < v_m) (x : X) :
    mobileResponseTime M₂ v_m x ≤ mobileResponseTime M₁ v_m x :=
  (div_le_div_iff_of_pos_right hv_m).mpr (Metric.infDist_le_infDist_of_subset hsub hM₁)

/-- For nonempty `S` and `0 < v_s`, the infimum of two-way retrieval times equals
`stationaryResponseTime S v_s x`. -/
theorem stationaryResponseTime_eq_sInf {S : Set X} {v_s : ℝ}
    (hS : S.Nonempty) (hv_s : 0 < v_s) (x : X) :
    sInf ((fun s ↦ 2 * dist x s / v_s) '' S) = stationaryResponseTime S v_s x := by
  apply le_antisymm
  · rw [stationaryResponseTime_def, le_div_iff₀ hv_s]
    have hinf :
        sInf ((fun s ↦ 2 * dist x s / v_s) '' S) * v_s / 2 ≤ Metric.infDist x S := by
      rw [Metric.le_infDist hS]
      intro s hs
      have hcs := csInf_le (bddBelow_stationary_image S hv_s x) ⟨s, hs, rfl⟩
      have hmul := (le_div_iff₀ hv_s).mp hcs
      linarith
    linarith
  · refine le_csInf (hS.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact stationaryResponseTime_le_of_mem hs hv_s

/-- For nonempty `M` and `0 < v_m`, the infimum of one-way arrival times equals
`mobileResponseTime M v_m x`. -/
theorem mobileResponseTime_eq_sInf {M : Set X} {v_m : ℝ}
    (hM : M.Nonempty) (hv_m : 0 < v_m) (x : X) :
    sInf ((fun m ↦ dist x m / v_m) '' M) = mobileResponseTime M v_m x := by
  apply le_antisymm
  · rw [mobileResponseTime_def, le_div_iff₀ hv_m, Metric.le_infDist hM]
    intro m hm
    exact (le_div_iff₀ hv_m).mp (csInf_le (bddBelow_mobile_image M hv_m x) ⟨m, hm, rfl⟩)
  · refine le_csInf (hM.image _) ?_
    rintro _ ⟨m, hm, rfl⟩
    exact mobileResponseTime_le_of_mem hm hv_m

/-- At an empty mobile layer (`0%` hybrid ratio), `hybridResponseTime` reduces to
`stationaryResponseTime` without degenerating to zero. -/
theorem hybridResponseTime_empty_right {S : Set X} {v_s : ℝ} (v_m : ℝ)
    (hS : S.Nonempty) (hv_s : 0 < v_s) (x : X) :
    hybridResponseTime S ∅ v_s v_m x = stationaryResponseTime S v_s x := by
  rw [hybridResponseTime_def, Set.image_empty, Set.union_empty]
  exact stationaryResponseTime_eq_sInf hS hv_s x

/-- At an empty stationary layer (`100%` hybrid ratio), `hybridResponseTime` reduces to
`mobileResponseTime` without degenerating to zero. -/
theorem hybridResponseTime_empty_left {M : Set X} (v_s : ℝ) {v_m : ℝ}
    (hM : M.Nonempty) (hv_m : 0 < v_m) (x : X) :
    hybridResponseTime ∅ M v_s v_m x = mobileResponseTime M v_m x := by
  rw [hybridResponseTime_def, Set.image_empty, Set.empty_union]
  exact mobileResponseTime_eq_sInf hM hv_m x

/-- When both stationary and mobile AED sets are nonempty and speeds are positive,
`hybridResponseTime` equals the minimum of `stationaryResponseTime` and `mobileResponseTime`. -/
theorem hybridResponseTime_eq_min {S M : Set X} {v_s v_m : ℝ}
    (hS : S.Nonempty) (hM : M.Nonempty) (hv_s : 0 < v_s) (hv_m : 0 < v_m) (x : X) :
    hybridResponseTime S M v_s v_m x =
      min (stationaryResponseTime S v_s x) (mobileResponseTime M v_m x) := by
  rw [hybridResponseTime_def,
    csInf_union (bddBelow_stationary_image S hv_s x) (hS.image _)
      (bddBelow_mobile_image M hv_m x) (hM.image _),
    stationaryResponseTime_eq_sInf hS hv_s x,
    mobileResponseTime_eq_sInf hM hv_m x]

/-- Hybrid response time is nonnegative for positive stationary and mobile speeds. -/
theorem hybridResponseTime_nonneg (S M : Set X) {v_s v_m : ℝ}
    (hv_s : 0 < v_s) (hv_m : 0 < v_m) (x : X) :
    0 ≤ hybridResponseTime S M v_s v_m x := by
  rw [hybridResponseTime_def]
  apply Real.sInf_nonneg
  rintro _ (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩)
  · exact div_nonneg (mul_nonneg zero_le_two dist_nonneg) hv_s.le
  · exact div_nonneg dist_nonneg hv_m.le

/-- Any retained stationary AED `s ∈ S` bounds `hybridResponseTime` above by
`2 * dist x s / v_s`. -/
theorem hybridResponseTime_le_stationary_dist {S : Set X} (M : Set X) {v_s v_m : ℝ} {x s : X}
    (hs : s ∈ S) (hv_s : 0 < v_s) (hv_m : 0 < v_m) :
    hybridResponseTime S M v_s v_m x ≤ 2 * dist x s / v_s :=
  csInf_le (bddBelow_hybrid_union S M hv_s hv_m x) (Or.inl ⟨s, hs, rfl⟩)

/-- Any available mobile AED `m ∈ M` bounds `hybridResponseTime` above by `dist x m / v_m`. -/
theorem hybridResponseTime_le_mobile_dist (S : Set X) {M : Set X} {v_s v_m : ℝ} {x m : X}
    (hm : m ∈ M) (hv_s : 0 < v_s) (hv_m : 0 < v_m) :
    hybridResponseTime S M v_s v_m x ≤ dist x m / v_m :=
  csInf_le (bddBelow_hybrid_union S M hv_s hv_m x) (Or.inr ⟨m, hm, rfl⟩)

/-- Adding a mobile fleet `M` to a nonempty stationary network `S` never increases response time
above `stationaryResponseTime S v_s x`. -/
theorem hybridResponseTime_le_stationaryResponseTime {S : Set X} (M : Set X) {v_s v_m : ℝ}
    (hS : S.Nonempty) (hv_s : 0 < v_s) (hv_m : 0 < v_m) (x : X) :
    hybridResponseTime S M v_s v_m x ≤ stationaryResponseTime S v_s x := by
  rw [hybridResponseTime_def, ← stationaryResponseTime_eq_sInf hS hv_s x]
  exact csInf_le_csInf (bddBelow_hybrid_union S M hv_s hv_m x)
    (hS.image _) Set.subset_union_left

/-- Retaining a stationary network `S` alongside a nonempty mobile fleet `M` never increases
response time above `mobileResponseTime M v_m x`. -/
theorem hybridResponseTime_le_mobileResponseTime (S : Set X) {M : Set X} {v_s v_m : ℝ}
    (hM : M.Nonempty) (hv_s : 0 < v_s) (hv_m : 0 < v_m) (x : X) :
    hybridResponseTime S M v_s v_m x ≤ mobileResponseTime M v_m x := by
  rw [hybridResponseTime_def, ← mobileResponseTime_eq_sInf hM hv_m x]
  exact csInf_le_csInf (bddBelow_hybrid_union S M hv_s hv_m x)
    (hM.image _) Set.subset_union_right

/-- Responder-expansion antitonicity: enlarging nonempty responder sets `(S₁, M₁)` to `(S₂, M₂)`
cannot increase `hybridResponseTime`. -/
theorem hybridResponseTime_anti {S₁ S₂ M₁ M₂ : Set X} {v_s v_m : ℝ}
    (hne : (S₁ ∪ M₁).Nonempty) (hS : S₁ ⊆ S₂) (hM : M₁ ⊆ M₂)
    (hv_s : 0 < v_s) (hv_m : 0 < v_m) (x : X) :
    hybridResponseTime S₂ M₂ v_s v_m x ≤ hybridResponseTime S₁ M₁ v_s v_m x := by
  rw [hybridResponseTime_def, hybridResponseTime_def]
  have hne_img :
      (((fun s ↦ 2 * dist x s / v_s) '' S₁) ∪ ((fun m ↦ dist x m / v_m) '' M₁)).Nonempty := by
    rcases hne with ⟨y, hy | hy⟩
    · exact ⟨2 * dist x y / v_s, Or.inl ⟨y, hy, rfl⟩⟩
    · exact ⟨dist x y / v_m, Or.inr ⟨y, hy, rfl⟩⟩
  exact csInf_le_csInf (bddBelow_hybrid_union S₂ M₂ hv_s hv_m x) hne_img
    (Set.union_subset_union (Set.image_mono hS) (Set.image_mono hM))

/-- Structural one-way versus two-way dispatch advantage: for nonempty `S` and `M`, when
`\mathrm{infDist}(x, M) ≤ \mathrm{infDist}(x, S)` and `0 < v_s ≤ v_m`, mobile response time is at
most half of stationary response time. -/
theorem mobileResponseTime_le_half_stationaryResponseTime {S M : Set X} {v_s v_m : ℝ} {x : X}
    (hS : S.Nonempty) (hM : M.Nonempty) (hdist : Metric.infDist x M ≤ Metric.infDist x S)
    (hv_s : 0 < v_s) (hspeed : v_s ≤ v_m) :
    mobileResponseTime M v_m x ≤ (1 / 2) * stationaryResponseTime S v_s x := by
  have hv_m : 0 < v_m := hv_s.trans_le hspeed
  have hd_nn : 0 ≤ Metric.infDist x M := (Metric.le_infDist hM).mpr fun _ _ ↦ dist_nonneg
  have hbound : mobileResponseTime M v_m x * v_s ≤ Metric.infDist x S := by
    refine (Metric.le_infDist hS).mpr fun s hs ↦ ?_
    have h1 : Metric.infDist x M / v_m ≤ Metric.infDist x M / v_s :=
      div_le_div_of_nonneg_left hd_nn hv_s hspeed
    have h2 : (Metric.infDist x M / v_s) * v_s = Metric.infDist x M := div_mul_cancel₀ _ hv_s.ne'
    rw [mobileResponseTime_def]
    exact (mul_le_mul_of_nonneg_right h1 hv_s.le).trans
      (h2.le.trans (hdist.trans (Metric.infDist_le_dist_of_mem hs)))
  have hhalf : (1 / 2) * stationaryResponseTime S v_s x = Metric.infDist x S / v_s := by
    rw [stationaryResponseTime_def]; ring
  rw [hhalf, le_div_iff₀ hv_s]
  exact hbound

/-- Strict one-way dispatch advantage for nonempty `M` when `\mathrm{infDist}(x, M) ≤
\mathrm{infDist}(x, S)`, `0 < \mathrm{infDist}(x, S)`, and `0 < v_s ≤ v_m`. -/
theorem mobileResponseTime_lt_stationaryResponseTime {S M : Set X} {v_s v_m : ℝ} {x : X}
    (hM : M.Nonempty) (hdist : Metric.infDist x M ≤ Metric.infDist x S)
    (hpos : 0 < Metric.infDist x S) (hv_s : 0 < v_s) (hspeed : v_s ≤ v_m) :
    mobileResponseTime M v_m x < stationaryResponseTime S v_s x := by
  have hS : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp at hpos
    · exact hS
  have hle := mobileResponseTime_le_half_stationaryResponseTime hS hM hdist hv_s hspeed
  have hs_pos : 0 < stationaryResponseTime S v_s x :=
    div_pos (mul_pos zero_lt_two hpos) hv_s
  linarith

/-! ### Response-Time Improvement and Multi-Sample Ensemble Aggregation -/

/-- Event-level response-time improvement relative to baseline stationary network `S₀`. -/
noncomputable def eventImprovement (S₀ S M : Set X) (v_s v_m : ℝ) (x : X) : ℝ :=
  stationaryResponseTime S₀ v_s x - hybridResponseTime S M v_s v_m x

/-- Unfolding equation for `eventImprovement`. -/
theorem eventImprovement_def (S₀ S M : Set X) (v_s v_m : ℝ) (x : X) :
    eventImprovement S₀ S M v_s v_m x =
      stationaryResponseTime S₀ v_s x - hybridResponseTime S M v_s v_m x := by rfl

/-- Mean response-time improvement across incident set `E` for a single mobility sample `M`. -/
noncomputable def sampleMeanImprovement {ι : Type*} (E : Finset ι) (loc : ι → X)
    (S₀ S M : Set X) (v_s v_m : ℝ) : ℝ :=
  (E.card : ℝ)⁻¹ * ∑ i ∈ E, eventImprovement S₀ S M v_s v_m (loc i)

/-- Unfolding equation for `sampleMeanImprovement`. -/
theorem sampleMeanImprovement_def {ι : Type*} (E : Finset ι) (loc : ι → X)
    (S₀ S M : Set X) (v_s v_m : ℝ) :
    sampleMeanImprovement E loc S₀ S M v_s v_m =
      (E.card : ℝ)⁻¹ * ∑ i ∈ E, eventImprovement S₀ S M v_s v_m (loc i) := by rfl

/-- Multi-sample ensemble mean response-time improvement across `E` and `samples`. -/
noncomputable def meanImprovement {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) (S₀ S : Set X) (M : κ → Set X) (v_s v_m : ℝ) : ℝ :=
  (samples.card : ℝ)⁻¹ * ∑ k ∈ samples, sampleMeanImprovement E loc S₀ S (M k) v_s v_m

/-- Unfolding equation for `meanImprovement`. -/
theorem meanImprovement_def {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) (S₀ S : Set X) (M : κ → Set X) (v_s v_m : ℝ) :
    meanImprovement E samples loc S₀ S M v_s v_m =
      (samples.card : ℝ)⁻¹ * ∑ k ∈ samples, sampleMeanImprovement E loc S₀ S (M k) v_s v_m := by
  rfl

/-- At the `0%` mobile benchmark `(S₀, ∅)`, event-level improvement is identically zero. -/
theorem eventImprovement_self_empty {S₀ : Set X} {v_s : ℝ} (v_m : ℝ)
    (hS₀ : S₀.Nonempty) (hv_s : 0 < v_s) (x : X) :
    eventImprovement S₀ S₀ ∅ v_s v_m x = 0 := by
  rw [eventImprovement_def, hybridResponseTime_empty_right v_m hS₀ hv_s x, sub_self]

/-- At the `0%` mobile benchmark `(S₀, ∅)`, single-sample mean improvement is zero. -/
theorem sampleMeanImprovement_self_empty {ι : Type*} (E : Finset ι) (loc : ι → X)
    {S₀ : Set X} {v_s : ℝ} (v_m : ℝ) (hS₀ : S₀.Nonempty) (hv_s : 0 < v_s) :
    sampleMeanImprovement E loc S₀ S₀ ∅ v_s v_m = 0 := by
  rw [sampleMeanImprovement_def]; simp [eventImprovement_self_empty v_m hS₀ hv_s]

/-- At the `0%` mobile benchmark `(S₀, fun _ ↦ ∅)`, multi-sample mean improvement is zero. -/
theorem meanImprovement_self_empty {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) {S₀ : Set X} {v_s : ℝ} (v_m : ℝ) (hS₀ : S₀.Nonempty) (hv_s : 0 < v_s) :
    meanImprovement E samples loc S₀ S₀ (fun _ ↦ ∅) v_s v_m = 0 := by
  rw [meanImprovement_def]; simp [sampleMeanImprovement_self_empty E loc v_m hS₀ hv_s]

/-- Retaining the full stationary network `S₀` guarantees nonnegative event-level improvement. -/
theorem eventImprovement_self_nonneg {S₀ : Set X} (M : Set X) {v_s v_m : ℝ}
    (hS₀ : S₀.Nonempty) (hv_s : 0 < v_s) (hv_m : 0 < v_m) (x : X) :
    0 ≤ eventImprovement S₀ S₀ M v_s v_m x :=
  sub_nonneg.mpr (hybridResponseTime_le_stationaryResponseTime M hS₀ hv_s hv_m x)

/-- Retaining the full stationary network `S₀` yields nonnegative single-sample mean gain. -/
theorem sampleMeanImprovement_self_nonneg {ι : Type*} (E : Finset ι) (loc : ι → X)
    {S₀ : Set X} (M : Set X) {v_s v_m : ℝ}
    (hS₀ : S₀.Nonempty) (hv_s : 0 < v_s) (hv_m : 0 < v_m) :
    0 ≤ sampleMeanImprovement E loc S₀ S₀ M v_s v_m :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg E.card))
    (Finset.sum_nonneg fun i _ ↦ eventImprovement_self_nonneg M hS₀ hv_s hv_m (loc i))

/-- Retaining the full stationary network `S₀` yields nonnegative ensemble mean improvement. -/
theorem meanImprovement_self_nonneg {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) {S₀ : Set X} (M : κ → Set X) {v_s v_m : ℝ}
    (hS₀ : S₀.Nonempty) (hv_s : 0 < v_s) (hv_m : 0 < v_m) :
    0 ≤ meanImprovement E samples loc S₀ S₀ M v_s v_m :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg samples.card))
    (Finset.sum_nonneg fun k _ ↦ sampleMeanImprovement_self_nonneg E loc (M k) hS₀ hv_s hv_m)

/-- When `S₀`, `S`, and `M` are nonempty and speeds are positive, `eventImprovement` decomposes as
the maximum of the stationary change and the mobile gain relative to `S₀`. -/
theorem eventImprovement_eq_max {S₀ S M : Set X} {v_s v_m : ℝ}
    (hS₀ : S₀.Nonempty) (hS : S.Nonempty) (hM : M.Nonempty)
    (hv_s : 0 < v_s) (hv_m : 0 < v_m) (x : X) :
    eventImprovement S₀ S M v_s v_m x =
      max (stationaryResponseTime S₀ v_s x - stationaryResponseTime S v_s x)
        (stationaryResponseTime S₀ v_s x - mobileResponseTime M v_m x) := by
  rw [eventImprovement_def, ← stationaryResponseTime_eq_sInf hS₀ hv_s x,
    hybridResponseTime_eq_min hS hM hv_s hv_m x]
  rcases le_total (stationaryResponseTime S v_s x) (mobileResponseTime M v_m x) with hle | hle
  · rw [min_eq_left hle, max_eq_left (sub_le_sub_left hle _)]
  · rw [min_eq_right hle, max_eq_right (sub_le_sub_left hle _)]

/-- Relative to a nonempty baseline `S₀`, expanding nonempty responder sets increases or preserves
`eventImprovement`. -/
theorem eventImprovement_mono {S₀ S₁ S₂ M₁ M₂ : Set X} {v_s v_m : ℝ}
    (hS₀ : S₀.Nonempty) (hne : (S₁ ∪ M₁).Nonempty) (hS : S₁ ⊆ S₂) (hM : M₁ ⊆ M₂)
    (hv_s : 0 < v_s) (hv_m : 0 < v_m) (x : X) :
    eventImprovement S₀ S₁ M₁ v_s v_m x ≤ eventImprovement S₀ S₂ M₂ v_s v_m x := by
  rw [eventImprovement_def, eventImprovement_def, ← stationaryResponseTime_eq_sInf hS₀ hv_s x]
  exact sub_le_sub_left (hybridResponseTime_anti hne hS hM hv_s hv_m x) _

/-- Relative to a nonempty baseline `S₀`, expanding nonempty responder sets across mobility samples
increases or preserves `meanImprovement`. -/
theorem meanImprovement_mono {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) {S₀ S₁ S₂ : Set X} {M₁ M₂ : κ → Set X} {v_s v_m : ℝ}
    (hS₀ : S₀.Nonempty) (hne : ∀ k ∈ samples, (S₁ ∪ M₁ k).Nonempty) (hS : S₁ ⊆ S₂)
    (hM : ∀ k ∈ samples, M₁ k ⊆ M₂ k) (hv_s : 0 < v_s) (hv_m : 0 < v_m) :
    meanImprovement E samples loc S₀ S₁ M₁ v_s v_m ≤
      meanImprovement E samples loc S₀ S₂ M₂ v_s v_m :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦
        eventImprovement_mono hS₀ (hne k hk) hS (hM k hk) hv_s hv_m (loc i))
      (inv_nonneg.mpr (Nat.cast_nonneg E.card)))
    (inv_nonneg.mpr (Nat.cast_nonneg samples.card))

/-- Fubini identity: averaging across mobility samples and across incidents commutes. -/
theorem meanImprovement_eq_event_avg {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) (S₀ S : Set X) (M : κ → Set X) (v_s v_m : ℝ) :
    meanImprovement E samples loc S₀ S M v_s v_m =
      (E.card : ℝ)⁻¹ * ∑ i ∈ E,
        ((samples.card : ℝ)⁻¹ * ∑ k ∈ samples, eventImprovement S₀ S (M k) v_s v_m (loc i)) := by
  rw [meanImprovement_def]
  simp only [sampleMeanImprovement_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]; ring

/-! ### Outcome Shares: Improved, Worsened, and Unchanged Trichotomy -/

private noncomputable def empiricalShare {ι : Type*} (E : Finset ι) (p : ι → Prop) : ℝ :=
  ((@Finset.filter ι p (fun i ↦ Classical.propDecidable (p i)) E).card : ℝ) / E.card

private theorem filter_propDecidable_eq {ι : Type*} (E : Finset ι) (p : ι → Prop)
    [DecidablePred p] :
    @Finset.filter ι p (fun i ↦ Classical.propDecidable (p i)) E = E.filter p := by
  ext x; simp

private theorem empiricalShare_nonneg {ι : Type*} (E : Finset ι) (p : ι → Prop) :
    0 ≤ empiricalShare E p :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem empiricalShare_le_one {ι : Type*} {E : Finset ι} (hE : E.Nonempty)
    (p : ι → Prop) : empiricalShare E p ≤ 1 := by
  classical
  rw [empiricalShare, filter_propDecidable_eq, div_le_one (Nat.cast_pos.mpr hE.card_pos)]
  exact Nat.cast_le.mpr (Finset.card_filter_le E p)

private theorem empiricalShare_mono {ι : Type*} (E : Finset ι) {p q : ι → Prop}
    (hpq : ∀ i ∈ E, p i → q i) : empiricalShare E p ≤ empiricalShare E q := by
  classical
  rw [empiricalShare, empiricalShare, filter_propDecidable_eq, filter_propDecidable_eq]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_))
    (Nat.cast_nonneg E.card)
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hpq i hi.1 hi.2⟩

private theorem empiricalShare_eq_zero_of_forall_not {ι : Type*} (E : Finset ι) {p : ι → Prop}
    (hnot : ∀ i ∈ E, ¬ p i) : empiricalShare E p = 0 := by
  classical
  rw [empiricalShare, filter_propDecidable_eq]
  have hp : E.filter p = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    exact hnot i
  rw [hp, Finset.card_empty, Nat.cast_zero, zero_div]

private theorem empiricalShare_pos_of_exists {ι : Type*} {E : Finset ι} {p : ι → Prop}
    (hex : ∃ i ∈ E, p i) : 0 < empiricalShare E p := by
  classical
  rcases hex with ⟨i, hi, hpi⟩
  have hE : E.Nonempty := ⟨i, hi⟩
  rw [empiricalShare, filter_propDecidable_eq]
  exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hpi⟩⟩))
    (Nat.cast_pos.mpr hE.card_pos)

private theorem empiricalShare_lt_of_le_of_strict {ι : Type*} {E : Finset ι} {p q : ι → Prop}
    (hpq : ∀ i ∈ E, p i → q i) (hstrict : ∃ i ∈ E, ¬ p i ∧ q i) :
    empiricalShare E p < empiricalShare E q := by
  classical
  rcases hstrict with ⟨i₀, hi₀, hnp, hq₀⟩
  have hE : E.Nonempty := ⟨i₀, hi₀⟩
  rw [empiricalShare, empiricalShare, filter_propDecidable_eq, filter_propDecidable_eq]
  refine div_lt_div_of_pos_right (Nat.cast_lt.mpr (Finset.card_lt_card ?_))
    (Nat.cast_pos.mpr hE.card_pos)
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hpq i hi.1 hi.2⟩
  · have hmem : i₀ ∈ E.filter q := Finset.mem_filter.mpr ⟨hi₀, hq₀⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact hnp hmem.2

private theorem empiricalShare_trichotomy {ι : Type*} {E : Finset ι} (hE : E.Nonempty)
    (f : ι → ℝ) :
    empiricalShare E (fun i ↦ 0 < f i) + empiricalShare E (fun i ↦ f i < 0) +
      empiricalShare E (fun i ↦ f i = 0) = 1 := by
  classical
  rw [empiricalShare, empiricalShare, empiricalShare, filter_propDecidable_eq,
    filter_propDecidable_eq, filter_propDecidable_eq, ← add_div, ← add_div,
    div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hE.card_ne_zero)]
  norm_cast
  have hd1 : Disjoint (E.filter fun i ↦ 0 < f i) (E.filter fun i ↦ f i < 0) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hd2 : Disjoint ((E.filter fun i ↦ 0 < f i) ∪ (E.filter fun i ↦ f i < 0))
      (E.filter fun i ↦ f i = 0) := by
    rw [Finset.disjoint_left]
    intro i hi h0
    rw [Finset.mem_filter] at h0
    rcases Finset.mem_union.mp hi with hp | hn
    · exact ne_of_gt (Finset.mem_filter.mp hp).2 h0.2
    · exact ne_of_lt (Finset.mem_filter.mp hn).2 h0.2
  have hunion : ((E.filter fun i ↦ 0 < f i) ∪ (E.filter fun i ↦ f i < 0)) ∪
      (E.filter fun i ↦ f i = 0) = E := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨by rintro ((⟨hi, -⟩ | ⟨hi, -⟩) | ⟨hi, -⟩) <;> exact hi, fun hi ↦ ?_⟩
    rcases lt_trichotomy (f i) 0 with hn | hz | hp
    · exact Or.inl (Or.inr ⟨hi, hn⟩)
    · exact Or.inr ⟨hi, hz⟩
    · exact Or.inl (Or.inl ⟨hi, hp⟩)
  rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hunion]

/-- Share of incidents `i ∈ E` with `0 < eventImprovement` under a single sample `M`. -/
noncomputable def sampleImprovedShare {ι : Type*} (E : Finset ι) (loc : ι → X)
    (S₀ S M : Set X) (v_s v_m : ℝ) : ℝ :=
  ((@Finset.filter ι (fun i ↦ 0 < eventImprovement S₀ S M v_s v_m (loc i))
    (fun i ↦ Classical.propDecidable (0 < eventImprovement S₀ S M v_s v_m (loc i))) E).card : ℝ) /
    E.card

/-- Unfolding equation for `sampleImprovedShare`. -/
theorem sampleImprovedShare_def {ι : Type*} (E : Finset ι) (loc : ι → X)
    (S₀ S M : Set X) (v_s v_m : ℝ) :
    sampleImprovedShare E loc S₀ S M v_s v_m =
      ((@Finset.filter ι (fun i ↦ 0 < eventImprovement S₀ S M v_s v_m (loc i))
        (fun i ↦ Classical.propDecidable (0 < eventImprovement S₀ S M v_s v_m (loc i)))
        E).card : ℝ) / E.card := by rfl

/-- Share of incidents `i ∈ E` with `eventImprovement < 0` under a single sample `M`. -/
noncomputable def sampleWorsenedShare {ι : Type*} (E : Finset ι) (loc : ι → X)
    (S₀ S M : Set X) (v_s v_m : ℝ) : ℝ :=
  ((@Finset.filter ι (fun i ↦ eventImprovement S₀ S M v_s v_m (loc i) < 0)
    (fun i ↦ Classical.propDecidable (eventImprovement S₀ S M v_s v_m (loc i) < 0)) E).card : ℝ) /
    E.card

/-- Unfolding equation for `sampleWorsenedShare`. -/
theorem sampleWorsenedShare_def {ι : Type*} (E : Finset ι) (loc : ι → X)
    (S₀ S M : Set X) (v_s v_m : ℝ) :
    sampleWorsenedShare E loc S₀ S M v_s v_m =
      ((@Finset.filter ι (fun i ↦ eventImprovement S₀ S M v_s v_m (loc i) < 0)
        (fun i ↦ Classical.propDecidable (eventImprovement S₀ S M v_s v_m (loc i) < 0))
        E).card : ℝ) / E.card := by rfl

/-- Share of incidents `i ∈ E` with `eventImprovement = 0` under a single sample `M`. -/
noncomputable def sampleUnchangedShare {ι : Type*} (E : Finset ι) (loc : ι → X)
    (S₀ S M : Set X) (v_s v_m : ℝ) : ℝ :=
  ((@Finset.filter ι (fun i ↦ eventImprovement S₀ S M v_s v_m (loc i) = 0)
    (fun i ↦ Classical.propDecidable (eventImprovement S₀ S M v_s v_m (loc i) = 0)) E).card : ℝ) /
    E.card

/-- Unfolding equation for `sampleUnchangedShare`. -/
theorem sampleUnchangedShare_def {ι : Type*} (E : Finset ι) (loc : ι → X)
    (S₀ S M : Set X) (v_s v_m : ℝ) :
    sampleUnchangedShare E loc S₀ S M v_s v_m =
      ((@Finset.filter ι (fun i ↦ eventImprovement S₀ S M v_s v_m (loc i) = 0)
        (fun i ↦ Classical.propDecidable (eventImprovement S₀ S M v_s v_m (loc i) = 0))
        E).card : ℝ) / E.card := by rfl

/-- Multi-sample ensemble average share of improved incidents across `samples`. -/
noncomputable def improvedShare {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) (S₀ S : Set X) (M : κ → Set X) (v_s v_m : ℝ) : ℝ :=
  (samples.card : ℝ)⁻¹ * ∑ k ∈ samples, sampleImprovedShare E loc S₀ S (M k) v_s v_m

/-- Unfolding equation for `improvedShare`. -/
theorem improvedShare_def {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) (S₀ S : Set X) (M : κ → Set X) (v_s v_m : ℝ) :
    improvedShare E samples loc S₀ S M v_s v_m =
      (samples.card : ℝ)⁻¹ * ∑ k ∈ samples, sampleImprovedShare E loc S₀ S (M k) v_s v_m := by rfl

/-- Multi-sample ensemble average share of worsened incidents across `samples`. -/
noncomputable def worsenedShare {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) (S₀ S : Set X) (M : κ → Set X) (v_s v_m : ℝ) : ℝ :=
  (samples.card : ℝ)⁻¹ * ∑ k ∈ samples, sampleWorsenedShare E loc S₀ S (M k) v_s v_m

/-- Unfolding equation for `worsenedShare`. -/
theorem worsenedShare_def {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) (S₀ S : Set X) (M : κ → Set X) (v_s v_m : ℝ) :
    worsenedShare E samples loc S₀ S M v_s v_m =
      (samples.card : ℝ)⁻¹ * ∑ k ∈ samples, sampleWorsenedShare E loc S₀ S (M k) v_s v_m := by rfl

/-- Multi-sample ensemble average share of unchanged incidents across `samples`. -/
noncomputable def unchangedShare {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) (S₀ S : Set X) (M : κ → Set X) (v_s v_m : ℝ) : ℝ :=
  (samples.card : ℝ)⁻¹ * ∑ k ∈ samples, sampleUnchangedShare E loc S₀ S (M k) v_s v_m

/-- Unfolding equation for `unchangedShare`. -/
theorem unchangedShare_def {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) (S₀ S : Set X) (M : κ → Set X) (v_s v_m : ℝ) :
    unchangedShare E samples loc S₀ S M v_s v_m =
      (samples.card : ℝ)⁻¹ * ∑ k ∈ samples, sampleUnchangedShare E loc S₀ S (M k) v_s v_m := by rfl

private theorem sampleAvg_nonneg {κ : Type*} (samples : Finset κ) {g : κ → ℝ}
    (hg : ∀ k ∈ samples, 0 ≤ g k) :
    0 ≤ (samples.card : ℝ)⁻¹ * ∑ k ∈ samples, g k :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg samples.card)) (Finset.sum_nonneg hg)

private theorem sampleAvg_le_one {κ : Type*} {samples : Finset κ} (hs : samples.Nonempty)
    {g : κ → ℝ} (hg : ∀ k ∈ samples, g k ≤ 1) :
    (samples.card : ℝ)⁻¹ * ∑ k ∈ samples, g k ≤ 1 := by
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr hs.card_pos), mul_one]
  exact (Finset.sum_le_sum hg).trans_eq (by simp)

/-- Ensemble improved share is nonnegative. -/
theorem improvedShare_nonneg {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) (S₀ S : Set X) (M : κ → Set X) (v_s v_m : ℝ) :
    0 ≤ improvedShare E samples loc S₀ S M v_s v_m :=
  sampleAvg_nonneg samples fun _ _ ↦ empiricalShare_nonneg E _

/-- Ensemble improved share is at most `1` for nonempty incident and sample sets. -/
theorem improvedShare_le_one {ι κ : Type*} {E : Finset ι} {samples : Finset κ}
    (hE : E.Nonempty) (hsamples : samples.Nonempty)
    (loc : ι → X) (S₀ S : Set X) (M : κ → Set X) (v_s v_m : ℝ) :
    improvedShare E samples loc S₀ S M v_s v_m ≤ 1 :=
  sampleAvg_le_one hsamples fun _ _ ↦ empiricalShare_le_one hE _

/-- Ensemble worsened share is nonnegative. -/
theorem worsenedShare_nonneg {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) (S₀ S : Set X) (M : κ → Set X) (v_s v_m : ℝ) :
    0 ≤ worsenedShare E samples loc S₀ S M v_s v_m :=
  sampleAvg_nonneg samples fun _ _ ↦ empiricalShare_nonneg E _

/-- Ensemble worsened share is at most `1` for nonempty incident and sample sets. -/
theorem worsenedShare_le_one {ι κ : Type*} {E : Finset ι} {samples : Finset κ}
    (hE : E.Nonempty) (hsamples : samples.Nonempty)
    (loc : ι → X) (S₀ S : Set X) (M : κ → Set X) (v_s v_m : ℝ) :
    worsenedShare E samples loc S₀ S M v_s v_m ≤ 1 :=
  sampleAvg_le_one hsamples fun _ _ ↦ empiricalShare_le_one hE _

/-- Ensemble unchanged share is nonnegative. -/
theorem unchangedShare_nonneg {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) (S₀ S : Set X) (M : κ → Set X) (v_s v_m : ℝ) :
    0 ≤ unchangedShare E samples loc S₀ S M v_s v_m :=
  sampleAvg_nonneg samples fun _ _ ↦ empiricalShare_nonneg E _

/-- Ensemble unchanged share is at most `1` for nonempty incident and sample sets. -/
theorem unchangedShare_le_one {ι κ : Type*} {E : Finset ι} {samples : Finset κ}
    (hE : E.Nonempty) (hsamples : samples.Nonempty)
    (loc : ι → X) (S₀ S : Set X) (M : κ → Set X) (v_s v_m : ℝ) :
    unchangedShare E samples loc S₀ S M v_s v_m ≤ 1 :=
  sampleAvg_le_one hsamples fun _ _ ↦ empiricalShare_le_one hE _

/-- Single-sample partition of unity: improved, worsened, and unchanged shares sum to `1`. -/
theorem sampleImprovedShare_add_sampleWorsenedShare_add_sampleUnchangedShare
    {ι : Type*} {E : Finset ι} (hE : E.Nonempty) (loc : ι → X)
    (S₀ S M : Set X) (v_s v_m : ℝ) :
    sampleImprovedShare E loc S₀ S M v_s v_m + sampleWorsenedShare E loc S₀ S M v_s v_m +
      sampleUnchangedShare E loc S₀ S M v_s v_m = 1 :=
  empiricalShare_trichotomy hE (fun i ↦ eventImprovement S₀ S M v_s v_m (loc i))

/-- Ensemble partition of unity: for nonempty incident and mobility-sample sets, the improved,
worsened, and unchanged shares sum to `1`. -/
theorem improvedShare_add_worsenedShare_add_unchangedShare
    {ι κ : Type*} {E : Finset ι} {samples : Finset κ}
    (hE : E.Nonempty) (hsamples : samples.Nonempty)
    (loc : ι → X) (S₀ S : Set X) (M : κ → Set X) (v_s v_m : ℝ) :
    improvedShare E samples loc S₀ S M v_s v_m + worsenedShare E samples loc S₀ S M v_s v_m +
      unchangedShare E samples loc S₀ S M v_s v_m = 1 := by
  rw [improvedShare_def, worsenedShare_def, unchangedShare_def,
    ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hsum : ∑ k ∈ samples, (sampleImprovedShare E loc S₀ S (M k) v_s v_m +
      sampleWorsenedShare E loc S₀ S (M k) v_s v_m +
      sampleUnchangedShare E loc S₀ S (M k) v_s v_m) = samples.card :=
    (Finset.sum_congr rfl fun k _ ↦
      sampleImprovedShare_add_sampleWorsenedShare_add_sampleUnchangedShare hE loc S₀ S
        (M k) v_s v_m).trans (by simp)
  rw [hsum]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hsamples.card_ne_zero)

/-- Retaining the full stationary baseline `S₀` yields zero `worsenedShare`. -/
theorem worsenedShare_self_eq_zero {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) {S₀ : Set X} (M : κ → Set X) {v_s v_m : ℝ}
    (hS₀ : S₀.Nonempty) (hv_s : 0 < v_s) (hv_m : 0 < v_m) :
    worsenedShare E samples loc S₀ S₀ M v_s v_m = 0 := by
  have hz : ∀ k ∈ samples, sampleWorsenedShare E loc S₀ S₀ (M k) v_s v_m = 0 := fun k _ ↦
    empiricalShare_eq_zero_of_forall_not E fun i _ ↦
      not_lt_of_ge (eventImprovement_self_nonneg (M k) hS₀ hv_s hv_m (loc i))
  rw [worsenedShare_def, Finset.sum_eq_zero hz, mul_zero]

/-- Characterization of worsened incidents: relative to a nonempty baseline `S₀`, for nonempty
`S ∪ M` and positive speeds, `eventImprovement < 0` iff `\mathrm{infDist}(x, S₀) <
\mathrm{infDist}(x, S)` (when `S` is nonempty) and mobile arrival time strictly exceeds baseline
stationary retrieval time (when `M` is nonempty). -/
theorem eventImprovement_lt_zero_iff {S₀ S M : Set X} {v_s v_m : ℝ} {x : X}
    (hS₀ : S₀.Nonempty) (hne : (S ∪ M).Nonempty) (hv_s : 0 < v_s) (hv_m : 0 < v_m) :
    eventImprovement S₀ S M v_s v_m x < 0 ↔
      (S.Nonempty → Metric.infDist x S₀ < Metric.infDist x S) ∧
        (M.Nonempty → stationaryResponseTime S₀ v_s x < mobileResponseTime M v_m x) := by
  rw [eventImprovement_def, sub_lt_zero]
  have hstat_lt : stationaryResponseTime S₀ v_s x < stationaryResponseTime S v_s x ↔
      Metric.infDist x S₀ < Metric.infDist x S := by
    rw [← stationaryResponseTime_eq_sInf hS₀ hv_s x,
      csInf_lt_iff (bddBelow_stationary_image S₀ hv_s x) (hS₀.image _),
      stationaryResponseTime_def, Metric.infDist_lt_iff hS₀]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨s₀, hs₀, rfl⟩, hlt⟩
      exact ⟨s₀, hs₀, (mul_lt_mul_iff_right₀ zero_lt_two).mp
        ((div_lt_div_iff_of_pos_right hv_s).mp hlt)⟩
    · rintro ⟨s₀, hs₀, hlt⟩
      exact ⟨2 * dist x s₀ / v_s, ⟨s₀, hs₀, rfl⟩, (div_lt_div_iff_of_pos_right hv_s).mpr
        ((mul_lt_mul_iff_right₀ zero_lt_two).mpr hlt)⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hM : M.Nonempty := by simpa using hne
    rw [hybridResponseTime_empty_left v_s hM hv_m x]; simp [hM]
  · rcases M.eq_empty_or_nonempty with rfl | hM
    · rw [hybridResponseTime_empty_right v_m hS hv_s x, hstat_lt]; simp [hS]
    · rw [hybridResponseTime_eq_min hS hM hv_s hv_m x, lt_min_iff, hstat_lt]; simp [hS, hM]

/-- Under stationary reallocation `S ⊆ S₀` from a nonempty baseline `S₀`, for nonempty `S ∪ M` and
positive speeds, worsening occurs iff `\mathrm{infDist}(x, S₀) ≠ \mathrm{infDist}(x, S)` (when `S`
is nonempty) and mobile arrival strictly exceeds baseline stationary retrieval time (when `M` is
nonempty). -/
theorem eventImprovement_lt_zero_iff_of_subset {S₀ S M : Set X} {v_s v_m : ℝ} {x : X}
    (hS₀ : S₀.Nonempty) (hsub : S ⊆ S₀) (hne : (S ∪ M).Nonempty)
    (hv_s : 0 < v_s) (hv_m : 0 < v_m) :
    eventImprovement S₀ S M v_s v_m x < 0 ↔
      (S.Nonempty → Metric.infDist x S₀ ≠ Metric.infDist x S) ∧
        (M.Nonempty → stationaryResponseTime S₀ v_s x < mobileResponseTime M v_m x) := by
  rw [eventImprovement_lt_zero_iff hS₀ hne hv_s hv_m]
  exact and_congr_left' (forall_congr' fun hS ↦
    lt_iff_le_and_ne.trans (and_iff_right (Metric.infDist_le_infDist_of_subset hsub hS)))

/-! ### Policy Reliability and Closed-Disk Spatial Reachability -/

/-- Share of incidents `i ∈ E` reached within threshold `τ` under a single mobility sample `M`. -/
noncomputable def sampleReliability {ι : Type*} (E : Finset ι) (loc : ι → X)
    (S M : Set X) (v_s v_m τ : ℝ) : ℝ :=
  ((@Finset.filter ι (fun i ↦ hybridResponseTime S M v_s v_m (loc i) ≤ τ)
    (fun i ↦ Classical.propDecidable (hybridResponseTime S M v_s v_m (loc i) ≤ τ))
    E).card : ℝ) / E.card

/-- Unfolding equation for `sampleReliability`. -/
theorem sampleReliability_def {ι : Type*} (E : Finset ι) (loc : ι → X)
    (S M : Set X) (v_s v_m τ : ℝ) :
    sampleReliability E loc S M v_s v_m τ =
      ((@Finset.filter ι (fun i ↦ hybridResponseTime S M v_s v_m (loc i) ≤ τ)
        (fun i ↦ Classical.propDecidable (hybridResponseTime S M v_s v_m (loc i) ≤ τ))
        E).card : ℝ) / E.card := by rfl

/-- Multi-sample ensemble reliability within response window `τ` across `samples`. -/
noncomputable def policyReliability {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) (S : Set X) (M : κ → Set X) (v_s v_m τ : ℝ) : ℝ :=
  (samples.card : ℝ)⁻¹ * ∑ k ∈ samples, sampleReliability E loc S (M k) v_s v_m τ

/-- Unfolding equation for `policyReliability`. -/
theorem policyReliability_def {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) (S : Set X) (M : κ → Set X) (v_s v_m τ : ℝ) :
    policyReliability E samples loc S M v_s v_m τ =
      (samples.card : ℝ)⁻¹ * ∑ k ∈ samples, sampleReliability E loc S (M k) v_s v_m τ := by rfl

/-- Policy reliability is nonnegative. -/
theorem policyReliability_nonneg {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) (S : Set X) (M : κ → Set X) (v_s v_m τ : ℝ) :
    0 ≤ policyReliability E samples loc S M v_s v_m τ :=
  sampleAvg_nonneg samples fun _ _ ↦ empiricalShare_nonneg E _

/-- Policy reliability is bounded above by `1` for nonempty incident and sample sets. -/
theorem policyReliability_le_one {ι κ : Type*} {E : Finset ι} {samples : Finset κ}
    (hE : E.Nonempty) (hsamples : samples.Nonempty)
    (loc : ι → X) (S : Set X) (M : κ → Set X) (v_s v_m τ : ℝ) :
    policyReliability E samples loc S M v_s v_m τ ≤ 1 :=
  sampleAvg_le_one hsamples fun _ _ ↦ empiricalShare_le_one hE _

/-- Policy reliability lies in `[0, 1]` for nonempty incident and sample sets. -/
theorem policyReliability_mem_Icc {ι κ : Type*} {E : Finset ι} {samples : Finset κ}
    (hE : E.Nonempty) (hsamples : samples.Nonempty)
    (loc : ι → X) (S : Set X) (M : κ → Set X) (v_s v_m τ : ℝ) :
    policyReliability E samples loc S M v_s v_m τ ∈ Set.Icc 0 1 :=
  ⟨policyReliability_nonneg E samples loc S M v_s v_m τ,
    policyReliability_le_one hE hsamples loc S M v_s v_m τ⟩

/-- Threshold monotonicity of `policyReliability` in the target response window `τ`. -/
theorem monotone_policyReliability {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) (S : Set X) (M : κ → Set X) (v_s v_m : ℝ) :
    Monotone (policyReliability E samples loc S M v_s v_m) := fun _ _ hτ ↦
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ ↦ empiricalShare_mono E fun _ _ hle ↦ hle.trans hτ)
    (inv_nonneg.mpr (Nat.cast_nonneg samples.card))

/-- Responder-expansion monotonicity: enlarging nonempty responder sets increases or preserves
`policyReliability`. -/
theorem policyReliability_mono_sets {ι κ : Type*} (E : Finset ι) (samples : Finset κ)
    (loc : ι → X) {S₁ S₂ : Set X} {M₁ M₂ : κ → Set X} {v_s v_m : ℝ} (τ : ℝ)
    (hne : ∀ k ∈ samples, (S₁ ∪ M₁ k).Nonempty) (hS : S₁ ⊆ S₂)
    (hM : ∀ k ∈ samples, M₁ k ⊆ M₂ k) (hv_s : 0 < v_s) (hv_m : 0 < v_m) :
    policyReliability E samples loc S₁ M₁ v_s v_m τ ≤
      policyReliability E samples loc S₂ M₂ v_s v_m τ :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k hk ↦ empiricalShare_mono E fun i _ hle ↦
      (hybridResponseTime_anti (hne k hk) hS (hM k hk) hv_s hv_m (loc i)).trans hle)
    (inv_nonneg.mpr (Nat.cast_nonneg samples.card))

/-- Spatial reach-radius equivalence: an incident `x` is reached within time `τ` under nonempty
`(S, M)` iff `\mathrm{infDist}(x, S) ≤ (v_s / 2) * τ` or `\mathrm{infDist}(x, M) ≤ v_m * τ`. -/
theorem hybridResponseTime_le_iff_infDist {S M : Set X} {v_s v_m τ : ℝ} {x : X}
    (hS : S.Nonempty) (hM : M.Nonempty) (hv_s : 0 < v_s) (hv_m : 0 < v_m) :
    hybridResponseTime S M v_s v_m x ≤ τ ↔
      Metric.infDist x S ≤ (v_s / 2) * τ ∨ Metric.infDist x M ≤ v_m * τ := by
  rw [hybridResponseTime_eq_min hS hM hv_s hv_m x, min_le_iff,
    stationaryResponseTime_def, mobileResponseTime_def, div_le_iff₀ hv_s, div_le_iff₀ hv_m]
  exact ⟨by rintro (hs | hm); exacts [Or.inl (by linarith), Or.inr (by linarith)],
    by rintro (hs | hm); exacts [Or.inl (by linarith), Or.inr (by linarith)]⟩

private theorem infDist_le_iff_closedBall_nonempty [ProperSpace X] {A : Set X}
    (hA : A.Nonempty) (hAc : IsClosed A) (x : X) (r : ℝ) :
    Metric.infDist x A ≤ r ↔ (A ∩ Metric.closedBall x r).Nonempty := by
  constructor
  · intro hle
    rcases Metric.exists_mem_closure_infDist_eq_dist hA x with ⟨y, hy, hdist⟩
    rw [hAc.closure_eq] at hy
    exact ⟨y, hy, by rw [Metric.mem_closedBall, dist_comm, ← hdist]; exact hle⟩
  · rintro ⟨y, hyA, hyB⟩
    rw [Metric.mem_closedBall, dist_comm] at hyB
    exact (Metric.infDist_le_dist_of_mem hyA).trans hyB

/-- Closed-disk reachability on a proper metric space: for closed nonempty `S` and `M`, an
incident at `x` is reached within time `τ` iff `S` intersects `Metric.closedBall x ((v_s / 2) * τ)`
or `M` intersects `Metric.closedBall x (v_m * τ)`. -/
theorem hybridResponseTime_le_iff_closedBall_nonempty [ProperSpace X]
    {S M : Set X} {v_s v_m τ : ℝ} {x : X}
    (hS : S.Nonempty) (hM : M.Nonempty) (hSc : IsClosed S) (hMc : IsClosed M)
    (hv_s : 0 < v_s) (hv_m : 0 < v_m) :
    hybridResponseTime S M v_s v_m x ≤ τ ↔
      (S ∩ Metric.closedBall x ((v_s / 2) * τ)).Nonempty ∨
        (M ∩ Metric.closedBall x (v_m * τ)).Nonempty := by
  rw [hybridResponseTime_le_iff_infDist hS hM hv_s hv_m,
    infDist_le_iff_closedBall_nonempty hS hSc x ((v_s / 2) * τ),
    infDist_le_iff_closedBall_nonempty hM hMc x (v_m * τ)]

/-! ### General Metric-Space Complementarity for Strict Interior Optimum -/

/-- Sufficient geometric complementarity conditions under which an intermediate hybrid deployment
`(S, M)` (`S ⊆ S₀`) strictly outperforms both the `0%` stationary-only benchmark `(S₀, ∅)` and the
`100%` mobile-only policy `(∅, M)` in `meanImprovement`, while incurring zero worsened incidents
and a strictly positive share of improved incidents. -/
theorem meanImprovement_strict_interior_optimum {ι κ : Type*}
    {E : Finset ι} {samples : Finset κ} (loc : ι → X)
    {S₀ S : Set X} {M : κ → Set X} {v_s v_m : ℝ}
    (hsamples : samples.Nonempty) (hsub : S ⊆ S₀) (hS : S.Nonempty)
    (hM : ∀ k ∈ samples, (M k).Nonempty) (hv_s : 0 < v_s) (hv_m : 0 < v_m)
    (hretain : ∀ i ∈ E, Metric.infDist (loc i) S ≤ Metric.infDist (loc i) S₀)
    (hmob_gain : ∀ k ∈ samples,
      ∃ i ∈ E, mobileResponseTime (M k) v_m (loc i) < stationaryResponseTime S₀ v_s (loc i))
    (hstat_gain : ∀ k ∈ samples,
      ∃ i ∈ E, stationaryResponseTime S v_s (loc i) < mobileResponseTime (M k) v_m (loc i)) :
    meanImprovement E samples loc S₀ S₀ (fun _ ↦ ∅) v_s v_m <
        meanImprovement E samples loc S₀ S M v_s v_m ∧
      meanImprovement E samples loc S₀ ∅ M v_s v_m <
        meanImprovement E samples loc S₀ S M v_s v_m ∧
      worsenedShare E samples loc S₀ S M v_s v_m = 0 ∧
      0 < improvedShare E samples loc S₀ S M v_s v_m := by
  have hS₀ : S₀.Nonempty := hS.mono hsub
  rcases hsamples with ⟨k₀, hk₀⟩
  rcases hmob_gain k₀ hk₀ with ⟨i_e, hi_e, -⟩
  have hE : E.Nonempty := ⟨i_e, hi_e⟩
  have hstat_eq : ∀ i ∈ E,
      stationaryResponseTime S v_s (loc i) = stationaryResponseTime S₀ v_s (loc i) := by
    intro i hi
    have hd : Metric.infDist (loc i) S = Metric.infDist (loc i) S₀ :=
      le_antisymm (hretain i hi) (Metric.infDist_le_infDist_of_subset hsub hS)
    rw [stationaryResponseTime_def, stationaryResponseTime_def, hd]
  have hnonneg_ev : ∀ k ∈ samples, ∀ i ∈ E,
      0 ≤ eventImprovement S₀ S (M k) v_s v_m (loc i) := by
    intro k _ i hi
    rw [eventImprovement_def, ← hstat_eq i hi]
    exact sub_nonneg.mpr (hybridResponseTime_le_stationaryResponseTime (M k) hS hv_s hv_m (loc i))
  have hpos_ev : ∀ k ∈ samples, ∃ i ∈ E, 0 < eventImprovement S₀ S (M k) v_s v_m (loc i) := by
    intro k hk
    rcases hmob_gain k hk with ⟨i, hi, hlt⟩
    exact ⟨i, hi, sub_pos.mpr
      ((hybridResponseTime_le_mobileResponseTime S (hM k hk) hv_s hv_m (loc i)).trans_lt hlt)⟩
  have hpos_E : (0 : ℝ) < (E.card : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hE.card_pos)
  have hpos_S : (0 : ℝ) < (samples.card : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨k₀, hk₀⟩))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [meanImprovement_self_empty E samples loc v_m hS₀ hv_s, meanImprovement_def]
    refine mul_pos hpos_S (Finset.sum_pos (fun k hk ↦ ?_) ⟨k₀, hk₀⟩)
    rcases hpos_ev k hk with ⟨i, hi, hipos⟩
    exact mul_pos hpos_E (Finset.sum_pos' (fun j hj ↦ hnonneg_ev k hk j hj) ⟨i, hi, hipos⟩)
  · rw [meanImprovement_def, meanImprovement_def]
    refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨k₀, hk₀, ?_⟩) hpos_S
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hpos_E.le
      have hne : ((∅ : Set X) ∪ M k).Nonempty := by simpa using hM k hk
      exact eventImprovement_mono hS₀ hne (Set.empty_subset S) Set.Subset.rfl hv_s hv_m (loc i)
    · rcases hstat_gain k₀ hk₀ with ⟨i, hi, hlt⟩
      refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, hi, ?_⟩) hpos_E
      · have hne : ((∅ : Set X) ∪ M k₀).Nonempty := by simpa using hM k₀ hk₀
        exact eventImprovement_mono hS₀ hne (Set.empty_subset S) Set.Subset.rfl hv_s hv_m (loc j)
      · rw [eventImprovement_def, eventImprovement_def,
          hybridResponseTime_empty_left v_s (hM k₀ hk₀) hv_m (loc i)]
        have hhyb :=
          (hybridResponseTime_le_stationaryResponseTime (M k₀) hS hv_s hv_m (loc i)).trans_lt hlt
        linarith
  · have hz : ∀ k ∈ samples, sampleWorsenedShare E loc S₀ S (M k) v_s v_m = 0 := fun k hk ↦
      empiricalShare_eq_zero_of_forall_not E fun i hi ↦ not_lt_of_ge (hnonneg_ev k hk i hi)
    rw [worsenedShare_def, Finset.sum_eq_zero hz, mul_zero]
  · exact mul_pos hpos_S (Finset.sum_pos
      (fun k hk ↦ empiricalShare_pos_of_exists (hpos_ev k hk)) ⟨k₀, hk₀⟩)

/-- Sufficient geometric complementarity conditions under which an intermediate hybrid deployment
`(S, M)` strictly exceeds both the `0%` stationary-only benchmark `(S₀, ∅)` and the `100%`
mobile-only policy `(∅, M)` in `policyReliability` at threshold `τ`. -/
theorem policyReliability_strict_interior_optimum {ι κ : Type*}
    {E : Finset ι} {samples : Finset κ} (loc : ι → X)
    {S₀ S : Set X} {M : κ → Set X} {v_s v_m τ : ℝ}
    (hsamples : samples.Nonempty) (hsub : S ⊆ S₀) (hS : S.Nonempty)
    (hM : ∀ k ∈ samples, (M k).Nonempty) (hv_s : 0 < v_s) (hv_m : 0 < v_m)
    (hretain : ∀ i ∈ E, stationaryResponseTime S₀ v_s (loc i) ≤ τ →
      stationaryResponseTime S v_s (loc i) ≤ τ)
    (hmob_reach : ∀ k ∈ samples, ∃ i ∈ E,
      τ < stationaryResponseTime S₀ v_s (loc i) ∧ mobileResponseTime (M k) v_m (loc i) ≤ τ)
    (hstat_reach : ∀ k ∈ samples, ∃ i ∈ E,
      stationaryResponseTime S v_s (loc i) ≤ τ ∧ τ < mobileResponseTime (M k) v_m (loc i)) :
    policyReliability E samples loc S₀ (fun _ ↦ ∅) v_s v_m τ <
        policyReliability E samples loc S M v_s v_m τ ∧
      policyReliability E samples loc ∅ M v_s v_m τ <
        policyReliability E samples loc S M v_s v_m τ := by
  have hS₀ : S₀.Nonempty := hS.mono hsub
  rcases hsamples with ⟨k₀, hk₀⟩
  have hpos_S : (0 : ℝ) < (samples.card : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨k₀, hk₀⟩))
  have hle_zero : ∀ k ∈ samples, ∀ j ∈ E,
      hybridResponseTime S₀ ∅ v_s v_m (loc j) ≤ τ →
        hybridResponseTime S (M k) v_s v_m (loc j) ≤ τ := by
    intro k _ j hj hle
    rw [hybridResponseTime_empty_right v_m hS₀ hv_s (loc j)] at hle
    exact (hybridResponseTime_le_stationaryResponseTime (M k) hS hv_s hv_m (loc j)).trans
      (hretain j hj hle)
  have hle_one : ∀ k ∈ samples, ∀ j ∈ E,
      hybridResponseTime ∅ (M k) v_s v_m (loc j) ≤ τ →
        hybridResponseTime S (M k) v_s v_m (loc j) ≤ τ := by
    intro k hk j _ hle
    have hne : ((∅ : Set X) ∪ M k).Nonempty := by simpa using hM k hk
    exact (hybridResponseTime_anti hne (Set.empty_subset S) Set.Subset.rfl hv_s hv_m (loc j)).trans
      hle
  refine ⟨?_, ?_⟩
  · refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum
      (fun k hk ↦ empiricalShare_mono E (hle_zero k hk)) ⟨k₀, hk₀, ?_⟩) hpos_S
    rcases hmob_reach k₀ hk₀ with ⟨i, hi, hgt, hle_m⟩
    refine empiricalShare_lt_of_le_of_strict (hle_zero k₀ hk₀) ⟨i, hi, ?_, ?_⟩
    · rw [hybridResponseTime_empty_right v_m hS₀ hv_s (loc i)]; exact not_le.mpr hgt
    · exact (hybridResponseTime_le_mobileResponseTime S (hM k₀ hk₀) hv_s hv_m (loc i)).trans hle_m
  · refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum
      (fun k hk ↦ empiricalShare_mono E (hle_one k hk)) ⟨k₀, hk₀, ?_⟩) hpos_S
    rcases hstat_reach k₀ hk₀ with ⟨i, hi, hle_s, hgt_m⟩
    refine empiricalShare_lt_of_le_of_strict (hle_one k₀ hk₀) ⟨i, hi, ?_, ?_⟩
    · rw [hybridResponseTime_empty_left v_s (hM k₀ hk₀) hv_m (loc i)]; exact not_le.mpr hgt_m
    · exact (hybridResponseTime_le_stationaryResponseTime (M k₀) hS hv_s hv_m (loc i)).trans hle_s

end ResponseTime

/-! ### Concrete Planar Fixed-Budget Realization on `EuclideanSpace ℝ (Fin 2)` -/

/-- Planar point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

/-- Unfolding equation for `planarPoint`. -/
theorem planarPoint_def (x y : ℝ) :
    planarPoint x y = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y] := by rfl

private theorem dist_planarPoint_eq_of_sq {x₁ y₁ x₂ y₂ d : ℝ}
    (hd : 0 ≤ d) (hsq : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = d ^ 2) :
    dist (planarPoint x₁ y₁) (planarPoint x₂ y₂) = d := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have h0 : dist ((planarPoint x₁ y₁) 0) ((planarPoint x₂ y₂) 0) ^ 2 = (x₁ - x₂) ^ 2 := by
    rw [Real.dist_eq, sq_abs]; rfl
  have h1 : dist ((planarPoint x₁ y₁) 1) ((planarPoint x₂ y₂) 1) ^ 2 = (y₁ - y₂) ^ 2 := by
    rw [Real.dist_eq, sq_abs]; rfl
  rw [h0, h1, hsq, Real.sqrt_sq hd]

private theorem infDist_singleton_eq {X : Type*} [PseudoMetricSpace X] (x a : X) :
    Metric.infDist x ({a} : Set X) = dist x a := by
  refine le_antisymm (Metric.infDist_le_dist_of_mem rfl) ?_
  rw [Metric.le_infDist ⟨a, rfl⟩]
  intro y hy; rw [Set.mem_singleton_iff.mp hy]

private theorem infDist_pair_eq {X : Type*} [PseudoMetricSpace X] (x a b : X) :
    Metric.infDist x ({a, b} : Set X) = min (dist x a) (dist x b) := by
  refine le_antisymm (le_min (Metric.infDist_le_dist_of_mem (Set.mem_insert a {b}))
    (Metric.infDist_le_dist_of_mem (Set.mem_insert_of_mem a rfl))) ?_
  rw [Metric.le_infDist ⟨a, Set.mem_insert a {b}⟩]
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl | hyb
  · exact min_le_left _ _
  · rw [Set.mem_singleton_iff.mp hyb]; exact min_le_right _ _

/-- Two planar OHCA incident locations on `EuclideanSpace ℝ (Fin 2)`: a core arrest at `(0, 0)`
and a peripheral arrest at `(0, 8)`. -/
noncomputable def planarIncidentLoc (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  ![planarPoint 0 0, planarPoint 0 8] i

/-- Unfolding equation for `planarIncidentLoc`. -/
theorem planarIncidentLoc_def (i : Fin 2) :
    planarIncidentLoc i = ![planarPoint 0 0, planarPoint 0 8] i := by rfl

/-- Baseline stationary AED inventory `S₀ = {(0, 1), (3, 4)}` of cardinality `2` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarBaselineStationary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {planarPoint 0 1, planarPoint 3 4}

/-- Unfolding equation for `planarBaselineStationary`. -/
theorem planarBaselineStationary_def :
    planarBaselineStationary = {planarPoint 0 1, planarPoint 3 4} := by rfl

/-- Retained stationary AED set `S = {(0, 1)}` of cardinality `1` at hybrid ratio `1 / 2`. -/
noncomputable def planarHalfStationary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {planarPoint 0 1}

/-- Unfolding equation for `planarHalfStationary`. -/
theorem planarHalfStationary_def : planarHalfStationary = {planarPoint 0 1} := by rfl

/-- Two-sample mobile AED ensemble at hybrid ratio `1 / 2` (`(6, 8)` in sample `0` and `(-6, 8)`
in sample `1`). -/
noncomputable def planarHalfMobile (k : Fin 2) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {planarPoint (![6, -6] k) 8}

/-- Unfolding equation for `planarHalfMobile`. -/
theorem planarHalfMobile_def (k : Fin 2) :
    planarHalfMobile k = {planarPoint (![6, -6] k) 8} := by rfl

/-- Two-sample mobile AED ensemble at hybrid ratio `1` (`2` mobile AEDs per sample, adding a
second mobile unit at `(0, 10)` when the remaining stationary AED is reallocated). -/
noncomputable def planarFullMobile (k : Fin 2) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {planarPoint (![6, -6] k) 8, planarPoint 0 10}

/-- Unfolding equation for `planarFullMobile`. -/
theorem planarFullMobile_def (k : Fin 2) :
    planarFullMobile k = {planarPoint (![6, -6] k) 8, planarPoint 0 10} := by rfl

/-- The two baseline stationary AED locations `(0, 1)` and `(3, 4)` are distinct points in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem planarBaselineStationary_distinct : planarPoint 0 1 ≠ planarPoint 3 4 := by
  intro h
  have h0 : (planarPoint 0 1) 0 = (planarPoint 3 4) 0 := congrArg (fun p ↦ p 0) h
  norm_num [planarPoint] at h0

/-- In each mobility sample of `planarFullMobile`, the two mobile AED locations are distinct, and
the two samples themselves are distinct. -/
theorem planarFullMobile_distinct :
    (∀ k : Fin 2, planarPoint (![6, -6] k) 8 ≠ planarPoint 0 10) ∧
      planarHalfMobile 0 ≠ planarHalfMobile 1 := by
  refine ⟨fun k h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : (planarPoint (![6, -6] k) 0 + 0) = 0 := by
      have hc := congrArg (fun p ↦ p 0) h
      simpa [planarPoint] using hc
    fin_cases k <;> norm_num [planarPoint] at h0
  · have hmem : planarPoint 6 8 ∈ planarHalfMobile 0 := Set.mem_singleton _
    rw [h] at hmem
    have h0 := congrArg (fun p ↦ p 0) (Set.mem_singleton_iff.mp hmem)
    norm_num [planarPoint] at h0

private theorem sq_sampleX (k : Fin 2) : (0 - (![6, -6] k : ℝ)) ^ 2 = 36 := by
  fin_cases k <;> norm_num

private theorem planar_baseline_stationary_times :
    stationaryResponseTime planarBaselineStationary 1 (planarIncidentLoc 0) = 2 ∧
      stationaryResponseTime planarBaselineStationary 1 (planarIncidentLoc 1) = 10 := by
  have hd00 : dist (planarPoint 0 0) (planarPoint 0 1) = 1 :=
    dist_planarPoint_eq_of_sq (by norm_num) (by norm_num)
  have hd01 : dist (planarPoint 0 0) (planarPoint 3 4) = 5 :=
    dist_planarPoint_eq_of_sq (by norm_num) (by norm_num)
  have hd10 : dist (planarPoint 0 8) (planarPoint 0 1) = 7 :=
    dist_planarPoint_eq_of_sq (by norm_num) (by norm_num)
  have hd11 : dist (planarPoint 0 8) (planarPoint 3 4) = 5 :=
    dist_planarPoint_eq_of_sq (by norm_num) (by norm_num)
  constructor
  · change 2 * Metric.infDist (planarPoint 0 0) {planarPoint 0 1, planarPoint 3 4} / 1 = 2
    rw [infDist_pair_eq, hd00, hd01]; norm_num
  · change 2 * Metric.infDist (planarPoint 0 8) {planarPoint 0 1, planarPoint 3 4} / 1 = 10
    rw [infDist_pair_eq, hd10, hd11]; norm_num

private theorem planar_half_hybrid_times (k : Fin 2) :
    hybridResponseTime planarHalfStationary (planarHalfMobile k) 1 2
        (planarIncidentLoc 0) = 2 ∧
      hybridResponseTime planarHalfStationary (planarHalfMobile k) 1 2
        (planarIncidentLoc 1) = 3 := by
  have hS : planarHalfStationary.Nonempty := ⟨planarPoint 0 1, rfl⟩
  have hM : (planarHalfMobile k).Nonempty := ⟨planarPoint (![6, -6] k) 8, rfl⟩
  have hd_s0 : dist (planarPoint 0 0) (planarPoint 0 1) = 1 :=
    dist_planarPoint_eq_of_sq (by norm_num) (by norm_num)
  have hd_s1 : dist (planarPoint 0 8) (planarPoint 0 1) = 7 :=
    dist_planarPoint_eq_of_sq (by norm_num) (by norm_num)
  have hd_m0 : dist (planarPoint 0 0) (planarPoint (![6, -6] k) 8) = 10 :=
    dist_planarPoint_eq_of_sq (by norm_num) (by linarith [sq_sampleX k])
  have hd_m1 : dist (planarPoint 0 8) (planarPoint (![6, -6] k) 8) = 6 :=
    dist_planarPoint_eq_of_sq (by norm_num) (by linarith [sq_sampleX k])
  constructor
  · rw [hybridResponseTime_eq_min hS hM zero_lt_one zero_lt_two]
    change min (2 * Metric.infDist (planarPoint 0 0) {planarPoint 0 1} / 1)
      (Metric.infDist (planarPoint 0 0) {planarPoint (![6, -6] k) 8} / 2) = 2
    rw [infDist_singleton_eq, infDist_singleton_eq, hd_s0, hd_m0]; norm_num
  · rw [hybridResponseTime_eq_min hS hM zero_lt_one zero_lt_two]
    change min (2 * Metric.infDist (planarPoint 0 8) {planarPoint 0 1} / 1)
      (Metric.infDist (planarPoint 0 8) {planarPoint (![6, -6] k) 8} / 2) = 3
    rw [infDist_singleton_eq, infDist_singleton_eq, hd_s1, hd_m1]; norm_num

private theorem planar_full_mobile_times (k : Fin 2) :
    hybridResponseTime ∅ (planarFullMobile k) 1 2 (planarIncidentLoc 0) = 5 ∧
      hybridResponseTime ∅ (planarFullMobile k) 1 2 (planarIncidentLoc 1) = 1 := by
  have hM : (planarFullMobile k).Nonempty := ⟨planarPoint (![6, -6] k) 8, Set.mem_insert _ _⟩
  have hd_a0 : dist (planarPoint 0 0) (planarPoint 0 10) = 10 :=
    dist_planarPoint_eq_of_sq (by norm_num) (by norm_num)
  have hd_a1 : dist (planarPoint 0 8) (planarPoint 0 10) = 2 :=
    dist_planarPoint_eq_of_sq (by norm_num) (by norm_num)
  have hd_m0 : dist (planarPoint 0 0) (planarPoint (![6, -6] k) 8) = 10 :=
    dist_planarPoint_eq_of_sq (by norm_num) (by linarith [sq_sampleX k])
  have hd_m1 : dist (planarPoint 0 8) (planarPoint (![6, -6] k) 8) = 6 :=
    dist_planarPoint_eq_of_sq (by norm_num) (by linarith [sq_sampleX k])
  constructor
  · rw [hybridResponseTime_empty_left 1 hM zero_lt_two]
    change Metric.infDist (planarPoint 0 0) {planarPoint (![6, -6] k) 8, planarPoint 0 10} / 2 = 5
    rw [infDist_pair_eq, hd_m0, hd_a0]; norm_num
  · rw [hybridResponseTime_empty_left 1 hM zero_lt_two]
    change Metric.infDist (planarPoint 0 8) {planarPoint (![6, -6] k) 8, planarPoint 0 10} / 2 = 1
    rw [infDist_pair_eq, hd_m1, hd_a1]; norm_num

/-- Exact mean response-time improvements across hybrid ratios `0`, `1 / 2`, and `1` for the
planar fixed-budget (`N = 2`) system on `EuclideanSpace ℝ (Fin 2)`: mean improvement rises from `0`
at `ρ = 0` to `7 / 2` at `ρ = 1 / 2`, then declines to `3` at `ρ = 1`. -/
theorem planar_meanImprovement_values :
    meanImprovement Finset.univ Finset.univ planarIncidentLoc
        planarBaselineStationary planarBaselineStationary (fun _ : Fin 2 ↦ ∅) 1 2 = 0 ∧
      meanImprovement Finset.univ Finset.univ planarIncidentLoc
        planarBaselineStationary planarHalfStationary planarHalfMobile 1 2 = 7 / 2 ∧
      meanImprovement Finset.univ Finset.univ planarIncidentLoc
        planarBaselineStationary ∅ planarFullMobile 1 2 = 3 := by
  have hS₀ : planarBaselineStationary.Nonempty := ⟨planarPoint 0 1, Set.mem_insert _ _⟩
  have hbase := planar_baseline_stationary_times
  refine ⟨meanImprovement_self_empty Finset.univ Finset.univ planarIncidentLoc 2 hS₀ zero_lt_one,
    ?_, ?_⟩
  · rw [meanImprovement_def, Fin.sum_univ_two]
    have h0 := planar_half_hybrid_times 0
    have h1 := planar_half_hybrid_times 1
    simp only [sampleMeanImprovement_def, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin,
      eventImprovement_def, hbase.1, hbase.2, h0.1, h0.2, h1.1, h1.2]
    norm_num
  · rw [meanImprovement_def, Fin.sum_univ_two]
    have h0 := planar_full_mobile_times 0
    have h1 := planar_full_mobile_times 1
    simp only [sampleMeanImprovement_def, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin,
      eventImprovement_def, hbase.1, hbase.2, h0.1, h0.2, h1.1, h1.2]
    norm_num

private theorem fin2_filter_card {p : Fin 2 → Prop} (hp0 : p 0 ↔ False) (hp1 : p 1 ↔ True) :
    (@Finset.filter (Fin 2) p (fun i ↦ Classical.propDecidable (p i)) Finset.univ).card = 1 := by
  classical
  rw [filter_propDecidable_eq]
  have heq : Finset.univ.filter p = {1} := by ext i; fin_cases i <;> simp [hp0, hp1]
  rw [heq, Finset.card_singleton]

private theorem fin2_filter_card_left {p : Fin 2 → Prop} (hp0 : p 0 ↔ True) (hp1 : p 1 ↔ False) :
    (@Finset.filter (Fin 2) p (fun i ↦ Classical.propDecidable (p i)) Finset.univ).card = 1 := by
  classical
  rw [filter_propDecidable_eq]
  have heq : Finset.univ.filter p = {0} := by ext i; fin_cases i <;> simp [hp0, hp1]
  rw [heq, Finset.card_singleton]

private theorem fin2_filter_card_both {p : Fin 2 → Prop} (hp0 : p 0 ↔ True) (hp1 : p 1 ↔ True) :
    (@Finset.filter (Fin 2) p (fun i ↦ Classical.propDecidable (p i)) Finset.univ).card = 2 := by
  classical
  rw [filter_propDecidable_eq]
  have heq : Finset.univ.filter p = Finset.univ := by ext i; fin_cases i <;> simp [hp0, hp1]
  rw [heq, Finset.card_univ, Fintype.card_fin]

/-- Concrete planar realization on `EuclideanSpace ℝ (Fin 2)` with fixed total budget `N = 2`
(`(2, 0)` at `ρ = 0`, `(1, 1)` at `ρ = 1 / 2`, `(0, 2)` at `ρ = 1`) and speeds `0 < 1 < 2`:
1. All nonemptiness, inclusion, and capacity-conservation properties hold simultaneously;
2. Mean improvement achieves a strict interior maximum at `ρ = 1 / 2`, strictly exceeding both
   `ρ = 0` and `ρ = 1` (non-monotonicity in the hybrid ratio);
3. At `ρ = 1 / 2`, `worsenedShare = 0` and `0 < improvedShare`, whereas at full mobilization
   `ρ = 1`, `0 < worsenedShare`;
4. At response threshold `τ = 3`, `policyReliability` at `ρ = 1 / 2` equals `1`, strictly
   exceeding both `ρ = 0` (`1 / 2`) and `ρ = 1` (`1 / 2`). -/
theorem planar_hybrid_interior_optimum :
    (stationaryCapacity 2 0 = 2 ∧ mobileCapacity 2 0 = 0 ∧
      stationaryCapacity 2 (1 / 2) = 1 ∧ mobileCapacity 2 (1 / 2) = 1 ∧
      stationaryCapacity 2 1 = 0 ∧ mobileCapacity 2 1 = 2) ∧
    (planarHalfStationary ⊆ planarBaselineStationary ∧
      planarHalfStationary.Nonempty ∧
      ∀ k : Fin 2, (planarHalfMobile k).Nonempty ∧
        planarHalfMobile k ⊆ planarFullMobile k) ∧
    (0 = meanImprovement Finset.univ Finset.univ planarIncidentLoc
          planarBaselineStationary planarBaselineStationary (fun _ : Fin 2 ↦ ∅) 1 2 ∧
      meanImprovement Finset.univ Finset.univ planarIncidentLoc
          planarBaselineStationary planarBaselineStationary (fun _ : Fin 2 ↦ ∅) 1 2 <
        meanImprovement Finset.univ Finset.univ planarIncidentLoc
          planarBaselineStationary planarHalfStationary planarHalfMobile 1 2 ∧
      meanImprovement Finset.univ Finset.univ planarIncidentLoc
          planarBaselineStationary ∅ planarFullMobile 1 2 <
        meanImprovement Finset.univ Finset.univ planarIncidentLoc
          planarBaselineStationary planarHalfStationary planarHalfMobile 1 2) ∧
    (worsenedShare Finset.univ Finset.univ planarIncidentLoc
        planarBaselineStationary planarHalfStationary planarHalfMobile 1 2 = 0 ∧
      0 < improvedShare Finset.univ Finset.univ planarIncidentLoc
        planarBaselineStationary planarHalfStationary planarHalfMobile 1 2 ∧
      0 < worsenedShare Finset.univ Finset.univ planarIncidentLoc
        planarBaselineStationary ∅ planarFullMobile 1 2) ∧
    (policyReliability Finset.univ Finset.univ planarIncidentLoc
        planarBaselineStationary (fun _ : Fin 2 ↦ ∅) 1 2 3 <
      policyReliability Finset.univ Finset.univ planarIncidentLoc
        planarHalfStationary planarHalfMobile 1 2 3 ∧
      policyReliability Finset.univ Finset.univ planarIncidentLoc
        ∅ planarFullMobile 1 2 3 <
      policyReliability Finset.univ Finset.univ planarIncidentLoc
        planarHalfStationary planarHalfMobile 1 2 3) := by
  have hbase := planar_baseline_stationary_times
  have hmeans := planar_meanImprovement_values
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [stationaryCapacity, mobileCapacity]
  · refine ⟨Set.singleton_subset_iff.mpr (Set.mem_insert _ _), ⟨planarPoint 0 1, rfl⟩,
      fun k ↦ ⟨⟨planarPoint (![6, -6] k) 8, rfl⟩,
        Set.singleton_subset_iff.mpr (Set.mem_insert _ _)⟩⟩
  · rw [hmeans.1, hmeans.2.1, hmeans.2.2]; norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [worsenedShare_def, Fin.sum_univ_two]
      have hnonneg : ∀ k : Fin 2, sampleWorsenedShare Finset.univ planarIncidentLoc
          planarBaselineStationary planarHalfStationary (planarHalfMobile k) 1 2 = 0 := by
        intro k
        refine empiricalShare_eq_zero_of_forall_not Finset.univ fun i _ ↦ ?_
        have hk := planar_half_hybrid_times k
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
        · rw [eventImprovement_def, hbase.1, hk.1]; norm_num
        · rw [eventImprovement_def, hbase.2, hk.2]; norm_num
      rw [hnonneg 0, hnonneg 1]; norm_num
    · rw [improvedShare_def, Fin.sum_univ_two]
      have hpos0 : 0 < sampleImprovedShare Finset.univ planarIncidentLoc
          planarBaselineStationary planarHalfStationary (planarHalfMobile 0) 1 2 := by
        refine empiricalShare_pos_of_exists ⟨1, Finset.mem_univ 1, ?_⟩
        rw [eventImprovement_def, hbase.2, (planar_half_hybrid_times 0).2]; norm_num
      have hnn1 : 0 ≤ sampleImprovedShare Finset.univ planarIncidentLoc
          planarBaselineStationary planarHalfStationary (planarHalfMobile 1) 1 2 :=
        empiricalShare_nonneg Finset.univ _
      simp only [Finset.card_univ, Fintype.card_fin]; linarith
    · rw [worsenedShare_def, Fin.sum_univ_two]
      have hpos0 : 0 < sampleWorsenedShare Finset.univ planarIncidentLoc
          planarBaselineStationary ∅ (planarFullMobile 0) 1 2 := by
        refine empiricalShare_pos_of_exists ⟨0, Finset.mem_univ 0, ?_⟩
        rw [eventImprovement_def, hbase.1, (planar_full_mobile_times 0).1]; norm_num
      have hnn1 : 0 ≤ sampleWorsenedShare Finset.univ planarIncidentLoc
          planarBaselineStationary ∅ (planarFullMobile 1) 1 2 :=
        empiricalShare_nonneg Finset.univ _
      simp only [Finset.card_univ, Fintype.card_fin]; linarith
  · have hS₀ : planarBaselineStationary.Nonempty := ⟨planarPoint 0 1, Set.mem_insert _ _⟩
    have hrel_zero : policyReliability Finset.univ Finset.univ planarIncidentLoc
        planarBaselineStationary (fun _ : Fin 2 ↦ ∅) 1 2 3 = 1 / 2 := by
      rw [policyReliability_def, Fin.sum_univ_two]
      have hcard : sampleReliability Finset.univ planarIncidentLoc
          planarBaselineStationary ∅ 1 2 3 = 1 / 2 := by
        rw [sampleReliability_def, fin2_filter_card_left, Finset.card_univ, Fintype.card_fin]
        · norm_num
        · rw [hybridResponseTime_empty_right 2 hS₀ zero_lt_one, hbase.1]; norm_num
        · rw [hybridResponseTime_empty_right 2 hS₀ zero_lt_one, hbase.2]; norm_num
      rw [hcard, Finset.card_univ, Fintype.card_fin]; norm_num
    have hrel_half : policyReliability Finset.univ Finset.univ planarIncidentLoc
        planarHalfStationary planarHalfMobile 1 2 3 = 1 := by
      rw [policyReliability_def, Fin.sum_univ_two]
      have hcard : ∀ k : Fin 2, sampleReliability Finset.univ planarIncidentLoc
          planarHalfStationary (planarHalfMobile k) 1 2 3 = 1 := by
        intro k
        have hk := planar_half_hybrid_times k
        rw [sampleReliability_def, fin2_filter_card_both, Finset.card_univ, Fintype.card_fin]
        · norm_num
        · rw [hk.1]; norm_num
        · rw [hk.2]; norm_num
      rw [hcard 0, hcard 1, Finset.card_univ, Fintype.card_fin]; norm_num
    have hrel_full : policyReliability Finset.univ Finset.univ planarIncidentLoc
        ∅ planarFullMobile 1 2 3 = 1 / 2 := by
      rw [policyReliability_def, Fin.sum_univ_two]
      have hcard : ∀ k : Fin 2, sampleReliability Finset.univ planarIncidentLoc
          ∅ (planarFullMobile k) 1 2 3 = 1 / 2 := by
        intro k
        have hk := planar_full_mobile_times k
        rw [sampleReliability_def, fin2_filter_card, Finset.card_univ, Fintype.card_fin]
        · norm_num
        · rw [hk.1]; norm_num
        · rw [hk.2]; norm_num
      rw [hcard 0, hcard 1, Finset.card_univ, Fintype.card_fin]; norm_num
    rw [hrel_zero, hrel_half, hrel_full]; norm_num

end Papers.arxiv_2608_23810
