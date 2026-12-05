module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, "Thread Scaling of
   Hexaly on the TDVRPTW across Two Model Encodings. An Experimental Report: Binding Choice,
   Slice-Count Choice, and Two Thread Ladders", arXiv:2608.10079 (v3),
   https://arxiv.org/abs/2608.10079. Original paper copyright (c) 2026 Florian Rascoussier,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2608_10079.RoutingModel
public import Papers.arxiv_2608_10079.ScoringMetrics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-Sliced TDVRPTW Encoding, Midpoint Discretization, Non-FIFO Inversion, and Slice Feasibility

This module formalizes under standard Lean axioms the Tier-2 time-sliced TDVRPTW encoding of
`arXiv:2608.10079v3`, its horizon discretization and memory-scaling laws, ties-to-even integer
departure rounding with clamped slice assignment and supported-horizon move rejection, Lipschitz
travel-time discretization bounds, boundary-crossing errors and adjacent-slice FIFO inversion on a
continuous two-zone speed-law integral model, and the feasibility separation between coarse
discretizations (`ψ = 5`) and the retained fine discretization (`ψ = 96`) under the authoritative
MAMUT reference checker.

## Main declarations

* `Papers.«arxiv-2608.10079».sliceWidth`, `Papers.«arxiv-2608.10079».sliceMidpoint`,
  `Papers.«arxiv-2608.10079».slicedTravelEntry`: equal-period slice geometry on `[h₀, h₁]` and
  midpoint travel-time table entries `α(μ_k) - μ_k`.
* `Papers.«arxiv-2608.10079».SlicedTableIndex`,
  `Papers.«arxiv-2608.10079».card_slicedTableIndex`: discretized table index carrier
  `Option (Fin n) × Option (Fin n) × Fin ψ` of cardinality `(n + 1) ^ 2 * ψ`, with linear scaling
  in `ψ`, quadratic growth in `n + 1`, and benchmark entry counts at `ψ = 96`.
* `Papers.«arxiv-2608.10079».clampedSliceInt`, `Papers.«arxiv-2608.10079».assignedSliceFin`,
  `Papers.«arxiv-2608.10079».InSupportedHorizon`, `Papers.«arxiv-2608.10079».slicedArcArrival?`,
  `Papers.«arxiv-2608.10079».evalSlicedRoute?`, `Papers.«arxiv-2608.10079».IsTier2AcceptedMove`,
  `Papers.«arxiv-2608.10079».tier2LexObjective?`: ties-to-even rounded slice lookup, internal and
  endpoint boundary rules, supported integer-time horizon guard, and Tier-2 route/schedule
  evaluation.
* `Papers.«arxiv-2608.10079».abs_slicedArrival_sub_arrival_le_of_int`,
  `Papers.«arxiv-2608.10079».twoZone_sliced_boundary_and_fifo_inversion`: `O(1 / ψ)` Lipschitz
  frozen-slice error bound and concrete two-zone speed-integral witness exhibiting both
  boundary-crossing error and strict FIFO order inversion across adjacent slices.
* `Papers.«arxiv-2608.10079».coarse_vs_fine_slice_checker_feasibility`,
  `Papers.«arxiv-2608.10079».isCheckerFeasibleSchedule_of_sliced_slack`,
  `Papers.«arxiv-2608.10079».exists_slice_threshold_isCheckerFeasibleSchedule_of_slack`:
  coarse-slice (`ψ = 5`) checker washout (`ϱ = 1`) versus fine-slice (`ψ = 96`) checker feasibility
  recovery (`ϱ < 1`), together with general and asymptotic `C / ψ` Lipschitz soundness theorems.

## Source correspondence

* `\label{sec:model}` (lines 206–214): Tier-2 time-sliced encoding, midpoint table
  `α_{ij}(μ_k) - μ_k`, ties-to-even integer rounding, clamped slice formula
  `min{ψ - 1, max{0, ⌊(t_dep - h₀) / w⌋}}`, internal and `h₁` boundary behavior, supported
  integer-time horizon guard, boundary-crossing error, and non-FIFO arrival inversion.
* `\label{sec:slices}`, `\label{sec:slices-feasibility}`, `\label{tab:slices-gprime}`,
  `\label{tab:slices-pooled}` (lines 394–449): coarse-discretization checker infeasibility and
  washout `ϱ = 1` versus fine-discretization (`ψ = 96`) checker feasibility.
* `\label{sec:slices-cost}`, `\label{tab:slices-rss}` (lines 450–475): table size
  `|V| × |V| × ψ = (n + 1)² ψ` scaling linearly in `ψ` and quadratically in `|V|`.
-/

@[expose] public section

namespace Papers.arxiv_2608_10079

/-! ### 1. Horizon Slice Geometry, Midpoint Table, and Table Entry Scaling -/

/-- Width `w = (h₁ - h₀) / ψ` of each equal period when `[h₀, h₁]` is divided into `ψ` slices. -/
noncomputable def sliceWidth (h₀ h₁ : ℝ) (ψ : ℕ) : ℝ := (h₁ - h₀) / (ψ : ℝ)
/-- Unfolding equation for `sliceWidth`. -/
theorem sliceWidth_def (h₀ h₁ : ℝ) (ψ : ℕ) : sliceWidth h₀ h₁ ψ = (h₁ - h₀) / (ψ : ℝ) := rfl
/-- Pointwise evaluation of `sliceWidth`. -/
@[simp, grind =]
theorem sliceWidth_apply (h₀ h₁ : ℝ) (ψ : ℕ) : sliceWidth h₀ h₁ ψ = (h₁ - h₀) / (ψ : ℝ) := rfl

/-- When `h₀ < h₁` and `0 < ψ`, `sliceWidth h₀ h₁ ψ` is strictly positive. -/
theorem sliceWidth_pos {h₀ h₁ : ℝ} {ψ : ℕ} (hh : h₀ < h₁) (hψ : 0 < ψ) :
    0 < sliceWidth h₀ h₁ ψ :=
  div_pos (sub_pos.mpr hh) (Nat.cast_pos.mpr hψ)

/-- When `0 < ψ`, `ψ` slices of width `sliceWidth h₀ h₁ ψ` partition the length `h₁ - h₀`. -/
theorem mul_sliceWidth_eq_sub (h₀ h₁ : ℝ) {ψ : ℕ} (hψ : 0 < ψ) :
    (ψ : ℝ) * sliceWidth h₀ h₁ ψ = h₁ - h₀ := by
  rw [sliceWidth_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hψ.ne')]

/-- Midpoint `μ_k = h₀ + (k + 1 / 2) * w` of slice `k`. -/
noncomputable def sliceMidpoint (h₀ h₁ : ℝ) (ψ : ℕ) (k : ℕ) : ℝ :=
  h₀ + ((k : ℝ) + 1 / 2) * sliceWidth h₀ h₁ ψ
/-- Unfolding equation for `sliceMidpoint`. -/
theorem sliceMidpoint_def (h₀ h₁ : ℝ) (ψ : ℕ) (k : ℕ) :
    sliceMidpoint h₀ h₁ ψ k = h₀ + ((k : ℝ) + 1 / 2) * sliceWidth h₀ h₁ ψ := rfl
/-- Pointwise evaluation of `sliceMidpoint`. -/
@[simp, grind =]
theorem sliceMidpoint_apply (h₀ h₁ : ℝ) (ψ : ℕ) (k : ℕ) :
    sliceMidpoint h₀ h₁ ψ k = h₀ + ((k : ℝ) + 1 / 2) * sliceWidth h₀ h₁ ψ := rfl

/-- Every slice midpoint `μ_k` lies strictly inside the open `k`-th period
`(h₀ + k * w, h₀ + (k + 1) * w)`. -/
theorem sliceMidpoint_mem_slice_Ioo {h₀ h₁ : ℝ} {ψ : ℕ} (hh : h₀ < h₁) (hψ : 0 < ψ) (k : ℕ) :
    sliceMidpoint h₀ h₁ ψ k ∈
      Set.Ioo (h₀ + (k : ℝ) * sliceWidth h₀ h₁ ψ)
        (h₀ + ((k : ℝ) + 1) * sliceWidth h₀ h₁ ψ) := by
  have hw := sliceWidth_pos hh hψ
  rw [Set.mem_Ioo, sliceMidpoint_def]; constructor <;> nlinarith

/-- For every valid slice index `k < ψ`, `sliceMidpoint h₀ h₁ ψ k` lies strictly inside `(h₀, h₁)`.
-/
theorem sliceMidpoint_mem_horizon_Ioo {h₀ h₁ : ℝ} {ψ k : ℕ} (hh : h₀ < h₁) (hk : k < ψ) :
    sliceMidpoint h₀ h₁ ψ k ∈ Set.Ioo h₀ h₁ := by
  have hψ : 0 < ψ := Nat.zero_lt_of_lt hk
  have hw := sliceWidth_pos hh hψ
  have hmem := sliceMidpoint_mem_slice_Ioo hh hψ k
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk1_le : (k : ℝ) + 1 ≤ (ψ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  have htop : h₀ + ((k : ℝ) + 1) * sliceWidth h₀ h₁ ψ ≤ h₁ := by
    calc
      h₀ + ((k : ℝ) + 1) * sliceWidth h₀ h₁ ψ
        ≤ h₀ + (ψ : ℝ) * sliceWidth h₀ h₁ ψ := by nlinarith
      _ = h₁ := by rw [mul_sliceWidth_eq_sub h₀ h₁ hψ]; ring
  exact ⟨lt_of_le_of_lt (by nlinarith) hmem.1, lt_of_lt_of_le hmem.2 htop⟩

/-- For `h₀ < h₁` and `0 < ψ`, `sliceMidpoint h₀ h₁ ψ` is strictly increasing in the slice index.
-/
theorem strictMono_sliceMidpoint {h₀ h₁ : ℝ} {ψ : ℕ} (hh : h₀ < h₁) (hψ : 0 < ψ) :
    StrictMono (sliceMidpoint h₀ h₁ ψ) := by
  intro i j hij
  have hw := sliceWidth_pos hh hψ
  have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  rw [sliceMidpoint_def, sliceMidpoint_def]; nlinarith

/-- Constant travel-time table entry `α_{u,v}(μ_k) - μ_k` stored for arc `(u, v)` and slice `k`. -/
noncomputable def slicedTravelEntry {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ)
    (u v : Option (Fin n)) (k : Fin ψ) : ℝ :=
  travelTimeOfArrival (inst.arrival u v) (sliceMidpoint inst.horizonStart inst.horizonEnd ψ k.val)
/-- Unfolding equation for `slicedTravelEntry`. -/
theorem slicedTravelEntry_def {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ)
    (u v : Option (Fin n)) (k : Fin ψ) :
    slicedTravelEntry inst ψ u v k =
      inst.arrival u v (sliceMidpoint inst.horizonStart inst.horizonEnd ψ k.val) -
        sliceMidpoint inst.horizonStart inst.horizonEnd ψ k.val := rfl
/-- Pointwise evaluation of `slicedTravelEntry`. -/
@[simp, grind =]
theorem slicedTravelEntry_apply {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ)
    (u v : Option (Fin n)) (k : Fin ψ) :
    slicedTravelEntry inst ψ u v k =
      inst.arrival u v (sliceMidpoint inst.horizonStart inst.horizonEnd ψ k.val) -
        sliceMidpoint inst.horizonStart inst.horizonEnd ψ k.val := rfl

/-- Under `IsWellFormedTDVRPTW`, every discretized travel-time table entry is nonnegative. -/
theorem slicedTravelEntry_nonneg {n : ℕ} {inst : TDVRPTWInstance n} (hwf : IsWellFormedTDVRPTW inst)
    (ψ : ℕ) (u v : Option (Fin n)) (k : Fin ψ) :
    0 ≤ slicedTravelEntry inst ψ u v k := by
  rw [slicedTravelEntry_def]
  linarith [hwf.2.2.2.2.2 u v (sliceMidpoint inst.horizonStart inst.horizonEnd ψ k.val)]

/-- Index carrier `|V| × |V| × ψ` of the constant discretized travel-time table. -/
abbrev SlicedTableIndex (n ψ : ℕ) : Type := Option (Fin n) × Option (Fin n) × Fin ψ

/-- Exact entry count `(n + 1) ^ 2 * ψ` of the discretized travel-time table. -/
@[grind =]
theorem card_slicedTableIndex (n ψ : ℕ) :
    Fintype.card (SlicedTableIndex n ψ) = (n + 1) ^ 2 * ψ := by
  simp only [SlicedTableIndex, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]; ring

/-- Linear memory scaling in the slice count `ψ` at any fixed customer count `n`. -/
theorem card_slicedTableIndex_linear_scale (n c ψ : ℕ) :
    Fintype.card (SlicedTableIndex n (c * ψ)) = c * Fintype.card (SlicedTableIndex n ψ) := by
  rw [card_slicedTableIndex, card_slicedTableIndex]; ring

/-- Real-cast quadratic-in-vertices and linear-in-slices growth law for the table size. -/
theorem card_slicedTableIndex_cast_real (n ψ : ℕ) :
    (Fintype.card (SlicedTableIndex n ψ) : ℝ) = ((n : ℝ) + 1) ^ 2 * (ψ : ℝ) := by
  rw [card_slicedTableIndex]; push_cast; ring

/-- Discretized table entry count at `(n = 50, ψ = 96)` (`R109` / `Rifki-27` scale: `249,696`). -/
theorem card_slicedTableIndex_50_96 : Fintype.card (SlicedTableIndex 50 96) = 249696 := by
  rw [card_slicedTableIndex]; norm_num

/-- Discretized table entry count at `(n = 100, ψ = 96)` (`RC103` / `RC207` / `SF` scale:
`979,296`). -/
theorem card_slicedTableIndex_100_96 : Fintype.card (SlicedTableIndex 100 96) = 979296 := by
  rw [card_slicedTableIndex]; norm_num

/-- Discretized table entry count at `(n = 1000, ψ = 96)` (`Lera-RC1` / `Tokyo` scale:
`96,192,096`). -/
theorem card_slicedTableIndex_1000_96 : Fintype.card (SlicedTableIndex 1000 96) = 96192096 := by
  rw [card_slicedTableIndex]; norm_num

/-! ### 2. Ties-to-Even Rounding, Clamped Slice Assignment, and Supported-Horizon Propagation -/

/-- Exact half-integer `1 / 2` rounds to the even integer `0` under ties-to-even rounding. -/
@[grind =]
theorem roundEven_half : FloatingPoint.roundEven (1 / 2 : ℝ) = 0 := by
  apply FloatingPoint.roundEven_eq_of_even_of_abs_sub_le_half ⟨0, rfl⟩; norm_num

/-- Exact half-integer `3 / 2` rounds to the even integer `2` under ties-to-even rounding. -/
@[simp, grind =]
theorem roundEven_three_halves : FloatingPoint.roundEven (3 / 2 : ℝ) = 2 := by
  apply FloatingPoint.roundEven_eq_of_even_of_abs_sub_le_half ⟨1, rfl⟩; norm_num

/-- Odd half-integer `(2 * k + 1) + 1 / 2` rounds up to the even integer `2 * k + 2`. -/
theorem roundEven_odd_add_half (k : ℤ) :
    FloatingPoint.roundEven (((2 * k + 1 : ℤ) : ℝ) + 1 / 2) = 2 * k + 2 := by
  apply FloatingPoint.roundEven_eq_of_even_of_abs_sub_le_half ⟨k + 1, by ring⟩
  have hdiff : (((2 * k + 1 : ℤ) : ℝ) + 1 / 2) - ((2 * k + 2 : ℤ) : ℝ) = -(1 / 2 : ℝ) := by
    push_cast; ring
  rw [hdiff]; norm_num

/-- Ties-to-even rounding error bound `|(roundEven t : ℝ) - t| ≤ 1 / 2` in the paper namespace. -/
private theorem abs_roundEven_sub_le (t : ℝ) : |(FloatingPoint.roundEven t : ℝ) - t| ≤ 1 / 2 :=
  FloatingPoint.abs_roundEven_sub_le_half t

/-- Integer departures are fixed points of `FloatingPoint.roundEven`. -/
private theorem roundEven_eq_self_of_int (m : ℤ) : FloatingPoint.roundEven (m : ℝ) = m :=
  FloatingPoint.roundEven_intCast m

/-- Clamped integer slice formula `min (ψ - 1) (max 0 ⌊(tRounded - h₀) / w⌋)`. -/
noncomputable def clampedSliceInt (h₀ h₁ : ℝ) (ψ : ℕ) (tRounded : ℝ) : ℤ :=
  min ((ψ : ℤ) - 1) (max 0 ⌊(tRounded - h₀) / sliceWidth h₀ h₁ ψ⌋)
/-- Unfolding equation for `clampedSliceInt`. -/
theorem clampedSliceInt_def (h₀ h₁ : ℝ) (ψ : ℕ) (tRounded : ℝ) :
    clampedSliceInt h₀ h₁ ψ tRounded =
      min ((ψ : ℤ) - 1) (max 0 ⌊(tRounded - h₀) / sliceWidth h₀ h₁ ψ⌋) := rfl

/-- When `0 < ψ`, `clampedSliceInt h₀ h₁ ψ tRounded` is nonnegative. -/
theorem clampedSliceInt_nonneg (h₀ h₁ : ℝ) {ψ : ℕ} (hψ : 0 < ψ) (tRounded : ℝ) :
    0 ≤ clampedSliceInt h₀ h₁ ψ tRounded :=
  le_min (by omega) (le_max_left 0 _)

/-- `clampedSliceInt h₀ h₁ ψ tRounded` is always strictly less than `ψ`. -/
theorem clampedSliceInt_lt (h₀ h₁ : ℝ) (ψ : ℕ) (tRounded : ℝ) :
    clampedSliceInt h₀ h₁ ψ tRounded < (ψ : ℤ) :=
  lt_of_le_of_lt (min_le_left _ _) (by omega)

/-- When `0 < ψ`, the natural absolute value of `clampedSliceInt` is strictly less than `ψ`. -/
theorem natAbs_clampedSliceInt_lt (h₀ h₁ : ℝ) {ψ : ℕ} (hψ : 0 < ψ) (tRounded : ℝ) :
    (clampedSliceInt h₀ h₁ ψ tRounded).natAbs < ψ := by
  have hnn := clampedSliceInt_nonneg h₀ h₁ hψ tRounded
  have hlt := clampedSliceInt_lt h₀ h₁ ψ tRounded
  omega

/-- Slice index in `Fin ψ` assigned to a real departure `tDep` after ties-to-even integer rounding
and `[0, ψ - 1]` clamping. -/
noncomputable def assignedSliceFin (h₀ h₁ : ℝ) (ψ : ℕ) (hψ : 0 < ψ) (tDep : ℝ) : Fin ψ :=
  ⟨(clampedSliceInt h₀ h₁ ψ (FloatingPoint.roundEven tDep : ℝ)).natAbs,
    natAbs_clampedSliceInt_lt h₀ h₁ hψ _⟩
/-- Unfolding equation for `assignedSliceFin`. -/
theorem assignedSliceFin_def (h₀ h₁ : ℝ) (ψ : ℕ) (hψ : 0 < ψ) (tDep : ℝ) :
    assignedSliceFin h₀ h₁ ψ hψ tDep =
      ⟨(clampedSliceInt h₀ h₁ ψ (FloatingPoint.roundEven tDep : ℝ)).natAbs,
        natAbs_clampedSliceInt_lt h₀ h₁ hψ _⟩ := rfl

/-- Integer cast of `(assignedSliceFin h₀ h₁ ψ hψ tDep).val` equals `clampedSliceInt` at the
rounded departure. -/
@[simp, grind =]
theorem coe_assignedSliceFin_val (h₀ h₁ : ℝ) {ψ : ℕ} (hψ : 0 < ψ) (tDep : ℝ) :
    (((assignedSliceFin h₀ h₁ ψ hψ tDep).val : ℕ) : ℤ) =
      clampedSliceInt h₀ h₁ ψ (FloatingPoint.roundEven tDep : ℝ) :=
  Int.natAbs_of_nonneg (clampedSliceInt_nonneg h₀ h₁ hψ _)

/-- On any half-open slice `[h₀ + k * w, h₀ + (k + 1) * w)` with `k < ψ`, `clampedSliceInt`
evaluates to `k`. -/
theorem clampedSliceInt_eq_of_mem_Ico {h₀ h₁ tRounded : ℝ} {ψ k : ℕ} (hh : h₀ < h₁) (hk : k < ψ)
    (ht : tRounded ∈ Set.Ico (h₀ + (k : ℝ) * sliceWidth h₀ h₁ ψ)
      (h₀ + ((k : ℝ) + 1) * sliceWidth h₀ h₁ ψ)) :
    clampedSliceInt h₀ h₁ ψ tRounded = (k : ℤ) := by
  have hψ : 0 < ψ := Nat.zero_lt_of_lt hk
  have hw := sliceWidth_pos hh hψ
  have hfl : ⌊(tRounded - h₀) / sliceWidth h₀ h₁ ψ⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    exact ⟨(le_div_iff₀ hw).mpr (by linarith [ht.1]), (div_lt_iff₀ hw).mpr (by linarith [ht.2])⟩
  rw [clampedSliceInt_def, hfl, max_eq_right (Nat.cast_nonneg k), min_eq_right (by omega)]

/-- Exact internal boundary rule: for `h₀ < h₁` and `k < ψ`, the internal boundary `h₀ + k * w`
maps to slice `k` (entering the slice following `k - 1` whenever `0 < k`). -/
theorem clampedSliceInt_internal_boundary {h₀ h₁ : ℝ} {ψ k : ℕ} (hh : h₀ < h₁) (hk : k < ψ) :
    clampedSliceInt h₀ h₁ ψ (h₀ + (k : ℝ) * sliceWidth h₀ h₁ ψ) = (k : ℤ) := by
  have hw := sliceWidth_pos hh (Nat.zero_lt_of_lt hk)
  exact clampedSliceInt_eq_of_mem_Ico hh hk ⟨le_rfl, by linarith⟩

/-- At an integer internal boundary `m = h₀ + k * w` (`0 < k < ψ`), `assignedSliceFin` selects
slice `⟨k, hk⟩`, strictly advancing past the preceding slice `⟨k - 1, _⟩`. -/
theorem assignedSliceFin_internal_boundary_int {h₀ h₁ : ℝ} {ψ k : ℕ} (hh : h₀ < h₁)
    (hk0 : 0 < k) (hk : k < ψ) {m : ℤ} (hm : (m : ℝ) = h₀ + (k : ℝ) * sliceWidth h₀ h₁ ψ) :
    assignedSliceFin h₀ h₁ ψ (Nat.zero_lt_of_lt hk) (m : ℝ) = ⟨k, hk⟩ ∧
      (⟨k - 1, lt_trans (Nat.sub_lt hk0 zero_lt_one) hk⟩ : Fin ψ) <
        assignedSliceFin h₀ h₁ ψ (Nat.zero_lt_of_lt hk) (m : ℝ) := by
  have hψ : 0 < ψ := Nat.zero_lt_of_lt hk
  have heq : assignedSliceFin h₀ h₁ ψ hψ (m : ℝ) = ⟨k, hk⟩ := by
    apply Fin.ext; dsimp only
    have hval := coe_assignedSliceFin_val h₀ h₁ hψ (m : ℝ)
    have hrhs : clampedSliceInt h₀ h₁ ψ (FloatingPoint.roundEven (m : ℝ) : ℝ) = (k : ℤ) := by
      rw [FloatingPoint.roundEven_intCast, hm, clampedSliceInt_internal_boundary hh hk]
    rw [hrhs] at hval; exact_mod_cast hval
  exact ⟨heq, heq ▸ Fin.mk_lt_mk.mpr (Nat.sub_lt hk0 zero_lt_one)⟩

/-- Right-endpoint rule: although `⌊(h₁ - h₀) / w⌋ = ψ`, clamping sends the horizon endpoint `h₁`
into the final slice `ψ - 1`. -/
theorem clampedSliceInt_horizonEnd {h₀ h₁ : ℝ} {ψ : ℕ} (hh : h₀ < h₁) (hψ : 0 < ψ) :
    ⌊(h₁ - h₀) / sliceWidth h₀ h₁ ψ⌋ = (ψ : ℤ) ∧
      clampedSliceInt h₀ h₁ ψ h₁ = (ψ : ℤ) - 1 := by
  have hquot : (h₁ - h₀) / sliceWidth h₀ h₁ ψ = (ψ : ℝ) := by
    rw [sliceWidth_def, div_div_cancel₀ (sub_ne_zero.mpr hh.ne')]
  have hfl : ⌊(h₁ - h₀) / sliceWidth h₀ h₁ ψ⌋ = (ψ : ℤ) := by rw [hquot, Int.floor_natCast]
  exact ⟨hfl, by rw [clampedSliceInt_def, hfl, max_eq_right (by omega), min_eq_left (by omega)]⟩

/-- When the right horizon endpoint `h₁ = (m : ℝ)` is an integer, `assignedSliceFin` assigns `h₁`
to the final slice `⟨ψ - 1, _⟩`. -/
theorem assignedSliceFin_horizonEnd_int {h₀ : ℝ} {m : ℤ} {ψ : ℕ} (hh : h₀ < (m : ℝ))
    (hψ : 0 < ψ) :
    assignedSliceFin h₀ (m : ℝ) ψ hψ (m : ℝ) = ⟨ψ - 1, Nat.sub_lt hψ zero_lt_one⟩ := by
  apply Fin.ext; dsimp only
  have hval := coe_assignedSliceFin_val h₀ (m : ℝ) hψ (m : ℝ)
  have hrhs : clampedSliceInt h₀ (m : ℝ) ψ (FloatingPoint.roundEven (m : ℝ) : ℝ) =
      (ψ : ℤ) - 1 := by
    rw [FloatingPoint.roundEven_intCast, (clampedSliceInt_horizonEnd hh hψ).2]
  rw [hrhs] at hval; omega

/-- Supported integer-time horizon predicate: the ties-to-even rounded departure lies in the
integer interval `[⌈h₀⌉, ⌊h₁⌋]` (equivalently `(roundEven tDep : ℝ) ∈ [h₀, h₁]`). -/
def InSupportedHorizon (h₀ h₁ tDep : ℝ) : Prop :=
  ⌈h₀⌉ ≤ FloatingPoint.roundEven tDep ∧ FloatingPoint.roundEven tDep ≤ ⌊h₁⌋
/-- Unfolding equation for `InSupportedHorizon`. -/
theorem inSupportedHorizon_def (h₀ h₁ tDep : ℝ) :
    InSupportedHorizon h₀ h₁ tDep =
      (⌈h₀⌉ ≤ FloatingPoint.roundEven tDep ∧ FloatingPoint.roundEven tDep ≤ ⌊h₁⌋) := rfl
/-- `InSupportedHorizon h₀ h₁ tDep` holds if and only if `(roundEven tDep : ℝ)` lies in `[h₀, h₁]`.
-/
@[simp, grind =]
theorem inSupportedHorizon_iff_mem_Icc {h₀ h₁ tDep : ℝ} :
    InSupportedHorizon h₀ h₁ tDep ↔ (FloatingPoint.roundEven tDep : ℝ) ∈ Set.Icc h₀ h₁ := by
  rw [inSupportedHorizon_def, Set.mem_Icc, Int.ceil_le, Int.le_floor]

/-- Decidability of `InSupportedHorizon` via integer order comparison. -/
noncomputable instance instDecidableInSupportedHorizon (h₀ h₁ tDep : ℝ) :
    Decidable (InSupportedHorizon h₀ h₁ tDep) := by
  rw [inSupportedHorizon_def]; infer_instance

/-- Frozen-slice arrival formula `tDep + slicedTravelEntry` prior to horizon-guard rejection. -/
noncomputable def slicedArcArrival {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ)
    (u v : Option (Fin n)) (tDep : ℝ) : ℝ :=
  tDep + slicedTravelEntry inst ψ u v
    (assignedSliceFin inst.horizonStart inst.horizonEnd ψ hψ tDep)
/-- Unfolding equation for `slicedArcArrival`. -/
theorem slicedArcArrival_def {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ)
    (u v : Option (Fin n)) (tDep : ℝ) :
    slicedArcArrival inst ψ hψ u v tDep =
      tDep + slicedTravelEntry inst ψ u v
        (assignedSliceFin inst.horizonStart inst.horizonEnd ψ hψ tDep) := rfl

/-- Horizon-guarded Tier-2 arc arrival lookup: returns `some (slicedArcArrival ...)` when `tDep`
lies in the supported integer-time horizon, and `none` otherwise (rejecting the move). -/
noncomputable def slicedArcArrival? {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ)
    (u v : Option (Fin n)) (tDep : ℝ) : Option ℝ :=
  if InSupportedHorizon inst.horizonStart inst.horizonEnd tDep then
    some (slicedArcArrival inst ψ hψ u v tDep)
  else none
/-- Unfolding equation for `slicedArcArrival?`. -/
theorem slicedArcArrival?_def {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ)
    (u v : Option (Fin n)) (tDep : ℝ) :
    slicedArcArrival? inst ψ hψ u v tDep =
      if InSupportedHorizon inst.horizonStart inst.horizonEnd tDep then
        some (slicedArcArrival inst ψ hψ u v tDep)
      else none := rfl

/-- Outside the supported integer-time horizon, `slicedArcArrival?` has no defined lookup (`none`).
-/
theorem slicedArcArrival?_of_not_inSupportedHorizon {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ)
    (hψ : 0 < ψ) (u v : Option (Fin n)) {tDep : ℝ}
    (hout : ¬ InSupportedHorizon inst.horizonStart inst.horizonEnd tDep) :
    slicedArcArrival? inst ψ hψ u v tDep = none := by
  rw [slicedArcArrival?_def, ite_eq_right hout]

/-- Inside the supported integer-time horizon, `slicedArcArrival?` evaluates to
`some (slicedArcArrival ...)`. -/
theorem slicedArcArrival?_of_inSupportedHorizon {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ)
    (hψ : 0 < ψ) (u v : Option (Fin n)) {tDep : ℝ}
    (hin : InSupportedHorizon inst.horizonStart inst.horizonEnd tDep) :
    slicedArcArrival? inst ψ hψ u v tDep = some (slicedArcArrival inst ψ hψ u v tDep) := by
  rw [slicedArcArrival?_def, ite_eq_left hin]

/-- Recursive Tier-2 propagation along a non-empty route's client list, returning
`some (depotReturnTime, accumulatedLateness)` when all propagated departures stay in the supported
integer-time horizon, and `none` if any departure exits it. -/
noncomputable def propagateSlicedClients? {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ) :
    Option (Fin n) → ℝ → List (Fin n) → Option (ℝ × ℝ)
  | prev, curDep, [] =>
    (slicedArcArrival? inst ψ hψ prev none curDep).map fun arrDepot ↦
      (arrDepot, max 0 (arrDepot - inst.windowLate none))
  | prev, curDep, c :: rest =>
    match slicedArcArrival? inst ψ hψ prev (some c) curDep with
    | none => none
    | some arr =>
      let late := max 0 (arr - inst.windowLate (some c))
      let nextDep := max arr (inst.windowEarly (some c)) + inst.serviceTime (some c)
      (propagateSlicedClients? inst ψ hψ (some c) nextDep rest).map fun res ↦
        (res.1, late + res.2)
/-- Base depot-return step of `propagateSlicedClients?`. -/
@[simp, grind =]
theorem propagateSlicedClients?_nil {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ)
    (prev : Option (Fin n)) (curDep : ℝ) :
    propagateSlicedClients? inst ψ hψ prev curDep [] =
      (slicedArcArrival? inst ψ hψ prev none curDep).map fun arrDepot ↦
        (arrDepot, max 0 (arrDepot - inst.windowLate none)) := rfl
/-- Recursive customer step of `propagateSlicedClients?`. -/
@[simp, grind =]
theorem propagateSlicedClients?_cons {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ)
    (prev : Option (Fin n)) (curDep : ℝ) (c : Fin n) (rest : List (Fin n)) :
    propagateSlicedClients? inst ψ hψ prev curDep (c :: rest) =
      match slicedArcArrival? inst ψ hψ prev (some c) curDep with
      | none => none
      | some arr =>
        let late := max 0 (arr - inst.windowLate (some c))
        let nextDep := max arr (inst.windowEarly (some c)) + inst.serviceTime (some c)
        (propagateSlicedClients? inst ψ hψ (some c) nextDep rest).map fun res ↦
          (res.1, late + res.2) := rfl

/-- Tier-2 route evaluation returning `some (slicedRouteLateness, slicedRouteDuration)` when every
propagated departure lies in `InSupportedHorizon`, and `none` otherwise. -/
noncomputable def evalSlicedRoute? {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ)
    (clients : List (Fin n)) (tDep : ℝ) : Option (ℝ × ℝ) :=
  match clients with
  | [] => some (0, 0)
  | c :: rest =>
    (propagateSlicedClients? inst ψ hψ none tDep (c :: rest)).map fun res ↦
      (res.2, res.1 - tDep)
/-- Unfolding equation for `evalSlicedRoute?`. -/
theorem evalSlicedRoute?_def {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ)
    (clients : List (Fin n)) (tDep : ℝ) :
    evalSlicedRoute? inst ψ hψ clients tDep =
      match clients with
      | [] => some (0, 0)
      | c :: rest =>
        (propagateSlicedClients? inst ψ hψ none tDep (c :: rest)).map fun res ↦
          (res.2, res.1 - tDep) := rfl
/-- Empty route evaluates to `some (0, 0)` under Tier-2 propagation. -/
@[simp, grind =]
theorem evalSlicedRoute?_nil {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ) (tDep : ℝ) :
    evalSlicedRoute? inst ψ hψ [] tDep = some (0, 0) := rfl

/-- Schedule-level Tier-2 evaluation summing `(slicedLateness, slicedDuration)` over all routes, or
returning `none` if any route encounters an unsupported departure lookup. -/
noncomputable def evalSlicedSchedule? {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ) :
    List (List (Fin n) × ℝ) → Option (ℝ × ℝ)
  | [] => some (0, 0)
  | r :: rest =>
    match evalSlicedRoute? inst ψ hψ r.1 r.2, evalSlicedSchedule? inst ψ hψ rest with
    | some v, some acc => some (v.1 + acc.1, v.2 + acc.2)
    | _, _ => none
/-- Empty schedule evaluates to `some (0, 0)` under `evalSlicedSchedule?`. -/
@[simp, grind =]
theorem evalSlicedSchedule?_nil {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ) :
    evalSlicedSchedule? inst ψ hψ [] = some (0, 0) := rfl
/-- Cons-step evaluation of `evalSlicedSchedule?`. -/
@[simp, grind =]
theorem evalSlicedSchedule?_cons {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ)
    (r : List (Fin n) × ℝ) (rest : List (List (Fin n) × ℝ)) :
    evalSlicedSchedule? inst ψ hψ (r :: rest) =
      match evalSlicedRoute? inst ψ hψ r.1 r.2, evalSlicedSchedule? inst ψ hψ rest with
      | some v, some acc => some (v.1 + acc.1, v.2 + acc.2)
      | _, _ => none := rfl

/-- A candidate Tier-2 schedule `S` is accepted by the solver search iff it satisfies the structural
hard constraints and every propagated lookup across all routes stays in the supported integer-time
horizon (`(evalSlicedSchedule? inst ψ hψ S).isSome`). -/
def IsTier2AcceptedMove {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ)
    (S : List (List (Fin n) × ℝ)) : Prop :=
  IsTier1FeasibleSchedule inst S ∧ (evalSlicedSchedule? inst ψ hψ S).isSome
/-- Unfolding equation for `IsTier2AcceptedMove`. -/
theorem isTier2AcceptedMove_def {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ)
    (S : List (List (Fin n) × ℝ)) :
    IsTier2AcceptedMove inst ψ hψ S =
      (IsTier1FeasibleSchedule inst S ∧ (evalSlicedSchedule? inst ψ hψ S).isSome) := rfl
/-- Characterization of `IsTier2AcceptedMove`. -/
@[simp, grind =]
theorem isTier2AcceptedMove_iff {n : ℕ} {inst : TDVRPTWInstance n} {ψ : ℕ} {hψ : 0 < ψ}
    {S : List (List (Fin n) × ℝ)} :
    IsTier2AcceptedMove inst ψ hψ S ↔
      IsTier1FeasibleSchedule inst S ∧ (evalSlicedSchedule? inst ψ hψ S).isSome := Iff.rfl

/-- Optional Tier-2 lexicographic objective `(slicedLateness, slicedDuration)` in `ℝ ×ₗ ℝ`. -/
noncomputable def tier2LexObjective? {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ)
    (S : List (List (Fin n) × ℝ)) : Option (ℝ ×ₗ ℝ) :=
  (evalSlicedSchedule? inst ψ hψ S).map toLex
/-- Unfolding equation for `tier2LexObjective?`. -/
theorem tier2LexObjective?_def {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ)
    (S : List (List (Fin n) × ℝ)) :
    tier2LexObjective? inst ψ hψ S = (evalSlicedSchedule? inst ψ hψ S).map toLex := rfl

/-- Whenever any route `r ∈ S` has `evalSlicedRoute? inst ψ hψ r.1 r.2 = none`, the schedule
evaluation is `none` and `IsTier2AcceptedMove` rejects `S`. -/
theorem not_isTier2AcceptedMove_of_route_none {n : ℕ} {inst : TDVRPTWInstance n} {ψ : ℕ}
    (hψ : 0 < ψ) {S : List (List (Fin n) × ℝ)} {r : List (Fin n) × ℝ} (hr : r ∈ S)
    (hnone : evalSlicedRoute? inst ψ hψ r.1 r.2 = none) :
    evalSlicedSchedule? inst ψ hψ S = none ∧ ¬ IsTier2AcceptedMove inst ψ hψ S := by
  have hsched : evalSlicedSchedule? inst ψ hψ S = none := by
    induction S with
    | nil => simp at hr
    | cons x rest ih =>
      rcases List.mem_cons.mp hr with rfl | hmem
      · simp [evalSlicedSchedule?_cons, hnone]
      · have hrest := ih hmem
        rw [evalSlicedSchedule?_cons, hrest]
        cases evalSlicedRoute? inst ψ hψ x.1 x.2 <;> rfl
  exact ⟨hsched, fun ⟨_, hsome⟩ ↦ by rw [hsched] at hsome; simp at hsome⟩

/-- Specifically, a non-empty route whose depot departure lies outside `InSupportedHorizon` yields
`evalSlicedRoute? = none` and causes the Tier-2 move to be rejected. -/
theorem evalSlicedRoute?_eq_none_of_not_inSupportedHorizon {n : ℕ} (inst : TDVRPTWInstance n)
    (ψ : ℕ) (hψ : 0 < ψ) (c : Fin n) (rest : List (Fin n)) {tDep : ℝ}
    (hout : ¬ InSupportedHorizon inst.horizonStart inst.horizonEnd tDep) :
    evalSlicedRoute? inst ψ hψ (c :: rest) tDep = none := by
  simp [evalSlicedRoute?_def, slicedArcArrival?_of_not_inSupportedHorizon inst ψ hψ _ _ hout]

/-! ### 3. Uniform Lipschitz Error Bounds, Boundary-Crossing Error, and Non-FIFO Inversion -/

/-- Every real point `tRounded ∈ [h₀, h₁]` belongs to the closed period of its clamped slice index
`k = (clampedSliceInt h₀ h₁ ψ tRounded).natAbs`. -/
theorem mem_clampedSlice_Icc {h₀ h₁ tRounded : ℝ} {ψ : ℕ} (hh : h₀ < h₁) (hψ : 0 < ψ)
    (ht : tRounded ∈ Set.Icc h₀ h₁) :
    tRounded ∈
      Set.Icc
        (h₀ + ((clampedSliceInt h₀ h₁ ψ tRounded).natAbs : ℝ) * sliceWidth h₀ h₁ ψ)
        (h₀ + (((clampedSliceInt h₀ h₁ ψ tRounded).natAbs : ℝ) + 1) * sliceWidth h₀ h₁ ψ) := by
  have hw := sliceWidth_pos hh hψ
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hend := (clampedSliceInt_horizonEnd hh hψ).2
    have hnat : (clampedSliceInt h₀ tRounded ψ tRounded).natAbs = ψ - 1 := by omega
    have hk1 : ((ψ - 1 : ℕ) : ℝ) + 1 = (ψ : ℝ) := by
      have h1 : ψ - 1 + 1 = ψ := Nat.sub_add_cancel hψ
      exact_mod_cast h1
    rw [hnat, Set.mem_Icc]
    have hsum : h₀ + (((ψ - 1 : ℕ) : ℝ) + 1) * sliceWidth h₀ tRounded ψ = tRounded := by
      rw [hk1, mul_sliceWidth_eq_sub h₀ tRounded hψ]; ring
    exact ⟨by linarith, hsum.ge⟩
  · set q : ℤ := ⌊(tRounded - h₀) / sliceWidth h₀ h₁ ψ⌋
    have hq_nn : 0 ≤ q := Int.floor_nonneg.mpr (div_nonneg (by linarith [ht.1]) hw.le)
    have hq_lt : q < (ψ : ℤ) := by
      rw [Int.floor_lt, Int.cast_natCast, div_lt_iff₀ hw]
      linarith [mul_sliceWidth_eq_sub h₀ h₁ hψ]
    have hcl : clampedSliceInt h₀ h₁ ψ tRounded = q := by
      rw [clampedSliceInt_def, max_eq_right hq_nn, min_eq_right (by omega)]
    have hnat : ((clampedSliceInt h₀ h₁ ψ tRounded).natAbs : ℝ) = (q : ℝ) := by
      have hcast : ((clampedSliceInt h₀ h₁ ψ tRounded).natAbs : ℤ) = q := by
        rw [hcl]; exact Int.natAbs_of_nonneg hq_nn
      rw [← Int.cast_natCast, hcast]
    have hlo : (q : ℝ) * sliceWidth h₀ h₁ ψ ≤ tRounded - h₀ :=
      (le_div_iff₀ hw).mp (Int.floor_le _)
    have hhi : tRounded - h₀ < ((q : ℝ) + 1) * sliceWidth h₀ h₁ ψ :=
      (div_lt_iff₀ hw).mp (Int.lt_floor_add_one _)
    rw [hnat, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩

/-- Any value `tRounded ∈ [h₀, h₁]` lies within half a slice width `w / 2` of the midpoint of its
clamped slice. -/
theorem abs_sub_clampedSliceMidpoint_le {h₀ h₁ tRounded : ℝ} {ψ : ℕ} (hh : h₀ < h₁) (hψ : 0 < ψ)
    (ht : tRounded ∈ Set.Icc h₀ h₁) :
    |tRounded - sliceMidpoint h₀ h₁ ψ (clampedSliceInt h₀ h₁ ψ tRounded).natAbs| ≤
      sliceWidth h₀ h₁ ψ / 2 := by
  rcases mem_clampedSlice_Icc hh hψ ht with ⟨hlo, hhi⟩
  rw [sliceMidpoint_def, abs_le]
  constructor <;> linarith

/-- For any departure `tDep` in `InSupportedHorizon h₀ h₁ tDep`, the distance from `tDep` to its
assigned slice midpoint is bounded by `(1 + sliceWidth h₀ h₁ ψ) / 2` (combining `1 / 2` integer
rounding with `w / 2` slice discretization). -/
theorem abs_sub_assignedSliceMidpoint_le {h₀ h₁ tDep : ℝ} {ψ : ℕ} (hh : h₀ < h₁) (hψ : 0 < ψ)
    (hin : InSupportedHorizon h₀ h₁ tDep) :
    |tDep - sliceMidpoint h₀ h₁ ψ (assignedSliceFin h₀ h₁ ψ hψ tDep).val| ≤
      (1 + sliceWidth h₀ h₁ ψ) / 2 := by
  set tR : ℝ := (FloatingPoint.roundEven tDep : ℝ)
  have htR : tR ∈ Set.Icc h₀ h₁ := inSupportedHorizon_iff_mem_Icc.mp hin
  have h1 : |tDep - tR| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact FloatingPoint.abs_roundEven_sub_le_half tDep
  have h2 : |tR - sliceMidpoint h₀ h₁ ψ (assignedSliceFin h₀ h₁ ψ hψ tDep).val| ≤
      sliceWidth h₀ h₁ ψ / 2 :=
    abs_sub_clampedSliceMidpoint_le hh hψ htR
  have htri : |tDep - sliceMidpoint h₀ h₁ ψ (assignedSliceFin h₀ h₁ ψ hψ tDep).val| ≤
      |tDep - tR| + |tR - sliceMidpoint h₀ h₁ ψ (assignedSliceFin h₀ h₁ ψ hψ tDep).val| := by
    simpa using abs_sub_le tDep tR (sliceMidpoint h₀ h₁ ψ (assignedSliceFin h₀ h₁ ψ hψ tDep).val)
  linarith

/-- For an integer departure `m` in `[h₀, h₁]`, integer rounding is exact and the distance to the
assigned slice midpoint is at most `sliceWidth h₀ h₁ ψ / 2 = (h₁ - h₀) / (2 * ψ)`. -/
theorem abs_int_sub_assignedSliceMidpoint_le {h₀ h₁ : ℝ} {m : ℤ} {ψ : ℕ} (hh : h₀ < h₁)
    (hψ : 0 < ψ) (hm : (m : ℝ) ∈ Set.Icc h₀ h₁) :
    |(m : ℝ) - sliceMidpoint h₀ h₁ ψ (assignedSliceFin h₀ h₁ ψ hψ (m : ℝ)).val| ≤
      (h₁ - h₀) / (2 * (ψ : ℝ)) := by
  have hcl := abs_sub_clampedSliceMidpoint_le hh hψ hm
  have heq : (assignedSliceFin h₀ h₁ ψ hψ (m : ℝ)).val =
      (clampedSliceInt h₀ h₁ ψ (m : ℝ)).natAbs := by
    dsimp only [assignedSliceFin]; rw [FloatingPoint.roundEven_intCast]
  rw [heq]; exact hcl.trans_eq (by rw [sliceWidth_def]; ring)

private theorem abs_lipschitzOnWith_apply_sub {f : ℝ → ℝ} {L : NNReal} {s : Set ℝ}
    (hL : LipschitzOnWith L f s) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |f x - f y| ≤ (L : ℝ) * |x - y| := by
  simpa only [Real.dist_eq] using hL.dist_le_mul x hx y hy

/-- Uniform Lipschitz error bound for frozen-slice arrival evaluation: if the arc travel-time
function `τ(t) = α(t) - t` is `L`-Lipschitz on `[h₀, h₁]`, then for any departure `tDep ∈ [h₀, h₁]`
satisfying `InSupportedHorizon`, the frozen-slice arrival differs from `α(tDep)` by at most
`L * (1 + sliceWidth) / 2`. -/
theorem abs_slicedArcArrival_sub_arrival_le {n : ℕ} {inst : TDVRPTWInstance n} {ψ : ℕ}
    (hh : inst.horizonStart < inst.horizonEnd) (hψ : 0 < ψ) {u v : Option (Fin n)} {L : NNReal}
    (hL : LipschitzOnWith L (travelTimeOfArrival (inst.arrival u v))
      (Set.Icc inst.horizonStart inst.horizonEnd))
    {tDep : ℝ} (ht : tDep ∈ Set.Icc inst.horizonStart inst.horizonEnd)
    (hin : InSupportedHorizon inst.horizonStart inst.horizonEnd tDep) :
    |slicedArcArrival inst ψ hψ u v tDep - inst.arrival u v tDep| ≤
      (L : ℝ) * ((1 + sliceWidth inst.horizonStart inst.horizonEnd ψ) / 2) := by
  set k := assignedSliceFin inst.horizonStart inst.horizonEnd ψ hψ tDep
  set μ := sliceMidpoint inst.horizonStart inst.horizonEnd ψ k.val
  have hμ := sliceMidpoint_mem_horizon_Ioo hh k.isLt
  have hdiff : slicedArcArrival inst ψ hψ u v tDep - inst.arrival u v tDep =
      travelTimeOfArrival (inst.arrival u v) μ - travelTimeOfArrival (inst.arrival u v) tDep := by
    rw [slicedArcArrival_def, slicedTravelEntry_def, travelTimeOfArrival_def,
      travelTimeOfArrival_def]; ring
  rw [hdiff]
  calc
    |travelTimeOfArrival (inst.arrival u v) μ - travelTimeOfArrival (inst.arrival u v) tDep|
      ≤ (L : ℝ) * |μ - tDep| := abs_lipschitzOnWith_apply_sub hL ⟨hμ.1.le, hμ.2.le⟩ ht
    _ = (L : ℝ) * |tDep - μ| := by rw [abs_sub_comm]
    _ ≤ (L : ℝ) * ((1 + sliceWidth inst.horizonStart inst.horizonEnd ψ) / 2) :=
      mul_le_mul_of_nonneg_left (abs_sub_assignedSliceMidpoint_le hh hψ hin) (NNReal.coe_nonneg L)

/-- `O(1 / ψ)` Lipschitz discretization bound at integer departures: for `(m : ℝ) ∈ [h₀, h₁]`, the
frozen-slice arrival error is bounded by `L * (h₁ - h₀) / (2 * ψ)`, vanishing at rate `O(1 / ψ)`.
-/
theorem abs_slicedArrival_sub_arrival_le_of_int {n : ℕ} {inst : TDVRPTWInstance n} {ψ : ℕ}
    (hh : inst.horizonStart < inst.horizonEnd) (hψ : 0 < ψ) {u v : Option (Fin n)} {L : NNReal}
    (hL : LipschitzOnWith L (travelTimeOfArrival (inst.arrival u v))
      (Set.Icc inst.horizonStart inst.horizonEnd))
    {m : ℤ} (hm : (m : ℝ) ∈ Set.Icc inst.horizonStart inst.horizonEnd) :
    |slicedArcArrival inst ψ hψ u v (m : ℝ) - inst.arrival u v (m : ℝ)| ≤
      (L : ℝ) * (inst.horizonEnd - inst.horizonStart) / (2 * (ψ : ℝ)) := by
  set k := assignedSliceFin inst.horizonStart inst.horizonEnd ψ hψ (m : ℝ)
  set μ := sliceMidpoint inst.horizonStart inst.horizonEnd ψ k.val
  have hμ := sliceMidpoint_mem_horizon_Ioo hh k.isLt
  have hdiff : slicedArcArrival inst ψ hψ u v (m : ℝ) - inst.arrival u v (m : ℝ) =
      travelTimeOfArrival (inst.arrival u v) μ -
        travelTimeOfArrival (inst.arrival u v) (m : ℝ) := by
    rw [slicedArcArrival_def, slicedTravelEntry_def, travelTimeOfArrival_def,
      travelTimeOfArrival_def]; ring
  rw [hdiff]
  calc
    |travelTimeOfArrival (inst.arrival u v) μ - travelTimeOfArrival (inst.arrival u v) (m : ℝ)|
      ≤ (L : ℝ) * |μ - (m : ℝ)| := abs_lipschitzOnWith_apply_sub hL ⟨hμ.1.le, hμ.2.le⟩ hm
    _ = (L : ℝ) * |(m : ℝ) - μ| := by rw [abs_sub_comm]
    _ ≤ (L : ℝ) * ((inst.horizonEnd - inst.horizonStart) / (2 * (ψ : ℝ))) :=
      mul_le_mul_of_nonneg_left (abs_int_sub_assignedSliceMidpoint_le hh hψ hm)
        (NNReal.coe_nonneg L)
    _ = (L : ℝ) * (inst.horizonEnd - inst.horizonStart) / (2 * (ψ : ℝ)) := by ring

/-- Concrete one-client TDVRPTW instance on `[0, 20]` driven by the continuous physical speed-law
integral `speedIntegralArrival (twoZoneSpeed 1 4 10) 8` (speed `1` before `τ = 10`, speed `4`
from `τ = 10` onward, arc distance `d = 8`). -/
noncomputable def twoZoneDemoInstance : TDVRPTWInstance 1 where
  arrival _ _ := speedIntegralArrival (twoZoneSpeed 1 4 10) 8
  windowEarly _ := 0
  windowLate _ := 40
  serviceTime _ := 0
  demand _ := 1
  capacity := 1
  horizonStart := 0
  horizonEnd := 20
  fleetBound := 1

/-- `twoZoneDemoInstance` is structurally well-formed, and every arc is strictly FIFO. -/
theorem isWellFormed_and_strictFIFO_twoZoneDemoInstance :
    IsWellFormedTDVRPTW twoZoneDemoInstance ∧
      ∀ u v, IsStrictFIFOArrival (twoZoneDemoInstance.arrival u v) := by
  have hv := isBoundedPositiveSpeed_twoZoneSpeed (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 4) 10
  exact ⟨⟨by norm_num [twoZoneDemoInstance], fun _ ↦ by norm_num [twoZoneDemoInstance],
    fun _ ↦ by norm_num [twoZoneDemoInstance], fun _ ↦ by norm_num [twoZoneDemoInstance],
    by norm_num [twoZoneDemoInstance], fun _ _ t ↦ le_speedIntegralArrival hv (by norm_num) t⟩,
    fun _ _ ↦ isStrictFIFOArrival_speedIntegralArrival hv (by norm_num)⟩

private theorem twoZoneDemo_eval (t : ℝ) :
    twoZoneDemoInstance.arrival none (some 0) t = twoZoneArrivalFormula 1 4 10 8 t :=
  speedIntegralArrival_twoZoneSpeed (by norm_num) (by norm_num) 10 (by norm_num) t

private theorem assignedSliceFin_twoZoneDemo_of_mem_zero {m : ℤ} (hm0 : 0 ≤ m) (hm1 : m < 10) :
    assignedSliceFin (0 : ℝ) 20 2 (by decide) (m : ℝ) = ⟨0, by decide⟩ := by
  apply Fin.ext; dsimp only
  have hval := coe_assignedSliceFin_val (0 : ℝ) 20 (by decide : 0 < 2) (m : ℝ)
  have hmR0 : (0 : ℝ) + ((0 : ℕ) : ℝ) * sliceWidth 0 20 2 ≤ (m : ℝ) := by
    rw [sliceWidth_def]; norm_num; exact_mod_cast hm0
  have hmR1 : (m : ℝ) < (0 : ℝ) + (((0 : ℕ) : ℝ) + 1) * sliceWidth 0 20 2 := by
    rw [sliceWidth_def]; have hlt : (m : ℝ) < 10 := by exact_mod_cast hm1
    linarith
  have hrhs : clampedSliceInt 0 20 2 (FloatingPoint.roundEven (m : ℝ) : ℝ) = 0 := by
    rw [FloatingPoint.roundEven_intCast]
    exact clampedSliceInt_eq_of_mem_Ico (by norm_num) (by decide : 0 < 2) ⟨hmR0, hmR1⟩
  rw [hrhs] at hval; omega

private theorem assignedSliceFin_twoZoneDemo_ten :
    assignedSliceFin (0 : ℝ) 20 2 (by decide) (10 : ℝ) = ⟨1, by decide⟩ := by
  have h10 : ((10 : ℤ) : ℝ) = (0 : ℝ) + ((1 : ℕ) : ℝ) * sliceWidth 0 20 2 := by
    rw [sliceWidth_def]; norm_num
  simpa using (assignedSliceFin_internal_boundary_int (h₀ := 0) (h₁ := 20) (ψ := 2) (k := 1)
    (m := 10) (by norm_num) (by decide) (by decide) h10).1

/-- Boundary-crossing errors and adjacent-slice FIFO inversion on `twoZoneDemoInstance` at `ψ = 2`
(`w = 10`, midpoints `μ₀ = 5` and `μ₁ = 15`):
1. Midpoint travel times are `23 / 4` in slice `0` and `2` in slice `1`.
2. **Boundary-crossing error**: at `t = 1` (remaining inside the slow zone, true arrival `9`) and
   `t = 8` (crossing `τ = 10` early, true arrival `23 / 2`), frozen-slice arrivals `27 / 4` and
   `55 / 4` both strictly miss `speedIntegralArrival`.
3. **Adjacent-slice FIFO inversion**: at supported integer departures `9 < 10`, frozen-slice
   arrivals strictly invert order (`12 < 59 / 4`), so `slicedArcArrival` violates FIFO whereas
   `speedIntegralArrival` strictly preserves it (`47 / 4 < 12`). -/
theorem twoZone_sliced_boundary_and_fifo_inversion :
    let hψ : 0 < 2 := by decide
    slicedTravelEntry twoZoneDemoInstance 2 none (some 0) ⟨0, hψ⟩ = 23 / 4 ∧
      slicedTravelEntry twoZoneDemoInstance 2 none (some 0) ⟨1, by decide⟩ = 2 ∧
      slicedArcArrival twoZoneDemoInstance 2 hψ none (some 0) 1 = 27 / 4 ∧
      twoZoneDemoInstance.arrival none (some 0) 1 = 9 ∧
      slicedArcArrival twoZoneDemoInstance 2 hψ none (some 0) 8 = 55 / 4 ∧
      twoZoneDemoInstance.arrival none (some 0) 8 = 23 / 2 ∧
      InSupportedHorizon 0 20 9 ∧ InSupportedHorizon 0 20 10 ∧
      slicedArcArrival twoZoneDemoInstance 2 hψ none (some 0) 10 <
        slicedArcArrival twoZoneDemoInstance 2 hψ none (some 0) 9 ∧
      twoZoneDemoInstance.arrival none (some 0) 9 <
        twoZoneDemoInstance.arrival none (some 0) 10 ∧
      ¬ IsFIFOArrival (slicedArcArrival twoZoneDemoInstance 2 hψ none (some 0)) := by
  intro hψ
  have hmid0 : sliceMidpoint twoZoneDemoInstance.horizonStart twoZoneDemoInstance.horizonEnd 2 0 =
      5 := by simp [twoZoneDemoInstance]; norm_num
  have hmid1 : sliceMidpoint twoZoneDemoInstance.horizonStart twoZoneDemoInstance.horizonEnd 2 1 =
      15 := by simp [twoZoneDemoInstance]; norm_num
  have htab0 : slicedTravelEntry twoZoneDemoInstance 2 none (some 0) ⟨0, hψ⟩ = 23 / 4 := by
    rw [slicedTravelEntry_def, hmid0, twoZoneDemo_eval, twoZoneArrivalFormula_def]; norm_num
  have htab1 : slicedTravelEntry twoZoneDemoInstance 2 none (some 0) ⟨1, by decide⟩ = 2 := by
    rw [slicedTravelEntry_def, hmid1, twoZoneDemo_eval, twoZoneArrivalFormula_def]; norm_num
  have hsl0 : ∀ m : ℤ, 0 ≤ m → m < 10 → assignedSliceFin twoZoneDemoInstance.horizonStart
      twoZoneDemoInstance.horizonEnd 2 hψ (m : ℝ) = ⟨0, hψ⟩ := fun m h0 h10 ↦ by
    simpa [twoZoneDemoInstance] using assignedSliceFin_twoZoneDemo_of_mem_zero h0 h10
  have hsl10 : assignedSliceFin twoZoneDemoInstance.horizonStart twoZoneDemoInstance.horizonEnd 2
      hψ 10 = ⟨1, by decide⟩ := by
    simpa [twoZoneDemoInstance] using assignedSliceFin_twoZoneDemo_ten
  have harr1 : slicedArcArrival twoZoneDemoInstance 2 hψ none (some 0) 1 = 27 / 4 := by
    rw [slicedArcArrival_def, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num,
      hsl0 1 (by omega) (by omega), htab0]; norm_num
  have htrue1 : twoZoneDemoInstance.arrival none (some 0) 1 = 9 := by
    rw [twoZoneDemo_eval, twoZoneArrivalFormula_def]; norm_num
  have harr8 : slicedArcArrival twoZoneDemoInstance 2 hψ none (some 0) 8 = 55 / 4 := by
    rw [slicedArcArrival_def, show (8 : ℝ) = ((8 : ℤ) : ℝ) by norm_num,
      hsl0 8 (by omega) (by omega), htab0]; norm_num
  have htrue8 : twoZoneDemoInstance.arrival none (some 0) 8 = 23 / 2 := by
    rw [twoZoneDemo_eval, twoZoneArrivalFormula_def]; norm_num
  have harr9 : slicedArcArrival twoZoneDemoInstance 2 hψ none (some 0) 9 = 59 / 4 := by
    rw [slicedArcArrival_def, show (9 : ℝ) = ((9 : ℤ) : ℝ) by norm_num,
      hsl0 9 (by omega) (by omega), htab0]; norm_num
  have harr10 : slicedArcArrival twoZoneDemoInstance 2 hψ none (some 0) 10 = 12 := by
    rw [slicedArcArrival_def, hsl10, htab1]; norm_num
  have htrue9 : twoZoneDemoInstance.arrival none (some 0) 9 = 47 / 4 := by
    rw [twoZoneDemo_eval, twoZoneArrivalFormula_def]; norm_num
  have htrue10 : twoZoneDemoInstance.arrival none (some 0) 10 = 12 := by
    rw [twoZoneDemo_eval, twoZoneArrivalFormula_def]; norm_num
  have hsup9 : InSupportedHorizon 0 20 9 := by
    rw [inSupportedHorizon_iff_mem_Icc, show (9 : ℝ) = ((9 : ℤ) : ℝ) by norm_num,
      FloatingPoint.roundEven_intCast]; norm_num
  have hsup10 : InSupportedHorizon 0 20 10 := by
    rw [inSupportedHorizon_iff_mem_Icc, show (10 : ℝ) = ((10 : ℤ) : ℝ) by norm_num,
      FloatingPoint.roundEven_intCast]; norm_num
  refine ⟨htab0, htab1, harr1, htrue1, harr8, htrue8, hsup9, hsup10,
    by rw [harr10, harr9]; norm_num, by rw [htrue9, htrue10]; norm_num, fun hfifo ↦ ?_⟩
  have hle := hfifo (by norm_num : (9 : ℝ) ≤ 10)
  linarith

/-! ### 4. Coarse-Slice Checker Washout vs Fine-Slice (`ψ = 96`) Feasibility and Soundness -/

/-- Two-client TDVRPTW instance over `[0, 96]` (`fleetBound = 2`, capacity `2`) combining the
continuous two-zone speed-integral arrival `speedIntegralArrival (twoZoneSpeed 1 4 10) 8` on the
inter-customer arc `(some 0, some 1)` with constant travel times `6` on `(none, some 1)` and `1`
on all remaining arcs, early deadline `2` at client `0`, and deadline `7` at client `1`. -/
noncomputable def sliceFeasibilityInstance : TDVRPTWInstance 2 where
  arrival u v t :=
    match u, v with
    | some 0, some 1 => speedIntegralArrival (twoZoneSpeed 1 4 10) 8 t
    | none, some 1 => t + 6
    | _, _ => t + 1
  windowEarly _ := 0
  windowLate | none => 96 | some 0 => 2 | some 1 => 7
  serviceTime _ := 0
  demand _ := 1
  capacity := 2
  horizonStart := 0
  horizonEnd := 96
  fleetBound := 2

private theorem lipschitzWith_sliceFeasibilityInstance (u v : Option (Fin 2)) :
    LipschitzWith 4 (sliceFeasibilityInstance.arrival u v) := by
  have hv := isBoundedPositiveSpeed_twoZoneSpeed (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 4) 10
  have hmin : ∀ t, (1 : ℝ) ≤ twoZoneSpeed 1 4 10 t := fun t ↦ by
    rw [twoZoneSpeed_def]; split_ifs <;> norm_num
  have hmax : ∀ t, twoZoneSpeed 1 4 10 t ≤ 4 := fun t ↦ by
    rw [twoZoneSpeed_def]; split_ifs <;> norm_num
  have hlip01 : LipschitzWith 4 (speedIntegralArrival (twoZoneSpeed 1 4 10) 8) :=
    (lipschitzWith_speedIntegralArrival hv.1 (by norm_num) hmin hmax (by norm_num)).weaken
      (by norm_num)
  have hlip_add : ∀ a : ℝ, LipschitzWith 4 (fun t : ℝ ↦ t + a) := fun a ↦
    (LipschitzWith.id.add (LipschitzWith.const a)).weaken (by norm_num)
  rcases u with _ | i <;> rcases v with _ | j
  · exact hlip_add 1
  · fin_cases j <;> first | exact hlip_add 1 | exact hlip_add 6
  · fin_cases i <;> exact hlip_add 1
  · fin_cases i <;> fin_cases j <;> first | exact hlip01 | exact hlip_add 1

/-- `sliceFeasibilityInstance` is well-formed, continuous, and strictly FIFO on every arc. -/
theorem isWellFormed_strictFIFO_continuous_sliceFeasibilityInstance :
    IsWellFormedTDVRPTW sliceFeasibilityInstance ∧
      (∀ u v, IsStrictFIFOArrival (sliceFeasibilityInstance.arrival u v)) ∧
      (∀ u v, Continuous (sliceFeasibilityInstance.arrival u v)) := by
  have hv : IsBoundedPositiveSpeed (twoZoneSpeed 1 4 10) :=
    isBoundedPositiveSpeed_twoZoneSpeed (by norm_num) (by norm_num) 10
  refine ⟨⟨by norm_num [sliceFeasibilityInstance], ?_,
    fun _ ↦ by norm_num [sliceFeasibilityInstance],
    fun _ ↦ by norm_num [sliceFeasibilityInstance],
    by norm_num [sliceFeasibilityInstance], ?_⟩, ?_,
    fun u v ↦ (lipschitzWith_sliceFeasibilityInstance u v).continuous⟩
  · rintro (_ | i); · norm_num [sliceFeasibilityInstance]
    fin_cases i <;> norm_num [sliceFeasibilityInstance]
  · rintro (_ | i) (_ | j) t
    · simp [sliceFeasibilityInstance]
    · fin_cases j <;> simp [sliceFeasibilityInstance]
    · fin_cases i <;> simp [sliceFeasibilityInstance]
    · fin_cases i <;> fin_cases j <;>
        first | exact le_speedIntegralArrival hv (by norm_num) t | simp [sliceFeasibilityInstance]
  · rintro (_ | i) (_ | j)
    · intro s t hst; simp [sliceFeasibilityInstance]; linarith
    · fin_cases j <;> (intro s t hst; simp [sliceFeasibilityInstance]; linarith)
    · fin_cases i <;> (intro s t hst; simp [sliceFeasibilityInstance]; linarith)
    · fin_cases i <;> fin_cases j <;>
        first
        | exact isStrictFIFOArrival_speedIntegralArrival hv (by norm_num)
        | (intro s t hst; simp [sliceFeasibilityInstance]; linarith)

/-- Candidate single-route schedule `[([0, 1], 0)]` exploiting coarse-slice underestimation on
`(some 0, some 1)` at `ψ = 5`. -/
def falseCoarseSchedule : List (List (Fin 2) × ℝ) := [([0, 1], 0)]
/-- Candidate split two-route schedule `[([0], 0), ([1], 0)]` genuinely feasible under both the
reference checker and the fine discretization `ψ = 96`. -/
def trueFineSchedule : List (List (Fin 2) × ℝ) := [([0], 0), ([1], 0)]

private theorem isTier1Feasible_falseCoarseSchedule :
    IsTier1FeasibleSchedule sliceFeasibilityInstance falseCoarseSchedule := by
  refine ⟨by decide, ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩, ?_, ?_⟩
  · intro r hr; simp only [falseCoarseSchedule, List.mem_singleton] at hr; subst hr
    norm_num [isCapacityRespected_def, sliceFeasibilityInstance]
  · intro r hr _; simp only [falseCoarseSchedule, List.mem_singleton] at hr; subst hr
    norm_num [isDepotDepartureInDomain_def, sliceFeasibilityInstance]

private theorem isTier1Feasible_trueFineSchedule :
    IsTier1FeasibleSchedule sliceFeasibilityInstance trueFineSchedule := by
  refine ⟨by decide, ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩, ?_, ?_⟩
  · intro r hr; simp only [trueFineSchedule, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> norm_num [isCapacityRespected_def, sliceFeasibilityInstance]
  · intro r hr _; simp only [trueFineSchedule, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> norm_num [isDepotDepartureInDomain_def, sliceFeasibilityInstance]

/-- The route `[0, 1]` is strictly infeasible under the authoritative MAMUT reference checker for
every depot departure `tDep`, so `falseCoarseSchedule` is rejected (`¬ IsCheckerFeasibleSchedule`).
-/
theorem not_isCheckerFeasibleSchedule_falseCoarseSchedule :
    ¬ IsCheckerFeasibleSchedule sliceFeasibilityInstance (falseCoarseSchedule.map Prod.fst) := by
  rintro ⟨_, _, hall⟩
  rcases hall [0, 1] (by simp [falseCoarseSchedule]) with ⟨tDep, _, hnil | ⟨hdom, hlate⟩⟩
  · simp at hnil
  · simp only [isDepotDepartureInDomain_def, sliceFeasibilityInstance] at hdom
    have ht0 : 0 ≤ tDep := by norm_num at hdom; exact hdom.1
    simp only [routeLateness_pair, sliceFeasibilityInstance] at hlate
    rw [speedIntegralArrival_twoZoneSpeed (by norm_num) (by norm_num) 10 (by norm_num)] at hlate
    have hm1 : 0 ≤ max (0 : ℝ) (tDep + 1 - 2) := le_max_left _ _
    set arr2 := twoZoneArrivalFormula 1 4 10 8 (max (tDep + 1) 0 + 0)
    have hm2 : 0 ≤ max (0 : ℝ) (arr2 - 7) := le_max_left _ _
    have hm3 : 0 ≤ max (0 : ℝ) (max arr2 0 + 0 + 1 - 96) := le_max_left _ _
    have hm1_eq : max (0 : ℝ) (tDep + 1 - 2) = 0 := by linarith
    have ht1 : tDep ≤ 1 := by linarith [(max_le_iff.mp hm1_eq.le).2]
    have hdep1 : max (tDep + 1) 0 + 0 = tDep + 1 := by rw [max_eq_left (by linarith)]; ring
    have harr2 : arr2 = tDep + 9 := by
      dsimp only [arr2]; rw [hdep1, twoZoneArrivalFormula_def, ite_eq_left (by linarith)]; ring
    have hm2_ge : (2 : ℝ) ≤ max (0 : ℝ) (arr2 - 7) := by
      rw [harr2]; exact le_trans (by linarith) (le_max_right 0 (tDep + 9 - 7))
    linarith

private theorem inSupportedHorizon_0_96_int {m : ℤ} (h0 : 0 ≤ m) (h96 : m ≤ 96) :
    InSupportedHorizon 0 96 (m : ℝ) := by
  rw [inSupportedHorizon_iff_mem_Icc, FloatingPoint.roundEven_intCast, Set.mem_Icc]
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h96⟩

private theorem evalSlicedSchedule?_trueFineSchedule {ψ : ℕ} (hψ : 0 < ψ) :
    evalSlicedSchedule? sliceFeasibilityInstance ψ hψ trueFineSchedule = some (0, 9) := by
  have hsup0 : InSupportedHorizon sliceFeasibilityInstance.horizonStart
      sliceFeasibilityInstance.horizonEnd 0 := by simp [sliceFeasibilityInstance]
  have hsup1 : InSupportedHorizon sliceFeasibilityInstance.horizonStart
      sliceFeasibilityInstance.horizonEnd 1 := by simp [sliceFeasibilityInstance]
  have hsup6 : InSupportedHorizon sliceFeasibilityInstance.horizonStart
      sliceFeasibilityInstance.horizonEnd 6 := by
    simpa [sliceFeasibilityInstance] using inSupportedHorizon_0_96_int (m := 6) (by omega)
      (by omega)
  have hr0 : evalSlicedRoute? sliceFeasibilityInstance ψ hψ [0] 0 = some (0, 2) := by
    simp only [evalSlicedRoute?_def, propagateSlicedClients?_cons, propagateSlicedClients?_nil,
      slicedArcArrival?_of_inSupportedHorizon _ _ hψ _ _ hsup0]
    have h0 : slicedArcArrival sliceFeasibilityInstance ψ hψ none (some 0) 0 = 1 := by
      simp [slicedArcArrival_def, sliceFeasibilityInstance]
    rw [h0]
    have hnext : max (1 : ℝ) (sliceFeasibilityInstance.windowEarly (some 0)) +
        sliceFeasibilityInstance.serviceTime (some 0) = 1 := by norm_num [sliceFeasibilityInstance]
    rw [hnext, slicedArcArrival?_of_inSupportedHorizon _ _ hψ _ _ hsup1]
    simp only [Option.map_some, slicedArcArrival_def, sliceFeasibilityInstance]; norm_num
  have hr1 : evalSlicedRoute? sliceFeasibilityInstance ψ hψ [1] 0 = some (0, 7) := by
    simp only [evalSlicedRoute?_def, propagateSlicedClients?_cons, propagateSlicedClients?_nil,
      slicedArcArrival?_of_inSupportedHorizon _ _ hψ _ _ hsup0]
    have h1 : slicedArcArrival sliceFeasibilityInstance ψ hψ none (some 1) 0 = 6 := by
      simp [slicedArcArrival_def, sliceFeasibilityInstance]
    rw [h1]
    have hnext : max (6 : ℝ) (sliceFeasibilityInstance.windowEarly (some 1)) +
        sliceFeasibilityInstance.serviceTime (some 1) = 6 := by norm_num [sliceFeasibilityInstance]
    rw [hnext, slicedArcArrival?_of_inSupportedHorizon _ _ hψ _ _ hsup6]
    simp only [Option.map_some, slicedArcArrival_def, sliceFeasibilityInstance]; norm_num
  simp only [trueFineSchedule, evalSlicedSchedule?_cons, evalSlicedSchedule?_nil, hr0, hr1]
  norm_num

private theorem checkerScheduleDuration_trueFineSchedule :
    IsCheckerFeasibleSchedule sliceFeasibilityInstance (trueFineSchedule.map Prod.fst) ∧
      checkerScheduleDuration sliceFeasibilityInstance (trueFineSchedule.map Prod.fst) = 9 := by
  have hwf := isWellFormed_strictFIFO_continuous_sliceFeasibilityInstance.1
  have htier1 := isTier1Feasible_trueFineSchedule
  have hzero : totalScheduleLateness sliceFeasibilityInstance trueFineSchedule = 0 := by
    norm_num [trueFineSchedule, totalScheduleLateness_cons, totalScheduleLateness_nil,
      routeLateness_singleton, sliceFeasibilityInstance]
  refine ⟨isCheckerFeasibleSchedule_of_tier1_zero_lateness htier1 hzero, ?_⟩
  have hle := checkerScheduleDuration_le_totalScheduleDuration hwf htier1 hzero
  have htot : totalScheduleDuration sliceFeasibilityInstance trueFineSchedule = 9 := by
    norm_num [trueFineSchedule, totalScheduleDuration_cons, totalScheduleDuration_nil,
      routeDuration_singleton, sliceFeasibilityInstance]
  apply le_antisymm (hle.trans htot.le)
  have hc0 : 2 ≤ checkerRouteDuration sliceFeasibilityInstance [0] := by
    have hf0 : IsCheckerFeasibleRouteAt sliceFeasibilityInstance [0] 0 :=
      ⟨by norm_num [isCapacityRespected_def, sliceFeasibilityInstance],
        Or.inr ⟨by norm_num [isDepotDepartureInDomain_def, sliceFeasibilityInstance],
          by norm_num [sliceFeasibilityInstance]⟩⟩
    rw [checkerRouteDuration_def, ite_eq_right (List.cons_ne_nil _ _)]
    refine le_csInf ⟨_, ⟨0, hf0, rfl⟩⟩ ?_; rintro _ ⟨t, _, rfl⟩
    have hm := le_max_left (t + 1) (0 : ℝ)
    simp only [routeDuration_singleton, sliceFeasibilityInstance]; linarith
  have hc1 : 7 ≤ checkerRouteDuration sliceFeasibilityInstance [1] := by
    have hf1 : IsCheckerFeasibleRouteAt sliceFeasibilityInstance [1] 0 :=
      ⟨by norm_num [isCapacityRespected_def, sliceFeasibilityInstance],
        Or.inr ⟨by norm_num [isDepotDepartureInDomain_def, sliceFeasibilityInstance],
          by norm_num [sliceFeasibilityInstance]⟩⟩
    rw [checkerRouteDuration_def, ite_eq_right (List.cons_ne_nil _ _)]
    refine le_csInf ⟨_, ⟨0, hf1, rfl⟩⟩ ?_; rintro _ ⟨t, _, rfl⟩
    have hm := le_max_left (t + 6) (0 : ℝ)
    simp only [routeDuration_singleton, sliceFeasibilityInstance]; linarith
  simp only [trueFineSchedule, List.map_cons, List.map_nil, checkerScheduleDuration_cons,
    checkerScheduleDuration_nil]; linarith

/-- **Coarse-slice checker washout vs fine-slice (`ψ = 96`) feasibility recovery**:
On the well-formed strict-FIFO continuous instance `sliceFeasibilityInstance` over `[0, 96]`:
1. At coarse slice count `ψ = 5`, both `falseCoarseSchedule` and `trueFineSchedule` are accepted
   zero-lateness Tier-2 schedules, and `tier2LexObjective?` strictly prefers `falseCoarseSchedule`
   (`toLex (0, 43 / 10) < toLex (0, 9)`), YET `falseCoarseSchedule` is rejected by the MAMUT
   reference checker (`¬ IsCheckerFeasibleSchedule`), producing the washout squeezed gap `ϱ = 1`.
2. At the retained fine slice count `ψ = 96`, `falseCoarseSchedule` incurs strictly positive
   Tier-2 sliced lateness (`2 > 0`), whereas `trueFineSchedule` has zero Tier-2 sliced lateness, is
   strictly preferred by `tier2LexObjective?` (`toLex (0, 9) < toLex (2, 10)`), and is genuinely
   checker-feasible with `finalSqueezedGap (some 9) zRef < 1` for every `zRef > 0`. -/
theorem coarse_vs_fine_slice_checker_feasibility {zRef : ℝ} (hzRef : 0 < zRef) :
    let hψ5 : 0 < 5 := by decide
    let hψ96 : 0 < 96 := by decide
    IsWellFormedTDVRPTW sliceFeasibilityInstance ∧
      (∀ u v, IsStrictFIFOArrival (sliceFeasibilityInstance.arrival u v)) ∧
      (∀ u v, Continuous (sliceFeasibilityInstance.arrival u v)) ∧
      IsTier2AcceptedMove sliceFeasibilityInstance 5 hψ5 falseCoarseSchedule ∧
      IsTier2AcceptedMove sliceFeasibilityInstance 5 hψ5 trueFineSchedule ∧
      evalSlicedSchedule? sliceFeasibilityInstance 5 hψ5 falseCoarseSchedule =
        some (0, 43 / 10) ∧
      evalSlicedSchedule? sliceFeasibilityInstance 5 hψ5 trueFineSchedule = some (0, 9) ∧
      toLex ((0 : ℝ), (43 / 10 : ℝ)) < toLex ((0 : ℝ), (9 : ℝ)) ∧
      ¬ IsCheckerFeasibleSchedule sliceFeasibilityInstance (falseCoarseSchedule.map Prod.fst) ∧
      finalSqueezedGap none zRef = 1 ∧
      IsTier2AcceptedMove sliceFeasibilityInstance 96 hψ96 falseCoarseSchedule ∧
      IsTier2AcceptedMove sliceFeasibilityInstance 96 hψ96 trueFineSchedule ∧
      evalSlicedSchedule? sliceFeasibilityInstance 96 hψ96 falseCoarseSchedule = some (2, 10) ∧
      evalSlicedSchedule? sliceFeasibilityInstance 96 hψ96 trueFineSchedule = some (0, 9) ∧
      toLex ((0 : ℝ), (9 : ℝ)) < toLex ((2 : ℝ), (10 : ℝ)) ∧
      IsCheckerFeasibleSchedule sliceFeasibilityInstance (trueFineSchedule.map Prod.fst) ∧
      finalSqueezedGap
        (some (checkerScheduleDuration sliceFeasibilityInstance (trueFineSchedule.map Prod.fst)))
        zRef < 1 := by
  intro hψ5 hψ96
  rcases isWellFormed_strictFIFO_continuous_sliceFeasibilityInstance with ⟨hwf, hfifo, hcont⟩
  have hsup0 : InSupportedHorizon sliceFeasibilityInstance.horizonStart
      sliceFeasibilityInstance.horizonEnd 0 := by simp [sliceFeasibilityInstance]
  have hsup1 : InSupportedHorizon sliceFeasibilityInstance.horizonStart
      sliceFeasibilityInstance.horizonEnd 1 := by simp [sliceFeasibilityInstance]
  have hsup9 : InSupportedHorizon sliceFeasibilityInstance.horizonStart
      sliceFeasibilityInstance.horizonEnd 9 := by
    simpa [sliceFeasibilityInstance] using inSupportedHorizon_0_96_int (m := 9) (by omega)
      (by omega)
  have hsup33 : InSupportedHorizon sliceFeasibilityInstance.horizonStart
      sliceFeasibilityInstance.horizonEnd (33 / 10) := by
    rw [inSupportedHorizon_iff_mem_Icc]
    have hr33 : FloatingPoint.roundEven (33 / 10 : ℝ) = 3 := by
      apply FloatingPoint.roundEven_eq_of_abs_sub_lt_half; norm_num
    rw [hr33]; norm_num [sliceFeasibilityInstance]
  have heval_pair : ∀ (ψ : ℕ) (hψ : 0 < ψ) (k1 : Fin ψ) (τ : ℝ),
      assignedSliceFin sliceFeasibilityInstance.horizonStart
        sliceFeasibilityInstance.horizonEnd ψ hψ 1 = k1 →
      slicedTravelEntry sliceFeasibilityInstance ψ (some 0) (some 1) k1 = τ →
      0 ≤ τ → τ ≤ 90 →
      InSupportedHorizon sliceFeasibilityInstance.horizonStart
        sliceFeasibilityInstance.horizonEnd (1 + τ) →
      evalSlicedSchedule? sliceFeasibilityInstance ψ hψ falseCoarseSchedule =
        some (max 0 (1 + τ - 7), 2 + τ) := by
    intro ψ hψ k1 τ hsl htab hτ0 hτ90 hsupτ
    have hr : evalSlicedRoute? sliceFeasibilityInstance ψ hψ [0, 1] 0 =
        some (max 0 (1 + τ - 7), 2 + τ) := by
      simp only [evalSlicedRoute?_def, propagateSlicedClients?_cons, propagateSlicedClients?_nil]
      rw [slicedArcArrival?_of_inSupportedHorizon _ _ hψ _ _ hsup0]
      have harr0 : slicedArcArrival sliceFeasibilityInstance ψ hψ none (some 0) 0 = 1 := by
        simp [slicedArcArrival_def, sliceFeasibilityInstance]
      rw [harr0]; dsimp only
      have hdep0 : max (1 : ℝ) (sliceFeasibilityInstance.windowEarly (some 0)) +
          sliceFeasibilityInstance.serviceTime (some 0) = 1 := by
        norm_num [sliceFeasibilityInstance]
      rw [hdep0, slicedArcArrival?_of_inSupportedHorizon _ _ hψ _ _ hsup1]
      have harr1 : slicedArcArrival sliceFeasibilityInstance ψ hψ (some 0) (some 1) 1 =
          1 + τ := by rw [slicedArcArrival_def, hsl, htab]
      rw [harr1]; dsimp only
      have hdep1 : max (1 + τ) (sliceFeasibilityInstance.windowEarly (some 1)) +
          sliceFeasibilityInstance.serviceTime (some 1) = 1 + τ := by
        simp only [sliceFeasibilityInstance, add_zero]; exact max_eq_left (by linarith)
      rw [hdep1, slicedArcArrival?_of_inSupportedHorizon _ _ hψ _ _ hsupτ]
      have harrd : slicedArcArrival sliceFeasibilityInstance ψ hψ (some 1) none (1 + τ) =
          2 + τ := by simp [slicedArcArrival_def, sliceFeasibilityInstance]; ring
      rw [harrd]
      simp only [Option.map_some, sliceFeasibilityInstance]
      have hdlate : max (0 : ℝ) (2 + τ - 96) = 0 := max_eq_left (by linarith)
      have hc0 : max (0 : ℝ) (1 - 2) = 0 := by norm_num
      rw [hdlate, hc0]; congr 1; ext <;> ring
    simp [falseCoarseSchedule, evalSlicedSchedule?_cons, evalSlicedSchedule?_nil, hr]
  have hsl5_1 : assignedSliceFin sliceFeasibilityInstance.horizonStart
      sliceFeasibilityInstance.horizonEnd 5 hψ5 1 = ⟨0, hψ5⟩ := by
    apply Fin.ext; dsimp only
    have hval := coe_assignedSliceFin_val (0 : ℝ) 96 hψ5 ((1 : ℤ) : ℝ)
    have hrhs : clampedSliceInt 0 96 5 (FloatingPoint.roundEven ((1 : ℤ) : ℝ) : ℝ) = 0 := by
      rw [FloatingPoint.roundEven_intCast]
      exact clampedSliceInt_eq_of_mem_Ico (by norm_num) hψ5
        ⟨by rw [sliceWidth_def]; norm_num, by rw [sliceWidth_def]; norm_num⟩
    rw [hrhs] at hval
    have hval' : (((assignedSliceFin sliceFeasibilityInstance.horizonStart
        sliceFeasibilityInstance.horizonEnd 5 hψ5 1).val : ℕ) : ℤ) = 0 := by
      simpa [sliceFeasibilityInstance] using hval
    omega
  have htab5_01 : slicedTravelEntry sliceFeasibilityInstance 5 (some 0) (some 1) ⟨0, hψ5⟩ =
      23 / 10 := by
    have hmid : sliceMidpoint sliceFeasibilityInstance.horizonStart
        sliceFeasibilityInstance.horizonEnd 5 0 = 48 / 5 := by
      simp [sliceFeasibilityInstance]; norm_num
    rw [slicedTravelEntry_def, hmid]
    change speedIntegralArrival (twoZoneSpeed 1 4 10) 8 (48 / 5) - 48 / 5 = 23 / 10
    rw [speedIntegralArrival_twoZoneSpeed (by norm_num) (by norm_num) 10 (by norm_num),
      twoZoneArrivalFormula_def]; norm_num
  have heval5_false : evalSlicedSchedule? sliceFeasibilityInstance 5 hψ5 falseCoarseSchedule =
      some (0, 43 / 10) := by
    rw [heval_pair 5 hψ5 ⟨0, hψ5⟩ (23 / 10) hsl5_1 htab5_01 (by norm_num) (by norm_num)
      (by convert hsup33 using 1; norm_num)]; norm_num
  have hsl96_1 : assignedSliceFin sliceFeasibilityInstance.horizonStart
      sliceFeasibilityInstance.horizonEnd 96 hψ96 1 = ⟨1, by decide⟩ := by
    have h1 : ((1 : ℤ) : ℝ) = (0 : ℝ) + ((1 : ℕ) : ℝ) * sliceWidth 0 96 96 := by
      rw [sliceWidth_def]; norm_num
    simpa [sliceFeasibilityInstance] using
      (assignedSliceFin_internal_boundary_int (h₀ := 0) (h₁ := 96) (ψ := 96) (k := 1) (m := 1)
        (by norm_num) (by decide) (by decide) h1).1
  have htab96_01 : slicedTravelEntry sliceFeasibilityInstance 96 (some 0) (some 1)
      ⟨1, by decide⟩ = 8 := by
    have hmid : sliceMidpoint sliceFeasibilityInstance.horizonStart
        sliceFeasibilityInstance.horizonEnd 96 1 = 3 / 2 := by
      simp [sliceFeasibilityInstance]; norm_num
    rw [slicedTravelEntry_def, hmid]
    change speedIntegralArrival (twoZoneSpeed 1 4 10) 8 (3 / 2) - 3 / 2 = 8
    rw [speedIntegralArrival_twoZoneSpeed (by norm_num) (by norm_num) 10 (by norm_num),
      twoZoneArrivalFormula_def]; norm_num
  have heval96_false : evalSlicedSchedule? sliceFeasibilityInstance 96 hψ96 falseCoarseSchedule =
      some (2, 10) := by
    rw [heval_pair 96 hψ96 ⟨1, by decide⟩ 8 hsl96_1 htab96_01 (by norm_num) (by norm_num)
      (by convert hsup9 using 1; norm_num)]; norm_num
  have heval5_true := evalSlicedSchedule?_trueFineSchedule hψ5
  have heval96_true := evalSlicedSchedule?_trueFineSchedule hψ96
  rcases checkerScheduleDuration_trueFineSchedule with ⟨hchk_true, hdur_true⟩
  refine ⟨hwf, hfifo, hcont,
    ⟨isTier1Feasible_falseCoarseSchedule, by rw [heval5_false]; rfl⟩,
    ⟨isTier1Feasible_trueFineSchedule, by rw [heval5_true]; rfl⟩,
    heval5_false, heval5_true, Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, by norm_num⟩),
    not_isCheckerFeasibleSchedule_falseCoarseSchedule, rfl,
    ⟨isTier1Feasible_falseCoarseSchedule, by rw [heval96_false]; rfl⟩,
    ⟨isTier1Feasible_trueFineSchedule, by rw [heval96_true]; rfl⟩,
    heval96_false, heval96_true, Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by norm_num)),
    hchk_true, ?_⟩
  rw [hdur_true, finalSqueezedGap_some]
  exact squeezedGap_lt_one (by norm_num) hzRef

/-- Recursive worst-case propagated arrival-time error bound over `m` remaining customer visits
when each arc arrival is `K`-Lipschitz and each frozen-slice lookup incurs error at most `δ`. -/
def propagatedErrorBound (K δ : ℝ) : ℕ → ℝ → ℝ
  | 0, E => K * E + δ
  | m + 1, E => max (K * E + δ) (propagatedErrorBound K δ m (K * E + δ))
/-- Base step of `propagatedErrorBound`. -/
@[simp, grind =]
theorem propagatedErrorBound_zero (K δ E : ℝ) : propagatedErrorBound K δ 0 E = K * E + δ := rfl
/-- Inductive step of `propagatedErrorBound`. -/
@[simp, grind =]
theorem propagatedErrorBound_succ (K δ : ℝ) (m : ℕ) (E : ℝ) :
    propagatedErrorBound K δ (m + 1) E =
      max (K * E + δ) (propagatedErrorBound K δ m (K * E + δ)) := rfl

/-- Positive homogeneity of `propagatedErrorBound` in `(δ, E)`. -/
theorem propagatedErrorBound_mul (K : ℝ) {c : ℝ} (hc : 0 ≤ c) (δ : ℝ) (m : ℕ) (E : ℝ) :
    propagatedErrorBound K (c * δ) m (c * E) = c * propagatedErrorBound K δ m E := by
  induction m generalizing E with
  | zero => simp [propagatedErrorBound]; ring
  | succ m ih =>
    simp only [propagatedErrorBound_succ]
    rw [show K * (c * E) + c * δ = c * (K * E + δ) by ring, ih (K * E + δ),
      mul_max_of_nonneg _ _ hc]

/-- Monotonicity of `propagatedErrorBound` in `(δ, E)` for `0 ≤ K`. -/
theorem propagatedErrorBound_mono {K : ℝ} (hK : 0 ≤ K) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (m : ℕ)
    {E₁ E₂ : ℝ} (hE : E₁ ≤ E₂) :
    propagatedErrorBound K δ₁ m E₁ ≤ propagatedErrorBound K δ₂ m E₂ := by
  induction m generalizing E₁ E₂ with
  | zero => simp only [propagatedErrorBound_zero]; nlinarith
  | succ m ih =>
    simp only [propagatedErrorBound_succ]; exact max_le_max (by nlinarith) (ih (by nlinarith))

/-- Strict time-window slack `ε` along a Tier-2 sliced route propagation from `(prev, curDep)`,
ensuring every visited customer and depot return has `slicedArrival + ε ≤ windowLate` and stays in
`[horizonStart, horizonEnd]` with `InSupportedHorizon`. -/
def HasSlicedRouteSlack {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ) (ε : ℝ) :
    Option (Fin n) → ℝ → List (Fin n) → Prop
  | prev, curDep, [] =>
    curDep ∈ Set.Icc inst.horizonStart inst.horizonEnd ∧
      InSupportedHorizon inst.horizonStart inst.horizonEnd curDep ∧
      slicedArcArrival inst ψ hψ prev none curDep + ε ≤ inst.windowLate none
  | prev, curDep, c :: rest =>
    curDep ∈ Set.Icc inst.horizonStart inst.horizonEnd ∧
      InSupportedHorizon inst.horizonStart inst.horizonEnd curDep ∧
      let arr := slicedArcArrival inst ψ hψ prev (some c) curDep
      arr + ε ≤ inst.windowLate (some c) ∧
        HasSlicedRouteSlack inst ψ hψ ε (some c)
          (max arr (inst.windowEarly (some c)) + inst.serviceTime (some c)) rest
/-- Base depot-return clause of `HasSlicedRouteSlack`. -/
@[simp, grind =]
theorem hasSlicedRouteSlack_nil {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ) (ε : ℝ)
    (prev : Option (Fin n)) (curDep : ℝ) :
    HasSlicedRouteSlack inst ψ hψ ε prev curDep [] ↔
      curDep ∈ Set.Icc inst.horizonStart inst.horizonEnd ∧
        InSupportedHorizon inst.horizonStart inst.horizonEnd curDep ∧
        slicedArcArrival inst ψ hψ prev none curDep + ε ≤ inst.windowLate none := Iff.rfl
/-- Recursive customer clause of `HasSlicedRouteSlack`. -/
@[simp, grind =]
theorem hasSlicedRouteSlack_cons {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ) (ε : ℝ)
    (prev : Option (Fin n)) (curDep : ℝ) (c : Fin n) (rest : List (Fin n)) :
    HasSlicedRouteSlack inst ψ hψ ε prev curDep (c :: rest) ↔
      curDep ∈ Set.Icc inst.horizonStart inst.horizonEnd ∧
        InSupportedHorizon inst.horizonStart inst.horizonEnd curDep ∧
        slicedArcArrival inst ψ hψ prev (some c) curDep + ε ≤ inst.windowLate (some c) ∧
        HasSlicedRouteSlack inst ψ hψ ε (some c)
          (max (slicedArcArrival inst ψ hψ prev (some c) curDep) (inst.windowEarly (some c)) +
            inst.serviceTime (some c)) rest := Iff.rfl

/-- Integer-alignment predicate along a Tier-2 sliced route propagation: every propagated departure
lies on the integer grid (`(roundEven curDep : ℝ) = curDep`), eliminating the `1 / 2` integer
rounding shift and leaving pure `O(1 / ψ)` slice-width error. -/
def IsIntAlignedSlicedRoute {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ) :
    Option (Fin n) → ℝ → List (Fin n) → Prop
  | _, curDep, [] => (FloatingPoint.roundEven curDep : ℝ) = curDep
  | prev, curDep, c :: rest =>
    (FloatingPoint.roundEven curDep : ℝ) = curDep ∧
      let arr := slicedArcArrival inst ψ hψ prev (some c) curDep
      IsIntAlignedSlicedRoute inst ψ hψ (some c)
        (max arr (inst.windowEarly (some c)) + inst.serviceTime (some c)) rest
/-- Base clause of `IsIntAlignedSlicedRoute`. -/
@[simp, grind =]
theorem isIntAlignedSlicedRoute_nil {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ)
    (prev : Option (Fin n)) (curDep : ℝ) :
    IsIntAlignedSlicedRoute inst ψ hψ prev curDep [] ↔
      (FloatingPoint.roundEven curDep : ℝ) = curDep := Iff.rfl
/-- Recursive customer clause of `IsIntAlignedSlicedRoute`. -/
@[simp, grind =]
theorem isIntAlignedSlicedRoute_cons {n : ℕ} (inst : TDVRPTWInstance n) (ψ : ℕ) (hψ : 0 < ψ)
    (prev : Option (Fin n)) (curDep : ℝ) (c : Fin n) (rest : List (Fin n)) :
    IsIntAlignedSlicedRoute inst ψ hψ prev curDep (c :: rest) ↔
      (FloatingPoint.roundEven curDep : ℝ) = curDep ∧
        IsIntAlignedSlicedRoute inst ψ hψ (some c)
          (max (slicedArcArrival inst ψ hψ prev (some c) curDep) (inst.windowEarly (some c)) +
            inst.serviceTime (some c)) rest := Iff.rfl

private theorem abs_max_sub_max_le (x₁ x₂ a : ℝ) : |max x₁ a - max x₂ a| ≤ |x₁ - x₂| := by
  rcases le_total x₁ a with h1 | h1 <;> rcases le_total x₂ a with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
  · rw [max_eq_right h1, max_eq_left h2, abs_le]
    exact ⟨by linarith [le_abs_self (x₁ - x₂), neg_le_abs (x₁ - x₂)],
      by linarith [le_abs_self (x₁ - x₂), neg_le_abs (x₁ - x₂)]⟩
  · rw [max_eq_left h1, max_eq_right h2, abs_le]
    exact ⟨by linarith [le_abs_self (x₁ - x₂), neg_le_abs (x₁ - x₂)],
      by linarith [le_abs_self (x₁ - x₂), neg_le_abs (x₁ - x₂)]⟩
  · rw [max_eq_left h1, max_eq_left h2]

private theorem propagateClients_zero_lateness_of_arc_error {n : ℕ} {inst : TDVRPTWInstance n}
    {ψ : ℕ} (hψ : 0 < ψ) {K : NNReal} (hK : ∀ u v, LipschitzWith K (inst.arrival u v)) {δ ε : ℝ}
    (hδ : 0 ≤ δ) (P : Option (Fin n) → ℝ → List (Fin n) → Prop)
    (hP_nil : ∀ prev cur, P prev cur [] →
      |slicedArcArrival inst ψ hψ prev none cur - inst.arrival prev none cur| ≤ δ)
    (hP_cons : ∀ prev cur c rest, P prev cur (c :: rest) →
      |slicedArcArrival inst ψ hψ prev (some c) cur - inst.arrival prev (some c) cur| ≤ δ ∧
        P (some c)
          (max (slicedArcArrival inst ψ hψ prev (some c) cur) (inst.windowEarly (some c)) +
            inst.serviceTime (some c)) rest) :
    ∀ (clients : List (Fin n)) (prev : Option (Fin n)) (curExact curSliced E : ℝ),
      0 ≤ E → |curExact - curSliced| ≤ E → P prev curSliced clients →
      HasSlicedRouteSlack inst ψ hψ ε prev curSliced clients →
      propagatedErrorBound (K : ℝ) δ clients.length E ≤ ε →
      (∃ ret, propagateSlicedClients? inst ψ hψ prev curSliced clients = some (ret, 0)) ∧
        (propagateClients inst prev curExact clients).2 = 0 := by
  intro clients
  induction clients with
  | nil =>
    intro prev curExact curSliced E hE hdiff hP ⟨_, hin, hslack⟩ hbound
    simp only [List.length_nil, propagatedErrorBound_zero] at hbound
    have hKE_nn : 0 ≤ (K : ℝ) * E + δ := add_nonneg (mul_nonneg (NNReal.coe_nonneg K) hE) hδ
    have hstep1 : |inst.arrival prev none curExact - inst.arrival prev none curSliced| ≤
        (K : ℝ) * E := by
      have hd := (hK prev none).dist_le_mul curExact curSliced
      rw [Real.dist_eq, Real.dist_eq] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left hdiff (NNReal.coe_nonneg K))
    have hstep2 := hP_nil prev curSliced hP
    have harr_abs : |inst.arrival prev none curExact -
        slicedArcArrival inst ψ hψ prev none curSliced| ≤ (K : ℝ) * E + δ := by
      have htri := abs_sub_le (inst.arrival prev none curExact) (inst.arrival prev none curSliced)
        (slicedArcArrival inst ψ hψ prev none curSliced)
      rw [abs_sub_comm (inst.arrival prev none curSliced)] at htri; linarith
    have hlateS : max (0 : ℝ)
        (slicedArcArrival inst ψ hψ prev none curSliced - inst.windowLate none) = 0 :=
      max_eq_left (by linarith)
    refine ⟨⟨slicedArcArrival inst ψ hψ prev none curSliced, ?_⟩, ?_⟩
    · simp only [propagateSlicedClients?_nil,
        slicedArcArrival?_of_inSupportedHorizon _ _ hψ _ _ hin, Option.map_some, hlateS]
    · simp only [propagateClients_nil]
      exact max_eq_left (by linarith [le_abs_self (inst.arrival prev none curExact -
        slicedArcArrival inst ψ hψ prev none curSliced)])
  | cons c rest ih =>
    intro prev curExact curSliced E hE hdiff hP ⟨_, hin, hslack_c, hrest_slack⟩ hbound
    rcases hP_cons prev curSliced c rest hP with ⟨hstep2, hP_rest⟩
    simp only [List.length_cons, propagatedErrorBound_succ] at hbound
    have hKE_nn : 0 ≤ (K : ℝ) * E + δ := add_nonneg (mul_nonneg (NNReal.coe_nonneg K) hE) hδ
    have hbound1 : (K : ℝ) * E + δ ≤ ε := le_trans (le_max_left _ _) hbound
    have hbound2 : propagatedErrorBound (K : ℝ) δ rest.length ((K : ℝ) * E + δ) ≤ ε :=
      le_trans (le_max_right _ _) hbound
    have hstep1 : |inst.arrival prev (some c) curExact - inst.arrival prev (some c) curSliced| ≤
        (K : ℝ) * E := by
      have hd := (hK prev (some c)).dist_le_mul curExact curSliced
      rw [Real.dist_eq, Real.dist_eq] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left hdiff (NNReal.coe_nonneg K))
    have harr_abs : |inst.arrival prev (some c) curExact -
        slicedArcArrival inst ψ hψ prev (some c) curSliced| ≤ (K : ℝ) * E + δ := by
      have htri := abs_sub_le (inst.arrival prev (some c) curExact)
        (inst.arrival prev (some c) curSliced) (slicedArcArrival inst ψ hψ prev (some c) curSliced)
      rw [abs_sub_comm (inst.arrival prev (some c) curSliced)] at htri; linarith
    set arrS := slicedArcArrival inst ψ hψ prev (some c) curSliced
    set arrE := inst.arrival prev (some c) curExact
    have hnext_diff : |(max arrE (inst.windowEarly (some c)) + inst.serviceTime (some c)) -
        (max arrS (inst.windowEarly (some c)) + inst.serviceTime (some c))| ≤
        (K : ℝ) * E + δ := by
      rw [add_sub_add_right_eq_sub]; exact (abs_max_sub_max_le arrE arrS _).trans harr_abs
    rcases ih (some c) (max arrE (inst.windowEarly (some c)) + inst.serviceTime (some c))
        (max arrS (inst.windowEarly (some c)) + inst.serviceTime (some c)) ((K : ℝ) * E + δ)
        hKE_nn hnext_diff hP_rest hrest_slack hbound2 with ⟨⟨ret, hret⟩, hexact_rest⟩
    have hlateS : max 0 (arrS - inst.windowLate (some c)) = 0 := max_eq_left (by linarith)
    have hlateE : max 0 (arrE - inst.windowLate (some c)) = 0 :=
      max_eq_left (by linarith [le_abs_self (arrE - arrS)])
    refine ⟨⟨ret, ?_⟩, ?_⟩
    · simp only [propagateSlicedClients?_cons,
        slicedArcArrival?_of_inSupportedHorizon _ _ hψ _ _ hin]
      change (propagateSlicedClients? inst ψ hψ (some c)
        (max arrS (inst.windowEarly (some c)) + inst.serviceTime (some c)) rest).map
        (fun res ↦ (res.1, max 0 (arrS - inst.windowLate (some c)) + res.2)) = some (ret, 0)
      rw [hret, hlateS]; simp
    · simp only [propagateClients_cons]
      change max 0 (arrE - inst.windowLate (some c)) +
        (propagateClients inst (some c)
          (max arrE (inst.windowEarly (some c)) + inst.serviceTime (some c)) rest).2 = 0
      rw [hlateE, hexact_rest, add_zero]

private theorem evalSlicedSchedule?_isSome_of_forall {n : ℕ} {inst : TDVRPTWInstance n} {ψ : ℕ}
    (hψ : 0 < ψ) {S : List (List (Fin n) × ℝ)}
    (hall : ∀ r ∈ S, ∃ v, evalSlicedRoute? inst ψ hψ r.1 r.2 = some v) :
    (evalSlicedSchedule? inst ψ hψ S).isSome := by
  induction S with
  | nil => rfl
  | cons r rest ih =>
    rcases hall r List.mem_cons_self with ⟨v, hv⟩
    have hrest := ih fun x hx ↦ hall x (List.mem_cons_of_mem r hx)
    rw [Option.isSome_iff_exists] at hrest ⊢
    rcases hrest with ⟨acc, hacc⟩
    exact ⟨(v.1 + acc.1, v.2 + acc.2), by simp [evalSlicedSchedule?_cons, hv, hacc]⟩

/-- **General cumulative Lipschitz soundness theorem**: if a Tier-1/Tier-2 structurally feasible
schedule `S` has time-window slack `ε` along every non-empty route exceeding the cumulative
propagated rounding-and-discretization error bound, then `S` is an accepted zero-lateness Tier-2
schedule AND `S.map Prod.fst` is genuinely checker-feasible under the original continuous
travel-time functions (`IsCheckerFeasibleSchedule`). -/
theorem isCheckerFeasibleSchedule_of_sliced_slack {n : ℕ} {inst : TDVRPTWInstance n} {ψ : ℕ}
    (hh : inst.horizonStart < inst.horizonEnd) (hψ : 0 < ψ) {K L : NNReal}
    (hK : ∀ u v, LipschitzWith K (inst.arrival u v))
    (hL : ∀ u v, LipschitzOnWith L (travelTimeOfArrival (inst.arrival u v))
      (Set.Icc inst.horizonStart inst.horizonEnd))
    {S : List (List (Fin n) × ℝ)} (hfeas : IsTier1FeasibleSchedule inst S) {ε : ℝ}
    (hslack : ∀ r ∈ S, ∀ c rest, r.1 = c :: rest →
      HasSlicedRouteSlack inst ψ hψ ε none r.2 (c :: rest) ∧
        propagatedErrorBound (K : ℝ)
          ((L : ℝ) * ((1 + sliceWidth inst.horizonStart inst.horizonEnd ψ) / 2))
          (c :: rest).length 0 ≤ ε) :
    IsTier2AcceptedMove inst ψ hψ S ∧ totalScheduleLateness inst S = 0 ∧
      IsCheckerFeasibleSchedule inst (S.map Prod.fst) := by
  have hδ_nn : 0 ≤ (L : ℝ) * ((1 + sliceWidth inst.horizonStart inst.horizonEnd ψ) / 2) :=
    mul_nonneg (NNReal.coe_nonneg L) (by linarith [sliceWidth_pos hh hψ])
  have hall : ∀ r ∈ S, (∃ d, evalSlicedRoute? inst ψ hψ r.1 r.2 = some (0, d)) ∧
      routeLateness inst r.1 r.2 = 0 := by
    intro r hr; cases hcl : r.1 with
    | nil => exact ⟨⟨0, by simp⟩, by simp⟩
    | cons c rest =>
      rcases hslack r hr c rest hcl with ⟨hsl, hbd⟩
      rcases propagateClients_zero_lateness_of_arc_error hψ hK hδ_nn
        (HasSlicedRouteSlack inst ψ hψ ε)
        (fun prev cur ⟨hIcc, hin, _⟩ ↦
          abs_slicedArcArrival_sub_arrival_le hh hψ (hL prev none) hIcc hin)
        (fun prev cur c' rest' ⟨hIcc, hin, _, hrest⟩ ↦
          ⟨abs_slicedArcArrival_sub_arrival_le hh hψ (hL prev (some c')) hIcc hin, hrest⟩)
        (c :: rest) none r.2 r.2 0 le_rfl (by simp) hsl hsl hbd with ⟨⟨ret, hret⟩, hexact⟩
      exact ⟨⟨ret - r.2, by simp [evalSlicedRoute?_def, hret]⟩,
        by simpa [routeLateness_def, evalRoute_def] using hexact⟩
  have hsched_some := evalSlicedSchedule?_isSome_of_forall hψ fun r hr ↦ by
    rcases (hall r hr).1 with ⟨d, hd⟩; exact ⟨(0, d), hd⟩
  have hzero : totalScheduleLateness inst S = 0 :=
    totalScheduleLateness_eq_zero_iff.mpr fun r hr ↦ (hall r hr).2
  exact ⟨⟨hfeas, hsched_some⟩, hzero, isCheckerFeasibleSchedule_of_tier1_zero_lateness hfeas hzero⟩

private theorem propagatedErrorBound_mono_length {K : ℝ} (hK : 0 ≤ K) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) :
    propagatedErrorBound K 1 m₁ 0 ≤ propagatedErrorBound K 1 m₂ 0 := by
  induction hm with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact ih.trans ((propagatedErrorBound_mono hK le_rfl m (by linarith)).trans (le_max_right _ _))

/-- Explicit `ψ`-independent Lipschitz error numerator `C = L * (h₁ - h₀) / 2 * A_M` governing the
`C / ψ` cumulative discretization error on an integer-aligned route of at most `M` customers. -/
noncomputable def routeDiscretizationErrorConst {n : ℕ} (inst : TDVRPTWInstance n)
    (K L : NNReal) (M : ℕ) : ℝ :=
  (L : ℝ) * (inst.horizonEnd - inst.horizonStart) / 2 * propagatedErrorBound (K : ℝ) 1 M 0
/-- Unfolding equation for `routeDiscretizationErrorConst`. -/
theorem routeDiscretizationErrorConst_def {n : ℕ} (inst : TDVRPTWInstance n) (K L : NNReal)
    (M : ℕ) :
    routeDiscretizationErrorConst inst K L M =
      (L : ℝ) * (inst.horizonEnd - inst.horizonStart) / 2 *
        propagatedErrorBound (K : ℝ) 1 M 0 := rfl

/-- **Asymptotic `C / ψ` Lipschitz checker-feasibility theorem**: for any strict time-window slack
`ε > 0`, there exists a threshold `Ψ : ℕ` (`0 < Ψ`) such that for all slice counts `ψ ≥ Ψ`, every
integer-aligned Tier-2 schedule `S` with route length bounded by `M` and sliced time-window slack
`ε` is an accepted zero-lateness Tier-2 move AND is guaranteed to be `IsCheckerFeasibleSchedule`
under the original continuous travel-time functions. -/
theorem exists_slice_threshold_isCheckerFeasibleSchedule_of_slack {n : ℕ}
    {inst : TDVRPTWInstance n} (hh : inst.horizonStart < inst.horizonEnd) (K L : NNReal)
    (hK : ∀ u v, LipschitzWith K (inst.arrival u v))
    (hL : ∀ u v, LipschitzOnWith L (travelTimeOfArrival (inst.arrival u v))
      (Set.Icc inst.horizonStart inst.horizonEnd))
    (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ψ : ℕ) (hΨ : 0 < Ψ), ∀ (ψ : ℕ) (hψ : Ψ ≤ ψ) (S : List (List (Fin n) × ℝ)),
      IsTier1FeasibleSchedule inst S → (∀ r ∈ S, r.1.length ≤ M) →
      (∀ r ∈ S, ∀ c rest, r.1 = c :: rest →
        IsIntAlignedSlicedRoute inst ψ (lt_of_lt_of_le hΨ hψ) none r.2 (c :: rest) ∧
          HasSlicedRouteSlack inst ψ (lt_of_lt_of_le hΨ hψ) ε none r.2 (c :: rest)) →
      IsTier2AcceptedMove inst ψ (lt_of_lt_of_le hΨ hψ) S ∧
        IsCheckerFeasibleSchedule inst (S.map Prod.fst) := by
  set C := routeDiscretizationErrorConst inst K L M
  refine ⟨⌈C / ε⌉₊ + 1, Nat.succ_pos _, fun ψ hψ_ge S hfeas hlen hslack ↦ ?_⟩
  have hψ : 0 < ψ := lt_of_lt_of_le (Nat.succ_pos _) hψ_ge
  have hC_div : C / (ψ : ℝ) ≤ ε := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hψ)]
    have hle_psi : (⌈C / ε⌉₊ : ℝ) ≤ (ψ : ℝ) := by exact_mod_cast le_trans (Nat.le_succ _) hψ_ge
    have hmul := mul_le_mul_of_nonneg_right ((Nat.le_ceil (C / ε)).trans hle_psi) hε.le
    rwa [div_mul_cancel₀ _ hε.ne', mul_comm] at hmul
  set δ := (L : ℝ) * (inst.horizonEnd - inst.horizonStart) / (2 * (ψ : ℝ))
  have hδ_nn : 0 ≤ δ :=
    div_nonneg (mul_nonneg (NNReal.coe_nonneg L) (sub_pos.mpr hh).le) (by positivity)
  have hall : ∀ r ∈ S, (∃ d, evalSlicedRoute? inst ψ hψ r.1 r.2 = some (0, d)) ∧
      routeLateness inst r.1 r.2 = 0 := by
    intro r hr; cases hcl : r.1 with
    | nil => exact ⟨⟨0, by simp⟩, by simp⟩
    | cons c rest =>
      rcases hslack r hr c rest hcl with ⟨hint, hsl⟩
      have hbd : propagatedErrorBound (K : ℝ) δ (c :: rest).length 0 ≤ ε := by
        have hm_le : (c :: rest).length ≤ M := hcl ▸ hlen r hr
        have hhom := propagatedErrorBound_mul (K : ℝ) hδ_nn 1 (c :: rest).length 0
        rw [mul_one, mul_zero] at hhom; rw [hhom]
        calc
          δ * propagatedErrorBound (K : ℝ) 1 (c :: rest).length 0
            ≤ δ * propagatedErrorBound (K : ℝ) 1 M 0 :=
              mul_le_mul_of_nonneg_left
                (propagatedErrorBound_mono_length (NNReal.coe_nonneg K) hm_le) hδ_nn
          _ = C / (ψ : ℝ) := by dsimp only [δ, C, routeDiscretizationErrorConst]; ring
          _ ≤ ε := hC_div
      rcases propagateClients_zero_lateness_of_arc_error hψ hK hδ_nn
        (fun prev cur cl ↦ IsIntAlignedSlicedRoute inst ψ hψ prev cur cl ∧
          HasSlicedRouteSlack inst ψ hψ ε prev cur cl)
        (fun prev cur ⟨hint_cur, hIcc, _, _⟩ ↦ by
          set m : ℤ := FloatingPoint.roundEven cur; have hm : (m : ℝ) = cur := hint_cur
          rw [← hm]; exact abs_slicedArrival_sub_arrival_le_of_int hh hψ (hL prev none)
            (hm.symm ▸ hIcc))
        (fun prev cur c' rest' ⟨⟨hint_cur, hint_rest⟩, hIcc, _, _, hsl_rest⟩ ↦ by
          refine ⟨?_, hint_rest, hsl_rest⟩
          set m : ℤ := FloatingPoint.roundEven cur; have hm : (m : ℝ) = cur := hint_cur
          rw [← hm]; exact abs_slicedArrival_sub_arrival_le_of_int hh hψ (hL prev (some c'))
            (hm.symm ▸ hIcc))
        (c :: rest) none r.2 r.2 0 le_rfl (by simp) ⟨hint, hsl⟩ hsl hbd with ⟨⟨ret, hret⟩, hexact⟩
      exact ⟨⟨ret - r.2, by simp [evalSlicedRoute?_def, hret]⟩,
        by simpa [routeLateness_def, evalRoute_def] using hexact⟩
  have hsched_some := evalSlicedSchedule?_isSome_of_forall hψ fun r hr ↦ by
    rcases (hall r hr).1 with ⟨d, hd⟩; exact ⟨(0, d), hd⟩
  have hzero : totalScheduleLateness inst S = 0 :=
    totalScheduleLateness_eq_zero_iff.mpr fun r hr ↦ (hall r hr).2
  exact ⟨⟨hfeas, hsched_some⟩, isCheckerFeasibleSchedule_of_tier1_zero_lateness hfeas hzero⟩

/-- Joint intended-domain non-vacuity witness: `sliceFeasibilityInstance` and `trueFineSchedule`
jointly inhabit all hypotheses of `exists_slice_threshold_isCheckerFeasibleSchedule_of_slack`
(`LipschitzWith 4` arrivals, `LipschitzOnWith 5` travel times, integer alignment, and strict slack
`ε = 1 > 0` for every `ψ > 0`). -/
theorem nonvacuous_lipschitz_soundness_sliceFeasibilityInstance {ψ : ℕ} (hψ : 0 < ψ) :
    (∀ u v, LipschitzWith 4 (sliceFeasibilityInstance.arrival u v)) ∧
      (∀ u v, LipschitzOnWith 5 (travelTimeOfArrival (sliceFeasibilityInstance.arrival u v))
        (Set.Icc sliceFeasibilityInstance.horizonStart sliceFeasibilityInstance.horizonEnd)) ∧
      IsTier1FeasibleSchedule sliceFeasibilityInstance trueFineSchedule ∧
      (∀ r ∈ trueFineSchedule, r.1.length ≤ 1) ∧
      ∀ r ∈ trueFineSchedule, ∀ c rest, r.1 = c :: rest →
        IsIntAlignedSlicedRoute sliceFeasibilityInstance ψ hψ none r.2 (c :: rest) ∧
          HasSlicedRouteSlack sliceFeasibilityInstance ψ hψ 1 none r.2 (c :: rest) := by
  refine ⟨lipschitzWith_sliceFeasibilityInstance, fun u v ↦
      (((lipschitzWith_sliceFeasibilityInstance u v).sub LipschitzWith.id).weaken
        (by norm_num)).lipschitzOnWith,
    isTier1Feasible_trueFineSchedule, by decide, ?_⟩
  intro r hr c rest hcl
  simp only [trueFineSchedule, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp only [List.cons.injEq] at hcl <;> rcases hcl with ⟨rfl, rfl⟩
  · simp [slicedArcArrival_def, sliceFeasibilityInstance]; norm_num
  · have hr6 : FloatingPoint.roundEven (6 : ℝ) = 6 := by
      simpa using FloatingPoint.roundEven_intCast 6
    simp only [isIntAlignedSlicedRoute_cons, isIntAlignedSlicedRoute_nil,
      hasSlicedRouteSlack_cons, hasSlicedRouteSlack_nil, slicedArcArrival_def,
      slicedTravelEntry_apply, sliceFeasibilityInstance]
    norm_num [hr6]

end Papers.arxiv_2608_10079
