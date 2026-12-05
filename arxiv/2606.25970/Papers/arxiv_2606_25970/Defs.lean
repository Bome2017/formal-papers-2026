module

/- Source paper attribution (adapted work):
   Adapted from: Siqiao Li, Mahnam Saeednia, Patrick Stokkink,
   "Dominance-Based Feasibility Inference for Packing-Constrained Pickup and Delivery Problems",
   arXiv:2606.25970 (2026), https://arxiv.org/abs/2606.25970.
   Copyright (c) 2026 Siqiao Li, Mahnam Saeednia, Patrick Stokkink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Prod
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Foundations for Packing-Constrained Pickup and Delivery (`arXiv:2606.25970`)

Geometric, combinatorial, and constraint-programming foundations for the pickup and delivery
problem with two-dimensional packing constraints (2P-PDP) in `PackingPDP`.

## Main declarations

- **Geometry**: `RectItem`, `RectBin`, `Placement` (`area`, `maxSide`, `IsNonneg`, `IsPositive`,
  `rotIndicator`, `effWidth`, `effLength`, `region`, `openRegion`, `toRectBin`, `shift`,
  `FitsInBin`, `FitsInRect`, `NonOverlapping`, `RearAccessibleOver`).
- **CP feasibility & area bounds**: `IsGeomFeasibleOn`, `SatisfiesNR`, `RespectsFixed`,
  `IsPartialCPFeasibleOn`, `IsCPFeasibleOn`, `sum_area_le_of_isGeomFeasibleOn`,
  `sum_area_le_of_fitsInRect`.
- **2P-PDP routes, SOPPs & NDPAs**: `PDPInstance`, `PDPInstance.IsWellFormed`, `routeArcs`,
  `routeDistance`, `StartsAndEndsAtDepot`, `ServesRequestsOnce`, `WithinDistanceLimit`,
  `IsRoutingFeasible`, `IsFleetRoutingFeasible`, `pickupPos`, `deliveryPos`, `onboardAt`,
  `IsPickupPos`, `IsDeliveryPos`, `IsNDPAIndex`, `soppAt`, `soppPickupSeq`, `nrpRel`, `nrdRel`,
  `ndpaIndices`, `orderedNDPAIndices`, `IsRoutePackingPlan`, `IsRoutePackingFeasible`,
  `IsSOPPPackingPlan`, `IsSOPPPackingFeasible`.
- **Non-vacuity witness**: `witnessInstance`, `witnessRoute`, `witnessPlacements`, `witnessPlan`,
  `witnessInstance_isWellFormed`, `witnessRoute_isRoutingFeasible`, `witness_ndpaIndices_eq`,
  `witnessPlan_isRoutePackingPlan`, `witness_sopp_feasible_at_ndpas`.

## Source correspondence

- `1main.tex` `\label{sec:problem}`: `PDPInstance`, `PDPInstance.IsWellFormed`, `routeArcs`,
  `routeDistance`, `StartsAndEndsAtDepot`, `ServesRequestsOnce`, `WithinDistanceLimit`,
  `IsRoutingFeasible`, `IsFleetRoutingFeasible`, `IsRoutePackingPlan`, `IsRoutePackingFeasible`.
- `1main.tex` `\label{sec:alg_ver_sopp}`:
  `onboardAt`, `IsPickupPos`, `IsDeliveryPos`, `IsNDPAIndex`, `soppAt`, `soppPickupSeq`,
  `nrpRel`, `nrdRel`, `ndpaIndices`, `orderedNDPAIndices`, `IsSOPPPackingPlan`,
  `IsSOPPPackingFeasible`.
- `2appendix.tex` `\label{sec:app_exa}` (Table `\label{tab:notation_opp}`, Eqs.
  `\eqref{eq:cp_boundary_x}`–`\eqref{eq:cp_fix_pos}`): `RectItem`, `RectBin`, `Placement`,
  `Placement.rotIndicator`, `Placement.effWidth`, `Placement.effLength`, `Placement.FitsInBin`,
  `Placement.FitsInRect`, `Placement.NonOverlapping`, `Placement.RearAccessibleOver`,
  `IsGeomFeasibleOn`, `SatisfiesNR`, `RespectsFixed`, `IsPartialCPFeasibleOn`, `IsCPFeasibleOn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace PackingPDP

/-! ### 1. Rectangular Items, Bins, and Placements -/

/-- A two-dimensional rectangular item characterized by its original width and length. -/
@[ext] structure RectItem where
  /-- Original width along the x-axis when unrotated. -/
  width : ℝ
  /-- Original length along the y-axis when unrotated. -/
  length : ℝ

/-- Area of a rectangular item. -/
def RectItem.area (r : RectItem) : ℝ := r.width * r.length
theorem RectItem.area_def (r : RectItem) : r.area = r.width * r.length := rfl
/-- Maximum side length of a rectangular item. -/
def RectItem.maxSide (r : RectItem) : ℝ := max r.width r.length
theorem RectItem.maxSide_def (r : RectItem) : r.maxSide = max r.width r.length := rfl
/-- Nonnegativity predicate for a rectangular item's dimensions. -/
def RectItem.IsNonneg (r : RectItem) : Prop := 0 ≤ r.width ∧ 0 ≤ r.length
theorem RectItem.isNonneg_def (r : RectItem) : r.IsNonneg = (0 ≤ r.width ∧ 0 ≤ r.length) := rfl
@[simp, grind =] theorem RectItem.isNonneg_iff {r : RectItem} :
    r.IsNonneg ↔ 0 ≤ r.width ∧ 0 ≤ r.length := Iff.rfl
/-- Strict positivity predicate for a rectangular item's dimensions. -/
def RectItem.IsPositive (r : RectItem) : Prop := 0 < r.width ∧ 0 < r.length
theorem RectItem.isPositive_def (r : RectItem) :
    r.IsPositive = (0 < r.width ∧ 0 < r.length) := rfl
@[simp, grind =] theorem RectItem.isPositive_iff {r : RectItem} :
    r.IsPositive ↔ 0 < r.width ∧ 0 < r.length := Iff.rfl
/-- Positive dimensions imply nonnegative dimensions. -/
theorem RectItem.IsPositive.isNonneg {r : RectItem} (hr : r.IsPositive) : r.IsNonneg :=
  ⟨hr.1.le, hr.2.le⟩
/-- Area of a nonnegative rectangular item is nonnegative. -/
theorem RectItem.IsNonneg.area_nonneg {r : RectItem} (hr : r.IsNonneg) : 0 ≤ r.area :=
  mul_nonneg hr.1 hr.2
/-- Area of a positive rectangular item is strictly positive. -/
theorem RectItem.IsPositive.area_pos {r : RectItem} (hr : r.IsPositive) : 0 < r.area :=
  mul_pos hr.1 hr.2

/-- A two-dimensional rectangular container (vehicle trunk or reference bin). -/
@[ext] structure RectBin where
  /-- Width of the rectangular bin along the x-axis. -/
  width : ℝ
  /-- Length of the rectangular bin along the y-axis. -/
  length : ℝ

/-- Area of a rectangular bin. -/
def RectBin.area (B : RectBin) : ℝ := B.width * B.length
theorem RectBin.area_def (B : RectBin) : B.area = B.width * B.length := rfl
/-- Maximum side length of a rectangular bin. -/
def RectBin.maxSide (B : RectBin) : ℝ := max B.width B.length
theorem RectBin.maxSide_def (B : RectBin) : B.maxSide = max B.width B.length := rfl
/-- Nonnegativity predicate for a rectangular bin's dimensions. -/
def RectBin.IsNonneg (B : RectBin) : Prop := 0 ≤ B.width ∧ 0 ≤ B.length
theorem RectBin.isNonneg_def (B : RectBin) : B.IsNonneg = (0 ≤ B.width ∧ 0 ≤ B.length) := rfl
@[simp, grind =] theorem RectBin.isNonneg_iff {B : RectBin} :
    B.IsNonneg ↔ 0 ≤ B.width ∧ 0 ≤ B.length := Iff.rfl
/-- Closed rectangular region `[0, B.width] × [0, B.length]` in `ℝ × ℝ` occupied by bin `B`. -/
def RectBin.region (B : RectBin) : Set (ℝ × ℝ) := Set.Icc 0 B.width ×ˢ Set.Icc 0 B.length
theorem RectBin.region_def (B : RectBin) :
    B.region = Set.Icc 0 B.width ×ˢ Set.Icc 0 B.length := rfl
@[simp, grind =] theorem RectBin.mem_region_iff {B : RectBin} {pt : ℝ × ℝ} :
    pt ∈ B.region ↔ (0 ≤ pt.1 ∧ pt.1 ≤ B.width) ∧ (0 ≤ pt.2 ∧ pt.2 ≤ B.length) := Iff.rfl

/-- Placement of a rectangular item: front-left corner `(x, y)` and `90°` rotation flag. -/
@[ext] structure Placement where
  /-- x-coordinate of the front-left corner. -/
  x : ℝ
  /-- y-coordinate of the front-left corner (larger `y` is closer to rear). -/
  y : ℝ
  /-- Whether the item is rotated by `90°` (`false` = unrotated, `true` = rotated). -/
  rotated : Bool

/-- Real-valued binary rotation indicator `ξ ∈ {0, 1}` corresponding to `p.rotated`. -/
def Placement.rotIndicator (p : Placement) : ℝ := if p.rotated then 1 else 0
theorem Placement.rotIndicator_def (p : Placement) :
    p.rotIndicator = if p.rotated then 1 else 0 := rfl
@[simp] theorem Placement.rotIndicator_false (x y : ℝ) :
    ({ x := x, y := y, rotated := false } : Placement).rotIndicator = 0 := rfl
@[simp] theorem Placement.rotIndicator_true (x y : ℝ) :
    ({ x := x, y := y, rotated := true } : Placement).rotIndicator = 1 := rfl
/-- Effective width `\bar{w}` of item `it` under placement `p`. -/
def Placement.effWidth (p : Placement) (it : RectItem) : ℝ :=
  if p.rotated then it.length else it.width
theorem Placement.effWidth_def (p : Placement) (it : RectItem) :
    p.effWidth it = if p.rotated then it.length else it.width := rfl
@[simp] theorem Placement.effWidth_false (x y : ℝ) (it : RectItem) :
    ({ x := x, y := y, rotated := false } : Placement).effWidth it = it.width := rfl
@[simp] theorem Placement.effWidth_true (x y : ℝ) (it : RectItem) :
    ({ x := x, y := y, rotated := true } : Placement).effWidth it = it.length := rfl
/-- Effective length `\bar{l}` of item `it` under placement `p`. -/
def Placement.effLength (p : Placement) (it : RectItem) : ℝ :=
  if p.rotated then it.width else it.length
theorem Placement.effLength_def (p : Placement) (it : RectItem) :
    p.effLength it = if p.rotated then it.width else it.length := rfl
@[simp] theorem Placement.effLength_false (x y : ℝ) (it : RectItem) :
    ({ x := x, y := y, rotated := false } : Placement).effLength it = it.length := rfl
@[simp] theorem Placement.effLength_true (x y : ℝ) (it : RectItem) :
    ({ x := x, y := y, rotated := true } : Placement).effLength it = it.width := rfl

/-- Algebraic CP rotation formula for effective width. -/
theorem Placement.effWidth_eq_rotIndicator (p : Placement) (it : RectItem) :
    p.effWidth it = (1 - p.rotIndicator) * it.width + p.rotIndicator * it.length := by
  cases h : p.rotated <;> simp [effWidth_def, rotIndicator_def, h]
/-- Algebraic CP rotation formula for effective length. -/
theorem Placement.effLength_eq_rotIndicator (p : Placement) (it : RectItem) :
    p.effLength it = (1 - p.rotIndicator) * it.length + p.rotIndicator * it.width := by
  cases h : p.rotated <;> simp [effLength_def, rotIndicator_def, h]
/-- Rotation preserves item area. -/
@[simp] theorem Placement.effWidth_mul_effLength (p : Placement) (it : RectItem) :
    p.effWidth it * p.effLength it = it.area := by
  cases h : p.rotated <;> simp [effWidth_def, effLength_def, RectItem.area_def, h, mul_comm]
/-- Rotation preserves maximum side length. -/
@[simp] theorem Placement.max_effWidth_effLength (p : Placement) (it : RectItem) :
    max (p.effWidth it) (p.effLength it) = it.maxSide := by
  cases h : p.rotated <;> simp [effWidth_def, effLength_def, RectItem.maxSide_def, h, max_comm]
/-- Effective width is nonnegative for nonnegative items. -/
theorem Placement.effWidth_nonneg (p : Placement) {it : RectItem} (hit : it.IsNonneg) :
    0 ≤ p.effWidth it := by cases h : p.rotated <;> simp [effWidth_def, h, hit.1, hit.2]
/-- Effective length is nonnegative for nonnegative items. -/
theorem Placement.effLength_nonneg (p : Placement) {it : RectItem} (hit : it.IsNonneg) :
    0 ≤ p.effLength it := by cases h : p.rotated <;> simp [effLength_def, h, hit.1, hit.2]
/-- Effective width is positive for positive items. -/
theorem Placement.effWidth_pos (p : Placement) {it : RectItem} (hit : it.IsPositive) :
    0 < p.effWidth it := by cases h : p.rotated <;> simp [effWidth_def, h, hit.1, hit.2]
/-- Effective length is positive for positive items. -/
theorem Placement.effLength_pos (p : Placement) {it : RectItem} (hit : it.IsPositive) :
    0 < p.effLength it := by cases h : p.rotated <;> simp [effLength_def, h, hit.1, hit.2]

/-- Closed rectangular region in `ℝ × ℝ` occupied by item `it` at placement `p`. -/
def Placement.region (p : Placement) (it : RectItem) : Set (ℝ × ℝ) :=
  Set.Icc p.x (p.x + p.effWidth it) ×ˢ Set.Icc p.y (p.y + p.effLength it)
theorem Placement.region_def (p : Placement) (it : RectItem) :
    p.region it = Set.Icc p.x (p.x + p.effWidth it) ×ˢ Set.Icc p.y (p.y + p.effLength it) := rfl
@[simp, grind =] theorem Placement.mem_region_iff {p : Placement} {it : RectItem} {pt : ℝ × ℝ} :
    pt ∈ p.region it ↔ (p.x ≤ pt.1 ∧ pt.1 ≤ p.x + p.effWidth it) ∧
      (p.y ≤ pt.2 ∧ pt.2 ≤ p.y + p.effLength it) := Iff.rfl
/-- Open rectangular interior in `ℝ × ℝ` occupied by item `it` at placement `p`. -/
def Placement.openRegion (p : Placement) (it : RectItem) : Set (ℝ × ℝ) :=
  Set.Ioo p.x (p.x + p.effWidth it) ×ˢ Set.Ioo p.y (p.y + p.effLength it)
theorem Placement.openRegion_def (p : Placement) (it : RectItem) :
    p.openRegion it = Set.Ioo p.x (p.x + p.effWidth it) ×ˢ Set.Ioo p.y (p.y + p.effLength it) :=
  rfl
@[simp, grind =] theorem Placement.mem_openRegion_iff {p : Placement} {it : RectItem}
    {pt : ℝ × ℝ} :
    pt ∈ p.openRegion it ↔ (p.x < pt.1 ∧ pt.1 < p.x + p.effWidth it) ∧
      (p.y < pt.2 ∧ pt.2 < p.y + p.effLength it) := Iff.rfl
/-- The open region of a placement is contained in its closed region. -/
theorem Placement.openRegion_subset_region (p : Placement) (it : RectItem) :
    p.openRegion it ⊆ p.region it :=
  Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self

/-- Reference bin induced by the effective dimensions of item `it` at placement `p`. -/
def Placement.toRectBin (p : Placement) (it : RectItem) : RectBin := ⟨p.effWidth it, p.effLength it⟩
theorem Placement.toRectBin_def (p : Placement) (it : RectItem) :
    p.toRectBin it = ⟨p.effWidth it, p.effLength it⟩ := rfl
@[simp] theorem Placement.toRectBin_width (p : Placement) (it : RectItem) :
    (p.toRectBin it).width = p.effWidth it := rfl
@[simp] theorem Placement.toRectBin_length (p : Placement) (it : RectItem) :
    (p.toRectBin it).length = p.effLength it := rfl
@[simp] theorem Placement.toRectBin_area (p : Placement) (it : RectItem) :
    (p.toRectBin it).area = it.area := by simp [toRectBin_def, RectBin.area_def]
@[simp] theorem Placement.toRectBin_maxSide (p : Placement) (it : RectItem) :
    (p.toRectBin it).maxSide = it.maxSide := by simp [toRectBin_def, RectBin.maxSide_def]
/-- A nonnegative item yields a nonnegative reference bin via `toRectBin`. -/
theorem Placement.toRectBin_isNonneg (p : Placement) {it : RectItem} (hit : it.IsNonneg) :
    (p.toRectBin it).IsNonneg := ⟨p.effWidth_nonneg hit, p.effLength_nonneg hit⟩

/-- Coordinate translation of placement `p` by `(dx, dy)`, preserving rotation. -/
def Placement.shift (dx dy : ℝ) (p : Placement) : Placement := ⟨p.x + dx, p.y + dy, p.rotated⟩
theorem Placement.shift_def (dx dy : ℝ) (p : Placement) :
    p.shift dx dy = ⟨p.x + dx, p.y + dy, p.rotated⟩ := rfl
@[simp] theorem Placement.shift_x (dx dy : ℝ) (p : Placement) : (p.shift dx dy).x = p.x + dx := rfl
@[simp] theorem Placement.shift_y (dx dy : ℝ) (p : Placement) : (p.shift dx dy).y = p.y + dy := rfl
@[simp] theorem Placement.shift_rotated (dx dy : ℝ) (p : Placement) :
    (p.shift dx dy).rotated = p.rotated := rfl
@[simp] theorem Placement.shift_effWidth (dx dy : ℝ) (p : Placement) (it : RectItem) :
    (p.shift dx dy).effWidth it = p.effWidth it := rfl
@[simp] theorem Placement.shift_effLength (dx dy : ℝ) (p : Placement) (it : RectItem) :
    (p.shift dx dy).effLength it = p.effLength it := rfl
@[simp] theorem Placement.shift_zero (p : Placement) : p.shift 0 0 = p := by ext <;> simp
@[simp] theorem Placement.shift_shift (dx₁ dy₁ dx₂ dy₂ : ℝ) (p : Placement) :
    (p.shift dx₁ dy₁).shift dx₂ dy₂ = p.shift (dx₁ + dx₂) (dy₁ + dy₂) := by
  ext <;> simp [add_assoc]

/-- Bin boundary containment predicate for item `it` at placement `p` inside bin `B`. -/
def Placement.FitsInBin (p : Placement) (it : RectItem) (B : RectBin) : Prop :=
  0 ≤ p.x ∧ 0 ≤ p.y ∧ p.x + p.effWidth it ≤ B.width ∧ p.y + p.effLength it ≤ B.length
theorem Placement.fitsInBin_def (p : Placement) (it : RectItem) (B : RectBin) :
    p.FitsInBin it B =
      (0 ≤ p.x ∧ 0 ≤ p.y ∧ p.x + p.effWidth it ≤ B.width ∧ p.y + p.effLength it ≤ B.length) :=
  rfl
@[simp, grind =] theorem Placement.fitsInBin_iff {p : Placement} {it : RectItem} {B : RectBin} :
    p.FitsInBin it B ↔
      0 ≤ p.x ∧ 0 ≤ p.y ∧ p.x + p.effWidth it ≤ B.width ∧ p.y + p.effLength it ≤ B.length :=
  Iff.rfl

private lemma rect_sub_iff_endpoints {x₀ y₀ w l ax bx ay by_ : ℝ} (hw : 0 ≤ w) (hl : 0 ≤ l) :
    (Set.Icc x₀ (x₀ + w) ×ˢ Set.Icc y₀ (y₀ + l) ⊆ Set.Icc ax bx ×ˢ Set.Icc ay by_) ↔
      ax ≤ x₀ ∧ ay ≤ y₀ ∧ x₀ + w ≤ bx ∧ y₀ + l ≤ by_ := by
  refine ⟨fun hsub ↦ ?_, fun ⟨h1, h2, h3, h4⟩ ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩ ↦
    ⟨⟨h1.trans hu1, hu2.trans h3⟩, ⟨h2.trans hv1, hv2.trans h4⟩⟩⟩
  have h0 := hsub (show (x₀, y₀) ∈ Set.Icc x₀ (x₀ + w) ×ˢ Set.Icc y₀ (y₀ + l) from
    ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩)
  have h1 := hsub (show (x₀ + w, y₀ + l) ∈ Set.Icc x₀ (x₀ + w) ×ˢ Set.Icc y₀ (y₀ + l) from
    ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩)
  exact ⟨h0.1.1, h0.2.1, h1.1.2, h1.2.2⟩

/-- For a nonnegative item, bin boundary containment equals `p.region it ⊆ B.region`. -/
theorem Placement.fitsInBin_iff_region_subset {p : Placement} {it : RectItem} {B : RectBin}
    (hit : it.IsNonneg) : p.FitsInBin it B ↔ p.region it ⊆ B.region :=
  (rect_sub_iff_endpoints (p.effWidth_nonneg hit) (p.effLength_nonneg hit)).symm
/-- Containment of a nonnegative item inside bin `B` implies `B` has nonnegative dimensions. -/
theorem Placement.FitsInBin.bin_isNonneg {p : Placement} {it : RectItem} {B : RectBin}
    (hit : it.IsNonneg) (hfit : p.FitsInBin it B) : B.IsNonneg := by
  have hw := p.effWidth_nonneg hit; have hl := p.effLength_nonneg hit
  exact ⟨by linarith [hfit.1, hfit.2.2.1], by linarith [hfit.2.1, hfit.2.2.2]⟩
/-- A nonnegative item fitting inside bin `B` has area at most `B.area`. -/
theorem Placement.FitsInBin.area_le {p : Placement} {it : RectItem} {B : RectBin}
    (hit : it.IsNonneg) (hfit : p.FitsInBin it B) : it.area ≤ B.area := by
  have hw0 := p.effWidth_nonneg hit; have hl0 := p.effLength_nonneg hit
  have hwB : p.effWidth it ≤ B.width := by linarith [hfit.1, hfit.2.2.1]
  have hlB : p.effLength it ≤ B.length := by linarith [hfit.2.1, hfit.2.2.2]
  rw [← p.effWidth_mul_effLength it, RectBin.area_def]
  exact mul_le_mul hwB hlB hl0 (hw0.trans hwB)
/-- Any item fitting inside bin `B` has maximum side length at most `B.maxSide`. -/
theorem Placement.FitsInBin.maxSide_le {p : Placement} {it : RectItem} {B : RectBin}
    (hfit : p.FitsInBin it B) : it.maxSide ≤ B.maxSide := by
  rw [← p.max_effWidth_effLength it, RectBin.maxSide_def]
  exact max_le_max (by linarith [hfit.1, hfit.2.2.1]) (by linarith [hfit.2.1, hfit.2.2.2])

/-- Sub-rectangle containment: piece `it` at `p` fits inside reference item `binIt` at `q`. -/
def Placement.FitsInRect (p : Placement) (it : RectItem) (q : Placement) (binIt : RectItem) :
    Prop :=
  q.x ≤ p.x ∧ q.y ≤ p.y ∧
    p.x + p.effWidth it ≤ q.x + q.effWidth binIt ∧
    p.y + p.effLength it ≤ q.y + q.effLength binIt
theorem Placement.fitsInRect_def (p : Placement) (it : RectItem) (q : Placement)
    (binIt : RectItem) :
    p.FitsInRect it q binIt = (q.x ≤ p.x ∧ q.y ≤ p.y ∧
      p.x + p.effWidth it ≤ q.x + q.effWidth binIt ∧
      p.y + p.effLength it ≤ q.y + q.effLength binIt) := rfl
@[simp, grind =] theorem Placement.fitsInRect_iff {p : Placement} {it : RectItem} {q : Placement}
    {binIt : RectItem} :
    p.FitsInRect it q binIt ↔ q.x ≤ p.x ∧ q.y ≤ p.y ∧
      p.x + p.effWidth it ≤ q.x + q.effWidth binIt ∧
      p.y + p.effLength it ≤ q.y + q.effLength binIt := Iff.rfl

/-- Sub-rectangle containment equals shifted bin containment in `q.toRectBin binIt`. -/
theorem Placement.fitsInRect_iff_shift_fitsInBin (p : Placement) (it : RectItem)
    (q : Placement) (binIt : RectItem) :
    p.FitsInRect it q binIt ↔ (p.shift (-q.x) (-q.y)).FitsInBin it (q.toRectBin binIt) := by
  simp only [fitsInRect_iff, fitsInBin_iff, shift_x, shift_y, shift_effWidth, shift_effLength,
    toRectBin_width, toRectBin_length]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
/-- For a nonnegative item, sub-rectangle containment equals `p.region it ⊆ q.region binIt`. -/
theorem Placement.fitsInRect_iff_region_subset {p : Placement} {it : RectItem} {q : Placement}
    {binIt : RectItem} (hit : it.IsNonneg) :
    p.FitsInRect it q binIt ↔ p.region it ⊆ q.region binIt :=
  (rect_sub_iff_endpoints (p.effWidth_nonneg hit) (p.effLength_nonneg hit)).symm
/-- Sub-rectangle containment inside a bin-contained reference placement yields bin containment. -/
theorem Placement.FitsInRect.fitsInBin {p : Placement} {it : RectItem} {q : Placement}
    {binIt : RectItem} {B : RectBin} (hpq : p.FitsInRect it q binIt)
    (hqB : q.FitsInBin binIt B) : p.FitsInBin it B := by
  obtain ⟨h1, h2, h3, h4⟩ := hpq; obtain ⟨h5, h6, h7, h8⟩ := hqB
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
/-- Transitivity of sub-rectangle containment. -/
theorem Placement.FitsInRect.trans {p : Placement} {it : RectItem} {q : Placement}
    {binIt : RectItem} {r : Placement} {rIt : RectItem} (hpq : p.FitsInRect it q binIt)
    (hqr : q.FitsInRect binIt r rIt) : p.FitsInRect it r rIt := by
  obtain ⟨h1, h2, h3, h4⟩ := hpq; obtain ⟨h5, h6, h7, h8⟩ := hqr
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
/-- Translation invariance of sub-rectangle containment. -/
theorem Placement.FitsInRect.shift_iff (dx dy : ℝ) (p : Placement) (it : RectItem)
    (q : Placement) (binIt : RectItem) :
    (p.shift dx dy).FitsInRect it (q.shift dx dy) binIt ↔ p.FitsInRect it q binIt := by
  simp only [fitsInRect_iff, shift_x, shift_y, shift_effWidth, shift_effLength]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
/-- A nonnegative item fitting inside a reference rectangle has area at most `binIt.area`. -/
theorem Placement.FitsInRect.area_le {p : Placement} {it : RectItem} {q : Placement}
    {binIt : RectItem} (hit : it.IsNonneg) (hpq : p.FitsInRect it q binIt) :
    it.area ≤ binIt.area := by
  simpa using ((p.fitsInRect_iff_shift_fitsInBin it q binIt).mp hpq).area_le hit
/-- Any item fitting inside a reference rectangle has maximum side at most `binIt.maxSide`. -/
theorem Placement.FitsInRect.maxSide_le {p : Placement} {it : RectItem} {q : Placement}
    {binIt : RectItem} (hpq : p.FitsInRect it q binIt) : it.maxSide ≤ binIt.maxSide := by
  simpa using ((p.fitsInRect_iff_shift_fitsInBin it q binIt).mp hpq).maxSide_le

/-- Non-overlap predicate (P1) between placed items `(p₁, it₁)` and `(p₂, it₂)`. -/
def Placement.NonOverlapping (p₁ : Placement) (it₁ : RectItem) (p₂ : Placement)
    (it₂ : RectItem) : Prop :=
  p₁.x + p₁.effWidth it₁ ≤ p₂.x ∨ p₂.x + p₂.effWidth it₂ ≤ p₁.x ∨
    p₁.y + p₁.effLength it₁ ≤ p₂.y ∨ p₂.y + p₂.effLength it₂ ≤ p₁.y
theorem Placement.nonOverlapping_def (p₁ : Placement) (it₁ : RectItem) (p₂ : Placement)
    (it₂ : RectItem) :
    p₁.NonOverlapping it₁ p₂ it₂ =
      (p₁.x + p₁.effWidth it₁ ≤ p₂.x ∨ p₂.x + p₂.effWidth it₂ ≤ p₁.x ∨
        p₁.y + p₁.effLength it₁ ≤ p₂.y ∨ p₂.y + p₂.effLength it₂ ≤ p₁.y) := rfl
@[simp, grind =] theorem Placement.nonOverlapping_iff {p₁ : Placement} {it₁ : RectItem}
    {p₂ : Placement} {it₂ : RectItem} :
    p₁.NonOverlapping it₁ p₂ it₂ ↔
      p₁.x + p₁.effWidth it₁ ≤ p₂.x ∨ p₂.x + p₂.effWidth it₂ ≤ p₁.x ∨
        p₁.y + p₁.effLength it₁ ≤ p₂.y ∨ p₂.y + p₂.effLength it₂ ≤ p₁.y := Iff.rfl

/-- Symmetry of `Placement.NonOverlapping`. -/
theorem Placement.NonOverlapping.symm {p₁ : Placement} {it₁ : RectItem} {p₂ : Placement}
    {it₂ : RectItem} (h : p₁.NonOverlapping it₁ p₂ it₂) : p₂.NonOverlapping it₂ p₁ it₁ := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))
/-- Commutativity of `Placement.NonOverlapping`. -/
theorem Placement.nonOverlapping_comm (p₁ : Placement) (it₁ : RectItem) (p₂ : Placement)
    (it₂ : RectItem) : p₁.NonOverlapping it₁ p₂ it₂ ↔ p₂.NonOverlapping it₂ p₁ it₁ :=
  ⟨NonOverlapping.symm, NonOverlapping.symm⟩
/-- Translation invariance of `Placement.NonOverlapping`. -/
theorem Placement.NonOverlapping.shift_iff (dx dy : ℝ) (p₁ : Placement) (it₁ : RectItem)
    (p₂ : Placement) (it₂ : RectItem) :
    (p₁.shift dx dy).NonOverlapping it₁ (p₂.shift dx dy) it₂ ↔
      p₁.NonOverlapping it₁ p₂ it₂ := by
  simp only [nonOverlapping_iff, shift_x, shift_y, shift_effWidth, shift_effLength]
  constructor <;> rintro (h | h | h | h) <;>
    (first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) |
      exact Or.inr (Or.inr (Or.inl (by linarith))) | exact Or.inr (Or.inr (Or.inr (by linarith))))
/-- Items embedded inside non-overlapping reference rectangles are non-overlapping. -/
theorem Placement.NonOverlapping.of_fitsInRect {p₁ : Placement} {it₁ : RectItem}
    {p₂ : Placement} {it₂ : RectItem} {q₁ : Placement} {bin₁ : RectItem} {q₂ : Placement}
    {bin₂ : RectItem} (h₁ : p₁.FitsInRect it₁ q₁ bin₁) (h₂ : p₂.FitsInRect it₂ q₂ bin₂)
    (hq : q₁.NonOverlapping bin₁ q₂ bin₂) : p₁.NonOverlapping it₁ p₂ it₂ := by
  rcases hq with h | h | h | h
  · exact Or.inl (by linarith [h₁.2.2.1, h₂.1])
  · exact Or.inr (Or.inl (by linarith [h₂.2.2.1, h₁.1]))
  · exact Or.inr (Or.inr (Or.inl (by linarith [h₁.2.2.2, h₂.2.1])))
  · exact Or.inr (Or.inr (Or.inr (by linarith [h₂.2.2.2, h₁.2.1])))
/-- For positive items, non-overlap is equivalent to disjointness of their open regions. -/
theorem Placement.nonOverlapping_iff_disjoint_openRegion {p₁ : Placement} {it₁ : RectItem}
    {p₂ : Placement} {it₂ : RectItem} (hit₁ : it₁.IsPositive) (hit₂ : it₂.IsPositive) :
    p₁.NonOverlapping it₁ p₂ it₂ ↔ Disjoint (p₁.openRegion it₁) (p₂.openRegion it₂) := by
  constructor
  · intro hnov; rw [Set.disjoint_left]
    rintro ⟨u, v⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩
    rcases hnov with h | h | h | h <;> linarith
  · intro hdisj; by_contra hnot
    simp only [nonOverlapping_iff] at hnot; push Not at hnot; obtain ⟨h1, h2, h3, h4⟩ := hnot
    have hw₁ := p₁.effWidth_pos hit₁; have hl₁ := p₁.effLength_pos hit₁
    have hw₂ := p₂.effWidth_pos hit₂; have hl₂ := p₂.effLength_pos hit₂
    let ax := max p₁.x p₂.x; let bx := min (p₁.x + p₁.effWidth it₁) (p₂.x + p₂.effWidth it₂)
    let ay := max p₁.y p₂.y; let by_ := min (p₁.y + p₁.effLength it₁) (p₂.y + p₂.effLength it₂)
    have hux : ax < bx := by
      simp only [ax, bx, lt_min_iff, max_lt_iff]; exact ⟨⟨by linarith, h1⟩, ⟨h2, by linarith⟩⟩
    have hvy : ay < by_ := by
      simp only [ay, by_, lt_min_iff, max_lt_iff]; exact ⟨⟨by linarith, h3⟩, ⟨h4, by linarith⟩⟩
    have hax1 : p₁.x ≤ ax := le_max_left _ _; have hax2 : p₂.x ≤ ax := le_max_right _ _
    have hbx1 : bx ≤ p₁.x + p₁.effWidth it₁ := min_le_left _ _
    have hbx2 : bx ≤ p₂.x + p₂.effWidth it₂ := min_le_right _ _
    have hay1 : p₁.y ≤ ay := le_max_left _ _; have hay2 : p₂.y ≤ ay := le_max_right _ _
    have hby1 : by_ ≤ p₁.y + p₁.effLength it₁ := min_le_left _ _
    have hby2 : by_ ≤ p₂.y + p₂.effLength it₂ := min_le_right _ _
    have hp₁ : ((ax + bx) / 2, (ay + by_) / 2) ∈ p₁.openRegion it₁ :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hp₂ : ((ax + bx) / 2, (ay + by_) / 2) ∈ p₂.openRegion it₂ :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact Set.disjoint_left.mp hdisj hp₁ hp₂

/-- Rear-end accessibility (P3a): `(p, it)` is accessible from the rear (`+y`) past `(p', it')`. -/
def Placement.RearAccessibleOver (p : Placement) (it : RectItem) (p' : Placement)
    (it' : RectItem) : Prop :=
  p.x + p.effWidth it ≤ p'.x ∨ p'.x + p'.effWidth it' ≤ p.x ∨ p'.y + p'.effLength it' ≤ p.y
theorem Placement.rearAccessibleOver_def (p : Placement) (it : RectItem) (p' : Placement)
    (it' : RectItem) :
    p.RearAccessibleOver it p' it' = (p.x + p.effWidth it ≤ p'.x ∨
      p'.x + p'.effWidth it' ≤ p.x ∨ p'.y + p'.effLength it' ≤ p.y) := rfl
@[simp, grind =] theorem Placement.rearAccessibleOver_iff {p : Placement} {it : RectItem}
    {p' : Placement} {it' : RectItem} :
    p.RearAccessibleOver it p' it' ↔ p.x + p.effWidth it ≤ p'.x ∨
      p'.x + p'.effWidth it' ≤ p.x ∨ p'.y + p'.effLength it' ≤ p.y := Iff.rfl
/-- Rear-end accessibility implies non-overlap. -/
theorem Placement.RearAccessibleOver.nonOverlapping {p : Placement} {it : RectItem}
    {p' : Placement} {it' : RectItem} (h : p.RearAccessibleOver it p' it') :
    p.NonOverlapping it p' it' := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))
/-- Translation invariance of `Placement.RearAccessibleOver`. -/
theorem Placement.RearAccessibleOver.shift_iff (dx dy : ℝ) (p : Placement) (it : RectItem)
    (p' : Placement) (it' : RectItem) :
    (p.shift dx dy).RearAccessibleOver it (p'.shift dx dy) it' ↔
      p.RearAccessibleOver it p' it' := by
  simp only [rearAccessibleOver_iff, shift_x, shift_y, shift_effWidth, shift_effLength]
  constructor <;> rintro (h | h | h) <;>
    (first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) |
      exact Or.inr (Or.inr (by linarith)))
/-- Rear-end accessibility is inherited through embeddings into reference rectangles. -/
theorem Placement.RearAccessibleOver.of_fitsInRect {p : Placement} {it : RectItem}
    {p' : Placement} {it' : RectItem} {q₁ : Placement} {bin₁ : RectItem} {q₂ : Placement}
    {bin₂ : RectItem} (h₁ : p.FitsInRect it q₁ bin₁) (h₂ : p'.FitsInRect it' q₂ bin₂)
    (hq : q₁.RearAccessibleOver bin₁ q₂ bin₂) : p.RearAccessibleOver it p' it' := by
  rcases hq with h | h | h
  · exact Or.inl (by linarith [h₁.2.2.1, h₂.1])
  · exact Or.inr (Or.inl (by linarith [h₂.2.2.1, h₁.1]))
  · exact Or.inr (Or.inr (by linarith [h₂.2.2.2, h₁.2.1]))

/-! ### 2. Constraint Programming Packing Feasibility and Area Bounds -/

section CPFeasibility

variable {ι : Type*}

/-- Geometric feasibility (bin containment and pairwise non-overlap) of `π` on `J` in bin `B`. -/
def IsGeomFeasibleOn (B : RectBin) (item : ι → RectItem) (J : Finset ι)
    (π : ι → Placement) : Prop :=
  (∀ j ∈ J, (π j).FitsInBin (item j) B) ∧
    (∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → (π j).NonOverlapping (item j) (π j') (item j'))
theorem isGeomFeasibleOn_def (B : RectBin) (item : ι → RectItem) (J : Finset ι)
    (π : ι → Placement) : IsGeomFeasibleOn B item J π =
      ((∀ j ∈ J, (π j).FitsInBin (item j) B) ∧
        (∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → (π j).NonOverlapping (item j) (π j') (item j'))) := rfl
@[simp, grind =] theorem isGeomFeasibleOn_iff {B : RectBin} {item : ι → RectItem} {J : Finset ι}
    {π : ι → Placement} : IsGeomFeasibleOn B item J π ↔
      (∀ j ∈ J, (π j).FitsInBin (item j) B) ∧
        (∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → (π j).NonOverlapping (item j) (π j') (item j')) := Iff.rfl
/-- Subset monotonicity of `IsGeomFeasibleOn`. -/
theorem IsGeomFeasibleOn.mono_subset {B : RectBin} {item : ι → RectItem} {J J' : Finset ι}
    {π : ι → Placement} (hsub : J' ⊆ J) (h : IsGeomFeasibleOn B item J π) :
    IsGeomFeasibleOn B item J' π :=
  ⟨fun j hj ↦ h.1 j (hsub hj), fun j hj j' hj' hne ↦ h.2 j (hsub hj) j' (hsub hj') hne⟩
/-- Shifted geometric feasibility inside a placed reference rectangle `q.toRectBin binIt`. -/
theorem isGeomFeasibleOn_toRectBin_shift_iff {item : ι → RectItem} {J : Finset ι}
    {q : Placement} {binIt : RectItem} {π : ι → Placement} :
    IsGeomFeasibleOn (q.toRectBin binIt) item J (fun j ↦ (π j).shift (-q.x) (-q.y)) ↔
      (∀ j ∈ J, (π j).FitsInRect (item j) q binIt) ∧
        (∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → (π j).NonOverlapping (item j) (π j') (item j')) := by
  simp only [isGeomFeasibleOn_iff, Placement.fitsInRect_iff_shift_fitsInBin,
    Placement.NonOverlapping.shift_iff]

/-- No-relocation (rear-end accessibility) satisfaction with respect to precedence relation `θ`. -/
def SatisfiesNR (item : ι → RectItem) (J : Finset ι) (θ : ι → ι → Prop)
    (π : ι → Placement) : Prop :=
  ∀ j ∈ J, ∀ j' ∈ J, θ j j' → (π j).RearAccessibleOver (item j) (π j') (item j')
theorem satisfiesNR_def (item : ι → RectItem) (J : Finset ι) (θ : ι → ι → Prop)
    (π : ι → Placement) : SatisfiesNR item J θ π =
      (∀ j ∈ J, ∀ j' ∈ J, θ j j' → (π j).RearAccessibleOver (item j) (π j') (item j')) := rfl
@[simp, grind =] theorem satisfiesNR_iff {item : ι → RectItem} {J : Finset ι} {θ : ι → ι → Prop}
    {π : ι → Placement} : SatisfiesNR item J θ π ↔
      ∀ j ∈ J, ∀ j' ∈ J, θ j j' → (π j).RearAccessibleOver (item j) (π j') (item j') := Iff.rfl
/-- Subset monotonicity of `SatisfiesNR`. -/
theorem SatisfiesNR.mono_subset {item : ι → RectItem} {J J' : Finset ι} {θ : ι → ι → Prop}
    {π : ι → Placement} (hsub : J' ⊆ J) (h : SatisfiesNR item J θ π) :
    SatisfiesNR item J' θ π := fun j hj j' hj' hrel ↦ h j (hsub hj) j' (hsub hj') hrel
/-- Translation invariance of `SatisfiesNR`. -/
theorem satisfiesNR_shift_iff (dx dy : ℝ) (item : ι → RectItem) (J : Finset ι)
    (θ : ι → ι → Prop) (π : ι → Placement) :
    SatisfiesNR item J θ (fun j ↦ (π j).shift dx dy) ↔ SatisfiesNR item J θ π := by
  simp only [satisfiesNR_iff, Placement.RearAccessibleOver.shift_iff]

/-- Fixed-placement consistency (P3b) for inherited items in `Jfix`. -/
def RespectsFixed (J Jfix : Finset ι) (fixed π : ι → Placement) : Prop :=
  ∀ j ∈ J, j ∈ Jfix → π j = fixed j
theorem respectsFixed_def (J Jfix : Finset ι) (fixed π : ι → Placement) :
    RespectsFixed J Jfix fixed π = (∀ j ∈ J, j ∈ Jfix → π j = fixed j) := rfl
@[simp, grind =] theorem respectsFixed_iff {J Jfix : Finset ι} {fixed π : ι → Placement} :
    RespectsFixed J Jfix fixed π ↔ ∀ j ∈ J, j ∈ Jfix → π j = fixed j := Iff.rfl
/-- Subset monotonicity of `RespectsFixed`. -/
theorem RespectsFixed.mono_subset {J J' Jfix : Finset ι} {fixed π : ι → Placement}
    (hsub : J' ⊆ J) (h : RespectsFixed J Jfix fixed π) : RespectsFixed J' Jfix fixed π :=
  fun j hj hfix ↦ h j (hsub hj) hfix

/-- Partial CP packing feasibility enforcing geometric feasibility and one precedence order `θ`. -/
def IsPartialCPFeasibleOn (B : RectBin) (item : ι → RectItem) (J : Finset ι)
    (θ : ι → ι → Prop) (π : ι → Placement) : Prop :=
  IsGeomFeasibleOn B item J π ∧ SatisfiesNR item J θ π
theorem isPartialCPFeasibleOn_def (B : RectBin) (item : ι → RectItem) (J : Finset ι)
    (θ : ι → ι → Prop) (π : ι → Placement) : IsPartialCPFeasibleOn B item J θ π =
      (IsGeomFeasibleOn B item J π ∧ SatisfiesNR item J θ π) := rfl
@[simp, grind =] theorem isPartialCPFeasibleOn_iff {B : RectBin} {item : ι → RectItem}
    {J : Finset ι} {θ : ι → ι → Prop} {π : ι → Placement} :
    IsPartialCPFeasibleOn B item J θ π ↔
      IsGeomFeasibleOn B item J π ∧ SatisfiesNR item J θ π := Iff.rfl
/-- Subset monotonicity of `IsPartialCPFeasibleOn`. -/
theorem IsPartialCPFeasibleOn.mono_subset {B : RectBin} {item : ι → RectItem}
    {J J' : Finset ι} {θ : ι → ι → Prop} {π : ι → Placement} (hsub : J' ⊆ J)
    (h : IsPartialCPFeasibleOn B item J θ π) : IsPartialCPFeasibleOn B item J' θ π :=
  ⟨h.1.mono_subset hsub, h.2.mono_subset hsub⟩

/-- Full CP packing feasibility enforcing (P1)–(P3) for `θp`, `θd`, and fixed items `Jfix`. -/
def IsCPFeasibleOn (B : RectBin) (item : ι → RectItem) (J : Finset ι)
    (θp θd : ι → ι → Prop) (Jfix : Finset ι) (fixed π : ι → Placement) : Prop :=
  IsGeomFeasibleOn B item J π ∧
    SatisfiesNR item J θp π ∧ SatisfiesNR item J θd π ∧ RespectsFixed J Jfix fixed π
theorem isCPFeasibleOn_def (B : RectBin) (item : ι → RectItem) (J : Finset ι)
    (θp θd : ι → ι → Prop) (Jfix : Finset ι) (fixed π : ι → Placement) :
    IsCPFeasibleOn B item J θp θd Jfix fixed π = (IsGeomFeasibleOn B item J π ∧
      SatisfiesNR item J θp π ∧ SatisfiesNR item J θd π ∧ RespectsFixed J Jfix fixed π) := rfl
@[simp, grind =] theorem isCPFeasibleOn_iff {B : RectBin} {item : ι → RectItem} {J : Finset ι}
    {θp θd : ι → ι → Prop} {Jfix : Finset ι} {fixed π : ι → Placement} :
    IsCPFeasibleOn B item J θp θd Jfix fixed π ↔ IsGeomFeasibleOn B item J π ∧
      SatisfiesNR item J θp π ∧ SatisfiesNR item J θd π ∧ RespectsFixed J Jfix fixed π := Iff.rfl
/-- Subset monotonicity of `IsCPFeasibleOn`. -/
theorem IsCPFeasibleOn.mono_subset {B : RectBin} {item : ι → RectItem} {J J' : Finset ι}
    {θp θd : ι → ι → Prop} {Jfix : Finset ι} {fixed π : ι → Placement} (hsub : J' ⊆ J)
    (h : IsCPFeasibleOn B item J θp θd Jfix fixed π) :
    IsCPFeasibleOn B item J' θp θd Jfix fixed π :=
  ⟨h.1.mono_subset hsub, h.2.1.mono_subset hsub, h.2.2.1.mono_subset hsub,
    h.2.2.2.mono_subset hsub⟩

/-- Necessary area bound: total item area in a geometrically feasible packing is at most
`B.area`. -/
theorem sum_area_le_of_isGeomFeasibleOn {B : RectBin} {item : ι → RectItem} {J : Finset ι}
    {π : ι → Placement} (hfeas : IsGeomFeasibleOn B item J π)
    (hnonneg : ∀ j ∈ J, (item j).IsNonneg) (hBw : 0 ≤ B.width) (hBl : 0 ≤ B.length) :
    ∑ j ∈ J, (item j).area ≤ B.area := by
  classical
  let Jpos : Finset ι := J.filter fun j ↦ (item j).IsPositive
  have hsum_eq : ∑ j ∈ J, (item j).area = ∑ j ∈ Jpos, (item j).area := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases hpos : (item j).IsPositive
    · simp only [hpos, ↓reduceIte]
    · simp only [hpos, ↓reduceIte]
      have hnn := hnonneg j hj
      simp only [RectItem.isPositive_iff, not_and_or, not_lt] at hpos
      rcases hpos with hw | hl
      · simp [RectItem.area_def, le_antisymm hw hnn.1]
      · simp [RectItem.area_def, le_antisymm hl hnn.2]
  rw [hsum_eq]
  let Q : ι → Set (ℝ × ℝ) := fun j ↦ (π j).openRegion (item j)
  have hmeas : ∀ j ∈ Jpos, MeasurableSet (Q j) := fun _ _ ↦
    measurableSet_Ioo.prod measurableSet_Ioo
  have hpair : (Jpos : Set ι).PairwiseDisjoint Q := fun j hj j' hj' hne ↦
    (Placement.nonOverlapping_iff_disjoint_openRegion
      (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hj').2).mp
      (hfeas.2 j (Finset.mem_filter.mp hj).1 j' (Finset.mem_filter.mp hj').1 hne)
  have hsub : (⋃ j ∈ Jpos, Q j) ⊆ B.region := Set.iUnion₂_subset fun j hj ↦
    ((π j).openRegion_subset_region (item j)).trans
      ((Placement.fitsInBin_iff_region_subset
        (hnonneg j (Finset.mem_filter.mp hj).1)).mp (hfeas.1 j (Finset.mem_filter.mp hj).1))
  have hvolQ : ∀ j ∈ Jpos, MeasureTheory.volume (Q j) = ENNReal.ofReal ((item j).area) := by
    intro j hj
    have hw := (π j).effWidth_nonneg (Finset.mem_filter.mp hj).2.isNonneg
    rw [show Q j = (π j).openRegion (item j) from rfl, Placement.openRegion_def,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Ioo,
      Real.volume_Ioo, add_sub_cancel_left, add_sub_cancel_left, ← ENNReal.ofReal_mul hw,
      Placement.effWidth_mul_effLength]
  have hvolB : MeasureTheory.volume B.region = ENNReal.ofReal B.area := by
    rw [RectBin.region_def, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero, ← ENNReal.ofReal_mul hBw,
      RectBin.area_def]
  have hineq : ENNReal.ofReal (∑ j ∈ Jpos, (item j).area) ≤ ENNReal.ofReal B.area := by
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun j hj ↦ (hnonneg j (Finset.mem_filter.mp hj).1).area_nonneg), ← hvolB]
    calc
      ∑ j ∈ Jpos, ENNReal.ofReal ((item j).area) = ∑ j ∈ Jpos, MeasureTheory.volume (Q j) :=
        Finset.sum_congr rfl fun j hj ↦ (hvolQ j hj).symm
      _ = MeasureTheory.volume (⋃ j ∈ Jpos, Q j) :=
        (MeasureTheory.measure_biUnion_finset hpair hmeas).symm
      _ ≤ MeasureTheory.volume B.region := MeasureTheory.measure_mono hsub
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hBw hBl)).mp hineq

/-- Necessary area bound for pieces packed inside a reference bin placement `(q, binIt)`. -/
theorem sum_area_le_of_fitsInRect {item : ι → RectItem} {J : Finset ι} {q : Placement}
    {binIt : RectItem} {π : ι → Placement}
    (hfit : ∀ j ∈ J, (π j).FitsInRect (item j) q binIt)
    (hnov : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → (π j).NonOverlapping (item j) (π j') (item j'))
    (hnonneg : ∀ j ∈ J, (item j).IsNonneg) (hbin : binIt.IsNonneg) :
    ∑ j ∈ J, (item j).area ≤ binIt.area := by
  have hgeom := isGeomFeasibleOn_toRectBin_shift_iff.mpr ⟨hfit, hnov⟩
  have hqnn := q.toRectBin_isNonneg hbin
  simpa using sum_area_le_of_isGeomFeasibleOn hgeom hnonneg hqnn.1 hqnn.2

end CPFeasibility

/-! ### 3. 2P-PDP Instances, Routes, Onboard Sets, SOPPs, and NDPAs -/

/-- Instance of the pickup and delivery problem with two-dimensional packing constraints (2P-PDP).
-/
@[ext] structure PDPInstance (N R : Type*) where
  /-- Depot node from which vehicles depart and to which they return. -/
  depot : N
  /-- Pickup node `p_r` of each request `r`. -/
  pickupNode : R → N
  /-- Delivery node `d_r` of each request `r`. -/
  deliveryNode : R → N
  /-- Pairwise travel distance `τ_{n, n'}` between nodes. -/
  dist : N → N → ℝ
  /-- Rectangular item associated with each request `r`. -/
  item : R → RectItem
  /-- Identical rectangular vehicle trunk dimensions `(W, L)`. -/
  trunk : RectBin
  /-- Maximum route travel distance limit. -/
  maxDist : ℝ

section RoutesAndSOPPs

variable {N R : Type*}

/-- Well-formedness of a 2P-PDP instance: unique pickup/delivery nodes disjoint from depot. -/
def PDPInstance.IsWellFormed (inst : PDPInstance N R) : Prop :=
  Function.Injective inst.pickupNode ∧ Function.Injective inst.deliveryNode ∧
    (∀ r, inst.pickupNode r ≠ inst.depot) ∧ (∀ r, inst.deliveryNode r ≠ inst.depot) ∧
    (∀ r₁ r₂, inst.pickupNode r₁ ≠ inst.deliveryNode r₂)
theorem PDPInstance.isWellFormed_def (inst : PDPInstance N R) : inst.IsWellFormed =
    (Function.Injective inst.pickupNode ∧ Function.Injective inst.deliveryNode ∧
      (∀ r, inst.pickupNode r ≠ inst.depot) ∧ (∀ r, inst.deliveryNode r ≠ inst.depot) ∧
      (∀ r₁ r₂, inst.pickupNode r₁ ≠ inst.deliveryNode r₂)) := rfl
@[simp, grind =] theorem PDPInstance.isWellFormed_iff {inst : PDPInstance N R} :
    inst.IsWellFormed ↔ Function.Injective inst.pickupNode ∧ Function.Injective inst.deliveryNode ∧
      (∀ r, inst.pickupNode r ≠ inst.depot) ∧ (∀ r, inst.deliveryNode r ≠ inst.depot) ∧
      (∀ r₁ r₂, inst.pickupNode r₁ ≠ inst.deliveryNode r₂) := Iff.rfl

/-- Arc sequence `(κ[ℓ], κ[ℓ + 1])` induced by route node sequence `κ`. -/
def routeArcs (κ : List N) : List (N × N) := κ.zip κ.tail
theorem routeArcs_def (κ : List N) : routeArcs κ = κ.zip κ.tail := rfl
@[simp] theorem routeArcs_nil : routeArcs ([] : List N) = [] := rfl
@[simp] theorem routeArcs_singleton (a : N) : routeArcs [a] = [] := rfl
@[simp, grind =] theorem length_routeArcs (κ : List N) : (routeArcs κ).length = κ.length - 1 := by
  simp [routeArcs_def, List.length_zip, List.length_tail]
/-- The `ℓ`-th arc of `routeArcs κ` is `(κ[ℓ], κ[ℓ + 1])`. -/
theorem getElem_routeArcs (κ : List N) {ℓ : ℕ} (hℓ : ℓ < (routeArcs κ).length) :
    (routeArcs κ)[ℓ] = (κ[ℓ]'(by rw [length_routeArcs] at hℓ; omega),
      κ[ℓ + 1]'(by rw [length_routeArcs] at hℓ; omega)) := by simp [routeArcs_def]

/-- Total travel distance along route `κ`. -/
def routeDistance (inst : PDPInstance N R) (κ : List N) : ℝ :=
  ((routeArcs κ).map (fun a ↦ inst.dist a.1 a.2)).sum
theorem routeDistance_def (inst : PDPInstance N R) (κ : List N) :
    routeDistance inst κ = ((routeArcs κ).map (fun a ↦ inst.dist a.1 a.2)).sum := rfl
@[simp] theorem routeDistance_nil (inst : PDPInstance N R) : routeDistance inst [] = 0 := rfl
@[simp] theorem routeDistance_singleton (inst : PDPInstance N R) (a : N) :
    routeDistance inst [a] = 0 := rfl

/-- Condition (R1): route `κ` starts and ends at the depot with no intermediate depot visits. -/
def StartsAndEndsAtDepot (inst : PDPInstance N R) (κ : List N) : Prop :=
  2 ≤ κ.length ∧ κ.head? = some inst.depot ∧ κ.getLast? = some inst.depot ∧
    ∀ (t : ℕ) (ht : t < κ.length), 0 < t → t + 1 < κ.length → κ[t] ≠ inst.depot
theorem startsAndEndsAtDepot_def (inst : PDPInstance N R) (κ : List N) :
    StartsAndEndsAtDepot inst κ = (2 ≤ κ.length ∧ κ.head? = some inst.depot ∧
      κ.getLast? = some inst.depot ∧
      ∀ (t : ℕ) (ht : t < κ.length), 0 < t → t + 1 < κ.length → κ[t] ≠ inst.depot) := rfl
@[simp, grind =] theorem startsAndEndsAtDepot_iff {inst : PDPInstance N R} {κ : List N} :
    StartsAndEndsAtDepot inst κ ↔ 2 ≤ κ.length ∧ κ.head? = some inst.depot ∧
      κ.getLast? = some inst.depot ∧
      ∀ (t : ℕ) (ht : t < κ.length), 0 < t → t + 1 < κ.length → κ[t] ≠ inst.depot := Iff.rfl
/-- Starting node of a route satisfying `StartsAndEndsAtDepot` is the depot. -/
theorem StartsAndEndsAtDepot.getElem_zero {inst : PDPInstance N R} {κ : List N}
    (h : StartsAndEndsAtDepot inst κ) : κ[0]'(by have := h.1; omega) = inst.depot := by
  have hlen : 2 ≤ κ.length := h.1
  cases κ with
  | nil => simp at hlen
  | cons a l =>
    have hhead := h.2.1; simp only [List.head?_cons, Option.some.injEq] at hhead; exact hhead
/-- Ending node of a route satisfying `StartsAndEndsAtDepot` is the depot. -/
theorem StartsAndEndsAtDepot.getElem_last {inst : PDPInstance N R} {κ : List N}
    (h : StartsAndEndsAtDepot inst κ) :
    κ[κ.length - 1]'(by have := h.1; omega) = inst.depot := by
  have hlen : 2 ≤ κ.length := h.1
  have hne : κ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast : κ.getLast? = some (κ[κ.length - 1]'(by omega)) := by
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
  rw [h.2.2.1] at hlast; exact (Option.some.inj hlast).symm

/-- Condition (R2) on a single route: `κ` visits each pickup and delivery of `S` once in order
with no foreign intermediate nodes. -/
def ServesRequestsOnce (inst : PDPInstance N R) (κ : List N) (S : Finset R) : Prop :=
  (∀ r ∈ S, ∃ p d : ℕ, p < d ∧ d < κ.length ∧
      (∀ (t : ℕ) (ht : t < κ.length), κ[t] = inst.pickupNode r ↔ t = p) ∧
      (∀ (t : ℕ) (ht : t < κ.length), κ[t] = inst.deliveryNode r ↔ t = d)) ∧
    (∀ (t : ℕ) (ht : t < κ.length), 0 < t → t + 1 < κ.length →
      ∃ r ∈ S, κ[t] = inst.pickupNode r ∨ κ[t] = inst.deliveryNode r)
theorem servesRequestsOnce_def (inst : PDPInstance N R) (κ : List N) (S : Finset R) :
    ServesRequestsOnce inst κ S = ((∀ r ∈ S, ∃ p d : ℕ, p < d ∧ d < κ.length ∧
      (∀ (t : ℕ) (ht : t < κ.length), κ[t] = inst.pickupNode r ↔ t = p) ∧
      (∀ (t : ℕ) (ht : t < κ.length), κ[t] = inst.deliveryNode r ↔ t = d)) ∧
      (∀ (t : ℕ) (ht : t < κ.length), 0 < t → t + 1 < κ.length →
        ∃ r ∈ S, κ[t] = inst.pickupNode r ∨ κ[t] = inst.deliveryNode r)) := rfl
@[simp, grind =] theorem servesRequestsOnce_iff {inst : PDPInstance N R} {κ : List N}
    {S : Finset R} : ServesRequestsOnce inst κ S ↔ ((∀ r ∈ S, ∃ p d : ℕ, p < d ∧ d < κ.length ∧
      (∀ (t : ℕ) (ht : t < κ.length), κ[t] = inst.pickupNode r ↔ t = p) ∧
      (∀ (t : ℕ) (ht : t < κ.length), κ[t] = inst.deliveryNode r ↔ t = d)) ∧
      (∀ (t : ℕ) (ht : t < κ.length), 0 < t → t + 1 < κ.length →
        ∃ r ∈ S, κ[t] = inst.pickupNode r ∨ κ[t] = inst.deliveryNode r)) := Iff.rfl

/-- Condition (R3): total route travel distance does not exceed `inst.maxDist`. -/
def WithinDistanceLimit (inst : PDPInstance N R) (κ : List N) : Prop :=
  routeDistance inst κ ≤ inst.maxDist
theorem withinDistanceLimit_def (inst : PDPInstance N R) (κ : List N) :
    WithinDistanceLimit inst κ = (routeDistance inst κ ≤ inst.maxDist) := rfl
@[simp, grind =] theorem withinDistanceLimit_iff {inst : PDPInstance N R} {κ : List N} :
    WithinDistanceLimit inst κ ↔ routeDistance inst κ ≤ inst.maxDist := Iff.rfl

/-- Route-level routing feasibility (R1)–(R3) for route `κ` serving request set `S`. -/
def IsRoutingFeasible (inst : PDPInstance N R) (κ : List N) (S : Finset R) : Prop :=
  StartsAndEndsAtDepot inst κ ∧ ServesRequestsOnce inst κ S ∧ WithinDistanceLimit inst κ
theorem isRoutingFeasible_def (inst : PDPInstance N R) (κ : List N) (S : Finset R) :
    IsRoutingFeasible inst κ S = (StartsAndEndsAtDepot inst κ ∧
      ServesRequestsOnce inst κ S ∧ WithinDistanceLimit inst κ) := rfl
@[simp, grind =] theorem isRoutingFeasible_iff {inst : PDPInstance N R} {κ : List N}
    {S : Finset R} : IsRoutingFeasible inst κ S ↔ StartsAndEndsAtDepot inst κ ∧
      ServesRequestsOnce inst κ S ∧ WithinDistanceLimit inst κ := Iff.rfl

/-- Fleet-level routing feasibility (R1)–(R3): routes are feasible and partition `reqs`. -/
def IsFleetRoutingFeasible {V : Type*} (inst : PDPInstance N R) (vehicles : Finset V)
    (reqs : Finset R) (routes : V → List N) (assigned : V → Finset R) : Prop :=
  (∀ v ∈ vehicles, IsRoutingFeasible inst (routes v) (assigned v)) ∧
    (∀ v ∈ vehicles, assigned v ⊆ reqs) ∧ (∀ r ∈ reqs, ∃! v, v ∈ vehicles ∧ r ∈ assigned v)
theorem isFleetRoutingFeasible_def {V : Type*} (inst : PDPInstance N R) (vehicles : Finset V)
    (reqs : Finset R) (routes : V → List N) (assigned : V → Finset R) :
    IsFleetRoutingFeasible inst vehicles reqs routes assigned =
      ((∀ v ∈ vehicles, IsRoutingFeasible inst (routes v) (assigned v)) ∧
        (∀ v ∈ vehicles, assigned v ⊆ reqs) ∧
        (∀ r ∈ reqs, ∃! v, v ∈ vehicles ∧ r ∈ assigned v)) := rfl
@[simp, grind =] theorem isFleetRoutingFeasible_iff {V : Type*} {inst : PDPInstance N R}
    {vehicles : Finset V} {reqs : Finset R} {routes : V → List N} {assigned : V → Finset R} :
    IsFleetRoutingFeasible inst vehicles reqs routes assigned ↔
      (∀ v ∈ vehicles, IsRoutingFeasible inst (routes v) (assigned v)) ∧
        (∀ v ∈ vehicles, assigned v ⊆ reqs) ∧
        (∀ r ∈ reqs, ∃! v, v ∈ vehicles ∧ r ∈ assigned v) := Iff.rfl

/-- Partition characterization of fleet-level routing feasibility via `PairwiseDisjoint` and
`Finset.biUnion` when equality on `R` is decidable. -/
theorem isFleetRoutingFeasible_iff_biUnion {V : Type*} [DecidableEq R]
    {inst : PDPInstance N R} {vehicles : Finset V} {reqs : Finset R}
    {routes : V → List N} {assigned : V → Finset R} :
    IsFleetRoutingFeasible inst vehicles reqs routes assigned ↔
      (∀ v ∈ vehicles, IsRoutingFeasible inst (routes v) (assigned v)) ∧
        (vehicles : Set V).PairwiseDisjoint assigned ∧ vehicles.biUnion assigned = reqs := by
  constructor
  · rintro ⟨hfeas, hsub, huniq⟩
    refine ⟨hfeas, fun v₁ hv₁ v₂ hv₂ hne ↦ ?_, ?_⟩
    · rw [Function.onFun, Finset.disjoint_left]
      intro r hr₁ hr₂; obtain ⟨_, _, hu⟩ := huniq r (hsub v₁ hv₁ hr₁)
      exact hne ((hu v₁ ⟨hv₁, hr₁⟩).trans (hu v₂ ⟨hv₂, hr₂⟩).symm)
    · ext r; simp only [Finset.mem_biUnion]
      exact ⟨fun ⟨v, hv, hr⟩ ↦ hsub v hv hr, fun hr ↦ let ⟨v, hv, _⟩ := huniq r hr; ⟨v, hv.1, hv.2⟩⟩
  · rintro ⟨hfeas, hdisj, hunion⟩
    refine ⟨hfeas, fun v hv r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨v, hv, hr⟩
    · rw [← hunion] at hr; obtain ⟨v, hv, hrv⟩ := Finset.mem_biUnion.mp hr
      refine ⟨v, ⟨hv, hrv⟩, fun w ⟨hw, hrw⟩ ↦ ?_⟩
      by_contra hne; exact Finset.disjoint_left.mp (hdisj hw hv hne) hrw hrv

/-- Route position index of the pickup node of request `r` on route `κ`. -/
noncomputable def pickupPos (inst : PDPInstance N R) (κ : List N) (r : R) : ℕ :=
  let _ := Classical.decEq N; κ.idxOf (inst.pickupNode r)
theorem pickupPos_def (inst : PDPInstance N R) (κ : List N) (r : R) :
    pickupPos inst κ r = (let _ := Classical.decEq N; κ.idxOf (inst.pickupNode r)) := rfl
/-- Route position index of the delivery node of request `r` on route `κ`. -/
noncomputable def deliveryPos (inst : PDPInstance N R) (κ : List N) (r : R) : ℕ :=
  let _ := Classical.decEq N; κ.idxOf (inst.deliveryNode r)
theorem deliveryPos_def (inst : PDPInstance N R) (κ : List N) (r : R) :
    deliveryPos inst κ r = (let _ := Classical.decEq N; κ.idxOf (inst.deliveryNode r)) := rfl
@[simp, grind =] theorem pickupPos_eq_idxOf [DecidableEq N] (inst : PDPInstance N R)
    (κ : List N) (r : R) : pickupPos inst κ r = κ.idxOf (inst.pickupNode r) := by
  have hdec : Classical.decEq N = ‹DecidableEq N› := Subsingleton.elim _ _
  exact congrArg (fun d : DecidableEq N ↦
    @List.idxOf N (@instBEqOfDecidableEq N d) (inst.pickupNode r) κ) hdec
@[simp, grind =] theorem deliveryPos_eq_idxOf [DecidableEq N] (inst : PDPInstance N R)
    (κ : List N) (r : R) : deliveryPos inst κ r = κ.idxOf (inst.deliveryNode r) := by
  have hdec : Classical.decEq N = ‹DecidableEq N› := Subsingleton.elim _ _
  exact congrArg (fun d : DecidableEq N ↦
    @List.idxOf N (@instBEqOfDecidableEq N d) (inst.deliveryNode r) κ) hdec

section RoutePositions

variable {inst : PDPInstance N R} {κ : List N} {S : Finset R}

private lemma idxOf_eq_of_unique_getElem [DecidableEq N] {l : List N} {a : N} {p : ℕ}
    (hp : p < l.length) (huniq : ∀ (t : ℕ) (ht : t < l.length), l[t] = a ↔ t = p) :
    l.idxOf a = p := by
  have hmem : a ∈ l := List.mem_iff_getElem.mpr ⟨p, hp, (huniq p hp).mpr rfl⟩
  have hlt := List.idxOf_lt_length_of_mem hmem
  exact (huniq _ hlt).mp (List.getElem_idxOf hlt)

/-- Exact characterization of `pickupPos` under `ServesRequestsOnce`. -/
theorem pickupPos_eq_iff (hS : ServesRequestsOnce inst κ S) {r : R} (hr : r ∈ S) {t : ℕ}
    (ht : t < κ.length) : pickupPos inst κ r = t ↔ κ[t] = inst.pickupNode r := by
  classical
  obtain ⟨p, _, _, _, hp, _⟩ := hS.1 r hr
  rw [pickupPos_eq_idxOf, idxOf_eq_of_unique_getElem (by omega) hp, hp t ht, eq_comm]
/-- Exact characterization of `deliveryPos` under `ServesRequestsOnce`. -/
theorem deliveryPos_eq_iff (hS : ServesRequestsOnce inst κ S) {r : R} (hr : r ∈ S) {t : ℕ}
    (ht : t < κ.length) : deliveryPos inst κ r = t ↔ κ[t] = inst.deliveryNode r := by
  classical
  obtain ⟨_, d, _, hd, _, hdp⟩ := hS.1 r hr
  rw [deliveryPos_eq_idxOf, idxOf_eq_of_unique_getElem hd hdp, hdp t ht, eq_comm]
/-- Pickup precedes delivery for every request served by `κ`. -/
theorem pickupPos_lt_deliveryPos (hS : ServesRequestsOnce inst κ S) {r : R} (hr : r ∈ S) :
    pickupPos inst κ r < deliveryPos inst κ r := by
  obtain ⟨p, d, hpd, hd, hp, hdp⟩ := hS.1 r hr
  rw [(pickupPos_eq_iff hS hr (by omega)).mpr ((hp p (by omega)).mpr rfl),
    (deliveryPos_eq_iff hS hr hd).mpr ((hdp d hd).mpr rfl)]
  exact hpd
/-- Every served request's delivery position is strictly less than `κ.length`. -/
theorem deliveryPos_lt_length (hS : ServesRequestsOnce inst κ S) {r : R} (hr : r ∈ S) :
    deliveryPos inst κ r < κ.length := by
  obtain ⟨_, d, _, hd, _, hdp⟩ := hS.1 r hr
  rw [(deliveryPos_eq_iff hS hr hd).mpr ((hdp d hd).mpr rfl)]; exact hd
/-- Every served request's pickup position is strictly less than `κ.length`. -/
theorem pickupPos_lt_length (hS : ServesRequestsOnce inst κ S) {r : R} (hr : r ∈ S) :
    pickupPos inst κ r < κ.length :=
  (pickupPos_lt_deliveryPos hS hr).trans (deliveryPos_lt_length hS hr)
/-- Route node at `pickupPos inst κ r` is `inst.pickupNode r`. -/
theorem getElem_pickupPos (hS : ServesRequestsOnce inst κ S) {r : R} (hr : r ∈ S) :
    κ[pickupPos inst κ r]'(pickupPos_lt_length hS hr) = inst.pickupNode r :=
  (pickupPos_eq_iff hS hr (pickupPos_lt_length hS hr)).mp rfl
/-- Route node at `deliveryPos inst κ r` is `inst.deliveryNode r`. -/
theorem getElem_deliveryPos (hS : ServesRequestsOnce inst κ S) {r : R} (hr : r ∈ S) :
    κ[deliveryPos inst κ r]'(deliveryPos_lt_length hS hr) = inst.deliveryNode r :=
  (deliveryPos_eq_iff hS hr (deliveryPos_lt_length hS hr)).mp rfl

private lemma interior_pos_of_ne_depot (hdep : StartsAndEndsAtDepot inst κ) {t : ℕ}
    (ht : t < κ.length) (hne : κ[t] ≠ inst.depot) : 0 < t ∧ t + 1 < κ.length := by
  refine ⟨?_, ?_⟩
  · by_contra h0
    have hz : t = 0 := Nat.eq_zero_of_not_pos h0; subst hz; exact hne hdep.getElem_zero
  · by_contra hge
    have hl : t = κ.length - 1 := by omega
    subst hl; exact hne hdep.getElem_last

/-- Every served pickup position is strictly after the starting depot (`0 < pickupPos`). -/
theorem pickupPos_pos (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ)
    (hS : ServesRequestsOnce inst κ S) {r : R} (hr : r ∈ S) : 0 < pickupPos inst κ r :=
  (interior_pos_of_ne_depot hdep (pickupPos_lt_length hS hr)
    ((getElem_pickupPos hS hr).symm ▸ hwf.2.2.1 r)).1
/-- Every served delivery position is strictly before the ending depot. -/
theorem deliveryPos_succ_lt_length (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ)
    (hS : ServesRequestsOnce inst κ S) {r : R} (hr : r ∈ S) :
    deliveryPos inst κ r + 1 < κ.length :=
  (interior_pos_of_ne_depot hdep (deliveryPos_lt_length hS hr)
    ((getElem_deliveryPos hS hr).symm ▸ hwf.2.2.2.1 r)).2
/-- `pickupPos inst κ` is injective on `S`. -/
theorem pickupPos_injOn (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S) :
    Set.InjOn (pickupPos inst κ) S := fun r₁ hr₁ r₂ hr₂ heq ↦ by
  have h1 := getElem_pickupPos hS hr₁; have h2 := getElem_pickupPos hS hr₂
  simp only [heq] at h1; exact hwf.1 (h1.symm.trans h2)
/-- `deliveryPos inst κ` is injective on `S`. -/
theorem deliveryPos_injOn (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S) :
    Set.InjOn (deliveryPos inst κ) S := fun r₁ hr₁ r₂ hr₂ heq ↦ by
  have h1 := getElem_deliveryPos hS hr₁; have h2 := getElem_deliveryPos hS hr₂
  simp only [heq] at h1; exact hwf.2.1 (h1.symm.trans h2)
/-- Pickup and delivery positions are disjoint across all served requests. -/
theorem pickupPos_ne_deliveryPos (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S)
    {r₁ r₂ : R} (hr₁ : r₁ ∈ S) (hr₂ : r₂ ∈ S) :
    pickupPos inst κ r₁ ≠ deliveryPos inst κ r₂ := fun heq ↦ by
  have h1 := getElem_pickupPos hS hr₁; have h2 := getElem_deliveryPos hS hr₂
  simp only [heq] at h1; exact hwf.2.2.2.2 r₁ r₂ (h1.symm.trans h2)

end RoutePositions

/-- Set of requests onboard along arc `ℓ` (after visiting `κ[ℓ]` and before `κ[ℓ + 1]`). -/
noncomputable def onboardAt (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (ℓ : ℕ) : Finset R := by
  classical exact S.filter (fun r ↦ pickupPos inst κ r ≤ ℓ ∧ ℓ < deliveryPos inst κ r)
theorem onboardAt_def (inst : PDPInstance N R) (κ : List N) (S : Finset R) (ℓ : ℕ) :
    onboardAt inst κ S ℓ = (by classical
      exact S.filter (fun r ↦ pickupPos inst κ r ≤ ℓ ∧ ℓ < deliveryPos inst κ r)) := rfl
@[simp, grind =] theorem mem_onboardAt_iff {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {ℓ : ℕ} {r : R} : r ∈ onboardAt inst κ S ℓ ↔
      r ∈ S ∧ pickupPos inst κ r ≤ ℓ ∧ ℓ < deliveryPos inst κ r := by
  classical simp [onboardAt_def]
/-- Every onboard item belongs to `S`. -/
theorem onboardAt_subset (inst : PDPInstance N R) (κ : List N) (S : Finset R) (ℓ : ℕ) :
    onboardAt inst κ S ℓ ⊆ S := fun _ hr ↦ (mem_onboardAt_iff.mp hr).1
/-- No items are onboard on the initial arc leaving the depot (`ℓ = 0`). -/
theorem onboardAt_zero_eq_empty {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ)
    (hS : ServesRequestsOnce inst κ S) : onboardAt inst κ S 0 = ∅ := by
  ext r; simp only [mem_onboardAt_iff, Finset.notMem_empty, iff_false, not_and]
  intro hr _ _; have := pickupPos_pos hwf hdep hS hr; omega
/-- No items are onboard on the final arc returning to the depot (`ℓ = κ.length - 2`). -/
theorem onboardAt_last_eq_empty {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ)
    (hS : ServesRequestsOnce inst κ S) : onboardAt inst κ S (κ.length - 2) = ∅ := by
  ext r; simp only [mem_onboardAt_iff, Finset.notMem_empty, iff_false, not_and, not_lt]
  intro hr _; have := deliveryPos_succ_lt_length hwf hdep hS hr; omega

/-- Predicate asserting that route position `t` visits the pickup node of some request in `S`. -/
def IsPickupPos (inst : PDPInstance N R) (κ : List N) (S : Finset R) (t : ℕ) : Prop :=
  ∃ (ht : t < κ.length) (r : R), r ∈ S ∧ κ[t] = inst.pickupNode r
theorem isPickupPos_def (inst : PDPInstance N R) (κ : List N) (S : Finset R) (t : ℕ) :
    IsPickupPos inst κ S t =
      (∃ (ht : t < κ.length) (r : R), r ∈ S ∧ κ[t] = inst.pickupNode r) := rfl
@[simp, grind =] theorem isPickupPos_iff {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {t : ℕ} : IsPickupPos inst κ S t ↔
      ∃ (ht : t < κ.length) (r : R), r ∈ S ∧ κ[t] = inst.pickupNode r := Iff.rfl

/-- Predicate asserting that route position `t` visits the delivery node of some request in `S`. -/
def IsDeliveryPos (inst : PDPInstance N R) (κ : List N) (S : Finset R) (t : ℕ) : Prop :=
  ∃ (ht : t < κ.length) (r : R), r ∈ S ∧ κ[t] = inst.deliveryNode r
theorem isDeliveryPos_def (inst : PDPInstance N R) (κ : List N) (S : Finset R) (t : ℕ) :
    IsDeliveryPos inst κ S t =
      (∃ (ht : t < κ.length) (r : R), r ∈ S ∧ κ[t] = inst.deliveryNode r) := rfl
@[simp, grind =] theorem isDeliveryPos_iff {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {t : ℕ} : IsDeliveryPos inst κ S t ↔
      ∃ (ht : t < κ.length) (r : R), r ∈ S ∧ κ[t] = inst.deliveryNode r := Iff.rfl

/-- Pickup and delivery positions cannot coincide on a well-formed instance. -/
theorem not_isPickupPos_and_isDeliveryPos {inst : PDPInstance N R} (hwf : inst.IsWellFormed)
    {κ : List N} {S : Finset R} {t : ℕ} :
    ¬ (IsPickupPos inst κ S t ∧ IsDeliveryPos inst κ S t) := by
  rintro ⟨⟨_, r₁, _, hp⟩, ⟨_, r₂, _, hd⟩⟩; exact hwf.2.2.2.2 r₁ r₂ (hp.symm.trans hd)
/-- Every interior route position is either a pickup position or a delivery position. -/
theorem isPickupPos_or_isDeliveryPos_of_interior {inst : PDPInstance N R} {κ : List N}
    {S : Finset R} (hS : ServesRequestsOnce inst κ S) {t : ℕ} (ht : t < κ.length) (ht0 : 0 < t)
    (htl : t + 1 < κ.length) : IsPickupPos inst κ S t ∨ IsDeliveryPos inst κ S t := by
  obtain ⟨r, hr, hp | hd⟩ := hS.2 t ht ht0 htl
  · exact Or.inl ⟨ht, r, hr, hp⟩
  · exact Or.inr ⟨ht, r, hr, hd⟩

/-- A pickup stop at `ℓ + 1` adds the picked-up request to `onboardAt`. -/
theorem mem_onboardAt_succ_of_pickup {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S) {ℓ : ℕ} (hℓ : ℓ + 1 < κ.length)
    {r x : R} (hr : r ∈ S) (hnode : κ[ℓ + 1] = inst.pickupNode r) :
    x ∈ onboardAt inst κ S (ℓ + 1) ↔ x = r ∨ x ∈ onboardAt inst κ S ℓ := by
  have hp_r := (pickupPos_eq_iff hS hr hℓ).mpr hnode
  have hlt_r := pickupPos_lt_deliveryPos hS hr
  simp only [mem_onboardAt_iff]; constructor
  · rintro ⟨hxS, hpx, hdx⟩
    by_cases hxr : x = r
    · exact Or.inl hxr
    · have hne : pickupPos inst κ x ≠ pickupPos inst κ r :=
        fun heq ↦ hxr (pickupPos_injOn hwf hS hxS hr heq)
      exact Or.inr ⟨hxS, by omega, by omega⟩
  · rintro (rfl | ⟨hxS, hpx, hdx⟩)
    · exact ⟨hr, by omega, by omega⟩
    · have hne := (pickupPos_ne_deliveryPos hwf hS hr hxS).symm; exact ⟨hxS, by omega, by omega⟩

/-- A delivery stop at `ℓ + 1` removes the delivered request from `onboardAt`. -/
theorem mem_onboardAt_succ_of_delivery {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S) {ℓ : ℕ} (hℓ : ℓ + 1 < κ.length)
    {r x : R} (hr : r ∈ S) (hnode : κ[ℓ + 1] = inst.deliveryNode r) :
    x ∈ onboardAt inst κ S (ℓ + 1) ↔ x ≠ r ∧ x ∈ onboardAt inst κ S ℓ := by
  have hd_r := (deliveryPos_eq_iff hS hr hℓ).mpr hnode
  simp only [mem_onboardAt_iff]; constructor
  · rintro ⟨hxS, hpx, hdx⟩
    have hpd_x := pickupPos_lt_deliveryPos hS hxS
    have hne_p := pickupPos_ne_deliveryPos hwf hS hxS hr
    exact ⟨fun hxr ↦ by subst hxr; omega, hxS, by omega, by omega⟩
  · rintro ⟨hxr, hxS, hpx, hdx⟩
    have hne_p := pickupPos_ne_deliveryPos hwf hS hxS hr
    have hne_d : deliveryPos inst κ x ≠ deliveryPos inst κ r :=
      fun heq ↦ hxr (deliveryPos_injOn hwf hS hxS hr heq)
    exact ⟨hxS, by omega, by omega⟩

/-- Definition 2: `ℓ` is an NDPA index if `κ[ℓ]` is a pickup node followed by a delivery node. -/
def IsNDPAIndex (inst : PDPInstance N R) (κ : List N) (S : Finset R) (ℓ : ℕ) : Prop :=
  IsPickupPos inst κ S ℓ ∧ IsDeliveryPos inst κ S (ℓ + 1)
theorem isNDPAIndex_def (inst : PDPInstance N R) (κ : List N) (S : Finset R) (ℓ : ℕ) :
    IsNDPAIndex inst κ S ℓ = (IsPickupPos inst κ S ℓ ∧ IsDeliveryPos inst κ S (ℓ + 1)) := rfl
@[simp, grind =] theorem isNDPAIndex_iff {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {ℓ : ℕ} : IsNDPAIndex inst κ S ℓ ↔ IsPickupPos inst κ S ℓ ∧ IsDeliveryPos inst κ S (ℓ + 1) :=
  Iff.rfl
/-- Every NDPA index `ℓ` satisfies `ℓ < κ.length - 1`. -/
theorem IsNDPAIndex.lt_pred_length {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {ℓ : ℕ} (h : IsNDPAIndex inst κ S ℓ) : ℓ < κ.length - 1 := by
  obtain ⟨_, ⟨hℓ1, _⟩⟩ := h; omega

/-- Definition 1: open pickup request set of the SOPP whose NDPA is arc `ℓ`. -/
noncomputable def soppAt (inst : PDPInstance N R) (κ : List N) (S : Finset R) (ℓ : ℕ) :
    Finset R := onboardAt inst κ S ℓ
theorem soppAt_def (inst : PDPInstance N R) (κ : List N) (S : Finset R) (ℓ : ℕ) :
    soppAt inst κ S ℓ = onboardAt inst κ S ℓ := rfl
@[simp, grind =] theorem soppAt_eq_onboardAt (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (ℓ : ℕ) : soppAt inst κ S ℓ = onboardAt inst κ S ℓ := rfl

/-- Ordered sequence of open pickup requests in the SOPP at arc `ℓ`, in route pickup order. -/
noncomputable def soppPickupSeq (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (ℓ : ℕ) : List R := by
  classical
  exact (List.range (ℓ + 1)).filterMap fun t ↦
    if h : ∃ r ∈ onboardAt inst κ S ℓ, pickupPos inst κ r = t then some h.choose else none
theorem soppPickupSeq_def (inst : PDPInstance N R) (κ : List N) (S : Finset R) (ℓ : ℕ) :
    soppPickupSeq inst κ S ℓ = (by
      classical
      exact (List.range (ℓ + 1)).filterMap fun t ↦
        if h : ∃ r ∈ onboardAt inst κ S ℓ, pickupPos inst κ r = t
        then some h.choose else none) := rfl

/-- On a well-formed instance serving `S`, `soppPickupSeq` contains exactly `onboardAt`. -/
theorem mem_soppPickupSeq_iff {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hS : ServesRequestsOnce inst κ S) {ℓ : ℕ} {r : R} :
    r ∈ soppPickupSeq inst κ S ℓ ↔ r ∈ onboardAt inst κ S ℓ := by
  classical rw [soppPickupSeq_def, List.mem_filterMap]; constructor
  · rintro ⟨t, _, hsome⟩
    by_cases hex : ∃ r ∈ onboardAt inst κ S ℓ, pickupPos inst κ r = t
    · simp only [hex, ↓reduceDIte, Option.some.injEq] at hsome
      rw [← hsome]; exact hex.choose_spec.1
    · simp only [hex, ↓reduceDIte, reduceCtorEq] at hsome
  · intro hr; have hmem := mem_onboardAt_iff.mp hr
    refine ⟨pickupPos inst κ r, List.mem_range.mpr (Nat.lt_succ_of_le hmem.2.1), ?_⟩
    have hex : ∃ x ∈ onboardAt inst κ S ℓ, pickupPos inst κ x = pickupPos inst κ r := ⟨r, hr, rfl⟩
    simp only [hex, ↓reduceDIte, Option.some.injEq]
    exact pickupPos_injOn hwf hS (onboardAt_subset _ _ _ _ hex.choose_spec.1) hmem.1
      hex.choose_spec.2

/-- `soppPickupSeq` is ordered strictly by pickup position along the route. -/
theorem soppPickupSeq_pairwise_lt (inst : PDPInstance N R) (κ : List N) (S : Finset R) (ℓ : ℕ) :
    (soppPickupSeq inst κ S ℓ).Pairwise
      (fun r₁ r₂ ↦ pickupPos inst κ r₁ < pickupPos inst κ r₂) := by
  classical rw [soppPickupSeq_def]
  refine List.pairwise_lt_range.filterMap _ fun a b hab r₁ h₁ r₂ h₂ ↦ ?_
  by_cases hex₁ : ∃ r ∈ onboardAt inst κ S ℓ, pickupPos inst κ r = a
  · simp only [hex₁, ↓reduceDIte, Option.some.injEq] at h₁
    by_cases hex₂ : ∃ r ∈ onboardAt inst κ S ℓ, pickupPos inst κ r = b
    · simp only [hex₂, ↓reduceDIte, Option.some.injEq] at h₂
      rw [← h₁, ← h₂, hex₁.choose_spec.2, hex₂.choose_spec.2]; exact hab
    · simp only [hex₂, ↓reduceDIte, reduceCtorEq] at h₂
  · simp only [hex₁, ↓reduceDIte, reduceCtorEq] at h₁

/-- `soppPickupSeq` has no duplicate requests. -/
theorem soppPickupSeq_nodup (inst : PDPInstance N R) (κ : List N) (S : Finset R) (ℓ : ℕ) :
    (soppPickupSeq inst κ S ℓ).Nodup :=
  (soppPickupSeq_pairwise_lt inst κ S ℓ).imp fun h heq ↦ ne_of_lt h (congrArg _ heq)

/-- Reverse pickup precedence `θ^p`: `j` is loaded later than `j'`. -/
noncomputable def nrpRel (inst : PDPInstance N R) (κ : List N) (j j' : R) : Prop :=
  pickupPos inst κ j' < pickupPos inst κ j
theorem nrpRel_def (inst : PDPInstance N R) (κ : List N) (j j' : R) :
    nrpRel inst κ j j' = (pickupPos inst κ j' < pickupPos inst κ j) := rfl
@[simp, grind =] theorem nrpRel_iff {inst : PDPInstance N R} {κ : List N} {j j' : R} :
    nrpRel inst κ j j' ↔ pickupPos inst κ j' < pickupPos inst κ j := Iff.rfl

/-- Delivery precedence `θ^d`: `j` is unloaded earlier than `j'`. -/
noncomputable def nrdRel (inst : PDPInstance N R) (κ : List N) (j j' : R) : Prop :=
  deliveryPos inst κ j < deliveryPos inst κ j'
theorem nrdRel_def (inst : PDPInstance N R) (κ : List N) (j j' : R) :
    nrdRel inst κ j j' = (deliveryPos inst κ j < deliveryPos inst κ j') := rfl
@[simp, grind =] theorem nrdRel_iff {inst : PDPInstance N R} {κ : List N} {j j' : R} :
    nrdRel inst κ j j' ↔ deliveryPos inst κ j < deliveryPos inst κ j' := Iff.rfl

/-- Set of all NDPA arc indices along route `κ` for request set `S`. -/
noncomputable def ndpaIndices (inst : PDPInstance N R) (κ : List N) (S : Finset R) : Finset ℕ := by
  classical exact (Finset.range (κ.length - 1)).filter (IsNDPAIndex inst κ S)
theorem ndpaIndices_def (inst : PDPInstance N R) (κ : List N) (S : Finset R) :
    ndpaIndices inst κ S = (by classical
      exact (Finset.range (κ.length - 1)).filter (IsNDPAIndex inst κ S)) := rfl
@[simp, grind =] theorem mem_ndpaIndices_iff {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {ℓ : ℕ} : ℓ ∈ ndpaIndices inst κ S ↔ IsNDPAIndex inst κ S ℓ := by
  classical
  simp only [ndpaIndices_def, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  exact IsNDPAIndex.lt_pred_length

/-- Ordered list of NDPA indices along route `κ` in strictly increasing arc order. -/
noncomputable def orderedNDPAIndices (inst : PDPInstance N R) (κ : List N) (S : Finset R) :
    List ℕ := (ndpaIndices inst κ S).sort (· ≤ ·)
theorem orderedNDPAIndices_def (inst : PDPInstance N R) (κ : List N) (S : Finset R) :
    orderedNDPAIndices inst κ S = (ndpaIndices inst κ S).sort (· ≤ ·) := rfl
@[simp, grind =] theorem mem_orderedNDPAIndices_iff {inst : PDPInstance N R} {κ : List N}
    {S : Finset R} {ℓ : ℕ} : ℓ ∈ orderedNDPAIndices inst κ S ↔ IsNDPAIndex inst κ S ℓ := by
  simp [orderedNDPAIndices_def, Finset.mem_sort]
/-- `orderedNDPAIndices` has no duplicate indices. -/
theorem orderedNDPAIndices_nodup (inst : PDPInstance N R) (κ : List N) (S : Finset R) :
    (orderedNDPAIndices inst κ S).Nodup := Finset.sort_nodup _ _
/-- `orderedNDPAIndices` is strictly increasing. -/
theorem orderedNDPAIndices_pairwise_lt (inst : PDPInstance N R) (κ : List N) (S : Finset R) :
    (orderedNDPAIndices inst κ S).Pairwise (· < ·) :=
  (Finset.sortedLT_sort (ndpaIndices inst κ S)).pairwise

/-- Route-level packing feasibility plan satisfying (P1), (P2), (P3a), and (P3b) along `κ`. -/
def IsRoutePackingPlan (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (plan : ℕ → R → Placement) : Prop :=
  (∀ ℓ : ℕ, ℓ < κ.length - 1 →
      IsGeomFeasibleOn inst.trunk inst.item (onboardAt inst κ S ℓ) (plan ℓ)) ∧
    (∀ (t : ℕ) (ht : t < κ.length) (r : R), r ∈ S → κ[t] = inst.pickupNode r →
      ∀ r' ∈ onboardAt inst κ S t, r' ≠ r →
        (plan t r).RearAccessibleOver (inst.item r) (plan t r') (inst.item r')) ∧
    (∀ (t : ℕ) (ht : t < κ.length) (r : R), r ∈ S → κ[t] = inst.deliveryNode r →
      ∀ r' ∈ onboardAt inst κ S (t - 1), r' ≠ r →
        (plan (t - 1) r).RearAccessibleOver (inst.item r) (plan (t - 1) r') (inst.item r')) ∧
    (∀ ℓ : ℕ, ℓ + 1 < κ.length - 1 → ∀ r : R,
      r ∈ onboardAt inst κ S ℓ → r ∈ onboardAt inst κ S (ℓ + 1) →
        plan (ℓ + 1) r = plan ℓ r)
theorem isRoutePackingPlan_def (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (plan : ℕ → R → Placement) : IsRoutePackingPlan inst κ S plan =
      ((∀ ℓ : ℕ, ℓ < κ.length - 1 →
          IsGeomFeasibleOn inst.trunk inst.item (onboardAt inst κ S ℓ) (plan ℓ)) ∧
        (∀ (t : ℕ) (ht : t < κ.length) (r : R), r ∈ S → κ[t] = inst.pickupNode r →
          ∀ r' ∈ onboardAt inst κ S t, r' ≠ r →
            (plan t r).RearAccessibleOver (inst.item r) (plan t r') (inst.item r')) ∧
        (∀ (t : ℕ) (ht : t < κ.length) (r : R), r ∈ S → κ[t] = inst.deliveryNode r →
          ∀ r' ∈ onboardAt inst κ S (t - 1), r' ≠ r →
            (plan (t - 1) r).RearAccessibleOver (inst.item r) (plan (t - 1) r') (inst.item r')) ∧
        (∀ ℓ : ℕ, ℓ + 1 < κ.length - 1 → ∀ r : R,
          r ∈ onboardAt inst κ S ℓ → r ∈ onboardAt inst κ S (ℓ + 1) →
            plan (ℓ + 1) r = plan ℓ r)) := rfl
@[simp, grind =] theorem isRoutePackingPlan_iff {inst : PDPInstance N R} {κ : List N}
    {S : Finset R} {plan : ℕ → R → Placement} : IsRoutePackingPlan inst κ S plan ↔
      (∀ ℓ : ℕ, ℓ < κ.length - 1 →
          IsGeomFeasibleOn inst.trunk inst.item (onboardAt inst κ S ℓ) (plan ℓ)) ∧
        (∀ (t : ℕ) (ht : t < κ.length) (r : R), r ∈ S → κ[t] = inst.pickupNode r →
          ∀ r' ∈ onboardAt inst κ S t, r' ≠ r →
            (plan t r).RearAccessibleOver (inst.item r) (plan t r') (inst.item r')) ∧
        (∀ (t : ℕ) (ht : t < κ.length) (r : R), r ∈ S → κ[t] = inst.deliveryNode r →
          ∀ r' ∈ onboardAt inst κ S (t - 1), r' ≠ r →
            (plan (t - 1) r).RearAccessibleOver (inst.item r) (plan (t - 1) r') (inst.item r')) ∧
        (∀ ℓ : ℕ, ℓ + 1 < κ.length - 1 → ∀ r : R,
          r ∈ onboardAt inst κ S ℓ → r ∈ onboardAt inst κ S (ℓ + 1) →
            plan (ℓ + 1) r = plan ℓ r) := Iff.rfl

/-- Existence of a route-level packing plan for route `κ` serving `S`. -/
def IsRoutePackingFeasible (inst : PDPInstance N R) (κ : List N) (S : Finset R) : Prop :=
  ∃ plan, IsRoutePackingPlan inst κ S plan
theorem isRoutePackingFeasible_def (inst : PDPInstance N R) (κ : List N) (S : Finset R) :
    IsRoutePackingFeasible inst κ S = (∃ plan, IsRoutePackingPlan inst κ S plan) := rfl
@[simp, grind =] theorem isRoutePackingFeasible_iff {inst : PDPInstance N R} {κ : List N}
    {S : Finset R} :
    IsRoutePackingFeasible inst κ S ↔ ∃ plan, IsRoutePackingPlan inst κ S plan := Iff.rfl

/-- Local SOPP packing plan predicate at arc `ℓ` enforcing (P1)–(P2), NR-p, and NR-d. -/
def IsSOPPPackingPlan (inst : PDPInstance N R) (κ : List N) (S : Finset R) (ℓ : ℕ)
    (π : R → Placement) : Prop :=
  IsGeomFeasibleOn inst.trunk inst.item (onboardAt inst κ S ℓ) π ∧
    SatisfiesNR inst.item (onboardAt inst κ S ℓ) (nrpRel inst κ) π ∧
    SatisfiesNR inst.item (onboardAt inst κ S ℓ) (nrdRel inst κ) π
theorem isSOPPPackingPlan_def (inst : PDPInstance N R) (κ : List N) (S : Finset R) (ℓ : ℕ)
    (π : R → Placement) : IsSOPPPackingPlan inst κ S ℓ π =
      (IsGeomFeasibleOn inst.trunk inst.item (onboardAt inst κ S ℓ) π ∧
        SatisfiesNR inst.item (onboardAt inst κ S ℓ) (nrpRel inst κ) π ∧
        SatisfiesNR inst.item (onboardAt inst κ S ℓ) (nrdRel inst κ) π) := rfl
@[simp, grind =] theorem isSOPPPackingPlan_iff {inst : PDPInstance N R} {κ : List N}
    {S : Finset R} {ℓ : ℕ} {π : R → Placement} : IsSOPPPackingPlan inst κ S ℓ π ↔
      IsGeomFeasibleOn inst.trunk inst.item (onboardAt inst κ S ℓ) π ∧
        SatisfiesNR inst.item (onboardAt inst κ S ℓ) (nrpRel inst κ) π ∧
        SatisfiesNR inst.item (onboardAt inst κ S ℓ) (nrdRel inst κ) π := Iff.rfl

/-- Local feasibility of the SOPP at arc `ℓ`. -/
def IsSOPPPackingFeasible (inst : PDPInstance N R) (κ : List N) (S : Finset R) (ℓ : ℕ) : Prop :=
  ∃ π, IsSOPPPackingPlan inst κ S ℓ π
theorem isSOPPPackingFeasible_def (inst : PDPInstance N R) (κ : List N) (S : Finset R) (ℓ : ℕ) :
    IsSOPPPackingFeasible inst κ S ℓ = (∃ π, IsSOPPPackingPlan inst κ S ℓ π) := rfl
@[simp, grind =] theorem isSOPPPackingFeasible_iff {inst : PDPInstance N R} {κ : List N}
    {S : Finset R} {ℓ : ℕ} :
    IsSOPPPackingFeasible inst κ S ℓ ↔ ∃ π, IsSOPPPackingPlan inst κ S ℓ π := Iff.rfl

end RoutesAndSOPPs

/-! ### 4. Concrete Three-Request Non-Vacuity Witness -/

/-- Concrete 3-request 2P-PDP instance on `Fin 7` nodes with a `40 × 20` trunk and distance limit
`300`. -/
def witnessInstance : PDPInstance (Fin 7) (Fin 3) where
  depot := 0
  pickupNode := fun r ↦ ⟨r.1 + 1, by omega⟩
  deliveryNode := fun r ↦ ⟨r.1 + 4, by omega⟩
  dist := fun u v ↦ if u = v then 0 else 10
  item := fun r ↦ match r with | 0 => ⟨10, 8⟩ | 1 => ⟨12, 10⟩ | 2 => ⟨7, 10⟩
  trunk := ⟨40, 20⟩
  maxDist := 300

/-- Concrete 8-node route `depot → p0 → p1 → d0 → p2 → d1 → d2 → depot`. -/
def witnessRoute : List (Fin 7) := [0, 1, 2, 4, 3, 5, 6, 0]

/-- Request finset `Finset.univ : Finset (Fin 3)` served by `witnessRoute`. -/
def witnessReqs : Finset (Fin 3) := Finset.univ

/-- Concrete item placements (item `2` rotated by `90°`, reusing space freed after delivery `0`).
-/
def witnessPlacements : Fin 3 → Placement
  | 0 => ⟨0, 0, false⟩
  | 1 => ⟨15, 0, false⟩
  | 2 => ⟨0, 0, true⟩

/-- Arc-indexed route packing plan induced by `witnessPlacements`. -/
def witnessPlan : ℕ → Fin 3 → Placement := fun _ ↦ witnessPlacements

/-- `witnessInstance` satisfies `PDPInstance.IsWellFormed`. -/
theorem witnessInstance_isWellFormed : witnessInstance.IsWellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r₁ r₂ h; ext; have := congrArg Fin.val h; change r₁.1 + 1 = r₂.1 + 1 at this; omega
  · intro r₁ r₂ h; ext; have := congrArg Fin.val h; change r₁.1 + 4 = r₂.1 + 4 at this; omega
  · intro r h; have := congrArg Fin.val h; change r.1 + 1 = 0 at this; omega
  · intro r h; have := congrArg Fin.val h; change r.1 + 4 = 0 at this; omega
  · intro r₁ r₂ h; have := congrArg Fin.val h; change r₁.1 + 1 = r₂.1 + 4 at this; omega

/-- `witnessRoute` satisfies routing feasibility (R1)–(R3) for `witnessReqs`. -/
theorem witnessRoute_isRoutingFeasible :
    IsRoutingFeasible witnessInstance witnessRoute witnessReqs := by
  refine ⟨⟨by decide, rfl, rfl, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro t ht ht0 htl
    have htl8 : t + 1 < 8 := htl
    have htl7 : t < 7 := by omega
    interval_cases t <;> simp [witnessRoute, witnessInstance]
  · intro r _
    fin_cases r <;> [refine ⟨1, 3, ?_⟩; refine ⟨2, 5, ?_⟩; refine ⟨4, 6, ?_⟩] <;>
      exact ⟨by omega, by simp [witnessRoute],
        fun t ht ↦ by have ht8 : t < 8 := ht; interval_cases t <;>
          simp [witnessRoute, witnessInstance],
        fun t ht ↦ by have ht8 : t < 8 := ht; interval_cases t <;>
          simp [witnessRoute, witnessInstance]⟩
  · intro t ht ht0 htl
    have htl8 : t + 1 < 8 := htl
    have htl7 : t < 7 := by omega
    interval_cases t
    · exact ⟨0, Finset.mem_univ _, Or.inl rfl⟩
    · exact ⟨1, Finset.mem_univ _, Or.inl rfl⟩
    · exact ⟨0, Finset.mem_univ _, Or.inr rfl⟩
    · exact ⟨2, Finset.mem_univ _, Or.inl rfl⟩
    · exact ⟨1, Finset.mem_univ _, Or.inr rfl⟩
    · exact ⟨2, Finset.mem_univ _, Or.inr rfl⟩
  · rw [withinDistanceLimit_iff, routeDistance_def, routeArcs_def]
    simp [witnessRoute, witnessInstance]; norm_num

private lemma witness_pickupPos_eq (r : Fin 3) :
    pickupPos witnessInstance witnessRoute r =
      match r with | 0 => 1 | 1 => 2 | 2 => 4 := by
  fin_cases r <;> simp [witnessRoute, witnessInstance]

private lemma witness_deliveryPos_eq (r : Fin 3) :
    deliveryPos witnessInstance witnessRoute r =
      match r with | 0 => 3 | 1 => 5 | 2 => 6 := by
  fin_cases r <;> simp [witnessRoute, witnessInstance]

private lemma witness_mem_onboardAt_iff (ℓ : ℕ) (r : Fin 3) :
    r ∈ onboardAt witnessInstance witnessRoute witnessReqs ℓ ↔
      match r with | 0 => 1 ≤ ℓ ∧ ℓ < 3 | 1 => 2 ≤ ℓ ∧ ℓ < 5 | 2 => 4 ≤ ℓ ∧ ℓ < 6 := by
  rw [mem_onboardAt_iff, witness_pickupPos_eq, witness_deliveryPos_eq]
  fin_cases r <;> simp [witnessReqs]

private lemma witnessPlacements_rearAccessible_of_onboard {ℓ : ℕ} {r r' : Fin 3}
    (hr : r ∈ onboardAt witnessInstance witnessRoute witnessReqs ℓ)
    (hr' : r' ∈ onboardAt witnessInstance witnessRoute witnessReqs ℓ) (hne : r ≠ r') :
    (witnessPlacements r).RearAccessibleOver (witnessInstance.item r)
      (witnessPlacements r') (witnessInstance.item r') := by
  rw [witness_mem_onboardAt_iff] at hr hr'; rw [Placement.rearAccessibleOver_iff]
  fin_cases r <;> fin_cases r' <;>
    (dsimp only [witnessPlacements, witnessInstance, Placement.effWidth, Placement.effLength]
     first | exact absurd rfl hne | omega | norm_num)

/-- Exact NDPA index set of `witnessRoute` is `{2, 4}`. -/
theorem witness_ndpaIndices_eq :
    ndpaIndices witnessInstance witnessRoute witnessReqs = {2, 4} := by
  ext ℓ
  simp only [mem_ndpaIndices_iff, isNDPAIndex_iff, isPickupPos_iff, isDeliveryPos_iff,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨ht, r₁, _, hp⟩, ⟨_, r₂, _, hd⟩⟩
    have hℓ8 : ℓ < 8 := ht
    interval_cases ℓ <;> fin_cases r₁ <;> fin_cases r₂ <;> simp_all [witnessRoute, witnessInstance]
  · rintro (rfl | rfl)
    · exact ⟨⟨by decide, 1, Finset.mem_univ _, rfl⟩, ⟨by decide, 0, Finset.mem_univ _, rfl⟩⟩
    · exact ⟨⟨by decide, 2, Finset.mem_univ _, rfl⟩, ⟨by decide, 1, Finset.mem_univ _, rfl⟩⟩

/-- Ordered NDPA index list of `witnessRoute` is `[2, 4]`. -/
theorem witness_orderedNDPAIndices_eq :
    orderedNDPAIndices witnessInstance witnessRoute witnessReqs = [2, 4] := by
  rw [orderedNDPAIndices_def, witness_ndpaIndices_eq,
    Finset.sort_insert (· ≤ ·) (fun _ h ↦ by simp_all) (by simp), Finset.sort_singleton]

/-- `witnessPlan` is a valid route packing plan for `witnessRoute` in the `40 × 20` trunk. -/
theorem witnessPlan_isRoutePackingPlan :
    IsRoutePackingPlan witnessInstance witnessRoute witnessReqs witnessPlan := by
  refine ⟨?_, ?_, ?_, fun _ _ _ _ _ ↦ rfl⟩
  · intro ℓ _
    refine ⟨fun r _ ↦ ?_, fun r hr r' hr' hne ↦
      (witnessPlacements_rearAccessible_of_onboard hr hr' hne).nonOverlapping⟩
    fin_cases r <;>
      simp [witnessPlan, witnessPlacements, witnessInstance, Placement.FitsInBin] <;> norm_num
  · intro t ht r _ hnode r' hr' hne
    have ht8 : t < 8 := ht
    have hr : r ∈ onboardAt witnessInstance witnessRoute witnessReqs t := by
      rw [witness_mem_onboardAt_iff]
      interval_cases t <;> fin_cases r <;> simp_all [witnessRoute, witnessInstance]
    exact witnessPlacements_rearAccessible_of_onboard hr hr' hne.symm
  · intro t ht r _ hnode r' hr' hne
    have ht8 : t < 8 := ht
    have hr : r ∈ onboardAt witnessInstance witnessRoute witnessReqs (t - 1) := by
      rw [witness_mem_onboardAt_iff]
      interval_cases t <;> fin_cases r <;> simp_all [witnessRoute, witnessInstance]
    exact witnessPlacements_rearAccessible_of_onboard hr hr' hne.symm

/-- `witnessRoute` is packing-feasible for `witnessInstance` and `witnessReqs`. -/
theorem witnessRoute_isRoutePackingFeasible :
    IsRoutePackingFeasible witnessInstance witnessRoute witnessReqs :=
  ⟨witnessPlan, witnessPlan_isRoutePackingPlan⟩

private lemma witness_satisfiesNR_at {ℓ : ℕ} (θ : Fin 3 → Fin 3 → Prop)
    (hirr : ∀ r : Fin 3, ¬ θ r r) :
    SatisfiesNR witnessInstance.item (onboardAt witnessInstance witnessRoute witnessReqs ℓ)
      θ witnessPlacements := fun _ hr _ hr' hrel ↦
  witnessPlacements_rearAccessible_of_onboard hr hr' (fun heq ↦ hirr _ (heq ▸ hrel))

/-- `witnessPlacements` satisfies local SOPP feasibility at NDPA `ℓ = 2` and `ℓ = 4`. -/
theorem witness_sopp_feasible_at_ndpas :
    IsSOPPPackingPlan witnessInstance witnessRoute witnessReqs 2 witnessPlacements ∧
      IsSOPPPackingPlan witnessInstance witnessRoute witnessReqs 4 witnessPlacements :=
  ⟨⟨witnessPlan_isRoutePackingPlan.1 2 (by decide),
      witness_satisfiesNR_at _ (fun r h ↦ lt_irrefl _ h),
      witness_satisfiesNR_at _ (fun r h ↦ lt_irrefl _ h)⟩,
   ⟨witnessPlan_isRoutePackingPlan.1 4 (by decide),
      witness_satisfiesNR_at _ (fun r h ↦ lt_irrefl _ h),
      witness_satisfiesNR_at _ (fun r h ↦ lt_irrefl _ h)⟩⟩

end PackingPDP
