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

public import Papers.arxiv_2606_25970.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Route Packing Feasibility via Sequential SOPPs and MOS Heuristic (`arXiv:2606.25970`)

Structural Non-Dominated Packing Arc (NDPA) coverage lemmas, route-level packing feasibility
characterization via Sequences of Open Pickup Points (SOPPs), early-termination and area-bound
rejection criteria, and soundness of the conservative Maximum Open Space (MOS) packing heuristic
for the 2P-PDP in `PackingPDP`.

## Main declarations

- **Structural NDPA coverage & onboard constancy**:
  `IsRoutePackingPlan.eq_of_onboard_interval`, `exists_ndpa_of_isPickupPos`,
  `onboardAt_eq_empty_or_exists_ndpa_of_isDeliveryPos`, `onboardAt_eq_empty_or_exists_ndpa`,
  `exists_ndpa_mem_soppAt`.
- **Sequential SOPP route packing characterization & fleet feasibility**:
  `route_packing_feasible_iff_sopp`, `route_packing_feasible_iff_ordered_sopp`,
  `route_packing_feasible_iff_global_sopp`, `route_packing_feasible_iff_sopp_of_isRoutingFeasible`,
  `not_isRoutePackingFeasible_of_infeasible_sopp`,
  `not_isRoutePackingFeasible_of_no_consistent_extension`,
  `not_isRoutePackingFeasible_of_area_gt_trunk`, `IsFleetPackingFeasible`, `IsFleetFeasible`,
  `isFleetFeasible_iff_sopp`, `fleetTotalCost`, `fleetTotalCost_nonneg`,
  `fleetTotalCost_eq_of_allServed`.
- **Conservative MOS-based packing heuristic**:
  `MOSRect`, `MOSRect.region`, `MOSRect.toPlacement`, `MOSRect.IsValidFreeSpace`,
  `MOSRect.ItemFits`, `MOSRect.isCPFeasibleOn_insert`, `MOSRect.clipByRect`,
  `MOSRect.clipByRect_isValidFreeSpace`, `MOSRect.clipList`, `MOSRect.clipList_isValidFreeSpace`,
  `MOSRect.XDominates`, `MOSRect.XDominates.region_subset`, `MOSRect.XDominates.coords`,
  `MOSRect.xFilter`, `MOSRect.xFilter_isValidFreeSpace`, `MOSRect.initFromBin`,
  `MOSRect.initFromBin_isValidFreeSpace`, `MOSRect.carveAroundList`,
  `MOSRect.carveAroundList_isValidFreeSpace`,
  `bottomLeftLE`, `bottomLeftLE_refl`, `bottomLeftLE_trans`, `bottomLeftLE_total`,
  `IsMOSPlacementStep`, `IsMOSSOPPTrace`, `IsMOSRouteTrace`,
  `IsMOSPlacementStep.isCPFeasibleOn_insert`, `IsMOSSOPPTrace.isSOPPPackingPlan`,
  `IsMOSRouteTrace.isRoutePackingFeasible`.
- **Concrete non-vacuity checks**:
  `witness_route_packing_feasible_via_sopp`, `witness_fleet_feasible_and_cost`,
  `witness_mos_clip_valid`, `witness_mos_carveAroundList_valid`, `witness_mos_step_valid`,
  `infeasibleAreaInstance`, `infeasibleAreaRoute`,
  `infeasibleAreaRoute_not_isRoutePackingFeasible`.

## Source correspondence

- `1main.tex` `\label{sec:problem}`: `IsFleetPackingFeasible`, `IsFleetFeasible`,
  `isFleetFeasible_iff_sopp`, `fleetTotalCost`, `fleetTotalCost_nonneg`,
  `fleetTotalCost_eq_of_allServed`.
- `1main.tex` `\label{sec:alg_ver_sopp}` (`\label{prop:route_feasibility}`, Remark 1,
  `\label{alg:feasibility_check}` line 4): `IsRoutePackingPlan.eq_of_onboard_interval`,
  `exists_ndpa_of_isPickupPos`, `onboardAt_eq_empty_or_exists_ndpa_of_isDeliveryPos`,
  `onboardAt_eq_empty_or_exists_ndpa`, `exists_ndpa_mem_soppAt`,
  `route_packing_feasible_iff_sopp`, `route_packing_feasible_iff_ordered_sopp`,
  `route_packing_feasible_iff_global_sopp`, `not_isRoutePackingFeasible_of_infeasible_sopp`,
  `not_isRoutePackingFeasible_of_no_consistent_extension`,
  `not_isRoutePackingFeasible_of_area_gt_trunk`.
- `2appendix.tex` `\label{sec:app_heu}`: `MOSRect`,
  `MOSRect.IsValidFreeSpace`, `MOSRect.ItemFits`, `MOSRect.isCPFeasibleOn_insert`,
  `MOSRect.clipByRect`, `MOSRect.clipByRect_isValidFreeSpace`, `MOSRect.XDominates`,
  `MOSRect.xFilter`, `MOSRect.initFromBin`, `MOSRect.carveAroundList`, `bottomLeftLE`,
  `IsMOSPlacementStep`, `IsMOSSOPPTrace`, `IsMOSRouteTrace`,
  `IsMOSRouteTrace.isRoutePackingFeasible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace PackingPDP

/-! ### 1. Structural NDPA Coverage and Onboard Interval Constancy -/

section NDPACoverage

variable {N R : Type*}

/-- Along any route packing plan, an item's placement remains constant throughout its entire
onboard interval `[pickupPos inst κ r, deliveryPos inst κ r)`. -/
theorem IsRoutePackingPlan.eq_of_onboard_interval {inst : PDPInstance N R} {κ : List N}
    {S : Finset R} {plan : ℕ → R → Placement} (hplan : IsRoutePackingPlan inst κ S plan)
    (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ)
    (hS : ServesRequestsOnce inst κ S) {r : R} (hr : r ∈ S) {ℓ₁ ℓ₂ : ℕ}
    (h1 : pickupPos inst κ r ≤ ℓ₁) (h12 : ℓ₁ ≤ ℓ₂) (h2 : ℓ₂ < deliveryPos inst κ r) :
    plan ℓ₂ r = plan ℓ₁ r := by
  have hdlt : deliveryPos inst κ r + 1 < κ.length := deliveryPos_succ_lt_length hwf hdep hS hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : ℓ₁ + k + 1 < κ.length - 1 := by omega
    have hmem1 : r ∈ onboardAt inst κ S (ℓ₁ + k) :=
      mem_onboardAt_iff.mpr ⟨hr, by omega, by omega⟩
    have hmem2 : r ∈ onboardAt inst κ S (ℓ₁ + k + 1) :=
      mem_onboardAt_iff.mpr ⟨hr, by omega, by omega⟩
    have hcons := hplan.2.2.2 (ℓ₁ + k) hstep r hmem1 hmem2
    rw [show ℓ₁ + (k + 1) = ℓ₁ + k + 1 from by omega, hcons, ih (by omega) (by omega)]

/-- On a well-formed route serving `S`, the depot endpoints are not pickup positions. -/
private lemma not_isPickupPos_last {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ) :
    ¬ IsPickupPos inst κ S (κ.length - 1) := by
  rintro ⟨_, r, _, hp⟩
  exact hwf.2.2.1 r (hp.symm.trans hdep.getElem_last)

/-- Forward NDPA domination for pickup arcs: every pickup position `ℓ` is followed by (or equals)
an NDPA index `ℓ'` with no intermediate deliveries, so `onboardAt ℓ ⊆ onboardAt ℓ'`. -/
theorem exists_ndpa_of_isPickupPos {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ)
    (hS : ServesRequestsOnce inst κ S) {ℓ : ℕ} (hℓ : ℓ < κ.length - 1)
    (hpick : IsPickupPos inst κ S ℓ) :
    ∃ ℓ' ∈ ndpaIndices inst κ S, ℓ ≤ ℓ' ∧
      onboardAt inst κ S ℓ ⊆ onboardAt inst κ S ℓ' ∧
      ∀ t, ℓ < t → t ≤ ℓ' → ¬ IsDeliveryPos inst κ S t := by
  classical
  have hex : ∃ t, ℓ < t ∧ t < κ.length ∧ ¬ IsPickupPos inst κ S t :=
    ⟨κ.length - 1, hℓ, by have := hdep.1; omega, not_isPickupPos_last hwf hdep⟩
  let t₀ := Nat.find hex
  have ht₀_spec : ℓ < t₀ ∧ t₀ < κ.length ∧ ¬ IsPickupPos inst κ S t₀ := Nat.find_spec hex
  have ht₀_min : ∀ t < t₀, ¬ (ℓ < t ∧ t < κ.length ∧ ¬ IsPickupPos inst κ S t) :=
    fun t ht ↦ Nat.find_min hex ht
  let ℓ' := t₀ - 1
  have hℓ_le : ℓ ≤ ℓ' := by omega
  have hℓ'_succ : ℓ' + 1 = t₀ := by omega
  have hpick_all : ∀ t, ℓ ≤ t → t ≤ ℓ' → IsPickupPos inst κ S t := by
    intro t hlt hle
    rcases eq_or_lt_of_le hlt with rfl | hgt
    · exact hpick
    · by_contra hnp
      exact ht₀_min t (by omega) ⟨hgt, by omega, hnp⟩
  have hpick' : IsPickupPos inst κ S ℓ' := hpick_all ℓ' hℓ_le le_rfl
  obtain ⟨hℓ'_lt, r₀, hr₀S, hr₀_node⟩ := hpick'
  have hr₀_p : pickupPos inst κ r₀ = ℓ' := (pickupPos_eq_iff hS hr₀S hℓ'_lt).mpr hr₀_node
  have hr₀_pd : pickupPos inst κ r₀ < deliveryPos inst κ r₀ := pickupPos_lt_deliveryPos hS hr₀S
  have hr₀_dlt : deliveryPos inst κ r₀ + 1 < κ.length := deliveryPos_succ_lt_length hwf hdep hS hr₀S
  have ht₀_int : t₀ + 1 < κ.length := by omega
  have ht₀_pos : 0 < t₀ := by omega
  have ht₀_deliv : IsDeliveryPos inst κ S t₀ := by
    rcases isPickupPos_or_isDeliveryPos_of_interior hS ht₀_spec.2.1 ht₀_pos ht₀_int with hp | hd
    · exact absurd hp ht₀_spec.2.2
    · exact hd
  have hndpa : ℓ' ∈ ndpaIndices inst κ S := by
    rw [mem_ndpaIndices_iff, isNDPAIndex_iff, hℓ'_succ]
    exact ⟨⟨hℓ'_lt, r₀, hr₀S, hr₀_node⟩, ht₀_deliv⟩
  have hno_deliv : ∀ t, ℓ < t → t ≤ ℓ' → ¬ IsDeliveryPos inst κ S t := by
    intro t hgt hle hd
    exact not_isPickupPos_and_isDeliveryPos hwf ⟨hpick_all t (by omega) hle, hd⟩
  have hsub : onboardAt inst κ S ℓ ⊆ onboardAt inst κ S ℓ' := by
    intro r hr
    rw [mem_onboardAt_iff] at hr ⊢
    refine ⟨hr.1, hr.2.1.trans hℓ_le, ?_⟩
    by_contra hnot
    have hd_le : deliveryPos inst κ r ≤ ℓ' := Nat.le_of_not_lt hnot
    have hd_gt : ℓ < deliveryPos inst κ r := hr.2.2
    exact hno_deliv (deliveryPos inst κ r) hd_gt hd_le
      ⟨deliveryPos_lt_length hS hr.1, r, hr.1, getElem_deliveryPos hS hr.1⟩
  exact ⟨ℓ', hndpa, hℓ_le, hsub, hno_deliv⟩

/-- Backward NDPA domination for delivery arcs: at any delivery position `ℓ < κ.length - 1`, either
the onboard set is empty or some earlier NDPA index `ℓ' < ℓ` covers `onboardAt ℓ` with no pickups
in `(ℓ', ℓ]`. -/
theorem onboardAt_eq_empty_or_exists_ndpa_of_isDeliveryPos {inst : PDPInstance N R} {κ : List N}
    {S : Finset R} (hwf : inst.IsWellFormed)
    (hS : ServesRequestsOnce inst κ S) {ℓ : ℕ} (hℓ : ℓ < κ.length - 1)
    (hdeliv : IsDeliveryPos inst κ S ℓ) :
    onboardAt inst κ S ℓ = ∅ ∨
      ∃ ℓ' ∈ ndpaIndices inst κ S, ℓ' < ℓ ∧
        onboardAt inst κ S ℓ ⊆ onboardAt inst κ S ℓ' ∧
        ∀ t, ℓ' < t → t ≤ ℓ → ¬ IsPickupPos inst κ S t := by
  classical
  by_cases hemp : onboardAt inst κ S ℓ = ∅
  · exact Or.inl hemp
  · right
    obtain ⟨r₀, hr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hr₀_mem := mem_onboardAt_iff.mp hr₀
    have hp₀_lt : pickupPos inst κ r₀ < ℓ := by
      rcases eq_or_lt_of_le hr₀_mem.2.1 with heq | hlt
      · exfalso
        have hp_at : IsPickupPos inst κ S ℓ :=
          ⟨by omega, r₀, hr₀_mem.1, (pickupPos_eq_iff hS hr₀_mem.1 (by omega)).mp heq⟩
        exact not_isPickupPos_and_isDeliveryPos hwf ⟨hp_at, hdeliv⟩
      · exact hlt
    let P : Finset ℕ := (Finset.range ℓ).filter (IsPickupPos inst κ S)
    have hP_ne : P.Nonempty := by
      refine ⟨pickupPos inst κ r₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp₀_lt, ?_⟩⟩
      exact ⟨pickupPos_lt_length hS hr₀_mem.1, r₀, hr₀_mem.1, getElem_pickupPos hS hr₀_mem.1⟩
    let ℓ' := P.max' hP_ne
    have hℓ'_mem : ℓ' ∈ P := Finset.max'_mem P hP_ne
    have hℓ'_filt := Finset.mem_filter.mp hℓ'_mem
    have hℓ'_lt : ℓ' < ℓ := Finset.mem_range.mp hℓ'_filt.1
    have hℓ'_pick : IsPickupPos inst κ S ℓ' := hℓ'_filt.2
    have hno_pick : ∀ t, ℓ' < t → t ≤ ℓ → ¬ IsPickupPos inst κ S t := by
      intro t hgt hle hp
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact not_isPickupPos_and_isDeliveryPos hwf ⟨hp, hdeliv⟩
      · have htP : t ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩
        have hle_max : t ≤ ℓ' := Finset.le_max' P t htP
        omega
    have hℓ'1_pos : 0 < ℓ' + 1 := Nat.succ_pos ℓ'
    have hℓ'1_lt : ℓ' + 1 < κ.length := by omega
    have hℓ'1_int : (ℓ' + 1) + 1 < κ.length := by omega
    have hℓ'1_deliv : IsDeliveryPos inst κ S (ℓ' + 1) := by
      rcases isPickupPos_or_isDeliveryPos_of_interior hS hℓ'1_lt hℓ'1_pos hℓ'1_int with hp | hd
      · exact absurd hp (hno_pick (ℓ' + 1) (by omega) (by omega))
      · exact hd
    have hndpa : ℓ' ∈ ndpaIndices inst κ S := by
      rw [mem_ndpaIndices_iff, isNDPAIndex_iff]
      exact ⟨hℓ'_pick, hℓ'1_deliv⟩
    have hsub : onboardAt inst κ S ℓ ⊆ onboardAt inst κ S ℓ' := by
      intro r hr
      rw [mem_onboardAt_iff] at hr ⊢
      refine ⟨hr.1, ?_, by omega⟩
      by_contra hnot
      have hp_gt : ℓ' < pickupPos inst κ r := Nat.lt_of_not_ge hnot
      exact hno_pick (pickupPos inst κ r) hp_gt hr.2.1
        ⟨pickupPos_lt_length hS hr.1, r, hr.1, getElem_pickupPos hS hr.1⟩
    exact ⟨ℓ', hndpa, hℓ'_lt, hsub, hno_pick⟩

/-- Universal NDPA domination: for every route arc `ℓ < κ.length - 1`, either no items are onboard
at `ℓ` or some NDPA index `ℓ'` has `onboardAt ℓ ⊆ onboardAt ℓ'`. -/
theorem onboardAt_eq_empty_or_exists_ndpa {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ)
    (hS : ServesRequestsOnce inst κ S) {ℓ : ℕ} (hℓ : ℓ < κ.length - 1) :
    onboardAt inst κ S ℓ = ∅ ∨
      ∃ ℓ' ∈ ndpaIndices inst κ S, onboardAt inst κ S ℓ ⊆ onboardAt inst κ S ℓ' := by
  by_cases h0 : ℓ = 0
  · subst h0; exact Or.inl (onboardAt_zero_eq_empty hwf hdep hS)
  · have hpos : 0 < ℓ := Nat.pos_of_ne_zero h0
    have hlt : ℓ < κ.length := by omega
    have hint : ℓ + 1 < κ.length := by omega
    rcases isPickupPos_or_isDeliveryPos_of_interior hS hlt hpos hint with hp | hd
    · obtain ⟨ℓ', hndpa, _, hsub, _⟩ := exists_ndpa_of_isPickupPos hwf hdep hS hℓ hp
      exact Or.inr ⟨ℓ', hndpa, hsub⟩
    · rcases onboardAt_eq_empty_or_exists_ndpa_of_isDeliveryPos hwf hS hℓ hd with
        hemp | ⟨ℓ', hndpa, _, hsub, _⟩
      · exact Or.inl hemp
      · exact Or.inr ⟨ℓ', hndpa, hsub⟩

/-- Every served request belongs to the SOPP of at least one NDPA along the route. -/
theorem exists_ndpa_mem_soppAt {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ)
    (hS : ServesRequestsOnce inst κ S) {r : R} (hr : r ∈ S) :
    ∃ ℓ' ∈ ndpaIndices inst κ S, r ∈ soppAt inst κ S ℓ' := by
  have hp_lt : pickupPos inst κ r < κ.length := pickupPos_lt_length hS hr
  have hd_lt : deliveryPos inst κ r + 1 < κ.length := deliveryPos_succ_lt_length hwf hdep hS hr
  have hpd : pickupPos inst κ r < deliveryPos inst κ r := pickupPos_lt_deliveryPos hS hr
  have hℓ : pickupPos inst κ r < κ.length - 1 := by omega
  have hpick : IsPickupPos inst κ S (pickupPos inst κ r) :=
    ⟨hp_lt, r, hr, getElem_pickupPos hS hr⟩
  obtain ⟨ℓ', hndpa, _, hsub, _⟩ := exists_ndpa_of_isPickupPos hwf hdep hS hℓ hpick
  refine ⟨ℓ', hndpa, hsub ?_⟩
  exact mem_onboardAt_iff.mpr ⟨hr, le_rfl, hpd⟩

end NDPACoverage

/-! ### 2. Route Packing Feasibility via Sequential SOPP Verification -/

section RouteFeasibilityCharacterization

variable {N R : Type*}

/-- Every route packing plan induces local SOPP packing plans at every arc `ℓ < κ.length - 1`. -/
theorem IsRoutePackingPlan.isSOPPPackingPlan {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {plan : ℕ → R → Placement} (hplan : IsRoutePackingPlan inst κ S plan)
    (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ)
    (hS : ServesRequestsOnce inst κ S) {ℓ : ℕ} (hℓ : ℓ < κ.length - 1) :
    IsSOPPPackingPlan inst κ S ℓ (plan ℓ) := by
  refine ⟨hplan.1 ℓ hℓ, ?_, ?_⟩
  · intro r hr r' hr' hnrp
    have hrm := mem_onboardAt_iff.mp hr
    have hr'm := mem_onboardAt_iff.mp hr'
    have hnrp' : pickupPos inst κ r' < pickupPos inst κ r := nrpRel_iff.mp hnrp
    have hne : r' ≠ r := fun heq ↦ by subst heq; exact lt_irrefl _ hnrp'
    have hpr_lt : pickupPos inst κ r < κ.length := pickupPos_lt_length hS hrm.1
    have hr'_on : r' ∈ onboardAt inst κ S (pickupPos inst κ r) :=
      mem_onboardAt_iff.mpr ⟨hr'm.1, le_of_lt hnrp', lt_of_le_of_lt hrm.2.1 hr'm.2.2⟩
    have hacc := hplan.2.1 (pickupPos inst κ r) hpr_lt r hrm.1 (getElem_pickupPos hS hrm.1)
      r' hr'_on hne
    have heq_r := hplan.eq_of_onboard_interval hwf hdep hS hrm.1 le_rfl hrm.2.1 hrm.2.2
    have heq_r' := hplan.eq_of_onboard_interval hwf hdep hS hr'm.1 (le_of_lt hnrp') hrm.2.1
      hr'm.2.2
    rwa [heq_r, heq_r']
  · intro r hr r' hr' hnrd
    have hrm := mem_onboardAt_iff.mp hr
    have hr'm := mem_onboardAt_iff.mp hr'
    have hnrd' : deliveryPos inst κ r < deliveryPos inst κ r' := nrdRel_iff.mp hnrd
    have hne : r' ≠ r := fun heq ↦ by subst heq; exact lt_irrefl _ hnrd'
    have hdr_lt : deliveryPos inst κ r < κ.length := deliveryPos_lt_length hS hrm.1
    have hℓ_le : ℓ ≤ deliveryPos inst κ r - 1 := by omega
    have hr'_on : r' ∈ onboardAt inst κ S (deliveryPos inst κ r - 1) :=
      mem_onboardAt_iff.mpr ⟨hr'm.1, hr'm.2.1.trans hℓ_le, by omega⟩
    have hacc := hplan.2.2.1 (deliveryPos inst κ r) hdr_lt r hrm.1 (getElem_deliveryPos hS hrm.1)
      r' hr'_on hne
    have heq_r := hplan.eq_of_onboard_interval hwf hdep hS hrm.1 hrm.2.1 hℓ_le (by omega)
    have heq_r' := hplan.eq_of_onboard_interval hwf hdep hS hr'm.1 hr'm.2.1 hℓ_le (by omega)
    rwa [← heq_r, ← heq_r']

/-- Every route packing plan agrees across any two arcs where a request is onboard. -/
theorem IsRoutePackingPlan.eq_across_onboard {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    {plan : ℕ → R → Placement} (hplan : IsRoutePackingPlan inst κ S plan)
    (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ)
    (hS : ServesRequestsOnce inst κ S) {ℓ₁ ℓ₂ : ℕ} {r : R}
    (h1 : r ∈ onboardAt inst κ S ℓ₁) (h2 : r ∈ onboardAt inst κ S ℓ₂) :
    plan ℓ₁ r = plan ℓ₂ r := by
  have h1m := mem_onboardAt_iff.mp h1
  have h2m := mem_onboardAt_iff.mp h2
  have e1 := hplan.eq_of_onboard_interval hwf hdep hS h1m.1 le_rfl h1m.2.1 h1m.2.2
  have e2 := hplan.eq_of_onboard_interval hwf hdep hS h2m.1 le_rfl h2m.2.1 h2m.2.2
  exact e1.trans e2.symm

/-- Global-placement characterization: a route is packing-feasible if and only if there exists a
single request-indexed placement assignment `π` that is locally SOPP-feasible at every NDPA. -/
theorem route_packing_feasible_iff_global_sopp
    (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ)
    (hS : ServesRequestsOnce inst κ S) :
    IsRoutePackingFeasible inst κ S ↔
      ∃ π : R → Placement, ∀ ℓ ∈ ndpaIndices inst κ S, IsSOPPPackingPlan inst κ S ℓ π := by
  classical
  constructor
  · rintro ⟨plan, hplan⟩
    let π : R → Placement := fun r ↦ plan (pickupPos inst κ r) r
    refine ⟨π, fun ℓ hℓ ↦ ?_⟩
    have hlt : ℓ < κ.length - 1 := (mem_ndpaIndices_iff.mp hℓ).lt_pred_length
    have hsopp := hplan.isSOPPPackingPlan hwf hdep hS hlt
    have heq : ∀ r ∈ onboardAt inst κ S ℓ, π r = plan ℓ r := by
      intro r hr
      have hm := mem_onboardAt_iff.mp hr
      exact (hplan.eq_of_onboard_interval hwf hdep hS hm.1 le_rfl hm.2.1 hm.2.2).symm
    refine ⟨⟨fun r hr ↦ ?_, fun r hr r' hr' hne ↦ ?_⟩, fun r hr r' hr' hrel ↦ ?_,
      fun r hr r' hr' hrel ↦ ?_⟩
    · rw [heq r hr]; exact hsopp.1.1 r hr
    · rw [heq r hr, heq r' hr']; exact hsopp.1.2 r hr r' hr' hne
    · rw [heq r hr, heq r' hr']; exact hsopp.2.1 r hr r' hr' hrel
    · rw [heq r hr, heq r' hr']; exact hsopp.2.2 r hr r' hr' hrel
  · rintro ⟨π, hπ⟩
    refine ⟨fun _ ↦ π, ?_, ?_, ?_, fun _ _ _ _ _ ↦ rfl⟩
    · intro ℓ hℓ
      rcases onboardAt_eq_empty_or_exists_ndpa hwf hdep hS hℓ with hemp | ⟨ℓ', hndpa, hsub⟩
      · rw [hemp]; exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
          fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      · exact (hπ ℓ' hndpa).1.mono_subset hsub
    · intro t ht r hrS hnode r' hr' hne
      have hp_r : pickupPos inst κ r = t := (pickupPos_eq_iff hS hrS ht).mpr hnode
      have hpd_r : pickupPos inst κ r < deliveryPos inst κ r := pickupPos_lt_deliveryPos hS hrS
      have hd_r : deliveryPos inst κ r + 1 < κ.length := deliveryPos_succ_lt_length hwf hdep hS hrS
      have ht_lt : t < κ.length - 1 := by omega
      have hr_on : r ∈ onboardAt inst κ S t :=
        mem_onboardAt_iff.mpr ⟨hrS, le_of_eq hp_r, by omega⟩
      have hpick : IsPickupPos inst κ S t := ⟨ht, r, hrS, hnode⟩
      obtain ⟨ℓ', hndpa, _, hsub, _⟩ := exists_ndpa_of_isPickupPos hwf hdep hS ht_lt hpick
      have hr'_mem := mem_onboardAt_iff.mp hr'
      have hp_ne : pickupPos inst κ r' ≠ pickupPos inst κ r :=
        fun heq ↦ hne (pickupPos_injOn hwf hS hr'_mem.1 hrS heq)
      have hnrp : nrpRel inst κ r r' := by
        rw [nrpRel_iff]; omega
      exact (hπ ℓ' hndpa).2.1 r (hsub hr_on) r' (hsub hr') hnrp
    · intro t ht r hrS hnode r' hr' hne
      have hd_r : deliveryPos inst κ r = t := (deliveryPos_eq_iff hS hrS ht).mpr hnode
      have hpd_r : pickupPos inst κ r < deliveryPos inst κ r := pickupPos_lt_deliveryPos hS hrS
      have hd_lt : deliveryPos inst κ r + 1 < κ.length := deliveryPos_succ_lt_length hwf hdep hS hrS
      have ht1_lt : t - 1 < κ.length - 1 := by omega
      have hr_on : r ∈ onboardAt inst κ S (t - 1) :=
        mem_onboardAt_iff.mpr ⟨hrS, by omega, by omega⟩
      rcases onboardAt_eq_empty_or_exists_ndpa hwf hdep hS ht1_lt with hemp | ⟨ℓ', hndpa, hsub⟩
      · exact absurd (hemp ▸ hr_on) (Finset.notMem_empty _)
      · have hr'_mem := mem_onboardAt_iff.mp hr'
        have hd_ne : deliveryPos inst κ r' ≠ deliveryPos inst κ r :=
          fun heq ↦ hne (deliveryPos_injOn hwf hS hr'_mem.1 hrS heq)
        have hnrd : nrdRel inst κ r r' := by
          rw [nrdRel_iff]; omega
        exact (hπ ℓ' hndpa).2.2 r (hsub hr_on) r' (hsub hr') hnrd

/-- Route packing feasibility via sequential SOPP verification: a route is packing-feasible if and
only if every NDPA admits a local SOPP packing plan and any two NDPAs assign identical placements
to every shared request. -/
theorem route_packing_feasible_iff_sopp
    (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ)
    (hS : ServesRequestsOnce inst κ S) :
    IsRoutePackingFeasible inst κ S ↔
      ∃ π : ℕ → R → Placement,
        (∀ ℓ ∈ ndpaIndices inst κ S, IsSOPPPackingPlan inst κ S ℓ (π ℓ)) ∧
        (∀ ℓ₁ ∈ ndpaIndices inst κ S, ∀ ℓ₂ ∈ ndpaIndices inst κ S,
          ∀ r ∈ soppAt inst κ S ℓ₁, r ∈ soppAt inst κ S ℓ₂ → π ℓ₁ r = π ℓ₂ r) := by
  classical
  rw [route_packing_feasible_iff_global_sopp inst κ S hwf hdep hS]
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨fun _ ↦ π, hπ, fun _ _ _ _ _ _ _ ↦ rfl⟩
  · rintro ⟨π, hsopp, hcons⟩
    let πG : R → Placement := fun r ↦
      if h : ∃ ℓ ∈ ndpaIndices inst κ S, r ∈ soppAt inst κ S ℓ
      then π h.choose r
      else ⟨0, 0, false⟩
    refine ⟨πG, fun ℓ hℓ ↦ ?_⟩
    have heq : ∀ r ∈ onboardAt inst κ S ℓ, πG r = π ℓ r := by
      intro r hr
      have hex : ∃ ℓ' ∈ ndpaIndices inst κ S, r ∈ soppAt inst κ S ℓ' := ⟨ℓ, hℓ, hr⟩
      simp only [πG, hex, ↓reduceDIte]
      exact hcons hex.choose hex.choose_spec.1 ℓ hℓ r hex.choose_spec.2 hr
    have hlocal := hsopp ℓ hℓ
    refine ⟨⟨fun r hr ↦ ?_, fun r hr r' hr' hne ↦ ?_⟩, fun r hr r' hr' hrel ↦ ?_,
      fun r hr r' hr' hrel ↦ ?_⟩
    · rw [heq r hr]; exact hlocal.1.1 r hr
    · rw [heq r hr, heq r' hr']; exact hlocal.1.2 r hr r' hr' hne
    · rw [heq r hr, heq r' hr']; exact hlocal.2.1 r hr r' hr' hrel
    · rw [heq r hr, heq r' hr']; exact hlocal.2.2 r hr r' hr' hrel

/-- Route packing feasibility formulated directly over the ordered NDPA list
`orderedNDPAIndices inst κ S`. -/
theorem route_packing_feasible_iff_ordered_sopp
    (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ)
    (hS : ServesRequestsOnce inst κ S) :
    IsRoutePackingFeasible inst κ S ↔
      ∃ π : ℕ → R → Placement,
        (∀ ℓ ∈ orderedNDPAIndices inst κ S, IsSOPPPackingPlan inst κ S ℓ (π ℓ)) ∧
        (∀ ℓ₁ ∈ orderedNDPAIndices inst κ S, ∀ ℓ₂ ∈ orderedNDPAIndices inst κ S,
          ∀ r ∈ soppAt inst κ S ℓ₁, r ∈ soppAt inst κ S ℓ₂ → π ℓ₁ r = π ℓ₂ r) := by
  rw [route_packing_feasible_iff_sopp inst κ S hwf hdep hS]
  simp only [mem_orderedNDPAIndices_iff, mem_ndpaIndices_iff]

/-- Corollary of `route_packing_feasible_iff_sopp` under full routing feasibility
`IsRoutingFeasible inst κ S`. -/
theorem route_packing_feasible_iff_sopp_of_isRoutingFeasible
    (inst : PDPInstance N R) (κ : List N) (S : Finset R)
    (hwf : inst.IsWellFormed) (hroute : IsRoutingFeasible inst κ S) :
    IsRoutePackingFeasible inst κ S ↔
      ∃ π : ℕ → R → Placement,
        (∀ ℓ ∈ ndpaIndices inst κ S, IsSOPPPackingPlan inst κ S ℓ (π ℓ)) ∧
        (∀ ℓ₁ ∈ ndpaIndices inst κ S, ∀ ℓ₂ ∈ ndpaIndices inst κ S,
          ∀ r ∈ soppAt inst κ S ℓ₁, r ∈ soppAt inst κ S ℓ₂ → π ℓ₁ r = π ℓ₂ r) :=
  route_packing_feasible_iff_sopp inst κ S hwf hroute.1 hroute.2.1

/-- Early-termination criterion: if any SOPP at an NDPA is locally infeasible, then the route is
packing-infeasible. -/
theorem not_isRoutePackingFeasible_of_infeasible_sopp
    {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ)
    (hS : ServesRequestsOnce inst κ S) {ℓ : ℕ} (hℓ : ℓ ∈ ndpaIndices inst κ S)
    (hinfeas : ¬ IsSOPPPackingFeasible inst κ S ℓ) :
    ¬ IsRoutePackingFeasible inst κ S := by
  intro hfeas
  obtain ⟨π, hsopp, _⟩ := (route_packing_feasible_iff_sopp inst κ S hwf hdep hS).mp hfeas
  exact hinfeas ⟨π ℓ, hsopp ℓ hℓ⟩

/-- Early-termination criterion for sequential consistency: if there is an NDPA `ℓ` such that no
locally feasible SOPP plan at `ℓ` is consistent with every compatible partial assignment on earlier
NDPAs (`ℓ' < ℓ`), then the route is packing-infeasible. -/
theorem not_isRoutePackingFeasible_of_no_consistent_extension
    {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ)
    (hS : ServesRequestsOnce inst κ S) {ℓ : ℕ} (hℓ : ℓ ∈ ndpaIndices inst κ S)
    (hnoext : ∀ πprev : ℕ → R → Placement,
      (∀ ℓ' ∈ ndpaIndices inst κ S, ℓ' < ℓ → IsSOPPPackingPlan inst κ S ℓ' (πprev ℓ')) →
      (∀ ℓ₁ ∈ ndpaIndices inst κ S, ℓ₁ < ℓ → ∀ ℓ₂ ∈ ndpaIndices inst κ S, ℓ₂ < ℓ →
        ∀ r ∈ soppAt inst κ S ℓ₁, r ∈ soppAt inst κ S ℓ₂ → πprev ℓ₁ r = πprev ℓ₂ r) →
      ¬ ∃ πcur : R → Placement, IsSOPPPackingPlan inst κ S ℓ πcur ∧
          ∀ ℓ' ∈ ndpaIndices inst κ S, ℓ' < ℓ →
            ∀ r ∈ soppAt inst κ S ℓ', r ∈ soppAt inst κ S ℓ → πcur r = πprev ℓ' r) :
    ¬ IsRoutePackingFeasible inst κ S := by
  intro hfeas
  obtain ⟨π, hsopp, hcons⟩ := (route_packing_feasible_iff_sopp inst κ S hwf hdep hS).mp hfeas
  refine hnoext π (fun ℓ' hℓ' _ ↦ hsopp ℓ' hℓ') (fun ℓ₁ hℓ₁ _ ℓ₂ hℓ₂ _ ↦ hcons ℓ₁ hℓ₁ ℓ₂ hℓ₂) ?_
  exact ⟨π ℓ, hsopp ℓ hℓ, fun ℓ' hℓ' _ r hr' hr ↦ hcons ℓ hℓ ℓ' hℓ' r hr hr'⟩

/-- Area-check rejection soundness: if the total item area at any NDPA exceeds the vehicle trunk
area (under nonnegative item and trunk dimensions), then the route is packing-infeasible. -/
theorem not_isRoutePackingFeasible_of_area_gt_trunk
    {inst : PDPInstance N R} {κ : List N} {S : Finset R}
    (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ)
    (hS : ServesRequestsOnce inst κ S)
    (hnonneg : ∀ r ∈ S, (inst.item r).IsNonneg) (htrunk : inst.trunk.IsNonneg)
    {ℓ : ℕ} (hℓ : ℓ ∈ ndpaIndices inst κ S)
    (harea : inst.trunk.area < ∑ r ∈ soppAt inst κ S ℓ, (inst.item r).area) :
    ¬ IsRoutePackingFeasible inst κ S := by
  refine not_isRoutePackingFeasible_of_infeasible_sopp hwf hdep hS hℓ ?_
  rintro ⟨π, hgeom, _, _⟩
  have hle := sum_area_le_of_isGeomFeasibleOn hgeom
    (fun r hr ↦ hnonneg r (onboardAt_subset inst κ S ℓ hr)) htrunk.1 htrunk.2
  rw [soppAt_eq_onboardAt] at harea
  linarith

/-- Fleet-level packing feasibility: every deployed vehicle route satisfies (P1)--(P3). -/
def IsFleetPackingFeasible {V : Type*} (inst : PDPInstance N R) (vehicles : Finset V)
    (routes : V → List N) (assigned : V → Finset R) : Prop :=
  ∀ v ∈ vehicles, IsRoutePackingFeasible inst (routes v) (assigned v)
theorem isFleetPackingFeasible_def {V : Type*} (inst : PDPInstance N R) (vehicles : Finset V)
    (routes : V → List N) (assigned : V → Finset R) :
    IsFleetPackingFeasible inst vehicles routes assigned =
      (∀ v ∈ vehicles, IsRoutePackingFeasible inst (routes v) (assigned v)) := rfl
@[simp, grind =] theorem isFleetPackingFeasible_iff {V : Type*} {inst : PDPInstance N R}
    {vehicles : Finset V} {routes : V → List N} {assigned : V → Finset R} :
    IsFleetPackingFeasible inst vehicles routes assigned ↔
      ∀ v ∈ vehicles, IsRoutePackingFeasible inst (routes v) (assigned v) := Iff.rfl

/-- Combined fleet-level 2P-PDP feasibility enforcing both routing conditions (R1)--(R3) on
served requests `reqs` and packing conditions (P1)--(P3) on every vehicle route (§3). -/
def IsFleetFeasible {V : Type*} (inst : PDPInstance N R) (vehicles : Finset V)
    (reqs : Finset R) (routes : V → List N) (assigned : V → Finset R) : Prop :=
  IsFleetRoutingFeasible inst vehicles reqs routes assigned ∧
    IsFleetPackingFeasible inst vehicles routes assigned
theorem isFleetFeasible_def {V : Type*} (inst : PDPInstance N R) (vehicles : Finset V)
    (reqs : Finset R) (routes : V → List N) (assigned : V → Finset R) :
    IsFleetFeasible inst vehicles reqs routes assigned =
      (IsFleetRoutingFeasible inst vehicles reqs routes assigned ∧
        IsFleetPackingFeasible inst vehicles routes assigned) := rfl
@[simp, grind =] theorem isFleetFeasible_iff {V : Type*} {inst : PDPInstance N R}
    {vehicles : Finset V} {reqs : Finset R} {routes : V → List N} {assigned : V → Finset R} :
    IsFleetFeasible inst vehicles reqs routes assigned ↔
      IsFleetRoutingFeasible inst vehicles reqs routes assigned ∧
        IsFleetPackingFeasible inst vehicles routes assigned := Iff.rfl

/-- Fleet-level 2P-PDP feasibility via per-vehicle sequential SOPP verification: under
well-formedness, `IsFleetFeasible` holds if and only if fleet routing holds and every vehicle
admits consistent local SOPP packing plans across all its NDPAs. -/
theorem isFleetFeasible_iff_sopp {V : Type*} (inst : PDPInstance N R) (vehicles : Finset V)
    (reqs : Finset R) (routes : V → List N) (assigned : V → Finset R)
    (hwf : inst.IsWellFormed) :
    IsFleetFeasible inst vehicles reqs routes assigned ↔
      IsFleetRoutingFeasible inst vehicles reqs routes assigned ∧
        ∀ v ∈ vehicles, ∃ π : ℕ → R → Placement,
          (∀ ℓ ∈ ndpaIndices inst (routes v) (assigned v),
            IsSOPPPackingPlan inst (routes v) (assigned v) ℓ (π ℓ)) ∧
          (∀ ℓ₁ ∈ ndpaIndices inst (routes v) (assigned v),
            ∀ ℓ₂ ∈ ndpaIndices inst (routes v) (assigned v),
              ∀ r ∈ soppAt inst (routes v) (assigned v) ℓ₁,
                r ∈ soppAt inst (routes v) (assigned v) ℓ₂ → π ℓ₁ r = π ℓ₂ r) := by
  rw [isFleetFeasible_iff, isFleetPackingFeasible_iff]
  refine and_congr_right fun hroute ↦ ?_
  refine forall₂_congr fun v hv ↦ ?_
  exact route_packing_feasible_iff_sopp_of_isRoutingFeasible inst (routes v) (assigned v) hwf
    (hroute.1 v hv)

/-- Total 2P-PDP objective cost (§3): vehicle deployment cost `cDeploy * |vehicles|`, operating
distance cost `cOper * ∑ v ∈ vehicles, routeDistance inst (routes v)`, and unserved-request penalty
`cPenalty * |allReqs \ reqs|`. -/
def fleetTotalCost {V : Type*} [DecidableEq R] (inst : PDPInstance N R) (allReqs : Finset R)
    (cDeploy cOper cPenalty : ℝ) (vehicles : Finset V) (reqs : Finset R)
    (routes : V → List N) : ℝ :=
  cDeploy * (vehicles.card : ℝ) +
    cOper * ∑ v ∈ vehicles, routeDistance inst (routes v) +
    cPenalty * ((allReqs \ reqs).card : ℝ)
theorem fleetTotalCost_def {V : Type*} [DecidableEq R] (inst : PDPInstance N R)
    (allReqs : Finset R) (cDeploy cOper cPenalty : ℝ) (vehicles : Finset V) (reqs : Finset R)
    (routes : V → List N) :
    fleetTotalCost inst allReqs cDeploy cOper cPenalty vehicles reqs routes =
      cDeploy * (vehicles.card : ℝ) +
        cOper * ∑ v ∈ vehicles, routeDistance inst (routes v) +
        cPenalty * ((allReqs \ reqs).card : ℝ) := rfl

/-- Nonnegativity of `fleetTotalCost` under nonnegative cost rates and distances. -/
theorem fleetTotalCost_nonneg {V : Type*} [DecidableEq R] {inst : PDPInstance N R}
    {allReqs : Finset R} {cDeploy cOper cPenalty : ℝ} {vehicles : Finset V} {reqs : Finset R}
    {routes : V → List N} (hcD : 0 ≤ cDeploy) (hcO : 0 ≤ cOper) (hcP : 0 ≤ cPenalty)
    (hdist : ∀ u v : N, 0 ≤ inst.dist u v) :
    0 ≤ fleetTotalCost inst allReqs cDeploy cOper cPenalty vehicles reqs routes := by
  have hsum : 0 ≤ ∑ v ∈ vehicles, routeDistance inst (routes v) := by
    refine Finset.sum_nonneg fun v _ ↦ ?_
    rw [routeDistance_def]
    exact List.sum_nonneg fun d hd ↦ by
      rcases List.mem_map.mp hd with ⟨a, _, rfl⟩
      exact hdist a.1 a.2
  rw [fleetTotalCost_def]
  exact add_nonneg
    (add_nonneg (mul_nonneg hcD (Nat.cast_nonneg _)) (mul_nonneg hcO hsum))
    (mul_nonneg hcP (Nat.cast_nonneg _))

/-- When all requests in `allReqs` are served (`allReqs ⊆ reqs`), the penalty term vanishes. -/
theorem fleetTotalCost_eq_of_allServed {V : Type*} [DecidableEq R] (inst : PDPInstance N R)
    {allReqs : Finset R} (cDeploy cOper cPenalty : ℝ) (vehicles : Finset V) {reqs : Finset R}
    (routes : V → List N) (hall : allReqs ⊆ reqs) :
    fleetTotalCost inst allReqs cDeploy cOper cPenalty vehicles reqs routes =
      cDeploy * (vehicles.card : ℝ) +
        cOper * ∑ v ∈ vehicles, routeDistance inst (routes v) := by
  rw [fleetTotalCost_def, Finset.sdiff_eq_empty_iff_subset.mpr hall, Finset.card_empty,
    Nat.cast_zero, mul_zero, add_zero]

end RouteFeasibilityCharacterization

/-! ### 3. Conservative MOS-Based Packing Heuristic -/

/-- A Maximum Open Space (MOS) free rectangle `M = (x, y, w, h)` in the vehicle trunk. -/
@[ext] structure MOSRect where
  /-- x-coordinate of the bottom-left corner of the open space. -/
  x : ℝ
  /-- y-coordinate of the bottom-left corner of the open space. -/
  y : ℝ
  /-- Width of the open space along the x-axis. -/
  w : ℝ
  /-- Length (depth) of the open space along the y-axis. -/
  h : ℝ

/-- Closed rectangular region `[M.x, M.x + M.w] × [M.y, M.y + M.h]` in `ℝ × ℝ`. -/
def MOSRect.region (M : MOSRect) : Set (ℝ × ℝ) :=
  Set.Icc M.x (M.x + M.w) ×ˢ Set.Icc M.y (M.y + M.h)
theorem MOSRect.region_def (M : MOSRect) :
    M.region = Set.Icc M.x (M.x + M.w) ×ˢ Set.Icc M.y (M.y + M.h) := rfl
@[simp, grind =] theorem MOSRect.mem_region_iff {M : MOSRect} {pt : ℝ × ℝ} :
    pt ∈ M.region ↔ (M.x ≤ pt.1 ∧ pt.1 ≤ M.x + M.w) ∧ (M.y ≤ pt.2 ∧ pt.2 ≤ M.y + M.h) := Iff.rfl

/-- Candidate placement at the bottom-left corner of `M` with orientation `rot`. -/
def MOSRect.toPlacement (M : MOSRect) (rot : Bool) : Placement := ⟨M.x, M.y, rot⟩
theorem MOSRect.toPlacement_def (M : MOSRect) (rot : Bool) :
    M.toPlacement rot = ⟨M.x, M.y, rot⟩ := rfl
@[simp] theorem MOSRect.toPlacement_x (M : MOSRect) (rot : Bool) :
    (M.toPlacement rot).x = M.x := rfl
@[simp] theorem MOSRect.toPlacement_y (M : MOSRect) (rot : Bool) :
    (M.toPlacement rot).y = M.y := rfl
@[simp] theorem MOSRect.toPlacement_rotated (M : MOSRect) (rot : Bool) :
    (M.toPlacement rot).rotated = rot := rfl
@[simp] theorem MOSRect.toPlacement_effWidth_false (M : MOSRect) (it : RectItem) :
    (M.toPlacement false).effWidth it = it.width := rfl
@[simp] theorem MOSRect.toPlacement_effWidth_true (M : MOSRect) (it : RectItem) :
    (M.toPlacement true).effWidth it = it.length := rfl
@[simp] theorem MOSRect.toPlacement_effLength_false (M : MOSRect) (it : RectItem) :
    (M.toPlacement false).effLength it = it.length := rfl
@[simp] theorem MOSRect.toPlacement_effLength_true (M : MOSRect) (it : RectItem) :
    (M.toPlacement true).effLength it = it.width := rfl

/-- Geometric validity of an MOS `M` as a free subspace of bin `B` disjoint in interior from all
already-placed items in `placed`. -/
def MOSRect.IsValidFreeSpace {ι : Type*} (M : MOSRect) (B : RectBin) (item : ι → RectItem)
    (placed : Finset ι) (π : ι → Placement) : Prop :=
  0 ≤ M.x ∧ 0 ≤ M.y ∧ 0 ≤ M.w ∧ 0 ≤ M.h ∧ M.x + M.w ≤ B.width ∧ M.y + M.h ≤ B.length ∧
    ∀ j ∈ placed, (M.toPlacement false).NonOverlapping ⟨M.w, M.h⟩ (π j) (item j)
theorem MOSRect.isValidFreeSpace_def {ι : Type*} (M : MOSRect) (B : RectBin) (item : ι → RectItem)
    (placed : Finset ι) (π : ι → Placement) :
    M.IsValidFreeSpace B item placed π =
      (0 ≤ M.x ∧ 0 ≤ M.y ∧ 0 ≤ M.w ∧ 0 ≤ M.h ∧ M.x + M.w ≤ B.width ∧ M.y + M.h ≤ B.length ∧
        ∀ j ∈ placed, (M.toPlacement false).NonOverlapping ⟨M.w, M.h⟩ (π j) (item j)) := rfl
@[simp, grind =] theorem MOSRect.isValidFreeSpace_iff {ι : Type*} {M : MOSRect} {B : RectBin}
    {item : ι → RectItem} {placed : Finset ι} {π : ι → Placement} :
    M.IsValidFreeSpace B item placed π ↔
      0 ≤ M.x ∧ 0 ≤ M.y ∧ 0 ≤ M.w ∧ 0 ≤ M.h ∧ M.x + M.w ≤ B.width ∧ M.y + M.h ≤ B.length ∧
        ∀ j ∈ placed, (M.toPlacement false).NonOverlapping ⟨M.w, M.h⟩ (π j) (item j) := Iff.rfl

/-- Whether item `it` under rotation `rot` fits inside MOS `M`. -/
def MOSRect.ItemFits (M : MOSRect) (it : RectItem) (rot : Bool) : Prop :=
  (M.toPlacement rot).effWidth it ≤ M.w ∧ (M.toPlacement rot).effLength it ≤ M.h
theorem MOSRect.itemFits_def (M : MOSRect) (it : RectItem) (rot : Bool) :
    M.ItemFits it rot =
      ((M.toPlacement rot).effWidth it ≤ M.w ∧ (M.toPlacement rot).effLength it ≤ M.h) := rfl
@[simp, grind =] theorem MOSRect.itemFits_iff {M : MOSRect} {it : RectItem} {rot : Bool} :
    M.ItemFits it rot ↔
      (M.toPlacement rot).effWidth it ≤ M.w ∧ (M.toPlacement rot).effLength it ≤ M.h := Iff.rfl

/-- Initial full-bin MOS `(0, 0, B.width, B.length)`. -/
def MOSRect.initFromBin (B : RectBin) : MOSRect := ⟨0, 0, B.width, B.length⟩
theorem MOSRect.initFromBin_def (B : RectBin) :
    MOSRect.initFromBin B = ⟨0, 0, B.width, B.length⟩ := rfl

/-- The initial full-bin MOS is a valid free space when no items are placed and `B` is nonnegative.
-/
theorem MOSRect.initFromBin_isValidFreeSpace {ι : Type*} {B : RectBin} (hB : B.IsNonneg)
    (item : ι → RectItem) (π : ι → Placement) :
    (MOSRect.initFromBin B).IsValidFreeSpace B item ∅ π := by
  refine ⟨le_rfl, le_rfl, hB.1, hB.2, by simp [initFromBin_def], by simp [initFromBin_def], ?_⟩
  intro j hj
  exact absurd hj (Finset.notMem_empty _)

/-- A valid MOS containing an item yields a bin-contained placement non-overlapping with all
already-placed items. -/
theorem MOSRect.fitsInBin_and_nonOverlapping {ι : Type*} {M : MOSRect} {B : RectBin}
    {item : ι → RectItem} {placed : Finset ι} {π : ι → Placement}
    (hvalid : M.IsValidFreeSpace B item placed π) {it : RectItem} {rot : Bool}
    (hfit : M.ItemFits it rot) :
    (M.toPlacement rot).FitsInBin it B ∧
      ∀ k ∈ placed, (M.toPlacement rot).NonOverlapping it (π k) (item k) := by
  obtain ⟨hx, hy, _, _, hxw, hyh, hnov⟩ := hvalid
  obtain ⟨hw, hl⟩ := hfit
  have hsub : (M.toPlacement rot).FitsInRect it (M.toPlacement false) ⟨M.w, M.h⟩ := by
    simp only [Placement.fitsInRect_iff, toPlacement_x, toPlacement_y,
      toPlacement_effWidth_false, toPlacement_effLength_false]
    exact ⟨le_rfl, le_rfl, by linarith, by linarith⟩
  refine ⟨⟨hx, hy, ?_, ?_⟩, fun k hk ↦ ?_⟩
  · simp only [toPlacement_x]; linarith
  · simp only [toPlacement_y]; linarith
  have hself : (π k).FitsInRect (item k) (π k) (item k) := by
    simp only [Placement.fitsInRect_iff]
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  exact Placement.NonOverlapping.of_fitsInRect hsub hself (hnov k hk)

/-- MOS candidate soundness: placing a new unfixed item `j ∉ placed` at a valid free space `M`
where it fits and satisfies NR-p and NR-d with all items in `placed` extends `IsCPFeasibleOn` from
`placed` to `insert j placed`. -/
theorem MOSRect.isCPFeasibleOn_insert {ι : Type*} [DecidableEq ι] {M : MOSRect} {B : RectBin}
    {item : ι → RectItem} {placed Jfix : Finset ι} {θp θd : ι → ι → Prop}
    {fixed π : ι → Placement} {j : ι} {rot : Bool}
    (hj_not : j ∉ placed) (hj_unfix : j ∉ Jfix)
    (hirrp : ¬ θp j j) (hirrd : ¬ θd j j)
    (hcp : IsCPFeasibleOn B item placed θp θd Jfix fixed π)
    (hvalid : M.IsValidFreeSpace B item placed π)
    (hfit : M.ItemFits (item j) rot)
    (hnrp_out : ∀ k ∈ placed, θp j k →
      (M.toPlacement rot).RearAccessibleOver (item j) (π k) (item k))
    (hnrp_in : ∀ k ∈ placed, θp k j →
      (π k).RearAccessibleOver (item k) (M.toPlacement rot) (item j))
    (hnrd_out : ∀ k ∈ placed, θd j k →
      (M.toPlacement rot).RearAccessibleOver (item j) (π k) (item k))
    (hnrd_in : ∀ k ∈ placed, θd k j →
      (π k).RearAccessibleOver (item k) (M.toPlacement rot) (item j)) :
    IsCPFeasibleOn B item (insert j placed) θp θd Jfix fixed
      (Function.update π j (M.toPlacement rot)) := by
  obtain ⟨hfitB, hnov_j⟩ := M.fitsInBin_and_nonOverlapping hvalid hfit
  have hupd_ne : ∀ k ∈ placed, Function.update π j (M.toPlacement rot) k = π k := by
    intro k hk
    exact Function.update_of_ne (fun hkj ↦ by subst hkj; exact hj_not hk) _ _
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · simpa using hfitB
    · rw [hupd_ne k hk']; exact hcp.1.1 k hk'
  · intro k₁ hk₁ k₂ hk₂ hne
    rcases Finset.mem_insert.mp hk₁ with rfl | hk₁' <;>
      rcases Finset.mem_insert.mp hk₂ with rfl | hk₂'
    · exact absurd rfl hne
    · rw [Function.update_self, hupd_ne k₂ hk₂']; exact hnov_j k₂ hk₂'
    · rw [Function.update_self, hupd_ne k₁ hk₁']; exact (hnov_j k₁ hk₁').symm
    · rw [hupd_ne k₁ hk₁', hupd_ne k₂ hk₂']; exact hcp.1.2 k₁ hk₁' k₂ hk₂' hne
  · intro k₁ hk₁ k₂ hk₂ hrel
    rcases Finset.mem_insert.mp hk₁ with rfl | hk₁' <;>
      rcases Finset.mem_insert.mp hk₂ with rfl | hk₂'
    · exact absurd hrel hirrp
    · rw [Function.update_self, hupd_ne k₂ hk₂']; exact hnrp_out k₂ hk₂' hrel
    · rw [Function.update_self, hupd_ne k₁ hk₁']; exact hnrp_in k₁ hk₁' hrel
    · rw [hupd_ne k₁ hk₁', hupd_ne k₂ hk₂']; exact hcp.2.1 k₁ hk₁' k₂ hk₂' hrel
  · intro k₁ hk₁ k₂ hk₂ hrel
    rcases Finset.mem_insert.mp hk₁ with rfl | hk₁' <;>
      rcases Finset.mem_insert.mp hk₂ with rfl | hk₂'
    · exact absurd hrel hirrd
    · rw [Function.update_self, hupd_ne k₂ hk₂']; exact hnrd_out k₂ hk₂' hrel
    · rw [Function.update_self, hupd_ne k₁ hk₁']; exact hnrd_in k₁ hk₁' hrel
    · rw [hupd_ne k₁ hk₁', hupd_ne k₂ hk₂']; exact hcp.2.2.1 k₁ hk₁' k₂ hk₂' hrel
  · intro k hk hfix
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact absurd hfix hj_unfix
    · rw [hupd_ne k hk']; exact hcp.2.2.2 k hk' hfix

/-- Residual MOS clipping operation: given an MOS `M` and a newly placed rectangle `(p, it)`,
returns `[M]` if `M` does not overlap `(p, it)`, or otherwise up to 4 non-degenerate residual
rectangles (left, right, front, rear) carved around `(p, it)`. -/
noncomputable def MOSRect.clipByRect (M : MOSRect) (p : Placement) (it : RectItem) :
    List MOSRect := by
  classical
  exact if (M.toPlacement false).NonOverlapping ⟨M.w, M.h⟩ p it then [M]
  else
    let left : List MOSRect :=
      if M.x < p.x then [⟨M.x, M.y, p.x - M.x, M.h⟩] else []
    let right : List MOSRect :=
      if p.x + p.effWidth it < M.x + M.w then
        [⟨p.x + p.effWidth it, M.y, M.x + M.w - (p.x + p.effWidth it), M.h⟩]
      else []
    let front : List MOSRect :=
      if M.y < p.y then [⟨M.x, M.y, M.w, p.y - M.y⟩] else []
    let rear : List MOSRect :=
      if p.y + p.effLength it < M.y + M.h then
        [⟨M.x, p.y + p.effLength it, M.w, M.y + M.h - (p.y + p.effLength it)⟩]
      else []
    left ++ right ++ front ++ rear

theorem MOSRect.clipByRect_def (M : MOSRect) (p : Placement) (it : RectItem) :
    M.clipByRect p it = (by
      classical
      exact if (M.toPlacement false).NonOverlapping ⟨M.w, M.h⟩ p it then [M]
      else
        (if M.x < p.x then [⟨M.x, M.y, p.x - M.x, M.h⟩] else []) ++
        (if p.x + p.effWidth it < M.x + M.w then
          [⟨p.x + p.effWidth it, M.y, M.x + M.w - (p.x + p.effWidth it), M.h⟩] else []) ++
        (if M.y < p.y then [⟨M.x, M.y, M.w, p.y - M.y⟩] else []) ++
        (if p.y + p.effLength it < M.y + M.h then
          [⟨M.x, p.y + p.effLength it, M.w, M.y + M.h - (p.y + p.effLength it)⟩] else [])) := rfl

private lemma mos_subrect_valid {ι : Type*} {M M' : MOSRect} {B : RectBin}
    {item : ι → RectItem} {placed : Finset ι} {π : ι → Placement}
    (hvalid : M.IsValidFreeSpace B item placed π)
    (hsub : M.x ≤ M'.x ∧ M.y ≤ M'.y ∧ 0 ≤ M'.w ∧ 0 ≤ M'.h ∧
      M'.x + M'.w ≤ M.x + M.w ∧ M'.y + M'.h ≤ M.y + M.h) :
    M'.IsValidFreeSpace B item placed π := by
  obtain ⟨hx, hy, _, _, hxw, hyh, hnov⟩ := hvalid
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsub
  have hfit : (M'.toPlacement false).FitsInRect ⟨M'.w, M'.h⟩ (M.toPlacement false) ⟨M.w, M.h⟩ := by
    simp only [Placement.fitsInRect_iff, MOSRect.toPlacement_x, MOSRect.toPlacement_y,
      MOSRect.toPlacement_effWidth_false, MOSRect.toPlacement_effLength_false]
    exact ⟨h1, h2, h5, h6⟩
  refine ⟨by linarith, by linarith, h3, h4, by linarith, by linarith, fun k hk ↦ ?_⟩
  have hself : (π k).FitsInRect (item k) (π k) (item k) := by
    simp only [Placement.fitsInRect_iff]
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  exact Placement.NonOverlapping.of_fitsInRect hfit hself (hnov k hk)

/-- Every residual MOS produced by `MOSRect.clipByRect` is a valid free space for `insert j placed`
when `π j = p`. -/
theorem MOSRect.clipByRect_isValidFreeSpace {ι : Type*} [DecidableEq ι] {M M' : MOSRect}
    {B : RectBin} {item : ι → RectItem} {placed : Finset ι} {π : ι → Placement}
    {j : ι} {p : Placement}
    (hvalid : M.IsValidFreeSpace B item placed π)
    (hM' : M' ∈ M.clipByRect p (item j)) :
    M'.IsValidFreeSpace B item (insert j placed) (Function.update π j p) := by
  classical
  have hupd_ne : ∀ k ∈ placed, k ≠ j → Function.update π j p k = π k := fun k _ hne ↦
    Function.update_of_ne hne p π
  have hfinish :
      (M'.IsValidFreeSpace B item placed π) →
      ((M'.toPlacement false).NonOverlapping ⟨M'.w, M'.h⟩ p (item j)) →
      M'.IsValidFreeSpace B item (insert j placed) (Function.update π j p) := by
    intro hv hnov_p
    refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, fun k hk ↦ ?_⟩
    by_cases hkj : k = j
    · subst hkj; simpa using hnov_p
    · have hk' : k ∈ placed := (Finset.mem_insert.mp hk).resolve_left hkj
      rw [hupd_ne k hk' hkj]
      exact hv.2.2.2.2.2.2 k hk'
  rw [clipByRect_def] at hM'
  by_cases hnov : (M.toPlacement false).NonOverlapping ⟨M.w, M.h⟩ p (item j)
  · simp only [hnov, ↓reduceIte, List.mem_singleton] at hM'
    subst hM'
    exact hfinish hvalid hnov
  · simp only [hnov, ↓reduceIte, List.mem_append] at hM'
    simp only [Placement.nonOverlapping_iff, toPlacement_x, toPlacement_y,
      toPlacement_effWidth_false, toPlacement_effLength_false] at hnov
    push Not at hnov
    obtain ⟨hno1, hno2, hno3, hno4⟩ := hnov
    have hMw : 0 ≤ M.w := hvalid.2.2.1
    have hMh : 0 ≤ M.h := hvalid.2.2.2.1
    rcases hM' with ((hL | hR) | hF) | hB
    · split_ifs at hL with hcond
      · simp only [List.mem_singleton] at hL; subst hL
        refine hfinish (mos_subrect_valid hvalid
          ⟨le_rfl, le_rfl, by linarith, hMh, by linarith, le_rfl⟩) ?_
        simp only [Placement.nonOverlapping_iff, toPlacement_x, toPlacement_y,
          toPlacement_effWidth_false, toPlacement_effLength_false]
        exact Or.inl (by linarith)
      · simp at hL
    · split_ifs at hR with hcond
      · simp only [List.mem_singleton] at hR; subst hR
        refine hfinish (mos_subrect_valid hvalid
          ⟨by linarith, le_rfl, by linarith, hMh, by linarith, le_rfl⟩) ?_
        simp only [Placement.nonOverlapping_iff, toPlacement_x, toPlacement_y,
          toPlacement_effWidth_false, toPlacement_effLength_false]
        exact Or.inr (Or.inl (by linarith))
      · simp at hR
    · split_ifs at hF with hcond
      · simp only [List.mem_singleton] at hF; subst hF
        refine hfinish (mos_subrect_valid hvalid
          ⟨le_rfl, le_rfl, hMw, by linarith, le_rfl, by linarith⟩) ?_
        simp only [Placement.nonOverlapping_iff, toPlacement_x, toPlacement_y,
          toPlacement_effWidth_false, toPlacement_effLength_false]
        exact Or.inr (Or.inr (Or.inl (by linarith)))
      · simp at hF
    · split_ifs at hB with hcond
      · simp only [List.mem_singleton] at hB; subst hB
        refine hfinish (mos_subrect_valid hvalid
          ⟨le_rfl, by linarith, hMw, by linarith, le_rfl, by linarith⟩) ?_
        simp only [Placement.nonOverlapping_iff, toPlacement_x, toPlacement_y,
          toPlacement_effWidth_false, toPlacement_effLength_false]
        exact Or.inr (Or.inr (Or.inr (by linarith)))
      · simp at hB

/-- List-level MOS clipping update across an entire MOS list `ms`. -/
noncomputable def MOSRect.clipList (ms : List MOSRect) (p : Placement) (it : RectItem) :
    List MOSRect :=
  ms.flatMap (fun M ↦ M.clipByRect p it)
theorem MOSRect.clipList_def (ms : List MOSRect) (p : Placement) (it : RectItem) :
    MOSRect.clipList ms p it = ms.flatMap (fun M ↦ M.clipByRect p it) := rfl

/-- List-level MOS clipping preserves free-space validity across all residual MOSs. -/
theorem MOSRect.clipList_isValidFreeSpace {ι : Type*} [DecidableEq ι] {ms : List MOSRect}
    {B : RectBin} {item : ι → RectItem} {placed : Finset ι} {π : ι → Placement}
    {j : ι} {p : Placement}
    (hvalid : ∀ M ∈ ms, M.IsValidFreeSpace B item placed π) :
    ∀ M' ∈ MOSRect.clipList ms p (item j),
      M'.IsValidFreeSpace B item (insert j placed) (Function.update π j p) := by
  intro M' hM'
  rw [clipList_def, List.mem_flatMap] at hM'
  obtain ⟨M, hM, hclip⟩ := hM'
  exact M.clipByRect_isValidFreeSpace (hvalid M hM) hclip

/-- The `x`-aligned MOS dominance relation: `M₁` dominates `M₂` when they share the same
`x`-coordinate and `M₂.region ⊆ M₁.region`. -/
def MOSRect.XDominates (M₁ M₂ : MOSRect) : Prop :=
  M₁.x = M₂.x ∧ M₂.region ⊆ M₁.region
theorem MOSRect.xDominates_def (M₁ M₂ : MOSRect) :
    M₁.XDominates M₂ = (M₁.x = M₂.x ∧ M₂.region ⊆ M₁.region) := rfl
@[simp, grind =] theorem MOSRect.xDominates_iff {M₁ M₂ : MOSRect} :
    M₁.XDominates M₂ ↔ M₁.x = M₂.x ∧ M₂.region ⊆ M₁.region := Iff.rfl

/-- Any item region contained in a dominated MOS `M₂` is also contained in the dominating
MOS `M₁`. -/
theorem MOSRect.XDominates.region_subset {M₁ M₂ : MOSRect} (hdom : M₁.XDominates M₂)
    {p : Placement} {it : RectItem} (hsub : p.region it ⊆ M₂.region) :
    p.region it ⊆ M₁.region :=
  hsub.trans hdom.2

/-- If `M₁` `x`-dominates `M₂` and `M₂` has nonnegative dimensions, then `M₁` is at least as wide
as `M₂` and its `y`-interval contains that of `M₂`. -/
theorem MOSRect.XDominates.coords {M₁ M₂ : MOSRect} (hdom : M₁.XDominates M₂)
    (hw : 0 ≤ M₂.w) (hh : 0 ≤ M₂.h) :
    M₁.x = M₂.x ∧ M₂.w ≤ M₁.w ∧ M₁.y ≤ M₂.y ∧ M₂.y + M₂.h ≤ M₁.y + M₁.h := by
  have h0 : (M₂.x, M₂.y) ∈ M₁.region := hdom.2 ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
  have h1 : (M₂.x + M₂.w, M₂.y + M₂.h) ∈ M₁.region :=
    hdom.2 ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩
  exact ⟨hdom.1, by linarith [hdom.1, h1.1.2], h0.2.1, h1.2.2⟩

/-- The `x`-aligned dominance filter retaining only MOSs not strictly dominated by another MOS in
`ms`. -/
noncomputable def MOSRect.xFilter (ms : List MOSRect) : List MOSRect := by
  classical
  exact ms.filter (fun M ↦ decide (¬ ∃ M' ∈ ms, M' ≠ M ∧ M'.XDominates M))
theorem MOSRect.xFilter_def (ms : List MOSRect) :
    MOSRect.xFilter ms = (by
      classical
      exact ms.filter (fun M ↦ decide (¬ ∃ M' ∈ ms, M' ≠ M ∧ M'.XDominates M))) := rfl

/-- The `x`-aligned dominance filter only discards elements, so it preserves free-space validity.
-/
theorem MOSRect.xFilter_isValidFreeSpace {ι : Type*} {ms : List MOSRect} {B : RectBin}
    {item : ι → RectItem} {placed : Finset ι} {π : ι → Placement}
    (hvalid : ∀ M ∈ ms, M.IsValidFreeSpace B item placed π) :
    ∀ M ∈ MOSRect.xFilter ms, M.IsValidFreeSpace B item placed π := by
  classical
  intro M hM
  rw [xFilter_def, List.mem_filter] at hM
  exact hvalid M hM.1

/-- Constructive MOS initialization around a list `fixedList` of inherited fixed items
(Algorithm B1, line 4): starts from `[MOSRect.initFromBin B]` and iteratively carves and
`x`-filters around each fixed rectangle. -/
noncomputable def MOSRect.carveAroundList {ι : Type*} (B : RectBin) (item : ι → RectItem)
    (π : ι → Placement) (fixedList : List ι) : List MOSRect :=
  fixedList.foldl (fun ms j ↦ MOSRect.xFilter (MOSRect.clipList ms (π j) (item j)))
    [MOSRect.initFromBin B]

theorem MOSRect.carveAroundList_def {ι : Type*} (B : RectBin) (item : ι → RectItem)
    (π : ι → Placement) (fixedList : List ι) :
    MOSRect.carveAroundList B item π fixedList =
      fixedList.foldl (fun ms j ↦ MOSRect.xFilter (MOSRect.clipList ms (π j) (item j)))
        [MOSRect.initFromBin B] := rfl

/-- When no items are fixed, `MOSRect.carveAroundList` yields `[initFromBin B]`. -/
@[simp] theorem MOSRect.carveAroundList_nil {ι : Type*} (B : RectBin) (item : ι → RectItem)
    (π : ι → Placement) :
    MOSRect.carveAroundList B item π [] = [MOSRect.initFromBin B] := rfl

private lemma mos_foldl_carve_isValidFreeSpace {ι : Type*} [DecidableEq ι] {B : RectBin}
    {item : ι → RectItem} {π : ι → Placement} (l : List ι) (placed : Finset ι)
    (ms : List MOSRect) (hvalid : ∀ M ∈ ms, M.IsValidFreeSpace B item placed π) :
    ∀ M ∈ l.foldl (fun acc j ↦ MOSRect.xFilter (MOSRect.clipList acc (π j) (item j))) ms,
      M.IsValidFreeSpace B item (placed ∪ l.toFinset) π := by
  induction l generalizing placed ms with
  | nil => simpa using hvalid
  | cons j rest ih =>
    have hstep : ∀ M ∈ MOSRect.xFilter (MOSRect.clipList ms (π j) (item j)),
        M.IsValidFreeSpace B item (insert j placed) π := by
      intro M hM
      have hM' := MOSRect.xFilter_isValidFreeSpace (MOSRect.clipList_isValidFreeSpace hvalid
        (j := j) (p := π j)) M hM
      simpa only [Function.update_eq_self] using hM'
    have hfin := ih (insert j placed) _ hstep
    have hunion : insert j placed ∪ rest.toFinset = placed ∪ (j :: rest).toFinset := by
      ext k; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    simpa only [List.foldl_cons, hunion] using hfin

/-- Free-space validity of `MOSRect.carveAroundList` for any nonnegative bin `B` and list of fixed
items `fixedList`. -/
theorem MOSRect.carveAroundList_isValidFreeSpace {ι : Type*} [DecidableEq ι] {B : RectBin}
    (hB : B.IsNonneg) (item : ι → RectItem) (π : ι → Placement) (fixedList : List ι) :
    ∀ M ∈ MOSRect.carveAroundList B item π fixedList,
      M.IsValidFreeSpace B item fixedList.toFinset π := by
  have hinit : ∀ M ∈ [MOSRect.initFromBin B], M.IsValidFreeSpace B item ∅ π := by
    intro M hM
    rw [List.mem_singleton] at hM
    subst hM
    exact MOSRect.initFromBin_isValidFreeSpace hB item π
  simpa only [carveAroundList_def, Finset.empty_union] using
    mos_foldl_carve_isValidFreeSpace fixedList ∅ [MOSRect.initFromBin B] hinit

/-- Bottom-left selection rule on MOS candidate placements `(M, rot)`: smaller rear coordinate `y`
is preferred, breaking ties by smaller lateral coordinate `x`. -/
def bottomLeftLE (c₁ c₂ : MOSRect × Bool) : Prop :=
  c₁.1.y < c₂.1.y ∨ (c₁.1.y = c₂.1.y ∧ c₁.1.x ≤ c₂.1.x)
theorem bottomLeftLE_def (c₁ c₂ : MOSRect × Bool) :
    bottomLeftLE c₁ c₂ = (c₁.1.y < c₂.1.y ∨ (c₁.1.y = c₂.1.y ∧ c₁.1.x ≤ c₂.1.x)) := rfl
@[simp, grind =] theorem bottomLeftLE_iff {c₁ c₂ : MOSRect × Bool} :
    bottomLeftLE c₁ c₂ ↔ c₁.1.y < c₂.1.y ∨ (c₁.1.y = c₂.1.y ∧ c₁.1.x ≤ c₂.1.x) := Iff.rfl

/-- Reflexivity of `bottomLeftLE`. -/
theorem bottomLeftLE_refl (c : MOSRect × Bool) : bottomLeftLE c c :=
  Or.inr ⟨rfl, le_rfl⟩

/-- Transitivity of `bottomLeftLE`. -/
theorem bottomLeftLE_trans {c₁ c₂ c₃ : MOSRect × Bool}
    (h₁₂ : bottomLeftLE c₁ c₂) (h₂₃ : bottomLeftLE c₂ c₃) : bottomLeftLE c₁ c₃ := by
  rcases h₁₂ with h1 | ⟨hy1, hx1⟩ <;> rcases h₂₃ with h2 | ⟨hy2, hx2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (hy2 ▸ h1)
  · exact Or.inl (hy1.symm ▸ h2)
  · exact Or.inr ⟨hy1.trans hy2, hx1.trans hx2⟩

/-- Totality of `bottomLeftLE`. -/
theorem bottomLeftLE_total (c₁ c₂ : MOSRect × Bool) :
    bottomLeftLE c₁ c₂ ∨ bottomLeftLE c₂ c₁ := by
  rcases lt_trichotomy c₁.1.y c₂.1.y with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total c₁.1.x c₂.1.x with hx | hx
    · exact Or.inl (Or.inr ⟨heq, hx⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hx⟩)
  · exact Or.inr (Or.inl hgt)

/-- A single valid sequential MOS heuristic placement step placing item `j ∉ placed` into an MOS
`M ∈ ms` with rotation `rot` selected by the bottom-left rule among feasible candidates, updating
`π` and carving + `x`-filtering the MOS list `ms`. -/
def IsMOSPlacementStep {ι : Type*} [DecidableEq ι] (item : ι → RectItem)
    (θp θd : ι → ι → Prop) (placed : Finset ι) (j : ι)
    (ms ms' : List MOSRect) (π π' : ι → Placement) : Prop :=
  j ∉ placed ∧
    ∃ M ∈ ms, ∃ rot : Bool,
      M.ItemFits (item j) rot ∧
      (∀ k ∈ placed, θp j k → (M.toPlacement rot).RearAccessibleOver (item j) (π k) (item k)) ∧
      (∀ k ∈ placed, θp k j → (π k).RearAccessibleOver (item k) (M.toPlacement rot) (item j)) ∧
      (∀ k ∈ placed, θd j k → (M.toPlacement rot).RearAccessibleOver (item j) (π k) (item k)) ∧
      (∀ k ∈ placed, θd k j → (π k).RearAccessibleOver (item k) (M.toPlacement rot) (item j)) ∧
      (∀ M' ∈ ms, ∀ rot' : Bool,
        M'.ItemFits (item j) rot' →
        (∀ k ∈ placed, θp j k →
          (M'.toPlacement rot').RearAccessibleOver (item j) (π k) (item k)) →
        (∀ k ∈ placed, θp k j →
          (π k).RearAccessibleOver (item k) (M'.toPlacement rot') (item j)) →
        (∀ k ∈ placed, θd j k →
          (M'.toPlacement rot').RearAccessibleOver (item j) (π k) (item k)) →
        (∀ k ∈ placed, θd k j →
          (π k).RearAccessibleOver (item k) (M'.toPlacement rot') (item j)) →
        bottomLeftLE (M, rot) (M', rot')) ∧
      π' = Function.update π j (M.toPlacement rot) ∧
      ms' = MOSRect.xFilter (MOSRect.clipList ms (M.toPlacement rot) (item j))

/-- A single MOS placement step preserves CP feasibility and MOS free-space validity. -/
theorem IsMOSPlacementStep.isCPFeasibleOn_insert {ι : Type*} [DecidableEq ι] {B : RectBin}
    {item : ι → RectItem} {θp θd : ι → ι → Prop} {placed Jfix : Finset ι} {j : ι}
    {ms ms' : List MOSRect} {fixed π π' : ι → Placement}
    (hstep : IsMOSPlacementStep item θp θd placed j ms ms' π π')
    (hj_unfix : j ∉ Jfix) (hirrp : ¬ θp j j) (hirrd : ¬ θd j j)
    (hcp : IsCPFeasibleOn B item placed θp θd Jfix fixed π)
    (hvalid : ∀ M ∈ ms, M.IsValidFreeSpace B item placed π) :
    IsCPFeasibleOn B item (insert j placed) θp θd Jfix fixed π' ∧
      ∀ M ∈ ms', M.IsValidFreeSpace B item (insert j placed) π' := by
  obtain ⟨hj_not, M, hM, rot, hfit, hp1, hp2, hd1, hd2, _, rfl, rfl⟩ := hstep
  refine ⟨M.isCPFeasibleOn_insert hj_not hj_unfix hirrp hirrd hcp (hvalid M hM) hfit
      hp1 hp2 hd1 hd2, ?_⟩
  exact MOSRect.xFilter_isValidFreeSpace (MOSRect.clipList_isValidFreeSpace hvalid)

/-- Multi-step MOS heuristic packing trace placing the list `rem` of unfixed items one by one
starting from `(placed, ms, π)` to obtain `(msFinal, πFinal)`. -/
inductive IsMOSSOPPTrace {ι : Type*} [DecidableEq ι] (item : ι → RectItem)
    (θp θd : ι → ι → Prop) :
    Finset ι → List ι → List MOSRect → (ι → Placement) →
      List MOSRect → (ι → Placement) → Prop
  | nil {placed : Finset ι} {ms : List MOSRect} {π : ι → Placement} :
      IsMOSSOPPTrace item θp θd placed [] ms π ms π
  | cons {placed : Finset ι} {j : ι} {rem : List ι}
      {ms ms₁ msFinal : List MOSRect} {π π₁ πFinal : ι → Placement} :
      IsMOSPlacementStep item θp θd placed j ms ms₁ π π₁ →
      IsMOSSOPPTrace item θp θd (insert j placed) rem ms₁ π₁ msFinal πFinal →
      IsMOSSOPPTrace item θp θd placed (j :: rem) ms π msFinal πFinal

/-- Soundness of a multi-step MOS SOPP trace: starting from a CP-feasible fixed subset and valid
MOS list, placing all items in `rem` produces a CP-feasible packing on `placed ∪ rem.toFinset`. -/
theorem IsMOSSOPPTrace.isCPFeasibleOn {ι : Type*} [DecidableEq ι] {B : RectBin}
    {item : ι → RectItem} {θp θd : ι → ι → Prop} {placed Jfix : Finset ι} {rem : List ι}
    {ms msFinal : List MOSRect} {fixed π πFinal : ι → Placement}
    (htrace : IsMOSSOPPTrace item θp θd placed rem ms π msFinal πFinal)
    (hdisj : ∀ j ∈ rem, j ∉ Jfix)
    (hirrp : ∀ j ∈ rem, ¬ θp j j) (hirrd : ∀ j ∈ rem, ¬ θd j j)
    (hcp : IsCPFeasibleOn B item placed θp θd Jfix fixed π)
    (hvalid : ∀ M ∈ ms, M.IsValidFreeSpace B item placed π) :
    IsCPFeasibleOn B item (placed ∪ rem.toFinset) θp θd Jfix fixed πFinal ∧
      ∀ M ∈ msFinal, M.IsValidFreeSpace B item (placed ∪ rem.toFinset) πFinal := by
  induction htrace generalizing Jfix fixed with
  | nil => simpa using ⟨hcp, hvalid⟩
  | @cons placed j rem ms ms₁ msFinal π π₁ πFinal hstep hrest ih =>
    have hj_unfix : j ∉ Jfix := hdisj j (List.mem_cons_self ..)
    have ⟨hcp₁, hvalid₁⟩ := hstep.isCPFeasibleOn_insert hj_unfix
      (hirrp j (List.mem_cons_self ..)) (hirrd j (List.mem_cons_self ..)) hcp hvalid
    have ⟨hcpF, hvalidF⟩ := ih (fun k hk ↦ hdisj k (List.mem_cons_of_mem _ hk))
      (fun k hk ↦ hirrp k (List.mem_cons_of_mem _ hk))
      (fun k hk ↦ hirrd k (List.mem_cons_of_mem _ hk)) hcp₁ hvalid₁
    have hunion : insert j placed ∪ rem.toFinset = placed ∪ (j :: rem).toFinset := by
      ext k; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    rw [hunion] at hcpF hvalidF
    exact ⟨hcpF, hvalidF⟩

/-- Soundness of an MOS trace covering an entire SOPP `soppAt inst κ S ℓ`: the resulting placement
assignment satisfies `IsSOPPPackingPlan` and preserves all fixed inherited placements. -/
theorem IsMOSSOPPTrace.isSOPPPackingPlan {N R : Type*} [DecidableEq R]
    {inst : PDPInstance N R} {κ : List N} {S : Finset R} {ℓ : ℕ}
    {Jfix : Finset R} {rem : List R} {ms msFinal : List MOSRect} {fixed π πFinal : R → Placement}
    (htrace : IsMOSSOPPTrace inst.item (nrpRel inst κ) (nrdRel inst κ)
      Jfix rem ms π msFinal πFinal)
    (hcover : Jfix ∪ rem.toFinset = soppAt inst κ S ℓ)
    (hdisj : ∀ j ∈ rem, j ∉ Jfix)
    (hcp : IsCPFeasibleOn inst.trunk inst.item Jfix (nrpRel inst κ) (nrdRel inst κ) Jfix fixed π)
    (hvalid : ∀ M ∈ ms, M.IsValidFreeSpace inst.trunk inst.item Jfix π) :
    IsSOPPPackingPlan inst κ S ℓ πFinal ∧ RespectsFixed (soppAt inst κ S ℓ) Jfix fixed πFinal := by
  have ⟨hcpF, _⟩ := htrace.isCPFeasibleOn hdisj
    (fun _ _ ↦ lt_irrefl _) (fun _ _ ↦ lt_irrefl _) hcp hvalid
  rw [hcover, soppAt_eq_onboardAt] at hcpF
  exact ⟨⟨hcpF.1, hcpF.2.1, hcpF.2.2.1⟩, hcpF.2.2.2⟩

/-- A complete sequential MOS heuristic run across all NDPAs of route `κ`, where each SOPP `ℓ`
inherits all shared placements from preceding NDPAs and extends them via a valid MOS trace. -/
def IsMOSRouteTrace {N R : Type*} [DecidableEq R] (inst : PDPInstance N R) (κ : List N)
    (S : Finset R) (π : ℕ → R → Placement) : Prop :=
  ∀ ℓ ∈ orderedNDPAIndices inst κ S,
    ∃ (Jfix : Finset R) (rem : List R) (ms msFinal : List MOSRect) (π₀ : R → Placement),
      Jfix ∪ rem.toFinset = soppAt inst κ S ℓ ∧
      (∀ j ∈ rem, j ∉ Jfix) ∧
      (∀ ℓ' ∈ orderedNDPAIndices inst κ S, ℓ' < ℓ →
        ∀ r ∈ soppAt inst κ S ℓ', r ∈ soppAt inst κ S ℓ → r ∈ Jfix ∧ π₀ r = π ℓ' r) ∧
      IsCPFeasibleOn inst.trunk inst.item Jfix (nrpRel inst κ) (nrdRel inst κ) Jfix π₀ π₀ ∧
      (∀ M ∈ ms, M.IsValidFreeSpace inst.trunk inst.item Jfix π₀) ∧
      IsMOSSOPPTrace inst.item (nrpRel inst κ) (nrdRel inst κ)
        Jfix rem ms π₀ msFinal (π ℓ)

/-- Conservativeness (soundness) of Algorithm B1: any complete sequential MOS route trace
certifies `IsRoutePackingFeasible inst κ S`. -/
theorem IsMOSRouteTrace.isRoutePackingFeasible {N R : Type*} [DecidableEq R]
    {inst : PDPInstance N R} {κ : List N} {S : Finset R} {π : ℕ → R → Placement}
    (hwf : inst.IsWellFormed) (hdep : StartsAndEndsAtDepot inst κ)
    (hS : ServesRequestsOnce inst κ S) (htrace : IsMOSRouteTrace inst κ S π) :
    IsRoutePackingFeasible inst κ S := by
  rw [route_packing_feasible_iff_ordered_sopp inst κ S hwf hdep hS]
  have hlocal : ∀ ℓ ∈ orderedNDPAIndices inst κ S,
      IsSOPPPackingPlan inst κ S ℓ (π ℓ) ∧
        ∀ ℓ' ∈ orderedNDPAIndices inst κ S, ℓ' < ℓ →
          ∀ r ∈ soppAt inst κ S ℓ', r ∈ soppAt inst κ S ℓ → π ℓ r = π ℓ' r := by
    intro ℓ hℓ
    obtain ⟨Jfix, rem, ms, msFinal, π₀, hcov, hdisj, hinh, hcp0, hval0, htr⟩ := htrace ℓ hℓ
    have ⟨hsopp, hresp⟩ := htr.isSOPPPackingPlan hcov hdisj hcp0 hval0
    refine ⟨hsopp, fun ℓ' hℓ' hlt r hr' hr ↦ ?_⟩
    obtain ⟨hrJ, hπ₀r⟩ := hinh ℓ' hℓ' hlt r hr' hr
    exact (hresp r hr hrJ).trans hπ₀r
  refine ⟨π, fun ℓ hℓ ↦ (hlocal ℓ hℓ).1, fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ r hr₁ hr₂ ↦ ?_⟩
  rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
  · exact ((hlocal ℓ₂ hℓ₂).2 ℓ₁ hℓ₁ hlt r hr₁ hr₂).symm
  · rfl
  · exact (hlocal ℓ₁ hℓ₁).2 ℓ₂ hℓ₂ hgt r hr₂ hr₁

/-! ### 4. Concrete Non-Vacuity Checks -/

/-- Non-vacuity check of `route_packing_feasible_iff_sopp` on `witnessInstance` and
`witnessRoute`. -/
theorem witness_route_packing_feasible_via_sopp :
    IsRoutePackingFeasible witnessInstance witnessRoute witnessReqs := by
  rw [route_packing_feasible_iff_sopp_of_isRoutingFeasible witnessInstance witnessRoute witnessReqs
    witnessInstance_isWellFormed witnessRoute_isRoutingFeasible]
  refine ⟨fun _ ↦ witnessPlacements, fun ℓ hℓ ↦ ?_, fun _ _ _ _ _ _ _ ↦ rfl⟩
  rw [witness_ndpaIndices_eq, Finset.mem_insert, Finset.mem_singleton] at hℓ
  rcases hℓ with rfl | rfl
  · exact witness_sopp_feasible_at_ndpas.1
  · exact witness_sopp_feasible_at_ndpas.2

/-- Non-vacuity check of fleet-level 2P-PDP feasibility `IsFleetFeasible` and objective cost
`fleetTotalCost` (`cDeploy = 300`, `cOper = 1`, `cPenalty = 500` as in §6) on a single-vehicle
fleet serving `witnessReqs` with `witnessInstance` and `witnessRoute`. -/
theorem witness_fleet_feasible_and_cost :
    IsFleetFeasible witnessInstance ({()} : Finset Unit) witnessReqs
        (fun _ ↦ witnessRoute) (fun _ ↦ witnessReqs) ∧
      fleetTotalCost witnessInstance witnessReqs 300 1 500
        ({()} : Finset Unit) witnessReqs (fun _ ↦ witnessRoute) = 370 := by
  refine ⟨⟨⟨fun _ _ ↦ witnessRoute_isRoutingFeasible, fun _ _ r hr ↦ hr, ?_⟩, ?_⟩, ?_⟩
  · intro r hr
    exact ⟨(), ⟨Finset.mem_singleton_self _, hr⟩, fun _ _ ↦ rfl⟩
  · intro _ _
    exact witnessRoute_isRoutePackingFeasible
  · rw [fleetTotalCost_eq_of_allServed witnessInstance 300 1 500 ({()} : Finset Unit)
      (fun _ ↦ witnessRoute) Finset.Subset.rfl]
    have hdist : routeDistance witnessInstance witnessRoute = 70 := by
      have hlist : routeDistance witnessInstance witnessRoute =
          (([0, 1, 2, 4, 3, 5, 6, 0] : List (Fin 7)).zip [1, 2, 4, 3, 5, 6, 0] |>.map
            fun a ↦ if a.1 = a.2 then (0 : ℝ) else 10).sum := by
        rw [routeDistance_def, routeArcs_def]; rfl
      rw [hlist]; norm_num
    rw [Finset.sum_singleton, hdist, Finset.card_singleton]
    norm_num

/-- Non-vacuity check of MOS carving: clipping the `40 × 20` initial bin MOS around item `0`
(`10 × 8` at `(0, 0)`) produces valid free spaces for `{0}`. -/
theorem witness_mos_clip_valid :
    ∀ M' ∈ (MOSRect.initFromBin witnessInstance.trunk).clipByRect
        (witnessPlacements 0) (witnessInstance.item 0),
      M'.IsValidFreeSpace witnessInstance.trunk witnessInstance.item {0}
        (Function.update witnessPlacements 0 (witnessPlacements 0)) := by
  intro M' hM'
  have hnn : witnessInstance.trunk.IsNonneg :=
    ⟨by change (0 : ℝ) ≤ 40; norm_num, by change (0 : ℝ) ≤ 20; norm_num⟩
  have hinit : (MOSRect.initFromBin witnessInstance.trunk).IsValidFreeSpace
      witnessInstance.trunk witnessInstance.item ∅ witnessPlacements :=
    MOSRect.initFromBin_isValidFreeSpace hnn witnessInstance.item witnessPlacements
  simpa using (MOSRect.initFromBin witnessInstance.trunk).clipByRect_isValidFreeSpace hinit hM'

/-- Non-vacuity check of Algorithm B1 line 4 constructive MOS initialization around a fixed item
list `[0]`: every carved residual MOS is a valid free space for `{0}`. -/
theorem witness_mos_carveAroundList_valid :
    ∀ M ∈ MOSRect.carveAroundList witnessInstance.trunk witnessInstance.item
        witnessPlacements [0],
      M.IsValidFreeSpace witnessInstance.trunk witnessInstance.item ({0} : Finset (Fin 3))
        witnessPlacements := by
  have hnn : witnessInstance.trunk.IsNonneg :=
    ⟨by change (0 : ℝ) ≤ 40; norm_num, by change (0 : ℝ) ≤ 20; norm_num⟩
  simpa using MOSRect.carveAroundList_isValidFreeSpace hnn witnessInstance.item
    witnessPlacements [0]

/-- Non-vacuity check of MOS candidate soundness: placing item `0` (`10 × 8`) into the full
`40 × 20` bin MOS extends `IsCPFeasibleOn` from `∅` to `{0}`. -/
theorem witness_mos_step_valid :
    IsCPFeasibleOn witnessInstance.trunk witnessInstance.item {0}
      (nrpRel witnessInstance witnessRoute) (nrdRel witnessInstance witnessRoute)
      ∅ witnessPlacements
      (Function.update witnessPlacements 0
        ((MOSRect.initFromBin witnessInstance.trunk).toPlacement false)) := by
  have hnn : witnessInstance.trunk.IsNonneg :=
    ⟨by change (0 : ℝ) ≤ 40; norm_num, by change (0 : ℝ) ≤ 20; norm_num⟩
  have hinit : (MOSRect.initFromBin witnessInstance.trunk).IsValidFreeSpace
      witnessInstance.trunk witnessInstance.item ∅ witnessPlacements :=
    MOSRect.initFromBin_isValidFreeSpace hnn witnessInstance.item witnessPlacements
  have hcp0 : IsCPFeasibleOn witnessInstance.trunk witnessInstance.item ∅
      (nrpRel witnessInstance witnessRoute) (nrdRel witnessInstance witnessRoute)
      ∅ witnessPlacements witnessPlacements := by
    refine ⟨⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _)⟩,
      fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  have hfit : (MOSRect.initFromBin witnessInstance.trunk).ItemFits
      (witnessInstance.item 0) false :=
    ⟨by change (10 : ℝ) ≤ 40; norm_num, by change (8 : ℝ) ≤ 20; norm_num⟩
  simpa using (MOSRect.initFromBin witnessInstance.trunk).isCPFeasibleOn_insert
    (Finset.notMem_empty (0 : Fin 3)) (Finset.notMem_empty (0 : Fin 3))
    (fun h : nrpRel witnessInstance witnessRoute 0 0 ↦ lt_irrefl _ h)
    (fun h : nrdRel witnessInstance witnessRoute 0 0 ↦ lt_irrefl _ h)
    hcp0 hinit hfit
    (fun _ h _ ↦ absurd h (Finset.notMem_empty _))
    (fun _ h _ ↦ absurd h (Finset.notMem_empty _))
    (fun _ h _ ↦ absurd h (Finset.notMem_empty _))
    (fun _ h _ ↦ absurd h (Finset.notMem_empty _))

/-- Concrete 2-request instance whose simultaneously onboard items have total area `200`,
exceeding the `10 × 10` trunk area `100`. -/
def infeasibleAreaInstance : PDPInstance (Fin 5) (Fin 2) where
  depot := 0
  pickupNode := fun r ↦ ⟨r.1 + 1, by omega⟩
  deliveryNode := fun r ↦ ⟨r.1 + 3, by omega⟩
  dist := fun u v ↦ if u = v then 0 else 5
  item := fun _ ↦ ⟨10, 10⟩
  trunk := ⟨10, 10⟩
  maxDist := 100

/-- Concrete 6-node route `depot → p0 → p1 → d0 → d1 → depot` where both items are onboard at
NDPA `ℓ = 2`. -/
def infeasibleAreaRoute : List (Fin 5) := [0, 1, 2, 3, 4, 0]

/-- Concrete area-bound rejection witness: `infeasibleAreaRoute` is packing-infeasible by
`not_isRoutePackingFeasible_of_area_gt_trunk`. -/
theorem infeasibleAreaRoute_not_isRoutePackingFeasible :
    ¬ IsRoutePackingFeasible infeasibleAreaInstance infeasibleAreaRoute Finset.univ := by
  have hwf : infeasibleAreaInstance.IsWellFormed := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r₁ r₂ h; ext; have := congrArg Fin.val h; change r₁.1 + 1 = r₂.1 + 1 at this; omega
    · intro r₁ r₂ h; ext; have := congrArg Fin.val h; change r₁.1 + 3 = r₂.1 + 3 at this; omega
    · intro r h; have := congrArg Fin.val h; change r.1 + 1 = 0 at this; omega
    · intro r h; have := congrArg Fin.val h; change r.1 + 3 = 0 at this; omega
    · intro r₁ r₂ h; have := congrArg Fin.val h; change r₁.1 + 1 = r₂.1 + 3 at this; omega
  have hdep : StartsAndEndsAtDepot infeasibleAreaInstance infeasibleAreaRoute := by
    refine ⟨by decide, rfl, rfl, ?_⟩
    intro t ht ht0 htl
    have htl6 : t + 1 < 6 := htl
    have ht5 : t < 5 := by omega
    interval_cases t <;> simp [infeasibleAreaRoute, infeasibleAreaInstance]
  have hS : ServesRequestsOnce infeasibleAreaInstance infeasibleAreaRoute Finset.univ := by
    refine ⟨?_, ?_⟩
    · intro r _
      fin_cases r <;> [refine ⟨1, 3, ?_⟩; refine ⟨2, 4, ?_⟩] <;>
        exact ⟨by omega, by simp [infeasibleAreaRoute],
          fun t ht ↦ by have ht6 : t < 6 := ht; interval_cases t <;>
            simp [infeasibleAreaRoute, infeasibleAreaInstance],
          fun t ht ↦ by have ht6 : t < 6 := ht; interval_cases t <;>
            simp [infeasibleAreaRoute, infeasibleAreaInstance]⟩
    · intro t ht ht0 htl
      have htl6 : t + 1 < 6 := htl
      have ht5 : t < 5 := by omega
      interval_cases t
      · exact ⟨0, Finset.mem_univ _, Or.inl rfl⟩
      · exact ⟨1, Finset.mem_univ _, Or.inl rfl⟩
      · exact ⟨0, Finset.mem_univ _, Or.inr rfl⟩
      · exact ⟨1, Finset.mem_univ _, Or.inr rfl⟩
  have hndpa2 : 2 ∈ ndpaIndices infeasibleAreaInstance infeasibleAreaRoute Finset.univ := by
    rw [mem_ndpaIndices_iff, isNDPAIndex_iff]
    exact ⟨⟨by decide, 1, Finset.mem_univ _, rfl⟩, ⟨by decide, 0, Finset.mem_univ _, rfl⟩⟩
  have hsopp2 : soppAt infeasibleAreaInstance infeasibleAreaRoute Finset.univ 2 = Finset.univ := by
    ext r
    simp only [soppAt_eq_onboardAt, mem_onboardAt_iff, Finset.mem_univ, true_and, iff_true]
    fin_cases r <;> simp [infeasibleAreaRoute, infeasibleAreaInstance]
  refine not_isRoutePackingFeasible_of_area_gt_trunk hwf hdep hS
    (fun _ _ ↦ ⟨by simp [infeasibleAreaInstance], by simp [infeasibleAreaInstance]⟩)
    ⟨by simp [infeasibleAreaInstance], by simp [infeasibleAreaInstance]⟩
    hndpa2 ?_
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext r; fin_cases r <;> simp
  rw [hsopp2, huniv, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [infeasibleAreaInstance, RectBin.area_def, RectItem.area_def]
  norm_num

end PackingPDP
