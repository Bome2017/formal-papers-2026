module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Md. Mahfujur Rahman, Alistair Barros, Raja Jurdak, Darshika Koggalahewa, "EVTradeMatch: A
Mobility-Aware Multi-Objective Matching Framework for EV--EV Energy Trading", arXiv:2609.10551v1,
https://arxiv.org/abs/2609.10551v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.Combinatorial.ShortestPath
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Mobility, Spatiotemporal Feasibility, Energy Cap, and Suitability in EVTradeMatch

Formalization of mobility, spatiotemporal feasibility, transferable energy cap, and suitability
score in Rahman–Barros–Jurdak–Koggalahewa (*EVTradeMatch: A Mobility-Aware Multi-Objective Matching
Framework for EV--EV Energy Trading*, arXiv:2609.10551):

1. **Road-network arrival times & 3-regime traffic**: `routeTravelTime`, `routeArrivalTime`,
   shortest-path/fallback `hybridArrivalTime`, simple-path attainment, and 3-regime speeds.
2. **Half-open time-slot partition**: `slotMembership` via `Optimization.intervalIndicator`,
   partitioning `[0, T * Δ)` with unique slot assignment and sub-`Δ` intra-slot proximity.
3. **Spatial & temporal feasibility**: `spatialIndicator`, `feasibleWCPs`, `temporalIndicator`.
4. **Energy cap & Suitability Score**: `transferCap`, `suitabilityProb`, `pairSuitability`.
5. **Witnesses**: `Fin 2` and `Fin 3` arrival witnesses, traffic regimes, `a = Δ` slot boundary,
   and exact sigmoid suitability evaluations.

## Main declarations

- `Papers.arxiv_2609_10551.routeTravelTime`, `Papers.arxiv_2609_10551.routeArrivalTime`,
  `Papers.arxiv_2609_10551.hybridArrivalTime`,
  `Papers.arxiv_2609_10551.hybridArrivalTime_le_routeArrivalTime`,
  `Papers.arxiv_2609_10551.exists_simple_route_hybridArrivalTime_eq`,
  `Papers.arxiv_2609_10551.TrafficRegime`, `Papers.arxiv_2609_10551.trafficRegimeOfTime`,
  `Papers.arxiv_2609_10551.trafficSpeedBounds`,
  `Papers.arxiv_2609_10551.disjoint_peak_midday_intervals`.
- `Papers.arxiv_2609_10551.slotMembership`, `Papers.arxiv_2609_10551.slotMembership_isBinary`,
  `Papers.arxiv_2609_10551.sum_slotMembership_eq_intervalIndicator`,
  `Papers.arxiv_2609_10551.existsUnique_slotMembership_eq_one`,
  `Papers.arxiv_2609_10551.abs_sub_lt_of_slotMembership_eq_one`,
  `Papers.arxiv_2609_10551.spatialIndicator`, `Papers.arxiv_2609_10551.feasibleWCPs`,
  `Papers.arxiv_2609_10551.temporalIndicator`,
  `Papers.arxiv_2609_10551.eq_of_temporalIndicator_eq_one`,
  `Papers.arxiv_2609_10551.abs_sub_le_of_temporalIndicator_eq_one`.
- `Papers.arxiv_2609_10551.transferCap`, `Papers.arxiv_2609_10551.suitabilityProb`,
  `Papers.arxiv_2609_10551.pairSuitability`, `Papers.arxiv_2609_10551.pairSuitability_mem_Ioo`,
  `Papers.arxiv_2609_10551.exists_scores_pairSuitability_eq`.
- Witnesses: `Papers.arxiv_2609_10551.finTwoHybridArrival_witness`,
  `Papers.arxiv_2609_10551.finThreeShortestRoute_witness`,
  `Papers.arxiv_2609_10551.trafficRegime_witness`,
  `Papers.arxiv_2609_10551.slot_and_feasibility_witness`,
  `Papers.arxiv_2609_10551.transferCap_and_suitability_witness`.

## Source correspondence

* Section 4 (Research Methodology): Section 4.2 (Notation, `feasibleWCPs`),
  Section 4.4 (iv)–(v) (Spatial and temporal feasibility indicators and slot membership), and
  Section 4.6 (MILP formulation, transferable energy cap, Definition 1 suitability score).
* Section 5.1 (Experimental Setup): hybrid arrival time (`hybridArrivalTime`) and three-regime
  traffic speed model (`TrafficRegime`, `trafficRegimeOfTime`, `trafficSpeedBounds`).
-/

@[expose] public section

namespace Papers.arxiv_2609_10551

/-! ### 1. Road-network arrival times and stylized traffic regimes -/

section RoadNetwork

section TravelTime
variable {V : Type*} [Quiver V]

/-- Route travel time along `p : Quiver.Path u v` on `[Quiver V]`, summing segment lengths
divided by departure-time-dependent segment speeds. -/
noncomputable def routeTravelTime (segLen : ∀ {a b : V}, (a ⟶ b) → ℝ)
    (segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ) (tDep : ℝ) {u v : V} (p : Quiver.Path u v) : ℝ :=
  p.addWeight (fun {_ _} e ↦ segLen e / segSpeed e tDep)

lemma routeTravelTime_def (segLen : ∀ {a b : V}, (a ⟶ b) → ℝ)
    (segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ) (tDep : ℝ) {u v : V} (p : Quiver.Path u v) :
    routeTravelTime segLen segSpeed tDep p =
      p.addWeight (fun {_ _} e ↦ segLen e / segSpeed e tDep) := rfl
@[simp, grind =] lemma routeTravelTime_nil (segLen : ∀ {a b : V}, (a ⟶ b) → ℝ)
    (segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ) (tDep : ℝ) (u : V) :
    routeTravelTime segLen segSpeed tDep (Quiver.Path.nil : Quiver.Path u u) = 0 := by
  rw [routeTravelTime_def, Quiver.Path.addWeight_nil]
@[simp, grind =] lemma routeTravelTime_cons (segLen : ∀ {a b : V}, (a ⟶ b) → ℝ)
    (segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ) (tDep : ℝ) {u v w : V}
    (p : Quiver.Path u v) (e : v ⟶ w) : routeTravelTime segLen segSpeed tDep (p.cons e) =
      routeTravelTime segLen segSpeed tDep p + segLen e / segSpeed e tDep := by
  rw [routeTravelTime_def, Quiver.Path.addWeight_cons, routeTravelTime_def]
@[simp, grind =] lemma routeTravelTime_comp (segLen : ∀ {a b : V}, (a ⟶ b) → ℝ)
    (segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ) (tDep : ℝ) {u v w : V}
    (p : Quiver.Path u v) (q : Quiver.Path v w) : routeTravelTime segLen segSpeed tDep (p.comp q) =
      routeTravelTime segLen segSpeed tDep p + routeTravelTime segLen segSpeed tDep q := by
  rw [routeTravelTime_def, Quiver.Path.addWeight_comp, routeTravelTime_def, routeTravelTime_def]
/-- Nonnegative segment lengths and positive segment speeds yield nonnegative travel times. -/
theorem routeTravelTime_nonneg {segLen : ∀ {a b : V}, (a ⟶ b) → ℝ}
    {segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ} {tDep : ℝ}
    (hLen : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ segLen e)
    (hSpeed : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 < segSpeed e tDep) {u v : V} (p : Quiver.Path u v) :
    0 ≤ routeTravelTime segLen segSpeed tDep p :=
  Quiver.Path.addWeight_nonneg (fun _ _ e ↦ div_nonneg (hLen e) (hSpeed e).le) p

/-- Nonnegative segment lengths and positive speeds induce conservative quiver weights. -/
theorem isConservativeWeight_segmentTravelTime {segLen : ∀ {a b : V}, (a ⟶ b) → ℝ}
    {segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ} {tDep : ℝ}
    (hLen : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ segLen e)
    (hSpeed : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 < segSpeed e tDep) :
    Quiver.IsConservativeWeight (fun {_ _} e ↦ segLen e / segSpeed e tDep) :=
  Quiver.isConservativeWeight_of_nonneg fun _ _ e ↦ div_nonneg (hLen e) (hSpeed e).le

/-- Route arrival time along `p : Quiver.Path u v`: `tDep + routeTravelTime`. -/
noncomputable def routeArrivalTime (tDep : ℝ) (segLen : ∀ {a b : V}, (a ⟶ b) → ℝ)
    (segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ) {u v : V} (p : Quiver.Path u v) : ℝ :=
  tDep + routeTravelTime segLen segSpeed tDep p

lemma routeArrivalTime_def (tDep : ℝ) (segLen : ∀ {a b : V}, (a ⟶ b) → ℝ)
    (segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ) {u v : V} (p : Quiver.Path u v) :
    routeArrivalTime tDep segLen segSpeed p = tDep + routeTravelTime segLen segSpeed tDep p := rfl
@[simp, grind =] lemma routeArrivalTime_nil (tDep : ℝ) (segLen : ∀ {a b : V}, (a ⟶ b) → ℝ)
    (segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ) (u : V) :
    routeArrivalTime tDep segLen segSpeed (Quiver.Path.nil : Quiver.Path u u) = tDep := by
  rw [routeArrivalTime_def, routeTravelTime_nil, add_zero]
@[simp, grind =] lemma routeArrivalTime_cons (tDep : ℝ) (segLen : ∀ {a b : V}, (a ⟶ b) → ℝ)
    (segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ) {u v w : V} (p : Quiver.Path u v) (e : v ⟶ w) :
    routeArrivalTime tDep segLen segSpeed (p.cons e) =
      routeArrivalTime tDep segLen segSpeed p + segLen e / segSpeed e tDep := by
  rw [routeArrivalTime_def, routeTravelTime_cons, routeArrivalTime_def, add_assoc]

/-- Path concatenation additivity for `routeArrivalTime`. -/
theorem routeArrivalTime_comp (tDep : ℝ) (segLen : ∀ {a b : V}, (a ⟶ b) → ℝ)
    (segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ) {u v w : V}
    (p : Quiver.Path u v) (q : Quiver.Path v w) : routeArrivalTime tDep segLen segSpeed (p.comp q) =
      routeArrivalTime tDep segLen segSpeed p + routeTravelTime segLen segSpeed tDep q := by
  rw [routeArrivalTime_def, routeTravelTime_comp, routeArrivalTime_def, add_assoc]

/-- Route arrival time is at least `tDep` under nonnegative lengths and positive speeds. -/
theorem le_routeArrivalTime {tDep : ℝ} {segLen : ∀ {a b : V}, (a ⟶ b) → ℝ}
    {segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ}
    (hLen : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ segLen e)
    (hSpeed : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 < segSpeed e tDep) {u v : V} (p : Quiver.Path u v) :
    tDep ≤ routeArrivalTime tDep segLen segSpeed p :=
  le_add_of_nonneg_right (routeTravelTime_nonneg hLen hSpeed p)

/-- Hybrid arrival time from `u` to `v`: adds `Quiver.shortestPathDist` when connected in
`[Quiver V]`, and otherwise falls back to `tDep + d / vFallback`. -/
noncomputable def hybridArrivalTime (segLen : ∀ {a b : V}, (a ⟶ b) → ℝ)
    (segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ) (tDep d vFallback : ℝ) (u v : V) : ℝ := by
  classical
  exact if Nonempty (Quiver.Path u v) then
    tDep + (Quiver.shortestPathDist (fun {_ _} e ↦ segLen e / segSpeed e tDep) u v).untopD 0
  else tDep + d / vFallback

lemma hybridArrivalTime_def (segLen : ∀ {a b : V}, (a ⟶ b) → ℝ)
    (segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ) (tDep d vFallback : ℝ) (u v : V) :
    hybridArrivalTime segLen segSpeed tDep d vFallback u v = by
      classical
      exact if Nonempty (Quiver.Path u v) then tDep + (Quiver.shortestPathDist
        (fun {_ _} e ↦ segLen e / segSpeed e tDep) u v).untopD 0 else tDep + d / vFallback := rfl

/-- Connected branch of `hybridArrivalTime`. -/
theorem hybridArrivalTime_of_nonempty (segLen : ∀ {a b : V}, (a ⟶ b) → ℝ)
    (segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ) (tDep d vFallback : ℝ)
    {u v : V} (h : Nonempty (Quiver.Path u v)) :
    hybridArrivalTime segLen segSpeed tDep d vFallback u v =
      tDep + (Quiver.shortestPathDist (fun {_ _} e ↦ segLen e / segSpeed e tDep) u v).untopD 0 := by
  classical
  simp only [hybridArrivalTime_def, h, ↓reduceIte]

/-- Disconnected fallback branch of `hybridArrivalTime`. -/
theorem hybridArrivalTime_of_isEmpty (segLen : ∀ {a b : V}, (a ⟶ b) → ℝ)
    (segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ) (tDep d vFallback : ℝ)
    {u v : V} (h : IsEmpty (Quiver.Path u v)) :
    hybridArrivalTime segLen segSpeed tDep d vFallback u v = tDep + d / vFallback := by
  classical
  simp only [hybridArrivalTime_def, not_nonempty_iff.mpr h, ↓reduceIte]

private lemma shortestPathDist_eq_csInf_of_nonneg {c : ∀ {a b : V}, (a ⟶ b) → ℝ}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) {u v : V} (hconn : Nonempty (Quiver.Path u v)) :
    Quiver.shortestPathDist c u v =
      ((sInf (Set.range fun p : Quiver.Path u v ↦ p.addWeight c) : ℝ) : WithTop ℝ) := by
  let S : Set ℝ := Set.range fun p : Quiver.Path u v ↦ p.addWeight c
  have hglbR : IsGLB S (sInf S) := isGLB_csInf (let ⟨p⟩ := hconn; ⟨p.addWeight c, p, rfl⟩)
    ⟨0, by rintro _ ⟨p, rfl⟩; exact p.addWeight_nonneg hc⟩
  refine Quiver.shortestPathDist_eq_of_isGLB ⟨fun _ ⟨p, hp⟩ ↦ hp ▸
    WithTop.coe_le_coe.mpr (hglbR.1 ⟨p, rfl⟩), fun y hy ↦ ?_⟩
  cases y with
  | top =>
    rcases hconn with ⟨p⟩; exact False.elim (WithTop.coe_ne_top (top_le_iff.mp (hy ⟨p, rfl⟩)))
  | coe r => exact WithTop.coe_le_coe.mpr (hglbR.2 fun _ ⟨p, hp⟩ ↦
      hp ▸ WithTop.coe_le_coe.mp (hy ⟨p, rfl⟩))

/-- Nonnegative lengths and positive speeds guarantee finite `Quiver.shortestPathDist`. -/
theorem shortestPathDist_segmentTravelTime_ne_top {segLen : ∀ {a b : V}, (a ⟶ b) → ℝ}
    {segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ} {tDep : ℝ}
    (hLen : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ segLen e)
    (hSpeed : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 < segSpeed e tDep)
    {u v : V} (hconn : Nonempty (Quiver.Path u v)) :
    Quiver.shortestPathDist (fun {_ _} e ↦ segLen e / segSpeed e tDep) u v ≠ ⊤ := by
  rw [shortestPathDist_eq_csInf_of_nonneg (fun _ _ e ↦ div_nonneg (hLen e) (hSpeed e).le) hconn]
  exact WithTop.coe_ne_top

/-- Under nonnegative lengths and positive speeds, `hybridArrivalTime u u = tDep`. -/
theorem hybridArrivalTime_self {segLen : ∀ {a b : V}, (a ⟶ b) → ℝ}
    {segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ} {tDep : ℝ}
    (hLen : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ segLen e)
    (hSpeed : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 < segSpeed e tDep) (d vFallback : ℝ) (u : V) :
    hybridArrivalTime segLen segSpeed tDep d vFallback u u = tDep := by
  rw [hybridArrivalTime_of_nonempty _ _ _ _ _ ⟨Quiver.Path.nil⟩,
    (isConservativeWeight_segmentTravelTime hLen hSpeed).shortestPathDist_self u]; simp

/-- Under nonnegative lengths and positive speeds, `hybridArrivalTime ≤ routeArrivalTime` for every
directed path `p : Quiver.Path u v`. -/
theorem hybridArrivalTime_le_routeArrivalTime {segLen : ∀ {a b : V}, (a ⟶ b) → ℝ}
    {segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ} {tDep : ℝ}
    (hLen : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ segLen e)
    (hSpeed : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 < segSpeed e tDep)
    (d vFallback : ℝ) {u v : V} (p : Quiver.Path u v) :
    hybridArrivalTime segLen segSpeed tDep d vFallback u v ≤
      routeArrivalTime tDep segLen segSpeed p := by
  let c : ∀ {a b : V}, (a ⟶ b) → ℝ := fun {_ _} e ↦ segLen e / segSpeed e tDep
  have hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e := fun _ _ e ↦ div_nonneg (hLen e) (hSpeed e).le
  have hbdd : BddBelow (Set.range fun q : Quiver.Path u v ↦ q.addWeight c) :=
    ⟨0, by rintro _ ⟨q, rfl⟩; exact q.addWeight_nonneg hc⟩
  rw [hybridArrivalTime_of_nonempty _ _ _ _ _ ⟨p⟩, shortestPathDist_eq_csInf_of_nonneg hc ⟨p⟩,
    WithTop.untopD_coe, routeArrivalTime_def, routeTravelTime_def]
  exact add_le_add_right (csInf_le hbdd ⟨p, rfl⟩) tDep

/-- Bellman edge-relaxation inequality for `hybridArrivalTime` along `e : v ⟶ w`. -/
theorem hybridArrivalTime_le_add_edge {segLen : ∀ {a b : V}, (a ⟶ b) → ℝ}
    {segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ} {tDep : ℝ}
    (hLen : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ segLen e)
    (hSpeed : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 < segSpeed e tDep)
    (d vFallback : ℝ) {u v w : V} (hconn : Nonempty (Quiver.Path u v)) (e : v ⟶ w) :
    hybridArrivalTime segLen segSpeed tDep d vFallback u w ≤
      hybridArrivalTime segLen segSpeed tDep d vFallback u v + segLen e / segSpeed e tDep := by
  let c : ∀ {a b : V}, (a ⟶ b) → ℝ := fun {_ _} e' ↦ segLen e' / segSpeed e' tDep
  have hc : ∀ ⦃a b : V⦄ (e' : a ⟶ b), 0 ≤ c e' := fun _ _ e' ↦ div_nonneg (hLen e') (hSpeed e').le
  have hw : Nonempty (Quiver.Path u w) := let ⟨p⟩ := hconn; ⟨p.cons e⟩
  rw [hybridArrivalTime_of_nonempty _ _ _ _ _ hw, hybridArrivalTime_of_nonempty _ _ _ _ _ hconn,
    shortestPathDist_eq_csInf_of_nonneg hc hw, shortestPathDist_eq_csInf_of_nonneg hc hconn,
    WithTop.untopD_coe, WithTop.untopD_coe, add_assoc]
  refine add_le_add_right ?_ tDep
  rw [← sub_le_iff_le_add]
  refine le_csInf (let ⟨p⟩ := hconn; ⟨p.addWeight c, p, rfl⟩) fun _ ⟨p, hp⟩ ↦ ?_
  rw [← hp, sub_le_iff_le_add, ← Quiver.Path.addWeight_cons c p e]
  exact csInf_le ⟨(0 : ℝ), by rintro _ ⟨q, rfl⟩; exact q.addWeight_nonneg hc⟩ ⟨p.cons e, rfl⟩

/-- Under nonnegative lengths and distances and positive speeds (including `vFallback`),
`hybridArrivalTime` is never earlier than `tDep`. -/
theorem le_hybridArrivalTime {segLen : ∀ {a b : V}, (a ⟶ b) → ℝ}
    {segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ} {tDep d vFallback : ℝ}
    (hLen : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ segLen e)
    (hSpeed : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 < segSpeed e tDep)
    (hd : 0 ≤ d) (hv : 0 < vFallback) (u v : V) :
    tDep ≤ hybridArrivalTime segLen segSpeed tDep d vFallback u v := by
  by_cases hconn : Nonempty (Quiver.Path u v)
  · let c : ∀ {a b : V}, (a ⟶ b) → ℝ := fun {_ _} e ↦ segLen e / segSpeed e tDep
    have hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e := fun _ _ e ↦ div_nonneg (hLen e) (hSpeed e).le
    rw [hybridArrivalTime_of_nonempty _ _ _ _ _ hconn,
      shortestPathDist_eq_csInf_of_nonneg hc hconn, WithTop.untopD_coe]
    exact le_add_of_nonneg_right (le_csInf (let ⟨p⟩ := hconn; ⟨p.addWeight c, p, rfl⟩)
      fun _ ⟨p, hp⟩ ↦ hp ▸ p.addWeight_nonneg hc)
  · rw [hybridArrivalTime_of_isEmpty _ _ _ _ _ (not_nonempty_iff.mp hconn)]
    exact le_add_of_nonneg_right (div_nonneg hd hv.le)

/-- On a finite road network with finite parallel segments, whenever `v` is reachable from `u`,
`hybridArrivalTime` is attained by a vertex-simple route `p` of length `< Fintype.card V`. -/
theorem exists_simple_route_hybridArrivalTime_eq [Fintype V] [∀ a b : V, Finite (a ⟶ b)]
    {segLen : ∀ {a b : V}, (a ⟶ b) → ℝ} {segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ}
    {tDep : ℝ} (hLen : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ segLen e)
    (hSpeed : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 < segSpeed e tDep)
    (d vFallback : ℝ) {u v : V} (hconn : Nonempty (Quiver.Path u v)) :
    ∃ p : Quiver.Path u v, p.vertices.Nodup ∧ p.length < Fintype.card V ∧
      hybridArrivalTime segLen segSpeed tDep d vFallback u v =
        routeArrivalTime tDep segLen segSpeed p := by
  have hcons := isConservativeWeight_segmentTravelTime hLen hSpeed
  obtain ⟨p, hp_nd, hp_lt, hp_eq⟩ := hcons.exists_lt_card_addWeight_eq_shortestPathDist hconn
  refine ⟨p, hp_nd, hp_lt, ?_⟩
  rw [hybridArrivalTime_of_nonempty _ _ _ _ _ hconn, ← hp_eq, WithTop.untopD_coe,
    routeArrivalTime_def, routeTravelTime_def]

end TravelTime

section TrafficModel

/-- Stylized three-regime time-of-day urban traffic model from the fallback speed specification. -/
inductive TrafficRegime | peak | midday | offPeak
  deriving DecidableEq, Repr

/-- Traffic regime at hour `t : ℝ`: `peak` on `[7, 9) ∪ [16, 19)`, `midday` on `[10, 16)`, and
`offPeak` otherwise. -/
noncomputable def trafficRegimeOfTime (t : ℝ) : TrafficRegime := by
  classical
  exact if (7 ≤ t ∧ t < 9) ∨ (16 ≤ t ∧ t < 19) then .peak
  else if 10 ≤ t ∧ t < 16 then .midday else .offPeak

lemma trafficRegimeOfTime_def (t : ℝ) :
    trafficRegimeOfTime t = by
      classical
      exact if (7 ≤ t ∧ t < 9) ∨ (16 ≤ t ∧ t < 19) then .peak
      else if 10 ≤ t ∧ t < 16 then .midday else .offPeak := rfl

/-- Peak hours `[7, 9) ∪ [16, 19)` and midday hours `[10, 16)` are disjoint. -/
theorem disjoint_peak_midday_intervals :
    Disjoint (Set.Ico (7 : ℝ) 9 ∪ Set.Ico 16 19) (Set.Ico (10 : ℝ) 16) := by
  rw [Set.disjoint_left]; rintro t (⟨_, ht9⟩ | ⟨ht16, _⟩) ⟨ht10, ht16'⟩ <;> linarith

@[simp, grind =] theorem trafficRegimeOfTime_eq_peak_iff (t : ℝ) :
    trafficRegimeOfTime t = .peak ↔ t ∈ Set.Ico (7 : ℝ) 9 ∪ Set.Ico 16 19 := by
  classical
  rw [trafficRegimeOfTime_def]; split_ifs with hp hm <;> simp_all
@[simp, grind =] theorem trafficRegimeOfTime_eq_midday_iff (t : ℝ) :
    trafficRegimeOfTime t = .midday ↔ t ∈ Set.Ico (10 : ℝ) 16 := by
  classical
  rw [trafficRegimeOfTime_def]; split_ifs with hp hm
  · exact ⟨fun h ↦ (by cases h), fun hmid ↦
      False.elim ((Set.disjoint_left.mp disjoint_peak_midday_intervals) hp hmid)⟩
  · simp [hm]
  · simp [hm]
@[simp, grind =] theorem trafficRegimeOfTime_eq_offPeak_iff (t : ℝ) :
    trafficRegimeOfTime t = .offPeak ↔
      t ∉ Set.Ico (7 : ℝ) 9 ∪ Set.Ico 16 19 ∧ t ∉ Set.Ico (10 : ℝ) 16 := by
  classical
  rw [trafficRegimeOfTime_def]; split_ifs with hp hm <;> simp_all
theorem trafficRegimeOfTime_of_peak_morning {t : ℝ} (h7 : 7 ≤ t) (h9 : t < 9) :
    trafficRegimeOfTime t = .peak := (trafficRegimeOfTime_eq_peak_iff t).mpr (Or.inl ⟨h7, h9⟩)
theorem trafficRegimeOfTime_of_peak_evening {t : ℝ} (h16 : 16 ≤ t) (h19 : t < 19) :
    trafficRegimeOfTime t = .peak := (trafficRegimeOfTime_eq_peak_iff t).mpr (Or.inr ⟨h16, h19⟩)
theorem trafficRegimeOfTime_of_midday {t : ℝ} (h10 : 10 ≤ t) (h16 : t < 16) :
    trafficRegimeOfTime t = .midday := (trafficRegimeOfTime_eq_midday_iff t).mpr ⟨h10, h16⟩
theorem trafficRegimeOfTime_of_offPeak {t : ℝ}
    (hPeak : t ∉ Set.Ico (7 : ℝ) 9 ∪ Set.Ico 16 19) (hMid : t ∉ Set.Ico (10 : ℝ) 16) :
    trafficRegimeOfTime t = .offPeak := (trafficRegimeOfTime_eq_offPeak_iff t).mpr ⟨hPeak, hMid⟩

/-- Stylized speed interval (in km/h) for each regime: `[20, 30]`, `[30, 40]`, `[35, 50]`. -/
def trafficSpeedBounds : TrafficRegime → Set ℝ
  | .peak => Set.Icc 20 30 | .midday => Set.Icc 30 40 | .offPeak => Set.Icc 35 50

@[simp, grind =] lemma trafficSpeedBounds_peak : trafficSpeedBounds .peak = Set.Icc 20 30 := rfl
@[simp, grind =] lemma trafficSpeedBounds_midday : trafficSpeedBounds .midday = Set.Icc 30 40 := rfl
@[simp, grind =]
lemma trafficSpeedBounds_offPeak : trafficSpeedBounds .offPeak = Set.Icc 35 50 := rfl

/-- Every speed in `trafficSpeedBounds r` lies in `[20, 50]` km/h. -/
theorem mem_Icc_of_mem_trafficSpeedBounds {r : TrafficRegime} {v : ℝ}
    (hv : v ∈ trafficSpeedBounds r) : v ∈ Set.Icc (20 : ℝ) 50 := by
  cases r <;> simp only [trafficSpeedBounds_peak, trafficSpeedBounds_midday,
    trafficSpeedBounds_offPeak, Set.mem_Icc] at hv ⊢ <;> exact ⟨by linarith, by linarith⟩

/-- Every speed in `trafficSpeedBounds r` is at least `20` km/h. -/
theorem twenty_le_of_mem_trafficSpeedBounds {r : TrafficRegime} {v : ℝ}
    (hv : v ∈ trafficSpeedBounds r) : 20 ≤ v := (mem_Icc_of_mem_trafficSpeedBounds hv).1

/-- Every speed in `trafficSpeedBounds r` is strictly positive. -/
theorem pos_of_mem_trafficSpeedBounds {r : TrafficRegime} {v : ℝ}
    (hv : v ∈ trafficSpeedBounds r) : 0 < v :=
  lt_of_lt_of_le (by norm_num) (twenty_le_of_mem_trafficSpeedBounds hv)

/-- Every speed in `trafficSpeedBounds r` is at most `50` km/h. -/
theorem mem_trafficSpeedBounds_le_fifty {r : TrafficRegime} {v : ℝ}
    (hv : v ∈ trafficSpeedBounds r) : v ≤ 50 := (mem_Icc_of_mem_trafficSpeedBounds hv).2

/-- Disconnected hybrid arrival times using `vFallback ∈ trafficSpeedBounds` satisfy
`tDep + d / 50 ≤ a ≤ tDep + d / 20`. -/
theorem hybridArrivalTime_bounds_of_isEmpty_traffic {V : Type*} [Quiver V]
    (segLen : ∀ {a b : V}, (a ⟶ b) → ℝ) (segSpeed : ∀ {a b : V}, (a ⟶ b) → ℝ → ℝ)
    {tDep d vFallback : ℝ} (hd : 0 ≤ d)
    (hv : vFallback ∈ trafficSpeedBounds (trafficRegimeOfTime tDep))
    {u v : V} (hEmpty : IsEmpty (Quiver.Path u v)) :
    tDep + d / 50 ≤ hybridArrivalTime segLen segSpeed tDep d vFallback u v ∧
      hybridArrivalTime segLen segSpeed tDep d vFallback u v ≤ tDep + d / 20 := by
  rw [hybridArrivalTime_of_isEmpty _ _ _ _ _ hEmpty]
  exact ⟨add_le_add_right (div_le_div_of_nonneg_left hd (pos_of_mem_trafficSpeedBounds hv)
      (mem_trafficSpeedBounds_le_fifty hv)) tDep,
    add_le_add_right (div_le_div_of_nonneg_left hd (by norm_num)
      (twenty_le_of_mem_trafficSpeedBounds hv)) tDep⟩

end TrafficModel

end RoadNetwork

/-! ### 2. Half-open discrete time-slot partition -/

section TimeSlots

/-- Binary slot-membership indicator for slot `t : Fin T` of duration `Δ`: `1` iff
`a ∈ [t * Δ, (t + 1) * Δ)`. -/
noncomputable def slotMembership (Δ : ℝ) (T : ℕ) (t : Fin T) (a : ℝ) : ℝ :=
  Optimization.intervalIndicator ((t.1 : ℝ) * Δ) (((t.1 : ℝ) + 1) * Δ) a

lemma slotMembership_def (Δ : ℝ) (T : ℕ) (t : Fin T) (a : ℝ) :
    slotMembership Δ T t a =
      Optimization.intervalIndicator ((t.1 : ℝ) * Δ) (((t.1 : ℝ) + 1) * Δ) a := rfl
/-- `slotMembership Δ T t a` is always binary (`0` or `1`). -/
theorem slotMembership_isBinary (Δ : ℝ) (T : ℕ) (t : Fin T) (a : ℝ) :
    Optimization.IsBinary (slotMembership Δ T t a) :=
  Optimization.isBinary_intervalIndicator ((t.1 : ℝ) * Δ) (((t.1 : ℝ) + 1) * Δ) a
@[simp, grind =] lemma slotMembership_eq_one_iff (Δ : ℝ) (T : ℕ) (t : Fin T) (a : ℝ) :
    slotMembership Δ T t a = 1 ↔ (t.1 : ℝ) * Δ ≤ a ∧ a < ((t.1 : ℝ) + 1) * Δ := by
  rw [slotMembership_def, Optimization.intervalIndicator_eq_one_iff]
@[simp, grind =] lemma slotMembership_eq_zero_iff (Δ : ℝ) (T : ℕ) (t : Fin T) (a : ℝ) :
    slotMembership Δ T t a = 0 ↔ a < (t.1 : ℝ) * Δ ∨ ((t.1 : ℝ) + 1) * Δ ≤ a := by
  rw [slotMembership_def, Optimization.intervalIndicator_eq_zero_iff]
lemma slotMembership_nonneg (Δ : ℝ) (T : ℕ) (t : Fin T) (a : ℝ) :
    0 ≤ slotMembership Δ T t a := (slotMembership_isBinary Δ T t a).nonneg
lemma slotMembership_le_one (Δ : ℝ) (T : ℕ) (t : Fin T) (a : ℝ) :
    slotMembership Δ T t a ≤ 1 := (slotMembership_isBinary Δ T t a).le_one

/-- For `0 < Δ`, an arrival time `a` can belong to at most one slot `t : Fin T`. -/
theorem eq_of_slotMembership_eq_one {Δ : ℝ} (hΔ : 0 < Δ) {T : ℕ} {t₁ t₂ : Fin T} {a : ℝ}
    (h1 : slotMembership Δ T t₁ a = 1) (h2 : slotMembership Δ T t₂ a = 1) : t₁ = t₂ := by
  rw [slotMembership_eq_one_iff] at h1 h2; ext; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmul := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt hlt : ((t₁.1 : ℝ) + 1) ≤ t₂.1) hΔ.le
    linarith [h1.2, h2.1]
  · have hmul := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt hgt : ((t₂.1 : ℝ) + 1) ≤ t₁.1) hΔ.le
    linarith [h2.2, h1.1]

/-- Exact half-open partition identity: `∑ t : Fin T, slotMembership Δ T t a` equals the indicator
of `[0, T * Δ)` whenever `0 ≤ Δ`. -/
theorem sum_slotMembership_eq_intervalIndicator {Δ : ℝ} (hΔ : 0 ≤ Δ) (T : ℕ) (a : ℝ) :
    ∑ t : Fin T, slotMembership Δ T t a = Optimization.intervalIndicator 0 ((T : ℝ) * Δ) a := by
  induction T with
  | zero => simp [Optimization.intervalIndicator_of_le_empty (le_refl (0 : ℝ)) a]
  | succ T ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ i : Fin T, slotMembership Δ (T + 1) i.castSucc a =
        ∑ i : Fin T, slotMembership Δ T i a :=
      Finset.sum_congr rfl fun i _ ↦ by simp [slotMembership_def]
    have hlast : slotMembership Δ (T + 1) (Fin.last T) a =
        Optimization.intervalIndicator ((T : ℝ) * Δ) (((T + 1 : ℕ) : ℝ) * Δ) a := by
      simp [slotMembership_def]
    rw [hcast, ih, hlast]
    exact Optimization.intervalIndicator_add_partition (mul_nonneg (Nat.cast_nonneg T) hΔ)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ T) hΔ)

/-- Every `a ∈ [0, T * Δ)` belongs to a unique discrete slot `t : Fin T` whenever `0 < Δ`. -/
theorem existsUnique_slotMembership_eq_one {Δ : ℝ} (hΔ : 0 < Δ) {T : ℕ} {a : ℝ}
    (ha : a ∈ Set.Ico 0 ((T : ℝ) * Δ)) : ∃! t : Fin T, slotMembership Δ T t a = 1 := by
  have hsum : ∑ t : Fin T, slotMembership Δ T t a = 1 := by
    rw [sum_slotMembership_eq_intervalIndicator hΔ.le, Optimization.intervalIndicator_eq_one_iff]
    exact ha
  obtain ⟨t, ht⟩ : ∃ t : Fin T, slotMembership Δ T t a = 1 := by
    by_contra hnone; push Not at hnone
    have hsum0 : ∑ t : Fin T, slotMembership Δ T t a = 0 :=
      Finset.sum_eq_zero fun t _ ↦ (slotMembership_isBinary Δ T t a).eq_zero_of_ne_one (hnone t)
    linarith
  exact ⟨t, ht, fun t' ht' ↦ eq_of_slotMembership_eq_one hΔ ht' ht⟩

/-- Outside `[0, T * Δ)`, all slot-membership indicators sum to `0` whenever `0 ≤ Δ`. -/
theorem sum_slotMembership_eq_zero_of_notMem {Δ : ℝ} (hΔ : 0 ≤ Δ) {T : ℕ} {a : ℝ}
    (ha : a ∉ Set.Ico 0 ((T : ℝ) * Δ)) : ∑ t : Fin T, slotMembership Δ T t a = 0 := by
  rw [sum_slotMembership_eq_intervalIndicator hΔ, Optimization.intervalIndicator_eq_zero_iff]
  rw [Set.mem_Ico, not_and_or, not_le, not_lt] at ha; exact ha

/-- Any two arrivals `a1` and `a2` assigned to the same slot `t` satisfy `|a1 - a2| < Δ`. -/
theorem abs_sub_lt_of_slotMembership_eq_one {Δ : ℝ} {T : ℕ} {t : Fin T} {a1 a2 : ℝ}
    (h1 : slotMembership Δ T t a1 = 1) (h2 : slotMembership Δ T t a2 = 1) : |a1 - a2| < Δ := by
  rw [slotMembership_eq_one_iff] at h1 h2; rw [abs_lt]; constructor <;> linarith

end TimeSlots

/-! ### 3. Spatial and temporal feasibility indicators -/

section Feasibility

/-- Binary spatial feasibility indicator: `1` if `d ≤ distMax` and `0` otherwise. -/
noncomputable def spatialIndicator (d distMax : ℝ) : ℝ := if d ≤ distMax then 1 else 0

lemma spatialIndicator_def (d distMax : ℝ) :
    spatialIndicator d distMax = if d ≤ distMax then 1 else 0 := rfl
/-- `spatialIndicator d distMax` is always binary (`0` or `1`). -/
theorem spatialIndicator_isBinary (d distMax : ℝ) :
    Optimization.IsBinary (spatialIndicator d distMax) := Optimization.isBinary_ite (d ≤ distMax)
@[simp, grind =] lemma spatialIndicator_eq_one_iff (d distMax : ℝ) :
    spatialIndicator d distMax = 1 ↔ d ≤ distMax := by
  rw [spatialIndicator_def]; split_ifs with h <;> simp [h]
@[simp, grind =] lemma spatialIndicator_eq_zero_iff (d distMax : ℝ) :
    spatialIndicator d distMax = 0 ↔ distMax < d := by
  rw [spatialIndicator_def]; split_ifs with h
  · exact ⟨fun h10 ↦ by norm_num at h10, fun hlt ↦ by linarith⟩
  · exact ⟨fun _ ↦ lt_of_not_ge h, fun _ ↦ rfl⟩
lemma spatialIndicator_nonneg (d distMax : ℝ) : 0 ≤ spatialIndicator d distMax :=
  (spatialIndicator_isBinary d distMax).nonneg
lemma spatialIndicator_le_one (d distMax : ℝ) : spatialIndicator d distMax ≤ 1 :=
  (spatialIndicator_isBinary d distMax).le_one

/-- `spatialIndicator` is antitone in travel distance `d`. -/
theorem spatialIndicator_antitone_dist {d₁ d₂ distMax : ℝ} (h : d₁ ≤ d₂) :
    spatialIndicator d₂ distMax ≤ spatialIndicator d₁ distMax := by
  rw [spatialIndicator_def, spatialIndicator_def]
  split_ifs with h2 h1 h1 <;>
    first | exact le_rfl | exact zero_le_one | exact absurd (h.trans h2) h1

/-- `spatialIndicator` is monotone in detour radius `distMax`. -/
theorem spatialIndicator_mono_distMax {d m₁ m₂ : ℝ} (h : m₁ ≤ m₂) :
    spatialIndicator d m₁ ≤ spatialIndicator d m₂ := by
  rw [spatialIndicator_def, spatialIndicator_def]
  split_ifs with h1 h2 h2 <;>
    first | exact le_rfl | exact zero_le_one | exact absurd (h1.trans h) h2

/-- Finite subset of spatially feasible WCPs `k : K` for EV decision event `i : ι` within
detour bound `distMax`. -/
noncomputable def feasibleWCPs {ι K : Type*} [Fintype K]
    (dist : ι → K → ℝ) (distMax : ℝ) (i : ι) : Finset K := by
  classical
  exact Finset.univ.filter fun k ↦ dist i k ≤ distMax

@[simp, grind =] theorem mem_feasibleWCPs {ι K : Type*} [Fintype K] {dist : ι → K → ℝ}
    {distMax : ℝ} {i : ι} {k : K} : k ∈ feasibleWCPs dist distMax i ↔ dist i k ≤ distMax := by
  classical
  simp [feasibleWCPs]
/-- Membership in `feasibleWCPs` coincides with `spatialIndicator = 1`. -/
theorem mem_feasibleWCPs_iff_spatialIndicator_eq_one {ι K : Type*} [Fintype K]
    {dist : ι → K → ℝ} {distMax : ℝ} {i : ι} {k : K} :
    k ∈ feasibleWCPs dist distMax i ↔ spatialIndicator (dist i k) distMax = 1 := by
  rw [mem_feasibleWCPs, spatialIndicator_eq_one_iff]
/-- Widening `distMax` enlarges `feasibleWCPs`. -/
theorem feasibleWCPs_mono_distMax {ι K : Type*} [Fintype K]
    (dist : ι → K → ℝ) {m₁ m₂ : ℝ} (h : m₁ ≤ m₂) (i : ι) :
    feasibleWCPs dist m₁ i ⊆ feasibleWCPs dist m₂ i := fun _ hk ↦
  mem_feasibleWCPs.mpr ((mem_feasibleWCPs.mp hk).trans h)
/-- A WCP `k` is jointly spatially feasible for `(i, j)` iff both spatial indicators equal `1`. -/
theorem mem_feasibleWCPs_inter_iff {ι₁ ι₂ K : Type*} [Fintype K] [DecidableEq K]
    {distC : ι₁ → K → ℝ} {distS : ι₂ → K → ℝ} {distMaxC distMaxS : ℝ}
    {i : ι₁} {j : ι₂} {k : K} :
    k ∈ feasibleWCPs distC distMaxC i ∩ feasibleWCPs distS distMaxS j ↔
      spatialIndicator (distC i k) distMaxC = 1 ∧
        spatialIndicator (distS j k) distMaxS = 1 := by
  simp only [Finset.mem_inter, mem_feasibleWCPs, spatialIndicator_eq_one_iff]

/-- Binary slot-indexed temporal feasibility indicator: `1` iff `|ac - as| ≤ min wc ws` and
both arrivals `ac, as` fall in slot `t : Fin T`. -/
noncomputable def temporalIndicator (Δ : ℝ) (T : ℕ) (ac as wc ws : ℝ) (t : Fin T) : ℝ :=
  if |ac - as| ≤ min wc ws ∧ slotMembership Δ T t ac = 1 ∧ slotMembership Δ T t as = 1
  then 1 else 0

lemma temporalIndicator_def (Δ : ℝ) (T : ℕ) (ac as wc ws : ℝ) (t : Fin T) :
    temporalIndicator Δ T ac as wc ws t =
      if |ac - as| ≤ min wc ws ∧ slotMembership Δ T t ac = 1 ∧ slotMembership Δ T t as = 1
      then 1 else 0 := rfl
/-- `temporalIndicator Δ T ac as wc ws t` is always binary (`0` or `1`). -/
theorem temporalIndicator_isBinary (Δ : ℝ) (T : ℕ) (ac as wc ws : ℝ) (t : Fin T) :
    Optimization.IsBinary (temporalIndicator Δ T ac as wc ws t) := Optimization.isBinary_ite _
@[simp, grind =] lemma temporalIndicator_eq_one_iff (Δ : ℝ) (T : ℕ) (ac as wc ws : ℝ)
    (t : Fin T) : temporalIndicator Δ T ac as wc ws t = 1 ↔
      |ac - as| ≤ min wc ws ∧ slotMembership Δ T t ac = 1 ∧ slotMembership Δ T t as = 1 := by
  rw [temporalIndicator_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h10 ↦ by norm_num at h10, fun h' ↦ False.elim (h h')⟩
@[simp, grind =] lemma temporalIndicator_eq_zero_iff (Δ : ℝ) (T : ℕ) (ac as wc ws : ℝ)
    (t : Fin T) : temporalIndicator Δ T ac as wc ws t = 0 ↔
      min wc ws < |ac - as| ∨ slotMembership Δ T t ac = 0 ∨ slotMembership Δ T t as = 0 := by
  rw [temporalIndicator_def]; split_ifs with h
  · refine ⟨fun h10 ↦ by norm_num at h10, fun hor ↦ ?_⟩
    rcases hor with hlt | hc0 | hs0 <;> linarith [h.1, h.2.1, h.2.2]
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    by_contra hnor; push Not at hnor
    exact h ⟨hnor.1, (slotMembership_isBinary Δ T t ac).eq_one_of_ne_zero hnor.2.1,
      (slotMembership_isBinary Δ T t as).eq_one_of_ne_zero hnor.2.2⟩
lemma temporalIndicator_nonneg (Δ : ℝ) (T : ℕ) (ac as wc ws : ℝ) (t : Fin T) :
    0 ≤ temporalIndicator Δ T ac as wc ws t := (temporalIndicator_isBinary Δ T ac as wc ws t).nonneg
lemma temporalIndicator_le_one (Δ : ℝ) (T : ℕ) (ac as wc ws : ℝ) (t : Fin T) :
    temporalIndicator Δ T ac as wc ws t ≤ 1 := (temporalIndicator_isBinary Δ T ac as wc ws t).le_one
/-- Symmetry of `temporalIndicator` under swapping consumer and provider parameters. -/
theorem temporalIndicator_comm (Δ : ℝ) (T : ℕ) (ac as wc ws : ℝ) (t : Fin T) :
    temporalIndicator Δ T ac as wc ws t = temporalIndicator Δ T as ac ws wc t := by
  rw [temporalIndicator_def, temporalIndicator_def]; refine if_congr ?_ rfl rfl
  rw [abs_sub_comm ac as, min_comm wc ws]; exact and_congr_right fun _ ↦ and_comm
/-- Left slot-membership upper bound for `temporalIndicator`. -/
theorem temporalIndicator_le_slotMembership_left (Δ : ℝ) (T : ℕ) (ac as wc ws : ℝ) (t : Fin T) :
    temporalIndicator Δ T ac as wc ws t ≤ slotMembership Δ T t ac := by
  by_cases h : temporalIndicator Δ T ac as wc ws t = 1
  · rw [h, ((temporalIndicator_eq_one_iff _ _ _ _ _ _ _).mp h).2.1]
  · rw [(temporalIndicator_isBinary Δ T ac as wc ws t).eq_zero_of_ne_one h]
    exact slotMembership_nonneg Δ T t ac
/-- Right slot-membership upper bound for `temporalIndicator`. -/
theorem temporalIndicator_le_slotMembership_right (Δ : ℝ) (T : ℕ) (ac as wc ws : ℝ) (t : Fin T) :
    temporalIndicator Δ T ac as wc ws t ≤ slotMembership Δ T t as := by
  rw [temporalIndicator_comm]; exact temporalIndicator_le_slotMembership_left Δ T as ac ws wc t
/-- Whenever `temporalIndicator = 1`, the continuous waiting-tolerance inequality holds. -/
theorem abs_sub_le_of_temporalIndicator_eq_one {Δ : ℝ} {T : ℕ} {ac as wc ws : ℝ} {t : Fin T}
    (h : temporalIndicator Δ T ac as wc ws t = 1) : |ac - as| ≤ min wc ws :=
  ((temporalIndicator_eq_one_iff Δ T ac as wc ws t).mp h).1
/-- Whenever `temporalIndicator = 1`, the arrival difference is strictly below `Δ`. -/
theorem abs_sub_lt_of_temporalIndicator_eq_one {Δ : ℝ} {T : ℕ} {ac as wc ws : ℝ} {t : Fin T}
    (h : temporalIndicator Δ T ac as wc ws t = 1) : |ac - as| < Δ := by
  obtain ⟨_, hc, hs⟩ := (temporalIndicator_eq_one_iff Δ T ac as wc ws t).mp h
  exact abs_sub_lt_of_slotMembership_eq_one hc hs
/-- Slot uniqueness for `temporalIndicator`: for `0 < Δ`, at most one slot `t : Fin T` has
`temporalIndicator = 1`. -/
theorem eq_of_temporalIndicator_eq_one {Δ : ℝ} (hΔ : 0 < Δ) {T : ℕ} {ac as wc ws : ℝ}
    {t₁ t₂ : Fin T} (h1 : temporalIndicator Δ T ac as wc ws t₁ = 1)
    (h2 : temporalIndicator Δ T ac as wc ws t₂ = 1) : t₁ = t₂ :=
  eq_of_slotMembership_eq_one hΔ
    ((temporalIndicator_eq_one_iff Δ T ac as wc ws t₁).mp h1).2.1
    ((temporalIndicator_eq_one_iff Δ T ac as wc ws t₂).mp h2).2.1
/-- For `0 < Δ`, the sum of `temporalIndicator` across all slots `t : Fin T` is at most `1`. -/
theorem sum_temporalIndicator_le_one {Δ : ℝ} (hΔ : 0 < Δ) (T : ℕ) (ac as wc ws : ℝ) :
    ∑ t : Fin T, temporalIndicator Δ T ac as wc ws t ≤ 1 := by
  by_cases hex : ∃ t₀ : Fin T, temporalIndicator Δ T ac as wc ws t₀ = 1
  · obtain ⟨t₀, ht₀⟩ := hex
    have hsingle : ∀ t ∈ (Finset.univ : Finset (Fin T)),
        t ≠ t₀ → temporalIndicator Δ T ac as wc ws t = 0 := fun t _ hne ↦
      (temporalIndicator_isBinary Δ T ac as wc ws t).eq_zero_of_ne_one
        fun h1 ↦ hne (eq_of_temporalIndicator_eq_one hΔ h1 ht₀)
    rw [Finset.sum_eq_single t₀ hsingle fun hmem ↦ False.elim (hmem (Finset.mem_univ t₀)), ht₀]
  · push Not at hex
    have h0 : ∑ t : Fin T, temporalIndicator Δ T ac as wc ws t = 0 :=
      Finset.sum_eq_zero fun t _ ↦
        (temporalIndicator_isBinary Δ T ac as wc ws t).eq_zero_of_ne_one (hex t)
    linarith

end Feasibility

/-! ### 4. Transferable energy cap and Definition 1 Suitability Score -/

section EnergyAndSuitability

/-- Maximum transferable energy within one slot of duration `Δ`, bounded by consumer demand `ec`,
provider supply `es`, and WCP energy rate limit `pk * Δ`. -/
noncomputable def transferCap (ec es pk Δ : ℝ) : ℝ := min ec (min es (pk * Δ))

lemma transferCap_def (ec es pk Δ : ℝ) : transferCap ec es pk Δ = min ec (min es (pk * Δ)) := rfl
/-- Nonnegativity of `transferCap` under nonnegative inputs. -/
theorem transferCap_nonneg {ec es pk Δ : ℝ}
    (hec : 0 ≤ ec) (hes : 0 ≤ es) (hpk : 0 ≤ pk) (hΔ : 0 ≤ Δ) : 0 ≤ transferCap ec es pk Δ :=
  le_min hec (le_min hes (mul_nonneg hpk hΔ))
/-- Positivity of `transferCap` under strictly positive inputs. -/
theorem transferCap_pos {ec es pk Δ : ℝ}
    (hec : 0 < ec) (hes : 0 < es) (hpk : 0 < pk) (hΔ : 0 < Δ) : 0 < transferCap ec es pk Δ :=
  lt_min hec (lt_min hes (mul_pos hpk hΔ))
theorem transferCap_le_demand (ec es pk Δ : ℝ) : transferCap ec es pk Δ ≤ ec := min_le_left _ _
theorem transferCap_le_supply (ec es pk Δ : ℝ) : transferCap ec es pk Δ ≤ es :=
  (min_le_right _ _).trans (min_le_left _ _)
theorem transferCap_le_rate (ec es pk Δ : ℝ) : transferCap ec es pk Δ ≤ pk * Δ :=
  (min_le_right _ _).trans (min_le_right _ _)
/-- Exact lower-bound characterization for `transferCap`. -/
theorem le_transferCap_iff (x ec es pk Δ : ℝ) :
    x ≤ transferCap ec es pk Δ ↔ x ≤ ec ∧ x ≤ es ∧ x ≤ pk * Δ := by
  rw [transferCap_def, le_min_iff, le_min_iff]
/-- Symmetry of `transferCap` in demand `ec` and supply `es`. -/
theorem transferCap_comm_demand_supply (ec es pk Δ : ℝ) :
    transferCap ec es pk Δ = transferCap es ec pk Δ := by
  rw [transferCap_def, transferCap_def, min_left_comm]
/-- Componentwise monotonicity of `transferCap` for nonnegative speeds and durations. -/
theorem transferCap_mono {ec₁ ec₂ es₁ es₂ pk₁ pk₂ Δ₁ Δ₂ : ℝ}
    (hec : ec₁ ≤ ec₂) (hes : es₁ ≤ es₂) (hpk : pk₁ ≤ pk₂) (hΔ : Δ₁ ≤ Δ₂)
    (hpk₁ : 0 ≤ pk₁) (hΔ₁ : 0 ≤ Δ₁) :
    transferCap ec₁ es₁ pk₁ Δ₁ ≤ transferCap ec₂ es₂ pk₂ Δ₂ :=
  min_le_min hec (min_le_min hes (mul_le_mul hpk hΔ hΔ₁ (hpk₁.trans hpk)))

/-- Prediction-derived suitability probability `Real.sigmoid s` for raw score `s : ℝ`. -/
noncomputable def suitabilityProb (s : ℝ) : ℝ := Real.sigmoid s

lemma suitabilityProb_def (s : ℝ) : suitabilityProb s = Real.sigmoid s := rfl
@[simp, grind =] lemma suitabilityProb_zero : suitabilityProb 0 = 2⁻¹ := Real.sigmoid_zero
theorem suitabilityProb_pos (s : ℝ) : 0 < suitabilityProb s := Real.sigmoid_pos s
theorem suitabilityProb_lt_one (s : ℝ) : suitabilityProb s < 1 := Real.sigmoid_lt_one s
/-- Every suitability probability lies in the open unit interval `(0, 1)`. -/
theorem suitabilityProb_mem_Ioo (s : ℝ) : suitabilityProb s ∈ Set.Ioo 0 1 :=
  ⟨suitabilityProb_pos s, suitabilityProb_lt_one s⟩
theorem suitabilityProb_strictMono : StrictMono suitabilityProb := Real.sigmoid_strictMono
theorem suitabilityProb_neg (s : ℝ) : suitabilityProb (-s) = 1 - suitabilityProb s :=
  Real.sigmoid_neg s
/-- Logit realization for `suitabilityProb`. -/
theorem suitabilityProb_logit {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    suitabilityProb (Real.log (q / (1 - q))) = q := Real.sigmoid_log_div_one_sub hq0 hq1

/-- Pairwise suitability score `(Real.sigmoid sc + Real.sigmoid sp) / 2`. -/
noncomputable def pairSuitability (sc sp : ℝ) : ℝ := (Real.sigmoid sc + Real.sigmoid sp) / 2

lemma pairSuitability_def (sc sp : ℝ) :
    pairSuitability sc sp = (Real.sigmoid sc + Real.sigmoid sp) / 2 := rfl
theorem pairSuitability_eq_mean (sc sp : ℝ) :
    pairSuitability sc sp = (suitabilityProb sc + suitabilityProb sp) / 2 := rfl
/-- `pairSuitability sc sp` is strictly positive for all raw scores `sc, sp : ℝ`. -/
theorem pairSuitability_pos (sc sp : ℝ) : 0 < pairSuitability sc sp := by
  rw [pairSuitability_def]
  exact div_pos (add_pos (Real.sigmoid_pos sc) (Real.sigmoid_pos sp)) (by norm_num)
/-- `pairSuitability sc sp` is strictly less than `1` for all raw scores `sc, sp : ℝ`. -/
theorem pairSuitability_lt_one (sc sp : ℝ) : pairSuitability sc sp < 1 := by
  rw [pairSuitability_def]; linarith [Real.sigmoid_lt_one sc, Real.sigmoid_lt_one sp]
/-- Every pairwise suitability score lies in `(0, 1)`. -/
theorem pairSuitability_mem_Ioo (sc sp : ℝ) : pairSuitability sc sp ∈ Set.Ioo 0 1 :=
  ⟨pairSuitability_pos sc sp, pairSuitability_lt_one sc sp⟩
/-- Symmetry of `pairSuitability` in consumer and provider raw scores. -/
theorem pairSuitability_comm (sc sp : ℝ) : pairSuitability sc sp = pairSuitability sp sc := by
  rw [pairSuitability_def, pairSuitability_def, add_comm]
theorem pairSuitability_self (s : ℝ) : pairSuitability s s = suitabilityProb s := by
  rw [pairSuitability_def, suitabilityProb_def]; ring
/-- `pairSuitability` is strictly increasing in consumer raw score `sc`. -/
theorem pairSuitability_strictMono_left (sp : ℝ) :
    StrictMono (fun sc ↦ pairSuitability sc sp) := by
  intro a b hab; dsimp only; rw [pairSuitability_def, pairSuitability_def]
  exact div_lt_div_of_pos_right (add_lt_add_left (Real.sigmoid_strictMono hab) _) (by norm_num)
/-- `pairSuitability` is strictly increasing in provider raw score `sp`. -/
theorem pairSuitability_strictMono_right (sc : ℝ) :
    StrictMono (fun sp ↦ pairSuitability sc sp) := by
  intro a b hab; dsimp only; rw [pairSuitability_def, pairSuitability_def]
  exact div_lt_div_of_pos_right (add_lt_add_right (Real.sigmoid_strictMono hab) _) (by norm_num)
/-- Exact logit surjectivity onto `(0, 1)`: every `q ∈ (0, 1)` is realized as
`pairSuitability sc sp` by taking `sc = sp = log (q / (1 - q))`. -/
theorem exists_scores_pairSuitability_eq {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    ∃ sc sp : ℝ, pairSuitability sc sp = q :=
  ⟨Real.log (q / (1 - q)), Real.log (q / (1 - q)), by
    rw [pairSuitability_self, suitabilityProb_logit hq.1 hq.2]⟩

end EnergyAndSuitability

/-! ### 5. Non-vacuity and boundary witnesses -/

section Witnesses

section FinTwoRoadWitness
attribute [local instance] Quiver.finTwoArcQuiver

private lemma finTwoArc_isEmpty_one_zero : IsEmpty (Quiver.Path (1 : Fin 2) 0) :=
  ⟨fun p ↦ by
    have hmono : ∀ {a b : Fin 2}, Quiver.Path a b → a ≤ b := fun q ↦ by
      induction q with | nil => exact le_rfl | cons _ e ih => exact ih.trans e.down.le
    have hle := hmono p; omega⟩

private lemma finTwoArc_path_zero_one (e01 : (0 : Fin 2) ⟶ 1) (p : Quiver.Path (0 : Fin 2) 1) :
    p = e01.toPath := by
  cases p with
  | cons q e =>
    rename_i b; have hb : b = 0 := by have := e.down; have := b.2; omega
    subst hb
    cases q with
    | nil => have he : e = e01 := by cases e; cases e01; rfl
             rw [he, Quiver.Hom.toPath]
    | cons _ e' => exfalso; have := e'.down; omega

/-- Concrete `Fin 2` hybrid arrival-time witness: on `Quiver.finTwoArcQuiver`, `(0, 1)` is
connected with peak departure `tDep = 8`, length `10`, speed `25 ∈ [20, 30]`, giving arrival
`42 / 5`; `(1, 0)` triggers disconnected fallback `8 + 15 / 30 = 17 / 2`. -/
theorem finTwoHybridArrival_witness :
    let segLen : ∀ {a b : Fin 2}, (a ⟶ b) → ℝ := fun _ ↦ 10
    let segSpeed : ∀ {a b : Fin 2}, (a ⟶ b) → ℝ → ℝ := fun _ _ ↦ 25
    let e01 : (0 : Fin 2) ⟶ 1 := ⟨by decide⟩
    (25 : ℝ) ∈ trafficSpeedBounds (trafficRegimeOfTime 8) ∧
      routeArrivalTime 8 segLen segSpeed e01.toPath = 42 / 5 ∧
      hybridArrivalTime segLen segSpeed 8 15 30 0 1 = 42 / 5 ∧
      hybridArrivalTime segLen segSpeed 8 15 30 1 0 = 17 / 2 := by
  intro segLen segSpeed e01
  have hLen : ∀ ⦃a b : Fin 2⦄ (e : a ⟶ b), 0 ≤ segLen e := fun _ _ _ ↦ by norm_num
  have hSpeed : ∀ ⦃a b : Fin 2⦄ (e : a ⟶ b), 0 < segSpeed e 8 := fun _ _ _ ↦ by norm_num
  have hRoute : routeArrivalTime 8 segLen segSpeed e01.toPath = 42 / 5 := by
    rw [Quiver.Hom.toPath, routeArrivalTime_cons, routeArrivalTime_nil]; norm_num [segLen, segSpeed]
  have hConn : hybridArrivalTime segLen segSpeed 8 15 30 0 1 = 42 / 5 := by
    refine le_antisymm
      ((hybridArrivalTime_le_routeArrivalTime hLen hSpeed 15 30 e01.toPath).trans hRoute.le) ?_
    rw [hybridArrivalTime_of_nonempty _ _ _ _ _ ⟨e01.toPath⟩,
      shortestPathDist_eq_csInf_of_nonneg (fun _ _ e ↦ div_nonneg (hLen e) (hSpeed e).le)
        ⟨e01.toPath⟩, WithTop.untopD_coe]
    have hge : (2 : ℝ) / 5 ≤ sInf (Set.range fun p : Quiver.Path (0 : Fin 2) 1 ↦
        p.addWeight fun {_ _} e ↦ segLen e / segSpeed e 8) := by
      refine le_csInf ⟨_, e01.toPath, rfl⟩ fun _ ⟨p, hp⟩ ↦ ?_
      rw [← hp, finTwoArc_path_zero_one e01 p, Quiver.Hom.toPath]; dsimp only
      rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil, zero_add]
      norm_num [segLen, segSpeed]
    linarith
  refine ⟨?_, hRoute, hConn, ?_⟩
  · rw [trafficRegimeOfTime_of_peak_morning (by norm_num) (by norm_num), trafficSpeedBounds_peak]
    norm_num
  · rw [hybridArrivalTime_of_isEmpty _ _ _ _ _ finTwoArc_isEmpty_one_zero]; norm_num

end FinTwoRoadWitness

/-- Acyclic 3-node road quiver `0 ⟶ 1 ⟶ 2` with direct arc `0 ⟶ 2`. -/
@[instance_reducible] def finThreeRoadQuiver : Quiver (Fin 3) where Hom u v := PLift (u < v)

section FinThreeRoadWitness
attribute [local instance] finThreeRoadQuiver

private lemma finThreeRoad_isEmpty_two_zero : IsEmpty (Quiver.Path (2 : Fin 3) 0) :=
  ⟨fun p ↦ by
    have hmono : ∀ {a b : Fin 3}, Quiver.Path a b → a ≤ b := fun q ↦ by
      induction q with | nil => exact le_rfl | cons _ e ih => exact ih.trans e.down.le
    have hle := hmono p; omega⟩

/-- Concrete `Fin 3` shortest-path vs. direct-route separation witness: route `0 ⟶ 1 ⟶ 2` beats
the direct arc `0 ⟶ 2`, while `(2, 0)` uses the disconnected fallback. -/
theorem finThreeShortestRoute_witness :
    let segLen : ∀ {a b : Fin 3}, (a ⟶ b) → ℝ :=
      fun {a b} _ ↦ if a.1 = 0 ∧ b.1 = 2 then 25 else 10
    let segSpeed : ∀ {a b : Fin 3}, (a ⟶ b) → ℝ → ℝ := fun _ _ ↦ 25
    let e01 : (0 : Fin 3) ⟶ 1 := ⟨by decide⟩
    let e12 : (1 : Fin 3) ⟶ 2 := ⟨by decide⟩
    let e02 : (0 : Fin 3) ⟶ 2 := ⟨by decide⟩
    hybridArrivalTime segLen segSpeed 8 9 45 0 2 ≤
        routeArrivalTime 8 segLen segSpeed ((e01.toPath).cons e12) ∧
      routeArrivalTime 8 segLen segSpeed ((e01.toPath).cons e12) <
        routeArrivalTime 8 segLen segSpeed e02.toPath ∧
      hybridArrivalTime segLen segSpeed 8 9 45 2 0 = 41 / 5 := by
  intro segLen segSpeed e01 e12 e02
  have hLen : ∀ ⦃a b : Fin 3⦄ (e : a ⟶ b), 0 ≤ segLen e := fun a b _ ↦ by
    dsimp [segLen]; split_ifs <;> norm_num
  have hSpeed : ∀ ⦃a b : Fin 3⦄ (e : a ⟶ b), 0 < segSpeed e 8 := fun _ _ _ ↦ by norm_num
  have hTwoHop : routeArrivalTime 8 segLen segSpeed ((e01.toPath).cons e12) = 44 / 5 := by
    rw [Quiver.Hom.toPath, routeArrivalTime_cons, routeArrivalTime_cons, routeArrivalTime_nil]
    norm_num [segLen, segSpeed]
  have hDirect : routeArrivalTime 8 segLen segSpeed e02.toPath = 9 := by
    rw [Quiver.Hom.toPath, routeArrivalTime_cons, routeArrivalTime_nil]; norm_num [segLen, segSpeed]
  refine ⟨hybridArrivalTime_le_routeArrivalTime hLen hSpeed 9 45 ((e01.toPath).cons e12),
    by linarith, ?_⟩
  rw [hybridArrivalTime_of_isEmpty _ _ _ _ _ finThreeRoad_isEmpty_two_zero]; norm_num

end FinThreeRoadWitness

/-- Concrete regime-classification and speed-bound witnesses across peak (`8`, `17`), midday
(`12`), and off-peak (`9`, `20`) hours. -/
theorem trafficRegime_witness :
    trafficRegimeOfTime 8 = .peak ∧ trafficRegimeOfTime 17 = .peak ∧
      trafficRegimeOfTime 12 = .midday ∧ trafficRegimeOfTime 9 = .offPeak ∧
      trafficRegimeOfTime 20 = .offPeak ∧
      (25 : ℝ) ∈ trafficSpeedBounds (trafficRegimeOfTime 8) ∧
      (35 : ℝ) ∈ trafficSpeedBounds (trafficRegimeOfTime 12) ∧
      (45 : ℝ) ∈ trafficSpeedBounds (trafficRegimeOfTime 9) := by
  have h8 : trafficRegimeOfTime 8 = .peak :=
    trafficRegimeOfTime_of_peak_morning (by norm_num) (by norm_num)
  have h12 : trafficRegimeOfTime 12 = .midday :=
    trafficRegimeOfTime_of_midday (by norm_num) (by norm_num)
  have h9 : trafficRegimeOfTime 9 = .offPeak :=
    trafficRegimeOfTime_of_offPeak (by norm_num) (by norm_num)
  refine ⟨h8, trafficRegimeOfTime_of_peak_evening (by norm_num) (by norm_num), h12, h9,
    trafficRegimeOfTime_of_offPeak (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · rw [h8, trafficSpeedBounds_peak]; norm_num
  · rw [h12, trafficSpeedBounds_midday]; norm_num
  · rw [h9, trafficSpeedBounds_offPeak]; norm_num

/-- Exact slot-boundary (`a = Δ = 1`), cross-boundary temporal-feasibility, and spatial-feasibility
witnesses. -/
theorem slot_and_feasibility_witness :
    slotMembership 1 24 0 1 = 0 ∧ slotMembership 1 24 1 1 = 1 ∧
      (∀ t : Fin 24, temporalIndicator 1 24 (7 / 8) (9 / 8) (1 / 2) (1 / 2) t = 0) ∧
      temporalIndicator 1 24 1 (5 / 4) (1 / 2) (1 / 2) 1 = 1 ∧
      spatialIndicator 4 10 = 1 ∧ spatialIndicator 12 10 = 0 ∧
      ((0 : Fin 2) ∈ feasibleWCPs (fun (_ : Fin 1) (k : Fin 2) ↦ if k.1 = 0 then 4 else 12)
        10 0) ∧
      ((1 : Fin 2) ∉ feasibleWCPs (fun (_ : Fin 1) (k : Fin 2) ↦ if k.1 = 0 then 4 else 12)
        10 0) := by
  refine ⟨by rw [slotMembership_eq_zero_iff]; norm_num,
    by rw [slotMembership_eq_one_iff]; norm_num, ?_, ?_,
    by rw [spatialIndicator_eq_one_iff]; norm_num,
    by rw [spatialIndicator_eq_zero_iff]; norm_num,
    by rw [mem_feasibleWCPs]; norm_num, by rw [mem_feasibleWCPs]; norm_num⟩
  · intro t; rw [temporalIndicator_eq_zero_iff]
    by_cases ht : t.1 = 0
    · right; right; rw [slotMembership_eq_zero_iff, ht]; norm_num
    · right; left; rw [slotMembership_eq_zero_iff]; left
      have ht1 : (1 : ℝ) ≤ t.1 := by exact_mod_cast Nat.pos_of_ne_zero ht
      linarith
  · rw [temporalIndicator_eq_one_iff, slotMembership_eq_one_iff, slotMembership_eq_one_iff]
    norm_num

/-- Concrete transferable energy cap and exact logistic-sigmoid suitability witnesses. -/
theorem transferCap_and_suitability_witness :
    transferCap 40 30 50 1 = 30 ∧ transferCap 40 50 20 1 = 20 ∧
      suitabilityProb 0 = 1 / 2 ∧ suitabilityProb (Real.log 3) = 3 / 4 ∧
      pairSuitability (Real.log 3) 0 = 5 / 8 ∧
      pairSuitability (Real.log 3) (- Real.log 3) = 1 / 2 ∧
      pairSuitability (Real.log 3) 0 ∈ Set.Ioo 0 1 := by
  have hlog3 : suitabilityProb (Real.log 3) = 3 / 4 := by
    have harg : Real.log (3 : ℝ) = Real.log ((3 / 4 : ℝ) / (1 - 3 / 4)) := by norm_num
    rw [harg]; exact suitabilityProb_logit (q := 3 / 4) (by norm_num) (by norm_num)
  have hneg : suitabilityProb (- Real.log 3) = 1 / 4 := by
    rw [suitabilityProb_neg, hlog3]; norm_num
  refine ⟨by rw [transferCap_def]; norm_num, by rw [transferCap_def]; norm_num,
    by rw [suitabilityProb_zero]; norm_num, hlog3,
    by rw [pairSuitability_eq_mean, hlog3, suitabilityProb_zero]; norm_num,
    by rw [pairSuitability_eq_mean, hlog3, hneg]; norm_num, pairSuitability_mem_Ioo _ _⟩

end Witnesses

end Papers.arxiv_2609_10551
