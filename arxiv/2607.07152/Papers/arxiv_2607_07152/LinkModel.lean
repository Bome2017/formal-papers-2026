module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Xie, Lei Wei, Nikola Bešinović, and
   Meng Wang, "Link-Based Multimodal Traffic Dynamics Model in Continuous-Time Framework",
   arXiv:2607.07152 (v1), https://arxiv.org/abs/2607.07152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   Papers/arxiv_2607_07152/README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Tactic.Positivity

/-!
# Link-Based Multimodal Traffic Propagation and Fundamental Diagrams

Continuous-time dedicated right-of-way (ROW) link transmission model (Section 2.2.1) and link
carriers of Ning Xie, Lei Wei, Nikola Bešinović, and Meng Wang, *Link-Based Multimodal Traffic
Dynamics Model in Continuous-Time Framework* (`arXiv:2607.07152v1`), formalized under standard Lean
axioms.

All public declarations in this module live in `namespace Papers.arxiv_2607_07152`.

## Main declarations

* `TrafficMode`, `TriangularFD`, `TriangularFD.ofTriangular`, `TriangularFD.flux`,
  `TriangularFD.congestedDensity`, `TriangularFD.isGreatest_preimage_flux_congestedDensity`,
  `TriangularFD.congestedSpeed`, `TriangularFD.congestedSpeed_le_freeFlowSpeed_of_ofTriangular`.
* `LinkGeometry`, `LinkCurves`, `LinkCurves.pastInflowSup`, `LinkCurves.pastOutflowSup`,
  `LinkCurves.singleArrival`, `benchmarkRoadFD`, `benchmarkTramFD`, `benchmarkLinkGeometry`.
* `generalSendingFlow`, `generalReceivingFlowLiteral`, `generalReceivingFlow`,
  `generalReceivingFlow_mono`, `generalReceivingFlowLiteral_counterexample`.

## Source correspondence

* Section 2.2.1:
  - Eq. (1): `generalSendingFlow`,
    `generalSendingFlow_nonneg`, `generalSendingFlow_mono`, `generalSendingFlow_steadyFreeFlow`.
  - Eq. (2): `generalReceivingFlowLiteral`,
    `generalReceivingFlow`, `generalReceivingFlow_mono`,
    `generalReceivingFlow_waveTravelTime_of_outflow_zero`.
* Section 4.1: `benchmarkRoadFD`, `benchmarkTramFD`,
  `benchmarkLinkGeometry`.
* Appendix A:
  `TriangularFD.isGreatest_preimage_flux_congestedDensity`, `TriangularFD.congestedSpeed`.

## Formalization Notes

Redundant capacity branch in Eq. (2) (`manuscript.tex` lines 126–131): because `s ≤ w ρ_j`
(strictly `<` for triangular diagrams), `s L / w` dominates `ρ_j L` on `t ≥ L / w`, causing a
downward jump at `t = L / w` on an empty link (`generalReceivingFlowLiteral_counterexample`);
`generalReceivingFlow` drops `s L / w` and is monotone (`generalReceivingFlow_mono`).
-/

@[expose] public section

namespace Papers.arxiv_2607_07152

/-! ### Multimodal carriers and triangular fundamental diagrams -/

/-- Transport modes in a bimodal road-tramway traffic network. -/
inductive TrafficMode where
  /-- Continuum road vehicle traffic. -/
  | road
  /-- Discrete rail-guided tramway traffic. -/
  | tram
  deriving DecidableEq, Repr

/-- Fundamental diagram parameters for homogeneous kinematic-wave propagation on a link, recording
positive free-flow speed, backward congestion wave speed, jam density, and saturation flow bounded
above by `waveSpeed * jamDensity`. -/
@[ext]
structure TriangularFD where
  /-- Free-flow characteristic speed `v > 0`. -/
  freeFlowSpeed : ℝ
  /-- Backward congestion shockwave speed `w > 0`. -/
  waveSpeed : ℝ
  /-- Jam (congested standstill) vehicle density `ρ_j > 0`. -/
  jamDensity : ℝ
  /-- Maximum saturation flow rate `s > 0`. -/
  satFlow : ℝ
  /-- Free-flow speed is strictly positive. -/
  freeFlowSpeed_pos : 0 < freeFlowSpeed
  /-- Backward congestion wave speed is strictly positive. -/
  waveSpeed_pos : 0 < waveSpeed
  /-- Jam density is strictly positive. -/
  jamDensity_pos : 0 < jamDensity
  /-- Saturation flow is strictly positive. -/
  satFlow_pos : 0 < satFlow
  /-- Saturation flow does not exceed the backward-wave intercept `w * ρ_j`. -/
  satFlow_le_wave_mul_jam : satFlow ≤ waveSpeed * jamDensity

namespace TriangularFD

private lemma ofTriangular_satFlow_lt_prod {v_f w ρ_j : ℝ} (hv : 0 < v_f) (hw : 0 < w)
    (hρ : 0 < ρ_j) : v_f * w / (v_f + w) * ρ_j < w * ρ_j := by
  have hfrac : v_f * w / (v_f + w) < w := by
    rw [div_lt_iff₀ (add_pos hv hw)]
    nlinarith
  exact mul_lt_mul_of_pos_right hfrac hρ

/-- Canonical Newell–Daganzo triangular fundamental diagram constructed from free-flow speed
`v_f > 0`, backward wave speed `w > 0`, and jam density `ρ_j > 0`, with saturation flow
`s = (v_f * w / (v_f + w)) * ρ_j`. -/
noncomputable def ofTriangular (v_f w ρ_j : ℝ) (hv : 0 < v_f) (hw : 0 < w)
    (hρ : 0 < ρ_j) : TriangularFD where
  freeFlowSpeed := v_f
  waveSpeed := w
  jamDensity := ρ_j
  satFlow := v_f * w / (v_f + w) * ρ_j
  freeFlowSpeed_pos := hv
  waveSpeed_pos := hw
  jamDensity_pos := hρ
  satFlow_pos := by positivity
  satFlow_le_wave_mul_jam := by
    have hfrac : v_f * w / (v_f + w) ≤ w := (div_le_iff₀ (add_pos hv hw)).2 (by nlinarith)
    exact mul_le_mul_of_nonneg_right hfrac hρ.le

/-- Unfolding projections for `TriangularFD.ofTriangular`. -/
theorem ofTriangular_def (v_f w ρ_j : ℝ) (hv : 0 < v_f) (hw : 0 < w) (hρ : 0 < ρ_j) :
    (ofTriangular v_f w ρ_j hv hw hρ).freeFlowSpeed = v_f ∧
      (ofTriangular v_f w ρ_j hv hw hρ).waveSpeed = w ∧
      (ofTriangular v_f w ρ_j hv hw hρ).jamDensity = ρ_j ∧
      (ofTriangular v_f w ρ_j hv hw hρ).satFlow = v_f * w / (v_f + w) * ρ_j :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Free-flow speed projection for `TriangularFD.ofTriangular`. -/
@[simp, grind =] theorem ofTriangular_freeFlowSpeed (v_f w ρ_j : ℝ) (hv : 0 < v_f) (hw : 0 < w)
    (hρ : 0 < ρ_j) : (ofTriangular v_f w ρ_j hv hw hρ).freeFlowSpeed = v_f := rfl

/-- Backward wave speed projection for `TriangularFD.ofTriangular`. -/
@[simp, grind =] theorem ofTriangular_waveSpeed (v_f w ρ_j : ℝ) (hv : 0 < v_f) (hw : 0 < w)
    (hρ : 0 < ρ_j) : (ofTriangular v_f w ρ_j hv hw hρ).waveSpeed = w := rfl

/-- Jam density projection for `TriangularFD.ofTriangular`. -/
@[simp, grind =] theorem ofTriangular_jamDensity (v_f w ρ_j : ℝ) (hv : 0 < v_f) (hw : 0 < w)
    (hρ : 0 < ρ_j) : (ofTriangular v_f w ρ_j hv hw hρ).jamDensity = ρ_j := rfl

/-- Saturation flow projection for `TriangularFD.ofTriangular`. -/
@[simp, grind =] theorem ofTriangular_satFlow (v_f w ρ_j : ℝ) (hv : 0 < v_f) (hw : 0 < w)
    (hρ : 0 < ρ_j) : (ofTriangular v_f w ρ_j hv hw hρ).satFlow = v_f * w / (v_f + w) * ρ_j := rfl

/-- Strict inequality `s < w * ρ_j` for the saturation flow of `TriangularFD.ofTriangular`. -/
theorem ofTriangular_satFlow_lt_wave_mul_jam (v_f w ρ_j : ℝ) (hv : 0 < v_f) (hw : 0 < w)
    (hρ : 0 < ρ_j) :
    (ofTriangular v_f w ρ_j hv hw hρ).satFlow <
      (ofTriangular v_f w ρ_j hv hw hρ).waveSpeed *
        (ofTriangular v_f w ρ_j hv hw hρ).jamDensity :=
  ofTriangular_satFlow_lt_prod hv hw hρ

/-- Trapezoidal-triangular fundamental diagram flow-density relation
`Q(ρ) = min (v * ρ) (min s (w * (ρ_j - ρ)))`. -/
noncomputable def flux (F : TriangularFD) (ρ : ℝ) : ℝ :=
  min (F.freeFlowSpeed * ρ) (min F.satFlow (F.waveSpeed * (F.jamDensity - ρ)))

/-- Unfolding equation for `TriangularFD.flux`. -/
theorem flux_def (F : TriangularFD) (ρ : ℝ) :
    F.flux ρ = min (F.freeFlowSpeed * ρ) (min F.satFlow (F.waveSpeed * (F.jamDensity - ρ))) :=
  rfl

/-- Flow vanishes at zero density. -/
@[simp, grind =]
theorem flux_zero (F : TriangularFD) : F.flux 0 = 0 := by
  rw [flux_def, mul_zero, sub_zero]
  exact min_eq_left (le_min F.satFlow_pos.le (mul_nonneg F.waveSpeed_pos.le F.jamDensity_pos.le))

/-- Flow vanishes at jam density. -/
@[simp, grind =]
theorem flux_jamDensity (F : TriangularFD) : F.flux F.jamDensity = 0 := by
  rw [flux_def, sub_self, mul_zero, min_eq_right F.satFlow_pos.le]
  exact min_eq_right (mul_nonneg F.freeFlowSpeed_pos.le F.jamDensity_pos.le)

/-- For `TriangularFD.ofTriangular`, `flux ρ` coincides with `min (v_f * ρ) (w * (ρ_j - ρ))`. -/
theorem ofTriangular_flux_eq (v_f w ρ_j : ℝ) (hv : 0 < v_f) (hw : 0 < w) (hρ : 0 < ρ_j)
    (ρ : ℝ) :
    (ofTriangular v_f w ρ_j hv hw hρ).flux ρ = min (v_f * ρ) (w * (ρ_j - ρ)) := by
  rw [flux_def, ofTriangular_freeFlowSpeed, ofTriangular_waveSpeed, ofTriangular_jamDensity,
    ofTriangular_satFlow, ← min_assoc, min_right_comm]
  have hapex : min (v_f * ρ) (w * (ρ_j - ρ)) ≤ v_f * w / (v_f + w) * ρ_j := by
    have hle1 : min (v_f * ρ) (w * (ρ_j - ρ)) ≤ v_f * ρ := min_le_left _ _
    have hle2 : min (v_f * ρ) (w * (ρ_j - ρ)) ≤ w * (ρ_j - ρ) := min_le_right _ _
    have hmul : min (v_f * ρ) (w * (ρ_j - ρ)) * (v_f + w) ≤ v_f * w * ρ_j := by nlinarith
    have hdiv := (le_div_iff₀ (add_pos hv hw)).2 hmul
    linarith [show v_f * w * ρ_j / (v_f + w) = v_f * w / (v_f + w) * ρ_j by ring]
  exact min_eq_left hapex

/-- Congested-branch density `ρ_j - q / w` associated with flow rate `q`. -/
noncomputable def congestedDensity (F : TriangularFD) (q : ℝ) : ℝ :=
  F.jamDensity - q / F.waveSpeed

/-- Unfolding equation for `TriangularFD.congestedDensity`. -/
theorem congestedDensity_def (F : TriangularFD) (q : ℝ) :
    F.congestedDensity q = F.jamDensity - q / F.waveSpeed := rfl

/-- At zero flow rate, congested-branch density equals jam density. -/
@[simp, grind =]
theorem congestedDensity_zero (F : TriangularFD) : F.congestedDensity 0 = F.jamDensity := by
  simp [congestedDensity_def]

/-- Whenever `q < w * ρ_j`, the congested-branch density `ρ_j - q / w` is strictly positive. -/
theorem congestedDensity_pos_of_lt (F : TriangularFD) {q : ℝ}
    (hq : q < F.waveSpeed * F.jamDensity) : 0 < F.congestedDensity q := by
  rw [congestedDensity_def, sub_pos, div_lt_iff₀ F.waveSpeed_pos]
  linarith

/-- On a pure triangular fundamental diagram, for every feasible flow `0 ≤ q ≤ s`, the congested
density `ρ_j - q / w` is the greatest element of `{ρ ∈ [0, ρ_j] | Q(ρ) = q}`. -/
theorem isGreatest_preimage_flux_congestedDensity {v_f w ρ_j q : ℝ} (hv : 0 < v_f)
    (hw : 0 < w) (hρ : 0 < ρ_j) (hq0 : 0 ≤ q)
    (hqs : q ≤ (ofTriangular v_f w ρ_j hv hw hρ).satFlow) :
    IsGreatest
      {ρ ∈ Set.Icc 0 ρ_j | (ofTriangular v_f w ρ_j hv hw hρ).flux ρ = q}
      ((ofTriangular v_f w ρ_j hv hw hρ).congestedDensity q) := by
  set F := ofTriangular v_f w ρ_j hv hw hρ
  have hsum : 0 < v_f + w := add_pos hv hw
  have hq_lt : q < w * ρ_j := hqs.trans_lt (ofTriangular_satFlow_lt_prod hv hw hρ)
  have hcd_pos : 0 < F.congestedDensity q := F.congestedDensity_pos_of_lt hq_lt
  have hcd_le : F.congestedDensity q ≤ ρ_j := by
    rw [congestedDensity_def, ofTriangular_jamDensity, ofTriangular_waveSpeed]
    linarith [div_nonneg hq0 hw.le]
  refine ⟨⟨⟨hcd_pos.le, hcd_le⟩, ?_⟩, ?_⟩
  · rw [ofTriangular_flux_eq, congestedDensity_def, ofTriangular_jamDensity,
      ofTriangular_waveSpeed]
    have hw_eq : w * (ρ_j - (ρ_j - q / w)) = q := by field_simp [hw.ne']; ring
    rw [hw_eq, min_eq_right_iff]
    rw [ofTriangular_satFlow] at hqs
    have h1 : q * (v_f + w) ≤ v_f * w * ρ_j := by
      have h2 := mul_le_mul_of_nonneg_right hqs hsum.le
      have h3 : v_f * w / (v_f + w) * ρ_j * (v_f + w) = v_f * w * ρ_j := by field_simp [hsum.ne']
      linarith
    have h4 : (q + v_f * (q / w)) * w ≤ v_f * ρ_j * w := by
      have h5 : (q + v_f * (q / w)) * w = q * (v_f + w) := by field_simp [hw.ne']; ring
      linarith
    linarith [le_of_mul_le_mul_right h4 hw]
  · rintro ρ ⟨-, hflux⟩
    rw [ofTriangular_flux_eq] at hflux
    have hle : q ≤ w * (ρ_j - ρ) := hflux ▸ min_le_right _ _
    rw [congestedDensity_def, ofTriangular_jamDensity, ofTriangular_waveSpeed]
    have hdiv : q / w ≤ ρ_j - ρ := (div_le_iff₀ hw).2 (by linarith)
    linarith

/-- Congested traffic speed `q / (ρ_j - q / w)` corresponding to flow rate `q` on the congested
branch of the fundamental diagram. -/
noncomputable def congestedSpeed (F : TriangularFD) (q : ℝ) : ℝ :=
  q / F.congestedDensity q

/-- Unfolding equation for `TriangularFD.congestedSpeed`. -/
theorem congestedSpeed_def (F : TriangularFD) (q : ℝ) :
    F.congestedSpeed q = q / F.congestedDensity q := rfl

/-- At zero flow rate, congested-branch speed vanishes. -/
@[simp, grind =]
theorem congestedSpeed_zero (F : TriangularFD) : F.congestedSpeed 0 = 0 := by
  simp [congestedSpeed_def]

/-- For `0 ≤ q < w * ρ_j`, the congested-branch traffic speed is nonnegative. -/
theorem congestedSpeed_nonneg (F : TriangularFD) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q < F.waveSpeed * F.jamDensity) : 0 ≤ F.congestedSpeed q :=
  div_nonneg hq0 (F.congestedDensity_pos_of_lt hq).le

/-- On a pure triangular fundamental diagram, for every flow `q ≤ s`, the congested speed does not
exceed the free-flow speed `v_f`. -/
theorem congestedSpeed_le_freeFlowSpeed_of_ofTriangular {v_f w ρ_j q : ℝ} (hv : 0 < v_f)
    (hw : 0 < w) (hρ : 0 < ρ_j)
    (hqs : q ≤ (ofTriangular v_f w ρ_j hv hw hρ).satFlow) :
    (ofTriangular v_f w ρ_j hv hw hρ).congestedSpeed q ≤ v_f := by
  set F := ofTriangular v_f w ρ_j hv hw hρ
  have hsum : 0 < v_f + w := add_pos hv hw
  have hq_lt : q < w * ρ_j := hqs.trans_lt (ofTriangular_satFlow_lt_prod hv hw hρ)
  have hcd_pos : 0 < F.congestedDensity q := F.congestedDensity_pos_of_lt hq_lt
  rw [congestedSpeed_def, div_le_iff₀ hcd_pos, congestedDensity_def,
    ofTriangular_jamDensity, ofTriangular_waveSpeed]
  rw [ofTriangular_satFlow] at hqs
  have h1 : q * (v_f + w) ≤ v_f * w * ρ_j := by
    have h2 := mul_le_mul_of_nonneg_right hqs hsum.le
    have h3 : v_f * w / (v_f + w) * ρ_j * (v_f + w) = v_f * w * ρ_j := by field_simp [hsum.ne']
    linarith
  have h4 : (q + v_f * (q / w)) * w ≤ v_f * ρ_j * w := by
    have h5 : (q + v_f * (q / w)) * w = q * (v_f + w) := by field_simp [hw.ne']; ring
    linarith
  linarith [le_of_mul_le_mul_right h4 hw]

/-- On a pure triangular fundamental diagram, whenever `q < s`, the congested speed is strictly
below the free-flow speed `v_f`. -/
theorem congestedSpeed_lt_freeFlowSpeed_of_ofTriangular {v_f w ρ_j q : ℝ} (hv : 0 < v_f)
    (hw : 0 < w) (hρ : 0 < ρ_j) (hqs : q < (ofTriangular v_f w ρ_j hv hw hρ).satFlow) :
    (ofTriangular v_f w ρ_j hv hw hρ).congestedSpeed q < v_f := by
  set F := ofTriangular v_f w ρ_j hv hw hρ
  have hsum : 0 < v_f + w := add_pos hv hw
  have hq_lt : q < w * ρ_j := hqs.trans (ofTriangular_satFlow_lt_prod hv hw hρ)
  have hcd_pos : 0 < F.congestedDensity q := F.congestedDensity_pos_of_lt hq_lt
  rw [congestedSpeed_def, div_lt_iff₀ hcd_pos, congestedDensity_def,
    ofTriangular_jamDensity, ofTriangular_waveSpeed]
  rw [ofTriangular_satFlow] at hqs
  have h1 : q * (v_f + w) < v_f * w * ρ_j := by
    have h2 := mul_lt_mul_of_pos_right hqs hsum
    have h3 : v_f * w / (v_f + w) * ρ_j * (v_f + w) = v_f * w * ρ_j := by field_simp [hsum.ne']
    linarith
  have h4 : (q + v_f * (q / w)) * w < v_f * ρ_j * w := by
    have h5 : (q + v_f * (q / w)) * w = q * (v_f + w) := by field_simp [hw.ne']; ring
    linarith
  have hlt : q + v_f * (q / w) < v_f * ρ_j := by
    by_contra hge
    push Not at hge
    linarith [mul_le_mul_of_nonneg_right hge hw.le]
  linarith

end TriangularFD

/-- Homogeneous multimodal link geometry consisting of a strictly positive link length `L` and a
mode-indexed family of fundamental diagrams. -/
@[ext]
structure LinkGeometry where
  /-- Homogeneous spatial length `L > 0` of the link. -/
  length : ℝ
  /-- Link length is strictly positive. -/
  length_pos : 0 < length
  /-- Fundamental diagram parameters for each transport mode on the link. -/
  fd : TrafficMode → TriangularFD

namespace LinkGeometry

/-- Free-flow link traversal time `L / v^{[m]}` is strictly positive. -/
theorem freeFlowTravelTime_pos (G : LinkGeometry) (m : TrafficMode) :
    0 < G.length / (G.fd m).freeFlowSpeed :=
  div_pos G.length_pos (G.fd m).freeFlowSpeed_pos

/-- Backward congestion wave link traversal time `L / w^{[m]}` is strictly positive. -/
theorem waveTravelTime_pos (G : LinkGeometry) (m : TrafficMode) :
    0 < G.length / (G.fd m).waveSpeed :=
  div_pos G.length_pos (G.fd m).waveSpeed_pos

end LinkGeometry

/-- Single-lane road traffic fundamental diagram from the benchmark parameter set (`v_f = 14` m/s,
`w = 28 / 5` m/s, `ρ_j = 1 / 8` veh/m, `s = 1 / 2` veh/s). -/
noncomputable def benchmarkRoadFD : TriangularFD :=
  TriangularFD.ofTriangular 14 (28 / 5) (1 / 8) (by norm_num) (by norm_num) (by norm_num)

/-- Unfolding equation for `benchmarkRoadFD`. -/
theorem benchmarkRoadFD_def :
    benchmarkRoadFD =
      TriangularFD.ofTriangular 14 (28 / 5) (1 / 8) (by norm_num) (by norm_num) (by norm_num) :=
  rfl

/-- Free-flow speed of `benchmarkRoadFD`. -/
@[simp, grind =] theorem benchmarkRoadFD_freeFlowSpeed : benchmarkRoadFD.freeFlowSpeed = 14 := rfl

/-- Backward congestion wave speed of `benchmarkRoadFD`. -/
@[simp, grind =] theorem benchmarkRoadFD_waveSpeed : benchmarkRoadFD.waveSpeed = 28 / 5 := rfl

/-- Jam density of `benchmarkRoadFD`. -/
@[simp, grind =] theorem benchmarkRoadFD_jamDensity : benchmarkRoadFD.jamDensity = 1 / 8 := rfl

/-- Saturation flow of `benchmarkRoadFD`. -/
@[simp, grind =]
theorem benchmarkRoadFD_satFlow : benchmarkRoadFD.satFlow = 1 / 2 := by
  rw [benchmarkRoadFD_def, TriangularFD.ofTriangular_satFlow]; norm_num

/-- Tramway fundamental diagram from the benchmark parameter set (`v_f = 8` m/s, effective
occupancy `30` m/veh giving `ρ_j = 1 / 30` veh/m, minimum headway `10` s giving `s = 1 / 10` veh/s,
and backward wave speed `w = 15 / 2` m/s). -/
noncomputable def benchmarkTramFD : TriangularFD :=
  ⟨8, 15 / 2, 1 / 30, 1 / 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Unfolding equation for `benchmarkTramFD`. -/
theorem benchmarkTramFD_def :
    benchmarkTramFD =
      ⟨8, 15 / 2, 1 / 30, 1 / 10, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num⟩ := rfl

/-- Free-flow speed of `benchmarkTramFD`. -/
@[simp, grind =] theorem benchmarkTramFD_freeFlowSpeed : benchmarkTramFD.freeFlowSpeed = 8 := rfl

/-- Backward congestion wave speed of `benchmarkTramFD`. -/
@[simp, grind =] theorem benchmarkTramFD_waveSpeed : benchmarkTramFD.waveSpeed = 15 / 2 := rfl

/-- Jam density of `benchmarkTramFD`. -/
@[simp, grind =] theorem benchmarkTramFD_jamDensity : benchmarkTramFD.jamDensity = 1 / 30 := rfl

/-- Saturation flow of `benchmarkTramFD`. -/
@[simp, grind =] theorem benchmarkTramFD_satFlow : benchmarkTramFD.satFlow = 1 / 10 := rfl

/-- Benchmark `320` m multimodal link geometry built from `benchmarkRoadFD` and
`benchmarkTramFD`. -/
noncomputable def benchmarkLinkGeometry : LinkGeometry where
  length := 320
  length_pos := by norm_num
  fd m := match m with | .road => benchmarkRoadFD | .tram => benchmarkTramFD

/-- Unfolding equation for `benchmarkLinkGeometry`. -/
theorem benchmarkLinkGeometry_def :
    benchmarkLinkGeometry =
      ⟨320, by norm_num, fun m ↦
        match m with | .road => benchmarkRoadFD | .tram => benchmarkTramFD⟩ := rfl

/-- Spatial length of `benchmarkLinkGeometry`. -/
@[simp, grind =] theorem benchmarkLinkGeometry_length : benchmarkLinkGeometry.length = 320 := rfl

/-- Road fundamental diagram of `benchmarkLinkGeometry`. -/
@[simp, grind =] theorem benchmarkLinkGeometry_fd_road :
    benchmarkLinkGeometry.fd .road = benchmarkRoadFD := rfl

/-- Tram fundamental diagram of `benchmarkLinkGeometry`. -/
@[simp, grind =] theorem benchmarkLinkGeometry_fd_tram :
    benchmarkLinkGeometry.fd .tram = benchmarkTramFD := rfl

/-- Cumulative upstream inflow curve `N(0, ·)` and downstream outflow curve `N(L, ·)` of a single
traffic mode on a link, satisfying nonnegativity on `[0, ∞)`, monotonicity in time, and vehicle
conservation `N(L, t) ≤ N(0, t)`. -/
@[ext]
structure LinkCurves where
  /-- Cumulative vehicle count `N(0, t)` entering the upstream end `x = 0` by time `t`. -/
  inflow : ℝ → ℝ
  /-- Cumulative vehicle count `N(L, t)` leaving the downstream end `x = L` by time `t`. -/
  outflow : ℝ → ℝ
  /-- Cumulative inflow is nonnegative at nonnegative times. -/
  inflow_nonneg_of_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ inflow t
  /-- Cumulative outflow is nonnegative at nonnegative times. -/
  outflow_nonneg_of_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ outflow t
  /-- Cumulative inflow is nondecreasing in time. -/
  inflow_mono : Monotone inflow
  /-- Cumulative outflow is nondecreasing in time. -/
  outflow_mono : Monotone outflow
  /-- Cumulative outflow never exceeds cumulative inflow (`N(L, t) ≤ N(0, t)`). -/
  outflow_le_inflow : ∀ t : ℝ, outflow t ≤ inflow t

namespace LinkCurves

/-- Empty link boundary curves with identically zero cumulative inflow and outflow. -/
def empty : LinkCurves where
  inflow _ := 0
  outflow _ := 0
  inflow_nonneg_of_nonneg _ _ := le_rfl
  outflow_nonneg_of_nonneg _ _ := le_rfl
  inflow_mono := monotone_const
  outflow_mono := monotone_const
  outflow_le_inflow _ := le_rfl

/-- Unfolding equation for `LinkCurves.empty`. -/
theorem empty_def :
    empty = ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      monotone_const, monotone_const, fun _ ↦ le_rfl⟩ := rfl

/-- Cumulative inflow of an empty link vanishes at every time. -/
@[simp, grind =] theorem empty_inflow (t : ℝ) : empty.inflow t = 0 := rfl

/-- Cumulative outflow of an empty link vanishes at every time. -/
@[simp, grind =] theorem empty_outflow (t : ℝ) : empty.outflow t = 0 := rfl

/-- Steady free-flow cumulative curves with constant arrival rate `q ≥ 0` starting at `t = 0` and
nonnegative link travel lag `τ₀ ≥ 0`. -/
noncomputable def steadyFreeFlow (q τ₀ : ℝ) (hq : 0 ≤ q) (hτ : 0 ≤ τ₀) : LinkCurves where
  inflow t := max 0 (q * t)
  outflow t := max 0 (q * (t - τ₀))
  inflow_nonneg_of_nonneg _ _ := le_max_left _ _
  outflow_nonneg_of_nonneg _ _ := le_max_left _ _
  inflow_mono _ _ hab := max_le_max_left 0 (mul_le_mul_of_nonneg_left hab hq)
  outflow_mono _ _ hab :=
    max_le_max_left 0 (mul_le_mul_of_nonneg_left (sub_le_sub_right hab τ₀) hq)
  outflow_le_inflow _ := max_le_max_left 0 (mul_le_mul_of_nonneg_left (by linarith) hq)

/-- Unfolding projections for `LinkCurves.steadyFreeFlow`. -/
theorem steadyFreeFlow_def (q τ₀ : ℝ) (hq : 0 ≤ q) (hτ : 0 ≤ τ₀) :
    (steadyFreeFlow q τ₀ hq hτ).inflow = (fun t ↦ max 0 (q * t)) ∧
      (steadyFreeFlow q τ₀ hq hτ).outflow = (fun t ↦ max 0 (q * (t - τ₀))) := ⟨rfl, rfl⟩

/-- Upstream cumulative inflow of `LinkCurves.steadyFreeFlow`. -/
@[simp, grind =]
theorem steadyFreeFlow_inflow (q τ₀ : ℝ) (hq : 0 ≤ q) (hτ : 0 ≤ τ₀) (t : ℝ) :
    (steadyFreeFlow q τ₀ hq hτ).inflow t = max 0 (q * t) := rfl

/-- Downstream cumulative outflow of `LinkCurves.steadyFreeFlow`. -/
@[simp, grind =]
theorem steadyFreeFlow_outflow (q τ₀ : ℝ) (hq : 0 ≤ q) (hτ : 0 ≤ τ₀) (t : ℝ) :
    (steadyFreeFlow q τ₀ hq hτ).outflow t = max 0 (q * (t - τ₀)) := rfl

/-- The image of `(-∞, t)` under a monotone cumulative inflow curve is bounded above by
`C.inflow t`. -/
theorem bddAbove_inflow_image_Iio (C : LinkCurves) (t : ℝ) :
    BddAbove (C.inflow '' Set.Iio t) :=
  ⟨C.inflow t, by rintro _ ⟨t', ht', rfl⟩; exact C.inflow_mono ht'.le⟩

/-- Strict-past cumulative inflow supremum `sup_{t' < t} N(0, t')` representing the left limit of
cumulative entries prior to time `t`. -/
noncomputable def pastInflowSup (C : LinkCurves) (t : ℝ) : ℝ :=
  sSup (C.inflow '' Set.Iio t)

/-- Unfolding equation for `LinkCurves.pastInflowSup`. -/
theorem pastInflowSup_def (C : LinkCurves) (t : ℝ) :
    C.pastInflowSup t = sSup (C.inflow '' Set.Iio t) := rfl

/-- The strict-past cumulative inflow supremum at `t` never exceeds `C.inflow t`. -/
theorem pastInflowSup_le_inflow (C : LinkCurves) (t : ℝ) :
    C.pastInflowSup t ≤ C.inflow t := by
  rw [pastInflowSup_def]
  have hne : (C.inflow '' Set.Iio t).Nonempty :=
    ⟨C.inflow (t - 1), t - 1, Set.mem_Iio.2 (by linarith), rfl⟩
  exact csSup_le hne (by rintro _ ⟨t', ht', rfl⟩; exact C.inflow_mono ht'.le)

/-- Any cumulative inflow value strictly before `t` is bounded above by `C.pastInflowSup t`. -/
theorem inflow_le_pastInflowSup (C : LinkCurves) {t' t : ℝ} (ht : t' < t) :
    C.inflow t' ≤ C.pastInflowSup t :=
  le_csSup (C.bddAbove_inflow_image_Iio t) ⟨t', ht, rfl⟩

/-- The strict-past cumulative inflow supremum is monotone in `t`. -/
theorem pastInflowSup_mono (C : LinkCurves) : Monotone C.pastInflowSup := by
  intro t₁ t₂ hle
  rw [pastInflowSup_def, pastInflowSup_def]
  have hne : (C.inflow '' Set.Iio t₁).Nonempty :=
    ⟨C.inflow (t₁ - 1), t₁ - 1, Set.mem_Iio.2 (by linarith), rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨t', ht', rfl⟩
  exact le_csSup (C.bddAbove_inflow_image_Iio t₂) ⟨t', ht'.trans_le hle, rfl⟩

/-- For `t > 0`, the strict-past cumulative inflow supremum is nonnegative. -/
theorem pastInflowSup_nonneg_of_pos (C : LinkCurves) {t : ℝ} (ht : 0 < t) :
    0 ≤ C.pastInflowSup t :=
  (C.inflow_nonneg_of_nonneg 0 le_rfl).trans (C.inflow_le_pastInflowSup ht)

/-- On an empty link, the strict-past cumulative inflow supremum vanishes at every time. -/
@[simp, grind =]
theorem empty_pastInflowSup (t : ℝ) : empty.pastInflowSup t = 0 := by
  apply le_antisymm (empty.pastInflowSup_le_inflow t)
  have hmem : (t - 1 : ℝ) < t := by linarith
  simpa using empty.inflow_le_pastInflowSup hmem

/-- The image of `(-∞, t)` under a monotone cumulative outflow curve is bounded above by
`C.outflow t`. -/
theorem bddAbove_outflow_image_Iio (C : LinkCurves) (t : ℝ) :
    BddAbove (C.outflow '' Set.Iio t) :=
  ⟨C.outflow t, by rintro _ ⟨t', ht', rfl⟩; exact C.outflow_mono ht'.le⟩

/-- Strict-past cumulative outflow supremum `sup_{t' < t} N(L, t')` representing the left limit of
cumulative departures from the link downstream boundary prior to time `t`. -/
noncomputable def pastOutflowSup (C : LinkCurves) (t : ℝ) : ℝ :=
  sSup (C.outflow '' Set.Iio t)

/-- Unfolding equation for `LinkCurves.pastOutflowSup`. -/
theorem pastOutflowSup_def (C : LinkCurves) (t : ℝ) :
    C.pastOutflowSup t = sSup (C.outflow '' Set.Iio t) := rfl

/-- The strict-past cumulative outflow supremum at `t` never exceeds `C.outflow t`. -/
theorem pastOutflowSup_le_outflow (C : LinkCurves) (t : ℝ) :
    C.pastOutflowSup t ≤ C.outflow t := by
  rw [pastOutflowSup_def]
  have hne : (C.outflow '' Set.Iio t).Nonempty :=
    ⟨C.outflow (t - 1), t - 1, Set.mem_Iio.2 (by linarith), rfl⟩
  exact csSup_le hne (by rintro _ ⟨t', ht', rfl⟩; exact C.outflow_mono ht'.le)

/-- Any cumulative outflow value strictly before `t` is bounded above by `C.pastOutflowSup t`. -/
theorem outflow_le_pastOutflowSup (C : LinkCurves) {t' t : ℝ} (ht : t' < t) :
    C.outflow t' ≤ C.pastOutflowSup t :=
  le_csSup (C.bddAbove_outflow_image_Iio t) ⟨t', ht, rfl⟩

/-- By link vehicle conservation `N(L, t') ≤ N(0, t')`, `C.pastOutflowSup t` never exceeds
`C.pastInflowSup t`. -/
theorem pastOutflowSup_le_pastInflowSup (C : LinkCurves) (t : ℝ) :
    C.pastOutflowSup t ≤ C.pastInflowSup t := by
  rw [pastOutflowSup_def]
  have hne : (C.outflow '' Set.Iio t).Nonempty :=
    ⟨C.outflow (t - 1), t - 1, Set.mem_Iio.2 (by linarith), rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨t', ht', rfl⟩
  exact (C.outflow_le_inflow t').trans (C.inflow_le_pastInflowSup ht')

/-- The strict-past cumulative outflow supremum is monotone in `t`. -/
theorem pastOutflowSup_mono (C : LinkCurves) : Monotone C.pastOutflowSup := by
  intro t₁ t₂ hle
  rw [pastOutflowSup_def, pastOutflowSup_def]
  have hne : (C.outflow '' Set.Iio t₁).Nonempty :=
    ⟨C.outflow (t₁ - 1), t₁ - 1, Set.mem_Iio.2 (by linarith), rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨t', ht', rfl⟩
  exact le_csSup (C.bddAbove_outflow_image_Iio t₂) ⟨t', ht'.trans_le hle, rfl⟩

/-- For `t > 0`, the strict-past cumulative outflow supremum is nonnegative. -/
theorem pastOutflowSup_nonneg_of_pos (C : LinkCurves) {t : ℝ} (ht : 0 < t) :
    0 ≤ C.pastOutflowSup t :=
  (C.outflow_nonneg_of_nonneg 0 le_rfl).trans (C.outflow_le_pastOutflowSup ht)

/-- On an empty link, the strict-past cumulative outflow supremum vanishes at every time. -/
@[simp, grind =]
theorem empty_pastOutflowSup (t : ℝ) : empty.pastOutflowSup t = 0 := by
  apply le_antisymm (empty.pastOutflowSup_le_outflow t)
  have hmem : (t - 1 : ℝ) < t := by linarith
  simpa using empty.outflow_le_pastOutflowSup hmem

/-- Discrete single-vehicle arrival curve with cumulative upstream entry `0` before `t₁` and `1`
from `t₁` onward, and zero downstream departures. -/
noncomputable def singleArrival (t₁ : ℝ) : LinkCurves where
  inflow t := if t < t₁ then 0 else 1
  outflow _ := 0
  inflow_nonneg_of_nonneg _ _ := by split_ifs <;> norm_num
  outflow_nonneg_of_nonneg _ _ := le_rfl
  inflow_mono a b hab := by
    dsimp only
    split_ifs with ha hb hb
    · exact le_rfl
    · norm_num
    · linarith
    · exact le_rfl
  outflow_mono := monotone_const
  outflow_le_inflow _ := by split_ifs <;> norm_num

/-- Unfolding projections for `LinkCurves.singleArrival`. -/
theorem singleArrival_def (t₁ : ℝ) :
    (singleArrival t₁).inflow = (fun t ↦ if t < t₁ then 0 else 1) ∧
      (singleArrival t₁).outflow = (fun _ ↦ 0) := ⟨rfl, rfl⟩

/-- Upstream cumulative inflow of `LinkCurves.singleArrival`. -/
@[simp, grind =]
theorem singleArrival_inflow (t₁ t : ℝ) :
    (singleArrival t₁).inflow t = if t < t₁ then 0 else 1 := rfl

/-- Downstream cumulative outflow of `LinkCurves.singleArrival`. -/
@[simp, grind =]
theorem singleArrival_outflow (t₁ t : ℝ) :
    (singleArrival t₁).outflow t = 0 := rfl

/-- For `t ≤ t₁`, the strict-past cumulative inflow supremum of `singleArrival t₁` is `0`. -/
@[simp, grind =]
theorem singleArrival_pastInflowSup_of_le {t t₁ : ℝ} (hle : t ≤ t₁) :
    (singleArrival t₁).pastInflowSup t = 0 := by
  rw [pastInflowSup_def]
  have hne : ((singleArrival t₁).inflow '' Set.Iio t).Nonempty :=
    ⟨(singleArrival t₁).inflow (t - 1), t - 1, Set.mem_Iio.2 (by linarith), rfl⟩
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [singleArrival_inflow, ite_eq_left (hs.trans_le hle)]
  · have hm : (t - 1 : ℝ) < t := by linarith
    have h0 : (0 : ℝ) = (singleArrival t₁).inflow (t - 1) := by
      rw [singleArrival_inflow, ite_eq_left (hm.trans_le hle)]
    rw [h0]
    exact le_csSup ((singleArrival t₁).bddAbove_inflow_image_Iio t) ⟨t - 1, hm, rfl⟩

/-- For `t₁ < t`, the strict-past cumulative inflow supremum of `singleArrival t₁` is `1`. -/
@[simp, grind =]
theorem singleArrival_pastInflowSup_of_lt {t₁ t : ℝ} (hlt : t₁ < t) :
    (singleArrival t₁).pastInflowSup t = 1 := by
  apply le_antisymm
  · have hval : (singleArrival t₁).inflow t = 1 := by
      rw [singleArrival_inflow, ite_eq_right (not_lt.2 hlt.le)]
    linarith [(singleArrival t₁).pastInflowSup_le_inflow t]
  · have hmid : (t₁ + t) / 2 < t := by linarith
    have hval : (singleArrival t₁).inflow ((t₁ + t) / 2) = 1 := by
      rw [singleArrival_inflow, ite_eq_right (by linarith)]
    linarith [(singleArrival t₁).inflow_le_pastInflowSup hmid]

end LinkCurves

/-! ### Dedicated right-of-way link sending and receiving flows -/

/-- Dedicated right-of-way cumulative sending flow at downstream boundary `x = L` and time `t`:
`0` before one free-flow traversal time `L / v`, and
`min (N(0, t - L / v)) (N(L, t - L / v) + s * (L / v))` thereafter. -/
noncomputable def generalSendingFlow (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves)
    (t : ℝ) : ℝ :=
  let F := G.fd m
  let τ := t - G.length / F.freeFlowSpeed
  if τ < 0 then 0 else min (C.inflow τ) (C.outflow τ + F.satFlow * (G.length / F.freeFlowSpeed))

/-- Unfolding equation for `generalSendingFlow`. -/
theorem generalSendingFlow_def (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves) (t : ℝ) :
    generalSendingFlow G m C t =
      if t - G.length / (G.fd m).freeFlowSpeed < 0 then 0
      else
        min (C.inflow (t - G.length / (G.fd m).freeFlowSpeed))
          (C.outflow (t - G.length / (G.fd m).freeFlowSpeed) +
            (G.fd m).satFlow * (G.length / (G.fd m).freeFlowSpeed)) := rfl

/-- Before one free-flow link traversal time `L / v`, `generalSendingFlow` vanishes. -/
@[simp, grind =]
theorem generalSendingFlow_of_lt (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves) {t : ℝ}
    (ht : t < G.length / (G.fd m).freeFlowSpeed) :
    generalSendingFlow G m C t = 0 := by
  rw [generalSendingFlow_def]
  split_ifs with h
  · rfl
  · linarith

/-- From one free-flow link traversal time `L / v` onward, `generalSendingFlow` equals the minimum
of shifted upstream inflow and shifted downstream outflow plus saturation capacity. -/
@[simp, grind =]
theorem generalSendingFlow_of_le (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves) {t : ℝ}
    (ht : G.length / (G.fd m).freeFlowSpeed ≤ t) :
    generalSendingFlow G m C t =
      min (C.inflow (t - G.length / (G.fd m).freeFlowSpeed))
        (C.outflow (t - G.length / (G.fd m).freeFlowSpeed) +
          (G.fd m).satFlow * (G.length / (G.fd m).freeFlowSpeed)) := by
  rw [generalSendingFlow_def]
  split_ifs with h
  · linarith
  · rfl

/-- On an empty link, `generalSendingFlow` vanishes at all times. -/
@[simp, grind =]
theorem generalSendingFlow_empty (G : LinkGeometry) (m : TrafficMode) (t : ℝ) :
    generalSendingFlow G m LinkCurves.empty t = 0 := by
  rw [generalSendingFlow_def]
  split_ifs
  · rfl
  · simp only [LinkCurves.empty_inflow, LinkCurves.empty_outflow, zero_add]
    exact min_eq_left (mul_pos (G.fd m).satFlow_pos (G.freeFlowTravelTime_pos m)).le

/-- Cumulative sending flow on a dedicated right-of-way link is nonnegative at all times. -/
theorem generalSendingFlow_nonneg (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves) (t : ℝ) :
    0 ≤ generalSendingFlow G m C t := by
  rw [generalSendingFlow_def]
  split_ifs with h
  · exact le_rfl
  · have hτ : 0 ≤ t - G.length / (G.fd m).freeFlowSpeed := not_lt.1 h
    have hcap : 0 ≤ (G.fd m).satFlow * (G.length / (G.fd m).freeFlowSpeed) :=
      (mul_pos (G.fd m).satFlow_pos (G.freeFlowTravelTime_pos m)).le
    exact le_min (C.inflow_nonneg_of_nonneg _ hτ)
      (add_nonneg (C.outflow_nonneg_of_nonneg _ hτ) hcap)

/-- Cumulative sending flow on a dedicated right-of-way link is monotone in time. -/
theorem generalSendingFlow_mono (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves) :
    Monotone (generalSendingFlow G m C) := by
  intro t₁ t₂ hle
  by_cases h₂ : t₂ < G.length / (G.fd m).freeFlowSpeed
  · rw [generalSendingFlow_of_lt G m C (hle.trans_lt h₂), generalSendingFlow_of_lt G m C h₂]
  · push Not at h₂
    by_cases h₁ : t₁ < G.length / (G.fd m).freeFlowSpeed
    · rw [generalSendingFlow_of_lt G m C h₁]
      exact generalSendingFlow_nonneg G m C t₂
    · push Not at h₁
      rw [generalSendingFlow_of_le G m C h₁, generalSendingFlow_of_le G m C h₂]
      have hτ : t₁ - G.length / (G.fd m).freeFlowSpeed ≤
          t₂ - G.length / (G.fd m).freeFlowSpeed := sub_le_sub_right hle _
      exact min_le_min (C.inflow_mono hτ) (by linarith [C.outflow_mono hτ])

/-- At nonnegative times, cumulative sending flow does not exceed cumulative inflow `N(0, t)`. -/
theorem generalSendingFlow_le_inflow (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves)
    {t : ℝ} (ht : 0 ≤ t) : generalSendingFlow G m C t ≤ C.inflow t := by
  by_cases h : t < G.length / (G.fd m).freeFlowSpeed
  · rw [generalSendingFlow_of_lt G m C h]
    exact C.inflow_nonneg_of_nonneg t ht
  · push Not at h
    rw [generalSendingFlow_of_le G m C h]
    exact (min_le_left _ _).trans (C.inflow_mono (sub_le_self t (G.freeFlowTravelTime_pos m).le))

/-- Under unsaturated steady free-flow arrivals `0 ≤ q ≤ s` with free-flow travel lag `L / v`,
`generalSendingFlow` reproduces the exact downstream cumulative outflow `max 0 (q * (t - L / v))`.
-/
theorem generalSendingFlow_steadyFreeFlow (G : LinkGeometry) (m : TrafficMode) {q : ℝ}
    (hq : 0 ≤ q) (hqs : q ≤ (G.fd m).satFlow) (t : ℝ) :
    let τ₀ := G.length / (G.fd m).freeFlowSpeed
    let C := LinkCurves.steadyFreeFlow q τ₀ hq (G.freeFlowTravelTime_pos m).le
    generalSendingFlow G m C t = C.outflow t := by
  intro τ₀ C
  have hτ₀ : 0 < τ₀ := G.freeFlowTravelTime_pos m
  by_cases ht : t < τ₀
  · rw [generalSendingFlow_of_lt G m C ht]
    simp only [C, LinkCurves.steadyFreeFlow_outflow]
    exact (max_eq_left (mul_nonpos_of_nonneg_of_nonpos hq (by linarith))).symm
  · push Not at ht
    rw [generalSendingFlow_of_le G m C ht]
    simp only [C, τ₀, LinkCurves.steadyFreeFlow_inflow, LinkCurves.steadyFreeFlow_outflow]
    have hdt : 0 ≤ t - G.length / (G.fd m).freeFlowSpeed := sub_nonneg.2 ht
    rw [max_eq_right (mul_nonneg hq hdt)]
    apply min_eq_left
    have h1 : q * (G.length / (G.fd m).freeFlowSpeed) ≤
        (G.fd m).satFlow * (G.length / (G.fd m).freeFlowSpeed) :=
      mul_le_mul_of_nonneg_right hqs hτ₀.le
    have h2 : q * (t - G.length / (G.fd m).freeFlowSpeed - G.length / (G.fd m).freeFlowSpeed) ≤
        max 0 (q * (t - G.length / (G.fd m).freeFlowSpeed -
          G.length / (G.fd m).freeFlowSpeed)) := le_max_right _ _
    linarith

/-- Literal printed dedicated right-of-way cumulative receiving flow, taking
`min (N(L, t - L / w) + ρ_j * L) (N(L, t - L / w) + s * (L / w))` for `t - L / w ≥ 0`. -/
noncomputable def generalReceivingFlowLiteral (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves)
    (t : ℝ) : ℝ :=
  let F := G.fd m
  let τ := t - G.length / F.waveSpeed
  if τ < 0 then F.jamDensity * G.length
  else
    min (C.outflow τ + F.jamDensity * G.length)
      (C.outflow τ + F.satFlow * (G.length / F.waveSpeed))

/-- Unfolding equation for `generalReceivingFlowLiteral`. -/
theorem generalReceivingFlowLiteral_def (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves)
    (t : ℝ) :
    generalReceivingFlowLiteral G m C t =
      if t - G.length / (G.fd m).waveSpeed < 0 then (G.fd m).jamDensity * G.length
      else
        min (C.outflow (t - G.length / (G.fd m).waveSpeed) + (G.fd m).jamDensity * G.length)
          (C.outflow (t - G.length / (G.fd m).waveSpeed) +
            (G.fd m).satFlow * (G.length / (G.fd m).waveSpeed)) := rfl

/-- Before one backward-wave traversal time `L / w`, `generalReceivingFlowLiteral` equals `ρ_j * L`.
-/
@[simp, grind =]
theorem generalReceivingFlowLiteral_of_lt (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves)
    {t : ℝ} (ht : t < G.length / (G.fd m).waveSpeed) :
    generalReceivingFlowLiteral G m C t = (G.fd m).jamDensity * G.length := by
  rw [generalReceivingFlowLiteral_def]
  split_ifs with h
  · rfl
  · linarith

/-- Because `s ≤ w * ρ_j` on every `TriangularFD`, the jam-storage branch
`N(L, t - L / w) + ρ_j * L` in `generalReceivingFlowLiteral` is always dominated by
`N(L, t - L / w) + s * (L / w)` for `t ≥ L / w`. -/
@[simp, grind =]
theorem generalReceivingFlowLiteral_eq_of_le (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves)
    {t : ℝ} (ht : G.length / (G.fd m).waveSpeed ≤ t) :
    generalReceivingFlowLiteral G m C t =
      C.outflow (t - G.length / (G.fd m).waveSpeed) +
        (G.fd m).satFlow * (G.length / (G.fd m).waveSpeed) := by
  rw [generalReceivingFlowLiteral_def]
  split_ifs with h
  · linarith
  · have hdiv : (G.fd m).satFlow / (G.fd m).waveSpeed ≤ (G.fd m).jamDensity :=
      (div_le_iff₀ (G.fd m).waveSpeed_pos).2 (by linarith [(G.fd m).satFlow_le_wave_mul_jam])
    have hcap : (G.fd m).satFlow * (G.length / (G.fd m).waveSpeed) ≤
        (G.fd m).jamDensity * G.length := by
      calc
        (G.fd m).satFlow * (G.length / (G.fd m).waveSpeed) =
            ((G.fd m).satFlow / (G.fd m).waveSpeed) * G.length := by ring
        _ ≤ (G.fd m).jamDensity * G.length := mul_le_mul_of_nonneg_right hdiv G.length_pos.le
    exact min_eq_right (by linarith)

/-- Continuous-time Newell backward-wave cumulative receiving flow at upstream boundary `x = 0` and
time `t`: `ρ_j * L` for `t < L / w` and `N(L, t - L / w) + ρ_j * L` for `t ≥ L / w`. -/
noncomputable def generalReceivingFlow (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves)
    (t : ℝ) : ℝ :=
  let F := G.fd m
  let τ := t - G.length / F.waveSpeed
  if τ < 0 then F.jamDensity * G.length else C.outflow τ + F.jamDensity * G.length

/-- Unfolding equation for `generalReceivingFlow`. -/
theorem generalReceivingFlow_def (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves) (t : ℝ) :
    generalReceivingFlow G m C t =
      if t - G.length / (G.fd m).waveSpeed < 0 then (G.fd m).jamDensity * G.length
      else C.outflow (t - G.length / (G.fd m).waveSpeed) + (G.fd m).jamDensity * G.length := rfl

/-- Before one backward-wave traversal time `L / w`, `generalReceivingFlow` equals `ρ_j * L`. -/
@[simp, grind =]
theorem generalReceivingFlow_of_lt (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves) {t : ℝ}
    (ht : t < G.length / (G.fd m).waveSpeed) :
    generalReceivingFlow G m C t = (G.fd m).jamDensity * G.length := by
  rw [generalReceivingFlow_def]
  split_ifs with h
  · rfl
  · linarith

/-- From one backward-wave traversal time `L / w` onward, `generalReceivingFlow` equals shifted
downstream outflow plus full-link jam storage `ρ_j * L`. -/
@[simp, grind =]
theorem generalReceivingFlow_of_le (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves) {t : ℝ}
    (ht : G.length / (G.fd m).waveSpeed ≤ t) :
    generalReceivingFlow G m C t =
      C.outflow (t - G.length / (G.fd m).waveSpeed) + (G.fd m).jamDensity * G.length := by
  rw [generalReceivingFlow_def]
  split_ifs with h
  · linarith
  · rfl

/-- On an empty link, `generalReceivingFlow` is constantly equal to `ρ_j * L`. -/
@[simp, grind =]
theorem generalReceivingFlow_empty (G : LinkGeometry) (m : TrafficMode) (t : ℝ) :
    generalReceivingFlow G m LinkCurves.empty t = (G.fd m).jamDensity * G.length := by
  rw [generalReceivingFlow_def]; split_ifs <;> simp

/-- When `C.outflow 0 = 0`, `generalReceivingFlow` has no jump at `t = L / w`: its value at
`L / w` matches the pre-arrival jam storage `generalReceivingFlow G m C 0 = ρ_j * L`. -/
theorem generalReceivingFlow_waveTravelTime_of_outflow_zero (G : LinkGeometry) (m : TrafficMode)
    (C : LinkCurves) (h0 : C.outflow 0 = 0) :
    generalReceivingFlow G m C (G.length / (G.fd m).waveSpeed) =
      generalReceivingFlow G m C 0 := by
  rw [generalReceivingFlow_of_le G m C le_rfl, sub_self, h0, zero_add,
    generalReceivingFlow_of_lt G m C (G.waveTravelTime_pos m)]

/-- Cumulative receiving flow is always bounded below by full-link jam storage `ρ_j * L`. -/
theorem jam_storage_le_generalReceivingFlow (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves)
    (t : ℝ) : (G.fd m).jamDensity * G.length ≤ generalReceivingFlow G m C t := by
  rw [generalReceivingFlow_def]
  split_ifs with h
  · exact le_rfl
  · linarith [C.outflow_nonneg_of_nonneg _ (not_lt.1 h)]

/-- Cumulative receiving flow on a dedicated right-of-way link is strictly positive at all times. -/
theorem generalReceivingFlow_pos (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves) (t : ℝ) :
    0 < generalReceivingFlow G m C t :=
  (mul_pos (G.fd m).jamDensity_pos G.length_pos).trans_le
    (jam_storage_le_generalReceivingFlow G m C t)

/-- Repaired backward-wave cumulative receiving flow is monotone in time for every `LinkGeometry`
and `LinkCurves`. -/
theorem generalReceivingFlow_mono (G : LinkGeometry) (m : TrafficMode) (C : LinkCurves) :
    Monotone (generalReceivingFlow G m C) := by
  intro t₁ t₂ hle
  by_cases h₂ : t₂ < G.length / (G.fd m).waveSpeed
  · rw [generalReceivingFlow_of_lt G m C (hle.trans_lt h₂), generalReceivingFlow_of_lt G m C h₂]
  · push Not at h₂
    by_cases h₁ : t₁ < G.length / (G.fd m).waveSpeed
    · rw [generalReceivingFlow_of_lt G m C h₁]
      exact jam_storage_le_generalReceivingFlow G m C t₂
    · push Not at h₁
      rw [generalReceivingFlow_of_le G m C h₁, generalReceivingFlow_of_le G m C h₂]
      linarith [C.outflow_mono (sub_le_sub_right hle (G.length / (G.fd m).waveSpeed))]

/-- Pointwise comparison `generalReceivingFlowLiteral ≤ generalReceivingFlow`. -/
theorem generalReceivingFlowLiteral_le_generalReceivingFlow (G : LinkGeometry) (m : TrafficMode)
    (C : LinkCurves) (t : ℝ) :
    generalReceivingFlowLiteral G m C t ≤ generalReceivingFlow G m C t := by
  rw [generalReceivingFlowLiteral_def, generalReceivingFlow_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Whenever `s < w * ρ_j` and `C.outflow 0 = 0`, `generalReceivingFlowLiteral` strictly drops at
`t = L / w` relative to `t = 0`, refuting monotonicity in time. -/
theorem generalReceivingFlowLiteral_not_mono_of_satFlow_lt (G : LinkGeometry) (m : TrafficMode)
    (C : LinkCurves) (hs : (G.fd m).satFlow < (G.fd m).waveSpeed * (G.fd m).jamDensity)
    (h0 : C.outflow 0 = 0) :
    generalReceivingFlowLiteral G m C (G.length / (G.fd m).waveSpeed) <
        generalReceivingFlowLiteral G m C 0 ∧
      ¬ Monotone (generalReceivingFlowLiteral G m C) := by
  have htw : 0 < G.length / (G.fd m).waveSpeed := G.waveTravelTime_pos m
  have val0 : generalReceivingFlowLiteral G m C 0 = (G.fd m).jamDensity * G.length :=
    generalReceivingFlowLiteral_of_lt G m C htw
  have valTw : generalReceivingFlowLiteral G m C (G.length / (G.fd m).waveSpeed) =
      (G.fd m).satFlow * (G.length / (G.fd m).waveSpeed) := by
    rw [generalReceivingFlowLiteral_eq_of_le G m C le_rfl, sub_self, h0, zero_add]
  have hdrop : generalReceivingFlowLiteral G m C (G.length / (G.fd m).waveSpeed) <
      generalReceivingFlowLiteral G m C 0 := by
    rw [val0, valTw]
    have hdiv : (G.fd m).satFlow / (G.fd m).waveSpeed < (G.fd m).jamDensity :=
      (div_lt_iff₀ (G.fd m).waveSpeed_pos).2 (by linarith)
    calc
      (G.fd m).satFlow * (G.length / (G.fd m).waveSpeed) =
          ((G.fd m).satFlow / (G.fd m).waveSpeed) * G.length := by ring
      _ < (G.fd m).jamDensity * G.length := mul_lt_mul_of_pos_right hdiv G.length_pos
  exact ⟨hdrop, fun hmono ↦ (hmono htw.le).not_gt hdrop⟩

/-- Counterexample on an empty benchmark link (`L = 320`, `v = 14`, `w = 28 / 5`, `ρ_j = 1 / 8`,
`s = 1 / 2`): `generalReceivingFlowLiteral` equals `40` for all `t < 320 / (28 / 5)` and drops
strictly to `200 / 7 < 40` at `t = 320 / (28 / 5)`, refuting monotonicity. -/
theorem generalReceivingFlowLiteral_counterexample :
    (∀ t : ℝ, t < 320 / (28 / 5) →
      generalReceivingFlowLiteral benchmarkLinkGeometry .road LinkCurves.empty t = 40) ∧
    generalReceivingFlowLiteral benchmarkLinkGeometry .road LinkCurves.empty
        (320 / (28 / 5)) = 200 / 7 ∧
    (200 : ℝ) / 7 < 40 ∧
    ¬ Monotone (generalReceivingFlowLiteral benchmarkLinkGeometry .road LinkCurves.empty) := by
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · intro t ht
    have ht' : t < benchmarkLinkGeometry.length /
        (benchmarkLinkGeometry.fd .road).waveSpeed := by simpa using ht
    rw [generalReceivingFlowLiteral_of_lt _ _ _ ht']; norm_num
  · have hle : benchmarkLinkGeometry.length /
        (benchmarkLinkGeometry.fd .road).waveSpeed ≤ 320 / (28 / 5) := by norm_num
    rw [generalReceivingFlowLiteral_eq_of_le _ _ _ hle]; norm_num
  · exact (generalReceivingFlowLiteral_not_mono_of_satFlow_lt
      benchmarkLinkGeometry .road LinkCurves.empty (by norm_num) rfl).2


end Papers.arxiv_2607_07152
