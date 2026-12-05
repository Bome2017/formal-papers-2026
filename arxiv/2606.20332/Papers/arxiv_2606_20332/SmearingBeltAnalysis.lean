module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Kuruc, Juan Ruiz-Álvarez, Bo Wang,
   Dionisio-Félix Yáñez, "Data dependent Shepard approximation through and adaptive modification
   of the shape parameter", arXiv:2606.20332, https://arxiv.org/abs/2606.20332. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20332.KernelsAndAdaptiveWeights

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Smearing Belt Analysis and Local Error Thresholds for Adaptive Shepard Interpolation

Formalization of Section 3 (`lines 229–492`) of José Kuruc, Juan Ruiz-Álvarez, Bo Wang, and
Dionisio F. Yáñez, *Data dependent Shepard approximation through an adaptive modification of the
shape parameter* (`arXiv:2606.20332`, `main_arxiv.tex`):

1. **Interface distance, near/far split, and continuous-separator crossing**: pointwise local
   plus-side distance `localPlusDist`, distance to the interface `interfaceDist`, nearest-node
   realization `exists_eq_localPlusDist`, the `nearWrongNodes` / `farWrongNodes` partition at
   radius `R`, and segment crossing across a continuous zero-set separator `{z | F z = 0}`.
2. **Side-decomposed weights and exact error split (`\eqref{eq:error-split}`)**: side weight sums
   `sideWeightSum`, fractions `sideWeightFrac`, weighted averages `sideWeightedAvg`, the exact
   error decomposition `error_split_identity`, and the denominator-safe bound
   `error_abs_le_of_side_bounds` valid even when wrong-side weights vanish.
3. **Elementary bounds `(B1)`–`(B3)` (`\eqref{eq:B1}`, `\eqref{eq:B2}`, `\eqref{eq:B3}`)**:
   exponential upper bounds on near and far wrong-side weights via `ExpDecayBound` and
   `adaptiveShape`, together with the pointwise plus-side denominator lower bound at a nearest
   plus-side node.
4. **Error floors, smearing thresholds, repaired Theorem `\label{thm:thinning-local}`, belt
   containment, threshold ratio, and Remarks 1–3**: the far floor `farErrorFloor`, raw and
   clamped thresholds `smearingThresholdRaw` / `smearingThreshold`, the repaired local error
   theorem `error_le_of_smearingThreshold_le` and its classical/adaptive specializations,
   smearing-belt width bounds `smearingBelt_width_le`, the threshold-ratio identity, the
   refinement limit `tendsto_smearingThresholdRaw_ratio_nhdsWithin_zero`, stencil guard criteria,
   and compact-support zero-far-floor reduction.

## Main declarations

* `AdaptiveShepard.localPlusDist`, `AdaptiveShepard.exists_eq_localPlusDist`,
  `AdaptiveShepard.localPlusDist_le_norm_sub`, `AdaptiveShepard.interfaceDist`,
  `AdaptiveShepard.nearWrongNodes`, `AdaptiveShepard.farWrongNodes`,
  `AdaptiveShepard.nearWrongNodes_union_farWrongNodes`,
  `AdaptiveShepard.card_nearWrongNodes_add_farWrongNodes`.
* `AdaptiveShepard.exists_mem_segment_of_continuous_sep`,
  `AdaptiveShepard.add_interfaceDist_le_norm_sub_of_continuous_sep`,
  `AdaptiveShepard.interfaceDist_le_norm_sub_of_continuous_sep`,
  `AdaptiveShepard.interfaceDist_right_le_norm_sub_of_continuous_sep`.
* `AdaptiveShepard.sideWeightSum`, `AdaptiveShepard.sideWeightFrac`,
  `AdaptiveShepard.sideWeightedAvg`, `AdaptiveShepard.sideWeightSum_union`,
  `AdaptiveShepard.sideWeightSum_near_add_far`, `AdaptiveShepard.error_split_identity`,
  `AdaptiveShepard.error_abs_le_of_side_bounds`, `AdaptiveShepard.smooth_side_contribution_eq`.
* `AdaptiveShepard.nearBoundCoeff`, `AdaptiveShepard.farFloorWeight`,
  `AdaptiveShepard.bound_B1_near`, `AdaptiveShepard.bound_B2_far`,
  `AdaptiveShepard.bound_B2_far_of_adaptiveShape`, `AdaptiveShepard.bound_B3_plus_den_of_eq`,
  `AdaptiveShepard.bound_B3_plus_den`, `AdaptiveShepard.bound_B3_plus_den_const`.
* `AdaptiveShepard.farErrorFloor`, `AdaptiveShepard.smearingThresholdRaw`,
  `AdaptiveShepard.smearingThreshold`, `AdaptiveShepard.smearingThreshold_nonneg`,
  `AdaptiveShepard.smearingThreshold_eq_raw_of_le`,
  `AdaptiveShepard.error_le_of_smearingThreshold_le`,
  `AdaptiveShepard.classicalShepard_error_le_of_threshold`,
  `AdaptiveShepard.adaptiveShepard_error_le_of_continuous_sep`.
* `AdaptiveShepard.smearingBelt`, `AdaptiveShepard.interfaceDist_lt_smearingThreshold_of_mem`,
  `AdaptiveShepard.smearingBelt_width_le`, `AdaptiveShepard.smearingThresholdRaw_adap_div_const_eq`,
  `AdaptiveShepard.smearingThreshold_adap_div_const_eq`,
  `AdaptiveShepard.tendsto_smearingThresholdRaw_ratio_nhdsWithin_zero`,
  `AdaptiveShepard.tendsto_smearingThresholdRaw_ratio_adaptiveShape_nhdsWithin_zero`,
  `AdaptiveShepard.tendsto_smearingThreshold_ratio_nhdsWithin_zero`,
  `AdaptiveShepard.tendsto_smearingThreshold_ratio_adaptiveShape_nhdsWithin_zero`,
  `AdaptiveShepard.stencil_disjoint_interface_of_lt_interfaceDist`,
  `AdaptiveShepard.stencil_neg_of_continuous_sep`,
  `AdaptiveShepard.mem_nearWrongNodes_of_stencil_crosses`, `AdaptiveShepard.le_sSup_stencilRadius`,
  `AdaptiveShepard.stencil_neg_of_mem_farWrongNodes`,
  `AdaptiveShepard.farWeightSum_eq_zero_of_compact_support`,
  `AdaptiveShepard.farWeightSum_eq_zero_of_compact_support_sub`,
  `AdaptiveShepard.error_le_of_compact_support_zero_far`,
  `AdaptiveShepard.error_le_of_compact_support_zero_far_of_interfaceDist_le`.

## Source correspondence

`main_arxiv.tex` (`arXiv:2606.20332`, Section 3, lines 229–492):
* Support distance & near/far split (`lines 241–246`, `286–295`): `AdaptiveShepard.localPlusDist`,
  `AdaptiveShepard.interfaceDist`, `AdaptiveShepard.nearWrongNodes`,
  `AdaptiveShepard.farWrongNodes`, `AdaptiveShepard.exists_mem_segment_of_continuous_sep`,
  `AdaptiveShepard.add_interfaceDist_le_norm_sub_of_continuous_sep`.
* Side weights and error split (`lines 261–278`, `\eqref{eq:error-split}`):
  `AdaptiveShepard.sideWeightSum`, `AdaptiveShepard.sideWeightFrac`,
  `AdaptiveShepard.sideWeightedAvg`, `AdaptiveShepard.error_split_identity`,
  `AdaptiveShepard.error_abs_le_of_side_bounds`, `AdaptiveShepard.smooth_side_contribution_eq`.
* Elementary bounds `(B1)`–`(B3)` (`lines 295–337`, `\eqref{eq:B1}`–`\eqref{eq:B3}`):
  `AdaptiveShepard.nearBoundCoeff`, `AdaptiveShepard.farFloorWeight`,
  `AdaptiveShepard.bound_B1_near`, `AdaptiveShepard.bound_B2_far`,
  `AdaptiveShepard.bound_B2_far_of_adaptiveShape`, `AdaptiveShepard.bound_B3_plus_den`.
* Thresholds, Theorem `\label{thm:thinning-local}`, and Remarks 1–3 (`lines 339–491`,
  `\eqref{eq:Rdelta-local}`): `AdaptiveShepard.farErrorFloor`,
  `AdaptiveShepard.smearingThresholdRaw`, `AdaptiveShepard.smearingThreshold`,
  `AdaptiveShepard.error_le_of_smearingThreshold_le`,
  `AdaptiveShepard.classicalShepard_error_le_of_threshold`,
  `AdaptiveShepard.adaptiveShepard_error_le_of_continuous_sep`, `AdaptiveShepard.smearingBelt`,
  `AdaptiveShepard.smearingBelt_width_le`, `AdaptiveShepard.smearingThresholdRaw_adap_div_const_eq`,
  `AdaptiveShepard.smearingThreshold_adap_div_const_eq`,
  `AdaptiveShepard.tendsto_smearingThresholdRaw_ratio_nhdsWithin_zero`,
  `AdaptiveShepard.tendsto_smearingThreshold_ratio_nhdsWithin_zero`,
  `AdaptiveShepard.stencil_disjoint_interface_of_lt_interfaceDist`,
  `AdaptiveShepard.stencil_neg_of_continuous_sep`,
  `AdaptiveShepard.stencil_neg_of_mem_farWrongNodes`,
  `AdaptiveShepard.farWeightSum_eq_zero_of_compact_support`,
  `AdaptiveShepard.error_le_of_compact_support_zero_far`,
  `AdaptiveShepard.error_le_of_compact_support_zero_far_of_interfaceDist_le`.

-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2606_20332

namespace AdaptiveShepard

/-! ### 1. Interface Distance, Near/Far Partition, and Continuous-Separator Crossing -/

section InterfaceGeometry

variable {ι E : Type*} [NormedAddCommGroup E]

/-- Pointwise local plus-side distance `h_{X^+}(x) = inf_{j ∈ Iplus} ‖x - node j‖`. -/
noncomputable def localPlusDist (Iplus : Finset ι) (node : ι → E) (x : E) : ℝ :=
  Metric.infDist x (node '' (Iplus : Set ι))

/-- Definitional unfolding of `AdaptiveShepard.localPlusDist`. -/
theorem localPlusDist_def (Iplus : Finset ι) (node : ι → E) (x : E) :
    localPlusDist Iplus node x = Metric.infDist x (node '' (Iplus : Set ι)) :=
  rfl

/-- `localPlusDist` is always nonnegative. -/
theorem localPlusDist_nonneg (Iplus : Finset ι) (node : ι → E) (x : E) :
    0 ≤ localPlusDist Iplus node x :=
  Metric.infDist_nonneg

/-- For any `j ∈ Iplus`, `localPlusDist Iplus node x ≤ ‖x - node j‖`. -/
theorem localPlusDist_le_norm_sub {Iplus : Finset ι} {node : ι → E} {x : E} {j : ι}
    (hj : j ∈ Iplus) :
    localPlusDist Iplus node x ≤ ‖x - node j‖ := by
  rw [localPlusDist_def, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem node hj)

/-- Realization of `localPlusDist`: whenever `Iplus` is nonempty, some node `j ∈ Iplus` attains
`‖x - node j‖ = localPlusDist Iplus node x`. -/
theorem exists_eq_localPlusDist {Iplus : Finset ι} (hI : Iplus.Nonempty) (node : ι → E)
    (x : E) :
    ∃ j ∈ Iplus, ‖x - node j‖ = localPlusDist Iplus node x := by
  have hc : IsCompact (node '' (Iplus : Set ι)) := (Iplus.finite_toSet.image node).isCompact
  have hne : (node '' (Iplus : Set ι)).Nonempty := (Finset.coe_nonempty.mpr hI).image node
  obtain ⟨y, hy, hdist⟩ := hc.exists_infDist_eq_dist hne x
  obtain ⟨j, hj, rfl⟩ := hy
  exact ⟨j, hj, by rw [localPlusDist_def, hdist, dist_eq_norm]⟩

/-- Distance `d(x) = inf_{z ∈ Sigma} ‖x - z‖` from `x` to an interface set `Sigma`. -/
noncomputable def interfaceDist (Sigma : Set E) (x : E) : ℝ :=
  Metric.infDist x Sigma

/-- Definitional unfolding of `AdaptiveShepard.interfaceDist`. -/
theorem interfaceDist_def (Sigma : Set E) (x : E) :
    interfaceDist Sigma x = Metric.infDist x Sigma :=
  rfl

/-- `interfaceDist` is always nonnegative. -/
theorem interfaceDist_nonneg (Sigma : Set E) (x : E) : 0 ≤ interfaceDist Sigma x :=
  Metric.infDist_nonneg

/-- For any `z ∈ Sigma`, `interfaceDist Sigma x ≤ ‖x - z‖`. -/
theorem interfaceDist_le_norm_sub {Sigma : Set E} {x z : E} (hz : z ∈ Sigma) :
    interfaceDist Sigma x ≤ ‖x - z‖ := by
  rw [interfaceDist_def, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hz

/-- Near wrong-side node indices `{i ∈ Iminus | interfaceDist Sigma (node i) ≤ R}`. -/
noncomputable def nearWrongNodes (Iminus : Finset ι) (node : ι → E) (Sigma : Set E)
    (R : ℝ) : Finset ι := by
  classical exact Iminus.filter fun i ↦ interfaceDist Sigma (node i) ≤ R

/-- Definitional unfolding of `AdaptiveShepard.nearWrongNodes`. -/
theorem nearWrongNodes_def (Iminus : Finset ι) (node : ι → E) (Sigma : Set E) (R : ℝ) :
    nearWrongNodes Iminus node Sigma R =
      by classical exact Iminus.filter fun i ↦ interfaceDist Sigma (node i) ≤ R :=
  rfl

/-- Far wrong-side node indices `{i ∈ Iminus | R < interfaceDist Sigma (node i)}`. -/
noncomputable def farWrongNodes (Iminus : Finset ι) (node : ι → E) (Sigma : Set E)
    (R : ℝ) : Finset ι := by
  classical exact Iminus.filter fun i ↦ R < interfaceDist Sigma (node i)

/-- Definitional unfolding of `AdaptiveShepard.farWrongNodes`. -/
theorem farWrongNodes_def (Iminus : Finset ι) (node : ι → E) (Sigma : Set E) (R : ℝ) :
    farWrongNodes Iminus node Sigma R =
      by classical exact Iminus.filter fun i ↦ R < interfaceDist Sigma (node i) :=
  rfl

/-- Membership characterization of `nearWrongNodes`. -/
@[simp, grind =]
theorem mem_nearWrongNodes {Iminus : Finset ι} {node : ι → E} {Sigma : Set E} {R : ℝ}
    {i : ι} :
    i ∈ nearWrongNodes Iminus node Sigma R ↔
      i ∈ Iminus ∧ interfaceDist Sigma (node i) ≤ R := by
  classical simp [nearWrongNodes_def]

/-- Membership characterization of `farWrongNodes`. -/
@[simp, grind =]
theorem mem_farWrongNodes {Iminus : Finset ι} {node : ι → E} {Sigma : Set E} {R : ℝ}
    {i : ι} :
    i ∈ farWrongNodes Iminus node Sigma R ↔
      i ∈ Iminus ∧ R < interfaceDist Sigma (node i) := by
  classical simp [farWrongNodes_def]

/-- Near and far wrong-side node sets are disjoint. -/
theorem disjoint_nearWrongNodes_farWrongNodes (Iminus : Finset ι) (node : ι → E)
    (Sigma : Set E) (R : ℝ) :
    Disjoint (nearWrongNodes Iminus node Sigma R) (farWrongNodes Iminus node Sigma R) := by
  rw [Finset.disjoint_left]
  intro i hiNear hiFar
  rw [mem_nearWrongNodes] at hiNear
  rw [mem_farWrongNodes] at hiFar
  linarith

/-- Near and far wrong-side node sets partition `Iminus`. -/
theorem nearWrongNodes_union_farWrongNodes [DecidableEq ι] (Iminus : Finset ι) (node : ι → E)
    (Sigma : Set E) (R : ℝ) :
    nearWrongNodes Iminus node Sigma R ∪ farWrongNodes Iminus node Sigma R = Iminus := by
  ext i
  simp only [Finset.mem_union, mem_nearWrongNodes, mem_farWrongNodes]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hi ↦
    (le_or_gt (interfaceDist Sigma (node i)) R).imp (fun h ↦ ⟨hi, h⟩) fun h ↦ ⟨hi, h⟩⟩

/-- Cardinality split between near and far wrong-side node sets. -/
theorem card_nearWrongNodes_add_farWrongNodes (Iminus : Finset ι) (node : ι → E)
    (Sigma : Set E) (R : ℝ) :
    (nearWrongNodes Iminus node Sigma R).card + (farWrongNodes Iminus node Sigma R).card =
      Iminus.card := by
  classical
  rw [← Finset.card_union_of_disjoint
    (disjoint_nearWrongNodes_farWrongNodes Iminus node Sigma R),
    nearWrongNodes_union_farWrongNodes]

end InterfaceGeometry

section ContinuousSeparator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Intermediate-value segment crossing: a continuous separator `F : E → ℝ` taking values `0 ≤ F x`
and `F y ≤ 0` vanishes at some point `z ∈ segment ℝ x y`. -/
theorem exists_mem_segment_of_continuous_sep {F : E → ℝ} (hF : Continuous F) {x y : E}
    (hx : 0 ≤ F x) (hy : F y ≤ 0) :
    ∃ z ∈ segment ℝ x y, F z = 0 := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hcont : Continuous (F ∘ γ) := hF.comp (by fun_prop)
  have hmem : (0 : ℝ) ∈ Set.Icc ((F ∘ γ) 1) ((F ∘ γ) 0) := by simp [γ, hx, hy]
  obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn hmem
  exact ⟨γ t, (segment_eq_image ℝ x y) ▸ ⟨t, ht, rfl⟩, hFt⟩

/-- Distance additivity across a continuous zero-set separator: if `0 ≤ F x` and `F y ≤ 0`, then
`interfaceDist {z | F z = 0} x + interfaceDist {z | F z = 0} y ≤ ‖x - y‖`. -/
theorem add_interfaceDist_le_norm_sub_of_continuous_sep {F : E → ℝ} (hF : Continuous F)
    {x y : E} (hx : 0 ≤ F x) (hy : F y ≤ 0) :
    interfaceDist {z | F z = 0} x + interfaceDist {z | F z = 0} y ≤ ‖x - y‖ := by
  obtain ⟨z, hz_seg, hz0⟩ := exists_mem_segment_of_continuous_sep hF hx hy
  rw [segment_eq_image ℝ x y] at hz_seg
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz_seg
  have hxz : x - ((1 - t) • x + t • y) = t • (x - y) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hyz : y - ((1 - t) • x + t • y) = (1 - t) • (y - x) := by
    rw [smul_sub, sub_smul, one_smul, sub_smul, one_smul]
    abel
  have hx_le : interfaceDist {z | F z = 0} x ≤ t * ‖x - y‖ :=
    (interfaceDist_le_norm_sub hz0).trans_eq (by rw [hxz, norm_smul, Real.norm_of_nonneg ht0])
  have hy_le : interfaceDist {z | F z = 0} y ≤ (1 - t) * ‖x - y‖ :=
    (interfaceDist_le_norm_sub hz0).trans_eq
      (by rw [hyz, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1), norm_sub_rev])
  linarith

/-- Left-endpoint distance bound across a continuous separator: `interfaceDist {z | F z = 0} x ≤
‖x - y‖` whenever `0 ≤ F x` and `F y ≤ 0`. -/
theorem interfaceDist_le_norm_sub_of_continuous_sep {F : E → ℝ} (hF : Continuous F)
    {x y : E} (hx : 0 ≤ F x) (hy : F y ≤ 0) :
    interfaceDist {z | F z = 0} x ≤ ‖x - y‖ :=
  (le_add_of_nonneg_right (interfaceDist_nonneg _ _)).trans
    (add_interfaceDist_le_norm_sub_of_continuous_sep hF hx hy)

/-- Right-endpoint distance bound across a continuous separator: `interfaceDist {z | F z = 0} y ≤
‖x - y‖` whenever `0 ≤ F x` and `F y ≤ 0`. -/
theorem interfaceDist_right_le_norm_sub_of_continuous_sep {F : E → ℝ} (hF : Continuous F)
    {x y : E} (hx : 0 ≤ F x) (hy : F y ≤ 0) :
    interfaceDist {z | F z = 0} y ≤ ‖x - y‖ :=
  (le_add_of_nonneg_left (interfaceDist_nonneg _ _)).trans
    (add_interfaceDist_le_norm_sub_of_continuous_sep hF hx hy)

end ContinuousSeparator

/-! ### 2. Side-Decomposed Weights, Averages, and Exact Error Split -/

section SideDecomposed

variable {ι E : Type*} [NormedAddCommGroup E]

/-- Side weight sum `W^{side}(x) = ∑ i ∈ Iside, φ (ε_node i * ‖x - node i‖)`. -/
noncomputable def sideWeightSum (Iside : Finset ι) (node : ι → E) (φ : ℝ → ℝ)
    (ε_node : ι → ℝ) (x : E) : ℝ :=
  ∑ i ∈ Iside, φ (ε_node i * ‖x - node i‖)

/-- Definitional unfolding of `AdaptiveShepard.sideWeightSum`. -/
theorem sideWeightSum_def (Iside : Finset ι) (node : ι → E) (φ : ℝ → ℝ)
    (ε_node : ι → ℝ) (x : E) :
    sideWeightSum Iside node φ ε_node x = ∑ i ∈ Iside, φ (ε_node i * ‖x - node i‖) :=
  rfl

/-- `sideWeightSum` over an empty index set equals `0`. -/
@[simp, grind =]
theorem sideWeightSum_empty (node : ι → E) (φ : ℝ → ℝ) (ε_node : ι → ℝ) (x : E) :
    sideWeightSum (∅ : Finset ι) node φ ε_node x = 0 := by
  simp [sideWeightSum_def]

/-- Nonnegativity of `sideWeightSum` when every node weight in `Iside` is nonnegative. -/
theorem sideWeightSum_nonneg {Iside : Finset ι} {node : ι → E} {φ : ℝ → ℝ}
    {ε_node : ι → ℝ} {x : E} (hw : ∀ i ∈ Iside, 0 ≤ φ (ε_node i * ‖x - node i‖)) :
    0 ≤ sideWeightSum Iside node φ ε_node x :=
  Finset.sum_nonneg hw

/-- Additivity of `sideWeightSum` over disjoint index sets. -/
theorem sideWeightSum_union [DecidableEq ι] {s t : Finset ι} (hst : Disjoint s t) (node : ι → E)
    (φ : ℝ → ℝ) (ε_node : ι → ℝ) (x : E) :
    sideWeightSum (s ∪ t) node φ ε_node x =
      sideWeightSum s node φ ε_node x + sideWeightSum t node φ ε_node x := by
  rw [sideWeightSum_def, sideWeightSum_def, sideWeightSum_def, Finset.sum_union hst]

/-- Near/far decomposition of the wrong-side weight sum:
`W⁻_near(x) + W⁻_far(x) = W⁻(x)`. -/
theorem sideWeightSum_near_add_far (Iminus : Finset ι) (node : ι → E) (Sigma : Set E)
    (R : ℝ) (φ : ℝ → ℝ) (ε_node : ι → ℝ) (x : E) :
    sideWeightSum (nearWrongNodes Iminus node Sigma R) node φ ε_node x +
        sideWeightSum (farWrongNodes Iminus node Sigma R) node φ ε_node x =
      sideWeightSum Iminus node φ ε_node x := by
  classical
  rw [← sideWeightSum_union (disjoint_nearWrongNodes_farWrongNodes Iminus node Sigma R),
    nearWrongNodes_union_farWrongNodes]

/-- Normalized side weight fraction `ω^{side}(x) = W^{side}(x) / (W⁺(x) + W⁻(x))`. -/
noncomputable def sideWeightFrac (Iplus Iminus Iside : Finset ι) (node : ι → E)
    (φ : ℝ → ℝ) (ε_node : ι → ℝ) (x : E) : ℝ :=
  sideWeightSum Iside node φ ε_node x /
    (sideWeightSum Iplus node φ ε_node x + sideWeightSum Iminus node φ ε_node x)

/-- Definitional unfolding of `AdaptiveShepard.sideWeightFrac`. -/
theorem sideWeightFrac_def (Iplus Iminus Iside : Finset ι) (node : ι → E) (φ : ℝ → ℝ)
    (ε_node : ι → ℝ) (x : E) :
    sideWeightFrac Iplus Iminus Iside node φ ε_node x =
      sideWeightSum Iside node φ ε_node x /
        (sideWeightSum Iplus node φ ε_node x + sideWeightSum Iminus node φ ε_node x) :=
  rfl

/-- Side-restricted weighted average
`f̄^{side}(x) = (∑ i ∈ Iside, φ (ε_node i * ‖x - node i‖) * y i) / W^{side}(x)`. -/
noncomputable def sideWeightedAvg (Iside : Finset ι) (node : ι → E) (y : ι → ℝ)
    (φ : ℝ → ℝ) (ε_node : ι → ℝ) (x : E) : ℝ :=
  (∑ i ∈ Iside, φ (ε_node i * ‖x - node i‖) * y i) / sideWeightSum Iside node φ ε_node x

/-- Definitional unfolding of `AdaptiveShepard.sideWeightedAvg`. -/
theorem sideWeightedAvg_def (Iside : Finset ι) (node : ι → E) (y : ι → ℝ) (φ : ℝ → ℝ)
    (ε_node : ι → ℝ) (x : E) :
    sideWeightedAvg Iside node y φ ε_node x =
      (∑ i ∈ Iside, φ (ε_node i * ‖x - node i‖) * y i) / sideWeightSum Iside node φ ε_node x :=
  rfl

/-- Exact error-split identity across a disjoint partition `Iplus ∪ Iminus`:
`s̃(x) - fPlusVal = ω⁺(x) * (f̄⁺(x) - fPlusVal) + ω⁻(x) * (f̄⁻(x) - fPlusVal)`,
guarded against vanishing side or total weight sums. -/
theorem error_split_identity [DecidableEq ι] {Iplus Iminus : Finset ι}
    (hdisj : Disjoint Iplus Iminus) (node : ι → E) (y : ι → ℝ) (φ : ℝ → ℝ) (ε_node : ι → ℝ)
    (x : E) (fPlusVal : ℝ)
    (hplus : sideWeightSum Iplus node φ ε_node x ≠ 0)
    (hminus : sideWeightSum Iminus node φ ε_node x ≠ 0)
    (htot : sideWeightSum Iplus node φ ε_node x + sideWeightSum Iminus node φ ε_node x ≠ 0) :
    adaptiveShepardInterp (Iplus ∪ Iminus) node y φ ε_node x - fPlusVal =
      sideWeightFrac Iplus Iminus Iplus node φ ε_node x *
          (sideWeightedAvg Iplus node y φ ε_node x - fPlusVal) +
        sideWeightFrac Iplus Iminus Iminus node φ ε_node x *
          (sideWeightedAvg Iminus node y φ ε_node x - fPlusVal) := by
  rw [adaptiveShepardInterp_def, shepardInterp_def, sideWeightFrac_def, sideWeightFrac_def,
    sideWeightedAvg_def, sideWeightedAvg_def, Finset.sum_union hdisj]
  have hden : (∑ i ∈ Iplus ∪ Iminus, φ (ε_node i * ‖x - node i‖)) =
      sideWeightSum Iplus node φ ε_node x + sideWeightSum Iminus node φ ε_node x := by
    rw [← sideWeightSum_def, sideWeightSum_union hdisj]
  rw [hden]
  field_simp [hplus, hminus, htot]
  ring

/-- Denominator-safe pointwise error bound: for disjoint `Iplus` and `Iminus`, strictly positive
`W⁺(x)`, nonnegative wrong-side weights, and uniform jump bound `∀ i ∈ Iminus, |y i - fPlusVal| ≤
M_jump`, the approximation error is bounded by the smooth-side contribution plus
`(W⁻(x) / W⁺(x)) * M_jump` (remaining valid even when `W⁻(x) = 0`). -/
theorem error_abs_le_of_side_bounds [DecidableEq ι] {Iplus Iminus : Finset ι}
    (hdisj : Disjoint Iplus Iminus) {node : ι → E} {y : ι → ℝ} {φ : ℝ → ℝ} {ε_node : ι → ℝ}
    {x : E} {fPlusVal M_jump : ℝ} (hplus : 0 < sideWeightSum Iplus node φ ε_node x)
    (hw_minus : ∀ i ∈ Iminus, 0 ≤ φ (ε_node i * ‖x - node i‖))
    (hjump : ∀ i ∈ Iminus, |y i - fPlusVal| ≤ M_jump) :
    |adaptiveShepardInterp (Iplus ∪ Iminus) node y φ ε_node x - fPlusVal| ≤
      |∑ i ∈ Iplus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)| /
          (sideWeightSum Iplus node φ ε_node x + sideWeightSum Iminus node φ ε_node x) +
        (sideWeightSum Iminus node φ ε_node x / sideWeightSum Iplus node φ ε_node x) * M_jump := by
  set Wp := sideWeightSum Iplus node φ ε_node x
  set Wm := sideWeightSum Iminus node φ ε_node x
  have hWm_nonneg : 0 ≤ Wm := sideWeightSum_nonneg hw_minus
  have htot_pos : 0 < Wp + Wm := add_pos_of_pos_of_nonneg hplus hWm_nonneg
  have hden : (∑ i ∈ Iplus ∪ Iminus, φ (ε_node i * ‖x - node i‖)) = Wp + Wm := by
    rw [← sideWeightSum_def, sideWeightSum_union hdisj]
  have hsplit_num :
      (∑ i ∈ Iplus ∪ Iminus, φ (ε_node i * ‖x - node i‖) * y i) - fPlusVal * (Wp + Wm) =
        (∑ i ∈ Iplus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)) +
          ∑ i ∈ Iminus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal) := by
    have h1 : fPlusVal * (Wp + Wm) =
        ∑ i ∈ Iplus ∪ Iminus, φ (ε_node i * ‖x - node i‖) * fPlusVal := by
      rw [← hden, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [h1, ← Finset.sum_sub_distrib, Finset.sum_union hdisj]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring
  have herr_eq : adaptiveShepardInterp (Iplus ∪ Iminus) node y φ ε_node x - fPlusVal =
      ((∑ i ∈ Iplus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)) +
        ∑ i ∈ Iminus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)) / (Wp + Wm) := by
    rw [adaptiveShepardInterp_def, shepardInterp_def, hden, ← hsplit_num]
    field_simp [htot_pos.ne']
  have hminus_sum_le :
      |∑ i ∈ Iminus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)| ≤ Wm * M_jump := by
    calc
      |∑ i ∈ Iminus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)|
          ≤ ∑ i ∈ Iminus, |φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Iminus, φ (ε_node i * ‖x - node i‖) * |y i - fPlusVal| :=
        Finset.sum_congr rfl fun i hi ↦ by rw [abs_mul, abs_of_nonneg (hw_minus i hi)]
      _ ≤ ∑ i ∈ Iminus, φ (ε_node i * ‖x - node i‖) * M_jump :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hjump i hi) (hw_minus i hi)
      _ = Wm * M_jump := by rw [← Finset.sum_mul, ← sideWeightSum_def]
  have hminus_div_le :
      |∑ i ∈ Iminus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)| / (Wp + Wm) ≤
        (Wm / Wp) * M_jump := by
    have h1 := div_le_div_of_nonneg_right hminus_sum_le htot_pos.le
    have h2 := div_le_div_of_nonneg_left ((abs_nonneg _).trans hminus_sum_le) hplus
      (le_add_of_nonneg_right hWm_nonneg)
    exact h1.trans (h2.trans_eq (by ring))
  rw [herr_eq, abs_div, abs_of_pos htot_pos]
  calc
    |(∑ i ∈ Iplus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)) +
        ∑ i ∈ Iminus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)| / (Wp + Wm)
        ≤ (|∑ i ∈ Iplus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)| +
            |∑ i ∈ Iminus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)|) / (Wp + Wm) :=
      div_le_div_of_nonneg_right (abs_add_le _ _) htot_pos.le
    _ = |∑ i ∈ Iplus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)| / (Wp + Wm) +
          |∑ i ∈ Iminus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)| / (Wp + Wm) :=
      add_div _ _ _
    _ ≤ |∑ i ∈ Iplus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)| / (Wp + Wm) +
          (Wm / Wp) * M_jump :=
      add_le_add_right hminus_div_le _

/-- Equivalence between the smooth-side numerator bound and `ω⁺(x) * |f̄⁺(x) - fPlusVal|` when
`0 < W⁺(x)` and `0 < W⁺(x) + W⁻(x)`. -/
theorem smooth_side_contribution_eq {Iplus Iminus : Finset ι} {node : ι → E} {y : ι → ℝ}
    {φ : ℝ → ℝ} {ε_node : ι → ℝ} {x : E} {fPlusVal : ℝ}
    (hplus : 0 < sideWeightSum Iplus node φ ε_node x)
    (htot : 0 < sideWeightSum Iplus node φ ε_node x + sideWeightSum Iminus node φ ε_node x) :
    |∑ i ∈ Iplus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)| /
        (sideWeightSum Iplus node φ ε_node x + sideWeightSum Iminus node φ ε_node x) =
      sideWeightFrac Iplus Iminus Iplus node φ ε_node x *
        |sideWeightedAvg Iplus node y φ ε_node x - fPlusVal| := by
  set Wp := sideWeightSum Iplus node φ ε_node x
  set Wm := sideWeightSum Iminus node φ ε_node x
  have hsum : (∑ i ∈ Iplus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)) =
      Wp * (sideWeightedAvg Iplus node y φ ε_node x - fPlusVal) := by
    have hmul : fPlusVal * Wp = ∑ i ∈ Iplus, φ (ε_node i * ‖x - node i‖) * fPlusVal := by
      rw [show Wp = sideWeightSum Iplus node φ ε_node x from rfl, sideWeightSum_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hsub : (∑ i ∈ Iplus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)) =
        (∑ i ∈ Iplus, φ (ε_node i * ‖x - node i‖) * y i) - fPlusVal * Wp := by
      rw [hmul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsub, sideWeightedAvg_def]
    change _ = Wp * ((∑ i ∈ Iplus, φ (ε_node i * ‖x - node i‖) * y i) / Wp - fPlusVal)
    field_simp [hplus.ne']
  rw [hsum, abs_mul, abs_of_pos hplus, sideWeightFrac_def]
  change (Wp * |sideWeightedAvg Iplus node y φ ε_node x - fPlusVal|) / (Wp + Wm) =
    (Wp / (Wp + Wm)) * |sideWeightedAvg Iplus node y φ ε_node x - fPlusVal|
  field_simp [htot.ne']

end SideDecomposed

/-! ### 3. Elementary Weight and Denominator Bounds `(B1)`–`(B3)` -/

section ElementaryBounds

variable {ι E : Type*} [NormedAddCommGroup E]

/-- Near-belt exponential prefactor `A = |I_near| * C₁`. -/
noncomputable def nearBoundCoeff (Inear : Finset ι) (C₁ : ℝ) : ℝ :=
  (Inear.card : ℝ) * C₁

/-- Definitional unfolding of `AdaptiveShepard.nearBoundCoeff`. -/
theorem nearBoundCoeff_def (Inear : Finset ι) (C₁ : ℝ) :
    nearBoundCoeff Inear C₁ = (Inear.card : ℝ) * C₁ :=
  rfl

/-- Nonnegativity of `nearBoundCoeff` when `0 ≤ C₁`. -/
theorem nearBoundCoeff_nonneg (Inear : Finset ι) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    0 ≤ nearBoundCoeff Inear C₁ :=
  mul_nonneg (Nat.cast_nonneg _) hC₁

/-- Distance-independent far-side weight bound
`B_far = |I_far| * C₁ * exp (-C₂ * ((ε / (1 + c)) * R) ^ p)`. -/
noncomputable def farFloorWeight (Ifar : Finset ι) (C₁ C₂ p ε c R : ℝ) : ℝ :=
  (Ifar.card : ℝ) * C₁ * Real.exp (-C₂ * ((ε / (1 + c)) * R) ^ p)

/-- Definitional unfolding of `AdaptiveShepard.farFloorWeight`. -/
theorem farFloorWeight_def (Ifar : Finset ι) (C₁ C₂ p ε c R : ℝ) :
    farFloorWeight Ifar C₁ C₂ p ε c R =
      (Ifar.card : ℝ) * C₁ * Real.exp (-C₂ * ((ε / (1 + c)) * R) ^ p) :=
  rfl

/-- Nonnegativity of `farFloorWeight` when `0 ≤ C₁`. -/
theorem farFloorWeight_nonneg (Ifar : Finset ι) {C₁ C₂ p ε c R : ℝ} (hC₁ : 0 ≤ C₁) :
    0 ≤ farFloorWeight Ifar C₁ C₂ p ε c R :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁) (Real.exp_pos _).le

private lemma sideWeightSum_le_expDecayBound {Iside : Finset ι} {node : ι → E} {φ : ℝ → ℝ}
    {ε_node : ι → ℝ} {x : E} {C₁ C₂ p η d : ℝ}
    (hφ : ExpDecayBound φ C₁ C₂ p) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hε : ∀ i ∈ Iside, η ≤ ε_node i) (hdist : ∀ i ∈ Iside, d ≤ ‖x - node i‖) :
    sideWeightSum Iside node φ ε_node x ≤
      (Iside.card : ℝ) * C₁ * Real.exp (-C₂ * (η * d) ^ p) := by
  have hanti : AntitoneOn φ (Set.Ici 0) := ((ExpDecayBound_def φ C₁ C₂ p).mp hφ).2.2.2.1
  rw [sideWeightSum_def]
  calc
    ∑ i ∈ Iside, φ (ε_node i * ‖x - node i‖)
        ≤ ∑ _ ∈ Iside, C₁ * Real.exp (-C₂ * (η * d) ^ p) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hηd : 0 ≤ η * d := mul_nonneg hη hd
          have hle : η * d ≤ ε_node i * ‖x - node i‖ :=
            mul_le_mul (hε i hi) (hdist i hi) hd (hη.trans (hε i hi))
          exact (hanti hηd (hηd.trans hle) hle).trans (hφ.apply_mul hη hd)
    _ = (Iside.card : ℝ) * C₁ * Real.exp (-C₂ * (η * d) ^ p) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Exponential upper bound on near wrong-side weights: under `ExpDecayBound φ C₁ C₂ p`, if every
near wrong-side node satisfies `η ≤ ε_node i` and `d ≤ ‖x - node i‖`, then
`W⁻_near(x) ≤ nearBoundCoeff I_near C₁ * exp (-C₂ * (η * d) ^ p)`. -/
theorem bound_B1_near {Iminus : Finset ι} {node : ι → E} {Sigma : Set E} {R : ℝ}
    {φ : ℝ → ℝ} {ε_node : ι → ℝ} {x : E} {C₁ C₂ p η d : ℝ}
    (hφ : ExpDecayBound φ C₁ C₂ p) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hε : ∀ i ∈ nearWrongNodes Iminus node Sigma R, η ≤ ε_node i)
    (hdist : ∀ i ∈ nearWrongNodes Iminus node Sigma R, d ≤ ‖x - node i‖) :
    sideWeightSum (nearWrongNodes Iminus node Sigma R) node φ ε_node x ≤
      nearBoundCoeff (nearWrongNodes Iminus node Sigma R) C₁ * Real.exp (-C₂ * (η * d) ^ p) := by
  rw [nearBoundCoeff_def]
  exact sideWeightSum_le_expDecayBound hφ hη hd hε hdist

/-- Uniform upper bound on far wrong-side weights: under `ExpDecayBound φ C₁ C₂ p`, `0 < c`,
`0 ≤ ε`, `0 ≤ R`, if every far wrong-side node satisfies `ε / (1 + c) ≤ ε_node i` and
`R ≤ ‖x - node i‖`, then `W⁻_far(x) ≤ farFloorWeight I_far C₁ C₂ p ε c R`. -/
theorem bound_B2_far {Iminus : Finset ι} {node : ι → E} {Sigma : Set E} {R : ℝ}
    {φ : ℝ → ℝ} {ε_node : ι → ℝ} {x : E} {C₁ C₂ p ε c : ℝ}
    (hφ : ExpDecayBound φ C₁ C₂ p) (hc : 0 < c) (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hε_far : ∀ i ∈ farWrongNodes Iminus node Sigma R, ε / (1 + c) ≤ ε_node i)
    (hdist : ∀ i ∈ farWrongNodes Iminus node Sigma R, R ≤ ‖x - node i‖) :
    sideWeightSum (farWrongNodes Iminus node Sigma R) node φ ε_node x ≤
      farFloorWeight (farWrongNodes Iminus node Sigma R) C₁ C₂ p ε c R := by
  rw [farFloorWeight_def]
  exact sideWeightSum_le_expDecayBound hφ (div_nonneg hε (by linarith)) hR hε_far hdist

/-- Specialization of the uniform far wrong-side weight bound to
`ε_node i = adaptiveShape ε c C t (I_val i)`, using `le_adaptiveShape` to supply the uniform lower
bound `ε / (1 + c) ≤ ε_node i`. -/
theorem bound_B2_far_of_adaptiveShape {Iminus : Finset ι} {node : ι → E} {Sigma : Set E}
    {R : ℝ} {φ : ℝ → ℝ} {I_val : ι → ℝ} {x : E} {C₁ C₂ p ε c C t : ℝ}
    (hφ : ExpDecayBound φ C₁ C₂ p) (hc : 0 < c) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hI : ∀ i ∈ farWrongNodes Iminus node Sigma R, 0 ≤ I_val i)
    (hdist : ∀ i ∈ farWrongNodes Iminus node Sigma R, R ≤ ‖x - node i‖) :
    sideWeightSum (farWrongNodes Iminus node Sigma R) node φ
        (fun i ↦ adaptiveShape ε c C t (I_val i)) x ≤
      farFloorWeight (farWrongNodes Iminus node Sigma R) C₁ C₂ p ε c R :=
  bound_B2_far hφ hc hε hR (fun i hi ↦ le_adaptiveShape hε hc hC (hI i hi)) hdist

/-- Pointwise plus-side denominator lower bound at a specified nearest plus-side node
`j_star ∈ Iplus`. -/
theorem bound_B3_plus_den_of_eq {Iplus : Finset ι} {node : ι → E} {φ : ℝ → ℝ}
    {ε_node : ι → ℝ} {x : E} {j_star : ι} (hj : j_star ∈ Iplus)
    (hdist : ‖x - node j_star‖ = localPlusDist Iplus node x)
    (hnonneg : ∀ i ∈ Iplus, 0 ≤ φ (ε_node i * ‖x - node i‖)) :
    φ (ε_node j_star * localPlusDist Iplus node x) ≤
      sideWeightSum Iplus node φ ε_node x := by
  rw [← hdist, sideWeightSum_def]
  exact Finset.single_le_sum hnonneg hj

/-- Existential plus-side denominator lower bound: for nonempty `Iplus` and nonnegative plus-side
weights, some nearest node `j_star ∈ Iplus` attains `localPlusDist Iplus node x` and satisfies
`φ (ε_node j_star * localPlusDist Iplus node x) ≤ W⁺(x)`. -/
theorem bound_B3_plus_den {Iplus : Finset ι} (hI : Iplus.Nonempty) (node : ι → E)
    (φ : ℝ → ℝ) (ε_node : ι → ℝ) (x : E)
    (hnonneg : ∀ i ∈ Iplus, 0 ≤ φ (ε_node i * ‖x - node i‖)) :
    ∃ j_star ∈ Iplus, ‖x - node j_star‖ = localPlusDist Iplus node x ∧
      φ (ε_node j_star * localPlusDist Iplus node x) ≤
        sideWeightSum Iplus node φ ε_node x := by
  obtain ⟨j_star, hj, hdist⟩ := exists_eq_localPlusDist hI node x
  exact ⟨j_star, hj, hdist, bound_B3_plus_den_of_eq hj hdist hnonneg⟩

/-- Constant-parameter plus-side denominator lower bound: for nonempty `Iplus` and nonnegative
constant-`ε` weights,
`φ (ε * localPlusDist Iplus node x) ≤ sideWeightSum Iplus node φ (fun _ ↦ ε) x`. -/
theorem bound_B3_plus_den_const {Iplus : Finset ι} (hI : Iplus.Nonempty) (node : ι → E)
    (φ : ℝ → ℝ) (ε : ℝ) (x : E)
    (hnonneg : ∀ i ∈ Iplus, 0 ≤ φ (ε * ‖x - node i‖)) :
    φ (ε * localPlusDist Iplus node x) ≤ sideWeightSum Iplus node φ (fun _ ↦ ε) x := by
  obtain ⟨_, _, _, hle⟩ := bound_B3_plus_den hI node φ (fun _ ↦ ε) x hnonneg
  exact hle

end ElementaryBounds

/-! ### 4. Error Floors, Smearing Thresholds, Belt Width Bounds, and Refinements -/

section ThresholdsAndBelt

/-- Distance-independent far-side error floor `δ_far = (M_jump / φ_den) * B_far`. -/
noncomputable def farErrorFloor (M_jump B_far φ_den : ℝ) : ℝ :=
  (M_jump / φ_den) * B_far

/-- Definitional unfolding of `AdaptiveShepard.farErrorFloor`. -/
theorem farErrorFloor_def (M_jump B_far φ_den : ℝ) :
    farErrorFloor M_jump B_far φ_den = (M_jump / φ_den) * B_far :=
  rfl

/-- Unclamped smearing distance threshold
`d_⋆^{raw} = (1 / η) * ((1 / C₂) * log (A * M_jump / (δ * φ_den - M_jump * B_far))) ^ (1 / p)`. -/
noncomputable def smearingThresholdRaw (A M_jump δ φ_den B_far C₂ p η : ℝ) : ℝ :=
  (1 / η) * ((1 / C₂) * Real.log (A * M_jump / (δ * φ_den - M_jump * B_far))) ^ (1 / p)

/-- Definitional unfolding of `AdaptiveShepard.smearingThresholdRaw`. -/
theorem smearingThresholdRaw_def (A M_jump δ φ_den B_far C₂ p η : ℝ) :
    smearingThresholdRaw A M_jump δ φ_den B_far C₂ p η =
      (1 / η) * ((1 / C₂) * Real.log (A * M_jump / (δ * φ_den - M_jump * B_far))) ^ (1 / p) :=
  rfl

/-- Clamped nonnegative smearing distance threshold
`d_⋆ = (1 / η) * ((1 / C₂) * max 0 (log (A * M_jump / (δ * φ_den - M_jump * B_far)))) ^ (1 / p)`.
-/
noncomputable def smearingThreshold (A M_jump δ φ_den B_far C₂ p η : ℝ) : ℝ :=
  (1 / η) *
    ((1 / C₂) * max 0 (Real.log (A * M_jump / (δ * φ_den - M_jump * B_far)))) ^ (1 / p)

/-- Definitional unfolding of `AdaptiveShepard.smearingThreshold`. -/
theorem smearingThreshold_def (A M_jump δ φ_den B_far C₂ p η : ℝ) :
    smearingThreshold A M_jump δ φ_den B_far C₂ p η =
      (1 / η) *
        ((1 / C₂) * max 0 (Real.log (A * M_jump / (δ * φ_den - M_jump * B_far)))) ^ (1 / p) :=
  rfl

/-- `smearingThreshold` is nonnegative whenever `0 ≤ C₂` and `0 ≤ η`. -/
theorem smearingThreshold_nonneg {A M_jump δ φ_den B_far C₂ p η : ℝ} (hC₂ : 0 ≤ C₂)
    (hη : 0 ≤ η) :
    0 ≤ smearingThreshold A M_jump δ φ_den B_far C₂ p η := by
  rw [smearingThreshold_def]
  positivity

/-- When `0 < δ * φ_den - M_jump * B_far ≤ A * M_jump`, the logarithm is nonnegative, so
`smearingThreshold` coincides with `smearingThresholdRaw`. -/
theorem smearingThreshold_eq_raw_of_le {A M_jump δ φ_den B_far C₂ p η : ℝ}
    (hpos : 0 < δ * φ_den - M_jump * B_far)
    (hle : δ * φ_den - M_jump * B_far ≤ A * M_jump) :
    smearingThreshold A M_jump δ φ_den B_far C₂ p η =
      smearingThresholdRaw A M_jump δ φ_den B_far C₂ p η := by
  rw [smearingThreshold_def, smearingThresholdRaw_def]
  rw [max_eq_right (Real.log_nonneg ((one_le_div hpos).mpr hle))]

private lemma error_le_of_far_bound_smearingThreshold_le {ι E : Type*} [NormedAddCommGroup E]
    [DecidableEq ι] {Iplus Iminus : Finset ι} (hdisj : Disjoint Iplus Iminus)
    {node : ι → E} {y : ι → ℝ} {φ : ℝ → ℝ} {ε_node : ι → ℝ} {x : E} {fPlusVal : ℝ}
    {Sigma : Set E} {R C₁ C₂ p η d M_jump δ φ_den δ_smooth B_far : ℝ}
    (hφ : ExpDecayBound φ C₁ C₂ p) (hφ_nonneg : ∀ r, 0 ≤ r → 0 ≤ φ r)
    (hM : 0 ≤ M_jump) (hjump : ∀ i ∈ Iminus, |y i - fPlusVal| ≤ M_jump)
    (hφ_den_pos : 0 < φ_den) (hφ_den_le : φ_den ≤ sideWeightSum Iplus node φ ε_node x)
    (hfar_le : sideWeightSum (farWrongNodes Iminus node Sigma R) node φ ε_node x ≤ B_far)
    (hRδ : farErrorFloor M_jump B_far φ_den + δ_smooth < δ)
    (hsmooth :
      |∑ i ∈ Iplus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)| /
          (sideWeightSum Iplus node φ ε_node x + sideWeightSum Iminus node φ ε_node x) ≤
        δ_smooth)
    (hη : 0 < η) (hd : 0 ≤ d) (hε_nonneg : ∀ i ∈ Iminus, 0 ≤ ε_node i)
    (hnear_eps : ∀ i ∈ nearWrongNodes Iminus node Sigma R, η ≤ ε_node i)
    (hnear_dist : ∀ i ∈ nearWrongNodes Iminus node Sigma R, d ≤ ‖x - node i‖)
    (hdist_ge :
      smearingThreshold (nearBoundCoeff (nearWrongNodes Iminus node Sigma R) C₁) M_jump
          (δ - δ_smooth) φ_den B_far C₂ p η ≤
        d) :
    |adaptiveShepardInterp (Iplus ∪ Iminus) node y φ ε_node x - fPlusVal| ≤ δ := by
  have hWp_pos : 0 < sideWeightSum Iplus node φ ε_node x := hφ_den_pos.trans_le hφ_den_le
  have hw_minus : ∀ i ∈ Iminus, 0 ≤ φ (ε_node i * ‖x - node i‖) := fun i hi ↦
    hφ_nonneg _ (mul_nonneg (hε_nonneg i hi) (norm_nonneg _))
  have herr := error_abs_le_of_side_bounds hdisj hWp_pos hw_minus hjump
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hfloor0 : farErrorFloor 0 B_far φ_den = 0 := by simp [farErrorFloor_def]
    linarith [herr, hfloor0, hRδ]
  · have hWm_nonneg : 0 ≤ sideWeightSum Iminus node φ ε_node x := sideWeightSum_nonneg hw_minus
    have hMφ_nonneg : 0 ≤ M_jump / φ_den := div_nonneg hM_pos.le hφ_den_pos.le
    have hleak_le :
        (sideWeightSum Iminus node φ ε_node x / sideWeightSum Iplus node φ ε_node x) * M_jump ≤
          (M_jump / φ_den) *
            (sideWeightSum (nearWrongNodes Iminus node Sigma R) node φ ε_node x +
              sideWeightSum (farWrongNodes Iminus node Sigma R) node φ ε_node x) := by
      rw [sideWeightSum_near_add_far]
      have hdiv := div_le_div_of_nonneg_left hWm_nonneg hφ_den_pos hφ_den_le
      exact (mul_le_mul_of_nonneg_right hdiv hM_pos.le).trans_eq (by ring)
    have hfar_term :
        (M_jump / φ_den) * sideWeightSum (farWrongNodes Iminus node Sigma R) node φ ε_node x ≤
          farErrorFloor M_jump B_far φ_den := by
      rw [farErrorFloor_def]
      exact mul_le_mul_of_nonneg_left hfar_le hMφ_nonneg
    rcases (nearWrongNodes Iminus node Sigma R).eq_empty_or_nonempty with hne_empty | hne_near
    · have hnear0 :
          sideWeightSum (nearWrongNodes Iminus node Sigma R) node φ ε_node x = 0 := by
        rw [hne_empty, sideWeightSum_empty]
      rw [hnear0, zero_add] at hleak_le
      linarith [herr, hleak_le, hfar_term]
    · have hφ' := (ExpDecayBound_def φ C₁ C₂ p).mp hφ
      have hC₁ : 0 < C₁ := hφ'.1
      have hC₂ : 0 < C₂ := hφ'.2.1
      have hp_pos : 0 < p := zero_lt_one.trans_le hφ'.2.2.1
      set A := nearBoundCoeff (nearWrongNodes Iminus node Sigma R) C₁
      have hA_pos : 0 < A := by
        rw [show A = nearBoundCoeff (nearWrongNodes Iminus node Sigma R) C₁ from rfl,
          nearBoundCoeff_def]
        exact mul_pos (Nat.cast_pos.mpr hne_near.card_pos) hC₁
      set Γ := (δ - δ_smooth) * φ_den - M_jump * B_far
      have hΓ_pos : 0 < Γ := by
        rw [farErrorFloor_def] at hRδ
        have hmul := mul_lt_mul_of_pos_right hRδ hφ_den_pos
        have heq : ((M_jump / φ_den) * B_far + δ_smooth) * φ_den =
            M_jump * B_far + δ_smooth * φ_den := by
          field_simp [hφ_den_pos.ne']
        linarith
      rw [smearingThreshold_def] at hdist_ge
      have hstep1 : ((1 / C₂) * max 0 (Real.log (A * M_jump / Γ))) ^ (1 / p) ≤ η * d := by
        have hmul := mul_le_mul_of_nonneg_left hdist_ge hη.le
        have heq : η * ((1 / η) * ((1 / C₂) * max 0 (Real.log (A * M_jump / Γ))) ^ (1 / p)) =
            ((1 / C₂) * max 0 (Real.log (A * M_jump / Γ))) ^ (1 / p) := by
          field_simp [hη.ne']
        exact heq ▸ hmul
      have hpow_le : (1 / C₂) * max 0 (Real.log (A * M_jump / Γ)) ≤ (η * d) ^ p := by
        have hbase : 0 ≤ (1 / C₂) * max 0 (Real.log (A * M_jump / Γ)) :=
          mul_nonneg (one_div_nonneg.mpr hC₂.le) (le_max_left _ _)
        have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hstep1 hp_pos.le
        rwa [← Real.rpow_mul hbase, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hrpow
      have hlog_le : Real.log (A * M_jump / Γ) ≤ C₂ * (η * d) ^ p := by
        have hmul := mul_le_mul_of_nonneg_left hpow_le hC₂.le
        have heq : C₂ * ((1 / C₂) * max 0 (Real.log (A * M_jump / Γ))) =
            max 0 (Real.log (A * M_jump / Γ)) := by field_simp [hC₂.ne']
        rw [heq] at hmul
        exact (le_max_right _ _).trans hmul
      have hexp_le : Real.exp (-C₂ * (η * d) ^ p) ≤ Γ / (A * M_jump) := by
        have hneg : -C₂ * (η * d) ^ p ≤ Real.log (Γ / (A * M_jump)) := by
          rw [← inv_div, Real.log_inv]
          linarith
        exact (Real.exp_le_exp.mpr hneg).trans_eq
          (Real.exp_log (div_pos hΓ_pos (mul_pos hA_pos hM_pos)))
      have hnear_le :
          sideWeightSum (nearWrongNodes Iminus node Sigma R) node φ ε_node x ≤ Γ / M_jump := by
        calc
          sideWeightSum (nearWrongNodes Iminus node Sigma R) node φ ε_node x
              ≤ A * Real.exp (-C₂ * (η * d) ^ p) :=
            bound_B1_near hφ hη.le hd hnear_eps hnear_dist
          _ ≤ A * (Γ / (A * M_jump)) := mul_le_mul_of_nonneg_left hexp_le hA_pos.le
          _ = Γ / M_jump := by field_simp [hA_pos.ne', hM_pos.ne']
      have hnear_term :
          (M_jump / φ_den) *
              sideWeightSum (nearWrongNodes Iminus node Sigma R) node φ ε_node x ≤
            δ - δ_smooth - farErrorFloor M_jump B_far φ_den := by
        calc
          (M_jump / φ_den) *
              sideWeightSum (nearWrongNodes Iminus node Sigma R) node φ ε_node x
              ≤ (M_jump / φ_den) * (Γ / M_jump) := mul_le_mul_of_nonneg_left hnear_le hMφ_nonneg
          _ = δ - δ_smooth - farErrorFloor M_jump B_far φ_den := by
            rw [farErrorFloor_def]
            change (M_jump / φ_den) * (((δ - δ_smooth) * φ_den - M_jump * B_far) / M_jump) = _
            field_simp [hφ_den_pos.ne', hM_pos.ne']
      have hsum_term :
          (M_jump / φ_den) *
              (sideWeightSum (nearWrongNodes Iminus node Sigma R) node φ ε_node x +
                sideWeightSum (farWrongNodes Iminus node Sigma R) node φ ε_node x) ≤
            δ - δ_smooth := by
        rw [mul_add]
        linarith [hnear_term, hfar_term]
      linarith

/-- Repaired local smearing-belt error theorem: if the far-side floor plus smooth-side
contribution lies strictly below `δ`, the near/far node distances are bounded below by `d` and `R`,
the near/far shape parameters satisfy `η ≤ ε_node i` and `ε / (1 + c) ≤ ε_node i`, and
`smearingThreshold A M_jump (δ - δ_smooth) φ_den B_far C₂ p η ≤ d`, then
`|adaptiveShepardInterp (Iplus ∪ Iminus) node y φ ε_node x - fPlusVal| ≤ δ`. -/
theorem error_le_of_smearingThreshold_le {ι E : Type*} [NormedAddCommGroup E] [DecidableEq ι]
    {Iplus Iminus : Finset ι} (hdisj : Disjoint Iplus Iminus) {node : ι → E} {y : ι → ℝ}
    {φ : ℝ → ℝ} {ε_node : ι → ℝ} {x : E} {fPlusVal : ℝ} {Sigma : Set E}
    {R C₁ C₂ p ε c η d M_jump δ φ_den δ_smooth : ℝ}
    (hφ : ExpDecayBound φ C₁ C₂ p) (hφ_nonneg : ∀ r, 0 ≤ r → 0 ≤ φ r)
    (hc : 0 < c) (hε : 0 ≤ ε) (hR : 0 ≤ R) (hη : 0 < η) (hd : 0 ≤ d)
    (hM : 0 ≤ M_jump) (hjump : ∀ i ∈ Iminus, |y i - fPlusVal| ≤ M_jump)
    (hφ_den_pos : 0 < φ_den) (hφ_den_le : φ_den ≤ sideWeightSum Iplus node φ ε_node x)
    (hRδ :
      farErrorFloor M_jump (farFloorWeight (farWrongNodes Iminus node Sigma R) C₁ C₂ p ε c R)
          φ_den + δ_smooth < δ)
    (hsmooth :
      |∑ i ∈ Iplus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)| /
          (sideWeightSum Iplus node φ ε_node x + sideWeightSum Iminus node φ ε_node x) ≤
        δ_smooth)
    (hnear_eps : ∀ i ∈ nearWrongNodes Iminus node Sigma R, η ≤ ε_node i)
    (hnear_dist : ∀ i ∈ nearWrongNodes Iminus node Sigma R, d ≤ ‖x - node i‖)
    (hfar_eps : ∀ i ∈ farWrongNodes Iminus node Sigma R, ε / (1 + c) ≤ ε_node i)
    (hfar_dist : ∀ i ∈ farWrongNodes Iminus node Sigma R, R ≤ ‖x - node i‖)
    (hdist_ge :
      smearingThreshold (nearBoundCoeff (nearWrongNodes Iminus node Sigma R) C₁) M_jump
          (δ - δ_smooth) φ_den
          (farFloorWeight (farWrongNodes Iminus node Sigma R) C₁ C₂ p ε c R) C₂ p η ≤
        d) :
    |adaptiveShepardInterp (Iplus ∪ Iminus) node y φ ε_node x - fPlusVal| ≤ δ := by
  have hε_nonneg : ∀ i ∈ Iminus, 0 ≤ ε_node i := fun i hi ↦ by
    rcases Finset.mem_union.mp (nearWrongNodes_union_farWrongNodes Iminus node Sigma R ▸ hi) with
      hiN | hiF
    · exact hη.le.trans (hnear_eps i hiN)
    · exact (div_nonneg hε (by linarith)).trans (hfar_eps i hiF)
  exact error_le_of_far_bound_smearingThreshold_le hdisj hφ hφ_nonneg hM hjump hφ_den_pos
    hφ_den_le (bound_B2_far hφ hc hε hR hfar_eps hfar_dist) hRδ hsmooth hη hd hε_nonneg
    hnear_eps hnear_dist hdist_ge

/-- Specialization of the repaired local error theorem to classical Shepard interpolation
(`ε_node := fun _ ↦ ε`, `η = ε`, `φ_den = φ (ε * localPlusDist Iplus node x)`). -/
theorem classicalShepard_error_le_of_threshold {ι E : Type*} [NormedAddCommGroup E] [DecidableEq ι]
    {Iplus Iminus : Finset ι} (hdisj : Disjoint Iplus Iminus) (hIplus : Iplus.Nonempty)
    {node : ι → E} {y : ι → ℝ} {φ : ℝ → ℝ} {x : E} {fPlusVal : ℝ} {Sigma : Set E}
    {R C₁ C₂ p ε c d M_jump δ δ_smooth : ℝ}
    (hφ : ExpDecayBound φ C₁ C₂ p) (hφ_nonneg : ∀ r, 0 ≤ r → 0 ≤ φ r)
    (hc : 0 < c) (hε : 0 < ε) (hR : 0 ≤ R) (hd : 0 ≤ d)
    (hM : 0 ≤ M_jump) (hjump : ∀ i ∈ Iminus, |y i - fPlusVal| ≤ M_jump)
    (hφ_den_pos : 0 < φ (ε * localPlusDist Iplus node x))
    (hRδ :
      farErrorFloor M_jump (farFloorWeight (farWrongNodes Iminus node Sigma R) C₁ C₂ p ε c R)
          (φ (ε * localPlusDist Iplus node x)) + δ_smooth < δ)
    (hsmooth :
      |∑ i ∈ Iplus, φ (ε * ‖x - node i‖) * (y i - fPlusVal)| /
          (sideWeightSum Iplus node φ (fun _ ↦ ε) x +
            sideWeightSum Iminus node φ (fun _ ↦ ε) x) ≤ δ_smooth)
    (hnear_dist : ∀ i ∈ nearWrongNodes Iminus node Sigma R, d ≤ ‖x - node i‖)
    (hfar_dist : ∀ i ∈ farWrongNodes Iminus node Sigma R, R ≤ ‖x - node i‖)
    (hdist_ge :
      smearingThreshold (nearBoundCoeff (nearWrongNodes Iminus node Sigma R) C₁) M_jump
          (δ - δ_smooth) (φ (ε * localPlusDist Iplus node x))
          (farFloorWeight (farWrongNodes Iminus node Sigma R) C₁ C₂ p ε c R) C₂ p ε ≤
        d) :
    |classicalShepardInterp (Iplus ∪ Iminus) node y φ ε x - fPlusVal| ≤ δ := by
  rw [classicalShepardInterp_eq_adaptiveShepardInterp]
  have hB3 := bound_B3_plus_den_const hIplus node φ ε x fun i _ ↦
    hφ_nonneg _ (mul_nonneg hε.le (norm_nonneg _))
  exact error_le_of_smearingThreshold_le hdisj hφ hφ_nonneg hc hε.le hR hε hd hM hjump
    hφ_den_pos hB3 hRδ hsmooth (fun _ _ ↦ le_rfl) hnear_dist
    (fun _ _ ↦ div_le_self hε.le (by linarith)) hfar_dist hdist_ge

/-- Specialization of the repaired local error theorem to adaptive Shepard interpolation with
`ε_node i = adaptiveShape ε c C t (I_val i)` and continuous separator `Sigma = {z | F z = 0}`,
supplying near/far distances via `add_interfaceDist_le_norm_sub_of_continuous_sep` and adaptive
shape bounds via `le_adaptiveShape` and `mul_le_adaptiveShape_of_log_le`. -/
theorem adaptiveShepard_error_le_of_continuous_sep {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [DecidableEq ι] {Iplus Iminus : Finset ι} (hdisj : Disjoint Iplus Iminus)
    {node : ι → E} {y : ι → ℝ} {φ : ℝ → ℝ} {I_val : ι → ℝ} {x : E} {fPlusVal : ℝ}
    {F : E → ℝ} (hF : Continuous F) {R C₁ C₂ p ε c C t κ M_jump δ δ_smooth : ℝ}
    {j_star : ι} (hj_star : j_star ∈ Iplus)
    (hj_dist : ‖x - node j_star‖ = localPlusDist Iplus node x)
    (hφ : ExpDecayBound φ C₁ C₂ p) (hφ_nonneg : ∀ r, 0 ≤ r → 0 ≤ φ r)
    (hc : 0 < c) (hcκ : c < κ⁻¹) (hε : 0 < ε) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hFx : 0 ≤ F x) (hFminus : ∀ i ∈ Iminus, F (node i) < 0)
    (hI_nonneg : ∀ i ∈ Iminus, 0 ≤ I_val i)
    (htrig :
      ∀ i ∈ nearWrongNodes Iminus node {z | F z = 0} R,
        Real.log (1 / (κ⁻¹ - c)) ≤ (C * I_val i) ^ t)
    (hM : 0 ≤ M_jump) (hjump : ∀ i ∈ Iminus, |y i - fPlusVal| ≤ M_jump)
    (hφ_den_pos :
      0 < φ (adaptiveShape ε c C t (I_val j_star) * localPlusDist Iplus node x))
    (hRδ :
      farErrorFloor M_jump
            (farFloorWeight (farWrongNodes Iminus node {z | F z = 0} R) C₁ C₂ p ε c R)
            (φ (adaptiveShape ε c C t (I_val j_star) * localPlusDist Iplus node x)) +
          δ_smooth < δ)
    (hsmooth :
      |∑ i ∈ Iplus,
            φ (adaptiveShape ε c C t (I_val i) * ‖x - node i‖) * (y i - fPlusVal)| /
          (sideWeightSum Iplus node φ (fun i ↦ adaptiveShape ε c C t (I_val i)) x +
            sideWeightSum Iminus node φ (fun i ↦ adaptiveShape ε c C t (I_val i)) x) ≤
        δ_smooth)
    (hdist_ge :
      smearingThreshold (nearBoundCoeff (nearWrongNodes Iminus node {z | F z = 0} R) C₁)
          M_jump (δ - δ_smooth)
          (φ (adaptiveShape ε c C t (I_val j_star) * localPlusDist Iplus node x))
          (farFloorWeight (farWrongNodes Iminus node {z | F z = 0} R) C₁ C₂ p ε c R)
          C₂ p (κ * ε) ≤
        interfaceDist {z | F z = 0} x) :
    |adaptiveShepardInterp (Iplus ∪ Iminus) node y φ
          (fun i ↦ adaptiveShape ε c C t (I_val i)) x - fPlusVal| ≤ δ := by
  let Sigma : Set E := {z | F z = 0}
  let ε_node : ι → ℝ := fun i ↦ adaptiveShape ε c C t (I_val i)
  let φ_den : ℝ := φ (ε_node j_star * localPlusDist Iplus node x)
  have hκ_pos : 0 < κ := inv_pos.mp (hc.trans hcκ)
  have hε_plus_nonneg : ∀ i ∈ Iplus, 0 ≤ ε_node i := fun i _ ↦ by
    dsimp only [ε_node]
    rw [adaptiveShape_def]
    exact div_nonneg hε.le (add_pos hc (decayWeight_pos C t (I_val i))).le
  have hB3 : φ_den ≤ sideWeightSum Iplus node φ ε_node x :=
    bound_B3_plus_den_of_eq hj_star hj_dist fun i hi ↦
      hφ_nonneg _ (mul_nonneg (hε_plus_nonneg i hi) (norm_nonneg _))
  have hnear_eps : ∀ i ∈ nearWrongNodes Iminus node Sigma R, κ * ε ≤ ε_node i := fun i hi ↦
    mul_le_adaptiveShape_of_log_le hε.le hc hcκ (htrig i hi)
  have hfar_eps : ∀ i ∈ farWrongNodes Iminus node Sigma R, ε / (1 + c) ≤ ε_node i := fun i hi ↦
    le_adaptiveShape hε.le hc hC (hI_nonneg i (mem_farWrongNodes.mp hi).1)
  have hnear_dist :
      ∀ i ∈ nearWrongNodes Iminus node Sigma R, interfaceDist Sigma x ≤ ‖x - node i‖ :=
    fun i hi ↦ interfaceDist_le_norm_sub_of_continuous_sep hF hFx
      (hFminus i (mem_nearWrongNodes.mp hi).1).le
  have hfar_dist : ∀ i ∈ farWrongNodes Iminus node Sigma R, R ≤ ‖x - node i‖ := fun i hi ↦
    (mem_farWrongNodes.mp hi).2.le.trans (interfaceDist_right_le_norm_sub_of_continuous_sep
      hF hFx (hFminus i (mem_farWrongNodes.mp hi).1).le)
  exact error_le_of_smearingThreshold_le (Sigma := Sigma) (φ_den := φ_den) hdisj hφ hφ_nonneg
    hc hε.le hR (mul_pos hκ_pos hε) (interfaceDist_nonneg Sigma x) hM hjump hφ_den_pos hB3 hRδ
    hsmooth hnear_eps hnear_dist hfar_eps hfar_dist hdist_ge

/-- The `δ`-smearing belt of `approx` against `target` on `S`:
`{x ∈ S | δ < |approx x - target x|}`. -/
def smearingBelt {E : Type*} (S : Set E) (approx target : E → ℝ) (δ : ℝ) : Set E :=
  {x ∈ S | δ < |approx x - target x|}

/-- Definitional unfolding of `AdaptiveShepard.smearingBelt`. -/
theorem smearingBelt_def {E : Type*} (S : Set E) (approx target : E → ℝ) (δ : ℝ) :
    smearingBelt S approx target δ = {x ∈ S | δ < |approx x - target x|} :=
  rfl

/-- Membership characterization of `smearingBelt`. -/
@[simp, grind =]
theorem mem_smearingBelt {E : Type*} {S : Set E} {approx target : E → ℝ} {δ : ℝ} {x : E} :
    x ∈ smearingBelt S approx target δ ↔ x ∈ S ∧ δ < |approx x - target x| :=
  Iff.rfl

/-- Belt containment: any `x ∈ smearingBelt S approx target δ` at which `d_star ≤ interfaceDist
Sigma x → |approx x - target x| ≤ δ` must satisfy `interfaceDist Sigma x < d_star`. -/
theorem interfaceDist_lt_smearingThreshold_of_mem {E : Type*} [NormedAddCommGroup E]
    {S Sigma : Set E} {approx target : E → ℝ} {δ d_star : ℝ} {x : E}
    (hx : x ∈ smearingBelt S approx target δ)
    (himp : d_star ≤ interfaceDist Sigma x → |approx x - target x| ≤ δ) :
    interfaceDist Sigma x < d_star := by
  rw [mem_smearingBelt] at hx
  by_contra hge
  exact hx.2.not_ge (himp (not_lt.mp hge))

/-- Belt-width upper bound: if `smearingBelt S approx target δ` is nonempty and every point
`x` on the belt has a threshold `threshold x ≤ M_belt` ensuring error `≤ δ` whenever
`threshold x ≤ interfaceDist Sigma x`, then `sSup (interfaceDist Sigma '' smearingBelt ...) ≤
M_belt`. -/
theorem smearingBelt_width_le {E : Type*} [NormedAddCommGroup E] {S Sigma : Set E}
    {approx target : E → ℝ} {δ M_belt : ℝ} (hne : (smearingBelt S approx target δ).Nonempty)
    {threshold : E → ℝ}
    (himp :
      ∀ x ∈ smearingBelt S approx target δ,
        threshold x ≤ interfaceDist Sigma x → |approx x - target x| ≤ δ)
    (hle : ∀ x ∈ smearingBelt S approx target δ, threshold x ≤ M_belt) :
    sSup (interfaceDist Sigma '' smearingBelt S approx target δ) ≤ M_belt := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (interfaceDist_lt_smearingThreshold_of_mem hx (himp x hx)).le.trans (hle x hx)

/-- Exact threshold ratio identity comparing adaptive and classical distance thresholds:
`d_⋆^adap / d_⋆^const = (1 / κ) * (log_adap / log_const) ^ (1 / p)`. -/
theorem smearingThresholdRaw_adap_div_const_eq
    {A M_jump δ φ_den_adap φ_den_const B_far C₂ p κ ε : ℝ}
    (hκ : 0 < κ) (hε : 0 < ε) (hC₂ : 0 < C₂)
    (hden_adap : 0 < δ * φ_den_adap - M_jump * B_far)
    (hden_const : 0 < δ * φ_den_const - M_jump * B_far)
    (hle_adap : δ * φ_den_adap - M_jump * B_far ≤ A * M_jump)
    (hlt_const : δ * φ_den_const - M_jump * B_far < A * M_jump) :
    smearingThresholdRaw A M_jump δ φ_den_adap B_far C₂ p (κ * ε) /
        smearingThresholdRaw A M_jump δ φ_den_const B_far C₂ p ε =
      (1 / κ) *
        (Real.log (A * M_jump / (δ * φ_den_adap - M_jump * B_far)) /
          Real.log (A * M_jump / (δ * φ_den_const - M_jump * B_far))) ^ (1 / p) := by
  rw [smearingThresholdRaw_def, smearingThresholdRaw_def]
  set La := Real.log (A * M_jump / (δ * φ_den_adap - M_jump * B_far))
  set Lc := Real.log (A * M_jump / (δ * φ_den_const - M_jump * B_far))
  have hLa_nonneg : 0 ≤ La := Real.log_nonneg ((one_le_div hden_adap).mpr hle_adap)
  have hLc_pos : 0 < Lc := Real.log_pos ((one_lt_div hden_const).mpr hlt_const)
  have hfrac_rpow :
      ((1 / C₂) * La) ^ (1 / p) / ((1 / C₂) * Lc) ^ (1 / p) = (La / Lc) ^ (1 / p) := by
    rw [← Real.div_rpow (mul_nonneg (one_div_nonneg.mpr hC₂.le) hLa_nonneg)
      (mul_nonneg (one_div_nonneg.mpr hC₂.le) hLc_pos.le)]
    congr 1; field_simp [hC₂.ne']
  calc
    ((1 / (κ * ε)) * ((1 / C₂) * La) ^ (1 / p)) /
        ((1 / ε) * ((1 / C₂) * Lc) ^ (1 / p))
        = ((1 / (κ * ε)) / (1 / ε)) *
            (((1 / C₂) * La) ^ (1 / p) / ((1 / C₂) * Lc) ^ (1 / p)) := by ring
    _ = (1 / κ) * (La / Lc) ^ (1 / p) := by
      rw [hfrac_rpow]; congr 1; field_simp [hκ.ne', hε.ne']

/-- Exact clamped threshold ratio identity comparing adaptive and classical distance thresholds:
`d_⋆^adap / d_⋆^const = (1 / κ) * (log_adap / log_const) ^ (1 / p)` when
`0 < δ * φ_den_const - M_jump * B_far < A * M_jump` and
`0 < δ * φ_den_adap - M_jump * B_far ≤ A * M_jump`. -/
theorem smearingThreshold_adap_div_const_eq
    {A M_jump δ φ_den_adap φ_den_const B_far C₂ p κ ε : ℝ}
    (hκ : 0 < κ) (hε : 0 < ε) (hC₂ : 0 < C₂)
    (hden_adap : 0 < δ * φ_den_adap - M_jump * B_far)
    (hden_const : 0 < δ * φ_den_const - M_jump * B_far)
    (hle_adap : δ * φ_den_adap - M_jump * B_far ≤ A * M_jump)
    (hlt_const : δ * φ_den_const - M_jump * B_far < A * M_jump) :
    smearingThreshold A M_jump δ φ_den_adap B_far C₂ p (κ * ε) /
        smearingThreshold A M_jump δ φ_den_const B_far C₂ p ε =
      (1 / κ) *
        (Real.log (A * M_jump / (δ * φ_den_adap - M_jump * B_far)) /
          Real.log (A * M_jump / (δ * φ_den_const - M_jump * B_far))) ^ (1 / p) := by
  rw [smearingThreshold_eq_raw_of_le hden_adap hle_adap,
    smearingThreshold_eq_raw_of_le hden_const hlt_const.le]
  exact smearingThresholdRaw_adap_div_const_eq hκ hε hC₂ hden_adap hden_const hle_adap hlt_const

private lemma tendsto_smearingThresholdRaw_of_tendsto_mul {φ g : ℝ → ℝ}
    {A M_jump δ B_far C₂ p η : ℝ}
    (hφ_cont : ContinuousAt φ 0) (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hfloor : M_jump * B_far < δ * φ 0) (hlt : δ * φ 0 - M_jump * B_far < A * M_jump)
    (hC₂ : 0 < C₂) :
    Tendsto (fun h : ℝ ↦ smearingThresholdRaw A M_jump δ (φ (g h)) B_far C₂ p η)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((1 / η) *
        ((1 / C₂) * Real.log (A * M_jump / (δ * φ 0 - M_jump * B_far))) ^ (1 / p))) := by
  set Γ₀ : ℝ := δ * φ 0 - M_jump * B_far
  have hΓ₀_pos : 0 < Γ₀ := sub_pos.mpr hfloor
  have hratio0_gt : 1 < A * M_jump / Γ₀ := (one_lt_div hΓ₀_pos).mpr hlt
  have hrad0_pos : 0 < (1 / C₂) * Real.log (A * M_jump / Γ₀) :=
    mul_pos (one_div_pos.mpr hC₂) (Real.log_pos hratio0_gt)
  have hφg : Tendsto (fun h ↦ φ (g h)) (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) := hφ_cont.tendsto.comp hg
  have harg : Tendsto (fun h ↦ A * M_jump / (δ * φ (g h) - M_jump * B_far))
      (𝓝[>] (0 : ℝ)) (𝓝 (A * M_jump / Γ₀)) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.mul hφg).sub tendsto_const_nhds) hΓ₀_pos.ne'
  have hrad : Tendsto
      (fun h ↦ (1 / C₂) * Real.log (A * M_jump / (δ * φ (g h) - M_jump * B_far)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / C₂) * Real.log (A * M_jump / Γ₀))) :=
    tendsto_const_nhds.mul
      ((Real.continuousAt_log (zero_lt_one.trans hratio0_gt).ne').tendsto.comp harg)
  have hrpow : Tendsto
      (fun h ↦ ((1 / C₂) * Real.log (A * M_jump / (δ * φ (g h) - M_jump * B_far))) ^ (1 / p))
      (𝓝[>] (0 : ℝ)) (𝓝 (((1 / C₂) * Real.log (A * M_jump / Γ₀)) ^ (1 / p))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hrad0_pos.ne')).tendsto.comp hrad
  simpa only [smearingThresholdRaw_def] using tendsto_const_nhds.mul hrpow

/-- Refinement-stability limit: when `φ` is continuous at `0`, `0 < κ`, `0 < ε`, `0 < C₂`,
`M_jump * B_far < δ * φ 0 < A * M_jump + M_jump * B_far`, and `0 ≤ ε_den h ≤ M_den` eventually on
`𝓝[>] 0`, the ratio `d_⋆^{raw}(adaptive) / d_⋆^{raw}(const)` tends to `1 / κ` as `h → 0⁺`. -/
theorem tendsto_smearingThresholdRaw_ratio_nhdsWithin_zero
    {φ ε_den : ℝ → ℝ} {A M_jump δ B_far C₂ p κ ε M_den : ℝ}
    (hφ_cont : ContinuousAt φ 0) (hκ : 0 < κ) (hε : 0 < ε) (hC₂ : 0 < C₂)
    (hfloor : M_jump * B_far < δ * φ 0) (hlt : δ * φ 0 - M_jump * B_far < A * M_jump)
    (hε_den : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ ε_den h ∧ ε_den h ≤ M_den) :
    Tendsto
      (fun h : ℝ ↦
        smearingThresholdRaw A M_jump δ (φ (ε_den h * h)) B_far C₂ p (κ * ε) /
          smearingThresholdRaw A M_jump δ (φ (ε * h)) B_far C₂ p ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / κ)) := by
  have hconst_mul : Tendsto (fun h : ℝ ↦ ε * h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous fun h : ℝ ↦ ε * h := continuous_const.mul continuous_id
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hadap_mul : Tendsto (fun h : ℝ ↦ ε_den h * h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have htop : Tendsto (fun h : ℝ ↦ M_den * h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous fun h : ℝ ↦ M_den * h := continuous_const.mul continuous_id
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [hε_den, self_mem_nhdsWithin] with h ⟨h0, _⟩ hpos
      exact mul_nonneg h0 hpos.le
    · filter_upwards [hε_den, self_mem_nhdsWithin] with h ⟨_, hle⟩ hpos
      exact mul_le_mul_of_nonneg_right hle hpos.le
  have htend_adap := tendsto_smearingThresholdRaw_of_tendsto_mul (η := κ * ε) (p := p)
    hφ_cont hadap_mul hfloor hlt hC₂
  have htend_const := tendsto_smearingThresholdRaw_of_tendsto_mul (η := ε) (p := p)
    hφ_cont hconst_mul hfloor hlt hC₂
  set Γ₀ := δ * φ 0 - M_jump * B_far
  have hrad0_pos : 0 < (1 / C₂) * Real.log (A * M_jump / Γ₀) :=
    mul_pos (one_div_pos.mpr hC₂) (Real.log_pos ((one_lt_div (sub_pos.mpr hfloor)).mpr hlt))
  have hrpow0_pos : 0 < ((1 / C₂) * Real.log (A * M_jump / Γ₀)) ^ (1 / p) :=
    Real.rpow_pos_of_pos hrad0_pos _
  have hden0_ne : (1 / ε) * ((1 / C₂) * Real.log (A * M_jump / Γ₀)) ^ (1 / p) ≠ 0 :=
    mul_ne_zero (one_div_ne_zero hε.ne') hrpow0_pos.ne'
  have hlim_eq :
      ((1 / (κ * ε)) * ((1 / C₂) * Real.log (A * M_jump / Γ₀)) ^ (1 / p)) /
          ((1 / ε) * ((1 / C₂) * Real.log (A * M_jump / Γ₀)) ^ (1 / p)) = 1 / κ := by
    calc
      ((1 / (κ * ε)) * ((1 / C₂) * Real.log (A * M_jump / Γ₀)) ^ (1 / p)) /
          ((1 / ε) * ((1 / C₂) * Real.log (A * M_jump / Γ₀)) ^ (1 / p))
          = ((1 / (κ * ε)) / (1 / ε)) *
              ((((1 / C₂) * Real.log (A * M_jump / Γ₀)) ^ (1 / p)) /
                (((1 / C₂) * Real.log (A * M_jump / Γ₀)) ^ (1 / p))) := by ring
      _ = (1 / κ) * 1 := by
        rw [div_self hrpow0_pos.ne']
        congr 1
        field_simp [hκ.ne', hε.ne']
      _ = 1 / κ := mul_one _
  exact hlim_eq ▸ htend_adap.div htend_const hden0_ne

/-- Refinement-stability limit specialized to `adaptiveShape ε c C t (I_val h)`, using
`adaptiveShape_le` and positivity of `decayWeight` to verify `0 ≤ ε_den h ≤ ε / c`. -/
theorem tendsto_smearingThresholdRaw_ratio_adaptiveShape_nhdsWithin_zero
    {φ I_val : ℝ → ℝ} {A M_jump δ B_far C₂ p κ ε c C t : ℝ}
    (hφ_cont : ContinuousAt φ 0) (hc : 0 < c) (hκ : 0 < κ) (hε : 0 < ε)
    (hC₂ : 0 < C₂) (hfloor : M_jump * B_far < δ * φ 0)
    (hlt : δ * φ 0 - M_jump * B_far < A * M_jump) :
    Tendsto
      (fun h : ℝ ↦
        smearingThresholdRaw A M_jump δ (φ (adaptiveShape ε c C t (I_val h) * h)) B_far C₂ p
            (κ * ε) /
          smearingThresholdRaw A M_jump δ (φ (ε * h)) B_far C₂ p ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / κ)) := by
  refine tendsto_smearingThresholdRaw_ratio_nhdsWithin_zero (M_den := ε / c)
    hφ_cont hκ hε hC₂ hfloor hlt (Eventually.of_forall fun h ↦ ⟨?_, adaptiveShape_le hε.le hc⟩)
  rw [adaptiveShape_def]
  exact div_nonneg hε.le (add_pos hc (decayWeight_pos C t (I_val h))).le

private lemma eventually_smearingThreshold_eq_raw {φ g : ℝ → ℝ} {A M_jump δ B_far C₂ p η : ℝ}
    (hφ_cont : ContinuousAt φ 0) (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hfloor : M_jump * B_far < δ * φ 0) (hlt : δ * φ 0 - M_jump * B_far < A * M_jump) :
    (fun h : ℝ ↦ smearingThreshold A M_jump δ (φ (g h)) B_far C₂ p η) =ᶠ[𝓝[>] (0 : ℝ)]
      fun h : ℝ ↦ smearingThresholdRaw A M_jump δ (φ (g h)) B_far C₂ p η := by
  have htend : Tendsto (fun h : ℝ ↦ δ * φ (g h) - M_jump * B_far) (𝓝[>] (0 : ℝ))
      (𝓝 (δ * φ 0 - M_jump * B_far)) :=
    (tendsto_const_nhds.mul (hφ_cont.tendsto.comp hg)).sub tendsto_const_nhds
  filter_upwards [htend.eventually (lt_mem_nhds (sub_pos.mpr hfloor)),
    htend.eventually (gt_mem_nhds hlt)] with h h1 h2
  exact smearingThreshold_eq_raw_of_le h1 h2.le

/-- Refinement-stability limit for the clamped threshold `smearingThreshold`: under the same
hypotheses as `tendsto_smearingThresholdRaw_ratio_nhdsWithin_zero`, `smearingThreshold` eventually
agrees with `smearingThresholdRaw` on `𝓝[>] 0`, so their ratio tends to `1 / κ`. -/
theorem tendsto_smearingThreshold_ratio_nhdsWithin_zero
    {φ ε_den : ℝ → ℝ} {A M_jump δ B_far C₂ p κ ε M_den : ℝ}
    (hφ_cont : ContinuousAt φ 0) (hκ : 0 < κ) (hε : 0 < ε) (hC₂ : 0 < C₂)
    (hfloor : M_jump * B_far < δ * φ 0) (hlt : δ * φ 0 - M_jump * B_far < A * M_jump)
    (hε_den : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ ε_den h ∧ ε_den h ≤ M_den) :
    Tendsto
      (fun h : ℝ ↦
        smearingThreshold A M_jump δ (φ (ε_den h * h)) B_far C₂ p (κ * ε) /
          smearingThreshold A M_jump δ (φ (ε * h)) B_far C₂ p ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / κ)) := by
  have hconst_mul : Tendsto (fun h : ℝ ↦ ε * h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous fun h : ℝ ↦ ε * h := continuous_const.mul continuous_id
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hadap_mul : Tendsto (fun h : ℝ ↦ ε_den h * h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have htop : Tendsto (fun h : ℝ ↦ M_den * h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous fun h : ℝ ↦ M_den * h := continuous_const.mul continuous_id
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [hε_den, self_mem_nhdsWithin] with h ⟨h0, _⟩ hpos
      exact mul_nonneg h0 hpos.le
    · filter_upwards [hε_den, self_mem_nhdsWithin] with h ⟨_, hle⟩ hpos
      exact mul_le_mul_of_nonneg_right hle hpos.le
  have hev_adap := eventually_smearingThreshold_eq_raw (A := A) (M_jump := M_jump) (δ := δ)
    (B_far := B_far) (C₂ := C₂) (p := p) (η := κ * ε) hφ_cont hadap_mul hfloor hlt
  have hev_const := eventually_smearingThreshold_eq_raw (A := A) (M_jump := M_jump) (δ := δ)
    (B_far := B_far) (C₂ := C₂) (p := p) (η := ε) hφ_cont hconst_mul hfloor hlt
  exact (tendsto_smearingThresholdRaw_ratio_nhdsWithin_zero (p := p) hφ_cont hκ hε hC₂ hfloor hlt
    hε_den).congr' (hev_adap.div hev_const).symm

/-- Refinement-stability limit for `smearingThreshold` specialized to
`adaptiveShape ε c C t (I_val h)`. -/
theorem tendsto_smearingThreshold_ratio_adaptiveShape_nhdsWithin_zero
    {φ I_val : ℝ → ℝ} {A M_jump δ B_far C₂ p κ ε c C t : ℝ}
    (hφ_cont : ContinuousAt φ 0) (hc : 0 < c) (hκ : 0 < κ) (hε : 0 < ε)
    (hC₂ : 0 < C₂) (hfloor : M_jump * B_far < δ * φ 0)
    (hlt : δ * φ 0 - M_jump * B_far < A * M_jump) :
    Tendsto
      (fun h : ℝ ↦
        smearingThreshold A M_jump δ (φ (adaptiveShape ε c C t (I_val h) * h)) B_far C₂ p (κ * ε) /
          smearingThreshold A M_jump δ (φ (ε * h)) B_far C₂ p ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / κ)) := by
  refine tendsto_smearingThreshold_ratio_nhdsWithin_zero (M_den := ε / c)
    hφ_cont hκ hε hC₂ hfloor hlt (Eventually.of_forall fun h ↦ ⟨?_, adaptiveShape_le hε.le hc⟩)
  rw [adaptiveShape_def]
  exact div_nonneg hε.le (add_pos hc (decayWeight_pos C t (I_val h))).le

/-- Stencil disjointness from `Sigma`: if `a < interfaceDist Sigma x_node` and every point `z ∈ S`
satisfies `‖z - x_node‖ ≤ a`, then every `z ∈ S` has `0 < interfaceDist Sigma z`. -/
theorem stencil_disjoint_interface_of_lt_interfaceDist {E : Type*} [NormedAddCommGroup E]
    {Sigma : Set E} {x_node : E} {S : Set E} {a : ℝ}
    (ha : a < interfaceDist Sigma x_node) (hS : ∀ z ∈ S, ‖z - x_node‖ ≤ a)
    {z : E} (hz : z ∈ S) :
    0 < interfaceDist Sigma z := by
  have htri : interfaceDist Sigma x_node ≤ interfaceDist Sigma z + ‖z - x_node‖ := by
    rw [interfaceDist_def, interfaceDist_def, ← dist_eq_norm, dist_comm]
    exact Metric.infDist_le_infDist_add_dist
  linarith [hS z hz]

/-- Stencil sign preservation across a continuous separator: if `F x_node < 0`, `a < interfaceDist
{z | F z = 0} x_node`, and every `z ∈ S` satisfies `‖z - x_node‖ ≤ a`, then `F z < 0` for all
`z ∈ S`. -/
theorem stencil_neg_of_continuous_sep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : Continuous F) {x_node : E} {S : Set E} {a : ℝ}
    (hx : F x_node < 0) (ha : a < interfaceDist {z | F z = 0} x_node)
    (hS : ∀ z ∈ S, ‖z - x_node‖ ≤ a) {z : E} (hz : z ∈ S) :
    F z < 0 := by
  by_contra hnonneg
  have hle : interfaceDist {z | F z = 0} x_node ≤ ‖z - x_node‖ :=
    interfaceDist_right_le_norm_sub_of_continuous_sep hF (not_lt.mp hnonneg) hx.le
  linarith [hS z hz]

/-- Stencil radius guard: every `i ∈ Iminus` with a stencil crossing `{z | F z = 0}` belongs to
`nearWrongNodes Iminus node {z | F z = 0} R` whenever `∀ j ∈ Iminus, a j ≤ R` (e.g.
`R = sSup (a '' (Iminus : Set ι))`). -/
theorem mem_nearWrongNodes_of_stencil_crosses {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Iminus : Finset ι} {node : ι → E} {F : E → ℝ} (hF : Continuous F)
    {S : ι → Set E} {a : ι → ℝ} {R : ℝ} {i : ι} (hi : i ∈ Iminus)
    (hR : ∀ j ∈ Iminus, a j ≤ R) (hFi : F (node i) < 0)
    (hS : ∀ z ∈ S i, ‖z - node i‖ ≤ a i) (hcross : ∃ z ∈ S i, 0 ≤ F z) :
    i ∈ nearWrongNodes Iminus node {z | F z = 0} R := by
  rw [mem_nearWrongNodes]
  refine ⟨hi, ?_⟩
  by_contra hgt
  obtain ⟨z, hzS, hz_nonneg⟩ := hcross
  linarith [stencil_neg_of_continuous_sep hF hFi ((hR i hi).trans_lt (not_le.mp hgt)) hS hzS]

/-- Finite supremum bound for stencil radii: every `i ∈ Iminus` satisfies
`a i ≤ sSup (a '' (Iminus : Set ι))`. -/
theorem le_sSup_stencilRadius {ι : Type*} (Iminus : Finset ι) (a : ι → ℝ) {i : ι}
    (hi : i ∈ Iminus) :
    a i ≤ sSup (a '' (Iminus : Set ι)) :=
  le_csSup (Iminus.finite_toSet.image a).bddAbove (Set.mem_image_of_mem a hi)

/-- Stencil guard for far wrong-side nodes: if `∀ j ∈ Iminus, a j ≤ R` (e.g.
`R = sSup (a '' (Iminus : Set ι))`), `F (node i) < 0`, and `∀ z ∈ S i, ‖z - node i‖ ≤ a i`, then
every `i ∈ farWrongNodes Iminus node {z | F z = 0} R` has its entire stencil `S i` strictly on the
negative side `F z < 0`. -/
theorem stencil_neg_of_mem_farWrongNodes {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Iminus : Finset ι} {node : ι → E} {F : E → ℝ} (hF : Continuous F) {S : ι → Set E}
    {a : ι → ℝ} {R : ℝ} {i : ι} (hi : i ∈ farWrongNodes Iminus node {z | F z = 0} R)
    (hR : ∀ j ∈ Iminus, a j ≤ R) (hFi : F (node i) < 0)
    (hS : ∀ z ∈ S i, ‖z - node i‖ ≤ a i) {z : E} (hz : z ∈ S i) :
    F z < 0 := by
  rw [mem_farWrongNodes] at hi
  exact stencil_neg_of_continuous_sep hF hFi ((hR i hi.1).trans_lt hi.2) hS hz

/-- Compact-support vanishing of the far wrong-side weights: if `φ s = 0` for all `s ≥ ρ`,
`0 < c`, `0 < ε`, `ρ / (ε / (1 + c)) ≤ R`, and every `i ∈ farWrongNodes Iminus node Sigma R`
satisfies `R ≤ ‖x - node i‖` and `ε / (1 + c) ≤ ε_node i`, then `W⁻_far(x) = 0`. -/
theorem farWeightSum_eq_zero_of_compact_support {ι E : Type*} [NormedAddCommGroup E]
    {Iminus : Finset ι} {node : ι → E} {Sigma : Set E} {R : ℝ} {φ : ℝ → ℝ}
    {ε_node : ι → ℝ} {x : E} {ρ ε c : ℝ}
    (hsupp : ∀ s : ℝ, ρ ≤ s → φ s = 0) (hc : 0 < c) (hε : 0 < ε)
    (hR : ρ / (ε / (1 + c)) ≤ R)
    (hfar : ∀ i ∈ farWrongNodes Iminus node Sigma R,
      R ≤ ‖x - node i‖ ∧ ε / (1 + c) ≤ ε_node i) :
    sideWeightSum (farWrongNodes Iminus node Sigma R) node φ ε_node x = 0 := by
  rw [sideWeightSum_def]
  refine Finset.sum_eq_zero fun i hi ↦ hsupp _ ?_
  have hmin_pos : 0 < ε / (1 + c) := div_pos hε (by linarith)
  have hρ_le : ρ ≤ (ε / (1 + c)) * R := by rw [mul_comm]; exact (div_le_iff₀ hmin_pos).mp hR
  obtain ⟨hdist, heps⟩ := hfar i hi
  rcases le_or_gt 0 R with hR0 | hR0
  · exact hρ_le.trans ((mul_le_mul_of_nonneg_right heps hR0).trans
      (mul_le_mul_of_nonneg_left hdist (hmin_pos.le.trans heps)))
  · have hneg : (ε / (1 + c)) * R < 0 := mul_neg_of_pos_of_neg hmin_pos hR0
    have hpos : 0 ≤ ε_node i * ‖x - node i‖ := mul_nonneg (hmin_pos.le.trans heps) (norm_nonneg _)
    linarith

/-- Triangle-inequality variant of compact-support far vanishing: when `interfaceDist Sigma x ≤ d`
and `ρ / (ε / (1 + c)) ≤ R - d`, every `i ∈ farWrongNodes` automatically has `R - d ≤ ‖x - node i‖`,
yielding `W⁻_far(x) = 0`. -/
theorem farWeightSum_eq_zero_of_compact_support_sub {ι E : Type*} [NormedAddCommGroup E]
    {Iminus : Finset ι} {node : ι → E} {Sigma : Set E} {R d : ℝ} {φ : ℝ → ℝ}
    {ε_node : ι → ℝ} {x : E} {ρ ε c : ℝ}
    (hsupp : ∀ s : ℝ, ρ ≤ s → φ s = 0) (hc : 0 < c) (hε : 0 < ε)
    (hx_dist : interfaceDist Sigma x ≤ d) (hR : ρ / (ε / (1 + c)) ≤ R - d)
    (hfar_eps : ∀ i ∈ farWrongNodes Iminus node Sigma R, ε / (1 + c) ≤ ε_node i) :
    sideWeightSum (farWrongNodes Iminus node Sigma R) node φ ε_node x = 0 := by
  rw [sideWeightSum_def]
  refine Finset.sum_eq_zero fun i hi ↦ hsupp _ ?_
  have hmin_pos : 0 < ε / (1 + c) := div_pos hε (by linarith)
  have hρ_le : ρ ≤ (ε / (1 + c)) * (R - d) := by
    rw [mul_comm]; exact (div_le_iff₀ hmin_pos).mp hR
  have htri : interfaceDist Sigma (node i) ≤ interfaceDist Sigma x + ‖x - node i‖ := by
    rw [interfaceDist_def, interfaceDist_def, ← dist_eq_norm, dist_comm]
    exact Metric.infDist_le_infDist_add_dist
  have hdist : R - d ≤ ‖x - node i‖ := by linarith [(mem_farWrongNodes.mp hi).2]
  exact hρ_le.trans ((mul_le_mul_of_nonneg_left hdist hmin_pos.le).trans
    (mul_le_mul_of_nonneg_right (hfar_eps i hi) (norm_nonneg _)))

private lemma error_le_of_zero_far_bound {ι E : Type*} [NormedAddCommGroup E] [DecidableEq ι]
    {Iplus Iminus : Finset ι} (hdisj : Disjoint Iplus Iminus) {node : ι → E} {y : ι → ℝ}
    {φ : ℝ → ℝ} {ε_node : ι → ℝ} {x : E} {fPlusVal : ℝ} {Sigma : Set E}
    {R C₁ C₂ p ε c η d M_jump δ φ_den δ_smooth : ℝ}
    (hφ : ExpDecayBound φ C₁ C₂ p) (hφ_nonneg : ∀ r, 0 ≤ r → 0 ≤ φ r)
    (hc : 0 < c) (hε : 0 < ε) (hη : 0 < η) (hd : 0 ≤ d)
    (hM : 0 ≤ M_jump) (hjump : ∀ i ∈ Iminus, |y i - fPlusVal| ≤ M_jump)
    (hφ_den_pos : 0 < φ_den) (hφ_den_le : φ_den ≤ sideWeightSum Iplus node φ ε_node x)
    (hWfar0 : sideWeightSum (farWrongNodes Iminus node Sigma R) node φ ε_node x = 0)
    (hRδ : δ_smooth < δ)
    (hsmooth :
      |∑ i ∈ Iplus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)| /
          (sideWeightSum Iplus node φ ε_node x + sideWeightSum Iminus node φ ε_node x) ≤
        δ_smooth)
    (hnear_eps : ∀ i ∈ nearWrongNodes Iminus node Sigma R, η ≤ ε_node i)
    (hnear_dist : ∀ i ∈ nearWrongNodes Iminus node Sigma R, d ≤ ‖x - node i‖)
    (hfar_eps : ∀ i ∈ farWrongNodes Iminus node Sigma R, ε / (1 + c) ≤ ε_node i)
    (hdist_ge :
      smearingThreshold (nearBoundCoeff (nearWrongNodes Iminus node Sigma R) C₁) M_jump
          (δ - δ_smooth) φ_den 0 C₂ p η ≤
        d) :
    |adaptiveShepardInterp (Iplus ∪ Iminus) node y φ ε_node x - fPlusVal| ≤ δ := by
  have hε_nonneg : ∀ i ∈ Iminus, 0 ≤ ε_node i := fun i hi ↦ by
    rcases Finset.mem_union.mp (nearWrongNodes_union_farWrongNodes Iminus node Sigma R ▸ hi) with
      hiN | hiF
    · exact hη.le.trans (hnear_eps i hiN)
    · exact (div_pos hε (by linarith)).le.trans (hfar_eps i hiF)
  have hRδ0 : farErrorFloor M_jump 0 φ_den + δ_smooth < δ := by
    simpa [farErrorFloor_def] using hRδ
  exact error_le_of_far_bound_smearingThreshold_le hdisj hφ hφ_nonneg hM hjump hφ_den_pos
    hφ_den_le hWfar0.le hRδ0 hsmooth hη hd hε_nonneg hnear_eps hnear_dist hdist_ge

/-- Zero-far-floor local error bound for compactly supported kernels: when `φ s = 0` for `s ≥ ρ`
and `ρ / (ε / (1 + c)) ≤ R`, `B_far = 0` suffices in the smearing threshold bound. -/
theorem error_le_of_compact_support_zero_far {ι E : Type*} [NormedAddCommGroup E] [DecidableEq ι]
    {Iplus Iminus : Finset ι} (hdisj : Disjoint Iplus Iminus) {node : ι → E} {y : ι → ℝ}
    {φ : ℝ → ℝ} {ε_node : ι → ℝ} {x : E} {fPlusVal : ℝ} {Sigma : Set E}
    {R ρ C₁ C₂ p ε c η d M_jump δ φ_den δ_smooth : ℝ}
    (hφ : ExpDecayBound φ C₁ C₂ p) (hφ_nonneg : ∀ r, 0 ≤ r → 0 ≤ φ r)
    (hsupp : ∀ s : ℝ, ρ ≤ s → φ s = 0)
    (hc : 0 < c) (hε : 0 < ε) (hR : ρ / (ε / (1 + c)) ≤ R) (hη : 0 < η) (hd : 0 ≤ d)
    (hM : 0 ≤ M_jump) (hjump : ∀ i ∈ Iminus, |y i - fPlusVal| ≤ M_jump)
    (hφ_den_pos : 0 < φ_den) (hφ_den_le : φ_den ≤ sideWeightSum Iplus node φ ε_node x)
    (hRδ : δ_smooth < δ)
    (hsmooth :
      |∑ i ∈ Iplus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)| /
          (sideWeightSum Iplus node φ ε_node x + sideWeightSum Iminus node φ ε_node x) ≤
        δ_smooth)
    (hnear_eps : ∀ i ∈ nearWrongNodes Iminus node Sigma R, η ≤ ε_node i)
    (hnear_dist : ∀ i ∈ nearWrongNodes Iminus node Sigma R, d ≤ ‖x - node i‖)
    (hfar_eps : ∀ i ∈ farWrongNodes Iminus node Sigma R, ε / (1 + c) ≤ ε_node i)
    (hfar_dist : ∀ i ∈ farWrongNodes Iminus node Sigma R, R ≤ ‖x - node i‖)
    (hdist_ge :
      smearingThreshold (nearBoundCoeff (nearWrongNodes Iminus node Sigma R) C₁) M_jump
          (δ - δ_smooth) φ_den 0 C₂ p η ≤
        d) :
    |adaptiveShepardInterp (Iplus ∪ Iminus) node y φ ε_node x - fPlusVal| ≤ δ :=
  error_le_of_zero_far_bound hdisj hφ hφ_nonneg hc hε hη hd hM hjump hφ_den_pos hφ_den_le
    (farWeightSum_eq_zero_of_compact_support hsupp hc hε hR fun i hi ↦
      ⟨hfar_dist i hi, hfar_eps i hi⟩)
    hRδ hsmooth hnear_eps hnear_dist hfar_eps hdist_ge

/-- Belt-uniform compact-support local error bound: when `φ s = 0` for `s ≥ ρ`,
`interfaceDist Sigma x ≤ d_belt`, and `ρ / (ε / (1 + c)) ≤ R - d_belt`, the far-side weights
vanish automatically (`W⁻_far(x) = 0`) and `B_far = 0` suffices in the smearing threshold bound. -/
theorem error_le_of_compact_support_zero_far_of_interfaceDist_le {ι E : Type*}
    [NormedAddCommGroup E] [DecidableEq ι] {Iplus Iminus : Finset ι} (hdisj : Disjoint Iplus Iminus)
    {node : ι → E} {y : ι → ℝ} {φ : ℝ → ℝ} {ε_node : ι → ℝ} {x : E} {fPlusVal : ℝ}
    {Sigma : Set E} {R d_belt ρ C₁ C₂ p ε c η d M_jump δ φ_den δ_smooth : ℝ}
    (hφ : ExpDecayBound φ C₁ C₂ p) (hφ_nonneg : ∀ r, 0 ≤ r → 0 ≤ φ r)
    (hsupp : ∀ s : ℝ, ρ ≤ s → φ s = 0)
    (hc : 0 < c) (hε : 0 < ε) (hx_dist : interfaceDist Sigma x ≤ d_belt)
    (hR : ρ / (ε / (1 + c)) ≤ R - d_belt) (hη : 0 < η) (hd : 0 ≤ d)
    (hM : 0 ≤ M_jump) (hjump : ∀ i ∈ Iminus, |y i - fPlusVal| ≤ M_jump)
    (hφ_den_pos : 0 < φ_den) (hφ_den_le : φ_den ≤ sideWeightSum Iplus node φ ε_node x)
    (hRδ : δ_smooth < δ)
    (hsmooth :
      |∑ i ∈ Iplus, φ (ε_node i * ‖x - node i‖) * (y i - fPlusVal)| /
          (sideWeightSum Iplus node φ ε_node x + sideWeightSum Iminus node φ ε_node x) ≤
        δ_smooth)
    (hnear_eps : ∀ i ∈ nearWrongNodes Iminus node Sigma R, η ≤ ε_node i)
    (hnear_dist : ∀ i ∈ nearWrongNodes Iminus node Sigma R, d ≤ ‖x - node i‖)
    (hfar_eps : ∀ i ∈ farWrongNodes Iminus node Sigma R, ε / (1 + c) ≤ ε_node i)
    (hdist_ge :
      smearingThreshold (nearBoundCoeff (nearWrongNodes Iminus node Sigma R) C₁) M_jump
          (δ - δ_smooth) φ_den 0 C₂ p η ≤
        d) :
    |adaptiveShepardInterp (Iplus ∪ Iminus) node y φ ε_node x - fPlusVal| ≤ δ :=
  error_le_of_zero_far_bound hdisj hφ hφ_nonneg hc hε hη hd hM hjump hφ_den_pos hφ_den_le
    (farWeightSum_eq_zero_of_compact_support_sub hsupp hc hε hx_dist hR hfar_eps)
    hRδ hsmooth hnear_eps hnear_dist hfar_eps hdist_ge

end ThresholdsAndBelt

end AdaptiveShepard

end Papers.arxiv_2606_20332

end
