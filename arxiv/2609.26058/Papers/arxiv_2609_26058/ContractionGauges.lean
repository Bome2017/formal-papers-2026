module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2609_26058.Defs
public import Papers.arxiv_2609_26058.GaugeSetup

import Papers.arxiv_2609_26058.KarpelevicTheorem
import Papers.arxiv_2609_26058.PolygonCriterion
import PaperLib.Geometry.Polygon.Convex.Basic
import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import TauCeti.Analysis.Convex.Gauge.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Polygonal Contraction Gauges (`thm:gauges`)

Formalization of Section 7 (*Measuring contraction with polygons*) of *A proof of the Karpelevič
theorem via invariant polygons* (`arXiv:2609.26058`):

* **Optimal contraction factor & uniform bounds (`thm:gauges`, `eq:gauge-optimum`,
  `eq:uniform-gauge`, `eq:first-arc`)**: `optimalContractionFactor_eq_div_candidateModulus`,
  `cos_pi_div_le_candidateModulus`, `min_candidateModulus_eq_cos_pi_div`,
  `sInf_candidateModulus_eq_cos_pi_div`, `max_optimalContractionFactor_div_eq_inv_cos_pi_div`,
  `sSup_optimalContractionFactor_div_eq_inv_cos_pi_div`, `radialMax_first_arc`, and the bundled
  theorem `contractionGauges_theorem`.
* **Linear-form representation of polygonal gauges**: `exists_linearForms_gauge_eq_sup` showing
  that every allowed polygon `P` with `L ≤ N` vertices satisfies `3 ≤ L` and has `L` linear
  functionals `ℓ j : ℂ →ₗ[ℝ] ℝ` with `P = {x | ∀ j, ℓ j x ≤ 1}` and
  `gauge P x = ⨆ j, ℓ j x`.
* **Strict contraction characterizations**: `exists_strict_contraction_iff`,
  `exists_strict_contraction_iff_lt_candidateModulus`, `exists_strict_gauge_contraction_iff`,
  and `forall_angle_strict_contraction_iff`.
* **Non-vacuity witness**: `contractionGauges_nonvacuity_witness` at `N = 4`, `θ = π / 4`,
  `ρ = 1 / 2`, and `P = regularNGon 4`.

All declarations live under `namespace Papers.arxiv_2609_26058` and hold under standard Lean
axioms.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2609_26058

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Optimal Contraction Factor and Uniform Extremal Bounds -/

private lemma cos_pi_div_pos' {N : ℕ} (hN : 3 ≤ N) : 0 < Real.cos (Real.pi / N) := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  have hpos : 0 < Real.pi / N := div_pos hpi (by positivity)
  refine Real.cos_pos_of_mem_Ioo ⟨by linarith, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

private lemma pi_div_mem_Icc {N : ℕ} (hN : 1 ≤ N) : Real.pi / N ∈ Set.Icc 0 Real.pi := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨div_nonneg Real.pi_pos.le (by positivity),
    div_le_self Real.pi_pos.le hN1⟩

private lemma two_pi_div_le_pi {N : ℕ} (hN : 2 ≤ N) : 2 * Real.pi / N ≤ Real.pi := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- For `4 ≤ N`, `0 < ρ`, and `θ ∈ [0, π]`, the optimal contraction factor equals
`ρ / candidateModulus N θ`, attained by an allowed `≤ N`-vertex polygon `P` in both the set
inclusion and pointwise gauge senses. -/
theorem optimalContractionFactor_eq_div_candidateModulus {N : ℕ} (hN : 4 ≤ N) {ρ θ : ℝ}
    (hρ : 0 < ρ) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    optimalContractionFactor N ρ θ = ρ / candidateModulus N θ ∧
      ∃ P : Set ℂ, IsAllowedPolygon N P ∧
        (planarRotMul ρ θ) '' P ⊆ (ρ / candidateModulus N θ) • P ∧
        ∀ x : ℂ, gauge P (planarRotMul ρ θ x) ≤ (ρ / candidateModulus N θ) * gauge P x := by
  have h := optimalContractionFactor_eq_div_radialMax hN hρ hθ.1 hθ.2
  rwa [radialMax_eq_candidateModulus hN hθ] at h

/-- For `4 ≤ N` and `θ ∈ [0, π]`, `cos (π / N) ≤ candidateModulus N θ`. -/
theorem cos_pi_div_le_candidateModulus {N : ℕ} (hN : 4 ≤ N) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) : Real.cos (Real.pi / N) ≤ candidateModulus N θ := by
  rw [← radialMax_eq_candidateModulus hN hθ]
  exact cos_pi_div_le_radialMax (by omega) θ

/-- For `4 ≤ N`, the minimum of `radialMax N` on `[0, π]` is `cos (π / N)`, attained at
`θ = π / N`. -/
theorem min_radialMax_eq_cos_pi_div {N : ℕ} (hN : 4 ≤ N) :
    IsLeast (radialMax N '' Set.Icc 0 Real.pi) (Real.cos (Real.pi / N)) ∧
      Real.pi / N ∈ Set.Icc 0 Real.pi ∧
      radialMax N (Real.pi / N) = Real.cos (Real.pi / N) := by
  have hmem : Real.pi / N ∈ Set.Icc 0 Real.pi := pi_div_mem_Icc (by omega)
  have heval : radialMax N (Real.pi / N) = Real.cos (Real.pi / N) := by
    rw [radialMax_eq_candidateModulus hN hmem, candidateModulus_pi_div hN]
  refine ⟨⟨⟨Real.pi / N, hmem, heval⟩, ?_⟩, hmem, heval⟩
  rintro _ ⟨θ, _, rfl⟩
  exact cos_pi_div_le_radialMax (by omega) θ

/-- For `4 ≤ N`, the `sInf` of `radialMax N '' Set.Icc 0 Real.pi` equals `cos (π / N)`. -/
theorem sInf_radialMax_eq_cos_pi_div {N : ℕ} (hN : 4 ≤ N) :
    sInf (radialMax N '' Set.Icc 0 Real.pi) = Real.cos (Real.pi / N) :=
  (min_radialMax_eq_cos_pi_div hN).1.csInf_eq

/-- For `4 ≤ N`, the minimum of `candidateModulus N` on `[0, π]` is `cos (π / N)`, attained at
`θ = π / N`. -/
theorem min_candidateModulus_eq_cos_pi_div {N : ℕ} (hN : 4 ≤ N) :
    IsLeast (candidateModulus N '' Set.Icc 0 Real.pi) (Real.cos (Real.pi / N)) ∧
      Real.pi / N ∈ Set.Icc 0 Real.pi ∧
      candidateModulus N (Real.pi / N) = Real.cos (Real.pi / N) := by
  have hmem : Real.pi / N ∈ Set.Icc 0 Real.pi := pi_div_mem_Icc (by omega)
  have heval : candidateModulus N (Real.pi / N) = Real.cos (Real.pi / N) :=
    candidateModulus_pi_div hN
  refine ⟨⟨⟨Real.pi / N, hmem, heval⟩, ?_⟩, hmem, heval⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact cos_pi_div_le_candidateModulus hN hθ

/-- For `4 ≤ N`, `sInf (candidateModulus N '' Set.Icc 0 Real.pi) = cos (π / N)`. -/
theorem sInf_candidateModulus_eq_cos_pi_div {N : ℕ} (hN : 4 ≤ N) :
    sInf (candidateModulus N '' Set.Icc 0 Real.pi) = Real.cos (Real.pi / N) :=
  (min_candidateModulus_eq_cos_pi_div hN).1.csInf_eq

/-- Uniform worst-case optimal contraction factor (`eq:uniform-gauge`): for `4 ≤ N` and `0 < ρ`,
the maximum of `optimalContractionFactor N ρ θ / ρ` on `[0, π]` is `1 / cos (π / N)`, attained
at `θ = π / N`. -/
theorem max_optimalContractionFactor_div_eq_inv_cos_pi_div {N : ℕ} (hN : 4 ≤ N) {ρ : ℝ}
    (hρ : 0 < ρ) :
    IsGreatest ((fun θ ↦ optimalContractionFactor N ρ θ / ρ) '' Set.Icc 0 Real.pi)
        (1 / Real.cos (Real.pi / N)) ∧
      Real.pi / N ∈ Set.Icc 0 Real.pi ∧
      optimalContractionFactor N ρ (Real.pi / N) / ρ = 1 / Real.cos (Real.pi / N) := by
  have hmem : Real.pi / N ∈ Set.Icc 0 Real.pi := pi_div_mem_Icc (by omega)
  have hcos_pos : 0 < Real.cos (Real.pi / N) := cos_pi_div_pos' (by omega)
  have hratio : ∀ θ ∈ Set.Icc 0 Real.pi,
      optimalContractionFactor N ρ θ / ρ = 1 / candidateModulus N θ := by
    intro θ hθ
    rw [(optimalContractionFactor_eq_div_candidateModulus hN hρ hθ).1, div_div,
      mul_comm (candidateModulus N θ) ρ, ← div_div, div_self hρ.ne']
  have heval : optimalContractionFactor N ρ (Real.pi / N) / ρ = 1 / Real.cos (Real.pi / N) := by
    rw [hratio _ hmem, candidateModulus_pi_div hN]
  refine ⟨⟨⟨Real.pi / N, hmem, heval⟩, ?_⟩, hmem, heval⟩
  rintro _ ⟨θ, hθ, rfl⟩
  dsimp only
  rw [hratio θ hθ]
  exact one_div_le_one_div_of_le hcos_pos (cos_pi_div_le_candidateModulus hN hθ)

/-- For `4 ≤ N` and `0 < ρ`,
`sSup ((fun θ ↦ optimalContractionFactor N ρ θ / ρ) '' Set.Icc 0 Real.pi) = 1 / cos (π / N)`. -/
theorem sSup_optimalContractionFactor_div_eq_inv_cos_pi_div {N : ℕ} (hN : 4 ≤ N) {ρ : ℝ}
    (hρ : 0 < ρ) :
    sSup ((fun θ ↦ optimalContractionFactor N ρ θ / ρ) '' Set.Icc 0 Real.pi) =
      1 / Real.cos (Real.pi / N) :=
  (max_optimalContractionFactor_div_eq_inv_cos_pi_div hN hρ).1.csSup_eq

/-- First-arc closed form (`eq:first-arc`): for `4 ≤ N` and `0 ≤ θ ≤ 2π / N`,
`radialMax N θ = cos (π / N) / cos (θ - π / N)`. -/
theorem radialMax_first_arc {N : ℕ} (hN : 4 ≤ N) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 2 * Real.pi / N) :
    radialMax N θ = Real.cos (Real.pi / N) / Real.cos (θ - Real.pi / N) := by
  have hθ : θ ∈ Set.Icc 0 Real.pi := ⟨hθ0, hθ1.trans (two_pi_div_le_pi (by omega))⟩
  rw [radialMax_eq_candidateModulus hN hθ]
  exact candidateModulus_first_arc hN hθ0 hθ1

/-- **Optimal contraction factor (`thm:gauges`, `eq:gauge-optimum`, `eq:uniform-gauge`,
`eq:first-arc`)**: for every `N ≥ 4`, `ρ > 0`, and `θ ∈ [0, π]`:
1. `optimalContractionFactor N ρ θ = ρ / radialMax N θ = ρ / candidateModulus N θ`, attained
   by an allowed polygon `P` in both set inclusion and Minkowski gauge forms.
2. `min_{0 ≤ θ ≤ π} radialMax N θ = min_{0 ≤ θ ≤ π} candidateModulus N θ = cos (π / N)`,
   attained at `θ = π / N`.
3. `max_{0 ≤ θ ≤ π} (optimalContractionFactor N ρ θ / ρ) = 1 / cos (π / N)`, attained at
   `θ = π / N`.
4. On `[0, 2π / N]`, `radialMax N θ = candidateModulus N θ = cos (π / N) / cos (θ - π / N)`. -/
theorem contractionGauges_theorem :
    ∀ N : ℕ, 4 ≤ N →
      (∀ ρ : ℝ, 0 < ρ → ∀ θ ∈ Set.Icc 0 Real.pi,
        optimalContractionFactor N ρ θ = ρ / radialMax N θ ∧
        optimalContractionFactor N ρ θ = ρ / candidateModulus N θ ∧
        ∃ P : Set ℂ, IsAllowedPolygon N P ∧
          (planarRotMul ρ θ) '' P ⊆ (optimalContractionFactor N ρ θ) • P ∧
          ∀ x : ℂ, gauge P (planarRotMul ρ θ x) ≤
            optimalContractionFactor N ρ θ * gauge P x) ∧
      (IsLeast (radialMax N '' Set.Icc 0 Real.pi) (Real.cos (Real.pi / N)) ∧
        sInf (radialMax N '' Set.Icc 0 Real.pi) = Real.cos (Real.pi / N) ∧
        IsLeast (candidateModulus N '' Set.Icc 0 Real.pi) (Real.cos (Real.pi / N)) ∧
        sInf (candidateModulus N '' Set.Icc 0 Real.pi) = Real.cos (Real.pi / N) ∧
        Real.pi / N ∈ Set.Icc 0 Real.pi ∧
        radialMax N (Real.pi / N) = Real.cos (Real.pi / N) ∧
        candidateModulus N (Real.pi / N) = Real.cos (Real.pi / N)) ∧
      (∀ ρ : ℝ, 0 < ρ →
        IsGreatest ((fun θ ↦ optimalContractionFactor N ρ θ / ρ) '' Set.Icc 0 Real.pi)
          (1 / Real.cos (Real.pi / N)) ∧
        sSup ((fun θ ↦ optimalContractionFactor N ρ θ / ρ) '' Set.Icc 0 Real.pi) =
          1 / Real.cos (Real.pi / N) ∧
        optimalContractionFactor N ρ (Real.pi / N) / ρ = 1 / Real.cos (Real.pi / N)) ∧
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ 2 * Real.pi / N →
        radialMax N θ = Real.cos (Real.pi / N) / Real.cos (θ - Real.pi / N) ∧
        candidateModulus N θ = Real.cos (Real.pi / N) / Real.cos (θ - Real.pi / N)) := by
  intro N hN
  refine ⟨fun ρ hρ θ hθ ↦ ?_, ?_, fun ρ hρ ↦ ?_, fun θ hθ0 hθ1 ↦ ?_⟩
  · obtain ⟨hR, P, hP, hsub, hgauge⟩ :=
      optimalContractionFactor_eq_div_radialMax hN hρ hθ.1 hθ.2
    have hK := (optimalContractionFactor_eq_div_candidateModulus hN hρ hθ).1
    refine ⟨hR, hK, P, hP, hR ▸ hsub, fun x ↦ hR ▸ hgauge x⟩
  · obtain ⟨hlR, hmem, heR⟩ := min_radialMax_eq_cos_pi_div hN
    obtain ⟨hlK, _, heK⟩ := min_candidateModulus_eq_cos_pi_div hN
    exact ⟨hlR, hlR.csInf_eq, hlK, hlK.csInf_eq, hmem, heR, heK⟩
  · obtain ⟨hg, _, he⟩ := max_optimalContractionFactor_div_eq_inv_cos_pi_div hN hρ
    exact ⟨hg, hg.csSup_eq, he⟩
  · exact ⟨radialMax_first_arc hN hθ0 hθ1, candidateModulus_first_arc hN hθ0 hθ1⟩

/-! ### Linear-Form Representation of Polygonal Gauges -/

/-- Every allowed polygon `P` with at most `N` vertices has `L = (P.extremePoints ℝ).ncard`
satisfying `3 ≤ L ≤ N` and admits `L` real-linear forms `ℓ j : ℂ →ₗ[ℝ] ℝ` such that
`P = {x : ℂ | ∀ j : Fin L, ℓ j x ≤ 1}` and `gauge P x = ⨆ j : Fin L, ℓ j x` for all `x`. -/
theorem exists_linearForms_gauge_eq_sup {N : ℕ} {P : Set ℂ} (hP : IsAllowedPolygon N P) :
    let L := (P.extremePoints ℝ).ncard
    3 ≤ L ∧ L ≤ N ∧ ∃ ℓ : Fin L → (ℂ →ₗ[ℝ] ℝ),
      P = {x : ℂ | ∀ j : Fin L, ℓ j x ≤ 1} ∧
      ∀ x : ℂ, gauge P x = ⨆ j : Fin L, ℓ j x := by
  dsimp only
  obtain ⟨hpoly, hint, h0, hcard⟩ := (isAllowedPolygon_def _ _).mp hP
  obtain ⟨poly, hsp, hhull, -, -⟩ :=
    exists_isStrictlyPosConvex_polygon_of_isPolytope hpoly hint rfl
  have hL3 : 3 ≤ (P.extremePoints ℝ).ncard := hsp.three_le
  have : Nonempty (Fin (P.extremePoints ℝ).ncard) := ⟨⟨0, by omega⟩⟩
  let o := Complex.orientation
  let c : Fin (P.extremePoints ℝ).ncard → ℝ :=
    fun j ↦ o.areaForm (poly.edgeVec j) (poly j)
  have hc_neg : ∀ j : Fin (P.extremePoints ℝ).ncard, c j < 0 := by
    intro j
    have h0_open : (0 : ℂ) ∈ poly.openEdgeHalfPlane o j := by
      have h0_int : (0 : ℂ) ∈ interior (poly.hull ℝ) := hhull.symm ▸ h0
      rw [hsp.interior_hull_eq_iInter_openEdgeHalfPlane (o := o), Set.mem_iInter] at h0_int
      exact h0_int j
    rw [Polygon.mem_openEdgeHalfPlane_iff, vsub_eq_sub, zero_sub, map_neg] at h0_open
    exact neg_pos.mp h0_open
  let ℓ : Fin (P.extremePoints ℝ).ncard → (ℂ →ₗ[ℝ] ℝ) :=
    fun j ↦ (c j)⁻¹ • o.areaForm (poly.edgeVec j)
  have hℓ_iff : ∀ (j : Fin (P.extremePoints ℝ).ncard) (x : ℂ),
      x ∈ poly.closedEdgeHalfPlane o j ↔ ℓ j x ≤ 1 := by
    intro j x
    rw [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub, map_sub]
    have hc0 : c j < 0 := hc_neg j
    have hmul_eq : o.areaForm (poly.edgeVec j) x - c j = c j * (ℓ j x - 1) := by
      simp only [ℓ, LinearMap.smul_apply, smul_eq_mul, mul_sub, mul_one]
      rw [← mul_assoc, mul_inv_cancel₀ hc0.ne, one_mul]
    rw [hmul_eq]
    constructor
    · intro h
      by_contra hlt
      rw [not_le] at hlt
      have hneg : c j * (ℓ j x - 1) < 0 := mul_neg_of_neg_of_pos hc0 (sub_pos.mpr hlt)
      linarith
    · intro h
      exact mul_nonneg_of_nonpos_of_nonpos hc0.le (sub_nonpos.mpr h)
  have hP_eq : P = {x : ℂ | ∀ j : Fin (P.extremePoints ℝ).ncard, ℓ j x ≤ 1} := by
    conv_lhs => rw [← hhull, hsp.hull_eq_iInter_closedEdgeHalfPlane (o := o)]
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, hℓ_iff]
  refine ⟨hL3, hcard, ℓ, hP_eq, fun x ↦ ?_⟩
  let K : ConvexBody ℂ := ⟨P, hpoly.convex, hpoly.isCompact, ⟨0, interior_subset h0⟩⟩
  have hK0 : (0 : ℂ) ∈ interior (K : Set ℂ) := h0
  by_cases hx : x = 0
  · subst hx
    simp only [gauge_zero, map_zero, ciSup_const]
  · set r : ℝ := gauge P x
    have hr : 0 < r := (K.gauge_pos_iff hK0).mpr hx
    have hmem_le : ∀ j : Fin (P.extremePoints ℝ).ncard, ℓ j x ≤ r := by
      intro j
      obtain ⟨p, hp, hxp⟩ := (K.gauge_le_iff_mem_smul hK0 hr).mp le_rfl
      have hjp : ℓ j p ≤ 1 := by
        have hp' : p ∈ {y : ℂ | ∀ k : Fin (P.extremePoints ℝ).ncard, ℓ k y ≤ 1} :=
          hP_eq ▸ hp
        exact hp' j
      have hx_eq : x = r • p := hxp.symm
      rw [hx_eq, map_smul, smul_eq_mul]
      exact mul_le_of_le_one_right hr.le hjp
    have hsup_le : (⨆ j : Fin (P.extremePoints ℝ).ncard, ℓ j x) ≤ r := ciSup_le hmem_le
    set M : ℝ := ⨆ j : Fin (P.extremePoints ℝ).ncard, ℓ j x
    have hbdd : BddAbove (Set.range fun j : Fin (P.extremePoints ℝ).ncard ↦ ℓ j x) :=
      (Set.finite_range _).bddAbove
    have hM_pos : 0 < M := by
      by_contra hM_le
      rw [not_lt] at hM_le
      set t : ℝ := r / 2
      have ht : 0 < t := by positivity
      have htx : t⁻¹ • x ∈ P := by
        rw [hP_eq]
        intro j
        have hjx : ℓ j x ≤ 0 := (le_ciSup hbdd j).trans hM_le
        rw [map_smul, smul_eq_mul]
        exact (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) hjx).trans zero_le_one
      have hx_smul : x ∈ t • (K : Set ℂ) := ⟨t⁻¹ • x, htx, by simp [ht.ne']⟩
      have hr_le : r ≤ t := (K.gauge_le_iff_mem_smul hK0 ht).mpr hx_smul
      dsimp only [t] at hr_le
      linarith
    have hMx : M⁻¹ • x ∈ P := by
      rw [hP_eq]
      intro j
      have hjx : ℓ j x ≤ M := le_ciSup hbdd j
      rw [map_smul, smul_eq_mul, inv_mul_eq_div]
      exact (div_le_one hM_pos).mpr hjx
    have hx_M : x ∈ M • (K : Set ℂ) := ⟨M⁻¹ • x, hMx, by simp [hM_pos.ne']⟩
    have hr_le_M : r ≤ M := (K.gauge_le_iff_mem_smul hK0 hM_pos).mpr hx_M
    exact le_antisymm hr_le_M hsup_le

/-! ### Strict Contraction Characterizations -/

/-- For `4 ≤ N`, `0 < ρ`, and `θ ∈ [0, π]`, there exists an allowed `≤ N`-vertex polygon `P`
strictly contracted (`0 < γ < 1`, `(planarRotMul ρ θ) '' P ⊆ γ • P`) iff `ρ < radialMax N θ`. -/
theorem exists_strict_contraction_iff {N : ℕ} (hN : 4 ≤ N) {ρ θ : ℝ}
    (hρ : 0 < ρ) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    (∃ P : Set ℂ, IsAllowedPolygon N P ∧
      ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ (planarRotMul ρ θ) '' P ⊆ γ • P) ↔
      ρ < radialMax N θ := by
  have hr_pos : 0 < radialMax N θ :=
    lt_of_lt_of_le (cos_pi_div_pos' (by omega)) (cos_pi_div_le_radialMax (by omega) θ)
  constructor
  · rintro ⟨P, hP, γ, hγ_pos, hγ_lt, hsub⟩
    let S : Set ℝ :=
      {γ' : ℝ | 0 < γ' ∧ ∃ Q : Set ℂ, IsAllowedPolygon N Q ∧ (planarRotMul ρ θ) '' Q ⊆ γ' • Q}
    have hbdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.le⟩
    have hγ_mem : γ ∈ S := ⟨hγ_pos, P, hP, hsub⟩
    have hinf_le : sInf S ≤ γ := csInf_le hbdd hγ_mem
    have hopt := (optimalContractionFactor_eq_div_radialMax hN hρ hθ.1 hθ.2).1
    rw [optimalContractionFactor_def] at hopt
    have hdiv_lt : ρ / radialMax N θ < 1 := lt_of_le_of_lt (hopt ▸ hinf_le) hγ_lt
    exact (div_lt_one hr_pos).mp hdiv_lt
  · intro hlt
    obtain ⟨_, P, hP, hsub, _⟩ := optimalContractionFactor_eq_div_radialMax hN hρ hθ.1 hθ.2
    exact ⟨P, hP, ρ / radialMax N θ, div_pos hρ hr_pos, (div_lt_one hr_pos).mpr hlt, hsub⟩

/-- Candidate-modulus variant of `exists_strict_contraction_iff`. -/
theorem exists_strict_contraction_iff_lt_candidateModulus {N : ℕ} (hN : 4 ≤ N) {ρ θ : ℝ}
    (hρ : 0 < ρ) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    (∃ P : Set ℂ, IsAllowedPolygon N P ∧
      ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ (planarRotMul ρ θ) '' P ⊆ γ • P) ↔
      ρ < candidateModulus N θ := by
  rw [← radialMax_eq_candidateModulus hN hθ]
  exact exists_strict_contraction_iff hN hρ hθ

/-- Minkowski-gauge variant of `exists_strict_contraction_iff`. -/
theorem exists_strict_gauge_contraction_iff {N : ℕ} (hN : 4 ≤ N) {ρ θ : ℝ}
    (hρ : 0 < ρ) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    (∃ P : Set ℂ, IsAllowedPolygon N P ∧
      ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
        ∀ x : ℂ, gauge P (planarRotMul ρ θ x) ≤ γ * gauge P x) ↔
      ρ < radialMax N θ := by
  rw [← exists_strict_contraction_iff hN hρ hθ]
  constructor
  · rintro ⟨P, hP, γ, hγ0, hγ1, hgauge⟩
    obtain ⟨hpoly, _, h0, _⟩ := (isAllowedPolygon_def _ _).mp hP
    exact ⟨P, hP, γ, hγ0, hγ1,
      (image_subset_smul_iff_gauge_le hpoly h0 hγ0 (planarRotMul ρ θ)).mpr hgauge⟩
  · rintro ⟨P, hP, γ, hγ0, hγ1, hsub⟩
    obtain ⟨hpoly, _, h0, _⟩ := (isAllowedPolygon_def _ _).mp hP
    exact ⟨P, hP, γ, hγ0, hγ1,
      (image_subset_smul_iff_gauge_le hpoly h0 hγ0 (planarRotMul ρ θ)).mp hsub⟩

/-- Candidate-modulus Minkowski-gauge variant of `exists_strict_contraction_iff`. -/
theorem exists_strict_gauge_contraction_iff_lt_candidateModulus {N : ℕ} (hN : 4 ≤ N) {ρ θ : ℝ}
    (hρ : 0 < ρ) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    (∃ P : Set ℂ, IsAllowedPolygon N P ∧
      ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
        ∀ x : ℂ, gauge P (planarRotMul ρ θ x) ≤ γ * gauge P x) ↔
      ρ < candidateModulus N θ := by
  rw [← radialMax_eq_candidateModulus hN hθ]
  exact exists_strict_gauge_contraction_iff hN hρ hθ

/-- For `4 ≤ N` and `0 < ρ`, strict contraction with an angle-dependent allowed `≤ N`-vertex
polygon exists for every `θ ∈ [0, π]` iff `ρ < cos (π / N)`. -/
theorem forall_angle_strict_contraction_iff {N : ℕ} (hN : 4 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ θ ∈ Set.Icc 0 Real.pi,
      ∃ P : Set ℂ, IsAllowedPolygon N P ∧
        ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ (planarRotMul ρ θ) '' P ⊆ γ • P) ↔
      ρ < Real.cos (Real.pi / N) := by
  constructor
  · intro hall
    have hmem : Real.pi / N ∈ Set.Icc 0 Real.pi := pi_div_mem_Icc (by omega)
    have hlt := (exists_strict_contraction_iff_lt_candidateModulus hN hρ hmem).mp (hall _ hmem)
    rwa [candidateModulus_pi_div hN] at hlt
  · intro hlt θ hθ
    exact (exists_strict_contraction_iff hN hρ hθ).mpr
      (lt_of_lt_of_le hlt (cos_pi_div_le_radialMax (by omega) θ))

/-- Minkowski-gauge variant of `forall_angle_strict_contraction_iff`. -/
theorem forall_angle_strict_gauge_contraction_iff {N : ℕ} (hN : 4 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ θ ∈ Set.Icc 0 Real.pi,
      ∃ P : Set ℂ, IsAllowedPolygon N P ∧
        ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
          ∀ x : ℂ, gauge P (planarRotMul ρ θ x) ≤ γ * gauge P x) ↔
      ρ < Real.cos (Real.pi / N) := by
  constructor
  · intro hall
    have hmem : Real.pi / N ∈ Set.Icc 0 Real.pi := pi_div_mem_Icc (by omega)
    have hlt :=
      (exists_strict_gauge_contraction_iff_lt_candidateModulus hN hρ hmem).mp (hall _ hmem)
    rwa [candidateModulus_pi_div hN] at hlt
  · intro hlt θ hθ
    exact (exists_strict_gauge_contraction_iff hN hρ hθ).mpr
      (lt_of_lt_of_le hlt (cos_pi_div_le_radialMax (by omega) θ))

/-! ### Non-Vacuity Witness -/

/-- Concrete non-vacuity witness at `N = 4`, `θ = π / 4`, `ρ = 1 / 2`, and `P = regularNGon 4`,
verifying `IsAllowedPolygon 4 (regularNGon 4)`,
`optimalContractionFactor 4 (1 / 2) (π / 4) = (1 / 2) / cos (π / 4)`, and strict contraction with
factor `γ = 3 / 4 < 1`. -/
theorem contractionGauges_nonvacuity_witness :
    IsAllowedPolygon 4 (regularNGon 4) ∧
      Real.pi / 4 ∈ Set.Icc 0 Real.pi ∧
      optimalContractionFactor 4 (1 / 2) (Real.pi / 4) =
        (1 / 2) / Real.cos (Real.pi / 4) ∧
      (0 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1 ∧
      (planarRotMul (1 / 2) (Real.pi / 4)) '' regularNGon 4 ⊆ (3 / 4 : ℝ) • regularNGon 4 ∧
      ∀ x : ℂ, gauge (regularNGon 4) (planarRotMul (1 / 2) (Real.pi / 4) x) ≤
        (3 / 4 : ℝ) * gauge (regularNGon 4) x := by
  have hmem : Real.pi / 4 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hcos_pos : 0 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    positivity
  let S : Finset ℂ := Finset.univ.image
    fun k : Fin 4 ↦ Complex.exp ((2 * Real.pi * (k.1 : ℝ) / ((4 : ℕ) : ℝ) : ℝ) * Complex.I)
  have hS_eq : (S : Set ℂ) =
      Set.range fun k : Fin 4 ↦
        Complex.exp ((2 * Real.pi * (k.1 : ℝ) / ((4 : ℕ) : ℝ) : ℝ) * Complex.I) := by
    ext z; simp [S]
  have hpoly : Convex.IsPolytope (regularNGon 4) := by
    rw [regularNGon_def, Convex.isPolytope_iff]
    exact ⟨S, by rw [hS_eq]⟩
  have h0_int : (0 : ℂ) ∈ interior (regularNGon 4) := by
    refine mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : ℂ) hcos_pos) ?_)
    simpa using closedBall_cos_pi_div_subset_regularNGon (N := 4) (by norm_num)
  have hcard : ((regularNGon 4).extremePoints ℝ).ncard ≤ 4 := by
    rw [regularNGon_def, ← hS_eq]
    have hle := Set.ncard_le_ncard
      (extremePoints_convexHull_subset (𝕜 := ℝ) (A := (S : Set ℂ))) S.finite_toSet
    rw [Set.ncard_coe_finset] at hle
    exact hle.trans (Finset.card_image_le.trans (by simp))
  have hallow : IsAllowedPolygon 4 (regularNGon 4) :=
    (isAllowedPolygon_def _ _).mpr ⟨hpoly, ⟨0, h0_int⟩, h0_int, hcard⟩
  have hopt : optimalContractionFactor 4 (1 / 2) (Real.pi / 4) =
      (1 / 2) / Real.cos (Real.pi / 4) := by
    have h1 := (optimalContractionFactor_eq_div_candidateModulus (N := 4) (ρ := 1 / 2)
      (by norm_num) (by norm_num) hmem).1
    have h2 := candidateModulus_pi_div (N := 4) (by norm_num)
    simp only [Nat.cast_ofNat] at h2
    rwa [h2] at h1
  have hnorm_le : ∀ p ∈ regularNGon 4, ‖p‖ ≤ 1 := by
    intro p hp
    have hsub : regularNGon 4 ⊆ Metric.closedBall (0 : ℂ) 1 := by
      rw [regularNGon_def]
      refine convexHull_min ?_ (convex_closedBall (0 : ℂ) 1)
      rintro _ ⟨k, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub hp
  have h23_le_sqrt : (2 / 3 : ℝ) ≤ Real.sqrt 2 / 2 := by
    have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq : (2 / 3 : ℝ) ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, div_pow, hsqrt2]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hsub : (planarRotMul (1 / 2) (Real.pi / 4)) '' regularNGon 4 ⊆
      (3 / 4 : ℝ) • regularNGon 4 := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨(4 / 3 : ℝ) • planarRotMul (1 / 2) (Real.pi / 4) p, ?_, ?_⟩
    · refine closedBall_cos_pi_div_subset_regularNGon (N := 4) (by norm_num) ?_
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num),
        planarRotMul_apply, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      have hp1 : ‖p‖ ≤ 1 := hnorm_le p hp
      norm_num
      nlinarith
    · dsimp only
      rw [smul_smul]
      norm_num
  have hgauge : ∀ x : ℂ, gauge (regularNGon 4) (planarRotMul (1 / 2) (Real.pi / 4) x) ≤
      (3 / 4 : ℝ) * gauge (regularNGon 4) x :=
    (image_subset_smul_iff_gauge_le hpoly h0_int (by norm_num)
      (planarRotMul (1 / 2) (Real.pi / 4))).mp hsub
  exact ⟨hallow, hmem, hopt, by norm_num, by norm_num, hsub, hgauge⟩

end Papers.arxiv_2609_26058
