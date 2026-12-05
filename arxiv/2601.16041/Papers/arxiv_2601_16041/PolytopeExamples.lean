module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Al-Ghattas, "Risk reversal for least
   squares estimators under nested convex constraints", arXiv:2601.16041,
   https://arxiv.org/abs/2601.16041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2601_16041.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Papers.arxiv_2601_16041.LargeNoise
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Diverging-Noise Polytope Risks and Worst-Case Risk Reversal

Explicit diverging-noise limiting risk formulas for the parameterized triangular constraint sets
`Θ_x = conv {v₁, v₂(c), v_x}`, same-dimension risk reversal, and worst-case risk reversal,
formalized from Omar Al-Ghattas, *Risk reversal for least squares estimators under nested convex
constraints* (`arXiv:2601.16041v2`).

## Main declarations

- `Papers.arxiv_2601_16041.p2`, `Papers.arxiv_2601_16041.px`, `Papers.arxiv_2601_16041.p1`:
  limiting spherical vertex-selection probabilities on `Θ_x = conv {v₁, v₂(c), v_x}`.
- `Papers.arxiv_2601_16041.limitingRisk_thetaX_eq`: general quadratic formula for
  `limitingRisk θ (thetaX c x)` for any `θ ∈ ℝ²` when `x < c⁻¹`.
- `Papers.arxiv_2601_16041.limitingRisk_thetaX_v1`,
  `Papers.arxiv_2601_16041.limitingRisk_thetaX_v1_of_mem_Ioo`,
  `Papers.arxiv_2601_16041.limitingRisk_thetaX_v1_of_mem_Icc`: exact formula for
  `R_∞(v₁; Θ_x)` (including `x ∈ [0, c⁻¹]` of `lem:ThetaARisk`).
- `Papers.arxiv_2601_16041.limitingRisk_thetaS_v1`,
  `Papers.arxiv_2601_16041.limitingRisk_thetaL_v1`,
  `Papers.arxiv_2601_16041.tendsto_lseRisk_thetaS_atTop`,
  `Papers.arxiv_2601_16041.tendsto_lseRisk_thetaL_atTop`,
  `Papers.arxiv_2601_16041.limitingRisk_thetaL_lt_thetaS_of_lt_one`,
  `Papers.arxiv_2601_16041.eventually_lseRisk_thetaL_lt_thetaS_of_lt_one`:
  diverging-noise limits and strict reversal for `Θ_S` and `Θ_L` (`cor:DivergingNoiseThetaSLRisks`).
- `Papers.arxiv_2601_16041.limitingRisk_thetaX_sub_thetaL`,
  `Papers.arxiv_2601_16041.limitingRisk_thetaX_lt_thetaL_of_mem_Ioo`,
  `Papers.arxiv_2601_16041.limitingRisk_thetaX_eq_thetaL_at_one`,
  `Papers.arxiv_2601_16041.limitingRisk_thetaL_lt_thetaX_of_gt_one`,
  `Papers.arxiv_2601_16041.same_dimension_risk_reversal`:
  sign trichotomy and continuum of same-dimension risk reversal instances.
- `Papers.arxiv_2601_16041.sSup_limitingRisk_thetaX_eq_max`,
  `Papers.arxiv_2601_16041.explicit_worst_case_risk_reversal`,
  `Papers.arxiv_2601_16041.worst_case_risk_reversal`:
  worst-case limiting risk reduction to vertices and explicit worst-case risk reversal.

## Source correspondence

- `risk-reversal-combined.tex` Section 2.2.2: `p2`, `px`, `p1`, `limitingRisk_thetaX_eq`,
  `limitingRisk_thetaX_v1`, `limitingRisk_thetaX_v1_of_mem_Ioo`,
  `limitingRisk_thetaX_v1_of_mem_Icc`.
- `risk-reversal-combined.tex` Section 2.2.2: `limitingRisk_thetaS_v1`, `limitingRisk_thetaL_v1`,
  `tendsto_lseRisk_thetaS_atTop`, `tendsto_lseRisk_thetaL_atTop`,
  `limitingRisk_thetaL_lt_thetaS_of_lt_one`, `eventually_lseRisk_thetaL_lt_thetaS_of_lt_one`.
- `risk-reversal-combined.tex` Section 2.2.3
  (`\label{lem:explicit-worst-case-risk}`, Remark "Worst-case risk envelope") and Section 1.3:
  `sSup_limitingRisk_thetaX_eq_max`,
  `explicit_worst_case_risk_reversal`, `worst_case_risk_reversal`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2601_16041

/-! ### 1. Vertex selection probabilities for the parameterized triangle `Θ_x` -/

/-- Limiting spherical selection probability `p₂ = 1 / 4 + arctan(c⁻¹) / (2 π)` of vertex
`v₂(c) = (c⁻¹, 1)` in `Θ_x = conv {v₁, v₂(c), v_x}`. -/
def p2 (c : ℝ) : ℝ :=
  1 / 4 + Real.arctan c⁻¹ / (2 * Real.pi)

/-- Definitional unfolding of `p2`. -/
theorem p2_def (c : ℝ) : p2 c = 1 / 4 + Real.arctan c⁻¹ / (2 * Real.pi) := by
  rw [p2]

/-- Limiting spherical selection probability `p_x = 1 / 4 - arctan(x) / (2 π)` of vertex
`v_x = (x, 1)` in `Θ_x = conv {v₁, v₂(c), v_x}`. -/
def px (x : ℝ) : ℝ :=
  1 / 4 - Real.arctan x / (2 * Real.pi)

/-- Definitional unfolding of `px`. -/
theorem px_def (x : ℝ) : px x = 1 / 4 - Real.arctan x / (2 * Real.pi) := by
  rw [px]

/-- Limiting spherical selection probability `p₁ = 1 - p₂(c) - p_x(x)` of the origin vertex
`v₁ = (0, 0)` in `Θ_x = conv {v₁, v₂(c), v_x}`. -/
def p1 (c x : ℝ) : ℝ :=
  1 - p2 c - px x

/-- Definitional unfolding of `p1`. -/
theorem p1_def (c x : ℝ) : p1 c x = 1 - p2 c - px x := by
  rw [p1]

/-- `0 < p2 c` for every real `c`. -/
theorem p2_pos (c : ℝ) : 0 < p2 c := by
  rw [p2_def]
  have h1 : -(Real.pi / 2) < Real.arctan c⁻¹ := Real.neg_pi_div_two_lt_arctan c⁻¹
  have h2 : -(1 / 4 : ℝ) < Real.arctan c⁻¹ / (2 * Real.pi) := by
    rw [lt_div_iff₀ Real.two_pi_pos]
    linarith
  linarith

/-- `0 < px x` for every real `x`. -/
theorem px_pos (x : ℝ) : 0 < px x := by
  rw [px_def]
  have h1 : Real.arctan x < Real.pi / 2 := Real.arctan_lt_pi_div_two x
  have h2 : Real.arctan x / (2 * Real.pi) < 1 / 4 := by
    rw [div_lt_div_iff₀ Real.two_pi_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  linarith

/-- `0 < p1 c x` for every real `c` and `x`. -/
theorem p1_pos (c x : ℝ) : 0 < p1 c x := by
  rw [p1_def, p2_def, px_def]
  have h1 : Real.arctan c⁻¹ < Real.pi / 2 := Real.arctan_lt_pi_div_two c⁻¹
  have h2 : -(Real.pi / 2) < Real.arctan x := Real.neg_pi_div_two_lt_arctan x
  have h3 : (Real.arctan c⁻¹ - Real.arctan x) / (2 * Real.pi) < 1 / 2 := by
    rw [div_lt_div_iff₀ Real.two_pi_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hrew : 1 - (1 / 4 + Real.arctan c⁻¹ / (2 * Real.pi)) -
      (1 / 4 - Real.arctan x / (2 * Real.pi)) =
      1 / 2 - (Real.arctan c⁻¹ - Real.arctan x) / (2 * Real.pi) := by ring
  linarith

/-! ### 2. General quadratic formula for the limiting risk on `Θ_x` -/

private def thetaXVerts (c x : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => v1
  | 1 => v2 c
  | 2 => vx x

private lemma range_thetaXVerts (c x : ℝ) :
    Set.range (thetaXVerts c x) = ({v1, v2 c, vx x} : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext z
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, thetaXVerts,
    IsEmpty.exists_iff, or_false, mem_insert_iff, mem_singleton_iff]
  tauto

private lemma thetaX_eq_convexHull_range (c x : ℝ) :
    thetaX c x = convexHull ℝ (Set.range (thetaXVerts c x)) := by
  rw [thetaX_def, range_thetaXVerts]

private lemma injective_thetaXVerts {c x : ℝ} (hx : x < c⁻¹) :
    Function.Injective (thetaXVerts c x) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [thetaXVerts] at hij ⊢
  · exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hij) (by simp)
  · exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hij) (by simp)
  · exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hij) (by simp)
  · exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hij) (by simp [hx.ne'])
  · exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hij) (by simp)
  · exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hij) (by simp [hx.ne])

private lemma mem_normalCone_thetaX_v2_iff {c x : ℝ} (hx : x < c⁻¹)
    (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ Optimization.normalCone (thetaX c x) (v2 c) ↔ 0 ≤ u 0 ∧ 0 ≤ c⁻¹ * u 0 + u 1 := by
  rw [thetaX_eq_convexHull_range]
  change u ∈ Optimization.normalCone (convexHull ℝ (Set.range (thetaXVerts c x)))
    (thetaXVerts c x 1) ↔ _
  rw [mem_normalCone_polytope_vertex_iff]
  have hall : (∀ j : Fin 3, ⟪thetaXVerts c x j, u⟫ ≤ ⟪thetaXVerts c x 1, u⟫) ↔
      0 ≤ c⁻¹ * u 0 + u 1 ∧ x * u 0 + u 1 ≤ c⁻¹ * u 0 + u 1 := by
    constructor
    · intro h
      have h0 := h 0
      have h2 := h 2
      simp only [thetaXVerts, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, v1_apply, v2_apply_zero, v2_apply_one, vx_apply_zero, vx_apply_one,
        mul_zero, add_zero, mul_one, mul_comm (u 0)] at h0 h2
      exact ⟨h0, h2⟩
    · rintro ⟨h0, h2⟩ j
      fin_cases j <;>
        simp only [thetaXVerts, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_two, v1_apply, v2_apply_zero, v2_apply_one, vx_apply_zero, vx_apply_one,
          mul_zero, add_zero, mul_one, mul_comm (u 0), le_refl]
      · exact h0
      · exact h2
  rw [hall]
  have hden : 0 < c⁻¹ - x := sub_pos.mpr hx
  constructor
  · rintro ⟨h0, h2⟩
    refine ⟨?_, h0⟩
    have hmul : 0 ≤ (c⁻¹ - x) * u 0 := by linarith
    exact nonneg_of_mul_nonneg_right hmul hden
  · rintro ⟨hu0, hlin⟩
    refine ⟨hlin, ?_⟩
    have hmul : 0 ≤ (c⁻¹ - x) * u 0 := mul_nonneg hden.le hu0
    linarith

private lemma mem_normalCone_thetaX_vx_iff {c x : ℝ} (hx : x < c⁻¹)
    (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ Optimization.normalCone (thetaX c x) (vx x) ↔ u 0 ≤ 0 ∧ 0 ≤ x * u 0 + u 1 := by
  rw [thetaX_eq_convexHull_range]
  change u ∈ Optimization.normalCone (convexHull ℝ (Set.range (thetaXVerts c x)))
    (thetaXVerts c x 2) ↔ _
  rw [mem_normalCone_polytope_vertex_iff]
  have hall : (∀ j : Fin 3, ⟪thetaXVerts c x j, u⟫ ≤ ⟪thetaXVerts c x 2, u⟫) ↔
      0 ≤ x * u 0 + u 1 ∧ c⁻¹ * u 0 + u 1 ≤ x * u 0 + u 1 := by
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      simp only [thetaXVerts, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, v1_apply, v2_apply_zero, v2_apply_one, vx_apply_zero, vx_apply_one,
        mul_zero, add_zero, mul_one, mul_comm (u 0)] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩ j
      fin_cases j <;>
        simp only [thetaXVerts, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_two, v1_apply, v2_apply_zero, v2_apply_one, vx_apply_zero, vx_apply_one,
          mul_zero, add_zero, mul_one, mul_comm (u 0), le_refl]
      · exact h0
      · exact h1
  rw [hall]
  have hden : 0 < c⁻¹ - x := sub_pos.mpr hx
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, h0⟩
    have hmul : 0 ≤ (c⁻¹ - x) * (-u 0) := by linarith
    have hneg : 0 ≤ -u 0 := nonneg_of_mul_nonneg_right hmul hden
    linarith
  · rintro ⟨hu0, hlin⟩
    refine ⟨hlin, ?_⟩
    have hmul : 0 ≤ (c⁻¹ - x) * (-u 0) := mul_nonneg hden.le (by linarith)
    linarith

/-- General quadratic formula for the diverging-noise limiting risk on `Θ_x = conv {v₁, v₂(c), v_x}`
for any `x < c⁻¹` and any parameter `θ ∈ ℝ²`. -/
theorem limitingRisk_thetaX_eq {c x : ℝ} (hx : x < c⁻¹) (θ : EuclideanSpace ℝ (Fin 2)) :
    limitingRisk θ (thetaX c x) =
      p1 c x * ‖θ‖ ^ 2 + p2 c * ‖v2 c - θ‖ ^ 2 + px x * ‖vx x - θ‖ ^ 2 := by
  have hd : (0 : ℕ) < 2 := by decide
  have hK : (0 : ℕ) < 3 := by decide
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  let v := thetaXVerts c x
  have hv : Function.Injective v := injective_thetaXVerts hx
  have hsum_prob := polytope_sum_normalCone_prob_eq_one hd hK hv
  rw [Fin.sum_univ_three] at hsum_prob
  have hp2_prob : μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      (u : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.normalCone (convexHull ℝ (Set.range v)) (v 1)} =
      p2 c := by
    have hset : {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          (u : EuclideanSpace ℝ (Fin 2)) ∈
            Optimization.normalCone (convexHull ℝ (Set.range v)) (v 1)} =
        {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          0 ≤ (u : EuclideanSpace ℝ (Fin 2)) 0 ∧
          0 ≤ c⁻¹ * (u : EuclideanSpace ℝ (Fin 2)) 0 + (u : EuclideanSpace ℝ (Fin 2)) 1} := by
      ext u
      simp only [mem_ofPred_eq]
      rw [← thetaX_eq_convexHull_range]
      exact mem_normalCone_thetaX_v2_iff hx (u : EuclideanSpace ℝ (Fin 2))
    rw [hset, uniformSphere_fin2_real_nonneg_fst_and_linear_nonneg c⁻¹, p2_def]
  have hpx_prob : μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      (u : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.normalCone (convexHull ℝ (Set.range v)) (v 2)} =
      px x := by
    have hset : {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          (u : EuclideanSpace ℝ (Fin 2)) ∈
            Optimization.normalCone (convexHull ℝ (Set.range v)) (v 2)} =
        {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          (u : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0 ∧
          0 ≤ x * (u : EuclideanSpace ℝ (Fin 2)) 0 + (u : EuclideanSpace ℝ (Fin 2)) 1} := by
      ext u
      simp only [mem_ofPred_eq]
      rw [← thetaX_eq_convexHull_range]
      exact mem_normalCone_thetaX_vx_iff hx (u : EuclideanSpace ℝ (Fin 2))
    rw [hset, uniformSphere_fin2_real_nonpos_fst_and_linear_nonneg x, px_def]
  have hp1_prob : μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      (u : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.normalCone (convexHull ℝ (Set.range v)) (v 0)} =
      p1 c x := by
    rw [hp2_prob, hpx_prob] at hsum_prob
    rw [p1_def]
    linarith
  rw [thetaX_eq_convexHull_range, polytope_limitingRisk_eq_sum hd hK hv θ, Fin.sum_univ_three,
    hp1_prob, hp2_prob, hpx_prob]
  simp only [v, thetaXVerts, v1_def, zero_sub, norm_neg]

/-! ### 3. Limiting risk on `Θ_x`, `Θ_S`, and `Θ_L` at `θ⋆ = v₁` -/

/-- Exact diverging-noise limiting risk `R_∞(v₁; Θ_x)` at the origin `v₁ = (0, 0)` for `x < c⁻¹`. -/
theorem limitingRisk_thetaX_v1 {c x : ℝ} (hx : x < c⁻¹) :
    limitingRisk v1 (thetaX c x) =
      (1 + c⁻¹ ^ 2) * (1 / 4 + Real.arctan c⁻¹ / (2 * Real.pi)) +
        (1 + x ^ 2) * (1 / 4 - Real.arctan x / (2 * Real.pi)) := by
  rw [limitingRisk_thetaX_eq hx v1, p2_def, px_def]
  simp only [v1_def, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero, norm_v2_sq, alphaC_def, norm_vx_sq, zero_add]
  ring

/-- Exact diverging-noise limiting risk `R_∞(v₁; Θ_x)` for `c > 0` and `x ∈ (0, c⁻¹)`. -/
theorem limitingRisk_thetaX_v1_of_mem_Ioo {c x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) c⁻¹) :
    limitingRisk v1 (thetaX c x) =
      (1 + c⁻¹ ^ 2) * (1 / 4 + Real.arctan c⁻¹ / (2 * Real.pi)) +
        (1 + x ^ 2) * (1 / 4 - Real.arctan x / (2 * Real.pi)) :=
  limitingRisk_thetaX_v1 hx.2

private def thetaSVerts (c : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => v1
  | 1 => v2 c

private lemma thetaS_eq_convexHull_range (c : ℝ) :
    thetaS c = convexHull ℝ (Set.range (thetaSVerts c)) := by
  rw [thetaS_def]
  congr 1
  ext z
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, thetaSVerts,
    IsEmpty.exists_iff, or_false, mem_insert_iff, mem_singleton_iff]
  tauto

private lemma injective_thetaSVerts (c : ℝ) : Function.Injective (thetaSVerts c) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [thetaSVerts] at hij ⊢
  · exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hij) (by simp)
  · exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hij) (by simp)

/-- Diverging-noise limiting risk `R_∞(v₁; Θ_S) = α_c / 2` for the line segment `Θ_S`. -/
theorem limitingRisk_thetaS_v1 (c : ℝ) :
    limitingRisk v1 (thetaS c) = alphaC c / 2 := by
  have hd : (0 : ℕ) < 2 := by decide
  have hK : (0 : ℕ) < 2 := by decide
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  let v := thetaSVerts c
  have hv : Function.Injective v := injective_thetaSVerts c
  have hv2_ne : v2 c ≠ 0 := by
    intro h
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    simp at h1
  have hprob1 : μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      (u : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.normalCone (convexHull ℝ (Set.range v)) (v 1)} =
      1 / 2 := by
    have hset : {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          (u : EuclideanSpace ℝ (Fin 2)) ∈
            Optimization.normalCone (convexHull ℝ (Set.range v)) (v 1)} =
        {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          0 ≤ ⟪v2 c, (u : EuclideanSpace ℝ (Fin 2))⟫} := by
      ext u
      simp only [mem_ofPred_eq]
      rw [mem_normalCone_polytope_vertex_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
        IsEmpty.forall_iff]
      simp [v, thetaSVerts, v1_def]
    rw [hset]
    exact uniformSphereMeasure_halfSpace_eq_half hd hv2_ne
  rw [thetaS_eq_convexHull_range, polytope_limitingRisk_eq_sum hd hK hv v1, Fin.sum_univ_two,
    hprob1]
  simp only [v, thetaSVerts, v1_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, sub_zero, norm_v2_sq, zero_add]
  ring

/-- `Lemma lem:ThetaARisk` (`risk-reversal-combined.tex:2144–2158`): exact diverging-noise limiting
risk `R_∞(v₁; Θ_x)` for all `x ∈ [0, c⁻¹]`, including the degenerate endpoint `x = c⁻¹` where
`Θ_x = Θ_S`. -/
theorem limitingRisk_thetaX_v1_of_mem_Icc {c x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) c⁻¹) :
    limitingRisk v1 (thetaX c x) =
      (1 + c⁻¹ ^ 2) * (1 / 4 + Real.arctan c⁻¹ / (2 * Real.pi)) +
        (1 + x ^ 2) * (1 / 4 - Real.arctan x / (2 * Real.pi)) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [thetaX_inv_eq_thetaS, limitingRisk_thetaS_v1, alphaC_def]
    ring
  · exact limitingRisk_thetaX_v1 hlt

/-- Diverging-noise limiting risk `R_∞(v₁; Θ_L) = α_c (1 / 4 + arctan(c⁻¹) / (2 π)) + 1 / 4`
for the triangle `Θ_L` when `c > 0`. -/
theorem limitingRisk_thetaL_v1 {c : ℝ} (hc : 0 < c) :
    limitingRisk v1 (thetaL c) =
      alphaC c * (1 / 4 + Real.arctan c⁻¹ / (2 * Real.pi)) + 1 / 4 := by
  rw [← thetaX_zero_eq_thetaL, limitingRisk_thetaX_v1 (inv_pos.mpr hc), alphaC_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.arctan_zero, zero_div, sub_zero, one_mul]

/-- Convergence of the finite-noise risk `R_σ(v₁; Θ_S)` to `α_c / 2` as `σ → ∞`. -/
theorem tendsto_lseRisk_thetaS_atTop (c : ℝ) :
    Tendsto (fun σ : ℝ ↦ lseRisk σ v1 (thetaS c)) atTop (𝓝 (alphaC c / 2)) := by
  rw [← limitingRisk_thetaS_v1 c]
  exact tendsto_lseRisk_atTop (nonempty_thetaS c) (isCompact_thetaS c) (convex_thetaS c) v1

/-- Convergence of the finite-noise risk `R_σ(v₁; Θ_L)` to
`α_c (1 / 4 + arctan(c⁻¹) / (2 π)) + 1 / 4` as `σ → ∞` for `c > 0`. -/
theorem tendsto_lseRisk_thetaL_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ : ℝ ↦ lseRisk σ v1 (thetaL c)) atTop
      (𝓝 (alphaC c * (1 / 4 + Real.arctan c⁻¹ / (2 * Real.pi)) + 1 / 4)) := by
  rw [← limitingRisk_thetaL_v1 hc]
  exact tendsto_lseRisk_atTop (nonempty_thetaL c) (isCompact_thetaL c) (convex_thetaL c) v1

/-! ### 4. Sign trichotomy of `Δ(x)` and same-dimension risk reversal -/

private def deltaKernel (x : ℝ) : ℝ :=
  (Real.pi / 2) * x ^ 2 - (1 + x ^ 2) * Real.arctan x

private lemma hasDerivAt_deltaKernel (x : ℝ) :
    HasDerivAt deltaKernel (Real.pi * x - 2 * x * Real.arctan x - 1) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * t ^ 2) (Real.pi * x) x := by
    convert ((hasDerivAt_pow 2 x).const_mul (Real.pi / 2)) using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) * Real.arctan t)
      (2 * x * Real.arctan x + (1 + x ^ 2) * (1 + x ^ 2)⁻¹) x := by
    have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      convert ((hasDerivAt_pow 2 x).const_add (1 : ℝ)) using 1
      ring
    convert hpoly.mul (Real.hasDerivAt_arctan x) using 1
    rw [one_div]
  have hne : 1 + x ^ 2 ≠ 0 := by positivity
  convert h1.sub h2 using 1
  · ext t
    simp only [deltaKernel, Pi.sub_apply]
  · field_simp [hne]
    ring

private lemma hasDerivAt_deltaKernel_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.pi * t - 2 * t * Real.arctan t - 1)
      (Real.pi - 2 * Real.arctan x - 2 * x / (1 + x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.arctan t)
      (2 * Real.arctan x + 2 * x * (1 + x ^ 2)⁻¹) x := by
    have hl : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    convert hl.mul (Real.hasDerivAt_arctan x) using 1
    rw [one_div]
  have hne : 1 + x ^ 2 ≠ 0 := by positivity
  convert (h1.sub h2).sub_const (1 : ℝ) using 1
  field_simp [hne]
  ring

private lemma deltaKernel_second_deriv_pos {x : ℝ} (hx : 0 < x) :
    0 < Real.pi - 2 * Real.arctan x - 2 * x / (1 + x ^ 2) := by
  have hinv_eq : Real.pi / 2 = Real.arctan x + Real.arctan x⁻¹ := by
    linarith [Real.arctan_inv_of_pos hx]
  have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx
  have hlt : x⁻¹ / (1 + x⁻¹ ^ 2) < Real.arctan x⁻¹ := by
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.arctan t - t / (1 + t ^ 2)) (Set.Ici 0) :=
      Real.continuous_arctan.continuousOn.sub
        (continuousOn_id.div (by fun_prop) fun _ _ ↦ by positivity)
    have hmono : StrictMonoOn (fun t : ℝ ↦ Real.arctan t - t / (1 + t ^ 2)) (Set.Ici 0) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
        (f' := fun t : ℝ ↦ (1 + t ^ 2)⁻¹ - (1 - t ^ 2) / (1 + t ^ 2) ^ 2)
        hcont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · have hne : 1 + t ^ 2 ≠ 0 := by positivity
        have hnum : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
        have hden : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
          convert ((hasDerivAt_pow 2 t).const_add (1 : ℝ)) using 1
          ring
        have hquot := (hnum.div hden hne).hasDerivWithinAt (s := interior (Set.Ici 0))
        have hatan := (Real.hasDerivAt_arctan t).hasDerivWithinAt (s := interior (Set.Ici 0))
        convert hatan.sub hquot using 1
        rw [one_div]
        ring
      · rw [interior_Ici, mem_Ioi] at ht
        have hne : 1 + t ^ 2 ≠ 0 := by positivity
        have hid : (1 + t ^ 2)⁻¹ - (1 - t ^ 2) / (1 + t ^ 2) ^ 2 =
            2 * t ^ 2 / (1 + t ^ 2) ^ 2 := by
          field_simp [hne]
          ring
        rw [hid]
        positivity
    have h0 : (fun t : ℝ ↦ Real.arctan t - t / (1 + t ^ 2)) 0 <
        (fun t : ℝ ↦ Real.arctan t - t / (1 + t ^ 2)) x⁻¹ :=
      hmono (by simp) hinv_pos.le hinv_pos
    simp only [Real.arctan_zero, zero_div, sub_self, sub_pos] at h0
    exact h0
  have heq : x⁻¹ / (1 + x⁻¹ ^ 2) = x / (1 + x ^ 2) := by
    field_simp [hx.ne']
    ring
  rw [mul_div_assoc]
  linarith

private lemma deltaKernel_strictConvexOn : StrictConvexOn ℝ (Set.Ici 0) deltaKernel := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0) ?_ fun x hx ↦ ?_
  · unfold deltaKernel
    fun_prop
  · rw [interior_Ici, mem_Ioi] at hx
    have h1 : deriv deltaKernel = fun t : ℝ ↦ Real.pi * t - 2 * t * Real.arctan t - 1 :=
      funext fun t ↦ (hasDerivAt_deltaKernel t).deriv
    change 0 < deriv (deriv deltaKernel) x
    rw [h1, (hasDerivAt_deltaKernel_deriv x).deriv]
    exact deltaKernel_second_deriv_pos hx

private lemma deltaKernel_zero : deltaKernel 0 = 0 := by
  simp [deltaKernel]

private lemma deltaKernel_one : deltaKernel 1 = 0 := by
  simp only [deltaKernel, one_pow, mul_one, Real.arctan_one]
  ring

private lemma deltaKernel_neg_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deltaKernel x < 0 := by
  have hconv := deltaKernel_strictConvexOn.2 (by simp : (0 : ℝ) ∈ Set.Ici 0)
    (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (by norm_num : (0 : ℝ) ≠ 1)
    (sub_pos.mpr hx.2) hx.1 (by ring : (1 - x) + x = 1)
  have hpt : (1 - x) • (0 : ℝ) + x • (1 : ℝ) = x := by simp
  rw [hpt, smul_eq_mul, smul_eq_mul, deltaKernel_zero, deltaKernel_one] at hconv
  linarith

private lemma deltaKernel_pos_of_gt_one {x : ℝ} (hx : 1 < x) :
    0 < deltaKernel x := by
  have hxpos : 0 < x := by linarith
  let t : ℝ := 1 / x
  have ht0 : 0 < t := one_div_pos.mpr hxpos
  have ht1 : 0 < 1 - t := sub_pos.mpr ((div_lt_one hxpos).mpr hx)
  have hconv := deltaKernel_strictConvexOn.2 (by simp : (0 : ℝ) ∈ Set.Ici 0)
    (le_of_lt hxpos : x ∈ Set.Ici 0) hxpos.ne ht1 ht0 (by ring : (1 - t) + t = 1)
  have hpt : (1 - t) • (0 : ℝ) + t • x = 1 := by
    simp only [smul_eq_mul, mul_zero, zero_add, t, one_div, inv_mul_cancel₀ hxpos.ne']
  rw [hpt, smul_eq_mul, smul_eq_mul, deltaKernel_zero, deltaKernel_one] at hconv
  have hmul : 0 < t * deltaKernel x := by linarith
  exact pos_of_mul_pos_right hmul ht0.le

/-- Exact difference between the diverging-noise limiting risks on `Θ_x` and `Θ_L` at `θ⋆ = v₁`:
`R_∞(v₁; Θ_x) - R_∞(v₁; Θ_L) = ((1 + x²) / (2 π)) * ((π / 2) * (x² / (1 + x²)) - arctan x)`. -/
theorem limitingRisk_thetaX_sub_thetaL {c x : ℝ} (hc : 0 < c) (hx : x < c⁻¹) :
    limitingRisk v1 (thetaX c x) - limitingRisk v1 (thetaL c) =
      ((1 + x ^ 2) / (2 * Real.pi)) * ((Real.pi / 2) * (x ^ 2 / (1 + x ^ 2)) - Real.arctan x) := by
  rw [limitingRisk_thetaX_v1 hx, limitingRisk_thetaL_v1 hc, alphaC_def]
  have hne : 1 + x ^ 2 ≠ 0 := by positivity
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  field_simp [hne, hpi]
  ring

/-- For `c > 0` and `x ∈ (0, min 1 c⁻¹)`, `R_∞(v₁; Θ_x) < R_∞(v₁; Θ_L)`. -/
theorem limitingRisk_thetaX_lt_thetaL_of_mem_Ioo {c x : ℝ} (hc : 0 < c)
    (hx0 : 0 < x) (hx1 : x < 1) (hxc : x < c⁻¹) :
    limitingRisk v1 (thetaX c x) < limitingRisk v1 (thetaL c) := by
  rw [← sub_neg, limitingRisk_thetaX_sub_thetaL hc hxc]
  have hne : 1 + x ^ 2 ≠ 0 := by positivity
  have hfac : ((1 + x ^ 2) / (2 * Real.pi)) *
      ((Real.pi / 2) * (x ^ 2 / (1 + x ^ 2)) - Real.arctan x) =
      deltaKernel x / (2 * Real.pi) := by
    dsimp [deltaKernel]
    field_simp [hne]
  rw [hfac]
  exact div_neg_of_neg_of_pos (deltaKernel_neg_of_mem_Ioo ⟨hx0, hx1⟩) Real.two_pi_pos

/-- For `0 < c < 1`, at `x = 1` we have `R_∞(v₁; Θ_1) = R_∞(v₁; Θ_L)`. -/
theorem limitingRisk_thetaX_eq_thetaL_at_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    limitingRisk v1 (thetaX c 1) = limitingRisk v1 (thetaL c) := by
  have h1c : (1 : ℝ) < c⁻¹ := (one_lt_inv₀ hc0).mpr hc1
  rw [← sub_eq_zero, limitingRisk_thetaX_sub_thetaL hc0 h1c]
  simp only [one_pow, Real.arctan_one]
  ring

/-- For `c > 0` and `1 < x < c⁻¹`, `R_∞(v₁; Θ_L) < R_∞(v₁; Θ_x)`. -/
theorem limitingRisk_thetaL_lt_thetaX_of_gt_one {c x : ℝ} (hc : 0 < c)
    (hx1 : 1 < x) (hxc : x < c⁻¹) :
    limitingRisk v1 (thetaL c) < limitingRisk v1 (thetaX c x) := by
  rw [← sub_pos, limitingRisk_thetaX_sub_thetaL hc hxc]
  have hne : 1 + x ^ 2 ≠ 0 := by positivity
  have hfac : ((1 + x ^ 2) / (2 * Real.pi)) *
      ((Real.pi / 2) * (x ^ 2 / (1 + x ^ 2)) - Real.arctan x) =
      deltaKernel x / (2 * Real.pi) := by
    dsimp [deltaKernel]
    field_simp [hne]
  rw [hfac]
  exact div_pos (deltaKernel_pos_of_gt_one hx1) Real.two_pi_pos

/-- Strict diverging-noise risk reversal `R_∞(v₁; Θ_L) < R_∞(v₁; Θ_S)` whenever `0 < c < 1`. -/
theorem limitingRisk_thetaL_lt_thetaS_of_lt_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    limitingRisk v1 (thetaL c) < limitingRisk v1 (thetaS c) := by
  have h1c : 1 < c⁻¹ := (one_lt_inv₀ hc0).mpr hc1
  rw [limitingRisk_thetaS_v1, limitingRisk_thetaL_v1 hc0, alphaC_def, ← sub_pos]
  have hdiff : (1 + c⁻¹ ^ 2) / 2 -
      ((1 + c⁻¹ ^ 2) * (1 / 4 + Real.arctan c⁻¹ / (2 * Real.pi)) + 1 / 4) =
      deltaKernel c⁻¹ / (2 * Real.pi) := by
    dsimp [deltaKernel]
    have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    field_simp [hpi]
    ring
  rw [hdiff]
  exact div_pos (deltaKernel_pos_of_gt_one h1c) Real.two_pi_pos

/-- Finite-noise strict risk reversal `R_σ(v₁; Θ_L) < R_σ(v₁; Θ_S)` for all sufficiently large `σ`
whenever `0 < c < 1`. -/
theorem eventually_lseRisk_thetaL_lt_thetaS_of_lt_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ σ₁ : ℝ, ∀ σ > σ₁, lseRisk σ v1 (thetaL c) < lseRisk σ v1 (thetaS c) := by
  have htend := (tendsto_lseRisk_thetaS_atTop c).sub (tendsto_lseRisk_thetaL_atTop hc0)
  have hsep : 0 < alphaC c / 2 -
      (alphaC c * (1 / 4 + Real.arctan c⁻¹ / (2 * Real.pi)) + 1 / 4) := by
    rw [← limitingRisk_thetaS_v1 c, ← limitingRisk_thetaL_v1 hc0]
    exact sub_pos.mpr (limitingRisk_thetaL_lt_thetaS_of_lt_one hc0 hc1)
  obtain ⟨σ₁, hσ₁⟩ := eventually_atTop.mp (htend.eventually (Ioi_mem_nhds hsep))
  exact ⟨σ₁, fun σ hσ ↦ sub_pos.mp (hσ₁ σ hσ.le)⟩

/-- Same-dimension risk reversal: for `c > 0` and `1 < x < c⁻¹`, `Θ_x ⊆ Θ_L`, both `Θ_x` and `Θ_L`
have nonempty interior in `ℝ²`, and `R_∞(v₁; Θ_L) < R_∞(v₁; Θ_x)`. -/
theorem same_dimension_risk_reversal {c x : ℝ} (hc : 0 < c) (hx1 : 1 < x) (hxc : x < c⁻¹) :
    thetaX c x ⊆ thetaL c ∧
      (interior (thetaX c x)).Nonempty ∧
      (interior (thetaL c)).Nonempty ∧
      limitingRisk v1 (thetaL c) < limitingRisk v1 (thetaX c x) := by
  have hx0 : 0 ≤ x := by linarith
  have hsub : thetaX c x ⊆ thetaL c := by
    rw [← thetaX_zero_eq_thetaL]
    exact thetaX_subset_thetaX_of_le hx0 hxc.le
  let q : EuclideanSpace ℝ (Fin 2) := fin2OfProd ((x + c⁻¹) / 4, 1 / 2)
  have hq_int : q ∈ interior (thetaX c x) := by
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      {y | 0 < y 1} ∩ {y | y 1 < 1} ∩ {y | x * y 1 < y 0} ∩ {y | c * y 0 < y 1}
    have hU_open : IsOpen U := by
      have h1 : IsOpen {y : EuclideanSpace ℝ (Fin 2) | 0 < y 1} :=
        isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
      have h2 : IsOpen {y : EuclideanSpace ℝ (Fin 2) | y 1 < 1} :=
        isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const
      have h3 : IsOpen {y : EuclideanSpace ℝ (Fin 2) | x * y 1 < y 0} :=
        isOpen_lt (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
      have h4 : IsOpen {y : EuclideanSpace ℝ (Fin 2) | c * y 0 < y 1} :=
        isOpen_lt (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
      exact ((h1.inter h2).inter h3).inter h4
    have hU_sub : U ⊆ thetaX c x := by
      rintro y ⟨⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩
      rw [mem_thetaX_iff hc hxc]
      exact ⟨le_of_lt hy1, le_of_lt hy2, le_of_lt hy3, le_of_lt hy4⟩
    have hq_mem : q ∈ U := by
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simp only [q, mem_ofPred_eq, fin2OfProd_apply_one]; norm_num
      · simp only [q, mem_ofPred_eq, fin2OfProd_apply_one]; norm_num
      · simp only [q, mem_ofPred_eq, fin2OfProd_apply_zero, fin2OfProd_apply_one]; linarith
      · simp only [q, mem_ofPred_eq, fin2OfProd_apply_zero, fin2OfProd_apply_one]
        have hmul : c * ((x + c⁻¹) / 4) = (c * x + 1) / 4 := by
          have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
          calc c * ((x + c⁻¹) / 4) = (c * x + c * c⁻¹) / 4 := by ring
            _ = (c * x + 1) / 4 := by rw [hcc]
        have hcx : c * x < 1 := by
          have h := mul_lt_mul_of_pos_left hxc hc
          rwa [mul_inv_cancel₀ hc.ne'] at h
        linarith
    exact interior_maximal hU_sub hU_open hq_mem
  refine ⟨hsub, ⟨q, hq_int⟩, ⟨q, interior_mono hsub hq_int⟩,
    limitingRisk_thetaL_lt_thetaX_of_gt_one hc hx1 hxc⟩

/-! ### 5. Worst-case limiting risk on `Θ_x` and explicit worst-case risk reversal -/

private lemma convexOn_norm_sub_sq (a : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ (Fin 2) ↦ ‖a - θ‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ w _ s t hs ht hst ↦ ?_⟩
  have hid : a - (s • u + t • w) = s • (a - u) + t • (a - w) := by
    calc a - (s • u + t • w) = (s + t) • a - (s • u + t • w) := by rw [hst, one_smul]
      _ = s • (a - u) + t • (a - w) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hpar : ‖s • (a - u) + t • (a - w)‖ ^ 2 ≤
      s * ‖a - u‖ ^ 2 + t * ‖a - w‖ ^ 2 := by
    have h1 : ‖s • (a - u) + t • (a - w)‖ ^ 2 =
        s ^ 2 * ‖a - u‖ ^ 2 + 2 * s * t * ⟪a - u, a - w⟫ + t ^ 2 * ‖a - w‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht,
        real_inner_smul_left, real_inner_smul_right]
      ring
    have h2 : 2 * ⟪a - u, a - w⟫ ≤ ‖a - u‖ ^ 2 + ‖a - w‖ ^ 2 := by
      have hsq : 0 ≤ ‖(a - u) - (a - w)‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at hsq
      linarith
    have hst_nonneg : 0 ≤ s * t := mul_nonneg hs ht
    calc ‖s • (a - u) + t • (a - w)‖ ^ 2
        = s ^ 2 * ‖a - u‖ ^ 2 + s * t * (2 * ⟪a - u, a - w⟫) + t ^ 2 * ‖a - w‖ ^ 2 := by
            linarith [h1]
      _ ≤ s ^ 2 * ‖a - u‖ ^ 2 + s * t * (‖a - u‖ ^ 2 + ‖a - w‖ ^ 2) + t ^ 2 * ‖a - w‖ ^ 2 := by
            nlinarith
      _ = (s + t) * s * ‖a - u‖ ^ 2 + (s + t) * t * ‖a - w‖ ^ 2 := by ring
      _ = s * ‖a - u‖ ^ 2 + t * ‖a - w‖ ^ 2 := by rw [hst, one_mul, one_mul]
  simpa only [hid, smul_eq_mul] using hpar

private lemma convexOn_limitingRisk_thetaX {x : ℝ} (c : ℝ) (hx : x < c⁻¹) :
    ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ (Fin 2) ↦ limitingRisk θ (thetaX c x)) := by
  have hfun : (fun θ : EuclideanSpace ℝ (Fin 2) ↦ limitingRisk θ (thetaX c x)) =
      fun θ ↦ p1 c x * ‖v1 - θ‖ ^ 2 + p2 c * ‖v2 c - θ‖ ^ 2 + px x * ‖vx x - θ‖ ^ 2 := by
    ext θ
    rw [limitingRisk_thetaX_eq hx θ]
    simp only [v1_def, zero_sub, norm_neg]
  rw [hfun]
  have h1 := (convexOn_norm_sub_sq v1).smul (p1_pos c x).le
  have h2 := (convexOn_norm_sub_sq (v2 c)).smul (p2_pos c).le
  have h3 := (convexOn_norm_sub_sq (vx x)).smul (px_pos x).le
  exact (h1.add h2).add h3

/-- The worst-case diverging-noise limiting risk over `Θ_x = conv {v₁, v₂(c), v_x}` equals the
maximum of the limiting risks at the three vertices `v₁`, `v₂(c)`, and `v_x`. -/
theorem sSup_limitingRisk_thetaX_eq_max {c x : ℝ} (hx : x < c⁻¹) :
    sSup ((fun θ ↦ limitingRisk θ (thetaX c x)) '' thetaX c x) =
      max (limitingRisk v1 (thetaX c x))
        (max (limitingRisk (v2 c) (thetaX c x)) (limitingRisk (vx x) (thetaX c x))) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ limitingRisk θ (thetaX c x)
  let M : ℝ := max (f v1) (max (f (v2 c)) (f (vx x)))
  have hbdd : BddAbove (f '' thetaX c x) := by
    refine ⟨Metric.diam (thetaX c x) ^ 2, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact limitingRisk_le_diam_sq (isCompact_thetaX c x) (convex_thetaX c x) hθ
  refine le_antisymm ?_ ?_
  · refine csSup_le ((nonempty_thetaX c x).image f) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    have hsub : thetaX c x ⊆ {y : EuclideanSpace ℝ (Fin 2) | y ∈ Set.univ ∧ f y ≤ M} := by
      rw [thetaX_def]
      refine convexHull_min ?_ ((convexOn_limitingRisk_thetaX c hx).convex_le M)
      intro z hz
      simp only [mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨trivial, le_max_left _ _⟩
      · exact ⟨trivial, le_trans (le_max_left _ _) (le_max_right _ _)⟩
      · exact ⟨trivial, le_trans (le_max_right _ _) (le_max_right _ _)⟩
    exact (hsub hθ).2
  · refine max_le (le_csSup hbdd ⟨v1, v1_mem_thetaX c x, rfl⟩)
      (max_le (le_csSup hbdd ⟨v2 c, v2_mem_thetaX c x, rfl⟩)
        (le_csSup hbdd ⟨vx x, vx_mem_thetaX c x, rfl⟩))

private lemma arctan_ge_poly {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 ≤ Real.arctan t := by
  let g : ℝ → ℝ := fun s ↦ Real.arctan s - (s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun s : ℝ ↦ (1 + s ^ 2)⁻¹ - (1 - s ^ 2 + s ^ 4 - s ^ 6))
      (by fun_prop) (fun s _ ↦ ?_) (fun s hs ↦ ?_)
    · have hp : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7)
          (1 - s ^ 2 + s ^ 4 - s ^ 6) s := by
        have h1 := hasDerivAt_id s
        have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (s ^ 2) s := by
          convert ((hasDerivAt_pow 3 s).div_const (3 : ℝ)) using 1; ring
        have h5 : HasDerivAt (fun u : ℝ ↦ u ^ 5 / 5) (s ^ 4) s := by
          convert ((hasDerivAt_pow 5 s).div_const (5 : ℝ)) using 1; ring
        have h7 : HasDerivAt (fun u : ℝ ↦ u ^ 7 / 7) (s ^ 6) s := by
          convert ((hasDerivAt_pow 7 s).div_const (7 : ℝ)) using 1; ring
        exact (((h1.sub h3).add h5).sub h7)
      convert ((Real.hasDerivAt_arctan s).sub hp).hasDerivWithinAt using 1
      rw [one_div]
    · rw [interior_Ici, mem_Ioi] at hs
      have hne : 1 + s ^ 2 ≠ 0 := by positivity
      have hid : (1 + s ^ 2)⁻¹ - (1 - s ^ 2 + s ^ 4 - s ^ 6) = s ^ 8 / (1 + s ^ 2) := by
        field_simp [hne]
        ring
      rw [hid]
      positivity
  have h0 : g 0 ≤ g t := hmono (by simp) ht ht
  dsimp [g] at h0
  simp only [Real.arctan_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self, add_zero, sub_nonneg] at h0
  exact h0

private lemma arctan_le_poly {t : ℝ} (ht : 0 ≤ t) :
    Real.arctan t ≤ t - t ^ 3 / 3 + t ^ 5 / 5 := by
  let g : ℝ → ℝ := fun s ↦ (s - s ^ 3 / 3 + s ^ 5 / 5) - Real.arctan s
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun s : ℝ ↦ (1 - s ^ 2 + s ^ 4) - (1 + s ^ 2)⁻¹)
      (by fun_prop) (fun s _ ↦ ?_) (fun s hs ↦ ?_)
    · have hp : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 3 + u ^ 5 / 5)
          (1 - s ^ 2 + s ^ 4) s := by
        have h1 := hasDerivAt_id s
        have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (s ^ 2) s := by
          convert ((hasDerivAt_pow 3 s).div_const (3 : ℝ)) using 1; ring
        have h5 : HasDerivAt (fun u : ℝ ↦ u ^ 5 / 5) (s ^ 4) s := by
          convert ((hasDerivAt_pow 5 s).div_const (5 : ℝ)) using 1; ring
        exact ((h1.sub h3).add h5)
      convert (hp.sub (Real.hasDerivAt_arctan s)).hasDerivWithinAt using 1
      rw [one_div]
    · rw [interior_Ici, mem_Ioi] at hs
      have hne : 1 + s ^ 2 ≠ 0 := by positivity
      have hid : (1 - s ^ 2 + s ^ 4) - (1 + s ^ 2)⁻¹ = s ^ 6 / (1 + s ^ 2) := by
        field_simp [hne]
        ring
      rw [hid]
      positivity
  have h0 : g 0 ≤ g t := hmono (by simp) ht ht
  dsimp [g] at h0
  simp only [Real.arctan_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self, add_zero, sub_nonneg] at h0
  exact h0

private lemma arctan_three_div_four_bounds :
    (637 / 1000 : ℝ) ≤ Real.arctan (3 / 4) ∧ Real.arctan (3 / 4) ≤ (657 / 1000 : ℝ) := by
  have hlo := arctan_ge_poly (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hhi := arctan_le_poly (by norm_num : (0 : ℝ) ≤ 3 / 4)
  norm_num at hlo hhi
  exact ⟨by linarith, by linarith⟩

private lemma arctan_one_div_two_bounds :
    (463 / 1000 : ℝ) ≤ Real.arctan (1 / 2) ∧ Real.arctan (1 / 2) ≤ (465 / 1000 : ℝ) := by
  have hlo := arctan_ge_poly (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hhi := arctan_le_poly (by norm_num : (0 : ℝ) ≤ 1 / 2)
  norm_num at hlo hhi
  exact ⟨by linarith, by linarith⟩

private lemma arctan_ten_div_thirteen_bounds :
    (648 / 1000 : ℝ) ≤ Real.arctan (10 / 13) ∧ Real.arctan (10 / 13) ≤ (672 / 1000 : ℝ) := by
  have hlo := arctan_ge_poly (by norm_num : (0 : ℝ) ≤ 10 / 13)
  have hhi := arctan_le_poly (by norm_num : (0 : ℝ) ≤ 10 / 13)
  norm_num at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- Explicit worst-case diverging-noise risk reversal on `Θ_S = thetaX (3 / 4) (13 / 10)` and
`Θ_L = thetaX (3 / 4) (1 / 2)`: `Θ_S ⊂ Θ_L` and
`sup_{θ ∈ Θ_L} R_∞(θ; Θ_L) < sup_{θ ∈ Θ_S} R_∞(θ; Θ_S)`. -/
theorem explicit_worst_case_risk_reversal :
    thetaX (3 / 4) (13 / 10) ⊂ thetaX (3 / 4) (1 / 2) ∧
      sSup ((fun θ ↦ limitingRisk θ (thetaX (3 / 4) (1 / 2))) '' thetaX (3 / 4) (1 / 2)) <
        sSup ((fun θ ↦ limitingRisk θ (thetaX (3 / 4) (13 / 10))) '' thetaX (3 / 4) (13 / 10)) := by
  have hinv34 : ((3 / 4 : ℝ))⁻¹ = 4 / 3 := by norm_num
  have hsub_le : thetaX (3 / 4) (13 / 10) ⊆ thetaX (3 / 4) (1 / 2) :=
    thetaX_subset_thetaX_of_le (by norm_num) (by rw [hinv34]; norm_num)
  have hsub : thetaX (3 / 4) (13 / 10) ⊂ thetaX (3 / 4) (1 / 2) := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hsub_le, fun heq ↦ ?_⟩
    have hmem : vx (1 / 2) ∈ thetaX (3 / 4) (13 / 10) := heq ▸ vx_mem_thetaX (3 / 4) (1 / 2)
    have hcond := (mem_thetaX_iff (by norm_num) (by rw [hinv34]; norm_num) (vx (1 / 2))).mp hmem
    simp only [vx_apply_zero, vx_apply_one, mul_one] at hcond
    linarith [hcond.2.2.1]
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d4; linarith
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by
    have := Real.pi_lt_d4; linarith
  have hat34 := arctan_three_div_four_bounds
  have hat12 := arctan_one_div_two_bounds
  have hat1013 := arctan_ten_div_thirteen_bounds
  have hat43 : Real.arctan (4 / 3) = Real.pi / 2 - Real.arctan (3 / 4) := by
    rw [show (4 / 3 : ℝ) = ((3 / 4 : ℝ))⁻¹ by norm_num, Real.arctan_inv_of_pos (by norm_num)]
  have hat1310 : Real.arctan (13 / 10) = Real.pi / 2 - Real.arctan (10 / 13) := by
    rw [show (13 / 10 : ℝ) = ((10 / 13 : ℝ))⁻¹ by norm_num, Real.arctan_inv_of_pos (by norm_num)]
  have ha_lt : ((3 / 4 : ℝ))⁻¹ > 1 / 2 := by rw [hinv34]; norm_num
  have hb_lt : ((3 / 4 : ℝ))⁻¹ > 13 / 10 := by rw [hinv34]; norm_num
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have h2pi_ne : 2 * Real.pi ≠ 0 := h2pi.ne'
  have hRv1_a : limitingRisk v1 (thetaX (3 / 4) (1 / 2)) < 27 / 20 := by
    rw [limitingRisk_thetaX_eq ha_lt v1, p2_def, px_def, hinv34, hat43]
    simp only [v1_def, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero, norm_v2_sq, alphaC_def, hinv34, norm_vx_sq, zero_add]
    refine lt_of_mul_lt_mul_right ?_ h2pi.le
    have hmul :
        ((1 / 4 + (Real.pi / 2 - Real.arctan (3 / 4)) / (2 * Real.pi)) * (1 + (4 / 3) ^ 2) +
            (1 / 4 - Real.arctan (1 / 2) / (2 * Real.pi)) * (1 + (1 / 2) ^ 2)) *
          (2 * Real.pi) =
        (Real.pi / 2 + (Real.pi / 2 - Real.arctan (3 / 4))) * (1 + (4 / 3) ^ 2) +
          (Real.pi / 2 - Real.arctan (1 / 2)) * (1 + (1 / 2) ^ 2) := by
      field_simp [h2pi_ne]
      ring
    rw [hmul]
    nlinarith [hat34.1, hat34.2, hat12.1, hat12.2]
  have hRv2_a : limitingRisk (v2 (3 / 4)) (thetaX (3 / 4) (1 / 2)) < 27 / 20 := by
    rw [limitingRisk_thetaX_eq ha_lt (v2 (3 / 4)), p1_def, p2_def, px_def, hinv34, hat43]
    simp only [norm_v2_sq, alphaC_def, hinv34, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero]
    have hnorm : ‖vx (1 / 2) - v2 (3 / 4)‖ ^ 2 = (1 / 2 - 4 / 3) ^ 2 := by
      rw [norm_sub_rev, norm_v2_sub_vx_sq, hinv34]; ring
    rw [hnorm]
    refine lt_of_mul_lt_mul_right ?_ h2pi.le
    have hmul :
        ((1 - (1 / 4 + (Real.pi / 2 - Real.arctan (3 / 4)) / (2 * Real.pi)) -
              (1 / 4 - Real.arctan (1 / 2) / (2 * Real.pi))) * (1 + (4 / 3) ^ 2) +
            (1 / 4 - Real.arctan (1 / 2) / (2 * Real.pi)) * (1 / 2 - 4 / 3) ^ 2) *
          (2 * Real.pi) =
        (Real.pi / 2 + Real.arctan (3 / 4) + Real.arctan (1 / 2)) * (1 + (4 / 3) ^ 2) +
          (Real.pi / 2 - Real.arctan (1 / 2)) * (1 / 2 - 4 / 3) ^ 2 := by
      field_simp [h2pi_ne]
      ring
    rw [hmul]
    nlinarith [hat34.1, hat34.2, hat12.1, hat12.2]
  have hRva_a : limitingRisk (vx (1 / 2)) (thetaX (3 / 4) (1 / 2)) < 27 / 20 := by
    rw [limitingRisk_thetaX_eq ha_lt (vx (1 / 2)), p1_def, p2_def, px_def, hinv34, hat43]
    simp only [norm_vx_sq, norm_v2_sub_vx_sq, hinv34, sub_self, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    refine lt_of_mul_lt_mul_right ?_ h2pi.le
    have hmul :
        ((1 - (1 / 4 + (Real.pi / 2 - Real.arctan (3 / 4)) / (2 * Real.pi)) -
              (1 / 4 - Real.arctan (1 / 2) / (2 * Real.pi))) * (1 + (1 / 2) ^ 2) +
            (1 / 4 + (Real.pi / 2 - Real.arctan (3 / 4)) / (2 * Real.pi)) * (4 / 3 - 1 / 2) ^ 2) *
          (2 * Real.pi) =
        (Real.pi / 2 + Real.arctan (3 / 4) + Real.arctan (1 / 2)) * (1 + (1 / 2) ^ 2) +
          (Real.pi / 2 + (Real.pi / 2 - Real.arctan (3 / 4))) * (4 / 3 - 1 / 2) ^ 2 := by
      field_simp [h2pi_ne]
      ring
    rw [hmul]
    nlinarith [hat34.1, hat34.2, hat12.1, hat12.2]
  have hsup_a : sSup ((fun θ ↦ limitingRisk θ (thetaX (3 / 4) (1 / 2))) ''
      thetaX (3 / 4) (1 / 2)) < 27 / 20 := by
    rw [sSup_limitingRisk_thetaX_eq_max ha_lt]
    exact max_lt hRv1_a (max_lt hRv2_a hRva_a)
  have hRv1_b : (27 / 20 : ℝ) < limitingRisk v1 (thetaX (3 / 4) (13 / 10)) := by
    rw [limitingRisk_thetaX_eq hb_lt v1, p2_def, px_def, hinv34, hat43, hat1310]
    simp only [v1_def, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero, norm_v2_sq, alphaC_def, hinv34, norm_vx_sq, zero_add]
    refine lt_of_mul_lt_mul_right ?_ h2pi.le
    have hmul :
        ((1 / 4 + (Real.pi / 2 - Real.arctan (3 / 4)) / (2 * Real.pi)) * (1 + (4 / 3) ^ 2) +
            (1 / 4 - (Real.pi / 2 - Real.arctan (10 / 13)) / (2 * Real.pi)) *
              (1 + (13 / 10) ^ 2)) *
          (2 * Real.pi) =
        (Real.pi / 2 + (Real.pi / 2 - Real.arctan (3 / 4))) * (1 + (4 / 3) ^ 2) +
          Real.arctan (10 / 13) * (1 + (13 / 10) ^ 2) := by
      field_simp [h2pi_ne]
      ring
    rw [hmul]
    nlinarith [hat34.1, hat34.2, hat1013.1, hat1013.2]
  have hbdd_b : BddAbove ((fun θ ↦ limitingRisk θ (thetaX (3 / 4) (13 / 10))) ''
      thetaX (3 / 4) (13 / 10)) := by
    refine ⟨Metric.diam (thetaX (3 / 4) (13 / 10)) ^ 2, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact limitingRisk_le_diam_sq (isCompact_thetaX _ _) (convex_thetaX _ _) hθ
  have hsup_b : (27 / 20 : ℝ) < sSup ((fun θ ↦ limitingRisk θ (thetaX (3 / 4) (13 / 10))) ''
      thetaX (3 / 4) (13 / 10)) :=
    lt_of_lt_of_le hRv1_b (le_csSup hbdd_b ⟨v1, v1_mem_thetaX _ _, rfl⟩)
  exact ⟨hsub, hsup_a.trans hsup_b⟩

/-- Existence of strictly nested compact convex sets `Θ_S ⊂ Θ_L` in `ℝ²` exhibiting worst-case risk
reversal `sup_{θ ∈ Θ_L} R_σ(θ; Θ_L) < sup_{θ ∈ Θ_S} R_σ(θ; Θ_S)` for all sufficiently large
finite noise levels `σ > σ₁`. -/
theorem worst_case_risk_reversal :
    ∃ (Θ_S Θ_L : Set (EuclideanSpace ℝ (Fin 2))),
      Θ_S.Nonempty ∧ IsCompact Θ_S ∧ Convex ℝ Θ_S ∧
      Θ_L.Nonempty ∧ IsCompact Θ_L ∧ Convex ℝ Θ_L ∧
      Θ_S ⊂ Θ_L ∧
      ∃ σ₁ : ℝ, ∀ σ > σ₁,
        sSup ((fun θ ↦ lseRisk σ θ Θ_L) '' Θ_L) <
          sSup ((fun θ ↦ lseRisk σ θ Θ_S) '' Θ_S) := by
  obtain ⟨hsub, hsep⟩ := explicit_worst_case_risk_reversal
  obtain ⟨σ₀, hσ₀⟩ := finite_sigma_worst_case_reversal
    (nonempty_thetaX (3 / 4) (13 / 10)) (isCompact_thetaX (3 / 4) (13 / 10))
    (convex_thetaX (3 / 4) (13 / 10))
    (nonempty_thetaX (3 / 4) (1 / 2)) (isCompact_thetaX (3 / 4) (1 / 2))
    (convex_thetaX (3 / 4) (1 / 2)) hsep
  exact ⟨thetaX (3 / 4) (13 / 10), thetaX (3 / 4) (1 / 2),
    nonempty_thetaX _ _, isCompact_thetaX _ _, convex_thetaX _ _,
    nonempty_thetaX _ _, isCompact_thetaX _ _, convex_thetaX _ _,
    hsub, σ₀, fun σ hσ ↦ hσ₀ σ hσ.le⟩

end Papers.arxiv_2601_16041
